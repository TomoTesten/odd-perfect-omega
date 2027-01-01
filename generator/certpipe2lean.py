#!/usr/bin/env python3
"""Lean files for the task certificates of certpipe.py.

For every task t: Opn/{CD}/T{t}.lean (imports only Opn.Checker; chunk theorems `ok{i}` by
decide +kernel, so lake checks all tasks in parallel) and Opn/{CD}/A{t}.lean (imports Soundness,
T{t} and the A-files of the child tasks; `un{i}` per chunk, `root_un` for the task root).
A0 ends with `omega_ne`. External HOLE leaves of a task are the roots of its child tasks.
Usage: certpipe2lean.py PIPEDIR CD [CHUNK]
"""
import gzip
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(1_000_000)
import certcheck  # noqa: E402
from cert2lean import lean_pcert, lean_chain, lean_state, children  # noqa: E402


IW = 100


class AnyT:
    def __contains__(self, x):
        return True


def freeze(st):
    K, A, q0 = st
    return (tuple(tuple(x) for x in K), tuple(A), q0)


def render_node(t, top, cut, kids, ext):
    if not top and id(t) in cut:
        kids.append(("in", id(t)))
        return ".hole"
    tag = t[0]
    R = lambda c: render_node(c, False, cut, kids, ext)  # noqa: E731
    if tag == "HOLE":
        kids.append(("ex", id(t)))
        return ".hole"
    if tag in ("LOW", "UP", "EXACT"):
        return "." + tag.lower()
    if tag == "EXPB":
        return f"(.expb {t[1]})"
    if tag == "VR":
        return f"(.vr {t[1]})"
    if tag == "VRU":
        return "(.vru " + str(t[1]) + " [" + ", ".join(str(w) for w in t[2]) + "])"
    if tag == "VRN":
        return (f"(.vrn {t[1]} {t[2]} {t[3]} [" + ", ".join(str(z) for z in t[4]) + "] ["
                + ", ".join(str(w) for w in t[5]) + "])")
    if tag == "UPW":
        return "(.upw [" + ", ".join(str(w) for w in t[1]) + "])"
    if tag == "WIN":
        ex = ", ".join(f"({a}, {w})" for a, w in t[2])
        return f"(.win {t[1]} [{ex}] {R(t[3])})"
    if tag == "XSCAN":
        ex = ", ".join(f"({p}, {w})" for p, w in t[3])
        return f"(.xscan {t[1]} {t[2]} [{ex}] {R(t[4])})"
    if tag == "SCAN":
        ex = []
        for e in t[2]:
            if e[0] == "d":
                ex.append(f"(.d {e[1]} {e[2]})")
            else:
                ex.append(f"(.w {e[1]} [" + ", ".join(str(w) for w in e[2]) + "])")
        return f"(.scan {t[1]} [" + ", ".join(ex) + f"] {R(t[3])})"
    if tag == "LAST":
        w = t[1]
        if w[0] == "one":
            return "(.last .one)"
        if w[0] == "np":
            return f"(.last (.np {w[1]} {w[2]}))"
        return f"(.last (.pp {w[1]} {w[2]} {lean_pcert(w[3])}))"
    if tag == "JUMP":
        return f"(.jump {t[1]} {R(t[2])})"
    if tag == "SPLIT":
        q, pc, gapw, ci, co = t[1:]
        g = "[" + ", ".join(map(str, gapw)) + "]"
        return f"(.split {q} {lean_pcert(pc)} {g} {R(ci)} {R(co)})"
    if tag == "TYP":
        return f"(.typ {t[1]} {R(t[2])} {R(t[3])})"
    if tag == "FIX":
        p, e, ch, fc, rc = t[1:]
        if ch[0] == "OK":
            return f"(.fixOk {p} {e} {lean_chain(ch)} {R(fc)} {R(rc)})"
        return f"(.fixBad {p} {e} {lean_chain(ch)} {R(rc)})"
    raise ValueError(tag)


def main():
    pipe, CD = sys.argv[1], sys.argv[2]
    CHUNK = int(sys.argv[3]) if len(sys.argv) > 3 else 800
    global IW
    IW = int(os.environ.get("IW", "100"))           # integers per unit of chunk weight
    base = os.path.join(os.environ.get("OPN_LEAN", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Opn")), CD)
    os.makedirs(base, exist_ok=True)
    tasks = [json.loads(l) for l in open(f"{pipe}/tasks.jsonl")]
    holes_of = {d["id"]: d["holes"] for d in tasks}
    k = None
    for d in tasks:
        tid = d["id"]
        D = json.load(gzip.open(f"{pipe}/t{tid}.json.gz", "rt"))
        k = D["k"]; tree = D["tree"]; root = freeze(D["root"])
        state = {}
        ok = certcheck.check(k, root, tree, T=AnyT(), on_node=lambda s, t: state.__setitem__(id(t), freeze(s)))
        assert ok
        # external holes in DFS order match tasks.jsonl
        exts = []

        def collect_ext(t):
            if t[0] == "HOLE":
                exts.append(t)
            for c in children(t):
                collect_ext(c)
        # certcheck visits in the same pre-order as children(); recompute with explicit order
        order_ext = []
        certcheck.check(k, root, tree, T=AnyT(),
                        on_node=lambda s, t: order_ext.append(t) if t[0] == "HOLE" else None)
        child_of = {}
        for t, (hs, cid) in zip(order_ext, holes_of[tid]):
            assert freeze(hs) == state[id(t)], "hole state mismatch"
            child_of[id(t)] = cid
        cut = set()

        def weight(t):
            # kernel work grows with the integers a SCAN/XSCAN node covers
            if t[0] in ("SCAN", "XSCAN"):
                return 1 + (t[1] - state[id(t)][2] + 1) // IW
            if t[0] == "WIN":                # each candidate costs about one node in the kernel
                return 1 + (t[1] - state[id(t)][2] + 1) // 4
            return 1

        def measure(t):
            n = weight(t) + sum(measure(c) for c in children(t))
            if n >= CHUNK:
                cut.add(id(t)); n = 1
            return n
        measure(tree); cut.add(id(tree))
        order = []

        def post(t):
            for c in children(t):
                post(c)
            if id(t) in cut:
                order.append(t)
        post(tree)
        index = {id(t): i for i, t in enumerate(order)}
        ns = f"Opn.Cert.{CD}.T{tid}"
        hdr = ["set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", "",
               f"namespace {ns}", "open Opn.Cert", ""]
        out = ["import Opn.Checker", ""] + hdr
        exdefs = {}
        chunks = []
        for t in order:
            kids = []
            term = render_node(t, True, cut, kids, None)
            chunks.append((index[id(t)], term, kids, state[id(t)]))
        for i, _, _, st in chunks:
            out.append(f"noncomputable def st{i} : St := {lean_state(st)}")
        nex = 0
        for i, term, kids, st in chunks:
            names = []
            for kind, x in kids:
                if kind == "in":
                    names.append(f"st{index[x]}")
                else:
                    if x not in exdefs:
                        exdefs[x] = (f"ex{nex}", child_of[x]); nex += 1
                        out.append(f"noncomputable def {exdefs[x][0]} : St := {lean_state(state[x])}")
                    names.append(exdefs[x][0])
            out.append(f"noncomputable def T{i} : List St := [{', '.join(names)}]")
            out.append(f"noncomputable def c{i} : Cert := {term}")
            out.append(f"theorem ok{i} : check {k} T{i} st{i} c{i} = true := by decide +kernel")
            out.append("")
        out.append(f"end {ns}")
        open(f"{base}/T{tid}.lean", "w").write("\n".join(out) + "\n")
        # assembly
        kids_tasks = sorted({cid for _, cid in exdefs.values()})
        A = ["import Opn.Soundness", f"import Opn.{CD}.T{tid}"] + [f"import Opn.{CD}.A{c}" for c in kids_tasks]
        A += ["", f"namespace {ns}", "open Opn.Cert", ""]
        for i, _, kids, _ in chunks:
            hT = "allUnsat_nil"
            for kind, x in reversed(kids):
                if kind == "in":
                    hT = f"(allUnsat_cons un{index[x]} {hT})"
                else:
                    hT = f"(allUnsat_cons Opn.Cert.{CD}.T{exdefs[x][1]}.root_un {hT})"
            A.append(f"theorem un{i} : ∀ N, ¬ Sat {k} st{i} N := check_sound {hT} c{i} st{i} ok{i}")
        r = index[id(tree)]
        A.append(f"theorem root_un : ∀ N, ¬ Sat {k} st{r} N := un{r}")
        if tid == 0:
            A += ["", f"/-- No odd perfect number has exactly {k} distinct prime factors. -/",
                  f"theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ {k} :=",
                  f"  fun N ho hp hk => root_un N (sat_root ho hp hk)"]
        A += ["", f"end {ns}"]
        open(f"{base}/A{tid}.lean", "w").write("\n".join(A) + "\n")
    print(f"{len(tasks)} tasks -> {base}")


if __name__ == "__main__":
    main()
