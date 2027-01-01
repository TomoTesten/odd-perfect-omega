#!/usr/bin/env python3
"""Convert certs/k{K}.json into chunked Lean files lean/Opn/Certs/K{K}/P{i}.lean.

The tree is cut into chunks of about CHUNK nodes.  Inside a chunk, a cut subtree is replaced by
`.hole`; the chunk theorem is
    theorem okI : check K [states of its child chunks] stI cI = true := by decide +kernel
and `Opn/Certs/K{K}/Index.lean` lists all chunks (root first) for the final assembly.
States at chunk roots are computed with the reference checker certcheck.py.
Usage: cert2lean.py K [CHUNK] [PER_FILE]
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certcheck  # noqa: E402

sys.setrecursionlimit(1_000_000)


def lean_pcert(c):
    if c[0] == "SMALL":
        return ".small"
    fs = ".nil"
    for r, cr in reversed(c[2]):
        fs = f"(.cons {r} {lean_pcert(cr)} {fs})"
    return f"(.pratt {c[1]} {fs})"


def lean_news(lst):
    return "[" + ", ".join(f"({q}, {lean_pcert(c)})" for q, c in lst) + "]"


def lean_chain(ch):
    if ch[0] == "OK":
        return f"(.ok {lean_news(ch[1])} {ch[2]})"
    if ch[0] == "OVER":
        return f"(.over {lean_news(ch[1])} {ch[2]})"
    return f"(.bad {ch[1]} {lean_pcert(ch[2])})"


def lean_state(st):
    K, A, q0 = st
    ks = ", ".join(f"⟨{p}, {'true' if f else 'false'}, {e}, {t}⟩" for p, f, e, t in K)
    return f"⟨[{ks}], [{', '.join(map(str, A))}], {q0}⟩"


def children(t):
    tag = t[0]
    if tag == "JUMP":
        return [t[2]]
    if tag == "SPLIT":
        return [t[4], t[5]]
    if tag == "TYP":
        return [t[2], t[3]]
    if tag == "FIX":
        return [c for c in (t[4], t[5]) if c is not None]
    if tag == "SCAN":
        return [t[3]]
    if tag == "XSCAN":
        return [t[4]]
    if tag == "WIN":
        return [t[3]]
    return []


def main():
    k = int(sys.argv[1])
    CHUNK = int(sys.argv[2]) if len(sys.argv) > 2 else 800
    PER_FILE = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    src = os.environ.get("CERT_JSON", os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", f"k{k}.json"))
    CD = os.environ.get("CERTDIR", "Certs")            # Lean folder / module prefix (default: Certs)
    tree = json.load(open(src))["tree"]

    # states of all nodes
    state = {}
    ok = certcheck.check(k, certcheck.ROOT, tree,
                         on_node=lambda s, t: state.__setitem__(id(t), s))
    assert ok, "reference check failed"

    # choose cut points bottom-up
    cut = set()
    size = {}

    def measure(t):
        n = 1 + sum(measure(c) for c in children(t))
        if n >= CHUNK:
            cut.add(id(t))
            n = 1
        size[id(t)] = n
        return n
    measure(tree)
    cut.add(id(tree))

    chunks = []              # (id, lean term, child chunk ids)
    index = {}

    def render(t, top, kids):
        if not top and id(t) in cut:
            kids.append(id(t))
            return ".hole"
        tag = t[0]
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
        if tag == "WIN":
            ex = ", ".join(f"({p}, {w})" for p, w in t[2])
            return f"(.win {t[1]} [{ex}] {render(t[3], False, kids)})"
        if tag == "XSCAN":
            ex = ", ".join(f"({p}, {w})" for p, w in t[3])
            return f"(.xscan {t[1]} {t[2]} [{ex}] {render(t[4], False, kids)})"
        if tag == "SCAN":
            ex = []
            for e in t[2]:
                if e[0] == "d":
                    ex.append(f"(.d {e[1]} {e[2]})")
                else:
                    ex.append(f"(.w {e[1]} [" + ", ".join(str(w) for w in e[2]) + "])")
            return f"(.scan {t[1]} [" + ", ".join(ex) + f"] {render(t[3], False, kids)})"
        if tag == "UPW":
            return "(.upw [" + ", ".join(str(w) for w in t[1]) + "])"
        if tag == "LAST":
            w = t[1]
            if w[0] == "one":
                return "(.last .one)"
            if w[0] == "np":
                return f"(.last (.np {w[1]} {w[2]}))"
            return f"(.last (.pp {w[1]} {w[2]} {lean_pcert(w[3])}))"
        if tag == "TAILSTOP":
            raise SystemExit("certificate contains TAILSTOP")
        if tag == "JUMP":
            return f"(.jump {t[1]} {render(t[2], False, kids)})"
        if tag == "SPLIT":
            q, pc, gapw, ci, co = t[1:]
            g = "[" + ", ".join(map(str, gapw)) + "]"
            return (f"(.split {q} {lean_pcert(pc)} {g} {render(ci, False, kids)} "
                    f"{render(co, False, kids)})")
        if tag == "TYP":
            return f"(.typ {t[1]} {render(t[2], False, kids)} {render(t[3], False, kids)})"
        if tag == "FIX":
            p, e, ch, fc, rc = t[1:]
            if ch[0] == "OK":
                return (f"(.fixOk {p} {e} {lean_chain(ch)} {render(fc, False, kids)} "
                        f"{render(rc, False, kids)})")
            return f"(.fixBad {p} {e} {lean_chain(ch)} {render(rc, False, kids)})"
        raise ValueError(tag)

    order = []

    def collect(t):
        for c in children(t):
            collect(c)
        if id(t) in cut:
            order.append(t)
    collect(tree)                       # post-order: children chunks before parents

    for i, t in enumerate(order):
        index[id(t)] = i
    for t in order:
        kids = []
        term = render(t, True, kids)
        chunks.append((index[id(t)], term, [index[c] for c in kids], state[id(t)]))

    base = os.path.join(os.environ.get("OPN_LEAN", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "Opn")), CD, f"K{k}")
    os.makedirs(base, exist_ok=True)
    for f in os.listdir(base):
        os.remove(os.path.join(base, f))
    ns = f"Opn.Cert.K{k}" if CD == "Certs" else f"Opn.Cert.{CD}.K{k}"
    hdr = ["set_option maxRecDepth 1000000", "set_option maxHeartbeats 0", "",
           f"namespace {ns}", "open Opn.Cert", ""]
    # states of all chunk roots
    out = ["import Opn.Checker", ""] + hdr
    for i, _, _, st in chunks:
        out.append(f"noncomputable def st{i} : St := {lean_state(st)}")
    out.append(f"end {ns}")
    open(f"{base}/States.lean", "w").write("\n".join(out) + "\n")
    nfiles = (len(chunks) + PER_FILE - 1) // PER_FILE
    for fi in range(nfiles):
        part = chunks[fi * PER_FILE:(fi + 1) * PER_FILE]
        out = [f"import Opn.{CD}.K{k}.States", ""] + hdr
        for i, term, kids, st in part:
            out.append(f"noncomputable def T{i} : List St := [{', '.join(f'st{j}' for j in kids)}]")
            out.append(f"noncomputable def c{i} : Cert := {term}")
            out.append(f"theorem ok{i} : check {k} T{i} st{i} c{i} = true := by decide +kernel")
            out.append("")
        out.append(f"end {ns}")
        open(f"{base}/P{fi}.lean", "w").write("\n".join(out) + "\n")
    # assembly: chunks are in post-order, so children are proved first
    out = ["import Opn.Soundness"] + [f"import Opn.{CD}.K{k}.P{fi}" for fi in range(nfiles)] + [""]
    out += [f"namespace {ns}", "open Opn.Cert", ""]
    for i, _, kids, _ in chunks:
        hT = "allUnsat_nil"
        for j in reversed(kids):
            hT = f"(allUnsat_cons un{j} {hT})"
        out.append(f"theorem un{i} : ∀ N, ¬ Sat {k} st{i} N := check_sound {hT} c{i} st{i} ok{i}")
    r = index[id(tree)]
    out += ["", f"/-- No odd perfect number has exactly {k} distinct prime factors. -/",
            f"theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ {k} :=",
            f"  fun N ho hp hk => un{r} N (sat_root ho hp hk)", "", f"end {ns}"]
    open(f"{base}/Assembly.lean", "w").write("\n".join(out) + "\n")
    print(f"K{k}: {len(chunks)} chunks in {nfiles} files; root chunk {r}")


if __name__ == "__main__":
    main()
