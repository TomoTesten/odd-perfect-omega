#!/usr/bin/env python3
"""Distributed certificate generation for large k (tasks with HOLE leaves).

A task is a state in Lean form (K = tuple of (p, fixd, e, t), A = tuple, q0). A worker generates
the subtree from that state with a node budget; children beyond the budget become ["HOLE"].
The mirror checker certcheck.py then re-checks the subtree (every HOLE accepted) and records the
states at the HOLE leaves exactly as the Lean checker computes them; these become child tasks.

Output in OUT/: t{id}.json.gz = {"id", "k", "root", "tree"}, tasks.jsonl (one line per finished
task: {"id", "nodes", "holes": [[state, child id], ...]}), ckpt.pkl (resume with RESUME=1).
Rule options come from the environment, as for certgen_exp.py.
Usage: certpipe.py K WORKERS BUDGET OUT [MEM_GB]
"""
import contextlib
import gzip
import io
import json
import os
import pickle
import resource
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(1_000_000)
import certgen_exp as cg  # noqa: E402
import certcheck  # noqa: E402


def lean_to_gen(st):
    K, A, q0 = st
    Kd = {}
    for p, f, e, t in K:
        Kd[p] = ('fix', e, t == 1) if f else ('open', e, t)
    return Kd, tuple(A), q0


def freeze(st):
    K, A, q0 = st
    return (tuple(tuple(x) for x in K), tuple(A), q0)


class TaskGen(cg.Gen):
    def __init__(self, k, budget):
        super().__init__(k)
        self.budget = budget

    def node(self, K, A, q0):
        if self.nodes >= self.budget:
            return ["HOLE"]
        return super().node(K, A, q0)


class AnyT:
    def __contains__(self, x):
        return True


def init_worker(mem_gb):
    lim = int(mem_gb * 2 ** 30)
    resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    os.nice(19)


def work(args):
    k, tid, st, budget, out = args
    G = TaskGen(k, budget)
    with contextlib.redirect_stdout(io.StringIO()):
        tree = G.node(*lean_to_gen(st))
    holes = []

    def on_node(s, t):
        if t[0] == "HOLE":
            holes.append(freeze(s))
    ok = certcheck.check(k, st, tree, T=AnyT(), on_node=on_node)
    if not ok:
        raise RuntimeError(f"mirror check failed for task {tid}")
    with gzip.open(f"{out}/t{tid}.json.gz.tmp", "wt") as fh:
        json.dump({"id": tid, "k": k, "root": st, "tree": tree}, fh, separators=(",", ":"), default=int)
    os.replace(f"{out}/t{tid}.json.gz.tmp", f"{out}/t{tid}.json.gz")
    return tid, G.nodes, G.unresolved, holes, G.tags


def main():
    k, P, budget, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    mem = float(sys.argv[5]) if len(sys.argv) > 5 else 2.0
    os.makedirs(out, exist_ok=True)
    log = open(f"{out}/pipe.log", "a")

    def say(s):
        log.write(s + "\n"); log.flush(); print(s, flush=True)
    ck = f"{out}/ckpt.pkl"
    if os.environ.get("RESUME") and os.path.exists(ck):
        d = pickle.load(open(ck, "rb"))
        pending, ids, nxt, tot, un, tags, done = (d["pending"], d["ids"], d["nxt"], d["tot"], d["un"],
                                                   d["tags"], d["done"])
        say(f"resumed: tasks={done} nodes={tot:,} pending={len(pending)}")
    else:
        root = freeze(certcheck.ROOT)
        pending, ids, nxt, tot, un, tags, done = [(0, root)], {root: 0}, 1, 0, 0, {}, 0
        open(f"{out}/tasks.jsonl", "w").close()
    say(f"start k={k} workers={P} budget={budget} {time.ctime()}")
    t0 = time.time(); last = 0
    idx = open(f"{out}/tasks.jsonl", "a")
    with Pool(P, initializer=init_worker, initargs=(mem,)) as pool:
        inflight = []
        while pending or inflight:
            while pending and len(inflight) < 4 * P:
                tid, st = pending.pop()
                inflight.append((tid, st, pool.apply_async(work, ((k, tid, st, budget, out),))))
            still = []
            for tid, st, r in inflight:
                if r.ready():
                    _, n, u, holes, tg = r.get()
                    for h in holes:
                        if h not in ids:
                            ids[h] = nxt; pending.append((nxt, h)); nxt += 1
                    idx.write(json.dumps({"id": tid, "nodes": n, "holes": [[h, ids[h]] for h in holes]},
                                         separators=(",", ":")) + "\n"); idx.flush()
                    tot += n; un += u; done += 1
                    for a, b in tg.items():
                        tags[a] = tags.get(a, 0) + b
                else:
                    still.append((tid, st, r))
            inflight = still
            if time.time() - last > 60:
                last = time.time()
                say(f"  {time.time()-t0:7.0f}s nodes={tot:,} tasks={done} pending={len(pending)} unresolved={un}")
                snap = {"pending": pending + [(tid, st) for tid, st, _ in inflight], "ids": ids, "nxt": nxt,
                        "tot": tot, "un": un, "tags": dict(tags), "done": done}
                with open(ck + ".tmp", "wb") as fh:
                    pickle.dump(snap, fh)
                os.replace(ck + ".tmp", ck)
            time.sleep(0.2)
    say(f"DONE k={k} nodes={tot:,} tasks={done} unresolved={un} tags={tags} time={time.time()-t0:.0f}s")


if __name__ == "__main__":
    main()
