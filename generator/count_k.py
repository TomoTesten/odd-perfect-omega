#!/usr/bin/env python3
"""Exact node count of the certificate tree for a given k, with memory kept low.

The tree is never stored: CountGen.node returns None, so memory holds only the current search path.
The caches are bounded. Work is balanced dynamically: a worker counts a subtree up to BUDGET nodes,
then hands the unexplored states back to the queue as new tasks.
Each worker gets a hard address-space limit (RLIMIT_AS), so a runaway worker dies instead of the machine.
Progress is appended to a log and the pending task queue is checkpointed, so a killed run can be inspected.
Usage: count_k.py K WORKERS [BUDGET] [MEM_GB_PER_WORKER]
"""
import os, sys, time, resource, pickle
from functools import lru_cache
from multiprocessing import Pool

sys.setrecursionlimit(1000000)
import certgen_exp as cg

for name in ("sig", "h", "pcert_try", "split_factor"):
    f = getattr(cg, name)
    setattr(cg, name, lru_cache(maxsize=1 << 16)(getattr(f, "__wrapped__", f)))

BUDGET = 200000


class CountGen(cg.Gen):
    def __init__(self, k, budget):
        super().__init__(k)
        self.budget = budget
        self.defer = []

    def node(self, K, A, q0):
        if self.nodes >= self.budget:          # not counted here: counted when the deferred task runs
            self.defer.append((dict(K), tuple(A), q0))
            return None
        super().node(K, A, q0)
        return None


def init_worker(mem_gb):
    lim = int(mem_gb * 2**30)
    resource.setrlimit(resource.RLIMIT_AS, (lim, lim))
    os.nice(19)


def work(args):
    k, st, budget = args
    G = CountGen(k, budget)
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        G.node(*st)
    return G.nodes, G.unresolved, G.tags, G.defer


if __name__ == "__main__":
    k, P = int(sys.argv[1]), int(sys.argv[2])
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else BUDGET
    mem = float(sys.argv[4]) if len(sys.argv) > 4 else 2.0
    log = open(f"count_k{k}.log", "a")
    def say(s):
        log.write(s + "\n"); log.flush(); print(s, flush=True)
    say(f"start k={k} workers={P} budget={budget} mem/worker={mem}GB cap={cg.CAP} up={cg.UPMODE} {time.ctime()}")
    t0 = time.time(); tot = 0; un = 0; tags = {}; done = 0; last = 0
    pending = [({}, (), 3)]
    ck = f"count_k{k}.ckpt.pkl"
    if os.environ.get("RESUME") and os.path.exists(ck):
        d = pickle.load(open(ck, "rb"))
        pending, tot, un, tags, done = d["pending"], d["tot"], d["un"], d["tags"], d["done"]
        say(f"resumed from {ck}: nodes={tot:,} tasks_done={done} pending={len(pending)}")
    with Pool(P, initializer=init_worker, initargs=(mem,)) as pool:
        inflight = []
        while pending or inflight:
            while pending and len(inflight) < 4 * P:
                st = pending.pop()
                inflight.append((st, pool.apply_async(work, ((k, st, budget),))))
            still = []
            for st, r in inflight:
                if r.ready():
                    n, u, tg, d = r.get()
                    tot += n; un += u; done += 1; pending.extend(d)
                    for a, b in tg.items(): tags[a] = tags.get(a, 0) + b
                else:
                    still.append((st, r))
            inflight = still
            if time.time() - last > 60:
                last = time.time()
                say(f"  {time.time()-t0:7.0f}s nodes={tot:,} tasks_done={done} pending={len(pending)} unresolved={un}")
                # in-flight states are saved as pending: their nodes are not yet in tot, so a resume re-runs them
                snap = {"pending": pending + [st for st, _ in inflight], "tot": tot, "un": un, "tags": dict(tags), "done": done}
                with open(ck + ".tmp", "wb") as fh:
                    pickle.dump(snap, fh)
                os.replace(ck + ".tmp", ck)
            time.sleep(0.2)
    say(f"DONE k={k} nodes={tot:,} unresolved={un} tags={tags} time={time.time()-t0:.0f}s")
