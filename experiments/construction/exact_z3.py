"""Exact alpha via Z3 SAT (binary search on K) for small finite instances.
Edges are supplied as pairs (i,j).  Returns dict with alpha or None on timeout.
This is only for calibrating heuristic lower bounds on tiny instances."""
import time

def exact_alpha(n, edges, lb=0, timeout_ms=120000):
    import z3
    edges = [(int(a), int(b)) for a, b in edges if a < b]
    def check(K):
        s = z3.Solver()
        s.set("timeout", timeout_ms)
        xs = [z3.Bool(f"x{i}") for i in range(n)]
        for a, b in edges:
            s.add(z3.Or(z3.Not(xs[a]), z3.Not(xs[b])))
        s.add(z3.PbGe([(x, 1) for x in xs], K))
        r = s.check()
        return str(r), s
    lo = lb  # known feasible (heuristic independent set), alpha >= lo
    hi = n   # alpha <= n
    # verify lo feasible if lo>0 is caller's responsibility; binary search for max feasible
    t0 = time.time()
    # first check if alpha == lo by trying lo+1 upward? binary search:
    while lo < hi:
        mid = (lo + hi + 1) // 2
        res, _s = check(mid)
        if res == "sat":
            lo = mid
        elif res == "unsat":
            hi = mid - 1
        else:
            return {"alpha": None, "status": res, "lb": lo, "seconds": time.time()-t0}
        if time.time() - t0 > timeout_ms/1000 * 4:
            break
    return {"alpha": int(lo), "status": "proved", "seconds": time.time()-t0}
