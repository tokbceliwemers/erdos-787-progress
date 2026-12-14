"""One k=7 leaf, pure CDCL, executed as its own child process.

Usage: python working\one_leaf.py "[m,k,j,ul,uh]"   (JSON list, None allowed)
Prints one JSON line: status UNKNOWN/SAT/UNSAT plus timing.
"""

import json
import sys
import time

sys.path.insert(0, "code")
from pysat.solvers import Solver  # noqa: E402

import solve_k6_pos as sk  # noqa: E402


def main():
    task = tuple(json.loads(sys.argv[1]))
    t0 = time.time()
    triples, clauses, nvars = sk._encode_subcase(*task)
    enc = time.time() - t0
    sat = Solver(name="cd195", bootstrap_with=clauses)
    t1 = time.time()
    res = sat.solve()
    dt = time.time() - t1
    sat.delete()
    status = "SAT" if res else "UNSAT"
    print(json.dumps({"task": list(task), "status": status,
                      "encode_s": round(enc, 2), "solve_s": round(dt, 2),
                      "nvars": nvars, "nclauses": len(clauses)}), flush=True)


if __name__ == "__main__":
    main()
