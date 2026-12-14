"""For a given task, search CNF models and test each with the exact
real-feasibility checker; if a real host is found, compute its M(A) exactly.

This mirrors solve_subcase but adds an independent M(A) check on any
realized host (exact MIS, not the encoder's own reasoning).
"""

import json
import sys
import time

sys.path.insert(0, ".")
sys.path.insert(0, "code")
from exact_indep import M  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

import solve_k6_pos as sk  # noqa: E402


def main():
    task = tuple(json.loads(sys.argv[1]))
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 120.0
    m, k, j_elim, u_low, u_high = task
    t0 = time.time()
    triples, clauses, nvars = sk._encode_subcase(*task)
    sat = Solver(name="cd195", bootstrap_with=clauses)
    ntriples = len(triples)
    attempts = 0
    while sat.solve():
        attempts += 1
        if time.time() - t0 > budget:
            print(json.dumps({"task": list(task), "status": "BUDGET", "attempts": attempts}), flush=True)
            return
        model = sat.get_model()
        mask = [model[3 * i] > 0 for i in range(ntriples)]
        ae_arr = [triples[i] for i in range(ntriples) if mask[i]]
        is_sat, vals = sk._check_real_feasible(m, ae_arr)
        if is_sat:
            from fractions import Fraction
            import math
            fr = [Fraction(v) for v in vals]
            den = 1
            for q in fr:
                den = den * q.denominator // math.gcd(den, q.denominator)
            host = sorted(int(q * den) for q in fr)
            mm = M(host)
            print(json.dumps({"task": list(task), "status": "REAL", "attempts": attempts,
                              "host_rational": [str(q) for q in fr],
                              "host_scaled": host, "M_exact": mm}), flush=True)
            return
        # spurious: block this exact eq set and continue
        blocking = [-(3 * i + 1) for i in range(ntriples) if mask[i]]
        sat.add_clause(blocking) if blocking else None
        if not blocking:
            break
    print(json.dumps({"task": list(task), "status": "NO_REAL_MODEL_LEFT",
                      "attempts": attempts}), flush=True)


if __name__ == "__main__":
    main()
