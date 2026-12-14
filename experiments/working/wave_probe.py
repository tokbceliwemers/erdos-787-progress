"""Run one k=7 wave in parallel child processes, each hard-killed at a limit.

Measures how many of the j=None wave's tasks close by pure CDCL within LIMIT
seconds, using 14 workers. Bounded total wall = tasks * LIMIT / workers.
"""

import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

sys.path.insert(0, "code")
import solve_k6_pos as sk  # noqa: E402

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 30.0
WORKERS = int(sys.argv[2]) if len(sys.argv) > 2 else 14
J = None if len(sys.argv) <= 3 else int(sys.argv[3])


def run_one(task):
    t0 = time.time()
    try:
        res = subprocess.run([sys.executable, "working/one_leaf.py", json.dumps(list(task))],
                             capture_output=True, text=True, timeout=LIMIT)
        elapsed = time.time() - t0
        if res.returncode == 0 and res.stdout.strip():
            row = json.loads(res.stdout.strip().splitlines()[-1])
            row["wall"] = round(elapsed, 2)
            return row
        return {"task": list(task), "status": "ERROR", "wall": round(elapsed, 2),
                "stderr": res.stderr[-300:]}
    except subprocess.TimeoutExpired:
        return {"task": list(task), "status": "TIMEOUT", "wall": round(time.time() - t0, 2)}


def main():
    tasks = sk.build_tasks_for_case(30, 7, J)
    print(f"wave j={J}: {len(tasks)} tasks, limit {LIMIT}s, workers {WORKERS}", flush=True)
    t0 = time.time()
    counts = {}
    rows = []
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(run_one, t) for t in tasks]
        for f in as_completed(futs):
            r = f.result()
            rows.append(r)
            counts[r["status"]] = counts.get(r["status"], 0) + 1
    unsat = [r for r in rows if r["status"] == "UNSAT"]
    sat = [r for r in rows if r["status"] == "SAT"]
    print(json.dumps({"counts": counts, "wall": round(time.time() - t0, 1),
                      "unsat_max_s": max((r["wall"] for r in unsat), default=None),
                      "sat": sat[:3]}), flush=True)


if __name__ == "__main__":
    main()
