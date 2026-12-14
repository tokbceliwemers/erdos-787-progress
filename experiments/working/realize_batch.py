"""Run realize_leaf.py on several tasks in parallel, hard-capped, saving output.

Any REAL hit is written to working/out/ and echoed. Tasks are JSON lists.
"""

import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

TASKS = [
    [30, 7, None, 0, 20],
    [30, 7, None, 1, 24],
]
BUDGET = int(sys.argv[1]) if len(sys.argv) > 1 else 300
WORKERS = int(sys.argv[2]) if len(sys.argv) > 2 else 2

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)


def run_one(task):
    t0 = time.time()
    try:
        res = subprocess.run([sys.executable, "working/realize_leaf.py", json.dumps(task), str(BUDGET)],
                             capture_output=True, text=True, timeout=BUDGET + 60)
        out = res.stdout.strip().splitlines()[-1] if res.stdout.strip() else ""
        return task, out, round(time.time() - t0, 1)
    except subprocess.TimeoutExpired:
        return task, "KILLED_TIMEOUT", round(time.time() - t0, 1)


def main():
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(run_one, t) for t in TASKS]
        for f in as_completed(futs):
            task, out, dt = f.result()
            row = {"task": task, "output": out, "wall": dt}
            print(json.dumps(row), flush=True)
            with open(os.path.join(OUT, "realize_batch.jsonl"), "a", encoding="utf-8") as fh:
                fh.write(json.dumps(row) + "\n")


if __name__ == "__main__":
    main()
