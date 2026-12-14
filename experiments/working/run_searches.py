"""Launch several targeted k=7 searches in parallel and report the best."""

import subprocess
import sys
import time

SEEDS = 12
SECONDS = 180

procs = []
for s in range(1, SEEDS + 1):
    procs.append((s, subprocess.Popen([sys.executable, "working/search_30pos_targeted.py",
                                      str(SECONDS), str(s)],
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)))
t0 = time.time()
best = None
for s, p in procs:
    out, _ = p.communicate()
    first = out.strip().splitlines()[0] if out.strip() else "no output"
    print(f"seed {s}: {first}", flush=True)
    if "best_M=" in first:
        m = int(first.split("best_M=")[1].split()[0])
        if best is None or m < best[0]:
            best = (m, out.strip().splitlines()[1] if len(out.strip().splitlines()) > 1 else "")
print(f"wall={round(time.time() - t0, 1)}s best={best}")
