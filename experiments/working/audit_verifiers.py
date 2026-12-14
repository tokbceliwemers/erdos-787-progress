"""Independent audit: run every code/verify_*.py calibration/barrier verifier.

verify_all.py only runs verify_ruzsa_calibration.py; this checks all of them
and records pass/fail with output tails.
"""

import glob
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CODE = os.path.join(ROOT, "code")
TIMEOUT = int(os.environ.get("AUDIT_TIMEOUT", "600"))


def main():
    scripts = sorted(glob.glob(os.path.join(CODE, "verify_*.py")))
    only = sys.argv[1:] if len(sys.argv) > 1 else None
    rows = []
    for path in scripts:
        name = os.path.basename(path)
        if only and not any(o in name for o in only):
            continue
        t0 = time.time()
        try:
            res = subprocess.run([sys.executable, path], cwd=ROOT, text=True,
                                 capture_output=True, timeout=TIMEOUT)
            status = "PASS" if res.returncode == 0 else "FAIL"
            tail = (res.stdout or "").strip().splitlines()[-3:]
            err = (res.stderr or "").strip().splitlines()[-3:] if res.returncode != 0 else []
        except subprocess.TimeoutExpired:
            status, tail, err = "TIMEOUT", [], []
        dt = round(time.time() - t0, 2)
        row = {"script": name, "status": status, "seconds": dt,
               "tail": tail, "stderr_tail": err}
        rows.append(row)
        print(json.dumps(row), flush=True)
    failures = [r for r in rows if r["status"] != "PASS"]
    print(f"\nAUDIT SUMMARY: {len(rows) - len(failures)}/{len(rows)} passed")
    for r in failures:
        print(f"  {r['status']}: {r['script']}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
