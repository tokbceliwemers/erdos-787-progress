"""Crossover test for G3 concentration: block size b vs Sidon size s.
Prediction (note Sec.4): Sidon wins minimiser iff s^2 >> b (E_Sidon~4/s^2
vs E_block~1.5/b); at literal t_R scale b~n_t>>A^6~s^2 for s~A^3, so block
should win and D* collapses to O(1)."""
import json, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_dstar import analyse, sidon_set
rng = np.random.default_rng(20261215)
results = []
for b, s in ((800, 25), (120, 60), (800, 60)):
    S = sidon_set(100000, 20000, s, rng)
    F = sorted(set(range(b)) | set(S))
    results.append(analyse(f"S3x-block{b}+Sidon{s}", F))
(HERE.parent/"results"/"crossover.json").write_text(json.dumps(results, indent=2))
print("done")
