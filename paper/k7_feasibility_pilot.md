# k=7 positive-feasibility pilot

**Run:** 2026-12-02, Tomsk time; 29m 06s wall total. **Scope:** bounded diagnostic only, not a complete proof run. The isolated driver reused `code/solve_k6_pos.py`'s `_encode_subcase` and `solve_subcase`; all generated artifacts are under the ignored `tmp/k7_pilot/` directory. No solver or proof source was changed.

## Controls

- **Environment:** Windows 10, Python 3.11.9, 16 logical CPUs, 23.9 GiB RAM; NumPy 2.4.6, PySAT 1.9.dev24, SciPy 1.16.3. `g++` built and loaded the exact C++ Gordan library. At most two pilot child processes ran concurrently.
- **Closed k=6 leaf:** `(m=22,k=6,j=None,uL=None,uH=None)` returned CDCL `UNSAT` in 1.163 s solver time (3.547 s child elapsed); 4,791 variables, 47,390 clauses, 703,915 DIMACS bytes; SHA-256 `8162ab7d4fb8d3db400b19ad0809feb50b65fb56371863590376a8e3d853eef9`. Zero Farkas cores were needed. No DRAT trace was requested, so this is a pipeline control, not a new independently checked proof.
- **Feasible 29-positive control:** The positive subsequence of checked `A59` is `[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,32,36,40,44,48,52,84]`. Its matching leaf is `(m=29,k=7,j=22,uL=3,uH=23)`: the fixed equations are `32+52=84`, `4+48=52`, and `36+48=84`. Assigning each equality/order literal from these exact integers and each edge from the resulting sum relation satisfies **all 156,836 clauses** and covers all 11,215 variables. Formula size is 585,561 literals / 3,786,418 DIMACS bytes; SHA-256 `a866c307b0f4cc00314fbd933e2eb6b14a504d30f8287464170e957302b872e6`. The solver-driven `solve_subcase` attempt on this known SAT leaf hit its 300 s child timeout; the explicit CNF witness check itself passed. This timeout is retained as a performance observation, not a failure of the host/CNF control.

## m=30 sample

Twelve leaves were selected across no-elimination, ordinary and special `j_elim`, maximal residual sets, and one-/two-selector leaves. Each ran in its own child with a hard 240 s timeout; no more than two children were active. `R` is the residual index-set size after the exclusions in the encoder. DIMACS byte counts and hashes identify each frozen formula.

| `j` | `uL` | `uH` | `|R|` | vars | clauses | DIMACS bytes | Outcome / elapsed | Formula SHA-256 |
|---:|---:|---:|---:|---:|---:|---:|---|---|
| None | None | None | 27 | 12,531 | 220,918 | 6,973,921 | timeout / 240.156 s | `982932d237eaa86f005b564d7d4af637639014326d0746af42fd1a46bc2636fb` |
| 0 | None | None | 26 | 12,505 | 205,913 | 6,044,892 | timeout / 240.172 s | `72dcb74c3203f1d418d26627b152d07384b3f3fbffb28b8f9244c93b21827d07` |
| 13 | None | None | 26 | 12,505 | 205,913 | 6,044,811 | timeout / 240.141 s | `f6ddfe5ee7d1b05197b9dcbcd1deae0119e515aa2724fb8d05ed3ee6f956482a` |
| 26 | None | None | 26 | 12,505 | 205,913 | 6,046,105 | timeout / 240.156 s | `10dbb2ffaa4643154b9eb3ce475d7eafc9a1beae9845a9a9ffa49a6980734dc0` |
| 27 (special) | None | None | 26 | 12,505 | 205,913 | 6,046,105 | timeout / 240.141 s | `8abf0540a1beb4526fd3624a6ff3816140a955746e631333b722f3a485ea88fc` |
| 13 | 0 | None | 25 | 12,480 | 193,213 | 5,258,489 | timeout / 240.157 s | `b2dfec3582fda4c8c99f5482dc69e9c6af039d4d893d235754af0e01950c32ce` |
| 13 | None | 26 | 25 | 12,480 | 193,213 | 5,259,658 | timeout / 240.171 s | `0e3b4e25a76e430e6c9fa9972a95c0a2e67719139b7b75977b9c618d742fa6b6` |
| 13 | 0 | 26 | 24 | 12,456 | 182,538 | 4,598,848 | timeout / 240.156 s | `f5e54ad1561dd9f3f188ead69ecfc7a2fd8f5d69b62b34dd536af6eceb47df68` |
| 0 | 1 | 26 | 24 | 12,456 | 182,538 | 4,598,631 | timeout / 240.188 s | `b1b30c04f5c911f0aa4914e6f0fc53cdb9cfff0026fb191044c111ca3b06efcd` |
| 26 | 0 | 25 | 24 | 12,456 | 182,538 | 4,599,960 | CDCL `UNSAT` / 0.113 s solver, 0.437 s child | `8b66131f5f9c510727c5d2fae4b3fc7c9e545f7c2f1bca0a872cd73fc1b3840d` |
| 27 (special) | 0 | 25 | 24 | 12,456 | 182,538 | 4,599,960 | timeout / 240.172 s | `384a515a7ece6f06adf65a9ebb31fa73e46d7acc07563be879ef223a4f42c5d9` |
| 20 | 5 | 24 | 24 | 12,456 | 182,538 | 4,598,842 | timeout / 240.156 s | `4694fa85563533677e2c344fca56aa5f68647757c083d952ad287888a418da8c` |

**Exact-core accounting:** the k=6 control and the one completed m=30 `UNSAT` returned zero Farkas cores. The 11 timed-out m=30 leaves and the timed-out solver-driven A59 control returned no final counters, so partial core counts/bytes are unavailable (not zero). No float-only exclusion was accepted; exact integer Farkas verification remained enabled. No DRAT traces were requested. The m=30 `UNSAT` is therefore only an operational observation on the formula hash above, not a newly certified theorem.

## Decision

**No-go for the full 10,990-leaf run on this unmodified path and two-worker budget.** Eleven of twelve deliberately varied m=30 leaves reached the 240 s cap; only one closed quickly, directly by CDCL with no Farkas cuts. The one-hour pilot cap was respected (combined wall 1,745.656 s), and all capped children were stopped. A naive extrapolation from this intentionally hard-skewed sample is not a forecast, but its throughput is plainly incompatible with a practical full run without substantial optimization or a different proof strategy.

This pilot found **no m=30 positive witness** and does not establish that none exists. The checked 59-element host still supplies the lower bound; the sign-split/deleting-smallest-positive route remains unresolved by these sampled leaves. None of these solver statuses changes the theorem state.
