# Round 3 R3-B numerics summary [Numerical-exact / Toy as labelled]

Scripts: `../scripts/two_ap.py`, `kap_counterexample.py`, `combined_small.py`, `hybrid_B.py`.
$B_s$ exact integer counts; energies exact-FFT. Toy $A_{\rm cap}$ is **not**
literal $C\lambda^3$ (see ML3-EXTRACT.md §7).

## Two-AP (`two_ap.json`)
Exact identity $B_{s_1s_2}=(s_1{+}s_2{-}1)(N/s+2)+2(s{-}s_1{-}s_2{+}1)A$ all cases.
| case | $B_s/(2n)$ | $B_s/(n{+}2sA)$ | $s\le n/4A$ | $D_{\rm unif}$ |
|---|---|---|---|---|
| 8,9,A=3,N=10080 | 0.582 | 0.976 | yes | 3.90 |
| 12,13,A=4,N=156000 | 0.523 | 0.994 | yes | 4.40 |
| 20,21,A=5,N=420000 | 0.549 | 0.993 | yes | 4.91 |
| 101,103,A=12 (crossover) | 26.67 | 0.982 | no | 5.74 |

ML3 §4.3 claim $2n+2sA$ overcounts occupied term by $\approx n$ (factor-2 error).

## $k$-AP (fixed density $\delta=0.01$, $N=2e6$, $A_{\rm cap}\approx2.15$ toy)
| $k$ | $\min_{s\le n/4A}B_s/(2n)$ (exact scan) | argmin | $D_{\rm unif}$ | $D_{\rm unif}/k^2$ |
|---|---|---|---|---|
| 2 | 1.327 | $p_1$ | 5.87 | 1.47 |
| 3 | 1.630 | $p_1$ | 12.65 | 1.41 |
| 4 | 1.772 | $p_1$ | 21.15 | 1.32 |
| 5 | 1.868 | $p_1$ | 30.73 | 1.23 |
| 6 | 1.938 | $p_1$ | 40.64 | 1.13 |
Product of primes $>$ budget in all cases. $D_{\rm low}\ge D_{\rm unif}$ (proved in MD).
Crossover case (B): $k=4$, primes 31/37/41/43, $\min B_s/(2n)=4.33$.

## Combined small case (exact $\alpha$)
$X=[0,384)$, $Y=$ AP$_8\cup\{196\}$: exact $\alpha=159$ (CP-SAT OPTIMAL);
per-class Cap-PR threshold $A_0=24$; combined (partition $\{1,2,3\},\{5,6,7\},\{0,4\}$)
threshold $142$; independent set residues $\{1,2,3\}\bmod 8$ size 144 verified.

## Hybrid (toy)
Blocks+backbone $q=0.03$, $N=20000$, $A_{\rm cap}=10$: $\min B_s/(2n)=3.94$,
$W_{\rm lb,unif}/{\rm thr}_{\rm toy}=371$ (SparseCl fires; EXT premises fail).
