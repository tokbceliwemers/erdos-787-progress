# Mesoscopic toys (Round2 R2-D) — scaling only, lambda~12 caveat

| family | n_X | |Y| | D_unif(X) | D_unif(Y) | Rmax_X/n | alpha_lb | how | alpha/ell | alpha/log2n |
|---|---|---|---|---|---|---|---|---|---|
| PER-align-nested | 768 | 240 | 2.2451 | 2.2054 | 1.0 | 146 | window_frac0.5_start0.0 | 9.125 | 15.232 |
| PER-randint-nested | 768 | 240 | 2.2451 | 5.5874 | 1.0 | 50 | window_frac0.5_start0.75 | 3.125 | 5.217 |
| PER-randsub-nested(micro) | 768 | 242 | 2.2451 | 7.1166 | 1.0 | 44 | window_frac0.5_start0.0 | 2.75 | 4.591 |
| PER-poolrandom | 768 | 259 | 2.2451 | 6.8275 | 1.0 | 104 | gap_between(2631,3024)_exact_by_gap_lemma | 6.5 | 10.85 |
| JIT16-poolrandom | 768 | 260 | 3.323 | 8.0916 | 0.6979 | 120 | window_frac0.25_start0.0 | 7.5 | 12.52 |
| JIT16-nestedrandint | 768 | 240 | 3.323 | 8.0711 | 0.6979 | 86 | window_frac0.5_start0.5 | 5.375 | 8.972 |
| JIT48-poolrandom | 768 | 259 | 5.5603 | 10.4994 | 0.362 | 132 | window_frac0.5_start0.0 | 8.25 | 13.772 |
| JIT48-nestedrandint | 768 | 240 | 5.5603 | 13.2315 | 0.362 | 91 | window_frac0.5_start0.25 | 5.688 | 9.494 |
| RANDPOS-poolrandom | 768 | 260 | 15.1862 | 22.995 | 0.1927 | 189 | window_frac0.5_start0.0 | 11.812 | 19.718 |
| CLUSTER2-phi50 | 768 | 257 | 2.9916 | 12.6386 | 1.0 | 102 | window_frac0.5_start0.5 | 6.375 | 10.642 |
| CLUSTER2-phi15 | 768 | 257 | 2.9916 | 6.2897 | 1.0 | 175 | window_frac0.5_start0.0 | 10.938 | 18.258 |
| CLUSTER4-phi50 | 1536 | 515 | 5.1284 | 33.4059 | 0.5 | 127 | window_frac0.5_start0.0 | 7.938 | 11.998 |
| CLUSTER4-phi15 | 1536 | 512 | 5.1284 | 26.5797 | 0.5 | 269 | window_frac0.25_start0.0 | 16.812 | 25.413 |
| GAP2-poolrandom | 768 | 260 | 3.2965 | 12.3805 | 1.0 | 129 | window_frac0.25_start0.0 | 8.062 | 13.459 |
| GAP2-poolTOP | 768 | 260 | 3.2965 | 3.1863 | 1.0 | 192 | gap_between(-1,3013)_exact_by_gap_lemma | 12.0 | 20.031 |
| GAP2-nestedrandint | 768 | 240 | 3.2965 | 7.3282 | 1.0 | 79 | window_frac0.5_start0.25 | 4.938 | 8.242 |
| MULTISCALE-nested | 1536 | 549 | 6.7835 | 13.5688 | 0.5 | 227 | window_frac0.5_start0.75 | 7.094 | 21.446 |
| MS-scale8-alone | 768 | - | 2.2324 | - | 1.0 | - | scale-alone | - | - |
| MS-scale32-alone | 384 | - | 2.2411 | - | 1.0 | - | scale-alone | - | - |
| MS-scale128-alone | 384 | - | 2.1315 | - | 1.0 | - | scale-alone | - | - |
