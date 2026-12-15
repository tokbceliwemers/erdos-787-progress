# Analytic table (C=1, A=lambda^3) [Checked computation]

dichotomy algebra OK on 200k random grid points

| lambda | t_R | h_P1 | h/t_R | T_nec=log2(32A) | T_nec/t_R | T_suff~.5log2lam/t_R | T_heur/t_R |
|---|---|---|---|---|---|---|---|
| 1e+01 | 48 | 0 | 0.0000 | 15.75 | 0.3282 | 0.0373 | 0.1494 |
| 2e+02 | 96 | 1 | 0.0104 | 27.93 | 0.2910 | 0.0398 | 0.1592 |
| 1e+04 | 164 | 2 | 0.0122 | 44.86 | 0.2736 | 0.0405 | 0.1620 |
| 1e+08 | 323 | 4 | 0.0124 | 84.73 | 0.2623 | 0.0411 | 0.1646 |
| 1e+12 | 483 | 6 | 0.0124 | 124.59 | 0.2579 | 0.0413 | 0.1651 |
| 1e+16 | 642 | 8 | 0.0125 | 164.45 | 0.2562 | 0.0414 | 0.1656 |

Limits: h_phase1/t_R -> ln2/(48 ln3) = 0.0131; T_nec/t_R -> 3/12 = 0.2500; T_suff_opt/t_R -> 0.5/12 = 0.0417; T_heuristic/t_R -> 2/12 = 0.1667

Rho-scan (sufficient probe, beta=1/2):
- lambda=1e+08: best rho=2.01, f=0.0045, i_max=20.94 steps (vs 0.5*log2(lambda)=13.29)
- lambda=1e+16: best rho=2.01, f=0.0045, i_max=34.13 steps (vs 0.5*log2(lambda)=26.58)
