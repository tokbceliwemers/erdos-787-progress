# AP+point / periodic-block families [Numerical; optimiser heuristic, exact-alpha labelled]

Dfit constant (AP m256): 1.066

| family | n | span | maxgap | R | n2/R | D_unif | D_cand(heur) | Wlb_unif | Wcand(heur) | mass_special |
|---|---|---|---|---|---|---|---|---|---|---|
| interval_m64 | 64 | 64 | 0 | 64 | 64.0 | 1.50 | 2.611204515002368 | 96.0 | 110.50546110492014 | None |
| interval_m128 | 128 | 128 | 0 | 128 | 128.0 | 1.50 | 2.8492088902982715 | 192.0 | 221.8788832845551 | None |
| interval_m256 | 256 | 256 | 0 | 256 | 256.0 | 1.50 | 3.06382777484227 | 384.0 | 444.6220950465216 | None |
| APstep8_m64_plus_midpoint | 65 | 505 | 7 | 64 | 66.0 | 1.57 | 4.3491847711834275 | 101.9 | 145.24759985517505 | 0.12378889537048914 |
| APstep8_m128_plus_midpoint | 129 | 1017 | 7 | 128 | 130.0 | 1.53 | 5.394299378019016 | 198.0 | 282.3558930055845 | 0.10625722592126735 |
| APstep8_m256_plus_midpoint | 257 | 2041 | 7 | 256 | 258.0 | 1.52 | 6.778074161857091 | 390.0 | 549.2522375572426 | 0.09039066523473895 |
| interval_m64_plus_far3m | 65 | 193 | 128 | 64 | 66.0 | 1.57 | 5.082290975558636 | 102.0 | 154.0404945690683 | 0.13968566650620567 |
| interval_m128_plus_far3m | 129 | 385 | 256 | 128 | 130.0 | 1.53 | 6.298744537597132 | 198.0 | 296.06789645656664 | 0.11778364415864662 |
| interval_m256_plus_far3m | 257 | 769 | 512 | 256 | 258.0 | 1.52 | 7.840925473737513 | 390.0 | 569.8812410252473 | 0.09854715666311496 |
| periodic_blocks_ell16_P64_k4 | 64 | 208 | 48 | 64 | 64.0 | 2.18 | 3.4436575192618175 | 139.4 | 165.00930648281454 | None |
| periodic_blocks_ell16_P64_k8 | 128 | 464 | 48 | 128 | 128.0 | 2.23 | 3.997377057252808 | 285.2 | 352.4466250913771 | None |
| periodic_blocks_ell16_P64_k16 | 256 | 976 | 48 | 256 | 256.0 | 2.24 | 4.519547582961912 | 573.8 | 727.8774228977297 | None |
| twoAP_steps8_9_m96 | 182 | 859 | 8 | 171 | 193.7 | 3.92 | 7.406286266632043 | 713.0 | 910.7874562566802 | None |
| twoAP_steps8_9_m192 | 363 | 1723 | 8 | 341 | 386.4 | 3.92 | 8.199682483590447 | 1422.7 | 1838.976480109419 | None |

Exact alpha small cases (CP-SAT):
- interval384_to_APstep8pluspoint: {'alpha_exact_or_lb': 159, 'status': 'OPTIMAL', 'n_edges': 4771, 'n_vertices': 384} residue_lb=24
- mainresidue_source_to_APstep8pluspoint: {'alpha_exact_or_lb': 15, 'status': 'OPTIMAL', 'n_edges': 1174, 'n_vertices': 96} residue_lb=0
- interval384_to_pureAPstep8: {'alpha_exact_or_lb': 170, 'status': 'OPTIMAL', 'n_edges': 4584, 'n_vertices': 384} residue_lb=24

Analytic scaling (log10; heuristic D fit):
- lam=1e+02: log10N=43.1 log10nAP=16.72 log10thr=30.23 log10Dest2=11.20 log10(s/2)=26.11 log10Gt=504.00 log10(2sA)=32.71
- lam=1e+04: log10N=4342.6 log10nAP=4292.24 log10thr=4317.74 log10Dest2=2861.55 log10(s/2)=50.11 log10Gt=1968.00 log10(2sA)=62.71
- lam=1e+06: log10N=434294.2 log10nAP=434219.77 log10thr=434257.28 log10Dest2=289479.90 log10(s/2)=74.11 log10Gt=4392.00 log10(2sA)=92.71
- lam=1e+08: log10N=43429447.9 log10nAP=43429349.48 log10thr=43429398.99 log10Dest2=28952899.71 log10(s/2)=98.11 log10Gt=7752.00 log10(2sA)=122.71
