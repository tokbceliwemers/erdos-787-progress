# Hybrid toy cluster/gap data (N=8000,q=0.08,rho=3,seed 20261215) [Numerical]

lambda=9.680 A_toy=907.1 thr_literal=0.0012 (<1: literal comparison vacuous)

| i | n | ratio | span | maxgap | R | n2/R | D_unif | Wlb_unif/N | bb_Wlb/N (span) | blk_Wlb/N | clusters G=32 (k,max_n) | clusters G=512 (k,max_n) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 8000 | None | 8000 | 0 | 8000 | 8000.0 | 1.50 | 1.500 | 0.000 (span None) | 1.500 | (1,8000) | (1,8000) |
| 1 | 3070 | 0.38375 | 7689 | 67 | 2704 | 3485.5 | 2.46 | 0.943 | 1.393 (span 7689) | 0.666 | (24,1355) | (1,3070) |
| 2 | 1405 | 0.4576547231270358 | 7361 | 67 | 934 | 2113.5 | 4.70 | 0.825 | 1.309 (span 7361) | 0.222 | (30,495) | (1,1405) |
| 3 | 841 | 0.598576512455516 | 7099 | 64 | 344 | 2056.0 | 10.07 | 1.058 | 1.247 (span 7099) | 0.074 | (31,190) | (1,841) |
| 4 | 625 | 0.7431629013079667 | 6760 | 70 | 144 | 2712.7 | 15.00 | 1.172 | 1.179 (span 6760) | 0.024 | (32,87) | (1,625) |
| 5 | 540 | 0.864 | 6405 | 77 | 84 | 3471.4 | 16.72 | 1.129 | 1.118 (span 6405) | 0.008 | (28,57) | (1,540) |

Steps (alpha_lb rigorous lower bounds only):

- step 0: nX=8000 nY=3070 ratio=0.384 alpha_lb=159 (gap 159, residue 0)
- step 1: nX=3070 nY=1405 ratio=0.458 alpha_lb=64 (gap 64, residue 0)
- step 2: nX=1405 nY=841 ratio=0.599 alpha_lb=81 (gap 42, residue 0)
- step 3: nX=841 nY=625 ratio=0.743 alpha_lb=70 (gap 46, residue 0)
- step 4: nX=625 nY=540 ratio=0.864 alpha_lb=69 (gap 17, residue 0)
