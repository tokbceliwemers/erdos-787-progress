# Candidate mechanisms (toy scale) [Numerical]

D_uniform/Wlb are for uniform candidate p on the finite set (exact formulas).
alpha_lb is a rigorous lower bound only. D_cand from optimizer is heuristic.

## 1. Bernoulli(delta) subsets of [8000]: D_unif vs 1.5/delta
| delta | n | D_unif | 1.5/delta | Rmax/n | Wlb/span |
|---|---|---|---|---|---|
| 0.5 | 4027 | 2.98 | 3.0 | 0.522 | 1.502 |
| 0.25 | 2007 | 5.94 | 6.0 | 0.283 | 1.493 |
| 0.1 | 872 | 13.35 | 15.0 | 0.157 | 1.456 |
| 0.03 | 221 | 36.73 | 50.0 | 0.081 | 1.015 |
| 0.01 | 73 | 30.64 | 150.0 | 0.082 | 0.286 |

## 2. Inhomogeneous density vs homogeneous (same n approx)
| case | n | D_unif | sumset/n | Rmax/n |
|---|---|---|---|---|
| homogeneous q=0.0545 | 442 | 24.60 | 33.59 | 0.100 |
| inhomogeneous q=0.5 on 10% + 0.005 else | 470 | 3.63 | 18.71 | 0.528 |
| inhomogeneous q=0.2/0.02 halves | 877 | 8.59 | 14.85 | 0.235 |

## 3. Mesoscopic blocks (span 8000): periodic vs random positions
| case | n | D_unif | sumset/n | Rmax/n | Wlb/span |
|---|---|---|---|---|---|
| periodic ell=16 P=64 k=125 | 2000 | 2.25 | 3.86 | 1.000 | 0.565 |
| randompos ell=16 k~125 | 2000 | 5.86 | 7.88 | 0.325 | 1.474 |
| periodic ell=4 P=64 k=125 | 500 | 2.18 | 3.49 | 1.000 | 0.137 |
| randompos ell=4 k~125 | 500 | 19.68 | 27.71 | 0.136 | 1.253 |
| periodic ell=1 P=64 k=125 | 125 | 1.50 | 1.99 | 1.000 | 0.024 |
| randompos ell=1 k~125 | 125 | 38.11 | 46.78 | 0.080 | 0.624 |

## 3b. Mesoscopic source -> nested central target: alpha_lb
- nested blocks only: |X|=4000, |Y|=1250, k=125 blocks, alpha_lb=694 (window_frac0.5_start0.25)
- nested + Bernoulli(0.08) backbone (in pool): |X|=4000, |Y|=1800, k=125 blocks, alpha_lb=85 (window_frac0.5_start0.25)

## 4. Few interval blocks: |F+F|/n <= 2k bound check
| k | n | D_unif | sumset/n | 2k |
|---|---|---|---|---|
| 2 | 600 | 2.00 | 3.00 | 4 |
| 4 | 1200 | 2.18 | 3.49 | 8 |
| 8 | 2400 | 2.23 | 3.74 | 16 |

## 5. Sidon sets
- greedy Sidon in [0,4000]: |S|=46, D_unif=23.25 (s/2=23.0), Rmax=2, sumset=1081
- Sidon source -> random target |Y|=|S|/3 from pool: alpha_lb=21 of |S|=46 (window_frac0.5_start0.25)
- block[200] + shifted Sidon(46 pts): n=246, D_unif=2.70, Wlb_unif=664, Wlb_best(heur)=3154, D_cand(heur)=28.63, |F+F|=4927
  - block alone: D_unif=1.50, Wlb_unif=300
- block[1000] + shifted Sidon(46 pts): n=1046, D_unif=1.71, Wlb_unif=1789, Wlb_best(heur)=5906, D_cand(heur)=27.40, |F+F|=7347
  - block alone: D_unif=1.50, Wlb_unif=1500

## 6. Arithmetic progressions
- AP step=3 in [0,600): n=200, D_unif=1.50, Rmax/n=1.00
- AP step=8 in [0,8000): n=1000, D_unif=1.50, Rmax/n=1.00
- interval[600] -> AP(step3) target: alpha_lb=200 (residue_mod3_r1); non-main residue class (independent, proved) size=200
- periodic residues mod15 in {0,1,2} (duty 0.2): n=1602, D_unif=2.13, sumset/n=3.33, Rmax/n=1.000
