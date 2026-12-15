"""Round2-B constants/exponent check for Erdos #787 Config threshold E=13.

Light arithmetic only (no Lean). Verifies:
 1. exponent ledger per branch (k- and H-exponents) and E(a) tradeoff table
 2. frozen interior coefficients vs DeltaMax=10^62 and C=10^110
 3. sharp gram constant (large-p) and d_min coefficient
 4. Rademacher sharpness example for gram_shortcut (C >= c/sqrt(d))
 5. Holder barrier arithmetic for G2k (1/2 + m/R > 1 iff R < 2m)
 6. scale-count m(C) table for half_pairs with threshold C*eta
 7. eta (delta_min) constraint from lift premises
 8. sharp p coefficient from hpow ((4B)^k)^3 <= 2^p
 9. smoothing sharp bounds vs frozen 10^5
10. collision-margin slack (how much Z could be weakened)
Run: python scripts/constants_check.py  (cwd = round2-threshold folder)
"""
import math

print("=== 1. Exponent ledger (k-exp, H-exp) ===")
# C2: newRank ~ s^2 * L1 * L2 * r^2 / eps ; s=d(p+1), eps=1/(32d), L2<=3L, r~H, p~kH, d~k^2
C2 = {
    "s^2": (6, 2),      # s ~ k^3 H
    "L1*L2": (0, 2),    # L * 3L
    "r^2": (0, 2),      # r ~ H
    "1/epsC": (2, 0),   # epsC = 1/(32 d0)
}
G2k = {
    "s^2": (4, 2),      # s = kp ~ k^2 H
    "L1*L2": (1, 2),    # L * (2k+1)L
    "r^2": (2, 2),      # r ~ kH
    "1/epsG": (1, 0),   # epsG = 1/(32k)
}
Row_old = {
    "(r/eps)^2": (4, 2),  # r~H, 1/eps~k^2
    "p'^2": (4, 2),       # p' ~ k^2 H
    "L^2": (0, 2),
}
Row_new = {
    "s^2": (4, 2),      # s=Pout ~ k^2 H (a=2)
    "L1*L2": (0, 2),
    "r^2": (0, 2),
    "1/eps": (2, 0),    # eps = epsRow = 1/(16 d0)
}
for name, tab in [("C2", C2), ("G2k", G2k), ("Row_old(momentRank)", Row_old),
                  ("Row_new(increment569)", Row_new)]:
    k = sum(v[0] for v in tab.values()); h = sum(v[1] for v in tab.values())
    print(f"  {name}: k^{k} H^{h}   parts={tab}")

steps = (2, 1)   # delta_min^{-1} ~ d0 ~ k^2, times L~H
fresh = (8, 6)
perstep_radius = (1, 1)
seeds = (steps[0] + fresh[0], steps[1] + fresh[1])
radius_tot = (steps[0] + perstep_radius[0], steps[1] + perstep_radius[1])
E = (seeds[0] + radius_tot[0], seeds[1] + radius_tot[1])
print(f"  steps k^{steps[0]}H^{steps[1]}; seeds k^{seeds[0]}H^{seeds[1]}; "
      f"radius-log k^{radius_tot[0]}H^{radius_tot[1]}; VOLUME k^{E[0]}H^{E[1]}")

print("\n=== 2. E(a) tradeoff if d0 ~ k^a (arithmetical; pivot validity separate) ===")
print("  a     F_C2=3a+2  F_RowOld=4a  F_RowNew=3a+2  F_G2k  F=max  E=2a+F+1  g-exp 1+1/E  k*theta~k^(1-a/2)")
for a in [2.0, 1.5, 1.0, 0.5, 0.0]:
    fc2 = 3 * a + 2; fro = 4 * a; frn = 3 * a + 2; fg = 8.0
    F = max(fc2, fro, frn, fg); EE = 2 * a + F + 1
    print(f"  {a:3.1f}  {fc2:8.1f}  {fro:12.1f}  {frn:13.1f}  {fg:5.1f}  {F:5.1f}  {EE:8.1f}  {1+1/EE:11.6f}  exp={1-a/2:+.1f}")

print("\n=== 3. Frozen interior coefficients vs DeltaMax=10^62 ===")
c2 = 10**10 * (2 * 10**14)**2 * 4000 * 12000 * (10**5)**2 * (3 * 10**5)
print(f"  C2  interior = {c2:.3e}  (=576*10^59={576*10**59:.3e}); margin 10^62/interior = {10**62/c2:.4f}")
g2k = 10**10 * (10**10)**2 * 4000 * 12000 * (10**5)**2 * 32
print(f"  G2k interior = {g2k:.3e}  (=1536*10^46={1536*10**46:.3e}); margin = {10**62/g2k:.3e}")
row_old = 10**9 * (2 * 10**10)**2 * (2 * 10**9)**2 * 4000**2
print(f"  Row interior = {row_old:.3e}  (=256*10^53={256*10**53:.3e}); margin = {10**62/row_old:.3e}")
row_new = 10**10 * (2 * 10**9)**2 * 4000**2 * (10**5)**2 * (16 * 9216)
print(f"  Row NEW (increment569, a=2): coeff*k^6H^6 = {row_new:.3e}; margin vs 10^62 = {10**62/row_new:.3e}")
print(f"  steps product 200000*9216*4000 = {200000*9216*4000:.4e}; vs 10^13 margin {10**13/(200000*9216*4000):.4f}")
print(f"  volume 10^80 * 10^22 = 10^102; stated 10^105; threshold C=10^110; margins 10^3 (stated), 10^8 (proof)")

print("\n=== 4. Sharp gram constant and d_min coefficient ===")
for p in [16, 100, 1000, 10**6]:
    lhs = (p + 1) * math.log(3) + (p + 1) * math.log(2) + math.log(2)  # log(3^{p+1}*(1+2^{p+1})) approx upper via 2^{p+2}
    # exact: log(3^{p+1} * (1+2^{p+1}))
    exact = (p + 1) * math.log(3) + math.log1p(2 ** (p + 1)) if p < 1000 else (p + 1) * math.log(3) + (p + 1) * math.log(2)
    bound12_6p = math.log(12) + p * math.log(6)
    print(f"  p={p}: log(3^(p+1)(1+2^(p+1)))~{exact:.4f} <= log(12*6^p)={bound12_6p:.4f}? {exact <= bound12_6p + 1e-9}")
print(f"  gram_k frozen: 144/(9216 k^2) = {144/9216} * 1/k^2 = (1/(8k))^2 = {1/64}")
for p in [16, 100, 10000]:
    fac = 12 ** (1.0 / p)  # C <= 12^{1/(2p)} * sqrt(6/d)
    dmin1 = 6 * 8**2 * fac**2      # need C <= 1/(8k) (frozen G^k<=2 route)
    dmin2 = 6 * (4 * math.sqrt(2))**2 * fac**2  # need 2*C*sqrt(2) <= 1/(2k) (sharp G^m<=sqrt2)
    print(f"  p={p}: d >= {dmin1:.1f} k^2 (frozen route, sharp gram) ; d >= {dmin2:.1f} k^2 (sharp G) ; frozen 9216")

print("\n=== 5. Rademacher sharpness for gram_shortcut ===")
print("  F(x,y)=1+delta*u_x*v_y, u,v Rademacher, delta^2=c/d, c=(log2)/2")
c = math.log(2) / 2
for d in [100, 10**4, 9216 * 100**2]:
    for p in [100]:
        s = d * (p + 1)
        delta2 = c / d
        # log U_s(F) = log( ((1+d2)^s + (1-d2)^s)/2 )
        a1 = s * math.log1p(delta2); a2 = s * math.log1p(-delta2)
        logU = max(a1, a2) + math.log((math.exp(a1 - max(a1, a2)) + math.exp(a2 - max(a1, a2))) / 2)
        log_thresh = (p + 1) * math.log(2)
        C_centered = math.sqrt(delta2)
        print(f"  d={d}: logU_s(F)={logU:.3f} <= (p+1)log2={log_thresh:.3f}? {logU <= log_thresh}  "
              f"C_centered=delta={C_centered:.3e} = {C_centered*math.sqrt(d):.4f}/sqrt(d)  (gram upper sqrt(144/d)={12/math.sqrt(d):.3e}, sharp sqrt(6/d)={math.sqrt(6/d):.3e})")

print("\n=== 6. Holder barrier (one_pivot) ===")
for Rfac in [2.0, 1.5, 1.0]:
    print(f"  R={Rfac}k, m=k: 1/2+m/R = {0.5 + 1/Rfac:.3f}  (>1 => Holder inapplicable; spike ratio q^(1/2-m/R) -> inf as q->0)")
print("  general r_a: need 1/r_a + k/R <= 1  =>  R > k for any finite r_a (R=k^a, a<1 impossible)")

print("\n=== 7. Scale count m(C) for half_pairs-type selection ===")
print("  total deficit <= 4*m*eta; bad scale = pair deficit > C*eta; #bad <= 4m/C; good >= m(1-4/C) >= k")
for C in [8, 12, 16, 32, 64, 1024]:
    print(f"  C={C:5d}: m >= {1/(1-4/C):.4f} k")
print("  frozen C=8,m=2k: #bad<=k (Lean) ; integrality sharpening m=2k-1: sum<=4(2k-1)eta => #bad<=k-1 => good>=k")

print("\n=== 8. eta constraint (delta_min) from lift premises ===")
# need 8*theta + 1/(10000 d0) <= epsC/8 = 1/(256 d0)  (dens factors cancel)
theta_max = (1/256 - 1/10000) / 8
print(f"  theta=eta/dens <= (1/256-1/10000)/8 /d0 = {theta_max:.6e}/d0 = 1/({1/theta_max:.1f} d0); frozen 1/(100000 d0): slack x{100000*theta_max:.1f}")
# Row lift: epsRow_eff/8 = 1/(128 d0)
theta_row = (1/128 - 1/10000) / 8
print(f"  Row premise alone: theta <= 1/({1/theta_row:.1f} d0); C2 is binding")
print(f"  branch gains/d0: immediate theta, C2 epsC/4=1/(128 d0), Row epsRow/4=1/(64 d0), G2k 1/(128k)")

print("\n=== 9. Sharp p coefficient from hpow ===")
need = 3 / math.log(2)
print(f"  p >= 3k(L+log4)/log2 => coeff per kL = 3/log2 = {need:.4f} (plus 3*log4/log2 per k = {3*math.log(4)/math.log(2):.3f}/k)")
print(f"  frozen p569_ge: p >= 10^6 kL (coeff 10^6, ratio {10**6/need:.3e}); p569_le: p <= 10^10 kH")
print(f"  sharp p upper (frozen def): p=2*ceil(500000 kL)<=10^6 kL+2 = 4*10^9 kH+2")

print("\n=== 10. Smoothing sharp bounds vs frozen 10^5 ===")
# smooth_core: r <= 16+2*(log eps^-1 + log a^-1 + log b^-1); L=4000H
print(f"  C2: 16+2*(20H+L+3L) = 16+32040H  (frozen 10^5 H)")
print(f"  G2k: 16+2*(20H+L+(2k+1)L) = 16+(16040+16000k)H... <= 10^5*(kH) for k>=1,H>=1 (frozen)")
print(f"  Row: 16+2*(20H+L+L) = 16+16040H (frozen 10^5 H)")
print(f"  r = ceil(log2(2/nu)) exactly (Sub569UyarLocal:8483): Theta(log(1/nu)) both sides")

print("\n=== 11. Collision-margin slack / weakened-Z room ===")
for k in [9216, 10**5]:
    H = 1 + math.log(2 * k); L = 4000 * H
    # need log(Mbound) < log Z + log gammaProd ; Mbound=k^2/exp(4k^2 L); gammaProd>=exp(-2Lk^2)
    # log(1/Z) allowed < 4k^2 L - 2L k^2 - 2 log k = 2Lk^2 - 2logk
    allowed = 2 * L * k * k - 2 * math.log(k)
    print(f"  k={k}: H={H:.2f} L={L:.0f}; log(1/Z) may be up to ~{allowed:.3e} (vs k*log2={k*math.log(2):.3e} frozen target)")
print("  => collision margin is NOT the binding constraint on Z; pivot term bound is")

print("\n=== 12. eps cost upper bounds (grid_gain hcost) ===")
print(f"  C2: s*eps <= (p/2)log2 - L - log16 approx 0.3466p => epsC <= 0.3466/d0 (frozen 1/(32 d0), factor {32*0.3466:.1f} slack)")
print(f"  G2k: epsG <= 0.3466/k (frozen 1/(32k), same factor)")
print(f"  sifting lower bound: s*eps >= 8*log(32/eps) ~ 8*20H=160H (both branches, p>>H so loose)")

print("\nALL CHECKS DONE")
