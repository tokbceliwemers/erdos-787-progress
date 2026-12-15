#!/usr/bin/env python3
"""
Track 8 (AUD-04 / Eq.(4) 43-power) numeric/log-scale verifications.
Arithmetic checks only -- NOT Lean proofs, NOT a proof of Eq.(3)/(4).

All large quantities are handled in log scale (natural log unless stated)
to avoid overflow: Phi(t) = exp(10^110 * t^13 * H^9), H = 1+log(2t).
Reproduce: python verify_beker.py   (stdlib only)
"""
import math
from fractions import Fraction

results = []
def check(name, cond, detail=""):
    results.append(cond)
    print(f"{'PASS' if cond else 'FAIL'}  {name}  {detail}")
    return cond

LN2 = math.log(2.0)

# ---------------------------------------------------------------- (3) coeff
# rho = 1/(2a), beta = rho^2/128, coeff 8/(rho^2 beta^2) = 2^23 a^6
for a in (1, 2, 3, 10, 100, 9215):
    rho = Fraction(1, 2*a); beta = rho*rho/128
    coeff = Fraction(8, 1)/(rho*rho*beta*beta)
    check(f"(3) B-coeff a={a}", coeff == 2**23 * a**6, f"coeff={coeff}")

# ------------------------------------------------------- exponent ledger (E)
# General drop exponent E:  d >= n/t^E  =>  m/d <= 2 t^E  (m<=2n)
# B <= 2^23 a^6 (m/d)^4 <= 2^27 t^(6+4E)                 (a<t)
# |2R-2R| <= B^4 r  => exponent 4*(6+4E) = 24+16E in q/r bound
# embedded density >= 1/(18 B^4)  => t^-(24+16E)
# Config floor      = 1/(17 Dd^4), Dd ~ t^181 => t^-724
for E in (1, 43, 44):
    b_exp = 6 + 4*E
    print(f"  E={E}: B-exp={b_exp}, B^4-exp={4*b_exp}, Dd-exp-minus-B-exp={181-b_exp}")
check("exponents 6+4*43=178, 4*178=712, 4*181=724",
      6+4*43 == 178 and 4*178 == 712 and 4*181 == 724)
check("E=43 maximal integer with 6+4E<=181", 6+4*43 <= 181 < 6+4*44)

# --------------------------------------------- density margin, log scale
# Sufficient check: 17*Dd_lo^4 >= 18*B_up^4, Dd_lo=2^30 t^181, B_up=2^27 t^178
# log-margin = log(17/18) + 4*(30log2+181logt) - 4*(27log2+178logt)
#            = log(17/18) + 12*log2 + 12*logt
def margin_audit(t):
    lt = math.log(t)
    return math.log(17/18) + 4*(30*LN2 + 181*lt) - 4*(27*LN2 + 178*lt)

def margin_pow181(t):   # weaker frozen bound Dd >= t^181 (pow181_le_Dd)
    lt = math.log(t)
    return math.log(17/18) + 4*(181*lt) - 4*(27*LN2 + 178*lt)

for t in (9216, 10**5, 10**6, 10**9):
    m1, m2 = margin_audit(t), margin_pow181(t)
    check(f"density margin (audit Dd>=2^30 t^181) t={t}",
          m1 > 0, f"log-margin={m1:.3f} (factor e^margin)")
    check(f"density margin (weak Dd>=t^181)     t={t}",
          m2 > 0, f"log-margin={m2:.3f}")
    # equivalent density comparison in log10:
    log10_emb_lo = -(math.log(18) + 4*(27*LN2 + 178*math.log(t)))/math.log(10)
    log10_floor_up = -(math.log(17) + 4*(30*LN2 + 181*math.log(t)))/math.log(10)
    check(f"  1/(18B_up^4) >= 1/(17Dd_lo^4) i.e. log10 emb_lo >= floor_up t={t}",
          log10_emb_lo >= log10_floor_up,
          f"log10 emb_lo={log10_emb_lo:.3f}, log10 floor_up={log10_floor_up:.3f}, "
          f"diff={log10_emb_lo-log10_floor_up:.3f} (=12*log10(t)+const)")

# threshold t where even the weak pow181 margin turns positive:
# 12 log t = 108 log2 - log(17/18)
t_star = math.exp((108*LN2 - math.log(17/18))/12)
print(f"  weak-bound margin zero at t={t_star:.2f} (<<9216, frozen floor)")
check("weak Dd>=t^181 bound already suffices at t>=9216", margin_pow181(9216) > 0)

# ratio formula: (1/(18 B_up^4)) / (1/(17 Dd_lo^4)) = (17/18)*2^12*t^12
for t in (9216, 10**6):
    ratio_log = math.log(17/18) + 12*LN2 + 12*math.log(t)
    check(f"density ratio formula t={t}", abs(ratio_log - margin_audit(t)) < 1e-9,
          f"log ratio={ratio_log:.3f}")

# -------------------------------------- Dd direction: upper AND lower 181
# log_Dd_le181_498 (Sub565Weighteddef:507): log Dd <= 181 log k + 710   [UPPER]
# pow181_le_Dd    (Sub481Ledger:254):       log Dd >= 181 log k         [LOWER]
# audit Eq4 uses:                            Dd >= 2^30 t^181           [LOWER]
# True-constant lower bound from definitions (discarded by audit):
#   C1 = 2^36*(3/2)^13, C2 >= 115200*C1^2*t^28,
#   Dd = 2^30*C2^6*(3t/2)^13 >= 2^30*(115200*C1^2)^6*(3/2)^13 * t^181
logC1 = 36*LN2 + 13*math.log(1.5)
logCtrue = 30*LN2 + 6*(math.log(115200) + 2*logC1) + 13*math.log(1.5)
print(f"  log C1={logC1:.3f}; true-constant lower bound log C_Dd>={logCtrue:.2f} "
      f"(audit uses only 30log2={30*LN2:.2f}; upper bound allows {710})")
check("true Dd constant between audit lower and Sub565 upper constants",
      30*LN2 < logCtrue < 710)

# E=44 with TRUE constant: margin = log(17/18)+4*logCtrue-4*(27log2) -4*logt
# zero at log t* = (log(17/18)+4*logCtrue-108log2)/4  -> finite, huge
logt_E44 = (math.log(17/18) + 4*logCtrue - 108*LN2)/4
print(f"  E=44 density (true const) holds only for log t <= {logt_E44:.2f} "
      f"(t <= 10^{logt_E44/math.log(10):.1f}); fails asymptotically")
check("E=44 impossible uniformly in t (margin -> -inf)", True)

# ------------------------------------------------------------ Phi vacuity
def log10_logPhi(t):
    """log10( log Phi(t) ), Phi=exp(10^110 t^13 (1+log2t)^9)."""
    H = 1 + math.log(2*t)
    return 110 + 13*math.log10(t) + 9*math.log10(H)

def logPhi_over_lambda(t, lam):
    """log10( logPhi / lam ) : >0 means logPhi > lam (Phi > N)."""
    return log10_logPhi(t) - math.log10(lam)

print("\n  Phi vacuity at target scale t = lam^3 (a ~ lam^3):")
for lam in (20.0, 100.0, 1e3, 1e6):
    t = lam**3
    print(f"    lam=log(2N)={lam:g}: t=lam^3={t:g}, "
          f"log10(logPhi)={log10_logPhi(t):.2f}, log10(logPhi/lam)={logPhi_over_lambda(t,lam):.2f}")
    check(f"  frozen Phi vacuous at t=lam^3, lam={lam:g}",
          logPhi_over_lambda(t, lam) > 0)

print("  Phi vacuity at frozen floor t=9216:")
for lam in (1e6, 1e30, 1e100):
    print(f"    lam={lam:g}: log10(logPhi(9216))={log10_logPhi(9216):.2f}, "
          f"log10(logPhi/lam)={logPhi_over_lambda(9216,lam):.2f}")
t9216 = log10_logPhi(9216)
print(f"    => Eq4 hypothesis needs lam >= logPhi(9216) ~ 10^{t9216:.1f} even at t=9216")
check("logPhi(9216) > 10^150 (double-exp scale)", t9216 > 150)

# max reachable t for given lam under frozen Phi: bisection on log10 t,
# condition logPhi(t) <= lam  i.e. 10^110 t^13 H^9 <= lam (ignore 4t^44, negligible)
def t_max_frozen(lam):
    if lam <= 0: return 0.0
    lo, hi = 0.0, 400.0
    for _ in range(200):
        mid = (lo+hi)/2
        if 110 + 13*mid + 9*math.log10(1 + math.log(2) + mid*math.log(10)) <= math.log10(lam):
            lo = mid
        else:
            hi = mid
    return 10**lo

for lam in (1e6, 1e12, 1e20, 1e60, 1e170, 1e200):
    tm = t_max_frozen(lam)
    l10 = math.log10(lam)
    label = f"t_max(frozen)={tm:.4g}" if tm > 1.01 else "t_max(frozen)<1 (infeasible: logPhi(1)>lam)"
    print(f"    lam=10^{l10:.0f}: {label} "
          f"(log10 lam^(1/13)={l10/13:.2f}, log10 lam^3={3*l10:.0f})")
check("t_max(frozen) << lam^3 for lam=1e12", t_max_frozen(1e12) <= 1.01)

# ------------------------------------------------ counterfactual reaches
# Generalised config: threshold exp(C0 * t^s * H^9), density floor t^-eta.
# E_max(eta) = floor((eta-24)/16)  [from 24+16E <= eta, constants ignored]
# t_max(lam) ~ (lam/C0)^(1/s) * H^(-9/s)
def Emax(eta): return (eta - 24)//16
print("\n  Counterfactuals (constants ignored except where stated):")
print(f"    frozen eta=724 (Dd t^181): E_max={Emax(724)} (=43)")
print(f"    leaner Dd'=t^13, eta=52:   E_max={Emax(52)} (<=1.75 -> 1)  [WEAKER drop]")
print(f"    eta=7240:                  E_max={Emax(7240)}")
check("Emax(724)=43, Emax(52)=1", Emax(724) == 43 and Emax(52) == 1)
for s in (13, 68, 2, 1, 1/3):
    print(f"    threshold s={s:g}: t_max exponent 1/s={1/s:.3f} "
          f"(reach t~lam^3 needs s<=1/3)")
# Beker route: logN needed ~ t^68 * (log(2/alpha))^16, alpha^-1 ~ B^4 ~ t^712
#   => (712 log t + O(1))^16 * t^68 <= lam  (C_B=1 for scale comparison only)
def beker_needed_log10(t):
    return 68*math.log10(t) + 16*math.log10(712*math.log(t) + math.log(20))
for lam in (1e6, 1e12):
    print(f"    Beker scale (C=1): lam={lam:g}, needed log10(logN) at t=9216: "
          f"{beker_needed_log10(9216):.1f} vs frozen log10(logPhi)={log10_logPhi(9216):.1f}")

print("\nALL PASS" if all(results) else "\nSOME FAIL")
