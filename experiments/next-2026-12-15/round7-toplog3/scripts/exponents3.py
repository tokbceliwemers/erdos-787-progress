"""Round7 analytic numerics (no solver). Sections:
A NEC scales: 1/B vs lam/(B log B) vs lam/B at B=lam^3.
B Pattern augmentation barrier: subcube count / random-augmentation density
  needed to hit t-subcubes (t=log2(B+1)) vs digit density.
C FD container shapes (illustrative C=1): K_req(D)=72(F+1)r for Green-Ruzsa
  and Sanders shapes; D0(K) thresholds; interval special case K_req=72(f+1).
D G1'' dead-end numbers: q0 vs Turan 1/(4A) on s=2 box; phi^{-1}(q0).
E Half-cube H parameters: m=(q-1)/2, D=lam/log q, lam_H, endpoint line
  blocking density D/(2m) vs axis 1/(2m).
F Finite check: digit-zero Y0 on [q^D] hits all q-APs but misses H-subsets
  (reused small parameters, deterministic enumeration).
Writes ../results/exponents3.json
"""
import json, math, os, itertools
from math import lgamma

out = {}

# A: NEC scales, B=lam^3 subsequence
A = []
for lam in (10, 20, 40, 80, 160, 320):
    B = lam**3
    row = {"lam": lam, "B=lam^3": B,
           "1/B": 1/B,
           "(logB)/B": math.log(B)/B,
           "lam/(B logB) AP-digit scale": lam/(B*math.log(B)),
           "lam/B TOP-log scale": lam/B,
           "ratio_digit_over_1overB": (lam/(B*math.log(B)))/(1/B),
           "ratio_digit_over_lamoverB": (lam/(B*math.log(B)))/(lam/B)}
    A.append(row)
    print(f"A lam={lam} B={B:g} 1/B={1/B:.3e} digit={row['lam/(B logB) AP-digit scale']:.3e} "
          f"lam/B={lam/B:.3e} digit/(lam/B)={row['ratio_digit_over_lamoverB']:.4f}")
out["A_NEC_scales"] = A

# B: subcube augmentation. Box [q^D], q prime ~2B, B+1=2^t (subsequence).
# Subcubes: choose t of D digit coords to vary with S={1,2} (no carry, q>4),
# other coords fixed arbitrary in [0,q). Count <= C(D,t) * q^(D-t) * (choices of S pattern <= q/2 per coord loose bound used in text as (q/2)^t)
# We use log# <= (D-t)log q + t log D + t log q  (vary S1 in [1,(q-2)/2] per varying coord: log(q/2) each)
# |Mid*| = 3^t - 2^t. Random augmentation density delta: need delta*|Mid*| >= log# + omega(1).
Bsec = []
for t in (10, 15, 20, 30, 40):
    # subsequence: B+1=2^t, q~2B (prime near 2B in text), D=t^2 (>=t varying coords available)
    Bp1 = 2**t
    B = Bp1 - 1
    q = 2*B - 1  # ~ prime scale (illustrative; take prime near 2B in text)
    D = t*t
    lam = D*math.log(q)
    logcount = (D-t)*math.log(q) + t*math.log(max(D,2)) + t*math.log(q/2)
    mid = 3**t - 2**t
    delta_req = logcount/mid
    digit_dens = D/q
    row = {"lam": lam, "t": t, "B=2^t-1": B, "q~2B": q, "D~lam/logq": D,
           "log#subcubes_ub": logcount, "|Mid*(subcube)|=3^t-2^t": mid,
           "delta_req_random_aug~log#/Mid": delta_req,
           "digit_density~D/q": digit_dens,
           "delta_req/digit_density": delta_req/digit_dens,
           "lam/B": lam/B}
    Bsec.append(row)
    print(f"B lam={lam} t={t} B={B} q={q} D={D:.2f} log#={logcount:.1f} |Mid|={mid} "
          f"delta_req={delta_req:.3e} digit={digit_dens:.3e} ratio={delta_req/digit_dens:.3e}")
out["B_subcube_augmentation"] = Bsec

# C: container shapes, illustrative constants =1 (flagged in text)
Csec = []
for Dd in (2, 3, 4, 6, 8, 12, 20, 40):
    rGR = Dd**4 * math.log(Dd+2)
    logFGR = Dd**4 * (math.log(Dd+2)**2)
    FGR_log10 = logFGR/math.log(10)
    # Sanders illustrative (R6 shape): r=(log2(2K))^3, logF=r
    rS = (math.log2(2*Dd))**3
    logFS = rS
    # K_req ~ 72*(F+1)*r ; report log10 K_req (F huge for GR: use logF)
    log10_Kreq_GR = math.log10(72) + FGR_log10 + math.log10(max(rGR,1e-9))
    log10_Kreq_S = math.log10(72*(math.exp(logFS)+1)*rS) if logFS < 50 else float('inf')
    row = {"D_doubling": Dd, "r_GR_C1": rGR, "logF_GR_C1": logFGR,
           "log10_Kreq_GR~": log10_Kreq_GR,
           "r_sanders_shape": rS, "logF_sanders_shape": logFS,
           "log10_Kreq_sanders~": log10_Kreq_S,
           "K_req_interval_r1_F=D/2": 72*(Dd/2+1)}
    Csec.append(row)
    print(f"C D={Dd}: rGR={rGR:.1f} logFGR={logFGR:.1f} log10KreqGR~{log10_Kreq_GR:.1f} | "
          f"rS={rS:.2f} logFS={logFS:.2f} log10KreqS~{log10_Kreq_S:.1f} | Kreq_interval={72*(Dd/2+1):.0f}")
out["C_container_Kreq_illustrative"] = Csec

# D0(K): largest D with K_req_sanders <= K (illustrative), and interval f threshold
D0tab = []
for K in (1e3, 1e6, 1e9):
    bestS = None
    for Dd in range(2, 200):
        rS = (math.log2(2*Dd))**3
        if 72*(math.exp(rS)+1)*rS <= K:
            bestS = Dd
    f_interval = K/72 - 1  # K_req_interval=72(f+1)<=K
    D0tab.append({"K": K, "D0_sanders_illustrative": bestS,
                  "f_interval_max_spectral": f_interval,
                  "D_interval=2f_max": 2*f_interval})
    print(f"C2 K={K:g}: D0_sanders~{bestS} f_interval_max~{f_interval:.1f}")
out["C2_D0_thresholds"] = D0tab

# D: G1'' dead-end
Dsec = []
for lam in (10, 20, 40, 80, 160, 320):
    A_ = lam**3
    d_dim = math.floor(2.16*math.log(A_))
    q0 = 2.0**(-d_dim)/3
    turan_s2 = 0.25/A_  # (2^-2)/A lower bound scale for mu_dens on s=2 box, |C|>>A
    row = {"lam": lam, "A": A_, "d": d_dim, "q0=2^-d/3": q0,
           "Turan_s2_scale=1/(4A)": turan_s2,
           "q0/Turan_s2": q0/turan_s2,
           "A*q0 (psi needed <=)": A_*q0,
           "alpha_bound_phi=c/B: c/q0 (c=1)": 1/q0,
           "alpha_bound_phi=Klog/B (K=1)": lam/q0,
           "ratio_(1/q0)/A": (1/q0)/A_}
    Dsec.append(row)
    print(f"D lam={lam} A={A_:g} q0={q0:.3e} 1/(4A)={turan_s2:.3e} q0/Turan={q0/turan_s2:.3e} "
          f"A*q0={A_*q0:.3e} (1/q0)/A={(1/q0)/A_:.3e}")
out["D_G1pp_deadend"] = Dsec

# E: half-cube H parameters along digit scale q~2B, B=lam^3
Esec = []
for lam in (20, 40, 80, 160):
    B = lam**3
    q = 2*B
    D = lam/math.log(q)
    m = (q-1)/2
    lamH = D*math.log(m)
    row = {"lam": lam, "B": B, "q~2B": q, "D~lam/logq": D, "m=(q-1)/2": m,
           "log|H|=D log m": lamH, "lam_H/lam": lamH/lam,
           "endpoint_density_D/(2m)": D/(2*m),
           "axis_lower_1/(2m)": 1/(2*m),
           "lam/B": lam/B,
           "endpoint/(lam/B)": (D/(2*m))/(lam/B),
           "|Mid(H)|/|pool|~ (q-2)^D/(2 q^D)": ((q-2)**D)/(2*q**D)}
    Esec.append(row)
    print(f"E lam={lam} D={D:.2f} lam_H/lam={lamH/lam:.3f} endpoint={D/(2*m):.3e} "
          f"1/(2m)={1/(2*m):.3e} lam/B={lam/B:.3e} endpoint/(lam/B)={(D/(2*m))/(lam/B):.3f}")
out["E_half_cube"] = Esec

# F: finite digit check (small, deterministic)
def digits_base(x, q, D):
    ds = []
    for _ in range(D):
        ds.append(x % q); x //= q
    return ds

Fsec = []
for (q, D) in [(5, 3), (7, 3)]:
    M = q**D
    Y0 = set(x for x in range(M) if 0 in digits_base(x, q, D))
    # H-subset: digits in [1,(q-1)//2]
    H = [x for x in range(M) if all(1 <= dg <= (q-1)//2 for dg in digits_base(x, q, D))]
    # take a B+1 subset of H with B = 2^D -1 (digits {1,2}^D); check Mid avoids Y0
    U0 = [x for x in range(M) if all(dg in (1, 2) for dg in digits_base(x, q, D))]
    bad = sum(1 for a, b in itertools.combinations(U0, 2) if (a+b) in Y0)
    Fsec.append({"q": q, "D": D, "M": M, "|H|": len(H), "|U0 digits12|": len(U0),
                 "pairs_U0_hitting_Y0": bad,
                 "note": "U0 subset of H avoids digit Y0 (all pair-sum digits in {2,3,4} subset {2..q-1}, no zero, no carry q>4)"})
    print(f"F q={q} D={D} |H|={len(H)} |U0|={len(U0)} pairs hitting Y0={bad}")
out["F_finite_half_cube"] = Fsec

base = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(base, exist_ok=True)
json.dump(out, open(os.path.join(base, "exponents3.json"), "w"), indent=1)
print("wrote exponents3.json")
