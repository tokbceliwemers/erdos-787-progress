"""Track 9 (2026-12-15): numeric sanity checks for the 14/13 exponent genealogy.

Pure arithmetic; no Lean, no proof claims. Verifies:
 - constant identities quoted in Sub437Scaled435 / Sub203 / TuranConflict
 - exponent algebra 1/13+1, -9/13-1
 - asymptotic coefficients logQ63/logx -> 43/13, h_K/logx -> 1/13
 - alpha-optimization f(a)=a^(1/13)(1-a), optimum a=1/14
 - f_ratio233 ratio -> 1 (sign-transfer loss is constant-only)
 - variable-q and threshold-exponent-E tables (illustrative)
"""
import math

out = []
def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); out.append(s)

log("== constant identities (Lean) ==")
log("1382400 == 2*691200 :", 1382400 == 2 * 691200)
log("691200 == 115200*6   :", 691200 == 115200 * 6)
log("115200 == 400*144*2  :", 115200 == 400 * 144 * 2)
log("1600   == 2*800      :", 1600 == 2 * 800)
log("1024   == 2*512, 512==2^9 :", 1024 == 2 * 512, 512 == 2**9)
log("(1/1024)*512 == 1/2  :", (1/1024) * 512 == 0.5)
a0 = 2**36 * (3/2)**13
loss = 1382400 * a0**2
log("a0 = 2^36*(3/2)^13   =", a0)
log("loss = 1382400*a0^2  =", loss, " log10(loss)=", math.log10(loss))
log("Big threshold 115200*a0^2 =", 115200 * a0**2)

log("\n== exponent algebra ==")
log("1/13+1 =", 1/13 + 1, " == 14/13 =", 14/13)
log("-9/13-1 =", -9/13 - 1, " == -22/13 =", -22/13)
log("seed 10 + radius 3 =", 10 + 3, "; steps k^2 * fresh-rank k^8 = k^10 (seeds);")
log("per-step radius k^1 * steps k^2 = k^3; seeds H^7 * log(3M) H^2 = H^9")

log("\n== asymptotic coefficients at Lean scale K=(1/2)x^(1/13)(logx)^(-9/13) ==")
for lx in (20, 50, 100, 200, 400):
    x = math.exp(lx)  # log x = lx ; big but logs fine via lx algebra below
    # work with logs to avoid overflow: logK = -log2 + lx/13 - (9/13)log(lx), xlog = lx
    logK = -math.log(2) + lx/13 - (9/13)*math.log(lx)
    hK = logK + math.log(2) + 1          # log(2K)+1
    logQ = math.log(4) + 29*logK + math.log(math.exp(logK)*x + 1) if lx < 50 else \
           math.log(4) + 29*logK + (logK + lx)   # log(Kx) dominant
    logPhi_over_x = (1/1024) * math.exp(13*logK - lx) * hK**9 / 1.0  # K^13 h^9 / x * C0
    # K^13/x = exp(13 logK)/exp(lx)
    log("%8.0f  logK/logx=%.4f  hK/logx=%.4f  logQ63/logx=%.4f  logPhi_1/1024/x=%.3e"
        % (lx, logK/lx, hK/lx, logQ/lx, logPhi_over_x))
log("limits: logK/logx->1/13=%.4f ; logQ63/logx -> 29/13+14/13=43/13=%.4f (Lean bound 100)"
    % (1/13, 43/13))
log("logPhi_{1/1024}(K)/x -> (1/1024)*(1/8192)*13^-9 = %.3e"
    % ((1/1024) * (1/8192) * 13**-9))

log("\n== alpha optimisation f(a)=a^(1/13)*(1-a), logD63=a*x ==")
def f(a): return a**(1/13) * (1-a)
best = max((f(a/10000), a/10000) for a in range(1, 10000))
log("numeric max f=%.6f at a=%.4f ; 1/14=%.4f f(1/14)=%.6f f(1/2)=%.6f ratio=%.3f"
    % (best[0], best[1], 1/14, f(1/14), f(0.5), f(1/14)/f(0.5)))
log("(alpha only rescales constants: exponent 14/13 unchanged for any fixed a in (0,1))")

log("\n== f_ratio233: F(log m)/F(log n), m=n/3, as logn grows ==")
def F(y): return y**(14/13) / (math.log(y)**(22/13))
for ln in (10, 20, 50, 100, 400, 2000):
    lm = ln - math.log(3)
    log("logn=%5d  ratio=%.4f  (Lean uses crude 1/4; (1/2)^(14/13)=%.4f)"
        % (ln, F(lm)/F(ln), 0.5**(14/13)))

log("\n== compare slack: needed b vs Lean b ==")
for Cp_exp10 in (32, 110):
    Cp = 10.0**Cp_exp10
    b_min = (1024*Cp)**(1/13)
    log("C'~1e%d: b_min=(1024C')^(1/13)=%.3e ; Lean b>1024C'=%.3e ; ratio=%.3e (= (1024C')^(12/13))"
        % (Cp_exp10, b_min, 1024*Cp, (1024*Cp)/b_min))
log("logPhi_C'(k)/logPhi_{1/1024}(K) ~ 1024C'/b^13 < (1024C')^-12 when b>1024C'")

log("\n== threshold exponent E table: exponent = 1+1/E, loglog power = -(1+9/E) ==")
for E in (13, 12, 11, 10, 6, 3):
    log("E=%2d  1+1/E=%.4f  -(1+9/E)=%.4f" % (E, 1+1/E, -(1+9/E)))
log("(4/3 would need E=3; 15/13=1+2/13 is not of form 1+1/E for integer E)")

log("\n== variable q ==")
log("q=(logK)^beta: k=K/q, x-exponent stays 14/13, loglog power worsens by -beta (extra).")
log("q=x^gamma: main exponent becomes 14/13-gamma. q constant: no exponent change.")

with open(r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track9-transfer\results\run_log.txt", "w") as fh:
    fh.write("\n".join(out) + "\n")
print("\nwrote results/run_log.txt")
