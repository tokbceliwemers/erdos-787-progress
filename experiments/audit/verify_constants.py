#!/usr/bin/env python3
"""Exact/numeric checks of the constants audited in STATUS.md.
These are arithmetic checks only -- not Lean proofs."""
import math
from fractions import Fraction

def check(name, cond):
    print(f"{'PASS' if cond else 'FAIL'}  {name}")
    return cond

ok = True

# (3): rho=1/(2a), beta=rho^2/128, coefficient 8/(rho^2*beta^2) = 2^23 a^6
for a in (1, 2, 3, 10, 100):
    rho = Fraction(1, 2*a)
    beta = rho*rho/128
    coeff = Fraction(8, 1) / (rho*rho * beta*beta)
    ok &= check(f"B-coeff a={a}: {coeff} == 2^23*a^6={2**23*a**6}", coeff == 2**23 * a**6)

# (4) exponents: B <= 2^23 a^6 (m/d)^4, a<t, m/d <= 2 t^43
ok &= check("B exponent 6+4*43=178", 6 + 4*43 == 178)
ok &= check("B coeff 23+4=27", 23 + 4 == 27)
# Dd(t) >= 2^30 t^(28*6+13); ratio Dd/B >= 8 t^3; density needs 17*Dd^4 >= 18*B^4
ok &= check("Dd exponent 28*6+13=181", 28*6 + 13 == 181)
for t in (9216, 10000, 10**6):
    lhs = 17 * (8 * t**3)**4
    ok &= check(f"density margin t={t}: 17*(8t^3)^4 >= 18", lhs >= 18)

# (5): -L*log(1-1/(2L)) <= 1 for L>=1 (max at small L, tends to 1/2)
vals = [-L*math.log(1 - 1/(2*L)) for L in range(1, 200001)]
ok &= check(f"(5) small-loss sum max over L<=200000 is {max(vals):.6f} <=1", max(vals) <= 1.0)

# RANDOM subset sampling: C(t,2)-t^2/32 >= t^2/4 for t>=4
for t in range(4, 5000):
    if not (t*(t-1)//2 - t*t/32 >= t*t/4):
        ok &= check(f"subset-sampling t={t}", False); break
else:
    ok &= check("subset-sampling distinct-sums inequality t>=4 (checked to 4999)", True)

# RANDOM independence exponent: N^t exp(-p t^2/4) <= (2N)^(-2t) when pt>=12*log(2N), N>=1
for N in (10, 1000, 10**6):
    lam = math.log(2*N)
    for p in (0.3, 0.01, lam**-0.5):
        t = math.ceil(12*lam/p)
        lhs = t*math.log(N) - p*t*t/4
        rhs = -2*t*lam
        ok &= check(f"RANDOM union exponent N={N} p={p:.4g}: {lhs:.1f} <= {rhs:.1f}", lhs <= rhs)

# First-exit b: 2^b >= 4*A*n/u for b=ceil(log2(4*A*n/u))
for (A, n, u) in [(10, 1000, 1000), (10**6, 10**9, 10**7), (5, 100, 10)]:
    b = math.ceil(math.log2(4*A*n/u))
    ok &= check(f"first-exit b A={A} n={n} u={u}: 2^b>={4*A*n/u}", 2**b >= 4*A*n/u)

print("ALL PASS" if ok else "SOME FAIL")
