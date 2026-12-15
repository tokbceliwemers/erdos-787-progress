"""Log-scale arithmetic for the asymptotic inequalities in MULTIMODULUS.md.
C=1 for the table (A=lambda^3, lambda=log(2N)); k=ceil(A^(2/5)), X0=k*A^6,
n ~ N/A^6 (use log10 n = log10 N - 6 log10 A, N=exp(lambda)/2).
Checks (all ratios -> 0 as lambda->inf):
  R1 = A*(sum B_i^* + 1)/n   [Theorem M spread condition needs R1<1, pool>=n]
       sum B_i^* <= A*((N/2)*(k/X0)^2 + k^2),  k/X0 = 1/A^6
  R2 = W_upper/thr with W_upper=(sum W_i^{1/3})^3, W_i<=2N/X0*2, thr=N/(8A^2)
       (use log10 of bound ratio)
  R3 = (log product p_i)/(log budget)  [product exceeds budget: >1 and ->inf]
  R4 = k^2*delta_sum, delta_sum ~ 1/A^6  [cross/self ratio in Theorem U]
Pure arithmetic on logs; no claim at small lambda (crossover labelled).
"""
import json, math, os
HERE=os.path.dirname(os.path.abspath(__file__))
OUT=os.path.join(os.path.dirname(HERE),"results","analytic_scaling.json")
rows=[]
for lam in [100, 1000, 10000, 100000, 1000000]:
    A = lam**3
    log10A = 3*math.log10(lam)
    k = math.ceil(A**0.4)
    log10k = math.log10(k)
    log10N = lam/math.log(10) - math.log10(2)
    log10X0 = log10k + 6*log10A
    log10n = log10N - 6*log10A
    # sum B_i^* bound: A*((N/2)*(1/A^6)^2 + k^2)
    t1 = log10A + log10N - math.log10(2) - 12*log10A
    t2 = log10A + 2*log10k
    log10sumB = max(t1,t2) + math.log10(1+10**(-abs(t1-t2)))
    log10_R1 = log10A + log10sumB - log10n  # A*(sumB)/n approx (the +1 negligible)
    # W_upper <= (k*(2*(2N/X0))^{1/3})^3 = 8*k^3*N/X0*? use generous: <= 100 * k^2 n form in MD; log ratio to thr:
    # log10 W_up = 3*(log10k + (log10(4)+log10N-log10X0)/3); thr log10 = log10N-log10(8)-2log10A
    log10Wup = 3*log10k + math.log10(4) + log10N - log10X0
    log10thr = log10N - math.log10(8) - 2*log10A
    log10_R2 = log10Wup - log10thr
    log10prod = k*log10X0
    log10budget = log10n - math.log10(4) - log10A
    rows.append({"lambda":lam,"log10A":log10A,"k":k,"log10N":log10N,"log10X0":log10X0,
                 "log10n_approx":log10n,"log10_R1_ASumB_over_n":log10_R1,
                 "log10_Wupper_over_thr":log10_R2,
                 "log10_product_over_budget_ratio":log10prod-log10budget,
                 "log10_k2delta":2*log10k-6*log10A,
                 "note":"C=1 table; crossover at small lambda is expected (proofs are asymptotic)"})
    print(rows[-1])
with open(OUT,"w") as f: json.dump(rows,f,indent=2)
print("wrote",OUT)
