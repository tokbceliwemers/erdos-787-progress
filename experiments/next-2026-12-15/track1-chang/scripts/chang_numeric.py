#!/usr/bin/env python3
"""Track 1 (2026-12-15): numerical stress test of the general-measure
Chang bound  sum_{sigma dissociated} |p_hat|^2 <= 2 log(M*P2)
on cyclic groups Z_M, Phase-4 unnormalized normalization:
  p_hat(gamma) = sum_x p(x) exp(-2 pi i gamma x / M),  p_hat(0)=1
  P2 = sum p^2,  E = (1/M) sum |p_hat|^4 (= sum (p*p)_cyc^2),
  D = P2/E,  tau = 1/(8D),  S_tau = {gamma: |p_hat| >= tau}.

For each case we build a greedy inclusion-maximal dissociated subset
Lambda of S_tau (greedy by decreasing |p_hat|; subset sums mod M must
stay distinct) and report
  S1 = sum_{Lambda} |p_hat|^2   vs   2*log(M*P2)
  d*tau^2 vs log(2+M*P2)   (claimed: d <= 2 * tau^{-2} * log(2+MP2))
A greedy maximal set is a lower bound on the maximal dissociated size,
so violations here would refute; non-violations are corroboration only
(the proof is on paper in CHANG.md).  Also grid-searches the atom-mixture
family p = a*delta_0 + (1-a)*q for several q, i.e. exactly the family
suggested as a potential counterexample.
Seed fixed (12345) for random subsets.  Python 3.11.9 / NumPy 2.4.6.
"""
import json, math, pathlib
import numpy as np

rng = np.random.default_rng(12345)
OUT = pathlib.Path(__file__).resolve().parent.parent / "results"
OUT.mkdir(parents=True, exist_ok=True)

def greedy_dissociated(spec, mags, M):
    """Greedy by decreasing |p_hat|; keep subset sums mod M distinct."""
    order = sorted(spec, key=lambda g: (-mags[g], g))
    lam, sums = [], {0}
    for g in order:
        if g == 0:
            continue  # {0} is never dissociated (0 == empty sum)
        shifted = {(s + g) % M for s in sums}
        if sums.isdisjoint(shifted):
            lam.append(g)
            sums |= shifted
    return lam

def analyse(label, p):
    M = len(p)
    phat = np.fft.fft(p)                      # gamma -> sum_x p_x e^{-2pi i gamma x/M}
    mags = np.abs(phat)
    P2 = float(np.sum(p * p))
    E = float(np.sum(mags ** 4) / M)
    D = P2 / E
    tau = 1.0 / (8.0 * D)
    MP2 = M * P2
    spec = [g for g in range(M) if mags[g] >= tau]
    lam = greedy_dissociated(spec, mags, M)
    S1 = float(sum(mags[g] ** 2 for g in lam))
    logMP2 = math.log(MP2) if MP2 > 1 else 0.0
    return dict(
        label=label, M=M, P2=P2, E=E, D=D, tau=tau, MP2=MP2,
        frac_spectrum=len(spec) / M, n_spectrum=len(spec),
        greedy_d=len(lam), Lambda=lam, S1=S1,
        bound_2logMP2=2.0 * logMP2,
        ratio_S1_over_2logMP2=(S1 / (2.0 * logMP2) if logMP2 > 0 else None),
        ratio_card=len(lam) * tau * tau / math.log(2.0 + MP2),
        p_max=float(np.max(p)),
    )

def bernstein_spotcheck(p, lam):
    """Check the proof chain at t=1/2 for a given dissociated Lambda:
    exp(t S1) <= E_p[exp(tF)] <= sqrt(MP2)*sqrt(E_U[exp(2tF)])
                 <= sqrt(MP2)*exp(t^2 S1),   F(x)=sum Re(phat_g * w^{gx})."""
    M = len(p)
    phat = np.fft.fft(p)
    x = np.arange(M)
    F = np.zeros(M)
    for g in lam:
        F += np.real(phat[g] * np.exp(2j * np.pi * g * x / M))
    S1 = float(sum(abs(phat[g]) ** 2 for g in lam))
    t = 0.5
    lhs = math.exp(t * S1)
    Ep = float(np.sum(p * np.exp(t * F)))
    EU2 = float(np.mean(np.exp(2 * t * F)))
    MP2 = M * float(np.sum(p * p))
    rhs_mid = math.sqrt(MP2) * math.sqrt(EU2)
    rhs_end = math.sqrt(MP2) * math.exp(t * t * S1)
    return dict(S1=S1, exp_tS1=lhs, E_p_exp_tF=Ep, cauchy_rhs=rhs_mid,
                cosh_rhs=rhs_end,
                ok=bool(lhs <= Ep * (1 + 1e-9) and Ep <= rhs_mid * (1 + 1e-9)
                        and rhs_mid <= rhs_end * (1 + 1e-9)))

def unif(M, support):
    p = np.zeros(M)
    s = np.array(sorted(set(int(v) % M for v in support)), dtype=int)
    p[s] = 1.0 / len(s)
    return p

def delta(M):
    p = np.zeros(M); p[0] = 1.0; return p

cases = []
M = 1024
cases.append(analyse("delta_0, M=1024", delta(M)))
cases.append(analyse("uniform full group, M=1024", unif(M, range(M))))
cases.append(analyse("uniform interval n=120, M=360 (Phase4 case)",
                     unif(360, range(120))))
cases.append(analyse("uniform AP step12 n=120, M=4320 (Phase4 case)",
                     unif(4320, [12 * i for i in range(120)])))
cases.append(analyse("uniform subgroup |H|=32, M=1024", unif(M, range(0, M, 32))))
cases.append(analyse("uniform subgroup |H|=512, M=1024", unif(M, range(0, M, 2))))
pow2 = [2 ** i for i in range(10)]  # pair sums distinct in Z, hence mod 4096
cases.append(analyse("uniform powers-of-two (Sidon) n=10, M=4096", unif(4096, pow2)))
rand64 = rng.choice(2048, size=64, replace=False)
cases.append(analyse("uniform random 64-subset, M=2048 (seed12345)",
                     unif(2048, rand64)))

# Atom mixtures: the suggested counterexample family.
for a in (0.9, 0.5, 0.2, 0.05, 0.01):
    p = a * delta(4096) + (1 - a) * unif(4096, pow2)
    cases.append(analyse(f"a*delta0+(1-a)*unif(powers2), a={a}, M=4096", p))
for a in (0.5, 0.1, 0.01):
    p = a * delta(1024) + (1 - a) * unif(1024, range(1024))
    cases.append(analyse(f"a*delta0+(1-a)*unif(full), a={a}, M=1024", p))
for a in (0.5, 0.05):
    p = a * delta(2048) + (1 - a) * unif(2048, range(1, 129))
    cases.append(analyse(f"a*delta0+(1-a)*unif(interval128), a={a}, M=2048", p))
# Tiny-atom / geometric stress case.
w = 0.5 ** np.arange(1024); w /= w.sum()
cases.append(analyse("geometric p_x prop 2^-x, M=1024", w))

# Grid search for the worst ratio over atom mixtures.
worst = None
worst_card = None
grid = []
bases = {
    "full1024": unif(1024, range(1024)),
    "interval128@2048": unif(2048, range(128)),
    "powers2@4096": unif(4096, pow2),
    "subgroup32@1024": unif(1024, range(0, 1024, 32)),
    "random64@2048": unif(2048, rand64),
}
for name, q in bases.items():
    Mm = len(q)
    for a in (0.0, 0.01, 0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95, 0.99):
        p = a * delta(Mm) + (1 - a) * q
        r = analyse(f"grid {name} a={a}", p)
        grid.append(dict(base=name, a=a, D=r["D"], tau=r["tau"], MP2=r["MP2"],
                         d=r["greedy_d"], S1=r["S1"],
                         ratio_S1=r["ratio_S1_over_2logMP2"],
                         ratio_card=r["ratio_card"],
                         frac_spec=r["frac_spectrum"]))
        if r["ratio_S1_over_2logMP2"] is not None:
            if worst is None or r["ratio_S1_over_2logMP2"] > worst[0]:
                worst = (r["ratio_S1_over_2logMP2"], name, a, r["D"], r["MP2"], r["greedy_d"], r["S1"])
        if worst_card is None or r["ratio_card"] > worst_card[0]:
            worst_card = (r["ratio_card"], name, a)

spot = bernstein_spotcheck(a := 0.5 * delta(4096) + 0.5 * unif(4096, pow2),
                           greedy_dissociated(
                               [g for g in range(4096)
                                if abs(np.fft.fft(a)[g]) >= 1.0 / (8.0 * (np.sum(a*a) / (np.sum(np.abs(np.fft.fft(a))**4)/4096)))],
                               np.abs(np.fft.fft(a)), 4096))

results = dict(cases=cases, grid=grid, worst_S1_ratio=worst,
               worst_card_ratio=worst_card, bernstein_spotcheck_tHalf=spot,
               python="3.11.9", numpy=np.__version__, seed=12345)
(OUT / "results.json").write_text(json.dumps(results, indent=1, default=float))

print(f"{'case':58s} {'D':>8s} {'tau':>8s} {'MP2':>10s} {'|S|/M':>7s} {'d_gr':>5s} {'S1':>8s} {'2logMP2':>8s} {'S1/2log':>8s} {'cardR':>8s}")
for r in cases:
    print(f"{r['label']:58s} {r['D']:8.3f} {r['tau']:8.4f} {r['MP2']:10.2f} "
          f"{r['frac_spectrum']:7.3f} {r['greedy_d']:5d} {r['S1']:8.3f} "
          f"{r['bound_2logMP2']:8.3f} "
          f"{(r['ratio_S1_over_2logMP2'] if r['ratio_S1_over_2logMP2'] is not None else float('nan')):8.3f} "
          f"{r['ratio_card']:8.4f}")
print("\nworst S1/(2log MP2) over grid:", worst)
print("worst card ratio d*tau^2/log(2+MP2) over grid:", worst_card)
print("Bernstein spot-check (t=1/2, a=1/2 powers-of-two mixture):", spot)
viol = [r["label"] for r in cases if r["ratio_S1_over_2logMP2"] is not None
        and r["ratio_S1_over_2logMP2"] > 1.0 + 1e-9]
print("cases violating S1 <= 2 log(MP2):", viol)
