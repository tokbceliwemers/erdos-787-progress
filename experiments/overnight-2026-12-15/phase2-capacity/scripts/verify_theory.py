"""Exact/numeric sanity checks of the identities behind W1-W3 (CAPACITY.md).

- Identities (E = sum A_p^2;  sum_s (p*q)^2 = sum_t A_p A_q;
  sum_x q_x triple_p(x) = sum_s (p*p)(s)(p*q)(s);  (sum p^2)^2 <= E(p))
  are checked in EXACT rational arithmetic (fractions.Fraction) on random
  small integer sets with random rational p, q.
- W1 is checked by brute force (alpha by enumeration) on random small
  graphs X, Y2=2Y (float p, and rational p for the inequality (sum p^2)^2<=E).
- The Motzkin-Straus bound used in W1 is checked on the same random graphs:
  E_H <= (1-1/omega(H))/2 with omega by brute force.
- The gradient formula dE/dp_t = 4*t nearby triple_p(t) is checked by
  float finite differences (numeric check of a paper proof).
- The dual-sufficiency chain inequality
    (sum_x q_x triple_p(x))^2 <= E(p)^{3/2} E(q)^{1/2}
  is checked numerically on random p, q.

These checks are evidence, not proofs; the proofs are in CAPACITY.md.
Writes results/verify_theory.json.
"""
from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent.parent
RESULTS = HERE / "results"
rng = np.random.default_rng(20261215)


def conv_dict(pa, pb):
    """pa, pb: dict val->Fraction. Returns dict sum->Fraction."""
    out = {}
    for a, va in pa.items():
        if va == 0:
            continue
        for b, vb in pb.items():
            if vb == 0:
                continue
            out[a + b] = out.get(a + b, Fraction(0)) + va * vb
    return out


def energy_frac(p):
    q = conv_dict(p, p)
    return sum(v * v for v in q.values())


def autocorr(p, t):
    return sum(p.get(x, Fraction(0)) * p.get(x - t, Fraction(0)) for x in p)


def triple_frac(p, t):
    # (p*p*ptilde)(t) = sum_{a+b-c=t} p_a p_b p_c
    tot = Fraction(0)
    for a, va in p.items():
        for b, vb in p.items():
            c = a + b - t
            vc = p.get(c, Fraction(0))
            if vc:
                tot += va * vb * vc
    return tot


def random_rational_p(vals):
    ks = [int(rng.integers(0, 6)) for _ in vals]
    if sum(ks) == 0:
        ks[int(rng.integers(0, len(vals)))] = 3
    M = sum(ks)
    return {v: Fraction(k, M) for v, k in zip(vals, ks)}


def alpha_bruteforce(X, Y2):
    """G(X,Y): distinct x!=y adjacent iff x+y in Y2 (=2Y). alpha by enumeration."""
    n = len(X)
    best = 0
    for mask in range(1 << n):
        S = [X[i] for i in range(n) if mask >> i & 1]
        ok = True
        for a, b in itertools.combinations(S, 2):
            if a + b in Y2:
                ok = False; break
        if ok:
            best = max(best, len(S))
    return best


def main():
    checks = []
    def record(name, ok, detail):
        checks.append({"check": name, "pass": bool(ok), "detail": detail})

    # ---- exact rational identities, 60 random trials
    n_id_fail = 0
    trials = 60
    for _ in range(trials):
        vals = sorted(rng.choice(np.arange(0, 9), size=int(rng.integers(2, 7)), replace=False).tolist())
        vals = [int(v) for v in vals]
        p = random_rational_p(vals)
        q = random_rational_p(vals)
        Ep = energy_frac(p); Eq = energy_frac(q)
        # E(p) = sum_t A_p(t)^2
        ts = sorted({a - b for a in vals for b in vals})
        lhs = sum(autocorr(p, t) ** 2 for t in ts)
        if lhs != Ep: n_id_fail += 1
        # sum_s (p*q)(s)^2 = sum_t A_p(t) A_q(t)
        pq = conv_dict(p, q)
        lhs2 = sum(v * v for v in pq.values())
        rhs2 = sum(autocorr(p, t) * autocorr(q, t) for t in ts)
        if lhs2 != rhs2: n_id_fail += 1
        # sum_x q_x triple_p(x) = sum_s (p*p)(s)(p*q)(s)
        pp = conv_dict(p, p)
        lhs3 = sum(q[x] * triple_frac(p, x) for x in vals)
        rhs3 = sum(pp.get(s, Fraction(0)) * pq.get(s, Fraction(0)) for s in set(pp) | set(pq))
        if lhs3 != rhs3: n_id_fail += 1
        # (sum p^2)^2 <= E(p)
        if (sum(v * v for v in p.values())) ** 2 > Ep: n_id_fail += 1
        # Euler: sum_t p_t triple_p(t) = E(p)
        if sum(p[x] * triple_frac(p, x) for x in vals) != Ep: n_id_fail += 1
        # sum over ambient t of triple_p(t) = 1
        tvals = sorted({a + b - c for a in vals for b in vals for c in vals})
        if sum(triple_frac(p, t) for t in tvals) != 1: n_id_fail += 1
    record("exact_rational_identities", n_id_fail == 0,
           f"{trials} trials x 6 identities (E=sum A^2; sum(p*q)^2=sum A_p A_q; "
           f"sum q*triple = <p*p,p*q>; (sum p^2)^2<=E; Euler sum p*triple=E; sum_ambient triple=1); failures={n_id_fail}")

    # ---- W1 + Motzkin-Straus by brute force, 150 random small graphs
    fail_w1 = fail_ms = 0
    min_slack_w1 = np.inf
    for _ in range(150):
        n = int(rng.integers(2, 9))
        X = sorted(rng.choice(np.arange(0, 11), size=n, replace=False).tolist())
        X = [int(v) for v in X]
        allsums = sorted({a + b for a in X for b in X if a != b})
        Y2 = set(int(s) for s in rng.choice(allsums, size=int(rng.integers(0, len(allsums) + 1)), replace=False)) if allsums else set()
        A = alpha_bruteforce(X, Y2)
        # H = complement (distinct pairs with sum NOT in Y2); omega(H)=alpha(G)=A
        # random rational p on X, exact LHS of W1
        p = random_rational_p(X)
        S1 = sum(v * v for v in p.values())
        pp = conv_dict(p, p)
        S2 = sum(pp.get(s, Fraction(0)) for s in Y2)   # sum_{y in Y} (p*p)(2y), Y2=2Y
        lhs = S1 + S2
        if lhs * A < 1: fail_w1 += 1
        min_slack_w1 = min(min_slack_w1, float(lhs * A - 1))
        # MS: E_H <= (1-1/A)/2  (A>=1 since X nonempty)
        EH = Fraction(0)
        for a, b in itertools.combinations(X, 2):
            if a + b not in Y2:
                EH += p[a] * p[b]
        if A >= 1 and EH > (1 - Fraction(1, A)) / 2: fail_ms += 1
    record("W1_bruteforce", fail_w1 == 0,
           f"150 random small graphs (n<=8), alpha by enumeration, rational p; "
           f"failures={fail_w1}; min(A*LHS-1)={min_slack_w1:.6f}")
    record("MotzkinStraus_bound_used_in_W1", fail_ms == 0,
           f"same 150 graphs; E_H <= (1-1/alpha)/2; failures={fail_ms}")

    # ---- gradient by float finite differences
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import capacity as C
    max_err = 0.0
    for _ in range(12):
        vals = list(range(int(rng.integers(3, 9))))
        prob = C.Problem(vals)
        p = C.clean(rng.dirichlet(np.ones(len(vals))))
        _, g = prob.energy_grad(p)
        for t in range(len(vals)):
            h = 1e-6
            pp_ = p.copy(); pp_[t] += h
            pm_ = p.copy(); pm_[t] -= h
            fd = (prob.energy(pp_) - prob.energy(pm_)) / (2 * h)
            max_err = max(max_err, abs(fd - g[t]))
    record("gradient_formula_4triple_finitediff", max_err < 1e-4,
           f"12 random p (float, numeric check): max |fd - 4*triple| = {max_err:.3e}")

    # ---- dual chain inequality (numeric)
    max_viol = -np.inf
    for _ in range(200):
        n = int(rng.integers(2, 10))
        vals = sorted(rng.choice(np.arange(0, 13), size=n, replace=False).tolist())
        vals = [int(v) for v in vals]
        prob = C.Problem(vals)
        p = C.clean(rng.dirichlet(np.ones(n)))
        q = C.clean(rng.dirichlet(np.ones(n)))
        Ep, Eq = prob.energy(p), prob.energy(q)
        lhs = float(q @ prob.triple_F(p))
        max_viol = max(max_viol, lhs ** 2 / (Ep ** 1.5 * Eq ** 0.5) if Ep > 0 and Eq > 0 else 0.0)
    record("dual_chain_inequality", max_viol <= 1.0 + 1e-9,
           f"200 random float p,q: max (sum q*triple_p)^2/(E(p)^1.5 E(q)^0.5) = {max_viol:.6f} (must be <=1)")

    # ---- W2 ingredients on random float p: U<=sqrt(E), V<=sqrt|Y| sqrt(E)
    maxv = 0.0
    for _ in range(200):
        n = int(rng.integers(2, 11))
        X = sorted(rng.choice(np.arange(0, 13), size=n, replace=False).tolist())
        X = [int(v) for v in X]
        Y2 = sorted(rng.choice(np.arange(0, 25), size=int(rng.integers(1, 7)), replace=False).tolist())
        prob = C.Problem(X)
        p = C.clean(rng.dirichlet(np.ones(n)))
        E = prob.energy(p)
        U = float(np.sum(p ** 2))
        qq = prob.conv(p)
        smap = {s: qq[i] for i, s in enumerate(prob.sums)}
        V = sum(smap.get(int(s), 0.0) for s in Y2)
        maxv = max(maxv, U / np.sqrt(E), V / (np.sqrt(len(Y2)) * np.sqrt(E)))
    record("W2_ingredients", maxv <= 1.0 + 1e-12,
           f"200 random float trials: max(U/sqrt(E), V/(sqrt|Y|sqrt(E))) = {maxv:.6f} (must be <=1)")

    allpass = all(c["pass"] for c in checks)
    doc = {"date": "2026-12-15", "all_pass": allpass,
           "note": "Sanity checks of paper-proof identities; not themselves proofs. See CAPACITY.md.",
           "checks": checks}
    RESULTS.mkdir(parents=True, exist_ok=True)
    (RESULTS / "verify_theory.json").write_text(json.dumps(doc, indent=1), encoding="utf-8")
    for c in checks:
        print(("PASS " if c["pass"] else "FAIL ") + c["check"] + " — " + c["detail"])
    print("ALL PASS" if allpass else "SOME FAILED")
    return 0 if allpass else 1


if __name__ == "__main__":
    sys.exit(main())
