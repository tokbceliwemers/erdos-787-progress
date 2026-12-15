#!/usr/bin/env python3
"""
Track 4 (2026-12-15): numerical stress tests for the general-measure Chang bound

    sum_{gamma in sigma} |p_hat(gamma)|^2  <=  2 log(M * P2(p))

for dissociated sigma in Z_M^dual, p an arbitrary probability on Z_M.
This is a SANITY CHECK of a proved-on-paper inequality (see ../LOWD-CLOSE.md),
not evidence for it: finite searches only.

Also:
 - atom+spread mixtures: D, tau=1/(8D), tiny-atom vs log(M*P2) behaviour;
 - a mu-vs-p spectrum transfer counterexample for ARBITRARY p (not minimizers);
 - the intermediate Bernstein/Jensen/Cauchy-Schwarz chain at t=1/4 on one case;
 - illustrative loss arithmetic for the low-D corollary (labelled arithmetic).

Deterministic seeds.  Run:  python scripts/general_chang_stress.py
(from the track4-lowD-close directory)
"""
import json
import math
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "results.json"

rng_master = np.random.default_rng(20261215)


def phat(p):
    return np.fft.fft(p)  # sum_x p[x] exp(-2 pi i gamma x / M); magnitudes are |p_hat|


def params(p):
    M = len(p)
    P2 = float(np.sum(p * p))
    h = np.abs(phat(p))
    E = float(np.sum(h ** 4) / M)
    D = P2 / E if E > 0 else float("nan")
    return dict(M=int(M), P2=P2, MP2=float(M * P2), E=E, D=float(D),
                pmax=float(np.max(p)), supp=int(np.sum(p > 0)),
                minatom=float(np.min(p[p > 0])) if np.any(p > 0) else 0.0)


def greedy_dissociated(order, M):
    """Greedy maximal dissociated subset of Z_M (dual elements 0..M-1):
    subset sums mod M all distinct."""
    sums = {0}
    sigma = []
    for g in order:
        g = int(g) % M
        new = {(s + g) % M for s in sums}
        if new.isdisjoint(sums):
            sigma.append(g)
            sums |= new
    return sigma


def bound_ratio(p, sigma):
    M = len(p)
    h = np.abs(phat(p))
    S = float(np.sum(h[sigma] ** 2)) if sigma else 0.0
    MP2 = M * float(np.sum(p * p))
    b = 2.0 * math.log(MP2) if MP2 > 1.0 else 0.0
    ratio = (S / b) if b > 0 else (0.0 if S == 0 else float("inf"))
    return S, b, ratio


def check_case(name, p, extra_random_orders=0, seed=0):
    M = len(p)
    h = np.abs(phat(p))
    order_desc = list(np.argsort(-h))
    sigma = greedy_dissociated(order_desc, M)
    S, b, ratio = bound_ratio(p, sigma)
    best = (ratio, "descending-|phat|", sigma, S)
    if extra_random_orders:
        r = np.random.default_rng(seed)
        for _ in range(extra_random_orders):
            sig = greedy_dissociated(r.permutation(M), M)
            Ss, bs, rs = bound_ratio(p, sig)
            if rs > best[0]:
                best = (rs, "random-order", sig, Ss)
    prm = params(p)
    tau = 1.0 / (8.0 * prm["D"]) if prm["D"] > 0 else float("nan")
    S_tau = int(np.sum(h >= tau))
    # greedy dissociated inside S_tau (descending)
    order_tau = [g for g in order_desc if h[g] >= tau]
    sig_tau = greedy_dissociated(order_tau, M)
    S_tau_sum, _, ratio_tau = bound_ratio(p, sig_tau)
    return {
        "name": name, **prm,
        "bound_2logMP2": b,
        "greedy_desc_sigma_size": len(sigma),
        "greedy_desc_sum": S,
        "greedy_desc_ratio": ratio,
        "best_ratio_over_orders": best[0],
        "best_order_kind": best[1],
        "best_sigma_size": len(best[2]),
        "tau_1_over_8D": tau,
        "S_tau_size": S_tau,
        "greedy_in_Stau_size": len(sig_tau),
        "greedy_in_Stau_sum": S_tau_sum,
        "greedy_in_Stau_ratio_vs_2logMP2": ratio_tau,
        "log_Mpmax_bound_2log": 2.0 * math.log(M * prm["pmax"]) if M * prm["pmax"] > 1 else 0.0,
        "minatom_bound_2log_1_over_c0supp": (2.0 * math.log(1.0 / (prm["minatom"] * prm["supp"]))
                                             if prm["minatom"] * prm["supp"] > 0 else None),
        "kappa_pmax_over_P2": prm["pmax"] / prm["P2"],
    }


def bernstein_chain_check():
    """Verify each step of the paper proof at t=1/4 on one explicit case."""
    M = 64
    r = np.random.default_rng(7)
    p = r.dirichlet(np.full(M, 0.7))
    h = np.abs(phat(p))
    sigma = greedy_dissociated(list(np.argsort(-h)), M)
    a = phat(p)  # a_gamma = sum_x p(x) conj(gamma_char(x)), gamma_char(x)=exp(+2pi i gamma x/M)
    x = np.arange(M)
    # bernFun(x) = sum_{gamma in sigma} Re(a_gamma * exp(+2pi i gamma x/M))
    Emat = np.exp(2j * np.pi * np.outer(x, np.array(sigma)) / M)
    F = np.real(Emat @ a[sigma])
    S1 = float(np.sum(h[sigma] ** 2))
    Ep_F = float(np.sum(p * F))
    t = 0.25
    Ep_exp_tF = float(np.sum(p * np.exp(t * F)))
    Ep_exp_2tF = float(np.sum(p * np.exp(2 * t * F)))
    Eunif_exp_4tF = float(np.mean(np.exp(4 * t * F)))
    cosh_prod = float(np.prod(np.cosh(4 * t * h[sigma]))) if sigma else 1.0
    MP2 = M * float(np.sum(p * p))
    lhs = math.exp(2 * t * S1)
    step1 = Ep_exp_tF ** 2            # Jensen squared: exp(2t S1) <= (E_p exp(tF))^2
    step2 = Ep_exp_2tF                # Cauchy-Schwarz under p
    step3 = math.sqrt(MP2) * math.sqrt(Eunif_exp_4tF)   # Cauchy-Schwarz under uniform
    step4 = math.sqrt(MP2) * math.sqrt(cosh_prod)       # Bernstein
    step5 = math.sqrt(MP2) * math.exp(4 * t * t * S1)   # cosh(s) <= exp(s^2/2)
    return {
        "M": M, "sigma_size": len(sigma), "S1": S1, "E_p_F": Ep_F,
        "E_p_F_minus_S1": Ep_F - S1,
        "chain_at_t_quarter": {
            "exp_2tS1": lhs,
            "le_Ep_exp_tF_sq": step1,
            "le_Ep_exp_2tF": step2,
            "le_sqrtMP2_sqrt_Eunif_exp4tF": step3,
            "le_sqrtMP2_sqrt_prodcosh4t": step4,
            "le_sqrtMP2_exp_4t2S1": step5,
        },
        "chain_ok": bool(lhs <= step1 * (1 + 1e-9) and step1 <= step2 * (1 + 1e-9)
                         and step2 <= step3 * (1 + 1e-9) and step3 <= step4 * (1 + 1e-9)
                         and step4 <= step5 * (1 + 1e-9)),
        "conclusion_S1_le_2logMP2": bool(S1 <= 2 * math.log(MP2) + 1e-12),
        "two_logMP2": 2 * math.log(MP2),
    }


def loss_arithmetic():
    """Illustrative arithmetic for LOWD-CLOSE.md corollary (C=1, D0=2 labels only).

    The explicit constants (128*D0^2 etc.) are large, so the sufficient
    inequality logLambda <= log(N/2) only kicks in at very large lambda;
    the table spans that crossover honestly rather than claiming practicality.
    Overflow-safe in log(g0).
    """
    rows = []
    D0 = 2.0
    for lam in [100.0, 1000.0, 1e5, 1e7, 1e9, 1e12]:
        A = lam ** 3
        t = math.ceil(4 * math.log2(2 * A))
        for label, logg0 in [("dense logg0=log(lam)", math.log(lam)),
                             ("logg0=sqrt(lam)", math.sqrt(lam)),
                             ("logg0=lam/2", lam / 2)]:
            # log((3*g0+1)*D0), stably:
            log_3g0p1 = (logg0 + math.log(3.0) + math.log1p(math.exp(-logg0) / 3.0)
                         if logg0 > 50 else math.log(3 * math.exp(logg0) + 1))
            dlog = log_3g0p1 + math.log(D0) + t * math.log(4)
            d = 128 * D0 ** 2 * dlog
            L = math.ceil(16 * math.pi * D0 * d) + 1 if d >= 1 else 2
            logLam = d * math.log(L) + math.log(t) + t * (d * math.log(2) + math.log(A))
            logNhalf = lam - 2 * math.log(2)  # lam=log(2N); log(N/2)=lam-2log2
            rows.append({"lambda": lam, "hull": label, "logg0": logg0, "A": A, "t_R": t,
                         "Delta_log_bound": dlog, "d_bound_128D0sqDelta": d,
                         "L_bound": L,
                         "logLambda_bound": logLam, "log_N_over_2": logNhalf,
                         "sufficient_Lambda_le_Nhalf": bool(logLam <= logNhalf)})
    return rows


def main():
    cases = []
    # 1. Random Dirichlet probabilities (arbitrary p, NOT minimizers)
    for M in [32, 64, 128]:
        for k, alpha in enumerate([0.2, 1.0, 5.0]):
            r = np.random.default_rng(1000 + 17 * M + k)
            p = r.dirichlet(np.full(M, alpha))
            cases.append(check_case(f"dirichlet_M{M}_alpha{alpha}", p,
                                    extra_random_orders=60, seed=50 + k))
    # 2. Uniform on structured subsets
    for M, name, supp in [
        (128, "uniform_interval64_in_Z128", np.arange(64)),
        (256, "uniform_interval128_in_Z256", np.arange(128)),
        (256, "uniform_subgroup128_in_Z256", np.arange(0, 256, 2)),
        (1024, "uniform_subgroup512_in_Z1024", np.arange(0, 1024, 2)),
        (256, "uniform_Sidonish_powers2", np.array([2 ** i for i in range(8)])),
    ]:
        p = np.zeros(M); p[supp] = 1.0 / len(supp)
        cases.append(check_case(name, p, extra_random_orders=30, seed=3))
    # 3. Atom + uniform-over-whole-group mixtures p=(1-a)U + a*delta0
    atom_cases = []
    for M in [256, 1024]:
        for a in [0.5, 0.1, 1.0 / math.sqrt(M), 0.01, 1.0 / M]:
            p = np.full(M, (1 - a) / M); p[0] += a
            c = check_case(f"atomplusuniform_M{M}_a{a:.6g}", p,
                           extra_random_orders=20, seed=9)
            atom_cases.append(c); cases.append(c)
    # 4. Tiny-atom mixtures: uniform on interval of length n plus atom eps at an outside point.
    #    min-atom blows up in 2log(1/(eps*n)) while log(M*P2) stays bounded.
    tiny_cases = []
    for eps in [1e-3, 1e-6, 1e-9, 1e-12]:
        M = 512; n = 256
        p = np.zeros(M); p[:n] = (1 - eps) / n; p[n] = eps
        c = check_case(f"tinyatom_eps{eps:g}", p, extra_random_orders=10, seed=11)
        tiny_cases.append(c); cases.append(c)
    # 5. mu-vs-p transfer counterexample for arbitrary p: p=(1-a)U_G + a delta0, a=1/2.
    #    MU = uniform over supp(p)=G: mu_hat(gamma)=0 for gamma!=0, |p_hat|=a there.
    M = 256; a = 0.5
    p = np.full(M, (1 - a) / M); p[0] += a
    mu = np.full(M, 1.0 / M)
    hp = np.abs(phat(p)); hm = np.abs(phat(mu))
    transfer = {
        "M": M, "a": a,
        "min_gamma_ne0_abs_phat": float(np.min(hp[1:])),
        "max_gamma_ne0_abs_muhat": float(np.max(hm[1:])),
        "params_p": params(p),
        "note": "p is NOT an energy minimizer on G (uniform is); shows Spec(p) vs Spec(mu_supp) "
                "inclusion is false for arbitrary probabilities, so a mu-route needs an extra "
                "minimizer-specific transfer lemma. The direct p-Chang proof needs none.",
    }
    chain = bernstein_chain_check()
    max_ratio = max(c["best_ratio_over_orders"] for c in cases)
    results = {
        "description": "Stress tests for sum_{dissociated sigma} |p_hat|^2 <= 2log(M*P2). "
                       "Sanity checks of a paper proof; finite search only.",
        "worst_best_ratio_over_all_cases_and_orders": max_ratio,
        "all_cases_ratio_le_1": bool(max_ratio <= 1.0 + 1e-9),
        "bernstein_chain_check": chain,
        "atomplusuniform_cases": atom_cases,
        "tinyatom_cases": tiny_cases,
        "mu_vs_p_transfer_counterexample_arbitrary_p": transfer,
        "loss_arithmetic_illustrative_C1_D0_2": loss_arithmetic(),
        "cases": cases,
    }
    OUT.write_text(json.dumps(results, indent=2))
    print(f"wrote {OUT}")
    print(f"worst ratio (<=1 predicted): {max_ratio:.6f}")
    print(f"bernstein chain ok: {chain['chain_ok']}, conclusion ok: {chain['conclusion_S1_le_2logMP2']}")
    for c in atom_cases:
        print(f"atom M={c['M']} pmax={c['pmax']:.4g} MP2={c['MP2']:.4g} D={c['D']:.4g} "
              f"tau={c['tau_1_over_8D']:.4g} |S_tau|={c['S_tau_size']} "
              f"greedyStau={c['greedy_in_Stau_size']} ratio={c['greedy_in_Stau_ratio_vs_2logMP2']:.4f}")
    for c in tiny_cases:
        print(f"tinyatom min={c['minatom']:.1e} D={c['D']:.4f} MP2={c['MP2']:.4f} "
              f"2logMP2={c['bound_2logMP2']:.4f} minatom-bound={c['minatom_bound_2log_1_over_c0supp']:.4f} "
              f"greedyStau_ratio={c['greedy_in_Stau_ratio_vs_2logMP2']:.4f}")


if __name__ == "__main__":
    main()
