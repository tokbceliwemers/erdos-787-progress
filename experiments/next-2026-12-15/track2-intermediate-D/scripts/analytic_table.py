"""Analytic large-lambda table for Track 2 (INTERMEDIATE-D.md).

All formulas are [Checked computation] from the definitions in the note:
A = C*lambda^3 (C=1 in tables unless stated), t_R = ceil(4*log2(2A)),
Theorem (gap class) step cap T <= log2(32*A), Phase-1 h, optimised
sufficient-probe steps, heuristic random-graph floor q ~ lambda^-2.
No randomness. Writes results/analytic_table.json and .md.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results")
os.makedirs(OUT, exist_ok=True)


def dichotomy_check():
    # Verify the algebra: qL/2 <= A(1+4qY)  implies  (qY<=1/4 => qL<=4A)
    # or (qY>=1/4 => Y>=L/(16A)), over a random grid.
    import random
    rng = random.Random(1)
    for _ in range(200000):
        L = 10 ** rng.uniform(0, 12)
        A = 10 ** rng.uniform(-2, 6)
        q = 10 ** rng.uniform(-12, 0)
        Y = 10 ** rng.uniform(0, 12)
        if q * L / 2 <= A * (1 + 4 * q * Y) + 1e-300:
            if q * Y <= 0.25:
                # need qL <= 4A up to the slack in the hypothesis:
                # qL/2 <= A(1+4qY) <= 2A  => qL <= 4A
                assert q * L <= 4 * A * (1 + 1e-9)
            else:
                # 1 <= 4qY, so qL/2 <= A*8qY => L <= 16 A Y
                assert L <= 16 * A * Y * (1 + 1e-9)
    return "dichotomy algebra OK on 200k random grid points"


def suff_steps(lam, rho, beta=0.5, f_frac=0.1):
    """Steps until block mass D_i = N*rho^-i falls to f_frac * backbone
    mass qN, q=lambda^-beta, i.e. rho^i = 1/(f_frac*q)."""
    q = lam ** (-beta)
    return math.log(1.0 / (f_frac * q)) / math.log(rho)


def ratio_ok(lam, rho, beta=0.5):
    """Largest backbone fraction f=Q/D_i (at last step) compatible with
    ratio n_{i+1}/n_i=(1/rho+f)/(1+f) <= 1/2:  f <= 1-2/rho (rho>2)."""
    if rho <= 2:
        return 0.0
    return 1.0 - 2.0 / rho


def main():
    rows = []
    for lam in [12.0, 200.0, 1e4, 1e8, 1e12, 1e16]:
        A = lam ** 3  # C=1
        tR = math.ceil(4 * math.log2(2 * A))
        Tnec = math.log2(32 * A)  # Theorem: T <= log2(32A)
        hP1 = math.floor(math.log(lam) / (4 * math.log(3))) if lam > 1 else 0
        # optimised sufficient probe (Section A/S2 of note): rho->2+,
        # f ~ 1/log(lambda), q=lambda^-1/2: T ~ log_rho(1/(qf)) ~ (1/2)log2(lam)
        Tsuff_opt = 0.5 * math.log2(lam)
        Theur = 2.0 * math.log2(lam)  # heuristic q>=lambda^-2 floor, rho=2
        rows.append({
            "lambda": lam, "A=C=1 lambda^3": A, "t_R": tR,
            "h_phase1": hP1, "h_phase1/t_R": hP1 / tR,
            "T_nec=log2(32A)": Tnec, "T_nec/t_R": Tnec / tR,
            "T_suff_opt~0.5log2lam": Tsuff_opt, "T_suff_opt/t_R": Tsuff_opt / tR,
            "T_heuristic_qlam-2": Theur, "T_heuristic/t_R": Theur / tR,
            "q_floor_suff_lam^-1/2": lam ** -0.5,
            "q_floor_heuristic_lam^-2": lam ** -2,
            "q_floor_nec_1/A": 1.0 / A,
            "retention_threshold/N=1/(8A^2)": 1.0 / (8 * A * A),
            "backboneW/threshold~12A^2": 12 * A * A,
            "steps_backboneonly_q0=1_to_lam^-1/2_rho2": 0.5 * math.log2(lam),
            "steps_backboneonly_to_1/A_rho2": math.log2(A),
        })
    # rho scan for the sufficient probe at very large lambda
    scan = []
    for lam in [1e8, 1e16]:
        best = None
        for rho10 in range(201, 401):  # rho = 2.01 .. 4.00
            rho = rho10 / 100.0
            f = min(0.1, 0.9 * ratio_ok(lam, rho, 0.5))
            if f <= 0:
                continue
            i = suff_steps(lam, rho, 0.5, f)
            if best is None or i > best["i_max"]:
                best = {"lambda": lam, "rho": rho, "f_max_used": f, "i_max": i}
        scan.append(best)
    out = {"dichotomy_check": dichotomy_check(), "table_C1": rows, "rho_scan_sufficient_probe_beta0.5": scan,
           "limits": {
               "h_phase1/t_R -> ln2/(48 ln3)": math.log(2) / (48 * math.log(3)),
               "T_nec/t_R -> 3/12": 0.25,
               "T_suff_opt/t_R -> 0.5/12": 0.5 / 12,
               "T_heuristic/t_R -> 2/12": 2 / 12,
           }}
    with open(os.path.join(OUT, "analytic_table.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    lines = ["# Analytic table (C=1, A=lambda^3) [Checked computation]",
             "", out["dichotomy_check"], "",
             "| lambda | t_R | h_P1 | h/t_R | T_nec=log2(32A) | T_nec/t_R | T_suff~.5log2lam/t_R | T_heur/t_R |",
             "|---|---|---|---|---|---|---|---|"]
    for r in rows:
        lines.append(f"| {r['lambda']:.0e} | {r['t_R']} | {r['h_phase1']} | {r['h_phase1/t_R']:.4f} | {r['T_nec=log2(32A)']:.2f} | {r['T_nec/t_R']:.4f} | {r['T_suff_opt/t_R']:.4f} | {r['T_heuristic/t_R']:.4f} |")
    lines += ["", "Limits: " + "; ".join(f"{k} = {v:.4f}" for k, v in out["limits"].items()), "",
              "Rho-scan (sufficient probe, beta=1/2):"]
    for b in scan:
        lines.append(f"- lambda={b['lambda']:.0e}: best rho={b['rho']}, f={b['f_max_used']:.4f}, i_max={b['i_max']:.2f} steps "
                     f"(vs 0.5*log2(lambda)={0.5*math.log2(b['lambda']):.2f})")
    with open(os.path.join(OUT, "analytic_table.md"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
