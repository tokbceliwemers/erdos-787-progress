"""Compute (star) profiles for existing Round4 hosts + dyadic/interval/rho families.
Independent verification of the increment and R identities. Saves results/profile_existing.json
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ, check_increment_identity, check_R_identity

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R4 = os.path.join(os.path.dirname(ROOT), "round4-pos-lower")

def summarise(A, label):
    p = profile(A)
    bad1 = check_increment_identity(p)
    bad2 = check_R_identity(p)
    assert not bad1 and not bad2, (label, bad1[:3], bad2[:3])
    # slack at end of top band
    t1 = p["t1_topband"]
    slack_t1 = p["slack"][t1 - 1] if t1 >= 1 and p["k"] >= t1 else None
    # ratios
    ratios = []
    for idx in range(1, p["k"]):
        im = idx + 1
        ratios.append(p["P"][idx] / (2 * im * im - 2 * im))
    row = {
        "label": label, "n": p["n"], "k": p["k"], "t1": t1,
        "sumU": p["sumU"], "sumU_over_k2": (p["sumU"] / p["k"] ** 2 if p["k"] else 0),
        "P_final": p["P"][-1] if p["k"] else 0,
        "Pfinal_over_2k2": (p["P"][-1] / (2 * p["k"] ** 2 - 2 * p["k"]) if p["k"] >= 2 else 0),
        "max_excess_ge2": p["max_excess_i_ge2"],
        "argmax_excess_1based": p["argmax_excess_1based"],
        "max_ratio_ge2": max(ratios) if ratios else 0,
        "argmax_ratio_1based": (ratios.index(max(ratios)) + 2) if ratios else None,
        "slack_at_t1": slack_t1,
        "min_slack_ge2": min(p["slack"][1:]) if p["k"] >= 2 else None,
        "B_head": p["B"][:12], "U_head": p["U"][:12],
    }
    print(f"{label}: n={p['n']} k={p['k']} t1={t1} sumU/k2={row['sumU_over_k2']:.3f} "
          f"maxexc(>=2)={row['max_excess_ge2']} maxratio={row['max_ratio_ge2']:.3f}@{row['argmax_ratio_1based']} slack_t1={slack_t1}")
    return row, p

def main():
    out = []
    profiles = {}
    for (c, J) in [(4, 1), (8, 2), (16, 3), (24, 5), (40, 3), (64, 5), (32, 8), (64, 9), (128, 5)]:
        A = dyadicJ(c, J)
        row, p = summarise(A, f"dyadic c{c} J{J}")
        out.append(row); profiles[row["label"]] = p
    for N in [50, 85, 200, 400]:
        row, p = summarise(list(range(1, N + 1)), f"interval{N}")
        out.append(row); profiles[row["label"]] = p
    # hillU host
    hill = json.load(open(os.path.join(R4, "instances", "hillU_ratio_host.json")))
    row, p = summarise(hill["A"], "hillU_ratio_host (R4)")
    out.append(row); profiles[row["label"]] = p
    # detailed dump for dyadic c64 J5 and hillU (full profiles)
    detail = {}
    for lab in ["dyadic c64 J5", "hillU_ratio_host (R4)", "dyadic c40 J3"]:
        p = profiles[lab]
        detail[lab] = {kk: p[kk] for kk in ["B", "U", "R", "S", "P", "slack", "gaps", "q_earlier_ge2", "pairs_lt2_cum", "pairs_ge2_cum"]}
    json.dump({"summary": out, "detail_profiles": detail}, open(os.path.join(ROOT, "results", "profile_existing.json"), "w"), indent=1)
    print("saved results/profile_existing.json; identities verified on all hosts")

if __name__ == "__main__":
    main()
