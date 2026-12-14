import json, os
here = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(here, "..", "results", "results.json")))


def show(name, layers):
    print("==", name)
    for L in layers:
        n = L["n"]
        wu = L["W_lower_uniform(=1/E_unif)"]
        ss = L["W_upper_sumset"]
        s = f" n={n} D_unif={wu/n:.3f} Wlb_unif/ss={wu/ss:.3f}"
        o = L.get("optimizer")
        if o:
            Dbest = 1.0 / (o["effective_support_1_over_sump2"] * o["E_best_found"])
            s += f" D_best={Dbest:.3f} Wlb_best/ss={o['W_lower_from_best']/ss:.3f} how={o['how']}"
        if L.get("backbone_W_lower_uniform") and L.get("backbone_n"):
            s += f" D_backbone_unif={L['backbone_W_lower_uniform']/L['backbone_n']:.3f} (n_bb={L['backbone_n']})"
        print(s)


F = R["families"]
show("HYB", list(F["HYB_phase1_toy_scaled"]["layers"].values()))
print("HYB steps", [(s["step"], round(s["ratio_realized"], 3), s.get("alpha_lb_realized")) for s in F["HYB_phase1_toy_scaled"]["steps"]])
show("RAND", F["RAND_uniform_control"]["layers"])
show("INT", F["INT_central_interval"]["layers"][:4])
show("BLOCKAP", F["BLOCKAP_periodic48"]["layers"])
show("APSTEP", F["APSTEP_nested"]["layers"])
print("== GREEDY chosen")
for traj, tv in F["GREEDY_capacity_descent_small"]["trajectories"].items():
    for st in tv["steps"]:
        c = st["candidates"][st["chosen"]]
        u = st["candidates"]["uniform"]
        print(traj, st["step"], "chosen", st["chosen"],
              "D_unif_chosen=", round(c["W_lower_uniform"] / c["nY"], 2),
              "Wlb_best_chosen=", round(c["W_lower_best"], 1) if c["W_lower_best"] else None,
              "Wub=", c["W_upper_sumset"],
              "| uniform D_unif=", round(u["W_lower_uniform"] / u["nY"], 2), "Wub=", u["W_upper_sumset"])
print("== 2D")
for k, v in F["TWOD_strips_slabunion"]["candidates"].items():
    print(k, "n=", v["n"], "D_unif=", round(v["W_lower_uniform"] / v["n"], 3),
          "Wlb/ss=", round(v["W_lower_uniform"] / v["W_upper_sumset"], 3),
          "alpha_lb=", v["alpha_lb"], "verified=", v["verified_independent"])
print("== analytic (C=1 rows)")
for r in R["analytic_table"]:
    if r["C"] == 1.0:
        print(f"lam={r['lambda']:g} t_tgt={r['t_target_ceil(4log2(2A))']} hB/t={r['h_B/t_target']:.3f} "
              f"hP1/t={r['h_Phase1_over_t_target']:.3f} hC/t={r['h_randC_over_t_target']:.3f} "
              f"capRho2/t={r['cap_rho2_q>=lam^-3_over_t_target']:.3f} t_cross_int={r['t_cross_WHERE_N*3^-t=N/(8A^2)']:.1f}")
