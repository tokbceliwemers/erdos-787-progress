"""Phase 4 Fourier/Bohr stress tests (numerical only).

Normalization (1D cyclic model Z_M):
  phat(g) = sum_x p(x) exp(-2 pi i g x / M)      (numpy fft, unnormalized)
  E = sum_s (p*p)_cyc(s)^2 = (1/M) sum_g |phat(g)|^4
  psihat(g) = |phat(g)|^2 phat(g) / E
  psi(x) = (1/M) sum_g psihat(g) exp(+2 pi i g x / M)   (numpy ifft)
Tail bound tested: |psi_{S^c}(x)| <= tau * D,  S={g:|phat|>=tau}, D=sum p^2/E.

All p here are UNIFORM on the stated set (not capacity minimizers), except
where labelled.  Results are numerical evidence, not proofs.
"""
import json, math, itertools
import numpy as np

OUT = {"meta": {"numpy": np.__version__}}

def analyze_1d(name, support, M):
    support = sorted(set(int(x) % M for x in support))
    n = len(support)
    p = np.zeros(M); p[support] = 1.0 / n
    phat = np.fft.fft(p)
    pp = np.fft.ifft(phat ** 2).real          # cyclic p*p
    E = float(pp @ pp)
    P2 = float(p @ p)
    D = P2 / E
    tau = 1.0 / (8.0 * D)
    S = np.abs(phat) >= tau
    K = int(S.sum())
    psihat = (np.abs(phat) ** 2) * phat / E
    psi = np.fft.ifft(psihat).real
    tail = np.fft.ifft(np.where(S, 0.0, psihat))
    tail_max = float(np.max(np.abs(tail)))
    # max ordered representation count of support (integer, no wrap: support in [0,M/3])
    from collections import Counter
    cnt = Counter()
    for a in support:
        for b in support:
            cnt[a + b] += 1
    Rmax = max(cnt.values())
    res = {
        "name": name, "M": M, "n_support": n, "P2": P2, "E_uniform": E,
        "D_uniform": D, "tau_1_over_8D": tau, "K_tau": K,
        "counting_bound_K_le_MP2_over_tau2": float(M * P2 / tau ** 2),
        "tail_max_abs": tail_max, "tau_times_D": tau * D,
        "sum_psi": float(psi.sum()), "one_over_E": 1.0 / E,
        "psi_min_on_support": float(psi[support].min()),
        "psi_max_on_support": float(psi[support].max()),
        "psi_global_max": float(psi.max()), "psi_global_min": float(psi.min()),
        "Rmax_ordered_reps": int(Rmax),
        "W_uniform_1_over_E": 1.0 / E,
    }
    # boxes by character gamma=1, L divisions (intervals in Z_M)
    for L in (8, 16, 32, 64):
        if L > M: continue
        osc_supp = 0.0; min_supp_box = np.inf
        index = (np.arange(M) * L) // M
        for b in range(L):
            idx = np.where(index == b)[0]
            if len(idx) == 0: continue
            if np.any(np.isin(idx, support)):
                osc_supp = max(osc_supp, float(psi[idx].max() - psi[idx].min()))
                min_supp_box = min(min_supp_box, float(psi[idx].min()))
        res[f"gamma1_L{L}_maxosc_boxes_meeting_supp"] = osc_supp
        res[f"gamma1_L{L}_minpsi_boxes_meeting_supp"] = float(min_supp_box)
    OUT[name] = res
    print(json.dumps(res, indent=1))
    return res, p, psi, phat, support

def ap_refined(name, support, M, s, L1):
    # boxes: residue mod s  x  interval of length M/L1 along Z_M
    n = len(support); p = np.zeros(M); p[support] = 1.0 / n
    phat = np.fft.fft(p); E = float(np.sum(np.fft.ifft(phat**2).real ** 2))
    psi = np.fft.ifft((np.abs(phat)**2) * phat / E).real
    boxes = {}
    for x in range(M):
        key = (x % s, (x * L1) // M)
        boxes.setdefault(key, []).append(x)
    osc = 0.0; mn = np.inf; nmeet = 0
    suppset = set(support)
    for key, idx in boxes.items():
        if suppset.intersection(idx):
            nmeet += 1
            osc = max(osc, float(psi[idx].max() - psi[idx].min()))
            mn = min(mn, float(psi[idx].min()))
    r = {"case": name, "s": s, "L1": L1, "n_boxes_total": len(boxes),
         "n_boxes_meeting_supp": nmeet, "max_osc_meeting_supp": osc,
         "min_psi_meeting_supp_boxes": float(mn)}
    OUT[name] = r; print(json.dumps(r, indent=1)); return r

def dissociated_candidate_boxes_1d(name, support, M, gammas, L):
    n = len(support); p = np.zeros(M); p[support] = 1.0 / n
    phat = np.fft.fft(p); E = float(np.sum(np.fft.ifft(phat**2).real ** 2))
    psi = np.fft.ifft((np.abs(phat)**2) * phat / E).real
    boxes = {}
    xs = np.arange(M)
    keys = np.zeros((M, len(gammas)), dtype=int)
    for j, g in enumerate(gammas):
        keys[:, j] = ((g * xs) % M) * L // M
    suppset = set(support)
    osc = 0.0; mn = np.inf; nmeet = 0
    for x in range(M):
        boxes.setdefault(tuple(keys[x]), []).append(x)
    for idx in boxes.values():
        if suppset.intersection(idx):
            nmeet += 1
            osc = max(osc, float(psi[idx].max() - psi[idx].min()))
            mn = min(mn, float(psi[idx].min()))
    r = {"case": name, "gammas": gammas, "L_per_char": L, "n_boxes": len(boxes),
         "n_meeting_supp": nmeet, "max_osc": osc, "min_psi_meeting": float(mn)}
    OUT[name] = r; print(json.dumps(r, indent=1)); return r

def greedy_sidon(n_target, limit=200000):
    S = []; sums = set()
    x = 0
    while len(S) < n_target and x < limit:
        ok = True
        for y in S:
            if (x + y) in sums or x + x in sums and False:
                ok = False; break
        # check all sums x+y (y in S, y<x) and 2x distinct from existing and each other
        news = [x + y for y in S] + [2 * x]
        if len(set(news)) == len(news) and not (set(news) & sums):
            S.append(x); sums.update(news)
        x += 1
    return S

def branch_identity_test():
    # xi_j(x)=exp(2pi i gamma_j x /Mm), eta_j half-frequency. Box arcs length 1/3 (L=3).
    # Test: x,y same eta-branch, x+y even, z=(x+y)/2 => xi(z) in same xi-box as x,y.
    Mm = 60; gammas = [7, 23]; L = 3
    def phase_idx(x, j, half=False):
        g = gammas[j]
        if half: return ((g * x) % (2 * Mm)) * (2 * L) // (2 * Mm) if False else int((((g * x) % (2*Mm)) / (2*Mm)) * (2*L)) % (2*L)
        return int((((g * x) % Mm) / Mm) * L) % L
    # finer: eta-box index with 2L divisions on doubled circle (mod 2Mm), xi-box with L on Mm.
    # branch determined by eta index; xi box = eta index // 2 (since doubling maps eta arc to xi arc)
    def eta_idx(x, j):
        return int((((gammas[j] * x) % (2 * Mm)) / (2 * Mm)) * (2 * L)) % (2 * L)
    def xi_idx(x, j):
        return int((((gammas[j] * x) % Mm) / Mm) * L) % L
    rng = np.random.default_rng(0); tested = 0; bad = 0
    by_branch = {}
    for x in range(-200, 400):
        key = tuple(eta_idx(x, j) for j in range(2))
        by_branch.setdefault(key, []).append(x)
    for key, pts in by_branch.items():
        for x, y in itertools.combinations(pts[:14], 2):
            if (x + y) % 2: continue
            z = (x + y) // 2; tested += 1
            if xi_idx(z, 0) != xi_idx(x, 0) or xi_idx(z, 1) != xi_idx(x, 1) or xi_idx(z, 0) != xi_idx(y, 0):
                bad += 1
    r = {"branch_identity_tested_pairs": tested, "violations": bad,
         "note": "eta-branch (2L divisions, doubled modulus) => xi(z) in xi-box; boundary arcs half-open"}
    OUT["branch_identity"] = r; print(json.dumps(r, indent=1)); return r

def alpha_milp(F, Fnext):
    # exact max independent set in G(F,Fnext) via scipy HiGHS MILP (integer)
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    n = len(F); pos = {v: i for i, v in enumerate(F)}; Y = set(Fnext)
    edges = []
    for i, x in enumerate(F):
        for j in range(i + 1, n):
            y = F[j]
            if (x + y) % 2 == 0 and (x + y) // 2 in Y:
                edges.append((i, j))
    if not edges: return n, edges
    A = lil_matrix((len(edges), n))
    for r, (i, j) in enumerate(edges): A[r, i] = 1; A[r, j] = 1
    res = milp(c=-np.ones(n), constraints=LinearConstraint(A.tocsr(), ub=np.ones(len(edges))),
               bounds=Bounds(0, 1), integrality=np.ones(n))
    return int(round(-res.fun)), edges

def recurrence_test():
    trials = []
    rng = np.random.default_rng(42)
    for trial in range(10):
        N0 = 48
        F0 = list(range(N0))
        allmid = sorted({(x + y) // 2 for x in F0 for y in F0 if x < y and (x + y) % 2 == 0})
        F1 = sorted(rng.choice(allmid, size=16, replace=False).tolist())
        A, _ = alpha_milp(F0, F1)
        for (label, gammas, Mm, L) in [("d1_M12_L3", [1], 12, 3), ("d2_M12_L3", [1, 5], 12, 3),
                                       ("d1_M20_L4", [3], 20, 4)]:
            d = len(gammas)
            def boxidx(x):
                return tuple(int((((g * x) % Mm) / Mm) * L) % L for g in gammas)
            boxes = {}
            for x in F0: boxes.setdefault(boxidx(x), [0, 0])[0] += 1
            for z in F1: boxes.setdefault(boxidx(z), [0, 0])[1] += 1
            worst = None
            for b, (n0q, n1q) in boxes.items():
                rhs = (2 ** d) * A * (1 + n1q)
                if worst is None or n0q - rhs > worst[0]: worst = (n0q - rhs, n0q, n1q, rhs)
            trials.append({"trial": trial, "system": label, "A_alpha_exact_MILP": A,
                           "max_n0_minus_rhs": worst[0], "violations": int(worst[0] > 0)})
    r = {"recurrence_trials": trials, "total_violations": int(sum(t["violations"] for t in trials)),
         "note": "theorem check only (numerical instances of proved recurrence); A exact via HiGHS MILP"}
    OUT["recurrence_test"] = r; print("recurrence violations:", r["total_violations"], "/", len(trials)); return r

def strips_2d():
    L = 61
    xs = np.arange(L)
    def analyze(name, support):
        p = np.zeros((L, L))
        for (a, b) in support: p[a, b] = 1.0
        p /= p.sum(); nsupp = int((p > 0).sum())
        phat = np.fft.fft2(p)
        pp = np.fft.ifft2(phat ** 2).real
        E = float(np.sum(pp ** 2)); P2 = float(np.sum(p ** 2)); D = P2 / E
        tau = 1.0 / (8 * D); K = int((np.abs(phat) >= tau).sum())
        psi = np.fft.ifft2((np.abs(phat) ** 2) * phat / E).real
        res = {"case": name, "L": L, "nsupp": nsupp, "P2": P2, "E_uniform": E,
               "D_uniform": D, "tau": tau, "K_tau": K, "total_freqs": L * L,
               "W_uniform": 1.0 / E, "psi_max": float(psi.max()),
               "psi_min_on_supp": float(psi[p > 0].min())}
        suppset = set(map(tuple, np.argwhere(p > 0)))
        for Bdiv in (5, 10):
            boxes = {}
            for a in range(L):
                for b in range(L):
                    key = ((a * Bdiv) // L, (b * Bdiv) // L)
                    boxes.setdefault(key, []).append((a, b))
            osc = 0.0; mn = np.inf; nmeet = 0
            for idx in boxes.values():
                if suppset.intersection(idx):
                    nmeet += 1; vals = psi[[i[0] for i in idx], [i[1] for i in idx]]
                    osc = max(osc, float(vals.max() - vals.min())); mn = min(mn, float(vals.min()))
            res[f"coord_blocks_B{Bdiv}_nmeet"] = nmeet
            res[f"coord_blocks_B{Bdiv}_maxosc"] = osc
            res[f"coord_blocks_B{Bdiv}_minpsi_meeting"] = float(mn)
        OUT[name] = res; print(json.dumps(res, indent=1)); return res
    line1 = [(int(x), int(x % L)) for x in xs]
    line2 = [(int(x), int((2 * x) % L)) for x in xs]
    analyze("strips2d_single_line_slope1", line1)
    analyze("strips2d_two_lines_slopes1_2", sorted(set(line1) | set(line2)))
    analyze("strips2d_two_lines_slopes1_2_plus_vertical",
            sorted(set(line1) | set(line2) | {(0, int(y)) for y in xs}))

def main():
    analyze_1d("interval_n120_M360", list(range(120)), 360)
    analyze_1d("ap_step12_n40_M1440", [12 * k for k in range(40)], 1440)
    analyze_1d("ap_step12_n120_M4320", [12 * k for k in range(120)], 4320)
    sid = greedy_sidon(36)
    OUT["sidon_greedy_support_max"] = int(max(sid))
    analyze_1d("sidon_greedy_n36", sid, 16384)
    rng = np.random.default_rng(7)
    dense = [x for x in range(960) if rng.random() < 0.125]
    analyze_1d("random_density1_8_in960", dense, 2880)
    ap_refined("ap12_refined_residue_L1_32", [12 * k for k in range(120)], 4320, 12, 32)
    ap_refined("ap12_refined_residue_L1_8", [12 * k for k in range(120)], 4320, 12, 8)
    dissociated_candidate_boxes_1d("interval_pow2_boxes", list(range(120)), 360,
                                    [1, 2, 4, 8, 16, 32], 24)
    branch_identity_test()
    recurrence_test()
    strips_2d()
    with open(__file__.replace("scripts\\fourier_stress.py", "results\\results.json").replace("scripts/fourier_stress.py", "results/results.json"), "w") as f:
        json.dump(OUT, f, indent=1)
    print("WROTE results.json")

if __name__ == "__main__":
    main()
