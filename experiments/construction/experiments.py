"""
Correlated midpoint-chain experiments for Erdos #787 construction track.

Representation (1-D):
  At step i, F_i values are stored as scaled integers X (numpy int64 array).
  Actual real value = X / 2**i.
  Pair midpoint of x,x' in F_i has scaled numerator (for step i+1) X+X'.
  So the pool of candidate next values (scaled for step i+1) is exactly the
  set of distinct pair sums of X from distinct pairs.  reps[z] = number of
  unordered distinct pairs with sum z (= number of representations of z as a
  midpoint).
  Integer-midpoint pool: sums divisible by 2**(i+1).

Graph G(X,Y): vertices X, edge x-x' (x!=x') iff x+x' in Y (scaled sums).
Independent set: no pair sum in Y.  Heuristic search gives LOWER bounds on
alpha (a found independent set is an exact certificate).  Clique-cover
gives a rigorous UPPER bound on alpha for a finite instance (partition
into cliques of G; an independent set meets each clique at most once).

No claim in this file is a proof about asymptotics; it generates finite
instances, certificates of failure (explicit independent sets), and
scaling data.
"""
import math, json, time, os
import numpy as np
from scipy.signal import fftconvolve

# ---------------------------------------------------------------- pool

def _pair_sums_pairs(X):
    n = len(X)
    chunks = []
    B = 256
    cols = np.arange(n)
    for s in range(0, n, B):
        e = min(n, s + B)
        sums = X[s:e, None] + X[None, :]
        mask = cols[None, :] > np.arange(s, e)[:, None]
        chunks.append(sums[mask])
    alls = np.concatenate(chunks) if chunks else np.array([], dtype=np.int64)
    if len(alls) == 0:
        return alls, np.array([], dtype=np.int64)
    u, c = np.unique(alls, return_counts=True)
    return u, c.astype(np.int64)

def _pair_sums_fft(X):
    mn = int(X[0]); mx = int(X[-1])
    if len(X) == 1:
        return np.array([2 * mn], dtype=np.int64), np.array([0], dtype=np.int64)
    g = 0
    # gcd of differences
    d = (X[1:] - X[0]).astype(object)
    gg = 0
    for v in X[1:]:
        gg = math.gcd(gg, int(v) - mn)
        if gg == 1:
            break
    g = gg if gg > 0 else 1
    idx = ((X - mn) // g).astype(np.int64)
    R = int(idx[-1]) + 1
    ind = np.zeros(R, dtype=np.float64)
    ind[idx] = 1.0
    conv = fftconvolve(ind, ind, mode='full')
    ordered = np.rint(conv).astype(np.int64)
    diag = np.zeros(len(ordered), dtype=np.int64)
    diag[2 * idx] = 1
    reps = (ordered - diag) // 2
    mask = reps > 0
    sums = 2 * mn + np.arange(len(ordered), dtype=np.int64) * g
    return sums[mask], reps[mask]

def pair_sums(X):
    """distinct pair sums (a<a') and multiplicities."""
    X = np.sort(np.asarray(X, dtype=np.int64))
    if len(X) < 2:
        return np.array([], dtype=np.int64), np.array([], dtype=np.int64)
    mn, mx = int(X[0]), int(X[-1])
    # reduced range estimate (step at least 1)
    span = mx - mn
    # FFT if reduced range moderate; else pair enumeration if n moderate
    R_est = span + 1
    if R_est <= 3000000:
        return _pair_sums_fft(X)
    if len(X) <= 7000:
        return _pair_sums_pairs(X)
    return _pair_sums_fft(X)

# ---------------------------------------------------------------- heuristic alpha

def _gcd_step(X):
    if len(X) < 2:
        return 1
    gg = 0
    mn = int(X[0])
    for v in X[1:]:
        gg = math.gcd(gg, int(v) - mn)
        if gg == 1:
            break
    return gg if gg > 0 else 1

def greedy_independent(X, Ysums, rng, order=None, mask_positions=None):
    """One randomized greedy maximal independent set.
    X: scaled array. Ysums: scaled next-level array (pair sums landing in Y).
    mask_positions: optional boolean over X positions restricting vertex set.
    Returns list of positions in X."""
    n = len(X)
    if n == 0:
        return []
    mn = int(X[0]); g = _gcd_step(X)
    idxX = ((X - mn) // g).astype(np.int64)
    R = int(idxX[-1]) + 1 if n else 0
    alive = np.zeros(R, dtype=bool)
    if mask_positions is None:
        alive[idxX] = True
        cand_positions = np.arange(n)
    else:
        alive[idxX[mask_positions]] = True
        cand_positions = np.flatnonzero(mask_positions)
    if order is None:
        order = rng.permutation(cand_positions)
    else:
        order = np.array([p for p in order if mask_positions is None or mask_positions[p]])
    Y = np.asarray(Ysums, dtype=np.int64)
    U = []
    for pos in order:
        if not alive[idxX[pos]]:
            continue
        U.append(int(pos))
        if len(Y):
            uidx = (Y - int(X[pos]) - mn) // g
            valid = (uidx >= 0) & (uidx < R)
            alive[uidx[valid]] = False
        alive[idxX[pos]] = False
    return U

def _targeted_masks(X, rng):
    n = len(X)
    masks = []
    # contiguous windows by sorted position
    for t in [max(10, n // 8), max(10, n // 4), max(10, n // 2), n]:
        t = min(t, n)
        for s in [0, max(0, n // 2 - t // 2), max(0, n - t)]:
            m = np.zeros(n, dtype=bool); m[s:s + t] = True
            masks.append((f"window_t{t}_s{s}", m))
    # residue classes in lattice index
    mn = int(X[0]); g = _gcd_step(X)
    idxX = ((X - mn) // g).astype(np.int64)
    for s in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 32]:
        for r in range(s):
            m = (idxX % s) == r
            if m.sum() >= 5:
                masks.append((f"residue_mod{s}_r{r}", m))
    return masks

def heuristic_alpha(X, Ysums, rng, trials=20, targeted=True, targeted_trials=2):
    """Returns (best_size, best_positions, best_kind). Lower bound on alpha."""
    best = []
    best_kind = "greedy"
    n = len(X)
    if n == 0:
        return 0, [], "empty"
    for _ in range(trials):
        U = greedy_independent(X, Ysums, rng)
        if len(U) > len(best):
            best, best_kind = U, "greedy"
    if targeted:
        for name, mask in _targeted_masks(X, rng):
            # only worthwhile if mask large enough to beat current best potentially
            if int(mask.sum()) <= len(best):
                continue
            for _ in range(targeted_trials):
                U = greedy_independent(X, Ysums, rng, mask_positions=mask)
                if len(U) > len(best):
                    best, best_kind = U, name
    return len(best), best, best_kind

def verify_independent(X, Ysums, U):
    Yset = set(int(v) for v in Ysums)
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            if int(X[U[i]]) + int(X[U[j]]) in Yset:
                return False
    return True

def degrees(X, Ysums):
    """degree of each vertex in G(X,Y), via boolean lattice lookups."""
    n = len(X)
    if n == 0:
        return np.array([], dtype=np.int64)
    mn = int(X[0]); g = _gcd_step(X)
    idxX = ((X - mn) // g).astype(np.int64)
    R = int(idxX[-1]) + 1
    isX = np.zeros(R, dtype=bool); isX[idxX] = True
    Y = np.asarray(Ysums, dtype=np.int64)
    deg = np.zeros(n, dtype=np.int64)
    for i in range(n):
        if len(Y) == 0:
            break
        uidx = (Y - int(X[i]) - mn) // g
        valid = (uidx >= 0) & (uidx < R)
        # exclude self: uidx == idxX[i] happens iff Y contains 2*X[i]
        cnt = int(isX[uidx[valid]].sum())
        if np.any(valid & (uidx == idxX[i])):
            cnt -= 1
        deg[i] = cnt
    return deg

# ---------------------------------------------------------------- clique cover upper bound

def clique_cover_upper(X, Ysums, rng, attempts=3):
    """Rigorous alpha <= cover number. Partition into cliques of G greedily.
    Returns (best_count, partition_sizes) or (None,None) if too large."""
    n = len(X)
    if n > 6000:
        return None, None
    pos = {int(v): i for i, v in enumerate(X)}
    Ylist = [int(v) for v in Ysums]
    adj = []
    for i in range(n):
        xi = int(X[i]); neigh = 0
        for y in Ylist:
            j = pos.get(y - xi)
            if j is not None and j != i:
                neigh |= (1 << j)
        adj.append(neigh)
    best = None; best_sizes = None
    full = (1 << n) - 1 if n < 100000 else None
    def pick_bit(cand, att):
        if att == 0:
            return (cand & -cand).bit_length() - 1
        if att == 1:
            return cand.bit_length() - 1
        r = int(rng.integers(0, n))
        shifted = cand >> r
        if shifted:
            return r + (shifted & -shifted).bit_length() - 1
        return (cand & -cand).bit_length() - 1
    for att in range(attempts):
        uncovered = full
        sizes = []
        while uncovered:
            cand = uncovered
            clique_size = 0
            while cand:
                v = pick_bit(cand, att)
                clique_size += 1
                uncovered &= ~(1 << v)
                cand &= adj[v]
                cand &= uncovered
            sizes.append(clique_size)
        if best is None or len(sizes) < best:
            best = len(sizes); best_sizes = sizes
    return best, best_sizes

# ---------------------------------------------------------------- F0 generators (integer values)

def make_F0(kind, N, rng, **kw):
    if kind == "interval":
        return np.arange(N, dtype=np.int64)
    if kind == "periodic_blocks":
        P = kw.get("period", 24); Lb = kw.get("block", 8)
        z = np.arange(N, dtype=np.int64)
        return z[(z % P) < Lb]
    if kind == "cantor":
        k = kw.get("k", 10); base = kw.get("base", 5)
        digs = kw.get("digits", [0, 2])
        vals = np.array([0], dtype=np.int64)
        for _ in range(k):
            vals = np.concatenate([vals + d * (base ** 0) * 0 + v for v in []]) if False else vals
            # build by digit expansion from most significant side:
            new = []
            for dgt in digs:
                new.append(vals * base + dgt)
            vals = np.concatenate(new)
        return np.sort(vals)
    if kind == "random_density":
        p = kw.get("p", 0.1)
        z = np.arange(N, dtype=np.int64)
        return z[rng.random(N) < p]
    if kind == "clusters":
        K = kw.get("nclust", 40); L = kw.get("L", 50); gap = kw.get("gap", 50)
        vals = []
        for c in range(K):
            s = c * (L + gap)
            vals.extend(range(s, s + L))
        return np.array(sorted(vals), dtype=np.int64)
    if kind == "ap_step":
        step = kw.get("step", 3)
        return np.arange(0, N, step, dtype=np.int64)
    raise ValueError(kind)

# ---------------------------------------------------------------- selection rules

def select_Y(X, pool_sums, pool_reps, step_i, rule, rng, ratio=1/3, pool_type="int",
             block_B=32, period_S=64, gamma=1.0, nested_u=None, A_tgt=None):
    """Returns Ysums (scaled next-level values), info dict."""
    n = len(X)
    Dnext = 1 << (step_i + 1)
    if pool_type == "int":
        mask = (pool_sums % Dnext) == 0
    elif pool_type == "full":
        mask = np.ones(len(pool_sums), dtype=bool)
    else:
        raise ValueError(pool_type)
    ps = pool_sums[mask]; pr = pool_reps[mask]
    m_target = int(round(n * ratio))
    m_target = max(1, min(m_target, len(ps)))
    info = {"pool_size": int(len(ps)), "m_target": int(m_target), "rule": rule}
    if len(ps) == 0:
        return np.array([], dtype=np.int64), info
    if rule == "uniform":
        sel = rng.choice(len(ps), size=m_target, replace=False)
        Y = np.sort(ps[sel])
    elif rule == "weighted":
        w = (pr.astype(np.float64)) ** gamma
        w = w / w.sum()
        sel = rng.choice(len(ps), size=m_target, replace=False, p=w)
        Y = np.sort(ps[sel])
    elif rule == "top":
        order = rng.permutation(len(ps))
        # stable sort by reps descending over shuffled order => random tie break
        idx = np.argsort(-pr[order], kind="stable")
        sel = order[idx[:m_target]]
        Y = np.sort(ps[sel])
    elif rule == "block":
        # block id by real value / B; include whole blocks in random order
        block_id = ps // (B_int(block_B) * Dnext)
        uniq_sorted, inverse = np.unique(block_id, return_inverse=True)
        order_b = np.argsort(inverse, kind="stable")
        sorted_inv = inverse[order_b]
        bounds = np.flatnonzero(np.concatenate(([True], sorted_inv[1:] != sorted_inv[:-1], [True])))
        segments = [order_b[bounds[i]:bounds[i + 1]] for i in range(len(bounds) - 1)]
        seg_order = rng.permutation(len(segments))
        chosen = []
        for si in seg_order:
            chosen.extend(segments[si].tolist())
            if len(chosen) >= m_target:
                break
        chosen = np.array(chosen[:m_target], dtype=np.int64)
        Y = np.sort(ps[chosen])
        info["block_B"] = block_B
    elif rule == "periodic":
        if pool_type != "int":
            raise ValueError("periodic requires int pool")
        z = ps // Dnext
        S = period_S
        nres = max(1, int(round(S * m_target / max(1, len(ps)))))
        residues = rng.choice(S, size=min(nres, S), replace=False)
        rset = set(int(r) for r in residues)
        sel_mask = np.array([(int(v) % S) in rset for v in z], dtype=bool)
        sel = np.flatnonzero(sel_mask)
        if len(sel) > m_target:
            sel = rng.choice(sel, size=m_target, replace=False)
        elif len(sel) < m_target:
            rest = np.flatnonzero(~sel_mask)
            if len(rest):
                add = rng.choice(rest, size=min(m_target - len(sel), len(rest)), replace=False)
                sel = np.concatenate([sel, add])
        Y = np.sort(ps[sel])
        info["period_S"] = period_S
    elif rule == "nested":
        if pool_type != "int":
            raise ValueError("nested requires int pool")
        # nested_u: dict/array over integer z values (global), p_next passed via ratio? use cumulative
        # here step_i: p_next = ratio**(step_i+1) * (initial density 1 wrt integer range of F0)
        # caller supplies nested_u as (zmin, array)
        zmin, uarr = nested_u
        z = ps // Dnext
        p_next = (ratio ** (step_i + 1))
        zz = z - zmin
        keep = uarr[zz] < p_next
        Y = np.sort(ps[keep])
        info["m_actual"] = int(len(Y))
    elif rule == "stratified":
        # pool values are sorted; strata = consecutive chunks of size block_B
        # in pool order.  Select proportionally from each stratum (low-discrepancy).
        B = max(2, int(block_B))
        sel = []
        for s0 in range(0, len(ps), B):
            chunk = np.arange(s0, min(len(ps), s0 + B))
            k = int(round(len(chunk) * m_target / len(ps)))
            k = max(0, min(len(chunk), k))
            if k:
                sel.extend(rng.choice(chunk, size=k, replace=False).tolist())
        if len(sel) > m_target:
            sel = rng.choice(np.array(sel), size=m_target, replace=False).tolist()
        elif len(sel) < m_target:
            rest = np.setdiff1d(np.arange(len(ps)), np.array(sel, dtype=np.int64))
            if len(rest):
                sel.extend(rng.choice(rest, size=min(m_target-len(sel), len(rest)), replace=False).tolist())
        Y = np.sort(ps[np.array(sel, dtype=np.int64)])
        info["block_B"] = block_B
    elif rule == "solver_greedy":
        Y, info2 = solver_greedy_Y(X, ps, pr, rng, m_target, A_tgt if A_tgt else 50)
        info.update(info2)
    else:
        raise ValueError(rule)
    return Y, info

def B_int(B):
    return int(B)

def solver_greedy_Y(X, ps, pr, rng, m, A_tgt, batch=None):
    """Greedily add pool midpoints hitting heuristic large independent sets.
    ps/pr: pool sums/reps. Returns Y array and info."""
    repmap = {int(s): int(r) for s, r in zip(ps, pr)}
    Yset = set()
    Ylist = []
    if batch is None:
        batch = max(1, m // 50)
    rounds = 0
    success = False
    while len(Ylist) < m:
        rounds += 1
        Yarr = np.array(sorted(Ylist), dtype=np.int64) if Ylist else np.array([], dtype=np.int64)
        # quick heuristic: few trials, no targeted (targeted occasionally)
        trials = 6
        best_len, best_U, _ = heuristic_alpha(X, Yarr, rng, trials=trials, targeted=(rounds % 5 == 0), targeted_trials=1)
        if best_len <= A_tgt:
            success = True
            break
        # score candidate midpoints appearing in best_U pairs
        cand = {}
        U = best_U
        for ii in range(len(U)):
            xi = int(X[U[ii]])
            for jj in range(ii + 1, len(U)):
                s = xi + int(X[U[jj]])
                if s not in Yset and s in repmap:
                    cand[s] = cand.get(s, 0) + 1
        if not cand:
            break
        scored = sorted(cand.items(), key=lambda kv: (-kv[1], -repmap[kv[0]]))
        added = 0
        for s, _c in scored:
            if added >= batch or len(Ylist) >= m:
                break
            Yset.add(s); Ylist.append(s); added += 1
        if added == 0:
            break
    # If success before reaching m, fill the remaining budget with
    # highest-rep remaining midpoints (adding points can only add edges),
    # so comparisons at fixed |Y|=m are fair.  Record size at success.
    size_at_success = int(len(Ylist)) if success else int(m)
    if success and len(Ylist) < m:
        rest = sorted((s for s in repmap if s not in Yset), key=lambda s: -repmap[s])
        for s in rest[:m - len(Ylist)]:
            Yset.add(s); Ylist.append(s)
    info = {"solver_success_heuristic": bool(success), "solver_rounds": int(rounds),
            "solver_batch": int(batch), "Y_size": int(len(Ylist)),
            "Y_size_at_success": int(size_at_success)}
    return np.array(sorted(Ylist), dtype=np.int64), info

# ---------------------------------------------------------------- chain runner

def run_chain(cfg):
    rng = np.random.default_rng(cfg.get("seed", 1))
    N0 = cfg["N0"]
    F0kind = cfg.get("F0", "interval")
    X = make_F0(F0kind, N0, rng, **cfg.get("F0kw", {}))
    X = np.sort(np.asarray(X, dtype=np.int64))
    n0 = len(X)
    lam = math.log(2 * n0) if n0 > 0 else 1.0
    rule = cfg.get("rule", "uniform")
    pool_type = cfg.get("pool", "int")
    ratio = cfg.get("ratio", 1/3)
    max_steps = cfg.get("max_steps", 30)
    trials = cfg.get("alpha_trials", 20)
    targeted = cfg.get("targeted", True)
    nested_u = None
    if rule == "nested":
        # thresholds over integer range covering F0 span
        zmin = int(X[0]); zmax = int(X[-1])
        uarr = rng.random(zmax - zmin + 1)
        nested_u = (zmin, uarr)
    hist = []
    failures = {}  # threshold label -> instance dict
    thresholds = {f"lam3_x{mult}": mult * lam**3 for mult in [1, 10, 100, 1000]}
    crossed = set()
    A_tgt = cfg.get("A_tgt", None)
    for i in range(max_steps):
        n = len(X)
        if n < 10:
            hist.append({"step": i, "n": int(n), "stop": "n<10"})
            break
        t0 = time.time()
        pool_sums, pool_reps = pair_sums(X)
        # stats on pool (int restricted if pool_type int) for records
        Dnext = 1 << (i + 1)
        if pool_type == "int":
            pmask = (pool_sums % Dnext) == 0
        else:
            pmask = np.ones(len(pool_sums), dtype=bool)
        ps_pool = pool_sums[pmask]; pr_pool = pool_reps[pmask]
        Y, info = select_Y(X, pool_sums, pool_reps, i, rule, rng, ratio=ratio,
                           pool_type=pool_type, block_B=cfg.get("block_B", 32),
                           period_S=cfg.get("period_S", 64), gamma=cfg.get("gamma", 1.0),
                           nested_u=nested_u, A_tgt=A_tgt)
        m = len(Y)
        if m == 0:
            hist.append({"step": i, "n": int(n), "stop": "empty Y"})
            break
        # average degree and top-rep fraction
        repmap = {int(s): int(r) for s, r in zip(ps_pool, pr_pool)}
        sum_rep_Y = sum(repmap.get(int(y), 0) for y in Y)
        davg = 2.0 * sum_rep_Y / max(1, n)
        # top-m rep sum fraction
        if len(pr_pool):
            km = min(m, len(pr_pool))
            top_sum = int(np.sort(pr_pool)[::-1][:km].sum())
            total_pairs = int(len(X) * (len(X) - 1) // 2)
            top_frac = top_sum / max(1, total_pairs)
        else:
            top_frac = 0.0
        # heuristic alpha
        use_trials = trials
        if rule == "solver_greedy":
            use_trials = max(trials, 30)
        alb, Ubest, kind = heuristic_alpha(X, Y, rng, trials=use_trials, targeted=targeted,
                                           targeted_trials=cfg.get("targeted_trials", 2))
        # verify certificate
        ok = verify_independent(X, Y, Ubest) if Ubest else True
        rec = {
            "step": i, "n": int(n), "m_next": int(m),
            "ratio_next": float(m / n) if n else 0.0,
            "span_scaled": int(X[-1] - X[0]) if n else 0,
            "pool_size": int(len(ps_pool)),
            "rep_max": int(pr_pool.max()) if len(pr_pool) else 0,
            "rep_mean_pool": float(pr_pool.mean()) if len(pr_pool) else 0.0,
            "davg": float(davg),
            "top_frac_pairs": float(top_frac),
            "alpha_lb": int(alb),
            "alpha_lb_over_lam3": float(alb / lam**3) if lam else 0.0,
            "alpha_lb_over_n": float(alb / n) if n else 0.0,
            "alpha_lb_kind": kind,
            "alpha_cert_verified": bool(ok),
            "info": info,
            "seconds": float(time.time() - t0),
        }
        # optional clique cover upper bound for moderate n
        if cfg.get("clique_cover") and n <= cfg.get("clique_cover_max_n", 4000):
            ub, sizes = clique_cover_upper(X, Y, rng, attempts=cfg.get("clique_cover_attempts", 2))
            rec["alpha_ub_cliquecover"] = ub
            rec["cliquecover_sizes_head"] = sizes[:20] if sizes else None
        hist.append(rec)
        # record first crossing failures as instances
        for lab, thr in thresholds.items():
            if alb > thr and lab not in crossed:
                crossed.add(lab)
                failures[lab] = {
                    "step": i, "X_scaled": [int(v) for v in X],
                    "denom_exp_X": i,
                    "Y_scaled": [int(v) for v in Y],
                    "denom_exp_Y": i + 1,
                    "U_positions": [int(p) for p in Ubest],
                    "U_values_scaled": [int(X[p]) for p in Ubest],
                    "alpha_lb": int(alb), "threshold": float(thr),
                    "kind": kind, "cfg_rule": rule, "F0": F0kind, "N0": N0,
                }
        X = Y
        if m < 10:
            hist.append({"step": i + 1, "n": int(m), "stop": "next n<10"})
            break
    return {"cfg": {k: v for k, v in cfg.items()}, "n0": int(n0), "lam": float(lam),
            "history": hist, "failure_instances": failures}

def save_run(result, outdir, name):
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, name + ".json")
    with open(path, "w") as f:
        json.dump(result, f)
    # also write failure instances separately for readability (same file contains them)
    return path
