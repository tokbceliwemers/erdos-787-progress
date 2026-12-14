"""
Multi-coordinate (product) midpoint chains.

Points are tuples in Z^d, stored scaled by 2**i at step i (actual coord/2**i).
Pair sums (coordinatewise) are the next-level scaled points.
Graph edge: p-p' (p!=p') iff p+p' (scaled sum) is in Y_next (as a tuple).
Integer pool: sums divisible by 2**(i+1) in every coordinate.
Full pool: all distinct pair sums.

Families:
  prod_rotate : Y_box = product set; one coordinate replaced by a random
                1/3-subset of its current values, other coordinates keep
                their full current value sets.  Intersect with actual pool.
  global      : Y = uniform random subset of the (integer or full) pool.
  global_w    : Y sampled with prob prop to reps**gamma.
Certificates for prod_rotate (proved for the finite instance by direct
verification in code):
  slice       : fix the rotated coordinate to a value NOT in its Y-set,
                take all points of X with that coordinate.  All pair
                midpoints have that coordinate, hence miss Y.
  parity      : one point per parity pattern of the non-rotated
                coordinates (integer pool case).  Pairs from distinct
                patterns have a half-integer coordinate, Y is integral.
"""
import numpy as np, math, time, itertools, json, os, sys

def box_points(Ks):
    grids = [np.arange(K, dtype=np.int64) for K in Ks]
    mesh = np.meshgrid(*grids, indexing='ij')
    pts = np.stack([m.ravel() for m in mesh], axis=1)
    return pts

def pair_sums_product(X, integer_only_step_i=None):
    """X (n,d) scaled ints. Returns sums array (m,d), reps array.
    If integer_only_step_i is an int i, keep sums divisible by 2**(i+1)."""
    n, d = X.shape
    chunks = []
    B = 128
    cols = np.arange(n)
    for s in range(0, n, B):
        e = min(n, s + B)
        sums = X[s:e, None, :] + X[None, :, :]   # (b,n,d)
        mask = cols[None, :] > np.arange(s, e)[:, None]
        chunks.append(sums[mask])
    alls = np.concatenate(chunks, axis=0) if chunks else np.empty((0, d), dtype=np.int64)
    if integer_only_step_i is not None:
        D = 1 << (integer_only_step_i + 1)
        if len(alls):
            alls = alls[np.all(alls % D == 0, axis=1)]
    if len(alls) == 0:
        return np.empty((0, d), dtype=np.int64), np.array([], dtype=np.int64)
    u, c = np.unique(alls, axis=0, return_counts=True)
    return u.astype(np.int64), c.astype(np.int64)

def verify_independent_product(X, Ytuples_set, idxs):
    idxs = list(idxs)
    pts = [tuple(int(v) for v in X[i]) for i in idxs]
    for a in range(len(pts)):
        for b in range(a + 1, len(pts)):
            s = tuple(pts[a][k] + pts[b][k] for k in range(len(pts[a])))
            if s in Ytuples_set:
                return False
    return True

def greedy_product(X, Ylist, rng, order_idx=None, restrict_idx=None, limit=None, posmap=None):
    """Randomized greedy maximal independent set (lower bound on alpha).
    X (n,d); Ylist list of sum-tuples. Returns list of positions."""
    n, d = X.shape
    if posmap is None:
        posmap = {tuple(int(v) for v in X[i]): i for i in range(n)}
    if restrict_idx is None:
        alive = np.ones(n, dtype=bool)
        cand = np.arange(n)
    else:
        alive = np.zeros(n, dtype=bool); alive[list(restrict_idx)] = True
        cand = np.array(list(restrict_idx), dtype=np.int64)
    if order_idx is None:
        order = rng.permutation(cand)
    else:
        order = np.array([p for p in order_idx if alive[p]], dtype=np.int64)
    U = []
    Ytuples = Ylist
    for p in order:
        if not alive[p]:
            continue
        U.append(int(p))
        if limit is not None and len(U) > limit:
            return U
        vp = X[p]
        alive[p] = False
        for y in Ytuples:
            # u = y - vp
            u = tuple(y[k] - int(vp[k]) for k in range(d))
            j = posmap.get(u)
            if j is not None:
                alive[j] = False
    return U

def heuristic_alpha_product(X, Ysums, rng, trials=15, targeted=True):
    Ylist = [tuple(int(v) for v in row) for row in Ysums]
    n, d = X.shape
    posmap = {tuple(int(v) for v in X[i]): i for i in range(n)}
    best = []
    for _ in range(trials):
        U = greedy_product(X, Ylist, rng, limit=len(best) + 50, posmap=posmap)
        if len(U) > len(best):
            best = U
    if targeted and n:
        cand_masks = []
        # slices: fix one coordinate to each distinct value (cap count per coord)
        for k in range(d):
            vals = np.unique(X[:, k])
            if len(vals) > 64:
                vals = rng.choice(vals, size=64, replace=False)
            for v in vals:
                idxs = np.flatnonzero(X[:, k] == v)
                if len(idxs) > len(best):
                    cand_masks.append((f"slice_coord{k}", idxs))
        # residue classes mod 2g (g = gcd of coords) per coordinate vector
        g = 0
        for v in X.ravel():
            g = math.gcd(g, int(v))
            if g == 1:
                break
        if g == 0:
            g = 1
        classes = {}
        red = (X // g) % 2
        for i in range(n):
            key = tuple(int(red[i, k]) for k in range(d))
            classes.setdefault(key, []).append(i)
        for key, idxs in classes.items():
            if len(idxs) > len(best):
                cand_masks.append((f"parityclass_{key}", np.array(idxs)))
        # parity transversal: one point per residue class
        trans = [idxs[0] for idxs in classes.values()]
        if len(trans) > len(best):
            cand_masks.append(("parity_transversal", np.array(trans)))
        # slabs: top/bottom half in each coordinate
        for k in range(d):
            med = np.median(X[:, k])
            for nm, idxs in [(f"slab_low_coord{k}", np.flatnonzero(X[:, k] <= med)),
                             (f"slab_high_coord{k}", np.flatnonzero(X[:, k] >= med))]:
                if len(idxs) > len(best):
                    cand_masks.append((nm, idxs))
        # random sub-boxes (half range per coord)
        for t in range(8):
            mask = np.ones(n, dtype=bool)
            for k in range(d):
                lo_v, hi_v = int(X[:, k].min()), int(X[:, k].max())
                half = max(1, (hi_v - lo_v) // 2)
                lo = int(rng.integers(lo_v, max(lo_v + 1, hi_v - half + 1))) if hi_v - half > lo_v else lo_v
                mask &= (X[:, k] >= lo) & (X[:, k] <= lo + half)
            idxs = np.flatnonzero(mask)
            if len(idxs) > len(best):
                cand_masks.append((f"random_subbox{t}", idxs))
        for nm, idxs in cand_masks:
            if len(idxs) <= len(best):
                continue
            for _ in range(2):
                U = greedy_product(X, Ylist, rng, restrict_idx=idxs, limit=len(best) + 20, posmap=posmap)
                if len(U) > len(best):
                    best = U
    return len(best), best, Ylist

def run_product(cfg):
    rng = np.random.default_rng(cfg.get("seed", 1))
    Ks = cfg["Ks"]
    X = box_points(Ks)
    mode = cfg.get("mode", "global")
    pool_type = cfg.get("pool", "int")   # int or full
    ratio = cfg.get("ratio", 1/3)
    max_steps = cfg.get("max_steps", 6)
    d = len(Ks)
    rotate_order = cfg.get("rotate_order", list(range(d)))
    hist = []
    certs = []
    for i in range(max_steps):
        n, dd = X.shape
        if n < 10:
            hist.append({"step": i, "n": int(n), "stop": "n<10"}); break
        int_i = i if pool_type == "int" else None
        pool, reps = pair_sums_product(X, integer_only_step_i=int_i)
        m = int(round(n * ratio))
        if len(pool) == 0:
            hist.append({"step": i, "n": int(n), "m_next": 0, "stop": "empty pool"})
            certs.append({"step": i, "kind": "empty_pool", "pool_size": 0})
            break
        m = max(1, min(m, len(pool)))
        jrot = rotate_order[i % len(rotate_order)] if mode == "prod_rotate" else None
        step_certs = []
        if mode == "prod_rotate":
            # current value sets per coordinate (actual values = scaled/2**i;
            # work directly with scaled coordinate values present in X)
            proj = []
            for k in range(d):
                proj.append(np.unique(X[:, k]))
            # choose subset for rotated coord: size ceil(|proj|/3) random values
            # (scaled values; for int pool the resulting Y coords must be integral
            # actual values: scaled values divisible by 2**(i+1).  Restrict the
            # rotated coord's candidate values to those divisible by 2**(i+1)
            # when pool_type=int, by intersecting with pool below anyway.)
            target_sz = max(1, int(math.ceil(len(proj[jrot]) * ratio)))
            chosen_vals = rng.choice(proj[jrot], size=min(target_sz, len(proj[jrot])), replace=False)
            chosen_set = set(int(v) for v in chosen_vals)
            # candidate box points (scaled coords for next level):
            # next-level scaled coord = actual*2**(i+1).  A next point with
            # actual coords (c_k) corresponds to scaled sum tuple 2**(i+1)*c_k.
            # Current X scaled coords are actual*2**i.  For non-rotated coords
            # actual values are proj values / 2**i (may be half-integers at i>0
            # for full pool; for int pool at step0 they are integers).
            # Build candidate actual-coordinate product in scaled-next units:
            cand_lists = []
            for k in range(d):
                if k == jrot:
                    # values (next-scaled) whose actual value is in chosen actual set:
                    # chosen actual = chosen_scaled_val / 2**i ; next scaled = *2**(i+1) = 2*chosen_scaled_val
                    cand_lists.append([2 * int(v) for v in sorted(chosen_set)])
                else:
                    cand_lists.append([2 * int(v) for v in proj[k]])
            cand = np.array(list(itertools.product(*cand_lists)), dtype=np.int64) if cand_lists else np.empty((0, d), dtype=np.int64)
            poolset = set(tuple(int(v) for v in row) for row in pool)
            cand_tuples = [tuple(int(v) for v in row) for row in cand]
            Ylist_tuples = [t for t in cand_tuples if t in poolset]
            Y = np.array(Ylist_tuples, dtype=np.int64) if Ylist_tuples else np.empty((0, d), dtype=np.int64)
            # certificates (int pool, step where other coords are integral actual):
            if pool_type == "int":
                # slice: rotated coord actual value not chosen, all X points with it
                # rotated coord scaled values in X: proj[jrot]; chosen scaled vals are those.
                missing = [int(v) for v in proj[jrot] if int(v) not in chosen_set]
                if missing:
                    # largest slice
                    best_slice = None
                    for mv in missing:
                        idxs = np.flatnonzero(X[:, jrot] == mv)
                        if best_slice is None or len(idxs) > len(best_slice[1]):
                            best_slice = (mv, idxs)
                    if best_slice is not None and len(best_slice[1]) >= 2:
                        Yset_tmp = set(tuple(int(v) for v in row) for row in Y)
                        ok = verify_independent_product(X, Yset_tmp, best_slice[1])
                        step_certs.append({"kind": "slice", "coord": int(jrot),
                                           "missing_scaled_val": int(best_slice[0]),
                                           "size": int(len(best_slice[1])), "verified": bool(ok)})
                # parity transversal: one point per parity pattern of non-rotated
                # coordinates (scaled coords at step i; parity in actual integer
                # coords when i=0 is coord%2; in general use actual*2**i values:
                # pair sum odd in next-scaled units iff scaled coords sum to odd
                # multiple... use scaled coord parity mod 2**(i+1) classes:
                # two points have integral midpoint in coord k iff their scaled
                # coords are congruent mod 2**(i+1).  Patterns = residues mod 2**(i+1)
                # for k != jrot.  Choose one point per pattern present (bound by first coords).
                D = 1 << (i + 1)
                patmap = {}
                others = [k for k in range(d) if k != jrot]
                for idx in range(n):
                    pat = tuple(int(X[idx, k]) % D for k in others)
                    if pat not in patmap:
                        patmap[pat] = idx
                idxs = list(patmap.values())
                if len(idxs) >= 2:
                    Yset_tmp = set(tuple(int(v) for v in row) for row in Y)
                    ok = verify_independent_product(X, Yset_tmp, idxs)
                    step_certs.append({"kind": "parity_transversal", "size": int(len(idxs)),
                                       "verified": bool(ok)})
        elif mode == "global":
            sel = rng.choice(len(pool), size=m, replace=False)
            Y = pool[sel]
        elif mode == "global_w":
            gamma = cfg.get("gamma", 1.0)
            w = (reps.astype(np.float64)) ** gamma; w /= w.sum()
            sel = rng.choice(len(pool), size=m, replace=False, p=w)
            Y = pool[sel]
        else:
            raise ValueError(mode)
        alb, Ubest, Ylist = heuristic_alpha_product(X, Y, rng, trials=cfg.get("alpha_trials", 15),
                                                    targeted=cfg.get("targeted", True))
        alb_verified = verify_independent_product(X, set(Ylist), Ubest) if Ubest else True
        # incorporate slice/parity certificate sizes as lower bounds if verified
        cert_lb = 0
        for c in step_certs:
            if c.get("verified"):
                cert_lb = max(cert_lb, c["size"])
        alb_eff = max(alb, cert_lb)
        hist.append({"step": i, "n": int(n), "m_next": int(len(Y)), "pool_size": int(len(pool)),
                     "alpha_lb_greedy": int(alb), "alpha_lb_cert": int(cert_lb),
                     "alpha_lb": int(alb_eff), "alpha_cert_verified": bool(alb_verified),
                     "certs": step_certs,
                     "rotate_coord": (int(jrot) if jrot is not None else None)})
        certs.extend(step_certs)
        X = Y
        # NOTE: Y rows are next-scaled tuples; sort lexicographically for determinism
        if len(X):
            order = np.lexsort([X[:, k] for k in reversed(range(d))])
            X = X[order]
    return {"cfg": cfg, "history": hist, "certs": certs}

if __name__ == "__main__":
    import sys
    configs = [
        ("P_prodrotate_d2_K50x50", {'Ks': [50, 50], 'mode': 'prod_rotate', 'pool': 'int', 'max_steps': 4, 'seed': 21}),
        ("P_global_d2_K50x50", {'Ks': [50, 50], 'mode': 'global', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_prodrotate_d3_K13cube", {'Ks': [13, 13, 13], 'mode': 'prod_rotate', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_global_d3_K13cube", {'Ks': [13, 13, 13], 'mode': 'global', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_prodrotate_d3_unbal100x10x2", {'Ks': [100, 10, 2], 'mode': 'prod_rotate', 'pool': 'int', 'max_steps': 6, 'seed': 21}),
        ("P_global_d3_unbal100x10x2", {'Ks': [100, 10, 2], 'mode': 'global', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_global_d4_K7pow4", {'Ks': [7, 7, 7, 7], 'mode': 'global', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_prodrotate_d4_K7pow4", {'Ks': [7, 7, 7, 7], 'mode': 'prod_rotate', 'pool': 'int', 'max_steps': 5, 'seed': 21}),
        ("P_global_d6_K3pow6_int", {'Ks': [3]*6, 'mode': 'global', 'pool': 'int', 'max_steps': 4, 'seed': 21}),
        ("P_global_d6_K3pow6_full", {'Ks': [3]*6, 'mode': 'global', 'pool': 'full', 'max_steps': 4, 'seed': 21}),
        ("P_global_d10_binary_int", {'Ks': [2]*10, 'mode': 'global', 'pool': 'int', 'max_steps': 2, 'seed': 21}),
        ("P_global_d10_binary_full", {'Ks': [2]*10, 'mode': 'global', 'pool': 'full', 'max_steps': 4, 'seed': 21}),
        ("P_globalw_d2_K50x50", {'Ks': [50, 50], 'mode': 'global_w', 'pool': 'int', 'gamma': 1.0, 'max_steps': 4, 'seed': 21}),
    ]
    only = sys.argv[1] if len(sys.argv) > 1 else None
    outdir = os.environ.get('CONSTRUCTION_RESULTS', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runs', 'product-default'))
    os.makedirs(outdir, exist_ok=True)
    for name, cfg in configs:
        if only and only not in name:
            continue
        path = os.path.join(outdir, name + ".json")
        if os.path.exists(path):
            print("skip", name, flush=True); continue
        print("RUN", name, flush=True)
        t = time.time()
        try:
            res = run_product(cfg)
            res["wall_seconds"] = time.time() - t
            with open(path, "w") as f:
                json.dump(res, f)
            print(" DONE", name, [(h.get("step"), h.get("n"), h.get("m_next"), h.get("alpha_lb"), h.get("alpha_lb_cert")) for h in res["history"]], "sec", round(time.time()-t, 1), flush=True)
        except Exception as ex:
            import traceback; traceback.print_exc()
            with open(os.path.join(outdir, name + ".ERROR.txt"), "w") as f:
                f.write(traceback.format_exc())
