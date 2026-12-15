"""Hill-climb / anneal maximising (star) excess  P_i-(2i^2-2i)  over positive hosts.

Objectives:
  maxexcess : maximise max_{i>=2} excess_i (primary), tie-break max ratio
  ratio     : maximise max_{i>=2} P_i/(2i^2-2i)
  target:I  : maximise excess at i=I (penalised if k<I), tie-break ratio at I
Moves: swap one element out / one in (n preserved, mostly), occasionally add/delete.
Universe additions uniform in [1,Umax] or near an existing element (local moves).
Best host saved incrementally to instances/anneal_best_<tag>.json whenever improved.
"""
import argparse, bisect, json, math, os, random, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import dyadicJ, profile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_and_profile(A):
    A = sorted(A)
    n = len(A)
    if n == 0:
        return [], [], [], []
    mask = 0
    for x in A:
        mask |= (1 << x)
    B = []
    blocked = 0
    for x in reversed(A):
        if (blocked >> x) & 1:
            continue
        B.append(x)
        blocked |= (mask >> x)
    U = []; R = []
    for b in B:
        lo = bisect.bisect_right(A, b)
        hi = bisect.bisect_left(A, 2 * b)
        U.append(hi - lo); R.append(n - lo)
    return B, U, R, A

def scores(A, objective):
    B, U, R, As = greedy_and_profile(A)
    k = len(B)
    if k < 2:
        return -1e18, {"k": k, "n": len(As)}
    S = 0; best_exc = -10**18; best_ratio = 0.0; arg_exc = None; arg_ratio = None
    P_final = 0; exc_target = None; ratio_target = 0.0
    target = None
    if objective.startswith("target:"):
        target = int(objective.split(":")[1])
    Ps = []
    s = 0
    for idx in range(k):
        s += U[idx]; P = s + R[idx]; Ps.append(P)
        im = idx + 1
        if im >= 2:
            bound = 2 * im * im - 2 * im
            exc = P - bound; ratio = P / bound
            if im >= 3:  # i=2 is degenerate (ratio<=1/2, excess<=-2 always); exclude from max
                if exc > best_exc: best_exc = exc; arg_exc = im
                if ratio > best_ratio: best_ratio = ratio; arg_ratio = im
            if target == im: exc_target = exc; ratio_target = ratio
    if objective == "maxexcess":
        sc = best_exc + 0.01 * best_ratio + 0.0001 * (Ps[-1] / max(1, (2 * k * k - 2 * k)))
    elif objective == "ratio":
        sc = best_ratio + 0.0001 * best_exc
    elif target is not None:
        if exc_target is None:  # k < target
            sc = -1000.0 * (target - k) + Ps[-1] * 0.01
            exc_target = -10**9
        else:
            sc = exc_target + 0.01 * ratio_target + 0.0001 * best_exc
    else:
        sc = best_exc
    info = {"k": k, "n": len(As), "max_excess_ge2": best_exc, "argmax_excess": arg_exc,
            "max_ratio_ge2": best_ratio, "argmax_ratio": arg_ratio,
            "P_final": Ps[-1], "sumU": sum(U), "excess_at_target": exc_target}
    return sc, info

def load_seed(name):
    if name == "hillU":
        R4 = os.path.normpath(os.path.join(ROOT, "..", "round4-pos-lower"))
        return json.load(open(os.path.join(R4, "instances", "hillU_ratio_host.json")))["A"]
    if name.startswith("dyadic"):
        # dyadic:c,J
        _, cj = name.split(":"); c, J = cj.split(",")
        return dyadicJ(int(c), int(J))
    if name.startswith("interval"):
        return list(range(1, int(name.split(":")[1]) + 1))
    if name.startswith("pow3"):
        p = int(name.split(":")[1]); z = 10 ** 7
        # cap: use smaller z for bitmask sanity
        z = 200000
        return sorted(set([3 ** i for i in range(p)] + [z - 3 ** i for i in range(p)] + [z]))
    if name.startswith("random"):
        _, params = name.split(":", 1); N, dens, seed = params.split(",")
        rng = random.Random(int(seed))
        return sorted(x for x in range(1, int(N) + 1) if rng.random() < float(dens))
    if name.startswith("file:"):
        return json.load(open(name[5:]))["A"]
    raise ValueError(name)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed-host", required=True)
    ap.add_argument("--objective", default="maxexcess")
    ap.add_argument("--seconds", type=float, default=60)
    ap.add_argument("--rng-seed", type=int, default=1)
    ap.add_argument("--tag", required=True)
    ap.add_argument("--Umax", type=int, default=12000)
    ap.add_argument("--n-max", type=int, default=400)
    ap.add_argument("--temp0", type=float, default=2.0)
    args = ap.parse_args()
    rng = random.Random(args.rng_seed)
    A = set(load_seed(args.seed_host))
    Umax = args.Umax
    cur_sc, cur_info = scores(sorted(A), args.objective)
    best_sc, best_info, best_A = cur_sc, dict(cur_info), sorted(A)
    print(f"start tag={args.tag} obj={args.objective} n={len(A)} score={cur_sc:.4f} info={cur_info}", flush=True)
    out_inst = os.path.join(ROOT, "instances", f"anneal_best_{args.tag}.json")
    def save():
        json.dump({"A": best_A, "objective": args.objective, "seed_host": args.seed_host,
                   "score": best_sc, "info": best_info, "rng_seed": args.rng_seed},
                  open(out_inst, "w"), indent=1)
    save()
    t0 = time.time(); it = 0; acc = 0
    while time.time() - t0 < args.seconds:
        it += 1
        frac = (time.time() - t0) / args.seconds
        temp = args.temp0 * (1.0 - frac) + 0.01
        A2 = set(A)
        move = rng.random()
        if move < 0.08 and len(A2) < args.n_max:
            # add
            for _ in range(20):
                y = rng.randint(1, Umax)
                if y not in A2: break
            A2.add(y)
        elif move < 0.16 and len(A2) > 20:
            A2.discard(rng.choice(sorted(A2)))
        else:
            # swap: remove random x, add y (uniform or local perturbation of x)
            x = rng.choice(sorted(A2))
            if rng.random() < 0.4:
                y = max(1, x + rng.randint(-300, 300))
            else:
                y = rng.randint(1, Umax)
            if y in A2 or y == x:
                continue
            A2.discard(x); A2.add(y)
        sc, info = scores(sorted(A2), args.objective)
        delta = sc - cur_sc
        if delta >= 0 or rng.random() < math.exp(delta / max(temp, 1e-9)):
            A = A2; cur_sc = sc; cur_info = info; acc += 1
            if sc > best_sc:
                best_sc, best_info, best_A = sc, dict(info), sorted(A2)
                save()
                print(f"{time.time()-t0:.1f}s it={it} NEWBEST score={sc:.4f} exc_ge2={info['max_excess_ge2']}@{info['argmax_excess']} ratio={info['max_ratio_ge2']:.4f}@{info['argmax_ratio']} n={info['n']} k={info['k']} Pfin={info['P_final']} sumU={info['sumU']}", flush=True)
                if info["max_excess_ge2"] > 0:
                    print("*** EXCESS > 0 FOUND (star REFUTED) ***", flush=True)
                    break
    print(f"DONE tag={args.tag} iters={it} accepted={acc} best_score={best_sc:.4f} best_info={best_info}")
    save()
    res = {"tag": args.tag, "objective": args.objective, "seed_host": args.seed_host,
           "rng_seed": args.rng_seed, "seconds": args.seconds, "Umax": args.Umax,
           "iters": it, "accepted": acc, "best_score": best_sc, "best_info": best_info,
           "best_instance": f"instances/anneal_best_{args.tag}.json"}
    json.dump(res, open(os.path.join(ROOT, "results", f"anneal_{args.tag}.json"), "w"), indent=1)

if __name__ == "__main__":
    main()
