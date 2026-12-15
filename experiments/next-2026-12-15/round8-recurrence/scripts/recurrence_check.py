"""Round 8 Track C: exhaustive finite checks of the recurrence mechanism.

Part 1 (odd AP masks): for random X,Y subsets of [1,N], primes p_j odd,
U = union{x = 1 mod p_j}, every cell S (subset of primes) x residues,
every u in V = X\\U in cell:
  - neighbours in V via midpoint z notin U: z lies in same S-cell, count
    <= |Y\\U in cell|  (same-cell property, odd primes)
  - neighbours via z in U_j, j notin S: partner lies in refined cell
    (S u {j}, sigma = 2-u mod p_j), count <= |X\\U in refined cell|
  - neighbours via z in U_j, j in S: count 0 for nontrivial cells (rho_j != 1)
  - maximal-independent-set domination inside V (greedy maximal I):
    |V| <= sum_{u in I} (1 + deg_V(u)) with I maximal in induced graph.
Part 2 (even counterexample): p=2 / m=4 same-cell property fails explicitly.
Part 3 (doubled cells, arbitrary moduli): random masks m_j, R_j; cells fix
residues mod 2 m_j; check deg bound with factor 2 (coarse cell = union of
2 lifted cells mod 2Q; per mask j at most 2 refined lifted cells per target
residue a in R_j).
Part 4 (small chain): exact alpha by branch-and-bound on a toy integral
chain; verify b(i,r) <= a_i [1 + b(i+1,r) + (k-r) b(i,r+1)] for all i,r.

Seed 20261215.  Toy checks only (mechanism verification), not asymptotics.
"""
import itertools
import random

rng = random.Random(20261215)


def mid(x, y):
    s = x + y
    return s // 2 if s % 2 == 0 else None


# ---------------- Part 1 ----------------
def part1():
    primes = [3, 5, 7, 11]
    N = 60
    trials = 300
    checks = {"deg": 0, "violations": 0, "domination": 0, "dom_viol": 0,
              "sel_U_partners": 0}
    worst = 0.0
    for _ in range(trials):
        X = {x for x in range(1, N + 1) if rng.random() < 0.45}
        Y = {y for y in range(1, N + 1) if rng.random() < 0.45}

        def inU(z):
            return any(z % p == 1 % p for p in primes)

        V0 = X - {z for z in X if inU(z)}
        Y0 = Y - {z for z in Y if inU(z)}
        for r in range(len(primes) + 1):
            for S in itertools.combinations(range(len(primes)), r):
                for residues in itertools.product(*[range(primes[j]) for j in S]):
                    cell = lambda z, S=S, residues=residues: all(
                        z % primes[j] == residues[q] for q, j in enumerate(S))
                    V = {x for x in V0 if cell(x)}
                    if not V:
                        continue
                    if any(residues[q] == 1 % primes[S[q]] for q in range(r)):
                        assert not V  # cell subset of U
                        continue
                    bnext = len([y for y in Y0 if cell(y)])
                    refined = {}
                    for j in range(len(primes)):
                        if j not in S:
                            refined[j] = 0  # filled per u below
                    for u in V:
                        deg_notU = 0
                        cnt_j = {j: 0 for j in range(len(primes))}
                        for x in V:
                            if x == u:
                                continue
                            z = mid(u, x)
                            if z is None or z not in Y:
                                continue
                            if not inU(z):
                                deg_notU += 1
                                assert cell(z), "same-cell failed (odd)"
                            else:
                                jj = min(j for j in range(len(primes))
                                         if z % primes[j] == 1 % primes[j])
                                cnt_j[jj] += 1
                                if jj in S:
                                    checks["sel_U_partners"] += 1
                        bound = bnext
                        ok = deg_notU <= bnext
                        for j in range(len(primes)):
                            if j in S:
                                if cnt_j[j]:
                                    ok = False
                            else:
                                sigma = (2 - u) % primes[j]
                                rc = [x for x in V0 if cell(x) and x % primes[j] == sigma]
                                refined[j] = len(rc)
                                bound += len(rc)
                                if cnt_j[j] > len(rc):
                                    ok = False
                        checks["deg"] += 1
                        if V:
                            denom = max(bnext + sum(refined.values()), 1)
                            worst = max(worst, (deg_notU + sum(cnt_j.values())) / denom)
                        if not ok:
                            checks["violations"] += 1
                    # maximal independent set (greedy) in induced graph on V
                    Vlist = sorted(V)
                    adj = {x: set() for x in Vlist}
                    for x, y in itertools.combinations(Vlist, 2):
                        z = mid(x, y)
                        if z is not None and z in Y:
                            adj[x].add(y); adj[y].add(x)
                    I, banned = [], set()
                    for x in Vlist:
                        if x not in banned:
                            I.append(x)
                            banned.add(x); banned |= adj[x]
                    checks["domination"] += 1
                    if len(V) > sum(1 + len(adj[x] & V) for x in I):
                        checks["dom_viol"] += 1
    return checks, worst


# ---------------- Part 2 ----------------
def part2():
    # mod 2 cell {odd}: 1,3 midpoint 2 not in cell
    ex1 = (1 % 2 == 3 % 2) and (mid(1, 3) % 2 == 0)
    # mod 4 cell {0}: 0,4 midpoint 2 notin cell mod 4
    ex2 = (0 % 4 == 4 % 4) and (mid(0, 4) % 4 != 0)
    return {"p2_counterexample": bool(ex1), "m4_counterexample": bool(ex2)}


# ---------------- Part 3 ----------------
def part3():
    masks = [(4, {0, 1}), (6, {2, 5}), (9, {1, 4})]  # (m, R)
    N = 72
    trials = 200
    checks = {"deg": 0, "violations": 0}
    for _ in range(trials):
        X = {x for x in range(1, N + 1) if rng.random() < 0.4}
        Y = {y for y in range(1, N + 1) if rng.random() < 0.4}

        def inU(z):
            return any(z % m in R for m, R in masks)

        V0 = {x for x in X if not inU(x)}
        Y0 = {y for y in Y if not inU(y)}
        for r in range(len(masks) + 1):
            for S in itertools.combinations(range(len(masks)), r):
                for residues in itertools.product(*[range(2 * masks[j][0]) for j in S]):
                    def cell(z, S=S, residues=residues):
                        return all(z % (2 * masks[j][0]) == residues[q]
                                   for q, j in enumerate(S))
                    V = {x for x in V0 if cell(x)}
                    if not V:
                        continue
                    # nontrivial: no s in S with residue mod m_s in R_s
                    if any(residues[q] % masks[S[q]][0] in masks[S[q]][1] for q in range(r)):
                        continue
                    # coarse bound: z notin U partners lie in coarse cell (mod m_s)
                    def coarse(z, S=S, residues=residues):
                        return all(z % masks[j][0] == residues[q] % masks[j][0]
                                   for q, j in enumerate(S))
                    coarse_count = len([y for y in Y0 if coarse(y)])
                    tilde_next = 0
                    # max over the (<=2) lifts of coarse cell within Y0:
                    # enumerate lifts by residue mod 2Q, Q=lcm of m_s in S
                    import math
                    Q = 1
                    for j in S:
                        Q = Q * masks[j][0] // math.gcd(Q, masks[j][0])
                    lifts = set()
                    for y in Y0:
                        if coarse(y):
                            lifts.add(y % (2 * Q) if S else 0)
                    if S:
                        tilde_next = max(
                            (len([y for y in Y0 if coarse(y) and y % (2 * Q) == lf])
                             for lf in lifts), default=0)
                        # coarse_count <= 2 * tilde_next must hold (union of 2 lifts)
                        if coarse_count > 2 * tilde_next:
                            checks["violations"] += 1
                    for u in V:
                        deg = 0
                        bound = coarse_count  # <= 2*tilde_next checked above
                        for x in V:
                            if x == u:
                                continue
                            z = mid(u, x)
                            if z is None or z not in Y:
                                continue
                            deg += 1
                            if not inU(z):
                                assert coarse(z), "coarse-cell failed (doubled)"
                            else:
                                jj = min(j for j in range(len(masks)) if z % masks[j][0] in masks[j][1])
                                assert jj not in S, "selected-mask partner in nontrivial cell"
                                sigma = (2 * (z % masks[jj][0]) - u) % masks[jj][0]
                                assert x % masks[jj][0] == sigma
                        # crude RHS: coarse + sum_j (2 * |R_j| * max refined lifted cell)
                        rhs = coarse_count
                        for j in range(len(masks)):
                            if j in S:
                                continue
                            mx = 0
                            for sig in range(masks[j][0]):
                                for lift in range(2 * masks[j][0]):
                                    if lift % masks[j][0] != sig:
                                        continue
                                    c = len([x for x in V0 if cell(x) and x % (2 * masks[j][0]) == lift])
                                    mx = max(mx, c)
                            rhs += 2 * len(masks[j][1]) * mx
                        checks["deg"] += 1
                        if deg > rhs:
                            checks["violations"] += 1
    return checks


# ---------------- Part 4 ----------------
def alpha_exact(X, Y):
    X = sorted(X)
    idx = {x: i for i, x in enumerate(X)}
    n = len(X)
    adj = [0] * n
    for i, x in enumerate(X):
        for j, y in enumerate(X):
            if j > i:
                z = mid(x, y)
                if z is not None and z in Y:
                    adj[i] |= (1 << j); adj[j] |= (1 << i)
    best = [0]

    def rec(cand, cur):
        # cand: bitmask of available vertices
        cnt = bin(cand).count("1")
        if cur + cnt <= best[0]:
            return
        if cand == 0:
            best[0] = max(best[0], cur)
            return
        # pick a vertex
        v = (cand & -cand).bit_length() - 1
        # include v
        rec(cand & ~(1 << v) & ~adj[v], cur + 1)
        # exclude v
        rec(cand & ~(1 << v), cur)

    rec((1 << n) - 1, 0)
    return best[0]


def part4():
    primes = [3, 5, 7]
    N = 24
    F0 = list(range(1, N + 1))
    midpool1 = sorted({mid(x, y) for x, y in itertools.combinations(F0, 2) if mid(x, y) is not None})
    F1 = sorted(rng.sample(midpool1, 12))
    midpool2 = sorted({mid(x, y) for x, y in itertools.combinations(F1, 2) if mid(x, y) is not None})
    if len(midpool2) < 6:
        return {"skipped": True}
    F2 = sorted(rng.sample(midpool2, 6))
    Fs = [F0, F1, F2]

    def inU(z):
        return any(z % p == 1 for p in primes)

    def bval(F, r):
        best = 0
        for S in itertools.combinations(range(len(primes)), r):
            for residues in itertools.product(*[range(primes[j]) for j in S]):
                c = sum(1 for x in F if not inU(x) and all(x % primes[j] == residues[q] for q, j in enumerate(S)))
                best = max(best, c)
        return best

    alphas = []
    viol = 0
    total = 0
    for i in range(2):
        a = alpha_exact(Fs[i], set(Fs[i + 1]))
        alphas.append(a)
        for r in range(len(primes)):
            lhs = bval(Fs[i], r)
            rhs = a * (1 + bval(Fs[i + 1], r) + (len(primes) - r) * bval(Fs[i], r + 1))
            total += 1
            if lhs > rhs:
                viol += 1
    return {"alphas": alphas, "checks": total, "violations": viol,
            "sizes": [len(F) for F in Fs]}


if __name__ == "__main__":
    import json
    import os
    c1, worst = part1()
    print("Part1 odd-AP degree/domination:", c1, "worst_deg/bound=%.4f" % worst)
    p2 = part2()
    print("Part2 even counterexamples:", p2)
    p3 = part3()
    print("Part3 doubled-cell arbitrary masks:", p3)
    p4 = part4()
    print("Part4 small-chain exact-alpha recurrence:", p4)
    out = os.path.join(os.path.dirname(__file__), "..", "results", "recurrence_check.json")
    with open(out, "w") as f:
        json.dump({"part1": c1, "part1_worst_deg_over_bound": worst,
                   "part2": p2, "part3": p3, "part4": p4}, f, indent=2)
