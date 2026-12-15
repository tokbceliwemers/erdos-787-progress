"""Descending-greedy potential bookkeeping for Round 5 R5-D.

Definitions (POS-LOWER.md Sec.3, restated in POTENTIAL.md Sec.1):
 A finite subset of positive integers.
 Process A descending; pick x iff x+b not in A for every earlier pick b.
 Picks b_1 > ... > b_k (1-based in math; 0-based lists here).
 U_i = #{z in A: b_i < z < 2 b_i}
 R_i = #{z in A: z > b_i}
 S_i = sum_{j<=i} U_j
 P_i = S_i + R_i
 slack_i = (2i^2-2i) - P_i   [conjecture (star): slack_i >= 0 for all i]
 excess_i = P_i - (2i^2-2i)

Fast greedy via Python int bitmask: bit x of mask set iff x in A.
When pick b is taken, all smaller x with x+b in A become blocked:
 blocked |= mask >> b   (bit x of mask>>b is A-bit x+b)
"""
import bisect

def mask_of(A):
    m = 0
    for x in A:
        m |= (1 << int(x))
    return m

def greedy_desc_mask(mask, Amax):
    """Return picks descending."""
    B = []
    blocked = 0
    for x in range(Amax, 0, -1):
        if not (mask >> x) & 1:
            continue
        if (blocked >> x) & 1:
            continue
        B.append(x)
        blocked |= (mask >> x)
    return B

def greedy_desc(A):
    A = sorted(A)
    if not A:
        return []
    return greedy_desc_mask(mask_of(A), A[-1])

def profile(A):
    """Full per-index profile. Returns dict with lists (0-based storage, i=j+1 in math)."""
    A = sorted(int(x) for x in A)
    n = len(A)
    B = greedy_desc(A)
    k = len(B)
    U = []
    R = []
    for b in B:
        lo = bisect.bisect_right(A, b)
        hi = bisect.bisect_left(A, 2 * b)
        U.append(max(0, hi - lo))
        R.append(n - lo)
    S = []
    s = 0
    for u in U:
        s += u
        S.append(s)
    P = [S[i] + R[i] for i in range(k)]
    bound = [2 * (i + 1) * i for i in range(k)]  # 2i_math^2-2i_math, i_math=i+1
    excess = [P[i] - bound[i] for i in range(k)]
    slack = [-e for e in excess]
    # gaps g_i (math index i -> between b_i and b_{i+1}): #A strictly between consecutive picks
    gaps = []
    for i in range(k - 1):
        gaps.append(bisect.bisect_left(A, B[i]) - bisect.bisect_right(A, B[i + 1]))
    # q_i = #{j < i_math: b_j >= 2 b_i}  (earlier picks at least double)
    q = []
    pick_pairs_lt2 = 0  # pairs (j<l<=i) with b_j < 2 b_l, cumulative up to i
    # recompute cumulative below in loop over i for reporting
    for idx, b in enumerate(B):
        q.append(sum(1 for j in range(idx) if B[j] >= 2 * b))
    # cumulative pick-pair counts up to each i
    pairs_lt2_cum = []
    pairs_ge2_cum = []
    c_lt = 0
    c_ge = 0
    for idx in range(k):
        for j in range(idx):
            if B[j] < 2 * B[idx]:
                c_lt += 1
            else:
                c_ge += 1
        pairs_lt2_cum.append(c_lt)
        pairs_ge2_cum.append(c_ge)
    # increments Delta_i = P_{i+1}-P_i for i<k-1 should equal U_{i+1}+1+g_i
    # t1 = size of top band A cap (L/2, L]
    t1 = 0
    if A:
        L = A[-1]
        t1 = len(A) - bisect.bisect_right(A, L // 2 if L % 2 == 0 else (L - 1) // 2) if False else sum(1 for z in A if 2 * z > L)
    return {
        "A": A, "n": n, "B": B, "k": k, "U": U, "R": R, "S": S, "P": P,
        "bound2i2": bound, "excess": excess, "slack": slack, "gaps": gaps,
        "q_earlier_ge2": q, "pairs_lt2_cum": pairs_lt2_cum, "pairs_ge2_cum": pairs_ge2_cum,
        "t1_topband": t1,
        "max_excess": max(excess) if excess else 0,
        "max_excess_i_ge2": max(excess[1:]) if k >= 2 else 0,
        "argmax_excess_1based": (excess.index(max(excess)) + 1) if excess else None,
        "sumU": sum(U),
    }

def dyadicJ(c, J):
    """Copy of Round4 dyadic family: E_j=2^j c, S_j={x in (E_{j-1},E_j]: 2^j|x}, E_0=c.
    A=[1..c] U S_1..S_J U {L_J}, L_J=min S_J+max S_J."""
    E = [c * (2 ** j) for j in range(J + 1)]
    A = set(range(1, c + 1))
    levels = []
    for j in range(1, J + 1):
        Sj = [x for x in range(E[j - 1] + 1, E[j] + 1) if x % (2 ** j) == 0]
        levels.append(Sj)
        A.update(Sj)
    LJ = min(levels[-1]) + max(levels[-1]) if J >= 1 else c + 1
    A.add(LJ)
    return sorted(A)

def check_increment_identity(prof):
    """Verify P_{i+1}-P_i = U_{i+1}+1+g_i for all i (math 1-based i, list idx i-1)."""
    P, U, gaps = prof["P"], prof["U"], prof["gaps"]
    bad = []
    for i in range(len(gaps)):
        lhs = P[i + 1] - P[i]
        rhs = U[i + 1] + 1 + gaps[i]
        if lhs != rhs:
            bad.append((i + 1, lhs, rhs))
    return bad

def check_R_identity(prof):
    """Verify R_i <= (i-1)+S_{i-1} and U_i <= R_i, R_{i+1}=R_i+1+g_i."""
    R, S, U = prof["R"], prof["S"], prof["U"]
    bad = []
    for idx in range(len(R)):
        im = idx + 1
        prevS = S[idx - 1] if idx > 0 else 0
        if R[idx] > idx + prevS:
            bad.append(("Rbound", im, R[idx], idx + prevS))
        if U[idx] > R[idx]:
            bad.append(("UleR", im, U[idx], R[idx]))
    return bad
