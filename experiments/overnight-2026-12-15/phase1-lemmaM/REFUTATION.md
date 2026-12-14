# Phase 1 (overnight 2026-12-15): independent verification of the proposed Lemma M counterexample

- **ID / date / investigator / track:** `2026-12-15-overnight-lemmaM-01` / 2026-12-15 /
  Phase-1 subagent (independent verification) / overnight Lemma-M track.
  Work directory (only place written):
  `experiments/overnight-2026-12-15/phase1-lemmaM/`.
- **Exact claim, quantifiers and hypotheses (template field):** see §1–§2 below.
  Scope: integer-grid prefix family only (not completed chains; terminal cost unpaid).
  Lemma M is quoted verbatim from `experiments/audit/STATUS.md` §H.4 (lines 456–466).
- **Method and reason for testing:** adversarial per-item (A–F) verification of the
  proposed block+backbone family against the exact Lemma M statement; no item assumed.
- **Reproduce:** §9 (Python toy script only; the proof is on paper).
- **Verdict:** **proved on paper — Lemma M as formulated (integer-grid reading, §H.4)
  is refuted.** No fatal flaw in A–F was found. One constant-quantifier caveat in the
  literal parameters ($C_\ast$ in A bound) is repaired by an exponent tweak (§8), and
  the hit-probability in D must be $q$, not the average density $p_{i+1}$ (§5.D) —
  using $p_{i+1}$ there would have been a genuine flaw; with the correct choice the
  bound holds. Toy numerics: numerical evidence only (heuristic mechanisms, §9).
- **Evidence:** this note (counterexample + proof); `sim_toy.py`,
  `sim_toy_output.json` (SHA-256 in §10). No Lean claim.
- **What failed, and why:** nothing in A–F fails under the proposal's own
  (concentric-block, independent-backbone) readings. Precise near-failure points and
  the readings they exclude are isolated in §5.C/§5.D/§8.
- **Retention:** `REFUTATION.md` and `sim_toy.py` are the unique records;
  `sim_toy_output.json`/`sim_toy_stdout.txt` are deterministic regenerations (§9).
- **Next experiment or stopping reason:** STOP for the “is this family a Lemma-M
  counterexample?” question (answer: yes, as formulated). It does **not** settle
  AUD-08 (§7). Any revival of an AUD-08 proof needs a reformulated Lemma M
  (e.g. allowing the (ii)-concentration clause to fail for spread $F_i$, or a
  genuinely different cross-layer invariant) — a new statement, not a repair of §H.4.

---

## 1. Precise construction verified (a concrete realisation of the proposal)

Let $N$ be large, $\lambda=\log(2N)$ (natural log),
$q=\lambda^{-1/2}$, $B=\lceil 10\lambda^2\rceil$ (the width parameter;
called $B_{\rm wid}$ below to avoid clash with Lemma M's blocks $B_i$),
$h=\lfloor \log\lambda/(4\log 3)\rfloor$, so

$$3^{h}\le \lambda^{1/4},\qquad q\cdot 3^{h}\le\lambda^{-1/4}\to0. \tag{1}$$

$I_i=[1+iB,\,N-iB]\cap\mathbb Z$ (so $|I_i|=N-2iB$, $I_{i+1}\subset I_i$ with
$i$-margin exactly $B$). $R\subset[N]$: each integer independently in $R$
with probability $q$ (**one** backbone, reused — reuse is dealt with in §5.D).

For $i\ge1$ put $\ell_i=\lfloor N/(2\cdot3^i)\rfloor$, centres
$c_1=\lfloor N/4\rfloor$, $c_2=\lfloor 3N/4\rfloor$, and blocks

$$J_i^k=[c_k-\lfloor\ell_i/2\rfloor,\; c_k-\lfloor\ell_i/2\rfloor+\ell_i-1]\cap\mathbb Z
\qquad(k=1,2),$$

each of cardinality $\ell_i$, **concentric and nested**
($J_{i+1}^k\subset J_i^k$: lower endpoint increases, upper endpoint
$c_k+\lceil\ell_i/2\rceil-1$ decreases, as $\ell_i$ decreases).
$F_0=[N]$, and for $1\le i\le h$

$$F_i=\bigl(J_i^1\cup J_i^2\bigr)\;\cup\;(R\cap I_i).$$

Deterministic facts for large $N$ (all $i\le h$; $hB=o(N)$, $3^i\le\lambda^{1/4}$):
$J_i^k\subset I_i$ (blocks lie in $[N/6-1,N/3+1]$ resp. $[2N/3-1,5N/6+1]$);
the gap between $J_i^1$ and $J_i^2$ is $\ge N/3-2$; writing
$D_i=2\ell_i$ (total block points), $N/3^i-2\le D_i\le N/3^i$ and
$\ell_i\ge N/(2\cdot3^i)-1\ge N/(2\lambda^{1/4})-1\gg \mathrm{poly}(\lambda)$
($N=\tfrac12 e^\lambda$). The **concentric/nested** reading is the proposal's
(“shrunk by 3 around the same centres”); §5.C shows the block-midpoint claim
uses exactly this — a left-aligned variant is a different family (§5.C, remark).

$r_S(z)$ = number of unordered distinct pairs $\{x,y\}\subset S$, $x\ne y$,
with $(x+y)/2=z$ (ordered-pair or $x=y$-inclusive conventions change counts
by $\le2$ / only increase them; the lower bound in §5.E is stated for the
hardest of these, integer labels, unordered distinct pairs).

## 2. Lemma M, quantifiers, and what a refutation must show

Quoted (§H.4): *there are absolute $c>0$, $\theta\in(0,1)$ such that for any
step with ratios in $[1/4,1/2]$ and $a_i\le A=C\lambda^3$, writing
$F_{i+1}=B_i\cup S_i$ where $B_i$ is a union of intervals of the
level-$(i{+}1)$ dyadic/integer grid each of length at most $A^2$ grid points
and $S_i$ the remainder, one has either*

*(i) $|S_i|\ge c\,n_{i+1}$ and $\max_z r_{S_i}(z)\le\theta^i|S_i|$, or*

*(ii) $B_i$ is concentrated in an interval of length $\le C n_{i+1}$, and then
$F_i$ itself was concentrated in the corresponding interval except for
$\le CA$ points.*

Refutation target (stronger than needed under either grammatical reading of
“writing $F_{i+1}=B_i\cup S_i$”): **for every admissible triple
$(C,c,\theta)$ there are arbitrarily large $N$ and a realisation of $R$ such
that the family satisfies all premises at every step $i<h$ (ratios in
$[1/4,1/2]$; $a_i\le A$; every point of $F_{i+1}$ a distinct-pair midpoint of
$F_i$), yet at (in fact every sufficiently large) step $i$ and for **every**
decomposition $F_{i+1}=B_i\cup S_i$ with $B_i$ a union of intervals of
$\le A^2$ grid points, both (i) and (ii) fail.** Proving it for *every*
decomposition refutes the existential-decomposition reading (claimant picks
the decomposition to try to satisfy (i) or (ii)) and a fortiori the universal
reading. The proof in §5.E in fact shows more: for every subset
$S_i\subset F_{i+1}$ whatsoever. The block-length cap $A^2$ is never used.

Two reading conventions are made explicit (objects in §H.4 as written):
(a) $\max_z r_{S_i}(z)$ ranges over midpoint labels $z$; in §5.E the label
produced lies inside a deterministic block $J_{i+1}^k\subset F_{i+1}$, so the
argument also covers $\max$ over $z\in F_{i+1}$. (b) In (ii), “the
corresponding interval” is the interval of length $\le Cn_{i+1}$ in which
$B_i$ is concentrated. §5.F defeats (ii) for *any* interval of that length
bound, so the argument is insensitive to which such interval is meant.

Constant $C$: §H.4 quantifies $c,\theta$ as absolute and uses a regime
constant $C$ in $A=C\lambda^3$ (cf. $A=C_0\lambda^3$ in §H, line 367).
The literal parameters give $a_i\le C_\ast\lambda^3$ with explicit
$C_\ast=1400$ (§5.D) — enough if the regime/existential constant is $\ge C_\ast$.
For the $\forall C>0$ reading, §8 gives the same construction with
$q'=\lambda^{-1/4}$ etc. and $a_i=o(\lambda^3)$, hence $a_i\le C\lambda^3$
for any fixed $C>0$ and large $N$. Either way the refutation quantifiers close.

## 3. Simultaneous good event

For large $N$ the following hold simultaneously with probability $\to1$
(union bounds in §5; each failure probability decays exponentially in
$\lambda$ or $qN$, vs. $h=O(\log\lambda)$ layers):

- (Conc) $\forall i\le h:\ |R\cap I_i|\le 2qN$ (in fact $(1+o(1))qN$;
  Chernoff, mean $q(N-2iB)=qN(1-o(1))$, deviation probability
  $\le2e^{-\mu_i/12}$, $\mu_i\asymp qN=N/\sqrt\lambda$).
- (Mid) $\forall i<h,\ \forall z\in F_{i+1}$: $z$ is a distinct-pair midpoint of $F_i$.
- ($\alpha$) $\forall i<h:\ a_i\le 2B+8t^2\le C_\ast\lambda^3$, $t=\lceil12\lambda/q\rceil$.

Fix such an $R$. All size/ratio statements below are deterministic
consequences of (Conc) plus §1, uniform over $i\le h$.

## 4. (Roadmap of verdicts)

A ✓ (backbone negligible, uniformly) · B ✓ (ratios) · C ✓ — **not** the fatal
flaw it was suspected to be: block points are deterministic with $\ge B$
disjoint pairs, backbone points have per-pair success $\ge q^2$ and failure
$\le e^{-Bq^2}\le(2N)^{-10}$, union over $\le Nh$ labels · D ✓ with hit
probability $q$ (not $p_{i+1}$) and unconditional union bound despite reuse ·
E ✓ ((i) fails for every decomposition) · F ✓ ((ii) fails for every
decomposition). Details §5.

## 5. Item-by-item verification

### A. Backbone negligible vs. blocks, uniformly for $i\le h$ — HOLDS

$|F_i|=D_i+|(R\cap I_i)\setminus(J_i^1\cup J_i^2)|
\le D_i+|R\cap I_i|$ and $\ge D_i$. On (Conc), backbone-only contribution
$\le2qN$ while $D_i\ge N/3^i-2$, so uniformly in $i\le h$

$$\frac{|(R\cap I_i)\setminus\text{blocks}|}{D_i}
\le\frac{2qN}{N/3^i-2}=2q\,3^i(1+o(1))\le2\lambda^{-1/4}(1+o(1))\to0,$$

using $3^i\le3^h\le\lambda^{1/4}$ by (1) and $q=\lambda^{-1/2}$.
In expectation the ratio is $q(|I_i|-D_i)/D_i\le q3^i\le\lambda^{-1/4}$:
exponents/constants as proposed (the factor 2 above is the loose
concentration constant; the exponent $-1/4$ is exact). Uniformity: (Conc)
controls all $h$ nested $I_i$ at once (each is a binomial over
$\asymp N$ points; union over $h=O(\log\lambda)$ is negligible vs.
$e^{-cqN}$). Edge $i=0$ vacuous ($F_0=[N]$). ∎

### B. Ratios $n_{i+1}/n_i\in[1/4,1/2]$ — HOLDS

On (Conc), $D_i\le n_i\le D_i+2qN$ for $i\ge1$, with
$\sup_{i\le h}q3^i\le\lambda^{-1/4}$ and $\sup_i3^i/N\to0$ uniformly.
For $1\le i\le h-1$:

$$\frac{n_{i+1}}{n_i}\le\frac{N/3^{i+1}+2qN}{N/3^i-2}
=\frac{\tfrac13+2q3^i}{1-o(1)}\le\tfrac13+o(1)<\tfrac12,\qquad
\frac{n_{i+1}}{n_i}\ge\frac{N/3^{i+1}-2}{N/3^i+2qN}
=\frac{\tfrac13-o(1)}{1+2q3^i}=\tfrac13-o(1)>\tfrac14$$

for large $N$. Overlap (backbone points inside blocks) is handled by the
two-sided bound $D_i\le n_i\le D_i+|R\cap I_i|$ — no double-counting issue:
blocks are a subset, the backbone only *adds* points outside them.
Step $i=0$: $n_1/N\in[\,D_1/N,\ (D_1+2qN)/N\,]=[\tfrac13-o(1),\ \tfrac13+2q]$,
in $[1/4,1/2]$ for large $N$. ∎

### C. Every $F_{i+1}$ point is a distinct-pair midpoint of $F_i$ — HOLDS (the suspected flaw is not one)

*Step $i=0$ (deterministic).* $F_1\subset I_1$ (blocks $\subset I_1$ and
backbone $=R\cap I_1$). For $z\in I_1$ and $1\le r\le B$, $z\pm r\in[N]=F_0$:
$B$ disjoint pairs. ✓

*Block points, $i\ge1$ (deterministic — the key quantification).*
Let $z\in J_{i+1}^k$. By concentric nesting (§1), the distance from $z$ to
the complement of $J_i^k$ is at least the smaller side-margin
$\min_k(\text{margin}_k)\ge(\ell_i-\ell_{i+1})/2-1
\ge N/(2\cdot3^{i+1})-3/2\ge N/(2\lambda^{1/4})-2\gg B$
for $i+1\le h$ and large $N$ (since $N=\tfrac12e^\lambda$ dominates any
power of $\lambda$; note $\ell_{i+1}\approx N/(2\cdot3^{i+1})$ is itself
$\gg B$). Hence **all** $r=1,\dots,B$ satisfy $z\pm r\in J_i^k\subset F_i$:
$B$ disjoint valid pairs, deterministically, for every block point
including edge points of $J_{i+1}^k$. (The “edge points have only $\sim$1/3
radius” worry in the proposal prompt dissolves: edge of the small block is
$\approx\ell_{i+1}$ away from the edge of the large block, and
$\ell_{i+1}\gg B$ — the relevant comparison is vs. $B$, not vs. $\ell_i$.)
*Remark:* this uses concentricity essentially. Left-aligned shrinking
intervals would put an edge of $J_{i+1}^k$ on the edge of $J_i^k$ and the
deterministic count would collapse — but that is not the proposed family.

*Backbone points, $i\ge1$ (probabilistic — worst case quantified).*
Let $z\in F_{i+1}\setminus(J_{i+1}^1\cup J_{i+1}^2)$; then
$z\in R\cap I_{i+1}$. For $1\le r\le B$,
$z\pm r\in I_i$ (margin $B$), so $z\pm r\in F_i$ iff
$z\pm r\in J_i^1\cup J_i^2$ (deterministic) or $z\pm r\in R$.
For fixed $r$ the success probability (over $R$, independent of $R_z$
since the pairs $\{z-r,z+r\}$ are disjoint across $r$ and avoid $z$) is

$$p_r=\begin{cases}1,&z\pm r\in\text{blocks}_i,\\ q,&\text{exactly one in blocks}_i,\\
q^2,&\text{neither in blocks}_i,\end{cases}\qquad p_r\ge q^2\ \forall r.$$

The worst case over all $z$ — backbone points at distance $>B$ from both
blocks, including points midway between the blocks — is $p_r=q^2$ for all
$r$ (one-nonblock-endpoint near a block would give $p_r=q\ge q^2$).
Failure for this $z$ (itself in $R$) has probability
$q\prod_r(1-p_r)\le(1-q^2)^B\le e^{-Bq^2}\le e^{-10\lambda}=(2N)^{-10}$,
using $B\ge10\lambda^2$, $q^2=1/\lambda$. Union bound over
$z\in I_{i+1}$ ($z$ ranging over the deterministic set; block points in
$F_{i+1}$ have failure probability $0$) and over $i<h$:
total failure $\le hN(2N)^{-10}\to0$. This is (Mid). ∎

Note the exact exponent: $Bq^2\ge10\lambda$ is what makes $B=10\lambda^2$
work with $q=\lambda^{-1/2}$ — same design as RANDOM-THINNING §B.2,
with $q$ (backbone density) in the role of $p_i$, and blocks only helping.

### D. $\alpha_i=O(\lambda^3)$ throughout — HOLDS, with hit probability $q$ (not $p_{i+1}$) and reuse handled

Recall RANDOM-THINNING §B (audit-verified, AUD-06): subset sampling extract
$t$ points with $\ge t^2/4$ distinct pair sums from any integer set of size
$\ge4t^2$ (collision count $\sum_z\binom{m_z}2\le s^3/8$ since $m_z\le s/2$;
uniform $t$-subset expected collisions $\le t^4/(8s)\le t^2/32$; hence a
choice with $\binom t2-t^2/32\ge t^2/4$ distinct sums, $t\ge4$).

**The adaptation point.** In RANDOM-THINNING, $F_{i+1}$ hits a fixed label
with probability $p_{i+1}=3^{-(i+1)}$. Here the *average* density of
$F_{i+1}$ in $I_{i+1}$ is also $\approx3^{-(i+1)}$, but that average is the
wrong quantity: a tuple whose midpoints all avoid the deterministic blocks
is hit only via the backbone, with probability $q=\lambda^{-1/2}\ll3^{-(i+1)}$
(for $i+1\le h$, $3^{-(i+1)}\ge\lambda^{-1/4}$). Using $p_{i+1}$ in $t_i$
would be a real flaw. The correct uniform choice is based on the minimum
hit probability $q$:

$$t=\lceil12\lambda/q\rceil=\lceil12\lambda^{3/2}\rceil\quad(\text{independent of }i).$$

**Bound.** Fix $i<h$, let $U\subset F_i$ be independent in $G(F_i,F_{i+1})$.
$F_i\subset I_i$ (for $i\ge1$ blocks $\subset I_i$; $F_0=I_0$).
$|I_i\setminus I_{i+1}|=2B$. If $|U|>2B+8t^2$ then $U'=U\cap I_{i+1}$ has
$>8t^2$ points; one parity class has $\ge4t^2$ (in fact $>4t^2$); subset
sampling extracts $T\subset U$, $|T|=t$, same parity, with
$|M(T)|\ge t^2/4$ distinct integer midpoints $M(T)\subset I_{i+1}$
(interval convexity), none in $F_{i+1}$ by independence.

For a **fixed** deterministic tuple $T\subset I_{i+1}$:
$P(M(T)\cap F_{i+1}=\varnothing)=0$ if $M(T)$ meets
$J_{i+1}^1\cup J_{i+1}^2$ (those points are in $F_{i+1}$ surely), else
$=(1-q)^{|M(T)|}\le e^{-q|M(T)|}\le e^{-qt^2/4}$,
since on $I_{i+1}\setminus$blocks, $F_{i+1}=R$ and the $R_z$, $z\in M(T)$,
are distinct independent Bernoulli($q$).

**Reuse of one $R$ (the conditioning trap) — resolved.** $F_i$ and
$F_{i+1}$ both depend on $R$, and $T$ is extracted from a $U$ that depends
on $R$. This does **not** break the union bound, for the standard reason
already used in RANDOM-THINNING §B (“unconditional”): pointwise
(set-theoretically, for every outcome $\omega$),

$$\{a_i>2B+8t^2\}\ \subseteq\ \bigcup_{T\subset I_{i+1},|T|=t}
\{M(T)\cap F_{i+1}=\varnothing\},$$

because the extracted tuple at $\omega$ is one such deterministic
candidate $T$. We dropped the condition $T\subset F_i$ (enlarging the
event), so only the **marginal** law of $F_{i+1}$ on $M(T)$ is needed —
exactly $(1-q)^{|M(T)|}$ or $0$ above. No independence between source
and target is used. Number of candidates $\le N^t$, so per layer

$$P(a_i>2B+8t^2)\le N^t e^{-qt^2/4}\le e^{-2\lambda t}=(2N)^{-2t},$$

since $qt/4\ge3\lambda$ and $\log N\le\lambda$. Union over $i<h$: $\to0$.
This is ($\alpha$), simultaneously over layers, same $R$. ∎

**Constant.** $t\le13\lambda^{3/2}$ ($\lambda^{3/2}\ge1$),
$8t^2\le1352\lambda^3$; $2B\le20\lambda^2+2\le22\lambda^3$.
Hence $a_i\le1374\lambda^3\le1400\lambda^3=:C_\ast\lambda^3$ for all $i<h$
on ($\alpha$). In particular $a_i\le C\lambda^3$ for any regime constant
$C\ge C_\ast$, and for any fixed $C>0$ after the §8 tweak ($a_i=o(\lambda^3)$).

*Why RANDOM-THINNING §C does not kill this:* §C obstructs *independent
thinning* layers (max representations $\sim Np^2$, $\alpha\ge c/p$).
Here $F_i$ is not thinned: its block component carries representations
$\Theta(\ell_i)$ per block label (§5.E), renewing popularity exactly as in
the AUD-07 hybrid — but now at every layer, with blocks shrinking by 3 and
the fixed-$q$ backbone supplying the $\alpha$ hitting bound above at all
layers simultaneously. The §C mechanism applies to the backbone component
alone; §5.E shows the backbone alone cannot satisfy (i) (size), and §5.D
shows it suffices for $\alpha$.

### E. Clause (i) fails for every decomposition — HOLDS ((i) is refuted)

Fix a step $i$ ($1\le i<h$) and **any** $S=S_i\subset F_{i+1}$ (in
particular any remainder of an admissible $B_i$; the $A^2$ cap is unused).
Write $n=n_{i+1}$, $s=|S|$, $m_k=|S\cap J_{i+1}^k|$,
$u=|S\setminus(J_{i+1}^1\cup J_{i+1}^2)|\le|R\cap I_{i+1}|\le2qN$ on (Conc).

Case 1: $s<cn$ — (i) fails on size.
Case 2: $s\ge cn$. (If $c>1$ this case is empty since $s\le n$; assume
$c\le1$.) Uniformly for $i+1\le h$,
$2qN/n\le2qN/(N/3^{i+1}-2)=2q3^{i+1}(1+o(1))\le2\lambda^{-1/4}(1+o(1))\to0$,
so for large $N$ (depending on fixed $c$), $u\le(c/2)n$ and

$$m_1+m_2=s-u\ge(c/2)n,\qquad m:=\max_k m_k\ge(c/4)n.$$

Refine the larger block intersection by parity: $S\cap J_{i+1}^k$ has a
parity class $T_0$ with $m_0:=|T_0|\ge m/2\ge(c/8)n$ (individual pairs
inside $T_0$ have **integer** midpoints in $J_{i+1}^k$). Pairs inside $T_0$:
$\binom{m_0}2\ge m_0^2/4$ ($m_0\ge2$ for large $n$), with at most
$\ell_{i+1}$ possible integer midpoint labels in $J_{i+1}^k$. Hence some
label $z\in J_{i+1}^k\subset F_{i+1}$ has (unordered distinct-pair)
$r_S(z)\ge\binom{m_0}2/\ell_{i+1}$, and with $\ell_{i+1}=D_{i+1}/2\le n/2$,
$s\le n$:

$$\frac{\max_z r_S(z)}{|S|}\ \ge\ \frac{m_0^2/4}{\ell_{i+1}\,s}
\ \ge\ \frac{c^2n^2/256}{n^2/2}\ =\ \frac{c^2}{128}=:\kappa(c)>0,
\qquad\text{independent of }i,N. \tag{2}$$

(Using all half-integer labels instead of the parity refinement gives the
slightly better $\kappa=c^2/64$; (2) is the robust version covering the
integer-label convention.) Whenever $\theta^i<\kappa(c)$, clause (i)'s
multiplicity bound fails. Note what makes this work: if $S$ is
backbone-heavy then $s\ge cn$ must be supplied by the blocks because
$u\le2qN=o(n)$ uniformly (backbone fraction $q3^{i+1}\le\lambda^{-1/4}$) —
claimant cannot hide the interval mass in $A^2$-chopped $B_i$ *and* keep
$|S|\ge cn$; and if the interval mass is in $S$, pigeonhole inside one
interval of length $\ell_{i+1}\asymp n$ forces a constant-fraction
representation count. Backbone internal max-representations are never
needed (neither upper-bounded nor lower-bounded): the size/multiplicity
dichotomy *within* (i) is already decisive. ∎

### F. Clause (ii) fails for every decomposition — HOLDS

Let $J$ be any interval with length (diameter, or grid-point count —
either way $\max J-\min J\le Cn$) $\le Cn_{i+1}$, $n=n_{i+1}$.
$n\le N/3^{i+1}+2qN\le(1+2\lambda^{-1/4})N/3^{i+1}\le2N/3^{i+1}$ for large
$N$, uniformly in $i$. If $3^{i+1}>6C$ then $Cn\le2CN/3^{i+1}<N/3-2\le$
gap between $J_i^1$ and $J_i^2$ (§1), so $J$ cannot meet both blocks of
$F_i$. The block it misses contributes $\ell_i$ points of $F_i$ outside $J$,
and $\ell_i\ge N/(2\lambda^{1/4})-1\gg C^2\lambda^3=CA$ (with
$A=C\lambda^3$; any fixed constant multiple of $\lambda^3$ works likewise)
for large $N$, uniformly in $i\le h$. Hence

$$|F_i\setminus J|\ge\ell_i>CA\qquad\text{for every interval }J\text{ of length }\le Cn_{i+1}. \tag{3}$$

So (ii) fails for every decomposition (whatever $B_i$ is, concentrated or
not — including $B_i=\varnothing$, and including the variant where $B_i$
is chopped pieces of both blocks, which is not concentrated at all once
$3^{i+1}>6C$, and the variant where $B_i$ covers only one block, whose
corresponding interval misses the other block of $F_i$): the second
conjunct of (ii) is false for every candidate interval. ∎

*Combination (quantifier closure).* Given $(C,c,\theta)$ ($c\le1$;
$c>1$ makes (i) impossible by size outright), choose a fixed integer
$i_\ast\ge1$ with $\theta^{i_\ast}<c^2/128$ and $3^{i_\ast+1}>6C$.
For all sufficiently large $N$, on the simultaneous good event of §3,
**every** step $i\in[i_\ast,h-1]$ satisfies the Lemma-M premises
(ratios §5.B, $a_i\le A$ §5.D/§8, midpoint property §5.C) and violates both
(i) (§5.E, since $\theta^i\le\theta^{i_\ast}<\kappa$) and (ii) (§5.F, since
$3^{i+1}\ge3^{i_\ast+1}>6C$) for every decomposition. The range is
nonempty — indeed of length $\to\infty$ — because $h\to\infty$. In
particular (ii) does not “occur $O(1)$ times and then (i) applies”: (ii)
as stated (with its $F_i$-concentration assertion) occurs at **no** step
$i\ge i_\ast$, and (i) at none either. This refutes Lemma M as formulated
in §H.4 for this (integer-grid prefix) family. ∎

## 6. Hypotheses audit (checklist against §H.4 premises)

Ratios in $[1/4,1/2]$ at every step $0\le i<h$: §5.B ✓.
$a_i\le A=C\lambda^3$: §5.D ($C_\ast=1400$ literal) / §8 (any fixed $C>0$) ✓.
$F_{i+1}\subset\mathrm{Mid}(F_i)$ (distinct pairs): §5.C ✓ (needed for the
step to be a chain step at all). Decomposition blocks $\le A^2$: irrelevant
(§5.E covers all subsets $S_i$; §5.F covers all $B_i$) ✓.

## 7. What this does NOT show

- **AUD-08 is untouched.** The family has $h=\Theta(\log\lambda)
  =\Theta(\log\log N)$ steps only ($h/\log\log N\to1/(4\log3)$), not
  $T/\log\log N\to\infty$. Refuting Lemma M removes one proposed proof
  route to $T=O(\log\log N)$; it does not disprove the $O(\log\log N)$
  bound, which remains open/inconclusive (audit STATUS §H.1/H.3).
- **No completed chain / no new bound on $g$.** $F_h$ has size
  $\asymp N\lambda^{-1/4}$; sending it to $\varnothing$ costs
  $a_h^{\rm terminal}=|F_h|\gg C\lambda^3$ (compulsory terminal cost).
  Hence no $g(m)=O((\log m)^4)$ subsequence claim, no refutation of the
  square-root conjecture, and the construction-track milestones remain unmet.
- **Paper proof only.** The $\alpha$/concentration/midpoint statements are
  proved on paper (whp statements about the explicit random family);
  §9 numerics are heuristic mechanism checks at toy scale, not evidence
  for the asymptotic claims beyond the proof.
- **Frozen 1/13 release untouched** (no files outside the Phase-1
  directory were modified; no Lean was run).

## 8. Constant-quantifier repair (any fixed $C>0$)

Literal parameters prove $a_i\le1400\lambda^3$. If Lemma M is read with
the regime constant $C$ given *a priori* (possibly $<1400$), replace
$q,B,h$ by $q'=\lambda^{-1/4}$, $B'=\lceil10\lambda^{3/2}\rceil$
(so $B'q'^2\ge10\lambda$), $h'=\lfloor\log\lambda/(8\log3)\rfloor$
(so $3^{h'}\le\lambda^{1/8}$, $q'3^{h'}\le\lambda^{-1/8}$), $I_i$ defined
with $B'$. Every item survives verbatim with adjusted exponents:
block margin $\ge N/(2\lambda^{1/8})-2\gg B'$ (§5.C);
$t'=\lceil12\lambda/q'\rceil=O(\lambda^{5/4})$,
$a_i\le2B'+8t'^2=O(\lambda^{5/2})=o(\lambda^3)$, so $a_i\le C\lambda^3$
for any fixed $C>0$ once $N$ is large (§5.D);
backbone fraction $\le2q'3^{i+1}\le2\lambda^{-1/8}$ (§5.A/E);
$h'=\Theta(\log\log N)$ still $\to\infty$ (§5.F unchanged).
This variant refutes Lemma M under the $\forall C>0\,\exists(c,\theta)$
reading as well; the difference is a parameter-exponent choice, not a
structural change, and not a flaw in the proposed mechanism.

## 9. Toy numerics (heuristic only — not part of the proof)

Literal $h\ge1$ needs $\lambda\ge e^{4\log3}\approx81$, i.e.
$N\gtrsim e^{81}/2$: no feasible simulation of the literal family.
`sim_toy.py` therefore does two labelled things: (1) evaluates the literal
*formulas* at $\lambda=81,\dots,10^{16}$ (scaled quantities only);
(2) a toy set simulation ($N=120000$, $q=0.08$, $B=2500$, steps $i=1,2$,
seed 20261215, FFT convolutions for representation counts) checking the
*mechanisms*: size ratios, full midpoint coverage, and the block
pigeonhole inequality. Toy $q3^i$ is not small, so the item-E backbone-size
dichotomy is (asymptotically) invisible at toy scale — the toy is **not**
evidence for/against E; it only sanity-checks C's coverage counts and E's
pigeonhole arithmetic on explicit sets.

Reproduce (working directory
`experiments/overnight-2026-12-15/phase1-lemmaM/`):
`python sim_toy.py` (Python 3.11.9, NumPy 2.4.6; writes
`sim_toy_output.json`). Key outputs: literal table —
$q3^h$: $0.333\,(\lambda{=}81)\to0.0081\,(10^8)\to6.6{\times}10^{-5}\,(10^{16})$,
$(8t^2{+}2B)/\lambda^3\to1152.0$; toy —
ratios $n_1/n_0=0.384$, $n_2/n_1=0.459$; uncovered targets $0$ at steps
$0,1$ (min representations on target $2512$, resp. $3$); block check at
$F_2$: $\ell=6666$, pairs$/({2\ell-1})=1666.4\le$ actual maxrep $7010$,
$\maxrep/n_2=0.331$. All consistent with §5 mechanisms; none of it is
used in the proof.

## 10. Evidence paths and retention

- `REFUTATION.md` (this file) — unique proof record.
- `sim_toy.py` — unique script (seeded, deterministic).
- `sim_toy_output.json`, `sim_toy_stdout.txt` — deterministic regenerations
  via §9 command; not unique evidence.
- SHA-256 (computed after generation; `REFUTATION.md` itself excluded as
  it contains this list): see `SHA256SUMS.txt` in this directory,
  generated alongside this note from the final bytes of the other files.
