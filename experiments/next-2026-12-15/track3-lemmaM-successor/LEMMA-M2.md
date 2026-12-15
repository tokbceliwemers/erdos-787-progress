# Track 3 (2026-12-15): post-mortem of Lemma M and a successor Lemma M′

- **Track / scope:** `experiments/next-2026-12-15/track3-lemmaM-successor/` only.
  Paper mathematics + light numerics (labelled heuristic). **No Lean was run.**
  Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`, `CURRENT_STATUS.md`;
  `experiments/audit/STATUS.md` §H (H.1 first-exit, H.2 false decay,
  H.3 net lemma + conditional obstruction, H.4 Lemma M);
  `experiments/overnight-2026-12-15/phase1-lemmaM/REFUTATION.md`;
  `phase4-fourier/FOURIER.md` (low-D retention, D* gap);
  `phase2-capacity/CAPACITY.md` (W, ψ over ambient group);
  overnight `STATUS.md` and `phase5-constructions/CONSTRUCTIONS.md` (tension T1–T3).
- **Labels:** [Proved here] = complete argument below, paper proof.
  [Quoted] = standard/sibling-track proved result used verbatim.
  [Conditional X] = stands only under named hypothesis X.
  [Numerical] = finite float computation in `scripts/`, `results/`.
  [Heuristic] = scaling estimate, not a proof.

## Verdict summary

| Object | Verdict |
|---|---|
| Lemma M (§H.4, integer-grid reading) | **Refuted** for prefixes [Quoted Phase 1, re-diagnosed §1]. |
| (a-hull) trim-growing erosion, τᵢ=Aⁱ, hull-trim version | **Refuted** by Phase-1 hybrid for every i∈[i*,h] [Proved here §3.1]. τᵢ reaches the backbone only at i≍λ/log λ ≫ t_R. |
| (a-dyadic) multiscale dense-block trim, size+maxrep-decay form | **Refuted** in size clause by hybrid [Proved here §3.2]; weaker span form true for hybrid but does not imply termination without ML4. |
| (b-stat) static D*-dichotomy: D*≤D₀ or W≥n·g(D*), g→∞ absolute | **Refuted modulo IMDL** (named interval-minimiser density lemma) [Proved here §4.1 + Numerical Exp A]. The suggested derivation via n/R≤D* has the inequality the wrong way. |
| (b-dyn) Lemma M′_cap: gap regime unreachable at t_R in cheap chains from [N] | **Open.** Proved for pure interval / pure AP / random-backbone families [Proved here §4.3]; general case = ML3 structure lemma. Low-D branch is [Conditional Chang] via Phase 4. This is the best candidate. |
| (c-ext) external representation-weighted net, loss L<4/level | **Refuted** by shrink-4 hybrid variant: centre-gap ratio →16 [Proved here §5.1]. |
| (c-int) internal pair-weighted net, geometric loss <81 (shrink-3) / <256 (shrink-4) | **Refuted** by hybrid first step: ratio 1/q²=λ at level 0→1 [Proved here §5.2]. |
| M′ ⇒ T=O(log log N) | **Conditional theorem** [Proved here §7]: (Chang + M′_cap + W1–W3) ⇒ T≤t_R for F₀=[N] prefixes. Without ML2/ML3: **not proved**. No chain with T/log log N→∞ is constructed here. AUD-08 remains open. |

Exact missing steps ML1–ML4 are named in §8. Nothing here improves the
unrestricted 1/13 bound; nothing here is a completed cheap chain (terminal
cost unpaid throughout, §7.3).

---

## 0. Notation and common lemmas

Chains: $F_0,\dots$ finite nonempty subsets of $\mathbb Z$,
$F_{i+1}\subseteq \mathrm{Mid}(F_i)$ (distinct-pair midpoints),
$n_i=|F_i|$, $N=n_0$, $\lambda=\log(2N)$, $A=C\lambda^3$ ($C$ fixed regime
constant; Phase-1 literal $C_\ast=1400$, §8 variant for any fixed $C>0$
[Quoted Phase 1 §8]), $a_i=\alpha(G(F_i,F_{i+1}))\le A$,
ratios $n_i/4\le n_{i+1}\le n_i/2$ where stated.
$r_S(z)=\#\{\{x,y\}\subseteq S:x\ne y,(x+y)/2=z\}$ (unordered, distinct);
$R(F)=\max_s\#\{(x,y)\in F^2:x+y=s\}$ (ordered, diagonal allowed).
Capacity: $E(p)=\sum_s(p*p)(s)^2$ (ordered),
$W(F)=1/\min_p E(p)$, $D(p)=P_2(p)/E(p)$, $P_2=\sum p^2$,
$D^*(F)=D(p^*)$ at a minimiser, $\psi=(p^**p^**\tilde p^*)/E(p^*)$.

Quoted capacity package [Quoted Phase 2 W1–W3]:
(W1) $\sum_xp(x)^2+\sum_{y\in Y}(p*p)(2y)\ge1/A$ if $\alpha(G(X,Y))\le A$;
(W2) $W(X)\le A^2(1+\sqrt{|Y|})^2\le4A^2|Y|$ ($Y\ne\varnothing$), and
$|X|\le W(X)\le|X+X|$; (W3) $\psi\ge1$ on $F$, $=1$ on $\mathrm{supp}\,p^*$,
$\psi\ge0$, $\sum_{\text{ambient}}\psi=W(F)$ (sum over the ambient group,
**not** over $F$ — Phase 2 Correction C2). Dual sufficiency [Quoted Phase 2 §3.3]:
if $c=\min_F\psi_p>0$ then $E(q)\ge c^4E(p)$ for all $q$ on $F$.

**Retention target (R).** $t_R=\lceil4\log_2(2A)\rceil$. If a cheap chain
($a_i\le A$, ratios in $[1/4,1/2]$) reaches $F_{t_R}$ and one more cheap step
exists, (W2) gives the ceiling
$$W(F_{t_R})\le 4A^2 n_{t_R+1}\le 4A^2\cdot N/2^{t_R+1}\le N/(8A^2),\tag{0.1}$$
since $2^{t_R}\ge(2A)^4=16A^4$. So $W(F_{t_R})>N/(8A^2)$ forbids the next
cheap step, i.e. $T\le t_R=O(\log A)=O(\log\log N)$.

### S1. Static bounds [Proved here]

For nonempty finite $F\subseteq\mathbb Z$, $n=|F|$:
$$n/R(F)\le D^*\le n,\qquad W\ge\max\{\,n,\;n^2/R(F),\;D^{*2}\,\},\qquad D^*\le\sqrt W.$$

*Proof.* Uniform $p_u$: $E(p_u)=\sum_sr(s)^2/n^4\le R\sum_sr(s)/n^4=R/n^2$,
so $E^*\le R/n^2$, $W\ge n^2/R$; also $r(s)\le n$ gives $W\ge n$ (Phase 2).
$P_2^*\ge1/n$ (Cauchy on $\mathrm{supp}\,p^*\subseteq F$), hence
$D^*=P_2^*/E^*\ge(1/n)/(R/n^2)=n/R$. $E\ge P_2^2$ (the $q(0)=P_2$ term in
$E=\sum_tA_p(t)^2$, Phase 2 §2.1) gives $D^*=P_2^*/E^*\le1/P_2^*\le n$.
Phase 2 (2): $P_2\le\sqrt{E(p)}$ for every $p$, applied at $p^*$:
$D^*=P_2^*/E^*\le E^{*-1/2}=\sqrt W$, i.e. $W\ge D^{*2}$ **unconditionally**
(Phase 4 stated this via (W3); the $P_2\le\sqrt E$ route needs no (W3)). ∎

Consequence used repeatedly: $W\ge n^2/R$ is $n\cdot(n/R)$, and
$n/R\le D^*$ is an **upper** bound on $n/R$ in terms of $D^*$, never a lower
bound. Any argument "$D^*$ large $\Rightarrow n^2/R$ large" is backwards (§4.1).

### S2. Net lemma, general interval form + span corollary [Proved here, audit §H.3]

Let $J\subseteq\mathbb R$ be an interval with $J\cap F_t=\varnothing$.
Then $|F_0\cap J|\le(A+1)^t-1$, provided $a_i\le A$ for $i<t$.

*Proof.* $m_k=|F_k\cap J|$, $m_t=0$. Partition $J$ by the points of
$F_{k+1}\cap J$ into $\le m_{k+1}+1$ subintervals (gaps) disjoint from
$F_{k+1}$. On each gap $G$, $F_k\cap G$ is independent in $G_k$ (pair
midpoints lie in $G$, hence $\notin F_{k+1}$), so $|F_k\cap G|\le a_k\le A$.
Points of $F_k\cap J$ lying in gaps: $\le(m_{k+1}+1)A$; points coinciding
with $F_{k+1}\cap J$: $\le m_{k+1}$. Hence $m_k\le(A+1)m_{k+1}+A$, and
backward induction from $m_t=0$ gives $m_0\le A\sum_{j<t}(A+1)^j=(A+1)^t-1$. ∎

**Span corollary (F₀=[N]).** Left tail $[1,\min F_t)$ and right tail
$(\max F_t,N]$ are disjoint from $F_t$, so
$\min F_t-1\le(A+1)^t-1$, $N-\max F_t\le(A+1)^t-1$, and
$$\mathrm{span}(F_t)\ge N-2(A+1)^t.\tag{S2.1}$$
At $t\le t_R$: $\log(A+1)^t\le t_R\log(A+1)=O((\log\lambda)^2)\ll\lambda=\log(2N)$,
so $\mathrm{span}(F_t)=N(1-o(1))$ for large $N$. More generally, if $F_t$ is
covered by $K$ intervals (blocks) of total grid-length $S$, the $K{+}1$
complementary gaps (including tails) each contain $\le(A+1)^t-1$ points of
$F_0=[N]$, so
$$N\le S+(K+1)(A+1)^t.\tag{S2.2}$$

### S3. Residue lemma (mod-2s form) [Proved here]

Let $s\ge1$, $a\in\mathbb Z$, and $Y\subseteq a+s\mathbb Z$ (any set).
For $r\bmod 2s$ with $r\not\equiv a\pmod s$, the class
$C_r=\{x\in X:x\equiv r\pmod{2s}\}$ is independent in $G(X,Y)$.

*Proof.* $x,y\in C_r$ have the same parity, so $(x+y)/2\in\mathbb Z$ if
$x\ne y$ (and $2x/2=x$ irrelevant, distinct pairs only); writing
$x=r+2su$, $y=r+2sv$ gives $(x+y)/2=r+s(u+v)\equiv r\not\equiv a\pmod s$,
hence $\notin Y$. Half-integral midpoints are $\notin Y\subseteq\mathbb Z$. ∎

This unified form (mod $2s$, not mod $s$) works for even $s$ as well;
the classical odd-$s$ version is audit/construction STATUS §4.4.

### S4. Component / Turán lemma [Proved here]

Let $S\subseteq X$, $Y$ a target, $M_S=\max_z r_S(z)$ (pairs in $S$).
Edges inside $S$ in $G(X,Y)$ number $e(S)=\sum_{z\in Y}r_S(z)\le M_S|Y|$
(only labels in the relevant midpoint range count).
$\bar d=2e(S)/|S|\le2M_S|Y|/|S|$, and $\alpha(G[S])\ge|S|/(1+\bar d)$,
$\alpha(G(X,Y))\ge\alpha(G[S])$. In particular if
$M_S\le C\mu^2L$ and $|S|\ge\mu L$ ($S$ of density $\mu$ in an interval $J$
of length $L$, random-like max-representation), then $\alpha\le A$ forces
$|Y\cap J|\ge cL/A$ for an absolute $c>0$ (labels outside $J$ receive no
$S$-pair, restrict the sum to $Y\cap J$ in $e(S)$) — the Phase 5 T1(b)
local density floor, with exact form: $|Y\cap J|\ge(|S|/A-1)|S|/(2M_S)$
whenever the bound is positive. With only the dyadic bound
$M_S\le C\mu L$ (S5 below) the floor weakens to $|Y\cap J|\gtrsim\mu L/A$.

### S5. Dyadic-density max-representation bound [Proved here]

If $S\subseteq J$, $|J|=L$ grid points, and $|S\cap I|\le\mu'|I|$ for every
dyadic interval $I$, then $\max_z r_S(z)\le C\mu'L$ with absolute $C\le64$.

*Proof.* Fix $z$, group pairs $\{z-d,z+d\}\subseteq S$ by
$2^{k-1}<d\le2^k$ ($k\ge0$; $d$ may be half-integral, absorb constants).
Both endpoints lie in $I_k=[z-2^{k+1},z+2^{k+1}]$, $|I_k|\le2^{k+3}$ grid
points, and distinct pairs in group $k$ have distinct left endpoints in
$I_k$. Count $\le|S\cap I_k|\le\mu'2^{k+3}$. Sum over $k\le\log_2L$:
$\sum_k\mu'2^{k+3}\le16\mu'L\cdot2\le64\mu'L$ (geometric, top term dominates). ∎

Sharpness: $S$ = AP with step $1/\mu'$ saturates $M_S\asymp\mu'L$
($r_S$ at centre $\asymp|S|$). Dyadic density alone never gives the
random-like $M_S\asymp\mu'^2L$. This gap is the whole difficulty in §3.2/§6.

---

## 1. Post-mortem: why the Phase-1 hybrid kills Lemma M as stated (Task 1)

Lemma M (§H.4, quoted in CURRENT_STATUS A1) asserts: $\exists$ absolute
$c>0,\theta\in(0,1)$ such that for any step with ratios in $[1/4,1/2]$ and
$a_i\le A=C\lambda^3$, writing $F_{i+1}=B_i\cup S_i$ with $B_i$ a union of
grid intervals each of length $\le A^2$ and $S_i$ the remainder, either

(i) $|S_i|\ge cn_{i+1}$ and $\max_z r_{S_i}(z)\le\theta^i|S_i|$, or

(ii) $B_i$ is concentrated in an interval of length $\le Cn_{i+1}$, and
$F_i$ was concentrated in the corresponding interval except $\le CA$ points.

Phase 1 [Quoted REFUTATION.md §§1–5] constructs, for $q=\lambda^{-1/2}$,
$B_{\rm wid}=\lceil10\lambda^2\rceil$, $h=\lfloor\log\lambda/(4\log3)\rfloor$,
$I_i=[1+iB_{\rm wid},N-iB_{\rm wid}]$, one shared Bernoulli($q$) backbone $R$,
and two concentric nested blocks $J_i^1,J_i^2$ of length
$\ell_i=\lfloor N/(2\cdot3^i)\rfloor$ at centres $N/4,3N/4$:
$F_i=(J_i^1\cup J_i^2)\cup(R\cap I_i)$, $F_0=[N]$. Whp simultaneously:
ratios in $[1/4,1/2]$ (§5.B), every $F_{i+1}$ point a distinct-pair midpoint
of $F_i$ (§5.C; blocks deterministic by concentric margins $\gg B_{\rm wid}$,
backbone failure $\le e^{-B_{\rm wid}q^2}\le(2N)^{-10}$ per label),
$a_i\le1400\lambda^3$ (§5.D; hit probability is $q$, not average density —
the one genuine subtlety, resolved there), backbone fraction
$|R\cap I_i|/D_i\le2q3^i\le2\lambda^{-1/4}\to0$ uniformly (§5.A), where
$D_i=2\ell_i\asymp N/3^i$.

**Quantifier-level failure.** Fix $(C,c,\theta)$ (assume $c\le1$, else (i) is
impossible by size). Choose fixed $i_\ast\ge1$ with
$\theta^{i_\ast}<c^2/128$ and $3^{i_\ast+1}>6C$. For all large $N$ and every
$i\in[i_\ast,h-1]$ (a range of length $\to\infty$), **both clauses fail for
every admissible decomposition** — indeed §5.E/F prove it for every subset
$S_i\subseteq F_{i+1}$ whatsoever, so the $A^2$ cap is never used:

*Clause (i), size case.* If the claimant chops the two long blocks
($\ell_{i+1}\asymp N/3^{i+1}\gg A^2=\mathrm{poly}(\lambda)$, since
$N=\tfrac12e^\lambda$) into $\le A^2$-pieces and puts **all** block points
into $B_i$, then $S_i\subseteq R\cap I_{i+1}$, so
$|S_i|\le2qN$ on (Conc) while $n_{i+1}\ge N/3^{i+1}-2$; fraction
$\le2q3^{i+1}\le2\lambda^{-1/4}\to0<c$ for large $N$. (i) fails on size.
The $A^2$ cap does not help the claimant: it restricts piece length, not
the number of pieces, and putting block mass in $B_i$ is exactly what
starves $S_i$.

*Clause (i), multiplicity case.* If $|S_i|\ge cn_{i+1}$, the backbone
supplies at most $2qN=o(n_{i+1})$, so $S_i$ contains $\ge(c/2)n_{i+1}$ block
points; one block contributes $m\ge(c/4)n_{i+1}$, one parity class
$m_0\ge(c/8)n_{i+1}$; pairs inside it ($\ge m_0^2/4$) land in $\le\ell_{i+1}\le
n_{i+1}/2$ integer labels in that block, so some label has
$r_{S_i}(z)/|S_i|\ge c^2/128=:\kappa(c)>0$, independent of $i,N$.
Since $\theta^i\le\theta^{i_\ast}<\kappa$, (i)'s multiplicity bound fails.
Chopping differently cannot evade this: any $S_i$ of size $\ge cn_{i+1}$
must include $\Omega(n_{i+1})$ points of an interval of length
$\asymp n_{i+1}$, and pigeonhole inside one interval forces
constant-fraction multiplicity. The cap on $B_i$-piece length is irrelevant
because the argument never looks at $B_i$.

*Clause (ii).* Let $J$ be any interval of length $\le Cn_{i+1}$.
$n_{i+1}\le2N/3^{i+1}$, so $|J|\le2CN/3^{i+1}<N/3-2\le$ inter-block gap once
$3^{i+1}>6C$; $J$ misses one whole block of $F_i$, contributing
$\ell_i\ge N/(2\lambda^{1/4})-1\gg CA$ points outside $J$. Hence the second
conjunct of (ii) is false for **every** candidate interval, whatever $B_i$
is: if $B_i$ uses pieces of both blocks it is not concentrated at all
(span $\ge$ gap $>Cn_{i+1}$); if $B_i$ sits in one block, the corresponding
interval misses the other block of $F_i$ by $\ell_i\gg CA$ points; if
$B_i=\varnothing$ the same second-conjunct failure applies. So (ii) does
not "occur $O(1)$ times then (i) applies" — it occurs at no step $i\ge i_\ast$.

**Structural diagnosis.** Lemma M assumed dense mass and spread mass are
alternatives localised in one interval. The hybrid separates *functions*,
not locations: the two blocks carry size and multiplicity (renewing
popularity exactly as in audit §H.2), the backbone carries the
$\alpha$-hitting property (density $q$ gives $a_i\le C_\ast\lambda^3$ via
Sidon subset-sampling, Phase 1 §5.D) while being negligible in size
($\le\lambda^{-1/4}$ fraction). Any decomposition by block length must
assign the blocks either to $B_i$ (then $S_i$ fails size) or to $S_i$
(then $S_i$ fails multiplicity); concentration fails because the dense
mass lives in **two** far-apart clusters, and $F_i$ itself is two-clustered
at every step. The $A^2$ cap was designed to force $B_i$ to be "mesoscopic";
the refutation shows mesoscopic chopping changes nothing, because both
clause failures are proved for arbitrary subsets.

**Scope of the kill.** Only the §H.4 statement (prefixes, integer grid)
dies. The family has $h=\Theta(\log\log N)$ steps, $W(F_i)=\Theta(N)$
(Phase 2 §6, Phase 5 §2: backbone monotonicity), retention holds with slack
$\sim\lambda^{23/4}$ by the trivial bound already, and AUD-08
($T=O(\log\log N)$ forced?) is untouched. A successor must therefore (a) not
require a large spread remainder with decaying multiplicity, (b) allow
dense mass in $\ge2$ clusters, and (c) explain termination by a mechanism
the hybrid actually exhibits: backbone density floor + halving (§6, T1).

---

## 2. What a successor must do (design constraints from §1 + audit §H)

(AUDIT §H.4 suggestion: "multiscale (trim parameter growing per step)
erosion argument stronger than Dec 6's for arbitrary sources".) Any M′
adequate to force $T=O(\log\log N)$ must, at each step $i\le t_R$, produce
one of: (1) a spread component to which S4 applies with
random-like max-representation $M_S\lesssim\mu^2L$ (density floor
$|F_{i+1}\cap J|\gtrsim L/A$, hence $n_{i+1}\gtrsim L/A$); (2) a concentrated
configurations ruled out $O(1)$ times by net/residue (S2/S3) using the
original hull; or (3) a capacity statement (low-$D^*$ Fourier propagation,
Phase 4) whose loss is $o(N)$ at $t_R$. The three candidates below are the
prompt's (a) trim-growing erosion, (b) capacity-native $D^*$-dichotomy,
(c) representation-weighted net. Each is stated with quantifiers, tested
against the Phase-1 family (and variants V1–V4, §6.2), and given a verdict.

---

## 3. Candidate (a): trim-growing erosion

### 3.1 (a-hull) Hull trim with growing τᵢ — REFUTED

**Definition.** For finite $F\subseteq\mathbb Z$ and $\tau\ge0$,
$\mathrm{core}_\tau(F)$ = $F$ with the $\tau$ smallest and $\tau$ largest
points removed. $\delta_\tau(F)=|\mathrm{core}_\tau|/(\mathrm{span}(\mathrm{core}_\tau)+1)$.

**Statement M′ₐ-hull (attempted successor).** $\exists$ absolute
$c>0,\theta\in(0,1),C$ such that for every restricted step $i$ below with
$\tau_i=A^i$ (resp. $\theta^{-i}$; the audit suggestion), either

(iτ) $|\mathrm{core}_{\tau_i}(F_{i+1})|\ge cn_{i+1}$,
$\delta_{\tau_i}(F_{i+1})\le\theta^i$, and
$\max_z r_{\mathrm{core}}(z)\le\theta^i|\mathrm{core}|$; or

(iiτ) $\mathrm{span}(\mathrm{core}_{\tau_i}(F_{i+1}))\le Cn_{i+1}$ and
$|F_i\setminus J|\le C\tau_i$ for the corresponding interval $J$ —
so (iiτ) can occur only $O(1)$ times consecutively.

**Test against Phase-1 hybrid at step $i\in[i_\ast,h-1]$ [Proved here].**
$\log\tau_i=i\log A\le h\cdot3\log\lambda(1+o(1))=O((\log\lambda)^2)$,
whereas the backbone has $\asymp qN/6$ points on each side of the blocks,
$\log(qN)=\lambda-\tfrac12\log\lambda+O(1)\gg O((\log\lambda)^2)$.
Trimming $\tau_i$ points from each end therefore removes only backbone
points in the tails $[1,N/6]$ and $[5N/6,N]$ (the blocks sit at
$[N/6,N/3]$, $[2N/3,5N/6]$ interior); $\mathrm{core}_{\tau_i}$ still contains
both blocks entirely, and remaining backbone points near $1$ and $N$
(since $\tau_i\ll qN/2$), so $\mathrm{span}(\mathrm{core})=N(1-o(1))$
(leftover leftmost point at position $\asymp\tau_i/q=o(N)$). Hence:
density $\delta\asymp (N3^{-(i+1)})/N\asymp3^{-i}$ decays (θ=1/3 would
satisfy the density half of (iτ)), but
$\max_z r_{\mathrm{core}}(z)/|\mathrm{core}|\ge c^2/128$ by the §1
pigeonhole applied to the core (which contains $\ge cn_{i+1}$ block points
for any fixed $c$, since $2\tau_i=o(n_{i+1})$: $\log\tau_i=O((\log\lambda)^2)
\ll\log n_{i+1}\asymp\lambda$), so the max-representation half of (iτ) fails
whenever $\theta^i<\kappa$. And $\mathrm{span}(\mathrm{core})\asymp N>
Cn_{i+1}$ once $3^{i+1}>6C$, while $|F_i\setminus J|\ge\ell_i$ for every
interval $J$ of length $\le Cn_{i+1}$ (§1), with
$\log\ell_i\asymp\lambda-i\log3\gg\log\tau_i=O((\log\lambda)^2)$, so
$\ell_i\gg C\tau_i$ and (iiτ) fails. Both alternatives fail.

Quantitatively, $\tau_i$ first reaches the backbone ($\tau_i\asymp qN$)
only at $i\asymp\log(qN)/\log A\asymp\lambda/(3\log\lambda)$ [Numerical
Exp C, `results/numerics.json`: $i_\tau/h\to\infty$ like
$\lambda/(\log\lambda)^2$], which is $\gg t_R\asymp12\log_2\lambda$.
Trimming from the ends cannot reach interior dense blocks at any
operative step, at any growth rate $\tau_i=A^{O(i)}$ or $\theta^{-i}$.
**Verdict: (a-hull) refuted.** (The θ^{-i} variant is worse: smaller τ.)

### 3.2 (a-dyadic) Multiscale dense-block trim — size form refuted; span form insufficient

**Definition.** For $\mu>0$, remove every maximal dyadic interval $I$ with
$|F\cap I|>4\mu|I|$ (and all points in it); the remainder is
$\mathrm{core}_\mu(F)$. By construction $|\mathrm{core}_\mu\cap I|\le4\mu|I|$
for dyadic $I$ disjoint from removed intervals, so S5 applies to the core
on any interval $J$ containing no removed interval, with
$M_{\mathrm{core}}\le C\mu|J|$.

**Statement M′ₐ-dyad (attempted).** With $\mu_i=4n_{i+1}/L_{i+1}$
($L_{i+1}$ = span length), either

(iμ) $|\mathrm{core}_{\mu_i}(F_{i+1})|\ge cn_{i+1}$ and
$\max_z r_{\mathrm{core}}(z)\le\theta^i|\mathrm{core}|$; or

(iiμ) the removed dyadic intervals have total span $\le L_{i+1}/8$ and
$F_i$ was concentrated in their union except $\le CA$ points per gap.

**Hybrid test [Proved here].** $\mu_i\asymp4\cdot3^{-(i+1)}$ (span $\asymp N$).
Blocks (density 1) are removed; backbone (density $q=\lambda^{-1/2}\ll\mu_i$
since $3^{-(i+1)}\ge\lambda^{-1/4}$ for $i+1\le h$) survives:
$\mathrm{core}=$ backbone outside blocks, fraction
$q3^{i+1}\le\lambda^{-1/4}\to0$, so (iμ) fails on **size** for every fixed $c$.
$\max_z r_{\mathrm{core}}(z)/|\mathrm{core}|\asymp q$ (random backbone:
$M\asymp Nq^2$ by §C Chernoff [Quoted], $|core|\asymp qN$) — this decays in
$\lambda$, not geometrically in $i$, and is in any case irrelevant given
size failure. The removed span is $2\ell_{i+1}\asymp N3^{-(i+1)}\le L/8$
for $i\ge1$, so the span half of (iiμ) **holds** for the hybrid; but
$F_i$ outside the removed union is the backbone in the middle/tails,
$\asymp qN\gg CA$ points, so the concentration half of (iiμ) fails as stated.

**Why the span half alone does not prove termination.** S5+S4 applied to the
core on a block-free interval $J$ give only
$|F_{i+1}\cap J|\gtrsim\mu_i|J|/A$ (weak floor, §0 S4), because
$M_{\mathrm{core}}\le C\mu|J|$ is saturated by periodic cores (AP step
$1/\mu$: $M\asymp\mu L$, audit §H.3 "mesoscopic blocks evade the Chernoff
bound"). The strong floor $|Y\cap J|\gtrsim|J|/A$ needs the random-like
$M_{\mathrm{core}}\lesssim\mu^2|J|$, which dyadic density does not imply.
Periodic cores are instead killed by S3 (residue), but only when the
*target* is periodic — here the core is the *source* for the next step,
and the residue mechanism must be applied one step later with stability
losses. Splitting "random-like core vs periodic core" is exactly ML4 (§8).
**Verdict: (a-dyadic) in size+decay form refuted by hybrid; in span form
true for hybrid but incomplete — its content is ML4 + S3 stability.**

---

## 4. Candidate (b): capacity-native D*-dichotomy

### 4.1 Static form (b-stat) — REFUTED modulo IMDL

**Statement (b-stat, as prompted).** $\exists$ absolute $D_0$ and
$g:(0,\infty)\to(0,\infty)$ with $g(d)\to\infty$ as $d\to\infty$ such that
for every finite nonempty $F\subseteq\mathbb Z$:
$$\text{either}\quad D^*(F)\le D_0,\qquad\text{or}\quad W(F)\ge|F|\,g(D^*(F)).\tag{b-stat}$$

**The prompted derivation is backwards.** S1 gives $n/R\le D^*$, i.e.
$n^2/R\le nD^*$: large $D^*$ puts an *upper* bound on the quantity
$n^2/R$, not a lower bound. $W\ge D^{*2}$ (S1) gives
$W\ge n\cdot(D^{*2}/n)$, and $D^{*2}/n$ is small whenever $D^*\ll\sqrt n$ —
which is the generic intermediate regime. So (b-stat) needs a genuine
input: does $D^*(F)$ large force $W(F)/|F|$ large? No:

**Counterexample family [Proved here modulo IMDL].**
$F_m=[0,m-1]\cup\{3m\}$, $n=m+1$. Sumsets $I{+}I\subseteq[0,2m-2]$,
$I{+}\{3m\}\subseteq[3m,4m-1]$, $\{6m\}$ are disjoint.

*W = O(n), unconditional.* For any $p$ with masses $a$ on $I$, $b=1-a$ on
$\{3m\}$, disjointness gives
$E(p)\ge a^4e_I^*+b^4$ where $e_I^*=\min E$ on $I$ satisfies
$e_I^*\ge1/W(I)\ge1/(2m-1)$ since $W(I)\le|I+I|\le2m-1$ [Quoted Phase 2].
Hence $E(p)\ge a^4/(2m)+(1-a)^4\ge1/(4m)$ for large $m$ (if $a\le1-m^{-1/4}$
the second term is $\ge1/m$; else the first is $\ge(1-m^{-1/4})^4/(2m)\ge1/(4m)$).
So $E^*\ge1/(4m)$, $W(F_m)\le4m=O(n)$, i.e. $W/n\le4$.

*Candidate with ψ≥3/4-ish.* Let $p_b=(1-b)\,\mathrm{Unif}(I)+b\delta_{3m}$,
$e_{Iu}=(2m^2+1)/(3m^3)\in[2/(3m),1/m]$ (exact interval energy [Quoted
Phase 4 §5]). Cross energy: $(p_{Iu}*\delta_{3m})$ is $p_{Iu}$ shifted, sum
of squares $=1/m$, so
$E(p_b)=(1-b)^4e_{Iu}+b^4+4(1-b)^2b^2/m$.
Uniform-interval certificate satisfies $\psi_{Iu}\ge3/4$ on $I$:
$\mathrm{triple}_u(x)=m^{-3}S(x)$, $S(x)=\sum_{t=0}^{m-1}r(x+t)$ with
$r(t)=m-|t-(m-1)|$ triangular; $S(x{+}1)-S(x)=r(x{+}m)-r(x)=m-2x-2$
(sign change once), so $S$ is minimised at the endpoints, where
$S= m(m+1)/2$, $\mathrm{triple}=(m+1)/(2m^2)$,
$\psi=S/(m^3e_{Iu})=3m(m+1)/(2(2m^2+1))\ge3/4$ [Checked computation;
`scripts/check_interval_psi.py`: $\psi_{\min,u}\downarrow3/4$].
All triple terms are $\ge0$, so restricting to $I{\times}I{\times}I$ triples,
$\psi_{p_b}(x)\ge(1-b)^3e_{Iu}\psi_{Iu}(x)/E(p_b)$ for $x\in I$; restricting
to $\{3m\}^3$ triples, $\psi_{p_b}(3m)\ge b^3/E(p_b)$.
Choose $b$ by $(1-b)^3e_{Iu}=b^3$ ($b\asymp m^{-1/3}$): then
$E(p_b)=(1-b)^3e_{Iu}+4(1-b)^2b^2/m$ with cross$/e_{Iu}\asymp b^2\to0$, so
$\psi_{\min}(p_b)\ge1/3$ for large $m$, and by dual sufficiency
$E^*\asymp1/m$ (also $W\asymp m$ directly).

*$D^*\to\infty$ modulo IMDL.* **IMDL (named missing lemma):** the interval
minimiser $p_I^*$ on $[0,m-1]$ satisfies $P_2(p_I^*)\le K/m$ for an absolute
$K$ (equivalently $D^*(I)=O(1)$). [Numerical support: Exp A below,
$D_{\mathrm{cand}}(I_m)=2.13,2.37,2.61,2.85,3.09$ for $m=16,\dots,256$;
Phase 5 table $D_{\mathrm{cand}}\approx3.4$ for intervals. Heuristic
support: continuous energy minimiser on $[0,1]$ is a bounded density, and
$P_2\approx m^{-1}\int f^2$. No proof is claimed here.]
Under IMDL, take $p_{b^*}$ mixing $p_I^*$ (mass $1-b^*$) with $\delta_{3m}$,
$(1-b^*)^3e_I^*=b^{*3}$, $b^*\asymp m^{-1/3}$ ($e_I^*\asymp1/m$ since
$W(I)\in[1.5m,2m]$: lower from uniform, upper from $|I+I|$).
Cross $=4(1-b^*)^2b^{*2}P_2(p_I^*)\le4b^{*2}K/m=o(e_I^*b^*)$.
Any $p$ with singleton mass $b$ has $E(p)\ge f(b):=(1-b)^4e_I^*+b^4$
(drop cross $\ge0$; component minima). $f(b^*)=(1-b^*)^3e_I^*$ (balance
identity). If $b\le b^*/2$ then
$f(b)-f(b^*)\ge e_I^*b^*(1-O(b^*))\gg$ cross, contradicting
$E^*\le E(p_{b^*})=f(b^*)+$cross. Hence the true minimiser $p^*$ has
singleton mass $b^*\!\ge b^*/2\asymp m^{-1/3}$,
$P_2^*\ge b^{*2}\asymp m^{-2/3}$, $E^*\asymp1/m$, so
$D^*(F_m)=P_2^*/E^*\gtrsim m^{1/3}\to\infty$, while $W(F_m)/n=O(1)$.
No $g\to\infty$ can satisfy (b-stat) on this family. ∎ (modulo IMDL)

[Numerical Exp A, `scripts/run_numerics.py`, float SLSQP multi-start,
`results/numerics.json` — heuristic for $D^*$, bracket for $W$ via candidate
$\psi$ (float):]
$D_{\mathrm{cand}}(I_m)=2.13,2.37,2.61,2.85,3.09$ ($m=16$–$256$, bounded-looking);
$D_{\mathrm{cand}}(F_m)=3.37,4.12,5.08,6.30,7.84$ ($\sim1.2\,m^{1/3}$);
$W_{\mathrm{hi}}/n$ for $F_m$: $2.45,2.43,2.37,2.30,2.22$ (bounded);
candidate mass on $\{3m\}$: $0.19,0.16,0.14,0.12,0.099$ ($\asymp m^{-1/3}$ up
to constants); $\psi_{\min,\mathrm{cand}}\approx1.0000$ throughout (float
optimiser found full-support near-minimisers; $W$ brackets are float-tight,
not exact-rational). This matches the scaling above and supports IMDL
numerically, but does not prove it.

**Verdict (b-stat): refuted modulo IMDL.** Unconditionally proved here:
$W(F_m)/|F_m|=O(1)$ and $\psi_{Iu}\ge3/4$; the only unproved input for
$D^*\to\infty$ is IMDL. Note the failure mode is generic: $D^*$ is inflated
by sprinkling mass $\asymp m^{-1/3}$ on a sparse component whose triple
contribution is negligible in $E$ but whose $P_2$ contribution
($b^2\asymp m^{-2/3}\gg1/m$) dominates $P_2^*$.

### 4.2 Dynamical form (b-dyn) = Lemma M′_cap — the best candidate

Static (b-stat) being false, the content must be dynamical: gap-regime sets
exist abstractly (interval+point above; pure AP: $D^*\approx1.5$ low but
$W\approx1.5n$ small — handled by Fourier branch below; random density
$\mu$ sets: $D^*\approx1/\mu$, $W\approx n/\mu$ large, non-gap) but perhaps
not as $F_{t_R}$ of a cheap chain from $[N]$.

**Definition (gap regime at $t_R$).** $F$ is in regime $\mathcal G$ if
$$\max\{\,n^2/R(F),\;D^*(F)^2\,\}\le N/(8A^2)\quad\text{and}\quad D^*(F)>D_0$$
for the $D_0$ of Phase 4's low-D theorem (absolute, e.g. $D_0=10$; the
exact value is immaterial — gap is defined by failure of both static
bounds and of the low-D hypothesis).

**Lemma M′_cap (candidate successor).** *There is an absolute $D_0$ such
that for every chain with $F_0=[N]$ ($N$ large), ratios in $[1/4,1/2]$,
$a_i\le A=C\lambda^3$ for $i<t_R$: $F_{t_R}$ is not in $\mathcal G$.*

Equivalently: at $t_R$, either $D^*\le D_0$ (Phase 4 Fourier retention
applies, [Conditional Chang + dense hull $g_0=1$] $\Rightarrow$
$W\ge5N/16$), or $\max(n^2/R,D^{*2})>N/(8A^2)$ (static retention by S1),
or $W(F_{t_R})>N/(8A^2)$ by some other argument — the third disjunct is
what pure-family exclusions in §4.3 actually prove directly.

**Implication (exact accounting, [Proved here] given M′_cap + Chang).**
Assume M′_cap and Phase 4's low-D theorem (which needs: W1–W3 [proved],
general-measure Chang $d\le C_{Ch}\rho^{-2}\log(2+MP_2)$ [quoted,
unverified — ML2], $\log g_0=O(\log\lambda)$ satisfied by $g_0=1$).
At $t=t_R$ retention $W(F_t)>N/(8A^2)$ holds in both branches:
low-D by Phase 4 ($W\ge5N/16$, loss $\log\Lambda=O((\log\lambda)^2)\ll\lambda$);
non-gap by S1. By (0.1) no further cheap step exists.
Hence $T\le t_R=\lceil4\log_2(2A)\rceil=12\log_2\lambda+O(1)=O(\log\log N)$
for $[N]$-prefixes. Full accounting in §7.

### 4.3 D* growth along chains: jumps, and exclusion of pure gap families

**Jump 1: low → Θ(√λ) in one cheap step (harmless).** $F_0=[N]$ has
$D^*=O(1)$ (IMDL-numerics, Exp A interval). Hybrid $F_1$ (Phase 1, $i=1$)
has backbone-uniform candidate $D\approx\frac32\sqrt\lambda$ [Heuristic
scaling, Phase 2 §6.2: $E(p_{u,R})\approx2/(3N)$, $P_2=1/(qN)$,
$D\approx3/(2q)$] and $W(F_1)\gtrsim\frac32N$ (same candidate +
monotonicity [Proved modulo quoted §C moment bound, Phase 5 §2]).
$\alpha_0\le A$ is proved (Phase 1 §5.D). So $D^*$ can jump
$O(1)\to\Theta(\sqrt\lambda)$ cheaply, with $W$ still $\Theta(N)$: harmless.

**Jump 2: low → ≫A³ harmless (heuristic, toy-inconclusive).** Adding one
isolated target point $T$ to a cheap target $Y$ cannot increase $\alpha$
(edges only added) and changes ratios negligibly. If $T$ is far separated
(interval target), $D^*$ jumps to $\asymp m^{1/3}$ (§4.1) but $\alpha$ fails
by slab. If $T$ is an endpoint point added to the hybrid target, the
backbone certificate has $\psi_R(T)\approx0.65$–$0.71<1$ at accessible
scales [Numerical Exp B2, `scripts/run_candidate_scaling.py`: uniform-backbone
candidate, $\psi_T=0.651,0.703,0.715$ at $N=4096,16384,65536$;
$E$-optimal singleton mass $b^*\approx0.010,0.0050,0.0035\approx0.14N^{-1/3}$;
$D_{\mathrm{cand}}$ increase negligible at these scales because
$P_2^R\approx1/(qN)$ still dominates $b^{*2}$ — crossover
$b^{*2}\gg P_2^R\iff N^{1/3}\gg q^{-1}$ is at $N\approx e^{\lambda}$,
$\lambda\gtrsim81$, numerically inaccessible]. Asymptotically the same
$\psi$-deficit equation $b^3+2bP_2^R\approx(1-\psi_R(T))E^R$ forces
$b^*\asymp N^{-1/3}$ and $D^*\to\infty$ like $N^{1/3}$ [Heuristic], while
$W$ stays $\Theta(N)$ (backbone). Toy optimiser Exp B ($N=1024$,
`results/numerics.json`: $D_{\mathrm{cand}}=8.98$ base vs $9.01$ with endpoint
point) confirms no jump *at toy scale* — labelled inconclusive for the
literal regime, consistent with the crossover estimate. **Point:** $D^*$
alone can jump arbitrarily in one cheap step; danger requires $W$ small
simultaneously, i.e. $\mathcal G$, not merely large $D^*$.

**Dangerous jumps are excluded for pure families [Proved here]:**

(i) *Interval + few points.* Suppose $F_t\subseteq J\cup P$ with $J$ an
interval, $|P|\le K$, $|J|\le N/2$. By S2 (gaps $=$ at most $K{+}2$
intervals disjoint from $F_t$, each containing $\le(A+1)^t-1$ points of
$F_0=[N]$; points in $J$ at most $|J|$):
$N\le|J|+K+(K+2)(A+1)^t$. At $t\le t_R$,
$(A+1)^t=\exp(O((\log\lambda)^2))=o(N)$ [since $(\log\lambda)^2\ll\lambda$],
and if $K\le(A+1)^t$ the RHS is $\le N/2+o(N)<N$ for large $N$ — contradiction.
So interval+$O(\exp((\log\lambda)^2))$-points cannot be $F_{t_R}$ from $[N]$.
This kills the §4.1 family as a *reachable* gap set (its $D^*$ inflation
mechanism needs the singleton, but the singleton's gap is too large for
$F_0=[N]$ to populate cheaply).

(ii) *Pure AP.* Suppose $F_t$ is an AP of step $s$ in $[1,N]$ (span
$L_t\ge N-2(A+1)^t$ by S2.1, so $s\le N/(n_t-1)$ and $s\gtrsim L_t/n_t$).
By S3, each mod-$2s$ class $r\not\equiv a$ is independent in $G_{t-1}$.
Points of $F_{t-1}$ in the two main classes $a,a+s\bmod2s$ number at most
$N/s+2$ (positions in $[1,N]$). The remaining $\ge n_{t-1}-N/s-2$ points lie
in $2s-2$ classes, so some class has
$\ge(n_{t-1}-N/s-2)/(2s-2)$ points. With $n_{t-1}\ge2n_t$,
$N/s\le n_t(1+o(1))$ (from $L_t=N(1-o(1))$, $n_t\le L_t/s+1$),
$s\asymp N/n_t$, this is $\gtrsim n_t^2/(4N)\ge N/(4\cdot16^{t_R})
=N/\mathrm{poly}(A^{16})\gg A$ for large $N$ ($N=e^\lambda$ vs
$A^{17}=\mathrm{poly}(\lambda)$) — contradicting $a_{t-1}\le A$.
(Same argument at any $t$ with $n_t^2/N\gg A$, i.e. $t\ll\log N/\log4$;
in particular pure AP cannot be reached at $t_R$ from $[N]$, and a fortiori
the AP-step-growing family of Phase 5 §4.1 cannot enter $\mathcal G$.)

(iii) *Random-backbone hybrid, density below floor.* If $F_i\supseteq R_i$
Bernoulli($q_i$) over an interval $J$ with no deterministic blocks of
$F_{i+1}$ in $J$, Phase 5 T1(b) [Proved modulo quoted §C] gives
$q_{i+1}\ge1/(33A)-o(1)$; hence $n_i\ge q_iN/2\ge N/(66A)$ and halving caps
$T\le\log_2(66A)=3\log_2\lambda+O(1)$ for this mechanism. In particular a
hybrid variant reaching $\mathcal G$ at $t_R$ would need backbone density
$\asymp n_{t_R}/N\asymp A^{-4}\ll1/A$ on $J$ — excluded by T1(b) at the
step where the density drops below the floor.

**General gap sets: open (ML3).** A general $F\in\mathcal G$ has
$R(F)\ge8A^2n^2/N$ (popular sum with $\ge n/A^2$-many representations at
$t_R$ scale) and $E^*\ge A^2/N$ (high energy). Extracting a pure AP/interval
substructure from high energy with losses $\mathrm{poly}(A)$ — rather than
the $A^{68}$/$t^{13}$ losses of audit §H.1 common-neighbour/Beker extraction,
which are vacuous at $a\asymp A$ — is the missing structure lemma ML3 (§8).
BSG/Freiman with polynomial losses would suffice in principle
($|S+S|\le\mathrm{poly}(A)|S|$, $|S|\ge n/\mathrm{poly}(A)$ $\Rightarrow$
$S$ in a short AP $\Rightarrow$ S3/S2 apply to $S$ with $\mathrm{poly}(A)$
losses, still $\ll N$ at $t_R$); the audit §H.1 losses show the *existing*
extraction (Turán→common-neighbour→Plünnecke→Beker (2)) loses $A^{68}$ and
does not suffice. No tested family reaches $\mathcal G$ cheaply (Phase 5 §9
checklist: hybrid too short by factor $\approx76$ in steps ($h/t_R\to0.0131$),
T1 cap $T/t_R\to\le1/4$; INT/APSTEP/BLOCKAP/RAND/GREEDY/2D all fail $\alpha$
or retain $W=\Theta(N)$).

**Verdict (b): static refuted modulo IMDL; dynamical = best candidate,
open with exact missing steps ML2 (Chang) + ML3 (gap structure/stability).**

---

## 5. Candidate (c): representation-weighted net lemma

Audit §H.3 net lemma: max gap occupancy $\le(A+1)^T$ vs pigeonhole average
$\approx4^T$ — too weak by $A/4$ per level. Missing ingredient quoted there:
"a bound on *average* gap occupancy weighted by representations, not max
occupancy". Two natural weighted forms:

### 5.1 (c-ext) External weighted occupancy — REFUTED (shrink-4 saturation)

**Statement (attempted).** For interval $J$ and $k<t$,
$\Phi_k(J):=\sum_{z\in J}r_{F_k}(z)$ satisfies
$\Phi_k(J)\le L\,\Phi_{k+1}(J)+\sum_{z\in F_{k+1}\cap J}r_{F_k}(z)$
with $L<4$ absolute (main term = labels outside $F_{k+1}$).
Iterating from a gap $J$ of $F_T$ was hoped to contradict the pigeonhole
average growth $4^T$.

**Refutation [Proved here].** Take the shrink-4 hybrid variant V4 (§6.2):
blocks $\ell_i=N/(2\cdot4^i)$ at $N/4,3N/4$, backbone $q=\lambda^{-1/2}$,
ratios $\to1/4$, $a_i\le C\lambda^3$ (Phase 1 §5.D proof verbatim with
$3\to4$; backbone fraction $q4^{i+1}\le\lambda^{-1/4}$ for $i+1\le h_4$).
Fix $k$ with $q4^k\to0$ and let $J_c$ be the centre interval
$[N/2-\ell_k/2,N/2+\ell_k/2]$ (length $\ell_k$, disjoint from both blocks).
Block–block pairs: for $z=N/2+u\in J_c$, $x\in J_k^1$ with $2z-x\in J_k^2$
number $\ell_k-2|u|$ ($|u|\le\ell_k/2$), so
$\Phi_k^{\mathrm{bb}}(J_c)=\sum_{|u|\le\ell_k/2}(\ell_k-2|u|)\asymp\ell_k^2/2$.
At level $k{+}1$ (block length $\ell_{k+1}=\ell_k/4$, same centres), only
$|u|\le\ell_{k+1}/2$ contribute, with count $\ell_{k+1}-2|u|$:
$\Phi_{k+1}^{\mathrm{bb}}(J_c)\asymp\ell_{k+1}^2/2=\ell_k^2/32$.
Backbone-involved pairs are negligible relative errors for both levels:
per label $\lesssim Nq^2+qn_{k}$-type terms [§C Chernoff for backbone pairs;
cross block–backbone pairs per label $\le q\cdot2\ell_k$], totalling
$o(\ell_k^2)$ since $q4^k\to0$ and $64q^24^k\to0$; hence
$\Phi_k(J_c)/\Phi_{k+1}(J_c)\to16$.
Labels in $F_{k+1}\cap J_c$ are backbone points ($\asymp q\ell_k$ of them),
each with $r_{F_k}(z)\le n_k\le2\ell_k(1+o(1))$, contributing
$\le4q\ell_k^2=o(\Phi_k(J_c))$. So the main term (labels outside
$F_{k+1}$) alone has ratio $\to16>L$ for any fixed $L<4$ (indeed any
$L<16$). A fortiori the loss is at least the inverse ratio $4$ on average,
and $\Phi_T(J)\ne0$ for gaps $J$ of $F_T$ (block–block pairs have midpoints
in middle gaps), so even the tight loss gives no contradiction: weighted
average growth per level **is** the pigeonhole growth. ∎

### 5.2 (c-int) Internal pair-weighted occupancy — REFUTED (first-step jump)

**Statement (attempted).** $\Phi_k^{\mathrm{int}}(J):=\#\{(x,y)\in(F_k\cap J)^2:
x\ne y\}$ satisfies a per-level multiplicative bound with loss $L$
(plus error terms vanishing relative to $\Phi_k^{\mathrm{int}}$ when
$\Phi_T^{\mathrm{int}}(J)=0$), with $L<4$ hoped for.

**Refutation [Proved here].** Hybrid (Phase 1), $J$ a middle subgap of
$F_h$ between consecutive backbone points: $|J|\asymp(\log N)/q$ (maximal
backbone gap; existence by spacing of Bernoulli($q$) points [Quoted §C-type
spacing]). $\Phi_0^{\mathrm{int}}(J)=|J|(|J|-1)\asymp(\log N)^2/q^2$ since
$F_0=[N]$; $\Phi_1^{\mathrm{int}}(J)\asymp(q|J|)^2\asymp(\log N)^2$ (backbone
only in $J$ at level 1, blocks outside $J$); ratio $\asymp1/q^2=\lambda$.
For levels $1\le k<h$, $\Phi_k^{\mathrm{int}}(J)$ is backbone-only (same $R$,
$I_k$ shrinks by $B_{\rm wid}$/step, negligible), ratio $\asymp1$.
Geometric-mean loss over $T=h$ levels:
$\lambda^{1/h}=\exp(\log\lambda/h)\to\exp(4\log3)=81$ (shrink-3);
shrink-4 variant: $\lambda^{1/h_4}\to4^4=256$ [Numerical Exp C,
`results/numerics.json: expC_scaled_formulas` — pure arithmetic from
$h=\lfloor\log\lambda/(4\log3)\rfloor$, $\log\lambda/h\to4\log3$].
Hence any internal weighted lemma with per-level loss $<81$ (resp. $<256$)
and relative error $o(1)$ is false. The level-0 jump is unavoidable:
$F_0=[N]$ is full, $F_1$ is $q$-sparse in $J$; internal pairs see the full
density drop $1/q^2$, while external representations $r_{F_0}(z)\asymp N$
that might have offset it are excluded by internalisation. (External form
keeps them but then $\Phi_T\ne0$, §5.1.) ∎

**Verdict (c): both natural weighted forms refuted by hybrid saturation.**
The audit's missing ingredient cannot exist in the hoped form: average
weighted occupancy grows at exactly the ratio rate ($4^T$ external,
$\lambda$ at the first internal step), so weighting by representations
does not beat the $A/4$-per-level loss of the unweighted net lemma — it
replaces an $\mathrm{poly}(A)$ loss by a ratio-tight loss that is already
tight against pigeonhole. (Ordinary max occupancy in the hybrid is in fact
$\ll(A+1)^T$ — middle subgaps have $|F_0\cap J|\asymp(\log N)/q$ — so the
unweighted net bound is loose for the hybrid for a different reason:
backbone reuse. Weighted or not, middle gaps do not contradict anything;
the contradiction must come from $W$/density, §4/§6.)

---

## 6. Best candidate synthesis: Lemma M′_cap with multiscale extraction attempt

### 6.1 Proof skeleton for M′_cap (F₀=[N]), exact losses

Assume $F_0=[N]$, ratios in $[1/4,1/2]$, $a_i\le A$, $t\le t_R$.
Goal: $F_t\notin\mathcal G$ (then §4.2 accounting gives $T\le t_R$
[Conditional ML2]).

*Step 1 (span).* S2.1: $\mathrm{span}(F_t)\ge N-2(A+1)^t=N(1-o(1))$
(loss: $(A+1)^t=\exp(O((\log\lambda)^2))$ points per tail).

*Step 2 (dyadic trim of $F_t$).* $\mu=4n_t/L_t\asymp4\cdot[2^{-t},4^{-t}]$.
Remove dyadic intervals of density $>4\mu$; total removed span
$\le n_t/(4\mu)=L_t/16$. Core $C_t$ remains, dyadic density $\le4\mu$,
$M_{C_t}\le C\mu L_t$ (S5). Two cases:

*Step 2a (core large on a long interval).* If some block-free interval
$J$ ($|J|\ge L_t/16$, say) has $|C_t\cap J|\ge\mu|J|/2$ and $C_t\cap J$ has
random-like max-representation $M\le C'\mu^2|J|\log\lambda$ (ML4a), then S4
at step $t-1$ (source $F_{t-1}\supseteq$ spread component from previous
trim — induction hypothesis needed, ML4b) forces
$|F_t\cap J|\ge c|J|/(A\log\lambda)$, so
$n_t\ge cN/(A\log\lambda)$; with $n_t\le N2^{-t}$ this gives
$t\le\log_2(A\log\lambda)+O(1)=O(\log\log N)$ directly — stronger than
needed, contradiction at $t=t_R$ (where $n_t\le N/(16A^4)$).

*Step 2b (core periodic).* If $M_{C_t}\gg\mu^2|J|$, extraction (ML4)
should yield a periodic subcomponent: $C_t\cap J$ largely contained in
$\le\mathrm{poly}(A)$ residue classes mod $s$ with $s\le\mathrm{poly}(A)$,
or an AP subcomponent of density $\ge1/\mathrm{poly}(A)$ in its lattice.
Then S3 applied at step $t-1$ (largest non-main mod-$2s$ class in
$F_{t-1}$, using span counting as in §4.3(ii) with $\mathrm{poly}(A)$
losses from ML4) gives $a_{t-1}\gg A$ unless $n_{t-1}\le\mathrm{poly}(A)\cdot
(\text{class positions})$ — contradiction at $t_R$ scale as in §4.3(ii)
provided ML4 losses are $\mathrm{poly}(A)$, not $A^{68}$.

*Step 2c (core small everywhere).* Then dense removed intervals cover
$\ge n_t/2$ points in span $\le L_t/16$; gaps between them (block-free
intervals) total length $\ge15L_t/16$ but core points there are $<n_t/2$.
Either some gap is long ($\ge L_t/16$) — back to Step 2a with $J=$ that gap
applied at step $t-1$... wait the spread component needed in 2a is in the
*source* $F_{t-1}$, not in $F_t$; the induction must carry the spread
component forward: density floor $|F_t\cap J|\ge c|J|/A$ (Step 2a output)
is a *count* floor, not spreadness of $F_t\cap J$. Spreadness of the next
layer is obtained by re-trimming $F_t$ (Step 2 at level $t$): if
$F_t\cap J$ is concentrated in a subinterval $J'\subsetneq J$,
$|J'|\le|J|/2$, then $F_t$'s span in $J$ shrinks — iterate trim at finer
scales (multiscale): either at some scale a spread component with
$\mu\ge c/A^2$ (say) appears over an interval of length $\ge N^{1/2}$
(then Step 2a counting at that scale gives $n_t\ge cN^{1/2}/A^2$, still
$\gg N/A^8$ at $t_R$ — contradiction), or every scale is concentrated,
in which case $F_t$ is covered by intervals of total span
$\le N/\mathrm{poly}(A)$ at the finest scale, contradicting Step 1 span
via S2.2 with $K\le\mathrm{poly}(A)$ blocks (each gap $\le(A+1)^t$ points
of $[N]$, total $\le\mathrm{poly}(A)(A+1)^{t_R}=o(N)$). The quantitative
induction (scales from $N$ down to $\mathrm{poly}(A)$, $\approx\log\lambda$
scales, losses $\mathrm{poly}(A)$ per scale) is **not completed here**:
the per-scale dichotomy "spread with $M\lesssim\mu^2L$ vs periodic with
S3 obstruction" is ML4, and the constants interact with the
$\log\lambda$ scales. This is the exact missing step (ML3/ML4 merged).

*Step 3 (low-D branch).* If $D^*(F_t)\le D_0$, Phase 4 [Conditional ML2]
gives $W\ge5N/16$ directly, no trim needed. Note Step 2's trim is one
attempt to prove the non-low-D branch cannot be in $\mathcal G$; the
$D^*$-native formulation (§4.2) avoids naming the trim: non-gap is
*defined* by static bounds, and Step 2 must show gap sets (high energy,
popular sum $\ge n/A^2$) yield either a spread component (2a) or a periodic
component (2b) in $F_{t-1}$ or $F_t$ with $\mathrm{poly}(A)$ losses.

**Exact losses summary:** net $(A+1)^t$ per gap (Step 1, $\exp(O((\log\lambda)^2))$
total at $t_R$, $o(N)$); dyadic trim span $L/16$ (Step 2, factor 16 from
threshold $4\mu$); S5 maxrep $C\mu L$ ($C\le64$, sharp for AP);
S4 floor $|Y\cap J|\ge c|J|/A$ requires ML4a $M\lesssim\mu^2L\log\lambda$
(loss $\log\lambda$); S3 residue class $\ge n_{t-1}/(2s\cdot\mathrm{poly})$
(Step 2b, needs ML4 losses $\mathrm{poly}(A)$). Phase 4 low-D loss:
$\log\Lambda\le d\log L+t((d{+}1)\log2+\log A)=O((\log\lambda)^2)$ at
$t_R$ with $d=O(\log\lambda)$ ($D^*\le D_0$, $g_0=1$), $c_0=5/8$,
$W\ge(5/8)(N-\Lambda)_+\ge5N/16$ for large $N$ [Quoted Phase 4 §5].

### 6.2 Hybrid variants tested against M′ (quantitative)

Phase-1 family (literal) and variants; $i\le h$ operative range.

| Variant | (a-hull) | (a-dyadic) size | (b-stat) | (b-dyn) M′_cap | (c-ext) | (c-int) | Termination mechanism |
|---|---|---|---|---|---|---|---|
| Phase-1 (2 blocks, $q=\lambda^{-1/2}$, shrink 3) | refuted §3.1 | refuted (size $\lambda^{-1/4}$) | n/a (family $W=\Theta(N)$) | **holds** ($W\gtrsim\frac32N$ backbone) | ratio→3 | geom. loss 81 | backbone floor T1: $T\le3\log_2\lambda+O(1)$ [Phase 5] |
| V1: 3 blocks | refuted (same τ count) | refuted (core fraction $\to0$) | holds for family | **holds** ($W$ backbone) | ratio→3 | 81 | same T1 |
| V2: blocks chopped to $A^2\lambda^2$ pieces (decomposition only; family unchanged) | refuted | refuted | — | **holds** | — | — | Lemma M cap irrelevance (§1) |
| V2′: genuine small blocks length $\Lambda=A^2\lambda$, $K\asymp N/(3^i\Lambda)$ blocks | — | — | — | holds vacuously: $\alpha$ fails (T3 transversal $K/2\gg A$ for periodic placement [Phase 5 T3, proved for stated design]; random placement = ML4 sketch) | — | — | $\alpha$ obstruction |
| V3: $q_i=q3^{-i/2}$ schedule | refuted | core fraction $q_i3^i=\lambda^{-1/2}3^{i/2}\le\lambda^{-3/8}$ | — | **holds**: T1(b) floor $q_i\ge1/(33A)$ caps $i\lesssim\frac52\log_3\lambda$; hitting proof needs $2B+8t_i^2$, $t_i\asymp\lambda/q_i$ exceeds $A$ at $3^i\asymp\lambda^{5/2}$ | ratio→3 | — | density floor |
| V4: shrink 4, $q$ fixed | refuted | refuted | — | **holds** ($W$ backbone $\Theta(N)$) | **saturates loss 16 on centre interval (§5.1); average loss = ratio 4** | geom. loss 256 | blocks $<$ backbone at $4^i\asymp\sqrt\lambda$ |

No variant reaches $\mathcal G$ cheaply; V3/V4 show the two failure modes
for attempts to extend the hybrid (density floor; ratio saturation) and
both cap at $O(\log\log N)$ with explicit constants ($T\le3\log_2\lambda+O(1)$
necessity for random-backbone mechanisms, Phase 5 T1(c) [Proved modulo
quoted §C]).

---

## 7. Implication to $T=O(\log\log N)$: exact accounting (Task 4)

### 7.1 Conditional theorem [Proved here, conditional on ML2 + M′_cap]

**Theorem (conditional).** Assume (i) W1–W3 [proved, Phase 2];
(ii) general-measure Chang dimension bound
$d\le C_{Ch}\rho^{-2}\log(2+MP_2)$ for $p^*$-spectrum [ML2, quoted
Phase 4 §4.1, unverified]; (iii) Lemma M′_cap (§4.2) for $F_0=[N]$.
Let $F_0=[N]$, $n_{i+1}/n_i\in[1/4,1/2]$, $a_i\le A=C\lambda^3$.
Then there is no cheap step at $t_R=\lceil4\log_2(2A)\rceil$; i.e. any
such chain has $T\le t_R=12\log_2\lambda+O(1)=O(\log\log N)$ steps
(prefixes; terminal cost not included, §7.3).

*Proof.* Suppose the chain reaches $F_{t_R}$ with $a_i\le A$ for $i<t_R$
and $a_{t_R}\le A$ (a cheap step from $F_{t_R}$ exists).
By M′_cap, $F_{t_R}\notin\mathcal G$:
- If $D^*(F_{t_R})\le D_0$: Phase 4 low-D theorem [Conditional ML2]:
  $W(F_{t_R})\ge(5/8)(N-L^d\sum_{k\le t_R}(2^dA)^k)_+$ with
  $d=O(D_0^2(t_R+\log g_0))$, $g_0=1$, $\log\Lambda=O((\log\lambda)^2)$,
  hence $W\ge5N/16>N/(8A^2)$ for large $N$.
- Else $\max(n^2/R,D^{*2})>N/(8A^2)$ by $\mathcal G$-definition, and
  $W\ge\max(n^2/R,D^{*2})$ by S1, so $W>N/(8A^2)$.
But (W2) ceiling (0.1): $W(F_{t_R})\le4A^2n_{t_R+1}\le N/(8A^2)$.
Contradiction. Hence $T\le t_R$. $t_R\le4\log_2(2C\lambda^3)+1
=12\log_2\lambda+4\log_2(2C)+1=O(\log\log N)$. ∎

### 7.2 Why this is not unconditional, and restriction to dense hull

- ML2 (Chang for arbitrary densities $p^*$ with $\log(MP_2)$ form) is
  quoted in Phase 4 and explicitly flagged unverified there; a
  $\log(1/\min\mathrm{atom})$ version is useless ($p^*$ may have
  exponentially tiny atoms — no lower bound proved).
- M′_cap is proved here only for pure families (§4.3 (i)–(iii));
  general gap exclusion is ML3/ML4.
- Density/span arguments use $F_0=[N]$ ($g_0=1$, span counting
  $|F_0\cap J|\le|J|$). Phase 4 low-D branch alone allows
  $\log g_0=O(\log\lambda)$; M′_cap exclusion §4.3(i)(ii) uses
  $F_{t-1}\subseteq[1,N]$ span $\le N$ (true for any $F_0\subseteq[1,N]$
  with span $N$, but the class-position bound $N/s$ becomes
  $\mathrm{span}/s$ and $n_t^2/\mathrm{span}\gg A$ can fail for sparse
  towers with $\mathrm{span}\gg N$). **Scope: $F_0=[N]$ (and, for the
  low-D branch only, dense-hull $\log g_0=O(\log\lambda)$). Arbitrary
  sparse $F_0$ is not covered; no counterexample there is claimed either.**

### 7.3 Terminal cost honesty

$T\le t_R$ bounds *prefixes* with $a_i\le A$. A completed chain must pay
$a_{T-1}^{\mathrm{term}}=n_{T-1}$, which at $T\asymp t_R$ is
$\asymp N/\mathrm{poly}(A)\gg A$. M′ therefore does **not** give a
completed cheap chain, no $g(m)=O((\log m)^4)$ subsequence, and no
improvement of the 1/13 bound. Conversely, failure of M′ (a chain reaching
$\mathcal G$ at $t_R$ cheaply) would not by itself complete a chain either.

---

## 8. Exact missing steps and verdicts

- **ML1 (IMDL) — interval minimiser density:** $P_2(p_I^*)\le K/m$ on
  $[0,m-1]$, equivalently $D^*(I_m)=O(1)$. Needed only to make (b-stat)
  refutation unconditional (§4.1). Evidence: Exp A numerics
  ($D_{\mathrm{cand}}\le3.1$ at $m=256$), Phase 5 $D_{\mathrm{cand}}\approx3.4$,
  continuous-limit heuristic. Elementary bounds give only
  $P_2\le m^{-1/3}$ (via $E\ge P_2^3$ from $\max p\ge P_2$... $E\ge\mu^2P_2\ge P_2^3$)
  — insufficient; stability of the interval energy minimiser is the content.
- **ML2 (Chang, general measure):** dissociated dimension
  $d\le C_{Ch}\rho^{-2}\log(2+MP_2)$ for arbitrary probability densities
  $p^*$ on $\mathbb Z_M$. Quoted Phase 4 §4.1, unverified there. Needed for
  low-D retention (§7.1(i)).
- **ML3 (gap structure/stability):** classify $F\in\mathcal G$
  ($n^2/R\le N/(8A^2)$, $D^{*2}\le N/(8A^2)$, $D^*>D_0$, span $\asymp N$,
  $n\ge N/4^{t_R}$) as (approximately) AP/periodic or block-concentrated
  with $\mathrm{poly}(A)$ losses, sufficiently stable that S2/S3/T1 apply.
  Needed for M′_cap in general (§4.3, §6.1 Steps 2a–2c). Existing
  extraction loses $A^{68}$ (audit §H.1) — vacuous at scale $A$.
- **ML4 (spread extraction):** dyadic core either has random-like
  $M\lesssim\mu^2L\log\lambda$ (ML4a) or a periodic subcomponent with
  $\mathrm{poly}(A)$ parameters (ML4b), stably under one chain step.
  Needed for (a-dyadic) completion (§3.2, §6.1). S5 shows dyadic density
  alone gives only $M\lesssim\mu L$ (AP-saturated).

**Final verdict.** Lemma M is dead (§1, both clauses, cap unused).
Its purpose survives only as **Lemma M′_cap** (§4.2): the statement that
cheap $[N]$-chains cannot reach the capacity gap regime $\mathcal G$ at
$t_R$. M′_cap is **proved for pure interval/AP/random-backbone families**
(net-span counting, mod-$2s$ residue pigeonhole, T1 density floor —
§4.3), **holds for the Phase-1 hybrid and variants V1–V4** (§6.2, with
termination in fact at $T\le3\log_2\lambda+O(1)$ for those mechanisms),
and in general is **open**, equivalent in difficulty to ML3/ML4 (plus ML2
for the low-D branch). (a-hull) and (c) in their natural forms are
**refuted by hybrid saturation** (§3.1, §5); (b-stat) is **refuted modulo
IMDL** (§4.1). Conditional on ML2+M′_cap, $T=O(\log\log N)$ for
$[N]$-prefixes with the exact accounting of §7.1; unconditionally,
AUD-08 remains open and no tested construction beats $O(\log\log N)$.

---

## Appendix A. Numerics summary [Numerical / heuristic only]

Scripts: `scripts/run_numerics.py` (Exp A/B/C, self-test passed: convolution
vs brute force err $<10^{-9}$), `scripts/run_candidate_scaling.py` (Exp B2),
`scripts/check_interval_psi.py` (uniform interval $\psi$).
All float (SLSQP/FFT), seeds fixed in code. $W$ brackets from candidate
$\psi$ are float-tight ($\psi_{\min,\mathrm{cand}}\approx1$), **not**
exact-rational certified (Phase 2 rounding method exists, not repeated).
$D_{\mathrm{cand}}$ is a candidate value, not certified $D^*$.

Exp A ($I_m$ vs $I_m\cup\{3m\}$): table in §4.1. $W_{\mathrm{lo}}$ from
uniform/candidate: interval $W/n\to1.74$; $F_m$ $W/n\approx2.2$–$2.4$ bounded.

Exp B (hybrid toy $N=1024,q=0.12,\ell=170$): base $n=432$,
$D_{\mathrm{cand}}=8.98$, $W_{\mathrm{lo}}/n=3.71$; +endpoint point $n=433$,
$D_{\mathrm{cand}}=9.01$, $W_{\mathrm{lo}}/n=3.72$ — no $D$-jump at toy scale
(crossover $N^{1/3}\gg q^{-1}$ not reached; see §4.3 Jump 2).

Exp B2 (backbone candidate scaling): $\psi_R(T)=0.65,0.70,0.71<1$;
optimal $b^*\approx0.14N^{-1/3}$; $D_{\mathrm{cand}}$ increase $\le2\%$ at
accessible scales (dilution by $P_2^R$). Heuristic support for asymptotic
$\psi$-deficit mechanism only.

Exp C (scaled formulas, $\lambda=10^4,10^8,10^{16},10^{32}$ in
`results/numerics.json`): $i_\tau/h_3\to\infty$ (trim (a-hull) reaches
$qN$ only at $i\asymp\lambda/\log\lambda$); geometric-mean internal losses
$\to81$ (shrink-3) / $256$ (shrink-4) [pure arithmetic:
$\exp(\log\lambda/h)$, $h=\log\lambda/(4\log3)$ resp. $4\log4$].

## Appendix B. Evidence paths

- This file: `LEMMA-M2.md` (unique proof record for §§3–7 here).
- `scripts/run_numerics.py`, `scripts/run_candidate_scaling.py`,
  `scripts/check_interval_psi.py` (unique scripts, deterministic seeds).
- `results/numerics.json`, `results/candidate_scaling.json`
  (deterministic regenerations via § commands in records below).
- Records: `records/2026-12-15-track3-lemmaM2-01.md` (post-mortem + (a)/(c)),
  `-02.md` (static (b) + numerics), `-03.md` (M′_cap + T implication).
  SHA-256 in `SHA256SUMS.txt` (generated from final bytes, this file excluded
  from its own sum list as in sibling tracks).
