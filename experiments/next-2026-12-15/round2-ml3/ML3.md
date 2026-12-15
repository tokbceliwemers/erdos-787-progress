# Round 2 Track R2-C (2026-12-15): ML3 — gap-structure / stability lemma for Lemma M′_cap

- **Track / scope:** `experiments/next-2026-12-15/round2-ml3/` only.
  Paper mathematics + light numerics (labelled heuristic where float).
  **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`, `CURRENT_STATUS.md`;
  `track3-lemmaM-successor/LEMMA-M2.md` (M′_cap, 𝒢, ML1–ML4, S1–S5);
  overnight `STATUS.md` §8; `phase4-fourier/FOURIER.md` (D*, W≥n²/R);
  `phase2-capacity/CAPACITY.md` (W1–W3, ψ over ambient group);
  `track4-lowD-close/LOWD-CLOSE.md` (D_low clarification, Theorem R,
  general-measure Chang proved on paper by Track 1/4);
  `track2-intermediate-D/INTERMEDIATE-D.md` (gap class ℋ_gap, G1–G5);
  audit `STATUS.md` §H.3 (net lemma).
- **Labels:** [Proved here] complete paper argument below.
  [Quoted] sibling-track proved result used verbatim (named).
  [Conditional X] stands only under named hypothesis X.
  [Numerical] finite computation in `scripts/`, `results/`.
  [Heuristic] scaling estimate, not a proof.

## Verdict summary

| Object | Verdict |
|---|---|
| ML3-min (weakest statement closing retention given Track 4 + W2) | **Stated exactly** (§1). Equivalent to retention (R) modulo Track 4 low-D theorem. **Open** in general. |
| Metric gap structure alone (net max-gap + span) ⇒ ML3 | **Refuted as a proof route** [Conditional ML1′]: AP+midpoint is an abstract 𝒢 set satisfying every metric conclusion (§2.4, numerics §6). Metric clusters do not bound D_low (allocation defect, LC4). |
| Naive dense-cluster dichotomy (dense cluster ⇒ W large at t_R) | **Quantitatively false at t_R** [Proved here §2.3]: max cluster size ≤n_{t_R}≤N/(16A⁴)≪N/(8A²)=thr, so W≥maxⱼnⱼ can never fire. Sparse *spanning* subsets (backbone) are the operative W clause. |
| Per-residue capacity lemma (Cap-PR) | **[Proved here §3]** — new. Any target whose residue profile at some modulus s gives B_s(Y,A)<2\|Y\| cannot be reached by a cheap step with ratio ≤1/2 from a source in [1,N]. Excludes full periodic, periodic blocks, and AP+point (one step, per-residue form) under explicit size conditions. |
| ML3 for periodic-with-exceptions / AP / interval+few-points targets | **[Proved here §3 + Quoted Track 3 §4.3(i)]** modulo explicit inequalities (n≫sA etc., crossover at λ≳10²–10⁴ in analytic table). |
| ML3-min for Phase-1 hybrid family | **Holds** [Quoted Phase 2 §6.2/Track 2 §2 backbone estimate + Numerical §5]: sparse spanning backbone gives W≳(3/2)N; dense blocks contribute decaying W. Toy numerics confirm scaling. |
| Counterexample reaching 𝒢 cheaply at t_R | **None found.** AP+point / periodic candidates blocked by Cap-PR; interval+few blocked by net; hybrid extension blocked by backbone floor + ratios. Small-N exact-α cases labelled (ratio premises fail; literal 𝒢 impossible at feasible N since thr<1). Retention (R) **not refuted**. |
| General ML3-min | **OPEN with exact gap ML3-extract′ (§4):** 𝒢 + metric ⇒ ∃ modulus s with B_s(F,A)<2n (residue concentration), under W≤thr and D_low>D₀. This is ML4 in residue form. Per-class Cap may need a combined-class strengthening at the borderline B_s≈2n (two-AP test, §4.3). |

Nothing here improves the unrestricted 1/13 bound. No completed cheap
chain is constructed (terminal cost unpaid, §7).

---

## 0. Notation, D_low, gap regime, quoted inputs

Chains $F_0,\dots$, $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$,
$n_i=|F_i|$, $N=n_0$, $F_0=[N]$, $\lambda=\log(2N)$, $A=C\lambda^3$
($C>0$ fixed regime constant), $a_i=\alpha(G(F_i,F_{i+1}))$,
ratios $n_i/4\le n_{i+1}\le n_i/2$ where stated, $t_R=\lceil4\log_2(2A)\rceil$,
$\mathrm{thr}=N/(8A^2)$. Hulls nest in $[1,N]$ (midpoints in hull).
$r_S(z)$ unordered distinct-pair representations; $R(F)=\max_s\#\{(x,y)\in F^2:x+y=s\}$
(ordered); $E(p)=\sum_s(p*p)(s)^2$, $W(F)=1/\min_pE(p)$,
$D(p)=P_2(p)/E(p)$, $P_2=\sum p^2$.

**D_low (Track 4 clarification) [Quoted LOWD-CLOSE §5.1].**
Phase 4's $D^*$ is $D(p^*)$ at *a* minimiser of $E$, not $\min_pD(p)$.
Since argmin is nonempty compact and $P_2$ continuous,
$$D_{\mathrm{low}}(F):=\min\{D(p):p\text{ minimises }E\text{ on }F\}$$
is attained and depends only on $F$. Track 4's low-$D$ theorem
hypothesis is $D_{\mathrm{low}}(F_t)\le D_0$. Throughout, $D^*$ in 𝒢
means $D_{\mathrm{low}}$ (weakest choice: if retention holds for
$D_{\mathrm{low}}$ it holds a fortiori via any minimiser, since
$W\ge D(p)^2$ for *every* minimiser $p$, see S1).

**S1 static bounds [Quoted Track 3 §0, proved there].**
For nonempty $F\subseteq\mathbb Z$, $n=|F|$:
$$n/R(F)\le D_{\mathrm{low}}(F)\le n,\qquad
W(F)\ge\max\{n,\;n^2/R(F),\;D_{\mathrm{low}}(F)^2\}.$$
($W\ge D_{\mathrm{low}}^2$: at a $D_{\mathrm{low}}$-attaining minimiser,
$P_2\le\sqrt{E}$ [Phase 2 (2)] gives $D\le E^{-1/2}=\sqrt W$.)

**Gap regime 𝒢 [Track 3 §4.2, with D_low substitution].**
$F$ (at scale $N,A$) is in 𝒢 iff
$$\max\{n^2/R(F),\;D_{\mathrm{low}}(F)^2\}\le\mathrm{thr}
\quad\text{and}\quad D_{\mathrm{low}}(F)>D_0,$$
$D_0$ a fixed absolute constant (any fixed $D_0\ge1$ works in Track 4
for large $N$; we keep it symbolic). Note $W(F)\le\mathrm{thr}$ is
*not* part of 𝒢's definition: 𝒢 is failure of both static bounds
plus failure of low-$D$ hypothesis. A set in 𝒢 could still have
$W>\mathrm{thr}$ by a subset argument (monotonicity) — this gap
between 𝒢 and "$W\le\mathrm{thr}$" is exactly why ML3-min (§1) is
weaker than Track 3's M′_cap.

**W2 ceiling [Quoted Phase 2].** If $\alpha(G(X,Y))\le A$, $Y\ne\varnothing$:
$W(X)\le4A^2|Y|$. Hence a cheap step from $F_{t_R}$ gives
$$W(F_{t_R})\le4A^2n_{t_R+1}\le4A^2\cdot N/2^{t_R+1}\le N/(8A^2)=\mathrm{thr},
\tag{0.1}$$
since $2^{t_R}\ge(2A)^4$. Retention $W(F_{t_R})>\mathrm{thr}$ therefore
forbids a further cheap step: $T\le t_R=O(\log\log N)$ for prefixes.

**Low-D theorem [Quoted Track 4 Theorem R; conditional on W1–W3
(paper) + general Chang (paper, Track 1/4, $C_{Ch}=2$)].
Assume $D_{\mathrm{low}}(F_t)\le D_0$ (fixed), $n_t\ge N/4^t$, and the
explicit loss inequality $(\star)$ of LOWD-CLOSE §5.4 with
$g_0=R_0/N$; for $F_0=[N]$, $g_0=1$, $(\star)$ holds at $t=t_R$ for
all large $N$ (fixed $D_0,C$). Then
$$W(F_t)\ge\tfrac58(N-\Lambda)_+\ge 5N/16>\mathrm{thr},
\qquad \log\Lambda=O((\log\lambda)^2)\ll\lambda.$$
*Update to Track 3 accounting:* ML2 (general-measure Chang) is no
longer a quoted-unverified input; it is proved on paper in Track 1
Theorem A / Track 4 §3 (Bernstein ingredient Lean-checked frozen;
general-$p$ statement paper, not yet Lean). The remaining named
inputs for retention are W1–W3 (paper-proved, Phase 2) and ML3-min.

---

## 1. Task 1 — ML3 stated precisely; the minimal sufficient form

### 1.1 Hierarchy

**(R) Retention.** For every chain $F_0=[N]$, ratios in $[1/4,1/2]$,
$a_i\le A$ for $i<t_R$: $W(F_{t_R})>\mathrm{thr}$.

**(ML3-min) [weakest sufficient given Track 4 + W2].**
There is a fixed absolute $D_0\ge1$ such that for all large $N$,
every chain as in (R) reaching $F_{t_R}$ with
$D_{\mathrm{low}}(F_{t_R})>D_0$ satisfies $W(F_{t_R})>\mathrm{thr}$.

**(ML3-cap) [Track 3 M′_cap].** $F_{t_R}\notin\mathcal G$ for every
such chain (with the same $D_0$).

**(ML3-Dpoly) [strong form, prompted paraphrase].**
$D_{\mathrm{low}}(F_t)\le\mathrm{poly}(A)$ for all $t\le t_R$ along
cheap chains. **Not sufficient alone and not true as stated**
(§1.3): $D_{\mathrm{low}}\le A^k$ gives only $W\ge D^2$ uselessly
small and Fourier loss $\log\Lambda\gtrsim D^2\log\lambda\gg\lambda$;
and $D_{\mathrm{low}}$ can jump $\gg\mathrm{poly}(A)$ in one cheap
step while $W$ stays $\Theta(N)$ (Track 3 §4.3 Jump 2, heuristic
ψ-deficit; toy-inconclusive at accessible scales). The prompt's
disjunction "poly-controlled OR $W$ large" is exactly ML3-min with
the first disjunct replaced by $D_{\mathrm{low}}\le D_0$ + Track 4.

**(ML3-stab) [induction form].** ML3-min at every $t\le t_R$
(with $\mathrm{thr}_t=4A^2N2^{-(t+1)}$, the W2 ceiling at $t$).
Not needed for retention (§1.2 uses only $t_R$); a proof by
induction on $t$ may need it. Cap-PR (§3) needs only the step
$t_R-1\to t_R$ — no stability needed for the residue clause.

### 1.2 ML3-min ⇔ (R) modulo Track 4 [Proved here]

*Proof.* (ML3-min ⇒ R): at $t_R$, either $D_{\mathrm{low}}\le D_0$
(Track 4 ⇒ $W\ge5N/16>\mathrm{thr}$) or $D_{\mathrm{low}}>D_0$
(ML3-min ⇒ $W>\mathrm{thr}$). (R ⇒ ML3-min): trivial (ML3-min is
(R) restricted to $D_{\mathrm{low}}>D_0$). ∎

(ML3-cap ⇒ ML3-min): if $D_{\mathrm{low}}>D_0$ and $F_{t_R}\notin\mathcal G$,
then $\max(n^2/R,D_{\mathrm{low}}^2)>\mathrm{thr}$, and S1 gives
$W\ge\max(\cdot)>\mathrm{thr}$. ∎ Converse (ML3-min ⇒ ML3-cap) is
*not* proved and is a priori false as a logical implication:
ML3-min allows $F_{t_R}\in\mathcal G$ with $W>\mathrm{thr}$ via
subset monotonicity (LC2/SparseCl, §2). Whether such reachable
examples exist is part of ML3-extract′ (§4); logically ML3-cap is
the stronger, static-bounds-only route (Track 3), ML3-min the
weakest form closing the argument. **All subsequent work targets
ML3-min; Cap-PR and net arguments in fact prove the stronger
unreachability for the subclasses they cover.**

*Quantifier note.* $D_0$ may be taken larger (any fixed absolute)
at the cost of a larger $N_0(D_0,C)$ in $(\star)$; ML3-min becomes
easier as $D_0$ grows. We do not optimise $D_0$. $t_R$ only:
retention needs no statement at $t<t_R$.

### 1.3 Why Dpoly fails as a standalone [Heuristic, Track 3 §4.3]

Adding one endpoint point $T$ to a hybrid target $Y$ cannot increase
$\alpha$ (edges only added) and changes ratios negligibly. The
uniform-backbone candidate has $\psi_R(T)\approx0.65$–$0.71<1$
[Numerical Exp B2, Track 3], forcing singleton mass
$b^*\asymp N^{-1/3}$ by the deficit equation
$b^3+2bP_2^R\approx(1-\psi_R(T))E^R$ [Heuristic], hence
$D_{\mathrm{low}}\to\infty$ like $N^{1/3}$ (crossover
$N^{1/3}\gg q^{-1}$ at $\lambda\gtrsim81$, numerically inaccessible)
while $W=\Theta(N)$. So $D_{\mathrm{low}}$ alone can jump
$\gg A^3$ cheaply; danger is $\mathcal G$ ($W$ small
*simultaneously*), not large $D$ alone. ML3-min's disjunction is
therefore essential, and any proof must use $W\le\mathrm{thr}$
(or its contrapositive) — pure $D$-growth control is false.

---

## 2. Task 2a — Metric gap structure: what the net lemma gives, and its limits

### 2.1 Net lemma, max-gap, span [Proved here; audit §H.3 / Track 3 S2]

**One-step.** If $J$ is an interval with $J\cap F_{i+1}=\varnothing$
then $F_i\cap J$ is independent in $G_i$ (distinct-pair midpoints
lie in $J$, hence $\notin F_{i+1}$), so $|F_i\cap J|\le a_i\le A$.
In particular each gap of $F_{i+1}$ (between consecutive points,
and tails) contains $\le A$ points of $F_i$.

**Iterated.** For $J\cap F_t=\varnothing$, $m_k=|F_k\cap J|$ satisfies
$m_k\le(A+1)m_{k+1}+A$ (partition $J$ by $F_{k+1}\cap J$ into
$\le m_{k+1}+1$ gaps, each $\le A$ points of $F_k$, plus $\le m_{k+1}$
coinciding points), so with $m_t=0$:
$$|F_0\cap J|\le(A+1)^t-1\qquad(a_i\le A,\ i<t). \tag{2.1}$$
For $F_0=[N]$: every consecutive gap of $F_t$ has length
$\le(A+1)^t-1$, tails $\min F_t-1$, $N-\max F_t$ likewise, and
$$\mathrm{span}(F_t)\ge N-2(A+1)^t,\qquad
\max\mathrm{gap}(F_t)\le(A+1)^t=:G_t. \tag{2.2}$$
At $t\le t_R$, $\log G_t\le t_R\log(A+1)=O((\log\lambda)^2)\ll\lambda$,
so $\mathrm{span}=N(1-o(1))$ and $G_t=N^{o(1)}$, $G_t\gg\mathrm{poly}(\lambda)$
for large $\lambda$ (crossover $\lambda\sim10^2$ where $G_{t_R}\gtrsim N$,
vacuous; cf. analytic table §6).

### 2.2 Γ-clusters and elementary bounds [Proved here]

Fix $\Gamma\ge0$. **Γ-clusters** of $F$: partition sorted points at
gaps $>\Gamma$; clusters $C_1,\dots,C_k$ with sizes $n_j$, spans
$S_j$ (grid points), densities $\delta_j=n_j/S_j$. Inter-cluster
gaps lie in $(\Gamma,G_t]$ by (2.2).

**(LC-R)** $R(F)\ge\max_jR(C_j)\ge\max_j n_j^2/(2S_j+1)$.
*Proof.* Ordered pairs inside $C_j$: $n_j^2$ pairs, sums in an
interval of $2S_j+1$ values; max $\ge$ average. ∎

**(LC-W)** $W(F)\ge\max_jW(C_j)$ (monotonicity [Phase 2])
$\ge\max_j\max\{n_j,\;n_j^2/R(C_j)\}$ (S1 on $C_j$). In particular
exhibiting $p$ supported on $C_j$ with $E(p)$ small gives
$W(F)\ge1/E(p)$ since $\min_pE(p)\le E(p)$ over the larger set $F$
— the direction noted in the prompt is correct.

**(LC-Dunif)** $D_{\mathrm{unif}}(F)\le|F+F|/n\le(2k\,\mathrm{span}+k^2)/n$;
if each $C_j$ is a full interval ($S_j=n_j$), $D_{\mathrm{unif}}\le2k$.
*Proof.* $|F+F|\le\sum_{a,b}|C_a+C_b|\le\sum_{a,b}(S_a+S_b+1)
=2k\sum S_j+k^2$; $D_{\mathrm{unif}}=(1/n)/E_{\mathrm{unif}}$,
$E_{\mathrm{unif}}\ge1/|F+F|$ (Cauchy). ∎

**(SparseCl)** If $C\subseteq F$ and $1/E_{\mathrm{unif}}(C)>\mathrm{thr}$
(i.e. $\sum_sr_C(s)^2<n_C^4/\mathrm{thr}$) then $W(F)>\mathrm{thr}$.
*Proof.* Uniform-$p$ on $C$ extended by 0 is feasible on $F$ with
same $E$; LC-W. ∎ This is the operative dense/sparse dichotomy
in correct form: a cluster/subset with *small representations
relative to its span* gives large $W$; a subset with large
representations (dense) gives large $R(C)$ (LC-R), i.e. pushes
$n^2/R$ *down* into 𝒢 range — dense clusters help 𝒢's static
side, they do not exit it via $W$.

### 2.3 Quantitative failure of the naive dense-cluster clause [Proved here]

At $t=t_R$: $n_j\le n_{t_R}\le N2^{-t_R}\le N/(16A^4)$ (ratios ≤1/2),
while $\mathrm{thr}=N/(8A^2)$. Hence
$$\max_j n_j\le N/(16A^4)=\mathrm{thr}/(2A^2)\ll\mathrm{thr}.$$
So $W(F)\ge\max_jn_j$ (LC-W trivial part) **never** exceeds thr at
$t_R$, for any cluster decomposition. For a full interval cluster
of length $L_j=n_j$, uniform-$p$ gives the sharp
$W(F)\ge1/E_{\mathrm{unif}}([L_j])=3L_j^3/(2L_j^2+1)\approx\frac32L_j$
[exact interval energy, Phase 4 §5] — still $\le\frac32n_{t_R}\ll\mathrm{thr}$.
Dense interval-like clusters therefore do **not** yield retention
at $t_R$ by size; they yield $D_{\mathrm{unif}}=O(k)$ (LC-Dunif) and
large $R$ (LC-R), consistent with 𝒢. The prompt's "dense cluster
⇒ W large" is true only with $W\gtrsim$ cluster *span* for sparse
spanning clusters (LC-W via representations, $W(C)\approx\mathrm{span}(C)$
for random-like $C$), not with cluster size for dense ones.
Conversely "all clusters sparse ⇒ $D$ large but $R$ small" is also
backwards in general: sparse spanning $C$ has $R(C)\approx\delta n_C$
small, so $n_C^2/R(C)\approx n_C/\delta\approx\mathrm{span}(C)$ large
— SparseCl fires and $W$ is large (§5 hybrid backbone). The
rescue from 𝒢 via sparsity is $W$, not $D^2$ or $n^2/R$ of the
whole set (whole-set $R(F)$ is driven by the *densest* cluster,
LC-R, and can stay large while a sparse subset already forces
$W>\mathrm{thr}$). **Cluster $W$-clause must be applied to subsets,
$R$-clause to the whole set; conflating them is the trap.**

### 2.4 LC4: metric clusters do not bound D_low (allocation defect)

**Claim.** No bound $D_{\mathrm{low}}(F)\le f(\text{metric cluster data})$
exists. The obstruction is minimiser mass allocation to a
sumset/lattice-separated small component whose triple contribution
to $E$ is negligible but whose $P_2$ contribution dominates.

*Witness (abstract, [Conditional ML1′] for $D_{\mathrm{low}}\to\infty$):*
$F=\mathrm{AP}_s\cup\{x_0\}$, AP step $s$, $x_0$ the midpoint of a
central AP gap ($x_0\equiv s/2\pmod s$). Metric data: one
Γ-cluster for $\Gamma\ge s/2$, $\max\mathrm{gap}\approx s/2$,
$\mathrm{span}\approx N$, $n\approx N/s$, $D_{\mathrm{unif}}\approx1.5$.
Yet $D_{\mathrm{cand}}\approx1.07\,n^{1/3}\to\infty$
[Numerical §6: $D_{\mathrm{cand}}/n^{1/3}=1.08,1.07,1.07$ at
$n=65,129,257$; mass on $x_0$: $0.124,0.106,0.090\asymp n^{-1/3}$;
$W_{\mathrm{cand}}/n\approx2.14$ bounded]. The mechanism is
Track 3 §4.1 (interval+far point, disjoint sumsets, proved modulo
IMDL) with sum classes $\mathrm{AP}+\mathrm{AP}\subseteq s\mathbb Z$,
$\mathrm{AP}+x_0\subseteq x_0+s\mathbb Z$ disjoint, overlapping only
at $\{2x_0\}$. Balancing $b^3\approx E^*\asymp1/n$ forces
$b^*\asymp n^{-1/3}$, $P_2^*\ge b^{*2}\asymp n^{-2/3}\gg1/n$,
$D_{\mathrm{low}}\gtrsim n^{1/3}$.

*Status of the AP+point proof:* the disjoint-sum proof of
Track 3 §4.1 goes through verbatim for interval+far point
($D_{\mathrm{low}}\to\infty$ modulo IMDL/ML1). For AP+midpoint the
single overlapping sum $2x_0$ requires ML1′: *excluded-centre
energy* $\sum_{s\ne2x_0}q(s)^2\ge c/n$ for all conditional
densities $q$ on the AP (continuous-limit stability of the
interval minimiser with one sum deleted). We label AP+midpoint
$D_{\mathrm{low}}\to\infty$ **[Conditional ML1′; Numerical support]**.
The *exclusion* of AP+point by Cap-PR (§3) needs no ML1.

**Consequence.** Any proof of ML3-min using only (2.2) +
Γ-cluster sizes/gaps is impossible: AP+point at $t_R$ parameters
($s=\Theta(A^4)$, §6 analytic table: $n\approx N/s\in[N4^{-t_R},N2^{-t_R}]$,
$\max\mathrm{gap}=s/2\ll G_{t_R}$, $n^2/R\approx n\le\mathrm{thr}$,
$D_{\mathrm{low}}^2\approx n^{2/3}\le\mathrm{thr}$, $W=\Theta(n)\le\mathrm{thr}$
[heuristic fit]) satisfies all metric conclusions and lies in 𝒢
[Conditional ML1′]. ML3 must use the *transition* $F_{t-1}\to F_t$
(residue/Cap-PR), not just $F_t$'s metric profile. This refutes
the metric-only route suggested in Task 2 as literally stated,
and redirects it to residue clusters (§3–§4).

---

## 3. Per-residue capacity lemma (Cap-PR) [Proved here]

This is the main new tool of this track. It upgrades Track 3
§4.3(ii) (pure AP, $K=1$, grouped main classes) to a per-residue
bound valid for arbitrary targets, with the AP+point case handled
in one step (the sparse residue $x_0$ is bounded by $2A$, not by
its position capacity $N/s$).

### 3.1 Statement and proof

**Lemma Cap-PR.** Let $X\subseteq[1,N]$ be finite, $Y$ finite
nonempty, $s\ge1$, $A^*\ge\alpha(G(X,Y))$. For $\rho\in\mathbb Z/s\mathbb Z$
let $Y_\rho=\#\{y\in Y:y\equiv\rho\pmod s\}$, and for
$\varepsilon\in\{0,1\}$ let $C_{\rho,\varepsilon}
=\{x\in X:x\equiv\rho+\varepsilon s\pmod{2s}\}$
(two classes mod $2s$ above $\rho$). Then for each
$(\rho,\varepsilon)$:
(i) $\deg_{G[C_{\rho,\varepsilon}]}(x)\le Y_\rho$ for all $x$;
(ii) $|C_{\rho,\varepsilon}|\le A^*(Y_\rho+1)$ (if nonempty; also
true trivially if empty since $A^*\ge0$ — if $X\ne\varnothing$
then $\alpha\ge1$ so $A^*\ge1$ may be assumed when needed);
(iii) $|C_{\rho,\varepsilon}|\le N/(2s)+1$.
Consequently
$$|X|\le B_s(Y,A^*):=\sum_{\rho}2\min\bigl(N/(2s)+1,\;A^*(Y_\rho+1)\bigr)
\le\sum_\rho2\min\bigl(N/(2s)+1,\;A(Y_\rho+1)\bigr)=:B_s(Y,A)
\tag{3.1}$$
whenever $A\ge A^*$ (e.g. $A\ge a_{t-1}$ in a chain).

*Proof.* (i) Fix $C=C_{\rho,\varepsilon}$, $x\in C$. A neighbour
$x'\in C$, $x'\ne x$, has $(x+x')/2=:y\in Y$ integer (same mod-$2s$
class ⇒ same parity). Writing $x\equiv r\pmod{2s}$ with
$r\equiv\rho\pmod s$, $y=(x+x')/2\equiv r\equiv\rho\pmod s$.
For fixed $x$ and $y$, $x'=2y-x$ is unique; distinct neighbours
give distinct $y$'s, all in $Y_\rho$. Hence $\deg(x)\le Y_\rho$.
(ii) Turán/greedy: $\alpha(G[C])\ge|C|/(\bar d+1)\ge|C|/(Y_\rho+1)$
since $\bar d\le\max\deg\le Y_\rho$. But
$\alpha(G[C])\le\alpha(G(X,Y))\le A^*$, so $|C|\le A^*(Y_\rho+1)$.
(iii) Integers in $[1,N]$ in one mod-$2s$ class: $\le N/(2s)+1$.
Sum over $\rho,\varepsilon$. Monotonicity in $A^*\le A$ gives the
second form. ∎

*Remarks.* (a) $s=1$: $B_1=2\min(N/2+1,A(n+1))\approx N$, vacuous —
correct, mod-1 concentration is no concentration.
(b) The proof uses only $X\subseteq[1,N]$ (true for $F_{t-1}$ from
$F_0=[N]$), ratio $n_{t-1}\ge2n_t$ (for the corollary below), and
$\alpha\le A$. No split of $Y$ into main/exceptions is needed;
$Y_\rho$ is the full residue profile. This is strictly stronger
than grouping $K$ main residues with position capacity $KN/s$:
sparse residues inside the group get the $A(Y_\rho+1)$ bound.
(c) Sanity: per-class degree bound (i) verified on random small
instances [Numerical `run_capacity_sanity.py`: all degree checks
pass; capacity inequality holds (there vacuously, $B=N$, since toy
$A\approx57\gg$ capclass $15$ — the bound only bites when
$N/(2s)\gg A$, i.e. in the asymptotic regime $sA\ll N$)].

**Corollary Cap-PR-obs.** In a chain $F_0=[N]$ with
$n_{t-1}\ge2n_t$ and $a_{t-1}\le A$: if for some $s\ge2$,
$B_s(F_t,A)<2n_t$, contradiction. Hence the step
$F_{t-1}\to F_t$ is not cheap. ∎

### 3.2 Applications [Proved here, under stated size conditions]

All asymptotics at $t=t_R$ scale: $N$ large, $n=n_t\in[N4^{-t_R},N2^{-t_R}]$,
$\mathrm{poly}(A)\ll n$ (since $4^{t_R}=\mathrm{poly}(A)$ and $N=e^{\lambda}$
dwarfs $\mathrm{poly}(\lambda)$), $A\ll N/(2s)$ for $s\le\mathrm{poly}(A)$.

**(a) Full periodic target.** $Y$ contained in $K$ residues mod $s$,
each full over span $\approx N$ ($Y_\rho\approx N/s$ on support,
$0$ off; $n\approx KN/s$). Assume $A<N/(2s)+1$ and $A(N/s+1)>N/(2s)+1$
(true for $A\ge2$, $N/s>2$). Then
$B_s\approx2[K(N/2s+1)+(s-K)A]=n+2K+2(s-K)A$.
Obstruction iff $n>2K+2(s-K)A$, i.e. $n\gg sA$ suffices.
Pure AP ($K=1$) is Track 3 §4.3(ii); periodic blocks
(ℓ=block length residues, $s=P$ period) included: $n>2PA$ suffices
($n=N\ell/P$, i.e. $N\ell\gg2P^2A$).

**(b) AP+point.** $s$ = AP step, residues: $Y_a=n_{\mathrm{AP}}\approx N/s$,
$Y_{x_0}=1$, else $0$. Per-residue:
$B_s\approx2\min(\mathrm{cap},A(n_{\mathrm{AP}}+1))
+2\min(\mathrm{cap},2A)+(s-2)2A\approx N/s+4A+2sA\approx n+2sA$.
Obstruction iff $n>2sA+4A$. With $s=\Theta(A^4)$ (so
$n=\Theta(N/A^4)$ at $t_R$): condition $N\gg s^2A=\Theta(A^9)$,
i.e. $\lambda\gg9\log A+O(1)$ — holds for $\lambda\gtrsim10^4$ in
the analytic table, fails at $\lambda=100$ (finite crossover,
honest). **AP+point is unreachable in one cheap step** under
this condition, unconditionally (no ML1 needed for exclusion;
ML1′ was only for its abstract 𝒢 membership §2.4).

**(c) Periodic with exceptions.** $Y_\rho$ arbitrary: (3.1) is
the bound. If $Y$ is concentrated (few residues with large
$Y_\rho$, rest $0$/small) and $n\gg sA+A\sum_{\text{sparse }\rho}Y_\rho$,
obstruction applies. Exceptions $E$ spread over residues $\rho$
contribute $\sum2A(Y_\rho+1)\le2A(E+s)$; concentrated exceptions
(same residue) contribute via $\min(\mathrm{cap},A(Y_\rho+1))$.

*Borderline.* If $B_s\in[2n,\infty)$ Cap-PR is inconclusive for
this $s$. Source concentration then forces $F_{t-1}$ into the
classes attaining the min-terms; a two-step iteration (apply
Cap-PR to $F_{t-1}$'s profile at $t-2$) is the natural
strengthening (cf. Track 3 §4.3(ii) two-class edge at ratio
exactly $1/2$). With per-residue form, AP+point needs no second
step; residual borderline cases are logged in §4.3.

---

## 4. Task 2b — Dichotomy attempt and the exact remaining gap (ML3-extract′)

### 4.1 Proof skeleton for ML3-min by contradiction

Assume a cheap chain reaches $F:=F_{t_R}$ with
$D_{\mathrm{low}}(F)>D_0$ and $W(F)\le\mathrm{thr}$ (else ML3-min
holds). Want: contradiction with $a_{t_R-1}\le A$ (and ratios).
Available:
- Metric: span $\ge N-2G_{t_R}$, maxgap $\le G_{t_R}$ (§2.1).
- Static: if SparseCl fires for some $C\subseteq F$
  ($1/E_{\mathrm{unif}}(C)>\mathrm{thr}$) then $W>\mathrm{thr}$,
  contradiction. Hence **every** $C\subseteq F$ has
  $E_{\mathrm{unif}}(C)\ge1/\mathrm{thr}$, in particular
  $\sum r_C^2\ge|C|^4/\mathrm{thr}$: every subset is
  representation-concentrated relative to thr.
- Cap-PR at step $t_R-1$: $n_{t_R-1}\le B_s(F,A)$ for all $s$,
  and $n_{t_R-1}\ge2n_{t_R}$.

Hence it suffices to extract **one** modulus with
$B_s(F,A)<2n$:

> **ML3-extract′ (exact missing step).** There are absolute
> $D_0$ and $N_0$ such that for all $N\ge N_0$, every
> $F\subseteq[1,N]$ with $\mathrm{span}(F)\ge N-2(A+1)^{t_R}$,
> $\max\mathrm{gap}(F)\le(A+1)^{t_R}$,
> $N4^{-t_R}\le|F|\le N2^{-t_R}$, $W(F)\le\mathrm{thr}$, and
> $D_{\mathrm{low}}(F)>D_0$ admits an integer
> $2\le s\le n/(4A)$ (so $2sA\le n/2$) with
> $B_s(F,A)=\sum_\rho2\min(N/(2s)+1,A(F_\rho+1))<2n$.
> [Then Cap-PR-obs contradicts cheapness of the last step;
> with Track 4 this proves ML3-min, hence (R), hence
> $T\le t_R$ for $[N]$-prefixes.]

This is ML4 in residue form (Track 3 §6 dyadic form): *spread*
(every subset representation-concentrated fails ⇒ SparseCl ⇒
$W>\mathrm{thr}$, excluded by hypothesis) vs *residue-concentrated*
(EXT modulus ⇒ Cap-PR). Note EXT is **static** (single set $F$,
no chain stability): Cap-PR consumes only the last step. This is
strictly cleaner than Track 3's multiscale induction (§6.1,
Steps 2a–2c), which needed spreadness transported forward; here
transport is replaced by the one-step residue degree bound.

### 4.2 What is proved toward EXT, and where it stops

- [Proved] If $F$ is residue-concentrated at some $s$ in the
  sense $B_s<2n$ (full periodic, AP+point, periodic blocks §3.2),
  EXT holds for $F$ regardless of $W,D_{\mathrm{low}}$.
- [Proved modulo quoted backbone estimate] If $F$ contains a
  Bernoulli($q$) backbone on interval length $\ell\asymp N$
  ($q\gtrsim1/(32A)$ forced by cheapness in ℋ_gap, Track 2 §2),
  SparseCl fires: $W(F)\ge W(R)\gtrsim\frac32\ell\gg\mathrm{thr}$.
  EXT's hypothesis $W\le\mathrm{thr}$ fails — consistent.
- [Proved modulo RB/Chernoff, Track 2 §2] In ℋ_gap (homogeneous
  backbone + gap every layer), $T\le\log_2(32A)$, $T/t_R\le1/4$:
  ML3-min holds vacuously (chain never reaches $t_R$).
- **Open:** $F$ with $W\le\mathrm{thr}$, $D_{\mathrm{low}}>D_0$,
  metric conditions, but residue-spread at every
  $s\le n/(4A)$ ($B_s\ge2n$ ∀s) and no SparseCl subset.
  Such an $F$ would refute EXT as stated. Candidate shape:
  random-position mesoscopic blocks (Track 2 G1/G2): residue-spread
  at all small $s$, but then $W$ is large (random-like sums,
  SparseCl on the whole set via $1/E_{\mathrm{unif}}\approx N$)
  unless block positions correlate — correlation = residue
  concentration at the correlation period. Making "correlate ⇒
  $B_s<2n$ with poly losses" precise is exactly EXT; it is a
  whole-set Freiman/BSG-type statement with loss budget
  $s\le n/(4A)$ (huge: $s$ up to $\approx N/\mathrm{poly}(A)$),
  not $\mathrm{poly}(A)$ — the budget is generous, which is why
  EXT is plausible despite audit §H.1's $A^{68}$ losses for
  *subset* extraction (BSG subset $S\subseteq F$ does not give a
  whole-set residue profile for Cap-PR; EXT needs whole-set).

### 4.3 Borderline warning: two-AP union

$F=A_1\cup A_2$, APs steps $s_1,s_2\approx\Theta(A^4)$ coprime,
span $\approx N$, $n\approx2N/s_1$. [Heuristic] $W\approx O(n)\le\mathrm{thr}$,
$n^2/R\approx n\le\mathrm{thr}$; $D_{\mathrm{low}}$: two large
components, allocation balanced, $D_{\mathrm{low}}=O(1)$ modulo
ML1 (so $D_{\mathrm{low}}>D_0$ fails for large fixed $D_0$ —
EXT premise fails, no contradiction). Toy numerics ($s_1=8,s_2=9$
fixed, density constant — *not* $t_R$ scaling): $D_{\mathrm{cand}}=7.4\to8.2$,
$D_{\mathrm{unif}}=3.92$ [Numerical §6], labelled inconclusive for
$D_{\mathrm{low}}$ asymptotics.
Cap-PR profiles: at $s=s_1$, $B_s\approx An\gg2n$; at
$s=s_1s_2$, $B_s\approx2n+2sA$ (borderline, occupied residues
$\approx s_1+s_2$ full). So per-class Cap-PR does **not** strictly
exclude two-AP at $s_1s_2$; combined-class independent sets
(unions of mod-$2s$ classes with midpoint-avoidance, cf. exact
$\alpha=159$ vs class bound $24$ in §6.2) are stronger and may be
needed. If $D_{\mathrm{low}}(\text{two-AP})>D_0$ eventually
(e.g. if IMDL fails logarithmically), EXT as stated (strict
$B_s<2n$) could fail on this shape while ML3-min still holds via
combined classes or Track 4 with $D_0$ growing slowly. **EXT
should therefore be read with "$B_s\le2n+2sA$ plus a second-step/
combined-class clause" at the borderline; we log this as part of
the exact gap, not a counterexample to ML3-min** ($D_{\mathrm{low}}$
for two-AP at $t_R$ scaling is unproved either way).

### 4.4 Relation to Track 3 ML3/ML4

Track 3 ML3: classify $F\in\mathcal G$ as AP/periodic or
block-concentrated with $\mathrm{poly}(A)$ losses, stable under
S2/S3/T1. ML4: dyadic core random-like ($M\lesssim\mu^2L$) or
periodic subcomponent, stable under one step.
EXT/Cap-PR refine this: (i) $\mathcal G$ replaced by
$\{W\le\mathrm{thr},D_{\mathrm{low}}>D_0\}$ (weaker hypothesis,
matching ML3-min); (ii) "periodic subcomponent" replaced by
whole-set residue profile $B_s$ (Cap-PR needs whole target);
(iii) stability replaced by one-step degree bound (no transport);
(iv) loss budget $s\le n/(4A)$ instead of $\mathrm{poly}(A)$.
The remaining difficulty is unchanged in kind (whole-set
structural extraction from energy/small $W$), but the target
statement is weaker and the sufficient condition is explicit.

---

## 5. Task 3 — Phase-1 hybrid at intermediate i: which clause fires?

**Asymptotic [Quoted].** Phase 1 hybrid
($F_i=(J_i^1\cup J_i^2)\cup(R\cap I_i)$, $q=\lambda^{-1/2}$,
$\ell_i\asymp N3^{-i}$, $i\le h$): backbone-uniform candidate
$E(p_{u,R})\approx2/(3N)$, $W(F_i)\ge W(R\cap I_i)\gtrsim\frac32N$,
$D\approx3/(2q)=O(\sqrt\lambda)$ [Phase 2 §6.2 estimate, proved
modulo quoted §C moment bound; Phase 5/Track 2 §2]. Blocks-only
$W\approx4.6\ell_i=\Theta(N3^{-i})$. Hence at every reachable
$i\le h$: **SparseCl clause fires via the backbone subset**
($1/E_{\mathrm{unif}}(R)\gg\mathrm{thr}$), $W(F_i)=\Theta(N)$,
$F_i\notin\mathcal G$ already by $n^2/R\approx3n_i\gg\mathrm{thr}$
at $i\le h$ scale (note $D_{\mathrm{cand}}^2\approx\lambda\ll\mathrm{thr}$;
the $W$ clause, not $D^2$, is operative)
($n_i\approx N3^{-i}\gg N/\mathrm{poly}(A)$). Cap-PR: backbone
hits every residue mod $s$ ($Y_\rho\approx n/s$), $B_s\approx N$,
inconclusive — correctly, since the step *is* cheap. Dense
Γ-clusters (the two blocks) are irrelevant to retention here:
their $W$ contribution decays while backbone $W$ persists.
ML3-min holds for the hybrid via clause 1 (SparseCl), proved
modulo the quoted backbone moment estimate. The hybrid never
reaches $t_R$ ($h/t_R\to0.0131$; ℋ_gap cap $T/t_R\le1/4$).

**Numerics [Numerical, `results/hybrid_clusters.{json,md}`].**
Toy $N=8000$, $q=0.08$, $\rho=3$, $B_w=150$, seed 20261215,
layers trimmed to midpoint pool. $\lambda_{\mathrm{toy}}=9.68$,
$A_{\mathrm{toy}}=907$, literal thr $=0.0012<1$ (vacuous; scaling
test only). Ratios: $i{=}1$: $0.384$ (in $[1/4,1/2]$);
$i\ge2$: $0.46,0.60,0.74,0.86$ — toy crossover (fixed backbone
dominates as blocks shrink; premise fails from $i=3$).
Key scaling (all $i$): backbone $W_{\mathrm{lb}}/N$
$=1.39,1.31,1.25,1.18,1.12$ (stays $\Theta(1)$) vs blocks
$W_{\mathrm{lb}}/N=0.67,0.22,0.07,0.02,0.008$ (decays $\approx3^{-i}$);
$W_{\mathrm{lb,unif}}/N\approx0.94$–$1.17$; $D_{\mathrm{unif}}$
$2.5\to16.7$; $R$: $2704\to84$; $\max\mathrm{gap}$ $64$–$77$
(backbone gaps; net bound $G_t$ vacuous at toy scale).
Γ-clusters: $\Gamma=512$: $k=1$ (single metric cluster, backbone
fills gaps); $\Gamma=32$: $k\approx24$–$32$, max cluster = block
($1355\to57$). $\alpha_{\mathrm{lb}}$ (rigorous lower bounds only):
steps $159,64,81,70,69$ — all $\ll A_{\mathrm{toy}}$, but lower
bounds cannot certify cheapness (no upper bound claimed).
**Clause identification (toy + asymptotic agree): sparse
spanning backbone (SparseCl) fires; dense blocks decay;
Cap-PR inconclusive (correctly).** Toy caveats: $q=0.08$ vs literal
$\lambda^{-1/2}\approx0.32$ at $\lambda=9.68$ (both distorted;
literal regime needs $N\gg e^{\lambda}$, $\lambda$ large);
ratio premise fails $i\ge3$ at toy scale.

---

## 6. Task 4 — Counterexample attempts

### 6.1 Abstract 𝒢-shaped families (not claimed reachable)

| Family | $n$ range | $W$ vs thr | $n^2/R$ | $D_{\mathrm{low}}$ | Metric (2.2)? | In 𝒢? |
|---|---|---|---|---|---|---|
| AP+midpoint, $s=\Theta(A^4)$ | ✓ $t_R$ | $W=\Theta(n)\le$thr ✓ | $\approx n$ ✓ | $\to\infty$ [Cond. ML1′] | ✓ $\max$gap $s/2\ll G_{t_R}$ | **Yes** [Cond. ML1′] |
| Interval+far point $\{3m\}$ | $n\approx N/4$ (not $t_R$) | $\Theta(n)$ | $\approx n$ | $\to\infty$ [Cond. ML1, Track 3 §4.1] | ✗ gap $2m\gg G_t$ ($t_R$ scale) | Abstract yes; metric no |
| Periodic blocks $\ell,P$ full | ✓ if duty $\approx A^{-4}$ | $\approx4n$ | $\approx n$ | $O(1)$ [Cond. ML1] | ✓ if $P\ll G_{t_R}$ | No ($D_{\mathrm{low}}$ small) |
| Random density $\mu=A^{-4}$ | ✓ | $W\approx N\gg$thr | $\approx N$ | $\approx1/\mu$ | ✓ whp | No ($W$ large) |
| Two-AP union | ✓ | $O(n)$ [heur.] | $\approx n$ | $O(1)$ [heur. mod ML1] | ✓ | No (borderline §4.3) |
| Interval $[L]$, $L\approx N$ | ✗ $n\gg N2^{-t_R}$ | $\approx1.7n$ | $\approx n$ | $O(1)$ [ML1 open] | ✗ tails $\gg G_t$ if $L\ll N$ | No |

Finite numerics [Numerical `results/ap_point.{json,md}`]:
AP+midpoint $D_{\mathrm{cand}}/n^{1/3}=1.08,1.07,1.07$ ($n=65,129,257$),
$W_{\mathrm{cand}}/n\approx2.2$ bounded, mass on point $\asymp n^{-1/3}$,
$D_{\mathrm{unif}}\approx1.5$ — allocation defect visible, $D_{\mathrm{low}}$
itself uncertified (candidate only). Interval+far point same scaling
($D_{\mathrm{cand}}=5.08,6.30,7.84$). Periodic blocks $\ell16/P64$:
$D_{\mathrm{unif}}\approx2.2$, $D_{\mathrm{cand}}=3.4$–$4.5$ (slow growth,
toy density $1/4$). Two-AP (toy $s=8,9$ fixed): $D_{\mathrm{unif}}=3.92$.
All toy densities are constant (fixed $s,\ell,P$), **not** $t_R$
density $A^{-4}$; only the allocation scaling $n^{-1/3}$ / $n^{1/3}$
transfers as labelled heuristic.

**Analytic scaling [pure arithmetic, `ap_point.json:analytic_scaling`]**
($A=\lambda^3$, $2N=e^\lambda$, $s=256A^4$, $D_{\mathrm{est}}$ from fitted
constant $1.066$): at $\lambda=10^4$: $\log_{10}n_{\mathrm{AP}}=4292.2$,
$\log_{10}\mathrm{thr}=4317.7$, $\log_{10}D_{\mathrm{est}}^2=2861.5$,
$\log_{10}(s/2)=50.1\ll\log_{10}G_{t_R}=1968$,
$\log_{10}(2sA)=62.7\ll\log_{10}n$ (Cap-PR obstruction condition
$n>2sA$ holds by $\approx4230$ orders of magnitude).
At $\lambda=100$: $\log_{10}n=16.7$, $\log_{10}(2sA)=32.7$,
$\log_{10}G_{t_R}=504>\log_{10}N=43.1$ — both net and Cap-PR
vacuous (finite crossover $\lambda\sim10^2$–$10^3$; asymptotics
only). Interval+far gap $\log_{10}(2m)\approx\log_{10}N-\log_{10}4$
exceeds $\log_{10}G_{t_R}$ iff $\lambda\gtrsim10^4$ in this table
($504$ vs $42$ at $\lambda=100$: vacuous; $1968$ vs $4342$ at
$10^4$: net bites). Honest crossover labelling throughout.

### 6.2 Reachable attempts and exact small-N checks

**(i) AP+point as $F_{t_R}$:** blocked by Cap-PR §3.2(b) in one
step (per-residue). No chain with $F_{t_R-1}\subseteq[1,N]$,
$|F_{t_R-1}|\ge2n$, $a_{t_R-1}\le A$ exists when $n>2sA+4A$.

**(ii) Periodic blocks as $F_{t_R}$:** blocked by Cap-PR §3.2(a)
when $n>2PA$ (one step). Random-position blocks escape Cap-PR
but have $W\approx N$ (SparseCl, [Heuristic/Track 2 §5.B(iii)
numerics]) — not 𝒢.

**(iii) Interval+few points:** blocked by net (2.1)
[Track 3 §4.3(i)]: $N\le|J|+K+(K+2)(A+1)^t$, impossible at
$t_R$ for $K\le(A+1)^{t_R}$, $|J|\le N/2$, large $N$.

**(iv) Hybrid extension to $t_R$:** blocked by ℋ_gap tension
[Quoted Track 2 §2, proved modulo RB]: backbone floor
$q_i\ge1/(32A)$ forces $n_i\ge N/(32A)$, $T\le\log_2(32A)$,
$T/t_R\le1/4$. Thinning backbone to restore ratios raises
$\alpha$ (Track 2 §3.A3 numerics: $\alpha_{\mathrm{lb}}$ $77\to159/222$
at toy step 2 — lower bounds only).

**Exact-α small cases [Numerical, CP-SAT OPTIMAL, `ap_point.json`]:**
$N=384$, $s=8$, target AP+point ($n_Y=49$):
interval source ($n_X=384$, ratio $0.128$ — premise fails low):
$\alpha_{\mathrm{exact}}=159$ (residue-class lb only $24$ —
combined mod-$2s$ classes give much larger independent sets;
per-class Cap-PR is therefore not tight, cf. §4.3);
main-residue source ($n_X=96$, ratio $0.51$ — premise fails high):
$\alpha_{\mathrm{exact}}=15$;
pure AP target from interval: $\alpha_{\mathrm{exact}}=170$.
Toy $A_{\mathrm{toy}}(\lambda=\log768)\approx293$: interval→AP+point
is "cheap" by exact α but violates ratio $\ge1/4$; main-residue
source violates ratio $\le1/2$ (marginally). No toy case satisfies
ratio + cheapness + 𝒢 simultaneously, and none can: at feasible
$N$ ($\lambda\le12$), $\mathrm{thr}=N/(8A^2)<1\le W$ whenever
$N<8A^2$ (e.g. $N=8000$: thr $=0.0012$), so literal 𝒢
($W\le\mathrm{thr}$ necessary for retention failure) is empty at
toy scale. **Small-N numerics test scaling only; the asymptotic
obstructions are Cap-PR/net/floor above.**

### 6.3 What a successful counterexample would kill

If a genuine cheap chain ($F_0=[N]$, ratios, $a_i\le A$) reached
$\mathcal G$ at $t_R$ with $W\le\mathrm{thr}$, retention (R) in
its unconditional $[N]$-prefix form would be **false**, and
ML3-min false. Track 4's low-$D$ theorem would be **unaffected**
(AP+point-type examples have $D_{\mathrm{low}}>D_0$, outside its
hypothesis; its proof asserts $W$ large only under
$D_{\mathrm{low}}\le D_0$ + $(\star)$). W2 ceiling (0.1) would
also stand (it is an upper bound; 𝒢 at $t_R$ is consistent with
one more cheap step existing). No completed chain would follow
automatically (terminal cost unpaid). **No such construction was
found; each asymptotic candidate is blocked as above.**

---

## 7. Relations, accounting, verdict

**To ML1 (IMDL).** ML1 ($P_2(p_I^*)\le K/m$ on intervals) is needed
for: AP+point/interval+point $D_{\mathrm{low}}\to\infty$ (metric
insufficiency §2.4, in ML1′ excluded-centre form) and
$D_{\mathrm{low}}=O(1)$ for periodic blocks (non-𝒢 classification).
Not needed for Cap-PR exclusion, net exclusion, hybrid
SparseCl clause, or ML3-min⇒(R) accounting. Numerics
($D_{\mathrm{cand}}(I_m)=2.61,2.85,3.06$ at $m=64,128,256$) are
consistent with $O(1)$-with-slow-convergence and with
$O(\log m)$ — inconclusive; ML1 remains open [Track 3 §8].

**To ML2 (Chang).** Discharged on paper (Track 1/4, §0). Track 3's
conditional theorem (ML2+M′_cap) upgrades to:
**(W1–W3 paper) + ML3-min ⇒ $T\le t_R$ for $[N]$-prefixes**
[Proved here §1.2 from quoted inputs]. No unverified quote remains
in the low-$D$ branch (paper level; Lean formalisation of
Theorem A is Track 4 §7 roadmap, not done).

**To ML4 (spread extraction).** ML3-extract′ (§4.1) is ML4 in
residue/whole-set form: spread ⇒ SparseCl ($W>\mathrm{thr}$),
concentrated ⇒ Cap-PR obstruction. Track 3's dyadic-core ML4a/b
($M\lesssim\mu^2L$ vs periodic subcomponent, with stability) is
the metric analogue; Cap-PR replaces stability by a one-step
degree bound but requires whole-set profile $B_s$, whereas
Track 3's S4 core argument required only a source-side spread
component in $F_{t-1}$. Neither extraction is proved; EXT's
budget ($s\le n/(4A)$) is far more generous than poly(A), which
is the progress: BSG-type whole-set extraction with
$\exp(O((\log\lambda)^2))$ losses (net scale $G_{t_R}$) would
suffice, subset extraction with $A^{68}$ losses (audit §H.1)
would not be needed *if* whole-set small-doubling followed from
$W\le\mathrm{thr}$ + metric — §4.3 two-AP shows whole-set
doubling can be large ($|F+F|\approx2N$) with $W=O(n)$, so EXT
must use $D_{\mathrm{low}}>D_0$ essentially, not $W$+metric alone.
This is the precise sense in which ML3-extract′ remains open.

**Terminal cost.** $T\le t_R$ (when ML3-min holds) bounds prefixes
with $a_i\le A$. A completed chain pays $a^{\mathrm{term}}=n_{T-1}
\asymp N/\mathrm{poly}(A)\gg A$; no $g(m)=O((\log m)^4)$
subsequence, no improvement of 1/13, follows either way.

### Final verdict

> **ML3-min is OPEN with exact gap ML3-extract′ (§4.1)
> (plus its borderline combined-class strengthening, §4.3).**
> Proved here: minimal-form equivalence (§1), metric limits and
> quantitative failure of naive cluster dichotomy (§2), Cap-PR
> and exclusion of periodic/AP+point targets (§3), SparseCl
> clause identification for hybrid (§5, modulo quoted backbone
> estimate), and failure of all tested counterexample routes
> (§6). ML3-min is proved for: (i) targets satisfying
> $B_s<2n$ at some $s$ (Cap-PR, unconditional); (ii) interval+
> $O(\exp((\log\lambda)^2))$-points (net); (iii) ℋ_gap chains
> and Phase-1 hybrid (backbone floor / SparseCl, modulo quoted
> RB/moment bounds); (iv) pure AP/random-backbone families
> [Track 3 §4.3]. Retention (R) is **not refuted**; no reachable
> 𝒢 construction exists in tested families. AUD-08 remains open.

---

## Appendix A. Numerics summary [Numerical / heuristic only]

Scripts (this folder, deterministic seeds):
`scripts/run_hybrid_clusters.py` (hybrid Γ-clusters/gaps/α_lb),
`scripts/run_ap_point.py` (AP+point/periodic/two-AP families,
CP-SAT exact α small cases, analytic scaling table),
`scripts/run_capacity_sanity.py` (Cap-PR degree-step checks).
`scripts/capacity_core.py` copied from Track 2 (attribution in
file header; originals not edited). Python 3.11.9, NumPy 2.4.6,
SciPy 1.16.3, OR-Tools 9.15.6755 (CP-SAT exact α, OPTIMAL status
recorded). $D_{\mathrm{cand}}$ is a heuristic optimiser value, not
certified $D_{\mathrm{low}}$; $W_{\mathrm{lb}}=1/E(\text{candidate})$
is a rigorous lower bound on $W$; $\alpha_{\mathrm{lb}}$ values are
rigorous lower bounds (verified independent sets) except CP-SAT
cases labelled exact. Toy $\lambda\approx9.7$ caveats throughout
(§5–§6): literal thr $<1$, densities constant not $A^{-4}$.

## Appendix B. Evidence paths

- This file: `ML3.md` (unique proof record for §§1–4, 7).
- Scripts: `scripts/run_hybrid_clusters.py`,
  `scripts/run_ap_point.py`, `scripts/run_capacity_sanity.py`,
  `scripts/capacity_core.py` (copied, attributed).
- Results: `results/hybrid_clusters.json/.md`,
  `results/ap_point.json/.md`, `results/capacity_sanity.json`.
- Records: `records/2026-12-15-round2-ml3-01.md` (minimal statement
  + Cap-PR + metric limits), `-02.md` (hybrid numerics),
  `-03.md` (AP+point/counterexample numerics). SHA-256 in
  `SHA256SUMS.txt`.
- Suggested INDEX rows (index not modified, per scope):
  `2026-12-15-round2-ml3-01 | round2-ml3 | ML3-min statement + Cap-PR | open-extract; Cap-PR proved | ML3.md §§1-4 | ML3-extract'`;
  `...-02 | hybrid cluster numerics | numerical | run_hybrid_clusters.py`;
  `...-03 | AP+point abstract-G + exact-alpha toys | numerical/conditional ML1' | run_ap_point.py`.
