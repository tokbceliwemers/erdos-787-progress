# The Open Asymptotic Problem of Erdős Problem #787

## 1. Exact Mathematical Formulation

### 1.1 Sum-Avoiding Subsets and Conflict Graphs
Let $A \subset \mathbb{R}$ be a finite non-empty set of cardinality $|A| = n$. A subset $B \subseteq A$ is **sum-avoiding with respect to $A$** if no two distinct elements of $B$ sum to an element of $A$:
$$(B \hat{+} B) \cap A = \emptyset, \qquad \text{where } B \hat{+} B := \{b_1 + b_2 : b_1, b_2 \in B,\; b_1 \neq b_2\}.$$
Equivalently, define the **sum-conflict graph** $G_A = (A, E_A)$ on vertex set $A$ by placing an undirected edge between distinct $u, v \in A$ whenever $u + v \in A$:
$$E(G_A) := \bigl\{\{u, v\} \subseteq A : u \neq v \text{ and } u + v \in A\bigr\}.$$
Then $B \subseteq A$ is sum-avoiding with respect to $A$ if and only if $B$ is an independent set in $G_A$, and its maximum cardinality is the independence number:
$$M(A) := \max\bigl\{|B| : B \subseteq A,\; (B \hat{+} B) \cap A = \emptyset\bigr\} = \alpha(G_A).$$

### 1.2 Primary and Threshold Extremal Functions
Erdős Problem #787 asks for the asymptotic behavior of the minimax function $g : \mathbb{Z}_{\ge 1} \to \mathbb{Z}_{\ge 1}$ (also denoted $\phi(n)$ in the literature):
$$g(n) = \phi(n) := \min_{\substack{A \subset \mathbb{R} \\ |A| = n}} M(A).$$
It is also useful to define the **maximum bad-host size** (extremal upper size for independence number $k$):
$$n_{\max}(k) := \max\bigl\{|A| : A \subset \mathbb{R},\; M(A) \le k\bigr\},$$
the safe one-sided implications are
$$n>n_{\max}(k)\Longrightarrow g(n)\ge k+1,$$
and
$$g(n)\le k\Longrightarrow n\le n_{\max}(k).$$
Directly from the definition, $g(n)\ge k+1$ is equivalent to the nonexistence of an $n$-element host with $M(A)\le k$.
The reverse implications would require the set of sizes $n$ for which there exists an $n$-element host with $M(A)\le k$ to be an initial segment. That is not automatic: for $A=\{-1,0,1\}$ all three pairs of distinct elements sum to the third, so $M(A)=1$, whereas deleting $0$ leaves $\{-1,1\}$ with $M=2$. Accordingly, the maximum-host function as defined here should not be treated as an exact generalized inverse without a separate monotonicity theorem. The asymptotic discussion below uses the direct bounds on $g(n)$ and the one-sided consequences above.

### 1.3 Reduction from $\mathbb{R}$ to $\mathbb{Z}$
As observed by S. L. G. Choi (*"On a combinatorial problem in number theory"*, *Proc. London Math. Soc.*, 1971), replacing $A \subset \mathbb{R}$ by an integer image under a Freiman isomorphism preserving all linear relations $a_i + a_j = a_l$ (using rational approximation / generic perturbation of a $\mathbb{Q}$-basis) preserves $G_A$ identically. Thus for every $n \ge 1$ and $k \ge 1$:
$$g(n) = \min_{\substack{A \subset \mathbb{Z} \\ |A| = n}} \alpha(G_A), \qquad n_{\max}(k) = \max\bigl\{|A| : A \subset \mathbb{Z},\; M(A) \le k\bigr\}.$$
Furthermore, splitting $A$ into positive and negative parts $A_+ = A \cap (0, \infty)$ and $A_- = A \cap (-\infty, 0)$ preserves sum-avoidance (formalized in [`AsymptoticClosureStandalone.lean`](../proofs/AsymptoticClosureStandalone.lean): `posPart_maxSumAvoidingAtMost`, `negPart_maxSumAvoidingAtMost`, `length_le_pos_neg_zero`), giving:
$$n_{\max}(k) \le 2\,n_+(k) + 1,$$
where $n_+(k) := \max\{|P| : P \subset (0, \infty),\; M(P) \le k\}$ restricts attention entirely to positive reals/integers.

### 1.4 The Open Asymptotic Questions
1. **Primary Question (Asymptotic Order of $g(n)$):** Determine the true asymptotic growth rate of $g(n)$ as $n \to \infty$—in particular, decide whether $g(n)$ is polylogarithmic $(\log n)^{O(1)}$, intermediate stretched-polylogarithmic $\exp\!\left(\Theta((\log n)^{\beta})\right)$ for some $\beta \in (0, 1)$, or specifically $\exp\!\left(\Theta(\sqrt{\log n})\right)$ matching Ruzsa's upper bound.
2. **Sharp Constant / Exponent Refinement:**
   - **Lower Side:** Can the polylogarithmic exponent $1 + c$ be pushed to $1 + c$ with larger explicit $c$, past $(\log n)^2$, or beyond all polynomial powers $(\log n)^C$?
   - **Upper Side:** Is $g(n) \le \exp((\sqrt{8\log 2} + o(1))\sqrt{\log n})$ asymptotically tight, or can either the constant $C = \sqrt{8 \log 2} \approx 2.354820$ or the square-root exponent $\sqrt{\log n}$ be lowered?
3. **Inverse Growth of $n_{\max}(k)$:** Determine the growth rate of $n_{\max}(k)$ between quasipolynomial $\exp(\Omega((\log k)^2))$ and sub-exponential $\exp(k^{\theta})$ ($\theta < 1$).

---

## 2. Verified State of the Art and the Open Corridor

### 2.1 Unconditional Asymptotic Bounds
At present, the verified unconditional bounds for all sufficiently large $n$ and infinitely many $n$ stand at:

$$\boxed{(\log n)^{1 + \frac{1}{68} - o(1)} \;\le\; g(n) \;\le\; \exp\left((\sqrt{8 \log 2} + o(1)) \sqrt{\log n}\right)}$$

The one-sided consequences give the following corresponding bounds on $n_{\max}(k)$:

$$\boxed{\exp\left(\left(\frac{1}{8 \log 2} - o(1)\right) (\log k)^2\right) \;\le\; n_{\max}(k) \;\le\; \exp\left(k^{\frac{68}{69} + o(1)}\right)}$$

*(For comparison: $\sqrt{8 \log 2} \approx 2.354820$ and $\frac{1}{8 \log 2} \approx 0.180337$. A corrected Dec. 5 internal conventional synthesis reaches $g(n) \gg (\log n)^{14/13}/(\log\log n)^{22/13}$, hence $n_{\max}(k) \le \exp(k^{13/14+o(1)})$; see the [integrated proof](../paper/luna_1_13_integrated_audit_2026-12-05.md) and its [separate referee audit](../paper/luna_1_13_referee_2026-12-05.md). This chain uses a sampler proved in the repository together with the cited published Beker v2, SSV, and Schoen–Sisask inputs; the synthesis itself is not published, externally reviewed, or Lean-formalized. The independently audited [1/15 synthesis](../paper/luna_1_15_integrated_proof_2026-12-04.md) remains a fallback. Neither intermediate bound settles the square-root-order target.)*

### 2.2 Concrete Magnitude of the Corridor
To make the size of the open gap concrete, the table below compares the lower curves against Ruzsa's construction curve across extreme scales of $n$:

| Host Size $n$ | $\ln n$ | Beker (uncond.) $(\ln n)^{1 + 1/68}$ | Sketch `1/44` $(\ln n)^{1 + 1/44}$ | Zhi claim `1/36` $(\ln n)^{1 + 1/36}$ | Cayley Ceiling $(\ln n)^2$ | Ruzsa Upper $\exp(\sqrt{8\ln 2 \cdot \ln n})$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $10^{10}$ | $23.03$ | $24.11$ | $24.73$ | $25.12$ | $530.19$ | $8.079 \times 10^{4}$ |
| $10^{100}$ | $230.26$ | $249.43$ | $260.56$ | $267.81$ | $5.302 \times 10^{4}$ | $3.300 \times 10^{15}$ |
| $10^{1000}$ | $2302.59$ | $2580.24$ | $2745.55$ | $2855.03$ | $5.302 \times 10^{6}$ | $1.185 \times 10^{49}$ |
| $10^{10000}$ | $23025.85$ | $26691.07$ | $28930.57$ | $30436.05$ | $5.302 \times 10^{8}$ | $1.531 \times 10^{155}$ |

Notice that **no** improvement of $c$ within $(\log n)^{1+c}$ closes the gap to $\exp(\Theta(\sqrt{\log n}))$: even $(\log n)^2$ sits over $146$ orders of magnitude below Ruzsa's upper bound at $n = 10^{10000}$.

### 2.3 Contrast with the Finite Regime (Verified in This Repository)
For small values, the finite regime behaves completely differently from the asymptotic corridor:
- **Exact Thresholds ($1 \le k \le 6$):** $n_{\max}(k) = k^2 + k + 1$ holds identically for $k = 1, 2, 3, 4, 5, 6$ (`3, 7, 13, 21, 31, 43`), fixing $g(n)$ unconditionally for $1 \le n \le 59$ (`ThresholdsStandalone.lean`, `Threshold45Standalone.lean`, `data/k6_farkas_certs.jsonl.gz`).
- **Breakdown of $k^2 + k + 1$ at $k = 7$:** Inductive doubling from $A_{43}$ (`InfiniteFamilyStandalone.lean`: `infinite_family_n_max_ge`) proves $n_{\max}(k) \ge k^2 + 3k - 11$ for all $k \ge 6$, breaking $k^2 + k + 1$ at every $k \ge 7$ starting at $n_{\max}(7) \ge 59 > 57$ (`k7_beats_projective_bound`).
- **Transition to Super-Quadratic Growth:** Multi-scale checkerboard $D_d$ lattice balls cross above $k^2 + 3k - 11$ explicitly in Pure Lean 4 at $d = 5, L = 37$ (`dd_beats_quadratic_explicit`: $k = 1185$, $|A| \ge 1{,}438{,}294 > 1{,}407{,}769$), and in C++ tight analysis at $D_5, L = 36$ ($k \le 1142$, $n = 1{,}309{,}341$) and $E_8, L = 16$ ($k \le 4097$, $n = 18{,}360{,}977$).

---

## 3. Detailed Anatomy of the Lower-Bound Problem

### 3.1 Baseline Lower Bounds
1. **Greedy Dyadic / Klarner Baseline ($g(n) \ge \lfloor \log_3 n \rfloor + 1$):** For $A \subset (0, \infty)$ sorted ascending with $M = \max A$, the top shell $T = A \cap (M/2, M]$ is automatically sum-avoiding with respect to $A$, so $|T| \le M(A)$. Removing conflicts or iterating $M$ downward yields a logarithmic lower bound. This dyadic shell reduction is formalized cleanly in [`AsymptoticClosureStandalone.lean`](../proofs/AsymptoticClosureStandalone.lean) (`dyadic_top_shell_le`, `dyadic_shell_cascade_step`, `dyadic_concentration_bound`).
2. **Additive Energy Rigidity:** By Turán's theorem on $G_A$ and Cauchy–Schwarz over representations $r_{A+A}(w)$, any set $A$ with $|A| = n$ and small $\alpha = \alpha(G_A)$ must have huge additive energy. In fact, if $d_A=|\{a\in A:2a\in A\}|$, then the exact representation count is $\sum_{w\in A}r_{A+A}(w)=2|E(G_A)|+d_A$, so (`GeometryAndCarriesStandalone.lean`: `turan_conflict_bound`, `energy_rigidity_from_small_alpha`)
   $$|E(G_A)| \ge \frac{n^2}{2\alpha} - \frac{n}{2}, \qquad E(A,A) \ge \frac{(2|E(G_A)|+d_A)^2}{n} \ge \frac{4|E(G_A)|^2}{n} \ge \frac{n^3}{\alpha^2}\left(1 - \frac{\alpha}{n}\right)^2.$$
   This is an exact inequality; its last factor is $1-o(1)$ only when $\alpha/n\to0$. More generally, if $M(A)\le K\le n$, the diagonal-refined integral form is
   $$\bigl(n(n-K)+K d_A\bigr)^2\le K^2 n E(A,A).$$
   The exact representation identity, its Cauchy–Schwarz consequence, and this refined Turán energy inequality are machine-checked as `sum_repSum_eq_two_mul_edges_add_diagonal`, `energy_ge_edges_and_diagonal_sq`, and `energy_rigidity_with_diagonal` in `GeometryAndCarriesStandalone.lean`.
   However, Balog–Szemerédi–Gowers + Freiman applied directly to $E(A, A) \ge n^3/\alpha^2$ only recovers polylogarithmic/weak inverse structure once $\alpha \gg \log n$, because $A$ can partition across $\alpha$ distinct dyadic or lattice scales without concentrating on a single low-rank GAP.
3. **Sudakov–Szemerédi–Vu (2005):** Improved logarithmic bounds to super-logarithmic $\omega(\log n)$ using $k$-configurations and Szemerédi-type bounds.

### 3.2 Sanders (2021) and Beker (2025/2026) Breakthroughs
- **Tom Sanders (2021, *Canad. J. Math.*, `arXiv:1804.03356`):** Broke the $\log n$ barrier unconditionally by establishing $g(n) \ge (\log n)^{1 + c}$ for a positive absolute constant $c > 0$. The core idea combines Bogolyubov–Ruzsa / Bohr-set localization with iterated density increments adapted to the sum-avoidance conflict graph.
- **Adrian Beker (preprint 2025; [published in IMRN 2026](https://academic.oup.com/imrn/article/2026/20/rnag235/8943541), [`arXiv:2501.10203v2`](https://arxiv.org/abs/2501.10203)):** Avoided explicit $O(1)$-vs-order-peeling losses by proving stronger bounds for $k$-configurations (sequences $y_1, \dots, y_k$ with all midpoints $(y_i + y_j)/2 \in A$) via Kelley–Meka-type Bohr-set density increments (`prop:density_increment`, `lm:main_technical_lemma`, `thm:general_groups`). Beker showed that every dense subset of $[N]$ avoids $k$-configurations only when $k$ exceeds a power of $(\log N)^{1/68}$, proving:
  $$g(n) \ge (\log n)^{1 + c} \quad \forall\, c < \frac{1}{68}.$$
- **Post-Beker Refinements:**
  - **Yao Zhi ([`arXiv:2610.03750`](https://arxiv.org/abs/2610.03750), *"Branch-Sensitive Density Increments for $k$-Configurations"*, Sept/Oct 2026, preprint):** Claims $c < 1/36$ by tracking branch-sensitive density increments in Beker's iteration. The repository's audit checks substantial parameter bookkeeping but does not independently verify the full theorem.
  - **Raghavan ([`arXiv:2603.27045`](https://arxiv.org/abs/2603.27045), *"Improved Bounds for 3-Progressions"*, 2026, v3):** Proves a $3$-AP-free density bound $\exp(-\Omega((\log N)^{1/6}/\log\log N))$. Beker's v2 cites this as a possible input for improving the $k$-configuration theorem, but the transfer is not carried out here, so it does not presently change the verified Erdős–Moser exponent. The implication is one-way: a $3$-AP-free set is $k$-configuration-free, but a $k$-configuration-free set need not be $3$-AP-free (for $k=3$, $\{0,1,2\}$ already witnesses the failure of the converse). Thus a direct substitution of the Roth bound is unjustified without an additional extraction argument.
  - **This Repository's Sketch (`1/68 -> 1/44`):** [`asymptotic_closure_synthesis.md`](../paper/asymptotic_closure_synthesis.md) proves **Lemma 2.2 (Asymmetric Bipartite Tuple Peeling)** cleanly without symmetrizing $(S, T)$ via `[FHHK Cor 2.3]`, and sketches a two-bucket step count isolating `[FHHK Lem 3.4]` scale-uniformity steps ($\Delta_s = \emptyset$) from harmonic branches, targeting $E_k = 1 + (5 + 4 + 28) + (5 + 1) = 44$.
  - **Relative Almost-Periodicity Refinement (`1/15`):** [`relative_periods_configuration_bound.md`](../paper/relative_periods_configuration_bound.md) extracts uncentred grid anomalies at their original moment and samples relative shift defects, reducing the configuration threshold to $k^{15}(\log k)^9$ and proving $g(n) \gg (\log n)^{1 + 1/15} / (\log\log n)^{8/5}$.
  - **Corrected integrated synthesis (`1/13`, Dec. 5):** The [integrated proof](../paper/luna_1_13_integrated_audit_2026-12-05.md), checked by a [separate referee audit](../paper/luna_1_13_referee_2026-12-05.md), combines the conditioned graph-count lemma, the relative failure-set sampler, character-orbit compression, the audited trichotomy, and the ambient transfer to obtain the conventional intermediate bound below. The older [`conditioned_moment_configuration_bound.md`](../paper/conditioned_moment_configuration_bound.md) remains the historical source for the graph-count lemma, but its old Section 2 endpoint-cost tables are superseded for this exponent; use the corrected calculation in the integrated proof. This is an internal synthesis, not published, externally reviewed, or Lean-formalized.
    $$g(n) \gg \frac{(\log n)^{1 + \frac{1}{13}}}{(\log\log n)^{\frac{22}{13}}} = \frac{(\log n)^{\frac{14}{13}}}{(\log\log n)^{\frac{22}{13}}}.$$

---

## 4. Detailed Anatomy of the Upper-Bound Problem

### 4.1 Why a Single Euclidean Sphere Fails (`single_sphere_orthant_lower_bound`)
A recurring misconception is that Ruzsa's construction projects a *single* discrete sphere $S \subset \{x \in \mathbb{Z}^d : \|x\|_2^2 = R^2\}$ (`R^2 > 0`) via carry-free radix projection, noting $60^\circ$ spherical caps are sum-avoiding (`spherical_k4_freeness`, `directionalCapVec_sum_avoiding` in [`GeometryAndCarriesStandalone.lean`](../proofs/GeometryAndCarriesStandalone.lean)).

**Why single spheres cannot produce sub-polynomial $M(A)$:** Partition $\mathbb{R}^d \setminus \{0\}$ by the $2^d$ coordinate sign patterns $\sigma(u) \in \{\text{false}, \text{true}\}^d$ (`signOrthantTag`). Whenever $u, v \in S$ share the same orthant, every coordinate satisfies $u_j v_j \ge 0$, so $\langle u, v \rangle \ge 0$ and:
$$\|u + v\|_2^2 = \|u\|_2^2 + \|v\|_2^2 + 2\langle u, v \rangle \ge 2R^2 > R^2 \implies u + v \notin S.$$
By pigeonhole over the $2^d$ sign tags, **every single-radius sphere $S \subset \mathbb{Z}^d$** satisfies:
$$\alpha(G_S) \ge \frac{|S|}{2^d},$$
formalized in Pure Lean 4 as `single_sphere_orthant_lower_bound` (`S.length <= 2^d * K`). With $2^d = \exp(O(\sqrt{\log n}))$, any single-sphere set of size $n$ contains a sum-avoiding subset of size $n / \exp(O(\sqrt{\log n})) = n^{1 - o(1)}$, utterly failing to bound $M(A)$ below sub-polynomial scale.

### 4.2 Ruzsa's Multi-Scale 2-Adic Construction and Checkerboard $D_d$ Sharpening
Imre Z. Ruzsa (*"Sum-avoiding subsets"*, *Ramanujan J.*, 2005) circumvents the single-sphere obstruction by coupling **nested squared-radius shells** across **$r+1$ dyadic 2-adic scales**:
$$A_{\text{vec}} = \bigcup_{i=0}^{r} 2^i \Big( c + \bigl(B_{r-i} \cap \Lambda\bigr) \Big) \subset \mathbb{Z}_{>0}^d, \qquad B_m := \{x \in \Lambda : \|x\|_2^2 \le m\},$$
where $c = (C, \dots, C)$ has coordinates large enough to keep every shifted vector strictly positive (`c_j >= 4r + 1`), mapped into $\mathbb{Z}_{>0}$ via a carry-free radix map:
$$\pi_Q(x) := \sum_{j=0}^{d-1} x_j Q^j.$$
By `GeometryAndCarriesStandalone.lean` (`pi_B_eq_preservation`, `sumAvoiding_transport_3L_add_1`), equation preservation $u + v = w$ holds without carries whenever all shifted coordinates lie in $[1, M]$ and $Q \ge 2M + 1$ (or for centered boxes $[-L, L]^d$, $B \ge 3L + 1$ for equations and $B \ge 4L + 1$ for full Freiman 2-isomorphism).

**Conflict Mechanism (Parallelogram Norm-Drop Identity):** Let $S \subseteq A$ be sum-avoiding and decompose $S = \bigsqcup_{i=0}^{r} 2^i S_i$ by 2-adic layer (`scaleShiftVec`). Within a single scale $i < r$, if two distinct shifted vectors $u \neq v \in B_{s}$ belong to the same coset of $\Lambda / 2\Lambda$, their midpoint $w = (u + v)/2 \in \Lambda$ satisfies the exact identity (`parallelogram_even_identity` in `AsymptoticClosureStandalone.lean`):
$$\|w\|_2^2 = \frac{\|u\|_2^2 + \|v\|_2^2}{2} - \left\|\frac{u - v}{2}\right\|_2^2 \le s - \Delta_\Lambda,$$
where $\Delta_\Lambda := \min_{z \in \Lambda \setminus \{0\}} \|z\|_2^2$ is the minimum nonzero squared norm of $\Lambda$:
- For $\Lambda = \mathbb{Z}^d$, $\Delta_{\mathbb{Z}^d} = 1$, forcing $|S_i| \le |\mathbb{Z}^d / 2\mathbb{Z}^d| = 2^d$ across at most $r$ levels (`ruzsaVecs_sum_avoiding_bound`: $\alpha \le r \cdot 2^d$).
- For the checkerboard lattice $\Lambda = D_d = \{x \in \mathbb{Z}^d : \sum x_j \equiv 0 \pmod 2\}$, index $|D_d / 2D_d| = 2^d$ is unchanged while $\Delta_{D_d} = 2$ (`checkerboard_Dd_normSq_drop`, `dd_same_coset_drop`), halving the required number of radius levels to $L = r/2$ (`ddVecs_sum_avoiding_bound`: $\alpha \le L \cdot 2^d + 1$).

### 4.3 Derivation of the Constant $\sqrt{8 \log 2}$
Formalized explicitly in `ruzsa_superquadratic_family` and `ruzsa_quasipolynomial_nat` (`AsymptoticClosureStandalone.lean`):
For dimension $d$ and integer box parameter $t \ge 1$, taking squared-radius bound $r = 4 d t^2$ captures the entire $(2t + 1)^d$-box $[-t, t]^d$ for the bottom $3 d t^2 + 1$ shells, yielding:
$$|A| \ge (3 d t^2 + 1)(2 t + 1)^d, \qquad M(A) \le r \cdot 2^d = 4 d t^2 \cdot 2^d.$$
Setting $d = 2m$ and $t = 2^m$ (`ruzsa_quasipolynomial_nat`) gives:
$$|A| \ge 2^{2m^2 + 4m}, \qquad k \le 8m \cdot 2^{4m}.$$
More generally, writing $t \asymp 2^{c d}$ (`c > 0`):
$$\log |A| \sim (c \log 2)\, d^2, \qquad \log k \sim (1 + 2c)(\log 2)\, d,$$
so optimizing the ratio $\frac{(\log k)^2}{\log |A|} \sim \frac{(1+2c)^2}{c} \log 2$ over $c > 0$ attains its unique minimum at $c = 1/2$ (`4c` vs `(1+2c)^2` $\implies 1/8$ inverse constant):
$$\log |A| \sim \frac{(\log k)^2}{8 \log 2}, \qquad k \sim \exp\!\left(\sqrt{8 \log 2 \cdot \log n}\right) = \exp\!\left((2.354820\dots + o(1))\sqrt{\log n}\right).$$

---

## 5. Five Structural Obstructions Blocking Closure

Closing the corridor between $(\log n)^{1+c}$ and $\exp((\sqrt{8\log 2} + o(1))\sqrt{\log n})$ is blocked by five fundamental structural phenomena that prevent naive extensions of existing tools:

1. **Green's Random Cayley / $k$-Configuration Ceiling at $(\log n)^2$:**
   Beker's (`2025`) reduction enforces sum-avoidance by guaranteeing that dense sets contain full $k$-configurations (iterated midpoints $(y_i + y_j)/2 \in A$). Even if a proof extracted $k$-configurations with the tightest possible Abelian/Bohr losses, Behrend-type and random-Cayley lower bounds for sets avoiding $k$-configurations force $N \ge \exp(\Omega(k))$, capping any purely $k$-configuration-based lower bound at $g(n) \le O((\log n)^2)$—forever strictly below $\exp(\Theta(\sqrt{\log n}))$.

2. **Non-Hereditary Ambient Pollution:**
   Unlike classical sum-free subsets ($S + S \cap S = \emptyset$), sum-avoidance inside $A$ forbids sums hitting **the ambient complement $A \setminus S$** as well ($S \hat{+} S \cap A = \emptyset$). Passing to dense structured subsets $A' \subset A$ can shrink $M(A')$ **below** $M(A)$ or allow cross-sums from $S$ into $A \setminus A'$ (counterexample audited in [`erdos_787_monograph.md`](../paper/erdos_787_monograph.md), Section 4.2: $P \subseteq A \centernot\implies M(A) \ge M(P)$). Thus hereditary density-increment arguments must track the ambient conflict graph $G_A$, not just internal additive energy of $S$.

3. **Bohr Rank Collapse and the `[FHHK Lem 3.4]` Bottleneck (`a_L = 5`):**
   In Kelley–Meka / Sanders / Beker density increments, passing to Bohr sub-atoms loses codimension $d_t = k^{O(1)}$ (`k^{37}` to `k^{38}` in Beker-type chains) and width exponentially in $k^c$. Furthermore, `[FHHK Lem 3.4]`'s $\gamma/(4k)$ factor across $2k$ Bohr scales cannot be sharpened to $\Omega(\gamma)$ by union-bound shifts alone, because disjoint scales can isolate distinct arithmetic frequency modes on separate translates. Once $d_t \log(1/\rho_t) \gtrsim \log n$, ambient space is exhausted before super-polylogarithmic independent sets can form.

4. **Single-Sphere Orthant Non-Extremality:**
   Concentration onto a single equal-norm level $S \subset \mathbb{R}^d$ forces $M(S) \ge |S|/2^d$ (`single_sphere_orthant_lower_bound`), forcing any sub-polynomial construction to distribute points across multiple additive scales rather than using high-dimensional spherical geometry alone.

5. **The $L^2$ Convex Curvature Saddle ($\Omega(L^2)$ Layers Lock $\sqrt{8 \log 2}$):**
   Any strictly convex quadratic lattice ball $B_L \cap \Lambda$ embedded 2-adically forces $\Omega(L^2)$ squared-radius layers to guarantee strict radial contraction $\|(u+v)/2\|^2 \le s - \Delta_\Lambda$ whenever $u \equiv v \pmod{2\Lambda}$. Because linear box size $L$ controls volume via $(c L)^d$ while layer depth $r \asymp d L^2$ adds factor $2^d$ per layer to $M(A)$, balancing $(2L)^d$ against $d L^2 \cdot 2^d$ uniquely locks every smooth $L^2$ lattice ball—even optimal unimodular lattices like $E_8$ or Leech $\Lambda_{24}$—onto $\exp\!\left(\Theta(\sqrt{\log n})\right)$ with the exact leading constant $\sqrt{8 \log 2}$ (lattices only reduce finite lower-order multipliers and crossover thresholds).

---

## 6. Concrete Sub-Problems Toward Asymptotic Progress

To make progress on Problem #787 beyond tuning Beker's Kelley–Meka exponent or shifting convex balls, an attack must target at least one of the following open sub-problems:

### Problem A — Breaking Beyond $k$-Configurations Toward $(\log n)^2$ and Super-Polylogarithmic Lower Bounds
- **Target:** Prove $g(n) \ge (\log n)^C$ for arbitrarily large $C$, or $g(n) \ge \exp\!\left((\log n)^{\beta}\right)$ for some $\beta > 0$.
- **Why new techniques are needed:** Must bypass the random-Cayley / $k$-configuration barrier without passing through full $k$-configurations in $A$. Possible avenues include:
  - Direct **asymmetric graph/hypergraph expansion** exploiting the fact that $G_A$ has average degree $\ge n/\alpha$ everywhere induced (`energy_rigidity_from_small_alpha` forces $E(A, A) \ge n^3/\alpha^2$ globally, whereas $k$-configuration bounds only invoke local monochromatic patterns).
  - Exploiting **Freiman / structural dichotomy on small-$\alpha$ sets directly**: if $\alpha(G_A)$ is small (e.g., $\alpha(G_A) \le \exp(o(\sqrt{\log n}))$), can one force either dense 2-adic cascade overlap or high-degree bipartite structure avoiding full Bohr localization down to rank $k^{37}$?

### Problem B — Settling the Beker-Exponent Frontier (`1/68` -> `1/44` -> `1/36` -> `1/15` -> `1/13`)
- **Status: An internally audited conventional chain reaches $c=1/13$ inside the $k$-configuration framework; the synthesis is not published, externally reviewed, or Lean-formalized.**
  - The corrected [Dec. 5 integrated proof](../paper/luna_1_13_integrated_audit_2026-12-05.md) and [separate referee audit](../paper/luna_1_13_referee_2026-12-05.md) give the threshold $k^{13}(\log k)^9$ and $g(n)\gg (\log n)^{14/13}/(\log\log n)^{22/13}$ using the repository sampler/trichotomy accounting and cited published Beker v2, SSV, and Schoen–Sisask inputs. The older local-cost tables in [`conditioned_moment_configuration_bound.md`](../paper/conditioned_moment_configuration_bound.md) are retained as history and superseded for this endpoint; the independently audited [1/15 synthesis](../paper/luna_1_15_integrated_proof_2026-12-04.md) remains a fallback.
  - The unrestricted square-root-order target remains open; pushing beyond the $(\log n)^2$ random-Cayley ceiling of the $k$-configuration framework (Problem A) is a separate open gate.

### Problem C — Can Ruzsa's Constant $\sqrt{8 \log 2}$ or Exponent $1/2$ Be Beaten on the Upper Side?
- **Sub-problem C1 (Constant $< \sqrt{8 \log 2}$):** Does there exist a sequence of finite integer sets $A$ with $M(A) \le \exp\bigl((C + o(1))\sqrt{\log |A|}\bigr)$ for an absolute constant $C < \sqrt{8 \log 2} \approx 2.35482$? Since $L^2$ balls embedded mod $2$ lock onto $\sqrt{8 \log 2}$, breaking $C$ requires either a larger prime/composite modulus $p$ (note: mod $p$, midpoints $(u_1+\dots+u_p)/p$ require $p$-ary sum-avoidance matching pairs $u+v \in A$, which fails for $p \ge 3$ unless $p=2$ pairs sum!) or geometry beyond the standard fixed-norm centered-ball certificate. In particular, [the fixed-$\ell_p$ analysis](../paper/lp_ball_tower_obstruction.md) shows that fixed $\ell_p$ balls do not improve the leading constant through the usual curvature/volume balance, and [the mixed-radix counterexample](../proofs/MixedRadixParityCounterexampleStandalone.lean) proves that short-kernel parity corrections fail to ensure sum-avoidance witnesses.
- **Sub-problem C2 (Beating $\exp(O(\sqrt{\log n}))$ altogether — Solved for the General Dyadic Tower Class):**
  - **The Dyadic Tower Impossibility Theorem:** [`luna_changing_overlap_bodies.md`](../paper/luna_changing_overlap_bodies.md) and [`luna_unrestricted_lattice_tower.md`](../paper/luna_unrestricted_lattice_tower.md) prove that for *every* common-center dyadic lattice tower host with arbitrary changing centered convex bodies in a common slab and arbitrary full lattices (whenever $c_1 > 2R$):
    $$\log |A| \le C \bigl(\log(2 + k)\bigr)^2 \iff k \ge \exp\left(\Omega\left(\sqrt{\log |A|}\right)\right).$$
  - Consequently, **no dyadic lattice tower construction can ever beat the $\exp(\Omega(\sqrt{\log n}))$ lower barrier**. Breaking through the $\sqrt{\log n}$ ceiling to $(\log n)^{O(1)}$ or $\exp((\log n)^\beta)$ with $\beta < 1/2$ is fundamentally impossible within the family of multi-scale lattice towers.

### Problem D — Lean 4 Formalization of Additive-Combinatorial Lower Bounds
- **Current boundary:** All finite thresholds $k \le 4$, witnesses $A_3 \dots A_{100}$, infinite doubling $n_{\max}(k) \ge k^2 + 3k - 11$, spherical rigidity, carry thresholds, additive energy rigidity, and full checkerboard $D_d$ upper-bound asymptotics (`ruzsa_quasipolynomial_nat`, `dd_beats_quadratic_explicit`) are formalized in Pure Lean 4 (`Init`-only).
- **Open formalization gap:** Formalizing Sanders (`2021`) or Beker (`2025`) (`g(n) >= (log n)^(1 + c)`) in Lean 4 + Mathlib remains open.

---

## 7. Repository Cross-Reference Index

| Component | Path | Verified Contents Relevant to Asymptotics |
| :--- | :--- | :--- |
| **Pure Lean 4 Asymptotic Core** | [`../proofs/AsymptoticClosureStandalone.lean`](../proofs/AsymptoticClosureStandalone.lean) | `posPart_maxSumAvoidingAtMost`, `dyadic_concentration_bound`, `single_sphere_orthant_lower_bound`, `checkerboard_Dd_normSq_drop`, `ruzsa_superquadratic_family`, `ruzsa_beats_quadratic_explicit`, `ruzsa_quasipolynomial_nat`, `dd_same_coset_drop`, `ddVecs_sum_avoiding_bound`, `ddIntSet_props`, `dd_beats_quadratic_explicit` |
| **Pure Lean 4 Spheres, Carries & Energy** | [`../proofs/GeometryAndCarriesStandalone.lean`](../proofs/GeometryAndCarriesStandalone.lean) | `spherical_k4_freeness`, `directionalCapVec_sum_avoiding`, `pi_B_eq_preservation`, `pi_B_freiman_2_iso`, `sumAvoiding_transport_3L_add_1`, `energy_rigidity_from_small_alpha`, `energy_rigidity_with_diagonal` |
| **Pure Lean 4 Infinite Doubling** | [`../proofs/InfiniteFamilyStandalone.lean`](../proofs/InfiniteFamilyStandalone.lean) | `infinite_family_n_max_ge` ($n_{\max}(k) \ge k^2 + 3k - 11$ for $k \ge 6$), `k7_beats_projective_bound` |
| **Pure Lean 4 Ruzsa Calibration Barriers** | [`../proofs/RelationCalibrationStandalone.lean`](../proofs/RelationCalibrationStandalone.lean) | `parallelogram_double_scaling`, `ruzsa_center_scales_all`, `ruzsa_axis0_scales_all`, `core_depth_barrier_of_dyadic_chain`, `separator_palette_greedy_bound` |
| **Calibration Barrier Notes & Audit** | [`../paper/ruzsa_relation_quotient_calibration.md`](../paper/ruzsa_relation_quotient_calibration.md), [`../paper/ruzsa_separator_tree_calibration.md`](../paper/ruzsa_separator_tree_calibration.md), [`../code/verify_ruzsa_calibration.py`](../code/verify_ruzsa_calibration.py) | Ruzsa calibration failures for relation-height, cone-radial, and balanced separator-tree routes |
| **C++ Lattice Crossover Explorers** | [`../code/ruzsa_lattice_test.cpp`](../code/ruzsa_lattice_test.cpp), [`../code/ruzsa_variants_test.cpp`](../code/ruzsa_variants_test.cpp), [`../code/test_templates_and_e7.cpp`](../code/test_templates_and_e7.cpp), [`../code/attack_k7_and_lattices.cpp`](../code/attack_k7_and_lattices.cpp), [`../code/test_zero_centered_dd.cpp`](../code/test_zero_centered_dd.cpp) | Exact Tomita MCQ checks for small $D_d$/$\mathbb{Z}^d$, corrected $\mathbb{Z}^d$ bound `(L-1)*2^d + d + 2`, tight crossovers (`D_4`, `D_5`, `D_8`, `E_8`, $\Lambda_{24}$), zero-centered $D_d$ ($2^d-1$ per layer) |
| **Synthesis & Monograph** | [`../paper/asymptotic_closure_synthesis.md`](../paper/asymptotic_closure_synthesis.md), [`../paper/erdos_787_monograph.md`](../paper/erdos_787_monograph.md) | Complete Lemma 2.2 proof, unverified `1/44` Beker trace, Yao Zhi `arXiv:2610.03750` context, retractions of flawed early heuristics |
| **Figures** | [`../figures/primer_sum_avoiding_and_doubling.png`](../figures/primer_sum_avoiding_and_doubling.png), [`../figures/ruzsa_multiscale_checkerboard_explainer.png`](../figures/ruzsa_multiscale_checkerboard_explainer.png), [`../figures/asymptotic_landscape_audit.png`](../figures/asymptotic_landscape_audit.png), [`../figures/structural_barriers_guide.png`](../figures/structural_barriers_guide.png), [`../figures/verification_and_horizon_map.png`](../figures/verification_and_horizon_map.png), [`../figures/erdos_787_all_figures.png`](../figures/erdos_787_all_figures.png) | Visual explainers for sum-avoidance, $D_d$/$E_8$, post-audit asymptotic corridor, structural barriers, and verified witness frontier |
