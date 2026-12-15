# Track 1 — general-measure Chang dimension bound: TRUE as needed

Date: 2026-12-15. Track: `experiments/next-2026-12-15/track1-chang/`.
Companion record: `EXPERIMENT.md`. Numerics: `scripts/chang_numeric.py`,
`results/results.json` (labelled numerical evidence only; the proof below
is on paper). No Lean was built or run in this track.

**Sources read first.** Repo `AGENTS.md`, `CURRENT_STATUS.md`,
`experiments/overnight-2026-12-15/STATUS.md` §§4–5,8,
`phase4-fourier/FOURIER.md` (esp. §§0,4,4.1,5), `phase2-capacity/CAPACITY.md`
(W1–W3, definition of $D$), and the Lean files inventoried in §5 below.

## Verdict

**TRUE as needed, for arbitrary probabilities $p$, with the explicit
constant $C_{\mathrm{Ch}}=2$.** The spectrum Phase 4 needs is the
$p$-weighted spectrum of the minimizer $p^*$ (not the uniform-on-$F$
spectrum), and for that spectrum the bound
$d \le C_{\mathrm{Ch}}\,\rho^{-2}\log(2+MP_2)$ holds with $C_{\mathrm{Ch}}=2$,
where $d$ is the size of a dissociated subset (Phase 4's correction F-c:
this, not $|S_\tau|$ and not $\mathbb Z_M$-span rank, is the parameter the
Bohr-box argument uses). At Phase 4's threshold $\tau=1/(8D)$:
$d \le 128\, D^2 \log(2+MP_2)$.

The bound is **proved on paper here** (§2) by adapting the Bernstein
exponential argument already formalized in Lean for uniform subset
densities. It is **not** currently a Lean theorem for general $p$
(§5 inventories exactly what is and is not in Lean). The atom-mixture
"spectrum = everything" pattern is real but is not a counterexample to
the dissociated-size bound (§3); it does refute the misreadings
$|S_\tau|\le\cdots$ and "span-rank" versions.

## 1. Exact needed statement (Phase 4 normalization)

Fix a finite abelian group $G$, $M=|G|$ (in the application $G=\mathbb Z_M$
from Phase 4's transfer lemma, §3 there: $M>R_0+2R_t$, so cyclic and integer
convolutions, hence $E$ and $D$, agree; $\log(MP_2)$ below uses that $M$).
Let $p$ be an arbitrary probability on $G$ (in the application $p=p^*$, a
capacity minimizer on $F_t$; no minimality, support, or atom-size hypothesis
is used). Phase 4 normalization: for $\gamma\in\widehat G\cong\mathbb Z_M$,
$$\hat p(\gamma)=\sum_x p(x)\,e^{-2\pi i\gamma x/M},\qquad \hat p(0)=1,\quad
\sum_\gamma |\hat p(\gamma)|^2 = M P_2,\quad
P_2:=\sum_x p(x)^2,\quad E:=\tfrac1M\sum_\gamma|\hat p(\gamma)|^4,$$
$D:=P_2/E$ (so $D\ge1$; $MP_2\ge1$ since $1=(\sum p)^2\le M P_2$). For
$\rho>0$, $S_\rho(p):=\{\gamma:|\hat p(\gamma)|\ge\rho\}$; Phase 4 uses
$\rho=\tau=1/(8D)$.

**Theorem A (general-measure Chang, sum form).** For every dissociated
$\sigma\subseteq\widehat G$ (subset sums distinct; equivalently
$\sum\varepsilon_j\gamma_j=0$, $\varepsilon_j\in\{-1,0,1\}$, implies all
$\varepsilon_j=0$),
$$\sum_{\gamma\in\sigma}|\hat p(\gamma)|^2 \;\le\; 2\log(MP_2)
\;\le\; 2\log(2+MP_2)\qquad(\text{natural log}).$$

**Corollary (Phase 4's quoted form).** Every dissociated
$\Lambda\subseteq S_\rho(p)$ has
$|\Lambda|\,\rho^2\le 2\log(2+MP_2)$, i.e.
$|\Lambda|\le C_{\mathrm{Ch}}\rho^{-2}\log(2+MP_2)$ with
$\boxed{C_{\mathrm{Ch}}=2}$. At $\rho=\tau=1/(8D)$:
$d:=|\Lambda|\le 128\,D^2\log(2+MP_2)$ (Phase 4 wrote
$64\,C_{\mathrm{Ch}}D^2\log(2+MP_2)$; same thing).

**Spanning form (what the boxes need).** Let $\Lambda_0\subseteq S_\tau(p)$
be inclusion-maximal dissociated. Then every $\gamma\in S_\tau(p)$ is
$\gamma=\sum_j\varepsilon_j(\gamma)\gamma_j$ with
$\varepsilon_j\in\{-1,0,1\}$ [Phase 4 §4.1(b), reproved in §2.3], and
$|\Lambda_0|$ satisfies the corollary. This is the $d$ feeding
$L\ge16\pi Dd$, $|\mathcal Q|\le L^d$, branching $2^d$.

*Translation to Lean normalization.* Lean's
`fourierCoeff f ψ = (1/M)∑_x f(x)\overline{ψx}` (`FiniteFourier.lean:24`)
with $f=Mp$ gives $\sum_x p(x)\overline{\psi x}=\overline{\hat p(\gamma)}$;
moduli agree. For $p$ uniform on $A\subseteq G$: $P_2=1/|A|$,
$MP_2=M/|A|$, and Theorem A is exactly Lean's
`sum_norm_sq_fourierCoeff_le_two_mul_log` (§5). In unitary normalization
$\hat p_u=\hat p/\sqrt M$ the threshold $\rho$ reads $\rho/\sqrt M$
(Phase 4 correction F-d); Theorem A is stated in the unnormalized
convention throughout.

*Why the $p$-weighted spectrum is the right object.* Phase 4's tail bound
$|\psi_{S_\tau^c}(x)|\le\tau D$ (§4 there) is derived from
$\hat\psi=|\hat p|^2\hat p/E$; replacing $S_\tau(p^*)$ by the large spectrum
of the uniform measure on $F_t$ would break that estimate. No correction
of the spectrum is needed: the bound above is for $\hat p$ itself.

## 2. Proof of Theorem A (paper proof; Bernstein + weighted Jensen + $L^2$ Cauchy)

Let $\sigma=\{\gamma_1,\dots,\gamma_d\}$ be dissociated,
$a_\gamma:=\hat p(\gamma)$ (Phase 4 sign convention; the argument is
identical with Lean's conjugate convention),
$S_1:=\sum_{\gamma\in\sigma}|a_\gamma|^2$, and
$B(x):=\sum_{\gamma\in\sigma}\Re\!\big(a_\gamma e^{2\pi i\gamma x/M}\big)$
(Lean's `bernFun`). Write $\mathbb E_p$ for expectation under $p$ and
$\mathbb E_U$ for uniform expectation on $G$. Fix $t>0$ (we will use $t=\tfrac12$).

**Step 1 (Bernstein, uniform average).**
$\mathbb E_U[e^{tB}]\le\prod_{\gamma\in\sigma}\cosh(t|a_\gamma|)
\le\exp(t^2S_1/2)$.
Indeed $e^{tB(x)}\le\prod_\gamma\big(\cosh(t|a_\gamma|)
+\sinh(t|a_\gamma|)\Re(u_\gamma\gamma(x))\big)$ pointwise (secant bound for
$\exp$, $|{\cdot}|\le1$), and expanding the product gives signed-sum
characters $\xi=\sum\varepsilon_\gamma\gamma$,
$\varepsilon_\gamma\in\{-1,0,1\}$. For $\xi$ nontrivial,
$\sum_{x\in G}\xi(x)=0$; dissociativity says $\xi=0$ (trivial character)
only for the empty choice (positive and negative parts are disjoint
subsets with equal sums, hence equal, hence empty). So the uniform sum of
the majorant is $M\prod\cosh$. This step is already in Lean for *arbitrary*
coefficients $a$: `sum_exp_bern_le` (`BernsteinChang.lean:349`, via
`sum_bernFactor:294`, `exp_bern_le_bernFactor:157`). Finally
$\cosh u\le e^{u^2/2}$, applied at $2t$ below:
$\mathbb E_U[e^{2tB}]\le\exp(2t^2S_1)$.

**Step 2 (Jensen under $p$).**
$\mathbb E_p[B]=\sum_\gamma\Re\big(a_\gamma\,\mathbb E_p[e^{2\pi i\gamma X/M}]\big)
=\sum_\gamma|a_\gamma|^2=S_1$, since
$\mathbb E_p[e^{2\pi i\gamma X/M}]=\overline{\hat p(\gamma)}=\bar a_\gamma$.
Convexity of $\exp$ (finite weighted Jensen):
$e^{tS_1}\le\mathbb E_p[e^{tB}]$.

**Step 3 ($L^2$ transfer $p\to U$; the key adaptation).**
$$\mathbb E_p[e^{tB}]
=\mathbb E_U\big[(Mp)\,e^{tB}\big]
\le\big(\mathbb E_U[(Mp)^2]\big)^{1/2}\big(\mathbb E_U[e^{2tB}]\big)^{1/2}
=(MP_2)^{1/2}\big(\mathbb E_U[e^{2tB}]\big)^{1/2},$$
by Cauchy–Schwarz on $G$ with $\mathbb E_U[(Mp)^2]=MP_2$. (The crude bound
$\mathbb E_p\le (Mp_{\max})\mathbb E_U$ would give only
$S_1\le2\log(Mp_{\max})$ — insufficient, since $p_{\max}$ for a minimizer is
only controlled by $p_{\max}\le1/D$ via W3, i.e. $\log(Mp_{\max})\approx\log M$,
which destroys Phase 4's $\log(MP_2)$ control. The $L^2$ factor
$\sqrt{MP_2}$ is exactly the uniform-on-$A$ factor $\sqrt{M/|A|}$ in Lean's
proof, with counting measure on $A$ replaced by $p$.)

Combining: $e^{tS_1}\le(MP_2)^{1/2}e^{t^2S_1}$ for all $t>0$. At $t=\tfrac12$,
$\tfrac12S_1\le\tfrac12\log(MP_2)+\tfrac14S_1$, hence
$S_1\le2\log(MP_2)$. Edge cases: $\sigma=\varnothing$ or $S_1=0$ trivial;
$MP_2=1$ forces $p$ uniform on $G$, $\hat p=0$ off $0$, consistent with
$\log1=0$; dissociated $\sigma$ never contains $0$. ∎

### 2.3 Spanning representation
If $\gamma\in S_\tau$ is not a $\{-1,0,1\}$-combination of $\Lambda_0$, then
$\Lambda_0\cup\{\gamma\}$ is dissociated: a collision of subset sums either
avoids $\gamma$ on both sides or contains it on both sides (cancel $\gamma$;
contradicts dissociativity of $\Lambda_0$), or contains it on exactly one
side, which writes $\gamma$ as a difference of two subset sums of
$\Lambda_0$, i.e. a $\{-1,0,1\}$-combination — contradiction. Maximality of
$\Lambda_0$ therefore gives the representation. (Lean's maximal-dissociated
theorems state only the weaker conclusion $\gamma\in\langle\Lambda_0\rangle$,
integer span; the $\{-1,0,1\}$ upgrade is the argument just given, on paper.)

### 2.4 Entropy cross-check (and why Bernstein is the cleaner route)
The generic Lean lemma `sum_mul_entropy_charValue_le`
(`ChangEntropyIncrement.lean:454`) is stated for an *arbitrary* probability
$p$. Running the entropy telescoping with $p$ in place of the uniform-on-$A$
measure gives $\sum_{\text{active steps}}|\hat p|^2/2\le D(p\|U)
=\log M-H(p)\le\log(MP_2)$ (using $H(p)\ge H_2(p)=-\log P_2$, Jensen for
$\log$), i.e. Theorem A for *active* indices only. Dissociated does not
imply active (e.g. $\{1,2\}\subset\mathbb Z_M$, $M>3$, is dissociated but
$2$ is inactive after $1$), so the entropy route needs an extra argument;
Bernstein (Step 1) charges every dissociated element directly. We use
Bernstein above.

## 3. The atom-mixture pattern: spectrum can be everything, bound still holds

Let $p=a\delta_0+(1-a)q$, so $\hat p(\gamma)=a+(1-a)\hat q(\gamma)$.

*Uniform remainder.* $q$ uniform on $G$: $\hat p(0)=1$,
$\hat p(\gamma)=a$ ($\gamma\ne0$), $P_2=a^2+(1-a^2)/M$,
$E=a^4+(1-a^4)/M$, $D=\big(a^2+(1-a^2)/M\big)/\big(a^4+(1-a^4)/M\big)
\to a^{-2}$ ($M\to\infty$, fixed $a>0$), so $\tau=1/(8D)\to a^2/8<a$ and
$S_\tau=$ *all* of $\widehat G$ for large $M$. This refutes any version of
the claim about $|S_\tau|$ ($|S_\tau|=M\gg C\tau^{-2}\log(2+MP_2)=O(\log M)$),
but not Theorem A: dissociated $\sigma$ excludes $0$, so
$S_1(\sigma)=|\sigma|a^2\le a^2\log_2 M$ (subset sums distinct mod $M$),
while $2\log(MP_2)\approx2\log(Ma^2)$ dominates it (worst ratio
$a\to1$: $\log_2M/(2\log M)=1/(2\ln2)\approx0.72$). If instead
$a$ is tiny against the remainder, e.g. $a=0.01$, $M=1024$ (numerics §6):
$D\approx1.10$, $\tau\approx0.113>a$, spectrum collapses to $\{0\}$ —
the remainder's $P_2\approx E\approx1/M$ keeps $D$ near 1.

*Sidon remainder* ($q$ uniform on a Sidon set $Q\not\ni0$): numerically
($M=4096$, $Q=\{2^i:0\le i\le9\}$) $a=\tfrac12$ gives $D=3.02$,
$\tau=0.041$, $|S_\tau|/M=1.000$, greedy maximal dissociated
$d=12$, $S_1=9.01\le2\log(MP_2)=14.05$. The $\tau=1/(8D)$ scaling does
not shrink the spectrum here; what saves the bound is that a dissociated
set in $\mathbb Z_M$ has $d\le\log_2M$ and, via Theorem A,
$d\tau^2\le2\log(2+MP_2)$ regardless.

So: the suggested pattern is a counterexample to $|S_\tau|$-control and
to reading "span" as $\mathbb Z_M$-rank (which collapses to 1, Phase 4
F-c), but the quantity Phase 4's box construction actually consumes —
size of a maximal dissociated subset with $\{-1,0,1\}$ representation
property — satisfies the bound with $C_{\mathrm{Ch}}=2$ for all $p$,
atoms notwithstanding. No min-atom hypothesis is needed (contrast the
$\log(1/\min p)$ Bernstein variant via $p_{\max}$, §2 Step 3 remark).

## 4. Consequence for the overnight low-$D$ retention theorem

Phase 4 §5's low-$D$ theorem was conditional on "general-measure Chang
(quoted, unverified)" with unspecified $C_{\mathrm{Ch}}$. Theorem A
supplies it on paper with $C_{\mathrm{Ch}}=2$: with $\tau=1/(8D^*)$,
$d\le128\,{D^*}^2\log(2+MP_2)$, and Phase 4's $MP_2$ control
($P_2^*\le D_0/n_t$, $M\approx3R_0$) is unchanged, so
$\log\Lambda=O((\log\log N)^2)$ in the low-$D^*$, dense-hull regime and
retention (R) follows as there. Status upgrade: the Chang input moves
from *quoted-unverified* to *proved on paper (Bernstein adaptation)*;
the retention theorem remains conditional on the W1–W3 package (paper,
Phase 2) and is still not a Lean theorem. Intermediate-$D^*$ and
sparse-hull gaps (Phase 4 §5, overnight STATUS §8) are untouched.

## 5. Lean inventory (what is already proved, exact names)

All paths under `proofs/analytic/Erdos787Analytic/`. "Scope" = the measure
whose Fourier coefficients are bounded.

| File : theorem (line) | Statement scope | Bound / content |
|---|---|---|
| `FiniteFourier.lean:24` `fourierCoeff` def; `:179` `fourier_parseval`; `:208` `card_largeSpectrum_le` | arbitrary $f:G\to\mathbb C$ | normalization $(1/M)\sum f\bar\psi$; Parseval only, no log |
| `ChangDissociated.lean:20` `DissociatedSet`; `:121` `exists_maximal_dissociated_span` | arbitrary finite set in abelian group | maximal dissociated spans (integer span) |
| `ChangDissociated.lean:164` `largeSpectrum_subset_span_maximal_dissociated` | arbitrary $f$ | spectrum $\subseteq\langle D\rangle$ (integer span), **no cardinality bound** |
| `ChangDissociated.lean:181` `two_pow_card_le_of_dissociated` | dissociated $D\subseteq\widehat G$ | $2^{|D|}\le M$ |
| `ChangDissociated.lean:202` `card_mul_sq_le_of_subset_largeSpectrum` | arbitrary $f$ | Parseval bound $|D|\eta^2\le\frac1M\sum|f|^2$ |
| `ChangDissociated.lean:433` `product_bound_of_shift` | `densityOfSubset A` only, **conditional** on shift hypothesis `hshift` | product bound route; superseded by BernsteinChang |
| `BernsteinChang.lean:294` `sum_bernFactor`; `:349` `sum_exp_bern_le` | **arbitrary coefficients $a$**, dissociated $\sigma$ | $\sum_x e^{tB}\le M\prod\cosh(t|a_\gamma|)$ — reusable verbatim for Theorem A |
| `BernsteinChang.lean:447` `sum_norm_sq_fourierCoeff_le_two_mul_log` | $p=$ uniform on $A$ (`densityOfSubset A`) only | $\sum_{\sigma}|\hat f_A|^2\le2\log(M/|A|)$ |
| `BernsteinChang.lean:528` `card_mul_sq_le_two_mul_log_of_dissociated`; `:542` `exists_dissociated_span_largeSpectrum_card_le` | uniform on $A$ only | cardinality + integer-span forms, constant 2 |
| `BernsteinChang.lean:371` `exp_avg_le_avg_exp`; `:400` `bernFun_avg_subset` | uniform on $A$ only | the two lemmas to generalize (weighted Jensen; $p$-average of `bernFun` $=S_1$) |
| `Swarm08Chang.lean:28,39,49,61,78` `ambient_chang_*` | uniform on $A$ only | wrappers of the above |
| `RelativeChang.lean:28` `card_mul_sq_le_relative`; `:77` `exists_dissociated_span_relative` | $X\subseteq\mathrm{Bohr}(\Gamma,\rho)$, uniform on $X$ | $\le2(\log(|\mathrm{Bohr}|/|X|)+|\Gamma|\log(10/\rho))$; has $d\log(1/\rho)$ error |
| `ChangEntropyIncrement.lean:454` `sum_mul_entropy_charValue_le` | **arbitrary probability $p$** | per-fiber entropy deficit $\frac12\sum_vP_v|\mathbb E_p[\bar\delta\mid\Phi=v]|^2$ — generic, reusable |
| `ChangEntropyIncrement.lean:675,800,907,975,993` (`*_uniformSubset`, `sum_activeFourierTerm_le_log_div`, `sum_activeIndicator_*`) | uniform on $A$ only | entropy telescoping $\Rightarrow$ active bound $2\log(M/|A|)$ |
| `ChangEntropyIncrement.lean:2113` `sum_norm_sq_half_le_log_add_chiSq_half` | uniform on $A$, injective family | $\sum|\hat f_A|^2/2\le\log(M/|A|)+\chi^2/2$ |
| `SandersAssembly.lean:50` `exists_dissociatedModulo_card_bound`; `:277` clean closeness; `:537` `exists_closeness_of_setup` | $X\subseteq$ Bohr, uniform on $X$, dissociated **modulo** $S$ | $|\Delta|\delta^2\le2\log(|\mathrm{Bohr}^+|/|X|)+2\log2$ |
| `RelativeMeasure.lean:126` `sum_sq_le_of_isDissociatedMeasure`; `:311` cardinality | auxiliary weight $w$ dissociated-wrt-measure; spectrum still uniform on $X$ | $\sum_\Lambda|\hat f_X|^2\le2\log((c_0|X|)^{-1})+2K$ |

**Conclusion of inventory.** No Lean theorem states Theorem A (arbitrary
probability $p$ as the spectral measure, $\log(MP_2)$). The frozen tree
proves it for $p$ uniform on a subset, with the same constant 2
(`BernsteinChang.lean:447`). Formalizing Theorem A needs only weighted
analogues of `exp_avg_le_avg_exp` and `bernFun_avg_subset` plus the
$L^2$-Cauchy step of §2 Step 3, reusing `sum_exp_bern_le:349` verbatim;
proposed statement: for `p : G → ℝ` nonnegative, `∑ i, p i = 1`,
`σ` dissociated, `∑ γ ∈ σ, ‖fourierCoeff (fun x => (M:ℂ) * p x) γ‖^2
≤ 2 * Real.log (M * ∑ x, p x ^ 2)`. (Not formalized here; no Lean build
was run in this track, per instructions.)

## 6. Numerics (corroboration only)

`scripts/chang_numeric.py` (Python 3.11.9, NumPy 2.4.6, seed 12345;
two runs byte-identical, see `EXPERIMENT.md` for hashes) computes, on
$\mathbb Z_M$, $P_2,E,D,\tau$, $|S_\tau|/M$, a greedy inclusion-maximal
dissociated $\Lambda\subseteq S_\tau$ (by decreasing $|\hat p|$), and
$S_1(\Lambda)$ vs $2\log(MP_2)$. Selected rows:

| case | $D$ | $\tau$ | $MP_2$ | $|S_\tau|/M$ | $d$ | $S_1$ | $2\log MP_2$ | $S_1/2\log MP_2$ |
|---|---|---|---|---|---|---|---|---|
| $\delta_0$, $M{=}1024$ | 1.000 | .1250 | 1024 | 1.000 | 10 | 10.00 | 13.86 | 0.721 |
| unif subgroup 32, $M{=}1024$ | 1.000 | .1250 | 32 | .031 | 5 | 5.00 | 6.93 | 0.721 |
| unif interval 120, $M{=}360$ | 1.500 | .0833 | 3 | .036 | 4 | 0.91 | 2.20 | 0.413 |
| unif AP step12, $M{=}4320$ | 1.500 | .0833 | 36 | .036 | 7 | 3.91 | 7.17 | 0.545 |
| unif powers-of-2, $M{=}4096$ | 5.263 | .0237 | 410 | .995 | 11 | 6.45 | 12.03 | 0.536 |
| $\tfrac12\delta_0{+}\tfrac12$unif(powers2), $M{=}4096$ | 3.024 | .0413 | 1126 | 1.000 | 12 | 9.01 | 14.05 | 0.641 |
| $.9\delta_0{+}.1$unif(powers2), $M{=}4096$ | 1.230 | .1016 | 3322 | 1.000 | 11 | 10.41 | 16.22 | 0.642 |
| $\tfrac12\delta_0{+}\tfrac12$unif(full), $M{=}1024$ | 3.954 | .0316 | 257 | 1.000 | 10 | 2.50 | 11.10 | 0.225 |
| $.01\delta_0{+}.99$unif(full), $M{=}1024$ | 1.102 | .1134 | 1.1 | .001 | 0 | 0.00 | 0.20 | 0.000 |
| geometric $2^{-x}$, $M{=}1024$ | 1.800 | .0694 | 341 | 1.000 | 10 | 7.44 | 11.67 | 0.638 |

Grid search over $p=a\delta_0+(1-a)q$ (5 choices of $q$, 12 values of $a$):
worst $S_1/(2\log MP_2)=0.721$ (attained at $a=0$ subgroup/$\delta$ cases;
note $1/(2\ln2)=0.7213$ is the $\log_2M$ ceiling effect), worst
$d\tau^2/\log(2+MP_2)=0.0222\ll2$. No violations. Spot-check of the proof
chain at $t=\tfrac12$ for the $a=\tfrac12$ powers-of-two mixture:
$e^{tS_1}=90.7\le\mathbb E_p[e^{tB}]=110.4\le\sqrt{MP_2}\sqrt{\mathbb E_U[e^{2tB}]}=178.3
\le\sqrt{MP_2}e^{t^2S_1}=319.5$. ✓ (All inequalities with comfortable slack;
the binding constraint is $2^d\le M$.)

## 7. Limitations

- Theorem A is proved on paper in this note; the general-$p$ statement is
  not in Lean (§5). The uniform-$A$ special case and the general-$a$
  Bernstein factor bound are Lean-checked in the frozen tree (read, not
  re-run here).
- Finite groups only; the $\mathbb Z$ case goes through Phase 4's transfer
  lemma ($M>R_0+2R_t$), whose $M$ enters $\log(MP_2)$ — the sparse-hull
  loss noted in Phase 4 §5/§6 is unaffected by this track.
- Nothing here addresses intermediate $D^*$ realizability or sparse hulls
  (overnight STATUS §8 items 2–3).

**Bottom line.** The load-bearing quoted input of the overnight low-$D$
retention theorem is correct as stated, for arbitrary $p$ including
atom-heavy minimizers, with $C_{\mathrm{Ch}}=2$:
$\sum_{\sigma\text{ dissoc}}|\hat p|^2\le2\log(MP_2)$. The atom example
kills only the $|S_\tau|$/span-rank misreadings, which Phase 4 (F-c)
already discards.
