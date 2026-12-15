# Erdős #787 — verified literature synthesis (bounds as of 15 Dec 2026)

**Track 10 (literature). Date-stamp: literature searches run 15 December 2026.**
**Scope:** exactly what is known about lower and upper bounds for Erdős #787,
verified against primary sources (arXiv abstract/HTML, journal pages,
Formal Conjectures statement file, zbMATH review). Prior claims in the frozen
release `docs/REVIEW.md` (§10/§12, 14 Dec 2026) and `paper/paper.tex` (§§1/3/16)
were re-verified line by line; corrections are listed in §7. Internal repo
material is cited only where labelled **internal** and is never presented as
literature.

**Conventions used below.** $M(A)=\max\{|B|:B\subseteq A,\ (B\widehat{+}B)\cap A=\varnothing\}$
($\widehat{+}$ = restricted sumset, distinct pairs only; $x+x\in A$ allowed).
$\phi(n)=\min_{|A|=n,\,A\subset\mathbb Z}M(A)$ (Sanders/Beker/Zhi notation);
$l(n)=\min_{A\subset\mathbb N,|A|=n}\lambda(A)$ (Ruzsa notation, same content);
$g_{\mathbb R}(n),g_{\mathbb Z}(n)$ = min over $\mathbb R$/$\mathbb Z$ hosts
(erdosproblems/FC/repo notation). Choi's observation [Beker §1, fn1; FC
`variants.integers`] identifies the integer and real problems. All logarithms
natural unless stated (Sanders uses $\log_3$; see §2.1).

---

## 1. The problem statement: FC vs repo vs literature

**Primary sources:** erdosproblems.com/787 (fetched 15 Dec 2026);
Formal Conjectures `FormalConjectures/ErdosProblems/787.lean`, main branch
(fetched raw 15 Dec 2026); Sanders [Sa21] §1; Beker [Be25] §1.

| Feature | erdosproblems / FC | Sanders / Beker / Zhi | Repo frozen release |
|---|---|---|---|
| Hosts | $A\subset\mathbb R$, $|A|=n$ (FC def. for general $G$) | finite $A\subset\mathbb Z$ | every $A$: Finset $\mathbb R$ and Finset $\mathbb Z$ |
| $g$ definition | FC: `g G n = sSup {m \| ∀A, \|A\|=n → ∃B⊆A, m≤\|B\| ∧ Disjoint B.restrictedSumset A}` (guaranteed-size supremum) | $\phi(n)=\min_A M(A)$ (min of attained maxima) | `sInf` of attained maxima; `same_extremum` proves equality with FC form (CURRENT_STATUS V0) |
| Pair condition | distinct pairs only: `disjoint_restrictedSumset_iff`: $\forall b_1\in B,\forall b_2\in B,b_1\ne b_2\to b_1+b_2\notin A$ | same ("restricted sumset"; Beker §1: distinctness "necessary … $A=\{2^j\}$ gives $\phi\equiv1$") | same; $x+x$ allowed |
| Question | "Estimate $g(n)$"; FC main thm: `(g ℝ n) =Θ[atTop] answer` for *some unspecified* `answer` — i.e. determine the $\Theta$-class, no function prejudged | no closed-form conjecture stated (see §4) | 1/13 lower bound only; order of $g$ explicitly not claimed |

**Quantifier check (FC, verbatim substance):** $g$ is the *largest universally
guaranteed* $m$ (supremum over $m$ such that *every* $n$-host admits $B$ with
$|B|\ge m$). This matches the repo's min-of-maxima form; the two coincide
because the defining set is nonempty ($0$) and bounded by $n$ (FC comment;
repo `Independent787.same_extremum`). No discrepancy found. **Distinct-pairs
convention is identical in all sources** — there is no diagonal-pair condition
anywhere in the literature statements.

FC variant theorems present in the fetched file (all `sorry` in FC itself;
two carry Palomar formal-proof tags — see §7, E8): `variants.integers`
($g_{\mathbb Z}=g_{\mathbb R}$, Choi), `variants.klarner`
($\exists c>0,\ \forall^\infty n,\ c\log n\le g$), `variants.choi`
($\forall\varepsilon>0,\forall^\infty n,\ g\le n^{2/5+\varepsilon}$),
`variants.sanders` ($\exists c>0,\forall^\infty n,(\log n)^{1+c}\le g$),
`variants.ruzsa` ($\exists C>0,\forall^\infty n,\ g\le\exp(C\sqrt{\log n})$),
`variants.beker` ($\forall c\in(0,1/68),\forall^\infty n,(\log n)^{1+c}\le g$,
docstring cites [Be25, Theorem 1.2]). **FC's docstring gloss
"$(\log n)^{1+1/68+o(1)}\ll g(n)$" has the wrong $o(1)$ sign** (correct:
$1+1/68-o(1)$, i.e. every fixed $c<1/68$); the formal statement itself is
correct. This error was inherited by REVIEW/paper — see §7, E1.

---

## 2. Lower bounds (primary statements)

### 2.1 Sanders 2021 — first $(\log n)^{1+c}$ bound, unspecified $c$

- **Bibliographic identity (verified):** T. Sanders, *The Erdős–Moser sum-free
  set problem*, Canad. J. Math. **73**(1) (2021) 63–107.
  DOI 10.4153/S0008414X1900049X; published online 23 Sep 2019
  (Cambridge Core page, fetched 15 Dec 2026: "Canad. J. Math. Vol. 73 (1),
  2021 pp. 63–107"). arXiv:1804.03356 (v1 10 Apr 2018; v3 31 Jul 2019,
  "47 pages. Corrections and clarifications"; journal_ref field says
  "Canad. J. Math. 2019" = online year — cite the 2021 issue).
- **Abstract (arXiv:1804.03356 abs page, fetched):** "We show that if $A$ is a
  finite set of integers then it has a subset $S$ of size
  $\log^{1+c}|A|$ ($c>0$ absolute) such that $s+s'$ is never in $A$ when $s$
  and $s'$ are distinct elements of $S$."
- **Theorem 1.2 (arXiv html v3, §1):** "For every finite set of integers $A$
  we have $M(A)=\log^{1+\Omega(1)}|A|$." **Logarithm base 3** in the
  $\log_3^{1+c}$ form (journal abstract: "(The logarithm here is to base 3.)";
  base 3 is needed for the small-$|A|$ statement, §1 fn2). Asymptotically
  base-free: $(\log_3 n)^{1+c}\asymp(\log n)^{1+c}$ up to the constant
  $(\ln3)^{-(1+c)}$, absorbed in $\gg$.
- **Hosts:** arbitrary finite subsets of $\mathbb Z$ (not intervals — the whole
  point of the integer order/divisibility argument, §3). Real hosts follow via
  Choi's $\mathbb Z\!\leftrightarrow\!\mathbb R$ reduction (Beker §1 fn1).
- **Explicit $c$:** none. Sanders Prop. 2.7 gives $|A|\le\exp(k^{C+o(1)})$ for
  "some absolute $C>0$"; text: "A value of $C$ could be calculated … but there
  is considerable scope for optimising it" (§2). No numeric exponent exists
  in Sanders to compare with $1/68$.
- **What Sanders asks next (§2, verbatim substance):** "the natural next
  question is whether or not $M(A)=\log^{2+\Omega(1)}|A|$." I.e. Sanders's own
  stated successor target is $(\log n)^{2+\Omega(1)}$, **not**
  $\exp(c\sqrt{\log n})$ (relevant to §4).

### 2.2 History before Sanders (quoted in primary sources)

From Sanders §1 and Beker §1 (both fetched; mutual agreement):

- Erdős–Moser: $M(A)\to\infty$; Klarner: $M(A)=\Omega(\log|A|)$ (proof lost,
  via [Cho71 † p.630] per Sanders).
- Sudakov–Szemerédi–Vu 2005 [SSV05, Thm 1.1]: first super-logarithmic bound
  $\phi(n)\ge g(n)\log n$, $g(n)=(\log^{(5)}n)^{1-o(1)}$ (5-fold log).
- Dousse 2013: $g(n)=(\log^{(3)}n)^{\Omega(1)}$.
- Shao 2015 [Cor 1.3]: $M(A)\ge(\log\log|A|)^{1/2-o(1)}\log|A|$.
- Ruzsa greedy improvement $M(A)>2\log_3|A|-1$ (lower half of [Ru05] Thm).

None of these is $(\log n)^{1+c}$; Sanders is the first with that shape.

### 2.3 Beker 2025/2026 — explicit $c<1/68$, new route, now published

- **Bibliographic identity (verified 15 Dec 2026):** A. Beker, *The
  Erdős–Moser sum-free set problem via improved bounds for
  $k$-configurations*, **Int. Math. Res. Notices 2026(20), article rnag235**,
  DOI 10.1093/imrn/rnag235 (Crossref record + DOI resolver + Cambridge
  Sanders page citing it, all fetched). arXiv:2501.10203 (v1 17 Jan 2025;
  **v2 2 Oct 2026**, "Final version, incorporating the referee's comments and
  correcting an error in the proof of Lemma 2.2 in the previous version. To
  appear in International Mathematics Research Notices"). **The
  "to appear" status in REVIEW/paper is now stale** — see §7, E2.
- **Theorem 1.2 (v1 and v2, identical exponent/range; §1):** "Let
  $c\in(0,\frac1{68})$ be arbitrary. Then for any sufficiently large finite
  set $A\subseteq\mathbb Z$, there exists a subset $B\subseteq A$ of size at
  least $(\log|A|)^{1+c}$ such that $b_1+b_2\notin A$ for any distinct
  $b_1,b_2\in B$." Corollary form stated in text: $\phi(n)=\Omega((\log n)^{1+c})$
  with $c=\frac1{69}$; "We do not claim any improvement in the value of $c$"
  (vs Sanders). Correct shorthand: $(\log n)^{1+1/68-o(1)}$ (every fixed
  $c<1/68$, threshold may depend on $c$).
- **Theorem 1.1 (configuration input):** $\exists C>0$: $\alpha\in(0,1]$,
  $k\ge2$, $N\ge\exp(Ck^{68}\log(2/\alpha)^{16})$ ⇒ every $A\subseteq[N]$ of
  density $\ge\alpha$ contains a non-degenerate $k$-configuration.
  **Theorem 3.1** (finite-group form): $G$ finite abelian of **odd order**,
  $k\ge2$, density $\alpha>0$ ⇒
  $\mathbb P(\frac{x_i+x_j}2\in A\ \forall\,1\le i\le j\le k)\ge\exp(-O(k^{68}\mathcal L(\alpha)^{16}))$.
  Note $i\le j$ includes diagonals in the *counting* statement (generators in
  $A$); non-degeneracy is distinctness of generators.
- **Deduction (§4):** Prop. 4.1 = Sanders Prop. 2.7 with explicit constants:
  $k$ large, $X\subseteq Y\subseteq\mathbb Z$, $|X|\ge\exp(k^{68+o(1)})$,
  $|Y|\le(1+k^{-29})|X|$ ⇒ $\exists S\subseteq X$, $|S|=k$, sum-free w.r.t. $Y$.
  Via Prop. 4.2 ($|X'|\gg k^{-29}|X|$, $|X'+X'|\ll k^{181}|X'|$,
  $(2X')\cap Y=\varnothing$) + Lemma 4.3 (Freiman-2 embedding into odd cyclic
  group, density $\gg k^{-724}$) + Thm 3.1. Thm 1.2 then follows by Sanders's
  deduction (not repeated in Beker).
- **Hosts:** final Thm 1.2 is for **arbitrary finite $A\subseteq\mathbb Z$**
  (hence $\mathbb R$ via Choi). Interval $[N]$ / odd-order groups appear only
  in the configuration input (Thms 1.1/3.1), exactly as REVIEW §10.1(b) says.
- **Route ceiling (verbatim substance, §1):** "the approach … via
  $k$-configurations is a priori limited to the range $c<1$. Our arguments
  could probably be optimised and as a result one could bring the value of
  $c$ closer to $1$. It is not clear whether one can get arbitrarily close
  to $1$…" — i.e. Beker's route caps at $(\log n)^{1+c}$, $c<1$ (at most
  $(\log n)^2$ shape), and whether $c\to1$ is open. **Beker states no
  $\exp(c\sqrt{\log n})$ lower-bound conjecture.**
- **v1 → v2 differences relevant to the exponent (both HTMLs fetched and
  compared):** Thms 1.1/1.2/3.1 statements and the $68$ are **unchanged**.
  Changes: (i) §2 graph-counting lemma restructured — v1 Lemma 2.2 →
  v2 Lemma 2.3, and v2 Thm 2.1 gains a third alternative (iii) (v1 had only
  (i)/(ii); v2 Remark 2.2 explains (iii) is kept separate to avoid
  polylog loss); (ii) affiliation Zagreb → Stanford; (iii) v2 adds the
  Raghavan paragraph (§2.5 below); (iv) v2 comment records the Lemma 2.2
  proof error corrected. **No exponent change.** Any citation of "Beker
  Lemma 2.2" is v1-numbering; in v2 the same lemma is Lemma 2.3 (§7, E6).

### 2.4 Zhi 2026 — claimed $c<1/36$, unrefereed, v1 only

- **Bibliographic identity (verified):** Y. Zhi, *Branch-Sensitive Density
  Increments for $k$-Configurations*, arXiv:2610.03750v1, **submitted
  25 Sep 2026** (abs page fetched; "Comments: 0" — no journal-ref field, no
  acceptance note). Single version as of 15 Dec 2026. The arXiv browse
  context shows 2026-10 (listing month); submission date is 25 Sep 2026.
- **Theorem 1.3 (§1.2):** "Let $c<1/36$. For every sufficiently large finite
  non-empty $A\subseteq\mathbb Z$, $\exists B\subseteq A$, $|B|\ge(\log|A|)^{1+c}$,
  $b_1+b_2\notin A$ for distinct $b_1,b_2\in B$." Via Thm 1.1 (odd-order finite
  abelian groups, $k\ge2$): $\mathbb P\ge\exp(-C\Phi)$,
  $\Phi=k^{36}L^6\Lambda^6+k^{34}L^8\Lambda^5+k^{32}L^{14}\Lambda+k^{30}L^{16}$,
  $L=\log(2/\alpha)$, $\Lambda=L+\log(2k)$; Cor. 1.2 = interval version.
  Abstract: "one may replace the exponent $68$ in Beker's $k$-configuration
  route by $36$".
- **Referee status:** **unrefereed preprint** (no journal version found;
  arXiv comments empty). It cites Beker as "arXiv:2501.10203, 2025" [Zhi ref
  1] and uses **v1 numbering** (its Lemma 2.1/Prop. 2.2 refer to Beker's
  "Lemma 2.2", Prop. 3.2/3.4, Cor. 3.5, Prop. 4.1/4.2) — i.e. Zhi was written
  against Beker v1, submitted a week before v2 appeared. In v2 numbering
  Beker's Lemma 2.2 is Lemma 2.3. The $68\to36$ claim is unaffected (exponent
  unchanged in v2).
- **Independent local check (internal):** repo
  `paper/zhi_1_36_local_audit.md` recomputed the branch budgets
  ($36=29{+}5{+}2$ rank×width accounting), Gram-tail and trichotomy constants,
  and the finite-group→interval wrapper; verdict: bookkeeping checks out
  conditional on imported Beker/FHHK backends, **no counterexample found, not
  an independent proof**. Zhi remains a *claim*, weaker than 1/13 in any case
  ($1/36<1/13$).

### 2.5 Follow-ups / possible successors searched (15 Dec 2026)

- **Raghavan 2026** (arXiv:2603.27045v3, 15 May 2026; Rushil Raghavan,
  *Improved Bounds for 3-Progressions*): Roth bound
  $|A|\le N\exp(-\Omega((\log N)^{1/6-o(1)}))$ for 3-AP-free $A$ (Thm 1.4).
  Beker v2 §1 cites it as future work ("Incorporating the techniques of
  [18] would likely lead to an improvement in the results of the present
  paper; we leave this for future work"). **No 787 exponent from Raghavan
  exists in any source found** — it is a pointer, not a successor bound.
  Status: unrefereed preprint (v3, "Comments welcome!").
- **arXiv title search `ti:"k-configurations"`** (API, 15 Dec 2026): only
  Beker (2501.10203) and Zhi (2610.03750) in arithmetic combinatorics (other
  hits are unrelated geometry/physics). No third $k$-configuration paper.
- **arXiv `all:"Erdos-Moser" OR all:"sum-avoiding"`**: Sanders + Tao–Vu
  qualitative group version (arXiv:1603.03068, Discrete Anal. 2016 — torsion
  groups, no quantitative $\phi(n)$ bound) + noise. No 2025–26 successor.
- **Reiher–Zotova arXiv:2604.02894** (*Large sum-free sets in finite vector
  spaces II*): classical sum-free ($B+B$ disjoint from $B$) in
  $\mathbb F_p^n$ — **different problem, excluded** (appears in generic
  "sum-free 2026" searches).
- **Internal 1/44 sketch:** repo `paper/asymptotic_closure_synthesis.md` §2
  (asymmetric peeling Lemma 2.2 proved standalone; substitution into Beker
  giving $68\to44$ explicitly **unverified**, integration not written out).
  External review (erdosproblemaday.com, 25 Nov 2026, fetched): verdict
  **UNVERIFIED** ("named but never stated … exponent table asserted").
  **Do not cite 1/44 as established**; in any case $1/44<1/36<1/13$.
- **14/13 priority searches:** see §5. No prior 14/13 (or bare $1/13$) claim
  for #787 was found in this run or in REVIEW's 14 Dec searches.

---

## 3. Upper bounds (primary statements)

### 3.1 Ruzsa 2005 — the matching-shape upper bound (verified primary form)

- **Bibliographic identity:** I. Z. Ruzsa, *Sum-avoiding subsets*, Ramanujan
  J. **9**(1–2) (2005) 77–82. DOI 10.1007/s11139-005-0826-4.
- **Theorem (p. 77, unnumbered; quoted in zbMATH/MaRDI review Q2574045 and
  transcribed from page images at erdosproblems.ai, both fetched):**
  $$\frac{2}{\log 3}\log n-1\;<\;l(n)\;\ll\;e^{\,c\sqrt{\log n}}
  \quad\text{with arbitrary }c>\sqrt{8\log 2}.$$
  Definitions (p. 77): $S\subset A$ sum-avoiding iff $s+s'\notin A$ for
  $s,s'\in S$, $s\ne s'$; $\lambda(A)$ max size; $l(n)=\min|A|=n\lambda(A)$
  over $A\subset\mathbb N$.
- **Precise form (answers the brief):** for **every $c>\sqrt{8\log2}$**
  (strict; the $\log n$ factor in $2^dr\ll(\log n)e^{\sqrt{8\log2}\sqrt{\log n}}$
  is absorbed by enlarging $c$), $l(n)\ll e^{c\sqrt{\log n}}$ — i.e.
  $g(n)\le\exp((\sqrt{8\log2}+o(1))\sqrt{\log n})$ in $O$-form. **All $n$**,
  not merely a subsequence: §2 builds $U_r\subset\mathbb Z^d$ with
  $|U_r|>n$ and $\lambda(U_r)\ll e^{c\sqrt{\log n}}$, then truncates to exactly
  $n$ (truncation cannot increase $\lambda$). Hosts are positive integers;
  $g_{\mathbb R}(n)\le l(n)$ since positive-integer hosts are real hosts, and
  Choi identifies $\mathbb Z/\mathbb R$ values. FC form:
  `variants.ruzsa`: $\exists C>0,\forall^\infty n,\ g\le\exp(C\sqrt{\log n})$
  (docstring: "[Ru05] proves it in the form $\exp(O(\sqrt{\log n}))$").
- **Construction (§2, pp. 78–79):** $B_r=\{x\in\mathbb Z^d:\sum x_i^2\le r\}$,
  $U_r=(B_r{+}y)\cup 2(B_{r-1}{+}y)\cup\cdots\cup 2^{r-1}(B_1{+}y)$ (carry-free /
  2-adic dilates of lattice balls about a shifted centre $y$), claim
  $\lambda(U_r)\le 2^dr$ (pigeonhole over $\Lambda/2\Lambda$ cosets +
  parallelogram norm-drop: same-coset pair has midpoint in a strictly smaller
  ball). **It is a multi-scale union, not a single sphere** — a single
  equal-norm sphere satisfies $\alpha\ge|S|/2^d$ (orthant bound; repo
  `single_sphere_orthant_lower_bound`, internal Lean, consistent).
  Sanders §1 describes it as "adapted a classical construction of Behrend".
- **Restatements:** Sanders Thm 1.1 (Ruzsa): "Given a natural number there is
  a set $A$ of that size such that $M(A)=\exp(O(\sqrt{\log|A|}))$" — implicit
  constant left unspecified. Beker §1: "$\phi(n)\le\exp(O(\sqrt{\log n}))$.
  This is the best known upper bound to date."
- **Caution:** erdosproblems.com displays
  "$(\log n)^{1+c}\ll g(n)\ll\exp(\sqrt{\log n})$" — read literally with
  constant $1$ this **overclaims** Ruzsa ($c>\sqrt{8\log2}\approx2.355$ is
  required; $\exp(\sqrt{\log n})$ alone is stronger than proved). Always
  write $\exp(O(\sqrt{\log n}))$ or $\exp((\sqrt{8\log2}+o(1))\sqrt{\log n})$.

### 3.2 Earlier upper bounds (history, quoted in primaries)

Erdős [Er65]: $M(A)\le\frac13|A|+O(1)$; Selfridge: $(\frac14+o(1))n$;
Choi [Ch71, (2)]: $M(A)\le|A|^{2/5+o(1)}$; Baltz–Schoen–Srivastav [BSS00,
Cor. 3]: $O((n\log n)^{2/5})$ (Sanders §1 fn1: equivalently [BSS99, Cor. 1]).
All superseded by Ruzsa 2005. No post-2005 upper-bound improvement was found
(Beker §1: Ruzsa "best known upper bound to date"; FC docstrings agree).

### 3.3 Internal tower/lattice notes — classification (not literature)

The following are **repo-internal** results (proved on paper / Lean-checked
internally per repo records). They do **not** improve the literature upper
bound and must not be cited as such:

| Internal claim | Source | Status / scope |
|---|---|---|
| Fixed-$\ell_p$ ball tower optimal constant $2\sqrt{s_p\log2}$ ($s_p=\max(p,2)$); $=\sqrt{8\log2}$ for $1<p\le2$ | `paper/lp_ball_tower_obstruction.md` | Proved on paper for that centered nested-ball family only; no improvement over Ruzsa (matches his constant) |
| Separated centered-ball diagonal towers satisfy $M(A)\ge\exp(c_a\sqrt{\log n})$ (i.e. cannot beat $\sqrt{\log}$ barrier) | `paper/luna_actual_ball_tower.md` (Eq. 7) | Proved (paper) for the specified tower family; obstruction, not a construction improvement |
| Variable-ball / variable-lattice tower obstructions ($\log n=O((\log C_T)^2)$) | `paper/luna_variable_ball_tower.md`, `luna_variable_lattice_tower.md`, `luna_unrestricted_lattice_tower.md` | Internal obstructions for those models |
| $D_d$ checkerboard sharpening ($\|(u-v)/2\|^2\ge2$), finite crossovers ($D_5,L{=}37$: $k\le1185$, $n>k^2{+}3k{-}11$); $E_8$/Leech finite crossovers; $g(n)\le11$ for $n\le143$ witnesses | `paper/asymptotic_closure_synthesis.md` §3; `AsymptoticClosureStandalone.lean` | Internal Lean/C++ finite-$n$ results; asymptotic constant still Ruzsa's family constant — **no external source**; do not present $D_d$/$E_8$ as literature upper bounds |

**Unverifiable-as-literature:** the $D_d/E_8/\Lambda_{24}$ finite crossovers
and the $D_5,L{=}37$ headline have no external primary source (repo Lean/C++
only). They are consistent with Ruzsa's mechanism (norm drop ≥2 on $D_d$)
but improve no asymptotic exponent or constant.

---

## 4. Gap map and what "solving" requires

Notation: $\phi(n)=g(n)$ (Choi identification). "Form" = shape of bound.

| Bound | Statement | Source (primary) | Status |
|---|---|---|---|
| Lower: Klarner | $\phi(n)\gg\log n$ | via Sanders §1/Beker §1/FC | refereed history |
| Lower: SSV/Dousse/Shao | $\phi\ge(\log\log n)^{1/2-o(1)}\log n$ (Shao best of the three) | Sanders §1, Beker §1 | refereed history |
| Lower: Sanders | $\phi(n)\ge(\log n)^{1+c}$, $\exists$ absolute $c>0$ unspecified ($\log_3$ form) | [Sa21, Thm 1.2] | **refereed** (Canad. J. Math. 2021) |
| Lower: Beker | $\forall$ fixed $c<1/68$, $\phi\ge(\log n)^{1+c}$ (arbitrary $\mathbb Z$ hosts) | [Be25, Thm 1.2] | **refereed** (IMRN 2026(20) rnag235) |
| Lower: Zhi (claim) | $\forall\,c<1/36$, $\phi\ge(\log n)^{1+c}$ | arXiv:2610.03750v1 Thm 1.3 | **unrefereed** preprint claim |
| Lower: repo 1/13 | $\phi(n)\ge c(\log n)^{14/13}/(\log\log n)^{22/13}$, $\exists c>0$ (no value) | frozen Lean release (internal) | Lean-checked (internal); implies $(\log n)^{1+c'}$ $\forall c'<1/13$ |
| Lower: repo 1/44 | $c<1/44$ | internal sketch only | **unverified** — do not cite as known |
| Upper: Erdős/Choi/BSS | $\phi\le n^{2/5+o(1)}$ (best pre-Ruzsa) | history §3.2 | superseded |
| Upper: Ruzsa | $\phi(n)\ll e^{c\sqrt{\log n}}$, $\forall c>\sqrt{8\log2}$; i.e. $\exp(O(\sqrt{\log n}))$, all $n$ | [Ru05, Thm p.77] | **refereed**, best known |

**Gap:** lower $(\log n)^{1+1/13-o(1)}$-shape (polylog) vs upper
$\exp(\Theta(\sqrt{\log n}))$-shape (subpolynomial exponential). On log scale:
$\log\phi$ is between $\approx\frac{14}{13}\log\log n$ and
$\approx\sqrt{8\log2}\sqrt{\log n}$ — an enormous gap; no logarithmic-scale
matching anywhere near.

**Is the square-root lower conjecture stated in any primary source? No.**
Searched: Sanders (asks $\log^{2+\Omega(1)}$, §2.1), Beker (route capped at
$c<1$; closeness to 1 open, §2.3), Zhi (no conjecture beyond $c<1/36$),
Green *100 Open Problems* Problem 2 (asks only whether $(\log n)^{100}$ is
attainable — far weaker than $\exp(c\sqrt{\log n})$; updated 2025 note cites
Beker $c=1/69$), FC (asks for $\Theta$-class with `answer` unspecified),
erdosproblems.com (asks "Estimate $g(n)$", no conjectured order). **The
$\exp(\Theta(\sqrt{\log n}))$ target is the repo project's hypothesis**
(CURRENT_STATUS A3: "square-root hypothesis — neither proved nor refuted"),
**folklore at best, not a stated literature conjecture.** Paper wording must
not attribute it to Erdős/Green/Sanders.

**What a full solution requires (precise):**

1. FC's "solving" = exhibiting `answer` with $g=\Theta(\text{answer})$:
   matching lower and upper bounds of the **same shape** (up to constant
   factors in $g$ itself, i.e. $\log g$ determined up to additive
   $O(1)$-multiplicative precision — stronger than $\log g=\Theta(\cdot)$).
2. If the true order were $\exp(\Theta(\sqrt{\log n}))$: need lower
   $\phi\ge\exp(c\sqrt{\log n})$ for **all large $n$ and all hosts**
   (equivalently $n_{\max}(k)\le\exp(O((\log k)^2))$) to match Ruzsa up to
   the constant in the exponent; matching the *constant* $\sqrt{8\log2}$
   would additionally require sharp-constant results on both sides
   (not needed for $\Theta$-solution). Alternatively the true order could be
   polylog $(\log n)^{\Theta(1)}$ or intermediate — then Ruzsa's upper bound
   would need improvement to match. **Either direction closes the problem;
   the shape itself is currently unknown.**
3. Intermediate milestones that do **not** solve #787: Green's
   $(\log n)^{100}$ (open, much weaker than square-root lower), Sanders'
   $(\log n)^{2+\Omega(1)}$ (open), Beker-route $c\to1$ (open). Any of these
   would be major progress but leaves the $\Theta$-class undetermined.

---

## 5. Priority assessment for the 14/13 bound

**Searches run in this track (15 Dec 2026):**

| # | String / query | Channels | Result |
|---|---|---|---|
| S1 | `"Erdos 787" OR "Erdos-Moser" "14/13" OR "1/13" exponent` | web | No prior 1/13 claim; hits = Beker/Zhi/FC/repo |
| S2 | `arXiv Erdős Moser sum-free 787 lower bound 2025 2026` | web + arXiv API | Beker, Zhi only; Raghavan (Roth, pointer); Reiher–Zotova (excluded, §2.5) |
| S3 | `ti:"k-configurations"` | arXiv API | Only Beker + Zhi (math hits) |
| S4 | `"1/44" Beker exponent asymmetric peeling` | web | Internal sketch + Nov 2026 unverified review only; no primary paper |
| S5 | `exp(c sqrt(log n))` lower conjecture | web | No primary statement of square-root lower conjecture (§4) |
| S6 | REVIEW 14 Dec 2026 exact-string `"14/13"`/`"1/13"` (reported §10.2) | web (prior) | No prior claim found (independent run, same conclusion) |

**Conclusion (search-limited):** as of 15 Dec 2026, no published or
preprinted claim with exponent $1/13$ in the form
$c(\log n)^{14/13}/(\log\log n)^{22/13}$ (or bare $(\log n)^{1+1/13}$) for
#787 was found. Best refereed explicit exponent: Beker $1/68$. Best
unrefereed claim: Zhi $1/36$. Repo 1/13 (Lean-checked) exceeds both in
exponent (modulo the $(\log\log n)^{-22/13}$ factor). **Absence of a found
claim is not proof of priority** — searches are web/arXiv-index-limited,
cannot exclude theses, non-indexed preprints, or concurrent work.

**Recommended wording (drop-in replacement for paper.tex §§1/3/16 priority
paragraphs; updates REVIEW §12 for Beker's publication):**

> Sanders proved $g(n)\ge(\log n)^{1+c}$ for some absolute unspecified $c>0$
> for arbitrary finite integer hosts [Sa21]. Beker gave an explicit range
> $c<1/68$ by a new route (k-configurations; IMRN 2026 [Be25]), and a 2026
> unrefereed preprint by Zhi (arXiv:2610.03750v1) claims $c<1/36$ by
> refining Beker's argument. We prove, in Lean, the bound
> $g(n)\ge c(\log n)^{14/13}/(\log\log n)^{22/13}$ for all sufficiently large
> $n$ and all hosts in $\mathbb Z$ or $\mathbb R$. Up to the
> $(\log\log n)^{-22/13}$ factor this improves the exponent to $1/13$; in
> particular it implies $(\log n)^{1+c'}\ll g(n)$ for every fixed $c'<1/13$.
> We do not claim a pure $(\log n)^{1+1/13}$ bound, an explicit $c$, or the
> asymptotic order of $g$. To our knowledge (literature searches checked
> 15 December 2026) no prior published claim with exponent $1/13$ in this
> form was found; absence of a found claim is not proof of priority (the
> searches are incomplete). The distinction between the refereed $1/68$
> result, the unrefereed $1/36$ claim, and the present machine-checked proof
> should be kept explicit. "Arbitrary host" is not new: it was already
> covered by Sanders, and explicitly with $c<1/68$ by Beker.

Avoid: "first $(\log n)^{1+c}$ bound", "new bound for arbitrary hosts"
unqualified, bare "exponent 1/13" without the loglog denominator, "best
known" without Beker/Zhi dates, any positive claim for 1/44, and any
attribution of an $\exp(\Theta(\sqrt{\log n}))$ conjecture to the literature.

---

## 6. Verified bibliography (drop-in ready)

| Key | Entry | Identifiers / status |
|---|---|---|
| Er65 | P. Erdős, *Extremal problems in number theory*, Proc. Sympos. Pure Math. VIII (1965) 181–189 (p. 187: problem; $\frac13n$ example) | FC ref |
| Ch71 | S. L. G. Choi, *On a combinatorial problem in number theory*, Proc. London Math. Soc. (3) **23** (1971) 629–642. DOI 10.1112/plms/s3-23.4.629 | $n^{2/5+o(1)}$ upper; $\mathbb Z\!\leftrightarrow\!\mathbb R$ |
| SSV05 | B. Sudakov, E. Szemerédi, V. H. Vu, *On a question of Erdős and Moser*, Duke Math. J. **129**(1) (2005) 129–155. DOI 10.1215/S0012-7094-04-12915-X | first superlog lower |
| Ru05 | I. Z. Ruzsa, *Sum-avoiding subsets*, Ramanujan J. **9**(1–2) (2005) 77–82. DOI 10.1007/s11139-005-0826-4 | Thm p.77: $l(n)\ll e^{c\sqrt{\log n}}$, $\forall c>\sqrt{8\log2}$ |
| Dou13 | J. Dousse, *On a generalisation of Roth's theorem … and applications to sum-free subsets*, Math. Proc. Cambridge Philos. Soc. **155**(2) (2013) 331–341 | $(\log^{(3)}n)^{\Omega(1)}$ |
| Sha15 | X. Shao, *Finding linear patterns of complexity one*, IMRN 2015(9) 2311–2327 | $(\log\log n)^{1/2-o(1)}\log n$ |
| BSS00 | A. Baltz, T. Schoen, A. Srivastav, *Probabilistic construction of small strongly sum-free sets via large Sidon sets*, Colloq. Math. **86**(2) (2000) 171–176. DOI 10.4064/cm-86-2-171-176 | $O((n\log n)^{2/5})$ |
| Sa21 | T. Sanders, *The Erdős-Moser sum-free set problem*, Canad. J. Math. **73**(1) (2021) 63–107. DOI 10.4153/S0008414X1900049X; arXiv:1804.03356 (2018–19) | Thm 1.2: $(\log n)^{1+c}$, $c$ unspecified; Thm 1.1 quotes Ruzsa |
| KM23 | Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, 933–973. DOI 10.1109/FOCS57990.2023.00059 | Roth input to Beker |
| FHHK | Y. Filmus, H. Hatami, K. Hosseini, E. Kelman, *Sparse graph counting and Kelley-Meka bounds for binary systems*, arXiv:2311.12248 | graph-counting input |
| Gr24 | B. Green, *100 open problems* (2024), Problem 2: $(\log n)^{100}$? | PDF: people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf |
| Be25 | A. Beker, *The Erdős–Moser sum-free set problem via improved bounds for $k$-configurations*, **IMRN 2026(20) rnag235**. DOI 10.1093/imrn/rnag235; arXiv:2501.10203 (v1 17 Jan 2025, v2 2 Oct 2026) | Thm 1.2: $c<1/68$; Thm 1.1/3.1: $k^{68}$ |
| Ragh26 | R. Raghavan, *Improved Bounds for 3-Progressions*, arXiv:2603.27045 (27 Mar–15 May 2026, v3) | Roth $1/6$; **not** a 787 bound |
| Zhi26 | Y. Zhi, *Branch-Sensitive Density Increments for $k$-Configurations*, arXiv:2610.03750v1 (25 Sep 2026) | Thm 1.3 claim $c<1/36$; **unrefereed** |
| FC787 | Formal Conjectures, `ErdosProblems/787.lean` (main, fetched 15 Dec 2026) + `GreensOpenProblems/2.lean` | statement file; main thm open (`sorry`) |
| EP787 | T. F. Bloom, *Erdős Problem #787*, erdosproblems.com/787 (fetched 15 Dec 2026) | "Estimate $g(n)$"; bounds display drops constants — see §7 E1/E4 |

---

## 7. Errors / staleness found in REVIEW.md and paper.tex (corrections)

| # | Location | Issue | Correction |
|---|---|---|---|
| E1 | REVIEW §10.1 (L584–585), §10.3; paper.tex §3 (L179), ref [3] (L725); inherited from erdosproblems.com display + FC docstring | "$(\log n)^{1+1/68+o(1)}$" — **wrong $o(1)$ sign**: Thm 1.2 gives every fixed $c<1/68$, i.e. $1{+}1/68-o(1)$ | Write "$(\log n)^{1+1/68-o(1)}$, i.e. $(\log n)^{1+c}$ for every fixed $c<1/68$" (threshold may depend on $c$). FC formal statement is correct; only its docstring gloss errs |
| E2 | REVIEW §10.1/§12; paper.tex §§1,3,16 ("to appear in IMRN") | Beker status stale: **published** IMRN 2026, Vol. 2026 Issue 20, rnag235 (DOI 10.1093/imrn/rnag235), Oct 2026 | Cite as IMRN 2026(20) rnag235; arXiv:2501.10203v2 for preprint version |
| E3 | REVIEW §10.1; paper.tex §3, ref [2] | Sanders log base omitted: primary abstract/Thm use $\log_3^{1+c}$ (base 3 essential for small-$n$ form) | Note "(logarithm to base 3 in [Sa21]; base-free asymptotically)". No mathematical error in $\gg$-form |
| E4 | REVIEW §10.1 ("Ruzsa (2005) $g(n)\ll\exp(O(\sqrt{\log n}))$"); erdosproblems display | Imprecise: primary is $\forall c>\sqrt{8\log2}$, $l(n)\ll e^{c\sqrt{\log n}}$ over $\mathbb N$-hosts, all $n$; erdosproblems' $\exp(\sqrt{\log n})$ (constant 1) overclaims | Write $\exp(O(\sqrt{\log n}))$ or $\exp((\sqrt{8\log2}+o(1))\sqrt{\log n})$; note $l$ vs $g$ + Choi transfer |
| E5 | REVIEW §10.2 / paper.tex §3, ref [4] ("September 2026") | Correct month, but add precision: submitted **25 Sep 2026**, v1-only, no journal comment; written against Beker **v1** (Lemma 2.2 numbering) | "arXiv:2610.03750v1 (25 Sep 2026, unrefereed; cites Beker v1 numbering)" |
| E6 | REVIEW §10/AUD-02; paper.tex §3 ("extraction threshold following its §4"); Zhi cross-refs | Beker v1→v2 renumbering: v1 Lemma 2.2 = **v2 Lemma 2.3**; v2 Thm 2.1 adds case (iii). AUD-02's "Thm 3.1 + Lemma 4.3" verified against **v2** (Lemma 4.3 exists in v2: Freiman embedding) — correct, but cite version explicitly | Always tag "Beker v2 (IMRN/arXiv v2) Lemma 2.3" vs "v1 Lemma 2.2"; exponent 68 unchanged |
| E7 | REVIEW §10.3(b) ("explicitly $c<1/68$ since Beker" for arbitrary hosts) | Correct for $\mathbb Z$ hosts; $\mathbb R$ hosts need Choi reduction (Beker fn1) — REVIEW states this elsewhere but §10.3(b) compresses it | Add "(ℝ via Choi)" wherever Beker arbitrary-host is quoted for $g_{\mathbb R}$ |
| E8 | REVIEW §3.3 (FC fetch, Dec 14) | FC file has since gained Palomar `formal_proof` tags (integers/klarner/choi/ruzsa variants; Yoo formalizations of the *upper* bounds, PALOMAR-2026-11-29-000137 / 2026-12-13-000008) and a `greens_2` file. Main thm still open. Tags do **not** affect lower-bound priority | Update FC description; do not mistake Palomar tags for new bounds |
| — | REVIEW §10.1 dates/pages, Sanders identity, Zhi $c<1/36$, "no prior 14/13 found" | **Verified correct** (Sanders 73:63–107 ✓; Beker Thm 1.2 range ✓; Zhi Φ/exponent ✓) | No change beyond E1–E7 |

*No other citation errors found. In particular REVIEW's central priority
calibration (refereed 1/68 vs unrefereed 1/36 vs Lean 1/13 with loglog
denominator; absence-of-evidence caveat) is confirmed and retained in §5.*

---

## 8. Method note / limits

Primary fetches this run: arXiv abs+HTML for 1804.03356 (v3, v2), 2501.10203
(v1+v2 HTML compared), 2610.03750 (abs+HTML+references via shell),
2603.27045 (abs+HTML); Crossref API for 10.1093/imrn/rnag235; DOI resolver;
FC 787.lean raw (main); erdosproblems.com/787; Cambridge Sanders page;
MaRDI/zbMATH Ruzsa review + erdosproblems.ai Ruzsa transcription (page-image
read — Ruzsa PDF itself is paywalled (Springer), so the p.77 theorem is
verified via zbMATH review verbatim quote + transcription, cross-checked
against Sanders Thm 1.1 and Beker §1); Green open-problems PDF (Problem 2 +
2025 update, via search excerpt of the PDF text).
Search-limited conclusions are marked as such (§§4–5). No Lean builds run.
Internal repo claims are labelled internal throughout (§3.3).
