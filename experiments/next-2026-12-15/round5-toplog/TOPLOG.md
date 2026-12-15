# Round 5 Track R5-C: TOP-log Freiman counting — the $\mu(C,B)$ minimal-density problem

- **ID / date / track:** `2026-12-15-round5-toplog-01` (this note) /
  2026-12-15 / R5-C subagent / `experiments/next-2026-12-15/round5-toplog/`
  (only place written). Numerics records
  `records/2026-12-15-round5-toplog-01.md` (exact $\mu$) and `-02`
  (exponents + toy) in `records/`.
- **Scope:** TOP.md §4.3/§8 repaired TOP-log step: for a central dyadic box
  $C$, determine $\mu(C,B)/|{\rm Mid}(C)|$. Paper math + exact Python;
  no Lean.
- **Sources read first:** `AGENTS.md`; `round4-top/TOP.md` (literal TOP
  false §2; TOP-weak proved §3.2; §4.3 Freiman gap; §4.4 log-power
  accounting; §5 coverage; §8 gap statement); `round3-g1pp/G1PP.md`
  §§4–5 (improved candidate, Lemma TOP); overnight
  `phase1-lemmaM/REFUTATION.md` (hybrid family, §5.D min-hit-probability
  lesson); construction `STATUS.md` §4.7 (Cantor subcube).

## Verdict summary

| Object | Verdict |
|---|---|
| **TOP-log as stated in TOP §8** ($\mu/|\mathrm{Mid}|\asymp(\log|C|)/B$ under only $B\to\infty$, $(\log|C|)/B\to0$) | **FALSE** [Proved §2.2]. Singleton family $C=[4]^s$, $B=|C|/2$: $\mu_{\rm dens}=1/(7^s-2^s)$, ratio to $(\log|C|)/B$ is $\asymp(4/7)^s/(s)\to0$. One central sum gives a perfect matching, $\alpha_C=|C|/2=B$. This also refutes TOP §7.4's family unconditionally (no Freiman step needed there). Missing regime hypothesis: $B/|C|\to0$. |
| **Repaired TOP-log-N** (necessity: $\alpha_C\le B\Rightarrow$ density $\gtrsim(\log|C|)/B$, regime $\mathcal R$: $B\to\infty$, $(\log|C|)/B\to0$, $B/|C|\to0$) | **OPEN at (APH)** [§3]. Proved: density $\gtrsim (|C|/|{\rm Mid}^*|)/B$ (Turán, §2.1). Elementary counting for every structured family tried (APs, intervals, random $U$, subcubes) gives only $1/B$ (fractional) or $1/B^2$ (random $U$). The $\log$ needs the named AP-hitting theorem **(APH)** (§3.3); known quantitative Szemerédi bounds (fixed $k$, constants tower/exponential in $k$) do not supply it at $k\approx B\gg\log|C|$. |
| **Repaired TOP-log-S** (sufficiency: density $\varepsilon\asymp(\log|C|)/B$ random $Y$ gives $\alpha_C\le B$) | **OPEN at (FD), and the union-bound route is provably dead** [§4]. Generic and AP strata union-bound fine. Intermediate strata: the Freiman counting bound (★) the union bound needs is **false** — subsets of intervals of length $fB$ give $\log\#\{U:|{\rm Mid}(U)|\le 2fB\}=\Omega(B)$ vs budget $\varepsilon DB=O(\log|C|)$ when $B\gg\log|C|$ (explicit family, §4.3, exponents table). Known Freiman container counting (Green–Ruzsa/Sanders, quoted §4.2) is sharp in its $B\log f(D)$ term; no improvement of $d(D),f(D)$ can rescue (★). Exponential-in-$d$ loss is *not* the issue (encoding to $\mathbb Z$ costs only $\log|{\rm Mid}|\le2\log|C|$). Sufficiency itself is not disproved; it needs the per-GAP large-deviation statement **(FD)** (§4.5), not in the literature in this form. |
| **Exact small cases** (§5) | [Numerical-exact, CP-SAT OPTIMAL except labelled brackets] $B=1$: density $1$. $B=2$: density $\to1/2$ (parity; exact to $|C|=64$). $B=3$: $0.23$–$0.49$ in finished cases, brackets $[62,104]$ on $(8,8)$, $[44,61]$ on $(64)$. $B=|C|/2$: $\mu=1$. Fixed-$B$ cases sit outside $\mathcal R$ (and $(\log|C|)/B>1$ often): they refute the unrepaired statement and support the regime restriction; they do not test the $\log$ in $\mathcal R$. |
| **TOP-log $\Rightarrow$ improved candidate $\alpha\le A$?** (§6) | **No, either direction.** Granting TOP-log-S with explicit constant $K_1$: intermediate shapes ($2\le s\le d-1$) see only base density $q_0\approx2^{-d}/3$, giving only $\alpha\lesssim K_1(\log|C|)/q_0+2s\approx A^{3/2}{\rm polylog}$, not $A$. Granting TOP-log-N($\mathcal R$): the same shapes (via corner recursion, effective density $q_0$) would force $\alpha>A$ — i.e. refute the improved candidate. Both conditional; neither unconditional. |

Labels: **[Proved]** complete here; **[Proved modulo quoted]** ALT/Freiman
forms quoted in §4.2; **[Numerical-exact]** CP-SAT OPTIMAL finite cases;
**[Conditional]** = under named (APH)/(FD); **[Heuristic]** = scaling
argument labelled as such (the toy in §4.5 is mechanism-only).

---

## 1. Fixed normalisation (from TOP.md §3, §8)

Work at $\ell=1$ on centres (TOP §1.1 transversal reduction; $\ell>1$
multiplies pool counts, stated where quoted from G1PP).

**Box.** $C=\prod_{i=1}^d[0,m_i-1]\subset\mathbb Z^d$, $m_i\ge1$ integers.
For TOP: $C=C(T)$ for a dyadic tile $T$ with even sides $M_i\in\{1\}\cup
\{4,6,8,\dots\}$, $m_i=M_i/2$ ($m_i=1$ if $M_i=1$); support
$s=\#\{i:m_i>1\}$. $|C|=\prod m_i$. (TOP §3.3 test family: $M_i=8$, $m_i=4$,
$C=[4]^s$.)

**Pool.** Sums $\sigma=a+b$ digitwise. TOP's ${\rm Mid}(C)=\prod_i[0,2m_i-2]$
(includes diagonal $a=b$ sums), $|{\rm Mid}(C)|=\prod_i(2m_i-1)$.
The graph $G(C,Y)$ joins *distinct* $a\ne b$ iff $a+b\in Y$, so the
relevant pool is
$${\rm Mid}^*(C)=\{a+b:a,b\in C,\ a\ne b\},\qquad
|{\rm Mid}^*(C)|=\prod_i(2m_i-1)-2^{s},$$
since the only diagonal-only sums are the $2^s$ corners
$\sigma_i\in\{0,2m_i-2\}$ ($i\in{\rm supp}$), and every other
$\sigma\in{\rm Mid}(C)$ has a representation with $a_i\ne b_i$ in some
coordinate, hence $a\ne b$ [elementary, §9 scripts use exactly this pool].
TOP §8 writes $\mu/|{\rm Mid}(C)|$; we use $|{\rm Mid}^*(C)|$ throughout
(difference negligible except $m_i=2$ small cases, where it is exact):
$$\mu_{\rm count}(C,B)=\min\{|Y|:Y\subseteq{\rm Mid}^*(C),\ \alpha(G(C,Y))\le B\},
\qquad \mu_{\rm dens}=\mu_{\rm count}/|{\rm Mid}^*(C)|,$$
for $1\le B<|C|$ ($\mu=0$ if $B\ge|C|$; excluded). Equivalently
$\alpha\le B$ iff every $U\subseteq C$ with $|U|=B+1$ has
${\rm Mid}(U)\cap Y\ne\varnothing$, where ${\rm Mid}(U)$ = distinct-pair
sums of $U$. Natural logs. TOP §3.1: pair sums of $C(T)$ are exactly
${\rm Top}(T)={\rm Mid}(C)$ shifted, so $\mu$ on $C$ *is* the Top-density
problem with no $2^s$ (Lemma 3.1 there: $\alpha_T\le\alpha_C+2s$ when
$Y\supseteq{\rm Mid}(T)\setminus{\rm Top}(T)$).

**Conjecture under test (TOP §8).** $\mu_{\rm dens}\asymp(\log|C|)/B$.
**Regime $\mathcal R$ (repair proposed here):**
$B\to\infty$, $(\log|C|)/B\to0$, **and** $B/|C|\to0$.
Application (G1′′): $B=A\approx\lambda^3$, $\log|C|\approx\lambda$ for
the global tile, $|C|\approx e^\lambda$: $\mathcal R$ holds with room
to spare. §2.2 shows the third condition cannot be dropped.

## 2. Proved bounds

### 2.1 Turán lower bound [Proved]

**Proposition 2.1.** For $1\le B<|C|$, $\mu_{\rm count}\ge |C|/B-1$, i.e.
$\mu_{\rm dens}\ge (|C|/|{\rm Mid}^*|)\,(1/B-1/|C|)$.

*Proof.* $G=G(C,Y)$, $n=|C|$, edges $E=\sum_{\sigma\in Y}r^{\rm un}(\sigma)$
where $r^{\rm un}(\sigma)\le n/2$ (pairs for fixed $\sigma$ are disjoint).
Turán/Caro: $\alpha\ge n/(\bar d+1)$, $\bar d=2E/n$. $\alpha\le B$ gives
$n^2\le B(2E+n)$, $E\ge n^2/(2B)-n/2$, and
$|Y|\ge E/(n/2)\ge n/B-1$. ∎ (TOP §3.2/§8 state the weaker
$(|C|/|{\rm Mid}|)/(4B)$ via their ordered-pair ALT convention; same
order, constants differ by pair convention.)

For large sides $|C|/|{\rm Mid}^*|\approx2^{-s}$: this is TOP-weak,
density $\gtrsim2^{-s}/B$. No $\log$ from alteration (TOP §4.1: Turán is
sharp for general graphs — disjoint cliques — so any $\log$ must use
sum structure).

### 2.2 Singleton theorem: TOP-log as stated is false [Proved]

**Theorem 2.2.** Let $\sigma^*=(m_i-1)_i\in{\rm Mid}^*(C)$ (centre sum).
$Y=\{\sigma^*\}$ gives $\alpha= (|C|+{\rm fix})/2$ where
${\rm fix}=1$ if all $m_i$ odd, else $0$. Hence if
$\lceil|C|/2\rceil\le B<|C|$ then $\mu_{\rm count}=1$.

*Proof.* $a\mapsto\sigma^*-a$ is an involution on $C$ without (resp. one)
fixed point; $Y=\{\sigma^*\}$ makes $G$ the matching of its 2-cycles
(resp. plus one isolated fixed point), so $\alpha$ = #cycles
$(+$1$)$. $\mu\ge1$ since $B<|C|$. ∎ (`scripts/exponents.py` §A verifies
the formula on listed boxes.)

**Corollary (TOP-log false without $B/|C|\to0$).** $C_s=[4]^s$,
$B_s=|C_s|/2=2^{2s-1}$ satisfies TOP §8's stated regime
($B\to\infty$, $(\log|C|)/B=(s\ln4)/2^{2s-1}\to0$) but
$\mu_{\rm dens}=1/(7^s-2^s)$ and
$\mu_{\rm dens}/((\log|C|)/B)\asymp\frac{(4/7)^s}{2s\ln4}\to0$.
So $\mu\asymp(\log|C|)/B$ is false; indeed $\mu_{\rm dens}\ll(\log|C|)/B$
and $\mu_{\rm dens}\cdot B=(1/2)(4/7)^s(1+o(1))\to0$ as well.
*Remark.* This settles TOP §7.4's test family unconditionally:
$T=[8]^s$, $Y\supseteq{\rm Mid}(T)\setminus{\rm Top}(T)$ plus the single
Top point $(3,\dots,3)$ gives $\alpha_T\le B+2s$ by TOP Lemma 3.1, with
Top-density $7^{-s}$ vs repaired-TOP demand $\asymp s2^{-s}$ — ratio
$\to0$ with no Freiman input. TOP's $2^s$ is dead on this family twice
over; the $\log$ question only survives in $\mathcal R$.

### 2.3 $B=1,2$ exact anchors [Proved]

$B=1$: every distinct-pair sum must lie in $Y$ (take $U$ = the pair), so
$\mu_{\rm count}=|{\rm Mid}^*(C)|$, $\mu_{\rm dens}=1$.
$B=2$: $Y=\{\sigma:\sum_i\sigma_i\ {\rm even}\}$ (parity) has
$\alpha\le2$ (pair sums inside a parity class are even... precisely:
an independent set meets each parity class in $\le1$ point) and density
$\to1/2$. So $\mu_{\rm dens}\le1/2+o(1)$ for all boxes with both parities
present. §5 shows this is essentially tight at toy sizes.

## 3. Necessity (lower bound): attempt and exact gap (APH)

Goal in $\mathcal R$: $\alpha_C\le B\Rightarrow\varepsilon:=\mu_{\rm dens}
\gtrsim(\log|C|)/B$. Equivalently (dual form): if $Y\subseteq{\rm Mid}^*(C)$
has density $\varepsilon\ll(\log|C|)/B$ then some $U$, $|U|=B+1$, has
${\rm Mid}(U)\cap Y=\varnothing$.

### 3.1 AP reduction

It suffices to force $U$ to be an AP. In a coordinate line
$L\subseteq C$ (1-D interval of length $m_i$), take
$U=\{a+jd:j=0,\dots,B\}\subseteq L$. Its distinct-pair sums are
${\rm Mid}(U)=\{2a+td:t=1,\dots,2B-1\}$, a $(2B-1)$-term AP in
${\rm Mid}^*$. So $\mu(C,B)\ge$ (min density hitting all such AP-Mids),
and necessity for $\mu$ follows from necessity for AP-hitting.
Conversely sufficiency for APs alone is easy by union bound (§4.1) —
APs are *not* the hard family for sufficiency; they are the candidate
hard family for necessity.

### 3.2 What elementary counting gives: only $1/B$ (and $1/B^2$)

Let $Y$ have density $\varepsilon$, $Z={\rm Mid}^*\setminus Y$.

| Family $\mathcal F$ of $U$'s | $\|\mathcal F\|$ | max #$\mathcal F$ hit per $\sigma\in Y$ | covering gives |
|---|---|---|---|
| Random $(B{+}1)$-subset (uniform) | $\binom{|C|}{B+1}$ | ratio per $\sigma$: $\approx B^2/(2|C|)$ of all $U$ | $\varepsilon\gtrsim2^{-s}/B^2$ (1-D: $1/B^2$) |
| Intervals (consecutive $B{+}1$ in a line) | $\approx N$ per line | $\approx B$ intervals per $\sigma$ | $\varepsilon\gtrsim c/B$ (1-D line) |
| APs (all steps, one line) | $\approx N^2/(2B)$ ($N$=line length) | $\lesssim N$ APs per $\sigma$ | $\varepsilon\gtrsim1/B$ (1-D line) |
| Subcubes $\{0,1\}^t$, $2^t=B{+}1$ | $\approx|C|\binom{d}{t}2^{d}$-ish | — | $1/B$-type only (sketch) |

(Counts: random-$U$ row: $\sigma$ kills $U$'s containing a pair with sum
$\sigma$: $\approx(|C|/2)\binom{|C|}{B-1}$ of $\binom{|C|}{B+1}$, fraction
$\approx B^2/(2|C|)$; summing over $|Y|=\varepsilon|{\rm Mid}^*|$
($|{\rm Mid}^*|/|C|\approx2^s$) gives coverage
$\approx\varepsilon2^{s-1}B^2$ — the naive probabilistic-$U$ argument.
It is *weaker* than Turán and cannot be
bootstrapped to $\log/B$ by "pairs $\sim B^2/2$ distinct sums": for a
*fixed* $Y$, a random $U$ has $\approx\varepsilon B^2/2$ expected edges,
so if $\varepsilon B^2\gg1$ random $U$ is typically *not* independent;
existence of an independent $U$ at $\varepsilon\approx(\log|C|)/B$
($\varepsilon B^2\approx B\log|C|\gg1$) would have to use structured
$U$ chosen after $Y$, whose pair sums collide into $\approx DB$ distinct
values. The entropy balance in the prompt's sketch is exactly the
union-bound/strata analysis of §4 run backwards, where it fails.)

Fractional packing for APs: total AP-Mids $\approx N^2/(2B)$ (line
length $N$), each point $\sigma$ lies in $O(N)$ of them (choose position
in AP ($2B$ ways) × step ($N/(2B)$ ways) $\approx N$), each AP-Mid has
$2B-1$ points. Fractional bound: $|Y|\gtrsim (N^2/2B)/N=N/(2B)$,
$\varepsilon\gtrsim1/(4B)$. Intervals give the same. No family above
beats $1/B$ by countingalone, and §5 ($B=2,3$ fixed: density $\to1/2$)
suggests fixed-$B$ behaviour is *stronger* than any $1/B$ bound — but
that is a fixed-$k$ rigidity (parity stability), useless at
$B\approx\lambda^3$.

### 3.3 The named theorem needed: (APH)

> **(APH) (AP-hitting lower bound, growing length).** There is an
> absolute $c>0$ such that for $M$ large, $k$ with
> $\log M\lesssim k\le M^{1/2}$ (say), every $Y\subseteq[M]$ meeting
> every $k$-term AP in $[M]$ has $|Y|\ge c\,M(\log M)/k$.
> Equivalent: $r_k(M)\le M\bigl(1-c(\log M)/k\bigr)$, where $r_k(M)$ =
> largest $k$-AP-free subset of $[M]$.

If (APH) holds, TOP-log-N($\mathcal R$) follows in 1-D lines
($k=2B-1$, $M\approx2N$, $\log M\asymp\log|C|$ when the line is long;
in thin boxes lines are short and (APH) on lines is vacuous —
necessity there would need a $d$-dimensional analogue, §3.4).
Random $Y$ at density $K(\log M)/k$ hits all $k$-APs whp
(#APs $\approx M^2/k$, miss prob $\approx e^{-K\log M}$), so (APH) at
the $\log$ is *tight for random $Y$*; the content is that no
deterministic $Y$ beats random by more than a constant. This is a
covering-threshold sharpness statement. Known quantitative Szemerédi
bounds do not give it in this regime: for fixed $k$ they bound
$r_k(M)/M\to0$ with $k$-dependence that is tower/exponential in $k$
(Gowers) or, for $k=3$, $\exp(-c(\log M)^{1/12})$ (Kelley–Meka) —
all far from $1-c(\log M)/k$ when $k\approx B\gg\log M$, and the
density-increment proofs lose exactly the $\log M/k$ scale.
**Status: (APH) in the needed form is open / not available as a quoted
theorem.** We do not claim a proof.

### 3.4 Two obstructions necessity must survive

- **Non-uniform $Y$ (hybrid lesson).** REFUTATION §5.D: in the hybrid
  chain family, $\alpha\le C_*\lambda^3$ is governed by the *minimum*
  hit probability (backbone density $q$ on gaps), not the average
  density $p_{i+1}$ ($3^{-(i+1)}$). Average density in ${\rm Mid}^*(C)$
  is likewise the wrong statistic for $\mu$: blocky $Y$ (dense intervals
  in Mid + sparse backbone) concentrates mass where dense $U$'s sums
  live. (APH) must hold for such $Y$ — periodic $Y$ already shows
  single-scale families are insufficient (step-$=$-period APs avoid
  periodic $Y$; step-1 intervals force only $1/k$). Any proof of (APH)
  must simultaneously defeat APs at all steps/scales — precisely a
  density-increment/Szemerédi-type argument.
- **Thin boxes.** If all sides $m_i\ll B$, no line contains an AP of
  length $B+1$; line-(APH) is vacuous. The replacement families are
  sub-boxes/subcubes (Cantor §4.7: varying $t$ digits, $|U|=2^t$,
  $|{\rm Mid}(U)|=3^t$; in $[4]^s$ boxes $4^t\to7^t$). Their counting
  (§3.2) again gives only $1/B$-type bounds. Necessity in thin boxes
  in $\mathcal R$ is open even modulo (APH) on lines.

**Necessity verdict:** proved lower bound is Turán (§2.1) only.
Log necessity $\equiv$ (APH) (+ thin-box analogue). Open.

## 4. Sufficiency (upper bound): Freiman counting, its failure, and (FD)

Goal: $\varepsilon=K(\log|C|)/B$ random $Y$ (Bernoulli per
$\sigma\in{\rm Mid}^*$) has $\alpha_C\le B$ whp, in $\mathcal R$,
$K$ absolute large.

### 4.1 Union bound strata: where it works

For $|U|=B+1$, $\Pr[{\rm Mid}(U)\cap Y=\varnothing]=(1-\varepsilon)^{|{\rm Mid}(U)|}$.
Union bound needs, stratifying by $D=|{\rm Mid}(U)|/(B+1)$:
$$\varepsilon D(B+1)\ \gtrsim\ \log\#\{U:|{\rm Mid}(U)|\le D(B+1)\}
\qquad(\star_D)$$
with $\varepsilon B=K\log|C|$, i.e. budget $KD\log|C|$.

- **Generic** $D\gtrsim B/K$: trivial count $\binom{|C|}{B+1}$,
  $\log\approx B\log|C|$, budget $KD\log|C|\gtrsim B\log|C|$ ✓.
- **APs** $D=2-1/B$: #APs in $C$ $\le |C|^2\cdot$(#directions)
  with log $\le3\log|C|$ (directions in box $\le|C|$); budget
  $2K\log|C|$ ✓ for $K\ge2$ (`scripts/exponents.py` AP table:
  $\log\#{\rm APs}\approx2\lambda-\log2B$ vs budget $2K\lambda$).
- **Subcubes** $\{0,1\}^t$, $2^t=B+1$: $|{\rm Mid}|=3^t$,
  $D=(B+1)^{\log_2 3-1}\approx B^{0.585}$: budget $\approx K B^{0.585}
  \log|C|\gg\log\#\approx\log|C|+t\log d$ ✓. In $[4]^s$ boxes:
  $D\approx B^{\log_4(7/4)}=B^{0.403}$, same conclusion (cf. §4.4).

### 4.2 Freiman container counting [Quoted forms]

For intermediate $D$ use Freiman. Quoted forms (constants not rechecked;
only the shape $d(D),f(D)$ depending on $D$ alone is used):

- **Freiman in $\mathbb Z$** (Freiman; Ruzsa; Zhao notes): $|A+A|\le K|A|$
  $\Rightarrow$ $A$ in a GAP of dimension $\le d(K)$, size $\le f(K)|A|$.
- **Green–Ruzsa 2007** (arbitrary abelian groups, coset progressions;
  arXiv:math/0505198): same with $d(K),f(K)$ depending only on $K$
  (explicit e.g. $d(K)\ll K^4\log K$, $\log f(K)\ll K^4\log^2K$ in
  commonly quoted form) — dimension/size losses depend on $K$, not on
  the ambient group.
- **Sanders** (Bogolyubov–Ruzsa improvements, 2012–13): in favourable
  settings ($ \mathbb Z$ / torsion-free via modelling) $d(K)$ and
  $\log f(K)$ improved to polylogarithmic in $K$.

**Encoding $\mathbb Z^d\to\mathbb Z$.** Choose superincreasing weights
$W_i$ with $W_{i+1}>2\sum_{j\le i}(m_j-1)W_j$; $\phi(x)=\sum x_iW_i$ is
injective on $C$ and $\phi(a)+\phi(b)=\Phi(a+b)$ with $\Phi$ injective
on ${\rm Mid}(C)$. If $|{\rm Mid}^*(U)|\le D(B+1)$ then
$|\phi(U)+\phi(U)|\le(D+1)(B+1)$. Freiman gives a GAP $P\supseteq\phi(U)$,
$\dim P\le r(D):=d(D{+}1)$, $|P|\le F(D)(B+1)$, $F=f(D{+}1)$.
Counting: GAPs meeting the encoded box are specified by offset +
$r$ generators in $[-\Phi_{\max},\Phi_{\max}]$ + lengths $\le F(B{+}1)$,
$\log\Phi_{\max}=O(\log|C|+s)=O(\log|C|)$ (sides $\ge2$ on support
$\Rightarrow s\le\log_2|C|$; **no exponential-in-$d$ loss**: $d$ enters
only through $\log|C|=\sum\log m_i$ and $s\le\log_2|C|$). Subsets:
$\binom{F(B+1)}{B+1}\le(eF)^{B+1}$. Hence the standard container count
$$\log N_D\ \le\ O\bigl(r(D)\log|C|+r(D)\log B+B\log F(D)\bigr),
\qquad N_D:=\#\{U:|U|=B+1,|{\rm Mid}(U)|\le D(B+1)\}.$$
This is exactly TOP §4.3's shape. $(\star_D)$ would follow if
$B\log F(D)+r(D)\log B\lesssim KD\log|C|$ for all $D$.

### 4.3 $(\star_D)$ is false: interval subsets (explicit counterexample)

Take a coordinate line of length $N$ in $C$ (1-D case $C=[N]$ first).
Fix integer $f\ge3$, interval $I$ of $L=f(B+1)$ consecutive points.
Every $U\subseteq I$ with $|U|=B+1$ has
${\rm Mid}(U)\subseteq{\rm Mid}(I)$, $|{\rm Mid}(I)|=2L-3\le2f(B+1)$
($D\le2f$). Partitioning $[N]$ into disjoint blocks of length $L$
gives distinct such $U$:
$$N_{2f}\ \ge\ \lfloor N/L\rfloor\binom{L}{B+1},\qquad
\log N_{2f}\ge\log N-\log L+f(B{+}1)H(1/f)-O(\log B),$$
$H$ binary entropy (nats). Budget $(\star)$ at $\varepsilon=K(\log N)/B$:
$KD\log N=2fK\log N$. For $B\gg\log N$ the count wins by a factor
$\approx B/\log N$ in the exponent. Numerics (`scripts/exponents.py`,
$B=\lambda^3$, $\log N=\lambda$, $K=5$): ratio
$\log N_{2f}/(KD\log N)$ $=5.0$–$6.4$ at $\lambda=10$,
$20$–$25$ at $\lambda=20$, $80$–$102$ at $\lambda=40$, for $f=3,4,5$ —
growing $\propto\lambda^2$. **So $(\star_D)$ is false for fixed $D$,
$B\gg\log|C|$, whenever $C$ contains a line of length $\ge f(B+1)$**
(same count with $\log(|C|/m_i)$ line positions in $d$ dims).
In particular TOP §4.3's conditional example
"$N_K\le\exp(O(K\log|C|+B\log f(K)))$, $f(K)\le K^{O(1)}$"
does **not** imply sufficiency: the $B\log f(K)$ term (for fixed $K$,
$\Theta(B)$) already exceeds the budget $K\log|C|$ when $B\gg\log|C|$,
and interval subsets show a $B\log f$ term with $f\ge D/2$ is
*necessary* for any container count (containers must include intervals
of length $\approx(D/2)B$). No improvement in $d(D),f(D)$ (Sanders
polylog included) can fix this: it is a counting lower bound, not a
theorem deficiency. **The naive union bound over $U$ cannot prove
TOP-log-S in $\mathcal R$ when long lines exist.**

### 4.4 Geometry dependence (thin boxes are easier)

The obstruction needs a GAP of size $\gtrsim B$ with $|{\rm Mid}|\le DB$
for fixed $D$ — i.e. a long line (or low-dimensional GAP with bounded
doubling) inside $C$. In a thin box $C=[4]^s$ (all sides $4$) there is
no line of length $>4$; sub-boxes varying $t$ coordinates have
$|W|=4^t$, $|{\rm Mid}(W)|=7^t$, so $D_W=7^t/\beta$ for $|U|=\beta$
satisfies $D_{\min}\approx\beta^{\log_4(7/4)}=\beta^{0.403}\to\infty$
(`exponents.py`: $s=20$, $\beta=\lambda^3\approx21314$: $D_{\min}
\approx270$; $\beta=|C|/2$: $D_{\min}\approx1.5\times10^5$).
Freiman GAPs of dimension $r(D)$ (fixed $D$) inside $[4]^s$ have
$|P|\le4^{r(D)}=O_D(1)\ll B$, so the small-$D$ strata are empty and
container counting + union bound can close. **The Freiman difficulty
is geometry-dependent via $D_{\min}(C,B)=\min_{|U|=B+1}|{\rm Mid}(U)|/(B+1)$
and the shape of low-doubling GAPs in $C$** — in $\mathbb Z^d$ with a
long side (G1′′ global tile: largest side $\gg B$) the line obstruction
is present; for intermediate tiles with all sides $O(1)$ it is not.
Dimension $d$ per se (ambient) is not the loss; side lengths are.

### 4.5 What sufficiency actually needs: (FD)

Random $Y$ may still work — §4.3 kills the *proof method*, not the
statement. The events $\{U\text{ independent}\}$ for $U$ sharing a GAP
$P$ are strongly correlated through $Y\cap{\rm Mid}(P)$ (first moment
dominated by rare sparse patterns; toy `scripts/gap_ld_toy.py`:
on an interval of $16$ points, $B=4$, $\varepsilon=0.35$:
$\sum_U(1-\varepsilon)^{|{\rm Mid}(U)|}=82.9$ vs Monte-Carlo
$\Pr[\alpha>B]=0.90$; $\varepsilon=0.5$: $7.8$ vs $0.47$ — mechanism
only, toy parameters are outside $\mathcal R$ and prove nothing
asymptotic). The needed replacement is a per-GAP large-deviation bound:

> **(FD) (GAP-wise large deviation).** For each $D$ there is
> $\gamma(D)>0$ such that for every GAP $P$ (encoded as in §4.2) arising
> from doubling $\le D$ with $|P|=n$, and Bernoulli($\varepsilon$)
> $Y$ with $\varepsilon=K(\log|C|)/B$:
> $\Pr[\alpha(G[P,Y\cap{\rm Mid}^*(P)])>B]\le|C|^{-\gamma(D)K}$,
> uniformly in $P$ (with $\gamma(D)K$ exceeding the GAP-count exponent
> $O(r(D))$ after choosing $K$, for $D$ in the intermediate range;
> large $D$ handled by §4.1 generic stratum).

For an interval $P$ this is the statement that a union of
$\approx\varepsilon|{\rm Mid}(P)|$ random reflection matchings
(degree $\approx\varepsilon n\to\infty$ when $n\approx fB$) has
$\alpha\le B=n/f$ with probability $\ge1-|C|^{-cK}$ — i.e. independence
large deviations for random regular/reflection graphs with degree
$\to\infty$ slowly, uniform over GAP shapes in $\mathbb Z^d$.
Random-regular-graph $\alpha/n\to0$ as degree $\to\infty$ makes this
plausible; exponential large-deviation rates for independence in
random regular graphs are known in some fixed-degree regimes, but
**(FD) in the required uniformity (all GAPs, growing $D$, growing
ambient geometry, reflection matchings) is not a quoted theorem.**
That is the exact remaining step for TOP-log-S. Note the lower-bound
spike: for fixed interval $I_0\subseteq P$, $|I_0|=B+1$,
$\Pr[\alpha_P>B]\ge(1-\varepsilon)^{2B}\approx|C|^{-2K}$, so
$\gamma$ cannot beat $2+o(1)$ from that sub-event — (FD) needs
$\gamma(D)K$ large only via $K$ large (absolute), which is consistent
($\varepsilon\asymp(\log|C|)/B$ allows any fixed $K$).

**Sufficiency verdict:** generic + AP + subcube strata proved by union
bound; intermediate strata open at (FD). Known Freiman bounds suffice
for container *location* but provably do not suffice for $(\star)$;
exponential-in-$d$ losses do not arise (§4.2) and improving
$d(D),f(D)$ does not help (§4.3).

## 5. Exact small cases

Method (`scripts/exact_mu.py`, CP-SAT): binary $y_\sigma$,
$\sigma\in{\rm Mid}^*(C)$; constraint $\sum_{\sigma\in{\rm Mid}(U)}y_\sigma
\ge1$ for **every** $(B{+}1)$-subset $U$ (enumerated); minimise
$\sum y$. OPTIMAL = certified minimum. Every returned $Y$ independently
re-verified by exact $\alpha$ (CP-SAT max independent set) $\le B$.
Hard cases attempted also with HiGHS full model and constraint
generation (`exact_mu_highs.py`, `exact_mu_cg*.py`): timeouts recorded
as brackets (incumbent = verified feasible $Y$; lower = solver dual
bound). Full data: `results/exact_mu.json`, `results/exact_extra.json`.

Main grid $C=[0,2^s)^d$, $s=1,2,3$, $d=1,2$ (plus 1-D extensions):

| $C$ | $|C|$ | $B$ | $\mu_{\rm count}$ | $\mu_{\rm dens}$ | dens$\cdot B$ | dens$\cdot B/\log|C|$ | status |
|---|---|---|---|---|---|---|---|
| (2) | 2 | 1 | 1 | 1.000 | 1.00 | 1.44 | OPTIMAL |
| (4) | 4 | 1,2,3 | 5,1,1 | 1.0,0.200,0.200 | — | — | OPTIMAL |
| (8) | 8 | 1,2,3 | 13,6,3 | 1.0,0.462,0.231 | 1.00,0.92,0.69 | 0.48,0.44,0.33 | OPTIMAL |
| (2,2) | 4 | 1,2,3 | 5,1,1 | 1.0,0.200,0.200 | — | — | OPTIMAL |
| (4,4) | 16 | 1,2,3 | 45,21,15 | 1.0,0.467,0.333 | 1.00,0.93,1.00 | 0.36,0.34,0.36 | OPTIMAL |
| (8,8) | 64 | 1,2 | 221,109 | 1.0,0.493 | 1.00,0.99 | 0.24,0.24 | OPTIMAL |
| (8,8) | 64 | 3 | $\in[62,104]$ | $\in[0.281,0.471]$ | — | — | FEASIBLE bracket |
| (16) | 16 | 2,3 | 14,12 | 0.483,0.414 | 0.97,1.24 | 0.35,0.45 | OPTIMAL |
| (32) | 32 | 2,3 | 30,29 | 0.492,0.475 | 0.98,1.43 | 0.28,0.41 | OPTIMAL |
| (64) | 64 | 2 | 62 | 0.496 | 0.99 | 0.24 | OPTIMAL |
| (64) | 64 | 3 | $\in[44,61]$ | $\in[0.352,0.488]$ | — | — | FEASIBLE bracket |

Diagnostics outside main grid (regime probes):
$(16,B{=}4)$: $\mu=8$ (0.276, OPTIMAL); $(16,B{=}6)$: $\mu=4$ (0.138);
$(16,B{=}8)$, $((4,4),B{=}8)$, $((8),B{=}4)$: $\mu=1$ (singleton,
$B=|C|/2$); $(32,B{=}4)$: $\in[17,21]$; $(32,B{=}6)$: $\in[1,19]$
(incumbents verified $\alpha\le B$; dual bounds weak — labelled).

**Reading (honest).** (i) $B=1$: density $1$ always. (ii) $B=2$:
density $0.462,0.483,0.492,0.496$ at $|C|=8,16,32,64$ (1-D) — parity
construction (§2.3) is optimal at these sizes, density $\to1/2$;
optimal $Y$ at $(32,B{=}2)$ is exactly the even sums. (iii) $B=3$:
densities rise toward $\approx1/2$ with $|C|$ in 1-D
($0.231,0.414,0.475$, bracket $[0.352,0.488]$ at 64) — again
parity-like, *not* $(\log|C|)/3$ (which exceeds $1$ for $|C|>e^3$:
the conjecture is capped/vacuous there). (iv) dens$\cdot B=O(1)$ in all
finished non-singleton cases and dens$\cdot B/\log|C|\in[0.24,0.45]$;
but $\log|C|\in[0.69,4.16]$ at these sizes cannot distinguish
$\log|C|$ from a constant — no asymptotic claim is drawn.
(v) The $B\approx|C|/2$ rows ($\mu=1$) are the §2.2 refutation in
finite form. Fixed-$B$ and $B\approx|C|/2$ are both outside
$\mathcal R$; the table's content is: the unrepaired conjecture fails
at both ends, and no toy touches $\mathcal R$ ($B\approx(\log|C|)^{3}$,
$|C|\approx e^{\log|C|}$ needs $|C|\gg64$).

## 6. Conditional implication for G1′′ (improved candidate)

Setup quoted from TOP §4.4 / G1PP §4: $A=C_A\lambda^3$,
$\lambda=\log(2N)$, $d=\lfloor2.16\log A\rfloor$ ($2^d\approx A^{1.497}$),
$\ell=1$ centres for densities. Improved allocation: block-hitting
($\le1/4$), column scales per direction ($\sum_i\varepsilon^{(i)}\le1/4$),
top scales ($\le1/12$), uniform base $q_0\approx2^{-d}/3$ filling to
$|Y|\approx n/3$. Assume the $\delta$-mass form of TOP-log-S:

> **(S$\delta$)** If $\min_{|U|=B+1}\frac1{|{\rm Mid}(U)|}
> \sum_{\sigma\in{\rm Mid}(U)}\delta_\sigma\ge K_1(\log|C|)/B$
> (resp. density $\ge K_1(\log|C|)/B$) then $\alpha_C\le B$ whp,
> in $\mathcal R$, $K_1$ absolute.

Per shape $\mathfrak m$ (tile $T$, central box $C(T)$, $B=A$):

| shapes | effective density on Top($T$) | (S$\delta$) condition $K_1\lambda/A$ | conclusion [Conditional] |
|---|---|---|---|
| $s=1$ (columns) | funded (TOP §4.4): for the prioritised direction $d$, segment-avg $\delta\gtrsim(\log\lambda)/(8\lambda)$ (G1PP §4) $\gg K_1\lambda/A=K_1/(C_A\lambda^2)$; other directions by allocation priority | holds for large $\lambda$ (quoted) | $\alpha\le A+2$ (1-D (FD) at $s=1$) [Conditional] |
| $s=d$ (global) | top-funded (TOP §4.4) | holds | $\alpha\le A+2d$ |
| $2\le s\le d-1$ | base $q_0\approx2^{-d}/3$ in the worst case: $U$ in a corner sub-box has ${\rm Mid}(U)$ disjoint from global-Top and (up to $2^{-(s-1)}$ fractions) column-Top sets (Cantor recursion §7), so min $\delta$-mass $=q_0+o(q_0)$ | $q_0\approx\tfrac13A^{-1.497}\ll K_1\lambda/A$ by factor $\approx A^{0.497}{\rm polylog}$ | only $\alpha\lesssim B_{\rm eff}:=K_1(\log|C|)/q_0\le3K_1\lambda2^d\approx3K_1\lambda A^{1.497}$, i.e. $\alpha\lesssim A^{3/2}{\rm polylog}$ |

**Precise conditional statement.** Granting (S$\delta$) with constants
$K_1$ (and (FD) in dimension $1$ for columns), the improved candidate
gets $\alpha\le A^{3/2+o(1)}$ (via TOP Lemma 3.1 recursion per shape,
$\alpha_T\le\alpha_{C(T)}+2s$), **not** $\alpha\le A=C_A\lambda^3$.
The deficit is exactly the intermediate-shape funding gap
$q_0$ vs $K_1\lambda/A$. Conversely, granting TOP-log-N in
$\mathcal R$ with constant $c_1$ (any $Y_C$ of density
$<c_1(\log|C|)/B$ in $\mathcal R$ has $\alpha_C>B$): for intermediate
$T$ with $C(T)$ in $\mathcal R$ ($|C(T)|\gg A\gg\lambda$) and effective
density $q_0+{\rm overlap}<c_1\lambda/A$ on the corner sub-box where
$U$ lives, $\alpha_T>A$ — the improved candidate **fails**.
Overlap averages over Top($T$) can exceed $q_0$ (a $\sigma$ serves many
shapes, TOP §5 coverage), but the worst-case $U$ (corner/Cantor
recursion) sees only base density — density averaged over Top($T$) is
not the operative quantity (REFUTATION min-hit lesson, §3.4).
**Net: TOP-log-S does not give $\alpha\le A$ for the improved
candidate; TOP-log-N would refute it. Both are open in $\mathcal R$.**

## 7. Cantor subcubes and hybrid context (short)

- **Cantor subcube** (construction STATUS §4.7): fixing all but $t$
  digits gives $U$ with $|U|=2^t$, $|{\rm Mid}(U)|=3^t$ (patterns with
  $w\le t$ ones); the top-rule $Y$ (patterns $w\ge9$) is disjoint from
  it. In $\mu$ language: concentrated $Y$ (top patterns) fails because
  subcube strata have $D=(3/2)^t$ and their Mids lie in low-$w$ regions.
  Against uniform random $Y$ these strata are easy (§4.1, $D$ grows).
  Recursive central/outside decomposition (TOP §4.2(3), Lemma 3.1
  applied inside a corner sub-box $B$ with ${\rm Mid}(B)$ disjoint from
  global Top) is exactly the shape recursion of §6: worst-case $U$
  lives in corner sub-boxes where only base density is seen.
- **Hybrid family** (REFUTATION): blocks + one reused random backbone
  achieve $a_i\le C_*\lambda^3$ with $\alpha$ governed by backbone
  hit-probability $q$, not average density; reuse across layers is
  handled by dropping conditioning in the union bound (events are
  set-theoretic over deterministic tuples). Analogues here: (i) reuse
  of one random backbone across tiles/shapes is legitimate for
  random-$Y$ sufficiency (coverage counted once, TOP §5(c));
  (ii) deterministic necessity summing over shapes double-counts
  (TOP §5(a) cov$_{\max}$ correction); (iii) min-hit-probability, not
  average Top-density, is the operative statistic — (APH)/(FD) are
  stated in $\min_U$ form for this reason.

## 8. Exact remaining gaps

- **TOP-log-N($\mathcal R$)** $\equiv$ **(APH)** (§3.3) + thin-box
  analogue. Proved: Turán $1/B$-type (§2.1). Needed: $k$-AP hitting
  density $\gtrsim(\log M)/k$ for $k\approx2B\gg\log M$, all $Y$
  (including blocky/hybrid). Known quantitative Szemerédi insufficient.
- **TOP-log-S($\mathcal R$)** $\equiv$ **(FD)** (§4.5) + generic stratum
  (§4.1, proved modulo quoted Freiman for container location).
  Union bound over $U$ is *disproved* as a route (§4.3) when long
  lines exist; in thin boxes (no long lines) container counting +
  union bound plausibly closes (geometry-dependent, §4.4).
- **Freiman input actually needed:** not a better $d(D),f(D)$
  (Sanders polylog included — $B\log f(D)$ term is counting-sharp).
  Needed: per-GAP independence large deviation (FD) uniform over
  GAPs in $\mathbb Z^d$ boxes. Exponential-in-$d$ losses: none arise
  via $\mathbb Z$-encoding (§4.2).
- **G1′′ candidate:** $\alpha\le A$ open; conditional bounds are
  $A^{3/2}$polylog (S) / refutation (N) per §6. REACH unchanged (TOP §8).

**Bottom line.** TOP-log as stated in TOP §8 is **false** (singleton,
§2.2 — also settles TOP §7.4's family unconditionally). Repaired in
$\mathcal R$ it is **open in both directions**, at two different named
steps: necessity at AP-hitting (APH), sufficiency at GAP-wise large
deviation (FD) — and the Freiman *counting* route to sufficiency via
union bound is not merely incomplete but false (interval subsets,
§4.3). Exact small cases confirm the regime boundaries ($B=1$: 1;
$B=2$: parity $\to1/2$; $B=|C|/2$: singleton $1$) and touch
$\mathcal R$ nowhere.

## 9. Evidence, reproduction, limitations

- **Main note:** this file. **Scripts:** `scripts/exact_mu.py`
  (direct CP-SAT hitting set + independent $\alpha$ verification),
  `scripts/exact_extra.py` (brackets/diagnostics, incremental),
  `scripts/exact_mu_highs.py` / `exact_mu_cg.py` /
  `exact_mu_cg_highs.py` (HiGHS/CG attempts on hard cases — timeouts
  recorded in `results/*.json`), `scripts/exponents.py` (singleton
  formula, interval-count exponents, thin-box $D_{\min}$, AP counts),
  `scripts/gap_ld_toy.py` (first-moment vs probability toy),
  `scripts/summarize.py` (table printer).
- **Results:** `results/exact_mu.json`, `results/exact_extra.json`,
  `results/exponents.json`, `results/gap_ld_toy.json` (+ failed-attempt
  logs `exact_mu_highs.json`, `exact_mu_cg.json`,
  `exact_mu_cg_highs.json`). Records: `records/...-01.md` (exact $\mu$),
  `records/...-02.md` (exponents/toy).
- **Reproduce** (workdir = this folder; Python 3.11.9, OR-Tools
  9.15.6755, SciPy 1.16.3/HiGHS; seed 20261215):
  `python scripts\exact_mu.py 300` (~15 min; the $(8,8),B=3$ case hits
  its 300 s limit FEASIBLE — superseded by the bracket in
  `exact_extra.json`);
  `python scripts\exact_extra.py` (~25 min, 240 s/case caps);
  `python scripts\exponents.py` (seconds);
  `python scripts\gap_ld_toy.py` (~1 min).
- **Limitations:** $\ell=1$ centre graph (block/$ \ell$ effects only via
  TOP/G1PP quotes); Freiman/Szemerédi forms quoted (abstracts/Wikipedia
  forms fetched, constants not re-derived); (APH)/(FD) are conjectural
  named steps, not theorems; toy sizes cannot distinguish $\log|C|$
  from constants (§5); hard exact cases are brackets, not optima —
  $(8,8)B{=}3$, $(64)B{=}3$, $(32)B{=}4,6$ labelled FEASIBLE with
  verified incumbents.
- **Suggested INDEX rows** (index not modified — scope is this folder):
  `2026-12-15-round5-toplog-01 | round5-toplog | TOP-log mu(C,B): proved/false/open? | TOP-log as stated false (singleton, B=|C|/2); repaired (R) open at (APH) necessity + (FD) sufficiency; union-bound Freiman counting false (interval subsets); exact mu small cases | TOPLOG.md | (APH) growing-k AP hitting or (FD) GAP large deviation`;
  `...-02 | round5-toplog numerics | exact mu + exponents + toy | exact_mu.json, exact_extra.json, exponents.json, gap_ld_toy.json`.
