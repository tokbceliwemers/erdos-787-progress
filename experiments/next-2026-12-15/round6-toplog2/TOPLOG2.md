# Round 6 Track R6-C: TOP-log repaired regime — APH necessity / FD sufficiency

- **ID / date / track:** `2026-12-15-round6-toplog2-01` (this note) / 2026-12-15 /
  R6-C subagent / `experiments/next-2026-12-15/round6-toplog2/` (only place written).
  Numerics records `records/2026-12-15-round6-toplog2-01.md` (exact $\mu$),
  `-02` (analytic exponents/digit/FD-spec numbers) in `records/`.
- **Scope:** round5-toplog TOPLOG.md open steps: necessity at **(APH)**,
  sufficiency at **(FD)**, in the repaired regime $\mathcal R$.
  Paper math + exact small-case CP-SAT/HiGHS. No Lean.
- **Sources read first:** `AGENTS.md`; `round5-toplog/TOPLOG.md` (normalisation,
  singleton refutation of literal TOP-log, $\mathcal R$, §3 necessity/APH,
  §4 sufficiency/FD + union-bound death, §5 small cases, §6 G1$''$);
  `round4-top/TOP.md` (TOP-weak proved, central-box reduction, §4.4/§6).
  Literature forms quoted in §2.5/§3.2 were checked by web search of the
  primary abstracts/theorem statements (Green–Ruzsa, Sanders via Tointon,
  Raghavan 2026 PFR form, Brown–Freedman/Korsky hitting-APs, Gowers/Leng et al.,
  Rankin/O'Bryant); constants flagged where the quoted form does not fix them.

## Verdict summary

| Object | Verdict |
|---|---|
| **(APH) as stated in TOPLOG §3.3** (every $k$-AP-hitting set in $[M]$, $\log M\lesssim k\le\sqrt M$, has density $\ge c(\log M)/k$) | **FALSE** [Proved §2.2]. Base-$q$ digit construction (prime $q\le k$): density $\le (\log M)/(k\log k)$ along $M=q^D$ families, ratio $\asymp1/\log q\to0$ to $(\log M)/k$. Finite-verified §2.2 (`scripts/exponents2.py` §A). At $k=N^\varepsilon$ this recovers the quoted Brown–Freedman $O_\varepsilon(1/k)$ density; at $k=\sqrt N$ the quoted optimum is $\Theta(1/k)$ (Korsky). **The AP route cannot prove TOP-log-N:** AP-Mids alone force at most $\asymp(\log N)/(B\log B)$, not $(\log N)/B$ (§2.2, AP-Mid subsequence). |
| **Repaired TOP-log-N in $\mathcal R$** ($\mu_{\rm dens}\gtrsim(\log\|C\|)/B$ for arbitrary $U$) | **OPEN at (NEC)** [§2.4]. Proved here: Turán $1/B$-scale only (TOPLOG §2.1, reproved form §2.3). Fractional/counting cap $1/B$ (§2.3); Freiman-GAP $U$-counting gives the same $1/B$ scale (§2.4). Known quantitative Szemerédi (fixed-$k$ forms, constants/$N_0(k)$ not tracked for $k\approx2B\to\infty$) does not supply it (§2.5). AP-basednecessity is dead at the $\log$ (APH false); arbitrary-$U$ necessity is a genuinely different statement, neither proved nor refuted here. Digit-$Y$ hitting AP-Mids but **not** arbitrary $U$ is exhibited (§2.2, product obstruction), so APH-false $\not\Rightarrow$ TOP-log-N false. |
| **Repaired TOP-log-S in $\mathcal R$** (random $Y$, $\varepsilon=K(\log\|C\|)/B\Rightarrow\alpha\le B$) | **OPEN at (FD-INT); bounded-doubling strata proved modulo quoted inputs (FD-spec)** [§3]. Naive union bound over $U$ in interval blocks is killed rigorously: first moment $\ge\exp(\Omega(B))$ for fixed block ratio $f$ when $B/\log\|C\|\to\infty$ (§3.1, thresholds $f_0$, $K_{\rm req}(f)$ computed). Per-GAP spectral large deviation (FD-spec, matrix Bernstein + Hoffman, §3.3) proves the container strata for **fixed** doubling $D\le D_0$ (choose $K=K(D_0)$), modulo quoted Green–Ruzsa/Sanders–Raghavan container shapes (§3.2). Remaining: intermediate $D_0<D\lesssim B/K$ (`(FD-INT)`), where $F(D)\to\infty$ makes the spectral exponent $\asymp K\lambda/(F+1)$ lose to the container count $\asymp r(D)\lambda$ and generic counting needs $D\gtrsim B/K$ (§3.4). |
| **Exact small cases** (§4) | [Numerical-exact] $B=2$: densities $0.483,0.492,0.496$ at $N=16,32,64$ (parity optimal, OPTIMAL direct). $B=3$: $0.414$ ($16$, OPTIMAL), $0.475$ ($32$, OPTIMAL direct reproduced), $[47,61]$ count ($64$, bracket). $B=4$: $0.276$ ($16$, OPTIMAL), $[18,21]$ ($32$), $[18,50]$ ($64$ LP-lb/greedy-ub; brackets labelled, incumbents $\alpha$-verified). $B=N/2$: $\mu=1$ singleton control verified $\alpha=N/2$ at $N=16,32,64$. Fixed-$B$ cases are outside $\mathcal R$. |
| **G1$''$ implication** (§5) | **$\alpha\le A$ does not follow from FD at any $\varphi\gtrsim c/B$; conditional $\alpha\lesssim A^{3/2}{\rm polylog}$ only.** With $\varphi=K(\log\|C\|)/B$: $\alpha\lesssim K\lambda/q_0\asymp\lambda A^{1.497}$. With $\varphi=K(\log\|C\|)^2/B$: worse by $\lambda$. Even ideal $\varphi=c/B$ gives $\alpha\lesssim c/q_0\asymp A^{1.497}\gg A$; $\alpha\le A$ would need $\varphi\le q_0=o(1/A)$, contradicting Turán $\mu_{\rm dens}\gtrsim2^{-s}/A$ for $s=O(1)$ uniform-density boxes (§5). Necessity refutation needs (NEC-corner): arbitrary-$U$ density $\gg q_0$ on corner/Cantor sub-boxes (§5; Turán fails there — diagonal sets meet funded columns, Cantor sets have $|D'|/|{\rm Mid}(D')|\to0$; checked vs G1PP §4). **Candidate: open; neither $\alpha\le A$ nor refutation is proved here.** |

Labels: **[Proved]** complete here (elementary); **[Proved modulo quoted]**
= modulo the named literature forms in §2.5/§3.2 (matrix Bernstein, Hoffman,
Freiman containers) — constants in those forms are not re-derived;
**[Numerical-exact]** solver OPTIMAL finite cases; **[Conditional]** =
modulo named (FD)/(NEC)/(NEC-corner); **[Heuristic]** scaling only.

---

## 1. Fixed normalisation (TOPLOG §1, restated)

$\ell=1$ centres. Box $C=\prod_{i=1}^d[0,m_i-1]\subset\mathbb Z^d$,
$|C|=\prod m_i$. Distinct-pair pool
${\rm Mid}^*(C)=\{a+b:a,b\in C,a\ne b\}$,
$|{\rm Mid}^*(C)|=\prod_i(2m_i-1)-2^{s}$, $s=\#\{i:m_i>1\}$.
$G(C,Y)$: distinct $a,b$ adjacent iff $a+b\in Y\subseteq{\rm Mid}^*(C)$.
$$\mu_{\rm count}(C,B)=\min\{|Y|:\alpha(G(C,Y))\le B\},\quad
\mu_{\rm dens}=\mu_{\rm count}/|{\rm Mid}^*(C)|,\quad 1\le B<|C|.$$
$\alpha\le B$ iff every $U\subseteq C$, $|U|=B+1$, has
${\rm Mid}(U)\cap Y\ne\varnothing$, ${\rm Mid}(U)=\{a+b:a,b\in U,a\ne b\}$.
Natural logs, $\lambda_C=\log|C|$.

**Repaired regime $\mathcal R$:** $B\to\infty$, $\lambda_C/B\to0$,
$B/|C|\to0$ (third condition forced by the singleton family, TOPLOG §2.2:
$C=[4]^s$, $B=|C|/2$, $\mu_{\rm dens}=1/(7^s-2^s)$).

**TOP-log-N($\mathcal R$):** $\mu_{\rm dens}\ge c\,\lambda_C/B$ for some
absolute $c>0$ and all boxes in $\mathcal R$.
**TOP-log-S($\mathcal R$):** for absolute $K$ large, Bernoulli($\varepsilon$)
$Y$ on ${\rm Mid}^*(C)$ with $\varepsilon=K\lambda_C/B$ has $\alpha_C\le B$
whp, in $\mathcal R$. ($(\mathrm{S}\delta)$ min-hit form as in TOPLOG §6 when
quoted in §5.)

1-D first: $C=[0,N)$, pool $={\rm integers}\ [1,2N-3]$,
$|{\rm Mid}^*|=2N-3$, $\lambda=\log N$.

## 2. Necessity: (APH) is false; arbitrary-$U$ necessity open at (NEC)

### 2.1 AP reduction and the APH target

For a $(B+1)$-term AP $U=\{a+jd:j=0,\dots,B\}$ in a line,
${\rm Mid}(U)=\{2a+td:t=1,\dots,2B-1\}$: a $k$-term AP, $k=2B-1$, in the pool.
Hence $\mu(C,B)\ge$ (min density hitting all AP-Mids). TOPLOG §3.3 named:

> **(APH)** $\exists\,c>0$: $M$ large, $\log M\lesssim k\le\sqrt M$,
> every $Y\subseteq[M]$ meeting every $k$-AP has $|Y|\ge cM(\log M)/k$.

### 2.2 Digit construction: (APH) false [Proved]

**Lemma 2.1 (digit hitting).** Let $q$ be prime, $D\ge1$, $M=q^D$,
$Y_0=\{x\in[0,M):\text{some base-}q\text{ digit of }x\text{ (}D\text{ digits) is }0\}$.
Every AP in $[0,M)$ of length $k\ge q$ meets $Y_0$.
$|Y_0|/M=1-(1-1/q)^D\le D/q$.

*Proof.* AP $a,a+d,\dots$, $d>0$, length $\ge2$ in $[0,M)$ gives $d<M=q^D$.
Write $d=q^ju$, $0\le j\le D-1$, $q\nmid u$. Adding multiples of $q^j$ leaves
digits $<j$ unchanged; digit $j$ of $a+td$ is
$({\rm digit}_j(a)+tu)\bmod q$ (carry into digit $j$ from below is $0$).
$u$ invertible mod $q$, so over $t=0,\dots,q-1$ digit $j$ runs over all
residues, in particular $0$. $k\ge q$ gives those $q$ terms.
Count: $(q-1)^D$ numbers have all digits $\ne0$. ∎

**Corollary 2.2 (APH false).** Along $M=q^D$, $k=q$ ($q$ prime $\to\infty$,
$D$ fixed or growing with $\log M/\log q$),
$\min$ AP-hitting density $\le D/q$, while $(\log M)/k=D\log q/q$; ratio
$\le1/\log q\to0$. E.g. $D=2$: $k=\sqrt M$, density $\le2/q$ vs APH demand
$\ge2c\log q/q$. No absolute $c>0$ survives. Finite checks
(`exponents2.py` §A): $(q,D)=(5,3)$: $0$ missed of $1891$ $5$-APs in $[125)$,
density $0.488$ vs $(\log125)/5=0.966$; $(7,3)$: $0/9633$ missed.

**AP-Mid consequence (application scale).** Take $q$ prime,
$N=(q^D-1)/2$, $B=(q+1)/2$ so $k=2B-1=q$, pool $\subseteq[0,q^D)$.
Digit-$Y_0$ hits every AP-Mid, density $\le(1+o(1))D/q$ with
$D=\log(2N)/\log q$, i.e. $\asymp(\log N)/(B\log B)$ (since $q\asymp2B$).
At $B=\lambda^3$, $\log N=\lambda$ (`exponents2.py` §A2): density
$\approx\lambda/(6B\log\lambda)$ vs $(\log N)/B=\lambda/B$ — smaller by
$\asymp\log B$. **Therefore no proof of TOP-log-N using only AP-$U$'s can
yield the $\log$:** the AP-Mid hitting minimum itself is
$o((\log N)/B)$ along this subsequence in $\mathcal R$
($B\to\infty$, $B/N\to0$ for $D\ge2$, $(\log N)/B\to0$ requires
$D\log q/q\to0$, e.g. $D$ fixed or $D=o(q/\log q)$).

**Product obstruction (digit-$Y$ does not hit arbitrary $U$).**
$U_0=\{x<q^D:\text{all base-}q\text{ digits}\in\{1,2\}\}$, $q>4$:
$|U_0|=2^D$, every distinct pair sum has all digits in $\{2,3,4\}$
(digit sums $\le4<q$, no carries), so ${\rm Mid}(U_0)\cap Y_0=\varnothing$.
Finite-verified (`exponents2.py` §E, $q=5,7$). With digits in
$[1,\lfloor(q-1)/2\rfloor]$, $|U_0|=(\lfloor q/2\rfloor)^D$ works the same way.
So Lemma 2.1 refutes (APH) but does **not** refute TOP-log-N for arbitrary
$U$. **Status: (APH) dead; (NEC) for arbitrary $U$ untouched by this example.**

### 2.3 Fractional/counting cap $1/B$ [Proved]

Uniform fractional weights $w_\sigma\equiv1/(2B-1)$ on the pool give every
$U$ ($|U|=B+1$) fractional hit $\sum_{{\rm Mid}(U)}w=|{\rm Mid}(U)|/(2B-1)\ge1$,
since $|{\rm Mid}(U)|\ge2B-1$ in $\mathbb Z^d$ (sort $U$ by a generic linear
functional injective on $U$; sums $a_1+a_i$, $a_i+a_{B+1}$ give $2B-1$ distinct
pair sums). Total fractional density $=1/(2B-1)$. By LP duality no fractional
packing/counting argument over **any** family of $(B+1)$-sets can prove
$\mu_{\rm dens}\gtrsim(\log|C|)/B$ beyond the fractional optimum
$\le1/(2B-1)$; for the AP family the same cap is $1/k$. This explains
TOPLOG §3.2's table (all families give $\le1/B$ by counting) as a duality
barrier, not a coincidence. Any log lower bound must use integrality
(second moment/entropy/Szemerédi-type), not densities of incidences.

### 2.4 Freiman-GAP counting attempt for (NEC): yields $1/B$ [Proved sketch]

Prompt sketch checked: count $U$ with $|{\rm Mid}(U)|\le KB$ via Freiman
containers (§3.2 forms): $\log\#\{U\}\lesssim B\log F(K)+r(K)\lambda_C$.
For a fixed $Y$ of density $\varepsilon$, to force an avoiding $U$ inside a
container $P$ ($|P|\le F B$), random $U\subseteq P$ needs
$\mathbb E|{\rm Mid}(U)\cap Y|<1$. But
$\mathbb E|{\rm Mid}(U)\cap Y|\le|Y\cap{\rm Mid}(P)|\le\varepsilon|{\rm Mid}(P)|
\le\varepsilon\cdot2^{r}FB$ — choosing $P$ minimizing density only gives
$\le\varepsilon$ average, i.e. threshold $\varepsilon\gtrsim1/(2^{r}FB)$.
Interval blocks ($r=1$, $F=f$): $\varepsilon\gtrsim1/(2fB)$; optimising
$f=O(1)$ gives $1/B$. The balance $\varepsilon KB\gtrsim B\log F(K)$ in the
prompt sketch is the **sufficiency** union-bound condition run backwards:
for necessity one needs existence of avoiding $U$ for the *given* $Y$, i.e.
$\varepsilon|{\rm Mid}(U)|\lesssim1$ on average over a distribution on $U$,
not $\gtrsim\log\#U$. The two balances coincide only for random $Y$.
**Conclusion: Freiman counting in this form cannot beat Turán $1/B$ for
(NEC); the missing ingredient is an integrality/Szemerédi-type step.**

### 2.5 Why quoted Szemerédi does not supply (NEC) [Quoted forms, flagged]

- Gowers (fixed $k$): $r_k(N)\le N(\log\log N)^{-c_k}$, $c_k=2^{-2^{k+9}}$
  (quoted via Leng–Sah–Sawhney introduction). Leng–Sah–Sawhney 2024
  (fixed $k\ge5$): $r_k(N)\ll_k N\exp(-(\log\log N)^{c_k})$ (abstract verified).
  Both are fixed-$k$ with $k$-dependent constants and implicit $N\ge N_0(k)$;
  at $k=2B-1\approx2\lambda^3$, $N=e^\lambda$ there is no quoted tracking of
  $N_0(k)$ or $c_k$ uniformity that makes the bound non-vacuous. Not used.
- Rankin/O'Bryant lower bound (AP-free density
  $\exp(-C_k(\log N)^{1/\lceil\log_2k\rceil})$ with $C_k$ growing like
  $n2^{(n-1)/2}$, $n=\lceil\log_2k\rceil$; abstract verified) gives, at
  $k\approx\lambda^3$, exponent $\asymp\lambda^{3/2}$ — density
  $\exp(-\Theta(\lambda^{3/2}))$, useless against $1-c(\log N)/k$.
  Checked and rejected for this regime.
- Brown–Freedman/Korsky (quoted via Korsky arXiv:2606.01780 abstract/intro):
  $f(N,N^\varepsilon)\ll_\varepsilon N^{1-\varepsilon}$ (density $O_\varepsilon(1/k)$),
  and $f(p^2,p)\le2p-(\sqrt2-o(1))\sqrt{p/\log p}$ with lower bound
  $f(n^2,n)\ge n+n^{1-o(1)}$. Consistent with Lemma 2.1 ($D=1/\varepsilon$ resp.
  $D=2$ digit families) and further evidence (APH) is false in polynomial
  subregimes of $\mathcal R$. Not reproved beyond Lemma 2.1.

**Necessity verdict:** (APH) **refuted**. TOP-log-N($\mathcal R$) for
arbitrary $U$ is **open at (NEC)**: a growing-$B$ integrality theorem for
${\rm Mid}$-patterns (equivalently: dense $Z={\rm Mid}^*\setminus Y$,
density $1-\varepsilon$ with $\varepsilon\ll\lambda_C/B$, contains
${\rm Mid}(U)$ for some $|U|=B+1$), uniformity over boxes including thin
ones. Best proved necessity remains Turán (§2.3 cap explains why).

## 3. Sufficiency: union bound threshold, containers, and (FD-spec)

### 3.1 Interval-block first moment: naive union bound dead, precisely [Proved]

Let $C=[N]$, $\varepsilon=K\lambda/B$, $\lambda=\log N$, $B/\lambda\to\infty$.
Blocks $I$ of length $L=f(B+1)$ ($f\ge2$ fixed), $\lfloor N/L\rfloor$ disjoint.
Every $U\subseteq I$, $|U|=B+1$, has $|{\rm Mid}(U)|\le2L-3<2L$, hence
$\Pr[U\text{ indep}]=(1-\varepsilon)^{|{\rm Mid}(U)|}\ge(1-\varepsilon)^{2L}$.
$$\sum_U\Pr[U\text{ indep}]\ \ge\ \lfloor N/L\rfloor\binom{L}{B+1}(1-\varepsilon)^{2L},$$
$$\log(\text{first moment})\ \ge\ \lambda-\log L+(B+1)\log f-2L\,\varepsilon/(1-\varepsilon)
\;=\;B\log f-2fK\lambda+O(\log B+\lambda).$$
For fixed $f$, $B/\lambda\to\infty$: $\to+\infty$. **Union bound over $U$
cannot prove TOP-log-S at $\varepsilon=K\lambda/B$ for any fixed $K$.**
Required constant at fixed $f$: $K_{\rm req}(f)\approx B\log f/(2f\lambda)\to\infty$
(`exponents2.py` §B: $\lambda=40$, $B=64000$, $K=5$: $K_{\rm req}(3)\approx509$).
Block scale $f$ is first-moment-safe only if $2fK\lambda\gtrsim B\log f+\lambda$,
i.e. $f\gtrsim f_0$ with $f_0\approx\frac{B}{2K\lambda}\log f_0$
($\lambda=10,20,40$, $K=5$: $f_0\approx48,261,1306$). Prompt sketch's
$(1-\varepsilon)^{2fB}\approx N^{-2fK}$ vs count $(ef)^B$ has the right shape;
the correction is $B\log f$ (lower bound $\binom{}\ge f^{B+1}$) and the
conclusion is the opposite of sufficiency at fixed $f$: **no fixed $K$
works; $f$ must grow like $(B/\lambda)\log(B/\lambda)$.** This is a statement
about the proof method (first moment $\gg1$ via rare sparse $Y$ patterns on
${\rm Mid}(I)$), not about the truth of TOP-log-S.

### 3.2 Container forms quoted (flagged)

- **Green–Ruzsa 2006, Thm 1.1** (arXiv:math/0505198, verified statement):
  $|A+A|\le K|A|\Rightarrow A$ in a coset progression of dim
  $d(K)=CK^4\log(K+2)$, size $f(K)=\exp(CK^4\log^2(K+2))|A|$, $C$ absolute
  (value not extracted here). In $\mathbb Z$: GAP.
- **Sanders form** (via Tointon survey): coset progression $H+P\subseteq2A-2A$,
  rank $O(\log^{O(1)}(2K))$, $|H+P|\ge\exp(-O(\log^{O(1)}(2K)))|A|$.
  This is a large sub-progression, **not** containment of $A$.
- **Covering/PFR form** (Raghavan 2026, arXiv:2512.11217 abstract/thm verified):
  $A$ covered by $\exp(O(\log^{1+\varepsilon}(2K)))$ translates of a convex
  coset progression, dim $O(\log^{1+\varepsilon}(2K))$, size
  $\exp(O(\log^{1+\varepsilon}(2K)))|A|$. In $\mathbb Z$ a convex progression
  is contained in a GAP of the same dimension with $O(1)$-larger sides.
  **[Quoted shape only; not reproved. Used only as: containers exist with
  $r(K)=\log^{O(1)}K$, $\log F(K)=\log^{O(1)}K$, $\log\#{\rm translates}
  =\log^{O(1)}K$, vs Green–Ruzsa $r,F$ above.]**
- Encoding $\mathbb Z^d\to\mathbb Z$ (TOPLOG §4.2): superincreasing weights,
  $\log\Phi_{\max}=O(\lambda_C+s)=O(\lambda_C)$; no $\exp(d)$ loss.
  Container count (1-D displayed; $d$-dim same shape):
  $\log\#{\rm cont}_D\lesssim r(D)\lambda_C+r(D)\log B+r(D)\log F(D)$
  $+\log(\#{\rm translates})$.
  **Sharper $r,F$ cannot rescue §3.1:** intervals ($r=1$, $F=f$) already force
  the $B\log f$ term. Containers must be used with a per-container
  probability, not a union over $U\subseteq P$.

### 3.3 (FD-spec): per-GAP spectral large deviation for bounded $F$ [Proved modulo quoted]

**Lemma 3.1 (FD-spec).** Let $P\subset\mathbb Z^d$, $n=|P|>B$,
$Y_P$ Bernoulli($\varepsilon$) on ${\rm Mid}^*(P)$, $A$ adjacency of $G(P,Y_P)$,
$\delta=\|A-\mathbb EA\|$. Then
$\Pr[\alpha_P>B]\le\Pr[\delta>t_B]$ for $t_B=\varepsilon B/6$ (for $B\ge2$;
constants via §3.3 proof), and by matrix Bernstein [quoted: Tropp form
$\Pr[\|\sum X_k\|\ge t]\le2n\exp(-t^2/(2(\nu+t/3)))$],
$$\Pr[\alpha_P>B]\ \le\ 2n\exp\!\Big(-\tfrac1{72}\,\varepsilon B^2/(n+B)\Big)
=2n\exp\!\Big(-\tfrac1{72}K\lambda_C B/(n+B)\Big),$$
with $1/72$ from $t=\varepsilon B/6$ in the quoted form ($\nu\le\varepsilon n$,
$R\le1$; see proof). Not optimised in $t$; the required $K$ below inherits
this constant ($K\gtrsim72(F+1)\times$ container coefficient).
In particular if $n\le F B$: $\Pr[\alpha_P>B]\le2n\exp(-cK\lambda_C/(F+1))$.

*Proof sketch.* $A=\sum_{\sigma\in{\rm Mid}^*(P)}\xi_\sigma R_\sigma$,
$R_\sigma$ the reflection matching for $\sigma$ (zero diagonal),
$\mathbb EA=\varepsilon(J-I)$ (each pair $a\ne b$ has unique sum).
Centered terms $X_\sigma=(\xi_\sigma-\varepsilon)R_\sigma$, $\|X_\sigma\|\le1$,
$\sum_\sigma\mathbb EX_\sigma^2=\varepsilon(1-\varepsilon)(n-1)I$
($\sum R_\sigma^2=(n-1)I$: $(R_\sigma^2)_{aa}=1$ iff $a$ has a $\sigma$-partner
in $P$; sum over $\sigma$ counts partners $b\ne a$). So $\nu\le\varepsilon n$.
Weyl: $\lambda_{\max}\ge\varepsilon(n-1)-\delta$,
$\lambda_{\min}\le-\varepsilon+\delta$, $-\lambda_{\min}\le\varepsilon+\delta$.
Hoffman (general form, quoted: $\alpha\le n(-\lambda_{\min})/
(\lambda_{\max}-\lambda_{\min})$ if $\lambda_{\min}<0$) with denominator
$\ge\varepsilon n-2\delta$ gives $\alpha\le n(\varepsilon+\delta)/(\varepsilon n-2\delta)$
(the case $\lambda_{\min}\ge0$ forces $A=0$, $\delta=\varepsilon(n-1)>t_B$,
excluded on $\{\delta\le t_B\}$). $\alpha\le B$ follows from
$\delta\le\varepsilon n(B-1)/(n+2B)$, implied by $\delta\le\varepsilon B/6$
for $n>B$, $B\ge2$ (since $n>\!B$ gives $n/(n+2B)>1/3$ and
$(B-1)/B\ge1/2$, product $>1/6$; sharp check $B=2,n=3$: $3/14>1/6$).
Insert $t=\varepsilon B/6$ in Bernstein:
$t^2/(2(\nu+t/3))\ge(\varepsilon B)^2/[72(\varepsilon n+\varepsilon B)]
=\varepsilon B^2/[72(n+B)]$ (using $\nu\le\varepsilon n$). ∎
*Constant honesty:* at $\lambda_C=20$, $K=5$, $f=n/B=3$ this exponent is
$K\lambda_C/(72(f+1))\approx0.35$ — useless without large $K$. Corollary 3.2
uses $K$ chosen $\gg72(F(D_0)+1)\cdot(\text{container coefficient})$;
for intervals ($r=1$, $F=O(1)$) $K$ in the hundreds suffices in principle,
for Green–Ruzsa $F(D_0)$ it is enormous. This is a fixed-$D_0$ statement.

Sharpness: if $P$ contains a $(B+1)$-AP, $\Pr[\alpha_P>B]\ge(1-\varepsilon)^{2B-1}
=\exp(-2K\lambda_C(1+o(1)))$, so the exponent in $\lambda_C$ cannot exceed
$\approx2K$; FD-spec's $cK/(F+1)$ is consistent and loses vs $2K$ only via
$F$ and Bernstein constants.

**Corollary 3.2 (bounded-$D$ strata).** Fix $D_0$. Choose $K$ large depending
on $D_0$ (container parameters $r(D_0),F(D_0)$ from §3.2, in either quoted
shape). Then for $\lambda_C$ large, union over containers with
$|{\rm Mid}(U)|\le D(B+1)$, $D\le D_0$, plus Lemma 3.1 per container
(container probability $\le2n\exp(-K\lambda_C/(72(F(D_0)+1)))$ beats
$\log\#{\rm cont}_{D_0}=O_{D_0}(\lambda_C)$ once
$K\gg72(F(D_0)+1)\cdot O(r(D_0))$) gives
$\Pr[\exists U\subseteq P\text{-container},|U|=B+1,{\rm Mid}(U)\cap Y=\varnothing]
\to0$. **[Proved modulo quoted Bernstein/Hoffman/containers.]**

### 3.4 Exact remaining gap (FD-INT)

Stratify by $D=|{\rm Mid}(U)|/(B+1)$:
- $D\ge B/K$: generic union over all $U$: $\log\#\le B\lambda_C$ vs
  $\varepsilon DB\ge KD\lambda_C\ge B\lambda_C$ ✓.
- $D\le D_0$: Corollary 3.2 ✓ (modulo quoted).
- $D_0<D<B/K$: **open.** Here $F(D)\to\infty$ in every quoted container
  form, FD-spec exponent $K\lambda_C/(72(F(D)+1))\to$ small while container
  count coefficient $r(D)$ grows; generic counting needs $D\gtrsim B/K$.
  (FD-spec is effective only while typical
  $\|\sum X_\sigma\|\asymp\sqrt{\varepsilon n\log n}\lesssim\varepsilon B$,
  i.e. $f\log n\lesssim K\lambda_C$.)
  Heuristically $\alpha_P\approx n\log\mu/\mu$ ($\mu=\varepsilon n$) for
  random-regular-like graphs (quoted Frieze–Łuczak/Ding–Sly–Sun for uniform
  random regular graphs — **not** our reflection-matching model, and no
  uniformity over GAP shapes quoted), suggesting the true per-GAP
  probability is $\exp(-\omega(\lambda_C))$ well beyond FD-spec's range
  $n\log n\lesssim\varepsilon B^2$ (i.e. $F\lesssim K\lambda_C/\log n$).
  **(FD-INT) = per-GAP large deviation, uniform over GAPs, for intermediate
  doubling.** In thin boxes $D_{\min}(C,B)$ may exceed $D_0$ (TOPLOG §4.4:
  $[4]^s$: $D_{\min}\approx B^{0.403}$), which shrinks—but for
  $B=\lambda^3$ does not empty—the intermediate range
  ($B^{0.403}\ll B/K$). Geometry dependence remains.

**Sufficiency verdict:** TOP-log-S($\mathcal R$) **open at (FD-INT)**.
Union-bound-over-$U$ route is disproved (§3.1); union over containers
without per-GAP probability is the same route; with FD-spec it closes
bounded-$D$ strata only.

## 4. Exact small cases

Method: 1-D $C=[0,N)$, pool $[1,2N-3]$. Direct CP-SAT hitting set
(one constraint per $(B+1)$-subset, minimise $\sum y$) gives OPTIMAL;
returned $Y$ independently re-verified by exact $\alpha$ (CP-SAT MIS).
Constraint generation (CG: HiGHS master + separation, and CP-SAT direct
attempts) for harder cases; brackets labelled $[{\rm lb},{\rm ub}]$ with
lb = master/dual bound, ub = verified feasible $|Y|$.
(Full status per case in `results/exact_mu2.json`; failed-attempt entries
retained there and in record -01.)

| $N$ | $B$ | $\mu_{\rm count}$ | $\mu_{\rm dens}$ | dens$\cdot B$ | dens$\cdot B/\log N$ | $(\log N)/B$ | status |
|---|---|---|---|---|---|---|---|
| 16 | 2 | 14 | 0.483 | 0.97 | 0.35 | 1.39 | OPTIMAL direct |
| 16 | 3 | 12 | 0.414 | 1.24 | 0.45 | 0.92 | OPTIMAL direct |
| 16 | 4 | 8 | 0.276 | 1.10 | 0.40 | 0.69 | OPTIMAL direct |
| 32 | 2 | 30 | 0.492 | 0.98 | 0.28 | 1.73 | OPTIMAL direct |
| 32 | 3 | 29 | 0.475 | 1.43 | 0.41 | 1.16 | OPTIMAL direct (287s) |
| 32 | 4 | $\in[18,21]$ | $\in[0.295,0.344]$ | $\in[1.18,1.38]$ | $\in[0.34,0.40]$ | 0.87 | bracket: CP-SAT dual 18, incumbent 21 verified $\alpha=4$ (greedy-locally-minimal) |
| 64 | 2 | 62 | 0.496 | 0.99 | 0.24 | 2.08 | OPTIMAL direct |
| 64 | 3 | $\in[47,61]$ | $\in[0.376,0.488]$ | $\in[1.13,1.46]$ | $\in[0.27,0.35]$ | 1.39 | bracket: CP-SAT dual 47, incumbent 61 verified $\alpha=3$ (greedy-locally-minimal) |
| 64 | 4 | $\in[18,50]$ | $\in[0.144,0.400]$ | $\in[0.58,1.60]$ | $\in[0.14,0.38]$ | 1.04 | bracket: LP lb $\lceil17.77\rceil=18$ (`lp_bound.py`), greedy ub 50 verified $\alpha=4$; CG master timed out (no lb) |
| 16/32/64 | $N/2$ | 1 | $1/(2N-3)$ | $B/(2N)\approx1/4$ | — | $\approx0$ | singleton control: $\alpha(\{N-1\})=N/2$ verified OPTIMAL |

**Reading.** (i) $B=2$: density $\to1/2$ (parity optimal at these sizes;
$(32,B{=}2)$ optimum is parity-type per round 5). (ii) Densities at fixed
$B$ do not follow $(\log N)/B$ (which exceeds $1$ here — capped/vacuous);
they are consistent with fixed-$B$ rigidity, outside $\mathcal R$.
(iii) $B=4$: $\mu=8$ at $N=16$ (density $0.276$, below parity $15$),
bracket $[18,21]$ at $N=32$ (density $\le0.344$), $[18,50]$ at $N=64$
(incumbent density $0.40$; lower bound is LP/Turán-weak, so the $N=64$
bracket is wide and carries no scaling information beyond $\mu\le50$).
(iv) No case is in $\mathcal R$ asymptotically ($(\log N)/B\approx1$–$2$);
the table's content is regime-boundary confirmation + the singleton
control, exactly as in round 5. $N=64,B=4$ is the closest approach
($(\log N)/B\approx1.04$) and still not an $\mathcal R$ test.

## 5. G1$''$ implication, recomputed

Setup quoted from TOPLOG §6 / TOP §4.4: $A=C_A\lambda^3$, $\lambda=\log(2N)$,
$d=\lfloor2.16\log A\rfloor$ ($2^d\approx A^{1.497}$), improved allocation
(block $\le1/4$, columns $\sum\varepsilon^{(i)}\le1/4$, top $\le1/12$, base
$q_0\approx2^{-d}/3$). (S$\delta$): min-hit density
$\ge\varphi(|C|,B)\Rightarrow\alpha_C\le B$. Intermediate shapes
($2\le s\le d-1$) see min-hit $q_0$ (corner/Cantor recursion, quoted);
$s=1$ columns and $s=d$ global are funded (quoted TOP §4.4).

General $\varphi$: intermediate conclusion is
$\alpha\lesssim\varphi^{-1}(q_0)$ (invert $\varphi$ in $B$), via
$\alpha_T\le\alpha_{C(T)}+2s$.

| granted sufficiency $\varphi$ | intermediate $\alpha$ bound | vs $A$ |
|---|---|---|
| $K(\log\|C\|)/B$ (TOP-log-S / FD full) | $K\lambda/q_0\approx3K\lambda2^d\asymp\lambda A^{1.497}$ | $A^{3/2}$polylog — **not** $A$ |
| $K(\log\|C\|)^2/B$ (weaker, larger $\varphi$) | $K\lambda^2/q_0\asymp\lambda^2A^{1.497}$ | worse; no bookkeeping change helps ($\alpha_T\le\alpha_C+2s$ is $O(d)$) |
| $c/B$ (ideal Turán-strength sufficiency) | $c/q_0\approx3c2^d\asymp A^{1.497}$ | still $\gg A$ |
| $\varphi\le q_0$ needed for $\alpha\le A$ | $A\varphi\le Aq_0\approx\tfrac13A^{-0.497}\to0$, i.e. $\varphi=o(1/A)$ | impossible for uniform-density boxes with $s=O(1)$: Turán $\mu_{\rm dens}\ge(2^{-s}+o(1))/A$ [Proved §2.3 form] |

Numerics (`exponents2.py` §D, $C_A=1$ illustrative): $\lambda=20$:
$A=8000$, $d=19$, $q_0=6.4\times10^{-7}$, $(\log)/A=2.5\times10^{-3}$,
$q_0/((\log)/A)\approx2.5\times10^{-4}$, $(\lambda/q_0)/A\approx3.9\times10^3$.

**Necessity side.** Best proved: Turán (average-density form).
$q_0$ vs Turán threshold $2^{-s}/A$ on $C(T)$: for $s$ near $d$,
$2^{-s}/A\approx6q_0/A\ll q_0$ (no refutation). For $s=O(1)$,
$2^{-s}/A\gg q_0$ would refute only if applied to a sub-box/subset
$D'$ with $|D'|\gg A$, $|D'|/|{\rm Mid}(D')|\ge c>0$, and *average*
$\delta\approx q_0$ on ${\rm Mid}(D')$ (Turán needs average, not
min-hit). Checked here against G1PP §4 (read in this round):
- *Diagonal segments do not obviously qualify:* for generic $U$ in a
  funded column direction, ${\rm Mid}(U)$ spreads over the column with
  average $\delta\approx\varepsilon^{(i)}/2$ (G1PP §4, lines 393–396);
  a diagonal $D'$ in directions $i,j$ likewise meets column Top zones
  at a positive fraction of scales. Average $\approx q_0$ on
  ${\rm Mid}(D')$ would require the column budget concentrated on
  scales/directions avoiding $D'$ — an allocation-specific property,
  not established here.
- *Cantor-type sets qualify on density but not on Turán:* subcubes
  ($|D'|=2^t$, $|{\rm Mid}(D')|=3^t$) can have min-hit $\approx q_0$
  (TOPLOG §6, quoted) but $|D'|/|{\rm Mid}(D')|=(2/3)^t\to0$, so Turán
  threshold $(2/3)^t/A\ll q_0$ — no contradiction.
Hence Turán does **not** refute the candidate on intermediate shapes
with the quoted allocation facts; refutation needs log-necessity
(TOP-log-N/(NEC), §2: APH false, arbitrary-$U$ open) applied to the
corner/Cantor sub-box, exactly as in TOPLOG §6. The needed extra input
is named:

> **(NEC-corner)** Arbitrary-$U$ necessity at threshold $\gg q_0$
> ($\gg A^{-1.497}$; $(\log|C|)/A$ would do) for the corner sub-boxes
> arising from intermediate shapes — a thin-box instance of (NEC).

**Net G1$''$:** $\alpha\le A$ follows from **neither** direction at any
proved (or APH/FD-strength) threshold. Conditional bounds:
$A^{3/2}$polylog (FD full) / refutation ((NEC-corner) log-density on
corner/Cantor sub-boxes). Both conditionals are named, not discharged.

## 6. Exact remaining gaps

- **TOP-log-N($\mathcal R$) ≡ (NEC)** (arbitrary-$U$, growing $B$,
  all boxes incl. thin). (APH) is **false** (digit, §2.2) — do not reuse.
  Proved: Turán $1/B$; fractional cap $1/B$ explains counting barrier.
  Needed: integrality theorem for ${\rm Mid}$-patterns at density
  $1-\varepsilon$, $\varepsilon\asymp(\log\|C\|)/B$. Weaker AP-target
  (digit-optimal $\asymp(\log)/(B\log B)$ lower bound) also open and
  insufficient for TOP-log.
- **TOP-log-S($\mathcal R$) ≡ (FD-INT)** (intermediate doubling
  $D_0<D\lesssim B/K$, §3.4). Proved modulo quoted: FD-spec bounded-$D$
  strata (Lemma 3.1/Cor. 3.2 — matrix Bernstein + Hoffman constants
  flagged, container shapes §3.2 flagged). Naive union over $U$ dead
  (§3.1, rigorous first-moment lower bound); better $d(D),f(D)$ cannot
  fix it (interval counting-sharpness).
- **G1$''$ candidate:** $\alpha\le A$ open. Via FD: only
  $A^{3/2}$polylog. Via necessity: refutation conditional on
  (NEC-corner) (§5; Turán does not suffice on Cantor/diagonal sets).
  REACH unchanged (TOP §8).

**Bottom line.** Literal TOP-log false (round 5). Repaired TOP-log in
$\mathcal R$: necessity's named AP step (APH) is **refuted** (digit
construction beats random by $\log k$); sufficiency's union bound is
**disproved** and its per-GAP replacement (FD) is **proved only for
bounded doubling** (FD-spec) modulo quoted Bernstein/Hoffman/container
forms. Repaired TOP-log itself: **open at (NEC) and (FD-INT)** — neither
proved (modulo a named Freiman input) nor refuted in $\mathcal R$.
Exact small cases confirm regime boundaries and touch $\mathcal R$
nowhere.

## 7. Evidence, reproduction, limitations

- **Scripts:** `scripts/exact_mu2.py` (direct CP-SAT + CP-SAT-CG attempt,
  singleton control), `scripts/exact_mu_highs2.py` (HiGHS full/CG),
  `scripts/lp_bound.py` (LP lower bounds), `scripts/greedy_delete.py`,
  `scripts/greedy_multi.py`, `scripts/greedy_cases.py` (greedy-deletion
  incumbents, each removal exact-$\alpha$-checked),
  `scripts/exponents2.py` (§§A–E: digit verification + asymptotics,
  interval-block first moment + $f_0$, container shapes illustrative,
  G1$''$ table, product obstruction), `scripts/summarize2.py`. Results:
  `results/exact_mu2.json`, `results/singleton_control.json`,
  `results/exponents2.json`, `results/lp_bounds.json`,
  `results/greedy_incumbent.json`, `results/greedy_incumbents2.json`.
  Records: `records/...-01.md` (exact), `-02.md` (analytic).
- **Reproduce** (workdir = this folder; Python 3.11.9, OR-Tools 9.15.6755,
  SciPy 1.16.3/HiGHS; seeds in scripts):
  `python scripts\exponents2.py` (seconds);
  `python scripts\exact_mu2.py 16:2 16:3 16:4 32:2 64:2 60` (seconds);
  hard cases per record -01 (long; brackets labelled).
- **Limitations:** $\ell=1$; Freiman/Sanders/Raghavan/Brown–Freedman/
  Szemerédi forms quoted from primary statements found by web search —
  constants $C$ in Green–Ruzsa, $O(1)$ exponents in Sanders/Raghavan,
  $N_0(k)$ in Szemerédi forms **not** extracted/re-derived (flagged where
  used); matrix Bernstein/Hoffman quoted with standard forms (constants
  in Lemma 3.1 not optimised); G1PP §4 allocation rechecked for §5
  diagonal/Cantor discussion, corner min-hit $q_0$ itself quoted from
  TOPLOG §6; hard exact cases may remain brackets (§4).
- **Suggested INDEX rows** (index not modified — scope is this folder):
  `2026-12-15-round6-toplog2-01 | round6-toplog2 | TOP-log repaired: APH/FD? | APH false (digit construction, proved); FD-spec bounded-D proved modulo quoted Bernstein/Hoffman/containers, FD-INT open; (NEC)/(NEC-corner) open; exact mu extended | TOPLOG2.md | (NEC) arbitrary-U log lower bound; (FD-INT) intermediate-doubling GAP large deviation`;
  `...-02 | round6-toplog2 numerics | exact mu N=16,32,64 B=2,3,4 + exponents | exact_mu2.json, exponents2.json`.
