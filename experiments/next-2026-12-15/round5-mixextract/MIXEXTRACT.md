# Round 5 Track R5-A (2026-12-15): ML3-mix-extract — existence of tight mixed covers

- **Track / scope:** `experiments/next-2026-12-15/round5-mixextract/` only.
  Paper mathematics + light Python numerics. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`; `round4-multimodulus/MULTIMODULUS.md`
  (Theorem M heavy/spread dichotomy for AP/mixed-covered targets, §3.3 mixed form,
  §5–§6 mixed family and pure-AP refutation, §7 ML3-mix-extract statement);
  `round3-ml3-extract/ML3-EXTRACT.md` (Cap-PR, $B_s$, $k$-AP counterexample, ML3-min);
  `round2-ml3/ML3.md` (metric package (i)–(v), $t_R$ arithmetic);
  overnight `phase4-fourier/FOURIER.md` ($D^*$, $R(F)$, $W\ge n^2/R(F)$, $D_{\rm low}\ge D_{\rm unif}$ mechanism).
- **Labels:** [Proved here] complete paper argument (modulo the two quoted inputs named
  in §3.1: PNT prime intervals, and Bernstein's inequality for sums of independent
  Bernoulli variables; the $O(1/N)$ cross-inner-product bounds are reproved in outline
  in §3.5 from MULTIMODULUS §2.2). [Quoted] sibling/named input.
  [Numerical-exact] exact rational/integer computation in `scripts/`.
  [Toy] finite analogue with free $A_{\rm cap}$, **not** literal $A=C\lambda^3$ at toy $N$.
  [Heuristic] greedy cover search, never load-bearing for the verdict.

## Verdict summary

| Object | Verdict |
|---|---|
| ML3-mix-extract as stated in MULTIMODULUS §7 (tight $\star$, $\rho<1$) | **REFUTED** [Proved here §3–§5, modulo quoted PNT + Bernstein]. Counterexample family: $k=\lceil A^{2/5}\rceil$ prime-step APs (as in R3/R4) **plus $b\asymp\sqrt N/A^3$ short interval blocks of length $L\asymp A^2$ at random slot positions**. It satisfies (i)–(v) for arbitrarily large $N$ with $D_{\rm low}\to\infty$, yet **every** mixed cover (pairwise-coprime AP classes + disjoint intervals) either has $|U|\ge2n$ or $\rho:=A(\sum B_i^{\rm mix}+1)(r+1)/(2n-|U|)\ge1$. The natural cover already fails by $\rho_{\rm nat}\asymp\sqrt N/A^7$ (and by $\ge cA^{12/5}$ from the $Kr$ term alone). |
| Greedy interval+AP extraction (Task 2 attempt) | **Fails at exactly the many-blocks step** (§2): largest-gap intervals give $r=b\asymp\sqrt N/A^3$; sieve AP classes for the blocks are blocked by a random-position anti-concentration lemma (AP-HIT, §3.6). One interval block ($r=1$, R4 §6) is tight; $b\to\infty$ blocks are not. |
| Loss variants $\star_\Lambda$, $\rho\le\Lambda$ (§6) | **No loss $\Lambda>1$ is both nontrivial and sufficient.** $\star_\Lambda\Rightarrow\alpha>A/\Lambda$ by Theorem M's proof, so $\Lambda>1$ cannot contradict $\alpha\le A$ (worst-case predecessor $|X|=2n$ is attainable, factor exactly 1). $\Lambda=A^e$, $e<3/5$ fixed, is also refuted for the family (§6.3). $\Lambda\gtrsim A$ is trivially true for *every* $F$ (singleton intervals, $\rho=A(1+1/n)$) and vacuous. Poly($A$) loss does **not** beat ${\rm thr}=N/(8A^2)$ via the one-step Theorem M route. |
| ML3-min / retention (R) | **Not refuted. Still open for reachable chains.** The refutation is of the *static* extraction step (arbitrary $F$ satisfying (i)–(v)). A reachable $F_{t_R}$ may carry chain-history structure excluding this family (cf. MULTIMODULUS §6.4). Any proof of ML3-min must now use reachability or a capacity argument stronger than Theorem M applied to a static mixed cover. |
| Numerics (§7) | [Toy, heuristic search] $\min\rho$ over searched covers grows $23\to2054$ as $b:10\to240$ at $N=240000$; grouping blocks or AP-completing them forces $|U|>2n$. [Numerical-exact log-arithmetic] at $\lambda=10^3,10^4,10^5$: $W_{\rm bd}/{\rm thr}\to0$ like $A^{-2}$, $\log_{10}\rho_{\rm nat}\approx154,2087,21610$. |

Nothing here improves the unrestricted 1/13 bound.

---

## 0. Notation (inherited)

Chain $F_0=[N]$, $F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$, $n_i=|F_i|$, $N=n_0$,
$\lambda=\log(2N)$, $A=C\lambda^3$ ($C>0$ fixed), $a_i=\alpha(G(F_i,F_{i+1}))$,
ratios $n_i/4\le n_{i+1}\le n_i/2$ where stated,
$t_R=\lceil4\log_2(2A)\rceil$, ${\rm thr}=N/(8A^2)$.
Target layer $F=F_t$, $n=|F|$.
$R(F)=\max_s\#\{(x,y)\in F^2:x+y=s\}$, $E(p)=\sum_s(p*p)(s)^2$,
$W(F)=1/\min_pE(p)$, $D(p)=P_2(p)/E(p)$, $P_2=\sum p(x)^2$,
$D_{\rm low}(F)=\min\{D(p):p\text{ minimises }E\}$ [ML3 §0/Track4].
Static bounds [Quoted ML3 S1]: $W(F)\ge\max\{n,n^2/R(F),D_{\rm low}(F)^2\}$;
also $D_{\rm low}(F)\ge D_{\rm unif}(F):=(1/n)/E_{\rm unif}$ for uniform $p$
(any minimiser $p^*$: $P_2(p^*)\ge1/n$, $E(p^*)\le E_{\rm unif}$)
[ML3-EXTRACT §5.4].
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$.
Metric: ${\rm span}(F)=\max F-\min F+1$, ${\rm maxgap}(F)$ = max consecutive difference.
Net lemma [ML3 §2.1]: ${\rm maxgap}(F_t)\le(A+1)^{t_R}=:G_{t_R}$,
${\rm span}(F_t)\ge N-2G_{t_R}$ at $t\le t_R$.
$t_R$ arithmetic [ML3 §0]: $16A^4\le2^{t_R}<32A^4$, $256A^8\le4^{t_R}<1024A^8$.
Turán/Caro–Wei: $\alpha(G)\ge|V|/(\bar d+1)$ [MULTIMODULUS §0].

Throughout "large $N/A$" means $A$ large enough for the finitely many displayed
polynomial-in-$A$ inequalities and $N$ large enough that $\sqrt N\gg{\rm poly}(A)$
and $\log N\ll A^3$; both hold eventually since $A=C\lambda^3$, $\lambda=\log(2N)$
($\sqrt N=e^{\lambda/2}$, $\log N\asymp\lambda$).

## 1. Task 1 — ML3-mix-extract′ restated precisely

### 1.1 The metric package (i)–(v)

[ML3-EXTRACT §1, MULTIMODULUS §0/§7 verbatim] $F\subseteq[1,N]$, $n=|F|$:

- (i) ${\rm span}(F)\ge N-2(A+1)^{t_R}$;
- (ii) ${\rm maxgap}(F)\le(A+1)^{t_R}$;
- (iii) $N4^{-t_R}\le n\le N2^{-t_R}$;
- (iv) $W(F)\le{\rm thr}=N/(8A^2)$;
- (v) $D_{\rm low}(F)>D_0$, where $D_0$ is the existential constant below.

### 1.2 Mixed covers, $B_i^{\rm mix}$, $U$, $r$, and $(\star)$

[MULTIMODULUS §3.1/§3.3] A **mixed cover** of $F$ consists of

- AP classes ${\rm AP}_i=\{x\in[1,N]:x\equiv a_i\pmod{m_i}\}$, $i=1,\dots,K$,
  with $m_i$ **pairwise coprime odd integers $\ge3$**;
- disjoint intervals $J_1,\dots,J_r\subseteq[1,N]$ ($r\ge0$; $r=0$ means no intervals),

such that $F\subseteq U:=\bigl(\bigcup_i{\rm AP}_i\bigr)\cup\bigl(\bigcup_jJ_j\bigr)$.
Write $S_1=\sum_i1/m_i$, $S_2=\sum_i1/m_i^2$, $J_{\rm tot}=\sum_j|J_j|$
($|J_j|$ = number of grid points in $J_j$). For budget $A$ [MULTIMODULUS §3.1/§3.3]:

$$
B_i^*=A\Bigl(1+\sum_{j\ne i}\Bigl(\frac{N}{2m_im_j}+1\Bigr)\Bigr),\qquad
B_i^{\rm mix}=B_i^*+A\sum_{j=1}^r\Bigl(\frac{|J_j|}{m_i}+1\Bigr).
$$

Summing over $i$ (each ordered pair $i\ne j$ contributes $N/(2m_im_j)+1$;
$\sum_i\sum_j|J_j|/m_i=J_{\rm tot}S_1$; the $+1$'s contribute $K+K(K-1)=K^2$ and $Kr$):

$$
\sum_iB_i^{\rm mix}
=A\Bigl[K^2+\frac N2\bigl(S_1^2-S_2\bigr)+J_{\rm tot}S_1+Kr\Bigr]
=:A\cdot{\cal D}\ \ge0. \tag{1.1}
$$

**Theorem M (mixed)** [MULTIMODULUS §3.3, proved there]. *If $X\subseteq[1,N]$ and*
$(|X|-|U|)/(r+1)>A(\sum_iB_i^{\rm mix}+1)$ *then $\alpha(G(X,F))>A$ for every
$F\subseteq U$.* (Heavy case: a non-self class mod $2m_i$ with $>B_i^{\rm mix}$ points
has no ${\rm AP}_i$-edges inside and $\le B_i^{\rm mix}/A$ neighbours via other
components, Turán concludes. Spread case: largest gap of $\bigcup J_j$ gives a pool
$P_1$, $|P_1|\ge(|X|-|U|)/(r+1)$, of max degree $\le\sum_iB_i^{\rm mix}$ inside the pool,
Turán concludes. $K=0$ included.)

> **ML3-mix-extract** [MULTIMODULUS §7 verbatim, quantifiers made explicit].
> $\exists$ absolute $D_0,N_0$ such that for all $N\ge N_0$ (with $A=C\lambda^3$,
> $\lambda=\log(2N)$, $t_R$, ${\rm thr}$ as above), every $F\subseteq[1,N]$ satisfying
> (i)–(v) admits a mixed cover as above with, writing $n=|F|$,
> $$(\star)\qquad\frac{2n-|U|}{r+1}\ >\ A\Bigl(\sum_iB_i^{\rm mix}+1\Bigr)
> \qquad\text{and}\qquad |U|\le2n.$$
> [Role: then Theorem M gives $\alpha(G(X,F))>A$ for every ratio predecessor
> $|X|\in[2n,4n]$, contradicting a cheap last step; with Track 4 low-$D$ this
> proves ML3-min, hence retention (R).]

Define the **cover ratio** (with $\rho=+\infty$ if $|U|\ge2n$)

$$
\rho({\rm cover}):=\frac{A\bigl(\sum_iB_i^{\rm mix}+1\bigr)(r+1)}{2n-|U|},
\qquad\text{so }(\star)\iff\rho<1\ \text{and}\ |U|<2n. \tag{1.2}
$$

*Quantifier warning.* $D_0$ is existential: to refute ML3-mix-extract one must, for
**every** fixed $D_0$, produce arbitrarily large $N$ and $F$ satisfying (i)–(v) with
$D_{\rm low}>D_0$ and $\rho\ge1$ (or $|U|\ge2n$) for **every** mixed cover.
Our family has $D_{\rm low}\ge cA^{4/5}\to\infty$ (§3.5), so it does this.

*Useful necessary consequences of $(\star)$.* Since $|U|\ge n$ (cover) and
$2n-|U|>0$,
$(r+1)A(\sum B_i^{\rm mix}+1)<2n-|U|\le n$, hence with (1.1), all terms $\ge0$:

$$
(r+1)A^2K^2<n,\quad (r+1)A^2\tfrac N2(S_1^2-S_2)<n,\quad
(r+1)A^2J_{\rm tot}S_1<n,\quad (r+1)A^2Kr<n,\quad (r+1)A<n, \tag{1.3}
$$
and $J_{\rm tot}=|\bigcup J_j|\le|U|<2n$.

## 2. Task 2a — Greedy extraction attempt and where it breaks

**Attempt (sieve + largest gaps).** (a) Cut $[1,N]$ at the largest gaps of $F$ to
obtain interval pieces; take the pieces as $J_j$'s. (b) Sieve: repeatedly pick an
unused prime modulus $m\le G_{t_R}$ maximising the number of still-uncovered points
in one residue class mod $m$; add that class; delete covered points. This is the
natural whole-set analogue of the R4 §6.1 cover (original APs + block intervals).

**Where it breaks.** Step (a) is forced to take $r$ = number of interval blocks
when $F$ contains many short blocks separated by gaps $\gg L$ (merging two blocks
into one $J_j$ costs the whole gap in $J_{\rm tot}$, and gaps are $\gtrsim\sqrt NA^3$ in
§3, so $J_{\rm tot}\le2n$ forces $r$ almost as large as the block count — §5.3).
Then the $Kr$ term in (1.1) and the $(r+1)$ divisor in $(\star)$ both blow up:
for the natural cover of §3, $\rho_{\rm nat}\ge cA^{12/5}$ from $Kr$ alone and
$\rho_{\rm nat}\asymp\sqrt N/A^7$ overall (§4.1). Step (b) is forced to cover those
blocks by AP classes instead; §3.6 (AP-HIT) shows random block positions admit no
sufficiently hitting AP classes at small density $S_1$, and §5.2 shows
$S_1\ge A^{-4}$ already forces $|U|>2n$. The **exact failing step** is therefore:
> "many short blocks $\Rightarrow$ either $r$ large (interval cover) or $S_1/K$
> large (AP cover), each defeating $(\star)$" — with no third option, because
> intervals spanning $\ge2$ blocks pay the inter-block gaps (§5.3) and AP
> classes meet randomly placed blocks only at density rate (Lemma 3.6).

With **one** block this collapses to R4 §6.3 ($r=1$, tight). The obstruction is
specifically *unbounded block count at length $L\asymp A^2$*, compatible with
(i)–(iv) precisely because the AP backbone supplies max-gap/span and the
block-pair selected terms (§3.4) supply $W\le{\rm thr}$ at the
$b\asymp\sqrt N/A^3$ scale. §3–§5 make this a proof that **every** cover is loose.

## 3. Task 2b — Counterexample family: (i)–(v) hold

### 3.1 Construction and parameters

Fix $C>0$, $A=C\lambda^3$, $\lambda=\log(2N)$, $N$ large. Parameters:

$$
k=\lceil A^{2/5}\rceil,\qquad X_0=\lceil kA^6\rceil,\qquad
L=\lceil A^2\rceil,\qquad b=\lfloor\sqrt N\,A^{-3}\rfloor,\qquad
\Delta=\lfloor N/b\rfloor .
$$

Choose distinct primes $p_1,\dots,p_k\in[X_0,2X_0]$ [Quoted PNT:
$\pi(2X_0)-\pi(X_0)\sim X_0/\log X_0\gg k$]. Let
${\rm AP}_i=\{x\in[1,N]:x\equiv1\pmod{p_i}\}$, $F_{\rm AP}=\bigcup_i{\rm AP}_i$.

Partition the first $b\Delta$ points of $[1,N]$ into $b$ slots
${\cal S}_t=\{(t-1)\Delta+1,\dots,t\Delta\}$. In slot $t$ place an interval block
$I_t$ of $L$ consecutive points whose offset $X_t$ is uniform on
$[\lceil\Delta/4\rceil,\lfloor3\Delta/4\rfloor-L]$ (integers), independently across
$t$; **the offsets are then fixed once and for all to a choice satisfying
Lemma 3.6 (AP-HIT)** — existence by the union bound there; all other properties
below hold for every choice of offsets in these ranges.
Set $F=F_{\rm AP}\cup\bigcup_{t=1}^bI_t$, $n=|F|$, $n_B=bL$ (nominal block points).

Immediate size facts (large $N/A$): $b\asymp\sqrt NA^{-3}\to\infty$,
$b\le\sqrt NA^{-3}$, $b\ge\sqrt NA^{-3}/2$;
$\Delta\ge\sqrt NA^3/2$, $\Delta b\le N$, $\Delta b\ge N-b\ge N/2$;
offset range count $R_{\rm len}\ge\Delta/4$ (since $\Delta\gg L$);
gap between consecutive blocks $>\Delta/2$ (next block starts $\ge t\Delta+\Delta/4$,
previous ends $\le(t-1)\Delta+3\Delta/4-1$ in 1-based slot coordinates);
$\sum_i1/p_i\in[1/(4A^6),1/A^6]$ (as $X_0\le2kA^6$ for large $A$);
$n_B\le2\sqrt NA^{-1}$.

Disjointify: $C_i'={\rm AP}_i\setminus\bigcup_{j<i}{\rm AP}_j$,
$D_t=I_t\setminus F_{\rm AP}$. Then $F=\bigl(\bigsqcup_iC_i'\bigr)\sqcup
\bigl(\bigsqcup_tD_t\bigr)$, $|C_i'|\ge|{\rm AP}_i|/2$ (overlaps
$\le(N/p_i)(k/X_0)+k$, $k/X_0\le1/A^6$), $|D_t|\ge L/2$
($|I_t\cap{\rm AP}_i|\le L/p_i+1$, summed $\le L/A^6+k\le L/2$).

### 3.2 (i), (ii), (iii) — verified

$n_{\rm AP}:=|F_{\rm AP}|$: $\sum_i|{\rm AP}_i|\in[N/(4A^6)-k,N/A^6+k]$,
total overlap $\le k^2(N/X_0^2+1)\le N/(2A^{12})+k^2/2=o(N/A^6)$ (R4 §1.1
recheck), so $N/(8A^6)\le n_{\rm AP}\le2N/A^6$ for large $N$, and
$n_{\rm AP}\le n\le n_{\rm AP}+n_B\le3N/A^6$ (since $n_B\ll N/A^6$).
Window (iii): $n\le3N/A^6\le N/(32A^4)<N2^{-t_R}$ for $A^2\ge96$
(using $2^{t_R}<32A^4$); $n\ge N/(8A^6)\ge N/(256A^8)\ge N4^{-t_R}$
(using $4^{t_R}\ge256A^8$). ∎

${\rm AP}_1\subseteq F$ gives ${\rm span}(F)\ge N-p_1+1\ge N-2X_0$ and
${\rm maxgap}(F)\le p_1\le2X_0$. Since $t_R\to\infty$ with $A$,
$G_{t_R}=(A+1)^{t_R}\ge A^{t_R}\ge A^8\ge2X_0$ for large $A$
($X_0\le2kA^6\le4A^{32/5}$ eventually $\le A^7$). Hence (i),(ii). ∎

### 3.3 Preliminary: selected-pair lower bound for $E(p)$

**Lemma 3.3** [Proved here]. *For every probability $p$ on $F$ with masses
$\alpha_i=p(C_i')$, $\beta_t=p(D_t)$, conditionals $p_i,p_t^{*}$ and
$q_{ab}$ the conditional convolutions,*
$$
E(p)\ \ge\ \sum_i\alpha_i^4e_i^*+\frac1{2L}\Bigl(\sum_t\beta_t^2\Bigr)^2,
\qquad e_i^*:=\min_{q\text{ on }C_i'}E(q)\ge\frac{p_i}{4N}. \tag{3.1}
$$

*Proof.* $p*p=\sum_{a,b}\alpha_a\alpha_bq_{ab}$ pointwise $\ge0$ sum.
For nonnegatives, $(\sum_{\rm all}x)^2\ge(\sum_{\rm sel}x)^2\ge\sum_{\rm sel}x^2$
pointwise. Select ordered pairs $\{({\rm AP}_i,{\rm AP}_i)\}\cup\{(t,u)\text{ all block pairs}\}$:
$E(p)\ge\sum_i\alpha_i^4\|q_{ii}\|_2^2+\sum_{t,u}\beta_t^2\beta_u^2\|q_{tu}\|_2^2$.
$\|q_{ii}\|_2^2=E(p_i)\ge e_i^*\ge1/|C_i'+C_i'|\ge p_i/(4N)$
($C_i'+C_i'$ lies in one class mod $p_i$ in $[2,2N]$, $\le2N/p_i+1\le4N/p_i$ values;
Cauchy $\sum q^2\ge1/|{\rm supp}|$).
For blocks, ${\rm supp}\,q_{tu}\subseteq I_t+I_u$, an interval of $\le2L-1$ values,
so $\|q_{tu}\|_2^2\ge1/(2L)$; $\sum_{t,u}\beta_t^2\beta_u^2=(\sum_t\beta_t^2)^2$. ∎

Minimising the right side: given $\beta=\sum_t\beta_t$,
$\sum_t\beta_t^2\ge\beta^2/b$ and
$\sum_i\alpha_i^4e_i^*\ge(1-\beta)^4/U$,
$U:=(\sum_i(e_i^*)^{-1/3})^3$ (Lagrange: min of $\sum\alpha_i^4e_i$ at
$\sum\alpha_i=1-\beta$ is $(1-\beta)^4/(\sum e_i^{-1/3})^3$).
Hence $E(p)\ge(1-\beta)^4/U+\beta^4/V$, $V:=2Lb^2$, and
$\min_{\beta\in[0,1]}[(1-\beta)^4/U+\beta^4/V]=(U^{1/3}+V^{1/3})^{-3}$
(derivative: $\beta/(1-\beta)=(V/U)^{1/3}$; boundary values $1/U,1/V$ are larger).

### 3.4 (iv) $W(F)\le{\rm thr}$ — verified

$(e_i^*)^{-1/3}\le(4N/p_i)^{1/3}\le(4N/X_0)^{1/3}$, so
$U\le4k^3N/X_0\le4k^2N/A^6\le16NA^{-26/5}$ ($k\le2A^{2/5}$).
$V=2Lb^2\le4NA^{-4}$ ($L\le2A^2$, $b^2\le NA^{-6}$).
By Lemma 3.3, $\min_pE(p)\ge(U^{1/3}+V^{1/3})^{-3}$, i.e.
$W(F)\le(U^{1/3}+V^{1/3})^3\le4(U+V)\le128NA^{-4}$ for large $A$
(using $(x^{1/3}+y^{1/3})^3\le4(x+y)$).
${\rm thr}=N/(8A^2)$; $128A^{-4}\le1/(8A^2)\iff A^2\ge1024$. Hence (iv) for large $A$. ∎

*Remark.* No position hypothesis on blocks is used: $\|q_{tu}\|_2^2\ge1/(2L)$
holds for any disjoint length-$L$ intervals. This is the block analogue of
MULTIMODULUS Lemma U1, strengthened from self-pairs $(t,t)$ to all block pairs
$(t,u)$ — the cross pairs are what allow $b\asymp\sqrt N$ (effective term
$V=2Lb^2=b\cdot n_B$, not $b^3L$).

### 3.5 (v) $D_{\rm low}(F)>D_0$ — verified via $D_{\rm unif}$

**Lemma 3.5a (AP part, adapted from MULTIMODULUS Thm U2).**
$E_{\rm unif}(F_{\rm AP})\le1024/(k^2n_{\rm AP})+32/N$ for large $N$.

*Proof outline (following MULTIMODULUS §2.2 (ii)–(iv) verbatim in logic).*
Uniform conditionals on $C_i'\subseteq{\rm AP}_i$; masses
$\alpha_i^{\rm AP}=|C_i'|/n_{\rm AP}\in[1/(4k),4/k]$ (sizes within factor 4).
Diagonal: $\sum_i\alpha_i^4\tilde e_i\le k(4/k)^4(4k/n_{\rm AP})=1024/(k^2n_{\rm AP})$
($\tilde e_i\le1/|C_i'|$).
Off-diagonal inner products $\le32/N$: for $i\ne j$,
$r_{ij}(s)\le N/(p_ip_j)+1$ by CRT (one class mod $p_ip_j$), so
$\|q_{ij}\|_\infty\le2N/(p_ip_j)/(|C_i'||C_j'|)\le32/N$ using
$|C_i'|\ge N/(4p_i)$; $\langle q_{ii},q_{jj}\rangle\le\|q_{jj}\|_\infty
\sum_{s\equiv2(p_i)\cap2(p_j)}q_{ii}(s)\le32/N$ similarly; any inner product
involving a cross $q_{ij}$ is $\le\|q_{ij}\|_\infty\le32/N$.
Coefficient sum of off-diagonal terms $\le(\sum_{ab}\alpha_a\alpha_b)^2=1$. ∎

**Lemma 3.5b** [Proved here]. $E_{\rm unif}(F)\le50000\,A^{26/5}/N$ for large $N$,
hence $D_{\rm low}(F)\ge D_{\rm unif}(F)\ge A^{4/5}/150000\to\infty$.

*Proof.* Write uniform-over-$F$ convolution $Q=Q_{\rm AP}+Q_{\rm mix}$,
$Q_{\rm AP}=\sum_{i,j}\alpha_i\alpha_jq_{ij}$ (AP components),
$Q_{\rm mix}$ = terms with $\ge1$ block index; $\alpha_i,\beta_t$ are uniform masses,
$\varepsilon:=\sum\beta_t=n_B'/n\le bL/n_{\rm AP}\le16A^5/\sqrt N$.
$\|Q_{\rm AP}\|_2^2=(n_{\rm AP}/n)^4E_{\rm unif}(F_{\rm AP})
\le1024/(k^2n_{\rm AP})+32/N\le16384A^{26/5}/N$ (Lemma 3.5a, $n_{\rm AP}\ge N/(8A^6)$,
$k\ge A^{2/5}$). Triangle: $\|Q_{\rm mix}\|_2\le\sum_{\rm mixed}\alpha_a\alpha_b\|q_{ab}\|_2$,
$\|q_{ab}\|_2^2\le\max q_{ab}$: block–block $\max q\le1/|D_t|\le2/L$,
contribution $\le\varepsilon^2\sqrt{2/L}\le384A^9/N$;
block–AP $\max q\le1/|C_i'|\le4p_i/N\le32A^{32/5}/N$,
contribution (both orders) $\le2\varepsilon\cdot6A^{16/5}/\sqrt N\le192A^{41/5}/N$.
So $\|Q_{\rm mix}\|_2\le576A^9/N$, ratio to $\|Q_{\rm AP}\|_2$ is
$O(A^{32/5}/\sqrt N)\to0$. Thus $E_{\rm unif}\le3\|Q_{\rm AP}\|_2^2\le50000A^{26/5}/N$.
With $1/n\ge A^6/(3N)$: $D_{\rm unif}=(1/n)/E_{\rm unif}\ge A^{4/5}/150000$,
and $D_{\rm low}\ge D_{\rm unif}$ (§0). ∎

Hence for every fixed $D_0$, (v) holds for all large $N$ (take $A$ large).
This completes (i)–(v) for the family, for **every** choice of block offsets
in their ranges. ∎ (subject to §3.6 for the cover obstruction only)

### 3.6 Random positions: the AP-HIT lemma

For a modulus $m$ and residue $a$, let $C_{m,a}=\{x\in[1,N]:x\equiv a\pmod m\}$
and $H(m,a)=|C_{m,a}\cap\bigcup_tI_t|$ (block points in one AP class).

**Lemma 3.6 (AP-HIT)** [Proved here modulo quoted Bernstein].
*Fix the primes $p_i$ as above. With positive probability over independent uniform
offsets $X_t$ in their middle-half ranges, simultaneously for all integers
$L<m\le N$ and all residues $a$,*
$$
H(m,a)\ \le\ \mu(m,a)+20\sqrt{(\mu(m,a)+1)\log N}+20\log N,
\qquad \mu(m,a):=\mathbb E\,H(m,a)\ \le\ \frac{n_B}{m}+1. \tag{3.2}
$$
*Fix any such offsets henceforth; §3.2–§3.5 are unaffected.*

*Proof.* Fix $(m,a)$, $m>L$. Block $I_t$ (length $L<m$) contains at most one point
of $C_{m,a}$; $H=\sum_tH_t$, $H_t\in\{0,1\}$ independent across slots (independent
offsets), $\mu=\sum_tp_t$.
Bound $p_t$: offset $X$ uniform over an integer interval ${\cal O}_t$ of
$R_{\rm len}\ge\Delta/4$ values. $H_t=1$ iff $X\in[y-L+1,y]$ for some $y\in C_{m,a}$
in the expanded slot range (length $\le R_{\rm len}+L$). These $X$-intervals
(length $L$) are disjoint for distinct $y$ (spacing $m>L$); their number is
$\le(R_{\rm len}+L)/m+1$. Hence
$p_t\le L[(R_{\rm len}+L)/m+1]/R_{\rm len}
=L/m+L^2/(R_{\rm len}m)+L/R_{\rm len}$.
Summing: $\mu\le n_B/m+bL/R_{\rm len}+bL^2/(R_{\rm len}m)\le n_B/m+1$
($bL/R_{\rm len}\le4A^{-4}<1$ for large: $R_{\rm len}\ge\Delta/4\ge\sqrt NA^3/8$,
$bL\le2\sqrt NA^{-1}$; third term $\le (n_B/m)(L/R_{\rm len})\ll1$).
Bernstein [Quoted]: $P(H-\mu\ge t)\le\exp(-t^2/(2\mu+2t/3))$ for sums of
independent Bernoulli variables. With
$t=20\sqrt{(\mu+1)\log N}+20\log N$ ($\log$ natural); a two-case check
($\mu+1\ge\log N$ vs $\mu+1<\log N$, bounding $2\mu+2t/3\le2(\mu+1)+2t/3$)
gives $t^2/(2\mu+2t/3)\ge5\log N$, i.e. probability $\le N^{-5}$. Union bound over $\sum_{m\le N}m\le N^2/2$ pairs
$(m,a)$: total failure probability $\le N^{-3}<1/2$ for large $N$. ∎

*Remark.* Moduli $m\le L$ are excluded from (3.2) deliberately: a length-$L$
interval always meets every class mod $m\le L$ in $\asymp L/m$ points, so no
concentration is needed or true beyond $n_B/m+b\le n_B/m+{\cal O}(b)$.
In §5 those moduli are excluded instead by density ($S_1<A^{-4}<1/L$).

## 4. The natural cover fails badly (preview of the obstruction)

The natural cover (original APs + block intervals: $K=k$, $r=b$,
$S_1=\sum1/p_i\in[A^{-6}/4,A^{-6}]$, $J_{\rm tot}=n_B$, $U=F$, $|U|=n$) has, by (1.1),

$$
\rho_{\rm nat}=\frac{A(\sum B_i^{\rm mix}+1)(b+1)}{n}
\ \ge\ \frac{A^2kb^2}{n}\ \ge\ cA^{12/5}
\quad\text{(from }Kr\text{ term),}
$$
$$
\rho_{\rm nat}\ \ge\ \frac{A^2\cdot\frac N2\cdot\frac12S_1^2\cdot b}{3NA^{-6}}
\ \asymp\ \frac{b}{A^4}\asymp\frac{\sqrt N}{A^7}\to\infty
\quad\text{(from }(N/2)(S_1^2-S_2)\text{ term; }S_2\le S_1/X_0\ll S_1^2).
$$

So the obvious cover is loose by a superpolynomial factor. §5 proves no other
cover does better than $\rho<1$; §6 analyses how much loss would be needed.

## 5. Task 2c — Every mixed cover is loose: proof

Fix $F$ from §3 (offsets satisfying Lemma 3.6) and suppose a mixed cover
(AP moduli $m_1,\dots,m_K$ pairwise coprime odd $\ge3$, residues $a_j$,
disjoint intervals $J_1,\dots,J_r$, $U\supseteq F$) satisfies $(\star)$,
i.e. $\rho<1$ and $|U|<2n$. We derive a contradiction. Notation $S_1,S_2,J_{\rm tot}$
as in §1.2 for this cover. Elementary consequences are (1.3); in particular

$$
K^2<\frac{n}{A^2}\le3NA^{-8},\qquad r<\frac nA\le3NA^{-7},\qquad
J_{\rm tot}\le|U|<2n\le6NA^{-6}. \tag{5.0}
$$

### 5.1 Density: $S_1<A^{-4}$

*Proof.* Suppose $S_1\ge\tau:=A^{-4}$. Take a subfamily of cover AP classes with
reciprocal sum $S_{\rm sub}\in[\tau,\tau+1/3]$ (smallest prefix reaching $\tau$;
last term $\le1/3$). Bonferroni pointwise
($\nu-\binom\nu2\le\mathbf 1_{\nu\ge1}$ for $\nu$ = number of subfamily classes
containing $x$):
$|\bigcup_{\rm sub}C_j|\ge\sum|C_j|-\sum_{s<t}|C_s\cap C_t|
\ge N[S_{\rm sub}-S_{\rm sub}^2/2]-2K^2
\ge N\tau/2-2K^2$ (using $|C_j|\ge N/m_j-1$, $|C_s\cap C_t|\le N/(m_sm_t)+1$
for coprime moduli, $S_{\rm sub}\le1/2$ eventually so $s-s^2/2$ is increasing,
$K^2\le3NA^{-8}$ by (5.0)).
Thus $|U|\ge NA^{-4}/2-6NA^{-8}>6NA^{-6}\ge2n$ for large $A$, contradiction.
Hence $S_1<A^{-4}$. ∎

In particular no cover modulus has $m_j\le L$: $1/m_j\ge1/L\asymp A^{-2}>A^{-4}>S_1\ge1/m_j$.

### 5.2 Backbone lemma: the cover must contain the original AP classes

**Lemma 5.2** [Proved here]. *Under $(\star)$, $K\ge k$ and, after relabelling,
$m_j=p_j$, $a_j\equiv1\pmod{p_j}$ for $j=1,\dots,k$: the cover includes every
original ${\rm AP}_i$.*

*Proof.* Fix $i$. Cover ${\rm AP}_i$ ($|{\rm AP}_i|\ge N/p_i-1$) by cover APs and
intervals. Intervals cover $\le\sum_j(|J_j|/p_i+1)=J_{\rm tot}/p_i+r$ of its points.
For a cover class $C_t$ mod $m_t$: if $p_i\nmid m_t$ then $\gcd(m_t,p_i)=1$ and
$|C_t\cap{\rm AP}_i|\le N/(m_tp_i)+1$ (one class mod $m_tp_i$). If $p_i\mid m_t$,
at most one such $t$ exists (pairwise coprime moduli cannot both be multiples
of $p_i$); call it $t_i$ if present. Its contribution is $\le N/m_{t_i}+1$ if its
residue is compatible ($a_{t_i}\equiv1\pmod{p_i}$), else $0$. Hence

$$
\frac{N}{p_i}-1\le\frac{N}{m_{t_i}}{\bf 1}_{\rm compat}
+\frac{N}{p_i}S_1+K+\frac{J_{\rm tot}}{p_i}+r .
$$

Divide by $N/p_i$: $1\le\frac{p_i}{m_{t_i}}{\bf 1}_{\rm compat}+\varepsilon_i$ with
$\varepsilon_i:=S_1+Kp_i/N+J_{\rm tot}/N+rp_i/N+2p_i/N$.
By §5.1 and (5.0): $S_1<A^{-4}$; $Kp_i/N\le(2\sqrt NA^{-4})(6A^{32/5})/N
=O(A^{12/5}/\sqrt N)\ll1/8$; $rp_i/N\le(3NA^{-7})(6A^{32/5})/N=O(A^{-3/5})\ll1/8$
for large $A$; $J_{\rm tot}/N\le6A^{-6}$; $p_i/N\ll1$.
So $\varepsilon_i<1/2$ for large $A$. Therefore $t_i$ exists, is compatible, and
$p_i/m_{t_i}>1/2$; since $p_i\mid m_{t_i}$, $m_{t_i}=p_i$. Distinct $i$ give
distinct $t_i$ (distinct moduli), so $K\ge k$ and the classes are exactly the
${\rm AP}_i$. ∎

### 5.3 Block dichotomy

For block $I_t$ let $a_t=|I_t\cap\bigcup_jC_j|$ (AP-covered points),
$b_t^{\rm int}=|I_t\cap\bigcup_jJ_j|$. Covering $I_t$ gives $a_t+b_t^{\rm int}\ge L$.
Put ${\cal A}=\{t:a_t\ge L/2\}$, ${\cal I}=\{t:a_t<L/2\}$ (so $t\in{\cal I}\Rightarrow
b_t^{\rm int}>L/2$). One of $|{\cal I}|\ge b/2$, $|{\cal A}|>b/2$ holds.

**Case ${\cal I}$: many interval-majority blocks.** Let $J_j$'s meeting
${\cal I}$-blocks be $R_{\cal I}\le r$ in number, $s_j$ = number of
${\cal I}$-blocks met by $J_j$. Then $\sum_js_j\ge|{\cal I}|$ (each
${\cal I}$-block has $>L/2\ge1$ interval points). Points of $J_j$ in distinct
blocks are $>\Delta/2$ apart (slot gaps, §3.1), so
$|J_j|>(s_j-1)\Delta/2$ and
$J_{\rm tot}\ge\frac\Delta2(\sum_js_j-R_{\cal I})\ge\frac\Delta2(|{\cal I}|-r)$.
If $r<|{\cal I}|/2$ then $J_{\rm tot}\ge\Delta|{\cal I}|/4\ge\Delta b/8\ge N/16>2n$,
contradicting $J_{\rm tot}\le|U|<2n$. Hence $r\ge|{\cal I}|/2\ge b/4$.
With Lemma 5.2 ($K\ge k$), (1.3) gives
$n>(r+1)A^2Kr\ge A^2k(b/4)^2\ge cNA^{-18/5}$ ($b^2\ge NA^{-6}/4$, $k\ge A^{2/5}$),
while $n\le3NA^{-6}$: contradiction for large $A$ ($A^{12/5}$ margin). ∎

**Case ${\cal A}$: many AP-majority blocks.** Then
$\sum_{t\in{\cal A}}a_t\ge|{\cal A}|L/2\ge bL/4=n_B/4$.
But $\sum_ta_t=|(\bigcup_tI_t)\cap(\bigcup_jC_j)|\le\sum_jH(m_j,a_j)$.
Split cover classes by modulus:
$m_j\le L$: none (§5.1);
$L<m_j\le N$: Lemma 3.6 gives
$H_j\le\mu_j+t_j$, $\mu_j\le n_B/m_j+1$,
$t_j=20\sqrt{(\mu_j+1)\log N}+20\log N$;
$m_j>N$: $H_j\le1$.
Hence $\sum_jH_j\le n_BS_1+2K+\sum_jt_j$.
Now $n_BS_1\le2\sqrt NA^{-5}$, $K\le2\sqrt NA^{-4}$ by (5.0), and by Cauchy–Schwarz
$\sum_j\sqrt{\mu_j+1}\le\sqrt{K\sum_j(\mu_j+1)}
\le\sqrt{K(n_BS_1+2K)}=O(\sqrt NA^{-4})$, so
$\sum_jt_j\le O(\sqrt NA^{-4}\log N)=o(n_B)$ ($n_B\asymp\sqrt NA^{-1}$,
$\log N\ll A^3$). Total $\sum_jH_j=o(n_B)<n_B/4$ for large $N$: contradiction. ∎

Both cases contradict $(\star)$. Therefore **no mixed cover of $F$ satisfies
$(\star)$ and $|U|\le2n$**, for arbitrarily large $N$, with $F$ satisfying
(i)–(v) (for the given $D_0$, take $N$ large). This refutes ML3-mix-extract. ∎

*Remark (where each hypothesis was used).* (ii) max-gap is supplied by
${\rm AP}_1$ and is barely used in §5 — the backbone lemma uses only that
${\rm AP}_i\subseteq F$ with prime steps $p_i\asymp X_0\ll G_{t_R}$.
(iii) window caps $n\le3NA^{-6}$ (used in (5.0) and the ${\cal I}$-case margin).
The exponent choices $k=A^{2/5}$, $X_0=kA^6$, $L=A^2$, $b=\sqrt NA^{-3}$ are
forced up to slack by: $W$-effective terms $k^2n_{\rm AP}\asymp NA^{-26/5}$ and
$b\,n_B\asymp NA^{-4}$ both $\ll{\rm thr}$ (§3.4);
${\cal I}$-case margin $A^2kb^2/n\asymp A^{12/5}\to\infty$;
$bL\ll n_{\rm AP}$ (blocks negligible mass, §3.5);
$L\gg k$ and $L\gg A$ (AP-HIT ranges, $|D_t|\ge L/2$).

## 6. Task 3 — Loss variants: weakest sufficient form, and its status

Define $\star_\Lambda$: $\exists$ mixed cover with $|U|<2n$ and $\rho\le\Lambda$
($\rho$ as in (1.2); $\star=\star_1$ up to strictness).

### 6.1 Propagation through Theorem M: any $\Lambda>1$ is insufficient

**Lemma 6.1** [Proved here from MULTIMODULUS §3.3 proof]. *If $F$ admits a cover
with $\rho\le\Lambda$ and $|X|\ge2n$, then $\alpha(G(X,F))>A/\Lambda$.*

*Proof.* Theorem M proof with the cover's $B_i^{\rm mix}$ (budget $A$):
heavy case gives $\alpha>A$ directly; spread case gives a pool
$P_1\subseteq X\setminus U$ (largest interval gap) with
$|P_1|\ge(|X|-|U|)/(r+1)$ and max degree $\le\sum_iB_i^{\rm mix}$, so Turán gives
$\alpha\ge|P_1|/(\sum_iB_i^{\rm mix}+1)
\ge(2n-|U|)/[(r+1)(\sum_iB_i^{\rm mix}+1)]=A/\rho\ge A/\Lambda$. ∎

Cheapness of the last step is $\alpha\le A$. Lemma 6.1 contradicts it only if
$A/\Lambda\ge A$, i.e. $\Lambda\le1$. The bound is sharp for the one-step route:
predecessor ratio $|X|=2n$ occurs (ratio-$1/2$ step) and covers with $|U|=n$
(natural cover of §4) give $(|X|-|U|)/(2n-|U|)=1$ exactly — no slack factor to
absorb $\Lambda>1$ in the worst case. Recomputing Theorem M at budget
${\cal A}=A/\sqrt\Lambda$ improves $A/\Lambda$ to $\gtrsim A/\sqrt\Lambda$
(the $+1$ in $\sum B_i+1$ prevents a clean statement), still $<A$ for every
$\Lambda>1$. **Budget vs ${\rm thr}$:** ${\rm thr}=N/(8A^2)$ enters ML3-min only
through hypothesis (iv) $W\le{\rm thr}$; a loss $\Lambda=A^e$ in $\star$ yields
$\alpha>A^{1-e}$ (resp. $\gtrsim A^{1-e/2}$), which is consistent with
$a_{t_R-1}\le A$ for every fixed $e>0$ and with $\log A$ loss
($\alpha>A/\log A$). Poly($A$) or log-factor loss therefore does **not** beat
${\rm thr}$ via Theorem M. The weakest statement sufficient for retention *via
Theorem M + low-$D$* is exactly $\star$ ($\Lambda<1$, worst-case predecessor).

### 6.2 The trivial end: $\Lambda\approx A$ is always true and vacuous

Every $F$ has the singleton-interval cover ($r=n$, $K=0$, $\sum B_i=0$, $|U|=n$):
$\rho=A(n+1)/n=A(1+1/n)$. So $\star_\Lambda$ holds for all $F$ when
$\Lambda\ge A(1+1/n)$, and Lemma 6.1 then gives only $\alpha\gtrsim1$.
Loss variants are thus sandwiched: $\Lambda\ge A$ trivial/useless,
$1<\Lambda<A$ insufficient by §6.1, $\Lambda<1$ = $\star$, refuted in §5.

### 6.3 Nontrivial loss is also false for the family (small exponents)

For $\Lambda\le A^{1/2}$ (fixed exponent $<3/5$ suffices for the estimates below),
$\star_\Lambda$ is refuted for the §3 family for large $N$: repeating §5 with
$\rho\le\Lambda$ gives $K^2\le\Lambda n/A^2$, $r\le\Lambda n/A$,
$S_1<A^{-4}$ (Bonferroni error $K^2\ll NA^{-4}$ unchanged),
$\varepsilon_i\ll1/2$ in Lemma 5.2 (terms: $Kp_i/N=O(\sqrt\Lambda A^{12/5}/\sqrt N)$,
$rp_i/N=O(\Lambda A^{-3/5})$), hence $K\ge k$; the ${\cal I}$-case then gives
$\rho\ge c\sqrt N/A^7\gg\Lambda$; the ${\cal A}$-case forces
$K\ge c\,n_B/\log N$ (else $\sum H_j<n_B/4$ by Lemma 3.6 as in §5), hence
$\rho\ge A^2K^2/n\ge cA^6/\log^2N\gg\Lambda$. So $\min\rho$ for this family lies
between $A^{3/5}$-scale lower bounds (from the ${\rm AP}_1$-covering count
$r\ge N/p_1$ when $K=0$) and $A(1+1/n)$ (singletons) — in any case $>1$ and,
for retention, useless. [The exact $\min\rho$ exponent is not determined here
and is not needed.]

**Weakest sufficient variant — status.** *Sufficient:* $\Lambda<1$ (tight $\star$),
no weaker loss suffices worst-case (§6.1). *True:* only $\Lambda\gtrsim A$
(trivial, §6.2). Hence **static mixed-cover extraction from (i)–(v) cannot prove
ML3-min at any loss**. A proof must exploit reachability (chain history of
$F_{t_R}$, cf. MULTIMODULUS §6.4 where joint residue tracking was shown to fail
without extraction) or a capacity theorem strictly stronger than Theorem M for
uncovered targets. ML3-min itself is not refuted: §3 $F$ is an abstract
(i)–(v) set; whether a cheap chain can reach it is a different question, and
Theorem M in loss form (§6.1) gives only $\alpha>A/\rho_{\rm nat}$ with
$\rho_{\rm nat}\asymp\sqrt N/A^7$, i.e. $\alpha\gg1$ but $\ll A$ possible.

## 7. Task 4 — Numerics

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6). [Toy] $A_{\rm cap}=10$ is a
free parameter, **not** literal $C\log^3(2N)$ (infeasible at toy $N$:
literal $X_0=kA^6$ exceeds $N$ by hundreds of orders of magnitude).
$\rho$ for each stated cover is exact rational arithmetic (`Fraction`);
the *search* over covers is [Heuristic] greedy. Reproductions:
`python scripts/run_toy.py`, `python scripts/analytic_scaling.py`,
`python scripts/summarize_toy.py` (from this folder).

### 7.1 Toy sweeps (`results/toy.json`, `results/summary_toy.txt`)

$N=240000$, original primes $101,103,107,109$ (residue 1), $L=32$,
$b\in\{10,30,60,120,240\}$ random slot offsets (seed 20261215), plus
$L\in\{8,128\}$ at $b=120$ and periodic offsets at $b=120$.
$E_{\rm unif}$ by FFT (integer rounding; $\sum r=n^2$ checked);
$D_{\rm unif}\approx16$–$21$ (toy analogue of $k^2=16$).
Covers evaluated: natural (original APs + block intervals), grouped natural
($g=2,4,8,16$ consecutive blocks per interval), greedy AP-completion
(prime moduli $\le997$), greedy mixed (efficiency and absolute scoring).

| $b$ | $n$ | $D_{\rm unif}$ | heuristic $\min\rho$ | natural $\rho$ ($g{=}1$) | grouped $g\ge2$ | AP-completion |
|---|---|---|---|---|---|---|
| 10 | 9334 | 16.5 | 23.5 | 23.5 | $|U|>2n$ ($\rho=\infty$) | completes, $|U|=187163>2n$ |
| 30 | 9948 | 17.9 | 94.6 | 94.6 | $|U|>2n$ | completes, $|U|>2n$ |
| 60 | 10876 | 19.4 | 258.1 | 258.1 | $|U|>2n$ | completes, $|U|>2n$ |
| 120 | 12722 | 20.6 | 735.5 | 735.5 | $|U|>2n$ | candidate primes exhausted, $|U|>2n$ |
| 240 | 16423 | 19.0 | 2054.1 | 2054.1 | $|U|>2n$ | exhausted, $|U|>2n$ |

Heuristic minimum is always the natural ($g{=}1$, greedy-mixed-eff) cover;
$\rho$ grows $\approx b^2/n$ as predicted by the $Kr$ term. Periodic offsets
($b{=}120$: $\min\rho=735.9$) are indistinguishable from random at toy scale —
the AP-HIT effect is asymptotic ($b\asymp\sqrt N$ vs toy $b\le240\ll\sqrt N$
with $\Delta=1000$), so this comparison is inconclusive by design and labelled
as such. $W_{\rm lb}=1/E_{\rm unif}\approx1.5$–$3.1\times10^5\gg{\rm thr}_{\rm toy}=300$:
toy crossover (literal (iv) infeasible at this $N$), as in R3/R4 toys.

### 7.2 Analytic scaling (`results/analytic_scaling.json`)

Log$_{10}$ arithmetic, $C=1$, $A=\lambda^3$, parameters of §3.1
($W_{\rm bd}=128NA^{-4}$ crude bound of §3.4; $\rho_{\rm nat,dom}\asymp bA^{-4}$
the $(N/2)S_1^2$ term; $\rho_{Kr,lb}=A^2kb^2/n$):

| $\lambda$ | $\log_{10}A$ | $\log_{10}(W_{\rm bd}/{\rm thr})$ | $\log_{10}\rho_{\rm nat,dom}$ | $\log_{10}\rho_{Kr,lb}$ | window margins (dex) |
|---|---|---|---|---|---|
| $10^3$ | 9 | $-15.0$ | $154.0$ | $21.6$ | $+20.7$ / $+16.7$ |
| $10^4$ | 12 | $-21.0$ | $2087.3$ | $28.8$ | $+26.7$ / $+22.6$ |
| $10^5$ | 15 | $-27.0$ | $21609.6$ | $36.0$ | $+32.8$ / $+28.6$ |

$\lambda=100$ is crossover ($bA^{-4}<1$: the $N S_1^2$ term has not yet overtaken
the $Kr$ term; $\log_{10}\rho_{Kr,lb}=14.4$ still $>0$ in the script output).
$D_{\rm unif}\ge cA^{4/5}$: $\log_{10}A^{4/5}=7.2,9.6,12.0$ at the three rows.
These are exponent checks only; the proof is §3–§5.

## 8. Relation to ML3-min and what remains

- Theorem M (R4) is unaffected: it is a true implication *given* a tight cover.
  This track shows the cover cannot be extracted from statics (i)–(v) alone,
  at any loss $\Lambda>1$ that would still close retention (§6).
- The R4 §6 mixed family ($k$ APs + **one** interval) remains tight-covered
  ($r=1$); iterating it to $b\asymp\sqrt N$ blocks at length $A^2$ destroys
  tightness for every cover, while (i)–(v) survive because the $W$ bound uses
  block–block cross pairs ($V=2Lb^2$) and $D_{\rm low}$ uses the AP backbone
  ($D_{\rm unif}$), neither of which sees the cover cost $(r+1)\cdot Kr$.
- Remaining routes to ML3-min: (a) chain-history/residue tracking with
  simultaneous moduli (R4 §6.4 failing step: joint classes are singletons;
  pairwise tracking does not determine the next joint step); (b) a capacity
  theorem for targets with **no** tight mixed cover, using $D_{\rm low}$ or
  $W$ of the predecessor, not just $|X|\ge2n$; (c) reachability invariants of
  $F_{t_R}$ beyond (i)–(v) (e.g. per-layer residue profiles transported with
  $A^{t_R}=\exp(O((\log\lambda)^2))$ loss per modulus — §3 blocks are at
  random offsets, which a cheap chain may be unable to produce; proving that
  is exactly the missing ingredient, now isolated).

## Final verdict

> **ML3-mix-extract is REFUTED as stated** (tight $\star$), by the
> $k$-AP + $b\asymp\sqrt N/A^3$ random short-block family (§3), modulo quoted
> PNT and Bernstein only. **Loss variants:** $\Lambda>1$ insufficient for
> retention via Theorem M (§6.1, sharp); $\Lambda=A^e$ ($e$ small) refuted for
> the family (§6.3); $\Lambda\gtrsim A$ trivial (singletons) and vacuous.
> **ML3-min remains OPEN** for reachable chains; the static extraction route
> is closed at every loss.

## Appendix: evidence and reproduction

- This file: `MIXEXTRACT.md`.
- Scripts: `scripts/mixcover.py` (exact cover $\rho$ via `Fraction`, FFT energy,
  greedy searches), `scripts/run_toy.py`, `scripts/analytic_scaling.py`,
  `scripts/summarize_toy.py`.
- Results: `results/toy.json`, `results/summary_toy.txt`,
  `results/analytic_scaling.json`.
- Records: `records/2026-12-15-round5-mixextract-01.md` (refutation proof),
  `-02.md` (loss variants), `-03.md` (numerics). SHA-256 in `SHA256SUMS.txt`
  (regenerate with `Get-FileHash` over the folder).
- Reproduce (from this folder): `python scripts/run_toy.py`;
  `python scripts/analytic_scaling.py`; `python scripts/summarize_toy.py`.
  Versions: Python 3.11.9, NumPy 2.4.6. Seeds: toy offsets 20261215
  (`numpy.random.default_rng`); all other constructions deterministic.
- Retention: scripts + JSON are the evidence for §7; §3–§6 are paper proofs
  in this file (JSON is supporting scaling evidence only, labelled [Toy]).
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round5-mixextract-01 | round5-mixextract | ML3-mix-extract tight mixed cover? | refuted (k-AP + sqrt(N) random blocks family); loss variants insufficient/trivial | MIXEXTRACT.md | ML3-min via reachability / stronger capacity`.
