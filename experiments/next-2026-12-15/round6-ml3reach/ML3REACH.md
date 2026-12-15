# Round 6 Track R6-A (2026-12-15): ML3-min via reachability — simultaneous multi-modulus capacity with chain history

- **Track / scope:** `experiments/next-2026-12-15/round6-ml3reach/` only.
  Paper mathematics + light Python numerics. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`, `CURRENT_STATUS.md`;
  `experiments/next-2026-12-15/STATUS.md` (Rounds 4–5 addenda);
  `round5-mixextract/MIXEXTRACT.md` (static refutation of ML3-mix-extract:
  $k=\lceil A^{2/5}\rceil$ prime APs $+$ $b=\lfloor\sqrt N/A^3\rfloor$ random
  length-$L\asymp A^2$ blocks; $W\le128NA^{-4}\ll{\rm thr}$,
  $D_{\rm low}\ge A^{4/5}/150000\to\infty$);
  `round4-multimodulus/MULTIMODULUS.md` (Theorem M heavy/spread for
  AP/mixed-covered targets; union-$W$ $W\le(\sum W_i^{1/3})^3$ upper bound,
  interleaved APs $W=\Theta(k^2n)$; §5 family one-step unreachable);
  `round2-ml3/ML3.md` (ML3-min equivalence, Cap-PR, metric package (i)–(v));
  `round4-top/TOP.md` §6 (Theorem M does not imply TOP-log; dyadic laminar
  moduli escape coprime transversality — the prompt's "TOPLOG §6" is this
  section; `round5-toplog/TOPLOG.md` §6 is the conditional G1$''$ accounting).
- **Labels:** [Proved here] complete paper argument. [Quoted] named
  standard/sibling input (PNT prime intervals; Bernstein for Bernoulli sums,
  as in MIXEXTRACT). [Numerical-exact] integer-exact / CP-SAT OPTIMAL finite
  computation. [Toy] finite analogue with free $A_{\rm cap}$, **not** literal
  $A=C\lambda^3$ at toy $N$. [Proof outline] argument complete modulo the
  named routine constant-tracking / adaptation step. [Open] named step not proved.

## Verdict summary

| Object | Verdict |
|---|---|
| Pullback residue invariant (RP) for reachable $F_t$ | **[Proved here §1]** For every modulus $m$ and residue $\rho$, $y_t(\rho)+1\ge N/[m\prod_{i<t}(2a_i+1)]$, hence $\min_\rho y_t(\rho)\ge N/[m(2A+1)^{t_R}]-1$ along a cheap chain. Per-modulus closed recurrence (classes mod $2m$ merge mod $m$); simultaneous over all $m$ at loss $(2A+1)^{t_R}=\exp(O((\log\lambda)^2))$ per modulus. Numerics: exact-$\alpha$ toy chain, 335/335 per-class checks, 151/151 iterated checks, 0 violations (§5). |
| MIXEXTRACT (R5) family: one-step reachable? | **No — one-step unreachable from every $X$, $|X|\ge2n$** [Proved here §2.2 via new crude mode of Thm M$^+$]. The original mixed Thm M (gap mode) is insufficient ($\rho_{\rm gap}\asymp\sqrt N/A^7$), but crude mode ($\rho_{\rm crude}\to0$ for the natural cover) gives $\alpha>A$. Hence it does not refute ML3-min, and static ★-failure $\not\Rightarrow$ reachable. |
| Thm M$^+$ (two-mode mixed capacity) | **[Proved here §2.1]** $\alpha>A$ for all $|X|\ge2n$ if $\min(\rho_{\rm gap},\rho_{\rm crude})<1$ for some mixed cover. Crude mode: whole pool, interval degree $\le J_{\rm tot}$ (no $(r+1)$ loss). |
| Generalized periodic Thm M$^{\rm per}$ (multi-class moduli) | **[Proved here §2.3, odd moduli]** Targets covered by periodic sets $C_i=\{x\bmod m_i\in A_i\}$, $m_i$ pairwise coprime odd: thresholds $B_i^*$ with $|A_j|$-weighted joint classes; condition $\sum_i|A_i|B_i^*$ small. Corollaries: dyadic periodic blocks alone (§2.4, even-modulus factor 2) and AP+periodic-prime-blocks family $F^{\rm pd}$ (§2.5) are one-step unreachable, although $F^{\rm pd}$ defeats every *mixed* ★★ cover. |
| Dyadic periodic blocks / Cantor digit set as $F_{t_R}$ | **Excluded** [Proved here §§1.6, 3.1–3.2]. Periodic blocks fail (RP) at $m=P$ and single-modulus Thm M$^{\rm per}$. Cantor digit sets with restrictions at all scales fail the size window (iii) (density $\le N^{-c}\ll A^{-8}$) and fail (RP) at $m=4$; restrictions at only $O(\log\log N)$ scales reduce to interval covers (gap mode). |
| Laminar (multi-scale dyadic) moduli in Thm M proof | **Proof technique breaks** [Proved here §3.3]: ${\rm lcm}(2^{j_1},2^{j_2})=2^{\max}$; heavy-class residual bound via a second dyadic scale is $\ge|H|/A$ whenever $|A_j|\ge1$ in the relevant range, so the guaranteed Turán bound is vacuous. This is an escape of the *argument*, not a construction of a reachable target. |
| Two-level hierarchical family $F^{\rm 2lvl}$ (APs $+$ one random fine block per coarse slot) | **(i)–(v) $+$ (RP) hold** [Proved here §3.4, modulo quoted PNT/Bernstein]; **every mixed cover fails ★★** ($\min(\rho_{\rm gap},\rho_{\rm crude})\ge1$ or $|U|\ge2n$) [Proof outline §3.4 via AP-HIT2, adapted from MIXEXTRACT §5]. No generalized periodic cover found; coarse periodic superset has $|U|\asymp N/A^3\gg2n$. No cheap predecessor $X$ constructed; $\alpha$ upper-bound attempt fails at the named degree inequality (§3.4, §4.3). |
| ML3-min | **OPEN at the exact step ML3-reach-extract / HCap (§4).** (RP) $+$ (i)–(v) does not by itself contradict $W\le{\rm thr}$ (AP union with $k\ge2$ satisfies (RP)$+$(i)–(v), §1.4). ML3-min is equivalent (modulo low-$D$ + §2) to extraction of a generalized two-mode cover from (RP)$+$(i)–(v), or to a direct hierarchical capacity proof. Neither is proved; no reachable counterexample family exists in the tested classes. |

Nothing here improves the unrestricted 1/13 bound. No completed cheap chain
is constructed (terminal cost unpaid, as throughout the programme).

---

## 0. Notation and the exact question

Chain $F_0=[N]$, $F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$,
$n_i=|F_i|$, $N=n_0$, $\lambda=\log(2N)$, $A=C\lambda^3$ ($C>0$ fixed),
$a_i=\alpha(G(F_i,F_{i+1}))$, ratios $n_i/4\le n_{i+1}\le n_i/2$ where stated,
$t_R=\lceil4\log_2(2A)\rceil$, ${\rm thr}=N/(8A^2)$.
$16A^4\le2^{t_R}<32A^4$, $256A^8\le4^{t_R}<1024A^8$ [ML3 §0].
$W(F)=1/\min_pE(p)$, $D_{\rm low}(F)=\min\{D(p):p\text{ minimises }E\}$
[ML3 §0/Track4]; $W\ge\max\{n,n^2/R(F),D_{\rm low}^2\}$ and
$D_{\rm low}\ge D_{\rm unif}$ [ML3 S1].
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$.
Turán/Caro–Wei: $\alpha(G)\ge|V|/(\bar d+1)$ [MULTIMODULUS §0].

**ML3-min** [ML3 §1.1]: for a fixed absolute $D_0\ge1$, every $F_0=[N]$ chain
as above reaching $F_{t_R}$ with $D_{\rm low}(F_{t_R})>D_0$ satisfies
$W(F_{t_R})>{\rm thr}$. ML3-min $\iff$ retention (R) modulo the low-$D$
theorem ($D_{\rm low}\le D_0\Rightarrow W\ge5N/16>{\rm thr}$) [ML3 §1.2].

**Metric package (i)–(v)** for $F\subseteq[1,N]$, $n=|F|$ [ML3-EXTRACT §1]:
(i) ${\rm span}(F)\ge N-2(A+1)^{t_R}$; (ii) ${\rm maxgap}(F)\le(A+1)^{t_R}$;
(iii) $N4^{-t_R}\le n\le N2^{-t_R}$; (iv) $W(F)\le{\rm thr}$;
(v) $D_{\rm low}(F)>D_0$.
Net lemma gives (i),(ii) for reachable $F_{t_R}$ [ML3 §2.1].
Cap-PR [ML3 §3]: for $s\ge1$, $Y_\rho=\#\{y\in Y:y\equiv\rho(s)\}$,
$C_{\rho,\varepsilon}=\{x\in X:x\equiv\rho+\varepsilon s\ (2s)\}$,
$\deg_{G[C_{\rho,\varepsilon}]}(x)\le Y_\rho$ and
$|X|\le B_s(Y,A^*)=\sum_\rho2\min(N/(2s)+1,A^*(Y_\rho+1))$ for
$A^*\ge\alpha(G(X,Y))$. In particular the per-class bound
$|C_{\rho,\varepsilon}|\le A^*(Y_\rho+1)$ (Turán inside the class).

**Question (R6-A).** Static extraction from (i)–(v) is refuted
(MIXEXTRACT: ★ fails for every mixed cover). Does *reachability* — $F_{t_R}$
obtained from $[N]$ by $t_R$ cheap steps — save ML3-min? I.e. prove ML3-min
using chain history (simultaneous multi-modulus capacity with history), or
exhibit a reachable family with $W\le{\rm thr}$, $D_{\rm low}>D_0$ at $t_R$.

Throughout "large $N/A$" means $A$ large enough for the finitely many
polynomial-in-$A$ inequalities used and $N$ large enough that
$\sqrt N\gg{\rm poly}(A)$, $(2A+1)^{t_R}\ll N$ (i.e. $\lambda\gg(\log\lambda)^2$,
true eventually since $t_R\log(2A)=O((\log\lambda)^2)$ and $\log N\asymp\lambda$);
both hold eventually for $A=C\lambda^3$.

## 1. Reachability constraints: residue evolution and the pullback invariant (RP)

### 1.1 Residue-class evolution mod $m$ [Proved here]

Fix a modulus $m\ge1$ and a chain step $X=F_i\to Y=F_{i+1}$,
$a_i=\alpha(G(X,Y))$. Write $y_i(\rho)=|F_i\cap(\rho\bmod m)|$,
$\rho\in\mathbb Z/m\mathbb Z$.

**Splitting/merging.** Points of $X$ in one class $C_r$ mod $2m$
($r\bmod m=\rho$) have same-parity pairs with integer midpoints
$\equiv\rho\pmod m$ (if $x=r+2mu$, $x'=r+2mu'$ then
$(x+x')/2=r+m(u+u')\equiv r\pmod m$). Cap-PR degree bound: for $x\in C_r$,
distinct neighbours in $C_r$ give distinct midpoints in $Y_\rho$, so
$\deg\le y_{i+1}(\rho)$. Hence, with Turán inside $C_r$,

$$|F_i\cap C_r|\ \le\ a_i\bigl(y_{i+1}(\rho)+1\bigr),
\qquad \rho\equiv r\pmod m. \tag{1.1}$$

Summing the two lifts $\varepsilon\in\{0,1\}$ above $\rho$:

$$y_i(\rho)\ \le\ 2a_i\bigl(y_{i+1}(\rho)+1\bigr)\qquad\text{for every }m,\rho,i.
\tag{1.2}$$

*Forward picture.* $F_0=[N]$ is full: $y_0(\rho)\in\{\lfloor N/m\rfloor,
\lceil N/m\rceil\}$. ${\rm Mid}^{\rm dist}([N])=[2,N-1]$ (integers; endpoints
need diagonal pairs), so $F_1$ is an *arbitrary* subset of $[2,N-1]$ as a set —
one step imposes no residue restriction beyond the $\alpha$-cost of the step
itself (Cap-PR at $i=0$). After $i$ steps the constraints accumulate exactly
through (1.2): residue counts mod $m$ at layer $i$ are bounded *above* by
counts at layer $i+1$ (same $\rho$). The recurrence is closed per modulus:
no joint distribution over other moduli enters (1.1)–(1.2), because
midpoints of a mod-$2m$ class are controlled mod $m$ alone. This corrects
the suggestion in MULTIMODULUS §6.4 that pairwise tracking "does not
determine the next step": it does not determine *equalities* of joint counts,
but the *inequalities* (1.2) are closed per modulus, and they iterate (§1.2).
What joint tracking cannot do is replace the simultaneous degree-sum in
Theorem M (§2) — see §4.4.

### 1.2 Iterated pullback (RP) [Proved here]

**Theorem (RP).** *Let $F_0=[N],F_1,\dots,F_t$ be any chain with
$F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$ (no ratio hypothesis needed) and
$a_i=\alpha(G(F_i,F_{i+1}))$. For every $m\ge1$, $\rho\in\mathbb Z/m\mathbb Z$,
$$y_t(\rho)+1\ \ge\ \frac{y_0(\rho)+1}{\prod_{i<t}(2a_i+1)}
\ \ge\ \frac{N}{m\prod_{i<t}(2a_i+1)}.$$*
*In particular if $a_i\le A$ for $i<t_R$ and $t=t_R$,
$\min_\rho y_{t_R}(\rho)\ge N/[m(2A+1)^{t_R}]-1$.*

*Proof.* Put $z_i=y_i(\rho)+1$. By (1.2),
$z_i\le2a_iz_{i+1}+1\le(2a_i+1)z_{i+1}$ ($z_{i+1}\ge1$). Iterate.
$y_0(\rho)\ge N/m-1$ gives $z_0\ge N/m$ (also valid if $m>N$: $z_0\ge1>N/m$). ∎

**Corollaries.**
(a) *Empty-residue exclusion:* if $m<N/\prod(2a_i+1)$ then every residue
mod $m$ at $F_t$ is nonempty; quantitatively
$\sum_{\rho\in\mathcal E}y_t(\rho)\ge|\mathcal E|\,(N/[m\prod(2a_i+1)]-1)$
for any $\mathcal E$ of residues.
(b) *Layer-$t'$ form:* the same holds at every $t'\le t_R$ with product over
$i<t'$ (loss $(2A+1)^{t'}$, smaller for smaller $t'$).
(c) *Span/maxgap are the interval analogues:* (i),(ii) are the same pullback
with intervals in place of residue classes [ML3 (2.1)–(2.2)]; (RP) is the
residue analogue, simultaneous over all $m$ at the same loss
$\exp(O((\log\lambda)^2))$.

**Direction warning (used in §4.4).** (1.2) bounds predecessor counts *above*
by target counts. Target *concentration* (large $y_{i+1}(\rho)$) permits but
does not force predecessor concentration; target *spread* (small
$y_{i+1}(\rho)$) forces predecessor spread. Iterating from the full $F_0$
gives target spread (RP). A "heavy class pulls back to a heavy class"
argument in the forward direction is therefore the wrong direction; the
correct backward statement is spread-propagation, and its conclusion is (RP).

### 1.3 What (RP) does not give

No upper bound on $y_t(\rho)$ (one residue may contain almost all of $F_t$
provided all others meet the minimum); no closeness to equidistribution
(minimum is weaker than average $n_t/m$ by factor
$\approx(2A+1)^{t_R}/(N/n_t)$); no information at moduli
$m\ge N/\prod(2a_i+1)$ (required minimum $\le0$). In particular joint
residues mod $\prod p_i$ for the AP families below are vacuous
($\prod p_i\gg N$), which is why Theorem M (§2) must couple moduli inside a
degree bound rather than via one product modulus.

### 1.4 AP unions with $k\ge2$ satisfy (RP) [Proved here]

Let $F=\bigcup_{i=1}^k{\rm AP}_i$, ${\rm AP}_i=\{x\in[1,N]:x\equiv1\ (p_i)\}$,
$p_i$ distinct primes $\asymp X_0$ as in the $k$-AP family
($k=\lceil A^{2/5}\rceil$, $X_0=\lceil kA^6\rceil$), $k\ge2$.
Fix $m,\rho$. If some $p_i\nmid m$, ${\rm AP}_i$ alone contributes
$\#\{x\le N:x\equiv1\ (p_i),x\equiv\rho\ (m)\}\in[N/(mp_i)-1,N/(mp_i)+1]$
(CRT, $\gcd(p_i,m)=1$; the $-1$ is the usual interval-count error, and the
count is $\ge0$). The (RP) requirement is $N/[m(2A+1)^{t_R}]-1$.
If $N/(mp_i)\ge1$ it suffices that $(2A+1)^{t_R}\ge p_i$, true for large $A$
($t_R\ge7$ eventually and $(2A)^7\gg2X_0\asymp A^{32/5}$).
If $N/(mp_i)<1$ then $m>N/p_i\ge N/(2A+1)^{t_R}$, so the requirement is
$<0$ and trivial. If every $p_i\mid m$ then $m\ge\prod p_i$ (distinct primes),
and $\log\prod p_i\ge k\log X_0\asymp A^{2/5}\log A\gg\lambda=\log(2N)$ for
large $\lambda$ ($A^{2/5}\asymp\lambda^{6/5}$), so $m\gg N/(2A+1)^{t_R}$ and
the requirement is again $<0$. Hence $F$ satisfies (RP) at $t_R$ (with the
same proof for the MIXEXTRACT and two-level families: adding blocks only
adds points; §3.4).

*Consequence.* (RP) $+$ (i)–(v) is **not** contradictory: the $k$-AP family
satisfies all of them (§1.4 $+$ MULTIMODULUS §1 recheck) yet is one-step
unreachable by Theorem M. Any proof of ML3-min must therefore use more than
per-modulus minima — the simultaneous degree coupling of §2, applied to an
extracted component structure. This is the precise sense in which the naive
"layer-by-layer heavy pullback" (§4.4) cannot close.

### 1.5 Numerical check [Numerical-exact, `scripts/pullback_check.py`]

Toy chain $N=240$ ($240\to80\to27$, random thinning into midpoint pools,
seed 20261215): exact $\alpha_0=27$, $\alpha_1=32$ (CP-SAT OPTIMAL).
Per-class bound (1.1) checked for $m\in\{2,3,4,5,8,16,17,32\}$, all classes:
335 checks, 0 violations (worst ratio $|C|/[a_i(Y_\rho+1)]=0.099$).
Iterated form checked for $m$ up to 64: 151 checks, 0 violations.
Toy caveat: at $N=240$ the bound is far from tight (worst ratio $\ll1$);
this verifies the mechanism and the exact-$\alpha$ input requirement
(an $\alpha_{\rm lb}$ in place of $\alpha_i$ would not justify (1.1)).

## 2. One-step capacity: Thm M$^+$ and generalized periodic Thm M$^{\rm per}$

### 2.1 Thm M$^+$ (two-mode mixed capacity) [Proved here]

Mixed cover as in MIXEXTRACT §1.2: AP classes ${\rm AP}_i$ mod $m_i$,
$i=1,\dots,K$, $m_i$ pairwise coprime odd $\ge3$, residues $a_i$; disjoint
intervals $J_1,\dots,J_r$; $F\subseteq U=(\bigcup_i{\rm AP}_i)\cup(\bigcup_jJ_j)$;
$J_{\rm tot}=\sum|J_j|$; $S_1=\sum1/m_i$, $S_2=\sum1/m_i^2$;
$B_i^*=A(1+\sum_{j\ne i}(N/(2m_im_j)+1))$,
$B_i^{\rm mix}=B_i^*+A\sum_j(|J_j|/m_i+1)$, so
$\sum_iB_i^{\rm mix}=A[K^2+\frac N2(S_1^2-S_2)+J_{\rm tot}S_1+Kr]$ [MIXEXTRACT (1.1)].
Define, for $|U|<2n$,
$$\rho_{\rm gap}=\frac{A(\sum_iB_i^{\rm mix}+1)(r+1)}{2n-|U|},
\qquad
\rho_{\rm crude}=\frac{A(\sum_iB_i^{\rm mix}+J_{\rm tot}+1)}{2n-|U|}.$$

**Theorem M$^+$.** *If for some $X\subseteq[1,N]$ with $|X|\ge2n$ a mixed
cover as above satisfies $\min(\rho_{\rm gap},\rho_{\rm crude})<1$, then
$\alpha(G(X,F))>A$ for every $F\subseteq U$.*

*Proof.* Heavy case (as MULTIMODULUS §3.3): if some non-self class
$H=X\cap C_r$ mod $2m_i$ has $|H|>B_i^{\rm mix}$, then inside $H$ there are
no ${\rm AP}_i$-edges (midpoints $\equiv r\not\equiv a_i\ (m_i)$), edges via
${\rm AP}_j$, $j\ne i$, lie in joint classes mod $2m_im_j$ of size
$\le N/(2m_im_j)+1$, and edges via $J_j$ lie in
$H\cap(2J_j-x)$, an interval of length $2|J_j|$ meeting one mod-$2m_i$ class
in $\le|J_j|/m_i+1$ points. Total degree in $H$ is $\le B_i^{\rm mix}/A-1$;
Turán gives $\alpha\ge|H|/(B_i^{\rm mix}/A)>A$.
Spread case: every non-self class mod $2m_i$ (all $i$) has occupancy
$\le B_i^{\rm mix}$. Pool $P_0=X\setminus U$, $|P_0|\ge2n-|U|$.
For $x\in P_0$, $x$ is non-self for every $i$ (self classes lie in $U$), its
${\rm AP}_i$-partner class is non-self with occupancy $\le B_i^{\rm mix}$,
so $\deg_{{\rm AP}_i}^{P_0}(x)\le B_i^{\rm mix}$.
*Gap mode:* restrict to the largest gap $P_1$ of $\bigcup J_j$ meeting
$P_0$ ($|P_1|\ge|P_0|/(r+1)$); inside a gap all midpoints lie in the gap,
hence $\notin\bigcup J_j$ — zero interval edges. Turán:
$\alpha\ge|P_1|/(\sum B_i^{\rm mix}+1)>A$ iff $\rho_{\rm gap}<1$.
($K=0$ included: $P_1$ is independent.)
*Crude mode (new):* keep the whole pool $P_0$. Edges via intervals:
for fixed $x$ and interval $J_j$, neighbours $x'$ satisfy
$(x+x')/2\in J_j$, i.e. $x'\mapsto(x+x')/2$ is injective into $J_j$, so at
most $|J_j|$ neighbours via $J_j$; total $\le J_{\rm tot}$.
Hence $\deg^{P_0}(x)\le\sum_iB_i^{\rm mix}+J_{\rm tot}$ for all $x\in P_0$,
and Turán gives $\alpha\ge|P_0|/(\sum_iB_i^{\rm mix}+J_{\rm tot}+1)>A$
iff $\rho_{\rm crude}<1$. ∎

*Remark.* Gap mode is optimal when one interval is long ($r=1$, $J_{\rm tot}$
large); crude mode is optimal when intervals are short in total
($J_{\rm tot}\ll n/A$) but numerous ($r$ huge). MIXEXTRACT §6.1 shows
$\Lambda>1$ loss is insufficient *for the gap-mode proof*; crude mode is a
different proof, not a loss variant of it.

### 2.2 Corollary: the MIXEXTRACT family is one-step unreachable [Proved here]

Natural cover of the MIXEXTRACT family $F$ (§3.1 there: $k$ APs,
$b$ blocks length $L=\lceil A^2\rceil$, $b=\lfloor\sqrt N A^{-3}\rfloor$):
$K=k$, $r=b$, $J_{\rm tot}=n_B\le2\sqrt N/A$, $S_1\in[1/(4A^6),1/A^6]$,
$U=F$, $|U|=n$, denominator $2n-|U|=n\asymp N/A^6$.
With $\sum B_i^{\rm mix}=A[K^2+\frac N2(S_1^2-S_2)+J_{\rm tot}S_1+Kb]$:
$$\frac{A\sum B_i^{\rm mix}}{n}\ \asymp\
\underbrace{A^2k^2/n}_{\asymp A^{44/5}/N\to0}
+\underbrace{A^2N S_1^2/(2n)}_{\asymp A^{-4}}
+\underbrace{A^2J_{\rm tot}S_1/n}_{\asymp A/\sqrt N}
+\underbrace{A^2kb/n}_{\asymp A^{27/5}/\sqrt N},
\qquad \frac{AJ_{\rm tot}}{n}\asymp\frac{A^6}{\sqrt N}\to0$$
($\sqrt N=e^{\lambda/2}\gg A^6=\lambda^{18}$). Hence
$\rho_{\rm crude}({\rm natural})\to0<1$ for large $N/A$, and by Thm M$^+$
$\alpha(G(X,F))>A$ for **every** $X\subseteq[1,N]$ with $|X|\ge2n$.
In particular no cheap chain reaches $F$ at $t_R$ (the last step alone is
impossible). The same applies *a fortiori* to the pure $k$-AP family
($r=0$, $\rho_{\rm gap}=\rho_{\rm crude}$, MULTIMODULUS §3.2).

*Correction to the R6 prompt premise.* "Thm M already shows one-step
unreachability" is verbatim true for the pure AP family. For the R5 family
with blocks, the *stated* mixed Thm M (gap mode) does not show it
($\rho_{\rm nat,gap}\asymp\sqrt N/A^7$); crude mode does. The static
refutation of ★ is therefore consistent with one-step unreachability: ★
was sufficient, not necessary.

### 2.3 Generalized periodic Thm M$^{\rm per}$ [Proved here, odd moduli]

Let $m_1,\dots,m_s$ be pairwise coprime odd integers $\ge3$,
$A_i\subseteq\mathbb Z/m_i$ nonempty, $C_i=\{x\in[1,N]:x\bmod m_i\in A_i\}$,
$\delta_i=|A_i|/m_i$, $U=\bigcup_iC_i$, and $Y\subseteq U$ (intervals may be
added as in §2.1; stated here without intervals for clarity).
For $x$ with residue $r$ mod $2m_i$, neighbours via $C_i$ lie in the
$|A_i|$ partner classes mod $2m_i$ defined by
$r^*\equiv2a-r\ (m_i)$, $r^*\equiv r\ (2)$, $a\in A_i$ (unique by CRT,
$m_i$ odd). A class $r$ mod $2m_i$ is *self* if $r\bmod m_i\in A_i$; self
classes lie in $C_i\subseteq U$. Inside a non-self class $H$ mod $2m_i$,
midpoint residues mod $m_i$ equal $r\notin A_i$: no $C_i$-edges.
Neighbours via $C_j$ ($j\ne i$) inside $H$ lie in $|A_j|$ joint classes
mod $2m_im_j$ (CRT, coprime odd), each of size $\le N/(2m_im_j)+1$ in $[1,N]$.
Set
$$B_i^*=A\Bigl(1+\sum_{j\ne i}|A_j|\Bigl(\frac{N}{2m_im_j}+1\Bigr)\Bigr).$$

**Theorem M$^{\rm per}$.** *If $|X|-|U|>A(\sum_i|A_i|B_i^*+1)$ then
$\alpha(G(X,Y))>A$ for every $Y\subseteq U$.*

*Proof.* Heavy: non-self $H$ mod $2m_i$ with $|H|>B_i^*$ has max degree
$\le B_i^*/A-1$ inside $H$ (no $C_i$-edges; $C_j$-degrees as above), Turán
concludes. Spread: pool $P=X\setminus U$; for $x\in P$, $x$ is non-self for
every $i$, partner classes for $C_i$ that lie in $U$ contribute $0$ to
$P$-degree, the others are non-self with occupancy $\le B_i^*$, at most
$|A_i|$ of them: $\deg^P(x)\le\sum_i|A_i|B_i^*$. Turán concludes. ∎

*Even modulus remark.* If some $m_i$ is even (and coprime to the odd others),
partner classes mod $2m_i$ per $a\in A_i$ are the two lifts of
$2a-r\bmod m_i$ (both have the correct parity); replace $|A_i|$ by
$2|A_i|$ for that $i$ in the spread sum. Heavy vanishing is unchanged
(midpoint $=r+m_i(u+u')\equiv r\ (m_i)$ as integers). Used in §2.4.

### 2.4 Corollary: dyadic periodic blocks alone are one-step unreachable [Proved here]

$F=D=\{x:x\bmod P\in B\}$, $P=2^j$, $|B|=L<P$, $n\asymp NL/P$, in the window
(iii) (e.g. $P\asymp A^8$, $L\asymp A^2$, density $A^{-6}$).
Single component in M$^{\rm per}$ (even remark): $B^*=A$, spread degree
$\le2LA$, condition $n>A(2LA+1)\iff N/P\gtrsim2A^2$, true since
$N/P\asymp N/A^8\gg A^2$. Hence $\alpha(G(X,D))>A$ for all $|X|\ge2n$.
(Also fails (RP) at $m=P$, §1: residues outside $B$ are empty but required
$>0$ when $P<N/(2A+1)^{t_R}$.) Gap mode with interval cover also works when
$L>A$ ($\alpha\ge n/(b+1)\asymp L$). Dyadic periodic blocks do not evade
capacity. Toy check (§5): dyadic256 blocks alone have $D_{\rm unif}=2.25$
(small — (v) fails at toy scale too) and residue zeros $240/256$ mod 256.

### 2.5 AP $+$ periodic prime blocks $F^{\rm pd}$: defeats ★★ mixed, covered by M$^{\rm per}$

*Construction.* $k,X_0,p_i,{\rm AP}_i$ as §1.4. Let $P$ be a prime
$\asymp A^{11}$ ($P\ne p_i$), $L_1=\lceil A^{9/2}\rceil$,
$D=\{x\in[1,N]:x\bmod P\in[0,L_1)\}$, $\delta_D=L_1/P\asymp A^{-13/2}$,
$F^{\rm pd}=F_{\rm AP}\cup D$. Then $|D|\asymp NA^{-13/2}$,
$\varepsilon:=|D|/n\asymp A^{-1/2}\gg1/A$.

*(i)–(v) hold* [Proof outline — selected-pairs and uniform-energy bounds as
in MIXEXTRACT §§3.3–3.5, with $D$ as one component]:
(i),(ii) from ${\rm AP}_1$; (iii) $n\in[N/(8A^6),3N/A^6]$ (AP dominates);
(iv) $E(p)\ge\sum_i\alpha_i^4e_i^*+\beta^4e_D^*$ (selected self-pairs,
MIXEXTRACT Lemma 3.3 argument) with $e_i^*\ge p_i/(4N)$,
$e_D^*\ge1/|D+D|$, $|D+D|\le4N\delta_D+O(N/P)\asymp N/A^{13/2}$, so
$W\le(U^{1/3}+V_D^{1/3})^3\le4(U+V_D)\ll{\rm thr}$ with
$U\lesssim NA^{-26/5}$, $V_D\lesssim NA^{-13/2}$;
(v) $E_{\rm unif}(F^{\rm pd})\le C A^{26/5}/N$: AP part
$\le1024/(k^2n_{\rm AP})+32/N$ [MULTIMODULUS Thm U2]; cross term
$\|q_{iD}\|_\infty\le C/N$ (per block residue $c$, $a$ lies in one class
mod $p_iP$: $r_{iD}(s)\le L_1(N/(p_iP)+1)=|D|/p_i+L_1$, divide by
$|C_i'||D|\asymp (N/p_i)|D|$), contribution $\varepsilon^2/N\ll A^{26/5}/N$;
$D$-term $\varepsilon^4E_{\rm unif}(D)\le\varepsilon^4/|D|\asymp A^{9/2}/N$.
Hence $D_{\rm low}\ge D_{\rm unif}\ge cA^{4/5}\to\infty$.

*Mixed ★★ fails for the natural cover:* $r=N/P\asymp N/A^{11}$ intervals,
$J_{\rm tot}=|D|$: $\rho_{\rm crude}\ge AJ_{\rm tot}/n\asymp A^{1/2}\to\infty$,
$\rho_{\rm gap}$ larger by the $(r+1)Kr$ terms. [Every mixed cover fails ★★:
same dichotomy as §3.4 — backbone lemma (S1$<A^{-4}$ via Bonferroni,
$K\ge k$), interval-majority case via $J_{\rm tot}\ge|D|/4\gg n/A$ (crude) /
$r\ge b/4$ (gap), AP-majority case via deterministic CRT hits
$H(m,a)\le|D|/m+L_1$ for $\gcd(m,P)=1$ (sum $\le|D|S_1+KL_1\ll|D|/4$) and
$H\le b+1$ for the at most one class with $P\mid m$. Proof outline.]

*But M$^{\rm per}$ applies:* components ${\rm AP}_i$ ($|A_i|=1$) and $D$
(modulus $P$, $|A_P|=L_1$), pairwise coprime.
$\sum_iB_i^*\lesssim N/A^{11}$ (dominant $AN S_1^2/2$ term),
$|A_P|B_P^*\asymp A L_1[(N/(2P))S_1+k]\asymp N/A^{23/2}+{\rm poly}(A)$,
so $A(\sum|A_i|B_i^*+1)\asymp N/A^{10}\ll n\asymp N/A^6$:
$\alpha(G(X,F^{\rm pd}))>A$ for all $|X|\ge2n$ by M$^{\rm per}$.
*Lesson:* mixed ★★ extraction is strictly weaker than generalized periodic
extraction. The two-level family (§3.4) is designed to defeat the periodic
mode as well, via $|U|$ for the coarse superset.

## 3. Dyadic targets: where they break, and the two-level candidate

### 3.1 Periodic dyadic blocks

§2.4. One-step unreachable (single-modulus M$^{\rm per}$) and not
chain-reachable ((RP) fails at $m=P$). Toy residues (§5) show the mechanism:
min $0$, $240$ zero classes mod 256, while mod 8 all classes are full
(block length $16\ge8$) — (RP) failure is at the period itself.

### 3.2 Cantor digit sets: size-window impossibility [Proved here]

Let $F\subseteq[0,B^s)$, $N=B^s$, defined digitwise in base $B$:
digit $j$ restricted to a set of density $\rho_j\le1$ (proportion of
$B$ digits allowed), independently per digit — the 1-D form of a
Cantor-like fractal (TOP §4.2 subcubes are the $d$-dimensional analogue).
Density of $F$ is $\prod_j\rho_j$. Window (iii) needs density
$\ge N4^{-t_R}/N\ge1/(1024A^8)=(\log N)^{-24+o(1)}$.
If $\rho_j\le1-1/B$ at every scale ($j=1,\dots,s$, $s=\lambda/\log B$),
density $\le(1-1/B)^s=N^{-\gamma_B}$, $\gamma_B=-\log_B(1-1/B)>0$,
$\ll(\log N)^{-24}$ for large $N$: **(iii) impossible**.
Hence at most $O(\log\log N)$ scales may be restricted
($\prod\rho_j\ge(\log N)^{-24}$ with each factor $\le1-1/B$ bounds the
number of restricted scales by $24\log\log N/\log(1/(1-1/B))=O(\log\log N)$).
With restrictions only at those scales, $F$ is a union of
$\le B^{O(\log\log N)}=(\log N)^{O(1)}$ intervals (the restricted digits
choose the interval, free digits fill it). Interval cover with
$r=(\log N)^{O(1)}$, $K=0$: gap mode in M$^+$ gives
$\alpha\ge|P|/(r+1)\ge n/(r+1)\gg A$ for any predecessor — one-step
unreachable. (RP) also fails at $m=B^j$ for restricted low digits
(empty residue classes, §1.6 pattern; toy Cantor $s=6$: mod-4 zeros $2/4$,
mod-64 zeros $56/64$, §5.) *Conclusion:* pure dyadic fractals either are
far below the $t_R$ window or collapse to interval/periodic cases already
handled. The $d$-dimensional TOP fractal escapes M$^{\rm per}$ in
$\mathbb Z^d$ (TOP §6.2) because tiles there are digitwise boxes with
*independent coordinates*; in the 1-D chain, encoding $\mathbb Z^d$ into
$\mathbb Z$ by superincreasing weights turns boxes into interval unions
in $\sigma$-space (TOP §6.2 item 3), i.e. the interval case above.

### 3.3 Laminar collapse lemma (dyadic break of Thm M proof) [Proved here]

Let components have moduli $m<M$, both powers of 2, residue sets
$A_m,A_M$ nonempty. Joint classes for the pair are mod
${\rm lcm}(2m,2M)=2M$, **not** mod $2mM$.
Heavy case at modulus $m$ (class $H$ mod $2m$, $|H|\le N/(2m)+1$):
neighbours via the $M$-component inside $H$ are bounded only by
$|A_M|(N/(2M)+1)\asymp\delta_MN/2$. The Turán guarantee inside $H$ is
$|H|/({\rm deg}+1)$ with ${\rm deg}\lesssim|A_M|N/(2M)$; since
$|H|\le N/(2m)+1$, this guarantee is $\le(1+o(1))/( \delta_M m)\cdot(\text{scale})$ —
precisely, guaranteeing $\alpha>A$ via this bound would require
$|H|>A\cdot|A_M|N/(2M)$, but $|H|\le N/(2m)+1$, so it requires
$|A_M|/(M)\cdot A\lesssim1/m$, i.e. $\delta_M\lesssim1/(Am)$.
For typical dyadic components ($\delta_M\asymp1/2$) this fails for every
$m\ge2$: **the heavy bound at the smaller modulus is vacuous**.
Heavy case at the largest modulus $M$: residual via the $m$-component is
$|A_m|(N/(2M)+1)$ per vertex (partner classes mod $2m$ cut $H$ in classes
mod $2M$), and $|H|\le N/(2M)+1$, so the guaranteed bound is
$\ge|H|/(|A_m|(N/(2M)))\approx1/|A_m|\le1$ at the position cap: again
vacuous whenever $|A_m|\ge1$ is comparable to $|H|$'s cap scale.
*Hence simultaneous coprime transversality ($N/(2m_im_j)$ joint classes)
has no dyadic analogue; nested moduli give only the coarsest/finest
class.* This is a statement about the proof technique (cf. TOP §6.2
items 1–2). §3.2 shows the targets that would exploit it fail (iii)/(RP)
or collapse to a single modulus (§2.4), where M$^{\rm per}$ applies with
$|A^*|$ = residues mod $2^{j_{\max}}$ and condition $2^{j_{\max}}\ll N/A^2$.

### 3.4 Two-level hierarchical family $F^{\rm 2lvl}$ [candidate; (i)–(v)+(RP) proved, mixed ★★ failure proof outline]

**Construction.** $k=\lceil A^{2/5}\rceil$, $X_0=\lceil kA^6\rceil$,
distinct primes $p_i\in[X_0,2X_0]$ [quoted PNT],
${\rm AP}_i=\{x\le N:x\equiv1\ (p_i)\}$, $F_{\rm AP}=\bigcup_i{\rm AP}_i$.
Coarse slots: integers $S=\lceil A^{11}\rceil$, $L_c=\lceil A^8\rceil$,
$L_f=\lceil A^{9/2}\rceil$; coarse intervals
$C_t=[(t-1)S+1,(t-1)S+L_c]$, $t=1,\dots,b_c$, $b_c=\lfloor N/S\rfloor$.
In each $C_t$ place one fine interval $I_t$ of length $L_f$ with start
uniform on the middle-half range
$[(t-1)S+L_c/4,\ (t-1)S+3L_c/4-L_f]$, independently; then **fix offsets
satisfying AP-HIT2 below** (existence by union bound there).
$D=\bigcup_tI_t$, $C=\bigcup_tC_t$ (coarse superset, $D\subseteq C$),
$F=F_{\rm AP}\cup D$. Parameters (large $N/A$):
$b_c\asymp N/A^{11}$, $|D|=b_cL_f\asymp NA^{-13/2}$,
$|C|\asymp NA^{-3}$, $\varphi:=L_f/L_c\asymp A^{-7/2}$ (fine fraction of a
coarse block), $\varepsilon:=|D|/n\asymp A^{-1/2}\gg1/A$,
inter-fine-block gaps $>S-L_c-L_f\ge A^{11}/2$.

**(i)–(v) hold for every choice of offsets** [Proved here]:
(i),(ii) from ${\rm AP}_1$ as in MIXEXTRACT §3.2 ($G_{t_R}\ge A^8\ge2X_0$).
(iii) $n_{\rm AP}\in[N/(8A^6),2N/A^6]$, $|D|\le2NA^{-13/2}$, so
$n\in[N/(8A^6),3N/A^6]$ in the window.
(iv) Selected pairs (AP self terms $+$ $D$ self term, MIXEXTRACT Lemma 3.3):
$e_i^*\ge p_i/(4N)$, $e_D^*\ge1/|D+D|$, and
$|D+D|\le|C+C|\le4|C|+O(b_c)\lesssim NA^{-3}$ ($C+C$ is $2b_c$ intervals of
length $2L_c$ at multiples of $S$). Hence
$W(F)\le(U^{1/3}+V_D^{1/3})^3\le4(U+V_D)\le24NA^{-3}\ll{\rm thr}=N/(8A^2)$
for $A>192$. Note $V_D\asymp N/A^3$ (not $NA^{-4}$ as in R5): the coarse
superset is what keeps $W$ small despite $|D|\gg\sqrt N/A$.
(v) $E_{\rm unif}$: AP part $\le1024/(k^2n_{\rm AP})+32/N$;
$D$ part $\varepsilon^4E_{\rm unif}(D)\le\varepsilon^4/|D|\asymp A^{9/2}/N$
($E_{\rm unif}(D)\le1/|D|$ since $\max r_D\le|D|$);
cross $\|Q_{\rm cross}\|_2^2\le\max_i\|q_{iD}\|_\infty\lesssim A^{7/2}/N$
($r_{iD}(s)\le|C|/p_i+b_c$: $a\in{\rm AP}_i$, $a\in s-C_t$ for some $t$,
$\le L_c/p_i+1$ values of $a$ per coarse interval; divide by
$|C_i'||D|\gtrsim(N/p_i)|D|$), contribution $\varepsilon^2A^{7/2}/N\asymp
A^{5/2}/N$. All $\ll A^{26/5}/N$ (AP term). Hence
$E_{\rm unif}(F)\le CA^{26/5}/N$ and
$D_{\rm low}\ge D_{\rm unif}\ge cA^{4/5}\to\infty$ ($c=1/150000$ safe with the
above constants). ∎
**(RP) holds:** AP backbone argument §1.4 verbatim ($D$ only adds points).

**Every mixed cover fails ★★** [Proof outline — R5 §5 adapted; AP-HIT2 is
the only new probabilistic input]:
Suppose a mixed cover satisfies $|U|<2n$ and $\min(\rho_{\rm gap},
\rho_{\rm crude})<1$. Then $A^2K^2<n$, $K^2\le3NA^{-8}$, $S_1<A^{-4}$
(Bonferroni subfamily argument of MIXEXTRACT §5.1 verbatim, using
$K^2\le3NA^{-8}$ and $n\le3NA^{-6}$).
*Backbone:* if $K=0$, crude mode needs $J_{\rm tot}<2n/A\asymp NA^{-7}<
|{\rm AP}_1|\asymp NA^{-32/5}$ but covering ${\rm AP}_1$ needs
$J_{\rm tot}\ge|{\rm AP}_1|$; gap mode needs $r<2n/A$ intervals covering
${\rm AP}_1$ points, at most $J_{\rm tot}/p_1+r\ll|{\rm AP}_1|$ points —
contradiction. If $K\ge1$, crude gives $r\le n/(A^2K)\le3NA^{-8}$ and
$J_{\rm tot}<n/A$; gap gives the same bounds weaker. Then
$\varepsilon_i=S_1+Kp_i/N+J_{\rm tot}/N+rp_i/N+2p_i/N<1/2$ for large $N/A$
(terms $\lesssim A^{-4}$, $A^{12/5}/\sqrt N$, $A^{-7}$, $A^{-8/5}$), so
MIXEXTRACT Lemma 5.2 applies verbatim: $K\ge k$ and the cover contains
every ${\rm AP}_i$.
*Block dichotomy* for fine blocks $I_t$ (length $L_f$):
${\cal I}=\{t:|I_t\cap\bigcup{\rm AP}_j|<L_f/2\}$,
${\cal A}$ complement. Case ${\cal I}$, $|{\cal I}|\ge b_c/2$:
crude — $J_{\rm tot}\ge|{\cal I}|L_f/2\ge|D|/4\asymp NA^{-13/2}\gg n/A$,
contradicting $AJ_{\rm tot}<n$;
gap — intervals meeting ${\cal I}$-blocks either span gaps
$\ge A^{11}/2$ (so $J_{\rm tot}\ge N/16>2n$ if $r<|{\cal I}|/2$) or
$r\ge b_c/4$, whence $(r+1)A^2Kr\ge A^2k(b_c/4)^2\asymp N^2/A^{98/5}\gg n$,
contradicting the gap consequence (1.3) of MIXEXTRACT.
Case ${\cal A}$: $\sum_jH(m_j,a_j)\ge|D|/4$,
$H(m,a)=|C_{m,a}\cap D|$. **AP-HIT2 lemma** [proof outline]:
*for $m>L_f$, with positive probability over offsets simultaneously for
all $m,a$: $H(m,a)\le\mu(m,a)+20\sqrt{(\mu+1)\log N}+20\log N$ with
$\mu(m,a)\le32A^3|D|/m+8A^{-7/2}$.*
Proof: per coarse slot $H_t\in\{0,1\}$ independent (block length
$L_f<m$), $p_t\le c_tL_f/R$ with $R\ge L_c/4$ the offset-range length and
$c_t$ = #points of $C_{m,a}$ in the expanded slot range; expanded ranges
are disjoint, so $\sum_tc_t\le N/m+1$ (global count — the sparse-slot
fix replacing MIXEXTRACT's contiguous-slot count, at the cost of the
$A^3$ factor $=1/(\text{coarse density})$); Bernstein $+$ union bound as
in MIXEXTRACT Lemma 3.6. Fix such offsets.
Then $\sum_jH_j\le|D|S_1\cdot32A^3+K\cdot{\rm dev}$:
$32A^3S_1<32/A$; $\sum{\rm dev}\lesssim\sqrt{K|D|\log N/A}+K\log N
=o(|D|)$ using $K\le\sqrt{3N}/A^4$ and $|D|\asymp NA^{-13/2}$
(ratios $A^{3/4}(\log N)^{1/2}/N^{1/4}\to0$). Moduli
$m\in(A^4,L_f]$ (forced by $S_1<A^{-4}$): at most $A^{1/2}$ classes,
each $H\le|D|/m+b_c$, total $\le|D|/A^4+NA^{-21/2}=o(|D|)$.
Hence $\sum H_j\ll|D|/4$, contradiction. ∎ (outline)

**Generalized periodic attempt.** The coarse superset $C$ is a periodic
component mod $S$ with $|A_S|=L_c\asymp A^8$, $\delta_S\asymp A^{-3}$:
as a cover component it forces $|U|\ge|C|\asymp NA^{-3}\gg2n$ — useless.
Any periodic component $(m,A)$ covering a positive fraction of $D$ must
satisfy the AP-HIT2 hits bound per residue class (summed over $A$:
$\le\delta|D|\cdot32A^3+|A|\cdot{\rm dev}$); with $\sum|A_i|$ and
$\sum\delta_i$ constrained by $\sum|A_i|B_i^*<n/A$ one gets
$\sum\delta_i\lesssim A^{-4}$ (pairwise term in $B_i^*$; a single dominant
$\delta_i$ is excluded by $|U|\ge\delta_iN-|A_i|$). The remaining step —
assigning each ${\rm AP}_i$ to a component covering it and bounding
$\sum|A_i|$ below by $k$ in the gap-mode $Kr$ term — is **Lemma G2,
not proved here** (§4.3). No cheap predecessor is known: for $X=F$
(ratio 1) clique partition gives only $\alpha\le2k+2b_c$ (useless);
random/interval $X$ have $\alpha_{\rm lb}\gg A_{\rm cap}$ in toys (§5);
the asymptotic $\alpha$-upper-bound attempt (clique cover into $A$
cliques, or Turán complement) fails because cross-fine-block pairs have
midpoint in $D$ only with probability $\asymp\varphi$ per pair and in
${\rm AP}$ with probability $\asymp A^{-6}$, so an $(A+1)$-set with no
$F$-midpoint is not ruled out by counting alone — ruling it out for
*every* $X$ with $|X|\ge2n$ is exactly HCap (§4.3).

## 4. Simultaneous capacity with history: attempt and exact remaining step

### 4.1 The history statement (MH) [Proved here]

For a cheap $[N]$-chain, $F_{t_R}$ satisfies simultaneously:
(i) metric (i),(ii) [net]; (ii) (RP) at every $m$ [§1.2];
(iii) $a_{t_R-1}\le A$, $|F_{t_R-1}|\in[2n,4n]$.
No further pointwise residue information is available from Cap-PR alone:
(1.2) is an inequality per $(\rho,m)$ per layer, and §1.4 shows the
resulting (RP) is satisfied by the $k$-AP family. Simultaneity across
moduli enters only through a *degree* argument coupling the moduli
(Theorem M/M$^{\rm per}$), not through minima.

### 4.2 Reduction

Modulo low-$D$ (Track 4) and §2, ML3-min for reachable chains is
equivalent to:

> **ML3-reach-extract.** $\exists$ absolute $D_0,N_0$ such that every
> $F\subseteq[1,N]$ satisfying (i)–(v) **and (RP) with loss
> $(2A+1)^{t_R}$** admits a generalized cover (periodic components
> $C_i$ mod pairwise incomparable coprime moduli $+$ intervals) with
> $\min(\rho_{\rm gap}^{\rm gen},\rho_{\rm crude}^{\rm gen})<1$ and
> $|U|<2n$ [then §2 gives $\alpha>A$ for the last step; with low-$D$
> this proves ML3-min, hence (R)].

§2.5 shows the mixed (single-class) version of this extraction is false
($F^{\rm pd}$); §3.4 shows the mixed two-mode version is false
($F^{\rm 2lvl}$, proof outline). The generalized version is open, and
§3.4's Lemma G2 is its backbone step.

### 4.3 The direct capacity form (HCap) and where the proof attempt stops

Equivalently (for the two-level family, and in general without extraction):

> **HCap.** For $F^{\rm 2lvl}$ as in §3.4, every $X\subseteq[1,N]$ with
> $|X|\ge2|F|$ has $\alpha(G(X,F))>A$.

*Attempt (AP-Thm M with $D$ as perturbation).* Heavy AP classes: unchanged
in structure — inside a heavy class mod $2p_i$, $D$-degree per vertex is
$\le\sum_t(L_f/p_i+1)\asymp b_c\asymp N/A^{11}$ (one per fine block since
$p_i\gg L_f$), so $B_i^{\rm new}\asymp A(b_c+\text{AP residual})\asymp
N/A^{10}$ and heavy $\Rightarrow\alpha>A$ as usual.
Spread AP classes: pool $P=X\setminus F_{\rm AP}$, $|P|\ge n$,
AP-degree $\le\sum B_i^{\rm new}\asymp N/A^{48/5}$.
Turán on AP-edges alone gives an AP-independent set of size
$\asymp A^{18/5}\gg A$ — but it must also avoid $D$-edges.
*Exact failing inequality:* it suffices to show average $D$-degree over
$P$ is $\le|P|/(2A)\asymp N/A^7$ (alteration: random greedy in the
AP-graph, prune $D$-neighbours). Trivial bound:
$\deg_D(x)\le|D|\asymp N/A^{13/2}$, off by $\sqrt A$ — the same $\sqrt A$
gap as $\rho_{\rm crude}$ in §3.4 ($\varepsilon\asymp A^{-1/2}\gg1/A$).
Refinements attempted:
(a) *Coarse modulus $S$ as an extra component* (degree via $D\le$ degree
via $C$): spread over mod-$2S$ classes bounds $D$-degree via partner-class
occupancies, but partner classes that are self-for-$C$ ($\subseteq C$)
are not bounded by spread; bounding them by a self-class Turán argument
(inside one self class mod $2S$, $D$-degree $\lesssim b_c\varphi$ by
AP-HIT2 on fine-block offsets, so occupancy $>A\cdot b_c\varphi$ already
gives $\alpha>A$) leaves self-class occupancy $\le T_S\asymp NA^{-27/2}$,
and the resulting partner-class degree bound is $\asymp L_cT_S\asymp
NA^{-11/2}\gg N/A^7$ — worse. The two bounds (slot-count $b_c\varphi$ per
partner class vs occupancy $T_S$) multiply by the number of partner
classes ($\asymp L_c$) to give $|D|$ again: $L_c\cdot b_c\varphi=|D|$.
(b) *Average degree via pair counting per fine block:*
$\sum_{x\in P}\deg_D(x)=\sum_t\#\{(x,x')\in P^2:(x+x')/2\in I_t\}$.
Per fine block the count is $\le|P|\cdot2L_f$ trivially (per $x$, partners
in an interval of length $2L_f$), summing to $2|D||P|$ — crude again.
Sharpening needs: pairs with midpoint in $I_t$ force
$x+x'\in2I_t$ (interval length $2L_f$ at height $2\,{\rm pos}_t$); summing
over $t$ needs a bound on $\sum_{s\in2D}r_P(s)$ for AP-spread $P$.
Cauchy–Schwarz
$\sum_{s\in2D}r_P(s)\le\sqrt{|2D|\sum_sr_P(s)^2}$ loses exactly the
concentration of $r_P$ near the centre of $P$'s range (interval $P$ is
AP-spread in the §2 sense but $r_P$ peaks at $|P|$), and
$|2D|\asymp|D|$ gives average degree $\lesssim|P|\sqrt\varepsilon$,
$\varepsilon\asymp A^{-1/2}$ — still $\gg N/A^7$.
(c) *Fourier:* $\sum_{y\in D}(p_P*p_P)(2y)$ with $|\widehat{p_P}|^2$ weights;
needs a bound on $\sum_\xi|\widehat{p_P}(\xi)|^4|\widehat{1_D}(\xi)|$
uniform over AP-spread $P$ — equivalent to a two-level energy estimate
not available from (RP) minima (§1.3).

So HCap is open at the average-$D$-degree inequality
$\sum_{x\in P}\deg_D(x)\le|P|N/A^7$ for AP-spread $P$ (equivalently at
Lemma G2 for the extraction route). This $\sqrt A$ gap is structural:
$\varepsilon=|D|/n\asymp A^{-1/2}$ is chosen exactly so that
$A\cdot|D|\gg n$ (crude fails) while $|D|\ll n$ (AP backbone dominates
$W,D_{\rm low}$) and $|C|\asymp NA^{-3}\ll{\rm thr}\cdot A$ (W survives).

### 4.4 Layer-by-layer backward heavy propagation: precise failure

Prompt sketch: "$F_{t_R}$ not AP-covered $\Rightarrow$ heavy class mod
$2m_i$ $\Rightarrow$ pullback to $F_{t_R-1}$ heavy $\Rightarrow\cdots
\Rightarrow F_0$ full $\Rightarrow$ contradiction."
Two errors, both now precise:
(1) *Direction.* Cap-PR (1.1) bounds predecessor class occupancy *above*
by $a_i(y_{i+1}+1)$. A heavy (large) class in $X=F_i$ forces
$y_{i+1}(\rho)$ large (spread of target), not the converse; heavy classes
do not propagate backward. What propagates backward is *smallness*:
$y_{i+1}(\rho)$ small $\Rightarrow y_i(\rho)$ small, and iterating from
$y_0$ full gives (RP) — target spread, §1.2.
(2) *Simultaneity.* Theorem M's heavy/spread dichotomy is a statement
about a *fixed* predecessor $X$ and *all* component moduli at once
(degree sum). Applying it layer-by-layer would require, at layer $i$,
a cover of $F_{i+1}$ by components whose moduli are the ones in the
dichotomy; covers are not known to transport backward (a cover of
$F_{t_R}$ by AP classes mod $p_i$ does not induce a cover of
$F_{t_R-1}$ — predecessors of AP classes are unions of mod-$2p_i$
classes, whose count doubles per layer, loss $2^{t_R}\cdot\prod p_i$
in joint classes, vacuous as in MULTIMODULUS §6.4 for the *joint*
tracking; per-modulus (RP) survives because it never forms joint classes).
*Dyadic targets break the sketch additionally* at step (2): dyadic
components have no coprime moduli to sum over (§3.3 collapse), so there
is no heavy/spread dichotomy to propagate — but §§3.1–3.2 show those
targets fail (RP)/(iii) outright in 1-D.

### 4.5 Telescoping over moduli: attempt and countermodel

Attempt: sum (RP) minima over primes $p\le P_0$:
$\sum_p\sum_\rho y_t(\rho)^2\ge\sum_p p\,(N/[p(2A+1)^{t_R}])^2
=\sum_p N^2/[p(2A+1)^{2t_R}]$. Residue energies
$\sum_\rho y(\rho)^2=(n^2/p)\sum_{j\bmod p}|\hat\mu(j/p)|^2$ relate to
Fourier mass of the uniform measure on $F_t$ at rationals with
denominator $p$. A telescoping contradiction with $W\le{\rm thr}$ would
need: residue-spread at all $p\le P_0$ $\Rightarrow$ $E_{\rm unif}(F_t)$
small $\Rightarrow$ $W$ large (via SparseCl on $F_t$ itself:
$W\ge1/E_{\rm unif}$ is the wrong direction — $W=1/\min E\ge1/E_{\rm unif}$
only if uniform is near-optimal; in general $\min E\le E_{\rm unif}$ so
$W\ge1/E_{\rm unif}$ *does* hold: uniform $p$ is feasible, so
$\min_pE\le E_{\rm unif}$, i.e. $W\ge1/E_{\rm unif}$). So it would suffice
to prove $E_{\rm unif}(F_t)<1/{\rm thr}=8A^2/N$ from (RP).
*Countermodel:* the $k$-AP union satisfies (RP) (§1.4) with
$E_{\rm unif}\asymp1/(k^2n)\gg8A^2/N$ (since $k^2n\asymp NA^{-26/5}\ll
N/A^2$): residue minima per modulus are met by *different* components
depending on $p$ (for $p=p_i$, components $j\ne i$ fill; for general $p$,
any component fills), while $E_{\rm unif}$ is dominated by the diagonal
self-energies. (RP) minima are one-sided (lower bounds on class counts)
and do not bound $\sum_\rho y(\rho)^2$ above; $E_{\rm unif}$ needs an
*upper* bound on representation concentration, which (RP) cannot give.
Hence no telescoping sum over moduli closes ML3-min; the simultaneous
input must be the degree-sum of §2 applied to extracted components.

## 5. Numerics [Toy / Numerical-exact]

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755,
seed 20261215). **Toy caveats (inherited, cf. ML3 §6.2):** at feasible $N$,
literal ${\rm thr}=N/(8A^2)<1$ with $A=C\log^3(2N)$, densities are constant
(not $A^{-4}$), and $\rho$ values for toy primes ($\sim100$, $S_1\approx0.038$)
sit in crossover (asymptotic $S_1\asymp A^{-6}$): toy $\rho>1$ does not
contradict asymptotic $\rho_{\rm crude}\to0$ for R5 (§2.2). $\alpha_{\rm lb}$
are rigorous lower bounds (greedy verified independent sets); they certify
listed $X$ are *not* cheap when $>A_{\rm cap}$, never that an $X$ *is* cheap.
Cheapness claims use exact $\alpha$ (CP-SAT OPTIMAL) for the listed $X$ only.

**Candidates** (`scripts/dyadic_candidates.py` → `results/dyadic_candidates.json`;
$N=120000$, $A_{\rm cap}=10$ toy):

| family | $n$ | $D_{\rm unif}$ | $1/E_{\rm unif}$ | residues failing (RP)-pattern |
|---|---|---|---|---|
| AP toy ($k=4$, $p\sim100$) | 4513 | 15.7 ($\approx k^2$) | 70976 | none (min mod 101: 31, filled by other primes) |
| AP+R5 random blocks | 8221 | 18.9 | 155165 | none |
| AP+periodic257 blocks | 11701 | 6.37 (toy block mass dominates — distortion) | 74493 | none (AP fills) |
| AP+dyadic256 blocks | 11745 | 6.36 (same distortion) | 74732 | none (AP fills) |
| AP+two-level toy | 6314 | 19.2 | 121515 | none (AP fills) |
| dyadic256 blocks alone | 7504 | 2.25 (small) | 16851 | mod 256: min 0, **240 zero classes** |
| Cantor base-4 $s=6$ ($N=4096$) | 64 | 5.62 | 360 | mod 4: 2 zeros; mod 64: 56 zeros |

$\alpha_{\rm lb}$ ($A_{\rm cap}=10$): random/interval $|X|=2n$ candidates all
$\ge241$ (AP+R5 random-$X$ 241 is the smallest; others 314–708; dyadic alone
$\ge5690$); $X=F$ (ratio 1, greedy lb): AP 8, dyadic alone 4, periodic+AP 12,
two-level 34, AP+R5 112 (one point per random block). Natural-cover toy
$\rho$: AP+R5 $\rho_{\rm gap}=1042$, $\rho_{\rm crude}=13.3$ (crossover);
two-level toy $127.5$ / $7.19$; dyadic alone $\rho_{\rm gap}=0.63<1$
(gap mode already excludes it at toy scale, consistent with §2.4).

**Pullback check** (`scripts/pullback_check.py` → `results/pullback_check.json`):
§1.5 above (exact $\alpha_0=27$, $\alpha_1=32$ OPTIMAL; 0 violations).

**Small exact search** (`scripts/small_exact.py` → `results/small_exact.json`):
Case A ($N=210$, $F=\{x\equiv1\ (5)\text{ or }(7)\}$, $n=66$):
$\alpha(G(F,F))=4$ OPTIMAL ($=2k$, ratio 1 — certified cheap at ratio 1 via
exact optimum, i.e. a hitting/clique certificate in exact form).
All 980 residue-class-union $X$ with $2n\le|X|\le4n$ (subsets of classes
mod 5 and mod 7) have greedy $\alpha_{\rm lb}>14$ — none shortlisted;
structured doubling does not reach $\alpha\le14$ (numerical, structured $X$ only).
Case B (dyadic periodic $P=16,L=4$, $N=256$, $n=64$):
$\alpha(G(F,F))=4$ OPTIMAL; doubled blocks ($|X|=128=2n$) exact $\alpha=66$
OPTIMAL (upper-half independent set of size 64 certified by the greedy lb 58
and the exact value 66); shifted blocks exact $\alpha=36$. Both ratio-2
candidates are certified **not** cheap at $A_{\rm cap}=14$ by exact $\alpha$.

**Analytic scaling** (`scripts/analytic_scaling2.py` →
`results/analytic_scaling2.json`; two-level exponents, $C=1$):
$\log_{10}(W_{\rm bd}/{\rm thr})=-6.8,-9.8,-12.8$ and
$\log_{10}D_{\rm lb}=2.4,4.8,7.2$ at $\lambda=10^3,10^4,10^5$;
$\log_{10}\rho_{\rm crude}^{\rm dom}\approx\tfrac12\log_{10}A=4.5,6.0,7.5$
($\gg1$); $\log_{10}\rho_{\rm gap}^{\rm dom}$ huge positive;
$\log_{10}[(2A)^{t_R}/p_i]=1096,1941,3025$ (pullback margin for AP filling);
(RP) minimum at $P=A^8$: $\log_{10}=-791$ at $\lambda=10^3$ (crossover:
$(2A)^{t_R}>N/P$, vacuous) and $+2229,+40188$ at $10^4,10^5$ (nonempty
required — dyadic periodic blocks excluded asymptotically).

No $X$ with $|X|\ge2n$ and certified $\alpha\le A$ (exact or clique-cover
upper bound) was found for any candidate family at any tested scale;
every ratio-$\ge2$ candidate tested is certified not cheap by $\alpha_{\rm lb}$
or exact $\alpha$. This is numerical evidence only (structured/random $X$
families), not a proof over all $X$ — that proof is HCap.

## 6. Verdict

> **ML3-min remains OPEN at the exact step ML3-reach-extract $\equiv$ HCap
> (§4.2–4.3): extraction of a generalized two-mode periodic+interval cover
> from (RP) $+$ (i)–(v), or equivalently a direct hierarchical capacity
> bound $\sum_{x\in P}\deg_D(x)\le|P|N/A^7$ for AP-spread pools against
> two-level block components.**
>
> Proved here: the pullback invariant (RP) and its per-modulus closure
> (§1, numerics §5); Thm M$^+$ two-mode capacity and one-step
> unreachability of the MIXEXTRACT family via crude mode (§2.1–2.2);
> generalized periodic Thm M$^{\rm per}$ with dyadic-periodic and
> AP+periodic corollaries (§2.3–2.5); dyadic/Cantor exclusions via (RP)
> and the size window, and the laminar joint-class collapse (§§3.1–3.3);
> a two-level family satisfying (i)–(v)$+$(RP) defeating every mixed ★★
> cover (§3.4, proof outline modulo AP-HIT2 union bound tracked there).
> Refuted as proof routes: per-modulus pullback alone (§1.4 countermodel),
> backward heavy propagation (wrong direction, §4.4), telescoping residue
> sums (§4.5 countermodel), dyadic laminar simultaneous capacity (§3.3).
> No reachable $\mathcal G$ family was constructed; retention (R) is not
> refuted. The remaining gap is exactly the $\sqrt A$ average-degree gap
> in §4.3 for hierarchical (two-level) block components — the same place
> where crude-mode extraction fails ($\varepsilon\asymp A^{-1/2}\gg1/A$)
> while $W$ and $D_{\rm low}$ survive via the AP backbone and the coarse
> superset $|C+C|\asymp N/A^3\ll{\rm thr}\cdot A$.

## Appendix: evidence and reproduction

- This file: `ML3REACH.md`.
- Scripts: `scripts/pullback_check.py` (exact-$\alpha$ pullback check),
  `scripts/dyadic_candidates.py` (FFT energies, residues, $\rho$ via
  `Fraction`, greedy $\alpha_{\rm lb}$), `scripts/small_exact.py`
  (structured-$X$ exact $\alpha$), `scripts/analytic_scaling2.py`
  (log$_{10}$ scaling).
- Results: `results/pullback_check.json`, `results/dyadic_candidates.json`,
  `results/small_exact.json`, `results/analytic_scaling2.json`.
- Records: `records/2026-12-15-round6-ml3reach-01.md` (RP + Thm M$^+$),
  `-02.md` (dyadic candidates numerics), `-03.md` (two-level family +
  small exact + scaling).
- Reproduce (from this folder): `python scripts/pullback_check.py` (~1 min);
  `python scripts/dyadic_candidates.py` (~2 min);
  `python scripts/small_exact.py` (~3 min);
  `python scripts/analytic_scaling2.py` (seconds).
  Versions: Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755. Seed 20261215.
- Retention: this note is the unique proof record for §§1–4; scripts/JSON
  are supporting evidence labelled [Toy]/[Numerical-exact] as in §5.
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round6-ml3reach-01 | round6-ml3reach | ML3-min via reachability (simultaneous multi-modulus + history)? | (RP) pullback proved; Thm M+ crude mode => MIXEXTRACT family one-step unreachable; dyadic/Cantor excluded via (RP)+window; two-level family defeats mixed **; ML3-min open at ML3-reach-extract/HCap (sqrt(A) avg-degree gap) | ML3REACH.md | Lemma G2 (generalized backbone) or HCap average D-degree bound`.
