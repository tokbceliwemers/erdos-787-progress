# Round 8 Track B (2026-12-15): the deliberately thinned interleaved AP family — static one-step predecessor test

- **Track / scope:** `experiments/round8-reachability/thinned-ap/` only.
  Paper mathematics + feasible-size numerics (labelled). **No Lean was run.**
  Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`;
  `round6-ml3reach/ML3REACH.md` §0 (metric package (i)–(v), $t_R$, thr,
  $W,D_{\rm low}$), §1 (pullback (RP)$, eq. (1.2) and Thm (RP)), §2 (Thm M/M$^+$);
  `round5-mixextract/MIXEXTRACT.md` §0–§1 ((i)–(v) notation, $W,D_{\rm low}\ge D_{\rm unif}$,
  thr), §3 (counterexample family);
  `historical/787-asymptotic-next/RANDOM-THINNING.md` §B (subset-sampling lemma and
  independence-bound argument, reproved/adapted in §C below);
  `round4-multimodulus/MULTIMODULUS.md` §2 (Lemma U1, Thm U2 union-$W$),
  §3 (Thm M); `round7-hcap/HCAP.md` §2 (Thm LG) and §7 (LG-extract display —
  the §F flaw is about that display read literally).
- **Labels:** [Proved here] complete paper argument (modulo the two quoted inputs
  in §0: PNT prime intervals, and standard Chernoff bounds for Bernoulli sums).
  [Quoted] sibling/named input, restated where used. [Correction] a claim in the
  brief as sketched is wrong or unjustified as stated, with the repaired statement
  proved. [Numerical-exact] integer-exact / CP-SAT finite computation, toy sizes only.
  [Toy] finite analogue with free primes/$A_{\rm cap}$, **not** literal
  $A=C_0\lambda^3$, $P=kA^6$ at toy $N$ (infeasible: $P\gg N$, ${\rm thr}<1$).

## Verdict summary

Family (§0): $\lambda=\log(2N)$, $A=C_0\lambda^3$ ($C_0>0$ fixed),
$k=\lceil\lambda/\log\lambda\rceil$, $P=\lceil kA^6\rceil$, distinct primes
$p_j\in[P,2P]$, $U=\bigcup_j\{x\in[N]:x\equiv1\ (p_j)\}$, $X:=U$,
$F$ = independent $1/3$-thinning (per distinct integer) of the union $U^\bullet$
of AP interiors.

| Claim | Verdict |
|---|---|
| 1. $F\subseteq{\rm Mid}^{\rm dist}(X)$ | **[Proved here §A, deterministic]** Every $F$ point is interior to some AP$_j$, and its $\pm p_j$ neighbours lie in AP$_j\subseteq X$. Holds for every thinning outcome. |
| 2. $|F|/|X|\to1/3$; $n=|F|$ in window (iii) | **[Proved here §B]** $|X|/\!|U^\bullet|\to1$, $|F|/|U^\bullet|\to1/3$ in probability (Chernoff). **[Correction]** the brief's suspicion that $n\asymp N/A^6$ might lie *below* the $t_R$ window is wrong: (iii) is $N4^{-t_R}\le n\le N2^{-t_R}$, i.e. roughly $N/A^8$–$N/A^4$; $N/A^6$ is in the middle (margins $\asymp A^2$ on both sides). Also $|X|/|F|\to3\in[2,4]$ whp. |
| 3. $\alpha(X,F)\le O(k\lambda^2)=o(A)$ | **[Proved here §C, whp]** Subset-sampling (RANDOM-THINNING §B reproved) + assign-to-one-AP + same-parity + union bound over candidate tuples in each AP. **[Corrections]** (a) no endpoint buffer is needed — midpoints of *distinct* AP points are never AP endpoints, so 0 (not 2) sums are lost; (b) the brief's $t=\lceil36\lambda\rceil$ works, and the optimized $t=\lceil12\lambda\rceil$ also works (exact $\log(3/2)$ vs $1/3$ bound), giving $\alpha\le 8kt^2\le O(k\lambda^2)$ with absolute constant $\approx1152$; (c) honesty flag: $\alpha/A\lesssim 1152/(C_0\log\lambda)\to0$ only after $\log\lambda\gtrsim1152/C_0$ — asymptotically $o(A)$, effectively vacuous at every feasible $\lambda$ (analytic script: $\log_{10}(\alpha_{\rm bd}/A)\approx+2.0$ at $\lambda=10^5$). No contradiction with Thm M: the cover $U$ equals $X$, so Thm M's pool $|X|-|U|$ is $0$ and its hypothesis fails. |
| 4(i),(ii) span/maxgap for $F$ | **[Proved here §D.1–D.2, whp — correction to any deterministic reading]** Thinning creates runs of deleted AP$_1$ points; whp no run of $\lceil20\lambda\rceil$ consecutive deletions occurs in any AP, giving maxgap $\le O(\lambda P)\ll(A+1)^{t_R}$ and span $\ge N-O(\lambda P)$. Not true for *every* thinning outcome. |
| 4(iii) | §B. |
| 4(iv) $W(F)\le{\rm thr}$ | **[Proved here §D.4, deterministic]** $W(F)\le W(U)$ (monotonicity, direction checked) and $W(U)\le(\sum_jW_j^{1/3})^3\le4k^3N/P$ (Lemma U1 reproved), ratio to thr $\le32k^2/A^4\to0$. |
| 4(v) $D_{\rm low}(F)>D_0$ | **[Proved here §D.5, whp — route corrected]** $D_{\rm low}\ge D_{\rm unif}$ [Quoted ML3 §0]. Clean proof via disjointified components $F_j$: whp sizes balanced and $E_{\rm unif}(F)\le C_E/(k^2n)$, so $D_{\rm unif}\ge k^2/C_E\to\infty$ for $k=\lambda/\log\lambda$. **[Correction]** the brief's "$E_{\rm unif}(F)\le81E_{\rm unif}(U)$ by $E[r_F^2]=\frac13\frac23r_U+\frac19r_U^2$" is not justified as stated (diagonal pairs are retained with probability $1/3$, not $1/9$; ordered-pair multiplicities; random denominator $n^4$). A repaired second-moment+Markov route gives an $O(\omega(N))$ factor instead of 81 and still suffices, but the component proof above is cleaner and is what is proved. |
| 5. (RP) for all $m$ simultaneously | **[Proved here §E, whp]** ML3REACH Thm (RP) form: $\min_\rho|F\cap\rho|\ge N/[m(2A+1)^{t_R}]-1$ for all $m,\rho$. For $m\ge N/\Pi$ ($\Pi=(2A+1)^{t_R}$) trivial; for $m<N/\Pi$ some $p_j\nmid m$ (else $m\ge\prod p_j>N$), AP$_j$ contributes $\ge N/(mp_j)-3$ interior points in the class, thinned count $\ge$ half its mean whp simultaneously over $\le kN^2$ events (mean $\ge\Pi/(6P)$, superpolynomial in $\lambda$), and $\Pi\gg6p_j$. |
| §7/HCAP display with full cover $U$, residual $=\varnothing$ | **[§F: display holds, implication flawed as literally stated]** HCAP §7 LG-extract display $(n-|D|)/\Gamma>A(\sum_iT_i(G_{\max})+1)$ with $D=\varnothing$, $\Gamma=1$, $G_{\max}=N$, backbone $=U$ gives LHS $n\asymp N/A^6$, RHS $\asymp N/A^{10}$: displayed inequality holds by factor $\asymp A^4$. But Thm LG's actual hypothesis is the *pool* form $(|P|-|D_{\rm res}|)/\Gamma>\cdots$ with $P=X\setminus F_{\rm AP}$; for $X=U$, $P=\varnothing$. The missing hypothesis is $|F_{\rm AP}|\le n+|D_{\rm res}|$ (or backbone $\subseteq F$; here $|U|\approx3n$ and $U\not\subseteq F$). ML3REACH §4.2's reach-extract had $|U|<2n$ explicit. This is a statement-level flaw in the literal §7 display, **not** a flaw in Thm LG/M themselves (their applications have backbone $\subseteq F$, e.g. $F^{\rm 2lvl}$). |
| Conclusion | **All of 1–5 hold simultaneously whp** (intersect finitely many whp events; 1 and (iv) deterministic). Hence: static (i)–(v) $+$ (RP) $+$ a genuine cheap one-step predecessor $X=U$ ($|X|/|F|\to3$, $\alpha=o(A)$) are simultaneously satisfiable — the static one-step test does **not** preclude this $F$. **But** this is *not* a chain from $[N]$ and *not* a refutation of ML3-min: no cheap chain $[N]\rightsquigarrow U$ is constructed (indeed $U$ as a target is one-step unreachable from every predecessor of size $\ge2|U|$ by Thm M, §G), so $F$ is not shown reachable at $t_R$. |

Nothing here improves the unrestricted 1/13 bound. No completed cheap chain is constructed.

---

## 0. Notation, family, and quoted inputs

Inherited notation [ML3REACH §0, MIXEXTRACT §0]: chain $F_0=[N]$,
$F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$, $n_i=|F_i|$, $N=n_0$,
$\lambda=\log(2N)$ (natural log), $A=C_0\lambda^3$ ($C_0>0$ fixed; the brief's
$C_0$ distinguishes this from absolute constants $C$ below),
$a_i=\alpha(G(F_i,F_{i+1}))$, ratios $n_i/4\le n_{i+1}\le n_i/2$ where stated,
$t_R=\lceil4\log_2(2A)\rceil$, ${\rm thr}=N/(8A^2)$,
$16A^4\le2^{t_R}<32A^4$, $256A^8\le4^{t_R}<1024A^8$.
$W(F)=1/\min_pE(p)$, $D_{\rm low}(F)=\min\{D(p):p\text{ minimises }E\}$,
$D_{\rm low}(F)\ge D_{\rm unif}(F):=(1/n)/E_{\rm unif}$ [Quoted ML3 §0]:
any minimiser $p^*$ has $P_2(p^*)\ge1/n$ (Cauchy) and $E(p^*)\le E_{\rm unif}$,
so $D(p^*)\ge D_{\rm unif}$; minimising over minimisers preserves it.
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$ (integer midpoint).
$\alpha(X,F):=\alpha(G(X,F))$.

**Metric package (i)–(v)** [ML3REACH §0, ML3-EXTRACT §1], for $F\subseteq[1,N]$, $n=|F|$:
(i) ${\rm span}(F)\ge N-2(A+1)^{t_R}$;
(ii) ${\rm maxgap}(F)\le(A+1)^{t_R}$;
(iii) $N4^{-t_R}\le n\le N2^{-t_R}$;
(iv) $W(F)\le{\rm thr}$;
(v) $D_{\rm low}(F)>D_0$ ($D_0$ the existential constant in ML3-min).

**(RP)** [ML3REACH §1.2, Thm (RP)]: for a chain $F_0=[N],\dots,F_t$ with
$a_i=\alpha(G(F_i,F_{i+1}))$, every $m\ge1$, $\rho\in\mathbb Z/m\mathbb Z$:
$y_t(\rho)+1\ge (y_0(\rho)+1)/\prod_{i<t}(2a_i+1)\ge N/[m\prod_{i<t}(2a_i+1)]$,
where $y_t(\rho)=|F_t\cap(\rho\bmod m)|$. In particular if $a_i\le A$ for $i<t_R$
and $t=t_R$: $\min_\rho y_{t_R}(\rho)\ge N/[m\Pi]-1$ with $\Pi:=(2A+1)^{t_R}$.

**Family (brief, disambiguated).** $\lambda=\log(2N)$, $A=C_0\lambda^3$,
$k=\lceil\lambda/\log\lambda\rceil$ ($\lambda>1$),
$P=\lceil kA^6\rceil$, $p_1,\dots,p_k$ distinct primes in $[P,2P]$
[Quoted PNT: $\pi(2P)-\pi(P)\sim P/\log P\gg k$ since $P/k=A^6\gg\log P$].
${\rm AP}_j=\{x\in[1,N]:x\equiv1\ (p_j)\}$, $U=\bigcup_j{\rm AP}_j$, $X:=U$.
For AP$_j$ with points $1=1+p_j\cdot0<1+p_j\cdot1<\dots<1+p_jM_j\le N$
($M_j=\lfloor(N-1)/p_j\rfloor$), the *interior* is
$I_j={\rm AP}_j\setminus\{1,\ 1+p_jM_j\}$ (drop first and last point in $[N]$).
$U^\bullet:=\bigcup_jI_j$. $F$: each **distinct** integer of $U^\bullet$ retained
independently with probability $1/3$ (the brief's wording; retention is per
integer, not per AP occurrence — see Remark in §C.4).
$n:=|F|$ denotes $|F|$ (not $|U|$); $m:=|U^\bullet|$ is used in §D.5 only.

"Large $N/A$" throughout: $\lambda\to\infty$ (so $A\to\infty$, $k\to\infty$,
$t_R\to\infty$), and the finitely many polynomial inequalities displayed hold
eventually. Note $N/P\to\infty$ exponentially: $\log(N/P)=\lambda-O(\log\lambda)$.

## A. Claim 1: $F\subseteq{\rm Mid}^{\rm dist}(X)$ [Proved here, deterministic]

Let $y\in F\subseteq U^\bullet$. Then $y\in I_j$ for some $j$: $y=1+p_ju$ with
$1\le u\le M_j-1$. Its neighbours $y\pm p_j=1+p_j(u\pm1)$ lie in AP$_j\subseteq X$
(they are in $[1,N]$ since $0\le u\pm1\le M_j$), are distinct ($p_j>0$), and
have midpoint $y$. Hence $y\in{\rm Mid}^{\rm dist}(X)$. Overlaps between APs are
irrelevant (one witnessing $j$ suffices). This holds for every thinning outcome
and every $N$ with $M_j\ge2$ for the witnessing $j$ (true eventually since
$M_j\asymp N/P\to\infty$). ∎

## B. Claim 2: sizes, ratio $1/3$, and the window [Proved here; brief's window worry corrected]

**Sizes of $U$.** $|{\rm AP}_j|\in[N/p_j-1,N/p_j+1]$ (residue class in $[1,N]$),
$p_j\in[P,2P]$, $P\in[kA^6,2kA^6]$ for large $A$, so
$\sum_j|{\rm AP}_j|\in[kN/(2P)-k,\ kN/P+k]$ with $kN/(2P)\in[N/(4A^6),N/(2A^6)]$
and $kN/P\in[N/(2A^6),N/A^6]$. Pairwise overlaps
$|{\rm AP}_i\cap{\rm AP}_j|\le N/(p_ip_j)+1\le N/P^2+1$ (one class mod $p_ip_j$),
total $\le k^2(N/P^2+1)$; relative to $\sum|{\rm AP}_j|\asymp N/A^6$ this is
$O(k^2A^6/P^2)+o(1)=O(A^{-6})+o(1)\to0$ (inclusion–exclusion lower bound
$|U|\ge\sum|{\rm AP}_j|-\sum_{i<j}|{\rm AP}_i\cap{\rm AP}_j|$: a point in $r\ge1$
APs contributes $r-\binom r2\le1$ to the right side, since $r-1\le\binom r2$,
and $1$ to $|U|$).
Hence $|U|=(1+o(1))\sum_j|{\rm AP}_j|$, in particular
$|U|\in[N/(8A^6),2N/A^6]$ eventually (loose safe bounds).

**Interior loss.** $U\setminus U^\bullet\subseteq\bigcup_j\{1,1+p_jM_j\}$, at most
$2k$ points, so $|U^\bullet|=|U|-O(k)$ and $|U^\bullet|/|U|\to1$
($k/|U|\le 8kA^6/N\to0$; in fact the first points all coincide at $1$).

**Thinning concentration.** $n=|F|\sim{\rm Bin}(m,1/3)$, $\mu=m/3\to\infty$.
Chernoff [Quoted]: for fixed $\varepsilon>0$,
$P(|n-\mu|>\varepsilon m)\le2\exp(-c_\varepsilon m)\to0$ with absolute
$c_\varepsilon>0$. Hence $|F|/|U^\bullet|\to1/3$ in probability, and
$|F|/|X|=n/|U|\to1/3$ in probability since $|U^\bullet|/|U|\to1$ deterministically.
Whp $n\in[m/4,m/2]$, so $|X|/n\to3$ and $|X|\in[2n,4n]$ whp — the ratio window
for a chain step ending at $F$ from predecessor $X$.

**Window (iii) — correction.** The brief worried $n\asymp N/A^6$ might be
*below* the window "by an $A^2$ factor" (comparing only to the window's top
$N2^{-t_R}\asymp N/A^4$). Read exactly [ML3REACH §0]:
$N4^{-t_R}\le n\le N2^{-t_R}$. Since $16A^4\le2^{t_R}<32A^4$ and
$256A^8\le4^{t_R}<1024A^8$, the window is (up to constants) $[N/A^8,N/A^4]$ —
a factor $\asymp A^4$ wide — and $n\asymp N/A^6$ sits in its middle:
whp $n\ge|U|/12\ge N/(96A^6)\ge N/(256A^8)\ge N4^{-t_R}$ (using $4^{t_R}\ge256A^8$,
$A^2\ge3/8$), and whp $n\le|U|\le2N/A^6\le N/(32A^4)<N2^{-t_R}$
(using $2^{t_R}<32A^4$, $A^2\ge64$). Margins $\asymp A^2$ on **both** sides
(analytic script: $+14$ to $+32$ dex at $\lambda=10^2$–$10^5$, growing).
Cf. the identical window check for the $k$-AP family in MULTIMODULUS §1.1. ∎

## C. Claim 3: $\alpha(X,F)\le O(k\lambda^2)=o(A)$ [Proved here, whp]

### C.1 Subset-sampling lemma [Reproved here, after RANDOM-THINNING §B]

**Lemma.** *From any integer set $S$ of size $s\ge4t^2$ ($t\ge4$) one can extract
a $t$-subset $T$ with at least $t^2/4$ distinct pair-sums $x+y$ ($x<y$ in $T$).*

*Proof.* For the full set $S$ and sum $z$, let $m_z$ = number of unordered
distinct pairs with sum $z$. Such pairs form a matching, so $m_z\le s/2$;
$\sum_z\binom{m_z}{2}\le\sum_zm_z(s/4)=(s/4)\binom{s}{2}\le s^3/8$.
A uniform $t$-subset contains a specified collision (two disjoint pairs with
equal sum; disjoint because pairs sharing a point and a sum coincide) with
probability $\binom{s-4}{t-4}/\binom{s}{t}\le(t/s)^4$. Expected collisions
$\le(s^3/8)(t/s)^4=t^4/(8s)\le t^2/32$ (using $s\ge4t^2$). Some $t$-subset has
$\le t^2/32$ collisions; its distinct sums are $\ge\binom t2-t^2/32\ge t^2/4$
for $t\ge4$ (loss per sum $m-1\le\binom m2$). ∎

### C.2 Reduction to a union bound over AP tuples

Let $S\subseteq X$ be independent in $G(X,F)$. Assign each $x\in S$ to the
smallest $j$ with $x\in{\rm AP}_j$; some $j$ gets $S_j$ with $|S_j|\ge|S|/k$.
Split $S_j$ by parity of the AP index $u=(x-1)/p_j$; one parity class has
$\ge|S|/(2k)$ points. (Same parity $\Rightarrow$ pair midpoints lie in AP$_j$:
$(u_1+u_2)/2\in\mathbb Z$.)

**Endpoint observation [Correction to brief's "at most 2 sums lost" / outer-$2B$
buffer].** Midpoints of *distinct* AP$_j$ points are **never** AP$_j$ endpoints:
indices $0\le u_1<u_2\le M_j$ give midpoint index $(u_1+u_2)/2$ strictly between
$u_1,u_2$, hence in $[1,M_j-1]$, i.e. in $I_j\subseteq U^\bullet$. So **zero**
sums are lost to endpoint omission (contrast RANDOM-THINNING §B, where the
target interval $I_{i+1}$ is shrunk and an outer buffer $2B$ must be removed
from the source). No buffer $B'$ is needed here.

Fix $t=\lceil12\lambda\rceil$ (see C.3 for the brief's $36\lambda$).
If $|S|\ge8kt^2$ then the parity class has size $\ge4t^2$, Lemma C.1 extracts
$T$ ($t$ points, same AP$_j$, same parity, $\ge t^2/4$ distinct midpoints, all
in $I_j$). Independence of $S$ forces **none** of those midpoints to lie in $F$;
they are distinct integers of $U^\bullet$ with independent retention flags, so
for this fixed $T$, $P(\text{all }\ge t^2/4\text{ midpoints}\notin F)=(2/3)^{\ge t^2/4}
\le(2/3)^{t^2/4}$. The candidate tuples $T$ are deterministic (subsets of the
fixed APs); union bound over them, per AP $j$ at most $\binom{M_j}{t}\le M_j^t$
tuples ($M_j\le N/P+1\le2N/P$), and over $j\le k$:

$$
P(\exists\text{ independent }S,\ |S|\ge8kt^2)
\le k\,(2N/P)^t\,(2/3)^{t^2/4},
$$
$$
\log P\le\log k+t\bigl[\log(2N/P)-\tfrac t4\log\tfrac32\bigr].
$$

(Unconditional over $F$: the tuples range over deterministic AP points, not a
source chosen after seeing $F$ — same logic as RANDOM-THINNING §B. Independence
across APs is not needed; the same integer in two APs has one flag, which only
helps the per-tuple probability.)

### C.3 Choice of $t$; constants; crossover honesty

$\log(2N/P)=\lambda-\log P\le\lambda$. With $t=\lceil12\lambda\rceil$:
$\frac t4\log\frac32\ge3\lambda\log\frac32\approx1.216\lambda$, bracket
$\le-0.216\lambda$, $\log P_{\rm bad}\le\log k-2.59\lambda^2(1-o(1))\to-\infty$.
The brief's $t=\lceil12\lambda/q\rceil=\lceil36\lambda\rceil$ ($q=1/3$, adapting
RANDOM-THINNING's $\exp(-pt^2/4)$ form via $(2/3)\le e^{-1/3}$) also works with
more room ($\frac t4\cdot\frac13\ge3\lambda$); it is suboptimal by a factor $3$
in $t$ (9 in $\alpha$) because it replaces $\log(3/2)=0.405$ by $1/3$ and takes
the same safety factor $3$ as RANDOM-THINNING (there $pt/4=3\lambda$ vs
$\log N\approx\lambda$). Either way, whp

$$
\alpha(X,F)\le8kt^2,\qquad t=\lceil12\lambda\rceil\ \Rightarrow\
\alpha\le1152\,k\lambda^2(1+o(1))=O(k\lambda^2).
$$

Since $k=\lceil\lambda/\log\lambda\rceil$ and $A=C_0\lambda^3$,
$k\lambda^2/A=(1+o(1))/(C_0\log\lambda)\to0$: $\alpha=o(A)$ as $\lambda\to\infty$.
**Crossover flag [independent challenge]:** with constant $1152$ the bound
beats $A$ only once $\log\lambda\gtrsim1152/C_0$ ($\lambda\gtrsim e^{1152/C_0}$);
at every feasible $\lambda$ the *proved bound* exceeds $A$
(`analytic_scaling.py`: $\log_{10}(\alpha_{\rm bd}/A)\approx+2.4,+2.2,+2.1,+2.0$
at $\lambda=10^2,10^3,10^4,10^5$). The asymptotic statement is correct; its
effective content at feasible sizes is nil. Toy exact/greedy values (§H) are
far below the asymptotic bound for the usual crossover reason, not a
contradiction.

### C.4 Remarks

(i) *No contradiction with Thm M/M$^+$.* Applied to target $F$ with cover $U$,
Thm M needs pool $|X|-|U|>A(\sum B_i^*+1)$; here $X=U$ so the pool is $0$.
Thm M gives $\alpha>A$ for the *full* target $U$ from predecessors $\ge2|U|$;
thinning the target to $F$ removes edges, so $\alpha(G(X,F))\ge\alpha(G(X,U))$ —
the lower bound for $U$ does not transfer, and the cheapness of $X=U$ for $F$
exploits exactly the empty pool. (ii) *Per-occurrence variant:* if retention
were per AP occurrence then unioned, a point of multiplicity $r$ would be
retained with probability $1-(2/3)^r\ge1/3$; the per-tuple avoidance probability
in C.2 would only decrease, and $|F|/|X|$ would exceed $1/3$ by overlaps
(fraction $O(A^{-6})$ of $U$). The brief's distinct-integer reading is used;
the variant would not break C.2. ∎

## D. Metric package (i)–(v) for $(X,F)$ [Claims 4(i)–(v) checked individually]

### D.1 (ii) maxgap, whp

Consider I$_1$'s points in order, retention flags iid. Whp no $L_0:=\lceil20\lambda\rceil$
consecutive I$_1$ points are all deleted: $\le M_1$ windows, each probability
$(2/3)^{L_0}\le e^{-20\lambda\log(3/2)}\approx e^{-8.1\lambda}$; union
$\le Ne^{-8.1\lambda}\to0$ ($N<e^\lambda$). (The same holds simultaneously in
every AP$_j$: total windows $\le\sum M_j\le kN/P\le N$ eventually.) Hence
consecutive retained I$_1$ points differ by $\le(L_0)p_1\le(20\lambda+1)2P$,
and ${\rm maxgap}(F)$ is at most that (other APs only add points).
Budget: $(A+1)^{t_R}\ge A^{t_R}\ge A^8$ ($t_R\ge8$ for $A\ge2$), and
$(20\lambda+1)2P/A^8\le O(\lambda k/A^2)=O(1/(C_0^2\lambda^4\log\lambda))\to0$.
So (ii) holds whp. **[Correction]** it fails for exceptional outcomes (an
unbroken deletion run of length $\gg\lambda$); (i)–(ii) are whp statements
about $F$, unlike for the unthinned $U$ where AP$_1$ alone gives them
deterministically [MULTIMODULUS §1.1].

### D.2 (i) span, whp

On the same no-long-run event, the first retained I$_1$ point is
$\le1+p_1L_0$ and the last is $\ge N-2p_1-p_1L_0$ (last AP$_1$ point $\ge N-p_1+1$),
so ${\rm span}(F)\ge N-O(\lambda P)\ge N-2(A+1)^{t_R}$ eventually by D.1's margin.

### D.3 (iii)

§B.

### D.4 (iv) $W(F)\le{\rm thr}$ [deterministic; brief's monotonicity direction verified]

$F\subseteq U$ restricts the simplex: $\min_{p\text{ on }F}E(p)\ge\min_{p\text{ on }U}E(p)$,
so $W(F)=1/\min_F\le1/\min_U=W(U)$. ✓ (direction as brief states).

**Lemma U1** [Reproved here; MULTIMODULUS §2.1]: partition $U$ disjointly into
$C_1,\dots,C_k$ ($C_j={\rm AP}_j\setminus\bigcup_{i<j}{\rm AP}_i$). For any $p$,
$p*p=\sum_{a,b}\alpha_a\alpha_b(p_a*p_b)\ge\sum_a\alpha_a^2(p_a*p_a)$ pointwise
(all terms $\ge0$ — cross terms *increase* $E$, dropping them lower-bounds $E$,
which upper-bounds $W$; the brief's direction here is correct), so
$E(p)\ge\sum_a\alpha_a^4E(p_a)\ge\sum_a\alpha_a^4e_a^*$ with $e_a^*=1/W(C_a)$,
minimized at $(\sum_aW_a^{1/3})^{-3}$ (Lagrange). Hence
$W(U)\le(\sum_jW(C_j)^{1/3})^3$.
Now $W(C_j)\le|C_j+C_j|\le|{\rm AP}_j+{\rm AP}_j|\le2|{\rm AP}_j|-1\le4N/P$
(Cauchy: $\sum q^2\ge1/|{\rm supp}\,q|$; AP$_j$+AP$_j$ is an AP of length
$2M_j+1$). So $W(F)\le W(U)\le k^3(4N/P)^{1/3\cdot3}=4k^3N/P$, and

$$
\frac{W(F)}{\rm thr}\le\frac{4k^3N/P}{N/(8A^2)}=\frac{32k^3A^2}{P}\le\frac{32k^2}{A^4}\to0
\qquad(P\ge kA^6),
$$

since $k^2/A^4=(\lambda/\log\lambda)^2/(C_0^4\lambda^{12})\to0$. Note
$W(U)=\Theta(k^2|U|)$ would also hold via Thm U2 (cross terms $O(1/N)$,
MULTIMODULUS §2.2), but only the upper bound $\lesssim k^3N/P\asymp k^2|U|$ is
needed for (iv); cross terms are irrelevant to this direction.

### D.5 (v) $D_{\rm low}(F)>D_0$ [whp; route corrected]

$D_{\rm low}(F)\ge D_{\rm unif}(F)$ [Quoted §0]. We prove whp
$E_{\rm unif}(F)\le C_E/(k^2n)$, hence $D_{\rm unif}\ge k^2/C_E\to\infty$
($k=\lambda/\log\lambda\to\infty$), so (v) for every fixed $D_0$ eventually.

*Components.* $C_j^\bullet$ = I$_j$ disjointified (smallest containing $j$);
$F_j=F\cap C_j^\bullet$ is a $1/3$-thinning of $C_j^\bullet$.
$|C_j^\bullet|\ge|I_j|-\sum_{i<j}|I_i\cap I_j|\ge N/(4p_j)$ eventually
($|I_j|\ge N/p_j-1$; overlaps $\le(N/p_j)(k/P)+k$, $k/P\le A^{-6}$).
Mean of $|F_j|$ is $|C_j^\bullet|/3\ge N/(24P)$; Chernoff + union over $k$
($\log k\ll N/P$) gives whp for all $j$:
$|C_j^\bullet|/4\le|F_j|\le|C_j^\bullet|$, in particular
$|F_j|\ge N/(16p_j)$ and masses $\alpha_j=|F_j|/n\le32/k$
($|F_j|\le N/P$, $n\ge kN/(32P)$).

*Uniform energy (adapted from MULTIMODULUS §2.3, constants tracked loosely).*
With $q_{ab}$ the uniform$\,*\,$uniform convolution on $(F_a,F_b)$,
$E_{\rm unif}(F)=\sum_{a,b,c,d}\alpha_a\alpha_b\alpha_c\alpha_d\langle q_{ab},q_{cd}\rangle$,
all inner products $\ge0$.
Diagonal: $\sum_a\alpha_a^4E_{\rm unif}(F_a)\le\sum_a\alpha_a^4/|F_a|
\le C/(k^2n)$ ($E_{\rm unif}(F_a)\le1/|F_a|$ since $\|q_{aa}\|_\infty\le1/|F_a|$;
conversion $P/(k^3N)\le1/(k^2n)$ via $n\le kN/P$).
Off-diagonal inner products $\le C_{\rm off}/N$ with absolute $C_{\rm off}$
(explicit tracking: cross-form $\|q_{ab}\|_\infty\le512/N$ for $a\ne b$ by CRT
$r_{ab}(s)\le N/(p_ap_b)+1$; self–self $\langle q_{aa},q_{cc}\rangle\le768/N$ by
$\|q_{cc}\|_\infty$ times the class-mod-$p_ap_c$ mass of $q_{aa}$; any inner
product involving a cross form $\le\|q_{ab}\|_\infty$). Coefficient sum of
off-diagonal terms $\le1$, so off-diagonal total $\le C_{\rm off}/N\le
C_{\rm off}/(k^2n)$ eventually ($k^2n/N\le k^3/P=k^2/A^6\to0$).
Total: $E_{\rm unif}(F)\le C_E/(k^2n)$ whp for an absolute $C_E$ (crude tracking
gives $C_E\le4\times10^7$; only absoluteness is used). ∎ (v)

**[Correction — brief's $81E_{\rm unif}(U)$ route].** Of the brief's identity
"$E[r_F(s)^2]\le\frac13\cdot\frac23r_U+\frac19r_U^2$": for fixed $s$ the
representation pairs form a matching, so the *off-diagonal* unordered count is
${\rm Bin}(N_{\rm off}(s),1/9)$ and the formula is right there; but diagonal
pairs ($x=y=s/2$) are retained with probability $1/3\ne1/9$, ordered counts
double off-diagonal terms, the denominator $n^4$ is random (needs conditioning
on the §B concentration event), and passing from $\mathbb E\sum r_F^2$ to a whp
bound needs Markov (losing a factor $\omega(N)\to\infty$ slowly). Repaired:
$E_{\rm unif}(F)\lesssim \omega(N)\,E_{\rm unif}(U^\bullet)+O(\omega(N)/m^2)$ whp,
which still yields $D_{\rm unif}\gtrsim k^2/\omega(N)\to\infty$ (take
$\omega=\log N$; $k^2/\log N\asymp\lambda/(\log\lambda)^2$). The clean constant
$81$ is unjustified; the component proof above avoids the issue entirely and
is the proof recorded here. ∎

## E. Claim 5: (RP) for all moduli simultaneously [Proved here, whp]

Target (ML3REACH §1.2, §0 form): for all $m\ge1,\rho$,
$|F\cap(\rho\bmod m)|\ge N/[m\Pi]-1$, $\Pi=(2A+1)^{t_R}$.

*Trivial range.* If $m\ge N/\Pi$ the RHS is $\le0$. Assume $m<N/\Pi$
(the brief's "$m<N/\Pi$ suffices" is correct, with this threshold).

*Some $p_j\nmid m$.* If all $p_j\mid m$ then $\prod p_j\mid m$, so
$m\ge\prod p_j\ge P^k$ with $\log P^k=k\log P\ge(\lambda/\log\lambda)(6\log A)
=(18-o(1))\lambda$ (since $\log A=3\log\lambda+\log C_0$, $P\ge A^6$),
whereas $\log(N/\Pi)=\lambda-O((\log\lambda)^2)$: contradiction for large
$\lambda$ (indeed $\prod p_j>N$ eventually). Fix $j$ with $p_j\nmid m$; then
$\gcd(p_j,m)=1$ ($p_j$ prime), CRT gives one class mod $mp_j$, and
$L:=|I_j\cap(\rho\bmod m)|\ge N/(mp_j)-1-2\ge N/(mp_j)-3$
(full AP$_j$ count in $[N/(mp_j)-1,N/(mp_j)+1]$, minus $\le2$ endpoints).

*Thinning concentration, simultaneous.* $|F\cap I_j\cap\rho|\sim{\rm Bin}(L,1/3)$
(distinct integers, independent flags),
$\mu=L/3\ge\frac13(\Pi/(2P)-3)$ because $m<N/\Pi$ and $p_j\le2P$.
Chernoff: $P({\rm Bin}<\mu/2)\le e^{-\mu/8}$. Events over all
$j\le k$, $m<N/\Pi$, $\rho$: at most $k\sum_{m\le N}m\le kN^2$ events,
$\log(\text{count})\le3\lambda$ eventually. $\mu$ dominates:
$\log\Pi\ge t_R\log(2A)\ge\frac{4}{\ln2}(\ln2A)^2$, so
$\Pi/(2P)=\exp(\Omega((\log\lambda)^2))=\lambda^{\Omega(\log\lambda)}\gg\lambda$,
and $P(\text{any failure})\le\exp(3\lambda-\mu/8)\to0$.
On the good event, for the chosen $j$:
$|F\cap\rho|\ge L/6\ge N/(6mp_j)-1/2\ge N/(m\Pi)-1$
(last step: $\Pi\ge6p_j$ eventually, since $\Pi/P\to\infty$ superpolynomially).

Hence (RP) holds whp, simultaneously for all $m$. ∎
*Remark.* This is the thinned analogue of ML3REACH §1.4 / HCAP §4.3 (unthinned
AP union satisfies (RP) deterministically with margin $\Pi/p_i$); thinning
costs only the factor $1/6$ above, absorbed by $\Pi\gg P$. (RP) is a *necessary*
condition for chain reachability at $t_R$; satisfying it does not imply reachable (§G).

## F. The §7 (HCAP LG-extract) display with full cover $U$: holds, implication flawed as stated

HCAP §7 [Quoted]: LG-extract asks for a decomposition $F\subseteq F_{\rm AP}\cup D$
($F_{\rm AP}$ a union of AP classes mod pairwise coprime odd $p_i$, $D$ residual,
$\Gamma$ = #gaps of $D$ in $[1,N]$, $G_{\max}$ = max gap length,
$T_i(G)=A(1+\sum_{j\ne i}(G/(2p_ip_j)+1))$) with

$$
\frac{n-|D|}{\Gamma}>A\Bigl(\sum_iT_i(G_{\max})+1\Bigr)
\qquad\text{(\rm LG-extract display)}
$$

"then Thm LG gives $\alpha>A$ for every $|X|\ge2n$".
Thm LG itself [HCAP §2, Quoted] has hypothesis on the **pool**
$P=X\setminus F_{\rm AP}$:
$(|P|-|D|)/\Gamma>A(\sum_iT_i(G_{\max})+1)\Rightarrow\alpha(G(X,F_{\rm AP}\cup D))>A$.

**Apply literally with the full cover:** $F_{\rm AP}:=U$ (the $k$ classes mod
$p_j$; $p_j$ odd primes for large $P$), $D:=\varnothing$. Then
$\Gamma=1$ (one gap: $[1,N]$), $G_{\max}=N$, $T_i(N)=B_i^*$ (Thm M thresholds),
$\sum_iT_i(N)=A[k^2+\frac N2(S_1^2-S_2)]$, $S_1=\sum1/p_j\in[k/(2P),k/P]$,
$S_1\asymp A^{-6}$ (between $1/(4A^6)$ and $1/A^6$ with the loose
$P\le2kA^6$, in fact $\sim[1/(2A^6),1/A^6]$ since $P=\lceil kA^6\rceil$),
$S_2\le S_1/P\ll S_1^2$ ($S_2/S_1^2\asymp1/k$).
RHS $=A(\sum T_i+1)\asymp AN S_1^2/2$, i.e. between $(1-o(1))N/(32A^{10})$
and $N/(2A^{10})$ (the $Ak^2$ term is polylogarithmic in $N$, negligible).
LHS $=(n-0)/1=n\asymp|U|/3\asymp N/A^6$.
**Displayed inequality holds, by factor $\asymp A^4\to\infty$.**

**But the pool hypothesis fails for the cheap predecessor $X=U$:**
$P=X\setminus F_{\rm AP}=U\setminus U=\varnothing$, $(|P|-|D|)/\Gamma=0$.
For a general $|X|\ge2n$ the only pool guarantee is
$|P|\ge|X|-|F_{\rm AP}|\ge2n-|U|\approx2n-3n<0$: vacuous.
And indeed $\alpha(G(U,F))=o(A)$ by §C — a counterexample to the display's
literal implication "display $\Rightarrow\alpha>A$ for every $|X|\ge2n$".

**Diagnosis / repair.** The passage from display to pool needs
$|P|\ge n-|D|$, which follows from $|X|\ge2n$ only under the missing hypothesis
$|F_{\rm AP}|\le n+|D|$ (in HCAP's application to $F^{\rm 2lvl}$ the backbone
satisfies $F_{\rm AP}\subseteq F$, hence $|F_{\rm AP}|\le n$ — silently used
in HCAP §3's "$|P|\ge n$"). Here $F\subsetneq U$, $|U|\approx3n>n$, and no
backbone of full AP classes contained in $F$ exists (each AP$_j$ meets $F$ in
only $\approx1/3$ of its points). ML3REACH §4.2's reach-extract avoided this
by requiring $|U|<2n$ explicitly (for the natural cover here $|U|\approx3n$,
fails). **Repaired display:** $(2n-|F_{\rm AP}|-|D|)/\Gamma>A(\sum T_i+1)$
with $2n-|F_{\rm AP}|-|D|>0$ required. This flaw is in the §7 display read as a
standalone sufficient condition, **not** in Thm LG/Thm M proofs, whose pool
hypotheses are correct and whose hypotheses are simply not met here. It is the
same oversized-cover phenomenon as ★★ extraction requiring $|U|<2n$:
a cover three times the target can serve as its own cheap predecessor.

## G. Conclusion: what follows and what does not

**Simultaneous whp package.** Intersecting the whp events of §B (sizes),
§C (no bad tuple), §D.1–D.2 (no long deletion run), §D.5 (component sizes),
§E (RP class concentration) — finitely many, each complement $\to0$ — plus the
deterministic §§A, D.4: whp, simultaneously,

- $F\subseteq{\rm Mid}^{\rm dist}(X)$, $X=U$, $|X|/|F|\to3\in[2,4]$;
- $\alpha(X,F)=o(A)$, in fact $\alpha\le8k\lceil12\lambda\rceil^2$;
- $F$ satisfies (i)–(v) with $D_{\rm low}(F)\ge D_{\rm unif}(F)\ge k^2/C_E\to\infty$;
- $F$ satisfies (RP) at loss $\Pi=(2A+1)^{t_R}$ for every modulus $m$.

So the static metric package $+$ (RP) does **not** preclude a genuine cheap
one-step predecessor: $X=U$ is one, with ratio $\to3$ and $\alpha=o(A)$.
This differs from the pure AP union (Thm M: every predecessor of size $\ge2n$
has $\alpha>A$) and from MIXEXTRACT's family (Thm M$^+$ crude mode): thinning
to $1/3$ makes the cover $3\times$ the target, putting the predecessor inside
the cover where capacity pool arguments are vacuous (§F).

**What does not follow.** (1) *Not a chain from $[N]$.* $X=U$ is not shown
reachable from $[N]$ by $t_R-1$ cheap steps; moreover $U$ as a *target* is
one-step unreachable from every predecessor of size $\ge2|U|$ by Thm M
(MULTIMODULUS §3.2, cover $=$ itself, pool $\ge|U|\gg A\sum B_i^*$), so $U$
cannot be the layer before $F$ in a ratio chain either. (2) *Not a refutation
of ML3-min / retention (R)*, which concern $F_{t_R}$ reachable from $[N]$:
the last step being possible from *some* $X$ (here $U$) does not produce the
preceding $t_R-1$ steps. (3) *No conflict with HCAP*: HCAP's Thm LG/HCap
concerns $F^{\rm 2lvl}$ (backbone $\subseteq F$); §F only flags the literal
§7 display's missing oversize hypothesis. ML3-min remains open at
ML3-reach-extract/LG-extract (repaired form, §F) exactly as in ML3REACH §4.2 /
HCAP §7 — now with an explicit warning that any extraction used there must
carry the $|F_{\rm AP}|\le n+|D|$ (resp. $|U|<2n$) side condition, since the
thinned family satisfies every other displayed inequality with the full cover.

## H. Numerics [Toy]/[Numerical-exact] (supporting only; proofs above are load-bearing)

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755,
seed 20261215). **Toy caveats (inherited):** literal $A=C_0\lambda^3$,
$P=kA^6$ at toy $N$ give $P\gg N$ and ${\rm thr}<1$; toy primes are free
($\sim101$ or $\sim1009$), densities constant. Greedy $\alpha$ values are
rigorous lower bounds only (verified independent sets); CP-SAT status is
reported verbatim and is exact only where OPTIMAL.

**Toy family** (`scripts/toy_family.py` → `results/toy_family.json`):
claim-1 check exact on all cases (every $F$ point has $\pm p_j$ neighbours in $X$).

| case | $|X|$ | $|F|$ | $|F|/|X|$ | $D_{\rm unif}(F)/k^2$ | $D_{\rm unif}(X)/k^2$ | greedy $\alpha_{\rm lb}$ | CP-SAT |
|---|---|---|---|---|---|---|---|
| tiny $N{=}2000$, $p\sim101$, $k{=}4$ | 75 | 24 | 0.320 | 0.60 (crossover: one component has $|F_j|=1$) | 0.75 | 35 | **OPTIMAL $\alpha=37$** |
| small $N{=}20000$, $p\sim101$, $k{=}4$ | 756 | 267 | 0.353 | 2.14 | 0.98 | 69 | FEASIBLE bracket $[90,101]$ (60 s, not optimal) |
| medium $N{=}120000$, $p\sim101$, $k{=}4$ | 4513 | 1486 | 0.329 | 2.81 | 0.98 | 112 | — |
| medium2 $N{=}240000$, $p\sim1009$, $k{=}5$ | 1176 | 398 | 0.338 | 2.67 | 1.30 | 103 | — |

Patterns: ratio $\approx1/3$; $D_{\rm unif}(X)\approx k^2$ (factor $0.98$–$1.30$)
and $D_{\rm unif}(F)\approx(2$–$3)k^2$ at non-crossover scales — consistent with
§D.5 ($D_{\rm unif}(F)\asymp k^2$, constant not sharp). Span $\approx N$ and
maxgap $\ll N$ in all cases (e.g. medium: span $119689$, maxgap $590$).
(RP)-pattern diagnostic: $\min_\rho|F\cap\rho|>0$ for all tested
$m\in\{2,\dots,256\}$ at medium scale (min at $m=256$ is $2$; zeros appear only
at $m=1000$ where $n/m\approx1.5$ and the asymptotic requirement is vacuous at
toy $\Pi$): mechanism check only — the all-$m$ statement is §E's proof.
Greedy $\alpha_{\rm lb}$ values ($35$–$112$) lie below the toy scale
$k\lambda^2$ scale ($275$–$856$) but, as lower bounds with vacuous asymptotic
constants (§C.3), certify nothing about cheapness; the tiny case's
OPTIMAL $\alpha=37$ is exact for that toy instance at ratio $|X|/|F|\approx3.1$,
a finite mechanism illustration of §C, not a parameter test.

**Analytic scaling** (`scripts/analytic_scaling.py` → `results/analytic_scaling.json`;
$C_0=1$, log$_{10}$ arithmetic, $\lambda=10^2$–$10^5$): window margins
$+14.1/+11.2$ dex rising to $+32.3/+29.1$ dex (§B); $\log_{10}(W_{\rm bd}/{\rm thr})
=-19.8\to-50.6$ (§D.4); $\log_{10}(\Pi/P)=492\to3028$ ((RP) margin, §E);
$\log_{10}(G/(P\lambda))=465\to2961$ ((i)/(ii) margin, §D.1);
$\log_{10}(\alpha_{\rm bd}/A)=+2.40\to+2.00$ (**crossover**, §C.3: bound beats
$A$ only at $\lambda\gtrsim e^{1152}$);
$\prod p_j$ vs $N$: $+778$ to $+772523$ dex (§E product step).

## Appendix: evidence and reproduction

- This file: `THINNED-AP.md`.
- Scripts: `scripts/toy_family.py` (construction, claim-1 exact check, FFT energies,
  RP-pattern diagnostics, graph build, greedy $\alpha_{\rm lb}$, CP-SAT),
  `scripts/analytic_scaling.py` (log$_{10}$ margins).
- Results: `results/toy_family.json`, `results/analytic_scaling.json`.
- Records: `records/2026-12-15-round8-thinned-ap-01.md`.
- Reproduce (from this folder): `python scripts/toy_family.py` (~2 min; the
  $N=20000$ CP-SAT case is time-capped at 60 s and may report a different
  FEASIBLE bracket under parallel nondeterminism — status is reported verbatim
  in the JSON); `python scripts/analytic_scaling.py` (seconds).
  Versions: Python 3.11.9, NumPy 2.4.6, OR-Tools 9.15.6755. Seed 20261215
  (`numpy.random.default_rng`); CP-SAT uses 8 workers (nondeterministic
  feasible solutions possible; OPTIMAL/FEASIBLE status and bounds are as reported).
- Retention: this note is the unique proof record for §§A–G; scripts/JSON are
  supporting evidence labelled [Toy]/[Numerical-exact] as in §H.
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round8-thinned-ap-01 | round8-thinned-ap | thinned AP family static one-step predecessor test? | claims 1-5 hold whp simultaneously (window worry refuted; (v) route and alpha constants corrected); X=U cheap predecessor exists but no chain from [N]; HCAP S7 display needs oversize side-condition | THINNED-AP.md | repaired LG-extract with |F_AP|<=n+|D| side condition`.
