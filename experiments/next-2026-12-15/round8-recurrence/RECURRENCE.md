# Round 8 Track C (2026-12-15): two-dimensional recurrence in chain time and fixed residue constraints

- **Track / scope:** `experiments/next-2026-12-15/round8-recurrence/` only.
  Paper mathematics (full rigor for the AP case and the odd-mask case) + light
  Python checks. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`;
  `round6-ml3reach/ML3REACH.md` ((RP) pullback per-modulus recurrence
  $y_i(\rho)\le 2a_i(y_{i+1}(\rho)+1)$, Thm M/M$^+$, HCap $\S4.3$ average-$D$-degree
  off by $\sqrt A$);
  `round5-mixextract/MIXEXTRACT.md` (mixed covers, $B_i^{\rm mix}$, AP-HIT);
  `round4-multimodulus/MULTIMODULUS.md` (Cap-PR per-modulus, Thm M);
  `round7-hcap/HCAP.md` (local-gap Thm LG: HCap $\alpha$-form proved);
  `historical/787-asymptotic-next/RANDOM-THINNING.md` $\S$B (reachable hybrid
  initial segment).
- **Labels:** [Proved here] complete paper argument. [Quoted] named sibling
  input (PNT prime intervals; RANDOM-THINNING $\S$B reachability).
  [Numerical-exact] exact finite computation in `scripts/`. [Toy] finite
  analogue, not literal $A=C\lambda^3$ asymptotics. [Proof outline] complete
  modulo the named routine CRT/lift count, spelled out in the text.
  [Open] named step not proved.

## Verdict summary

| Object | Verdict |
|---|---|
| Proposed AP recurrence $b(i,r)\le A[1+b(i+1,r)+(k-r)b(i,r+1)]$ (same $U$, all $i$; $b(i,r)=\max\lvert F_i\setminus U\cap\text{cell}\rvert$ over $r$-prime cells) | **[Proved here §1.2]**, for odd primes $p_j$, integral layers. The feared $U$-partner flaw is **not** a flaw for this definition: the graph is induced on $V=F_i\setminus U\cap\text{cell}$, so partners in $U\cap F_i$ are never counted; selected-prime $U$-midpoints vanish on nontrivial cells ($\rho_j\ne1$). For $p_j=2$ the same-cell step is false (§1.2, Remark; numerics §5). |
| Unrolling to $i=t$ ($b(t,r)=0$) or $r=R$ (product $>$ span, cell $\le1$) | **[Proved here §1.4]**. $\log B(0,0)\le R(\log A+\log k)+t\log A+o(\lambda)$. For family B ($k=\lceil A^{2/5}\rceil$, $P_0=\lceil kA^6\rceil$, $A=C\lambda^3$): exponent $\frac{\log A+\log k}{\log P_0}\to\frac{7}{32}$, so $b(0,0)\le N^{7/32+o(1)}$, contradicting $b(0,0)=\lvert[N]\setminus U\rvert\sim N$. The brief's $4/19$ is the rounded-parameter value ($\log k\approx\log\lambda$); with the exact R4/R5 exponents the honest value is $7/32$ (DP-sharp for this recurrence, §1.4). Either way $<1$: contradiction valid. Numerics §5: crossover at $\lambda=10^3$, bound $<\log N$ at $\lambda=10^4,10^5$. |
| Dyadic layers $F_i\subseteq 2^{-i}\mathbb Z$ | **[Proved here §1.5]** by fixed scaling $G_i=2^tF_i$ ($t$ = chain length), scaled targets $\tau_j=2^t\bmod p_j$, ambient span $2^t(N-1)$. $R$ increases by $O(1)$ levels, cost $o(\lambda)$. |
| Arbitrary masks $x\bmod m_j\in R_j$ (overlapping, noncoprime), $Q=\mathrm{lcm}$ | **Odd moduli: proved (§2.1)** with weights $w_j(S)=\max_\tau\lvert\{a\in R_j:a\equiv\tau\ (\gcd(Q_S,m_j))\}\rvert$. **All moduli: proved via doubled cells (§2.2)** with an extra factor $2$ per step and weights $w_j^*(S)$. Pruning: $m_j\mid Q_S\Rightarrow$ term drops for nontrivial cells. Laminar (dyadic) moduli collapse: $Q_S=2^{\max}$ (§2.4c). |
| Extraction certificate: backward cost $B(U)<\lvert F_0\setminus U\rvert\Rightarrow F_t\not\subseteq U$ | **[Proved here §2.3]** (DP/path-sum theorem, terminal-weighted form included). Tests: MIXEXTRACT family — certificate exists via $U=$APs (terminal-weighted) and via $U=$APs+block masks (§2.4a); $F^{\rm 2lvl}$ — AP-only terminal weighting **fails** (proved, §2.4b) but $U'=$APs+coarse periodic mask mod $\lceil A^{11}\rceil$ **succeeds** for chains from $[N]$ (§2.4b); reachable Phase-1 hybrid $F_h$ — **no certificate exists** (proved from reachability + soundness, §2.4c). No false positives. |
| ML3-min in general | **Still OPEN** at extraction (LG-extract, HCAP §7): recurrence proves *given-explicit-cover $\Rightarrow$ unreachable*, not *reachable $F_{t_R}$ satisfying (i)–(v) $\Rightarrow$ cover exists*. Strongest honest theorem is the restricted form (§3). |

Nothing here improves the unrestricted 1/13 bound. No completed cheap chain
is constructed.

---

## 0. Notation and chain setup

Chain $F_0=[N]=\{1,\dots,N\}$, $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$,
$0\le i<t$, $n_i=\lvert F_i\rvert$, $\lambda=\log(2N)$ (natural log),
$A=C\lambda^3$ ($C>0$ fixed), $a_i=\alpha(G(F_i,F_{i+1}))\le A$ where cheapness
is assumed. $G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff
$(x+x')/2\in Y$ (integer midpoint). $t_R=\lceil4\log_2(2A)\rceil$ as in
siblings; the recurrence theorem (§1) needs no ratio hypothesis and no
specific $t$ — $t$ enters only through the unrolling cost (§1.4).

**Integral vs dyadic.** §1 assumes integral layers $F_i\subseteq\mathbb Z$
(the sibling convention $\mathrm{Mid}^{\mathrm{dist}}$ = integer midpoints).
§1.5 removes this by scaling. **Maximal independent domination** (elementary):
in any finite graph, a maximal independent set $I$ dominates:
$V\subseteq\bigcup_{u\in I}(\{u\}\cup N(u))$, hence
$\lvert V\rvert\le\sum_{u\in I}(1+\deg(u))$; and $\lvert I\rvert\le\alpha(G)$.

Family B parameters (R4/R5): $k=\lceil A^{2/5}\rceil$,
$P_0=\lceil kA^6\rceil$, distinct primes $p_1,\dots,p_k\in[P_0,2P_0]$
[Quoted PNT], $U_j=\{x\in\mathbb Z:x\equiv1\pmod{p_j}\}$,
$U=\bigcup_{j=1}^kU_j$ (same $U$ at every layer). Write $\ell=\log\lambda$,
so $\log A=3\ell+\log C$, $\log k=\tfrac25\log A+o(1)$,
$\log P_0=6\log A+\log k+o(1)=\tfrac{32}{5}\log A+o(1)$.

## 1. The AP recurrence

### 1.1 Formalising $b(i,r)$

For $S\subseteq\{1,\dots,k\}$, $\lvert S\rvert=r$, and residues
$\rho=(\rho_j)_{j\in S}$, $\rho_j\in\mathbb Z/p_j\mathbb Z$, the **joint cell** is
$C(S,\rho)=\{x\in\mathbb Z:x\equiv\rho_j\pmod{p_j}\ \forall j\in S\}$
($C(\varnothing,\cdot)=\mathbb Z$). Cells for fixed $S$ partition $\mathbb Z$.
Define, for $0\le i\le t$, $0\le r\le k$,
$$b(i,r):=\max_{\lvert S\rvert=r,\ \rho}\ \bigl\lvert (F_i\setminus U)\cap C(S,\rho)\bigr\rvert,
\qquad b_{\mathrm{cell}}(i,S,\rho):=\bigl\lvert (F_i\setminus U)\cap C(S,\rho)\bigr\rvert.$$
In particular $b(0,0)=\lvert[N]\setminus U\rvert$ and
$b(i,r)\le b(i,r-1)$ (refinement). Note $b$ counts only points **outside $U$**;
this choice is load-bearing (§1.2, flaw resolution).

### 1.2 Theorem (AP recurrence) [Proved here]

**Theorem 1.** *Let $p_1,\dots,p_k$ be distinct **odd** primes,
$U=\bigcup_j\{x\equiv1\ (p_j)\}$, $F_0,\dots,F_t$ an integral chain with
$a_i\le A$ for $i<t$. Then for all $i<t$, $0\le r\le k$,*
$$b(i,r)\ \le\ A\bigl[\,1+b(i+1,r)+(k-r)\,b(i,r+1)\bigr],$$
*with the convention $b(i,k+1):=0$ (the $(k-r)$ term is $0$ at $r=k$).*

*Proof.* Fix $S$, $\rho$, $r=\lvert S\rvert$, and put
$V=(F_i\setminus U)\cap C(S,\rho)$.

*Trivial cells.* If $\rho_j=1$ for some $j\in S$ then $C(S,\rho)\subseteq U_j\subseteq U$,
so $V=\varnothing$. Assume henceforth **nontrivial**: $\rho_j\ne1$ for all $j\in S$.

*Domination.* Let $G_i[V]$ be the graph $G(F_i,F_{i+1})$ induced on $V$, and $I$
a maximal independent set in $G_i[V]$ (greedy). Then $I$ is independent in
$G(F_i,F_{i+1})$, so $\lvert I\rvert\le a_i\le A$, and every $v\in V\setminus I$
has a neighbour in $I$ **within $V$** (maximality in the induced graph). Hence
$$\lvert V\rvert\ \le\ \sum_{u\in I}\bigl(1+\deg_V(u)\bigr)
\ \le\ A\bigl[1+\max_{u\in V}\deg_V(u)\bigr]. \tag{1.1}$$

*Degree split.* Fix $u\in V$; neighbours $x\in V$, $x\ne u$, have integer midpoint
$z=(u+x)/2\in F_{i+1}$, and $x\mapsto z$ is injective for fixed $u$.
Both $u,x$ lie in $C(S,\rho)$.

- **Case $z\notin U$.** For $j\in S$: $2z=u+x\equiv2\rho_j\pmod{p_j}$; $p_j$ odd
  gives $z\equiv\rho_j\pmod{p_j}$. Thus $z\in C(S,\rho)$ (midpoint stays in the
  same $S$-cell — this is where oddness is used). Such partners inject into
  $(F_{i+1}\setminus U)\cap C(S,\rho)$, count $\le b(i+1,r)$.
- **Case $z\in U$.** Let $j^*(z)=\min\{j:z\equiv1\ (p_j)\}$ (canonical label).
  - $j^*\in S$: impossible. Indeed $z\equiv\rho_{j^*}\pmod{p_{j^*}}$ (same cell)
    and $z\equiv1$, forcing $\rho_{j^*}=1$, contrary to nontrivial. Count $0$.
  - $j^*=j\notin S$: $x=2z-u$, so $x\equiv2\cdot1-u\pmod{p_j}=:\sigma_j(u)$,
    a *fixed* residue given $u$; also $x\in C(S,\rho)$. Hence $x$ lies in the
    single refined cell $C(S\cup\{j\},(\rho,\sigma_j(u)))$, and
    $x\in F_i\setminus U$. Count $\le b_{\mathrm{cell}}(i,S\cup\{j\},(\rho,\sigma_j(u)))
    \le b(i,r+1)$.

Summing over the $k-r$ choices of $j\notin S$:
$\deg_V(u)\le b(i+1,r)+(k-r)b(i,r+1)$. With (1.1) and maximising over cells
(trivial cells contribute $0\le$ RHS) the theorem follows. $\square$

**Flaw resolution (the $U$-partner spot).** The brief worried: partners
$x'\in U\cap F_i$ (with midpoint in $F_{i+1}$) are not counted by $b(i,r+1)$,
which counts only $F_i\setminus U$. That worry applies to an induction on the
*whole* cell $F_i\cap C(S,\rho)$ — which would indeed need an auxiliary
$c(i,r)=\max\lvert F_i\cap U\cap\text{cell}\rvert$ system. It does **not** apply
here: $b(i,r)$ counts $V=F_i\setminus U\cap\text{cell}$ only, the independent
set is maximal **inside $V$**, domination needs only neighbours inside $V$,
and every partner counted in $\deg_V$ satisfies $x\in V\subseteq F_i\setminus U$
by definition. $U$-points of $F_i$ are simply never in the graph. The second
potential leak — $U$-midpoints labelled by a *selected* prime $j\in S$ — is
killed by nontriviality ($\rho_j\ne1$), not by a counting term. Both leaks are
closed by the definition of $b$; no $b'$/$c$ system is needed. (Numerics §5:
$51{,}392$ exhaustive degree checks, $0$ violations, worst ratio $1.0000$.)

*Remark (oddness necessary).* For $p=2$: $1,3$ are in the same mod-2 cell but
midpoint $2$ is not ($2\not\equiv1$). For mask modulus $4$, residue $0$:
$0,4$ midpoint $2\not\equiv0$. So Theorem 1 as stated is **false** for even
primes/moduli; §2.2 gives the doubled-cell repair. Numerics Part 2 checks
both counterexamples.

### 1.3 Boundaries

- **Time:** if $F_t\subseteq U$ then $b(t,r)=0$ for all $r$.
- **Space:** if $\prod_{j\in S}p_j>\mathrm{span}(F_i)$ (span $=\max-\min$ over the
  ambient interval; $\le N-1$ integral case) then $C(S,\rho)$ contains at most
  one integer of the ambient interval, so $b(i,r)\le1$ for every $i$.
  Let $P_{\min}=\min p_j$ and $R=\min\{r:P_{\min}^{\,r}>\mathrm{span}\}$ (product of
  the $r$ smallest primes is $\ge P_{\min}^r$). Then $b(i,R)\le1$ for all $i$
  (provided $R\le k$; in family B, $R\approx\lambda/\log P_0\ll k\approx\lambda^{6/5}$
  for large $\lambda$). Stop unrolling at $r=R$ with value $1$ ("horizontal term
  is zero" in the brief's language is the $b(t,r)=0$ boundary; the spatial
  boundary contributes $1$ per path, §1.4).

### 1.4 Unrolling and the correct exponent

Define $B(i,r)$ by $B(t,r)=0$ ($r<R$), $B(i,R)=1$, and for $i<t$, $r<R$,
$B(i,r)=A+A\,B(i+1,r)+A(k-r)B(i,r+1)$ (with $B(t,R):=1$, an upper bound).
Backward induction on $(t-i)+(R-r)$ gives $b(i,r)\le B(i,r)$ (Theorem 1 +
boundaries; successors have strictly larger $i+r$).

**Path-expansion lemma.** $B(i,r)$ equals the sum over all V/H-path prefixes
from $(i,r)$ of (source $A\times$ path weight) plus the sum over complete
paths to a boundary of (path weight $\times$ boundary value), where a vertical
step has weight $A$ (multiplicity $1$) and a horizontal step at level $s$ has
weight $A(k-s)$. *Proof:* induction on remaining steps: expand one step of the
DP definition and substitute the expansions of successors; boundary nodes are
the empty path. $\square$

Hence, with $\tau_{\max}=1$ (all boundary values $\le1$ in the $F_t\subseteq U$
case), number of V/H prefixes $\le(t+R+1)2^{t+R}$ (sum of $\binom{v+h}{v}$),
max path weight $\le A^{t+R}\prod_{s<R}(k-s)\le A^{t+R}k^R$:
$$\log B(0,0)\ \le\ \log\bigl(2(t+R+1)\bigr)+(t+R)\log2+(t+R+1)\log A+R\log k. \tag{1.2}$$
Crucially the horizontal factor is $A(k-r)$ **including the $A$**: a path to
$(t,R)$ has exactly $t$ vertical and $R$ horizontal steps in any order, cost
$A^{t+R}\prod_{r<R}(k-r)$, and the DP value $B(0,0)$ is *at least* this one
path's contribution — so (1.2) is sharp up to the $2^{t+R}$ interleaving count
for the recurrence itself.

Now $R\le \log(\mathrm{span})/\log P_{\min}+1$ and $\log(\mathrm{span})\le\lambda$:
$$\log B(0,0)\ =\ R\bigl(\log A+\log k\bigr)+t\log A+O\bigl((t+R)\log2+\log(t+R)+\log A\bigr).$$
Family B scalings: $t\le t_R=O(\log A)=O(\ell)$, so $t\log A=O(\ell^2)=o(\lambda)$;
$R=O(\lambda/\ell)$, so $R\log2=o(\lambda)$. The main term is
$R(\log A+\log k)\approx\lambda\cdot\frac{\log A+\log k}{\log P_0}$ with
$$\frac{\log A+\log k}{\log P_0}\ \longrightarrow\ 
\frac{1+\tfrac25}{6+\tfrac25}=\frac{7}{5}\cdot\frac{5}{32}=\frac{7}{32}\approx0.2188.$$
**Corrected exponent: $b(0,0)\le\exp\bigl((\tfrac{7}{32}+o(1))\lambda\bigr)=N^{7/32+o(1)}$**
(since $\log N=\lambda-\log2$). In particular $b(0,0)\le N^{1/4}$ for large $N$.

*On the brief's $4/19$.* $4/19\approx0.2105$ comes from the rounded values
$\log P_0\approx19\ell$, $\log(Ak)\approx4\ell$ (i.e. $\log k\approx\ell$).
With the exact sibling definitions $k=\lceil A^{2/5}\rceil$ ($\log k\approx1.2\ell$)
and $P_0\approx kA^6$ ($\log P_0\approx19.2\ell$), the ratio is
$4.2/19.2=7/32$. By the path lower bound above, *this recurrence unrolling*
cannot prove an exponent $<7/32$ under these definitions (the true $b$ could
still be smaller; the DP equality solution is $\asymp N^{7/32+o(1)}$).
Both $4/19$ and $7/32$ are $<1$, so the contradiction is unaffected:
$b(0,0)=\lvert[N]\setminus U\rvert\ge N-\sum_j(N/p_j+1)\ge N(1-k/P_0-k/N)=N(1-o(1))
\gg N^{7/32+o(1)}$. **Therefore no cheap chain ($a_i\le A$, $t\le t_R$ steps)
from $[N]$ can end inside $U$ in family B** — for large $N$. (This is weaker
than Thm M's one-step statement from arbitrary $X$, $|X|\ge2n$; its value is
as the $r=0$ special case of the general machinery of §2.)

### 1.5 Dyadic scaling [Proved here]

Suppose instead $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$ in $\mathbb Q$,
so $F_i\subseteq 2^{-i}\mathbb Z\cap[1,N]$. Fix the chain length $t$ and scale
by the **fixed** factor $2^t$: $G_i=2^tF_i\subseteq\mathbb Z\cap[2^t,2^tN]$.
Scaling by $2^t$ (same factor all layers) preserves sizes, midpoints
($z=(x+y)/2\in F_{i+1}\iff 2^tz=(2^tx+2^ty)/2\in G_{i+1}$), and
$\alpha(G(G_i,G_{i+1}))=\alpha(G(F_i,F_{i+1}))\le A$.

Target: if $F_t\subseteq U$ (dyadic sense $x\equiv1\pmod{p_j}$ in
$\mathbb Q/p_j\mathbb Z$), put $\widetilde U=\bigcup_j\{y:y\equiv2^t\pmod{p_j}\}$,
i.e. scaled targets $\tau_j\equiv2^t\pmod{p_j}$. Then $G_t\subseteq2^tU\subseteq\widetilde U$
($\widetilde U$ may be larger than $2^tU$; only $G_t\setminus\widetilde U=\varnothing$
is needed). Define $\tilde b(i,r)$ for $G_i,\widetilde U$ exactly as in §1.1.
Theorem 1's proof is verbatim with targets $\tau_j$: nontrivial means
$\rho_j\ne\tau_j$ ($j\in S$); same-cell uses $p_j$ odd; partners via
$\widetilde U_j$ ($j\notin S$) land in the refined cell
$\sigma_j=2\tau_j-u\bmod p_j$. Ambient span is now $2^t(N-1)$, so
$R_t=\lfloor\log(2^t(N-1))/\log P_{\min}\rfloor+1$ satisfies
$R_t-R\le t\log2/\log P_{\min}+1=O(1)$ (since $t=O(\ell)$, $\log P_{\min}\asymp\ell$),
adding $O(\log A+\log k)=o(\lambda)$ to (1.2). Exponent unchanged.
(Scaling by $2^i$ per layer would mismatch midpoints and is **not** used.)
Numerics: $R_t=R$ or $R+1$ at $\lambda=10^3,10^4,10^5$ (§5).

---

## 2. Generalisation: arbitrary masks

### 2.1 Odd moduli [Proved here]

Let $U_j=\{x\in\mathbb Z:x\bmod m_j\in R_j\}$, $R_j\subseteq\mathbb Z/m_j\mathbb Z$
nonempty, $m_j$ **odd**, $U=\bigcup_{j=1}^kU_j$ (masks may overlap, need not be
coprime). For $S\subseteq[k]$ let $Q_S=\mathrm{lcm}_{j\in S}m_j$ ($Q_\varnothing=1$)
and cells $C(S,\rho)=\{x:x\equiv\rho_j\ (m_j),j\in S\}$ (a class mod $Q_S$ if
compatible, else empty). Define
$$b(i,S)=\max_{\rho}\bigl\lvert(F_i\setminus U)\cap C(S,\rho)\bigr\rvert,\qquad
d_{j,S}=\gcd(Q_S,m_j),\qquad
w_j(S)=\max_{\tau\bmod d_{j,S}}\bigl\lvert\{a\in R_j:a\equiv\tau\ (d_{j,S})\}\bigr\rvert.$$

**Theorem 2 (odd masks).** *For $i<t$,*
$$b(i,S)\ \le\ A\Bigl[1+b(i+1,S)+\sum_{j\notin S}w_j(S)\,b(i,S\cup\{j\})\Bigr].$$

*Proof.* Per cell $C=C(S,\rho)$, $V=(F_i\setminus U)\cap C$; trivial if
$\rho_j\in R_j$ for some $j\in S$ (then $C\subseteq U_j$). Induce on $V$ as in
§1.2. For $u\in V$, $x\in V$ neighbour with midpoint $z\in F_{i+1}$:

- $z\notin U$: each $m_j$ ($j\in S$) odd $\Rightarrow z\equiv\rho_j\ (m_j)$, so
  $z\in C$; count $\le b(i+1,S)$.
- $z\in U$, canonical $j^*=j$: $j\in S$ impossible (as above, $\rho_j\notin R_j$).
  $j\notin S$: write $a=z\bmod m_j\in R_j$, $\sigma:=x\bmod m_j=2a-u\bmod m_j$.
  The system $x\equiv\rho\ (Q_S)$, $x\equiv\sigma\ (m_j)$ is solvable iff
  $\sigma\equiv\rho\ (d_{j,S})$ (CRT, noncoprime case). Since $u\equiv\rho\ (d_{j,S})$,
  this is $2a\equiv2\rho\ (d_{j,S})$, i.e. $a\equiv\rho\ (d_{j,S})$ ($d_{j,S}$ odd).
  The number of such $a$ is $\le w_j(S)$; distinct $a$ give distinct $\sigma$
  ($2$ invertible mod $m_j$); partners for fixed $a$ lie in the single refined
  cell $C(S\cup\{j\},(\rho,\sigma))$, count $\le b(i,S\cup\{j\})$.
  If for the given $\rho$ **no** $a\in R_j$ satisfies $a\equiv\rho\ (d_{j,S})$,
  the $j$-partners are $0$ (the aggregated $\max$ weight $w_j(S)$ is a safe
  upper bound over cells).

Summing gives the claim. $\square$

*Pruning.* If $m_j\mid Q_S$ then $d_{j,S}=m_j$ and $\rho\bmod m_j\notin R_j$ on
nontrivial cells, so the compatible-$a$ count is $0$: the $j$-term **drops**
(per-cell; hence also in the aggregated inequality). AP case: $|R_j|=1$,
$d_{j,S}=1$ for $j\notin S$ (distinct primes), $w_j=1$, recovering Theorem 1.

### 2.2 Arbitrary moduli via doubled cells [Proved here]

For general $m_j$ (even allowed) fix residues mod $2m_j$:
$\widetilde C(S,\tilde\rho)=\{x:x\equiv\tilde\rho_j\ (2m_j),j\in S\}$, modulus
$L_S=\mathrm{lcm}_{j\in S}(2m_j)=2Q_S$ ($S\ne\varnothing$; $L_\varnothing=1$).
$\tilde b(i,S)=\max_{\tilde\rho}\lvert(F_i\setminus U)\cap\widetilde C\rvert$.
Put $d^*_{j,S}=\gcd(2Q_S,m_j)$ and
$w_j^*(S)=\max_{\tau\bmod d^*}\lvert\{a\in R_j:2a\equiv2\tau\ (d^*)\}\rvert$.

**Theorem 3 (all moduli, doubled).**
$$\tilde b(i,S)\ \le\ A\Bigl[1+2\tilde b(i+1,S)+\sum_{j\notin S}2\,w_j^*(S)\,\tilde b(i,S\cup\{j\})\Bigr].$$

*Proof.* Nontrivial: $\tilde\rho_j\bmod m_j\notin R_j$ for $j\in S$, else cell
$\subseteq U$. Induce on $V$ in one lifted cell; maximal $I$ as before.
For $u,x$ in the cell and $j\in S$: $u\equiv x\equiv\tilde\rho_j\ (2m_j)$ gives
$2z\equiv2\tilde\rho_j\ (2m_j)$, hence $z\equiv\tilde\rho_j\ (m_j)$: $z$ lies in
the **coarse** cell mod $Q_S$. The coarse cell is the disjoint union of exactly
$2$ lifted cells (classes mod $2Q_S$ above a class mod $Q_S$), so $z\notin U$
partners count $\le2\tilde b(i+1,S)$ (factor $1$ if $S=\varnothing$).
$z\in U_j$ canonical: $j\in S$ impossible (nontrivial). $j\notin S$:
$a=z\bmod m_j\in R_j$, $\sigma=2a-u\bmod m_j$; compatibility with the lifted
cell mod $d^*_{j,S}$ is $2a\equiv2\tilde\rho\ (d^*)$ (same CRT computation);
number of $a$ $\le w_j^*(S)$; for fixed $a$, $x\bmod 2m_j$ lifting $\sigma$ has
$\le2$ choices and $x\bmod2m_s$ ($s\in S$) is fixed, so partners lie in $\le2$
refined lifted cells, each $\le\tilde b(i,S\cup\{j\})$ (grouping by $a$ is an
upper bound even if two $a$'s collide in $\sigma$ when $m_j$ is even).
Pruning $m_j\mid Q_S$ works as in §2.1 ($z\bmod m_j$ is forced $\notin R_j$).
Boundary: $L_S>\mathrm{span}\Rightarrow\tilde b\le1$. $\square$

The factor $2$ per step costs $2^{t+\#\text{horizontal}}$ along a path:
$\log$ overhead $(t+\#H)\log2$, negligible ($o(\lambda)$) whenever the number
of horizontal steps to the boundary is $O(\lambda/\log\lambda)$ (family B
regime) — but disastrous if a mask family forces $\gg\lambda$ horizontal steps
(e.g. $\sim N$ singleton masks, §2.4c).

### 2.3 Backward cost, path sum, extraction theorem [Proved here]

Fix a mask family $\mathcal U$ (odd case: Theorem 2; general: Theorem 3 with
$\tilde b$). Define the **backward cost** $B_{\mathcal U}(i,S)$ by backward
recursion on the DAG $(i,S)$: $B(t,S)=\tau(S):=b(t,S)$ (actual terminal
occupancy; $=0$ iff $F_t\subseteq U$ on that cell), $B(i,S)=1$ if $i<t$ and
$L_S>\mathrm{span}$ (spatial), else the Theorem 2/3 right-hand side with $B$ in
place of $b$. Backward induction gives $b(i,S)\le B_{\mathcal U}(i,S)$.

**Extraction theorem.** *If $B_{\mathcal U}(0,\varnothing)<b(0,\varnothing)$
(actual source uncovered count; $=\lvert[N]\setminus U\rvert$ in the odd
normalisation) then the assumed terminal occupancies $\tau(S)$ are impossible
for a cheap chain. In particular, if $F_t\subseteq U$ ($\tau\equiv0$) and
$B_{\mathcal U}(0,\varnothing)<\lvert F_0\setminus U\rvert$, no cheap chain from
$F_0$ ends in $U$.*

**Path-sum bound.** Expanding the recursion (induction as in §1.4):
$B_{\mathcal U}(0,\varnothing)$ is a sum of source terms
$A\cdot\mathrm{wt}(\pi)$ over path prefixes $\pi$ and terminal terms
$\mathrm{wt}(\pi)\tau(S_\pi)$ over complete paths, where $\mathrm{wt}$ multiplies
$A$ (resp. $2A$) per vertical step and $A w_j$ (resp. $2Aw_j^*$) per horizontal
step adding mask $j$. Crudely,
$B_{\mathcal U}\le N_{\mathrm{pre}}\cdot W_{\max}\cdot\max(1,\tau_{\max})$
with $N_{\mathrm{pre}}$ = number of prefixes, $W_{\max}$ = max path weight.
**Terminal-weighted tolerated residual:** sufficient condition
$N_{\mathrm{pre}}W_{\max}(1+\tau_{\max})<b(0,\varnothing)$, with the sharper
per-endpoint form $\sum_{\pi\to(t,S)}\mathrm{wt}(\pi)\tau(S)$ used in §2.4
(paths to $(t,\varnothing)$ cost only $A^t$; paths refining first pay the
full $W_{\max}$). Residual mass $\tau_{\max}$ must beat $W_{\max}^{-1}$:
for family B, $\tau_{\max}\ll N^{1-7/32}$ crudely, and per-endpoint bounds
decide the tests below.

### 2.4 Tests on the sibling families

**(a) MIXEXTRACT family (R5).** $F=F_{\rm AP}\cup\bigcup_{t=1}^bI_t$,
$b\asymp\sqrt N/A^3$, block length $L=\lceil A^2\rceil<P_0$.

* $U=F_{\rm AP}$ only, terminal-weighted: $\tau(\varnothing)\le bL\le2\sqrt N/A$;
  for $|S|\ge1$, $Q_S\ge P_0>L$, so each block meets a cell in $\le1$ point and
  $\tau(S)\le b\le\sqrt N/A^3$. DP (§5): $\log B/\lambda=3.24,\,1.17,\,0.79$ at
  $\lambda=10^3,10^4,10^5$, limit $\tfrac12+\tfrac{7}{32}=0.719$ — certificate
  for large $N$ (crossover between $10^4$ and $10^5$). Conclusion:
  $F_t\not\subseteq U$ is *true* for this family (blocks lie outside), and the
  weighted form excludes any chain from $[N]$ ending with residual this small
  — consistent with R6-A one-step unreachability. No false positive: the
  recursion's $t_R$-step statement assumes $F_0=[N]$ ($b(0,0)\approx N$);
  applied at $t=1$ from an arbitrary predecessor $X$, $|X|\ge2n$, it needs
  $b_X(0,\varnothing)\ge n$ and returns the same exclusion (a DP proof of the
  crude-mode conclusion, not a contradiction).
* $U=$APs $+$ block masks: represent block $I_t$ as mask mod a prime
  $M_t>N$ ($M_t$ odd, $\ne p_j$), $R_t=I_t$ ($|R_t|=L$). On $[1,N]$ this class
  is exactly $I_t$, so $F\subseteq U$, $\tau\equiv0$. $w_t= L$ ($d=1$),
  $\sum_t w_t=bL$. One block step reaches the spatial boundary ($M_t>N\ge$span).
  DP: $\log B/\lambda=3.28,\,1.18,\,0.79$ — same limit $0.719$, certificate
  for large $N$.

**(b) Two-level family $F^{\rm 2lvl}$ (R6 §3.4).** Fine blocks length
$L_f=\lceil A^{9/2}\rceil<P_0$, count $b_c\asymp N/A^{11}$, coarse slots
$\mathcal S=\lceil A^{11}\rceil$, $L_c=\lceil A^8\rceil$.

* $U=F_{\rm AP}$ only, terminal-weighted: **fails, provably.** The straight
  vertical path to $(t,\varnothing)$ contributes $A^t\tau(\varnothing)$ with
  $\tau(\varnothing)=\lvert D\rvert\asymp NA^{-13/2}$ and
  $A^t=\exp(\Theta(\ell^2))$: contribution$/N=\exp(\Theta(\ell^2)-\tfrac{13}{2}\cdot3\ell)\to\infty$.
  DP ratios $3.57,\,1.65,\,1.29$ ($>1$ at all tested $\lambda$, and $\to\infty$
  above $1$ along this term). AP-only extraction cannot certify $F^{\rm 2lvl}$.
* $U'=$APs $+$ **coarse periodic mask** mod $\mathcal S$ with
  $R_{\mathcal S}=\{1,\dots,L_c\}$: $U'$ contains the coarse superset $C\supseteq D$,
  so $F^{\rm 2lvl}\subseteq U'$, $\tau\equiv0$. Use Theorem 3 ($\mathcal S$ may be
  even/composite; $\gcd$ uncontrolled): $w_{\mathcal S}\le L_c$, $w_{p_j}\le1$.
  DP over $(i,\varepsilon,r)$ ($\varepsilon=$ coarse fixed?): ratios
  $3.05,\,0.72,\,0.30$, limit $7/32$ (extra $\log L_c=24\ell$ and $2^{t+R}$ are
  $o(\lambda)$). **Certificate exists for chains from $[N]$** for large $N$.
  This does not compete with HCAP Thm LG (one-step, arbitrary predecessor,
  stronger); it is a chain-form alternative using the coarse superset as a mask.
* Fine-block masks (each $I_t$ mod prime $>N$): $\sum w=\lvert D\rvert\asymp NA^{-13/2}$
  times $A^t$ — fails exactly as AP-only. Representation matters.

**(c) Phase-1 hybrid $F_h$ (reachable) and laminar masks.** $F_h$ from
RANDOM-THINNING §B is reached w.h.p. by a cheap chain ($F_0=[N]$, $h\approx
\ell/(2\log3)$ steps, $a_i=O(\lambda^3)$, integer layers). Natural mask covers
fail on cost: backbone points (density $\approx\lambda^{-1/2}$) as singleton
prime masks cost $\sum w\approx N/\sqrt\lambda$ and blocks cost
$w\approx N3^{-h}\approx N/\sqrt\lambda$ each, times $A^h=\exp(O(\ell^2))$:
$\log B\approx\lambda+1.365\ell^2-\tfrac12\ell>\lambda$ (script ratios
$1.06,1.01,1.002$). **In fact no certificate can exist:** if some mask union
$U\supseteq F_h$ had $B_U(0,\varnothing)<\lvert[N]\setminus U\rvert$, §2.3 would
contradict the §B chain [Quoted reachability]. The framework is sound on the
reachable family — extraction correctly fails there. *Laminar dyadic masks*
$m_j=2^{j}$: $Q_S=2^{\max_{j\in S}j}$; adding a smaller modulus after a larger
one is pruned (term $0$, §2.1/2.2), and the state collapses to $(Q_S,\rho)$.
One periodic dyadic mask ($|R|=L$, modulus $2^j$) behaves like the coarse mask
in (b) ($w=L$, even-modulus factor $2$); arbitrary-position intervals are not
one periodic mask and need many masks — cost multiplies. This is the
recurrence-language form of ML3REACH §3.3 laminar collapse.

## 3. Restricted theorem (strongest honest statement)

**Theorem R (AP case, [Proved here §§1–1.5]).** *Let $A=C\lambda^3$,
$k=\lceil A^{2/5}\rceil$, $P_0=\lceil kA^6\rceil$, $p_1,\dots,p_k$ distinct odd
primes $\ge P_0$, $U=\bigcup_j\{x\equiv1\ (p_j)\}$. Let $F_0=[N],\dots,F_t$
($t\le t_R$) be a cheap chain ($a_i\le A$), integral or dyadic (scaled §1.5),
with $F_t\subseteq U$. If*
$$(t+R)\log A+R\log k+(t+R)\log2+\log(2(t+R+1))<\log\lvert[N]\setminus U\rvert,
\qquad R=\min\{r:P_0^r>\mathrm{span}\},$$
*then contradiction; i.e. no such chain exists. The inequality holds for all
large $N$ (LHS $=(\frac{7}{32}+o(1))\lambda$, RHS $\sim\lambda$).*

**Theorem G (masks, [Proved here §2]).** *The same conclusion holds for any
fixed mask union $U=\bigcup_jU_j$ with $F_t\subseteq U$ (resp. terminal
occupancies $\tau(S)$) whenever the backward cost $B_{\mathcal U}(0,\varnothing)$
of §2.3 is $<b(0,\varnothing)$ — odd moduli via Theorem 2, arbitrary moduli via
Theorem 3. Minimal hypotheses: odd primes (AP case) or doubled cells (general);
$F_0$ uncovered mass large; $a_i\le A$; spatial boundary reached within the
mask family ($R\le k$ in the AP case).*

**Not proved / not claimed:** extraction of such a $U$ from (i)–(v)+(RP) for an
arbitrary reachable $F_{t_R}$ (LG-extract / ML3-min remains open, HCAP §7);
any statement about chains whose terminal layer is not covered by the given
$U$ beyond the terminal-weighted bound; improvement of the 1/13 bound.

## 4. Relation to prior rounds

- (RP) is the $r=1$, $U=\varnothing$-style shadow of Theorem 1: per-modulus
  pullback bounds predecessor counts **above** by successor counts; Theorem 1
  adds the horizontal (refinement) direction inside the uncovered set, at
  price $(k-r)$ per level. The $k$-AP countermodel to "(RP)+(i)–(v)
  contradictory" (ML3REACH §1.4) is *consistent* with Theorem R: that family
  satisfies (RP) yet is chain-unreachable — (RP) minima are met by different
  components, while $b(i,r)$ tracks uncovered points jointly.
- Thm M/M$^+$/LG are one-step statements from arbitrary predecessors
  ($|X|\ge2n$); §2.3 is a chain statement from a fixed source $[N]$. For
  MIXEXTRACT/$F^{\rm 2lvl}$ both routes exclude; neither route's cost bound
  subsumes the other's hypotheses.
- RANDOM-THINNING §B/C: the reachable hybrid initial segment ($h\ll t_R$) is
  not excluded (§2.4c) — the recurrence needs the full $t_R$-step cost to
  beat $\lvert F_0\setminus U\rvert$, and at $h$ steps with residual
  $\approx N/\sqrt\lambda$ it does not. No tension with §C's obstruction for
  independent thinning.

## 5. Numerics [Numerical-exact / Toy]

Scripts in `scripts/` (Python 3.11.9, seed 20261215). Caveats: toy checks
verify mechanisms at free small parameters, not literal asymptotics;
`path_cost.py` is exact log-arithmetic for the stated DP recursions at
$C=1$ (ceilings in $k,P_0$ tracked, $o(1)$-level effects ignored).

**Recurrence mechanism** (`recurrence_check.py` → `results/recurrence_check.json`):
Part 1 (odd APs $3,5,7,11$, $N=60$, 300 random $X,Y$): $51{,}392$ degree checks,
$0$ violations, worst $\deg/\text{bound}=1.0000$; $38{,}434$ domination checks,
$0$ violations; selected-prime $U$-partners $0$ (as proved). Part 2: even
counterexamples ($p=2$, $m=4$) confirmed. Part 3 (doubled cells, masks
$(4,\{0,1\}),(6,\{2,5\}),(9,\{1,4\})$): $10{,}296$ checks, $0$ violations.
Part 4 (toy integral chain $24\to12\to6$, primes $3,5,7$): exact
$\alpha_0=7,\alpha_1=8$ (branch-and-bound), recurrence checked $6$ times,
$0$ violations.

**Path costs** (`path_cost.py` → `results/path_cost.json`):

| $\lambda$ | $t_R$ | $R$ ($R_t$) | pred. $\frac{\log A+\log k}{\log P_0}$ | AP DP $\log B/\lambda$ | scaled DP | MIX AP-only | MIX blockmask | 2lvl AP-only | 2lvl coarse |
|---|---|---|---|---|---|---|---|---|---|
| $10^3$ | 124 | 8 (9) | 0.2188 | 2.806 | 2.838 | 3.236 | 3.277 | 3.570 | 3.055 |
| $10^4$ | 164 | 57 (58) | 0.2188 | 0.683 | 0.687 | 1.174 | 1.179 | 1.652 | 0.719 |
| $10^5$ | 204 | 453 (454) | 0.2188 | 0.293 | 0.294 | 0.792 | 0.793 | 1.289 | 0.300 |

($k=3982,63096,10^6$; $\log B_{\rm AP}=2806,6831,29318$ vs $\log N\approx999,9999,99999$;
hybrid singleton estimate ratios $1.061,1.011,1.002$, always $>1$.) Reading:
$\lambda=10^3$ is crossover ($t\log A\approx51\ell^2\gg\lambda$ terms dominate);
by $10^5$ every certificate predicted in §2.4 is $<\log N$ except the two
proved failures (2lvl AP-only, hybrid singleton). Ratios $\to7/32$ (AP/coarse)
and $\to0.719$ (MIX) as $\lambda\to\infty$ per §1.4/§2.4 analysis; the
$\ell^2/\lambda$ terms are why finite-$\lambda$ ratios exceed the limits.

## 6. Verdict

> **The proposed two-dimensional recurrence is PROVED for the AP case**
> (Theorem 1, odd primes; the $U$-partner objection is resolved by inducing
> on $F_i\setminus U$). **Unrolling gives exponent $7/32+o(1)$** under exact
> family-B definitions (brief's $4/19$ = rounded-parameter value; both $<1$,
> contradiction with $b(0,0)\sim N$ valid). **Dyadic scaling proved** (§1.5).
> **General masks:** odd-modulus weighted recurrence with
> $w_j(S)=\max_\tau|\{a\in R_j:a\equiv\tau\ (\gcd(Q_S,m_j))\}|$ proved;
> arbitrary moduli proved with doubled cells at factor-$2$ cost. **Extraction
> tests:** MIXEXTRACT — certificate exists (AP-terminal and block-mask forms);
> $F^{\rm 2lvl}$ — AP-only form provably fails, AP+coarse-mask form succeeds
> for chains from $[N]$; reachable hybrid — no certificate exists (soundness).
> **ML3-min remains OPEN** at LG-extract: this work proves
> *cover + backward cost $\Rightarrow$ unreachable*, not the extraction of a
> cover from (i)–(v)+(RP) for arbitrary reachable $F_{t_R}$.

## Appendix: evidence and reproduction

- This file: `RECURRENCE.md`.
- Scripts: `scripts/recurrence_check.py` (Parts 1–4 above),
  `scripts/path_cost.py` (DP path costs, terminal-weighted and coarse/block
  mask DPs).
- Results: `results/recurrence_check.json`, `results/path_cost.json`.
- Records: `records/2026-12-15-round8-recurrence-01.md` (AP recurrence +
  unrolling + dyadic), `-02.md` (general masks + extraction tests),
  `-03.md` (numerics).
- Reproduce (from this folder): `python scripts/recurrence_check.py` (~4 min);
  `python scripts/path_cost.py` (seconds). Versions: Python 3.11.9.
  Seed 20261215.
- Retention: this note is the unique proof record for §§1–4; scripts/JSON are
  supporting evidence labelled as in §5.
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round8-recurrence-01 | round8-recurrence | 2D recurrence b(i,r) in chain time x fixed residues? | AP recurrence proved (U-partner flaw resolved by inducing on F_i\U); unrolled exponent 7/32 (exact params; brief 4/19 rounded) <1 gives contradiction for AP-covered F_t; dyadic scaling proved; general masks: odd weights w_j(S) proved, even via doubled cells; extraction certificates: MIXEXTRACT yes, 2lvl coarse yes / AP-only no, reachable hybrid provably none; ML3-min open at LG-extract | RECURRENCE.md | LG-extract from (RP)+(i)-(v), or mask family with small backward cost covering a reachable F_{t_R}`.
