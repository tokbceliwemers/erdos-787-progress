# Round 7 Track R7-A (2026-12-15): HCap — the average-$D$-degree bound and the $\sqrt A$ gap

- **Track / scope:** `experiments/next-2026-12-15/round7-hcap/` only.
  Paper mathematics + light Python numerics. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`; `CURRENT_STATUS.md`;
  `round6-ml3reach/ML3REACH.md` ((RP) pullback invariant per-modulus closed recurrence
  $y_i(\rho)\le 2a_i(y_{i+1}(\rho)+1)$, Thm M$^+$ two-mode (gap+crude), $F^{\rm 2lvl}$ family,
  §4.3 HCap attempt open at the average-$D$-degree inequality off by exactly $\sqrt A$);
  `round5-mixextract/MIXEXTRACT.md` (mixed covers, $B_i^{\rm mix}$, AP-HIT);
  `round4-multimodulus/MULTIMODULUS.md` (Thm M heavy/spread, joint classes mod $2m_im_j$).
- **Labels:** [Proved here] complete paper argument (modulo quoted PNT for the primes
  $p_i$ and the standard Turán/Caro–Wei bound $\alpha(G)\ge|V|/(\bar d+1)$).
  [Quoted] sibling input. [Numerical-exact] exact integer computation in `scripts/`.
  [Toy] finite analogue with free $A_{\rm cap}$, **not** literal $A=C\lambda^3$ at toy $N$.
  [Open] named step not proved.

## Verdict summary

| Object | Verdict |
|---|---|
| **HCap ($\alpha$-form, ML3REACH §4.3):** for $F^{\rm 2lvl}$, every $X\subseteq[1,N]$, $|X|\ge2|F|$, has $\alpha(G(X,F))>A$ | **[Proved here §2–§3]**, for all large $N/A$, by a new **local-gap capacity theorem** (Thm LG): restrict the predecessor pool to a single gap between fine blocks (D-edges vanish inside a gap), then apply the AP heavy/spread dichotomy *locally* with universe length $=$ gap length. No (RP), no AP-HIT2, and no chain history are needed; the statement holds for every choice of fine-block offsets in their ranges. Margin: local Turán bound $\alpha\gtrsim A^{16/5}/{\rm const}\gg A$. |
| $F^{\rm 2lvl}$ one-step / chain reachable at $t_R$? | **No.** By HCap the last step alone is impossible from every $X$, $|X|\ge2n$. The family defeating every mixed $\star\star$ cover (ML3REACH §3.4) is *not* a reachable counterexample to ML3-min. |
| Global average-$D$-degree bound $\sum_{x\in P}\deg_D(x)\le|P|N/A^7$ for AP-spread $P$ (the sufficient Turán condition in ML3REACH §4.3) | **Open, and not needed.** It is *sufficient* but not necessary for $\alpha>A$. All global attempts (trivial, Cauchy–Schwarz, coarse-modulus-$S$, random-modulus/window averaging, simultaneous-(RP) telescoping) lose the factors computed in §4 ($\sqrt A$, $A^{3/4}$, $A^{3/2}$, $\sqrt A$, superpolynomial respectively vs. the needed bound). The localised proof bypasses it: inside one gap $\deg_D\equiv0$ on the restricted pool. Toy numerics (§6): every tested candidate pool satisfies the Turán-form bound (ratios $0.07$–$0.92$); the literal $N/A_{\rm cap}^7$ form is meaningless at toy density (distortion labelled). |
| Counterexample $P$ with $\sum\deg_D\gg|P|N/A^7$ and $\alpha(G(X,F))\le A$ | **Does not exist for $F^{\rm 2lvl}$** [Proved here §3]: HCap gives $\alpha>A$ for *every* $X$, $|X|\ge2n$, so the requested cheap predecessor cannot exist for this family, whatever $\sum\deg_D$ does. (A pool violating the global average bound alone would not refute HCap; §5 isolates that separate open inequality.) |
| (RP) for all $m$ for $F^{\rm 2lvl}$ (Task 2c recheck) | **Holds for every $m$** [Reproved here §4.3, clean form of ML3REACH §1.4]: the AP backbone alone meets every (RP) minimum, with margin $(2A+1)^{t_R}/p_i$ superpolynomial. Hence simultaneous-(RP) telescoping *cannot* close the $\sqrt A$ gap: $F^{\rm 2lvl}$ itself (and the $k$-AP union) satisfies (RP) $+$ (i)–(v) while $E_{\rm unif}\asymp A^{26/5}/N\gg 8A^2/N=1/{\rm thr}$ (ratio $\asymp A^{16/5}$). (RP) gives *lower* bounds on class counts; the degree bound needs *upper* bounds. |
| ML3-min in general | **Still OPEN**, now at the precise step **LG-extract** (§7): existence of an AP-backbone $+$ residual decomposition of an arbitrary reachable $F_{t_R}$ satisfying (i)–(v) $+$ (RP) with the *local-gap* inequality. $F^{\rm 2lvl}$ satisfied the old mixed $\star\star$ extraction negatively yet satisfies LG by construction; no reachable family violating LG-extract is known. Theorem LG + low-$D$ would close ML3-min modulo LG-extract; LG-extract is not proved here. |

Nothing here improves the unrestricted 1/13 bound. No completed cheap chain is constructed.

---

## 0. Notation and exact definitions (ML3REACH §3.4, §4.3)

Chain $F_0=[N]$, $F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$, $n_i=|F_i|$, $N=n_0$,
$\lambda=\log(2N)$, $A=C\lambda^3$ ($C>0$ fixed), $a_i=\alpha(G(F_i,F_{i+1}))$,
$t_R=\lceil4\log_2(2A)\rceil$, ${\rm thr}=N/(8A^2)$.
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$ (integer midpoint).
Turán/Caro–Wei: $\alpha(G)\ge|V|/(\bar d+1)$.

**The family $F^{\rm 2lvl}=F$.** $k=\lceil A^{2/5}\rceil$, $X_0=\lceil kA^6\rceil$,
distinct primes $p_i\in[X_0,2X_0]$ [Quoted PNT],
${\rm AP}_i=\{x\le N:x\equiv1\ (p_i)\}$, $F_{\rm AP}=\bigcup_i{\rm AP}_i$.
Coarse slots $S=\lceil A^{11}\rceil$, $L_c=\lceil A^8\rceil$, $L_f=\lceil A^{9/2}\rceil$;
coarse intervals $C_t=[(t-1)S+1,(t-1)S+L_c]$, $t=1,\dots,b_c$, $b_c=\lfloor N/S\rfloor$.
In each $C_t$ one fine interval $I_t$ of length $L_f$ with start in
$[(t-1)S+L_c/4,(t-1)S+3L_c/4-L_f]$ (ML3REACH fixes offsets satisfying AP-HIT2;
§2–§3 below need only the ranges). $D=\bigcup_t I_t$ (**$D$ is the fine-block set,
not a difference set**), $C=\bigcup_tC_t$, $F=F_{\rm AP}\cup D$, $n=|F|$.

Parameters (large $N/A$; both $\sqrt N\gg{\rm poly}(A)$ and $N\gg A^{11}$ hold eventually
for $A=C\lambda^3$): $b_c\asymp N/A^{11}$, $|D|=b_cL_f\asymp NA^{-13/2}$,
$n_{\rm AP}\in[N/(8A^6),2N/A^6]$, $n\in[N/(8A^6),3N/A^6]$,
$\varphi=L_f/L_c\asymp A^{-7/2}$, $\varepsilon:=|D|/n\asymp A^{-1/2}\gg1/A$,
inter-fine-block gaps $\ge S-L_c-L_f\ge A^{11}/2$.

**Pool and $D$-degree.** For a predecessor $X$, $|X|\ge2n$, put
$P=X\setminus F_{\rm AP}$ (so $|P|\ge2n-|F_{\rm AP}|\ge n$, since $F_{\rm AP}\subseteq F$).
For $x\in P$,
$$\deg_D(x)=\#\{x'\in P,\ x'\ne x:\ (x+x')/2\in D\},$$
the degree of $x$ in the $D$-only induced graph $G[P,D]$; i.e. partners are
$x'=2y-x$, $y\in D$ (at most one per $y$), counted inside $P$.
$\sum_{x\in P}\deg_D(x)=\#\{(x,x')\in P^2:x\ne x',\ x+x'\in2D\}
=\sum_{y\in D}r_P(2y)$ up to the diagonal ($\le|P|$ terms), where
$r_P(s)=\#\{(x,x')\in P^2:x+x'=s\}$.

**HCap (ML3REACH §4.3, verbatim content).**
> **HCap.** For $F^{\rm 2lvl}$ as above, every $X\subseteq[1,N]$ with $|X|\ge2|F|$
> has $\alpha(G(X,F))>A$.

**The average sufficient condition.** ML3REACH §4.3 attempts HCap via:
heavy AP classes (mod $2p_i$, $D$-degree inside $\le\sum_t(L_f/p_i+1)\asymp b_c$)
give $\alpha>A$ above thresholds $B_i^{\rm new}\asymp N/A^{10}$; in the spread case
AP-degree on $P$ is $\le\sum_iB_i^{\rm new}\asymp N/A^{48/5}$, so Turán on AP-edges
alone yields an AP-independent set of size $\asymp A^{18/5}\gg A$, but it must also
avoid $D$-edges. It *suffices* (alteration/Turán on the whole pool) that
$$\text{average } \deg_D \text{ over }P\ \le\ |P|/(2A)\asymp N/A^7,
\qquad\text{i.e.}\qquad \sum_{x\in P}\deg_D(x)\le |P|N/A^7\ \text{(up to constants)}. \tag{0.1}$$
Trivial bound: $\deg_D(x)\le|D|\asymp N/A^{13/2}$ (one partner per $y\in D$).
Ratio trivial/needed $=|D|/(|P|/A)\asymp A\varepsilon\asymp A^{1/2}$: **exactly the
$\sqrt A$ loss**. It enters through $\varepsilon=|D|/n\asymp A^{-1/2}\gg1/A$:
crude mode (Thm M$^+$) needs $A|D|\ll n$, i.e. $\varepsilon\ll1/A$; $\varepsilon$ was
chosen in ML3REACH §3.4 as large as possible ($A^{-1/2}$) subject to
$|D|\ll n$ (AP backbone dominates $W,D_{\rm low}$) and $|C|\asymp NA^{-3}$ keeping
$W\le{\rm thr}$ via the coarse superset. §4 traces the same $\sqrt A$ (or worse)
through each global refinement; §2 shows it is an artefact of applying the
heavy/spread dichotomy *globally before* restricting to a gap.

## 1. Where the $\sqrt A$ loss arises in the global attempt

For reference (details §4): needed average $\le N/A^7$; trivial $\le N/A^{13/2}$
(loss $A^{1/2}$); global Cauchy–Schwarz $\sum_{s\in2D}r_P(s)\le\sqrt{|D|\sum r_P^2}
\le\sqrt{|D||P|^3}$ gives average $\le|P|\sqrt\varepsilon\asymp NA^{-25/4}$
(loss $A^{3/4}$, worse than trivial); coarse-modulus-$S$ partner-class bound
(ML3REACH §4.3a) gives degree $\asymp L_cT_S\asymp NA^{-11/2}$ (loss $A^{3/2}$).
In each case the loss is the number of fine blocks $b_c$ (or partner classes $L_c$)
times the per-block/per-class trivial bound, equidistributed over the whole
$[1,N]$ — i.e. the proof pays $|D|$ partners per vertex although, inside a single
gap between fine blocks, *no* $D$-partners exist at all. Localising first removes
the $D$-term entirely and shrinks every AP position cap from $N$ to the gap length.

## 2. Theorem LG (local-gap capacity) [Proved here]

Let $p_1,\dots,p_k$ be distinct odd primes, ${\rm AP}_i$ as above,
$F_{\rm AP}=\bigcup_i{\rm AP}_i$, and let $D\subseteq[1,N]$ be **arbitrary**.
Let $\mathcal G$ be the set of connected components (intervals) of $[1,N]\setminus D$
(the *gaps* of $D$), $\Gamma=|\mathcal G|$, $G_{\max}=\max_{G\in\mathcal G}|G|$.
For an interval length $G$ set
$$T_i(G)=A\Bigl(1+\sum_{j\ne i}\Bigl(\frac{G}{2p_ip_j}+1\Bigr)\Bigr),\qquad i=1,\dots,k$$
($k=0$ allowed: empty sums $=0$).

**Theorem LG.** *Let $X\subseteq[1,N]$, $P=X\setminus F_{\rm AP}$. If*
$$\frac{|P|-|D|}{\Gamma}\ >\ A\Bigl(\sum_i T_i(G_{\max})+1\Bigr), \tag{LG}$$
*then $\alpha(G(X,F_{\rm AP}\cup D))>A$.*

*Proof.* Points of $P$ in gaps: $|P|-|P\cap D|\ge|P|-|D|$, distributed over
$\Gamma$ gaps, so some gap $G^*\in\mathcal G$ has
$|P^*|:=|P\cap G^*|\ge(|P|-|D|)/\Gamma$.
Inside $G^*$ there are **no $D$-edges**: for $x,x'\in G^*$, $(x+x')/2\in G^*$
(convexity) and $D\cap G^*=\emptyset$. We run the Thm M heavy/spread dichotomy
*inside $G^*$* for the AP components only, with universe length $|G^*|\le G_{\max}$.

Definitions as in Thm M (MULTIMODULUS §3.1): for modulus $p_i$ (odd prime) and
$x$ with residue $r\bmod 2p_i$, ${\rm AP}_i$-partners of $x$ lie in the single
class $r^*\bmod2p_i$ ($r^*\equiv2-r\ (p_i)$, $r^*\equiv r\ (2)$); $r$ is *self*
iff $r\equiv1\ (p_i)$, and self classes lie in ${\rm AP}_i$. Points of $P$ are
non-self for every $i$, and partners of non-self points are non-self.

*Heavy case (inside $G^*$).* Suppose some non-self class $H=X\cap C_r\cap G^*$,
$r\bmod2p_i$, has $|H|>T_i(G_{\max})$. Inside $H$: no ${\rm AP}_i$-edges
(midpoints $\equiv r\not\equiv1\ (p_i)$); no $D$-edges (in $G^*$);
${\rm AP}_j$-neighbours ($j\ne i$) of $x\in H$ lie in one joint class mod
${\rm lcm}(2p_i,2p_j)=2p_ip_j$ intersected with $G^*$, at most
$|G^*|/(2p_ip_j)+1\le G_{\max}/(2p_ip_j)+1$ points. Hence
$\deg_H(x)\le T_i(G_{\max})/A-1$ and Turán:
$\alpha(G(X,F))\ge\alpha(G[H])\ge|H|/(T_i/A)>A$.

*Spread case.* Every non-self class mod $2p_i$ (all $i$) meets $G^*$ in
$\le T_i(G_{\max})$ points of $X$. For $x\in P^*$, ${\rm AP}_i$-partners in $P^*$
lie in the non-self partner class $\cap\,G^*$, so $\le T_i(G_{\max})$ of them;
$D$-partners in $P^*$: none. Thus $\deg_{G[P^*]}(x)\le\sum_iT_i(G_{\max})$ and
Turán + (LG):
$\alpha(G(X,F))\ge\alpha(G[P^*])\ge|P^*|/(\sum_iT_i+1)>A$. ∎

*Remarks.* (i) $\Gamma=1$, $G_{\max}=N$, $D=\emptyset$ recovers Thm M.
(ii) The order of operations is the point: Thm M$^+$ (ML3REACH §2.1) does heavy/spread
globally (thresholds $B_i^{\rm mix}$ containing $N/(2m_im_j)$ and interval terms
$A\sum_j(|J_j|/m_i+1)$), *then* restricts the spread pool to the largest interval-gap,
paying $(r+1)$ and the global thresholds. Theorem LG restricts to the gap *first*,
so interval/$D$ contributions to heavy thresholds vanish and joint-class caps use
$|G^*|$ instead of $N$. (iii) No hypothesis on $X$ besides the pool $P$ is used;
in particular no (RP) for $X$ and no equidistribution.

## 3. HCap for $F^{\rm 2lvl}$ [Proved here]

Apply Theorem LG with the AP backbone of §0 and $D$ the fine-block set.
Gaps of $D$: $b_c+1$ gaps, $\Gamma=b_c+1\le2N/A^{11}$ (for $N\ge A^{11}$).
Gap lengths: internal gap between $I_t,I_{t+1}$ is
$\le S+L_c/2\le2S$ (starts in $[(t-1)S+L_c/4,(t-1)S+3L_c/4]$);
first gap $\le3L_c/4\le2S$; last gap $\le2S$
($N<(b_c+1)S$, $I_{b_c}$ ends $\ge(b_c-1)S+L_c/4$). Hence
$G_{\max}\le2S\le4A^{11}$ (using $S=\lceil A^{11}\rceil\le2A^{11}$).

Pool: $|P|\ge n\ge N/(8A^6)$ [ML3REACH §3.4(iii)].
$|D|=b_cL_f\le(N/A^{11})(2A^{9/2})=2NA^{-13/2}$, so
$|D|/|P|\le16A^{-1/2}\le1/2$ for $A\ge1024$, and
$(|P|-|D|)/\Gamma\ge[N/(16A^6)]/[2N/A^{11}]=A^5/32$.

Local thresholds: $p_i\ge X_0\ge A^6$, so
$G_{\max}/(2p_ip_j)\le4A^{11}/(2A^{12})=2/A\le1$;
$T_i(G_{\max})\le A(1+2k)\le3Ak$ ($k\ge1$), $\sum_iT_i\le3Ak^2\le12A^{9/5}$
($k=\lceil A^{2/5}\rceil\le2A^{2/5}$).
(LG) becomes $A^5/32>A(12A^{9/5}+1)$, i.e. ratio $\ge A^{11/5}/768>1$ for large $A$
(already at $A\ge1024$ with room). Hence $\alpha(G(X,F))>A$ for every $X$,
$|X|\ge2n$, for all sufficiently large $N/A$. ∎

**Corollaries.** (a) HCap (§0) holds; $F^{\rm 2lvl}$ is not one-step reachable from
any predecessor, hence not chain-reachable at $t_R$ — the last step alone is
impossible. (b) No counterexample of Task 3 type exists for this family: there is
no $X$, $|X|\ge2n$, with $\alpha(G(X,F))\le A$, regardless of $\sum\deg_D$.
(c) AP-HIT2 / offset randomness is irrelevant: any offsets in the stated ranges work.
(d) The proof gives margin $\alpha\gtrsim A^{16/5}$ from the local Turán bound
(pool/gap $A^5$ over $\sum T_i\asymp A^{9/5}$), i.e. a factor $A^{11/5}$ over budget.

## 4. Refinement attempts for the *global* average bound, and where $\sqrt A$ enters

The target throughout: average $\deg_D$ over $P$ $\le N/A^7$ (equivalently
$\le|P|/A$ up to constants), i.e. $\sum\deg_D\le|P||D|/A^{1/2}$ since
$|P|/A=|D|/(A\varepsilon)\asymp|D|/A^{1/2}$.

### 4.1 (a) Pair-counting with multiplicity / joint classes $+$ (RP) history weights

Global joint-class version (Thm M style): inside a heavy class mod $2p_i$,
$D$-degree per vertex $\le\sum_t(L_f/p_i+1)\asymp b_c$ (one interval $2I_t-x$ of
length $2L_f<p_i$ meets the class in $\le2$ points), so heavy thresholds inflate to
$B_i^{\rm new}\asymp A(b_c+N/(2p_i)S_1)\asymp N/A^{10}$; spread AP-degree
$\le\sum B_i^{\rm new}\asymp N/A^{48/5}$ (fine for AP-edges). For $D$-edges globally,
per block $t$ and vertex $x$: partners in $2I_t-x$ number $\le2L_f$ trivially;
summing over $b_c$ blocks gives $2|D|$ — the trivial bound. Joint classes mod
$2p_ip_j$ bound *AP-residual* degrees by $N/(2p_ip_j)+1$ (position cap in $[1,N]$),
but $D$-partners are not confined to a joint AP class: as $y$ ranges over $I_t$,
the partner class mod $2p_i$ itself moves (interval length $2L_f$ meets
$\asymp L_f/p_i+1\le2$ classes, each contributing up to its full occupancy).
Summing the occupancies over the $\asymp b_c$ blocks returns $|D|$.

(RP) history weights do not help: (RP) for a predecessor $X=F_{t_R-1}$ (if reachable)
bounds class counts *below*,
${\rm occ}_{2p_ip_j}\ge N/[2p_ip_j(2A+1)^{t_R-1}]-1$, whereas pair-counting needs
*upper* bounds. The (RP) minimum is below the average occupancy
$|X|/(2p_ip_j)$ by the factor $\asymp(2A+1)^{t_R-1}/A^6$ (superpolynomial), so using
it as a proxy occupancy underestimates degrees by a superpolynomial factor — far
worse than $\sqrt A$, and in the wrong direction (ML3REACH §1.2 direction warning).
The correct upper bound is the position cap, which becomes useful only after
localisation: inside a gap it is $G_{\max}/(2p_ip_j)+1\le1+2/A$ (§3), a saving of
$N/G_{\max}\asymp b_c$ over the global cap in the $N$-dependent term — more than
enough to absorb the pool-per-gap cost $1/b_c$, because the $+1$ terms ($A k^2$)
are only polynomial in $A$.

### 4.2 (b) Coarse-modulus / random-window averaging

Random prime $q\asymp A^2$ (or random shift $\tau$ of a length-$S$ window):
averaging a trivial per-block bound over partitions returns the trivial bound in
expectation (linearity): for a random window $W_\tau$ of length $S$,
$\mathbb E|P\cap W_\tau|=|P|S/N\asymp A^5$ (same pool as a gap), but
$\mathbb E[\deg_D^{W_\tau}(x)]\le|D|\cdot S/N$ scaled per partner $\asymp L_f=A^{9/2}$
(the window contains $\asymp1$ fine block wherever it sits, since blocks are
$S$-spaced; partners per contained block $\le2L_f$). Turán ratio
pool/$\deg\asymp A^5/A^{9/2}=A^{1/2}$: exactly the $\sqrt A$ bound, short of $A$ by
$\sqrt A$. Shortening the window to $W$ to dodge blocks costs pool
$|P|W/N=W/A^6$; beating budget needs pool $>A\sum T_i(W)\asymp A^{14/5}$ with
$\sum T_i(W)\asymp Ak^2$ for $W\le p_i^2$, i.e. $W\gtrsim A^{44/5}$, at which length a
*random* window still contains a block with probability $\asymp W/S\to1$ unless
$W\ll S$. Only windows *aligned* to the actual gaps (measure-zero among shifts at
length $\asymp S$) have $\deg_D^{W}\equiv0$. Alignment, not averaging, is the
essential input; deterministic averaging over the $\Gamma=b_c+1$ actual gaps
(§2) is the aligned form of (b). The coarse-modulus-$S$ attempt (ML3REACH §4.3a)
is the unaligned version: partner classes for the coarse superset $C$ number
$\asymp L_c$; self-class occupancy bound $T_S\asymp A\,b_c\varphi\asymp NA^{-27/2}$;
product $L_cT_S\asymp NA^{-11/2}$, loss $A^{3/2}$ vs. needed $NA^{-7}$ — worse,
because it pays for all $L_c$ partner classes although inside one gap all
$D$-partners vanish.

### 4.3 (c) Simultaneous (RP) at all moduli, summed with weights $1/m$

*Recheck: $F^{\rm 2lvl}$ satisfies (RP) for every $m$* [Proved here, clean form].
Let ${\rm Prod}=(2A+1)^{t_R}$. (RP) requires
$y(\rho):=|F\cap(\rho\bmod m)|\ge N/(m\,{\rm Prod})-1$ for all $m,\rho$.
If some $p_i\nmid m$ ($\gcd(p_i,m)=1$), ${\rm AP}_i$ alone contributes
$\ge N/(mp_i)-1\ge N/(m\,{\rm Prod})-1$, using $p_i\le2X_0\le{\rm Prod}$ for large $A$
($t_R\ge7$ eventually, $(2A)^7\gg A^{32/5}$). If every $p_i\mid m$ then
$m\ge\prod p_i\ge X_0^k$ with $\log\prod p_i\ge k\log X_0\asymp A^{2/5}\log A
\gg\lambda=\log(2N)$ (since $A^{2/5}\log A/A^{1/3}=A^{1/15}\log A\to\infty$),
so $N/(m\,{\rm Prod})-1<0\le y(\rho)$. $D$ only adds points. ∎
(ML3REACH §1.4's argument is correct for all $m$, not only tested $m$; numerics
check only finitely many $m$, §6.)

*Telescoping fails, with $F^{\rm 2lvl}$ itself as countermodel.* Summing (RP) minima,
$\sum_p\sum_\rho y(\rho)^2\ge\sum_p N^2/[p\,{\rm Prod}^2]$ ($p$ prime), lower-bounds
residue energies. A contradiction with $W\le{\rm thr}$ would need
$E_{\rm unif}(F)<1/{\rm thr}=8A^2/N$ (since $W\ge1/E_{\rm unif}$). But
$E_{\rm unif}(F)\asymp A^{26/5}/N$ from below as well as above
(diagonal selected pairs, MULTIMODULUS Thm U2 / ML3REACH §3.4(v)):
$E_{\rm unif}(F)\ge (n_{\rm AP}/n)^4\sum_i\alpha_i^4\|q_{ii}\|^2
\gtrsim1/(k^2n)\asymp A^{26/5}/N$, ratio to $8A^2/N$ is $\asymp A^{16/5}\to\infty$.
(RP) minima are met by *different* AP components for different $p$ (for $p=p_i$,
components $j\ne i$ fill; for general $p$, any component fills) while $E_{\rm unif}$
is dominated by diagonal self-energies. (RP) is one-sided (lower bounds);
$E_{\rm unif}$ and $\sum\deg_D$ need upper bounds on representation concentration.
For the predecessor, §4.1: (RP) minima are superpolynomially below average
occupancies. Hence no weighting $\sum_m w_m\,{\rm (RP)}_m$ closes the $\sqrt A$ gap;
the simultaneous input must be a degree bound (Thm M / Thm LG), not minima.

### 4.4 Cauchy–Schwarz / Fourier (for completeness)

$\sum_{s\in2D}r_P(s)\le\sqrt{|2D|\sum_sr_P(s)^2}\le\sqrt{|D|\,|P|^3}$ (energy
$\le|P|^3$): average $\le|P|\sqrt\varepsilon\asymp NA^{-25/4}$, loss $A^{3/4}$ vs.
needed (worse than trivial $A^{1/2}$). Equality would require $r_P$ constant on
$2D$ and $E(P)\asymp|P|^3$ simultaneously aligned with $2D$; interval $P$ has
maximal energy but $r_P$ concentrated on $[2,2|P|]$, almost disjoint from most of
$2D$ — Cauchy loses exactly this misalignment, and no (RP) input controls it
(§4.3). Fourier form $\sum_\xi|\hat P(\xi)|^2\hat D(-2\xi)$ needs a two-level
energy bound uniform over AP-spread $P$, equivalent to the open alignment bound §5.

**Loss table (average-$\deg_D$ bound, needed $\le N/A^7$):**

| Attempt | Bound obtained | Loss factor |
|---|---|---|
| Trivial $\deg_D\le|D|$ | $NA^{-13/2}$ | $A^{1/2}$ (the $\sqrt A$) |
| Global Cauchy–Schwarz | $NA^{-25/4}$ | $A^{3/4}$ |
| Coarse modulus $S$ (R6 §4.3a) | $NA^{-11/2}$ | $A^{3/2}$ |
| Random window / random modulus averaging | $\alpha\gtrsim A^{1/2}$ (avg $\sim$ trivial in window) | $A^{1/2}$ in $\alpha$ |
| Simultaneous (RP) telescoping | no upper bound (wrong direction; countermodel ratio $A^{16/5}$) | superpolynomial / vacuous |
| **Localised (Thm LG): gap pool, $\deg_D\equiv0$ in gap** | $\alpha\gtrsim A^{16/5}$ directly | **closes HCap ($\alpha$-form)** |

## 5. Status of the global average bound itself

Statement: for AP-spread $P$ (non-self class occupancies mod $2p_i$ $\le B_i^{\rm new}$),
$\sum_{x\in P}\deg_D(x)\le|P|N/A^7$.
Heuristic size for extremal $P$: take one cluster of length $\ell\asymp A^5$ per
coarse slot (total $|P|\asymp N/A^6$), centred on (or at fixed offset from) the fine
blocks. A partner slot aligns (midpoint of the two clusters hits the corresponding
fine block) with probability $\asymp\ell/(\text{offset range})\asymp A^5/A^8=A^{-3}$
(offset range $\asymp L_c$); aligned partners per $x$ per slot $\asymp L_f$.
Expected $\deg_D(x)\asymp b_c\cdot A^{-3}\cdot L_f\asymp NA^{-19/2}\ll N/A^7$;
random $P$ gives $\asymp|D|\cdot(|P|/N)\asymp NA^{-25/2}$; $P\subseteq$ one gap
gives $0$ inside the gap. So the bound is plausibly true with margin $\asymp A^{5/2}$,
but a proof must bound the *alignment fraction* for adversarial $P$:
$$\max_{P\ \text{AP-spread}}\frac{\sum_{x\in P}\deg_D(x)}{|P|\,|D|}\ \le\ A^{-1/2}
\qquad\text{(equivalently average }\deg_D\le|D|/\sqrt A\text{)}, \tag{ALIGN}$$
indeed conjecturally $\lesssim A^{-3}\,{\rm polylog}$ for cluster-type $P$.
(ALIGN) is a three-term (midpoint) alignment problem for the random offsets
$o_t$: for gap-clusters at positions $u_a$, the fraction of pairs $(a,b)$ with
$(u_a+u_b)/2$ within $L_f$ of $o_{(a+b)/2}$ must be $\ll A^{-1/2}$. No proof is
given here; AP-HIT2 does not control these triples, and a union bound over all $P$
is unavailable. **Crucially, (ALIGN) failure would not refute HCap**: Theorem LG
finds the independent set inside one gap regardless of global $D$-degrees.
Conversely HCap does not imply (ALIGN). We therefore label the global average
bound **open (sufficient, not necessary)** and HCap ($\alpha$-form) **proved**.

Toy evidence (§6): cluster pools (centred and fixed-offset) maximise $\sum\deg_D$
among tested candidates, at ratio $0.76$ to the Turán threshold $|P|/A_{\rm cap}$
— consistent with (ALIGN) holding, at toy distortion.

## 6. Numerics [Toy / Numerical-exact]

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6, seed 20261215).
**Toy caveats:** $N=120000$, $A_{\rm cap}=10$ free (literal ${\rm thr}<1$);
toy primes $\sim101$ (not $\asymp A^{32/5}$), $S=4096,L_c=512,L_f=64$ (R6 toy;
ratios $S/L_c=L_c/L_f=8$ vs. asymptotic $A^3,A^{7/2}$). Literal
$|P|N/A_{\rm cap}^7$ is $\approx0.012|P|$ — meaningless at toy density
($n/N\approx0.05$ vs. asymptotic $A^{-6}$). Diagnostics are the scale-free ratios
${\rm avg\_deg}_D/(|P|/A_{\rm cap})$ (Turán threshold; $<1$ = average bound holds
in Turán form) and ${\rm avg\_deg}_D/|D|$. $\alpha_{\rm lb}$ are rigorous lower
bounds (verified greedy independent sets), never certificates of cheapness.
`toy_degrees.py` → `results/toy_degrees.json`:

| Pool $P$ | $|P|$ | avg $\deg_D$ | avg$(|P|/A_{\rm cap})^{-1}$ | avg$/|D|$ |
|---|---|---|---|---|
| Random from $X$, $|X|=2n$ | 12135 | 94.8 | 0.078 | 0.051 |
| Interval $[1,2n]$ | 12153 | 86.6 | 0.071 | 0.047 |
| Backbone $F_{\rm AP}$ | 4513 | 32.5 | 0.072 | 0.018 |
| $D\setminus F_{\rm AP}$ | 1801 | 166.3 | 0.923 | 0.090 |
| $F$ | 6314 | 91.4 | 0.145 | 0.049 |
| Slot clusters centred on blocks ($\ell=217$) | 6056 | 460.6 | 0.761 | 0.248 |
| Slot clusters fixed offset ($\ell=217$) | 6057 | 459.1 | 0.758 | 0.247 |
| Arithmetic progression step 19 | 6076 | 47.8 | 0.079 | 0.026 |

($|D|=1856$, $\varepsilon_{\rm toy}=0.29$.) All ratios $<1$: the Turán-form average
bound holds for every tested pool, with aligned clusters highest — as §5 predicts.
Gap-local toy quantities (`toy_degrees.py`, `toy_gap_and_alpha.py` →
`results/toy_gap_and_alpha.json`): maximal gap pool $463$ (random) vs.
$\sum T_i^{\rm toy}\approx188$ (ratio $2.5<A_{\rm cap}$ — toy crossover, the
asymptotic ratio is $A^{11/5}\to\infty$); $D$-points in every tested gap $=0$
(exact mechanism check); greedy $\alpha_{\rm lb}$: random $X$ $362$, interval $X$
$458$, cluster $X$ $166$ (all $\gg A_{\rm cap}=10$, certified not cheap at toy scale).
Residue minima of toy $F$: $>0$ for all tested $m\in\{2,3,7,16,101,257,1000\}$
(toy pattern only; the all-$m$ statement is §4.3's proof).
Analytic scaling (`analytic_scaling_hcap.py` → `results/analytic_scaling_hcap.json`):
$\log_{10}({\rm trivial\ loss})=\tfrac12\log_{10}A$,
local margin $\log_{10}(\alpha_{\rm lb}/A)=\tfrac{11}5\log_{10}A$
($13.2,19.8,26.4,33.0$ at $\lambda=10^2,10^3,10^4,10^5$), random-window $\alpha$ exponent $1/2$ (shortfall $-\tfrac12\log_{10}A$),
(RP) margin $\log_{10}({\rm Prod}/p_i)=1096,1941,3025$ at $\lambda=10^3,10^4,10^5$.

## 7. Implication for ML3-min: the exact remaining step

Modulo low-$D$ (Track 4) and Thm LG, ML3-min for reachable chains is equivalent to:

> **LG-extract.** $\exists$ absolute $D_0,N_0$ such that every $F\subseteq[1,N]$
> satisfying (i)–(v) and (RP) with loss $(2A+1)^{t_R}$ admits a decomposition
> $F\subseteq F_{\rm AP}\cup D$ with $F_{\rm AP}$ a union of $k$ AP classes mod
> pairwise coprime odd $p_i$, $D$ the residual, such that, with $\Gamma,G_{\max}$
> the gap count/max-length of $D$ in $[1,N]$ and $T_i$ as in §2,
> $$\frac{n-|D|}{\Gamma}\ >\ A\Bigl(\sum_iT_i(G_{\max})+1\Bigr)
> \qquad\text{(then Thm LG gives }\alpha>A\text{ for every }|X|\ge2n\text{)}.$$

LG-extract is *strictly weaker* than mixed $\star\star$ extraction (refuted for
$F^{\rm 2lvl}$): §2's local thresholds replace $B_i^{\rm mix}$ (global $N$-caps and
$Kr$ terms, $r=b_c$ squared in gap mode) by $T_i(G_{\max})$ (gap caps; one factor
$b_c$ saved), and $|D|=J_{\rm tot}$ enters only through the pool subtraction, not
through $AJ_{\rm tot}$. $F^{\rm 2lvl}$ satisfies LG-extract by construction
(backbone $=$ original APs). **Not proved here:** that (RP) $+$ (i)–(v) yield such a
decomposition for arbitrary reachable $F_{t_R}$ (this is ML3REACH's Lemma G2 in
local form). A reachable counterexample to ML3-min would now have to violate
LG-extract: e.g. residual $D$ with small gaps throughout ($G_{\max}$ small but
$\Gamma$ huge, pool/gap $\lesssim A\sum T_i$), or AP moduli $p_i\lesssim\sqrt{G_{\max}}$
(joint caps $\gg1$ in every gap). Dyadic/Cantor residuals are already excluded by
(RP)/(iii) (ML3REACH §§3.1–3.3); whether (RP) $+$ $W\le{\rm thr}$ $+$ $D_{\rm low}>D_0$
force a localisable backbone is the open step.

## 8. Verdict

> **HCap ($\alpha$-form, ML3REACH §4.3) is PROVED for $F^{\rm 2lvl}$** (Theorem LG,
> §2–§3): every $X$, $|X|\ge2n$, has $\alpha(G(X,F))>A$; the family is one-step and
> hence chain unreachable at $t_R$. The $\sqrt A$ loss in the global
> average-$D$-degree attempt is traced exactly (§1, §4): trivial bound loses
> $A\varepsilon=A^{1/2}$; Cauchy–Schwarz $A^{3/4}$; coarse-$S$ $A^{3/2}$; random
> averaging reproduces $\alpha\gtrsim\sqrt A$; simultaneous (RP) is the wrong
> direction and is refuted as a route by $F^{\rm 2lvl}$ itself satisfying (RP) for
> all $m$ with $E_{\rm unif}/(1/{\rm thr})\asymp A^{16/5}$. The global average bound
> (ALIGN) remains **open as a standalone sufficient condition** and is bypassed:
> inside one gap $\deg_D\equiv0$ and AP joint-class caps collapse from $N$ to
> $G_{\max}\asymp A^{11}$. **ML3-min remains OPEN** at LG-extract (§7) — $F^{\rm 2lvl}$
> is removed as a candidate, no reachable counterexample family is known, and
> retention (R) is not refuted.

## Appendix: evidence and reproduction

- This file: `HCAP.md`.
- Scripts: `scripts/toy_degrees.py` (exact $\sum\deg_D$ over candidate pools;
  gap-local toy ratios), `scripts/toy_gap_and_alpha.py` (gap $D$-emptiness,
  greedy $\alpha_{\rm lb}$, toy residue minima),
  `scripts/analytic_scaling_hcap.py` (log$_{10}$ exponents: losses, local margin,
  (RP) margins).
- Results: `results/toy_degrees.json`, `results/toy_gap_and_alpha.json`,
  `results/analytic_scaling_hcap.json`.
- Records: `records/2026-12-15-round7-hcap-01.md` (Thm LG + HCap proof + (RP) recheck),
  `-02.md` (numerics + scaling).
- Reproduce (from this folder): `python scripts/toy_degrees.py` (~1 min);
  `python scripts/toy_gap_and_alpha.py` (~1 min);
  `python scripts/analytic_scaling_hcap.py` (seconds).
  Versions: Python 3.11.9, NumPy 2.4.6. Seed 20261215.
- Retention: this note is the unique proof record for §§1–5, §7; scripts/JSON are
  supporting evidence labelled [Toy] as in §6.
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round7-hcap-01 | round7-hcap | HCap average-D-degree / alpha for F^2lvl? | HCap(alpha-form) proved via local-gap Thm LG (gap pool A^5 vs sum T_i ~A^{9/5}); global average bound open/not needed (losses sqrtA, A^{3/4}, A^{3/2} traced); (RP) all-m rechecked, telescoping refuted by F^2lvl itself; ML3-min open at LG-extract | HCAP.md | LG-extract from (RP)+(i)-(v), or family violating it`.
