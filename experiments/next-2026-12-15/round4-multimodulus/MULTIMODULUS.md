# Round 4 Track R4-A (2026-12-15): simultaneous multi-modulus capacity — the ML3 successor after the ML3-extract′ refutation

- **Track / scope:** `experiments/next-2026-12-15/round4-multimodulus/` only.
  Paper mathematics + light Python numerics. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`, `CURRENT_STATUS.md`;
  `experiments/next-2026-12-15/STATUS.md` (R3 addendum);
  `round3-ml3-extract/ML3-EXTRACT.md` (EXT refuted by $k$-AP unions, Cap-PR,
  combined single-modulus bound also refuted, gap = simultaneous multi-modulus
  capacity or chain history);
  `round2-ml3/ML3.md` (ML3-min, Cap-PR $|X|\le\sum_\rho 2\min(N/(2s)+1,A(Y_\rho+1))$,
  metric package);
  overnight `phase2-capacity/CAPACITY.md` (W1–W3, $\psi$ over the ambient group, calibration);
  overnight `phase4-fourier/FOURIER.md` and `track4-lowD-close/LOWD-CLOSE.md`
  (low-$D$ retention closed modulo W1–W3 + Theorem A, $c_0=5/8$).
- **Labels:** [Proved here] complete paper argument. [Quoted] named standard/sibling input.
  [Numerical-exact] integer-exact or exact-rational-bracket computation in `scripts/`.
  [Toy] finite scaling analogue with free $A_{\rm cap}$, **not** literal $A=C\lambda^3$.
  [Conditional …] stands only under the named hypothesis. [Heuristic] never load-bearing.

## Verdict summary

| Object | Verdict |
|---|---|
| ML3-EXTRACT §5 $k$-AP family (rechecked §1) | **Conditions (i)–(v) verified independently** [Proved here §1, modulo quoted PNT only]; EXT, EXT-comb, EXT-slack remain refuted. $W=\Theta(k^2n)$, $D_{\rm low}\ge ck^2$, $B_s,B_s^{\rm comb}\gg2n$ for all admissible single $s$. |
| Union-$W$ for interleaved APs (§2, Thm U) | **Proved.** $W(\bigcup_i{\rm AP}_i)=\Theta\bigl((\sum_i W_i^{1/3})^3\bigr)=\Theta(k^2n)$: the prompt's far-apart formula is a proved *upper* bound (self-terms only), asymptotically exact for interleaved APs because cross-convolutions have $\max O(1/N)$ and inner products $O(1/N)$, negligible against self-energy $\Theta(1/(k^2n))$. For far-apart intervals it is **not** equality (cross inner products $\Theta(1/L)$; numerics §8). |
| Simultaneous multi-modulus capacity for AP-covered targets (§3, Thm M) | **Proved.** Heavy/spread dichotomy over *all* component moduli at once (pairwise joint classes mod $2m_im_j$ in the heavy case, degree-sum over all $i$ in the spread case): if $Y$ is covered by pairwise-coprime odd AP classes and $|X|-|\bigcup{\rm AP}_i|>A(\sum_iB_i^*+1)$ then $\alpha(G(X,Y))>A$. Applied to the §5 family: **no** $X\subseteq[1,N]$, $|X|\ge2n$, has $\alpha(G(X,F))\le A$. The §5 family is therefore **not reachable in one cheap step from any source** — it does not refute ML3-min, and the multi-modulus successor holds for it. |
| Product-modulus $S=\prod p_i$ / summed $B_s$ (§4) | **Vacuous as stated** [Proved here]. $B_S$ has the closed form $\approx2S$ (singleton residues, $S\gg N$, $\gg2n$); $\sum_sB_s$ inherits $B_s\gg2n$ for every $s$. Simultaneous must be source-side pairwise, as in Thm M, not target-side at $S$ or summed over $s$. |
| Fourier-$\psi$ simultaneous route (§5) | **Fails at the dimension step for the §5 family** [Conditional/heuristic at the transfer step]. $D_{\rm low}\asymp k^2\to\infty$; Theorem A gives $d\le128D^2\log(MP_2)$ vacuous. The uniform candidate has $k$ dissociated large coefficients $\gamma_i$ (geometric-sum proof), which would make the Phase-4 loss $\exp(\Theta(k\log k))\gg N$; transferring this spectrum to the *minimiser* needs interval-minimiser regularity (IMDL-type) — named open step, not needed given Thm M. |
| Pure AP-cover extraction (§6) | **Refuted as a universal route** [Proved here §6.2, modulo the §6.1 mixed-family verification]. The mixed family ($\S5$ APs $\cup$ one interval block) satisfies (i)–(v) but admits **no** pure coprime AP-cover meeting Thm M's inequalities ($A\sum B_i^*>N$ for every pure cover). The mixed (APs + intervals) extension of Thm M does apply to it ($r=1$ gap restriction). |
| ML3-min in general | **OPEN at the exact extraction step ML3-mix-extract (§7).** Thm M (mixed form) reduces ML3-min to: every reachable $F_{t_R}$ with $W\le{\rm thr}$, $D_{\rm low}>D_0$, metric conditions admits a tight mixed cover (coprime AP classes + few intervals) satisfying the displayed inequalities $(\star)$. No reachable counterexample family found; retention not refuted. |

Nothing here improves the unrestricted 1/13 bound.

---

## 0. Notation (inherited,ML3/ML3-EXTRACT §0)

Chain $F_0=[N]$, $F_{i+1}\subseteq{\rm Mid}^{\rm dist}(F_i)$, $n_i=|F_i|$, $N=n_0$,
$\lambda=\log(2N)$, $A=C\lambda^3$, $a_i=\alpha(G(F_i,F_{i+1}))$, ratios $n_i/4\le n_{i+1}\le n_i/2$,
$t_R=\lceil4\log_2(2A)\rceil$, ${\rm thr}=N/(8A^2)$.
Target layer $F=F_t$, $n=|F|$.
$R(F)=\max_s\#\{(x,y)\in F^2:x+y=s\}$, $E(p)=\sum_s(p*p)(s)^2$, $W(F)=1/\min_pE(p)$,
$D(p)=P_2(p)/E(p)$, $D_{\rm low}(F)=\min\{D(p):p\text{ minimises }E\}$ [ML3 §0/Track4].
Static bounds [Quoted ML3 S1]: $W(F)\ge\max\{n,n^2/R(F),D_{\rm low}(F)^2\}$.
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$.
Cap-PR [ML3 §3, ML3-EXTRACT §2]: $|X|\le B_s(Y,A^*)$ for $A^*\ge\alpha(G(X,Y))$,
$B_s(Y,A)=\sum_\rho2\min(N/(2s)+1,A(Y_\rho+1))$.
Metric: ${\rm span}(F)=\max F-\min F+1$, ${\rm maxgap}$ = max consecutive difference.
Net lemma [ML3 §2.1]: ${\rm maxgap}(F_t)\le(A+1)^{t_R}=:G_{t_R}$, ${\rm span}(F_t)\ge N-2G_{t_R}$.
EXT conditions (i)–(v) are ML3-EXTRACT §1 verbatim.

**Turán/Caro–Wei bound used throughout** [Proved here]. For any finite graph $G$,
$\alpha(G)\ge |V|/(\bar d+1)$. *Proof.* Random ordering of $V$; greedy independent set
$I$ = vertices earlier than all their neighbours; $|I|$ has expectation
$\sum_x1/(d(x)+1)\ge|V|/(\bar d+1)$ by Jensen ($t\mapsto1/(t+1)$ convex on $t\ge0$). ∎

---

## 1. Recheck of ML3-EXTRACT §5 (the $k$-AP counterexample family)

Family [ML3-EXTRACT §5.1]: $k=\lceil A^{2/5}\rceil$, $X_0=\lceil kA^6\rceil$,
distinct primes $p_i\in[X_0,2X_0]$ [Quoted PNT], $a_i=1$,
$F=\bigcup_{i=1}^k{\rm AP}_i$, ${\rm AP}_i=\{x\in[1,N]:x\equiv1\pmod{p_i}\}$.

### 1.1 Size, span, max-gap — verified

$|{\rm AP}_i|\in[N/p_i-1,N/p_i+1]$, $\sum_i|{\rm AP}_i|\in[N/(4A^6)-k,N/A^6+k]$ for large $A$
(using $X_0\le2kA^6$). Pairwise overlaps
$|{\rm AP}_i\cap{\rm AP}_j|\le N/(p_ip_j)+1$, total excess
$\le k^2(N/X_0^2+1)\le N/A^{12}+k^2/2=o(N/A^6)$.
Hence $N/(8A^6)\le n\le2N/A^6$ for large $N$, inside the $t_R$ window (iii)
($16A^4\le2^{t_R}<32A^4$: $n\le N/(32A^4)\le N2^{-t_R}$ once $A^2\ge64$;
$n\ge N/(8A^6)\ge N4^{-t_R}$ since $4^{t_R}\le1024A^8$).
$F\supseteq{\rm AP}_1$ gives ${\rm maxgap}(F)\le p_1\le2X_0$ and
${\rm span}(F)\ge N-4X_0$; $G_{t_R}=(A+1)^{t_R}\ge A^{t_R}\gg X_0\asymp A^{32/5}$
($t_R\ge7$ eventually, $A^7\ge2X_0$ for large $A$), so (i),(ii) hold.
*Recheck note:* §5.2's overlap constant $N/(2A^{12})$ is off by a harmless factor $\le2$
($k^2/X_0^2\le1/A^{12}$); no load-bearing consequence. ∎

### 1.2 $W(F)\le{\rm thr}$ — verified (and strengthened in §2)

Partition $F$ disjointly $F_i'={\rm AP}_i\setminus\bigcup_{j<i}{\rm AP}_j$.
For any $p$, $\alpha_i=p(F_i')$, $p_i$ conditional: $p*p\ge\sum_i\alpha_i^2(p_i*p_i)$
pointwise (drop cross terms $\ge0$), hence
$E(p)\ge\sum_i\alpha_i^4E(p_i)$ (square of a sum of nonnegative terms $\ge$ sum of squares pointwise).
$E(p_i)\ge1/|{\rm AP}_i+{\rm AP}_i|\ge1/(2N/p_i+1)\ge X_0/(3N)$ (Cauchy; $|{\rm AP}_i+{\rm AP}_i|\le2N/p_i+1\le3N/X_0$).
$\sum\alpha_i^4\ge k^{-3}$ (Jensen). So $\min_pE\ge X_0/(3Nk^3)\ge A^{26/5}/(12N)$,
$W(F)\le12N/A^{26/5}\ll{\rm thr}=N/(8A^2)$ since $A^{16/5}\ge96$ eventually. ∎
This is the general component lemma of §2.1; §2.2 shows it is sharp up to absolute constants.

### 1.3 $D_{\rm low}(F)\to\infty$ — verified (cleaner proof in §2.4)

$D_{\rm low}\ge D_{\rm unif}:=(1/n)/E_{\rm unif}$ (any minimiser $p^*$: $P_2(p^*)\ge1/n$,
$E(p^*)\le E_{\rm unif}$). ML3-EXTRACT §5.4 bounds $E_{\rm unif}\le C_1/(k^2n)$
via $R_{\rm diag}/R_{\rm off}$ counting. *Recheck:* the outline is correct; the quoted
"$C_1\le10^5$" is crude and not load-bearing (only absoluteness matters).
§2.4 reproves $E_{\rm unif}\le C/(k^2n)$ by the pair-convolution expansion, giving
$D_{\rm low}\ge k^2/C\to\infty$ like $A^{4/5}$. [Proved here §2.4] ∎

### 1.4 $B_s(F,A)\gg2n$ and $B_s^{\rm comb}(F,A)\gg2n$ for all $s\le n/(4A)$ — verified

Fix $s$ in budget, $I=\{i:p_i\mid s\}$. If $I$ is all $i$, $\prod p_i\mid s$,
$\log\prod p_i\ge6k\log A\asymp A^{2/5}\log A\gg\log N$, impossible in budget;
pick $i_0\notin I$. The §5.5 argument (cap residues $\mathcal C$ from $I$,
$\rho\notin\mathcal C$ has $A(c_\rho+1)\le{\rm cap}=N/(2s)+1$ since
${\rm cap}\ge A^7$ and $\delta_{\rm out}\le1/A^6$; $\sum_\rho\varphi(c_\rho)\ge
A\sum_{i\notin I}\sum_{\rho\notin\mathcal C}c_i(\rho)\ge(An/5k)(1-o(1))$;
$A$-Lipschitz passage sum$\to$union costs $2A\cdot{\rm excess}=o(An/k)$)
gives $B_s\ge(A/2.5k)n(1-o(1))\gg2n$ since $A/k\asymp A^{3/5}$.
*Rechecked line by line:* the two estimates that matter are
$A(k+1)\asymp A^{7/5}\ll A^7\le{\rm cap}$ and
$|\mathcal C|(N/(sp_i)+1)/|{\rm AP}_i|=O(A^{-6})$; both hold with room.
§5.6 (combined): every $\rho$ has $F_\rho\ge N/(sp_{i_0})-1\ge N/(4sX_0)=:y_0$
(budget gives $N/(sX_0)\gg1$); majority-parity in any group $S$ gives
$D_F(S)\ge(|S|/2)y_0$; group term $\ge|S|\min({\rm cap},Ay_0/2)=|S|Ay_0/2$
($Ay_0/2\le AN/(4sX_0)\ll N/(2s)$); summing, $B_s^{\rm comb}\ge AN/(4X_0)\ge(A/8k)n\gg2n$. ∎

**Conclusion of recheck.** §5 family satisfies (i)–(v) for arbitrarily large $N$ with
$D_{\rm low}\to\infty$, yet every single-modulus bound (per-class and combined) is $\gg2n$.
EXT/EXT-comb/EXT-slack refutations stand, modulo [Quoted PNT] only. What §5 does *not*
show is one-step reachability — that is §3 below.

---

## 2. Union-$W$ for interleaved AP unions (Theorem U)

### 2.1 General component lemma [Proved here]

**Lemma U1.** Let $F$ be partitioned disjointly into nonempty $C_1,\dots,C_k$,
$W_a=W(C_a)$, $e_a^*=1/W_a$. Then for every probability $p$ on $F$ with masses
$\alpha_a=p(C_a)$ and conditionals $p_a$,
$$E(p)\ \ge\ \sum_a\alpha_a^4\,E(p_a)\ \ge\ \sum_a\alpha_a^4e_a^*
\ \ge\ \Bigl(\sum_a (e_a^*)^{-1/3}\Bigr)^{-3}
=\Bigl(\sum_a W_a^{1/3}\Bigr)^{-3},$$
hence $W(F)\le\bigl(\sum_aW_a^{1/3}\bigr)^3$. The middle inequality is
$\min_{\alpha\ge0,\sum\alpha=1}\sum\alpha_a^4e_a^*=(\sum_a(e_a^*)^{-1/3})^{-3}$
(Lagrange: $\alpha_a\propto(e_a^*)^{-1/3}$; boundary cases are worse by monotonicity).

*Proof.* $p*p=\sum_{a,b}\alpha_a\alpha_b(p_a*p_b)\ge\sum_a\alpha_a^2(p_a*p_a)$ pointwise
(all terms $\ge0$). Squaring and summing over $s$:
$E(p)\ge\sum_s\bigl(\sum_a\alpha_a^2q_{aa}(s)\bigr)^2\ge\sum_a\alpha_a^4E(p_a)$,
$q_{aa}=p_a*p_a$, since $(\sum_a u_a)^2\ge\sum_au_a^2$ for $u_a\ge0$. ∎

*Remark on the prompt's far-apart formula.* U1 is exactly the derivation
"$E\ge\sum w_j^4e_j$, optimise $\Rightarrow W\le(\sum W_j^{1/3})^3$" with cross-terms
*dropped*. It is an **upper bound on $W$**, not an identity: cross terms
$\langle q_{ab},q_{cd}\rangle\ge0$ are dropped. For far-apart intervals they are
$\Theta(1/L)$ — comparable to self-energies — and the bound overshoots badly
(§8: $3\times40$ far intervals: bound $\approx1863$, true $W\approx302$).
For interleaved APs they are $O(1/N)$, negligible (Thm U2).

### 2.2 Interleaved AP specialization [Proved here]

Setup as §1, $C_a=F_a'$ disjointified, $n_a=|C_a|$, $m_a=|{\rm AP}_a|\in[N/p_a-1,N/p_a+1]$,
$p_a\in[X_0,2X_0]$, $X_0=\lceil kA^6\rceil$, $k=\lceil A^{2/5}\rceil$.
Overlaps: $n_a\ge m_a(1-O(k/X_0))-a\ge m_a/2$ for large $N$
($|{\rm AP}_a\cap\bigcup_{j<a}{\rm AP}_j|\le\sum_{j<a}(N/(p_ap_j)+1)\le m_a\cdot O(k/X_0)+k$).
Let $\tilde e_a=E_{\rm unif}(C_a)\le(\max_sr_{C_a}(s))/n_a^2\le1/n_a$
($\sum r=n_a^2$, $\max r\le n_a$). And $e_a^*\ge1/|{\rm AP}_a+{\rm AP}_a|\ge1/(2m_a)$
($|{\rm AP}_a+{\rm AP}_a|\le2m_a-1$, an AP of length $2m_a-1$ step $p_a$).
Hence $e_a^*\le\tilde e_a\le4e_a^*$ eventually (ratio $\le2m_a/n_a\le4$).

**Cross bounds.** For uniform conditionals on $C_a$ write $q_{ab}=p_a*p_b$.
(i) $a=b$: $\|q_{aa}\|_\infty\le(\max r_{aa})/n_a^2\le1/n_a$.
(ii) $a\ne b$: $r_{ab}(s)\le N/(p_ap_b)+1\le2N/(p_ap_b)$ for large $N$
(CRT: $x\in{\rm AP}_a$, $s-x\in{\rm AP}_b$ determines $x\bmod p_ap_b$ uniquely;
at most $N/(p_ap_b)+1$ values in $[1,N]$), so
$\|q_{ab}\|_\infty\le2N/(p_ap_b)/(n_an_b)\le C/N$ with $C$ absolute
($n_a\ge N/(3p_a)$ eventually).
(iii) $\langle q_{aa},q_{bb}\rangle$, $a\ne b$: $\le\|q_{bb}\|_\infty
\sum_{s\equiv2(p_b)}q_{aa}(s)\le(1/n_b)\cdot(2N/(p_ap_b)+1)\cdot(1/n_a)\le C/N$
(support of $q_{aa}$ is $s\equiv2\pmod{p_a}$; intersect with $s\equiv2\pmod{p_b}$
is one class mod $p_ap_b$).
(iv) Any inner product involving a cross $q_{ab}$, $a\ne b$:
$\langle q_{ab},q_{cd}\rangle\le\|q_{ab}\|_\infty\sum_sq_{cd}(s)\le C/N$.
Thus every off-diagonal inner product in the ordered-pair expansion is
$\le C_0/N$ for an absolute $C_0$ (generous tracking: $C_0=100$ suffices for large $N$).

**Theorem U2.** With $e_a^*$ as above,
$$\Bigl(\sum_a(e_a^*)^{-1/3}\Bigr)^{-3}\ \le\ \min_pE(p)\
\le\ 4\Bigl(\sum_a(e_a^*)^{-1/3}\Bigr)^{-3}+C_0/N,$$
and $C_0/N$ is $o(\text{main term})$ since
${\rm main}\ge X_0/(4k^3N)$ (using $e_a^*\ge X_0/(4N)$, $k$ terms) while
$C_0/N\big/{\rm main}\le4C_0k^3/X_0\asymp k^2/A^6=A^{-26/5}\to0$.
Consequently $W(F)=\Theta\bigl((\sum_aW_a^{1/3})^3\bigr)$ with absolute constants
(e.g. $k^2n/100\le W(F)\le100k^2n$ by the crude bounds
$W_a\in[n_a,2m_a]$, $n\asymp kN/X_0$; constants not optimised), and
$W(F)/{\rm thr}=\Theta(k^2\delta A^2)=\Theta(A^{-16/5})\to0$.

*Proof.* Lower bound: U1. Upper bound: candidate $\alpha_a\propto\tilde e_a^{-1/3}$,
uniform conditionals. Ordered expansion
$E=\sum_{(ab),(cd)}\alpha_a\alpha_b\alpha_c\alpha_d\langle q_{ab},q_{cd}\rangle$:
diagonal terms $a=b=c=d$ give $\sum_a\alpha_a^4\tilde e_a
=(\sum_a\tilde e_a^{-1/3})^{-3}\le4(\sum_a(e_a^*)^{-1/3})^{-3}$
($\tilde e_a\le4e_a^*$); all other terms $\ge0$ with inner product $\le C_0/N$
and coefficient sum $\le(\sum_{ab}\alpha_a\alpha_b)^2=1$. ∎

*Why interleaved $\ne$ far-apart.* For ${\rm AP}_a+{\rm AP}_b$, $a\ne b$, CRT spreads sums
over $\Theta(N)$ values ($s$ ranges over essentially all of $[2,2N]$) with
$r_{ab}(s)=O(N/(p_ap_b))$, so $q_{ab}=O(1/N)$ uniformly. For far intervals of length $L$,
${\rm int}_a+{\rm int}_b$ is an interval of length $2L$ with $q_{ab}=\Theta(1/L)$ on it:
cross energy is the same order as self-energy and cannot be dropped. The prompt's
disjoint-sumset computation ($W_{\rm union}=k^3w$) is U1's upper bound, attained
(asymptotically) only in the interleaved regime where cross terms vanish relatively.

### 2.3 $D_{\rm unif}$ and $D_{\rm low}$ [Proved here]

Uniform $p$ on $F$: $\alpha_a=n_a/n\le4/k$ (as $n_a\le2N/X_0$, $n\ge kN/(2X_0)(1-o1)$).
U2 expansion with $q_{ab}$ uniform: $E_{\rm unif}\le\sum_a(n_a/n)^4\tilde e_a+C_0/N
\le k(4/k)^4(4X_0/N)+C_0/N\le C_1/(k^2n)$ for an absolute $C_1$
($X_0/(k^3N)\asymp1/(k^2n)$; $C_0/N\le1/(k^2n)$ eventually since $k^2n/N\asymp A^{-26/5}$).
Hence $D_{\rm unif}=(1/n)/E_{\rm unif}\ge k^2/C_1$ and $D_{\rm low}\ge D_{\rm unif}$ (§1.3). ∎

---

## 3. Simultaneous multi-modulus capacity (Theorem M)

### 3.1 General coprime AP-cover theorem [Proved here]

Let $m_1,\dots,m_k$ be **pairwise coprime odd** integers $\ge3$, residues $a_i$,
${\rm AP}_i=\{x\in[1,N]:x\equiv a_i\pmod{m_i}\}$.
Let $Y\subseteq\bigcup_i{\rm AP}_i$ be any target, $U=\bigcup_i{\rm AP}_i$,
$A\ge1$ a budget, and
$$B_i^*\ :=\ A\Bigl(1+\sum_{j\ne i}\Bigl(\frac{N}{2m_im_j}+1\Bigr)\Bigr).$$
**Theorem M.** If $X\subseteq[1,N]$ satisfies
$|X|-|U|\ >\ A\bigl(\sum_iB_i^*+1\bigr)$, then $\alpha(G(X,Y))>A$.

*Proof.* For modulus $m_i$ and $x\in X$, neighbours via component $i$
(midpoint in ${\rm AP}_i$; a fortiori via $Y_i=Y\cap{\rm AP}_i$) lie in the single
class $C_{r^*}$ mod $2m_i$, where $r=x\bmod 2m_i$ and $r^*$ is defined by
$r^*\equiv2a_i-r\pmod{m_i}$, $r^*\equiv r\pmod2$ (CRT, $m_i$ odd: unique mod $2m_i$).
$r$ is **self** ($r^*=r$) iff $r\equiv a_i\pmod{m_i}$; self classes are subsets of
${\rm AP}_i$, so $x\notin U$ is non-self for every $i$.
Degree via $Y$ is $\le\sum_i(\text{degree via }{\rm AP}_i)$ (union bound; overlaps only help the bound).

*Heavy case:* some non-self class $H=X\cap C_r$ mod $2m_i$ has $|H|>B_i^*$.
Inside $H$ there are **no** edges via ${\rm AP}_i$: $x,y\in C_r$ gives midpoint
$z\equiv r\not\equiv a_i\pmod{m_i}$ ($2z=x+y\equiv2r$, $m_i$ odd so $z\equiv r$),
hence $z\notin{\rm AP}_i$. For $j\ne i$, neighbours of $x\in H$ via ${\rm AP}_j$ lie in
$H\cap C^{(j)}_{r_j^*}$, contained in one class mod $\operatorname{lcm}(2m_i,2m_j)=2m_im_j$
(pairwise coprime odd), of size $\le N/(2m_im_j)+1$ in $[1,N]$.
So $\deg_H(x)\le\sum_{j\ne i}(N/(2m_im_j)+1)=B_i^*/A-1$, and Turán (§0):
$\alpha(G(X,Y))\ge\alpha(G[H])\ge|H|/(\bar d_H+1)\ge|H|/(B_i^*/A)>A$ since $|H|>B_i^*$. ∎ (heavy)

*Spread case:* every non-self class mod $2m_i$ (all $i$) has occupancy $\le B_i^*$.
Pool $P=X\setminus U$, $|P|\ge|X|-|U|$. For $x\in P$ and each $i$, $x$ is non-self,
its neighbour class $C_{r^*}$ is non-self with $X$-occupancy $\le B_i^*$, so
$\deg_{{\rm AP}_i}^P(x)\le B_i^*$ and $\deg^P(x)\le\sum_iB_i^*$.
Turán: $\alpha\ge|P|/(\sum_iB_i^*+1)>A$ by hypothesis. ∎ (spread)

The argument is genuinely simultaneous: spread sums over **all** moduli;
heavy uses one modulus to delete a component and **pairwise** moduli
($m_im_j$ joint classes) to bound the rest. No product $\prod m_i$ appears.

### 3.2 Corollary: the §5 family is not one-step reachable [Proved here]

Apply Thm M with $m_i=p_i$, $a_i=1$, $Y=U=F$, $X$ with $|X|\ge2n$ (a ratio-$\le1/2$ predecessor).
$\sum_iB_i^*=A\bigl[k+\frac N2\bigl((\sum_i1/p_i)^2-\sum_i1/p_i^2\bigr)+k(k-1)\bigr]
\le A\bigl[\frac N2(k/X_0)^2+k^2\bigr]\le A\bigl[N/(2A^{12})+k^2\bigr]$
($k/X_0\le1/A^6$ since $X_0\ge kA^6$).
$A(\sum_iB_i^*+1)\le N/(2A^{10})+A^2k^2+A$, while $|X|-|U|\ge2n-n=n\ge N/(8A^6)$ (§1.1).
Ratio $\le4/A^4+8A^8k^2/N+8A^7/N\to0$ (`scripts/analytic_scaling.py`, §8).
Hence $\alpha(G(X,F))>A$ for **every** $X\subseteq[1,N]$ with $|X|\ge2n$, for large $N$.
In particular no cheap chain has $F_{t_R}=F$ (§5 family): the last step alone is impossible,
with no chain-history input. This proves the multi-modulus successor for the family that
refuted EXT; ML3-min is not refuted by it. ∎

### 3.3 Mixed extension (APs + intervals) [Proved here, $r$ intervals]

Let additionally $J_1,\dots,J_r$ be intervals in $[1,N]$ (merged disjoint),
$Y\subseteq U\cup\bigcup_jJ_j$, $U' =U\cup\bigcup_jJ_j$,
$B_i^{{\rm mix}}=B_i^*+A\sum_j(|J_j|/m_i+1)$ ($|J_j|$ = span grid points).
If $\bigl(|X|-|U'|\bigr)/(r+1)>A\bigl(\sum_iB_i^{{\rm mix}}+1\bigr)$ then $\alpha(G(X,Y))>A$.
*Heavy:* as above plus $\deg_{J_j}^H(x)\le|J_j|/m_i+1$ (neighbours lie in
$H\cap(2J_j-x)$, an interval of length $2|J_j|$ meeting one mod-$2m_i$ class in
$\le|J_j|/m_i+1$ points). *Spread:* pool $P_0=X\setminus U'$; restrict to the largest
gap $P_1$ of $\bigcup J_j$ containing points of $P_0$ ($|P_1|\ge|P_0|/(r+1)$):
inside a gap all midpoints lie in the gap, hence $\notin\bigcup J_j$ — zero interval
edges; AP-degrees $\le B_i^{{\rm mix}}$ as before. Turán concludes. ∎
($k=0$ is included: $P_1$ itself is independent.)

---

## 4. Product-modulus and summed-$B_s$ candidates — proved vacuous

**Product modulus $S=\prod_ip_i$.** $S$ exceeds the EXT budget
($\log S\ge k\log X_0\gg\log N$, §1.4) and, more brutally, $S\gg N$:
residues mod $S$ occurring in $[1,N]$ are singletons, $F_\rho\in\{0,1\}$, so
$B_S(F,A)=2n\min(N/(2S)+1,2A)+2(S-n)\min(N/(2S)+1,A)\ge2(S-n)\min(1,A)\gg2n$
(closed form; §8 numerics: $B_S/(2n)\approx1.5\times10^6$ at the fixed-density toy).
Per-class product Cap-PR is vacuous. Natural combined groupings at $S$
(by lifts of mod-$p_i$ classes, by parity, uniform groups) all evaluate to
$\Theta(An)$ or $\Theta(S)$ (§8 reasoning in text of `run_product.py` notes):
the obstruction is that $S>N$ makes the position cap $\approx1$ per class while
there are $S$ classes, and any large group has $D\approx|Y|$-fraction forcing the
$A(1+D)$ term. A proof that *every* partition at $S$ gives $\gg2n$ would be
equivalent to the original $\alpha$ problem; the working simultaneous argument
is the pairwise one of §3, which never forms $S$.

**Summed bounds.** $\sum_{s\in\mathcal S}B_s/\text{stuff}\le2nr$ forcing some
$B_{s_j}<2n$ is impossible for the §5 family: $B_s\ge(A/8k)n\gg2n$ for **every**
admissible $s$ (§1.4), so every normalised sum is $\gg2n$. Simultaneous cannot mean
"sum of single-modulus bounds"; it must couple moduli inside the degree bound (§3).

---

## 5. Fourier-$\psi$ candidate — exact failing step

Attempt (Phase-4 route at $F$ = §5 family): $p^*$ a minimiser attaining $D_{\rm low}$,
$D^*=D_{\rm low}\ge ck^2$ by §2.3 (lower bound only; an upper bound $D_{\rm low}=O(k^2)$
would need interval-minimiser regularity, cf. below — the equal-mass candidate has
$D(p_{\rm cand})\asymp k^2$ since $P_2\asymp1/n$, $E\asymp1/(k^2n)$, but it is not a minimiser).
$\tau=1/(8D^*)\le1/(8ck^2)$. Theorem A (general Chang, $C_{\rm Ch}=2$) bounds a dissociated
$\Lambda_0\subseteq S_\tau$ by $|\Lambda_0|\le128D^{*2}\log(MP_2)$, with
$\log(MP_2^*)=O(\lambda)$ (from $P_2^*\le\sqrt{E^*}$ and $M\asymp N$ in the transfer):
the bound is $\gg k$ and vacuous for box counting, increasingly so if $D^*$ is larger.
Boxes then have $\log\Lambda\ge d\log L+t(d\log2+\log A)$ with $L\asymp D^*d$:
even $d\asymp k$ (see below) gives $\log\Lambda=\Theta(k\log k)\gg\lambda=\log N$.

For the **uniform candidate** $p_{\rm cand}$ (equal component masses, uniform in APs),
the characters $\xi_i(x)=e^{2\pi ix/p_i}$ are dissociated (product trivial iff
$\sum\varepsilon_i/p_i\in\mathbb Z$ iff all $\varepsilon_i=0$ for $\varepsilon_i\in\{-1,0,1\}$,
multiply by $\prod p_j$ mod $p_i$) and large: component $i$ contributes $\alpha_i\approx1/k$
with constant phase; component $j\ne i$ contributes a geometric sum over an AP of length
$n_j$ with step $p_j\bmod p_i$, $|\sum|\le\pi p_i/2$, average $O(p_ip_j/N)=O(X_0^2/N)\to0$.
Hence $|\hat p_{\rm cand}(\xi_i)|\ge1/(2k)\gg\tau$ for large $N$ [Proved here for the candidate].

*Exact failing step:* transferring "$\xi_i\in S_\tau(p^*)$" from $p_{\rm cand}$ to the
minimiser $p^*$. Conditional densities $p_i^*$ of $p^*$ on APs are not known to be
non-concentrated (no IMDL-type regularity for interval minimisers is proved anywhere
in the programme); a priori $p_j^*$ could align phases mod $p_i$. [Conditional IMDL]
would give $|\hat p^*(\xi_i)|\asymp1/k$, dissociated $d\ge k$, Phase-4 loss vacuous.
Without it, Fourier route is inconclusive for this family — and unnecessary (§3).
Low-$D$ retention (Track 4) is unaffected: it assumes $D_{\rm low}\le D_0$.

## 6. Mixed family: pure AP-cover extraction refuted; chain-history attempt

### 6.1 APs + one interval block satisfies (i)–(v) [Proved here]

$F_{\rm mix}=F\cup[1,L]$, $F$ as §1, $L=\lfloor N/A^6\rfloor$.
Size: $n_{\rm AP}\le n_{\rm mix}\le n_{\rm AP}+L\le3N/A^6$, $\ge N/(8A^6)$: window (iii) as §1.1.
Span/max-gap from ${\rm AP}_1\subseteq F_{\rm mix}$: (i),(ii) as §1.1.
Components for energy: disjointified APs $C_i'$ plus $J'=[1,L]\setminus\bigcup{\rm AP}_i$,
$|J'|=L(1-o1)$ (overlaps $\le kL/X_0\approx L/A^6$).
$W$: U1 gives $W(F_{\rm mix})\le(\sum_aW_a^{1/3})^3\le200k^2n$ (crude, §2 constants:
$W_{{\rm AP}}\le2m_i$, $W_J\le2L$), so $W/{\rm thr}=O(A^{-16/5})\to0$: (iv) holds.
$E^*\le C_1/(k^2n)$: candidate $\alpha_a\propto|C_a|^{1/3}$, uniform conditionals;
off-diagonal inner products $O(1/N)$ by the §2.2 bounds plus, for the block,
$\|q_{BB}\|_\infty\le1/|J'|$, $\|q_{iB}\|_\infty\le C/N$
($r_{iB}(s)\le L/p_i+1$), $\langle q_{ii},q_{BB}\rangle\le\|q_{BB}\|_\infty\cdot
\#\{s\le2L:s\equiv2(p_i)\}/n_i'\le C/N$; main term
$(\sum_a|C_a|^{1/3})^{-3}\asymp1/(k^2n)$ dominates $C_0/N$ by factor $k^2\delta\to\infty$ inverse.
$D_{\rm low}\ge ck^2$: any minimiser $p^*$ has $E(p^*)\ge\sum_a\alpha_a^4e_a^*$ (U1),
$e_J^*\ge1/(2L)$, so $\alpha_J^4\le2LE^*\le C_1'/k^2$ (using $L=\Theta(n)$), $\alpha_J\le1/2$
for large $k$; $P_2(p^*)\ge\sum_i\alpha_i^2/n_i'\ge(\sum_i\alpha_i)^2/\sum_in_i'
\ge(1/4)/n$ (Cauchy); $D(p^*)\ge k^2/(4C_1)$: (v) holds for every fixed $D_0$, large $N$. ∎

### 6.2 No pure coprime AP-cover works for $F_{\rm mix}$ [Proved here]

Suppose $F_{\rm mix}\subseteq\bigcup_{t=1}^K A_t$, $A_t$ AP-classes mod $m_t$
(pairwise coprime odd $\ge3$), with Thm M thresholds $B_t^*$.
Interval block: $\sum_t|A_t\cap[1,L]|\ge L$, $|A_t\cap[1,L]|\le L/m_t+1$, so
$LS+K\ge L$ where $S=\sum_t1/m_t$.
Either $K\ge L/2$, or $S>1/2$.
$\sum_tB_t^*\ge A\bigl[\frac N2(S^2-\sum_t1/m_t^2)+K(K-1)\bigr]$
(each $+1$ term contributes $1$; $S^2-\sum1/m_t^2\ge S^2-S/3$ as $m_t\ge3$).
- $S>1/2$: bracket $\ge\frac N2(\frac14-\frac16)=N/12$, so $A\sum B_t^*\ge A^2N/24>N$.
- $K\ge L/2\ge N/(4A^6)$: bracket $\ge K(K-1)\ge K^2/2$, so
  $A\sum B_t^*\ge A^2N^2/(32A^{12})=N^2/(32A^{10})\gg N$ (as $N\gg A^{10}$).
In both cases $A(\sum B_t^*+1)>N\ge|X|-|\bigcup A_t|$ for every $X$: Thm M's
hypotheses **cannot** be met by any pure coprime AP-cover of $F_{\rm mix}$.
Pure AP-cover extraction (the $r=0$ case of §7) is therefore false as a universal
route from (i)–(v). ∎

### 6.3 The mixed extension does apply

$F_{\rm mix}$ is covered by the $k$ APs plus the single interval $[1,L]$ ($r=1$).
§3.3 condition: $(|X|-n)/2>A(\sum_iB_i^{\rm mix}+1)$ for $|X|\ge2n$:
$\sum_iB_i^{\rm mix}\le\sum_iB_i^*+A(kL/X_0+k)\le N/(2A^{11})+Ak^2+A(N/A^{12}+k)$,
$A\sum\le N/(2A^{10})+{\rm poly}(A)\ll n/2$ for large $N$. Hence
$\alpha(G(X,F_{\rm mix}))>A$ for all $|X|\ge2n$: not one-step reachable. ∎

### 6.4 Chain-history residue tracking — exact failing step in general

Attempt: track $a_i(\rho)=|F_i\cap(\rho\bmod2m)|$ backwards via Cap-PR per class,
$a_i(r)\le A(1+(F_{i+1})_r)$, iterating over $t_R$ steps for all $m=p_i$ simultaneously.
One modulus: loss $A^{t_R}=\exp(O((\log\lambda)^2))\ll N$ per modulus — fine.
All moduli jointly: joint classes mod $2\prod p_i$ are singletons ($|F_0$ class$|\le1$),
midpoint branching per step is over all joint midpoint residues
($|\mathcal M(\rho)|\approx\prod p_i$), loss $(A\prod p_i)^{t_R}$ — vacuous.
Pairwise tracking (mod $p_ip_j$) does not determine the next step's joint counts:
midpoint residues mod $p_\ell$ ($\ell\ne i,j$) depend on the full joint distribution.
This is the Phase-4 branching $2^d$ in residue language, with $d$ the dissociated
dimension of §5. For the §5 and §6.1 families chain history is unnecessary (§3);
for general $F$ it does not close the gap without extraction.

---

## 7. Exact remaining gap: ML3-mix-extract

**Theorem M (mixed, §3.3) proved** reduces ML3-min to the following single extraction step.

> **ML3-mix-extract.** $\exists$ absolute $D_0,N_0$ such that for all $N\ge N_0$,
> every $F\subseteq[1,N]$ satisfying (i) span, (ii) max-gap, (iii) $t_R$ size window,
> (iv) $W(F)\le{\rm thr}$, (v) $D_{\rm low}(F)>D_0$, admits a decomposition
> $F\subseteq\bigl(\bigcup_{i=1}^k{\rm AP}_i\bigr)\cup\bigl(\bigcup_{j=1}^rJ_j\bigr)$ with
> $m_i$ pairwise coprime odd $\ge3$, $J_j$ disjoint intervals, such that, with
> $U$ the cover union and $B_i^{\rm mix}$ as in §3.3,
> $$(\star)\qquad \frac{2n-|U|}{r+1}\ >\ A\Bigl(\sum_iB_i^{\rm mix}+1\Bigr)
> \qquad\text{and}\qquad |U|\le2n.$$
> [Then Thm M gives $\alpha(G(X,F))>A$ for every ratio predecessor $|X|\in[2n,4n]$,
> contradicting a cheap last step; with Track 4 low-$D$ + W1–W3 this proves ML3-min,
> hence retention (R) and $T\le t_R$ for $[N]$-prefixes — ML3 §1.2 accounting.]

Status: ML3-mix-extract is **open**. Known:
- Pure AP case ($r=0$) is **false** as a universal statement (§6.2) — intervals are necessary.
- §5 family ($r=0$) and §6.1 family ($r=1$) satisfy it by construction.
- GAP$_d$, $d\ge2$, obstructions are constrained by max-gap (ii): a proper GAP$_d$
  component of size $\asymp n$ with steps $\le G_{t_R}$ and $L\le$ steps (properness)
  has size $\le G_{t_R}^d=\exp(O((\log\lambda)^2))\ll n$ for $d$ fixed — heuristic
  support that 1-D mixed covers are the right form at $t_R$ density [Heuristic, not proved].
- No family satisfying (i)–(v) without a mixed cover $(\star)$ is known; no reachable
  $\mathcal G$ family is known. Extraction would need a Freiman/BSG-type theorem with
  losses $\exp(O((\log\lambda)^2))$ (net scale), whole-set (not subset) — audit §H.1
  $A^{68}$ subset losses are the wrong shape, as ML3 §4.2 already noted.

**Verdict: ML3-min remains OPEN, with the gap now exactly ML3-mix-extract.**
The simultaneous multi-modulus capacity step itself is proved for every target
admitting a mixed cover; single-modulus, product-modulus, summed-$B_s$, and
(unconditional) Fourier/chaining variants are shown insufficient or vacuous above.

---

## 8. Numerics [Numerical-exact / Toy]

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3). `capacity.py` is a
verbatim copy of overnight `phase2-capacity/scripts/capacity.py` (attribution in file):
float SLSQP candidate → exact rational bracket $[W_{\rm lo},W_{\rm hi}]$ ($M=10^4$ rounding,
$W_{\rm hi}=W_{\rm lo}/c^4$, $c=\min_F\psi$ exact). Brackets below have width $<3\%$ (optimum).

**Union-$W$** (`run_union_w.py` → `results/union_w.json`, `run_mixed_big.py` → `results/mixed_big.json`):

| family | $n$ | $W$ bracket | $W/(k^2n)$ | $D_{\rm unif}$ | $D_{\rm unif}/k^2$ |
|---|---|---|---|---|---|
| interval/AP $n=110$ (control, dilation-identical) | 110 | $[190.55,190.72]$ | — | 1.50 | — |
| interleaved $k{=}3$ | 119 | $[1437,1451]$ | 1.35 | 10.91 | 1.21 |
| interleaved $k{=}4$ | 195 | $[3805,3844]$ | 1.23 | 17.55 | 1.10 |
| interleaved $k{=}5$ | 278 | $[8128,8412]$ | 1.19 | 26.66 | 1.07 |
| interleaved $k{=}6$ | 353 | $[13388,13764]$ | 1.07 | 34.23 | 0.95 |
| far intervals $3{\times}40$ | 120 | $[301.5,302.7]$ | 0.28 | 2.13 | — |
| far intervals $5{\times}30$ | 150 | $[403.1,404.3]$ | 0.11 | 2.20 | — |
| mixed $k{=}5$AP + block55 | 332 | $[12450,12863]$ | 1.06 ($k{=}6$ comps) | 34.93 | — |
| mixed $k{=}5$AP + big block ($L{=}n_{\rm AP}$) | 555 | $[17670,18171]$ | 1.29 ($k_{\rm AP}{=}5$) | 10.57 | — |

Interleaved: $W\asymp k^2n$, $D_{\rm unif}\asymp k^2$, optimiser masses $\approx1/k$ per AP
component (Thm U2). Far intervals: $W\ll(\sum W_i^{1/3})^3$ (bound $\approx1863$ resp. $\approx6500$
vs true $302$ resp. $404$) — cross terms dominate, U1 is strict. Mixed big block:
$D_{\rm unif}=10.6=O(1)$ in $k$ (block self-energy dominates uniform) while float minimiser
$D_{\rm cand}=42.3$ with block mass $0.27$ (downweighted from uniform $0.50$) — §6.1 mechanism.

**Heavy/spread pools** (`run_heavy_spread.py` → `results/heavy_spread.json`; Toy, $N=120000$,
primes $997,1009,1013,1019$, $n=474$, $A_{\rm cap}$ free): exact pool average degrees by
neighbour enumeration via $F$; greedy independent sets verified. Random $X$ ($2n$):
spread pool 943, $\bar d=1.72$, Turán $\alpha\ge347$, greedy 564. Interval $X=[1,2n]$:
spread pool 947, $\bar d=0$ (toy artifact: interval shorter than $p_i$, $F$ meets it in
$\{1\}$ only). Concentrated mod $p_1$ (complementary pairs): heavy class (61 points,
$\bar d=0$, all 61 independent; zero edges via $p_1$ inside the class verified by enumeration)
for $A_{\rm cap}\le10$; at $A_{\rm cap}=20$ thresholds flip to spread (proof condition fails,
labelled crossover) yet greedy still finds 256. $X=F\cup(F+1)$: heavy for $A_{\rm cap}\le10$.
Interval $[1,20000]$: spread, $\bar d=39.5$, Turán $491.8$, greedy 2528.
These test the pool mechanism and Turán step, not literal $A=C\lambda^3$ (infeasible at toy $N$).

**Product modulus** (`run_product.py` → `results/product.json`): crossover toy
($N=30000$, $k=4$): $B_S/(2n)=661$ (closed form, $S=2022161>N$), $\min_sB_s/(2n)=4.33$,
pairwise products $B_{p_ip_j}/(2n)=4.5$–$5.0$ (outside budget at this toy scale).
Fixed-density toy ($N=2\times10^6$, $k=4$): $\min_sB_s/(2n)=1.77$ at $s=p_1$ (reproduces
ML3-EXTRACT §7), $B_S/(2n)=1.5\times10^6$.

**Analytic scaling** (`analytic_scaling.py` → `results/analytic_scaling.json`; $C=1$):
$\log_{10}\bigl[A(\sum B_i^*+1)/n\bigr]=-36.3,-48.3,-60.3$ at $\lambda=10^3,10^4,10^5$
(Theorem M condition of §3.2; $\lambda=100$ is crossover, $+9.7$);
$\log_{10}(W_{\rm upper}/{\rm thr})\to-\infty$ like $-16\log_{10}A$;
$\log_{10}(k^2\delta)\to-\infty$. Pure log-arithmetic, labelled crossover at small $\lambda$.

## Final verdict

> **ML3-min remains OPEN at the exact step ML3-mix-extract (§7).**
> Proved here: independent recheck of the §5 refutation of EXT; the interleaved
> union-$W$ formula $W=\Theta(k^2n)$ with cross-term control (Thm U); a general
> simultaneous multi-modulus capacity theorem for coprime AP-covered targets and its
> mixed AP+interval extension (Thm M), which shows the §5 (and §6.1) families are
> not reachable in one cheap step from any source; vacuity of product/summed
> single-modulus routes; refutation of pure AP-cover extraction by the mixed family.
> The surviving gap is whole-set mixed-cover extraction from (i)–(v) with net-scale
> losses. Retention (R) is not refuted; no unrestricted bound improved.

## Appendix: evidence and reproduction

- This file: `MULTIMODULUS.md`.
- Scripts: `scripts/capacity.py` (verbatim copy, attributed), `scripts/run_union_w.py`,
  `scripts/run_mixed_big.py`, `scripts/run_heavy_spread.py`, `scripts/run_product.py`,
  `scripts/analytic_scaling.py`.
- Results: `results/union_w.json`, `results/mixed_big.json`, `results/heavy_spread.json`,
  `results/product.json`, `results/analytic_scaling.json`, `results/summary.md`.
- Records: `records/2026-12-15-round4-multimodulus-01.md` (recheck + Thm U),
  `-02.md` (Thm M + mixed family), `-03.md` (numerics). SHA-256 in `SHA256SUMS.txt`.
- Reproduce (from this folder): `python scripts/run_union_w.py` (~90 s),
  `python scripts/run_mixed_big.py` (~40 s), `python scripts/run_heavy_spread.py` (~1 min),
  `python scripts/run_product.py`, `python scripts/analytic_scaling.py`.
  Versions: Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3. Seeds: heavy/spread 20261215 (random $X$),
  greedy 7; optimisers seeded in code. All $W$ values are exact-rational brackets;
  float optimiser values are labelled candidates only.
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round4-multimodulus-01 | round4-multimodulus | simultaneous multi-modulus capacity (ML3 successor) | Thm M proved for AP/mixed covers; SS5 family one-step unreachable; ML3-min open at ML3-mix-extract | MULTIMODULUS.md | ML3-mix-extract (whole-set mixed cover)`.
