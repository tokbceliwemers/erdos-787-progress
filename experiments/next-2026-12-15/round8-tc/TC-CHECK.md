# Round 8 Track D — TC shortcut counterexample + sequential exposure + exponent audit

Date: 2026-12-15. Folder: `experiments/next-2026-12-15/round8-tc/`.
Script: `scripts/tc_check.py`; log `results/run_log.txt` (exit 0, all assertions pass).

**Status labels.** [Paper proof] = complete argument here from the
definitions quoted in §1. [Numerical] = `results/run_log.txt` (exact
`Fraction`s unless a float logarithm is explicitly labelled). [Conditional]
= under a named hypothesis. No Lean built/modified; frozen releases
untouched; only this folder written.

**Sources read.** Canonical `AGENTS.md`; `round7-coverage/COVERAGE.md`
§§1,4,5 in full (TC1+TC2 statement §4, caps $T_i$, combined Jensen
$P(E)\exp(E[\sum\log C_i\mid E])$ §4, open step named);
`round6-pinned2/PINNED2.md` in full ($M''_{d\ge\alpha k}$ context,
$\alpha^*=2/(2-\ln2)$, downstream $(\star)$ slack forms);
`round4-pivot-lemmaM/PIVOT-LEMMA-M.md` in full (Lemma M refuted forms,
per-insertion ratio); `round2-threshold/THRESHOLD.md` ledger §§1–3
(fresh-rank charges, $d_0$ provenance) for Task 3.

**Notation clash warning.** The brief's Task-1 parameter is written
$\ell$ below ($\ell=k$), to avoid confusion with $L_{569}=4000H$
(THRESHOLD) and the downstream tolerance constant $L$ in
$(\star)$ $\Lambda_k<2Lk^2-2\log k$, $L\ge4\times10^4$ (COVERAGE §1).

---

## 0. Verdict

1. **TC1+TC2 shortcut is refuted (Task 1) [Paper proof].** The family
   §2 ($m=k-1$, $d=2k$, $\ell=k$, $B=\ell^2$, internal edges $\equiv1$,
   $H$ large) passes Row$_d$/C2$_d$/G2k under COVERAGE §1's exact
   definitions and cost condition $((4B)^k)^3\le2^p$, has true
   insertion ratio $R=1$, but for **every** choice of caps
   $T_i\in(0,\infty)$ the combined Jensen bound
   $J:=P(E)\exp(E[\sum\log C_i\mid E])$ satisfies
   $\log J=-(1+o(1))(k-1)\log k\to-\infty$, whereas TC1+TC2 (sharp or
   weak, with $m/d+m/k+1\le5/2$) would force $\log J\ge-O_\alpha(1)$.
   Hence TC1 and TC2 cannot both hold for any caps on this passing
   family. This does **not** refute $M''_\alpha$ ($R=1$) nor the
   $\gamma_i$-based uniform-$\mu_A$ proof (COVERAGE §3.2): the error
   is applying the clamped/log step to the pointwise variables
   $C_i=F_{ij_0}(W_i,Y)$ instead of the averaged column means
   $\gamma_i(y)=E_{x_i}F_i(x_i,y)$. COVERAGE §4's claim "TC1+TC2 are
   true in every family computed" is superseded by this family.

2. **Sequential exposure: scheme proved, general mass estimate open
   (Task 2) [Paper proof + Conditional].** For any ordering,
   $R\ge\delta^m\cdot(\text{surviving mass})$ with an exact recursion
   (§3.1). The mass is $\ge\eta'(\alpha)>0$ in the uniform-$\mu_A$
   and singleton-$A$ subcases (same $\gamma$-coverage lemma), and in
   the Task-1 family the mass is $\approx1$ — sequential conditioning
   repairs the TC failure there. In general, mass
   $\ge\exp(-O(m))$ for a greedy ordering is **equivalent** to a
   per-step survival estimate (SEQ, §3.3) for conditional means under
   the sequentially tilted measure; this is not implied by Row /
   $E[g_i]=1$ / marginal moments (exact abstract obstruction §3.4),
   and the natural passing-class obstruction candidates
   (singleton cross, diagonal-coupled internal) fail C2/G2k by exact
   computations (§3.4, script §S4). No family passing the tests with
   every ordering losing $\exp(-\omega(m))$ was found. SEQ would give
   only the **weak** form $\exp(-C_{\rm seq}|A|)$ (the $\delta^m$
   factor), sufficient downstream iff $C_{\rm seq}\le4L$.

3. **Exponent audit: $E(a)=2a+9$ correct for $a\le2$, but the
   $\alpha^*$ infimum in R6/COVERAGE §5 mixes coefficient with
   exponent (Task 3) [Paper proof].** Recomputed branch exponents
   (§4): fresh C2 $=3a+2$, G2k $=8$, Row-frozen $=4a$, Row-rerouted
   $=3a$; seeds $=a+\text{fresh}$; radius $=a+1$; $H$-exponents
   $7,2,9$ unchanged. $E(a)=2a+9$ iff $a\le2$ (G2k branch dominates;
   crossover at $a=2$, $E=13$). **Correction:** $d\ge\alpha k$ is a
   *coefficient* constraint: $d_0=\alpha k$ has exponent $a=1$, so
   conditional on $M''_\alpha$ ($\alpha>\alpha^*$) the exponent is
   $\boxed{E=11}$, not $2\alpha^*+9\approx12.06$. The claims
   "$E=2a+9$ for every $a\ge\alpha$, infimum $2\alpha^*+9$" (R6 §7,
   COVERAGE §5) conflate the exponent $a$ in $d_0=k^a$ with the
   coefficient $\alpha$ in $d\ge\alpha k$ and are withdrawn.
   Audit of all other $d_0$-uses at $d_0=\alpha k$ (§4.3): every
   frozen parameter (η, λ, ε's, trim, smoothing, $p_{569}$,
   `mmin`/carrier) eases or is unchanged; the sole blocker is the
   pivot (★) $d\ge9216k^2$, which is exactly what $M''_\alpha$
   replaces.

---

## 1. Definitions used (COVERAGE §§1,3,4 verbatim substance)

Vertices $[k]$, finite nonempty $X_i$, uniform product $\mu$.
Per-edge kernels $F_{ij}:X_i\times X_j\to[0,B]$. Tests at general
$d\ge1$, even $p\ge2$, **cost condition $((4B)^k)^3\le2^p$**:
```
Row_d : ∀x, E_y F_ij(x,y) ≥ 1-1/d
C2_d  : U_{2,d(p+1)}(F_ij) ≤ 2^{p+1}
G2k   : U_{2k,kp}(F_ij) ≤ 2^{kp}
U_{r,s}(K) = E_{x^r}[(E_y ∏_a K(x_a,y))^s] = E_{x^r,y^s} ∏_{a,b}K(x_a,y_b)
```
With $P_I=\prod_{i<j\in I}F_{ij}$, $Z_I=E_\mu P_I$, $A$ with $Z_A>0$,
$j_0=\max$ outside $A$, $m=|A|$: tilted measure
$d\mu_A/d\mu=P_A/Z_A$ on $\prod_{i\in A}X_i$; insertion ratio
$R=Z_{A\cup\{j_0\}}/Z_A=E_{\mu_A}H_{A,j_0}$,
$H(w_A)=E_y\prod_{i\in A}F_{ij_0}(w_i,y)$.

**Joint variables (COVERAGE §3, first paragraph).**
$(W,Y)$, $W\sim\mu_A$, $Y$ uniform independent,
$\boxed{C_i=F_{ij_0}(W_i,Y)}$, $R=E\prod_iC_i$.
$\gamma_i(y)=E_{x_i}F_i(x_i,y)$ is a *different* object (column mean),
used only in the uniform-$\mu_A$ proof (§3.2) where
$R=E_y\prod_i\gamma_i(y)$ by independence.

**TC statement (COVERAGE §4).** Fix $\delta=\eta(\alpha)/2\in(0,1)$,
$\eta(\alpha)=1-1/\alpha-(\ln2)/2$, caps $T_i>0$ chosen from the
marginal law of $C_i$, $E=\{\forall i,\;C_i\ge\delta\}$:
$$\text{(TC1) }(\textstyle\prod_iT_i)P(E)\ge c(\alpha)\ \text{[sharp]},\quad
\ge\exp(-C_1(m/d+m/k+1))\ \text{[weak]};$$
$$\text{(TC2) }E\big[\textstyle\sum_i\log(T_i/C_i)\mid E\big]\le C(\alpha)
\ \text{[sharp]},\quad\le C_2(m/d+m/k+1)\ \text{[weak]}.$$
TC1+TC2 $\Rightarrow$ $R\ge(\prod T_i)P(E)
\exp(-E[\sum\log(T_i/C_i)\mid E])$ by conditional Jensen on $E$.
The right side equals $J:=P(E)\exp(E[\sum\log C_i\mid E])$ for
**every** cap choice (the $\sum\log T_i$ cancel):
$$(\textstyle\prod T_i)P(E)e^{-E[\sum\log(T_i/C_i)\mid E]}
=P(E)\exp\big(E[\textstyle\sum\log C_i\mid E]\big)=J. \tag{1.1}$$
Erratum carried forward: $EF^{2k}\ne U_{1,2k}=E_xr(x)^{2k}$;
$E\gamma_i^{2k}=U_{1,2k}(F_i^\top)\le2$ is controlled, $EF^{2k}$ is not.

---

## 2. Task 1 — Exact verification of the TC shortcut counterexample

### 2.1 Construction

Fix $k\ge2$; put $m=k-1$, $d=2k$ (so $\alpha=2>\alpha^*$),
$\ell=k$, $B=\ell^2$.
Vertices: $A=\{0,\dots,m-1\}$ plus $j_0$.
Spaces: $X_i=[H]$ for $i\in A$ ($H$ a finite integer chosen in §2.3);
$$X_{j_0}=[\ell^3]^{A\times[H]},\qquad
Y=(Y_{i,x})_{i\in A,x\in[H]}\ \text{uniform (independent coordinates).}$$
Cross kernel: $F_i(x,y):=g(Y_{i,x})$ where
$g:[\ell^3]\to\{0,1,\ell^2\}$ with
$$g=1\ \text{on }\ell^2\text{ values},\qquad
g=\ell^2\ \text{on }\ell-1\text{ values},\qquad
g=0\ \text{else}\ (\ell^3-\ell^2-\ell+1\text{ values}),$$
i.e. $P(g=1)=1/\ell$, $P(g=\ell^2)=(\ell-1)/\ell^3$, $P(g=0)=1-1/\ell-
(\ell-1)/\ell^3$ (disjoint coordinate values).
Internal edges ($i<j$ in $A$): $F_{ij}\equiv1$.
$p$: least even integer with $((4B)^k)^3\le2^p$ (§2.3).
$\delta=\eta(2)/2\approx0.0767\in(0,1)$; all §2.4 computations hold
for any $\delta\in(0,1]$.

### 2.2 Row means, $Z$ values, true ratio [Paper proof; Fractions in script §S1–S2]

For every $i\in A$, $x\in[H]$:
$E_YF_i(x,y)=E[g]=\frac1\ell\cdot1+\frac{\ell-1}{\ell^3}\cdot\ell^2
=\frac1\ell+\frac{\ell-1}{\ell}=1\ge1-1/d$ ✓ Row$_d$ (slack).
Internal rows $=1$ ✓. $0\le F\le B=\ell^2$ ✓.

Joint laws: internal $\equiv1\Rightarrow P_A\equiv1$, $Z_A=1$,
$\mu_A=\mu$ uniform product, $W_i$ iid uniform $[H]$ independent of $Y$.
$C_i=g(Y_{i,W_i})$ are **iid** with law $g(U)$: conditional on
$W=w$ the coordinates $Y_{i,w_i}$ are distinct (distinct $i$) hence
independent uniform $[\ell^3]$; joint probabilities factorise
(script §S2 asserts this by enumeration on the miniature).

True ratio: $R=E\prod_iC_i=\prod_iEC_i=1^m=1$ (independence, mean 1).
Equivalently $Z_{A\cup\{j_0\}}=E_Y\prod_i\gamma_i(Y)=
\prod_iE\gamma_i=1$ ($\gamma_i$ depends on block $\{i\}\times[H]$,
independent across $i$; $E\gamma_i=1$). So $Z_A=Z_{A\cup\{j_0\}}=1$,
ratio $=1$ exactly. [Numerical: miniature enumeration §S2 gives
$E\prod C_i=1$ exactly.]

### 2.3 Grid tests: marginal moments huge, grid moments pass [Paper proof]

Marginal moments of $g$ (script §S1, exact):
$\mu_q:=E[g^q]=\frac1\ell+(\ell-1)\ell^{2q-3}$; in particular
$\mu_1=1$, $\mu_2=\ell^2-\ell+1/\ell<B$, and
$\mu_{2k}\approx\ell^{4k-3}$ (e.g. $\log_2\mu_{2k}\approx89.8$ at
$k=8$) — so $E[F^{2k}]\le2$ is **false**, as expected from the
erratum. The grid test is not a marginal moment:

**Exact $U_{r,s}$ formula.** Fix $i$, $x^r\in[H]^r$, $y^s\in X_{j_0}^s$.
$\prod_{a,b}F_i(x_a,y_b)=\prod_{a,b}g((y_b)_{i,x_a})$.
Condition on $x^r$ with distinct values $x_{(1)},\dots,x_{(t)}$ of
multiplicities $m_1,\dots,m_t$ ($\sum m_j=r$): for each column $b$
the values $(y_b)_{i,x}$ at distinct $x$ are independent uniform
$[\ell^3]$, so $E_{y_b}\prod_a g=\prod_j\mu_{m_j}$, and columns are
iid, giving factor $\prod_j\mu_{m_j}^s$. Hence
$$U_{r,s}(F_i)=E_{x^r}\Big[\prod_{j=1}^{t}\mu_{m_j}^{\,s}\Big]
\quad\text{(exact)}. \tag{2.1}$$
All-distinct rows ($t=r$, all $m_j=1$): factor $1^s=1$.
Otherwise $t\le r-1$ and, since $g\le B$ gives
$\mu_q=E[g^q]\le B^{q-1}\mu_1=B^{q-1}$,
$\prod_j\mu_{m_j}^s\le B^{s(r-t)}\le B^{sr}$.
$P(\text{any collision})\le\sum_{a<b}P(x_a=x_b)=\binom r2/H$ (union
bound). Therefore
$$\boxed{U_{r,s}(F_i)\le1+\binom r2 B^{rs}/H} \tag{2.2}$$
— the bound form stated in the brief, verified from COVERAGE §1's
definition. For $r=2$ this is exact:
$U_{2,s}=1-\frac1H+\mu_2^s/H$ (script §S2 brute-force check:
$29/8$ both ways on the miniature).

**Choice of $H$ and $p$ (order of quantifiers).**
$p$ first: COVERAGE §1 cost condition $((4B)^k)^3\le2^p$ with
$B=k^2$ forces $p\ge3k\log_2(4k^2)$; take the least even such $p$
(script §S1: $p=24,48,72,100,130,160,192$ for $k=2,\dots,8$).
*Remark on brief's $p=6k$ suggestion:* $p=6k$ is the $B=1$ quotient
choice (PINNED2/ R5: $((4\cdot1)^k)^3=2^{6k}$); for $B=k^2\ge4$ it
**violates** the stated cost condition ($3k\log_2(4k^2)>6k$ for all
$k\ge2$, script §S1). COVERAGE §1 is unambiguous, so the least even
$p$ satisfying it is used; nothing in the argument needs $p$ small —
larger $p$ only enlarges the thresholds $2^{p+1},2^{kp}$ and the
required $H$ below.
Then choose integer $H$ large enough that both collision terms
$\le1$: $H>\binom r2B^{rs}$ for $(r,s)=(2,d(p+1))$ (C2) and
$(2k,kp)$ (G2k). Script §S1: $\log_2H_{\rm needed}\approx400$
($k{=}2$) to $\approx147463$ ($k{=}8$) — finite for each fixed $k$.
Then $U_{2,d(p+1)}\le2\le2^{p+1}$ ✓ C2$_d$ and
$U_{2k,kp}\le2\le2^{kp}$ ✓ G2k. Internal edges: $U\equiv1$ ✓.
All tests pass with $d=2k$, $\alpha=2>\alpha^*$. ∎

### 2.4 $C_i$ law, $P(E)$, conditional log-mean, combined Jensen [Paper proof]

$C_i\stackrel{\rm iid}{\sim}g(U)$ (§2.2), values $\{0,1,\ell^2\}$.
For $\delta\in(0,1]$:
$$\pi:=P(C_i\ge\delta)=P(g=1)+P(g=\ell^2)
=\frac1\ell+\frac{\ell-1}{\ell^3}=\frac{\ell^2+\ell-1}{\ell^3},
\qquad P(E)=\pi^m.$$
$E=\{\forall i,C_i\ne0\}$ a.s. Conditional log-mean
($\log1=0$):
$$\ell_1:=E[\log C_i\mid C_i\ge\delta]
=\frac{\frac{\ell-1}{\ell^3}\cdot2\log\ell}{\pi}
=\frac{2(\ell-1)}{\ell^2+\ell-1}\log\ell=O\!\Big(\frac{\log\ell}{\ell}\Big).$$
Combined Jensen value $J$ in (1.1):
$$\log J=m\big(\log\pi+\ell_1\big),\qquad
\log\pi=-\log\ell+\log\big(1+\tfrac1\ell-\tfrac1{\ell^2}\big).$$
With $\ell=k$, $m=k-1$:
$\log J=-(k-1)\log k+O(\log k)\to-\infty$; precisely
$\log J/(m/d+m/k+1)\to-\infty$ since $m/d+m/k+1
=\frac{k-1}{2k}+\frac{k-1}{k}+1=\frac52-\frac{3}{2k}<\frac52$
(script §S1: $\log J=-36.13$, ratio $-15.0$ at $k=16$; $J\approx
2\times10^{-16}$ vs true $R=1$).

### 2.5 TC1+TC2 impossible for every cap choice [Paper proof]

Suppose caps $T_i\in(0,\infty)$ (arbitrary functions of $k,i$)
satisfy weak TC1+TC2 with constants $C_1,C_2$ independent of $k$:
$\sum\log T_i+\log P(E)\ge-C_1(\frac52)$ and
$\sum\log T_i-m\ell_1=E[\sum\log(T_i/C_i)\mid E]\le C_2(\frac52)$.
Subtracting: $\log P(E)+m\ell_1=\log J\ge-(C_1+C_2)\frac52$,
bounded below — contradicting §2.4 for large $k$. Sharp TC
($\ge\log c(2)$, $\le C(2)$) is a fortiori contradicted. For the
§3.3 clamp $T_i\equiv1$: TC2 holds ($E[\sum\log(1/C_i)\mid E]=
-m\ell_1\le0$) but TC1 fails directly: $P(E)=\pi^m$,
$\log P(E)/(m/d+m/k+1)\to-\infty$. For $T_i\equiv B=\ell^2$:
TC1 holds ($\ell^{2m}\pi^m\approx\ell^m$) but TC2 fails:
$E[\sum\log(B/C_i)\mid E]\approx2m\log\ell\to\infty$.
By (1.1) no intermediate caps help: the combined bound is
cap-invariant and equals the tiny $J$. ∎

**Resolution of the brief's $\gamma_i$ ambiguity.** If $E$ were
defined with $\gamma_i(y)=\frac1H\sum_xg(y_{i,x})$ (§3.2 object),
then $P(\gamma_i<\delta)\le{\rm Var}(\gamma_i)/(1-\delta)^2
=(\mu_2-1)/(H(1-\delta)^2)\to0$ super fast at the $H$ of §2.3, and
the $\gamma$-version of TC holds trivially here. But COVERAGE §4's
$C_i$ is the §3 joint variable $F_{ij_0}(W_i,Y)$ ("marginal law of
$C_i$ under $\mu_A\otimes$unif"), and §3.3's clamped template is
applied to $C_i$. The brief's numbers ($P(E)\approx1/\ell$ per
coordinate, $E[\log C_i\mid E]=O(\log\ell/\ell)$) match the
$C_i$ interpretation exactly. The family therefore refutes the
$C_i$-based TC route (even at uniform $\mu_A$, where §3.2's
$\gamma$-proof works) — the missing step is averaging over $W_i$
*before* clamping/log, i.e. precisely the sequential route of §3.

---

## 3. Task 2 — Sequential exposure route

### 3.1 Formalisation and the key inequality [Paper proof]

Fix an ordering of $A$ (write $1,\dots,m$), $\delta>0$,
$P_0=\mu_A\otimes{\rm unif}_Y$ on $(W,Y)$,
$\mathcal F_{i-1}=\sigma(Y,W_1,\dots,W_{i-1})$,
$C_i=F_i(W_i,Y)$ (bounded),
$$g_i=E_0[C_i\mid\mathcal F_{i-1}],\quad
M_i=\max(\delta,g_i),\quad r_i=C_i/M_i,\quad
s_i=g_i/M_i=\min(1,g_i/\delta).$$
$g_i,M_i,s_i$ are $\mathcal F_{i-1}$-measurable;
$E_0[r_i\mid\mathcal F_{i-1}]=s_i\le1$.
Define subprobability measures on successive $\sigma$-fields by
$dQ_i/dP_0=\prod_{j\le i}r_j\ge0$; total mass
${\mathfrak m}_i:=Q_i(\Omega)=E_0\prod_{j\le i}r_j\le1$
(induction: ${\mathfrak m}_i=E_0[(\prod_{j<i}r_j)s_i]\le
{\mathfrak m}_{i-1}$ since $s_i\le1$ pointwise).
**Theorem (sequential bound).** For every ordering and $\delta>0$,
$$\boxed{R=E_0\textstyle\prod_iC_i\ge\delta^m\,{\mathfrak m}_m}$$
*Proof.* $\prod C_i=(\prod r_i)(\prod M_i)\ge\delta^m\prod r_i$
pointwise ($M_i\ge\delta$); take $E_0$. ∎
Sampling description: under normalised $\bar Q_{i-1}$,
$W_i$ given the past is drawn from its $P_0$-conditional law
tilted by $C_i$ (density $\propto C_i$, i.e. $C_i/g_i$ if $g_i>0$),
$Y$ is tilted only through past factors. Mass recursion (tower
property, $\prod_{j<i}r_j$ is $\mathcal F_{i-1}$-measurable):
$$\frac{{\mathfrak m}_i}{{\mathfrak m}_{i-1}}
=E_{\bar Q_{i-1}}[s_i],\qquad
{\mathfrak m}_m=\prod_{i=1}^mE_{\bar Q_{i-1}}[s_i]
\quad(\bar Q_0=P_0). \tag{3.1}$$

### 3.2 Proved subcases: mass $\ge\eta'>0$ [Paper proof]

**(a) Uniform $\mu_A$ (internal $\equiv1$).** $W_i$ independent of
$(Y,W_{<i})$, so $g_i=\gamma_i(Y)$ (past $W$ irrelevant).
Integrating $W_i$ given $Y$ factorises:
${\mathfrak m}_m=E_Y\prod_i\gamma_i/\max(\delta,\gamma_i)
=E_Y\prod_is_i(Y)\ge P(\forall i,\gamma_i\ge\delta)
\ge1-\sum_iP(\gamma_i<\delta)\ge\eta'(\alpha)>0$
by COVERAGE §3.2's $\delta$-coverage lemma
($E\gamma_i\ge1-1/d$, $E\gamma_i^{2k}=U_{1,2k}(F_i^\top)\le2$ by grid
monotonicity; $d\ge\alpha k$, $\alpha>\alpha^*$, $k\ge K_0(\alpha)$).
Hence $R\ge\delta^m\eta'(\alpha)=\exp(-O_\alpha(m))$ (weak form).
In the §2 family ${\mathfrak m}_m\approx1$ (γ concentrates), while
the $C_i$-TC bound $J$ is tiny — conditioning on $Y$ first
(averaging $W_i$) is exactly the repair. Script §S3 verifies
${\mathfrak m}_m=E_Y\prod s_i$ exactly on the miniature
($3025/4096$ both ways).

**(b) Singleton $A$ ($|X_i|=1$ for $i\in A$).** $W$ trivial,
$g_i=C_i=\gamma_i(Y)$, same computation; $E\gamma_i^{2k}\le2$ by
transpose grid monotonicity. Mass $\ge\eta'(\alpha)$.

### 3.3 General case: greedy reduction to (SEQ) [Paper proof]

Allow *adaptive* ordering: at step with exposed set $S$, the next
index is chosen deterministically (as a function of the kernels
and $\bar Q_S$, not of the sample) to maximise
$E_{\bar Q_S}[s_i^S]$, $s_i^S=\min(1,g_i^S/\delta)$,
$g_i^S=E_0[C_i\mid Y,W_S]$.
**Sufficient estimate (SEQ):** there is $c(\alpha)>0$ such that at
every step some remaining $i$ has $E_{\bar Q_S}[s_i^S]\ge c(\alpha)$.
Then ${\mathfrak m}_m\ge c^m$ and
$R\ge(\delta c)^m=\exp(-C_{\rm seq}m)$,
$C_{\rm seq}=\log(1/\delta)+\log(1/c)$: the **weak** $M''$ form.
(Sharp $\exp(-O(m/d+m/k+1))$ is unreachable by this route alone:
even ${\mathfrak m}_m=1$ leaves the factor $\delta^m=\exp(-\Theta(m))$
for fixed $\delta<1$.) Averaging form: SEQ follows if
$\frac1{|S^c|}\sum_{i\notin S}E_{\bar Q_S}[1-s_i^S]\le1-c$ at each
step, since $\max_iE[s_i]\ge1-\min_iE[1-s_i]\ge1-\text{average}$.
Downstream sufficiency needs $C_{\rm seq}\le4L$ (weakest form,
COVERAGE §1); for fixed $\alpha>\alpha^*$ this is a condition on
the (unknown) constants $\delta(\alpha),c(\alpha)$.

**Where the proof breaks.** §3.2's coverage lemma needs a moment
bound $E[(\text{conditional mean})^{2k}]\le O(1)$ under the
*current* measure. For the first step, $g_1=\gamma_1^A(Y)
=\sum_xp_1^A(x)F_1(x,Y)$ is the $\mu_A$-tilted column mean and
$$E_0[g_1^{2k}]=E_{x^r\sim(p_1^A)^{\otimes r}}[h(x^r)]
\le\sqrt{U_{2k,2}}\;\|d_1^{(A)}\|_2^{2k}\le2\|d_1^{(A)}\|_2^{2k}
\tag{3.2}$$
($r=2k$, $h=E_y\prod_aF(x_a,y)$; Cauchy–Schwarz against uniform;
$U_{2k,2}\le4$ by grid-norm monotonicity from G2k). Uniform-grid
control ($E[(\gamma^{\rm unif})^{2k}]\le2$) does **not** give
$E[(g_1)^{2k}]\le2$; even granting $\|d_1\|_2\le C(\alpha)$
(itself open at $\alpha>\alpha^*$, COVERAGE §3.3) gives only
$\exp(O(k))$, i.e. coverage $P(g_1<\delta)\le1-c$ rather than
$\sum q_i<1$. For later steps the relevant object is
$E_{\bar Q_S}[(g_i^S)^{2k}]$ / $P_{\bar Q_S}(g_i^S<\delta)$ under
the *sequentially tilted* past law — strictly stronger than any
marginal statement. Row gives only $E_0[g_i]\ge1-1/d$ for every $i$
(pointwise row means integrated over $W_i\mid W_S$).

### 3.4 Exact obstructions to the naive step; candidates fail the tests

**Abstract obstruction (Row + $E[g_i]=1$ insufficient).**
Deterministic $W$ (given past) with $C_i=g_i=\varphi(Y_i)$ iid
Task-1 $\varphi$-blocks: $E[g_i]=1$ but
$E[s_i]=P(\varphi\ge\delta)=\pi_\ell\approx1/\ell$,
${\mathfrak m}_m=\pi_\ell^m=\exp(-m\log\ell)=\exp(-\omega(m))$
($\ell=k=m+1$), same for every ordering (script §S4).
So SEQ cannot follow from first moments; the grid tests must be
used essentially. Two attempts to realise this inside the passing
class fail exactly:

- *Singleton-A realisation* ($X_i$ singleton, same $\varphi$):
  $U_{r,s}=(E\varphi^r)^s$; C2$_d$ requires $\mu_2\le2^{1/d}$ but
  $\mu_2\approx\ell^2$. At $k=\ell=4,d=8$: $\log_2U_{2,d(p+1)}-
  (p+1)=+2038$ bits (script §S4). **Fails C2.**
- *Diagonal-coupled realisation* ($X_i=[H]$, internal equality
  kernel $F=c\mathbf1_{x=y}$, $c=H(1-1/d)$, forcing
  $W_i$ given past toward one value): $U_{r,s}\ge$
  (all-equal term) $=H^{1-r-s}c^{rs}$ (all terms $\ge0$). At
  $H=8,c=7,k=4,r=8,s=232$: $\log_2$ term $=4493.5$ vs G2k budget
  $kp=232$. **Fails G2k by $4261$ bits** (script §S4; exact
  $U_{2,2}=81/64$ sanity at $H=4,c=3$).
- *Soft $S\times S$ reward* (COVERAGE §2.3 mechanism): the
  necessary G2k term $\alpha_S^{2k+kp}\theta^{2kkp}\le2^{kp}$
  bounds $\log\theta\le\log(1/\alpha_S)(\frac1{2k}+\frac1{kp})
  +\frac{\log2}{2k}$; posterior
  $P(W_i{=}0\mid\text{past all }0)\le
  \theta^{i-1}/(\theta^{i-1}+H-1)$ stays small (formula evaluation
  $\le0.028$ at $i-1=7,H=1024,k=8,p=192$, script §S4, labelled
  illustrative). Effective conditional support stays large;
  $\gamma$ still concentrates. This is the §2.3 factor-2 barrier
  in sequential form.

**Outcome (Task 2).** Theorem: (3.1) inequality + recursion +
subcase masses (§§3.1–3.2). Exact obstruction: to proving SEQ
from Row/marginal moments (§3.4 abstract family) and to the two
natural passing-class realisations (they fail C2/G2k exactly).
**Open:** SEQ for general $\mu_A$ under Row/C2/G2k at
$d\ge\alpha k$ — no passing family with every ordering losing
$\exp(-\omega(m))$ was found, and §3.4 suggests G2k's
$1/(2k)$-exponent is precisely what blocks the obstruction
mechanisms. SEQ is weaker than sharp TC (per-step constant
survival vs total $\exp(-O(1))$) but still unproved; it is the
sequential form of the same transfer-of-coverage step.

---

## 4. Task 3 — Exponent arithmetic audit

### 4.1 Ledger recomputation for $d_0=k^a$ [Paper proof; script §S5 exact in $a$]

Frozen ledger (THRESHOLD §1): steps $\le(2/\delta_{\min})
\log(1/\alpha_0)$, $\delta_{\min}=1/(100000d_0)$,
$\log(1/\alpha_0)\le L_{569}=4000H$; fresh charge
${\rm newRank}\sim s^2L_1L_2r^2/\varepsilon$ (C2/G2k) or frozen
${\rm momentRankBudget}\le10^9(r/\varepsilon)^2p'^2L^2$ (Row);
radius per step $\le2k\log(2/\lambda)+O(kH)$; seeds $=$ steps
$\times$ fresh; volume exponent $=$ seeds $+$ radius (in $k$).
With $d_0=k^a$, $p\sim kH$ ($p_{569}$: $k^1H^1$, THRESHOLD §1.1):

| branch | $s$ | $1/\varepsilon$ | other $k$-factors | fresh $k$-exp |
|---|---|---|---|---|
| C2 $(R{=}2)$ | $d_0(p{+}1)\sim k^{a+1}$ | $\varepsilon_C=1/(32d_0)$: $k^a$ | $L_1L_2r^2$: $H$ only ($r=O(H)$; $\log(1/\varepsilon_C)=\log d_0=a\log k=O(H)$ log-only) | $2(a{+}1)+a=\mathbf{3a+2}$ |
| G2k $(R{=}2k)$ | $kp\sim k^2$ | $\varepsilon_G=1/(32k)$: $k^1$ (no $d_0$) | $L_2\sim kH$, $r^2\sim(kH)^2$ | $4+1+2+1=\mathbf8$ |
| Row frozen | $p'\sim k^aH$ ($\sim d_0\log(1/e)$, $e\sim1/d_0$) | $(r/\varepsilon_{\rm row})^2$: $\varepsilon_{\rm row}=1/(16d_0)$, $k^{2a}$ | $p'^2$: $k^{2a}$ | $\mathbf{4a}$ |
| Row rerouted (`increment569`) | $P\sim p'\sim k^aH$ | $1/e\sim d_0$: $k^a$ | $L^2r^2$: $H$ only | $2a+a=\mathbf{3a}$ |

Checks at $a=2$: C2 $8$, G2k $8$, Row-frozen $8$, Row-new $6$ —
matching THRESHOLD §1.2/§3.4 exactly.
Steps $k$-exp $=a$ ($\delta_{\min}\sim1/d_0$,
$\log(1/\alpha_0)\sim H$). Radius $k$-exp $=a+1$: per-step
$2k\log(2/\lambda)$ contributes $k^1$; $\lambda={\rm dens}/
(10^9d_0\cdot{\rm rank})$ gives $\log(1/\lambda)\supset\log d_0
=a\log k=O(H)$ — log/$H$ factor only. Hence
$$\text{seeds}_{\rm C2}=4a+2,\ \text{seeds}_{\rm G2k}=a+8,\
\text{seeds}_{\rm RowF}=5a,\ \text{seeds}_{\rm RowN}=4a,\
\text{radius}=a+1,$$
$$E(a)=\max(\text{seeds})+(a+1)=
\begin{cases}2a+9,&a\le2\ \text{(G2k branch dominates; crossover at }a=2),\\
6a+1\ \text{(frozen Row)}\;/\;5a+3\ \text{(rerouted)},&a\ge2.\end{cases}$$
(Script §S5 verifies with exact `Fraction` $a\in\{0,\frac12,1,
\frac54,\frac32,2,\frac52,3\}$.) $H$-exponents (all branches):
fresh $H^6$ ($s^2\!:\!H^2$, $L_1L_2\!:\!H^2$, $r^2\!:\!H^2$;
$p'^2\!:\!H^2$ since $\log(1/e)=O(H)$), steps $H^1$, seeds $H^7$,
per-step radius $H^1$, radius $H^2$, **volume $H^9$,
$a$-independent** ✓ (brief's claim verified; for $a\to0$ the max
branch is still G2k with $H^6$).

Note: COVERAGE §5's "$E=2a+9$ for every $a\ge\alpha$" is also
literally inaccurate for $a>2$ under either Row branch; the
relevant range below is $a\in[1,2]$ where it is correct.

### 4.2 The coefficient/exponent conflation and correction [Paper proof]

$M''_\alpha$ (PINNED2 §7, COVERAGE §5) hypothesises systems at
$d\ge\alpha k$ ($\alpha>\alpha^*$) — a condition on the **ratio**
$d/k$. In the ledger, $d_0$ plays the role of $d$. Two
parametrisations:
- $d_0=k^a$: exponent $a$ (frozen $a=2$: $9216k^2$). Condition
  $d_0/k=k^{a-1}\ge\alpha$ holds eventually iff $a>1$ (any fixed
  $\alpha$), borderline at $a=1$.
- $d_0=\alpha k$: exponent $\mathbf{a=1}$, coefficient $\alpha$.
  Steps $\sim\alpha kH$ ($k^1$), C2 fresh $k^5$ (coeff. $\alpha^3$),
  Row-frozen $k^4$, G2k $k^8$ dominates; seeds-exp $=9$, radius
  $=2$, $\mathbf{E=11}$.

R6 §7 / COVERAGE §5 argue "$E=2a+9$ for every $a\ge\alpha$,
infimum $2\alpha^*+9\approx12.06$ as $a\downarrow\alpha^*$".
This substitutes the coefficient threshold $\alpha\approx1.53$
into the exponent slot $a$. Counterexample to the inference:
$d_0=2k$ satisfies $d_0/k=2>\alpha^*$ ($M''_2$ applies) with
$a=1$, giving $E=11\ne2\cdot2+9$. **Corrected statement:**
conditional on $M''_\alpha$ (weak form with $C\le4L$, or sharp
form with fixed $C'$), for every fixed $\alpha>\alpha^*$ the
choice $d_0=\alpha k$ ($a=1$) is admissible and gives
$\boxed{E=11,\ H^9}$; $d_0=k^a$, $1<a\le2$, gives $E=2a+9\in(11,13]$.
The exponent $11$ is attained for each fixed $\alpha>\alpha^*$;
only the limiting hypothesis at $\alpha=\alpha^*$ is excluded
($\eta(\alpha)\to0$; soft-cover minimum $\sqrt2\eta(\alpha)\to0$,
COVERAGE §2.1). Coefficient $\alpha$ (and the $M''$ constant
$C_\alpha$) affect only the constant $C$ in
$\exp(Ck^{11}H^9)$ and the $(\star)$ condition $C\le4L$ — not the
exponent. The $E\to9$ floor ($a\to0$, R4 §7) would require
$M''$ at $d_0=O(1)$, i.e. $d/k\to0$: refuted (quotient $d<k$,
cover $d\le D_k$). Literal $E=11$ via $a=1$ *without* the
$\alpha>\alpha^*$ restriction remains false (R6 §2 at $d=k$,
coefficient $1<\alpha^*$); with coefficient $\alpha>\alpha^*$ it
is exactly the $M''_\alpha$ conditional.

### 4.3 Audit of all other $d_0$-uses at $d_0=\alpha k$ ($a=1$) [Paper proof]

Each entry: frozen use (THRESHOLD refs) → effect of
$9216k^2\to\alpha k$ (smaller $d_0$).

| parameter | frozen | at $a=1$ | verdict |
|---|---|---|---|
| Row test $1-1/d_0$ | $1-1/(9216k^2)$ | $1-1/(\alpha k)$ weaker | eases ✓ |
| C2 test $\|F\|_{2,d_0(p+1)}\le2^{1/(2d_0)}$ | $s_C\sim k^3H$ | $s_C\sim k^2H$, bound $2^{1/(2\alpha k)}$ larger | eases ✓ ($s_C\varepsilon_C=(p+1)/32$ indep. $d_0$: sifting/cost unchanged) |
| $\varepsilon_C,\varepsilon_{\rm row}$ | $k^{-2}$ | $k^{-1}$; $1/\varepsilon$ charges drop (§4.1) | eases ✓ |
| slack $\eta={\rm dens}/(100000d_0)$, $\delta_{\min}$ | $\sim k^{-2}$ | $\sim(\alpha k)^{-1}$; steps $k^1H$ | eases ✓ |
| scale $\lambda={\rm dens}/(10^9d_0{\rm Rp})$ | tiny | larger by $\sim k$; $\lambda\le1/(100{\rm Rp})$ since ${\rm dens}\le1\le10^7d_0$ ($k\ge9216$); $200{\rm Rp}\lambda/\eta=0.02$ (ratio $d_0$-independent, THRESHOLD Step `:377–406`) | holds ✓ |
| $\log(2/\lambda)\le3900H$ | uses $\log d_0\le2\log k+O(1)$ | $\log d_0=\log k+O(1)$ smaller | eases ✓ |
| trim $\theta=1/(10000d_0)$ | — | larger: kept factor $1-\theta\ge1/2$ ($d_0\ge1$); Bad fraction $1/(10000d_0k)$ larger ⇒ $\log(2|D|/|C|)=O(H)$ smaller (THRESHOLD §2.1) | eases ✓ |
| smoothing $r=\lceil\log_2(2/\nu)\rceil$ | $\le10^5H$ ($10^5kH$ G2k) | $\log(1/\varepsilon)$ halves; frozen bounds still valid; G2k $r$ ($d_0$-free) unchanged | eases ✓ |
| $p_{569}$, $L_{569}$ | $2\lceil500000kL_{569}\rceil$, $4000H$ | $d_0$-free; cost $((4B)^k)^3\le2^p$ via $B\le e^{L_{569}}$ worst case | unchanged ✓ |
| `mmin` $=\lceil e^{4k^2L_{569}}\rceil$, carrier $e^{6k^2L_{569}}$ | no $d_0$ (THRESHOLD §2.1) | — | unchanged ✓ |
| `gram_k` pivot (★) $12/\sqrt{d_0}\le1/(8k)$ | needs $d_0\ge9216k^2$ | at $\alpha k$: $12/\sqrt{\alpha k}\gg1/k$; termwise sum $\le k\cdot\theta\to\infty$ | **fails — sole blocker** |
| $Z$-lower-bound interface | $Z_I\ge2^{-|I|}$ | replaced by $M''_\alpha$: $Z_I\ge\exp(-C|I|(|I|-1)/2)$; collision margin tolerates $\log(1/Z)\lesssim2Lk^2$ (THRESHOLD §6), i.e. needs $C\le4L$ | conditional ✓ |

Fresh-charge dominance at $a=1$ is G2k ($k^8H^6$, $d_0$-free,
interior $1536\cdot10^{46}<\Delta_{\max}=10^{62}k^8H^6$,
THRESHOLD §1.2), so $\Delta_{\max}$ itself is unchanged;
seeds $k^9H^7$, radius-log $k^2H^2$, volume $k^{11}H^9$.
**Conclusion:** no downstream $d_0$-use forces $a\ge2$ or
$a\ge\alpha$; the exponent drop $13\to11$ is blocked solely by
the pivot step, which is precisely the assumed $M''_\alpha$.
Unconditional remains $E=13$ (frozen $a=2$).

### 4.4 Downstream conditional (corrected) [Conditional]

Assume weak $M''_\alpha$: ratio $\ge e^{-C|A|}$ with $C\le4L$
($L$ downstream tolerance), or sharp form with fixed $C'$.
Then $\Lambda_k\le Ck(k-1)/2<2Lk^2-2\log k$ ($(\star)$, $k\ge9216$),
`mmin` unchanged, and with $d_0=\alpha k$ the ledger gives
$E=11$ ($H^9$). If $C_\alpha\to\infty$ as $\alpha\downarrow\alpha^*$
(as in §3.2-type proofs), restrict to $\{\alpha:C_\alpha\le4L\}$;
the exponent statement is unaffected.

---

## 5. Experiment record

- **ID/date/track:** 2026-12-15-round8-tc-01 / R8-D.
- **Exact claims, quantifiers, hypotheses:**
  (T1) For each $k\ge2$, the §2.1 system ($m=k-1$, $d=2k$, $\ell=k$,
  $B=k^2$, $p$ least even with $((4B)^k)^3\le2^p$, $H$ finite large)
  passes Row$_{2k}$/C2/G2k (COVERAGE §1 defs), has $R=1$, and
  violates TC1+TC2 for all caps (sharp and weak forms).
  (T2) For any system, ordering and $\delta>0$,
  $R\ge\delta^m{\mathfrak m}_m$ with (3.1); mass $\ge\eta'>0$ if
  $A$-internal $\equiv1$ or $A$ singleton; general greedy mass
  $\ge e^{-O(m)}$ ⟺ (SEQ).
  (T3) $E(a)$ piecewise as §4.1; $d_0=\alpha k\Rightarrow E=11$
  conditional on $M''_\alpha$; R6/COVERAGE infimum $2\alpha^*+9$
  withdrawn as coefficient/exponent conflation.
- **Method:** verbatim COVERAGE §1/§4 definitions; exact
  $U_{r,s}$ conditioning on row multiplicities (2.1)–(2.2);
  sequential subprobability kernels and tower recursion;
  THRESHOLD ledger recomputation branch by branch.
  Arbitrary hosts (no `kernel455` restriction) for T1/T2;
  T3 is carrier-arithmetic audit conditional on $M''_\alpha$.
- **Reproduce:** `python scripts/tc_check.py` (Python 3.11+,
  stdlib only, deterministic, no seeds; §S1 Fractions +
  labelled float logs, §S2–S3 exact enumeration, §S4 exact/log2,
  §S5 `Fraction` exponents). Output `results/run_log.txt`, exit 0.
- **Verdict:** T1 **refuted TC route** (TC1+TC2 false on a passing
  family, all caps; $M''_\alpha$ itself not refuted, $R=1$).
  T2 **proved scheme + subcases; general SEQ open** (exact
  obstruction to moment-only proof; obstruction candidates fail
  tests exactly). T3 **audit complete**: $E(a)=2a+9$ ($a\le2$)
  verified, infimum corrected $12.06\to11$ (conditional on
  $M''_\alpha$), sole $a\ge2$ blocker isolated to pivot (★).
- **Evidence:** this file; `scripts/tc_check.py`,
  `results/run_log.txt` (SHA-256 in `EXPERIMENT.md`). Independent
  checks: brute-force $U_{2,2}$ and $E\prod C_i$ (§S2),
  ${\mathfrak m}_m=E_Y\prod s_i$ (§S3), $E(a)$ assertions (§S5).
- **What failed, and why (precise steps):**
  (i) Pointwise clamp/log (TC) — §2: $C_i$ compensated tail is
  invisible after clamping at any fixed cap; combined Jensen is
  cap-invariant (1.1) and tiny.
  (ii) Marginal-moment proof of SEQ — §3.4: $E[g_i]=1$ allows
  $E[s_i]\approx1/\ell$; realisations fail C2/G2k exactly.
  (iii) $a\ge\alpha$ translation — §4.2: units error
  (coefficient vs exponent).
- **Next step:** prove (SEQ) under Row/C2/G2k at $d\ge\alpha k$
  (sequential transfer for conditional means $\gamma_i^{S}$ under
  $\bar Q_S$, via a centred row-profile leaf inequality), or find
  a passing family violating (SEQ) at every ordering; either
  resolves weak $M''_\alpha$ via §3.1 with $E=11$ downstream.

Label summary: §2 construction/tests/TC-impossibility, §3.1–3.3
scheme/reduction, §4 audit [Paper proof]; §3.2 subcase mass uses
COVERAGE §3.2 coverage lemma [Paper proof there]; numerics
[Numerical] (exact where stated); §4.4 [Conditional] on
$M''_\alpha$ as stated.
