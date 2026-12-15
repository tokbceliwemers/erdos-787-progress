# Round 3 Track R3-B (2026-12-15): ML3-extract′ — combined-residue-class strengthening of Cap-PR

- **Track / scope:** `experiments/next-2026-12-15/round3-ml3-extract/` only.
  Paper mathematics + light numerics. **No Lean was run.** Frozen 1/13 releases untouched.
- **Sources read first:** canonical `AGENTS.md`; `round2-ml3/ML3.md` (ML3-min
  equivalence §1.2, Cap-PR §3, ML3-extract′ §4.1, two-AP borderline §4.3);
  overnight `phase4-fourier/FOURIER.md` ($D^*$, $R(F)$, $W\ge n^2/R$);
  audit `STATUS.md` §H.3 (net lemma), §H.4 (Lemma M lineage).
- **Labels:** [Proved here] complete paper argument. [Quoted] named standard
  input. [Numerical-exact] integer-exact computation in `scripts/`.
  [Toy] finite scaling analogue, **not** literal $A=C\lambda^3$ regime.
  [Heuristic] unproved scaling remark, never load-bearing.

## Verdict summary

| Object | Verdict |
|---|---|
| ML3-extract′ as stated in ML3 §4.1 (per-class $B_s$) | **REFUTED** [Proved here §5]. Counterexample family: union of $k=\lceil A^{2/5}\rceil$ prime-step APs at density $\asymp A^{-6}$. It satisfies span/max-gap/size, $W\le\mathrm{thr}$, $D_{\mathrm{low}}\gg D_0$ for every fixed $D_0$ (large $N$), yet $B_s(F,A)\gg 2n$ for **every** $2\le s\le n/(4A)$. Modulo only [Quoted PNT] prime-interval existence. |
| Two-AP borderline (ML3 §4.3, $B_{s_1s_2}\approx2n+2sA$) | **ML3 arithmetic overcounts by factor 2** [Proved here §3, Numerical-exact §7]. Correct value $B_{s_1s_2}\approx n+2sA$ (exact formula in §3.1). Hence EXT **holds** for two-AP unions at $t_R$ scaling; combined classes are not needed there. |
| Combined-class Cap-PR (single modulus $s$, partition of $\mathbb Z/2s\mathbb Z$) | **Defined and proved valid** [Proved here §4.1]; $\le B_s$ always; strong on AP+point toy (threshold $142$ vs per-class $24$, exact $\alpha=159$). **But also refuted as an EXT replacement for the §5 family**: $B^{\mathrm{comb}}_s\ge (A/8k)n\gg2n$ for all $s\le n/(4A)$ [Proved here §5.6]. |
| Slack reformulation $B_s<2n+O(sA)$ | **Refuted** by same family (§6.2): $B_s\gg2n+CsA$ for every fixed $C$; and even if true it would not close retention (needs strict $<2n$ vs $n_{t-1}\ge2n$). |
| ML3-min / retention (R) | **Not refuted. Still open.** §5 family is abstractly in $\mathcal G$ but reachability by a cheap chain is unproved either way; single-modulus methods (per-class and combined) provably cannot exclude it. Exact remaining gap is a **simultaneous multi-modulus** capacity argument (§6.3). |

Nothing here improves the unrestricted 1/13 bound.

---

## 0. Notation (careful: $N$ vs $n$, $\mathrm{thr}$, $t_R$)

Chain $F_0=[N]:=\{1,\dots,N\}$, $F_{i+1}\subseteq\mathrm{Mid}^{\mathrm{dist}}(F_i)$,
$n_i=|F_i|$, $N=n_0$, $\lambda=\log(2N)$, $A=C\lambda^3$ ($C>0$ fixed regime
constant), $a_i=\alpha(G(F_i,F_{i+1}))$, ratios $n_i/4\le n_{i+1}\le n_i/2$
where stated, $t_R=\lceil4\log_2(2A)\rceil$, $\mathrm{thr}=N/(8A^2)$.
For a target layer write $F=F_t$, $n=|F|=n_t$ (so $N$ is always $|F_0|$,
$n$ is $|F_t|$; ML3-min's $\mathrm{thr}$ uses $N$, EXT's budget $n/(4A)$ uses $n$).

$R(F)=\max_s\#\{(x,y)\in F^2:x+y=s\}$ (ordered);
$E(p)=\sum_s(p*p)(s)^2$; $W(F)=1/\min_pE(p)$;
$D(p)=P_2(p)/E(p)$, $P_2=\sum p^2$;
$D_{\mathrm{low}}(F)=\min\{D(p):p\text{ minimises }E\}$ [ML3 §0, Track 4].
Static bounds [Quoted ML3 S1]: $W(F)\ge\max\{n,n^2/R(F),D_{\mathrm{low}}(F)^2\}$.

**Cap-PR profile** [ML3 §3, restated in §2 below]. For $s\ge1$,
$\rho\in\mathbb Z/s\mathbb Z$, $Y_\rho=\#\{y\in Y:y\equiv\rho\pmod s\}$:
$$
B_s(Y,A):=\sum_{\rho}2\min\Bigl(\frac{N}{2s}+1,\;A(Y_\rho+1)\Bigr),
\qquad Y\subseteq[1,N].
$$
$B_1\approx N$ (vacuous); $B_s$ is nonincreasing in concentration of $Y$
mod $s$. Budget $s\le n/(4A)$ in EXT ensures $2sA\le n/2$.

**Metric conventions.** $\mathrm{span}(F)=\max F-\min F+1$ (grid points);
$\mathrm{maxgap}(F)=\max_j(x_{j+1}-x_j)$ over consecutive points (difference,
not interior count; $\pm1$ immaterial below). Net lemma [ML3 §2.1;
audit §H.3]: a gap of $F_t$ disjoint from $F_t$ contains $\le(A+1)^t-1$
points of $F_0$, hence $\max\mathrm{gap}(F_t)\le(A+1)^t=:G_t$ and
$\mathrm{span}(F_t)\ge N-2G_t$ (tails likewise). At $t\le t_R$,
$\log G_t=O((\log\lambda)^2)\ll\lambda$.

Useful size arithmetic at $t_R$ [proved by unwinding $\lceil\cdot\rceil$]:
$16A^4\le2^{t_R}<32A^4$, $256A^8\le4^{t_R}<1024A^8$; hence
$N/(1024A^8)<N4^{-t_R}\le N/(256A^8)$ and $N/(32A^4)<N2^{-t_R}\le N/(16A^4)$
(up to the displayed strictness). Also $A\to\infty$ and
$\log N/\log A\to\infty$ as $N\to\infty$ ($A=C\lambda^3$, $\lambda=\log2N$),
so every fixed power $A^e$ is $o(N)$; polynomial-in-$A$ error terms are
absorbed for all large $N$. Throughout, "large $N$" means large enough
for the finitely many displayed polynomial inequalities, with $A=A(N)$.

## 1. ML3-extract′ restated cleanly (Task 1)

**ML3-min** [ML3 §1.1, proved equivalent to (R) modulo Track 4]:
$\exists$ fixed absolute $D_0\ge1$ s.t. for all large $N$, every chain as in
(R) reaching $F_{t_R}$ with $D_{\mathrm{low}}(F_{t_R})>D_0$ satisfies
$W(F_{t_R})>\mathrm{thr}$.

**ML3-extract′ (EXT)** [ML3 §4.1, verbatim quantifiers]:
> $\exists$ absolute $D_0$ and $N_0$ such that for all $N\ge N_0$ (with
> $A=C\lambda^3$, $\lambda=\log(2N)$, $t_R=\lceil4\log_2(2A)\rceil$,
> $\mathrm{thr}=N/(8A^2)$), every $F\subseteq[1,N]$ with
> (i) $\mathrm{span}(F)\ge N-2(A+1)^{t_R}$,
> (ii) $\mathrm{maxgap}(F)\le(A+1)^{t_R}$,
> (iii) $N4^{-t_R}\le n:=|F|\le N2^{-t_R}$,
> (iv) $W(F)\le\mathrm{thr}$,
> (v) $D_{\mathrm{low}}(F)>D_0$,
> admits an integer $2\le s\le n/(4A)$ with $B_s(F,A)<2n$.

*Role.* [Proved ML3 §4.1] If EXT holds and a cheap chain reached $F_{t_R}$
with $D_{\mathrm{low}}>D_0$, $W\le\mathrm{thr}$, then Cap-PR-obs (§2) applied
to the last step $F_{t_R-1}\to F_{t_R}$ ($n_{t_R-1}\ge2n$, $a_{t_R-1}\le A$)
contradicts $B_s(F,A)<2n$. With Track 4's low-$D$ theorem this proves
ML3-min, hence (R). EXT is **static** (single set $F$); no stability needed.

*Quantifier warning.* $D_0$ is existential: to refute EXT one must, for
**every** fixed $D_0$, produce arbitrarily large $N$ and $F$ satisfying
(i)–(v) with $D_{\mathrm{low}}>D_0$ and $B_s(F,A)\ge2n$ for all admissible
$s$. The §5 family has $D_{\mathrm{low}}\to\infty$ (like $A^{4/5}$), so it
does this. Conversely ML3-min becomes easier as $D_0$ grows.

## 2. Cap-PR recap [Proved in ML3 §3; restated for self-containment]

**Lemma Cap-PR.** Let $X\subseteq[1,N]$, $Y\ne\varnothing$ finite,
$s\ge1$, $A^*\ge\alpha(G(X,Y))$. For $\rho\in\mathbb Z/s\mathbb Z$,
$\varepsilon\in\{0,1\}$, $C_{\rho,\varepsilon}=\{x\in X:x\equiv\rho+\varepsilon s
\pmod{2s}\}$: $\deg_{G[C_{\rho,\varepsilon}]}(x)\le Y_\rho$ (neighbours give
distinct midpoints in $Y_\rho$), so Turán gives
$|C_{\rho,\varepsilon}|\le A^*(Y_\rho+1)$ and $\le N/(2s)+1$ positionally.
Summing: $|X|\le B_s(Y,A^*)\le B_s(Y,A)$ for $A\ge A^*$. ∎

**Corollary.** In a chain with $n_{t-1}\ge2n_t$, $a_{t-1}\le A$: if
$B_s(F_t,A)<2n_t$ for some $s$, the step $F_{t-1}\to F_t$ is not cheap. ∎

## 3. Two-AP unions: exact $B_{s_1s_2}$, and where ML3's factor 2 hides (Task 2a)

### 3.1 Exact formula [Proved here]

Let $s_1,s_2$ be coprime, $s=s_1s_2$, $F=\mathrm{AP}_1\cup\mathrm{AP}_2$,
$\mathrm{AP}_i=\{x\in[1,N]:x\equiv a_i\pmod{s_i}\}$, $n_i=|\mathrm{AP}_i|$.
Modulo $s$, $\mathrm{AP}_1$ occupies the $s_2$ residues $\equiv a_1\pmod{s_1}$,
$\mathrm{AP}_2$ the $s_1$ residues $\equiv a_2\pmod{s_2}$, with exactly one
common residue (CRT, coprime). Occupied residues: $s_1+s_2-1$. Each occupied
residue has $F_\rho\approx N/s$ (exactly $\lfloor N/s\rfloor$ or
$\lceil N/s\rceil$, doubled minus overlap on the common residue), so for
$A\ge1$ and $N/s$ large, $A(F_\rho+1)\ge N/(2s)+1=\mathrm{cap}$: cap binds.
Empty residues ($s-s_1-s_2+1$ of them) contribute $2A$ each. Hence, with
$O(\cdot)$ absorbing $\pm1$ fluctuations and the one overlap residue,
$$
\boxed{\;B_s(F,A)=(s_1+s_2-1)\Bigl(\frac Ns+2\Bigr)+2\bigl(s-s_1-s_2+1\bigr)A
\;\approx\; n+2sA-2(s_1+s_2)A+2(s_1+s_2)-\frac Ns\;}
$$
In the tested cases ($N$ a multiple of $s$) the boxed formula is **exact**
[Numerical-exact §7: equality in all 4 cases]. Since
$n=(s_1+s_2-1)N/s+O(1)$, the occupied-residue contribution is $\approx n$,
**not** $2n$.

*Where the factor 2 was lost in ML3 §4.3.* ML3 wrote
"$B_s\approx2n+2sA$ (occupied residues $\approx s_1+s_2$ full)". Each occupied
residue contributes $2\min(\mathrm{cap},\cdot)=2\cdot\frac{N}{2s}=\frac Ns$
(the factor 2 is the two classes mod $2s$ above $\rho$, each capped at
$N/(2s)$). Summing over $s_1+s_2-1$ residues gives
$(s_1+s_2)N/s=n$, as in ML3's own §3.2(a) periodic formula
($B\approx n+2K+2(s-K)A$). The "$2n$" double-counts the occupied term
(as if cap were $N/s$ per mod-$2s$ class). There is no hidden slack to
recover here: per-class Cap-PR already gives the sharp occupied term.

### 3.2 Consequence: EXT holds for two-AP unions at $t_R$ scaling

$B_s<2n$ iff (sufficient, from §3.1) $2sA+2(s_1+s_2)+O(s_1+s_2)\lesssim n$
and $s\le n/(4A)$. At $t_R$ scaling $n_i\asymp n/2$, so
$s_i\asymp2N/n\in\Omega(A^4)$–$O(A^8)$ (from (iii)), $s=s_1s_2=O(A^{16})$,
$n/(4A)\asymp N/\mathrm{poly}(A)\gg A^{16}$ and $2sA=O(A^{17})\ll n\asymp
N/\mathrm{poly}(A)$ for large $N$. Both conditions hold eventually.
**Two-AP unions do not refute EXT, and no combined-class strengthening is
needed for them.** (Their $D_{\mathrm{low}}$ premise is also expected to
fail: $D_{\mathrm{unif}}=O(1)$ numerically $3.9$–$5.7$ [§7]; label
[Heuristic] for $D_{\mathrm{low}}=O(1)$, not needed here since $B_s<2n$
already.) The same computation with $s=\mathrm{lcm}(s_1,s_2)$ covers
non-coprime steps: occupied $=s/s_1+s/s_2-1$, $B_s\approx n+2sA$.

*Borderline regime.* If $s_1s_2$ is so large that $2sA\gtrsim n$ (finite-$N$
crossover, e.g. toy case 4 in §7: $sA\gg n$, $B_s/(2n)\approx27$), then
$B_s\approx n+2sA$ still, but $<2n$ fails — correctly, since then
$s>n/(4A)$ is also typically violated. This is a crossover, not saturation
at $2n$.

## 4. Combined-class Cap-PR (single modulus) (Task 2b)

### 4.1 Definition and validity [Proved here]

Fix modulus $s$. Classes are residues $r\in\mathbb Z/2s\mathbb Z$,
$C_r=\{x\in X:x\equiv r\pmod{2s}\}$. For $S\subseteq\mathbb Z/2s\mathbb Z$ and
$r\in S$ let
$M_r(S)=\{(r+r')/2\bmod s:\ r'\in S,\ r'\equiv r\pmod2\}$
(well-defined: same-parity representatives differ by $2t$, midpoint residue
$r+t\bmod s$). Let $D_Y(S)=\max_{r\in S}\sum_{\rho\in M_r(S)}Y_\rho$.
For a partition $\mathcal P$ of $\mathbb Z/2s\mathbb Z$ set
$$
B^{\mathrm{comb}}_s(Y,A):=\min_{\mathcal P}\sum_{S\in\mathcal P}
\min\Bigl(|S|\Bigl(\frac{N}{2s}+1\Bigr),\;A\bigl(1+D_Y(S)\bigr)\Bigr).
$$

**Lemma (combined Cap-PR).** If $X\subseteq[1,N]$, $\alpha(G(X,Y))\le A$,
then $|X|\le B^{\mathrm{comb}}_s(Y,A)\le B_s(Y,A)$ for every $s$.

*Proof.* Fix $\mathcal P$, $S\in\mathcal P$, $X_S=\bigcup_{r\in S}C_r$.
For $x\in C_r$, neighbours in $X_S$ give distinct midpoints
$y=(x+x')/2\in Y$ with $y\bmod s\in M_r(S)$; hence
$\deg_{G[X_S]}(x)\le\sum_{\rho\in M_r(S)}Y_\rho\le D_Y(S)$.
Turán: $|X_S|\le\alpha\,(D_Y(S)+1)\le A(1+D_Y(S))$; positionally
$|X_S|\le|S|(N/(2s)+1)$. Sum over $S$; minimise over $\mathcal P$.
Singletons give $M_r=\{r\bmod s\}$, $D=Y_\rho$, recovering $B_s$. ∎

Grouping $Y$-classes by mod-$\gcd$ classes (as suggested in the track
prompt) is the special case where groups are fibres of
$\mathbb Z/2s\to\mathbb Z/2d$ for $d\mid s$; the lemma allows arbitrary
partitions/groups, e.g. residue-interval groups $\{1,2,3\}$ below.

### 4.2 Worked strength: AP+point toy [Numerical-exact §7]

$X=[0,384)$, $Y=\mathrm{AP}_8\cup\{196\}$ ($n_Y=49$), $s=8$.
Per-class: $B_8(Y,A)\ge384$ forces $A\ge24$, i.e. Cap-PR alone gives
$\alpha\ge24$. Exact $\alpha=159$ (CP-SAT OPTIMAL). Combined partition
$\{\{1,2,3\},\{5,6,7\},\{0,4\}\}$ (mod-8 residue groups, doubled mod 16):
$D=0$ on the first two groups (pairwise midpoint residues avoid
$\{0,4\}=\mathrm{supp}\,Y\bmod8$), $D=49$ on the third (cap term $100$).
$B^{\mathrm{comb}}\ge384$ forces $A\ge142$: combined classes recover
$142$ of the exact $159$, vs $24$ per-class. The independent set
$\{x:x\bmod8\in\{1,2,3\}\}$ (size $144$, verified) is the witness.
This confirms ML3's observation that combined classes can be much
stronger — for **one** modulus with few occupied residues.

### 4.3 Does combined close the two-AP borderline?

Unnecessary (§3: per-class already $<2n$). For $k\ge3$ prime APs it also
fails, provably (§5.6): the gain in §4.2 came from a group $S$ with
$D_Y(S)=0$; in the §5 family every residue mod $s$ (within budget) has
$Y_\rho\ge y_{\min}>0$ carried by an out-of-support component, forcing
$D_Y(S)\ge(|S|/2)y_{\min}$ for every group.

## 5. Counterexample family to EXT (and to single-modulus combined EXT)

### 5.1 Construction

Fix the regime $A=C\lambda^3$. For large $N$ let
$k=\lceil A^{2/5}\rceil$, $X_0=\lceil kA^6\rceil$, and choose distinct
primes $p_1,\dots,p_k\in[X_0,2X_0]$ [Quoted PNT: $\pi(2X_0)-\pi(X_0)\sim
X_0/\log X_0\gg k$]. Let $a_i=1$ and
$$
F=\bigcup_{i=1}^{k}\mathrm{AP}_i,\qquad
\mathrm{AP}_i=\{x\in[1,N]:x\equiv1\pmod{p_i}\}.
$$
Write $\delta_i=1/p_i$, $\delta_{\mathrm{sum}}=\sum_i\delta_i\in
[1/(4A^6),1/A^6]$ (using $X_0\le2kA^6$ for large $A$), $n=|F|$.

### 5.2 Size, span, max-gap [Proved here]

$|\mathrm{AP}_i|\in[N/p_i-1,N/p_i+1]$; $\sum_i|\mathrm{AP}_i|\in
[N/(4A^6)-k,\;N/A^6+k]$. Overlaps:
$|\mathrm{AP}_i\cap\mathrm{AP}_j|\le N/(p_ip_j)+1\le2N/X_0^2$, total excess
$\le k^2(N/X_0^2+1)\le N/(2A^{12})+k^2/2=o(N/A^6)$. Hence eventually
$N/(8A^6)\le n\le2N/A^6$, inside the $t_R$ window (iii) by §0 arithmetic
($n\le N/(32A^4)\le N2^{-t_R}$ once $A^2\ge64$;
$n\ge N/(8A^6)\ge N4^{-t_R}$ since $4^{t_R}\le1024A^8$).
$F\supseteq\mathrm{AP}_1$ gives $\mathrm{maxgap}(F)\le p_1\le2X_0$,
$\mathrm{span}(F)\ge N-4X_0$. Since $t_R\to\infty$,
$G_{t_R}=(A+1)^{t_R}\ge A^{t_R}\gg X_0$ (poly in $A$, $t_R\ge7$ eventually
gives $G\ge A^7\ge2X_0$), so (i),(ii) hold. ∎

### 5.3 $W(F)\le\mathrm{thr}$ [Proved here]

Partition $F$ disjointly as $F_i'=\mathrm{AP}_i\setminus\bigcup_{j<i}
\mathrm{AP}_j$ (nonempty for large $N$). For any probability $p$ on $F$,
$\alpha_i=p(F_i')$, $p_i$ conditional: $p*p=\sum_{i,j}\alpha_i\alpha_j
(p_i*p_j)$ with nonnegative summands, so (using $(x_m)^2$ sum $\le$
$(\sum x_m)^2$ pointwise)
$E(p)\ge\sum_i\alpha_i^4E(p_i)$.
$E(p_i)\ge1/|\mathrm{AP}_i+\mathrm{AP}_i|\ge1/(2N/p_i+1)\ge X_0/(3N)$
(Cauchy on $\sum q_i=1$; $|\mathrm{AP}_i+\mathrm{AP}_i|\le2N/p_i+1\le3N/X_0$).
$\sum\alpha_i^4\ge k^{-3}$ (Jensen). Thus
$\min_pE(p)\ge X_0/(3Nk^3)\ge A^6/(3Nk^2)\ge A^{26/5}/(12N)$ (as
$k\le2A^{2/5}$), which is $\ge1/\mathrm{thr}=8A^2/N$ for large $A$
($A^{16/5}\ge96$). So $W(F)\le12N/A^{26/5}\ll\mathrm{thr}$. ∎
*Mechanism:* self-energy of the $k$ components dominates; cross-energy is
negligible because $k^2\delta_{\mathrm{sum}}\asymp A^{4/5-6}\ll1$.

### 5.4 $D_{\mathrm{low}}(F)\to\infty$ [Proved here]

**General lemma.** $D_{\mathrm{low}}(F)\ge D_{\mathrm{unif}}(F):=
(1/n)/E_{\mathrm{unif}}$. *Proof:* any minimiser $p^*$ has
$P_2(p^*)\ge1/n$ and $E(p^*)\le E_{\mathrm{unif}}$, so
$D(p^*)\ge D_{\mathrm{unif}}$; minimise over minimisers. ∎

Bound $E_{\mathrm{unif}}$. Let $r(s)$ be ordered pair-sum counts of $F$,
$r_{ij}$ those of $\mathrm{AP}_i\times\mathrm{AP}_j$; $r\le R:=
R_{\mathrm{diag}}+R_{\mathrm{off}}$ pointwise (union bound).
$\sum_sR_{\mathrm{diag}}^2=\sum_i\sum_sr_{ii}^2+\sum_{i\ne j}\sum_sr_{ii}r_{jj}$:
$\sum_sr_{ii}^2\le(\max r_{ii})n_i^2\le8N^3/X_0^3$;
$\sum_sr_{ii}r_{jj}\le(\max r_{ii})(\max r_{jj})
|\mathrm{supp}_i\cap\mathrm{supp}_j|\le12N^3/X_0^4$ (common support is one
class mod $p_ip_j$, $\le2N/(p_ip_j)+1\le3N/X_0^2$ values).
$\sum_sR_{\mathrm{off}}^2\le(\max R_{\mathrm{off}})(\sum_sR_{\mathrm{off}})
\le12k^4N^3/X_0^4$ ($\max r_{ij}\le2N/(p_ip_j)+1$ by CRT counting).
Hence $\sum_sR^2\le2\sum R_{\mathrm{diag}}^2+2\sum R_{\mathrm{off}}^2
\le19kN^3/X_0^3$ for large $N$ ($k^3/X_0=k^2/A^6\ll1$).
With $n\ge kN/(8X_0)$ (§5.2 bounds),
$E_{\mathrm{unif}}\le\sum R^2/n^4\le C_1/(k^2n)$ for an absolute
$C_1$ (crude tracking gives $C_1\le10^5$; only existence matters).
Therefore $D_{\mathrm{low}}\ge D_{\mathrm{unif}}\ge k^2/C_1\asymp
A^{4/5}/C_1\to\infty$. For every fixed $D_0$, (v) holds for large $N$. ∎
*Mechanism:* the energy minimiser spreads mass $\approx1/k$ over each
component (concentrating raises the self-energy $\sum\alpha_i^4/n_i$),
so $P_2\approx1/n$ while $E^*\approx1/(k^2n)$.

### 5.5 $B_s(F,A)\ge2n$ for all $2\le s\le n/(4A)$ [Proved here]

Fix $s$ in budget. Let $I=\{i:p_i\mid s\}$, $c_i(\rho)=|\mathrm{AP}_i\cap
(\rho\bmod s)|$, $c_\rho=\sum_ic_i(\rho)$, $f_\rho=F_\rho$.
Primality: $i\in I\Rightarrow c_i(\rho)\in[N/s-1,N/s+1]$ on the $s/p_i$
compatible residues $\rho\equiv1\pmod{p_i}$, else $0$;
$i\notin I\Rightarrow\gcd(s,p_i)=1$, $c_i(\rho)\in[N/(sp_i)-1,N/(sp_i)+1]$
for all $\rho$.

*If $I=\{1,\dots,k\}$:* $s$ is a multiple of $\prod p_i\ge X_0^k$.
$\log X_0^k\ge6k\log A\asymp A^{2/5}\log A\gg\log N\asymp(A/C)^{1/3}$,
while budget $\le n/(4A)\le N/(2A^7)$ has $\log\le\log N$. So $I\ne$ all
for large $N$; pick $i_0\notin I$.

Let $\mathcal C=\{\rho:\rho\equiv1\pmod{p_i}\text{ for some }i\in I\}$
(cap residues), $\varphi(t)=\min(\mathrm{cap},A(t+1))$,
$\mathrm{cap}=N/(2s)+1$. If $\rho\notin\mathcal C$, $i\in I$ contribute
$0$ and $c_\rho\le(N/s)\delta_{\mathrm{out}}+k$ with
$\delta_{\mathrm{out}}=\sum_{i\notin I}1/p_i\le1/A^6$; then
$A(c_\rho+1)\le N/(sA^5)+A(k+1)\le\mathrm{cap}$ (budget gives
$\mathrm{cap}\ge A^7$; $A(k+1)\asymp A^{7/5}\ll A^7$), so
$\varphi(c_\rho)=A(c_\rho+1)$. Hence
$\sum_\rho\varphi(c_\rho)\ge A\sum_{i\notin I}\sum_{\rho\notin\mathcal C}
c_i(\rho)$. Now $|\mathcal C|\le s/A^6$, so
$\sum_{\rho\notin\mathcal C}c_i(\rho)\ge|\mathrm{AP}_i|
-|\mathcal C|(N/(sp_i)+1)\ge|\mathrm{AP}_i|(1-O(A^{-6}))$ for $i\notin I$.
Summing and using $|\mathrm{AP}_{i_0}|\ge N/(2X_0)-1\ge n/(5k)$ for large $N$
($n\le2kN/X_0$): $\sum\varphi(c_\rho)\ge(A n/(5k))(1-o(1))$.
Union vs sum: $\varphi$ is $A$-Lipschitz, total excess
$\sum_\rho(c_\rho-f_\rho)\le N/(2A^{12})+k^2/2$, so
$B_s(F,A)=2\sum\varphi(f_\rho)\ge(A/(2.5k))n(1-o(1))-2A\cdot\mathrm{excess}$.
Since $A/(2.5k)\asymp A^{3/5}/2.5\gg2$, $B_s\ge2n$ (in fact $\gg2n$) for large
$A$, for every admissible $s$. ∎

### 5.6 $B^{\mathrm{comb}}_s(F,A)\gg2n$ for all $s\le n/(4A)$ [Proved here]

Same $s$, $i_0\notin I$ as above. Every $\rho$ has
$F_\rho\ge c_{i_0}(\rho)\ge N/(sp_{i_0})-1\ge N/(2sX_0)-1=:y_0$
($N/(sX_0)\gg1$ by budget, so $y_0\ge N/(4sX_0)$ for large $N$). For any group $S$, $|S|=m$:
$|M_r(S)|=t_r:=\#\{r'\in S:r'\equiv r\ (2)\}$ (map $r'\mapsto(r+r')/2$
is injective on a parity class), so choosing $r$ in the majority parity,
$D_F(S)\ge(m/2)y_0$. The group term is
$\ge m\min(\mathrm{cap},Ay_0/2)=mAy_0/2$ (using
$Ay_0/2\le AN/(4sX_0)\ll N/(2s)\le\mathrm{cap}$ since $A/X_0\to0$).
Summing over any partition ($\sum m=2s$):
$B^{\mathrm{comb}}_s\ge2s\cdot Ay_0/2\ge AN/(4X_0)\ge(A/8k)n\gg2n$. ∎

**Conclusion.** §5 family satisfies (i)–(v) for arbitrarily large $N$ with
$D_{\mathrm{low}}\to\infty$, but no admissible $s$ has $B_s<2n$, and no
single-modulus combined partition gives $<2n$ either. **EXT, EXT-comb,
and EXT-slack (§6.2) are false as stated.** Modulo inputs: [Quoted PNT]
only (plus ML3's Cap-PR, reproved §2). No ML1/IMDL-type hypothesis is used:
$D_{\mathrm{low}}$ is bounded below via the uniform candidate, $W$ above
via component self-energy.

*Remark.* The family is also abstractly in $\mathcal G$:
$R(F)\ge cN/X_0$ (central AP$_i$ sums) gives $n^2/R\asymp N/A^{5.6}\ll
\mathrm{thr}$, and $D_{\mathrm{low}}^2\asymp A^{8/5}\ll\mathrm{thr}$.
So it shows $\mathcal G$ + metric + size does **not** imply a Cap-PR
modulus. It does not by itself refute ML3-min (reachability, §6.3).

## 6. General proof attempt, exact failing step, reformulations (Task 3)

### 6.1 Attempt skeleton and where it breaks

Assume (i)–(v) and, for contradiction, $B_s\ge2n$ for all
$s\le n/(4A)$. Available tools:
(a) metric (span/gaps) — §5.2 satisfies it with room;
(b) SparseCl: every $C\subseteq F$ has $E_{\mathrm{unif}}(C)\ge1/\mathrm{thr}$
(else $W>\mathrm{thr}$) — §5 satisfies it: whole-set
$E_{\mathrm{unif}}\asymp1/(k^2n)\gg1/\mathrm{thr}$, component subsets
$E\asymp1/n_i\gg1/\mathrm{thr}$;
(c) per-residue Turán at each $s$ — §5.5 shows all bounds are $\gg2n$;
(d) $\Gamma$-clusters: for $\Gamma\ge2X_0$, $F$ is **one** metric cluster;
for smaller $\Gamma$ clusters are short interval pieces. The AP components
are *residue* clusters (interleaved over $[1,N]$), invisible to metric
clustering. This is the "clusters with adversarial residues" failure in
sharp form: metric clusters carry no per-modulus information, and
residue components need not be metric clusters at all.

The step that cannot be repaired is:
> "(spread at every $s\le n/(4A)$) $\Rightarrow$ ($W>\mathrm{thr}$ or
> $D_{\mathrm{low}}\le D_0$)."

§5 is a counterexample to this implication: spread holds, $W\ll\mathrm{thr}$
(self-energy of $k$ components, §5.3), $D_{\mathrm{low}}\asymp k^2\gg D_0$
(energy minimiser forced to spread over components, §5.4). The trade-off
quantities for a $k$-component AP union are:
$W\asymp k^2n$ (needs $k^2\delta\lesssim A^{-2}$ for $W\le\mathrm{thr}$),
$D_{\mathrm{low}}\asymp k^2$ (needs $k^2\gg D_0$),
$k$-product modulus $\prod p_i$ (needs $\prod p_i>n/(4A)$ to evade EXT;
$\log\prod p_i\asymp k\log(1/\delta)$ vs budget $\log N$),
density window $\delta\in[A^{-8},A^{-4}]$ (up to constants).
These are simultaneously satisfiable iff $k$ is unbounded (e.g.
$k=A^{2/5}$, $\delta=A^{-6}$: $k^2\delta=A^{-26/5}\ll A^{-2}$,
$k\log A\gg\log N$). For **fixed** $k$, $\prod p_i=\mathrm{poly}(A)^k\ll
n/(4A)$ and $B_{\prod}\approx n+2A\prod p_i<2n$: EXT holds for bounded-
component unions. The obstruction is precisely unbounded component
number at low density — allowed by the $t_R$ window because ratios
$1/4$ permit $n$ down to $N4^{-t_R}$.

### 6.2 Slack reformulation does not save retention

Proposed fix "$B_s<2n+O(sA)$ for some $s\le n/(4A)$": §5 refutes it for
every fixed $O$-constant ($B_s\ge(A/3k)n$ for large $A$, while $sA\le n/4$).
Independently, even if true it would not close retention: Cap-PR would
give $|X|\le2n+O(n)$, consistent with $|X|\in[2n,4n]$ from ratios.
Retention needs the strict threshold $2n$ (or $n+o(n)$ with a ratio
improvement). The correct periodic threshold is $n+2sA$ (§3), which
§5 violates at every in-budget $s$ by the factor $A/k\to\infty$.

### 6.3 What remains for ML3-min (open, exact step)

ML3-min is **not** refuted: §5 $F$ is an abstract $\mathcal G$ set, but no
cheap chain reaching it is exhibited, and last-step capacity
$\max\{|X|\subseteq[1,N]:\alpha(G(X,F))\le A\}$ may still be $<2n$.
Single-modulus necessary conditions ($|X|\le B_s$, $|X|\le
B^{\mathrm{comb}}_s$ for all $s$) are all $\gg2n$ for §5, so they cannot
decide capacity. Heuristic [labelled] simultaneous-modulus tradeoff:
$X$ concentrated mod $p_i$ for some $i$ (to exploit AP$_i$ cliques) is
capped at $\approx N/p_i\approx n/k$ per component; $X$ spread mod all
$p_i$ has average degree $\asymp|X|\delta\ll|X|/A$, giving
$\alpha\gg A$ by Turán. Making this joint argument precise (multi-modulus
Cap-PR / Fourier with $D_{\mathrm{low}}$ large, or chain induction with
stability) is the exact remaining step for ML3-min. AUD-08 remains open.

## 7. Numerics (Task 4) [Numerical-exact unless labelled Toy]

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3,
OR-Tools 9.15.6755). $B_s$ values are exact integer counts; $E_{\mathrm{unif}}/
D_{\mathrm{unif}}$ are exact-FFT (rounding $<10^{-11}$). Toy $A_{\mathrm{cap}}$
is a free parameter, **not** literal $C\lambda^3$ (infeasible at these $N$;
ML3 §6.2 caveat: literal $\mathrm{thr}<1$ at toy scale).

**Two-AP** (`two_ap.py` → `results/two_ap.json`). Exact identity
$B_{s_1s_2}=(s_1{+}s_2{-}1)(N/s+2)+2(s{-}s_1{-}s_2{+}1)A$ in all cases;
$B_s/(n+2sA)\in[0.976,0.994]$ vs ML3 claim ratio $\approx(2n+2sA)$ off by
$\approx n$. Cases 1–3: $B_s/(2n)=0.52$–$0.58<1$ with $s\le$ budget.
Case 4 ($s_1{=}101,s_2{=}103,A{=}12$): crossover $2sA\gg n$, $B_s/(2n)=26.7$,
formula still exact. $D_{\mathrm{unif}}=3.9,4.4,4.9,5.7$.

**$k$-AP family** (`kap_counterexample.py` → `results/kap.json`).
(A) Fixed density $\delta=0.01$, $N=2\cdot10^6$, $k=2..6$,
$A_{\mathrm{cap}}=\delta^{-1/6}\approx2.15$ (toy): $\min_{s\le n/4A}B_s/(2n)
=1.33,1.63,1.77,1.87,1.94$ (argmin $=p_1$ in each case; product $>$ budget);
$D_{\mathrm{unif}}/k^2=1.47,1.41,1.32,1.23,1.13$ — the $D_{\mathrm{low}}\gtrsim
k^2$ scaling of §5.4 (and $D_{\mathrm{low}}\ge D_{\mathrm{unif}}$ is proved,
so these are rigorous lower bounds on $D_{\mathrm{low}}$ for the toy sets).
$W/\mathrm{thr}$ toy ratios $>1$ are the labelled crossover ($A_{\mathrm{cap}}$
small; asymptotic needs $k^2\delta A^2\ll1$, §5.3).
(B) Crossover $k{=}4$, primes $31,37,41,43$, $N=30000$, $A_{\mathrm{cap}}=6$:
$\min B_s/(2n)=4.33$.

**Combined small case** (`combined_small.py` → `results/combined_small.json`):
exact $\alpha=159$ OPTIMAL; per-class threshold $24$; combined threshold
$142$ (§4.2). This is exact-$\alpha$, not heuristic.

**Hybrid** (`hybrid_B.py` → `results/hybrid.json`): blocks+backbone,
$N=20000$, $q=0.03$, seed 20261215, $A_{\mathrm{cap}}=10$:
$\min B_s/(2n)=3.94$ (Cap-PR inconclusive, correctly) and
$W_{\mathrm{lb,unif}}/\mathrm{thr}_{\mathrm{toy}}=371$ (SparseCl fires;
EXT premises fail, as in ML3 §5). Toy labels apply.

## 8. Relation to ML3-min, Track 3 ML3/ML4, Track 4

- EXT was ML4 in whole-set residue form (ML3 §4.4). This track shows the
  whole-set single-modulus form is **false**, even combined per modulus.
  Track 3's dyadic-core ML4 (subset extraction + stability) is not refuted
  by §5 — it would extract one AP$_i$ component — but subset extraction
  alone does not give a whole-set Cap-PR modulus (ML3 §4.2) and losses
  were the audit §H.1 concern. The §5 family shows any proof of ML3-min
  must use either chain history (not just $F_{t_R}$ statics) or a genuinely
  simultaneous multi-modulus capacity bound.
- Track 4 low-$D$ theorem is unaffected ($D_{\mathrm{low}}$ large in §5).
- ML3-min $\Leftrightarrow$ (R) modulo Track 4 [ML3 §1.2] is unaffected;
  EXT was only a sufficient route, now closed. ML3-cap ($F_{t_R}\notin
  \mathcal G$ for reachable chains) is likewise not refuted: §5 shows
  $\mathcal G$ is nonempty abstractly at $t_R$ parameters, so ML3-cap
  must use reachability essentially.
- Net lemma (audit §H.3) is saturated by §5 in the weak direction:
  max-gap $\le2X_0\ll(A+1)^{t_R}$ (net allows far larger gaps); the
  $A/4$-per-level weakness is not the obstruction here — residues are.

## Final verdict

> **ML3-extract′ is REFUTED as stated** (per-class and single-modulus
> combined forms), by the $k$-prime-AP union family (§5), modulo quoted
> PNT. **ML3-min remains OPEN** with exact gap relocated to simultaneous
> multi-modulus last-step capacity (§6.3). Two-AP borderline in ML3 §4.3
> was a factor-2 overcount; correct $B_{s_1s_2}\approx n+2sA$ and EXT
> holds for two-AP unions.

## Appendix: evidence and reproduction

- This file: `ML3-EXTRACT.md`.
- Scripts: `scripts/common.py`, `scripts/two_ap.py`,
  `scripts/kap_counterexample.py`, `scripts/combined_small.py`,
  `scripts/hybrid_B.py`.
- Results: `results/two_ap.json`, `results/kap.json`,
  `results/combined_small.json`, `results/hybrid.json`, `results/summary.md`.
- Records: `records/2026-12-15-round3-ml3-extract-01.md` (refutation proof),
  `-02.md` (two-AP/combined numerics), `-03.md` ($k$-AP/hybrid numerics).
  SHA-256 in `SHA256SUMS.txt` (regenerate with `Get-FileHash` /
  `sha256sum` over the folder; records reference the sums file).
- Reproduce (from this folder):
  `python scripts/two_ap.py`;
  `python scripts/kap_counterexample.py` (minutes; $N=2\cdot10^6$ FFTs);
  `python scripts/combined_small.py` (CP-SAT, $\le$60s limit, OPTIMAL);
  `python scripts/hybrid_B.py`.
  Versions: Python 3.11.9, NumPy 2.4.6, SciPy 1.16.3, OR-Tools 9.15.6755.
  Seeds: hybrid 20261215; all other constructions deterministic.
- Retention: scripts + JSON results are the evidence for §7 numerics;
  the §5 refutation is paper proof in this file (JSON is supporting
  scaling evidence only, labelled Toy where applicable).
- Suggested INDEX row (index not modified, per scope):
  `2026-12-15-round3-ml3-extract-01 | round3-ml3-extract | ML3-extract' via combined Cap-PR? | refuted (k prime-AP family); two-AP factor-2 corrected | ML3-EXTRACT.md | multi-modulus capacity for ML3-min`.
