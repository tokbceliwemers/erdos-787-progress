# Round 4 Track R4-D: Lemma TOP (G1′′ open step) — resolution attempt

- **ID / date / track:** `2026-12-15-round4-top-01` (main note) / 2026-12-15 /
  R4-D subagent / `experiments/next-2026-12-15/round4-top/` (only place written).
  Numerics records `-02` (literal/minimal-Top), `-03` (candidate toys) in `records/`.
- **Scope:** §5.2 of `round3-g1pp/G1PP.md` (Lemma TOP), against the improved
  G1′′ candidate of G1PP §4 (block-hitting + prioritised column/top scales +
  base), in the setting $X$ top-heavy GAP$_d$-separated, $\ell\approx A$,
  $d=\lfloor2.16\log A\rfloor$, $A=C\lambda^3$, $\lambda=\log(2N)$, span $\approx N$.
  Paper math + Python toys; no Lean.
- **Sources read first:** `AGENTS.md`; G1PP.md (§2 GAP/COL/ALT/EVEN/SUB, §5.1
  minimal-tile, §5.2 TOP, §5.3 heuristic); `round3-ml3-extract/ML3-EXTRACT.md`
  (combined Cap-PR proved §4.1, $k$-AP refutation §5); phase2 `CAPACITY.md`
  (W1–W3, $W$/$D$); construction `STATUS.md` §4.7 (Cantor subcube);
  **coordinator update:** `round4-multimodulus/MULTIMODULUS.md` (Theorem M,
  mixed form, ML3-mix-extract) — used in §6.

## Verdict summary

| Object | Verdict |
|---|---|
| **Lemma TOP as written in G1PP §5.2** (density $\gtrsim(\log\|T\|)2^s/A$ in Top($T$) necessary for $\alpha_T\le A$, all dyadic tiles, $\exists c>0$) | **FALSE** [Proved §2]. Density-cap family: $m_i=2\ \forall i$, $A=\|T\|$, $Y=\varnothing$ (or $Y=$full Mid) has $\alpha_T\le A$ but TOP demands density $cs\ln2>1$ for $s>1/(c\ln2)$. No $c>0$ survives. Finite cases CP-SAT-verified (`results/literal_top.json`). |
| **Proved weak version TOP-weak** (central-box alteration) | **PROVED** [§3.2]: $\alpha_T\le A\Rightarrow \|Y\cap{\rm Top}(T)\|\ge \|C\|/(2A)-1$, density $\gtrsim 2^{-s}/A$ (for $m_i\ge4$). Exponent of $2$ has the *opposite* sign to TOP. This is alteration/Cap-PR strength, no log. |
| **Repaired TOP** (nontrivial window $(\log\|T\|)2^s\lesssim A\ll\|T\|/2^s$, factor $(\log\|T\|)2^s/A$) | **False conditional on the Freiman step of §4.3; open unconditionally at exactly that step.** Central-box reduction (§3.1) removes $2^s$ from both the proved lower bound and the random-construction heuristic; minimal-Top toys (§7.1) trend the same way (density$\cdot A/((\log\|T\|)2^s)=0.89,0.24,0.04$ at $s=1,2,3$). The $\log$ factor alone (no $2^s$) for the central box is **open**: necessity = AP-hitting lower bound, sufficiency for random $Y$ = Freiman counting of small-doubling subsets (§4.3, exact gap). |
| **TOP $\Rightarrow$ budget impossibility** (G1PP §5.2 summation) | **Invalid as written** [§5]: sums uncapped densities $>1$ over shapes and double-counts $Y$-points across shapes (coverage). Coverage-corrected + density-capped, the summed bound collapses to $\le2\times$ budget (crude). The random-$F$ version (§5.3 there) has no coverage discount but is a sufficiency heuristic, not necessity. |
| **Theorem M (R4-A) $\Rightarrow$ TOP?** | **No for TOP-log; yes (equivalent strength) for TOP-weak** [§6]. Thm M gains from *coprime* transversality (joint classes mod $2m_im_j$); dyadic moduli are laminar (lcm $=\max$), fractal components are digitwise boxes, not coprime AP classes, and the mixed-form interval count $r$ is $\approx\|Y\|/\ell$. Heavy/spread *skeleton* transfers and yields exactly TOP-weak (= product-dyadic combined Cap-PR strength). |
| Improved candidate $\alpha\le A$ | **OPEN.** TOP (either reading) is not available: necessity reading is false (§2), sufficiency reading needs the §4.3 Freiman step *and* densities the budget does not give intermediate shapes (§4.4: guarantee only $\alpha\lesssim A^{3/2}{\rm polylog}$). No literal-scale exhibited $U$ defeating every improved allocation is produced here; toys (§7.3) are labelled toy-distorted. Retention threat from G1′′ remains **unestablished either way** (reachability also open, G1PP §6). |

Labels: **[Proved]** complete here; **[Proved modulo quoted]** ALT/COL as in
G1PP §2 (reproved where used); **[Numerical-exact]** CP-SAT OPTIMAL finite
cases; **[Heuristic]** random-graph/union-bound scaling; **[Conditional]** =
modulo the named Freiman step (§4.3).

---

## 1. Restatement: what TOP says, and the two readings

### 1.1 Definitions (clean version; G1PP's $\pm1$ conventions differ immaterially)

Work first at $\ell=1$ on centres (the transversal reduction G1PP §0: fixing
offset $r$, $T_r$ has size $k$, edges inside $T_r$ see exactly the offset-$r$
points of $Y$ in pool intervals $I_\sigma$; $\ell>1$ only multiplies counts
below by the pool points per $\sigma$, stated where it matters).

A **dyadic rectangular tile** is $T=\prod_{i=1}^d I_i$, $I_i$ an interval of
$m_i\in\{1,2,4,\dots\}$ consecutive centre-coordinates. **Support**
$s(T)=\#\{i:m_i>1\}$, $|T|=\prod m_i$. Pair sums $\sigma=a+b$ digitwise,
$\sigma_i\in[2\min I_i,\,2\max I_i]$; relative $\sigma_i'\in[0,2m_i-2]$.

**Top($T$)** $=\prod_i{\rm Top}_i$ where ${\rm Top}_i=\{\sigma_i': m_i/2\le
\sigma_i'\le 3m_i/2-2\}$ for even $m_i>1$ ($|\mathrm{Top}_i|=m_i-1$), and
${\rm Top}_i=\{0\}$ for $m_i=1$. (G1PP §3.2 writes $[m/2,3m/2]$ inclusive;
counts differ by $O(d)$, immaterial asymptotically, material for §2's
$m_i=2$ tiles.) By G1PP §5.1 [Proved there]: for a pair $(a,b)$, $\sigma\in
\mathrm{Top}(T_{a,b})$ for the minimal dyadic tile $T_{a,b}$ (per-coordinate
opposite halves $\Rightarrow$ central sum; check $m=2$: $\{0\}+\{1\}\to\{1\}=
\mathrm{Top}$ ✓).

$|{\rm Top}(T)|=\prod_{i:m_i>1}(m_i-1)\approx|T|$ for large $m_i$, but
$=|T|/2^s$ when all $m_i=2$, and $=1$ for $T=\{0,1\}^s$.

### 1.2 Literal TOP (G1PP §5.2, quoted)

> There exist absolute $c,C>0$ such that for every dyadic rectangular tile
> $T$ (sides $m_i$, support $s$, $|T|\ge A$), $\alpha(G[X_T])\le A$ implies
> $|Y\cap\mathrm{Top}(T)|\ge c\,|T|\cdot(\log|T|)/A\cdot2^s\cdot
> (\text{pool points per }\sigma\text{-interval }\ell\text{-normalised})$
> — i.e. Top-density $\gtrsim(\log|T|)2^s/A$ in $\mathrm{Top}(T)$.

No budget hypothesis on $Y$ ($|Y|\le n/2$ is *not* assumed), no restriction
$s\le d$ beyond the ambient GAP$_d$, no nontriviality $|T|\gg A$.

### 1.3 Two readings — TOP cannot do both jobs

- **(N) Necessity reading** (G1PP §5.2/§8 actual use): TOP is a *lower bound*
  on Top-density forced by $\alpha_T\le A$. Summed over tiles/shapes it would
  exceed the budget $|Y|\le n/2$, hence $\alpha>A$ for every budgeted $Y$:
  improved candidate impossible, retention safe in this class. TOP-(N)
  implies an $\alpha$ **lower** bound ($\alpha>A$), never $\alpha\le A$.
- **(S) Sufficiency reading** (coordinator prompt's "needed to prove
  $\alpha\le A$"): Top-density at TOP level *guarantees* $\alpha_T\le A$
  (via transversal+alteration across tiles: independent $U$'s pair sums must
  land in Top of their minimal tiles, so dense Top allocations hit every
  pair). This is a union-bound statement for (random) $Y$; cf. G1PP §5.3.

G1PP §5.2 states (N); §5.3 argues (S)-heuristically for random $F$. §2 refutes
(N) as written. §3–§4 show the $2^s$ is absent from both the proved
necessity (Prop. 3.2, alteration — which proves necessity at density
$\gtrsim1/A$ on $C$, never sufficiency) and the random-sufficiency
heuristic (§4.3, where the log factor is an entropy/union-bound effect).
The prompt's
target $\alpha\le C\lambda^3$: under (S) with density $\varepsilon_T$ available
on tile $T$, alteration gives only the wrong direction (lower bounds on
$\alpha$); the union-bound (S) gives $\alpha_T\le A$ iff
$\varepsilon_T\gtrsim(\log|T|)/A$ on the central box (§4.3) — log power $1$
in $\varepsilon$, and $\alpha\le A=C\lambda^3$ exactly (no extra log power
in $\alpha$). Under (N) no $\alpha$ upper bound exists at all.

---

## 2. Literal TOP is false [Proved]

**Theorem 2.1.** For every $c>0$ there is a dyadic tile $T$ and $Y$ with
$\alpha(G[X_T])\le A$ but $|Y\cap\mathrm{Top}(T)|$ below TOP's RHS (even
with the generous count $|\mathrm{Top}(T)|=|T|$).

*Proof.* Take $m_i=2$ for $i=1,\dots,s$ ($d=s$, $\ell=1$), so $|T|=2^s$,
$\log|T|=s\ln2$. Set $A=|T|$ (allowed: TOP hypothesises only $|T|\ge A$).

- $Y=\varnothing$: $\alpha_T=|T|=A\le A$, $|Y\cap\mathrm{Top}|=0$, RHS
  $=c|T|(\log|T|)2^s/A=c\,s\ln2\cdot2^s>0$. Violation for every $c,s\ge1$.
- $Y=\mathrm{Mid}(T)$ (all $\sigma$): $\alpha_T=1\le A$,
  $|Y\cap\mathrm{Top}|=|\mathrm{Top}(T)|$ ($=1$ in §1.1's definition;
  $\le|T|$ under any convention). Required *density* (generous
  $|\mathrm{Top}|=|T|$) is $c(\log|T|)2^s/A=cs\ln2$, which exceeds $1$ —
  the maximum possible density — as soon as $s>1/(c\ln2)$. $\square$

Finite checks (`scripts/literal_top.py`, CP-SAT OPTIMAL): $s=2,3,4$:
$\alpha=|T|$ for $Y=\varnothing$, $\alpha=1$ for $Y=$full, verified
independently; e.g. $s=4$: RHS count at $c=1$ is $44.4>|\mathrm{Top}|=1$.

**Remarks.**

1. The same cap kills TOP at candidate parameters without $m_i=2$: global
   tile $T=S$, $s=d\approx2.16\ln A$, $2^d\approx A^{1.50}$,
   density demanded $=c(\ln k)2^d/A\approx c\lambda A^{0.5}\gg1$
   (§5 table: value $5.6\times10^9$ at $\lambda=10^4$, $c=1$).
   TOP as stated would assert $\alpha_{\rm global}\le A$ impossible even for
   $Y=\mathrm{Mid}(X)$ (where $\alpha=1$).
2. $m_i=2$ is degenerate for a second reason: the central sub-box (§3) of a
   side-$2$ coordinate is a singleton, and pairs inside it have
   $\sigma_i\in\{0,2\}\notin\mathrm{Top}_i$ — "central" sets are not
   Top-closed. Dyadic tiles in G1PP include side $2$; any repair must
   exclude or separately handle $m_i=2$.
3. Consequently TOP-(N) needs at minimum: nontriviality
   $(\log|T|)2^s\lesssim A$ (density $\le1$) **and** $A$ bounded away from
   $|T|$ (e.g. $A\le|C|/2$, $C$ central box, §3). §3 adopts exactly this
   window and asks whether the $2^s$ survives there. It does not (§3.2, §7).

---

## 3. Central-box reduction and the proved weak version

Henceforth $m_i\in\{1\}\cup\{4,6,8,\dots\}$ even, $\ge4$ when $>1$ (dyadic
$\ge4$ in applications). Let $C(T)=\prod_i M_i$, $M_i=[m_i/4,3m_i/4)$ for
$m_i>1$ ($|M_i|=m_i/2$), $M_i=I_i$ for $m_i=1$; $|C|=|T|/2^s$.

### 3.1 Outside lemma [Proved]

**Lemma 3.1.** Let $Y\supseteq\mathrm{Mid}(T)\setminus\mathrm{Top}(T)$
(all non-Top sums present — free for TOP, which counts only Top).
Every independent $U$ in $G[X_T]$ is Top-closed (all pair sums in Top), and
$|U\setminus C|\le2s$. Hence $\alpha_T\le\alpha_C+2s$, where $\alpha_C$ is
for the induced subgraph on $C$ (edges $\iff$ pair sum in $Y\cap\mathrm{Top}(T)$).

*Proof.* Independent $\Rightarrow$ no pair sum in $Y$ $\Rightarrow$ all pair
sums in $\mathrm{Top}\setminus Y$. Fix active $i$. Two points of $U$ with
$i$-coordinates both in $[0,m_i/4)$ have $\sigma_i\le m_i/2-2\notin
\mathrm{Top}_i$; both in $[3m_i/4,m_i)$ have $\sigma_i\ge3m_i/2\notin
\mathrm{Top}_i$. So at most one "low" and one "high" point per active
coordinate. $U\setminus C$ is covered by these $\le2s$ exceptional points
(union bound). $U\cap C$ is independent in $G[C]$. $\square$

Pair sums of $C$ are *exactly* $\mathrm{Top}(T)$: $x,y\in[m/4,3m/4)$
$\Rightarrow x+y\in[m/2,3m/2-2]=\mathrm{Top}_i$, and every value occurs.
Shifted, $\mathrm{Top}(T)=\mathrm{Mid}(C)$ as sets, $|\mathrm{Mid}(C)|=
\prod(m_i-1)=|\mathrm{Top}(T)|$. So the $C$-problem is a *fresh* sum-graph
problem on a box of sides $m_i/2$ with target $Y_C\subseteq\mathrm{Mid}(C)$
counted in full — no $2^s$ anywhere in its statement. This is the
multiscale reduction: spread $U$ (minimal tiles of intermediate support,
G1PP §5.1) is disposed of by Lemma 3.1 at cost $2s$, *provided* non-Top
sums are all in $Y$. For a general budgeted $Y$ (§4.4) non-Top sums are
handled by finer shapes recursively — the same lemma applied at each scale.

### 3.2 TOP-weak [Proved modulo ALT]

**Proposition 3.2 (TOP-weak).** If $\alpha_T\le A$ and $|C|\ge2A$, then
$|Y\cap\mathrm{Top}(T)|\ge |C|/(2A)-1$, i.e. Top-density
$\ge \frac{|C|}{2A\,|\mathrm{Top}(T)|}-\frac1{|\mathrm{Top}(T)|}
=\frac{1}{2A}\prod_{i\in\mathrm{supp}}\frac{m_i}{2(m_i-1)}-o(1)
\;\gtrsim\;2^{-s}/A$ (factors in $[1/2,2/3]$).

*Proof.* $\alpha_C\le\alpha_T\le A$. ALT (G1PP §2, [Proved there]) on $B=C$:
$A\ge\alpha_C\ge |C|^2/(4\Sigma+2|C|)$ where
$\Sigma=\sum_{\sigma\in Y_C}r_C^{\rm un}(\sigma)$, so
$\Sigma\ge|C|^2/(4A)-|C|/2$. Unordered pairs with given sum form a matching,
$r_C^{\rm un}(\sigma)\le|C|/2$, hence
$|Y_C|=|Y\cap\mathrm{Top}(T)|\ge\Sigma/(|C|/2)\ge|C|/(2A)-1$. $\square$

TOP demands density $\gtrsim(\log|T|)2^{+s}/A$; proved is $2^{-s}/A$: off by
$4^s\log|T|$. G1PP §5.2 notes ALT is weaker "by $2^s\log|T|$" over
$\mathrm{Mid}(T)$; Proposition 3.2 sharpens the comparison for Top
specifically (via $C$, not via $\mathrm{Mid}(T)$): the gap is exactly the
claimed $2^s\log|T|$ *in the wrong direction*. Parity (EVEN) and Cantor
subcubes (§4.2) are the $s$-large obstructions that prevent $2^{-s}$ from
being improvable by purely local arguments — they are *global* (whole-box)
statements, not per-tile density statements.

### 3.3 The nontrivial window

Density $\le1$ and $A<|C|$ together require
$(\log|T|)2^s\lesssim A\lesssim|T|/2^s$, i.e. $(\log|T|)4^s\lesssim|T|$.
For $m_i=M$ fixed: $4^s s\ln M\lesssim M^s$ — holds for large $s$ iff
$M>4$, with room growing exponentially. Canonical test family (§4.3, §7):
$M=8$, $s\to\infty$, $|T|=8^s$, $|C|=4^s$, $A\asymp4^s/2$:
$(\log|T|)2^s/A\asymp s2^{1-s}\to0$ (TOP nontrivial), $A/|C|\to1/2$.

---

## 4. Proof attempt: multiscale decomposition, and the exact failing step

### 4.1 What the proved lemmas give, simultaneously

Let $U$ be independent in $G(X,Y)$, $|U|=t$, $X$ GAP$_d$ ($\ell=1$ wlog).
G1PP §5.1: every pair's sum is in Top of its minimal tile. Partition pairs
by minimal-tile shape. The proved necessary conditions (G1PP §2, all
simultaneous over directions/scales/offsets — *not* one modulus):

- **GAP/SUB:** $Y$-free intervals/sub-boxes are independent $\Rightarrow$
  every sub-box $B$ with $|B|\ell>2A$ has $\mathrm{Mid}(B)\cap Y\ne\varnothing$
  in the strong quantitative form of ALT below.
- **COL:** per direction segment $f\ge m/A-1$ (Turán) — density $\ge1/A$
  along every column segment.
- **ALT:** per sub-box $B$: $\sum_{\sigma\in Y_B}r_B^{\rm un}(\sigma)\ge
  |B|^2/(4A)-|B|/2$.
- **EVEN:** only if $Y$ even-supported: $\alpha\ge2^d$ (one-modulus
  obstruction, not used beyond that — cf. ML3-EXTRACT §5 lesson).

Summing ALT over a partition of $S$ into tiles of a fixed shape telescopes
to global ALT up to the factor $2^d$ on both sides (G1PP §5.2): alteration
at all scales $\approx$ global alteration. **No log factor can emerge from
Turan/alteration arguments**: they are degree/averaging bounds, sharp for
general graphs (disjoint cliques). Any $\log$ must come from entropy:
counting the *number* of candidate $U$'s against the probability that a
given $U$ is missed. That is §4.3.

### 4.2 Exhibited-$U$ templates (lower bounds on $\alpha$)

1. **Central box:** $U\subseteq C$ (Lemma 3.1) — pair sums all in Top;
   hits only $Y\cap$Top.
2. **Parity transversal:** one point per parity class ($2^s$ points in a
   tile of support $s$): pair sums not all-even; kills even-supported $Y$
   (EVEN). For general $Y$ it is a $2^s$-point candidate pruned by greedy.
3. **Cantor-type subcube** (construction STATUS §4.7): fix all but $j$
   digits/coordinate-patterns so pair-sum patterns have few "central"
   coordinates, disjoint from top-multiplicity $Y$. In GAP language: a
   corner sub-box $B$ (low quarter in each coordinate) has
   $\mathrm{Mid}(B)$ disjoint from global Top($S$); column allocations hit
   only pairs varying in one coordinate inside $B$; pairs varying in
   $\ge2$ coordinates see only base density. Formally this is Lemma 3.1
   applied recursively inside $B$ — the "outside" points are those needing
   $\ge2$ active coordinates.

Templates 1–3 are exactly Theorem-M heavy classes in dyadic dress (§6).

### 4.3 The log factor: random-$Y$ sufficiency and its Freiman gap

**Claim (S-random).** Let $Y_C$ be random in $\mathrm{Mid}(C)$ with density
$\varepsilon$. If $\varepsilon\ge K(\log|C|)/B$ for suitable absolute $K$,
then $\Pr[\alpha_C\le B]\to1$; combined with Lemma 3.1
($Y\supseteq$ non-Top) this gives $\alpha_T\le B+2s$ with Top-density
$\varepsilon$ — **no $2^s$**.

*Attempt.* For $U\subset C$, $|U|=B+1$: $\Pr[\mathrm{Mid}(U)\cap Y_C=
\varnothing]=(1-\varepsilon)^{|\mathrm{Mid}(U)|}$ (distinct sums independent).
Union bound needs, for every $U$:
$$\varepsilon\,|\mathrm{Mid}(U)|\ \gtrsim\ \log\#\{U':|U'|=B+1,\ |\mathrm{Mid}(U')|
\le|\mathrm{Mid}(U)|\}.$$
Generic $U$: $|\mathrm{Mid}(U)|\approx B^2/2$, RHS $\approx B\log|C|$:
needs $\varepsilon B\gtrsim2\log|C|$ ✓ at $\varepsilon=K\log|C|/B$.
Structured $U$ (sub-boxes, APs, progressions): $|\mathrm{Mid}(U)|\approx
\kappa B$ with $\kappa\in[2,2^s]$ (sub-box side $\ell$: $\kappa=2^s$;
1-D AP: $\kappa=2$). Number of such $U$ is only $\approx|C|^2$
(choice of progression), needs $\varepsilon\kappa B\gtrsim2\log|C|$ ✓
since $\kappa\ge2$.

**Exact failing step.** Intermediate doubling: $U$ with
$2B\le|\mathrm{Mid}(U)|\le KB$, $2^s\le K\le B/K_0$ (small-but-not-tiny
doubling, dimension growing). Freiman's theorem in $\mathbb Z$ (via
superincreasing encoding, sums digitwise) puts $U$ in a GAP $P$ with
$|P|\le f(K)B$, $f$ exponential in $K$ in known bounds (Sanders-type:
dimension/density losses $\exp(O(K))$). Counting $\subset$ progressions
costs $\approx f(K)B$ in the exponent vs gain $\varepsilon KB\approx
K\log|C|\cdot(K_0)$: need $K\log|C|\gtrsim f(K)B$, false when
$B\gg\log|C|$ and $f$ superlinear. No completed counting of
$\{U\subset C:|\mathrm{Mid}(U)|\le KB\}$ at the required precision exists
in G1PP or here; this is the same Freiman-vs-generic dichotomy named in
G1PP §4/§5.4, now localised to the central box. **[Conditional]** on such
counting (e.g. $N_K\le\exp(O(K\log|C|+B\log f(K)))$ with $f(K)\le K^{O(1)}$),
(S-random) holds and repaired TOP is **false for every fixed $c>0$** by the
$M=8$, $s\to\infty$ family of §3.3: achieved density
$\asymp(\log|C|)/B$ vs TOP's $(\log|T|)2^s/A$, ratio $\asymp\frac43 2^{-s}
\to0$ (arithmetic in §7.4).

Necessity of $\log$ (deterministic $Y_C$, $\alpha_C\le B\Rightarrow
\varepsilon\gtrsim(\log|C|)/B$) is the dual AP-hitting problem:
$Y_C$ must hit $\mathrm{Mid}(U)$ for every $|U|=B+1$; in particular every
$(2B+1)$-term AP arising as $\mathrm{Mid}(\text{AP}_B)$. Counting those
APs vs incidences per $\sigma$ gives only $\varepsilon\gtrsim1/B$
(§4.1); improving to $\log|C|/B$ needs Szemerédi-type input (complement
of $Y_C$ has no long AP from $\mathrm{Mid}$-family) with quantitative
bounds far weaker than $\log$ at $B\approx\lambda^3$, $|C|\approx e^\lambda$.
**Both directions open at the same Freiman/AP step.** What is *not* open:
the $2^s$ factor — every proved bound (§3.2) and every heuristic
((S-random) above, G1PP §5.3's $(4/3)^s$ for *generic* $U\subset T$ —
generic $U$ is the wrong adversary; $U\subset C$ is harder for $Y$) has
$2^s$ absent or of opposite sign once the adversary is allowed to
concentrate in $C$.

### 4.4 Log-power accounting for $\alpha\le C\lambda^3$

- TOP-(S) at density $\varepsilon=K\log|T|/A$ on $C$: gives $\alpha_T\le A$
  [Conditional §4.3] — log power in $\alpha$: $3$ (from $A=C\lambda^3$),
  numerator log-power $1$ inside $\varepsilon$. No $\lambda^4$ appears.
- Improved candidate budgets: intermediate shapes ($2\le s\le d-1$,
  excluding global) receive only base density $q_0\approx2^{-d}/3$
  (G1PP §4 allocation). The guarantee from §4.3-type union bounds is then
  $\alpha\lesssim(\log|T|)/q_0\approx2^d\log|T|\approx A^{3/2}\log|T|
  =\lambda^{9/2+o(1)}$, i.e. **not** $\alpha\le A$. Column shapes
  ($s=1$) are funded ($\varepsilon^{(i)}$ total $\le1/4$) and give the
  $s=1$ case of (S) [Conditional]; global top gives $s=d$ central $U$.
  The unfunded intermediate supports are precisely where $U$ lives
  (minimal tiles of spread $U$, G1PP §5.1) — Lemma 3.1 recursion reduces
  them to central boxes at those shapes, whose density is $q_0$.
- Hence even granting §4.3, TOP-(S) does **not** prove $\alpha\le A$ for
  the improved candidate; it proves $\alpha\le A^{3/2}\mathrm{polylog}$
  ([Conditional]). And TOP-(N) is false (§2). The candidate's fate is
  decided by whether a *deterministic* $Y$ (not random) can beat the
  random density at intermediate shapes within budget — coverage/reuse
  (§5) — which is exactly the Freiman step in disguise.

---

## 5. Budget accounting: why §5.2's sum does not close

Let shapes $\mathfrak m=(m_i)$, $m_i\in\{1,2,4,\dots,2^{L_i}\}$,
$L_i=\log_2k_i$. Per shape, tiles partition $S$; Top sets for fixed shape
are disjoint, each of $\sigma$-count $\approx|T|$; total per shape
$\approx k$ ($\ell=1$). TOP-(N) per shape would force
$|Y|\ge k\,c(\log|T|)2^s/A$ (sum over tiles, disjoint — valid per shape).

**(a) Across shapes, $Y$-points are counted with multiplicity**
$\mathrm{cov}(\sigma)=\#\{\text{shapes}:\sigma\in\mathrm{Top}_{\text{shape}}
(\text{its tile})\}=\prod_i c_i(\sigma_i)$, $c_i$ = #scales where
$\sigma_i$ is central ($\sim\mathrm{Bin}(L_i,\tfrac12)$ for dyadic $k_i$,
G1PP §5.3). $\max_\sigma\mathrm{cov}=\prod_i(L_i+1)=:\mathrm{cov}_{\max}$,
$\mathbb E_\sigma\mathrm{cov}=\mathcal N/2^d$, $\mathcal N=\prod(L_i+1)$.
Valid deterministic consequence: $|Y|\cdot\mathrm{cov}_{\max}\ge
\sum_{\text{shapes}}(\text{per-shape LB})$. G1PP §5.2's sum omits this.

**(b) Densities $>1$ must be capped** at $|\mathrm{Top}|$ per tile. The
uncapped sum is dominated by high-$s$ shapes where TOP demands density
$\gg1$ (§2) — precisely the false part of TOP.

**(c) Random $F$ is different:** for $Y$ sampled from $\delta$,
$\mathbb E|Y|=\sum_\sigma\delta_\sigma=\sum_{\text{shapes}}\varepsilon_{\mathfrak m}k$
by linearity — no coverage discount (overlap only wastes via
$\delta_\sigma\le1$ cap). G1PP §5.3's overflow is this random-$F$
sufficiency accounting; it does not yield deterministic necessity.

Numerics (`scripts/scaling.py`, $c=1$, scenarios §5.3 of G1PP / balanced;
$\lambda\ge10^4$ needed for $L_d>0$ — crossover below): at $\lambda=10^4$,
$\log(\text{naive ratio to budget }k/2)=304$, $\log\mathrm{cov}_{\max}=282$,
corrected $\log$ ratio $=22.2$ (ratio $4.3\times10^9\approx\lambda^{2.5}$,
growing $\approx2.5\ln\lambda$ — polynomial in $\lambda$, **not**
$\exp((\log\lambda)^2)$); global-shape density demanded
$\log=22.5$ (i.e. $5.6\times10^9\times$ the maximum). With cap (b):
$\sum_{\text{shapes}}\min(\text{LB},k)\le\mathcal N k=
\mathrm{cov}_{\max}k$, corrected bound $\le k=2\times$budget — **vacuous**.
(Table in `results/scaling.md`.) So even the *shape* of the §5.2 argument
cannot be repaired into an impossibility proof without a TOP variant
whose density stays $\le1$ on the shapes that carry the sum — and §3.2
shows the true density there is $2^{-s}/A$, whose summed cost is
$\ll k/2$ (per shape $k/(4A2^s)$, times $\mathcal N$ shapes, divided by
$\mathrm{cov}_{\max}=\mathcal N$: $\approx k/(4A2^s)$).

---

## 6. Relation to combined-class Cap-PR and Theorem M (R4-A)

### 6.1 Combined Cap-PR (R3-B) = TOP-weak strength

ML3-EXTRACT §4.1: for one modulus $s$, grouping classes mod $2s$,
$|X|\le B_s^{\rm comb}(Y,A)\le B_s(Y,A)$ [Proved there]. Proof = per-class
degree bound (neighbours give distinct midpoints) + Turán. In GAP language
with *product* dyadic moduli (classes = digitwise residue classes mod
$(2m_1,\dots,2m_d)$, i.e. unions of tiles), this is exactly COL/ALT:
density $\ge c/A$ per column segment, $\sum r_B\ge|B|^2/(4A)$ per sub-box.
Proposition 3.2 is the same bound read on $C$. **Cap-PR (single, combined,
or simultaneous over dyadic scales) cannot give the $\log$ factor**: its
proof is Turán per class; Turán alone is sharp (disjoint cliques saturate
it in general graphs), so any $\log$ improvement must input sum-structure
(Freiman, §4.3) that Cap-PR does not use. Formally: TOP-log (if true)
$\Rightarrow$ TOP-weak = Cap-PR-strength, and the implication is strict
in proof strength; Cap-PR $\nRightarrow$ TOP-log. The ML3-EXTRACT §5
$k$-AP family is the warning in the other direction: single-modulus
Cap-PR (even combined) can be $\gg2n$ while $\alpha\le A$ fails
globally — simultaneity helps only when the moduli are the *right ones
for $Y$'s components* (Theorem M).

### 6.2 Theorem M transfer attempt [statement quoted R4-A §3]

**Theorem M** [MULTIMODULUS §3.1]: $m_i$ pairwise coprime odd, $Y$ covered
by AP classes mod $m_i$; if $|X|-|U|>A(\sum_iB_i^*+1)$,
$B_i^*=A(1+\sum_{j\ne i}(N/(2m_im_j)+1))$, then $\alpha(G(X,Y))>A$.
Heavy case: $X$ concentrated in a non-self class mod $2m_i$ (zero internal
edges via component $i$; $2$ invertible mod $m_i$), other components
bounded via joint classes mod $2m_im_j$. Spread: degree sum over all $i$.
Mixed form (§3.3 there): $r$ interval components allowed, hypothesis
with $(|X|-|U'|)/(r+1)$ in place of $|X|-|U|$ (largest-gap restriction).

**Dictionary attempt for TOP.** $X\leftrightarrow X_T$ (or $U$), $Y$
components $\leftrightarrow$ Top allocations at shapes $\mathfrak m$,
modulus $m_i\leftrightarrow$ dyadic scale in direction $i$, heavy class
$\leftrightarrow$ sub-box/parity class (§4.2 templates 1–3).

**Where it breaks (three independent reasons).**

1. **Coprime $\to$ laminar.** Dyadic moduli $2^{j}$ are nested:
   $\mathrm{lcm}(2^{j_1},2^{j_2})=2^{\max}$, not product. The heavy-case
   joint bound $|H\cap C^{(j)}_{r^*}|\le N/(2m_im_j)$ becomes
   $\le$ (occupancy of the coarser/finer dyadic class) — trivial
   ($\le|H|$) in the worst direction. Theorem M's power is transversality
   of coprime moduli; dyadic tiles have the opposite structure. (Across
   *coordinates* the product structure is real — digitwise classes are
   independent — but that is the tile product of §3, giving COL/ALT
   strength, not $N/(2m_im_j)$ in $\mathbb Z$.)
2. **Even moduli, self-classes.** Per coordinate mod $2^{j+1}$ the
   heavy-class vanishing still works ($x\equiv y\equiv r\pmod{2^{j+1}}
   \Rightarrow$ midpoint $\equiv r\pmod{2^j}$), so heavy classes exist;
   but there is no CRT freedom (parity is already in the class) and no
   coprime partner to bound residual degrees by. Residual degree inside
   a heavy dyadic class is bounded only by the other shapes' densities —
   i.e. by TOP-weak accounting.
3. **Cover type.** Fractal $Y$ components are digitwise *boxes* in
   $\sigma$-space. In $\mathbb Z$ (superincreasing encoding) a Top box is
   a union of $\approx k$ pool intervals; as AP cover it needs $\approx$
   that many classes (a digit condition $\sigma_i\in[l_i,u_i]$ is
   $\approx P_i$ residue classes mod $P_{i+1}$, not one AP class).
   Mixed Thm M with $r\approx|Y|/\ell$ intervals: hypothesis needs
   $(|X|-|U'|)/(r+1)>A(\cdots)$ — with $r$ huge this is vacuous.
   Conversely CAP-style: $Y$ *is* covered by intervals (pool intervals),
   and Thm M mixed form with those intervals is exactly GAP-lemma
   (largest $Y$-free gap) — alteration strength again.

**What transfers.** The heavy/spread dichotomy *skeleton*: either $U$ is
heavy in a dyadic class/sub-box (then prune by Turán inside the class;
templates §4.2) or spread (degree sum over shapes $\le\sum_{\mathfrak m}
\varepsilon_{\mathfrak m}|T_{\mathfrak m}|$, Turán). Both branches give
TOP-weak/COL bounds. The $\log$ in TOP would have to come from *union
bounding over the heavy classes at all scales* (number of classes
$\approx|T|/|{\rm tile}|$ at each shape) — that is the random-$Y$
sufficiency argument of §4.3, whose failing step is Freiman counting,
not modulus simultaneity. **Conclusion:** G1′′ fractal $Y$ genuinely
escapes Theorem M (components dyadic boxes, laminar moduli); Theorem M
gives TOP-weak and no more. The ML3-mix-extract gap (R4-A §7) is the
analogue: extraction of a *tight* cover; here the missing extraction is
"$\alpha_T\le A\Rightarrow$ Top-density at TOP level" — refuted literally
(§2), and in repaired form it is §4.3's Freiman step.

---

## 7. Counterexample attempts and numerics

### 7.1 Minimal Top-density (exact, $Y\setminus\mathrm{Top}$ free)

`scripts/minimal_top.py`: minimise $|Y\cap\mathrm{Top}(T)|$ s.t.
$\alpha_T\le A$, with $Y\supseteq\mathrm{Mid}(T)\setminus\mathrm{Top}(T)$
(free — strongest adversary against TOP-(N)). Iterative constraint
generation; separation = exact MIS (CP-SAT OPTIMAL); master optimum
certified. [Numerical-exact] for finished cases.

| $T$ ($m_i$) | $s$ | $A$ | $\min\|Y\cap$Top$\|$ | density | dens$\cdot A$ | TOP RHS dens ($c{=}1$) | ratio |
|---|---|---|---|---|---|---|---|
| (16) | 1 | 4 | 3 | 0.200 | 0.80 | 1.39 | 0.58 |
| (16) | 1 | 6 | 1 | 0.067 | 0.40 | 0.92 | 0.43 |
| (32) | 1 | 8 | 3 | 0.097 | 0.77 | 0.87 | 0.89 |
| (4,4) | 2 | 4,6 | 0 | 0 | 0 | 2.77, 1.85 | 0 |
| (8,4) | 2 | 6 | 1 | 0.048 | 0.29 | 2.31 | 0.12 |
| (8,8) | 2 | 8 | 3 | 0.061 | 0.49 | 2.08 | 0.24 |
| (4,4,4) | 3 | 6 | 1 | 0.037 | 0.22 | 5.55 | 0.04 |
| (4,4,4) | 3 | 8 | 0 | 0 | 0 | 4.16 | 0 |

Reading: density$\cdot A=O(1)$ ($0.2$–$0.8$) in all finished cases,
*decreasing* in $s$ at comparable $|T|$, while TOP's RHS grows with
$2^s$. Cases with $\min=0$ are those with $A\ge\alpha_T(Y\cap$Top$=
\varnothing)$ (max Top-closed set $\le A$; e.g. $(4,4,4),A=8$: $|C|=8$).
These toys alone force any TOP constant $c\le0.04$ *if* the cases were in
TOP's (unstated) intended window; they do not by themselves refute
$c\le0.04$ — the asymptotic family is §3.3/§4.3, conditional on Freiman.
Exploratory non-converged cases ($(32),A{=}6$ master $\ge4$ at abort;
$(16,4),A{=}8$ master $\ge3$) are recorded in the experiment note, not
used as exact minima.

### 7.2 Minimal Mid-density on the central box $C$

`scripts/minimal_mid.py`: $\min|Y_C|$, $Y_C\subseteq\mathrm{Mid}(C)$ all
counted, $\alpha_C\le B$ (this density = Top(T)-density for
$T=2C$ by §3.1). One exact finish: $C=(16)$, $B=8$: $\min|Y|=1$,
density$\cdot B=0.26$ (CP-SAT OPTIMAL both sides). Others hit the
60-round cap (greedy constraints weak); master lower bounds at abort:
$C=(32),B=12$: $\ge3$ (dens$\cdot B\ge0.57$);
$C=(8,8),B=12$: $\ge5$ ($\ge0.27$); $C=(4,4,4),B=12$: $\ge6$ ($\ge0.21$).
Labelled: exact minimum only for $(16),8$; rest are lower bounds on the
minimum from valid necessary constraints. Trend again: dens$\cdot B$
$O(1)$, no $2^s$, no $\log|C|$ growth visible at toy sizes
($\log|C|\in[2.8,4.2]$ here — cannot distinguish $\log$ from constant;
stated honestly).

### 7.3 Improved-candidate toys with exhibited $U$ (Task 3)

`scripts/candidate_constructions.py`: GAP$_2$/GAP$_3$ centre boxes
($\ell=1$), $Y$ sampled from $\delta=$ base + prioritised support-1 +
global-top (improved, G1PP §4 fractions scaled to toy), vs uniform and
all-shape fractal at matched $\mathbb E|Y|\approx n/3$. Exact $\alpha$ by
CP-SAT; exhibited $U$ greedy in corner sub-box / central tile / parity
transversal (all verified pairwise).

| $X$ centres | profile | $\|Y\|$ | $\alpha$ exact | corner $U$ lb | central-tile lb | parity lb |
|---|---|---|---|---|---|---|
| $(8,8)$ | uniform / improved / fractal_all | 19/17/18 | 25 / 24 / 24 | 4 | 9 | 4 |
| $(4,4,4)$ | uniform / improved / fractal_all | 22/24/23 | 29 / 28 / 30 | 6/5/5 | 6/5/6 | 8 |
| $(16,8)$ | uniform / improved / fractal_all | 38/40/37 | 36 / 32 / 33 | 5 | 17/15/15 | 4 |

[Numerical-exact $\alpha$ (OPTIMAL); $U$ lower bounds verified.]
Toy distortion (as G1PP §7): $d\le3$, $\ell=1$, $A_{\rm toy}$ free — exact
$\alpha\approx n/3$ at these sizes for *every* profile; profiles are
indistinguishable at toy scale. This exhibits large $U$ (e.g. exact-$\alpha$
sets, parity transversal $8=2^3$ on $(4,4,4)$) but does **not** refute
literal scaling ($\log k_d\approx A_{\rm proxy}$ distortion, G1PP §4
caveat), and does not prove $\alpha\le A$ for any profile. Its honest
content: at accessible sizes the prioritisation buys nothing measurable;
the intermediate-shape deficit (§4.4) is asymptotic bookkeeping, not a
toy-visible effect. The asymptotic exhibited-$U$ templates are §4.2
(central box / parity / Cantor-type corner sub-box), with sizes:
$|C|=|T|/2^s$ pruned by $Y_C$; $2^s$ transversal; corner sub-box of size
$|T|/4^d$ seeing only base+column edges.

### 7.4 Asymptotic conditional family (the $2^s$ refutation, modulo §4.3)

$M=8$, support $s\to\infty$, $T=[8]^s$, $C=[4]^s$ shifted,
$B=|C|/2=4^s/2$, $A_T=B+2s$, $Y\supseteq$ non-Top, $Y_C$ random density
$\varepsilon=K(\log|C|)/B$ (e.g. $K=2$: $\varepsilon=4s\ln4/4^s$):
[Conditional §4.3]
$\alpha_T\le A_T$ whp, Top-density $=\varepsilon$, while TOP-(N) demands
$c(\log|T|)2^s/A_T\asymp c\,s\ln8\cdot2^{1-s}$; ratio
$\varepsilon/\text{TOP}(c{=}1)\asymp\frac43 2^{-s}\to0$. Hence repaired
TOP fails for every fixed $c>0$ conditional on the Freiman counting of
§4.3. Unconditionally, §3.2 is the best proved lower bound and the ratio
is open — stated as the exact gap, not papered over.

---

## 8. Exact remaining gaps (precise)

- **G1′′-TOP-log (open, exact step §4.3).** For box $C$ (sides $m_i/2$),
  $B\to\infty$, $\log|C|/B\to0$: determine
  $\mu(C,B)/|\mathrm{Mid}(C)|$ up to constants, where
  $\mu=\min\{|Y_C|:\alpha_C\le B\}$. Proved: $\mu/|\mathrm{Mid}|\ge
  (|C|/|\mathrm{Mid}(C)|)/(4B)$ (Prop. 3.2 in $C$-density:
  $\asymp2^{-s}/B$ for fixed $M$). Conjectured (random-optimal):
  $\asymp(\log|C|)/B$. Both directions = Freiman counting of
  $\{U:|U|=B+1,|\mathrm{Mid}(U)|\le KB\}$ / quantitative AP-hitting.
  The $2^s$ in TOP is separated from this question: the proved bound
  (§3.2: count LB $|C|/(2A)$, density-in-Top $\asymp2^{-s}/A$) has the
  opposite $2$-exponent, and §7.1 toys trend the same way; only the
  sharp repaired form is conditional (§7.4).
- **G1′′-candidate.** $\alpha\le A$ for improved $Y$ (budgeted,
  deterministic, intermediate shapes unfunded) — open; random-$Y$
  guarantee is only $A^{3/2}$polylog (§4.4) [Conditional]. A
  deterministic construction beating random at intermediate shapes
  (coverage reuse, §5) is the analogue of ML3-mix-extract here.
- **G1′′-REACH** (G1PP §6, unchanged): reachability of top-heavy GAP$_d$
  $X$ in $\le t_R$ cheap steps. Theorem M does not apply (components are
  dyadic boxes, §6.2); no one-step unreachability for G1′′ is proved here.
- $m_i=2$ tiles and $\ell\approx A$ block effects (pool intervals of
  length $\ell$, $Y$-blocks $\ge\ell/4$): tracked only via $\ell=1$
  reduction; block-hitting cost (G1PP §2 GAP(c), $\ge n/8$) is orthogonal
  and assumed in the candidate budget.

**Bottom line.** Lemma TOP as written is **false** (proved, §2) — it
cannot be used in either direction. Its proved shadow TOP-weak
(Prop. 3.2) is alteration/Cap-PR/Theorem-M-heavy-spread strength and is
budget-compatible, so it refutes nothing. The $\log|T|$ factor (without
$2^s$) is the genuine open content, localised by the central-box
reduction to a Freiman/AP-hitting question on $C$ (§4.3); the $2^s$
factor is an artefact of fixing generic spread $U$ instead of the
hardest $U\subseteq C$. Retention (R) is neither proved nor refuted by
this track; the G1′′ candidate remains open at G1′′-TOP-log +
G1′′-REACH above.

## 9. Evidence, reproduction, limitations

- **Main note:** this file (`TOP.md`).
- **Scripts:** `scripts/core.py` (tile/Top definitions, greedy, central
  box), `scripts/literal_top.py` (§2 finite checks),
  `scripts/minimal_top.py` (§7.1, exact minima),
  `scripts/minimal_mid.py` (§7.2),
  `scripts/candidate_constructions.py` (§7.3),
  `scripts/scaling.py` (§5, log-domain).
- **Results:** `results/literal_top.json`, `results/minimal_top.json`,
  `results/minimal_mid.json`, `results/candidate_toys.json`,
  `results/scaling.json`, `results/scaling.md` (table);
  records `records/2026-12-15-round4-top-01.md` (literal + minimal),
  `-02.md` (candidate toys), `-03.md` (scaling); `SHA256SUMS.txt`.
- **Reproduce** (workdir = this folder; Python 3.11.9, NumPy 2.4.6,
  OR-Tools 9.15.6755; seed 20261215 where random):
  `python scripts\literal_top.py` (seconds);
  `python scripts\minimal_top.py` (~10 s);
  `python scripts\minimal_mid.py 0 1 3 5` (~2.5 min; cases 1,3,5 hit
  round cap by design — lower bounds recorded);
  `python scripts\candidate_constructions.py` (~1 min);
  `python scripts\scaling.py` (seconds).
- **Limitations:** $\ell=1$ centre graph throughout numerics (block
  structure only via G1PP quotes); Top definition §1.1 (matches G1PP
  §5.1; $\pm1$ variants do not affect §2 density-cap argument, which is
  stated generously); toy $d\le3$, $|T|\le64$ for exact minima —
  $\log$ vs constant indistinguishable at toy sizes (§7.2);
  minimal-mid non-converged cases are lower bounds only;
  §4.3 random claim is [Conditional] on named Freiman counting —
  not proved; Theorem M quoted from R4-A, not reproved.
- **Suggested INDEX rows** (index not modified — scope is this folder):
  `2026-12-15-round4-top-01 | round4-top | Lemma TOP (G1'' step) resolved? | literal TOP false (density cap, proved); TOP-weak proved via central box; repaired log factor open at Freiman step; Thm M gives TOP-weak only | TOP.md | Freiman counting on central box (TOP-log) + G1''-REACH`;
  `...-02 | round4-top toys | numerical-exact minimal-Top/minimal-Mid + candidate exact-alpha | literal_top.json, minimal_top.json, minimal_mid.json, candidate_toys.json, scaling.json`.
