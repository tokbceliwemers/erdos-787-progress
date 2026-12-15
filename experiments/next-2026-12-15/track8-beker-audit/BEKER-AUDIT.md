# Track 8 — Beker-route exponent audit (AUD-04, the Eq. (4) 43-power bound)

**Scope.** Paper re-derivation + verbatim reading of frozen Lean. No Lean
builds, no web. Work confined to this track folder. Frozen releases untouched.

**Evidence labels.** [Lean-frozen] = statement read verbatim in canonical
`proofs/analytic/Erdos787Analytic/` (cited by file:line). [Checked] =
`verify_beker.py` in this folder (ALL PASS; output in
`verify_beker_output.txt`). [Paper] = argument below. [Audit-quoted,
not re-verified here] = Beker statements taken only from
`experiments/audit/STATUS.md` §B, per instructions (the audit itself claims
verbatim verification against arXiv html v2; this track did not re-check).

**Sources read first:** repo `AGENTS.md`, `CURRENT_STATUS.md` (V0–V2, F2),
`experiments/audit/STATUS.md` §§B–C, overnight
`experiments/overnight-2026-12-15/STATUS.md` (Lemma M refuted; capacity
retention conditional — neither changes the one-step Eq. (4) implication,
see §5), draft `MIDPOINT-RESEARCH-NOTE.md` §§2–3, frozen
`TuranConflict.lean` (lines 361, 8266, 8507, 9802, 9821, 19648–19707,
19906–19944), `Sub437Scaled435.lean:19-24` (Config),
`OneThirteenthScale.lean:40-41` (threshold), `Sub481Ledger.lean` (Dd
bounds), `Sub565Weighteddef.lean:499-567` (`log_Dd_le181_498`), and
`Audit787.lean:75` in the frozen release candidate (`fixed_config`).

---

## 1. Eq. (4) re-derived, with exact exponents

**Statement** (draft §3; audit §C). Let $t\ge 9216$ be an integer,
$H_t = 1+\log(2t)$, $\Phi(t)=\exp\!\big(10^{110}\, t^{13} H_t^{9}\big)$.
For finite $X,Y\subset\mathbb R$ with $|X|=n$, $|Y|=m$, $D=X\setminus Y$,
$d=|D|$, $a=\alpha(G(X,Y))$ ($G(X,Y)$: distinct $x,x'$ adjacent iff
$(x+x')/2\in Y$):

$$
a<t,\qquad m\le 2n,\qquad n\ge 4t^{44}\Phi(t)\quad\Longrightarrow\quad d<n/t^{43}. \tag{4}
$$

**Proof chain (contrapositive).** Assume $a<t$, $m\le2n$,
$n\ge4t^{44}\Phi(t)$ and, for contradiction, $d\ge n/t^{43}$.

*Step 0 — integer model [Paper; audit §B].* A $\mathbb Q$-linear
$\varphi$ on $\mathrm{span}_{\mathbb Q}(X\cup Y)$ avoiding the finitely
many hyperplanes $\varphi(v)=0$ ($v$ nonzero differences and
$x+x'-2y\ne0$), then clearing denominators, gives $X,Y\subset\mathbb Z$
with identical $n,m,d,a$ and graph. Henceforth $X,Y\subset\mathbb Z$.

*Step 1 — Turán on $D$ [Paper; audit §B].* If $d\ge2a$ then $G[D]$,
being $K_{a+1}$-free, has average degree $\ge d/a-1\ge\rho d$ with
$\rho=1/(2a)$ (Turán: $e\ge d(d/a-1)/2$). Edge sums lie in
$P=\{2y:y\in Y\}$, $|P|=m$. Any $a+1$ distinct points of $D$ with all
pairwise midpoints in $D$ would be independent in $G(X,Y)$ (midpoints
$\notin Y$), contradicting $a=\alpha$; so no such configuration exists.

*Step 2 — Eq. (3) extraction [Paper; AUD-01, taken as premise].*
Random centre $c\in D$, $S=N(c)$, $s=|S|$; "bad" ordered pair = $<\beta d$
common neighbours in $D$, $\beta=\rho^2/128$; $b$ = #bad ordered pairs in
$S^2$ (diagonal counted). $\mathbb E s^2\ge\rho^2d^2$,
$\mathbb E b\le\beta d^2$, so some $S$ has $s^2-64b\ge\rho^2d^2/2$.
Deleting vertices with $>s/4$ bad partners leaves $R\subseteq D$,
$r=|R|\ge 15s/16\ge\rho d/2=d/(4a)$, any two points of $R$ having
$\ge s/2$ common *good* partners in $S$. Difference counting
($|\Delta|\cdot\beta d\le m^2$ for $\Delta$ = differences of good pairs;
$|R-R|\cdot s/2\le|\Delta|^2$ disjointness as in audit §B) gives

$$
B:=\frac{|R-R|}{r}\ \le\ \frac{2m^4}{sr\beta^2d^2}\ \le\
\frac{8\,(m/d)^4}{\rho^2\beta^2}\ =\ 2^{23}a^6(m/d)^4,
\qquad\text{since } 8/(\rho^2\beta^2)=2^{17}(2a)^6. \tag{3}
$$

[Checked: exact rational arithmetic, $2^{23}a^6$ for
$a\in\{1,2,3,10,100,9215\}$.] Also $B\ge1$ since $|R-R|\ge2r-1\ge r$
($r\ge1$).

*Step 3 — Plünnecke* [Lean-frozen wrapper; §3 below]:
$|2R-2R|\le B^4 r$, where $2R=R+R$.

*Step 4 — odd model* [Lean-frozen, `TuranConflict.lean:9802`
`exists_odd_N_and_embedding`]: for nonempty $R\subset\mathbb Z$ there are
odd $q$, $R'\subseteq R$, $|R'|\ge r/2$, $f:\mathbb Z\to\mathbb Z/q\mathbb Z$
order-2 Freiman iso on $R'$, with
$4|2R-2R|<q\le 8|2R-2R|+1$.

*Step 5 — frozen Config* [Lean-frozen: `Sub437Scaled435.Config`,
`Sub437Scaled435.lean:19-24`; discharged by `Independent787.fixed_config`,
frozen `Audit787.lean:75`: `fixed_config (k) (9216 ≤ k) : Config (10^110) k`]:
for odd $q$ and $S\subseteq\mathbb Z/q\mathbb Z$ with
$|S|\ge q/\big(17\,\mathrm{Dd}(t)^4\big)$ and
$q\ge\exp\!\big(10^{110}t^{13}H_t^9\big)=\Phi(t)$, there is an injective
$\alpha:\mathrm{Fin}\,t\to S$ with $\alpha_i+\alpha_j=\zeta_{ij}+\zeta_{ij}$,
$\zeta_{ij}\in S$, for all $i<j$.

*Arithmetic of the hypotheses.* From $d\ge n/t^{43}$ and $m\le2n$:
$m/d\le 2t^{43}$. From $a<t$: $a^6<t^6$. Hence by (3)

$$
B\le 2^{23}\,t^{6}\,(2t^{43})^4 = 2^{27}\,t^{6+172}=2^{27}t^{178}. \tag{$\ast$}
$$

[Checked: $6+4\cdot43=178$; coefficient $23+4=27$.]
From $n\ge4t^{44}\Phi(t)$: $d\ge 4t\Phi(t)$, so $d\ge2a$ (as $2a<2t\le4t\Phi$,
$\Phi\ge1$) and $r\ge d/(4a)\ge\Phi(t)$ (as $t>a$). Also
$q>4|2R-2R|\ge4|R-R|\ge4(2r-1)\ge r\ge\Phi(t)$ — here
$|2R-2R|\ge|R-R|$ because $x-y=(x+u)-(y+u)$ for any fixed $u\in R$, and
$|R-R|\ge2r-1$ for a finite set of integers. (This one line is the
$q\ge r$ justification the draft omits; audit §C flagged it. [Paper].)

Density: $|f(R')|=|R'|\ge r/2$ and $q\le8B^4r+1\le9B^4r$ (as $B^4r\ge1$), so

$$
\frac{|f(R')|}{q}\ \ge\ \frac{r/2}{9B^4r}=\frac1{18B^4}
\ \ge\ \frac1{18\,(2^{27}t^{178})^4}
=\frac{2^{-108}}{18}\,t^{-712}.
$$

Config floor: $\mathrm{Dd}(t)\ge2^{30}t^{181}$ (proved in §2 below), so
$1/\big(17\mathrm{Dd}(t)^4\big)\le \tfrac1{17}2^{-120}t^{-724}$. Since
$\mathrm{Dd}(t)/B\ge2^{30}t^{181}/2^{27}t^{178}=8t^3$,
$17\mathrm{Dd}^4\ge17\cdot8^4t^{12}B^4\ge18B^4$ with enormous margin
(ratio $(17/18)2^{12}t^{12}$; [Checked] log-margins in §2 table), i.e.
$1/(18B^4)\ge1/(17\mathrm{Dd}^4)$: the density hypothesis of Step 5 holds.

*Pullback.* $\alpha_i=f(x_i)$, $\zeta_{ij}=f(z_{ij})$ with unique
$x_i,z_{ij}\in R'$ ($f$ injective on $R'$ by Freiman iso). Order-2 pullback
([Lean-frozen] `freiman_pullback_midpoint_config`, `TuranConflict:2684`;
single-triple form `pullback_midpoint_mem_Y`, `:8407`):
$\alpha_i+\alpha_j=\zeta_{ij}+\zeta_{ij}\Rightarrow x_i+x_j=z_{ij}+z_{ij}$
in $\mathbb Z$. The $x_i$ are $t$ distinct points of $R'\subseteq D$ with
all pairwise midpoints in $D\subseteq X\setminus Y$, i.e. $\notin Y$:
an independent set of size $t>a$ in $G(X,Y)$ — contradiction.
Hence $d<n/t^{43}$. ∎

**Status of (4).** Stands as a mathematical implication conditional on the
paper proof of (3) (Step 2). Steps 3–5 use frozen Lean statements read
verbatim; the assembly (Steps 0, 4-arithmetic, pullback gluing) is paper
glue, not a frozen Lean theorem. See §4 for the present/missing inventory.

### Exponent ledger for Eq. (4)

Generalise the drop exponent to $E$ (aim: $d<n/t^{E}$ under
$n\ge4t^{E+1}\Phi(t)$). Then $m/d\le2t^{E}$ and:

| Step | Quantity | $t$-exponent | Origin |
|---|---|---|---|
| (3), $a$-factor | $a^6$, $a<t$ | $6$ | $\rho=1/(2a)$, $\beta=\rho^2/128$: coeff $\propto(\rho\beta)^{-2}\propto a^6$ [Checked] |
| (3), $(m/d)$-factor | $(m/d)^4\le(2t^E)^4$ | $4E$ | $|\Delta|\le m^2/(\beta d)$ and $|R-R|s/2\le|\Delta|^2$: $(m/d)^4$ |
| $B$ total | $B\le2^{27}t^{6+4E}$ | $6+4E$ ($=178$ at $E=43$) | $23+4=27$ in coefficient |
| Plünnecke (Step 3) | $|2R-2R|\le B^4r$ | $4(6+4E)=24+16E$ ($=712$) | $m{=}n{=}2$ Plünnecke–Ruzsa power 4 |
| Embedded density | $\ge1/(18B^4)$ | $-(24+16E)$ ($t^{-712}$) | Step 4: $q\le8B^4r+1$ |
| Config floor | $1/(17\mathrm{Dd}^4)$, $\mathrm{Dd}\asymp t^{181}$ | $-724$ | $181=6\cdot28+13$ (§2); factor 4 from Plünnecke shape of `exists_embedding_density_ge` |
| Frozen threshold | $\Phi(t)=\exp(10^{110}t^{13}H_t^9)$ | $13$ on $t$, $9$ on $H_t=1+\log2t$ | `oneThirteenthThreshold` (`OneThirteenthScale:40`) at $C=10^{110}$ |
| Conclusion | $d<n/t^{E}$, $4t^{E+1}\Phi$ | $E=43$, $44=E{+}1$ | $E_{\max}=\big\lfloor(181-6)/4\big\rfloor=43$ (density); $+1$ so $r=d/(4a)\ge\Phi$ |

So in Eq. (4): **$178=6+4\cdot43$, $712=4\cdot178$, $724=4\cdot181$,
$43=\lfloor(181-6)/4\rfloor$, $44=43+1$.** Beker's $68$ and $16$ contribute
**nothing** to Eq. (4) — they belong to the alternative Eq. (1) route,
where Beker Thm 3.1 [audit-quoted] bounds $\log q$ by
$O\big((a{+}1)^{68}\log^{16}(20B^4)\big)$ directly, instead of invoking
frozen Config. The two routes must not be conflated (draft §2 vs §3).

---

## 2. The Dd direction — resolving the $181$ upper/lower "confusion"

Three frozen facts, all with exponent $181$ (i.e. $\mathrm{Dd}(k)\asymp k^{181}$):

- **Definition** [Lean-frozen, `TuranConflict:19648-19658`]:
  $C_1=2^{36}(3/2)^{13}$; $C_2(k)=\lceil115200\,C_1^2k^{28}\rceil_+$
  ($800/(1/12)^2=115200$); $\mathrm{Dd}(k)=2^{30}C_2(k)^6(3k/2)^{13}$.
- **Lower bound** [Lean-frozen]: `le_C2` (`:19703`):
  $C_2(k)\ge115200\,C_1^2k^{28}\ge k^{28}$ (using $C_1\ge1$, `:19664`).
  With $(3k/2)^{13}\ge k^{13}$: $\mathrm{Dd}(k)\ge2^{30}k^{168+13}
  =2^{30}k^{181}$ [Paper arithmetic; the frozen `pow181_lt_Mdbl`
  (`:19912-19944`) proves the weaker $k^{181}\le\mathrm{Dd}(k)$ by dropping
  $2^{30}\ge1$; `Sub481Ledger.pow181_le_Dd` (`Sub481Ledger:254`) same].
  **This is the bound Eq. (4) uses.**
- **Upper bound** [Lean-frozen]: `log_Dd_le181_498`
  (`Sub565Weighteddef:507-508`): $\log\mathrm{Dd}(k)\le181\log k+710$
  ($k\ge2$); equivalently [Lean-frozen] `Dd_le_const_pow181`
  (`Sub481Ledger:226`): $\mathrm{Dd}(k)\le2^{739}k^{181}$. **Not used by
  Eq. (4).** Its role in the frozen endpoint is the opposite direction:
  there one *produces* a set of density $\ge\exp(-800\log k)$ and must
  dominate the Config floor $1/(17\mathrm{Dd}^4)$ from below via
  $\log17+4\log\mathrm{Dd}\le800\log k$ (`Sub565Weighteddef:587-614`).

**No contradiction:** both bounds hold simultaneously,
$181\log k\le\log\mathrm{Dd}(k)\le181\log k+710$, i.e.
$\mathrm{Dd}\asymp k^{181}$ with $\log$-constant between $20.8$ ($=30\log2$,
audit's weak lower bound) and $710$. Using the *true* constants from the
definitions, $C_2\ge115200C_1^2k^{28}$ gives
$\log\mathrm{Dd}\ge\big(30\log2+6\log(115200C_1^2)+13\log\tfrac32\big)
+181\log k$ with constant $\approx458.7$ [Checked] — audit's $2^{30}$
discards a factor $e^{\approx438}$, which is harmless (margin below).

**Direction in Eq. (4), spelled out.** The Config hypothesis needs
embedded density $\ge$ floor $=1/(17\mathrm{Dd}^4)$. To *verify* it from
below-bounds on the embedded density one must *upper-bound the floor*,
which needs a **lower** bound on Dd. The prompt's phrase
"$1/(17\mathrm{Dd}(t)^4)$ with $\mathrm{Dd}(t)\ge2^{30}t^{181}$ gives
density $\le t^{-724}\cdot\mathrm{const}$" is therefore about the
**floor**, not the embedded density: floor $\le\tfrac1{17}2^{-120}t^{-724}$,
while embedded density $\ge\tfrac1{18}2^{-108}t^{-712}$. The audit claim
$1/(18B^4)>1/(17\mathrm{Dd}^4)$ is the correct direction and is
[Checked] numerically (log-scale; sufficient condition
$17\mathrm{Dd}_{\rm lo}^4\ge18B_{\rm up}^4$):

| $t$ | $\log_{10}\big(1/(18B_{\rm up}^4)\big)$ | $\log_{10}\big(1/(17\mathrm{Dd}_{\rm lo}^4)\big)$ | diff ($\log_{10}$ ratio) | margin even with weak $\mathrm{Dd}\ge t^{181}$ ($\log$-margin) |
|---|---|---|---|---|
| $9216$ | $-2856.52$ | $-2907.68$ | $51.16$ | $34.63>0$ |
| $10^5$ | $-3593.77$ | $-3657.35$ | $63.59$ | $63.24$ |
| $10^6$ | $-4305.77$ | $-4381.35$ | $75.59$ | $90.87$ |
| $10^9$ | $-6441.77$ | $-6553.35$ | $111.59$ | $173.76$ |

Ratio $=(17/18)\,2^{12}t^{12}$ exactly [Checked]. Even the weaker frozen
bound $\mathrm{Dd}\ge t^{181}$ suffices for all $t\ge9216$ (margin turns
positive already at $t\approx514$ [Checked]).

**Origin of $181=6\cdot28+13$.** $13$: SSV doubling of the first-stage set,
$|X_1+X_1|\le C_1k^{13}|X_1|$ with $C_1=2^{36}(3/2)^{13}$
(`sub24_ssv52_diagonal_k`, `:7472`; its conclusion has the retained-size
denominator $(C_1k^{13})^2\cdot k^2$-shape $=C_1^2k^{28}$, hence $28=2\cdot13+2$).
$28$: exponent in $C_2$'s definition (chosen $\asymp C_1^2k^{28}$ so the
retention $|Y|\le C_2|Y_2|$ holds). $6$: power of $C_2$ in the
second-application doubling coefficient
$2^{30}C_2^6(3k/2)^{13}$ (`second_application_diagonal`, `:7564-7568`;
$k$-power form $2^{17}3^{13}k^{181}$ at `:7704`). So $181$ is the SSV
second-application doubling exponent, packaged as `Dd`.

---

## 3. Plünnecke wrapper (§361) vs the draft's minimal-$U$ sketch

**Exact frozen statements read verbatim** (`TuranConflict.lean`, pointwise
notation; $2\bullet B=B+B$):

- *Difference wrapper, $\mathbb Q_{\ge0}$* (`:361-375`):
  `card_two_nsmul_sub_two_nsmul_le_of_doubling {A B : Finset G} (hA : A.Nonempty) {K : ℚ≥0} (hK : ((A-B).card : ℚ≥0) ≤ K*(A.card)) : ((2•B-2•B).card : ℚ≥0) ≤ K^4*(A.card)`.
  Proof: Mathlib `Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub`
  at $m=n=2$, then `gcongr`. At $A=B=R$, $K=|R-R|/r\in\mathbb Q_{\ge0}$:
  exactly $|2R-2R|\le K^4r$.
- *Sum wrapper, $\mathbb Q_{\ge0}$* (`:8266-8279`)
  `card_two_nsmul_sub_two_nsmul_le_of_card_add_self`: hypothesis
  $|X'+X'|\le M|X'|$ $\Rightarrow|2\bullet X'-2\bullet X'|\le M^4|X'|$.
- *Sum wrapper, $\mathbb R$* (`:8507-8532`)
  `card_two_nsmul_sub_two_nsmul_le_real`: same with $M:\mathbb R$
  (proof via $K_q=|X'+X'|/|X'|\in\mathbb Q_{\ge0}$, cast).
- *Packaged density (sum form)* (`:9821-9866`) `exists_embedding_density_ge`:
  from $|X'+X'|\le M|X'|$ gives odd-model density $\ge1/(17M^4)$
  (the $17=8\cdot2+1$ constant: $N\le8M^4|X'|+1\le17M^4|X''|$).

**Impact on Eq. (4): none on exponents or constants (up to $18\to17$).**
The wrapper *is* Plünnecke–Ruzsa at $m=n=2$; it replaces both compressed
steps of the draft's minimal-$U$ sketch — (i) the summing induction
$|U+2R|\le\gamma^2|U|$ and (ii) the squaring
$|2R-2R|\cdot|U|\le|U+2R|^2$ — by the Mathlib lemma. The audit's
[Sketch/gap] verdict on the draft exposition is thereby fully closed for
a Lean assembly. Feeding the *difference* bound $B$ into the sum wrappers
(`:8266`, `:8507`, `:9821`) would be a type error of hypotheses (draft's
warning, audit §C, endorsed here).

**What must still be supplied (glue, no new mathematics):**
1. Instantiate $A=B=R$ ($R$ nonempty since $r\ge\Phi\ge1$).
2. $\mathbb Q_{\ge0}\to\mathbb R$ cast: Eq. (3) is a real inequality;
   take $K_q=|R-R|/r\in\mathbb Q_{\ge0}$, get $|2R-2R|\le K_q^4r$ in
   $\mathbb Q_{\ge0}$, cast to $\mathbb R$, use $K_q\le B_{\rm real}$,
   monotonicity of $x^4$. (A named real difference wrapper is absent —
   only the $\mathbb Q_{\ge0}$ form at `:361`; deriving the $\mathbb R$
   form by copying the `:8507` proof pattern is ~15 lines.)
3. Density arithmetic: a *difference* analogue of
   `exists_embedding_density_ge` is absent; copying `:9821`'s proof with
   step 2 in place of `:8507` yields density $\ge1/(17B^4)$ — slightly
   better than the draft/audit's $1/(18B^4)$ (which came from
   $(r/2)/(8B^4r+1)$). With $17$ in both places the condition becomes
   $\mathrm{Dd}\ge B$; exponent margin unchanged ($181$ vs $178$).

---

## 4. Loss hunt

Parametrise a hypothetical config theorem by
$(\text{threshold exponent }s,\ \text{coefficient }C_0,\ \text{density exponent }\eta)$:
config exists in $S\subseteq\mathbb Z/q\mathbb Z$ if
$q\ge\exp(C_0t^sH^9)$ and density $\ge t^{-\eta}$ (up to constants).
Frozen Config: $(s,C_0,\eta)=(13,10^{110},724)$ with $\eta=4\cdot181$,
$t\ge9216$. Beker Thm 3.1 [audit-quoted]: threshold
$\log q\lesssim t^{68}\big(\log(2/\alpha)\big)^{16}$ — i.e. $s=68$,
log-power $16$, with $\alpha$ entering only logarithmically (no fixed
$\eta$; $C_0$ implicit in $O(\cdot)$).

For Eq. (4) at drop exponent $E$: density needs $24+16E\le\eta$ (up to
consts), i.e. $E_{\max}=\lfloor(\eta-24)/16\rfloor$; reach needs
$\log\Phi(t)=C_0t^sH^9\lesssim\lambda:=\log(2N)$, i.e.
$t_{\max}(\lambda)\asymp(\lambda/C_0)^{1/s}H^{-9/s}$.

| Loss factor | Where it enters | Intrinsic or artifact? | Effect of removing it (quantified) |
|---|---|---|---|
| $68$ (Beker Thm 3.1 $t^{68}$) | Eq. (1) route only; **not** Eq. (4) | Intrinsic to Beker's method [audit-quoted]; mirrors his $c<1/68$ lower-bound exponent (`CURRENT_STATUS` V0). The $1/36$ Zhi claim there is unrefereed and not re-verified here. | $68\to13$: Eq.(1) reach exponent $1/68\to1/13$ (matches frozen). $68\to\tfrac13$: needed to reach $t\sim\lambda^3$. Even at $68\to36$: $a\sim\lambda^3$ gives RHS $\sim\lambda^{108}\gg\lambda$, still vacuous. |
| $16$ (Beker $\log^{16}(2/\alpha)$) | Eq. (1)/(2) only | Intrinsic to Beker's counting [audit-quoted]. In (2) it becomes the root: $68/16=17/4$. | $16\to1$: $t_{\max}$ gains only a polylog factor $(\log\lambda)^{15/68}$; reach exponent $1/68$ unchanged. Minor. |
| $13$ + $10^{110}$ (frozen threshold $\exp(Ct^{13}H^9)$) | **Eq. (4) reach** (binding) | $13$ is method-intrinsic: it is the reciprocal of the frozen $1/13$ exponent (`oneThirteenthScale` $z\propto x^{1/13}(\log x)^{-9/13}$); improving $s$ *is* improving the $1/13$ theorem. $C_0=10^{110}$ is an explicit-formalisation artifact (chosen in `fixed_config` to absorb constants). $t\ge9216$ floor likewise artifact of the frozen constants. | $s=13\to1$, $C_0$ kept: $t_{\max}\sim\lambda/(10^{110}H^9)$ (exponent $1$ vs $1/13$); nonempty only for $\lambda\gtrsim10^{123}$. $s\to\tfrac13$, $C_0$ kept: still impossible at $t=\lambda^3$ ($C_0$ factor). $s\to\tfrac13$ **and** $C_0\to1$: $t_{\max}\sim\lambda^3/H^{27}$ — first counterfactual reaching target scale (polylog short). Removing $C_0$ alone ($s=13$): $t_{\max}$ gains $\times10^{110/13}\approx2.9\times10^8$; nonempty iff $\lambda\gtrsim10^{60.8}$ (vs $10^{170.8}$). |
| $181$ (Dd exponent; floor $t^{-724}$) | Eq. (4) **drop exponent $E$ only** | Artifact of the frozen SSV packaging ($6\cdot28+13$, §2) *as a definition*, but the direction is widely misunderstood: Eq. (4) needs the floor *small*, i.e. Dd *large*. A "leaner Dd" makes Eq. (4) **worse**, not better (see below). The real content is the frozen tradeoff $(s,\eta)=(13,724)$ proved together; $\eta$ cannot be lowered for free — a new proof choosing a different density function must re-prove the config theorem at that density, and Beker's tradeoff shows $\eta$ enters his threshold only via $(\log\alpha^{-1})^{16}$ (coefficient), while $s$ stays. | $\eta\to\infty$ ($E\to\infty$): drop $d<n/t^E$ arbitrarily strong, but $t_{\max}(\lambda)$ **unchanged** ($\Phi$ dominates $4t^{E+1}$ in $\log$ scale). $\eta=724\to52$ (idealised $\mathrm{Dd}'=t^{13}\mathrm{polylog}$): $E_{\max}=43\to1$ [Checked]; $t_{\max}$ unchanged; conclusion weaker by $t^{42}$. $\eta=7240$: $E_{\max}=451$, reach unchanged. |

**The leaner-Dd question, answered.** Replace Dd by $\mathrm{Dd}'\asymp t^{13}$
in the *same-shape* Config ($\text{floor}=1/(17\mathrm{Dd}'^4)\asymp t^{-52}$),
keeping $\Phi$ ($s=13$): Eq. (4)'s density step now needs
$1/(18B^4)\ge t^{-52}$, i.e. $24+16E\le52$, so $E=1$ (from $43$). Nothing
about reach improves: $\Phi$ is unchanged, and $\log(4t^{E+1})$ is
negligible next to $10^{110}t^{13}H^9$. What "breaks" is exactly the
density comparison — the frozen floor $t^{-724}$ is *below* the embedded
$t^{-712}$ only because Dd is huge; shrink Dd and the floor rises above
the embedded density. (Constant-level subtlety [Checked]: with the
*true* Dd constant $e^{\approx458.7}$ in place of $2^{30}$, $E=44$ would
satisfy density for $t\le10^{191.1}$, but fails uniformly as
$t\to\infty$ since $182>181$; exponent-wise $43$ is the ceiling. This
buys at most $+1$ and only on a bounded $t$-range — immaterial.)

**Frozen vacuity, quantified [Checked].** $\log\Phi(9216)\approx10^{170.85}$:
Eq. (4)'s hypothesis $n\ge4t^{44}\Phi(t)$ is impossible unless
$\lambda=\log(2N)\gtrsim10^{170.8}$ even at the minimum $t=9216$
($t_{\max}<1$ for $\lambda\le10^{60}$; $t_{\max}(10^{170})=8003<9216$;
$t_{\max}(10^{200})\approx1.2\times10^6$). At the §5 target
$t\approx a\approx\lambda^3$, $\log\Phi/\lambda\approx10^{110}\lambda^{38}(\log\lambda)^9$
— audit's "$\approx(\log N)^{39}\gg\log N$" with constants restored.
Beker-route scale comparison ($C_B=1$ for scale only, his constant is
implicit): at $t=9216$, $\log_{10}(\text{needed }\log N)\approx330.6$ vs
frozen $170.8$ [Checked] — frozen wins on reach exponent ($1/13$ vs
$1/68$) despite $10^{110}$.

**Ranking.** Single most valuable removal for *reach*: the threshold
exponent $s$ ($13$ frozen / $68$ Beker). Reach exponent is $1/s$:
$0.015$ (Beker) $\to$ $0.077$ (frozen) $\to$ $1$ ($s{=}1$) $\to$ $3$
($s{=}\tfrac13$, needed for $t\sim\lambda^3$). The $181/\eta$ loss ranks
**last** for reach (zero effect on $t_{\max}$; negative if "leaner");
$16$ is polylog; $C_0=10^{110}$ is a large but exponent-neutral constant
($\times2.9\times10^8$ on $t_{\max}$, and it alone sets the
$\lambda\gtrsim10^{171}$ nonemptiness barrier at $t=9216$... jointly with
$9216^{13}$).

---

## 5. Verdict

**Revised exponent table (Eq. (4), frozen route).**

| Symbol | Value | Derivation |
|---|---|---|
| $B$-exponent | $178=6+4\cdot43$ | $a^6$ + $(m/d)^4$, $m/d\le2t^{43}$ |
| $B^4$-exponent (density) | $712$ | Plünnecke $^4$ |
| Dd exponent | $181=6\cdot28+13$ | SSV second application |
| Floor exponent | $724=4\cdot181$ | Config $1/(17\mathrm{Dd}^4)$ |
| Drop exponent | $43=\lfloor(181-6)/4\rfloor$ | density ceiling |
| Threshold | $\exp(10^{110}t^{13}H^9)$, $t\ge9216$ | frozen `fixed_config` |

**which single loss, if removed, most improves reach:**
the threshold exponent $s$ ($13$, resp. $68$ on the Beker route).
Removing it ($13\to1$) moves reachable $t$ from $\sim\lambda^{1/13}$ to
$\sim\lambda$; only $13\to\le1/3$ (with $C_0$ also $O(1)$) reaches the
$\lambda^3$ scale where Eq. (4) would bite in §5. This is not a
bookkeeping artifact — $s=13$ is the frozen theorem's own exponent.
Removing $181$ does not improve reach at all, and a leaner Dd ($t^{13}$)
*reduces* the drop exponent $43\to1$. The audit's bottom line stands and
is strengthened: (4) is vacuous at $a\approx(\log N)^3$ by a factor
$\approx10^{110}\lambda^{38}$ in log-scale, and its nonemptiness already
requires $\lambda\gtrsim10^{171}$ at $t=9216$.

**Lean formalisation shortcut for (4)? Partial — Plünnecke/embedding/Config/pullback components exist; Eq. (3) does not.**

Present [Lean-frozen, read verbatim]:
- Difference Plünnecke wrapper `:361` (the exact step; removes the
  draft's summing/squaring gap). Sum wrappers `:8266`, `:8507` present —
  must **not** be fed the difference bound.
- Odd embedding `exists_odd_N_and_embedding` `:9802`; density template
  `exists_embedding_density_ge` `:9821` (sum form; difference analogue
  missing but copyable, §3).
- Pullback: `freiman_pullback_midpoint_config` `:2684` (iff for triples),
  `pullback_midpoint_mem_Y` `:8407`, `ssv_pullback_contradiction` `:8424`
  (single-triple forms).
- Config + discharge: `Sub437Scaled435.Config` (`Sub437Scaled435:19`),
  `fixed_config` (frozen `Audit787:75`, $C=10^{110}$, $k\ge9216$);
  threshold def `OneThirteenthScale:40`.
- Dd bounds: def `:19657`, `le_C2` `:19703`, `pow181_lt_Mdbl` `:19912`,
  `Sub481Ledger.pow181_le_Dd/Dd_le_const_pow181`,
  `Sub565Weighteddef.log_Dd_le181_498` (upper; not needed for (4)).
- DRC components: `sub7_drc_two` `:1129` (common-neighbourhood deletion
  form, $\beta\in\mathbb N$), popular-difference lemmas `:2876/:2895/:3364`
  (with extra popular-neighbour hypothesis `hpop`, explicitly flagged in
  their docstrings as not supplied by codegree alone).
- `conflict_pairs_ge` `:347` (Turán-type count, constant $3k$ shape).

Missing (no Eq.-(3)-shaped statement found by grep for `2^23`/the
$B\le2^{23}a^6(m/d)^4$ bound in the analytic tree):
1. Eq. (3) itself: random-centre extraction at $\rho=1/(2a)$,
   $\beta=\rho^2/128$ (real/rational parameters), deletion, and the two
   difference counts $|\Delta|\beta d\le m^2$, $|R-R|s/2\le|\Delta|^2$,
   assembled to $B\le2^{23}a^6(m/d)^4$ with $r\ge d/(4a)$. The frozen DRC
   machinery is adjacent but differently normalised (common neighbourhood
   of a *pair* maximising score, $\beta\in\mathbb N$, posterior deletion);
   adapting it is the bulk of the work and may change constants (e.g.
   `conflict_pairs_ge` gives $\rho=1/(3a)$ quality, inflating the
   $2^{23}$ coefficient by a constant factor; $t$-exponents unchanged).
2. Integer-model lemma for arbitrary real $X,Y$ in Eq.-(3) shape
   (frozen rational-projection machinery exists for the host endpoint;
   the Eq.-(3) packaging does not).
3. Real difference-Plünnecke wrapper + difference density lemma
   (trivial glue from `:361`/`:8507`/`:9821` patterns, §3).
4. Assembly arithmetic ($d\ge n/t^{43}\Rightarrow m/d\le2t^{43}$,
   $B\le2^{27}t^{178}$, $q\ge\Phi$, density $\ge$ floor, Dd lower bound)
   and the `Fin t` pullback assembly (preimages, injectivity, pairwise
   midpoints $\Rightarrow$ independent $t$-set $>a$). Components present
   (`:2684` iff); the packaged lemma is not.

**Bottom line.** The frozen wrapper path *does* yield a shortcut for the
Plünnecke+embedding+Config segment of (4) — that segment needs no new
mathematics, only cast glue — but formalising (4) still requires proving
Eq. (3) in Lean, which is absent. Per audit §I and overnight STATUS
(Lemma M refuted; retention conditional on an unverified Chang bound),
Eq. (4) remains a restricted local implication, vacuous at the §5 scale,
and formalising it would not improve the unrestricted $1/13$ theorem.
Recommended only if Eq. (3) is wanted for independent reasons.

### Unverified quotes flagged
- Beker Thm 3.1 ($k^{68}\log^{16}$) and Lemma 4.3 form: [audit-quoted
  from STATUS §B], not re-verified against arXiv in this track.
- Zhi $c<1/36$ (`CURRENT_STATUS` V0): unrefereed claim, not used.
- Mathlib lemma name `pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub`:
  read only as invoked inside frozen `:371`; Mathlib source not inspected.

### Reproduce
```
cd experiments/next-2026-12-15/track8-beker-audit
python verify_beker.py        # stdlib only; ALL PASS (see verify_beker_output.txt)
```
