# Round 8 Track A (2026-12-15): LG-extract overcover audit — corrected summed local bound

- **Track / scope:** `experiments/round8-reachability/lg-extract/` only.
  Paper mathematics + light Python numerics. **No Lean was run.** No file
  outside this folder was modified (in particular `experiments/INDEX.md`
  was read, not edited; a corrected OV-22 row is *suggested* in §6).
- **Sources read first:** canonical `AGENTS.md`;
  `experiments/TEMPLATE.md` (experiment-record format);
  `round7-hcap/HCAP.md` (§0 pool, §2 Thm LG, §3 $F^{\rm 2lvl}$ verification,
  §7 LG-extract); `round6-ml3reach/ML3REACH.md` ((RP) §1, Thm M$^+$ §2.1,
  MIXEXTRACT-family corollary §2.2, $F^{\rm 2lvl}$ §3.4, HCap obstruction
  §4.3); `round4-multimodulus/MULTIMODULUS.md` (Thm M heavy/spread §3.1,
  $B_i^*$ §3.1, mixed form §3.3, ML3-mix-extract §7);
  `round5-mixextract/MIXEXTRACT.md` ($\star$ §1.2, family §3, every-cover
  refutation §5, loss variants §6).
- **Labels:** [Proved here] complete paper argument. [Quoted] sibling/named
  input (PNT prime intervals; Turán/Caro–Wei $\alpha(G)\ge|V|/(\bar d+1)$;
  HCAP/ML3REACH/MIXEXTRACT parameter bounds as cited).
  [Numerical-exact] exact rational / exact-$\alpha$ finite computation in
  `scripts/`. [Toy] finite analogue with free $A_{\rm cap}$.
  [Analytic scaling] log$_{10}$ upper-bound/exponent arithmetic in `scripts/`.

## Verdict summary

| Object | Verdict |
|---|---|
| **HCAP Thm LG (§2, pool form)** | **Survives verbatim.** Its proof never uses $\lvert U\rvert\le n$ or $\lvert P\rvert\ge n$; the hypothesis is stated in terms of the actual pool $P=X\setminus U$ (§1, rows I-2–I-8). |
| **HCap for $F^{\rm 2lvl}$ (§3, $\alpha$-form)** | **Survives.** There the backbone satisfies $F_{\rm AP}\subseteq F$ by construction, so $\lvert U\rvert\le n$ and the §3 pool bound $\lvert P\rvert\ge n$ are legitimate (§3.1). Not invalidated by the overcover flaw. |
| **HCAP §7 LG-extract as stated** | **Fails as stated.** The step “$\frac{n-\lvert D\rvert}{\Gamma}>A(\sum_iT_i+1)$ (then Thm LG gives $\alpha>A$ for every $\lvert X\rvert\ge2n$)” silently replaces $\lvert P\rvert$ by $n$. That needs $\lvert U\rvert\le n$, which $F\subseteq U\cup D$ does **not** give for a wasteful AP overcover (§1.2, explicit counterexample to the inference). |
| **Corrected summed local bound (SLG)** | **[Proved here §2]** If $\alpha(G(X,F))\le A$ then $\lvert X\setminus(U\cup D)\rvert\le\sum_{G}A\bigl(1+\sum_iT_i(\lvert G\rvert)\bigr)$, for *every* cover (no size hypothesis), by heavy/spread inside *every* gap. Closed form: $A\Gamma(1+Ak^2)+\frac{A^2(N-\lvert D\rvert)}2\sum_{i\ne j}\frac1{p_ip_j}$. Necessary condition only; the converse (cheap predecessor) is explicitly **not** claimed. |
| **$F^{\rm 2lvl}$ test** | Corrected bound non-vacuous: pool/RHS $\gtrsim A^{11/5}$ (same margin exponent as HCAP §3). $\lvert U\rvert/n\in[1-16A^{-1/2},\,1]$ (§3.1). |
| **MIXEXTRACT family, tight split** ($U=F_{\rm AP},D=$ blocks) | Corrected bound **non-vacuous**: RHS$/n\le 4A^{-4}+80A^{29/5}/\sqrt N\to0$, pool $\ge n$, so $\alpha>A$ for every $\lvert X\rvert\ge2n$ (§3.2). Consistent with R6 Thm M$^+$ crude mode. |
| **MIXEXTRACT family, AP-only overcover** ($U\supseteq F$ by APs alone, $D=\emptyset$) | **Vacuous** as a contradiction tool: $\lvert U\rvert$ can be $\ge2n$, min pool $=0$, bound reads $0\le$RHS (§3.2–§3.3). Static $\star$-extraction failure (R5) is about this/wasteful-cover phenomenon; it does not refute the corrected tight LG split, which holds for this family by construction. |
| **Weakest restoring hypothesis** | Exact $(n-\lvert D\rvert)/\Gamma$ inference for all $\lvert X\rvert\ge2n$ $\iff$ $\lvert U\rvert\le n$ (sharp). Summed version needs only $2n-\lvert U\cup D\rvert>$ RHS (§4). |
| **ML3-min in general** | **Still OPEN** at *corrected* LG-extract (§4): existence of a tight decomposition from (i)–(v)$+$(RP) for arbitrary reachable $F_{t_R}$. No tested family violates the corrected version. Reachability (Track C) must prove or refute it. |

---

## 0. Notation (HCAP §2 definitions, renamed only for clarity)

Fix budget $A\ge1$, $N$, target $F\subseteq[1,N]$, $n=\lvert F\rvert$.
Let $p_1,\dots,p_k$ be **pairwise coprime odd** integers $\ge3$
(HCAP §2: distinct odd primes), residues $a_i$ (HCAP: $a_i\equiv1$),
$$
U_i=\{x\le N:x\equiv a_i\ (p_i)\},\qquad
U=U_{1}\cup\cdots\cup U_{k}\quad\text{(HCAP }F_{\rm AP}\text{).}
$$
Let $D\subseteq[1,N]$ be the residual set (HCAP §2 $D$; in §3 the fine-block
set), $\mathcal G$ the connected components (integer intervals) of
$[1,N]\setminus D$ (the *gaps*), $\Gamma=\lvert\mathcal G\rvert$,
$G_{\max}=\max_{G\in\mathcal G}\lvert G\rvert$. For an interval length $L$,
$$
T_i(L)=A\Bigl(1+\sum_{j\ne i}\Bigl(\frac{L}{2p_ip_j}+1\Bigr)\Bigr)
\qquad\text{(HCAP §2; }k=0\text{ allowed, empty sums }0\text{).}
$$
$G(X,Y)$: vertices $X$, distinct $x,x'$ adjacent iff $(x+x')/2\in Y$ is an
integer. Predecessor $X\subseteq[1,N]$. Pools:
$$
P=X\setminus U\ \text{(HCAP §2)},\qquad
P_G=P\cap G,\qquad
X\setminus(U\cup D)=\bigsqcup_{G\in\mathcal G}P_G
$$
(the last equality because the gaps partition $[1,N]\setminus D$).
Write $\theta=\lvert U\cup D\rvert$ for the whole cover size and
$\theta_U=\lvert U\rvert$. HCAP §2 is the case $F=U\cup D$; HCAP §3
($F^{\rm 2lvl}$) additionally has $U\subseteq F$, $D\subseteq F$; HCAP §7
assumes only $F\subseteq U\cup D$. The audit is exactly about the passage
from the first two regimes to the third.

*Self/non-self* (MULTIMODULUS §3.1, HCAP §2): for modulus $p_i$ and
$r\bmod 2p_i$, the $U_i$-partner class is the unique $r^*$ with
$r^*\equiv2a_i-r\ (p_i)$, $r^*\equiv r\ (2)$ (CRT, $p_i$ odd); $r$ is *self*
iff $r\equiv a_i\ (p_i)$, and self classes lie in $U_i\subseteq U$. Hence
every $x\in P$ is non-self for every $i$, and partners of non-self points
are non-self. $\operatorname{lcm}(2p_i,2p_j)=2p_ip_j$ for pairwise coprime
odd $p_i,p_j$; a joint class meets an interval of length $L$ in
$\le L/(2p_ip_j)+1$ points. Edge case $\Gamma=0$ ($D=[1,N]$): HCAP's
averaged statement divides by $\Gamma$ and is vacuous/undefined; the summed
bound in §2 remains meaningful (empty sum).

## 1. Audit of HCAP §§2–3, 7 (inference by inference)

### 1.1 The table

| ID | Location | Inference | Uses $\lvert U\rvert\le n$ / pool $\ge n$? | Status |
|---|---|---|---|---|
| I-0 | §0, pool paragraph: “$\lvert P\rvert\ge2n-\lvert F_{\rm AP}\rvert\ge n$, since $F_{\rm AP}\subseteq F$” | $\lvert P\rvert\ge n$ for $\lvert X\rvert\ge2n$ | **Yes**, via $F_{\rm AP}\subseteq F\Rightarrow\lvert F_{\rm AP}\rvert\le n$ | True for $F^{\rm 2lvl}$ as defined. **False** as a general cover claim, where the inclusion runs the other way ($F\subseteq U\cup D$). This is the source inequality later transplanted into §7. |
| I-1 | §2 Thm LG statement: hypothesis $\frac{\lvert P\rvert-\lvert D\rvert}{\Gamma}>A(\sum_iT_i(G_{\max})+1)$ | — (hypothesis in actual pool terms) | No | **Survives.** (Assume $\Gamma\ge1$.) |
| I-2 | §2 proof, pigeonhole: some gap $G^*$ has $\lvert P^*\rvert\ge(\lvert P\rvert-\lvert D\rvert)/\Gamma$ | $\sum_G\lvert P_G\rvert=\lvert P\rvert-\lvert P\cap D\rvert\ge\lvert P\rvert-\lvert D\rvert$ | No | **Survives.** Lossy form of the exact summed pool (§2); no size hypothesis. |
| I-3 | §2 proof: no $D$-edges inside a gap | Midpoints of points in an interval $G$ stay in $G$; $D\cap G=\emptyset$ | No | **Survives.** |
| I-4 | §2 proof: $P$-points non-self for all $i$; partners non-self | Self classes $\subseteq U_i$ (full AP classes) | No (set inclusion of classes, not sizes) | **Survives** for full AP classes in any overcover. |
| I-5 | §2 proof, heavy case: $\lvert H\rvert>T_i(G_{\max})\Rightarrow\alpha>A$ via joint-class caps $\le G_{\max}/(2p_ip_j)+1$ | Monotonicity $\lvert G^*\rvert\le G_{\max}$; degree $=T_i/A-1$ | No | **Survives.** $H=X\cap C_r\cap G^*$ may meet $U$ through other components; irrelevant. |
| I-6 | §2 proof, spread case: degree $\le\sum_iT_i(G_{\max})$, Turán | Partner-class occupancies $\le T_i$ by no-heavy | No | **Survives.** |
| I-7 | §2 remark (i): $\Gamma=1,D=\emptyset$ recovers Thm M | $\lvert P\rvert\ge\lvert X\rvert-\lvert U\rvert$ (MULTIMODULUS §3.1 hypothesis form) | No (pool-explicit form) | **Survives.** Thm M itself keeps $\lvert U\rvert$ explicit. |
| I-8 | §3: $\Gamma=b_c+1\le2N/A^{11}$, $G_{\max}\le4A^{11}$ for the fine-block $D$ | Slot arithmetic | No | **Survives.** |
| I-9 | §3: “Pool: $\lvert P\rvert\ge n\ge N/(8A^6)$” | I-0 with $F_{\rm AP}\subseteq F^{\rm 2lvl}$ | **Yes, legitimately here** (§3.1 quantifies $\lvert U\rvert/n\le1$) | **Survives for this family.** |
| I-10 | §3: $\lvert D\rvert/\lvert P\rvert\le16A^{-1/2}\le1/2$; $(\lvert P\rvert-\lvert D\rvert)/\Gamma\ge A^5/32$ | Inherits I-9 | Yes, via I-9 | **Survives for this family.** |
| I-11 | §3: $(\mathrm{LG})$ numerics $\sum_iT_i\le12A^{9/5}$; corollaries (HCap, no cheap $X$, any offsets, margin $A^{11/5}$) | I-1–I-10 | Via I-9 only | **Survive for $F^{\rm 2lvl}$.** |
| I-12 | §7 LG-extract: $\frac{n-\lvert D\rvert}{\Gamma}>A(\sum_iT_i(G_{\max})+1)$ as the required inequality | Replaces $\lvert P\rvert$ by $n$ | **Yes — without hypothesis** | **Fails for arbitrary overcover.** Needs $\lvert U\rvert\le n$ (§4, sharp). |
| I-13 | §7 parenthetical: “(then Thm LG gives $\alpha>A$ for every $\lvert X\rvert\ge2n$)” | Thm LG hypothesis from I-12 | Yes, via I-12 | **Fails as an implication from Thm LG** for arbitrary covers (§1.2). The $\alpha$-conclusion for a given $F$ may still hold via a *tighter* subcover; what breaks is the stated derivation. |
| I-14 | §7: “$F^{\rm 2lvl}$ satisfies LG-extract by construction (backbone $=$ original APs)” | That decomposition is tight: $U\subseteq F$, $D\subseteq F$, $F=U\cup D$ | I-9 legitimate | **Survives as an instance** (§3.1). |
| I-15 | §7: “LG-extract is strictly weaker than mixed $\star\star$” | Local thresholds $T_i(G_{\max})$ vs $B_i^{\rm mix}$; $D$ only via pool subtraction | Proof sketch uses I-12 | **Needs correction, then survives:** under the corrected summed statement (§4) every mixed $\star$ cover implies the summed LG inequality, and $F^{\rm 2lvl}$/MIX families separate the two notions. As written (via $(n-\lvert D\rvert)/\Gamma$) the argument is incomplete. |
| I-16 | §7 closing: “no reachable family violating LG-extract is known” | — | — | Survives for the *corrected* notion: neither $F^{\rm 2lvl}$ nor the MIXEXTRACT family violates it (tight splits work, §3). Existence for arbitrary reachable $F$ remains open (§4). |

Origin note: the flaw is local to HCAP §7's shorthand. The ancestor
statements keep the cover size explicit and are unaffected: MULTIMODULUS
Thm M (§3.1) uses $\lvert X\rvert-\lvert U\rvert$; MIXEXTRACT $\star$ (§1.2)
and its loss propagation (§6.1) use $(2n-\lvert U\rvert)/(r+1)$; ML3REACH
Thm M$^+$ (§2.1) defines $\rho_{\rm gap},\rho_{\rm crude}$ with denominator
$2n-\lvert U\rvert$ and assumes $\lvert U\rvert<2n$, and §2.2 applies it to
the MIXEXTRACT natural cover with $\lvert U\rvert=n$ exactly. HCAP §7
compressed $(2n-\lvert U\rvert)$-style pool bounds into $(n-\lvert D\rvert)$,
which is valid only in the tight regime of §0/§3.

### 1.2 Counterexample to the §7 inference (not to the $\alpha$-statement)

Fix $X_0=A^7$ and five distinct primes $p_1,\dots,p_5\in[X_0,2X_0]$
[Quoted PNT: many primes]. Let $F=\mathrm{AP}_{p_1}$ (residue $1$),
$n=\lvert F\rvert\in[N/(2X_0)-1,N/X_0+1]$,
$U=\bigcup_{i=1}^5\mathrm{AP}_{p_i}$, $D=\emptyset$. Then $F\subseteq U\cup D$,
$\Gamma=1$, and overlaps are $\le10(N/X_0^2+1)=o(n)$, while each
$\lvert\mathrm{AP}_{p_i}\rvert\ge N/(2X_0)-1$; hence
$\lvert U\rvert\ge5(N/(2X_0)-1)-o(n)\ge2n$ for large $N/X_0$.
The §7 left side is $(n-\lvert D\rvert)/\Gamma=n$, whereas the averaged
threshold satisfies
$$
A\Bigl(\sum_iT_i(N)+1\Bigr)\ \le\ 25A^2+A+10A^2N/X_0^2
\ =\ n\cdot O\!\bigl(A^2/X_0\bigr)=n\cdot O(A^{-5})<n
$$
for large $A$: the §7 inequality **holds** for this (wasteful) cover.
But choose $X\subseteq U$ with $\lvert X\rvert=2n$ (possible since
$\lvert U\rvert\ge2n$). Then $P=X\setminus U=\emptyset$, so the Thm LG
hypothesis $(\lvert P\rvert-\lvert D\rvert)/\Gamma=0>$ threshold is
**false**, and Thm LG yields nothing for this $X$. ∎ (inference fails)

Two honest delimitations. (i) This does not exhibit
$\alpha(G(X,F))\le A$: for this $F$ the *tight* subcover
$U'=\mathrm{AP}_{p_1}$, $D'=\emptyset$ gives pool $\ge n\gg A(1+A)=$RHS$'$,
so $\alpha>A$ still follows — from a different cover. The flaw is that
§7's parenthetical claims the conclusion from the *stated* inequality for
*the* decomposition at hand. (ii) The corrected summed bound (§2) applied
to the wasteful cover and this $X$ reads $0\le$RHS — true and useless;
applied to the tight subcover it gives the contradiction. Cover *choice*
(tightness), not the bound, is the issue. Numerics: `scripts/analytic_scaling_lg.py`,
§5.

### 1.3 What precisely survives in §§2–3

Thm LG as a pool-form statement (I-1–I-7); its application to $F^{\rm 2lvl}$
(I-8–I-11) including HCap, the “no cheap predecessor for this family”
corollary, irrelevance of AP-HIT2 offsets, and the $A^{11/5}$ margin;
the §4.3 (RP)-for-all-$m$ recheck and telescoping refutation (independent
of pool sizes — it uses $\prod p_i$ vs $N$ and $p_i\le(2A+1)^{t_R}$);
and the labelling of the global average-$D$-degree bound (ALIGN) as open
but not needed *for this family*. Nothing in §§4–6 of HCAP depends on the
§7 inference; §5's (ALIGN) discussion is about $F^{\rm 2lvl}$'s tight pool.

### 1.4 Reconciliation with OV-22 / the Round-6 obstruction

The INDEX OV-22 row (read, not modified) repeats the Round-6 verdict:
“open at ML3-reach-extract/HCap (off $\sqrt A$)”. Reconciliation:

- *For $F^{\rm 2lvl}$ specifically*, the Round-6 $\sqrt A$ obstruction (the
  average-$D$-degree inequality of ML3REACH §4.3) is **closed** by HCAP
  §2–§3. OV-22's “off by $\sqrt A$” is stale for this family.
- *For ML3-min in general*, OV-22 remains directionally right, with the
  obstruction **relocated**: not “prove HCap for $F^{\rm 2lvl}$” but
  “extract a *tight* LG decomposition (corrected §4) from (i)–(v)$+$(RP)
  for an arbitrary reachable $F_{t_R}$”, or find a reachable family with
  no such tight decomposition (which alone still would not give a cheap
  chain — see §2's necessary-only warning). The Round-6 ingredients
  ((RP), Thm M/M$^+$) survive intact; they never made the $n$-replacement.

## 2. Corrected summed local bound [Proved here]

**Theorem (SLG, necessary form).** *Let $p_1,\dots,p_k$ be pairwise coprime
odd integers, $U,D,\mathcal G,\Gamma,T_i$ as in §0, and $F\subseteq U\cup D$
any target. Let $X\subseteq[1,N]$ and budget $A\ge1$. If
$\alpha(G(X,F))\le A$, then*
$$
\bigl|X\setminus(U\cup D)\bigr|\ \le\
\sum_{G\in\mathcal G} A\Bigl(1+\sum_{i=1}^k T_i(\lvert G\rvert)\Bigr).
\tag{SLG}
$$
*No hypothesis on $\lvert U\rvert$, $\lvert D\rvert$, or $\lvert X\rvert$ is
used. The converse — pool $\le$ RHS $\Rightarrow$ $\alpha\le A$ — is
**not** claimed (see the warning after the proof).*

*Proof.* The left side is $\sum_G\lvert P_G\rvert$ with
$P_G=(X\setminus U)\cap G$ (§0). Fix a gap $G$; we show
$\lvert P_G\rvert\le A\bigl(1+\sum_iT_i(\lvert G\rvert)\bigr)$ assuming
$\alpha(G(X,F))\le A$. Inside $G$ there are no $D$-edges: midpoints of two
points of the interval $G$ lie in $G$, and $D\cap G=\emptyset$.

*No heavy class in $G$.* Suppose for some $i$ a non-self class
$H=X\cap C_r\cap G$ ($r\bmod 2p_i$) has $\lvert H\rvert>T_i(\lvert G\rvert)$.
Inside $H$: no $U_i$-edges (midpoints $\equiv r\not\equiv a_i\ (p_i)$);
no $D$-edges (above); $U_j$-neighbours ($j\ne i$) of $x\in H$ lie in one
joint class mod $\operatorname{lcm}(2p_i,2p_j)=2p_ip_j$ intersected with
$G$ (empty is allowed, only helping), at most
$\lvert G\rvert/(2p_ip_j)+1$ points. Hence
$\Delta(G[H])\le\sum_{j\ne i}\bigl(\lvert G\rvert/(2p_ip_j)+1\bigr)
=T_i(\lvert G\rvert)/A-1$ and Turán gives
$\alpha(G(X,F))\ge\alpha(G[H])\ge\lvert H\rvert/(T_i/A)>A$,
contradiction. (For $k=0$ there is no heavy case.) Thus every non-self
class mod $2p_i$ meets $G$ in $\le T_i(\lvert G\rvert)$ points of $X$, for
all $i$.

*Spread in $G$.* Let $x\in P_G$. Then $x$ is non-self for every $i$ (§0),
its $U_i$-partner class is non-self, so $U_i$-neighbours of $x$ inside
$P_G$ number $\le T_i(\lvert G\rvert)$; $D$-neighbours inside $P_G$: none.
Edges of $G(X,F)$ inside $P_G$ are edges via $F\subseteq U\cup D$, bounded
by the union bound $\Delta(G[P_G])\le\sum_iT_i(\lvert G\rvert)$
($k=0$: $P_G$ independent). Turán:
$A\ge\alpha(G(X,F))\ge\alpha(G[P_G])\ge
\lvert P_G\rvert/\bigl(\sum_iT_i(\lvert G\rvert)+1\bigr)$,
i.e. $\lvert P_G\rvert\le A\bigl(1+\sum_iT_i(\lvert G\rvert)\bigr)$.
Summing over $G\in\mathcal G$ gives (SLG). ∎

*Contrapositive (the usable direction).* If
$\lvert X\setminus(U\cup D)\rvert>$ RHS of (SLG) then
$\alpha(G(X,F))>A$. This is logically equivalent to (SLG); it is **not**
the converse. The converse would say a small pool certifies a cheap
predecessor; the proof only lower-bounds $\alpha$ (Turán), and small pool
is consistent with $\alpha>A$ (e.g. sparse $F\subseteq U\cup D$ with
$X\subseteq U\cup D$ has pool $0$ while $\alpha$ can exceed $A$ through
$X\cap(U\cup D)$ itself). Extraction must therefore *force* the
contrapositive inequality for every admissible $X$; failing to force it
for one cover constructs no cheap $X$.

*Relation to HCAP Thm LG.* SLG (contrapositive) is stronger than Thm LG:
Thm LG's hypothesis implies $\lvert P\setminus D\rvert\ge\lvert P\rvert-\lvert D\rvert
>\Gamma A(\sum_iT_i(G_{\max})+1)\ge$ RHS(SLG) by monotonicity of $T_i$ in
length, while SLG keeps the exact pool $\lvert X\setminus(U\cup D)\rvert$
and exact gap lengths. The §7 flaw was not in Thm LG but in feeding it
$\lvert P\rvert\ge n$ without tightness.

*Algebra (closed form).* For $k\ge1$ and $L=\lvert G\rvert$,
$T_i(L)=A\bigl(k+\frac L2\sum_{j\ne i}\frac1{p_ip_j}\bigr)$ since
$1+\sum_{j\ne i}1=k$; hence
$\sum_iT_i(L)=A\bigl(k^2+\frac L2\sum_{i\ne j}\frac1{p_ip_j}\bigr)$ and
$A\bigl(1+\sum_iT_i(L)\bigr)=A(1+Ak^2)+\frac{A^2L}2\sum_{i\ne j}\frac1{p_ip_j}$.
Summing over gaps with $\sum_G\lvert G\rvert=N-\lvert D\rvert$ (gaps
partition $[1,N]\setminus D$) and $\lvert\mathcal G\rvert=\Gamma$:
$$
\mathrm{RHS}=\;A\Gamma\bigl(1+Ak^2\bigr)\;+\;
\frac{A^2\,(N-\lvert D\rvert)}{2}\sum_{i\ne j}\frac1{p_ip_j},
\qquad
\sum_{i\ne j}\frac1{p_ip_j}=\Bigl(\sum_i\tfrac1{p_i}\Bigr)^{\!2}-\sum_i\tfrac1{p_i^2}.
\tag{2.1}
$$
This matches the brief's stated form with $\Gamma$ = number of gaps.
Checks: $k=0$ gives $A\Gamma$ (per-gap unit bound); $k=1$ gives
$A\Gamma(1+A)$ (pair sum empty). The identity is verified exactly in
`scripts/algebra_identity_check.py` (305 Fraction cases, §5); the
*theorem* additionally needs pairwise-coprime odd moduli for
$\operatorname{lcm}(2p_i,2p_j)=2p_ip_j$ and CRT partner classes — the
algebra alone would hold for arbitrary positive $p_i$.

## 3. Tests of the corrected bound

### 3.1 $F^{\rm 2lvl}$: tight backbone, overcover issue absent [Proved here from HCAP/ML3REACH bounds]

Decomposition: $U=F_{\rm AP}\subset F$, $D=$ fine blocks $\subset F$,
$F=U\cup D$ (HCAP §0; overlaps $U\cap D$ allowed and harmless).
Quantification from HCAP §0 parameters: $n_{\rm AP}=\lvert U\rvert\in[N/(8A^6),2N/A^6]$,
$n\in[N/(8A^6),3N/A^6]$, $\lvert D\rvert\le2NA^{-13/2}$. Hence exactly
$\lvert U\rvert/n\le1$ (set inclusion), and
$\lvert D\rvert/n_{\rm AP}\le16A^{-1/2}$ gives
$\lvert U\rvert/n\ge1/(1+16A^{-1/2})\ge1-16A^{-1/2}$ for large $A$:
$$
1-16A^{-1/2}\ \le\ \lvert U\rvert/n\ \le\ 1,
\qquad\text{i.e. deficit } \lvert F\setminus U\rvert/n=\Theta(A^{-1/2})\text{-scale.}
$$
Any $X$ with $\lvert X\rvert\ge2n$ has summed pool
$\lvert X\setminus(U\cup D)\rvert=\lvert X\setminus F\rvert\ge n$
(and HCAP pool $\lvert X\setminus U\rvert\ge n+\lvert D\setminus U\rvert\ge n$).
With $\Gamma\le2N/A^{11}$ (HCAP §3), $k\le2A^{2/5}$, $1+Ak^2\le5A^{9/5}$,
pair sum $\le(\sum1/p_i)^2\le A^{-12}$ (from $p_i\in[\lceil kA^6\rceil,2\lceil kA^6\rceil]$,
same $S_1$ range as MIXEXTRACT §3.1), (2.1) gives
$$
\mathrm{RHS}/n\ \le\ \underbrace{80A^{-11/5}}_{\text{term 1}}+\underbrace{4A^{-4}}_{\text{term 2}}\ \longrightarrow\ 0,
\qquad\text{pool/RHS}\ \gtrsim\ A^{11/5}/80.
$$
So (SLG) is violated by every $\lvert X\rvert\ge2n$, hence
$\alpha>A$: the corrected bound reproduces HCap with the same
$A^{11/5}$ margin exponent as HCAP §3's averaged computation. The
overcover issue is absent because $\theta=\lvert U\cup D\rvert=n$ exactly.
[Analytic scaling: margins $17.90,24.50,31.10$ dex at $\lambda=10^3,10^4,10^5$;
§5. The $\lambda=100$ row is crossover/infeasible for $S\asymp A^{11}>N$
and is not used.]

### 3.2 MIXEXTRACT family: tight split works; AP-only overcover is vacuous

Family (MIXEXTRACT §3.1): $k=\lceil A^{2/5}\rceil$ primes
$p_i\in[X_0,2X_0]$, $X_0=\lceil kA^6\rceil$, $F_{\rm AP}=\bigcup\mathrm{AP}_i$,
$b=\lfloor\sqrt NA^{-3}\rfloor$ blocks $I_t$ of length $L=\lceil A^2\rceil$
in slots of width $\Delta=\lfloor N/b\rfloor$ at middle-half offsets
(AP-HIT offsets are irrelevant below), $F=F_{\rm AP}\cup\bigcup_tI_t$,
$n\in[N/(8A^6),3N/A^6]$, $n_B=bL\le2\sqrt N/A$, $\sum1/p_i\in[1/(4A^6),1/A^6]$
(MIXEXTRACT §3.1–§3.2).

**(a) Tight natural split** $U=F_{\rm AP}\subset F$, $D=\bigcup_tI_t\subset F$,
$U\cup D=F$, $\theta=n$. Deficit:
$\lvert D\setminus U\rvert/n_{\rm AP}\le n_B/n_{\rm AP}\le16A^5/\sqrt N\to0$,
so $\lvert U\rvert/n\le1$ and $=1-o(1)$ (deficit superpolynomially small,
vs $A^{-1/2}$ for $F^{\rm 2lvl}$). Gaps of $D$: $\Gamma\le b+1\le2\sqrt N/A^3$
for large $N/A$ (exactly $b+1$ under the stated offsets). Pair sum
$\le A^{-12}$ as above. From (2.1):
$$
\mathrm{RHS}/n\ \le\ \underbrace{80A^{29/5}/\sqrt N}_{\text{term 1}\ \to0}
\;+\;\underbrace{4A^{-4}}_{\text{term 2}}\ \longrightarrow\ 0,
\qquad\text{pool}\ge n\ \text{ for }\lvert X\rvert\ge2n.
$$
**The corrected bound still contradicts $\alpha\le A$** (margin
$\approx A^4$ from term 2). This agrees with ML3REACH §2.2 (one-step
unreachability via crude mode); SLG gives an independent route and does
not use AP-HIT. [Analytic scaling: margins $35.40,47.40,59.40$ dex at
$\lambda=10^3,10^4,10^5$; $\lambda=100$ is crossover: term 1 dominates
($\sqrt N\ll A^{29/5}$ at that finite $\lambda$) with formal margin
$-15.14$ dex — labelled crossover, not used. §5.]

**(b) Why $\star$ fails here anyway.** The natural *mixed* cover
(MIXEXTRACT §4) has the same union $F$ ($\theta=n$, tight) but pays
$B_i^{\rm mix}$ interval terms $A\sum_j(\lvert J_j\rvert/p_i+1)$ with
$r=b$ and the $(r+1)$ divisor: $\rho_{\rm nat}\asymp\sqrt N/A^7\to\infty$.
SLG removes both costs (gap-local $T_i(\lvert G\rvert)$ instead of global
$B_i^{\rm mix}$; exact summed pool instead of largest-gap division).
So $\star$-failure $\not\Rightarrow$ LG-failure — the HCAP intuition,
now with a valid proof route (§4).

**(c) AP-only overcover.** If instead one insists $D=\emptyset$ and
$U\supseteq F$ by AP classes alone, then $\Gamma=1$ and $\theta=\lvert U\rvert$
is the wasteful part: examples with $\theta\ge2n$ exist (§1.2 pattern:
add AP classes of comparable size; to hit the random blocks, AP-HIT /
MIXEXTRACT §5-style arguments force $K$ or $S_1$ large, inflating (2.1)
further).
Min pool over $\lvert X\rvert\ge2n$ is $\max(0,2n-\theta)=0$ and (SLG)
reads $0\le$RHS for $X\subseteq U$: **vacuous**. The brief's phrase
“natural AP cover (overcover by design)” is therefore ambiguous between
(a) (tight AP part + block residual — the cover actually used in
HCAP §2/R6 §2.2, non-vacuous) and (c) (AP-only overcover — vacuous).
The taxonomy (a)/(b)/(c) above is the audit's resolution: static
(i)–(v) extraction fails in sense (b)/(c); the tight LG split (a) exists
for this family by construction and proves one-step unreachability;
whether a tight LG split can be extracted for *arbitrary* reachable
$F_{t_R}$ is the remaining open step (§4). Nothing here resurrects the
MIXEXTRACT family as a cheap predecessor: R6 §2.2 already excludes it,
and (a) re-excludes it.

### 3.3 Wasteful-cover illustration (quantified)

§1.2's five-AP cover: $(n-\lvert D\rvert)/\Gamma=n$ exceeds the averaged
threshold by factor $\asymp X_0/A^2=A^5$ ($X_0=A^7$), yet min pool $=0$.
Summed RHS for that cover is $\asymp nA^{-5}$ (exponent-level) — small in
absolute terms, but the pool that matters for the adversarial $X\subseteq U$
is $0$, so (SLG) cannot contradict $\alpha\le A$ for that $X$. The tight
subcover $U'=\mathrm{AP}_{p_1}$ ($k=1$, $D'=\emptyset$, RHS$'=A(1+A)$)
restores pool $\ge n\gg$RHS$'$ for all $\lvert X\rvert\ge2n$ in the large
regime ($N\gg AX_0$). [Analytic: threshold$/n$ $=-5\log_{10}A$ dex,
i.e. $-45,-60,-75$ dex at $\lambda=10^3,10^4,10^5$; §5.]

## 4. Weakest sufficient cover condition; corrected LG-extract

**Proposition (sharp pool restoration) [Proved here].** *Assume $2n\le N$
(holds in window (iii); $F^{\rm 2lvl}$/MIX families have $n\ll N$). For any
cover sets $U,D$ and $\lvert X\rvert\ge2n$:*
$$
\lvert X\setminus U\rvert\ge2n-\theta_U,\qquad
\bigl|X\setminus(U\cup D)\bigr|\ge2n-\theta,
$$
*and both bounds are sharp as functions of size alone:
$\min_{\lvert X\rvert=2n}\lvert X\setminus U\rvert=\max(0,2n-\theta_U)$
(attained by $X\supseteq U$ if $\theta_U\le2n$, $X\subseteq U$ if
$\theta_U\ge2n$), similarly for $\theta$. Consequently:*

- *(exact averaged inference) $\lvert X\setminus U\rvert\ge n$ for **all**
  $\lvert X\rvert\ge2n$ $\iff$ $\theta_U=\lvert U\rvert\le n$. This is the
  weakest cover-size-only hypothesis restoring HCAP §7's
  $(n-\lvert D\rvert)/\Gamma$ left side verbatim. Equivalently
  $\lvert U\setminus F\rvert\le\lvert F\setminus U\rvert$ (overcover outside
  $F$ compensated by residual mass inside $F$).*
- *(approximate) $\theta_U\le(1+\varepsilon)n$, $0\le\varepsilon\le1$,
  gives $\lvert P\rvert\ge(1-\varepsilon)n$; averaged LG then applies iff
  $\bigl((1-\varepsilon)n-\lvert D\rvert\bigr)/\Gamma>A(\sum_iT_i(G_{\max})+1)$,
  i.e. iff $\varepsilon<1-\bigl(\lvert D\rvert+\Gamma A(\sum_iT_i+1)\bigr)/n$
  (when the threshold is $<n$). A margin form: if
  $(n-\lvert D\rvert)-\Gamma A(\sum_iT_i+1)>\varepsilon n$ the conclusion
  survives $\varepsilon$-overcover. For $F^{\rm 2lvl}$ the margin is
  $\asymp n(1-A^{-11/5})$, so even $\varepsilon$ close to $1$ would survive
  *with the corrected left side* $((1-\varepsilon)n-\lvert D\rvert)/\Gamma$ —
  but not with the uncorrected $(n-\lvert D\rvert)/\Gamma$ inference.*
- *(summed, weakest for contradiction) $\theta<2n-\mathrm{RHS(SLG)}$ is
  sufficient (and size-sharp) for $\alpha>A$ for all $\lvert X\rvert\ge2n$
  via (SLG)'s contrapositive; $\theta\le n$ is the special case restoring
  pool $\ge n$. Note $\theta\le(1+\varepsilon)n$ with
  $\varepsilon<1-\mathrm{RHS}/n$ already suffices here — strictly weaker
  than $\theta_U\le n$ when RHS $\ll n$.*
- *(fixed-$X$ weakest) For a *specific* predecessor,
  $\lvert X\setminus U\rvert\ge n\iff\lvert X\cap U\rvert\le\lvert X\rvert-n$;
  universally over all $X$ this collapses to $\theta_U\le n$ by the
  adversarial choices above. Chain-history intersection control for the
  actual $X=F_{t_R-1}$ could therefore substitute for size tightness —
  that is a Track-C input, not a static cover property.*

*Proof.* $\lvert X\setminus U\rvert=\lvert X\rvert-\lvert X\cap U\rvert
\ge\lvert X\rvert-\theta_U\ge2n-\theta_U$; sharpness by the displayed
choices (feasible since $U\subseteq[1,N]$ and $2n\le N$). Same with
$U\cup D$. The equivalences follow. ∎

**Corrected LG-extract statements** (replacing HCAP §7). Either of:

> **(Corr-A, averaged, tight)** $\exists D_0,N_0$: every $F$ satisfying
> (i)–(v)$+$(RP) admits $F\subseteq U\cup D$ ($U$ as in §0) with
> $\lvert U\rvert\le n$, $\Gamma\ge1$, and
> $\frac{n-\lvert D\rvert}{\Gamma}>A\bigl(\sum_iT_i(G_{\max})+1\bigr)$.
> [Then $\lvert P\rvert\ge n$ legitimately, Thm LG applies.]

> **(Corr-S, summed, sharp size form)** $\exists D_0,N_0$: every such $F$
> admits $F\subseteq U\cup D$ with
> $2n-\lvert U\cup D\rvert>\sum_GA\bigl(1+\sum_iT_i(\lvert G\rvert)\bigr)$
> (closed form (2.1)). [Then (SLG) contrapositive gives $\alpha>A$ for
> every $\lvert X\rvert\ge2n$. No separate $\lvert U\rvert$ hypothesis.]

(Corr-A) $\Rightarrow$ (Corr-S): $\theta\le\lvert U\rvert+\lvert D\rvert\le n+\lvert D\rvert$
and the averaged inequality force $\lvert D\rvert<n$, so
$2n-\theta\ge n-\lvert D\rvert>\Gamma A(\sum_iT_i(G_{\max})+1)\ge$ RHS by
monotonicity. Mixed $\star$ $\Rightarrow$ (Corr-S): for a $\star$ cover
with intervals $J_1,\dots,J_r$ ($D=\bigcup J_j$), gaps
$\Gamma\le r+1$, $T_i(G_{\max})\le B_i^*\le B_i^{\rm mix}$ ($G_{\max}\le N$,
interval terms $\ge0$), and $2n-\theta=2n-\lvert U_{\rm mix}\rvert$; $\star$
is exactly $2n-\lvert U_{\rm mix}\rvert>(r+1)A(\sum_iB_i^{\rm mix}+1)\ge$ RHS.
Separation: $F^{\rm 2lvl}$ and the MIXEXTRACT family satisfy (Corr-A/S)
by their tight constructions (§3) while failing $\star\star$/$\star$
(ML3REACH §3.4 outline; MIXEXTRACT §5). Hence corrected LG-extract *is*
strictly weaker than mixed $\star$-extraction, as HCAP §7 intuited — but
via (Corr-S), not via the flawed $(n-\lvert D\rvert)/\Gamma$ step.
(Corr-S) for arbitrary reachable $F_{t_R}$ remains **open**; neither
family above violates it.

Sufficient tightness packages in practice: (T-exact) $U\subseteq F$,
$D\subseteq F$ (then $\theta\le n$; $F^{\rm 2lvl}$, MIX split);
(T-size) $\lvert U\rvert\le n$ resp. $\theta\le n$ (compensated overcover);
(T-slack) $\theta<2n-$RHS (summed only). Averaged form additionally needs
$\Gamma\ge1$ (i.e. $D\ne[1,N]$).

## 5. Numerics [labelled; supporting evidence only]

Scripts in `scripts/` (Python 3.11.9, NumPy 2.4.6 available, seed 20261215;
none of the three scripts needs NumPy). Proofs are §§1–4; JSON is
supporting.

- `scripts/algebra_identity_check.py` $\to$ `results/algebra_identity.json`
  **[Numerical-exact]**: identity (2.1) checked with `Fraction` on 305
  cases ($k=0..4$, $D$ empty/full/random, $A\in\{1,2,3,4,7,10\}$):
  **0 violations**.
- `scripts/toy_gap_bound_check.py` $\to$ `results/toy_gap_bound.json`
  **[Toy]**: Regime 1 (400 trials, $N\le18$, moduli $3,5$, exact $\alpha$
  by branch-and-bound, free $A_{\rm cap}\in\{2,3\}$): 10 trials with
  $\alpha\le A_{\rm cap}$, **0 violations** of (SLG); pool$>$RHS never
  occurs at this toy scale (RHS large), so Regime 1 does not test the
  contrapositive. Regime 2 ($N=3000$, moduli $101,103$, $D$ two length-100
  intervals, gaps $999,900,901$, $A_{\rm cap}=10$, RHS $=13075690/10403\approx1257$):
  10/10 trials have pool $2000>$ RHS and a *verified greedy* independent
  set of size $393$–$436>A_{\rm cap}$ ($\alpha_{\rm lb}$, rigorous lower
  bound), consistent with both (SLG) contrapositive and reality.
- `scripts/analytic_scaling_lg.py` $\to$ `results/analytic_scaling_lg.json`
  **[Analytic scaling]**: $\log_{10}(\text{pool lb}/\text{RHS ub})$ margins
  with constants as in §3 ($C=1$, $A=\lambda^3$, $N=e^\lambda/2$):

  | $\lambda$ | $F^{\rm 2lvl}$ margin (dex) | MIX tight margin (dex) | wasteful thr/$n$ (dex) |
  |---|---|---|---|
  | $10^2$ | 11.30 (crossover: $A^{11}>N$, $\Gamma$ bound $<1$) | $-15.14$ (crossover) | $-30$ (crossover: $n$ tiny) |
  | $10^3$ | 17.90 | 35.40 | $-45$ |
  | $10^4$ | 24.50 | 47.40 | $-60$ |
  | $10^5$ | 31.10 | 59.40 | $-75$ |

  Margins $\approx\frac{11}5\log_{10}A-O(1)$ ($F^{\rm 2lvl}$) and
  $\approx4\log_{10}A-O(1)$ (MIX tight, term 2) as derived in §3.

## 6. Verdict

> **HCAP Thm LG (§2) and HCap for $F^{\rm 2lvl}$ (§3) SURVIVE** — the
> local-gap proof is pool-explicit and its application uses a backbone
> inside $F$ ($\lvert U\rvert/n\le1$, deficit $\le16A^{-1/2}$).
> **HCAP §7 LG-extract as stated DOES NOT SURVIVE:** $(n-\lvert D\rvert)/\Gamma$
> silently assumes $\lvert P\rvert\ge n$, i.e. $\lvert U\rvert\le n$, for an
> arbitrary overcover $F\subseteq U\cup D$; §1.2 refutes that inference
> (conclusion for specific $F$ may still hold via tighter subcovers).
> **Corrected summed bound (SLG) is PROVED** as a necessary condition for
> $\alpha\le A$ for every cover, with closed form (2.1); its contrapositive
> is the valid route to $\alpha>A$. It is non-vacuous for both tight
> families ($F^{\rm 2lvl}$ margin $A^{11/5}$; MIXEXTRACT tight split margin
> $\approx A^4$) and vacuous for AP-only overcovers — exactly the
> tightness distinction. **Weakest restoring hypothesis:** $\lvert U\rvert\le n$
> for the exact averaged inference (sharp); $\theta<2n-$RHS for the summed
> contradiction. **ML3-min remains OPEN** at corrected LG-extract
> (Corr-A/Corr-S, §4) for arbitrary reachable $F_{t_R}$; OV-22's Round-6
> “off by $\sqrt A$” obstruction is closed for $F^{\rm 2lvl}$ and relocated
> to this extraction step. Suggested INDEX replacement (not applied):
> `OV-22 | ML3 reachability | ML3-min via chain history? | Thm LG+HCap(F^2lvl) survive (tight backbone); HCAP S7 (n-|D|)/Gamma inference fails for overcover; corrected summed bound SLG proved (necessary only); MIX tight split non-vacuous, AP-only overcover vacuous; open at corrected LG-extract | round8-reachability/lg-extract/LG-AUDIT.md | Corr-S extraction from (RP)+(i)-(v) or reachable family with no tight LG split (Track C)`.

## Appendix: evidence and reproduction

- This file: `LG-AUDIT.md`.
- Scripts: `scripts/algebra_identity_check.py` (exact (2.1) identity),
  `scripts/toy_gap_bound_check.py` (exact-$\alpha$ small trials + large-gap
  greedy $\alpha_{\rm lb}$ regime), `scripts/analytic_scaling_lg.py`
  (log$_{10}$ margins: $F^{\rm 2lvl}$, MIX tight, wasteful overcover).
- Results: `results/algebra_identity.json`, `results/toy_gap_bound.json`,
  `results/analytic_scaling_lg.json` (deterministic regenerable outputs).
- Record: `records/2026-12-15-round8-lg-extract-01.md`.
- Reproduce (from this folder): `python scripts/algebra_identity_check.py`;
  `python scripts/toy_gap_bound_check.py`;
  `python scripts/analytic_scaling_lg.py` (each seconds).
  Versions: Python 3.11.9. Seed 20261215 where random.
- Retention: this note is the unique proof record for §§1–4, §6;
  scripts/JSON are labelled supporting evidence (§5).
