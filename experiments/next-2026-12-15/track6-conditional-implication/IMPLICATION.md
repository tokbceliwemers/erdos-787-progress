# Track 6 — Exact conditional implication of capacity retention (R) for $g(n)$

**ID:** `2026-12-15-track6-conditional-implication-01` · **Track:** `experiments/next-2026-12-15/track6-conditional-implication/`
**Method:** paper mathematics + light Python constant checks (`scripts/check_constants.py`, `results/results.json`). **No Lean was run; no Lean claim is made.** Frozen 1/13 releases untouched.
**Sources read first:** repo `AGENTS.md`, `CURRENT_STATUS.md`; `experiments/overnight-2026-12-15/STATUS.md` + `RETENTION-NOTES.md`; `phase2-capacity/CAPACITY.md` (W1–W3); `phase4-fourier/FOURIER.md` (low-$D$ conditional retention); `experiments/audit/STATUS.md` §H (record-drop first-exit, AUD-08 restricted class); `experiments/construction/STATUS.md` §1 (chain model). Labels: **[Proved here]** = complete argument below; **[Quoted]** = proved in a cited sibling file, not re-proved; **[Conditional]** = under the named hypothesis in the statement; **[False as stated]** = with counterexample; **[Numerical]** = `results/results.json`.

---

## 0. Executive verdict

> **Restricted implication: COMPLETE.** Retention (R) for halving chains implies $T=O(\log A)=O(\log\log N)$ cheap halving steps. Proof §3 (W2 ceiling; Phase-2 W2 is proved on paper).
>
> **Unrestricted implication for $g(n)$: BLOCKED at exact reduction step E3** — the extraction of a halving *midpoint chain with uniform budget $A$* from an arbitrary/tower chain. The record-drop subsequence is in general **not a midpoint chain** (explicit counterexample §5.1) and the grouped macro-step cost $\alpha_{\text{macro}}$ is **not** bounded by the uniform budget (taper counterexample §5.2: $\alpha_{\text{macro}}\ge N/4$ while every single step has $\alpha_i\le2$). Retention therefore gives, by itself, **no improvement** to the unrestricted bound beyond forward-input + greedy telescoping.
>
> **What would follow if E3 were repaired** (named hypothesis EXT, §6): (i) under stated-budget (R) with $A=C_R\lambda^3$: $g(n)\ge c(\log n)^3$, i.e. exponent $1+\theta$ with $\theta=2$ (§6, Thm C1); (ii) under the stronger any-budget retention (budget $A=k$): $g(n)\ge\exp(c\sqrt{\log n})$ with safe $c=1/3$ for large $n$ (Thm C2). Both are conditional on EXT, which §5 refutes as stated; Thm C2 additionally needs any-budget (R), stronger than anything proved in Phase 4 (low-$D$, dense-hull, $A=C\lambda^3$ only).
>
> **(R) only for $F_0=[N]$:** no unrestricted improvement at all (§7). The tower starting layer is a dyadic-bin subset of an arbitrary host, not an interval; order-compression does not preserve midpoints. Interval-host bounds improve conditionally, but $g(n)=\min_A M(A)$ is not lower-bounded by one host.

| Route | Hypotheses | Bound | Status |
|---|---|---|---|
| Restricted halving $T$ | (R$_\lambda$) | $T\le t_R=O(\log\log N)$ | **Complete** (§3) |
| Baseline | FWD + greedy | $g(n)\ge c(\log n)^{1/3}/(\log\log n)^{1/3}$ | Proved mod FWD (§4); weaker than frozen $1{+}1/13$ |
| (R$_\lambda$) + EXT | EXT (**false** in general) | $g(n)\ge c(\log n)^3$, $\theta=2$ | Conditional, blocked at EXT (§6) |
| (R$_{\text{any}}$) + EXT | stronger (R) + EXT (**false**) | $g(n)\ge\exp(c\sqrt{\log n})$, $c=1/3$ safe | Conditional, blocked (§6) |
| (R) only $F_0=[N]$ | — | unrestricted: baseline only | Negative result (§7) |
| Density-iteration step replacement | bridge lemma | would give $\theta=1/11$ numerology | Blocked at bridge (§8) |

---

## 1. Models and named inputs

### 1.1 Hosts, $M(A)$, $g(n)$ [Quoted: CURRENT_STATUS V0; audit §A]

For a finite host $\mathcal A$ (reals or integers), $M(\mathcal A)$ is the maximum size of $B\subseteq\mathcal A$ with $x+y\notin\mathcal A$ for all **distinct** $x,y\in B$ ($2x\in\mathcal A$ allowed). $g(n)=\min_{|\mathcal A|=n}M(\mathcal A)$ (same for real/integer hosts). Logs $\log$ are natural unless $\log_2$ written; $\lambda=\log(2N)$ for a chain starting size $N$.

### 1.2 Midpoint chains [Quoted: construction STATUS §1; audit §A]

For finite $X,Y$: $G(X,Y)$ has vertex set $X$, edge $x\sim x'$ ($x\ne x'$) iff $(x+x')/2\in Y$; $a(X,Y)=\alpha(G(X,Y))$ (largest independent set). A chain is $F_0,\dots,F_{L-1}$ finite nonempty, $F_L=\varnothing$, each $F_{i+1}$ a subset of the distinct-pair midpoints $\mathrm{Mid}(F_i)$ of $F_i$. $n_i=|F_i|$, $a_i=a(F_i,F_{i+1})$, $K=\sum_{i<L}a_i$. **Terminal cost is compulsory:** $a_{L-1}=n_{L-1}$ since $G(F_{L-1},\varnothing)$ has no edges. Reverse input (chain $\to$ host) is exact, $M=K$ [Quoted audit §A]; this track uses the forward direction below.

### 1.3 Capacity $W$ and W1–W3 [Quoted: Phase 2 CAPACITY.md, proved on paper there]

Ambient group torsion-free abelian ($\mathbb Z,\mathbb R,\dots$), midpoint convention. $E(p)=\sum_s(p*p)(s)^2$ (ordered pairs), $W(F)=1/\min_pE(p)$ over probabilities $p$ on $F$.

- **W1:** if $\alpha(G(X,Y))\le A$ then $\sum_xp(x)^2+\sum_{y\in Y}(p*p)(2y)\ge1/A$ for every $p$ on $X$ (constant exactly $1/A$).
- **W2:** then $W(X)\le A^2(1+\sqrt{|Y|})^2\le4A^2|Y|$ ($Y\ne\varnothing$; the $4A^2|Y|$ form is **false for $Y=\varnothing$**); unconditionally $|X|\le W(X)\le|X+X|$.
- **W3:** at a minimiser $p^*$, $\psi=(p*p*\tilde p)/E(p^*)$ satisfies $\psi\ge1$ on $F$, $\psi=1$ on $\mathrm{supp}\,p^*$, $\psi\ge0$, $\sum_{\text{ambient}}\psi=W(F)$ (sum over $F$ alone can be $\ll W$ — Correction C2).

Only **W2** is used in the implication §3. W1/W3 are used inside Phase 4's conditional proof of (R) in the low-$D$ case, not in the reduction.

### 1.4 Retention hypotheses — three distinct strengths

The implication depends critically on which (R) is assumed. We separate them; conflating them is the main source of false "$\exp(c\sqrt{\log n})$ follows" claims.

- **(R$_\lambda$) — stated retention (RETENTION-NOTES).** Fix absolute $C_R>0$. For **every** chain prefix (any $F_0$) with $N=|F_0|$, $\lambda=\log(2N)$, $A=C_R\lambda^3$, ratios $n_i/4\le n_{i+1}\le n_i/2$ and $a_i\le A$ for all $i<t_R:=\lceil4\log_2(2A)\rceil$: $\;W(F_{t_R})>N/(8A^2)$.
  No interval/dense-hull/$F_0=[N]$ hypothesis is in the *statement*. (Phase 4 proves (R$_\lambda$) only conditionally: low minimiser dimension $D^*\le D_0$, dense hull $\log g_0=O(\log\lambda)$, plus a quoted general-measure Chang bound — FOURIER.md §5. Sparse/intermediate-$D^*$ cases are open there.)
- **(R$_{\text{any}}$) — any-budget retention.** Same with arbitrary budget $A\ge1$ in place of $C_R\lambda^3$: $W(F_{t_R(A)})>N/(8A^2)$ at $t_R(A)=\lceil4\log_2(2A)\rceil$ for halving chains with $a_i\le A$. Flexible form $W\ge N/A^{C_0}$ at $t=C_1\log_2A$, $C_1>C_0+2$, is equivalent up to constants (RETENTION-NOTES). **Not** proved in any regime in the read sources except as the $A=C_R\lambda^3$ case above.
- **(R$_{[N]}$) — interval only.** (R$_\lambda$) only for $F_0=[N]$ (hence, by affine dilation invariance of $\alpha$ and $W$, for APs $a+s[N]$ — dilation $x\mapsto sx+t$ preserves midpoints, $\alpha$, $W$ [Proved here, trivial]).

### 1.5 Forward input FWD (host $\to$ tower chain) [Quoted: audit §A]

**FWD.** Let $\mathcal A$ be a positive-integer host, $n=|\mathcal A|$, $k=M(\mathcal A)\ge2$. Then a dyadic bin $F_0\subseteq\mathcal A$ with $N_0:=|F_0|\ge n/k^3$ carries a tower chain with $a_i\le k$ for every tower step, at most $k^3$ visited bins/steps, and total $K\le k^4$ in the audit's accounting (including the terminal-bin step as counted there). Sign/rational reduction first: some sign part has $n'\ge(n-1)/2$ and $M\le k$ for the part [Quoted audit §A]; the factor $2$ is absorbed in $\log n$ below.

*Flag (terminal convention).* Audit §A asserts $K\le k^4$; the luna files behind it were not in this track's read set. Theorems below use FWD **including** a terminal cost $\le k$ (last tower layer size $\le k$ in that accounting). If the terminal bin step were excluded, telescoping (§4) loses the $\log(1+n_L)$ control and every bound below weakens to the trivial $n_L\le N_0$ — i.e. collapses. This is gap G8 (§9), not a refutation of FWD.

---

## 2. Greedy domination and record telescoping [Proved here]

**Lemma G (greedy).** For any step $F_i\to F_{i+1}$: $n_i\le a_i(n_{i+1}+1)$, i.e. $(1+n_i)/(1+n_{i+1})\le1+a_i$ when $a_i\ge1$ (true if $F_i\ne\varnothing$).
*Proof.* $\Delta(G_i)\le n_{i+1}$: for fixed $x$ and midpoint $z\in F_{i+1}$, the partner $2z-x$ is unique. A maximal independent set $U$, $|U|\le a_i$, dominates $F_i$ by closed neighbourhoods, each of size $\le\Delta+1\le n_{i+1}+1$. ∎

**Record drops.** $s_i=\min_{j\le i}n_j$. Only steps with $n_{i+1}<s_i$ (record steps) decrease $s$. Telescoping Lemma G over record steps only:
$$\log(1+N_0)\le\sum_{\text{record }i}\log(1+a_i)+\log(1+n_L) \tag{$\star$}$$
with $n_L=0$ for a completed chain, and $\log(1+n_L)\le\log(1+k)$ for a FWD tower segment under the terminal convention above. Non-record steps (including expansions $n_{i+1}>n_i$) contribute $0$ to the left side but $\ge1$ each to $K$ — they never help a chain minimise $K$ for given $N_0$, but they **do** break halving hypotheses for prefixes (§5).

---

## 3. Restricted theorem: (R) $\Rightarrow$ $T=O(\log\log N)$ [Conditional on (R$_\lambda$); proof complete]

**Theorem R.** Assume (R$_\lambda$) (any $F_0$ as quantified there). Let a chain satisfy ratios in $[1/4,1/2]$ and $a_i\le A=C_R\lambda^3$ on its initial segment. Then the number $T$ of cheap halving transitions (steps with $F_{i+1}\ne\varnothing$ and ratio in $[1/4,1/2]$) satisfies $T\le t_R=\lceil4\log_2(2A)\rceil=4\log_2(2C_R)+12\log_2\lambda+O(1)=O(\log\log N)$.

*Proof.* Suppose $T\ge t_R+1$: layers $F_0,\dots,F_{t_R},F_{t_R+1}$ exist with $F_{t_R+1}\ne\varnothing$, ratios $\le1/2$ for $i\le t_R$, $a_{t_R}\le A$. By W2 (Phase 2, $Y=F_{t_R+1}\ne\varnothing$):
$$W(F_{t_R})\le4A^2n_{t_R+1}\le4A^2\cdot N/2^{t_R+1}\le N/(8A^2),$$
since $2^{t_R+1}\ge2(2A)^4=32A^4$ [Checked computation, RESULTS `ceiling`]. This contradicts (R$_\lambda$) $W(F_{t_R})>N/(8A^2)$. If instead the $(t_R{+}1)$-th transition is terminal ($F_{t_R+1}=\varnothing$, $a_{t_R}=n_{t_R}\le A$), it is not a halving transition, so $T=t_R$ still. ∎

**Hypotheses actually used.** (i) W2 with $Y\ne\varnothing$; (ii) ratios $\le1/2$ (upper bound only) for the ceiling; (iii) $a_{t_R}\le A$ for the step *at* $t_R$; (iv) the prefix up to $t_R$ satisfies (R$_\lambda$)'s hypotheses (ratios in $[1/4,1/2]$, uniform $a_i\le A$) so (R) applies at $F_{t_R}$. Ratio lower bound $\ge1/4$ is used in Phase 4's *proof* of (R) ($n_t\ge N/4^t$ controls $MP_2$), not in this implication. $F_0$ arbitrary is fine for the implication; dense-hull/low-$D$ are hypotheses for proving (R), not for using it. Uniformity of $a_i\le A$ on the whole prefix is essential — see G4.

*Remark (completed halving chains).* A completed chain cannot have all transitions halving (terminal ratio $0$). Under (R$_\lambda$) a completed chain with every non-terminal step cheap-halving has $n_{t_R}\ge N/4^{t_R}$ and terminal $n_{t_R}=a_{t_R}$ if it ends there, forcing $N\le A4^{t_R}$, i.e. $\lambda\le140$ ($C_R=1$), $165$ ($C_R=10$), $217$ ($C_R=1400$) [Numerical, RESULTS `terminal_empty_max_lambda`]. So for large $N$ no such completed chain exists — consistent with random thinning being an initial segment only (audit §F).

---

## 4. Baseline unrestricted bound from FWD + greedy (no retention)

**Theorem B.** Modulo FWD, $g(n)\ge c\,(\log n)^{1/3}/(\log\log n)^{1/3}$ for large $n$ (some absolute $c>0$).

*Proof.* Tower record steps $\le k^3$ in number, each $\log(1+a_i)\le\log(1+k)$; ($\star$) with terminal $\le\log(1+k)$: $\log(1+N_0)\le(k^3+1)\log(1+k)$. With $\log n\le\log(2N_0)+3\log k$ (from $N_0\ge n/k^3$, sign loss), $\log n=O(k^3\log k)$, invert. ∎

This is **weaker than the frozen** $c(\log n)^{14/13}/(\log\log n)^{22/13}$ (CURRENT_STATUS V1) and is recorded only as the baseline that retention must beat. Inversions in RESULTS (`inversions`, `k_baseline`): e.g. $\log n=10^6\Rightarrow k_{\min}\approx62.2$, ratio $k/(\log n)^{1/3}\approx0.62$.

---

## 5. The extraction attempt and where it breaks (step E3)

To apply Theorem R to a tower/arbitrary chain one must extract halving blocks. Group consecutive layers by **first record-half times**: $G_0=F_0$, $G_{j+1}=F_{i}$ for the first index $i$ after $G_j$ with $n_i\le n_{G_j}/2$ (record sense against $s$). Size grouping (E1) and cumulative ratio $\le1/2$ (E2) are unproblematic. The needed lemma is:

> **(EXT$_B$)** The grouped layers form a midpoint chain ($G_{j+1}\subseteq\mathrm{Mid}(G_j)$), with block ratios in $[1/4,1/2]$ (except possibly terminal), macro costs $\alpha(G_j,G_{j+1})\le B$ whenever the block's single steps have $a_i\le B$, so Theorem R with budget $B$ bounds the number of blocks.

**E3 is false as stated, in both conjuncts.** (EXT$_{\Sigma}$, with macro cost $\le\sum_{\text{block}}a_i$, does not rescue the reduction: the retention budget becomes $\sum a_i$, not $B$.)

### 5.1 Subsequence is not a chain [False as stated; Counterexample checked by script]

Take $F_0=\{0,2,3,7\}$, $F_1=\{1,5\}$, $F_2=\{3\}$. This is a genuine chain: $1=(0{+}2)/2$, $5=(3{+}7)/2\in\mathrm{Mid}(F_0)$; $3=(1{+}5)/2\in\mathrm{Mid}(F_1)$. But $\mathrm{Mid}(F_0)=\{1,\tfrac32,\tfrac52,\tfrac72,\tfrac92,5\}\not\ni3$ [Numerical exact, RESULTS `macro_counterexample`]. A 2-step midpoint is an average of **four** points, $(a{+}b{+}c{+}d)/4$, not in general a pair midpoint. Hence skipping layers destroys the chain property that Theorem R/W2 require. Any "record-drop subsequence" argument must work with the original consecutive steps (as audit §D does for bound (5)), not with a subsequence chain.

### 5.2 Macro cost is not $\le B$: taper chain [False as stated]

**Taper chain (realisable).** $F_i=[2i,N-2i]\cap\mathbb Z$ (integers), $F_{i+1}=[2i{+}2,N-2i{-}2]$. Each $F_{i+1}$ point $m$ is the midpoint of $m{-}1,m{+}1\in F_i$, so genuine. Ratios $n_{i+1}/n_i=1-2/n_i\to1$ (**not halving**). Single-step cost $\alpha_i=2$ for all $i$ [Proved here: any 3 points contain two of the same parity, whose integer midpoint lies strictly between them, hence in $[1,m{-}1]=F_{i+1}$-range — an edge; $\{x,x{+}1\}$ is independent since its midpoint is half-integral. Exact brute force $m\le12$ agrees, RESULTS `taper_alpha_exact`]. Length $T\approx N/2$, total $K\approx N$: a completed cheap **non-halving** chain exists with $T\gg\log\log N$. This alone refutes any "total steps $O(\log\log N)$ for arbitrary chains" claim and any cumulative-drop form of retention: at the time $s_t\approx N/A^{C_0+2}$ the layer is an interval with $W=\Theta(s_t)\ll N/A^{C_0}$.

**Macro cost.** Group taper steps until size halves ($m\approx N/8$ steps, $F_{i+m}=[2m,N{-}2m]$ relabelled). The left slab $[0,2m)$ is macro-independent: pair midpoints stay $<2m$, outside the target [Proved here; script check RESULTS `taper_macro_slab`]. Hence $\alpha_{\text{macro}}\ge2m\approx N/4$, while $\max_{\text{block}}a_i=2$ and $\sum_{\text{block}}a_i\approx N/4$. So $\alpha_{\text{macro}}/\max a_i\to\infty$: **(EXT$_B$) fails with $B=2$**, and charging $\sum a_i$ (which holds with equality here) gives retention budget $\approx N/4$, $t_R\approx\log N$ — no gain over greedy.

### 5.3 Separator steps reset the retention clock

Between halving runs, a single non-halving step resets the prefix to which (R) applies (retention is anchored at the segment start $F_s$ with its own $\lambda_s=\log(2n_s)$ under restartable quantification over all $F_0$). Realisable separators: taper steps ($\alpha=2$, ratio $\to1$, proved above) and **expansion** steps $X\to\mathrm{Mid}(X)$ ($\alpha=1$ since $G(X,\mathrm{Mid}(X))$ is complete; ratio $|\mathrm{Mid}(X)|/|X|\ge2-3/|X|$, proved §9 G2; script RESULTS `expansion_alpha`). An abstract size/cost sequence — halving runs of length $\le t_R$ (ratio $1/2$, cost $2$/step) separated by one expansion (cost $1$, ratio $2$) — satisfies Lemma G and the run-length constraint of Theorem R in every segment, yet has $\log N\approx(\ln2/2)K$, defeating any improved exponent derived from run-length + greedy alone. **[Label: obstruction to the proof strategy, not a realised chain.]** Realising repeated reset cycles is blocked in tested mechanisms by the backbone-density floor (Phase 5 T1: $T\le3\log_2\lambda+O(1)$ for hybrid-type resets; density/cardinality tension §9 G2), but no general reset lemma is proved in the read sources — that general statement is intermediate-$D^*$ territory (FOURIER.md §5), i.e. the same difficulty as Lemma M's successor. The reduction therefore cannot be completed from (R) alone.

### 5.4 Fast drops (ratio $<1/4$)

A record step can drop by factor up to $1+a_i$ (Lemma G), violating the $[1/4,1/2]$ lower ratio. Upper ratio $\le1/2$ suffices for the W2 ceiling, but Phase 4's proof of (R) uses $n_t\ge N/4^t$ to bound $MP_2\le(3g_0+1)D_04^t$; faster drops make $n_t$ smaller and that control worse. Fast drops are charged by Lemma G ($\log$ drop $\le\log(1+a_i)$), so they are not by themselves fatal — **provided** the macro chain existed, which §5.1–5.2 refute.

---

## 6. Conditional theorems if EXT is granted (named hypothesis, false in general)

For quantitative comparison we state exactly what EXT would buy. **EXT$_B$** = §5's displayed lemma (chain + ratios in $[1/4,1/2]$ + macro cost $\le B$). All theorems in this section are **[Conditional on EXT + FWD]** and EXT is refuted in §5 for arbitrary chains; they quantify the loss at E3, they are not claimed consequences of (R) alone.

**Theorem C1 ((R$_\lambda$) + EXT$_{C_R\Lambda^3}$ + FWD).** $g(n)\ge c(\log n)^3$ for large $n$; exponent $1+\theta$, $\theta=2$.

*Proof.* Let $\Lambda=\log(2N_0)$, $k=M(\mathcal A)$. Case 1: $k>C_R\Lambda^3$ — done below. Case 2: $k\le C_R\Lambda^3$. Tower steps have $a_i\le k\le C_R\Lambda^3=:A_\Lambda$, so EXT applies with $B=A_\Lambda$; Theorem R bounds macro blocks by $t_R(A_\Lambda)$, and ($\star$) over macro steps (macro Lemma G: $\log$ drop $\le\log(1+\alpha_{\text{macro}})\le\log(1+A_\Lambda)$) plus terminal $\le\log(1+k)\le\log(1+A_\Lambda)$ gives $\Lambda\le(t_R+2)\log(1+A_\Lambda)=O((\log\Lambda)^2)$ (since $\log A_\Lambda=O(\log\Lambda)$ and $t_R=O(\log\Lambda)$). Hence $\Lambda\le\Lambda_0(C_R)$ absolute (script: $\Lambda_0\approx3635$ for $C_R=1$, RESULTS `Rlambda_case2_max_Lambda_C1`), so $\log n\le\Lambda_0+3\log k+O(1)=O(1)$, contradiction for large $n$. Thus Case 1 holds: $k>C_R\Lambda^3$ with $\Lambda\ge\log n-3\log k-O(1)$. If $k\le\delta(\log n)^3$ with $\delta<C_R/8$ then $\Lambda\ge(\log n)/2$ for large $n$, contradicting $k>C_R\Lambda^3$. Hence $k\ge c(\log n)^3$. ∎

*Exponent arithmetic.* The exponent $3$ is exactly the budget exponent in $A=C_R\lambda^3$; the retention constant $4$ in $t_R=4\log_2(2A)$ affects only the threshold $\Lambda_0$ and $c$, not the exponent (the $A^4$ scale in $2^{t_R}\approx(2A)^4$ is the ceiling side; the lower-ratio side is $4^{t_R}\approx(2A)^8$). With budget $C_R\lambda^p$ the same proof gives $(\log n)^p$.

**Theorem C2 ((R$_{\text{any}}$) + EXT$_k$ + FWD).** $g(n)\ge\exp(c\sqrt{\log n})$ with $c=1/3$ safe for large $n$ (asymptotic constant from the $t_R$ formula $\to1/\sqrt{4/\ln2}\approx0.416$).

*Proof.* Apply EXT with $B=k$ (tower steps $a_i\le k$ by FWD, no case split). Blocks $\le t_R(k)+1$ by (R$_{\text{any}}$) via Theorem R's argument; ($\star$): $\Lambda\le(t_R(k)+2)\log(1+k)$, $t_R(k)=\lceil4\log_2(2k)\rceil$. Hence $\log n\le\Lambda+3\log k+\log2\le6(\log k)^2$ for large $k$ (leading term $(4/\ln2)(\log k)^2\approx5.77(\log k)^2$). Invert: $\log k\ge\sqrt{(\log n)/6}$, $k\ge\exp(c\sqrt{\log n})$. Script inversions (RESULTS `inversions`): $\log k_{\min}/\sqrt{\log n}=0.339,0.390,0.408,0.414,0.415$ at $\log n=10^2,\dots,10^6$, supporting $c=1/3$ safely and limiting constant $\approx0.416$. ∎

This is consistent with Ruzsa's $g(n)\le\exp(O(\sqrt{\log n}))$ (audit §A, subsequence caveat there) — $\exp(c\sqrt{\log n})$ is the strongest bound this route can ever give, and it needs **both** any-budget (R) (unproved; Phase 4 gets $A=C\lambda^3$ low-$D$ dense only, and for $A=k=\exp(\Theta(\sqrt\lambda))$ its loss $\log\Lambda\approx t\log A$ with $t\approx\log k$ is $\approx\lambda\approx\log N$, borderline vacuous) **and** EXT (false).

---

## 7. Quantification: (R) for all chains vs (R) only for $F_0=[N]$

**All $F_0$ (R$_\lambda$).** Restricted $T=O(\log\log N)$ complete (§3). Unrestricted: blocked at E3 (§5); retention adds nothing provable over Theorem B baseline. Conditional on EXT: $\theta=2$ (Thm C1); conditional on EXT + any-budget: $\beta=1/2$ (Thm C2).

**(R$_{[N]}$) only.** Unrestricted improvement: **none**. The FWD tower starts at a dyadic bin $F_0\subsetneq\mathcal A$, an arbitrary subset of an interval $[2^j,2^{j+1})$, sparse in general. Compressing $F_0$ to $[N_0]$ by rank does not preserve midpoints: $F=\{0,2,3\}$ has all pair midpoints $\{1,\tfrac32,\tfrac52\}\cap F=\varnothing$ ($\alpha(G(F,F))=3$), while compressed $\{0,1,2\}$ has midpoint $1$ ($\alpha=2$) [Hand check]. So (R$_{[N]}$) cannot be invoked for $F_0$, and W-norms/graphs are not order-invariant. (AP bins are fine by dilation, but a general bin is not an AP: e.g. Sidon subsets of $[2^j,2^{j+1})$, or $F_0$ with hull gap $g_0=\mathrm{diam}/N_0$ huge — Phase 4's dense-hull proof of (R) is vacuous there, e.g. AP step $s=e^{\sqrt\lambda}$ has $\log g_0=\sqrt\lambda\gg\log\lambda$ even though retention holds for APs by dilation [Quoted FOURIER.md §5–6].) For the single interval host $[n]$ itself, the largest dyadic bin **is** an interval, so Thms C1/C2 restricted to $F_0$ interval would bound $M([n])$ conditionally on EXT — but $g(n)\le M([n])$, so a lower bound at one host implies no lower bound on the minimum. $\theta_{\text{unrestricted}}=-\infty$ (no bound), $\theta_{\text{interval only}}=2$ conditional / $\beta=\tfrac12$ conditional on any-budget.

---

## 8. Density-iteration replacement claim — blocked at the bridge

Frozen Config (CURRENT_STATUS V1): odd $N$, $|S|\ge N/(17(Dd\,k)^4)$, $N\ge\exp(10^{110}k^{13}H^9)$ ($H=1+\log2k$) $\Rightarrow$ $k$-configuration in $S$. The $k^{13}H^9$ threshold comes from a density-increment iteration in $\mathbb Z_N$ (Bohr containers; $\approx O(k^2H)$ steps in the prompt's accounting) inside the frozen proof — **not** from midpoint chains in $\mathbb Z$.

Replacing the step bound $O(k^2H)$ by $O(\log\log N)$ would require a bridge lemma: *each density-iteration step is a cheap halving midpoint step* (same ambient objects, $a_i\le A$, ratios in $[1/4,1/2]$, per-step volume loss unchanged). No such identification exists in the read sources; density $\alpha_s$ in $\mathbb Z_N$ and layer sizes $n_i$ in $\mathbb Z$ are different quantities, and (R) bounds the latter only for halving prefixes (§3). **[Blocked at bridge B1.]**

*Numerology if the bridge held* (labelled speculative, not a theorem): per-step log-loss $\approx k^{13}H^9/O(k^2H)\approx k^{11}H^8$ unchanged, steps $O(\log k)$ $\Rightarrow$ threshold $\exp(O(k^{11}H^8\log k))$, config exponent $13\to11$, frozen transfer ($M\ge k\log n/\log\log n$, CURRENT_STATUS V1 scale conversion) $\Rightarrow g(n)\gtrsim(\log n)^{12/11}/(\log\log n)^{20/11}$, i.e. $\theta=1/11$ vs frozen $1/13$ [Arithmetic checked in script `density_route`]. The gain is marginal and the bridge is absent; retention (R) as stated does **not** justify this replacement.

---

## 9. Gap list (every restricted-vs-unrestricted step)

| # | Step where restricted $\ne$ unrestricted | Status / obstruction |
|---|---|---|
| **G1** | Irregular ratios: slow drops $>1/2$, fast drops $<1/4$ | Slow: taper chain (§5.2) — genuine, $\alpha_i=2$, ratios $\to1$, $T\approx N/2$. Fast: charged by Lemma G, but violates $[1/4,1/2]$ needed for Phase-4 (R) proof ($n_t\ge N/4^t$). Reduction fails via slow drops. |
| **G2** | Expanding layers $n_{i+1}>n_i/2$, incl. $>n_i$ | Taper (ratio $\to1$) and expansion $X\to\mathrm{Mid}(X)$ ($\alpha=1$, ratio $\ge2-3/n$ [Proved here: $(x_1{+}x_i)/2$, $(x_i{+}x_n)/2$ give $\ge2n{-}3$ distinct midpoints, overlap only $(x_1{+}x_n)/2$; script `alpha1_midpoint_count`, `expansion_alpha`]). Separators reset retention clock (§5.3). Reset cycles in tested mechanisms capped by backbone floor $\tau q\gtrsim\lambda^{-1/2}$ sufficiency / $\lambda^{-3}$ necessity (Phase 5 T1) — mechanism-specific, general reset = intermediate-$D^*$ open. |
| **G3** | Arbitrary sparse $F_0$ vs $F_0=[N]$ / dense hull | (R$_\lambda$) assumes all $F_0$ — implication fine. Phase-4 *proof* of (R) needs dense hull ($\log g_0=O(\log\lambda)$) + low $D^*$ + quoted Chang (FOURIER §5). Tower bins can have $\log g_0\gg(\log\lambda)^2$ (sparse Sidon-like bins; AP step $e^{\sqrt\lambda}$ as boundary case). Route failure $\ne$ retention failure (APs fine by dilation). |
| **G4** | Nonuniform $a_i$ / expensive steps | Restart at $F_s$ with budget $C_R(\log2n_s)^3$; expensive steps ($>A_s$) charge $K$ but reset the clock (separator, §5.3). Uniform $a_i\le A$ on the whole prefix is essential for Theorem R. |
| **G5** | Subsequence of chain is a chain? | **False.** $\{0,2,3,7\}\to\{1,5\}\to\{3\}$ (§5.1, script-verified). 2-step midpoints are 4-term averages. |
| **G6** | Macro cost $\le B$ / $\le\sum a_i$? | $\le B$: **false** (taper $\alpha_{\text{macro}}\ge N/4$, $B=2$, §5.2). $\le\sum a_i$: holds in taper example (equality) but then retention budget is $\sum a_i$ — no gain. General macro bound unproved. |
| **G7** | Budget mismatch: tower $a_i\le k$ vs retention $C_R\lambda^3$ | Case split rescues $(\log n)^3$ (Thm C1). $\exp(c\sqrt{\log n})$ needs any-budget (R) at $A=k$ (Thm C2) — strictly stronger, unproved. |
| **G8** | Terminal cost in FWD tower | Audit §A asserts $K\le k^4$ including terminal bin; luna source not re-read here. If terminal layer $>k$, ($\star$) collapses (§1.5 flag). |
| **G9** | Binning/sign losses | $N_0\ge n/k^3$, $n'\ge(n-1)/2$: $\log n\le\Lambda+3\log k+O(1)$. Tracked; only $O(\log k)$ losses. Not the blocker. |
| **G10** | Density steps = midpoint steps? | **No identification in sources.** Blocked at bridge B1 (§8). |

Also: $\alpha_i=1$ halving steps are impossible for $n>6$ (G2 count: $\alpha=1\Rightarrow n_{i+1}\ge2n_i-3$), so abstract "cost-1 halving run" sequences are not realisable — the §5.3 abstract sequence is an obstruction to proofs from greedy+run-length alone, not a claimed chain. Realisable halving runs exist for $\Theta(\log\log N)$ steps from $[N]$ (RANDOM-THINNING §B, quoted audit §F) — exactly the restricted regime Theorem R governs.

---

## 10. Evidence and reproduction

- This file; experiment record `EXPERIMENT.md` (same folder).
- Script: `scripts/check_constants.py` (stdlib only, deterministic). Run from this folder: `python scripts\check_constants.py` → writes `results/results.json` and prints it. Python 3.11.9. Runtime <1 s except exact-$\alpha$ brute force $m\le12$ (included, seconds).
- Checks: ceiling $2^{t_R+1}\ge32A^4$ (7 values of $A$); terminal-empty $\lambda$ thresholds; $|\mathrm{Mid}|\ge2n-3$ examples; macro counterexample memberships (exact `Fraction`); taper $\alpha=2$ exact for $m=3..12$; expansion $\alpha=1$; taper macro slab independence; baseline/any-budget inversions; (R$_\lambda$) case-2 $\Lambda_0$ scan; density-route arithmetic.
- Limitations: taper $\alpha=2$ for general $m$ is proved by the parity argument in §5.2 (brute force is corroboration for $m\le12$ only). Inversion numerics solve the stated inequalities exactly (bisection in $\log k$); asymptotic constants quoted are limits of those formulas, not fits to data.

**Bottom line.** (R) $\Rightarrow$ $O(\log\log N)$ for restricted halving chains is complete. (R) $\Rightarrow$ improved unrestricted $g(n)$ is blocked at **E3 (EXT)**: grouped record blocks are not midpoint chains with budget $A$ (§5.1–5.2 counterexamples). Granting EXT would give $(\log n)^3$ ($\theta=2$) at stated budget and $\exp(c\sqrt{\log n})$ ($c\to0.416$, safe $1/3$) at any budget; with (R) only for $F_0=[N]$ the unrestricted gain is zero. Repairing E3 requires a macro-step $\alpha$ bound plus a separator/reset lemma of intermediate-$D^*$ difficulty — the same open ground as Lemma M's successor (audit §H.4, overnight STATUS §8), not a bookkeeping fix.

