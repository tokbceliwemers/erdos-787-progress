# Ruzsa calibration rules out relation-hypergraph separator-tree bounds

This note proves that balanced separator-tree bounds for the sum-relation hypergraph $\mathcal{H}(A)$ — specifically [relation_hypergraph_separator_decomposition.md](./relation_hypergraph_separator_decomposition.md) and [weighted_separator_tree_criterion.md](./weighted_separator_tree_criterion.md) — cannot prove $|A| \le \exp(O((\log k)^2))$ on Ruzsa's construction. Every $2/3$-balanced vertex separator $S$ of $\mathcal{H}(A)$ has size $|S| \ge \exp(\Omega((\log k)^2))$, and cutting any median layer already forces witness-palette size $q_v \ge \exp(\Omega((\log k)^2))$ at the root cut.

---

## 1. Exact greedy separator-palette lower bound

Let $A \subset \mathbb{Z}_{>0}$ be finite with $k = M(A)$, and let $\mathcal{H}(A)$ be the hypergraph on vertex set $A$ with hyperedges $\{x, y, x+y\}$ for distinct $x, y \in A$ satisfying $x + y \in A$. Let $S \subseteq A$ be any vertex separator, and let $C$ be a connected component of $\mathcal{H}(A \setminus S)$.

**Lemma (Greedy palette-size lower bound).** If $I \subseteq C$ is sum-avoiding with respect to $C$ (e.g. a maximum independent set of the induced graph $G_C$, of size $m = M(C)$), and $P = (I \hat{+} I) \cap S$ is the set of ambient conflict witnesses of $I$ in $S$ (size $q = |P|$), then
\[
m \le k(q + 1), \qquad\text{so}\qquad |S| \ge q \ge \frac{m}{k} - 1.
\]

**Proof.** Every pair $\{u, v\} \subseteq I$ with $u \neq v$ and $u + v \in A$ has $u + v \notin A \setminus (C \cup S)$ (since $C$ is a hyperedge-connected component of $\mathcal{H}(A \setminus S)$) and $u + v \notin C$ (since $I$ is independent in $G_C$), so $u + v \in P$. For each $u \in I$ and each $z \in P$, there is at most one $v \in I$ satisfying $u + v = z$. Greedily selecting $u \in I$ and deleting its neighbors in $P$ loses at most $q$ remaining elements per step and produces an $A$-independent subset $B \subseteq I$ with $|B| \le k$ and $|I| \le |B|(q + 1) \le k(q + 1)$. $\square$

This inequality is formalized without `sorry` in Pure Lean 4 as `separator_palette_greedy_bound` in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean).

---

## 2. Layer-cut root palette blowup on separated Ruzsa hosts

Let $A = \bigcup_{i=0}^r A_i$ be the separated carry-free Ruzsa host with $c_0 = 10r + 1$, $c = (c_0, \dots, c_0) \in \mathbb{Z}^d$, $A_i = \pi_Q(2^i(c + B_{r-i}))$, and $Q > 2^{r+1}(c_0 + r + 5)$. Since $c_0 > 7\sqrt{r}$, every realized sum relation $x + y = z$ in $A$ satisfies $x, y \in A_i$ and $z \in A_{i+1}$ for some $0 \le i < r$ (zero cross-layer edges).

If $S = A_{i^*}$ is a median-mass layer cut ($1 \le i^* \le r/2$), the lower component $C_1 = \bigcup_{i < i^*} A_i$ contains $A_{i^*-1}$, whose pairwise sums in $A$ all lie in $A_{i^*} = S$. Hence $A_{i^*-1}$ is independent in $G_{C_1}$: $M(C_1) \ge |A_{i^*-1}|$. Applying the greedy palette lemma gives
\[
|S| \ge q_{\text{root}} \ge \frac{|A_{i^*-1}|}{k} - 1.
\]
For Ruzsa hosts with $r = 2^d$ or $r = 4^d$ and $d \to \infty$, $|A_{i^*-1}| \asymp \frac{d}{r}|A| = \exp(\Theta(d^2) - O(d))$, so both the root palette bound $\rho(q_{\text{root}}) \approx q_{\text{root}}/2$ and $|S|/k$ already equal $\exp(\Omega((\log k)^2))$ at depth $1$.

---

## 3. Universal balanced-separator lower bound on Ruzsa

We now show that **no** clever choice of vertex separator $S \subset A$ can avoid $\exp(\Omega((\log k)^2))$ cost. Fix large $d$ and $r \ge 2^d$ (say $r = 2^d$ or $4^d$), with $|A| = \exp(\Theta(d^2))$ and $k = M(A) \le r 2^d + 1 = 2^{O(d)}$.

**Theorem 2 (Balanced-separator size lower bound).** Let $S \subseteq A$ be any vertex separator of $\mathcal{H}(A)$ whose removal leaves every connected component of $\mathcal{H}(A \setminus S)$ of size at most $\frac{2}{3}|A|$. Then for all sufficiently large $d$,
\[
|S| \ge \frac{c_1 |A|}{r^{3/2} \cdot 10^d / d} = \exp\bigl(\Omega((\log k)^2)\bigr)
\]
for an absolute constant $c_1 > 0$.

**Proof.** Put $i_1 = \lfloor 4r/d \rfloor$ (so $i_1 \le r/4$ for $d \ge 16$). Using the volume sandwich $V_d(\sqrt{s}-\sqrt{d}/2)^d \le |B_s| \le V_d(\sqrt{s}+\sqrt{d}/2)^d$ for $s = r - i \ge \frac{3}{4}r \gg d^3$, the first $i_1 + 1$ layers carry at least $(1 - e^{-2} - o(1))|A| > 0.85|A|$ vertices, with $|A_i| \ge \frac{1}{10}|A_0| \asymp \frac{d}{r}|A|$ for each $0 \le i \le i_1$.

Inside each layer $i \le i_1$ ($s = r - i$), define the inner radius-squared threshold
\[
s' = \lfloor (\sqrt{s-1} - \sqrt{d})^2 \rfloor = s - O(\sqrt{d s}), \qquad B'_i = 2^i(c + B_{s'}) \subseteq A_i.
\]
Since $r \ge 2^d \gg d^3$, $(1 - O(\sqrt{d/s}))^d = 1 - o(1)$, so $|B'_i| = (1 - o(1))|A_i|$ and $|\bigcup_{i=0}^{i_1} B'_i| > 0.80|A|$.

Set $L_i = 2\lceil \sqrt{s} \rceil + 1$. For any fixed parity class $p \in \{0, 1\}^d$ and any distinct $u, v \in B_{s'} \cap (p + 2\mathbb{Z}^d)$, consider the $L_i + 1$ discretized segment points
\[
w(t_m) = p + 2 \operatorname{round}\!\left(\frac{(1 - t_m)u + t_m v - p}{2}\right), \qquad t_m = \frac{m}{L_i} \quad (0 \le m \le L_i).
\]
Because $|v_j - u_j| \le 2\sqrt{s}$ and $L_i > 2\sqrt{s}$, consecutive coordinates shift by $< 1$ before rounding, hence differ by at most $2$ after rounding ($0$ or $\pm 2$). Every point $w(t_m)$ and every midpoint $\frac{w(t_m) + w(t_{m+1})}{2}$ lies within $\ell_2$-distance $\sqrt{d}$ of the segment $[u, v] \subseteq B_{s'}$, so $\|w(t_m)\|_2 \le \sqrt{s'}+\sqrt{d} \le \sqrt{s-1}$ (`w(t_m) \in B_s`) and each distinct consecutive pair has midpoint in $B_{s-1}$, forming a hyperedge in $\mathcal{H}(A)$ with witness in $A_{i+1}$.

Moreover, for any $w \in \mathbb{Z}^d$ and step $t_m$: if $t_m \ge 1/2$, fixing $w$ and $u$ bounds $\|v - (w - (1-t_m)u)/t_m\|_\infty \le 1/t_m \le 2$, leaving at most $5^d$ integer choices for $v$ (and symmetrically for $u$ when $t_m < 1/2$); the same $5^d$ bound holds when fixing a witness midpoint $z$ and one endpoint. Letting $M_{i,p} = |B_{s'} \cap (p + 2\mathbb{Z}^d)| \ge c_2 |A_i| / 2^d$, at most $L_i \cdot 5^d \cdot M_{i,p}$ routed paths pass through any vertex of $A_i \cup A_{i+1}$. Thus if $|S \cap (A_i \cup A_{i+1})| < \frac{M_{i,p}}{200 L_i 5^d}$, no balanced split of $B'_{i,p}$ can occur, leaving a connected component $G_{i,p}$ of $\mathcal{H}(A \setminus S)$ with $|G_{i,p}| \ge 0.99 M_{i,p}$.

Now connect parities across consecutive layers $i < i_1$. Let $s'' = \lfloor (\sqrt{s-1} - 2\sqrt{d})^2 \rfloor$, and fix any pair of parities $(p, q) \in (\{0,1\}^d)^2$. Take the constant shift $v_{p,q} \in \{-2, 0, 1\}^d$ congruent to $p - q \pmod 2$ (using $2 e_0$ when $p = q$). For every $z \in B_{s''} \cap (q + 2\mathbb{Z}^d)$, both $z + v_{p,q}$ and $z - v_{p,q}$ lie in $B_{s'} \cap (p + 2\mathbb{Z}^d)$, are distinct, and form the hyperedge $\{2^i(c+z+v_{p,q}), 2^i(c+z-v_{p,q}), 2^{i+1}(c+z)\} \in \mathcal{H}(A)$. Since $|G_{i,p}| \ge 0.99 |B'_{i,p}|$ and $z \mapsto z \pm v_{p,q}$ are injections into $B'_{i,p}$, at most $0.03 |B'_{i,p}|$ choices of $z \in B''_{i+1, q}$ fail to have both $z \pm v_{p,q} \in G_{i,p}$. Because $|B''_{i+1, q}| = (1 - o(1))|B'_{i+1, q}|$ and $|B'_{i,p}|/|B'_{i+1,q}| \to 1$, $|G_{i+1, q} \cap B''_{i+1, q}| \ge 0.95 |B'_{i+1, q}| > 0.03 |B'_{i,p}|$ for large $d$, so $G_{i,p}$ and $G_{i+1,q}$ belong to the same connected component of $\mathcal{H}(A \setminus S)$.

Consequently, if $|S| < \frac{c_2 |A_0|}{2000 \cdot 2^d L_0 5^d} \asymp \frac{|A|}{r^{3/2} \cdot 10^d / d}$, all $G_{i,p}$ ($0 \le i \le i_1$, $p \in \{0,1\}^d$) merge into one single connected component of $\mathcal{H}(A \setminus S)$ of size at least $0.99 \times 0.80 |A| > \frac{2}{3}|A|$, contradicting the $2/3$-balance of $S$. $\square$

In [weighted_separator_tree_criterion.md](./weighted_separator_tree_criterion.md), the multiplicative root step $\beta_v = \rho(q_v) + |S_v|/k$ (`verify_budget_aware_separator_tree.py`) is therefore already $\ge \exp(\Omega((\log k)^2))$ at the root cut alone, and recursively halving the core mass across $\Omega(d^2)$ balanced separator levels drives the multiplicative tree product to $\exp(\Omega((\log k)^4))$.

---

## 4. Machine-checked and computational audit

1. **Lean 4 (`Init` only):** `separator_palette_greedy_bound` in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean) proves the greedy inequality $m \le k(q + 1)$ without `sorry`.
2. **Python verification:** [verify_ruzsa_calibration.py](../code/verify_ruzsa_calibration.py) checks the layer-cut inequality across `5` separated Ruzsa hosts (`(2,8),(2,12),(3,8),(3,10),(4,6)`) and explicitly verifies all step, norm, midpoint, and $5^d$ endpoint-recovery bounds of the discretized segment routing across `81` sampled endpoint pairs in $\mathbb{Z}^2$ (`s = 64`, `inner_bound = 42`, `L = 17`).
