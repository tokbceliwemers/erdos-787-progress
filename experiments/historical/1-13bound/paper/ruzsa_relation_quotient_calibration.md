# Ruzsa calibration rules out Freiman relation-height and cone-shell reductions

This note establishes a structural calibration barrier for three active upper-envelope routes in the repository:

1. [freiman_relation_height_bound.md](./freiman_relation_height_bound.md) (`|A| \le 1 + 8\sum_{m=1}^q k^{\tau_m}` via `core_depth` $\tau_m$).
2. [cone_adapted_relation_coordinates.md](./cone_adapted_relation_coordinates.md) (extreme-ray dual coordinates of `V_A`).
3. [cone_radial_shell_bound.md](./cone_radial_shell_bound.md) (`|A| \le 4\sum_{m=1}^q k^{S_m}` via dyadic radial shells $S_m$).

On standard carry-free Ruzsa hosts, realized parallelogram sums inside layer balls force the relation quotient $V_A \otimes \mathbb{Q}$ to faithfully replicate dyadic center and axis scaling through depth $r - O(1)$. Consequently, every basis of $V_A^*$ (and every spanning family of cone extreme rays) contains at least $d$ functionals spanning $\ge r - O(1)$ dyadic levels, blowing both envelopes up to $\exp(\Omega(\sqrt{k}\log k))$ (on optimal Ruzsa with $r \asymp \sqrt{k}$) or $\exp(\Omega(k^{2/3}\log k))$ (on `ruzsaIntSet` with $r = 4^d \asymp k^{2/3}$), compared with $|A| = \exp(\Theta((\log k)^2))$.

---

## 1. The 11-point parallelogram scaling lemma

Let $A$ be a finite subset of a torsion-free abelian group (in particular $\mathbb{Z}$), and let $f : A \to \mathbb{Z}$ (or $\mathbb{Q}$) be any relation-preserving map: whenever $a, b, c \in A$ satisfy $a \neq b$ and $a + b = c$, $f(a) + f(b) = f(c)$. Equivalently, $f$ factors through the relation quotient $V_A = \mathbb{Z}^A / R_A$.

**Lemma (11-point parallelogram scaling).** Suppose eleven elements
$x_0, x_{+2}, x_{-2}, x_{++}, x_{+-}, x_{-+}, x_{--}, y_0, y_+, y_-, z_0 \in A$
satisfy pairwise distinctness on each additive pair and the eight realized sum relations
\[
\begin{aligned}
x_0 + x_{+2} &= y_+, & x_{++} + x_{+-} &= y_+, \\
x_0 + x_{-2} &= y_-, & x_{-+} + x_{--} &= y_-, \\
x_{+2} + x_{-2} &= y_0, & x_{++} + x_{--} &= y_0, \qquad x_{+-} + x_{-+} = y_0, \\
y_+ + y_- &= z_0.
\end{aligned}
\]
Then every relation-preserving functional $f$ satisfies
\[
f(y_0) = 2 f(x_0) \qquad\text{and}\qquad f(z_0) = 2 f(y_0) = 4 f(x_0).
\]

**Proof.** Adding the first and third relations and substituting the fifth, second, fourth, sixth, and seventh gives
\[
2 f(x_0) + f(y_0) = 2 f(x_0) + f(x_{+2}) + f(x_{-2}) = f(y_+) + f(y_-) = 2 f(y_0),
\]
so $f(y_0) = 2 f(x_0)$. The eighth relation $f(z_0) = f(y_+) + f(y_-)$ immediately gives $f(z_0) = 2 f(y_0)$. $\square$

This exact lemma is formalized without `sorry` in Pure Lean 4 as `parallelogram_double_scaling` in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean).

---

## 2. Uniform dyadic scaling on $\mathbb{Z}^d$ and $D_d$ Ruzsa hosts

Let $d \ge 2$, $r \ge 4$, $c_0 > r$, $c = (c_0, \dots, c_0) \in \mathbb{Z}^d$, and $Q > 2^r (c_0 + r)$. Consider the carry-free Ruzsa ball tower
\[
A = \bigcup_{i=0}^r \pi_Q\!\left(2^i(c + B_{r-i})\right), \qquad B_s = \{u \in \mathbb{Z}^d : \|u\|_2^2 \le s\}, \qquad \pi_Q(v) = \sum_{t=0}^{d-1} v_t Q^t.
\]

**Theorem 1 (Core dyadic scaling in $V_A$).** For every relation-preserving $f : A \to \mathbb{Z}$ (hence every linear functional on $V_A$):
1. For all $0 \le i \le r - 2$,
   \[
   f\bigl(\pi_Q(2^i c)\bigr) = 2^i f\bigl(\pi_Q(c)\bigr).
   \]
2. If $r \ge 9$, then for every coordinate basis vector $e_j$ ($0 \le j < d$) and every $0 \le i \le r - 7$ (and for $0 \le i \le r - 3$ whenever $d \ge 3$ and $r \ge 5$), letting $b_j = c + e_j$,
   \[
   f\bigl(\pi_Q(2^i b_j)\bigr) = 2^i f\bigl(\pi_Q(b_j)\bigr).
   \]
3. The same center-scaling conclusion holds on checkerboard $D_d$ Ruzsa hosts ($d \ge 4$, $L \ge 4$, $r = 2L$, step $2$ in squared norm) for all $0 \le i \le L - 2$, using $\alpha = e_0 + e_1$, $\beta = e_2 + e_3$ ($\|2\alpha\|_2^2 = 8$, $\|\alpha \pm \beta\|_2^2 = 4$).

**Proof.**
For (1), at every $0 \le i \le r - 4$, instantiate the 11-point lemma at layer $i$ with center $w = c$, $\alpha = e_0$, $\beta = e_1$:
the offsets $\{0, \pm 2e_0, \pm e_0 \pm e_1\}$ have squared norms at most $4 \le r - i$, the layer-$(i+1)$ offsets $\{0, \pm e_0\}$ have squared norms at most $1 \le r - (i+1)$, and $0$ in layer $i+2$ has squared norm $0 \le r - (i+2)$. Carry-free radix injectivity within each layer preserves distinctness and all 8 sums, forcing $f(\pi_Q(2^{i+1} c)) = 2 f(\pi_Q(2^i c))$ and $f(\pi_Q(2^{i+2} c)) = 2 f(\pi_Q(2^{i+1} c))$. Induction across $i = 0 \dots r - 4$ reaches $r - 2$.

For (2), shift the 11-point template to $w = c + e_j$ using $\alpha = e_j$, $\beta = e_\ell$ ($\ell \neq j$): all layer-$i$ offsets lie in $B_9$ (respectively $B_5$ when $d \ge 3$ and $\alpha, \beta \perp e_j$), layer-$(i+1)$ offsets lie in $B_4$, and $e_j$ in layer $i+2$ lies in $B_1$. Thus the same induction covers $0 \le i \le r - 7$ (or $r - 3$ when $d \ge 3$). $\square$

Parts (1) and (2) (`ruzsa_center_scales_all` and `ruzsa_axis0_scales_all`) are machine-checked in Pure Lean 4 in [RelationCalibrationStandalone.lean](../proofs/RelationCalibrationStandalone.lean).

---

## 3. Calibration blowup on Freiman height and cone-radial bounds

Let $q = \operatorname{rank}(V_A)$. Because $\pi_Q^{-1}$ defines a group homomorphism $V_A \twoheadrightarrow \mathbb{Z}^d$ carrying $\{[e_{\pi_Q(b_0)}], \dots, [e_{\pi_Q(b_{d-1})}]\}$ to the $\mathbb{Q}$-basis $\{c+e_0, \dots, c+e_{d-1}\}$ of $\mathbb{Q}^d$, the classes $[e_{\pi_Q(b_j)}]$ span a $d$-dimensional subspace $S \subseteq V_A \otimes \mathbb{Q}$. (Explicitly $q = d$ already occurs on examples like $(d, r) = (3, 8)$ and $(4, 8)$ with $c_0 = 4r+1$; even when separation $c_0 = 10r+1$ leaves a small boundary kernel of dimension $q - d$, $S$ still embeds faithfully.)

Consequently, any basis $(\psi_1, \dots, \psi_q)$ of $V_A^*$ (in `freiman_relation_height_bound.md`) or any $q$-element spanning set of extreme rays (in `cone_adapted_relation_coordinates.md` and `cone_radial_shell_bound.md`) must restrict to a spanning family of $S^*$, so at least $d$ functionals $\psi_m$ fail to vanish identically on $S$. Fix any such $\psi_m$ and pick $j$ with $a_m := \psi_m(\pi_Q(b_j)) \neq 0$. By Theorem 1, for $r \ge 9$,
\[
\{2^i a_m : 0 \le i \le r - 7\} \subseteq \psi_m(A).
\]

- **Freiman height (`core_depth`) blowup:** Whenever $0 \in \psi_m(A)$ (guaranteed whenever $q \ge 2$ on the independent-set basis of [verify_freiman_relation_height_bound.py](../code/verify_freiman_relation_height_bound.py), and checked formally by `core_depth_barrier_of_dyadic_chain`), both $0$ and $a_m$ remain inside $\{v \in \psi_m(A) : |v| 2^\tau \le \max |\psi_m(A)|\}$ for all $\tau < r - 7$. Hence $\tau_m \ge r - 7$, giving
  \[
  1 + 8 \sum_{m=1}^q k^{\tau_m} \ge 8 d \cdot k^{r - 7}.
  \]
- **Cone radial-shell blowup:** Even without requiring $0 \in \psi_m(A)$, the values $\{2^i a_m : 0 \le i \le r - 7\}$ span at least $r - 6$ dyadic radial shells ($S_m \ge r - 6$), giving
  \[
  4 \sum_{m=1}^q k^{S_m} \ge 4 d \cdot k^{r - 6}.
  \]

On optimal Ruzsa ($r \asymp 2^d$, $k \le r 2^d + 1 \asymp 4^d$), $r \asymp \sqrt{k}$, so both bounds evaluate to $\exp(\Omega(\sqrt{k}\log k))$; on `ruzsaIntSet` ($r = 4^d$, $k \asymp 8^d$), both evaluate to $\exp(\Omega(k^{2/3}\log k))$. Neither route can establish $|A| \le \exp(O((\log k)^2))$ or even $|A| \le \exp(k^{1/2 - \epsilon})$.

---

## 4. Machine-checked and computational audit

1. **Lean 4 (`Init` only):** `lean proofs/RelationCalibrationStandalone.lean` proves `parallelogram_double_scaling`, `ruzsa_center_scales_all`, `ruzsa_axis0_scales_all`, and `core_depth_barrier_of_dyadic_chain` without `sorry`, using standard axioms `[propext, Classical.choice, Quot.sound]`.
2. **Python calibration audit:** [verify_ruzsa_calibration.py](../code/verify_ruzsa_calibration.py) verifies exact mod-$p$ relation-span scaling on separated $\mathbb{Z}^d$ Ruzsa hosts (`zd_hosts=7`: `(2,4),(2,8),(2,12),(3,5),(3,8),(3,10),(4,6)`) and $D_d$ Ruzsa hosts (`dd_hosts=3`: `(4,4),(4,5),(4,6)`), and directly computes `verify_freiman_relation_height_bound` / `cone_adapted_relation_coordinates` depths on `SepRuzsa(d=2, r=8)` (`n=125`, `dim_VA=5`), confirming `freiman_depths = [9, 10, 7, 2, 1]` and `10` of `12` cone extreme rays at depth/radial-shell count `9` or `10`.
