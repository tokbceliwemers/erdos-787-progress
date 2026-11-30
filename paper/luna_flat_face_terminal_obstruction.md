# Terminal-shell audit of the flat-face tower

## Candidate construction

Consider the nonsymmetric triangle
\[
K=\operatorname{conv}\{(0,0),(1,0),(1,1)\}
 =\{(x,y):0\le y\le x\le1\},
\]
center \(c=(4,0)\), and lattices
\[
\Lambda_i=\mathbb Z\times 2^{-i}\mathbb Z.
\]
For \(0\le i\le T\), the layer \(A_i=2^i(c+(\Lambda_i\cap K))\) is exactly
\[
 A_i=\{(4\cdot2^i,0)\}\cup
      \{(5\cdot2^i,j):0\le j\le2^i\}.
\]
The edge slice \(E_i=\{(5\cdot2^i,j):0\le j\le2^i\}\) is a clique in the ambient sum-conflict graph whenever \(i<T\): for distinct \(j,j'\),
\[
 (5\cdot2^i,j)+(5\cdot2^i,j')
   =(5\cdot2^{i+1},j+j')\in E_{i+1}.
\]
This initially suggests one can charge at most one independent-set vertex to each slice.

## Why the apparent logarithmic construction fails

The final slice \(E_T\) has no successor layer. Every pair of its points has first coordinate \(10\cdot2^T\), while every point of \(A\) has first coordinate at most \(5\cdot2^T\). Hence **all of \(E_T\) is sum-avoiding with respect to the entire host**, and
\[
 \alpha(G_A)\ge |E_T|=2^T+1.
\]
Meanwhile \(|A|=2^{T+1}+2T+1\). Thus the terminal face is as large as the host, not logarithmic. This is not a counterexample to the known superlogarithmic lower bounds. Any tower construction that tries to make successive slices cliques must separately taper or otherwise control its terminal shell; the naive increasing-mesh schedule does not do so.

The observation uses the two-dimensional host itself. If an integer host is desired, take a sufficiently small positive rational perturbation \(\phi(x,y)=x+\varepsilon y\) avoiding the finitely many hyperplanes that would identify host points or create a new relation \(a+b=z\), then clear denominators. Taking \(\varepsilon<5\) preserves the strict terminal gap: every top-slice pair still maps above every host point. Thus the projection retains the independent terminal slice.

## General terminal half-layer bound

The same obstruction is not special to the triangle. Suppose each \(K_i\) is centrally symmetric and lies in \(\{|x_1|\le R\}\), with common center satisfying \(c_1>2R\). In the terminal layer, take the offsets
\[
 P_T=\{u\in\Lambda_T\cap K_T:u_1\ge0\}.
\]
Symmetry of both the lattice and body implies \(|P_T|\ge\tfrac12|\Lambda_T\cap K_T|\). For any two corresponding points \(2^T(c+u),2^T(c+v)\), their sum has first coordinate at least \(2^{T+1}c_1\), whereas every host point has first coordinate at most \(2^T(c_1+R)\). Since \(c_1>R\), the sum lies above the entire host. Thus this half-layer is independent and
\[
 |A_T|\le2k.
\]
This makes explicit why a growing-mesh construction needs a taper before its terminal layer: the top half cannot be made into a clique by a successor that is absent.
