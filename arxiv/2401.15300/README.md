# Two Laplacians for the Resistance Distance Matrix of a Graph (`arXiv:2401.15300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Two Laplacians for the resistance distance matrix of a graph* by Shivani
Tushar Parab and Raisa DSouza (`arXiv:2401.15300v1`, submitted `2024-01-27`). Every definition,
lemma, proposition, theorem, corollary, and worked example in the paper is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero
megatheorems.

## Formalization Notes

The notes below record minor typographical and statement-level discrepancies encountered while
formalizing Shivani Tushar Parab and Raisa DSouza, *"Two Laplacians for the resistance distance
matrix of a graph"* (`arXiv:2401.15300v1`, submitted `2024-01-27`). Each statement-level
discrepancy is paired with an explicit, self-contained Lean 4 counterexample theorem on
`SimpleGraph` carriers in [`Counterexamples.lean`](Papers/arxiv_2401_15300/Counterexamples.lean).

### 1. Square-root discriminant in the spectrum of $R^Q(K_{p,q})$ (Corollary 2.16)

- **Source text** (`arXiv:2401.15300v1`, Corollary 2.16): lists the two equitable-quotient
  eigenvalues of the resistance signless Laplacian $R^Q(K_{p,q})$ as
  $$\frac{5 p^2 + (2p - 5)q + 5 q^2 \pm \sqrt{9 p^2 - 14 pq + 9 q^2 (p + q - 1)} - 5p}{2 pq}$$
  (and in the proof writes the diagonal entries of the quotient matrix with $2(p-1)/q$ and
  $2(q-1)/p$ in place of $2p/q$ and $2q/p$, and writes $R^L(K_{p,q})$ for $R^Q(K_{p,q})$).
- **Analysis**: From Theorem 2.15, the top-left block of $R^Q(K_{p,q})$ is
  $\bigl[\frac{2(p-2)}{q} + \frac{p+q-1}{p}\bigr] I_p + \frac{2}{q} J_p$, whose row sum is
  $\frac{4(p-1)}{q} + \frac{p+q-1}{p}$ (and symmetrically $\frac{4(q-1)}{p} + \frac{p+q-1}{q}$ on
  the bottom-right block). The resulting $2 \times 2$ equitable quotient matrix has trace
  $\frac{5p^2 + (2p - 5)q + 5q^2 - 5p}{pq}$ and discriminant
  $\frac{(p + q - 1)^2 (9p^2 - 14pq + 9q^2)}{p^2 q^2}$, so the factor $(p + q - 1)$ sits outside
  the radical:
  $$\frac{5 p^2 + (2p - 5)q + 5 q^2 - 5p \pm (p + q - 1)\sqrt{9 p^2 - 14 pq + 9 q^2}}{2 pq}.$$
  On $K_{2,1}$ ($p = 2, q = 1$), $R^Q(K_{2,1})$ has characteristic polynomial
  $(X - 1)(X^2 - 7X + 8)$ and eigenvalues $1$ and $\frac{7 \pm \sqrt{17}}{2}$, whereas the literal
  printed expression evaluates to $\frac{7}{2} \pm \frac{\sqrt{26}}{4}$.
- **Formalization**: Amended in
  [`CompleteAndBipartite.lean`](Papers/arxiv_2401_15300/CompleteAndBipartite.lean)
  (`1 ≤ p`, `1 ≤ q`) and refuted for the literal expression on $K_{2,1}$ by
  `Papers.arxiv_2401_15300.k21_resSignlessLapMatrix_literalFormula_not_isRoot` in
  [`Counterexamples.lean`](Papers/arxiv_2401_15300/Counterexamples.lean).

### 2. Order condition $n \ge 2$ for $\rho(R^L(G)) \ge 2$ (Theorem 2.28)

- **Source text** (`arXiv:2401.15300v1`, Theorem 2.28): states that for any connected graph $G$ of
  order $n$, the spectral radius of $R^L(G)$ is at least $2$.
- **Analysis**: The proof invokes Corollary 2.10, where the eigenvalue $2$ of $R^L(K_n)$ has
  multiplicity $n - 1$. When $n = 1$, $K_1$ is connected with $R^L(K_1) = 0$, so the multiplicity
  $n - 1 = 0$ vanishes and $\rho(R^L(K_1)) = 0 < 2$. For every connected graph on at least two
  vertices ($n \ge 2$), the proof holds verbatim.
- **Formalization**: Stated with `[Nontrivial V]` in
  [`MonotonicityAndEnergy.lean`](Papers/arxiv_2401_15300/MonotonicityAndEnergy.lean), with the
  $K_1$ boundary case recorded in
  `Papers.arxiv_2401_15300.k1_resLapMatrix_spectralRadius_lt_two`
  ([`Counterexamples.lean`](Papers/arxiv_2401_15300/Counterexamples.lean)).

### 3. Unordered-pair factor $\frac{1}{2}$ in $f$ for Theorem 3.1 and Section 3 energy bounds

- **Source text** (`arXiv:2401.15300v1`, Theorem 3.1 and Theorems 3.5–3.8): defines
  $f = \sum_{i,j=1}^n r(i,j)^2$ inside Theorem 3.1 (whereas Equation (3.1) immediately above
  defines $f = \sum_{1 \le i < j \le n} r(i,j)^2$) and writes
  $\mathrm{tr}((R^L)^2) = \sum_{i=1}^n U_i^2 + \sum_{i,j=1}^n r(i,j)^2 = \sum_{i=1}^n U_i^2 + 2f$.
- **Analysis**: Since $\sum_{i,j=1}^n r(i,j)^2 = 2 \sum_{1 \le i < j \le n} r(i,j)^2$, the identity
  $\sum_{i,j=1}^n r(i,j)^2 = 2f$ requires the unordered-pair definition
  $f = \sum_{1 \le i < j \le n} r(i,j)^2 = \frac{1}{2} \sum_{i,j=1}^n r(i,j)^2$ from Equation
  (3.1). Using the unhalved sum doubles $f$: on $K_2$, $\sum_{i=1}^2 \eta_i^2 = 2$ and
  $LE_R(K_2) = 2$, whereas $F_{\mathrm{unhalved}} = 2$ gives $2 F_{\mathrm{unhalved}} = 4 \ne 2$
  and $2\sqrt{F_{\mathrm{unhalved}}} = 2\sqrt{2} > 2 = LE_R(K_2)$, violating both Theorem 3.1 and
  the lower bound $2\sqrt{F} \le LE_R(G)$ of Theorem 3.5.
- **Formalization**:
  [`MonotonicityAndEnergy.lean`](Papers/arxiv_2401_15300/MonotonicityAndEnergy.lean) uses the
  unordered-pair sum $f = \frac{1}{2} \sum_{i,j} r(i,j)^2$ consistent with Equation (3.1) across
  Theorem 3.1 and all Section 3 energy bounds;
  `Papers.arxiv_2401_15300.k2_unhalvedF_counterexample` in
  [`Counterexamples.lean`](Papers/arxiv_2401_15300/Counterexamples.lean) demonstrates the
  discrepancy on $K_2$.

### 4. Minor typographical notes in prose and proofs (`arXiv:2401.15300v1`)

- Theorem 1.5: writes "directed connected graph" when citing Bapat, *Graphs and Matrices*, Theorem
  9.6 for undirected graphs and trees; formalized on `SimpleGraph` (and the following paragraph
  refers to the Section 3 energy discussion as "Section 4").
- Theorem 2.8: displays subscript $c_n$ in the third row of the illustrative circulant matrix;
  formalized via `Matrix.circulant` and `Matrix.circulantPoly`.
- Theorem 2.13 and Theorem 2.15: the proof of Theorem 2.13 writes $p J_{q \times q}$ for
  $p I_{q \times q}$ in the bottom-right block of $L(K_{p,q})$, and Theorem 2.15 has a duplicated
  `\end{theorem}` in the LaTeX source; neither affects the theorem statements.
- Theorem 3.1 and Theorem 3.8: the proof of Theorem 3.1 writes $\sum_{j=1}^2 U_j$ for
  $\sum_{j=1}^n U_j$, and the proof of Theorem 3.8 writes $=$ in place of $\ge$ when applying
  $\gamma_1^L \ge U_1$; the proof logic is unaffected and formalized directly.

## Source & Attribution

- **Title**: *Two Laplacians for the resistance distance matrix of a graph*
- **Author(s)**: Shivani Tushar Parab, Raisa DSouza
- **Copyright**: Copyright © 2024 Shivani Tushar Parab, Raisa DSouza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15300 (`arXiv:2401.15300v1`, submitted `2024-01-27`; latest version); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All declarations live inside `namespace Papers.arxiv_2401_15300` and are stated directly on
canonical `SimpleGraph`, `Matrix`, `ElectricalNetwork.ResistorNetwork`, and spectral carriers from
`Mathlib`, `TauCeti`, and `PaperLib`, verified strictly under standard Lean axioms:

- **[`Basic.lean`](Papers/arxiv_2401_15300/Basic.lean)** — Moore–Penrose resistance distance
  `resDist` via `(G.lapMatrix ℝ).hermitianPseudoInverse` and equivalence with Thomson's
  unit-resistor effective resistance `SimpleGraph.effectiveResistance`, resistance matrix
  `resMatrix` (Definition 1.3), vertex resistance transmission `resTransmission` (Definition 2.1),
  `k`-resistance transmission regularity `IsResTransmissionRegular`, resistance Laplacian
  `resLapMatrix` ($R^L(G)$, Definition 2.2) and resistance signless Laplacian `resSignlessLapMatrix`
  ($R^Q(G)$, Definition 2.3), `r(i, j) ≤ d(i, j)` (Theorem 1.4), unique-path coincidence
  `r(i, j) = d(i, j)` and tree coincidence $R(T) = D(T)$, $R^L(T) = D^L(T)$, $R^Q(T) = D^Q(T)$
  (Theorem 1.5), all-ones nullvector and singularity of $R^L(G)$, positive semidefiniteness of
  $R^L(G)$ (Theorem 2.23), and distance/resistance energy functionals (`distLapEnergy` of
  Definition 1.1, `resEnergy` of Equation (3.1), and `resLapEnergy` of Definition 3.2).
- **[`MatrixAux.lean`](Papers/arxiv_2401_15300/MatrixAux.lean)** — Yang–You–Gutman centered
  distance-Laplacian eigenvalue identities (Theorem 1.2), equitable quotient root inclusion
  (Theorem 2.5), exact eigenvalue multiset and sorted spectrum of $a I + b J$ (Lemma 2.6),
  polynomial lifting of eigenpairs (Lemma 2.7), complex root-of-unity spectrum of circulant
  matrices (Theorem 2.8), positive semidefiniteness of symmetric diagonally dominant matrices
  (Proposition 2.22), Weyl's additive eigenvalue inequalities (Lemma 2.25), and largest eigenvalue
  dominance over diagonal entries for positive semidefinite matrices (Lemma 3.7).
- **[`CompleteAndBipartite.lean`](Papers/arxiv_2401_15300/CompleteAndBipartite.lean)** —
  Closed-form expressions and full spectra (with multiplicities and eigenvectors) for $R^L(K_n)$
  (Theorem 2.9, Corollary 2.10), $R^Q(K_n)$ (Theorem 2.11, Corollary 2.12), $R^L(K_{p,q})$
  (Theorem 2.13, Corollary 2.14), and $R^Q(K_{p,q})$ (Theorem 2.15, Corollary 2.16).
- **[`CycleGraph.lean`](Papers/arxiv_2401_15300/CycleGraph.lean)** — Spectral shift formulas for
  $k$-resistance transmission regular graphs (Lemma 2.17), exact resistance distance
  $r(i, j) = k(n - k)/n$ and resistance transmission $(n^2 - 1)/6$ of the cycle $C_n$ ($n \ge 3$),
  circulant forms of $R(C_n)$, $R^L(C_n)$ (Theorem 2.18), and $R^Q(C_n)$ (Theorem 2.19), and
  primitive $n$-th root of unity eigenvalue formulas (Corollary 2.20).
- **[`MonotonicityAndEnergy.lean`](Papers/arxiv_2401_15300/MonotonicityAndEnergy.lean)** —
  Spectral radius identity for $R^L(G)$ (Definition 2.24), Rayleigh/Lukovits edge-addition
  monotonicity of resistance distance (Lemma 2.26), eigenvalue monotonicity
  $\gamma_i^L(G) \ge \gamma_i^L(G + e)$ (Theorem 2.27), spectral radius lower bound
  $\rho(R^L(G)) \ge 2$ for connected graphs on $n \ge 2$ vertices (Theorem 2.28), moment identities
  $\sum \eta_i = 0$ and $\sum \eta_i^2 = 2F$ (Theorem 3.1), complete graph resistance Laplacian
  energy $LE_R(K_n) = 4(1 - 1/n)$ (Example 3.3), coincidence $LE_R(G) = E_R(G)$ on $k$-resistance
  transmission regular graphs (Theorem 3.4), and two-sided and spectral-extremal bounds on
  $LE_R(G)$ (Theorems 3.5, 3.6, and 3.8).
- **[`Counterexamples.lean`](Papers/arxiv_2401_15300/Counterexamples.lean)** — Concrete
  `SimpleGraph` witnesses ($K_{2,1}$, $K_1$, and $K_2$) illustrating the three statement adjustments
  documented in `## Formalization Notes`.
