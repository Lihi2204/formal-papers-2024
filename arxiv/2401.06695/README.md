# `arxiv-2401.06695`: Jacobi Stability of Dynamical Systems via Lagrange Geometry and KCC Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Mircea Neagu and Elena Ovsiyuk,
*A note on the Jacobi stability of dynamical systems via Lagrange geometry and KCC theory*,
`arXiv:2401.06695v1` (January 2024; TeX source `LastRevised` `2023-09-14`,
`main.tex`), in a
local coordinate chart `EuclideanSpace ℝ (Fin n)`.

## Formalization Notes

Source: `main.tex`
(*"A note on the Jacobi stability of dynamical systems via Lagrange geometry and KCC theory"*,
Mircea Neagu and Elena Ovsiyuk, `arXiv:2401.06695v1`, 2024).

Every discrepancy below concerns a compiled equation or proof step in `arXiv:2401.06695v1`
and is accompanied by a compiled Lean 4 counterexample on a smooth polynomial vector field on
`EuclideanSpace ℝ (Fin 3)` (`Papers.arxiv_2401_06695.erratumField`), together with the exact
amended identity proved in Lean 4. Notably, the headline statement of Theorem 1 remains true (in
fact in every dimension `n ≥ 1`, without oddness) via a different proof.

---

### 1. Formula and Skew-Symmetry of the Lagrangian $d$-Torsions ($R_k$)

1. **Source location**: `main.tex`, Section 1 (`arXiv:2401.06695v1`):
   - Lines 120–127: displays both $R_k = (R^i_{jk}) = \partial N / \partial x^k$ and the standard
     KCC torsion formula
     $$R^i_{jk} = \frac{\delta N^i_j}{\delta x^k} - \frac{\delta N^i_k}{\delta x^j}.$$
   - Proof of Theorem 1, lines 179–180: states *"because the Lagrangian $d$-torsion matrices are
     skew-symmetric (cf. above formulas)"*.
2. **Discrepancy & counterexample**:
   - Because $N^i_j$ is velocity-independent ($N = -\frac{1}{2}(J - J^t)$), the horizontal
     derivative $\delta N^i_j / \delta x^k$ equals $\partial N^i_j / \partial x^k$, so the standard
     KCC torsion is
     $$R^i_{jk} = \frac{\partial N^i_j}{\partial x^k} - \frac{\partial N^i_k}{\partial x^j}
     = \frac{1}{2}\left(\frac{\partial^2 X^j}{\partial x^i \partial x^k} -
     \frac{\partial^2 X^k}{\partial x^i \partial x^j}\right),$$
     which generally differs from $\partial N^i_j / \partial x^k$ and is skew-symmetric in the
     lower indices $(j, k)$ rather than in $(i, j)$.
   - Concrete counterexample (`Papers.arxiv_2401_06695.erratumField` at `x = 0`,
     `y = erratumField 0 = (0, 0, 1)`, `k = 2`):
     $$\mathrm{kccTorsion} = \begin{pmatrix} 4 & 0 & 0 \\ 0 & 4 & 0 \\ -4 & 0 & 0 \end{pmatrix}
     \neq \begin{pmatrix} 0 & 0 & 4 \\ 0 & 0 & 0 \\ -4 & 0 & 0 \end{pmatrix}
     = \frac{\partial N}{\partial x^2},$$
     with nonzero diagonal entries $R^0_{02} = R^1_{12} = 4 \neq 0$, so $R_2^t \neq -R_2$.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2401_06695/Counterexamples.lean`):
   - `Papers.arxiv_2401_06695.kccTorsion_erratumField_ne_partialNonlinearConnection`
   - `Papers.arxiv_2401_06695.kccTorsion_erratumField_not_skew`
4. **Repaired Lean identities** (`Papers/arxiv_2401_06695/LeastSquaresKCC.lean`):
   - `Papers.arxiv_2401_06695.kccTorsion_apply_eq_sub`
   - `Papers.arxiv_2401_06695.kccTorsion_apply_eq`
   - `Papers.arxiv_2401_06695.kccTorsion_skew_jk` (`kccTorsion X x y k i j = -kccTorsion X x y j i k`)

---

### 2. Sign of $\mathcal{E}$ in the Deviation Curvature Tensor ($P$)

1. **Source location**: `main.tex`, Section 1, lines 129–136 (`arXiv:2401.06695v1`):
   $$P = (P^i_j) = R_k y^k + \mathcal{E}, \qquad
   P^i_j = -2 \frac{\partial G^i}{\partial x^j} - 2 G^l \frac{\partial N^i_j}{\partial y^l}
   + \frac{\partial N^i_j}{\partial x^l} y^l + N^i_l N^l_j = R^i_{jk} y^k +
   \frac{\delta \mathcal{E}^i}{\delta x^j}.$$
2. **Discrepancy & counterexample**:
   - Substituting $\mathcal{E}^i = 2 G^i - N^i_k y^k$ and $\partial N^i_j / \partial y^l = 0$ into
     the classical KCC formula gives
     $$P^i_j = R^i_{jk} y^k - \frac{\delta \mathcal{E}^i}{\delta x^j},$$
     with a **minus** sign before $\mathcal{E}$ rather than a plus sign, and $P \neq
     (\partial N / \partial x^k) y^k + \mathcal{E}$ in general.
   - Concrete counterexample (`Papers.arxiv_2401_06695.erratumField` at `(0, erratumField 0)`):
     $$P = \begin{pmatrix} 4 & 0 & -2 \\ 0 & 4 & 0 \\ -2 & 0 & 0 \end{pmatrix}
     \neq \begin{pmatrix} 4 & 0 & 2 \\ 0 & 4 & 0 \\ -6 & 0 & 0 \end{pmatrix}
     = R_k y^k + \mathcal{E}, \qquad
     P \neq \begin{pmatrix} 0 & 0 & 6 \\ 0 & 0 & 0 \\ -6 & 0 & 0 \end{pmatrix}
     = \frac{\partial N}{\partial x^k} y^k + \mathcal{E}.$$
3. **Compiled Lean counterexamples** (`Papers/arxiv_2401_06695/Counterexamples.lean`):
   - `Papers.arxiv_2401_06695.deviationTensor_erratumField_ne_add`
   - `Papers.arxiv_2401_06695.deviationTensor_erratumField_ne_paperDeviationTensor`
4. **Repaired Lean identities** (`Papers/arxiv_2401_06695/LeastSquaresKCC.lean`):
   - `Papers.arxiv_2401_06695.deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix`
     (`P = (∑ k, y k • R_k) - ℰ`)
   - `Papers.arxiv_2401_06695.deviationTensor_eq_baseSymmetricPart_sub_sym` (`P = M - (ℰ + ℰᵀ)`)

---

### 3. Symmetry and Determinant of $P$ in the Proof of Theorem 1

1. **Source location**: `main.tex`, proof of Theorem 1, lines 178–183 (`arXiv:2401.06695v1`):
   *"If the matrix $\mathcal{E}$ is skew-symmetric it follows that the deviation tensor matrix $P$ is
   also skew-symmetric because the Lagrangian $d$-torsion matrices are skew-symmetric (cf. above
   formulas). Consequently, the condition of odd dimensionality implies that the matrix $P$ has its
   determinant equal to zero. In other words, the value $\lambda = 0$ is an eigenvalue for the
   deviation tensor matrix $P$."*
2. **Discrepancy & counterexample**:
   - The canonical KCC deviation curvature tensor $P$ is **always symmetric** ($P^t = P$, regardless
     of whether $\mathcal{E}$ is skew-symmetric), and when $n = 3$ is odd and $\mathcal{E}$ is
     skew-symmetric at a point on the solution locus $(x, X(x))$, $P$ need not be skew-symmetric,
     need not have $\det P = 0$, and need not have $\lambda = 0$ as an eigenvalue.
   - Concrete counterexample (`Papers.arxiv_2401_06695.erratumField` at `(0, erratumField 0)` in
     dimension $n = 3$): $\mathcal{E}$ is skew-symmetric and nonzero, yet
     $$P = \begin{pmatrix} 4 & 0 & -2 \\ 0 & 4 & 0 \\ -2 & 0 & 0 \end{pmatrix}$$
     satisfies $P^t = P \neq -P$, $\det P = -16 \neq 0$, and $0 \notin \mathrm{spec}(P)$.
   - (If one instead requires $\mathcal{E}(x, y)$ to be skew-symmetric for *every* velocity
     $y \in \mathbb{R}^n$ at a point $x$, then evaluating at $y = 0$ forces $M(x) = 0$ and the
     closedness identity $\partial_j N^i_k + \partial_k N^j_i + \partial_i N^k_j = 0$ forces
     $\mathcal{E}(x, y) = 0$ and $P(x, y) = 0$ identically, independently of dimension parity.)
   - Nevertheless, the **statement of Theorem 1 remains true** (and generalizes to every $n \ge 1$):
     from $P = R_k y^k - \mathcal{E}$ and $R^i_{jk} = -R^i_{kj}$ we have the Rayleigh identity
     $y^t P y = -y^t \mathcal{E} y = 0$ when $\mathcal{E}^t = -\mathcal{E}$ (and $P = 0$ when
     $y = 0$); since $P$ is real symmetric, it cannot be negative definite, so it has a real
     eigenvalue $\lambda \ge 0$ and the system is Jacobi unstable (for `erratumField` at
     `(0, (0, 0, 1))`, the eigenvalues of $P$ are $4$ and $2 \pm 2\sqrt{2}$, with $4 > 0$).
3. **Compiled Lean counterexamples** (`Papers/arxiv_2401_06695/Counterexamples.lean`):
   - `Papers.arxiv_2401_06695.deviationTensor_erratumField_not_skew`
   - `Papers.arxiv_2401_06695.det_deviationTensor_erratumField_eq` (`det P = -16`)
   - `Papers.arxiv_2401_06695.not_hasEigenvalue_zero_deviationTensor_erratumField`
   - `Papers.arxiv_2401_06695.not_isJacobiStableAt_erratumField`
4. **Repaired Lean theorems** (`Papers/arxiv_2401_06695/LeastSquaresKCC.lean` and
   `Papers/arxiv_2401_06695/JacobiStability.lean`):
   - `Papers.arxiv_2401_06695.deviationTensor_isSymm`
   - `Papers.arxiv_2401_06695.dotProduct_mulVec_deviationTensor_self`
   - `Papers.arxiv_2401_06695.firstInvariantMatrix_eq_zero_of_forall_vel_skew`
   - `Papers.arxiv_2401_06695.deviationTensor_eq_zero_of_forall_vel_skew`
   - `Papers.arxiv_2401_06695.not_isJacobiStableAt_of_skew` (all dimensions `n ≥ 1`, pointwise at
     any `(x, y)`)
   - `Papers.arxiv_2401_06695.jacobi_unstable_of_odd_dim_of_skew` (confirming Theorem 1 for both
     `deviationTensor` and `paperDeviationTensor`)

## Source & Attribution

- **Title**: *A note on the Jacobi stability of dynamical systems via Lagrange geometry and KCC theory*
- **Authors / Creators**: Mircea Neagu (Transilvania University of Braşov, Romania) and Elena
  Ovsiyuk (Mozyr State Pedagogical University named after I.P. Shamyakin, Belarus)
- **Original Copyright**: Copyright © 2023 Mircea Neagu and Elena Ovsiyuk (retained by the authors
  under the source license; no separate copyright string appears in the preprint LaTeX source).
- **Source**: <https://arxiv.org/abs/2401.06695> (`arXiv:2401.06695v1`, January 2024; TeX source
  `LastRevised` `2023-09-14`; published in *Proc. of the XVI-th Internat. Virtual Res.-to-Pract.
  Conf. Innov. Techn. for Teach. Phys., Math. and Vocat. Discipl.*, pp. 229–231).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is"
  basis without warranties or representations of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification & Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2401_06695/`, the
  umbrella module `Papers/arxiv_2401_06695.lean`, and this `README.md` are an
  AI-generated formalization adapted from the source preprint, translating its definitions, theorems,
  and proofs into Lean 4 and documenting formal statement repairs and counterexamples in
  `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Summary & Scope

- **Root umbrella**: [`Papers/arxiv_2401_06695.lean`](Papers/arxiv_2401_06695/)
  (`module Papers.arxiv_2401_06695`, namespace `Papers.arxiv_2401_06695`).
- **Status & axioms**: `0` `sorry`s; every module is proved under standard Lean axioms
  `[propext, Classical.choice, Quot.sound]` with zero custom axioms.
- **Coordinate scope**: Because Section 1 of the paper works directly in local coordinates
  `(x¹, …, xⁿ)` on `M` and `(x¹, …, xⁿ, y¹, …, yⁿ)` on `TM`, the formalization models a local
  chart `EuclideanSpace ℝ (Fin n)` with coordinate Jacobian and second-partial derivatives from
  `PaperLib.Geometry.Finsler.Basic` (`FinslerGeometry.jacobianMatrix`,
  `FinslerGeometry.partialDeriv`, `FinslerGeometry.partialDeriv2`) and odd skew-determinant
  vanishing from `PaperLib.LinearAlgebra.Determinant.Pfaffian`
  (`Matrix.det_eq_zero_of_transpose_eq_neg_of_odd`).
- **Formalization notes**: Three intermediate formula / proof discrepancies in `main.tex` (concerning the
  definition and skew-symmetry of the $d$-torsions $R_k$, the sign of $\mathcal{E}$ in $P$, and the
  claim that $P$ is skew-symmetric with $\det P = 0$ and eigenvalue $0$) are refuted by explicit
  smooth polynomial vector fields and repaired in `## Formalization Notes` and
  [`Counterexamples.lean`](Papers/arxiv_2401_06695/Counterexamples.lean). The main theorem (Theorem 1) itself holds in full
  generality—in fact in every dimension $n \ge 1$—via universal symmetry of $P$ and the Rayleigh
  identity $y^t P y = -y^t \mathcal{E} y$.

## Modules

| File | Mathematical Scope |
|:--- |:--- |
| [`LeastSquaresKCC.lean`](Papers/arxiv_2401_06695/LeastSquaresKCC.lean) | Dynamical system (1), least squares Lagrangian (2), global minimum characterization, Euler–Lagrange SODE equivalence (3), semispray $G$, nonlinear connection $N$, horizontal derivative $\delta/\delta x^k$, KCC torsion $R_k$ vs. $\partial N / \partial x^k$, first invariant $\mathcal{E}$, canonical deviation tensor $P$ vs. `paperDeviationTensor`, universal symmetry $P^T = P$, and $y^T P y = -y^T \mathcal{E} y$ |
| [`JacobiStability.lean`](Papers/arxiv_2401_06695/JacobiStability.lean) | Matrix and system Jacobi stability predicates, paper's odd-dimension skew-symmetry argument on `paperDeviationTensor`, and unconditional Jacobi instability for `deviationTensor` in all dimensions `n ≥ 1` (`not_isJacobiStableAt_of_skew`, `jacobi_unstable_of_odd_dim_of_skew`) |
| [`Counterexamples.lean`](Papers/arxiv_2401_06695/Counterexamples.lean) | Polynomial counterexample `erratumField` on `(0, erratumField 0)` refuting all three intermediate claims, global Theorem 1 witness `rotationField`, and Jacobi-stable witness `stableField` |
| [`../arxiv_2401_06695.lean`](Papers/arxiv_2401_06695/) | Public umbrella module re-exporting all three submodules |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Dynamical system (1) (`:69-72`) | `IsDynamicalSolution`, `isDynamicalSolution_iff_coord` | `LeastSquaresKCC` | First-order ODE `dx^i/dt = X^i(x(t))` |
| Least squares Lagrangian (2) (`:74-81`) | `leastSquaresLagrangian`, `isMin_leastSquaresLagrangian_of_isDynamicalSolution`, `isDynamicalSolution_of_leastSquaresLagrangian_eq_zero` | `LeastSquaresKCC` | Global minimum `0` characterizes solutions |
| Euler–Lagrange (3) & semispray $G$ (`:82-96`) | `semispray`, `semispray_apply_eq`, `eulerLagrange_iff_sode`, `sode_of_isDynamicalSolution` | `LeastSquaresKCC` | Variational equivalence with `x'' + 2 G = 0` |
| Nonlinear connection $N$ (`:112-118`) | `nonlinearConnection`, `nonlinearConnection_eq_neg_half_skew_jacobian`, `nonlinearConnection_isSkew` | `LeastSquaresKCC` | `N = -(1/2)(J - Jᵀ)` |
| $d$-torsions $R_k$ (`:120-127`) | `kccTorsion`, `partialNonlinearConnection`, `kccTorsion_apply_eq`, `kccTorsion_skew_jk` | `LeastSquaresKCC` | Amended formula and `(j, k)` skew-symmetry (Note 1) |
| First invariant $\mathcal{E}$ (`:138-161`) | `firstInvariant`, `firstInvariant_apply_eq`, `firstInvariantMatrix`, `firstInvariantMatrix_apply_eq`, `baseSymmetricPart` | `LeastSquaresKCC` | Exact match to $\delta\mathcal{E}^i/\delta x^j$ |
| Deviation tensor $P$ (`:129-136`) | `deviationTensor`, `paperDeviationTensor`, `deviationTensor_eq_kccTorsion_sub_firstInvariantMatrix`, `deviationTensor_isSymm`, `dotProduct_mulVec_deviationTensor_self` | `LeastSquaresKCC` | $P = R_k y^k - \mathcal{E}$, symmetric $P^T = P$, Rayleigh identity (Note 2) |
| Jacobi stability definition (`:164-170`) | `IsMatrixJacobiStable`, `IsJacobiStableAt`, `IsJacobiStable`, `IsJacobiStableAlongSolutions`, `IsPaperDeviationJacobiStable` | `JacobiStability` | Strictly negative real parts of complex eigenvalues |
| **Theorem 1** (`:172-186`) | `jacobi_unstable_of_odd_dim_of_skew`, `not_isJacobiStableAt_of_skew`, `not_isJacobiStable_of_skew`, `not_isPaperDeviationJacobiStable_of_odd_of_skew` | `JacobiStability` | True for all `n ≥ 1`; proof repaired via symmetry & Rayleigh identity (Note 3) |
| Formalization notes counterexamples & witnesses | `erratumField`, `rotationField`, `stableField` | `Counterexamples` | Refutes intermediate claims; witnesses Theorem 1 & Jacobi stability |
