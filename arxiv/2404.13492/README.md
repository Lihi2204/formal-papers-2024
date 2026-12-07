# Discrete Non-Commutative Hungry Toda Lattice and Its Application in Matrix Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.13492v1`, verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses.

## Formalization Notes

The notes below record three minor statement and typographical discrepancies observed while
formalizing *Discrete non-commutative hungry Toda lattice and its application in matrix
computation* by Zheng Wang, Shi-Hao Li, Kang-Ya Lu, and Jian-Qing Sun (`arXiv:2404.13492v1`,
submitted 2024-04-20) under standard Lean axioms. All mathematical results of the paper hold once
two non-commutative matrix multiplication orders and one displayed integer-matrix entry are
adjusted as noted below.

---

### 1. Left-Inverse Order in the Transpose Recurrence Coefficient Formula (Section 3.1, Proposition 3.1)

- **Location in `arXiv:2404.13492v1`**: Section 3.1, Proposition 3.1, eq. (3.8) and the unnumbered
  coefficient display immediately following it.
- **Printed statement**: For the adjacent monic recurrence
  $$x Q_n^{(\alpha)}(x) = Q_{n+1}^{(\alpha)}(x) + \sum_{j=n-\theta}^{n} \ell_{n,j}^{(\alpha)} Q_j^{(\alpha)}(x),$$
  the coefficient formula is printed as
  $$\left(\ell_{n,j}^{(\alpha)}\right)^{\top} = \langle P_j^{(\alpha)}(x), x Q_n^{(\alpha)}(x) \rangle_{\theta}^{\alpha} \left(H_j^{(\alpha)}\right)^{-1}.$$
- **Formalized statement**: By Proposition 2.1(1) (eq. (2.3)), the second argument of
  $\langle \cdot, \cdot \rangle_\theta^\alpha$ is right transpose-linear:
  $\langle P_j^{(\alpha)}, \ell_{n,j}^{(\alpha)} Q_j^{(\alpha)} \rangle_\theta^\alpha = H_j^{(\alpha)} (\ell_{n,j}^{(\alpha)})^\top$.
  Multiplying on the left by $(H_j^{(\alpha)})^{-1}$ gives
  $$\left(\ell_{n,j}^{(\alpha)}\right)^{\top} = \left(H_j^{(\alpha)}\right)^{-1} \langle P_j^{(\alpha)}(x), x Q_n^{(\alpha)}(x) \rangle_{\theta}^{\alpha}$$
  (matching the left-inverse convention used in Section 3.3, Theorems 3.5 and 3.6).
- **Lean declarations**:
  - Repaired recurrence and transpose formula: `Papers.arxiv_2404_13492.recurrenceEll`,
    `Papers.arxiv_2404_13492.transpose_recurrenceEll`, and
    `Papers.arxiv_2404_13492.recurrence_Q` in `Papers/arxiv_2404_13492/AdjacentToda.lean`.
  - Counterexample to the printed right-inverse order on a compactly supported symmetric
    positive-definite `2 × 2` real matrix weight on `[1, 4]` satisfying $\int_{\mathbb{R}} W(x)\,dx = \mathbb{I}_2$,
    Bochner-integrable $\mathbb{Z}$-moments, and invertible moment matrices of all orders at
    $\theta = 1$: `Papers.arxiv_2404_13492.benchmark_recurrenceEll_transpose_ne` in
    `Papers/arxiv_2404_13492/MatrixWeightBenchmark.lean` (at $p = 2, \theta = 1, \alpha = 1, n = 0, j = 0$).

---

### 2. Outer Factor Order in the Non-Commutative $\tau$-Function Equation (Section 3.2, Remark 3.4 & Section 3.3, Remark 3.7)

- **Location in `arXiv:2404.13492v1`**: Section 3.2, Remark 3.4, eq. (3.17), referenced in
  Section 3.3, Remark 3.7.
- **Printed statement**: Eq. (3.17) writes the non-commutative $\tau$-function form of the discrete
  hungry Toda-I lattice (eq. (3.16)) as
  $$H_{n+1}^{(\alpha)} = H_n^{(\alpha+\theta+1)} + H_n^{(\alpha+\theta)} \left(\left(H_{n-1}^{(\alpha+\theta+1)}\right)^{-1} - \left(H_n^{(\alpha)}\right)^{-1}\right) H_n^{(\alpha+1)}.$$
- **Formalized statement**: Substituting $\omega_{k+1}^{(\beta)} = H_k^{(\beta+1)} (H_k^{(\beta)})^{-1}$
  and $\varepsilon_k^{(\beta)} = H_k^{(\beta)} (H_{k-1}^{(\beta+\theta)})^{-1}$ into the additive
  Toda-I equation $\omega_{n+1}^{(\alpha+\theta)} + \varepsilon_n^{(\alpha+1)} = \omega_{n+1}^{(\alpha)} + \varepsilon_{n+1}^{(\alpha)}$
  (and likewise substituting $(q_{k+1}^{(\beta)})^\top = (H_k^{(\beta)})^{-1} H_k^{(\beta+\theta)}$
  and $(e_k^{(\beta)})^\top = (H_{k-1}^{(\beta+1)})^{-1} H_k^{(\beta)}$ into the transpose of the
  additive Toda-II equation (eq. (3.23))) places $H_n^{(\alpha+1)}$ on the left and
  $H_n^{(\alpha+\theta)}$ on the right:
  $$H_{n+1}^{(\alpha)} = H_n^{(\alpha+\theta+1)} + H_n^{(\alpha+1)} \left(\left(H_{n-1}^{(\alpha+\theta+1)}\right)^{-1} - \left(H_n^{(\alpha)}\right)^{-1}\right) H_n^{(\alpha+\theta)}.$$
  When $\theta = 1$, $\alpha + 1 = \alpha + \theta$ so the two expressions coincide; for $\theta \ge 2$
  and $p \ge 2$ with non-commuting blocks they differ. Remark 3.7's structural observation that
  Toda-I (eq. (3.16)) and Toda-II (eq. (3.23)) admit the exact same $\tau$-function representation
  in $\{H_n^{(\alpha)}\}$ holds verbatim with this outer-factor order.
- **Lean declarations**:
  - Repaired $\tau$-function identity and Toda-I / Toda-II equivalences:
    `Papers.arxiv_2404_13492.IsNoncommTauFunction`,
    `Papers.arxiv_2404_13492.tau_bilinear_of_unit_H`,
    `Papers.arxiv_2404_13492.isHungryTodaI_iff_isNoncommTauFunction`, and
    `Papers.arxiv_2404_13492.isHungryTodaII_iff_isNoncommTauFunction` in
    `Papers/arxiv_2404_13492/HungryToda.lean`.
  - Verification of the amended identity and counterexample to the printed outer-factor order on
    `benchmarkMatrixWeight` at $p = 2, \theta = 2, \alpha = 0$:
    `Papers.arxiv_2404_13492.quasiDetNormH_benchmark_two_zero_two_eq_tau` and
    `Papers.arxiv_2404_13492.benchmark_tau_bilinear_ne_paper_order` in
    `Papers/arxiv_2404_13492/MatrixWeightBenchmark.lean`.

---

### 3. Single Typographical Entry in the Displayed $15 \times 15$ Matrix of Example 5.1 (Section 5)

- **Location in `arXiv:2404.13492v1`**: Section 5, Example 5.1, eqs. (5.1)–(5.2).
- **Printed statement**: In the displayed $15 \times 15$ integer matrix
  $\mathscr{J}_5^{(0)} = \mathscr{L}_5^{(0)} \mathscr{L}_5^{(1)} \mathscr{R}_5^{(0)}$ for
  $\theta = 2, n = 5, p = 3$, row $9$, column $2$ ($1$-indexed; entry `(8, 1)` in $0$-indexed
  coordinates) is printed as `31`.
- **Formalized statement**: Multiplying the stated $3 \times 3$ integer input blocks gives `131` at
  row $9$, column $2$ (`0`-indexed `(8, 1)`), while all remaining $224$ entries of the $15 \times 15$
  product agree identically with the displayed matrix (and all $64$ entries of Example 5.2,
  eqs. (5.3)–(5.4), agree identically with the displayed $8 \times 8$ matrix).
- **Lean declarations**:
  - `Papers.arxiv_2404_13492.example1J0Flat_apply_eight_one` and
    `Papers.arxiv_2404_13492.example1J0Flat_eq_except_eight_one` (plus
    `Papers.arxiv_2404_13492.example2J0Flat_eq_paperDisplayed`) in
    `Papers/arxiv_2404_13492/FiniteToda.lean`.

## Source & Attribution

- **Title**: *Discrete non-commutative hungry Toda lattice and its application in matrix computation*
- **Author(s)**: Zheng Wang, Shi-Hao Li, Kang-Ya Lu, Jian-Qing Sun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.13492 (`arXiv:2404.13492v1`); arXiv math.NA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Mathematical Summary

All mathematical sections of `arXiv:2404.13492v1` (Sections 2–5 and Appendix A) are formalized inside
`namespace Papers.arxiv_2404_13492` under standard Lean axioms:

1. **Quasi-determinants over associative rings and division rings (Appendix A)**:
   Gelfand–Retakh quasi-determinants `quasiDet A i j` via Schur complements, block-transpose
   compatibility `(blockTranspose M).quasiDet j i = (M.quasiDet i j)ᵀ`, inverse-entry formula
   `(A⁻¹)_{i,j} = |A|_{j,i}⁻¹`, Cramer-type characterization of non-commutative linear systems
   (Proposition A.1), the non-commutative Jacobi (Sylvester) identity, and row/column homological
   relations.
2. **Matrix-valued $\theta$-deformed biorthogonal polynomials and adjacent families (Sections 2 & 3.1)**:
   Bochner-integral $\theta$-deformed bilinear forms
   $\langle f, g \rangle_\theta^\alpha = \int_{\mathbb{R}} f(x)\, x^\alpha W(x)\, g^\top(x^\theta)\,dx$
   on `(Matrix (Fin p) (Fin p) ℝ)[X]`, bimodule and quasi-symmetry properties (Proposition 2.1),
   $\mathrm{GL}_p(\mathbb{R})$ gauge transformations, existence and quasi-determinant uniqueness of
   monic biorthogonal sequences $\{P_n^{(\alpha)}, Q_n^{(\alpha)}\}$ and normalization factors
   $\{H_n^{(\alpha)}\}$ (Definition 2.2, Proposition 2.3), and $(\theta + 2)$-term recurrence
   relations (Proposition 3.1).
3. **Spectral transformations and discrete non-commutative hungry Toda-I / Toda-II lattices (Sections 3.2 & 3.3)**:
   Christoffel and Geronimus transformations for $\{P_n^{(\alpha)}\}$ (Theorems 3.2 & 3.3, proved
   both by biorthogonality and directly via the non-commutative Jacobi identity and homological
   relations) and $\{Q_n^{(\alpha)}\}$ (Theorems 3.5 & 3.6), semi-infinite `RcfMatrix ℕ R`
   Lax operators $\mathscr{A}^{(\alpha)}, \mathscr{B}^{(\alpha)}, \mathscr{R}^{(\alpha)}, \mathscr{L}^{(\alpha)}$,
   equivalence of Lax compatibility with the discrete non-commutative hungry Toda-I and Toda-II
   lattice equations, and their common non-commutative bilinear $\tau$-function representation
   (Remarks 3.4 & 3.7).
4. **Finite truncation, generalized block `LR` / block qd-algorithm, and exact matrix examples (Sections 4.1, 4.2 & 5)**:
   Finite hungry Toda-II system with zero boundary conditions, unconditional truncated Neumann
   invertibility of $\mathscr{L}_n^{(\alpha)}$, polynomial-vector truncation bridge on
   $\Psi_n^{(\alpha)}$, Lax and similarity relations (Theorem 4.1), generalized block `LR` flip,
   invariance of the flattened characteristic polynomial across all steps $\alpha$, soundness and
   uniqueness of the generalized block qd-algorithm (Algorithm 1), and exact integer-matrix
   verification of Examples 5.1 and 5.2 (note: floating-point empirical runtime/accuracy plots in
   Figures 1–2 and Tables 1–2 are covered algebraically through characteristic-polynomial invariance
   and asymptotic convergence of the diagonal blocks $q_k^{(\theta\alpha)}$).
5. **Asymptotic convergence of the generalized block qd-algorithm (Section 4.2)**:
   Block `LU` factorization bridged to `TauCeti.LinearAlgebra.Matrix.LDU`, uniqueness of unit block
   lower factors under invertibility of the first $n - 1$ diagonal blocks, continuity of block `LU`
   near the identity over `[RCLike 𝕜]`, and full asymptotic convergence of $P_n^{(\theta\alpha)}$,
   $q_k^{(\theta\alpha)}$, and $\mathscr{J}_n^{(\theta\alpha)}$ together with
   characteristic-polynomial factorization $\det(\lambda I - \mathscr{J}_n^{(0)}) = \prod_{k=1}^n \det(\lambda I - q_{\infty,k})$
   both when all $np$ eigenvalues have distinct moduli (Theorem 4.2) and when eigenvalues have
   arbitrary multiplicities $\eta_1 + \dots + \eta_s = np$ arranged by descending modulus
   (Theorem 4.3), accompanied by global non-commutative witnesses over $\mathbb{R}$.

See `## Formalization Notes` for three minor factor-order and typographical adjustments relative to
`arXiv:2404.13492v1`, each paired with a compiling counterexample.

---

## Module Structure

| Module | File | Paper sections |
|:--- |:--- |:--- |
| `Papers.arxiv_2404_13492` | [`Papers/arxiv_2404_13492.lean`](Papers/arxiv_2404_13492/) | Top-level umbrella export |
| `Papers.arxiv_2404_13492.Quasideterminant` | [`Quasideterminant.lean`](Papers/arxiv_2404_13492/Quasideterminant.lean) | Appendix A (Proposition A.1, Jacobi identity, homological relations) |
| `Papers.arxiv_2404_13492.Biorthogonal` | [`Biorthogonal.lean`](Papers/arxiv_2404_13492/Biorthogonal.lean) | Section 2.1, Section 2.2 (Def. 2.2), Section 3.1 (bilinear form, Prop. 2.1, moments) |
| `Papers.arxiv_2404_13492.AdjacentToda` | [`AdjacentToda.lean`](Papers/arxiv_2404_13492/AdjacentToda.lean) | Section 2.2 (Prop. 2.3), Section 3.1 (adjacent quasi-determinants, Prop. 3.1) |
| `Papers.arxiv_2404_13492.HungryToda` | [`HungryToda.lean`](Papers/arxiv_2404_13492/HungryToda.lean) | Sections 3.2 & 3.3 (Theorems 3.2, 3.3, 3.5, 3.6; Remarks 3.4 & 3.7; Toda-I & Toda-II) |
| `Papers.arxiv_2404_13492.FiniteToda` | [`FiniteToda.lean`](Papers/arxiv_2404_13492/FiniteToda.lean) | Section 4.1 (Theorem 4.1, generalized `LR`), Section 4.2 (Algorithm 1), Section 5 (Examples 5.1 & 5.2) |
| `Papers.arxiv_2404_13492.TruncationBridge` | [`TruncationBridge.lean`](Papers/arxiv_2404_13492/TruncationBridge.lean) | Section 4.1 (polynomial-vector truncation bridge to `finiteTodaJ`) |
| `Papers.arxiv_2404_13492.MatrixWeightBenchmark` | [`MatrixWeightBenchmark.lean`](Papers/arxiv_2404_13492/MatrixWeightBenchmark.lean) | Compactly supported SPD `2 × 2` weight on `[1, 4]` and `## Formalization Notes` counterexamples |
| `Papers.arxiv_2404_13492.BlockLU` | [`BlockLU.lean`](Papers/arxiv_2404_13492/BlockLU.lean) | Section 4.2 (block `LU` existence, partial-pivot uniqueness, continuity near `1`) |
| `Papers.arxiv_2404_13492.Convergence` | [`Convergence.lean`](Papers/arxiv_2404_13492/Convergence.lean) | Section 4.2 (Theorems 4.2 & 4.3, eigenvalue recovery, global non-commutative witnesses) |
