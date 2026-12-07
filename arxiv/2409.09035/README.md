# The Reverse Order Law and the Riccati Equation (`arXiv:2409.09035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*,
`arXiv:2409.09035v1` (<https://arxiv.org/abs/2409.09035>).

## Formalization Notes

Formalization notes for Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*
(`arXiv:2409.09035v1`, <https://arxiv.org/abs/2409.09035>). All core results of the paper — the
Riccati companion diagonalization, the Schur invariant-subspace correspondence, the main SVD
characterization of `X * W * Wᴴ * W * X = Wᴴ`, the tripotent projector corollaries, the reverse
order law equivalence for `B.pinv * A.pinv`, uniqueness of the SVD parametrization, and uniqueness
of `W⁻¹` as the stabilizing Hermitian solution — hold in full generality. Below we document four
secondary statement discrepancies encountered in `arXiv:2409.09035v1`, together with their Lean 4
counterexamples and sharp amended statements (all formalized inside
`namespace Papers.arxiv_2409_09035`).

---

### 1. Equivalence of `X * W * X = W⁺` and `X * W * W^* * W * X = W^*` (`order_law.tex:53-73`, `arXiv:2409.09035v1`)

- **Source location**: Section 6 (*The Reverse Order Law*), concluding Remark (`order_law.tex:53-73`,
  `arXiv:2409.09035v1`, also mentioned in `abstract.tex:1`).
- **Note**: The remark states `X * W * X = W.pinv ↔ X * W * Wᴴ * W * X = Wᴴ` for an
  arbitrary matrix `W`. While every Riccati solution satisfies `X * W * X = W.pinv`
  (`Papers.arxiv_2409_09035.mul_self_mul_eq_pinv_of_riccati`), the companion matrix
  `[0, W; W⁺, 0]` sketched in `order_law.tex:60-72` has eigenvalues `+1` and `-1` of multiplicity
  `r = rank W` rather than splitting into distinct `± σ_i^2` eigenspaces. Consequently,
  `X * W * X = W.pinv` requires the `r × r` SVD core of `M` to be an arbitrary involution
  (`M₀ ^ 2 = I_r`), whereas the Riccati equation additionally requires `M` to be block-diagonal with
  respect to distinct singular values of `W`. Whenever `W` has at least two distinct strictly
  positive singular values, off-block involutions satisfy `X * W * X = W.pinv` without solving
  `X * W * Wᴴ * W * X = Wᴴ`.
- **Lean counterexample**: `Papers.arxiv_2409_09035.reverseOrderLaw_two_three_witness` in
  `Papers/arxiv_2409_09035/PseudoinverseEq.lean` (a `2 × 3` matrix `W` with singular values `2` and
  `1`, and an explicit `3 × 2` matrix `X` satisfying `X * W * X = W.pinv` and
  `X * W * Wᴴ * W * X ≠ Wᴴ`).
- **Amended statements**: `Papers.arxiv_2409_09035.mul_self_mul_eq_pinv_iff_svd_involution`
  (full SVD characterization of `X * W * X = W.pinv`) and
  `Papers.arxiv_2409_09035.forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq`
  (proving that `∀ X, X * W * Wᴴ * W * X = Wᴴ ↔ X * W * X = W.pinv` holds if and only if all
  strictly positive singular values of `W` are equal).

---

### 2. Dimension of Simple-Singular-Value Solution Families (`unique.tex:25-27`, `arXiv:2409.09035v1`)

- **Source location**: Section 7 (*Uniqueness of Solutions*), `unique.tex:25-27`
  (`arXiv:2409.09035v1`).
- **Note**: For `W ∈ 𝕜^{m × n}` of rank `r` with simple singular values, the remark notes
  `P_{ker W} * Y * P_{ker W^*} = 0 ↔ (P_{ker W^*}^T ⊗ P_{ker W}) vec(Y) = 0` and states that the
  solution set consists of `2^r` disjoint families of dimension `m * n - (m - r) * (n - r) =
  r * (m + n - r)`. Because two parameter matrices `Y₁, Y₂` yield the same Riccati solution iff
  `Y₁ - Y₂` lies in the kernel of `Y ↦ P_{ker W} * Y * P_{ker W^*}`, `m * n - (m - r) * (n - r)` is
  the dimension of that kernel (the fiber of redundant parameters `Y`), whereas each of the `2^r`
  disjoint affine solution families is parameterized by the image `{P_{ker W} * Y * P_{ker W^*}}`,
  which has dimension `(n - r) * (m - r)`. In particular, when `W` is square and invertible
  (`m = n = r`), each of the `2^r` families is a `0`-dimensional singleton rather than having
  dimension `r^2`.
- **Lean counterexample**: `Papers.arxiv_2409_09035.unique_dim_erratum_counterexample` in
  `Papers/arxiv_2409_09035/Uniqueness.lean` (`W = diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ`,
  where `r = 2`, the affine family dimension is `0`, and `r * (m + n - r) = 4 ≠ 0`).
- **Amended statements**: `Papers.arxiv_2409_09035.null_projector_sandwich_eq_zero_iff_kronecker`,
  `Papers.arxiv_2409_09035.finrank_range_null_projector_sandwich` (image dimension
  `(n - r) * (m - r)`), `Papers.arxiv_2409_09035.finrank_ker_null_projector_sandwich` (kernel
  dimension `m * n - (m - r) * (n - r) = r * (m + n - r)`), and
  `Papers.arxiv_2409_09035.simple_riccati_sign_families` (`2^r` pairwise disjoint affine
  translates of `LinearMap.range (nullProjectorSandwichLin W)`).

---

### 3. Hermitian and Positive/Negative-Definite Riccati Solutions (`unique.tex:29` and `solutions.tex:1-15`, `arXiv:2409.09035v1`)

- **Source location**: Section 7 (*Uniqueness of Solutions*), `unique.tex:29`, and Section 8
  (*Stabilizing and Maximal Solutions*), `solutions.tex:1-15` (`arXiv:2409.09035v1`).
- **Note**:
  1. In `unique.tex:29`, it is stated that if `W` is Hermitian then `X` is Hermitian for Hermitian
     matrices `Y`, and that `X` is positive (resp. negative) definite iff `D = I` (resp. `D = -I`)
     and `Y` restricted to `ker W` is positive (resp. negative) definite. Even for `W = I_2` and
     `Y = 0`, a non-Hermitian involution `D` on the repeated singular value `σ = 1` (such as
     `D = !![1, 1; 0, -1]`) produces a non-Hermitian Riccati solution `X = D`; and if `W` is an
     indefinite or negative-definite Hermitian matrix, `D = diag(I_r, 0)` produces `W.pinv`, which
     has negative eigenvalues and is not positive definite.
  2. In `solutions.tex:1-15`, writing `W = U * Σ * U^*` for a general Hermitian matrix `W` conflates
     the unitary spectral diagonalization `W = U * Λ * U^*` (where `Λ` is real diagonal but has
     negative entries when `W` is indefinite) with the SVD `W = U * Σ * V^*` (where `Σ ≥ 0` and
     `V = U * diag(sgn Λ)`). When `W` has eigenvalues `+s` and `-s` (`s > 0`), `σ = s` has
     multiplicity `2` in `Σ`, and a non-Hermitian involution `M` mixing the `+s` and `-s`
     eigenspaces can satisfy `Λ⁻¹ * M = M^* * Λ⁻¹`, making `X` Hermitian while `M ≠ M^*`.
     When `W` is positive semidefinite, `W` admits a unitary SVD with `V = U` and both statements
     hold cleanly once `M` is required to be Hermitian in `unique.tex:29`.
- **Lean counterexamples**:
  `Papers.arxiv_2409_09035.uniqueness_hermitian_erratum_counterexample` in
  `Papers/arxiv_2409_09035/HermitianDefiniteness.lean` and
  `Papers.arxiv_2409_09035.solutions_hermitian_decomp_erratum_counterexample` in
  `Papers/arxiv_2409_09035/Stability.lean`.
- **Amended statements**: `Papers.arxiv_2409_09035.isHermitian_riccati_of_eq_U`,
  `Papers.arxiv_2409_09035.posDef_riccati_iff_of_eq_U`, and
  `Papers.arxiv_2409_09035.negDef_riccati_iff_of_eq_U` in
  `Papers/arxiv_2409_09035/HermitianDefiniteness.lean`, and
  `Papers.arxiv_2409_09035.isHermitian_riccati_iff_of_eq_U` in
  `Papers/arxiv_2409_09035/Stability.lean`.

---

### 4. Loewner Maximality vs Stabilizing Property of `W⁻¹` (`solutions.tex:22-31`, `arXiv:2409.09035v1`)

- **Source location**: Section 8 (*Stabilizing and Maximal Solutions*), Lemma in
  `solutions.tex:22-31` (`arXiv:2409.09035v1`, also mentioned in `abstract.tex:1`).
- **Note**: For an invertible Hermitian matrix `W`, the lemma states that `X = W.pinv = W⁻¹`
  is simultaneously the maximal Hermitian solution (in the Loewner partial order `X ≼ X_{max}`) and
  the unique stabilizing Hermitian solution (`-(W^3 * X)` asymptotically stable). The stabilizing
  part holds unconditionally for **every** invertible Hermitian matrix `W`: for `X = W⁻¹`,
  `-(W^3 * W⁻¹) = -W^2` is negative definite, whereas any nontrivial involution `M ≠ I` in the SVD
  parametrization `W * X = U * M * U^*` has a nontrivial `(-1)`-eigenspace invariant under `Σ^2`,
  creating a strictly positive eigenvalue of `-(W^3 * X)`. However, Loewner maximality `X ≼ W⁻¹`
  holds if and only if `W` is positive definite: when `W` has a negative eigenvalue (for instance
  `W = diag(-2, -1)`), `X = -W⁻¹` is a Hermitian Riccati solution with `W⁻¹ - X = 2 W⁻¹ ⋡ 0`.
- **Lean counterexample**: `Papers.arxiv_2409_09035.solutions_maximal_erratum_counterexample` in
  `Papers/arxiv_2409_09035/Solutions.lean` (`W = diagonal ![-2, -1]` and `X = diagonal ![1/2, 1]`).
- **Amended statements**: `Papers.arxiv_2409_09035.isStabilizingHermitianRiccati_iff_eq_inv`
  (unconditional for all invertible Hermitian `W`),
  `Papers.arxiv_2409_09035.isMaximalHermitianRiccati_pinv_of_posDef` (for positive-definite
  `W`), and `Papers.arxiv_2409_09035.isMaximalHermitianRiccati_inv_iff_posDef` (proving
  `IsMaximalHermitianRiccati W W⁻¹ ↔ W.PosDef` for all invertible Hermitian `W`) in
  `Papers/arxiv_2409_09035/Solutions.lean`.

## Source & Attribution

- **Title**: *The Reverse Order Law and the Riccati Equation*
- **Author**: Oskar Kędzierski (Instytut Matematyki UW, Warsaw, Poland; NASK National Research
  Institute, Warsaw, Poland)
- **Copyright**: Copyright © 2024 Oskar Kędzierski, retained under the Creative Commons Attribution
  4.0 International license.
- **Source**: <https://arxiv.org/abs/2409.09035> (formalized version: `arXiv:2409.09035v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties of
  any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of
  the `CC BY 4.0` legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2409_09035.lean`
  and `Papers/arxiv_2409_09035/`, together with this `README.md`, constitute an
  AI-generated formalization adapted from the `arXiv:2409.09035v1` preprint. Mathematical
  definitions, theorems, proofs, and concrete examples have been translated into Lean 4, with
  minor statement adjustments documented in `## Formalization Notes`. No endorsement by, or affiliation with,
  the original author or copyright holder is implied.

## Mathematical Scope & Verification Status

All compiled sections of `arXiv:2409.09035v1` (Sections 1–9) are formalized in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported
megatheorems, and zero open-conjecture hypotheses. All paper declarations reside in
`namespace Papers.arxiv_2409_09035`, stated directly on the canonical carriers `Matrix.UnitarySVD`
and `Matrix.pinv`:

1. **Rectangular SVD and Moore–Penrose projectors (`PaperLib/Analysis/Matrix/`)**:
   `PaperLib/Analysis/Matrix/RectangularSVD.lean` (unitary singular value decomposition
   `W = U * Σ * Vᴴ` over `[RCLike 𝕜]`, uniqueness of singular values, Moore–Penrose SVD formula,
   positive-semidefinite self-SVD) and `PaperLib/Analysis/Matrix/PseudoinverseProjectors.lean`
   (orthogonal projection matrices onto fundamental subspaces, Gram eigenspaces, and PSD cubic
   idempotency / projection commutation).
2. **Riccati companion matrix, Schur invariant-subspace correspondence, and full analytic solution**
   (Sections 1, 3, 4, 5): periodicity `(X * W) ^ N * Wᴴ * (W * X) ^ N = Wᴴ`, diagonalizability of
   the `(m + n) × (m + n)` companion matrix `riccatiCompanion W`, invariant-subspace eigenspace
   dimension decomposition, one-to-one correspondence (`Equiv`) between solutions of
   `X * W * Wᴴ * W * X = Wᴴ` and `m`-dimensional `(riccatiCompanion W)`-invariant subspaces
   projecting onto `𝕜^m`, complete SVD solution formula
   `X = V * Σ⁺ * M * Uᴴ + (1 - W.pinv * W) * Y * (1 - W * W.pinv)` with `IsRiccatiBlockDiag D W M`,
   `X * W * X = W.pinv`, and tripotency `(W * X) ^ 3 = W * X`, `(X * W) ^ 3 = X * W`.
3. **Reverse order law, uniqueness, stabilizing/maximal Hermitian solutions, and examples**
   (Sections 2, 6–9): equivalence between `(A * B).pinv = B.pinv * A.pinv`, Greville's projector
   commutator equation, and the Riccati equation for `B.pinv * A.pinv`; lowest-rank Riccati
   solutions (`W * X * W = X.pinv ↔ range Wᴴ = range X`); uniqueness of `(M, P_{ker W} * Y * P_{ker W*})`;
   `2 ^ r` disjoint simple-singular-value affine solution families; uniqueness of `W⁻¹` as the
   stabilizing Hermitian solution for every invertible Hermitian `W`; Loewner maximality of `W.pinv`
   for positive-definite `W` (and iff `W.PosDef` among invertible Hermitian `W`); and explicit
   finite-matrix examples for every phenomenon in Section 9.

Where a secondary remark or auxiliary hypothesis in `arXiv:2409.09035v1` requires refinement (such
as distinguishing positive-semidefinite `D.V = D.U` from indefinite Hermitian `W`, distinguishing
the affine family dimension `(n - r)(m - r)` from the null-sandwich kernel dimension
`mn - (m - r)(n - r)`, and characterizing when `X * W * X = W.pinv` implies the Riccati equation),
both a concrete counterexample and the sharp amended theorem are proved; see `## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations below are in `namespace Papers.arxiv_2409_09035` (while canonical carriers
live in `PaperLib/Analysis/Matrix/RectangularSVD.lean` and
`PaperLib/Analysis/Matrix/PseudoinverseProjectors.lean`).

| Paper Section (`arXiv:2409.09035v1`) | Source TeX | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 Introduction & §3 Companion | `introduction.tex`, `prelim.tex` | `Papers/arxiv_2409_09035/Companion.lean` | `riccati_pow_periodicity`, `riccatiCompanion`, `riccatiCompanion_nonzero_eigenpair`, `riccatiCompanionEigenbasis`, `iSup_eigenspace_riccatiCompanion_eq_top` |
| §2 Notation & §6 Greville | `notation.tex`, `order_law.tex` | `Papers/arxiv_2409_09035/Greville.lean` (plus `PaperLib/Analysis/Matrix/*.lean`) | `Matrix.UnitarySVD`, `Matrix.pinv`, `greville_of_pinv_mul_eq_pinv_mul_pinv`, `riccati_of_greville`, `pinv_mul_eq_pinv_mul_pinv_iff_riccati`, `pinv_mul_eq_pinv_mul_pinv_iff_greville` |
| §3 Preliminaries | `prelim.tex` | `Papers/arxiv_2409_09035/Prelims.lean` | `invariant_subspace_riccatiCompanion_eigenspace_finrank`, `rank_pinv_mul_pinv`, `equal_ranks` |
| §4 Schur Trick | `schur.tex` | `Papers/arxiv_2409_09035/SchurTrick.lean` | `riccati_iff_riccatiCompanion_mul_fromRows`, `riccatiEquivInvariantSubspace`, `riccatiEquivInvariantSubspace_symm_eq_mul_inv` |
| §5 Main Result (Core) | `riccati.tex` | `Papers/arxiv_2409_09035/MainResultCore.lean` | `riccati_pinv`, `IsRiccatiBlockDiag`, `riccati_iff_exists_svd_blockDiag` |
| §5 Main Result (Corollaries) | `riccati.tex` | `Papers/arxiv_2409_09035/MainResult.lean` | `riccati_iff_exists_orthogonal_projection_soln`, `isRiccatiBlockDiag_block_involutive`, `fromRows_riccati_basis_inv`, `mul_self_mul_eq_pinv_of_riccati`, `riccati_tripotent_and_projectors`, `riccati_iff_exists_sign_diagonal_of_simple` |
| §6 The Reverse Order Law | `order_law.tex` | `Papers/arxiv_2409_09035/ReverseOrderLaw.lean` | `lowest_rank_riccati_iff_range_eq`, `lowest_rank_riccati_iff_rank_eq`, `lowest_rank_riccati_svd_tfae`, `riccati_pinv_mul_identities`, `rev_order_law_riccati_and_svd_form` |
| §6 Concluding Remark (Repaired) | `order_law.tex` | `Papers/arxiv_2409_09035/PseudoinverseEq.lean` | `mul_self_mul_eq_pinv_iff_svd_involution`, `forall_riccati_iff_mul_self_mul_eq_pinv_iff_singularValues_eq`, `reverseOrderLaw_two_three_witness` |
| §7 Uniqueness & Dimensions | `unique.tex` | `Papers/arxiv_2409_09035/Uniqueness.lean` | `riccati_soln_unique`, `riccati_pinv_mul_unique_params`, `null_projector_sandwich_eq_zero_iff_kronecker`, `finrank_range_null_projector_sandwich`, `finrank_ker_null_projector_sandwich`, `simple_riccati_sign_families` |
| §7 Hermitian & Definiteness | `unique.tex` | `Papers/arxiv_2409_09035/HermitianDefiniteness.lean` | `isHermitian_riccati_of_eq_U`, `posDef_riccati_iff_of_eq_U`, `negDef_riccati_iff_of_eq_U`, `uniqueness_hermitian_erratum_counterexample` |
| §8 Stability & Hermitian Diag. | `solutions.tex` | `Papers/arxiv_2409_09035/Stability.lean` | `rclikeToComplex`, `IsAsymptoticallyStable`, `IsMaximalHermitianRiccati`, `IsStabilizingHermitianRiccati`, `isHermitian_riccati_iff_of_eq_U`, `pinv_eq_inv_of_isUnit`, `solutions_hermitian_decomp_erratum_counterexample` |
| §8 Stabilizing & Maximal | `solutions.tex` | `Papers/arxiv_2409_09035/Solutions.lean` | `isStabilizingHermitianRiccati_iff_eq_inv`, `isMaximalHermitianRiccati_pinv_of_posDef`, `isMaximalHermitianRiccati_inv_iff_posDef`, `solutions_maximal_erratum_counterexample` |
| §9 Examples | `matlab.tex` | `Papers/arxiv_2409_09035/Examples.lean` | `example_riccati_tripotent_not_idempotent`, `riccati_of_mem_unitaryGroup_of_sq_eq_one`, `example_unitary_nonHermitian_mul`, `example_range_pinv_mul_ne`, `range_pinv_mul_pinv_eq_of_surjective_conjTranspose`, `example_range_pinv_eq_not_rev_order` |
