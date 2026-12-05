module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doulaye Dembele, "A Power Method for
   Computing Singular Value Decomposition", arXiv:2410.23999v3, https://arxiv.org/abs/2410.23999v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# SVD Foundations and Linear-Algebraic Background (Section 1)

Formalization under standard Lean axioms of Section 1 (§1.1–§1.6) of
Doulaye Dembélé, *A Power Method for Computing Singular Value Decomposition*
(`arXiv:2410.23999`, `psvd3.tex`, lines 77–398):

1. **Computing the SVD (§1.1)**: full and ordered thin SVD representations (`n ≤ m`),
   simultaneous sign-flip symmetry `(-U, -W)`, rank-one outer-product expansion and singular-vector
   orthonormality, rank-counting characterizations, and the reconstruction percentage rate.
2. **Eigenvalue decomposition of `Xᵀ * X` (§1.2)**: spectral existence and rank-one expansion of
   `Xᵀ * X`, sign-flip symmetry `-V`, and Perron–Frobenius nonnegativity/positivity bridges.
3. **SVD–EVD correspondence (§1.3)**: forward `Xᵀ * X = W D² Wᵀ`, diagonal recovery
   `(X W)ᵀ (X W) = Λ`, `U = X W Λ⁻¹/²` (and columnwise scaling), plus the converse EVD-to-SVD
   construction when all eigenvalues of `Xᵀ * X` are strictly positive.
4. **Bidiagonalization, Householder QR, Rayleigh–Ritz, Krylov matrices, and normal equations
   (§1.4–§1.5)**: Householder upper bidiagonalization `X = U₁ B V₁ᵀ`, real full and thin QR
   factorizations on `X` and `Xᵀ * X`, Rayleigh quotient eigenvalue sandwich and extremum
   attainment, Krylov column matrix recurrence and subspace identification, and least-squares
   equivalence with the normal equations.
5. **Probabilistic SVD algebraic identities (§1.6)**: orthogonal range projection `Q Z = Q Qᵀ X`,
   range-containment equivalence, Pythagorean Frobenius decomposition, composite SVD via `Q`,
   and subspace power amplification `(X Xᵀ)^q X = U D^(2q+1) Wᵀ` with sketching matrix `Ω`.
6. **Concrete `Fin 2` / `Fin 3` sanity checks**: explicit verification of reconstruction rates,
   Rayleigh quotients, Krylov matrices, bidirectional `3 × 2` SVD–EVD correspondence, and power
   amplification.

## Source correspondence

Corresponds to `psvd3.tex`, Section 1:
- §1.1 (`lines 175–218`, `eq-svd`, `eq-svd2`, `eq-svd-reconstr`): `exists_fullSVD_matrix`,
  `canonicalFullSVD_spec`, `thinSVDOfLe`, `exists_thinSVD_of_le`, `isFullSVD_neg`,
  `isCompactSVD_neg`, `isOrderedThinSVD_neg`, `vecMulVec_neg_neg`, `svd_eq_sum_vecMulVec`,
  `compactSVD_pos_iff_lt_rank_of_antitone`, `compactSVD_card_pos_eq_rank`,
  `rank_eq_iff_forall_pos_of_compactSVD`, `svdReconstRate`, and its API.
- §1.2 (`lines 219–256`, `eq-eigen`, `eq-eigen2a`): `exists_evd_transpose_mul_self`,
  `evd_eq_sum_vecMulVec`, `transpose_mul_self_eq_sum_vecMulVec`,
  `dotProduct_col_orthogonalGroup`, `evd_neg_symmetry`, `perronFrobenius_nonneg`,
  `perronFrobenius_transpose_mul_self_of_nonneg`, `perronFrobenius_pos`,
  `perronFrobenius_transpose_mul_self_of_pos`, `mulVec_neg_of_nonpos`,
  `exists_sign_eigenvector_pos_of_pos`.
- §1.3 (`lines 257–278`, `eq-svd-eigen`): `transpose_mul_self_eq_mul_sq_mul_transpose`,
  `svd_to_evd_correspondence`, `compactSVD_col_U_eq_inv_smul_mulVec`,
  `compactSVD_U_eq_mul_diagonal_inv`, `evd_to_compactSVD`, `evd_to_orderedThinSVD`.
- §1.4 (`lines 279–295`): `exists_orthogonal_upperBidiagonal`, `exists_real_qr`,
  `exists_real_thin_qr`, `exists_real_qr_transpose_mul_self`.
- §1.5 (`lines 297–339`): `rayleighQuotient`, `dotProduct_mulVec_between_iInf_iSup`,
  `rayleighQuotient_mem_Icc`, `rayleighQuotient_unit_mem_Icc`,
  `exists_unit_rayleighQuotient_eq_iInf`, `exists_unit_rayleighQuotient_eq_iSup`,
  `krylovMatrix`, `krylovMatrix_col`, `krylovMatrix_col_succ`, `range_toEuclideanLin_krylovMatrix`,
  `span_cols_krylovMatrix`, `isSymm_transpose_mul_self`,
  `isLeastSquaresSol_iff_normal_mulVec_real`, `isLeastSquaresSol_tfae_real`.
- §1.6 (`lines 340–398`, `eq-proba-svd-a`, `eq-proba-svd`):
  `orthogonalProj_mul_eq_self_iff_range_le`, `mul_transpose_mul_eq_self_iff`,
  `transpose_sub_orthogonalProj_mul_eq_zero`, `frobenius_sq_eq_proj_add_residual`,
  `isCompactSVD_mul_of_range_proj`, `pow_self_mul_transpose_mul_of_compactSVD`,
  `pow_self_mul_transpose_mul_mul_of_compactSVD`, `pow_self_mul_transpose_mul_of_fullSVD`,
  `pow_self_mul_transpose_mul_mul_of_fullSVD`.

-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2410_23999

/-! ### §1.1 Computing the SVD -/

section Section1_1

/-- Existence of a full ordered orthogonal singular value decomposition `X = U * D * Wᵀ` for any
real `m × n` matrix `X`. -/
theorem exists_fullSVD_matrix {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : Matrix.FullSVD m n, D.IsFullSVD X :=
  Matrix.exists_fullSVD X

/-- Unpacked full SVD characterization of `Matrix.canonicalFullSVD X`. -/
theorem canonicalFullSVD_spec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    let D := Matrix.canonicalFullSVD X
    D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ j, 0 ≤ D.s j) ∧ Antitone D.s ∧ X = D.U * D.sigmaMatrix * D.Vᵀ := by
  have h := Matrix.isFullSVD_canonicalFullSVD X
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Canonical ordered thin SVD of size `m × n` with inner rank `n` under `n ≤ m`. -/
noncomputable def thinSVDOfLe {m n : ℕ} (hnm : n ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix.CompactSVD m n n :=
  (Matrix.canonicalThinSVD X).castRank (min_eq_right hnm)

/-- Definitional formula for `thinSVDOfLe`. -/
theorem thinSVDOfLe_def {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    thinSVDOfLe hnm X = (Matrix.canonicalThinSVD X).castRank (min_eq_right hnm) := rfl

/-- `thinSVDOfLe hnm X` is a compact SVD of `X`. -/
theorem isCompactSVD_thinSVDOfLe {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    (thinSVDOfLe hnm X).IsCompactSVD X :=
  (Matrix.isOrderedThinSVD_canonicalThinSVD X).1.castRank (min_eq_right hnm)

/-- The singular values of `thinSVDOfLe hnm X` are ordered nonincreasingly. -/
theorem antitone_thinSVDOfLe_s {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (thinSVDOfLe hnm X).s :=
  fun _ _ hij ↦ (Matrix.isOrderedThinSVD_canonicalThinSVD X).2 hij

/-- The right singular vector factor `(thinSVDOfLe hnm X).V` is an orthogonal `n × n` matrix. -/
theorem thinSVDOfLe_V_mem_orthogonalGroup {m n : ℕ} (hnm : n ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (thinSVDOfLe hnm X).V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
    (Matrix.isOrthonormalCols_iff.mp (isCompactSVD_thinSVDOfLe hnm X).2.1)

/-- Existence of an ordered thin SVD `X = D.U * diagonal D.s * D.Vᵀ` with `D.Uᵀ * D.U = 1` and
`D.V ∈ O(n)` whenever `n ≤ m`. -/
theorem exists_thinSVD_of_le {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : Matrix.CompactSVD m n n,
      D.IsCompactSVD X ∧ Antitone D.s ∧ D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨thinSVDOfLe hnm X, isCompactSVD_thinSVDOfLe hnm X, antitone_thinSVDOfLe_s hnm X,
    thinSVDOfLe_V_mem_orthogonalGroup hnm X⟩

private lemma neg_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    -Q ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ ⊢; simp [hQ]

/-- Negating a matrix with orthonormal columns preserves column orthonormality. -/
theorem neg_isOrthonormalCols {p q : ℕ} {Q : Matrix (Fin p) (Fin q) ℝ}
    (hQ : Q.IsOrthonormalCols) : (-Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢; simp [hQ]

/-- Simultaneous sign flip of both singular vector matrices of a full SVD remains a full SVD. -/
theorem isFullSVD_neg {m n : ℕ} {D : Matrix.FullSVD m n} {X : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsFullSVD X) :
    (⟨-D.U, D.s, -D.V⟩ : Matrix.FullSVD m n).IsFullSVD X := by
  refine ⟨neg_mem_orthogonalGroup hD.1, neg_mem_orthogonalGroup hD.2.1, hD.2.2.1, hD.2.2.2.1, ?_⟩
  rw [Matrix.FullSVD.eval_def]
  have hsig : (⟨-D.U, D.s, -D.V⟩ : Matrix.FullSVD m n).sigmaMatrix = D.sigmaMatrix := by
    ext i j; rfl
  rw [hsig]
  dsimp only
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact hD.2.2.2.2

/-- Simultaneous sign flip `(-U, -V)` preserves `CompactSVD.IsCompactSVD`. -/
theorem isCompactSVD_neg {m n r : ℕ} {D : Matrix.CompactSVD m n r} {X : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsCompactSVD X) :
    (⟨-D.U, D.s, -D.V⟩ : Matrix.CompactSVD m n r).IsCompactSVD X :=
  ⟨neg_isOrthonormalCols hD.1, neg_isOrthonormalCols hD.2.1, hD.2.2.1,
    by simpa [Matrix.CompactSVD.eval_def] using hD.2.2.2⟩

/-- Simultaneous sign flip `(-U, -V)` preserves `CompactSVD.IsOrderedThinSVD`. -/
theorem isOrderedThinSVD_neg {m n : ℕ} {D : Matrix.CompactSVD m n (min m n)}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsOrderedThinSVD X) :
    (⟨-D.U, D.s, -D.V⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD X :=
  ⟨isCompactSVD_neg hD.1, hD.2⟩

/-- Outer product invariance under simultaneous vector sign flip: `(-u) ⊗ᵥ (-w) = u ⊗ᵥ w`. -/
theorem vecMulVec_neg_neg {p q : ℕ} (u : Fin p → ℝ) (w : Fin q → ℝ) :
    Matrix.vecMulVec (-u) (-w) = Matrix.vecMulVec u w := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- Rank-one outer-product expansion `X = ∑ j, s_j • (u_j ⊗ w_j)` from a compact SVD. -/
theorem svd_eq_sum_vecMulVec {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    X = ∑ j : Fin r, D.s j • Matrix.vecMulVec (fun i ↦ D.U i j) (fun k ↦ D.V k j) :=
  hD.eq_sum_smul_vecMulVec

/-- Orthonormality of the left singular vectors: `u_k ⬝ᵥ u_j = 1` if `k = j`, else `0`. -/
theorem dotProduct_col_U_eq_ite {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (k j : Fin r) :
    dotProduct (fun i ↦ D.U i k) (fun i ↦ D.U i j) = if k = j then 1 else 0 :=
  hD.dotProduct_col_U k j

/-- Orthonormality of the right singular vectors: `w_k ⬝ᵥ w_j = 1` if `k = j`, else `0`. -/
theorem dotProduct_col_V_eq_ite {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (k j : Fin r) :
    dotProduct (fun i ↦ D.V i k) (fun i ↦ D.V i j) = if k = j then 1 else 0 :=
  hD.dotProduct_col_V k j

/-- For an ordered thin SVD of inner size `n` (automatically `n ≤ m`),
`0 < D.s j ↔ (j : ℕ) < X.rank`. -/
theorem compactSVD_pos_iff_lt_rank_of_antitone {m n : ℕ} {D : Matrix.CompactSVD m n n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (hs : Antitone D.s) (j : Fin n) :
    0 < D.s j ↔ (j : ℕ) < X.rank := by
  have hord : (D.castRank (min_eq_right hD.1.le_of_fin).symm).IsOrderedThinSVD X :=
    ⟨hD.castRank _, fun _ _ hab ↦ hs hab⟩
  simpa using hord.singularValues_pos_iff_lt_rank (Fin.cast (min_eq_right hD.1.le_of_fin).symm j)

/-- For any compact SVD `D` of inner dimension `n`, the count of positive singular values equals
`X.rank`. -/
theorem compactSVD_card_pos_eq_rank {m n : ℕ} {D : Matrix.CompactSVD m n n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    (Finset.univ.filter fun j : Fin n ↦ 0 < D.s j).card = X.rank := by
  have hU_gram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hV_gram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hrank : X.rank = (Matrix.diagonal D.s).rank := by
    let M := Matrix.diagonal D.s * D.Vᵀ
    have h1 : (D.U * M).rank = M.rank :=
      le_antisymm (Matrix.rank_mul_le_right D.U M)
        (by simpa only [← Matrix.mul_assoc, hU_gram, Matrix.one_mul] using
          Matrix.rank_mul_le_right D.Uᵀ (D.U * M))
    have h2 : M.rank = (Matrix.diagonal D.s).rank :=
      le_antisymm (Matrix.rank_mul_le_left (Matrix.diagonal D.s) D.Vᵀ)
        (by simpa only [M, Matrix.mul_assoc, hV_gram, Matrix.mul_one] using
          Matrix.rank_mul_le_left M D.V)
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
    exact h1.trans h2
  rw [hrank, Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1; ext j; simp [ne_comm, (hD.2.2.1 j).lt_iff_ne]

/-- Full column rank characterization via thin SVD: `X.rank = n ↔ ∀ j : Fin n, 0 < D.s j`. -/
theorem rank_eq_iff_forall_pos_of_compactSVD {m n : ℕ} {D : Matrix.CompactSVD m n n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    X.rank = n ↔ ∀ j : Fin n, 0 < D.s j := by
  rw [← compactSVD_card_pos_eq_rank hD]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ 0 < D.s j).card =
      (Finset.univ : Finset (Fin n)).card ↔ ∀ j : Fin n, 0 < D.s j := by
    rw [Finset.card_filter_eq_iff]; simp
  simpa only [Finset.card_fin] using hcard

/-- Percentage of the sum of singular values captured by the leading `r` terms:
`100 * (∑ j < r, d j) / (∑ j, d j)` (returning `0` when the total sum is `0`). -/
noncomputable def svdReconstRate {n : ℕ} (d : Fin n → ℝ) (r : ℕ) : ℝ :=
  100 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r), d j) / ∑ j : Fin n, d j

/-- Definitional expansion of `svdReconstRate`. -/
theorem svdReconstRate_def {n : ℕ} (d : Fin n → ℝ) (r : ℕ) :
    svdReconstRate d r =
      100 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < r), d j) /
        ∑ j : Fin n, d j := rfl

/-- Retaining `0` singular values gives reconstruction percentage `0`. -/
@[simp, grind =]
theorem svdReconstRate_zero {n : ℕ} (d : Fin n → ℝ) : svdReconstRate d 0 = 0 := by
  simp [svdReconstRate]

/-- For nonnegative singular values `d`, `0 ≤ svdReconstRate d r`. -/
theorem svdReconstRate_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) (r : ℕ) :
    0 ≤ svdReconstRate d r :=
  div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ hd j))
    (Finset.sum_nonneg fun j _ ↦ hd j)

/-- For nonnegative singular values `d`, `svdReconstRate d r ≤ 100`. -/
theorem svdReconstRate_le_hundred {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) (r : ℕ) :
    svdReconstRate d r ≤ 100 := by
  rw [svdReconstRate_def]
  have hden : 0 ≤ ∑ j : Fin n, d j := Finset.sum_nonneg fun j _ ↦ hd j
  rcases hden.eq_or_lt with h0 | hpos
  · have hz : ∑ j : Fin n, d j = 0 := h0.symm
    rw [hz, div_zero]; norm_num
  · rw [div_le_iff₀ hpos]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j : Fin n ↦ (j : ℕ) < r) Finset.univ) (fun j _ _ ↦ hd j)
    nlinarith

/-- Monotonicity of `svdReconstRate` in the truncation rank `r` when `0 ≤ d`. -/
theorem svdReconstRate_mono {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    svdReconstRate d r₁ ≤ svdReconstRate d r₂ := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Finset.sum_nonneg fun j _ ↦ hd j)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans_le hr)
    (fun j _ _ ↦ hd j)

/-- Retaining `r ≥ n` terms gives `100%` reconstruction whenever `0 < ∑ j, d j`. -/
theorem svdReconstRate_eq_hundred_of_le {n : ℕ} {d : Fin n → ℝ} (hd : 0 < ∑ j, d j)
    {r : ℕ} (hr : n ≤ r) :
    svdReconstRate d r = 100 := by
  rw [svdReconstRate_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < r) = Finset.univ := by
    ext j; simp [j.2.trans_le hr]
  rw [hfilt]; field_simp [hd.ne']

/-- Full-rank truncation `r = n` gives `100%` reconstruction whenever `0 < ∑ j, d j`. -/
theorem svdReconstRate_full {n : ℕ} {d : Fin n → ℝ} (hd : 0 < ∑ j, d j) :
    svdReconstRate d n = 100 :=
  svdReconstRate_eq_hundred_of_le hd le_rfl

/-- For any compact SVD `D` of a nonzero matrix `X`, `0 < ∑ j, D.s j` and full retention
achieves `svdReconstRate D.s r = 100`. -/
theorem svdReconstRate_full_of_compactSVD_ne_zero {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (hX : X ≠ 0) :
    0 < ∑ j, D.s j ∧ svdReconstRate D.s r = 100 := by
  have hsq_pos : 0 < ∑ j : Fin r, D.s j ^ 2 := by
    rw [hD.sum_sq_eq_sum_sq_entries]
    obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra h0; push Not at h0; exact hX (Matrix.ext h0)
    have h1 := Finset.single_le_sum (fun c _ ↦ sq_nonneg (X i c)) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun a : Fin m ↦ ∑ c : Fin n, X a c ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (X a c)) (Finset.mem_univ i)
    linarith [sq_pos_of_ne_zero hij]
  have hsum_pos : 0 < ∑ j : Fin r, D.s j := by
    by_contra hle
    have hz := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ ↦ hD.2.2.1 j)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hD.2.2.1 k)).mp hz
    have hsq0 : ∑ j : Fin r, D.s j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hall j hj]
    linarith
  exact ⟨hsum_pos, svdReconstRate_full hsum_pos⟩

end Section1_1

/-! ### §1.2 Eigenvalue Decomposition of `Xᵀ * X` -/

section Section1_2

/-- Spectral theorem EVD of `Xᵀ * X` for any `m × n` real matrix `X`: there exist an orthogonal
matrix `V ∈ O(n)` and nonincreasing nonnegative eigenvalues `Λ` with `Xᵀ * X = V * diag(Λ) * Vᵀ`. -/
theorem exists_evd_transpose_mul_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (Λ : Fin n → ℝ),
      V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ j, 0 ≤ Λ j) ∧ Antitone Λ ∧
      Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ := by
  let S : Matrix (Fin n) (Fin n) ℝ := Xᵀ * X
  have hS_psd : S.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hS : S.IsHermitian := hS_psd.isHermitian
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U.submatrix id (e ∘ c.symm)
  let Λ : Fin n → ℝ := hS.eigenvalues₀ ∘ c.symm
  have hUU : Uᵀ * U = 1 := by
    have hmul := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa only [U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hij := congrFun (congrFun hUU (e (c.symm i))) (e (c.symm j))
    simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Function.comp_apply, e.apply_eq_iff_eq, c.symm.apply_eq_iff_eq] using hij
  have hEVD : S = V * Matrix.diagonal Λ * Vᵀ := by
    have hspec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
      conv_lhs => rw [hS.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
      rfl
    rw [hspec]
    ext i k
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, V,
      Matrix.submatrix_apply, id_eq, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    symm
    refine Fintype.sum_equiv (c.symm.trans e) _ _ fun j ↦ ?_
    simp only [Equiv.trans_apply, Λ, Function.comp_apply]
    dsimp only [e]
    rw [hS.eigenvalues_apply_equivOfCardEq (c.symm j)]
  exact ⟨V, Λ, hV_mem, fun j ↦ hS_psd.eigenvalues₀_nonneg (c.symm j),
    fun _ _ hij ↦ hS.eigenvalues₀_antitone (show (c.symm _ : ℕ) ≤ _ from hij), hEVD⟩

/-- Rank-one spectral expansion `S = ∑ j, Λ j • (v_j ⊗ᵥ v_j)` from `S = V * diagonal Λ * Vᵀ`. -/
theorem evd_eq_sum_vecMulVec {n : ℕ} {S V : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hS : S = V * Matrix.diagonal Λ * Vᵀ) :
    S = ∑ j : Fin n, Λ j • Matrix.vecMulVec (fun i ↦ V i j) (fun k ↦ V k j) := by
  ext i k; rw [hS]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-one spectral expansion of `Xᵀ * X` from an EVD `Xᵀ * X = V * diagonal Λ * Vᵀ`. -/
theorem transpose_mul_self_eq_sum_vecMulVec {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hEVD : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ) :
    Xᵀ * X = ∑ j : Fin n, Λ j • Matrix.vecMulVec (fun i ↦ V i j) (fun k ↦ V k j) :=
  evd_eq_sum_vecMulVec hEVD

/-- Columns of an orthogonal matrix `V ∈ O(n)` form an orthonormal system in `Fin n → ℝ`. -/
theorem dotProduct_col_orthogonalGroup {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (k j : Fin n) :
    dotProduct (fun i ↦ V i k) (fun i ↦ V i j) = if k = j then 1 else 0 := by
  have hgram := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using
    congrFun (congrFun hgram k) j

/-- EVD sign-flip symmetry: `(-V) * D * (-V)ᵀ = V * D * Vᵀ`. -/
theorem evd_neg_symmetry {n : ℕ} (V D : Matrix (Fin n) (Fin n) ℝ) :
    (-V) * D * (-V)ᵀ = V * D * Vᵀ := by
  simp [Matrix.transpose_neg]

/-- Perron–Frobenius theorem for entrywise nonnegative square matrices. -/
theorem perronFrobenius_nonneg {n : ℕ} [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) :
    ∃ r : ℝ, 0 ≤ r ∧
      spectralRadius ℂ (S.map (↑) : Matrix (Fin n) (Fin n) ℂ) = ENNReal.ofReal r ∧
      ∃ v : Fin n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ S *ᵥ v = r • v :=
  Matrix.exists_mulVec_eq_smul_of_nonneg hS

/-- Perron–Frobenius theorem applied to `Xᵀ * X` when `X` is entrywise nonnegative. -/
theorem perronFrobenius_transpose_mul_self_of_nonneg {m n : ℕ} [NeZero n]
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : ∀ i j, 0 ≤ X i j) :
    ∃ r : ℝ, 0 ≤ r ∧
      spectralRadius ℂ (((Xᵀ * X).map (↑)) : Matrix (Fin n) (Fin n) ℂ) = ENNReal.ofReal r ∧
      ∃ v : Fin n → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ (Xᵀ * X) *ᵥ v = r • v :=
  Matrix.exists_mulVec_eq_smul_of_nonneg fun i j ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX k i) (hX k j)

/-- Perron–Frobenius theorem for entrywise strictly positive square matrices. -/
theorem perronFrobenius_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i j, 0 < S i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ S *ᵥ v = r • v :=
  Matrix.exists_mulVec_eq_smul_of_pos hS

/-- Perron–Frobenius theorem applied to `Xᵀ * X` when `0 < m` and `X` is entrywise positive. -/
theorem perronFrobenius_transpose_mul_self_of_pos {m n : ℕ} [NeZero m]
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : ∀ i j, 0 < X i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (Xᵀ * X) *ᵥ v = r • v :=
  Matrix.exists_mulVec_eq_smul_of_pos fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hX k i) (hX k j)) Finset.univ_nonempty

/-- Sign-flip observation: if `w ≤ 0` is an eigenvector of `S`, then `-w ≥ 0` is an eigenvector
for the same eigenvalue. -/
theorem mulVec_neg_of_nonpos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {w : Fin n → ℝ} (hw : S *ᵥ w = r • w) (hle : w ≤ 0) :
    0 ≤ -w ∧ S *ᵥ (-w) = r • (-w) :=
  ⟨neg_nonneg.mpr hle, by rw [Matrix.mulVec_neg, hw, smul_neg]⟩

/-- For an entrywise strictly positive matrix `S`, any nonzero eigenvector `w` for the Perron root
satisfies either `∀ i, 0 < w i` or `∀ i, 0 < (-w) i`. -/
theorem exists_sign_eigenvector_pos_of_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, 0 < S i j) {r : ℝ} {v w : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (hSv : S *ᵥ v = r • v)
    (hw0 : w ≠ 0) (hSw : S *ᵥ w = r • w) :
    (∀ i, 0 < w i) ∨ (∀ i, 0 < (-w) i) := by
  obtain ⟨c, rfl⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hS hv hSv hSw
  have hc : c ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · exact Or.inr fun i ↦ by
      rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← neg_mul]
      exact mul_pos (neg_pos.mpr hlt) (hv i)
  · exact Or.inl fun i ↦ mul_pos hgt (hv i)

end Section1_2

/-! ### §1.3 SVD and EVD Correspondence -/

section Section1_3

/-- From any compact SVD `X = U * diag(D.s) * Vᵀ`, the Gram matrix factors as
`Xᵀ * X = V * (diag(D.s) * diag(D.s)) * Vᵀ = V * diag(D.s ^ 2) * Vᵀ`. -/
theorem transpose_mul_self_eq_mul_sq_mul_transpose {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    Xᵀ * X = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ ∧
      Xᵀ * X = D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have h₁ : Xᵀ * X = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
    rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨h₁, ?_⟩
  rw [h₁, Matrix.diagonal_mul_diagonal]
  congr 3; funext j; exact (sq (D.s j)).symm

/-- Direct SVD-to-EVD correspondence: given a compact SVD `D` of `X` of inner rank `n`, setting
`V := D.V` and `Λ := fun j ↦ D.s j ^ 2` gives an orthogonal EVD of `Xᵀ * X`, `(X * V)ᵀ * (X * V) =
diagonal Λ`, and `D.U * diagonal D.s = X * V`. -/
theorem svd_to_evd_correspondence {m n : ℕ} {D : Matrix.CompactSVD m n n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) :
    let V := D.V
    let Λ : Fin n → ℝ := fun j ↦ D.s j ^ 2
    V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ j, 0 ≤ Λ j) ∧
      Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ ∧
      (X * V)ᵀ * (X * V) = Matrix.diagonal Λ ∧
      (∀ j, ((X * V)ᵀ * (X * V)) j j = Λ j) ∧
      D.U * Matrix.diagonal D.s = X * V := by
  intro V Λ
  have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.2.1)
  have hV_left : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hEVD : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ :=
    (transpose_mul_self_eq_mul_sq_mul_transpose hD).2
  have hXV : (X * V)ᵀ * (X * V) = Matrix.diagonal Λ := by
    calc (X * V)ᵀ * (X * V)
        = Vᵀ * (Xᵀ * X) * V := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Vᵀ * V) * Matrix.diagonal Λ * (Vᵀ * V) := by
          rw [hEVD]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal Λ := by rw [hV_left, Matrix.one_mul, Matrix.mul_one]
  have hUdiag : D.U * Matrix.diagonal D.s = X * V := by
    calc D.U * Matrix.diagonal D.s
        = D.U * Matrix.diagonal D.s * (Vᵀ * V) := by rw [hV_left, Matrix.mul_one]
      _ = (D.U * Matrix.diagonal D.s * Vᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = X * V := by rw [← Matrix.CompactSVD.eval_def, ← hD.2.2.2]
  exact ⟨hV, fun j ↦ sq_nonneg (D.s j), hEVD, hXV,
    fun j ↦ by rw [hXV, Matrix.diagonal_apply_eq], hUdiag⟩

/-- Columnwise recovery `u_j = (s_j)⁻¹ • (X *ᵥ v_j)` whenever `0 < D.s j`. -/
theorem compactSVD_col_U_eq_inv_smul_mulVec {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) {j : Fin r} (hj : 0 < D.s j) :
    (fun i ↦ D.U i j) = (D.s j)⁻¹ • (X *ᵥ (fun k ↦ D.V k j)) := by
  rw [hD.mulVec_col_V j, inv_smul_smul₀ hj.ne']

/-- Full matrix recovery `D.U = X * D.V * diagonal (fun j ↦ (D.s j)⁻¹)` when `∀ j, 0 < D.s j`. -/
theorem compactSVD_U_eq_mul_diagonal_inv {m n : ℕ} {D : Matrix.CompactSVD m n n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (hpos : ∀ j : Fin n, 0 < D.s j) :
    D.U = X * D.V * Matrix.diagonal (fun j ↦ (D.s j)⁻¹) := by
  have hUdiag := (svd_to_evd_correspondence hD).2.2.2.2.2
  calc D.U = D.U * 1 := (Matrix.mul_one _).symm
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun j ↦ (D.s j)⁻¹)) := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 2; funext j; exact (mul_inv_cancel₀ (hpos j).ne').symm
    _ = X * D.V * Matrix.diagonal (fun j ↦ (D.s j)⁻¹) := by
        rw [← Matrix.mul_assoc, hUdiag]

/-- Converse EVD-to-SVD bridge: given an orthogonal eigendecomposition
`Xᵀ * X = V * diagonal Λ * Vᵀ` with `∀ j, 0 < Λ j`, setting `s j := √(Λ j)` and
`U := X * V * diagonal (fun j ↦ (s j)⁻¹)` yields a valid compact SVD of `X` and
`(X * V)ᵀ * (X * V) = diagonal Λ`. -/
theorem evd_to_compactSVD {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hEVD : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ) (hpos : ∀ j : Fin n, 0 < Λ j) :
    let s : Fin n → ℝ := fun j ↦ Real.sqrt (Λ j)
    let U : Matrix (Fin m) (Fin n) ℝ := X * V * Matrix.diagonal (fun j ↦ (s j)⁻¹)
    (⟨U, s, V⟩ : Matrix.CompactSVD m n n).IsCompactSVD X ∧
      (X * V)ᵀ * (X * V) = Matrix.diagonal Λ := by
  intro s U
  have hV_left : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hV_right : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  have hs_pos : ∀ j, 0 < s j := fun j ↦ Real.sqrt_pos.mpr (hpos j)
  have hXV : (X * V)ᵀ * (X * V) = Matrix.diagonal Λ := by
    calc (X * V)ᵀ * (X * V)
        = Vᵀ * (Xᵀ * X) * V := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Vᵀ * V) * Matrix.diagonal Λ * (Vᵀ * V) := by
          rw [hEVD]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal Λ := by rw [hV_left, Matrix.one_mul, Matrix.mul_one]
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc Uᵀ * U
        = Matrix.diagonal (fun j ↦ (s j)⁻¹) * ((X * V)ᵀ * (X * V)) *
            Matrix.diagonal (fun j ↦ (s j)⁻¹) := by
          simp only [U, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 1 := by
          rw [hXV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            ← Matrix.diagonal_one]
          congr 1; funext j
          have hsj : s j ^ 2 = Λ j := Real.sq_sqrt (hpos j).le
          calc (s j)⁻¹ * Λ j * (s j)⁻¹
              = ((s j)⁻¹ * s j) * (s j * (s j)⁻¹) := by rw [← hsj, sq]; ring
            _ = 1 := by rw [inv_mul_cancel₀ (hs_pos j).ne', mul_inv_cancel₀ (hs_pos j).ne',
                one_mul]
  have hX_eq : X = (⟨U, s, V⟩ : Matrix.CompactSVD m n n).eval := by
    rw [Matrix.CompactSVD.eval_def]; dsimp only [U]
    have hdiag_one : Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun j ↦ inv_mul_cancel₀ (hs_pos j).ne')
    calc X = X * (V * Vᵀ) := by rw [hV_right, Matrix.mul_one]
      _ = X * V * (Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s) * Vᵀ := by
          rw [hdiag_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = X * V * Matrix.diagonal (fun j ↦ (s j)⁻¹) * Matrix.diagonal s * Vᵀ := by
          simp only [Matrix.mul_assoc]
  exact ⟨⟨hU_orth, Matrix.isOrthonormalCols_iff.mpr hV_left, fun j ↦ (hs_pos j).le, hX_eq⟩, hXV⟩

/-- Ordered thin SVD constructed from an ordered positive EVD `Xᵀ * X = V * diagonal Λ * Vᵀ`. -/
theorem evd_to_orderedThinSVD {m n : ℕ} (hnm : n ≤ m) {X : Matrix (Fin m) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hEVD : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ)
    (hpos : ∀ j : Fin n, 0 < Λ j) (hanti : Antitone Λ) :
    let s : Fin n → ℝ := fun j ↦ Real.sqrt (Λ j)
    let U : Matrix (Fin m) (Fin n) ℝ := X * V * Matrix.diagonal (fun j ↦ (s j)⁻¹)
    ((⟨U, s, V⟩ : Matrix.CompactSVD m n n).castRank (min_eq_right hnm).symm).IsOrderedThinSVD X :=
  ⟨(evd_to_compactSVD hV hEVD hpos).1.castRank _, fun _ _ hij ↦ Real.sqrt_le_sqrt (hanti hij)⟩

end Section1_3

/-! ### §1.4 & §1.5 Bidiagonalization, QR, Rayleigh–Ritz, Krylov Matrix, Normal Equations -/

section Section1_4_5

private def liftOrthogonal {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i

@[simp]
private lemma liftOrthogonal_zero_zero {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    liftOrthogonal Q 0 0 = 1 := rfl

@[simp]
private lemma liftOrthogonal_zero_succ {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    liftOrthogonal Q 0 j.succ = 0 := rfl

@[simp]
private lemma liftOrthogonal_succ_zero {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    liftOrthogonal Q i.succ 0 = 0 := rfl

@[simp]
private lemma liftOrthogonal_succ_succ {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    liftOrthogonal Q i.succ j.succ = Q i j := rfl

private lemma liftOrthogonal_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    liftOrthogonal Q ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ ⊢
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => simp
    | succ j' => simp [Ne.symm (Fin.succ_ne_zero j')]
  | succ i' => cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j' =>
      have hQij := congrFun (congrFun hQ i') j'
      rw [Matrix.mul_apply] at hQij
      simpa only [Matrix.transpose_apply, liftOrthogonal_zero_succ, liftOrthogonal_succ_succ,
        mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj] using hQij

private lemma liftOrthogonal_mulVec_single_zero {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    liftOrthogonal Q *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  ext i; cases i using Fin.cases <;> simp [Matrix.mulVec_single]

private lemma householder_real_mem_orthogonalGroup {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    Matrix.householder v ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff.mp (Matrix.householder_mem_unitaryGroup v))

private lemma exists_orthogonal_transpose_mulVec_single_zero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ, ∀ i : Fin m, (Qᵀ *ᵥ x) i.succ = 0 := by
  let xL : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  let Q := Matrix.householder (Matrix.householderElimVec 0 xL)
  refine ⟨Q, householder_real_mem_orthogonalGroup _, fun i ↦ ?_⟩
  have hQt : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_householder (Matrix.householderElimVec 0 xL)
  rw [hQt]
  simpa only [Q, xL, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
    Matrix.householder_householderElimVec_apply_of_ne (𝕜 := ℝ) (j := i.succ) (k := 0)
      (Fin.succ_ne_zero i) xL

private lemma exists_orthogonal_upperBidiagonal_aux :
    ∀ (n m : ℕ) (X : Matrix (Fin m) (Fin n) ℝ),
      ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
        U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ h : 0 < n, V *ᵥ Pi.single ⟨0, h⟩ 1 = Pi.single ⟨0, h⟩ 1) ∧
        (Uᵀ * X * V).IsUpperBidiagonal
  | 0, _, _ => ⟨1, 1, OneMemClass.one_mem _, OneMemClass.one_mem _,
      fun h ↦ absurd h (Nat.not_lt_zero 0), fun _ j ↦ Fin.elim0 j⟩
  | _ + 1, 0, _ => ⟨1, 1, OneMemClass.one_mem _, OneMemClass.one_mem _,
      fun _ ↦ Matrix.one_mulVec _, fun i ↦ Fin.elim0 i⟩
  | 1, m + 1, X => by
    obtain ⟨U₀, hU₀_mem, hU₀_col⟩ := exists_orthogonal_transpose_mulVec_single_zero (fun i ↦ X i 0)
    refine ⟨U₀, 1, hU₀_mem, OneMemClass.one_mem _, fun _ ↦ Matrix.one_mulVec _, fun i j hij ↦ ?_⟩
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    cases i using Fin.cases with
    | zero => exact absurd rfl hij.1
    | succ i' =>
      rw [Matrix.mul_one, Matrix.mul_apply]
      exact hU₀_col i'
  | n' + 2, m + 1, X => by
    obtain ⟨U₀, hU₀_mem, hU₀_col⟩ := exists_orthogonal_transpose_mulVec_single_zero (fun i ↦ X i 0)
    let M₁ : Matrix (Fin (m + 1)) (Fin (n' + 2)) ℝ := U₀ᵀ * X
    have hM₁_col0 : ∀ i : Fin m, M₁ i.succ 0 = 0 := fun i ↦ by
      simpa only [M₁, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hU₀_col i
    let rL : EuclideanSpace ℝ (Fin (n' + 1)) := WithLp.toLp 2 (fun j : Fin (n' + 1) ↦ M₁ 0 j.succ)
    let V₀ : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℝ :=
      Matrix.householder (Matrix.householderElimVec 0 rL)
    let V₀' := liftOrthogonal V₀
    let M₂ := M₁ * V₀'
    have hV₀_mem := householder_real_mem_orthogonalGroup (Matrix.householderElimVec 0 rL)
    have hM₂_col0 : ∀ i : Fin m, M₂ i.succ 0 = 0 := fun i ↦ by
      have h : M₂ i.succ 0 = M₁ i.succ 0 := by
        simp [M₂, Matrix.mul_apply, Fin.sum_univ_succ, V₀']
      exact h ▸ hM₁_col0 i
    have hM₂_row0 : ∀ j : Fin n', M₂ 0 j.succ.succ = 0 := fun j ↦ by
      have hV₀t : V₀ᵀ = V₀ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.conjTranspose_householder (Matrix.householderElimVec 0 rL)
      have hmul : M₂ 0 j.succ.succ = (V₀ *ᵥ rL.ofLp) j.succ := by
        dsimp only [M₂, V₀']
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← congrFun (congrFun hV₀t j.succ) k, Matrix.transpose_apply, mul_comm]
      rw [hmul]
      simpa only [V₀, rL, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
        Matrix.householder_householderElimVec_apply_of_ne (𝕜 := ℝ) (j := j.succ) (k := 0)
          (Fin.succ_ne_zero j) rL
    let X₁ : Matrix (Fin m) (Fin (n' + 1)) ℝ := Matrix.of fun i j ↦ M₂ i.succ j.succ
    obtain ⟨U₁, V₁, hU₁_mem, hV₁_mem, hV₁_fix, hB₁⟩ :=
      exists_orthogonal_upperBidiagonal_aux (n' + 1) m X₁
    refine ⟨U₀ * liftOrthogonal U₁, V₀' * liftOrthogonal V₁,
      Submonoid.mul_mem _ hU₀_mem (liftOrthogonal_mem_orthogonalGroup hU₁_mem),
      Submonoid.mul_mem _ (liftOrthogonal_mem_orthogonalGroup hV₀_mem)
        (liftOrthogonal_mem_orthogonalGroup hV₁_mem),
      fun _ ↦ by
        change (V₀' * liftOrthogonal V₁) *ᵥ Pi.single 0 1 = Pi.single 0 1
        rw [← Matrix.mulVec_mulVec, liftOrthogonal_mulVec_single_zero,
          liftOrthogonal_mulVec_single_zero], ?_⟩
    have hB_eq : (U₀ * liftOrthogonal U₁)ᵀ * X * (V₀' * liftOrthogonal V₁) =
        (liftOrthogonal U₁)ᵀ * M₂ * liftOrthogonal V₁ := by
      simp only [M₂, M₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hB_eq]
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij.1
      | succ j' =>
        have hj'_ne : j' ≠ 0 := fun h0 ↦ hij.2 (by simp [h0])
        have hV₁_row0 : V₁ 0 j' = 0 := by
          have hVn := congrArg (V₁ᵀ *ᵥ ·) (hV₁_fix (Nat.succ_pos n'))
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin (n' + 1)) ℝ).mp hV₁_mem,
            Matrix.one_mulVec] at hVn
          have hj' := congrFun hVn j'
          change (Pi.single 0 1 : Fin (n' + 1) → ℝ) j' =
            (V₁ᵀ *ᵥ (Pi.single 0 1 : Fin (n' + 1) → ℝ)) j' at hj'
          have h0 : (Pi.single 0 1 : Fin (n' + 1) → ℝ) j' = 0 := Pi.single_eq_of_ne hj'_ne 1
          rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, h0] at hj'
          exact hj'.symm
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, liftOrthogonal_zero_zero, liftOrthogonal_succ_zero,
          one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ,
          Fin.sum_univ_succ, hV₁_row0, mul_zero, zero_add]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hM₂_row0 k, zero_mul]
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, liftOrthogonal_zero_succ, zero_mul, zero_add,
          liftOrthogonal_succ_succ]
        exact Finset.sum_eq_zero fun r' _ ↦ by
          have hcol : (M₂ * liftOrthogonal V₁) r'.succ 0 = 0 := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp [hM₂_col0 r']
          rw [hcol, mul_zero]
      | succ j' =>
        have hL : ∀ r : Fin (n' + 1),
            ((liftOrthogonal U₁)ᵀ * M₂) i'.succ r.succ = (U₁ᵀ * X₁) i' r := fun r ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [Matrix.transpose_apply, liftOrthogonal_zero_succ, zero_mul, zero_add,
            liftOrthogonal_succ_succ, X₁, Matrix.of_apply, Matrix.mul_apply]
        have hent : (((liftOrthogonal U₁)ᵀ * M₂ * liftOrthogonal V₁) i'.succ j'.succ) =
            (U₁ᵀ * X₁ * V₁) i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [liftOrthogonal_zero_succ, mul_zero, zero_add, liftOrthogonal_succ_succ]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hL r]
        rw [hent]
        exact hB₁ i' j' ⟨by simpa using hij.1, by simpa using hij.2⟩

/-- **Householder upper bidiagonalization**: any real `m × n` matrix `X` factors as
`X = U₁ * B * V₁ᵀ` with `U₁ ∈ O(m)`, `V₁ ∈ O(n)`, and `B` upper bidiagonal. -/
theorem exists_orthogonal_upperBidiagonal {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U₁ : Matrix (Fin m) (Fin m) ℝ) (V₁ : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin m) (Fin n) ℝ),
      U₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      B.IsUpperBidiagonal ∧ X = U₁ * B * V₁ᵀ := by
  obtain ⟨U, V, hU, hV, _, hB⟩ := exists_orthogonal_upperBidiagonal_aux n m X
  refine ⟨U, V, Uᵀ * X * V, hU, hV, hB, ?_⟩
  calc X = (U * Uᵀ) * X * (V * Vᵀ) := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU,
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᵀ * X * V) * Vᵀ := by simp only [Matrix.mul_assoc]

/-- Real full Householder QR factorization `X = Q * R` with `Q ∈ O(m)` and `R` upper trapezoidal
with nonnegative diagonal. -/
theorem exists_real_qr {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ R.IsUpperTrapezoidal ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧ X = Q * R := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hX⟩ := Matrix.exists_qr_factorization X
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  exact ⟨Q, R, hQ_orth, hR_trap, hR_diag, hX⟩

/-- Real thin Householder QR factorization `X = Q * R` with `Q.IsOrthonormalCols` and `R` upper
triangular when `n ≤ m`. -/
theorem exists_real_thin_qr {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin n, 0 ≤ R j j) ∧
      X = Q * R ∧ (X.rank = n → ∀ j : Fin n, 0 < R j j) := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hX, hR_pos⟩ := Matrix.exists_thin_qr_factorization hnm X
  have hQ_orth : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isUnitaryCols_iff.mp hQ)
  exact ⟨Q, R, hQ_orth, hR_tri, hR_nn, hX, hR_pos⟩

/-- Real QR factorization of the symmetric Gram matrix `Xᵀ * X = Q * R` with `Q ∈ O(n)` and
upper-triangular `R`. -/
theorem exists_real_qr_transpose_mul_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (Q R : Matrix (Fin n) (Fin n) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ R.IsUpperTriangular ∧
      (∀ j : Fin n, 0 ≤ R j j) ∧ Xᵀ * X = Q * R := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hEq, -⟩ := exists_real_thin_qr le_rfl (Xᵀ * X)
  exact ⟨Q, R, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hQ),
    hR_tri, hR_nn, hEq⟩

/-- The Rayleigh quotient `(v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v)` of `A` at `v` (returning `0` at `v = 0`). -/
noncomputable def rayleighQuotient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (A *ᵥ v) / dotProduct v v

/-- Definitional formula for `rayleighQuotient`. -/
theorem rayleighQuotient_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    rayleighQuotient A v = dotProduct v (A *ᵥ v) / dotProduct v v := rfl

/-- The Rayleigh quotient at the zero vector equals `0`. -/
@[simp, grind =]
theorem rayleighQuotient_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rayleighQuotient A 0 = 0 := by
  simp [rayleighQuotient]

/-- Scale invariance of the Rayleigh quotient: `rayleighQuotient A (c • v) = rayleighQuotient A v`
for `c ≠ 0`. -/
theorem rayleighQuotient_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0)
    (v : Fin n → ℝ) :
    rayleighQuotient A (c • v) = rayleighQuotient A v := by
  rw [rayleighQuotient_def, rayleighQuotient_def, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  calc (c * (c * dotProduct v (A *ᵥ v))) / (c * (c * dotProduct v v))
      = ((c * c) * dotProduct v (A *ᵥ v)) / ((c * c) * dotProduct v v) := by ring
    _ = dotProduct v (A *ᵥ v) / dotProduct v v := mul_div_mul_left _ _ (mul_ne_zero hc hc)

/-- For a unit vector `v ⬝ᵥ v = 1`, `rayleighQuotient A v = dotProduct v (A *ᵥ v)`. -/
theorem rayleighQuotient_eq_dotProduct_of_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : dotProduct v v = 1) :
    rayleighQuotient A v = dotProduct v (A *ᵥ v) := by
  rw [rayleighQuotient_def, hv, div_one]

/-- Rayleigh–Ritz quadratic form bounds: for real Hermitian `A` and any `v : Fin n → ℝ`,
`iInf hA.eigenvalues * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ≤ iSup hA.eigenvalues * (v ⬝ᵥ v)`. -/
theorem dotProduct_mulVec_between_iInf_iSup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin n → ℝ) :
    iInf hA.eigenvalues * dotProduct v v ≤ dotProduct v (A *ᵥ v) ∧
      dotProduct v (A *ᵥ v) ≤ iSup hA.eigenvalues * dotProduct v v := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · simp [show v = 0 from funext fun i ↦ isEmptyElim i]
  · let b := hA.eigenvectorBasis
    let vL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hnorm : dotProduct v v = ∑ i : Fin n, ‖b.repr vL i‖ ^ 2 := by
      have h1 : dotProduct v v = ‖vL‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [vL, dotProduct, Real.norm_eq_abs, sq_abs, ← sq]
      rw [h1, ← OrthonormalBasis.sum_sq_norm_inner_right b vL]
      simp_rw [b.repr_apply_apply]
    have hquad : dotProduct v (A *ᵥ v) = ∑ i : Fin n, hA.eigenvalues i * ‖b.repr vL i‖ ^ 2 := by
      have hinner : dotProduct v (A *ᵥ v) = @inner ℝ _ _ vL (A.toEuclideanLin vL) := by
        rw [PiLp.inner_apply]
        simp only [vL, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
      have hinner_sum :
        @inner ℝ _ _ (A.toEuclideanLin vL) vL =
          @inner ℝ _ _ (A.toEuclideanLin (∑ i, b.repr vL i • b i)) vL := by
        rw [b.sum_repr vL]
      rw [hinner, real_inner_comm, hinner_sum, map_sum, sum_inner]
      simp_rw [map_smul, inner_smul_left, starRingEnd_apply, star_trivial, b.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
        ext j; simpa only [Matrix.toLpLin_apply, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_smul] using congrFun (hA.mulVec_eigenvectorBasis i) j
      rw [heig, inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm vL (b i),
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm, hquad, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range _) i) (sq_nonneg _)⟩

/-- Rayleigh–Ritz quotient sandwich for any nonzero vector `v ≠ 0`:
`iInf hA.eigenvalues ≤ rayleighQuotient A v ≤ iSup hA.eigenvalues`. -/
theorem rayleighQuotient_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    iInf hA.eigenvalues ≤ rayleighQuotient A v ∧
      rayleighQuotient A v ≤ iSup hA.eigenvalues := by
  have hvv : 0 < dotProduct v v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) fun h0 ↦ hv ?_
    funext i
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0.symm i
        (Finset.mem_univ i))
  have hbd := dotProduct_mulVec_between_iInf_iSup hA v
  rw [rayleighQuotient_def]
  exact ⟨(le_div_iff₀ hvv).mpr hbd.1, (div_le_iff₀ hvv).mpr hbd.2⟩

/-- Rayleigh–Ritz unit-vector sandwich: for `dotProduct v v = 1`,
`iInf hA.eigenvalues ≤ v ⬝ᵥ (A *ᵥ v) ≤ iSup hA.eigenvalues`. -/
theorem rayleighQuotient_unit_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {v : Fin n → ℝ} (hv : dotProduct v v = 1) :
    iInf hA.eigenvalues ≤ dotProduct v (A *ᵥ v) ∧
      dotProduct v (A *ᵥ v) ≤ iSup hA.eigenvalues := by
  simpa only [hv, mul_one] using dotProduct_mulVec_between_iInf_iSup hA v

private lemma eigenvectorBasis_unit_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (k : Fin n) :
    dotProduct (⇑(hA.eigenvectorBasis k)) (⇑(hA.eigenvectorBasis k)) = 1 ∧
      dotProduct (⇑(hA.eigenvectorBasis k)) (A *ᵥ ⇑(hA.eigenvectorBasis k)) = hA.eigenvalues k := by
  have h1 : dotProduct (⇑(hA.eigenvectorBasis k)) (⇑(hA.eigenvectorBasis k)) = 1 := by
    have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.orthonormal.1 k)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
    simpa only [dotProduct, Real.norm_eq_abs, sq_abs, ← sq] using hsq
  refine ⟨h1, ?_⟩
  rw [hA.mulVec_eigenvectorBasis k, dotProduct_smul, h1, smul_eq_mul, mul_one]

/-- Identification and attainment of the minimum eigenvalue `iInf hA.eigenvalues` for `n > 0`. -/
theorem exists_unit_rayleighQuotient_eq_iInf {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (iInf hA.eigenvalues =
        hA.eigenvalues₀ ⟨n - 1,
          by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) one_pos⟩) ∧
      ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct v (A *ᵥ v) = iInf hA.eigenvalues := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let last : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hinf : iInf hA.eigenvalues = hA.eigenvalues₀ last := by
    refine le_antisymm
      ((hA.eigenvalues_apply_equivOfCardEq last) ▸ ciInf_le (Finite.bddBelow_range _) (e last))
      (le_ciInf fun i ↦ ?_)
    change hA.eigenvalues₀ last ≤ hA.eigenvalues₀ (e.symm i)
    refine hA.eigenvalues₀_antitone ?_
    have hlt : (e.symm i : ℕ) < n := by
      have h := (e.symm i).2
      simpa only [Fintype.card_fin] using h
    exact Nat.le_sub_one_of_lt hlt
  obtain ⟨hv1, hv2⟩ := eigenvectorBasis_unit_dotProduct hA (e last)
  exact ⟨hinf, _, hv1, by rw [hv2, hA.eigenvalues_apply_equivOfCardEq last, hinf]⟩

/-- Identification and attainment of the maximum eigenvalue `iSup hA.eigenvalues` for `n > 0`. -/
theorem exists_unit_rayleighQuotient_eq_iSup {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    (iSup hA.eigenvalues = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩) ∧
      ∃ v : Fin n → ℝ, dotProduct v v = 1 ∧ dotProduct v (A *ᵥ v) = iSup hA.eigenvalues := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let first : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩
  have hsup : iSup hA.eigenvalues = hA.eigenvalues₀ first := by
    refine le_antisymm (ciSup_le fun i ↦ hA.eigenvalues₀_antitone (Nat.zero_le _)) ?_
    rw [← hA.eigenvalues_apply_equivOfCardEq first]
    exact le_ciSup (Finite.bddAbove_range _) (e first)
  obtain ⟨hv1, hv2⟩ := eigenvectorBasis_unit_dotProduct hA (e first)
  exact ⟨hsup, _, hv1, by rw [hv2, hA.eigenvalues_apply_equivOfCardEq first, hsup]⟩

/-- The `m × k` Krylov column matrix `[v, A v, A^2 v, ..., A^(k-1) v]`. -/
def krylovMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin k) ↦ ((A ^ (j : ℕ)) *ᵥ v) i

/-- Definitional formula for `krylovMatrix`. -/
theorem krylovMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ) :
    krylovMatrix A v k = Matrix.of fun (i : Fin m) (j : Fin k) ↦ ((A ^ (j : ℕ)) *ᵥ v) i := rfl

/-- Entrywise evaluation of `krylovMatrix`. -/
@[simp, grind =]
theorem krylovMatrix_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ)
    (i : Fin m) (j : Fin k) :
    krylovMatrix A v k i j = ((A ^ (j : ℕ)) *ᵥ v) i := rfl

/-- The `j`-th column of `krylovMatrix A v k` equals `(A ^ (j : ℕ)) *ᵥ v`. -/
theorem krylovMatrix_col {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ)
    (j : Fin k) :
    (krylovMatrix A v k).col j = (A ^ (j : ℕ)) *ᵥ v := rfl

/-- The initial column of `krylovMatrix A v (k + 1)` equals `v`. -/
@[simp]
theorem krylovMatrix_col_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ) :
    (krylovMatrix A v (k + 1)).col 0 = v := by
  ext i; simp [Matrix.col_apply]

/-- Column recurrence `(krylovMatrix A v (k + 1)).col j.succ = A *ᵥ (krylovMatrix A v (k + 1)).col
j.castSucc`. -/
theorem krylovMatrix_col_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ)
    (j : Fin k) :
    (krylovMatrix A v (k + 1)).col j.succ =
      A *ᵥ (krylovMatrix A v (k + 1)).col j.castSucc := by
  ext i
  change ((A ^ (j.succ : ℕ)) *ᵥ v) i = (A *ᵥ ((A ^ (j.castSucc : ℕ)) *ᵥ v)) i
  rw [Fin.val_succ, Fin.val_castSucc, pow_succ', ← Matrix.mulVec_mulVec]

/-- The range of `(krylovMatrix A v k).toEuclideanLin` coincides with the order-`k` Krylov
subspace `Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) k`. -/
theorem range_toEuclideanLin_krylovMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (k : ℕ) :
    LinearMap.range (krylovMatrix A v k).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) k := by
  have hpow : ∀ r : ℕ,
      (A.toEuclideanLin ^ r) (WithLp.toLp 2 v) = WithLp.toLp 2 ((A ^ r) *ᵥ v) := by
    intro r
    induction r with
    | zero => simp [pow_zero]
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      ext i; simp only [Matrix.toLpLin_apply, pow_succ', ← Matrix.mulVec_mulVec]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hexp : (krylovMatrix A v k).toEuclideanLin x =
        ∑ j : Fin k, x j • (A.toEuclideanLin ^ (j : ℕ)) (WithLp.toLp 2 v) := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, krylovMatrix_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpow]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin _ j.2)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j < k := hj
    refine ⟨EuclideanSpace.single ⟨j, hj'⟩ 1, ?_⟩
    dsimp only
    rw [hpow j]; ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- The columns of `krylovMatrix A v k` span
`Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) k`. -/
theorem span_cols_krylovMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) (k : ℕ) :
    Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 ((krylovMatrix A v k).col j)) =
      Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) k := by
  rw [← range_toEuclideanLin_krylovMatrix]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine ⟨EuclideanSpace.single j 1, ?_⟩
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.col_apply]
  · rintro _ ⟨x, rfl⟩
    have hexp : (krylovMatrix A v k).toEuclideanLin x =
        ∑ j : Fin k, x j • WithLp.toLp 2 ((krylovMatrix A v k).col j) := by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The matrix `Aᵀ * A` in the normal equations is symmetric. -/
theorem isSymm_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : (Aᵀ * A).IsSymm := by
  simpa only [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian

/-- Equivalence between Euclidean least-squares optimality `A.IsLeastSquaresSol b x` and the
normal equations `(Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp`. -/
theorem isLeastSquaresSol_iff_normal_mulVec_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    A.IsLeastSquaresSol b x ↔ (Aᵀ * A) *ᵥ x.ofLp = Aᵀ *ᵥ b.ofLp := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := A) (b := b) (x := x))

/-- Three-way equivalence (`List.TFAE`) between least-squares optimality, the Euclidean normal
equations, and range projection onto `A * A.pinv` over `ℝ`. -/
theorem isLeastSquaresSol_tfae_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    List.TFAE [A.IsLeastSquaresSol b x,
      (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin b,
      A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b] := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isLeastSquaresSol_tfae A b x

end Section1_4_5

/-! ### §1.6 Probabilistic SVD Algebraic Identities -/

section Section1_6

/-- Exact orthogonal range projection property: when `Qᵀ * Q = 1`, `Q * Qᵀ * X = X` holds if and
only if the column space (range) of `X` is contained in the range of `Q`. -/
theorem orthogonalProj_mul_eq_self_iff_range_le {m n r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (X : Matrix (Fin m) (Fin n) ℝ) :
    Q * Qᵀ * X = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
  have hgram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  constructor
  · intro hproj y hy
    obtain ⟨u, rfl⟩ := hy
    refine ⟨(Qᵀ * X) *ᵥ u, ?_⟩
    change Q *ᵥ ((Qᵀ * X) *ᵥ u) = X *ᵥ u
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hproj]
  · intro hrange; ext i j
    obtain ⟨z, hz⟩ := hrange ⟨Pi.single j 1, rfl⟩
    have hXz : X *ᵥ Pi.single j 1 = Q *ᵥ z := hz.symm
    have hmul : (Q * Qᵀ * X) *ᵥ Pi.single j 1 = X *ᵥ Pi.single j 1 := by
      conv_lhs =>
        rw [← Matrix.mulVec_mulVec, hXz, Matrix.mulVec_mulVec, Matrix.mul_assoc Q Qᵀ Q, hgram,
          Matrix.mul_one, ← hXz]
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hmul i

/-- With `Z := Qᵀ * X` and `Q.IsOrthonormalCols`, `Q * Z = Q * Qᵀ * X` unconditionally, and
`Q * Z = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin`. -/
theorem mul_transpose_mul_eq_self_iff {m n r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (X : Matrix (Fin m) (Fin n) ℝ) :
    let Z := Qᵀ * X
    Q * Z = Q * Qᵀ * X ∧
      (Q * Z = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin) :=
  ⟨(Matrix.mul_assoc Q Qᵀ X).symm, by
    rw [← Matrix.mul_assoc Q Qᵀ X]; exact orthogonalProj_mul_eq_self_iff_range_le hQ X⟩

/-- Orthogonality of the projection residual `X - Q * Qᵀ * X` to `Q`:
`(X - Q * Qᵀ * X)ᵀ * Q = 0` and `Qᵀ * (X - Q * Qᵀ * X) = 0`. -/
theorem transpose_sub_orthogonalProj_mul_eq_zero {m n r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (X : Matrix (Fin m) (Fin n) ℝ) :
    (X - Q * Qᵀ * X)ᵀ * Q = 0 ∧ Qᵀ * (X - Q * Qᵀ * X) = 0 := by
  have hright : Qᵀ * (X - Q * Qᵀ * X) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Qᵀ, ← Matrix.mul_assoc Qᵀ Q,
      Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self]
  have hleft : (X - Q * Qᵀ * X)ᵀ * Q = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hright
  exact ⟨hleft, hright⟩

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius splitting for orthogonal range projection:
`‖X‖² = ‖Q * Qᵀ * X‖² + ‖X - Q * Qᵀ * X‖²` and `‖Q * Qᵀ * X‖² = ‖Qᵀ * X‖²`. -/
theorem frobenius_sq_eq_proj_add_residual {m n r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖Q * Qᵀ * X‖ ^ 2 = ‖Qᵀ * X‖ ^ 2 ∧
      ‖X‖ ^ 2 = ‖Q * Qᵀ * X‖ ^ 2 + ‖X - Q * Qᵀ * X‖ ^ 2 ∧
      ‖X‖ ^ 2 = ‖Qᵀ * X‖ ^ 2 + ‖X - Q * (Qᵀ * X)‖ ^ 2 := by
  have hgram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hnorm : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin n) ℝ), ‖M‖ ^ 2 = (Mᵀ * M).trace :=
    fun M ↦ by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
  have hproj_norm : ‖Q * Qᵀ * X‖ ^ 2 = ‖Qᵀ * X‖ ^ 2 := by
    rw [hnorm, hnorm]
    congr 1
    calc (Q * Qᵀ * X)ᵀ * (Q * Qᵀ * X)
        = Xᵀ * Q * (Qᵀ * Q) * Qᵀ * X := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Qᵀ * X)ᵀ * (Qᵀ * X) := by
          rw [hgram, Matrix.mul_one]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have horth : @inner ℝ (Matrix (Fin m) (Fin n) ℝ) _ (Q * Qᵀ * X) (X - Q * Qᵀ * X) = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have hq : Qᵀ * (X - Q * (Qᵀ * X)) = 0 := by
      simpa only [Matrix.mul_assoc] using (transpose_sub_orthogonalProj_mul_eq_zero hQ X).2
    calc (Xᵀ * (Q * Qᵀ) * (X - Q * Qᵀ * X)).trace
        = (Xᵀ * Q * (Qᵀ * (X - Q * (Qᵀ * X)))).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hq, Matrix.mul_zero, Matrix.trace_zero]
  have hpyth : ‖X‖ ^ 2 = ‖Q * Qᵀ * X‖ ^ 2 + ‖X - Q * Qᵀ * X‖ ^ 2 := by
    conv_lhs => rw [show X = (Q * Qᵀ * X) + (X - Q * Qᵀ * X) from (add_sub_cancel _ _).symm]
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q * Qᵀ * X) (X - Q * Qᵀ * X) horth
  refine ⟨hproj_norm, hpyth, ?_⟩
  rw [← hproj_norm, ← Matrix.mul_assoc Q Qᵀ X]
  exact hpyth

/-- Composite SVD via exact range finder `Q`: if `Q.IsOrthonormalCols`, `Q * (Qᵀ * X) = X`, and
`D_Z` is a compact SVD of `Z := Qᵀ * X`, then `⟨Q * D_Z.U, D_Z.s, D_Z.V⟩` is a compact SVD
of `X`. -/
theorem isCompactSVD_mul_of_range_proj {m n r k : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) {X : Matrix (Fin m) (Fin n) ℝ} (hproj : Q * (Qᵀ * X) = X)
    {D_Z : Matrix.CompactSVD r n k} (hDZ : D_Z.IsCompactSVD (Qᵀ * X)) :
    (⟨Q * D_Z.U, D_Z.s, D_Z.V⟩ : Matrix.CompactSVD m n k).IsCompactSVD X := by
  refine ⟨hQ.mul hDZ.1, hDZ.2.1, hDZ.2.2.1, ?_⟩
  rw [Matrix.CompactSVD.eval_def]
  calc X = Q * (Qᵀ * X) := hproj.symm
    _ = (Q * D_Z.U) * Matrix.diagonal D_Z.s * D_Z.Vᵀ := by
        rw [hDZ.2.2.2, Matrix.CompactSVD.eval_def]; simp only [Matrix.mul_assoc]

/-- Subspace power amplification from a compact SVD: for every `q : ℕ`,
`(X * Xᵀ) ^ q * X = D.U * Matrix.diagonal (fun j ↦ D.s j ^ (2 * q + 1)) * D.Vᵀ`. -/
theorem pow_self_mul_transpose_mul_of_compactSVD {m n r : ℕ} {D : Matrix.CompactSVD m n r}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X) (q : ℕ) :
    (X * Xᵀ) ^ q * X = D.U * Matrix.diagonal (fun j ↦ D.s j ^ (2 * q + 1)) * D.Vᵀ := by
  have hXXt : X * Xᵀ = D.U * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Uᵀ := by
    simpa only [Matrix.transpose_transpose, Matrix.CompactSVD.transpose_V,
      Matrix.CompactSVD.transpose_s] using
      (transpose_mul_self_eq_mul_sq_mul_transpose hD.transpose).2
  have hU_gram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  induction q with
  | zero => simpa [pow_zero, Matrix.one_mul, pow_one, Matrix.CompactSVD.eval_def] using hD.2.2.2
  | succ q ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, hXXt]
    calc (D.U * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Uᵀ) *
            (D.U * Matrix.diagonal (fun j ↦ D.s j ^ (2 * q + 1)) * D.Vᵀ)
        = D.U * (Matrix.diagonal (fun j ↦ D.s j ^ 2) *
            Matrix.diagonal (fun j ↦ D.s j ^ (2 * q + 1))) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc D.Uᵀ D.U, hU_gram, Matrix.one_mul]
      _ = D.U * Matrix.diagonal (fun j ↦ D.s j ^ (2 * (q + 1) + 1)) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext j; rw [← pow_add]; ring_nf

/-- Right-sided randomized sketching with power iteration from a compact SVD. -/
theorem pow_self_mul_transpose_mul_mul_of_compactSVD {m n r p : ℕ}
    {D : Matrix.CompactSVD m n r} {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsCompactSVD X)
    (q : ℕ) (Ω : Matrix (Fin n) (Fin p) ℝ) :
    (X * Xᵀ) ^ q * X * Ω =
      D.U * Matrix.diagonal (fun j ↦ D.s j ^ (2 * q + 1)) * (D.Vᵀ * Ω) := by
  rw [pow_self_mul_transpose_mul_of_compactSVD hD q, Matrix.mul_assoc]

/-- Subspace power amplification for a full SVD `D.IsFullSVD X` and entrywise evaluation of
`D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q`. -/
theorem pow_self_mul_transpose_mul_of_fullSVD {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (q : ℕ) :
    (X * Xᵀ) ^ q * X =
        D.U * (D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q) * D.Vᵀ ∧
      (D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q) =
        Matrix.of (fun (i : Fin m) (j : Fin n) ↦
          if h : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ ^ (2 * q + 1) else 0) := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hXXt : X * Xᵀ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Vᵀ D.V, hV, Matrix.one_mul]
  have hpow : (X * Xᵀ) ^ q * X =
      D.U * (D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q) * D.Vᵀ := by
    induction q with
    | zero => simpa [pow_zero, Matrix.FullSVD.eval_def] using hD.2.2.2.2
    | succ q ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, hXXt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D.Uᵀ D.U, hU, Matrix.one_mul, ← Matrix.mul_assoc D.sigmaMatrixᵀ,
        ← Matrix.mul_assoc (D.sigmaMatrixᵀ * D.sigmaMatrix), ← pow_succ']
  have hgram : D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal (fun j : Fin n ↦
        if hj : j.1 < m then D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ ^ 2 else 0) := by
    ext j₁ j₂; rw [Matrix.mul_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [Matrix.diagonal_apply_eq]
      by_cases hjm : j₁.1 < m
      · rw [Finset.sum_eq_single ⟨j₁.1, hjm⟩]
        · simp [Matrix.FullSVD.sigmaMatrix_apply, hjm, sq]
        · intro i _ hi
          have hne : (i : ℕ) ≠ j₁.1 := fun h ↦ hi (Fin.ext h)
          simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · simp only [hjm, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (i : ℕ) ≠ j₁.1 := fun h ↦ hjm (h ▸ i.2)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · simp only [Matrix.diagonal_apply_ne _ hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi1 : i.1 = j₁.1
      · have hi2 : i.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext (hi1.symm.trans h))
        simp [Matrix.FullSVD.sigmaMatrix_apply, hi2]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, hi1]
  have hent : D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q =
      Matrix.of (fun (i : Fin m) (j : Fin n) ↦
        if h : i.1 = j.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ ^ (2 * q + 1) else 0) := by
    rw [hgram, Matrix.diagonal_pow]; ext i j; rw [Matrix.mul_diagonal]
    simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.of_apply, Pi.pow_apply]
    by_cases hij : i.1 = j.1
    · have hjm : j.1 < m := hij ▸ i.2
      simp only [hij, hjm, ↓reduceDIte, ← pow_mul, mul_comm 2 q]
      have hidx : (⟨j.1, Nat.lt_min.2 ⟨hjm, j.2⟩⟩ : Fin (min m n)) =
          ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := Fin.ext hij.symm
      rw [hidx, ← pow_succ']
    · simp only [hij, ↓reduceDIte, zero_mul]
  exact ⟨hpow, hent⟩

/-- Right-sided randomized sketching multiplication `(X * Xᵀ) ^ q * X * Ω` for a full SVD. -/
theorem pow_self_mul_transpose_mul_mul_of_fullSVD {m n p : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (q : ℕ)
    (Ω : Matrix (Fin n) (Fin p) ℝ) :
    (X * Xᵀ) ^ q * X * Ω =
      D.U * (D.sigmaMatrix * (D.sigmaMatrixᵀ * D.sigmaMatrix) ^ q) * (D.Vᵀ * Ω) := by
  rw [(pow_self_mul_transpose_mul_of_fullSVD hD q).1, Matrix.mul_assoc]

end Section1_6

/-! ### Concrete `Fin 2` and `Fin 3` Sanity Checks -/

section SanityChecks

/-- `Fin 3` sanity check for `svdReconstRate`: on `d = ![3, 1, 0]`, `r = 0, 1, 2, 3` give
`0%`, `75%`, `100%`, `100%`. -/
theorem svdReconstRate_fin_three_witness :
    let d : Fin 3 → ℝ := ![3, 1, 0]
    svdReconstRate d 0 = 0 ∧ svdReconstRate d 1 = 75 ∧
      svdReconstRate d 2 = 100 ∧ svdReconstRate d 3 = 100 := by
  intro d
  have hsum : ∑ j : Fin 3, d j = 4 := by
    simp only [Fin.sum_univ_three, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hf1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 1), d j = 3 := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 1) = {0} by decide]
    simp [d]
  have hf2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 2), d j = 4 := by
    rw [show Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 2) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨svdReconstRate_zero d, ?_, ?_, svdReconstRate_full (by linarith)⟩
  · rw [svdReconstRate_def, hf1, hsum]; norm_num
  · rw [svdReconstRate_def, hf2, hsum]; norm_num

/-- `Fin 2` sanity check for `rayleighQuotient` and the Rayleigh–Ritz bounds on
`![![2, 1], ![1, 2]]` at `v = ![1, 0]`. -/
theorem rayleighQuotient_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let v : Fin 2 → ℝ := ![1, 0]
    A.IsHermitian ∧ rayleighQuotient A v = 2 ∧
      (∃ hA : A.IsHermitian, iInf hA.eigenvalues ≤ 2 ∧ 2 ≤ iSup hA.eigenvalues) := by
  intro A v
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hr : rayleighQuotient A v = 2 := by
    rw [rayleighQuotient_def]
    simp [A, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hbd := rayleighQuotient_mem_Icc hA (fun h0 ↦ by
    have h1 : v 0 = 0 := congrFun h0 0
    dsimp only [v] at h1
    norm_num at h1)
  rw [hr] at hbd
  exact ⟨hA, hr, hA, hbd⟩

/-- `Fin 2` sanity check for `krylovMatrix`: for `A = !![1, 1; 0, 2]` and `v = ![0, 1]`,
`krylovMatrix A v 3 = !![0, 1, 3; 1, 2, 4]` and `krylovSubspace A.toEuclideanLin v 2 = ⊤`. -/
theorem krylovMatrix_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 2]]
    let v : Fin 2 → ℝ := ![0, 1]
    krylovMatrix A v 3 = Matrix.of ![![(0 : ℝ), 1, 3], ![1, 2, 4]] ∧
      Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) 2 = ⊤ := by
  intro A v
  have hmat : krylovMatrix A v 3 = Matrix.of ![![(0 : ℝ), 1, 3], ![1, 2, 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [krylovMatrix_apply, A, v, pow_two, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  have htop : Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 v) 2 = ⊤ := by
    rw [← range_toEuclideanLin_krylovMatrix, eq_top_iff]
    intro y _
    refine ⟨WithLp.toLp 2 ![y 1 - 2 * y 0, y 0], ?_⟩
    ext i; fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, krylovMatrix_apply, A, v,
        Fin.sum_univ_two]
  exact ⟨hmat, htop⟩

/-- `Fin 3 × Fin 2` non-square non-diagonal witness for the bidirectional SVD–EVD bridge, rank
characterization, and power amplification. -/
theorem svd_evd_bridge_fin_three_two_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![4, 0], ![0, 2]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Λ : Fin 2 → ℝ := ![25, 4]
    let s : Fin 2 → ℝ := ![5, 2]
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, 0], ![(4 : ℝ) / 5, 0], ![0, 1]]
    V ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ ∧
      (⟨U, s, V⟩ : Matrix.CompactSVD 3 2 2).IsCompactSVD X ∧ X.rank = 2 ∧
      (X * Xᵀ) ^ 1 * X = U * Matrix.diagonal (fun j ↦ s j ^ 3) * Vᵀ := by
  intro X V Λ s U
  have hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := OneMemClass.one_mem _
  have hEVD : Xᵀ * X = V * Matrix.diagonal Λ * Vᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, V, Λ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hpos : ∀ j : Fin 2, 0 < Λ j := fun j ↦ by fin_cases j <;> simp [Λ]
  have hs_eq : (fun j : Fin 2 ↦ Real.sqrt (Λ j)) = s := by
    funext j; fin_cases j
    · change Real.sqrt 25 = 5
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · change Real.sqrt 4 = 2
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsinv : (fun j : Fin 2 ↦ (Real.sqrt (Λ j))⁻¹) = fun j ↦ (s j)⁻¹ :=
    congrArg (fun f j ↦ (f j)⁻¹) hs_eq
  have hU_eq : X * V * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹) = U := by
    rw [hsinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, V, U, s, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD : (⟨U, s, V⟩ : Matrix.CompactSVD 3 2 2).IsCompactSVD X := by
    simpa only [hs_eq, hU_eq] using (evd_to_compactSVD hV hEVD hpos).1
  have hrank : X.rank = 2 :=
    (rank_eq_iff_forall_pos_of_compactSVD hD).mpr (fun j ↦ by fin_cases j <;> simp [s])
  exact ⟨hV, hEVD, hD, hrank, by simpa using pow_self_mul_transpose_mul_of_compactSVD hD 1⟩

end SanityChecks

end Papers.arxiv_2410_23999
