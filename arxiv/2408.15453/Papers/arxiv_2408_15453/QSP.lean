module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Defs
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2408_15453.RegInv

/-!
# QSP `SU(2)` Signal Processing and Condition Numbers (`arXiv:2408.15453`, Sec. 2)

Formalizes SVD/condition-number spectral foundations and QSP `SU(2)` phase-sequence theory from
Section 2 of `arXiv:2408.15453` (`main.tex`).

## Main results

* **SVD, condition number, and spectral containment (Sec. 2.1, Eqs. 1–2, 5–6, 9):**
  `qsvtTransform_inv_swapped_eq_inv`, `qsvtTransform_inv_eq_conjTranspose_inv`,
  `qsvtTransform_inv_eq_inv_iff_isHermitian`, `qsvtTransform_inv_ne_inv_counterexample`
  (Formalization Note 2), `minSingVal_eq_spectralOpNorm_div_cond`, `inv_le_minSingVal_iff`,
  `singVal_mem_invDomain`, `matrixConditionNumber_eq_tauCeti`,
  `qsvtTransform_sub_spectralOpNorm_le`.
* **QSP `SU(2)` signal processing (Sec. 2.2, Eqs. 15–19, L326, L332):**
  `zRot_mem_specialUnitaryGroup`, `zRot_eq_exp`, `qspSignal_mem_specialUnitaryGroup`,
  `qspUnitary_mem_specialUnitaryGroup`, `abs_qspPoly_le_one`, `qspUnitary_poly_structure`,
  `qspPoly_exists_real_poly`, `qspPoly_odd_of_odd_deg`, `qspUnitary_reverse`,
  `qspUnitary_isSymm_of_symmetric`, `qspSignal_pow`, `qspPoly_ansatz_eq_zero`,
  phase-conversion bijections (`alphaToPhi_phiToAlpha`, `phiToAlpha_alphaToPhi`, etc.).
-/

public section

namespace Papers.arxiv_2408_15453

open scoped Matrix ComplexConjugate

/-! ### Part A: SVD, Condition Number, QSVT Transform, and Formalization Note 2 -/

/-- `qsvtTransform` with the identity function reconstructs `A = U_l · diag(s) · U_rᴴ`
(Sec. 2.1, Eq. (1)). -/
theorem qsvtTransform_id {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) :
    qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) =
      (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  rw [qsvtTransform_eq]

private lemma unitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

/-- Applying `f(s) = s⁻¹` with swapped singular vectors `U_r · diag(s⁻¹) · U_lᴴ` gives the exact
matrix inverse `A⁻¹` for any invertible `A = U_l · diag(s) · U_rᴴ` (Sec. 2.1, Eqs. (1), (5)). -/
theorem qsvtTransform_inv_swapped_eq_inv {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    let A := qsvtTransform U_l U_r s (fun x ↦ (x : ℂ))
    IsUnit A.det ∧
      qsvtTransform U_r U_l s (fun x ↦ (x : ℂ)⁻¹) = A⁻¹ := by
  intro A
  set B := qsvtTransform U_r U_l s (fun x ↦ (x : ℂ)⁻¹)
  have hAB : A * B = 1 := by
    simp only [A, B, qsvtTransform_eq]
    calc ((U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)) *
            (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
          ((U_r : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)⁻¹) *
            (U_l : Matrix (Fin N) (Fin N) ℂ)ᴴ)
        = (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (s i : ℂ)) *
          ((U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U_r : Matrix (Fin N) (Fin N) ℂ)) *
          Matrix.diagonal (fun i ↦ (s i : ℂ)⁻¹) * (U_l : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U_l : Matrix (Fin N) (Fin N) ℂ) *
          (Matrix.diagonal (fun i ↦ (s i : ℂ)) * Matrix.diagonal (fun i ↦ (s i : ℂ)⁻¹)) *
          (U_l : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul U_r, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U_l : Matrix (Fin N) (Fin N) ℂ) * (U_l : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag : (fun i ↦ (s i : ℂ) * (s i : ℂ)⁻¹) = fun _ ↦ (1 : ℂ) := by
            funext i
            exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i))
          rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := unitary_mul_conjTranspose U_l
  have hunit : IsUnit A.det := by
    have hdet : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  exact ⟨hunit, (Matrix.inv_eq_right_inv hAB).symm⟩

/-- Applying `f(s) = s⁻¹` without swapping singular vectors computes `(Aᴴ)⁻¹ = (A⁻¹)ᴴ`
rather than `A⁻¹`. -/
theorem qsvtTransform_inv_eq_conjTranspose_inv {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    let A := qsvtTransform U_l U_r s (fun x ↦ (x : ℂ))
    qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)⁻¹) = (Aᴴ)⁻¹ := by
  intro A
  have hAh : Aᴴ = qsvtTransform U_r U_l s (fun x ↦ (x : ℂ)) := by
    simp only [A, qsvtTransform_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hstar : star (fun i ↦ (s i : ℂ)) = fun i ↦ (s i : ℂ) := by
      funext i; exact Complex.conj_ofReal (s i)
    rw [hstar]
  rw [hAh]
  exact (qsvtTransform_inv_swapped_eq_inv U_r U_l s hs).2

/-- `U_l · diag(s⁻¹) · U_rᴴ = A⁻¹` holds if and only if `A` is Hermitian (`Aᴴ = A`). -/
theorem qsvtTransform_inv_eq_inv_iff_isHermitian {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    let A := qsvtTransform U_l U_r s (fun x ↦ (x : ℂ))
    qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)⁻¹) = A⁻¹ ↔ A.IsHermitian := by
  intro A
  rw [qsvtTransform_inv_eq_conjTranspose_inv U_l U_r s hs]
  have hunit := (qsvtTransform_inv_swapped_eq_inv U_l U_r s hs).1
  have hunitH : IsUnit Aᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr (isUnit_iff_ne_zero.mp hunit))
  constructor
  · intro h
    have h1 : Aᴴ * A⁻¹ = 1 := by
      rw [← h, Matrix.mul_nonsing_inv Aᴴ hunitH]
    have h2 : Aᴴ = A := by
      calc Aᴴ = Aᴴ * (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hunit, Matrix.mul_one]
        _ = (Aᴴ * A⁻¹) * A := by rw [Matrix.mul_assoc]
        _ = 1 * A := by rw [h1]
        _ = A := Matrix.one_mul A
    exact h2
  · intro hH
    rw [hH.eq]

/-- Helper: spectral operator norm of `U_l * M * U_rᴴ` equals that of `M`. -/
private lemma spectralOpNorm_unitary_mul_conjTranspose {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ)
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.OrderedSVD.spectralOpNorm
      ((U_l : Matrix (Fin N) (Fin N) ℂ) * M * (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
    Matrix.OrderedSVD.spectralOpNorm M := by
  have h := Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary M U_l U_r⁻¹
  simpa [Matrix.star_eq_conjTranspose] using h

/-- **Formalization Note 2 (counterexample to unswapped `U_l f(S) U_rᴴ` giving `A⁻¹`,
`main.tex:189-196, 242-244`):**
The invertible `2 × 2` contraction `A = [[0, 1/2], [1, 0]]` has SVD `A = U_l · diag(1, 1/2) · U_rᴴ`
with strictly positive singular values `≤ 1` (`‖A‖ = 1`), yet `U_l · diag(s⁻¹) · U_rᴴ ≠ A⁻¹`
(whereas `U_r · diag(s⁻¹) · U_lᴴ = A⁻¹`). -/
theorem qsvtTransform_inv_ne_inv_counterexample :
    ∃ (U_l U_r : Matrix.unitaryGroup (Fin 2) ℂ) (s : Fin 2 → ℝ),
      (∀ i, 0 < s i ∧ s i ≤ 1) ∧
      let A := qsvtTransform U_l U_r s (fun x ↦ (x : ℂ))
      Matrix.OrderedSVD.spectralOpNorm A ≤ 1 ∧
      IsUnit A.det ∧
      qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)⁻¹) ≠ A⁻¹ ∧
      qsvtTransform U_r U_l s (fun x ↦ (x : ℂ)⁻¹) = A⁻¹ := by
  let U_lM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hUl : U_lM ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_lM, Matrix.mul_apply, Fin.sum_univ_two]
  let U_l : Matrix.unitaryGroup (Fin 2) ℂ := ⟨U_lM, hUl⟩
  let U_r : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let s : Fin 2 → ℝ := ![1, 1 / 2]
  have hs_pos : ∀ i, 0 < s i ∧ s i ≤ 1 := by
    intro i; fin_cases i <;> norm_num [s]
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ (hs_pos i).1.ne'
  refine ⟨U_l, U_r, s, hs_pos, ?_, ?_, ?_, ?_⟩
  · let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedRing
    rw [qsvtTransform_eq, spectralOpNorm_unitary_mul_conjTranspose,
      Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num [s]
  · exact (qsvtTransform_inv_swapped_eq_inv U_l U_r s hs_ne).1
  · intro heq
    have hH := (qsvtTransform_inv_eq_inv_iff_isHermitian U_l U_r s hs_ne).mp heq
    have h01 : qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) 0 1 =
        star (qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) 1 0) := by
      have := congr_fun (congr_fun hH.eq 0) 1
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hlhs : qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) 0 1 = (1 / 2 : ℂ) := by
      simp [qsvtTransform_eq, U_l, U_lM, U_r, s, Matrix.mul_apply, Fin.sum_univ_two]
    have hrhs : qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) 1 0 = 1 := by
      simp [qsvtTransform_eq, U_l, U_lM, U_r, s, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hlhs, hrhs] at h01
    norm_num at h01
  · exact (qsvtTransform_inv_swapped_eq_inv U_l U_r s hs_ne).2

/-- `minSingVal hN A` is nonnegative. -/
theorem minSingVal_nonneg {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ minSingVal hN A := by
  rw [minSingVal_eq]
  exact Matrix.OrderedSVD.singVal_nonneg A _

/-- Every singular value is bounded below by `minSingVal hN A`. -/
theorem minSingVal_le_singVal {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) :
    minSingVal hN A ≤ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩ := by
  rw [minSingVal_eq]
  exact Matrix.OrderedSVD.singVal_antitone A (by
    change (k.1 : ℕ) ≤ N - 1
    omega)

/-- For an invertible matrix (`A.det ≠ 0`) of positive dimension `N > 0`, `minSingVal hN A > 0`. -/
theorem minSingVal_pos_of_det_ne_zero {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) :
    0 < minSingVal hN A := by
  rw [minSingVal_eq, Matrix.OrderedSVD.singVal_pos_iff_lt_rank]
  have hrank : A.rank = N := by
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro hv
        have h1 : A⁻¹ *ᵥ (A *ᵥ v) = 0 := by
          change A⁻¹ *ᵥ (A.mulVecLin v) = 0
          rw [hv, Matrix.mulVec_zero]
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec] at h1
      · intro hv; rw [hv, map_zero]
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  rw [hrank]
  exact Nat.sub_lt hN Nat.zero_lt_one

/-- For an invertible matrix (`A.det ≠ 0`) of positive dimension `N > 0`, `spectralOpNorm A > 0`. -/
theorem spectralOpNorm_pos_of_det_ne_zero {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) :
    0 < Matrix.OrderedSVD.spectralOpNorm A := by
  have hmin := minSingVal_pos_of_det_ne_zero hN hA
  have hle : minSingVal hN A ≤ Matrix.OrderedSVD.spectralOpNorm A := by
    rw [minSingVal_eq]
    exact Matrix.OrderedSVD.singVal_le_spectralOpNorm A _
  exact lt_of_lt_of_le hmin hle

/-- `s_min = ‖A‖ · ρ_A⁻¹` (Sec. 2.1, Eq. (6), `main.tex:249`). -/
theorem minSingVal_eq_spectralOpNorm_div_cond {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) :
    minSingVal hN A = Matrix.OrderedSVD.spectralOpNorm A / matrixConditionNumber A := by
  have hmin : minSingVal hN A ≠ 0 := (minSingVal_pos_of_det_ne_zero hN hA).ne'
  have hnorm : Matrix.OrderedSVD.spectralOpNorm A ≠ 0 :=
    (spectralOpNorm_pos_of_det_ne_zero hN hA).ne'
  rw [matrixConditionNumber_of_pos hN A]
  field_simp [hmin, hnorm]

/-- `κ_qsvt ≥ ‖A‖⁻¹ · ρ_A ↔ κ_qsvt⁻¹ ≤ s_min` (Sec. 2.1, Eq. (9) `\label{eq:kappa-qsvt-norm}`). -/
theorem inv_le_minSingVal_iff {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ ↔
      κ⁻¹ ≤ minSingVal hN A := by
  have hmin_pos : 0 < minSingVal hN A := minSingVal_pos_of_det_ne_zero hN hA
  have hnorm_pos : 0 < Matrix.OrderedSVD.spectralOpNorm A :=
    spectralOpNorm_pos_of_det_ne_zero hN hA
  rw [matrixConditionNumber_of_pos hN A]
  have hlhs : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ *
      (Matrix.OrderedSVD.spectralOpNorm A / minSingVal hN A) = (minSingVal hN A)⁻¹ := by
    field_simp [hnorm_pos.ne', hmin_pos.ne']
  rw [hlhs]
  exact inv_le_comm₀ hmin_pos hκ

/-- Spectral containment: if `‖A‖ ≤ 1`, `A` is invertible, and `κ_qsvt ≥ ‖A‖⁻¹ · ρ_A`, then
every singular value of `A` lies in `invDomain κ_qsvt = [-1, -κ_qsvt⁻¹] ∪ [κ_qsvt⁻¹, 1]`
(Sec. 2.1, Eqs. (8)–(9)). -/
theorem singVal_mem_invDomain {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0)
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A ≤ 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hκ_ge : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ)
    (k : Fin N) :
    Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩ ∈ invDomain κ := by
  rw [mem_invDomain_iff]
  right
  constructor
  · exact le_trans ((inv_le_minSingVal_iff hN hA hκ).mp hκ_ge) (minSingVal_le_singVal hN A k)
  · exact le_trans (Matrix.OrderedSVD.singVal_le_spectralOpNorm A _) hnorm

/-- Bridge to upstream `TauCeti.conditionNumber`: under the spectral `ℓ²` operator norm
(`Matrix.instL2OpNormedRing`), `matrixConditionNumber A = TauCeti.conditionNumber A` for every
invertible square complex matrix `A` of positive dimension `N > 0`. -/
theorem matrixConditionNumber_eq_tauCeti {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) :
    let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
    matrixConditionNumber A = TauCeti.conditionNumber A := by
  dsimp only
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
  rw [matrixConditionNumber_of_pos hN A, TauCeti.conditionNumber_def]
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  have hringInv : Ring.inverse A = A⁻¹ := by
    rcases hunit with ⟨u, rfl⟩
    rw [Ring.inverse_unit]
    exact (Matrix.inv_eq_right_inv u.mul_inv).symm
  rw [hringInv, ← Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm A, div_eq_mul_inv]
  congr 1
  obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
  set s : Fin N → ℝ := fun i ↦ Matrix.OrderedSVD.singVal A ⟨i.1, by simp [i.2]⟩
  have hrect : Matrix.OrderedSVD.rectDiag N N (fun k ↦ (Matrix.OrderedSVD.singVal A k : ℂ)) =
      Matrix.diagonal (fun i : Fin N ↦ (s i : ℂ)) := by
    ext i j
    rw [Matrix.OrderedSVD.rectDiag_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [s]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  have hA_eq : A = qsvtTransform U V s (fun x ↦ (x : ℂ)) := by
    rw [qsvtTransform_eq, ← hrect]; exact hSVD
  have hs_pos : ∀ i : Fin N, 0 < s i := fun i ↦
    lt_of_lt_of_le (minSingVal_pos_of_det_ne_zero hN hA) (minSingVal_le_singVal hN A i)
  have hAinv : A⁻¹ = qsvtTransform V U s (fun x ↦ (x : ℂ)⁻¹) := by
    rw [hA_eq]
    exact (qsvtTransform_inv_swapped_eq_inv U V s (fun i ↦ (hs_pos i).ne')).2.symm
  rw [← Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm A⁻¹, hAinv, qsvtTransform_eq,
    spectralOpNorm_unitary_mul_conjTranspose, Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm,
    Matrix.l2_opNorm_diagonal]
  symm
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (minSingVal_nonneg hN A))]
    intro i
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
    exact inv_anti₀ (minSingVal_pos_of_det_ne_zero hN hA) (minSingVal_le_singVal hN A i)
  · have hlast : ‖(s ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : ℂ)⁻¹‖ ≤
        ‖fun i : Fin N ↦ (s i : ℂ)⁻¹‖ :=
      norm_le_pi_norm (fun i : Fin N ↦ (s i : ℂ)⁻¹) ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    have hs_last : s ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ = minSingVal hN A := by
      simp [s, minSingVal_eq]
    rw [hs_last, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (minSingVal_nonneg hN A)] at hlast
    exact hlast

/-- Spectral operator-norm stability of QSVT matrix functions: if `‖f(s_i) - g(s_i)‖ ≤ ε` for all
singular values `s_i`, then `‖qsvtTransform U_l U_r s f - qsvtTransform U_l U_r s g‖ ≤ ε`. -/
theorem qsvtTransform_sub_spectralOpNorm_le {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (f g : ℝ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hfg : ∀ i, ‖f (s i) - g (s i)‖ ≤ ε) :
    Matrix.OrderedSVD.spectralOpNorm
      (qsvtTransform U_l U_r s f - qsvtTransform U_l U_r s g) ≤ ε := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
  have hsub : qsvtTransform U_l U_r s f - qsvtTransform U_l U_r s g =
      (U_l : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun i ↦ f (s i) - g (s i)) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    simp only [qsvtTransform_eq]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hsub, spectralOpNorm_unitary_mul_conjTranspose, Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hε).mpr hfg

/-! ### Part B: QSP `SU(2)` Unitarity, Polynomial Structure, Symmetry, and Ansatz -/

/-- `zRot α` is in `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`). -/
theorem zRot_mem_specialUnitaryGroup (α : ℝ) :
    zRot α ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]
  · rw [Matrix.det_fin_two]
    simp [← Complex.exp_add]

/-- Matrix-exponential bridge: `zRot α` equals `Matrix.exp ((i * α) • diag(1, -1))`
(corresponding to `exp(i α Z)` in Sec. 2.2, Eq. (15a)). -/
theorem zRot_eq_exp (α : ℝ) :
    zRot α = NormedSpace.exp (Matrix.diagonal ![(Complex.I * α : ℂ), -(Complex.I * α : ℂ)]) := by
  rw [Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [← Complex.exp_eq_exp_ℂ]

/-- `qspSignal s` is in `SU(2)` for all `s ∈ [-1, 1]` (Sec. 2.2, Eq. (15b)). -/
theorem qspSignal_mem_specialUnitaryGroup {s : ℝ} (hs : |s| ≤ 1) :
    qspSignal s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h1s : 0 ≤ 1 - s ^ 2 := by
    have : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
    linarith
  have hsq : (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 = (1 - (s : ℂ) ^ 2) := by
    norm_cast
    exact Real.sq_sqrt h1s
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · have hmul : -(Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ) *
        (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ))) = 1 - (s : ℂ) ^ 2 := by
      calc -(Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ) *
              (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)))
          = -(Complex.I ^ 2) * (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 := by ring
        _ = 1 - (s : ℂ) ^ 2 := by rw [Complex.I_sq, hsq]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hmul
    · ring
    · ring
    · linear_combination hmul
  · rw [Matrix.det_fin_two]
    simp only [qspSignal_apply_zero_zero, qspSignal_apply_zero_one, qspSignal_apply_one_zero,
      qspSignal_apply_one_one]
    have hmul : (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)) *
        (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)) = -(1 - (s : ℂ) ^ 2) := by
      calc (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ)) *
            (Complex.I * (Real.sqrt (1 - s ^ 2) : ℂ))
          = Complex.I ^ 2 * (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 := by ring
        _ = -(1 - (s : ℂ) ^ 2) := by rw [Complex.I_sq, hsq]; ring
    linear_combination -hmul

/-- For all `s ∈ [-1, 1]` and all angle sequences `α`, `U[α](s) ∈ SU(2)`
(Sec. 2.2, Eq. (15a)). -/
theorem qspUnitary_mem_specialUnitaryGroup {n : ℕ} (α : Fin (n + 1) → ℝ)
    {s : ℝ} (hs : |s| ≤ 1) :
    qspUnitary α s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  induction n with
  | zero =>
    rw [qspUnitary_zero]
    exact zRot_mem_specialUnitaryGroup (α 0)
  | succ k ih =>
    rw [qspUnitary_succ]
    exact Submonoid.mul_mem _ (ih (Fin.init α))
      (Submonoid.mul_mem _ (qspSignal_mem_specialUnitaryGroup hs)
        (zRot_mem_specialUnitaryGroup _))

/-- Boundedness of the QSP polynomial: `|P[α](s)| ≤ 1` for all `s ∈ [-1, 1]`
(Sec. 2.2, Eq. (15c)). -/
theorem abs_qspPoly_le_one {n : ℕ} (α : Fin (n + 1) → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |qspPoly α s| ≤ 1 := by
  rw [qspPoly_eq_re]
  have hU : qspUnitary α s ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (qspUnitary_mem_specialUnitaryGroup α hs)
  exact le_trans (Complex.abs_re_le_norm _) (entry_norm_bound_of_unitary hU 0 0)

/-- Complex QSP polynomial pair `(P_c, Q_c) ∈ ℂ[X] × ℂ[X]` generated inductively by `α`
such that `U[α](s) = [[P_c(s), i Q_c(s) √(1 - s²)], [i Q_c(s)* √(1 - s²), P_c(s)*]]`. -/
noncomputable def qspPolyPair : {n : ℕ} → (Fin (n + 1) → ℝ) → Polynomial ℂ × Polynomial ℂ
  | 0, α => (Polynomial.C (Complex.exp (Complex.I * α 0)), 0)
  | _ + 1, α =>
      let pq := qspPolyPair (Fin.init α)
      let β := α (Fin.last _)
      (Polynomial.C (Complex.exp (Complex.I * β)) *
          (Polynomial.X * pq.1 - (1 - Polynomial.X ^ 2) * pq.2),
       Polynomial.C (Complex.exp (-(Complex.I * β))) *
          (pq.1 + Polynomial.X * pq.2))

/-- Base equation (`n = 0`) for `qspPolyPair`. -/
@[simp]
theorem qspPolyPair_zero (α : Fin 1 → ℝ) :
    qspPolyPair α = (Polynomial.C (Complex.exp (Complex.I * α 0)), 0) := by
  rfl

/-- Recursive step equation for `qspPolyPair`. -/
@[simp]
theorem qspPolyPair_succ {n : ℕ} (α : Fin (n + 2) → ℝ) :
    qspPolyPair α =
      (Polynomial.C (Complex.exp (Complex.I * α (Fin.last (n + 1)))) *
          (Polynomial.X * (qspPolyPair (Fin.init α)).1 -
            (1 - Polynomial.X ^ 2) * (qspPolyPair (Fin.init α)).2),
       Polynomial.C (Complex.exp (-(Complex.I * α (Fin.last (n + 1))))) *
          ((qspPolyPair (Fin.init α)).1 + Polynomial.X * (qspPolyPair (Fin.init α)).2)) := by
  rfl

/-- **QSP Polynomial Structure Theorem (Sec. 2.2, Eq. (15)):**
For `s ∈ [-1, 1]`, the entries of `U[α](s)` are given explicitly by `(P_c, Q_c) = qspPolyPair α`,
with `deg P_c ≤ n`, `deg Q_c ≤ n - 1`, and definite parity `P_c(-z) = (-1)^n P_c(z)`,
`Q_c(-z) = -(-1)^n Q_c(z)`. -/
theorem qspUnitary_poly_structure {n : ℕ} (α : Fin (n + 1) → ℝ) :
    let P := (qspPolyPair α).1
    let Q := (qspPolyPair α).2
    (∀ s : ℝ, |s| ≤ 1 →
      qspUnitary α s 0 0 = P.eval (s : ℂ) ∧
      qspUnitary α s 0 1 = Complex.I * Q.eval (s : ℂ) * (Real.sqrt (1 - s ^ 2) : ℂ) ∧
      qspUnitary α s 1 0 = Complex.I * star (Q.eval (s : ℂ)) * (Real.sqrt (1 - s ^ 2) : ℂ) ∧
      qspUnitary α s 1 1 = star (P.eval (s : ℂ))) ∧
    P.natDegree ≤ n ∧
    (∀ m : ℕ, n = m + 1 → Q.natDegree ≤ m) ∧
    (∀ z : ℂ, P.eval (-z) = (-1 : ℂ) ^ n * P.eval z) ∧
    (∀ z : ℂ, Q.eval (-z) = -((-1 : ℂ) ^ n) * Q.eval z) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s _
      simp [← Complex.exp_conj]
    · simp
    · intro m hm; omega
    · intro z; simp
    · intro z; simp
  | succ k ih =>
    obtain ⟨hU, hdegP, hdegQ, hparP, hparQ⟩ := ih (Fin.init α)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      have h1s : 0 ≤ 1 - s ^ 2 := by
        have : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs]
        linarith
      have hsq : (Real.sqrt (1 - s ^ 2) : ℂ) ^ 2 = (1 - (s : ℂ) ^ 2) := by
        norm_cast
        exact Real.sq_sqrt h1s
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      obtain ⟨h00, h01, h10, h11⟩ := hU s hs
      have hexp_conj : (starRingEnd ℂ) (Complex.exp (Complex.I * (α (Fin.last (k + 1)) : ℂ))) =
          Complex.exp (-(Complex.I * (α (Fin.last (k + 1)) : ℂ))) := by
        rw [← Complex.exp_conj]; simp
      have hexp_conj' :
          (starRingEnd ℂ) (Complex.exp (-(Complex.I * (α (Fin.last (k + 1)) : ℂ)))) =
          Complex.exp (Complex.I * (α (Fin.last (k + 1)) : ℂ)) := by
        rw [← Complex.exp_conj]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [qspUnitary_succ, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, qspSignal_apply_zero_zero,
          qspSignal_apply_zero_one, qspSignal_apply_one_zero, qspSignal_apply_one_one,
          zRot_apply_zero_zero, zRot_apply_one_zero, h00, h01, qspPolyPair_succ,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_pow]
        linear_combination
          Complex.exp (Complex.I * (α (Fin.last (k + 1)) : ℂ)) *
            (qspPolyPair (Fin.init α)).2.eval (s : ℂ) *
            (hsq * Complex.I ^ 2 + (1 - (s : ℂ) ^ 2) * hI2)
      · rw [qspUnitary_succ, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, qspSignal_apply_zero_zero,
          qspSignal_apply_zero_one, qspSignal_apply_one_zero, qspSignal_apply_one_one,
          zRot_apply_zero_one, zRot_apply_one_one, h00, h01, qspPolyPair_succ,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        ring
      · rw [qspUnitary_succ, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, qspSignal_apply_zero_zero,
          qspSignal_apply_zero_one, qspSignal_apply_one_zero, qspSignal_apply_one_one,
          zRot_apply_zero_zero, zRot_apply_one_zero, h10, h11, qspPolyPair_succ,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          star_mul, star_add, Complex.star_def, Complex.conj_ofReal, hexp_conj']
        ring
      · rw [qspUnitary_succ, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, qspSignal_apply_zero_zero,
          qspSignal_apply_zero_one, qspSignal_apply_one_zero, qspSignal_apply_one_one,
          zRot_apply_zero_one, zRot_apply_one_one, h10, h11, qspPolyPair_succ,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_pow, star_mul, star_sub, star_one, star_pow,
          Complex.star_def, Complex.conj_ofReal, hexp_conj]
        linear_combination
          Complex.exp (-(Complex.I * (α (Fin.last (k + 1)) : ℂ))) *
            (starRingEnd ℂ) ((qspPolyPair (Fin.init α)).2.eval (s : ℂ)) *
            (hsq * Complex.I ^ 2 + (1 - (s : ℂ) ^ 2) * hI2)
    · rw [qspPolyPair_succ]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        simp only [Polynomial.natDegree_X]
        omega
      · cases k with
        | zero =>
          simp [qspPolyPair_zero]
        | succ m =>
          have hdegQ' := hdegQ m rfl
          refine le_trans Polynomial.natDegree_mul_le ?_
          have h1X2 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
            · simp
            · simp
          omega
    · intro m hm
      have hmk : k = m := by omega
      subst hmk
      rw [qspPolyPair_succ]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le hdegP ?_)
      cases k with
      | zero =>
        simp [qspPolyPair_zero]
      | succ r =>
        have hdegQ' := hdegQ r rfl
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp only [Polynomial.natDegree_X]
        omega
    · intro z
      simp only [qspPolyPair_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, pow_succ]
      rw [hparP z, hparQ z]
      ring
    · intro z
      simp only [qspPolyPair_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, pow_succ]
      rw [hparP z, hparQ z]
      ring

/-- Every QSP function `P[α](s) = Re(U_{00}[α](s))` agrees on `[-1, 1]` with a genuine real
polynomial `P ∈ ℝ[X]` of degree `≤ n` and definite parity `P(-s) = (-1)^n P(s)`
(Sec. 2.1–2.2, `main.tex:218`, Eq. (15c)). -/
theorem qspPoly_exists_real_poly {n : ℕ} (α : Fin (n + 1) → ℝ) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ n ∧
      (∀ s : ℝ, P.eval (-s) = (-1 : ℝ) ^ n * P.eval s) ∧
      (∀ s : ℝ, |s| ≤ 1 → qspPoly α s = P.eval s) := by
  obtain ⟨hU, hdegP, _, hparP, _⟩ := qspUnitary_poly_structure α
  set Pc := (qspPolyPair α).1
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.C ((Pc.coeff k).re) * Polynomial.X ^ k
  have hPeval : ∀ s : ℝ, P.eval s = (Pc.eval (s : ℂ)).re := by
    intro s
    have hPc_sum : Pc.eval (s : ℂ) = ∑ k ∈ Finset.range (n + 1), Pc.coeff k * (s : ℂ) ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegP) (s : ℂ)
    rw [hPc_sum, Complex.re_sum]
    change Polynomial.evalRingHom s P = _
    simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcast : ((s : ℂ) ^ k) = ((s ^ k : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine ⟨P, ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow]
    omega
  · intro s
    rw [hPeval (-s), hPeval s]
    have hneg := hparP (s : ℂ)
    rw [← Complex.ofReal_neg] at hneg
    rw [hneg]
    have hpow : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro s hs
    rw [qspPoly_eq_re, (hU s hs).1, hPeval s]

/-- For even angle count `N_a = 2m + 2` (odd degree `N_c = 2m + 1`), `P[α](s)` is an odd
function on `[-1, 1]` (Sec. 2.2, `main.tex:299-303`). -/
theorem qspPoly_odd_of_odd_deg {m : ℕ} (α : Fin (2 * m + 2) → ℝ)
    {s : ℝ} (hs : |s| ≤ 1) :
    qspPoly α (-s) = -qspPoly α s := by
  obtain ⟨P, _, hpar, heval⟩ := qspPoly_exists_real_poly α
  have hneg_abs : |-s| ≤ 1 := by rwa [abs_neg]
  rw [heval (-s) hneg_abs, heval s hs, hpar s]
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [hpow]
  ring

/-- Left-cons factorization of `qspUnitary`: `U[α](s) = zRot (α 0) * W(s) * U[tail α](s)`. -/
theorem qspUnitary_cons {n : ℕ} (α : Fin (n + 2) → ℝ) (s : ℝ) :
    qspUnitary α s = zRot (α 0) * qspSignal s * qspUnitary (Fin.tail α) s := by
  induction n with
  | zero =>
    rw [qspUnitary_succ, qspUnitary_zero, qspUnitary_zero, Matrix.mul_assoc]
    rfl
  | succ k ih =>
    have h0 : Fin.init α 0 = α 0 := rfl
    have hinit_tail : Fin.tail (Fin.init α) = Fin.init (Fin.tail α) := by
      funext j
      simp [Fin.tail, Fin.init]
    have hlast : (Fin.tail α) (Fin.last (k + 1)) = α (Fin.last (k + 2)) := by
      simp [Fin.tail, Fin.last]
    calc qspUnitary α s
        = qspUnitary (Fin.init α) s * (qspSignal s * zRot (α (Fin.last (k + 2)))) :=
          qspUnitary_succ α s
      _ = (zRot (Fin.init α 0) * qspSignal s * qspUnitary (Fin.tail (Fin.init α)) s) *
            (qspSignal s * zRot (α (Fin.last (k + 2)))) := by rw [ih (Fin.init α)]
      _ = zRot (α 0) * qspSignal s *
            (qspUnitary (Fin.init (Fin.tail α)) s *
              (qspSignal s * zRot ((Fin.tail α) (Fin.last (k + 1))))) := by
          rw [h0, hinit_tail, hlast]
          simp only [Matrix.mul_assoc]
      _ = zRot (α 0) * qspSignal s * qspUnitary (Fin.tail α) s := by
          rw [← qspUnitary_succ (Fin.tail α) s]

/-- Reversing the QSP angle sequence transposes the `SU(2)` unitary:
`U[α^rev](s) = U[α](s)ᵀ` (Sec. 2.2, `main.tex:326`). -/
theorem qspUnitary_reverse {n : ℕ} (α : Fin (n + 1) → ℝ) (s : ℝ) :
    qspUnitary (fun j ↦ α j.rev) s = (qspUnitary α s)ᵀ := by
  have hzT : ∀ a : ℝ, (zRot a)ᵀ = zRot a := by
    intro a; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWT : (qspSignal s)ᵀ = qspSignal s := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  induction n with
  | zero =>
    rw [qspUnitary_zero, qspUnitary_zero, hzT]
    rfl
  | succ k ih =>
    rw [qspUnitary_cons, qspUnitary_succ α s, Matrix.transpose_mul, Matrix.transpose_mul,
      hzT, hWT, ← ih (Fin.init α)]
    have htail : Fin.tail (fun j : Fin (k + 2) ↦ α j.rev) =
        fun j : Fin (k + 1) ↦ (Fin.init α) j.rev := by
      funext j
      simp only [Fin.tail, Fin.init, Fin.castSucc, Fin.succ]
      congr 1
      ext
      simp only [Fin.val_rev, Fin.val_castAdd]
      omega
    rw [Fin.rev_zero, htail, Matrix.mul_assoc]

/-- **Symmetric QSP Phase-Factor Theorem (Sec. 2.2, `main.tex:326`):**
If `α` is inversion-symmetric (`α_j = α_{N_a - 1 - j}`), then `U[α](s)` is symmetric
(`U[α](s)ᵀ = U[α](s)`). -/
theorem qspUnitary_isSymm_of_symmetric {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : IsSymmetricAngles α) (s : ℝ) :
    (qspUnitary α s)ᵀ = qspUnitary α s := by
  rw [← qspUnitary_reverse]
  congr 1
  funext j
  exact ((isSymmetricAngles_iff α).mp hα j).symm

/-- Powers of the QSP signal operator `W(s)^n` evaluate the Chebyshev polynomials `T_n(s)` on
the diagonal and `i U_{n-1}(s) √(1 - s²)` off the diagonal (for `s ∈ [-1, 1]`). -/
theorem qspSignal_pow {s : ℝ} (hs : |s| ≤ 1) (n : ℕ) :
    (qspSignal s ^ n) 0 0 = (((Polynomial.Chebyshev.T ℝ n).eval s : ℝ) : ℂ) ∧
    (qspSignal s ^ n) 0 1 =
      Complex.I * (((Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval s *
        Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ∧
    (qspSignal s ^ n) 1 0 =
      Complex.I * (((Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval s *
        Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ∧
    (qspSignal s ^ n) 1 1 = (((Polynomial.Chebyshev.T ℝ n).eval s : ℝ) : ℂ) := by
  have hsIcc : -1 ≤ s ∧ s ≤ 1 := abs_le.mp hs
  set θ := Real.arccos s
  have hcos : Real.cos θ = s := Real.cos_arccos hsIcc.1 hsIcc.2
  have hsin : Real.sin θ = Real.sqrt (1 - s ^ 2) := Real.sin_arccos s
  have hpow : ∀ k : ℕ,
      (qspSignal s ^ k) 0 0 = (Real.cos (k * θ) : ℂ) ∧
      (qspSignal s ^ k) 0 1 = Complex.I * (Real.sin (k * θ) : ℂ) ∧
      (qspSignal s ^ k) 1 0 = Complex.I * (Real.sin (k * θ) : ℂ) ∧
      (qspSignal s ^ k) 1 1 = (Real.cos (k * θ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      obtain ⟨h00, h01, h10, h11⟩ := ih
      rw [pow_succ]
      have hadd : ((r + 1 : ℕ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
        simp only [qspSignal_apply_zero_zero, qspSignal_apply_one_zero]
        rw [← hsin, ← hcos, hadd, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_mul]
        linear_combination (Real.sin (r * θ) : ℂ) * (Real.sin θ : ℂ) * hI2
      · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
        simp only [qspSignal_apply_zero_one, qspSignal_apply_one_one]
        rw [← hsin, ← hcos, hadd, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_mul]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
        simp only [qspSignal_apply_zero_zero, qspSignal_apply_one_zero]
        rw [← hsin, ← hcos, hadd, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_mul]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
        simp only [qspSignal_apply_zero_one, qspSignal_apply_one_one]
        rw [← hsin, ← hcos, hadd, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_mul]
        linear_combination (Real.sin (r * θ) : ℂ) * (Real.sin θ : ℂ) * hI2
  obtain ⟨h00, h01, h10, h11⟩ := hpow n
  have hT : (Polynomial.Chebyshev.T ℝ n).eval s = Real.cos (n * θ) := by
    rw [← hcos]
    exact Polynomial.Chebyshev.T_real_cos (n := (n : ℤ)) (θ := θ)
  have hU : (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval s * Real.sqrt (1 - s ^ 2) =
      Real.sin (n * θ) := by
    rw [← hsin, ← hcos]
    have h := Polynomial.Chebyshev.U_real_cos (n := (n : ℤ) - 1) (θ := θ)
    have hcast : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = (n : ℝ) * θ := by push_cast; ring
    rwa [hcast] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h00, hT]
  · rw [h01, hU]
  · rw [h10, hU]
  · rw [h11, hT]

private lemma qspUnitary_zero_interior {n : ℕ} (hn : 1 ≤ n) (α : Fin (n + 1) → ℝ)
    (hzero : ∀ j : Fin (n + 1), j ≠ 0 → j ≠ Fin.last n → α j = 0) (s : ℝ) :
    qspUnitary α s = zRot (α 0) * qspSignal s ^ n * zRot (α (Fin.last n)) := by
  have hz0 : zRot 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [qspUnitary_succ, qspUnitary_zero, pow_one, Matrix.mul_assoc]
      rfl
    | succ r =>
      rw [qspUnitary_succ]
      have hinit_zero : ∀ j : Fin (r + 2), j ≠ 0 → j ≠ Fin.last (r + 1) →
          Fin.init α j = 0 := by
        intro j hj0 hjl
        apply hzero j.castSucc
        · intro h; exact hj0 (Fin.ext (by simpa using congr_arg Fin.val h))
        · intro h
          have hv : (j : ℕ) = r + 2 := by simpa using congr_arg Fin.val h
          omega
      have hlast_init : Fin.init α (Fin.last (r + 1)) = 0 := by
        apply hzero (Fin.last (r + 1)).castSucc
        · intro h
          have hv : r + 1 = 0 := by simpa using congr_arg Fin.val h
          omega
        · intro h
          have hv : r + 1 = r + 2 := by simpa using congr_arg Fin.val h
          omega
      rw [ih (by omega) (Fin.init α) hinit_zero, hlast_init, hz0, Matrix.mul_one]
      have h0 : Fin.init α 0 = α 0 := rfl
      rw [h0]
      calc zRot (α 0) * qspSignal s ^ (r + 1) * (qspSignal s * zRot (α (Fin.last (r + 2))))
          = zRot (α 0) * (qspSignal s ^ (r + 1) * qspSignal s) *
              zRot (α (Fin.last (r + 2))) := by simp only [Matrix.mul_assoc]
        _ = zRot (α 0) * qspSignal s ^ (r + 2) * zRot (α (Fin.last (r + 2))) := by
            rw [← pow_succ]

/-- **Zero-Polynomial Starting Ansatz Theorem (Sec. 2.2, `main.tex:332`):**
For `N_a = n + 1 ≥ 2`, the initial minimization ansatz `α_0 = α_{N_a - 1} = π/4` and `α_j = 0`
for `1 ≤ j ≤ N_a - 2` (equivalently `θ_j = 0` for all `j`) produces the identically zero QSP
polynomial `P[α](s) = 0` for every `s ∈ [-1, 1]`. -/
theorem qspPoly_ansatz_eq_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : |s| ≤ 1) :
    qspPoly (thetaToAlpha (fun _ : Fin (n + 1) ↦ (0 : ℝ))) s = 0 := by
  set α := thetaToAlpha (fun _ : Fin (n + 1) ↦ (0 : ℝ))
  have hzero : ∀ j : Fin (n + 1), j ≠ 0 → j ≠ Fin.last n → α j = 0 := by
    intro j hj0 hjl
    simp [α, thetaToAlpha_eq, hj0, hjl]
  have h0 : α 0 = Real.pi / 4 := by simp [α, thetaToAlpha_eq]
  have hlast : α (Fin.last n) = Real.pi / 4 := by simp [α, thetaToAlpha_eq]
  rw [qspPoly_eq_re, qspUnitary_zero_interior hn α hzero s, h0, hlast]
  have hdiag : (zRot (Real.pi / 4) * qspSignal s ^ n * zRot (Real.pi / 4)) 0 0 =
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (qspSignal s ^ n) 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, zRot_apply_zero_zero, zRot_apply_zero_one,
      zRot_apply_one_zero, zero_mul, mul_zero, add_zero]
    have hadd : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * (qspSignal s ^ n) 0 0 *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
        = (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * (qspSignal s ^ n) 0 0 := by
          ring
      _ = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (qspSignal s ^ n) 0 0 := by
          rw [hadd]
  rw [hdiag, (qspSignal_pow hs n).1]
  have hexpI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_div, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hexpI]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Phase-Conversion Bijections (Eqs. 16 & 19) -/

/-- `alphaToPhi` is a left inverse of `phiToAlpha` (Eq. (16)). -/
theorem alphaToPhi_phiToAlpha {n : ℕ} (φ : Fin (n + 1) → ℝ) :
    alphaToPhi (phiToAlpha φ) = φ := by
  funext j
  rw [alphaToPhi_eq, phiToAlpha_eq]
  split_ifs <;> ring

/-- `phiToAlpha` is a left inverse of `alphaToPhi` (Eq. (16)). -/
theorem phiToAlpha_alphaToPhi {n : ℕ} (α : Fin (n + 1) → ℝ) :
    phiToAlpha (alphaToPhi α) = α := by
  funext j
  rw [phiToAlpha_eq, alphaToPhi_eq]
  split_ifs <;> ring

/-- `thetaToPhi` is a left inverse of `phiToTheta` (Eq. (19)). -/
theorem thetaToPhi_phiToTheta {N_a : ℕ} (φ : Fin N_a → ℝ) :
    thetaToPhi (phiToTheta φ) = φ := by
  funext j
  rw [thetaToPhi_eq, phiToTheta_eq]
  ring

/-- `phiToTheta` is a left inverse of `thetaToPhi` (Eq. (19)). -/
theorem phiToTheta_thetaToPhi {N_a : ℕ} (θ : Fin N_a → ℝ) :
    phiToTheta (thetaToPhi θ) = θ := by
  funext j
  rw [phiToTheta_eq, thetaToPhi_eq]
  ring

private lemma endpoint_rev_iff {n : ℕ} (j : Fin (n + 1)) :
    (j.rev = 0 ∨ j.rev = Fin.last n) ↔ (j = 0 ∨ j = Fin.last n) := by
  constructor
  · rintro (h | h)
    · right; have := congr_arg Fin.rev h; simpa using this
    · left; have := congr_arg Fin.rev h; simpa using this
  · rintro (h | h)
    · right; subst h; simp
    · left; subst h; simp

/-- `phiToAlpha` preserves inversion symmetry (Sec. 2.2, `main.tex:326`). -/
theorem isSymmetricAngles_phiToAlpha {n : ℕ} {φ : Fin (n + 1) → ℝ}
    (hφ : IsSymmetricAngles φ) : IsSymmetricAngles (phiToAlpha φ) := by
  rw [isSymmetricAngles_iff] at hφ ⊢
  intro j
  simp only [phiToAlpha_eq, endpoint_rev_iff, hφ j]

/-- `alphaToPhi` preserves inversion symmetry. -/
theorem isSymmetricAngles_alphaToPhi {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα : IsSymmetricAngles α) : IsSymmetricAngles (alphaToPhi α) := by
  rw [isSymmetricAngles_iff] at hα ⊢
  intro j
  simp only [alphaToPhi_eq, endpoint_rev_iff, hα j]

/-- `phiToTheta` preserves inversion symmetry. -/
theorem isSymmetricAngles_phiToTheta {N_a : ℕ} {φ : Fin N_a → ℝ}
    (hφ : IsSymmetricAngles φ) : IsSymmetricAngles (phiToTheta φ) := by
  rw [isSymmetricAngles_iff] at hφ ⊢
  intro j
  rw [phiToTheta_eq, phiToTheta_eq, hφ j]

/-- `thetaToPhi` preserves inversion symmetry. -/
theorem isSymmetricAngles_thetaToPhi {N_a : ℕ} {θ : Fin N_a → ℝ}
    (hθ : IsSymmetricAngles θ) : IsSymmetricAngles (thetaToPhi θ) := by
  rw [isSymmetricAngles_iff] at hθ ⊢
  intro j
  rw [thetaToPhi_eq, thetaToPhi_eq, hθ j]

/-- `thetaToAlpha` preserves inversion symmetry. -/
theorem isSymmetricAngles_thetaToAlpha {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : IsSymmetricAngles θ) : IsSymmetricAngles (thetaToAlpha θ) := by
  rw [isSymmetricAngles_iff] at hθ ⊢
  intro j
  simp only [thetaToAlpha_eq, endpoint_rev_iff, hθ j]

end Papers.arxiv_2408_15453
