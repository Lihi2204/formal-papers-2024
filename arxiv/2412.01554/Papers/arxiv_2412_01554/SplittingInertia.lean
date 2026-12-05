module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "A note on indefinite matrix
   splitting and preconditioning", arXiv:2412.01554, https://arxiv.org/abs/2412.01554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PencilInertia
public import PaperLib.Analysis.Matrix.PencilVariation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Stationary Iteration, Homotopy Pencil, and the Main Inertia Lemma

This module formalizes the stationary iteration convergence and non-contraction criteria, Hermitian
inertia and definiteness characterizations, the homotopy pencil `T(θ) = (1 - θ) A + θ M`, the
Main Lemma over `[RCLike 𝕜]` (covering both real symmetric and complex Hermitian matrices as in
Remark 1), Remarks 2 and 3 (including realness of generalized eigenvalues when either `A` or `M` is
definite), and positive-definite preconditioning similarity with Sylvester inertia invariance.

## Main declarations

* `Papers.«arxiv-2412.01554».homotopyPencil`: the linear matrix homotopy
  `T(θ) = (1 - θ) A + θ M`.
* `Papers.«arxiv-2412.01554».forall_tendsto_splittingStep_iterate_complex_iff_ball_one` and
  `Papers.«arxiv-2412.01554».forall_tendsto_splittingStep_iterate_real_iff_ball_one`: contraction
  equivalences placing eigenvalues of `M⁻¹ * A` inside the open unit ball `B(1, 1)`.
* `Papers.«arxiv-2412.01554».not_contractive_of_eigenvalue_re_nonpos`: non-contraction whenever
  `M⁻¹ * A` has an eigenvalue with nonpositive real part.
* `Papers.«arxiv-2412.01554».mainLemma_homotopy_singular_of_inertia_ne`,
  `Papers.«arxiv-2412.01554».mainLemma_neg_eigenvalue_of_inertia_ne`, and
  `Papers.«arxiv-2412.01554».mainLemma_not_contractive_of_inertia_ne`: the Main Lemma over
  `[RCLike 𝕜]` (and Remark 1) showing differing inertia forces a singular homotopy point
  `θ ∈ (0, 1)`, a negative real eigenvalue `θ / (θ - 1)` of `M⁻¹ * A`, and non-contraction.
* `Papers.«arxiv-2412.01554».remark2_same_inertia_not_contractive`: equal-inertia non-contractive
  `2 × 2` witness (`A = diag(1, -1)`, `M = -A`).
* `Papers.«arxiv-2412.01554».remark3_same_inertia_nonreal_eigenvalue` and
  `Papers.«arxiv-2412.01554».definite_pencil_eigenvalues_real`: Remark 3 non-real witness and
  realness of generalized eigenvalues when `A` or `M` is positive or negative definite.
* `Papers.«arxiv-2412.01554».posDef_precond_similarity`: positive-definite preconditioning
  similarity `(M^(1/2))ᴴ * (M⁻¹ * A) * M^(-1/2) = M^(-1/2) * A * M^(-1/2)` and inertia equality.

## Source correspondence

Corresponds to `indefsplit_revised.tex` (`arXiv:2412.01554`):

* Section "Introduction and Main Result" (`\ref{statit}`, lines 130–141):
  `splittingIterMatrix_eq_one_sub_inv_mul`,
  `forall_tendsto_splittingStep_iterate_complex_iff_ball_one`,
  `forall_tendsto_splittingStep_iterate_real_iff_ball_one`,
  `not_contractive_of_eigenvalue_re_nonpos`.
* Inertia and definiteness (lines 204–208): `posInertia_add_negInertia_eq_card_of_isUnit`,
  `posDef_iff_inertia_eq`, `negDef_iff_inertia_eq`.
* Main Lemma, `\label{T}`, and Remark 1 (lines 210–233): `homotopyPencil`,
  `mainLemma_homotopy_singular_of_inertia_ne`, `mainLemma_neg_eigenvalue_of_inertia_ne`,
  `mainLemma_not_contractive_of_inertia_ne`.
* Remark 2 (lines 236–238): `remark2_same_inertia_not_contractive`.
* Remark 3 (lines 241–248): `remark3_same_inertia_nonreal_eigenvalue`,
  `definite_pencil_eigenvalues_real`.
* Definite preconditioning similarity (lines 259–277): `posDef_precond_similarity`.
-/

public section

namespace Papers.arxiv_2412_01554

open Filter Matrix
open scoped ComplexOrder Finset InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Homotopy Pencil Definition and Algebraic Identities -/

section HomotopyPencil

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- The linear homotopy matrix pencil `T(θ) = (1 - θ) A + θ M` connecting `T(0) = A` to
`T(1) = M`. -/
@[expose] def homotopyPencil (A M : Matrix ι ι 𝕜) (θ : ℝ) : Matrix ι ι 𝕜 :=
  (1 - (θ : 𝕜)) • A + (θ : 𝕜) • M

/-- Defining formula for `homotopyPencil`. -/
theorem homotopyPencil_def (A M : Matrix ι ι 𝕜) (θ : ℝ) :
    homotopyPencil A M θ = (1 - (θ : 𝕜)) • A + (θ : 𝕜) • M :=
  rfl

/-- At `θ = 0`, `homotopyPencil A M 0 = A`. -/
@[simp]
theorem homotopyPencil_zero (A M : Matrix ι ι 𝕜) :
    homotopyPencil A M 0 = A := by
  simp [homotopyPencil]

/-- At `θ = 1`, `homotopyPencil A M 1 = M`. -/
@[simp]
theorem homotopyPencil_one (A M : Matrix ι ι 𝕜) :
    homotopyPencil A M 1 = M := by
  simp [homotopyPencil]

/-- Expressing `homotopyPencil A M θ` as the Hermitian perturbation `A + θ • (M - A)`. -/
theorem homotopyPencil_eq_add_smul (A M : Matrix ι ι 𝕜) (θ : ℝ) :
    homotopyPencil A M θ = A + (θ : 𝕜) • (M - A) := by
  rw [homotopyPencil_def, sub_smul, one_smul, smul_sub]
  abel

/-- Negating both endpoints negates the homotopy pencil. -/
theorem homotopyPencil_neg (A M : Matrix ι ι 𝕜) (θ : ℝ) :
    homotopyPencil (-A) (-M) θ = -homotopyPencil A M θ := by
  simp only [homotopyPencil_def, smul_neg, neg_add]

/-- Reversing `A` and `M` corresponds to replacing `θ` by `1 - θ`. -/
theorem homotopyPencil_swap (A M : Matrix ι ι 𝕜) (θ : ℝ) :
    homotopyPencil M A θ = homotopyPencil A M (1 - θ) := by
  simp only [homotopyPencil_def, RCLike.ofReal_sub, RCLike.ofReal_one]
  rw [sub_sub_cancel, add_comm]

/-- If `A` and `M` are Hermitian, then `homotopyPencil A M θ` is Hermitian for every `θ : ℝ`. -/
theorem isHermitian_homotopyPencil {A M : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (θ : ℝ) :
    (homotopyPencil A M θ).IsHermitian := by
  rw [homotopyPencil_eq_add_smul]
  exact hA.add_real_smul (hM.sub hA) θ

/-- For `θ ≠ 1` and invertible `M`, `homotopyPencil A M θ` factors through
`M⁻¹ * A - (θ / (θ - 1)) • 1`. -/
theorem homotopyPencil_eq_smul_mul_sub_one [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι 𝕜} (hM : IsUnit M) {θ : ℝ} (hθ : θ ≠ 1) :
    homotopyPencil A M θ =
      ((1 - θ : ℝ) : 𝕜) • M * (M⁻¹ * A - ((θ / (θ - 1) : ℝ) : 𝕜) • 1) := by
  have hθ1_real : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdiv : (1 - (θ : 𝕜)) * ((θ / (θ - 1) : ℝ) : 𝕜) = -(θ : 𝕜) := by
    rw [RCLike.ofReal_div, RCLike.ofReal_sub, RCLike.ofReal_one]
    have hθ1 : (θ : 𝕜) - 1 ≠ 0 := by
      rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, ne_eq, RCLike.ofReal_eq_zero]
      exact hθ1_real
    calc
      (1 - (θ : 𝕜)) * ((θ : 𝕜) / ((θ : 𝕜) - 1))
          = (-((θ : 𝕜) - 1)) * ((θ : 𝕜) / ((θ : 𝕜) - 1)) := by ring
      _ = -(θ : 𝕜) := by rw [neg_mul, mul_div_cancel₀ _ hθ1]
  rw [homotopyPencil_def, RCLike.ofReal_sub, RCLike.ofReal_one, Matrix.smul_mul,
    Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdetM, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, hdiv, neg_smul, sub_neg_eq_add]

/-- A real value `θ ≠ 1` makes `homotopyPencil A M θ` singular if and only if
`det (M⁻¹ * A - (θ / (θ - 1)) • 1) = 0`. -/
theorem homotopyPencil_det_eq_zero_iff [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι 𝕜} (hM : IsUnit M) {θ : ℝ} (hθ : θ ≠ 1) :
    (homotopyPencil A M θ).det = 0 ↔
      (M⁻¹ * A - ((θ / (θ - 1) : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜)).det = 0 := by
  rw [homotopyPencil_eq_smul_mul_sub_one hM hθ, Matrix.det_mul, Matrix.det_smul, mul_eq_zero]
  have h1θ : (1 - (θ : 𝕜)) ≠ 0 := by
    rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub]
    exact RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hθ.symm)
  have hdetM : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  simp [h1θ, hdetM]

end HomotopyPencil

/-! ### 2. Stationary Iteration Convergence and Non-Contraction Criteria -/

section StationaryIteration

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]

/-- For a splitting `A = M - N` with `M` a unit, the splitting iteration matrix satisfies
`M⁻¹ * N = 1 - M⁻¹ * A`. -/
theorem splittingIterMatrix_eq_one_sub_inv_mul [RCLike 𝕜] {A M N : Matrix ι ι 𝕜}
    (hsplit : A.IsMatrixSplitting M N) :
    splittingIterMatrix M N = 1 - M⁻¹ * A := by
  have h := one_sub_splittingIterMatrix hsplit
  rw [← h, sub_sub_cancel]

private lemma inv_mul_mulVec_eq_iff_splittingIterMatrix {A M N : Matrix ι ι 𝕜} [RCLike 𝕜]
    (hsplit : A.IsMatrixSplitting M N) (μ : 𝕜) (v : ι → 𝕜) :
    (M⁻¹ * A) *ᵥ v = μ • v ↔ splittingIterMatrix M N *ᵥ v = ((1 : 𝕜) - μ) • v := by
  rw [splittingIterMatrix_eq_one_sub_inv_mul hsplit, sub_mulVec, one_mulVec, sub_smul, one_smul]
  constructor <;> intro h
  · rw [h]
  · have h1 := congrArg (v - ·) h
    simpa only [sub_sub_cancel] using h1

/-- Over `ℂ`, the stationary iteration for a nonsingular splitting `A = M - N` of an invertible
matrix `A` converges for all initial vectors and right-hand sides if and only if every eigenvalue
of `M⁻¹ * A` lies strictly inside `Metric.ball 1 1`. -/
theorem forall_tendsto_splittingStep_iterate_complex_iff_ball_one {A M N : Matrix ι ι ℂ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → (M⁻¹ * A) *ᵥ v = μ • v → μ ∈ Metric.ball (1 : ℂ) 1 := by
  rw [forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit hA,
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  refine ⟨fun h μ v hv hMA ↦ ?_, fun h μ v hv hMN ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact h (1 - μ) v hv ((inv_mul_mulVec_eq_iff_splittingIterMatrix hsplit μ v).mp hMA)
  · have hMA : (M⁻¹ * A) *ᵥ v = (1 - μ) • v :=
      (inv_mul_mulVec_eq_iff_splittingIterMatrix hsplit (1 - μ) v).mpr (by simpa using hMN)
    have hball := h (1 - μ) v hv hMA
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] at hball
    exact hball

/-- Spectrum-membership formulation over `ℂ` of stationary iteration contraction (`B(1, 1)`). -/
theorem forall_tendsto_splittingStep_iterate_complex_iff_spectrum_ball_one {A M N : Matrix ι ι ℂ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      ∀ μ ∈ spectrum ℂ (M⁻¹ * A), μ ∈ Metric.ball (1 : ℂ) 1 := by
  rw [forall_tendsto_splittingStep_iterate_complex_iff_ball_one hsplit hA]
  constructor
  · intro h μ hspec
    obtain ⟨v, hv, hMA⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
    exact h μ v hv hMA
  · intro h μ v hv hMA
    exact h μ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hMA⟩)

/-- Over `ℝ`, the stationary iteration for a nonsingular splitting `A = M - N` of an invertible
matrix `A` converges for all initial vectors and right-hand sides if and only if every complex
eigenvalue of `(M⁻¹ * A).map Complex.ofReal` lies in `Metric.ball (1 : ℂ) 1`. -/
theorem forall_tendsto_splittingStep_iterate_real_iff_ball_one {A M N : Matrix ι ι ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : ι → ℝ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 →
        ((M⁻¹ * A).map Complex.ofReal) *ᵥ v = μ • v → μ ∈ Metric.ball (1 : ℂ) 1 := by
  have hAC : IsUnit (A.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hA
  have hsplitC := isMatrixSplitting_map_ofReal hsplit
  have hMN :
      ((M⁻¹ * A).map Complex.ofReal) =
        (M.map Complex.ofReal)⁻¹ * (A.map Complex.ofReal) := by
    change (M⁻¹ * A).map Complex.ofRealHom =
      (M.map Complex.ofRealHom)⁻¹ * A.map Complex.ofRealHom
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.map_nonsing_inv Complex.ofRealHom M]
  rw [forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hA,
    ← splittingIterMatrix_map_ofReal hsplit.isUnit,
    ← forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplitC hAC,
    forall_tendsto_splittingStep_iterate_complex_iff_ball_one hsplitC hAC, hMN]

/-- If `M⁻¹ * A` has an eigenvalue `μ` with `RCLike.re μ ≤ 0` (over `[RCLike 𝕜]`), then `1 - μ`
is an eigenvalue of `splittingIterMatrix M N` of norm `≥ 1` (strictly `> 1` when `RCLike.re μ < 0`),
the stationary iteration diverges from `x₀ = A⁻¹ *ᵥ b + v`, and `1 ≤ ‖splittingIterMatrix M N‖`
(strictly `1 < ‖splittingIterMatrix M N‖` when `RCLike.re μ < 0`). -/
theorem not_contractive_of_eigenvalue_re_nonpos [RCLike 𝕜] {A M N : Matrix ι ι 𝕜}
    (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) {μ : 𝕜} {v : ι → 𝕜}
    (hv : v ≠ 0) (heig : (M⁻¹ * A) *ᵥ v = μ • v) (hre : RCLike.re μ ≤ 0) :
    1 ≤ ‖(1 : 𝕜) - μ‖ ∧
      (RCLike.re μ < 0 → 1 < ‖(1 : 𝕜) - μ‖) ∧
      (∀ b : ι → 𝕜, ∃ x₀ : ι → 𝕜,
        ¬ Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ∧
      1 ≤ ‖splittingIterMatrix M N‖ ∧
      (RCLike.re μ < 0 → 1 < ‖splittingIterMatrix M N‖) := by
  have h1μ_re : 1 ≤ RCLike.re ((1 : 𝕜) - μ) := by
    rw [map_sub, RCLike.one_re]
    linarith
  have hnorm_ge : 1 ≤ ‖(1 : 𝕜) - μ‖ :=
    h1μ_re.trans (RCLike.re_le_norm _)
  have hnorm_lt : RCLike.re μ < 0 → 1 < ‖(1 : 𝕜) - μ‖ := fun hlt ↦ by
    have hre1 : 1 < RCLike.re ((1 : 𝕜) - μ) := by
      rw [map_sub, RCLike.one_re]
      linarith
    exact hre1.trans_le (RCLike.re_le_norm _)
  have heig_iter : splittingIterMatrix M N *ᵥ v = ((1 : 𝕜) - μ) • v :=
    (inv_mul_mulVec_eq_iff_splittingIterMatrix hsplit μ v).mp heig
  have hpow : ∀ k : ℕ, (splittingIterMatrix M N ^ k) *ᵥ v = ((1 : 𝕜) - μ) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (splittingIterMatrix M N ^ (k + 1)) *ᵥ v
            = (splittingIterMatrix M N * splittingIterMatrix M N ^ k) *ᵥ v := by rw [pow_succ']
        _ = splittingIterMatrix M N *ᵥ (splittingIterMatrix M N ^ k *ᵥ v) := by
          rw [mulVec_mulVec]
        _ = splittingIterMatrix M N *ᵥ (((1 : 𝕜) - μ) ^ k • v) := by rw [ih]
        _ = ((1 : 𝕜) - μ) ^ k • (splittingIterMatrix M N *ᵥ v) := by rw [mulVec_smul]
        _ = ((1 : 𝕜) - μ) ^ k • (((1 : 𝕜) - μ) • v) := by rw [heig_iter]
        _ = ((1 : 𝕜) - μ) ^ (k + 1) • v := by rw [smul_smul, mul_comm, ← pow_succ']
  have hnonconv : ∀ b : ι → 𝕜, ∃ x₀ : ι → 𝕜,
      ¬ Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
    intro b
    refine ⟨A⁻¹ *ᵥ b + v, fun hlim ↦ ?_⟩
    have hsub : Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] (A⁻¹ *ᵥ b + v) - A⁻¹ *ᵥ b)
        atTop (nhds 0) := by
      simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := A⁻¹ *ᵥ b))
    have hseq : (fun k : ℕ ↦ (splittingStep M N b)^[k] (A⁻¹ *ᵥ b + v) - A⁻¹ *ᵥ b) =
        fun k : ℕ ↦ ((1 : 𝕜) - μ) ^ k • v := by
      ext k i
      have hk := congrFun (splittingStep_iterate_sub_inv_mulVec hsplit hA b (A⁻¹ *ᵥ b + v) k) i
      simpa [add_sub_cancel_left, hpow k] using hk
    rw [hseq] at hsub
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hsub_i₀ : Tendsto (fun k : ℕ ↦ ((1 : 𝕜) - μ) ^ k * v i₀) atTop (nhds 0) := by
      rw [tendsto_pi_nhds] at hsub
      simpa [Pi.smul_apply, smul_eq_mul] using hsub i₀
    have hnorm_lim : Tendsto (fun k : ℕ ↦ -‖((1 : 𝕜) - μ) ^ k * v i₀‖) atTop (nhds 0) := by
      simpa using hsub_i₀.norm.neg
    have hge : ∀ k : ℕ, -‖((1 : 𝕜) - μ) ^ k * v i₀‖ ≤ -‖v i₀‖ := by
      intro k
      rw [neg_le_neg_iff, norm_mul, norm_pow]
      have hpow_ge : 1 ≤ ‖(1 : 𝕜) - μ‖ ^ k := one_le_pow₀ hnorm_ge
      calc
        ‖v i₀‖ = 1 * ‖v i₀‖ := (one_mul _).symm
        _ ≤ ‖(1 : 𝕜) - μ‖ ^ k * ‖v i₀‖ :=
          mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
    have hle0 : 0 ≤ -‖v i₀‖ := le_of_tendsto hnorm_lim (Filter.Eventually.of_forall hge)
    have hpos : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀
    linarith
  have hop_norm : ‖(1 : 𝕜) - μ‖ ≤ ‖splittingIterMatrix M N‖ := by
    let vlp : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
    have hvlp : vlp ≠ 0 := fun h0 ↦
      hv (funext fun i ↦ by simpa [vlp] using congrArg (fun x : EuclideanSpace 𝕜 ι ↦ x i) h0)
    have hmul : WithLp.toLp 2 (splittingIterMatrix M N *ᵥ vlp.ofLp) = ((1 : 𝕜) - μ) • vlp := by
      ext i
      simpa [vlp] using congrFun heig_iter i
    have hle := Matrix.l2_opNorm_mulVec (splittingIterMatrix M N) vlp
    have hnorm_eq :
        ‖(EuclideanSpace.equiv ι 𝕜).symm (splittingIterMatrix M N *ᵥ vlp.ofLp)‖ =
          ‖(1 : 𝕜) - μ‖ * ‖vlp‖ := by
      change ‖WithLp.toLp 2 (splittingIterMatrix M N *ᵥ vlp.ofLp)‖ = _
      rw [hmul, norm_smul]
    rw [hnorm_eq] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hvlp)
  exact ⟨hnorm_ge, hnorm_lt, hnonconv, hnorm_ge.trans hop_norm,
    fun h ↦ (hnorm_lt h).trans_le hop_norm⟩

end StationaryIteration

/-! ### 3. Hermitian Inertia and Definiteness Characterizations -/

section InertiaDefiniteness

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- For an invertible Hermitian matrix, positive and negative inertia sum to the dimension. -/
theorem posInertia_add_negInertia_eq_card_of_isUnit [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hAu : IsUnit A) :
    hA.posInertia + hA.negInertia = Fintype.card ι := by
  have hnull : A.nullity = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero A).mpr ((Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  have hsum := hA.posInertia_add_negInertia_add_nullity
  omega

/-- A Hermitian matrix is positive definite if and only if its inertia triple is
`(Fintype.card ι, 0, 0)`. -/
theorem posDef_iff_inertia_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.PosDef ↔ hA.posInertia = Fintype.card ι ∧ A.nullity = 0 ∧ hA.negInertia = 0 := by
  classical
  constructor
  · intro hpd
    have hneg : hA.negInertia = 0 := hpd.posSemidef.negInertia_eq_zero
    have hnull : A.nullity = 0 :=
      (Matrix.nullity_eq_zero_iff_det_ne_zero A).mpr hpd.det_pos.ne'
    have hsum := hA.posInertia_add_negInertia_add_nullity
    exact ⟨by omega, hnull, hneg⟩
  · rintro ⟨_, hnull, hneg⟩
    have hpsd : A.PosSemidef := hA.negInertia_eq_zero_iff_posSemidef.mp hneg
    have hdet : A.det ≠ 0 := (Matrix.nullity_eq_zero_iff_det_ne_zero A).mp hnull
    have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit
    exact hpsd.posDef_iff_isUnit.mpr hAu

/-- A Hermitian matrix `A` has `-A` positive definite (i.e., `A` is negative definite) if and
only if its inertia triple is `(0, 0, Fintype.card ι)`. -/
theorem negDef_iff_inertia_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (-A).PosDef ↔ hA.posInertia = 0 ∧ A.nullity = 0 ∧ hA.negInertia = Fintype.card ι := by
  rw [posDef_iff_inertia_eq hA.neg, hA.posInertia_neg, hA.negInertia_neg, Matrix.nullity_neg]
  tauto

end InertiaDefiniteness

/-! ### 4. Main Lemma and Remark 1 (`[RCLike 𝕜]`) -/

section MainLemma

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma card_pos_eigenvalues₀_eq_posInertia {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) :
    #{i : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ i} = hA.posInertia := by
  rw [hA.posInertia_def, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 < x)]

private lemma eigenvalues₀_pos_of_lt_posInertia {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) {i : Fin (Fintype.card ι)} (hi : (i : ℕ) < hA.posInertia) :
    0 < hA.eigenvalues₀ i := by
  by_contra hle
  rw [not_lt] at hle
  have hsub :
      (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < hA.eigenvalues₀ j) ⊆
        Finset.Iio i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Iio]
    by_contra hge
    rw [not_lt] at hge
    have hanti : hA.eigenvalues₀ j ≤ hA.eigenvalues₀ i := hA.eigenvalues₀_antitone hge
    linarith [hj.2]
  have hcard :
      #{j : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ j} ≤ (i : ℕ) := by
    calc
      #{j : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ j}
          ≤ (Finset.Iio i).card := Finset.card_le_card hsub
      _ = (i : ℕ) := Fin.card_Iio i
  rw [card_pos_eigenvalues₀_eq_posInertia] at hcard
  omega

private lemma eigenvalues₀_neg_of_posInertia_le_of_isUnit {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hAu : IsUnit A) {i : Fin (Fintype.card ι)}
    (hi : hA.posInertia ≤ (i : ℕ)) :
    hA.eigenvalues₀ i < 0 := by
  have hdet0 : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  have hne0 : ∀ j : Fin (Fintype.card ι), hA.eigenvalues₀ j ≠ 0 := by
    intro j hj
    have heigj :
        hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) j) = 0 := by
      rw [hA.eigenvalues_apply_equivOfCardEq, hj]
    rw [hA.det_eq_prod_eigenvalues] at hdet0
    exact hdet0 (Finset.prod_eq_zero (Finset.mem_univ _) (by rw [heigj, RCLike.ofReal_zero]))
  by_contra hge
  rw [not_lt] at hge
  have hpos_i : 0 < hA.eigenvalues₀ i := lt_of_le_of_ne hge (hne0 i).symm
  have hsub :
      Finset.Iic i ⊆
        Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < hA.eigenvalues₀ j := by
    intro j hj
    rw [Finset.mem_Iic] at hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hpos_i.trans_le (hA.eigenvalues₀_antitone hj)⟩
  have hcard :
      (i : ℕ) + 1 ≤ #{j : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ j} := by
    calc
      (i : ℕ) + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
      _ ≤ #{j : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ j} := Finset.card_le_card hsub
  rw [card_pos_eigenvalues₀_eq_posInertia] at hcard
  omega

private lemma det_eq_zero_of_exists_eigenvalues₀_eq_zero {T : Matrix ι ι 𝕜}
    (hT : T.IsHermitian) {k : Fin (Fintype.card ι)} (hk : hT.eigenvalues₀ k = 0) :
    T.det = 0 := by
  rw [hT.det_eq_prod_eigenvalues]
  refine Finset.prod_eq_zero (Finset.mem_univ
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k)) ?_
  rw [hT.eigenvalues_apply_equivOfCardEq, hk, RCLike.ofReal_zero]

/-- **Main Lemma (homotopy singularity) & Remark 1**: if `A` and `M` are invertible Hermitian
matrices over `[RCLike 𝕜]` with different inertia triples, then there exists `θ ∈ (0, 1)` such
that `T(θ) = (1 - θ) A + θ M` is singular (`det T(θ) = 0`). -/
theorem mainLemma_homotopy_singular_of_inertia_ne {A M : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (hAu : IsUnit A) (hMu : IsUnit M)
    (hdiff : (hA.posInertia, A.nullity, hA.negInertia) ≠
      (hM.posInertia, M.nullity, hM.negInertia)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (homotopyPencil A M θ).det = 0 := by
  have hsumA := posInertia_add_negInertia_eq_card_of_isUnit hA hAu
  have hsumM := posInertia_add_negInertia_eq_card_of_isUnit hM hMu
  have hnullA : A.nullity = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero A).mpr ((Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  have hnullM : M.nullity = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero M).mpr ((Matrix.isUnit_iff_isUnit_det M).mp hMu).ne_zero
  have hpos_ne : hA.posInertia ≠ hM.posInertia := by
    intro hpos
    apply hdiff
    refine Prod.ext hpos (Prod.ext (hnullA.trans hnullM.symm) ?_)
    dsimp only
    omega
  have hF : (M - A).IsHermitian := hM.sub hA
  have hpencil_eq : ∀ θ : ℝ, homotopyPencil A M θ = A + (θ : 𝕜) • (M - A) :=
    fun θ ↦ homotopyPencil_eq_add_smul A M θ
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · have hlt_card : hA.posInertia < Fintype.card ι := by omega
    let k : Fin (Fintype.card ι) := ⟨hA.posInertia, hlt_card⟩
    have hkA : (hA.add_real_smul hF 0).eigenvalues₀ k < 0 := by
      rw [hA.add_real_smul_zero_eigenvalues₀ hF k]
      exact eigenvalues₀_neg_of_posInertia_le_of_isUnit hA hAu (by simp [k])
    have hkM : 0 < (hA.add_real_smul hF 1).eigenvalues₀ k := by
      rw [hA.add_real_smul_one_eigenvalues₀ hF k]
      have heq : A + (M - A) = M := add_sub_cancel A M
      have heig_eq := congrFun (LinearMap.IsSymmetric.eigenvalues_congr
        (by simp [heq])
        (isSymmetric_toEuclideanLin_iff.mpr (hA.add hF))
        (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace) k
      change (hA.add hF).eigenvalues₀ k = hM.eigenvalues₀ k at heig_eq
      rw [heig_eq]
      exact eigenvalues₀_pos_of_lt_posInertia hM (by simpa [k] using hlt)
    have hcont : ContinuousOn (fun θ : ℝ ↦ (hA.add_real_smul hF θ).eigenvalues₀ k)
        (Set.Icc 0 1) := (hA.continuous_pencil_eigenvalues₀ hF k).continuousOn
    obtain ⟨θ, hθ_mem, hθ_zero⟩ := intermediate_value_Ioo zero_le_one hcont ⟨hkA, hkM⟩
    refine ⟨θ, hθ_mem, ?_⟩
    rw [hpencil_eq θ]
    exact det_eq_zero_of_exists_eigenvalues₀_eq_zero (hA.add_real_smul hF θ) hθ_zero
  · let k : Fin (Fintype.card ι) := ⟨hM.posInertia, by omega⟩
    have hkA : 0 < (hA.add_real_smul hF 0).eigenvalues₀ k := by
      rw [hA.add_real_smul_zero_eigenvalues₀ hF k]
      exact eigenvalues₀_pos_of_lt_posInertia hA (by simpa [k] using hgt)
    have hkM : (hA.add_real_smul hF 1).eigenvalues₀ k < 0 := by
      rw [hA.add_real_smul_one_eigenvalues₀ hF k]
      have heq : A + (M - A) = M := add_sub_cancel A M
      have heig_eq := congrFun (LinearMap.IsSymmetric.eigenvalues_congr
        (by simp [heq])
        (isSymmetric_toEuclideanLin_iff.mpr (hA.add hF))
        (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace) k
      change (hA.add hF).eigenvalues₀ k = hM.eigenvalues₀ k at heig_eq
      rw [heig_eq]
      exact eigenvalues₀_neg_of_posInertia_le_of_isUnit hM hMu (by simp [k])
    have hcont : ContinuousOn (fun θ : ℝ ↦ (hA.add_real_smul hF θ).eigenvalues₀ k)
        (Set.Icc 0 1) := (hA.continuous_pencil_eigenvalues₀ hF k).continuousOn
    obtain ⟨θ, hθ_mem, hθ_zero⟩ := intermediate_value_Ioo' zero_le_one hcont ⟨hkM, hkA⟩
    refine ⟨θ, hθ_mem, ?_⟩
    rw [hpencil_eq θ]
    exact det_eq_zero_of_exists_eigenvalues₀_eq_zero (hA.add_real_smul hF θ) hθ_zero

/-- **Main Lemma (negative real eigenvalue) & Remark 1**: under the hypotheses of the Main Lemma,
`M⁻¹ * A` has a strictly negative real eigenvalue `θ / (θ - 1) < 0` for some `θ ∈ (0, 1)`. -/
theorem mainLemma_neg_eigenvalue_of_inertia_ne {A M : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hM : M.IsHermitian) (hAu : IsUnit A) (hMu : IsUnit M)
    (hdiff : (hA.posInertia, A.nullity, hA.negInertia) ≠
      (hM.posInertia, M.nullity, hM.negInertia)) :
    ∃ lam : ℝ, lam < 0 ∧ ∃ v : ι → 𝕜, v ≠ 0 ∧ (M⁻¹ * A) *ᵥ v = (lam : 𝕜) • v := by
  obtain ⟨θ, hθ_mem, hdet⟩ :=
    mainLemma_homotopy_singular_of_inertia_ne hA hM hAu hMu hdiff
  have hθ_ne : θ ≠ 1 := hθ_mem.2.ne
  rw [homotopyPencil_det_eq_zero_iff hMu hθ_ne] at hdet
  have hlam_neg : θ / (θ - 1) < 0 := div_neg_of_pos_of_neg hθ_mem.1 (sub_neg.mpr hθ_mem.2)
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨θ / (θ - 1), hlam_neg, v, hv_ne, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv_ker
  exact hv_ker

/-- **Main Lemma (non-contraction of stationary iteration) & Remark 1**: for any nonsingular
Hermitian splitting `A = M - N` of an invertible Hermitian matrix `A` over `[RCLike 𝕜]` where `A`
and `M` have different inertias, the stationary iteration `M x_{k+1} = N x_k + b` cannot be
contractive: `1 < ‖splittingIterMatrix M N‖` and for every `b` there exists `x₀` whose orbit
fails to converge to `A⁻¹ *ᵥ b`. -/
theorem mainLemma_not_contractive_of_inertia_ne {A M N : Matrix ι ι 𝕜}
    (hsplit : A.IsMatrixSplitting M N) (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hAu : IsUnit A)
    (hdiff : (hA.posInertia, A.nullity, hA.negInertia) ≠
      (hM.posInertia, M.nullity, hM.negInertia)) :
    ¬ (∀ b x₀ : ι → 𝕜,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ∧
      1 < ‖splittingIterMatrix M N‖ := by
  obtain ⟨lam, hlam, v, hv, heig⟩ :=
    mainLemma_neg_eigenvalue_of_inertia_ne hA hM hAu hsplit.isUnit hdiff
  have hre : RCLike.re (lam : 𝕜) < 0 := by simpa using hlam
  obtain ⟨_, _, hdiv, _, hnorm⟩ :=
    not_contractive_of_eigenvalue_re_nonpos hsplit hAu hv heig hre.le
  refine ⟨fun hconv ↦ ?_, hnorm hre⟩
  obtain ⟨x₀, hx₀⟩ := hdiv 0
  exact hx₀ (hconv 0 x₀)

/-- Over `ℝ`, differing inertia of invertible symmetric `A` and `M` implies
`1 < spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal)`. -/
theorem mainLemma_one_lt_spectralRadius_real {A M N : Matrix ι ι ℝ}
    (hsplit : A.IsMatrixSplitting M N) (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hAu : IsUnit A)
    (hdiff : (hA.posInertia, A.nullity, hA.negInertia) ≠
      (hM.posInertia, M.nullity, hM.negInertia)) :
    1 < spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) := by
  obtain ⟨lam, hlam, v, hv, heig⟩ :=
    mainLemma_neg_eigenvalue_of_inertia_ne hA hM hAu hsplit.isUnit hdiff
  let vc : ι → ℂ := Complex.ofReal ∘ v
  have hvc : vc ≠ 0 := by
    intro h0
    apply hv
    funext i
    simpa [vc] using congrFun h0 i
  have heig_iter : splittingIterMatrix M N *ᵥ v = (1 - lam) • v :=
    (inv_mul_mulVec_eq_iff_splittingIterMatrix hsplit lam v).mp heig
  have heig_C : ((splittingIterMatrix M N).map Complex.ofReal) *ᵥ vc =
      ((1 - lam : ℝ) : ℂ) • vc := by
    ext i
    have h1 := congrArg Complex.ofReal (congrFun heig_iter i)
    change ((splittingIterMatrix M N).map Complex.ofRealHom *ᵥ
      (Complex.ofRealHom ∘ v)) i = _
    rw [← Complex.ofRealHom.map_mulVec]
    simpa [vc] using h1
  have hmem : ((1 - lam : ℝ) : ℂ) ∈
      spectrum ℂ ((splittingIterMatrix M N).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vc, hvc, heig_C⟩
  have hlt : (1 : ENNReal) < ‖((1 - lam : ℝ) : ℂ)‖₊ := by
    have hr : (1 : ℝ) < |1 - lam| := by
      have : 1 < 1 - lam := by linarith
      exact this.trans_le (le_abs_self _)
    exact_mod_cast (show (1 : ℝ) < ‖((1 - lam : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hr)
  refine hlt.trans_le ?_
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ ((splittingIterMatrix M N).map Complex.ofReal)) ↦
    (‖k‖₊ : ENNReal)) _ hmem

end MainLemma

/-! ### 5. Remarks 2 and 3, and Definite Preconditioning -/

section RemarksAndDefinite

/-- **Remark 2**: Equal inertia does not suffice for contraction of the stationary iteration:
for `A = diag(1, -1)` and `M = -A`, both matrices are invertible Hermitian with identical inertia
`(1, 0, 1)`, yet `M⁻¹ * A = -1`, `splittingIterMatrix M N = 2 • 1`, and the iteration diverges. -/
theorem remark2_same_inertia_not_contractive (𝕜 : Type*) [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![1, -1]
    let M := -A
    let N := M - A
    ∃ (hA : A.IsHermitian) (hM : M.IsHermitian),
      A.IsMatrixSplitting M N ∧
      IsUnit A ∧ IsUnit M ∧
      (hA.posInertia, A.nullity, hA.negInertia) = (1, 0, 1) ∧
      (hM.posInertia, M.nullity, hM.negInertia) = (1, 0, 1) ∧
      M⁻¹ * A = -1 ∧
      splittingIterMatrix M N = (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
      (∀ b : Fin 2 → 𝕜, ∃ x₀ : Fin 2 → 𝕜,
        ¬ Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) := by
  intro A M N
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hM : M.IsHermitian := hA.neg
  have hA2 : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hAu : IsUnit A := ⟨⟨A, A, hA2, hA2⟩, rfl⟩
  have hMu : IsUnit M := hAu.neg
  have hMinv : M⁻¹ = -A := by
    refine Matrix.inv_eq_right_inv ?_
    simp [M, hA2]
  have hsplit : A.IsMatrixSplitting M N :=
    Matrix.isMatrixSplitting_iff.mpr ⟨hMu, by simp [N]⟩
  have hMA : M⁻¹ * A = -1 := by
    rw [hMinv, neg_mul, hA2]
  have hMN : splittingIterMatrix M N = (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [splittingIterMatrix_eq_one_sub_inv_mul hsplit, hMA, sub_neg_eq_add, two_smul]
  have hdiagA : hA.posInertia = 1 ∧ A.nullity = 0 ∧ hA.negInertia = 1 := by
    have hdetA : A.det = -1 := by simp [A]
    have hnullA : A.nullity = 0 :=
      (Matrix.nullity_eq_zero_iff_det_ne_zero A).mpr (by simp [hdetA])
    have hsum := posInertia_add_negInertia_eq_card_of_isUnit hA hAu
    simp only [Fintype.card_fin] at hsum
    have hpos_ge : 1 ≤ hA.posInertia := by
      by_contra hlt
      have hpos0 : hA.posInertia = 0 := by omega
      have hnegd : (-A).PosDef :=
        (negDef_iff_inertia_eq hA).mpr ⟨hpos0, hnullA, by simp only [Fintype.card_fin]; omega⟩
      have hq := hnegd.re_dotProduct_pos (x := Pi.single 0 (1 : 𝕜)) (by simp)
      simp [A] at hq
      norm_num at hq
    have hneg_ge : 1 ≤ hA.negInertia := by
      by_contra hlt
      have hneg0 : hA.negInertia = 0 := by omega
      have hpd : A.PosDef :=
        (posDef_iff_inertia_eq hA).mpr ⟨by simp only [Fintype.card_fin]; omega, hnullA, hneg0⟩
      have hq := hpd.re_dotProduct_pos (x := Pi.single 1 (1 : 𝕜)) (by simp)
      simp [A] at hq
      norm_num at hq
    omega
  have hdiagM : hM.posInertia = 1 ∧ M.nullity = 0 ∧ hM.negInertia = 1 := by
    have hposM : hM.posInertia = hA.negInertia := hA.posInertia_neg
    have hnegM : hM.negInertia = hA.posInertia := hA.negInertia_neg
    have hnullM : M.nullity = A.nullity := Matrix.nullity_neg A
    omega
  have hnonconv : ∀ b : Fin 2 → 𝕜, ∃ x₀ : Fin 2 → 𝕜,
      ¬ Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
    let v : Fin 2 → 𝕜 := ![1, 0]
    have hv : v ≠ 0 := by
      intro h0
      simpa [v] using congrFun h0 0
    have heig : (M⁻¹ * A) *ᵥ v = (-1 : 𝕜) • v := by
      rw [hMA, neg_mulVec, one_mulVec, neg_one_smul]
    have hre : RCLike.re (-1 : 𝕜) ≤ 0 := by simp
    exact (not_contractive_of_eigenvalue_re_nonpos hsplit hAu hv heig hre).2.2.1
  refine ⟨hA, hM, hsplit, hAu, hMu, ?_, ?_, hMA, hMN, hnonconv⟩
  · exact Prod.ext hdiagA.1 (Prod.ext hdiagA.2.1 hdiagA.2.2)
  · exact Prod.ext hdiagM.1 (Prod.ext hdiagM.2.1 hdiagM.2.2)

/-- **Remark 3 (non-real eigenvalues witness)**: Two invertible real symmetric matrices `A` and
`M` with identical inertia `(1, 0, 1)` can still produce non-real complex eigenvalues for
`M⁻¹ * A` (and the pencil `A - λ M`). Here `A = diag(1, -1)` and `M = [[0, 1], [1, 0]]` give
`M⁻¹ * A = [[0, -1], [1, 0]]`, with eigenvalues `±i`. -/
theorem remark3_same_inertia_nonreal_eigenvalue :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    ∃ (hA : A.IsHermitian) (hM : M.IsHermitian),
      IsUnit A ∧ IsUnit M ∧
      (hA.posInertia, A.nullity, hA.negInertia) = (1, 0, 1) ∧
      (hM.posInertia, M.nullity, hM.negInertia) = (1, 0, 1) ∧
      ∃ (μ : ℂ) (v : Fin 2 → ℂ), μ.im ≠ 0 ∧ v ≠ 0 ∧
        ((M⁻¹ * A).map Complex.ofReal) *ᵥ v = μ • v := by
  intro A M
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hM : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hA2 : A * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hM2 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply]
  have hAu : IsUnit A := ⟨⟨A, A, hA2, hA2⟩, rfl⟩
  have hMu : IsUnit M := ⟨⟨M, M, hM2, hM2⟩, rfl⟩
  have hMinv : M⁻¹ = M := Matrix.inv_eq_right_inv hM2
  have hdiagA : hA.posInertia = 1 ∧ A.nullity = 0 ∧ hA.negInertia = 1 := by
    have hdetA : A.det = -1 := by simp [A]
    have hnullA : A.nullity = 0 :=
      (Matrix.nullity_eq_zero_iff_det_ne_zero A).mpr (by simp [hdetA])
    have hsum := posInertia_add_negInertia_eq_card_of_isUnit hA hAu
    simp only [Fintype.card_fin] at hsum
    have hpos_ge : 1 ≤ hA.posInertia := by
      by_contra hlt
      have hpos0 : hA.posInertia = 0 := by omega
      have hnegd := (negDef_iff_inertia_eq hA).mpr
        ⟨hpos0, hnullA, by simp only [Fintype.card_fin]; omega⟩
      have hq := hnegd.re_dotProduct_pos (x := ![1, 0]) (by intro h; simpa using congrFun h 0)
      norm_num [A, Matrix.mulVec, dotProduct] at hq
    have hneg_ge : 1 ≤ hA.negInertia := by
      by_contra hlt
      have hneg0 : hA.negInertia = 0 := by omega
      have hpd := (posDef_iff_inertia_eq hA).mpr
        ⟨by simp only [Fintype.card_fin]; omega, hnullA, hneg0⟩
      have hq := hpd.re_dotProduct_pos (x := ![0, 1]) (by intro h; simpa using congrFun h 1)
      norm_num [A, Matrix.mulVec, dotProduct] at hq
    omega
  have hdiagM :
      hM.posInertia = 1 ∧ M.nullity = 0 ∧ Matrix.IsHermitian.negInertia hM = 1 := by
    have hdetM : M.det = -1 := by
      rw [Matrix.det_fin_two]
      norm_num [M]
    have hnullM : M.nullity = 0 :=
      (Matrix.nullity_eq_zero_iff_det_ne_zero M).mpr (by simp [hdetM])
    have hsum := posInertia_add_negInertia_eq_card_of_isUnit hM hMu
    simp only [Fintype.card_fin] at hsum
    have hpos_ge : 1 ≤ hM.posInertia := by
      by_contra hlt
      have hpos0 : hM.posInertia = 0 := by omega
      have hnegd := (negDef_iff_inertia_eq hM).mpr
        ⟨hpos0, hnullM, by simp only [Fintype.card_fin]; omega⟩
      have hq := hnegd.re_dotProduct_pos (x := ![1, 1]) (by intro h; simpa using congrFun h 0)
      norm_num [M, Matrix.mulVec, dotProduct] at hq
    have hneg_ge : 1 ≤ Matrix.IsHermitian.negInertia hM := by
      by_contra hlt
      have hneg0 : Matrix.IsHermitian.negInertia hM = 0 := by omega
      have hpd := (posDef_iff_inertia_eq hM).mpr
        ⟨by simp only [Fintype.card_fin]; omega, hnullM, hneg0⟩
      have hq := hpd.re_dotProduct_pos (x := ![1, -1]) (by intro h; simpa using congrFun h 0)
      norm_num [M, Matrix.mulVec, dotProduct] at hq
    omega
  let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hv : v ≠ 0 := by
    intro h0
    simpa [v] using congrFun h0 0
  have heig : ((M⁻¹ * A).map Complex.ofReal) *ᵥ v = Complex.I • v := by
    rw [hMinv]
    ext i
    fin_cases i <;> simp [M, A, v, Matrix.mulVec, dotProduct]
  refine ⟨hA, hM, hAu, hMu, ?_, ?_, Complex.I, v, by simp, hv, heig⟩
  · exact Prod.ext hdiagA.1 (Prod.ext hdiagA.2.1 hdiagA.2.2)
  · exact Prod.ext hdiagM.1 (Prod.ext hdiagM.2.1 hdiagM.2.2)

/-- **Remark 3 (definite pencil eigenvalues are real)**: if `A` and `M` are real symmetric
matrices and at least one of `A`, `-A`, `M`, `-M` is positive definite, then every generalized
eigenvalue `λ : ℂ` of the pencil `A - λ M` is real (`λ.im = 0`). -/
theorem definite_pencil_eigenvalues_real {ι : Type*} [Fintype ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hdef : A.PosDef ∨ (-A).PosDef ∨ M.PosDef ∨ (-M).PosDef)
    {lam : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hpencil : (A.map Complex.ofReal - lam • M.map Complex.ofReal) *ᵥ v = 0) :
    lam.im = 0 := by
  have hsymA : A.IsSymm := hA
  have hsymM : M.IsSymm := hM
  have heq : (A.map Complex.ofReal) *ᵥ v = lam • ((M.map Complex.ofReal) *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, sub_eq_zero] at hpencil
    exact hpencil
  have hquad : star v ⬝ᵥ ((A.map Complex.ofReal) *ᵥ v) =
      lam * (star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)) := by
    rw [heq, dotProduct_smul, smul_eq_mul]
  rw [hsymA.star_dotProduct_map_ofReal_mulVec_eq_ofReal v,
    hsymM.star_dotProduct_map_ofReal_mulVec_eq_ofReal v] at hquad
  rcases hdef with hApd | hAnd | hMpd | hMnd
  · have hqA_pos : 0 < complexQuadForm A v := hApd.complexQuadForm_pos hv
    have hqM_ne : complexQuadForm M v ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero, mul_zero] at hquad
      exact hqA_pos.ne' (Complex.ofReal_eq_zero.mp hquad)
    have hlam_eq : lam = (complexQuadForm A v / complexQuadForm M v : ℝ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hqM_ne)).mpr hquad.symm
    rw [hlam_eq]
    simp
  · have hqA_pos : 0 < complexQuadForm (-A) v := hAnd.complexQuadForm_pos hv
    have hqA_ne : complexQuadForm A v ≠ 0 := by
      have hneg : complexQuadForm (-A) v = -complexQuadForm A v := by
        simp [complexQuadForm_def, Matrix.map_neg, neg_mulVec, dotProduct_neg]
      linarith
    have hqM_ne : complexQuadForm M v ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero, mul_zero] at hquad
      exact hqA_ne (Complex.ofReal_eq_zero.mp hquad)
    have hlam_eq : lam = (complexQuadForm A v / complexQuadForm M v : ℝ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hqM_ne)).mpr hquad.symm
    rw [hlam_eq]
    simp
  · have hqM_pos : 0 < complexQuadForm M v := hMpd.complexQuadForm_pos hv
    have hlam_eq : lam = (complexQuadForm A v / complexQuadForm M v : ℝ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hqM_pos.ne')).mpr hquad.symm
    rw [hlam_eq]
    simp
  · have hqM_pos : 0 < complexQuadForm (-M) v := hMnd.complexQuadForm_pos hv
    have hqM_ne : complexQuadForm M v ≠ 0 := by
      have hneg : complexQuadForm (-M) v = -complexQuadForm M v := by
        simp [complexQuadForm_def, Matrix.map_neg, neg_mulVec, dotProduct_neg]
      linarith
    have hlam_eq : lam = (complexQuadForm A v / complexQuadForm M v : ℝ) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hqM_ne)).mpr hquad.symm
    rw [hlam_eq]
    simp

/-- Corollary for `M⁻¹ * A` when `M` is invertible and one of `A, -A, M, -M` is positive
definite: every complex eigenvalue of `(M⁻¹ * A).map Complex.ofReal` is real. -/
theorem definite_inv_mul_eigenvalues_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian) (hMu : IsUnit M)
    (hdef : A.PosDef ∨ (-A).PosDef ∨ M.PosDef ∨ (-M).PosDef)
    {lam : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : ((M⁻¹ * A).map Complex.ofReal) *ᵥ v = lam • v) :
    lam.im = 0 := by
  have hMC : IsUnit (M.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hMu
  have hdetMC : IsUnit (M.map Complex.ofReal).det :=
    (M.map Complex.ofReal).isUnit_iff_isUnit_det.mp hMC
  have hMN :
      ((M⁻¹ * A).map Complex.ofReal) = (M.map Complex.ofReal)⁻¹ * (A.map Complex.ofReal) := by
    change (M⁻¹ * A).map Complex.ofRealHom =
      (M.map Complex.ofRealHom)⁻¹ * A.map Complex.ofRealHom
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.map_nonsing_inv Complex.ofRealHom M]
  rw [hMN] at heig
  have hm := congrArg ((M.map Complex.ofReal) *ᵥ ·) heig
  rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetMC, Matrix.one_mul,
    mulVec_smul] at hm
  exact definite_pencil_eigenvalues_real hA hM hdef hv (by
    rw [sub_mulVec, smul_mulVec, hm, sub_self])

/-- **Positive-definite preconditioning similarity & Sylvester inertia preservation**: for
Hermitian `A` and positive-definite `M` over `[RCLike 𝕜]`, let `S = CFC.sqrt M`. Then `S` is
Hermitian and positive definite, `Sᴴ * (M⁻¹ * A) * S⁻¹ = S⁻¹ * A * S⁻¹`, which is Hermitian and
has the exact same inertia `(posInertia, nullity, negInertia)` as `A`. -/
theorem posDef_precond_similarity {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A M : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hM : M.PosDef) :
    let S := CFC.sqrt M
    let B := S⁻¹ * A * S⁻¹
    S.IsHermitian ∧ S.PosDef ∧ IsUnit S ∧
      Sᴴ * (M⁻¹ * A) * S⁻¹ = B ∧
      B.IsHermitian ∧
      (∃ hB : B.IsHermitian,
        hB.posInertia = hA.posInertia ∧
        B.nullity = A.nullity ∧
        hB.negInertia = hA.negInertia) := by
  intro S B
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_sq : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hdetS_ne : S.det ≠ 0 := by
    intro h0
    have hdetM : M.det = 0 := by
      rw [← hS_sq, Matrix.det_mul, h0, mul_zero]
    exact hM.det_pos.ne' hdetM
  have hdetS : IsUnit S.det := hdetS_ne.isUnit
  have hSu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hdetS
  have hS_pd : S.PosDef := hS_psd.posDef_iff_isUnit.mpr hSu
  have hdetS_inv : IsUnit S⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hdetS.ringInverse
  have hMinv : M⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (S⁻¹ * S⁻¹) * M = S⁻¹ * (S⁻¹ * (S * S)) := by rw [← hS_sq, Matrix.mul_assoc]
      _ = S⁻¹ * ((S⁻¹ * S) * S) := by rw [← Matrix.mul_assoc S⁻¹ S S]
      _ = S⁻¹ * (1 * S) := by rw [Matrix.nonsing_inv_mul S hdetS]
      _ = S⁻¹ * S := by rw [Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul S hdetS
  have hsim : Sᴴ * (M⁻¹ * A) * S⁻¹ = B := by
    calc
      Sᴴ * (M⁻¹ * A) * S⁻¹ = S * ((S⁻¹ * S⁻¹) * A) * S⁻¹ := by rw [hS_herm.eq, hMinv]
      _ = (S * S⁻¹) * (S⁻¹ * A * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [Matrix.mul_nonsing_inv S hdetS, Matrix.one_mul]
  have hB_herm : B.IsHermitian := by
    have hSinv_herm : S⁻¹.IsHermitian := hS_herm.inv
    calc
      (S⁻¹ * A * S⁻¹)ᴴ = S⁻¹ᴴ * Aᴴ * S⁻¹ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * A * S⁻¹ := by rw [hSinv_herm.eq, hA.eq]
  have hSinv_eq : (S⁻¹)ᴴ * A * S⁻¹ = B := by
    rw [hS_herm.inv.eq]
  have hneg : hB_herm.negInertia = hA.negInertia := by
    have h1 := hA.negInertia_conjTranspose_mul_mul hdetS_inv
    exact (Matrix.IsHermitian.negInertia_congr_eq hSinv_eq.symm hB_herm _).trans h1
  have hnull : B.nullity = A.nullity :=
    Matrix.nullity_congr hdetS_inv hdetS_inv A
  have hpos : hB_herm.posInertia = hA.posInertia := by
    have h1 := hB_herm.posInertia_add_negInertia_add_nullity
    have h2 := hA.posInertia_add_negInertia_add_nullity
    omega
  exact ⟨hS_herm, hS_pd, hSu, hsim, hB_herm, hB_herm, hpos, hnull, hneg⟩

end RemarksAndDefinite

end Papers.arxiv_2412_01554
