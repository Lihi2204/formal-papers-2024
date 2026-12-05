module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Caleb J. Anderson,
   Michael S. Dimitriyev, "Chirality Effects in Molecular Chainmail", arXiv:2406.13590 (v1),
   https://arxiv.org/abs/2406.13590, DOI: https://doi.org/10.1039/D4SM00729H. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef

/-!
# Gyration Tensor and Monge Quadric Surface Curvature Formulas

Formalizes the gyration tensor (`eq:gyration`, `main.tex:182-186, 422-424`) and Monge quadric
surface fitting formulas (`Appendix: Quadric surface fitting`, `main.tex:420-447`) from
`arXiv:2406.13590v1`.

## Main declarations

- **Gyration tensor**: `gyrationCenter`, `gyrationTensor`, `gyrationTensor_isSymm`,
  `gyrationTensor_isHermitian`, `gyrationTensor_posSemidef`, `gyrationTensor_eigenvalues_nonneg`,
  `gyrationTensor_trace_eq_meanSqDist`, `gyrationTensor_exists_eigenframe`.
- **Quadric surface**: `mongeHeight`, `quadricPatch`, `stdQuadricPatch`,
  `quadricPatch_firstFundForm`, `quadricPatch_firstFundForm_zero`, `quadricPatch_firstFundForm_det`,
  `quadricPatch_firstFundForm_det_zero`, `quadricPatch_normalCross_ne_zero`,
  `quadricPatch_gaussCurvature`, `quadricPatch_gaussCurvature_zero`,
  `quadricPatch_meanCurvature`, `quadricPatch_meanCurvature_zero`,
  `stdQuadricPatch_gaussCurvature_zero`, `stdQuadricPatch_meanCurvature_zero`.
- **Residual & witness**: `quadricResidual`, `quadricResidual_nonneg`,
  `quadricResidual_eq_zero_iff`, `saddleCloud`, `gyrationCenter_saddleCloud`,
  `gyrationTensor_saddleCloud`, `gyrationTensor_saddleCloud_posDef`,
  `quadricResidual_saddleCloud_zero`, `quadricResidual_misindexed_ne_zero`,
  `quadricResidual_saddleCloud_bowl_pos`,
  `quadricPatch_saddle_gaussCurvature_lt_zero`, `quadricPatch_saddle_meanCurvature_ne_zero`,
  `quadricPatch_bowl_gaussCurvature_and_meanCurvature_pos`,
  `quadricPatch_umbilic_gauss_div_mean_sq`,
  `quadricPatch_minimal_saddle_mean_zero_gauss_neg`,
  `quadricPatch_saddle_ratio_tendsto_atBot`, `quadricPatch_parabolic_gauss_zero`.

## Source correspondence

- `eq:gyration` (`main.tex:182-186, 422-424`): `gyrationCenter`, `gyrationTensor`,
  `gyrationTensor_posSemidef`, `gyrationTensor_eigenvalues_nonneg`,
  `gyrationTensor_trace_eq_meanSqDist`, `gyrationTensor_exists_eigenframe`.
- `Appendix: Quadric surface fitting` (`main.tex:420-447`) and `K / H^2` benchmarks
  (`main.tex:265`): `mongeHeight`, `quadricPatch`, `stdQuadricPatch`, `quadricResidual`,
  `quadricPatch_gaussCurvature_zero`, `quadricPatch_meanCurvature_zero`,
  `quadricPatch_umbilic_gauss_div_mean_sq`, `quadricPatch_saddle_ratio_tendsto_atBot`,
  `quadricPatch_parabolic_gauss_zero`.
- Residual index convention (`main.tex:435`): `quadricResidual` sums over `i` (`r^*_{i,2}`), and
  `quadricResidual_misindexed_ne_zero` disproves the literal `r^*_{j,2}` indexing on
  `saddleCloud`.
-/

public section

namespace Papers.arxiv_2406_13590

open Matrix WithLp
open scoped RealInnerProductSpace

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Orthonormal Frame Helpers in `ℝ³` -/

private lemma orthonormal_triple_repr {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (v : ℝ³) :
    v = inner ℝ e₁ v • e₁ + inner ℝ e₂ v • e₂ + inner ℝ e₃ v • e₃ := by
  have h₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, h₁₂]
  have h₃₁ : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h₁₃]
  have h₃₂ : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h₂₃]
  let b : Fin 3 → ℝ³ := ![e₁, e₂, e₃]
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [b, he₁, he₂, he₃, h₁₂, h₁₃, h₂₃, h₂₁, h₃₁, h₃₂]
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let d : ℝ³ := v - (inner ℝ e₁ v • e₁ + inner ℝ e₂ v • e₂ + inner ℝ e₃ v • e₃)
  have hd : ∀ k : Fin 3, inner ℝ (b k) d = 0 := fun k ↦ by
    fin_cases k <;> simp [b, d, inner_sub_right, inner_add_right, real_inner_smul_right,
      he₁, he₂, he₃, h₁₂, h₁₃, h₂₃, h₂₁, h₃₁, h₃₂]
  have hd_all : ∀ w : ℝ³, inner ℝ w d = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ (Set.range b) := by rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨i, rfl⟩; exact hd i
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (ext_inner_left ℝ fun w ↦ by rw [hd_all w, inner_zero_right])

private lemma orthonormal_triple_cross {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0) :
    let ε := inner ℝ e₃ (toLp 2 (ofLp e₁ ⨯₃ ofLp e₂))
    ε ^ 2 = 1 ∧ toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = ε • e₃ ∧
      toLp 2 (ofLp e₃ ⨯₃ ofLp e₂) = -(ε • e₁) ∧ toLp 2 (ofLp e₁ ⨯₃ ofLp e₃) = -(ε • e₂) := by
  intro ε
  set c : ℝ³ := toLp 2 (ofLp e₁ ⨯₃ ofLp e₂)
  have hc₁ : inner ℝ e₁ c = 0 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_self_cross _ _
  have hc₂ : inner ℝ e₂ c = 0 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dot_cross_self _ _
  have hc_repr : c = ε • e₃ := by
    simpa [hc₁, hc₂, ε] using orthonormal_triple_repr he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ c
  have hnorm_dot (u : ℝ³) (hu : ‖u‖ = 1) : ofLp u ⬝ᵥ ofLp u = 1 := by
    have h : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have h11 := hnorm_dot e₁ he₁; have h22 := hnorm_dot e₂ he₂
  have h12' : ofLp e₁ ⬝ᵥ ofLp e₂ = 0 := by
    have h := h₁₂; rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  have hnorm_sq : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (ofLp e₁ ⨯₃ ofLp e₂) ⬝ᵥ (ofLp e₁ ⨯₃ ofLp e₂) = 1
    rw [cross_dot_cross, h11, h22, h12']; norm_num
  have hε : ε ^ 2 = 1 := by
    have h := congrArg (‖·‖ ^ 2) hc_repr
    rw [hnorm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he₃, one_pow, mul_one] at h
    exact h.symm
  have he₃_eq : ofLp e₃ = ε • (ofLp e₁ ⨯₃ ofLp e₂) := by
    have hc_of : ofLp e₁ ⨯₃ ofLp e₂ = ε • ofLp e₃ := congrArg ofLp hc_repr
    calc ofLp e₃ = (ε ^ 2) • ofLp e₃ := by rw [hε, one_smul]
      _ = ε • (ε • ofLp e₃) := by rw [sq, mul_smul]
      _ = ε • (ofLp e₁ ⨯₃ ofLp e₂) := by rw [hc_of]
  refine ⟨hε, hc_repr, ?_, ?_⟩
  · apply WithLp.equiv 2 (Fin 3 → ℝ) |>.injective
    change ofLp e₃ ⨯₃ ofLp e₂ = -(ε • ofLp e₁)
    rw [he₃_eq, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul, h12', h22,
      zero_smul, one_smul, zero_sub, smul_neg]
  · apply WithLp.equiv 2 (Fin 3 → ℝ) |>.injective
    change ofLp e₁ ⨯₃ ofLp e₃ = -(ε • ofLp e₂)
    rw [he₃_eq, map_smul, cross_cross_eq_smul_sub_smul', h12', h11,
      zero_smul, one_smul, zero_sub, smul_neg]

/-! ### Part 1: Center of Mass and Gyration Tensor (`eq:gyration`) -/

/-- Center of mass `⟨r⟩ = N⁻¹ ∑ i, r i` of an `N`-particle configuration in `ℝ³`. -/
def gyrationCenter {N : ℕ} (r : Fin N → ℝ³) : ℝ³ := (N : ℝ)⁻¹ • ∑ i : Fin N, r i

/-- Defining formula for `gyrationCenter`. -/
theorem gyrationCenter_def {N : ℕ} (r : Fin N → ℝ³) :
    gyrationCenter r = (N : ℝ)⁻¹ • ∑ i : Fin N, r i := by rfl

/-- Coordinatewise evaluation of `gyrationCenter`. -/
@[simp]
theorem gyrationCenter_apply {N : ℕ} (r : Fin N → ℝ³) (a : Fin 3) :
    gyrationCenter r a = (N : ℝ)⁻¹ * ∑ i : Fin N, r i a := by
  simp [gyrationCenter, Finset.sum_apply]

/-- For `N > 0`, displacements from the center of mass sum to zero. -/
theorem sum_sub_gyrationCenter {N : ℕ} (hN : 0 < N) (r : Fin N → ℝ³) :
    ∑ i : Fin N, (r i - gyrationCenter r) = 0 := by
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    gyrationCenter_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hNe, one_smul,
    sub_self]

/-- The **gyration tensor** `G_{ab} = N⁻¹ ∑ i, (r_{i,a} - ⟨r_a⟩)(r_{i,b} - ⟨r_b⟩)` of an
`N`-particle configuration in `ℝ³` (`eq:gyration`). -/
def gyrationTensor {N : ℕ} (r : Fin N → ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N,
    Matrix.vecMulVec (ofLp (r i - gyrationCenter r)) (ofLp (r i - gyrationCenter r))

/-- Defining formula for `gyrationTensor`. -/
theorem gyrationTensor_def {N : ℕ} (r : Fin N → ℝ³) :
    gyrationTensor r = (N : ℝ)⁻¹ • ∑ i : Fin N,
      Matrix.vecMulVec (ofLp (r i - gyrationCenter r)) (ofLp (r i - gyrationCenter r)) := by rfl

/-- Entrywise evaluation of `gyrationTensor`, matching Eq. (6). -/
@[simp]
theorem gyrationTensor_apply {N : ℕ} (r : Fin N → ℝ³) (a b : Fin 3) :
    gyrationTensor r a b =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (r i a - gyrationCenter r a) * (r i b - gyrationCenter r b) := by
  simp [gyrationTensor_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- For `N > 0`, translating all particle positions by a constant vector leaves `gyrationTensor`
invariant. -/
theorem gyrationTensor_add_const {N : ℕ} (hN : 0 < N) (r : Fin N → ℝ³) (c : ℝ³) :
    gyrationTensor (fun i ↦ r i + c) = gyrationTensor r := by
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc : gyrationCenter (fun i ↦ r i + c) = gyrationCenter r + c := by
    rw [gyrationCenter_def, gyrationCenter_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hNe, one_smul]
  ext a b; simp only [gyrationTensor_apply, hc, PiLp.add_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- `gyrationTensor r` is a symmetric `3 × 3` real matrix. -/
theorem gyrationTensor_isSymm {N : ℕ} (r : Fin N → ℝ³) : (gyrationTensor r).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, gyrationTensor_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `gyrationTensor r` is Hermitian (self-adjoint). -/
theorem gyrationTensor_isHermitian {N : ℕ} (r : Fin N → ℝ³) : (gyrationTensor r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (gyrationTensor_isSymm r)

/-- `gyrationTensor r` is positive semidefinite for all `N : ℕ`. -/
theorem gyrationTensor_posSemidef {N : ℕ} (r : Fin N → ℝ³) : (gyrationTensor r).PosSemidef := by
  rw [gyrationTensor_def]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa using Matrix.posSemidef_vecMulVec_self_star (ofLp (r i - gyrationCenter r))

/-- Every eigenvalue of `gyrationTensor r` is nonnegative. -/
theorem gyrationTensor_eigenvalues_nonneg {N : ℕ} (r : Fin N → ℝ³) (i : Fin 3) :
    0 ≤ (gyrationTensor_isHermitian r).eigenvalues i :=
  (gyrationTensor_posSemidef r).eigenvalues_nonneg i

/-- The trace of `gyrationTensor r` equals the mean squared radius of the particles about their
center of mass. -/
theorem gyrationTensor_trace_eq_meanSqDist {N : ℕ} (r : Fin N → ℝ³) :
    (gyrationTensor r).trace = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖r i - gyrationCenter r‖ ^ 2 := by
  rw [Matrix.trace]; simp only [Matrix.diag, gyrationTensor_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, sq, PiLp.sub_apply]

/-- **Ordered right-handed eigenframe of the gyration tensor.** For any `N`-particle configuration
`r`, there exists a right-handed orthonormal frame `(e₁, e₂, e₃)` of eigenvectors of
`gyrationTensor r` with nonnegative eigenvalues ordered `μ₁ ≥ μ₂ ≥ μ₃ ≥ 0` and trace
`μ₁ + μ₂ + μ₃`. -/
theorem gyrationTensor_exists_eigenframe {N : ℕ} (r : Fin N → ℝ³) :
    ∃ (e₁ e₂ e₃ : ℝ³) (μ₁ μ₂ μ₃ : ℝ),
      0 ≤ μ₃ ∧ μ₃ ≤ μ₂ ∧ μ₂ ≤ μ₁ ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
      inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ e₃ = 0 ∧ inner ℝ e₂ e₃ = 0 ∧
      toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃ ∧ gyrationTensor r *ᵥ ofLp e₁ = μ₁ • ofLp e₁ ∧
      gyrationTensor r *ᵥ ofLp e₂ = μ₂ • ofLp e₂ ∧ gyrationTensor r *ᵥ ofLp e₃ = μ₃ • ofLp e₃ ∧
      (gyrationTensor r).trace = μ₁ + μ₂ + μ₃ := by
  let hG := gyrationTensor_isHermitian r
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u₀ := hG.eigenvectorBasis (σ 0); let u₁ := hG.eigenvectorBasis (σ 1)
  let u₂ := hG.eigenvectorBasis (σ 2); let e₃ := toLp 2 (ofLp u₀ ⨯₃ ofLp u₁)
  have hu₀ : ‖u₀‖ = 1 := hG.eigenvectorBasis.orthonormal.1 (σ 0)
  have hu₁ : ‖u₁‖ = 1 := hG.eigenvectorBasis.orthonormal.1 (σ 1)
  have hu₂ : ‖u₂‖ = 1 := hG.eigenvectorBasis.orthonormal.1 (σ 2)
  have h₀₁ : inner ℝ u₀ u₁ = 0 := hG.eigenvectorBasis.orthonormal.2 (σ.injective.ne (by decide))
  have h₀₂ : inner ℝ u₀ u₂ = 0 := hG.eigenvectorBasis.orthonormal.2 (σ.injective.ne (by decide))
  have h₁₂ : inner ℝ u₁ u₂ = 0 := hG.eigenvectorBasis.orthonormal.2 (σ.injective.ne (by decide))
  obtain ⟨hε, hc, _, _⟩ := orthonormal_triple_cross hu₀ hu₁ hu₂ h₀₁ h₀₂ h₁₂
  have he₃_pm : e₃ = u₂ ∨ e₃ = -u₂ := by
    rcases sq_eq_one_iff.mp hε with h1 | hm1
    · left; simpa [e₃, h1] using hc
    · right; simpa [e₃, hm1] using hc
  have heig : ∀ k : Fin (Fintype.card (Fin 3)),
      gyrationTensor r *ᵥ ofLp (hG.eigenvectorBasis (σ k)) =
        hG.eigenvalues₀ k • ofLp (hG.eigenvectorBasis (σ k)) := fun k ↦ by
    simpa [Matrix.IsHermitian.eigenvalues, σ] using hG.mulVec_eigenvectorBasis (σ k)
  have htr : (gyrationTensor r).trace =
      hG.eigenvalues₀ 0 + hG.eigenvalues₀ 1 + hG.eigenvalues₀ 2 := by
    rw [hG.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.sum_comp σ hG.eigenvalues]
    simp only [Matrix.IsHermitian.eigenvalues, σ, Equiv.symm_apply_apply]
    exact Fin.sum_univ_three (fun i : Fin 3 ↦ hG.eigenvalues₀ i)
  refine ⟨u₀, u₁, e₃, hG.eigenvalues₀ 0, hG.eigenvalues₀ 1, hG.eigenvalues₀ 2, ?_, ?_, ?_,
    hu₀, hu₁, ?_, h₀₁, ?_, ?_, rfl, heig 0, heig 1, ?_, htr⟩
  · simpa [Matrix.IsHermitian.eigenvalues, σ] using gyrationTensor_eigenvalues_nonneg r (σ 2)
  · exact hG.eigenvalues₀_antitone (by decide : (1 : Fin 3) ≤ 2)
  · exact hG.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 1)
  · rcases he₃_pm with h | h <;> simp [h, hu₂]
  · rcases he₃_pm with h | h <;> simp [h, h₀₂]
  · rcases he₃_pm with h | h <;> simp [h, h₁₂]
  · have hu₂_eig : gyrationTensor r *ᵥ ofLp u₂ = hG.eigenvalues₀ 2 • ofLp u₂ := heig 2
    rcases he₃_pm with h | h
    · rw [h, hu₂_eig]
    · rw [h]; change gyrationTensor r *ᵥ (-ofLp u₂) = hG.eigenvalues₀ 2 • (-ofLp u₂)
      rw [Matrix.mulVec_neg, hu₂_eig, smul_neg]

/-! ### Part 2: Monge Quadric Surface Fitting and Curvature Formulas -/

/-- Monge height polynomial `ζ(u) = (1 / 2) uᵀ C u + ⟨B, u⟩ + A₀` (`Appendix: Quadric surface
fitting`). -/
def mongeHeight (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * (ofLp u ⬝ᵥ (C *ᵥ ofLp u)) + inner ℝ B u + A₀

/-- Defining formula for `mongeHeight`. -/
theorem mongeHeight_def (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) :
    mongeHeight A₀ B C u =
      (1 / 2 : ℝ) * (ofLp u ⬝ᵥ (C *ᵥ ofLp u)) + inner ℝ B u + A₀ := by rfl

/-- Evaluation of `mongeHeight` at the origin `0`. -/
@[simp]
theorem mongeHeight_zero (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    mongeHeight A₀ B C 0 = A₀ := by simp [mongeHeight_def]

/-- Quadric surface patch `σ(u) = center + u₀ e₁ + u₁ e₂ + ζ(u) e₃` in the orthonormal frame
`(e₁, e₂, e₃)` (`Appendix: Quadric surface fitting`). -/
def quadricPatch (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) : ℝ³ :=
  center + u 0 • e₁ + u 1 • e₂ + mongeHeight A₀ B C u • e₃

/-- Defining formula for `quadricPatch`. -/
theorem quadricPatch_def (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) :
    quadricPatch center e₁ e₂ e₃ A₀ B C u =
      center + u 0 • e₁ + u 1 • e₂ + mongeHeight A₀ B C u • e₃ := by rfl

/-- Standard-frame specialization of `quadricPatch` with origin `0` and standard basis vectors. -/
def stdQuadricPatch (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) : ℝ³ :=
  toLp 2 ![u 0, u 1, mongeHeight A₀ B C u]

/-- Defining formula for `stdQuadricPatch`. -/
theorem stdQuadricPatch_def (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ²) :
    stdQuadricPatch A₀ B C u = toLp 2 ![u 0, u 1, mongeHeight A₀ B C u] := by rfl

/-- `stdQuadricPatch` agrees with `quadricPatch` on the standard orthonormal frame. -/
theorem stdQuadricPatch_eq_quadricPatch (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    stdQuadricPatch A₀ B C =
      quadricPatch 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) A₀ B C := by
  funext u; ext k; fin_cases k <;> simp [stdQuadricPatch_def, quadricPatch_def]

private abbrev coordProj (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private def mongeLin (B : ℝ²) : ℝ² →L[ℝ] ℝ := B 0 • coordProj 0 + B 1 • coordProj 1

private def mongeBilin (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ :=
  let c := (C 0 1 + C 1 0) / 2
  (coordProj 0).smulRight (C 0 0 • coordProj 0 + c • coordProj 1) +
    (coordProj 1).smulRight (c • coordProj 0 + C 1 1 • coordProj 1)

private lemma mongeHeight_eq_poly_fun (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    let P₀ := coordProj 0; let P₁ := coordProj 1; let c := (C 0 1 + C 1 0) / 2
    mongeHeight A₀ B C = fun u ↦ (1 / 2 : ℝ) * C 0 0 * (P₀ u * P₀ u) +
      c * (P₀ u * P₁ u) + (1 / 2 : ℝ) * C 1 1 * (P₁ u * P₁ u) + B 0 * P₀ u + B 1 * P₁ u + A₀ := by
  funext u
  simp only [mongeHeight_def, dotProduct, mulVec, Fin.sum_univ_two,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.proj_apply]
  ring

private lemma hasFDerivAt_mongeHeight (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) :
    HasFDerivAt (mongeHeight A₀ B C) (mongeLin B + mongeBilin C p) p := by
  let P₀ := coordProj 0; let P₁ := coordProj 1; let c := (C 0 1 + C 1 0) / 2
  have h00 := ((P₀.hasFDerivAt (x := p)).mul (P₀.hasFDerivAt (x := p))).const_mul
    ((1 / 2 : ℝ) * C 0 0)
  have h01 := ((P₀.hasFDerivAt (x := p)).mul (P₁.hasFDerivAt (x := p))).const_mul c
  have h11 := ((P₁.hasFDerivAt (x := p)).mul (P₁.hasFDerivAt (x := p))).const_mul
    ((1 / 2 : ℝ) * C 1 1)
  rw [mongeHeight_eq_poly_fun]
  convert ((((h00.fun_add h01).fun_add h11).fun_add ((P₀.hasFDerivAt (x := p)).const_mul
    (B 0))).fun_add ((P₁.hasFDerivAt (x := p)).const_mul (B 1))).fun_add
    (hasFDerivAt_const A₀ p) using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mongeLin, mongeBilin,
    P₀, P₁, c, PiLp.proj_apply, smul_eq_mul, add_zero]
  ring

/-- `quadricPatch` is `C²` everywhere on `ℝ²`. -/
theorem quadricPatch_contDiff (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ 2 (quadricPatch center e₁ e₂ e₃ A₀ B C) := by
  have hp0 : ContDiff ℝ 2 (coordProj 0) := (coordProj 0).contDiff
  have hp1 : ContDiff ℝ 2 (coordProj 1) := (coordProj 1).contDiff
  have hm : ContDiff ℝ 2 (mongeHeight A₀ B C) := by
    rw [mongeHeight_eq_poly_fun]
    exact (((((contDiff_const.mul (hp0.mul hp0)).add (contDiff_const.mul (hp0.mul hp1))).add
      (contDiff_const.mul (hp1.mul hp1))).add (contDiff_const.mul hp0)).add
      (contDiff_const.mul hp1)).add contDiff_const
  exact ((contDiff_const.add (hp0.smul contDiff_const)).add (hp1.smul contDiff_const)).add
    (hm.smul contDiff_const)

private lemma fderiv_quadricPatch (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) :
    fderiv ℝ (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      (coordProj 0).smulRight e₁ + (coordProj 1).smulRight e₂ +
        (mongeLin B + mongeBilin C p).smulRight e₃ := by
  have hd := (((hasFDerivAt_const center p).fun_add
    (((coordProj 0).hasFDerivAt (x := p)).smul_const e₁)).fun_add
    (((coordProj 1).hasFDerivAt (x := p)).smul_const e₂)).fun_add
    ((hasFDerivAt_mongeHeight A₀ B C p).smul_const e₃)
  have hfun : quadricPatch center e₁ e₂ e₃ A₀ B C = fun u ↦ center + coordProj 0 u • e₁ +
      coordProj 1 u • e₂ + mongeHeight A₀ B C u • e₃ :=
    funext fun u ↦ quadricPatch_def center e₁ e₂ e₃ A₀ B C u
  rw [hfun, hd.fderiv]; simp

private lemma paramTangent_quadricPatch_gen (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) (i : Fin 2) :
    let c := (C 0 1 + C 1 0) / 2
    let g₀ := B 0 + C 0 0 * p 0 + c * p 1; let g₁ := B 1 + c * p 0 + C 1 1 * p 1
    ParametricSurface.paramTangent (quadricPatch center e₁ e₂ e₃ A₀ B C) p i =
      if i = 0 then e₁ + g₀ • e₃ else e₂ + g₁ • e₃ := by
  rw [ParametricSurface.paramTangent_def, fderiv_quadricPatch]
  fin_cases i <;> simp [mongeLin, mongeBilin, add_assoc] <;> ring_nf

/-- Coordinate tangent vectors of `quadricPatch` at arbitrary `p` when `C` is symmetric. -/
theorem quadricPatch_paramTangent (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) (i : Fin 2) :
    let g := B + toLp 2 (C *ᵥ ofLp p)
    ParametricSurface.paramTangent (quadricPatch center e₁ e₂ e₃ A₀ B C) p i =
      if i = 0 then e₁ + g 0 • e₃ else e₂ + g 1 • e₃ := by
  have hc : (C 0 1 + C 1 0) / 2 = C 0 1 := by rw [hC.apply 0 1]; ring
  have h10 : C 1 0 = C 0 1 := hC.apply 0 1
  simpa [hc, h10, mulVec, dotProduct, Fin.sum_univ_two, add_assoc] using
    paramTangent_quadricPatch_gen center e₁ e₂ e₃ A₀ B C p i

/-- Second coordinate partial derivatives of `quadricPatch` at arbitrary `p` when `C` is symmetric:
`∂²σ/(∂uⁱ ∂uʲ)(p) = C_{ij} e₃`. -/
theorem quadricPatch_paramSecondDeriv (center e₁ e₂ e₃ : ℝ³) (A₀ : ℝ) (B : ℝ²)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (quadricPatch center e₁ e₂ e₃ A₀ B C) p i j =
      C i j • e₃ := by
  let L₀ := (coordProj 0).smulRight e₁ + (coordProj 1).smulRight e₂ + (mongeLin B).smulRight e₃
  let L₁ := (ContinuousLinearMap.smulRightL ℝ ℝ² ℝ³).flip e₃ ∘L mongeBilin C
  have hfun : fderiv ℝ (quadricPatch center e₁ e₂ e₃ A₀ B C) = fun q ↦ L₀ + L₁ q := by
    funext q; rw [fderiv_quadricPatch]; ext v k; simp [L₀, L₁]; ring
  have hd : HasFDerivAt (fderiv ℝ (quadricPatch center e₁ e₂ e₃ A₀ B C)) L₁ p := by
    rw [hfun]; simpa using (hasFDerivAt_const L₀ p).fun_add (L₁.hasFDerivAt (x := p))
  rw [ParametricSurface.paramSecondDeriv_eq_fderiv_fderiv
    ((quadricPatch_contDiff center e₁ e₂ e₃ A₀ B C).contDiffAt) i j, hd.fderiv]
  have h10 : C 1 0 = C 0 1 := hC.apply 0 1
  change mongeBilin C (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • e₃ = C i j • e₃
  congr 1; fin_cases i <;> fin_cases j <;> simp [mongeBilin, h10]

private lemma firstFundForm_quadricPatch_gen (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) :
    let c := (C 0 1 + C 1 0) / 2
    let g₀ := B 0 + C 0 0 * p 0 + c * p 1; let g₁ := B 1 + c * p 0 + C 1 1 * p 1
    ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      Matrix.of ![![1 + g₀ ^ 2, g₀ * g₁], ![g₀ * g₁, 1 + g₁ ^ 2]] := by
  intro c g₀ g₁
  have hdot {u v : ℝ³} (hu3 : inner ℝ u e₃ = 0) (hv3 : inner ℝ v e₃ = 0) (a b : ℝ) :
      inner ℝ (u + a • e₃) (v + b • e₃) = inner ℝ u v + a * b := by
    have h3v : inner ℝ e₃ v = 0 := by rw [real_inner_comm, hv3]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hu3, h3v,
      real_inner_self_eq_norm_sq, he₃]; ring
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  ext i j
  rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
    (rw [ParametricSurface.firstFundForm_apply]; simp_rw [paramTangent_quadricPatch_gen])
  · simp only [↓reduceIte]; rw [hdot h₁₃ h₁₃, real_inner_self_eq_norm_sq, he₁]; simp [c, g₀]; ring
  · simp only [↓reduceIte, one_ne_zero]; rw [hdot h₁₃ h₂₃, h₁₂]; simp [c, g₀, g₁]
  · simp only [↓reduceIte, one_ne_zero]; rw [hdot h₂₃ h₁₃, real_inner_comm, h₁₂]
    simp [c, g₀, g₁]; ring
  · simp only [↓reduceIte, one_ne_zero]; rw [hdot h₂₃ h₂₃, real_inner_self_eq_norm_sq, he₂]
    simp [c, g₁]; ring

section OrthonormalFramePatch

variable (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
  (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
  (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
  (A₀ : ℝ) (B : ℝ²)

include he₁ he₂ he₃ h₁₂ h₁₃ h₂₃

/-- **First fundamental form of `quadricPatch` at arbitrary `p`** for an orthonormal frame
`(e₁, e₂, e₃)` and symmetric `C`. -/
theorem quadricPatch_firstFundForm {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) :
    let g := B + toLp 2 (C *ᵥ ofLp p)
    ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      Matrix.of ![![1 + (g 0) ^ 2, g 0 * g 1], ![g 0 * g 1, 1 + (g 1) ^ 2]] := by
  have hc : (C 0 1 + C 1 0) / 2 = C 0 1 := by rw [hC.apply 0 1]; ring
  have h10 : C 1 0 = C 0 1 := hC.apply 0 1
  simpa [hc, h10, mulVec, dotProduct, Fin.sum_univ_two, add_assoc] using
    firstFundForm_quadricPatch_gen center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C p

/-- **First fundamental form of `quadricPatch` at `0`** for an orthonormal frame `(e₁, e₂, e₃)`. -/
theorem quadricPatch_firstFundForm_zero (C : Matrix (Fin 2) (Fin 2) ℝ) :
    ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) 0 =
      Matrix.of ![![1 + (B 0) ^ 2, B 0 * B 1], ![B 0 * B 1, 1 + (B 1) ^ 2]] := by
  simpa using firstFundForm_quadricPatch_gen center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C 0

/-- **Determinant of the first fundamental form of `quadricPatch` at `p`**:
`det I(p) = 1 + ‖B + C p‖²`. -/
theorem quadricPatch_firstFundForm_det {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) :
    (ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p).det =
      1 + ‖B + toLp 2 (C *ᵥ ofLp p)‖ ^ 2 := by
  rw [quadricPatch_firstFundForm center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p, Matrix.det_fin_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

/-- **Determinant of the first fundamental form of `quadricPatch` at `0`**:
`det I(0) = 1 + ‖B‖²`. -/
theorem quadricPatch_firstFundForm_det_zero (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) 0).det =
      1 + ‖B‖ ^ 2 := by
  rw [quadricPatch_firstFundForm_zero center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C, Matrix.det_fin_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

/-- **Regularity at arbitrary `p`:** `quadricPatch` is everywhere regular (`normalCross ≠ 0`). -/
theorem quadricPatch_normalCross_ne_zero_at (C : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ²) :
    ParametricSurface.normalCross (quadricPatch center e₁ e₂ e₃ A₀ B C) p ≠ 0 := by
  rw [← ParametricSurface.firstFundForm_det_pos_iff,
    firstFundForm_quadricPatch_gen center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C p, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set c := (C 0 1 + C 1 0) / 2
  set g₀ := B 0 + C 0 0 * p 0 + c * p 1; set g₁ := B 1 + c * p 0 + C 1 1 * p 1
  rw [show (1 + g₀ ^ 2) * (1 + g₁ ^ 2) - g₀ * g₁ * (g₀ * g₁) = 1 + g₀ ^ 2 + g₁ ^ 2 by ring]
  positivity

/-- **Regularity at `0`:** `quadricPatch` is regular at `0` (`normalCross ≠ 0`). -/
theorem quadricPatch_normalCross_ne_zero (C : Matrix (Fin 2) (Fin 2) ℝ) :
    ParametricSurface.normalCross (quadricPatch center e₁ e₂ e₃ A₀ B C) 0 ≠ 0 :=
  quadricPatch_normalCross_ne_zero_at center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C 0

private lemma quadricPatch_secondFundFormMat_eq {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm)
    (p : ℝ²) :
    let ε := inner ℝ e₃ (toLp 2 (ofLp e₁ ⨯₃ ofLp e₂)); let g := B + toLp 2 (C *ᵥ ofLp p)
    ParametricSurface.secondFundFormMat (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      (ε / √(1 + ‖g‖ ^ 2)) • C := by
  intro ε g
  obtain ⟨_, hc₁₂, hc₃₂, hc₁₃⟩ := orthonormal_triple_cross he₁ he₂ he₃ h₁₂ h₁₃ h₂₃
  have h12_of : ofLp e₁ ⨯₃ ofLp e₂ = ε • ofLp e₃ := congrArg ofLp hc₁₂
  have h32_of : ofLp e₃ ⨯₃ ofLp e₂ = -(ε • ofLp e₁) := congrArg ofLp hc₃₂
  have h13_of : ofLp e₁ ⨯₃ ofLp e₃ = -(ε • ofLp e₂) := congrArg ofLp hc₁₃
  have hnc : ParametricSurface.normalCross (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      ε • (e₃ - g 0 • e₁ - g 1 • e₂) := by
    rw [ParametricSurface.normalCross_def, quadricPatch_paramTangent center e₁ e₂ e₃ A₀ B hC p 0,
      quadricPatch_paramTangent center e₁ e₂ e₃ A₀ B hC p 1]
    apply WithLp.equiv 2 (Fin 3 → ℝ) |>.injective
    simp only [↓reduceIte, one_ne_zero, WithLp.ofLp_add, WithLp.ofLp_smul]
    change (ofLp e₁ + g 0 • ofLp e₃) ⨯₃ (ofLp e₂ + g 1 • ofLp e₃) =
      ε • (ofLp e₃ - g 0 • ofLp e₁ - g 1 • ofLp e₂)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
      add_zero, h12_of, h32_of, h13_of]
    ext k; simp; ring
  have hun : ParametricSurface.unitNormal (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      (ε / √(1 + ‖g‖ ^ 2)) • (e₃ - g 0 • e₁ - g 1 • e₂) := by
    rw [ParametricSurface.unitNormal_def, ParametricSurface.norm_normalCross_eq_sqrt_det,
      quadricPatch_firstFundForm_det center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p, hnc,
      smul_smul, div_eq_inv_mul, mul_comm]
  have h₃₁ : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm, h₁₃]
  have h₃₂ : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm, h₂₃]
  ext i j
  rw [ParametricSurface.secondFundFormMat_apply,
    quadricPatch_paramSecondDeriv center e₁ e₂ e₃ A₀ B hC p i j, hun, Matrix.smul_apply,
    smul_eq_mul, real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₃, h₃₁, h₃₂]
  ring

/-- **Exact Gaussian curvature of `quadricPatch` at arbitrary `p`:**
`K(p) = det C / (1 + ‖B + C p‖²)²`, holding for any orthonormal frame `(e₁, e₂, e₃)` regardless
of frame orientation. -/
theorem quadricPatch_gaussCurvature {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) :
    ParametricSurface.gaussCurvature (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      C.det / (1 + ‖B + toLp 2 (C *ᵥ ofLp p)‖ ^ 2) ^ 2 := by
  let g := B + toLp 2 (C *ᵥ ofLp p)
  have hnc := quadricPatch_normalCross_ne_zero_at center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C p
  obtain ⟨hε, _, _, _⟩ := orthonormal_triple_cross he₁ he₂ he₃ h₁₂ h₁₃ h₂₃
  have hpos : 0 ≤ 1 + ‖g‖ ^ 2 := by positivity
  have hne : 1 + ‖B + toLp 2 (C *ᵥ ofLp p)‖ ^ 2 ≠ 0 := by positivity
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc,
    quadricPatch_secondFundFormMat_eq center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p,
    quadricPatch_firstFundForm_det center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p,
    Matrix.det_smul, Fintype.card_fin, div_pow, hε, Real.sq_sqrt hpos]
  dsimp only [g]; field_simp [hne]

/-- **Exact Gaussian curvature of `quadricPatch` at `0`** (`main.tex:441`):
`K(0) = det C / (1 + ‖B‖²)²`. -/
theorem quadricPatch_gaussCurvature_zero {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    ParametricSurface.gaussCurvature (quadricPatch center e₁ e₂ e₃ A₀ B C) 0 =
      C.det / (1 + ‖B‖ ^ 2) ^ 2 := by
  simpa using quadricPatch_gaussCurvature center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC 0

/-- **Exact mean curvature of `quadricPatch` at arbitrary `p`** for a right-handed orthonormal
frame `(e₁, e₂, e₃)` and symmetric `C`. -/
theorem quadricPatch_meanCurvature (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) (p : ℝ²) :
    let g := B + toLp 2 (C *ᵥ ofLp p)
    ParametricSurface.meanCurvature (quadricPatch center e₁ e₂ e₃ A₀ B C) p =
      ((1 + (g 1) ^ 2) * C 0 0 - 2 * g 0 * g 1 * C 0 1 + (1 + (g 0) ^ 2) * C 1 1) /
        (2 * (1 + ‖g‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  intro g
  have hnc := quadricPatch_normalCross_ne_zero_at center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B C p
  have hcd := (quadricPatch_contDiff center e₁ e₂ e₃ A₀ B C).contDiffAt (x := p)
  have hε : inner ℝ e₃ (toLp 2 (ofLp e₁ ⨯₃ ofLp e₂)) = 1 := by
    rw [he_cross, real_inner_self_eq_norm_sq, he₃, one_pow]
  have hpos : 0 < 1 + ‖g‖ ^ 2 := by positivity
  have hrpow : (1 + ‖g‖ ^ 2) ^ ((3 : ℝ) / 2) = (1 + ‖g‖ ^ 2) * √(1 + ‖g‖ ^ 2) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hdet_eq :
      ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p 0 0 *
          ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p 1 1 -
        ParametricSurface.firstFundForm (quadricPatch center e₁ e₂ e₃ A₀ B C) p 0 1 ^ 2 =
      1 + ‖g‖ ^ 2 := by
    have hsymm := (ParametricSurface.firstFundForm_isSymm
      (quadricPatch center e₁ e₂ e₃ A₀ B C) p).apply 0 1
    have hdet := quadricPatch_firstFundForm_det center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p
    rw [Matrix.det_fin_two, hsymm] at hdet; simpa [sq] using hdet
  rw [ParametricSurface.meanCurvature_eq_div_symm hcd hnc]
  dsimp only
  rw [hdet_eq, quadricPatch_secondFundFormMat_eq center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p,
    quadricPatch_firstFundForm center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B hC p, hε, hrpow]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; ring

/-- **Exact mean curvature of `quadricPatch` at `0`** (`main.tex:445`) for a right-handed
orthonormal frame `(e₁, e₂, e₃)` and symmetric `C`. -/
theorem quadricPatch_meanCurvature_zero (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    ParametricSurface.meanCurvature (quadricPatch center e₁ e₂ e₃ A₀ B C) 0 =
      ((1 + (B 1) ^ 2) * C 0 0 - 2 * B 0 * B 1 * C 0 1 + (1 + (B 0) ^ 2) * C 1 1) /
        (2 * (1 + ‖B‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  simpa using quadricPatch_meanCurvature center he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ B he_cross hC 0

end OrthonormalFramePatch

private lemma std_single_norm (k : Fin 3) : ‖(EuclideanSpace.single k (1 : ℝ) : ℝ³)‖ = 1 := by simp

private lemma std_single_inner {j k : Fin 3} (h : j ≠ k) :
    inner ℝ (EuclideanSpace.single j (1 : ℝ) : ℝ³) (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_left, h]

private lemma std_single_cross :
    toLp 2 (ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;> simp [cross_apply]

/-- Exact Gaussian curvature of `stdQuadricPatch` at `0`. -/
theorem stdQuadricPatch_gaussCurvature_zero (A₀ : ℝ) (B : ℝ²)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    ParametricSurface.gaussCurvature (stdQuadricPatch A₀ B C) 0 =
      C.det / (1 + ‖B‖ ^ 2) ^ 2 := by
  rw [stdQuadricPatch_eq_quadricPatch]
  exact quadricPatch_gaussCurvature_zero 0 (std_single_norm 0) (std_single_norm 1)
    (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
    (std_single_inner (by decide)) A₀ B hC

/-- Exact mean curvature of `stdQuadricPatch` at `0`. -/
theorem stdQuadricPatch_meanCurvature_zero (A₀ : ℝ) (B : ℝ²)
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    ParametricSurface.meanCurvature (stdQuadricPatch A₀ B C) 0 =
      ((1 + (B 1) ^ 2) * C 0 0 - 2 * B 0 * B 1 * C 0 1 + (1 + (B 0) ^ 2) * C 1 1) /
        (2 * (1 + ‖B‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [stdQuadricPatch_eq_quadricPatch]
  exact quadricPatch_meanCurvature_zero 0 (std_single_norm 0) (std_single_norm 1)
    (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
    (std_single_inner (by decide)) A₀ B std_single_cross hC

/-! ### Part 3: Residual Functional and Concrete Non-Degenerate Witness -/

/-- Least-squares Monge quadric fitting residual functional
`I[A₀, B, C] = M⁻¹ ∑ i, (r_{i,3} - ζ(r_{i,1}, r_{i,2}))²` (`main.tex:435`, with the summation
index `j` corrected to `i`). -/
def quadricResidual {M : ℕ} (coords : Fin M → ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M,
    (coords i 2 - mongeHeight A₀ B C (toLp 2 ![coords i 0, coords i 1])) ^ 2

/-- Defining formula for `quadricResidual`. -/
theorem quadricResidual_def {M : ℕ} (coords : Fin M → ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    quadricResidual coords A₀ B C = (M : ℝ)⁻¹ * ∑ i : Fin M,
      (coords i 2 - mongeHeight A₀ B C (toLp 2 ![coords i 0, coords i 1])) ^ 2 := by rfl

/-- The quadric residual functional is always nonnegative. -/
theorem quadricResidual_nonneg {M : ℕ} (coords : Fin M → ℝ³) (A₀ : ℝ) (B : ℝ²)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ quadricResidual coords A₀ B C :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `M > 0`, `quadricResidual` vanishes iff every point lies on
`z = mongeHeight A₀ B C (x, y)`. -/
theorem quadricResidual_eq_zero_iff {M : ℕ} (hM : 0 < M) (coords : Fin M → ℝ³)
    (A₀ : ℝ) (B : ℝ²) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    quadricResidual coords A₀ B C = 0 ↔
      ∀ i : Fin M, coords i 2 = mongeHeight A₀ B C (toLp 2 ![coords i 0, coords i 1]) := by
  have hM_ne : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [quadricResidual_def, mul_eq_zero, or_iff_right hM_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Concrete non-planar 4-point saddle cloud `(±1, 0, 1/2)` and `(0, ±1, -1/2)`. -/
def saddleCloud : Fin 4 → ℝ³ :=
  ![toLp 2 ![1, 0, 1 / 2], toLp 2 ![-1, 0, 1 / 2],
    toLp 2 ![0, 1, -1 / 2], toLp 2 ![0, -1, -1 / 2]]

/-- `saddleCloud` has center of mass `0`. -/
theorem gyrationCenter_saddleCloud : gyrationCenter saddleCloud = 0 := by
  ext a; fin_cases a <;> simp [gyrationCenter_apply, saddleCloud, Fin.sum_univ_four]; norm_num

/-- `gyrationTensor saddleCloud` is `diag(1/2, 1/2, 1/4)`. -/
theorem gyrationTensor_saddleCloud :
    gyrationTensor saddleCloud = Matrix.diagonal ![1 / 2, 1 / 2, 1 / 4] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [gyrationTensor_apply, saddleCloud, Fin.sum_univ_four] <;> norm_num

/-- `gyrationTensor saddleCloud` is strictly positive definite (all 3 eigenvalues positive). -/
theorem gyrationTensor_saddleCloud_posDef : (gyrationTensor saddleCloud).PosDef := by
  rw [gyrationTensor_saddleCloud, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- `saddleCloud` fits `C = diag(1, -1)` with zero residual. -/
theorem quadricResidual_saddleCloud_zero :
    quadricResidual saddleCloud 0 0 (Matrix.of ![![1, 0], ![0, -1]]) = 0 := by
  rw [quadricResidual_eq_zero_iff (by decide)]
  intro i; fin_cases i <;>
    simp [saddleCloud, mongeHeight_def, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Disproof of the literal `r^*_{j,2}` indexing printed in `main.tex:435`: for every fixed
`j : Fin 4`, replacing `saddleCloud i 1` by `saddleCloud j 1` yields a nonzero residual on the
exact-fit saddle cloud `saddleCloud`, disagreeing with `quadricResidual_saddleCloud_zero`. -/
theorem quadricResidual_misindexed_ne_zero (j : Fin 4) :
    (4 : ℝ)⁻¹ * ∑ i : Fin 4,
      (saddleCloud i 2 -
        mongeHeight 0 0 (Matrix.of ![![1, 0], ![0, -1]])
          (toLp 2 ![saddleCloud i 0, saddleCloud j 1])) ^ 2 ≠
      quadricResidual saddleCloud 0 0 (Matrix.of ![![1, 0], ![0, -1]]) := by
  rw [quadricResidual_saddleCloud_zero]
  fin_cases j <;>
    simp [saddleCloud, mongeHeight_def, mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> norm_num

/-- Fitting `saddleCloud` with positive curvature `C = I₂` incurs strictly positive residual. -/
theorem quadricResidual_saddleCloud_bowl_pos :
    0 < quadricResidual saddleCloud 0 0 (Matrix.of ![![1, 0], ![0, 1]]) := by
  simp [quadricResidual_def, saddleCloud, mongeHeight_def, mulVec, dotProduct, Fin.sum_univ_four,
    Fin.sum_univ_two]; norm_num

private lemma diag_isSymm (a b : ℝ) : (Matrix.of ![![a, 0], ![0, b]]).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Concrete saddle quadric surface built on the right-handed eigenframe of `saddleCloud` with
`B = (1, 2)` and `C = diag(1, -1)` has strictly negative Gaussian curvature `K = -1 / 36 < 0`
at `0`. -/
theorem quadricPatch_saddle_gaussCurvature_lt_zero :
    let e₀ : ℝ³ := EuclideanSpace.single 0 1
    let e₁ : ℝ³ := EuclideanSpace.single 1 1
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let B : ℝ² := toLp 2 ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    ParametricSurface.gaussCurvature
        (quadricPatch (gyrationCenter saddleCloud) e₀ e₁ e₂ 1 B C) 0 < 0 := by
  dsimp only
  rw [quadricPatch_gaussCurvature_zero _ (std_single_norm 0) (std_single_norm 1)
    (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
    (std_single_inner (by decide)) 1 (toLp 2 ![1, 2]) (diag_isSymm 1 (-1))]
  simp [Matrix.det_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num

/-- Concrete saddle quadric surface with `B = (1, 2)` and `C = diag(1, -1)` has nonzero
mean curvature at `0`. -/
theorem quadricPatch_saddle_meanCurvature_ne_zero :
    let e₀ : ℝ³ := EuclideanSpace.single 0 1
    let e₁ : ℝ³ := EuclideanSpace.single 1 1
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let B : ℝ² := toLp 2 ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    ParametricSurface.meanCurvature
        (quadricPatch (gyrationCenter saddleCloud) e₀ e₁ e₂ 1 B C) 0 ≠ 0 := by
  dsimp only
  rw [quadricPatch_meanCurvature_zero _ (std_single_norm 0) (std_single_norm 1)
    (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
    (std_single_inner (by decide)) 1 (toLp 2 ![1, 2]) std_single_cross (diag_isSymm 1 (-1))]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact div_ne_zero (by norm_num) (by positivity)

/-- Concrete bowl quadric surface built on the right-handed eigenframe of `saddleCloud` with
`B = (1, 2)` and `C = I₂` has strictly positive Gaussian and mean curvatures at `0`. -/
theorem quadricPatch_bowl_gaussCurvature_and_meanCurvature_pos :
    let e₀ : ℝ³ := EuclideanSpace.single 0 1
    let e₁ : ℝ³ := EuclideanSpace.single 1 1
    let e₂ : ℝ³ := EuclideanSpace.single 2 1
    let B : ℝ² := toLp 2 ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    0 < ParametricSurface.gaussCurvature
        (quadricPatch (gyrationCenter saddleCloud) e₀ e₁ e₂ 1 B C) 0 ∧
      0 < ParametricSurface.meanCurvature
        (quadricPatch (gyrationCenter saddleCloud) e₀ e₁ e₂ 1 B C) 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [quadricPatch_gaussCurvature_zero _ (std_single_norm 0) (std_single_norm 1)
      (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
      (std_single_inner (by decide)) 1 (toLp 2 ![1, 2]) (diag_isSymm 1 1)]
    simp [Matrix.det_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  · rw [quadricPatch_meanCurvature_zero _ (std_single_norm 0) (std_single_norm 1)
      (std_single_norm 2) (std_single_inner (by decide)) (std_single_inner (by decide))
      (std_single_inner (by decide)) 1 (toLp 2 ![1, 2]) std_single_cross (diag_isSymm 1 1)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_pos (by norm_num) (by positivity)

/-- **Umbilical sphere (`main.tex:265`):** for `B = 0` and `C = c • I₂` (`c ≠ 0`),
`K = c² > 0`, `H = c ≠ 0`, and the curvature ratio `K / H²` equals `1`. -/
theorem quadricPatch_umbilic_gauss_div_mean_sq (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) (A₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![0, c]]
    let S := quadricPatch center e₁ e₂ e₃ A₀ 0 C
    ParametricSurface.gaussCurvature S 0 = c ^ 2 ∧
      ParametricSurface.meanCurvature S 0 = c ∧
      ParametricSurface.gaussCurvature S 0 / ParametricSurface.meanCurvature S 0 ^ 2 = 1 := by
  dsimp only
  have hC := diag_isSymm c c
  have hK : ParametricSurface.gaussCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, c]])) 0 = c ^ 2 := by
    rw [quadricPatch_gaussCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 hC]
    simp [Matrix.det_fin_two]; ring
  have hH : ParametricSurface.meanCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, c]])) 0 = c := by
    rw [quadricPatch_meanCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 he_cross hC]
    simp [Matrix.of_apply]
  refine ⟨hK, hH, ?_⟩
  rw [hK, hH, div_self (pow_ne_zero 2 hc)]

/-- **Symmetric minimal saddle (`main.tex:265`):** for `B = 0` and `C = diag(c, -c)` (`c ≠ 0`),
`H = 0` and `K = -c² < 0`. -/
theorem quadricPatch_minimal_saddle_mean_zero_gauss_neg (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) (A₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![0, -c]]
    let S := quadricPatch center e₁ e₂ e₃ A₀ 0 C
    ParametricSurface.meanCurvature S 0 = 0 ∧
      ParametricSurface.gaussCurvature S 0 = -(c ^ 2) ∧
      ParametricSurface.gaussCurvature S 0 < 0 := by
  dsimp only
  have hC := diag_isSymm c (-c)
  have hH : ParametricSurface.meanCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, -c]])) 0 = 0 := by
    rw [quadricPatch_meanCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 he_cross hC]
    simp [Matrix.of_apply]
  have hK : ParametricSurface.gaussCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, -c]])) 0 = -(c ^ 2) := by
    rw [quadricPatch_gaussCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 hC]
    simp [Matrix.det_fin_two]; ring
  exact ⟨hH, hK, by rw [hK]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hc)⟩

/-- **Negative-curvature ratio divergence (`main.tex:265`):** perturbing the symmetric saddle
by `C(ε) = diag(c + ε, -c)` yields `K / H² = -4c(c + ε) / ε² → -∞` as `ε → 0`, `ε ≠ 0`. -/
theorem quadricPatch_saddle_ratio_tendsto_atBot (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) (A₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        let S := quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c + ε, 0], ![0, -c]])
        ParametricSurface.gaussCurvature S 0 / ParametricSurface.meanCurvature S 0 ^ 2)
      (nhdsWithin (0 : ℝ) {0}ᶜ) Filter.atBot := by
  have h_eq : ∀ ε : ℝ,
      let S := quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c + ε, 0], ![0, -c]])
      ParametricSurface.gaussCurvature S 0 / ParametricSurface.meanCurvature S 0 ^ 2 =
        -(4 * c * (c + ε)) / ε ^ 2 := by
    intro ε
    dsimp only
    have hC := diag_isSymm (c + ε) (-c)
    rw [quadricPatch_gaussCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 hC,
      quadricPatch_meanCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 he_cross hC]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_pow, div_one, mul_zero, sub_zero, mul_neg]
    have hpow : (1 : ℝ) ^ ((3 : ℝ) / 2) = 1 := Real.one_rpow _
    rw [hpow]
    by_cases hε : ε = 0
    · subst hε; simp
    · field_simp [hε]; ring
  simp_rw [h_eq, Filter.tendsto_atBot, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  intro b
  let M : ℝ := max (-b) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨min (|c| / 2) (min 1 (2 * c ^ 2 / M)),
    lt_min (div_pos (abs_pos.mpr hc) (by norm_num)) (lt_min one_pos (by positivity)),
    fun {ε} hdist hne ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
  rw [Real.dist_eq, sub_zero] at hdist
  have hε_c : |ε| < |c| / 2 := hdist.trans_le (min_le_left _ _)
  have hε_1 : |ε| < 1 := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_M : |ε| < 2 * c ^ 2 / M :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hce_abs : |c * ε| ≤ c ^ 2 / 2 := by
    rw [abs_mul, show c ^ 2 / 2 = |c| * (|c| / 2) by rw [← sq_abs c]; ring]
    exact mul_le_mul_of_nonneg_left hε_c.le (abs_nonneg c)
  have hprod_ge : c ^ 2 / 2 ≤ c * (c + ε) := by
    have := (abs_le.mp hce_abs).1
    nlinarith [show c * (c + ε) = c ^ 2 + c * ε by ring]
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hne
  have hε2_le : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs ε, sq]
    exact mul_le_of_le_one_left (abs_nonneg ε) hε_1.le
  have hMε2 : M * ε ^ 2 < 2 * c ^ 2 := by
    have hlt := mul_lt_mul_of_pos_left hε_M hM
    have hMeq : M * (2 * c ^ 2 / M) = 2 * c ^ 2 := mul_div_cancel₀ _ hM.ne'
    have hmul : M * ε ^ 2 ≤ M * |ε| := mul_le_mul_of_nonneg_left hε2_le hM.le
    linarith
  have hbM : b ≥ -M := by linarith [le_max_left (-b) 1]
  rw [div_le_iff₀ hε2_pos]
  nlinarith

/-- **Parabolic sheet (`main.tex:265`):** for `B = 0` and degenerate `C = diag(c, 0)` (`c ≠ 0`),
`K = 0`, `H = c / 2 ≠ 0`, and `K / H² = 0`. -/
theorem quadricPatch_parabolic_gauss_zero (center : ℝ³) {e₁ e₂ e₃ : ℝ³}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (h₁₃ : inner ℝ e₁ e₃ = 0) (h₂₃ : inner ℝ e₂ e₃ = 0)
    (he_cross : toLp 2 (ofLp e₁ ⨯₃ ofLp e₂) = e₃) (A₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![0, 0]]
    let S := quadricPatch center e₁ e₂ e₃ A₀ 0 C
    ParametricSurface.gaussCurvature S 0 = 0 ∧
      ParametricSurface.meanCurvature S 0 = c / 2 ∧
      ParametricSurface.meanCurvature S 0 ≠ 0 ∧
      ParametricSurface.gaussCurvature S 0 / ParametricSurface.meanCurvature S 0 ^ 2 = 0 := by
  dsimp only
  have hC := diag_isSymm c 0
  have hK : ParametricSurface.gaussCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, 0]])) 0 = 0 := by
    rw [quadricPatch_gaussCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 hC]
    simp [Matrix.det_fin_two]
  have hH : ParametricSurface.meanCurvature
      (quadricPatch center e₁ e₂ e₃ A₀ 0 (Matrix.of ![![c, 0], ![0, 0]])) 0 = c / 2 := by
    rw [quadricPatch_meanCurvature_zero _ he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ A₀ 0 he_cross hC]
    simp [Matrix.of_apply]
  refine ⟨hK, hH, ?_, ?_⟩
  · rw [hH]; exact div_ne_zero hc (by norm_num)
  · rw [hK, zero_div]

end

end Papers.arxiv_2406_13590

end
