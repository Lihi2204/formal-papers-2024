module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v1),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04131.PlanarSymmetry

import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Stochastic Identities for Axially Symmetric Random Tensors in Three Dimensions

Core formalization of Section 5 of A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin,
*Stochastic identities for random isotropic fields* (`arXiv:2409.04131v1`, *Phys. Rev. Fluids* 10,
L022602):

1. Axial symmetry `IsAxiallySymmetricMatrixLaw μ u` around an arbitrary direction
   `u : EuclideanSpace ℝ (Fin 3)`, implication from `SO(3)` and `O(3)` isotropy, and transport
   under special orthogonal coordinate-frame rotations `Q ∈ SO(3)`.
2. Reduction of axial symmetry around `e₁` (resp. `e₃`) to `(2, 3)`-planar (resp. `(1, 2)`-planar)
   rotation invariance, yielding the two general-axis `SO(3)` frame identities and their two
   continuous one-parameter (`ψ : ℝ`) families around `u`.

## Main declarations

* `Papers.arxiv_2409_04131.IsAxiallySymmetricMatrixLaw`,
  `Papers.arxiv_2409_04131.isAxiallySymmetricMatrixLaw_map_conj`: axial symmetry around `u` and
  frame conjugation covariance.
* `Papers.arxiv_2409_04131.isPlaneRotationInvariant_two_three_of_axial_e1`,
  `Papers.arxiv_2409_04131.isPlaneRotationInvariant_one_two_of_axial_e3`: reduction of canonical
  axial symmetry to planar rotation invariance.
* `Papers.arxiv_2409_04131.axial_first_axis_frame_identity`,
  `Papers.arxiv_2409_04131.axial_third_axis_frame_identity`,
  `Papers.arxiv_2409_04131.axial_first_axis_family_identity`,
  `Papers.arxiv_2409_04131.axial_third_axis_family_identity`: general-axis `SO(3)` frame
  identities and continuous one-parameter families.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v1`, Section 5):
  - L280–L288 -> `IsAxiallySymmetricMatrixLaw`,
    `isPlaneRotationInvariant_two_three_of_axial_e1`, `axial_first_axis_frame_identity`
  - L303–L313 -> `isPlaneRotationInvariant_one_two_of_axial_e3`,
    `axial_third_axis_frame_identity`, `axial_third_axis_family_identity`
  - L336–L344 -> `isAxiallySymmetricMatrixLaw_map_conj`, `axial_first_axis_family_identity`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Axial symmetry, isotropy implications, and frame transport -/

section AxialSymmetryCore

/-- A probability measure `μ` on `Matrix (Fin 3) (Fin 3) ℝ` is axially symmetric around a
direction `u : EuclideanSpace ℝ (Fin 3)` if it is invariant under conjugation by every proper
rotation `R ∈ SO(3)` fixing `u`. -/
def IsAxiallySymmetricMatrixLaw (μ : Measure (Matrix (Fin 3) (Fin 3) ℝ))
    (u : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    R *ᵥ u.ofLp = u.ofLp → Measure.map (fun A ↦ Rᵀ * A * R) μ = μ

theorem isAxiallySymmetricMatrixLaw_iff (μ : Measure (Matrix (Fin 3) (Fin 3) ℝ))
    (u : EuclideanSpace ℝ (Fin 3)) :
    IsAxiallySymmetricMatrixLaw μ u ↔
      ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        R *ᵥ u.ofLp = u.ofLp → Measure.map (fun A ↦ Rᵀ * A * R) μ = μ := Iff.rfl

/-- Every `SO(3)`-invariant matrix law is axially symmetric around every direction `u`. -/
theorem IsSOInvariant.isAxiallySymmetricMatrixLaw {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    (hμ : IsSOInvariant μ) (u : EuclideanSpace ℝ (Fin 3)) :
    IsAxiallySymmetricMatrixLaw μ u := by
  rw [isAxiallySymmetricMatrixLaw_iff]
  intro R hR _
  exact (isSOInvariant_iff μ).mp hμ R hR

/-- Every `O(3)`-isotropic matrix law is axially symmetric around every direction `u`. -/
theorem IsIsotropicMatrixLaw.isAxiallySymmetricMatrixLaw {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    (hμ : IsIsotropicMatrixLaw μ) (u : EuclideanSpace ℝ (Fin 3)) :
    IsAxiallySymmetricMatrixLaw μ u :=
  hμ.isSOInvariant.isAxiallySymmetricMatrixLaw u

private lemma transpose_mem_specialOrthogonalGroup {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_tr_mul : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ_orth
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hQ_tr_mul
  · rw [Matrix.det_transpose]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2

/-- Transport of axial symmetry under an `SO(3)` change of basis `A ↦ Qᵀ * A * Q`: if `μ` is
axially symmetric around `u`, then `Measure.map (fun A ↦ Qᵀ * A * Q) μ` is axially symmetric
around `Qᵀ u`. -/
theorem isAxiallySymmetricMatrixLaw_map_conj {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    {u : EuclideanSpace ℝ (Fin 3)} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hμ : IsAxiallySymmetricMatrixLaw μ u) :
    IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ Qᵀ * A * Q) μ)
      (WithLp.toLp 2 (Qᵀ *ᵥ u.ofLp)) := by
  rw [isAxiallySymmetricMatrixLaw_iff] at hμ ⊢
  have hQ_mem_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_orth : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ_mem_orth
  have hQ_orth' : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ_mem_orth
  intro R hR hRu
  have hRu' : R *ᵥ (Qᵀ *ᵥ u.ofLp) = Qᵀ *ᵥ u.ofLp := hRu
  let R₀ : Matrix (Fin 3) (Fin 3) ℝ := Q * R * Qᵀ
  have hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ hR) (transpose_mem_specialOrthogonalGroup hQ)
  have hR₀u : R₀ *ᵥ u.ofLp = u.ofLp := by
    calc
      R₀ *ᵥ u.ofLp = Q *ᵥ (R *ᵥ (Qᵀ *ᵥ u.ofLp)) := by
        simp only [R₀, ← Matrix.mulVec_mulVec]
      _ = (Q * Qᵀ) *ᵥ u.ofLp := by rw [hRu', Matrix.mulVec_mulVec]
      _ = u.ofLp := by rw [hQ_orth, Matrix.one_mulVec]
  have hmeasQ : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Qᵀ * A * Q :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmeasR : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Rᵀ * A * R :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmeasR₀ : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ R₀ᵀ * A * R₀ :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp :
      ((fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Rᵀ * A * R) ∘ fun A ↦ Qᵀ * A * Q) =
      ((fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Qᵀ * A * Q) ∘ fun A ↦ R₀ᵀ * A * R₀) := by
    funext A
    simp only [Function.comp_apply, R₀, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Rᵀ * (Qᵀ * A * Q) * R
        = Rᵀ * Qᵀ * A * Q * R := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * Q) * Rᵀ * Qᵀ * A * Q * R * (Qᵀ * Q) := by
            rw [hQ_orth', Matrix.one_mul, Matrix.mul_one]
      _ = Qᵀ * (Q * (Rᵀ * Qᵀ) * A * (Q * R * Qᵀ)) * Q := by
            simp only [Matrix.mul_assoc]
  rw [Measure.map_map hmeasR hmeasQ, hcomp, ← Measure.map_map hmeasQ hmeasR₀, hμ R₀ hR₀ hR₀u]

private lemma adjPlaneRotation_one_fixes_e1 (θ : ℝ) :
    adjPlaneRotation (d := 3) ⟨1, by omega⟩ θ *ᵥ (EuclideanSpace.single (0 : Fin 3) 1).ofLp =
      (EuclideanSpace.single (0 : Fin 3) 1).ofLp := by
  ext i
  rw [adjPlaneRotation_def]
  fin_cases i
  · rw [planeRotation_mulVec_of_ne _ _ _ _ _ (by decide) (by decide)]
  · rw [planeRotation_mulVec_left]
    simp
  · rw [planeRotation_mulVec_right]
    simp

private lemma adjPlaneRotation_zero_fixes_e3 (θ : ℝ) :
    adjPlaneRotation (d := 3) ⟨0, by omega⟩ θ *ᵥ (EuclideanSpace.single (2 : Fin 3) 1).ofLp =
      (EuclideanSpace.single (2 : Fin 3) 1).ofLp := by
  ext i
  rw [adjPlaneRotation_def]
  fin_cases i
  · rw [planeRotation_mulVec_left]
    simp
  · rw [planeRotation_mulVec_right]
    simp
  · rw [planeRotation_mulVec_of_ne _ _ _ _ _ (by decide) (by decide)]

/-- Axial symmetry around `e₁` implies `(2, 3)`-planar rotation invariance (`p = 1`). -/
theorem isPlaneRotationInvariant_two_three_of_axial_e1
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    IsPlaneRotationInvariant μ ⟨1, by omega⟩ := by
  rw [isPlaneRotationInvariant_iff]
  intro θ
  exact (isAxiallySymmetricMatrixLaw_iff μ _).mp hμ _
    (adjPlaneRotation_mem_specialOrthogonalGroup ⟨1, by omega⟩ θ)
    (adjPlaneRotation_one_fixes_e1 θ)

/-- Axial symmetry around `e₃` implies `(1, 2)`-planar rotation invariance (`p = 0`). -/
theorem isPlaneRotationInvariant_one_two_of_axial_e3
    {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    IsPlaneRotationInvariant μ ⟨0, by omega⟩ := by
  rw [isPlaneRotationInvariant_iff]
  intro θ
  exact (isAxiallySymmetricMatrixLaw_iff μ _).mp hμ _
    (adjPlaneRotation_mem_specialOrthogonalGroup ⟨0, by omega⟩ θ)
    (adjPlaneRotation_zero_fixes_e3 θ)

end AxialSymmetryCore

/-! ### 2. Canonical-axis and general-axis `SO(3)` frame identities -/

section FrameIdentities

private lemma rpow_neg_one_real {x : ℝ} (hx : 0 ≤ x) : x ^ (-1 : ℝ) = x⁻¹ := by
  rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast, pow_one]

private lemma jacobiMonomial_first_axis_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    jacobiMonomial ![-1, -3, -2] A =
      leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hΓ : (gramMatrix A).PosDef := gramMatrix_posDef hA
  have hs1 : 0 < leadingMinorSqrt (gramMatrix A) 1 (by omega) :=
    leadingMinorSqrt_pos hΓ 1 (by omega)
  have hs2 : 0 < leadingMinorSqrt (gramMatrix A) 2 (by omega) :=
    leadingMinorSqrt_pos hΓ 2 (by omega)
  rw [jacobiMonomial_def, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, jacobiCoeff_def, leadingMinorSqrt_zero, div_one]
  norm_num
  rw [rpow_neg_one_real (div_nonneg hs2.le hs1.le), inv_div,
    sq, mul_inv, ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma jacobiMonomial_third_axis_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    jacobiMonomial ![-2, -1, -3] A =
      (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  have hΓ : (gramMatrix A).PosDef := gramMatrix_posDef hA
  have hs1 : 0 < leadingMinorSqrt (gramMatrix A) 1 (by omega) :=
    leadingMinorSqrt_pos hΓ 1 (by omega)
  rw [jacobiMonomial_def, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, jacobiCoeff_def, leadingMinorSqrt_zero, div_one]
  norm_num
  rw [rpow_neg_one_real hs1.le, sq, mul_inv, div_eq_mul_inv]
  ring

private lemma measurable_first_axis_integrand :
    Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
  have hgram : Measurable (gramMatrix (d := 3)) := by
    rw [show gramMatrix (d := 3) = fun A ↦ Aᵀ * A by funext A; exact gramMatrix_def A]
    fun_prop
  have hm1 : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 1 (by omega) :=
    (measurable_leadingMinorSqrt 1 (by omega)).comp hgram
  have hm2 : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 2 (by omega) :=
    (measurable_leadingMinorSqrt 2 (by omega)).comp hgram
  have hm3 : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 3 le_rfl :=
    (measurable_leadingMinorSqrt 3 le_rfl).comp hgram
  exact (hm1.mul (hm2.pow_const (-2 : ℝ))).mul hm3

private lemma measurable_third_axis_integrand :
    Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
  have hgram : Measurable (gramMatrix (d := 3)) := by
    rw [show gramMatrix (d := 3) = fun A ↦ Aᵀ * A by funext A; exact gramMatrix_def A]
    fun_prop
  have hm1 : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 1 (by omega) :=
    (measurable_leadingMinorSqrt 1 (by omega)).comp hgram
  have hm2 : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      leadingMinorSqrt (gramMatrix A) 2 (by omega) :=
    (measurable_leadingMinorSqrt 2 (by omega)).comp hgram
  exact (hm1.pow_const (-2 : ℝ)).mul hm2

private lemma axial_e1_canonical_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 0 1)) :
    (∫ A, leadingMinorSqrt (gramMatrix A) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) = 1 := by
  let p : Fin (3 - 1) := ⟨1, by omega⟩
  have hp1 : IsPlaneRotationInvariant μ p :=
    isPlaneRotationInvariant_two_three_of_axial_e1 hμ
  let m₀ : Fin 3 → ℝ := ![-1, -2, -3]
  have hswap_eq : m₀ ∘ Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ = ![-1, -3, -2] := by
    ext i
    fin_cases i <;> rfl
  have hcorr0 : jacobiCorrelator μ m₀ = 1 := by
    rw [jacobiCorrelator_def]
    have h1 : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, jacobiMonomial m₀ A = 1 := by
      intro A
      rw [jacobiMonomial_def, Fin.prod_univ_three]
      simp [m₀]
      norm_num
    simp_rw [h1]
    simp
  have hcorr1 : jacobiCorrelator μ ![-1, -3, -2] = 1 := by
    rw [← hswap_eq, jacobiCorrelator_swap_adj hdet hp1 m₀, hcorr0]
  rw [jacobiCorrelator_def] at hcorr1
  have hae : (fun A ↦ jacobiMonomial ![-1, -3, -2] A) =ᵐ[μ]
      fun A ↦ leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl := by
    filter_upwards [hdet] with A hA
    exact jacobiMonomial_first_axis_eq hA
  rw [← integral_congr_ae hae, hcorr1]

private lemma axial_e3_canonical_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    (hμ : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 2 1)) :
    (∫ A, (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix A) 2 (by omega) ∂μ) = 1 := by
  let p : Fin (3 - 1) := ⟨0, by omega⟩
  have hp0 : IsPlaneRotationInvariant μ p :=
    isPlaneRotationInvariant_one_two_of_axial_e3 hμ
  let m₀ : Fin 3 → ℝ := ![-1, -2, -3]
  have hswap_eq : m₀ ∘ Equiv.swap ⟨p.val, by omega⟩ ⟨p.val + 1, by omega⟩ = ![-2, -1, -3] := by
    ext i
    fin_cases i <;> rfl
  have hcorr0 : jacobiCorrelator μ m₀ = 1 := by
    rw [jacobiCorrelator_def]
    have h1 : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, jacobiMonomial m₀ A = 1 := by
      intro A
      rw [jacobiMonomial_def, Fin.prod_univ_three]
      simp [m₀]
      norm_num
    simp_rw [h1]
    simp
  have hcorr1 : jacobiCorrelator μ ![-2, -1, -3] = 1 := by
    rw [← hswap_eq, jacobiCorrelator_swap_adj hdet hp0 m₀, hcorr0]
  rw [jacobiCorrelator_def] at hcorr1
  have hae : (fun A ↦ jacobiMonomial ![-2, -1, -3] A) =ᵐ[μ]
      fun A ↦ (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) := by
    filter_upwards [hdet] with A hA
    exact jacobiMonomial_third_axis_eq hA
  rw [← integral_congr_ae hae, hcorr1]

private lemma map_conj_prob_and_det {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsProbabilityMeasure (Measure.map (fun A ↦ Qᵀ * A * Q) μ) ∧
      ∀ᵐ A ∂(Measure.map (fun A ↦ Qᵀ * A * Q) μ), A.det ≠ 0 := by
  have hmeasQ : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Qᵀ * A * Q :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hQ_det : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  have hprob : IsProbabilityMeasure (Measure.map (fun A ↦ Qᵀ * A * Q) μ) :=
    ⟨by rw [Measure.map_apply hmeasQ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hprob, ?_⟩
  have hmset : MeasurableSet {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).measurableSet.compl
  rw [ae_map_iff hmeasQ.aemeasurable hmset]
  filter_upwards [hdet] with A hA
  simp [Matrix.det_mul, Matrix.det_transpose, hQ_det, hA]

/-- **General-axis first-axis `SO(3)` frame identity (Section 5)**: if `μ` is axially symmetric
around `u` and `Q ∈ SO(3)` aligns the first coordinate axis with `u` (`Q e₁ = u`), then
`⟨s'_1 s'_2^{-2} s'_3⟩ = 1` in the `Q`-rotated coordinate frame. -/
theorem axial_first_axis_frame_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} (hμ : IsAxiallySymmetricMatrixLaw μ u)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQu : Q *ᵥ (EuclideanSpace.single 0 1).ofLp = u.ofLp) :
    (∫ A, leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 3 le_rfl ∂μ) = 1 := by
  obtain ⟨hprob, hdet'⟩ := map_conj_prob_and_det hdet hQ
  have hQ_mem_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_orth' : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ_mem_orth
  have haxis : WithLp.toLp 2 (Qᵀ *ᵥ u.ofLp) = EuclideanSpace.single 0 1 := by
    ext i
    change (Qᵀ *ᵥ u.ofLp) i = (EuclideanSpace.single 0 1).ofLp i
    rw [← hQu, Matrix.mulVec_mulVec, hQ_orth', Matrix.one_mulVec]
  have hμ' : IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ Qᵀ * A * Q) μ)
      (EuclideanSpace.single 0 1) := by
    rw [← haxis]
    exact isAxiallySymmetricMatrixLaw_map_conj hQ hμ
  have hmeasQ : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Qᵀ * A * Q :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hid := axial_e1_canonical_identity hdet' hμ'
  rw [integral_map hmeasQ.aemeasurable measurable_first_axis_integrand.aestronglyMeasurable] at hid
  exact hid

/-- **General-axis third-axis `SO(3)` frame identity (Section 5)**: if `μ` is axially symmetric
around `u` and `Q ∈ SO(3)` aligns the third coordinate axis with `u` (`Q e₃ = u`), then
`⟨s''_1^{-2} s''_2⟩ = 1` in the `Q`-rotated coordinate frame. -/
theorem axial_third_axis_frame_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} (hμ : IsAxiallySymmetricMatrixLaw μ u)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQu : Q *ᵥ (EuclideanSpace.single 2 1).ofLp = u.ofLp) :
    (∫ A, (leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (Qᵀ * A * Q)) 2 (by omega) ∂μ) = 1 := by
  obtain ⟨hprob, hdet'⟩ := map_conj_prob_and_det hdet hQ
  have hQ_mem_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_orth' : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ_mem_orth
  have haxis : WithLp.toLp 2 (Qᵀ *ᵥ u.ofLp) = EuclideanSpace.single 2 1 := by
    ext i
    change (Qᵀ *ᵥ u.ofLp) i = (EuclideanSpace.single 2 1).ofLp i
    rw [← hQu, Matrix.mulVec_mulVec, hQ_orth', Matrix.one_mulVec]
  have hμ' : IsAxiallySymmetricMatrixLaw (Measure.map (fun A ↦ Qᵀ * A * Q) μ)
      (EuclideanSpace.single 2 1) := by
    rw [← haxis]
    exact isAxiallySymmetricMatrixLaw_map_conj hQ hμ
  have hmeasQ : Measurable fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ Qᵀ * A * Q :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hid := axial_e3_canonical_identity hdet' hμ'
  rw [integral_map hmeasQ.aemeasurable measurable_third_axis_integrand.aestronglyMeasurable] at hid
  exact hid

/-- **First continuous one-parameter family of identities (Section 5)**: rotating any `u`-aligned
first-axis frame `Q` by `ψ : ℝ` around `u` yields a one-parameter family of identities. -/
theorem axial_first_axis_family_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} (hμ : IsAxiallySymmetricMatrixLaw μ u)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQu : Q *ᵥ (EuclideanSpace.single 0 1).ofLp = u.ofLp) (ψ : ℝ) :
    let Qψ := Q * adjPlaneRotation (d := 3) ⟨1, by omega⟩ ψ
    (∫ A, leadingMinorSqrt (gramMatrix (Qψᵀ * A * Qψ)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (Qψᵀ * A * Qψ)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (Qψᵀ * A * Qψ)) 3 le_rfl ∂μ) = 1 := by
  intro Qψ
  have hQψ : Qψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hQ (adjPlaneRotation_mem_specialOrthogonalGroup ⟨1, by omega⟩ ψ)
  have hQψu : Qψ *ᵥ (EuclideanSpace.single 0 1).ofLp = u.ofLp := by
    dsimp only [Qψ]
    rw [← Matrix.mulVec_mulVec, adjPlaneRotation_one_fixes_e1 ψ, hQu]
  exact axial_first_axis_frame_identity hdet hμ hQψ hQψu

/-- **Second continuous one-parameter family of identities (Section 5)**: rotating any `u`-aligned
third-axis frame `Q` by `ψ : ℝ` around `u` yields a second one-parameter family of identities. -/
theorem axial_third_axis_family_identity {μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)}
    [IsProbabilityMeasure μ] (hdet : ∀ᵐ A ∂μ, A.det ≠ 0)
    {u : EuclideanSpace ℝ (Fin 3)} (hμ : IsAxiallySymmetricMatrixLaw μ u)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hQu : Q *ᵥ (EuclideanSpace.single 2 1).ofLp = u.ofLp) (ψ : ℝ) :
    let Qψ := Q * adjPlaneRotation (d := 3) ⟨0, by omega⟩ ψ
    (∫ A, (leadingMinorSqrt (gramMatrix (Qψᵀ * A * Qψ)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (Qψᵀ * A * Qψ)) 2 (by omega) ∂μ) = 1 := by
  intro Qψ
  have hQψ : Qψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ hQ (adjPlaneRotation_mem_specialOrthogonalGroup ⟨0, by omega⟩ ψ)
  have hQψu : Qψ *ᵥ (EuclideanSpace.single 2 1).ofLp = u.ofLp := by
    dsimp only [Qψ]
    rw [← Matrix.mulVec_mulVec, adjPlaneRotation_zero_fixes_e3 ψ, hQu]
  exact axial_third_axis_frame_identity hdet hμ hQψ hQψu

end FrameIdentities

end Papers.arxiv_2409_04131
