module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v2),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04131.AxialSymmetry

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Failure of Canonical Table 1 Identities Under `y`-Axial Symmetry

Explicit counterexample proving the `-` entries in Row 1 of Table 2 and the
remark at L323–L325 in Section 5 of A. S. Il'yn, A. V. Kopyev, V. A. Sirota, and K. P. Zybin,
*Stochastic identities for random isotropic fields* (`arXiv:2409.04131v2`, *Phys. Rev. Fluids* 10,
L022602): when `e₂` (`y`-axis) is the axis of symmetry, neither of the two Table 1 identities in
the standard frame `(e₁, e₂, e₃)` holds in general.

## Main declarations

* `Papers.arxiv_2409_04131.exists_y_axial_symmetric_table1_fails`: constructs the uniform
  `SO(2)_y`-orbit law of `diag(1, 2, 2)` and proves that both `⟨s_1 s_2^{-2} s_3⟩ ≠ 1` and
  `⟨s_1^{-2} s_2⟩ ≠ 1` hold simultaneously.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v2`, Section 5):
  - L323–L325 & Table 2 Row 1 `y`-column (`-` entries, L358–L359) ->
    `exists_y_axial_symmetric_table1_fails`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### Failure of both Table 1 identities under `y`-axial symmetry -/

section YAxisCounterexample

private lemma sqrt_rpow_neg_two_y {x : ℝ} (hx : 0 < x) : (Real.sqrt x) ^ (-2 : ℝ) = x⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Real.sqrt_nonneg x),
    Real.rpow_natCast, Real.sq_sqrt hx.le]

private lemma leadingMinorSqrt_one_three_y (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt Γ 1 (by omega) = Real.sqrt (Γ 0 0) := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_one,
    Matrix.leadingPrincipalSubmatrix_apply]
  rfl

private lemma leadingMinorSqrt_two_three_y (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    leadingMinorSqrt Γ 2 (by omega) = Real.sqrt (Γ 0 0 * Γ 1 1 - Γ 0 1 * Γ 1 0) := by
  rw [leadingMinorSqrt_def, Matrix.leadingPrincipalMinor_def, Matrix.det_fin_two,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply,
    Matrix.leadingPrincipalSubmatrix_apply, Matrix.leadingPrincipalSubmatrix_apply]
  rfl

private lemma measurable_first_axis_integrand_y :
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

private lemma measurable_third_axis_integrand_y :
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

private noncomputable def yRot3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  planeRotation 0 2 (by decide) θ

private def diagWitnessA0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 2]

private noncomputable def yOrbitSample (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (yRot3 θ)ᵀ * diagWitnessA0 * yRot3 θ

private lemma yRot3_add (θ₁ θ₂ : ℝ) : yRot3 (θ₁ + θ₂) = yRot3 θ₁ * yRot3 θ₂ :=
  planeRotation_add 0 2 (by decide) θ₁ θ₂

private lemma yRot3_two_pi : yRot3 (2 * Real.pi) = 1 := by
  ext i j
  rw [yRot3, planeRotation_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma yRot3_add_two_pi (θ : ℝ) : yRot3 (θ + 2 * Real.pi) = yRot3 θ := by
  rw [yRot3_add, yRot3_two_pi, Matrix.mul_one]

private lemma yRot3_sub_two_pi (θ : ℝ) : yRot3 (θ - 2 * Real.pi) = yRot3 θ := by
  have h := yRot3_add_two_pi (θ - 2 * Real.pi)
  have hsub : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
  rw [hsub] at h
  exact h.symm

private lemma yOrbitSample_add_two_pi (θ : ℝ) :
    yOrbitSample (θ + 2 * Real.pi) = yOrbitSample θ := by
  simp [yOrbitSample, yRot3_add_two_pi]

private lemma yOrbitSample_sub_two_pi (θ : ℝ) :
    yOrbitSample (θ - 2 * Real.pi) = yOrbitSample θ := by
  simp [yOrbitSample, yRot3_sub_two_pi]

private lemma yOrbitSample_add_int_two_pi (n : ℤ) (θ : ℝ) :
    yOrbitSample (θ + n * (2 * Real.pi)) = yOrbitSample θ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show θ + ((k : ℝ) + 1) * (2 * Real.pi) = (θ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by
      ring, yOrbitSample_add_two_pi, ih]
  | pred k ih =>
    push_cast at ih ⊢
    rw [show θ + (-(k : ℝ) - 1) * (2 * Real.pi) = (θ + (-(k : ℝ)) * (2 * Real.pi)) - 2 * Real.pi by
      ring, yOrbitSample_sub_two_pi, ih]

private lemma exists_angle_of_sq_add_sq_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
  let z : ℂ := ⟨c, s⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    linarith
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hnorm, div_one]
  · rw [Complex.sin_arg, hnorm, div_one]

private lemma so3_fixes_e2_eq_yRot3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hfix : R *ᵥ (EuclideanSpace.single 1 1).ofLp = (EuclideanSpace.single 1 1).ofLp) :
    ∃ φ : ℝ, R = yRot3 φ := by
  have hR_mem_orth : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hR_orth : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR_mem_orth
  have hR_det : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have hcol1 : ∀ i : Fin 3, R i 1 = (EuclideanSpace.single 1 1).ofLp i := by
    intro i
    have hi := congrFun hfix i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  have h01 : R 0 1 = 0 := by simpa using hcol1 0
  have h11 : R 1 1 = 1 := by simpa using hcol1 1
  have h21 : R 2 1 = 0 := by simpa using hcol1 2
  have h10 : R 1 0 = 0 := by
    have h := congrFun (congrFun hR_orth 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h01, h11, h21] using h
  have h12 : R 1 2 = 0 := by
    have h := congrFun (congrFun hR_orth 1) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h01, h11, h21] using h
  have h00_20 : R 0 0 ^ 2 + R 2 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hR_orth 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, h10] at h
    linarith [sq (R 0 0), sq (R 2 0)]
  have horth02 : R 0 0 * R 0 2 + R 2 0 * R 2 2 = 0 := by
    have h := congrFun (congrFun hR_orth 0) 2
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h10, h12] using h
  have hdet_eq : R 0 0 * R 2 2 - R 0 2 * R 2 0 = 1 := by
    rw [Matrix.det_fin_three] at hR_det
    simp [h01, h10, h11, h12, h21] at hR_det
    linarith
  obtain ⟨φ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_one h00_20
  have h02 : R 0 2 = -Real.sin φ := by
    rw [← hcos, ← hsin] at horth02 hdet_eq
    linear_combination Real.cos φ * horth02 - Real.sin φ * hdet_eq -
      R 0 2 * Real.sin_sq_add_cos_sq φ
  have h22 : R 2 2 = Real.cos φ := by
    rw [← hcos, ← hsin] at horth02 hdet_eq
    linear_combination Real.sin φ * horth02 + Real.cos φ * hdet_eq -
      R 2 2 * Real.sin_sq_add_cos_sq φ
  refine ⟨φ, ?_⟩
  ext i j
  rw [yRot3, planeRotation_apply]
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h01, h10, h11, h12, h21, h02, h22]

private lemma yOrbitSample_shift_measure_eq (φ : ℝ) :
    Measure.map (fun θ ↦ yOrbitSample (θ + φ)) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) =
      Measure.map yOrbitSample (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let n : ℤ := ⌊φ / (2 * Real.pi)⌋
  let ψ : ℝ := φ - n * (2 * Real.pi)
  have hψ_nonneg : 0 ≤ ψ := by
    dsimp only [ψ, n]
    have hle := Int.floor_le (φ / (2 * Real.pi))
    have := (le_div_iff₀ h2pi).mp hle
    linarith
  have hψ_lt : ψ < 2 * Real.pi := by
    dsimp only [ψ, n]
    have hlt := Int.lt_floor_add_one (φ / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi).mp hlt
    linarith
  have hfn_eq : (fun θ ↦ yOrbitSample (θ + φ)) = (fun θ ↦ yOrbitSample (θ + ψ)) := by
    funext θ
    have heq : θ + φ = (θ + ψ) + n * (2 * Real.pi) := by dsimp only [ψ]; ring
    rw [heq, yOrbitSample_add_int_two_pi]
  rw [hfn_eq]
  have hcont_orb : Continuous yOrbitSample := by
    have h1 : Continuous yRot3 := continuous_planeRotation 0 2 (by decide)
    exact (h1.matrix_transpose.mul continuous_const).mul h1
  have hmeas_orb : Measurable yOrbitSample := hcont_orb.measurable
  let I : Set ℝ := Set.Ioc 0 (2 * Real.pi)
  let I₁ : Set ℝ := Set.Ioc 0 (2 * Real.pi - ψ)
  let I₂ : Set ℝ := Set.Ioc (2 * Real.pi - ψ) (2 * Real.pi)
  let J₁ : Set ℝ := Set.Ioc ψ (2 * Real.pi)
  let J₂ : Set ℝ := Set.Ioc 0 ψ
  have hI_split : I = I₁ ∪ I₂ := by
    ext x
    simp only [I, I₁, I₂, Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hx0, hx2⟩
      by_cases hle : x ≤ 2 * Real.pi - ψ
      · exact Or.inl ⟨hx0, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, hx2⟩
    · rintro (⟨hx0, hle⟩ | ⟨hgt, hx2⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx2⟩
  have hI_disj : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [I₁, I₂, Set.mem_Ioc] at hx1 hx2
    linarith
  have hJ_split : I = J₂ ∪ J₁ := by
    ext x
    simp only [I, J₁, J₂, Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hx0, hx2⟩
      by_cases hle : x ≤ ψ
      · exact Or.inl ⟨hx0, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, hx2⟩
    · rintro (⟨hx0, hle⟩ | ⟨hgt, hx2⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx2⟩
  have hJ_disj : Disjoint J₂ J₁ := by
    rw [Set.disjoint_left]
    intro x hx2 hx1
    simp only [J₁, J₂, Set.mem_Ioc] at hx1 hx2
    linarith
  have hmp1 : MeasurePreserving (fun θ : ℝ ↦ θ + ψ) (volume.restrict I₁) (volume.restrict J₁) := by
    have hpre : (fun θ : ℝ ↦ θ + ψ) ⁻¹' J₁ = I₁ := by
      ext x
      simp only [Set.mem_preimage, J₁, I₁, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume ψ).restrict_preimage measurableSet_Ioc
  have hmp2 : MeasurePreserving (fun θ : ℝ ↦ θ + (ψ - 2 * Real.pi))
      (volume.restrict I₂) (volume.restrict J₂) := by
    have hpre : (fun θ : ℝ ↦ θ + (ψ - 2 * Real.pi)) ⁻¹' J₂ = I₂ := by
      ext x
      simp only [Set.mem_preimage, J₂, I₂, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume (ψ - 2 * Real.pi)).restrict_preimage measurableSet_Ioc
  have hmap1 : Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I₁) =
      Measure.map yOrbitSample (volume.restrict J₁) := by
    rw [show (fun θ ↦ yOrbitSample (θ + ψ)) = yOrbitSample ∘ (fun θ ↦ θ + ψ) from rfl,
      ← Measure.map_map hmeas_orb (measurable_add_const ψ), hmp1.map_eq]
  have hmap2 : Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I₂) =
      Measure.map yOrbitSample (volume.restrict J₂) := by
    have heq2 : (fun θ ↦ yOrbitSample (θ + ψ)) =
        yOrbitSample ∘ (fun θ ↦ θ + (ψ - 2 * Real.pi)) := by
      funext θ
      simp only [Function.comp_apply]
      have harg : θ + ψ = (θ + (ψ - 2 * Real.pi)) + 2 * Real.pi := by ring
      rw [harg, yOrbitSample_add_two_pi]
    rw [heq2, ← Measure.map_map hmeas_orb (measurable_add_const _), hmp2.map_eq]
  have hmeas_shift : Measurable fun θ ↦ yOrbitSample (θ + ψ) :=
    hmeas_orb.comp (measurable_add_const ψ)
  calc
    Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I)
      = Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I₁ + volume.restrict I₂) := by
          rw [hI_split, Measure.restrict_union hI_disj measurableSet_Ioc]
    _ = Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I₁) +
          Measure.map (fun θ ↦ yOrbitSample (θ + ψ)) (volume.restrict I₂) :=
          Measure.map_add _ _ hmeas_shift
    _ = Measure.map yOrbitSample (volume.restrict J₂) +
          Measure.map yOrbitSample (volume.restrict J₁) := by
          rw [hmap1, hmap2, add_comm]
    _ = Measure.map yOrbitSample (volume.restrict J₂ + volume.restrict J₁) :=
          (Measure.map_add _ _ hmeas_orb).symm
    _ = Measure.map yOrbitSample (volume.restrict I) := by
          rw [← Measure.restrict_union hJ_disj measurableSet_Ioc, ← hJ_split]

private lemma yOrbitSample_gram_entries (θ : ℝ) :
    gramMatrix (yOrbitSample θ) 0 0 = 1 + 3 * Real.sin θ ^ 2 ∧
      gramMatrix (yOrbitSample θ) 0 1 = 0 ∧
      gramMatrix (yOrbitSample θ) 1 0 = 0 ∧
      gramMatrix (yOrbitSample θ) 1 1 = 4 ∧
      (yOrbitSample θ).det = 4 := by
  have horth := planeRotation_mem_orthogonalGroup (d := 3) 0 2 (by decide) θ
  have hgram : gramMatrix (yOrbitSample θ) = (yRot3 θ)ᵀ * gramMatrix diagWitnessA0 * yRot3 θ :=
    gramMatrix_conj_orthogonal horth diagWitnessA0
  have hd : (yOrbitSample θ).det = 4 := by
    simp [yOrbitSample, yRot3, diagWitnessA0, Matrix.det_mul, planeRotation_det,
      Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hd⟩
  · rw [hgram]
    simp [yRot3, planeRotation_apply, gramMatrix_def, diagWitnessA0, Matrix.mul_apply,
      Fin.sum_univ_three]
    have hcs := Real.sin_sq_add_cos_sq θ
    linear_combination hcs
  · rw [hgram]
    simp [yRot3, planeRotation_apply, gramMatrix_def, diagWitnessA0, Matrix.mul_apply,
      Fin.sum_univ_three]
  · rw [hgram]
    simp [yRot3, planeRotation_apply, gramMatrix_def, diagWitnessA0, Matrix.mul_apply,
      Fin.sum_univ_three]
  · rw [hgram]
    simp [yRot3, planeRotation_apply, gramMatrix_def, diagWitnessA0, Matrix.mul_apply]
    norm_num

private noncomputable def yWitnessProfile (θ : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2)

private lemma yOrbitSample_integrands_eq_profile (θ : ℝ) :
    leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 1 (by omega) *
      (leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 2 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 3 le_rfl = yWitnessProfile θ ∧
    (leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 1 (by omega)) ^ (-2 : ℝ) *
      leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 2 (by omega) = 2 * yWitnessProfile θ := by
  obtain ⟨h00, h01, h10, h11, hdet⟩ := yOrbitSample_gram_entries θ
  have hpos_q : 0 < 1 + 3 * Real.sin θ ^ 2 := by positivity
  have hs1 : leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 1 (by omega) =
      Real.sqrt (1 + 3 * Real.sin θ ^ 2) := by
    rw [leadingMinorSqrt_one_three_y, h00]
  have hs2 : leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 2 (by omega) =
      2 * Real.sqrt (1 + 3 * Real.sin θ ^ 2) := by
    rw [leadingMinorSqrt_two_three_y, h00, h01, h10, h11]
    have heq : (1 + 3 * Real.sin θ ^ 2) * 4 - 0 * 0 = 2 ^ 2 * (1 + 3 * Real.sin θ ^ 2) := by
      ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs3 : leadingMinorSqrt (gramMatrix (yOrbitSample θ)) 3 le_rfl = 4 := by
    rw [leadingMinorSqrt_self_gramMatrix, hdet]
    norm_num
  have hs2_sq : (2 * Real.sqrt (1 + 3 * Real.sin θ ^ 2)) ^ (-2 : ℝ) =
      (4 * (1 + 3 * Real.sin θ ^ 2))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, mul_pow, Real.sq_sqrt hpos_q.le]
    ring
  have hsqrt_ne : Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_q).ne'
  refine ⟨?_, ?_⟩
  · rw [hs1, hs2, hs3, hs2_sq, yWitnessProfile]
    have hsq : Real.sqrt (1 + 3 * Real.sin θ ^ 2) ^ 2 = 1 + 3 * Real.sin θ ^ 2 :=
      Real.sq_sqrt hpos_q.le
    field_simp [hsqrt_ne]
    exact hsq
  · rw [hs1, hs2, sqrt_rpow_neg_two_y hpos_q, yWitnessProfile]
    have hsq : Real.sqrt (1 + 3 * Real.sin θ ^ 2) ^ 2 = 1 + 3 * Real.sin θ ^ 2 :=
      Real.sq_sqrt hpos_q.le
    field_simp [hsqrt_ne]
    exact hsq

private lemma yWitnessProfile_le_one (θ : ℝ) : yWitnessProfile θ ≤ 1 := by
  change 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≤ 1
  have hge : 1 ≤ Real.sqrt (1 + 3 * Real.sin θ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (Real.sin θ)]
  exact div_le_self (by norm_num) hge

private lemma half_le_yWitnessProfile (θ : ℝ) : (1 / 2 : ℝ) ≤ yWitnessProfile θ := by
  change 1 / 2 ≤ 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2)
  have hle : Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.sin_sq_le_one θ]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hle

private lemma yWitnessProfile_le_four_fifths_of_sin_sq_ge_quarter {θ : ℝ}
    (hsin : (1 / 4 : ℝ) ≤ Real.sin θ ^ 2) : yWitnessProfile θ ≤ 4 / 5 := by
  change 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≤ 4 / 5
  have hge : (5 / 4 : ℝ) ≤ Real.sqrt (1 + 3 * Real.sin θ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  calc
    1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≤ 1 / (5 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
    _ = 4 / 5 := by norm_num

private lemma five_eighths_le_yWitnessProfile_of_sin_sq_le_quarter {θ : ℝ}
    (hsin : Real.sin θ ^ 2 ≤ 1 / 4) : (5 / 8 : ℝ) ≤ yWitnessProfile θ := by
  change 5 / 8 ≤ 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2)
  have hle : Real.sqrt (1 + 3 * Real.sin θ ^ 2) ≤ 8 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  calc
    (5 / 8 : ℝ) = 1 / (8 / 5) := by norm_num
    _ ≤ 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hle

private lemma sin_sq_ge_quarter_on_I1 {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (Real.pi / 6) (5 * Real.pi / 6)) : (1 / 4 : ℝ) ≤ Real.sin θ ^ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.sin θ := by
    by_cases hmid : θ ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.1, Real.pi_pos], hmid⟩ hθ.1.le
    · have hgt : Real.pi / 2 < θ := lt_of_not_ge hmid
      rw [← Real.sin_pi_div_six, ← Real.sin_pi_sub θ]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith⟩ (by linarith [hθ.2])
  nlinarith

private lemma sin_sq_le_quarter_on_J1 {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 6)) : Real.sin θ ^ 2 ≤ 1 / 4 := by
  have hnonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
  have hle : Real.sin θ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
  nlinarith

private lemma continuous_yWitnessProfile : Continuous yWitnessProfile := by
  change Continuous fun θ ↦ 1 / Real.sqrt (1 + 3 * Real.sin θ ^ 2)
  refine Continuous.div continuous_const ?_ (fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  fun_prop

private lemma integral_yWitnessProfile_lt_two_pi :
    (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), yWitnessProfile θ) < 2 * Real.pi := by
  have hint_full : IntegrableOn yWitnessProfile (Set.Ioc 0 (2 * Real.pi)) volume :=
    continuous_yWitnessProfile.integrableOn_Ioc
  have hvol_ne_top : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let I₁ : Set ℝ := Set.Ioc (Real.pi / 6) (5 * Real.pi / 6)
  let g : ℝ → ℝ := Set.indicator I₁ (fun _ ↦ (-1 / 5 : ℝ)) + fun _ ↦ (1 : ℝ)
  have hI₁_sub : I₁ ⊆ Set.Ioc 0 (2 * Real.pi) := fun x hx ↦
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have h1 : IntegrableOn (Set.indicator I₁ (fun _ ↦ (-1 / 5 : ℝ)))
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (integrableOn_const hvol_ne_top).indicator measurableSet_Ioc
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_const hvol_ne_top
  have hg_int : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume := h1.add h2
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), yWitnessProfile θ ≤ g θ := by
    intro θ _
    by_cases h1m : θ ∈ I₁
    · have hval : g θ = 4 / 5 := by
        simp only [g, Pi.add_apply, Set.indicator_of_mem h1m]
        norm_num
      rw [hval]
      exact yWitnessProfile_le_four_fifths_of_sin_sq_ge_quarter (sin_sq_ge_quarter_on_I1 h1m)
    · have hval : g θ = 1 := by
        simp only [g, Pi.add_apply, Set.indicator_of_notMem h1m]
        norm_num
      rw [hval]
      exact yWitnessProfile_le_one θ
  have hint_le : (∫ θ in Set.Ioc 0 (2 * Real.pi), yWitnessProfile θ) ≤
      ∫ θ in Set.Ioc 0 (2 * Real.pi), g θ :=
    setIntegral_mono_on hint_full hg_int measurableSet_Ioc hle
  have hint_g : (∫ θ in Set.Ioc 0 (2 * Real.pi), g θ) = 28 * Real.pi / 15 := by
    change (∫ θ in Set.Ioc 0 (2 * Real.pi),
      (Set.indicator I₁ (fun _ ↦ (-1 / 5 : ℝ)) θ + (1 : ℝ))) = 28 * Real.pi / 15
    rw [integral_add h1 h2, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hI₁_sub, setIntegral_const, setIntegral_const]
    simp only [I₁, Measure.real_def, Real.volume_Ioc, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  linarith [Real.pi_pos]

private lemma pi_lt_integral_yWitnessProfile :
    Real.pi < ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), yWitnessProfile θ := by
  have hint_full : IntegrableOn yWitnessProfile (Set.Ioc 0 (2 * Real.pi)) volume :=
    continuous_yWitnessProfile.integrableOn_Ioc
  have hvol_ne_top : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let J₁ : Set ℝ := Set.Ioc 0 (Real.pi / 6)
  let h : ℝ → ℝ := Set.indicator J₁ (fun _ ↦ (1 / 8 : ℝ)) + fun _ ↦ (1 / 2 : ℝ)
  have hJ₁_sub : J₁ ⊆ Set.Ioc 0 (2 * Real.pi) := fun x hx ↦
    ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have h1 : IntegrableOn (Set.indicator J₁ (fun _ ↦ (1 / 8 : ℝ)))
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (integrableOn_const hvol_ne_top).indicator measurableSet_Ioc
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
    integrableOn_const hvol_ne_top
  have hh_int : IntegrableOn h (Set.Ioc 0 (2 * Real.pi)) volume := h1.add h2
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), h θ ≤ yWitnessProfile θ := by
    intro θ _
    by_cases h1m : θ ∈ J₁
    · have hval : h θ = 5 / 8 := by
        simp only [h, Pi.add_apply, Set.indicator_of_mem h1m]
        norm_num
      rw [hval]
      exact five_eighths_le_yWitnessProfile_of_sin_sq_le_quarter (sin_sq_le_quarter_on_J1 h1m)
    · have hval : h θ = 1 / 2 := by
        simp only [h, Pi.add_apply, Set.indicator_of_notMem h1m]
        norm_num
      rw [hval]
      exact half_le_yWitnessProfile θ
  have hint_le : (∫ θ in Set.Ioc 0 (2 * Real.pi), h θ) ≤
      ∫ θ in Set.Ioc 0 (2 * Real.pi), yWitnessProfile θ :=
    setIntegral_mono_on hh_int hint_full measurableSet_Ioc hle
  have hint_h : (∫ θ in Set.Ioc 0 (2 * Real.pi), h θ) = 49 * Real.pi / 48 := by
    change (∫ θ in Set.Ioc 0 (2 * Real.pi),
      (Set.indicator J₁ (fun _ ↦ (1 / 8 : ℝ)) θ + (1 / 2 : ℝ))) = 49 * Real.pi / 48
    rw [integral_add h1 h2, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hJ₁_sub, setIntegral_const, setIntegral_const]
    simp only [J₁, Measure.real_def, Real.volume_Ioc, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  linarith [Real.pi_pos]

/-- **Table 2, Row 1 (`-` entries for `y`-axis symmetry, Section 5)**: there exists a
`y`-axially symmetric probability measure `μ` supported on invertible `3 × 3` matrices for which
both Table 1 identities in the standard `(e₁, e₂, e₃)` frame fail simultaneously (`≠ 1`). -/
theorem exists_y_axial_symmetric_table1_fails :
    ∃ (μ : Measure (Matrix (Fin 3) (Fin 3) ℝ)),
      IsProbabilityMeasure μ ∧
      (∀ᵐ A ∂μ, A.det ≠ 0) ∧
      IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1) ∧
      (∫ A, leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) ≠ 1 ∧
      (∫ A, (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) ∂μ) ≠ 1 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let ν₀ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hν₀_vol : ν₀ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
    simp [ν₀, Real.volume_Ioc]
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹
  let ν : Measure ℝ := c • ν₀
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, hν₀_vol, c]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top
  have hcont_orb : Continuous yOrbitSample := by
    have h1 : Continuous yRot3 := continuous_planeRotation 0 2 (by decide)
    exact (h1.matrix_transpose.mul continuous_const).mul h1
  have hmeas_orb : Measurable yOrbitSample := hcont_orb.measurable
  let μ : Measure (Matrix (Fin 3) (Fin 3) ℝ) := Measure.map yOrbitSample ν
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas_orb MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmset_det : MeasurableSet {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} :=
    (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).measurableSet.compl
  have hμ_det : ∀ᵐ A ∂μ, A.det ≠ 0 := by
    rw [ae_map_iff hmeas_orb.aemeasurable hmset_det]
    refine ae_of_all _ fun θ ↦ ?_
    rw [(yOrbitSample_gram_entries θ).2.2.2.2]
    norm_num
  have hμ_axial : IsAxiallySymmetricMatrixLaw μ (EuclideanSpace.single 1 1) := by
    rw [isAxiallySymmetricMatrixLaw_iff]
    intro R hR hfix
    obtain ⟨φ, rfl⟩ := so3_fixes_e2_eq_yRot3 hR hfix
    let T : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun A ↦ (yRot3 φ)ᵀ * A * yRot3 φ
    have hmeasR : Measurable T :=
      ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have hmeas_shift : Measurable fun θ ↦ yOrbitSample (θ + φ) :=
      hmeas_orb.comp (measurable_add_const φ)
    have hcomp : T ∘ yOrbitSample = fun θ ↦ yOrbitSample (θ + φ) := by
      funext θ
      simp only [Function.comp_apply, T, yOrbitSample, yRot3_add, Matrix.transpose_mul,
        Matrix.mul_assoc]
    ext s hs
    rw [Measure.map_apply hmeasR hs, Measure.map_apply hmeas_orb (hs.preimage hmeasR),
      Measure.map_apply hmeas_orb hs]
    simp only [ν, smul_apply, smul_eq_mul]
    congr 1
    have hshift := congrArg (fun m ↦ m s) (yOrbitSample_shift_measure_eq φ)
    rw [Measure.map_apply hmeas_shift hs, Measure.map_apply hmeas_orb hs] at hshift
    rw [← Set.preimage_comp, hcomp]
    exact hshift
  have htoReal : c.toReal = (2 * Real.pi)⁻¹ := by
    simp [c, ENNReal.toReal_inv, Real.pi_pos.le]
  have hint_eq :
      (∫ A, leadingMinorSqrt (gramMatrix A) 1 (by omega) *
        (leadingMinorSqrt (gramMatrix A) 2 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 3 le_rfl ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), yWitnessProfile θ := by
    rw [integral_map hmeas_orb.aemeasurable measurable_first_axis_integrand_y.aestronglyMeasurable]
    simp_rw [(yOrbitSample_integrands_eq_profile _).1]
    simp [ν, ν₀, integral_smul_measure, htoReal]
  have hint_eq' :
      (∫ A, (leadingMinorSqrt (gramMatrix A) 1 (by omega)) ^ (-2 : ℝ) *
        leadingMinorSqrt (gramMatrix A) 2 (by omega) ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc 0 (2 * Real.pi), 2 * yWitnessProfile θ := by
    rw [integral_map hmeas_orb.aemeasurable measurable_third_axis_integrand_y.aestronglyMeasurable]
    simp_rw [(yOrbitSample_integrands_eq_profile _).2]
    simp [ν, ν₀, integral_smul_measure, htoReal]
  have hlt1 : (2 * Real.pi)⁻¹ * (∫ θ in Set.Ioc 0 (2 * Real.pi), yWitnessProfile θ) < 1 := by
    rw [inv_mul_lt_iff₀ h2pi, mul_one]
    exact integral_yWitnessProfile_lt_two_pi
  have hgt1 : (1 : ℝ) < (2 * Real.pi)⁻¹ *
      (∫ θ in Set.Ioc 0 (2 * Real.pi), 2 * yWitnessProfile θ) := by
    rw [one_lt_inv_mul₀ h2pi, integral_const_mul]
    linarith [pi_lt_integral_yWitnessProfile]
  refine ⟨μ, hμ_prob, hμ_det, hμ_axial, ?_, ?_⟩
  · rw [hint_eq]; exact hlt1.ne
  · rw [hint_eq']; exact hgt1.ne'

end YAxisCounterexample

end Papers.arxiv_2409_04131
