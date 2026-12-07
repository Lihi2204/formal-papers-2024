module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ashok Cutkosky, "Adam with
   model exponential moving average is effective for nonconvex optimization", arXiv:2405.18199
   (v2), https://arxiv.org/abs/2405.18199v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18199.Setting

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L1 Regularized Stationarity and Upper Semicontinuity under Well-Behavedness

This module formalizes the `L₁` norm on `EuclideanSpace ℝ (Fin d)`, the `(λ, ε)`-`L₁`-stationarity
measure (`def:reg_station_coordinate`), the conversion from `L₂` to `L₁` stationarity
(`lem:two_stationary`), and upper semicontinuity / Borel measurability of both `regStationNorm` and
`regStationNormL1` directly under the standing differentiability, well-behavedness, and Lipschitz
assumptions (`assump`) without assuming continuity of the gradient, from Ahn and Cutkosky
(`arXiv:2405.18199v2`), in Lean with standard Lean axioms.

## Main declarations

* `l1Norm`, `l1Norm_def`, `l1Norm_nonneg`, `norm_le_l1Norm`, `l1Norm_le_sqrt_mul_norm`,
  `continuous_l1Norm`: coordinate `L₁` norm on `EuclideanSpace ℝ (Fin d)` and norm equivalences.
* `regStationNormL1`, `IsRegStationaryL1`, `isRegStationaryL1_iff`, `regStationNormL1_nonneg`,
  `regStationNormL1_le_of_mem`, `regStationNormL1_le_l1Norm_gradient`: `(λ, ε)`-`L₁`-stationarity
  measure.
* `regStationNormL1_le_sqrt_mul_regStationNorm`, `isRegStationaryL1_of_isRegStationary`: conversion
  from `(λ / √d, ε / √d)`-stationarity to `(λ, ε)`-`L₁`-stationarity.
* `upperSemicontinuous_regStationNorm_of_wellBehaved`,
  `measurable_regStationNorm_of_wellBehaved`,
  `upperSemicontinuous_regStationNormL1_of_wellBehaved`,
  `measurable_regStationNormL1_of_wellBehaved`: upper semicontinuity and Borel measurability via
  uniform cube mollification using pathwise well-behavedness.

## Source correspondence

From `main_neurips.tex` (`arXiv:2405.18199v2`):

* Section 2, `\label{def:reg_station}`: `upperSemicontinuous_regStationNorm_of_wellBehaved`,
  `measurable_regStationNorm_of_wellBehaved`.
* Section 6.2, `\label{def:reg_station_coordinate}`: `l1Norm`, `regStationNormL1`,
  `IsRegStationaryL1`, `upperSemicontinuous_regStationNormL1_of_wellBehaved`,
  `measurable_regStationNormL1_of_wellBehaved`.
* Section 6.2, `\label{lem:two_stationary}`: `regStationNormL1_le_sqrt_mul_regStationNorm`,
  `isRegStationaryL1_of_isRegStationary`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_18199

/-! ### Coordinate `L₁` Norm on `EuclideanSpace ℝ (Fin d)` -/

section L1Norm

/-- The coordinate `L₁` norm `∑ i : Fin d, |v i|` on `EuclideanSpace ℝ (Fin d)`. -/
def l1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |v i|

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1Norm v = ∑ i : Fin d, |v i| := rfl

/-- `l1Norm 0 = 0`. -/
@[simp, grind =]
theorem l1Norm_zero {d : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [l1Norm_def]

/-- `l1Norm (-v) = l1Norm v`. -/
@[simp, grind =]
theorem l1Norm_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm_def]

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Positive homogeneity of `l1Norm`. -/
theorem l1Norm_smul {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Continuity of `l1Norm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_l1Norm {d : ℕ} : Continuous (l1Norm (d := d)) := by
  unfold l1Norm
  fun_prop

/-- Equivalence with the canonical `PiLp 1` norm `‖WithLp.toLp 1 (WithLp.ofLp v)‖`. -/
theorem l1Norm_eq_piLp_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1Norm v = ‖WithLp.toLp 1 (WithLp.ofLp v)‖ := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]
  simp [l1Norm_def, Real.norm_eq_abs]

/-- Standard inequality `‖v‖ ≤ l1Norm v`. -/
theorem norm_le_l1Norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ≤ l1Norm v := by
  have hsq : ‖v‖ ^ 2 ≤ (l1Norm v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, l1Norm_def]
    have h1 : ∀ i : Fin d, ‖v i‖ ^ 2 = |v i| ^ 2 := fun i ↦ by rw [Real.norm_eq_abs]
    simp_rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg (v i))
  exact nonneg_le_nonneg_of_sq_le_sq (l1Norm_nonneg v) (by simpa [sq] using hsq)

/-- Cauchy--Schwarz bound `l1Norm v ≤ √d * ‖v‖`. -/
theorem l1Norm_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    l1Norm v ≤ Real.sqrt (d : ℝ) * ‖v‖ := by
  have hsq : (l1Norm v) ^ 2 ≤ (Real.sqrt (d : ℝ) * ‖v‖) ^ 2 := by
    rw [l1Norm_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_sq_eq]
    have hnn : (0 : ℝ) ≤ ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin d, ∑ j : Fin d, (|v i| - |v j|) ^ 2 =
        2 * ((d : ℝ) * ∑ i : Fin d, |v i| ^ 2 - (∑ i : Fin d, |v i|) ^ 2) := by
      have hpt : ∀ i j : Fin d, (|v i| - |v j|) ^ 2 = |v i| ^ 2 - 2 * (|v i| * |v j|) + |v j| ^ 2 :=
        fun _ _ ↦ by ring
      have hcross : ∑ i : Fin d, ∑ j : Fin d, 2 * (|v i| * |v j|) =
          2 * (∑ i : Fin d, |v i|) ^ 2 := by
        have h1 : ∀ i : Fin d, ∑ j : Fin d, 2 * (|v i| * |v j|) =
            (2 * |v i|) * ∑ j : Fin d, |v j| := fun i ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcross]
      rw [← Finset.mul_sum]
      ring
    have hnorm : ∑ i : Fin d, ‖v i‖ ^ 2 = ∑ i : Fin d, |v i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    rw [hnorm]
    linarith
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq

end L1Norm

/-! ### `(λ, ε)`-`L₁`-Stationarity and Conversion (`lem:two_stationary`) -/

section L1Stationarity

/-- The `λ`-regularized `L₁`-stationarity measure of `F` at `x`:
`inf_{p ∈ admissibleMeasures F x} (l1Norm (∫ y, ∇ F y ∂p) + λ * ∫ y, ‖y - x‖ ^ 2 ∂p)`. -/
def regStationNormL1 {d : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p ↦ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
    admissibleMeasures F x)

/-- Definitional formula for `regStationNormL1`. -/
theorem regStationNormL1_def {d : ℕ} (lam : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regStationNormL1 lam F x =
      sInf ((fun p ↦ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
        admissibleMeasures F x) := rfl

/-- A point `x` is `(λ, ε)`-`L₁`-stationary for `F` when `regStationNormL1 lam F x ≤ eps`. -/
def IsRegStationaryL1 {d : ℕ} (lam eps : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  regStationNormL1 lam F x ≤ eps

/-- Definitional formula for `IsRegStationaryL1`. -/
theorem isRegStationaryL1_def {d : ℕ} (lam eps : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsRegStationaryL1 lam eps F x = (regStationNormL1 lam F x ≤ eps) := rfl

/-- Logical characterization of `IsRegStationaryL1`. -/
@[simp, grind =]
theorem isRegStationaryL1_iff {d : ℕ} {lam eps : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsRegStationaryL1 lam eps F x ↔ regStationNormL1 lam F x ≤ eps := Iff.rfl

private lemma regStationL1Obj_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (p : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
  add_nonneg (l1Norm_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))

private lemma bddBelow_regStationL1Image {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun p ↦ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x) :=
  ⟨0, forall_mem_image.2 fun p _ ↦ regStationL1Obj_nonneg hlam F x p⟩

/-- Nonnegativity of `regStationNormL1 lam F x` for `0 ≤ lam`. -/
theorem regStationNormL1_nonneg {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regStationNormL1 lam F x := by
  rw [regStationNormL1_def]
  exact Real.sInf_nonneg fun r ⟨p, _, hr⟩ ↦ hr ▸ regStationL1Obj_nonneg hlam F x p

/-- Any admissible measure `p ∈ admissibleMeasures F x` upper-bounds `regStationNormL1 lam F x`
when `0 ≤ lam`. -/
theorem regStationNormL1_le_of_mem {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : p ∈ admissibleMeasures F x) :
    regStationNormL1 lam F x ≤ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
  csInf_le (bddBelow_regStationL1Image hlam F x) (Set.mem_image_of_mem _ hp)

/-- For `0 ≤ lam`, `regStationNormL1 lam F x ≤ l1Norm (gradient F x)`. -/
theorem regStationNormL1_le_l1Norm_gradient {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regStationNormL1 lam F x ≤ l1Norm (gradient F x) := by
  have hle := regStationNormL1_le_of_mem hlam (dirac_mem_admissibleMeasures F x)
  simpa [integral_dirac] using hle

/-- Comparison between `L₁` and `L₂` regularized stationarity norms: for `0 < d` and `0 ≤ lam`,
`regStationNormL1 lam F x ≤ √d * regStationNorm (lam / √d) F x`. -/
theorem regStationNormL1_le_sqrt_mul_regStationNorm {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam : 0 ≤ lam) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regStationNormL1 lam F x ≤
      Real.sqrt (d : ℝ) * regStationNorm (lam / Real.sqrt (d : ℝ)) F x := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  rw [← div_le_iff₀' hsd_pos, regStationNorm_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  rw [div_le_iff₀' hsd_pos]
  calc regStationNormL1 lam F x
      ≤ l1Norm (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
        regStationNormL1_le_of_mem hlam hp
    _ ≤ Real.sqrt (d : ℝ) * ‖∫ y, gradient F y ∂p‖ + lam * ∫ y, ‖y - x‖ ^ 2 ∂p :=
        add_le_add (l1Norm_le_sqrt_mul_norm _) le_rfl
    _ = Real.sqrt (d : ℝ) * (‖∫ y, gradient F y ∂p‖ +
          (lam / Real.sqrt (d : ℝ)) * ∫ y, ‖y - x‖ ^ 2 ∂p) := by
        field_simp [hsd_pos.ne']

/-- **Conversion from `L₂` to `L₁` stationarity**: for `0 < d` and
`0 ≤ lam`, every `(λ / √d, ε / √d)`-stationary point is a `(λ, ε)`-`L₁`-stationary point. -/
theorem isRegStationaryL1_of_isRegStationary {d : ℕ} (hd : 0 < d) {lam eps : ℝ}
    (hlam : 0 ≤ lam) {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hstat : IsRegStationary (lam / Real.sqrt (d : ℝ)) (eps / Real.sqrt (d : ℝ)) F x) :
    IsRegStationaryL1 lam eps F x := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  rw [isRegStationaryL1_iff]
  calc regStationNormL1 lam F x
      ≤ Real.sqrt (d : ℝ) * regStationNorm (lam / Real.sqrt (d : ℝ)) F x :=
        regStationNormL1_le_sqrt_mul_regStationNorm hd hlam F x
    _ ≤ Real.sqrt (d : ℝ) * (eps / Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (isRegStationary_iff.1 hstat) hsd_pos.le
    _ = eps := mul_div_cancel₀ eps hsd_pos.ne'

end L1Stationarity

/-! ### Cube-Convolution Upper Semicontinuity under Well-Behavedness -/

section WellBehavedMeasurability

private def unifUnitInterval : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_unifUnitInterval :
    IsProbabilityMeasure unifUnitInterval := by
  refine ⟨?_⟩
  simp only [unifUnitInterval, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  norm_num [ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_id_unifUnitInterval : ∫ t : ℝ, t ∂unifUnitInterval = 0 := by
  rw [unifUnitInterval, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have h0 : ∫ t in Set.Icc (-1 : ℝ) 1, t = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp [integral_id]
  simp [h0]

private def cubeProbMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ unifUnitInterval).map (WithLp.equiv 2 (Fin d → ℝ)).symm

private lemma isProbabilityMeasure_cubeProbMeasure (d : ℕ) :
    IsProbabilityMeasure (cubeProbMeasure d) := by
  have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
  exact (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable).2 inferInstance

private lemma ae_mem_unitCube_pi (d : ℕ) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin d ↦ unifUnitInterval), ∀ i : Fin d, v i ∈ Set.Icc (-1 : ℝ) 1 := by
  have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
  have hcoord : ∀ i : Fin d,
      ∀ᵐ v ∂(Measure.pi fun _ : Fin d ↦ unifUnitInterval), v i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    have hcomp :
        (Measure.pi fun _ : Fin d ↦ unifUnitInterval) {v | v i ∉ Set.Icc (-1 : ℝ) 1} = 0 := by
      have hset : {v : Fin d → ℝ | v i ∉ Set.Icc (-1 : ℝ) 1} =
          Set.univ.pi (Function.update (fun _ ↦ Set.univ) i (Set.Icc (-1 : ℝ) 1)ᶜ) := by
        ext v
        simp [Set.mem_pi, Function.update_apply]
      rw [hset, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [Function.update_self, unifUnitInterval,
        Measure.restrict_apply measurableSet_Icc.compl]
    exact (ae_iff.2 hcomp)
  exact ae_all_iff.2 hcoord

private lemma ae_norm_le_cubeProbMeasure (d : ℕ) :
    ∀ᵐ z ∂(cubeProbMeasure d), ‖z‖ ≤ Real.sqrt (d : ℝ) := by
  have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
  have hmeas : AEMeasurable (WithLp.equiv 2 (Fin d → ℝ)).symm
      (Measure.pi fun _ : Fin d ↦ unifUnitInterval) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable
  rw [cubeProbMeasure, ae_map_iff hmeas
    (isClosed_le continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_mem_unitCube_pi d] with v hv
  have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm v‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have ⟨hlo, hhi⟩ := hv i
          nlinarith
      _ = (d : ℝ) := by simp
  have hle : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm v‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := by
    rwa [Real.sq_sqrt (Nat.cast_nonneg d)]
  exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by simpa [sq] using hle)

private lemma integrable_norm_sq_cubeProbMeasure (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (cubeProbMeasure d) := by
  have _ := isProbabilityMeasure_cubeProbMeasure d
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (d : ℝ) ?_
  filter_upwards [ae_norm_le_cubeProbMeasure d] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc ‖z‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    _ = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)

private lemma integral_id_cubeProbMeasure (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), z ∂(cubeProbMeasure d) = 0 := by
  have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
  have _ := isProbabilityMeasure_cubeProbMeasure d
  have hid : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) (cubeProbMeasure d) := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (Real.sqrt (d : ℝ)) ?_
    exact ae_norm_le_cubeProbMeasure d
  ext i
  have heval : (∫ z : EuclideanSpace ℝ (Fin d), z ∂(cubeProbMeasure d)) i =
      ∫ z : EuclideanSpace ℝ (Fin d), z i ∂(cubeProbMeasure d) := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ i
    have h1 := (innerSL ℝ e).integral_comp_comm hid
    have h2 : ∀ z : EuclideanSpace ℝ (Fin d), innerSL ℝ e z = z i := fun z ↦ by
      rw [innerSL_apply_apply]
      exact EuclideanSpace.basisFun_inner (Fin d) ℝ z i
    simpa [h2] using h1.symm
  rw [heval, PiLp.zero_apply]
  have hmeas : AEMeasurable (WithLp.equiv 2 (Fin d → ℝ)).symm
      (Measure.pi fun _ : Fin d ↦ unifUnitInterval) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable
  have hmeas_eval : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      ((Measure.pi fun _ : Fin d ↦ unifUnitInterval).map (WithLp.equiv 2 (Fin d → ℝ)).symm) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable
  rw [cubeProbMeasure, integral_map hmeas hmeas_eval]
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ unifUnitInterval) i
    simp only [WithLp.equiv_symm_apply, WithLp.ofLp_toLp]
    have hcomp : ∫ v : Fin (m + 1) → ℝ, v i ∂(Measure.pi fun _ : Fin (m + 1) ↦ unifUnitInterval) =
        ∫ p : ℝ × (Fin m → ℝ), p.1
          ∂(unifUnitInterval.prod (Measure.pi fun _ : Fin m ↦ unifUnitInterval)) := by
      rw [← hmp.integral_comp']
      rfl
    have hint_id : Integrable (fun t : ℝ ↦ t) unifUnitInterval := by
      refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
      have hcomp0 : unifUnitInterval (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
        simp [unifUnitInterval, Measure.restrict_apply measurableSet_Icc.compl]
      filter_upwards [ae_iff.2 hcomp0] with t ht
      rw [Real.norm_eq_abs, abs_le]
      exact ht
    rw [hcomp, integral_prod _ (hint_id.comp_fst _)]
    simp [integral_id_unifUnitInterval]

private lemma lipschitz_bound_of_wellBehaved {d : ℕ} {G : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) (a b : EuclideanSpace ℝ (Fin d)) :
    |F b - F a| ≤ G * ‖b - a‖ := by
  rw [hwb a b, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ ⟪gradient F (a + t • (b - a)), b - a⟫) (C := G * ‖b - a‖) fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _))
  simpa using h

private def gradCubeAvg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, gradient F (u + ε • z) ∂(cubeProbMeasure d)

private lemma norm_gradCubeAvg_le {d : ℕ} {G : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F) (hG : ∀ y, ‖gradient F y‖ ≤ G) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖gradCubeAvg F ε u‖ ≤ G := by
  have _ := isProbabilityMeasure_cubeProbMeasure d
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient F (u + ε • z)) :=
    (measurable_gradient_of_differentiable hF).comp
      (measurable_const.add (measurable_id.const_smul ε))
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient F (u + ε • z))
      (cubeProbMeasure d) :=
    Integrable.of_bound hmeas.aestronglyMeasurable G (Eventually.of_forall fun z ↦ hG _)
  calc ‖gradCubeAvg F ε u‖
      ≤ ∫ z, ‖gradient F (u + ε • z)‖ ∂(cubeProbMeasure d) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, G ∂(cubeProbMeasure d) :=
        integral_mono hint.norm (integrable_const G) fun z ↦ hG _
    _ = G := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma withLp_insertNth_sub {m : ℕ} (i : Fin (m + 1)) (v : Fin m → ℝ) :
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v) -
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v) =
      (2 : ℝ) • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i := by
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, WithLp.equiv_symm_apply]
  by_cases hji : j = i
  · subst hji; simp [Fin.insertNth_apply_same]; ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, hji]

private lemma withLp_insertNth_line {m : ℕ} (i : Fin (m + 1)) (v : Fin m → ℝ) (t : ℝ) :
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v) +
      t • ((2 : ℝ) • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (2 * t - 1) v) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.single, WithLp.equiv_symm_apply]
  by_cases hji : j = i
  · subst hji; simp [Fin.insertNth_apply_same]; ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [Fin.insertNth_apply_succAbove, hji]

private lemma norm_diffQuot_le_of_wellBehaved {m : ℕ} {G : ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) {ε : ℝ} (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) (v : Fin m → ℝ) :
    ‖(F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v)) -
      F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v))) /
      (2 * ε)‖ ≤ G := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)]
  have hlip := lipschitz_bound_of_wellBehaved hwb hG
    (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v))
    (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v))
  have hdiff_vec :
      (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v)) -
        (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v)) =
        (2 * ε) • EuclideanSpace.basisFun (Fin (m + 1)) ℝ i := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, withLp_insertNth_sub, smul_smul, mul_comm ε 2]
  have hdiff : ‖(u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) 1 v)) -
      (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) (-1) v))‖ = 2 * ε := by
    rw [hdiff_vec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε),
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.norm_eq_one i, mul_one]
  rw [hdiff] at hlip
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).2 hlip

private lemma continuous_insertNth_const {m : ℕ} (i : Fin (m + 1)) (c : ℝ) :
    Continuous (fun v : Fin m → ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) c v) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa [Fin.insertNth_apply_same] using continuous_const
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa [Fin.insertNth_apply_succAbove] using continuous_apply k

private lemma continuous_diffQuot_snd {m : ℕ} {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : Continuous F) (ε : ℝ) (u : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    Continuous (fun v : Fin m → ℝ ↦
      (F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) 1 v)) -
        F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) (-1) v))) / (2 * ε)) := by
  have h1 : Continuous (fun v : Fin m → ℝ ↦
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_insertNth_const i 1)
  have h2 : Continuous (fun v : Fin m → ℝ ↦
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_insertNth_const i (-1))
  exact ((hF.comp (continuous_const.add (h1.const_smul ε))).sub
    (hF.comp (continuous_const.add (h2.const_smul ε)))).div_const (2 * ε)

private lemma gradCubeAvg_apply_eq_diffQuot {m : ℕ} {G : ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) {ε : ℝ} (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    gradCubeAvg F ε u i =
      ∫ v : Fin m → ℝ,
        (F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth 1 v)) -
          F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (-1) v))) / (2 * ε)
        ∂(Measure.pi fun _ : Fin m ↦ unifUnitInterval) := by
  have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
  have _ := isProbabilityMeasure_cubeProbMeasure (m + 1)
  have hmeas_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ gradient F (u + ε • z))
      (cubeProbMeasure (m + 1)) :=
    Integrable.of_bound
      ((hmeas_grad.comp (measurable_const.add (measurable_id.const_smul ε))).aestronglyMeasurable) G
      (Eventually.of_forall fun z ↦ hG _)
  have heval : gradCubeAvg F ε u i =
      ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
        gradient F (u + ε • z) i ∂(cubeProbMeasure (m + 1)) := by
    let e := EuclideanSpace.basisFun (Fin (m + 1)) ℝ i
    have h1 := (innerSL ℝ e).integral_comp_comm hint
    have h2 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), innerSL ℝ e z = z i := fun z ↦ by
      rw [innerSL_apply_apply]
      exact EuclideanSpace.basisFun_inner (Fin (m + 1)) ℝ z i
    simpa [gradCubeAvg, h2] using h1.symm
  rw [heval]
  have hmeas_toLp : Measurable (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable
  have hmeas_coord : Measurable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      gradient F (u + ε • z) i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
      (hmeas_grad.comp (measurable_const.add (measurable_id.const_smul ε)))
  rw [cubeProbMeasure, integral_map hmeas_toLp.aemeasurable hmeas_coord.aestronglyMeasurable]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ unifUnitInterval) i
  have hcomp :
      ∫ w : Fin (m + 1) → ℝ, gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm w) i
        ∂(Measure.pi fun _ : Fin (m + 1) ↦ unifUnitInterval) =
      ∫ p : ℝ × (Fin m → ℝ),
        gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) i
        ∂(unifUnitInterval.prod (Measure.pi fun _ : Fin m ↦ unifUnitInterval)) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [MeasurableEquiv.piFinSuccAbove_apply]
  rw [hcomp]
  have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) i)
      (unifUnitInterval.prod (Measure.pi fun _ : Fin m ↦ unifUnitInterval)) := by
    have hmeas_p : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) i) :=
      hmeas_coord.comp (hmeas_toLp.comp (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ℝ) i).symm.measurable)
    refine Integrable.of_bound hmeas_p.aestronglyMeasurable G (Eventually.of_forall fun p ↦ ?_)
    have hle : |gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2)) i| ≤
        ‖gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) p.1 p.2))) i
    exact hle.trans (hG _)
  rw [integral_prod_symm _ hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.basisFun (Fin (m + 1)) ℝ i
  let a : EuclideanSpace ℝ (Fin (m + 1)) :=
    u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v)
  let b : EuclideanSpace ℝ (Fin (m + 1)) :=
    u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v)
  have hba : b - a = (2 * ε) • e := by
    dsimp only [b, a, e]
    rw [add_sub_add_left_eq_sub, ← smul_sub, withLp_insertNth_sub, smul_smul, mul_comm ε 2]
  have hpt : ∀ t : ℝ, a + t • (b - a) =
      u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) (2 * t - 1) v) := by
    intro t
    rw [hba]
    dsimp only [a, e]
    rw [add_assoc, ← withLp_insertNth_line i v t, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    rw [show t * (2 * ε) = ε * t * 2 by ring]
  have hftc := hwb a b
  have hinner : ∀ t : ℝ, ⟪gradient F (a + t • (b - a)), b - a⟫ =
      (2 * ε) * gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) (2 * t - 1) v)) i := fun t ↦ by
    rw [hpt t, hba, real_inner_smul_right, real_inner_comm, EuclideanSpace.basisFun_inner]
  simp_rw [hinner] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  have hsub : ∫ t in (0 : ℝ)..1,
      gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) (2 * t - 1) v)) i =
      (2 : ℝ)⁻¹ * ∫ s in (-1 : ℝ)..1,
        gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
          (i.insertNth (α := fun _ ↦ ℝ) s v)) i := by
    have hch := intervalIntegral.integral_comp_mul_sub
      (f := fun s : ℝ ↦ gradient F (u + ε • (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
        (i.insertNth (α := fun _ ↦ ℝ) s v)) i) (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ))
      (d := (1 : ℝ)) (by norm_num)
    simpa [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num] using hch
  rw [hsub] at hftc
  rw [unifUnitInterval, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have h2ε : 2 * ε ≠ 0 := by positivity
  field_simp [h2ε]
  linarith

private lemma continuous_gradCubeAvg {d : ℕ} {G : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gradCubeAvg F ε) := by
  cases d with
  | zero => exact continuous_of_discreteTopology
  | succ m =>
    have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
    have hcoord : ∀ i : Fin (m + 1), Continuous (fun u ↦ gradCubeAvg F ε u i) := by
      intro i
      simp_rw [gradCubeAvg_apply_eq_diffQuot hF hwb hG hε _ i]
      refine continuous_of_dominated (bound := fun _ ↦ G) ?_ ?_ (integrable_const G) ?_
      · intro u
        exact (continuous_diffQuot_snd hF.continuous ε u i).aestronglyMeasurable
      · intro u
        exact Eventually.of_forall fun v ↦ norm_diffQuot_le_of_wellBehaved hwb hG hε u i v
      · refine Eventually.of_forall fun v ↦ ?_
        exact ((hF.continuous.comp (continuous_id.add continuous_const)).sub
          (hF.continuous.comp (continuous_id.add continuous_const))).div_const (2 * ε)
    have hpi : Continuous (fun u ↦ WithLp.ofLp (gradCubeAvg F ε u)) :=
      continuous_pi hcoord
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp hpi

private lemma tendsto_gradCubeAvg {d : ℕ} {G : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ gradCubeAvg F ((n : ℝ) + 1)⁻¹ u) atTop (𝓝 (gradient F u)) := by
  cases d with
  | zero =>
    have heq : (fun n : ℕ ↦ gradCubeAvg F ((n : ℝ) + 1)⁻¹ u) = fun _ ↦ gradient F u := by
      ext n i; exact Fin.elim0 i
    rw [heq]
    exact tendsto_const_nhds
  | succ m =>
    have _ : IsProbabilityMeasure unifUnitInterval := isProbabilityMeasure_unifUnitInterval
    have hcoord : ∀ i : Fin (m + 1),
        Tendsto (fun n : ℕ ↦ gradCubeAvg F ((n : ℝ) + 1)⁻¹ u i) atTop (𝓝 (gradient F u i)) := by
      intro i
      have hpos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n ↦ inv_pos.2 (by positivity)
      simp_rw [gradCubeAvg_apply_eq_diffQuot hF hwb hG (hpos _) u i]
      have hrhs : gradient F u i =
          ∫ _v : Fin m → ℝ, gradient F u i
            ∂(Measure.pi fun _ : Fin m ↦ unifUnitInterval) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hrhs]
      refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ G) ?_
        (integrable_const G) ?_ ?_
      · intro n
        exact (continuous_diffQuot_snd hF.continuous ((n : ℝ) + 1)⁻¹ u i).aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun v ↦ norm_diffQuot_le_of_wellBehaved hwb hG (hpos n) u i v
      · refine Eventually.of_forall fun v ↦ ?_
        let w₁ : EuclideanSpace ℝ (Fin (m + 1)) :=
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) 1 v)
        let w₂ : EuclideanSpace ℝ (Fin (m + 1)) :=
          (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (i.insertNth (α := fun _ ↦ ℝ) (-1) v)
        have hfg : HasFDerivAt F (innerSL ℝ (gradient F u)) u :=
          (hasGradientAt_iff_hasFDerivAt.1 (hF u).hasGradientAt).congr_fderiv (by ext w; simp)
        have hslope : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
            Tendsto (fun n : ℕ ↦ (F (u + ((n : ℝ) + 1)⁻¹ • w) - F u) / ((n : ℝ) + 1)⁻¹)
              atTop (𝓝 ⟪gradient F u, w⟫) := fun w ↦ by
          have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
          have hcomp : HasDerivAt (fun t : ℝ ↦ F (u + t • w)) ⟪gradient F u, w⟫ 0 := by
            have hfg0 : HasFDerivAt F (innerSL ℝ (gradient F u)) (u + (0 : ℝ) • w) := by
              simpa using hfg
            simpa only [Function.comp_def, innerSL_apply_apply] using hfg0.comp_hasDerivAt 0 hline
          have hs : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (u + t • w) - F u))
              (𝓝[≠] (0 : ℝ)) (𝓝 ⟪gradient F u, w⟫) := by
            simpa [sub_zero, zero_smul, add_zero] using hcomp.tendsto_slope_zero
          have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (hpos n).ne'⟩
            exact tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine (hs.comp hinv).congr fun n ↦ ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        have hsub_lim : Tendsto (fun n : ℕ ↦
            ((F (u + ((n : ℝ) + 1)⁻¹ • w₁) - F u) / ((n : ℝ) + 1)⁻¹ -
              (F (u + ((n : ℝ) + 1)⁻¹ • w₂) - F u) / ((n : ℝ) + 1)⁻¹) / 2)
            atTop (𝓝 ((⟪gradient F u, w₁⟫ - ⟪gradient F u, w₂⟫) / 2)) :=
          ((hslope w₁).sub (hslope w₂)).div_const 2
        have htarget : (⟪gradient F u, w₁⟫ - ⟪gradient F u, w₂⟫) / 2 = gradient F u i := by
          rw [← inner_sub_right, withLp_insertNth_sub i v, real_inner_smul_right, real_inner_comm,
            EuclideanSpace.basisFun_inner]
          ring
        rw [htarget] at hsub_lim
        refine hsub_lim.congr fun n ↦ ?_
        have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := (hpos n).ne'
        field_simp [hne]
        ring
    have hpi : Tendsto (fun n : ℕ ↦ WithLp.ofLp (gradCubeAvg F ((n : ℝ) + 1)⁻¹ u))
        atTop (𝓝 (WithLp.ofLp (gradient F u))) :=
      tendsto_pi_nhds.2 hcoord
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).tendsto _).comp hpi

private lemma upperSemicontinuous_regStation_of_wellBehaved_general {d : ℕ} {lam G : ℝ}
    (hlam : 0 ≤ lam) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : Continuous φ) (hφ_nn : ∀ v, 0 ≤ φ v) :
    UpperSemicontinuous (fun x ↦
      sInf ((fun p ↦ φ (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
        admissibleMeasures F x)) := by
  have hmeas_grad : Measurable (gradient F) := measurable_gradient_of_differentiable hF
  have hbdd : ∀ x, BddBelow ((fun p ↦ φ (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x) := fun x ↦
    ⟨0, forall_mem_image.2 fun p _ ↦
      add_nonneg (hφ_nn _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))⟩
  intro x a hxa
  have hne : ((fun p ↦ φ (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p) ''
      admissibleMeasures F x).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (dirac_mem_admissibleMeasures F x)⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpa⟩ := (csInf_lt_iff (hbdd x) hne).1 hxa
  have _ := hp.1
  have _ := isProbabilityMeasure_cubeProbMeasure d
  have hid_p : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) p :=
    integrable_id_of_mem_admissibleMeasures hp
  have hid_c : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) (cubeProbMeasure d) := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (Real.sqrt (d : ℝ))
      (ae_norm_le_cubeProbMeasure d)
  have hsq_c : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (cubeProbMeasure d) :=
    integrable_norm_sq_cubeProbMeasure d
  have hconv_val : Tendsto (fun n : ℕ ↦
      φ (∫ y, gradCubeAvg F ((n : ℝ) + 1)⁻¹ y ∂p) +
        lam * (∫ y, ‖y - x‖ ^ 2 ∂p + (((n : ℝ) + 1)⁻¹) ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d)))
      atTop (𝓝 (φ (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x‖ ^ 2 ∂p)) := by
    have hgrad_lim : Tendsto (fun n : ℕ ↦ ∫ y, gradCubeAvg F ((n : ℝ) + 1)⁻¹ y ∂p)
        atTop (𝓝 (∫ y, gradient F y ∂p)) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ G) ?_
        (integrable_const G) ?_ (Eventually.of_forall fun y ↦ tendsto_gradCubeAvg hF hwb hG y)
      · intro n
        exact (continuous_gradCubeAvg hF hwb hG
          (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1))).aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun y ↦ norm_gradCubeAvg_le hF hG _ y
    have hinv_sq : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.pow 2
    have hvar_lim : Tendsto (fun n : ℕ ↦
        ∫ y, ‖y - x‖ ^ 2 ∂p + (((n : ℝ) + 1)⁻¹) ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d))
        atTop (𝓝 (∫ y, ‖y - x‖ ^ 2 ∂p)) := by
      simpa using tendsto_const_nhds.add (hinv_sq.mul tendsto_const_nhds)
    exact ((hφ_cont.tendsto _).comp hgrad_lim).add (tendsto_const_nhds.mul hvar_lim)
  obtain ⟨n₀, hn₀⟩ := (hconv_val.eventually (Iio_mem_nhds hpa)).exists
  set ε : ℝ := ((n₀ : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.2 (by positivity)
  let shift : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x' q ↦ q.1 + (x' - x) + ε • q.2
  let q_meas : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun x' ↦ (p.prod (cubeProbMeasure d)).map (shift x')
  have hq_cont_s : ∀ x', Continuous (shift x') := fun x' ↦ by
    dsimp only [shift]
    fun_prop
  have hq_var : ∀ x', ∫ y, ‖y - x'‖ ^ 2 ∂(q_meas x') =
      ∫ y, ‖y - x‖ ^ 2 ∂p + ε ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d) := by
    intro x'
    have hmeas_s : AEMeasurable (shift x') (p.prod (cubeProbMeasure d)) :=
      (hq_cont_s x').measurable.aemeasurable
    have hmeas_sq : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x'‖ ^ 2)
        (q_meas x') :=
      ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    rw [integral_map hmeas_s hmeas_sq]
    have hexp : ∀ r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖shift x' r - x'‖ ^ 2 =
          (‖r.1 - x‖ ^ 2 + 2 * ε * ⟪r.1 - x, r.2⟫) + ε ^ 2 * ‖r.2‖ ^ 2 := fun r ↦ by
      have hsub : shift x' r - x' = (r.1 - x) + ε • r.2 := by simp [shift]; abel
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        real_inner_smul_right]
      ring
    simp_rw [hexp]
    have h1 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖r.1 - x‖ ^ 2) (p.prod (cubeProbMeasure d)) := hp.2.1.comp_fst (cubeProbMeasure d)
    have h3 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε ^ 2 * ‖r.2‖ ^ 2) (p.prod (cubeProbMeasure d)) :=
      (hsq_c.const_mul (ε ^ 2)).comp_snd p
    have h2 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ε * ⟪r.1 - x, r.2⟫) (p.prod (cubeProbMeasure d)) := by
      have hdom : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (2 * ε * Real.sqrt (d : ℝ)) * ‖r.1 - x‖) (p.prod (cubeProbMeasure d)) :=
        (((hid_p.sub (integrable_const x)).norm).const_mul _).comp_fst (cubeProbMeasure d)
      refine hdom.mono' (continuous_const.mul ((continuous_fst.sub continuous_const).inner
        continuous_snd)).aestronglyMeasurable ?_
      have hae : ∀ᵐ r ∂(p.prod (cubeProbMeasure d)), ‖r.2‖ ≤ Real.sqrt (d : ℝ) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_norm_le_cubeProbMeasure d)
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ε)]
      calc 2 * ε * |⟪r.1 - x, r.2⟫|
          ≤ 2 * ε * (‖r.1 - x‖ * ‖r.2‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ 2 * ε * (‖r.1 - x‖ * Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (by positivity)
        _ = 2 * ε * Real.sqrt (d : ℝ) * ‖r.1 - x‖ := by ring
    have h2_zero : ∫ r, 2 * ε * ⟪r.1 - x, r.2⟫ ∂(p.prod (cubeProbMeasure d)) = 0 := by
      rw [integral_prod _ h2]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      have hlin : ∫ z, ⟪y - x, z⟫ ∂(cubeProbMeasure d) = 0 := by
        have hcomp := (innerSL ℝ (y - x)).integral_comp_comm hid_c
        simpa only [innerSL_apply_apply, integral_id_cubeProbMeasure d, map_zero] using hcomp
      rw [hlin, mul_zero]
      rfl
    have h12 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖r.1 - x‖ ^ 2 + 2 * ε * ⟪r.1 - x, r.2⟫) (p.prod (cubeProbMeasure d)) := h1.add h2
    have h1_val : ∫ r, ‖r.1 - x‖ ^ 2 ∂(p.prod (cubeProbMeasure d)) = ∫ y, ‖y - x‖ ^ 2 ∂p := by
      rw [integral_prod _ h1]
      simp [integral_const, probReal_univ]
    have h3_val : ∫ r, ε ^ 2 * ‖r.2‖ ^ 2 ∂(p.prod (cubeProbMeasure d)) =
        ε ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d) := by
      rw [integral_prod_symm _ h3]
      simp [integral_const, probReal_univ, integral_const_mul]
    rw [integral_add h12 h3, integral_add h1 h2, h2_zero, add_zero, h1_val, h3_val]
  have hq_adm : ∀ x', q_meas x' ∈ admissibleMeasures F x' := by
    intro x'
    have hmeas_s : AEMeasurable (shift x') (p.prod (cubeProbMeasure d)) :=
      (hq_cont_s x').measurable.aemeasurable
    have hprob : IsProbabilityMeasure (q_meas x') :=
      (Measure.isProbabilityMeasure_map_iff hmeas_s).2 inferInstance
    have hsq_int : Integrable (fun y ↦ ‖y - x'‖ ^ 2) (q_meas x') := by
      have hm_sq : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x'‖ ^ 2)
          (q_meas x') :=
        ((continuous_norm.pow 2).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      refine (integrable_map_measure hm_sq hmeas_s).2 ?_
      have hdom : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * ‖r.1 - x‖ ^ 2 + 2 * (ε ^ 2 * ‖r.2‖ ^ 2)) (p.prod (cubeProbMeasure d)) :=
        ((hp.2.1.const_mul 2).comp_fst (cubeProbMeasure d)).add
          (((hsq_c.const_mul (ε ^ 2)).const_mul 2).comp_snd p)
      refine hdom.mono'
        (((continuous_norm.pow 2).comp ((hq_cont_s x').sub continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ?_)
      have hsub : shift x' r - x' = (r.1 - x) + ε • r.2 := by simp [shift]; abel
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsub]
      have htri : ‖(r.1 - x) + ε • r.2‖ ≤ ‖r.1 - x‖ + ε * ‖r.2‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε])
      have hsq_le : ‖(r.1 - x) + ε • r.2‖ ^ 2 ≤ (‖r.1 - x‖ + ε * ‖r.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖r.1 - x‖ - ε * ‖r.2‖)]
    have hgrad_int : Integrable (gradient F) (q_meas x') :=
      Integrable.of_bound hmeas_grad.aestronglyMeasurable G (Eventually.of_forall hG)
    have hmean : ∫ y, y ∂(q_meas x') = x' := by
      have hid_m : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) (q_meas x') :=
        continuous_id.aestronglyMeasurable
      rw [integral_map hmeas_s hid_m]
      have hi1 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          r.1 + (x' - x)) (p.prod (cubeProbMeasure d)) :=
        (hid_p.add (integrable_const _)).comp_fst (cubeProbMeasure d)
      have hi2 : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ε • r.2) (p.prod (cubeProbMeasure d)) :=
        (hid_c.smul ε).comp_snd p
      have hi1_val : ∫ r, (r.1 + (x' - x)) ∂(p.prod (cubeProbMeasure d)) = x' := by
        rw [integral_prod _ hi1]
        simp only [integral_const, probReal_univ, one_smul]
        rw [integral_add hid_p (integrable_const _), hp.2.2.2, integral_const, probReal_univ,
          one_smul, add_sub_cancel]
      have hi2_val : ∫ r, ε • r.2 ∂(p.prod (cubeProbMeasure d)) = 0 := by
        rw [integral_prod_symm _ hi2]
        simp only [integral_const, probReal_univ, one_smul]
        rw [integral_smul, integral_id_cubeProbMeasure d, smul_zero]
      simp only [shift]
      rw [integral_add hi1 hi2, hi1_val, hi2_val, add_zero]
    exact ⟨hprob, hsq_int, hgrad_int, hmean⟩
  have hq_grad : ∀ x', ∫ y, gradient F y ∂(q_meas x') =
      ∫ y, gradCubeAvg F ε (y + (x' - x)) ∂p := by
    intro x'
    have hmeas_s : AEMeasurable (shift x') (p.prod (cubeProbMeasure d)) :=
      (hq_cont_s x').measurable.aemeasurable
    rw [integral_map hmeas_s hmeas_grad.aestronglyMeasurable]
    have hint_prod : Integrable (fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gradient F (shift x' r)) (p.prod (cubeProbMeasure d)) :=
      Integrable.of_bound (hmeas_grad.comp (hq_cont_s x').measurable).aestronglyMeasurable G
        (Eventually.of_forall fun _ ↦ hG _)
    exact integral_prod _ hint_prod
  have hcont_grad : Continuous (fun x' ↦ ∫ y, gradCubeAvg F ε (y + (x' - x)) ∂p) := by
    refine continuous_of_dominated (bound := fun _ ↦ G) ?_ ?_ (integrable_const G) ?_
    · intro x'
      exact ((continuous_gradCubeAvg hF hwb hG hε).comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
    · intro x'
      exact Eventually.of_forall fun y ↦ norm_gradCubeAvg_le hF hG ε _
    · exact Eventually.of_forall fun y ↦
        (continuous_gradCubeAvg hF hwb hG hε).comp
          (continuous_const.add (continuous_id.sub continuous_const))
  have hcont_obj : Continuous (fun x' ↦
      φ (∫ y, gradCubeAvg F ε (y + (x' - x)) ∂p) +
        lam * (∫ y, ‖y - x‖ ^ 2 ∂p + ε ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d))) :=
    (hφ_cont.comp hcont_grad).add continuous_const
  have hval_x :
      φ (∫ y, gradCubeAvg F ε (y + (x - x)) ∂p) +
        lam * (∫ y, ‖y - x‖ ^ 2 ∂p + ε ^ 2 * ∫ z, ‖z‖ ^ 2 ∂(cubeProbMeasure d)) < a := by
    simpa [sub_self, add_zero, ε] using hn₀
  filter_upwards [hcont_obj.tendsto x (Iio_mem_nhds hval_x)] with x' hx'
  have hle : sInf ((fun p ↦ φ (∫ y, gradient F y ∂p) + lam * ∫ y, ‖y - x'‖ ^ 2 ∂p) ''
      admissibleMeasures F x') ≤
      φ (∫ y, gradient F y ∂(q_meas x')) + lam * ∫ y, ‖y - x'‖ ^ 2 ∂(q_meas x') :=
    csInf_le (hbdd x') (Set.mem_image_of_mem _ (hq_adm x'))
  rw [hq_grad x', hq_var x'] at hle
  exact hle.trans_lt hx'

/-- Upper semicontinuity of `regStationNorm lam F` under differentiability, pathwise
well-behavedness, and bounded gradient `‖∇ F y‖ ≤ G` (without assuming `gradient F` continuous). -/
theorem upperSemicontinuous_regStationNorm_of_wellBehaved {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    UpperSemicontinuous (regStationNorm lam F) :=
  upperSemicontinuous_regStation_of_wellBehaved_general hlam hF hwb hG norm continuous_norm
    norm_nonneg

/-- Borel measurability of `regStationNorm lam F` under differentiability, pathwise
well-behavedness, and bounded gradient `‖∇ F y‖ ≤ G`. -/
theorem measurable_regStationNorm_of_wellBehaved {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    Measurable (regStationNorm lam F) :=
  (upperSemicontinuous_regStationNorm_of_wellBehaved hlam hF hwb hG).measurable

/-- Upper semicontinuity of `regStationNormL1 lam F` under differentiability, pathwise
well-behavedness, and bounded gradient `‖∇ F y‖ ≤ G` (without assuming `gradient F` continuous). -/
theorem upperSemicontinuous_regStationNormL1_of_wellBehaved {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    UpperSemicontinuous (regStationNormL1 lam F) :=
  upperSemicontinuous_regStation_of_wellBehaved_general hlam hF hwb hG l1Norm continuous_l1Norm
    l1Norm_nonneg

/-- Borel measurability of `regStationNormL1 lam F` under differentiability, pathwise
well-behavedness, and bounded gradient `‖∇ F y‖ ≤ G`. -/
theorem measurable_regStationNormL1_of_wellBehaved {d : ℕ} {lam G : ℝ} (hlam : 0 ≤ lam)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Differentiable ℝ F)
    (hwb : ∀ a b, F b - F a = ∫ t in (0 : ℝ)..1, ⟪gradient F (a + t • (b - a)), b - a⟫)
    (hG : ∀ y, ‖gradient F y‖ ≤ G) :
    Measurable (regStationNormL1 lam F) :=
  (upperSemicontinuous_regStationNormL1_of_wellBehaved hlam hF hwb hG).measurable

end WellBehavedMeasurability

end Papers.arxiv_2405_18199

end
