module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2407_18182.Examples.Vaccination
public import Papers.arxiv_2407_18182.StateAdjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Scagliotti Cutoff Modification and Regularity Verification for the SEIR Problem (Section 8.2)

Formalizes the smooth compactly supported cutoff modification (Scagliotti 2025, eqs. (2.6) and
(2.19), Lemma 2.3) of the time-rescaled, Mayer-augmented SEIR vaccination scheduling problem
around the Walter invariant ball of radius `seirInvRadius`, verifies both
`HasInvariantCompactTube` and `HasDynamicalCostRegularity` unconditionally across `VaccinationXi`,
proves global trajectory existence for the unmodified 5-state SEIR ODE under any admissible box
control `0 ≤ u ≤ 0.9`, and proves exact trajectory and reduced-cost equivalence between the cutoff
and unmodified SEIR formulations, under standard Lean axioms. Publicly re-exports
`Papers.arxiv_2407_18182.Examples.Vaccination`.

## Main declarations

- Cutoff construction: `seirCostShift`, `seirBump`, `vaccinationCutoffF0`, `vaccinationCutoffF1`,
  `vaccinationCutoffCost`, `vaccinationCutoffTube`.
- Assumption verification: `hasInvariantCompactTube_vaccinationCutoff`,
  `hasDynamicalCostRegularity_vaccinationCutoff`.
- Unmodified vs. cutoff equivalence: `exists_isSEIRHorizonSolution_of_mem`,
  `vaccinationCutoff_stateTraj_eq_augmented`, `vaccinationCutoff_reducedCost_eq_augmented`,
  `vaccinationHorizonObj_add_shift_eq_cutoffCompositeObj`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8.2 (`\label{subsec:vaccination}`, lines 1494–1503).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Smooth Cutoff Construction and Global $C^2$ Bounds -/

section CutoffConstruction

/-- Nonnegativity shift $R_{\mathrm{inv}} + 1$ ensuring `y 4 + seirCostShift ≥ 0` throughout the
support `closedBall 0 (seirInvRadius + 1)` of the smooth cutoff bump function. -/
noncomputable def seirCostShift : ℝ := seirInvRadius + 1

theorem seirCostShift_def : seirCostShift = seirInvRadius + 1 := by rfl

theorem seirCostShift_pos : 0 < seirCostShift := by
  rw [seirCostShift_def]; have := seirInvRadius_pos; positivity

/-- Smooth bump function equal to `1` on `closedBall 0 seirInvRadius` and supported inside
`ball 0 (seirInvRadius + 1)`. -/
noncomputable def seirBump : ContDiffBump (0 : StateSpace 5) where
  rIn := seirInvRadius
  rOut := seirInvRadius + 1
  rIn_pos := seirInvRadius_pos
  rIn_lt_rOut := lt_add_one seirInvRadius

theorem seirBump_rIn : seirBump.rIn = seirInvRadius := by rfl

theorem seirBump_rOut : seirBump.rOut = seirInvRadius + 1 := by rfl

theorem seirBump_eq_one_of_norm_le {y : StateSpace 5} (hy : ‖y‖ ≤ seirInvRadius) :
    seirBump y = 1 :=
  seirBump.one_of_mem_closedBall
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right, seirBump_rIn]; exact hy))

private noncomputable def p5 (j : Fin 5) : StateSpace 5 →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) j

private lemma p5_apply (j : Fin 5) (y : StateSpace 5) : p5 j y = y j := by rfl

private noncomputable def b5 (j : Fin 5) : StateSpace 5 :=
  WithLp.toLp 2 (Pi.single j (1 : ℝ))

private noncomputable def seirG_vec (j : Fin 7) (y : StateSpace 5) : StateSpace 5 :=
  seirBump y • match j with
  | 0 => (vaccinationTf * p5 3 y) • (b5 0 + b5 3)
  | 1 => (-vaccinationTf * p5 0 y) • b5 0 + (-vaccinationTf * p5 1 y) • b5 1 +
      (-vaccinationTf * p5 2 y) • b5 2 + (-vaccinationTf * p5 3 y) • b5 3
  | 2 => (vaccinationTf * (p5 0 y * p5 2 y)) • (-b5 0 + b5 1)
  | 3 => (vaccinationTf * p5 1 y) • (-b5 1 + b5 2)
  | 4 => (-vaccinationTf * p5 2 y) • b5 2
  | 5 => (-vaccinationTf * p5 2 y) • (b5 2 + b5 3)
  | 6 => (2 * p5 2 y) • b5 4

private noncomputable def seirCoeff (j : Fin 7) (ξ : VaccinationXi) : ℝ :=
  match j with
  | 0 => seirB ξ
  | 1 => seirD ξ
  | 2 => seirC ξ
  | 3 => seirE ξ
  | 4 => seirG ξ
  | 5 => seirA ξ
  | 6 => 1

private noncomputable def seirCoeffBound (j : Fin 7) : ℝ :=
  match j with
  | 0 => vaccinationHi 1
  | 1 => vaccinationHi 3
  | 2 => vaccinationHi 2
  | 3 => vaccinationHi 4
  | 4 => vaccinationHi 5
  | 5 => vaccinationHi 0
  | 6 => 1

private lemma abs_seirCoeff_le (j : Fin 7) (ξ : VaccinationXi) :
    |seirCoeff j ξ| ≤ seirCoeffBound j := by
  fin_cases j <;> dsimp only [seirCoeff, seirCoeffBound]
  · have h := (seir_param_bounds ξ 1).2; rw [← seirB_apply ξ] at h
    exact (abs_of_pos (seirB_pos ξ)).le.trans h
  · have h := (seir_param_bounds ξ 3).2; rw [← seirD_apply ξ] at h
    exact (abs_of_pos (seirD_pos ξ)).le.trans h
  · have h := (seir_param_bounds ξ 2).2; rw [← seirC_apply ξ] at h
    exact (abs_of_pos (seirC_pos ξ)).le.trans h
  · have h := (seir_param_bounds ξ 4).2; rw [← seirE_apply ξ] at h
    exact (abs_of_pos (seirE_pos ξ)).le.trans h
  · have h := (seir_param_bounds ξ 5).2; rw [← seirG_apply ξ] at h
    exact (abs_of_pos (seirG_pos ξ)).le.trans h
  · have h := (seir_param_bounds ξ 0).2; rw [← seirA_apply ξ] at h
    exact (abs_of_pos (seirA_pos ξ)).le.trans h
  · norm_num

private lemma seirCoeffBound_nonneg (j : Fin 7) : 0 ≤ seirCoeffBound j :=
  (abs_nonneg (seirCoeff j vaccinationNominalXi)).trans (abs_seirCoeff_le j vaccinationNominalXi)

private lemma measurable_seirCoeff (j : Fin 7) : Measurable (seirCoeff j) := by
  fin_cases j <;> dsimp only [seirCoeff]
  · change Measurable (fun ξ : VaccinationXi ↦ seirB ξ)
    simp_rw [seirB_apply]
    exact ((continuous_apply (1 : Fin 6)).comp continuous_subtype_val).measurable
  · change Measurable (fun ξ : VaccinationXi ↦ seirD ξ)
    simp_rw [seirD_apply]
    exact ((continuous_apply (3 : Fin 6)).comp continuous_subtype_val).measurable
  · change Measurable (fun ξ : VaccinationXi ↦ seirC ξ)
    simp_rw [seirC_apply]
    exact ((continuous_apply (2 : Fin 6)).comp continuous_subtype_val).measurable
  · change Measurable (fun ξ : VaccinationXi ↦ seirE ξ)
    simp_rw [seirE_apply]
    exact ((continuous_apply (4 : Fin 6)).comp continuous_subtype_val).measurable
  · change Measurable (fun ξ : VaccinationXi ↦ seirG ξ)
    simp_rw [seirG_apply]
    exact ((continuous_apply (5 : Fin 6)).comp continuous_subtype_val).measurable
  · change Measurable (fun ξ : VaccinationXi ↦ seirA ξ)
    simp_rw [seirA_apply]
    exact ((continuous_apply (0 : Fin 6)).comp continuous_subtype_val).measurable
  · exact measurable_const

private lemma sum_seirCoeff_smul_seirG_vec (y : StateSpace 5) (ξ : VaccinationXi) :
    (∑ j : Fin 7, seirCoeff j ξ • seirG_vec j y) =
      seirBump y • vaccinationAugF0 y ξ := by
  rw [Fin.sum_univ_seven]
  simp only [seirCoeff, seirG_vec]
  rw [smul_comm (seirB ξ) (seirBump y), smul_comm (seirD ξ) (seirBump y),
    smul_comm (seirC ξ) (seirBump y), smul_comm (seirE ξ) (seirBump y),
    smul_comm (seirG ξ) (seirBump y), smul_comm (seirA ξ) (seirBump y),
    smul_comm (1 : ℝ) (seirBump y)]
  rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, ← smul_add, ← smul_add]
  congr 1
  ext i
  fin_cases i <;>
    simp [b5, p5_apply, vaccinationAugF0_def, seirA_apply, seirB_apply,
      seirC_apply, seirD_apply, seirE_apply, seirG_apply] <;> ring

private noncomputable def e01CLM : ControlMatrix 5 1 :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b5 0)).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)

private lemma e01CLM_apply (v : EuclideanSpace ℝ (Fin 1)) :
    e01CLM v = WithLp.toLp 2 ![v 0, 0, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [e01CLM, b5]

private lemma norm_e01CLM_le : ‖e01CLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hv : ‖e01CLM v‖ = |v 0| := by
    rw [e01CLM_apply, EuclideanSpace.norm_eq, Fin.sum_univ_five]
    simp [Real.sqrt_sq_eq_abs]
  rw [hv, one_mul]
  have h := PiLp.norm_apply_le (x := v) 0
  simpa [Real.norm_eq_abs] using h

/-- Smooth compactly supported cutoff of the rescaled augmented drift `vaccinationAugF0`. -/
noncomputable def vaccinationCutoffF0 (y : StateSpace 5) (ξ : VaccinationXi) : StateSpace 5 :=
  seirBump y • vaccinationAugF0 y ξ

theorem vaccinationCutoffF0_def :
    vaccinationCutoffF0 = fun (y : StateSpace 5) (ξ : VaccinationXi) ↦
      seirBump y • vaccinationAugF0 y ξ := by rfl

@[simp, grind =]
theorem vaccinationCutoffF0_apply (y : StateSpace 5) (ξ : VaccinationXi) :
    vaccinationCutoffF0 y ξ = seirBump y • vaccinationAugF0 y ξ := by rfl

theorem vaccinationCutoffF0_eq_aug_of_norm_le {y : StateSpace 5} (hy : ‖y‖ ≤ seirInvRadius)
    (ξ : VaccinationXi) : vaccinationCutoffF0 y ξ = vaccinationAugF0 y ξ := by
  rw [vaccinationCutoffF0_apply, seirBump_eq_one_of_norm_le hy, one_smul]

/-- Smooth compactly supported cutoff of the rescaled augmented control matrix
`vaccinationAugF1`. -/
noncomputable def vaccinationCutoffF1 (y : StateSpace 5) (_ : VaccinationXi) :
    ControlMatrix 5 1 :=
  (seirBump y * (-vaccinationTf * p5 0 y)) • e01CLM

theorem vaccinationCutoffF1_def :
    vaccinationCutoffF1 = fun (y : StateSpace 5) (_ : VaccinationXi) ↦
      (seirBump y * (-vaccinationTf * y 0)) •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (WithLp.toLp 2 (Pi.single (0 : Fin 5) (1 : ℝ)))).comp
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0)) := by rfl

@[simp, grind =]
theorem vaccinationCutoffF1_apply (y : StateSpace 5) (ξ : VaccinationXi)
    (v : EuclideanSpace ℝ (Fin 1)) :
    vaccinationCutoffF1 y ξ v = seirBump y • WithLp.toLp 2 ![-vaccinationTf * y 0 * v 0,
      0, 0, 0, 0] := by
  change ((seirBump y * (-vaccinationTf * p5 0 y)) • e01CLM) v = _
  simp only [smul_apply, e01CLM_apply, p5_apply]
  ext i
  fin_cases i <;> simp
  ring

theorem vaccinationCutoffF1_eq_aug_of_norm_le {y : StateSpace 5} (hy : ‖y‖ ≤ seirInvRadius)
    (ξ : VaccinationXi) : vaccinationCutoffF1 y ξ = vaccinationAugF1 y ξ := by
  ext v i
  rw [vaccinationCutoffF1_apply, seirBump_eq_one_of_norm_le hy, one_smul, vaccinationAugF1_apply]

/-- Smooth nonnegative compactly supported cutoff of the shifted Mayer terminal cost
$F_{\mathrm{cut}}(y, \xi) = \chi_{\mathrm{bump}}(y)(y_4 + R_{\mathrm{inv}} + 1)$. -/
noncomputable def vaccinationCutoffCost (y : StateSpace 5) (_ : VaccinationXi) : ℝ :=
  seirBump y * (p5 4 y + seirCostShift)

theorem vaccinationCutoffCost_def :
    vaccinationCutoffCost = fun (y : StateSpace 5) (_ : VaccinationXi) ↦
      seirBump y * (y 4 + seirCostShift) := by rfl

@[simp, grind =]
theorem vaccinationCutoffCost_apply (y : StateSpace 5) (ξ : VaccinationXi) :
    vaccinationCutoffCost y ξ = seirBump y * (y 4 + seirCostShift) := by rfl

theorem vaccinationCutoffCost_nonneg (y : StateSpace 5) (ξ : VaccinationXi) :
    0 ≤ vaccinationCutoffCost y ξ := by
  rw [vaccinationCutoffCost_apply]
  by_cases hy : ‖y‖ ≤ seirInvRadius + 1
  · have hy4 : |y 4| ≤ ‖y‖ := by
      have h := PiLp.norm_apply_le (x := y) 4
      simpa [Real.norm_eq_abs] using h
    have hy_sum : 0 ≤ y 4 + seirCostShift := by
      rw [seirCostShift_def]
      linarith [neg_abs_le (y 4)]
    exact mul_nonneg seirBump.nonneg hy_sum
  · have hzero : seirBump y = 0 :=
      seirBump.zero_of_le_dist (by rw [dist_zero_right, seirBump_rOut]; exact (not_le.mp hy).le)
    rw [hzero, zero_mul]

theorem vaccinationCutoffCost_eq_aug_add_shift_of_norm_le {y : StateSpace 5}
    (hy : ‖y‖ ≤ seirInvRadius) (ξ : VaccinationXi) :
    vaccinationCutoffCost y ξ = vaccinationAugCost y ξ + seirCostShift := by
  rw [vaccinationCutoffCost_apply, seirBump_eq_one_of_norm_le hy, one_mul,
    vaccinationAugCost_apply]

end CutoffConstruction

/-! ### 2. Verification of Invariant Compact Tube and Dynamical/Cost Regularity -/

section CutoffRegularityVerification

private lemma exists_glob_bound_outside_compact {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] {K : Set E} (hK : IsCompact K)
    {g : E → G} (hg_cont : Continuous g) (hg_zero : ∀ x ∉ K, g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [hg_zero x hx, norm_zero]; exact le_max_right _ _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    have hx : x ∉ K := fun h ↦ hne ⟨x, h⟩
    rw [hg_zero x hx, norm_zero]

private lemma c2_compactSupport_global_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} (hh : ContDiff ℝ 2 h) (hsupp : HasCompactSupport h) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, ‖h x‖ ≤ C) ∧ LipschitzWith (Real.toNNReal C) h ∧
      (∀ x, ‖fderiv ℝ h x‖ ≤ C) ∧ LipschitzWith (Real.toNNReal C) (fderiv ℝ h) := by
  have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) h := by exact_mod_cast hh
  obtain ⟨hd1, -, hcd1⟩ := contDiff_succ_iff_fderiv.mp h1
  obtain ⟨hd2, hcont2⟩ := contDiff_one_iff_fderiv.mp hcd1
  have hc0 : Continuous h := hh.continuous
  have hc1 : Continuous (fderiv ℝ h) := hcd1.continuous
  let K : Set E := tsupport h
  have hK_cpt : IsCompact K := hsupp
  have hzero0 : ∀ x ∉ K, h x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hzero1 : ∀ x ∉ K, fderiv ℝ h x = 0 := fun x hx ↦ by
    have hev : h =ᶠ[𝓝 x] (0 : E → F) :=
      mem_of_superset (hK_cpt.isClosed.isOpen_compl.mem_nhds hx) hzero0
    simpa using hev.fderiv_eq
  have hzero2 : ∀ x ∉ K, fderiv ℝ (fderiv ℝ h) x = 0 := fun x hx ↦ by
    have hev : fderiv ℝ h =ᶠ[𝓝 x] (0 : E → (E →L[ℝ] F)) :=
      mem_of_superset (hK_cpt.isClosed.isOpen_compl.mem_nhds hx) hzero1
    simpa using hev.fderiv_eq
  obtain ⟨M0, _, hM0⟩ := exists_glob_bound_outside_compact hK_cpt hc0 hzero0
  obtain ⟨M1, _, hM1⟩ := exists_glob_bound_outside_compact hK_cpt hc1 hzero1
  obtain ⟨M2, _, hM2⟩ := exists_glob_bound_outside_compact hK_cpt hcont2 hzero2
  let C : ℝ := max 1 (max M0 (max M1 M2))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC0 : ∀ x, ‖h x‖ ≤ C := fun x ↦
    (hM0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC1 : ∀ x, ‖fderiv ℝ h x‖ ≤ C := fun x ↦
    (hM1 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC2 : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C := fun x ↦
    (hM2 x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hlip1 : LipschitzWith (Real.toNNReal C) h :=
    lipschitzWith_of_nnNorm_fderiv_le hd1 fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC_pos.le]
      exact hC1 x
  have hlip2 : LipschitzWith (Real.toNNReal C) (fderiv ℝ h) :=
    lipschitzWith_of_nnNorm_fderiv_le hd2 fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC_pos.le]
      exact hC2 x
  exact ⟨C, hC_pos, hC0, hlip1, hC1, hlip2⟩

private lemma contDiff_seirG_vec (j : Fin 7) : ContDiff ℝ 2 (seirG_vec j) := by
  have hb : ContDiff ℝ 2 seirBump := seirBump.contDiff
  have hp : ∀ k : Fin 5, ContDiff ℝ 2 (p5 k) := fun k ↦ (p5 k).contDiff
  fin_cases j <;> dsimp only [seirG_vec]
  · exact hb.smul ((contDiff_const.mul (hp 3)).smul contDiff_const)
  · exact hb.smul (((((contDiff_const.mul (hp 0)).smul contDiff_const).add
      ((contDiff_const.mul (hp 1)).smul contDiff_const)).add
      ((contDiff_const.mul (hp 2)).smul contDiff_const)).add
      ((contDiff_const.mul (hp 3)).smul contDiff_const))
  · exact hb.smul ((contDiff_const.mul ((hp 0).mul (hp 2))).smul contDiff_const)
  · exact hb.smul ((contDiff_const.mul (hp 1)).smul contDiff_const)
  · exact hb.smul ((contDiff_const.mul (hp 2)).smul contDiff_const)
  · exact hb.smul ((contDiff_const.mul (hp 2)).smul contDiff_const)
  · exact hb.smul ((contDiff_const.mul (hp 2)).smul contDiff_const)

private lemma hasCompactSupport_seirG_vec (j : Fin 7) : HasCompactSupport (seirG_vec j) :=
  (seirBump.hasCompactSupport (E := StateSpace 5)).smul_right

private lemma seirCutoffF0_bounds :
    ∃ L0 : ℝ, 0 < L0 ∧
      (∀ ξ, ContDiff ℝ 1 (fun y ↦ vaccinationCutoffF0 y ξ)) ∧
      (∀ x, Measurable (fun ξ ↦ vaccinationCutoffF0 x ξ)) ∧
      (∀ x, Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ vaccinationCutoffF0 y ξ) x)) ∧
      (∀ ξ, ‖vaccinationCutoffF0 0 ξ‖ ≤ L0) ∧
      (∀ ξ, LipschitzWith (Real.toNNReal L0) (fun y ↦ vaccinationCutoffF0 y ξ)) ∧
      (∀ ξ, LipschitzWith (Real.toNNReal L0)
        (fun y ↦ fderiv ℝ (fun z ↦ vaccinationCutoffF0 z ξ) y)) := by
  have hvec : ∀ j : Fin 7, ∃ C : ℝ, 0 < C ∧ (∀ y, ‖seirG_vec j y‖ ≤ C) ∧
      LipschitzWith (Real.toNNReal C) (seirG_vec j) ∧
      (∀ y, ‖fderiv ℝ (seirG_vec j) y‖ ≤ C) ∧
      LipschitzWith (Real.toNNReal C) (fderiv ℝ (seirG_vec j)) :=
    fun j ↦ c2_compactSupport_global_bounds (contDiff_seirG_vec j) (hasCompactSupport_seirG_vec j)
  choose C hC_pos hC_bd hC_lip hC_fbd hC_flip using hvec
  let L0 : ℝ := max 1 (∑ j : Fin 7, seirCoeffBound j * C j)
  have hL0_pos : 0 < L0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcd2 : ∀ ξ, ContDiff ℝ 2 (fun y ↦ vaccinationCutoffF0 y ξ) := fun ξ ↦ by
    have heq : (fun y ↦ vaccinationCutoffF0 y ξ) =
        fun y ↦ ∑ j : Fin 7, seirCoeff j ξ • seirG_vec j y :=
      funext fun y ↦ (sum_seirCoeff_smul_seirG_vec y ξ).symm
    rw [heq]
    exact ContDiff.sum fun j _ ↦ (contDiff_seirG_vec j).const_smul (seirCoeff j ξ)
  have hfderiv_eq : ∀ ξ x, fderiv ℝ (fun y ↦ vaccinationCutoffF0 y ξ) x =
      ∑ j : Fin 7, seirCoeff j ξ • fderiv ℝ (seirG_vec j) x := fun ξ x ↦ by
    have hsum : (fun y ↦ vaccinationCutoffF0 y ξ) =
        fun y ↦ ∑ j : Fin 7, seirCoeff j ξ • seirG_vec j y :=
      funext fun y ↦ (sum_seirCoeff_smul_seirG_vec y ξ).symm
    have hfd : HasFDerivAt (fun y ↦ ∑ j : Fin 7, seirCoeff j ξ • seirG_vec j y)
        (∑ j : Fin 7, seirCoeff j ξ • fderiv ℝ (seirG_vec j) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦
        (((contDiff_seirG_vec j).differentiable (by norm_num) x).hasFDerivAt.const_smul
          (seirCoeff j ξ))
    rw [hsum]
    exact hfd.fderiv
  refine ⟨L0, hL0_pos, fun ξ ↦ (hcd2 ξ).of_le (by norm_num), fun x ↦ ?_, fun x ↦ ?_,
    fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · have heq : (fun ξ ↦ vaccinationCutoffF0 x ξ) =
        fun ξ ↦ ∑ j : Fin 7, seirCoeff j ξ • seirG_vec j x :=
      funext fun ξ ↦ (sum_seirCoeff_smul_seirG_vec x ξ).symm
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_seirCoeff j).smul_const (seirG_vec j x)
  · have heq : (fun ξ ↦ fderiv ℝ (fun y ↦ vaccinationCutoffF0 y ξ) x) =
        fun ξ ↦ ∑ j : Fin 7, seirCoeff j ξ • fderiv ℝ (seirG_vec j) x :=
      funext fun ξ ↦ hfderiv_eq ξ x
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_seirCoeff j).smul_const (fderiv ℝ (seirG_vec j) x)
  · rw [vaccinationCutoffF0_apply, ← sum_seirCoeff_smul_seirG_vec 0 ξ]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 7, ‖seirCoeff j ξ • seirG_vec j 0‖
      _ ≤ ∑ j : Fin 7, seirCoeffBound j * C j := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_seirCoeff_le j ξ) (hC_bd j 0) (norm_nonneg _)
            (seirCoeffBound_nonneg j)
      _ ≤ L0 := le_max_right _ _
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L0 hL0_pos.le,
      vaccinationCutoffF0_apply, vaccinationCutoffF0_apply,
      ← sum_seirCoeff_smul_seirG_vec y₁ ξ, ← sum_seirCoeff_smul_seirG_vec y₂ ξ,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 7, ‖seirCoeff j ξ • seirG_vec j y₁ - seirCoeff j ξ • seirG_vec j y₂‖
      _ ≤ ∑ j : Fin 7, (seirCoeffBound j * C j) * ‖y₁ - y₂‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
          have hlj := (hC_lip j).norm_sub_le y₁ y₂
          rw [Real.coe_toNNReal (C j) (hC_pos j).le] at hlj
          exact mul_le_mul (abs_seirCoeff_le j ξ) hlj (norm_nonneg _) (seirCoeffBound_nonneg j)
      _ = (∑ j : Fin 7, seirCoeffBound j * C j) * ‖y₁ - y₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ L0 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L0 hL0_pos.le,
      hfderiv_eq ξ y₁, hfderiv_eq ξ y₂, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin 7, ‖seirCoeff j ξ • fderiv ℝ (seirG_vec j) y₁ -
            seirCoeff j ξ • fderiv ℝ (seirG_vec j) y₂‖
      _ ≤ ∑ j : Fin 7, (seirCoeffBound j * C j) * ‖y₁ - y₂‖ := Finset.sum_le_sum fun j _ ↦ by
          have hsub : seirCoeff j ξ • fderiv ℝ (seirG_vec j) y₁ -
              seirCoeff j ξ • fderiv ℝ (seirG_vec j) y₂ =
              seirCoeff j ξ • (fderiv ℝ (seirG_vec j) y₁ - fderiv ℝ (seirG_vec j) y₂) := by
            module
          rw [hsub, norm_smul, Real.norm_eq_abs, mul_assoc]
          have hlj := (hC_flip j).norm_sub_le y₁ y₂
          rw [Real.coe_toNNReal (C j) (hC_pos j).le] at hlj
          exact mul_le_mul (abs_seirCoeff_le j ξ) hlj (norm_nonneg _) (seirCoeffBound_nonneg j)
      _ = (∑ j : Fin 7, seirCoeffBound j * C j) * ‖y₁ - y₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ L0 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private noncomputable def seirScalarG1 (y : StateSpace 5) : ℝ :=
  seirBump y * (-vaccinationTf * p5 0 y)

private lemma seirCutoffF1_bounds :
    ∃ L1 : ℝ, 0 < L1 ∧
      ContDiff ℝ 1 (fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi) ∧
      (∀ y, ‖vaccinationCutoffF1 y vaccinationNominalXi‖ ≤ L1) ∧
      LipschitzWith (Real.toNNReal L1) (fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi) ∧
      (∀ y, ‖fderiv ℝ (fun z ↦ vaccinationCutoffF1 z vaccinationNominalXi) y‖ ≤ L1) ∧
      LipschitzWith (Real.toNNReal L1)
        (fderiv ℝ (fun z ↦ vaccinationCutoffF1 z vaccinationNominalXi)) := by
  have hcd : ContDiff ℝ 2 seirScalarG1 :=
    seirBump.contDiff.mul (contDiff_const.mul (p5 0).contDiff)
  have hsupp : HasCompactSupport seirScalarG1 :=
    (seirBump.hasCompactSupport (E := StateSpace 5)).mul_right
  obtain ⟨L1, hL1_pos, hbd, hlip, hfbd, hflip⟩ := c2_compactSupport_global_bounds hcd hsupp
  let S : ℝ →L[ℝ] ControlMatrix 5 1 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e01CLM
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right norm_e01CLM_le (abs_nonneg r)).trans_eq (one_mul _)
  have heq : (fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi) = S ∘ seirScalarG1 := by
    ext y v i
    change ((seirBump y * (-vaccinationTf * p5 0 y)) • e01CLM) v i =
      (S (seirScalarG1 y)) v i
    rfl
  have heq_pt : ∀ y, vaccinationCutoffF1 y vaccinationNominalXi = S (seirScalarG1 y) :=
    fun y ↦ congrFun heq y
  have hfd_eq : ∀ y, fderiv ℝ (fun z ↦ vaccinationCutoffF1 z vaccinationNominalXi) y =
      S.comp (fderiv ℝ seirScalarG1 y) := fun y ↦ by
    rw [heq]
    exact S.hasFDerivAt.comp y (hcd.differentiable (by norm_num) y).hasFDerivAt |>.fderiv
  refine ⟨L1, hL1_pos, ?_, fun y ↦ ?_, ?_, fun y ↦ ?_, ?_⟩
  · rw [heq]; exact S.contDiff.comp (hcd.of_le (by norm_num))
  · rw [heq_pt y]
    exact ((S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hS_norm)).trans (hbd y)
  · rw [heq]
    have hS_lip : LipschitzWith 1 S :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hS_norm)
    simpa only [one_mul] using hS_lip.comp hlip
  · rw [hfd_eq y]
    exact ((ContinuousLinearMap.opNorm_comp_le S _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hS_norm)).trans (hfbd y)
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hfd_eq y₁, hfd_eq y₂, ← ContinuousLinearMap.comp_sub]
    have hcomp := (ContinuousLinearMap.opNorm_comp_le S
      (fderiv ℝ seirScalarG1 y₁ - fderiv ℝ seirScalarG1 y₂)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hS_norm)
    have hlf := hflip.norm_sub_le y₁ y₂
    rw [Real.coe_toNNReal L1 hL1_pos.le] at hlf ⊢
    exact hcomp.trans hlf

private lemma seirCutoffCost_bounds :
    ∃ LF' : ℝ, 0 < LF' ∧
      ContDiff ℝ 1 (fun y ↦ vaccinationCutoffCost y vaccinationNominalXi) ∧
      LipschitzWith (Real.toNNReal LF') (fun y ↦ vaccinationCutoffCost y vaccinationNominalXi) ∧
      LipschitzWith (Real.toNNReal LF')
        (fderiv ℝ (fun y ↦ vaccinationCutoffCost y vaccinationNominalXi)) := by
  let gF : StateSpace 5 → ℝ := fun y ↦ seirBump y * (p5 4 y + seirCostShift)
  have hcd : ContDiff ℝ 2 gF := seirBump.contDiff.mul ((p5 4).contDiff.add contDiff_const)
  have hsupp : HasCompactSupport gF := (seirBump.hasCompactSupport (E := StateSpace 5)).mul_right
  obtain ⟨LF', hLF'_pos, _, hlip, _, hflip⟩ := c2_compactSupport_global_bounds hcd hsupp
  exact ⟨LF', hLF'_pos, hcd.of_le (by norm_num), hlip, hflip⟩

/-- Unified dynamical Lipschitz constant $L_f$ for the Scagliotti cutoff SEIR dynamics. -/
noncomputable def vaccinationCutoffLf : ℝ :=
  max seirCutoffF0_bounds.choose seirCutoffF1_bounds.choose

theorem vaccinationCutoffLf_pos : 0 < vaccinationCutoffLf :=
  lt_of_lt_of_le seirCutoffF0_bounds.choose_spec.1 (le_max_left _ _)

/-- Cost Lipschitz constant $L_F'$ for the Scagliotti cutoff Mayer cost. -/
noncomputable def vaccinationCutoffLF' : ℝ := seirCutoffCost_bounds.choose

theorem vaccinationCutoffLF'_pos : 0 < vaccinationCutoffLF' :=
  seirCutoffCost_bounds.choose_spec.1

/-- Compact convex invariant state tube `X₀` containing `closedBall 0 seirInvRadius` and all
cutoff trajectories across `u ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius)` and
`ξ ∈ VaccinationXi`. -/
noncomputable def vaccinationCutoffTube : Set (StateSpace 5) :=
  Metric.closedBall (0 : StateSpace 5)
    ((1 + 2 * vaccinationBoxRadius + seirInvRadius) *
      Real.exp (rhsLipschitzConst vaccinationCutoffLf vaccinationBoxRadius))

theorem vaccinationCutoffTube_def :
    vaccinationCutoffTube = Metric.closedBall (0 : StateSpace 5)
      ((1 + 2 * vaccinationBoxRadius + seirInvRadius) *
        Real.exp (rhsLipschitzConst vaccinationCutoffLf vaccinationBoxRadius)) := by rfl

theorem closedBall_seirInvRadius_subset_vaccinationCutoffTube :
    Metric.closedBall (0 : StateSpace 5) seirInvRadius ⊆ vaccinationCutoffTube := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [vaccinationCutoffTube_def, Metric.mem_closedBall, dist_zero_right]
  have hLf := vaccinationCutoffLf_pos
  have hrψ : (0 : ℝ) < vaccinationBoxRadius := by rw [vaccinationBoxRadius_def]; norm_num
  have hexp : 1 ≤ Real.exp (rhsLipschitzConst vaccinationCutoffLf vaccinationBoxRadius) :=
    Real.one_le_exp (rhsLipschitzConst_pos hLf vaccinationBoxRadius).le
  have hRpos : 0 ≤ 1 + 2 * vaccinationBoxRadius + seirInvRadius := by
    linarith [seirInvRadius_pos]
  have hle : seirInvRadius ≤ 1 + 2 * vaccinationBoxRadius + seirInvRadius := by linarith
  exact hy.trans (hle.trans (le_mul_of_one_le_right hRpos hexp))

/-- **Verification of `HasInvariantCompactTube`** for the Scagliotti cutoff SEIR system across
all `ξ : VaccinationXi` and `w ∈ lInftyOpenBall 1 (2 * 0.9)`. -/
theorem hasInvariantCompactTube_vaccinationCutoff :
    HasInvariantCompactTube vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
      vaccinationBoxRadius vaccinationCutoffTube := by
  have hL0 := seirCutoffF0_bounds.choose_spec
  have hL1 := seirCutoffF1_bounds.choose_spec
  set Lf := vaccinationCutoffLf
  have hLf_pos : 0 < Lf := vaccinationCutoffLf_pos
  have hL0_le : seirCutoffF0_bounds.choose ≤ Lf := le_max_left _ _
  have hL1_le : seirCutoffF1_bounds.choose ≤ Lf := le_max_right _ _
  have hrψ_pos : (0 : ℝ) < vaccinationBoxRadius := by rw [vaccinationBoxRadius_def]; norm_num
  rw [vaccinationCutoffTube_def]
  refine hasInvariantCompactTube_of_global_lipschitz hLf_pos hrψ_pos seirInvRadius_pos.le
    (fun ξ ↦ (hL0.2.2.2.2.2.1 ξ).weaken (Real.toNNReal_le_toNNReal hL0_le))
    (fun ξ ↦ ?_)
    (fun ξ ↦ (hL0.2.2.2.2.1 ξ).trans hL0_le)
    (fun y ξ ↦ ?_)
    (fun _ ↦ norm_augX0_lt_seirInvRadius.le)
  · rw [show (fun x ↦ vaccinationCutoffF1 x ξ) = fun x ↦ vaccinationCutoffF1 x vaccinationNominalXi
      by ext x v i; simp [vaccinationCutoffF1_def]]
    exact hL1.2.2.2.1.weaken (Real.toNNReal_le_toNNReal hL1_le)
  · rw [show vaccinationCutoffF1 y ξ = vaccinationCutoffF1 y vaccinationNominalXi by
      simp [vaccinationCutoffF1_def]]
    exact (hL1.2.2.1 y).trans hL1_le

/-- **Verification of `HasDynamicalCostRegularity`** for the Scagliotti cutoff SEIR system with
explicit Lipschitz constants `vaccinationCutoffLf` and `vaccinationCutoffLF'`. -/
theorem hasDynamicalCostRegularity_vaccinationCutoff :
    HasDynamicalCostRegularity vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
      vaccinationCutoffTube vaccinationCutoffLf vaccinationCutoffLF' := by
  have hL0 := seirCutoffF0_bounds.choose_spec
  have hL1 := seirCutoffF1_bounds.choose_spec
  have hLF' := seirCutoffCost_bounds.choose_spec
  set Lf := vaccinationCutoffLf
  set LF' := vaccinationCutoffLF'
  have hLf_pos : 0 < Lf := vaccinationCutoffLf_pos
  have hLF'_pos : 0 < LF' := vaccinationCutoffLF'_pos
  have hL0_le : seirCutoffF0_bounds.choose ≤ Lf := le_max_left _ _
  have hL1_le : seirCutoffF1_bounds.choose ≤ Lf := le_max_right _ _
  have hF1_eq : ∀ ξ, (fun y ↦ vaccinationCutoffF1 y ξ) =
      fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi := fun ξ ↦ by
    ext y v i; simp [vaccinationCutoffF1_def]
  have hCost_eq : ∀ ξ, (fun y ↦ vaccinationCutoffCost y ξ) =
      fun y ↦ vaccinationCutoffCost y vaccinationNominalXi := fun ξ ↦ by
    ext y; simp [vaccinationCutoffCost_def]
  refine ⟨⟨hLf_pos, hLF'_pos⟩, fun ξ ↦ ⟨hL0.2.1 ξ, ?_⟩, fun x _ ↦ ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun ξ ↦ ⟨Set.univ, isOpen_univ, subset_univ _, ?_, ?_, ?_, ?_⟩,
      fun ξ ↦ (hL0.2.2.2.2.1 ξ).trans hL0_le, fun x _ ξ ↦ ⟨?_, ?_⟩⟩,
    ⟨vaccinationCutoffCost_nonneg, fun ξ ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩⟩,
    fun ξ ↦ ⟨Set.univ, isOpen_univ, subset_univ _, ?_, ?_⟩⟩
  · rw [hF1_eq ξ]; exact hL1.2.1
  · exact hL0.2.2.1 x
  · simp_rw [vaccinationCutoffF1_def]; exact measurable_const
  · exact hL0.2.2.2.1 x
  · simp_rw [vaccinationCutoffF1_def]; exact measurable_const
  · exact ((hL0.2.2.2.2.2.1 ξ).weaken (Real.toNNReal_le_toNNReal hL0_le)).lipschitzOnWith
  · rw [hF1_eq ξ]
    exact (hL1.2.2.2.1.weaken (Real.toNNReal_le_toNNReal hL1_le)).lipschitzOnWith
  · exact ((hL0.2.2.2.2.2.2 ξ).weaken (Real.toNNReal_le_toNNReal hL0_le)).lipschitzOnWith
  · rw [show (fun x ↦ fderiv ℝ (fun y ↦ vaccinationCutoffF1 y ξ) x) =
        fderiv ℝ (fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi) by simp_rw [hF1_eq ξ]]
    exact (hL1.2.2.2.2.2.weaken (Real.toNNReal_le_toNNReal hL1_le)).lipschitzOnWith
  · rw [show vaccinationCutoffF1 x ξ = vaccinationCutoffF1 x vaccinationNominalXi by
      rw [congrFun (hF1_eq ξ) x]]
    exact (hL1.2.2.1 x).trans hL1_le
  · rw [show (fun y ↦ vaccinationCutoffF1 y ξ) =
      fun y ↦ vaccinationCutoffF1 y vaccinationNominalXi from hF1_eq ξ]
    exact (hL1.2.2.2.2.1 x).trans hL1_le
  · rw [hCost_eq ξ]; exact hLF'.2.1
  · simp_rw [vaccinationCutoffCost_def]; exact measurable_const
  · simp_rw [vaccinationCutoffCost_def]; exact measurable_const
  · rw [hCost_eq ξ]; exact hLF'.2.2.1.lipschitzOnWith
  · rw [show (fun x ↦ fderiv ℝ (fun y ↦ vaccinationCutoffCost y ξ) x) =
        fderiv ℝ (fun y ↦ vaccinationCutoffCost y vaccinationNominalXi) by simp_rw [hCost_eq ξ]]
    exact hLF'.2.2.2.lipschitzOnWith

end CutoffRegularityVerification

/-! ### 3. Trajectory & Cost Equivalence with the Unmodified SEIR Problem -/

section CutoffEquivalence

private lemma vaccinationRescaledAdmissible_subset_lInftyOpenBall :
    vaccinationRescaledAdmissible ⊆ lInftyOpenBall 1 (2 * vaccinationBoxRadius) := by
  intro w hw
  have hcl : w ∈ lInftyClosedBall 1 vaccinationBoxRadius :=
    isBoundedControlRegularizer_vaccinationPsi.mem_lInftyClosedBall (by
      rw [vaccinationPsi_def, VariationalAnalysis.charIndicator_of_mem hw, add_zero]
      exact EReal.coe_ne_top _)
  exact lInftyClosedBall_subset_lInftyOpenBall
    (by rw [vaccinationBoxRadius_def]; norm_num) hcl

private lemma cutoff_stateTraj_norm_lt_seirInvRadius (ξ : VaccinationXi)
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible) :
    let w := rescaleVaccinationControl u
    let y := stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0) w ξ
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖y τ‖ < seirInvRadius := by
  intro w y
  have hw_adm : w ∈ vaccinationRescaledAdmissible := rescaleVaccinationControl_mem_iff.mp hu
  have hw_op : w ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius) :=
    vaccinationRescaledAdmissible_subset_lInftyOpenBall hw_adm
  have hy_sol := isStateSolution_stateTraj hasInvariantCompactTube_vaccinationCutoff
    hasDynamicalCostRegularity_vaccinationCutoff hw_op ξ
  rw [isStateSolution_iff] at hy_sol
  let B : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | seirInvRadius ≤ ‖y τ‖}
  by_contra hnot
  push Not at hnot
  have hB_closed : IsClosed B :=
    hy_sol.1.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hB_ne : B.Nonempty := hnot
  have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ h.1.1⟩
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ : ∃ τ₀ ∈ B, ∀ τ ∈ B, τ₀ ≤ τ :=
    ⟨sInf B, hB_closed.csInf_mem hB_ne hB_bdd, fun _ ht ↦ csInf_le hB_bdd ht⟩
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀_mem.1.1 fun h0 ↦ ?_
    have hy0 : y 0 = vaccinationAugX0 := by
      dsimp only [y]
      rw [hy_sol.2 0 (left_mem_Icc.mpr zero_le_one), intervalIntegral.integral_same, add_zero]
    have hlt := h0 ▸ hτ₀_mem.2
    rw [hy0] at hlt
    exact not_lt_of_ge hlt norm_augX0_lt_seirInvRadius
  have hlt_before : ∀ τ ∈ Ico (0 : ℝ) τ₀, ‖y τ‖ < seirInvRadius := fun τ hτ ↦ by
    by_contra hge
    exact (not_le_of_gt hτ.2) (hτ₀_min τ ⟨⟨hτ.1, hτ.2.le.trans hτ₀_mem.1.2⟩, not_lt.mp hge⟩)
  have hle_t₀ : ∀ τ ∈ Icc (0 : ℝ) τ₀, ‖y τ‖ ≤ seirInvRadius := fun τ hτ ↦ by
    rcases lt_or_eq_of_le hτ.2 with hlt | hτ_eq
    · exact (hlt_before τ ⟨hτ.1, hlt⟩).le
    · rw [hτ_eq]
      have hseq : Filter.Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) * τ₀) atTop (𝓝 τ₀) := by
        have htinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htinv).mul_const τ₀
      have hlt_s : ∀ k : ℕ, (1 - ((k : ℝ) + 1)⁻¹) * τ₀ ∈ Ico 0 τ₀ := fun k ↦ by
        have hk1 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hk2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact ⟨mul_nonneg (by linarith) hτ₀_pos.le, by nlinarith⟩
      have hmem_Icc : ∀ k : ℕ, (1 - ((k : ℝ) + 1)⁻¹) * τ₀ ∈ Icc 0 1 :=
        fun k ↦ ⟨(hlt_s k).1, (hlt_s k).2.le.trans hτ₀_mem.1.2⟩
      have htend : Filter.Tendsto (fun k : ℕ ↦ ‖y ((1 - ((k : ℝ) + 1)⁻¹) * τ₀)‖) atTop
          (𝓝 ‖y τ₀‖) :=
        (continuous_norm.tendsto _).comp ((hy_sol.1 τ₀ hτ₀_mem.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Eventually.of_forall hmem_Icc)))
      exact le_of_tendsto htend (Eventually.of_forall fun k ↦ (hlt_before _ (hlt_s k)).le)
  have hy_sub_cont : ContinuousOn y (Icc 0 τ₀) := hy_sol.1.mono (Icc_subset_Icc_right hτ₀_mem.1.2)
  have hy_sub_sol : ∀ τ ∈ Icc (0 : ℝ) τ₀, y τ = vaccinationAugX0 + ∫ s in (0 : ℝ)..τ,
      affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ := fun τ hτ ↦ by
    have hs_eq : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
        affineControlRHS vaccinationCutoffF0 vaccinationCutoffF1 (y s)
          (rescaleVaccinationControl u s) ξ =
        affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ := fun s hs ↦ by
      rw [uIcc_of_le hτ.1] at hs
      have hns := hle_t₀ s ⟨hs.1, hs.2.trans hτ.2⟩
      simp only [affineControlRHS_apply, vaccinationCutoffF0_eq_aug_of_norm_le hns,
        vaccinationCutoffF1_eq_aug_of_norm_le hns]
    rw [← intervalIntegral.integral_congr hs_eq]
    exact hy_sol.2 τ ⟨hτ.1, hτ.2.trans hτ₀_mem.1.2⟩
  have hnorm_le := norm_augmented_le_of_sub_horizon hu hτ₀_mem.1 hy_sub_cont hy_sub_sol τ₀
    (right_mem_Icc.mpr hτ₀_pos.le)
  have : seirInvRadius ≤ Real.sqrt 8 * seirMMax := hτ₀_mem.2.trans hnorm_le
  rw [seirInvRadius_def] at this
  linarith

/-- The cutoff `stateTraj` for any admissible schedule `u ∈ vaccinationHorizonAdmissible`
satisfies the **unmodified** augmented ODE `IsStateSolution vaccinationAugF0 vaccinationAugF1`
everywhere on `[0, 1]`. -/
theorem vaccinationCutoff_stateTraj_eq_augmented (ξ : VaccinationXi)
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible) :
    IsStateSolution vaccinationAugF0 vaccinationAugF1 (fun _ ↦ vaccinationAugX0)
      (rescaleVaccinationControl u) ξ
      (stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
        (rescaleVaccinationControl u) ξ) := by
  have hw_adm : rescaleVaccinationControl u ∈ vaccinationRescaledAdmissible :=
    rescaleVaccinationControl_mem_iff.mp hu
  have hw_op : rescaleVaccinationControl u ∈ lInftyOpenBall 1 (2 * vaccinationBoxRadius) :=
    vaccinationRescaledAdmissible_subset_lInftyOpenBall hw_adm
  have hy_sol := isStateSolution_stateTraj hasInvariantCompactTube_vaccinationCutoff
    hasDynamicalCostRegularity_vaccinationCutoff hw_op ξ
  rw [isStateSolution_iff] at hy_sol ⊢
  have hlt := cutoff_stateTraj_norm_lt_seirInvRadius ξ hu
  refine ⟨hy_sol.1, fun τ hτ ↦ ?_⟩
  have hs_eq : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
      affineControlRHS vaccinationCutoffF0 vaccinationCutoffF1
        (stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
          (rescaleVaccinationControl u) ξ s)
        (rescaleVaccinationControl u s) ξ =
      affineControlRHS vaccinationAugF0 vaccinationAugF1
        (stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
          (rescaleVaccinationControl u) ξ s)
        (rescaleVaccinationControl u s) ξ := fun s hs ↦ by
    rw [uIcc_of_le hτ.1] at hs
    have hns := (hlt s ⟨hs.1, hs.2.trans hτ.2⟩).le
    simp only [affineControlRHS_apply, vaccinationCutoffF0_eq_aug_of_norm_le hns,
      vaccinationCutoffF1_eq_aug_of_norm_le hns]
  rw [← intervalIntegral.integral_congr hs_eq]
  exact hy_sol.2 τ hτ

/-- Global existence of a 5-state SEIR trajectory on `[0, 20]` for every parameter `ξ` and every
admissible vaccination control `0 ≤ u ≤ 0.9` (via the cutoff `stateTraj` and `R`-decoupling). -/
theorem exists_isSEIRHorizonSolution_of_mem (ξ : VaccinationXi) {u : VaccinationHorizonControl}
    (hu : u ∈ vaccinationHorizonAdmissible) :
    ∃ x₅ : ℝ → StateSpace 5, IsSEIRHorizonSolution ξ u x₅ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
        x₅ t 2 = stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
          (rescaleVaccinationControl u) ξ (vaccinationTf⁻¹ * t) 2 := by
  have hiff := (isSEIR4HorizonSolution_iff_isStateSolution_augmented ξ u _).mp
    (vaccinationCutoff_stateTraj_eq_augmented ξ hu)
  obtain ⟨x₅, hx₅, hproj⟩ := (isSEIRHorizonSolution_iff_fourState ξ u _).mp hiff.1
  refine ⟨x₅, hx₅, fun t ht ↦ ?_⟩
  have hp := congrArg (fun z : StateSpace 4 ↦ z 2) (hproj t ht)
  simpa using hp.symm

/-- Exact agreement between the cutoff `reducedCost` and the shifted unmodified Mayer cost for all
`u ∈ vaccinationHorizonAdmissible`. -/
theorem vaccinationCutoff_reducedCost_eq_augmented (ξ : VaccinationXi)
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible) :
    reducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
        (fun _ ↦ vaccinationAugX0) (rescaleVaccinationControl u) ξ =
      vaccinationAugCost
        (stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
          (rescaleVaccinationControl u) ξ 1) ξ + seirCostShift := by
  have h1 := (cutoff_stateTraj_norm_lt_seirInvRadius ξ hu 1 (right_mem_Icc.mpr zero_le_one)).le
  rw [reducedCost_apply, vaccinationCutoffCost_eq_aug_add_shift_of_norm_le h1]

/-- Exact objective equivalence (up to the constant additive shift `seirCostShift`) between the
original SEIR vaccination scheduling problem on `[0, 20]` and the Scagliotti cutoff composite
problem on `[0, 1]`. -/
theorem vaccinationHorizonObj_add_shift_eq_cutoffCompositeObj (ξ : VaccinationXi)
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible)
    {x₅ : ℝ → StateSpace 5}
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
      x₅ t 2 = stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
        (rescaleVaccinationControl u) ξ (vaccinationTf⁻¹ * t) 2) :
    (((1 / 10 : ℝ) * ∫ t in (0 : ℝ)..vaccinationTf, x₅ t 2 : ℝ) : EReal) +
        vaccinationHorizonPsi u + (seirCostShift : EReal) =
      VariationalAnalysis.compositeObj
        (fun w ↦ reducedCost vaccinationCutoffF0 vaccinationCutoffF1 vaccinationCutoffCost
          (fun _ ↦ vaccinationAugX0) w ξ)
        vaccinationPsi (rescaleVaccinationControl u) := by
  have heq := vaccinationHorizonObj_eq_augmentedCompositeObj ξ u x₅
    (stateTraj vaccinationCutoffF0 vaccinationCutoffF1 (fun _ ↦ vaccinationAugX0)
      (rescaleVaccinationControl u) ξ)
    (vaccinationCutoff_stateTraj_eq_augmented ξ hu) hmatch
  rw [heq, VariationalAnalysis.compositeObj_apply,
    vaccinationCutoff_reducedCost_eq_augmented ξ hu, EReal.coe_add]
  abel

end CutoffEquivalence

end Papers.arxiv_2407_18182
