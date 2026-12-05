module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v1, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamRoots
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Weighted Kummer Sturm–Liouville Completeness on `(0, Z)`

This module establishes the completeness of the Kummer confluent hypergeometric eigenfunctions
`t ↦ Real.kummerM (Real.kummerParamRoot b m Z) b t` (`m ≥ 1`) in the weighted Hilbert space
`L²((0, Z), t^{b - 1} e^{-t} dt)` for `1 ≤ b` and `0 < Z`, via the compact self-adjoint
Hilbert–Schmidt Green's operator method.

All declarations are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

namespace Papers.arxiv_2402_01474

/-! ### Section 1: Weighted Measure and `L²` Membership of Kummer Functions -/

/-- Sturm–Liouville weight `t^{b - 1} e^{-t}` for Kummer's equation. -/
def kummerWeight (b t : ℝ) : ℝ := t ^ (b - 1) * Real.exp (-t)

/-- Definitional unfolding of `kummerWeight`. -/
theorem kummerWeight_def (b t : ℝ) : kummerWeight b t = t ^ (b - 1) * Real.exp (-t) := by
  unfold kummerWeight; rfl

/-- Weighted measure `t^{b - 1} e^{-t} dt` on `(0, Z)`. -/
def kummerWeightMeasure (b Z : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 Z)).withDensity (fun t ↦ ENNReal.ofReal (kummerWeight b t))

/-- Definitional unfolding of `kummerWeightMeasure`. -/
theorem kummerWeightMeasure_def (b Z : ℝ) :
    kummerWeightMeasure b Z =
      (volume.restrict (Set.Ioo 0 Z)).withDensity
        (fun t ↦ ENNReal.ofReal (kummerWeight b t)) := by
  unfold kummerWeightMeasure; rfl

private lemma measurable_kummerWeight (b : ℝ) : Measurable (kummerWeight b) :=
  (measurable_id.pow_const _).mul (Real.measurable_exp.comp measurable_neg)

private lemma kummerWeight_pos {b t : ℝ} (ht : 0 < t) : 0 < kummerWeight b t := by
  rw [kummerWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

private lemma kummerWeight_nonneg {b t : ℝ} (ht : 0 ≤ t) : 0 ≤ kummerWeight b t := by
  rw [kummerWeight_def]
  exact mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

private lemma kummerWeight_le_rpow {b Z t : ℝ} (hb : 1 ≤ b) (ht : t ∈ Set.Ioo 0 Z) :
    kummerWeight b t ≤ Z ^ (b - 1) := by
  rw [kummerWeight_def]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
    (Real.exp_le_one_iff.mpr (by linarith [ht.1]))).trans
    (Real.rpow_le_rpow ht.1.le ht.2.le (by linarith))

/-- `kummerWeightMeasure b Z` is a finite measure whenever `1 ≤ b` and `0 < Z`. -/
theorem isFiniteMeasure_kummerWeightMeasure {b Z : ℝ} (hb : 1 ≤ b) (_hZ : 0 < Z) :
    IsFiniteMeasure (kummerWeightMeasure b Z) := by
  constructor
  rw [kummerWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ t in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight b t)
      ≤ ∫⁻ _ in Set.Ioo 0 Z, ENNReal.ofReal (Z ^ (b - 1)) :=
        setLIntegral_mono' measurableSet_Ioo fun _ ht ↦
          ENNReal.ofReal_le_ofReal (kummerWeight_le_rpow hb ht)
    _ = ENNReal.ofReal (Z ^ (b - 1)) * volume (Set.Ioo 0 Z) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])

private lemma ae_kummerWeightMeasure_iff {b Z : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂kummerWeightMeasure b Z, p t) ↔
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 Z)), p t := by
  rw [kummerWeightMeasure_def, ae_withDensity_iff ((measurable_kummerWeight b).ennreal_ofReal)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  exact ht (ENNReal.ofReal_pos.mpr (kummerWeight_pos hmem.1)).ne'

private lemma integral_kummerWeightMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b Z : ℝ) (g : ℝ → E) :
    ∫ t, g t ∂kummerWeightMeasure b Z =
      ∫ t in Set.Ioo 0 Z, kummerWeight b t • g t := by
  rw [kummerWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_kummerWeight b).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with t ht
  rw [ENNReal.toReal_ofReal (kummerWeight_nonneg ht.1.le)]

private lemma integrable_kummerWeightMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b Z : ℝ} {g : ℝ → E} :
    Integrable g (kummerWeightMeasure b Z) ↔
      IntegrableOn (fun t ↦ kummerWeight b t • g t) (Set.Ioo 0 Z) volume := by
  have heq : kummerWeightMeasure b Z =
      (volume.restrict (Set.Ioo 0 Z)).withDensity
        (fun t ↦ (Real.toNNReal (kummerWeight b t) : ℝ≥0∞)) := by
    rw [kummerWeightMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.ofReal_eq_coe_nnreal (kummerWeight_nonneg ht.1.le),
      Real.toNNReal_of_nonneg (kummerWeight_nonneg ht.1.le)]
  rw [heq, integrable_withDensity_iff_integrable_smul (measurable_kummerWeight b).real_toNNReal]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [NNReal.smul_def, Real.coe_toNNReal _ (kummerWeight_nonneg ht.1.le)]

/-- `Real.kummerM a b` belongs to `L²(kummerWeightMeasure b Z)` for `1 ≤ b` and `0 < Z`. -/
theorem memLp_kummerM_kummerWeightMeasure (a : ℝ) {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    MemLp (Real.kummerM a b) 2 (kummerWeightMeasure b Z) := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hcont : Continuous (Real.kummerM a b) :=
    Real.continuous_kummerM a fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc 0 Z)
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  rw [ae_kummerWeightMeasure_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t ⟨ht.1.le, ht.2.le⟩

/-! ### Section 2: Symmetric Green's Kernel and Hilbert–Schmidt Operator -/

/-- Symmetric Green's kernel `∫ u in (max t s)..Z, u^{-b} e^u` on `(0, Z) × (0, Z)`. -/
def kummerGreenKernel (b Z : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ Set.Ioo 0 Z ∧ p.2 ∈ Set.Ioo 0 Z then
    ∫ u in (max p.1 p.2)..Z, u ^ (-b) * Real.exp u
  else 0

/-- Definitional unfolding of `kummerGreenKernel`. -/
theorem kummerGreenKernel_def (b Z : ℝ) (p : ℝ × ℝ) :
    kummerGreenKernel b Z p =
      if p.1 ∈ Set.Ioo 0 Z ∧ p.2 ∈ Set.Ioo 0 Z then
        ∫ u in (max p.1 p.2)..Z, u ^ (-b) * Real.exp u
      else 0 := by
  unfold kummerGreenKernel; rfl

private lemma kummerGreenKernel_symm (b Z : ℝ) (p : ℝ × ℝ) :
    kummerGreenKernel b Z p.swap = kummerGreenKernel b Z p := by
  simp [kummerGreenKernel_def, and_comm, max_comm]

private lemma kummerGreenKernel_nonneg {b Z : ℝ} {p : ℝ × ℝ} :
    0 ≤ kummerGreenKernel b Z p := by
  rw [kummerGreenKernel_def]
  split_ifs with hp
  · refine intervalIntegral.integral_nonneg (max_le hp.1.2.le hp.2.2.le) fun u hu ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg ((lt_max_of_lt_left hp.1.1).trans_le hu.1).le _)
      (Real.exp_pos _).le
  · exact le_rfl

private lemma continuousOn_kummerGreenKernel_aux (b Z : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ∫ u in x..Z, u ^ (-b) * Real.exp u) (Set.Ioo 0 Z) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-b) * Real.exp u) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hu ↦ Or.inl (ne_of_gt hu)).mul
      Real.continuous_exp.continuousOn
  have hmeas : Measurable (fun u : ℝ ↦ u ^ (-b) * Real.exp u) :=
    (measurable_id.pow_const _).mul Real.measurable_exp
  intro x hx
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-b) * Real.exp u) volume x Z := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hx.2.le]
    exact (Set.Icc_subset_Ioi_iff hx.2.le).mpr hx.1
  exact (intervalIntegral.integral_hasDerivAt_left hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx.1))).continuousAt.continuousWithinAt

private lemma measurable_kummerGreenKernel (b Z : ℝ) : Measurable (kummerGreenKernel b Z) := by
  let U : Set (ℝ × ℝ) := Set.Ioo 0 Z ×ˢ Set.Ioo 0 Z
  have hU : MeasurableSet U := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have heq : kummerGreenKernel b Z =
      U.piecewise (fun p : ℝ × ℝ ↦ ∫ u in (max p.1 p.2)..Z, u ^ (-b) * Real.exp u) 0 := by
    ext p; simp [kummerGreenKernel_def, U, Set.piecewise]
  rw [heq]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ u in (max p.1 p.2)..Z, u ^ (-b) * Real.exp u) U :=
    (continuousOn_kummerGreenKernel_aux b Z).comp (continuous_fst.max continuous_snd).continuousOn
      fun _ hp ↦ ⟨lt_max_of_lt_left hp.1.1, max_lt hp.1.2 hp.2.2⟩
  exact hcont.measurable_piecewise continuousOn_const hU

private lemma kummerGreenKernel_le_of_eq_one {Z : ℝ} {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Ioo 0 Z) (hp2 : p.2 ∈ Set.Ioo 0 Z) :
    kummerGreenKernel 1 Z p ≤
      4 * Real.exp Z * Z ^ ((1 : ℝ) / 4) * p.1 ^ (-(1 : ℝ) / 8) * p.2 ^ (-(1 : ℝ) / 8) := by
  set m : ℝ := max p.1 p.2
  have hm0 : 0 < m := lt_max_of_lt_left hp1.1
  have hmZ : m < Z := max_lt hp1.2 hp2.2
  have hZ0 : 0 < Z := hm0.trans hmZ
  rw [kummerGreenKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp1, hp2⟩ h]
  have h1 : ∫ u in m..Z, u ^ (-(1 : ℝ)) * Real.exp u ≤ ∫ u in m..Z, Real.exp Z * u⁻¹ := by
    refine intervalIntegral.integral_mono_on hmZ.le ?_ ?_ fun u hu ↦ ?_
    · refine ((continuousOn_id.rpow_const fun u hu ↦ ?_).mul
        Real.continuous_exp.continuousOn).intervalIntegrable
      rw [Set.uIcc_of_le hmZ.le] at hu; exact Or.inl (hm0.trans_le hu.1).ne'
    · refine (continuousOn_const.mul (continuousOn_inv₀.mono fun u hu ↦ ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hmZ.le] at hu; exact (hm0.trans_le hu.1).ne'
    · rw [Real.rpow_neg_one, mul_comm (u⁻¹)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.2)
        (inv_nonneg.mpr (hm0.trans_le hu.1).le)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hm0 hZ0] at h1
  have hlog : Real.log (Z / m) ≤ 4 * (Z / m) ^ ((1 : ℝ) / 4) := by
    have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hZ0 hm0) ((1 : ℝ) / 4))
    rw [Real.log_rpow (div_pos hZ0 hm0)] at hr; linarith
  have hpow : (Z / m) ^ ((1 : ℝ) / 4) = Z ^ ((1 : ℝ) / 4) * m ^ (-(1 : ℝ) / 4) := by
    rw [div_eq_mul_inv, Real.mul_rpow hZ0.le (inv_nonneg.mpr hm0.le),
      ← Real.rpow_neg_one m, ← Real.rpow_mul hm0.le]; ring_nf
  have hm_prod : m ^ (-(1 : ℝ) / 4) ≤ p.1 ^ (-(1 : ℝ) / 8) * p.2 ^ (-(1 : ℝ) / 8) := by
    rw [show m ^ (-(1 : ℝ) / 4) = m ^ (-(1 : ℝ) / 8) * m ^ (-(1 : ℝ) / 8) by
      rw [← Real.rpow_add hm0]; norm_num]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hp1.1 (le_max_left _ _) (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hp2.1 (le_max_right _ _) (by norm_num))
      (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg hp1.1.le _)
  calc ∫ u in m..Z, u ^ (-(1 : ℝ)) * Real.exp u
      ≤ Real.exp Z * Real.log (Z / m) := h1
    _ ≤ Real.exp Z * (4 * (Z / m) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
    _ = 4 * Real.exp Z * Z ^ ((1 : ℝ) / 4) * m ^ (-(1 : ℝ) / 4) := by rw [hpow]; ring
    _ ≤ 4 * Real.exp Z * Z ^ ((1 : ℝ) / 4) * (p.1 ^ (-(1 : ℝ) / 8) * p.2 ^ (-(1 : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left hm_prod (by positivity)
    _ = 4 * Real.exp Z * Z ^ ((1 : ℝ) / 4) * p.1 ^ (-(1 : ℝ) / 8) * p.2 ^ (-(1 : ℝ) / 8) := by
        ring

private lemma kummerGreenKernel_le_of_one_lt {b Z : ℝ} (hb : 1 < b) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Ioo 0 Z) (hp2 : p.2 ∈ Set.Ioo 0 Z) :
    kummerGreenKernel b Z p ≤ (Real.exp Z / (b - 1)) * (max p.1 p.2) ^ (1 - b) := by
  set m : ℝ := max p.1 p.2
  have hm0 : 0 < m := lt_max_of_lt_left hp1.1
  have hmZ : m < Z := max_lt hp1.2 hp2.2
  have hZ0 : 0 < Z := hm0.trans hmZ
  rw [kummerGreenKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp1, hp2⟩ h]
  have h1 : ∫ u in m..Z, u ^ (-b) * Real.exp u ≤ ∫ u in m..Z, Real.exp Z * u ^ (-b) := by
    refine intervalIntegral.integral_mono_on hmZ.le ?_ ?_ fun u hu ↦ ?_
    · refine ((continuousOn_id.rpow_const fun u hu ↦ ?_).mul
        Real.continuous_exp.continuousOn).intervalIntegrable
      rw [Set.uIcc_of_le hmZ.le] at hu; exact Or.inl (hm0.trans_le hu.1).ne'
    · refine (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦ ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hmZ.le] at hu; exact Or.inl (hm0.trans_le hu.1).ne'
    · rw [mul_comm (Real.exp Z)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2)
        (Real.rpow_nonneg (hm0.trans_le hu.1).le _)
  have hnot0 : (0 : ℝ) ∉ [[m, Z]] := by
    rw [Set.uIcc_of_le hmZ.le]; exact fun h0 ↦ hm0.not_ge h0.1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hnot0⟩)] at h1
  have hquot : (Z ^ (-b + 1) - m ^ (-b + 1)) / (-b + 1) ≤ m ^ (1 - b) / (b - 1) := by
    have hZnn : 0 ≤ Z ^ (1 - b) := Real.rpow_nonneg hZ0.le _
    rw [show -b + 1 = 1 - b by ring,
      show (Z ^ (1 - b) - m ^ (1 - b)) / (1 - b) = (m ^ (1 - b) - Z ^ (1 - b)) / (b - 1) by
        field_simp [show b - 1 ≠ 0 by linarith, show 1 - b ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc ∫ u in m..Z, u ^ (-b) * Real.exp u
      ≤ Real.exp Z * ((Z ^ (-b + 1) - m ^ (-b + 1)) / (-b + 1)) := h1
    _ ≤ Real.exp Z * (m ^ (1 - b) / (b - 1)) :=
        mul_le_mul_of_nonneg_left hquot (Real.exp_pos _).le
    _ = (Real.exp Z / (b - 1)) * m ^ (1 - b) := by ring

/-- `kummerGreenKernel b Z` belongs to `L²(μ ⊗ μ)` where `μ = kummerWeightMeasure b Z`. -/
theorem memLp_kummerGreenKernel {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    MemLp (kummerGreenKernel b Z) 2
      ((kummerWeightMeasure b Z).prod (kummerWeightMeasure b Z)) := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hmeas : Measurable (kummerGreenKernel b Z) := measurable_kummerGreenKernel b Z
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hmeas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hprod : ∫⁻ p : ℝ × ℝ, ‖kummerGreenKernel b Z p‖ₑ ^ 2
        ∂((kummerWeightMeasure b Z).prod (kummerWeightMeasure b Z)) =
      ∫⁻ t in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight b t) *
        ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight b s) *
          ‖kummerGreenKernel b Z (t, s)‖ₑ ^ 2 := by
    rw [lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable, kummerWeightMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ ((measurable_kummerWeight b).ennreal_ofReal)
        ((hmeas.eNorm.pow_const 2).lintegral_prod_right')]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [lintegral_withDensity_eq_lintegral_mul _ ((measurable_kummerWeight b).ennreal_ofReal)]
    · rfl
    · exact ((hmeas.comp (measurable_const.prodMk measurable_id)).eNorm).pow_const 2
  rw [hprod]
  rcases eq_or_lt_of_le hb with rfl | hb_gt
  · set C₁ : ℝ := (4 * Real.exp Z * Z ^ ((1 : ℝ) / 4)) ^ 2
    have hbd : ∀ t ∈ Set.Ioo 0 Z, ∀ s ∈ Set.Ioo 0 Z,
        ENNReal.ofReal (kummerWeight 1 t) *
          (ENNReal.ofReal (kummerWeight 1 s) * ‖kummerGreenKernel 1 Z (t, s)‖ₑ ^ 2) ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (t ^ (-(1 : ℝ) / 4)) *
          ENNReal.ofReal (s ^ (-(1 : ℝ) / 4))) := fun t ht s hs ↦ by
      have hGsq : kummerGreenKernel 1 Z (t, s) ^ 2 ≤
          C₁ * (t ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4)) := by
        have hsq := pow_le_pow_left₀ kummerGreenKernel_nonneg
          (kummerGreenKernel_le_of_eq_one (p := (t, s)) ht hs) 2
        have ht_p : (t ^ (-(1 : ℝ) / 8)) ^ 2 = t ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
        have hs_p : (s ^ (-(1 : ℝ) / 8)) ^ 2 = s ^ (-(1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]; norm_num
        calc kummerGreenKernel 1 Z (t, s) ^ 2
            ≤ (4 * Real.exp Z * Z ^ ((1 : ℝ) / 4) *
                t ^ (-(1 : ℝ) / 8) * s ^ (-(1 : ℝ) / 8)) ^ 2 := hsq
          _ = C₁ * (t ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4)) := by
              rw [← ht_p, ← hs_p]; dsimp [C₁]; ring
      rw [← ofReal_norm, Real.norm_of_nonneg kummerGreenKernel_nonneg,
        ← ENNReal.ofReal_pow kummerGreenKernel_nonneg,
        ← ENNReal.ofReal_mul (kummerWeight_nonneg hs.1.le),
        ← ENNReal.ofReal_mul (kummerWeight_nonneg ht.1.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc kummerWeight 1 t * (kummerWeight 1 s * kummerGreenKernel 1 Z (t, s) ^ 2)
          ≤ 1 * (1 * (C₁ * (t ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4)))) := by
            have hwt : kummerWeight 1 t ≤ 1 := by
              simpa [Real.rpow_zero] using kummerWeight_le_rpow le_rfl ht
            have hws : kummerWeight 1 s ≤ 1 := by
              simpa [Real.rpow_zero] using kummerWeight_le_rpow le_rfl hs
            gcongr; exact mul_nonneg (kummerWeight_nonneg hs.1.le) (sq_nonneg _)
        _ = C₁ * (t ^ (-(1 : ℝ) / 4) * s ^ (-(1 : ℝ) / 4)) := by ring
    have hint_rpow : ∫⁻ x in Set.Ioo 0 Z, ENNReal.ofReal (x ^ (-(1 : ℝ) / 4)) < ⊤ := by
      have hion := (intervalIntegrable_iff_integrableOn_Ioo_of_le hZ.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Z)
          (r := -(1 : ℝ) / 4) (by norm_num))
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_) hion.2
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    have h1 : ∀ t : ℝ, ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal C₁ *
        (ENNReal.ofReal (t ^ (-(1 : ℝ) / 4)) * ENNReal.ofReal (s ^ (-(1 : ℝ) / 4))) =
        (ENNReal.ofReal C₁ * ENNReal.ofReal (t ^ (-(1 : ℝ) / 4))) *
          ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal (s ^ (-(1 : ℝ) / 4)) := fun t ↦ by
      simp_rw [← mul_assoc]
      exact lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    calc ∫⁻ t in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight 1 t) *
          ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight 1 s) *
            ‖kummerGreenKernel 1 Z (t, s)‖ₑ ^ 2
        ≤ ∫⁻ t in Set.Ioo 0 Z, ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal C₁ *
            (ENNReal.ofReal (t ^ (-(1 : ℝ) / 4)) * ENNReal.ofReal (s ^ (-(1 : ℝ) / 4))) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hbd t ht s hs
      _ = ENNReal.ofReal C₁ *
            (∫⁻ t in Set.Ioo 0 Z, ENNReal.ofReal (t ^ (-(1 : ℝ) / 4))) *
            (∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal (s ^ (-(1 : ℝ) / 4))) := by
          simp_rw [h1]
          rw [lintegral_mul_const' _ _ hint_rpow.ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            mul_assoc]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_rpow) hint_rpow
  · set K₂ : ℝ := (Real.exp Z / (b - 1)) ^ 2
    have hbd : ∀ t ∈ Set.Ioo 0 Z, ∀ s ∈ Set.Ioo 0 Z,
        ENNReal.ofReal (kummerWeight b t) *
          (ENNReal.ofReal (kummerWeight b s) * ‖kummerGreenKernel b Z (t, s)‖ₑ ^ 2) ≤
        ENNReal.ofReal K₂ := fun t ht s hs ↦ by
      set m : ℝ := max t s
      have hm0 : 0 < m := lt_max_of_lt_left ht.1
      have hw_le : ∀ {x : ℝ}, 0 < x → x ≤ m → kummerWeight b x ≤ m ^ (b - 1) := fun hx0 hxm ↦ by
        rw [kummerWeight_def]
        exact (mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _)
          (Real.exp_le_one_iff.mpr (by linarith))).trans
          (Real.rpow_le_rpow hx0.le hxm (by linarith))
      have hGsq : kummerGreenKernel b Z (t, s) ^ 2 ≤ K₂ * m ^ (2 - 2 * b) := by
        have hsq := pow_le_pow_left₀ kummerGreenKernel_nonneg
          (kummerGreenKernel_le_of_one_lt hb_gt (p := (t, s)) ht hs) 2
        have hmp : (m ^ (1 - b)) ^ 2 = m ^ (2 - 2 * b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; ring_nf
        calc kummerGreenKernel b Z (t, s) ^ 2
            ≤ ((Real.exp Z / (b - 1)) * m ^ (1 - b)) ^ 2 := hsq
          _ = K₂ * m ^ (2 - 2 * b) := by rw [← hmp]; dsimp [K₂]; ring
      rw [← ofReal_norm, Real.norm_of_nonneg kummerGreenKernel_nonneg,
        ← ENNReal.ofReal_pow kummerGreenKernel_nonneg,
        ← ENNReal.ofReal_mul (kummerWeight_nonneg hs.1.le),
        ← ENNReal.ofReal_mul (kummerWeight_nonneg ht.1.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc kummerWeight b t * (kummerWeight b s * kummerGreenKernel b Z (t, s) ^ 2)
          ≤ m ^ (b - 1) * (m ^ (b - 1) * (K₂ * m ^ (2 - 2 * b))) := by
            have hwt := hw_le ht.1 (le_max_left _ _)
            have hws := hw_le hs.1 (le_max_right _ _)
            gcongr; exact mul_nonneg (kummerWeight_nonneg hs.1.le) (sq_nonneg _)
        _ = K₂ * (m ^ (b - 1) * m ^ (b - 1) * m ^ (2 - 2 * b)) := by ring
        _ = K₂ := by rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; ring_nf; simp
    calc ∫⁻ t in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight b t) *
          ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal (kummerWeight b s) *
            ‖kummerGreenKernel b Z (t, s)‖ₑ ^ 2
        ≤ ∫⁻ t in Set.Ioo 0 Z, ∫⁻ s in Set.Ioo 0 Z, ENNReal.ofReal K₂ :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hbd t ht s hs
      _ = ENNReal.ofReal K₂ * volume (Set.Ioo 0 Z) * volume (Set.Ioo 0 Z) := by
          rw [setLIntegral_const, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by simp [Real.volume_Ioo])) (by simp [Real.volume_Ioo])

/-! ### Section 3: Compact Self-Adjoint Green's Operator, Sturm–Liouville ODE, and Completeness -/

private def kummerOp {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    Lp ℝ 2 (kummerWeightMeasure b Z) →L[ℝ] Lp ℝ 2 (kummerWeightMeasure b Z) :=
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((memLp_kummerGreenKernel hb hZ).toLp (kummerGreenKernel b Z))

private lemma isCompactOperator_kummerOp {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    IsCompactOperator (kummerOp hb hZ) := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

private lemma isSymmetric_kummerOp {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    (kummerOp hb hZ : Lp ℝ 2 (kummerWeightMeasure b Z) →ₗ[ℝ]
      Lp ℝ 2 (kummerWeightMeasure b Z)).IsSymmetric := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_)
  rw [MeasureTheory.adjointKernelL2_eq_iff]
  let K := (memLp_kummerGreenKernel hb hZ).toLp (kummerGreenKernel b Z)
  have hswap : (fun q : ℝ × ℝ ↦ K q.swap) =ᵐ[(kummerWeightMeasure b Z).prod
      (kummerWeightMeasure b Z)] fun q : ℝ × ℝ ↦ kummerGreenKernel b Z q.swap :=
    (Measure.measurePreserving_swap).quasiMeasurePreserving.ae_eq_comp
      (memLp_kummerGreenKernel hb hZ).coeFn_toLp
  filter_upwards [hswap, (memLp_kummerGreenKernel hb hZ).coeFn_toLp] with q h1 h2
  change starRingEnd ℝ (K q.swap) = K q
  dsimp only [K] at h1 ⊢
  rw [starRingEnd_apply, star_trivial, h1, h2, kummerGreenKernel_symm]

private def kummerAnti (b Z : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, (Set.Ioo 0 Z).indicator (fun s ↦ f s * kummerWeight b s) s

private def kummerPhi (b Z : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in t..Z, u ^ (-b) * Real.exp u * kummerAnti b Z f u

private lemma integrableOn_lp_mul_kummerWeight {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) :
    IntegrableOn (fun s ↦ f s * kummerWeight b s) (Set.Ioo 0 Z) volume := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  simpa [smul_eq_mul, mul_comm] using
    integrable_kummerWeightMeasure_iff.mp ((Lp.memLp f).integrable one_le_two)

private lemma continuous_kummerAnti {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) : Continuous (kummerAnti b Z f) := by
  have hint : Integrable ((Set.Ioo 0 Z).indicator (fun s ↦ f s * kummerWeight b s)) volume :=
    (integrableOn_lp_mul_kummerWeight hb hZ f).integrable_indicator measurableSet_Ioo
  exact intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0

private lemma kummerAnti_eq_setIntegral {b Z : ℝ} (f : ℝ → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (huZ : u ≤ Z) :
    kummerAnti b Z f u = ∫ s in Set.Ioo 0 u, f s * kummerWeight b s := by
  rw [kummerAnti, intervalIntegral.integral_of_le hu0, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    Set.indicator_of_mem (Set.Ioo_subset_Ioo_right huZ hs) _

private lemma abs_integral_mul_kummerWeight_le {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) {u : ℝ} (hu0 : 0 ≤ u) (huZ : u ≤ Z) :
    ∫ s in Set.Ioo 0 u, |f s| * kummerWeight b s ≤
      (‖f‖ / Real.sqrt b) * u ^ (b / 2) := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  let χ : ℝ → ℝ := (Set.Ioo 0 u).indicator 1
  have hχ_mem : MemLp χ 2 (kummerWeightMeasure b Z) :=
    MemLp.of_bound ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [χ, Set.indicator_apply, Pi.one_apply, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hinner_χ : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 (kummerWeightMeasure b Z)),
      ⟪hχ_mem.toLp χ, hg.toLp g⟫_ℝ = ∫ s in Set.Ioo 0 u, g s * kummerWeight b s := by
    intro g hg
    rw [L2.inner_def, integral_kummerWeightMeasure]
    simp_rw [smul_eq_mul]
    have hcongr : (fun s ↦ kummerWeight b s * ⟪(hχ_mem.toLp χ) s, (hg.toLp g) s⟫_ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 Z)]
        (Set.Ioo 0 u).indicator (fun s ↦ g s * kummerWeight b s) := by
      filter_upwards [ae_kummerWeightMeasure_iff.mp hχ_mem.coeFn_toLp,
        ae_kummerWeightMeasure_iff.mp hg.coeFn_toLp] with s hs1 hs2
      simp only [RCLike.inner_apply, conj_trivial, hs1, hs2, χ]
      by_cases hs : s ∈ Set.Ioo 0 u <;> simp [hs, mul_comm]
    rw [integral_congr_ae hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo_right huZ)]
  have hf_abs : MemLp (fun s ↦ |f s|) 2 (kummerWeightMeasure b Z) := (Lp.memLp f).norm
  have hnorm_abs : ‖hf_abs.toLp (fun s ↦ |f s|)‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_norm (f : ℝ → ℝ) (Lp.aestronglyMeasurable f))
  have hχ_norm_sq : ‖hχ_mem.toLp χ‖ ^ 2 ≤ u ^ b / b := by
    have hsq : ‖hχ_mem.toLp χ‖ ^ 2 = ∫ s in Set.Ioo 0 u, kummerWeight b s := by
      rw [← real_inner_self_eq_norm_sq (hχ_mem.toLp χ), hinner_χ χ hχ_mem]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [χ, hs]
    rw [hsq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0]
    have hle : ∫ s in (0 : ℝ)..u, kummerWeight b s ≤ ∫ s in (0 : ℝ)..u, s ^ (b - 1) := by
      refine intervalIntegral.integral_mono_on hu0 ?_ ?_ fun s hs ↦ ?_
      · refine ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable
      · exact (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable
      · rw [kummerWeight_def]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    exact hle.trans_eq (by
      rw [integral_rpow (Or.inl (by linarith)), show b - 1 + 1 = b by ring,
        Real.zero_rpow (by linarith), sub_zero])
  have hχ_norm : ‖hχ_mem.toLp χ‖ ≤ u ^ (b / 2) / Real.sqrt b := by
    have h1 := Real.sqrt_le_sqrt hχ_norm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (Real.rpow_nonneg hu0 _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hu0] at h1
    simpa [mul_comm, div_eq_mul_inv] using h1
  calc ∫ s in Set.Ioo 0 u, |f s| * kummerWeight b s
      ≤ |⟪hχ_mem.toLp χ, hf_abs.toLp (fun s ↦ |f s|)⟫_ℝ| := by
        rw [hinner_χ _ hf_abs]; exact le_abs_self _
    _ ≤ ‖hχ_mem.toLp χ‖ * ‖hf_abs.toLp (fun s ↦ |f s|)‖ := abs_real_inner_le_norm _ _
    _ ≤ (u ^ (b / 2) / Real.sqrt b) * ‖f‖ := by
        rw [hnorm_abs]; exact mul_le_mul_of_nonneg_right hχ_norm (norm_nonneg _)
    _ = (‖f‖ / Real.sqrt b) * u ^ (b / 2) := by ring

private lemma abs_kummerAnti_le {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) {u : ℝ} (hu0 : 0 ≤ u) (huZ : u ≤ Z) :
    |kummerAnti b Z f u| ≤ (‖f‖ / Real.sqrt b) * u ^ (b / 2) := by
  rw [kummerAnti_eq_setIntegral f hu0 huZ]
  calc |∫ s in Set.Ioo 0 u, f s * kummerWeight b s|
      = ‖∫ s in Set.Ioo 0 u, f s * kummerWeight b s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Set.Ioo 0 u, ‖f s * kummerWeight b s‖ := norm_integral_le_integral_norm _
    _ = ∫ s in Set.Ioo 0 u, |f s| * kummerWeight b s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kummerWeight_pos hs.1)]
    _ ≤ (‖f‖ / Real.sqrt b) * u ^ (b / 2) := abs_integral_mul_kummerWeight_le hb hZ f hu0 huZ

private lemma setIntegral_Ioo_ite {Z a b : ℝ} (hsub : Set.Ioo a b ⊆ Set.Ioo 0 Z)
    {P : ℝ → Prop} [DecidablePred P] (hP : ∀ x ∈ Set.Ioo 0 Z, P x ↔ x ∈ Set.Ioo a b)
    (g : ℝ → ℝ) :
    ∫ x in Set.Ioo 0 Z, (if P x then g x else 0) = ∫ x in Set.Ioo a b, g x := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub]
  by_cases hmem : x ∈ Set.Ioo a b
  · rw [ite_eq_left ((hP x hx).mpr hmem), Set.indicator_of_mem hmem]
  · rw [ite_eq_right (mt (hP x hx).mp hmem), Set.indicator_of_notMem hmem]

private lemma kummerOp_ae_eq_kummerPhi {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) :
    (kummerOp hb hZ f : ℝ → ℝ) =ᵐ[kummerWeightMeasure b Z] kummerPhi b Z f := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hK := MeasureTheory.coeFn_hilbertSchmidtIntegralCLM
    ((memLp_kummerGreenKernel hb hZ).toLp (kummerGreenKernel b Z)) f
  have hKer : ∀ᵐ t ∂kummerWeightMeasure b Z,
      ∫ s, ((memLp_kummerGreenKernel hb hZ).toLp (kummerGreenKernel b Z)) (t, s) * f s
        ∂kummerWeightMeasure b Z =
      ∫ s, kummerGreenKernel b Z (t, s) * f s ∂kummerWeightMeasure b Z := by
    filter_upwards [Measure.ae_ae_of_ae_prod (memLp_kummerGreenKernel hb hZ).coeFn_toLp] with t ht
    exact integral_congr_ae (ht.mono fun s hs ↦ by dsimp only; rw [hs])
  filter_upwards [hK, hKer, ae_kummerWeightMeasure_iff.mpr (ae_restrict_mem measurableSet_Ioo)]
    with t ht1 ht2 ht_mem
  have ht0 : 0 ≤ t := ht_mem.1.le
  change (kummerOp hb hZ f : ℝ → ℝ) t = kummerPhi b Z f t
  rw [kummerOp, ht1, ht2]
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 Z)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let Ft : ℝ × ℝ → ℝ := fun p ↦
    if max t p.1 < p.2 then (p.2 ^ (-b) * Real.exp p.2) * (f p.1 * kummerWeight b p.1) else 0
  have hFt_meas : AEStronglyMeasurable Ft (ν.prod ν) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (-b) * Real.exp p.2) :=
      (measurable_snd.pow_const _).mul (Real.measurable_exp.comp measurable_snd)
    have hm2 : StronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * kummerWeight b p.1) :=
      (Lp.stronglyMeasurable f).comp_measurable measurable_fst |>.mul
        ((measurable_kummerWeight b).comp measurable_fst).stronglyMeasurable
    exact (hm1.stronglyMeasurable.mul hm2).piecewise
      (measurableSet_lt (measurable_const.max measurable_fst) measurable_snd)
      stronglyMeasurable_zero |>.aestronglyMeasurable
  have hFt_int : Integrable Ft (ν.prod ν) := by
    have hdom_s : Integrable (fun s ↦ (t ^ (-b) * Real.exp Z) * |f s * kummerWeight b s|) ν :=
      (integrableOn_lp_mul_kummerWeight hb hZ f).norm.const_mul _
    have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p ∈ Set.Ioo 0 Z ×ˢ Set.Ioo 0 Z := by
      rw [show ν.prod ν = (volume.prod volume).restrict (Set.Ioo 0 Z ×ˢ Set.Ioo 0 Z) from
        Measure.prod_restrict (Set.Ioo 0 Z) (Set.Ioo 0 Z)]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    refine (Integrable.mul_prod hdom_s (integrable_const (1 : ℝ))).mono hFt_meas ?_
    filter_upwards [hmem_prod] with p hp
    dsimp only [Ft]
    split_ifs with hlt
    · have hpow : p.2 ^ (-b) ≤ t ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos ht_mem.1 ((le_max_left _ _).trans_lt hlt).le (by linarith)
      have hexp : Real.exp p.2 ≤ Real.exp Z := Real.exp_le_exp.mpr hp.2.2.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, abs_mul,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hp.2.1 _) (Real.exp_pos _)),
        abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_pos _).le)
          (abs_nonneg _))]
      exact mul_le_mul (mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg ht0 _))
        le_rfl (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_pos _).le)
    · rw [norm_zero]; exact norm_nonneg _
  have hL : ∫ s, kummerGreenKernel b Z (t, s) * f s ∂kummerWeightMeasure b Z =
      ∫ p : ℝ × ℝ, Ft p ∂(ν.prod ν) := by
    rw [integral_kummerWeightMeasure, integral_prod Ft hFt_int]
    simp_rw [smul_eq_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hinner : ∫ u in Set.Ioo 0 Z, Ft (s, u) =
        (∫ u in (max t s)..Z, u ^ (-b) * Real.exp u) * (f s * kummerWeight b s) := by
      have hset : (∫ u in Set.Ioo 0 Z, Ft (s, u)) =
          ∫ u in Set.Ioo (max t s) Z, (u ^ (-b) * Real.exp u) * (f s * kummerWeight b s) :=
        setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_left (le_max_of_le_left ht0))
          (fun u hu ↦ ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩) _
      rw [hset, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (max_le ht_mem.2.le hs.2.le),
        intervalIntegral.integral_mul_const]
    rw [hinner, kummerGreenKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht_mem, hs⟩ h]; ring
  have hR : kummerPhi b Z f t = ∫ p : ℝ × ℝ, Ft p ∂(ν.prod ν) := by
    rw [integral_prod_symm Ft hFt_int]
    change _ = ∫ u in Set.Ioo 0 Z, ∫ s in Set.Ioo 0 Z, Ft (s, u)
    have hinner : ∀ u ∈ Set.Ioo 0 Z, ∫ s in Set.Ioo 0 Z, Ft (s, u) =
        if t < u then u ^ (-b) * Real.exp u * kummerAnti b Z f u else 0 := fun u hu ↦ by
      by_cases htu : t < u
      · rw [ite_eq_left htu, kummerAnti_eq_setIntegral f hu.1.le hu.2.le, ← integral_const_mul]
        exact setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_right hu.2.le)
          (fun s hs ↦ ⟨fun h ↦ ⟨hs.1, (le_max_right _ _).trans_lt h⟩, fun h ↦ max_lt htu h.2⟩)
          (fun s ↦ (u ^ (-b) * Real.exp u) * (f s * kummerWeight b s))
      · rw [ite_eq_right htu]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦
          ite_eq_right fun h ↦ htu ((le_max_left _ _).trans_lt h)
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_left ht0)
        (fun u hu ↦ ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩),
      kummerPhi, intervalIntegral.integral_of_le ht_mem.2.le, integral_Ioc_eq_integral_Ioo]
  exact hL.trans hR.symm

private lemma inner_kummerOp_eq {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) :
    ⟪f, kummerOp hb hZ f⟫_ℝ =
      ∫ u in Set.Ioo 0 Z, u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  let ν : Measure ℝ := volume.restrict (Set.Ioo 0 Z)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let G : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < p.2 then (f p.1 * kummerWeight b p.1) *
      (p.2 ^ (-b) * Real.exp p.2 * kummerAnti b Z f p.2) else 0
  have hG_meas : AEStronglyMeasurable G (ν.prod ν) := by
    have hm1 : StronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * kummerWeight b p.1) :=
      (Lp.stronglyMeasurable f).comp_measurable measurable_fst |>.mul
        ((measurable_kummerWeight b).comp measurable_fst).stronglyMeasurable
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        p.2 ^ (-b) * Real.exp p.2 * kummerAnti b Z f p.2) :=
      ((measurable_snd.pow_const _).mul (Real.measurable_exp.comp measurable_snd)).mul
        ((continuous_kummerAnti hb hZ f).measurable.comp measurable_snd)
    exact (hm1.mul hm2.stronglyMeasurable).piecewise
      (measurableSet_lt measurable_fst measurable_snd) stronglyMeasurable_zero
      |>.aestronglyMeasurable
  have hG_int : Integrable G (ν.prod ν) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      have hsub : (fun t ↦ G (t, u)) = (Set.Iio u).indicator
          (fun t ↦ (f t * kummerWeight b t) *
            (u ^ (-b) * Real.exp u * kummerAnti b Z f u)) := by
        ext t; by_cases htu : t < u <;> simp [G, htu]
      rw [hsub]
      exact ((integrableOn_lp_mul_kummerWeight hb hZ f).mul_const _).indicator measurableSet_Iio
    · have hmeas_norm : AEStronglyMeasurable (fun u ↦ ∫ t, ‖G (t, u)‖ ∂ν) ν :=
        AEStronglyMeasurable.integral_prod_right' (AEStronglyMeasurable.prod_swap hG_meas.norm)
      refine Integrable.of_mem_Icc 0 ((‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z)
        hmeas_norm.aemeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hpos : 0 ≤ ∫ t, ‖G (t, u)‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
      have hnorm_eq : ∫ t, ‖G (t, u)‖ ∂ν =
          (u ^ (-b) * Real.exp u * |kummerAnti b Z f u|) *
            ∫ t in Set.Ioo 0 u, |f t| * kummerWeight b t := by
        change ∫ t in Set.Ioo 0 Z, ‖G (t, u)‖ = _
        have hcongr : ∀ t ∈ Set.Ioo 0 Z, ‖G (t, u)‖ = if t < u then
            (u ^ (-b) * Real.exp u * |kummerAnti b Z f u|) * (|f t| * kummerWeight b t)
            else 0 := fun t ht ↦ by
          by_cases htu : t < u
          · dsimp only [G]
            rw [ite_eq_left htu, ite_eq_left htu, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
              abs_mul, abs_of_pos (kummerWeight_pos ht.1),
              abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos (Real.exp_pos _)]
            ring
          · dsimp only [G]; rw [ite_eq_right htu, ite_eq_right htu, norm_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_right hu.2.le)
            (fun t ht ↦ ⟨fun h ↦ ⟨ht.1, h⟩, fun h ↦ h.2⟩),
          ← integral_const_mul]
      have hpow_id : u ^ (-b) * (u ^ (b / 2) * u ^ (b / 2)) = 1 := by
        rw [← Real.rpow_add hu.1, ← Real.rpow_add hu.1]; ring_nf; simp
      have hle : ∫ t, ‖G (t, u)‖ ∂ν ≤ (‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z := by
        rw [hnorm_eq]
        have hb1 := abs_kummerAnti_le hb hZ f hu.1.le hu.2.le
        have hb2 := abs_integral_mul_kummerWeight_le hb hZ f hu.1.le hu.2.le
        have hfac : u ^ (-b) * Real.exp u * |kummerAnti b Z f u| ≤
            u ^ (-b) * Real.exp Z * ((‖f‖ / Real.sqrt b) * u ^ (b / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2.le)
            (Real.rpow_nonneg hu.1.le _)) hb1 (abs_nonneg _)
            (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)
        calc (u ^ (-b) * Real.exp u * |kummerAnti b Z f u|) *
              ∫ t in Set.Ioo 0 u, |f t| * kummerWeight b t
            ≤ (u ^ (-b) * Real.exp Z * ((‖f‖ / Real.sqrt b) * u ^ (b / 2))) *
                ((‖f‖ / Real.sqrt b) * u ^ (b / 2)) :=
              mul_le_mul hfac hb2 (setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
                mul_nonneg (abs_nonneg _) (kummerWeight_nonneg ht.1.le))
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le)
                  (mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
                    (Real.rpow_nonneg hu.1.le _)))
          _ = (‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z * (u ^ (-b) * (u ^ (b / 2) * u ^ (b / 2))) := by
              ring
          _ = (‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z := by rw [hpow_id, mul_one]
      exact ⟨hpos, hle⟩
  have hLHS : ⟪f, kummerOp hb hZ f⟫_ℝ = ∫ p : ℝ × ℝ, G p ∂(ν.prod ν) := by
    rw [L2.inner_def, integral_kummerWeightMeasure]
    simp_rw [smul_eq_mul]
    have hcongr : (fun t ↦ kummerWeight b t * ⟪(f : ℝ → ℝ) t, (kummerOp hb hZ f : ℝ → ℝ) t⟫_ℝ) =ᵐ[
        ν] fun t ↦ (f t * kummerWeight b t) * kummerPhi b Z f t := by
      filter_upwards [ae_kummerWeightMeasure_iff.mp (kummerOp_ae_eq_kummerPhi hb hZ f)] with t ht
      rw [RCLike.inner_apply, conj_trivial, ht]; ring
    rw [integral_congr_ae hcongr, integral_prod G hG_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [kummerPhi, intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_left ht.1.le)
        (fun u hu ↦ ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩)]
  have hRHS : ∫ u in Set.Ioo 0 Z, u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 =
      ∫ p : ℝ × ℝ, G p ∂(ν.prod ν) := by
    rw [integral_prod_symm G hG_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    change _ = ∫ t in Set.Ioo 0 Z, G (t, u)
    conv_lhs =>
      rw [sq, ← mul_assoc]; rhs; rw [kummerAnti_eq_setIntegral f hu.1.le hu.2.le]
    rw [← integral_const_mul, ← setIntegral_Ioo_ite (Set.Ioo_subset_Ioo_right hu.2.le)
      (fun t ht ↦ ⟨fun h ↦ ⟨ht.1, h⟩, fun h ↦ h.2⟩)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    by_cases htu : t < u <;> simp only [G, htu, ↓reduceIte]; ring
  exact hLHS.trans hRHS.symm

private lemma ae_eq_zero_of_forall_Ioc_integral_eq_zero {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h volume) (hIoc : ∀ l u : ℝ, l < u → ∫ s in Set.Ioc l u, h s = 0) :
    h =ᵐ[volume] 0 := by
  let hp : ℝ → ℝ := fun s ↦ max (h s) 0
  let hn : ℝ → ℝ := fun s ↦ max (-h s) 0
  have hp_meas : Measurable hp := hh_meas.max measurable_const
  have hn_meas : Measurable hn := hh_meas.neg.max measurable_const
  have hp_int : Integrable hp volume := hh_int.mono hp_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hn_int : Integrable hn volume := hh_int.mono hn_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  let μp : Measure ℝ := volume.withDensity (fun s ↦ ENNReal.ofReal (hp s))
  let μn : Measure ℝ := volume.withDensity (fun s ↦ ENNReal.ofReal (hn s))
  have : IsFiniteMeasure μp := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_ne_top
  have hμ_eq : μp = μn := Measure.ext_of_Ioc μp μn fun l u hlu ↦ by
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hn_int.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
    have hsub : ∫ s in Set.Ioc l u, hp s - hn s = 0 := by
      have heq : (fun s ↦ hp s - hn s) = h := funext fun s ↦ by
        rcases le_or_gt (h s) 0 with hs | hs
        · simp [hp, hn, max_eq_right hs, max_eq_left (neg_nonneg.mpr hs)]
        · simp [hp, hn, max_eq_left hs.le, max_eq_right (neg_nonpos.mpr hs.le)]
      rw [heq]; exact hIoc l u hlu
    rw [integral_sub hp_int.integrableOn hn_int.integrableOn, sub_eq_zero] at hsub
    rw [hsub]
  have hp_ae : (fun s ↦ ENNReal.ofReal (hp s)) =ᵐ[volume] 0 := by
    let S : Set ℝ := {s | 0 < h s}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hh_meas
    have h0 : μn S = 0 := (withDensity_apply _ hS).trans <|
      (lintegral_eq_zero_iff hn_meas.ennreal_ofReal).mpr <|
        ae_restrict_of_forall_mem hS fun s (hs : 0 < h s) ↦ by
          simp [hn, max_eq_right (neg_nonpos.mpr hs.le)]
    have haeS := (lintegral_eq_zero_iff hp_meas.ennreal_ofReal).mp <|
      (withDensity_apply _ hS).symm.trans ((congrArg (· S) hμ_eq).trans h0)
    filter_upwards [(ae_restrict_iff' hS).mp haeS] with s hs
    by_cases hmem : 0 < h s
    · exact hs hmem
    · simp [hp, max_eq_right (not_lt.mp hmem)]
  have hn_ae : (fun s ↦ ENNReal.ofReal (hn s)) =ᵐ[volume] 0 := by
    let S : Set ℝ := {s | h s < 0}
    have hS : MeasurableSet S := measurableSet_lt hh_meas measurable_const
    have h0 : μp S = 0 := (withDensity_apply _ hS).trans <|
      (lintegral_eq_zero_iff hp_meas.ennreal_ofReal).mpr <|
        ae_restrict_of_forall_mem hS fun s (hs : h s < 0) ↦ by simp [hp, max_eq_right hs.le]
    have haeS := (lintegral_eq_zero_iff hn_meas.ennreal_ofReal).mp <|
      (withDensity_apply _ hS).symm.trans ((congrArg (· S) hμ_eq.symm).trans h0)
    filter_upwards [(ae_restrict_iff' hS).mp haeS] with s hs
    by_cases hmem : h s < 0
    · exact hs hmem
    · simp [hn, max_eq_right (neg_nonpos.mpr (not_lt.mp hmem))]
  filter_upwards [hp_ae, hn_ae] with s hs1 hs2
  exact le_antisymm (by simpa [hp] using hs1) (by simpa [hn] using hs2)

private lemma ker_kummerOp_eq_bot {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) :
    LinearMap.ker (kummerOp hb hZ : Lp ℝ 2 (kummerWeightMeasure b Z) →ₗ[ℝ]
      Lp ℝ 2 (kummerWeightMeasure b Z)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have hinner : ⟪f, kummerOp hb hZ f⟫_ℝ = 0 := by
    rw [show kummerOp hb hZ f = 0 from hf, inner_zero_right]
  rw [inner_kummerOp_eq hb hZ f] at hinner
  have hanti_zero : ∀ u ∈ Set.Ioo 0 Z, kummerAnti b Z f u = 0 := by
    intro u hu
    by_contra hne
    have hcont_g : ContinuousOn (fun x : ℝ ↦ x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2)
        (Set.Ioo 0 Z) :=
      (((continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Set.Ioo 0 Z) ↦
          Or.inl (ne_of_gt hx.1)).mul Real.continuous_exp.continuousOn).mul
        ((continuous_kummerAnti hb hZ f).pow 2).continuousOn)
    have hpos_u : 0 < u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.exp_pos _)) (sq_pos_of_ne_zero hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_g u hu _ (half_pos hpos_u)
    set r : ℝ := min δ (min u (Z - u))
    have hr : 0 < r := lt_min hδ (lt_min hu.1 (sub_pos.mpr hu.2))
    have hsub : Set.Ioo (u - r) (u + r) ⊆ Set.Ioo 0 Z := fun x (hx : x ∈ Set.Ioo (u - r) (u + r)) ↦
      ⟨by linarith [hx.1, (min_le_right δ _).trans (min_le_left u (Z - u))],
       by linarith [hx.2, (min_le_right δ _).trans (min_le_right u (Z - u))]⟩
    have hint_g : IntegrableOn (fun x : ℝ ↦ x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2)
        (Set.Ioo 0 Z) volume := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 Z)) :=
        isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
      refine Integrable.of_mem_Icc 0 ((‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z)
        (hcont_g.aestronglyMeasurable measurableSet_Ioo).aemeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_sq : kummerAnti b Z f x ^ 2 ≤ (‖f‖ / Real.sqrt b) ^ 2 * x ^ b := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_kummerAnti_le hb hZ f hx.1.le hx.2.le) 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (x ^ (b / 2)), ← Real.rpow_mul hx.1.le] at h1
        simpa [show (b / 2) * (2 : ℕ) = b by ring] using h1
      have hpow1 : x ^ (-b) * x ^ b = 1 := by rw [← Real.rpow_add hx.1]; simp
      refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)
        (sq_nonneg _), ?_⟩
      calc x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2
          ≤ x ^ (-b) * Real.exp Z * ((‖f‖ / Real.sqrt b) ^ 2 * x ^ b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2.le)
              (Real.rpow_nonneg hx.1.le _)) hx_sq (sq_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)
        _ = (‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z * (x ^ (-b) * x ^ b) := by ring
        _ = (‖f‖ / Real.sqrt b) ^ 2 * Real.exp Z := by rw [hpow1, mul_one]
    have hlow : (u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 / 2) * (2 * r) ≤
        ∫ x in Set.Ioo 0 Z, x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2 := by
      calc (u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 / 2) * (2 * r)
          = ∫ _ in Set.Ioo (u - r) (u + r),
              (u ^ (-b) * Real.exp u * kummerAnti b Z f u ^ 2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith)]; ring
        _ ≤ ∫ x in Set.Ioo (u - r) (u + r),
              x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioo]))
              (hint_g.mono_set hsub) measurableSet_Ioo fun x hx ↦ ?_
            have hdist : dist x u < δ := by
              rw [Real.dist_eq, abs_lt]
              have hrδ : r ≤ δ := min_le_left _ _
              exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hd := hball x (hsub hx) hdist
            rw [Real.dist_eq, abs_lt] at hd; linarith
        _ ≤ ∫ x in Set.Ioo 0 Z, x ^ (-b) * Real.exp x * kummerAnti b Z f x ^ 2 :=
            setIntegral_mono_set hint_g (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
              mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)
                (sq_nonneg _)) hsub.eventuallySubset
    linarith [mul_pos (half_pos hpos_u) (by linarith : 0 < 2 * r)]
  have hanti_Icc : ∀ u ∈ Set.Icc 0 Z, kummerAnti b Z f u = 0 := by
    intro u hu
    have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ u * (1 - ((n : ℝ) + 2)⁻¹) +
        (Z / 2) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u).mul
        (tendsto_const_nhds (x := (1 : ℝ)).sub ht0)).add
        (tendsto_const_nhds (x := Z / 2).mul ht0)
    refine tendsto_nhds_unique (((continuous_kummerAnti hb hZ f).tendsto u).comp hlim) ?_
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hn_lt : ((n : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine (hanti_zero _ ⟨?_, ?_⟩).symm
    · have : 0 ≤ u * (1 - ((n : ℝ) + 2)⁻¹) := mul_nonneg hu.1 (by linarith)
      linarith [mul_pos (half_pos hZ) hn_pos]
    · calc u * (1 - ((n : ℝ) + 2)⁻¹) + (Z / 2) * ((n : ℝ) + 2)⁻¹
          ≤ Z * (1 - ((n : ℝ) + 2)⁻¹) + (Z / 2) * ((n : ℝ) + 2)⁻¹ := by gcongr; exact hu.2
        _ = Z - (Z / 2) * ((n : ℝ) + 2)⁻¹ := by ring
        _ < Z := by linarith [mul_pos (half_pos hZ) hn_pos]
  let h_ext : ℝ → ℝ := (Set.Ioo 0 Z).indicator (fun s ↦ f s * kummerWeight b s)
  have hh_meas : Measurable h_ext :=
    (((Lp.stronglyMeasurable f).measurable).mul (measurable_kummerWeight b)).indicator
      measurableSet_Ioo
  have hh_int : Integrable h_ext volume :=
    (integrableOn_lp_mul_kummerWeight hb hZ f).integrable_indicator measurableSet_Ioo
  have hIoc_zero : ∀ l u : ℝ, l < u → ∫ s in Set.Ioc l u, h_ext s = 0 := fun l u _ ↦ by
    by_cases hnon : max 0 l < min Z u
    · have hind_eq : (Set.Ioc l u).indicator h_ext =
          (Set.Ioc (max 0 l) (min Z u)).indicator h_ext := by
        ext s
        by_cases hs : s ∈ Set.Ioo 0 Z
        · have heq : s ∈ Set.Ioc l u ↔ s ∈ Set.Ioc (max 0 l) (min Z u) := by
            simp only [Set.mem_Ioc, max_lt_iff, le_min_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1, h1⟩, hs.2.le, h2⟩, fun ⟨⟨_, h1⟩, _, h2⟩ ↦ ⟨h1, h2⟩⟩
          simp [Set.indicator_apply, heq]
        · simp [h_ext, Set.indicator_apply, hs]
      have hsub_eq : ∫ s in (max 0 l)..(min Z u), h_ext s =
          kummerAnti b Z f (min Z u) - kummerAnti b Z f (max 0 l) :=
        (intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
          hh_int.intervalIntegrable hh_int.intervalIntegrable).symm
      rw [← integral_indicator measurableSet_Ioc, hind_eq, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hnon.le, hsub_eq,
        hanti_Icc _ ⟨(le_max_left 0 l).trans hnon.le, min_le_left _ _⟩,
        hanti_Icc _ ⟨le_max_left _ _, (hnon.trans_le (min_le_left _ _)).le⟩, sub_zero]
    · exact setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Set.Ioc l u) ↦ by
        simp only [h_ext, Set.indicator_apply, Set.mem_Ioo]
        split_ifs with h0Z
        · exact False.elim (hnon ((max_lt h0Z.1 hs.1).trans_le (le_min h0Z.2.le hs.2)))
        · rfl
  have hae0 := ae_eq_zero_of_forall_Ioc_integral_eq_zero hh_meas hh_int hIoc_zero
  apply Lp.ext
  have hae_vol : (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae0] with s hs h0
    have h1 : h_ext s = f s * kummerWeight b s := Set.indicator_of_mem hs _
    rw [h0, Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (kummerWeight_pos hs.1).ne'
  exact Filter.EventuallyEq.trans (ae_kummerWeightMeasure_iff.mpr hae_vol)
    (Lp.coeFn_zero ℝ 2 (kummerWeightMeasure b Z)).symm

private lemma backward_gronwall {a b Z δ K : ℝ} (_hδ : 0 < δ) (hδZ : δ < Z) (_hK : 0 ≤ K)
    {h H : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc δ Z))
    (hH_cont : ContinuousOn H (Set.Icc δ Z)) (hhZ : h Z = 0) (hHZ : H Z = 0)
    (hh_deriv : ∀ t ∈ Set.Ioo δ Z, HasDerivAt h (a * t ^ (-b) * Real.exp t * H t) t)
    (hH_deriv : ∀ t ∈ Set.Ioo δ Z, HasDerivAt H (t ^ (b - 1) * Real.exp (-t) * h t) t)
    (hbd : ∀ t ∈ Set.Ioo δ Z,
      |a * t ^ (-b) * Real.exp t| ≤ K ∧ |t ^ (b - 1) * Real.exp (-t)| ≤ K) :
    ∀ t ∈ Set.Icc δ Z, h t = 0 ∧ H t = 0 := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (2 * K * t) * (h t ^ 2 + H t ^ 2)
  have hE_cont : ContinuousOn E (Set.Icc δ Z) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hh_cont.pow 2).add (hH_cont.pow 2))
  have hE_hasDeriv : ∀ t ∈ Set.Ioo δ Z, HasDerivAt E
      (2 * K * Real.exp (2 * K * t) * (h t ^ 2 + H t ^ 2) +
        Real.exp (2 * K * t) * (2 * h t * (a * t ^ (-b) * Real.exp t * H t) +
          2 * H t * (t ^ (b - 1) * Real.exp (-t) * h t))) t := fun t ht ↦ by
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (2 * K * s)) (2 * K * Real.exp (2 * K * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * K)).exp
    exact hd_exp.mul ((((hh_deriv t ht).pow 2).add ((hH_deriv t ht).pow 2)).congr_deriv (by ring))
  have hE_deriv : ∀ t ∈ Set.Ioo δ Z, 0 ≤ deriv E t := fun t ht ↦ by
    rw [(hE_hasDeriv t ht).deriv]
    obtain ⟨hc1, hc2⟩ := hbd t ht
    have hcross : ∀ c : ℝ, |c| ≤ K → |c * (h t * H t)| ≤ K / 2 * (h t ^ 2 + H t ^ 2) := by
      intro c hc
      rw [abs_mul c, abs_mul (h t)]
      calc |c| * (|h t| * |H t|)
          ≤ K * (|h t| * |H t|) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ K / 2 * (h t ^ 2 + H t ^ 2) := by
            nlinarith [sq_nonneg (|h t| - |H t|), sq_abs (h t), sq_abs (H t)]
    have hsum_nn : 0 ≤ 2 * K * (h t ^ 2 + H t ^ 2) +
        2 * (a * t ^ (-b) * Real.exp t * (h t * H t) +
          t ^ (b - 1) * Real.exp (-t) * (h t * H t)) := by
      linarith [(abs_le.mp (hcross _ hc1)).1, (abs_le.mp (hcross _ hc2)).1]
    rw [show 2 * K * Real.exp (2 * K * t) * (h t ^ 2 + H t ^ 2) +
        Real.exp (2 * K * t) * (2 * h t * (a * t ^ (-b) * Real.exp t * H t) +
          2 * H t * (t ^ (b - 1) * Real.exp (-t) * h t)) =
        Real.exp (2 * K * t) * (2 * K * (h t ^ 2 + H t ^ 2) +
          2 * (a * t ^ (-b) * Real.exp t * (h t * H t) +
            t ^ (b - 1) * Real.exp (-t) * (h t * H t))) by ring]
    exact mul_nonneg (Real.exp_pos _).le hsum_nn
  have hE_diff : DifferentiableOn ℝ E (interior (Set.Icc δ Z)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hE_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc δ Z) hE_cont hE_diff
    (by rw [interior_Icc]; exact hE_deriv)
  intro t ht
  have hEZ : E Z = 0 := by simp [E, hhZ, hHZ]
  have hsum0 : h t ^ 2 + H t ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm (hEZ ▸ hmono ht ⟨hδZ.le, le_rfl⟩ ht.2)
      (mul_nonneg (Real.exp_pos _).le (by positivity)))).resolve_left (Real.exp_pos _).ne'
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h t), sq_nonneg (H t)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (h t), sq_nonneg (H t)])⟩

private lemma eq_zero_on_Ioo_of_kummer_system {a b Z : ℝ} (hb : 1 ≤ b) (_hZ : 0 < Z)
    {h H : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ioc 0 Z))
    (hH_cont : ContinuousOn H (Set.Ioc 0 Z)) (hhZ : h Z = 0) (hHZ : H Z = 0)
    (hh_deriv : ∀ t ∈ Set.Ioo 0 Z, HasDerivAt h (a * t ^ (-b) * Real.exp t * H t) t)
    (hH_deriv : ∀ t ∈ Set.Ioo 0 Z, HasDerivAt H (t ^ (b - 1) * Real.exp (-t) * h t) t) :
    ∀ t ∈ Set.Ioo 0 Z, h t = 0 := fun t ht ↦ by
  set K : ℝ := max (|a| * t ^ (-b) * Real.exp Z) (Z ^ (b - 1))
  have hK : 0 ≤ K := le_max_of_le_left
    (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _)) (Real.exp_pos _).le)
  have hsub : Set.Icc t Z ⊆ Set.Ioc 0 Z := fun _ hs ↦ ⟨ht.1.trans_le hs.1, hs.2⟩
  refine (backward_gronwall (a := a) (b := b) (K := K) ht.1 ht.2 hK
    (hh_cont.mono hsub) (hH_cont.mono hsub) hhZ hHZ
    (fun s hs ↦ hh_deriv s ⟨ht.1.trans hs.1, hs.2⟩)
    (fun s hs ↦ hH_deriv s ⟨ht.1.trans hs.1, hs.2⟩) (fun s hs ↦ ?_) t ⟨le_rfl, ht.2.le⟩).1
  have hs0 : 0 < s := ht.1.trans hs.1
  constructor
  · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (Real.exp_pos _)]
    have h1 : s ^ (-b) ≤ t ^ (-b) := Real.rpow_le_rpow_of_nonpos ht.1 hs.1.le (by linarith)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (Real.exp_le_exp.mpr hs.2.le) (Real.exp_pos _).le
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))).trans (le_max_left _ _)
  · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos (Real.exp_pos _)]
    have h1 : s ^ (b - 1) ≤ Z ^ (b - 1) := Real.rpow_le_rpow hs0.le hs.2.le (by linarith)
    exact ((mul_le_of_le_one_right (Real.rpow_nonneg hs0.le _)
      (Real.exp_le_one_iff.mpr (by linarith [hs0]))).trans h1).trans (le_max_right _ _)

private lemma kummerM_deriv_eq_integral {a b t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) :
    t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t =
      a * ∫ s in (0 : ℝ)..t, kummerWeight b s * Real.kummerM a b s := by
  have hb_pos : 0 < b := by linarith
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℝ → ℝ := fun s ↦ s ^ b * Real.exp (-s) * deriv (Real.kummerM a b) s
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hb_pos.le).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      ((Real.contDiff_kummerM a hb_ne).continuous_deriv (by simp)).continuousOn
  have hF_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt F (a * (kummerWeight b s * Real.kummerM a b s)) s := fun s hs ↦ by
    simpa [F, kummerWeight_def, mul_assoc] using
      Real.hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM a hb_pos hs.1
  have hint : IntervalIntegrable (fun s ↦ a * (kummerWeight b s * Real.kummerM a b s))
      volume 0 t :=
    (Continuous.intervalIntegrable (continuous_const.mul
      (((Real.continuous_rpow_const (by linarith)).mul
        (Real.continuous_exp.comp continuous_neg)).mul (Real.continuous_kummerM a hb_ne))) _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hF_cont hF_deriv hint
  rw [intervalIntegral.integral_const_mul, show F 0 = 0 by simp [F, Real.zero_rpow hb_pos.ne'],
    sub_zero] at hftc
  exact hftc.symm

private lemma hasDerivAt_kummerPhi {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (f : Lp ℝ 2 (kummerWeightMeasure b Z)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (kummerPhi b Z f) (-(t ^ (-b) * Real.exp t * kummerAnti b Z f t)) t := by
  have hint : IntervalIntegrable (fun u ↦ u ^ (-b) * Real.exp u * kummerAnti b Z f u)
      volume t Z := by
    refine ContinuousOn.intervalIntegrable ?_
    have hsub : Set.uIcc t Z ⊆ Set.Ioi 0 := fun _ hx ↦ (lt_min ht hZ).trans_le hx.1
    exact (((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (hsub hx).ne').mul
      Real.continuous_exp.continuousOn).mul (continuous_kummerAnti hb hZ f).continuousOn)
  have hmeas_g : Measurable (fun u ↦ u ^ (-b) * Real.exp u * kummerAnti b Z f u) :=
    ((measurable_id.pow_const _).mul Real.measurable_exp).mul
      (continuous_kummerAnti hb hZ f).measurable
  have hcont_g : ContinuousAt (fun u ↦ u ^ (-b) * Real.exp u * kummerAnti b Z f u) t :=
    (((continuousAt_id.rpow_const (Or.inl ht.ne')).mul Real.continuous_exp.continuousAt).mul
      (continuous_kummerAnti hb hZ f).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_left hint
    hmeas_g.stronglyMeasurable.stronglyMeasurableAtFilter hcont_g

private lemma wronskian_at_Z_eq_zero {a b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z) (ha_neg : a < 0)
    (φ : Lp ℝ 2 (kummerWeightMeasure b Z)) {ψ : ℝ → ℝ}
    (hφ_ae_ψ : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)] ψ)
    (hanti_eq : ∀ u, kummerAnti b Z ψ u = kummerAnti b Z φ u)
    (hψ_cont : ContinuousOn ψ (Set.Ioi 0))
    (hψ_deriv : ∀ t, 0 < t → HasDerivAt ψ (a * t ^ (-b) * Real.exp t * kummerAnti b Z ψ t) t)
    (hI_deriv : ∀ t ∈ Set.Ioo 0 Z,
      HasDerivAt (kummerAnti b Z ψ) (t ^ (b - 1) * Real.exp (-t) * ψ t) t) :
    Z ^ b * Real.exp (-Z) *
      (deriv ψ Z * Real.kummerM a b Z - ψ Z * deriv (Real.kummerM a b) Z) = 0 := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hb_pos : 0 < b := by linarith
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let W : ℝ → ℝ := fun t ↦ t ^ b * Real.exp (-t) *
    (deriv ψ t * Real.kummerM a b t - ψ t * deriv (Real.kummerM a b) t)
  have hW_eq_Ioo : ∀ t ∈ Set.Ioi 0,
      W t = a * kummerAnti b Z ψ t * Real.kummerM a b t -
        ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t) := fun t ht ↦ by
    dsimp [W]; rw [(hψ_deriv t ht).deriv]
    have hpow : t ^ b * t ^ (-b) = 1 := by rw [← Real.rpow_add ht]; simp
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    rw [show t ^ b * Real.exp (-t) * (a * t ^ (-b) * Real.exp t * kummerAnti b Z ψ t *
        Real.kummerM a b t - ψ t * deriv (Real.kummerM a b) t) =
      a * (t ^ b * t ^ (-b)) * (Real.exp (-t) * Real.exp t) * kummerAnti b Z ψ t *
        Real.kummerM a b t - ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t) by ring,
      hpow, hexp]; ring
  have hW_const : ∀ t ∈ Set.Ioo 0 Z, W t = W Z := fun t ht ↦ by
    have hW_cont : ContinuousOn W (Set.Icc t Z) := by
      have hsub : Set.Icc t Z ⊆ Set.Ioi 0 := fun _ hs ↦ ht.1.trans_le hs.1
      have hanti_cont : Continuous (kummerAnti b Z ψ) := by
        rw [show kummerAnti b Z ψ = kummerAnti b Z φ from funext hanti_eq]
        exact continuous_kummerAnti hb hZ φ
      exact (((continuousOn_const.mul hanti_cont.continuousOn).mul
          (Real.continuous_kummerM a hb_ne).continuousOn).sub
          ((hψ_cont.mono hsub).mul (((continuousOn_id.rpow_const fun _ hs ↦
            Or.inl (hsub hs).ne').mul (Real.continuous_exp.comp continuous_neg).continuousOn).mul
            ((Real.contDiff_kummerM a hb_ne).continuous_deriv (by simp)).continuousOn))).congr
        fun s hs ↦ hW_eq_Ioo s (hsub hs)
    have hW_deriv : ∀ s ∈ Set.Ioo t Z, HasDerivAt W 0 s := fun s hs ↦ by
      have hs0 : 0 < s := ht.1.trans hs.1
      have hP_d := (hI_deriv s ⟨hs0, hs.2⟩).const_mul a
      have hM_d := ((Real.contDiff_kummerM a hb_ne).differentiable (by simp) s).hasDerivAt
      have hQ_d := Real.hasDerivAt_rpow_mul_exp_neg_mul_deriv_kummerM a hb_pos hs0
      refine (((hP_d.mul hM_d).sub ((hψ_deriv s hs0).mul hQ_d)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs0) fun x hx ↦ hW_eq_Ioo x hx)).congr_deriv
        ?_
      have hpow : s ^ b * s ^ (-b) = 1 := by rw [← Real.rpow_add hs0]; simp
      have hexp : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      rw [show a * (s ^ (b - 1) * Real.exp (-s) * ψ s) * Real.kummerM a b s +
          a * kummerAnti b Z ψ s * deriv (Real.kummerM a b) s -
          (a * s ^ (-b) * Real.exp s * kummerAnti b Z ψ s *
            (s ^ b * Real.exp (-s) * deriv (Real.kummerM a b) s) +
            ψ s * (a * s ^ (b - 1) * Real.exp (-s) * Real.kummerM a b s)) =
        a * kummerAnti b Z ψ s * deriv (Real.kummerM a b) s *
          (1 - (s ^ b * s ^ (-b)) * (Real.exp (-s) * Real.exp s)) by ring, hpow, hexp]; ring
    by_contra hne
    obtain ⟨c, _, hdc⟩ := exists_hasDerivAt_eq_slope W (fun _ ↦ 0) ht.2 hW_cont hW_deriv
    rcases div_eq_zero_iff.mp (hdc : (0 : ℝ) = (W Z - W t) / (Z - t)).symm with hsub | _
    · exact hne (sub_eq_zero.mp hsub).symm
    · linarith [ht.2]
  change W Z = 0
  by_contra hne
  have hlim_anti :
      Tendsto (fun t ↦ a * kummerAnti b Z ψ t * Real.kummerM a b t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (kummerAnti b Z ψ) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hr_tend : Tendsto (fun t : ℝ ↦ (‖φ‖ / Real.sqrt b) * t ^ (b / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h0_rpow : Tendsto (fun t : ℝ ↦ t ^ (b / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (by positivity : b / 2 ≠ 0)] using
            ((Real.continuous_rpow_const (q := b / 2) (by positivity)).tendsto 0).mono_left
              nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds.mul h0_rpow)
      obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr_tend ε hε
      refine ⟨min δ₀ Z, lt_min hδ₀ hZ, fun t ht_gt ht_dist ↦ ?_⟩
      have ht_pos : 0 < t := ht_gt
      have htZ : t < Z := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
        exact ht_dist.trans_le (min_le_right _ _)
      have hbd := hball0 ht_gt (lt_of_lt_of_le ht_dist (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
      rw [Real.dist_eq, sub_zero, hanti_eq t]
      exact (abs_kummerAnti_le hb hZ φ ht_pos.le htZ.le).trans_lt hbd
    have hM0 : Tendsto (Real.kummerM a b) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((Real.continuous_kummerM a hb_ne).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds.mul h0).mul hM0)
  have hdM0 : deriv (Real.kummerM a b) 0 = a / b := by
    rw [Real.deriv_kummerM a hb_ne 0, Real.kummerM_zero_right, mul_one]
  have hlim_dM : Tendsto (fun t ↦ |deriv (Real.kummerM a b) t|) (𝓝[>] 0) (𝓝 |a / b|) := by
    simpa [hdM0] using
      (((Real.contDiff_kummerM a hb_ne).continuous_deriv (by simp)).abs.tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hlim_term : Tendsto (fun t ↦ ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t))
      (𝓝[>] 0) (𝓝 (-W Z)) := by
    have hev : (fun t ↦ ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t)) =ᶠ[
        𝓝[>] 0] fun t ↦ a * kummerAnti b Z ψ t * Real.kummerM a b t - W Z := by
      filter_upwards [Ioo_mem_nhdsGT hZ] with t ht
      rw [← hW_const t ht, hW_eq_Ioo t ht.1]; ring
    simpa using (hlim_anti.sub tendsto_const_nhds).congr' hev.symm
  have hW_pos : 0 < |W Z| := abs_pos.mpr hne
  have h_ab_pos : 0 < |a / b| := abs_pos.mpr (div_ne_zero ha_neg.ne hb_pos.ne')
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hlim_term.eventually (Metric.ball_mem_nhds (-W Z) (half_pos hW_pos))).and
      ((hlim_dM.eventually (Metric.ball_mem_nhds |a / b| h_ab_pos)).and (Ioo_mem_nhdsGT hZ)))
  set δ₁ : ℝ := min (min (δ₀ / 2) Z) 1
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (half_pos hδ₀) hZ) zero_lt_one
  have hδ₁_Z : δ₁ ≤ Z := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_1 : δ₁ ≤ 1 := min_le_right _ _
  set c₀ : ℝ := |W Z| / (4 * |a / b|)
  have hc₀_pos : 0 < c₀ := div_pos hW_pos (by positivity)
  have hψ_lower : ∀ t ∈ Set.Ioo 0 δ₁, c₀ * t ^ (-b) ≤ |ψ t| := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have ht_lt : t < δ₀ / 2 := lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨ht1, ht2, _⟩ := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact lt_trans ht_lt (half_lt_self hδ₀), ht0⟩
    have hterm_ge : |W Z| / 2 ≤ |ψ t| * (t ^ b * Real.exp (-t) * |deriv (Real.kummerM a b) t|) := by
      rw [Real.dist_eq, sub_neg_eq_add] at ht1
      have htri := abs_sub_abs_le_abs_sub (W Z)
        (-(ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t)))
      have habs : |ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t)| =
          |ψ t| * (t ^ b * Real.exp (-t) * |deriv (Real.kummerM a b) t|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
          abs_of_pos (Real.exp_pos _)]
      rw [show |W Z - -(ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t))| =
            |ψ t * (t ^ b * Real.exp (-t) * deriv (Real.kummerM a b) t) + W Z| by congr 1; ring,
        abs_neg, habs] at htri
      linarith
    have hdM_le : |deriv (Real.kummerM a b) t| ≤ 2 * |a / b| := by
      rw [Real.dist_eq] at ht2; linarith [(abs_le.mp ht2.le).2]
    have hprod_le : |W Z| / 2 ≤ |ψ t| * (t ^ b * (2 * |a / b|)) :=
      hterm_ge.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _)
          (Real.exp_le_one_iff.mpr (by linarith [ht0]))) hdM_le (abs_nonneg _)
          (Real.rpow_nonneg ht0.le _))
        (abs_nonneg _))
    have ht_b_pos : 0 < t ^ b := Real.rpow_pos_of_pos ht0 _
    have h1 : |W Z| / 2 / (t ^ b * (2 * |a / b|)) ≤ |ψ t| :=
      (div_le_iff₀ (by positivity)).mpr hprod_le
    have h2 : c₀ * t ^ (-b) = |W Z| / 2 / (t ^ b * (2 * |a / b|)) := by
      rw [Real.rpow_neg ht0.le, div_eq_mul_inv, mul_inv]
      dsimp [c₀]; field_simp [h_ab_pos.ne', ht_b_pos.ne']; ring
    linarith
  set c' : ℝ := c₀ ^ 2 * Real.exp (-Z)
  have hc'_pos : 0 < c' := mul_pos (sq_pos_of_ne_zero hc₀_pos.ne') (Real.exp_pos _)
  have hint_ψsq : IntegrableOn (fun t ↦ ψ t ^ 2 * kummerWeight b t) (Set.Ioo 0 Z) volume := by
    have hmem : MemLp ψ 2 (kummerWeightMeasure b Z) :=
      (Lp.memLp φ).ae_eq (ae_kummerWeightMeasure_iff.mpr hφ_ae_ψ)
    simpa [smul_eq_mul, mul_comm] using integrable_kummerWeightMeasure_iff.mp
      (((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
        (Filter.Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs, sq_abs]))
  set M : ℝ := (∫ t in Set.Ioo 0 Z, ψ t ^ 2 * kummerWeight b t) / c' + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∫ t in Set.Ioo 0 Z, ψ t ^ 2 * kummerWeight b t :=
      setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
        mul_nonneg (sq_nonneg _) (kummerWeight_nonneg ht.1.le)
    positivity
  set ε : ℝ := δ₁ * Real.exp (-M)
  have hε_pos : 0 < ε := mul_pos hδ₁_pos (Real.exp_pos _)
  have hε_lt : ε < δ₁ := by
    have : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith); nlinarith
  have hsub : Set.Ioo ε δ₁ ⊆ Set.Ioo 0 Z := fun t ht ↦ ⟨hε_pos.trans ht.1, ht.2.trans_le hδ₁_Z⟩
  have hbig : M * c' ≤ ∫ t in Set.Ioo 0 Z, ψ t ^ 2 * kummerWeight b t := by
    have hlog : ∫ t in ε..δ₁, c' * t⁻¹ = M * c' := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε_pos hδ₁_pos,
        show δ₁ / ε = Real.exp M by dsimp [ε]; rw [Real.exp_neg]; field_simp [hδ₁_pos.ne'],
        Real.log_exp]; ring
    rw [← hlog, intervalIntegral.integral_of_le hε_lt.le, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on ?_ (hint_ψsq.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_).trans
      (setIntegral_mono_set hint_ψsq (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        mul_nonneg (sq_nonneg _) (kummerWeight_nonneg ht.1.le)) hsub.eventuallySubset)
    · exact ((continuousOn_const.mul (continuousOn_inv₀.mono
        fun t (ht : t ∈ Set.Icc ε δ₁) ↦
          (hε_pos.trans_le ht.1).ne')).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · have ht0 : 0 < t := hε_pos.trans ht.1
      have hψsq : c₀ ^ 2 * t ^ (-(2 * b)) ≤ ψ t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) (hψ_lower t ⟨ht0, ht.2⟩) 2
        rw [mul_pow, ← Real.rpow_natCast (t ^ (-b)), ← Real.rpow_mul ht0.le, sq_abs,
          show (-b) * ((2 : ℕ) : ℝ) = -(2 * b) by ring] at h1
        exact h1
      have hpow_comb : t ^ (-(2 * b)) * t ^ (b - 1) = t ^ (-b - 1) := by
        rw [← Real.rpow_add ht0]; ring_nf
      have hpow_inv : t⁻¹ ≤ t ^ (-b - 1) := by
        rw [← Real.rpow_neg_one t]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 (ht.2.le.trans hδ₁_1) (by linarith)
      calc c' * t⁻¹ ≤ c' * t ^ (-b - 1) := mul_le_mul_of_nonneg_left hpow_inv hc'_pos.le
        _ = c₀ ^ 2 * t ^ (-(2 * b)) * (t ^ (b - 1) * Real.exp (-Z)) := by
            dsimp [c']; rw [← hpow_comb]; ring
        _ ≤ ψ t ^ 2 * (t ^ (b - 1) * Real.exp (-t)) :=
            mul_le_mul hψsq (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [ht.2.le.trans hδ₁_Z]))
              (Real.rpow_nonneg ht0.le _)) (by positivity) (by positivity)
        _ = ψ t ^ 2 * kummerWeight b t := by rw [kummerWeight_def]
  have hcontra : M ≤ (∫ t in Set.Ioo 0 Z, ψ t ^ 2 * kummerWeight b t) / c' :=
    (le_div_iff₀ hc'_pos).mpr hbig
  dsimp [M] at hcontra; linarith

private lemma eigenvector_kummerOp_eq_smul_kummerM {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    {φ : Lp ℝ 2 (kummerWeightMeasure b Z)} {ν : ℝ} (hν : ν ≠ 0) (hφ : φ ≠ 0)
    (heig : kummerOp hb hZ φ = ν • φ) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (c : ℝ),
      φ = c • (memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ).toLp
        (Real.kummerM (Real.kummerParamRoot b m Z) b) := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hb_pos : 0 < b := by linarith
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hν_pos : 0 < ν := by
    have h1 : ⟪φ, kummerOp hb hZ φ⟫_ℝ = ν * ‖φ‖ ^ 2 := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [inner_kummerOp_eq hb hZ φ] at h1
    have h2 : 0 ≤ ν * ‖φ‖ ^ 2 := by
      rw [← h1]
      exact setIntegral_nonneg measurableSet_Ioo fun _ hu ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le) (sq_nonneg _)
    have hnorm_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hφ)
    exact lt_of_le_of_ne (by nlinarith) hν.symm
  set a : ℝ := -ν⁻¹
  have ha_neg : a < 0 := neg_lt_zero.mpr (inv_pos.mpr hν_pos)
  let ψ : ℝ → ℝ := fun t ↦ ν⁻¹ * kummerPhi b Z φ t
  have hφ_ae_ψ : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)] ψ := by
    have hsm : φ = ν⁻¹ • kummerOp hb hZ φ := by rw [heig, smul_smul, inv_mul_cancel₀ hν, one_smul]
    have hcoe := Lp.coeFn_smul ν⁻¹ (kummerOp hb hZ φ)
    rw [← hsm] at hcoe
    exact ae_kummerWeightMeasure_iff.mp
      (hcoe.trans ((kummerOp_ae_eq_kummerPhi hb hZ φ).mono fun t ht ↦ by dsimp [ψ]; rw [ht]))
  have hanti_eq : ∀ u : ℝ, kummerAnti b Z ψ u = kummerAnti b Z φ u := fun u ↦ by
    rw [kummerAnti, kummerAnti]
    refine intervalIntegral.integral_congr_ae ?_
    have hcongr : (Set.Ioo 0 Z).indicator (fun s ↦ ψ s * kummerWeight b s) =ᵐ[volume]
        (Set.Ioo 0 Z).indicator (fun s ↦ φ s * kummerWeight b s) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hφ_ae_ψ] with s hs
      by_cases hmem : s ∈ Set.Ioo 0 Z <;> simp [hmem, hs]
    exact hcongr.mono fun _ h _ ↦ h
  have hψZ : ψ Z = 0 := by simp [ψ, kummerPhi]
  have hψ_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt ψ (a * t ^ (-b) * Real.exp t * kummerAnti b Z ψ t) t := fun t ht ↦
    ((hasDerivAt_kummerPhi hb hZ φ ht).const_mul ν⁻¹).congr_deriv
      (by rw [hanti_eq t]; dsimp [a]; ring)
  have hψ_cont : ContinuousOn ψ (Set.Ioi 0) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hI_deriv : ∀ t ∈ Set.Ioo 0 Z,
      HasDerivAt (kummerAnti b Z ψ) (t ^ (b - 1) * Real.exp (-t) * ψ t) t := fun t ht ↦ by
    have hint : IntervalIntegrable
        ((Set.Ioo 0 Z).indicator (fun s ↦ ψ s * kummerWeight b s)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
      have hcongr : (Set.Ioo 0 Z).indicator (fun s ↦ ψ s * kummerWeight b s) =ᵐ[
          volume.restrict (Set.Ioo 0 t)] fun s ↦ φ s * kummerWeight b s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2.le) hφ_ae_ψ]
          with s (hs : s ∈ Set.Ioo 0 t) hs_eq
        rw [Set.indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Set.Ioo 0 Z), hs_eq]
      exact ((integrableOn_lp_mul_kummerWeight hb hZ φ).mono_set
        (Set.Ioo_subset_Ioo_right ht.2.le)).congr_fun_ae hcongr.symm
    have hcon : ContinuousOn
        ((Set.Ioo 0 Z).indicator (fun s ↦ ψ s * kummerWeight b s)) (Set.Ioo 0 Z) := by
      refine (hψ_cont.mono Set.Ioo_subset_Ioi_self |>.mul
        ((continuousOn_id.rpow_const (p := b - 1)
          fun (x : ℝ) (hx : x ∈ Set.Ioo 0 Z) ↦ Or.inl hx.1.ne').mul
          (Real.continuous_exp.comp continuous_neg).continuousOn)).congr fun s hs ↦ ?_
      rw [Set.indicator_of_mem hs, kummerWeight_def]; rfl
    refine (intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcon t ht)
      (hcon.continuousAt (isOpen_Ioo.mem_nhds ht))).congr_deriv ?_
    rw [Set.indicator_of_mem ht, kummerWeight_def]; ring
  have hWZ := wronskian_at_Z_eq_zero hb hZ ha_neg φ hφ_ae_ψ hanti_eq hψ_cont hψ_deriv hI_deriv
  have hanti_cont : Continuous (kummerAnti b Z ψ) := by
    rw [show kummerAnti b Z ψ = kummerAnti b Z φ from funext hanti_eq]
    exact continuous_kummerAnti hb hZ φ
  have hdψZ_ne : deriv ψ Z ≠ 0 := by
    intro hd0
    have hdZ := (hψ_deriv Z hZ).deriv; rw [hd0] at hdZ
    have hIZ : kummerAnti b Z ψ Z = 0 := (mul_eq_zero.mp hdZ.symm).resolve_left
      (mul_ne_zero (mul_ne_zero ha_neg.ne (Real.rpow_pos_of_pos hZ _).ne') (Real.exp_pos _).ne')
    have hψ_zero : ∀ t ∈ Set.Ioo 0 Z, ψ t = 0 :=
      eq_zero_on_Ioo_of_kummer_system (a := a) (b := b) hb hZ
        (hψ_cont.mono Set.Ioc_subset_Ioi_self) hanti_cont.continuousOn hψZ hIZ
        (fun s hs ↦ hψ_deriv s hs.1) hI_deriv
    refine hφ (Lp.ext ?_)
    have hae : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_ae_ψ] with t ht hpt
      rw [hpt, hψ_zero t ht]; rfl
    exact Filter.EventuallyEq.trans (ae_kummerWeightMeasure_iff.mpr hae)
      (Lp.coeFn_zero ℝ 2 (kummerWeightMeasure b Z)).symm
  have hM_root : Real.kummerM a b Z = 0 := by
    rw [hψZ, zero_mul, sub_zero] at hWZ
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hWZ).resolve_left
      (mul_ne_zero (Real.rpow_pos_of_pos hZ _).ne' (Real.exp_pos _).ne'))).resolve_left hdψZ_ne
  obtain ⟨m, hm, ha_eq⟩ :=
    (Real.kummerM_eq_zero_iff_exists_kummerParamRoot a hb_pos hZ).mp hM_root
  have hdM_ne : deriv (Real.kummerM a b) Z ≠ 0 :=
    Real.deriv_kummerM_ne_zero_of_eq_zero hb_pos hZ hM_root
  let c₁ : ℝ := deriv (Real.kummerM a b) Z
  let c₂ : ℝ := deriv ψ Z
  let h : ℝ → ℝ := fun t ↦ c₁ * ψ t - c₂ * Real.kummerM a b t
  let H : ℝ → ℝ := fun t ↦ c₁ * kummerAnti b Z ψ t -
    c₂ * ∫ s in (0 : ℝ)..t, kummerWeight b s * Real.kummerM a b s
  have hHZ : H Z = 0 := by
    have h1 : a * Z ^ (-b) * Real.exp Z * kummerAnti b Z ψ Z = c₂ := (hψ_deriv Z hZ).deriv.symm
    have h2 : a * Z ^ (-b) * Real.exp Z *
        ∫ s in (0 : ℝ)..Z, kummerWeight b s * Real.kummerM a b s = c₁ := by
      have hkm := kummerM_deriv_eq_integral (a := a) hb hZ
      have hpow : Z ^ (-b) * Z ^ b = 1 := by rw [← Real.rpow_add hZ]; simp
      have hexp : Real.exp Z * Real.exp (-Z) = 1 := by rw [← Real.exp_add]; simp
      rw [show a * Z ^ (-b) * Real.exp Z *
          ∫ s in (0 : ℝ)..Z, kummerWeight b s * Real.kummerM a b s =
          (Z ^ (-b) * Real.exp Z) *
            (a * ∫ s in (0 : ℝ)..Z, kummerWeight b s * Real.kummerM a b s) by ring,
        ← hkm,
        show (Z ^ (-b) * Real.exp Z) * (Z ^ b * Real.exp (-Z) * c₁) =
          (Z ^ (-b) * Z ^ b) * (Real.exp Z * Real.exp (-Z)) * c₁ by ring,
        hpow, hexp]; ring
    exact (mul_eq_zero.mp (by dsimp [H]; linear_combination c₁ * h1 - c₂ * h2 :
        a * Z ^ (-b) * Real.exp Z * H Z = 0)).resolve_left
      (mul_ne_zero (mul_ne_zero ha_neg.ne (Real.rpow_pos_of_pos hZ _).ne') (Real.exp_pos _).ne')
  have hcont_km : Continuous (fun s ↦ kummerWeight b s * Real.kummerM a b s) :=
    ((Real.continuous_rpow_const (by linarith)).mul (Real.continuous_exp.comp continuous_neg)).mul
      (Real.continuous_kummerM a hb_ne)
  have hh_eq_zero : ∀ t ∈ Set.Ioo 0 Z, h t = 0 :=
    eq_zero_on_Ioo_of_kummer_system (a := a) (b := b) (h := h) (H := H) hb hZ
      ((hψ_cont.mono Set.Ioc_subset_Ioi_self).const_mul c₁ |>.sub
        ((Real.continuous_kummerM a hb_ne).continuousOn.const_mul c₂))
      ((hanti_cont.continuousOn.const_mul c₁).sub
        ((intervalIntegral.continuous_primitive (fun _ _ ↦ hcont_km.intervalIntegrable _ _)
          0).continuousOn.const_mul c₂))
      (by simp [h, hψZ, hM_root]) hHZ
      (fun s hs ↦ by
        have hdM_s : HasDerivAt (Real.kummerM a b)
            (a * s ^ (-b) * Real.exp s *
              ∫ r in (0 : ℝ)..s, kummerWeight b r * Real.kummerM a b r) s := by
          have hkm := kummerM_deriv_eq_integral (a := a) hb hs.1
          have hpow : s ^ (-b) * s ^ b = 1 := by rw [← Real.rpow_add hs.1]; simp
          have hexp : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
          refine (((Real.hasDerivAt_kummerM a hb_ne s).differentiableAt).hasDerivAt).congr_deriv ?_
          calc deriv (Real.kummerM a b) s
              = (s ^ (-b) * s ^ b) * (Real.exp s * Real.exp (-s)) *
                  deriv (Real.kummerM a b) s := by rw [hpow, hexp]; ring
            _ = s ^ (-b) * Real.exp s *
                  (s ^ b * Real.exp (-s) * deriv (Real.kummerM a b) s) := by ring
            _ = a * s ^ (-b) * Real.exp s *
                  ∫ r in (0 : ℝ)..s, kummerWeight b r * Real.kummerM a b r := by rw [hkm]; ring
        have hsub := ((hψ_deriv s hs.1).const_mul c₁).fun_sub (hdM_s.const_mul c₂)
        change HasDerivAt h _ s at hsub
        exact hsub.congr_deriv (by dsimp [H]; ring))
      (fun s hs ↦ by
        have hdM_int := intervalIntegral.integral_hasDerivAt_right
          (hcont_km.intervalIntegrable (0 : ℝ) s)
          hcont_km.stronglyMeasurable.stronglyMeasurableAtFilter hcont_km.continuousAt
        have hsub := ((hI_deriv s hs).const_mul c₁).fun_sub (hdM_int.const_mul c₂)
        change HasDerivAt H _ s at hsub
        exact hsub.congr_deriv (by rw [kummerWeight_def]; dsimp [h]; ring))
  refine ⟨m, hm, c₂ / c₁, Lp.ext ?_⟩
  have hmem := memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ
  have hae1 : (((c₂ / c₁) • hmem.toLp (Real.kummerM (Real.kummerParamRoot b m Z) b) :
      Lp ℝ 2 (kummerWeightMeasure b Z)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)]
      fun t ↦ (c₂ / c₁) * Real.kummerM a b t := by
    filter_upwards [ae_kummerWeightMeasure_iff.mp (Lp.coeFn_smul (c₂ / c₁)
      (hmem.toLp (Real.kummerM (Real.kummerParamRoot b m Z) b))),
      ae_kummerWeightMeasure_iff.mp hmem.coeFn_toLp] with t hsm hto
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto, ha_eq]
  have hae2 : (φ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Z)]
      fun t ↦ (c₂ / c₁) * Real.kummerM a b t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_ae_ψ] with t ht hpt
    have h0 : c₁ * ψ t = c₂ * Real.kummerM a b t := sub_eq_zero.mp (hh_eq_zero t ht)
    have hc₁ : c₁ ≠ 0 := hdM_ne
    rw [hpt, show (c₂ / c₁) * Real.kummerM a b t = (c₂ * Real.kummerM a b t) / c₁ by ring,
      ← h0, mul_div_cancel_left₀ _ hc₁]
  exact ae_kummerWeightMeasure_iff.mpr (hae2.trans hae1.symm)

/-- Completeness of `{Real.kummerM (Real.kummerParamRoot b m Z) b}` in
`L²(kummerWeightMeasure b Z)`. -/
theorem eq_zero_of_forall_inner_kummerM_eq_zero {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    (u : Lp ℝ 2 (kummerWeightMeasure b Z))
    (hu : ∀ m : ℕ, 1 ≤ m →
      ⟪(memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ).toLp
        (Real.kummerM (Real.kummerParamRoot b m Z) b), u⟫_ℝ = 0) :
    u = 0 := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  obtain ⟨s, bhb, nu, hbhb, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_kummerOp hb hZ) (isSymmetric_kummerOp hb hZ) (ker_kummerOp_eq_bot hb hZ)
  have hrepr : ∀ x : s, bhb.repr u x = 0 := fun x ↦ by
    rw [bhb.repr_apply_apply]
    have hx_eig : kummerOp hb hZ (bhb x) = nu x • bhb x := by
      have hmem := (hev x).1
      rw [Module.End.mem_eigenspace_iff] at hmem; simpa [hbhb] using hmem
    have hx_ne : bhb x ≠ 0 := by simpa [hbhb] using (hev x).2
    obtain ⟨m, hm, c, hcm⟩ := eigenvector_kummerOp_eq_smul_kummerM hb hZ (hnu_ne x) hx_ne hx_eig
    rw [hcm, inner_smul_left, RCLike.conj_to_real, hu m hm, mul_zero]
  exact bhb.repr.injective (by ext x; simpa using hrepr x)

/-- Complex-valued `L²` completeness of `{Real.kummerM (Real.kummerParamRoot b m Z) b}` under the
weight `kummerWeight b`. -/
theorem eq_zero_ae_of_forall_setIntegral_kummerM_mul_eq_zero {b Z : ℝ} (hb : 1 ≤ b) (hZ : 0 < Z)
    {g : ℝ → ℂ} (hg : MemLp g 2 (kummerWeightMeasure b Z))
    (hort : ∀ m : ℕ, 1 ≤ m →
      ∫ t in Set.Ioo 0 Z,
        (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t : ℂ) * g t = 0) :
    g =ᵐ[volume.restrict (Set.Ioo 0 Z)] 0 := by
  have : IsFiniteMeasure (kummerWeightMeasure b Z) := isFiniteMeasure_kummerWeightMeasure hb hZ
  have hint_prod : ∀ m : ℕ, 1 ≤ m →
      IntegrableOn (fun t ↦
        (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t : ℂ) * g t)
        (Set.Ioo 0 Z) volume := fun m _ ↦ by
    have hm1 := memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ
    have hmul : MemLp (fun t ↦ Real.kummerM (Real.kummerParamRoot b m Z) b t • g t) 1
        (kummerWeightMeasure b Z) := hm1.smul hg (p := 2) (q := 2) (r := 1)
    have hint_mu : Integrable (fun t ↦ (Real.kummerM (Real.kummerParamRoot b m Z) b t : ℂ) * g t)
        (kummerWeightMeasure b Z) :=
      (memLp_one_iff_integrable.mp hmul).congr (Filter.Eventually.of_forall fun t ↦ by
        simp [Complex.real_smul])
    refine (integrable_kummerWeightMeasure_iff.mp hint_mu).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioo
    simp [Complex.real_smul]; ring
  have hproj0 : ∀ (L : ℂ →L[ℝ] ℝ), (fun t ↦ L (g t)) =ᵐ[volume.restrict (Set.Ioo 0 Z)] 0 := by
    intro L
    have hgL : MemLp (fun t ↦ L (g t)) 2 (kummerWeightMeasure b Z) := L.comp_memLp' hg
    have hLp0 : hgL.toLp (fun t ↦ L (g t)) = 0 := by
      refine eq_zero_of_forall_inner_kummerM_eq_zero hb hZ _ fun m hm ↦ ?_
      have h1 : ⟪(memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ).toLp
          (Real.kummerM (Real.kummerParamRoot b m Z) b), hgL.toLp (fun t ↦ L (g t))⟫_ℝ =
          ∫ t in Set.Ioo 0 Z, Real.kummerM (Real.kummerParamRoot b m Z) b t *
            kummerWeight b t * L (g t) := by
        rw [L2.inner_def, integral_kummerWeightMeasure]
        simp_rw [smul_eq_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_kummerWeightMeasure_iff.mp
          (memLp_kummerM_kummerWeightMeasure (Real.kummerParamRoot b m Z) hb hZ).coeFn_toLp,
          ae_kummerWeightMeasure_iff.mp hgL.coeFn_toLp] with t h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      rw [h1]
      calc ∫ t in Set.Ioo 0 Z, Real.kummerM (Real.kummerParamRoot b m Z) b t *
            kummerWeight b t * L (g t)
          = ∫ t in Set.Ioo 0 Z, L ((Real.kummerM (Real.kummerParamRoot b m Z) b t *
              kummerWeight b t : ℂ) * g t) :=
            setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
              rw [show (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t : ℂ) *
                g t = (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t) • g t by
                  rw [Complex.real_smul]; push_cast; rfl,
                L.map_smul, smul_eq_mul]
        _ = L (∫ t in Set.Ioo 0 Z,
              (Real.kummerM (Real.kummerParamRoot b m Z) b t * kummerWeight b t : ℂ) * g t) :=
            L.integral_comp_comm (hint_prod m hm)
        _ = 0 := by rw [hort m hm, map_zero]
    exact ae_kummerWeightMeasure_iff.mp (Filter.EventuallyEq.trans hgL.coeFn_toLp.symm
      (by rw [hLp0]; exact Lp.coeFn_zero _ _ _))
  filter_upwards [hproj0 Complex.reCLM, hproj0 Complex.imCLM] with t ht1 ht2
  exact Complex.ext ht1 ht2

end Papers.arxiv_2402_01474
