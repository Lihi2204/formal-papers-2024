module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3RobinExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Section 3 (Part III-C): Abel–Volterra Boundary Density and General Robin Heat Solution

This module constructs the global Hopf–Cole heat solution `robinHeatSolution k j u₀ u_b ε`
solving `w_t = ε w_{xx}` on the quarter-plane `x > 0, t > 0` with initial datum
`w(x, 0) = initialHeatExtension k j u₀ ε x` and Robin boundary condition
`2 ε w_x(0+, t) + (u_b(t) - (-1)^{j+1} k) w(0, t) = 0` (`main.tex`, Section 3, lines 734–758).

1. **Abel–Volterra boundary density `robinBoundaryDensity`**:
   Existence and uniqueness on `[0, T]` via singular Volterra Picard iteration and
   `SingularGronwall`, yielding a global continuous solution on `[0, ∞)`.
2. **General Hopf–Cole Robin heat solution `robinHeatSolution`**:
   Continuity on `[0, ∞)^2`, initial data, `C^4` heat-equation regularity on `quarterPlane`,
   exponential growth bounds for `w` and `w_x`, joint and one-sided Robin boundary limits at
   `x = 0+`, positivity and gradient bound for `initialNeumannHeatSol`, and `t → 0+` layer decay.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

/-! ### 1. Singular Abel–Volterra boundary integral equation and global density -/

theorem halfLineHeatKernel_zero_eq {ε r : ℝ} (hε : 0 ≤ ε) :
    halfLineHeatKernel ε 0 r = (Real.sqrt (4 * Real.pi * ε))⁻¹ / Real.sqrt r := by
  rw [halfLineHeatKernel_def, show -(0 : ℝ) ^ 2 / (4 * ε * r) = 0 by simp, Real.exp_zero,
    mul_one, show 4 * Real.pi * ε * r = (4 * Real.pi * ε) * r by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi * ε), mul_inv_rev, div_eq_mul_inv, mul_comm]

theorem clampedHeatTimeKernel_zero_eq {ε r : ℝ} (hr : 0 ≤ r) :
    clampedHeatTimeKernel ε 0 r = halfLineHeatKernel ε 0 r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [clampedHeatTimeKernel_of_nonpos le_rfl, halfLineHeatKernel_def]; simp
  · exact clampedHeatTimeKernel_of_pos hr_pos

theorem boundaryLayerPotential_zero_eq_integral {ε : ℝ} (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    boundaryLayerPotential ε h 0 t =
      ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h s := by
  rw [boundaryLayerPotential_def]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [Set.uIoc_of_le ht] at hs
  rw [clampedHeatTimeKernel_zero_eq (sub_nonneg.mpr hs.2)]

private lemma intervalIntegrable_halfLineHeatKernel_zero_mul {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 t)) :
    IntervalIntegrable (fun s : ℝ ↦ halfLineHeatKernel ε 0 (t - s) * h s) volume 0 t := by
  let c : ℝ := (Real.sqrt (4 * Real.pi * ε))⁻¹
  have hc : 0 ≤ c := by positivity
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hh.norm
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioc 0 t)) :=
    (hh.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegrable_div_sqrt_sub_of_bounded (B := c * ‖h s₀‖) ht
    (hmeas.const_mul c) fun s hs ↦ by
      rw [norm_mul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hs₀ (Ioc_subset_Icc_self hs)) hc).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun s hs ↦ ?_
  rw [uIoc_of_le ht] at hs
  rw [halfLineHeatKernel_zero_eq hε.le]; dsimp only [c]; ring

private lemma integral_halfLineHeatKernel_zero_sub {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc 0 r)) (hf₂ : ContinuousOn f₂ (Icc 0 r)) :
    (∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * f₁ s) -
      (∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * f₂ s) =
      ∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * (f₁ s - f₂ s) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_halfLineHeatKernel_zero_mul hε hr hf₁)
    (intervalIntegrable_halfLineHeatKernel_zero_mul hε hr hf₂)]
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun s _ ↦ by ring)

private lemma intervalIntegrable_div_sqrt_sub_of_continuous {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 r)) :
    IntervalIntegrable (fun s ↦ g s / Real.sqrt (r - s)) volume 0 r := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) hg.norm
  exact intervalIntegrable_div_sqrt_sub_of_bounded hr
    ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    fun s hs ↦ hs₀ (Ioc_subset_Icc_self hs)

private lemma intervalIntegrable_div_sqrt_sub_of_monotone {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Icc 0 r, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc 0 r)) :
    IntervalIntegrable (fun s ↦ g s / Real.sqrt (r - s)) volume 0 r :=
  intervalIntegrable_div_sqrt_sub_of_bounded (B := g r) hr
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      ((hg_mono.mono (by rw [uIcc_of_le hr])).intervalIntegrable)).aestronglyMeasurable)
    fun s hs ↦ by
      rw [Real.norm_of_nonneg (hg_nn s ⟨hs.1.le, hs.2⟩)]
      exact hg_mono ⟨hs.1.le, hs.2⟩ ⟨hr, le_rfl⟩ hs.2

private lemma abs_integral_halfLineHeatKernel_zero_mul_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 r))
    (hi_g : IntervalIntegrable (fun s ↦ g s / Real.sqrt (r - s)) volume 0 r)
    (hfg : ∀ s ∈ Icc 0 r, |f s| ≤ g s) :
    |∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * f s| ≤
      (Real.sqrt (4 * Real.pi * ε))⁻¹ * ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) := by
  have hi_f := intervalIntegrable_div_sqrt_sub_of_continuous hr hf.norm
  have hrew : (fun s : ℝ ↦ |halfLineHeatKernel ε 0 (r - s) * f s|) =
      fun s ↦ (Real.sqrt (4 * Real.pi * ε))⁻¹ * (|f s| / Real.sqrt (r - s)) := by
    ext s; rw [abs_mul, halfLineHeatKernel_zero_eq hε.le, abs_div,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _)]; ring
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
  simp only [Real.norm_eq_abs, hrew, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr hi_f hi_g fun s hs ↦
    div_le_div_of_nonneg_right (hfg s hs) (Real.sqrt_nonneg _)) (by positivity)

private lemma beta_bound_on_Icc {k T : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    (hT : 0 ≤ T) : ∃ B ≥ 0, ∀ t ∈ Icc 0 T, |shiftedBurgersVel k j (u_b t)| ≤ B := by
  have hcont : Continuous (fun t ↦ shiftedBurgersVel k j (u_b t)) := by
    simp only [shiftedBurgersVel_def]; exact hub.sub continuous_const
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcont.continuousOn.norm
  exact ⟨‖shiftedBurgersVel k j (u_b t₀)‖, norm_nonneg _, fun t ht ↦ ht₀ ht⟩

private lemma abs_beta_mul_integral_kernel_le {k ε B_β r t T : ℝ} {j : ℕ} {u_b f g : ℝ → ℝ}
    (hε : 0 < ε) (hB_β : 0 ≤ B_β) (hβ : |shiftedBurgersVel k j (u_b r)| ≤ B_β)
    (hr : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ T) (hf : ContinuousOn f (Icc 0 r))
    (hg_nn : ∀ s ∈ Icc 0 T, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc 0 T))
    (hfg : ∀ s ∈ Icc 0 r, |f s| ≤ g s) :
    |shiftedBurgersVel k j (u_b r) * ∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * f s| ≤
      (B_β * (Real.sqrt (4 * Real.pi * ε))⁻¹) * ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s) := by
  have hrT := hrt.trans htT
  have hint := abs_integral_halfLineHeatKernel_zero_mul_le hε hr hf
    (intervalIntegrable_div_sqrt_sub_of_monotone hr (fun s hs ↦ hg_nn s ⟨hs.1, hs.2.trans hrT⟩)
      (hg_mono.mono (Icc_subset_Icc_right hrT))) hfg
  have hshift := integral_inv_sqrt_mul_le_of_monotone hg_nn hg_mono hr hrt htT
  rw [abs_mul]
  calc |shiftedBurgersVel k j (u_b r)| * _
      ≤ B_β * ((Real.sqrt (4 * Real.pi * ε))⁻¹ * ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s)) :=
        mul_le_mul hβ hint (abs_nonneg _) hB_β
    _ = (B_β * (Real.sqrt (4 * Real.pi * ε))⁻¹) * ∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hshift (by positivity)

/-- Uniqueness of continuous solutions to the Abel–Volterra boundary integral equation on `[0, T]`
via `eq_zero_of_le_mul_integral_div_sqrt`. -/
theorem abelVolterra_unique_on_Icc {k : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ} (hub : Continuous u_b)
    {ε T : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 T)) (hh₂ : ContinuousOn h₂ (Icc 0 T))
    (heq₁ : ∀ t ∈ Icc 0 T,
      h₁ t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h₁ s)
    (heq₂ : ∀ t ∈ Icc 0 T,
      h₂ t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h₂ s) :
    ∀ t ∈ Icc 0 T, h₁ t = h₂ t := by
  obtain ⟨B_β, hB_β, hβ_le⟩ := beta_bound_on_Icc (k := k) (j := j) hub hT
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hh₁.sub hh₂).norm
  let f : ℝ → ℝ := fun t ↦ |h₁ t - h₂ t|
  let C : ℝ := B_β * (Real.sqrt (4 * Real.pi * ε))⁻¹
  have hf_int : IntervalIntegrable f volume 0 T :=
    ((hh₁.sub hh₂).norm.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hf_ineq : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) := by
    intro t ht
    have hsub := integral_halfLineHeatKernel_zero_sub hε ht.1
      (hh₁.mono (Icc_subset_Icc_right ht.2)) (hh₂.mono (Icc_subset_Icc_right ht.2))
    have hdiff : h₁ t - h₂ t = shiftedBurgersVel k j (u_b t) *
        ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * (h₁ s - h₂ s) := by
      rw [heq₁ t ht, heq₂ t ht, ← hsub]; ring
    have hnorm := abs_integral_halfLineHeatKernel_zero_mul_le hε ht.1
      ((hh₁.sub hh₂).mono (Icc_subset_Icc_right ht.2))
      (intervalIntegrable_div_sqrt_sub_of_continuous ht.1
        ((hh₁.sub hh₂).norm.mono (Icc_subset_Icc_right ht.2))) fun _ _ ↦ le_rfl
    calc f t = |shiftedBurgersVel k j (u_b t)| *
            |∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * (h₁ s - h₂ s)| := by
          dsimp only [f]; rw [hdiff, abs_mul]
      _ ≤ B_β * ((Real.sqrt (4 * Real.pi * ε))⁻¹ * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)) :=
          mul_le_mul (hβ_le t ht) hnorm (abs_nonneg _) hB_β
      _ = C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s) := by dsimp only [C]; ring
  have hzero := eq_zero_of_le_mul_integral_div_sqrt (by positivity : 0 ≤ C) (fun t _ ↦ abs_nonneg _)
    hf_int (fun t ht ↦ hs₀ ht) hf_ineq
  exact fun t ht ↦ sub_eq_zero.mp (abs_eq_zero.mp (hzero t ht))

/-- Uniqueness of continuous Abel–Volterra solutions on the overlap `[0, min T₁ T₂]`. -/
theorem abelVolterra_unique_on_min {k : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ} (hub : Continuous u_b)
    {ε T₁ T₂ : ℝ} (hε : 0 < ε) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 T₁)) (hh₂ : ContinuousOn h₂ (Icc 0 T₂))
    (heq₁ : ∀ t ∈ Icc 0 T₁,
      h₁ t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h₁ s)
    (heq₂ : ∀ t ∈ Icc 0 T₂,
      h₂ t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h₂ s) :
    ∀ t ∈ Icc 0 (min T₁ T₂), h₁ t = h₂ t :=
  abelVolterra_unique_on_Icc hub hε (le_min hT₁ hT₂)
    (hh₁.mono (Icc_subset_Icc_right (min_le_left T₁ T₂)))
    (hh₂.mono (Icc_subset_Icc_right (min_le_right T₁ T₂)))
    (fun t ht ↦ heq₁ t ⟨ht.1, ht.2.trans (min_le_left T₁ T₂)⟩)
    (fun t ht ↦ heq₂ t ⟨ht.1, ht.2.trans (min_le_right T₁ T₂)⟩)

private def robinPicardIter (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun t ↦
      shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          boundaryLayerPotential ε (robinPicardIter k j u₀ u_b ε n) 0 t

private lemma continuousOn_robinPicardIter {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ∀ n : ℕ, ContinuousOn (robinPicardIter k j u₀ u_b ε n) (Ici 0)
  | 0 => continuousOn_const
  | n + 1 => by
      have ih := continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n
      have hβ : Continuous (fun t ↦ shiftedBurgersVel k j (u_b t)) := by
        simp only [shiftedBurgersVel_def]; exact hub.sub continuous_const
      have hw₀ : ContinuousOn (fun t ↦ initialNeumannHeatSol k j u₀ ε 0 t) (Ici 0) :=
        (continuousOn_initialNeumannHeatSol hu₀ hε).comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨mem_univ _, ht⟩
      have hlay : ContinuousOn
          (fun t ↦ boundaryLayerPotential ε (robinPicardIter k j u₀ u_b ε n) 0 t) (Ici 0) :=
        (boundaryLayerPotential_continuousOn hε ih).comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨le_rfl, ht⟩
      exact (hβ.continuousOn.mul hw₀).add (hβ.continuousOn.mul hlay)

private lemma sSup_abs_sub_props {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    let K : ℝ → ℝ := fun t ↦ sSup ((fun r ↦ |f r|) '' Icc 0 t)
    (∀ t ∈ Icc 0 T, 0 ≤ K t) ∧ MonotoneOn K (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t, |f r| ≤ K t := by
  intro K
  have hbdd : ∀ t ∈ Icc 0 T, BddAbove ((fun r ↦ |f r|) '' Icc 0 t) := fun t ht ↦
    (isCompact_Icc.image_of_continuousOn (hf.norm.mono (Icc_subset_Icc_right ht.2))).bddAbove
  refine ⟨fun t ht ↦ le_trans (abs_nonneg (f 0))
      (le_csSup (hbdd t ht) ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩),
    fun t₁ ht₁ t₂ ht₂ h12 ↦ csSup_le_csSup (hbdd t₂ ht₂)
      ⟨|f 0|, 0, ⟨le_rfl, ht₁.1⟩, rfl⟩ (image_mono (Icc_subset_Icc_right h12)),
    fun t ht r hr ↦ le_csSup (hbdd t ht) ⟨r, hr, rfl⟩⟩

private lemma robinPicardIter_uniform_bound {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ B ≥ 0, ∀ n : ℕ, ∀ t ∈ Icc 0 T, |robinPicardIter k j u₀ u_b ε n t| ≤ B := by
  let h := robinPicardIter k j u₀ u_b ε
  let g₀ : ℝ → ℝ := fun t ↦ shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t
  have hg₀_cont : ContinuousOn g₀ (Icc 0 T) :=
    ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε 1).mono
      Icc_subset_Ici_self).congr fun t _ ↦ by simp [robinPicardIter, boundaryLayerPotential_def, g₀]
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hg₀_cont.norm
  let A : ℝ := ‖g₀ s₀‖; have hA : 0 ≤ A := norm_nonneg _
  obtain ⟨B_β, hB_β, hβ_le⟩ := beta_bound_on_Icc (k := k) (j := j) hub hT
  let C : ℝ := B_β * (Real.sqrt (4 * Real.pi * ε))⁻¹; have hC : 0 ≤ C := by positivity
  let K : ℕ → ℝ → ℝ := fun n t ↦
    if n = 0 then 0 else sSup ((fun r ↦ |h n r - g₀ r|) '' Icc 0 t)
  have hK_props : ∀ n : ℕ, (∀ t ∈ Icc 0 T, 0 ≤ K n t) ∧ MonotoneOn (K n) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t, n ≠ 0 → |h n r - g₀ r| ≤ K n t := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ h0 ↦ absurd rfl h0⟩
    · have hcont : ContinuousOn (fun r ↦ h n r - g₀ r) (Icc 0 T) :=
        ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono
          Icc_subset_Ici_self).sub hg₀_cont
      obtain ⟨hp1, hp2, hp3⟩ := sSup_abs_sub_props hT hcont
      exact ⟨fun t ht ↦ by simpa [K, hn] using hp1 t ht,
        fun _ ht₁ _ ht₂ h12 ↦ by simpa [K, hn] using hp2 ht₁ ht₂ h12,
        fun t ht r hr _ ↦ by simpa [K, hn] using hp3 t ht r hr⟩
  have hK_step : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      K (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, (A + K n s) / Real.sqrt (t - s) := by
    intro n t ht
    rcases eq_or_ne n 0 with rfl | hn
    · have hle0 : K 1 t ≤ 0 := by
        simp only [K, one_ne_zero, ↓reduceIte]
        refine csSup_le ⟨|h 1 0 - g₀ 0|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
        rintro _ ⟨r, _, rfl⟩; simp [h, robinPicardIter, boundaryLayerPotential_def, g₀]
      exact hle0.trans (mul_nonneg hC (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        div_nonneg (add_nonneg hA ((hK_props 0).1 s ⟨hs.1, hs.2.trans ht.2⟩))
          (Real.sqrt_nonneg _)))
    · simp only [K, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine csSup_le ⟨|h (n + 1) 0 - g₀ 0|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      have hdiff : h (n + 1) r - g₀ r = shiftedBurgersVel k j (u_b r) *
          ∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) * h n s := by
        simp only [h, robinPicardIter, g₀, boundaryLayerPotential_zero_eq_integral _ hr.1]; ring
      dsimp only
      rw [hdiff]
      exact abs_beta_mul_integral_kernel_le hε hB_β (hβ_le r ⟨hr.1, hr.2.trans ht.2⟩)
        hr.1 hr.2 ht.2
        ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono fun _ hs ↦ hs.1)
        (fun s hs ↦ add_nonneg hA ((hK_props n).1 s hs))
        (fun _ ha _ hb hab ↦ add_le_add_right ((hK_props n).2.1 ha hb hab) A) fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩
          calc |h n s| ≤ |h n s - g₀ s| + |g₀ s| := by simpa using abs_add_le (h n s - g₀ s) (g₀ s)
            _ ≤ K n s + A := add_le_add ((hK_props n).2.2 s hsT s ⟨hs.1, le_rfl⟩ hn) (hs₀ hsT)
            _ = A + K n s := add_comm _ _
  obtain ⟨B, hB, hB_le⟩ := exists_uniform_bound_of_singular_picard_ineq hT hC hA
    (fun _ _ ↦ rfl) (fun n ↦ (hK_props n).1) (fun n ↦ (hK_props n).2.1) hK_step
  refine ⟨A + B, add_nonneg hA hB, fun n t ht ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [robinPicardIter, abs_zero]; linarith
  · calc |h n t| ≤ |h n t - g₀ t| + |g₀ t| := by simpa using abs_add_le (h n t - g₀ t) (g₀ t)
      _ ≤ B + A := add_le_add (((hK_props n).2.2 t ht t ⟨ht.1, le_rfl⟩ hn).trans (hB_le n t ht))
          (hs₀ ht)
      _ = A + B := add_comm B A

private lemma robinPicardIter_diff_summable {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    let D : ℕ → ℝ → ℝ := fun n t ↦
      sSup ((fun r ↦ |robinPicardIter k j u₀ u_b ε (n + 1) r -
        robinPicardIter k j u₀ u_b ε n r|) '' Icc 0 t)
    Summable (fun n : ℕ ↦ D n T) := by
  intro D
  obtain ⟨B_β, hB_β, hβ_le⟩ := beta_bound_on_Icc (k := k) (j := j) hub hT
  let C : ℝ := B_β * (Real.sqrt (4 * Real.pi * ε))⁻¹; have hC : 0 ≤ C := by positivity
  have hD_props : ∀ n : ℕ, (∀ t ∈ Icc 0 T, 0 ≤ D n t) ∧ MonotoneOn (D n) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 t,
        |robinPicardIter k j u₀ u_b ε (n + 1) r - robinPicardIter k j u₀ u_b ε n r| ≤ D n t :=
    fun n ↦ sSup_abs_sub_props hT
      (((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε (n + 1)).mono
        Icc_subset_Ici_self).sub
        ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono Icc_subset_Ici_self))
  have hD_step : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      D (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, D n s / Real.sqrt (t - s) := by
    intro n t ht
    refine csSup_le ⟨|robinPicardIter k j u₀ u_b ε (n + 2) 0 -
        robinPicardIter k j u₀ u_b ε (n + 1) 0|, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hc1 : ContinuousOn (robinPicardIter k j u₀ u_b ε (n + 1)) (Icc 0 r) :=
      (continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε (n + 1)).mono fun _ hs ↦ hs.1
    have hc0 : ContinuousOn (robinPicardIter k j u₀ u_b ε n) (Icc 0 r) :=
      (continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono fun _ hs ↦ hs.1
    have hdiff : robinPicardIter k j u₀ u_b ε (n + 2) r - robinPicardIter k j u₀ u_b ε (n + 1) r =
        shiftedBurgersVel k j (u_b r) * ∫ s in (0 : ℝ)..r, halfLineHeatKernel ε 0 (r - s) *
          (robinPicardIter k j u₀ u_b ε (n + 1) s - robinPicardIter k j u₀ u_b ε n s) := by
      have hsub := integral_halfLineHeatKernel_zero_sub hε hr.1 hc1 hc0
      change (shiftedBurgersVel k j (u_b r) * initialNeumannHeatSol k j u₀ ε 0 r +
          shiftedBurgersVel k j (u_b r) *
            boundaryLayerPotential ε (robinPicardIter k j u₀ u_b ε (n + 1)) 0 r) -
        (shiftedBurgersVel k j (u_b r) * initialNeumannHeatSol k j u₀ ε 0 r +
          shiftedBurgersVel k j (u_b r) *
            boundaryLayerPotential ε (robinPicardIter k j u₀ u_b ε n) 0 r) = _
      rw [boundaryLayerPotential_zero_eq_integral _ hr.1,
        boundaryLayerPotential_zero_eq_integral _ hr.1, add_sub_add_left_eq_sub, ← mul_sub, hsub]
    dsimp only
    rw [hdiff]
    exact abs_beta_mul_integral_kernel_le hε hB_β (hβ_le r ⟨hr.1, hr.2.trans ht.2⟩)
      hr.1 hr.2 ht.2 (hc1.sub hc0) (hD_props n).1 (hD_props n).2.1
      fun s hs ↦ (hD_props n).2.2 s ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩ s ⟨hs.1, le_rfl⟩
  have hsqrt := summable_sqrt_of_singular_picard_diff hT hC
    (fun n ↦ (hD_props n).1) (fun n ↦ (hD_props n).2.1) hD_step
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsqrt.tendsto_atTop_zero 1 zero_lt_one
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun m ↦ (hD_props (m + N)).1 T ⟨hT, le_rfl⟩) (fun m ↦ ?_)
    ((summable_nat_add_iff N).mpr hsqrt))
  have hle1 : Real.sqrt (D (m + N) T) ≤ 1 := by
    have hm := hN (m + N) (Nat.le_add_left N m)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hm; exact hm.le
  calc D (m + N) T = Real.sqrt (D (m + N) T) * Real.sqrt (D (m + N) T) :=
        (Real.mul_self_sqrt ((hD_props (m + N)).1 T ⟨hT, le_rfl⟩)).symm
    _ ≤ 1 * Real.sqrt (D (m + N) T) := mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (D (m + N) T) := one_mul _

/-- Global Abel–Volterra boundary density `h(t)` defined as the telescoping Picard limit
`∑' n, (h_{n+1}(t) - h_n(t))`. -/
def robinBoundaryDensity (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  ∑' n : ℕ, (robinPicardIter k j u₀ u_b ε (n + 1) t - robinPicardIter k j u₀ u_b ε n t)

private lemma robinBoundaryDensity_tendstoUniformlyOn {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun N t ↦ robinPicardIter k j u₀ u_b ε N t)
      (robinBoundaryDensity k j u₀ u_b ε) atTop (Icc 0 T) := by
  let h_n := robinPicardIter k j u₀ u_b ε
  have hsum := robinPicardIter_diff_summable (k := k) (j := j) hu₀ hub hε hT
  have hcont_n : ∀ n : ℕ, ContinuousOn (fun t ↦ h_n (n + 1) t - h_n n t) (Icc 0 T) := fun n ↦
    ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε (n + 1)).mono
      Icc_subset_Ici_self).sub
      ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono Icc_subset_Ici_self)
  have hbdd_n : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖h_n (n + 1) t - h_n n t‖ ≤
      sSup ((fun r ↦ |h_n (n + 1) r - h_n n r|) '' Icc 0 T) := fun n t ht ↦
    (sSup_abs_sub_props hT (hcont_n n)).2.2 T ⟨hT, le_rfl⟩ t ht
  have h_unif := tendstoUniformlyOn_tsum hsum hbdd_n
  rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢
  intro δ hδ
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (h_unif δ hδ)
  obtain ⟨N₀, hN₀⟩ := Finset.exists_nat_subset_range S₀
  refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
  have hdist := hS₀ (Finset.range N) (hN₀.trans (Finset.range_mono hN)) t ht
  rwa [Finset.sum_range_sub (fun n ↦ h_n n t), show h_n 0 t = 0 from rfl, sub_zero] at hdist

private lemma robinBoundaryDensity_continuousOn_Icc {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    ContinuousOn (robinBoundaryDensity k j u₀ u_b ε) (Icc 0 T) := by
  have hcont_n : ∀ᶠ n : ℕ in atTop,
      ContinuousOn (fun t ↦ robinPicardIter k j u₀ u_b ε n t) (Icc 0 T) :=
    Eventually.of_forall fun n ↦
      (continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε n).mono Icc_subset_Ici_self
  exact (robinBoundaryDensity_tendstoUniformlyOn (k := k) (j := j) hu₀ hub hε hT).continuousOn
    hcont_n.frequently

private lemma robinBoundaryDensity_bound_on_Icc {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, |robinBoundaryDensity k j u₀ u_b ε t| ≤ B := by
  obtain ⟨B, hB, hB_le⟩ := robinPicardIter_uniform_bound (k := k) (j := j) hu₀ hub hε hT
  have h_unif := robinBoundaryDensity_tendstoUniformlyOn (k := k) (j := j) hu₀ hub hε hT
  exact ⟨B, hB, fun t ht ↦
    le_of_tendsto ((h_unif.tendsto_at ht).abs) (Eventually.of_forall fun n ↦ hB_le n t ht)⟩

/-- Global continuity of `robinBoundaryDensity` on `[0, ∞)`. -/
theorem continuousOn_robinBoundaryDensity {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (robinBoundaryDensity k j u₀ u_b ε) (Ici 0) := by
  intro t₀ ht₀
  have hcont := robinBoundaryDensity_continuousOn_Icc (k := k) (j := j) hu₀ hub hε
    (by linarith [mem_Ici.mp ht₀] : 0 ≤ t₀ + 1) t₀ ⟨ht₀, by linarith⟩
  exact hcont.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩)

/-- For every `t ≥ 0`, `robinBoundaryDensity` satisfies the exact Abel–Volterra integral
equation. -/
theorem robinBoundaryDensity_eq {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 ≤ t) :
    robinBoundaryDensity k j u₀ u_b ε t =
      shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) *
            robinBoundaryDensity k j u₀ u_b ε s := by
  let h_n := robinPicardIter k j u₀ u_b ε
  let h := robinBoundaryDensity k j u₀ u_b ε
  have h_unif := robinBoundaryDensity_tendstoUniformlyOn (k := k) (j := j) hu₀ hub hε ht
  have h_rhs_lim : Tendsto (fun N ↦
      shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h_n N s)
      atTop (𝓝 (shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h s)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    rw [Metric.tendstoUniformlyOn_iff] at h_unif
    have h_ker_int := intervalIntegrable_inv_sqrt_sub ht
    let I_t : ℝ := (Real.sqrt (4 * Real.pi * ε))⁻¹ * ∫ s in (0 : ℝ)..t, (Real.sqrt (t - s))⁻¹
    have hI_nn : 0 ≤ I_t := mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_unif (δ / (I_t + 1)) (by positivity))
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, integral_halfLineHeatKernel_zero_sub hε ht
      ((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε N).mono Icc_subset_Ici_self)
      (robinBoundaryDensity_continuousOn_Icc (k := k) (j := j) hu₀ hub hε ht)]
    have hbound := abs_integral_halfLineHeatKernel_zero_mul_le hε ht
      (((continuousOn_robinPicardIter (k := k) (j := j) hu₀ hub hε N).mono Icc_subset_Ici_self).sub
        (robinBoundaryDensity_continuousOn_Icc (k := k) (j := j) hu₀ hub hε ht))
      (by simpa only [div_eq_mul_inv] using h_ker_int.const_mul (δ / (I_t + 1))) fun s hs ↦ by
        have hd := hN₀ N hN s hs; rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
    calc _ ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ *
            ∫ s in (0 : ℝ)..t, (δ / (I_t + 1)) / Real.sqrt (t - s) := hbound
      _ = δ * (I_t / (I_t + 1)) := by
            simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]; dsimp only [I_t]; ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hδ
      _ = δ := mul_one δ
  have h_eq_N : ∀ N : ℕ, h_n (N + 1) t =
      shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h_n N s := fun N ↦ by
    simp only [h_n, robinPicardIter, boundaryLayerPotential_zero_eq_integral _ ht]
  exact tendsto_nhds_unique ((h_unif.tendsto_at ⟨ht, le_rfl⟩).comp (tendsto_add_atTop_nat 1))
    (h_rhs_lim.congr fun N ↦ (h_eq_N N).symm)

/-- Existence and uniqueness of a continuous Abel–Volterra solution on `[0, T]` for `T > 0`. -/
theorem abelVolterra_exists_on_Icc {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T,
        h t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
          shiftedBurgersVel k j (u_b t) *
            ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h s) ∧
      (∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          g t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
            shiftedBurgersVel k j (u_b t) *
              ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * g s) →
        ∀ t ∈ Icc 0 T, g t = h t) :=
  ⟨robinBoundaryDensity k j u₀ u_b ε,
    robinBoundaryDensity_continuousOn_Icc hu₀ hub hε hT.le,
    fun _ ht ↦ robinBoundaryDensity_eq hu₀ hub hε ht.1, fun _ hg heq ↦
      abelVolterra_unique_on_Icc hub hε hT.le hg
        (robinBoundaryDensity_continuousOn_Icc hu₀ hub hε hT.le)
        heq (fun _ ht ↦ robinBoundaryDensity_eq hu₀ hub hε ht.1)⟩

/-- Any continuous solution of the Abel–Volterra equation on `[0, T]` coincides with
`robinBoundaryDensity` on `[0, T]`. -/
theorem robinBoundaryDensity_unique_on_Icc {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T,
      h t = shiftedBurgersVel k j (u_b t) * initialNeumannHeatSol k j u₀ ε 0 t +
        shiftedBurgersVel k j (u_b t) *
          ∫ s in (0 : ℝ)..t, halfLineHeatKernel ε 0 (t - s) * h s) :
    ∀ t ∈ Icc 0 T, h t = robinBoundaryDensity k j u₀ u_b ε t :=
  abelVolterra_unique_on_Icc hub hε hT hh (robinBoundaryDensity_continuousOn_Icc hu₀ hub hε hT)
    heq (fun _ ht ↦ robinBoundaryDensity_eq hu₀ hub hε ht.1)

/-! ### 2. General Hopf–Cole Robin heat solution `robinHeatSolution` -/

/-- General Hopf–Cole heat solution `w^ε(x, t) = w_0^ε(x, t) + ∫_0^t K_ε(x, t - s) h(s) ds`
solving `w_t = ε w_{xx}` on `x > 0, t > 0` with initial datum `φ^ε(|x|)` and Robin boundary
condition `2 ε w_x(0+, t) + (u_b(t) - (-1)^{j+1} k) w(0, t) = 0`. -/
def robinHeatSolution (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (ε x t : ℝ) : ℝ :=
  initialNeumannHeatSol k j u₀ ε x t +
    boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) x t

theorem robinHeatSolution_def (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (ε x t : ℝ) :
    robinHeatSolution k j u₀ u_b ε x t =
      initialNeumannHeatSol k j u₀ ε x t +
        boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) x t := by
  unfold robinHeatSolution; rfl

/-- Boundary identity `h(t) = (u_b(t) - (-1)^{j+1} k) w^ε(0, t)` for all `t ≥ 0`. -/
theorem robinBoundaryDensity_eq_mul_robinHeatSolution {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 ≤ t) :
    robinBoundaryDensity k j u₀ u_b ε t =
      shiftedBurgersVel k j (u_b t) * robinHeatSolution k j u₀ u_b ε 0 t := by
  rw [robinBoundaryDensity_eq hu₀ hub hε ht, robinHeatSolution_def,
    ← boundaryLayerPotential_zero_eq_integral _ ht]; ring

/-- Joint continuity of `robinHeatSolution` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_robinHeatSolution {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (robinHeatSolution k j u₀ u_b ε)) (Ici 0 ×ˢ Ici 0) :=
  (((continuousOn_initialNeumannHeatSol hu₀ hε).mono (prod_mono_left (subset_univ _))).add
    (boundaryLayerPotential_continuousOn hε (continuousOn_robinBoundaryDensity hu₀ hub hε))).congr
    fun ⟨x, t⟩ _ ↦ robinHeatSolution_def k j u₀ u_b ε x t

/-- Initial condition `w^ε(x, 0) = φ^ε(|x|)` for `x ≥ 0`. -/
theorem robinHeatSolution_initial (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (ε : ℝ) :
    ∀ x ≥ 0, robinHeatSolution k j u₀ u_b ε x 0 = initialHeatExtension k j u₀ ε x := by
  intro x _
  rw [robinHeatSolution_def, initialNeumannHeatSol_of_nonpos le_rfl, boundaryLayerPotential_def,
    intervalIntegral.integral_same, add_zero]

private lemma robinHeatSolution_deriv_x_eq {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε x t : ℝ}
    (hε : 0 < ε) (hx : 0 < x) (ht : 0 < t) :
    deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) x =
      deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x +
        deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x := by
  have hdx0 := (initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε).2.1 x t ht
  have hdx1 := (boundaryLayerPotential_smooth_and_heat hε
    (continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε)).2 x hx t ht
  rw [show (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) = fun z ↦
    initialNeumannHeatSol k j u₀ ε z t +
      boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t from
    funext fun z ↦ robinHeatSolution_def k j u₀ u_b ε z t]
  exact deriv_add hdx0.2.1.differentiableAt hdx1.2.1.differentiableAt

/-- `C^4` interior regularity and pointwise heat equation `w_t = ε w_{xx}` on `quarterPlane`. -/
theorem robinHeatSolution_smooth_heat {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 4 (Function.uncurry (robinHeatSolution k j u₀ u_b ε)) quarterPlane ∧
    ∀ x > 0, ∀ t > 0,
      HasDerivAt (fun s ↦ robinHeatSolution k j u₀ u_b ε x s)
        (deriv (fun s ↦ robinHeatSolution k j u₀ u_b ε x s) t) t ∧
      HasDerivAt (fun z ↦ robinHeatSolution k j u₀ u_b ε z t)
        (deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun r ↦ robinHeatSolution k j u₀ u_b ε r t) z)
        (deriv (fun z ↦ deriv (fun r ↦ robinHeatSolution k j u₀ u_b ε r t) z) x) x ∧
      deriv (fun s ↦ robinHeatSolution k j u₀ u_b ε x s) t =
        ε * deriv (fun z ↦ deriv (fun r ↦ robinHeatSolution k j u₀ u_b ε r t) z) x := by
  obtain ⟨hc0, hpde0, _⟩ := initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε
  obtain ⟨hc1, hpde1⟩ :=
    boundaryLayerPotential_smooth_and_heat hε (continuousOn_robinBoundaryDensity hu₀ hub hε)
  refine ⟨((hc0.mono fun ⟨_, _⟩ hxt ↦ ⟨mem_univ _, (mem_quarterPlane_iff.mp hxt).2⟩).add hc1).congr
    fun ⟨x, t⟩ _ ↦ robinHeatSolution_def k j u₀ u_b ε x t, fun x hx t ht ↦ ?_⟩
  obtain ⟨hdt0, hdx0, hdxx0, _⟩ := hpde0 x t ht
  obtain ⟨hdt1, hdx1, hdxx1, _⟩ := hpde1 x hx t ht
  have hdt : HasDerivAt (fun s ↦ robinHeatSolution k j u₀ u_b ε x s) _ t :=
    (hdt0.add hdt1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ robinHeatSolution_def k j u₀ u_b ε x s)
  have hdx : HasDerivAt (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) _ x :=
    (hdx0.add hdx1).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ robinHeatSolution_def k j u₀ u_b ε z t)
  have hdxx : HasDerivAt (fun z ↦ deriv (fun r ↦ robinHeatSolution k j u₀ u_b ε r t) z) _ x :=
    (hdxx0.add hdxx1).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact robinHeatSolution_deriv_x_eq hu₀ hub hε hz ht)
  refine ⟨hdt.deriv ▸ hdt, hdx.deriv ▸ hdx, hdxx.deriv ▸ hdxx, ?_⟩
  rw [hdt.deriv, hdxx.deriv]; field_simp [hε.ne']

/-- Exponential spatial growth bound for `robinHeatSolution` on `[0, ∞) × [0, T]`. -/
theorem robinHeatSolution_exp_growth {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ x ≥ 0, ∀ t ∈ Icc 0 T,
      |robinHeatSolution k j u₀ u_b ε x t| ≤ C * Real.exp (A * x) := by
  obtain ⟨C₀, A₀, hC₀, hA₀, hbd0⟩ := initialNeumannHeatSol_exp_growth (k := k) (j := j) hu₀ hε hT
  obtain ⟨B, hB, hbd1⟩ :=
    boundaryLayerPotential_bound hε hT (continuousOn_robinBoundaryDensity hu₀ hub hε)
  refine ⟨C₀ + B, A₀, by linarith, hA₀, fun x hx t ht ↦ ?_⟩
  have hexp_ge : 1 ≤ Real.exp (A₀ * x) := Real.one_le_exp (mul_nonneg hA₀.le hx)
  calc |robinHeatSolution k j u₀ u_b ε x t|
      ≤ |initialNeumannHeatSol k j u₀ ε x t| +
          |boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) x t| := by
        rw [robinHeatSolution_def]; exact abs_add_le _ _
    _ ≤ C₀ * Real.exp (A₀ * x) + B := add_le_add (hbd0 x hx t ht) (hbd1 x t ht)
    _ ≤ (C₀ + B) * Real.exp (A₀ * x) := by nlinarith [le_mul_of_one_le_right hB hexp_ge]

/-! ### 3. Positivity, `initialNeumannHeatSol` gradient bound, and `w_x` growth bound -/

private lemma integrable_exp_neg_mul_sq_add_abs_local {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (-b * z ^ 2 + c * |z|)) volume := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul (Real.exp (c ^ 2 / (2 * b))))
    ((Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul continuous_abs))).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (b / 2) * (|z| - c / b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h_id : (b / 2) * (|z| - c / b) ^ 2 = b / 2 * |z| ^ 2 - c * |z| + c ^ 2 / (2 * b) := by
    field_simp [hb.ne']; ring
  rw [sq_abs z] at h_id; linarith

private lemma gaussian_integrable_initialHeatExtension {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    Integrable (fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
      initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z)) volume := by
  let L : ℝ := (M₀ + |k|) / (2 * ε)
  let σ : ℝ := Real.sqrt (4 * ε * t)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq_add_abs_local one_pos (L * σ)).const_mul
    ((Real.sqrt Real.pi)⁻¹ * Real.exp (L * |x|)))
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg)).mul
      ((continuous_initialHeatExtension hu₀ ε).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (initialHeatExtension_pos _ _ _ _ _).le)]
  have harg : |x + σ * z| ≤ |x| + σ * |z| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hφ := (initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε _).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg
      (div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity))))
  calc _ ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * Real.exp (L * (|x| + σ * |z|)) :=
        mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (L * |x|) * Real.exp (-1 * z ^ 2 + (L * σ) * |z|) := by
        rw [mul_add, Real.exp_add, Real.exp_add]; ring_nf

/-- Strict positivity of `initialNeumannHeatSol k j u₀ ε x t` for all `x : ℝ` and `t ≥ 0`. -/
theorem initialNeumannHeatSol_pos {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < initialNeumannHeatSol k j u₀ ε x t := by
  rw [initialNeumannHeatSol_eq_gaussian_integral hu₀ hε x ht]
  let f : ℝ → ℝ := fun z ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) *
    initialHeatExtension k j u₀ ε (x + Real.sqrt (4 * ε * t) * z)
  have hf_pos : ∀ z : ℝ, 0 < f z := fun z ↦
    mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _))
      (initialHeatExtension_pos _ _ _ _ _)
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ (hf_pos z).le)
    (gaussian_integrable_initialHeatExtension hu₀ hε x ht)).mpr ?_
  have hsupp : Function.support f = univ := eq_univ_iff_forall.mpr fun z ↦ (hf_pos z).ne'
  rw [hsupp]; simp

private lemma kernel_mul_initialHeatExtension_integrable {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε x t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    Integrable (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y)
      volume ∧
    Integrable (fun y : ℝ ↦
      ((x - y) / t) * halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y) volume := by
  let L : ℝ := (M₀ + |k|) / (2 * ε)
  have hdom_fn : ∀ C : ℝ, Integrable (fun y : ℝ ↦
      C * Real.exp (-(8 * ε * t)⁻¹ * y ^ 2 + (L + 1) * |y|)) volume := fun C ↦
    (integrable_exp_neg_mul_sq_add_abs_local (by positivity : 0 < (8 * ε * t)⁻¹) _).const_mul C
  have hker_cont : Continuous (fun y : ℝ ↦ halfLineHeatKernel ε (x - y) t) := by
    simp only [halfLineHeatKernel_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).pow 2).neg.div_const (4 * ε * t)))
  let C₀ := (Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (x ^ 2 / (4 * ε * t))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hprod_le : ∀ y : ℝ, halfLineHeatKernel ε (x - y) t * initialHeatExtension k j u₀ ε y ≤
      C₀ * Real.exp (-(8 * ε * t)⁻¹ * y ^ 2 + L * |y|) := fun y ↦ by
    have hsq : (1 / 2 : ℝ) * y ^ 2 - x ^ 2 ≤ (x - y) ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]
    have harg : -(x - y) ^ 2 / (4 * ε * t) ≤ x ^ 2 / (4 * ε * t) + -(8 * ε * t)⁻¹ * y ^ 2 :=
      (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)).trans_eq
        (by field_simp [hε.ne', ht.ne']; ring)
    have hker : halfLineHeatKernel ε (x - y) t ≤ C₀ * Real.exp (-(8 * ε * t)⁻¹ * y ^ 2) := by
      rw [halfLineHeatKernel_def]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)).trans_eq
        (by dsimp only [C₀]; rw [Real.exp_add]; ring)
    exact (mul_le_mul hker (initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε y)
      (initialHeatExtension_pos _ _ _ _ _).le (mul_nonneg hC₀ (Real.exp_pos _).le)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add])
  refine ⟨Integrable.mono' (hdom_fn C₀)
      (hker_cont.mul (continuous_initialHeatExtension hu₀ ε)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_),
    Integrable.mono' (hdom_fn (t⁻¹ * Real.exp |x| * C₀))
      ((((continuous_const.sub continuous_id).div_const t).mul hker_cont).mul
        (continuous_initialHeatExtension hu₀ ε)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _)
      (initialHeatExtension_pos _ _ _ _ _).le)]
    exact (hprod_le y).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [abs_nonneg y])) hC₀)
  · rw [norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _),
      Real.norm_of_nonneg (initialHeatExtension_pos _ _ _ _ _).le]
    have hxy : |(x - y) / t| ≤ t⁻¹ * (Real.exp |x| * Real.exp |y|) := by
      rw [abs_div, abs_of_pos ht, div_eq_mul_inv, mul_comm _ t⁻¹]
      exact mul_le_mul_of_nonneg_left ((abs_sub x y).trans
        ((by linarith [Real.add_one_le_exp (|x| + |y|)] :
          |x| + |y| ≤ Real.exp (|x| + |y|)).trans_eq (Real.exp_add |x| |y|))) (inv_nonneg.mpr ht.le)
    rw [mul_assoc |(x - y) / t|]
    exact (mul_le_mul hxy (hprod_le y) (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _)
      (initialHeatExtension_pos _ _ _ _ _).le) (by positivity)).trans_eq (by
      rw [show t⁻¹ * (Real.exp |x| * Real.exp |y|) *
          (C₀ * Real.exp (-(8 * ε * t)⁻¹ * y ^ 2 + L * |y|)) =
          (t⁻¹ * Real.exp |x| * C₀) *
            (Real.exp |y| * Real.exp (-(8 * ε * t)⁻¹ * y ^ 2 + L * |y|)) by ring, ← Real.exp_add]
      congr 2; ring)

private lemma initialHeatExtension_lipschitzOnWith {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε R : ℝ} (hε : 0 < ε) (_hR : 0 ≤ R) :
    LipschitzOnWith
      ⟨((M₀ + |k|) / (2 * ε)) * Real.exp (3 * ((M₀ + |k|) / (2 * ε)) * R),
        mul_nonneg (div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity))
          (Real.exp_pos _).le⟩
      (initialHeatExtension k j u₀ ε) (Icc (-R) R) := by
  let L : ℝ := (M₀ + |k|) / (2 * ε)
  have hL : 0 ≤ L := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  have h_one : ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
      initialHeatExtension k j u₀ ε y - initialHeatExtension k j u₀ ε z ≤
        L * Real.exp (3 * L * R) * |y - z| := fun y hy z hz ↦ by
    have hratio := initialHeatExtension_ratio_le (k := k) (j := j) hu₀ hε y z
    have h_exp : Real.exp (L * |y - z|) - 1 ≤ L * |y - z| * Real.exp (L * |y - z|) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(L * |y - z|)))
        (Real.exp_pos (L * |y - z|)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    have hyz : |y - z| ≤ 2 * R := (abs_sub y z).trans (by
      linarith [abs_le.mpr ⟨hy.1, hy.2⟩, abs_le.mpr ⟨hz.1, hz.2⟩])
    have hφz : initialHeatExtension k j u₀ ε z ≤ Real.exp (L * R) :=
      (initialHeatExtension_le_exp hu₀ hε z).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1, hz.2⟩) hL))
    calc _ ≤ (Real.exp (L * |y - z|) - 1) * initialHeatExtension k j u₀ ε z := by linarith
      _ ≤ (L * |y - z| * Real.exp (L * |y - z|)) * Real.exp (L * R) :=
          mul_le_mul h_exp hφz (initialHeatExtension_pos _ _ _ _ _).le (by positivity)
      _ ≤ (L * |y - z| * Real.exp (2 * L * R)) * Real.exp (L * R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (by positivity)) (Real.exp_pos _).le
      _ = L * Real.exp (3 * L * R) * |y - z| := by
          rw [mul_assoc (L * |y - z|) _ _, ← Real.exp_add]; ring_nf
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h_one y hy z hz, by rw [abs_sub_comm]; exact h_one z hz y hy⟩

private lemma initialHeatExtension_deriv_le {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    2 * ε * |deriv (initialHeatExtension k j u₀ ε) y| ≤
      (M₀ + |k|) * initialHeatExtension k j u₀ ε y := by
  let φ := initialHeatExtension k j u₀ ε; let L : ℝ := (M₀ + |k|) / (2 * ε)
  by_cases hdiff : DifferentiableAt ℝ φ y
  · have hd := hdiff.hasDerivAt
    have h_upper : deriv φ y ≤ L * φ y := by
      have h_rhs : HasDerivAt (fun h : ℝ ↦ Real.exp (L * h) * φ y) (L * φ y) 0 := by
        simpa using (((Real.hasDerivAt_exp (L * 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul L)).mul_const (φ y))
      refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right h_rhs.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, one_mul]
      have hrat := initialHeatExtension_ratio_le (k := k) (j := j) hu₀ hε (y + h) y
      rw [show y + h - y = h by ring, abs_of_pos hh] at hrat
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh.le)
    have h_lower : -(L * φ y) ≤ deriv φ y := by
      have h_lhs : HasDerivAt (fun h : ℝ ↦ Real.exp (-L * h) * φ y) (-(L * φ y)) 0 := by
        simpa using (((Real.hasDerivAt_exp (-L * 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul (-L))).mul_const (φ y))
      refine le_of_tendsto_of_tendsto h_lhs.tendsto_slope_zero_left hd.tendsto_slope_zero_left ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, one_mul]
      have hrat := initialHeatExtension_ratio_le (k := k) (j := j) hu₀ hε (y + h) y
      rw [show y + h - y = h by ring, abs_of_neg hh] at hrat
      exact mul_le_mul_of_nonpos_left
        (by rw [show -L * h = L * -h by ring]; linarith) (inv_neg''.mpr hh).le
    calc 2 * ε * |deriv φ y| ≤ 2 * ε * (L * φ y) :=
          mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h_lower, h_upper⟩) (by positivity)
      _ = (M₀ + |k|) * φ y := by dsimp only [L]; field_simp [hε.ne']
  · rw [deriv_zero_of_not_differentiableAt hdiff, abs_zero, mul_zero]
    exact mul_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (initialHeatExtension_pos _ _ _ _ _).le

/-- Exact Hopf–Cole spatial gradient bound for the initial Neumann heat solution:
`2 ε |∂_x w_0^ε(x, t)| ≤ (M_0 + |k|) w_0^ε(x, t)` for all `x : ℝ` and `t > 0`. -/
theorem initialNeumannHeatSol_deriv_x_bound {k M₀ : ℝ} {j : ℕ} {u₀ : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) {ε : ℝ} (hε : 0 < ε) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| ≤
      (M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t := by
  let φ := initialHeatExtension k j u₀ ε
  let ψ : ℝ → ℝ := fun y ↦ halfLineHeatKernel ε (x - y) t
  have hdx := (initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε).2.1 x t ht
  have hderiv_eq : 2 * ε * deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x =
      -∫ y : ℝ, ((x - y) / t) * ψ y * φ y := by
    rw [hdx.2.1.deriv, gaussConvMoment_def,
      show (fun y : ℝ ↦ gaussConvIntegrand φ ε 1 1 (x, t) y) =
        fun y ↦ ((x - y) / t) * ψ y * φ y from
      funext fun y ↦ by simp only [gaussConvIntegrand_def, pow_one, ψ, div_eq_mul_inv]; ring]
    field_simp [hε.ne']
  have hψ_eq : ψ = fun y : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
      Real.exp (-(x - y) ^ 2 / (4 * ε * t)) := funext fun y ↦ halfLineHeatKernel_def _ _ _
  have hψ_deriv : ∀ y : ℝ, HasDerivAt ψ (((x - y) / (2 * ε * t)) * ψ y) y := fun y ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(x - r) ^ 2 / (4 * ε * t)) ((x - y) / (2 * ε * t)) y :=
      (((hasDerivAt_pow 2 (x - y)).comp y ((hasDerivAt_id y).const_sub x)).neg.div_const
        (4 * ε * t)).congr_deriv (by field_simp [hε.ne', ht.ne']; ring)
    rw [hψ_eq]; exact (((Real.hasDerivAt_exp _).comp y h1).const_mul _).congr_deriv (by ring)
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    rw [hψ_eq]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_const.sub contDiff_id).pow 2).neg.div_const (4 * ε * t)))
  obtain ⟨hint0, hint1⟩ :=
    kernel_mul_initialHeatExtension_integrable (k := k) (j := j) hu₀ hε (x := x) (t := t) ht
  have h_ibp_R : ∀ R > 0, |∫ y in (-R)..R, ((x - y) / t) * ψ y * φ y| ≤
      2 * ε * |φ R * ψ R - φ (-R) * ψ (-R)| +
        (M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t := fun R hR ↦ by
    have hφ_lip : LipschitzOnWith
        ⟨((M₀ + |k|) / (2 * ε)) * Real.exp (3 * ((M₀ + |k|) / (2 * ε)) * R),
          mul_nonneg (div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity))
            (Real.exp_pos _).le⟩ φ (uIcc (-R) R) := by
      rw [uIcc_of_le (by linarith)]; exact initialHeatExtension_lipschitzOnWith hu₀ hε hR.le
    have hφ_ac := hφ_lip.absolutelyContinuousOnInterval
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφ_ac
      hψ_c1.contDiffOn.absolutelyContinuousOnInterval
    have h_eq1 : (∫ y in (-R)..R, ((x - y) / t) * ψ y * φ y) =
        2 * ε * (∫ y in (-R)..R, φ y * deriv ψ y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y _ ↦ by
        rw [(hψ_deriv y).deriv]; field_simp [hε.ne', ht.ne'])
    rw [h_eq1, hibp, mul_sub]
    have h1 : |∫ y in (-R)..R, deriv φ y * ψ y| ≤
        ∫ y in (-R)..R, ((M₀ + |k|) / (2 * ε)) * (ψ y * φ y) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith)
          (hφ_ac.intervalIntegrable_deriv.mul_continuousOn hψ_c1.continuous.continuousOn).norm
          (((hψ_c1.continuous.mul (continuous_initialHeatExtension hu₀ ε)).intervalIntegrable
            (-R) R).const_mul _) fun y _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfLineHeatKernel_nonneg hε.le ht.le (x - y))]
      have h_le_y : |deriv φ y| ≤ ((M₀ + |k|) / (2 * ε)) * φ y := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : 0 < 2 * ε)]
        exact initialHeatExtension_deriv_le hu₀ hε y
      exact (mul_le_mul_of_nonneg_right h_le_y
        (halfLineHeatKernel_nonneg hε.le ht.le (x - y))).trans_eq
        (by dsimp only [ψ, φ, Pi.mul_apply]; ring)
    have h2 : ∫ y in (-R)..R, ψ y * φ y ≤ initialNeumannHeatSol k j u₀ ε x t := by
      rw [initialNeumannHeatSol_of_pos ht, intervalIntegral.integral_of_le (by linarith)]
      exact (setIntegral_mono_set (s := Ioc (-R) R) (t := univ) hint0.integrableOn
        (ae_of_all _ fun y ↦ mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _)
          (initialHeatExtension_pos _ _ _ _ _).le)
        (Eventually.of_forall fun _ _ ↦ mem_univ _)).trans_eq setIntegral_univ
    have h_norm_int : |2 * ε * ∫ y in (-R)..R, deriv φ y * ψ y| ≤
        (M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
      have h3 : 2 * ε * |∫ y in (-R)..R, deriv φ y * ψ y| ≤
          2 * ε * (((M₀ + |k|) / (2 * ε)) * initialNeumannHeatSol k j u₀ ε x t) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left h2 (div_nonneg (add_nonneg hu₀.1 (abs_nonneg k))
          (by positivity))
      exact h3.trans_eq (by field_simp [hε.ne'])
    calc _ ≤ |2 * ε * (φ R * ψ R - φ (-R) * ψ (-R))| +
          |2 * ε * ∫ y in (-R)..R, deriv φ y * ψ y| := abs_sub _ _
      _ ≤ 2 * ε * |φ R * ψ R - φ (-R) * ψ (-R)| +
            (M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]; exact add_le_add le_rfl h_norm_int
  have h_bd_lim : Tendsto (fun R : ℝ ↦ φ R * ψ R - φ (-R) * ψ (-R)) atTop (𝓝 0) := by
    let L : ℝ := (M₀ + |k|) / (2 * ε)
    have h_term : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ ↦ φ (sgn * R) * ψ (sgn * R)) atTop (𝓝 0) := fun sgn hsgn ↦ by
      refine squeeze_zero' (Eventually.of_forall fun R ↦ mul_nonneg
        (initialHeatExtension_pos _ _ _ _ _).le (halfLineHeatKernel_nonneg hε.le ht.le _))
        (eventually_atTop.mpr ⟨0, fun R hR0 ↦ mul_le_mul_of_nonneg_right
          ((initialHeatExtension_le_exp hu₀ hε _).trans
            (Real.exp_le_exp.mpr (by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0])))
          (halfLineHeatKernel_nonneg hε.le ht.le _)⟩) ?_
      have h_arg : Tendsto (fun R : ℝ ↦ L * R - (x - sgn * R) ^ 2 / (4 * ε * t)) atTop atBot := by
        rw [tendsto_atBot]; intro b
        have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
        let c₁ : ℝ := 4 * ε * t
        refine eventually_atTop.mpr ⟨max (c₁ * L + 2 * |x| + 1) (max (-c₁ * b) 0), fun R hR ↦ ?_⟩
        have hR0 : 0 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
        have hR1 : c₁ * L + 2 * |x| + 1 ≤ R := (le_max_left _ _).trans hR
        have hRb : -c₁ * b ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
        have hsgn_le : 2 * sgn * x ≤ 2 * |x| := by
          have : |2 * sgn * x| = 2 * |x| := by rw [abs_mul, abs_mul, abs_two, hsgn, mul_one]
          exact this ▸ le_abs_self (2 * sgn * x)
        have hexp : (x - sgn * R) ^ 2 = x ^ 2 - 2 * sgn * x * R + R ^ 2 := by
          calc (x - sgn * R) ^ 2 = x ^ 2 - 2 * sgn * x * R + sgn ^ 2 * R ^ 2 := by ring
            _ = x ^ 2 - 2 * sgn * x * R + R ^ 2 := by rw [hs2, one_mul]
        have hlin : c₁ * L + 2 * sgn * x - R ≤ -1 := by linarith
        have hnum : c₁ * L * R - (x - sgn * R) ^ 2 ≤ c₁ * b := by nlinarith [sq_nonneg x]
        calc L * R - (x - sgn * R) ^ 2 / c₁ = (c₁ * L * R - (x - sgn * R) ^ 2) / c₁ := by
              dsimp only [c₁]; field_simp [hε.ne', ht.ne']
          _ ≤ (c₁ * b) / c₁ := div_le_div_of_nonneg_right hnum (by positivity)
          _ = b := by dsimp only [c₁]; field_simp [hε.ne', ht.ne']
      have hexp_lim : Tendsto (fun R : ℝ ↦ (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
          Real.exp (L * R - (x - sgn * R) ^ 2 / (4 * ε * t))) atTop (𝓝 0) := by
        simpa using
          (Real.tendsto_exp_atBot.comp h_arg).const_mul (Real.sqrt (4 * Real.pi * ε * t))⁻¹
      refine hexp_lim.congr' (eventually_atTop.mpr ⟨0, fun R _ ↦ ?_⟩)
      dsimp only [ψ]; rw [halfLineHeatKernel_def, show Real.exp (L * R) *
          ((Real.sqrt (4 * Real.pi * ε * t))⁻¹ * Real.exp (-(x - sgn * R) ^ 2 / (4 * ε * t))) =
          (Real.sqrt (4 * Real.pi * ε * t))⁻¹ *
            (Real.exp (L * R) * Real.exp (-((x - sgn * R) ^ 2 / (4 * ε * t)))) by
        rw [neg_div]; ring, ← Real.exp_add, ← sub_eq_add_neg]
    simpa using (h_term 1 (by simp)).sub (h_term (-1) (by simp))
  have h_lhs_lim : Tendsto (fun R : ℝ ↦ |∫ y in (-R)..R, ((x - y) / t) * ψ y * φ y|)
      atTop (𝓝 (2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x|)) := by
    rw [show 2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| =
        |∫ y : ℝ, ((x - y) / t) * ψ y * φ y| by
      rw [← abs_of_pos (by positivity : 0 < 2 * ε), ← abs_mul, hderiv_eq, abs_neg]]
    exact (intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id).abs
  have h_rhs_lim : Tendsto (fun R : ℝ ↦ 2 * ε * |φ R * ψ R - φ (-R) * ψ (-R)| +
      (M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t) atTop
      (𝓝 ((M₀ + |k|) * initialNeumannHeatSol k j u₀ ε x t)) := by
    simpa using (h_bd_lim.abs.const_mul (2 * ε)).add_const _
  refine le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact h_ibp_R R hR

private lemma layerKernelMoment_1_1_eq {ε : ℝ} {h : ℝ → ℝ} {x t : ℝ} (ht : 0 ≤ t) :
    layerKernelMoment ε h 1 1 x t =
      ∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) * h s := by
  rw [layerKernelMoment_def]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [Set.uIoc_of_le ht] at hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp [clampedKernelTerm_def, halfLineHeatKernel_def]
  · simp only [clampedKernelTerm_def, sub_pos.mpr hlt, ↓reduceIte,
    pow_one]; rw [div_eq_mul_inv]; ring

private lemma continuous_clampedDirichletKernel {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Continuous (fun r : ℝ ↦ if 0 < r then (x / r) * halfLineHeatKernel ε x r else 0) := by
  let K : ℝ → ℝ := fun r ↦ if 0 < r then (x / r) * halfLineHeatKernel ε x r else 0
  change Continuous K; rw [continuous_iff_continuousAt]; intro r₀
  rcases lt_trichotomy r₀ 0 with hr_neg | rfl | hr_pos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [Iio_mem_nhds hr_neg] with r hr; simp [K, not_lt.mpr (le_of_lt hr)])
  · let a : ℝ := x ^ 2 / (4 * ε); have ha : 0 < a := by positivity
    let C : ℝ := x * (Real.sqrt (4 * Real.pi * ε))⁻¹ * ((6 : ℝ) / a ^ 3)
    have hC : 0 ≤ C := by positivity
    have hbound : ∀ᶠ r in 𝓝 (0 : ℝ), ‖K r‖ ≤ C * |r| := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
      rcases le_or_gt r 0 with hr0 | hr_pos
      · simp only [K, not_lt.mpr hr0, ↓reduceIte, norm_zero]; exact mul_nonneg hC (abs_nonneg _)
      · rw [abs_of_pos hr_pos] at hr
        have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * r))⁻¹ ≤
            (Real.sqrt (4 * Real.pi * ε))⁻¹ * r⁻¹ := by
          rw [Real.sqrt_mul (by positivity) r, mul_inv_rev, mul_comm (Real.sqrt r)⁻¹]
          exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.sqrt_pos.mpr hr_pos) hr_pos).mpr
            ((Real.sqrt_sq hr_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))))
            (by positivity)
        have hexp_le : Real.exp (-x ^ 2 / (4 * ε * r)) ≤ (6 : ℝ) * (r / a) ^ 3 := by
          have hpow := Real.pow_div_factorial_le_exp (x := a / r) (by positivity) 3
          have hrec := (inv_le_inv₀ (Real.exp_pos _) (by positivity :
            0 < (a / r) ^ 3 / ((3 : ℕ).factorial : ℝ))).mpr hpow
          rw [show -(x ^ 2) / (4 * ε * r) =
            -(a / r) by dsimp only [a]; field_simp [hε.ne', hr_pos.ne'],
            Real.exp_neg]
          refine hrec.trans_eq ?_
          have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          rw [hfac, inv_div, div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
        simp only [K, hr_pos, ↓reduceIte, Real.norm_eq_abs, abs_of_pos hr_pos]
        rw [abs_of_nonneg (mul_nonneg (div_nonneg hx.le hr_pos.le)
          (halfLineHeatKernel_nonneg hε.le hr_pos.le x)), halfLineHeatKernel_def]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le
          (by positivity)) (div_nonneg hx.le hr_pos.le)).trans_eq ?_
        dsimp only [C]; rw [div_pow]; field_simp [hr_pos.ne', ha.ne']
    simpa [K, ContinuousAt] using squeeze_zero_norm' hbound
      (by simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto).const_mul C)
  · have hc_pos : ContinuousAt (fun r : ℝ ↦ (x / r) * halfLineHeatKernel ε x r) r₀ := by
      simp only [halfLineHeatKernel_def]
      exact (continuousAt_const.div continuousAt_id hr_pos.ne').mul
        (((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id)).inv₀
          (Real.sqrt_pos.mpr (mul_pos (by positivity) hr_pos)).ne').mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
            (continuousAt_const.mul continuousAt_id) (mul_pos (by positivity) hr_pos).ne')))
    exact hc_pos.congr (by filter_upwards [Ioi_mem_nhds hr_pos] with r hr; simp [K, mem_Ioi.mp hr])

private lemma dirichletKernel_continuousOn_Icc {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (t : ℝ) :
    ContinuousOn (fun s ↦ (x / (t - s)) * halfLineHeatKernel ε x (t - s)) (Icc 0 t) := by
  have hK_cont : Continuous (fun s : ℝ ↦
      if 0 < t - s then (x / (t - s)) * halfLineHeatKernel ε x (t - s) else 0) :=
    (continuous_clampedDirichletKernel hε hx).comp (continuous_const.sub continuous_id)
  refine (hK_cont.continuousOn.mono (subset_univ _)).congr fun s hs ↦ ?_
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp [halfLineHeatKernel_def]
  · simp [sub_pos.mpr hlt]

private lemma boundaryLayerPotential_deriv_x_le_gaussianQ {ε T M : ℝ} (hε : 0 < ε)
    (_hT : 0 ≤ T) {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) (hM : ∀ s ∈ Icc 0 T, |h s| ≤ M)
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ Ioc 0 T) :
    2 * ε * |deriv (fun z ↦ boundaryLayerPotential ε h z t) x| ≤
      M * (2 * gaussianQ (x / Real.sqrt (2 * ε * t))) := by
  obtain ⟨ht_pos, htT⟩ := ht
  have hdx := (boundaryLayerPotential_smooth_and_heat hε hh).2 x hx t ht_pos
  have hderiv_eq : 2 * ε * deriv (fun z ↦ boundaryLayerPotential ε h z t) x =
      -∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) * h s := by
    rw [hdx.2.1.deriv, ← layerKernelMoment_1_1_eq ht_pos.le]; field_simp [hε.ne']
  have hK_contOn := dirichletKernel_continuousOn_Icc hε hx t
  have hK_int : IntervalIntegrable
      (fun s ↦ (x / (t - s)) * halfLineHeatKernel ε x (t - s)) volume 0 t :=
    (hK_contOn.mono (by rw [uIcc_of_le ht_pos.le])).intervalIntegrable
  have hKh_int : IntervalIntegrable
      (fun s ↦ (x / (t - s)) * halfLineHeatKernel ε x (t - s) * h s) volume 0 t :=
    ((hK_contOn.mul (hh.mono Icc_subset_Ici_self)).mono
      (by rw [uIcc_of_le ht_pos.le])).intervalIntegrable
  conv_lhs => rw [← abs_of_pos (by positivity : 0 < 2 * ε), ← abs_mul, hderiv_eq, abs_neg]
  have hmono : |∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) * h s| ≤
      ∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) * M := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans
      (intervalIntegral.integral_mono_on ht_pos.le hKh_int.norm (hK_int.mul_const M) fun s hs ↦ ?_)
    have hK_nn : 0 ≤ (x / (t - s)) * halfLineHeatKernel ε x (t - s) :=
      mul_nonneg (div_nonneg hx.le (sub_nonneg.mpr hs.2))
        (halfLineHeatKernel_nonneg hε.le (sub_nonneg.mpr hs.2) x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
    exact mul_le_mul_of_nonneg_left (hM s ⟨hs.1, hs.2.trans htT⟩) hK_nn
  calc _ ≤ ∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) * M := hmono
    _ = M * ∫ s in (0 : ℝ)..t, (x / (t - s)) * halfLineHeatKernel ε x (t - s) := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
    _ = M * (2 * gaussianQ (x / Real.sqrt (2 * ε * t))) := by
        rw [integral_x_div_t_mul_halfLineHeatKernel hε hx ht_pos]

/-- Uniform bound on `2 ε |∂_x (boundaryLayerPotential ε h)|` via `2 Q ≤ 1`. -/
theorem boundaryLayerPotential_deriv_x_bound {ε T M : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) (hM : ∀ s ∈ Icc 0 T, |h s| ≤ M) :
    ∀ x > 0, ∀ t ∈ Ioc 0 T, 2 * ε * |deriv (fun z ↦ boundaryLayerPotential ε h z t) x| ≤ M := by
  intro x hx t ht
  have hQ_le1 : 2 * gaussianQ (x / Real.sqrt (2 * ε * t)) ≤ 1 := by
    have hq := antitone_gaussianQ (div_nonneg hx.le (Real.sqrt_nonneg (2 * ε * t)))
    rw [gaussianQ_zero] at hq; linarith
  exact (boundaryLayerPotential_deriv_x_le_gaussianQ hε hT hh hM hx ht).trans
    ((mul_le_mul_of_nonneg_left hQ_le1
      ((abs_nonneg (h 0)).trans (hM 0 ⟨le_rfl, hT⟩))).trans_eq (mul_one M))

/-- Exponential spatial growth bound for `∂_x w^ε(x, t)` on `(0, ∞) × [t₁, t₂]` (`0 < t₁ ≤ t₂`). -/
theorem robinHeatSolution_deriv_x_exp_growth {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε t₁ t₂ : ℝ}
    (hε : 0 < ε) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ x > 0, ∀ t ∈ Icc t₁ t₂,
      |deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) x| ≤ C * Real.exp (A * x) := by
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
  obtain ⟨C₀, A₀, hC₀, hA₀, hbd0⟩ :=
    initialNeumannHeatSol_exp_growth (k := k) (j := j) hu₀ hε ht₂_pos
  have hh_cont := continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε
  obtain ⟨M_h, hM_h, h_bd_h⟩ :=
    robinBoundaryDensity_bound_on_Icc (k := k) (j := j) hu₀ hub hε ht₂_pos.le
  let C : ℝ := ((M₀ + |k|) * C₀ + M_h + 1) / (2 * ε)
  have hC : 0 < C := by
    have : 0 ≤ (M₀ + |k|) * C₀ := mul_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) hC₀.le
    positivity
  refine ⟨C, A₀, hC, hA₀, fun x hx t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht.1
  have hb0 := initialNeumannHeatSol_deriv_x_bound (k := k) (j := j) hu₀ hε x ht_pos
  have hw₀_le : initialNeumannHeatSol k j u₀ ε x t ≤ C₀ * Real.exp (A₀ * x) :=
    (le_abs_self _).trans (hbd0 x hx.le t ⟨ht_pos.le, ht.2⟩)
  have hb1 := boundaryLayerPotential_deriv_x_bound hε ht₂_pos.le hh_cont h_bd_h x hx t ⟨ht_pos,
    ht.2⟩
  have hexp_ge : 1 ≤ Real.exp (A₀ * x) := Real.one_le_exp (mul_nonneg hA₀.le hx.le)
  have h2ε_le : 2 * ε * |deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) x| ≤
      ((M₀ + |k|) * C₀ + M_h + 1) * Real.exp (A₀ * x) := by
    calc _ ≤ 2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| +
          2 * ε * |deriv (fun z ↦
            boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x| := by
          rw [robinHeatSolution_deriv_x_eq hu₀ hub hε hx ht_pos, ← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (M₀ + |k|) * (C₀ * Real.exp (A₀ * x)) + M_h * Real.exp (A₀ * x) :=
          add_le_add (hb0.trans (mul_le_mul_of_nonneg_left hw₀_le
            (add_nonneg hu₀.1 (abs_nonneg k)))) (hb1.trans (le_mul_of_one_le_right hM_h hexp_ge))
      _ ≤ ((M₀ + |k|) * C₀ + M_h + 1) * Real.exp (A₀ * x) := by linarith [Real.exp_pos (A₀ * x)]
  rw [← le_div_iff₀' (by positivity : 0 < 2 * ε)] at h2ε_le
  exact h2ε_le.trans_eq (by dsimp only [C]; ring)

/-! ### 4. Joint and one-sided Robin boundary limits and initial layer decay -/

/-- Joint boundary limit `(x, t) → (0, t₀)` in `quarterPlane` for the boundary-layer normal
derivative: `2 ε ∂_x (boundaryLayerPotential ε h)(x, t) → -h(t₀)`. -/
theorem tendsto_boundaryLayerPotential_deriv_x_joint {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    Tendsto (fun p : ℝ × ℝ ↦ 2 * ε * deriv (fun z ↦ boundaryLayerPotential ε h z p.2) p.1)
      (𝓝[quarterPlane] (0, t₀)) (𝓝 (-h t₀)) := by
  have h_pos_lim : Tendsto (fun p : ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..p.2, (p.1 / (p.2 - s)) * halfLineHeatKernel ε p.1 (p.2 - s) * h s)
      (𝓝[quarterPlane] (0, t₀)) (𝓝 (h t₀)) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hh t₀ ht₀.le) (η / 3) (by positivity)
    let δ := min (t₀ / 4) (min (δ₁ / 3) (1 / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have h_ev_t : ∀ᶠ p : ℝ × ℝ in 𝓝[quarterPlane] (0, t₀), |p.2 - t₀| < δ := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ |p.2 - t₀|) := (continuous_snd.sub continuous_const).abs
      have hc0 : Tendsto (fun p : ℝ × ℝ ↦ |p.2 - t₀|) (𝓝 ((0 : ℝ), t₀)) (𝓝 0) := by
        simpa using (hc.continuousAt (x := ((0 : ℝ), t₀))).tendsto
      exact (hc0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
    have hQ_lim : Tendsto (fun p : ℝ × ℝ ↦ 2 * gaussianQ (p.1 / Real.sqrt (2 * ε * p.2)))
        (𝓝[quarterPlane] (0, t₀)) (𝓝 1) := by
      have harg_cont : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (2 * ε * p.2)) (0, t₀) :=
        continuousAt_fst.div (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul continuousAt_snd)) (Real.sqrt_pos.mpr (by positivity)).ne'
      have h0 : Tendsto (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (2 * ε * p.2))
          (𝓝 ((0 : ℝ), t₀)) (𝓝 0) := by simpa using harg_cont.tendsto
      have hq := (continuous_gaussianQ.continuousAt.tendsto.comp h0).const_mul 2
      rw [gaussianQ_zero] at hq; norm_num at hq; exact hq.mono_left nhdsWithin_le_nhds
    have h_ev1 : ∀ᶠ p : ℝ × ℝ in 𝓝[quarterPlane] (0, t₀),
        |h t₀| * |2 * gaussianQ (p.1 / Real.sqrt (2 * ε * p.2)) - 1| < η / 3 := by
      have h1 : Tendsto
          (fun p : ℝ × ℝ ↦ |h t₀| * |2 * gaussianQ (p.1 / Real.sqrt (2 * ε * p.2)) - 1|)
          (𝓝[quarterPlane] (0, t₀)) (𝓝 0) := by
        simpa using ((hQ_lim.sub_const 1).abs).const_mul |h t₀|
      exact h1.eventually (gt_mem_nhds (by positivity : 0 < η / 3))
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : 0 ≤ t₀ + 1)) ((hh.norm).mono Icc_subset_Ici_self)
    let M_h := ‖h s₀‖ + |h t₀|
    let C_tail := (t₀ + 1) * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ * M_h
    have h_ev2 : ∀ᶠ p : ℝ × ℝ in 𝓝[quarterPlane] (0, t₀), p.1 * C_tail < η / 3 := by
      have hc2 : Continuous (fun p : ℝ × ℝ ↦ p.1 * C_tail) := continuous_fst.mul continuous_const
      have hc20 : Tendsto (fun p : ℝ × ℝ ↦ p.1 * C_tail) (𝓝 ((0 : ℝ), t₀)) (𝓝 0) := by
        simpa using (hc2.continuousAt (x := ((0 : ℝ), t₀))).tendsto
      exact (hc20.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity : 0 < η / 3))
    filter_upwards [self_mem_nhdsWithin, h_ev_t, h_ev1, h_ev2]
      with ⟨x, t⟩ ⟨hx_pos, ht_pos⟩ htd hx1 hx2
    rw [Real.dist_eq]
    have ht_δ_pos : 0 < t - δ := by
      have := (abs_lt.mp htd).1; have : δ ≤ t₀ / 4 := min_le_left _ _; linarith
    have ht_ub : t ≤ t₀ + 1 := by
      have := (abs_lt.mp htd).2; have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    let K : ℝ → ℝ := fun s ↦ (x / (t - s)) * halfLineHeatKernel ε x (t - s)
    have hK_eq := dirichletKernel_continuousOn_Icc hε hx_pos t
    have hK_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable K volume a b :=
      fun a b ha hab hb ↦
      (hK_eq.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
    have hK_diff_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
        IntervalIntegrable (fun s ↦ K s * (h s - h t₀)) volume a b := fun a b ha hab hb ↦ by
      rw [show (fun s ↦ K s * (h s - h t₀)) = fun s ↦ K s * h s - K s * h t₀ from
        funext fun s ↦ by ring]
      exact (((hK_eq.mul (hh.mono Icc_subset_Ici_self)).mono
        (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable).sub
        ((hK_int a b ha hab hb).mul_const (h t₀))
    have h_int_K := integral_x_div_t_mul_halfLineHeatKernel hε hx_pos ht_pos
    have hQ_le1 : 2 * gaussianQ (x / Real.sqrt (2 * ε * t)) ≤ 1 := by
      have hq := antitone_gaussianQ (div_nonneg hx_pos.le (Real.sqrt_nonneg (2 * ε * t)))
      rw [gaussianQ_zero] at hq; linarith
    have h_eq1 : (∫ s in (0 : ℝ)..t, K s * h s) - h t₀ = h t₀ * ((∫ s in (0 : ℝ)..t, K s) - 1) +
        ((∫ s in (0 : ℝ)..(t - δ), K s * (h s - h t₀)) +
          ∫ s in (t - δ)..t, K s * (h s - h t₀)) := by
      have hKh_int : IntervalIntegrable (fun s ↦ K s * h s) volume 0 t :=
        ((hK_eq.mul (hh.mono Icc_subset_Ici_self)).mono
          (by rw [uIcc_of_le ht_pos.le])).intervalIntegrable
      have hsub : (∫ s in (0 : ℝ)..t, K s * (h s - h t₀)) =
          (∫ s in (0 : ℝ)..t, K s * h s) - h t₀ * (∫ s in (0 : ℝ)..t, K s) := by
        rw [show (fun s ↦ K s * (h s - h t₀)) = fun s ↦ K s * h s - h t₀ * K s from
          funext fun s ↦ by ring,
          intervalIntegral.integral_sub hKh_int ((hK_int 0 t le_rfl ht_pos.le le_rfl).const_mul _),
          intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hK_diff_int 0 (t - δ) le_rfl ht_δ_pos.le (by linarith))
        (hK_diff_int (t - δ) t ht_δ_pos.le (by linarith) le_rfl)] at hsub; linarith
    have h_t1 : |h t₀ * ((∫ s in (0 : ℝ)..t, K s) - 1)| < η / 3 := by
      rwa [abs_mul, show (∫ s in (0 : ℝ)..t, K s) =
        2 * gaussianQ (x / Real.sqrt (2 * ε * t)) from h_int_K]
    have h_t2 : |∫ s in (t - δ)..t, K s * (h s - h t₀)| ≤ η / 3 := by
      have hle1 : |∫ s in (t - δ)..t, K s * (h s - h t₀)| ≤
          ∫ s in (t - δ)..t, K s * (η / 3) := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith)
            (hK_diff_int (t - δ) t ht_δ_pos.le (by linarith) le_rfl).norm
            ((hK_int (t - δ) t ht_δ_pos.le (by linarith) le_rfl).mul_const _) fun s ⟨hs1, hs2⟩ ↦ ?_)
        have hK_nn : 0 ≤ K s := by
          rcases eq_or_lt_of_le hs2 with rfl | _
          · simp [K, halfLineHeatKernel_def]
          · exact mul_nonneg (div_nonneg hx_pos.le (sub_nonneg.mpr hs2))
              (halfLineHeatKernel_nonneg hε.le (sub_nonneg.mpr hs2) x)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
        have hdist : dist s t₀ < δ₁ := by
          have h3 : δ ≤ δ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp htd).1, (abs_lt.mp htd).2]
        have hhs := hδ₁_sub (mem_Ici.mpr (le_trans ht_δ_pos.le hs1)) hdist
        rw [Real.dist_eq] at hhs; exact mul_le_mul_of_nonneg_left hhs.le hK_nn
      have hle2 : ∫ s in (t - δ)..t, K s * (η / 3) ≤ (η / 3) * (∫ s in (0 : ℝ)..t, K s) := by
        rw [intervalIntegral.integral_mul_const, mul_comm _ (η / 3)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hK_int 0 (t - δ) le_rfl ht_δ_pos.le (by linarith))
          (hK_int (t - δ) t ht_δ_pos.le (by linarith) le_rfl)]
        exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht_δ_pos.le fun _ ⟨_, hs2⟩ ↦
          mul_nonneg (div_nonneg hx_pos.le (by linarith [hδ, hs2]))
            (halfLineHeatKernel_nonneg hε.le (by linarith [hδ, hs2]) x))
      calc _ ≤ (η / 3) * (∫ s in (0 : ℝ)..t, K s) := hle1.trans hle2
        _ ≤ (η / 3) * 1 := by rw [h_int_K]; exact mul_le_mul_of_nonneg_left hQ_le1 (by positivity)
        _ = η / 3 := mul_one _
    have h_t3 : |∫ s in (0 : ℝ)..(t - δ), K s * (h s - h t₀)| < η / 3 := by
      have hle1 : |∫ s in (0 : ℝ)..(t - δ), K s * (h s - h t₀)| ≤
          ∫ s in (0 : ℝ)..(t - δ), x * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ * M_h := by
        refine (intervalIntegral.norm_integral_le_integral_norm ht_δ_pos.le).trans
          (intervalIntegral.integral_mono_on ht_δ_pos.le
            (hK_diff_int 0 (t - δ) le_rfl ht_δ_pos.le (by linarith)).norm
            intervalIntegrable_const fun s ⟨hs1, hs2⟩ ↦ ?_)
        have hts_ge : δ ≤ t - s := by linarith
        have hts_pos : 0 < t - s := lt_of_lt_of_le hδ hts_ge
        have hK_nn : 0 ≤ K s := mul_nonneg (div_nonneg hx_pos.le hts_pos.le)
          (halfLineHeatKernel_nonneg hε.le hts_pos.le x)
        have hK_le : K s ≤ x * δ⁻¹ * (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ := by
          dsimp only [K]; rw [halfLineHeatKernel_def, div_eq_mul_inv]
          have h1 : (t - s)⁻¹ ≤ δ⁻¹ := (inv_le_inv₀ hts_pos hδ).mpr hts_ge
          have h2 : (Real.sqrt (4 * Real.pi * ε * (t - s)))⁻¹ ≤
              (Real.sqrt (4 * Real.pi * ε * δ))⁻¹ :=
            (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_pos.mpr (by positivity))).mpr
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hts_ge (by positivity)))
          have h3 : Real.exp (-x ^ 2 / (4 * ε * (t - s))) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))
          exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hx_pos.le) (mul_le_mul h2 h3
            (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
        exact mul_le_mul hK_le ((abs_sub _ _).trans (add_le_add (hs₀ ⟨hs1, by linarith⟩) le_rfl))
          (abs_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
      exact lt_of_le_of_lt (hle1.trans ((mul_le_mul_of_nonneg_right
        (show t - δ ≤ t₀ + 1 by linarith) (by positivity)).trans_eq
        (by dsimp only [C_tail]; ring))) hx2
    rw [h_eq1]
    calc _ ≤ |h t₀ * ((∫ s in (0 : ℝ)..t, K s) - 1)| +
          (|∫ s in (0 : ℝ)..(t - δ), K s * (h s - h t₀)| +
            |∫ s in (t - δ)..t, K s * (h s - h t₀)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ < η / 3 + (η / 3 + η / 3) := add_lt_add h_t1 (add_lt_add_of_lt_of_le h_t3 h_t2)
      _ = η := by ring
  refine h_pos_lim.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ⟨x, t⟩ ⟨hx, ht⟩
  have hdx := (boundaryLayerPotential_smooth_and_heat hε hh).2 x hx t ht
  rw [hdx.2.1.deriv, ← layerKernelMoment_1_1_eq ht.le]; field_simp [hε.ne']

/-- Joint Robin boundary condition as `(x, t) → (0, t₀)` in `quarterPlane`:
`2 ε ∂_x w^ε(x, t) + (u_b(t₀) - (-1)^{j+1} k) w^ε(0, t₀) → 0`. -/
theorem tendsto_robinHeatSolution_deriv_x_joint {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) :
    Tendsto (fun p : ℝ × ℝ ↦
      2 * ε * deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z p.2) p.1 +
        shiftedBurgersVel k j (u_b t₀) * robinHeatSolution k j u₀ u_b ε 0 t₀)
      (𝓝[quarterPlane] (0, t₀)) (𝓝 0) := by
  have hh_cont := continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      2 * ε * deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z p.2) p.1)
      (𝓝[quarterPlane] (0, t₀)) (𝓝 0) := by
    have hL : 0 ≤ (M₀ + |k|) / (2 * ε) :=
      div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
    have hφ_b : ∀ y, |initialHeatExtension k j u₀ ε y| ≤
        Real.exp (((M₀ + |k|) / (2 * ε)) * |y|) := fun y ↦ by
      rw [abs_of_pos (initialHeatExtension_pos k j u₀ ε y)]
      exact initialHeatExtension_le_exp (k := k) (j := j) hu₀ hε y
    have hc0 : ContinuousOn
        (Function.uncurry (gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 1))
        (univ ×ˢ Ioi 0) := by
      simpa only [Nat.cast_zero, contDiffOn_zero] using
        gaussConvMoment_contDiffOn hL (continuous_initialHeatExtension hu₀ ε).aestronglyMeasurable
          hφ_b hε 0 1 1
    have h_at0 : gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 1 0 t₀ = 0 := by
      have hp := initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε
      have h0 := (hp.2.1 0 t₀ ht₀).2.1.deriv
      rw [hp.2.2 t₀ ht₀] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left
        (neg_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity)))
    have ht_lim : Tendsto
        (fun p : ℝ × ℝ ↦ -(gaussConvMoment (initialHeatExtension k j u₀ ε) ε 1 1 p.1 p.2))
        (𝓝[quarterPlane] (0, t₀)) (𝓝 0) := by
      simpa [Function.uncurry, h_at0] using
        (hc0.continuousAt (x := ((0 : ℝ), t₀)) ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          ⟨mem_univ _, ht₀⟩)).tendsto.neg.mono_left nhdsWithin_le_nhds
    refine ht_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ⟨x, t⟩ ⟨_, ht⟩
    have hdx0 := (initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε).2.1 x t ht
    rw [hdx0.2.1.deriv]; field_simp [hε.ne']
  have h2 := tendsto_boundaryLayerPotential_deriv_x_joint hε ht₀ hh_cont
  have h_sum_lim := (h1.add h2).add_const
    (shiftedBurgersVel k j (u_b t₀) * robinHeatSolution k j u₀ u_b ε 0 t₀)
  have h_zero : 0 + -robinBoundaryDensity k j u₀ u_b ε t₀ +
      shiftedBurgersVel k j (u_b t₀) * robinHeatSolution k j u₀ u_b ε 0 t₀ = 0 := by
    rw [robinBoundaryDensity_eq_mul_robinHeatSolution hu₀ hub hε ht₀.le]; ring
  rw [h_zero] at h_sum_lim
  refine h_sum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ⟨x, t⟩ ⟨hx, ht⟩
  rw [robinHeatSolution_deriv_x_eq hu₀ hub hε hx ht]; ring

/-- One-sided spatial derivative at `x = 0+` and exact Robin boundary condition for
`robinHeatSolution` at every `t > 0`. -/
theorem robinHeatSolution_hasDerivWithinAt_zero {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ∀ t > 0,
      HasDerivWithinAt (fun z ↦ robinHeatSolution k j u₀ u_b ε z t)
        (-(shiftedBurgersVel k j (u_b t) / (2 * ε)) * robinHeatSolution k j u₀ u_b ε 0 t)
        (Ici 0) 0 ∧
      2 * ε * derivWithin (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) (Ici 0) 0 +
        (u_b t - (-1 : ℝ) ^ (j + 1) * k) * robinHeatSolution k j u₀ u_b ε 0 t = 0 := by
  intro t ht
  let f : ℝ → ℝ := fun z ↦ robinHeatSolution k j u₀ u_b ε z t
  let L : ℝ := -(shiftedBurgersVel k j (u_b t) / (2 * ε)) * f 0
  have h_map : Tendsto (fun x : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝[quarterPlane] (0, t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (((continuous_id.prodMk continuous_const).continuousAt
        (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact ⟨hx, ht⟩
  have h_deriv_lim : Tendsto (fun x : ℝ ↦ deriv f x) (𝓝[>] 0) (𝓝 L) := by
    have h1 := (((tendsto_robinHeatSolution_deriv_x_joint (k := k) (j := j) hu₀ hub hε ht).comp
      h_map).sub_const (shiftedBurgersVel k j (u_b t) * f 0)).const_mul (2 * ε)⁻¹
    rw [show (2 * ε)⁻¹ * (0 - shiftedBurgersVel k j (u_b t) * f 0) =
      L by dsimp only [L]; ring] at h1
    refine h1.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def, f]; field_simp [hε.ne']; ring
  have hf_cont : ContinuousOn f (Ici 0) := (continuousOn_robinHeatSolution hu₀ hub hε).comp
    (continuous_id.prodMk continuous_const).continuousOn fun z hz ↦ ⟨hz, ht.le⟩
  have h_slope_lim : Tendsto (slope f 0) (𝓝[Ici 0 \ {0}] 0) (𝓝 L) := by
    have hI : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hI, Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp h_deriv_lim η hη))
    filter_upwards [mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ,
      fun x ⟨hx1, hx2⟩ ↦ show x ∈ Ioo 0 δ from ⟨hx2, hx1⟩⟩] with x ⟨hx0, hxδ⟩
    obtain ⟨c, ⟨hc0, _⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx0
      (hf_cont.mono Icc_subset_Ici_self) fun c hc ↦
        ((robinHeatSolution_smooth_heat hu₀ hub hε).2 c hc.1 t ht).2.1
    have hdist := hδ_sub (show c ∈ Metric.ball (0 : ℝ) δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc0]; linarith) hc0
    rwa [hc_eq, show (f x - f 0) / (x - 0) = slope f 0 x from by simp [slope_def_field]] at hdist
  have h_hdw := hasDerivWithinAt_iff_tendsto_slope.mpr h_slope_lim
  refine ⟨h_hdw, ?_⟩
  rw [h_hdw.derivWithin (uniqueDiffWithinAt_Ici 0)]
  dsimp only [L, f]; rw [shiftedBurgersVel_def]; field_simp [hε.ne']; ring

/-- Small-time decay `t → 0+` of the boundary layer potential and its `x`-derivative at any
fixed interior point `x > 0`. -/
theorem tendsto_boundaryLayerPotential_deriv_x_t_zero {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 0)) :
    Tendsto (fun t ↦ boundaryLayerPotential ε h x t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t ↦ deriv (fun z ↦ boundaryLayerPotential ε h z t) x) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · have hc := boundaryLayerPotential_continuousOn hε hh (x := (x, 0)) ⟨hx.le, le_rfl⟩
    have h0 : boundaryLayerPotential ε h x 0 = 0 := by simp [boundaryLayerPotential_def]
    have hmap : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝[Ici 0 ×ˢ Ici 0] (x, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (((continuous_const.prodMk continuous_id).continuousAt
          (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact ⟨hx.le, ht.le⟩
    simpa [Function.comp_def, Function.uncurry, h0] using hc.tendsto.comp hmap
  · obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      (hh.norm.mono Icc_subset_Ici_self)
    let M : ℝ := ‖h s₀‖
    have h_sqrt0 : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * ε * t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * ε * t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [Function.comp_def] using
            ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
              (x := (0 : ℝ))).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.sqrt_pos.mpr (mul_pos (by positivity) ht)
    have hq0 : Tendsto (fun t : ℝ ↦ (M / (2 * ε)) * (2 * gaussianQ (x / Real.sqrt (2 * ε * t))))
        (𝓝[>] 0) (𝓝 0) := by
      have hq := tendsto_gaussianQ_atTop.comp
        (((Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero).comp h_sqrt0).congr
          fun t ↦ (div_eq_mul_inv x _).symm)
      simpa using (hq.const_mul 2).const_mul (M / (2 * ε))
    refine squeeze_zero_norm' ?_ hq0
    filter_upwards [mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one,
      fun t ⟨ht1, ht0⟩ ↦ show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1.le⟩⟩] with t ht
    rw [Real.norm_eq_abs, show (M / (2 * ε)) * (2 * gaussianQ (x / Real.sqrt (2 * ε * t))) =
        (M * (2 * gaussianQ (x / Real.sqrt (2 * ε * t)))) / (2 * ε) by ring,
      le_div_iff₀' (by positivity : 0 < 2 * ε)]
    exact boundaryLayerPotential_deriv_x_le_gaussianQ hε zero_le_one hh (fun s hs ↦ hs₀ hs) hx ht

end Papers.arxiv_2408_08748
