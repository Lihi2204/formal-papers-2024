module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stable-Like Lévy Measures, Characteristic Exponents, and Nonlocal Kinetic Operators

Stable-like Lévy measures, annulus balance equivalence, small/large jump splitting, radial
constants, characteristic exponents with scaling, nonlocal kinetic generators and formal duals,
and non-vacuity witnesses for Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Stable-like kernels and Lévy measures**: `scaledKernel`, `isStableLikeKernel_scaledKernel`,
  `stableLikeLevyMeasure`, `isLevyMeasure_stableLikeLevyMeasure`,
  `integral_annulus_stableLikeLevyMeasure_eq_zero`,
  `forall_integral_annulus_stableLikeLevyMeasure_eq_zero_iff`,
  `exists_measurable_bounded_annulus_eq_zero_not_spherical_balance`,
  `ae_integral_sphereSurfaceMeasure_eq_zero_iff`, `smallJumpMeasure0`, `largeJumpMeasure1`,
  `smallJumpMeasure0_add_largeJumpMeasure1`.
* **Radial constants**: `cZero`, `cHat`, `cZeroStar`, `cZero_pos`, `cHat_pos`,
  `cZeroStar_eq_cZero_add_cHat`, `largeJumpMass_bounds`.
* **Characteristic exponents and scaling**: `kineticLevyExponent`,
  `kineticLevyExponent_eq_ballLevyExponent`, `re_kineticLevyExponent_nonneg`,
  `kineticLevyExponent_scaled`.
* **Kinetic operators**: `velocityLevyGenerator`, `kineticOperator`, `dualKineticOperator`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: `\label{Ka1}`, and kinetic
    operators $\mathscr{L}^\nu$, $\mathscr{K}_\nu$, $\mathscr{K}_\nu^*$.
  * Section 1.3: small/large jump Lévy measures $\nu^{(0)}, \nu^{(1)}$.
  * Section 2: constants $c_0$, $\hat c$, $c_0^*$, and `\label{C0}`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section LevyMeasures

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Scaled stable-like kernel $\kappa_\lambda(w) := \kappa(\lambda^{1/\alpha} w)$. -/
@[expose] def scaledKernel (α lam : ℝ) (κ : Ed → ℝ) : Ed → ℝ :=
  fun w ↦ κ (lam ^ (1 / α) • w)

theorem scaledKernel_def (α lam : ℝ) (κ : Ed → ℝ) (w : Ed) :
    scaledKernel α lam κ w = κ (lam ^ (1 / α) • w) := rfl

/-- Rescaling preserves `IsStableLikeKernel` with the exact same bounds $\kappa_0, \kappa_1$. -/
@[expose] def isStableLikeKernel_scaledKernel {α lam : ℝ} (hlam : 0 < lam) {κ : Ed → ℝ}
    (hκ : IsStableLikeKernel κ) :
    IsStableLikeKernel (scaledKernel α lam κ) where
  κ₀ := hκ.κ₀
  κ₁ := hκ.κ₁
  κ₀_pos := hκ.κ₀_pos
  κ₀_le_κ₁ := hκ.κ₀_le_κ₁
  measurable_κ := hκ.measurable_κ.comp (measurable_id.const_smul (lam ^ (1 / α)))
  lower w := hκ.lower _
  upper w := hκ.upper _
  balance r hr := by
    have hlam_pos : 0 < lam ^ (1 / α) := Real.rpow_pos_of_pos hlam (1 / α)
    simpa [scaledKernel, smul_smul, mul_comm r (lam ^ (1 / α))] using
      hκ.balance (lam ^ (1 / α) * r) (mul_pos hlam_pos hr)

/-- The stable-like velocity jump Lévy measure $\nu(dw) = \kappa(w) \|w\|^{-(d + \alpha)}\,dw$
on $\mathbb{R}^d$. -/
@[expose] def stableLikeLevyMeasure (α : ℝ) (κ : Ed → ℝ) : Measure Ed :=
  (volume : Measure Ed).withDensity
    fun w ↦ ENNReal.ofReal (if w = 0 then 0 else κ w * ‖w‖ ^ (-(d + α : ℝ)))

theorem stableLikeLevyMeasure_def (α : ℝ) (κ : Ed → ℝ) :
    stableLikeLevyMeasure α κ = (volume : Measure Ed).withDensity
      fun w ↦ ENNReal.ofReal (if w = 0 then 0 else κ w * ‖w‖ ^ (-(d + α : ℝ))) := rfl

private lemma measurable_stableLikeDensity (α : ℝ) {κ : Ed → ℝ} (hκ_meas : Measurable κ) :
    Measurable fun w : Ed ↦
      ENNReal.ofReal (if w = 0 then 0 else κ w * ‖w‖ ^ (-(d + α : ℝ))) := by
  refine Measurable.ennreal_ofReal ?_
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact hκ_meas.mul (continuous_norm.measurable.pow_const _)

/-- For $\alpha \in (0, 2)$ and $d \ge 1$, `stableLikeLevyMeasure α κ` satisfies
`ProbabilityTheory.IsLevyMeasure`. -/
theorem isLevyMeasure_stableLikeLevyMeasure (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    IsLevyMeasure (stableLikeLevyMeasure α κ) := by
  have : NeZero d := ⟨by omega⟩
  have hmeas := measurable_stableLikeDensity α hκ.measurable_κ
  refine ⟨?_, ?_⟩
  · rw [stableLikeLevyMeasure_def, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ (measure_singleton 0)
  · have hbound : ∀ w : Ed,
        ENNReal.ofReal (min (‖w‖ ^ 2) 1) *
          ENNReal.ofReal (if w = 0 then 0 else κ w * ‖w‖ ^ (-(d + α : ℝ))) ≤
        ENNReal.ofReal hκ.κ₁ *
          ENNReal.ofReal (min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · rw [ite_eq_right hw, ← ENNReal.ofReal_mul (le_min (sq_nonneg _) zero_le_one),
          ← ENNReal.ofReal_mul (hκ.κ₀_pos.le.trans hκ.κ₀_le_κ₁)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hup : κ w ≤ hκ.κ₁ := hκ.upper w
        have hr_nonneg : 0 ≤ min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ)) := by positivity
        calc min (‖w‖ ^ 2) 1 * (κ w * ‖w‖ ^ (-(d + α : ℝ)))
            = κ w * (min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) := by ring
          _ ≤ hκ.κ₁ * (min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) :=
              mul_le_mul_of_nonneg_right hup hr_nonneg
    have hlint_le : ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1) ∂(stableLikeLevyMeasure α κ) ≤
        ENNReal.ofReal hκ.κ₁ *
          ∫⁻ w : Ed, ENNReal.ofReal (min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) := by
      rw [stableLikeLevyMeasure_def,
        lintegral_withDensity_eq_lintegral_mul _ hmeas (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_mono fun w ↦ (mul_comm _ _).trans_le (hbound w)
    have hsplit_int : Integrable (fun w : Ed ↦
        min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) volume := by
      let g : ℝ → ℝ := fun r ↦ min (r ^ 2) 1 * r ^ (-(d + α : ℝ))
      change Integrable (fun w : Ed ↦ g ‖w‖) volume
      rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
      have hIoi : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) := by
        ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun hr ↦ (lt_or_ge r 1).imp (fun h ↦ ⟨hr, h⟩) id,
          fun h ↦ h.elim And.left (lt_of_lt_of_le zero_lt_one)⟩
      rw [hIoi, integrableOn_union]
      refine ⟨?_, ?_⟩
      · have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 - α)) (Ioo 0 1) := by
          rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)]
          linarith
        refine hint1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
        have hr0 : 0 < r := hr.1
        have hr1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        rw [smul_eq_mul]
        dsimp [g]
        rw [min_eq_left hr1, ← Real.rpow_natCast r (d - 1), ← Real.rpow_natCast r 2,
          ← mul_assoc, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        congr 1
        rw [Nat.cast_sub hd, Nat.cast_one, Nat.cast_two]
        ring
      · have hIoi1 : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - α)) (Ioi 1) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        have hint2 : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - α)) (Ici 1) :=
          hIoi1.congr_set_ae Ioi_ae_eq_Ici.symm
        refine hint2.congr_fun (fun r hr ↦ ?_) measurableSet_Ici
        have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
        have hr1 : 1 ≤ r ^ 2 := by nlinarith [mem_Ici.1 hr]
        rw [smul_eq_mul]
        dsimp [g]
        rw [min_eq_right hr1, one_mul, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0]
        congr 1
        rw [Nat.cast_sub hd, Nat.cast_one]
        ring
    have hlint_lt : ∫⁻ w : Ed,
        ENNReal.ofReal (min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ))) < ∞ := by
      have hpos : 0 ≤ᵐ[volume] fun w : Ed ↦ min (‖w‖ ^ 2) 1 * ‖w‖ ^ (-(d + α : ℝ)) :=
        ae_of_all _ fun w ↦ by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hsplit_int hpos]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_lt)

private lemma integrable_annulus_polar_prod (α : ℝ) {κ : Ed → ℝ} (hκ_meas : Measurable κ)
    (hκ_lb : ∃ κ₀ > 0, ∀ w, κ₀ ≤ κ w) (hκ_ub : ∃ κ₁ : ℝ, ∀ w, κ w ≤ κ₁)
    (R₀ R₁ : ℝ) (hR₀ : 0 < R₀) :
    Integrable (fun p : sphere (0 : Ed) 1 × ℝ ↦
      (if p.2 ∈ Icc R₀ R₁ then (p.2 ^ (-α) * κ (p.2 • p.1.1)) • p.1.1 else 0))
      ((sphereSurfaceMeasure d).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨κ₀, hκ₀, hlo⟩ := hκ_lb
  obtain ⟨κ₁, hhi⟩ := hκ_ub
  let K : Set (sphere (0 : Ed) 1 × ℝ) := univ ×ˢ Icc R₀ R₁
  have hK_meas : MeasurableSet K := MeasurableSet.univ.prod measurableSet_Icc
  have hg_eq : (fun p : sphere (0 : Ed) 1 × ℝ ↦
      if p.2 ∈ Icc R₀ R₁ then (p.2 ^ (-α) * κ (p.2 • p.1.1)) • p.1.1 else 0) =
      K.indicator (fun p ↦ (p.2 ^ (-α) * κ (p.2 • p.1.1)) • p.1.1) := by
    funext p; by_cases hp : p.2 ∈ Icc R₀ R₁ <;> simp [K, hp]
  have hmeas_raw : Measurable (fun p : sphere (0 : Ed) 1 × ℝ ↦
      (p.2 ^ (-α) * κ (p.2 • p.1.1)) • p.1.1) := by
    refine Measurable.smul
      (f := fun p : sphere (0 : Ed) 1 × ℝ ↦ p.2 ^ (-α) * κ (p.2 • p.1.1))
      (g := fun p : sphere (0 : Ed) 1 × ℝ ↦ p.1.1) ?_
      (measurable_subtype_coe.comp measurable_fst)
    exact (measurable_snd.pow_const (-α)).mul
      (hκ_meas.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
  have hK_fin : ((sphereSurfaceMeasure d).prod (volume.restrict (Ioi (0 : ℝ)))) K < ∞ := by
    dsimp [K]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _)
      ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top)
  rw [hg_eq, integrable_indicator_iff hK_meas]
  refine (integrableOn_const hK_fin.ne
    (C := max (R₀ ^ (-α)) (R₁ ^ (-α)) * κ₁)).mono'
    hmeas_raw.aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' hK_meas]
  refine ae_of_all _ fun p hp ↦ ?_
  have hp2_pos : 0 < p.2 := lt_of_lt_of_le hR₀ hp.2.1
  rw [norm_smul, Real.norm_eq_abs, show ‖p.1.1‖ = 1 by simp, mul_one,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hp2_pos.le _) (hκ₀.le.trans (hlo _)))]
  have hpow_le : p.2 ^ (-α) ≤ max (R₀ ^ (-α)) (R₁ ^ (-α)) := by
    by_cases hα0 : 0 ≤ -α
    · exact (Real.rpow_le_rpow hp2_pos.le hp.2.2 hα0).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hR₀ hp.2.1 (le_of_not_ge hα0)).trans (le_max_left _ _)
  exact mul_le_mul hpow_le (hhi _) (hκ₀.le.trans (hlo _))
    (le_max_of_le_left (Real.rpow_nonneg hR₀.le _))

private lemma integrableOn_radial_sphere_integral (α : ℝ) {κ : Ed → ℝ} (hκ_meas : Measurable κ)
    (hκ_lb : ∃ κ₀ > 0, ∀ w, κ₀ ≤ κ w) (hκ_ub : ∃ κ₁ : ℝ, ∀ w, κ w ≤ κ₁)
    (R₀ R₁ : ℝ) (hR₀ : 0 < R₀) :
    IntegrableOn (fun r : ℝ ↦
      r ^ (-α) • ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d)
      (Icc R₀ R₁) := by
  have hprod := (integrable_annulus_polar_prod α hκ_meas hκ_lb hκ_ub R₀ R₁ hR₀).integral_prod_right
  have hsub : Icc R₀ R₁ ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hR₀ hr.1
  refine (hprod.mono_measure (Measure.restrict_mono hsub le_rfl)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have hpull : (fun θ : sphere (0 : Ed) 1 ↦
      if r ∈ Icc R₀ R₁ then (r ^ (-α) * κ (r • θ.1)) • θ.1 else 0) =
      fun θ ↦ r ^ (-α) • (κ (r • θ.1) • θ.1) := by
    funext θ; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, smul_smul]
  rw [hpull, integral_smul]

private lemma integral_annulus_stableLikeLevyMeasure_eq_radial (hd : 1 ≤ d) {α : ℝ}
    {κ : Ed → ℝ} (hκ_meas : Measurable κ) (hκ_lb : ∃ κ₀ > 0, ∀ w, κ₀ ≤ κ w)
    (hκ_ub : ∃ κ₁ : ℝ, ∀ w, κ w ≤ κ₁) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) :
    ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) =
      ∫ r in Icc R₀ R₁,
        r ^ (-α) • ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ₀, hκ₀, hlo⟩ := hκ_lb
  obtain ⟨κ₁, hhi⟩ := hκ_ub
  let A : Set Ed := {w | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_sub : A ⊆ closedBall (0 : Ed) R₁ := fun w hw ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
  have hA_fin : volume A < ∞ := lt_of_le_of_lt (measure_mono hA_sub) measure_closedBall_lt_top
  have hmeas_dens := measurable_stableLikeDensity α hκ_meas
  let f : Ed → Ed := fun w ↦
    A.indicator (fun y ↦ (if y = 0 then 0 else κ y * ‖y‖ ^ (-(d + α : ℝ))) • y) w
  have hf_int : Integrable f volume := by
    have hmeas_raw : Measurable fun y : Ed ↦
        (if y = 0 then 0 else κ y * ‖y‖ ^ (-(d + α : ℝ))) • y :=
      (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hκ_meas.mul (continuous_norm.measurable.pow_const _))).smul measurable_id
    rw [show f = A.indicator fun y : Ed ↦
      (if y = 0 then 0 else κ y * ‖y‖ ^ (-(d + α : ℝ))) • y from rfl,
      integrable_indicator_iff hA_meas]
    refine (integrableOn_const
      (C := κ₁ * max (R₀ ^ (-(d + α : ℝ))) (R₁ ^ (-(d + α : ℝ))) * R₁) hA_fin.ne).mono'
      hmeas_raw.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' hA_meas]
    refine ae_of_all _ fun w hw ↦ ?_
    have hw0 : w ≠ 0 := fun h ↦ by
      rw [h] at hw; have hle : R₀ ≤ ‖(0 : Ed)‖ := hw.1; rw [norm_zero] at hle; linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [ite_eq_right hw0, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hκ₀.le.trans (hlo w)) (Real.rpow_nonneg hw_pos.le _))]
    have hpow_le : ‖w‖ ^ (-(d + α : ℝ)) ≤ max (R₀ ^ (-(d + α : ℝ))) (R₁ ^ (-(d + α : ℝ))) := by
      rcases le_or_gt 0 (-(d + α : ℝ)) with h0 | h0
      · exact (Real.rpow_le_rpow hw_pos.le hw.2 h0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hR₀ hw.1 h0.le).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul (hhi w) hpow_le (Real.rpow_nonneg hw_pos.le _)
      (hκ₀.le.trans ((hlo 0).trans (hhi 0)))) hw.2 (norm_nonneg w)
      (mul_nonneg (hκ₀.le.trans ((hlo 0).trans (hhi 0)))
        (le_max_of_le_left (Real.rpow_nonneg hR₀.le _)))
  have hf_eq : ∫ w in A, w ∂(stableLikeLevyMeasure α κ) = ∫ w, f w ∂volume := by
    rw [stableLikeLevyMeasure_def,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun w : Ed ↦ w) hA_meas,
      ← integral_indicator hA_meas]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ∈ A
    · dsimp [f]; rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ENNReal.toReal_ofReal]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hκ₀.le.trans (hlo w)) (Real.rpow_nonneg (norm_nonneg w) _)
    · simp [f, hw]
  have hprod_int := integrable_annulus_polar_prod α hκ_meas ⟨κ₀, hκ₀, hlo⟩ ⟨κ₁, hhi⟩ R₀ R₁ hR₀
  have hr_eq : ∀ θ : sphere (0 : Ed) 1, ∀ r ∈ Ioi (0 : ℝ),
      r ^ (d - 1) • f (r • θ.1) =
        if r ∈ Icc R₀ R₁ then (r ^ (-α) * κ (r • θ.1)) • θ.1 else 0 := by
    intro θ r hr
    have hr0 : 0 < r := hr
    have hrθ_norm : ‖r • θ.1‖ = r := by
      rw [norm_smul, show ‖θ.1‖ = 1 by simp, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    have hrθ_ne : r • θ.1 ≠ 0 := by rw [← norm_pos_iff, hrθ_norm]; exact hr0
    by_cases hmem : r ∈ Icc R₀ R₁
    · have hA_mem : r • θ.1 ∈ A :=
        ⟨by rw [hrθ_norm]; exact hmem.1, by rw [hrθ_norm]; exact hmem.2⟩
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, Set.indicator_of_mem hA_mem,
        ite_eq_right hrθ_ne, hrθ_norm, smul_smul, smul_smul]
      congr 1
      calc r ^ (d - 1) * (κ (r • θ.1) * r ^ (-(d + α : ℝ))) * r
          = κ (r • θ.1) * (r ^ ((d - 1 : ℕ) : ℝ) * r ^ (-(d + α : ℝ)) * r ^ (1 : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_one]; ring
        _ = κ (r • θ.1) * r ^ (((d : ℝ) - 1) + (-(d + α : ℝ)) + 1) := by
            rw [Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
        _ = r ^ (-α) * κ (r • θ.1) := by
            rw [show ((d : ℝ) - 1) + (-(d + α : ℝ)) + 1 = -α by ring]; ring
    · have hA_nmem : r • θ.1 ∉ A := fun h ↦ by
        have h' : R₀ ≤ ‖r • θ.1‖ ∧ ‖r • θ.1‖ ≤ R₁ := h
        rw [hrθ_norm] at h'; exact hmem h'
      simp [f, hmem, hA_nmem]
  let g : ℝ → Ed := fun r ↦
    r ^ (-α) • ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d
  calc ∫ w in A, w ∂(stableLikeLevyMeasure α κ)
      = ∫ w, f w ∂volume := hf_eq
    _ = ∫ θ : sphere (0 : Ed) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f (r • θ.1)) ∂sphereSurfaceMeasure d :=
        integral_eq_integral_sphereSurfaceMeasure hd hf_int
    _ = ∫ θ : sphere (0 : Ed) 1,
          ∫ r : ℝ, (if r ∈ Icc R₀ R₁ then (r ^ (-α) * κ (r • θ.1)) • θ.1 else 0)
            ∂(volume.restrict (Ioi (0 : ℝ))) ∂sphereSurfaceMeasure d := by
        congr 1; funext θ; exact setIntegral_congr_fun measurableSet_Ioi (hr_eq θ)
    _ = ∫ r : ℝ, (if r ∈ Icc R₀ R₁ then g r else 0) ∂(volume.restrict (Ioi (0 : ℝ))) := by
        rw [integral_integral_swap hprod_int]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        dsimp only
        by_cases hr : r ∈ Icc R₀ R₁
        · have hpull : (fun θ : sphere (0 : Ed) 1 ↦
              if r ∈ Icc R₀ R₁ then (r ^ (-α) * κ (r • θ.1)) • θ.1 else 0) =
              fun θ ↦ r ^ (-α) • (κ (r • θ.1) • θ.1) := by
            funext θ; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, smul_smul]
          rw [hpull, integral_smul]
          dsimp [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        · simp [hr]
    _ = ∫ r in Icc R₀ R₁, g r := by
        have hsub : Icc R₀ R₁ ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hR₀ hr.1
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
        by_cases hr : r ∈ Icc R₀ R₁
        · simp only [Set.indicator_of_mem (hsub hr), Set.indicator_of_mem hr,
            ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        · by_cases hr' : r ∈ Ioi (0 : ℝ)
          · simp only [Set.indicator_of_mem hr', Set.indicator_of_notMem hr,
              ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          · simp only [Set.indicator_of_notMem hr', Set.indicator_of_notMem hr]

/-- Annulus integral formula for $R_0 \le \|w\| \le R_1$:
$\int_{\{R_0 \le \|w\| \le R_1\}} w\,\nu(dw) =
\int_{(R_0, R_1]} r^{-\alpha}
\bigl(\int_{\mathbb{S}^{d-1}} \theta \kappa(r\theta)\,d\sigma(\theta)\bigr)\,dr$
and hence vanishes under `IsStableLikeKernel`. -/
theorem integral_annulus_stableLikeLevyMeasure_eq_zero (hd : 1 ≤ d) {α : ℝ}
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) :
    ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) = 0 := by
  rw [integral_annulus_stableLikeLevyMeasure_eq_radial hd hκ.measurable_κ
    ⟨hκ.κ₀, hκ.κ₀_pos, hκ.lower⟩ ⟨hκ.κ₁, hκ.upper⟩ hR₀]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
  rw [hκ.balance r (lt_of_lt_of_le hR₀ hr.1), smul_zero]

/-- Equivalence between spherical balance and annulus zero-integral for
continuous kernels $\kappa$. -/
theorem forall_integral_annulus_stableLikeLevyMeasure_eq_zero_iff (hd : 1 ≤ d) {α : ℝ}
    {κ : Ed → ℝ} (hκ_cont : Continuous κ) (hκ_lb : ∃ κ₀ > 0, ∀ w, κ₀ ≤ κ w)
    (hκ_ub : ∃ κ₁ : ℝ, ∀ w, κ w ≤ κ₁) :
    (∀ r : ℝ, 0 < r →
      ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d = 0) ↔
    (∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ ≤ R₁ →
      ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) = 0) := by
  constructor
  · intro hbal R₀ R₁ hR₀ _
    obtain ⟨κ₀, hκ₀, hlo⟩ := hκ_lb
    obtain ⟨κ₁, hhi⟩ := hκ_ub
    let hκ : IsStableLikeKernel κ :=
      { κ₀ := κ₀, κ₁ := max κ₀ κ₁, κ₀_pos := hκ₀, κ₀_le_κ₁ := le_max_left _ _,
        measurable_κ := hκ_cont.measurable, lower := hlo,
        upper := fun w ↦ (hhi w).trans (le_max_right _ _), balance := hbal }
    exact integral_annulus_stableLikeLevyMeasure_eq_zero hd hκ hR₀
  · intro hann r hr
    by_contra hne
    obtain ⟨κ₀, hκ₀, hlo⟩ := hκ_lb
    obtain ⟨κ₁, hhi⟩ := hκ_ub
    let g : ℝ → Ed := fun s ↦
      s ^ (-α) • ∫ θ : sphere (0 : Ed) 1, κ (s • θ.1) • θ.1 ∂sphereSurfaceMeasure d
    have hg_cont : ContinuousAt g r := by
      refine (Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).smul ?_
      refine continuousAt_of_dominated
        (F := fun s (θ : sphere (0 : Ed) 1) ↦ κ (s • θ.1) • θ.1)
        (bound := fun _ ↦ max |κ₀| |κ₁|) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun s ↦
          ((hκ_cont.measurable.comp
            ((measurable_id.const_smul s).comp measurable_subtype_coe)).smul
            measurable_subtype_coe).aestronglyMeasurable
      · exact Eventually.of_forall fun s ↦ ae_of_all _ fun θ ↦ by
          rw [norm_smul, Real.norm_eq_abs, show ‖θ.1‖ = 1 by simp, mul_one]
          exact abs_le.2 ⟨by linarith [hlo (s • θ.1), neg_abs_le κ₀, le_max_left |κ₀| |κ₁|],
            (hhi _).trans ((le_abs_self _).trans (le_max_right _ _))⟩
      · exact integrable_const _
      · exact ae_of_all _ fun θ ↦
          (hκ_cont.comp (continuous_id.smul continuous_const)).continuousAt.smul continuousAt_const
    have hgr_ne : g r ≠ 0 := smul_ne_zero (Real.rpow_pos_of_pos hr (-α)).ne' hne
    have hpos : 0 < ⟪g r, g r⟫ := real_inner_self_pos.2 hgr_ne
    have hcont_in : ContinuousAt (fun s ↦ ⟪g s, g r⟫) r := hg_cont.inner continuousAt_const
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.1 hcont_in (⟪g r, g r⟫ / 2) (half_pos hpos)
    let δ' := min (δ / 2) (r / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hr)
    have hIcc_pos : ∀ s ∈ Icc r (r + δ'), ⟪g r, g r⟫ / 2 < ⟪g s, g r⟫ := by
      intro s hs
      have hdist : dist s r < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
        linarith [hs.2, min_le_left (δ / 2) (r / 2)]
      have hlt := hδ hdist; rw [Real.dist_eq, abs_lt] at hlt; linarith
    let R₀ := r
    let R₁ := r + δ'
    have hR₀₁ : R₀ ≤ R₁ := le_add_of_nonneg_right hδ'_pos.le
    have hann_eq_g : ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) =
        ∫ s in Icc R₀ R₁, g s :=
      integral_annulus_stableLikeLevyMeasure_eq_radial hd hκ_cont.measurable
        ⟨κ₀, hκ₀, hlo⟩ ⟨κ₁, hhi⟩ hr
    have hg_int : IntegrableOn g (Icc R₀ R₁) :=
      integrableOn_radial_sphere_integral α hκ_cont.measurable ⟨κ₀, hκ₀, hlo⟩ ⟨κ₁, hhi⟩ R₀ R₁ hr
    have hzero_in : ∫ s in Icc R₀ R₁, ⟪g s, g r⟫ = 0 := by
      have hcomm : (∫ s in Icc R₀ R₁, ⟪g s, g r⟫) = ∫ s in Icc R₀ R₁, ⟪g r, g s⟫ :=
        setIntegral_congr_fun measurableSet_Icc fun s _ ↦ real_inner_comm (g r) (g s)
      rw [hcomm, integral_inner hg_int (g r), ← hann_eq_g, hann R₀ R₁ hr hR₀₁, inner_zero_right]
    have hpos_in : 0 < ∫ s in Icc R₀ R₁, ⟪g s, g r⟫ := by
      have hmeas_in : IntegrableOn (fun s ↦ ⟪g s, g r⟫) (Icc R₀ R₁) :=
        ((innerSL ℝ (g r)).integrable_comp hg_int).congr
          (ae_of_all _ fun s ↦ by change ⟪g r, g s⟫ = ⟪g s, g r⟫; exact real_inner_comm (g s) (g r))
      have hmono : ∫ s in Icc R₀ R₁, ⟪g r, g r⟫ / 2 ≤ ∫ s in Icc R₀ R₁, ⟪g s, g r⟫ :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hmeas_in
          measurableSet_Icc fun s hs ↦ (hIcc_pos s hs).le
      have hconst_pos : 0 < ∫ s in Icc R₀ R₁, ⟪g r, g r⟫ / 2 := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hR₀₁]
        exact mul_pos (by dsimp [R₀, R₁]; linarith) (half_pos hpos)
      exact lt_of_lt_of_le hconst_pos hmono
    linarith

private lemma radial_Ioc_zero_one_pow_pos (d : ℕ) :
    0 < ∫ r in Ioc (0 : ℝ) 1, r ^ d := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero d), sub_zero]
  positivity

private lemma sphere_integral_id_eq_zero (hd : 1 ≤ d) :
    ∫ θ : sphere (0 : Ed) 1, θ.1 ∂sphereSurfaceMeasure d = 0 := by
  let f : Ed → Ed := (closedBall (0 : Ed) 1).indicator id
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    refine (integrableOn_const measure_closedBall_lt_top.ne (C := (1 : ℝ))).mono'
      measurable_id.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_closedBall]
    exact ae_of_all _ fun w hw ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hf_zero : ∫ w, f w ∂volume = 0 := by
    have hneg : (fun w : Ed ↦ f (-w)) = fun w ↦ -f w := by
      ext w; by_cases hw : w ∈ closedBall (0 : Ed) 1
      · have hw' : -w ∈ closedBall (0 : Ed) 1 := by simpa [Metric.mem_closedBall] using hw
        simp [f, hw, hw']
      · have hw' : -w ∉ closedBall (0 : Ed) 1 := by simpa [Metric.mem_closedBall] using hw
        simp [f, hw, hw']
    have hsym := integral_neg_eq_self f volume
    rw [hneg, integral_neg] at hsym
    have h2 : (2 : ℝ) • ∫ w, f w ∂volume = 0 := by
      rw [two_smul ℝ]; exact add_eq_zero_iff_eq_neg.2 hsym.symm
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hpol := integral_eq_integral_sphereSurfaceMeasure hd hf_int
  rw [hf_zero] at hpol
  have hrad : ∀ θ : sphere (0 : Ed) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f (r • θ.1)) =
        (∫ r in Ioc (0 : ℝ) 1, r ^ d) • θ.1 := by
    intro θ
    have hfun : ∀ r ∈ Ioi (0 : ℝ), r ^ (d - 1) • f (r • θ.1) =
        ((Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ d) r) • θ.1 := by
      intro r hr
      have hrθ : ‖r • θ.1‖ = r := by
        rw [norm_smul, show ‖θ.1‖ = 1 by simp, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      by_cases hr1 : r ≤ 1
      · have hmem : r • θ.1 ∈ closedBall (0 : Ed) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, hrθ] using hr1
        have hIoc : r ∈ Ioc (0 : ℝ) 1 := ⟨hr, hr1⟩
        simp only [f, Set.indicator_of_mem hmem, Set.indicator_of_mem hIoc, id_eq, smul_smul]
        congr 1; rw [← pow_succ, Nat.sub_add_cancel hd]
      · have hnmem : r • θ.1 ∉ closedBall (0 : Ed) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, hrθ] using hr1
        simp [f, hnmem, show r ∉ Ioc (0 : ℝ) 1 from fun h ↦ hr1 h.2]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_smul_const,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  simp_rw [hrad, integral_smul] at hpol
  exact (smul_eq_zero.1 hpol.symm).resolve_left (radial_Ioc_zero_one_pow_pos d).ne'

private lemma sphere_integral_max_coord_pos (hd : 1 ≤ d) :
    0 < ∫ θ : sphere (0 : Ed) 1, max (θ.1 ⟨0, hd⟩) 0 ∂sphereSurfaceMeasure d := by
  let i₀ : Fin d := ⟨0, hd⟩
  let g : Ed → ℝ := (closedBall (0 : Ed) 1).indicator (fun w ↦ max (w i₀) 0)
  have hg_int : Integrable g volume := by
    have hmeas : Measurable fun w : Ed ↦ max (w i₀) 0 :=
      (EuclideanSpace.proj i₀).continuous.measurable.max measurable_const
    rw [integrable_indicator_iff measurableSet_closedBall]
    refine (integrableOn_const measure_closedBall_lt_top.ne (C := (1 : ℝ))).mono'
      hmeas.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_closedBall]
    refine ae_of_all _ fun w hw ↦ ?_
    have hwi : |w i₀| ≤ 1 := (by simpa using PiLp.norm_apply_le w i₀ : |w i₀| ≤ ‖w‖).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hwi) zero_le_one
  have hg_pos : 0 < ∫ w, g w ∂volume := by
    let e₀ : Ed := EuclideanSpace.single i₀ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hball_sub : ball ((1 / 2 : ℝ) • e₀) (1 / 4 : ℝ) ⊆ Function.support g := by
      intro w hw; rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_norm : ‖w‖ ≤ 1 := by
        have hhalf : ‖(1 / 2 : ℝ) • e₀‖ = 1 / 2 := by
          rw [norm_smul, he₀, Real.norm_of_nonneg (by norm_num), mul_one]
        linarith [norm_add_le (w - (1 / 2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀),
          show ‖(w - (1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • e₀‖ = ‖w‖ by simp]
      have hmem : w ∈ closedBall (0 : Ed) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw_norm
      have hcoord : 1 / 4 < w i₀ := by
        have hdiff : |(w - (1 / 2 : ℝ) • e₀) i₀| < 1 / 4 :=
          lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (w - (1 / 2 : ℝ) • e₀) i₀) hw
        have hval : (w - (1 / 2 : ℝ) • e₀) i₀ = w i₀ - 1 / 2 := by
          change w i₀ - ((1 / 2 : ℝ) * e₀ i₀) = w i₀ - 1 / 2; simp [e₀]
        rw [hval, abs_lt] at hdiff; linarith
      dsimp [g]; rw [Function.mem_support, Set.indicator_of_mem hmem]
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (hcoord.le.trans (le_max_left _ _)))
    rw [integral_pos_iff_support_of_nonneg_ae _ hg_int]
    · exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hball_sub)
    · refine ae_of_all _ fun w ↦ ?_
      dsimp [g]
      exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) w
  have hpol := integral_eq_integral_sphereSurfaceMeasure hd hg_int
  have hrad : ∀ θ : sphere (0 : Ed) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • g (r • θ.1)) =
        (∫ r in Ioc (0 : ℝ) 1, r ^ d) * max (θ.1 i₀) 0 := by
    intro θ
    have hfun : ∀ r ∈ Ioi (0 : ℝ), r ^ (d - 1) • g (r • θ.1) =
        ((Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ t ^ d) r) * max (θ.1 i₀) 0 := by
      intro r hr
      have hrθ : ‖r • θ.1‖ = r := by
        rw [norm_smul, show ‖θ.1‖ = 1 by simp, mul_one, Real.norm_eq_abs, abs_of_pos hr]
      by_cases hr1 : r ≤ 1
      · have hmem : r • θ.1 ∈ closedBall (0 : Ed) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, hrθ] using hr1
        have hIoc : r ∈ Ioc (0 : ℝ) 1 := ⟨hr, hr1⟩
        rw [Set.indicator_of_mem hIoc, smul_eq_mul]
        dsimp [g]; rw [Set.indicator_of_mem hmem]
        have hsmul_i : (r • θ.1) i₀ = r * θ.1 i₀ := rfl
        have hmax : max (r * θ.1 i₀) 0 = r * max (θ.1 i₀) 0 := by
          rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
        rw [hsmul_i, hmax, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
      · have hnmem : r • θ.1 ∉ closedBall (0 : Ed) 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right, hrθ] using hr1
        simp [g, hnmem, show r ∉ Ioc (0 : ℝ) 1 from fun h ↦ hr1 h.2]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_mul_const,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  simp_rw [hrad, integral_const_mul] at hpol
  rw [hpol] at hg_pos
  exact pos_of_mul_pos_right hg_pos (radial_Ioc_zero_one_pow_pos d).le

/-- Measurable, uniformly bounded kernels can have vanishing integrals on every annulus
$R_0 \le \|w\| \le R_1$ without satisfying pointwise spherical balance at
every radius $r > 0$. -/
theorem exists_measurable_bounded_annulus_eq_zero_not_spherical_balance (hd : 1 ≤ d) (α : ℝ) :
    ∃ κ : Ed → ℝ, Measurable κ ∧ (∀ w : Ed, (1 : ℝ) ≤ κ w ∧ κ w ≤ 2) ∧
      (∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ ≤ R₁ →
        ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) = 0) ∧
      ∫ θ : sphere (0 : Ed) 1, κ ((1 : ℝ) • θ.1) • θ.1 ∂sphereSurfaceMeasure d ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Set Ed := {w : Ed | ‖w‖ = 1 ∧ 0 < w i₀}
  let κ : Ed → ℝ := fun w ↦ if w ∈ S then 2 else 1
  have hS_meas : MeasurableSet S :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj i₀).continuous).measurableSet
  have hκ_meas : Measurable κ := Measurable.ite hS_meas measurable_const measurable_const
  refine ⟨κ, hκ_meas, fun w ↦ by dsimp [κ]; split_ifs <;> norm_num, ?_, ?_⟩
  · intro R₀ R₁ hR₀ _
    have hS_null : volume S = 0 :=
      measure_mono_null (fun w hw ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hw.1)
        (Measure.addHaar_sphere volume (0 : Ed) 1)
    have hκ_ae : κ =ᵐ[volume] fun _ : Ed ↦ (1 : ℝ) := by
      have hmem : ∀ᵐ w : Ed ∂volume, w ∉ S := by
        rw [ae_iff]; simpa [not_not, ofPred_mem_eq] using hS_null
      filter_upwards [hmem] with w hw; simp [κ, hw]
    have hmeas_eq : stableLikeLevyMeasure α κ = stableLikeLevyMeasure α (fun _ : Ed ↦ (1 : ℝ)) := by
      rw [stableLikeLevyMeasure_def, stableLikeLevyMeasure_def]
      refine withDensity_congr_ae ?_
      filter_upwards [hκ_ae] with w hw
      by_cases hw0 : w = 0 <;> simp [hw0, hw]
    rw [hmeas_eq]
    let h1 : IsStableLikeKernel (fun _ : Ed ↦ (1 : ℝ)) :=
      { κ₀ := 1, κ₁ := 1, κ₀_pos := one_pos, κ₀_le_κ₁ := le_rfl,
        measurable_κ := measurable_const, lower := fun _ ↦ le_rfl, upper := fun _ ↦ le_rfl,
        balance := fun _ _ ↦ by simpa [one_smul] using sphere_integral_id_eq_zero hd }
    exact integral_annulus_stableLikeLevyMeasure_eq_zero hd h1 hR₀
  · intro hbal
    let φ : Ed →L[ℝ] ℝ := EuclideanSpace.proj i₀
    have hint_k : Integrable (fun θ : sphere (0 : Ed) 1 ↦ κ ((1 : ℝ) • θ.1) • θ.1)
        (sphereSurfaceMeasure d) := by
      refine (integrable_const (2 : ℝ)).mono'
        ((hκ_meas.comp (measurable_subtype_coe.const_smul (1 : ℝ))).smul
          measurable_subtype_coe).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, show ‖θ.1‖ = 1 by simp, mul_one]
      dsimp [κ]; split_ifs <;> norm_num
    have hint_id : Integrable (fun θ : sphere (0 : Ed) 1 ↦ θ.1) (sphereSurfaceMeasure d) :=
      (integrable_const (1 : ℝ)).mono' measurable_subtype_coe.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ by simp)
    have hint_max : Integrable (fun θ : sphere (0 : Ed) 1 ↦ max (θ.1 i₀) 0)
        (sphereSurfaceMeasure d) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((φ.continuous.measurable.comp measurable_subtype_coe).max
          measurable_const).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
      have hθi : |θ.1 i₀| ≤ 1 := by
        simpa [show ‖θ.1‖ = 1 by simp] using PiLp.norm_apply_le θ.1 i₀
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hθi) zero_le_one
    have hproj_eq : (fun θ : sphere (0 : Ed) 1 ↦ φ (κ ((1 : ℝ) • θ.1) • θ.1)) =
        fun θ ↦ φ θ.1 + max (θ.1 i₀) 0 := by
      funext θ
      have hmem_iff : (1 : ℝ) • θ.1 ∈ S ↔ 0 < θ.1 i₀ := by
        simp [S, show ‖θ.1‖ = 1 by simp]
      change κ ((1 : ℝ) • θ.1) * θ.1 i₀ = θ.1 i₀ + max (θ.1 i₀) 0
      dsimp [κ]
      by_cases hpos : 0 < θ.1 i₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.2 hpos) h, max_eq_left hpos.le]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem_iff.1 h) hpos,
          max_eq_right (not_lt.1 hpos)]; ring
    have hzero_φ : ∫ θ : sphere (0 : Ed) 1, φ (κ ((1 : ℝ) • θ.1) • θ.1)
        ∂sphereSurfaceMeasure d = 0 := by rw [φ.integral_comp_comm hint_k, hbal, map_zero]
    have hsum_φ : ∫ θ : sphere (0 : Ed) 1, φ (κ ((1 : ℝ) • θ.1) • θ.1)
        ∂sphereSurfaceMeasure d =
        ∫ θ : sphere (0 : Ed) 1, max (θ.1 i₀) 0 ∂sphereSurfaceMeasure d := by
      rw [hproj_eq, integral_add (φ.integrable_comp hint_id) hint_max,
        φ.integral_comp_comm hint_id, sphere_integral_id_eq_zero hd, map_zero, zero_add]
    linarith [sphere_integral_max_coord_pos hd]

/-- For general measurable, uniformly bounded kernels $\kappa$, vanishing of all annulus integrals
is equivalent to almost-everywhere spherical balance on $(0, \infty)$. -/
theorem ae_integral_sphereSurfaceMeasure_eq_zero_iff (hd : 1 ≤ d) (α : ℝ)
    {κ : Ed → ℝ} (hκ_meas : Measurable κ) (hκ_lb : ∃ κ₀ > 0, ∀ w, κ₀ ≤ κ w)
    (hκ_ub : ∃ κ₁ : ℝ, ∀ w, κ w ≤ κ₁) :
    (∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d = 0) ↔
    (∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ ≤ R₁ →
      ∫ w in {w : Ed | R₀ ≤ ‖w‖ ∧ ‖w‖ ≤ R₁}, w ∂(stableLikeLevyMeasure α κ) = 0) := by
  constructor
  · intro hae R₀ R₁ hR₀ _
    rw [integral_annulus_stableLikeLevyMeasure_eq_radial hd hκ_meas hκ_lb hκ_ub hR₀]
    refine integral_eq_zero_of_ae ?_
    have hsub : Icc R₀ R₁ ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hR₀ hr.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with r hr
    rw [hr, smul_zero]; rfl
  · intro hann
    let g : ℝ → Ed := fun r ↦
      r ^ (-α) • ∫ θ : sphere (0 : Ed) 1, κ (r • θ.1) • θ.1 ∂sphereSurfaceMeasure d
    have hIcc_ae : ∀ {a b : ℝ}, 0 < a → a ≤ b → g =ᵐ[volume.restrict (Icc a b)] 0 := by
      intro a b ha _
      have hg_int : Integrable g (volume.restrict (Icc a b)) :=
        integrableOn_radial_sphere_integral α hκ_meas hκ_lb hκ_ub a b ha
      have hIcc_zero : ∀ {c d_ : ℝ}, a ≤ c → ∫ r in Icc c d_, g r ∂volume = 0 := by
        intro c d_ hac
        by_cases hcd : c ≤ d_
        · rw [← integral_annulus_stableLikeLevyMeasure_eq_radial hd hκ_meas hκ_lb hκ_ub
            (lt_of_lt_of_le ha hac)]
          exact hann c d_ (lt_of_lt_of_le ha hac) hcd
        · rw [Icc_eq_empty hcd, setIntegral_empty]
      have h_all : ∀ s : Set ℝ, MeasurableSet s →
          ∫ r in s, g r ∂(volume.restrict (Icc a b)) = 0 := by
        intro s hs
        refine MeasurableSpace.induction_on_inter
          (C := fun t _ ↦ ∫ r in t, g r ∂(volume.restrict (Icc a b)) = 0)
          (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio
          setIntegral_empty ?_ ?_ ?_ s hs
        · rintro _ ⟨x, rfl⟩
          rw [Measure.restrict_restrict measurableSet_Iio]
          rcases le_or_gt x a with hxa | hax
          · have hempty : Iio x ∩ Icc a b = ∅ := by
              ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2, _⟩; linarith
            rw [hempty, setIntegral_empty]
          · rcases le_or_gt x b with hxb | hbx
            · have heq : Iio x ∩ Icc a b = Ico a x := by
                ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
                exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hxb⟩⟩
              rw [heq, setIntegral_congr_set Ico_ae_eq_Icc]; exact hIcc_zero le_rfl
            · have heq : Iio x ∩ Icc a b = Icc a b := by
                ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc]
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hbx, h⟩⟩
              rw [heq]; exact hIcc_zero le_rfl
        · intro t htm ht
          have hsum := integral_add_compl htm hg_int
          rw [ht, zero_add, show ∫ r, g r ∂(volume.restrict (Icc a b)) = 0 from hIcc_zero le_rfl]
            at hsum
          exact hsum
        · intro f hdisj hfm hf
          rw [integral_iUnion hfm hdisj hg_int.integrableOn]; simp [hf]
      exact hg_int.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ ↦ h_all s hs)
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext r; simp only [mem_Ioi, mem_iUnion, mem_Icc]; constructor
      · intro hr
        obtain ⟨n, hn⟩ := exists_nat_gt (max r r⁻¹)
        have hr_lt : r < (n : ℝ) + 1 := (le_max_left r r⁻¹).trans_lt (hn.trans (by linarith))
        have hr_inv : r⁻¹ < (n : ℝ) + 1 := (le_max_right r r⁻¹).trans_lt (hn.trans (by linarith))
        exact ⟨n, (one_div_le (by positivity) hr).2 (by simpa [one_div] using hr_inv.le), hr_lt.le⟩
      · rintro ⟨n, h1, _⟩; exact lt_of_lt_of_le (by positivity) h1
    have hg_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), g r = 0 := by
      rw [hunion, ae_restrict_iUnion_iff]
      intro n
      have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hab : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (one_div_le_one_div_of_le one_pos hge).trans (by rw [one_div_one]; exact hge)
      exact hIcc_ae (by positivity) hab
    filter_upwards [hg_ae, ae_restrict_mem measurableSet_Ioi] with r hr_eq hr_pos
    exact (smul_eq_zero.1 hr_eq).resolve_left (Real.rpow_pos_of_pos hr_pos (-α)).ne'

/-- Small-jump restricted Lévy measure $\nu^{(0)}(dw) = \mathbf{1}_{\{\|w\| \le 1\}} \nu(dw)$. -/
@[expose] def smallJumpMeasure0 (α : ℝ) (κ : Ed → ℝ) : Measure Ed :=
  (stableLikeLevyMeasure α κ).restrict (closedBall (0 : Ed) 1)

/-- Large-jump restricted Lévy measure $\nu^{(1)}(dw) = \mathbf{1}_{\{\|w\| > 1\}} \nu(dw)$. -/
@[expose] def largeJumpMeasure1 (α : ℝ) (κ : Ed → ℝ) : Measure Ed :=
  (stableLikeLevyMeasure α κ).restrict (closedBall (0 : Ed) 1)ᶜ

theorem smallJumpMeasure0_def (α : ℝ) (κ : Ed → ℝ) :
    smallJumpMeasure0 α κ = (stableLikeLevyMeasure α κ).restrict (closedBall (0 : Ed) 1) := rfl

theorem largeJumpMeasure1_def (α : ℝ) (κ : Ed → ℝ) :
    largeJumpMeasure1 α κ = (stableLikeLevyMeasure α κ).restrict (closedBall (0 : Ed) 1)ᶜ := rfl

/-- Splitting of the stable-like Lévy measure into small and large jumps:
$\nu^{(0)} + \nu^{(1)} = \nu$. -/
theorem smallJumpMeasure0_add_largeJumpMeasure1 (α : ℝ) (κ : Ed → ℝ) :
    smallJumpMeasure0 α κ + largeJumpMeasure1 α κ = stableLikeLevyMeasure α κ :=
  Measure.restrict_add_restrict_compl measurableSet_closedBall

private lemma isLevyMeasure_restrict {μ : Measure Ed} (hμ : IsLevyMeasure μ) (s : Set Ed) :
    IsLevyMeasure (μ.restrict s) :=
  ⟨le_antisymm ((Measure.restrict_apply_le s _).trans hμ.1.le) (bot_le),
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hμ.2⟩

/-- For $\alpha \in (0, 2)$ and $d \ge 1$, the small-jump measure `smallJumpMeasure0 α κ` is a
Lévy measure. -/
theorem isLevyMeasure_smallJumpMeasure0 (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    IsLevyMeasure (smallJumpMeasure0 α κ) :=
  isLevyMeasure_restrict (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) _

/-- For $\alpha \in (0, 2)$ and $d \ge 1$, the large-jump measure `largeJumpMeasure1 α κ` is a
Lévy measure. -/
theorem isLevyMeasure_largeJumpMeasure1 (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    IsLevyMeasure (largeJumpMeasure1 α κ) :=
  isLevyMeasure_restrict (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) _

/-- For $\alpha \in (0, 2)$ and $d \ge 1$, the large-jump measure `largeJumpMeasure1 α κ` has
finite total mass. -/
theorem largeJumpMeasure1_isFiniteMeasure (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    IsFiniteMeasure (largeJumpMeasure1 α κ) := by
  have hL := isLevyMeasure_largeJumpMeasure1 hd hα0 hα2 hκ
  refine ⟨?_⟩
  have hle : largeJumpMeasure1 α κ univ ≤
      ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1) ∂(largeJumpMeasure1 α κ) := by
    calc largeJumpMeasure1 α κ univ
        = largeJumpMeasure1 α κ (closedBall (0 : Ed) 1)ᶜ := by
          rw [largeJumpMeasure1_def, Measure.restrict_apply_univ,
            Measure.restrict_apply_self]
      _ = ∫⁻ _ in (closedBall (0 : Ed) 1)ᶜ, (1 : ℝ≥0∞) ∂(largeJumpMeasure1 α κ) := by
          rw [setLIntegral_const, one_mul]
      _ = ∫⁻ w in (closedBall (0 : Ed) 1)ᶜ, ENNReal.ofReal (min (‖w‖ ^ 2) 1)
            ∂(largeJumpMeasure1 α κ) := by
          refine setLIntegral_congr_fun measurableSet_closedBall.compl fun w hw ↦ ?_
          have h1 : 1 < ‖w‖ := by simpa [Metric.mem_closedBall, not_le] using hw
          rw [min_eq_right (by nlinarith), ENNReal.ofReal_one]
      _ ≤ ∫⁻ w, ENNReal.ofReal (min (‖w‖ ^ 2) 1) ∂(largeJumpMeasure1 α κ) :=
          setLIntegral_le_lintegral _ _
  exact lt_of_le_of_lt hle hL.2

/-- Reference outer Lévy mass $c_0(d, \alpha) = \int_{\|y\| \ge 1} \|y\|^{-(d + \alpha)}\,dy$. -/
@[expose] def cZero (d : ℕ) (α : ℝ) : ℝ :=
  ∫ y in {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖}, ‖y‖ ^ (-(d + α : ℝ))

/-- Reference intermediate-annulus mass
$\hat{c}(d, \alpha) = \int_{1/3 < \|y\| \le 1} \|y\|^{-(d + \alpha)}\,dy$. -/
@[expose] def cHat (d : ℕ) (α : ℝ) : ℝ :=
  ∫ y in {y : EuclideanSpace ℝ (Fin d) | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1}, ‖y‖ ^ (-(d + α : ℝ))

/-- Reference combined lower-bound constant
$c_0^*(d, \alpha) = \int_{\|y\| > 1/3} \|y\|^{-(d + \alpha)}\,dy$. -/
@[expose] def cZeroStar (d : ℕ) (α : ℝ) : ℝ :=
  ∫ y in {y : EuclideanSpace ℝ (Fin d) | (1 / 3 : ℝ) < ‖y‖}, ‖y‖ ^ (-(d + α : ℝ))

private lemma integrableOn_rpow_norm_gt (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    IntegrableOn (fun y : Ed ↦ ‖y‖ ^ (-(d + α : ℝ))) {y : Ed | r₀ < ‖y‖} volume := by
  have : NeZero d := ⟨by omega⟩
  have hS : MeasurableSet {y : Ed | r₀ < ‖y‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integrable_indicator_iff hS]
  let g : ℝ → ℝ := fun r ↦ if r₀ < r then r ^ (-(d + α : ℝ)) else 0
  have hg_eq : {y : Ed | r₀ < ‖y‖}.indicator (fun y : Ed ↦ ‖y‖ ^ (-(d + α : ℝ))) =
      fun y ↦ g ‖y‖ := by
    ext y; simp [Set.indicator, g]
  rw [hg_eq, integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - α)) (Ioi r₀) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hr₀
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • g r) (Ioi r₀) := by
    refine hIoi.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hr_pos : 0 < r := lt_trans hr₀ hr
    rw [smul_eq_mul]
    have hg_r : g r = r ^ (-(d + α : ℝ)) := ite_eq_left_iff.mpr fun h ↦ absurd hr h
    rw [hg_r, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr_pos,
      Nat.cast_sub hd, Nat.cast_one,
      show ((d : ℝ) - 1) + -(d + α : ℝ) = -1 - α by ring]
  have hzero : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • g r) (Ioc 0 r₀) := by
    refine (integrableOn_zero (μ := volume) (s := Ioc 0 r₀)).congr_fun (fun r hr ↦ ?_)
      measurableSet_Ioc
    simp [g, hr.2]
  have hunion : Ioi (0 : ℝ) = Ioc 0 r₀ ∪ Ioi r₀ := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hr ↦ (le_or_gt r r₀).imp (fun h ↦ ⟨hr, h⟩) id,
      fun h ↦ h.elim And.left (lt_trans hr₀)⟩
  rw [hunion, integrableOn_union]
  exact ⟨hzero, hsub⟩

private lemma ae_eq_norm_ge_gt (hd : 1 ≤ d) {r₀ : ℝ} :
    ({y : Ed | r₀ ≤ ‖y‖} : Set Ed) =ᵐ[volume] {y : Ed | r₀ < ‖y‖} := by
  have : NeZero d := ⟨by omega⟩
  have hev : ∀ᵐ y : Ed ∂volume, y ∈ ({y : Ed | r₀ ≤ ‖y‖} : Set Ed) ↔
      y ∈ ({y : Ed | r₀ < ‖y‖} : Set Ed) := by
    have hmem : (sphere (0 : Ed) r₀)ᶜ ∈ ae (volume : Measure Ed) := by
      rw [mem_ae_iff, compl_compl]
      exact Measure.addHaar_sphere volume 0 r₀
    filter_upwards [hmem] with y hy
    rw [mem_compl_iff, mem_sphere, dist_zero_right] at hy
    exact ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hy), fun h ↦ h.le⟩
  exact hev

private lemma integrableOn_rpow_norm_ge (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    IntegrableOn (fun y : Ed ↦ ‖y‖ ^ (-(d + α : ℝ))) {y : Ed | r₀ ≤ ‖y‖} volume :=
  (integrableOn_rpow_norm_gt hd hα0 hr₀).congr_set_ae (ae_eq_norm_ge_gt hd)

/-- $0 < c_0(d, \alpha)$ for all $d \ge 1$ and $\alpha > 0$. -/
theorem cZero_pos (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) : 0 < cZero d α := by
  have : NeZero d := ⟨by omega⟩
  have hint := integrableOn_rpow_norm_ge hd hα0 one_pos
  have hpos_meas : 0 < volume {y : Ed | 1 ≤ ‖y‖} := by
    have hball : ball ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) (1 / 2 : ℝ) ⊆
        {y : Ed | 1 ≤ ‖y‖} := by
      intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : ‖(2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : Ed)‖ = 2 := by
        rw [norm_smul, show ‖(EuclideanSpace.single 0 (1 : ℝ) : Ed)‖ = 1 by simp]; norm_num
      have htri := norm_add_le ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - y) y
      simp only [sub_add_cancel] at htri
      rw [norm_sub_rev] at hy; change 1 ≤ ‖y‖; linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hball)
  rw [cZero, setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · refine lt_of_lt_of_le hpos_meas (measure_mono fun y hy ↦ ?_)
    exact ⟨(Real.rpow_pos_of_pos (by linarith [show 1 ≤ ‖y‖ from hy]) _).ne', hy⟩
  · exact ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) _

/-- $0 < \hat{c}(d, \alpha)$ for all $d \ge 1$ and $\alpha > 0$. -/
theorem cHat_pos (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) : 0 < cHat d α := by
  have : NeZero d := ⟨by omega⟩
  have hA_sub : {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} ⊆ {y : Ed | (1 / 3 : ℝ) < ‖y‖} :=
    fun _ h ↦ h.1
  have hint := (integrableOn_rpow_norm_gt hd hα0 (by norm_num)).mono_set hA_sub
  have hpos_meas : 0 < volume {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} := by
    have hball : ball ((2 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) (1 / 6 : ℝ) ⊆
        {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} := by
      intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : ‖(2 / 3 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : Ed)‖ = 2 / 3 := by
        rw [norm_smul, show ‖(EuclideanSpace.single 0 (1 : ℝ) : Ed)‖ = 1 by simp]; norm_num
      have h3 := norm_add_le (y - (2 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
        ((2 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
      have h1 := norm_add_le ((2 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - y) y
      simp only [sub_add_cancel] at h3 h1
      have hy' : ‖(2 / 3 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) - y‖ < 1 / 6 := by
        rwa [norm_sub_rev] at hy
      exact ⟨by linarith, by linarith⟩
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ (by norm_num)) (measure_mono hball)
  rw [cHat, setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · refine lt_of_lt_of_le hpos_meas (measure_mono fun y hy ↦ ?_)
    exact ⟨(Real.rpow_pos_of_pos (lt_trans (by norm_num) hy.1) _).ne', hy⟩
  · exact ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) _

/-- Decomposition $c_0^*(d, \alpha) = c_0(d, \alpha) + \hat{c}(d, \alpha)$. -/
theorem cZeroStar_eq_cZero_add_cHat (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) :
    cZeroStar d α = cZero d α + cHat d α := by
  have : NeZero d := ⟨by omega⟩
  have h1 := integrableOn_rpow_norm_gt hd hα0 one_pos
  have h2 : IntegrableOn (fun y : Ed ↦ ‖y‖ ^ (-(d + α : ℝ)))
      {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} volume :=
    (integrableOn_rpow_norm_gt hd hα0 (by norm_num : (0 : ℝ) < 1 / 3)).mono_set
      (fun _ h ↦ h.1)
  have hS2 : MeasurableSet {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hdisj : Disjoint {y : Ed | (1 : ℝ) < ‖y‖} {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ not_le_of_gt h1 h2.2
  have hunion : {y : Ed | (1 / 3 : ℝ) < ‖y‖} =
      {y : Ed | (1 : ℝ) < ‖y‖} ∪ {y : Ed | (1 / 3 : ℝ) < ‖y‖ ∧ ‖y‖ ≤ 1} := by
    ext y; simp only [mem_ofPred_eq, mem_union]
    exact ⟨fun h ↦ (lt_or_ge 1 ‖y‖).imp id (fun hle ↦ ⟨h, hle⟩),
      fun h ↦ h.elim (lt_trans (by norm_num)) And.left⟩
  have hc0_eq : cZero d α = ∫ y in {y : Ed | (1 : ℝ) < ‖y‖}, ‖y‖ ^ (-(d + α : ℝ)) :=
    setIntegral_congr_set (ae_eq_norm_ge_gt hd)
  rw [cZeroStar, hc0_eq, cHat, hunion, setIntegral_union hdisj hS2 h1 h2]

/-- Positivity $0 < c_0^*(d, \alpha)$ for all $d \ge 1$ and $\alpha > 0$. -/
theorem cZeroStar_pos (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) : 0 < cZeroStar d α := by
  rw [cZeroStar_eq_cZero_add_cHat hd hα0]
  exact add_pos (cZero_pos hd hα0) (cHat_pos hd hα0)

/-- Two-sided mass bound `\label{C0}`:
$c_0 \kappa_0 \le \nu^{(1)}(\mathbb{R}^d) \le c_0 \kappa_1$. -/
theorem largeJumpMass_bounds (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    cZero d α * hκ.κ₀ ≤ (largeJumpMeasure1 α κ).real univ ∧
      (largeJumpMeasure1 α κ).real univ ≤ cZero d α * hκ.κ₁ := by
  have : IsFiniteMeasure (largeJumpMeasure1 α κ) := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
  have hS : MeasurableSet (closedBall (0 : Ed) 1)ᶜ := measurableSet_closedBall.compl
  have hset_eq : (closedBall (0 : Ed) 1 : Set Ed)ᶜ = {y : Ed | 1 < ‖y‖} := by
    ext y; simp [Metric.mem_closedBall, not_le]
  have hint_norm : IntegrableOn (fun y : Ed ↦ ‖y‖ ^ (-(d + α : ℝ))) (closedBall (0 : Ed) 1)ᶜ := by
    rw [hset_eq]; exact integrableOn_rpow_norm_gt hd hα0 one_pos
  have hc0_eq : cZero d α = ∫ y in (closedBall (0 : Ed) 1)ᶜ, ‖y‖ ^ (-(d + α : ℝ)) := by
    rw [cZero, hset_eq]; exact setIntegral_congr_set (ae_eq_norm_ge_gt hd)
  have hint_k : IntegrableOn (fun y : Ed ↦ κ y * ‖y‖ ^ (-(d + α : ℝ)))
      (closedBall (0 : Ed) 1)ᶜ := by
    refine (hint_norm.const_mul hκ.κ₁).mono'
      ((hκ.measurable_κ.mul
        (continuous_norm.measurable.pow_const _)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hκ.κ₀_pos.le.trans (hκ.lower y))
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_right (hκ.upper y) (Real.rpow_nonneg (norm_nonneg _) _)
  have hmass_eq : (largeJumpMeasure1 α κ).real univ =
      ∫ y in (closedBall (0 : Ed) 1)ᶜ, κ y * ‖y‖ ^ (-(d + α : ℝ)) := by
    rw [Measure.real, largeJumpMeasure1_def, Measure.restrict_apply_univ,
      stableLikeLevyMeasure_def, withDensity_apply _ hS]
    have hpos_ae : 0 ≤ᵐ[volume.restrict (closedBall (0 : Ed) 1)ᶜ]
        fun y : Ed ↦ κ y * ‖y‖ ^ (-(d + α : ℝ)) :=
      ae_of_all _ fun y ↦
        mul_nonneg (hκ.κ₀_pos.le.trans (hκ.lower y)) (Real.rpow_nonneg (norm_nonneg _) _)
    have hlint : ∫⁻ y in (closedBall (0 : Ed) 1)ᶜ,
          ENNReal.ofReal (if y = 0 then 0 else κ y * ‖y‖ ^ (-(d + α : ℝ))) =
        ∫⁻ y in (closedBall (0 : Ed) 1)ᶜ, ENNReal.ofReal (κ y * ‖y‖ ^ (-(d + α : ℝ))) := by
      refine setLIntegral_congr_fun hS fun y hy ↦ ?_
      rw [ite_eq_right (fun h ↦ by simp [h] at hy)]
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_k hpos_ae, ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae hpos_ae
  rw [hmass_eq, hc0_eq]
  refine ⟨?_, ?_⟩
  · rw [← hc0_eq, show cZero d α * hκ.κ₀ =
        hκ.κ₀ * ∫ y in (closedBall (0 : Ed) 1)ᶜ, ‖y‖ ^ (-(d + α : ℝ)) by rw [hc0_eq, mul_comm],
      ← integral_const_mul]
    exact setIntegral_mono_on (hint_norm.const_mul hκ.κ₀) hint_k hS fun y _ ↦
      mul_le_mul_of_nonneg_right (hκ.lower y) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [← hc0_eq, show cZero d α * hκ.κ₁ =
        hκ.κ₁ * ∫ y in (closedBall (0 : Ed) 1)ᶜ, ‖y‖ ^ (-(d + α : ℝ)) by rw [hc0_eq, mul_comm],
      ← integral_const_mul]
    exact setIntegral_mono_on hint_k (hint_norm.const_mul hκ.κ₁) hS fun y _ ↦
      mul_le_mul_of_nonneg_right (hκ.upper y) (Real.rpow_nonneg (norm_nonneg _) _)

end LevyMeasures

section CharExponentsAndOperators

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Characteristic exponent `\label{LE1}`:
$\psi_\nu(\xi) = \int_{\mathbb{R}^d \setminus \{0\}}
(1 - e^{i\langle\xi, x\rangle} + i\langle\xi, x\rangle\mathbf{1}_{\{\|x\|\le 1\}})\,\nu(dx)$.
When $\nu$ is balanced on spheres, the $1$-sphere null difference agrees with
`ProbabilityTheory.ballLevyExponent 0 0 ν ξ`. -/
@[expose] def kineticLevyExponent (ν : Measure Ed) (ξ : Ed) : ℂ :=
  ∫ x, (1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
    (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) ∂ν

theorem kineticLevyExponent_def (ν : Measure Ed) (ξ : Ed) :
    kineticLevyExponent ν ξ = ∫ x, (1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) ∂ν := rfl

@[simp, grind =] theorem kineticLevyExponent_zero (ν : Measure Ed) :
    kineticLevyExponent ν 0 = 0 := by
  simp [kineticLevyExponent_def]

private lemma stableLikeLevyMeasure_sphere_ae_notMem (hd : 1 ≤ d) (α : ℝ) (κ : Ed → ℝ) (r : ℝ) :
    ∀ᵐ x ∂(stableLikeLevyMeasure α κ), x ∉ sphere (0 : Ed) r := by
  have : NeZero d := ⟨by omega⟩
  have hsphere : stableLikeLevyMeasure α κ (sphere (0 : Ed) r) = 0 := by
    rw [stableLikeLevyMeasure_def, withDensity_apply _ isClosed_sphere.measurableSet]
    exact setLIntegral_measure_zero _ _ (Measure.addHaar_sphere volume 0 r)
  rw [ae_iff]
  show (stableLikeLevyMeasure α κ) {x : Ed | ¬x ∉ sphere (0 : Ed) r} = 0
  simpa only [not_not, ofPred_mem_eq] using hsphere

private lemma kineticLevyIntegrand_eq_ball_add_sphere (ξ : Ed) :
    (fun x : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
      (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) =
      fun x ↦ ballLevyIntegrand ξ x +
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x := by
  ext x; by_cases hx : ‖x‖ < 1
  · have hb : x ∈ ball (0 : Ed) 1 := by simpa using hx
    have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx.le
    have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx.ne
    rw [ballLevyIntegrand_def, Set.indicator_of_mem hb, Set.indicator_of_mem hc,
      Set.indicator_of_notMem hs]; ring
  · by_cases hx1 : ‖x‖ = 1
    · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
      have hc : x ∈ closedBall (0 : Ed) 1 := by simpa using hx1.le
      have hs : x ∈ sphere (0 : Ed) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_mem hc,
        Set.indicator_of_mem hs]; ring
    · have hb : x ∉ ball (0 : Ed) 1 := by simpa using hx
      have hc : x ∉ closedBall (0 : Ed) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le]
        exact lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hx1)
      have hs : x ∉ sphere (0 : Ed) 1 := by simpa using hx1
      rw [ballLevyIntegrand_def, Set.indicator_of_notMem hb, Set.indicator_of_notMem hc,
        Set.indicator_of_notMem hs]; ring

/-- For every stable-like Lévy measure $\nu$, the closed unit sphere has $\nu$-measure zero,
so `kineticLevyExponent ν ξ = ballLevyExponent 0 0 ν ξ` from `PaperLib`. -/
theorem kineticLevyExponent_eq_ballLevyExponent (hd : 1 ≤ d) (α : ℝ) (κ : Ed → ℝ) (ξ : Ed) :
    kineticLevyExponent (stableLikeLevyMeasure α κ) ξ =
      ballLevyExponent 0 0 (stableLikeLevyMeasure α κ) ξ := by
  rw [kineticLevyExponent_def, ballLevyExponent_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Matrix.zero_mulVec,
    dotProduct_zero, zero_add]
  refine integral_congr_ae ?_
  filter_upwards [stableLikeLevyMeasure_sphere_ae_notMem hd α κ 1] with x hx
  have hmem : x ∈ closedBall (0 : Ed) 1 ↔ x ∈ ball (0 : Ed) 1 := by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_sphere, dist_zero_right] at hx
    exact ⟨fun h ↦ lt_of_le_of_ne h hx, fun h ↦ h.le⟩
  by_cases hb : x ∈ ball (0 : Ed) 1
  · simp [ballLevyIntegrand_def, hb, hmem.2 hb]
  · simp [ballLevyIntegrand_def, hb, mt hmem.1 hb]

/-- Nonnegativity of $\mathrm{Re}\,\psi_\nu(\xi)$ for any Lévy measure. -/
theorem re_kineticLevyExponent_nonneg {ν : Measure Ed} (hν : IsLevyMeasure ν) (ξ : Ed) :
    0 ≤ (kineticLevyExponent ν ξ).re := by
  have hball : Integrable (ballLevyIntegrand ξ) ν := hν.integrable_ballLevyIntegrand ξ
  have hsph : Integrable (fun x : Ed ↦
      (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) ν := by
    have hmeas : Measurable (fun x : Ed ↦
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x) :=
      (by fun_prop : Measurable fun y : Ed ↦ Complex.I * (⟪ξ, y⟫ : ℂ)).indicator
        isClosed_sphere.measurableSet
    refine (hν.integrable_min_one_norm_sq.const_mul ‖ξ‖).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ sphere (0 : Ed) 1
    · have hx1 : ‖x‖ = 1 := by simpa using hx
      rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hx1, one_pow, min_self, mul_one]
      simpa [hx1] using abs_real_inner_le_norm ξ x
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (norm_nonneg ξ) (le_min zero_le_one (sq_nonneg _))
  rw [kineticLevyExponent_def, kineticLevyIntegrand_eq_ball_add_sphere ξ,
    integral_add hball hsph, Complex.add_re]
  have h1 : 0 ≤ (∫ x, ballLevyIntegrand ξ x ∂ν).re := by
    have hre : (∫ x, ballLevyIntegrand ξ x ∂ν).re =
        ∫ x, (ballLevyIntegrand ξ x).re ∂ν := by
      simpa using (Complex.reCLM.integral_comp_comm hball).symm
    rw [hre]
    exact integral_nonneg fun x ↦ by
      simpa [re_ballLevyIntegrand] using sub_nonneg.2 (Real.cos_le_one ⟪ξ, x⟫)
  have h2 : (∫ x, (sphere (0 : Ed) 1).indicator
      (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x ∂ν).re = 0 := by
    rw [show (∫ x, (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x ∂ν).re =
        ∫ x, ((sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x).re ∂ν by
      simpa using (Complex.reCLM.integral_comp_comm hsph).symm]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ sphere (0 : Ed) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  linarith

/-- Characteristic exponent scaling identity `\label{MC1}`:
$\lambda \psi_\nu(\xi) = \psi_{\nu_\lambda}(\lambda^{1/\alpha} \xi)$ for $\lambda > 0$. -/
theorem kineticLevyExponent_scaled (hd : 1 ≤ d) {α lam : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) (ξ : Ed) :
    (lam : ℂ) * kineticLevyExponent (stableLikeLevyMeasure α κ) ξ =
      kineticLevyExponent (stableLikeLevyMeasure α (scaledKernel α lam κ))
        (lam ^ (1 / α) • ξ) := by
  have : NeZero d := ⟨by omega⟩
  have hν := isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ
  let r : ℝ := lam ^ (1 / α)
  have hr : 0 < r := Real.rpow_pos_of_pos hlam (1 / α)
  let g : Ed → ℂ := fun x ↦ 1 - Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
    (closedBall (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x
  let g_lam : Ed → ℂ := fun y ↦ 1 - Complex.exp (Complex.I * (⟪r • ξ, y⟫ : ℂ)) +
    (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪r • ξ, z⟫ : ℂ)) y
  have hdiff_bal : ∫ y, ((closedBall (0 : Ed) r).indicator
      (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
      (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y)
      ∂(stableLikeLevyMeasure α κ) = 0 := by
    have hA_bal : ∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ < R₁ →
        ∫ y in {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, y ∂(stableLikeLevyMeasure α κ) = 0 := by
      intro R₀ R₁ hR₀ _
      have hae : ({y : Ed | R₀ ≤ ‖y‖ ∧ ‖y‖ ≤ R₁} : Set Ed) =ᵐ[stableLikeLevyMeasure α κ]
          {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁} := by
        filter_upwards [stableLikeLevyMeasure_sphere_ae_notMem hd α κ R₀] with y hy
        rw [mem_sphere, dist_zero_right] at hy
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hy), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      rw [← setIntegral_congr_set hae]
      exact integral_annulus_stableLikeLevyMeasure_eq_zero hd hκ hR₀
    have h_ann_inner : ∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ < R₁ →
        ∫ y in {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, Complex.I * (⟪ξ, y⟫ : ℂ)
          ∂(stableLikeLevyMeasure α κ) = 0 := by
      intro R₀ R₁ hR₀ hR₀₁
      have hS : MeasurableSet {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hint_v : IntegrableOn (fun y : Ed ↦ y) {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}
          (stableLikeLevyMeasure α κ) := by
        let c₀ : ℝ := min (R₀ ^ 2) 1
        have hc₀_pos : 0 < c₀ := lt_min (sq_pos_of_pos hR₀) one_pos
        have hfin : (stableLikeLevyMeasure α κ) {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁} < ∞ := by
          have hle : ∀ y ∈ {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, c₀ ≤ min (‖y‖ ^ 2) 1 := fun y hy ↦
            le_min ((min_le_left _ _).trans (pow_le_pow_left₀ hR₀.le hy.1.le 2))
              (min_le_right _ _)
          calc (stableLikeLevyMeasure α κ) {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}
              = ∫⁻ _ in {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, 1 ∂(stableLikeLevyMeasure α κ) := by
                rw [setLIntegral_const, one_mul]
            _ ≤ (ENNReal.ofReal c₀)⁻¹ *
                  ∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂(stableLikeLevyMeasure α κ) := by
                rw [← lintegral_const_mul _ (by fun_prop)]
                refine le_trans (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦ ?_))
                  (setLIntegral_le_lintegral _ _)
                rw [← ENNReal.ofReal_inv_of_pos hc₀_pos,
                  ← ENNReal.ofReal_mul (inv_nonneg.2 hc₀_pos.le), ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by
                  calc (1 : ℝ) = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀_pos.ne').symm
                    _ ≤ c₀⁻¹ * min (‖y‖ ^ 2) 1 :=
                        mul_le_mul_of_nonneg_left (hle y hy) (inv_nonneg.2 hc₀_pos.le))
            _ < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hc₀_pos)) hν.2
        refine (integrableOn_const hfin.ne (C := R₁)).mono'
          measurable_id.aestronglyMeasurable.restrict ?_
        rw [ae_restrict_iff' hS]
        exact ae_of_all _ fun y hy ↦ hy.2
      let L : Ed →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ ξ)
      have hL_eq : ∫ y in {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, Complex.I * (⟪ξ, y⟫ : ℂ)
            ∂(stableLikeLevyMeasure α κ) =
          Complex.I * ∫ y in {y : Ed | R₀ < ‖y‖ ∧ ‖y‖ ≤ R₁}, L y
            ∂(stableLikeLevyMeasure α κ) := by rw [← integral_const_mul]; rfl
      rw [hL_eq, L.integral_comp_comm hint_v, hA_bal R₀ R₁ hR₀ hR₀₁, map_zero, mul_zero]
    rcases lt_trichotomy r 1 with hr_lt | hr_eq | hr1
    · have hset : ∀ y : Ed,
          (closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
            (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y =
          -({y : Ed | r < ‖y‖ ∧ ‖y‖ ≤ 1}.indicator
            (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y) := by
        intro y
        by_cases hyr : ‖y‖ ≤ r <;> by_cases hy1 : ‖y‖ ≤ 1
        · simp [Metric.mem_closedBall, hyr, hy1, not_lt.2 hyr]
        · exfalso; linarith
        · simp [Metric.mem_closedBall, hyr, hy1, not_le.1 hyr]
        · simp [Metric.mem_closedBall, hyr, hy1]
      have hS : MeasurableSet {y : Ed | r < ‖y‖ ∧ ‖y‖ ≤ 1} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      simp_rw [hset, integral_neg, neg_eq_zero, integral_indicator hS]
      exact h_ann_inner r 1 hr hr_lt
    · simp [hr_eq]
    · have hset : ∀ y : Ed,
          (closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
            (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y =
          {y : Ed | 1 < ‖y‖ ∧ ‖y‖ ≤ r}.indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y := by
        intro y
        by_cases hyr : ‖y‖ ≤ r <;> by_cases hy1 : ‖y‖ ≤ 1
        · simp [Metric.mem_closedBall, hyr, hy1, not_lt.2 hy1]
        · simp [Metric.mem_closedBall, hyr, hy1, not_le.1 hy1]
        · exfalso; linarith
        · simp [Metric.mem_closedBall, hyr, hy1]
      have hS : MeasurableSet {y : Ed | 1 < ‖y‖ ∧ ‖y‖ ≤ r} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      simp_rw [hset, integral_indicator hS]
      exact h_ann_inner 1 r one_pos hr1
  have hscaled_meas :
      ENNReal.ofReal lam • (stableLikeLevyMeasure α κ) =
        (stableLikeLevyMeasure α (scaledKernel α lam κ)).map (fun y : Ed ↦ r • y) := by
    have hdim : Module.finrank ℝ Ed = d := finrank_euclideanSpace_fin
    have hsmul : Measurable (fun y : Ed ↦ r • y) := measurable_id.const_smul r
    have hsmul_inv : Measurable (fun y : Ed ↦ r⁻¹ • y) := measurable_id.const_smul r⁻¹
    have hdens := measurable_stableLikeDensity α hκ.measurable_κ
    ext s hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply hsmul hs,
      stableLikeLevyMeasure_def, stableLikeLevyMeasure_def, withDensity_apply _ hs,
      withDensity_apply _ (hs.preimage hsmul)]
    have hmap_vol :
        (volume : Measure Ed).map (fun y : Ed ↦ r • y) =
          ENNReal.ofReal (r ^ (-(d : ℝ))) • (volume : Measure Ed) := by
      open scoped Pointwise in
      ext t ht
      rw [Measure.map_apply hsmul ht, smul_apply, smul_eq_mul]
      have hpre_t : (fun y : Ed ↦ r • y) ⁻¹' t = r⁻¹ • t := by
        ext y; constructor
        · intro hy; refine ⟨r • y, hy, ?_⟩
          change r⁻¹ • (r • y) = y; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        · rintro ⟨w, hw, rfl⟩; simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hw
      rw [hpre_t, Measure.addHaar_smul volume r⁻¹ t, hdim,
        abs_of_pos (pow_pos (inv_pos.mpr hr) d), inv_pow, ← Real.rpow_natCast r d,
        ← Real.rpow_neg hr.le]
    let g₁ : Ed → ℝ≥0∞ :=
      s.indicator (fun x ↦ ENNReal.ofReal (if x = 0 then 0 else
        scaledKernel α lam κ (r⁻¹ • x) * ‖r⁻¹ • x‖ ^ (-(d + α : ℝ))))
    have hg₁_meas : Measurable g₁ := by
      refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hs
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact ((hκ.measurable_κ.comp (measurable_id.const_smul r |>.comp hsmul_inv)).mul
        ((continuous_norm.measurable.comp hsmul_inv).pow_const _))
    have hcomp_eq :
        ((fun y : Ed ↦ r • y) ⁻¹' s).indicator
          (fun y ↦ ENNReal.ofReal (if y = 0 then 0 else
            scaledKernel α lam κ y * ‖y‖ ^ (-(d + α : ℝ)))) = fun y ↦ g₁ (r • y) := by
      ext y; dsimp [g₁]
      by_cases hy : r • y ∈ s <;> by_cases h0 : y = 0
      · subst h0; simp only [smul_zero] at hy; simp [hy]
      · simp [hy, h0, hr.ne', smul_smul]
      · subst h0; simp only [smul_zero] at hy; simp [hy]
      · simp [hy]
    rw [← lintegral_indicator (hs.preimage hsmul), hcomp_eq,
      ← lintegral_map hg₁_meas hsmul, hmap_vol, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ hg₁_meas, ← lintegral_indicator hs,
      ← lintegral_const_mul _ (hdens.indicator hs)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp only [g₁, Set.indicator_of_mem hx]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        rw [ite_eq_right hx0, ite_eq_right hx0, scaledKernel_def, smul_smul,
          mul_inv_cancel₀ hr.ne', one_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        have hpow : r ^ (-(d : ℝ)) * (r⁻¹ * ‖x‖) ^ (-(d + α : ℝ)) =
            lam * ‖x‖ ^ (-(d + α : ℝ)) := by
          rw [Real.mul_rpow (inv_nonneg.2 hr.le) hx_pos.le,
            Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← mul_assoc,
            ← Real.rpow_add hr]
          have hlam_eq : r ^ (-(d : ℝ) + (d + α)) = lam := by
            dsimp [r]
            rw [show -(d : ℝ) + (d + α) = α by ring, ← Real.rpow_mul hlam.le,
              one_div_mul_cancel hα0.ne', Real.rpow_one]
          rw [hlam_eq]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul hlam.le]
        congr 1
        calc lam * (κ x * ‖x‖ ^ (-(d + α : ℝ)))
            = κ x * (lam * ‖x‖ ^ (-(d + α : ℝ))) := by ring
          _ = κ x * (r ^ (-(d : ℝ)) * (r⁻¹ * ‖x‖) ^ (-(d + α : ℝ))) := by rw [hpow]
          _ = r ^ (-(d : ℝ)) * (κ x * (r⁻¹ * ‖x‖) ^ (-(d + α : ℝ))) := by ring
    · simp [g₁, hx]
  let F : Ed → ℂ := fun x ↦ g_lam (r⁻¹ • x)
  have hF_eq : ∀ x : Ed, F x =
      g x + ((closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) x -
        (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) x) := by
    intro x
    have hinner : ⟪r • ξ, r⁻¹ • x⟫ = ⟪ξ, x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hmem : r⁻¹ • x ∈ closedBall (0 : Ed) 1 ↔ x ∈ closedBall (0 : Ed) r := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      rw [inv_mul_le_one₀ hr]
    dsimp [F, g_lam, g]
    by_cases hx : x ∈ closedBall (0 : Ed) r <;> by_cases hx1 : x ∈ closedBall (0 : Ed) 1 <;>
      simp [hmem, hx, hx1, hinner]
  have hint_ball : Integrable g (stableLikeLevyMeasure α κ) := by
    have hball : Integrable (ballLevyIntegrand ξ) (stableLikeLevyMeasure α κ) :=
      hν.integrable_ballLevyIntegrand ξ
    have hsph : Integrable (fun x : Ed ↦
        (sphere (0 : Ed) 1).indicator (fun y ↦ Complex.I * (⟪ξ, y⟫ : ℂ)) x)
        (stableLikeLevyMeasure α κ) := by
      refine (integrable_zero _ _ (stableLikeLevyMeasure α κ)).congr ?_
      filter_upwards [stableLikeLevyMeasure_sphere_ae_notMem hd α κ 1] with x hx
      simp [Set.indicator_of_notMem hx]
    rw [show g = _ from kineticLevyIntegrand_eq_ball_add_sphere ξ]
    exact hball.add hsph
  have hint_sph_r : Integrable (fun y : Ed ↦
      (closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
        (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y)
      (stableLikeLevyMeasure α κ) := by
    have hmeas : Measurable (fun y : Ed ↦
        (closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
          (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y) :=
      ((by fun_prop : Measurable fun z : Ed ↦ Complex.I * (⟪ξ, z⟫ : ℂ)).indicator
        measurableSet_closedBall).sub
        ((by fun_prop : Measurable fun z : Ed ↦ Complex.I * (⟪ξ, z⟫ : ℂ)).indicator
          measurableSet_closedBall)
    let m₁ := min (r ^ 2) 1
    have hm₁_pos : 0 < m₁ := lt_min (sq_pos_of_pos hr) one_pos
    refine (hν.integrable_min_one_norm_sq.const_mul (‖ξ‖ * max r 1 / m₁)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    by_cases hyr : ‖y‖ ≤ r <;> by_cases hy1 : ‖y‖ ≤ 1
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall] using hyr),
        Set.indicator_of_mem (by simpa [Metric.mem_closedBall] using hy1), sub_self, norm_zero]
      positivity
    · have hm_val : min (1 : ℝ) (‖y‖ ^ 2) = 1 := min_eq_left (by nlinarith [not_le.1 hy1])
      have hmin_le : m₁ ≤ 1 := min_le_right _ _
      simp only [Metric.mem_closedBall, dist_zero_right, hyr, hy1, Set.indicator_of_mem,
        Set.indicator_of_notMem, not_false_eq_true, sub_zero, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, hm_val, mul_one]
      have h1 : |⟪ξ, y⟫| ≤ ‖ξ‖ * r := (abs_real_inner_le_norm ξ y).trans (by gcongr)
      calc |⟪ξ, y⟫| ≤ ‖ξ‖ * max r 1 := h1.trans (by gcongr; exact le_max_left _ _)
        _ ≤ ‖ξ‖ * max r 1 / m₁ := le_div_self (by positivity) hm₁_pos hmin_le
    · have hyr' : r < ‖y‖ := not_le.1 hyr
      have hm_val : min (1 : ℝ) (‖y‖ ^ 2) = ‖y‖ ^ 2 := min_eq_right (by nlinarith [norm_nonneg y])
      have hmin_le : m₁ ≤ ‖y‖ ^ 2 := (min_le_left _ _).trans (pow_le_pow_left₀ hr.le hyr'.le 2)
      simp only [Metric.mem_closedBall, dist_zero_right, hyr, hy1, Set.indicator_of_notMem,
        not_false_eq_true, Set.indicator_of_mem, zero_sub, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, hm_val]
      have h1 : |⟪ξ, y⟫| ≤ ‖ξ‖ * 1 := (abs_real_inner_le_norm ξ y).trans (by gcongr)
      calc |⟪ξ, y⟫| ≤ ‖ξ‖ * max r 1 := h1.trans (by gcongr; exact le_max_right _ _)
        _ = (‖ξ‖ * max r 1 / m₁) * m₁ := by field_simp [hm₁_pos.ne']
        _ ≤ (‖ξ‖ * max r 1 / m₁) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hmin_le (by positivity)
    · rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall] using hyr),
        Set.indicator_of_notMem (by simpa [Metric.mem_closedBall] using hy1), sub_self, norm_zero]
      positivity
  have hF_int_nu : Integrable F (stableLikeLevyMeasure α κ) :=
    (hint_ball.add hint_sph_r).congr (ae_of_all _ fun x ↦ (hF_eq x).symm)
  have hF_int_smul : Integrable F (ENNReal.ofReal lam • (stableLikeLevyMeasure α κ)) :=
    hF_int_nu.smul_measure ENNReal.ofReal_ne_top
  have hF_int_map :
      Integrable F ((stableLikeLevyMeasure α (scaledKernel α lam κ)).map (fun y : Ed ↦ r • y)) :=
    hscaled_meas ▸ hF_int_smul
  have hmap_int := integral_map (measurable_id.const_smul r).aemeasurable
    hF_int_map.aestronglyMeasurable
  have hcomp_eq_glam : (fun y : Ed ↦ F (r • y)) = g_lam := by
    ext y; dsimp [F]; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [kineticLevyExponent_def, kineticLevyExponent_def]
  calc (lam : ℂ) * ∫ x, g x ∂(stableLikeLevyMeasure α κ)
      = (lam : ℂ) * (∫ x, g x ∂(stableLikeLevyMeasure α κ) +
          ∫ y, ((closedBall (0 : Ed) r).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y -
            (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y)
            ∂(stableLikeLevyMeasure α κ)) := by rw [hdiff_bal, add_zero]
    _ = (lam : ℂ) * ∫ x, F x ∂(stableLikeLevyMeasure α κ) := by
        rw [← integral_add hint_ball hint_sph_r]
        congr 2; ext x; exact (hF_eq x).symm
    _ = ∫ x, F x ∂(ENNReal.ofReal lam • stableLikeLevyMeasure α κ) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hlam.le, Complex.real_smul]
    _ = ∫ x, F x ∂((stableLikeLevyMeasure α (scaledKernel α lam κ)).map (fun y : Ed ↦ r • y)) := by
        rw [hscaled_meas]
    _ = ∫ y, F (r • y) ∂(stableLikeLevyMeasure α (scaledKernel α lam κ)) := hmap_int
    _ = ∫ y, g_lam y ∂(stableLikeLevyMeasure α (scaledKernel α lam κ)) := by rw [hcomp_eq_glam]

/-- Infinitesimal generator of the velocity jump Lévy process:
$\mathscr{L}^\nu f(v) =
\int_{\mathbb{R}^d}
(f(v + w) - f(v) - \mathbf{1}_{\{\|w\| \le 1\}} \langle w, \nabla f(v) \rangle)\,\nu(dw)$
written equivalently using the coordinate-free Fréchet derivative `fderiv ℝ f v w`. -/
@[expose] def velocityLevyGenerator (ν : Measure Ed) (f : Ed → ℝ) (v : Ed) : ℝ :=
  ∫ w, (f (v + w) - f v - (closedBall (0 : Ed) 1).indicator (fun y ↦ fderiv ℝ f v y) w) ∂ν

theorem velocityLevyGenerator_def (ν : Measure Ed) (f : Ed → ℝ) (v : Ed) :
    velocityLevyGenerator ν f v =
      ∫ w, (f (v + w) - f v -
        (closedBall (0 : Ed) 1).indicator (fun y ↦ fderiv ℝ f v y) w) ∂ν :=
  rfl

/-- Nonlocal kinetic operator
$\mathscr{K}_\nu f(x, v) = \mathscr{L}^\nu f(x, \cdot)(v) + \langle v, \nabla_x f(x, v) \rangle$. -/
@[expose] def kineticOperator (ν : Measure Ed) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  velocityLevyGenerator ν (fun v ↦ f (phaseVec (phasePos z) v)) (phaseVel z) +
    fderiv ℝ (fun x ↦ f (phaseVec x (phaseVel z))) (phasePos z) (phaseVel z)

theorem kineticOperator_def (ν : Measure Ed) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    kineticOperator ν f z =
      velocityLevyGenerator ν (fun v ↦ f (phaseVec (phasePos z) v)) (phaseVel z) +
        fderiv ℝ (fun x ↦ f (phaseVec x (phaseVel z))) (phasePos z) (phaseVel z) := rfl

/-- Formal $L^2$ adjoint kinetic operator
$\mathscr{K}_\nu^* f(x, v) =
\mathscr{L}^{\nu_*} f(x, \cdot)(v) - \langle v, \nabla_x f(x, v) \rangle$
where $\nu_*(dw) = \nu(-dw)$ is the reflected Lévy measure. -/
@[expose] def dualKineticOperator (ν : Measure Ed) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  velocityLevyGenerator (ν.map Neg.neg) (fun v ↦ f (phaseVec (phasePos z) v)) (phaseVel z) -
    fderiv ℝ (fun x ↦ f (phaseVec x (phaseVel z))) (phasePos z) (phaseVel z)

theorem dualKineticOperator_def (ν : Measure Ed) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    dualKineticOperator ν f z =
      velocityLevyGenerator (ν.map Neg.neg) (fun v ↦ f (phaseVec (phasePos z) v)) (phaseVel z) -
        fderiv ℝ (fun x ↦ f (phaseVec x (phaseVel z))) (phasePos z) (phaseVel z) := rfl

end CharExponentsAndOperators

end Papers.arxiv_2410_18614
