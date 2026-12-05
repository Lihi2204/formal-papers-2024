module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.IMHSampler

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Restriction
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Adaptive Independent Metropolis–Hastings Sampler: Upper Bounds and Benchmark Plan

This module proves the global state-uniform total-variation Lipschitz continuity of `imhKernel`,
the simultaneous subgeometric drift condition, the simultaneous local Doeblin contraction
condition, and the quantitative polynomial convergence rate upper bound (`Proposition 10`) for the
adaptive independent Metropolis–Hastings (IMH) sampler on $[0, \infty)$, together with an explicit
non-constant state-dependent adaptive plan benchmark, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.probTVDist_imhKernel_le`: global state-uniform total-variation
  Lipschitz bound `probTVDist (imhKernel γ_min γ_max (γ₁, x)) (imhKernel γ_min γ_max (γ₂, x)) ≤
  C_lip * |γ₁.1 - γ₂.1|`.
* `Papers.arxiv_2411_17084.hasSimulSubgeomDrift_imhKernel`: simultaneous subgeometric drift
  `HasSimulSubgeomDrift` with `V(x) = e^{(1 - ε) x}` and `φ(w) = γ_min * w^β`.
* `Papers.arxiv_2411_17084.isSimulLocallyContracting_imhKernel`: simultaneous local Doeblin
  contraction on all Lyapunov sublevel sets `{p | V p.1 + V p.2 ≤ R}`.
* `Papers.arxiv_2411_17084.proposition_adaptive_mhi_ub`: quantitative polynomial upper bound for
  the adaptive IMH sampler (Proposition 10).
* `Papers.arxiv_2411_17084.imhStateAdaptiveGamma`,
  `Papers.arxiv_2411_17084.imhStateAdaptivePlan`,
  `Papers.arxiv_2411_17084.imhStateAdaptivePlan_nontrivial`,
  `Papers.arxiv_2411_17084.imhStateAdaptivePlan_isQuantDiminishingAdaptive`,
  `Papers.arxiv_2411_17084.imhStateAdaptivePlan_sandwich`: non-constant state-dependent
  adaptive plan benchmark satisfying the full two-sided polynomial convergence sandwich.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`,
  `\label{proposition:adaptive_mhi_ub}` (lines 969–1070): `probTVDist_imhKernel_le`,
  `hasSimulSubgeomDrift_imhKernel`, `isSimulLocallyContracting_imhKernel`,
  `proposition_adaptive_mhi_ub` (generalizing the source statement by omitting the redundant
  tail-coincidence hypothesis via `probTVDist_imhKernel_le`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2411_17084

/-! ### 1. Total-Variation Lipschitz Continuity, Simultaneous Drift, and Local Contraction -/

section UpperBoundIMH

private lemma integrableOn_Ici_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-c * y)) (Ici (0 : ℝ)) volume ∧
      ∫ y in Ici (0 : ℝ), y * Real.exp (-c * y) ≤ (c / 2)⁻¹ ^ 2 * Real.exp (-1) := by
  have heq : ∀ y : ℝ, y * Real.exp (-c * y) =
      (c / 2)⁻¹ * ((c / 2 * y) * Real.exp (-(c / 2 * y))) * Real.exp (-(c / 2) * y) := by
    intro y
    have hc2 : c / 2 ≠ 0 := (half_pos hc).ne'
    calc y * Real.exp (-c * y)
        = (c / 2)⁻¹ * ((c / 2 * y) * (Real.exp (-(c / 2 * y)) * Real.exp (-(c / 2) * y))) := by
          rw [← Real.exp_add]
          have hex : -(c / 2 * y) + -(c / 2) * y = -c * y := by ring
          rw [hex]
          field_simp [hc2]
      _ = (c / 2)⁻¹ * ((c / 2 * y) * Real.exp (-(c / 2 * y))) * Real.exp (-(c / 2) * y) := by
          ring
  obtain ⟨hint_exp, hval_exp⟩ := integrableOn_and_integral_Ici_exp_neg_mul (half_pos hc) 0
  have hmeas : Measurable (fun y : ℝ ↦ y * Real.exp (-c * y)) := by fun_prop
  have hdom := hint_exp.const_mul ((c / 2)⁻¹ * Real.exp (-1))
  have hint : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-c * y)) (Ici (0 : ℝ)) volume := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hy0 : 0 ≤ y := hy
    have hnn : 0 ≤ y * Real.exp (-c * y) := mul_nonneg hy0 (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn, heq y]
    have hbound := Real.mul_exp_neg_le_exp_neg_one (c / 2 * y)
    have hc2_pos : 0 < c / 2 := half_pos hc
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc2_pos.le)) (Real.exp_pos _).le
  refine ⟨hint, ?_⟩
  calc ∫ y in Ici (0 : ℝ), y * Real.exp (-c * y)
      ≤ ∫ y in Ici (0 : ℝ), ((c / 2)⁻¹ * Real.exp (-1)) * Real.exp (-(c / 2) * y) := by
        refine setIntegral_mono_ae_restrict hint hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
        rw [heq y]
        have hc2_pos : 0 < c / 2 := half_pos hc
        have hbound := Real.mul_exp_neg_le_exp_neg_one (c / 2 * y)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc2_pos.le)) (Real.exp_pos _).le
    _ = ((c / 2)⁻¹ * Real.exp (-1)) * ((c / 2)⁻¹ * Real.exp (-(c / 2) * 0)) := by
        rw [integral_const_mul, hval_exp]
    _ = (c / 2)⁻¹ ^ 2 * Real.exp (-1) := by
        rw [mul_zero, Real.exp_zero, mul_one]; ring

private lemma abs_sub_mul_exp_le {γ_min γ x y : ℝ}
    (hγ_min : 1 < γ_min) (hγ : γ_min ≤ γ) (hyx : y ≤ x) :
    |y - x| * Real.exp ((γ - 1) * (y - x)) ≤ (γ_min - 1)⁻¹ * Real.exp (-1) := by
  have h1 : 0 < γ_min - 1 := sub_pos.mpr hγ_min
  have h2 : 0 ≤ x - y := sub_nonneg.mpr hyx
  have h3 : |y - x| = x - y := by rw [abs_sub_comm]; exact abs_of_nonneg h2
  have h4 : (γ - 1) * (y - x) ≤ -((γ_min - 1) * (x - y)) := by
    have : (γ - 1) * (y - x) = -((γ - 1) * (x - y)) := by ring
    rw [this]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (sub_le_sub_right hγ 1) h2)
  have h5 := Real.mul_exp_neg_le_exp_neg_one ((γ_min - 1) * (x - y))
  calc |y - x| * Real.exp ((γ - 1) * (y - x))
      = (x - y) * Real.exp ((γ - 1) * (y - x)) := by rw [h3]
    _ ≤ (x - y) * Real.exp (-((γ_min - 1) * (x - y))) := by gcongr
    _ = (γ_min - 1)⁻¹ * ((γ_min - 1) * (x - y) * Real.exp (-((γ_min - 1) * (x - y)))) := by
        field_simp [h1.ne']
    _ ≤ (γ_min - 1)⁻¹ * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr h1.le)

private lemma abs_imhAccept_proposal_sub_le_uniform {γ_min γ_max γ₁ γ₂ x y : ℝ}
    (hγ_min : 1 < γ_min) (hγ₁ : γ₁ ∈ Ioo γ_min γ_max) (hγ₂ : γ₂ ∈ Ioo γ_min γ_max)
    (hy : 0 ≤ y) :
    |imhAcceptProb γ₁ x y * (γ₁ * Real.exp (-γ₁ * y)) -
        imhAcceptProb γ₂ x y * (γ₂ * Real.exp (-γ₂ * y))| ≤
      |γ₁ - γ₂| *
        (((γ_min - 1)⁻¹ * Real.exp (-1)) * (γ_max * Real.exp (-γ_min * y)) +
          Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y))) := by
  have hγ₁_gt1 : 1 ≤ γ₁ := (lt_trans hγ_min hγ₁.1).le
  have hγ₂_gt1 : 1 ≤ γ₂ := (lt_trans hγ_min hγ₂.1).le
  have hγ_min_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  have hγ_max_nn : 0 ≤ γ_max :=
    (lt_trans zero_lt_one (lt_trans hγ_min (lt_trans hγ₁.1 hγ₁.2))).le
  have hmin_ge : γ_min ≤ min γ₁ γ₂ := le_min hγ₁.1.le hγ₂.1.le
  have hmax_le : max γ₁ γ₂ ≤ γ_max := max_le hγ₁.2.le hγ₂.2.le
  have ha_unif : |imhAcceptProb γ₁ x y - imhAcceptProb γ₂ x y| ≤
      |γ₁ - γ₂| * ((γ_min - 1)⁻¹ * Real.exp (-1)) := by
    by_cases hyx : y ≤ x
    · let h : ℝ → ℝ := fun γ ↦ Real.exp ((γ - 1) * (y - x))
      have ha1 : imhAcceptProb γ₁ x y = h γ₁ := imhAcceptProb_of_le hγ₁_gt1 hyx
      have ha2 : imhAcceptProb γ₂ x y = h γ₂ := imhAcceptProb_of_le hγ₂_gt1 hyx
      rw [ha1, ha2]
      have hdiff : ∀ γ ∈ Icc (min γ₁ γ₂) (max γ₁ γ₂), DifferentiableAt ℝ h γ := fun γ _ ↦
        DifferentiableAt.exp ((differentiableAt_id.sub_const 1).mul_const (y - x))
      have hbound : ∀ γ ∈ Icc (min γ₁ γ₂) (max γ₁ γ₂),
          ‖deriv h γ‖ ≤ (γ_min - 1)⁻¹ * Real.exp (-1) := by
        intro γ hγ
        have hd : HasDerivAt h ((y - x) * Real.exp ((γ - 1) * (y - x))) γ := by
          have := HasDerivAt.exp (((hasDerivAt_id γ).sub_const 1).mul_const (y - x))
          refine this.congr_deriv ?_
          dsimp only [id_eq]
          ring
        rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact abs_sub_mul_exp_le hγ_min (hmin_ge.trans hγ.1) hyx
      have hmvt := (convex_Icc (min γ₁ γ₂) (max γ₁ γ₂)).norm_image_sub_le_of_norm_deriv_le
        hdiff hbound (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
        (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
      simpa [h, Real.norm_eq_abs, mul_comm] using hmvt
    · push Not at hyx
      rw [imhAcceptProb_of_ge hγ₁_gt1 hyx.le, imhAcceptProb_of_ge hγ₂_gt1 hyx.le,
        sub_self, abs_zero]
      exact mul_nonneg (abs_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hγ_min).le) (Real.exp_pos _).le)
  have ha2 : imhAcceptProb γ₂ x y ∈ Icc (0 : ℝ) 1 :=
    ⟨imhAcceptProb_nonneg _ _ _, imhAcceptProb_le_one _ _ _⟩
  have hg₁_bound : |γ₁ * Real.exp (-γ₁ * y)| ≤ γ_max * Real.exp (-γ_min * y) := by
    have hγ₁_nn : 0 ≤ γ₁ := (lt_trans hγ_min_pos hγ₁.1).le
    rw [abs_of_nonneg (mul_nonneg hγ₁_nn (Real.exp_pos _).le)]
    have hexp : Real.exp (-γ₁ * y) ≤ Real.exp (-γ_min * y) :=
      Real.exp_le_exp.mpr (by nlinarith [hγ₁.1])
    exact mul_le_mul hγ₁.2.le hexp (Real.exp_pos _).le hγ_max_nn
  have hg_lip : |γ₁ * Real.exp (-γ₁ * y) - γ₂ * Real.exp (-γ₂ * y)| ≤
      |γ₁ - γ₂| * (Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y))) := by
    let g : ℝ → ℝ := fun γ ↦ γ * Real.exp (-γ * y)
    have hdiff : ∀ γ ∈ Icc (min γ₁ γ₂) (max γ₁ γ₂), DifferentiableAt ℝ g γ := fun γ _ ↦
      differentiableAt_id.mul (DifferentiableAt.exp ((differentiableAt_id.neg).mul_const y))
    have hbound : ∀ γ ∈ Icc (min γ₁ γ₂) (max γ₁ γ₂),
        ‖deriv g γ‖ ≤ Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y)) := by
      intro γ hγ
      have hd : HasDerivAt g (Real.exp (-γ * y) - γ * y * Real.exp (-γ * y)) γ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 γ := hasDerivAt_id γ
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * y)) (-y * Real.exp (-γ * y)) γ := by
          have := HasDerivAt.exp ((hasDerivAt_id γ).neg.mul_const y)
          refine this.congr_deriv ?_
          dsimp only [Pi.neg_apply, id_eq]
          ring
        exact (h1.mul h2).congr_deriv (by ring)
      rw [hd.deriv, Real.norm_eq_abs]
      have hγ_ge : γ_min ≤ γ := hmin_ge.trans hγ.1
      have hγ_le : γ ≤ γ_max := hγ.2.trans hmax_le
      have hexp : Real.exp (-γ * y) ≤ Real.exp (-γ_min * y) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc |Real.exp (-γ * y) - γ * y * Real.exp (-γ * y)|
          ≤ |Real.exp (-γ * y)| + |γ * y * Real.exp (-γ * y)| := abs_sub _ _
        _ = Real.exp (-γ * y) + γ * (y * Real.exp (-γ * y)) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_nonneg (mul_nonneg
              (mul_nonneg (hγ_min_pos.le.trans hγ_ge) hy) (Real.exp_pos _).le)]
            ring
        _ ≤ Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y)) := by gcongr
    have hmvt := (convex_Icc (min γ₁ γ₂) (max γ₁ γ₂)).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
      (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
    simpa [g, Real.norm_eq_abs, mul_comm] using hmvt
  calc |imhAcceptProb γ₁ x y * (γ₁ * Real.exp (-γ₁ * y)) -
          imhAcceptProb γ₂ x y * (γ₂ * Real.exp (-γ₂ * y))|
      = |(imhAcceptProb γ₁ x y - imhAcceptProb γ₂ x y) * (γ₁ * Real.exp (-γ₁ * y)) +
          imhAcceptProb γ₂ x y * (γ₁ * Real.exp (-γ₁ * y) - γ₂ * Real.exp (-γ₂ * y))| := by
        ring_nf
    _ ≤ |(imhAcceptProb γ₁ x y - imhAcceptProb γ₂ x y) * (γ₁ * Real.exp (-γ₁ * y))| +
          |imhAcceptProb γ₂ x y * (γ₁ * Real.exp (-γ₁ * y) - γ₂ * Real.exp (-γ₂ * y))| :=
        abs_add_le _ _
    _ = |imhAcceptProb γ₁ x y - imhAcceptProb γ₂ x y| * |γ₁ * Real.exp (-γ₁ * y)| +
          |imhAcceptProb γ₂ x y| * |γ₁ * Real.exp (-γ₁ * y) - γ₂ * Real.exp (-γ₂ * y)| := by
        rw [abs_mul (imhAcceptProb γ₁ x y - imhAcceptProb γ₂ x y),
          abs_mul (imhAcceptProb γ₂ x y)]
    _ ≤ (|γ₁ - γ₂| * ((γ_min - 1)⁻¹ * Real.exp (-1))) * (γ_max * Real.exp (-γ_min * y)) +
          1 * (|γ₁ - γ₂| * (Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y)))) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul ha_unif hg₁_bound (abs_nonneg _)
            (mul_nonneg (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hγ_min).le) (Real.exp_pos _).le))
        · rw [abs_of_nonneg ha2.1]
          exact mul_le_mul ha2.2 hg_lip (abs_nonneg _) zero_le_one
    _ = |γ₁ - γ₂| * (((γ_min - 1)⁻¹ * Real.exp (-1)) * (γ_max * Real.exp (-γ_min * y)) +
          Real.exp (-γ_min * y) + γ_max * (y * Real.exp (-γ_min * y))) := by ring

private lemma imhKernel_measureReal_apply {γ_min γ_max : ℝ}
    {γ : Ioo γ_min γ_max} (hγ : 0 < γ.1) (x : Ici (0 : ℝ))
    {A : Set (Ici (0 : ℝ))} (hA : MeasurableSet A) :
    (imhKernel γ_min γ_max (γ, x)).real A =
      (∫ u in Ici (0 : ℝ),
        (Subtype.val '' A).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (imhAcceptProb γ.1 x.1 u * (γ.1 * Real.exp (-γ.1 * u)))) +
        A.indicator (fun _ ↦ imhRejectProb γ.1 x.1) x := by
  let B : Set ℝ := Subtype.val '' A
  have hB_meas : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hA
  let f : ℝ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hB_meas
  have hcompat : ∀ y : Ici (0 : ℝ), f y.1 = A.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    by_cases hy : y ∈ A
    · have hyB : y.1 ∈ B := ⟨y, hy, rfl⟩
      simp [f, hy, hyB]
    · have hyB : y.1 ∉ B := by rintro ⟨z, hz, hzx⟩; exact hy (Subtype.ext hzx ▸ hz)
      simp [f, hy, hyB]
  have hf_int : IntegrableOn (fun y : ℝ ↦
      f y * imhAcceptProb γ.1 x.1 y * (γ.1 * Real.exp (-γ.1 * y))) (Ici (0 : ℝ)) volume := by
    refine (integrableOn_imhAccept_proposal hγ x.1).mono'
      ((hf_meas.mul (measurable_imhAcceptProb.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ imhAcceptProb γ.1 x.1 y * (γ.1 * Real.exp (-γ.1 * y)) :=
      mul_nonneg (imhAcceptProb_nonneg _ _ _) (mul_nonneg hγ.le (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hnn]
    by_cases hy : y ∈ B
    · simp [f, hy]
    · simp only [f, indicator_of_notMem hy, zero_mul, abs_zero]
      exact mul_nonneg (imhAcceptProb_nonneg _ _ _) (mul_nonneg hγ.le (Real.exp_pos _).le)
  obtain ⟨_, hval⟩ := integral_imhKernel_coe_of_pos hγ x hf_meas hf_int
  have hind_int : (∫ y, f y.1 ∂imhKernel γ_min γ_max (γ, x)) =
      (imhKernel γ_min γ_max (γ, x)).real A := by
    have hcongr : (fun y : Ici (0 : ℝ) ↦ f y.1) = A.indicator (fun _ ↦ (1 : ℝ)) :=
      funext hcompat
    rw [hcongr, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind_int, hval]
  have hf_x : f x.1 * imhRejectProb γ.1 x.1 = A.indicator (fun _ ↦ imhRejectProb γ.1 x.1) x := by
    rw [hcompat]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hf_x]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun u _ ↦ ?_
  ring

/-- **Global state-uniform total-variation Lipschitz continuity of `imhKernel` in `γ`**: for any
`γ_min > 1` and `γ_max > γ_min`, there exists a finite constant `C_lip ≥ 0` (independent of `x`)
such that for all `γ₁ γ₂ : Ioo γ_min γ_max` and all `x : Ici (0 : ℝ)`,
`probTVDist (imhKernel γ_min γ_max (γ₁, x)) (imhKernel γ_min γ_max (γ₂, x)) ≤
  C_lip * |γ₁.1 - γ₂.1|`. -/
theorem probTVDist_imhKernel_le {γ_min γ_max : ℝ} (hγ_min : 1 < γ_min) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧
      ∀ (γ₁ γ₂ : Ioo γ_min γ_max) (x : Ici (0 : ℝ)),
        probTVDist (imhKernel γ_min γ_max (γ₁, x)) (imhKernel γ_min γ_max (γ₂, x)) ≤
          C_lip * |γ₁.1 - γ₂.1| := by
  have hγ_min_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  let I_mul : ℝ := (γ_min / 2)⁻¹ ^ 2 * Real.exp (-1)
  let C_dens : ℝ :=
    ((γ_min - 1)⁻¹ * Real.exp (-1) * γ_max + 1) * γ_min⁻¹ + γ_max * I_mul
  refine ⟨max C_dens 0, le_max_right _ _, fun γ₁ γ₂ x ↦ ?_⟩
  have hγ₁_pos : 0 < γ₁.1 := lt_trans hγ_min_pos γ₁.2.1
  have hγ₂_pos : 0 < γ₂.1 := lt_trans hγ_min_pos γ₂.2.1
  have hγ_max_pos : 0 < γ_max := lt_trans hγ₁_pos γ₁.2.2
  have hC_dens_pos : 0 ≤ C_dens := by
    have : 0 < γ_min - 1 := sub_pos.mpr hγ_min
    positivity
  rw [max_eq_left hC_dens_pos]
  obtain ⟨hint_exp, hval_exp⟩ := integrableOn_and_integral_Ici_exp_neg_mul hγ_min_pos 0
  obtain ⟨hint_mul, hval_mul⟩ := integrableOn_Ici_mul_exp_neg_mul hγ_min_pos
  have hdom_int : IntegrableOn (fun y : ℝ ↦
      ((γ_min - 1)⁻¹ * Real.exp (-1) * γ_max + 1) * Real.exp (-γ_min * y) +
        γ_max * (y * Real.exp (-γ_min * y))) (Ici (0 : ℝ)) volume :=
    (hint_exp.const_mul _).add (hint_mul.const_mul _)
  have hdom_val : ∫ y in Ici (0 : ℝ),
      (((γ_min - 1)⁻¹ * Real.exp (-1) * γ_max + 1) * Real.exp (-γ_min * y) +
        γ_max * (y * Real.exp (-γ_min * y))) ≤ C_dens := by
    rw [integral_add (hint_exp.const_mul _) (hint_mul.const_mul _), integral_const_mul,
      integral_const_mul, hval_exp, mul_zero, Real.exp_zero, mul_one]
    dsimp only [C_dens, I_mul]
    gcongr
  let g₁ : ℝ → ℝ := fun y ↦ imhAcceptProb γ₁.1 x.1 y * (γ₁.1 * Real.exp (-γ₁.1 * y))
  let g₂ : ℝ → ℝ := fun y ↦ imhAcceptProb γ₂.1 x.1 y * (γ₂.1 * Real.exp (-γ₂.1 * y))
  have hg₁_int : IntegrableOn g₁ (Ici 0) volume := integrableOn_imhAccept_proposal hγ₁_pos x.1
  have hg₂_int : IntegrableOn g₂ (Ici 0) volume := integrableOn_imhAccept_proposal hγ₂_pos x.1
  have hL1_bound : ∫ y in Ici (0 : ℝ), |g₁ y - g₂ y| ≤ C_dens * |γ₁.1 - γ₂.1| := by
    have hdiff_int : IntegrableOn (fun y : ℝ ↦ |g₁ y - g₂ y|) (Ici 0) volume :=
      (hg₁_int.sub hg₂_int).abs
    calc ∫ y in Ici (0 : ℝ), |g₁ y - g₂ y|
        ≤ ∫ y in Ici (0 : ℝ), |γ₁.1 - γ₂.1| *
            (((γ_min - 1)⁻¹ * Real.exp (-1) * γ_max + 1) * Real.exp (-γ_min * y) +
              γ_max * (y * Real.exp (-γ_min * y))) := by
          refine setIntegral_mono_ae_restrict hdiff_int (hdom_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
          have hpt := abs_imhAccept_proposal_sub_le_uniform hγ_min γ₁.2 γ₂.2 hy (x := x.1)
          refine hpt.trans_eq ?_
          ring
      _ = |γ₁.1 - γ₂.1| * ∫ y in Ici (0 : ℝ),
            (((γ_min - 1)⁻¹ * Real.exp (-1) * γ_max + 1) * Real.exp (-γ_min * y) +
              γ_max * (y * Real.exp (-γ_min * y))) := integral_const_mul _ _
      _ ≤ C_dens * |γ₁.1 - γ₂.1| := by
          rw [mul_comm C_dens]
          exact mul_le_mul_of_nonneg_left hdom_val (abs_nonneg _)
  rw [probTVDist_eq_tvDist_div_two]
  have hbound_nn : 0 ≤ C_dens * |γ₁.1 - γ₂.1| := mul_nonneg hC_dens_pos (abs_nonneg _)
  have hetv : MeasureTheory.etvDist (imhKernel γ_min γ_max (γ₁, x))
      (imhKernel γ_min γ_max (γ₂, x)) ≤ 2 * ENNReal.ofReal (C_dens * |γ₁.1 - γ₂.1|) := by
    rw [MeasureTheory.etvDist_le_two_mul_iff (by simp)]
    intro A hA
    have hdiff_ev : (imhKernel γ_min γ_max (γ₁, x)).real A -
        (imhKernel γ_min γ_max (γ₂, x)).real A ≤ C_dens * |γ₁.1 - γ₂.1| := by
      rw [imhKernel_measureReal_apply hγ₁_pos x hA, imhKernel_measureReal_apply hγ₂_pos x hA]
      let B : Set ℝ := Subtype.val '' A
      have hB_meas : MeasurableSet B :=
        (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hA
      let indB : ℝ → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
      have hB1 : IntegrableOn (fun u : ℝ ↦ indB u * g₁ u) (Ici 0) volume := by
        refine hg₁_int.mono' ((measurable_const.indicator hB_meas).mul
          ((measurable_imhAcceptProb.comp (measurable_const.prodMk (measurable_const.prodMk
            measurable_id))).mul (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
        have hnn : 0 ≤ g₁ u := mul_nonneg (imhAcceptProb_nonneg _ _ _)
          (mul_nonneg hγ₁_pos.le (Real.exp_pos _).le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        by_cases hu : u ∈ B <;> simp [indB, hu, hnn]
      have hB2 : IntegrableOn (fun u : ℝ ↦ indB u * g₂ u) (Ici 0) volume := by
        refine hg₂_int.mono' ((measurable_const.indicator hB_meas).mul
          ((measurable_imhAcceptProb.comp (measurable_const.prodMk (measurable_const.prodMk
            measurable_id))).mul (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
        have hnn : 0 ≤ g₂ u := mul_nonneg (imhAcceptProb_nonneg _ _ _)
          (mul_nonneg hγ₂_pos.le (Real.exp_pos _).le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        by_cases hu : u ∈ B <;> simp [indB, hu, hnn]
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, indicator_of_mem hx, imhRejectProb_def, imhRejectProb_def]
        have hrew : (∫ u in Ici (0 : ℝ), indB u * g₁ u) + (1 - ∫ u in Ici (0 : ℝ), g₁ u) -
            ((∫ u in Ici (0 : ℝ), indB u * g₂ u) + (1 - ∫ u in Ici (0 : ℝ), g₂ u)) =
            ∫ u in Ici (0 : ℝ), (1 - indB u) * (g₂ u - g₁ u) := by
          have hsub1 : (∫ u in Ici (0 : ℝ), (1 - indB u) * g₁ u) =
              (∫ u in Ici (0 : ℝ), g₁ u) - ∫ u in Ici (0 : ℝ), indB u * g₁ u := by
            have heq : (fun u ↦ (1 - indB u) * g₁ u) = fun u ↦ g₁ u - indB u * g₁ u := by
              ext u; ring
            rw [heq, integral_sub hg₁_int hB1]
          have hsub2 : (∫ u in Ici (0 : ℝ), (1 - indB u) * g₂ u) =
              (∫ u in Ici (0 : ℝ), g₂ u) - ∫ u in Ici (0 : ℝ), indB u * g₂ u := by
            have heq : (fun u ↦ (1 - indB u) * g₂ u) = fun u ↦ g₂ u - indB u * g₂ u := by
              ext u; ring
            rw [heq, integral_sub hg₂_int hB2]
          have hi1 : IntegrableOn (fun u : ℝ ↦ (1 - indB u) * g₁ u) (Ici 0) volume := by
            have heq : (fun u ↦ (1 - indB u) * g₁ u) = fun u ↦ g₁ u - indB u * g₁ u := by
              ext u; ring
            rw [heq]; exact hg₁_int.sub hB1
          have hi2 : IntegrableOn (fun u : ℝ ↦ (1 - indB u) * g₂ u) (Ici 0) volume := by
            have heq : (fun u ↦ (1 - indB u) * g₂ u) = fun u ↦ g₂ u - indB u * g₂ u := by
              ext u; ring
            rw [heq]; exact hg₂_int.sub hB2
          have heq12 : (fun u ↦ (1 - indB u) * (g₂ u - g₁ u)) =
              fun u ↦ (1 - indB u) * g₂ u - (1 - indB u) * g₁ u := by
            ext u; ring
          rw [heq12, integral_sub hi2 hi1, hsub2, hsub1]
          ring
        rw [hrew]
        have hi_tot : IntegrableOn (fun u : ℝ ↦ (1 - indB u) * (g₂ u - g₁ u)) (Ici 0) volume := by
          have heq : (fun u ↦ (1 - indB u) * (g₂ u - g₁ u)) =
              fun u ↦ (g₂ u - g₁ u) - (indB u * g₂ u - indB u * g₁ u) := by
            ext u; ring
          rw [heq]; exact (hg₂_int.sub hg₁_int).sub (hB2.sub hB1)
        calc ∫ u in Ici (0 : ℝ), (1 - indB u) * (g₂ u - g₁ u)
            ≤ ‖∫ u in Ici (0 : ℝ), (1 - indB u) * (g₂ u - g₁ u)‖ := Real.le_norm_self _
          _ ≤ ∫ u in Ici (0 : ℝ), ‖(1 - indB u) * (g₂ u - g₁ u)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Ici (0 : ℝ), |g₁ u - g₂ u| := by
              refine setIntegral_mono_ae_restrict hi_tot.norm (hg₁_int.sub hg₂_int).abs ?_
              filter_upwards with u
              rw [Real.norm_eq_abs, abs_mul, abs_sub_comm (g₂ u)]
              by_cases hu : u ∈ B
              · simp [indB, hu]
              · simp [indB, hu]
          _ ≤ C_dens * |γ₁.1 - γ₂.1| := hL1_bound
      · simp only [hx, not_false_eq_true, indicator_of_notMem, add_zero]
        rw [← integral_sub hB1 hB2]
        calc ∫ u in Ici (0 : ℝ), (indB u * g₁ u - indB u * g₂ u)
            ≤ ‖∫ u in Ici (0 : ℝ), (indB u * g₁ u - indB u * g₂ u)‖ := Real.le_norm_self _
          _ ≤ ∫ u in Ici (0 : ℝ), ‖indB u * g₁ u - indB u * g₂ u‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Ici (0 : ℝ), |g₁ u - g₂ u| := by
              refine setIntegral_mono_ae_restrict (hB1.sub hB2).norm (hg₁_int.sub hg₂_int).abs ?_
              filter_upwards with u
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
              by_cases hu : u ∈ B <;> simp [indB, hu]
          _ ≤ C_dens * |γ₁.1 - γ₂.1| := hL1_bound
    have h1 := ENNReal.ofReal_le_ofReal (show (imhKernel γ_min γ_max (γ₁, x)).real A ≤
        (imhKernel γ_min γ_max (γ₂, x)).real A + C_dens * |γ₁.1 - γ₂.1| by linarith)
    rw [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hbound_nn, ofReal_measureReal]
      at h1
    exact h1
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hbound_nn,
    ← MeasureTheory.tvDist] at htr
  linarith

private lemma imh_drift_first_part_le {γ α x : ℝ}
    (hγ : 1 < γ) (hα : α < 1) (hx : 0 ≤ x) :
    (γ / (α - 1) + γ / (γ - α) + γ - 1) * Real.exp (-(γ - α) * x) -
        (γ / (α - 1)) * Real.exp (-(γ - 1) * x) ≤
      γ / (γ - α) + γ - 1 := by
  let f : ℝ → ℝ := fun t ↦
    (γ / (α - 1) + γ / (γ - α) + γ - 1) * Real.exp (-(γ - α) * t) -
      (γ / (α - 1)) * Real.exp (-(γ - 1) * t)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα
  have hγ_α : 0 < γ - α := sub_pos.mpr (lt_trans hα hγ)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hanti : AntitoneOn f (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_nn : 0 ≤ t := ht.le
    have hd : HasDerivAt f
        (-(γ - α) * (γ / (α - 1) + γ / (γ - α) + γ - 1) * Real.exp (-(γ - α) * t) +
          (γ - 1) * (γ / (α - 1)) * Real.exp (-(γ - 1) * t)) t := by
      have h_e1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(γ - α) * u))
          (-(γ - α) * Real.exp (-(γ - α) * t)) t := by
        have := HasDerivAt.exp ((hasDerivAt_id t).const_mul (-(γ - α)))
        refine this.congr_deriv ?_
        dsimp only [id_eq]
        ring
      have h_e2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(γ - 1) * u))
          (-(γ - 1) * Real.exp (-(γ - 1) * t)) t := by
        have := HasDerivAt.exp ((hasDerivAt_id t).const_mul (-(γ - 1)))
        refine this.congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hc := (h_e1.const_mul (γ / (α - 1) + γ / (γ - α) + γ - 1)).sub
        (h_e2.const_mul (γ / (α - 1)))
      refine hc.congr_deriv ?_
      ring
    rw [hd.deriv]
    have hfactor : -(γ - α) * (γ / (α - 1) + γ / (γ - α) + γ - 1) * Real.exp (-(γ - α) * t) +
          (γ - 1) * (γ / (α - 1)) * Real.exp (-(γ - 1) * t) =
        -Real.exp (-(γ - α) * t) *
          ((γ * (γ - 1) / (1 - α)) * (Real.exp ((1 - α) * t) - 1) + (γ - α) * (γ - 1)) := by
      have hexp_eq :
          Real.exp (-(γ - 1) * t) = Real.exp (-(γ - α) * t) * Real.exp ((1 - α) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      have hα1 : α - 1 = -(1 - α) := by ring
      rw [hα1]
      field_simp [h1mα.ne', hγ_α.ne']
      ring
    rw [hfactor]
    have hexp_ge1 : 0 ≤ Real.exp ((1 - α) * t) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg h1mα.le ht_nn))
    have hbr_pos : 0 ≤ (γ * (γ - 1) / (1 - α)) * (Real.exp ((1 - α) * t) - 1) +
        (γ - α) * (γ - 1) := by
      have h1 : 0 ≤ (γ * (γ - 1) / (1 - α)) * (Real.exp ((1 - α) * t) - 1) := by positivity
      have h2 : 0 ≤ (γ - α) * (γ - 1) := mul_nonneg hγ_α.le hγ1.le
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hbr_pos
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only [f] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  linarith

/-- **Simultaneous subgeometric drift for `imhKernel` (`Proposition 10`, drift part)**: given
`1 < γ_min < γ_max < 2` and `ε ∈ (0, 2 - γ_max)`, let `α = 1 - ε`, `V(x) = e^{α x}`,
`β = (2 - ε - γ_max) / (1 - ε) ∈ (0, 1)`, `K = γ_max / (γ_min - 1 + ε) + γ_max - 1`, and
`φ(w) = γ_min * w ^ β`. Then `HasSimulSubgeomDrift (imhKernel γ_min γ_max) V φ K`. -/
theorem hasSimulSubgeomDrift_imhKernel {γ_min γ_max ε : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (_hγ_max : γ_max < 2)
    (hε : ε ∈ Ioo 0 (2 - γ_max)) :
    let α : ℝ := 1 - ε
    let β : ℝ := (2 - ε - γ_max) / (1 - ε)
    let K : ℝ := γ_max / (γ_min - 1 + ε) + γ_max - 1
    let V : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp (α * x.1)
    let φ : ℝ → ℝ := fun w ↦ γ_min * w ^ β
    HasSimulSubgeomDrift (imhKernel γ_min γ_max) V φ K := by
  dsimp only
  set α : ℝ := 1 - ε
  set β : ℝ := (2 - ε - γ_max) / (1 - ε)
  set K : ℝ := γ_max / (γ_min - 1 + ε) + γ_max - 1
  let V : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp (α * x.1)
  let φ : ℝ → ℝ := fun w ↦ γ_min * w ^ β
  have hε_lt_1 : ε < 1 := lt_trans hε.2 (by linarith)
  have hα_pos : 0 < α := sub_pos.mpr hε_lt_1
  have hα_lt_1 : α < 1 := sub_lt_self 1 hε.1
  have hγmin_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr (by linarith [hε.2])) hα_pos
  have hβ_lt_1 : β < 1 := by
    rw [div_lt_one hα_pos]
    linarith [hγ_min, hγ_lt]
  have hden_pos : 0 < γ_min - α := by dsimp [α]; linarith [hγ_min, hε.1]
  have hK_nonneg : 0 ≤ K := by
    have hγmax_pos : 0 < γ_max := lt_trans hγmin_pos hγ_lt
    have hden_eq : γ_min - 1 + ε = γ_min - α := by dsimp [α]; ring
    have hdiv_pos : 0 < γ_max / (γ_min - 1 + ε) := by rw [hden_eq]; exact div_pos hγmax_pos hden_pos
    have : 0 ≤ γ_max - 1 := by linarith [hγ_min, hγ_lt]
    dsimp only [K]
    linarith
  refine ⟨Real.continuous_exp.measurable.comp (measurable_const.mul measurable_subtype_coe),
    fun x ↦ Real.one_le_exp (mul_nonneg hα_pos.le x.2),
    concaveOn_Ici_const_mul_rpow hγmin_pos ⟨hβ_pos, hβ_lt_1⟩,
    strictMonoOn_const_mul_rpow hγmin_pos hβ_pos,
    by dsimp [φ]; rw [Real.zero_rpow hβ_pos.ne', mul_zero],
    tendsto_const_mul_rpow_atTop hγmin_pos hβ_pos,
    tendsto_const_mul_rpow_div_self_atTop γ_min hβ_lt_1,
    hK_nonneg, ?_⟩
  intro γ x
  have hγ1 : 1 < γ.1 := lt_trans hγ_min γ.2.1
  have hαγ : α < γ.1 := lt_trans hα_lt_1 hγ1
  obtain ⟨hint, hid⟩ := imhKernel_integral_exp_sub hγ1 hαγ hα_lt_1.ne x
  refine ⟨hint, ?_⟩
  rw [hid]
  have hfirst := imh_drift_first_part_le hγ1 hα_lt_1 x.2
  have hden_eq : γ_min - 1 + ε = γ_min - α := by dsimp [α]; ring
  have hfrac_le : γ.1 / (γ.1 - α) ≤ γ_max / (γ_min - 1 + ε) := by
    rw [hden_eq]
    exact (div_le_div_of_nonneg_left (lt_trans zero_lt_one hγ1).le hden_pos
      (sub_le_sub_right γ.2.1.le α)).trans (div_le_div_of_nonneg_right γ.2.2.le hden_pos.le)
  have hpow_V : (fun w ↦ γ_min * w ^ β) ((fun x ↦ Real.exp (α * x.1)) x) =
      γ_min * Real.exp ((2 - ε - γ_max) * x.1) := by
    dsimp only
    rw [← Real.exp_mul]
    congr 2
    dsimp [α, β]
    field_simp [hα_pos.ne']
  have hexp_ge : Real.exp ((2 - ε - γ_max) * x.1) ≤ Real.exp ((1 + α - γ.1) * x.1) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : 2 - ε - γ_max ≤ 1 + α - γ.1 := by dsimp [α]; linarith [γ.2.2]
    exact mul_le_mul_of_nonneg_right hle x.2
  have hlast : γ_min * Real.exp ((2 - ε - γ_max) * x.1) ≤ γ.1 * Real.exp ((1 + α - γ.1) * x.1) :=
    mul_le_mul γ.2.1.le hexp_ge (Real.exp_pos _).le (lt_trans zero_lt_one hγ1).le
  rw [hpow_V]
  linarith [γ.2.2]

/-- **Simultaneous local Doeblin contraction for `imhKernel` (`Proposition 10`, minorization
part)**: for any `γ_min > 1`, `γ_max > γ_min`, and any bounded sublevel set
`S = {p : Ici (0 : ℝ) × Ici (0 : ℝ) | V p.1 + V p.2 ≤ R}` with `V(x) = e^{α x}` (`α > 0`),
there exists `α_c ∈ (0, 1)` such that
`IsSimulLocallyContracting (imhKernel γ_min γ_max) S α_c`. -/
theorem isSimulLocallyContracting_imhKernel {γ_min γ_max α R : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hα : 0 < α) :
    let V : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp (α * x.1)
    ∃ α_c : ℝ, IsSimulLocallyContracting (imhKernel γ_min γ_max)
      {p : Ici (0 : ℝ) × Ici (0 : ℝ) | V p.1 + V p.2 ≤ R} α_c := by
  dsimp only
  let V : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp (α * x.1)
  let x_top : ℝ := max 0 (Real.log (max 1 R) / α)
  have hx_top_nn : 0 ≤ x_top := le_max_left 0 _
  have hγ_min_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  have hγ_max_pos : 0 < γ_max := lt_trans hγ_min_pos hγ_lt
  let α_c : ℝ := (γ_min / (2 * γ_max)) * Real.exp (-(γ_max - 1) * x_top)
  have hα_c_pos : 0 < α_c := by positivity
  have hα_c_lt_1 : α_c < 1 := by
    have h1 : γ_min / (2 * γ_max) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have h2 : Real.exp (-(γ_max - 1) * x_top) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by linarith [hγ_min, hγ_lt])) hx_top_nn)
    have h1n : γ_min / (2 * γ_max) * Real.exp (-(γ_max - 1) * x_top) ≤ (1 / 2) * 1 :=
      mul_le_mul h1.le h2 (Real.exp_pos _).le (by norm_num)
    linarith
  let ν_γ : Measure (Ici (0 : ℝ)) :=
    (Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
      (fun y ↦ ENNReal.ofReal (γ_max * Real.exp (-γ_max * y.1)))
  have hν_prob : IsProbabilityMeasure ν_γ := by
    refine ⟨?_⟩
    change ((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
      (fun y ↦ ENNReal.ofReal (γ_max * Real.exp (-γ_max * y.1)))) univ = 1
    rw [withDensity_apply _ .univ, Measure.restrict_univ,
      lintegral_comap_Ici_coe (h := fun y ↦ ENNReal.ofReal (γ_max * Real.exp (-γ_max * y)))
        (by fun_prop)]
    obtain ⟨hint, hval⟩ := integrableOn_and_integral_Ici_zero_mul_exp_neg hγ_max_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ mul_nonneg hγ_max_pos.le (Real.exp_pos _).le), hval, ENNReal.ofReal_one]
  refine ⟨α_c, ?_⟩
  let C_set : Set (Ici (0 : ℝ)) := {x : Ici (0 : ℝ) | x.1 ≤ x_top}
  have hS_sub : {p : Ici (0 : ℝ) × Ici (0 : ℝ) | V p.1 + V p.2 ≤ R} ⊆ C_set ×ˢ C_set := by
    intro p hp
    have hp_le : V p.1 + V p.2 ≤ R := hp
    have hVx : ∀ z : Ici (0 : ℝ), V z ≤ R → z.1 ≤ x_top := fun z hz ↦ by
      have h1 : 1 ≤ R := (Real.one_le_exp (mul_nonneg hα.le z.2)).trans hz
      have hmax : max 1 R = R := max_eq_right h1
      have hlog : α * z.1 ≤ Real.log R := by
        rw [← Real.log_exp (α * z.1)]
        exact Real.log_le_log (Real.exp_pos _) hz
      have hdiv : z.1 ≤ Real.log (max 1 R) / α := by
        rw [hmax, le_div_iff₀ hα]
        linarith
      exact hdiv.trans (le_max_right 0 _)
    refine ⟨hVx p.1 (by
        have h := Real.one_le_exp (mul_nonneg hα.le p.2.2)
        change 1 ≤ V p.2 at h; linarith),
      hVx p.2 (by
        have h := Real.one_le_exp (mul_nonneg hα.le p.1.2)
        change 1 ≤ V p.1 at h; linarith)⟩
  have hcontr_box : IsSimulLocallyContracting (imhKernel γ_min γ_max) (C_set ×ˢ C_set) α_c := by
    refine isSimulLocallyContracting_of_minorization_ennreal (imhKernel γ_min γ_max)
      ⟨hα_c_pos, hα_c_lt_1⟩ fun γ ↦ ⟨ν_γ, hν_prob, fun x hx ↦ ?_⟩
    rw [Measure.le_iff]
    intro A hA
    have hγ_pos : 0 < γ.1 := lt_trans hγ_min_pos γ.2.1
    rw [imhKernel_apply_of_pos hγ_pos x, add_apply, smul_apply, smul_eq_mul]
    change ENNReal.ofReal α_c * ((Measure.comap (Subtype.val : Ici (0 : ℝ) → ℝ) volume).withDensity
      (fun y ↦ ENNReal.ofReal (γ_max * Real.exp (-γ_max * y.1)))) A ≤ _
    rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_indicator hA, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hA)]
    refine le_add_of_le_of_nonneg (lintegral_mono fun y ↦ ?_) (by simp)
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul hα_c_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_le : x.1 ≤ x_top := hx
      have hyx_ge : -x_top ≤ y.1 - x.1 := by
        have hy_nn : (0 : ℝ) ≤ y.1 := y.2
        linarith
      have h1 : Real.exp (-(γ_max - 1) * x_top) ≤ imhAcceptProb γ.1 x.1 y.1 := by
        rw [imhAcceptProb_def]
        refine le_min ?_ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by linarith [hγ_min, hγ_lt])) hx_top_nn))
        refine Real.exp_le_exp.mpr ?_
        have hγ1 : 0 ≤ γ.1 - 1 := sub_nonneg.mpr (lt_trans hγ_min γ.2.1).le
        calc -(γ_max - 1) * x_top = (γ_max - 1) * (-x_top) := by ring
          _ ≤ (γ.1 - 1) * (-x_top) := by nlinarith [γ.2.2, hx_top_nn]
          _ ≤ (γ.1 - 1) * (y.1 - x.1) := mul_le_mul_of_nonneg_left hyx_ge hγ1
      have h2 : γ_min * Real.exp (-γ_max * y.1) ≤ γ.1 * Real.exp (-γ.1 * y.1) := by
        have hy_nn : (0 : ℝ) ≤ y.1 := y.2
        have hexp : Real.exp (-γ_max * y.1) ≤ Real.exp (-γ.1 * y.1) :=
          Real.exp_le_exp.mpr (by nlinarith [γ.2.2])
        exact mul_le_mul γ.2.1.le hexp (Real.exp_pos _).le hγ_pos.le
      calc α_c * (γ_max * Real.exp (-γ_max * y.1))
          = ((1 / 2 : ℝ) * Real.exp (-(γ_max - 1) * x_top)) *
              (γ_min * Real.exp (-γ_max * y.1)) := by
            dsimp [α_c]; field_simp [hγ_max_pos.ne']
        _ ≤ Real.exp (-(γ_max - 1) * x_top) * (γ_min * Real.exp (-γ_max * y.1)) := by
            have : (1 / 2 : ℝ) * Real.exp (-(γ_max - 1) * x_top) ≤
                1 * Real.exp (-(γ_max - 1) * x_top) := by gcongr; norm_num
            rw [one_mul] at this
            exact mul_le_mul_of_nonneg_right this (mul_nonneg hγ_min_pos.le (Real.exp_pos _).le)
        _ ≤ imhAcceptProb γ.1 x.1 y.1 * (γ.1 * Real.exp (-γ.1 * y.1)) :=
            mul_le_mul h1 h2 (mul_nonneg hγ_min_pos.le (Real.exp_pos _).le)
              (imhAcceptProb_nonneg _ _ _)
    · simp [hy]
  exact ⟨hcontr_box.1, fun p hp γ ↦ hcontr_box.2 p (hS_sub hp) γ⟩

private instance instPolishSpaceIciReal : PolishSpace (Ici (0 : ℝ)) :=
  isClosed_Ici.polishSpace

/-- **Quantitative polynomial upper bound for the adaptive IMH sampler (Proposition 10)**: for
$1 < \gamma_{\min} < \gamma_{\max} < 2$, $\varepsilon \in (0, 2 - \gamma_{\max})$, any adaptive plan
`Q` with quantitative diminishing adaptation
`IsQuantDiminishingAdaptive (imhKernel γ_min γ_max) Q γ₀ x₀ G`, and any `η ∈ (0, 1)`, there exist
constants `c₀, M_hi > 0`, `δ ∈ (0, 1)`, `α_c ∈ (0, 1)`, and `s_η : ℕ` giving the explicit
polynomial convergence rate for
`probTVDist (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ (T + t)) imhTargetMeasure` with
$T = s_\eta + G^{-1}(t^2 / \eta)$. -/
theorem proposition_adaptive_mhi_ub {γ_min γ_max ε : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hγ_max : γ_max < 2)
    (hε : ε ∈ Ioo 0 (2 - γ_max))
    (Q : AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)))
    (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) {G : ℕ → ℝ}
    (hda : IsQuantDiminishingAdaptive (imhKernel γ_min γ_max) Q γ₀ x₀ G)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    let β : ℝ := (2 - ε - γ_max) / (1 - ε)
    ∃ (c₀ δ α_c M_hi : ℝ) (s_η : ℕ),
      0 < c₀ ∧ δ ∈ Ioo (0 : ℝ) 1 ∧ α_c ∈ Ioo (0 : ℝ) 1 ∧ 0 < M_hi ∧
        ∀ t : ℕ,
          let T : ℕ := s_η + invDecayStep G ((t : ℝ) ^ 2 / η)
          let m_den : ℝ :=
            -Real.log (((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β))) /
              Real.log (1 - α_c) + 1
          probTVDist
              (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ (T + t)) imhTargetMeasure ≤
            (M_hi * (1 + T)) / ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) +
              2 * η := by
  dsimp only
  set α : ℝ := 1 - ε
  set β : ℝ := (2 - ε - γ_max) / (1 - ε)
  set K : ℝ := γ_max / (γ_min - 1 + ε) + γ_max - 1
  let V : Ici (0 : ℝ) → ℝ := fun x ↦ Real.exp (α * x.1)
  let φ : ℝ → ℝ := fun w ↦ γ_min * w ^ β
  have hε_lt_1 : ε < 1 := lt_trans hε.2 (by linarith)
  have hα_pos : 0 < α := sub_pos.mpr hε_lt_1
  have hα_lt_1 : α < 1 := sub_lt_self 1 hε.1
  have hγmin_pos : 0 < γ_min := lt_trans zero_lt_one hγ_min
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr (by linarith [hε.2])) hα_pos
  have hβ_lt_1 : β < 1 := by rw [div_lt_one hα_pos]; linarith [hγ_min, hγ_lt]
  have hdrift := hasSimulSubgeomDrift_imhKernel hγ_min hγ_lt hγ_max hε
  change HasSimulSubgeomDrift (imhKernel γ_min γ_max) V φ K at hdrift
  have hV_int : Integrable V imhTargetMeasure := by
    rw [integrable_imhTargetMeasure_coe (by fun_prop : Measurable (fun u : ℝ ↦ Real.exp (α * u)))]
    have heq : (fun y : ℝ ↦ Real.exp (α * y) * Real.exp (-y)) =
        fun y : ℝ ↦ Real.exp (-(1 - α) * y) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrableOn_and_integral_Ici_exp_neg_mul (sub_pos.mpr hα_lt_1) 0).1
  let δ : ℝ := 1 / 2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let R : ℝ := genInv φ (2 * K / (1 - δ))
  obtain ⟨α_c, hcontr⟩ := isSimulLocallyContracting_imhKernel (R := R) hγ_min hγ_lt hα_pos
  obtain ⟨s_η, hs_η⟩ := theorem_adapt_ub (imhKernel γ_min γ_max) imhTargetMeasure
    (kernelAt_imhKernel_invariant γ_min γ_max) hdrift hV_int hδ hcontr Q γ₀ x₀ hda hη
  let ψ : ℝ → ℝ := fun v ↦ δ * φ v
  let r : ℝ → ℝ := subgeomRateDeriv ψ
  let C : ℝ := (r 1 / r 0) * (R + 2 * K * (r 1 / r 0))
  have hψ_eq : ψ = fun v ↦ (δ * γ_min) * v ^ β := by ext v; dsimp [ψ, φ]; ring
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hr_pos : 0 < r 1 / r 0 :=
    div_pos (subgeomRateDeriv_pos hconcψ hposψ 1) (subgeomRateDeriv_pos hconcψ hposψ 0)
  have hVpi_nn : 0 ≤ ∫ y, V y ∂imhTargetMeasure :=
    integral_nonneg fun y ↦ le_trans zero_le_one (hdrift.one_le_V y)
  have hR_nn : 0 ≤ R :=
    genInv_nonneg (nonempty_genInv_set_of_tendsto_atTop hdrift.tendsto_phi_atTop _)
  have hC_nn : 0 ≤ C :=
    mul_nonneg hr_pos.le (add_nonneg hR_nn (mul_nonneg (by linarith [hdrift.K_nonneg]) hr_pos.le))
  let M_hi : ℝ := max (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂imhTargetMeasure) + C)
    ((r 1 / r 0) * K)
  have hM_hi_pos : 0 < M_hi := by
    have hVx_nn : 0 ≤ V x₀ := le_trans zero_le_one (hdrift.one_le_V x₀)
    have h1 : 0 < 2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂imhTargetMeasure) + C := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨γ_min, δ, α_c, M_hi, s_η, hγmin_pos, hδ, hcontr.1, hM_hi_pos, fun t ↦ ?_⟩
  have hub := hs_η t
  dsimp only at hub ⊢
  let T : ℕ := s_η + invDecayStep G ((t : ℝ) ^ 2 / η)
  have hHt_eq : subgeomRateInv 1 ψ t = ((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β)) := by
    rw [hψ_eq, subgeomRateInv_const_mul_rpow one_pos (mul_pos hδ.1 hγmin_pos) ⟨hβ_pos, hβ_lt_1⟩
      (Nat.cast_nonneg t), Real.one_rpow]
  let m_den : ℝ :=
    -Real.log (((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β))) / Real.log (1 - α_c) + 1
  have hm_den_pos : 0 < m_den := by
    have hge1 : 1 ≤ ((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β)) := by
      refine Real.one_le_rpow ?_ (div_nonneg zero_le_one (sub_pos.mpr hβ_lt_1).le)
      have : 0 ≤ (1 - β) * (δ * γ_min) * t :=
        mul_nonneg (mul_nonneg (sub_pos.mpr hβ_lt_1).le (mul_pos hδ.1 hγmin_pos).le)
          (Nat.cast_nonneg t)
      linarith
    have hlog1 : 0 ≤ Real.log (((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β))) :=
      Real.log_nonneg hge1
    have hlog2 : Real.log (1 - α_c) < 0 :=
      Real.log_neg (sub_pos.mpr hcontr.1.2) (sub_lt_self 1 hcontr.1.1)
    have hdiv : 0 ≤ -Real.log (((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β))) /
        Real.log (1 - α_c) :=
      div_nonneg_of_nonpos (neg_nonpos.mpr hlog1) hlog2.le
    linarith
  have hHden_eq : subgeomRateInv 1 ψ ((t : ℝ) / m_den) =
      ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) := by
    rw [hψ_eq, subgeomRateInv_const_mul_rpow one_pos (mul_pos hδ.1 hγmin_pos) ⟨hβ_pos, hβ_lt_1⟩
      (div_nonneg (Nat.cast_nonneg t) hm_den_pos.le), Real.one_rpow]
  rw [hHt_eq, hHden_eq] at hub
  have hden_pos : 0 < ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) := by
    refine Real.rpow_pos_of_pos ?_ _
    have : 0 ≤ (1 - β) * (δ * γ_min) * (t / m_den) :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hβ_lt_1).le (mul_pos hδ.1 hγmin_pos).le)
        (div_nonneg (Nat.cast_nonneg t) hm_den_pos.le)
    linarith
  have hnum_le :
      (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂imhTargetMeasure) + K * (T : ℝ)) + C) /
          ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) ≤
        (M_hi * (1 + (T : ℝ))) /
          ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) := by
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have h1 : 2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂imhTargetMeasure) + C ≤ M_hi := le_max_left _ _
    have h2 : (r 1 / r 0) * K ≤ M_hi := le_max_right _ _
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    calc 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂imhTargetMeasure) + K * (T : ℝ)) + C
        = (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂imhTargetMeasure) + C) +
            ((r 1 / r 0) * K) * (T : ℝ) := by ring
      _ ≤ M_hi * 1 + M_hi * (T : ℝ) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_right h2 hT_nn)
      _ = M_hi * (1 + (T : ℝ)) := by ring
  refine hub.trans ?_
  change (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂imhTargetMeasure) + K * (T : ℝ)) + C) /
      ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) + 2 * η ≤
    (M_hi * (1 + (T : ℝ))) /
      ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) + 2 * η
  linarith [hnum_le]

end UpperBoundIMH

/-! ### 2. Explicit Non-Constant State-Dependent Adaptive Plan Benchmark -/

section StateAdaptivePlan

/-- **Explicit state-dependent diminishing adaptation plan** for the IMH sampler:
at step `n`, deterministically sets
$$\Gamma_{n+1} = \gamma_{\mathrm{mid}} + \frac{r_0}{(n + 2)^2} \tanh(X_n),$$
where $\gamma_{\mathrm{mid}} = (\gamma_{\min} + \gamma_{\max}) / 2$ and
$r_0 = (\gamma_{\max} - \gamma_{\min}) / 4$. Because $|\tanh(x)| < 1$ and $1 / (n + 2)^2 \le 1/4$,
$\Gamma_{n+1} \in (\gamma_{\min}, \gamma_{\max})$ strictly for every history, depends nontrivially
on the Markov state $X_n$, and satisfies $|\Gamma_{n+1} - \Gamma_n| \le O(1 / (n + 1)^2)$ uniformly
across all trajectories. -/
def imhStateAdaptiveGamma (γ_min γ_max : ℝ) (hγ_lt : γ_min < γ_max)
    (n : ℕ) (hist : Π _ : Finset.Iic n, Ioo γ_min γ_max × Ici (0 : ℝ)) : Ioo γ_min γ_max :=
  let γ_mid : ℝ := (γ_min + γ_max) / 2
  let r₀ : ℝ := (γ_max - γ_min) / 4
  let x_n : ℝ := (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩).2.1
  let val : ℝ := γ_mid + r₀ / ((n : ℝ) + 2) ^ 2 * Real.tanh x_n
  ⟨val, by
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hden_ge : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      nlinarith
    have hrad_lt : r₀ / ((n : ℝ) + 2) ^ 2 < (γ_max - γ_min) / 2 := by
      have h1 : r₀ / ((n : ℝ) + 2) ^ 2 ≤ r₀ / 4 :=
        div_le_div_of_nonneg_left hr₀_pos.le zero_lt_four hden_ge
      dsimp [r₀] at h1 ⊢
      linarith
    have htanh : |Real.tanh x_n| ≤ 1 := (Real.abs_tanh_lt_one x_n).le
    have hstep : |r₀ / ((n : ℝ) + 2) ^ 2 * Real.tanh x_n| < (γ_max - γ_min) / 2 := by
      rw [abs_mul, abs_of_pos (div_pos hr₀_pos (by positivity))]
      calc r₀ / ((n : ℝ) + 2) ^ 2 * |Real.tanh x_n|
          ≤ r₀ / ((n : ℝ) + 2) ^ 2 * 1 := by gcongr
        _ < (γ_max - γ_min) / 2 := by linarith
    have hbd := abs_lt.mp hstep
    dsimp [val, γ_mid] at hbd ⊢
    constructor <;> linarith⟩

private lemma measurable_tanh : Measurable Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').measurable

lemma measurable_imhStateAdaptiveGamma (γ_min γ_max : ℝ) (hγ_lt : γ_min < γ_max) (n : ℕ) :
    Measurable (imhStateAdaptiveGamma γ_min γ_max hγ_lt n) := by
  refine Measurable.subtype_mk ?_
  have hx : Measurable (fun h : Π _ : Finset.Iic n, Ioo γ_min γ_max × Ici (0 : ℝ) ↦
      (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply _))
  exact measurable_const.add (measurable_const.mul (measurable_tanh.comp hx))

/-- Deterministic `AdaptationPlan` driven by `imhStateAdaptiveGamma`. -/
def imhStateAdaptivePlan (γ_min γ_max : ℝ) (hγ_lt : γ_min < γ_max) :
    AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)) where
  kernel n := Kernel.deterministic (imhStateAdaptiveGamma γ_min γ_max hγ_lt n)
    (measurable_imhStateAdaptiveGamma γ_min γ_max hγ_lt n)
  isMarkov _n := inferInstance

/-- `imhStateAdaptivePlan` is genuinely state-dependent at `n = 0` (`x = 0` vs `x = 1`). -/
theorem imhStateAdaptivePlan_nontrivial {γ_min γ_max : ℝ} (hγ_lt : γ_min < γ_max) :
    let h0 : Π _ : Finset.Iic 0, Ioo γ_min γ_max × Ici (0 : ℝ) := fun _ ↦
      (⟨(γ_min + γ_max) / 2, by constructor <;> linarith⟩, ⟨0, le_rfl⟩)
    let h1 : Π _ : Finset.Iic 0, Ioo γ_min γ_max × Ici (0 : ℝ) := fun _ ↦
      (⟨(γ_min + γ_max) / 2, by constructor <;> linarith⟩, ⟨1, zero_le_one⟩)
    imhStateAdaptiveGamma γ_min γ_max hγ_lt 0 h0 ≠
      imhStateAdaptiveGamma γ_min γ_max hγ_lt 0 h1 := by
  dsimp only
  intro h_eq
  have hval := congrArg Subtype.val h_eq
  dsimp only [imhStateAdaptiveGamma] at hval
  have hr₀_pos : 0 < (γ_max - γ_min) / 4 := by linarith
  have htanh0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
  have htanh1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (by simp [Real.sinh_pos_iff]) (Real.cosh_pos 1)
  simp only [Nat.cast_zero, zero_add, htanh0, mul_zero] at hval
  nlinarith

/-- Almost-sure `O(1 / (t + 1))` quantitative diminishing adaptation for `imhStateAdaptivePlan`:
there exists `C > 0` such that
`IsQuantDiminishingAdaptive (imhKernel γ_min γ_max) (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀
  (fun t ↦ C / ((t : ℝ) + 1))`. -/
theorem imhStateAdaptivePlan_isQuantDiminishingAdaptive
    {γ_min γ_max : ℝ} (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max)
    (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) :
    ∃ C > 0, IsQuantDiminishingAdaptive (imhKernel γ_min γ_max)
      (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀ (fun t ↦ C / ((t : ℝ) + 1)) := by
  obtain ⟨C_lip, hC_lip_nn, hC_lip⟩ := probTVDist_imhKernel_le (γ_max := γ_max) hγ_min
  let C₀ : ℝ := max (C_lip * (γ_max - γ_min)) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto_one
    (imhKernel γ_min γ_max) (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀
    (fun t ↦ div_pos hC₀_pos (by positivity))
    (fun a b hab ↦ div_lt_div_of_pos_left hC₀_pos (by positivity)
      (by exact_mod_cast Nat.succ_lt_succ hab))
    (tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    ⟨C_lip, hC_lip_nn, fun γ₁ γ₂ x ↦ hC_lip γ₁ γ₂ x⟩ ?_⟩
  have hstep_ae : ∀ t : ℕ, ∀ᵐ ω ∂adaptiveLaw (imhKernel γ_min γ_max)
      (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀,
      paramCoord (t + 1) ω = imhStateAdaptiveGamma γ_min γ_max hγ_lt t (frestrictLe t ω) := by
    intro t
    let μ := adaptiveLaw (imhKernel γ_min γ_max) (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀
    let S : Set ((Π _ : Finset.Iic t, Ioo γ_min γ_max × Ici (0 : ℝ)) ×
        (Ioo γ_min γ_max × Ici (0 : ℝ))) :=
      {p | p.2.1 ≠ imhStateAdaptiveGamma γ_min γ_max hγ_lt t p.1}
    have hdiag : MeasurableSet {q : Ioo γ_min γ_max × Ioo γ_min γ_max | q.1 ≠ q.2} := by
      have : {q : Ioo γ_min γ_max × Ioo γ_min γ_max | q.1 ≠ q.2} =
          (diagonal (Ioo γ_min γ_max))ᶜ := by ext ⟨a, b⟩; simp
      rw [this]; exact measurableSet_diagonal.compl
    have hS_meas : MeasurableSet S := hdiag.preimage ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_imhStateAdaptiveGamma γ_min γ_max hγ_lt t).comp measurable_fst))
    have hpre_meas : MeasurableSet {ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) |
        paramCoord (t + 1) ω ≠ imhStateAdaptiveGamma γ_min γ_max hγ_lt t (frestrictLe t ω)} := by
      change MeasurableSet
        ((fun ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' S)
      exact hS_meas.preimage ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
    have hlint_zero : ∫⁻ ω, {ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) |
          paramCoord (t + 1) ω ≠
            imhStateAdaptiveGamma γ_min γ_max hγ_lt t (frestrictLe t ω)}.indicator
          (1 : (ℕ → Ioo γ_min γ_max × Ici (0 : ℝ)) → ℝ≥0∞) ω ∂μ = 0 := by
      have heq : (fun ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) ↦
            {ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) | paramCoord (t + 1) ω ≠
              imhStateAdaptiveGamma γ_min γ_max hγ_lt t (frestrictLe t ω)}.indicator
                (1 : (ℕ → Ioo γ_min γ_max × Ici (0 : ℝ)) → ℝ≥0∞) ω) =
          fun ω ↦ S.indicator 1 (frestrictLe t ω, ω (t + 1)) := by
        ext ω
        by_cases h : (ω (t + 1)).1 = imhStateAdaptiveGamma γ_min γ_max hγ_lt t (frestrictLe t ω)
        · simp [S, paramCoord_apply, h]
        · simp [S, paramCoord_apply, h]
      rw [heq]
      dsimp only [μ]
      rw [lintegral_frestrictLe_succ_adaptiveLaw _ _ _ _ t (F := S.indicator 1)
        (measurable_const.indicator hS_meas)]
      have hmeas_outer : Measurable (fun ω : ℕ → Ioo γ_min γ_max × Ici (0 : ℝ) ↦
          ∫⁻ (z : Ioo γ_min γ_max × Ici (0 : ℝ)), S.indicator 1 (frestrictLe t ω, z)
            ∂(adaptiveStepKernel (imhKernel γ_min γ_max)
              (imhStateAdaptivePlan γ_min γ_max hγ_lt) t) (frestrictLe t ω)) :=
        (Measurable.lintegral_kernel_prod_right
          (κ := adaptiveStepKernel (imhKernel γ_min γ_max)
            (imhStateAdaptivePlan γ_min γ_max hγ_lt) t)
          (f := fun h z ↦ S.indicator 1 (h, z)) (measurable_const.indicator hS_meas)).comp
          (measurable_frestrictLe t)
      refine (lintegral_eq_zero_iff' hmeas_outer.aemeasurable).mpr (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [lintegral_adaptiveStepKernel _ _ _ _ (F := fun z ↦ S.indicator 1 (frestrictLe t ω, z))
        (by fun_prop)]
      dsimp only [imhStateAdaptivePlan]
      have hmeas_inner : Measurable (fun γ' : Ioo γ_min γ_max ↦
          ∫⁻ (x' : Ici (0 : ℝ)), S.indicator 1 (frestrictLe t ω, γ', x')
            ∂(imhKernel γ_min γ_max) (γ', lastState t (frestrictLe t ω))) := by
        have hm1 : Measurable (Function.uncurry (fun p : Ioo γ_min γ_max × Ici (0 : ℝ) ↦
            fun x' : Ici (0 : ℝ) ↦ S.indicator (1 : ((Π _ : Finset.Iic t,
              Ioo γ_min γ_max × Ici (0 : ℝ)) × (Ioo γ_min γ_max × Ici (0 : ℝ))) → ℝ≥0∞)
              (frestrictLe t ω, (p.1, x')))) :=
          (measurable_const.indicator hS_meas).comp
            (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        exact (Measurable.lintegral_kernel_prod_right (κ := imhKernel γ_min γ_max) hm1).comp
          (measurable_id.prodMk measurable_const)
      rw [Kernel.lintegral_deterministic' (hf := hmeas_inner)]
      refine (lintegral_eq_zero_iff' (by fun_prop)).mpr (ae_of_all _ fun y ↦ ?_)
      simp [S]
    rw [lintegral_indicator_one hpre_meas] at hlint_zero
    exact ae_iff.2 (by simpa using hlint_zero)
  filter_upwards [ae_all_iff.2 hstep_ae] with ω hω
  have hbound : ∀ t : ℕ, 1 ≤ t →
      dist (paramCoord (t + 1) ω) (paramCoord t ω) ≤ (γ_max - γ_min) / ((t : ℝ) + 1) ^ 2 := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht)
    rw [hω (m + 1), hω m]
    dsimp only [imhStateAdaptiveGamma, Subtype.dist_eq, Real.dist_eq]
    set γ_mid : ℝ := (γ_min + γ_max) / 2
    set r₀ : ℝ := (γ_max - γ_min) / 4
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hdiff_eq : (γ_mid + r₀ / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 *
          Real.tanh (frestrictLe (m + 1) ω ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).2.1) -
        (γ_mid + r₀ / ((m : ℝ) + 2) ^ 2 *
          Real.tanh (frestrictLe m ω ⟨m, Finset.mem_Iic.2 le_rfl⟩).2.1) =
        r₀ / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 *
          Real.tanh (frestrictLe (m + 1) ω ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).2.1 -
        r₀ / ((m : ℝ) + 2) ^ 2 *
          Real.tanh (frestrictLe m ω ⟨m, Finset.mem_Iic.2 le_rfl⟩).2.1 := by ring
    rw [hdiff_eq]
    have ht1 : |Real.tanh (frestrictLe (m + 1) ω ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).2.1| ≤ 1 :=
      (Real.abs_tanh_lt_one _).le
    have ht2 : |Real.tanh (frestrictLe m ω ⟨m, Finset.mem_Iic.2 le_rfl⟩).2.1| ≤ 1 :=
      (Real.abs_tanh_lt_one _).le
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hd1 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith
    have hd2 : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith
    calc |r₀ / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 *
            Real.tanh (frestrictLe (m + 1) ω ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).2.1 -
          r₀ / ((m : ℝ) + 2) ^ 2 *
            Real.tanh (frestrictLe m ω ⟨m, Finset.mem_Iic.2 le_rfl⟩).2.1|
        ≤ |r₀ / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 *
            Real.tanh (frestrictLe (m + 1) ω ⟨m + 1, Finset.mem_Iic.2 le_rfl⟩).2.1| +
          |r₀ / ((m : ℝ) + 2) ^ 2 *
            Real.tanh (frestrictLe m ω ⟨m, Finset.mem_Iic.2 le_rfl⟩).2.1| := abs_sub _ _
      _ ≤ r₀ / (((m + 1 : ℕ) : ℝ) + 2) ^ 2 + r₀ / ((m : ℝ) + 2) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hr₀_pos.le (sq_nonneg _)),
            abs_of_nonneg (div_nonneg hr₀_pos.le (sq_nonneg _))]
          exact add_le_add
            (mul_le_of_le_one_right (div_nonneg hr₀_pos.le (sq_nonneg _)) ht1)
            (mul_le_of_le_one_right (div_nonneg hr₀_pos.le (sq_nonneg _)) ht2)
      _ ≤ r₀ / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + r₀ / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hd1)
            (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hd2)
      _ ≤ (γ_max - γ_min) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have hsub : 0 ≤ (γ_max - γ_min) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
          have heq : r₀ / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + r₀ / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 =
              (1 / 2 : ℝ) * ((γ_max - γ_min) / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
            dsimp [r₀]; ring
          rw [heq]; linarith
  have htend_inv : Tendsto (fun t : ℕ ↦ ((γ_max - γ_min) / C₀) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv
    (Eventually.of_forall fun t ↦ div_nonneg dist_nonneg (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hb := hbound t ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  calc dist (paramCoord (t + 1) ω) (paramCoord t ω) / (C₀ / ((t : ℝ) + 1))
      ≤ ((γ_max - γ_min) / ((t : ℝ) + 1) ^ 2) / (C₀ / ((t : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hb (div_pos hC₀_pos ht1_pos).le
    _ = ((γ_max - γ_min) / C₀) / ((t : ℝ) + 1) := by
        field_simp [hC₀_pos.ne', ht1_pos.ne']

/-- **End-to-end two-sided polynomial convergence sandwich on the state-dependent adaptive IMH
benchmark**: combining `proposition_lb_imh_tv` and `proposition_adaptive_mhi_ub` on
`imhStateAdaptivePlan`. -/
theorem imhStateAdaptivePlan_sandwich {γ_min γ_max ε α_lb : ℝ}
    (hγ_min : 1 < γ_min) (hγ_lt : γ_min < γ_max) (hγ_max : γ_max < 2)
    (hε : ε ∈ Ioo 0 (2 - γ_max)) (hα_lb : α_lb ∈ Ioo 1 γ_min)
    (γ₀ : Ioo γ_min γ_max) (x₀ : Ici (0 : ℝ)) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    let Q := imhStateAdaptivePlan γ_min γ_max hγ_lt
    let M_star : ℝ := α_lb ^ (-1 / (α_lb - 1)) - α_lb ^ (-α_lb / (α_lb - 1))
    let c_star : ℝ := γ_max / (α_lb - 1) + γ_min / (γ_min - α_lb) + γ_max - 1
    let β : ℝ := (2 - ε - γ_max) / (1 - ε)
    ∃ (C_da c₀ δ α_c M_hi : ℝ) (s_η : ℕ),
      0 < C_da ∧ 0 < c₀ ∧ δ ∈ Ioo (0 : ℝ) 1 ∧ α_c ∈ Ioo (0 : ℝ) 1 ∧ 0 < M_hi ∧
        ∀ t : ℕ,
          let G : ℕ → ℝ := fun k ↦ C_da / ((k : ℝ) + 1)
          let T : ℕ := s_η + invDecayStep G ((t : ℝ) ^ 2 / η)
          let m_den : ℝ :=
            -Real.log (((1 - β) * (δ * γ_min) * t + 1) ^ (1 / (1 - β))) /
              Real.log (1 - α_c) + 1
          M_star / (c_star * (T + t) + Real.exp (α_lb * x₀.1)) ^ (1 / (α_lb - 1)) ≤
              probTVDist (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ (T + t))
                imhTargetMeasure ∧
            probTVDist (adaptiveMarginal (imhKernel γ_min γ_max) Q γ₀ x₀ (T + t))
                imhTargetMeasure ≤
              (M_hi * (1 + T)) / ((1 - β) * (δ * γ_min) * (t / m_den) + 1) ^ (1 / (1 - β)) +
                2 * η := by
  dsimp only
  obtain ⟨C_da, hC_da_pos, hda⟩ := imhStateAdaptivePlan_isQuantDiminishingAdaptive
    hγ_min hγ_lt γ₀ x₀
  obtain ⟨c₀, δ, α_c, M_hi, s_η, hc₀, hδ, hα_c, hM_hi, hub⟩ :=
    proposition_adaptive_mhi_ub hγ_min hγ_lt hγ_max hε
      (imhStateAdaptivePlan γ_min γ_max hγ_lt) γ₀ x₀ hda hη
  refine ⟨C_da, c₀, δ, α_c, M_hi, s_η, hC_da_pos, hc₀, hδ, hα_c, hM_hi, fun t ↦ ?_⟩
  let T : ℕ := s_η + invDecayStep (fun k ↦ C_da / ((k : ℝ) + 1)) ((t : ℝ) ^ 2 / η)
  refine ⟨?_, hub t⟩
  have hlb := proposition_lb_imh_tv hγ_min hγ_lt hα_lb γ₀ x₀ (T + t)
  have hbdd : BddBelow ((fun Q' : AdaptationPlan (Ioo γ_min γ_max) (Ici (0 : ℝ)) ↦
      probTVDist (adaptiveMarginal (imhKernel γ_min γ_max) Q' γ₀ x₀ (T + t))
        imhTargetMeasure) '' univ) :=
    ⟨0, by rintro _ ⟨_, -, rfl⟩; exact probTVDist_nonneg _ _⟩
  push_cast at hlb
  exact hlb.trans (csInf_le hbdd (mem_image_of_mem _ (mem_univ _)))

end StateAdaptivePlan

end Papers.arxiv_2411_17084
