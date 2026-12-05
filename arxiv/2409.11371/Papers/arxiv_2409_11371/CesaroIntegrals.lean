module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_11371.CompactSpectralLB
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Completeness of $VH(\mathbb{D})$, Taylor Functionals, and Radial Integral Helpers

This module establishes the completeness (`CompleteSpace`) of the `(DFS)`-space
$VH(\mathbb{D})$, continuity of the Taylor-coefficient functionals on $H(\mathbb{D})$, and
parametric complex differentiability and continuity of radial integral operators on $\mathbb{D}$
used throughout the analysis of Cesàro and generalized Cesàro operators in José Bonet's
*Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

* `instCompleteSpaceLogGrowthHolomorphic`, `taylorCoeffCLM`, `taylorCoeffOneCLM`:
  completeness of $VH(\mathbb{D})$ and continuous Taylor-coefficient functionals on
  $H(\mathbb{D})$.
* `hasDerivAt_cpow_radialIntegral`, `differentiableOn_cpow_radialIntegral`,
  `hasDerivAt_radialIntegral`, `differentiableOn_radialIntegral`,
  `hasDerivAt_mul_radialIntegral`, `mul_radialIntegral_ofReal`, `continuous_radialIntegral_op`:
  holomorphicity, ray-differentiation, real-interval change of variables, and continuity on
  $H(\mathbb{D})$ for weighted radial integral operators.
* `one_sub_mem_slitPlane_of_norm_lt_one`, `one_sub_ne_zero_of_norm_lt_one`,
  `frequently_real_Ioo_nhdsNE`: slit-plane and real-interval identity-theorem helpers on
  $\mathbb{D}$.

## Source correspondence

* `main.tex`, Section 1 (lines 227–230) and Sections 2–3:
  completeness of $VH(\mathbb{D})$ and analytic/integration infrastructure on $\mathbb{D}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Part 1: Completeness of $VH(\mathbb{D})$ and Taylor coefficient functionals -/

section CompletenessAndTaylorCLM

/-- $VH(\mathbb{D})$ is complete (`CompleteSpace`), as a countable `(DFS)`-space. -/
instance instCompleteSpaceLogGrowthHolomorphic : CompleteSpace LogGrowthHolomorphic :=
  isLBSystem_logGrowth.completeSpace_of_compact isCompactOperator_logGrowthBond

/-- Continuous $n$-th Taylor-coefficient linear functional $f \mapsto \widehat{f}(n)$ on
$H(\mathbb{D})$. -/
noncomputable def taylorCoeffCLM (n : ℕ) : HolomorphicOnDisc →L[ℂ] ℂ :=
  let toLin : HolomorphicOnDisc →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ taylorCoeff f n
      map_add' := fun f g ↦ taylorCoeff_add f g n
      map_smul' := fun c f ↦ taylorCoeff_smul c f n }
  { toLinearMap := toLin
    cont := by
      have hcoeff : ∀ f : HolomorphicOnDisc, toLin f =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • toFunC f z := fun f ↦ by
        have hd : DifferentiableOn ℂ (toFunC f) (closedBall (0 : ℂ) (1 / 2)) :=
          (differentiableOn_toFunC f).mono (closedBall_subset_ball (by norm_num))
        have hcif := hd.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 2) n
        change taylorCoeff f n = _
        rw [hcif, smul_eq_mul, taylorCoeff_def]
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
        have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hpi, hfac]
      have hloc : TendstoLocallyUniformlyOn
          (fun (f : HolomorphicOnDisc) (z : ℂ) ↦ TauCeti.HolomorphicFunctions.extend f z)
          (TauCeti.HolomorphicFunctions.extend (0 : HolomorphicOnDisc))
          (𝓝 0) (ball (0 : ℂ) 1) :=
        (TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn).mp
          (tendsto_id : Tendsto id (𝓝 (0 : HolomorphicOnDisc)) (𝓝 0))
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc
        (closedBall (0 : ℂ) (1 / 2)) (closedBall_subset_ball (by norm_num))
        (isCompact_closedBall 0 (1 / 2))
      rw [Metric.tendstoUniformlyOn_iff] at hunif
      refine continuous_of_continuousAt_zero toLin ?_
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
      intro ε hε
      let K : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1) * (2 * Real.pi)) + 1
      have hK_pos : 0 < K := by positivity
      filter_upwards [hunif (ε / K) (div_pos hε hK_pos)] with f hf
      rw [dist_zero_right, hcoeff f, norm_mul]
      have hbd : ‖∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • toFunC f z‖ ≤
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1) * (ε / K)) * |2 * Real.pi - 0| := by
        rw [circleIntegral]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
        have hmem : circleMap (0 : ℂ) (1 / 2) θ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_closedBall_zero_iff]; simp
        have hfθ := hf (circleMap (0 : ℂ) (1 / 2) θ) hmem
        rw [← toFunC_def, ← toFunC_def, toFunC_zero, dist_zero_left] at hfθ
        rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
          norm_circleMap_zero, Complex.norm_I, mul_one,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sub_zero]
        have hinv : ‖1 / circleMap (0 : ℂ) (1 / 2) θ ^ (n + 1)‖ = (2 : ℝ) ^ (n + 1) := by
          rw [one_div, norm_inv, norm_pow]; simp
        rw [hinv, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfθ.le (by positivity)) (by norm_num)
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hbd
      calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
            ‖∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (1 / (z - 0) ^ (n + 1)) • toFunC f z‖
          ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
              (((1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1) * (ε / K)) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ = (K - 1) * (ε / K) := by dsimp [K]; ring
        _ < K * (ε / K) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hK_pos)
        _ = ε := mul_div_cancel₀ ε hK_pos.ne' }

/-- Evaluation of `taylorCoeffCLM`. -/
@[simp, grind =]
theorem taylorCoeffCLM_apply (n : ℕ) (f : HolomorphicOnDisc) :
    taylorCoeffCLM n f = taylorCoeff f n := rfl

/-- Continuous first Taylor-coefficient linear functional $f \mapsto \widehat{f}(1) = f'(0)$ on
$H(\mathbb{D})$. -/
noncomputable def taylorCoeffOneCLM : HolomorphicOnDisc →L[ℂ] ℂ := taylorCoeffCLM 1

/-- Evaluation of `taylorCoeffOneCLM`. -/
@[simp, grind =]
theorem taylorCoeffOneCLM_apply (f : HolomorphicOnDisc) :
    taylorCoeffOneCLM f = taylorCoeff f 1 := rfl

end CompletenessAndTaylorCLM

/-! ### Part 2: Radial parametric integration and slit-disc helpers on $\mathbb{D}$ -/

section RadialIntegralHelpers

private lemma norm_ofReal_mul_le {t r : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ r) :
    ‖(t : ℂ) * z‖ ≤ r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz

private lemma norm_ofReal_mul_lt {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    ‖(t : ℂ) * z‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

/-- Identity theorem helper on the unit ball $\mathbb{D}$: a holomorphic function with zero
derivative and vanishing at $0$ is identically $0$ on $\mathbb{D}$. -/
theorem eq_zero_of_deriv_eq_zero_on_ball {D : ℂ → ℂ}
    (hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1))
    (hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0) (hD0 : D 0 = 0)
    {z : ℂ} (hz : ‖z‖ < 1) : D z = 0 := by
  have hconst := (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hD_diff
    (fun u hu ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hu]
      simpa using ((hD_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.congr_deriv
        (hD_deriv u hu)).hasFDerivAt.fderiv)
    (mem_ball_zero_iff.mpr hz) (mem_ball_self one_pos)
  rwa [hD0] at hconst

/-- Complex differentiability under a weighted radial integral
$z \mapsto \int_0^1 t^s \Phi(tz)\,dt$ for $\mathrm{Re}\,s > -1$ and $\Phi$ holomorphic on
$\mathbb{D}$. -/
theorem hasDerivAt_cpow_radialIntegral {s : ℂ} (hs : -1 < s.re) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * Φ ((t : ℂ) * z))
      (∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * ((t : ℂ) * deriv Φ ((t : ℂ) * z₀))) z₀ := by
  let r : ℝ := (‖z₀‖ + 1) / 2
  let δ : ℝ := (1 - ‖z₀‖) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have htz_mem : ∀ (t : ℝ) (z : ℂ), t ∈ Icc (0 : ℝ) 1 → z ∈ ball z₀ δ →
      (t : ℂ) * z ∈ closedBall (0 : ℂ) r := fun t z ht hz ↦ by
    have hdz : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
    exact mem_closedBall_zero_iff.mpr (norm_ofReal_mul_le ht (by dsimp [r, δ] at hdz ⊢; linarith))
  have hdΦ : ContinuousOn (deriv Φ) (ball (0 : ℂ) 1) := (hΦ.deriv isOpen_ball).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
    ((hdΦ.mono (closedBall_subset_ball hr1)).norm)
  have h_cpow : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' hs
  have h_cpow_meas := h_cpow.def'.aestronglyMeasurable
  have hcont_slice : ∀ z ∈ ball z₀ δ, ContinuousOn (fun t : ℝ ↦ Φ ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
    fun z hz ↦ hΦ.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ closedBall_subset_ball hr1 (htz_mem t z ht hz)
  have hcont_deriv : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * deriv Φ ((t : ℂ) * z₀)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.mul
      (hdΦ.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ closedBall_subset_ball hr1 (htz_mem t z₀ ht (mem_ball_self hδ)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) ↦ (t : ℂ) ^ s * Φ ((t : ℂ) * z))
    (F' := fun z (t : ℝ) ↦ (t : ℂ) ^ s * ((t : ℂ) * deriv Φ ((t : ℂ) * z)))
    (bound := fun t ↦ ‖(t : ℂ) ^ s‖ * max M 0) (ball_mem_nhds z₀ hδ) ?_ ?_ ?_ ?_
    (h_cpow.norm.mul_continuousOn continuousOn_const) ?_).2
  · filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    exact h_cpow_meas.mul (((hcont_slice z hz).mono (by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable (μ := volume)
      measurableSet_uIoc)
  · exact h_cpow.mul_continuousOn (by
      simpa [uIcc_of_le zero_le_one] using hcont_slice z₀ (mem_ball_self hδ))
  · exact h_cpow_meas.mul ((hcont_deriv.mono (by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable (μ := volume)
      measurableSet_uIoc)
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hbd : ‖deriv Φ ((t : ℂ) * z)‖ ≤ max M 0 :=
      (hM ⟨_, htz_mem t z (Ioc_subset_Icc_self ht) hz, rfl⟩).trans (le_max_left M 0)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul ht.2 hbd (norm_nonneg _) zero_le_one) (norm_nonneg _)
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hmem := closedBall_subset_ball hr1 (htz_mem t z (Ioc_subset_Icc_self ht) hz)
    have hcomp := (hΦ.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.comp z
      (by simpa using (hasDerivAt_id z).const_mul (t : ℂ))
    change HasDerivAt (fun w : ℂ ↦ Φ ((t : ℂ) * w)) (deriv Φ ((t : ℂ) * z) * (t : ℂ)) z at hcomp
    rw [mul_comm] at hcomp
    exact hcomp.const_mul ((t : ℂ) ^ s)

/-- Holomorphicity on $\mathbb{D}$ of the weighted radial integral
$z \mapsto \int_0^1 t^s \Phi(tz)\,dt$ for $\mathrm{Re}\,s > -1$. -/
theorem differentiableOn_cpow_radialIntegral {s : ℂ} (hs : -1 < s.re) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * Φ ((t : ℂ) * z))
      (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_cpow_radialIntegral hs hΦ
    (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- Complex differentiability under the radial integral $z \mapsto \int_0^1 \Phi(tz)\,dt$ for
$\Phi$ holomorphic on $\mathbb{D}$. -/
theorem hasDerivAt_radialIntegral {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * z))
      (∫ t in (0 : ℝ)..1, (t : ℂ) * deriv Φ ((t : ℂ) * z₀)) z₀ := by
  simpa using hasDerivAt_cpow_radialIntegral (s := 0) (by norm_num) hΦ hz₀

/-- Holomorphicity on $\mathbb{D}$ of the radial integral $z \mapsto \int_0^1 \Phi(tz)\,dt$. -/
theorem differentiableOn_radialIntegral {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * z)) (ball (0 : ℂ) 1) :=
  fun _ hz ↦
    (hasDerivAt_radialIntegral hΦ (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- Fundamental theorem along rays: $\frac{d}{dz}\bigl(z \int_0^1 \Phi(tz)\,dt\bigr) = \Phi(z)$
on $\mathbb{D}$. -/
theorem hasDerivAt_mul_radialIntegral {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ z * ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * z)) (Φ z₀) z₀ := by
  have hprod := (hasDerivAt_id z₀).mul (hasDerivAt_radialIntegral hΦ hz₀)
  have hdΦ : ContinuousOn (deriv Φ) (ball (0 : ℂ) 1) := (hΦ.deriv isOpen_ball).continuousOn
  have htz_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z₀ ∈ ball (0 : ℂ) 1 :=
    fun t ht ↦ mem_ball_zero_iff.mpr (norm_ofReal_mul_lt ht hz₀)
  let ψ : ℝ → ℂ := fun t ↦ (t : ℂ) * Φ ((t : ℂ) * z₀)
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (Φ ((t : ℂ) * z₀) + z₀ * ((t : ℂ) * deriv Φ ((t : ℂ) * z₀))) t := fun t ht ↦ by
    have hΦ_at := (hΦ.differentiableAt (isOpen_ball.mem_nhds (htz_mem t ht))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ w * z₀) z₀ ((t : ℂ)) := by
      simpa using (hasDerivAt_id ((t : ℂ))).mul_const z₀
    have hcomp : HasDerivAt (fun s : ℝ ↦ Φ ((s : ℂ) * z₀)) (z₀ * deriv Φ ((t : ℂ) * z₀)) t := by
      simpa [mul_comm] using (hΦ_at.comp (t : ℂ) hlin).comp_ofReal
    have hid_r : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have hmul := hid_r.mul hcomp
    convert hmul using 1
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Φ ((t : ℂ) * z₀)) volume 0 1 :=
    (hΦ.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      htz_mem).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ z₀ * ((t : ℂ) * deriv Φ ((t : ℂ) * z₀)))
      volume 0 1 :=
    (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
      (hdΦ.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        htz_mem))).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hψ_deriv t (by simpa [uIcc_of_le zero_le_one] using ht)) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hψ10 : ψ 1 - ψ 0 = Φ z₀ := by simp [ψ]
  rw [hψ10] at hftc
  change HasDerivAt (fun z : ℂ ↦ z * ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * z)) _ z₀ at hprod
  simpa [one_mul, ← hftc] using hprod

/-- Change of variables along real intervals: $x \int_0^1 \Phi(tx)\,dt = \int_0^x \Phi(s)\,ds$. -/
theorem mul_radialIntegral_ofReal (Φ : ℂ → ℂ) (x : ℝ) :
    (x : ℂ) * ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * (x : ℂ)) = ∫ s in (0 : ℝ)..x, Φ (s : ℂ) := by
  have hsmul : (x : ℂ) * ∫ t in (0 : ℝ)..1, Φ ((t : ℂ) * (x : ℂ)) =
      x • ∫ t in (0 : ℝ)..1, Φ (((t * x : ℝ) : ℂ)) := by
    simp [Complex.real_smul, Complex.ofReal_mul]
  rw [hsmul, intervalIntegral.smul_integral_comp_mul_right (fun s : ℝ ↦ Φ (s : ℂ)) x, zero_mul,
    one_mul]

/-- Continuity on $H(\mathbb{D})$ of radial-integral operators
$f \mapsto \bigl(z \mapsto \int_0^1 f(tz)\Psi(tz)\,dt\bigr)$ when $\Psi$ is continuous on
$\mathbb{D}$. -/
theorem continuous_radialIntegral_op {Ψ : ℂ → ℂ} (hΨ : ContinuousOn Ψ (ball (0 : ℂ) 1))
    (F : HolomorphicOnDisc →ₗ[ℂ] HolomorphicOnDisc)
    (hF : ∀ f : HolomorphicOnDisc, ∀ z : ℂ, ‖z‖ < 1 →
      toFunC (F f) z = ∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) * Ψ ((t : ℂ) * z)) :
    Continuous F := by
  refine continuous_of_continuousAt_zero F ?_
  rw [ContinuousAt, map_zero, TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn,
    unitDisc_def, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_comp
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp [tendstoUniformlyOn_empty]
  · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
      ((hΨ.mono (closedBall_subset_ball hr1)).norm)
    let M' : ℝ := max M 0 + 1
    have hM'_pos : 0 < M' := by positivity
    have hloc : TendstoLocallyUniformlyOn
        (fun (f : HolomorphicOnDisc) (z : ℂ) ↦ TauCeti.HolomorphicFunctions.extend f z)
        (TauCeti.HolomorphicFunctions.extend (0 : HolomorphicOnDisc)) (𝓝 0) (ball (0 : ℂ) 1) :=
      (TauCeti.HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn).mp
        (tendsto_id : Tendsto id (𝓝 (0 : HolomorphicOnDisc)) (𝓝 0))
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc
      (closedBall (0 : ℂ) r) (closedBall_subset_ball hr1) (isCompact_closedBall 0 r)
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif (ε / M') (div_pos hε hM'_pos)] with f hf z hzK
    have hzr : ‖z‖ ≤ r := hz₀_max hzK
    rw [← toFunC_def, ← toFunC_def, toFunC_zero, dist_zero_left]
    change ‖toFunC (F f) z‖ < ε
    rw [hF f z (hzr.trans_lt hr1)]
    have hle : ‖∫ t in (0 : ℝ)..1, toFunC f ((t : ℂ) * z) * Ψ ((t : ℂ) * z)‖ ≤
        ((ε / M') * max M 0) * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have htz : (t : ℂ) * z ∈ closedBall (0 : ℂ) r :=
        mem_closedBall_zero_iff.mpr (norm_ofReal_mul_le (Ioc_subset_Icc_self ht) hzr)
      have hftz := hf ((t : ℂ) * z) htz
      rw [← toFunC_def, ← toFunC_def, toFunC_zero, dist_zero_left] at hftz
      rw [norm_mul]
      exact mul_le_mul hftz.le ((hM ⟨_, htz, rfl⟩).trans (le_max_left _ _))
        (norm_nonneg _) (div_pos hε hM'_pos).le
    rw [sub_zero, abs_one, mul_one] at hle
    exact hle.trans_lt (by
      calc (ε / M') * max M 0 < (ε / M') * M' :=
            mul_lt_mul_of_pos_left (by dsimp [M']; linarith) (div_pos hε hM'_pos)
        _ = ε := div_mul_cancel₀ ε hM'_pos.ne')

/-- For `‖z‖ < 1`, `1 - z` lies in the complex slit plane. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- For `‖z‖ < 1`, `1 - z ≠ 0`. -/
theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)

/-- Any property holding on `(0, 1) ⊆ ℝ ⊆ ℂ` holds frequently along `𝓝[≠] ((1 / 2 : ℝ) : ℂ)`. -/
theorem frequently_real_Ioo_nhdsNE {P : ℂ → Prop}
    (hP : ∀ x ∈ Set.Ioo (0 : ℝ) 1, P (x : ℂ)) :
    ∃ᶠ w in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), P w := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨ε, hε, hU_sub⟩ := hU
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hmem : 1 / 2 + δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 4)]⟩
  refine ⟨((1 / 2 + δ : ℝ) : ℂ), hU_sub ⟨?_, ?_⟩, hP _ hmem⟩
  · rw [Metric.mem_ball, Complex.dist_eq,
      show (((1 / 2 + δ : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) = (δ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ.le]
    linarith [min_le_left (ε / 2) (1 / 4)]
  · intro heq
    have hre := congrArg Complex.re heq
    simp at hre
    linarith

end RadialIntegralHelpers

end Papers.arxiv_2409_11371
