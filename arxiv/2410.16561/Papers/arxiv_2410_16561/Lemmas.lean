module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun, Xinwang Liu, Kun Yuan, "Revisiting
   Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity,
   Sufficiency, and Acceleration", arXiv:2410.16561 (v1), https://arxiv.org/abs/2410.16561.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_16561/README.md.
-/

public import Papers.arxiv_2410_16561.Defs
public import PaperLib.Optimization.FirstOrder.GradientClippingExt
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import TauCeti.Probability.Independence.CondExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity

/-!
# Technical Lemmas and Clipping Analysis (`arXiv:2410.16561v1`)

Technical lemmas of Appendix A and the telescoping descent inequality for Sun, Liu, and Yuan
(`arXiv:2410.16561v1`), using only standard Lean axioms. See
`heavy-tailednoise2.tex` (`\label{lemma-c}`, `\eqref{conver-core}`) and
`Papers/arxiv_2410_16561/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2410_16561

/-! ### Normalized descent and telescoping expectation (`\label{lemma1}`, `\eqref{conver-core}`) -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized-step smooth descent lemma: for `L`-smooth `f` with gradient
`gf`, arbitrary `wDag m : E`, and `0 ≤ γ`,
`f (wDag - γ • normalizedDir m) - f wDag ≤ -γ * ‖gf wDag‖ + 2 * γ * ‖m - gf wDag‖ + L/2 * γ^2`. -/
theorem lemma1_normalized_descent {L : ℝ} {f : E → ℝ} {gf : E → E}
    (h : TauCeti.HasLipschitzGrad L f gf) (wDag m : E) {γ : ℝ} (hγ : 0 ≤ γ) :
    f (wDag - γ • Optimization.normalizedDir m) - f wDag ≤
      -γ * ‖gf wDag‖ + 2 * γ * ‖m - gf wDag‖ + L / 2 * γ ^ 2 :=
  Optimization.apply_sub_normalized_step_le h wDag m hγ

/-- Telescoping normalized descent bound (`\eqref{conver-core}`) over `t ∈ Finset.Icc 1 T`. -/
theorem telescoping_normalized_descent_expectation {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} {f : E → ℝ} {gf : E → E}
    (h : TauCeti.HasLipschitzGrad L f gf) {fMin : ℝ} (hfMin : ∀ w : E, fMin ≤ f w)
    (stepM : E → E → E → Ξ → E) (w0 : E) (ξ : ℕ → Ω → Ξ) {γ : ℝ} (hγ : 0 < γ)
    {T : ℕ} (hT : 1 ≤ T)
    (hf_int : ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ f (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)) μ)
    (hgf_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖) μ)
    (herr_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ ‖normalizedMomentumM stepM γ w0 (fun s ↦ ξ s ω) t -
        gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖) μ) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖ ∂μ ≤
      (f w0 - fMin) / (γ * T) +
        (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖normalizedMomentumM stepM γ w0 (fun s ↦ ξ s ω) t -
            gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖ ∂μ +
        L * γ / 2 := by
  let w : ℕ → Ω → E := fun t ω ↦ normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t
  let m : ℕ → Ω → E := fun t ω ↦ normalizedMomentumM stepM γ w0 (fun s ↦ ξ s ω) t
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      (∫ ω, f (w (t + 1) ω) ∂μ) - (∫ ω, f (w t ω) ∂μ) ≤
        -γ * (∫ ω, ‖gf (w t ω)‖ ∂μ) +
          2 * γ * (∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ) + L / 2 * γ ^ 2 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.1 ht).1)
    have htT : k + 1 ≤ T := (Finset.mem_Icc.1 ht).2
    have hf1 := hf_int (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hf2 := hf_int (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h1 := (hgf_int _ ht).const_mul (-γ)
    have h2 := (herr_int _ ht).const_mul (2 * γ)
    have him := integral_mono (hf2.sub hf1) ((h1.add h2).add (integrable_const (L / 2 * γ ^ 2)))
      fun ω ↦ by
        simpa only [w, m, Pi.sub_apply, Pi.add_apply, normalizedMomentumW_add_two] using
          lemma1_normalized_descent h (w (k + 1) ω) (m (k + 1) ω) hγ.le
    have h12 : Integrable (fun ω ↦ -γ * ‖gf (w (k + 1) ω)‖ +
        2 * γ * ‖m (k + 1) ω - gf (w (k + 1) ω)‖) μ := h1.add h2
    dsimp only [Pi.sub_apply, Pi.add_apply] at him
    rw [integral_sub hf2 hf1, integral_add h12 (integrable_const _), integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const] at him
    simpa [w, m] using him
  have hsum := Finset.sum_le_sum hstep
  have htele : ∑ t ∈ Finset.Icc 1 T, ((∫ ω, f (w (t + 1) ω) ∂μ) - (∫ ω, f (w t ω) ∂μ)) =
      (∫ ω, f (w (T + 1) ω) ∂μ) - f w0 := by
    rw [← Finset.Ico_succ_right_eq_Icc 1 T, Order.succ_eq_add_one, Finset.sum_Ico_sub
      (fun t ↦ ∫ ω, f (w t ω) ∂μ) (by omega : 1 ≤ T + 1)]; simp [w, normalizedMomentumW_one]
  have hfT : fMin ≤ ∫ ω, f (w (T + 1) ω) ∂μ := by
    simpa using integral_mono (integrable_const fMin)
      (hf_int (T + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)) (fun ω ↦ hfMin _)
  have hsum_rhs : ∑ t ∈ Finset.Icc 1 T, (-γ * (∫ ω, ‖gf (w t ω)‖ ∂μ) +
        2 * γ * (∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ) + L / 2 * γ ^ 2) =
      -γ * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (w t ω)‖ ∂μ) + 2 * γ * (∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ) + (T : ℝ) * (L / 2 * γ ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      show T + 1 - 1 = T by omega, nsmul_eq_mul]; ring
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hdiv := div_le_div_of_nonneg_right (by linarith :
    γ * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (w t ω)‖ ∂μ) ≤ (f w0 - fMin) +
      2 * γ * (∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ) +
      (T : ℝ) * (L / 2 * γ ^ 2)) (mul_pos hγ hT_pos).le
  rwa [show (γ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (w t ω)‖ ∂μ) / (γ * T) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (w t ω)‖ ∂μ by
      field_simp [hγ.ne', hT_pos.ne'],
    show ((f w0 - fMin) + 2 * γ * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ +
        (T : ℝ) * (L / 2 * γ ^ 2)) / (γ * T) = (f w0 - fMin) / (γ * T) +
      (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖m t ω - gf (w t ω)‖ ∂μ + L * γ / 2 by
      field_simp [hγ.ne', hT_pos.ne']] at hdiv

end Descent

/-! ### Bounded second-moment lemma under individual smoothness -/

section Lemma0

private lemma lipschitz_gf_of_isIndivSmooth {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {L B : ℝ} (hind : IsIndivSmoothObjective F gF f gf D w0 L B) (x y : E) :
    ‖gf x - gf y‖ ≤ L * ‖x - y‖ := by
  rw [← hind.expectation_gF x, ← hind.expectation_gF y,
    ← integral_sub (hind.integrable_gF x) (hind.integrable_gF y)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono ((hind.integrable_gF x).sub
    (hind.integrable_gF y)).norm (integrable_const _) fun z ↦
      (hind.hasLipschitzGrad_indiv z).lipschitz x y).trans (by simp))

private lemma lemma0_pointwise_integrable_and_bound {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 u : E} {σ p L B R : ℝ} (hR : 0 ≤ R) (hu : ‖u - w0‖ ≤ R)
    (hht : IsHeavyTailedNoise gF gf D σ p)
    (hind : IsIndivSmoothObjective F gF f gf D w0 L B) :
    Integrable (fun z' ↦ ‖gF u z' - gf u‖ ^ 2) D ∧
      ∫ z', ‖gF u z' - gf u‖ ^ 2 ∂D ≤ 4 * (B + L * R) ^ (2 - p) * σ ^ p := by
  have hC_nn : 0 ≤ B + L * R := by nlinarith [hind.B_pos, hind.L_pos, hR]
  have h_ae_gF : ∀ᵐ z' ∂D, ‖gF u z'‖ ≤ B + L * R := by
    filter_upwards [hind.ae_bound_init] with z' hz'
    have h2 := norm_add_le (gF w0 z') (gF u z' - gF w0 z'); rw [add_sub_cancel] at h2
    nlinarith [(hind.hasLipschitzGrad_indiv z').lipschitz u w0, hind.L_pos]
  have hgf_bound : ‖gf u‖ ≤ B + L * R := by
    rw [← hind.expectation_gF u]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (hind.integrable_gF u).norm (integrable_const _) h_ae_gF).trans (by simp))
  have h_ae_diff : ∀ᵐ z' ∂D, ‖gF u z' - gf u‖ ≤ 2 * (B + L * R) := by
    filter_upwards [h_ae_gF] with z' hz'; linarith [norm_sub_le (gF u z') (gf u)]
  have hint_sq : Integrable (fun z' ↦ ‖gF u z' - gf u‖ ^ 2) D :=
    (MemLp.of_bound ((hind.integrable_gF u).aestronglyMeasurable.sub aestronglyMeasurable_const)
      (2 * (B + L * R)) h_ae_diff).norm.integrable_sq
  have h_ae_pow : ∀ᵐ z' ∂D,
      ‖gF u z' - gf u‖ ^ 2 ≤ 4 * (B + L * R) ^ (2 - p) * ‖gF u z' - gf u‖ ^ p := by
    filter_upwards [h_ae_diff] with z' hz'
    set a := ‖gF u z' - gf u‖
    by_cases ha0 : a = 0
    · rw [ha0, zero_pow two_ne_zero]; positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
      have h2_le : (2 : ℝ) ^ (2 - p) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ))
        (z := (2 : ℝ)) (by norm_num) (by linarith [hht.one_lt_p])).trans (by norm_num)
      have hrp : a ^ (2 - p) ≤ 4 * (B + L * R) ^ (2 - p) :=
        ((Real.rpow_le_rpow ha_pos.le hz' (sub_nonneg.2 hht.p_le_two)).trans_eq
          (Real.mul_rpow zero_le_two hC_nn)).trans
          (mul_le_mul_of_nonneg_right h2_le (by positivity))
      exact (show a ^ 2 = a ^ (2 - p) * a ^ p by
          rw [← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_two]).trans_le
        (mul_le_mul_of_nonneg_right hrp (by positivity))
  have hint_mono := integral_mono_ae hint_sq ((hht.integrable_moment u).const_mul _) h_ae_pow
  rw [integral_const_mul] at hint_mono
  refine ⟨hint_sq, hint_mono.trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hht.moment_bound u)
    (show 0 ≤ 4 * (B + L * R) ^ (2 - p) by positivity)

/-- Conditional second-moment bound for any `normalizedMomentumW` iterate. -/
theorem lemma0_cond_second_moment_le {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    (stepM : E → E → E → Ξ → E) (w0 : E) (z : ℕ → Ξ) {σ p L B γ : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) (_ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∫ z', ‖gF (normalizedMomentumW stepM γ w0 z t) z' -
        gf (normalizedMomentumW stepM γ w0 z t)‖ ^ 2 ∂D ≤
      4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
  have hw : ‖normalizedMomentumW stepM γ w0 z t - w0‖ ≤ γ * (T : ℝ) :=
    (norm_normalizedMomentumW_sub_init_le stepM hγ w0 z t).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 htT) hγ)
  simpa only [mul_assoc] using
    (lemma0_pointwise_integrable_and_bound (mul_nonneg hγ (Nat.cast_nonneg T)) hw hht hind).2

/-- Specialization of `\label{lemma0}` to NSGD. -/
theorem lemma0_nsgd_second_moment_le {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    (w0 : E) (z : ℕ → Ξ) {σ p L B γ θ : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∫ z', ‖gF (nsgdW gF γ θ w0 z t) z' - gf (nsgdW gF γ θ w0 z t)‖ ^ 2 ∂D ≤
      4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
  simp_rw [nsgdW_eq]; exact lemma0_cond_second_moment_le (nsgdStepM gF θ) w0 z hht hind hγ ht1 htT

/-- Specialization of `\label{lemma0}` to NSGD-VR. -/
theorem lemma0_nsgdvr_second_moment_le {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    (w0 : E) (z : ℕ → Ξ) {σ p L B γ θ : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∫ z', ‖gF (nsgdvrW gF γ θ w0 z t) z' - gf (nsgdvrW gF γ θ w0 z t)‖ ^ 2 ∂D ≤
      4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
  simp_rw [nsgdvrW_eq]
  exact lemma0_cond_second_moment_le (nsgdvrStepM gF θ) w0 z hht hind hγ ht1 htT

/-- Specialization of `\label{lemma0}` to A-NSGD. -/
theorem lemma0_ansgd_second_moment_le {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
    [IsProbabilityMeasure D] {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    (w0 : E) (z : ℕ → Ξ) {σ p L B γ θ ζ : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ∫ z', ‖gF (ansgdW gF γ θ ζ w0 z t) z' - gf (ansgdW gF γ θ ζ w0 z t)‖ ^ 2 ∂D ≤
      4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
  simp_rw [ansgdW_eq]
  exact lemma0_cond_second_moment_le (ansgdStepM gF θ ζ) w0 z hht hind hγ ht1 htT

/-- Full expectation version of `\label{lemma0}` over an i.i.d. data stream `ξ`. -/
theorem lemma0_expectation_second_moment_le {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [mΞ : MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : Measure Ξ} [IsProbabilityMeasure D]
    {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E} (stepM : E → E → E → Ξ → E)
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2)) (w0 : E)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) {σ p L B γ : ℝ}
    {T t : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hind : IsIndivSmoothObjective F gF f gf D w0 L B) (hγ : 0 ≤ γ) (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hmap : μ.map (ξ t) = D) :
    ∫ ω, ‖gF (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t) (ξ t ω) -
        gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖ ^ 2 ∂μ ≤
      4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
  let X : Ω → E := fun ω ↦ normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) (k + 1)
  have hm := (dataFiltration ξ hξ).le k
  have hX_filt := measurable_normalizedMomentumW_succ hstep γ w0 hξ k
  have hX : Measurable X := hX_filt.mono hm le_rfl
  have hprod : μ.map (fun ω ↦ (X ω, ξ (k + 1) ω)) = (μ.map X).prod D := by
    simpa [hmap] using TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep hm hX_filt
      (hξ (k + 1)) (indep_succ_dataFiltration hξ hindep k) MeasurableSet.univ
  let φ : E × Ξ → ℝ := fun q ↦ ‖gF q.1 q.2 - gf q.1‖ ^ 2
  have hφ_sm : StronglyMeasurable φ := by
    have hcont : Continuous gf := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa only [dist_eq_norm, Real.coe_toNNReal L hind.L_pos.le] using
        lipschitz_gf_of_isIndivSmooth hind x y).continuous
    exact ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun z' ↦ (hind.hasLipschitzGrad_indiv z').continuous_grad)
        (fun w ↦ (hind.measurable_gF w).stronglyMeasurable)).sub
      (hcont.measurable.stronglyMeasurable.comp_measurable measurable_fst)).norm.pow 2
  let ν : Measure E := μ.map X
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmBall : MeasurableSet {u : E | ‖u - w0‖ ≤ γ * (T : ℝ)} := by
    simpa only [Metric.closedBall, dist_eq_norm] using
      (measurableSet_closedBall : MeasurableSet (Metric.closedBall w0 (γ * (T : ℝ))))
  have hν_ae : ∀ᵐ u ∂ν, ‖u - w0‖ ≤ γ * (T : ℝ) := (ae_map_iff hX.aemeasurable hmBall).2 <|
    Filter.Eventually.of_forall fun ω ↦ (norm_normalizedMomentumW_sub_init_le stepM hγ w0
      (fun s ↦ ξ s ω) (k + 1)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 htT) hγ)
  have hpt : ∀ᵐ u ∂ν, Integrable (fun z' ↦ φ (u, z')) D ∧
      ∫ z', φ (u, z') ∂D ≤ 4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := hν_ae.mono fun u hu ↦ by
    simpa only [mul_assoc] using lemma0_pointwise_integrable_and_bound
      (mul_nonneg hγ (Nat.cast_nonneg T)) hu hht hind
  have heq_pt (u) : (∫ z', ‖φ (u, z')‖ ∂D) = ∫ z', φ (u, z') ∂D := by simp [φ]
  have h_int_norm : Integrable (fun u ↦ ∫ z', ‖φ (u, z')‖ ∂D) ν := by
    refine Integrable.of_bound hφ_sm.norm.integral_prod_right'.aestronglyMeasurable
      (4 * (B + L * γ * T) ^ (2 - p) * σ ^ p) (hpt.mono fun u hu ↦ ?_)
    rw [heq_pt u, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z' ↦ sq_nonneg _)]
    exact hu.2
  calc ∫ ω, ‖gF (X ω) (ξ (k + 1) ω) - gf (X ω)‖ ^ 2 ∂μ
      = ∫ q, φ q ∂(μ.map (fun ω ↦ (X ω, ξ (k + 1) ω))) :=
        (integral_map (hX.prodMk (hξ (k + 1))).aemeasurable hφ_sm.aestronglyMeasurable).symm
    _ = ∫ u, (∫ z', φ (u, z') ∂D) ∂ν := by
        rw [hprod, integral_prod φ ((integrable_prod_iff hφ_sm.aestronglyMeasurable).2
          ⟨hpt.mono fun _ h ↦ h.1, h_int_norm⟩)]
    _ ≤ 4 * (B + L * γ * T) ^ (2 - p) * σ ^ p := by
        simpa using integral_mono_ae (by simpa only [funext heq_pt] using h_int_norm)
          (integrable_const _) (hpt.mono fun _ h ↦ h.2)

end Lemma0

/-! ### Conditional clipping variance and bias (`\label{lemma-c}` for `alg1-c` and `alg2-c`) -/

section LemmaCConditional

private lemma lemmaC_cond_variance_and_bias_core {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ]
    {D : Measure Ξ} [IsProbabilityMeasure D] {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E}
    (stepM : E → E → E → Ξ → E) (w0 : E) (z : ℕ → Ξ) {σ p L γ h : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hg : IsGlobalSmoothObjective f gf gF D L)
    (hγ : 0 ≤ γ) (_ht1 : 1 ≤ t) (htT : t ≤ T) (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h) :
    (∫ z', ‖clip h (gF (normalizedMomentumW stepM γ w0 z t) z') -
        ∫ z'', clip h (gF (normalizedMomentumW stepM γ w0 z t) z'') ∂D‖ ^ 2 ∂D ≤
      10 * h ^ (2 - p) * σ ^ p) ∧
    ‖(∫ z', clip h (gF (normalizedMomentumW stepM γ w0 z t) z') ∂D) -
        gf (normalizedMomentumW stepM γ w0 z t)‖ ≤
      2 * σ ^ p * h ^ (-(p - 1)) := by
  set w := normalizedMomentumW stepM γ w0 z t
  have hgf_w : ‖gf w‖ ≤ ‖gf w0‖ + L * γ * T := by
    have h2 := norm_add_le (gf w0) (gf w - gf w0); rw [add_sub_cancel] at h2
    have := (norm_normalizedMomentumW_sub_init_le stepM hγ w0 z t).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 htT) hγ)
    nlinarith [hg.hasLipschitzGrad.lipschitz w w0, hg.L_pos]
  have hcen : 2 * ‖gf w‖ ≤ h := by linarith
  have hh_nn : 0 ≤ h := (mul_nonneg zero_le_two (norm_nonneg _)).trans hcen
  by_cases hh_pos : 0 < h
  · simpa only [clip_def] using And.intro
      (Optimization.integral_norm_projClosedBall_sub_expectation_sq_le_ten_mul
        (hg.integrable_gF w).aestronglyMeasurable hht.one_lt_p.le hht.p_le_two hh_pos hcen
        (hht.integrable_moment w) hht.sigma_pos.le (hht.moment_bound w))
      (Optimization.norm_integral_projClosedBall_sub_le_two_mul
        (hg.integrable_gF w) hht.one_lt_p.le hht.p_le_two hh_pos (hg.unbiased w) hcen
        (hht.integrable_moment w) hht.sigma_pos.le (hht.moment_bound w))
  · obtain rfl : h = 0 := le_antisymm (not_lt.1 hh_pos) hh_nn
    have hgf0 : gf w = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    have hclip0 : ∀ z' : Ξ, clip 0 (gF w z') = 0 := fun z' ↦ by
      rw [clip_def, TauCeti.projClosedBall_zero_radius]
    have hσ := hht.sigma_pos; simp_rw [hclip0, hgf0]
    exact ⟨by simp only [integral_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; positivity,
      by simp only [integral_zero, sub_self, norm_zero]; positivity⟩

/-- Conditional clipping variance and bias along NSGDC. -/
theorem lemmaC_cond_variance_and_bias_nsgdc {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ]
    {D : Measure Ξ} [IsProbabilityMeasure D] {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E}
    (w0 : E) (z : ℕ → Ξ) {σ p L γ θ h : ℝ} {T t : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hg : IsGlobalSmoothObjective f gf gF D L) (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h) :
    (∫ z', ‖clip h (gF (nsgdcW gF γ θ h w0 z t) z') -
        ∫ z'', clip h (gF (nsgdcW gF γ θ h w0 z t) z'') ∂D‖ ^ 2 ∂D ≤
      10 * h ^ (2 - p) * σ ^ p) ∧
    ‖(∫ z', clip h (gF (nsgdcW gF γ θ h w0 z t) z') ∂D) - gf (nsgdcW gF γ θ h w0 z t)‖ ≤
      2 * σ ^ p * h ^ (-(p - 1)) := by
  simp_rw [nsgdcW_eq]
  exact lemmaC_cond_variance_and_bias_core (nsgdcStepM gF θ h) w0 z hht hg hγ ht1 htT hh

/-- Conditional clipping variance and bias along NSGDC-VR. -/
theorem lemmaC_cond_variance_and_bias_nsgdcvr {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [mΞ : MeasurableSpace Ξ]
    {D : Measure Ξ} [IsProbabilityMeasure D] {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E}
    (w0 : E) (z : ℕ → Ξ) {σ p L γ θ h : ℝ} {T t : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hg : IsGlobalSmoothObjective f gf gF D L) (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h) :
    (∫ z', ‖clip h (gF (nsgdcvrW gF γ θ h w0 z t) z') -
        ∫ z'', clip h (gF (nsgdcvrW gF γ θ h w0 z t) z'') ∂D‖ ^ 2 ∂D ≤
      10 * h ^ (2 - p) * σ ^ p) ∧
    ‖(∫ z', clip h (gF (nsgdcvrW gF γ θ h w0 z t) z') ∂D) - gf (nsgdcvrW gF γ θ h w0 z t)‖ ≤
      2 * σ ^ p * h ^ (-(p - 1)) := by
  simp_rw [nsgdcvrW_eq]
  exact lemmaC_cond_variance_and_bias_core (nsgdcvrStepM gF θ h) w0 z hht hg hγ ht1 htT hh

private lemma lemmaC_condExp_bias_core {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [mΞ : MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {D : Measure Ξ} [IsProbabilityMeasure D]
    {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E} (stepM : E → E → E → Ξ → E)
    (hstep : Measurable (fun p : E × E × E × Ξ ↦ stepM p.1 p.2.1 p.2.2.1 p.2.2.2)) (w0 : E)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) {σ p L γ h : ℝ}
    {T t : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p) (hg : IsGlobalSmoothObjective f gf gF D L)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h)
    (hmap : μ.map (ξ t) = D) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω' ↦ clip h (gF (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω') t) (ξ t ω')) |
          dataFiltration ξ hξ (t - 1)] ω -
        gf (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) t)‖ ≤
      2 * σ ^ p * h ^ (-(p - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht1)
  have := hg.L_pos
  have hh_nn : 0 ≤ h := by linarith [show 0 ≤ ‖gf w0‖ + L * γ * T by positivity]
  have hm : dataFiltration ξ hξ k ≤ mΩ := (dataFiltration ξ hξ).le k
  have hX_filt := measurable_normalizedMomentumW_succ hstep γ w0 hξ k
  have hcont : Continuous (clip h : E → E) :=
    (funext (clip_def (E := E) h)).symm ▸ TauCeti.continuous_projClosedBall (0 : E) hh_nn
  have hφ_sm : StronglyMeasurable (fun q : E × Ξ ↦ clip h (gF q.1 q.2)) :=
    hcont.comp_stronglyMeasurable hg.stronglyMeasurable_gF
  have hint : Integrable (fun ω ↦
      clip h (gF (normalizedMomentumW stepM γ w0 (fun s ↦ ξ s ω) (k + 1)) (ξ (k + 1) ω))) μ :=
    Integrable.of_bound
      (hφ_sm.comp_measurable ((hX_filt.mono hm le_rfl).prodMk (hξ (k + 1)))).aestronglyMeasurable
      h (Filter.Eventually.of_forall fun ω ↦ norm_clip_le hh_nn _)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hX_filt (hξ (k + 1)) (indep_succ_dataFiltration hξ hindep k) hφ_sm hint
  rw [hmap] at hce; simp only [Nat.succ_sub_one]
  filter_upwards [hce] with ω hω
  rw [hω]
  exact (lemmaC_cond_variance_and_bias_core stepM w0 (fun s ↦ ξ s ω) hht hg hγ ht1 htT hh).2

/-- Conditional-expectation clipping bias for NSGDC. -/
theorem lemmaC_condExp_bias_nsgdc {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [mΞ : MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {D : Measure Ξ} [IsProbabilityMeasure D]
    {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E} (w0 : E) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) {σ p L γ θ h : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hg : IsGlobalSmoothObjective f gf gF D L)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h)
    (hmap : μ.map (ξ t) = D) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω' ↦ clip h (gF (nsgdcW gF γ θ h w0 (fun s ↦ ξ s ω') t) (ξ t ω')) |
          dataFiltration ξ hξ (t - 1)] ω -
        gf (nsgdcW gF γ θ h w0 (fun s ↦ ξ s ω) t)‖ ≤ 2 * σ ^ p * h ^ (-(p - 1)) := by
  simp_rw [nsgdcW_eq]; exact lemmaC_condExp_bias_core (nsgdcStepM gF θ h)
    (measurable_nsgdcStepM hg.stronglyMeasurable_gF θ h) w0 hξ hindep hht hg hγ ht1 htT hh hmap

/-- Conditional-expectation clipping bias for NSGDC-VR. -/
theorem lemmaC_condExp_bias_nsgdcvr {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [mΞ : MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {D : Measure Ξ} [IsProbabilityMeasure D]
    {f : E → ℝ} {gf : E → E} {gF : E → Ξ → E} (w0 : E) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) {σ p L γ θ h : ℝ} {T t : ℕ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hg : IsGlobalSmoothObjective f gf gF D L)
    (hγ : 0 ≤ γ) (ht1 : 1 ≤ t) (htT : t ≤ T) (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h)
    (hmap : μ.map (ξ t) = D) :
    ∀ᵐ ω ∂μ,
      ‖μ[fun ω' ↦ clip h (gF (nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω') t) (ξ t ω')) |
          dataFiltration ξ hξ (t - 1)] ω -
        gf (nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t)‖ ≤ 2 * σ ^ p * h ^ (-(p - 1)) := by
  simp_rw [nsgdcvrW_eq]; exact lemmaC_condExp_bias_core (nsgdcvrStepM gF θ h)
    (measurable_nsgdcvrStepM hg.stronglyMeasurable_gF θ h) w0 hξ hindep hht hg hγ ht1 htT hh hmap

end LemmaCConditional

/-! ### Refutations of the false parts of `\label{lemma-c}` -/

section LemmaCRefutations

private def symBernoulli : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_symBernoulli : IsProbabilityMeasure symBernoulli :=
  ⟨by dsimp only [symBernoulli]; simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_const_symBernoulli (c : ℝ) : ∫ _ : Bool, c ∂symBernoulli = c := by
  have := isProbabilityMeasure_symBernoulli
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_symBernoulli (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂symBernoulli = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  dsimp only [symBernoulli]; rw [integral_add_measure
    ((integrable_dirac (a := true) (by simp)).smul_measure (by simp))
    ((integrable_dirac (a := false) (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp

private def quadF (σ w : ℝ) (z : Bool) : ℝ := ‖w‖ ^ 2 / 2 + (if z then σ else -σ) * w
private def quadGF (σ w : ℝ) (z : Bool) : ℝ := w + (if z then σ else -σ)

private lemma quadModel_standing_assumptions (σ w0 : ℝ) (hσ : 0 < σ) :
    let _ : IsProbabilityMeasure symBernoulli := isProbabilityMeasure_symBernoulli
    IsHeavyTailedNoise (quadGF σ) id symBernoulli σ 2 ∧
      IsGlobalSmoothObjective (fun w : ℝ ↦ ‖w‖ ^ 2 / 2) id (quadGF σ) symBernoulli 1 ∧
      IsIndivSmoothObjective (quadF σ) (quadGF σ) (fun w : ℝ ↦ ‖w‖ ^ 2 / 2) id
        symBernoulli w0 1 (‖w0‖ + σ) ∧
      IsSecondOrderSmoothObjective (fun w : ℝ ↦ ‖w‖ ^ 2 / 2) 1 := by
  have : IsProbabilityMeasure symBernoulli := isProbabilityMeasure_symBernoulli
  have hr_exp : ∫ z : Bool, (if z then σ else -σ) ∂symBernoulli = 0 := by
    rw [integral_symBernoulli]; simp
  have hindiv : IsIndivSmoothObjective (quadF σ) (quadGF σ) (fun w : ℝ ↦ ‖w‖ ^ 2 / 2) id
      symBernoulli w0 1 (‖w0‖ + σ) :=
    { L_pos := zero_lt_one, B_pos := by positivity
      hasLipschitzGrad_indiv := fun z ↦ ⟨zero_le_one, fun x ↦
        ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).add
          ((hasFDerivAt_id x).const_mul (if z then σ else -σ))).congr_fderiv
          (by ext; cases z <;> simp [quadGF]), fun x y ↦ by simp [quadGF]⟩
      measurable_F := fun _ ↦ .of_discrete, measurable_gF := fun _ ↦ .of_discrete
      integrable_F := fun _ ↦ .of_finite, integrable_gF := fun _ ↦ .of_finite
      expectation_F := fun w ↦ by
        simp only [quadF, integral_add (integrable_const _) Integrable.of_finite,
          integral_const_symBernoulli, integral_mul_const, hr_exp, zero_mul, add_zero]
      expectation_gF := fun w ↦ by
        simp only [quadGF, integral_add (integrable_const _) Integrable.of_finite,
          integral_const_symBernoulli, hr_exp, add_zero, id_eq]
      bddBelow_indiv := fun z ↦ ⟨-((if z then σ else -σ) ^ 2 / 2), by
        rintro _ ⟨w, rfl⟩; dsimp only [quadF]; rw [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (w + (if z then σ else -σ))]⟩
      bddBelow_f := ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩
      ae_bound_init := Filter.Eventually.of_forall fun z ↦ (norm_add_le w0 _).trans_eq <| by
        cases z <;> simp [Real.norm_eq_abs, abs_of_pos hσ] }
  have hht : IsHeavyTailedNoise (quadGF σ) id symBernoulli σ 2 :=
    ⟨hσ, one_lt_two, le_rfl, fun _ ↦ .of_finite, fun w ↦ by
      rw [show (fun z : Bool ↦ ‖quadGF σ w z - id w‖ ^ (2 : ℝ)) = fun _ ↦ σ ^ (2 : ℝ) from by
          ext z; cases z <;> simp [quadGF, Real.norm_eq_abs, abs_of_pos hσ],
        integral_const_symBernoulli]⟩
  exact ⟨hht, hindiv.toIsGlobalSmoothObjective, hindiv,
    ⟨zero_lt_one, PaperLib.Optimization.hasLipschitzHessian_half_norm_sq.mono zero_le_one⟩⟩

private lemma normalizedDir_real_of_pos {x : ℝ} (hx : 0 < x) :
    Optimization.normalizedDir x = 1 := by
  rw [Optimization.normalizedDir_def, Real.norm_of_nonneg hx.le, smul_eq_mul,
    inv_mul_cancel₀ hx.ne']

private lemma clip_real_of_abs_le {h x : ℝ} (hx : |x| ≤ h) : clip h x = x :=
  clip_def h x ▸ TauCeti.projClosedBall_of_norm_sub_le (by simpa [Real.norm_eq_abs] using hx)

private lemma clip_real_of_lt_neg {h x : ℝ} (hh : 0 < h) (hx : x < -h) : clip h x = -h := by
  have hx_neg : x < 0 := hx.trans (neg_lt_zero.2 hh)
  have hnorm : h < ‖x - 0‖ := by rw [sub_zero, Real.norm_of_nonpos hx_neg.le]; linarith
  rw [clip_def, TauCeti.projClosedBall_of_lt_norm_sub hnorm, zero_add, sub_zero,
    Real.norm_of_nonpos hx_neg.le, smul_eq_mul]; field_simp [hx_neg.ne]

/-- Refutation of `\label{lemma-c}` for A-NSGDC: under all standing
assumptions, `0 < θ < 1`, `ζ = θ / (1 - θ)`, and `h = 2 * (‖gf w0‖ + L * γ * T)`, extrapolation
pushes `v^2` outside `[-h/2, h/2]` so `clip h (gF (v^2) z')` clips at `-h` and violates both
possible bias bounds (`‖𝔼[clip h (g^2)] - gf (w^2)‖` and `‖𝔼[clip h (g^2)] - gf (v^2)‖`). -/
theorem exists_lemmaC_ansgdc_bias_counterexample :
    ∃ (Ξ : Type) (mΞ : MeasurableSpace Ξ) (D : @Measure Ξ mΞ) (_ : @IsProbabilityMeasure Ξ mΞ D)
      (F : ℝ → Ξ → ℝ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ) (w0 σ p L B H γ θ ζ h : ℝ)
      (T t : ℕ), IsHeavyTailedNoise (mΞ := mΞ) gF gf D σ p ∧
      IsGlobalSmoothObjective (mΞ := mΞ) f gf gF D L ∧
      IsIndivSmoothObjective (mΞ := mΞ) F gF f gf D w0 L B ∧ IsSecondOrderSmoothObjective f H ∧
      0 < γ ∧ 0 < θ ∧ θ < 1 ∧ ζ = θ / (1 - θ) ∧ 1 ≤ t ∧ t ≤ T ∧ 2 * (‖gf w0‖ + L * γ * T) ≤ h ∧
      ∀ z : ℕ → Ξ,
        ¬ (‖(∫ z', clip h (gF (ansgdcV gF γ θ h ζ w0 z t) z') ∂D) -
            gf (ansgdcW gF γ θ h ζ w0 z t)‖ ≤ 2 * σ ^ p * h ^ (-(p - 1))) ∧
        ¬ (‖(∫ z', clip h (gF (ansgdcV gF γ θ h ζ w0 z t) z') ∂D) -
            gf (ansgdcV gF γ θ h ζ w0 z t)‖ ≤ 2 * σ ^ p * h ^ (-(p - 1))) := by
  have : IsProbabilityMeasure symBernoulli := isProbabilityMeasure_symBernoulli
  let σ : ℝ := 1 / 100
  obtain ⟨hht, hg, hind, h2nd⟩ := quadModel_standing_assumptions σ 1 (by norm_num [σ])
  refine ⟨Bool, inferInstance, symBernoulli, this, quadF σ, quadGF σ,
    fun w : ℝ ↦ ‖w‖ ^ 2 / 2, id, 1, σ, 2, 1, ‖(1 : ℝ)‖ + σ, 1, 1, 9 / 10, 9, 6, 2, 2,
    hht, hg, hind, h2nd, by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by omega, by norm_num, fun z ↦ ?_⟩
  have hm1_pos : 0 < ansgdcM (quadGF σ) 1 (9 / 10) 6 9 1 z 1 := by
    rw [ansgdcM_succ, ansgdcM_zero, ansgdcV_succ, ansgdcW_one, ansgdcW_zero, sub_self]
    simp only [zero_add, smul_eq_mul]
    rw [clip_real_of_abs_le (by cases z 1 <;> norm_num [quadGF, σ])]
    cases z 1 <;> norm_num [quadGF, σ]
  have hw2 : ansgdcW (quadGF σ) 1 (9 / 10) 6 9 1 z 2 = 0 := by
    rw [ansgdcW_add_two, ansgdcW_one, normalizedDir_real_of_pos hm1_pos]; norm_num
  have hv2 : ansgdcV (quadGF σ) 1 (9 / 10) 6 9 1 z 2 = -9 := by
    rw [ansgdcV_succ, hw2, ansgdcW_one]; norm_num
  have hint2 : ∫ z' : Bool, clip 6 (quadGF σ (ansgdcV (quadGF σ) 1 (9 / 10) 6 9 1 z 2) z')
      ∂symBernoulli = -6 := by
    rw [hv2]; have hclip2 : ∀ z' : Bool, clip 6 (quadGF σ (-9) z') = -6 := fun z' ↦
      clip_real_of_lt_neg (by norm_num) (by cases z' <;> norm_num [quadGF, σ])
    simp_rw [hclip2]; exact integral_const_symBernoulli (-6)
  rw [hint2, hw2, hv2]; constructor <;> · norm_num [σ]

private lemma integral_coord_symBernoulli (g : Bool → ℝ) (i : ℕ) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ symBernoulli)
    Integrable (fun ω : ℕ → Bool ↦ g (ω i)) μ ∧
      ∫ ω : ℕ → Bool, g (ω i) ∂μ = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have : IsProbabilityMeasure symBernoulli := isProbabilityMeasure_symBernoulli
  refine ⟨Integrable.of_bound
    (Measurable.of_discrete.comp (measurable_pi_apply i)).aestronglyMeasurable
    (max |g true| |g false|)
    (Filter.Eventually.of_forall fun ω ↦ by cases ω i <;> simp [Real.norm_eq_abs]), ?_⟩
  rw [(integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable).symm,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ symBernoulli) i]; exact integral_symBernoulli g

/-- Refutation of unconditional `\label{lemma-c}` variance: under all standing assumptions on
an i.i.d. Bernoulli data stream, `nsgdcW` and `nsgdcvrW`
with `θ = 0`, `γ = 10`, `T = 2`, `h = 40`, and `t = 2` satisfy `2 * (‖gf w0‖ + L * γ * T) ≤ h`
while unconditional variance exceeds `10 * h ^ (2 - p) * σ ^ p` by over `980×`. -/
theorem exists_lemmaC_unconditional_variance_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Ξ : Type) (mΞ : MeasurableSpace Ξ) (D : @Measure Ξ mΞ) (_ : @IsProbabilityMeasure Ξ mΞ D)
      (ξ : ℕ → Ω → Ξ) (F : ℝ → Ξ → ℝ) (gF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gf : ℝ → ℝ)
      (w0 σ p L B H γ θ h : ℝ) (T t : ℕ), (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧
      (∀ i, μ.map (ξ i) = D) ∧ IsHeavyTailedNoise (mΞ := mΞ) gF gf D σ p ∧
      IsGlobalSmoothObjective (mΞ := mΞ) f gf gF D L ∧
      IsIndivSmoothObjective (mΞ := mΞ) F gF f gf D w0 L B ∧ IsSecondOrderSmoothObjective f H ∧
      0 < γ ∧ 0 ≤ θ ∧ θ < 1 ∧ 1 ≤ t ∧ t ≤ T ∧ 2 * (‖gf w0‖ + L * γ * T) ≤ h ∧
      ¬ (∫ ω, ‖clip h (gF (nsgdcW gF γ θ h w0 (fun s ↦ ξ s ω) t) (ξ t ω)) -
          ∫ ω', clip h (gF (nsgdcW gF γ θ h w0 (fun s ↦ ξ s ω') t) (ξ t ω')) ∂μ‖ ^ 2 ∂μ ≤
        10 * h ^ (2 - p) * σ ^ p) ∧
      ¬ (∫ ω, ‖clip h (gF (nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t) (ξ t ω)) -
          ∫ ω', clip h (gF (nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω') t) (ξ t ω')) ∂μ‖ ^ 2 ∂μ ≤
        10 * h ^ (2 - p) * σ ^ p) := by
  have : IsProbabilityMeasure symBernoulli := isProbabilityMeasure_symBernoulli
  let μ := Measure.infinitePi (fun _ : ℕ ↦ symBernoulli)
  let ξ : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  have hξ : ∀ i, Measurable (ξ i) := measurable_pi_apply
  let σ : ℝ := 1 / 10
  obtain ⟨hht, hg, hind, h2nd⟩ := quadModel_standing_assumptions σ 0 (by norm_num [σ])
  let g1 : Bool → ℝ := fun b ↦ if b then -10 else 10
  let g2 : Bool → ℝ := fun b ↦ if b then σ else -σ
  let W : (ℕ → Bool) → ℝ := fun ω ↦ nsgdcW (quadGF σ) 10 0 40 0 (fun s ↦ ξ s ω) 2
  have hclip_eq : ∀ ω : ℕ → Bool, clip 40 (quadGF σ (W ω) (ξ 2 ω)) = g1 (ω 1) + g2 (ω 2) := by
    intro ω
    have hdir1 : Optimization.normalizedDir (nsgdcM (quadGF σ) 10 0 40 0 (fun s ↦ ξ s ω) 1) =
        if ω 1 then (1 : ℝ) else -1 := by
      rw [nsgdcM_succ, nsgdcM_zero, nsgdcW_one,
        clip_real_of_abs_le (by cases h1 : ω 1 <;> norm_num [quadGF, σ, ξ, h1])]
      rw [Optimization.normalizedDir_def]; cases h1 : ω 1 <;> norm_num [quadGF, ξ, h1, σ]
    dsimp only [W]; rw [nsgdcW_add_two, nsgdcW_one, hdir1, show (0 : ℝ) - (10 : ℝ) •
      (if ω 1 then (1 : ℝ) else -1) = g1 (ω 1) from by cases ω 1 <;> norm_num [g1]]
    exact clip_real_of_abs_le
      (by cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num [quadGF, σ, ξ, g1, g2, h1, h2])
  have hmean : ∫ ω', clip 40 (quadGF σ (W ω') (ξ 2 ω')) ∂μ = 0 := by
    have hc1 := integral_coord_symBernoulli g1 1
    have hc2 := integral_coord_symBernoulli g2 2
    simp_rw [hclip_eq]; rw [integral_add hc1.1 hc2.1, hc1.2, hc2.2]; norm_num [σ, g1, g2]
  have hvar_lb : (9801 / 100 : ℝ) ≤ ∫ ω, ‖clip 40 (quadGF σ (W ω) (ξ 2 ω)) -
      ∫ ω', clip 40 (quadGF σ (W ω') (ξ 2 ω')) ∂μ‖ ^ 2 ∂μ := by
    rw [hmean]; simp_rw [hclip_eq, sub_zero, Real.norm_eq_abs, sq_abs]
    have hsq_int : Integrable (fun ω : ℕ → Bool ↦ (g1 (ω 1) + g2 (ω 2)) ^ 2) μ :=
      Integrable.of_bound ((((Measurable.of_discrete (f := g1)).comp (hξ 1)).add
          ((Measurable.of_discrete (f := g2)).comp (hξ 2))).pow_const 2).aestronglyMeasurable
        ((101 / 10 : ℝ) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num [σ, Real.norm_eq_abs, g1, g2, h1, h2])
    simpa using integral_mono (integrable_const (9801 / 100 : ℝ)) hsq_int fun ω ↦ by
      cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num [σ, g1, g2, h1, h2]
  have htraj : ∀ ω : ℕ → Bool, W ω = nsgdcvrW (quadGF σ) 10 0 40 0 (fun s ↦ ξ s ω) 2 :=
    fun ω ↦ by dsimp only [W]; rw [nsgdcW_eq, nsgdcvrW_eq, show nsgdcStepM (quadGF σ) 0 40 =
      nsgdcvrStepM (quadGF σ) 0 40 from by funext _ _ _ _; simp [nsgdcStepM_def, nsgdcvrStepM_def]]
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, Bool, inferInstance, symBernoulli, this,
    ξ, quadF σ, quadGF σ, fun w : ℝ ↦ ‖w‖ ^ 2 / 2, id, 0, σ, 2, 1, ‖(0 : ℝ)‖ + σ, 1, 10, 0,
    40, 2, 2, hξ, ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id),
    fun i ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ symBernoulli) i, hht, hg, hind, h2nd,
    by norm_num, le_rfl, by norm_num, by omega, by omega, by norm_num,
    fun hle ↦ absurd (hvar_lb.trans hle) (by norm_num [σ]), ?_⟩
  simp_rw [← htraj]; exact fun hle ↦ absurd (hvar_lb.trans hle) (by norm_num [σ])

end LemmaCRefutations

end Papers.arxiv_2410_16561

end
