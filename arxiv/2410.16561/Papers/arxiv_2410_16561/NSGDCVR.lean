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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2410_16561.Lemmas
import PaperLib.Optimization.FirstOrder.GradientClippingExt
import PaperLib.Probability.Martingale.HilbertMomentBound
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import TauCeti.Probability.Independence.CondExp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Positivity

/-!
# Convergence Rate of NSGDC-VR (`arXiv:2410.16561v1`, Theorem 4)

This module formalizes Theorem 4 for Normalized Stochastic Gradient Descent
with Clipping and Variance Reduction (`nsgdcvrW` / `nsgdcvrM`) under
individual gradient Lipschitz smoothness and heavy-tailed noise,
using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `theorem_th2_c_nsgdcvr`: Theorem 4 of `arXiv:2410.16561v1`.

## Source correspondence

* `\label{th2-c}` and Appendix E in `heavy-tailednoise2.tex`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2410_16561

section RealAndMomentHelpers

private lemma one_div_rpow {x y : ℝ} (hx : 0 ≤ x) : 1 / x ^ y = x ^ (-y) := by
  rw [one_div, Real.rpow_neg hx]

private lemma integral_rpow_le {V : Type*} [MeasurableSpace V] {ρ : Measure V}
    [IsProbabilityMeasure ρ] {X : V → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : ∀ v, 0 ≤ X v)
    (hX1 : Integrable X ρ) (hXp : Integrable (fun v ↦ X v ^ p) ρ) :
    (∫ v, X v ∂ρ) ^ p ≤ ∫ v, X v ^ p ∂ρ :=
  (convexOn_rpow hp).map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    isClosed_Ici (ae_of_all _ hX) hX1 hXp

private lemma integral_le_integral_rpow_one_div {V : Type*} [MeasurableSpace V] {ρ : Measure V}
    [IsProbabilityMeasure ρ] {X : V → ℝ} {p : ℝ} (hp : 1 ≤ p) (hX : ∀ v, 0 ≤ X v)
    (hX1 : Integrable X ρ) (hXp : Integrable (fun v ↦ X v ^ p) ρ) :
    ∫ v, X v ∂ρ ≤ (∫ v, X v ^ p ∂ρ) ^ (1 / p) := by
  have hi : 0 ≤ ∫ v, X v ∂ρ := integral_nonneg hX
  have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hi p) (integral_rpow_le hp hX hX1 hXp)
    (z := 1 / p) (by positivity)
  rwa [← Real.rpow_mul hi, mul_one_div_cancel (by linarith), Real.rpow_one] at hrp

private lemma sum_geom_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, show -(r ^ n - 1) = 1 - r ^ n by ring,
    show -(r - 1) = 1 - r by ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 n)) (sub_pos.mpr hr1).le

private lemma sum_geom_reflect_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, r ^ (t - 1 - j) ≤ 1 / (1 - r) := by
  cases t with
  | zero => simpa using div_nonneg zero_le_one (sub_pos.mpr hr1).le
  | succ m =>
    have h := Finset.sum_range_reflect (fun k ↦ r ^ k) (m + 1)
    simp only [Nat.succ_sub_one] at h ⊢; exact h.symm ▸ sum_geom_range_le hr0 hr1 (m + 1)

private lemma sum_geom_rpow_reflect_le {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hp : 1 ≤ p)
    (t : ℕ) : ∑ j ∈ Finset.range t, |θ ^ (t - 1 - j)| ^ p ≤ 1 / (1 - θ) := by
  have hθp : θ ^ p ≤ θ := by
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · rw [Real.zero_rpow (by linarith)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hθ1.le hp
  have heq : ∀ j : ℕ, |θ ^ (t - 1 - j)| ^ p = (θ ^ p) ^ (t - 1 - j) := fun j ↦ by
    rw [abs_of_nonneg (pow_nonneg hθ0 _), ← Real.rpow_natCast, ← Real.rpow_mul hθ0,
      mul_comm, Real.rpow_mul hθ0, Real.rpow_natCast]
  simp_rw [heq]
  exact (sum_geom_reflect_le (Real.rpow_nonneg hθ0 p) (hθp.trans_lt hθ1) t).trans
    (one_div_le_one_div_of_le (sub_pos.mpr hθ1) (by linarith))

private lemma sum_geom_sq_shift_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, (θ ^ (t - j)) ^ 2 ≤ 1 / (1 - θ) := by
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (sum_geom_reflect_le hθ0 hθ1 t)
  have hj_lt : j < t := Finset.mem_range.mp hj
  rw [sq]
  refine (mul_le_of_le_one_right (pow_nonneg hθ0 _) (pow_le_one₀ hθ0 hθ1.le)).trans ?_
  rw [show t - j = (t - 1 - j) + 1 by omega, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hθ0 _) hθ1.le

end RealAndMomentHelpers

section ClippingAndDecomposition

section AlgebraicDecomp

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def clipExp [MeasurableSpace Ξ] (gF : E → Ξ → E) (D : Measure Ξ) (h : ℝ) (u : E) : E :=
  ∫ z, clip h (gF u z) ∂D

private def nsgdcvrError (gF : E → Ξ → E) (gf : E → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ)
    (t : ℕ) : E := nsgdcvrM gF γ θ h w0 z t - gf (nsgdcvrW gF γ θ h w0 z t)

private def nsgdcvrDelta [MeasurableSpace Ξ] (gF : E → Ξ → E) (D : Measure Ξ) (γ θ h : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) : E :=
  clip h (gF (nsgdcvrW gF γ θ h w0 z (k + 1)) (z (k + 1))) -
    clipExp gF D h (nsgdcvrW gF γ θ h w0 z (k + 1))

private def nsgdcvrBias [MeasurableSpace Ξ] (gF : E → Ξ → E) (gf : E → E) (D : Measure Ξ)
    (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) : E :=
  clipExp gF D h (nsgdcvrW gF γ θ h w0 z (k + 1)) - gf (nsgdcvrW gF γ θ h w0 z (k + 1))

private def nsgdcvrSHat (gF : E → Ξ → E) (gf : E → E) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ)
    (k : ℕ) : E :=
  gf (nsgdcvrW gF γ θ h w0 z k) - gf (nsgdcvrW gF γ θ h w0 z (k + 1)) +
    gF (nsgdcvrW gF γ θ h w0 z (k + 1)) (z (k + 1)) - gF (nsgdcvrW gF γ θ h w0 z k) (z (k + 1))

private lemma nsgdcvrError_succ [MeasurableSpace Ξ] (gF : E → Ξ → E) (gf : E → E) (D : Measure Ξ)
    (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (k : ℕ) :
    nsgdcvrError gF gf γ θ h w0 z (k + 1) =
      θ • nsgdcvrError gF gf γ θ h w0 z k + θ • nsgdcvrSHat gF gf γ θ h w0 z k +
        (1 - θ) • nsgdcvrDelta gF D γ θ h w0 z k + (1 - θ) • nsgdcvrBias gF gf D γ θ h w0 z k := by
  simp only [nsgdcvrError, nsgdcvrSHat, nsgdcvrDelta, nsgdcvrBias, nsgdcvrM_succ,
    smul_sub, smul_add, sub_smul, one_smul]; abel

private lemma nsgdcvrError_eq_sum [MeasurableSpace Ξ] (gF : E → Ξ → E) (gf : E → E)
    (D : Measure Ξ) (γ θ h : ℝ) (w0 : E) (z : ℕ → Ξ) (t : ℕ) :
    nsgdcvrError gF gf γ θ h w0 z t =
      θ ^ t • nsgdcvrError gF gf γ θ h w0 z 0 +
        ∑ j ∈ Finset.range t, θ ^ (t - j) • nsgdcvrSHat gF gf γ θ h w0 z j +
        (1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • nsgdcvrDelta gF D γ θ h w0 z j +
        (1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • nsgdcvrBias gF gf D γ θ h w0 z j := by
  have hshift : ∀ (d : ℕ) (u : ℕ → E) (k : ℕ),
      θ • (∑ j ∈ Finset.range k, θ ^ (k + d - 1 - j) • u j) + θ ^ d • u k =
        ∑ j ∈ Finset.range (k + 1), θ ^ (k + 1 + d - 1 - j) • u j := fun d u k ↦ by
    rw [Finset.sum_range_succ, Finset.smul_sum, show k + 1 + d - 1 - k = d by omega]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj
      rw [smul_smul, show k + 1 + d - 1 - j = (k + d - 1 - j) + 1 by omega, pow_succ'])
  induction t with
  | zero => simp
  | succ t ih =>
    rw [nsgdcvrError_succ gF gf D γ θ h w0 z t, ih]
    have h0 : θ • (θ ^ t • nsgdcvrError gF gf γ θ h w0 z 0) =
        θ ^ (t + 1) • nsgdcvrError gF gf γ θ h w0 z 0 := by rw [smul_smul, pow_succ']
    have hs := hshift 1 (nsgdcvrSHat gF gf γ θ h w0 z) t
    simp only [pow_one, Nat.add_sub_cancel] at hs
    have hδ := congrArg ((1 - θ) • ·) (hshift 0 (nsgdcvrDelta gF D γ θ h w0 z) t)
    have hc := congrArg ((1 - θ) • ·) (hshift 0 (nsgdcvrBias gF gf D γ θ h w0 z) t)
    simp only [add_zero, pow_zero, one_smul, smul_add, smul_comm (1 - θ) θ] at hδ hc
    simp only [smul_add]; rw [← h0, ← hs, ← hδ, ← hc]; abel

end AlgebraicDecomp

section SpaceContext

variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ}
  [IsProbabilityMeasure D]

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
private lemma integrable_clip_gF {gF : E → Ξ → E} (hmeas : ∀ w : E, Measurable (fun z ↦ gF w z))
    {h : ℝ} (hh : 0 ≤ h) (w : E) : Integrable (fun z ↦ clip h (gF w z)) D :=
  Integrable.of_bound ((measurable_clip h).comp (hmeas w)).aestronglyMeasurable h
    (ae_of_all _ fun _ ↦ norm_clip_le hh _)

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
private lemma norm_clipExp_le {gF : E → Ξ → E}
    (hmeas : ∀ w : E, Measurable (fun z ↦ gF w z)) {h : ℝ} (hh : 0 ≤ h) (w : E) :
    ‖clipExp gF D h w‖ ≤ h :=
  (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_clip_gF hmeas hh w).norm
    (integrable_const h) fun _ ↦ norm_clip_le hh _).trans (by simp))

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
private lemma continuous_clipExp {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {L B h : ℝ} (hind : IsIndivSmoothObjective F gF f gf D w0 L B) (hh : 0 ≤ h) :
    Continuous (clipExp gF D h) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hind.L_pos.le, clipExp, clipExp,
    ← integral_sub (integrable_clip_gF hind.measurable_gF hh u)
      (integrable_clip_gF hind.measurable_gF hh v)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((integrable_clip_gF hind.measurable_gF hh u).sub
      (integrable_clip_gF hind.measurable_gF hh v)).norm
    (integrable_const (L * ‖u - v‖)) fun z ↦ ?_).trans (by simp))
  dsimp only [Pi.sub_apply]; rw [clip_def, clip_def]
  exact (TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : E) hh (gF u z)
    (gF v z)).trans ((hind.hasLipschitzGrad_indiv z).lipschitz u v)

omit [IsProbabilityMeasure μ] in
private lemma clip_centered_rpow_bound {gF : E → Ξ → E} {gf : E → E} {σ p h : ℝ}
    (hht : IsHeavyTailedNoise gF gf D σ p) (hmeas : ∀ w : E, Measurable (fun z ↦ gF w z))
    (hh : 0 ≤ h) (w : E) :
    Integrable (fun z ↦ ‖clip h (gF w z) - clipExp gF D h w‖ ^ p) D ∧
      ∫ z, ‖clip h (gF w z) - clipExp gF D h w‖ ^ p ∂D ≤ (2 * σ) ^ p := by
  have hp1 : 1 ≤ p := hht.one_lt_p.le; have hσ0 : 0 ≤ σ := hht.sigma_pos.le
  let Y : Ξ → E := fun z ↦ clip h (gF w z)
  let m : E := clipExp gF D h w; let v : E := clip h (gf w)
  have hYm : Measurable Y := (measurable_clip h).comp (hmeas w)
  have hYi : Integrable Y D := integrable_clip_gF hmeas hh w
  have hYmi : Integrable (fun z ↦ ‖Y z - m‖ ^ p) D := Integrable.of_bound
    ((hYm.sub measurable_const).norm.pow_const p).aestronglyMeasurable ((2 * h) ^ p)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le (Y z) m).trans
        (by linarith [norm_clip_le hh (gF w z), norm_clipExp_le (D := D) hmeas hh w]))
        (by positivity))
  have hYv_le (z) : ‖Y z - v‖ ≤ ‖gF w z - gf w‖ := by
    simpa only [Y, v, clip_def] using
      TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : E) hh (gF w z) (gf w)
  have hYvi : Integrable (fun z ↦ ‖Y z - v‖ ^ p) D := (hht.integrable_moment w).mono'
    ((hYm.sub measurable_const).norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hYv_le z) (by positivity))
  have hYvm : ∫ z, ‖Y z - v‖ ^ p ∂D ≤ σ ^ p := (integral_mono hYvi (hht.integrable_moment w)
    fun z ↦ Real.rpow_le_rpow (norm_nonneg _) (hYv_le z) (by positivity)).trans
      (hht.moment_bound w)
  have hmvm : ‖m - v‖ ^ p ≤ σ ^ p := by
    have hmv : ‖m - v‖ ≤ ∫ z, ‖Y z - v‖ ∂D := by
      rw [show m - v = ∫ z, (Y z - v) ∂D by
        rw [integral_sub hYi (integrable_const v), integral_const]; simp [m, clipExp, Y]]
      exact norm_integral_le_integral_norm _
    exact (Real.rpow_le_rpow (norm_nonneg _) hmv (by positivity)).trans
      ((integral_rpow_le hp1 (fun _ ↦ norm_nonneg _)
        (hYi.sub (integrable_const v)).norm hYvi).trans hYvm)
  have hr := integral_mono hYmi
    ((hYvi.add (integrable_const (‖m - v‖ ^ p))).const_mul ((2 : ℝ) ^ (p - 1))) fun z ↦ by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Y z) v m; rw [norm_sub_rev v m] at htri
      exact (Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)).trans (by
        simpa [Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr
          (NNReal.rpow_add_le_mul_rpow_add_rpow ‖Y z - v‖.toNNReal ‖m - v‖.toNNReal hp1))
  dsimp only [Pi.add_apply] at hr
  rw [integral_const_mul, integral_add (f := fun z ↦ ‖Y z - v‖ ^ p) hYvi (integrable_const _),
    integral_const, probReal_univ, one_smul] at hr
  refine ⟨hYmi, hr.trans ((mul_le_mul_of_nonneg_left (add_le_add hYvm hmvm)
    (by positivity)).trans_eq ?_)⟩
  rw [← two_mul, ← mul_assoc, ← Real.rpow_add_one two_pos.ne' (p - 1), sub_add_cancel,
    ← Real.mul_rpow zero_le_two hσ0]

private lemma nsgdcvrDelta_martingale_and_rpow {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ}
    {gf : E → E} {w0 : E} {σ p L B γ θ h : ℝ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hind : IsIndivSmoothObjective F gF f gf D w0 L B) (hh : 0 ≤ h) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) :
    let δ : ℕ → Ω → E := fun k ω ↦ nsgdcvrDelta gF D γ θ h w0 (fun s ↦ ξ s ω) k
    IsMartingaleDifference δ (dataFiltration ξ hξ_meas) μ ∧
      ∀ k, Integrable (fun ω ↦ ‖δ k ω‖ ^ p) μ ∧ ∫ ω, ‖δ k ω‖ ^ p ∂μ ≤ (2 * σ) ^ p := by
  intro δ; have hg := hind.toIsGlobalSmoothObjective; let Fil := dataFiltration ξ hξ_meas
  have hstep := measurable_nsgdcvrStepM hg.stronglyMeasurable_gF θ h
  let w : ℕ → Ω → E := fun t ω ↦ nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t
  have hcont_cE := continuous_clipExp hind hh
  have hφ_sm : StronglyMeasurable (fun q : E × Ξ ↦ clip h (gF q.1 q.2)) :=
    ((funext (clip_def (E := E) h)).symm ▸ TauCeti.continuous_projClosedBall (0 : E)
      hh).comp_stronglyMeasurable hg.stronglyMeasurable_gF
  have hw_f : ∀ k, Measurable[Fil k] (w (k + 1)) := fun k ↦ by
    simpa only [w, nsgdcvrW_eq] using measurable_normalizedMomentumW_succ hstep γ w0 hξ_meas k
  have hδ_sm : ∀ k, StronglyMeasurable[Fil (k + 1)] (δ k) := fun k ↦ by
    have hw1 := (hw_f k).mono (Fil.mono (Nat.le_succ k)) le_rfl
    exact (((measurable_clip h).comp hg.stronglyMeasurable_gF.measurable).comp
      (hw1.prodMk (measurable_succ_dataFiltration ξ hξ_meas k))).sub
      (hcont_cE.measurable.comp hw1) |>.stronglyMeasurable
  have hc_int : ∀ k, Integrable (fun ω ↦ clip h (gF (w (k + 1) ω) (ξ (k + 1) ω))) μ := fun k ↦
    Integrable.of_bound (hφ_sm.comp_measurable
      (((hw_f k).mono (Fil.le k) le_rfl).prodMk (hξ_meas (k + 1)))).aestronglyMeasurable
      h (ae_of_all _ fun ω ↦ norm_clip_le hh _)
  have he_int : ∀ k, Integrable (fun ω ↦ clipExp gF D h (w (k + 1) ω)) μ := fun k ↦
    Integrable.of_bound ((hcont_cE.measurable.comp (hw_f k)).mono
      (Fil.le k) le_rfl).stronglyMeasurable.aestronglyMeasurable h
      (ae_of_all _ fun ω ↦ norm_clipExp_le (D := D) hind.measurable_gF hh _)
  refine ⟨isMartingaleDifference_iff.mpr ⟨hδ_sm, fun k ↦ (hc_int k).sub (he_int k), fun k ↦ ?_⟩,
      fun k ↦ ?_⟩
  · have hce1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (Fil.le k)
      (hw_f k) (hξ_meas (k + 1)) (indep_succ_dataFiltration hξ_meas hξ_ind k) hφ_sm (hc_int k)
    rw [hξ_law (k + 1)] at hce1
    filter_upwards [condExp_sub (hc_int k) (he_int k) (Fil k), hce1,
      (condExp_of_stronglyMeasurable (Fil.le k)
        (show StronglyMeasurable[Fil k] (fun ω ↦ clipExp gF D h (w (k + 1) ω))
          from (hcont_cE.measurable.comp (hw_f k)).stronglyMeasurable)
        (he_int k)).eventuallyEq] with ω hsub h1 h2
    change μ[(fun ω ↦ clip h (gF (w (k + 1) ω) (ξ (k + 1) ω))) -
      fun ω ↦ clipExp gF D h (w (k + 1) ω) | Fil k] ω = 0
    simp only [Pi.sub_apply] at hsub h1 h2; rw [hsub, h1, h2]; simp [clipExp]
  · have hX : Measurable (w (k + 1)) := (hw_f k).mono (Fil.le k) le_rfl
    let ψ : E × Ξ → ℝ := fun q ↦ ‖clip h (gF q.1 q.2) - clipExp gF D h q.1‖ ^ p
    have hψ_sm : StronglyMeasurable ψ := ((hφ_sm.sub
      (hcont_cE.measurable.comp measurable_fst).stronglyMeasurable).norm.measurable.pow_const
        p).stronglyMeasurable
    have hψ_bdd : ∀ q : E × Ξ, ‖ψ q‖ ≤ (2 * h) ^ p := fun q ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by
        linarith [norm_clip_le hh (gF q.1 q.2),
          norm_clipExp_le (D := D) hind.measurable_gF hh q.1]))
        (by linarith [hht.one_lt_p])
    refine ⟨Integrable.of_bound
      (hψ_sm.comp_measurable (hX.prodMk (hξ_meas (k + 1)))).aestronglyMeasurable
      ((2 * h) ^ p) (ae_of_all _ fun ω ↦ hψ_bdd (w (k + 1) ω, ξ (k + 1) ω)), ?_⟩
    have hprod : μ.map (fun ω ↦ (w (k + 1) ω, ξ (k + 1) ω)) = (μ.map (w (k + 1))).prod D := by
      simpa only [Measure.restrict_univ, hξ_law (k + 1)] using
        TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (Fil.le k) (hw_f k)
          (hξ_meas (k + 1)) (indep_succ_dataFiltration hξ_meas hξ_ind k) MeasurableSet.univ
    let ν : Measure E := μ.map (w (k + 1))
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hψ_pi : Integrable ψ (ν.prod D) :=
      Integrable.of_bound hψ_sm.aestronglyMeasurable ((2 * h) ^ p) (ae_of_all _ hψ_bdd)
    calc ∫ ω, ‖δ k ω‖ ^ p ∂μ
        = ∫ q, ψ q ∂(μ.map (fun ω ↦ (w (k + 1) ω, ξ (k + 1) ω))) :=
          (integral_map (hX.prodMk (hξ_meas (k + 1))).aemeasurable hψ_sm.aestronglyMeasurable).symm
      _ = ∫ u, (∫ z, ψ (u, z) ∂D) ∂ν := by rw [hprod, integral_prod ψ hψ_pi]
      _ ≤ ∫ _ : E, (2 * σ) ^ p ∂ν := integral_mono hψ_pi.integral_prod_left
            (integrable_const _) fun u ↦ (clip_centered_rpow_bound hht hind.measurable_gF hh u).2
      _ = (2 * σ) ^ p := by simp

private lemma isMartingaleDifference_nsgdcvrSHat {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ}
    {gf : E → E} {w0 : E} {L B γ θ h : ℝ} (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) :
    let sHat : ℕ → Ω → E := fun k ω ↦ nsgdcvrSHat gF gf γ θ h w0 (fun s ↦ ξ s ω) k
    IsMartingaleDifference sHat (dataFiltration ξ hξ_meas) μ ∧
      (∀ k, MemLp (sHat k) 2 μ) ∧ ∀ k ω, ‖sHat k ω‖ ≤ 2 * L * γ := by
  intro sHat; have hg := hind.toIsGlobalSmoothObjective; let Fil := dataFiltration ξ hξ_meas
  have hstep := measurable_nsgdcvrStepM hg.stronglyMeasurable_gF θ h
  let w : ℕ → Ω → E := fun t ω ↦ nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t
  have hw0_f : ∀ k, Measurable[Fil k] (w k) := fun k ↦ by
    simpa only [w, nsgdcvrW_eq] using measurable_normalizedMomentumW hstep γ w0 hξ_meas k
  have hw1_f : ∀ k, Measurable[Fil k] (w (k + 1)) := fun k ↦ by
    simpa only [w, nsgdcvrW_eq] using measurable_normalizedMomentumW_succ hstep γ w0 hξ_meas k
  have hsn : ∀ k ω, ‖w (k + 1) ω - w k ω‖ ≤ γ := fun k ω ↦ by
    simpa only [w, nsgdcvrW_eq] using
      norm_normalizedMomentumW_succ_sub_le (nsgdcvrStepM gF θ h) hγ w0 (fun s ↦ ξ s ω) k
  have hf1_b : ∀ k ω, ‖gf (w k ω) - gf (w (k + 1) ω)‖ ≤ L * γ := fun k ω ↦
    ((hg.hasLipschitzGrad.lipschitz _ _).trans_eq (by rw [norm_sub_rev])).trans
      (mul_le_mul_of_nonneg_left (hsn k ω) hind.L_pos.le)
  have hf2_b : ∀ k ω, ‖gF (w (k + 1) ω) (ξ (k + 1) ω) - gF (w k ω) (ξ (k + 1) ω)‖ ≤ L * γ :=
    fun k ω ↦ ((hind.hasLipschitzGrad_indiv (ξ (k + 1) ω)).lipschitz _ _).trans
      (mul_le_mul_of_nonneg_left (hsn k ω) hind.L_pos.le)
  have hs_b : ∀ k ω, ‖sHat k ω‖ ≤ 2 * L * γ := fun k ω ↦ by
    rw [show sHat k ω = (gf (w k ω) - gf (w (k + 1) ω)) +
        (gF (w (k + 1) ω) (ξ (k + 1) ω) - gF (w k ω) (ξ (k + 1) ω)) by
      dsimp only [sHat, nsgdcvrSHat, w]; abel]
    exact (norm_add_le _ _).trans (by linarith [hf1_b k ω, hf2_b k ω])
  have hs_sm : ∀ k, StronglyMeasurable[Fil (k + 1)] (sHat k) := fun k ↦ by
    have hw0' := (hw0_f k).mono (Fil.mono (Nat.le_succ k)) le_rfl
    have hw1' := (hw1_f k).mono (Fil.mono (Nat.le_succ k)) le_rfl
    have hξ1 := measurable_succ_dataFiltration ξ hξ_meas k
    exact (((hg.hasLipschitzGrad.continuous_grad.measurable.comp hw0').sub
      (hg.hasLipschitzGrad.continuous_grad.measurable.comp hw1')).add
      (hg.stronglyMeasurable_gF.measurable.comp (hw1'.prodMk hξ1))).sub
      (hg.stronglyMeasurable_gF.measurable.comp (hw0'.prodMk hξ1)) |>.stronglyMeasurable
  have hs_L2 : ∀ k, MemLp (sHat k) 2 μ := fun k ↦
    MemLp.of_bound ((hs_sm k).mono (Fil.le (k + 1))).aestronglyMeasurable
      (2 * L * γ) (ae_of_all _ (hs_b k))
  refine ⟨isMartingaleDifference_iff.mpr ⟨hs_sm, fun k ↦ (hs_L2 k).integrable one_le_two,
      fun k ↦ ?_⟩, hs_L2, hs_b⟩
  let f1 : Ω → E := fun ω ↦ gf (w k ω) - gf (w (k + 1) ω)
  let f2 : Ω → E := fun ω ↦ gF (w (k + 1) ω) (ξ (k + 1) ω) - gF (w k ω) (ξ (k + 1) ω)
  have hf1_f : StronglyMeasurable[Fil k] f1 :=
    ((hg.hasLipschitzGrad.continuous_grad.measurable.comp (hw0_f k)).sub
      (hg.hasLipschitzGrad.continuous_grad.measurable.comp (hw1_f k))).stronglyMeasurable
  have hf1_int : Integrable f1 μ := Integrable.of_bound
    (hf1_f.mono (Fil.le k)).aestronglyMeasurable (L * γ) (ae_of_all _ (hf1_b k))
  have hf2_int : Integrable f2 μ := Integrable.of_bound
    (((hg.stronglyMeasurable_gF.measurable.comp (((hw1_f k).mono
      (Fil.le k) le_rfl).prodMk (hξ_meas (k + 1)))).sub
      (hg.stronglyMeasurable_gF.measurable.comp (((hw0_f k).mono
        (Fil.le k) le_rfl).prodMk (hξ_meas (k + 1))))).aestronglyMeasurable)
      (L * γ) (ae_of_all _ (hf2_b k))
  have hψ_sm : StronglyMeasurable (fun q : (E × E) × Ξ ↦ gF q.1.1 q.2 - gF q.1.2 q.2) :=
    (hg.stronglyMeasurable_gF.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).sub
      (hg.stronglyMeasurable_gF.comp_measurable (measurable_fst.snd.prodMk measurable_snd))
  have hce2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (Fil.le k)
    ((hw1_f k).prodMk (hw0_f k)) (hξ_meas (k + 1)) (indep_succ_dataFiltration hξ_meas hξ_ind k)
    hψ_sm hf2_int
  rw [hξ_law (k + 1)] at hce2
  rw [show sHat k = f1 + f2 by ext ω; dsimp only [Pi.add_apply, sHat, nsgdcvrSHat, w, f1, f2]; abel]
  filter_upwards [condExp_add hf1_int hf2_int (Fil k),
    (condExp_of_stronglyMeasurable (Fil.le k) hf1_f hf1_int).eventuallyEq, hce2] with ω hadd h1 h2
  simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢
  rw [hadd, h1, h2, integral_sub (hind.integrable_gF _) (hind.integrable_gF _),
    hind.expectation_gF, hind.expectation_gF]; dsimp only [f1]; abel

private lemma nsgdcvr_integrability_and_path_bounds {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ}
    {gf : E → E} {w0 : E} {L B γ θ h : ℝ} (hind : IsIndivSmoothObjective F gF f gf D w0 L B)
    (hγ : 0 ≤ γ) (hh : 0 ≤ h) {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ t, Measurable (ξ t)) :
    let w : ℕ → Ω → E := fun t ω ↦ nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t
    let m : ℕ → Ω → E := fun t ω ↦ nsgdcvrM gF γ θ h w0 (fun s ↦ ξ s ω) t
    (∀ t, Integrable (fun ω ↦ f (w t ω)) μ) ∧ (∀ t, Integrable (fun ω ↦ ‖gf (w t ω)‖) μ) ∧
      (∀ t, Integrable (fun ω ↦ ‖m t ω - gf (w t ω)‖) μ) := by
  intro w m; have hg := hind.toIsGlobalSmoothObjective
  have hstep := measurable_nsgdcvrStepM hg.stronglyMeasurable_gF θ h
  have hw_meas : ∀ t, Measurable (w t) := fun t ↦ by
    simpa only [w, nsgdcvrW_eq] using (measurable_normalizedMomentumW hstep γ w0 hξ_meas t).mono
      ((dataFiltration ξ hξ_meas).le t) le_rfl
  have hm_meas : ∀ t, Measurable (m t) := fun t ↦ by
    simpa only [m, nsgdcvrM_eq] using (measurable_normalizedMomentumM hstep γ w0 hξ_meas t).mono
      ((dataFiltration ξ hξ_meas).le t) le_rfl
  have hw_init : ∀ t ω, ‖w t ω - w0‖ ≤ γ * (t : ℝ) := fun t ω ↦ by
    simpa only [w, nsgdcvrW_eq] using
      norm_normalizedMomentumW_sub_init_le (nsgdcvrStepM gF θ h) hγ w0 (fun s ↦ ξ s ω) t
  have hm_bdd : ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖m t ω‖ ≤ C := by
    intro t; induction t with
    | zero => exact ⟨0, le_rfl, fun ω ↦ by simp [m]⟩
    | succ k ih =>
      obtain ⟨Ck, hCk, hmk⟩ := ih; have hL0 := hind.L_pos.le
      refine ⟨|θ| * Ck + |1 - θ| * h + |θ| * (L * γ), by positivity, fun ω ↦ ?_⟩
      dsimp only [m]; rw [nsgdcvrM_succ]
      have hsn : ‖w (k + 1) ω - w k ω‖ ≤ γ := by
        simpa only [w, nsgdcvrW_eq] using
          norm_normalizedMomentumW_succ_sub_le (nsgdcvrStepM gF θ h) hγ w0 (fun s ↦ ξ s ω) k
      have h1 := mul_le_mul_of_nonneg_left (hmk ω) (abs_nonneg θ)
      have h2 := mul_le_mul_of_nonneg_left (norm_clip_le hh (gF (w (k + 1) ω) (ξ (k + 1) ω)))
        (abs_nonneg (1 - θ))
      have h3 := mul_le_mul_of_nonneg_left (((hind.hasLipschitzGrad_indiv (ξ (k + 1) ω)).lipschitz
        _ _).trans (mul_le_mul_of_nonneg_left hsn hL0)) (abs_nonneg θ)
      simp only [← Real.norm_eq_abs, ← norm_smul] at h1 h2 h3
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hgf_bdd : ∀ t ω, ‖gf (w t ω)‖ ≤ ‖gf w0‖ + L * (γ * (t : ℝ)) := fun t ω ↦ by
    have htri : ‖gf (w t ω)‖ ≤ ‖gf w0‖ + ‖gf (w t ω) - gf w0‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gf w0) (gf (w t ω) - gf w0)
    linarith [htri, (hg.hasLipschitzGrad.lipschitz (w t ω) w0).trans
      (mul_le_mul_of_nonneg_left (hw_init t ω) hind.L_pos.le)]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine Integrable.of_bound
      (hg.hasLipschitzGrad.continuous.measurable.comp (hw_meas t)).aestronglyMeasurable
      (|f w0| + ‖gf w0‖ * (γ * t) + L / 2 * (γ * t) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hq := hg.hasLipschitzGrad.abs_sub_sub_inner_le w0 (w t ω)
    have hcs := abs_real_inner_le_norm (gf w0) (w t ω - w0)
    have htri := abs_add_le (f (w t ω) - f w0 - ⟪gf w0, w t ω - w0⟫_ℝ) ⟪gf w0, w t ω - w0⟫_ℝ
    rw [sub_add_cancel] at htri
    have h1 := abs_add_le (f w0) (f (w t ω) - f w0); rw [add_sub_cancel] at h1
    have h2 : ‖w t ω - w0‖ ^ 2 ≤ (γ * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_init t ω) 2
    have h3 : ‖gf w0‖ * ‖w t ω - w0‖ ≤ ‖gf w0‖ * (γ * t) :=
      mul_le_mul_of_nonneg_left (hw_init t ω) (norm_nonneg _)
    have hL : 0 ≤ L / 2 := div_nonneg hind.L_pos.le zero_le_two
    rw [Real.norm_eq_abs]; nlinarith
  · exact Integrable.of_bound ((hg.hasLipschitzGrad.continuous_grad.measurable.comp
      (hw_meas t)).norm).aestronglyMeasurable (‖gf w0‖ + L * (γ * (t : ℝ)))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgf_bdd t ω)
  · obtain ⟨C, _, hmC⟩ := hm_bdd t
    exact Integrable.of_bound (((hm_meas t).sub
      (hg.hasLipschitzGrad.continuous_grad.measurable.comp (hw_meas t))).norm).aestronglyMeasurable
      (C + (‖gf w0‖ + L * (γ * (t : ℝ)))) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hmC ω) (hgf_bdd t ω)))

private lemma nsgdcvr_master_bound {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {σ p L B γ θ h : ℝ} {T : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hind : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hT : 1 ≤ T) (hγ : 0 < γ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdcvrW gF γ θ h w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
      (f w0 - sInf (Set.range f)) / (γ * T) + 5 * L * γ / Real.sqrt (1 - θ) +
        2 * ‖gf w0‖ / ((1 - θ) * T) + 4 * σ ^ p * h ^ (-(p - 1)) +
        8 * (1 - θ) ^ ((p - 1) / p) * σ := by
  have hg := hind.toIsGlobalSmoothObjective; have hL := hind.L_pos
  have hh_nn : 0 ≤ h := le_trans (by positivity) hh
  have hp0 : 0 < p := by linarith [hht.one_lt_p]
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hσ0 := hht.sigma_pos
  let w : ℕ → Ω → E := fun t ω ↦ nsgdcvrW gF γ θ h w0 (fun k ↦ ξ k ω) t
  let ϵ : ℕ → Ω → E := fun t ω ↦ nsgdcvrError gF gf γ θ h w0 (fun k ↦ ξ k ω) t
  let δ : ℕ → Ω → E := fun k ω ↦ nsgdcvrDelta gF D γ θ h w0 (fun s ↦ ξ s ω) k
  let c : ℕ → Ω → E := fun k ω ↦ nsgdcvrBias gF gf D γ θ h w0 (fun s ↦ ξ s ω) k
  let sHat : ℕ → Ω → E := fun k ω ↦ nsgdcvrSHat gF gf γ θ h w0 (fun s ↦ ξ s ω) k
  obtain ⟨hf_int, hgf_int, herr_int⟩ :=
    nsgdcvr_integrability_and_path_bounds (μ := μ) hind hγ.le hh_nn hξ_meas
  have htele := telescoping_normalized_descent_expectation hg.hasLipschitzGrad
    (fun u ↦ csInf_le hind.bddBelow_f (Set.mem_range_self u)) (nsgdcvrStepM gF θ h) w0 ξ hγ hT
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq] using hf_int t)
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq] using hgf_int t)
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq, ← nsgdcvrM_eq] using herr_int t)
  simp_rw [← nsgdcvrW_eq, ← nsgdcvrM_eq] at htele
  obtain ⟨hδ_md, hδ_mom⟩ :=
    nsgdcvrDelta_martingale_and_rpow (γ := γ) (θ := θ) hht hind hh_nn hξ_meas hξ_ind hξ_law
  obtain ⟨hsHat_md, hsHat_L2, hsHat_bdd⟩ :=
    isMartingaleDifference_nsgdcvrSHat (h := h) hind hγ.le hξ_meas hξ_ind hξ_law
  have herr_step : ∀ t ∈ Finset.Icc 1 T, ∫ ω, ‖ϵ t ω‖ ∂μ ≤
      θ ^ t * ‖gf w0‖ + 2 * L * γ / Real.sqrt (1 - θ) + 2 * σ ^ p * h ^ (-(p - 1)) +
        4 * (1 - θ) ^ ((p - 1) / p) * σ := by
    intro t ht; have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    let wtS : ℕ → ℝ := fun j ↦ θ ^ (t - j); let wtD : ℕ → ℝ := fun j ↦ θ ^ (t - 1 - j)
    have hS_L2 := memLp_weightedNoiseSum (fun k ↦ (hsHat_L2 k).const_smul (wtS k)) t
    have hD_L2 : MemLp (weightedNoiseSum (fun j _ ↦ wtD j) δ t) 2 μ := by
      refine memLp_weightedNoiseSum (fun k ↦ MemLp.of_bound
        ((((hδ_md.stronglyMeasurable_succ k).mono
          ((dataFiltration ξ hξ_meas).le (k + 1))).const_smul (wtD k))).aestronglyMeasurable
        (|wtD k| * (2 * h)) (ae_of_all _ fun ω ↦ ?_)) t
      rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (norm_sub_le _ _).trans (by
        linarith [norm_clip_le hh_nn (gF (w (k + 1) ω) (ξ (k + 1) ω)),
          norm_clipExp_le (D := D) hind.measurable_gF hh_nn (w (k + 1) ω)])
    have hS_bound : ∫ ω, ‖weightedNoiseSum (fun j _ ↦ wtS j) sHat t ω‖ ∂μ ≤
        2 * L * γ / Real.sqrt (1 - θ) := by
      have h2 := hsHat_md.integral_norm_weightedNoiseSum_sq_eq (w := fun j _ ↦ wtS j)
        (fun _ ↦ stronglyMeasurable_const) (fun k ↦ (hsHat_L2 k).const_smul (wtS k)) t
      have h3_pt : ∀ j ∈ Finset.range t, ∫ ω, wtS j ^ 2 * ‖sHat j ω‖ ^ 2 ∂μ ≤
          wtS j ^ 2 * (2 * L * γ) ^ 2 := fun j _ ↦ (integral_mono
        (((hsHat_L2 j).norm.integrable_sq).const_mul _)
        (integrable_const (wtS j ^ 2 * (2 * L * γ) ^ 2)) fun ω ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsHat_bdd j ω) 2)
            (sq_nonneg _)).trans_eq (by simp)
      have h3 : ∑ j ∈ Finset.range t, ∫ ω, wtS j ^ 2 * ‖sHat j ω‖ ^ 2 ∂μ ≤
          (1 / (1 - θ)) * (2 * L * γ) ^ 2 :=
        (Finset.sum_le_sum h3_pt).trans (by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_geom_sq_shift_le hθ0 hθ1 t) (sq_nonneg _))
      have hj := integral_le_integral_rpow_one_div one_le_two (fun _ ↦ norm_nonneg _)
        (hS_L2.integrable one_le_two).norm
        (by simpa [Real.rpow_two] using hS_L2.norm.integrable_sq)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hj
      refine hj.trans ((Real.sqrt_le_sqrt (h2 ▸ h3)).trans_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
    have hD_bound : (1 - θ) * ∫ ω, ‖weightedNoiseSum (fun j _ ↦ wtD j) δ t ω‖ ∂μ ≤
        4 * (1 - θ) ^ ((p - 1) / p) * σ := by
      let S : Ω → E := weightedNoiseSum (fun j _ ↦ wtD j) δ t
      have hDp_int : Integrable (fun ω ↦ ‖S ω‖ ^ p) μ := by
        refine ((integrable_const (1 : ℝ)).add hD_L2.norm.integrable_sq).mono'
          ((continuous_norm.rpow_const fun _ ↦
            Or.inr hp0.le).comp_aestronglyMeasurable hD_L2.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply, S]
        rcases le_or_gt ‖S ω‖ 1 with hle | hgt
        · exact (Real.rpow_le_one (norm_nonneg _) hle hp0.le).trans (by linarith [sq_nonneg ‖S ω‖])
        · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hht.p_le_two).trans
            (by rw [Real.rpow_two]; linarith)
      have hvbe2 : ∫ ω, ‖S ω‖ ^ p ∂μ ≤ 4 * σ ^ p / (1 - θ) := by
        have hv1 := hδ_md.integral_norm_deterministic_weightedNoiseSum_rpow_le hht.one_lt_p
          hht.p_le_two (T := t) wtD (fun k _ ↦ (hδ_mom k).1)
        have hv2 : (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range t, |wtD k| ^ p * ∫ ω, ‖δ k ω‖ ^ p ∂μ ≤
            (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range t, |wtD k| ^ p * (2 * σ) ^ p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hδ_mom k).2 (by positivity)) (by positivity)
        rw [← Finset.sum_mul, ← mul_assoc] at hv2
        refine (hv1.trans (hv2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_geom_rpow_reflect_le hθ0 hθ1 hht.one_lt_p.le t) (by positivity))
          (by positivity)))).trans_eq ?_
        have h2eq : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ p = 4 := by
          rw [← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_two]; norm_num
        rw [Real.mul_rpow zero_le_two hσ0.le,
          show (2 : ℝ) ^ (2 - p) * (1 / (1 - θ)) * ((2 : ℝ) ^ p * σ ^ p) =
            ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ p) * σ ^ p / (1 - θ) by ring, h2eq]
      have h4le : (4 : ℝ) ^ (1 / p) ≤ 4 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 4) ((div_le_one hp0).mpr hht.one_lt_p.le)
      have hS1 : ∫ ω, ‖S ω‖ ∂μ ≤ 4 * σ * (1 - θ) ^ (-(1 / p)) := by
        have hj := (integral_le_integral_rpow_one_div hht.one_lt_p.le (fun _ ↦ norm_nonneg _)
          (hD_L2.integrable one_le_two).norm hDp_int).trans (Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hvbe2 (by positivity))
        refine hj.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h4le hσ0.le) (by positivity)))
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow h1θ_pos.le,
          ← Real.rpow_neg h1θ_pos.le, ← Real.rpow_mul hσ0.le, mul_one_div_cancel hp0.ne',
          Real.rpow_one]
      refine (mul_le_mul_of_nonneg_left hS1 h1θ_pos.le).trans_eq ?_
      rw [show (1 - θ) * (4 * σ * (1 - θ) ^ (-(1 / p))) =
          4 * ((1 - θ) ^ (1 : ℝ) * (1 - θ) ^ (-(1 / p))) * σ by rw [Real.rpow_one]; ring,
        ← Real.rpow_add h1θ_pos, show (1 : ℝ) + -(1 / p) = (p - 1) / p by
          field_simp (disch := linarith); ring]
    have hpt_norm : ∀ ω, ‖ϵ t ω‖ ≤ (θ ^ t * ‖gf w0‖ + 2 * σ ^ p * h ^ (-(p - 1))) +
        ‖weightedNoiseSum (fun j _ ↦ wtS j) sHat t ω‖ +
        (1 - θ) * ‖weightedNoiseSum (fun j _ ↦ wtD j) δ t ω‖ := fun ω ↦ by
      have heq := nsgdcvrError_eq_sum gF gf D γ θ h w0 (fun s ↦ ξ s ω) t
      have h0 : ϵ 0 ω = -gf w0 := by simp [ϵ, nsgdcvrError, nsgdcvrM_zero, nsgdcvrW_zero]
      have htri : ‖ϵ t ω‖ ≤ ‖θ ^ t • ϵ 0 ω‖ + ‖∑ j ∈ Finset.range t, θ ^ (t - j) • sHat j ω‖ +
          ‖(1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • δ j ω‖ +
          ‖(1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • c j ω‖ := by
        change ‖nsgdcvrError gF gf γ θ h w0 (fun s ↦ ξ s ω) t‖ ≤ _; rw [heq]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      have h1 : ‖θ ^ t • ϵ 0 ω‖ = θ ^ t * ‖gf w0‖ := by
        rw [h0, smul_neg, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hθ0 _)]
      have h2 : ‖∑ j ∈ Finset.range t, θ ^ (t - j) • sHat j ω‖ =
          ‖weightedNoiseSum (fun j _ ↦ wtS j) sHat t ω‖ := by simp only [weightedNoiseSum_def, wtS]
      have h3 : ‖(1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • δ j ω‖ =
          (1 - θ) * ‖weightedNoiseSum (fun j _ ↦ wtD j) δ t ω‖ := by
        rw [norm_smul, Real.norm_of_nonneg h1θ_pos.le]; simp only [weightedNoiseSum_def, wtD, δ]
      have hC_sum : ∑ j ∈ Finset.range t, ‖θ ^ (t - 1 - j) • c j ω‖ ≤
          (∑ j ∈ Finset.range t, θ ^ (t - 1 - j)) * (2 * σ ^ p * h ^ (-(p - 1))) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hθ0 _)]
        exact mul_le_mul_of_nonneg_left (lemmaC_cond_variance_and_bias_nsgdcvr w0
          (fun s ↦ ξ s ω) hht hg hγ.le (Nat.succ_pos j)
          ((Finset.mem_range.mp hj).trans_le htT) hh).2 (pow_nonneg hθ0 _)
      have hC_pt : ‖(1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • c j ω‖ ≤
          2 * σ ^ p * h ^ (-(p - 1)) := by
        rw [norm_smul, Real.norm_of_nonneg h1θ_pos.le]
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hC_sum) h1θ_pos.le).trans ?_
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (sum_geom_reflect_le hθ0 hθ1 t) (by positivity)) h1θ_pos.le).trans_eq
          (by rw [← mul_assoc, mul_one_div_cancel h1θ_pos.ne', one_mul])
      linarith [htri, h1, h2, h3, hC_pt]
    have hi12 : Integrable (fun ω ↦ (θ ^ t * ‖gf w0‖ + 2 * σ ^ p * h ^ (-(p - 1))) +
        ‖weightedNoiseSum (fun j _ ↦ wtS j) sHat t ω‖) μ :=
      (integrable_const _).add (hS_L2.integrable one_le_two).norm
    have hi3 : Integrable (fun ω ↦ (1 - θ) * ‖weightedNoiseSum (fun j _ ↦ wtD j) δ t ω‖) μ :=
      (hD_L2.integrable one_le_two).norm.const_mul (1 - θ)
    have him := integral_mono (herr_int t) (hi12.add hi3) hpt_norm
    change ∫ ω, ‖ϵ t ω‖ ∂μ ≤ ∫ ω, ((θ ^ t * ‖gf w0‖ + 2 * σ ^ p * h ^ (-(p - 1))) +
      ‖weightedNoiseSum (fun j _ ↦ wtS j) sHat t ω‖) +
      (1 - θ) * ‖weightedNoiseSum (fun j _ ↦ wtD j) δ t ω‖ ∂μ at him
    rw [integral_add hi12 hi3, integral_add (integrable_const _)
      (hS_L2.integrable one_le_two).norm, integral_const, probReal_univ, one_smul,
      integral_const_mul] at him
    dsimp only [ϵ, nsgdcvrError] at him ⊢; linarith [hS_bound, hD_bound]
  have hsum_err : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖ϵ t ω‖ ∂μ ≤
      (1 / (1 - θ)) * ‖gf w0‖ + (T : ℝ) * (2 * L * γ / Real.sqrt (1 - θ) +
        2 * σ ^ p * h ^ (-(p - 1)) + 4 * (1 - θ) ^ ((p - 1) / p) * σ) :=
    (Finset.sum_le_sum herr_step).trans (by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
        show T + 1 - 1 = T by omega, nsmul_eq_mul]
      have hgeom : ∑ t ∈ Finset.Icc 1 T, θ ^ t ≤ 1 / (1 - θ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ht ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2))
          fun _ _ _ ↦ pow_nonneg hθ0 _).trans (sum_geom_range_le hθ0 hθ1 (T + 1))
      linarith [mul_le_mul_of_nonneg_right hgeom (norm_nonneg (gf w0))])
  have h2T : (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖nsgdcvrM gF γ θ h w0 (fun s ↦ ξ s ω) t -
      gf (nsgdcvrW gF γ θ h w0 (fun s ↦ ξ s ω) t)‖ ∂μ ≤
      2 * ‖gf w0‖ / ((1 - θ) * T) + 4 * L * γ / Real.sqrt (1 - θ) +
        4 * σ ^ p * h ^ (-(p - 1)) + 8 * (1 - θ) ^ ((p - 1) / p) * σ :=
    (mul_le_mul_of_nonneg_left hsum_err (by positivity)).trans_eq (by
      field_simp [hT_pos.ne', h1θ_pos.ne']; ring)
  have hL_le : L * γ / 2 ≤ L * γ / Real.sqrt (1 - θ) :=
    (by nlinarith : L * γ / 2 ≤ L * γ).trans ((div_one _).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr h1θ_pos)
        (Real.sqrt_le_one.mpr (by linarith))))
  linarith [htele, h2T, hL_le, show 4 * L * γ / Real.sqrt (1 - θ) + L * γ / Real.sqrt (1 - θ) =
    5 * L * γ / Real.sqrt (1 - θ) by ring]

private lemma nsgdcvr_theta_zero_bound {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {σ p L B γ h : ℝ} {T : ℕ} (hht : IsHeavyTailedNoise gF gf D σ p)
    (hind : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hT : 1 ≤ T) (hγ : 0 < γ)
    (hh : 2 * (‖gf w0‖ + L * γ * T) ≤ h) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdcvrW gF γ 0 h w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
      (f w0 - sInf (Set.range f)) / (γ * T) + L * γ / 2 + 4 * σ ^ p * h ^ (-(p - 1)) + 4 * σ := by
  have hg := hind.toIsGlobalSmoothObjective; have hL := hind.L_pos
  have hh_nn : 0 ≤ h := le_trans (by positivity) hh
  have hp0 : 0 < p := by linarith [hht.one_lt_p]
  have hσ0 := hht.sigma_pos; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨hf_int, hgf_int, herr_int⟩ :=
    nsgdcvr_integrability_and_path_bounds (μ := μ) (θ := 0) hind hγ.le hh_nn hξ_meas
  have htele := telescoping_normalized_descent_expectation hg.hasLipschitzGrad
    (fun u ↦ csInf_le hind.bddBelow_f (Set.mem_range_self u)) (nsgdcvrStepM gF 0 h) w0 ξ hγ hT
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq] using hf_int t)
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq] using hgf_int t)
    (fun t _ ↦ by simpa only [← nsgdcvrW_eq, ← nsgdcvrM_eq] using herr_int t)
  simp_rw [← nsgdcvrW_eq, ← nsgdcvrM_eq] at htele
  obtain ⟨hδ_md, hδ_mom⟩ :=
    nsgdcvrDelta_martingale_and_rpow (γ := γ) (θ := 0) hht hind hh_nn hξ_meas hξ_ind hξ_law
  have herr_step : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖nsgdcvrM gF γ 0 h w0 (fun s ↦ ξ s ω) t -
        gf (nsgdcvrW gF γ 0 h w0 (fun s ↦ ξ s ω) t)‖ ∂μ ≤ 2 * σ + 2 * σ ^ p * h ^ (-(p - 1)) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp ht).1)
    have hδ_L1 : ∫ ω, ‖nsgdcvrDelta gF D γ 0 h w0 (fun s ↦ ξ s ω) k‖ ∂μ ≤ 2 * σ :=
      (integral_le_integral_rpow_one_div hht.one_lt_p.le (fun _ ↦ norm_nonneg _)
        (hδ_md.integrable k).norm (hδ_mom k).1).trans
        ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (hδ_mom k).2 (z := 1 / p) (by positivity)).trans_eq
            (by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]))
    have hpt : ∀ ω, ‖nsgdcvrM gF γ 0 h w0 (fun s ↦ ξ s ω) (k + 1) -
        gf (nsgdcvrW gF γ 0 h w0 (fun s ↦ ξ s ω) (k + 1))‖ ≤
        ‖nsgdcvrDelta gF D γ 0 h w0 (fun s ↦ ξ s ω) k‖ + 2 * σ ^ p * h ^ (-(p - 1)) := fun ω ↦ by
      have hsucc := nsgdcvrError_succ gF gf D γ 0 h w0 (fun s ↦ ξ s ω) k
      simp only [zero_smul, zero_add, sub_zero, one_smul] at hsucc
      change ‖nsgdcvrError gF gf γ 0 h w0 (fun s ↦ ξ s ω) (k + 1)‖ ≤ _; rw [hsucc]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (lemmaC_cond_variance_and_bias_nsgdcvr w0
        (fun s ↦ ξ s ω) hht hg hγ.le (Nat.succ_pos k) (Finset.mem_Icc.mp ht).2 hh).2)
    have him := integral_mono (herr_int (k + 1))
      ((hδ_md.integrable k).norm.add (integrable_const _)) hpt
    dsimp only [Pi.add_apply] at him
    rw [integral_add (hδ_md.integrable k).norm (integrable_const _), integral_const,
      probReal_univ, one_smul] at him; linarith
  have h2T : (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖nsgdcvrM gF γ 0 h w0 (fun s ↦ ξ s ω) t -
      gf (nsgdcvrW gF γ 0 h w0 (fun s ↦ ξ s ω) t)‖ ∂μ ≤ 4 * σ ^ p * h ^ (-(p - 1)) + 4 * σ :=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum herr_step).trans_eq (by
      rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]))
      (by positivity)).trans_eq (by field_simp [hT_pos.ne']; ring)
  linarith

end SpaceContext

end ClippingAndDecomposition

section MainTheorem

private lemma nsgdcvr_descent_term_le {σ p L Δ T : ℝ} (hσ : 0 < σ) (hp1 : 1 < p)
    (hL : 0 < L) (hT : 1 ≤ T) (hΔ : 0 ≤ Δ) :
    let Mσ := max (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1)))
    let oneSubTheta := 1 / (Mσ * T ^ (p / (2 * p - 1)))
    let γ := oneSubTheta ^ (1 / 4 : ℝ) / (L * Real.sqrt T)
    Δ / (γ * T) + 5 * L * γ / Real.sqrt oneSubTheta ≤
      (L * Δ + 5) * (σ ^ ((p - 1) / (4 * p - 2)) + σ ^ (p / (8 * p - 4))) /
        T ^ ((3 * p - 2) / (8 * p - 4)) := by
  intro Mσ oneSubTheta γ
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h8p4 : 0 < 8 * p - 4 := by linarith
  have hT0 : 0 < T := by linarith
  have hMσ : 0 < Mσ := lt_max_of_lt_left (Real.rpow_pos_of_pos hσ _)
  have h1θ : 0 < oneSubTheta := by positivity
  have h1θp : oneSubTheta ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1θ _).ne'
  have hTp : T ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT0 _).ne'
  have h1 : Δ / (γ * T) = L * Δ * oneSubTheta ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ)) := by
    calc Δ / (γ * T) = L * Δ * (oneSubTheta ^ (1 / 4 : ℝ))⁻¹ * (T ^ (1 / 2 : ℝ) / T) := by
          dsimp only [γ]; rw [Real.sqrt_eq_rpow]; field_simp [hL.ne', hT0.ne', h1θp, hTp]
      _ = _ := by
          rw [← Real.rpow_neg h1θ.le, ← Real.rpow_sub_one hT0.ne',
            show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have h2 : 5 * L * γ / Real.sqrt oneSubTheta =
      5 * oneSubTheta ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ)) := by
    dsimp only [γ]; rw [Real.sqrt_eq_rpow oneSubTheta, Real.sqrt_eq_rpow T]
    rw [show 5 * L * (oneSubTheta ^ (1 / 4 : ℝ) / (L * T ^ (1 / 2 : ℝ))) / oneSubTheta ^ (1 / 2 : ℝ)
        = 5 * (oneSubTheta ^ (1 / 4 : ℝ) / oneSubTheta ^ (1 / 2 : ℝ)) * (T ^ (1 / 2 : ℝ))⁻¹ by
          field_simp [hL.ne', hT0.ne', h1θp, hTp],
      ← Real.rpow_sub h1θ, show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num,
      ← Real.rpow_neg hT0.le]
  have hθ_pow : oneSubTheta ^ (-(1 / 4 : ℝ)) = Mσ ^ (1 / 4 : ℝ) * T ^ (p / (8 * p - 4)) := by
    dsimp only [oneSubTheta]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow hMσ.le (by positivity), ← Real.rpow_mul hT0.le, div_mul_div_comm, mul_one,
      show (2 * p - 1) * 4 = 8 * p - 4 by ring]
  have hT_comb : T ^ (p / (8 * p - 4)) * T ^ (-(1 / 2 : ℝ)) =
      1 / T ^ ((3 * p - 2) / (8 * p - 4)) := by
    rw [← Real.rpow_add hT0, one_div_rpow hT0.le]; congr 1
    field_simp (disch := linarith); ring
  have heq : Δ / (γ * T) + 5 * L * γ / Real.sqrt oneSubTheta =
      (L * Δ + 5) * Mσ ^ (1 / 4 : ℝ) / T ^ ((3 * p - 2) / (8 * p - 4)) := by
    rw [h1, h2, show L * Δ * oneSubTheta ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ)) +
        5 * oneSubTheta ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ)) =
        (L * Δ + 5) * (oneSubTheta ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ))) by ring, hθ_pow,
      mul_assoc (Mσ ^ _), hT_comb]; ring
  have hMσ_pow : Mσ ^ (1 / 4 : ℝ) ≤ σ ^ ((p - 1) / (4 * p - 2)) + σ ^ (p / (8 * p - 4)) := by
    have ha : (σ ^ (p / (2 * p - 1))) ^ (1 / 4 : ℝ) = σ ^ (p / (8 * p - 4)) := by
      rw [← Real.rpow_mul hσ.le, div_mul_div_comm, mul_one]
      rw [show (2 * p - 1) * 4 = 8 * p - 4 by ring]
    have hb : (σ ^ ((2 * p - 2) / (2 * p - 1))) ^ (1 / 4 : ℝ) = σ ^ ((p - 1) / (4 * p - 2)) := by
      rw [← Real.rpow_mul hσ.le]; congr 1; field_simp (disch := linarith); ring
    rcases le_total (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1))) with hle | hle
    · rw [show Mσ = σ ^ ((2 * p - 2) / (2 * p - 1)) from max_eq_right hle, hb]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)
    · rw [show Mσ = σ ^ (p / (2 * p - 1)) from max_eq_left hle, ha]
      exact le_add_of_nonneg_of_le (by positivity) le_rfl
  rw [heq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMσ_pow (by positivity))
    (by positivity)

private lemma nsgdcvr_theta_zero_case {σ p L Δ g0 T : ℝ} (hσ : 0 < σ) (hp1 : 1 < p)
    (hL : 0 < L) (hT : 1 ≤ T) (hg0 : 0 ≤ g0)
    (hcase : max (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1))) *
      T ^ (p / (2 * p - 1)) ≤ 1) :
    let γ := 1 / (L * Real.sqrt T)
    let h := 2 * (γ * L * T ^ ((5 * p + 2) / (8 * p - 4)) *
      max 1 (σ ^ (9 * p / (8 * p - 4))) + g0)
    Δ / (γ * T) + L * γ / 2 + 4 * σ ^ p * h ^ (-(p - 1)) + 4 * σ ≤
      (L * Δ + 9) / Real.sqrt T := by
  intro γ h
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h2p2 : 0 < 2 * p - 2 := by linarith
  have h8p4 : 0 < 8 * p - 4 := by linarith
  have hT0 : 0 < T := by linarith
  have hσ_le1 : σ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h1 := Real.one_lt_rpow hgt (show 0 < p / (2 * p - 1) by positivity)
    have h2 : (1 : ℝ) ≤ T ^ (p / (2 * p - 1)) := Real.one_le_rpow hT (by positivity)
    nlinarith [lt_of_lt_of_le h1 (le_max_left _ (σ ^ ((2 * p - 2) / (2 * p - 1))))]
  have hh_ge2 : 2 ≤ h := by
    have hγL : γ * L * T ^ ((5 * p + 2) / (8 * p - 4)) = T ^ ((p + 4) / (8 * p - 4)) := by
      have h1 : γ * L = T ^ (-(1 / 2 : ℝ)) := by
        dsimp only [γ]; rw [Real.sqrt_eq_rpow, ← one_div_rpow hT0.le]
        field_simp [hL.ne', (Real.rpow_pos_of_pos hT0 _).ne']
      rw [h1, ← Real.rpow_add hT0]; congr 1; field_simp (disch := linarith); ring
    have hTge : (1 : ℝ) ≤ T ^ ((p + 4) / (8 * p - 4)) := Real.one_le_rpow hT (by positivity)
    have hprod : 1 ≤ γ * L * T ^ ((5 * p + 2) / (8 * p - 4)) *
        max 1 (σ ^ (9 * p / (8 * p - 4))) := by
      rw [hγL]; exact one_le_mul_of_one_le_of_one_le hTge (le_max_left _ _)
    dsimp only [h]; linarith
  have hσ_sqrt : σ ≤ 1 / Real.sqrt T := by
    have hrp := Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hcase)
      (z := (2 * p - 1) / (2 * p - 2)) (by positivity)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hσ.le,
      ← Real.rpow_mul hT0.le, show (2 * p - 2) / (2 * p - 1) * ((2 * p - 1) / (2 * p - 2)) = 1 by
        field_simp (disch := linarith), Real.rpow_one,
      show p / (2 * p - 1) * ((2 * p - 1) / (2 * p - 2)) = p / (2 * p - 2) by
        field_simp (disch := linarith)] at hrp
    have hsqrt_le : Real.sqrt T ≤ T ^ (p / (2 * p - 2)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hT ((div_le_div_iff₀ two_pos h2p2).mpr (by linarith))
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hT0)).mpr
      ((mul_le_mul_of_nonneg_left hsqrt_le hσ.le).trans hrp)
  have hΔ_term : Δ / (γ * T) = L * Δ / Real.sqrt T := by
    have hdiv : Real.sqrt T / T = 1 / Real.sqrt T := by
      rw [div_eq_div_iff hT0.ne' (Real.sqrt_pos.mpr hT0).ne', one_mul, Real.mul_self_sqrt hT0.le]
    calc Δ / (γ * T) = L * Δ * (Real.sqrt T / T) := by
          dsimp only [γ]; field_simp [hL.ne', hT0.ne', (Real.sqrt_pos.mpr hT0).ne']
      _ = L * Δ / Real.sqrt T := by rw [hdiv]; ring
  have hL_term : L * γ / 2 = (1 / 2) / Real.sqrt T := by
    dsimp only [γ]; field_simp [hL.ne', (Real.sqrt_pos.mpr hT0).ne']
  have hnoise_le : 4 * σ ≤ 4 / Real.sqrt T :=
    (mul_le_mul_of_nonneg_left hσ_sqrt zero_le_four).trans_eq (by ring)
  have hσp_le : σ ^ p ≤ σ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hσ hσ_le1 hp1.le
  have hh_le : h ^ (-(p - 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbias_le : 4 * σ ^ p * h ^ (-(p - 1)) ≤ 4 / Real.sqrt T :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hσp_le zero_le_four) hh_le (by positivity)
      (by positivity)).trans (by linarith)
  rw [hΔ_term, hL_term, show (L * Δ + 9) / Real.sqrt T = L * Δ / Real.sqrt T +
    (1 / 2) / Real.sqrt T + 4 / Real.sqrt T + 4 / Real.sqrt T + (1 / 2) / Real.sqrt T by ring]
  linarith only [hbias_le, hnoise_le, show 0 ≤ (1 / 2 : ℝ) / Real.sqrt T by positivity]

private lemma nsgdcvr_bias_noise_le {σ p L g0 T : ℝ} (hσ : 0 < σ) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hL : 0 < L) (hT : 1 ≤ T) (hg0 : 0 ≤ g0) :
    let Mσ := max (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1)))
    let oneSubTheta := 1 / (Mσ * T ^ (p / (2 * p - 1)))
    let γ := oneSubTheta ^ (1 / 4 : ℝ) / (L * Real.sqrt T)
    let h := 2 * (γ * L * T ^ ((5 * p + 2) / (8 * p - 4)) *
      max 1 (σ ^ (9 * p / (8 * p - 4))) + g0)
    4 * σ ^ p * h ^ (-(p - 1)) + 8 * oneSubTheta ^ ((p - 1) / p) * σ ≤
      20 * σ ^ (p / (2 * p - 1)) / T ^ ((p - 1) / (2 * p - 1)) := by
  intro Mσ oneSubTheta γ h
  have hp0 : 0 < p := by linarith
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h4p2 : 0 < 4 * p - 2 := by linarith
  have h8p4 : 0 < 8 * p - 4 := by linarith
  have hT0 : 0 < T := by linarith
  have hMσ : 0 < Mσ := lt_max_of_lt_left (Real.rpow_pos_of_pos hσ _)
  have hexp_le : (2 * p - 2) / (2 * p - 1) ≤ p / (2 * p - 1) :=
    div_le_div_of_nonneg_right (by linarith) h2p1.le
  let Cσ : ℝ := Mσ ^ (-(1 / 4 : ℝ)) * max 1 (σ ^ (9 * p / (8 * p - 4)))
  have hCσ_pos : 0 < Cσ := by positivity
  have hh_lo : Cσ * T ^ (1 / (2 * p - 1)) ≤ h := by
    have h1 : γ * L = oneSubTheta ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      dsimp only [γ]; rw [Real.sqrt_eq_rpow, ← one_div_rpow hT0.le]
      field_simp [hL.ne', (Real.rpow_pos_of_pos hT0 _).ne']
    have h2 : oneSubTheta ^ (1 / 4 : ℝ) = Mσ ^ (-(1 / 4 : ℝ)) * T ^ (-p / (8 * p - 4)) := by
      dsimp only [oneSubTheta]
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hMσ.le (by positivity), mul_inv,
        ← Real.rpow_neg hMσ.le, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hT0.le]
      congr 2; field_simp (disch := linarith); ring
    have h3 : T ^ (-p / (8 * p - 4)) * T ^ (-(1 / 2 : ℝ)) * T ^ ((5 * p + 2) / (8 * p - 4)) =
        T ^ (1 / (2 * p - 1)) := by
      rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; congr 1
      field_simp (disch := linarith); ring
    have hγL : γ * L * T ^ ((5 * p + 2) / (8 * p - 4)) =
        Mσ ^ (-(1 / 4 : ℝ)) * T ^ (1 / (2 * p - 1)) := by
      rw [h1, h2, mul_assoc (Mσ ^ _), ← h3]; ring
    have hnn : 0 ≤ Cσ * T ^ (1 / (2 * p - 1)) := by positivity
    dsimp only [h, Cσ]; rw [hγL]; nlinarith
  have hT_noise : (T ^ (p / (2 * p - 1))) ^ (-((p - 1) / p)) = 1 / T ^ ((p - 1) / (2 * p - 1)) := by
    rw [← Real.rpow_mul hT0.le, mul_neg, ← one_div_rpow hT0.le]; congr 2
    field_simp (disch := linarith)
  have hnoise_eq : oneSubTheta ^ ((p - 1) / p) * σ =
      Mσ ^ (-((p - 1) / p)) * σ / T ^ ((p - 1) / (2 * p - 1)) := by
    dsimp only [oneSubTheta]
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hMσ.le (by positivity), mul_inv,
      ← Real.rpow_neg hMσ.le, ← Real.rpow_neg (by positivity), hT_noise]; ring
  have hbias_le : σ ^ p * h ^ (-(p - 1)) ≤
      σ ^ p * Cσ ^ (-(p - 1)) / T ^ ((p - 1) / (2 * p - 1)) := by
    have hT_bias : (T ^ (1 / (2 * p - 1))) ^ (-(p - 1)) = 1 / T ^ ((p - 1) / (2 * p - 1)) := by
      rw [← Real.rpow_mul hT0.le, mul_neg, ← one_div_rpow hT0.le]; congr 2; ring
    have hrp := (Real.rpow_le_rpow_of_nonpos (z := -(p - 1)) (by positivity) hh_lo
      (by linarith)).trans_eq (by rw [Real.mul_rpow hCσ_pos.le (by positivity), hT_bias])
    exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans_eq (by ring)
  have hrhs_nn : 0 ≤ σ ^ (p / (2 * p - 1)) / T ^ ((p - 1) / (2 * p - 1)) := by positivity
  rw [mul_assoc (4 : ℝ), mul_assoc (8 : ℝ), mul_div_assoc (20 : ℝ)]
  rcases le_or_gt σ 1 with hσ_le1 | hσ_gt1
  · have hMσ_eq : Mσ = σ ^ ((2 * p - 2) / (2 * p - 1)) :=
      max_eq_right (Real.rpow_le_rpow_of_exponent_ge hσ hσ_le1 hexp_le)
    have hmax_eq : max 1 (σ ^ (9 * p / (8 * p - 4))) = 1 :=
      max_eq_left (Real.rpow_le_one hσ.le hσ_le1 (by positivity))
    have hnoise_pow : Mσ ^ (-((p - 1) / p)) * σ ≤ σ ^ (p / (2 * p - 1)) := by
      rw [hMσ_eq, ← Real.rpow_mul hσ.le, ← Real.rpow_add_one hσ.ne',
        show (2 * p - 2) / (2 * p - 1) * -((p - 1) / p) + 1 = (3 * p - 2) / (p * (2 * p - 1)) by
          field_simp (disch := linarith); ring]
      have hpoly : 0 ≤ (2 - p) * (p - 1) * (2 * p - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hp1.le)) h2p1.le
      exact Real.rpow_le_rpow_of_exponent_ge hσ hσ_le1
        ((div_le_div_iff₀ h2p1 (by positivity)).mpr (by nlinarith))
    have hbias_pow : σ ^ p * Cσ ^ (-(p - 1)) ≤ σ ^ (p / (2 * p - 1)) := by
      have hCσ_eq : Cσ = σ ^ (-((p - 1) / (4 * p - 2))) := by
        dsimp only [Cσ]; rw [hMσ_eq, hmax_eq, mul_one, ← Real.rpow_mul hσ.le]
        congr 1; field_simp (disch := linarith); ring
      rw [hCσ_eq, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ,
        show p + -((p - 1) / (4 * p - 2)) * -(p - 1) = (5 * p ^ 2 - 4 * p + 1) / (4 * p - 2) by
          field_simp (disch := linarith); ring]
      have hpoly : 0 ≤ (p - 1) * (5 * p - 1) * (2 * p - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le) (by linarith)) h2p1.le
      exact Real.rpow_le_rpow_of_exponent_ge hσ hσ_le1
        ((div_le_div_iff₀ h2p1 h4p2).mpr (by nlinarith))
    have hnoise := hnoise_eq ▸ div_le_div_of_nonneg_right hnoise_pow (by positivity)
    have hbias := hbias_le.trans (div_le_div_of_nonneg_right hbias_pow (by positivity))
    linarith only [hbias, hnoise, hrhs_nn]
  · have hMσ_eq : Mσ = σ ^ (p / (2 * p - 1)) :=
      max_eq_left (Real.rpow_le_rpow_of_exponent_le hσ_gt1.le hexp_le)
    have hmax_eq : max 1 (σ ^ (9 * p / (8 * p - 4))) = σ ^ (9 * p / (8 * p - 4)) :=
      max_eq_right (Real.one_le_rpow hσ_gt1.le (by positivity))
    have hnoise_pow : Mσ ^ (-((p - 1) / p)) * σ = σ ^ (p / (2 * p - 1)) := by
      rw [hMσ_eq, ← Real.rpow_mul hσ.le, ← Real.rpow_add_one hσ.ne']
      congr 1; field_simp (disch := linarith); ring
    have hbias_pow : σ ^ p * Cσ ^ (-(p - 1)) = σ ^ (p / (2 * p - 1)) := by
      have hCσ_eq : Cσ = σ ^ (2 * p / (2 * p - 1)) := by
        dsimp only [Cσ]; rw [hMσ_eq, hmax_eq, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
        congr 1; field_simp (disch := linarith); ring
      rw [hCσ_eq, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
      congr 1; field_simp (disch := linarith); ring
    have hnoise : oneSubTheta ^ ((p - 1) / p) * σ =
        σ ^ (p / (2 * p - 1)) / T ^ ((p - 1) / (2 * p - 1)) := by rw [hnoise_eq, hnoise_pow]
    have hbias := hbias_le.trans_eq (by rw [hbias_pow])
    linarith only [hbias, hnoise, hrhs_nn]

/-- Convergence rate of NSGDC-VR (`\label{th2-c}`, Theorem 4 of `arXiv:2410.16561v1`) under
individual Lipschitz smoothness and heavy-tailed stochastic gradient noise. -/
theorem theorem_th2_c_nsgdcvr {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [mΞ : MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {σ p L B : ℝ}
    (hHT : IsHeavyTailedNoise gF gf D σ p)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ_ind : iIndepFun ξ μ) (hξ_law : ∀ t, μ.map (ξ t) = D)
    {T : ℕ} (hT : 1 ≤ T) :
    let oneSubTheta : ℝ :=
      min (1 / (max (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1))) *
        (T : ℝ) ^ (p / (2 * p - 1)))) 1
    let θ : ℝ := 1 - oneSubTheta
    let γ : ℝ := oneSubTheta ^ (1 / 4 : ℝ) / (L * Real.sqrt T)
    let h : ℝ := 2 * (γ * L * (T : ℝ) ^ ((5 * p + 2) / (8 * p - 4)) *
      max 1 (σ ^ (9 * p / (8 * p - 4))) + ‖gf w0‖)
    (1 / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdcvrW gF γ θ h w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
      (20 * σ ^ (p / (2 * p - 1)) +
          2 * ‖gf w0‖ * (σ ^ (p / (2 * p - 1)) + σ ^ ((2 * p - 2) / (2 * p - 1))) +
          σ ^ (p / 16)) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        (L * (f w0 - sInf (Set.range f)) + 5) *
          (σ ^ ((p - 1) / (4 * p - 2)) + σ ^ (p / (8 * p - 4))) /
          (T : ℝ) ^ ((3 * p - 2) / (8 * p - 4)) +
        16 * ‖gf w0‖ ^ ((2 - p) / 2) *
          (σ ^ ((p ^ 2 - p) / (2 * p - 1)) + σ ^ ((2 * p ^ 2 - 5 * p + 2) / (4 * p - 2))) /
          (T : ℝ) ^ (p / (4 * p - 2)) +
        16 * σ ^ ((5 * p ^ 2 - 9 * p + 6) / (8 * p - 4)) /
          (T : ℝ) ^ ((5 * p - 1) / (8 * p - 4)) +
        (L * (f w0 - sInf (Set.range f)) + 16 * ‖gf w0‖ ^ ((2 - p) / 2) + 9) / Real.sqrt T +
        2 * ‖gf w0‖ / (T : ℝ) := by
  intro oneSubTheta θ γ h
  have hσ := hHT.sigma_pos; have hp1 := hHT.one_lt_p; have hp2 := hHT.p_le_two
  have hL := hIndiv.L_pos; have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h8p4 : 0 < 8 * p - 4 := by linarith
  have hΔ0 : 0 ≤ f w0 - sInf (Set.range f) :=
    sub_nonneg.mpr (csInf_le hIndiv.bddBelow_f (Set.mem_range_self w0))
  let Mσ : ℝ := max (σ ^ (p / (2 * p - 1))) (σ ^ ((2 * p - 2) / (2 * p - 1)))
  have hMσ_pos : 0 < Mσ := lt_max_of_lt_left (Real.rpow_pos_of_pos hσ _)
  have h1θ_pos : 0 < oneSubTheta := lt_min (by positivity) zero_lt_one
  have h1θ_le : oneSubTheta ≤ 1 := min_le_right _ _; have hγ_pos : 0 < γ := by positivity
  have hh_cond : 2 * (‖gf w0‖ + L * γ * T) ≤ h := by
    have hexp : 1 ≤ (5 * p + 2) / (8 * p - 4) := (le_div_iff₀ h8p4).mpr (by linarith)
    have hTp : (T : ℝ) ≤ (T : ℝ) ^ ((5 * p + 2) / (8 * p - 4)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 hexp
    have hmul : γ * L * T ≤
        γ * L * (T : ℝ) ^ ((5 * p + 2) / (8 * p - 4)) * max 1 (σ ^ (9 * p / (8 * p - 4))) :=
      (mul_le_mul_of_nonneg_left hTp (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    dsimp only [h]; linarith only [hmul, show L * γ * T = γ * L * T by ring]
  have hnn3 : 0 ≤ 16 * ‖gf w0‖ ^ ((2 - p) / 2) * (σ ^ ((p ^ 2 - p) / (2 * p - 1)) +
      σ ^ ((2 * p ^ 2 - 5 * p + 2) / (4 * p - 2))) / (T : ℝ) ^ (p / (4 * p - 2)) := by positivity
  have hnn4 : 0 ≤ 16 * σ ^ ((5 * p ^ 2 - 9 * p + 6) / (8 * p - 4)) /
      (T : ℝ) ^ ((5 * p - 1) / (8 * p - 4)) := by positivity
  have hnn6 : 0 ≤ 2 * ‖gf w0‖ / (T : ℝ) := by positivity
  by_cases hcase : Mσ * (T : ℝ) ^ (p / (2 * p - 1)) ≤ 1
  · have h1θ_eq : oneSubTheta = 1 := min_eq_right (one_le_one_div (by positivity) hcase)
    have hθ_eq : θ = 0 := by simp [θ, h1θ_eq]
    have hγ_eq : γ = 1 / (L * Real.sqrt T) := by simp [γ, h1θ_eq]
    have hbd := nsgdcvr_theta_zero_bound hHT hIndiv hξ_meas hξ_ind hξ_law hT hγ_pos hh_cond
    have hcase0 := nsgdcvr_theta_zero_case (Δ := f w0 - sInf (Set.range f)) hσ hp1 hL hT1
      (norm_nonneg (gf w0)) hcase
    dsimp only at hcase0; rw [← hγ_eq] at hcase0
    have hR5 : (L * (f w0 - sInf (Set.range f)) + 9) / Real.sqrt T ≤
        (L * (f w0 - sInf (Set.range f)) + 16 * ‖gf w0‖ ^ ((2 - p) / 2) + 9) / Real.sqrt T :=
      div_le_div_of_nonneg_right
        (by linarith only [show 0 ≤ 16 * ‖gf w0‖ ^ ((2 - p) / 2) by positivity])
        (Real.sqrt_nonneg _)
    rw [hθ_eq]
    linarith only [hbd, hcase0, hR5, hnn3, hnn4, hnn6,
      show 0 ≤ (20 * σ ^ (p / (2 * p - 1)) + 2 * ‖gf w0‖ * (σ ^ (p / (2 * p - 1)) +
        σ ^ ((2 * p - 2) / (2 * p - 1))) + σ ^ (p / 16)) /
        (T : ℝ) ^ ((p - 1) / (2 * p - 1)) by positivity,
      show 0 ≤ (L * (f w0 - sInf (Set.range f)) + 5) * (σ ^ ((p - 1) / (4 * p - 2)) +
        σ ^ (p / (8 * p - 4))) / (T : ℝ) ^ ((3 * p - 2) / (8 * p - 4)) by positivity]
  · push Not at hcase
    have h1θ_eq : oneSubTheta = 1 / (Mσ * (T : ℝ) ^ (p / (2 * p - 1))) :=
      min_eq_left ((div_lt_one (by positivity)).mpr hcase).le
    have hbd := nsgdcvr_master_bound hHT hIndiv hξ_meas hξ_ind hξ_law hT hγ_pos
      (sub_nonneg.mpr h1θ_le) (sub_lt_self 1 h1θ_pos) hh_cond
    rw [show 1 - θ = oneSubTheta by simp [θ]] at hbd
    have hdesc := nsgdcvr_descent_term_le hσ hp1 hL hT1 hΔ0
    dsimp only at hdesc; rw [← h1θ_eq] at hdesc
    have hg0_term : 2 * ‖gf w0‖ / (oneSubTheta * T) ≤
        2 * ‖gf w0‖ * (σ ^ (p / (2 * p - 1)) + σ ^ ((2 * p - 2) / (2 * p - 1))) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      have hT_eq : (T : ℝ) ^ (p / (2 * p - 1)) / T = 1 / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
        rw [← Real.rpow_sub_one hT0.ne', one_div_rpow hT0.le]
        congr 1; field_simp (disch := linarith); ring
      have hdiv_eq : 2 * ‖gf w0‖ / (oneSubTheta * T) =
          2 * ‖gf w0‖ * Mσ / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
        rw [h1θ_eq, show 2 * ‖gf w0‖ / (1 / (Mσ * (T : ℝ) ^ (p / (2 * p - 1))) * T) =
          2 * ‖gf w0‖ * Mσ * ((T : ℝ) ^ (p / (2 * p - 1)) / T) by
            field_simp [hMσ_pos.ne', hT0.ne'], hT_eq]; ring
      rw [hdiv_eq]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le (le_add_of_le_of_nonneg le_rfl (by positivity))
          (le_add_of_nonneg_of_le (by positivity) le_rfl)) (by positivity)) (by positivity)
    have hbn := nsgdcvr_bias_noise_le (g0 := ‖gf w0‖) hσ hp1 hp2 hL hT1 (norm_nonneg _)
    dsimp only at hbn; rw [← h1θ_eq] at hbn
    have hR1_ge : 20 * σ ^ (p / (2 * p - 1)) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        2 * ‖gf w0‖ * (σ ^ (p / (2 * p - 1)) + σ ^ ((2 * p - 2) / (2 * p - 1))) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) ≤
        (20 * σ ^ (p / (2 * p - 1)) + 2 * ‖gf w0‖ * (σ ^ (p / (2 * p - 1)) +
          σ ^ ((2 * p - 2) / (2 * p - 1))) + σ ^ (p / 16)) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right
        (by linarith only [show 0 ≤ σ ^ (p / 16) by positivity]) (by positivity)
    linarith only [hbd, hdesc, hg0_term, hbn, hR1_ge, hnn3, hnn4, hnn6,
      show 0 ≤ (L * (f w0 - sInf (Set.range f)) + 16 * ‖gf w0‖ ^ ((2 - p) / 2) + 9) /
        Real.sqrt T by positivity]

end MainTheorem

end Papers.arxiv_2410_16561

end
