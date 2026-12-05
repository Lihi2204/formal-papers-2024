module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.CanonicalBiasLoss

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Canonical 2D Optimal-Bias Loss, Gradients, and Schur Hessian

This module formalizes, under standard Lean axioms, the optimal-bias reduced 2D canonical loss
`L(e, w) = L(e, w, b_*(e, w))` for a weight-tied single-layer ReLU transformer on a stationary
binary Markov chain, building on `CanonicalBiasLoss` and `PotentialPhi`. It establishes strict
convexity in the bias coordinate and closed-form optimal-bias evaluations, the Markovian logistic
loss rewrites and reduced 1D potential identity, real-analyticity away from `{w = 0}` and along the
coordinate slices, exact 2D gradient formulas, the `(0, w)` 2D Hessian and block Schur-complement
identity on `{θ | θ 1 ≠ 0 ∨ θ 0 = 0}`, and counterexamples showing non-differentiability of the
2D and 3D gradients along `{w = 0, e ≠ 0, e² ≠ eStar p q}`.

## Main declarations

- `strictConvexOn_canonicalLossBias_bias`, `convexOn_canonicalLossBias_bias`,
  `exp_optimalBias2D_sub_half_sq`, `optimalBias2D_of_eq_eStar`: bias convexity and optimal-bias
  evaluations for `canonicalLossBias` and `optimalBias2D`.
- `canonicalLoss`, `canonicalLoss_def`, `isMinOn_canonicalLossBias_optimalBias2D`,
  `isMinOn_canonicalLossBias_bias`, `canonicalLossBias_eq_canonicalLoss_iff`,
  `populationLoss_canonicalParams_optimalBias`, `canonicalLoss_eq_context_avg_logistic`,
  `canonicalLoss_eq_integral_compProd`, `canonicalLoss_eq_phi`: optimal-bias 2D canonical loss and
  its bridges to `canonicalLossBias`, `TransformerParams`, and `phi`.
- `analyticAt_canonicalLoss_of_ne_zero`, `analyticOnNhd_canonicalLoss_off_w_zero`,
  `analyticOnNhd_canonicalLoss_w_zero`, `analyticOnNhd_canonicalLoss_e_zero`,
  `differentiable_canonicalLoss`: real-analyticity and global differentiability of `canonicalLoss`.
- `hasGradientAt_canonicalLoss`, `piOne_mul_biasGradF1_add_biasGradF2_eq_zero`,
  `hasGradientAt_canonicalLoss_expect`: exact 2D gradient formulas.
- `hasFDerivAt_gradient_canonicalLoss_at_e_zero`, `hessianMatrix_canonicalLoss_at_e_zero`,
  `hessianMatrix_canonicalLoss_of_mem_gammaLocalMin_or_saddle`, `schurComplement2`,
  `schurComplement2_apply`, `schur_hessian_canonicalLoss`: `(0, w)` 2D Hessian and block
  Schur-complement Hessian identity on `{θ | θ 1 ≠ 0 ∨ θ 0 = 0}`.
- `not_differentiableAt_grad_canonicalLoss_w_zero`,
  `not_differentiableAt_grad_canonicalLossBiasReordered_w_zero`: counterexamples on `{w = 0}` for
  the unrestricted `ℝ²` Schur-Hessian claim.

## Source correspondence

- `arXiv:2406.03072v1`, `loss_wo_bias.tex` and `proofs_wo_bias.tex`.

## Formalization Notes

In `arXiv:2406.03072v1`, `loss_wo_bias.tex`, the block Schur-complement
Hessian formula `H(θ) = H_θθ - H_bθᵀ H_bb⁻¹ H_bθ` is stated for all `θ ∈ ℝ²`. Because
`w ↦ w |w|` fails to be twice differentiable at `w = 0`, at any `!₂[e, 0]` with `e ≠ 0` and
`e² ≠ eStar p q`, neither the 2D Hessian of `L(θ)` nor the 3D Hessian of `L(b_*(θ), θ)` exists
(`not_differentiableAt_grad_canonicalLoss_w_zero`,
`not_differentiableAt_grad_canonicalLossBiasReordered_w_zero`). On `{θ | θ 1 ≠ 0 ∨ θ 0 = 0}`,
which contains every `e = 0` critical locus (`{e = 0}`), both Hessians exist and satisfy the
Schur-complement identity verbatim (`schur_hessian_canonicalLoss`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private 2D calculus and analyticity helpers -/

section PrivateHelpers2D

private lemma hasDerivAt_mul_abs2D (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |w|) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] (fun t : ℝ ↦ -(t * t)) := by
      filter_upwards [eventually_lt_nhds hw] with t ht
      rw [abs_of_neg ht]
      ring
    have hneg : HasDerivAt (fun t : ℝ ↦ -(t * t)) (-(2 * w)) w :=
      ((hasDerivAt_id w).mul (hasDerivAt_id w)).neg.congr_deriv (by dsimp; ring)
    exact (hneg.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_neg hw]; ring)
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [abs_zero, mul_zero, sub_zero, smul_eq_mul, zero_add]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh ⊢
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 w] (fun t : ℝ ↦ t * t) := by
      filter_upwards [eventually_gt_nhds hw] with t ht
      rw [abs_of_pos ht]
    have hpos : HasDerivAt (fun t : ℝ ↦ t * t) (2 * w) w :=
      ((hasDerivAt_id w).mul (hasDerivAt_id w)).congr_deriv (by dsimp; ring)
    exact (hpos.congr_of_eventuallyEq hev).congr_deriv (by rw [abs_of_pos hw])

private lemma not_differentiableAt_abs_zero :
    ¬ DifferentiableAt ℝ (fun w : ℝ ↦ |w|) 0 := by
  intro h
  have hmin : IsLocalMin (fun w : ℝ ↦ |w|) 0 :=
    Filter.Eventually.of_forall fun w ↦ by simp
  have hd0 : HasDerivAt (fun w : ℝ ↦ |w|) 0 0 :=
    h.hasDerivAt.congr_deriv (hmin.hasDerivAt_eq_zero h.hasDerivAt)
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hd0
  have hle := Asymptotics.isLittleO_iff.mp hd0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Metric.eventually_nhds_iff_ball] at hle
  obtain ⟨r, hr, hball⟩ := hle
  have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have hr2 := hball (r / 2) hmem
  simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs,
    abs_of_pos (half_pos hr)] at hr2
  linarith

private lemma analyticAt_mul_abs2D {w : ℝ} (hw : w ≠ 0) :
    AnalyticAt ℝ (fun t : ℝ ↦ t * |t|) w := by
  rcases lt_or_gt_of_ne hw with h | h
  · have hev : (fun t : ℝ ↦ -(t * t)) =ᶠ[𝓝 w] (fun t : ℝ ↦ t * |t|) := by
      filter_upwards [eventually_lt_nhds h] with t ht
      rw [abs_of_neg ht]
      ring
    exact (analyticAt_id.mul analyticAt_id).neg.congr hev
  · have hev : (fun t : ℝ ↦ t * t) =ᶠ[𝓝 w] (fun t : ℝ ↦ t * |t|) := by
      filter_upwards [eventually_gt_nhds h] with t ht
      rw [abs_of_pos ht]
    exact (analyticAt_id.mul analyticAt_id).congr hev

private lemma analyticAt_abs2D {w : ℝ} (hw : w ≠ 0) :
    AnalyticAt ℝ (fun t : ℝ ↦ |t|) w := by
  rcases lt_or_gt_of_ne hw with h | h
  · have hev : (fun t : ℝ ↦ -t) =ᶠ[𝓝 w] (fun t : ℝ ↦ |t|) := by
      filter_upwards [eventually_lt_nhds h] with t ht
      rw [abs_of_neg ht]
    exact analyticAt_id.neg.congr hev
  · have hev : (fun t : ℝ ↦ t) =ᶠ[𝓝 w] (fun t : ℝ ↦ |t|) := by
      filter_upwards [eventually_gt_nhds h] with t ht
      rw [abs_of_pos ht]
    exact analyticAt_id.congr hev

private lemma analyticAt_sigmoid2D (z : ℝ) : AnalyticAt ℝ Real.sigmoid z := by
  have h : Real.sigmoid = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := funext Real.sigmoid_def
  rw [h]
  exact (analyticAt_const.add analyticAt_id.neg.rexp').inv (by dsimp; positivity)

private lemma hasFDerivAt_proj2D {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (v i : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_vec2_grad_of_coords {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} {c0 c1 : ℝ}
    (hf : HasFDerivAt f
      (c0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + c1 • EuclideanSpace.proj (𝕜 := ℝ) 1) θ) :
    HasGradientAt f !₂[c0, c1] θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma hasFDerivAt_E2D (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 ^ 2 * (1 + 2 * t 1 * |t 1|))
      ((2 * θ 0 * (1 + 2 * θ 1 * |θ 1|)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (4 * θ 0 ^ 2 * |θ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) θ := by
  have he : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 ^ 2)
      ((2 * θ 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) θ := by
    have hp := (hasFDerivAt_proj2D 0 θ).pow 2
    refine hp.congr_fderiv ?_
    ext v
    simp [smul_apply, smul_eq_mul]
  have hw : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * t 1 * |t 1|)
      ((4 * |θ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) θ := by
    have hma := ((hasDerivAt_mul_abs2D (θ 1)).comp_hasFDerivAt θ
      (hasFDerivAt_proj2D 1 θ)).const_mul 2 |>.const_add 1
    refine (hma.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    · ext v
      simp [smul_apply, smul_eq_mul]
      ring
    · simp only [Function.comp_def]
      ring
  have hprod := he.mul hw
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma hasFDerivAt_cont_mul_zero2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hg : ContinuousAt g x) (hf : HasFDerivAt f f' x) (hf0 : f x = 0) :
    HasFDerivAt (fun y ↦ g y * f y) (g x • f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hf' := hf
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf'
  simp only [hf0, sub_zero] at hf'
  have h1 : (fun h ↦ (g (x + h) - g x) * f (x + h)) =o[𝓝 0] (fun h ↦ h) := by
    have ht0 : Tendsto (fun h : E ↦ x + h) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
    have hgo : (fun h ↦ g (x + h) - g x) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have ht := (hg.tendsto.comp ht0).sub_const (g x)
      simpa using ht
    have hfO : (fun h ↦ f (x + h)) =O[𝓝 0] (fun h ↦ ‖h‖) := by
      have hsub := hf.isBigO_sub.comp_tendsto ht0
      simp only [Function.comp_def, hf0, sub_zero, add_sub_cancel_left] at hsub
      exact hsub.norm_right
    have hmul := hgo.mul_isBigO hfO
    simp only [one_mul] at hmul
    rwa [← Asymptotics.isLittleO_norm_right]
  have h2 : (fun h ↦ g x * (f (x + h) - f' h)) =o[𝓝 0] (fun h ↦ h) :=
    hf'.const_mul_left (g x)
  have heq : (fun h ↦ g (x + h) * f (x + h) - g x * f x - (g x • f') h) =
      fun h ↦ (g (x + h) - g x) * f (x + h) + g x * (f (x + h) - f' h) := by
    ext h
    simp only [hf0, mul_zero, sub_zero, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact h1.add h2

private lemma hasFDerivAt_E_sq_zero2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a e : E → ℝ} {e' : E →L[ℝ] ℝ} {x : E} (ha : ContinuousAt a x)
    (he : HasFDerivAt e e' x) (he0 : e x = 0) :
    HasFDerivAt (fun y ↦ a y * e y ^ 2) (0 : E →L[ℝ] ℝ) x := by
  have hae : ContinuousAt (fun y ↦ a y * e y) x := ha.mul he.continuousAt
  have h := hasFDerivAt_cont_mul_zero2D hae he he0
  have h0 : ((a x * e x) • e' : E →L[ℝ] ℝ) = 0 := by
    ext v
    simp [he0]
  rw [h0] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

private noncomputable def reorderedPerm :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 2 1)

private lemma reorderedPerm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    reorderedPerm v = !₂[v 1, v 2, v 0] := by
  ext k
  fin_cases k <;>
    simp [reorderedPerm, ContinuousLinearMap.smulRight_apply]

private lemma hasGradientAt_canonicalLossBiasReordered {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin 3)) :
    let E := u 1 ^ 2 * (1 + 2 * u 2 * |u 2|)
    let B := u 0 - u 1 ^ 2 / 2
    let dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    let dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    HasGradientAt (canonicalLossBiasReordered p q hp hq N)
      !₂[dB, (dE * (2 * (1 + 2 * u 2 * |u 2|)) - dB) * u 1, dE * (4 * u 1 ^ 2 * |u 2|)] u := by
  intro E B dE dB
  have hf : canonicalLossBiasReordered p q hp hq N =
      (canonicalLossBias p q hp hq N) ∘ reorderedPerm := by
    ext v
    rw [canonicalLossBiasReordered_def, Function.comp_apply, reorderedPerm_apply]
  have hgrad := hasGradientAt_canonicalLossBias_explicit hp hq hN (reorderedPerm u)
  have hPu : reorderedPerm u = !₂[u 1, u 2, u 0] := reorderedPerm_apply u
  have h0 : (reorderedPerm u) 0 = u 1 := by rw [hPu]; rfl
  have h1 : (reorderedPerm u) 1 = u 2 := by rw [hPu]; rfl
  have h2 : (reorderedPerm u) 2 = u 0 := by rw [hPu]; rfl
  have hcomp := hgrad.hasFDerivAt.comp u reorderedPerm.hasFDerivAt
  rw [← hf] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    h0, h1, h2, reorderedPerm_apply v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [E, B, dE, dB]
  ring

end PrivateHelpers2D

/-! ### Canonical 2D optimal-bias loss, analyticity, and gradients -/

section CanonicalLoss2D

/-- Strict convexity of `b ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]` on `ℝ`. -/
theorem strictConvexOn_canonicalLossBias_bias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (fun b : ℝ ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]) := by
  have hfn : (fun b : ℝ ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]) =
      fun b ↦ psi p q (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) (b - θ 0 ^ 2 / 2) := by
    ext b
    rw [canonicalLossBias_eq_psi hp hq hN]
    rfl
  rw [hfn]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hne : x - θ 0 ^ 2 / 2 ≠ y - θ 0 ^ 2 / 2 := fun h ↦ hxy (by linarith)
  have hconv := (strictConvexOn_psi_shift hp hq (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))).2
    (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
  have hcomb : a • (x - θ 0 ^ 2 / 2) + b • (y - θ 0 ^ 2 / 2) =
      (a • x + b • y) - θ 0 ^ 2 / 2 := by
    simp only [smul_eq_mul]
    linear_combination -(θ 0 ^ 2 / 2) * hab
  rwa [hcomb] at hconv

/-- Convexity of `b ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]` on `ℝ`. -/
theorem convexOn_canonicalLossBias_bias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun b : ℝ ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]) :=
  (strictConvexOn_canonicalLossBias_bias hp hq hN θ).convexOn

/-- Exponential form of the optimal shifted 2D bias `exp(b_*(e, w) - e^2 / 2)`. -/
theorem exp_optimalBias2D_sub_half_sq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w : ℝ) :
    Real.exp (optimalBias2D p q e w - e ^ 2 / 2) =
      expOptimalShift p q (e ^ 2 * (1 + 2 * w * |w|)) := by
  rw [optimalBias2D_sub_half_sq, exp_optimalShift hp hq]

/-- Evaluation of the optimal shifted 2D bias when `e^2 (1 + 2 w |w|) = eStar p q`. -/
theorem optimalBias2D_of_eq_eStar {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {e w : ℝ}
    (h : e ^ 2 * (1 + 2 * w * |w|) = eStar p q) :
    optimalBias2D p q e w - e ^ 2 / 2 = Real.log (p / (1 - p)) := by
  rw [eStar_def] at h
  exact optimalBias2D_target hp hq h

/-- Canonical 2D optimal-bias loss `L(e, w) = L(e, w, b_*(e, w))` on `EuclideanSpace ℝ (Fin 2)`
(`0 ↦ e`, `1 ↦ w`). -/
noncomputable def canonicalLoss (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  canonicalLossBias p q hp hq N !₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)]

/-- Unfolding identity for `canonicalLoss`. -/
theorem canonicalLoss_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    canonicalLoss p q hp hq N θ =
      canonicalLossBias p q hp hq N !₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] :=
  rfl

/-- `optimalBias2D p q (θ 0) (θ 1)` minimizes `b ↦ canonicalLossBias ... !₂[θ 0, θ 1, b]`. -/
theorem isMinOn_canonicalLossBias_optimalBias2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    canonicalLoss p q hp hq N θ ≤ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b] := by
  rw [canonicalLoss_def, canonicalLossBias_eq_psi hp hq hN, canonicalLossBias_eq_psi hp hq hN]
  have h1 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 := rfl
  have h2 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 := rfl
  have h3 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 2 =
      optimalBias2D p q (θ 0) (θ 1) := rfl
  have h4 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 := rfl
  have h5 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 := rfl
  have h6 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 2 = b := rfl
  rw [h1, h2, h3, h4, h5, h6, optimalBias2D_sub_half_sq]
  exact isMinOn_psi_optimalShift hp hq _ (Set.mem_univ _)

/-- `IsMinOn` formulation of bias optimality for `optimalBias2D`. -/
theorem isMinOn_canonicalLossBias_bias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (fun b : ℝ ↦ canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b]) Set.univ
      (optimalBias2D p q (θ 0) (θ 1)) :=
  fun b _ ↦ isMinOn_canonicalLossBias_optimalBias2D hp hq hN θ b

/-- Uniqueness of the optimal bias in `canonicalLossBias`. -/
theorem canonicalLossBias_eq_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    canonicalLossBias p q hp hq N !₂[θ 0, θ 1, b] = canonicalLoss p q hp hq N θ ↔
      b = optimalBias2D p q (θ 0) (θ 1) := by
  rw [canonicalLoss_def, canonicalLossBias_eq_psi hp hq hN, canonicalLossBias_eq_psi hp hq hN]
  have h1 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 := rfl
  have h2 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 := rfl
  have h3 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 2 =
      optimalBias2D p q (θ 0) (θ 1) := rfl
  have h4 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 := rfl
  have h5 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 := rfl
  have h6 : (!₂[θ 0, θ 1, b] : EuclideanSpace ℝ (Fin 3)) 2 = b := rfl
  rw [h1, h2, h3, h4, h5, h6, optimalBias2D_sub_half_sq, psi_eq_optimalShift_iff hp hq]
  rw [← optimalBias2D_sub_half_sq p q (θ 0) (θ 1)]
  constructor <;> intro h <;> linarith

/-- Forward-pass population loss bridge at optimal bias for `0 ≤ e`. -/
theorem populationLoss_canonicalParams_optimalBias {d N : ℕ} (hd : 1 ≤ d) (p q : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {e : ℝ} (he : 0 ≤ e) (w : ℝ) :
    populationLoss p q hp hq (canonicalParams d N hd e w (optimalBias2D p q e w)) =
      canonicalLoss p q hp hq N !₂[e, w] := by
  rw [populationLoss_canonicalParams hd p q hp hq he w (optimalBias2D p q e w), canonicalLoss_def]
  rfl

/-- Context-averaged logistic-loss rewrite of `canonicalLoss` under `markovPathLaw`. -/
theorem canonicalLoss_eq_context_avg_logistic (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) :
    canonicalLoss p q hp hq N θ = (1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
      logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
        canonicalLogitBias (θ 0) (θ 1) (optimalBias2D p q (θ 0) (θ 1)) (ω n.1))
      ∂(markovPathLaw p q hp hq) :=
  rfl

/-- Expectation rewrite of `canonicalLoss` under `stationaryMeasure ⊗ₘ binaryMarkovKernel`. -/
theorem canonicalLoss_eq_integral_compProd {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    canonicalLoss p q hp hq N θ =
      ∫ xy : Fin 2 × Fin 2,
        logisticLoss ((2 * (xy.2.val : ℝ) - 1) *
          canonicalLogitBias (θ 0) (θ 1) (optimalBias2D p q (θ 0) (θ 1)) xy.1)
        ∂((stationaryMeasure p q hp hq) ⊗ₘ (binaryMarkovKernel p q hp hq)) := by
  rw [canonicalLoss_def, canonicalLossBias_eq_integral_compProd hp hq hN]
  rfl

/-- Reduced 1D potential identity
`canonicalLoss ... θ = phi p q (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))`. -/
theorem canonicalLoss_eq_phi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    canonicalLoss p q hp hq N θ = phi p q (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) := by
  rw [canonicalLoss_def, canonicalLossBias_eq_psi hp hq hN]
  have h1 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 := rfl
  have h2 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 := rfl
  have h3 : (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 2 =
      optimalBias2D p q (θ 0) (θ 1) := rfl
  rw [h1, h2, h3, optimalBias2D_sub_half_sq, ← phi_def]

/-- `canonicalLoss` is real-analytic at every point `(e, w)` with `w ≠ 0`. -/
theorem analyticAt_canonicalLoss_of_ne_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ 1 ≠ 0) :
    AnalyticAt ℝ (canonicalLoss p q hp hq N) θ := by
  have hfn : canonicalLoss p q hp hq N =
      fun t : EuclideanSpace ℝ (Fin 2) ↦ phi p q (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)) :=
    funext (canonicalLoss_eq_phi hp hq hN)
  rw [hfn]
  have hp0 : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 0 : ℝ)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt θ
  have hp1 : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 1 : ℝ)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt θ
  have hw_comp : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 * |t 1|) θ :=
    (analyticAt_mul_abs2D hθ).comp_of_eq hp1 rfl
  have hE : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
      t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)) θ := by
    have hmul : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * (t 1 * |t 1|)) θ :=
      analyticAt_const.add (analyticAt_const.mul hw_comp)
    refine ((hp0.pow 2).mul hmul).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    ring
  exact (analyticOnNhd_phi hp hq _ (Set.mem_univ _)).comp_of_eq hE rfl

/-- `canonicalLoss` is real-analytic on the open set `{θ : ℝ² | θ 1 ≠ 0}`. -/
theorem analyticOnNhd_canonicalLoss_off_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℝ (canonicalLoss p q hp hq N) {θ : EuclideanSpace ℝ (Fin 2) | θ 1 ≠ 0} :=
  fun _ hθ ↦ analyticAt_canonicalLoss_of_ne_zero hp hq hN hθ

/-- Along the `w = 0` slice, `e ↦ canonicalLoss ... !₂[e, 0]` is real-analytic on `ℝ`. -/
theorem analyticOnNhd_canonicalLoss_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℝ (fun e : ℝ ↦ canonicalLoss p q hp hq N !₂[e, 0]) Set.univ := by
  intro e _
  have hfn : (fun t : ℝ ↦ canonicalLoss p q hp hq N !₂[t, 0]) = fun t ↦ phi p q (t ^ 2) := by
    ext t
    rw [canonicalLoss_eq_phi hp hq hN]
    have h0 : (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) 0 = t := rfl
    have h1 : (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [h0, h1]
    simp
  rw [hfn]
  exact (analyticOnNhd_phi hp hq _ (Set.mem_univ _)).comp (analyticAt_id.pow 2)

/-- Along the `e = 0` axis, `w ↦ canonicalLoss ... !₂[0, w]` is constant and real-analytic on
`ℝ`. -/
theorem analyticOnNhd_canonicalLoss_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℝ (fun w : ℝ ↦ canonicalLoss p q hp hq N !₂[0, w]) Set.univ := by
  intro w _
  have hfn : (fun t : ℝ ↦ canonicalLoss p q hp hq N !₂[0, t]) = fun _ ↦ marginalEntropy p q := by
    ext t
    rw [canonicalLoss_eq_phi hp hq hN]
    have h0 : (!₂[0, t] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h0, ← phi_zero_eq_marginalEntropy hp hq]
    simp
  rw [hfn]
  exact analyticAt_const

/-- Exact 2D gradient of `canonicalLoss` at every point `θ ∈ ℝ²`. -/
theorem hasGradientAt_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (canonicalLoss p q hp hq N)
      ((deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))) •
        !₂[2 * (1 + 2 * θ 1 * |θ 1|) * θ 0, 4 * θ 0 ^ 2 * |θ 1|]) θ := by
  have hfn : canonicalLoss p q hp hq N =
      fun t : EuclideanSpace ℝ (Fin 2) ↦ phi p q (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)) :=
    funext (canonicalLoss_eq_phi hp hq hN)
  rw [hfn]
  set E := θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)
  have hphi : HasDerivAt (phi p q) (deriv (phi p q) E) E := by
    rw [deriv_phi hp hq E]
    exact hasDerivAt_phi hp hq E
  have hcomp := hphi.comp_hasFDerivAt θ (hasFDerivAt_E2D θ)
  have hgrad := hasFDerivAt_vec2_grad_of_coords
    (f := fun t ↦ phi p q (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)))
    (θ := θ) (c0 := deriv (phi p q) E * (2 * (1 + 2 * θ 1 * |θ 1|) * θ 0))
    (c1 := deriv (phi p q) E * (4 * θ 0 ^ 2 * |θ 1|))
    (by
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [smul_apply, add_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring)
  convert hgrad using 1
  ext i
  fin_cases i <;> simp [E]

/-- `canonicalLoss` is Fréchet differentiable everywhere on `ℝ²` (including `w = 0`). -/
theorem differentiable_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    Differentiable ℝ (canonicalLoss p q hp hq N) :=
  fun θ ↦ (hasGradientAt_canonicalLoss hp hq hN θ).differentiableAt

/-- Stationarity relation `π₁ f₁ + f₂ = 0` at `b = optimalBias2D p q e w`. -/
theorem piOne_mul_biasGradF1_add_biasGradF2_eq_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w : ℝ) :
    piOne p q * biasGradF1 p q e w (optimalBias2D p q e w) +
        biasGradF2 p e (optimalBias2D p q e w) = 0 := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hpi : piZero p q + piOne p q = 1 := piZero_add_piOne hpq
  have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq (e ^ 2 * (1 + 2 * w * |w|))
  rw [deriv_psi_shift, ← optimalBias2D_sub_half_sq p q e w] at hopt
  rw [biasGradF1_def, biasGradF2_def]
  have harg : 2 * e ^ 2 * w * |w| + optimalBias2D p q e w + e ^ 2 / 2 =
      e ^ 2 * (1 + 2 * w * |w|) + (optimalBias2D p q e w - e ^ 2 / 2) := by ring
  rw [harg]
  linear_combination hopt - (Real.sigmoid (optimalBias2D p q e w - e ^ 2 / 2) - p) * hpi

/-- Exact 2D gradient of `canonicalLoss` expressed via the stationary Bernoulli expectation of
`biasGradF1` and `biasGradF2` evaluated at `optimalBias2D`. -/
theorem hasGradientAt_canonicalLoss_expect {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    let bStar := optimalBias2D p q (θ 0) (θ 1)
    let f1 := biasGradF1 p q (θ 0) (θ 1) bStar
    let f2 := biasGradF2 p (θ 0) bStar
    HasGradientAt (canonicalLoss p q hp hq N)
      !₂[(∫ x : Fin 2, (f1 * (x.val : ℝ) + f2) * (x.val : ℝ)
            ∂(stationaryMeasure p q hp hq)) * (2 * (1 + 2 * θ 1 * |θ 1|) * θ 0),
        (∫ x : Fin 2, (f1 * (x.val : ℝ) + f2) * (x.val : ℝ)
            ∂(stationaryMeasure p q hp hq)) * (4 * θ 0 ^ 2 * |θ 1|)] θ := by
  intro bStar f1 f2
  set E := θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)
  set B := optimalShift p q E
  have hB : bStar - θ 0 ^ 2 / 2 = B := optimalBias2D_sub_half_sq p q (θ 0) (θ 1)
  have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq E
  rw [deriv_psi_shift] at hopt
  have hint : ∫ x : Fin 2, (f1 * (x.val : ℝ) + f2) * (x.val : ℝ) ∂(stationaryMeasure p q hp hq) =
      deriv (phi p q) E := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp only [smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
      Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add,
      Fin.val_one, Nat.cast_one, mul_one, ← piOne_def]
    dsimp only [f1, f2]
    rw [biasGradF1_def, biasGradF2_def]
    have harg : 2 * θ 0 ^ 2 * θ 1 * |θ 1| + bStar + θ 0 ^ 2 / 2 = E + B := by
      rw [← hB]
      dsimp only [E]
      ring
    rw [harg, hB, deriv_phi hp hq E]
    linear_combination hopt
  rw [hint]
  convert hasGradientAt_canonicalLoss hp hq hN θ using 1
  ext i
  fin_cases i <;> simp [E]

end CanonicalLoss2D

/-! ### 2D Hessian at `e = 0`, Schur complement identity, and `w = 0` counterexamples -/

section CanonicalLossHessian

/-- Hessian of `canonicalLoss` at `!₂[0, w]` for all `w : ℝ` (including `w = 0`): the gradient is
Fréchet differentiable with diagonal derivative `π₀ π₁ diag(2 (p + q - 1)(1 + 2 w |w|), 0)`. -/
theorem hasFDerivAt_gradient_canonicalLoss_at_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (w : ℝ) :
    HasFDerivAt (gradient (canonicalLoss p q hp hq N))
      (Matrix.toEuclideanLin ((piZero p q * piOne p q) •
        Matrix.diagonal ![2 * (p + q - 1) * (1 + 2 * w * |w|), 0])).toContinuousLinearMap
      !₂[0, w] := by
  set θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, w]
  have hgrad_fun : gradient (canonicalLoss p q hp hq N) = fun θ ↦
      WithLp.toLp 2 ![
        deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (2 * (1 + 2 * θ 1 * |θ 1|)) * θ 0,
        deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (4 * |θ 1|) * θ 0 ^ 2] := by
    ext θ i
    rw [(hasGradientAt_canonicalLoss hp hq hN θ).gradient]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      change deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) *
          (2 * (1 + 2 * θ 1 * |θ 1|) * θ 0) = _
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      change deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (4 * θ 0 ^ 2 * |θ 1|) = _
      ring
  rw [hgrad_fun, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp only [hasFDerivWithinAt_univ]
  have h0 : θ₀ 0 = 0 := rfl
  have h1 : θ₀ 1 = w := rfl
  have hcE : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) θ₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.pow 2).mul
      (continuousAt_const.add ((continuousAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs))
  have hc_dphi : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))) θ₀ :=
    (hasDerivAt_deriv_phi hp hq _).continuousAt.comp hcE
  have hdiag : ∀ (d : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i)
        ((Matrix.toEuclideanLin
          ((piZero p q * piOne p q) • Matrix.diagonal d)).toContinuousLinearMap v) =
        (piZero p q * piOne p q) * (d i * v i) := by
    intro d v i
    change ((Matrix.toEuclideanLin ((piZero p q * piOne p q) • Matrix.diagonal d)) v) i = _
    rw [Matrix.toLpLin_apply]
    simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  intro i
  fin_cases i
  · set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (2 * (1 + 2 * θ 1 * |θ 1|))
    have hg_cont : ContinuousAt g θ₀ :=
      hc_dphi.mul (continuousAt_const.mul (continuousAt_const.add ((continuousAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs)))
    have hg0 : g θ₀ = piZero p q * piOne p q * (2 * (p + q - 1) * (1 + 2 * w * |w|)) := by
      dsimp only [g]
      rw [h0, h1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        deriv_phi_zero hp hq]
      ring
    have hfd := hasFDerivAt_cont_mul_zero2D hg_cont (hasFDerivAt_proj2D 0 θ₀) h0
    rw [hg0] at hfd
    refine (hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
      simp only [Fin.zero_eta, Matrix.cons_val_zero, g])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag]
    have hidx : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [hidx]
    simp only [Matrix.cons_val_zero, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  · set a : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦
      deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)) * (4 * |θ 1|)
    have ha_cont : ContinuousAt a θ₀ :=
      hc_dphi.mul (continuousAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs)
    have hfd := hasFDerivAt_E_sq_zero2D ha_cont (hasFDerivAt_proj2D 0 θ₀) h0
    refine (hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, a])).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag]
    have hidx : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    have hval : ![2 * (p + q - 1) * (1 + 2 * w * |w|), 0] 1 = 0 := rfl
    rw [hidx, hval]
    simp only [zero_apply, zero_mul, mul_zero]

/-- Matrix representation of the 2D Hessian of `canonicalLoss` at `!₂[0, w]` for all `w : ℝ`. -/
theorem hessianMatrix_canonicalLoss_at_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (w : ℝ) :
    Matrix.toEuclideanLin.symm
        (fderiv ℝ (gradient (canonicalLoss p q hp hq N)) !₂[0, w]).toLinearMap =
      (piZero p q * piOne p q) • Matrix.diagonal ![2 * (p + q - 1) * (1 + 2 * w * |w|), 0] := by
  rw [(hasFDerivAt_gradient_canonicalLoss_at_e_zero hp hq hN w).fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

/-- 2D Hessian of `canonicalLoss` at `!₂[γ 0, γ 1]` for any `γ ∈ gammaLocalMinSet p q ∪
gammaSaddleSet p q`. -/
theorem hessianMatrix_canonicalLoss_of_mem_gammaLocalMin_or_saddle {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)}
    (hγ : γ ∈ gammaLocalMinSet p q ∪ gammaSaddleSet p q) :
    Matrix.toEuclideanLin.symm
        (fderiv ℝ (gradient (canonicalLoss p q hp hq N)) !₂[γ 0, γ 1]).toLinearMap =
      (piZero p q * piOne p q) •
        Matrix.diagonal ![2 * (p + q - 1) * (1 + 2 * γ 1 * |γ 1|), 0] := by
  have he0 : γ 0 = 0 := hγ.elim (fun h ↦ h.1) (fun h ↦ h.1)
  rw [he0]
  exact hessianMatrix_canonicalLoss_at_e_zero hp hq hN (γ 1)

/-- Block Schur complement `H_θθ - H_bθᵀ H_bb⁻¹ H_bθ` of a `3 × 3` Hessian matrix in `(b, e, w)`
coordinates. -/
noncomputable def schurComplement2 (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ H i.succ j.succ - H i.succ 0 * (H 0 0)⁻¹ * H 0 j.succ

/-- Entrywise unfolding identity for `schurComplement2`. -/
theorem schurComplement2_apply (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 2) :
    schurComplement2 H i j = H i.succ j.succ - H i.succ 0 * (H 0 0)⁻¹ * H 0 j.succ :=
  rfl

private lemma analyticAt_gradient_canonicalLossBiasReordered_of_w_ne_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u 2 ≠ 0) :
    AnalyticAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u := by
  have hp0 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 0 : ℝ)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt u
  have hp1 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 1 : ℝ)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt u
  have hp2 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v 2 : ℝ)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).analyticAt u
  have hB : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 - v 1 ^ 2 / 2) u :=
    hp0.sub ((hp1.pow 2).div_const (c := 2))
  have hw_mul : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 * |v 2|) u :=
    (analyticAt_mul_abs2D hu).comp_of_eq hp2 rfl
  have h12w : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * v 2 * |v 2|) u := by
    have hmul : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * (v 2 * |v 2|)) u :=
      analyticAt_const.add (analyticAt_const.mul hw_mul)
    refine hmul.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    ring
  have hE : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      v 1 ^ 2 * (1 + 2 * v 2 * |v 2|)) u :=
    (hp1.pow 2).mul h12w
  have hsB : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.sigmoid (v 0 - v 1 ^ 2 / 2)) u :=
    (analyticAt_sigmoid2D _).comp_of_eq hB rfl
  have hsEB : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      Real.sigmoid (v 1 ^ 2 * (1 + 2 * v 2 * |v 2|) + (v 0 - v 1 ^ 2 / 2))) u :=
    (analyticAt_sigmoid2D _).comp_of_eq (hE.add hB) rfl
  have habs : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦ |v 2|) u :=
    (analyticAt_abs2D hu).comp_of_eq hp2 rfl
  have hc0 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      piZero p q * Real.sigmoid (v 0 - v 1 ^ 2 / 2) +
        piOne p q * Real.sigmoid (v 1 ^ 2 * (1 + 2 * v 2 * |v 2|) + (v 0 - v 1 ^ 2 / 2)) -
        piOne p q) u :=
    ((analyticAt_const.mul hsB).add (analyticAt_const.mul hsEB)).sub analyticAt_const
  have hc1 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (piOne p q * (Real.sigmoid (v 1 ^ 2 * (1 + 2 * v 2 * |v 2|) +
          (v 0 - v 1 ^ 2 / 2)) - (1 - q)) * (2 * (1 + 2 * v 2 * |v 2|)) -
        (piZero p q * Real.sigmoid (v 0 - v 1 ^ 2 / 2) +
          piOne p q * Real.sigmoid (v 1 ^ 2 * (1 + 2 * v 2 * |v 2|) +
          (v 0 - v 1 ^ 2 / 2)) - piOne p q)) * v 1) u :=
    ((((analyticAt_const.mul (hsEB.sub analyticAt_const)).mul
      (analyticAt_const.mul h12w)).sub hc0).mul hp1)
  have hc2 : AnalyticAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (piOne p q * (Real.sigmoid (v 1 ^ 2 * (1 + 2 * v 2 * |v 2|) +
          (v 0 - v 1 ^ 2 / 2)) - (1 - q))) * (4 * v 1 ^ 2 * |v 2|)) u :=
    (analyticAt_const.mul (hsEB.sub analyticAt_const)).mul
      ((analyticAt_const.mul (hp1.pow 2)).mul habs)
  have hsum := ((hc0.smul (analyticAt_const (v := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).add
    (hc1.smul (analyticAt_const (v := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))))).add
    (hc2.smul (analyticAt_const (v := EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))
  refine hsum.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  ext i
  rw [(hasGradientAt_canonicalLossBiasReordered hp hq hN v).gradient]
  fin_cases i <;> simp

/-- Schur complement Hessian identity on the smooth locus `{θ : ℝ² | θ 1 ≠ 0 ∨ θ 0 = 0}`:
at `u₀ = !₂[optimalBias2D p q (θ 0) (θ 1), θ 0, θ 1]`, both `gradient (canonicalLoss ...)` at `θ`
and `gradient (canonicalLossBiasReordered ...)` at `u₀` are Fréchet differentiable, `H_bb > 0`,
and the 2D Hessian equals `H_θθ - H_bθᵀ H_bb⁻¹ H_bθ`. -/
theorem schur_hessian_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ 1 ≠ 0 ∨ θ 0 = 0) :
    let u₀ : EuclideanSpace ℝ (Fin 3) := !₂[optimalBias2D p q (θ 0) (θ 1), θ 0, θ 1]
    let H3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm
      (fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀).toLinearMap
    let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.toEuclideanLin.symm
      (fderiv ℝ (gradient (canonicalLoss p q hp hq N)) θ).toLinearMap
    DifferentiableAt ℝ (gradient (canonicalLoss p q hp hq N)) θ ∧
      DifferentiableAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀ ∧
      0 < H3 0 0 ∧ H2 = schurComplement2 H3 := by
  rcases hθ with hw | he
  · intro u₀ H3 H2
    have hgrad3_an : AnalyticAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀ :=
      analyticAt_gradient_canonicalLossBiasReordered_of_w_ne_zero hp hq hN hw
    have hgrad3_diff : DifferentiableAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀ :=
      hgrad3_an.differentiableAt
    have hE_an : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
        t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)) θ := by
      have hp0 : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 0 : ℝ)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt θ
      have hp1 : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 1 : ℝ)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt θ
      have hw_comp : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 * |t 1|) θ :=
        (analyticAt_mul_abs2D hw).comp_of_eq hp1 rfl
      have hmul : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * (t 1 * |t 1|)) θ :=
        analyticAt_const.add (analyticAt_const.mul hw_comp)
      refine ((hp0.pow 2).mul hmul).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.pow_apply]
      ring
    have hb_an : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
        optimalBias2D p q (t 0) (t 1)) θ := by
      have hp0 : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 0 : ℝ)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt θ
      have hshift : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
          optimalShift p q (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|))) θ :=
        (analyticOnNhd_optimalShift hp hq _ (Set.mem_univ _)).comp_of_eq hE_an rfl
      have hhalf : AnalyticAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 ^ 2 / 2) θ :=
        (hp0.pow 2).div_const (c := 2)
      refine (hshift.add hhalf).congr (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Pi.add_apply, ← optimalBias2D_def]
    have hb_diff : DifferentiableAt ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
        optimalBias2D p q (t 0) (t 1)) θ := hb_an.differentiableAt
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ !₂[optimalBias2D p q (t 0) (t 1), t 0, t 1]
    have hgrad0 : ∀ t : EuclideanSpace ℝ (Fin 2),
        (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) 0 = 0 := by
      intro t
      rw [(hasGradientAt_canonicalLossBiasReordered hp hq hN (g t)).gradient]
      have hg0 : (g t) 0 = optimalBias2D p q (t 0) (t 1) := rfl
      have hg1 : (g t) 1 = t 0 := rfl
      have hg2 : (g t) 2 = t 1 := rfl
      simp only [Matrix.cons_val_zero, hg0, hg1, hg2]
      have hst := piZero_mul_p_add_piOne_mul_one_sub_q (add_pos hp.1 hq.1).ne'
      have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|))
      rw [deriv_psi_shift, ← optimalBias2D_sub_half_sq p q (t 0) (t 1)] at hopt
      linarith
    have hcomp_grad : ∀ (t : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) i.succ =
          gradient (canonicalLoss p q hp hq N) t i := by
      intro t i
      rw [(hasGradientAt_canonicalLossBiasReordered hp hq hN (g t)).gradient,
        (hasGradientAt_canonicalLoss hp hq hN t).gradient]
      have hg0 : (g t) 0 = optimalBias2D p q (t 0) (t 1) := rfl
      have hg1 : (g t) 1 = t 0 := rfl
      have hg2 : (g t) 2 = t 1 := rfl
      have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|))
      rw [deriv_psi_shift, ← optimalBias2D_sub_half_sq p q (t 0) (t 1)] at hopt
      have hdB0 : piZero p q * Real.sigmoid (optimalBias2D p q (t 0) (t 1) - t 0 ^ 2 / 2) +
          piOne p q * Real.sigmoid (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|) +
            (optimalBias2D p q (t 0) (t 1) - t 0 ^ 2 / 2)) - piOne p q = 0 := by
        have hst := piZero_mul_p_add_piOne_mul_one_sub_q (add_pos hp.1 hq.1).ne'
        linarith
      have hdphi : deriv (phi p q) (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|)) =
          piOne p q * (Real.sigmoid (t 0 ^ 2 * (1 + 2 * t 1 * |t 1|) +
            (optimalBias2D p q (t 0) (t 1) - t 0 ^ 2 / 2)) - (1 - q)) := by
        rw [deriv_phi hp hq, ← optimalBias2D_sub_half_sq]
        linarith
      fin_cases i
      · simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          PiLp.smul_apply, smul_eq_mul, hg0, hg1, hg2, hdB0, sub_zero, hdphi]
        ring
      · simp only [Fin.mk_one, Fin.succ_one_eq_two, Matrix.cons_val, Matrix.cons_val_one,
          Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, hg0, hg1, hg2, hdphi]
    let dg : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ optimalBias2D p q (t 0) (t 1)) θ).smulRight
        (EuclideanSpace.single 0 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 2 1)
    have hg_der : HasFDerivAt g dg θ := by
      have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := θ)
      have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := θ)
      have hfd_b := hb_diff.hasFDerivAt
      have h0 : g = fun t ↦ WithLp.toLp 2 ![optimalBias2D p q (t 0) (t 1), t 0, t 1] := rfl
      rw [h0, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      simp only [hasFDerivWithinAt_univ]
      intro k
      fin_cases k
      · refine hfd_b.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [dg, ContinuousLinearMap.smulRight_apply]
      · refine hp0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [dg, ContinuousLinearMap.smulRight_apply]
      · refine hp1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [dg, ContinuousLinearMap.smulRight_apply]
    have hg_diff : DifferentiableAt ℝ g θ := hg_der.differentiableAt
    have hgrad2_diff : DifferentiableAt ℝ (gradient (canonicalLoss p q hp hq N)) θ := by
      have hrel : gradient (canonicalLoss p q hp hq N) = fun t ↦
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![
            (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) 1,
            (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) 2] := by
        ext t i
        fin_cases i
        · exact (hcomp_grad t 0).symm
        · exact (hcomp_grad t 1).symm
      rw [hrel]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp θ ?_
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt.comp (g θ) hgrad3_diff).comp
          θ hg_diff
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt.comp (g θ) hgrad3_diff).comp
          θ hg_diff
    have hH3_00 : 0 < H3 0 0 := by
      have hslice : HasDerivAt (fun b : ℝ ↦
          (gradient (canonicalLossBiasReordered p q hp hq N) !₂[b, θ 0, θ 1]) 0)
          (H3 0 0) (optimalBias2D p q (θ 0) (θ 1)) := by
        have hline : HasDerivAt (fun b : ℝ ↦ (!₂[b, θ 0, θ 1] : EuclideanSpace ℝ (Fin 3)))
            (EuclideanSpace.single 0 1) (optimalBias2D p q (θ 0) (θ 1)) := by
          rw [hasDerivAt_iff_hasFDerivAt]
          have hpi : HasFDerivAt (fun b : ℝ ↦ WithLp.toLp 2 ![b, θ 0, θ 1])
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1))
              (optimalBias2D p q (θ 0) (θ 1)) := by
            rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
            simp only [hasFDerivWithinAt_univ]
            intro k
            fin_cases k
            · refine (hasDerivAt_id _).hasFDerivAt.congr_fderiv
                (ContinuousLinearMap.ext fun c ↦ ?_)
              simp [ContinuousLinearMap.smulRight_apply]
            · refine (hasDerivAt_const _ _).hasFDerivAt.congr_fderiv
                (ContinuousLinearMap.ext fun c ↦ ?_)
              simp [ContinuousLinearMap.smulRight_apply]
            · refine (hasDerivAt_const _ _).hasFDerivAt.congr_fderiv
                (ContinuousLinearMap.ext fun c ↦ ?_)
              simp [ContinuousLinearMap.smulRight_apply]
          exact hpi
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt
          (optimalBias2D p q (θ 0) (θ 1)) (hgrad3_diff.hasFDerivAt.comp_hasDerivAt _ hline)
        refine hcomp.congr_deriv ?_
        simp only [EuclideanSpace.coe_proj]
        change (fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀
            (EuclideanSpace.single 0 1)) 0 = H3 0 0
        have hsymm : Matrix.toEuclideanLin H3 = (fderiv ℝ
            (gradient (canonicalLossBiasReordered p q hp hq N)) u₀).toLinearMap :=
          Matrix.toEuclideanLin.apply_symm_apply _
        change ((fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀).toLinearMap
            (EuclideanSpace.single 0 1)) 0 = H3 0 0
        rw [← hsymm, Matrix.toLpLin_apply]
        simp [Matrix.mulVec, dotProduct]
      have hval : (fun b : ℝ ↦
          (gradient (canonicalLossBiasReordered p q hp hq N) !₂[b, θ 0, θ 1]) 0) =
          fun b ↦ piZero p q * Real.sigmoid (b - θ 0 ^ 2 / 2) +
            piOne p q * Real.sigmoid (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) + (b - θ 0 ^ 2 / 2)) -
            piOne p q := by
        ext b
        rw [(hasGradientAt_canonicalLossBiasReordered hp hq hN !₂[b, θ 0, θ 1]).gradient]
        rfl
      have hderiv_val : HasDerivAt (fun b : ℝ ↦
          piZero p q * Real.sigmoid (b - θ 0 ^ 2 / 2) +
            piOne p q * Real.sigmoid (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) + (b - θ 0 ^ 2 / 2)) -
            piOne p q)
          (piZero p q * (Real.sigmoid (optimalBias2D p q (θ 0) (θ 1) - θ 0 ^ 2 / 2) *
            (1 - Real.sigmoid (optimalBias2D p q (θ 0) (θ 1) - θ 0 ^ 2 / 2))) +
          piOne p q * (Real.sigmoid (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) +
            (optimalBias2D p q (θ 0) (θ 1) - θ 0 ^ 2 / 2)) *
            (1 - Real.sigmoid (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) +
              (optimalBias2D p q (θ 0) (θ 1) - θ 0 ^ 2 / 2)))))
          (optimalBias2D p q (θ 0) (θ 1)) := by
        set b₀ := optimalBias2D p q (θ 0) (θ 1)
        set cB := θ 0 ^ 2 / 2
        set cE := θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)
        have hs1 := ((Real.hasDerivAt_sigmoid (b₀ - cB)).comp b₀
          ((hasDerivAt_id b₀).sub_const cB)).congr_deriv (mul_one _)
        have hs2 := ((Real.hasDerivAt_sigmoid (cE + (b₀ - cB))).comp b₀
          (((hasDerivAt_id b₀).sub_const cB).const_add cE)).congr_deriv (mul_one _)
        exact ((hs1.const_mul (piZero p q)).add (hs2.const_mul (piOne p q))).sub_const (piOne p q)
      rw [hval] at hslice
      rw [hslice.unique hderiv_val]
      exact add_pos (mul_pos (piZero_pos hp hq) (mul_pos (Real.sigmoid_pos _)
        (sub_pos.mpr (Real.sigmoid_lt_one _))))
        (mul_pos (piOne_pos hp hq) (mul_pos (Real.sigmoid_pos _)
          (sub_pos.mpr (Real.sigmoid_lt_one _))))
    refine ⟨hgrad2_diff, hgrad3_diff, hH3_00, ?_⟩
    ext i j
    rw [schurComplement2_apply]
    let hej : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j (1 : ℝ)
    have hcomp_full := hgrad3_diff.hasFDerivAt.comp θ hg_der
    have hzero_f : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦
        (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) 0)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) θ := by
      have hfn0 : (fun t : EuclideanSpace ℝ (Fin 2) ↦
          (gradient (canonicalLossBiasReordered p q hp hq N) (g t)) 0) = fun _ ↦ 0 :=
        funext hgrad0
      rw [hfn0]
      exact hasFDerivAt_const 0 θ
    have hzero_chain := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp θ hcomp_full
    have hj_zero := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L hej)
      (hzero_f.unique hzero_chain)
    have hcomp_i := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp θ hgrad2_diff.hasFDerivAt
    have hcomp_isucc := (EuclideanSpace.proj (𝕜 := ℝ) i.succ).hasFDerivAt.comp θ hcomp_full
    have hfn_i : (EuclideanSpace.proj (𝕜 := ℝ) i.succ) ∘
        gradient (canonicalLossBiasReordered p q hp hq N) ∘ g =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ gradient (canonicalLoss p q hp hq N) :=
      funext fun t ↦ hcomp_grad t i
    rw [hfn_i] at hcomp_isucc
    have hi_eq := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L hej)
      (hcomp_i.unique hcomp_isucc)
    have hmat3 : ∀ (r : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
        (fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀ v) r =
          H3 r 0 * v 0 + H3 r 1 * v 1 + H3 r 2 * v 2 := by
      intro r v
      have hsymm : (fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀).toLinearMap =
          Matrix.toEuclideanLin H3 := (Matrix.toEuclideanLin.apply_symm_apply _).symm
      change ((fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀).toLinearMap v) r = _
      rw [hsymm, Matrix.toLpLin_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hmat2 : (fderiv ℝ (gradient (canonicalLoss p q hp hq N)) θ hej) i = H2 i j := by
      have hsymm : (fderiv ℝ (gradient (canonicalLoss p q hp hq N)) θ).toLinearMap =
          Matrix.toEuclideanLin H2 := (Matrix.toEuclideanLin.apply_symm_apply _).symm
      change ((fderiv ℝ (gradient (canonicalLoss p q hp hq N)) θ).toLinearMap hej) i = _
      rw [hsymm, Matrix.toLpLin_apply]
      simp [hej, Matrix.mulVec, dotProduct]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, zero_apply] at hj_zero hi_eq
    rw [hmat3 0] at hj_zero
    rw [hmat3 i.succ, hmat2] at hi_eq
    have hv0 : (dg hej) 0 =
        fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦ optimalBias2D p q (t 0) (t 1)) θ hej := by
      simp [dg, ContinuousLinearMap.smulRight_apply]
    have hv1 : (dg hej) 1 = hej 0 := by
      simp [dg, ContinuousLinearMap.smulRight_apply]
    have hv2 : (dg hej) 2 = hej 1 := by
      simp [dg, ContinuousLinearMap.smulRight_apply]
    rw [hv0, hv1, hv2] at hj_zero hi_eq
    fin_cases j
    · have h0_eq : hej 0 = 1 := by simp [hej]
      have h1_eq : hej 1 = 0 := by simp [hej]
      rw [h0_eq, h1_eq, mul_one, mul_zero, add_zero] at hj_zero hi_eq
      have hdb : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
            optimalBias2D p q (t 0) (t 1)) θ hej = -(H3 0 0)⁻¹ * H3 0 1 := by
        field_simp [hH3_00.ne']
        linarith
      rw [hi_eq, hdb]
      dsimp only
      simp only [Fin.zero_eta, Fin.succ_zero_eq_one]
      ring
    · have h0_eq : hej 0 = 0 := by simp [hej]
      have h1_eq : hej 1 = 1 := by simp [hej]
      rw [h0_eq, h1_eq, mul_zero, mul_one, add_zero] at hj_zero hi_eq
      have hdb : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 2) ↦
            optimalBias2D p q (t 0) (t 1)) θ hej = -(H3 0 0)⁻¹ * H3 0 2 := by
        field_simp [hH3_00.ne']
        linarith
      rw [hi_eq, hdb]
      dsimp only
      simp only [Fin.mk_one, Fin.succ_one_eq_two]
      ring
  · intro u₀ H3 H2
    have hu0 : u₀ = !₂[Real.log (p / q), 0, θ 1] := by
      dsimp only [u₀]
      rw [he, optimalBias2D_zero_e hp hq (θ 1)]
    have hθ0 : θ = !₂[0, θ 1] := by
      ext i
      fin_cases i
      · exact he
      · rfl
    have hdiff2 : DifferentiableAt ℝ (gradient (canonicalLoss p q hp hq N)) θ := by
      rw [hθ0]
      exact (hasFDerivAt_gradient_canonicalLoss_at_e_zero hp hq hN (θ 1)).differentiableAt
    have hdiff3 : DifferentiableAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N)) u₀ := by
      rw [hu0]
      exact (hasFDerivAt_gradient_canonicalLossBiasReordered hp hq hN (θ 1)).differentiableAt
    have hH3 : H3 = (piZero p q * piOne p q) •
        Matrix.diagonal ![1, 2 * (p + q - 1) * (1 + 2 * θ 1 * |θ 1|), 0] := by
      dsimp only [H3]
      rw [hu0]
      exact hessianMatrix_canonicalLossBiasReordered hp hq hN (θ 1)
    have hH2 : H2 = (piZero p q * piOne p q) •
        Matrix.diagonal ![2 * (p + q - 1) * (1 + 2 * θ 1 * |θ 1|), 0] := by
      dsimp only [H2]
      rw [hθ0]
      exact hessianMatrix_canonicalLoss_at_e_zero hp hq hN (θ 1)
    have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
    refine ⟨hdiff2, hdiff3, ?_, ?_⟩
    · rw [hH3]
      simp [hpi]
    · rw [hH2, hH3]
      ext i j
      rw [schurComplement2_apply]
      fin_cases i <;> fin_cases j <;> simp

/-- Counterexample for the unrestricted `ℝ²` Hessian Schur-complement claim: at `!₂[e, 0]` with
`e ≠ 0` and `e ^ 2 ≠ eStar p q`, `gradient (canonicalLoss ...)` fails to be differentiable. -/
theorem not_differentiableAt_grad_canonicalLoss_w_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : e ≠ 0)
    (heStar : e ^ 2 ≠ eStar p q) :
    ¬ DifferentiableAt ℝ (gradient (canonicalLoss p q hp hq N)) !₂[e, 0] := by
  intro hdiff
  have h1 : DifferentiableAt ℝ
      (fun w : ℝ ↦ (gradient (canonicalLoss p q hp hq N) !₂[e, w]) 1) 0 := by
    have hline : DifferentiableAt ℝ (fun w : ℝ ↦ (!₂[e, w] : EuclideanSpace ℝ (Fin 2))) 0 := by
      have h0 : (fun w : ℝ ↦ (!₂[e, w] : EuclideanSpace ℝ (Fin 2))) =
          fun w ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![e, w] := rfl
      rw [h0]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp 0 ?_
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_const e
      · exact differentiableAt_id
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt.comp _ hdiff).comp 0 hline
  have hval : (fun w : ℝ ↦ (gradient (canonicalLoss p q hp hq N) !₂[e, w]) 1) =
      fun w ↦ deriv (phi p q) (e ^ 2 * (1 + 2 * w * |w|)) * (4 * e ^ 2) * |w| := by
    ext w
    rw [(hasGradientAt_canonicalLoss hp hq hN !₂[e, w]).gradient]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [hval] at h1
  set g : ℝ → ℝ := fun w ↦ deriv (phi p q) (e ^ 2 * (1 + 2 * w * |w|)) * (4 * e ^ 2)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hE : DifferentiableAt ℝ (fun w : ℝ ↦ e ^ 2 * (1 + 2 * w * |w|)) 0 := by
      refine ((((hasDerivAt_mul_abs2D 0).differentiableAt.const_mul 2).const_add 1).const_mul
        (e ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      ring
    have hphi : DifferentiableAt ℝ (deriv (phi p q)) (e ^ 2 * (1 + 2 * (0 : ℝ) * |0|)) :=
      (hasDerivAt_deriv_phi hp hq _).differentiableAt
    exact (hphi.comp 0 hE).mul (differentiableAt_const _)
  have hg0 : g 0 ≠ 0 := by
    dsimp only [g]
    simp only [abs_zero, mul_zero, add_zero, mul_one]
    exact mul_ne_zero (fun hz ↦ heStar ((deriv_phi_eq_zero_iff hp hq _).mp hz))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 he))
  have habs : DifferentiableAt ℝ (fun w : ℝ ↦ |w|) 0 := by
    have hinv := h1.div hg_diff hg0
    have hev : (fun w : ℝ ↦ |w|) =ᶠ[𝓝 0] (fun w ↦ g w * |w| / g w) := by
      filter_upwards [hg_diff.continuousAt.eventually_ne hg0] with w hgw
      exact (mul_div_cancel_left₀ _ hgw).symm
    exact hinv.congr_of_eventuallyEq hev
  exact not_differentiableAt_abs_zero habs

/-- Concrete counterexample witness at `p = 3 / 4`, `q = 3 / 4`, `N = 1`, `e = 1`, `w = 0`. -/
theorem not_differentiableAt_grad_canonicalLoss_w_zero_witness :
    let p : ℝ := 3 / 4
    let q : ℝ := 3 / 4
    let hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    ¬ DifferentiableAt ℝ (gradient (canonicalLoss p q hp hq 1)) !₂[1, 0] := by
  intro p q hp hq
  refine not_differentiableAt_grad_canonicalLoss_w_zero hp hq le_rfl one_ne_zero ?_
  rw [eStar_def]
  have hlog : Real.log ((1 - p) * (1 - q) / (p * q)) < 0 :=
    Real.log_neg (by norm_num [p, q]) (by norm_num [p, q])
  linarith [(by norm_num : (0 : ℝ) < 1 ^ 2)]

/-- Counterexample in 3D `(b, e, w)` coordinates at `!₂[optimalBias2D p q e 0, e, 0]` when `e ≠ 0`
and `e ^ 2 ≠ eStar p q`: `gradient (canonicalLossBiasReordered ...)` is not differentiable. -/
theorem not_differentiableAt_grad_canonicalLossBiasReordered_w_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {e : ℝ} (he : e ≠ 0) (heStar : e ^ 2 ≠ eStar p q) :
    ¬ DifferentiableAt ℝ (gradient (canonicalLossBiasReordered p q hp hq N))
      !₂[optimalBias2D p q e 0, e, 0] := by
  intro hdiff
  set b₀ := optimalBias2D p q e 0
  have h2 : DifferentiableAt ℝ
      (fun w : ℝ ↦ (gradient (canonicalLossBiasReordered p q hp hq N) !₂[b₀, e, w]) 2) 0 := by
    have hline : DifferentiableAt ℝ (fun w : ℝ ↦ (!₂[b₀, e, w] : EuclideanSpace ℝ (Fin 3))) 0 := by
      have h0 : (fun w : ℝ ↦ (!₂[b₀, e, w] : EuclideanSpace ℝ (Fin 3))) =
          fun w ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![b₀, e, w] := rfl
      rw [h0]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp 0 ?_
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_const b₀
      · exact differentiableAt_const e
      · exact differentiableAt_id
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt.comp _ hdiff).comp 0 hline
  have hval : (fun w : ℝ ↦
        (gradient (canonicalLossBiasReordered p q hp hq N) !₂[b₀, e, w]) 2) =
      fun w ↦ piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b₀ - e ^ 2 / 2)) -
        (1 - q)) * (4 * e ^ 2) * |w| := by
    ext w
    rw [(hasGradientAt_canonicalLossBiasReordered hp hq hN !₂[b₀, e, w]).gradient]
    simp only [Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [hval] at h2
  set g : ℝ → ℝ := fun w ↦
    piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b₀ - e ^ 2 / 2)) - (1 - q)) *
      (4 * e ^ 2)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hE : DifferentiableAt ℝ (fun w : ℝ ↦ e ^ 2 * (1 + 2 * w * |w|)) 0 := by
      refine ((((hasDerivAt_mul_abs2D 0).differentiableAt.const_mul 2).const_add 1).const_mul
        (e ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      ring
    have hsig : DifferentiableAt ℝ (fun w : ℝ ↦
        Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b₀ - e ^ 2 / 2))) 0 :=
      (analyticAt_sigmoid2D _).differentiableAt.comp 0 (hE.add_const _)
    exact ((hsig.sub_const _).const_mul _).mul (differentiableAt_const _)
  have hg0 : g 0 ≠ 0 := by
    dsimp only [g, b₀]
    rw [optimalBias2D_sub_half_sq]
    simp only [abs_zero, mul_zero, add_zero, mul_one]
    have hopt := deriv_psi_shift_optimalShift_eq_zero hp hq (e ^ 2)
    rw [deriv_psi_shift] at hopt
    have hpi_eq : piOne p q * (Real.sigmoid (e ^ 2 + optimalShift p q (e ^ 2)) - (1 - q)) =
        deriv (phi p q) (e ^ 2) := by
      rw [deriv_phi hp hq (e ^ 2)]
      linarith
    rw [hpi_eq]
    exact mul_ne_zero (fun hz ↦ heStar ((deriv_phi_eq_zero_iff hp hq _).mp hz))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 he))
  have habs : DifferentiableAt ℝ (fun w : ℝ ↦ |w|) 0 := by
    have hinv := h2.div hg_diff hg0
    have hev : (fun w : ℝ ↦ |w|) =ᶠ[𝓝 0] (fun w ↦ g w * |w| / g w) := by
      filter_upwards [hg_diff.continuousAt.eventually_ne hg0] with w hgw
      exact (mul_div_cancel_left₀ _ hgw).symm
    exact hinv.congr_of_eventuallyEq hev
  exact not_differentiableAt_abs_zero habs

end CanonicalLossHessian

end Papers.arxiv_2406_03072
