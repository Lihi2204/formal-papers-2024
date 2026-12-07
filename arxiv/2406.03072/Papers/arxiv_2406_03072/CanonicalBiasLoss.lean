module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v2),
   https://arxiv.org/abs/2406.03072v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2406_03072.MarkovTransformer

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Canonical 3D Population Loss with Bias and Landscape Classification

This module develops the 3D canonical low-rank reparameterization `(e, w, b)` with explicit
output bias `b` for a weight-tied single-layer ReLU transformer on a stationary binary Markov
chain, together with the full transformer forward-pass bridge, exact 3D gradients, `(b, e, w)`
Hessian at `e = 0, b = log (p / q)`, and the complete classification of 3D critical points,
global minima, bad local minima, and strict saddle points.

## Main declarations

- `canonicalParams`, `logit_canonicalParams`, `populationLoss_canonicalParams`: canonical rank-1
  transformer parameter embedding and forward-pass population loss identity for `0 ≤ e`.
- `canonicalLogitBias`, `canonicalLossBias`, `canonicalLossBias_eq_integral_compProd`,
  `canonicalLossBias_eq_psi`: canonical 3D population loss with bias and Markov rewrite.
- `biasGradF1`, `biasGradF2`, `hasGradientAt_canonicalLossBias`,
  `hasGradientAt_canonicalLossBias_explicit`: exact 3D gradients.
- `canonicalLossBiasReordered`, `hasFDerivAt_gradient_canonicalLossBiasReordered`,
  `hessianMatrix_canonicalLossBiasReordered`: `(b, e, w)` Hessian at `e = 0, b = log (p / q)`
  for all `w : ℝ`.
- `gammaGlobalSet`, `gammaLocalMinSet`, `gammaSaddleSet`,
  `setOf_hasGradientAt_canonicalLossBias`, `isMinOn_canonicalLossBias_iff`,
  `isBadLocalMin_canonicalLossBias_iff`, `not_isLocalMax_canonicalLossBias`,
  `isSaddle_canonicalLossBias_iff`, `canonicalLossBias_strict_ordering`: complete 3D
  stationary-point and landscape classification.

## Source correspondence

- `arXiv:2406.03072v2`, `till_canonical.tex` (Section C): `canonicalParams`,
  `populationLoss_canonicalParams`.
- `arXiv:2406.03072v2`, `loss_with_bias.tex` and `proofs_with_bias.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private calculus, coordinate, and Markov helpers -/

section PrivateHelpers

private lemma hasDerivAt_mul_abs (w : ℝ) :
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

private lemma strictMono_one_add_two_mul_abs :
    StrictMono (fun w : ℝ ↦ 1 + 2 * w * |w|) := by
  intro a b hab
  have hmul : a * |a| < b * |b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      nlinarith
    · rw [abs_of_nonpos ha, abs_of_pos hb]
      nlinarith [sq_nonneg a, sq_nonneg b]
    · exact absurd (ha.trans hab) (not_lt.mpr hb)
    · rw [abs_of_pos ha, abs_of_pos hb]
      nlinarith
  linarith

private lemma one_add_two_mul_abs_eq_zero_iff (w : ℝ) :
    1 + 2 * w * |w| = 0 ↔ w = -1 / Real.sqrt 2 := by
  constructor
  · intro h
    have hw_neg : w < 0 := by
      by_contra hw
      have hw0 : 0 ≤ w := not_lt.mp hw
      have hpos : 0 < 1 + 2 * w * |w| := by
        rw [abs_of_nonneg hw0]
        nlinarith
      linarith
    rw [abs_of_neg hw_neg] at h
    have hsq : w ^ 2 = 1 / 2 := by linarith
    have hsqrt : Real.sqrt (w ^ 2) = Real.sqrt (1 / 2) := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hw_neg, Real.sqrt_div (by norm_num),
      Real.sqrt_one] at hsqrt
    rw [← neg_neg w, hsqrt]
    ring
  · rintro rfl
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hw_neg : (-1 / Real.sqrt 2 : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt_pos
    rw [abs_of_neg hw_neg]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt_pos.ne']
    linarith

private lemma hasFDerivAt_proj_euclidean {n : ℕ} (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (v i : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_vec3_grad_of_coords {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {γ : EuclideanSpace ℝ (Fin 3)} {c0 c1 c2 : ℝ}
    (hf : HasFDerivAt f
      (c0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + c1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        c2 • EuclideanSpace.proj (𝕜 := ℝ) 2) γ) :
    HasGradientAt f !₂[c0, c1, c2] γ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma hasFDerivAt_E3D (γ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun g : EuclideanSpace ℝ (Fin 3) ↦ g 0 ^ 2 * (1 + 2 * g 1 * |g 1|))
      ((2 * γ 0 * (1 + 2 * γ 1 * |γ 1|)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (4 * γ 0 ^ 2 * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) γ := by
  have he : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin 3) ↦ g 0 ^ 2)
      ((2 * γ 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) γ := by
    have hp := (hasFDerivAt_proj_euclidean 0 γ).pow 2
    refine hp.congr_fderiv ?_
    ext v
    simp [smul_apply, smul_eq_mul]
  have hw : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * g 1 * |g 1|)
      ((4 * |γ 1|) • EuclideanSpace.proj (𝕜 := ℝ) 1) γ := by
    have hma := ((hasDerivAt_mul_abs (γ 1)).comp_hasFDerivAt γ
      (hasFDerivAt_proj_euclidean 1 γ)).const_mul 2 |>.const_add 1
    refine (hma.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦ ?_)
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

private lemma hasFDerivAt_B3D (γ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun g : EuclideanSpace ℝ (Fin 3) ↦ g 2 - g 0 ^ 2 / 2)
      ((-γ 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2) γ := by
  have h2 := hasFDerivAt_proj_euclidean 2 γ
  have h0 : HasFDerivAt (fun g : EuclideanSpace ℝ (Fin 3) ↦ g 0 ^ 2 / 2)
      ((γ 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) γ := by
    have hp := ((hasFDerivAt_proj_euclidean 0 γ).pow 2).const_mul (1 / 2 : ℝ)
    refine (hp.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦ ?_)
    · ext v
      simp [smul_apply, smul_eq_mul]
      ring
    · ring
  refine (h2.sub h0).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma hasFDerivAt_cont_mul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma hasFDerivAt_E_sq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a e : E → ℝ} {e' : E →L[ℝ] ℝ} {x : E} (ha : ContinuousAt a x)
    (he : HasFDerivAt e e' x) (he0 : e x = 0) :
    HasFDerivAt (fun y ↦ a y * e y ^ 2) (0 : E →L[ℝ] ℝ) x := by
  have hae : ContinuousAt (fun y ↦ a y * e y) x := ha.mul he.continuousAt
  have h := hasFDerivAt_cont_mul_zero hae he he0
  have h0 : ((a x * e x) • e' : E →L[ℝ] ℝ) = 0 := by
    ext v
    simp [he0]
  rw [h0] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

private lemma sigmoid_log_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sigmoid (Real.log (a / b)) = a / (a + b) := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos ha hb)]
  field_simp

private lemma sigmoid_injective : Function.Injective Real.sigmoid :=
  Real.sigmoid_strictMono.injective

private lemma sigmoid_eq_iff_log {z y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.sigmoid z = y ↔ z = Real.log (y / (1 - y)) := by
  constructor
  · intro h
    apply sigmoid_injective
    rw [h, sigmoid_log_div_pos hy0 (sub_pos.mpr hy1)]
    field_simp
    ring
  · rintro rfl
    rw [sigmoid_log_div_pos hy0 (sub_pos.mpr hy1)]
    field_simp
    ring

private lemma integral_stationaryMeasure {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (f : Fin 2 → ℝ) :
    ∫ x : Fin 2, f x ∂(stationaryMeasure p q hp hq) = piZero p q * f 0 + piOne p q * f 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
    piZero_def, piOne_def]

private lemma integral_compProd_stationary {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (f : Fin 2 × Fin 2 → ℝ) :
    ∫ xy : Fin 2 × Fin 2, f xy ∂((stationaryMeasure p q hp hq) ⊗ₘ (binaryMarkovKernel p q hp hq)) =
      piZero p q * ((1 - p) * f (0, 0) + p * f (0, 1)) +
        piOne p q * (q * f (1, 0) + (1 - q) * f (1, 1)) := by
  rw [Measure.integral_compProd Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fin.sum_univ_two]
  simp only [smul_eq_mul, stationaryMeasure_real_zero, stationaryMeasure_real_one,
    piZero_def, piOne_def]
  congr 1
  · congr 1
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [smul_eq_mul]
  · congr 1
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [smul_eq_mul]

private lemma psi_B_partial {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (E B : ℝ) :
    piZero p q * (Real.sigmoid B - p) + piOne p q * (Real.sigmoid (E + B) - (1 - q)) =
      piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q := by
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hst := piZero_mul_p_add_piOne_mul_one_sub_q hpq
  linarith

private lemma hasFDerivAt_psi_prod (p q E B : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ psi p q z.1 z.2)
      ((piOne p q * (Real.sigmoid (E + B) - (1 - q))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (piZero p q * (Real.sigmoid B - p) +
          piOne p q * (Real.sigmoid (E + B) - (1 - q))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (E, B) := by
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (E, B))
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (E, B))
  have hp1 : HasFDerivAt (fun z : ℝ × ℝ ↦ logisticLoss (-z.2))
      ((Real.sigmoid B) • ContinuousLinearMap.snd ℝ ℝ ℝ) (E, B) := by
    have h := HasDerivAt.comp_hasFDerivAt (h₂ := logisticLoss) (E, B)
      (hasDerivAt_logisticLoss (-B)) hsnd.neg
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ ?_)
    simp only [neg_apply, ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
    rw [Real.sigmoid_neg]
    ring
  have hp2 : HasFDerivAt (fun z : ℝ × ℝ ↦ logisticLoss z.2)
      ((Real.sigmoid B - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (E, B) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := logisticLoss) (E, B) (hasDerivAt_logisticLoss B) hsnd
  have hsum : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + z.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (E, B) :=
    hfst.add hsnd
  have hp3 : HasFDerivAt (fun z : ℝ × ℝ ↦ logisticLoss (-(z.1 + z.2)))
      ((Real.sigmoid (E + B)) • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ)) (E, B) := by
    have h := HasDerivAt.comp_hasFDerivAt (h₂ := logisticLoss) (E, B)
      (hasDerivAt_logisticLoss (-(E + B))) hsum.neg
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ ?_)
    simp only [neg_apply, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
    rw [Real.sigmoid_neg]
    ring
  have hp4 : HasFDerivAt (fun z : ℝ × ℝ ↦ logisticLoss (z.1 + z.2))
      ((Real.sigmoid (E + B) - 1) • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ)) (E, B) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := logisticLoss) (E, B) (hasDerivAt_logisticLoss (E + B)) hsum
  have htot := (((hp1.const_mul (1 - p)).add (hp2.const_mul p)).const_mul (piZero p q)).add
    (((hp3.const_mul q).add (hp4.const_mul (1 - q))).const_mul (piOne p q))
  refine (htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall ?_)
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  · intro ⟨z1, z2⟩
    simp only [Pi.add_apply, psi_def]

private lemma norm_le_sum_abs_eucl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∀ i ∈ Finset.univ, |x i| ^ 2 ≤ |x i| * ∑ j : Fin n, |x j| := fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i))
        (abs_nonneg (x i))
    calc ∑ i : Fin n, ‖x i‖ ^ 2 = ∑ i : Fin n, |x i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, |x i| * ∑ j : Fin n, |x j| := Finset.sum_le_sum hle
      _ = (∑ i : Fin n, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg x, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i)]

private lemma deriv_phi_comp_nonneg {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ} (h : 0 ≤ (p + q - 1) * E) :
    phi p q 0 ≤ phi p q E := by
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  have hd : HasDerivAt (phi p q) (deriv (phi p q) 0) 0 := by
    rw [deriv_phi hp hq 0]
    exact hasDerivAt_phi hp hq 0
  rcases lt_trichotomy E 0 with hlt | rfl | hgt
  · have hpq : p + q - 1 ≤ 0 := by nlinarith
    have hd0 : deriv (phi p q) 0 ≤ 0 := by
      rw [deriv_phi_zero hp hq]
      exact mul_nonpos_of_nonneg_of_nonpos hpi.le hpq
    have hs := (strictConvexOn_phi hp hq).slope_lt_of_hasDerivAt (Set.mem_univ E) (Set.mem_univ 0)
      hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    nlinarith
  · exact le_rfl
  · have hpq : 0 ≤ p + q - 1 := by nlinarith
    have hd0 : 0 ≤ deriv (phi p q) 0 := by
      rw [deriv_phi_zero hp hq]
      exact mul_nonneg hpi.le hpq
    have hs := (strictConvexOn_phi hp hq).lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ E)
      hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hs
    nlinarith

private lemma strictConvex_either_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) (x : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : f x < f (x + δ) ∨ f x < f (x - δ) := by
  by_contra h
  push Not at h
  have hne : x - δ ≠ x + δ := by linarith
  have hconv := hf.2 (Set.mem_univ (x - δ)) (Set.mem_univ (x + δ)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (x - δ) + (1 / 2 : ℝ) • (x + δ) = x := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  linarith [h.1, h.2]

end PrivateHelpers

/-! ### Canonical 3D loss with bias and transformer forward-pass bridge -/

section CanonicalBiasLoss

/-- Canonical scalar next-token logit `e^2 (1 + 2 w |w|) x + b - e^2 / 2` for `x ∈ {0, 1}`. -/
noncomputable def canonicalLogitBias (e w b : ℝ) (x : Fin 2) : ℝ :=
  e ^ 2 * (1 + 2 * w * |w|) * (x.val : ℝ) + b - e ^ 2 / 2

/-- Unfolding identity for `canonicalLogitBias`. -/
theorem canonicalLogitBias_def (e w b : ℝ) (x : Fin 2) :
    canonicalLogitBias e w b x = e ^ 2 * (1 + 2 * w * |w|) * (x.val : ℝ) + b - e ^ 2 / 2 :=
  rfl

/-- Canonical 3D population cross-entropy loss `L(e, w, b)` on `EuclideanSpace ℝ (Fin 3)`
(`0 ↦ e`, `1 ↦ w`, `2 ↦ b`), defined as the context-averaged logistic loss under the stationary
binary Markov path law. -/
noncomputable def canonicalLossBias (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (γ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
    logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
      canonicalLogitBias (γ 0) (γ 1) (γ 2) (ω n.1)) ∂(markovPathLaw p q hp hq)

/-- Unfolding identity for `canonicalLossBias`. -/
theorem canonicalLossBias_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (γ : EuclideanSpace ℝ (Fin 3)) :
    canonicalLossBias p q hp hq N γ = (1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
      logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
        canonicalLogitBias (γ 0) (γ 1) (γ 2) (ω n.1)) ∂(markovPathLaw p q hp hq) :=
  rfl

/-- Canonical low-rank parameterization `TransformerParams d N (4 * d)` associated with scalar
parameters `(e, w, b)` (`α k = 1 / √d`, `e = e • α`, `pos _ = (-e / 2) • α`, `wQ = wK = wV = 0`,
`w1 i k = (|w| / √d) * α k`, `w2 k i = (w / √d) * α k`, `b = b`). -/
noncomputable def canonicalParams (d N : ℕ) (hd : 1 ≤ d) (e w b : ℝ) :
    TransformerParams d N (4 * d) :=
  let _ := hd
  let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)
  { e := e • α
    pos := fun _ ↦ (-e / 2) • α
    wQ := 0
    wK := 0
    wV := 0
    w1 := Matrix.of fun (_ : Fin (4 * d)) (k : Fin d) ↦ (|w| / Real.sqrt d) * α k
    w2 := Matrix.of fun (k : Fin d) (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α k
    b := b }

private lemma canonical_alpha_inner_self (d : ℕ) (hd : 1 ≤ d) :
    let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)
    ∑ k : Fin d, α k * α k = 1 := by
  intro α
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
  calc ∑ k : Fin d, α k * α k = ∑ _k : Fin d, (1 / Real.sqrt d) * (1 / Real.sqrt d) := by
        refine Finset.sum_congr rfl fun k _ ↦ rfl
    _ = (d : ℝ) * (1 / (Real.sqrt d * Real.sqrt d)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
    _ = (d : ℝ) * (1 / (d : ℝ)) := by rw [hsq]
    _ = 1 := mul_one_div_cancel hd_ne

private lemma embedVec_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N) (bit : Fin 2) :
    embedVec θ n bit = (bit.val : ℝ) • θ.e + θ.pos n :=
  rfl

private lemma attnOut_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    attnOut θ n seq = embedVec θ n (seq (Fin.last n.1)) +
      ∑ i : Fin (n.1 + 1), attnWeight θ n seq i •
        matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) :=
  rfl

private lemma logit_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    logit θ n seq = ⟪θ.e, ffnOut θ n seq⟫_ℝ + θ.b :=
  rfl

private lemma populationLoss_eq {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : TransformerParams d N r) :
    populationLoss p q hp hq θ = -(1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
      (((ω (n.1 + 1)).val : ℝ) * Real.log (Real.sigmoid (logit θ n (fun i ↦ ω i.1))) +
        (1 - ((ω (n.1 + 1)).val : ℝ)) *
          Real.log (1 - Real.sigmoid (logit θ n (fun i ↦ ω i.1))))
      ∂(markovPathLaw p q hp hq) :=
  rfl

/-- Forward-pass logit identity for `canonicalParams` when `0 ≤ e`. -/
theorem logit_canonicalParams {d N : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 ≤ e) (w b : ℝ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    logit (canonicalParams d N hd e w b) n seq = canonicalLogitBias e w b (seq (Fin.last n.1)) := by
  set θ := canonicalParams d N hd e w b
  set α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)
  have hαα : ∑ k : Fin d, α k * α k = 1 := canonical_alpha_inner_self d hd
  have hinnerα : ⟪α, α⟫_ℝ = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hαα
  have hy : attnOut θ n seq = (e * ((seq (Fin.last n.1) : ℝ) - 1 / 2)) • α := by
    rw [attnOut_eq, embedVec_eq]
    simp only [θ, canonicalParams, matVec_zero_left, smul_zero, Finset.sum_const_zero, add_zero]
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hw1 : ∀ i : Fin (4 * d),
      matVec θ.w1 (attnOut θ n seq) i =
        (|w| / Real.sqrt d) * e * ((seq (Fin.last n.1) : ℝ) - 1 / 2) := by
    intro i
    rw [hy, matVec_apply]
    calc ∑ k : Fin d, θ.w1 i k * ((e * ((seq (Fin.last n.1) : ℝ) - 1 / 2)) • α) k
        = ((|w| / Real.sqrt d) * e * ((seq (Fin.last n.1) : ℝ) - 1 / 2)) *
            ∑ k : Fin d, α k * α k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [θ, canonicalParams, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      _ = (|w| / Real.sqrt d) * e * ((seq (Fin.last n.1) : ℝ) - 1 / 2) := by rw [hαα, mul_one]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · have hrelu : reluVec (matVec θ.w1 (attnOut θ n seq)) = 0 := by
      ext i
      rw [reluVec_apply, hw1 i, hlast]
      refine max_eq_right ?_
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_sub]
      have h1 : 0 ≤ (|w| / Real.sqrt d) * e :=
        mul_nonneg (div_nonneg (abs_nonneg w) hsqrt_pos.le) he
      nlinarith
    have hffn : ffnOut θ n seq = (-e / 2) • α := by
      change attnOut θ n seq + matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) = _
      rw [hrelu, matVec_zero_right, add_zero, hy, hlast]
      congr 1
      simp only [Fin.val_zero, CharP.cast_eq_zero]
      ring
    rw [logit_eq, hffn, canonicalLogitBias_def, hlast]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add]
    change ⟪e • α, (-e / 2) • α⟫_ℝ + b = _
    rw [inner_smul_left, inner_smul_right, hinnerα]
    simp only [conj_trivial, mul_one]
    ring
  · have hmw2 : matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) =
        (2 * w * |w| * e) • α := by
      ext k
      rw [matVec_apply]
      have hterm : ∀ i : Fin (4 * d),
          θ.w2 k i * reluVec (matVec θ.w1 (attnOut θ n seq)) i =
            ((w * |w| * e) / (2 * d)) * α k := by
        intro i
        rw [reluVec_apply, hw1 i, hlast]
        have hpos_val : 0 ≤ (|w| / Real.sqrt d) * e * ((1 : ℝ) - 1 / 2) := by
          have h1 : 0 ≤ (|w| / Real.sqrt d) * e :=
            mul_nonneg (div_nonneg (abs_nonneg w) hsqrt_pos.le) he
          linarith
        simp only [Fin.val_one, Nat.cast_one]
        rw [max_eq_left hpos_val]
        simp only [θ, canonicalParams, Matrix.of_apply]
        calc (w / Real.sqrt d * α k) * (|w| / Real.sqrt d * e * (1 - 1 / 2))
            = (w * |w| * e) / (2 * (Real.sqrt d * Real.sqrt d)) * α k := by
              field_simp [hsqrt_pos.ne']
              ring
          _ = ((w * |w| * e) / (2 * d)) * α k := by rw [hsq]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [α]
      simp only [one_div]
      field_simp [hd_ne, hsqrt_pos.ne']
      ring
    have hffn : ffnOut θ n seq = (e / 2 + 2 * w * |w| * e) • α := by
      change attnOut θ n seq + matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) = _
      rw [hmw2, hy, hlast, ← add_smul]
      congr 1
      simp only [Fin.val_one, Nat.cast_one]
      ring
    rw [logit_eq, hffn, canonicalLogitBias_def, hlast]
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    change ⟪e • α, (e / 2 + 2 * w * |w| * e) • α⟫_ℝ + b = _
    rw [inner_smul_left, inner_smul_right, hinnerα]
    simp only [conj_trivial, mul_one]
    ring

/-- Forward-pass population loss bridge: for `0 ≤ e`, the full transformer population loss at
`canonicalParams d N hd e w b` equals `canonicalLossBias p q hp hq N !₂[e, w, b]`. -/
theorem populationLoss_canonicalParams {d N : ℕ} (hd : 1 ≤ d) (p q : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {e : ℝ} (he : 0 ≤ e) (w b : ℝ) :
    populationLoss p q hp hq (canonicalParams d N hd e w b) =
      canonicalLossBias p q hp hq N !₂[e, w, b] := by
  rw [populationLoss_eq, canonicalLossBias_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hy : ((ω (n.1 + 1)).val : ℝ) = 0 ∨ ((ω (n.1 + 1)).val : ℝ) = 1 := by
    rcases (by omega : ω (n.1 + 1) = 0 ∨ ω (n.1 + 1) = 1) with h | h <;> simp [h]
  have hlogit : logit (canonicalParams d N hd e w b) n (fun i : Fin (n.1 + 1) ↦ ω i.1) =
      canonicalLogitBias e w b (ω n.1) := by
    rw [logit_canonicalParams hd he w b n]
    rfl
  dsimp only
  rw [hlogit, crossEntropy_sigmoid_eq_logisticLoss hy]
  rfl

/-- Rewrite of `canonicalLossBias` as an expectation under
`stationaryMeasure ⊗ₘ binaryMarkovKernel`. -/
theorem canonicalLossBias_eq_integral_compProd {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    canonicalLossBias p q hp hq N γ =
      ∫ xy : Fin 2 × Fin 2,
        logisticLoss ((2 * (xy.2.val : ℝ) - 1) *
          canonicalLogitBias (γ 0) (γ 1) (γ 2) xy.1)
        ∂((stationaryMeasure p q hp hq) ⊗ₘ (binaryMarkovKernel p q hp hq)) := by
  rw [canonicalLossBias_def]
  have hterm : ∀ n : Fin N,
      (∫ ω : ℕ → Fin 2, logisticLoss ((2 * ((ω (n.1 + 1)).val : ℝ) - 1) *
          canonicalLogitBias (γ 0) (γ 1) (γ 2) (ω n.1)) ∂(markovPathLaw p q hp hq)) =
        ∫ xy : Fin 2 × Fin 2, logisticLoss ((2 * (xy.2.val : ℝ) - 1) *
          canonicalLogitBias (γ 0) (γ 1) (γ 2) xy.1)
          ∂((stationaryMeasure p q hp hq) ⊗ₘ (binaryMarkovKernel p q hp hq)) := by
    intro n
    let F : Fin 2 × Fin 2 → ℝ := fun xy ↦
      logisticLoss ((2 * (xy.2.val : ℝ) - 1) * canonicalLogitBias (γ 0) (γ 1) (γ 2) xy.1)
    change ∫ ω : ℕ → Fin 2, F (ω n.1, ω (n.1 + 1)) ∂(markovPathLaw p q hp hq) = _
    have hm : Measurable (fun ω : ℕ → Fin 2 ↦ (ω n.1, ω (n.1 + 1))) :=
      (measurable_pi_apply n.1).prodMk (measurable_pi_apply (n.1 + 1))
    rw [← integral_map hm.aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable _)),
      markovPathLaw_map_pair_succ]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- Closed-form rewrite of `canonicalLossBias` in terms of the shifted 1D objective `psi`. -/
theorem canonicalLossBias_eq_psi {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    canonicalLossBias p q hp hq N γ =
      psi p q (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)) (γ 2 - γ 0 ^ 2 / 2) := by
  rw [canonicalLossBias_eq_integral_compProd hp hq hN γ, integral_compProd_stationary]
  simp only [canonicalLogitBias_def, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add,
    zero_sub, neg_mul, one_mul, Fin.val_one, Nat.cast_one, psi_def]
  ring_nf

/-- Coefficient `f₁(e, w, b)` appearing in the exact canonical gradient formulas. -/
noncomputable def biasGradF1 (p q e w b : ℝ) : ℝ :=
  Real.sigmoid (2 * e ^ 2 * w * |w| + b + e ^ 2 / 2) + q - 1 -
    Real.sigmoid (b - e ^ 2 / 2) + p

/-- Unfolding identity for `biasGradF1`. -/
theorem biasGradF1_def (p q e w b : ℝ) :
    biasGradF1 p q e w b =
      Real.sigmoid (2 * e ^ 2 * w * |w| + b + e ^ 2 / 2) + q - 1 -
        Real.sigmoid (b - e ^ 2 / 2) + p :=
  rfl

/-- Coefficient `f₂(e, b)` appearing in the exact canonical gradient formulas. -/
noncomputable def biasGradF2 (p e b : ℝ) : ℝ :=
  Real.sigmoid (b - e ^ 2 / 2) - p

/-- Unfolding identity for `biasGradF2`. -/
theorem biasGradF2_def (p e b : ℝ) :
    biasGradF2 p e b = Real.sigmoid (b - e ^ 2 / 2) - p :=
  rfl

private lemma integral_biasGrad_b {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w b : ℝ) :
    ∫ x : Fin 2, biasGradF1 p q e w b * (x.val : ℝ) + biasGradF2 p e b
        ∂(stationaryMeasure p q hp hq) =
      piZero p q * (Real.sigmoid (b - e ^ 2 / 2) - p) +
        piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2)) - (1 - q)) := by
  rw [integral_stationaryMeasure]
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, Fin.val_one, Nat.cast_one,
    mul_one, biasGradF1_def, biasGradF2_def]
  have harg : 2 * e ^ 2 * w * |w| + b + e ^ 2 / 2 =
      e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2) := by ring
  rw [harg]
  ring

private lemma integral_biasGrad_x {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w b : ℝ) :
    ∫ x : Fin 2, (biasGradF1 p q e w b * (x.val : ℝ) + biasGradF2 p e b) * (x.val : ℝ)
        ∂(stationaryMeasure p q hp hq) =
      piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2)) - (1 - q)) := by
  rw [integral_stationaryMeasure]
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, Fin.val_one, Nat.cast_one,
    mul_one, biasGradF1_def, biasGradF2_def]
  have harg : 2 * e ^ 2 * w * |w| + b + e ^ 2 / 2 =
      e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2) := by ring
  rw [harg]
  ring

private lemma integral_biasGrad_e {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w b : ℝ) :
    ∫ x : Fin 2, (biasGradF1 p q e w b * (x.val : ℝ) + biasGradF2 p e b) *
          (2 * (x.val : ℝ) * (1 + 2 * w * |w|) - 1)
        ∂(stationaryMeasure p q hp hq) =
      (piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2)) - (1 - q))) *
          (2 * (1 + 2 * w * |w|)) -
        (piZero p q * (Real.sigmoid (b - e ^ 2 / 2) - p) +
          piOne p q * (Real.sigmoid (e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2)) - (1 - q))) := by
  rw [integral_stationaryMeasure]
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add, mul_one,
    Fin.val_one, Nat.cast_one, biasGradF1_def, biasGradF2_def]
  have harg : 2 * e ^ 2 * w * |w| + b + e ^ 2 / 2 =
      e ^ 2 * (1 + 2 * w * |w|) + (b - e ^ 2 / 2) := by ring
  rw [harg]
  ring

/-- Exact 3D gradient of `canonicalLossBias` in terms of the stationary Bernoulli expectation and
`biasGradF1`, `biasGradF2`. -/
theorem hasGradientAt_canonicalLossBias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (canonicalLossBias p q hp hq N)
      !₂[(∫ x : Fin 2, (biasGradF1 p q (γ 0) (γ 1) (γ 2) * (x.val : ℝ) +
            biasGradF2 p (γ 0) (γ 2)) * (2 * (x.val : ℝ) * (1 + 2 * γ 1 * |γ 1|) - 1)
            ∂(stationaryMeasure p q hp hq)) * γ 0,
        (∫ x : Fin 2, (biasGradF1 p q (γ 0) (γ 1) (γ 2) * (x.val : ℝ) +
            biasGradF2 p (γ 0) (γ 2)) * (x.val : ℝ)
            ∂(stationaryMeasure p q hp hq)) * (4 * γ 0 ^ 2 * |γ 1|),
        ∫ x : Fin 2, biasGradF1 p q (γ 0) (γ 1) (γ 2) * (x.val : ℝ) +
          biasGradF2 p (γ 0) (γ 2) ∂(stationaryMeasure p q hp hq)] γ := by
  have hfn : canonicalLossBias p q hp hq N =
      fun g ↦ psi p q (g 0 ^ 2 * (1 + 2 * g 1 * |g 1|)) (g 2 - g 0 ^ 2 / 2) :=
    funext fun g ↦ canonicalLossBias_eq_psi hp hq hN g
  rw [hfn]
  set E := γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)
  set B := γ 2 - γ 0 ^ 2 / 2
  have hcomp := (hasFDerivAt_psi_prod p q E B).comp γ
    ((hasFDerivAt_E3D γ).prodMk (hasFDerivAt_B3D γ))
  have hgrad := hasFDerivAt_vec3_grad_of_coords
    (f := fun g ↦ psi p q (g 0 ^ 2 * (1 + 2 * g 1 * |g 1|)) (g 2 - g 0 ^ 2 / 2))
    (γ := γ)
    (c0 := (piOne p q * (Real.sigmoid (E + B) - (1 - q))) * (2 * γ 0 * (1 + 2 * γ 1 * |γ 1|)) +
      (piZero p q * (Real.sigmoid B - p) + piOne p q * (Real.sigmoid (E + B) - (1 - q))) * (-γ 0))
    (c1 := (piOne p q * (Real.sigmoid (E + B) - (1 - q))) * (4 * γ 0 ^ 2 * |γ 1|))
    (c2 := piZero p q * (Real.sigmoid B - p) + piOne p q * (Real.sigmoid (E + B) - (1 - q)))
    (by
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, smul_eq_mul]
      ring)
  rw [integral_biasGrad_e hp hq, integral_biasGrad_x hp hq, integral_biasGrad_b hp hq,
    hasGradientAt_iff_hasFDerivAt]
  refine hgrad.hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [E, B]
  ring

/-- Explicit closed-form 3D gradient of `canonicalLossBias`. -/
theorem hasGradientAt_canonicalLossBias_explicit {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    let E := γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)
    let B := γ 2 - γ 0 ^ 2 / 2
    let dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    let dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    HasGradientAt (canonicalLossBias p q hp hq N)
      !₂[(dE * (2 * (1 + 2 * γ 1 * |γ 1|)) - dB) * γ 0,
        dE * (4 * γ 0 ^ 2 * |γ 1|), dB] γ := by
  intro E B dE dB
  have h := hasGradientAt_canonicalLossBias hp hq hN γ
  rw [integral_biasGrad_e hp hq, integral_biasGrad_x hp hq, integral_biasGrad_b hp hq,
    psi_B_partial hp hq] at h
  exact h

/-- The canonical 3D loss reordered into `(b, e, w)` coordinates
(`u ↦ canonicalLossBias !₂[u 1, u 2, u 0]`). -/
noncomputable def canonicalLossBiasReordered (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  canonicalLossBias p q hp hq N !₂[u 1, u 2, u 0]

/-- Unfolding identity for `canonicalLossBiasReordered`. -/
theorem canonicalLossBiasReordered_def (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    canonicalLossBiasReordered p q hp hq N u = canonicalLossBias p q hp hq N !₂[u 1, u 2, u 0] :=
  rfl

private lemma gradient_canonicalLossBiasReordered_eq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin 3)) :
    let E := u 1 ^ 2 * (1 + 2 * u 2 * |u 2|)
    let B := u 0 - u 1 ^ 2 / 2
    let dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    let dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    HasGradientAt (canonicalLossBiasReordered p q hp hq N)
      !₂[dB, (dE * (2 * (1 + 2 * u 2 * |u 2|)) - dB) * u 1, dE * (4 * u 1 ^ 2 * |u 2|)] u := by
  intro E B dE dB
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin !![0, 1, 0; 0, 0, 1; 1, 0, 0]).toContinuousLinearMap
  have hP : ∀ v : EuclideanSpace ℝ (Fin 3), P v = !₂[v 1, v 2, v 0] := by
    intro v
    ext i
    fin_cases i <;> simp [P, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have hf : canonicalLossBiasReordered p q hp hq N = (canonicalLossBias p q hp hq N) ∘ P := by
    ext v
    rw [canonicalLossBiasReordered_def, Function.comp_apply, hP]
  have hgrad := hasGradientAt_canonicalLossBias_explicit hp hq hN (P u)
  have hPu : P u = !₂[u 1, u 2, u 0] := hP u
  have h0 : (P u) 0 = u 1 := by rw [hPu]; rfl
  have h1 : (P u) 1 = u 2 := by rw [hPu]; rfl
  have h2 : (P u) 2 = u 0 := by rw [hPu]; rfl
  have hcomp := (hgrad.hasFDerivAt).comp u P.hasFDerivAt
  rw [← hf] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    h0, h1, h2, hP v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  dsimp only [E, B, dE, dB]
  ring

/-- Hessian at `e = 0, b = log (p / q)` in `(b, e, w)` coordinates: the gradient of
`canonicalLossBiasReordered` is Fréchet differentiable at `!₂[Real.log (p / q), 0, w]` for ALL
`w : ℝ` (including `w = 0`), with diagonal derivative
`π₀ π₁ diag(1, 2 (p + q - 1)(1 + 2 w |w|), 0)`. -/
theorem hasFDerivAt_gradient_canonicalLossBiasReordered {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    (w : ℝ) :
    HasFDerivAt (gradient (canonicalLossBiasReordered p q hp hq N))
      (Matrix.toEuclideanLin ((piZero p q * piOne p q) •
        Matrix.diagonal ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0])).toContinuousLinearMap
      !₂[Real.log (p / q), 0, w] := by
  set u₀ : EuclideanSpace ℝ (Fin 3) := !₂[Real.log (p / q), 0, w]
  have hgrad_fun : gradient (canonicalLossBiasReordered p q hp hq N) = fun u ↦
      WithLp.toLp 2 ![
        piZero p q * Real.sigmoid (u 0 - u 1 ^ 2 / 2) +
          piOne p q * Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) + (u 0 - u 1 ^ 2 / 2)) -
          piOne p q,
        (piOne p q * (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) +
            (u 0 - u 1 ^ 2 / 2)) - (1 - q)) * (2 * (1 + 2 * u 2 * |u 2|)) -
          (piZero p q * Real.sigmoid (u 0 - u 1 ^ 2 / 2) +
            piOne p q * Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) +
            (u 0 - u 1 ^ 2 / 2)) - piOne p q)) * u 1,
        (piOne p q * (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) +
            (u 0 - u 1 ^ 2 / 2)) - (1 - q))) * (4 * |u 2|) * u 1 ^ 2] := by
    ext u i
    rw [(gradient_canonicalLossBiasReordered_eq hp hq hN u).gradient]
    fin_cases i
    · rfl
    · rfl
    · dsimp only [Fin.isValue]
      change (piOne p q * (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) +
            (u 0 - u 1 ^ 2 / 2)) - (1 - q))) * (4 * u 1 ^ 2 * |u 2|) =
          (piOne p q * (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) +
            (u 0 - u 1 ^ 2 / 2)) - (1 - q))) * (4 * |u 2|) * u 1 ^ 2
      ring
  rw [hgrad_fun, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  simp only [hasFDerivWithinAt_univ]
  have hu0 : u₀ 0 = Real.log (p / q) := rfl
  have hu1 : u₀ 1 = 0 := rfl
  have hu2 : u₀ 2 = w := rfl
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hpi : piZero p q + piOne p q = 1 := piZero_add_piOne hpq
  have hsig : Real.sigmoid (Real.log (p / q)) = piOne p q := by
    rw [sigmoid_log_div_pos hp.1 hq.1, piOne_def]
  have hsig' : Real.sigmoid (Real.log (p / q)) * (1 - Real.sigmoid (Real.log (p / q))) =
      piZero p q * piOne p q := by
    rw [hsig, one_sub_piOne hpq, mul_comm]
  have hE_diff : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦
      u 1 ^ 2 * (1 + 2 * u 2 * |u 2|)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u₀ := by
    have h := hasFDerivAt_E_sq_zero
      (a := fun u : EuclideanSpace ℝ (Fin 3) ↦ 1 + 2 * u 2 * |u 2|)
      (e := fun u : EuclideanSpace ℝ (Fin 3) ↦ (u 1 : ℝ))
      (e' := EuclideanSpace.proj (𝕜 := ℝ) 1)
      ((continuous_const.add ((continuous_const.mul continuous_id).mul
        continuous_abs)).continuousAt.comp
          (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt)
      (hasFDerivAt_proj_euclidean 1 u₀) hu1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    ring
  have hB_diff : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0 - u 1 ^ 2 / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ := by
    have h0 := hasFDerivAt_proj_euclidean 0 u₀
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1 ^ 2 / 2)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u₀ := by
      have hp := ((hasFDerivAt_proj_euclidean 1 u₀).pow 2).const_mul (1 / 2 : ℝ)
      refine (hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ ?_)
      · simp [hu1]
      · ring
    exact (h0.sub h1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hE0 : u₀ 1 ^ 2 * (1 + 2 * u₀ 2 * |u₀ 2|) = 0 := by simp [hu1]
  have hB0 : u₀ 0 - u₀ 1 ^ 2 / 2 = Real.log (p / q) := by simp [hu0, hu1]
  have hsigB : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.sigmoid (u 0 - u 1 ^ 2 / 2))
      ((piZero p q * piOne p q) • EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ := by
    have hs := (Real.hasDerivAt_sigmoid (u₀ 0 - u₀ 1 ^ 2 / 2)).comp_hasFDerivAt u₀ hB_diff
    rw [hB0, hsig'] at hs
    exact hs
  have hsigEB : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦
      Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) + (u 0 - u 1 ^ 2 / 2)))
      ((piZero p q * piOne p q) • EuclideanSpace.proj (𝕜 := ℝ) 0) u₀ := by
    have hs := (Real.hasDerivAt_sigmoid _).comp_hasFDerivAt u₀ (hE_diff.add hB_diff)
    dsimp only [Pi.add_apply] at hs
    rw [hE0, zero_add, hB0, hsig'] at hs
    exact hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hdiag : ∀ (d : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i)
        ((Matrix.toEuclideanLin
          ((piZero p q * piOne p q) • Matrix.diagonal d)).toContinuousLinearMap v) =
        (piZero p q * piOne p q) * (d i * v i) := by
    intro d v i
    change ((Matrix.toEuclideanLin ((piZero p q * piOne p q) • Matrix.diagonal d)) v) i = _
    rw [Matrix.toLpLin_apply]
    simp [Matrix.smul_mulVec, Matrix.mulVec_diagonal]
  intro i
  fin_cases i
  · have h0 := ((hsigB.const_mul (piZero p q)).add (hsigEB.const_mul (piOne p q))).sub_const
        (piOne p q)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag]
    have hidx : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    rw [hidx]
    simp only [Matrix.cons_val_zero, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    linear_combination (piZero p q * piOne p q * v 0) * hpi
  · set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
      piOne p q * (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) + (u 0 - u 1 ^ 2 / 2)) -
        (1 - q)) * (2 * (1 + 2 * u 2 * |u 2|)) -
      (piZero p q * Real.sigmoid (u 0 - u 1 ^ 2 / 2) +
        piOne p q * Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) + (u 0 - u 1 ^ 2 / 2)) -
        piOne p q)
    have hg_cont : ContinuousAt g u₀ := by
      have hc1 := hsigEB.continuousAt
      have hc2 := hsigB.continuousAt
      have hc3 : ContinuousAt
          (fun u : EuclideanSpace ℝ (Fin 3) ↦ 2 * (1 + 2 * u 2 * |u 2|)) u₀ :=
        (continuous_const.mul (continuous_const.add ((continuous_const.mul continuous_id).mul
          continuous_abs))).continuousAt.comp
            (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt
      exact (((hc1.sub continuousAt_const).const_mul _).mul hc3).sub
        (((hc2.const_mul _).add (hc1.const_mul _)).sub continuousAt_const)
    have hg0 : g u₀ = 2 * piZero p q * piOne p q * (p + q - 1) * (1 + 2 * w * |w|) := by
      dsimp only [g]
      rw [hE0, zero_add, hB0, hsig, hu2]
      have h1 : piOne p q - (1 - q) = piZero p q * (p + q - 1) := by
        rw [piOne_def, piZero_def]
        field_simp [hpq]
        ring
      have h2 : piZero p q * piOne p q + piOne p q * piOne p q - piOne p q = 0 := by
        linear_combination piOne p q * hpi
      rw [h1, h2]
      ring
    have h1 := hasFDerivAt_cont_mul_zero hg_cont (hasFDerivAt_proj_euclidean 1 u₀) hu1
    rw [hg0] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag]
    have hidx : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    rw [hidx]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul]
    ring
  · set a : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
      (piOne p q *
        (Real.sigmoid (u 1 ^ 2 * (1 + 2 * u 2 * |u 2|) + (u 0 - u 1 ^ 2 / 2)) -
          (1 - q))) * (4 * |u 2|)
    have ha_cont : ContinuousAt a u₀ :=
      ((hsigEB.continuousAt.sub continuousAt_const).const_mul _).mul
        ((continuous_const.mul continuous_abs).continuousAt.comp
          (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt)
    have h2 := hasFDerivAt_E_sq_zero ha_cont (hasFDerivAt_proj_euclidean 1 u₀) hu1
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, hdiag]
    have hidx : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    have hval : ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0] 2 = 0 := rfl
    rw [hidx, hval]
    simp only [zero_apply, zero_mul, mul_zero]

/-- Matrix representation of the `(b, e, w)` Hessian of `canonicalLossBiasReordered` at
`!₂[Real.log (p / q), 0, w]`. -/
theorem hessianMatrix_canonicalLossBiasReordered {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (w : ℝ) :
    Matrix.toEuclideanLin.symm
        (fderiv ℝ (gradient (canonicalLossBiasReordered p q hp hq N))
          !₂[Real.log (p / q), 0, w]).toLinearMap =
      (piZero p q * piOne p q) • Matrix.diagonal ![1, 2 * (p + q - 1) * (1 + 2 * w * |w|), 0] := by
  rw [(hasFDerivAt_gradient_canonicalLossBiasReordered hp hq hN w).fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

end CanonicalBiasLoss

/-! ### 3D critical-point landscape (`thm:all_station_bias`, `thm:all_character_bias`) -/

section CanonicalBiasLandscape

/-- Set of 3D global minima `bΓ_*(p, q) ⊆ ℝ³`. -/
noncomputable def gammaGlobalSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {γ | γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) = Real.log ((1 - p) * (1 - q) / (p * q)) ∧
    γ 2 - γ 0 ^ 2 / 2 = Real.log (p / (1 - p))}

/-- Membership characterization for `gammaGlobalSet`. -/
@[simp, grind =]
theorem mem_gammaGlobalSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ gammaGlobalSet p q ↔
      γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) = Real.log ((1 - p) * (1 - q) / (p * q)) ∧
        γ 2 - γ 0 ^ 2 / 2 = Real.log (p / (1 - p)) :=
  Iff.rfl

/-- Set of 3D bad local minima `bΓ_min(p, q) ⊆ ℝ³`. -/
noncomputable def gammaLocalMinSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {γ | γ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ∧ γ 2 = Real.log (p / q)}

/-- Membership characterization for `gammaLocalMinSet`. -/
@[simp, grind =]
theorem mem_gammaLocalMinSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ gammaLocalMinSet p q ↔
      γ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ∧ γ 2 = Real.log (p / q) :=
  Iff.rfl

/-- Set of 3D saddle points `bΓ_sad(p, q) ⊆ ℝ³`. -/
noncomputable def gammaSaddleSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {γ | γ 0 = 0 ∧ (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ≤ 0 ∧ γ 2 = Real.log (p / q)}

/-- Membership characterization for `gammaSaddleSet`. -/
@[simp, grind =]
theorem mem_gammaSaddleSet_iff (p q : ℝ) (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ gammaSaddleSet p q ↔
      γ 0 = 0 ∧ (p + q - 1) * (1 + 2 * γ 1 * |γ 1|) ≤ 0 ∧ γ 2 = Real.log (p / q) :=
  Iff.rfl

/-- Every point of `gammaGlobalSet p q` evaluates to `entropyRate p q`. -/
theorem canonicalLossBias_eq_entropyRate_of_mem_gammaGlobalSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ gammaGlobalSet p q) :
    canonicalLossBias p q hp hq N γ = entropyRate p q := by
  rw [mem_gammaGlobalSet_iff] at hγ
  rw [canonicalLossBias_eq_psi hp hq hN γ, hγ.1, hγ.2, ← optimalShift_target hp hq, ← eStar_def,
    ← phi_def, phi_eStar_eq_entropyRate hp hq]

/-- Every point of `gammaLocalMinSet p q` evaluates to `marginalEntropy p q`. -/
theorem canonicalLossBias_eq_marginalEntropy_of_mem_gammaLocalMinSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ gammaLocalMinSet p q) :
    canonicalLossBias p q hp hq N γ = marginalEntropy p q := by
  rw [mem_gammaLocalMinSet_iff] at hγ
  rw [canonicalLossBias_eq_psi hp hq hN γ, hγ.1, hγ.2.2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, sub_zero,
    ← optimalShift_zero hp hq, ← phi_def, phi_zero_eq_marginalEntropy hp hq]

/-- Every point of `gammaSaddleSet p q` evaluates to `marginalEntropy p q`. -/
theorem canonicalLossBias_eq_marginalEntropy_of_mem_gammaSaddleSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ gammaSaddleSet p q) :
    canonicalLossBias p q hp hq N γ = marginalEntropy p q := by
  rw [mem_gammaSaddleSet_iff] at hγ
  rw [canonicalLossBias_eq_psi hp hq hN γ, hγ.1, hγ.2.2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, sub_zero,
    ← optimalShift_zero hp hq, ← phi_def, phi_zero_eq_marginalEntropy hp hq]

/-- Lower bound: `entropyRate p q ≤ canonicalLossBias p q hp hq N γ` for all `γ : ℝ³`. -/
theorem entropyRate_le_canonicalLossBias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    entropyRate p q ≤ canonicalLossBias p q hp hq N γ := by
  rw [canonicalLossBias_eq_psi hp hq hN γ, ← phi_eStar_eq_entropyRate hp hq]
  have h1 := isMinOn_phi_eStar hp hq (Set.mem_univ (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)))
  have h2 := isMinOn_psi_optimalShift hp hq (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|))
    (Set.mem_univ (γ 2 - γ 0 ^ 2 / 2))
  rw [← phi_def] at h2
  exact h1.trans h2

/-- Exact 3D stationary-point classification:
`{γ : ℝ³ | HasGradientAt (canonicalLossBias ...) 0 γ} = gammaGlobalSet ∪ gammaLocalMinSet ∪
gammaSaddleSet`. -/
theorem setOf_hasGradientAt_canonicalLossBias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    {γ : EuclideanSpace ℝ (Fin 3) | HasGradientAt (canonicalLossBias p q hp hq N) 0 γ} =
      gammaGlobalSet p q ∪ gammaLocalMinSet p q ∪ gammaSaddleSet p q := by
  have hpi0 : 0 < piZero p q := piZero_pos hp hq
  have hpi1 : 0 < piOne p q := piOne_pos hp hq
  have hpq : p + q ≠ 0 := (add_pos hp.1 hq.1).ne'
  have hpi : piZero p q + piOne p q = 1 := piZero_add_piOne hpq
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  ext γ
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hgrad
    have hzero := (hasGradientAt_canonicalLossBias_explicit hp hq hN γ).unique hgrad
    set E := γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)
    set B := γ 2 - γ 0 ^ 2 / 2
    set dE := piOne p q * (Real.sigmoid (E + B) - (1 - q))
    set dB := piZero p q * Real.sigmoid B + piOne p q * Real.sigmoid (E + B) - piOne p q
    have hc0 : (dE * (2 * (1 + 2 * γ 1 * |γ 1|)) - dB) * γ 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
      simpa using this
    have hc1 : dE * (4 * γ 0 ^ 2 * |γ 1|) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
      simpa using this
    have hc2 : dB = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hzero
      simpa using this
    by_cases he0 : γ 0 = 0
    · have hE0 : E = 0 := by simp [E, he0]
      have hB0 : B = γ 2 := by simp [B, he0]
      have hdB' : Real.sigmoid (γ 2) = piOne p q := by
        dsimp only [dB] at hc2
        rw [hE0, zero_add, hB0] at hc2
        linear_combination hc2 - Real.sigmoid (γ 2) * hpi
      have hb : γ 2 = Real.log (p / q) := by
        rw [sigmoid_eq_iff_log (piOne_pos hp hq) (piOne_lt_one hp hq)] at hdB'
        rwa [one_sub_piOne hpq, piOne_div_piZero hpq hq.1.ne'] at hdB'
      rcases le_or_gt ((p + q - 1) * (1 + 2 * γ 1 * |γ 1|)) 0 with hle | hgt
      · exact Or.inr ⟨he0, hle, hb⟩
      · exact Or.inl (Or.inr ⟨he0, hgt, hb⟩)
    · have hdE : dE = 0 := by
        by_cases hw0 : γ 1 = 0
        · rw [hw0, abs_zero, mul_zero, add_zero, hc2, sub_zero] at hc0
          have hmul : (2 * dE) * γ 0 = 0 := by linarith
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right he0)).resolve_left
            (by norm_num)
        · exact (mul_eq_zero.mp hc1).resolve_right
            (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 he0)) (abs_ne_zero.mpr hw0))
      have hsigEB : Real.sigmoid (E + B) = 1 - q := by
        dsimp only [dE] at hdE
        linarith [(mul_eq_zero.mp hdE).resolve_left hpi1.ne']
      have hEB : E + B = Real.log ((1 - q) / q) := by
        rw [sigmoid_eq_iff_log h1q (by linarith [hq.1])] at hsigEB
        convert hsigEB using 2
        ring
      have hsigB : Real.sigmoid B = p := by
        dsimp only [dB] at hc2
        rw [hsigEB] at hc2
        have hst := piZero_mul_p_add_piOne_mul_one_sub_q hpq
        have hmul : piZero p q * (Real.sigmoid B - p) = 0 := by linarith
        linarith [(mul_eq_zero.mp hmul).resolve_left hpi0.ne']
      have hB : B = Real.log (p / (1 - p)) :=
        (sigmoid_eq_iff_log hp.1 hp.2).mp hsigB
      have hE : E = Real.log ((1 - p) * (1 - q) / (p * q)) := by
        have hsub : E = Real.log ((1 - q) / q) - Real.log (p / (1 - p)) := by linarith
        rw [hsub, ← Real.log_div (div_pos h1q hq.1).ne' (div_pos hp.1 h1p).ne']
        congr 1
        field_simp [hp.1.ne', hq.1.ne', h1p.ne', h1q.ne']
      exact Or.inl (Or.inl ⟨hE, hB⟩)
  · rintro ((h | h) | h)
    · rw [mem_gammaGlobalSet_iff] at h
      convert hasGradientAt_canonicalLossBias_explicit hp hq hN γ using 1
      have hE_eq : γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) = Real.log ((1 - p) * (1 - q) / (p * q)) := h.1
      have hB_eq : γ 2 - γ 0 ^ 2 / 2 = Real.log (p / (1 - p)) := h.2
      have hEB_eq : γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) + (γ 2 - γ 0 ^ 2 / 2) =
          Real.log ((1 - q) / q) := by
        rw [hE_eq, hB_eq, ← Real.log_mul (div_pos (mul_pos h1p h1q) (mul_pos hp.1 hq.1)).ne'
          (div_pos hp.1 h1p).ne']
        congr 1
        field_simp [hp.1.ne', hq.1.ne', h1p.ne', h1q.ne']
      have hsigB : Real.sigmoid (γ 2 - γ 0 ^ 2 / 2) = p :=
        (sigmoid_eq_iff_log hp.1 hp.2).mpr hB_eq
      have hsigEB : Real.sigmoid (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) + (γ 2 - γ 0 ^ 2 / 2)) =
          1 - q := by
        rw [sigmoid_eq_iff_log h1q (by linarith [hq.1])]
        convert hEB_eq using 2
        ring
      have hdE0 : piOne p q * (Real.sigmoid (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) +
          (γ 2 - γ 0 ^ 2 / 2)) - (1 - q)) = 0 := by rw [hsigEB, sub_self, mul_zero]
      have hdB0 : piZero p q * Real.sigmoid (γ 2 - γ 0 ^ 2 / 2) +
          piOne p q * Real.sigmoid (γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|) +
            (γ 2 - γ 0 ^ 2 / 2)) - piOne p q = 0 := by
        rw [hsigB, hsigEB]
        linarith [piZero_mul_p_add_piOne_mul_one_sub_q hpq]
      ext i
      fin_cases i <;> simp [hdE0, hdB0]
    · rw [mem_gammaLocalMinSet_iff] at h
      convert hasGradientAt_canonicalLossBias_explicit hp hq hN γ using 1
      have hsig : Real.sigmoid (Real.log (p / q)) = piOne p q := by
        rw [sigmoid_log_div_pos hp.1 hq.1, piOne_def]
      ext i
      fin_cases i <;> simp [h.1, h.2.2, hsig]
      linear_combination -piOne p q * hpi
    · rw [mem_gammaSaddleSet_iff] at h
      convert hasGradientAt_canonicalLossBias_explicit hp hq hN γ using 1
      have hsig : Real.sigmoid (Real.log (p / q)) = piOne p q := by
        rw [sigmoid_log_div_pos hp.1 hq.1, piOne_def]
      ext i
      fin_cases i <;> simp [h.1, h.2.2, hsig]
      linear_combination -piOne p q * hpi

/-- Global minimality in 3D:
`IsMinOn (canonicalLossBias ...) Set.univ γ ↔ γ ∈ gammaGlobalSet p q`. -/
theorem isMinOn_canonicalLossBias_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    IsMinOn (canonicalLossBias p q hp hq N) Set.univ γ ↔ γ ∈ gammaGlobalSet p q := by
  have hex : ∃ γ₀ : EuclideanSpace ℝ (Fin 3), γ₀ ∈ gammaGlobalSet p q := by
    by_cases h0 : 0 ≤ eStar p q
    · refine ⟨!₂[Real.sqrt (eStar p q), 0, Real.log (p / (1 - p)) + eStar p q / 2], ?_⟩
      rw [mem_gammaGlobalSet_iff, ← eStar_def]
      simp [Real.sq_sqrt h0]
    · have hneg : 0 ≤ -eStar p q := by linarith
      refine ⟨!₂[Real.sqrt (-eStar p q), -1, Real.log (p / (1 - p)) - eStar p q / 2], ?_⟩
      rw [mem_gammaGlobalSet_iff, ← eStar_def]
      simp [Real.sq_sqrt hneg]
      constructor <;> ring
  constructor
  · intro hmin
    obtain ⟨γ₀, hγ₀⟩ := hex
    have hle : canonicalLossBias p q hp hq N γ ≤ canonicalLossBias p q hp hq N γ₀ :=
      hmin (Set.mem_univ γ₀)
    rw [canonicalLossBias_eq_entropyRate_of_mem_gammaGlobalSet hp hq hN hγ₀] at hle
    have hEq : canonicalLossBias p q hp hq N γ = entropyRate p q :=
      le_antisymm hle (entropyRate_le_canonicalLossBias hp hq hN γ)
    rw [canonicalLossBias_eq_psi hp hq hN γ] at hEq
    set E := γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)
    set B := γ 2 - γ 0 ^ 2 / 2
    have h1 := isMinOn_phi_eStar hp hq (Set.mem_univ E)
    have h2 := isMinOn_psi_optimalShift hp hq E (Set.mem_univ B)
    rw [← phi_def] at h2
    rw [← phi_eStar_eq_entropyRate hp hq] at hEq
    have hE_eq : E = eStar p q :=
      (phi_eq_phi_eStar_iff hp hq E).mp (le_antisymm (h2.trans hEq.le) h1)
    have hB_eq : B = optimalShift p q E :=
      (psi_eq_optimalShift_iff hp hq E B).mp (by rw [hEq, hE_eq, ← phi_def])
    rw [hE_eq, eStar_def, optimalShift_target hp hq] at hB_eq
    exact ⟨by rw [← eStar_def]; exact hE_eq, hB_eq⟩
  · intro hγ γ' _
    rw [canonicalLossBias_eq_entropyRate_of_mem_gammaGlobalSet hp hq hN hγ]
    exact entropyRate_le_canonicalLossBias hp hq hN γ'

/-- Every point of `gammaLocalMinSet p q` is a strict suboptimal local minimum when `p + q ≠ 1`. -/
theorem isLocalMin_of_mem_gammaLocalMinSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ gammaLocalMinSet p q) :
    IsLocalMin (canonicalLossBias p q hp hq N) γ ∧
      entropyRate p q < canonicalLossBias p q hp hq N γ := by
  have hmem := hγ
  rw [mem_gammaLocalMinSet_iff] at hγ
  have hcont : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) γ :=
    continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs))
  have hnb : ∀ᶠ x in 𝓝 γ, 0 < (p + q - 1) * (1 + 2 * x 1 * |x 1|) :=
    hcont.eventually (lt_mem_nhds hγ.2.1)
  refine ⟨?_, ?_⟩
  · rw [IsLocalMin, IsMinFilter]
    filter_upwards [hnb] with x hx
    rw [canonicalLossBias_eq_marginalEntropy_of_mem_gammaLocalMinSet hp hq hN hmem,
      ← phi_zero_eq_marginalEntropy hp hq, canonicalLossBias_eq_psi hp hq hN x]
    have hphi : phi p q 0 ≤ phi p q (x 0 ^ 2 * (1 + 2 * x 1 * |x 1|)) := by
      refine deriv_phi_comp_nonneg hp hq ?_
      rw [show (p + q - 1) * (x 0 ^ 2 * (1 + 2 * x 1 * |x 1|)) =
        x 0 ^ 2 * ((p + q - 1) * (1 + 2 * x 1 * |x 1|)) by ring]
      exact mul_nonneg (sq_nonneg _) hx.le
    have hpsi := isMinOn_psi_optimalShift hp hq (x 0 ^ 2 * (1 + 2 * x 1 * |x 1|))
      (Set.mem_univ (x 2 - x 0 ^ 2 / 2))
    rw [← phi_def] at hpsi
    exact hphi.trans hpsi
  · rw [canonicalLossBias_eq_marginalEntropy_of_mem_gammaLocalMinSet hp hq hN hmem]
    exact entropyRate_lt_marginalEntropy hp hq hpq

/-- `canonicalLossBias` has no local maxima anywhere on `ℝ³`. -/
theorem not_isLocalMax_canonicalLossBias {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (γ : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsLocalMax (canonicalLossBias p q hp hq N) γ := by
  intro hmax
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff_ball] at hmax
  obtain ⟨r, hr, hball⟩ := hmax
  set E := γ 0 ^ 2 * (1 + 2 * γ 1 * |γ 1|)
  set B := γ 2 - γ 0 ^ 2 / 2
  rcases strictConvex_either_lt (strictConvexOn_psi_shift hp hq E) B (half_pos hr) with hlt | hlt
  · set γ₂ : EuclideanSpace ℝ (Fin 3) := !₂[γ 0, γ 1, γ 2 + r / 2]
    have hdist : dist γ₂ γ < r := by
      rw [dist_eq_norm]
      have hle := norm_le_sum_abs_eucl (γ₂ - γ)
      rw [Fin.sum_univ_three] at hle
      have hc : |(γ₂ - γ) 0| = 0 ∧ |(γ₂ - γ) 1| = 0 ∧ |(γ₂ - γ) 2| = r / 2 := by
        simp [γ₂, abs_of_pos (half_pos hr)]
      linarith
    have hle := hball γ₂ (Metric.mem_ball.mpr hdist)
    rw [canonicalLossBias_eq_psi hp hq hN γ₂, canonicalLossBias_eq_psi hp hq hN γ] at hle
    have hE2 : γ₂ 0 ^ 2 * (1 + 2 * γ₂ 1 * |γ₂ 1|) = E := rfl
    have hB2 : γ₂ 2 - γ₂ 0 ^ 2 / 2 = B + r / 2 := by
      change (γ 2 + r / 2) - γ 0 ^ 2 / 2 = _
      dsimp only [B]
      ring
    rw [hE2, hB2] at hle
    exact not_lt.mpr hle hlt
  · set γ₂ : EuclideanSpace ℝ (Fin 3) := !₂[γ 0, γ 1, γ 2 - r / 2]
    have hdist : dist γ₂ γ < r := by
      rw [dist_eq_norm]
      have hle := norm_le_sum_abs_eucl (γ₂ - γ)
      rw [Fin.sum_univ_three] at hle
      have hc : |(γ₂ - γ) 0| = 0 ∧ |(γ₂ - γ) 1| = 0 ∧ |(γ₂ - γ) 2| = r / 2 := by
        simp [γ₂, abs_of_pos (half_pos hr)]
      linarith
    have hle := hball γ₂ (Metric.mem_ball.mpr hdist)
    rw [canonicalLossBias_eq_psi hp hq hN γ₂, canonicalLossBias_eq_psi hp hq hN γ] at hle
    have hE2 : γ₂ 0 ^ 2 * (1 + 2 * γ₂ 1 * |γ₂ 1|) = E := rfl
    have hB2 : γ₂ 2 - γ₂ 0 ^ 2 / 2 = B - r / 2 := by
      change (γ 2 - r / 2) - γ 0 ^ 2 / 2 = _
      dsimp only [B]
      ring
    rw [hE2, hB2] at hle
    exact not_lt.mpr hle hlt

/-- Every point of `gammaSaddleSet p q` is a strict saddle point when `p + q ≠ 1`. -/
theorem saddle_of_mem_gammaSaddleSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {γ : EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ gammaSaddleSet p q) :
    HasGradientAt (canonicalLossBias p q hp hq N) 0 γ ∧
      ¬ IsLocalMin (canonicalLossBias p q hp hq N) γ ∧
      ¬ IsLocalMax (canonicalLossBias p q hp hq N) γ ∧
      (∀ r > 0, ∃ γ₁ ∈ Metric.ball γ r,
        canonicalLossBias p q hp hq N γ₁ < canonicalLossBias p q hp hq N γ) ∧
      (∀ r > 0, ∃ γ₂ ∈ Metric.ball γ r,
        canonicalLossBias p q hp hq N γ < canonicalLossBias p q hp hq N γ₂) := by
  have hmem := hγ
  rw [mem_gammaSaddleSet_iff] at hγ
  have hgrad : HasGradientAt (canonicalLossBias p q hp hq N) 0 γ := by
    have hset := setOf_hasGradientAt_canonicalLossBias hp hq hN
    exact (Set.mem_ofPred_eq.mp (hset.symm ▸ Or.inr hmem))
  have hgt_ball : ∀ r > 0, ∃ γ₂ ∈ Metric.ball γ r,
      canonicalLossBias p q hp hq N γ < canonicalLossBias p q hp hq N γ₂ := by
    intro r hr
    by_contra hnone
    push Not at hnone
    exact not_isLocalMax_canonicalLossBias hp hq hN γ
      (Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun y hy ↦ hnone y hy⟩)
  have hlt_ball : ∀ r > 0, ∃ γ₁ ∈ Metric.ball γ r,
      canonicalLossBias p q hp hq N γ₁ < canonicalLossBias p q hp hq N γ := by
    intro r hr
    have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
    have ⟨w', hw'_dist, hw'_neg⟩ : ∃ w' : ℝ, |w' - γ 1| < r / 3 ∧
        (p + q - 1) * (1 + 2 * w' * |w'|) < 0 := by
      rcases lt_or_eq_of_le hγ.2.1 with hlt | heq
      · exact ⟨γ 1, by simp [hr], hlt⟩
      · have hw0 : 1 + 2 * γ 1 * |γ 1| = 0 :=
          (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq)
        rcases lt_or_gt_of_ne hpq with hpq_lt | hpq_gt
        · refine ⟨γ 1 + r / 4, ?_, ?_⟩
          · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
            linarith
          · have hgt0 : 0 < 1 + 2 * (γ 1 + r / 4) * |γ 1 + r / 4| := by
              rw [← hw0]
              exact strictMono_one_add_two_mul_abs (by linarith)
            exact mul_neg_of_neg_of_pos (by linarith) hgt0
        · refine ⟨γ 1 - r / 4, ?_, ?_⟩
          · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
            linarith
          · have hlt0 : 1 + 2 * (γ 1 - r / 4) * |γ 1 - r / 4| < 0 := by
              rw [← hw0]
              exact strictMono_one_add_two_mul_abs (by linarith)
            exact mul_neg_of_pos_of_neg (by linarith) hlt0
    set c := 1 + 2 * w' * |w'|
    have hslope : Tendsto (slope (fun t : ℝ ↦ phi p q (t * c)) 0) (𝓝[≠] 0)
        (𝓝 (piZero p q * piOne p q * ((p + q - 1) * c))) := by
      have hphi0 : HasDerivAt (fun t : ℝ ↦ phi p q (t * c))
          (piZero p q * piOne p q * ((p + q - 1) * c)) 0 := by
        have hcomp := (hasDerivAt_phi hp hq (0 * c)).comp 0 ((hasDerivAt_id 0).mul_const c)
        rw [zero_mul, ← deriv_phi hp hq 0, deriv_phi_zero hp hq] at hcomp
        simpa [Function.comp_def, mul_assoc] using hcomp
      exact hasDerivAt_iff_tendsto_slope.mp hphi0
    have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), phi p q (t * c) < phi p q 0 := by
      have hlt0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun t : ℝ ↦ phi p q (t * c)) 0 t < 0 :=
        hslope.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hpi hw'_neg))
      filter_upwards [nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht) hlt0,
        eventually_mem_nhdsWithin] with t ht htpos
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htpos), zero_mul, zero_mul] at ht
      linarith
    have hsq_tend : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (eventually_mem_nhdsWithin.mono fun e (he : 0 < e) ↦ pow_pos he 2)
    have hcont_b : ContinuousAt (fun e : ℝ ↦ optimalBias2D p q e w') 0 := by
      have h1 : ContinuousAt (fun e : ℝ ↦ optimalShift p q (e ^ 2 * c)) 0 := by
        simpa [Function.comp_def] using
          ContinuousAt.comp (g := optimalShift p q) (f := fun e : ℝ ↦ e ^ 2 * c)
            (analyticOnNhd_optimalShift hp hq (0 ^ 2 * c) (Set.mem_univ _)).continuousAt
            (((continuous_pow 2).mul_const c).continuousAt (x := (0 : ℝ)))
      exact h1.add (((continuous_pow 2).continuousAt (x := (0 : ℝ))).div_const 2)
    have hev_b : ∀ᶠ e in 𝓝[>] (0 : ℝ), |optimalBias2D p q e w' - γ 2| < r / 3 := by
      have h0 : optimalBias2D p q 0 w' = γ 2 := by
        rw [optimalBias2D_zero_e hp hq w', hγ.2.2]
      exact ((hcont_b.sub continuousAt_const).abs.eventually
        (gt_mem_nhds (by simp [h0, hr]))).filter_mono nhdsWithin_le_nhds
    have hev_e : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < r / 3 :=
      ((continuousAt_id : ContinuousAt id (0 : ℝ)).eventually
        (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
    obtain ⟨e, he_pos, he_lt, hb_lt, hphi_lt⟩ :=
      (eventually_mem_nhdsWithin.and (hev_e.and (hev_b.and (hsq_tend.eventually hev_neg)))).exists
    set γ₁ : EuclideanSpace ℝ (Fin 3) := !₂[e, w', optimalBias2D p q e w']
    refine ⟨γ₁, Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_eq_norm]
      have hle := norm_le_sum_abs_eucl (γ₁ - γ)
      rw [Fin.sum_univ_three] at hle
      have hc0 : |(γ₁ - γ) 0| = e := by simp [γ₁, hγ.1, abs_of_pos he_pos]
      have hc1 : |(γ₁ - γ) 1| = |w' - γ 1| := rfl
      have hc2 : |(γ₁ - γ) 2| = |optimalBias2D p q e w' - γ 2| := rfl
      linarith
    · rw [canonicalLossBias_eq_marginalEntropy_of_mem_gammaSaddleSet hp hq hN hmem,
        ← phi_zero_eq_marginalEntropy hp hq, canonicalLossBias_eq_psi hp hq hN γ₁]
      change psi p q (e ^ 2 * c) (optimalBias2D p q e w' - e ^ 2 / 2) < _
      rw [optimalBias2D_sub_half_sq]
      exact hphi_lt
  have hnotmin : ¬ IsLocalMin (canonicalLossBias p q hp hq N) γ := fun hmin ↦ by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff_ball] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    obtain ⟨γ₁, hmem1, hlt1⟩ := hlt_ball r hr
    exact not_lt.mpr (hball γ₁ hmem1) hlt1
  exact ⟨hgrad, hnotmin, not_isLocalMax_canonicalLossBias hp hq hN γ, hlt_ball, hgt_ball⟩

/-- Characterization of bad local minima in 3D:
`IsLocalMin L γ ∧ entropyRate p q < L γ ↔ γ ∈ gammaLocalMinSet p q`. -/
theorem isBadLocalMin_canonicalLossBias_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (γ : EuclideanSpace ℝ (Fin 3)) :
    (IsLocalMin (canonicalLossBias p q hp hq N) γ ∧
        entropyRate p q < canonicalLossBias p q hp hq N γ) ↔
      γ ∈ gammaLocalMinSet p q := by
  constructor
  · rintro ⟨hmin, hgt⟩
    have hg := hasGradientAt_canonicalLossBias_explicit hp hq hN γ
    have hgrad0 : HasGradientAt (canonicalLossBias p q hp hq N) 0 γ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← hmin.hasFDerivAt_eq_zero hg.differentiableAt.hasFDerivAt]
      exact hg.differentiableAt.hasFDerivAt
    have hmem : γ ∈ gammaGlobalSet p q ∪ gammaLocalMinSet p q ∪ gammaSaddleSet p q := by
      rw [← setOf_hasGradientAt_canonicalLossBias hp hq hN]
      exact hgrad0
    rcases hmem with (h1 | h1) | h1
    · rw [canonicalLossBias_eq_entropyRate_of_mem_gammaGlobalSet hp hq hN h1] at hgt
      exact absurd hgt (lt_irrefl _)
    · exact h1
    · exact absurd hmin (saddle_of_mem_gammaSaddleSet hp hq hpq hN h1).2.1
  · exact isLocalMin_of_mem_gammaLocalMinSet hp hq hpq hN

/-- Characterization of strict saddle points in 3D:
`(HasGradientAt L 0 γ ∧ ¬ IsLocalMin L γ ∧ ¬ IsLocalMax L γ) ↔ γ ∈ gammaSaddleSet p q`. -/
theorem isSaddle_canonicalLossBias_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (γ : EuclideanSpace ℝ (Fin 3)) :
    (HasGradientAt (canonicalLossBias p q hp hq N) 0 γ ∧
        ¬ IsLocalMin (canonicalLossBias p q hp hq N) γ ∧
        ¬ IsLocalMax (canonicalLossBias p q hp hq N) γ) ↔
      γ ∈ gammaSaddleSet p q := by
  constructor
  · rintro ⟨hgrad, hnotmin, _⟩
    have hmem : γ ∈ gammaGlobalSet p q ∪ gammaLocalMinSet p q ∪ gammaSaddleSet p q := by
      rw [← setOf_hasGradientAt_canonicalLossBias hp hq hN]
      exact hgrad
    rcases hmem with (h1 | h1) | h1
    · exact absurd (((isMinOn_canonicalLossBias_iff hp hq hN γ).mpr h1).isLocalMin
        Filter.univ_mem) hnotmin
    · exact absurd (isLocalMin_of_mem_gammaLocalMinSet hp hq hpq hN h1).1 hnotmin
    · exact h1
  · intro hγ
    have hs := saddle_of_mem_gammaSaddleSet hp hq hpq hN hγ
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Strict ordering of loss values across 3D critical sets:
`H(x_{n+1}|x_n) = L(γ_*) < L(γ_min) = L(γ_sad) = H(x_{n+1})`. -/
theorem canonicalLossBias_strict_ordering {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {γStar γMin γSad : EuclideanSpace ℝ (Fin 3)}
    (hStar : γStar ∈ gammaGlobalSet p q) (hMin : γMin ∈ gammaLocalMinSet p q)
    (hSad : γSad ∈ gammaSaddleSet p q) :
    entropyRate p q = canonicalLossBias p q hp hq N γStar ∧
      canonicalLossBias p q hp hq N γStar < canonicalLossBias p q hp hq N γMin ∧
      canonicalLossBias p q hp hq N γMin = canonicalLossBias p q hp hq N γSad ∧
      canonicalLossBias p q hp hq N γSad = marginalEntropy p q := by
  rw [canonicalLossBias_eq_entropyRate_of_mem_gammaGlobalSet hp hq hN hStar,
    canonicalLossBias_eq_marginalEntropy_of_mem_gammaLocalMinSet hp hq hN hMin,
    canonicalLossBias_eq_marginalEntropy_of_mem_gammaSaddleSet hp hq hN hSad]
  exact ⟨rfl, entropyRate_lt_marginalEntropy hp hq hpq, rfl, rfl⟩

end CanonicalBiasLandscape

end Papers.arxiv_2406_03072
