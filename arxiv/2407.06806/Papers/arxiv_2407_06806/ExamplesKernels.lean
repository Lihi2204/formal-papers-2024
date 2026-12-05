module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineSobolev
public import Papers.arxiv_2407_06806.ShotNoise

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Kernels, Dickman Subordinator, and Reflection Symmetry Examples

Formalization of Parts (1), (2), and (4) of the worked example in Evgeny Spodarev, *A Fubini-type
limit theorem for the integrated hyperuniform infinitely divisible moving averages*
(`arXiv:2407.06806`, Section 3):

1. **Bilateral exponential and polynomial-exponential kernels**: regularity in
   `C^1(ℝ) ∩ W^{1,1}(ℝ)` a.e., vanishing total integral and drifts of the weak derivatives, the
   general linear stochastic integral `levyLinearIntegralReal`, and the signed two-sided
   Ornstein–Uhlenbeck splitting identity for `x ↦ Real.sign x * Real.exp (-|x|)`.
2. **Dickman subordinator and whole-line antiderivative constructor**: `dickmanLevyMeasure` and
   its first two moments, together with the `W^{1,1}(ℝ)` constructor `w11OfLeftTailIntegral` from
   `∫_{-∞}^· f(t) dt ∈ L^1(ℝ)`.
3. **Reflection symmetry**: spatial reflection symmetry at `m = 1, l_1 = 0` and exact negation
   symmetry of the two-endpoint limit field `cornerLimitFieldReal`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.W1p
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_06806

/-! ### Part (1): Bilateral exponential and polynomial-exponential kernels in `W^{1,1}(ℝ)` -/

section ExponentialAndPolyKernels

private lemma measurable_realSign : Measurable (Real.sign : ℝ → ℝ) := by
  have h : (Real.sign : ℝ → ℝ) = fun x ↦ if x < 0 then -1 else if 0 < x then 1 else 0 := by
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [Real.sign_of_neg hx, hx]
    · simp
    · simp [Real.sign_of_pos hx, hx, hx.not_gt]
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma rosinskiShiftDriftReal_eq_zero_of_odd {ν : Measure ℝ} [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hodd : ∀ x : ℝ, f (-x) = -f x) : rosinskiShiftDriftReal ν f = 0 := by
  let χ : ℝ → ℝ := {u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ)
  let H : ℝ × ℝ → ℝ := fun p ↦ p.2 * f p.1 * (χ (p.2 * f p.1) - χ p.2)
  have hHm : AEStronglyMeasurable H (volume.prod ν) := by
    let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f
    have h1 : Measurable fun p : ℝ × ℝ ↦ p.2 * f₀ p.1 :=
      measurable_snd.mul (hf.aestronglyMeasurable.measurable_mk.comp measurable_fst)
    have hχ : Measurable χ :=
      measurable_const.indicator (measurableSet_le continuous_abs.measurable measurable_const)
    have hmk : H =ᵐ[volume.prod ν]
        fun p : ℝ × ℝ ↦ p.2 * f₀ p.1 * (χ (p.2 * f₀ p.1) - χ p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.aestronglyMeasurable.ae_eq_mk]
        with p hp
      dsimp only [H]; rw [hp]
    exact ((h1.mul ((hχ.comp h1).sub (hχ.comp measurable_snd))).aestronglyMeasurable).congr
      hmk.symm
  have hHint : Integrable H (volume.prod ν) := by
    refine (hf.norm.mul_prod hν).mono' hHm (Eventually.of_forall fun p ↦ ?_)
    have hχ_le : |χ (p.2 * f p.1) - χ p.2| ≤ 1 := by
      dsimp only [χ]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |p.2| |f p.1|]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hχ_le
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, p.2)
  have hcomp : ∫ p, H (T p) ∂(volume.prod ν) = ∫ p, H p ∂(volume.prod ν) :=
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id ν)).integral_comp
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding H
  have hHT : ∀ p : ℝ × ℝ, H (T p) = -H p := fun p ↦ by
    dsimp only [H, T, χ]
    simp only [hodd p.1, mul_neg, Set.indicator_apply, Set.mem_ofPred_eq, abs_neg, Pi.one_apply]
    ring
  rw [rosinskiShiftDriftReal_def, levyControlMeasureReal_def]
  change ∫ p, H p ∂(volume.prod ν) = 0
  simp_rw [hHT, integral_neg] at hcomp; linarith

/-- Measurability of the weak derivative `x ↦ -Real.sign x * Real.exp (-|x|)`. -/
theorem measurable_expAbsWeakDeriv :
    Measurable (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) :=
  measurable_realSign.neg.mul (Real.continuous_exp.comp continuous_abs.neg).measurable

/-- The weak derivative `x ↦ -Real.sign x * Real.exp (-|x|)` of `TauCeti.W1p.realLineExpAbs`
belongs to `L^1(ℝ)`. -/
theorem integrable_expAbsWeakDeriv :
    Integrable (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) volume :=
  (integrable_gradient_w11 realLineExpAbs).congr gradient_realLineExpAbs_ae

/-- The weak derivative of `TauCeti.W1p.realLineExpAbs` has vanishing integral on `ℝ`. -/
theorem integral_expAbsWeakDeriv_eq_zero : ∫ x : ℝ, -Real.sign x * Real.exp (-|x|) = 0 :=
  (integral_congr_ae gradient_realLineExpAbs_ae).symm.trans
    (integral_gradient_eq_zero realLineExpAbs)

/-- The shot-noise centering drift vanishes for the bilateral exponential weak derivative. -/
theorem shotNoiseDriftReal_expAbsWeakDeriv_eq_zero (ν : Measure ℝ) :
    shotNoiseDriftReal ν (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) = 0 := by
  rw [shotNoiseDriftReal_def, integral_expAbsWeakDeriv_eq_zero, zero_mul]

/-- The Rosiński shift drift vanishes for the bilateral exponential weak derivative when
`∫ |y| ν(dy) < ∞`. -/
theorem rosinskiShiftDriftReal_expAbsWeakDeriv_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) :
    rosinskiShiftDriftReal ν (fun x : ℝ ↦ -Real.sign x * Real.exp (-|x|)) = 0 :=
  rosinskiShiftDriftReal_eq_zero_of_odd hν integrable_expAbsWeakDeriv fun x ↦ by
    rw [Real.sign_neg, abs_neg]; ring

/-- Measurability of the polynomial-exponential weak derivative
`x ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)`. -/
theorem measurable_expNegPolyWeakDeriv (P : Polynomial ℝ) :
    Measurable (fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)) :=
  (P.derivative.continuous.neg.mul (Real.continuous_exp.comp P.continuous.neg)).measurable

/-- For any real polynomial `P` of even degree `≥ 2` with `0 < P.leadingCoeff`, the weak
derivative `x ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)` of
`TauCeti.W1p.realLineExpNegPoly P hdeg heven hlead` belongs to `L^1(ℝ)`. -/
theorem integrable_expNegPolyWeakDeriv (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    Integrable (fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)) volume :=
  (integrable_gradient_w11 (realLineExpNegPoly P hdeg heven hlead)).congr
    (gradient_realLineExpNegPoly_ae P hdeg heven hlead)

/-- The weak derivative of `TauCeti.W1p.realLineExpNegPoly P hdeg heven hlead` has vanishing
integral on `ℝ`. -/
theorem integral_expNegPolyWeakDeriv_eq_zero (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∫ x : ℝ, -(P.derivative.eval x) * Real.exp (-P.eval x) = 0 :=
  (integral_congr_ae (gradient_realLineExpNegPoly_ae P hdeg heven hlead)).symm.trans
    (integral_gradient_eq_zero (realLineExpNegPoly P hdeg heven hlead))

/-- The shot-noise centering drift vanishes for the polynomial-exponential weak derivative. -/
theorem shotNoiseDriftReal_expNegPolyWeakDeriv_eq_zero (ν : Measure ℝ) (P : Polynomial ℝ)
    (hdeg : 2 ≤ P.natDegree) (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) :
    shotNoiseDriftReal ν (fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)) = 0 := by
  rw [shotNoiseDriftReal_def, integral_expNegPolyWeakDeriv_eq_zero P hdeg heven hlead, zero_mul]

/-- The Rosiński shift drift vanishes for a symmetric even-degree polynomial-exponential weak
derivative when `∫ |y| ν(dy) < ∞`. -/
theorem rosinskiShiftDriftReal_expNegPolyWeakDeriv_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) (P : Polynomial ℝ) (hdeg : 2 ≤ P.natDegree)
    (heven : Even P.natDegree) (hlead : 0 < P.leadingCoeff) (hPsym : P.comp (-Polynomial.X) = P) :
    rosinskiShiftDriftReal ν (fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x)) = 0 := by
  refine rosinskiShiftDriftReal_eq_zero_of_odd hν
    (integrable_expNegPolyWeakDeriv P hdeg heven hlead) fun x ↦ ?_
  have hPval : P.eval (-x) = P.eval x := by
    simpa [Polynomial.eval_comp] using congrArg (fun Q : Polynomial ℝ ↦ Q.eval x) hPsym
  have hPdval : P.derivative.eval (-x) = -P.derivative.eval x := by
    have h := congrArg (fun Q : Polynomial ℝ ↦ Q.eval x) (congrArg Polynomial.derivative hPsym)
    rw [Polynomial.derivative_comp, Polynomial.derivative_neg, Polynomial.derivative_X] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_comp, Polynomial.eval_X] at h
    linarith
  rw [hPval, hPdval]; ring

/-- Every polynomial-exponential kernel `x ↦ Real.exp (-P.eval x)` is `C^1` on `ℝ`. -/
theorem contDiff_expNegPoly (P : Polynomial ℝ) :
    ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-P.eval x)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-P.eval t))
      (-(P.derivative.eval x) * Real.exp (-P.eval x)) x := fun x ↦ by
    convert ((P.hasDerivAt x).fun_neg).exp using 1
    ring
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ Real.exp (-P.eval x)) =
      fun x : ℝ ↦ -(P.derivative.eval x) * Real.exp (-P.eval x) from
    funext fun x ↦ (hd x).deriv]
  exact P.derivative.continuous.neg.mul (Real.continuous_exp.comp P.continuous.neg)

/-- The bilateral exponential kernel `t ↦ Real.exp (-|t|)` is differentiable at every
`x ≠ 0`. -/
theorem differentiableAt_expAbs_ne_zero (x : ℝ) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Real.exp (-|t|)) x := by
  rcases hx.lt_or_gt with hlt | hgt
  · have hev : (fun t : ℝ ↦ Real.exp (-|t|)) =ᶠ[𝓝 x] Real.exp :=
      eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦ by rw [abs_of_neg ht, neg_neg]
    exact Real.differentiableAt_exp.congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ ↦ Real.exp (-|t|)) =ᶠ[𝓝 x] fun t ↦ Real.exp (-t) :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht ↦ by rw [abs_of_pos ht]
    exact (hasDerivAt_neg x).exp.differentiableAt.congr_of_eventuallyEq hev

/-- General-kernel linear stochastic integral `∫_ℝ h(x) Λ(dx)` on `levyControlMeasureReal ν`. -/
def levyLinearIntegralReal (ν : Measure ℝ) [SigmaFinite ν] (h : ℝ → ℝ)
    (θ : Measure (ℝ × ℝ)) : ℝ :=
  poissonIntegral (levyControlMeasureReal ν) (fun p : ℝ × ℝ ↦ p.2 * h p.1) θ +
    ∫ p : ℝ × ℝ, p.2 * h p.1 *
      (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * h p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasureReal ν)

/-- Definitional expansion of `levyLinearIntegralReal`. -/
theorem levyLinearIntegralReal_def (ν : Measure ℝ) [SigmaFinite ν] (h : ℝ → ℝ)
    (θ : Measure (ℝ × ℝ)) :
    levyLinearIntegralReal ν h θ =
      poissonIntegral (levyControlMeasureReal ν) (fun p : ℝ × ℝ ↦ p.2 * h p.1) θ +
        ∫ p : ℝ × ℝ, p.2 * h p.1 *
          (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * h p.1)) -
            ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasureReal ν) :=
  (rfl)

/-- A shifted linear stochastic integral equals the corresponding stationary moving average. -/
theorem levyLinearIntegralReal_shift_eq_idMovingAverageReal (ν : Measure ℝ) [SigmaFinite ν]
    (f : ℝ → ℝ) (t : ℝ) (θ : Measure (ℝ × ℝ)) :
    levyLinearIntegralReal ν (fun s : ℝ ↦ f (t - s)) θ = idMovingAverageReal ν f t θ := by
  rw [levyLinearIntegralReal_def, idMovingAverageReal_apply,
    ← rosinskiShiftDriftReal_eq_shift ν f t]
  simp only [funext (shiftKernelReal_apply f t)]

/-- Shot-noise representation of `levyLinearIntegralReal ν h` for `h ∈ L^1(ℝ)` and
`∫ |y| ν(dy) < ∞`. -/
theorem levyLinearIntegralReal_ae_eq_shotNoise {ν : Measure ℝ} [SigmaFinite ν]
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh1 : Integrable h volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) :
    levyLinearIntegralReal ν h =ᵐ[(levyControlMeasureReal ν).poissonLaw]
      fun θ ↦ (∫ p : ℝ × ℝ, p.2 * h p.1 ∂θ) -
        (∫ s : ℝ, h s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν := by
  let f : ℝ → ℝ := fun s ↦ h (-s)
  have hf_meas : Measurable f := hh_meas.comp measurable_neg
  have hf1 : Integrable f volume :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hh1
  have hshift : levyLinearIntegralReal ν h = fun θ ↦ idMovingAverageReal ν f 0 θ :=
    funext fun θ ↦ by
      simpa only [f, zero_sub, neg_neg] using
        levyLinearIntegralReal_shift_eq_idMovingAverageReal ν f 0 θ
  rw [hshift]
  filter_upwards [idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 0] with θ hθ
  rw [hθ, shotNoiseDriftReal_def]
  simp only [f, zero_sub, neg_neg, integral_neg_eq_self]

/-- Pointwise kernel splitting identity for the signed two-sided Ornstein–Uhlenbeck kernel. -/
theorem signedExpAbs_split_eq (t x : ℝ) :
    Real.sign (t - x) * Real.exp (-|t - x|) =
      Real.exp (-t) * ((Set.Iio t).indicator Real.exp x) -
        Real.exp t * ((Set.Ioi t).indicator (fun s : ℝ ↦ Real.exp (-s)) x) := by
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hpos : 0 < t - x := sub_pos.mpr hlt
    rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos, Set.indicator_of_mem hlt,
      Set.indicator_of_notMem (not_lt.mpr hlt.le), mul_zero, sub_zero, ← Real.exp_add]
    congr 1; ring
  · rw [sub_self, Real.sign_zero, zero_mul, Set.indicator_of_notMem (lt_irrefl x),
      Set.indicator_of_notMem (lt_irrefl x), mul_zero, mul_zero, sub_self]
  · have hneg : t - x < 0 := sub_neg.mpr hgt
    rw [Real.sign_of_neg hneg, neg_one_mul, abs_of_neg hneg,
      Set.indicator_of_notMem (not_lt.mpr hgt.le), Set.indicator_of_mem hgt,
      mul_zero, zero_sub, ← Real.exp_add, neg_inj]
    congr 1; ring

/-- Measurability of the signed bilateral exponential kernel
`x ↦ Real.sign x * Real.exp (-|x|)`. -/
theorem measurable_signedExpAbs :
    Measurable (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) :=
  measurable_realSign.mul (Real.continuous_exp.comp continuous_abs.neg).measurable

/-- Integrability of `x ↦ Real.sign x * Real.exp (-|x|)` on `ℝ`. -/
theorem integrable_signedExpAbs :
    Integrable (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) volume := by
  have heq : (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) =
      fun x : ℝ ↦ -(-Real.sign x * Real.exp (-|x|)) := funext fun x ↦ by ring
  rw [heq]
  exact integrable_expAbsWeakDeriv.neg

/-- The signed bilateral exponential kernel has vanishing integral on `ℝ`. -/
theorem integral_signedExpAbs_eq_zero : ∫ x : ℝ, Real.sign x * Real.exp (-|x|) = 0 := by
  have heq : (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) =
      fun x : ℝ ↦ -(-Real.sign x * Real.exp (-|x|)) := funext fun x ↦ by ring
  rw [heq, integral_neg, integral_expAbsWeakDeriv_eq_zero, neg_zero]

/-- The shot-noise centering drift vanishes for `x ↦ Real.sign x * Real.exp (-|x|)`. -/
theorem shotNoiseDriftReal_signedExpAbs_eq_zero (ν : Measure ℝ) :
    shotNoiseDriftReal ν (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) = 0 := by
  rw [shotNoiseDriftReal_def, integral_signedExpAbs_eq_zero, zero_mul]

/-- The Rosiński shift drift vanishes for `x ↦ Real.sign x * Real.exp (-|x|)` when
`∫ |y| ν(dy) < ∞`. -/
theorem rosinskiShiftDriftReal_signedExpAbs_eq_zero {ν : Measure ℝ} [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) :
    rosinskiShiftDriftReal ν (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) = 0 :=
  rosinskiShiftDriftReal_eq_zero_of_odd hν integrable_signedExpAbs fun x ↦ by
    rw [Real.sign_neg, abs_neg]; ring

/-- **Signed two-sided ID Ornstein–Uhlenbeck splitting identity**: `X(t)` driven by
`Real.sign x * Real.exp (-|x|)` decomposes almost surely as the difference of the forward and
backward exponential Ornstein–Uhlenbeck stochastic integrals. -/
theorem idMovingAverageReal_signedExpAbs_eq_split {ν : Measure ℝ} [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    idMovingAverageReal ν (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) t =ᵐ[
        (levyControlMeasureReal ν).poissonLaw]
      fun θ ↦ Real.exp (-t) * levyLinearIntegralReal ν ((Set.Iio t).indicator Real.exp) θ -
        Real.exp t *
          levyLinearIntegralReal ν ((Set.Ioi t).indicator (fun s ↦ Real.exp (-s))) θ := by
  let h₁ : ℝ → ℝ := (Set.Iio t).indicator Real.exp
  let h₂ : ℝ → ℝ := (Set.Ioi t).indicator (fun s : ℝ ↦ Real.exp (-s))
  have hh₁_meas : Measurable h₁ := Real.continuous_exp.measurable.indicator measurableSet_Iio
  have hh₂_meas : Measurable h₂ :=
    (Real.continuous_exp.comp continuous_neg).measurable.indicator measurableSet_Ioi
  have hh₁_int : Integrable h₁ volume :=
    ((integrableOn_exp_Iic t).mono_set Set.Iio_subset_Iic_self).integrable_indicator
      measurableSet_Iio
  have hh₂_int : Integrable h₂ volume :=
    (integrableOn_exp_neg_Ioi t).integrable_indicator measurableSet_Ioi
  have hk₁_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * h₁ p.1) :=
    measurable_snd.mul (hh₁_meas.comp measurable_fst)
  have hk₂_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * h₂ p.1) :=
    measurable_snd.mul (hh₂_meas.comp measurable_fst)
  have hk₁_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * h₁ p.1) (levyControlMeasureReal ν) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id ν)
    rw [levyControlMeasureReal_def]
    exact (hmp.integrable_comp_of_integrable
      (by simpa using shiftKernel_integrable_gen hh₁_int hν (0 : ℝ))).congr
      (ae_of_all _ fun _ ↦ by simp)
  have hk₂_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * h₂ p.1) (levyControlMeasureReal ν) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id ν)
    rw [levyControlMeasureReal_def]
    exact (hmp.integrable_comp_of_integrable
      (by simpa using shiftKernel_integrable_gen hh₂_int hν (0 : ℝ))).congr
      (ae_of_all _ fun _ ↦ by simp)
  have hdrift_cancel :
      Real.exp (-t) * (∫ s : ℝ, h₁ s) - Real.exp t * (∫ s : ℝ, h₂ s) = 0 := by
    have h1 : Real.exp (-t) * (∫ s : ℝ, h₁ s) = ∫ s : ℝ, Real.exp (-t) * h₁ s :=
      (integral_const_mul _ _).symm
    have h2 : Real.exp t * (∫ s : ℝ, h₂ s) = ∫ s : ℝ, Real.exp t * h₂ s :=
      (integral_const_mul _ _).symm
    rw [h1, h2, ← integral_sub (hh₁_int.const_mul _) (hh₂_int.const_mul _)]
    have heq : (fun x : ℝ ↦ Real.exp (-t) * h₁ x - Real.exp t * h₂ x) =
        fun x : ℝ ↦ Real.sign (t - x) * Real.exp (-|t - x|) :=
      funext fun x ↦ (signedExpAbs_split_eq t x).symm
    rw [heq, MeasureTheory.integral_sub_left_eq_self
      (fun x : ℝ ↦ Real.sign x * Real.exp (-|x|)) volume t, integral_signedExpAbs_eq_zero]
  filter_upwards
    [idMovingAverageReal_ae_eq_shotNoise measurable_signedExpAbs integrable_signedExpAbs hν t,
    levyLinearIntegralReal_ae_eq_shotNoise hh₁_meas hh₁_int hν,
    levyLinearIntegralReal_ae_eq_shotNoise hh₂_meas hh₂_int hν,
    ae_integrable_poissonLaw (levyControlMeasureReal ν) hk₁_meas hk₁_int,
    ae_integrable_poissonLaw (levyControlMeasureReal ν) hk₂_meas hk₂_int]
    with θ hX hL₁ hL₂ hi₁ hi₂
  rw [hX, hL₁, hL₂, shotNoiseDriftReal_signedExpAbs_eq_zero, sub_zero]
  have hm₁ : Real.exp (-t) * (∫ p : ℝ × ℝ, p.2 * h₁ p.1 ∂θ) =
      ∫ p : ℝ × ℝ, Real.exp (-t) * (p.2 * h₁ p.1) ∂θ :=
    (integral_const_mul _ _).symm
  have hm₂ : Real.exp t * (∫ p : ℝ × ℝ, p.2 * h₂ p.1 ∂θ) =
      ∫ p : ℝ × ℝ, Real.exp t * (p.2 * h₂ p.1) ∂θ :=
    (integral_const_mul _ _).symm
  have hsub : Real.exp (-t) * (∫ p : ℝ × ℝ, p.2 * h₁ p.1 ∂θ) -
      Real.exp t * (∫ p : ℝ × ℝ, p.2 * h₂ p.1 ∂θ) =
      ∫ p : ℝ × ℝ, p.2 * (Real.sign (t - p.1) * Real.exp (-|t - p.1|)) ∂θ := by
    rw [hm₁, hm₂, ← integral_sub (hi₁.const_mul _) (hi₂.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [signedExpAbs_split_eq t p.1]
    ring
  have hc : Real.exp (-t) * ((∫ s : ℝ, h₁ s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν) -
      Real.exp t * ((∫ s : ℝ, h₂ s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν) = 0 := by
    calc Real.exp (-t) * ((∫ s : ℝ, h₁ s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν) -
          Real.exp t * ((∫ s : ℝ, h₂ s) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν)
        = (Real.exp (-t) * (∫ s : ℝ, h₁ s) - Real.exp t * (∫ s : ℝ, h₂ s)) *
            ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν := by ring
      _ = 0 := by rw [hdrift_cancel, zero_mul]
  linarith

end ExponentialAndPolyKernels

/-! ### Part (2): Dickman subordinator and whole-line antiderivative constructor -/

section DickmanAndLeftTail

/-- Lévy measure `ν(dy) = y⁻¹ 1_{(0, 1)}(y) dy` of the Dickman subordinator. -/
def dickmanLevyMeasure : Measure ℝ :=
  volume.withDensity fun y : ℝ ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y)

/-- Definitional expansion of `dickmanLevyMeasure`. -/
theorem dickmanLevyMeasure_def :
    dickmanLevyMeasure = volume.withDensity fun y : ℝ ↦
      ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y) := (rfl)

private lemma measurable_dickmanDensity :
    Measurable fun y : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y :=
  measurable_id.inv.indicator measurableSet_Ioo

/-- `dickmanLevyMeasure` is `σ`-finite. -/
instance instSigmaFiniteDickmanLevyMeasure : SigmaFinite dickmanLevyMeasure := by
  rw [dickmanLevyMeasure_def]; infer_instance

private lemma dickman_mul_toReal_eq (f : ℝ → ℝ) :
    (fun y : ℝ ↦
      f y * (ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ t⁻¹) y)).toReal) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun y : ℝ ↦ f y * y⁻¹) := by
  ext y; by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · simp [hy, ENNReal.toReal_ofReal (inv_nonneg.mpr hy.1.le)]
  · simp [hy]

/-- The first absolute moment `y ↦ |y|` is integrable under `dickmanLevyMeasure`. -/
theorem integrable_abs_dickmanLevyMeasure : Integrable (fun y : ℝ ↦ |y|) dickmanLevyMeasure := by
  rw [dickmanLevyMeasure_def, integrable_withDensity_iff measurable_dickmanDensity.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), dickman_mul_toReal_eq,
    Set.indicator_congr fun y hy ↦ by rw [abs_of_pos hy.1, mul_inv_cancel₀ hy.1.ne']]
  exact (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤)).integrable_indicator
    measurableSet_Ioo

/-- Total first moment `∫_ℝ |y| ν(dy) = 1` of the Dickman subordinator. -/
theorem integral_abs_dickmanLevyMeasure_eq_one : ∫ y : ℝ, |y| ∂dickmanLevyMeasure = 1 := by
  rw [dickmanLevyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_dickmanDensity.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, mul_comm _ (|_|)]
  rw [dickman_mul_toReal_eq,
    Set.indicator_congr fun y hy ↦ by rw [abs_of_pos hy.1, mul_inv_cancel₀ hy.1.ne'],
    integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioo]
  norm_num

/-- `dickmanLevyMeasure` is a valid real Lévy measure (`∫ min(y^2, 1) ν(dy) < ∞`). -/
theorem isLevyMeasureReal_dickmanLevyMeasure : IsLevyMeasureReal dickmanLevyMeasure :=
  isLevyMeasureReal_of_integrable_abs integrable_abs_dickmanLevyMeasure

/-- The second moment `y ↦ y ^ 2` is integrable under `dickmanLevyMeasure`. -/
theorem integrable_sq_dickmanLevyMeasure : Integrable (fun y : ℝ ↦ y ^ 2) dickmanLevyMeasure := by
  rw [dickmanLevyMeasure_def, integrable_withDensity_iff measurable_dickmanDensity.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), dickman_mul_toReal_eq,
    Set.indicator_congr (g := fun y : ℝ ↦ y) fun y hy ↦ by
      dsimp only; field_simp [hy.1.ne']]
  exact ((continuousOn_id (s := Set.Icc (0 : ℝ) 1)).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo

/-- Total second moment `∫_ℝ y^2 ν(dy) = 1 / 2` of the Dickman subordinator. -/
theorem integral_sq_dickmanLevyMeasure_eq_half : ∫ y : ℝ, y ^ 2 ∂dickmanLevyMeasure = 1 / 2 := by
  rw [dickmanLevyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_dickmanDensity.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, mul_comm _ (_ ^ 2)]
  rw [dickman_mul_toReal_eq,
    Set.indicator_congr (g := fun y : ℝ ↦ y) fun y hy ↦ by
      dsimp only; field_simp [hy.1.ne'],
    integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma leftTailIntegral_ftc {f : ℝ → ℝ} (hf1 : Integrable f volume) {a b : ℝ}
    (hab : a ≤ b) :
    (∫ t in Set.Iic b, f t) - (∫ t in Set.Iic a, f t) = ∫ t in a..b, f t := by
  rw [← Set.Iic_union_Ioc_eq_Iic hab,
    setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hf1.integrableOn hf1.integrableOn,
    intervalIntegral.integral_of_le hab]
  ring

private lemma continuous_leftTailIntegral {f : ℝ → ℝ} (hf1 : Integrable f volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) := by
  have hprim : Continuous (fun x : ℝ ↦ (∫ t in Set.Iic (0 : ℝ), f t) +
      ∫ t in (0 : ℝ)..x, f t) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hf1.intervalIntegrable) 0)
  refine hprim.congr fun x ↦ ?_
  rcases le_total 0 x with hx | hx
  · linarith [leftTailIntegral_ftc hf1 hx]
  · have hsymm : (∫ t in x..(0 : ℝ), f t) = -∫ t in (0 : ℝ)..x, f t :=
      intervalIntegral.integral_symm 0 x
    linarith [leftTailIntegral_ftc hf1 hx, hsymm]

/-- Constructor producing an element of `W^{1,1}(ℝ)` from `f ∈ L^1(ℝ)` whose left-tail
antiderivative `x ↦ ∫_{-∞}^x f(t) dt` also belongs to `L^1(ℝ)`. -/
def w11OfLeftTailIntegral {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hF1 : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) volume) :
    TauCeti.W1p (volume : Measure ℝ) ⊤ 1 :=
  ofWholeLineFTC (continuous_leftTailIntegral hf1) hF1 hf1
    (fun _ _ hab ↦ leftTailIntegral_ftc hf1 hab)

/-- Pointwise evaluation of `w11OfLeftTailIntegral`: `wholeLineEval` equals the left-tail
integral everywhere on `ℝ`. -/
theorem wholeLineEval_w11OfLeftTailIntegral {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hF1 : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) volume) (x : ℝ) :
    wholeLineEval (w11OfLeftTailIntegral hf1 hF1) x = ∫ t in Set.Iic x, f t :=
  wholeLineEval_ofWholeLineFTC (continuous_leftTailIntegral hf1) hF1 hf1
    (fun _ _ hab ↦ leftTailIntegral_ftc hf1 hab) x

/-- Weak gradient of `w11OfLeftTailIntegral` agrees almost everywhere on `ℝ` with `f`. -/
theorem gradient_w11OfLeftTailIntegral_ae {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hF1 : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) volume) :
    (gradient (w11OfLeftTailIntegral hf1 hF1) : ℝ → ℝ) =ᵐ[volume] f :=
  gradient_ofWholeLineFTC_ae (continuous_leftTailIntegral hf1) hF1 hf1
    (fun _ _ hab ↦ leftTailIntegral_ftc hf1 hab)

/-- Any `f ∈ L^1(ℝ)` whose left-tail antiderivative `x ↦ ∫_{-∞}^x f(t) dt` is also in `L^1(ℝ)`
is automatically antipersistent (`∫_ℝ f(x) dx = 0`). -/
theorem integral_eq_zero_of_integrable_leftTail {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hF1 : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) volume) :
    ∫ x : ℝ, f x = 0 :=
  (integral_congr_ae (gradient_w11OfLeftTailIntegral_ae hf1 hF1)).symm.trans
    (integral_gradient_eq_zero (w11OfLeftTailIntegral hf1 hF1))

end DickmanAndLeftTail

/-! ### Part (4): Reflection symmetry at `m = 1, l_1 = 0` and two-endpoint limit symmetry -/

section ReflectionSymmetry

/-- For `g ∈ W^{1,1}(ℝ)` and a `σ`-finite Lévy measure `ν`, the shot-noise characteristic exponent
at `t = 0` is invariant under the spatial reflection `s ↦ -s`. -/
theorem integral_cexp_neg_I_mul_wholeLineEval_neg_eq
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (ν : Measure ℝ) [SigmaFinite ν] (z : ℝ) :
    ∫ p : ℝ × ℝ,
        (Complex.exp (-Complex.I * (z : ℂ) * (p.2 * wholeLineEval g (-p.1) : ℝ)) - 1)
        ∂(levyControlMeasureReal ν) =
      ∫ p : ℝ × ℝ,
        (Complex.exp (-Complex.I * (z : ℂ) * (p.2 * wholeLineEval g p.1 : ℝ)) - 1)
        ∂(levyControlMeasureReal ν) := by
  rw [levyControlMeasureReal_def]
  exact ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id ν)).integral_comp
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
    fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (p.2 * wholeLineEval g p.1 : ℝ)) - 1

/-- At `m = 1, l_1 = 0`, `-X(0)` with kernel `wholeLineEval g` has the same distribution as
`-X(0)` with reflected kernel `s ↦ wholeLineEval g (-s)`. -/
theorem identDistrib_neg_idMovingAverageReal_zero_reflect
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (ν : Measure ℝ) [SigmaFinite ν]
    (hν : Integrable (fun y : ℝ ↦ |y|) ν) :
    IdentDistrib (fun θ ↦ -idMovingAverageReal ν (wholeLineEval g) 0 θ)
      (fun θ ↦ -idMovingAverageReal ν (fun s ↦ wholeLineEval g (-s)) 0 θ)
      (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  let ℓ : Measure (ℝ × ℝ) := levyControlMeasureReal ν
  let f₁ : ℝ → ℝ := wholeLineEval g
  let f₂ : ℝ → ℝ := fun s ↦ wholeLineEval g (-s)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, p.2)
  have hT : MeasurePreserving T ℓ ℓ := by
    rw [show ℓ = volume.prod ν from levyControlMeasureReal_def ν]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id ν)
  have hT_emb : MeasurableEmbedding T :=
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding
  have hf₂_meas : Measurable f₂ := ((continuous_wholeLineEval g).comp continuous_neg).measurable
  have hf₂_int : Integrable f₂ volume :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      (integrable_wholeLineEval g)
  have hker₂_pi : IsPoissonIntegrable (shiftKernelReal f₂ 0) ℓ :=
    (integrable_abs_implies_rajputRosinskiReal hf₂_meas hf₂_int hν).2.2.2 0
  have hdrift : rosinskiShiftDriftReal ν f₁ = rosinskiShiftDriftReal ν f₂ := by
    rw [rosinskiShiftDriftReal_def, rosinskiShiftDriftReal_def]
    have hcomp := hT.integral_comp hT_emb fun p : ℝ × ℝ ↦
      p.2 * f₂ p.1 * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f₂ p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2))
    dsimp only [T, f₁, f₂] at hcomp ⊢; simpa only [neg_neg] using hcomp
  have hpi_ae : poissonIntegral ℓ (shiftKernelReal f₁ 0) =ᵐ[ℓ.poissonLaw]
      poissonIntegral ℓ (shiftKernelReal f₂ 0) ∘ poissonSuspensionShift T := by
    rw [show shiftKernelReal f₁ 0 = shiftKernelReal f₂ 0 ∘ T by
      ext p; simp [shiftKernelReal_apply, f₁, f₂, T]]
    exact poissonIntegral_comp_measurePreserving ℓ hT hker₂_pi
  have hm₁ : Measurable fun θ ↦ -idMovingAverageReal ν f₁ 0 θ := by
    simp_rw [idMovingAverageReal_apply]
    exact ((measurable_poissonIntegral ℓ (shiftKernelReal f₁ 0)).add measurable_const).neg
  have hm₂ : Measurable fun θ ↦ -idMovingAverageReal ν f₂ 0 θ := by
    simp_rw [idMovingAverageReal_apply]
    exact ((measurable_poissonIntegral ℓ (shiftKernelReal f₂ 0)).add measurable_const).neg
  have hae : (fun θ ↦ -idMovingAverageReal ν f₁ 0 θ) =ᵐ[ℓ.poissonLaw]
      (fun θ ↦ -idMovingAverageReal ν f₂ 0 θ) ∘ poissonSuspensionShift T := by
    filter_upwards [hpi_ae] with θ hθ
    dsimp only [Function.comp_apply]
    rw [idMovingAverageReal_apply, idMovingAverageReal_apply, hθ, Function.comp_apply, hdrift]
  exact ⟨hm₁.aemeasurable, hm₂.aemeasurable,
    (Measure.map_congr hae).trans
      ((Measure.map_map hm₂ (measurable_poissonSuspensionShift hT.measurable)).symm.trans
        (congrArg (Measure.map _) hT.poissonSuspension.map_eq))⟩

/-- Exact negation symmetry of the two-endpoint limiting field `cornerLimitFieldReal ν g l` on
`twoEndpointLimitMeasure ν`. -/
theorem identDistrib_cornerLimitFieldReal_neg (ν : Measure ℝ) [SigmaFinite ν]
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : ℝ) :
    IdentDistrib (fun θ ↦ -cornerLimitFieldReal ν g l θ) (cornerLimitFieldReal ν g l)
      (twoEndpointLimitMeasure ν) (twoEndpointLimitMeasure ν) := by
  have hswap : MeasurePreserving Prod.swap (twoEndpointLimitMeasure ν)
      (twoEndpointLimitMeasure ν) := by
    rw [twoEndpointLimitMeasure_def]
    exact Measure.measurePreserving_swap
  have hm : Measurable (cornerLimitFieldReal ν g l) := by
    simp_rw [funext (cornerLimitFieldReal_apply ν g l), idMovingAverageReal_apply]
    exact (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_fst).sub
      (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_snd)
  have hcomp : (fun θ ↦ -cornerLimitFieldReal ν g l θ) = cornerLimitFieldReal ν g l ∘ Prod.swap :=
    funext fun θ ↦ by
      simp only [Function.comp_apply, cornerLimitFieldReal_apply, Prod.fst_swap, Prod.snd_swap]
      ring
  rw [hcomp]
  exact ⟨(hm.comp hswap.measurable).aemeasurable, hm.aemeasurable,
    by rw [← Measure.map_map hm hswap.measurable, hswap.map_eq]⟩

/-- Multivariate exact negation symmetry of `cornerLimitFieldReal` at finite collections of shifts
`l : Fin m → ℝ`. -/
theorem identDistrib_cornerLimitFieldReal_neg_vec (ν : Measure ℝ) [SigmaFinite ν]
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) {m : ℕ} (l : Fin m → ℝ) :
    IdentDistrib (fun θ (i : Fin m) ↦ -cornerLimitFieldReal ν g (l i) θ)
      (fun θ (i : Fin m) ↦ cornerLimitFieldReal ν g (l i) θ)
      (twoEndpointLimitMeasure ν) (twoEndpointLimitMeasure ν) := by
  have hswap : MeasurePreserving Prod.swap (twoEndpointLimitMeasure ν)
      (twoEndpointLimitMeasure ν) := by
    rw [twoEndpointLimitMeasure_def]
    exact Measure.measurePreserving_swap
  have hm : Measurable fun θ (i : Fin m) ↦ cornerLimitFieldReal ν g (l i) θ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp_rw [funext (cornerLimitFieldReal_apply ν g (l i)), idMovingAverageReal_apply]
    exact (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_fst).sub
      (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_snd)
  have hcomp : (fun θ (i : Fin m) ↦ -cornerLimitFieldReal ν g (l i) θ) =
      (fun θ (i : Fin m) ↦ cornerLimitFieldReal ν g (l i) θ) ∘ Prod.swap :=
    funext fun θ ↦ funext fun i ↦ by
      simp only [Function.comp_apply, cornerLimitFieldReal_apply, Prod.fst_swap, Prod.snd_swap]
      ring
  rw [hcomp]
  exact ⟨(hm.comp hswap.measurable).aemeasurable, hm.aemeasurable,
    by rw [← Measure.map_map hm hswap.measurable, hswap.map_eq]⟩

end ReflectionSymmetry

end Papers.arxiv_2407_06806

end
