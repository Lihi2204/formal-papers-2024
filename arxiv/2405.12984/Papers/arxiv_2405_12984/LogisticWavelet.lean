module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Approximation of the
   Gompertz function with a multilogistic function", arXiv:2405.12984,
   https://arxiv.org/abs/2405.12984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ContinuousWavelet.Admissibility
public import PaperLib.Analysis.Fourier.ContinuousWavelet.Transform
public import Papers.arxiv_2405_12984.GrowthCurves

import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Second-Order Logistic Wavelets and Saturation Recovery

Formalization of Section 2 (the normalized second-order logistic mother wavelet and its children)
and Section 3 (the CWT extremality lemma and exact saturation-level recovery formula) of
Grzegorz Rządkowski, "Approximation of the Gompertz function with a multilogistic function"
(`arXiv:2405.12984`).

## Main declarations

* `Papers.arxiv_2405_12984.logisticMotherWavelet`,
  `Papers.arxiv_2405_12984.logisticMotherWavelet_def`,
  `Papers.arxiv_2405_12984.logisticMotherWavelet_apply`,
  `Papers.arxiv_2405_12984.logisticMotherWavelet_eq_product`,
  `Papers.arxiv_2405_12984.logisticMotherWavelet_eq_sigmoid`,
  `Papers.arxiv_2405_12984.logisticMotherWavelet_eq_sqrt30_mul_secondDeriv`.
* `Papers.arxiv_2405_12984.abs_logisticMotherWavelet_le`,
  `Papers.arxiv_2405_12984.integrable_logisticMotherWavelet`,
  `Papers.arxiv_2405_12984.integrable_logisticMotherWavelet_moment`,
  `Papers.arxiv_2405_12984.memLp_logisticMotherWavelet_two`,
  `Papers.arxiv_2405_12984.integral_logisticMotherWavelet_eq_zero`,
  `Papers.arxiv_2405_12984.isAdmissibleWavelet_logisticMotherWavelet`,
  `Papers.arxiv_2405_12984.integral_logisticMotherWavelet_sq`.
* `Papers.arxiv_2405_12984.logisticWavelet`,
  `Papers.arxiv_2405_12984.logisticWavelet_def`,
  `Papers.arxiv_2405_12984.logisticWavelet_apply`,
  `Papers.arxiv_2405_12984.memLp_logisticWavelet_two`,
  `Papers.arxiv_2405_12984.integral_logisticWavelet_sq`,
  `Papers.arxiv_2405_12984.logisticFun_secondDeriv_eq_logisticWavelet`,
  `Papers.arxiv_2405_12984.memLp_logisticFun_secondDeriv_two`.
* `Papers.arxiv_2405_12984.cwt_logisticSecondDeriv_eq`,
  `Papers.arxiv_2405_12984.abs_cwt_logisticSecondDeriv_le`,
  `Papers.arxiv_2405_12984.isMaxOn_cwt_logisticSecondDeriv`,
  `Papers.arxiv_2405_12984.isMinOn_cwt_logisticSecondDeriv`,
  `Papers.arxiv_2405_12984.eq_of_abs_cwt_logisticSecondDeriv_eq`,
  `Papers.arxiv_2405_12984.eq_of_cwt_logisticSecondDeriv_eq`,
  `Papers.arxiv_2405_12984.ySat_eq_of_cwt_logisticSecondDeriv`.

## Source correspondence

From `gomp_logist_arx.tex`:
* Section 2, Eq. (3c) and following identity: `logisticMotherWavelet`,
  `logisticMotherWavelet_eq_product`, `logisticMotherWavelet_eq_sigmoid`,
  `logisticMotherWavelet_eq_sqrt30_mul_secondDeriv`, `integrable_logisticMotherWavelet`,
  `integrable_logisticMotherWavelet_moment`, `memLp_logisticMotherWavelet_two`,
  `integral_logisticMotherWavelet_eq_zero`, `isAdmissibleWavelet_logisticMotherWavelet`,
  `integral_logisticMotherWavelet_sq`.
* Section 2, children wavelets: `logisticWavelet`, `memLp_logisticWavelet_two`,
  `integral_logisticWavelet_sq`.
* Section 3, second-derivative formula: `logisticFun_secondDeriv_eq_logisticWavelet`,
  `memLp_logisticFun_secondDeriv_two`.
* Section 3, `lemma*` and Eqs. (5a)–(5c) (exact continuous wavelet transform identity underlying
  the discrete central-difference scalogram estimate): `cwt_logisticSecondDeriv_eq`,
  `abs_cwt_logisticSecondDeriv_le`, `isMaxOn_cwt_logisticSecondDeriv`,
  `isMinOn_cwt_logisticSecondDeriv`, `eq_of_abs_cwt_logisticSecondDeriv_eq`,
  `eq_of_cwt_logisticSecondDeriv_eq`, `ySat_eq_of_cwt_logisticSecondDeriv`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2405_12984

/-! ### Second-Order Logistic Mother Wavelet -/

/-- The $L^2$-normalized second-order logistic mother wavelet
$\psi_2(t) = \sqrt{30} (e^{-2t} - e^{-t}) / (1 + e^{-t})^3$. -/
@[expose] noncomputable def logisticMotherWavelet (t : ℝ) : ℝ :=
  Real.sqrt 30 * (Real.exp (-2 * t) - Real.exp (-t)) / (1 + Real.exp (-t)) ^ 3

/-- Function-level unfolding identity for `logisticMotherWavelet`. -/
theorem logisticMotherWavelet_def :
    logisticMotherWavelet =
      fun t ↦ Real.sqrt 30 * (Real.exp (-2 * t) - Real.exp (-t)) / (1 + Real.exp (-t)) ^ 3 :=
  rfl

/-- Pointwise evaluation identity for `logisticMotherWavelet`. -/
@[simp, grind =]
theorem logisticMotherWavelet_apply (t : ℝ) :
    logisticMotherWavelet t =
      Real.sqrt 30 * (Real.exp (-2 * t) - Real.exp (-t)) / (1 + Real.exp (-t)) ^ 3 :=
  rfl

/-- Factored rational-exponential form of `logisticMotherWavelet`. -/
theorem logisticMotherWavelet_eq_product (t : ℝ) :
    logisticMotherWavelet t =
      (Real.sqrt 30 / (1 + Real.exp (-t))) *
        (1 - 1 / (1 + Real.exp (-t))) *
        (1 - 2 / (1 + Real.exp (-t))) := by
  rw [logisticMotherWavelet_apply]
  have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hexp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [show (-2 : ℝ) * t = (-t) + (-t) by ring, Real.exp_add, sq]
  rw [hexp]
  field_simp
  ring

/-- Expression of `logisticMotherWavelet` in terms of `Real.sigmoid`. -/
theorem logisticMotherWavelet_eq_sigmoid (t : ℝ) :
    logisticMotherWavelet t =
      Real.sqrt 30 * (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) := by
  rw [logisticMotherWavelet_eq_product, Real.sigmoid_def, inv_eq_one_div]
  ring

/-- Explicit second derivative of `Real.sigmoid`. -/
theorem hasDerivAt_deriv_sigmoid (t : ℝ) :
    HasDerivAt (deriv Real.sigmoid)
      (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) t := by
  rw [Real.deriv_sigmoid]
  have hs := Real.hasDerivAt_sigmoid t
  have h1ms : HasDerivAt (fun x ↦ 1 - Real.sigmoid x)
      (-(Real.sigmoid t * (1 - Real.sigmoid t))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hs using 1
    ring
  convert hs.fun_mul h1ms using 1
  ring

/-- `logisticMotherWavelet` is $\sqrt{30}$ times the second derivative of `Real.sigmoid`. -/
theorem logisticMotherWavelet_eq_sqrt30_mul_secondDeriv (t : ℝ) :
    logisticMotherWavelet t = Real.sqrt 30 * deriv (deriv Real.sigmoid) t := by
  rw [logisticMotherWavelet_eq_sigmoid, (hasDerivAt_deriv_sigmoid t).deriv]

/-- Continuity of `logisticMotherWavelet`. -/
@[fun_prop]
theorem continuous_logisticMotherWavelet : Continuous logisticMotherWavelet := by
  rw [logisticMotherWavelet_def]
  refine Continuous.div ?_ ?_ (fun t ↦ by positivity)
  · fun_prop
  · fun_prop

private lemma sigmoid_mul_one_sub_sigmoid_le_exp_neg_abs (t : ℝ) :
    Real.sigmoid t * (1 - Real.sigmoid t) ≤ Real.exp (-|t|) := by
  have hle : ∀ u : ℝ, Real.sigmoid u * (1 - Real.sigmoid u) ≤ Real.exp (-u) := by
    intro u
    have hmul : Real.sigmoid u * (1 - Real.sigmoid u) =
        Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
      rw [Real.sigmoid_def]
      field_simp
      ring
    rw [hmul]
    refine div_le_self (Real.exp_pos (-u)).le ?_
    have h1 : (1 : ℝ) ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    nlinarith
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hle t
  · rw [abs_of_neg ht]
    have hneg := hle (-t)
    rwa [Real.sigmoid_neg, sub_sub_cancel, mul_comm] at hneg

/-- Exponential decay bound $|\psi_2(t)| \le \sqrt{30} e^{-|t|}$ on `ℝ`. -/
theorem abs_logisticMotherWavelet_le (t : ℝ) :
    |logisticMotherWavelet t| ≤ Real.sqrt 30 * Real.exp (-|t|) := by
  rw [logisticMotherWavelet_eq_sigmoid, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 30), abs_mul, abs_mul]
  have hsig_pos : 0 < Real.sigmoid t := Real.sigmoid_pos t
  have h1m_pos : 0 < 1 - Real.sigmoid t := sub_pos.mpr (Real.sigmoid_lt_one t)
  have h2_le : |1 - 2 * Real.sigmoid t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.sigmoid_pos t, Real.sigmoid_lt_one t]
  rw [abs_of_pos hsig_pos, abs_of_pos h1m_pos]
  have h1 : Real.sigmoid t * (1 - Real.sigmoid t) * |1 - 2 * Real.sigmoid t| ≤
      Real.sigmoid t * (1 - Real.sigmoid t) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h2_le (mul_nonneg hsig_pos.le h1m_pos.le)
  exact mul_le_mul_of_nonneg_left
    (h1.trans (sigmoid_mul_one_sub_sigmoid_le_exp_neg_abs t)) (Real.sqrt_nonneg 30)

/-- `logisticMotherWavelet` is Lebesgue integrable on `ℝ`. -/
theorem integrable_logisticMotherWavelet : Integrable logisticMotherWavelet := by
  have hdom : Integrable (fun t : ℝ ↦ Real.sqrt 30 * Real.exp (-|t|)) := by
    simpa only [one_mul] using
      (TauCeti.integrable_exp_neg_mul_abs one_pos).const_mul (Real.sqrt 30)
  refine hdom.mono' continuous_logisticMotherWavelet.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_logisticMotherWavelet_le t

/-- All polynomial moments $\int_{\mathbb{R}} |\psi_2(t)| (1 + |t|)^\alpha \, \mathrm{d}t$
($\alpha \ge 0$) are finite. -/
theorem integrable_logisticMotherWavelet_moment {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun t : ℝ ↦ |logisticMotherWavelet t| * (1 + |t|) ^ α) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ |logisticMotherWavelet t| * (1 + |t|) ^ α) volume :=
    (continuous_logisticMotherWavelet.abs.mul
      ((continuous_const.add continuous_abs).rpow_const
        fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |t|).ne')).aestronglyMeasurable
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [Real.rpow_zero, mul_one]
    exact integrable_logisticMotherWavelet.abs
  · let M : ℝ := Real.exp (1 / 2) * (α / ((1 / 2 : ℝ) * 1 * Real.exp 1)) ^ (α / 1)
    let C : ℝ := Real.sqrt 30 * M
    have hdom : Integrable (fun t : ℝ ↦ C * Real.exp (-((1 / 2 : ℝ) * |t|))) :=
      (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    refine hdom.mono' hmeas (.of_forall fun t ↦ ?_)
    have hnonneg : 0 ≤ |logisticMotherWavelet t| * (1 + |t|) ^ α :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) α)
    rw [Real.norm_of_nonneg hnonneg]
    have hpoly := Real.rpow_mul_exp_neg_mul_rpow_le
      (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hα_pos (by positivity : (0 : ℝ) ≤ 1 + |t|)
    rw [Real.rpow_one] at hpoly
    have hscale : (1 + |t|) ^ α * Real.exp (-((1 / 2 : ℝ) * |t|)) ≤ M := by
      have hexp_eq : Real.exp (-((1 / 2 : ℝ) * |t|)) =
          Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * (1 + |t|)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq, ← mul_assoc, mul_comm ((1 + |t|) ^ α) (Real.exp (1 / 2)), mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    have hcombine : Real.exp (-|t|) * (1 + |t|) ^ α ≤
        M * Real.exp (-((1 / 2 : ℝ) * |t|)) := by
      have hexp_split : Real.exp (-|t|) =
          Real.exp (-((1 / 2 : ℝ) * |t|)) * Real.exp (-((1 / 2 : ℝ) * |t|)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-|t|) * (1 + |t|) ^ α
            = ((1 + |t|) ^ α * Real.exp (-((1 / 2 : ℝ) * |t|))) *
                Real.exp (-((1 / 2 : ℝ) * |t|)) := by
              rw [hexp_split]
              ring
        _ ≤ M * Real.exp (-((1 / 2 : ℝ) * |t|)) :=
            mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    calc
      |logisticMotherWavelet t| * (1 + |t|) ^ α
          ≤ (Real.sqrt 30 * Real.exp (-|t|)) * (1 + |t|) ^ α :=
            mul_le_mul_of_nonneg_right (abs_logisticMotherWavelet_le t)
              (Real.rpow_nonneg (by positivity) α)
      _ = Real.sqrt 30 * (Real.exp (-|t|) * (1 + |t|) ^ α) := by ring
      _ ≤ Real.sqrt 30 * (M * Real.exp (-((1 / 2 : ℝ) * |t|))) :=
          mul_le_mul_of_nonneg_left hcombine (Real.sqrt_nonneg 30)
      _ = C * Real.exp (-((1 / 2 : ℝ) * |t|)) := by dsimp [C]; ring

/-- The square of `logisticMotherWavelet` is integrable on `ℝ`. -/
theorem integrable_logisticMotherWavelet_sq :
    Integrable (fun t : ℝ ↦ logisticMotherWavelet t ^ 2) := by
  have hdom : Integrable (fun t : ℝ ↦ 30 * Real.exp (-(2 * |t|))) :=
    (TauCeti.integrable_exp_neg_mul_abs two_pos).const_mul 30
  refine hdom.mono' (continuous_logisticMotherWavelet.pow 2).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : logisticMotherWavelet t ^ 2 ≤ (Real.sqrt 30 * Real.exp (-|t|)) ^ 2 := by
    rw [← sq_abs (logisticMotherWavelet t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_logisticMotherWavelet_le t) 2
  have hrhs : (Real.sqrt 30 * Real.exp (-|t|)) ^ 2 = 30 * Real.exp (-(2 * |t|)) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30), ← Real.exp_nat_mul]
    congr 2
    ring
  rwa [hrhs] at hsq

/-- `logisticMotherWavelet` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_logisticMotherWavelet_two : MemLp logisticMotherWavelet 2 volume :=
  (memLp_two_iff_integrable_sq continuous_logisticMotherWavelet.aestronglyMeasurable).mpr
    integrable_logisticMotherWavelet_sq

/-- `logisticMotherWavelet` has vanishing integral
$\int_{\mathbb{R}} \psi_2(t)\,\mathrm{d}t = 0$. -/
theorem integral_logisticMotherWavelet_eq_zero : ∫ t : ℝ, logisticMotherWavelet t = 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.sqrt 30 * deriv Real.sigmoid x)
      (logisticMotherWavelet t) t := by
    intro t
    rw [logisticMotherWavelet_eq_sigmoid]
    exact (hasDerivAt_deriv_sigmoid t).const_mul (Real.sqrt 30)
  have hbot : Tendsto (fun x ↦ Real.sqrt 30 * deriv Real.sigmoid x) atBot (𝓝 0) := by
    rw [Real.deriv_sigmoid]
    have hlim : Tendsto (fun x ↦ Real.sqrt 30 * (Real.sigmoid x * (1 - Real.sigmoid x)))
        atBot (𝓝 (Real.sqrt 30 * (0 * (1 - 0)))) :=
      (Real.tendsto_sigmoid_atBot.mul (tendsto_const_nhds.sub Real.tendsto_sigmoid_atBot)).const_mul
        (Real.sqrt 30)
    simpa only [sub_zero, zero_mul, mul_zero] using hlim
  have htop : Tendsto (fun x ↦ Real.sqrt 30 * deriv Real.sigmoid x) atTop (𝓝 0) := by
    rw [Real.deriv_sigmoid]
    have hlim : Tendsto (fun x ↦ Real.sqrt 30 * (Real.sigmoid x * (1 - Real.sigmoid x)))
        atTop (𝓝 (Real.sqrt 30 * (1 * (1 - 1)))) :=
      (Real.tendsto_sigmoid_atTop.mul (tendsto_const_nhds.sub Real.tendsto_sigmoid_atTop)).const_mul
        (Real.sqrt 30)
    simpa only [sub_self, mul_zero] using hlim
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_logisticMotherWavelet
    hbot htop, sub_zero]

/-- `logisticMotherWavelet` satisfies the wavelet admissibility condition. -/
theorem isAdmissibleWavelet_logisticMotherWavelet :
    Real.IsAdmissibleWavelet logisticMotherWavelet :=
  Real.isAdmissibleWavelet_of_moment zero_lt_one integrable_logisticMotherWavelet
    memLp_logisticMotherWavelet_two integral_logisticMotherWavelet_eq_zero
    (integrable_logisticMotherWavelet_moment zero_le_one)

/-- Exact $L^2$ normalization $\int_{\mathbb{R}} \psi_2(t)^2\,\mathrm{d}t = 1$. -/
theorem integral_logisticMotherWavelet_sq :
    ∫ t : ℝ, logisticMotherWavelet t ^ 2 = 1 := by
  let Q : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - 5 * u ^ 3 / 3 + 2 * u ^ 4 - 4 * u ^ 5 / 5
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ 30 * Q (Real.sigmoid x))
      (logisticMotherWavelet t ^ 2) t := by
    intro t
    have hQ : HasDerivAt Q
        (Real.sigmoid t - 5 * Real.sigmoid t ^ 2 + 8 * Real.sigmoid t ^ 3 -
          4 * Real.sigmoid t ^ 4) (Real.sigmoid t) := by
      have h1 := hasDerivAt_pow 2 (Real.sigmoid t)
      have h2 := hasDerivAt_pow 3 (Real.sigmoid t)
      have h3 := hasDerivAt_pow 4 (Real.sigmoid t)
      have h4 := hasDerivAt_pow 5 (Real.sigmoid t)
      dsimp only [Q]
      convert ((((h1.div_const 2).fun_sub ((h2.const_mul 5).div_const 3)).fun_add
        (h3.const_mul 2)).fun_sub ((h4.const_mul 4).div_const 5)) using 1
      ring
    have hcomp : HasDerivAt (fun x ↦ 30 * Q (Real.sigmoid x))
        (30 * ((Real.sigmoid t - 5 * Real.sigmoid t ^ 2 + 8 * Real.sigmoid t ^ 3 -
          4 * Real.sigmoid t ^ 4) * (Real.sigmoid t * (1 - Real.sigmoid t)))) t :=
      (hQ.comp t (Real.hasDerivAt_sigmoid t)).const_mul 30
    convert hcomp using 1
    rw [logisticMotherWavelet_eq_sigmoid, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 30)]
    ring
  have hQ_cont : Continuous Q := by
    dsimp only [Q]
    fun_prop
  have hbot : Tendsto (fun x ↦ 30 * Q (Real.sigmoid x)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun x ↦ 30 * Q (Real.sigmoid x)) atBot (𝓝 (30 * Q 0)) :=
      (hQ_cont.continuousAt.tendsto.comp Real.tendsto_sigmoid_atBot).const_mul 30
    have h0 : 30 * Q 0 = 0 := by
      dsimp only [Q]
      norm_num
    rwa [h0] at hlim
  have htop : Tendsto (fun x ↦ 30 * Q (Real.sigmoid x)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun x ↦ 30 * Q (Real.sigmoid x)) atTop (𝓝 (30 * Q 1)) :=
      (hQ_cont.continuousAt.tendsto.comp Real.tendsto_sigmoid_atTop).const_mul 30
    have h1 : 30 * Q 1 = 1 := by
      dsimp only [Q]
      norm_num
    rwa [h1] at hlim
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_logisticMotherWavelet_sq
    hbot htop, sub_zero]

/-! ### Children Wavelets and Second Derivative of the Logistic Function -/

/-- The dilated and translated second-order logistic child wavelet
$\psi_2^{a,b}(t) = a^{-1/2} \psi_2((t - b) / a)$. -/
@[expose] noncomputable def logisticWavelet (a b t : ℝ) : ℝ :=
  Real.childWavelet logisticMotherWavelet a b t

/-- Function-level unfolding identity for `logisticWavelet`. -/
theorem logisticWavelet_def :
    logisticWavelet = Real.childWavelet logisticMotherWavelet :=
  rfl

/-- Pointwise evaluation identity for `logisticWavelet`. -/
@[simp, grind =]
theorem logisticWavelet_apply (a b t : ℝ) :
    logisticWavelet a b t = Real.childWavelet logisticMotherWavelet a b t :=
  rfl

/-- For any scale $a > 0$ and shift $b \in \mathbb{R}$, `logisticWavelet a b` belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_logisticWavelet_two {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MemLp (logisticWavelet a b) 2 volume := by
  simpa only [logisticWavelet_def] using
    Real.memLp_childWavelet memLp_logisticMotherWavelet_two ha b

/-- Every child logistic wavelet at positive scale $a > 0$ has unit $L^2$ norm. -/
theorem integral_logisticWavelet_sq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t : ℝ, logisticWavelet a b t ^ 2 = 1 := by
  simpa only [logisticWavelet_def] using
    (Real.integral_childWavelet_sq memLp_logisticMotherWavelet_two ha b).trans
      integral_logisticMotherWavelet_sq

private lemma rpow_three_halves_eq {a : ℝ} (ha : 0 < a) :
    a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Exact proportionality between the second derivative of the logistic curve
$t \mapsto y_{\mathrm{sat}} / (1 + \exp(-(t - b)/a))$ and the child logistic wavelet
$\psi_2^{a,b}(t)$. -/
theorem logisticFun_secondDeriv_eq_logisticWavelet {ySat a b t : ℝ} (ha : 0 < a) :
    deriv (deriv (logisticFun ySat a⁻¹ b)) t =
      (ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) * logisticWavelet a b t := by
  rw [logisticFun_secondDeriv_eq, logisticWavelet_apply, Real.childWavelet_apply,
    logisticMotherWavelet_eq_sigmoid, rpow_three_halves_eq ha, div_eq_inv_mul (t - b) a]
  have h30_ne : Real.sqrt 30 ≠ 0 := by positivity
  have hsq_ne : Real.sqrt a ≠ 0 := by positivity
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp
  rw [Real.sq_sqrt ha.le]
  ring

private lemma secondDeriv_logisticFun_eq_scaled_childWavelet {ySat a b : ℝ} (ha : 0 < a) :
    deriv (deriv (logisticFun ySat a⁻¹ b)) =
      fun t ↦ (ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) *
        Real.childWavelet logisticMotherWavelet a b t :=
  funext fun t ↦ by
    rw [logisticFun_secondDeriv_eq_logisticWavelet ha, logisticWavelet_apply]

/-- The second derivative of a logistic curve with positive scale $a > 0$ belongs to
$L^2(\mathbb{R})$. -/
theorem memLp_logisticFun_secondDeriv_two {ySat a b : ℝ} (ha : 0 < a) :
    MemLp (deriv (deriv (logisticFun ySat a⁻¹ b))) 2 volume := by
  rw [secondDeriv_logisticFun_eq_scaled_childWavelet ha]
  exact (Real.memLp_childWavelet memLp_logisticMotherWavelet_two ha b).const_mul _

/-! ### CWT Extremality and Saturation-Level Recovery -/

/-- Exact value of the continuous wavelet transform of the second derivative of a logistic curve at
its matching scale and shift $(a, b)$. -/
theorem cwt_logisticSecondDeriv_eq {ySat a b : ℝ} (ha : 0 < a) :
    Real.continuousWaveletTransform logisticMotherWavelet
      (deriv (deriv (logisticFun ySat a⁻¹ b))) a b =
      ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ)) := by
  rw [secondDeriv_logisticFun_eq_scaled_childWavelet ha]
  exact Real.continuousWaveletTransform_childWavelet_eq memLp_logisticMotherWavelet_two
    integral_logisticMotherWavelet_sq ha b _

/-- Cauchy–Schwarz upper bound for the continuous wavelet transform of the second derivative of a
logistic curve across all scales $c > 0$ and shifts $d \in \mathbb{R}$. -/
theorem abs_cwt_logisticSecondDeriv_le {ySat a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) :
    |Real.continuousWaveletTransform logisticMotherWavelet
      (deriv (deriv (logisticFun ySat a⁻¹ b))) c d| ≤
      |ySat| / (Real.sqrt 30 * a ^ (3 / 2 : ℝ)) := by
  have hcs := Real.abs_continuousWaveletTransform_le
    (memLp_logisticFun_secondDeriv_two (ySat := ySat) (b := b) ha)
    memLp_logisticMotherWavelet_two hc d
  have hnorm_y :
      ∫ t : ℝ, deriv (deriv (logisticFun ySat a⁻¹ b)) t ^ 2 =
        (ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) ^ 2 := by
    have hsq : ∀ t : ℝ, deriv (deriv (logisticFun ySat a⁻¹ b)) t ^ 2 =
        (ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) ^ 2 * logisticWavelet a b t ^ 2 := by
      intro t
      rw [logisticFun_secondDeriv_eq_logisticWavelet ha, mul_pow]
    simp_rw [hsq, integral_const_mul, integral_logisticWavelet_sq ha b, mul_one]
  rw [hnorm_y, integral_logisticMotherWavelet_sq, Real.sqrt_one, mul_one, Real.sqrt_sq_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 30 * a ^ (3 / 2 : ℝ))] at hcs
  exact hcs

/-- For a positive saturation level $y_{\mathrm{sat}} > 0$, the continuous wavelet transform of
$y''$ attains its global maximum over $(0, \infty) \times \mathbb{R}$ at $(a, b)$. -/
theorem isMaxOn_cwt_logisticSecondDeriv {ySat a b : ℝ} (ha : 0 < a) (hy : 0 < ySat) :
    IsMaxOn
      (fun p : ℝ × ℝ ↦
        Real.continuousWaveletTransform logisticMotherWavelet
          (deriv (deriv (logisticFun ySat a⁻¹ b))) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) (a, b) := by
  rw [secondDeriv_logisticFun_eq_scaled_childWavelet ha]
  exact Real.isMaxOn_continuousWaveletTransform memLp_logisticMotherWavelet_two
    integral_logisticMotherWavelet_sq ha b (by positivity)

/-- For a negative saturation level $y_{\mathrm{sat}} < 0$, the continuous wavelet transform of
$y''$ attains its global minimum over $(0, \infty) \times \mathbb{R}$ at $(a, b)$. -/
theorem isMinOn_cwt_logisticSecondDeriv {ySat a b : ℝ} (ha : 0 < a) (hy : ySat < 0) :
    IsMinOn
      (fun p : ℝ × ℝ ↦
        Real.continuousWaveletTransform logisticMotherWavelet
          (deriv (deriv (logisticFun ySat a⁻¹ b))) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) (a, b) := by
  rw [secondDeriv_logisticFun_eq_scaled_childWavelet ha]
  exact Real.isMinOn_continuousWaveletTransform memLp_logisticMotherWavelet_two
    integral_logisticMotherWavelet_sq ha b
    (div_nonpos_of_nonpos_of_nonneg hy.le (by positivity))

/-- Uniqueness of the scale-shift extremum in absolute value when $y_{\mathrm{sat}} \neq 0$. -/
theorem eq_of_abs_cwt_logisticSecondDeriv_eq {ySat a b c d : ℝ}
    (hy : ySat ≠ 0) (ha : 0 < a) (hc : 0 < c)
    (hext : |Real.continuousWaveletTransform logisticMotherWavelet
      (deriv (deriv (logisticFun ySat a⁻¹ b))) c d| =
      |ySat| / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) :
    c = a ∧ d = b := by
  rw [secondDeriv_logisticFun_eq_scaled_childWavelet ha] at hext
  have hk_ne : ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ)) ≠ 0 := by positivity
  have habs_k : |ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))| =
      |ySat| / (Real.sqrt 30 * a ^ (3 / 2 : ℝ)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 30 * a ^ (3 / 2 : ℝ))]
  exact Real.eq_of_abs_continuousWaveletTransform_childWavelet_eq
    integrable_logisticMotherWavelet memLp_logisticMotherWavelet_two
    integral_logisticMotherWavelet_sq ha b hk_ne hc (hext.trans habs_k.symm)

/-- Uniqueness of the scale-shift extremum for the signed CWT when $y_{\mathrm{sat}} \neq 0$. -/
theorem eq_of_cwt_logisticSecondDeriv_eq {ySat a b c d : ℝ}
    (hy : ySat ≠ 0) (ha : 0 < a) (hc : 0 < c)
    (hext : Real.continuousWaveletTransform logisticMotherWavelet
      (deriv (deriv (logisticFun ySat a⁻¹ b))) c d =
      ySat / (Real.sqrt 30 * a ^ (3 / 2 : ℝ))) :
    c = a ∧ d = b := by
  refine eq_of_abs_cwt_logisticSecondDeriv_eq hy ha hc ?_
  rw [hext, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 30 * a ^ (3 / 2 : ℝ))]

/-- Exact recovery of the saturation level $y_{\mathrm{sat}}$ from the extremal CWT value at
$(a, b)$. -/
theorem ySat_eq_of_cwt_logisticSecondDeriv {ySat a b : ℝ} (ha : 0 < a) :
    ySat = Real.sqrt 30 * a ^ (3 / 2 : ℝ) *
      Real.continuousWaveletTransform logisticMotherWavelet
        (deriv (deriv (logisticFun ySat a⁻¹ b))) a b := by
  rw [cwt_logisticSecondDeriv_eq ha]
  have hpos : 0 < Real.sqrt 30 * a ^ (3 / 2 : ℝ) := by positivity
  field_simp [hpos.ne']

end Papers.arxiv_2405_12984
