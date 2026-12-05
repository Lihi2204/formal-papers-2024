module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08246.CentralParam
public import Papers.arxiv_2407_08246.Representations
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Estimates for Stirling Numbers of the Second Kind in the Central Region

This module completes the formalization of Section 4 of José A. Adell's preprint *Explicit estimates
for the Stirling numbers of the second kind* (`arXiv:2407.08246`), establishing the Gaussian
central-interval approximation, the tail estimate, and the central-region explicit estimate for
$S(n, m)$ in Lean with standard Lean axioms.

(Saddle-point parameter setup, variances $\sigma_m^2$ / $\sigma_{m-1}^2$, and the
characteristic-function expansion Lemma `\label{l6}` reside in
`Papers.«arxiv-2407.08246».CentralParam`.)

## Main declarations

- Gaussian approximation and tail estimate:
  `integral_gaussianReal_even_pow`, `lemma7_char_approx`, `sq_div_twelve_le_one_sub_cos`,
  `norm_integral_cexp_sub_adellMean`, `lemma8_char_tail`.
- Central-region estimate and source erratum counterexample:
  `stirlingSecond_central_estimate`, `stirlingSecond_central_estimate_of_lt`,
  `literal_th5_false_at_5_10`.

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 4):
- Equations `(4.23)`–`(4.26)` and Lemma `\label{l7}`: `integral_gaussianReal_even_pow`,
  `lemma7_char_approx`.
- Equations `(4.27)`–`(4.29)` and Lemma `\label{l8}`: `sq_div_twelve_le_one_sub_cos`,
  `norm_integral_cexp_sub_adellMean`, `lemma8_char_tail`.
- Theorem `\label{th5}`: `stirlingSecond_central_estimate`,
  `stirlingSecond_central_estimate_of_lt`, `literal_th5_false_at_5_10`.

## Formalization notes

Theorem 4.1 (`arXiv:2407.08246`, line 408) places $q^{n-m}$ in the denominator of the
normalized Stirling prefactor (`\prod_{j=1}^m (m - q j) / (m^n q^{n-m})`) rather than in the
numerator (`q^{n-m} \prod_{j=1}^m (m - q j) / m^n`), which is reversed relative to the second
representation in Theorem `\label{th2}` (`m^n q^{m-n} / \prod_{j=1}^m (m - q j)`). The literal
printed inequality fails at $(m, n) = (5, 10)$ (`literal_th5_false_at_5_10`), whereas the corrected
prefactor yields the stated bound (`stirlingSecond_central_estimate`).
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Gaussian Approximation on the Central Interval -/

section CentralRegionGaussianApprox

/-- Even moments of the standard normal distribution:
$\mathbb{E}[Z^{2k}] = \frac{(2k)!}{k! 2^k}$. -/
theorem integral_gaussianReal_even_pow (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂gaussianReal 0 1 =
      ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) * 2 ^ k) := by
  have h0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h0
  rw [h0]
  have hfac : ((2 * k).factorial : ℝ) =
      ((2 * k - 1 : ℕ).doubleFactorial : ℝ) * ((k.factorial : ℝ) * 2 ^ k) := by
    rcases k with _ | k'
    · norm_num
    · have heq : 2 * (k' + 1) = (2 * (k' + 1) - 1) + 1 := by omega
      have hmul := Nat.factorial_eq_mul_doubleFactorial (2 * (k' + 1) - 1)
      rw [← heq, Nat.doubleFactorial_two_mul] at hmul
      have hcast : ((2 * (k' + 1)).factorial : ℝ) =
          ((2 ^ (k' + 1) * (k' + 1).factorial * (2 * (k' + 1) - 1).doubleFactorial : ℕ) : ℝ) :=
        congrArg Nat.cast hmul
      push_cast at hcast; linarith
  have hden : (k.factorial : ℝ) * 2 ^ k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)) (by positivity)
  field_simp [hden]; linarith

private lemma tail_gaussian_integral_le {p σSq : ℝ} (hp : 0 < p) (hσ : 0 < σSq) :
    2 * ∫ θ in Set.Ioi p, Real.exp (-(σSq / 2) * θ ^ 2) ≤ 2 / (p * σSq) := by
  have hint1 : IntegrableOn (fun θ : ℝ ↦ Real.exp (-(σSq / 2) * θ ^ 2)) (Set.Ioi p) :=
    (integrable_exp_neg_mul_sq (half_pos hσ)).integrableOn
  have hint2 : IntegrableOn (fun θ : ℝ ↦ θ * Real.exp (-(σSq / 2) * θ ^ 2)) (Set.Ioi p) :=
    (integrable_mul_exp_neg_mul_sq (half_pos hσ)).integrableOn
  have hmono :
      ∫ θ in Set.Ioi p, Real.exp (-(σSq / 2) * θ ^ 2) ≤
        p⁻¹ * ∫ θ in Set.Ioi p, θ * Real.exp (-(σSq / 2) * θ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint1 (hint2.const_mul p⁻¹) measurableSet_Ioi fun θ hθ ↦ ?_
    have h1 : 1 ≤ p⁻¹ * θ := by rw [inv_mul_eq_div, one_le_div hp]; exact hθ.le
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have heval :
      ∫ θ in Set.Ioi p, θ * Real.exp (-(σSq / 2) * θ ^ 2) =
        σSq⁻¹ * Real.exp (-(σSq / 2) * p ^ 2) := by
    let F : ℝ → ℝ := fun θ ↦ -σSq⁻¹ * Real.exp (-(σSq / 2) * θ ^ 2)
    have hderiv : ∀ θ ∈ Set.Ici p, HasDerivAt F (θ * Real.exp (-(σSq / 2) * θ ^ 2)) θ := by
      intro θ _
      have hexp : HasDerivAt (fun x : ℝ ↦ -(σSq / 2) * x ^ 2) (-(σSq / 2) * (2 * θ)) θ := by
        simpa using (hasDerivAt_pow 2 θ).const_mul (-(σSq / 2))
      refine (hexp.exp.const_mul (-σSq⁻¹)).congr_deriv ?_; field_simp [hσ.ne']
    have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
      have ht := Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
          (neg_lt_zero.2 (half_pos hσ)))
      simpa only [F, mul_zero, Function.comp_def] using ht.const_mul (-σSq⁻¹)
    have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint2 htend
    dsimp only [F] at hioi; linarith
  have hexp_le : Real.exp (-(σSq / 2) * p ^ 2) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (half_pos hσ).le) (sq_nonneg p))
  calc
    2 * ∫ θ in Set.Ioi p, Real.exp (-(σSq / 2) * θ ^ 2)
        ≤ 2 * (p⁻¹ * (σSq⁻¹ * Real.exp (-(σSq / 2) * p ^ 2))) := by
          gcongr; exact hmono.trans_eq (congrArg (p⁻¹ * ·) heval)
    _ ≤ 2 * (p⁻¹ * (σSq⁻¹ * 1)) := by gcongr
    _ = 2 / (p * σSq) := by ring

private lemma integrable_abs_cube_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * θ ^ 2) := by
  have hint_pos : IntegrableOn (fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * θ ^ 2)) (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num)).congr_fun
      (fun θ hθ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_pos hθ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_neg : IntegrableOn (fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * θ ^ 2)) (Set.Iic 0) := by
    have hmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * θ ^ 2)) (s := Set.Iic 0)
    rw [← hmap]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext x; simp
    rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_pos.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  rw [← integrableOn_univ]
  simpa only [Set.Iic_union_Ioi] using hint_neg.union hint_pos

private lemma integral_abs_cube_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ θ : ℝ, |θ| ^ 3 * Real.exp (-b * θ ^ 2) = 1 / b ^ 2 := by
  have hint : IntegrableOn (fun θ : ℝ ↦ θ ^ 3 * Real.exp (-b * θ ^ 2)) (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 3) (by norm_num)).congr_fun
      (fun θ _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcomp :
      ∫ θ : ℝ, |θ| ^ 3 * Real.exp (-b * θ ^ 2) =
        2 * ∫ θ in Set.Ioi (0 : ℝ), θ ^ 3 * Real.exp (-b * θ ^ 2) := by
    have hfun : (fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * θ ^ 2)) =
        fun θ : ℝ ↦ |θ| ^ 3 * Real.exp (-b * |θ| ^ 2) := by ext θ; rw [sq_abs]
    rw [hfun]; exact integral_comp_abs (f := fun θ : ℝ ↦ θ ^ 3 * Real.exp (-b * θ ^ 2))
  let F : ℝ → ℝ := fun θ ↦ -(θ ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) * Real.exp (-b * θ ^ 2)
  have hderiv : ∀ θ ∈ Set.Ici (0 : ℝ), HasDerivAt F (θ ^ 3 * Real.exp (-b * θ ^ 2)) θ := by
    intro θ _
    have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / (2 * b) + 1 / (2 * b ^ 2)))
        (-((2 * θ) / (2 * b))) θ := by
      simpa using (((hasDerivAt_pow 2 θ).div_const (2 * b)).add_const (1 / (2 * b ^ 2))).fun_neg
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x ^ 2))
        (Real.exp (-b * θ ^ 2) * (-b * (2 * θ))) θ := by
      simpa using ((hasDerivAt_pow 2 θ).const_mul (-b)).exp
    refine (hp.mul he).congr_deriv ?_; field_simp [hb.ne']; ring
  have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 2
    have he0 : Filter.Tendsto (fun θ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * θ)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have ht2 : Filter.Tendsto (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-b * θ ^ 2)) Filter.atTop (𝓝 0) := by
      simpa only [Real.rpow_two] using ho.tendsto_zero_of_tendsto he0
    have ht0 : Filter.Tendsto (fun θ : ℝ ↦ Real.exp (-b * θ ^ 2)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hb))
    have heq : F = fun θ : ℝ ↦
        -(2 * b)⁻¹ * (θ ^ 2 * Real.exp (-b * θ ^ 2)) - (2 * b ^ 2)⁻¹ * Real.exp (-b * θ ^ 2) := by
      ext θ; dsimp only [F]; ring
    rw [heq]
    simpa only [mul_zero, sub_zero] using
      (ht2.const_mul (-(2 * b)⁻¹)).sub (ht0.const_mul ((2 * b ^ 2)⁻¹))
  have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  have hf0 : F 0 = -(1 / (2 * b ^ 2)) := by simp [F]
  rw [hcomp, hioi, hf0, zero_sub, neg_neg]; ring

/-- Continuity of the centered characteristic function $\theta \mapsto
\mathbb{E}[e^{i\theta(W_m(q) - \mathbb{E}[W_m(q)])}]$ for $q \in [0, 1)$. -/
theorem continuous_char_centered_adellProdMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) :
    Continuous fun θ : ℝ ↦
      ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
        ∂adellProdMeasure m q := by
  have hadell := adellQ_mem_Ico hq m
  have heq :
      (fun θ : ℝ ↦
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
            ∂adellProdMeasure m q) =
        fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ) * (adellMean q m : ℂ)) *
          ∏ j : Fin m, (1 - (adellQ q m j : ℂ)) /
            (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
    funext fun θ ↦ char_centered_adellProdMeasure_eq hq m θ
  rw [heq]
  refine Continuous.mul (by fun_prop) (continuous_finsetProd Finset.univ fun j _ ↦ ?_)
  refine Continuous.div continuous_const (by fun_prop) fun θ h0 ↦ ?_
  have hnorm : ‖(adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [← sub_eq_zero.1 h0]; simp
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hadell j).1,
    Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
  exact (hadell j).2.ne hnorm

/-- Gaussian central-interval approximation: for $m \ge 1$ and $q \in (0, 1)$ with $p = 1 - q$,
$$\left|\frac{1}{2\pi}\int_{-p}^{p} \mathbb{E}\!\left[e^{i\theta(W_m(q) - \mathbb{E}[W_m(q)])}
  \right]\,\mathrm{d}\theta - \frac{1}{\sigma_m \sqrt{2\pi}}\right|
  \le \frac{2 + 9\sqrt{2\pi}}{2\pi p \sigma_m^2}.$$ -/
theorem lemma7_char_approx {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ‖((1 / (2 * (Real.pi : ℂ))) *
          ∫ θ in -(1 - q)..(1 - q),
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
              ∂adellProdMeasure m q) -
        ((1 / (adellSigma q m * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)‖ ≤
      (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * (1 - q) * adellSigmaSq q m) := by
  let p : ℝ := 1 - q
  let σSq : ℝ := adellSigmaSq q m
  let σ : ℝ := adellSigma q m
  have hp : 0 < p := sub_pos.2 hq.2
  have hσSq : 0 < σSq := adellSigmaSq_pos hm hq
  have hσ : 0 < σ := adellSigma_pos hm hq
  have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hq
  let φ : ℝ → ℂ := fun θ ↦
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
      ∂adellProdMeasure m q
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-(σSq / 2) * θ ^ 2)
  have hg_int : Integrable g := integrable_exp_neg_mul_sq (half_pos hσSq)
  have hgauss : ∫ θ : ℝ, g θ = Real.sqrt (2 * Real.pi) / σ := by
    rw [integral_gaussian (σSq / 2), show Real.pi / (σSq / 2) = (2 * Real.pi) / σSq by ring,
      Real.sqrt_div (by positivity)]
    dsimp only [σ, σSq]; rw [adellSigma_def]
  have hg_split :
      ∫ θ : ℝ, g θ = (∫ θ in -p..p, g θ) + 2 * ∫ θ in Set.Ioi p, g θ := by
    have hcompl := integral_add_compl (s := Set.Ioc (-p) p) measurableSet_Ioc hg_int
    have hioc : ∫ θ in Set.Ioc (-p) p, g θ = ∫ θ in -p..p, g θ :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    have hcomp_set : (Set.Ioc (-p) p)ᶜ = Set.Iic (-p) ∪ Set.Ioi p := by
      ext θ; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      grind
    have hic_eq : ∫ θ in Set.Iic (-p), g θ = ∫ θ in Set.Ioi p, g θ := by
      have hneg := integral_comp_neg_Iic (-p) g
      simp only [neg_neg] at hneg
      rw [← hneg]
      exact setIntegral_congr_fun measurableSet_Iic fun θ _ ↦ by simp [g]
    rw [← hcompl, hioc, hcomp_set, setIntegral_union (Set.Iic_disjoint_Ioi (by linarith))
      measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn, hic_eq, two_mul]
  let I : ℝ := 2 * ∫ θ in Set.Ioi p, g θ
  let II : ℂ := ∫ θ in -p..p, (φ θ - (g θ : ℂ))
  have h_diff_split :
      (∫ θ in -p..p, φ θ) - ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) = II - (I : ℂ) := by
    have hφ_int : IntervalIntegrable φ volume (-p) p :=
      (continuous_char_centered_adellProdMeasure hq_ico m).intervalIntegrable (-p) p
    have hg_iint : IntervalIntegrable (fun θ : ℝ ↦ (g θ : ℂ)) volume (-p) p :=
      (Complex.continuous_ofReal.comp (by fun_prop : Continuous g)).intervalIntegrable (-p) p
    have hg_cast : (∫ θ in -p..p, (g θ : ℂ)) = ((∫ θ in -p..p, g θ : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm (a := -p) (b := p) hg_int.intervalIntegrable
    rw [← hgauss, hg_split]
    dsimp only [II, I]
    rw [intervalIntegral.integral_sub hφ_int hg_iint, hg_cast]
    push_cast; ring
  have hI_le : I ≤ 2 / (p * σSq) := tail_gaussian_integral_le hp hσSq
  have hI_nonneg : 0 ≤ I :=
    mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun θ _ ↦ (Real.exp_pos _).le)
  have hII_le : ‖II‖ ≤ 12 / (p * σSq) := by
    have hbd_int :
        IntervalIntegrable
          (fun θ : ℝ ↦ (σSq / (3 * p)) * (|θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2)))
          volume (-p) p :=
      (Continuous.intervalIntegrable (by fun_prop) (-p) p)
    have hnorm_int : IntervalIntegrable (fun θ : ℝ ↦ ‖φ θ - (g θ : ℂ)‖) volume (-p) p :=
      (((continuous_char_centered_adellProdMeasure hq_ico m).sub
        (Complex.continuous_ofReal.comp (by fun_prop : Continuous g))).norm).intervalIntegrable
        (-p) p
    have hpw : ∀ θ ∈ Set.Icc (-p) p,
        ‖φ θ - (g θ : ℂ)‖ ≤ (σSq / (3 * p)) * (|θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2)) := by
      intro θ hθ
      have habs_le : |θ| ≤ p := abs_le.2 hθ
      have hchar := integral_cexp_sub_adellMean hq_ico m θ
      change φ θ = _ at hchar
      let z : ℂ := -Complex.I * adellErrorCoeff q m θ * (θ : ℂ) ^ 3
      have hfac : φ θ = (g θ : ℂ) * Complex.exp z := by
        have hg_cexp : (g θ : ℂ) = Complex.exp (-((σSq : ℂ) * (θ : ℂ) ^ 2 / 2)) := by
          dsimp only [g]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hchar, hg_cexp, ← Complex.exp_add]; congr 1; dsimp only [z]; ring
      have hnorm_z : ‖z‖ ≤ (σSq / (3 * p)) * |θ| ^ 3 := by
        have hnz : ‖z‖ = ‖adellErrorCoeff q m θ‖ * |θ| ^ 3 := by
          dsimp only [z]
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hnz]
        exact mul_le_mul_of_nonneg_right (norm_adellErrorCoeff_le hq_ico m θ) (by positivity)
      have hnorm_z2 : ‖z‖ ≤ σSq * θ ^ 2 / 3 := by
        calc ‖z‖ ≤ (σSq / (3 * p)) * |θ| ^ 3 := hnorm_z
          _ ≤ (σSq / (3 * p)) * (p * θ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc |θ| ^ 3 = |θ| * |θ| ^ 2 := by ring
              _ ≤ p * θ ^ 2 := by
                rw [sq_abs]; exact mul_le_mul_of_nonneg_right habs_le (sq_nonneg θ)
          _ = σSq * θ ^ 2 / 3 := by field_simp [hp.ne']
      have hsub_norm : ‖φ θ - (g θ : ℂ)‖ = g θ * ‖Complex.exp z - 1‖ := by
        rw [hfac, ← mul_sub_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      have hcexp_bd : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
        simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
      calc
        ‖φ θ - (g θ : ℂ)‖ = g θ * ‖Complex.exp z - 1‖ := hsub_norm
        _ ≤ g θ * (‖z‖ * Real.exp ‖z‖) := mul_le_mul_of_nonneg_left hcexp_bd (Real.exp_pos _).le
        _ ≤ g θ * (((σSq / (3 * p)) * |θ| ^ 3) * Real.exp (σSq * θ ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_z (Real.exp_le_exp.2 hnorm_z2) (Real.exp_pos _).le (by positivity))
            (Real.exp_pos _).le
        _ = (σSq / (3 * p)) * (|θ| ^ 3 * (Real.exp (-(σSq / 2) * θ ^ 2) *
              Real.exp (σSq * θ ^ 2 / 3))) := by dsimp only [g]; ring
        _ = (σSq / (3 * p)) * (|θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2)) := by
          congr 2; rw [← Real.exp_add]; congr 1; ring
    have hint_full := integrable_abs_cube_mul_exp_neg_mul_sq (show 0 < σSq / 6 by positivity)
    have hle_full :
        (∫ θ in -p..p, (σSq / (3 * p)) * (|θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2))) ≤
          (σSq / (3 * p)) * ∫ θ : ℝ, |θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hint_full (ae_of_all _ fun _ ↦ by positivity)) (by positivity)
    calc
      ‖II‖ ≤ ∫ θ in -p..p, ‖φ θ - (g θ : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ θ in -p..p, (σSq / (3 * p)) * (|θ| ^ 3 * Real.exp (-(σSq / 6) * θ ^ 2)) :=
        intervalIntegral.integral_mono_on (by linarith) hnorm_int hbd_int hpw
      _ ≤ (σSq / (3 * p)) * (1 / (σSq / 6) ^ 2) :=
        hle_full.trans_eq
          (congrArg _ (integral_abs_cube_mul_exp_neg_mul_sq (show 0 < σSq / 6 by positivity)))
      _ = 12 / (p * σSq) := by field_simp [hp.ne', hσSq.ne']; ring
  have h12_le : (12 : ℝ) ≤ 9 * Real.sqrt (2 * Real.pi) := by
    have hlt : (4 / 3 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    linarith [Real.lt_sqrt_of_sq_lt hlt]
  have hscale :
      ((1 / (2 * (Real.pi : ℂ))) * ∫ θ in -p..p, φ θ) -
          ((1 / (σ * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) * (II - (I : ℂ)) := by
    rw [← h_diff_split, mul_sub]
    congr 1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
    have hsq_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hpi_sq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    push_cast; field_simp [hpi_ne, hσ_ne, hsq_ne]; rw [← hpi_sq]
  have hnorm_pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have hcast : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hscale, norm_mul, hnorm_pi]
  have htri : ‖II - (I : ℂ)‖ ≤ ‖II‖ + I :=
    (norm_sub_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hI_nonneg])
  calc
    (1 / (2 * Real.pi)) * ‖II - (I : ℂ)‖ ≤ (1 / (2 * Real.pi)) * (‖II‖ + I) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (12 / (p * σSq) + 2 / (p * σSq)) := by gcongr
    _ ≤ (1 / (2 * Real.pi)) * (9 * Real.sqrt (2 * Real.pi) / (p * σSq) + 2 / (p * σSq)) := by
      gcongr
    _ = (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * p * σSq) := by
      field_simp [Real.pi_ne_zero, hp.ne', hσSq.ne']; ring

end CentralRegionGaussianApprox

/-! ### Tail Estimate on $p \le |\theta| \le \pi$ -/

section TailRegionBound

/-- Elementary trigonometric lower bound $1 - \cos\theta \ge \frac{\theta^2}{12}$ for
$|\theta| \le \pi$. -/
theorem sq_div_twelve_le_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / 12 ≤ 1 - Real.cos θ := by
  have hsin_sq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have habs_le : |θ| ≤ 3.15 := hθ.trans Real.pi_lt_d2.le
  have hhalf_sq : |θ| ^ 2 ≤ 9.9225 := by nlinarith [abs_nonneg θ]
  have h_pos_part : 0 ≤ |θ| / 2 - (|θ| / 2) ^ 3 / 6 := by
    rw [show |θ| / 2 - (|θ| / 2) ^ 3 / 6 = (|θ| / 2) * (1 - |θ| ^ 2 / 24) by ring]
    exact mul_nonneg (by positivity) (by linarith)
  have hsin_ge := Real.sin_ge_sub_cube (show 0 ≤ |θ| / 2 by positivity)
  have hsin_abs : (|θ| / 2 - (|θ| / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hsin_eq : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases abs_choice θ with h | h
      · rw [h]
      · rw [h, neg_div, Real.sin_neg, neg_sq]
    rw [← hsin_eq]; exact pow_le_pow_left₀ h_pos_part hsin_ge 2
  rw [hsin_sq, ← sq_abs θ]
  calc
    |θ| ^ 2 / 12 = (|θ| ^ 2 / 2) * (1 / 6) := by ring
    _ ≤ (|θ| ^ 2 / 2) * (1 - |θ| ^ 2 / 12) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (|θ| ^ 2 / 2) * (1 - |θ| ^ 2 / 24) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|θ| ^ 2 / 24)]) (by positivity)
    _ = 2 * (|θ| / 2 - (|θ| / 2) ^ 3 / 6) ^ 2 := by ring
    _ ≤ 2 * Real.sin (θ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_abs (by norm_num)

/-- Exact modulus formula for the characteristic function of $W_m(q)$ for $q \in [0, 1)$:
$$\left|\mathbb{E}\!\left[e^{i\theta(W_m(q) - \mathbb{E}[W_m(q)])}\right]\right|
  = \prod_{j=1}^m \frac{1}{\sqrt{1 + 2(1 - \cos\theta) q_j / (1 - q_j)^2}}.$$ -/
theorem norm_integral_cexp_sub_adellMean {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) (m : ℕ) (θ : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
        ∂adellProdMeasure m q‖ =
      ∏ j : Fin m,
        (Real.sqrt (1 + 2 * (1 - Real.cos θ) *
          (adellQ q m j / (1 - adellQ q m j) ^ 2)))⁻¹ := by
  have hadell := adellQ_mem_Ico hq m
  have hnorm_shift : ‖Complex.exp (-Complex.I * (θ : ℂ) * (adellMean q m : ℂ))‖ = 1 := by
    have harg : -Complex.I * (θ : ℂ) * (adellMean q m : ℂ) =
        Complex.I * ((-(θ * adellMean q m) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  rw [char_centered_adellProdMeasure_eq hq m θ, norm_mul, hnorm_shift, one_mul, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := hadell j
  have h1r_pos : 0 < 1 - adellQ q m j := sub_pos.2 hj.2
  have hrad_pos :
      0 < 1 + 2 * (1 - Real.cos θ) * (adellQ q m j / (1 - adellQ q m j) ^ 2) := by
    have hnonneg : 0 ≤ 2 * (1 - Real.cos θ) * (adellQ q m j / (1 - adellQ q m j) ^ 2) :=
      mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.2 (Real.cos_le_one θ)))
        (div_nonneg hj.1 (sq_nonneg _))
    linarith
  refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))).1 ?_
  rw [norm_div, div_pow, inv_pow, Real.sq_sqrt hrad_pos.le]
  have hnum : ‖1 - (adellQ q m j : ℂ)‖ ^ 2 = (1 - adellQ q m j) ^ 2 := by
    have hcast : (1 - (adellQ q m j : ℂ)) = ((1 - adellQ q m j : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le]
  have hden :
      ‖1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
        (1 - adellQ q m j) ^ 2 + 2 * (1 - Real.cos θ) * adellQ q m j := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hcexp : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; simp
    rw [hcexp]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.I_re, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.I_im, mul_one,
      zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hnum, hden]; field_simp [h1r_pos.ne', hrad_pos.ne']

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    1 + ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 + y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hys : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc 1 + (y a + ∑ i ∈ s, y i) ≤ (1 + y a) * (1 + ∑ i ∈ s, y i) := by
          nlinarith [mul_nonneg hya (Finset.sum_nonneg hys)]
      _ ≤ (1 + y a) * ∏ i ∈ s, (1 + y i) := mul_le_mul_of_nonneg_left (ih hys) (by linarith)

private lemma sum_sq_sub_sum_sq_le_two_mul_prod_one_add {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2 ≤ 2 * ∏ i ∈ s, (1 + y i) := by
  classical
  induction s using Finset.induction with
  | empty => norm_num
  | insert a s ha ih =>
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hys : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have hsum_le : ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 + y i) :=
      le_trans (le_add_of_nonneg_left zero_le_one) (one_add_sum_le_prod_one_add s hys)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    calc (y a + ∑ i ∈ s, y i) ^ 2 - (y a ^ 2 + ∑ i ∈ s, y i ^ 2)
          = ((∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2) + 2 * y a * ∑ i ∈ s, y i := by ring
      _ ≤ 2 * ∏ i ∈ s, (1 + y i) + 2 * y a * ∏ i ∈ s, (1 + y i) :=
        add_le_add (ih hys) (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = 2 * ((1 + y a) * ∏ i ∈ s, (1 + y i)) := by ring

private lemma integral_inv_sq_pos_le {a b : ℝ} (ha : 0 < a) (hle : a ≤ b) :
    ∫ θ in a..b, (θ ^ 2)⁻¹ ≤ a⁻¹ := by
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (θ ^ 2)⁻¹ θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hle] at hθ
    simpa using (hasDerivAt_inv (by linarith [hθ.1] : θ ≠ 0)).fun_neg
  have hcont : ContinuousOn (fun θ : ℝ ↦ (θ ^ 2)⁻¹) (Set.uIcc a b) :=
    ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ by
      rw [Set.uIcc_of_le hle] at hθ; exact pow_ne_zero 2 (by linarith [hθ.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  linarith [inv_nonneg.2 (ha.trans_le hle).le]

private lemma integral_inv_sq_neg_le {a b : ℝ} (hle : a ≤ b) (hb : b < 0) :
    ∫ θ in a..b, (θ ^ 2)⁻¹ ≤ (-b)⁻¹ := by
  have hderiv : ∀ θ ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (θ ^ 2)⁻¹ θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hle] at hθ
    simpa using (hasDerivAt_inv (by linarith [hθ.2] : θ ≠ 0)).fun_neg
  have hcont : ContinuousOn (fun θ : ℝ ↦ (θ ^ 2)⁻¹) (Set.uIcc a b) :=
    ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ by
      rw [Set.uIcc_of_le hle] at hθ; exact pow_ne_zero 2 (by linarith [hθ.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : -b⁻¹ = (-b)⁻¹ := by simp
  have h2 : -a⁻¹ = (-a)⁻¹ := by simp
  have ha0 : 0 ≤ (-a)⁻¹ := inv_nonneg.2 (by linarith)
  linarith

/-- Tail-region bound on the characteristic function of $W_m(q) - \mathbb{E}[W_m(q)]$ over
$p \le |\theta| \le \pi$, for $m \ge 2$ and $q \in (0, 1)$ with $p = 1 - q$:
$$\frac{1}{2\pi} \int_{p \le |\theta| \le \pi}
  \left|\mathbb{E}\!\left[e^{i\theta(W_m(q) - \mathbb{E}[W_m(q)])}\right]\right| \,\mathrm{d}\theta
  \le \frac{6\sqrt{2}}{\pi p \sigma_{m-1} \sigma_m}.$$ -/
theorem lemma8_char_tail {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (2 * Real.pi)) *
        ((∫ θ in -Real.pi..-(1 - q),
            ‖∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
              ∂adellProdMeasure m q‖) +
          ∫ θ in (1 - q)..Real.pi,
            ‖∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
              ∂adellProdMeasure m q‖) ≤
      6 * Real.sqrt 2 / (Real.pi * (1 - q) * adellSigmaPrev q m * adellSigma q m) := by
  let p : ℝ := 1 - q
  let σ : ℝ := adellSigma q m
  let σPrev : ℝ := adellSigmaPrev q m
  have hp : 0 < p := sub_pos.2 hq.2
  have hp_lt_pi : p < Real.pi := by
    have h1 : p < 1 := sub_lt_self 1 hq.1; linarith [Real.pi_gt_three]
  have hm1 : 1 ≤ m := by omega
  have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hq
  have hσ : 0 < σ := adellSigma_pos hm1 hq
  have hσPrev : 0 < σPrev := adellSigmaPrev_pos hm hq
  let φ : ℝ → ℂ := fun θ ↦
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
      ∂adellProdMeasure m q
  have hφ_cont : Continuous fun θ : ℝ ↦ ‖φ θ‖ :=
    (continuous_char_centered_adellProdMeasure hq_ico m).norm
  let C : ℝ := 6 * Real.sqrt 2 / (σPrev * σ)
  have hC : 0 ≤ C := by positivity
  have hpw (θ : ℝ) (hθ_le : |θ| ≤ Real.pi) (hθ_ne : θ ≠ 0) : ‖φ θ‖ ≤ C * (θ ^ 2)⁻¹ := by
    have hadell := adellQ_mem_Ico hq_ico m
    let x : Fin m → ℝ := fun j ↦ adellQ q m j / (1 - adellQ q m j) ^ 2
    have hx_nonneg : ∀ j : Fin m, 0 ≤ x j := fun j ↦ div_nonneg (hadell j).1 (sq_nonneg _)
    have hx_le : ∀ j : Fin m, x j ≤ q / p ^ 2 := fun j ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
      have hqj : adellQ q m j ≤ q := by
        rw [adellQ_def]
        exact mul_le_of_le_one_right hq.1.le
          ((div_le_one hm_pos).2 (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
      have hd1 : 0 < 1 - adellQ q m j := sub_pos.2 (hadell j).2
      exact div_le_div₀ hq.1.le hqj (sq_pos_of_pos hp)
        (sq_le_sq' (by linarith [hp]) (by linarith))
    have hcos_ge : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
    let y : Fin m → ℝ := fun j ↦ 2 * (1 - Real.cos θ) * x j
    have hy_nonneg : ∀ j : Fin m, 0 ≤ y j := fun j ↦
      mul_nonneg (mul_nonneg two_pos.le hcos_ge) (hx_nonneg j)
    have hsum_y : ∑ j : Fin m, y j = 2 * (1 - Real.cos θ) * adellSigmaSq q m := by
      dsimp only [y, x]; rw [← Finset.mul_sum, ← adellSigmaSq_def]
    have hsum_y2 : ∑ j : Fin m, y j ^ 2 ≤
        4 * (1 - Real.cos θ) ^ 2 * (q / p ^ 2) * adellSigmaSq q m := by
      have h1 : (∑ j : Fin m, y j ^ 2) = 4 * (1 - Real.cos θ) ^ 2 * ∑ j : Fin m, x j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [y]; ring
      have h2 : ∑ j : Fin m, x j ^ 2 ≤ (q / p ^ 2) * adellSigmaSq q m := by
        rw [adellSigmaSq_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by
          dsimp only [x]; rw [sq]; exact mul_le_mul_of_nonneg_right (hx_le j) (hx_nonneg j)
      rw [h1, mul_assoc (4 * (1 - Real.cos θ) ^ 2) (q / p ^ 2) (adellSigmaSq q m)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hprod_lb : 2 * (θ ^ 2 * σ * σPrev / 12) ^ 2 ≤ ∏ j : Fin m, (1 + y j) := by
      have h_bern := sum_sq_sub_sum_sq_le_two_mul_prod_one_add Finset.univ fun j _ ↦ hy_nonneg j
      have hsig : adellSigmaSq q m - q / p ^ 2 = adellSigmaPrevSq q m := by
        rw [adellSigmaSq_eq_add hm1]; dsimp only [p]; ring
      have h_diff :
          4 * (1 - Real.cos θ) ^ 2 * adellSigmaSq q m * adellSigmaPrevSq q m ≤
            (∑ j : Fin m, y j) ^ 2 - ∑ j : Fin m, y j ^ 2 := by
        rw [hsum_y]
        calc 4 * (1 - Real.cos θ) ^ 2 * adellSigmaSq q m * adellSigmaPrevSq q m
              = (2 * (1 - Real.cos θ) * adellSigmaSq q m) ^ 2 -
                  4 * (1 - Real.cos θ) ^ 2 * (q / p ^ 2) * adellSigmaSq q m := by
                rw [← hsig]; ring
          _ ≤ _ := sub_le_sub_left hsum_y2 _
      have h_cos_sq : (θ ^ 2 / 12) ^ 2 ≤ (1 - Real.cos θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (sq_div_twelve_le_one_sub_cos hθ_le) 2
      have hσ_nonneg := adellSigmaSq_nonneg hq.1.le m
      have hσPrev_nonneg := adellSigmaPrevSq_nonneg hq.1.le m
      have h_comb : 4 * (θ ^ 2 / 12) ^ 2 * σ ^ 2 * σPrev ^ 2 ≤ 2 * ∏ j : Fin m, (1 + y j) := by
        calc 4 * (θ ^ 2 / 12) ^ 2 * σ ^ 2 * σPrev ^ 2
            ≤ 4 * (1 - Real.cos θ) ^ 2 * adellSigmaSq q m * adellSigmaPrevSq q m := by
              rw [adellSigma_sq hq.1.le m, adellSigmaPrev_sq hq.1.le m]; gcongr
          _ ≤ 2 * ∏ j : Fin m, (1 + y j) := h_diff.trans h_bern
      linarith
    have hnorm_eq : ‖φ θ‖ = (Real.sqrt (∏ j : Fin m, (1 + y j)))⁻¹ := by
      rw [norm_integral_cexp_sub_adellMean hq_ico m θ, Finset.prod_inv_distrib,
        ← Real.sqrt_prod Finset.univ fun j _ ↦ by linarith [hy_nonneg j]]
    have hsq_pos : 0 < Real.sqrt 2 * (θ ^ 2 * σ * σPrev / 12) := by
      have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ_ne; positivity
    have hsqrt_lb : Real.sqrt 2 * (θ ^ 2 * σ * σPrev / 12) ≤ Real.sqrt (∏ j : Fin m, (1 + y j)) :=
      Real.le_sqrt_of_sq_le <| by
        simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hprod_lb
    rw [hnorm_eq]
    calc (Real.sqrt (∏ j : Fin m, (1 + y j)))⁻¹ ≤ (Real.sqrt 2 * (θ ^ 2 * σ * σPrev / 12))⁻¹ :=
        inv_anti₀ hsq_pos hsqrt_lb
      _ = C * (θ ^ 2)⁻¹ := by
        dsimp only [C]; have hθ2_ne : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ_ne
        field_simp [hσ.ne', hσPrev.ne', hθ2_ne]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hint_pos := integral_inv_sq_pos_le hp hp_lt_pi.le
  have hint_neg : ∫ θ in -Real.pi..-p, (θ ^ 2)⁻¹ ≤ p⁻¹ := by
    simpa only [neg_neg] using integral_inv_sq_neg_le (a := -Real.pi) (b := -p)
      (by linarith) (by linarith)
  have h_tail_bd (a b : ℝ) (hab : a ≤ b)
      (hnon0 : ∀ θ ∈ Set.Icc a b, |θ| ≤ Real.pi ∧ θ ≠ 0)
      (hint_ab : ∫ θ in a..b, (θ ^ 2)⁻¹ ≤ p⁻¹) :
      ∫ θ in a..b, ‖φ θ‖ ≤ C * p⁻¹ := by
    have hcont_inv : ContinuousOn (fun θ : ℝ ↦ C * (θ ^ 2)⁻¹) (Set.uIcc a b) :=
      ContinuousOn.const_mul (ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ by
        rw [Set.uIcc_of_le hab] at hθ; exact pow_ne_zero 2 (hnon0 θ hθ).2) C
    have hmono := intervalIntegral.integral_mono_on hab
      (hφ_cont.intervalIntegrable (μ := volume) a b) (hcont_inv.intervalIntegrable (μ := volume))
      fun θ hθ ↦ hpw θ (hnon0 θ hθ).1 (hnon0 θ hθ).2
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hint_ab hC)
  have h_pos_tail : ∫ θ in p..Real.pi, ‖φ θ‖ ≤ C * p⁻¹ :=
    h_tail_bd p Real.pi hp_lt_pi.le
      (fun θ hθ ↦ ⟨abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩, by linarith [hθ.1]⟩) hint_pos
  have h_neg_tail : ∫ θ in -Real.pi..-p, ‖φ θ‖ ≤ C * p⁻¹ :=
    h_tail_bd (-Real.pi) (-p) (by linarith)
      (fun θ hθ ↦ ⟨abs_le.2 ⟨hθ.1, by linarith [hθ.2]⟩, by linarith [hθ.2]⟩) hint_neg
  calc
    (1 / (2 * Real.pi)) * ((∫ θ in -Real.pi..-p, ‖φ θ‖) + ∫ θ in p..Real.pi, ‖φ θ‖)
        ≤ (1 / (2 * Real.pi)) * (C * p⁻¹ + C * p⁻¹) := by gcongr
    _ = 6 * Real.sqrt 2 / (Real.pi * p * σPrev * σ) := by
      dsimp only [C]; field_simp [Real.pi_ne_zero, hp.ne', hσPrev.ne', hσ.ne']; ring

end TailRegionBound

/-! ### Main Central-Region Estimate and Source Erratum Counterexample -/

section MainTheoremAndErratum

/-- Central-region estimate for $S(n, m)$: if $m \ge 2$ and $q \in (0, 1)$ satisfies
$\mathrm{adellMean}(q, m) = n - m$ (which automatically forces $m < n$), with $p = 1 - q$, then
$$\left|\frac{q^{n-m} \prod_{j=1}^m (m - q j)}{m^n} S(n, m)
    - \frac{1}{\sigma_m \sqrt{2\pi}}\right|
  \le \frac{2 + 9\sqrt{2\pi}}{2\pi p \sigma_m^2}
    + \frac{6\sqrt{2}}{\pi p \sigma_{m-1}\sigma_m}.$$ -/
theorem stirlingSecond_central_estimate {m n : ℕ} (hm : 2 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hmean : adellMean q m = (n - m : ℝ)) :
    |((q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m : ℝ) ^ n) *
          (n.stirlingSecond m : ℝ) -
        1 / (adellSigma q m * Real.sqrt (2 * Real.pi))| ≤
      (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * (1 - q) * adellSigmaSq q m) +
        6 * Real.sqrt 2 / (Real.pi * (1 - q) * adellSigmaPrev q m * adellSigma q m) := by
  have hm1 : 1 ≤ m := by omega
  have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hq
  have hpos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by rw [← hmean]; exact adellMean_pos hm1 hq
  have hmn : m < n := by exact_mod_cast sub_pos.1 hpos
  let p : ℝ := 1 - q
  let φ : ℝ → ℂ := fun θ ↦
    ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (adellMean q m : ℂ)))
      ∂adellProdMeasure m q
  have hrep := stirlingSecond_mul_prefactor_eq_integral_char_complex hm1 hmn.le hq
  have hmean_cast : ((n - m : ℕ) : ℂ) = (adellMean q m : ℂ) := by
    rw [hmean, Nat.cast_sub hmn.le]; push_cast; rfl
  simp_rw [hmean_cast] at hrep
  have hcont_φ := continuous_char_centered_adellProdMeasure hq_ico m
  have hsplit :
      (∫ θ in -Real.pi..Real.pi, φ θ) =
        (∫ θ in -Real.pi..-p, φ θ) + (∫ θ in -p..p, φ θ) + ∫ θ in p..Real.pi, φ θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_φ.intervalIntegrable (μ := volume) (-Real.pi) (-p))
      (hcont_φ.intervalIntegrable (μ := volume) (-p) p)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_φ.intervalIntegrable (μ := volume) (-Real.pi) p)
      (hcont_φ.intervalIntegrable (μ := volume) p Real.pi)
    rw [← h2, ← h1]
  let L : ℝ :=
    ((q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m : ℝ) ^ n) *
      (n.stirlingSecond m : ℝ)
  let M : ℝ := 1 / (adellSigma q m * Real.sqrt (2 * Real.pi))
  have hLM_complex :
      (L : ℂ) - (M : ℂ) =
        (((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -p..p, φ θ)) - (M : ℂ)) +
          (((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..-p, φ θ)) +
            ((1 / (2 * (Real.pi : ℂ))) * (∫ θ in p..Real.pi, φ θ))) := by
    change (L : ℂ) = (1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..Real.pi, φ θ) at hrep
    rw [hrep, hsplit]; ring
  have hnorm_pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have hcast : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : 0 < p := sub_pos.2 hq.2
  have hp_lt_pi : p < Real.pi := by
    have h1 : p < 1 := sub_lt_self 1 hq.1; linarith [Real.pi_gt_three]
  have h_neg_tail : ‖∫ θ in -Real.pi..-p, φ θ‖ ≤ ∫ θ in -Real.pi..-p, ‖φ θ‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have h_pos_tail : ‖∫ θ in p..Real.pi, φ θ‖ ≤ ∫ θ in p..Real.pi, ‖φ θ‖ :=
    intervalIntegral.norm_integral_le_integral_norm hp_lt_pi.le
  have h_tails :
      ‖((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..-p, φ θ)) +
          ((1 / (2 * (Real.pi : ℂ))) * (∫ θ in p..Real.pi, φ θ))‖ ≤
        6 * Real.sqrt 2 / (Real.pi * p * adellSigmaPrev q m * adellSigma q m) := by
    calc ‖((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..-p, φ θ)) +
            ((1 / (2 * (Real.pi : ℂ))) * (∫ θ in p..Real.pi, φ θ))‖
          ≤ ‖(1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..-p, φ θ)‖ +
              ‖(1 / (2 * (Real.pi : ℂ))) * (∫ θ in p..Real.pi, φ θ)‖ := norm_add_le _ _
      _ = (1 / (2 * Real.pi)) * ‖∫ θ in -Real.pi..-p, φ θ‖ +
            (1 / (2 * Real.pi)) * ‖∫ θ in p..Real.pi, φ θ‖ := by rw [norm_mul, norm_mul, hnorm_pi]
      _ ≤ (1 / (2 * Real.pi)) * ((∫ θ in -Real.pi..-p, ‖φ θ‖) + ∫ θ in p..Real.pi, ‖φ θ‖) := by
          rw [mul_add]; gcongr
      _ ≤ 6 * Real.sqrt 2 / (Real.pi * p * adellSigmaPrev q m * adellSigma q m) :=
          lemma8_char_tail hm hq
  calc |L - M| = ‖((L - M : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(L : ℂ) - (M : ℂ)‖ := by push_cast; rfl
    _ ≤ ‖((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -p..p, φ θ)) - (M : ℂ)‖ +
          ‖((1 / (2 * (Real.pi : ℂ))) * (∫ θ in -Real.pi..-p, φ θ)) +
            ((1 / (2 * (Real.pi : ℂ))) * (∫ θ in p..Real.pi, φ θ))‖ := by
        rw [hLM_complex]; exact norm_add_le _ _
    _ ≤ (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * p * adellSigmaSq q m) +
          6 * Real.sqrt 2 / (Real.pi * p * adellSigmaPrev q m * adellSigma q m) :=
        add_le_add (lemma7_char_approx hm1 hq) h_tails

/-- Unconditioned central-region estimate for $2 \le m < n$ evaluated at `q = adellQParam n m`. -/
theorem stirlingSecond_central_estimate_of_lt {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    let q := adellQParam n m
    |((q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m : ℝ) ^ n) *
          (n.stirlingSecond m : ℝ) -
        1 / (adellSigma q m * Real.sqrt (2 * Real.pi))| ≤
      (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * (1 - q) * adellSigmaSq q m) +
        6 * Real.sqrt 2 / (Real.pi * (1 - q) * adellSigmaPrev q m * adellSigma q m) :=
  stirlingSecond_central_estimate hm (adellQParam_mem_Ioo (by omega) hmn)
    (adellMean_adellQParam (by omega) hmn)

/-- Counterexample showing that placing $q^{n-m}$ in the denominator of the normalized Stirling
prefactor (rather than in the numerator) fails the central-region upper bound at
$(m, n) = (5, 10)$. -/
theorem literal_th5_false_at_5_10 :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, adellMean q 5 = ((10 : ℝ) - (5 : ℝ)) ∧
      (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * (1 - q) * adellSigmaSq q 5) +
          6 * Real.sqrt 2 / (Real.pi * (1 - q) * adellSigmaPrev q 5 * adellSigma q 5) <
        |((∏ j : Fin 5, ((5 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) /
              ((5 : ℝ) ^ 10 * q ^ (10 - 5))) *
            (Nat.stirlingSecond 10 5 : ℝ) -
          1 / (adellSigma q 5 * Real.sqrt (2 * Real.pi))| := by
  let q : ℝ := adellQParam 10 5
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by norm_num) (by norm_num)
  have hmean : adellMean q 5 = ((10 : ℝ) - (5 : ℝ)) := by
    simpa using adellMean_adellQParam (m := 5) (n := 10) (by norm_num) (by norm_num)
  refine ⟨q, hq, hmean, ?_⟩
  have hmean_lower : adellMean (7 / 10 : ℝ) 5 < 5 := by
    rw [adellMean_def, Fin.sum_univ_five]; simp only [adellQ_def]; norm_num
  have hmean_upper : (5 : ℝ) < adellMean (71 / 100 : ℝ) 5 := by
    rw [adellMean_def, Fin.sum_univ_five]; simp only [adellQ_def]; norm_num
  have hmono_mean := strictMonoOn_adellMean (m := 5) (by norm_num)
  have hq_gt : (7 / 10 : ℝ) < q := by
    by_contra hle; push Not at hle
    linarith [hmono_mean.monotoneOn (Set.Ioo_subset_Ico_self hq) ⟨by norm_num, by norm_num⟩ hle]
  have hq_lt : q < (71 / 100 : ℝ) := by
    by_contra hle; push Not at hle
    linarith [hmono_mean.monotoneOn ⟨by norm_num, by norm_num⟩ (Set.Ioo_subset_Ico_self hq) hle]
  have hp_gt : (29 / 100 : ℝ) < 1 - q := by linarith
  have hsig_710 : (12 : ℝ) < adellSigmaSq (7 / 10 : ℝ) 5 := by
    rw [adellSigmaSq_def, Fin.sum_univ_five]; simp only [adellQ_def]; norm_num
  have hsigprev_710 : (4 : ℝ) < adellSigmaPrevSq (7 / 10 : ℝ) 5 := by
    rw [adellSigmaPrevSq_def, Fin.sum_univ_four]; simp only [adellVQ_def]; norm_num
  have hsig_gt : (12 : ℝ) < adellSigmaSq q 5 := by
    linarith [monoOn_adellSigmaSq 5 (⟨by norm_num, by norm_num⟩ : (7 / 10 : ℝ) ∈ Set.Ico 0 1)
      (Set.Ioo_subset_Ico_self hq) hq_gt.le]
  have hsigprev_gt : (4 : ℝ) < adellSigmaPrevSq q 5 := by
    linarith [monoOn_adellSigmaPrevSq 5 (⟨by norm_num, by norm_num⟩ : (7 / 10 : ℝ) ∈ Set.Ico 0 1)
      (Set.Ioo_subset_Ico_self hq) hq_gt.le]
  have hσ_gt : (3.4 : ℝ) < adellSigma q 5 := by
    rw [adellSigma_def]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hσPrev_gt : (2 : ℝ) < adellSigmaPrev q 5 := by
    rw [adellSigmaPrev_def]; exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsqrt_2pi_lo : (2 : ℝ) < Real.sqrt (2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsqrt_2pi_hi : Real.sqrt (2 * Real.pi) < (2.51 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.2 (by linarith)
  have hsqrt_2_hi : Real.sqrt 2 < (1.42 : ℝ) := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hrhs1 :
      (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * (1 - q) * adellSigmaSq q 5) <
        (1.13 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hden : (21.8544 : ℝ) < 2 * Real.pi * (1 - q) * adellSigmaSq q 5 := by
      calc (21.8544 : ℝ) = 2 * 3.14 * (29 / 100) * 12 := by norm_num
        _ < 2 * Real.pi * (1 - q) * adellSigmaSq q 5 := by gcongr
    nlinarith
  have hrhs2 :
      6 * Real.sqrt 2 / (Real.pi * (1 - q) * adellSigmaPrev q 5 * adellSigma q 5) <
        (1.38 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hden : (6.19208 : ℝ) < Real.pi * (1 - q) * adellSigmaPrev q 5 * adellSigma q 5 := by
      calc (6.19208 : ℝ) = 3.14 * (29 / 100) * 2 * 3.4 := by norm_num
        _ < Real.pi * (1 - q) * adellSigmaPrev q 5 * adellSigma q 5 := by gcongr
    nlinarith
  have hprod_lb : (138 : ℝ) < ∏ j : Fin 5, ((5 : ℝ) - q * ((j : ℕ) + 1 : ℝ)) := by
    have hval : ∀ j : Fin 5, (0 : ℝ) < (5 : ℝ) - (71 / 100 : ℝ) * ((j : ℕ) + 1 : ℝ) ∧
        (5 : ℝ) - (71 / 100 : ℝ) * ((j : ℕ) + 1 : ℝ) ≤ (5 : ℝ) - q * ((j : ℕ) + 1 : ℝ) := by
      intro j; fin_cases j <;> constructor <;> linarith
    have hlt : (138 : ℝ) < ∏ j : Fin 5, ((5 : ℝ) - (71 / 100 : ℝ) * ((j : ℕ) + 1 : ℝ)) := by
      rw [Fin.prod_univ_five]; norm_num
    exact hlt.trans_le (Finset.prod_le_prod₀ (fun j _ ↦ (hval j).1.le) fun j _ ↦ (hval j).2)
  have hq5_ub : q ^ (10 - 5) < (0.181 : ℝ) := by
    have hpow : q ^ (10 - 5) < (71 / 100 : ℝ) ^ 5 := by gcongr
    linarith [show (71 / 100 : ℝ) ^ 5 < 0.181 by norm_num]
  have hstirl : Nat.stirlingSecond 10 5 = 42525 := by decide
  have hmain_lb :
      (3.3 : ℝ) < ((∏ j : Fin 5, ((5 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) /
            ((5 : ℝ) ^ 10 * q ^ (10 - 5))) * (Nat.stirlingSecond 10 5 : ℝ) := by
    rw [hstirl, show ((42525 : ℕ) : ℝ) = 42525 by norm_num, ← mul_div_right_comm,
      lt_div_iff₀ (mul_pos (by positivity) (pow_pos hq.1 _))]
    have hden_ub : (5 : ℝ) ^ 10 * q ^ (10 - 5) < (5 : ℝ) ^ 10 * (0.181 : ℝ) := by gcongr
    nlinarith
  have hgauss_ub : 1 / (adellSigma q 5 * Real.sqrt (2 * Real.pi)) < (0.15 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hden : (6.8 : ℝ) < adellSigma q 5 * Real.sqrt (2 * Real.pi) := by
      calc (6.8 : ℝ) = 3.4 * 2 := by norm_num
        _ < adellSigma q 5 * Real.sqrt (2 * Real.pi) := by gcongr
    linarith
  have hlhs_gt :
      (3.15 : ℝ) <
        |((∏ j : Fin 5, ((5 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) /
              ((5 : ℝ) ^ 10 * q ^ (10 - 5))) *
            (Nat.stirlingSecond 10 5 : ℝ) -
          1 / (adellSigma q 5 * Real.sqrt (2 * Real.pi))| :=
    (by linarith : (3.15 : ℝ) < _).trans_le (le_abs_self _)
  linarith

end MainTheoremAndErratum

end

end Papers.arxiv_2407_08246
