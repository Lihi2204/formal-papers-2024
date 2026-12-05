module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.Complex.QuadrantRotation
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FourierCosine
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bäumer Relativistic Diffusion Propagator (`arXiv:2407.00096v1`)

Formalization of `src/05_Baeumer_Hamiltonian.tex` and `Eq:SP` (`appx3:221`): Wick-rotated
Hamiltonian, momentum integrability, half-line and Fourier cosine inner representations,
quadrant-rotated outer representation, Wick rotation to the Salpeter outer cone, massless
Cauchy limit, closed-form Macdonald $K_1$ formula, positivity, normalization, large-$x$
exponential tails, classical Gaussian diffusion limit, Cauchy/Gaussian crossovers, peak
evolution, exact second moment $\langle x^2 \rangle = t / m$, and all six verified
source discrepancies (`05:9`, `05:39`, `05:85`, `05:108`, `05:140`, `05:146`) under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex MeasureTheory Set Filter
open scoped Topology Real NNReal FourierTransform

/-! ### Section 1: Hamiltonian, Integrability, Half-Line Splitting, and RDE Erratum -/

/-- The Bäumer Hamiltonian equals `I` times the Salpeter Hamiltonian (`05:4`, `eq:Baeumer_H`). -/
theorem baeumerHamiltonian_eq_I_mul_salpeter (m p : ℝ) :
    baeumerHamiltonian m p = I * (salpeterHamiltonian m p : ℂ) := by
  rw [baeumerHamiltonian_apply, salpeterHamiltonian_apply, ofReal_sub]; ring

/-- Regularized Salpeter propagator at `t = 0`, `eps = t` equals `baeumerPropagator` (`05:15`). -/
theorem salpeterPropagatorReg_zero_time_eq_baeumer (m x t : ℝ) :
    salpeterPropagatorReg m t x 0 = baeumerPropagator m x t := by
  rw [salpeterPropagatorReg_apply, propagatorReg_apply, baeumerPropagator_apply]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [salpeterHamiltonian_apply]; ring)

private lemma abs_le_sqrt_sq_add_sq (m p : ℝ) : |p| ≤ Real.sqrt (m ^ 2 + p ^ 2) :=
  (Real.sqrt_sq_eq_abs p).symm ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m))

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; refine IntegrableOn.union ?_ hpos
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
    (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
  simpa [Function.comp_def, abs_neg] using hpos.congr_set_ae Ioi_ae_eq_Ici.symm

private lemma baeumer_cos_integrand_eq (m x t : ℝ) :
    (fun p : ℝ ↦ Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x)) =
      fun p : ℝ ↦ Real.exp (-t * Real.sqrt (p ^ 2 + m ^ 2)) * Real.cos (x * p) :=
  funext fun p ↦ by rw [add_comm (m ^ 2), mul_comm p x, neg_mul, neg_mul, mul_comm _ t]

/-- For `t > 0`, the Bäumer Fourier integrand is integrable on `ℝ` (`05:15`). -/
theorem integrable_baeumerFourierIntegrand (m x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ ↦ exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
      I * (p : ℂ) * (x : ℂ))) :=
  ((integrable_exp_neg_mul_abs ht).const_mul (Real.exp (m * t))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p ↦ by
      rw [Complex.norm_exp, show (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
          I * (p : ℂ) * (x : ℂ)).re = m * t + -t * Real.sqrt (m ^ 2 + p ^ 2) by simp; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [abs_le_sqrt_sq_add_sq m p])) (Real.exp_pos _).le)

/-- Half-line integrability on `(0, ∞)` of the Bäumer Fourier integrand (`05:20`). -/
theorem integrableOn_baeumerFourierIntegrand_Ioi (m x : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : ℝ ↦ exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
      I * (p : ℂ) * (x : ℂ))) (Ioi 0) :=
  (integrable_baeumerFourierIntegrand m x ht).integrableOn

/-- Decomposition `G = G₊ + G₋` into half-line momentum integrals (`05:20`). -/
theorem baeumerPropagator_eq_pm_sum (m x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagator m x t =
      (1 / (2 * (Real.pi : ℂ))) * (∫ p in Ioi (0 : ℝ), exp (-((Real.sqrt (m ^ 2 + p ^ 2) -
        m : ℝ) : ℂ) * (t : ℂ) + I * (p : ℂ) * (x : ℂ))) +
      (1 / (2 * (Real.pi : ℂ))) * (∫ p in Ioi (0 : ℝ), exp (-((Real.sqrt (m ^ 2 + p ^ 2) -
        m : ℝ) : ℂ) * (t : ℂ) - I * (p : ℂ) * (x : ℂ))) := by
  have hint := integrable_baeumerFourierIntegrand m x ht
  rw [baeumerPropagator_apply, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, add_comm, mul_add]; congr 2
  rw [← neg_zero, ← integral_comp_neg_Iic (0 : ℝ), neg_zero]
  exact (setIntegral_congr_fun measurableSet_Iic fun p _ ↦ by
    simp only [neg_sq, ofReal_neg]; congr 1; ring).symm

/-- The Bäumer propagator equals the real Fourier cosine inner integral (`05:46`). -/
theorem baeumerPropagator_eq_ofReal_baeumerPropagatorReal (m x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagator m x t = (baeumerPropagatorReal m x t : ℂ) := by
  have hm' : IntegrableOn (fun p : ℝ ↦ exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) *
      (t : ℂ) - I * (p : ℂ) * (x : ℂ))) (Ioi 0) := by
    simpa only [ofReal_neg, mul_neg, ← sub_eq_add_neg] using
      integrableOn_baeumerFourierIntegrand_Ioi m (-x) ht
  have hcomm := Complex.ofRealCLM.integral_comp_comm ((baeumer_cos_integrand_eq m x t).symm ▸
    Real.integrableOn_exp_neg_mul_sqrt_sq_add_sq_mul_cos ht m x)
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [baeumerPropagator_eq_pm_sum m x ht, baeumerPropagatorReal_apply, ← mul_add,
    ← integral_add (integrableOn_baeumerFourierIntegrand_Ioi m x ht) hm',
    show (∫ p in Ioi (0 : ℝ), _) = (2 * (Real.exp (m * t) : ℂ)) * ∫ p in Ioi (0 : ℝ),
        ((Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x) : ℝ) : ℂ) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
      rw [show -((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) = ((m * t +
          -Real.sqrt (m ^ 2 + p ^ 2) * t : ℝ) : ℂ) by push_cast; ring, show I * (p : ℂ) *
          (x : ℂ) = ((p * x : ℝ) : ℂ) * I by push_cast; ring, sub_eq_add_neg, ← neg_mul,
        ← ofReal_neg, Complex.exp_add_mul_I, Complex.exp_add_mul_I]
      simp only [← ofReal_exp, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.exp_add]; push_cast; ring, hcomm]
  set I₀ : ℝ := ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x)
  push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Exact momentum-space time evolution for the Bäumer Fourier symbol (`05:9` repaired). -/
theorem hasDerivAt_baeumerFourierSymbol {m : ℝ} (hm : 0 < m) (p t : ℝ) :
    let lam : ℝ := -m * (Real.sqrt (1 + (p / m) ^ 2) - 1)
    lam = -(Real.sqrt (m ^ 2 + p ^ 2) - m) ∧
      HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
  have hrt : m * Real.sqrt (1 + (p / m) ^ 2) = Real.sqrt (m ^ 2 + p ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hm.le]; rw [← Real.sqrt_mul (sq_nonneg m),
      show m ^ 2 * (1 + (p / m) ^ 2) = m ^ 2 + p ^ 2 by field_simp [hm.ne']]
  exact ⟨by linear_combination -hrt,
    (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _)).exp.congr_deriv (mul_comm _ _)⟩

private lemma tendsto_sqrt_add_sq_sub_div_sq {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun p : ℝ ↦ (Real.sqrt (a + s * p ^ 2) - Real.sqrt a) / p ^ 2)
      (𝓝[>] 0) (𝓝 (s / (2 * Real.sqrt a))) := by
  have hc : ContinuousAt (fun p : ℝ ↦ s / (Real.sqrt (a + s * p ^ 2) + Real.sqrt a)) 0 := by
    fun_prop (disch := positivity)
  refine (show Tendsto (fun p : ℝ ↦ s / (Real.sqrt (a + s * p ^ 2) + Real.sqrt a)) (𝓝[>] 0)
    (𝓝 (s / (2 * Real.sqrt a))) from by
      simpa [two_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((by fun_prop : Continuous fun p : ℝ ↦
    a + s * p ^ 2).tendsto 0).eventually (Ioi_mem_nhds (by simpa using ha)))] with p hp1 hp2
  rw [div_eq_div_iff (by positivity) (pow_ne_zero 2 hp1.ne')]
  nlinarith [Real.sq_sqrt hp2.le, Real.sq_sqrt ha.le]

/-- **Refuted source claim (`05:9`, `05:11`)**: `2D(√(1 + ∂_x^2) - 1)` disagrees with
`-(√(m^2+p^2)-m)`
in sign and `1/m^2` scaling. -/
theorem erratum_rde_hamiltonian_sign_and_scaling {m : ℝ} (hm : 0 < m) :
    (∀ {p : ℝ}, p ≠ 0 → -(Real.sqrt (m ^ 2 + p ^ 2) - m) < 0 ∧
        0 < m * (Real.sqrt (1 + p ^ 2) - 1) ∧
        m * (Real.sqrt (1 + p ^ 2) - 1) ≠ -(Real.sqrt (m ^ 2 + p ^ 2) - m)) ∧
    Tendsto (fun p : ℝ ↦ (m * (Real.sqrt (1 - p ^ 2) - 1)) / p ^ 2) (𝓝[>] 0) (𝓝 (-m / 2)) ∧
    Tendsto (fun p : ℝ ↦ (-(Real.sqrt (m ^ 2 + p ^ 2) - m)) / p ^ 2) (𝓝[>] 0)
      (𝓝 (-1 / (2 * m))) ∧
    ∃ p ∈ Ioo (0 : ℝ) 1,
      m * (Real.sqrt (1 - p ^ 2) - 1) ≠ -(Real.sqrt (m ^ 2 + p ^ 2) - m) := by
  have hp : Tendsto (fun p : ℝ ↦ (m * (Real.sqrt (1 - p ^ 2) - 1)) / p ^ 2) (𝓝[>] 0)
      (𝓝 (-m / 2)) := by simpa only [mul_div_assoc, neg_one_mul, ← sub_eq_add_neg, Real.sqrt_one,
    mul_one, show m * (-1 / 2) = -m / 2 by ring] using
    (tendsto_sqrt_add_sq_sub_div_sq zero_lt_one (-1)).const_mul m
  have ht' : Tendsto (fun p : ℝ ↦ (-(Real.sqrt (m ^ 2 + p ^ 2) - m)) / p ^ 2) (𝓝[>] 0)
      (𝓝 (-1 / (2 * m))) := by simpa only [one_mul, Real.sqrt_sq hm.le, neg_div] using
    (tendsto_sqrt_add_sq_sub_div_sq (sq_pos_of_pos hm) 1).neg
  refine ⟨fun {p} hpn ↦ ?_, hp, ht', ?_⟩
  · have hml := Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right (m ^ 2) (sq_pos_of_ne_zero hpn))
    have h1l := Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_ne_zero hpn] : 1 ^ 2 < 1 + p ^ 2)
    exact ⟨by linarith, mul_pos hm (sub_pos.mpr h1l), by nlinarith [sub_pos.mpr h1l]⟩
  · by_contra h_all; push Not at h_all
    have hm_eq := tendsto_nhds_unique (hp.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hpo; rw [h_all p hpo])) ht'
    have hm1 : m = 1 := by nlinarith [show m ^ 2 = 1 by field_simp [hm.ne'] at hm_eq; linarith]
    subst hm1; linarith [h_all (1 / 2) ⟨by norm_num, by norm_num⟩,
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : 1 - (1 / 2) ^ 2 < (7 / 8 : ℝ) ^ 2),
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : 1 ^ 2 + (1 / 2) ^ 2 < (9 / 8 : ℝ) ^ 2)]

/-! ### Section 2: Closed-Form Macdonald Solution, Massless Cauchy Limit, and Normalization -/

/-- Closed-form Macdonald `K₁` solution for `m > 0`, `t > 0` (`05:140` repaired, `appx3:221`). -/
theorem baeumerPropagatorReal_eq_closed_of_pos {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagatorReal m x t = baeumerPropagatorClosed m x t := by
  rw [baeumerPropagatorReal_apply, baeumerPropagatorClosed_of_ne_zero hm.ne',
    baeumer_cos_integrand_eq, Real.integral_exp_neg_mul_sqrt_sq_add_sq_mul_cos ht hm x,
    add_comm (t ^ 2) (x ^ 2)]; ring

/-- Exact massless (`m = 0`) Bäumer propagator (`05:99`, `eq:propagator_m0_A`). -/
theorem baeumerPropagatorReal_zero (x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagatorReal 0 x t = t / (Real.pi * (t ^ 2 + x ^ 2)) := by
  have hre : (-(t : ℂ) + I * (x : ℂ)).re < 0 := by simp [ht]
  have hre_eval := congrArg Complex.re (integral_exp_mul_complex_Ioi hre 0)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (integrableOn_exp_mul_complex_Ioi hre 0)] at hre_eval
  have hcongr : EqOn (fun p : ℝ ↦ Real.exp (-Real.sqrt (0 ^ 2 + p ^ 2) * t) * Real.cos (p * x))
      (fun p : ℝ ↦ Complex.reCLM (exp ((-(t : ℂ) + I * (x : ℂ)) * (p : ℂ)))) (Ioi 0) :=
    fun p (hp : 0 < p) ↦ by
      dsimp only; rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hp.le, Complex.reCLM_apply,
        show (-(t : ℂ) + I * (x : ℂ)) * (p : ℂ) = ((-p * t : ℝ) : ℂ) +
          ((p * x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_re]; simp
  rw [baeumerPropagatorReal_apply, zero_mul, Real.exp_zero,
    setIntegral_congr_fun measurableSet_Ioi hcongr, hre_eval]
  simp only [ofReal_zero, mul_zero, exp_zero, div_re, neg_re, neg_im, one_re, one_im, add_re,
    add_im, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_im, normSq_apply]
  field_simp [Real.pi_ne_zero, (by positivity : t ^ 2 + x ^ 2 ≠ 0)]; ring

/-- At `m = 0`, `baeumerPropagatorReal` equals `cauchyPDFReal 0 t` (`05:102`). -/
theorem baeumerPropagatorReal_zero_eq_cauchyPDFReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagatorReal 0 x t = ProbabilityTheory.cauchyPDFReal 0 (⟨t, ht.le⟩ : ℝ≥0) x := by
  let γ : ℝ≥0 := ⟨t, ht.le⟩; change _ = ProbabilityTheory.cauchyPDFReal 0 γ x
  rw [baeumerPropagatorReal_zero x ht, ProbabilityTheory.cauchyPDFReal_def, sub_zero,
    show (γ : ℝ) = t from rfl]
  field_simp [Real.pi_ne_zero, ht.ne', (by positivity : t ^ 2 + x ^ 2 ≠ 0)]; ring

/-- Unified closed-form identity for `baeumerPropagatorReal m x t` for all `m ≥ 0`, `t > 0`. -/
theorem baeumerPropagatorReal_eq_closed {m : ℝ} (hm : 0 ≤ m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    baeumerPropagatorReal m x t = baeumerPropagatorClosed m x t :=
  (eq_or_lt_of_le hm).elim (fun h ↦ by
    subst h; rw [baeumerPropagatorReal_zero x ht, baeumerPropagatorClosed_zero])
    fun h ↦ baeumerPropagatorReal_eq_closed_of_pos h x ht

/-- Polar form `Eq:SP` (`appx3:221`): `G_SP(r, θ) = (m/π) cos θ exp(m r cos θ) K₁(mr)`. -/
theorem baeumerPropagatorClosed_polar {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let r : ℝ := Real.sqrt (x ^ 2 + t ^ 2); let c : ℝ := t / r
    baeumerPropagatorClosed m x t =
      (m / Real.pi) * c * Real.exp (m * r * c) * Real.besselK 1 (m * r) := by
  intro r c; have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [baeumerPropagatorClosed_of_ne_zero hm.ne', show m * r * c = m * t by
    dsimp only [c]; field_simp [hr]]; dsimp only [c, r]; ring

/-- Strict positivity of the Bäumer probability density for all `m ≥ 0`, `t > 0`, `x : ℝ`. -/
theorem baeumerPropagatorReal_pos {m : ℝ} (hm : 0 ≤ m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < baeumerPropagatorReal m x t := by
  rw [baeumerPropagatorReal_eq_closed hm x ht]; rcases eq_or_lt_of_le hm with rfl | h
  · rw [baeumerPropagatorClosed_zero]; positivity
  · rw [baeumerPropagatorClosed_of_ne_zero h.ne']
    exact mul_pos (by positivity) (Real.besselK_pos 1 (by positivity))

/-- **Refuted source claim (`05:140`)**: `-(mt e^{-mt})/(π √(x^2+t^2)) K₁(...) < 0 < G_B(m, x,
t)`. -/
theorem erratum_baeumerClosed_sign_and_exp {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    -(m * t * Real.exp (-m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
        Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2)) < 0 ∧
      -(m * t * Real.exp (-m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
        Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2)) ≠ baeumerPropagatorReal m x t :=
  let hneg : -(m * t * Real.exp (-m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
      Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2)) < 0 := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity))
    (Real.besselK_pos 1 (by positivity))
  ⟨hneg, (hneg.trans (baeumerPropagatorReal_pos hm.le x ht)).ne⟩

private lemma tendsto_sqrt_mul_exp_mul_besselK_one :
    Tendsto (fun y : ℝ ↦ Real.sqrt (2 * y / Real.pi) * Real.exp y * Real.besselK 1 y)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)) ?_ ?_ <;>
  filter_upwards [eventually_gt_atTop 0] with y hy <;>
  have hfac : Real.sqrt (2 * y / Real.pi) * Real.exp y *
      (Real.sqrt (Real.pi / (2 * y)) * Real.exp (-y)) = 1 := by
    rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity), show 2 * y / Real.pi *
      (Real.pi / (2 * y)) = 1 by field_simp [hy.ne', Real.pi_ne_zero],
      Real.sqrt_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · exact hfac.symm.le.trans (mul_le_mul_of_nonneg_left ((Real.besselK_one_half hy).symm ▸
      Real.besselK_mono_left hy (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by positivity))
  · exact (mul_le_mul_of_nonneg_left ((Real.besselK_three_halves hy).symm ▸
      Real.besselK_mono_left hy (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2))
      (by positivity)).trans_eq (by rw [← mul_assoc, hfac, one_mul])

/-- Exponential spatial decay bound: `baeumerPropagatorReal m x t ≤ C * exp (-m * |x|)`. -/
theorem exists_bound_baeumerPropagatorReal_le_exp {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ∃ C > 0, ∀ x : ℝ, baeumerPropagatorReal m x t ≤ C * Real.exp (-m * |x|) := by
  refine ⟨(m * Real.exp (m * t) / Real.pi) * Real.sqrt (Real.pi / (2 * m * t)) *
    (1 + 1 / (m * t)), by positivity, fun x ↦ ?_⟩
  rw [baeumerPropagatorReal_eq_closed_of_pos hm x ht, baeumerPropagatorClosed_of_ne_zero hm.ne']
  set r : ℝ := Real.sqrt (x ^ 2 + t ^ 2)
  have hr_t : t ≤ r := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg x))
  have hr_pos : 0 < r := lt_of_lt_of_le ht hr_t
  have hr_x : |x| ≤ r := (abs_le_sqrt_sq_add_sq t x).trans_eq (congrArg Real.sqrt (add_comm _ _))
  have hK := ((Real.besselK_three_halves (mul_pos hm hr_pos)).symm ▸ Real.besselK_mono_left
    (mul_pos hm hr_pos) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans (show _ ≤
      Real.sqrt (Real.pi / (2 * (m * t))) * Real.exp (-m * |x|) * (1 + 1 / (m * t)) by
    gcongr; nlinarith)
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul ((div_le_one
    hr_pos).mpr hr_t) hK (Real.besselK_pos 1 (mul_pos hm hr_pos)).le zero_le_one)
    (by positivity : 0 ≤ m * Real.exp (m * t) / Real.pi)).trans_eq (by ring))

/-- Every polynomial moment `x ^ k * baeumerPropagatorReal m x t` is integrable for `m > 0`. -/
theorem integrable_pow_mul_baeumerPropagatorReal {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * baeumerPropagatorReal m x t) := by
  obtain ⟨C, _, hC⟩ := exists_bound_baeumerPropagatorReal_le_exp hm ht
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * baeumerPropagatorReal m x t) := by
    simp_rw [fun x ↦ baeumerPropagatorReal_eq_closed_of_pos hm x ht,
      baeumerPropagatorClosed_of_ne_zero hm.ne']
    exact (continuous_pow k).mul ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).mul
      ((Real.contDiffOn_besselK_Ioi 1).continuousOn.comp_continuous (by fun_prop)
        fun _ ↦ mem_Ioi.mpr (by positivity)))
  refine ((integrable_exp_neg_mul_abs (half_pos hm)).const_mul (C * ((2 / m) ^ k *
    (k.factorial : ℝ)))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (baeumerPropagatorReal_pos hm.le x ht).le]
  have hfac : (m / 2 * |x|) ^ k * Real.exp (-(m / 2 * |x|)) ≤ k.factorial := by
    rw [Real.exp_neg, ← div_eq_mul_inv]; exact (div_le_iff₀ (Real.exp_pos _)).mpr
      ((div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) k))
  refine (mul_le_mul_of_nonneg_left (hC x) (pow_nonneg (abs_nonneg x) k)).trans ?_
  rw [show |x| ^ k * (C * Real.exp (-m * |x|)) = C * ((2 / m) ^ k * ((m / 2 * |x|) ^ k *
      Real.exp (-(m / 2 * |x|)))) * Real.exp (-(m / 2) * |x|) by
    rw [show |x| ^ k = (2 / m) ^ k * (m / 2 * |x|) ^ k by rw [← mul_pow,
      show 2 / m * (m / 2 * |x|) = |x| by field_simp [hm.ne']], show -m * |x| = -(m / 2 * |x|) +
      -(m / 2) * |x| by ring, Real.exp_add]; ring]; gcongr

/-- Spatial integrability of `baeumerPropagatorReal m · t` for all `m ≥ 0`, `t > 0`. -/
theorem integrable_baeumerPropagatorReal {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ baeumerPropagatorReal m x t) := by
  rcases eq_or_lt_of_le hm with rfl | h
  · exact (ProbabilityTheory.integrable_cauchyPDFReal 0 (γ := ⟨t, ht.le⟩)).congr
      (Eventually.of_forall fun x ↦ (baeumerPropagatorReal_zero_eq_cauchyPDFReal x ht).symm)
  · simpa only [pow_zero, one_mul] using integrable_pow_mul_baeumerPropagatorReal h ht 0

/-- Characteristic function of the Bäumer propagator via Fourier inversion (`m ≥ 0`,
`t > 0`). -/
theorem integral_cexp_neg_mul_baeumerPropagatorReal {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t)
    (p : ℝ) :
    ∫ x : ℝ, exp (-I * (p : ℂ) * (x : ℂ)) * (baeumerPropagatorReal m x t : ℂ) =
      exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ)) := by
  let g : ℝ → ℂ := fun q ↦ exp (-((Real.sqrt (m ^ 2 + q ^ 2) - m : ℝ) : ℂ) * (t : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hFg : (𝓕 g) = fun w : ℝ ↦
      (2 * (Real.pi : ℂ)) * (baeumerPropagatorReal m (-2 * Real.pi * w) t : ℂ) := by
    ext w; rw [Real.fourier_real_eq_integral_exp_smul,
      ← baeumerPropagator_eq_ofReal_baeumerPropagatorReal m (-2 * Real.pi * w) ht,
      baeumerPropagator_apply, ← mul_assoc,
      show (2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ))) = 1 by field_simp [hpi], one_mul]
    congr 1; ext q; rw [smul_eq_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hinv := congrArg (· p) ((by fun_prop : Continuous g).fourierInv_fourier_eq
    (by simpa [g] using integrable_baeumerFourierIntegrand m 0 ht) (by
      rw [hFg]; exact (Complex.ofRealCLM.integrable_comp ((integrable_baeumerPropagatorReal hm
        ht).comp_mul_left' (by positivity : (-2 * Real.pi) ≠ 0))).const_mul _))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hFg] at hinv
  let h : ℝ → ℂ := fun x ↦ exp (-I * (p : ℂ) * (x : ℂ)) * (baeumerPropagatorReal m x t : ℂ)
  rwa [show (∫ w : ℝ, exp (↑(-2 * Real.pi * w * -p) * I) • ((2 * (Real.pi : ℂ)) *
        (baeumerPropagatorReal m (-2 * Real.pi * w) t : ℂ))) =
      (2 * (Real.pi : ℂ)) * ∫ w : ℝ, h (-2 * Real.pi * w) by
      rw [← integral_const_mul]; congr 1; ext w; dsimp only [h]
      rw [smul_eq_mul, mul_left_comm]; congr 2; push_cast; ring,
    Measure.integral_comp_mul_left h (-2 * Real.pi), abs_inv, abs_mul, abs_neg, abs_two,
    abs_of_pos Real.pi_pos, real_smul, ← mul_assoc, show (2 * (Real.pi : ℂ)) *
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by push_cast; field_simp [hpi], one_mul] at hinv

/-- Probability normalization: `∫ x : ℝ, baeumerPropagatorReal m x t = 1` for `m ≥ 0`, `t > 0`. -/
theorem integral_baeumerPropagatorReal_eq_one {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, baeumerPropagatorReal m x t = 1 := by
  have hc := congrArg Complex.re (integral_cexp_neg_mul_baeumerPropagatorReal hm ht 0)
  simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq hm, sub_self, neg_zero, one_re] at hc
  simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, ofReal_re] using
    (Complex.reCLM.integral_comp_comm
      (Complex.ofRealCLM.integrable_comp (integrable_baeumerPropagatorReal hm ht))).trans hc

/-! ### Section 3: Outer Integral Representation, Wick Rotation, and Erratum `05:85` -/

private lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt r : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hr, ← Real.sqrt_eq_rpow]
private noncomputable def epsC (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
private lemma epsC_re_pos (n : ℕ) : 0 < (epsC n).re := by rw [epsC, ofReal_re]; positivity
private lemma tendsto_epsC : Tendsto epsC atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0)
  simpa only [Function.comp_def, ofReal_zero] using
    (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
private lemma Φ_re_eq {t x : ℝ} (w z : ℂ) :
    (-(t : ℂ) * w + I * (x : ℂ) * z).re = -t * w.re - x * z.im := by
  simp only [add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, mul_im]; ring

private lemma re_sqrtMassSqAddSq_ge_re (m : ℝ) {z : ℂ} (hz : 0 < z.re) :
    z.re ≤ (sqrtMassSqAddSq m z).re := by
  rw [sqrtMassSqAddSq_apply, one_div, cpow_inv_two_re]; set w : ℂ := (m : ℂ) ^ 2 + z ^ 2
  have hw_re : w.re = z.re ^ 2 - z.im ^ 2 + m ^ 2 := by
    simp only [w, add_re, sq, mul_re, ofReal_re, ofReal_im]; ring
  have hnorm_sq : ‖w‖ ^ 2 = (z.re ^ 2 + z.im ^ 2 - m ^ 2) ^ 2 + 4 * z.re ^ 2 * m ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hw_re, show w.im = 2 * z.re * z.im by
      simp only [w, add_im, sq, mul_im, ofReal_re, ofReal_im]; ring]; ring
  exact Real.le_sqrt_of_sq_le (by linarith [(abs_le_of_sq_le_sq'
    (hnorm_sq ▸ le_add_of_nonneg_right (by positivity)) (norm_nonneg w)).2])

private noncomputable def baeumerΦ (m x t : ℝ) (z : ℂ) : ℂ :=
  -(t : ℂ) * sqrtMassSqAddSq m z + I * (x : ℂ) * z

private lemma differentiableOn_baeumerΦ (m x t : ℝ) :
    DifferentiableOn ℂ (baeumerΦ m x t) {z : ℂ | 0 < z.re} := fun z (hz : 0 < z.re) ↦
  ((((((differentiableAt_pow 2).const_add ((m : ℂ) ^ 2)).cpow_const (by
    simpa only [add_comm] using
      Complex.sq_add_ofReal_sq_mem_slitPlane hz m)).congr_of_eventuallyEq
      (Eventually.of_forall (sqrtMassSqAddSq_apply m))).const_mul (-(t : ℂ))).add
    (differentiableAt_id.const_mul (I * (x : ℂ)))).differentiableWithinAt

private lemma tendsto_sqrtMassSqAddSq_of_pos (m : ℝ) {r : ℝ} (hr : 0 < r) (z₀ : ℂ)
    (hz₀ : (m : ℂ) ^ 2 + z₀ ^ 2 = (r : ℂ)) :
    Tendsto (fun n : ℕ ↦ sqrtMassSqAddSq m (epsC n + z₀)) atTop (𝓝 (Real.sqrt r : ℂ)) := by
  have hw := (tendsto_const_nhds (x := (m : ℂ) ^ 2)).add
    ((tendsto_epsC.add (tendsto_const_nhds (x := z₀))).pow 2); rw [zero_add, hz₀] at hw
  simpa only [Function.comp_def, ← sqrtMassSqAddSq_apply, ofReal_cpow_half hr.le] using
    (continuousAt_cpow_const (b := (1 / 2 : ℂ)) (Or.inl (by simp [hr]))).tendsto.comp hw

private lemma tendsto_sqrtMassSqAddSq_of_gt {m q : ℝ} (hqm : m < q) (hm : 0 ≤ m) :
    Tendsto (fun n : ℕ ↦ sqrtMassSqAddSq m (epsC n + I * (q : ℂ)))
      atTop (𝓝 (I * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ))) := by
  let w : ℕ → ℂ := fun n ↦ (m : ℂ) ^ 2 + (epsC n + I * (q : ℂ)) ^ 2
  have hw : Tendsto w atTop (𝓝 ((-(q ^ 2 - m ^ 2) : ℝ) : ℂ)) := by
    convert tendsto_const_nhds.add ((tendsto_epsC.add tendsto_const_nhds).pow 2) using 2
    rw [zero_add, mul_pow, I_sq]; push_cast; ring
  have hnorm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 (q ^ 2 - m ^ 2)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by nlinarith : 0 < q ^ 2 - m ^ 2)] using hw.norm
  have hre : Tendsto (fun n ↦ (w n).re) atTop (𝓝 (-(q ^ 2 - m ^ 2))) := by
    simpa only [Function.comp_def, ofReal_re] using (continuous_re.tendsto _).comp hw
  have hadd : Tendsto (fun n ↦ (‖w n‖ + (w n).re) / 2) atTop (𝓝 0) := by
    simpa only [add_neg_cancel, zero_div] using (hnorm.add hre).div_const 2
  have hre_lim : Tendsto (fun n ↦ ((w n) ^ (1 / 2 : ℂ)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ← one_div, ← cpow_inv_two_re] using
      (Real.continuous_sqrt.tendsto 0).comp hadd
  have him_lim :
      Tendsto (fun n ↦ ((w n) ^ (1 / 2 : ℂ)).im) atTop (𝓝 (Real.sqrt (q ^ 2 - m ^ 2))) :=
    (show Tendsto (fun n ↦ (‖w n‖ - (w n).re) / 2) atTop (𝓝 (q ^ 2 - m ^ 2)) from by
      convert (hnorm.sub hre).div_const 2 using 1; ring).sqrt.congr fun n ↦ by
        have hq : 0 < q := lt_of_le_of_lt hm hqm
        rw [one_div, cpow_inv_two_im_eq_sqrt (by
          simp only [w, epsC, add_im, sq, mul_im, mul_re, add_re, ofReal_re, ofReal_im, I_re,
            I_im, mul_zero, zero_mul, add_zero, sub_zero, one_mul]; positivity)]
  simpa only [Function.comp_def, ofReal_zero, zero_add, mul_comm _ I] using
    (((continuous_ofReal.tendsto 0).comp hre_lim).add
      (((continuous_ofReal.tendsto _).comp him_lim).mul (tendsto_const_nhds (x := I)))).congr
      fun n ↦ by dsimp only [Function.comp_def]; rw [sqrtMassSqAddSq_apply, re_add_im]

private lemma tendsto_cexp_baeumerΦ_of_tendsto {m x t : ℝ} {z₀ w₀ L : ℂ}
    (hw : Tendsto (fun n : ℕ ↦ sqrtMassSqAddSq m (epsC n + z₀)) atTop (𝓝 w₀))
    (hL : -(t : ℂ) * w₀ + I * (x : ℂ) * z₀ = L) :
    Tendsto (fun n : ℕ ↦ exp (baeumerΦ m x t (epsC n + z₀))) atTop (𝓝 (exp L)) := by
  subst hL; have hz_lim : Tendsto (fun n : ℕ ↦ epsC n + z₀) atTop (𝓝 z₀) := by
    simpa only [zero_add] using tendsto_epsC.add (tendsto_const_nhds (x := z₀))
  exact ((hw.const_mul (-(t : ℂ))).add (hz_lim.const_mul (I * (x : ℂ)))).cexp

private lemma tendsto_ray_cexp_pos (m : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ p in Ioi (0 : ℝ), exp (baeumerΦ m x t (epsC n + (p : ℂ))))
      atTop (𝓝 (∫ p in Ioi (0 : ℝ),
        exp (-(t : ℂ) * (Real.sqrt (m ^ 2 + p ^ 2) : ℂ) + I * (x : ℂ) * (p : ℂ)))) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦
    ((differentiableOn_baeumerΦ m x t).cexp.continuousOn.comp
      (continuous_const.add continuous_ofReal).continuousOn fun p hp ↦
        show 0 < (epsC n + (p : ℂ)).re by
          rw [add_re, ofReal_re]; exact add_pos (epsC_re_pos n) (mem_Ioi.mp hp)
      ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0)
    (fun n ↦ Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun p (hp : 0 < p) ↦ by
      have hzc : epsC n + (p : ℂ) = ((1 / ((n : ℝ) + 1) + p : ℝ) : ℂ) := by
        dsimp only [epsC]; push_cast; rfl
      have hz_re : 0 < (epsC n + (p : ℂ)).re := by rw [hzc, ofReal_re]; positivity
      have hre_ge := hzc ▸ re_sqrtMassSqAddSq_ge_re m hz_re
      rw [baeumerΦ, Complex.norm_exp, Φ_re_eq, hzc, ofReal_im, mul_zero, sub_zero, ofReal_re] at *
      exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun p (hp : 0 < p) ↦
      tendsto_cexp_baeumerΦ_of_tendsto (tendsto_sqrtMassSqAddSq_of_pos m
        (by positivity : 0 < m ^ 2 + p ^ 2) (p : ℂ) (by push_cast; ring)) rfl)

private lemma baeumer_sector_mem_and_decay (m : ℝ) {x t ε R θ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hε : 0 < ε) (hR : 0 ≤ R) (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    let z : ℂ := (ε : ℂ) + (R : ℂ) * exp (I * (θ : ℂ))
    0 < z.re ∧ (baeumerΦ m x t z).re ≤ 0 - min t x * R := by
  intro z
  have hz_re_eq : z.re = ε + R * Real.cos θ := by
    simp [z, mul_comm I (θ : ℂ), Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hz_im_eq : z.im = R * Real.sin θ := by
    simp [z, mul_comm I (θ : ℂ), Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (half_le_self Real.pi_pos.le))
  have hz_re : 0 < z.re := by rw [hz_re_eq]; nlinarith
  have htr := mul_le_mul_of_nonneg_left (hz_re_eq ▸ re_sqrtMassSqAddSq_ge_re m hz_re) ht.le
  have h1cs : 1 ≤ Real.cos θ + Real.sin θ := by
    nlinarith [Real.cos_sq_add_sin_sq θ, mul_nonneg hcos hsin]
  have hR_le := mul_le_mul_of_nonneg_right (by
    nlinarith [min_le_left t x, min_le_right t x, (lt_min ht hx).le] :
      min t x ≤ t * Real.cos θ + x * Real.sin θ) hR
  rw [baeumerΦ, Φ_re_eq, hz_im_eq]; exact ⟨hz_re, by linarith [mul_pos ht hε]⟩

/-- Repaired outer contour-integral representation (`05:85`, `eq:Baeumer_outer`):
`G_B(m, x, t) = +(exp(mt)/π) ∫_m^∞ sin(√(q^2 - m^2) t) exp(-qx) dq`. -/
theorem baeumerPropagatorReal_eq_outer {m : ℝ} (hm : 0 < m) {x t : ℝ} (hx : 0 < x)
    (ht : 0 < t) : baeumerPropagatorReal m x t = baeumerOuterIntegral m x t := by
  have hrot_re (n : ℕ) : (∫ p in Ioi (0 : ℝ), exp (baeumerΦ m x t (epsC n + (p : ℂ)))).re =
      (I * ∫ q in Ioi (0 : ℝ), exp (baeumerΦ m x t (epsC n + I * (q : ℂ)))).re :=
    congrArg Complex.re (Complex.firstQuadrant_cexp_integral_eq_of_re_le
      (isOpen_lt continuous_const continuous_re) (differentiableOn_baeumerΦ m x t)
      (fun _ hr _ hθ ↦ (baeumer_sector_mem_and_decay m hx ht (epsC_re_pos n) hr hθ).1)
      (lt_min ht hx) fun _ hR _ hθ ↦
        (baeumer_sector_mem_and_decay m hx ht (epsC_re_pos n) hR hθ).2)
  have hlhs_re : Tendsto (fun n : ℕ ↦ (∫ p in Ioi (0 : ℝ),
      exp (baeumerΦ m x t (epsC n + (p : ℂ)))).re) atTop (𝓝 (∫ p in Ioi (0 : ℝ),
        Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x))) := by
    have h1 := continuous_re.continuousAt.tendsto.comp (tendsto_ray_cexp_pos m ht x)
    dsimp only [Function.comp_def] at h1; convert h1 using 2
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (((integrableOn_baeumerFourierIntegrand_Ioi m x ht).const_mul
        (Real.exp (-m * t) : ℂ)).congr (Eventually.of_forall fun p ↦ by
          dsimp only; rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring))]
    exact setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [Complex.reCLM_apply, Complex.exp_re]; simp [mul_comm _ t, mul_comm x p]
  have hx_dom : IntegrableOn (fun q : ℝ ↦ Real.exp (-x * q)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
  let F_lim : ℝ → ℂ := fun q ↦ if q ≤ m then
      exp (-(t : ℂ) * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) - (q : ℂ) * (x : ℂ))
    else exp (-I * (t : ℂ) * (Real.sqrt (q ^ 2 - m ^ 2) : ℂ) - (q : ℂ) * (x : ℂ))
  have hz_re (n : ℕ) (q : ℝ) : 0 < (epsC n + I * (q : ℂ)).re := by
    rw [add_re, I_mul_re, ofReal_im, neg_zero, add_zero]; exact epsC_re_pos n
  have hq_im (n : ℕ) (q : ℝ) : (epsC n + I * (q : ℂ)).im = q := by simp [epsC]
  have h_cmplx : Tendsto (fun n : ℕ ↦ I * ∫ q in Ioi (0 : ℝ),
      exp (baeumerΦ m x t (epsC n + I * (q : ℂ)))) atTop (𝓝 (I * ∫ q in Ioi (0 : ℝ), F_lim q)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence _ (fun n ↦
      ((differentiableOn_baeumerΦ m x t).cexp.continuousOn.comp
        (continuous_const.add (continuous_const.mul continuous_ofReal)).continuousOn fun q _ ↦
          hz_re n q).aestronglyMeasurable measurableSet_Ioi) hx_dom
      (fun n ↦ Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun q _ ↦ by
        rw [Complex.norm_exp, baeumerΦ, Φ_re_eq, hq_im]
        exact Real.exp_le_exp.mpr
          (by nlinarith [re_sqrtMassSqAddSq_ge_re m (hz_re n q), hz_re n q]))
      (by
        filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by
          rw [show {q : ℝ | ¬q ≠ m} = {m} by ext; simp, measure_singleton])),
          ae_restrict_mem measurableSet_Ioi] with q (hqm : q ≠ m) (hq0 : 0 < q)
        dsimp only [F_lim]; rcases lt_or_gt_of_ne hqm with hlt | hgt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
          exact tendsto_cexp_baeumerΦ_of_tendsto (tendsto_sqrtMassSqAddSq_of_pos m (by nlinarith :
            0 < m ^ 2 - q ^ 2) (I * (q : ℂ)) (by rw [mul_pow, I_sq]; push_cast; ring))
            (by linear_combination (x : ℂ) * (q : ℂ) * I_sq)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
          exact tendsto_cexp_baeumerΦ_of_tendsto (tendsto_sqrtMassSqAddSq_of_gt hgt hm.le)
            (by linear_combination (x : ℂ) * (q : ℂ) * I_sq)))
  have h_int_pw : IntegrableOn (fun q : ℝ ↦ I * F_lim q) (Ioi 0) :=
    (hx_dom.mono' (Measurable.aestronglyMeasurable (Measurable.ite measurableSet_Iic (by fun_prop)
      (by fun_prop))) (Eventually.of_forall fun q ↦ by
        split_ifs <;> simp [Complex.norm_exp, mul_comm q x, Real.sqrt_nonneg, ht.le, mul_nonneg]
      )).const_mul I
  have hre_val : (I * ∫ q in Ioi (0 : ℝ), F_lim q).re =
      ∫ q in Ioi m, Real.sin (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) := by
    rw [← integral_const_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_int_pw,
      show (fun q : ℝ ↦ Complex.reCLM (I * F_lim q)) = Set.indicator (Ioi m) (fun q : ℝ ↦
        Real.sin (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x)) by
      ext q; rw [Complex.reCLM_apply]; dsimp only [F_lim]; split_ifs with hle <;>
        simp [Set.indicator_apply, hle, mul_re, Complex.exp_im, Real.sin_neg, mul_comm],
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hm.le)]
  rw [baeumerPropagatorReal_apply, baeumerOuterIntegral_apply, tendsto_nhds_unique
    (hlhs_re.congr hrot_re) (hre_val ▸ continuous_re.continuousAt.tendsto.comp h_cmplx)]

/-- **Refuted source claim (`05:85`, `eq:Baeumer_outer`)**: `-baeumerOuterIntegral m x t < 0 <
G_B`. -/
theorem erratum_baeumerOuter_sign {m : ℝ} (hm : 0 < m) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    -baeumerOuterIntegral m x t < 0 ∧ -baeumerOuterIntegral m x t ≠ baeumerPropagatorReal m x t :=
  let hp : 0 < baeumerOuterIntegral m x t :=
    (baeumerPropagatorReal_eq_outer hm hx ht).symm ▸ baeumerPropagatorReal_pos hm.le x ht
  ⟨neg_lt_zero.mpr hp, ((neg_lt_zero.mpr hp).trans (baeumerPropagatorReal_pos hm.le x ht)).ne⟩

/-- Wick rotation (`05:88`): `t ↦ I * t` gives `salpeterOuterIntegral`. -/
theorem wick_salpeterOuterIntegral_eq_baeumerOuter (m x t : ℝ) :
    (exp ((m : ℂ) * (I * (t : ℂ))) / (Real.pi : ℂ)) *
        ∫ q in Ioi m, Complex.sin ((Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (I * (t : ℂ))) *
          exp (-(q : ℂ) * (x : ℂ)) =
      salpeterOuterIntegral m x t := by
  rw [salpeterOuterIntegral_apply, show (fun q : ℝ ↦ Complex.sin ((Real.sqrt (q ^ 2 - m ^ 2) :
      ℂ) * (I * (t : ℂ))) * exp (-(q : ℂ) * (x : ℂ))) = fun q : ℝ ↦
        I * ((Real.sinh (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) : ℝ) : ℂ) by
    ext q; rw [show (Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (I * (t : ℂ)) =
      ((Real.sqrt (q ^ 2 - m ^ 2) * t : ℝ) : ℂ) * I by push_cast; ring, Complex.sin_mul_I,
      ← Complex.ofReal_sinh, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp]; push_cast; ring,
    integral_const_mul, ← mul_assoc]; congr 1; ring

/-! ### Section 4: Large-`x` Exponential Tail and Erratum `05:108` -/

private lemma rpow_three_halves {r : ℝ} (hr : 0 < r) : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma baeumerPropagatorClosed_factor {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let r : ℝ := Real.sqrt (x ^ 2 + t ^ 2)
    baeumerPropagatorClosed m x t =
      (Real.sqrt (2 * (m * r) / Real.pi) * Real.exp (m * r) * Real.besselK 1 (m * r)) *
        (t * Real.sqrt m / Real.sqrt (2 * Real.pi) * r ^ (-3 / 2 : ℝ) *
          Real.exp (m * (t - r))) := by
  intro r; have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hpre : Real.sqrt (2 * (m * r) / Real.pi) * (t * Real.sqrt m / Real.sqrt (2 * Real.pi) *
      r ^ (-3 / 2 : ℝ)) = m * t / (Real.pi * r) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hr.le, rpow_three_halves hr]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      simp only [mul_pow, div_pow, inv_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hm.le,
        Real.sq_sqrt (by positivity), Real.sq_sqrt hr.le]
      field_simp [hm.ne', hr.ne', Real.pi_ne_zero])
  rw [baeumerPropagatorClosed_of_ne_zero hm.ne', show Real.exp (m * t) = Real.exp (m * r +
    m * (t - r)) by congr 1; ring, Real.exp_add, mul_div_right_comm, ← hpre]; ring

/-- Large-`x` asymptotic tail (`05:108` repaired, `eq:Baeumer_tails`):
`G_B(m, x, t) ~ (t √m / √(2π)) x^{-3/2} exp (m (t - x))` as `x → +∞`. -/
theorem tendsto_baeumerPropagatorReal_tail {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ baeumerPropagatorReal m x t /
      (t * Real.sqrt m / Real.sqrt (2 * Real.pi) * x ^ (-3 / 2 : ℝ) * Real.exp (m * (t - x))))
      atTop (𝓝 1) := by
  have hK := tendsto_sqrt_mul_exp_mul_besselK_one.comp (Tendsto.const_mul_atTop hm
    (tendsto_atTop_mono (fun x ↦ (abs_le_sqrt_sq_add_sq t x).trans_eq (congrArg Real.sqrt
      (add_comm _ _))) tendsto_abs_atTop_atTop))
  have hrat1 : Tendsto (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + t ^ 2)) atTop (𝓝 1) := by
    simpa only [add_zero, inv_one, Real.sqrt_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := t ^ 2)).div_atTop
        (tendsto_pow_atTop two_ne_zero))).inv₀ (by norm_num)).sqrt.congr'
        ((eventually_gt_atTop 0).mono fun x (hx : 0 < x) ↦ (sq_eq_sq₀ (by positivity)
          (by positivity)).mp <| by rw [Real.sq_sqrt (by positivity), div_pow,
            Real.sq_sqrt (by positivity)]; field_simp [hx.ne'])
  have hdiff : Tendsto (fun x : ℝ ↦ Real.sqrt (x ^ 2 + t ^ 2) - x) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := t ^ 2)).div_atTop (tendsto_atTop_mono (fun x ↦
      le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id)).congr'
      ((eventually_gt_atTop 0).mono fun x _ ↦ eq_comm.mp ((eq_div_iff (by positivity :
        Real.sqrt (x ^ 2 + t ^ 2) + x ≠ 0)).mpr (by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + t ^ 2)])))
  have hrat : Tendsto (fun x : ℝ ↦ (x / Real.sqrt (x ^ 2 + t ^ 2)) ^ (3 / 2 : ℝ))
      atTop (𝓝 1) := Real.one_rpow (3 / 2 : ℝ) ▸ hrat1.rpow_const (Or.inl one_ne_zero)
  have hexp : Tendsto (fun x ↦ Real.exp (-m * (Real.sqrt (x ^ 2 + t ^ 2) - x))) atTop (𝓝 1) :=
    Real.exp_zero ▸ (Real.continuous_exp.tendsto 0).comp (mul_zero (-m) ▸ hdiff.const_mul (-m))
  simpa only [mul_one] using ((hK.mul hrat).mul hexp).congr'
    ((eventually_gt_atTop 0).mono fun x (hx : 0 < x) ↦ by
      rw [Function.comp_apply, baeumerPropagatorReal_eq_closed_of_pos hm x ht,
        baeumerPropagatorClosed_factor hm x ht]
      set r : ℝ := Real.sqrt (x ^ 2 + t ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_neg hx.le,
        Real.div_rpow hx.le hr.le, show Real.exp (m * (t - r)) = Real.exp (m * (t - x)) *
          Real.exp (-m * (r - x)) by rw [← Real.exp_add]; congr 1; ring]
      field_simp [(by positivity : t * Real.sqrt m / Real.sqrt (2 * Real.pi) ≠ 0),
        (Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hr _).ne', (Real.exp_pos _).ne'])

/-- **Refuted source claim (`05:108`, `eq:Baeumer_tails`)**: `-exp (m * (t - x)) / π < 0 < G_B` and
ratio `G_B / (±exp(m(t-x))/π) → 0`. -/
theorem erratum_baeumerTail_ne_and_ratio_zero {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (∀ x : ℝ, -Real.exp (m * (t - x)) / Real.pi < 0 ∧
        -Real.exp (m * (t - x)) / Real.pi ≠ baeumerPropagatorReal m x t) ∧
      Tendsto (fun x : ℝ ↦
        baeumerPropagatorReal m x t / (-Real.exp (m * (t - x)) / Real.pi)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦
        baeumerPropagatorReal m x t / (Real.exp (m * (t - x)) / Real.pi)) atTop (𝓝 0) := by
  have h_pos : Tendsto (fun x : ℝ ↦ baeumerPropagatorReal m x t /
      (Real.exp (m * (t - x)) / Real.pi)) atTop (𝓝 0) := by
    simpa only [one_mul, show -(3 / 2 : ℝ) = -3 / 2 by ring, mul_zero] using
      ((tendsto_baeumerPropagatorReal_tail hm ht).mul ((tendsto_rpow_neg_atTop
        (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (Real.pi * (t * Real.sqrt m /
        Real.sqrt (2 * Real.pi))))).congr' ((eventually_gt_atTop 0).mono fun x (hx : 0 < x) ↦ by
          field_simp [(by positivity : t * Real.sqrt m / Real.sqrt (2 * Real.pi) ≠ 0),
            (Real.rpow_pos_of_pos hx _).ne', (Real.exp_pos (m * (t - x))).ne', Real.pi_ne_zero])
  exact ⟨fun x ↦ let hneg : -Real.exp (m * (t - x)) / Real.pi < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) Real.pi_pos
    ⟨hneg, (hneg.trans (baeumerPropagatorReal_pos hm.le x ht)).ne⟩,
    by simpa only [neg_zero, div_neg, neg_div] using h_pos.neg, h_pos⟩

/-! ### Section 5: Classical Diffusion Limit, Crossovers, Peak Evolution, and Second Moment -/

/-- Classical Gaussian propagator (`05:28-33`, `eq:propagator_G_RDE`,
`eq:propagator_diffusion_gauss`). -/
theorem classical_gaussian_propagator_eq {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ p : ℝ, exp (-((p : ℂ) ^ 2 / (2 * (m : ℂ))) * (t : ℂ) + I * (p : ℂ) * (x : ℂ)) =
      (ProbabilityTheory.gaussianPDFReal 0 (⟨t / m, (div_pos ht hm).le⟩ : ℝ≥0) x : ℂ) := by
  let v : ℝ≥0 := ⟨t / m, (div_pos ht hm).le⟩
  change _ = (ProbabilityTheory.gaussianPDFReal 0 v x : ℂ)
  rw [show (fun p : ℝ ↦ exp (-((p : ℂ) ^ 2 / (2 * (m : ℂ))) * (t : ℂ) + I * (p : ℂ) * (x : ℂ)))
      = fun p : ℝ ↦ exp (I * (x : ℂ) * (p : ℂ)) * exp (-((t / (2 * m) : ℝ) : ℂ) * (p : ℂ) ^ 2)
      by ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring,
    fourierIntegral_gaussian (by rw [ofReal_re]; positivity) (x : ℂ),
    ProbabilityTheory.gaussianPDFReal_def, ← ofReal_div, ofReal_cpow_half (by positivity),
    show exp (-(x : ℂ) ^ 2 / (4 * ((t / (2 * m) : ℝ) : ℂ))) =
      (Real.exp (-x ^ 2 / (2 * (t / m))) : ℂ) by
      rw [ofReal_exp]; congr 1; push_cast; field_simp [hm.ne', ht.ne']; ring]
  dsimp only; rw [sub_zero, show (v : ℝ) = t / m from rfl, ← mul_assoc]; norm_cast; congr 1
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
    rw [mul_pow, div_pow, one_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [hm.ne', ht.ne', Real.pi_ne_zero])

/-- Repaired diffusion Green function (`05:37-40`) with `D = 1 / (2 * m)`. -/
theorem repaired_diffusion_green_eq {m : ℝ} (hm : 0 < m) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt (4 * Real.pi * (1 / (2 * m)) * t) *
        Real.exp (-x ^ 2 / (4 * (1 / (2 * m)) * t)) =
      ProbabilityTheory.gaussianPDFReal 0 (⟨t / m, (div_pos ht hm).le⟩ : ℝ≥0) x := by
  let v : ℝ≥0 := ⟨t / m, (div_pos ht hm).le⟩; change _ = ProbabilityTheory.gaussianPDFReal 0 v x
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  rw [sub_zero, one_div, show (v : ℝ) = t / m from rfl]; congr 2 <;> (field_simp [hm.ne']; ring)

/-- **Refuted source claim (`05:39`)**: `1 / √(π D t) * exp (-x^2 / (D t))` omits both factors
of `4`
and equals twice the true Gaussian peak at `x = 0` for all `m > 0, t > 0`. -/
theorem erratum_diffusion_missing_four {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt (Real.pi * (1 / (2 * m)) * t) *
        Real.exp (-(0 : ℝ) ^ 2 / ((1 / (2 * m)) * t)) =
      2 * ProbabilityTheory.gaussianPDFReal 0 (⟨t / m, (div_pos ht hm).le⟩ : ℝ≥0) 0 ∧
      1 / Real.sqrt (Real.pi * (1 / (2 * m)) * t) *
        Real.exp (-(0 : ℝ) ^ 2 / ((1 / (2 * m)) * t)) ≠
      ProbabilityTheory.gaussianPDFReal 0 (⟨t / m, (div_pos ht hm).le⟩ : ℝ≥0) 0 := by
  let v : ℝ≥0 := ⟨t / m, (div_pos ht hm).le⟩
  suffices h_eq : 1 / Real.sqrt (Real.pi * (1 / (2 * m)) * t) *
      Real.exp (-(0 : ℝ) ^ 2 / ((1 / (2 * m)) * t)) =
      2 * ProbabilityTheory.gaussianPDFReal 0 v 0 from
    ⟨h_eq, by linarith [show 0 < ProbabilityTheory.gaussianPDFReal 0 v 0 from
      repaired_diffusion_green_eq hm 0 ht ▸ by positivity]⟩
  rw [← repaired_diffusion_green_eq hm 0 ht,
    show 4 * Real.pi * (1 / (2 * m)) * t = 2 ^ 2 * (Real.pi * (1 / (2 * m)) * t) by ring,
    Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]; ring

/-- Small-time Cauchy crossover (`05:144`): `t * G_B(m, t*u, t) → 1/(π(1+u^2))` as `t → 0⁺`. -/
theorem tendsto_baeumerPropagator_small_time_cauchy {m : ℝ} (hm : 0 < m) (u : ℝ) :
    Tendsto (fun t : ℝ ↦ t * baeumerPropagatorClosed m (t * u) t)
      (𝓝[>] 0) (𝓝 (1 / (Real.pi * (1 + u ^ 2)))) := by
  have hK : Tendsto (fun y : ℝ ↦ y ^ (1 : ℝ) * Real.besselK 1 y) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, Real.Gamma_one, one_mul] using
      Real.tendsto_rpow_mul_besselK_nhdsGT_zero zero_lt_one
  let r₀ : ℝ := Real.sqrt (u ^ 2 + 1); have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (m * t) / (Real.pi * (1 + u ^ 2))) (𝓝[>] 0)
      (𝓝 (1 / (Real.pi * (1 + u ^ 2)))) := by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (m * t) / (Real.pi * (1 + u ^ 2))).tendsto 0).mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun t : ℝ ↦ m * t * r₀) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using
      (((continuous_const_mul m).mul_const r₀).tendsto 0).mono_left nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ mul_pos (mul_pos hm ht) hr₀)
  refine (hexp.mul (hK.comp harg)).congr'
    (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_) |>.trans (by rw [mul_one])
  rw [baeumerPropagatorClosed_of_ne_zero hm.ne', show Real.sqrt ((t * u) ^ 2 + t ^ 2) = t * r₀ by
      rw [show (t * u) ^ 2 + t ^ 2 = t ^ 2 * (u ^ 2 + 1) by ring, Real.sqrt_mul (sq_nonneg t),
        Real.sqrt_sq ht.le], Function.comp_apply, Real.rpow_one,
    show 1 + u ^ 2 = r₀ ^ 2 by rw [add_comm 1 (u ^ 2), Real.sq_sqrt (by positivity)], mul_assoc]
  field_simp [ht.ne', hr₀.ne', Real.pi_ne_zero]

/-- Large-time Gaussian crossover (`05:144`):
`√(t/m) * G_B(m, √(t/m)*y, t) → gaussianPDFReal 0 1 y` as `t → +∞`. -/
theorem tendsto_baeumerPropagator_large_time_gaussian {m : ℝ} (hm : 0 < m) (y : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sqrt (t / m) * baeumerPropagatorClosed m (Real.sqrt (t / m) * y) t)
      atTop (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 y)) := by
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (1 + y ^ 2 / (m * t))
  have hs_lim : Tendsto s atTop (𝓝 1) := by simpa only [Function.comp_def, Real.sqrt_one, id_eq,
    add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds
      (x := y ^ 2)).div_atTop (tendsto_id.const_mul_atTop hm))).sqrt
  have htot := ((tendsto_sqrt_mul_exp_mul_besselK_one.comp ((tendsto_id.const_mul_atTop
    hm).atTop_mul_pos zero_lt_one hs_lim)).mul (by
    simpa only [mul_one, Real.one_rpow] using (tendsto_const_nhds.mul (hs_lim.rpow_const
      (p := (3 / 2 : ℝ)) (Or.inl one_ne_zero))).inv₀ (by positivity :
        Real.sqrt (2 * Real.pi) * (1 : ℝ) ^ (3 / 2 : ℝ) ≠ 0))).mul
    ((Real.continuous_exp.tendsto _).comp (by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using (tendsto_const_nhds
        (x := -y ^ 2)).div (hs_lim.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)))
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  simp only [id_eq, one_mul, sub_zero, NNReal.coe_one, mul_one, mul_div_assoc] at htot ⊢
  refine htot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t (ht : 0 < t) ↦ ?_)
  dsimp only; rw [Function.comp_apply, Function.comp_apply, Pi.div_apply,
    baeumerPropagatorClosed_factor hm _ ht]
  have hs_pos : 0 < s t := Real.sqrt_pos.mpr (by positivity)
  have hr_eq : Real.sqrt ((Real.sqrt (t / m) * y) ^ 2 + t ^ 2) = t * s t := by
    rw [mul_pow, Real.sq_sqrt (div_pos ht hm).le, show t / m * y ^ 2 + t ^ 2 = t ^ 2 *
      (1 + y ^ 2 / (m * t)) by field_simp [hm.ne', ht.ne']; ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hdiff : m * (t - t * s t) = -y ^ 2 / (s t + 1) := (eq_div_iff (by positivity)).mpr (by
    rw [show m * (t - t * s t) * (s t + 1) = -m * t * ((s t) ^ 2 - 1) by ring,
      Real.sq_sqrt (by positivity)]; field_simp [hm.ne', ht.ne']; ring)
  rw [hr_eq, ← mul_assoc m t (s t), hdiff, neg_div, Real.mul_rpow ht.le hs_pos.le,
    show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg ht.le, Real.rpow_neg hs_pos.le,
    rpow_three_halves ht, Real.sqrt_div ht.le]
  field_simp [(Real.sqrt_pos.mpr hm).ne', (Real.sqrt_pos.mpr ht).ne', ht.ne', hs_pos.ne']

/-- Small-time peak scaling (`05:146-147`, `α = 1`): `t * G_B(m, 0, t) → 1 / π` as `t → 0⁺`. -/
theorem tendsto_baeumerPropagator_peak_small_time {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t : ℝ ↦ t * baeumerPropagatorClosed m 0 t) (𝓝[>] 0) (𝓝 (1 / Real.pi)) := by
  simpa using tendsto_baeumerPropagator_small_time_cauchy hm 0

/-- Large-time peak scaling (`05:146-147` repaired, `α = 1/2`):
`√t * G_B(m, 0, t) → √(m / (2π))` as `t → +∞`. -/
theorem tendsto_baeumerPropagator_peak_large_time {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * baeumerPropagatorClosed m 0 t)
      atTop (𝓝 (Real.sqrt (m / (2 * Real.pi)))) := by
  have h0 := (tendsto_baeumerPropagator_large_time_gaussian hm 0).const_mul (Real.sqrt m)
  rw [ProbabilityTheory.gaussianPDFReal_def] at h0; dsimp only at h0
  simp only [sub_zero, NNReal.coe_one, mul_one, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero, ← div_eq_mul_inv, ← Real.sqrt_div hm.le] at h0
  exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t (ht : 0 < t) ↦ by
    rw [mul_zero, ← mul_assoc, Real.sqrt_div ht.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm).ne'])

/-- **Refuted source claim (`05:146`)**: `α = 1/2` (not `α = 2`): `t^2 * G_B(m, 0, t) → +∞`. -/
theorem erratum_peak_exponent_two_ne_normal {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ) * baeumerPropagatorClosed m 0 t) atTop atTop ∧
      ∀ c : ℝ,
        ¬ Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ) * baeumerPropagatorClosed m 0 t) atTop (𝓝 c) := by
  have htop : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ) * baeumerPropagatorClosed m 0 t) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).atTop_mul_pos (Real.sqrt_pos.mpr
      (by positivity : 0 < m / (2 * Real.pi))) (tendsto_baeumerPropagator_peak_large_time hm)
    ).congr' ((eventually_gt_atTop 0).mono fun t (ht : 0 < t) ↦ by
      rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht]; norm_num)
  exact ⟨htop, fun c hc ↦ let ⟨_, h1, h2⟩ := ((htop.eventually (eventually_ge_atTop (c + 1))).and
    (hc.eventually (Iio_mem_nhds (by linarith : c < c + 1)))).exists; by linarith⟩

/-- Real cosine transform identity:
`∫ x : ℝ, cos (p * x) * G_B(m, x, t) = exp (-(√(m^2 + p^2) - m) * t)`. -/
theorem integral_cos_mul_baeumerPropagatorReal {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t)
    (p : ℝ) :
    ∫ x : ℝ, Real.cos (p * x) * baeumerPropagatorReal m x t =
      Real.exp (-(Real.sqrt (m ^ 2 + p ^ 2) - m) * t) := by
  have hG_int := integrable_baeumerPropagatorReal hm ht
  have hint_int : Integrable (fun x : ℝ ↦ exp (-I * (p : ℂ) * (x : ℂ)) *
      (baeumerPropagatorReal m x t : ℂ)) := hG_int.norm.mono' ((Continuous.aestronglyMeasurable
    (by fun_prop)).mul (Complex.ofRealCLM.integrable_comp hG_int).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, show -I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
  have hre := congrArg Complex.re (integral_cexp_neg_mul_baeumerPropagatorReal hm ht p)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_int, ← ofReal_neg,
    ← ofReal_mul, ← ofReal_exp, ofReal_re] at hre
  exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [Complex.reCLM_apply, show -I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * I by
      push_cast; ring, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, exp_ofReal_mul_I_re,
      Real.cos_neg])).trans hre

private lemma hasDerivAt_integral_mul_univ {G : ℝ → ℝ} (hG : Integrable G) (hG_nn : ∀ x, 0 ≤ G x)
    {f f' : ℝ → ℝ → ℝ} {B : ℝ → ℝ} (hB : Integrable (fun x ↦ B x * G x)) (p : ℝ)
    (hf_c : ∀ q, Continuous (f q)) (hf'_c : Continuous (f' p))
    (hf_p : Integrable (fun x ↦ f p x * G x)) (hf'_b : ∀ x q, |f' q x| ≤ B x)
    (hd : ∀ x q, HasDerivAt (fun s ↦ f s x) (f' q x) q) :
    HasDerivAt (fun q ↦ ∫ x : ℝ, f q x * G x) (∫ x : ℝ, f' p x * G x) p :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall fun q ↦ (hf_c q).aestronglyMeasurable.mul hG.aestronglyMeasurable)
    hf_p (hf'_c.aestronglyMeasurable.mul hG.aestronglyMeasurable)
    (Eventually.of_forall fun x q _ ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hG_nn x)]
      exact mul_le_mul_of_nonneg_right (hf'_b x q) (hG_nn x))
    hB (Eventually.of_forall fun x q _ ↦ (hd x q).mul_const (G x))).2

/-- Exact second moment (`05:147`, `fig:Baeumer_Diffusion`):
`∫ x : ℝ, x^2 * baeumerPropagatorReal m x t = t / m` for all `m > 0`, `t > 0`. -/
theorem integral_sq_mul_baeumerPropagatorReal_eq {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, x ^ 2 * baeumerPropagatorReal m x t = t / m := by
  let G : ℝ → ℝ := fun x ↦ baeumerPropagatorReal m x t
  let f₁ : ℝ → ℝ → ℝ := fun p x ↦ -x * Real.sin (p * x)
  have hG_nn : ∀ x : ℝ, 0 ≤ G x := fun x ↦ (baeumerPropagatorReal_pos hm.le x ht).le
  have hInt0 : Integrable G := integrable_baeumerPropagatorReal hm.le ht
  have hInt1 : Integrable (fun x : ℝ ↦ |x| * G x) := (integrable_pow_mul_baeumerPropagatorReal
    hm ht 1).norm.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [pow_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn x)])
  have hlin (q x : ℝ) : HasDerivAt (fun s : ℝ ↦ s * x) x q := by
    simpa using (hasDerivAt_id q).mul_const x
  have hd1 (p : ℝ) : HasDerivAt (fun q : ℝ ↦ ∫ x : ℝ, Real.cos (q * x) * G x)
      (∫ x : ℝ, f₁ p x * G x) p := hasDerivAt_integral_mul_univ hInt0 hG_nn hInt1 p
    (fun _ ↦ by fun_prop) (by fun_prop) (hInt0.mono' ((Continuous.aestronglyMeasurable
      (by fun_prop)).mul hInt0.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        simp only [norm_mul, Real.norm_of_nonneg (hG_nn x)]
        exact mul_le_of_le_one_left (hG_nn x) (Real.abs_cos_le_one _)))
    (fun x q ↦ by
      dsimp only [f₁]; rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _))
    fun x q ↦ (hlin q x).cos.congr_deriv (by dsimp only [f₁]; ring)
  have hd2 : HasDerivAt (fun q : ℝ ↦ ∫ x : ℝ, f₁ q x * G x)
      (∫ x : ℝ, (-x ^ 2 * Real.cos (0 * x)) * G x) 0 := hasDerivAt_integral_mul_univ
    (f' := fun p x ↦ -x ^ 2 * Real.cos (p * x)) hInt0 hG_nn
    (integrable_pow_mul_baeumerPropagatorReal hm ht 2) 0 (fun _ ↦ by fun_prop) (by fun_prop)
    (by simp only [f₁, zero_mul, Real.sin_zero, mul_zero]; exact integrable_zero ℝ ℝ volume)
    (fun x q ↦ by
      rw [abs_mul, abs_neg, abs_sq]
      exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_cos_le_one _))
    fun x q ↦ ((hlin q x).sin.const_mul (-x)).congr_deriv (by ring)
  let g : ℝ → ℝ := fun q ↦ Real.exp (-(Real.sqrt (m ^ 2 + q ^ 2) - m) * t)
  have hsq_in (q : ℝ) : HasDerivAt (fun s : ℝ ↦ m ^ 2 + s ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).const_add (m ^ 2)
  have hdg (q : ℝ) : HasDerivAt g (-(t * q / Real.sqrt (m ^ 2 + q ^ 2)) * g q) q :=
    let hexp_arg : HasDerivAt (fun s : ℝ ↦ -(Real.sqrt (m ^ 2 + s ^ 2) - m) * t)
        (-(t * q / Real.sqrt (m ^ 2 + q ^ 2))) q := (((HasDerivAt.sqrt (hsq_in q)
      (by positivity)).sub_const m).neg.mul_const t).congr_deriv (by
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + q ^ 2)).ne'])
    hexp_arg.exp.congr_deriv (by ring)
  have hF₁_eq : (fun q : ℝ ↦ ∫ x : ℝ, f₁ q x * G x) =
      fun q : ℝ ↦ -(t * q / Real.sqrt (m ^ 2 + q ^ 2)) * g q := funext fun q ↦
    ((hd1 q).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (integral_cos_mul_baeumerPropagatorReal hm.le ht s).symm)).unique (hdg q)
  have hdg_zero :
      HasDerivAt (fun q : ℝ ↦ -(t * q / Real.sqrt (m ^ 2 + q ^ 2)) * g q) (-(t / m)) 0 := by
    have hsq0 : HasDerivAt (fun s : ℝ ↦ Real.sqrt (m ^ 2 + s ^ 2)) 0 0 := by
      simpa using HasDerivAt.sqrt (hsq_in 0) (by positivity)
    have hquot : HasDerivAt (fun s : ℝ ↦ -(t * s / Real.sqrt (m ^ 2 + s ^ 2))) (-(t / m)) 0 :=
      ((((hasDerivAt_id 0).const_mul t).div hsq0 (by simp [hm.le, hm.ne'])).neg).congr_deriv
        (by simp [hm.le]; field_simp [hm.ne'])
    exact (hquot.mul (hdg 0)).congr_deriv (by simp [g, hm.le])
  have hF₂_eq := (hd2.congr_of_eventuallyEq
    (Eventually.of_forall (congrFun hF₁_eq.symm))).unique hdg_zero
  simp only [zero_mul, Real.cos_zero, mul_one, neg_mul, integral_neg] at hF₂_eq; linarith

end Papers.arxiv_2407_00096

end
