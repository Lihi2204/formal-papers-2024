module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2406_19359.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Integral Representations, Hypergeometric Kernel Recurrences, and Special Algebraic Kernels

This module formalizes Section 2 (`\label{intr}`–`\label{smnnn}`, Eqs. (6)–(9)), Section 3
(`\label{intr0}`, Eq. (11)), and the special hypergeometric kernel evaluations of Section 5
(`\label{intr1}`–`\label{intr3}`, Eqs. (64)–(66)) of Federico Zullo, *Lommel functions, Padé
approximants and hypergeometric functions* (`arXiv:2406.19359v1`).

## Main declarations

- `Papers.arxiv_2406_19359.lommelA_neg_right`, `lommelA_pos`, `lommelA_add_one_mul_lommelA`,
  `lommelA_add_two_mul_add_one`: properties and two-step product identity for $a_{\mu,\nu}$
  (Section 2, Eq. (8)).
- `Papers.arxiv_2406_19359.ordinaryHypergeometric_half_pos`,
  `ordinaryHypergeometric_half_add_two`, `ordinaryHypergeometric_eval_half`,
  `ordinaryHypergeometric_eval_half_ne_zero`, `lommelKernel_norm_ratio`: positivity, two-step
  telescoping recurrence, and Bailey's half-argument evaluation for ${}_2F_1$.
- `Papers.arxiv_2406_19359.hasDerivAt_lommelKernel`, `deriv_lommelKernel_add_lommelA`,
  `lommelKernel_zero`, `lommelKernel_one`, `lommelKernel_nonneg`, `lommelKernel_antitoneOn`,
  `lommelKernel_le_one`: differential recurrence (Eq. (7)) and monotonicity.
- `Papers.arxiv_2406_19359.lommelS_eq_integral_lommelKernel`,
  `lommelS_eq_integral_cos_lommelKernel`: sine and cosine integral representations (Eqs. (6), (9)).
- `Papers.arxiv_2406_19359.lommelKernel_half_right`, `lommelS_half_right`, `lommelKernel_self`,
  `lommelS_self_eq_integral`, `lommelKernel_add_two`, `lommelS_add_two_eq_integral`,
  `lommelKernel_add_four`, `lommelS_add_four_eq_integral`: special cases Eq. (11) and Eqs.
  (64)–(66).
-/

public section
noncomputable section

open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Filter

namespace Papers.arxiv_2406_19359

/-! ## Section 2.1: Gamma ratio `lommelA` properties (Eq. (8)) -/

/-- Symmetry of $a_{\mu,\nu}$ under $\nu \mapsto -\nu$ (Section 2, Eq. (8)). -/
@[simp]
theorem lommelA_neg_right (μ ν : ℝ) : lommelA μ (-ν) = lommelA μ ν := by
  rw [lommelA_def, lommelA_def, show (μ + 1 + -ν) / 2 = (μ + 1 - ν) / 2 by ring,
    show (μ + 1 - -ν) / 2 = (μ + 1 + ν) / 2 by ring, show (μ + -ν) / 2 = (μ - ν) / 2 by ring,
    show (μ - -ν) / 2 = (μ + ν) / 2 by ring, mul_comm (Real.Gamma ((μ + 1 - ν) / 2)),
    mul_comm (Real.Gamma ((μ - ν) / 2))]

/-- For $|\nu| < \mu$, the coefficient $a_{\mu,\nu}$ is strictly positive. -/
theorem lommelA_pos {μ ν : ℝ} (hμ : |ν| < μ) : 0 < lommelA μ ν := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hμ; rw [lommelA_def]
  have hp1 : 0 < Real.Gamma ((μ + 1 + ν) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp2 : 0 < Real.Gamma ((μ + 1 - ν) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp3 : 0 < Real.Gamma ((μ + ν) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hp4 : 0 < Real.Gamma ((μ - ν) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Two-step product identity $a_{\mu+1,\nu} a_{\mu,\nu} = \mu^2 - \nu^2$ (Section 2, Eq. (8)). -/
theorem lommelA_add_one_mul_lommelA {μ ν : ℝ} (h1 : (μ + ν) / 2 ≠ 0) (h2 : (μ - ν) / 2 ≠ 0)
    (hG1 : Real.Gamma ((μ + 1 + ν) / 2) ≠ 0) (hG2 : Real.Gamma ((μ + 1 - ν) / 2) ≠ 0)
    (hG3 : Real.Gamma ((μ + ν) / 2) ≠ 0) (hG4 : Real.Gamma ((μ - ν) / 2) ≠ 0) :
    lommelA (μ + 1) ν * lommelA μ ν = μ ^ 2 - ν ^ 2 := by
  rw [lommelA_def, lommelA_def, show (μ + 1 + 1 + ν) / 2 = (μ + ν) / 2 + 1 by ring,
    show (μ + 1 + 1 - ν) / 2 = (μ - ν) / 2 + 1 by ring, Real.Gamma_add_one h1,
    Real.Gamma_add_one h2]
  field_simp [hG1, hG2, hG3, hG4]; ring

/-- Shifted product identity $a_{\mu+2,\nu} a_{\mu+1,\nu} = (\mu + 1)^2 - \nu^2$ for
$|\nu| < \mu + 1$. -/
theorem lommelA_add_two_mul_add_one {μ ν : ℝ} (hμ : |ν| < μ + 1) :
    lommelA (μ + 2) ν * lommelA (μ + 1) ν = (μ + 1) ^ 2 - ν ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hμ; rw [show μ + 2 = (μ + 1) + 1 by ring]
  exact lommelA_add_one_mul_lommelA (by linarith) (by linarith)
    (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'
    (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'

/-! ## Section 2.2: Bailey's half-argument summation and positivity -/

private lemma beta_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))

private lemma ordinaryHypergeometric_abs_right (μ ν x : ℝ) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) x =
      ₂F₁ (1 / 2 + |ν|) (1 / 2 - |ν|) (μ + 1 / 2) x := by
  rcases le_total 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_nonpos hν, show 1 / 2 + -ν = 1 / 2 - ν by ring,
      show 1 / 2 - -ν = 1 / 2 + ν by ring, ordinaryHypergeometric_symm]

/-- Positivity of ${}_2F_1(1/2+\nu, 1/2-\nu; \mu+1/2; x)$ on $x \in [0, 1)$ when $|\nu| < \mu$. -/
theorem ordinaryHypergeometric_half_pos {μ ν x : ℝ} (hμ : |ν| < μ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) x := by
  rw [ordinaryHypergeometric_abs_right]
  set a : ℝ := 1 / 2 + |ν|; set b : ℝ := 1 / 2 - |ν|; set c : ℝ := μ + 1 / 2
  have ha : 0 < a := by dsimp only [a]; linarith [abs_nonneg ν]
  have hac : a < c := by dsimp only [a, c]; linarith
  have hca : 0 < c - a := sub_pos.mpr hac
  have hc : 0 < c := ha.trans hac
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  rw [Real.ordinaryHypergeometric_eq_euler_integral b ha hac hx_abs]
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos hc)
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hca))) ?_
  set m : ℝ := min ((1 - x) ^ (-b)) 1
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos h1x _) zero_lt_one
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (c - a - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hca ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun t : ℝ => (1 - x * t) ^ (-b)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.rpow_const
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun t ht => Or.inl ?_
    linarith [mul_le_of_le_one_right hx0 ht.2]
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      m * (t ^ (a - 1) * (1 - t) ^ (c - a - 1)) ≤
        t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) := by
    intro t ⟨ht0, ht1⟩; rw [mul_comm m]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg (sub_pos.mpr ht1).le _))
    have hxt1 : 1 - x ≤ 1 - x * t := by linarith [mul_le_of_le_one_right hx0 ht1.le]
    have hxt2 : 1 - x * t ≤ 1 := by linarith [mul_nonneg hx0 ht0.le]
    rcases le_total 0 (-b) with hb | hb
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow h1x.le hxt1 hb)
    · exact le_trans (min_le_right _ _)
        (by simpa using Real.rpow_le_rpow_of_nonpos (h1x.trans_le hxt1) hxt2 hb)
  have hmono : ∫ t in (0 : ℝ)..1, m * (t ^ (a - 1) * (1 - t) ^ (c - a - 1)) ≤
      ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hw.const_mul m)
      (hw.mul_continuousOn hcont) ?_
    have hae0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)
    have hae1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae0, hae1] with t ht0 ht1 hmem
    exact hle t ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 ht1⟩
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_rpow_mul_one_sub_rpow ha hca] at hmono
  exact lt_of_lt_of_le (mul_pos hm_pos (beta_pos_of_pos ha hca)) hmono

private lemma integral_rpow_mul_one_sub_sq_rpow {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    ∫ u in (0 : ℝ)..1, u ^ (q - 1) * (1 - u ^ 2) ^ (a - 1) =
      ProbabilityTheory.beta (q / 2) a / 2 := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => t ^ (2 : ℝ)) (2 * u ^ ((2 : ℝ) - 1)) (Set.Ioo 0 1) u :=
    fun u hu => (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => t ^ (2 : ℝ)) (Set.Ioo 0 1) :=
    (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0)).mono fun _ ht => ht.1.le
  have hsmul : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |2 * u ^ ((2 : ℝ) - 1)| • ((u ^ (2 : ℝ)) ^ (q / 2 - 1) * (1 - u ^ (2 : ℝ)) ^ (a - 1)) =
        2 * (u ^ (q - 1) * (1 - u ^ 2) ^ (a - 1)) := by
    intro u ⟨hu0, _⟩
    rw [smul_eq_mul, abs_of_nonneg (by positivity), ← Real.rpow_mul hu0.le,
      show (2 : ℝ) * (q / 2 - 1) = q - 2 by ring, Real.rpow_two]
    have hpow : u ^ ((2 : ℝ) - 1) * u ^ (q - 2) = u ^ (q - 1) := by
      rw [← Real.rpow_add hu0, show (2 : ℝ) - 1 + (q - 2) = q - 1 by ring]
    linear_combination (1 - u ^ 2) ^ (a - 1) * 2 * hpow
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun w : ℝ => w ^ (q / 2 - 1) * (1 - w) ^ (a - 1))
  rw [Real.image_rpow_Ioo_zero_one (by norm_num : (0 : ℝ) < 2),
    setIntegral_congr_fun measurableSet_Ioo hsmul, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) ha] at h
  linarith

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) :
    (ascPochhammer ℝ k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, _, hj⟩; exact hc j (by linear_combination hj)

private lemma tendsto_quad_mul_two_thirds (c : ℝ) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) * (c + (n : ℝ) + 1) * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
  have hr : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr).tendsto_atTop_zero.congr fun n => by simp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 hr).tendsto_atTop_zero
  have h := (h2.const_mul (2 : ℝ)).add (h1.const_mul (2 * (c + 1)))
  rw [mul_zero, mul_zero, add_zero] at h
  exact h.congr fun n => by ring

/-- Two-term telescoping recurrence for ${}_2F_1(a, 1 - a; c; 1/2)$ shifting $c \mapsto c + 2$:
$$c(c + 1)\,{}_2F_1(a, 1 - a; c; 1/2) = (c + a)(c + 1 - a)\,{}_2F_1(a, 1 - a; c + 2; 1/2).$$ -/
theorem ordinaryHypergeometric_half_add_two (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + (n : ℝ) ≠ 0) :
    c * (c + 1) * ₂F₁ a (1 - a) c (1 / 2 : ℝ) =
      (c + a) * (c + 1 - a) * ₂F₁ a (1 - a) (c + 2) (1 / 2 : ℝ) := by
  have hc2 : ∀ n : ℕ, (c + 2) + (n : ℝ) ≠ 0 := fun n h =>
    hc (n + 2) (by push_cast; linarith)
  set T : ℕ → ℝ := fun n => ordinaryHypergeometricCoefficient a (1 - a) c n * (1 / 2 : ℝ) ^ n
  set S : ℕ → ℝ := fun n => ordinaryHypergeometricCoefficient a (1 - a) (c + 2) n * (1 / 2 : ℝ) ^ n
  set U : ℕ → ℝ := fun n => 2 * (n : ℝ) * (c + (n : ℝ) + 1) * S n
  have hU0 : U 0 = 0 := by simp [U]
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n : ℕ => ordinaryHypergeometricCoefficient a (1 - a) (c + 2) n * (3 / 4 : ℝ) ^ n)
        atTop (𝓝 0) :=
      (hasSum_ordinaryHypergeometric a (1 - a) (c + 2)
        (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)).summable.tendsto_atTop_zero
    have hprod := (tendsto_quad_mul_two_thirds c).mul hsum
    rw [mul_zero] at hprod
    refine hprod.congr fun n => ?_
    have hpow : (2 / 3 : ℝ) ^ n * (3 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    dsimp only [U, S]; linear_combination
      2 * (n : ℝ) * (c + (n : ℝ) + 1) * ordinaryHypergeometricCoefficient a (1 - a) (c + 2) n *
        hpow
  have hU_succ : ∀ n : ℕ, U (n + 1) = (a + (n : ℝ)) * (1 - a + (n : ℝ)) * S n := by
    intro n
    have hcn2 : (c + 2) + (n : ℝ) ≠ 0 := hc2 n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpc2 : (ascPochhammer ℝ n).eval (c + 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall hc2 n
    dsimp only [U, S]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hcn2' : c + ((n : ℝ) + 1) + 1 = (c + 2) + (n : ℝ) := by ring
    rw [hcn2']
    field_simp [hcn2, hn1, hfac, hpc2]
  have hT_eq : ∀ n : ℕ, c * (c + 1) * T n = (c + (n : ℝ)) * (c + (n : ℝ) + 1) * S n := by
    intro n
    have hpc : (ascPochhammer ℝ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc n
    have hpc2 : (ascPochhammer ℝ n).eval (c + 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall hc2 n
    have hpoch : (ascPochhammer ℝ n).eval c * ((c + (n : ℝ)) * (c + (n : ℝ) + 1)) =
        c * (c + 1) * (ascPochhammer ℝ n).eval (c + 2) := by
      have hL1 := ascPochhammer_succ_eval (n + 1) c
      have hL0 := ascPochhammer_succ_eval n c
      have hR1 := eval_ascPochhammer_succ_left (n + 1) c
      have hR0 := eval_ascPochhammer_succ_left n (c + 1)
      rw [hL0, Nat.cast_add, Nat.cast_one] at hL1
      rw [hR0, show c + 1 + 1 = c + 2 by ring] at hR1
      linear_combination hL1.symm.trans hR1
    have hinv : c * (c + 1) * ((ascPochhammer ℝ n).eval c)⁻¹ =
        (c + (n : ℝ)) * (c + (n : ℝ) + 1) * ((ascPochhammer ℝ n).eval (c + 2))⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hpc hpc2]
      linear_combination -hpoch
    dsimp only [T, S]; simp only [ordinaryHypergeometricCoefficient]
    linear_combination
      ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval (1 - a)) *
        (1 / 2 : ℝ) ^ n * hinv
  have hterm : ∀ n : ℕ,
      c * (c + 1) * T n - (c + a) * (c + 1 - a) * S n = U n - U (n + 1) := by
    intro n; rw [hT_eq n, hU_succ n]; dsimp only [U]; ring
  have hsum_lim : Tendsto
      (fun N : ℕ => ∑ n ∈ range N, (c * (c + 1) * T n - (c + a) * (c + 1 - a) * S n))
      atTop (𝓝 (c * (c + 1) * ₂F₁ a (1 - a) c (1 / 2 : ℝ) -
        (c + a) * (c + 1 - a) * ₂F₁ a (1 - a) (c + 2) (1 / 2 : ℝ))) :=
    (((hasSum_ordinaryHypergeometric a (1 - a) c (by norm_num)).mul_left (c * (c + 1))).sub
      ((hasSum_ordinaryHypergeometric a (1 - a) (c + 2) (by norm_num)).mul_left
        ((c + a) * (c + 1 - a)))).tendsto_sum_nat
  have htel_lim : Tendsto
      (fun N : ℕ => ∑ n ∈ range N, (c * (c + 1) * T n - (c + a) * (c + 1 - a) * S n))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun N : ℕ => -U N) atTop (𝓝 0) := by simpa using hU_lim.neg
    refine hneg.congr fun N => ?_
    simp_rw [hterm]
    rw [Finset.sum_range_sub' U N, hU0, zero_sub]
  exact sub_eq_zero.mp (tendsto_nhds_unique hsum_lim htel_lim)

private lemma ordinaryHypergeometric_eval_half_of_abs_lt {μ ν : ℝ} (hμ : |ν| < μ) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 - μ) * Real.sqrt π * Real.Gamma (μ + 1 / 2) /
        (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) := by
  rw [ordinaryHypergeometric_abs_right]
  have hGsymm : Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2) =
      Real.Gamma ((μ + 1 + |ν|) / 2) * Real.Gamma ((μ + 1 - |ν|) / 2) := by
    rcases le_total 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_nonpos hν, show (μ + 1 + -ν) / 2 = (μ + 1 - ν) / 2 by ring,
        show (μ + 1 - -ν) / 2 = (μ + 1 + ν) / 2 by ring, mul_comm]
  rw [hGsymm]
  set a : ℝ := 1 / 2 + |ν|; set c : ℝ := μ + 1 / 2
  have ha : 0 < a := by dsimp only [a]; linarith [abs_nonneg ν]
  have hac : a < c := by dsimp only [a, c]; linarith
  have hca : 0 < c - a := sub_pos.mpr hac
  rw [show (1 / 2 - |ν| : ℝ) = 1 - a by dsimp only [a]; ring,
    Real.ordinaryHypergeometric_eq_euler_integral (1 - a) ha hac (by norm_num),
    show -(1 - a) = a - 1 by ring]
  have hsub := (intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - 1 / 2 * t) ^ (a - 1))
    (1 : ℝ) (a := (0 : ℝ)) (b := 1)).symm; rw [sub_self, sub_zero] at hsub
  have hcongr : ∫ u in (0 : ℝ)..1,
      (1 - u) ^ (a - 1) * (1 - (1 - u)) ^ (c - a - 1) * (1 - 1 / 2 * (1 - u)) ^ (a - 1) =
      (2 : ℝ) ^ (1 - a) * ∫ u in (0 : ℝ)..1, u ^ (c - a - 1) * (1 - u ^ 2) ^ (a - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]
      filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 1} = 0 by simp)] with u hu1 hu
      exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    filter_upwards [hae] with u hu hmem
    obtain ⟨hu0, hu1⟩ := hu hmem
    have hprod : (1 - u) ^ (a - 1) * (1 - 1 / 2 * (1 - u)) ^ (a - 1) =
        (2 : ℝ) ^ (1 - a) * (1 - u ^ 2) ^ (a - 1) := by
      rw [← Real.mul_rpow (by linarith) (by linarith),
        show (1 - u) * (1 - 1 / 2 * (1 - u)) = (2 : ℝ)⁻¹ * (1 - u ^ 2) by ring,
        Real.mul_rpow (by norm_num) (by nlinarith), Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le, show -(a - 1) = 1 - a by ring]
    rw [sub_sub_cancel]; linear_combination u ^ (c - a - 1) * hprod
  rw [hsub, hcongr, integral_rpow_mul_one_sub_sq_rpow hca ha, ProbabilityTheory.beta]
  have hdup := Real.Gamma_two_mul_eq ((c - a) / 2)
  rw [show 2 * ((c - a) / 2) = c - a by ring, Real.Gamma_one_half_eq] at hdup
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGca2 : Real.Gamma ((c - a) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGca2_half : Real.Gamma ((c - a) / 2 + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGca_add : Real.Gamma ((c - a) / 2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pow1 : (2 : ℝ) ^ (c - a - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpow : (2 : ℝ) ^ (1 - a) = (2 : ℝ) ^ (1 / 2 - μ) * ((2 : ℝ) ^ (c - a - 1) * 2) := by
    rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel, ← Real.rpow_add two_pos,
      show 1 / 2 - μ + (c - a) = 1 - a by dsimp only [c]; ring]
  rw [hdup, hpow, show (c - a) / 2 + a = (μ + 1 + |ν|) / 2 by dsimp only [a, c]; ring,
    show (c - a) / 2 + 1 / 2 = (μ + 1 - |ν|) / 2 by dsimp only [a, c]; ring]
  field_simp [hGa, hGca2, hGca2_half, hGca_add, hsqrt, h2pow1]

private lemma ordinaryHypergeometric_eval_half_step {μ ν : ℝ}
    (hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0)
    (ih : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 2 + 1 / 2) (1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 - (μ + 2)) * Real.sqrt π * Real.Gamma (μ + 2 + 1 / 2) /
        (Real.Gamma ((μ + 2 + 1 + ν) / 2) * Real.Gamma ((μ + 2 + 1 - ν) / 2))) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 - μ) * Real.sqrt π * Real.Gamma (μ + 1 / 2) /
        (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) := by
  have hc0 : μ + 1 / 2 ≠ 0 := by simpa using hc 0
  have hc1 : μ + 3 / 2 ≠ 0 := fun h => hc 1 (by push_cast; linarith)
  have hfac : (μ + 1 / 2) * (μ + 3 / 2) ≠ 0 := mul_ne_zero hc0 hc1
  have hrec := ordinaryHypergeometric_half_add_two (1 / 2 + ν) hc
  rw [show 1 - (1 / 2 + ν) = 1 / 2 - ν by ring, show μ + 1 / 2 + 1 = μ + 3 / 2 by ring,
    show μ + 1 / 2 + 2 = μ + 2 + 1 / 2 by ring, show μ + 1 / 2 + (1 / 2 + ν) = μ + 1 + ν by ring,
    show μ + 3 / 2 - (1 / 2 + ν) = μ + 1 - ν by ring] at hrec
  by_cases hp : (μ + 1 + ν) / 2 = 0
  · have hp' : μ + 1 + ν = 0 := by linarith
    rw [hp', zero_mul, zero_mul] at hrec
    rw [mul_eq_zero.mp hrec |>.resolve_left hfac, hp, Real.Gamma_zero, zero_mul, div_zero]
  · by_cases hm : (μ + 1 - ν) / 2 = 0
    · have hm' : μ + 1 - ν = 0 := by linarith
      rw [hm', mul_zero, zero_mul] at hrec
      rw [mul_eq_zero.mp hrec |>.resolve_left hfac, hm, Real.Gamma_zero, mul_zero, div_zero]
    · have hGp : Real.Gamma ((μ + 2 + 1 + ν) / 2) =
          (μ + 1 + ν) / 2 * Real.Gamma ((μ + 1 + ν) / 2) := by
        rw [show (μ + 2 + 1 + ν) / 2 = (μ + 1 + ν) / 2 + 1 by ring, Real.Gamma_add_one hp]
      have hGm : Real.Gamma ((μ + 2 + 1 - ν) / 2) =
          (μ + 1 - ν) / 2 * Real.Gamma ((μ + 1 - ν) / 2) := by
        rw [show (μ + 2 + 1 - ν) / 2 = (μ + 1 - ν) / 2 + 1 by ring, Real.Gamma_add_one hm]
      by_cases hG1 : Real.Gamma ((μ + 1 + ν) / 2) = 0
      · rw [hG1, mul_zero] at hGp
        rw [hGp, zero_mul, div_zero] at ih
        rw [ih, mul_zero] at hrec
        rw [mul_eq_zero.mp hrec |>.resolve_left hfac, hG1, zero_mul, div_zero]
      · by_cases hG2 : Real.Gamma ((μ + 1 - ν) / 2) = 0
        · rw [hG2, mul_zero] at hGm
          rw [hGm, mul_zero, div_zero] at ih
          rw [ih, mul_zero] at hrec
          rw [mul_eq_zero.mp hrec |>.resolve_left hfac, hG2, mul_zero, div_zero]
        · have hGc : Real.Gamma (μ + 2 + 1 / 2) =
              (μ + 3 / 2) * ((μ + 1 / 2) * Real.Gamma (μ + 1 / 2)) := by
            rw [show μ + 2 + 1 / 2 = (μ + 3 / 2) + 1 by ring, Real.Gamma_add_one hc1,
              show μ + 3 / 2 = (μ + 1 / 2) + 1 by ring, Real.Gamma_add_one hc0]
          have h2pow : (2 : ℝ) ^ (1 / 2 - (μ + 2)) = (2 : ℝ) ^ (1 / 2 - μ) / 4 := by
            rw [show 1 / 2 - (μ + 2) = (1 / 2 - μ) - (2 : ℝ) by ring, Real.rpow_sub two_pos,
              Real.rpow_two]; norm_num
          rw [ih, hGp, hGm, hGc, h2pow] at hrec
          have hp' : μ + 1 + ν ≠ 0 := fun h => hp (by linarith)
          have hm' : μ + 1 - ν ≠ 0 := fun h => hm (by linarith)
          apply mul_left_cancel₀ hfac
          rw [hrec]
          field_simp [hp', hm', hG1, hG2]; ring

/-- **Bailey's half-argument summation formula** for ${}_2F_1(1/2+\nu, 1/2-\nu; \mu+1/2; 1/2)$
whenever $\mu + 1/2 \notin -\mathbb{N}$:
$${}_2F_1\left(\frac{1}{2}+\nu, \frac{1}{2}-\nu; \mu+\frac{1}{2}; \frac{1}{2}\right)
  = \frac{2^{1/2-\mu} \sqrt{\pi}\,\Gamma(\mu+1/2)}
         {\Gamma(\frac{\mu+1+\nu}{2})\Gamma(\frac{\mu+1-\nu}{2})}.$$ -/
theorem ordinaryHypergeometric_eval_half {μ ν : ℝ}
    (hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 - μ) * Real.sqrt π * Real.Gamma (μ + 1 / 2) /
        (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) := by
  have hind : ∀ K : ℕ, ∀ μ : ℝ, (∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0) →
      |ν| < μ + 2 * (K : ℝ) →
      ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) =
        (2 : ℝ) ^ (1 / 2 - μ) * Real.sqrt π * Real.Gamma (μ + 1 / 2) /
          (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) := by
    intro K
    induction K with
    | zero =>
      intro μ _ hlt
      exact ordinaryHypergeometric_eval_half_of_abs_lt (by simpa using hlt)
    | succ K ih =>
      intro μ hcμ hlt
      have hcμ2 : ∀ n : ℕ, (μ + 2 + 1 / 2) + (n : ℝ) ≠ 0 := fun n h =>
        hcμ (n + 2) (by push_cast; linarith)
      have hlt2 : |ν| < (μ + 2) + 2 * (K : ℝ) := by push_cast at hlt; linarith
      exact ordinaryHypergeometric_eval_half_step hcμ (ih (μ + 2) hcμ2 hlt2)
  obtain ⟨K, hK⟩ := exists_nat_gt ((|ν| - μ) / 2)
  exact hind K μ hc (by linarith)

private lemma gamma_add_one_add_div_two_ne_zero {μ ν : ℝ}
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    Real.Gamma ((μ + 1 + ν) / 2) ≠ 0 :=
  Real.Gamma_ne_zero fun j hj => by
    have h : μ + 2 * (j : ℝ) + 1 = -ν := by linarith
    exact hμν j (by rw [h]; ring)

private lemma gamma_add_one_sub_div_two_ne_zero {μ ν : ℝ}
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    Real.Gamma ((μ + 1 - ν) / 2) ≠ 0 :=
  Real.Gamma_ne_zero fun j hj => by
    have h : μ + 2 * (j : ℝ) + 1 = ν := by linarith
    exact hμν j (by rw [h])

/-- Nonvanishing of ${}_2F_1(1/2+\nu, 1/2-\nu; \mu+1/2; 1/2)$ when $\mu + 1/2 \notin -\mathbb{N}$
and $(\mu + 2j + 1)^2 \ne \nu^2$ for all $j \in \mathbb{N}$. -/
theorem ordinaryHypergeometric_eval_half_ne_zero {μ ν : ℝ}
    (hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) ≠ 0 := by
  rw [ordinaryHypergeometric_eval_half hc]
  have h2 : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGc : Real.Gamma (μ + 1 / 2) ≠ 0 := Real.Gamma_ne_zero fun n hn => hc n (by linarith)
  have hGp : Real.Gamma ((μ + 1 + ν) / 2) ≠ 0 := gamma_add_one_add_div_two_ne_zero hμν
  have hGm : Real.Gamma ((μ + 1 - ν) / 2) ≠ 0 := gamma_add_one_sub_div_two_ne_zero hμν
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hsqrt) hGc) (mul_ne_zero hGp hGm)

/-- Ratio of half-argument hypergeometric normalizations:
$(\mu - 1/2) \frac{{}_2F_1(1/2+\nu, 1/2-\nu; \mu-1/2; 1/2)}
{{}_2F_1(1/2+\nu, 1/2-\nu; \mu+1/2; 1/2)} = a_{\mu,\nu}$. -/
theorem lommelKernel_norm_ratio {μ ν : ℝ}
    (hc : ∀ n : ℕ, (μ - 1 / 2) + (n : ℝ) ≠ 0)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2)
    (hμν' : ∀ j : ℕ, (μ + 2 * (j : ℝ)) ^ 2 ≠ ν ^ 2) :
    (μ - 1 / 2) *
      (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) (1 / 2 : ℝ) /
        ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)) = lommelA μ ν := by
  have hc_low : ∀ n : ℕ, (μ - 1 + 1 / 2) + (n : ℝ) ≠ 0 := fun n h => hc n (by linarith)
  have hc_hi : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n h =>
    hc (n + 1) (by push_cast; linarith)
  have hlow := ordinaryHypergeometric_eval_half (μ := μ - 1) (ν := ν) hc_low
  rw [show μ - 1 + 1 / 2 = μ - 1 / 2 by ring, show 1 / 2 - (μ - 1) = (1 / 2 - μ) + 1 by ring,
    show (μ - 1 + 1 + ν) / 2 = (μ + ν) / 2 by ring,
    show (μ - 1 + 1 - ν) / 2 = (μ - ν) / 2 by ring] at hlow
  have hmh : μ - 1 / 2 ≠ 0 := by simpa using hc 0
  rw [hlow, ordinaryHypergeometric_eval_half hc_hi, lommelA_def,
    show Real.Gamma (μ + 1 / 2) = (μ - 1 / 2) * Real.Gamma (μ - 1 / 2) by
      rw [show μ + 1 / 2 = (μ - 1 / 2) + 1 by ring, Real.Gamma_add_one hmh],
    show (2 : ℝ) ^ (1 / 2 - μ + 1) = 2 * (2 : ℝ) ^ (1 / 2 - μ) by
      rw [Real.rpow_add_one two_pos.ne', mul_comm] ]
  set G0 := Real.Gamma (μ - 1 / 2); set P := (2 : ℝ) ^ (1 / 2 - μ)
  have h2ne : P ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG0 : G0 ≠ 0 := Real.Gamma_ne_zero fun n hn => hc n (by linarith)
  have h2m1 : μ * 2 - 1 ≠ 0 := by intro h; exact hmh (by linarith)
  have hG1 : Real.Gamma ((μ + 1 + ν) / 2) ≠ 0 := gamma_add_one_add_div_two_ne_zero hμν
  have hG2 : Real.Gamma ((μ + 1 - ν) / 2) ≠ 0 := gamma_add_one_sub_div_two_ne_zero hμν
  have hμν_prev : ∀ j : ℕ, (μ - 1 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j => by
    simpa [show μ - 1 + 2 * (j : ℝ) + 1 = μ + 2 * (j : ℝ) by ring] using hμν' j
  have hG3 : Real.Gamma ((μ + ν) / 2) ≠ 0 := by
    simpa [show (μ - 1 + 1 + ν) / 2 = (μ + ν) / 2 by ring] using
      gamma_add_one_add_div_two_ne_zero hμν_prev
  have hG4 : Real.Gamma ((μ - ν) / 2) ≠ 0 := by
    simpa [show (μ - 1 + 1 - ν) / 2 = (μ - ν) / 2 by ring] using
      gamma_add_one_sub_div_two_ne_zero hμν_prev
  field_simp [h2ne, hsqrt, hG0, hmh, h2m1, hG1, hG2, hG3, hG4]

/-! ## Section 2.3: Differential recurrence and monotonicity of `lommelKernel` (Eq. (7)) -/

private lemma mul_succ_ordinaryHypergeometricCoefficient_real (a b : ℝ) {c : ℝ} (hc : c ≠ 0)
    (n : ℕ) :
    ((n : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hc, hn1, hfac]

private lemma ordinaryHypergeometric_add_mul_deriv (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, (c - 1) + n ≠ 0) (hx : |x| < 1) :
    (c - 1) * ₂F₁ a b c x + (a * b / c) * x * ₂F₁ (a + 1) (b + 1) (c + 1) x =
      (c - 1) * ₂F₁ a b (c - 1) x := by
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hc0 : c ≠ 0 := by
    have h1 := hc 1; rw [Nat.cast_one, sub_add_cancel] at h1; exact h1
  have hs1 := (hasSum_ordinaryHypergeometric a b c hx_norm).mul_left (c - 1)
  have hs2 : HasSum (fun n : ℕ => (n : ℝ) * ordinaryHypergeometricCoefficient a b c n * x ^ n)
      ((a * b / c) * x * ₂F₁ (a + 1) (b + 1) (c + 1) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hx_norm).mul_left
      ((a * b / c) * x)).congr_fun fun n => ?_
    rw [Nat.cast_add, Nat.cast_one, mul_succ_ordinaryHypergeometricCoefficient_real a b hc0 n,
      pow_succ]; ring
  have hs3 := (hasSum_ordinaryHypergeometric a b (c - 1) hx_norm).mul_left (c - 1)
  refine (hs1.add hs2).unique (hs3.congr_fun fun n => ?_)
  have hc1_ne : (ascPochhammer ℝ n).eval (c - 1) ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc n
  have hc_ne : (ascPochhammer ℝ n).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall
      (fun k => by intro h; apply hc (k + 1); push_cast; linarith) n
  have hpoch : (ascPochhammer ℝ n).eval (c - 1) * ((c - 1) + (n : ℝ)) =
      (c - 1) * (ascPochhammer ℝ n).eval c := by
    have hL := ascPochhammer_succ_eval n (c - 1)
    have hR := eval_ascPochhammer_succ_left n (c - 1)
    rw [sub_add_cancel] at hR; exact hL.symm.trans hR
  have hinv : ((c - 1) + (n : ℝ)) * ((ascPochhammer ℝ n).eval c)⁻¹ =
      (c - 1) * ((ascPochhammer ℝ n).eval (c - 1))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hc_ne hc1_ne]
    linear_combination hpoch
  simp only [ordinaryHypergeometricCoefficient]
  linear_combination ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) *
    x ^ n * hinv

private lemma hasDerivAt_one_sub_rpow_mul_ordinaryHypergeometric (a b : ℝ) {c t : ℝ}
    (hc : ∀ n : ℕ, (c - 1) + n ≠ 0) (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ (c - 1) * ₂F₁ a b c ((1 - s) / 2))
      (-(c - 1) * (1 - t) ^ (c - 2) * ₂F₁ a b (c - 1) ((1 - t) / 2)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hx : |(1 - t) / 2| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hx_norm : ‖(1 - t) / 2‖ < 1 := by rwa [Real.norm_eq_abs]
  have hc' : ∀ n : ℕ, c + n ≠ 0 := fun n => by intro h; apply hc (n + 1); push_cast; linarith
  have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (c - 1))
      (-(c - 1) * (1 - t) ^ (c - 2)) t := by
    refine (((hasDerivAt_id t).const_sub (1 : ℝ)).rpow_const
      (p := c - 1) (Or.inl h1t.ne')).congr_deriv ?_
    dsimp only [id_eq]; rw [show c - 1 - 1 = c - 2 by ring]; ring
  have hd_aff : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2 : ℝ) t :=
    (((hasDerivAt_id t).const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ => ₂F₁ a b c ((1 - s) / 2))
      ((a * b / c * ₂F₁ (a + 1) (b + 1) (c + 1) ((1 - t) / 2)) * (-1 / 2)) t :=
    (hasDerivAt_ordinaryHypergeometric a b hc' hx_norm).comp t hd_aff
  refine (hd1.mul hd2).congr_deriv ?_
  have hrpow : (1 - t) ^ (c - 1) = (1 - t) ^ (c - 2) * (1 - t) := by
    rw [← Real.rpow_add_one h1t.ne', show c - 2 + 1 = c - 1 by ring]
  rw [hrpow]
  linear_combination -(1 - t) ^ (c - 2) * ordinaryHypergeometric_add_mul_deriv a b hc hx

/-- **Section 2, Eq. (7) in `HasDerivAt` form**: on $t \in (-1, 1)$, whenever
$\mu - 1/2 \notin -\mathbb{N}$ and $(\mu + 2j + 1)^2, (\mu + 2j)^2 \ne \nu^2$,
$$\frac{d f_{\mu,\nu}}{dt}(t) = -a_{\mu,\nu} f_{\mu-1,\nu}(t).$$ -/
theorem hasDerivAt_lommelKernel {μ ν t : ℝ}
    (hc : ∀ n : ℕ, (μ - 1 / 2) + (n : ℝ) ≠ 0)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2)
    (hμν' : ∀ j : ℕ, (μ + 2 * (j : ℝ)) ^ 2 ≠ ν ^ 2)
    (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (lommelKernel μ ν) (-lommelA μ ν * lommelKernel (μ - 1) ν t) t := by
  have hc' : ∀ n : ℕ, (μ + 1 / 2 - 1) + (n : ℝ) ≠ 0 := fun n h => hc n (by linarith)
  have hd := (hasDerivAt_one_sub_rpow_mul_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc' ht0
    ht1).div_const (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ))
  have hfun : (fun s : ℝ =>
      (1 - s) ^ (μ + 1 / 2 - 1) * ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - s) / 2) /
        ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)) = lommelKernel μ ν := by
    ext s; rw [lommelKernel_def, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring, mul_div_assoc]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have hden1 : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) (1 / 2 : ℝ) ≠ 0 := by
    rw [show μ - 1 / 2 = (μ - 1) + 1 / 2 by ring]
    refine ordinaryHypergeometric_eval_half_ne_zero
      (fun n h => hc n (by linarith))
      (fun j => by simpa [show μ - 1 + 2 * (j : ℝ) + 1 = μ + 2 * (j : ℝ) by ring] using hμν' j)
  rw [lommelKernel_def, ← lommelKernel_norm_ratio hc hμν hμν',
    show μ + 1 / 2 - 1 = μ - 1 / 2 by ring, show μ + 1 / 2 - 2 = μ - 1 - 1 / 2 by ring,
    show μ - 1 + 1 / 2 = μ - 1 / 2 by ring]
  set F1 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) (1 / 2 : ℝ)
  set F2 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)
  set Ft := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2)
  set mh := μ - 1 / 2
  field_simp [hden1]

/-- **Section 2, Eq. (7)**: differential recurrence
$$\frac{d f_{\mu,\nu}}{dt} + a_{\mu,\nu} f_{\mu-1,\nu} = 0$$
on $t \in (-1, 1)$ whenever $\mu - 1/2 \notin -\mathbb{N}$ and
$(\mu + 2j + 1)^2, (\mu + 2j)^2 \ne \nu^2$. -/
theorem deriv_lommelKernel_add_lommelA {μ ν t : ℝ}
    (hc : ∀ n : ℕ, (μ - 1 / 2) + (n : ℝ) ≠ 0)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2)
    (hμν' : ∀ j : ℕ, (μ + 2 * (j : ℝ)) ^ 2 ≠ ν ^ 2)
    (ht0 : -1 < t) (ht1 : t < 1) :
    deriv (lommelKernel μ ν) t + lommelA μ ν * lommelKernel (μ - 1) ν t = 0 := by
  rw [(hasDerivAt_lommelKernel hc hμν hμν' ht0 ht1).deriv]; ring

/-- Boundary value $f_{\mu,\nu}(0) = 1$ whenever $\mu + 1/2 \notin -\mathbb{N}$ and
$(\mu + 2j + 1)^2 \ne \nu^2$ for all $j \in \mathbb{N}$. -/
theorem lommelKernel_zero {μ ν : ℝ}
    (hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    lommelKernel μ ν 0 = 1 := by
  have hne : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) ≠ 0 :=
    ordinaryHypergeometric_eval_half_ne_zero hc hμν
  rw [lommelKernel_def, sub_zero, Real.one_rpow, div_self hne, mul_one]

/-- Boundary value $f_{\mu,\nu}(1) = 0$ for $\mu > 1 / 2$. -/
theorem lommelKernel_one {μ : ℝ} (hμ : 1 / 2 < μ) (ν : ℝ) : lommelKernel μ ν 1 = 0 := by
  rw [lommelKernel_def, sub_self, Real.zero_rpow (by linarith), zero_mul]

/-- Continuity of $f_{\mu,\nu}$ on $[0, 1]$ for $\mu > 1 / 2$. -/
theorem continuousOn_lommelKernel {μ : ℝ} (hμ : 1 / 2 < μ) (ν : ℝ) :
    ContinuousOn (lommelKernel μ ν) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => (1 - t) ^ (μ - 1 / 2)) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t _ =>
      Or.inr (by linarith)
  have h2 : ContinuousOn
      (fun t : ℝ => ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2)) (Set.Icc 0 1) := by
    refine (Hypergeometric.contDiffOn_ordinaryHypergeometric
      (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (n := ⊤)).continuousOn.comp
      ((continuousOn_const.sub continuousOn_id).div_const 2) fun t ⟨ht0, ht1⟩ => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  rw [funext (lommelKernel_def μ ν)]
  exact h1.mul (h2.div_const _)

/-- Nonnegativity $0 \le f_{\mu,\nu}(t)$ on $t \in [0, 1]$ for $|\nu| < \mu$. -/
theorem lommelKernel_nonneg {μ ν t : ℝ} (hμ : |ν| < μ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ lommelKernel μ ν t := by
  rw [lommelKernel_def]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (div_nonneg (ordinaryHypergeometric_half_pos hμ (by linarith) (by linarith)).le
      (ordinaryHypergeometric_half_pos hμ (by norm_num) (by norm_num)).le)

/-- Strict positivity $0 < f_{\mu,\nu}(t)$ on $t \in [0, 1)$ for $|\nu| < \mu$. -/
theorem lommelKernel_pos {μ ν t : ℝ} (hμ : |ν| < μ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < lommelKernel μ ν t := by
  rw [lommelKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (div_pos (ordinaryHypergeometric_half_pos hμ (by linarith) (by linarith))
      (ordinaryHypergeometric_half_pos hμ (by norm_num) (by norm_num)))

private lemma sq_ne_sq_of_abs_lt {a b : ℝ} (h : |b| < a) : a ^ 2 ≠ b ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h; nlinarith

/-- **Section 2 monotonicity of $f_{\mu,\nu}$**: for $|\nu| + 1 < \mu$, $f_{\mu,\nu}$ is
antitone (monotonically decreasing) on $[0, 1]$. -/
theorem lommelKernel_antitoneOn {μ ν : ℝ} (hμ : |ν| + 1 < μ) :
    AntitoneOn (lommelKernel μ ν) (Set.Icc 0 1) := by
  have hc : ∀ n : ℕ, (μ - 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg ν]
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j =>
    sq_ne_sq_of_abs_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hμν' : ∀ j : ℕ, (μ + 2 * (j : ℝ)) ^ 2 ≠ ν ^ 2 := fun j =>
    sq_ne_sq_of_abs_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuousOn_lommelKernel (by linarith [abs_nonneg ν]) ν) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht
    exact (hasDerivAt_lommelKernel hc hμν hμν'
      (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_lommelKernel hc hμν hμν' (by linarith [ht.1]) ht.2).deriv]
    have hA : 0 ≤ lommelA μ ν := (lommelA_pos (by linarith)).le
    have hf : 0 ≤ lommelKernel (μ - 1) ν t :=
      lommelKernel_nonneg (by linarith) ht.1.le ht.2.le
    nlinarith

/-- Upper bound $f_{\mu,\nu}(t) \le 1$ on $t \in [0, 1]$ for $|\nu| + 1 < \mu$. -/
theorem lommelKernel_le_one {μ ν t : ℝ} (hμ : |ν| + 1 < μ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lommelKernel μ ν t ≤ 1 := by
  have hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg ν]
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j =>
    sq_ne_sq_of_abs_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [← lommelKernel_zero hc hμν]
  exact lommelKernel_antitoneOn hμ ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0

/-! ## Section 2.4: Integral representations Eq. (6) & Eq. (9) -/

private def unnormLommelKernel (μ ν t : ℝ) : ℝ :=
  (1 - t) ^ (μ - 1 / 2) * ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2)

private lemma continuousOn_unnormLommelKernel {μ : ℝ} (hμ : 1 / 2 < μ) (ν : ℝ) :
    ContinuousOn (unnormLommelKernel μ ν) (Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => (1 - t) ^ (μ - 1 / 2)) (Set.Icc 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t _ =>
      Or.inr (by linarith)
  have h2 : ContinuousOn
      (fun t : ℝ => ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2)) (Set.Icc 0 1) := by
    refine (Hypergeometric.contDiffOn_ordinaryHypergeometric
      (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (n := ⊤)).continuousOn.comp
      ((continuousOn_const.sub continuousOn_id).div_const 2) fun t ⟨ht0, ht1⟩ => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  exact h1.mul h2

private lemma intervalIntegrable_unnormLommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    IntervalIntegrable (unnormLommelKernel μ ν) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (μ - 1 / 2)) volume 0 1 := by
    have h := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (1 : ℝ)) (b := μ + 1 / 2)
      zero_lt_one (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hfun : (fun t : ℝ => t ^ ((1 : ℝ) - 1) * (1 - t) ^ (μ + 1 / 2 - 1)) =
        fun t : ℝ => (1 - t) ^ (μ - 1 / 2) := by
      ext t; rw [sub_self, Real.rpow_zero, one_mul, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring]
    rwa [hfun] at h
  have h2 : ContinuousOn
      (fun t : ℝ => ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (Hypergeometric.contDiffOn_ordinaryHypergeometric
      (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (n := ⊤)).continuousOn.comp
      ((continuousOn_const.sub continuousOn_id).div_const 2) fun t ⟨ht0, ht1⟩ => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  exact h1.mul_continuousOn h2

private lemma integral_unnormLommelKernel_add_one_ibp {μ ν : ℝ} (hμ : -1 / 2 < μ)
    {v v' : ℝ → ℝ} (hv : ContinuousOn v (Set.uIcc 0 1))
    (hv' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' t) t)
    (hv'_int : IntervalIntegrable v' volume 0 1) :
    ∫ t in (0 : ℝ)..1, v' t * unnormLommelKernel (μ + 1) ν t =
      -v 0 * ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 3 / 2) (1 / 2 : ℝ) +
        (μ + 1 / 2) * ∫ t in (0 : ℝ)..1, v t * unnormLommelKernel μ ν t := by
  have hμ1 : 1 / 2 < μ + 1 := by linarith
  have hc : ∀ n : ℕ, (μ + 3 / 2 - 1) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu : ContinuousOn (unnormLommelKernel (μ + 1) ν) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_unnormLommelKernel hμ1 ν
  have hu' : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (unnormLommelKernel (μ + 1) ν)
        (-(μ + 1 / 2) * unnormLommelKernel μ ν t) t := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
    intro t ht
    have hd := hasDerivAt_one_sub_rpow_mul_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν)
      (c := μ + 3 / 2) hc (by linarith [ht.1]) ht.2
    have hfun : (fun s : ℝ =>
        (1 - s) ^ (μ + 3 / 2 - 1) *
          ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 3 / 2) ((1 - s) / 2)) =
        unnormLommelKernel (μ + 1) ν := by
      ext s; simp only [unnormLommelKernel]
      rw [show μ + 3 / 2 - 1 = μ + 1 - 1 / 2 by ring, show μ + 1 + 1 / 2 = μ + 3 / 2 by ring]
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    simp only [unnormLommelKernel]
    rw [show μ + 3 / 2 - 1 = μ + 1 / 2 by ring, show μ + 3 / 2 - 2 = μ - 1 / 2 by ring]; ring
  have hv'' : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := by
    rwa [min_eq_left zero_le_one, max_eq_right zero_le_one]
  have hu'_int : IntervalIntegrable
      (fun t : ℝ => -(μ + 1 / 2) * unnormLommelKernel μ ν t) volume 0 1 :=
    (intervalIntegrable_unnormLommelKernel hμ ν).const_mul _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hv hu' hv'' hu'_int hv'_int
  have hg1 : unnormLommelKernel (μ + 1) ν 1 = 0 := by
    simp only [unnormLommelKernel, sub_self, Real.zero_rpow (by linarith : μ + 1 - 1 / 2 ≠ 0),
      zero_mul]
  have hg0 : unnormLommelKernel (μ + 1) ν 0 =
      ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 3 / 2) (1 / 2 : ℝ) := by
    simp only [unnormLommelKernel, sub_zero, Real.one_rpow, one_mul]
    rw [show μ + 1 + 1 / 2 = μ + 3 / 2 by ring]
  rw [hg1, hg0, zero_mul] at hibp
  have hL : (∫ t in (0 : ℝ)..1, v' t * unnormLommelKernel (μ + 1) ν t) =
      ∫ t in (0 : ℝ)..1, unnormLommelKernel (μ + 1) ν t * v' t :=
    intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hR : (∫ t in (0 : ℝ)..1, -(μ + 1 / 2) * unnormLommelKernel μ ν t * v t) =
      -(μ + 1 / 2) * ∫ t in (0 : ℝ)..1, v t * unnormLommelKernel μ ν t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hL, hibp, hR]; ring

private lemma integral_cos_unnormLommelKernel_add_one {μ ν z : ℝ} (hμ : -1 / 2 < μ) (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos (z * t) * unnormLommelKernel (μ + 1) ν t =
      ((μ + 1 / 2) / z) * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * unnormLommelKernel μ ν t := by
  have h := integral_unnormLommelKernel_add_one_ibp hμ (ν := ν) (v := fun t => Real.sin (z * t) / z)
    (v' := fun t => Real.cos (z * t)) (by fun_prop)
    (fun t _ => (((Real.hasDerivAt_sin (z * t)).comp t
      ((hasDerivAt_id t).const_mul z)).div_const z).congr_deriv (by field_simp [hz]))
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
  have hR : (∫ t in (0 : ℝ)..1, Real.sin (z * t) / z * unnormLommelKernel μ ν t) =
      (1 / z) * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * unnormLommelKernel μ ν t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h, mul_zero, Real.sin_zero, zero_div, neg_zero, zero_mul, zero_add, hR]; ring

private lemma integral_sin_unnormLommelKernel_add_two {μ ν z : ℝ} (hμ : -1 / 2 < μ) (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (z * t) * unnormLommelKernel (μ + 2) ν t =
      ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 5 / 2) (1 / 2 : ℝ) / z -
        ((μ + 1 / 2) * (μ + 3 / 2) / z ^ 2) *
          ∫ t in (0 : ℝ)..1, Real.sin (z * t) * unnormLommelKernel μ ν t := by
  have h := integral_unnormLommelKernel_add_one_ibp (μ := μ + 1) (ν := ν) (by linarith)
    (v := fun t => -Real.cos (z * t) / z) (v' := fun t => Real.sin (z * t)) (by fun_prop)
    (fun t _ => (((Real.hasDerivAt_cos (z * t)).comp t
      ((hasDerivAt_id t).const_mul z)).neg.div_const z).congr_deriv (by field_simp [hz]))
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
  have hR : (∫ t in (0 : ℝ)..1, -Real.cos (z * t) / z * unnormLommelKernel (μ + 1) ν t) =
      (-1 / z) * ∫ t in (0 : ℝ)..1, Real.cos (z * t) * unnormLommelKernel (μ + 1) ν t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [show μ + 1 + 1 = μ + 2 by ring, show μ + 1 + 3 / 2 = μ + 5 / 2 by ring,
    show μ + 1 + 1 / 2 = μ + 3 / 2 by ring, mul_zero, Real.cos_zero, hR,
    integral_cos_unnormLommelKernel_add_one hμ hz] at h
  rw [h]; ring

private lemma integral_mul_lommelKernel_eq_div (w : ℝ → ℝ) (μ ν : ℝ) :
    ∫ t in (0 : ℝ)..1, w t * lommelKernel μ ν t =
      (∫ t in (0 : ℝ)..1, w t * unnormLommelKernel μ ν t) /
        ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [lommelKernel_def, unnormLommelKernel]; ring

private lemma integral_sin_lommelKernel_step_two {μ ν z : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t =
      z / ((μ + 1) ^ 2 - ν ^ 2) -
        z ^ 2 / ((μ + 1) ^ 2 - ν ^ 2) *
          ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel (μ + 2) ν t := by
  have hc0 : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2 : ∀ n : ℕ, (μ + 2 + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hμν2 : ∀ j : ℕ, (μ + 2 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j => by
    simpa [show μ + 2 + 2 * (j : ℝ) + 1 = μ + 2 * ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring] using
      hμν (j + 1)
  have hF0 : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) ≠ 0 :=
    ordinaryHypergeometric_eval_half_ne_zero hc0 hμν
  have hF2 : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 5 / 2) (1 / 2 : ℝ) ≠ 0 := by
    rw [show μ + 5 / 2 = (μ + 2) + 1 / 2 by ring]
    exact ordinaryHypergeometric_eval_half_ne_zero hc2 hμν2
  have hden : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
    have h0 := hμν 0; simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    exact sub_ne_zero.mpr h0
  have hrec := ordinaryHypergeometric_half_add_two (1 / 2 + ν) hc0
  rw [show 1 - (1 / 2 + ν) = 1 / 2 - ν by ring, show μ + 1 / 2 + 1 = μ + 3 / 2 by ring,
    show μ + 1 / 2 + 2 = μ + 5 / 2 by ring,
    show (μ + 1 / 2 + (1 / 2 + ν)) * (μ + 3 / 2 - (1 / 2 + ν)) = (μ + 1) ^ 2 - ν ^ 2 by
      ring] at hrec
  have hibp := integral_sin_unnormLommelKernel_add_two (ν := ν) hμ hz
  rw [integral_mul_lommelKernel_eq_div (fun t => Real.sin (z * t)) μ ν,
    integral_mul_lommelKernel_eq_div (fun t => Real.sin (z * t)) (μ + 2) ν,
    show μ + 2 + 1 / 2 = μ + 5 / 2 by ring, hibp]
  set F0 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)
  set F2 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 5 / 2) (1 / 2 : ℝ)
  set J0 := ∫ t in (0 : ℝ)..1, Real.sin (z * t) * unnormLommelKernel μ ν t
  have h1 : ((μ + 1) ^ 2 - ν ^ 2) * (F2 * (J0 / F0)) =
      F2 * z - z ^ 2 * (F2 / z - (μ + 1 / 2) * (μ + 3 / 2) / z ^ 2 * J0) := by
    have h1' : ((μ + 1) ^ 2 - ν ^ 2) * F2 * J0 = (μ + 1 / 2) * (μ + 3 / 2) * F0 * J0 := by
      linear_combination -J0 * hrec
    field_simp [hF0, hz]
    linarith
  apply mul_left_cancel₀ hden; apply mul_left_cancel₀ hF2
  calc
    F2 * (((μ + 1) ^ 2 - ν ^ 2) * (J0 / F0))
      = ((μ + 1) ^ 2 - ν ^ 2) * (F2 * (J0 / F0)) := by ring
    _ = F2 * z - z ^ 2 * (F2 / z - (μ + 1 / 2) * (μ + 3 / 2) / z ^ 2 * J0) := h1
    _ = F2 * (((μ + 1) ^ 2 - ν ^ 2) *
          (z / ((μ + 1) ^ 2 - ν ^ 2) -
            z ^ 2 / ((μ + 1) ^ 2 - ν ^ 2) *
              ((F2 / z - (μ + 1 / 2) * (μ + 3 / 2) / z ^ 2 * J0) / F2))) := by
        field_simp [hF2, hden]

private lemma integral_sin_lommelKernel_partial_sum {μ ν z : ℝ} (hμ : |ν| < μ)
    (hμ_half : 1 / 2 < μ) (hz : z ≠ 0) (K : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t) / z =
      (∑ k ∈ range (K + 1), lommelSeriesTerm μ ν z k) -
        z * lommelSeriesTerm μ ν z K *
          ∫ t in (0 : ℝ)..1,
            Real.sin (z * t) * lommelKernel (μ + 2 * ((K + 1 : ℕ) : ℝ)) ν t := by
  have hμν_of : ∀ m : ℝ, |ν| < m → ∀ j : ℕ, (m + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun m hm j =>
    sq_ne_sq_of_abs_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])
  induction K with
  | zero =>
    rw [range_one, sum_singleton, lommelSeriesTerm_zero, zero_add, Nat.cast_one, mul_one,
      integral_sin_lommelKernel_step_two (by linarith) (hμν_of μ hμ) hz]
    field_simp [hz]
  | succ K ih =>
    have hμK : |ν| < μ + 2 * ((K + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]
    have hstep := integral_sin_lommelKernel_step_two
      (by linarith [Nat.cast_nonneg (α := ℝ) (K + 1)]) (hμν_of _ hμK) hz
    have hrec : lommelSeriesTerm μ ν z (K + 1) =
        lommelSeriesTerm μ ν z K * (-z ^ 2 / lommelDenomFactor μ ν (K + 1)) := by
      rw [lommelSeriesTerm_def, lommelSeriesTerm_def, lommelDenomProd_succ, pow_succ, mul_add,
        pow_add, div_mul_div_comm]; congr 1; ring
    rw [ih, sum_range_succ (lommelSeriesTerm μ ν z) (K + 1), hstep,
      show (μ + 2 * ((K + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2 = lommelDenomFactor μ ν (K + 1) by
        rw [lommelDenomFactor_def],
      show μ + 2 * ((K + 1 : ℕ) : ℝ) + 2 = μ + 2 * ((K + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
      hrec]; ring

private lemma lommelS_eq_integral_lommelKernel_of_abs_lt {μ ν z : ℝ} (hμ : |ν| < μ)
    (hμ_half : 1 / 2 < μ) (hz : 0 < z) :
    lommelS μ ν z = z ^ μ * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t := by
  have hcore : lommelCore μ ν z =
      (∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t) / z := by
    have hshift : Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), lommelSeriesTerm μ ν z k)
        atTop (𝓝 (lommelCore μ ν z)) := by
      rw [lommelCore_def]
      exact (summable_lommelSeriesTerm μ ν z).hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)
    have hrem : Tendsto (fun K : ℕ =>
        z * lommelSeriesTerm μ ν z K *
          ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel (μ + 2 * ((K + 1 : ℕ) : ℝ)) ν t)
        atTop (𝓝 0) := by
      have hterm0 : Tendsto (fun K : ℕ => |z| * ‖lommelSeriesTerm μ ν z K‖) atTop (𝓝 0) := by
        simpa using ((summable_lommelSeriesTerm μ ν z).tendsto_atTop_zero.norm).const_mul |z|
      refine squeeze_zero_norm (fun K => ?_) hterm0
      rw [norm_mul, norm_mul, Real.norm_eq_abs z]
      refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg z) (norm_nonneg _)) ?_
      have hμK : |ν| + 1 < μ + 2 * ((K + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast Nat.succ_pos K
        linarith
      have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖Real.sin (z * t) * lommelKernel (μ + 2 * ((K + 1 : ℕ) : ℝ)) ν t‖ ≤ 1 := by
        rw [Set.uIoc_of_le zero_le_one]; intro t ⟨ht0, ht1⟩
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (lommelKernel_nonneg (by linarith) ht0.le ht1)]
        nlinarith [Real.abs_sin_le_one (z * t), abs_nonneg (Real.sin (z * t)),
          lommelKernel_nonneg (by linarith : |ν| < μ + 2 * ((K + 1 : ℕ) : ℝ)) ht0.le ht1,
          lommelKernel_le_one hμK ht0.le ht1]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlim := hshift.sub hrem; rw [sub_zero] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds
      (hlim.congr fun K => (integral_sin_lommelKernel_partial_sum hμ hμ_half hz.ne' K).symm)).symm
  rw [lommelS_def, hcore, Real.rpow_add_one hz.ne', mul_assoc, mul_div_cancel₀ _ hz.ne']

/-- **Section 2, Eq. (6)**: Integral representation of the Lommel function
$s_{\mu,\nu}(z)$ in terms of the hypergeometric kernel $f_{\mu,\nu}(t)$ for all $\mu > -1/2$
with $(\mu + 2j + 1)^2 \ne \nu^2$:
$$s_{\mu,\nu}(z) = z^\mu \int_0^1 \sin(zt) f_{\mu,\nu}(t)\,dt.$$ -/
theorem lommelS_eq_integral_lommelKernel {μ ν z : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (hz : 0 < z) :
    lommelS μ ν z = z ^ μ * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t := by
  have hind : ∀ K : ℕ, ∀ μ : ℝ, -1 / 2 < μ →
      (∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) →
      |ν| < μ + 2 * (K : ℝ) → 1 / 2 < μ + 2 * (K : ℝ) →
      lommelS μ ν z = z ^ μ * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t := by
    intro K
    induction K with
    | zero =>
      intro μ _ _ hlt1 hlt2
      exact lommelS_eq_integral_lommelKernel_of_abs_lt
        (by simpa using hlt1) (by simpa using hlt2) hz
    | succ K ih =>
      intro μ hμ_gt hμν' hlt1 hlt2
      have hμν2 : ∀ j : ℕ, (μ + 2 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j => by
        simpa [show μ + 2 + 2 * (j : ℝ) + 1 = μ + 2 * ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
          using hμν' (j + 1)
      have hIH := ih (μ + 2) (by linarith) hμν2 (by push_cast at hlt1; linarith)
        (by push_cast at hlt2; linarith)
      have h0 : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
        have h := hμν' 0; simp only [Nat.cast_zero, mul_zero, add_zero] at h
        exact sub_ne_zero.mpr h
      have hS := lommelS_add_two_left hz h0
      have hI := integral_sin_lommelKernel_step_two hμ_gt hμν' hz.ne'
      have hz1 : z ^ (μ + 1) = z ^ μ * z := Real.rpow_add_one hz.ne' μ
      have hz2 : z ^ (μ + 2) = z ^ μ * z ^ 2 := by
        rw [Real.rpow_add hz, Real.rpow_two]
      apply mul_left_cancel₀ h0
      rw [hIH, hz2] at hS
      rw [hI]
      have hcomb : ((μ + 1) ^ 2 - ν ^ 2) * lommelS μ ν z =
          z ^ μ * z - z ^ μ * z ^ 2 *
            ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel (μ + 2) ν t := by
        rw [← hz1]; linarith
      rw [hcomb]; field_simp [h0]
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((|ν| - μ) / 2) ((1 / 2 - μ) / 2))
  exact hind K μ hμ hμν (by linarith [le_max_left ((|ν| - μ) / 2) ((1 / 2 - μ) / 2)])
    (by linarith [le_max_right ((|ν| - μ) / 2) ((1 / 2 - μ) / 2)])

/-- **Section 2, Eq. (9)**: Cosine integral representation of $s_{\mu,\nu}(z)$
for all $\mu > -1/2$ with $(\mu + 2j + 1)^2, (\mu + 2j + 2)^2 \ne \nu^2$:
$$s_{\mu,\nu}(z) = \frac{a_{\mu+2,\nu}}{(\mu+1)^2-\nu^2} z^{\mu+1}
  \int_0^1 \cos(zt) f_{\mu+1,\nu}(t)\,dt.$$ -/
theorem lommelS_eq_integral_cos_lommelKernel {μ ν z : ℝ} (hμ : -1 / 2 < μ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2)
    (hμν1 : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 2) ^ 2 ≠ ν ^ 2) (hz : 0 < z) :
    lommelS μ ν z =
      lommelA (μ + 2) ν / ((μ + 1) ^ 2 - ν ^ 2) * z ^ (μ + 1) *
        ∫ t in (0 : ℝ)..1, Real.cos (z * t) * lommelKernel (μ + 1) ν t := by
  have hc0 : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc1 : ∀ n : ℕ, (μ + 1 + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hμν_shift : ∀ j : ℕ, (μ + 1 + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2 := fun j => by
    simpa [show μ + 1 + 2 * (j : ℝ) + 1 = μ + 2 * (j : ℝ) + 2 by ring] using hμν1 j
  have hF0 : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) ≠ 0 :=
    ordinaryHypergeometric_eval_half_ne_zero hc0 hμν
  have hF1 : ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 + 1 / 2) (1 / 2 : ℝ) ≠ 0 :=
    ordinaryHypergeometric_eval_half_ne_zero hc1 hμν_shift
  have hden : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
    have h0 := hμν 0; simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    exact sub_ne_zero.mpr h0
  have hratio : (μ + 1 / 2) *
      (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ) /
        ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 + 1 / 2) (1 / 2 : ℝ)) = lommelA (μ + 1) ν := by
    have h := lommelKernel_norm_ratio (μ := μ + 1) (ν := ν)
      (fun n h => hc0 n (by linarith))
      hμν_shift
      (fun j => by simpa [show μ + 1 + 2 * (j : ℝ) = μ + 2 * (j : ℝ) + 1 by ring] using hμν j)
    rw [show μ + 1 - 1 / 2 = μ + 1 / 2 by ring] at h; exact h
  have hcos : ∫ t in (0 : ℝ)..1, Real.cos (z * t) * lommelKernel (μ + 1) ν t =
      (lommelA (μ + 1) ν / z) * ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t := by
    rw [integral_mul_lommelKernel_eq_div (fun t => Real.cos (z * t)) (μ + 1) ν,
      integral_mul_lommelKernel_eq_div (fun t => Real.sin (z * t)) μ ν,
      integral_cos_unnormLommelKernel_add_one hμ hz.ne', ← hratio]
    set F0 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)
    set F1 := ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 + 1 / 2) (1 / 2 : ℝ)
    field_simp [hF0, hF1, hz.ne']
  have hAprod : lommelA (μ + 2) ν * lommelA (μ + 1) ν = (μ + 1) ^ 2 - ν ^ 2 := by
    rw [show μ + 2 = (μ + 1) + 1 by ring]
    exact lommelA_add_one_mul_lommelA
      (fun h => hden (by nlinarith))
      (fun h => hden (by nlinarith))
      (gamma_add_one_add_div_two_ne_zero hμν_shift)
      (gamma_add_one_sub_div_two_ne_zero hμν_shift)
      (gamma_add_one_add_div_two_ne_zero hμν)
      (gamma_add_one_sub_div_two_ne_zero hμν)
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz, hcos, Real.rpow_add_one hz.ne']
  set I := ∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ ν t
  calc
    z ^ μ * I = ((lommelA (μ + 2) ν * lommelA (μ + 1) ν) / ((μ + 1) ^ 2 - ν ^ 2)) *
        (z ^ μ * I) := by rw [hAprod, div_self hden, one_mul]
    _ = lommelA (μ + 2) ν / ((μ + 1) ^ 2 - ν ^ 2) * (z ^ μ * z) *
        (lommelA (μ + 1) ν / z * I) := by field_simp [hz.ne', hden]

/-! ## Section 2.5: Special cases Eq. (11) and Eqs. (64)–(66) -/

private lemma ordinaryHypergeometric_zero_right (a c x : ℝ) : ₂F₁ a 0 c x = 1 := by
  rw [ordinaryHypergeometric_symm, show (0 : ℝ) = -((0 : ℕ) : ℝ) by simp,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0]
  simp [ordinaryHypergeometricCoefficient]

/-- For $\nu = 1/2$, the hypergeometric kernel collapses to $(1 - t)^{\mu - 1/2}$. -/
theorem lommelKernel_half_right (μ t : ℝ) :
    lommelKernel μ (1 / 2) t = (1 - t) ^ (μ - 1 / 2) := by
  rw [lommelKernel_def, sub_self, ordinaryHypergeometric_zero_right,
    ordinaryHypergeometric_zero_right, div_one, mul_one]

/-- **Section 3, Eq. (11)**: Integral representation for $s_{\mu,1/2}(z)$
for $\mu > -1/2$ and $z > 0$:
$$s_{\mu,1/2}(z) = z^\mu \int_0^1 (1 - t)^{\mu - 1/2} \sin(zt)\,dt.$$ -/
theorem lommelS_half_right {μ z : ℝ} (hμ : -1 / 2 < μ) (hz : 0 < z) :
    lommelS μ (1 / 2) z =
      z ^ μ * ∫ t in (0 : ℝ)..1, (1 - t) ^ (μ - 1 / 2) * Real.sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (1 / 2 : ℝ) ^ 2 := fun j =>
    sq_ne_sq_of_abs_lt (by rw [abs_of_pos (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz]
  congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
  rw [lommelKernel_half_right, mul_comm]

private lemma ordinaryHypergeometric_self_eq {μ x : ℝ} (hμ : -1 / 2 < μ) (hx : |x| < 1) :
    ₂F₁ (1 / 2 + μ) (1 / 2 - μ) (μ + 1 / 2) x = (1 - x) ^ (μ - 1 / 2) := by
  have hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.ordinaryHypergeometric_euler_transform (1 / 2 + μ) (1 / 2 - μ) hc hx,
    show μ + 1 / 2 - (1 / 2 + μ) - (1 / 2 - μ) = μ - 1 / 2 by ring,
    show μ + 1 / 2 - (1 / 2 + μ) = 0 by ring,
    ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_right, mul_one]

/-- **Section 5, Eq. (64) kernel identity**: for $\nu = \mu$, $\mu > -1/2$,
and $t \in [0, 1)$, $f_{\mu,\mu}(t) = (1 - t^2)^{\mu - 1/2}$. -/
theorem lommelKernel_self {μ t : ℝ} (hμ : -1 / 2 < μ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    lommelKernel μ μ t = (1 - t ^ 2) ^ (μ - 1 / 2) := by
  have hx : |(1 - t) / 2| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  rw [lommelKernel_def, ordinaryHypergeometric_self_eq hμ hx,
    ordinaryHypergeometric_self_eq hμ (by norm_num), show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.div_rpow (by linarith) (by norm_num),
    show (1 + t) / 2 / (1 / 2) = 1 + t by ring, ← Real.mul_rpow (by linarith) (by linarith),
    show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- **Section 5, Eq. (64)**: Integral representation for $s_{\mu,\mu}(z)$:
$$s_{\mu,\mu}(z) = z^\mu \int_0^1 (1 - t^2)^{\mu - 1/2} \sin(zt)\,dt.$$ -/
theorem lommelS_self_eq_integral {μ z : ℝ} (hμ : -1 / 2 < μ) (hz : 0 < z) :
    lommelS μ μ z = z ^ μ * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * Real.sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ μ ^ 2 := fun j h => by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hfac : (2 * (j : ℝ) + 1) * (2 * μ + 2 * (j : ℝ) + 1) = 0 := by linear_combination h
    nlinarith
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz]
  congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  rw [lommelKernel_self hμ ht.1.le (lt_of_le_of_ne ht.2 ht1), mul_comm]

private lemma lommelKernel_euler_poly_ratio {μ ν t D : ℝ} (P : ℝ → ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hD : D ≠ 0) (hP0 : P 0 = 1)
    (hpoly : ∀ x : ℝ, |x| < 1 →
      ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) x =
        (1 - x) ^ (μ - 1 / 2) * (P (1 - 2 * x) / D)) :
    lommelKernel μ ν t = (1 - t ^ 2) ^ (μ - 1 / 2) * P t := by
  have hx : |(1 - t) / 2| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hr1 : (1 / 2 : ℝ) ^ (μ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [lommelKernel_def, hpoly ((1 - t) / 2) hx, hpoly (1 / 2) (by norm_num),
    show (1 : ℝ) - 2 * ((1 - t) / 2) = t by ring, show (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 by ring, hP0,
    show 1 - (1 - t) / 2 = (1 + t) / 2 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    show (((1 + t) / 2) ^ (μ - 1 / 2) * (P t / D)) / ((1 / 2 : ℝ) ^ (μ - 1 / 2) * (1 / D)) =
      (((1 + t) / 2) ^ (μ - 1 / 2) / (1 / 2 : ℝ) ^ (μ - 1 / 2)) * P t by field_simp [hr1, hD],
    ← mul_assoc, ← Real.div_rpow (by linarith) (by norm_num),
    show (1 + t) / 2 / (1 / 2) = 1 + t by ring, ← Real.mul_rpow (by linarith) (by linarith),
    show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]

/-- **Section 5, Eq. (65) kernel identity**: for $\nu = \mu + 2$ and
$t \in [0, 1)$, $f_{\mu,\mu+2}(t) = (1 - t^2)^{\mu - 1/2} (1 - 2(\mu + 1) t^2)$. -/
theorem lommelKernel_add_two {μ t : ℝ} (hμ : -1 / 2 < μ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    lommelKernel μ (μ + 2) t = (1 - t ^ 2) ^ (μ - 1 / 2) * (1 - 2 * (μ + 1) * t ^ 2) := by
  have hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2m1 : -(2 * μ + 1) ≠ 0 := by linarith
  refine lommelKernel_euler_poly_ratio (fun s => 1 - 2 * (μ + 1) * s ^ 2) ht0 ht1 h2m1 (by ring)
    fun x hx => ?_
  rw [Real.ordinaryHypergeometric_euler_transform _ _ hc hx,
    show μ + 1 / 2 - (1 / 2 + (μ + 2)) - (1 / 2 - (μ + 2)) = μ - 1 / 2 by ring,
    show μ + 1 / 2 - (1 / 2 + (μ + 2)) = -((2 : ℕ) : ℝ) by push_cast; ring,
    show μ + 1 / 2 - (1 / 2 - (μ + 2)) = 2 * μ + 2 by ring,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 2]
  congr 1; generalize hc_def : μ + 1 / 2 = c
  have hc_pos : 0 < c := by linarith
  have hμc : μ = c - 1 / 2 := by linarith
  rw [hμc, show 2 * (c - 1 / 2) + 1 = 2 * c by ring]
  simp only [sum_range_succ, range_one, sum_singleton, Nat.choose, ascPochhammer_zero, eval_one,
    ascPochhammer_succ_eval, Nat.cast_zero, Nat.cast_one]
  field_simp; ring

/-- Kernel integral evaluation for $\nu = \mu + 2$ (Section 5, Eq. (65)). -/
theorem integral_sin_lommelKernel_add_two {μ : ℝ} (hμ : -1 / 2 < μ) (z : ℝ) :
    z ^ μ * (∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ (μ + 2) t) =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (μ - 1 / 2) * (1 - 2 * (μ + 1) * t ^ 2) * Real.sin (z * t) := by
  congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  rw [lommelKernel_add_two hμ ht.1.le (lt_of_le_of_ne ht.2 ht1), mul_comm]

/-- **Section 5, Eq. (65)**: Integral representation for $s_{\mu,\mu+2}(z)$:
$$s_{\mu,\mu+2}(z)
  = z^\mu \int_0^1 (1 - t^2)^{\mu - 1/2} (1 - 2(\mu + 1)t^2) \sin(zt)\,dt.$$ -/
theorem lommelS_add_two_eq_integral {μ z : ℝ} (hμ : -1 / 2 < μ) (hz : 0 < z) :
    lommelS μ (μ + 2) z =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (μ - 1 / 2) * (1 - 2 * (μ + 1) * t ^ 2) * Real.sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (μ + 2) ^ 2 := fun j h => by
    have hfac : (2 * (j : ℝ) - 1) * (2 * μ + 2 * (j : ℝ) + 3) = 0 := by linear_combination h
    have hpos : 0 < 2 * μ + 2 * (j : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rcases mul_eq_zero.mp hfac with hj | h2
    · cases j with
      | zero => norm_num at hj
      | succ k => push_cast at hj; linarith [Nat.cast_nonneg (α := ℝ) k]
    · linarith
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz, integral_sin_lommelKernel_add_two hμ z]

/-- **Section 5, Eq. (66) kernel identity**: for $\nu = \mu + 4$ and
$t \in [0, 1)$,
$f_{\mu,\mu+4}(t) = (1 - t^2)^{\mu - 1/2} (1 - 4(\mu + 2)t^2 + \frac{4}{3}(\mu + 2)(\mu + 3)t^4)$.
-/
theorem lommelKernel_add_four {μ t : ℝ} (hμ : -1 / 2 < μ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    lommelKernel μ (μ + 4) t =
      (1 - t ^ 2) ^ (μ - 1 / 2) *
        (1 - 4 * (μ + 2) * t ^ 2 + 4 / 3 * (μ + 2) * (μ + 3) * t ^ 4) := by
  have hc : ∀ n : ℕ, (μ + 1 / 2) + (n : ℝ) ≠ 0 := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2m1 : 2 * μ + 1 ≠ 0 := by linarith
  have h2m3 : 2 * μ + 3 ≠ 0 := by linarith
  have hD : (2 * μ + 1) * (2 * μ + 3) / 3 ≠ 0 := div_ne_zero (mul_ne_zero h2m1 h2m3) (by norm_num)
  refine lommelKernel_euler_poly_ratio
    (fun s => 1 - 4 * (μ + 2) * s ^ 2 + 4 / 3 * (μ + 2) * (μ + 3) * s ^ 4) ht0 ht1 hD (by ring)
    fun x hx => ?_
  rw [Real.ordinaryHypergeometric_euler_transform _ _ hc hx,
    show μ + 1 / 2 - (1 / 2 + (μ + 4)) - (1 / 2 - (μ + 4)) = μ - 1 / 2 by ring,
    show μ + 1 / 2 - (1 / 2 + (μ + 4)) = -((4 : ℕ) : ℝ) by push_cast; ring,
    show μ + 1 / 2 - (1 / 2 - (μ + 4)) = 2 * μ + 4 by ring,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose 4]
  congr 1; generalize hc_def : μ + 1 / 2 = c
  have hc_pos : 0 < c := by linarith
  have hμc : μ = c - 1 / 2 := by linarith
  rw [hμc, show 2 * (c - 1 / 2) + 1 = 2 * c by ring, show 2 * (c - 1 / 2) + 3 = 2 * c + 2 by ring]
  simp only [sum_range_succ, range_one, sum_singleton, Nat.choose, ascPochhammer_zero, eval_one,
    ascPochhammer_succ_eval, Nat.cast_zero, Nat.cast_one, Nat.cast_add]
  field_simp; ring

/-- Kernel integral evaluation for $\nu = \mu + 4$ (Section 5, Eq. (66)). -/
theorem integral_sin_lommelKernel_add_four {μ : ℝ} (hμ : -1 / 2 < μ) (z : ℝ) :
    z ^ μ * (∫ t in (0 : ℝ)..1, Real.sin (z * t) * lommelKernel μ (μ + 4) t) =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (μ - 1 / 2) *
          (1 - 4 * (μ + 2) * t ^ 2 + 4 / 3 * (μ + 2) * (μ + 3) * t ^ 4) * Real.sin (z * t) := by
  congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  rw [lommelKernel_add_four hμ ht.1.le (lt_of_le_of_ne ht.2 ht1), mul_comm]

/-- **Section 5, Eq. (66)**: Integral representation for $s_{\mu,\mu+4}(z)$:
$$s_{\mu,\mu+4}(z)
  = z^\mu \int_0^1 (1 - t^2)^{\mu - 1/2}
    \left(1 - 4(\mu + 2)t^2 + \frac{4}{3}(\mu + 2)(\mu + 3)t^4\right) \sin(zt)\,dt.$$ -/
theorem lommelS_add_four_eq_integral {μ z : ℝ} (hμ : -1 / 2 < μ) (hz : 0 < z) :
    lommelS μ (μ + 4) z =
      z ^ μ * ∫ t in (0 : ℝ)..1,
        (1 - t ^ 2) ^ (μ - 1 / 2) *
          (1 - 4 * (μ + 2) * t ^ 2 + 4 / 3 * (μ + 2) * (μ + 3) * t ^ 4) * Real.sin (z * t) := by
  have hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (μ + 4) ^ 2 := fun j h => by
    have hfac : (2 * (j : ℝ) - 3) * (2 * μ + 2 * (j : ℝ) + 5) = 0 := by linear_combination h
    have hpos : 0 < 2 * μ + 2 * (j : ℝ) + 5 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rcases mul_eq_zero.mp hfac with hj | h2
    · rcases j with _ | _ | k
      · norm_num at hj
      · norm_num at hj
      · push_cast at hj; linarith [Nat.cast_nonneg (α := ℝ) k]
    · linarith
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz, integral_sin_lommelKernel_add_four hμ z]

end Papers.arxiv_2406_19359
end
end
