module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.EsseenSmoothing

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Section 6 (Part 1b): Sharp Berry–Esseen Theorem (`thm:be`, `two-sided-nonadaptive.tex:84-93`)

Building on `EsseenSmoothing.lean`, this module proves Feller's symmetrized characteristic-function
bound, the normalized and general centered $O(\kappa / (\sum_j \sigma_j^2)^{3/2})$ Berry–Esseen
inequality (`berry_esseen_centered`), and the shifted-mean corollary (`berry_esseen`, `thm:be`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2410_17958

/-- Lower-moment integrability from finite third absolute moment on a probability space. -/
private theorem integrable_moments_of_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ |x|) μ ∧
    Integrable (fun x : ℝ ↦ x) μ ∧
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  have hdom : Integrable (fun x : ℝ ↦ 1 + |x| ^ 3) μ := (integrable_const 1).add h3
  have h1_pt : ∀ x : ℝ, |x| ≤ 1 + |x| ^ 3 := fun x ↦ by
    rcases le_or_gt |x| 1 with h | h
    · linarith [pow_nonneg (abs_nonneg x) 3]
    · have : |x| ≤ |x| ^ 3 := by
        have h2 : 1 ≤ |x| ^ 2 := by nlinarith
        calc |x| = |x| * 1 := (mul_one _).symm
          _ ≤ |x| * |x| ^ 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
          _ = |x| ^ 3 := by ring
      linarith
  have h2_pt : ∀ x : ℝ, x ^ 2 ≤ 1 + |x| ^ 3 := fun x ↦ by
    rw [← sq_abs]
    rcases le_or_gt |x| 1 with h | h
    · have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
      linarith [pow_nonneg (abs_nonneg x) 3]
    · have : |x| ^ 2 ≤ |x| ^ 3 := by
        calc |x| ^ 2 = |x| ^ 2 * 1 := (mul_one _).symm
          _ ≤ |x| ^ 2 * |x| := mul_le_mul_of_nonneg_left h.le (sq_nonneg _)
          _ = |x| ^ 3 := by ring
      linarith
  have hi_abs : Integrable (fun x : ℝ ↦ |x|) μ :=
    hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact h1_pt x)
  have hi_id : Integrable (fun x : ℝ ↦ x) μ :=
    hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact h1_pt x)
  have hi_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; exact h2_pt x)
  exact ⟨hi_abs, hi_id, hi_sq⟩

/-- Lyapunov inequality $\mathbb{E}[X^2] \le \mathbb{E}[|X|^3]^{2/3}$ via Young's inequality. -/
private theorem sq_moment_le_rpow_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    ∫ x, x ^ 2 ∂μ ≤ (∫ x, |x| ^ 3 ∂μ) ^ (2 / 3 : ℝ) := by
  have ⟨_, _, h2⟩ := integrable_moments_of_cube h3
  set β : ℝ := ∫ x, |x| ^ 3 ∂μ
  have hβ_nn : 0 ≤ β := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 3
  rcases hβ_nn.eq_or_lt' with hβ0 | hβ_pos
  · dsimp only [β] at hβ0
    have hae0 : (fun x : ℝ ↦ |x| ^ 3) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ pow_nonneg (abs_nonneg x) 3) h3).1
        hβ0
    have hsq0 : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae0.mono fun x hx ↦ by
      dsimp at hx ⊢
      have hx0 : |x| = 0 := eq_zero_of_pow_eq_zero hx
      simp [abs_eq_zero.1 hx0]
    dsimp only [β]
    rw [integral_congr_ae hsq0, integral_zero, hβ0, Real.zero_rpow (by norm_num)]
  · set c : ℝ := β ^ (1 / 3 : ℝ)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hβ_pos _
    have hc3 : c ^ 3 = β := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hβ_nn]
      norm_num
    have hc2 : c ^ 2 = β ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hβ_nn]
      norm_num
    have hyoung : ∀ x : ℝ, x ^ 2 / c ^ 2 ≤ (2 / 3) * (|x| ^ 3 / c ^ 3) + 1 / 3 := fun x ↦ by
      set s : ℝ := |x| / c
      have hs_nn : 0 ≤ s := div_nonneg (abs_nonneg x) hc_pos.le
      have hpoly : 0 ≤ (s - 1) ^ 2 * (2 * s + 1) := by positivity
      have hsq_s : s ^ 2 = x ^ 2 / c ^ 2 := by dsimp [s]; rw [div_pow, sq_abs]
      have hcub_s : s ^ 3 = |x| ^ 3 / c ^ 3 := by dsimp [s]; rw [div_pow]
      nlinarith
    have hint_lhs : Integrable (fun x : ℝ ↦ x ^ 2 / c ^ 2) μ := h2.div_const _
    have hint_rhs : Integrable (fun x : ℝ ↦ (2 / 3) * (|x| ^ 3 / c ^ 3) + 1 / 3) μ :=
      ((h3.div_const _).const_mul _).add (integrable_const _)
    have hle := integral_mono hint_lhs hint_rhs hyoung
    rw [integral_div, integral_add ((h3.div_const _).const_mul _) (integrable_const _),
      integral_const_mul, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hc3, div_self hβ_pos.ne'] at hle
    have h1 : ∫ x, x ^ 2 ∂μ ≤ c ^ 2 := by
      exact (div_le_one (sq_pos_of_pos hc_pos)).1 (by linarith)
    rwa [← hc2]

/-- **Feller's symmetrized characteristic-function bound**: for any centered $L^3$ probability
measure $\mu$ on $\mathbb{R}$ and any $t \in \mathbb{R}$,
$\|\varphi_\mu(t)\| \le \exp(-\frac{1}{2}\sigma^2 t^2 + \frac{2}{3}\beta |t|^3)$. -/
private theorem norm_charFun_le_exp_feller {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (t : ℝ) :
    ‖charFun μ t‖ ≤
      Real.exp (-(1 / 2) * (∫ x, x ^ 2 ∂μ) * t ^ 2 +
        (2 / 3) * (∫ x, |x| ^ 3 ∂μ) * |t| ^ 3) := by
  have ⟨h1_abs, h1_id, h2_sq⟩ := integrable_moments_of_cube h3
  set σ_sq : ℝ := ∫ x, x ^ 2 ∂μ
  set β : ℝ := ∫ x, |x| ^ 3 ∂μ
  -- Express `‖charFun μ t‖ ^ 2 = ∫ p, cos(t * (p.1 - p.2)) ∂(μ.prod μ)`
  have hint_cexp : Integrable (fun a : ℝ ↦ Complex.exp ((t * a : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
      have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I])
  have hre : (charFun μ t).re = ∫ a, Real.cos (t * a) ∂μ := by
    rw [charFun_apply_real]
    refine (Complex.reCLM.integral_comp_comm hint_cexp).symm.trans
      (integral_congr_ae (ae_of_all _ fun a ↦ ?_))
    dsimp only
    have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [Complex.reCLM_apply, this, Complex.exp_ofReal_mul_I_re]
  have him : (charFun μ t).im = ∫ a, Real.sin (t * a) ∂μ := by
    rw [charFun_apply_real]
    refine (Complex.imCLM.integral_comp_comm hint_cexp).symm.trans
      (integral_congr_ae (ae_of_all _ fun a ↦ ?_))
    dsimp only
    have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [Complex.imCLM_apply, this, Complex.exp_ofReal_mul_I_im]
  have hcos_int : Integrable (fun a : ℝ ↦ Real.cos (t * a)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun a : ℝ ↦ Real.sin (t * a)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hsq_eq : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, sq, sq,
      ← integral_prod_mul (μ := μ) (ν := μ) (fun a ↦ Real.cos (t * a)) (fun b ↦ Real.cos (t * b)),
      ← integral_prod_mul (μ := μ) (ν := μ) (fun a ↦ Real.sin (t * a)) (fun b ↦ Real.sin (t * b)),
      ← integral_add (hcos_int.mul_prod hcos_int) (hsin_int.mul_prod hsin_int)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp
    rw [← Real.cos_sub, mul_sub]
  -- Pointwise cubic upper bound on `cos(t * (p.1 - p.2))`
  have hpt : ∀ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ≤
      1 - (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) +
        (2 * |t| ^ 3 / 3) * (|p.1| ^ 3 + |p.2| ^ 3) := fun p ↦ by
    have hc := cos_upper_cubic (t * (p.1 - p.2))
    have habs_diff : |p.1 - p.2| ^ 3 ≤ 4 * (|p.1| ^ 3 + |p.2| ^ 3) := by
      have hle : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub p.1 p.2
      have hp3 : |p.1 - p.2| ^ 3 ≤ (|p.1| + |p.2|) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 3
      have h4 : (|p.1| + |p.2|) ^ 3 ≤ 4 * (|p.1| ^ 3 + |p.2| ^ 3) := by
        have : 0 ≤ 3 * (|p.1| - |p.2|) ^ 2 * (|p.1| + |p.2|) := by positivity
        linarith
      exact hp3.trans h4
    have hmul3 : |t * (p.1 - p.2)| ^ 3 / 6 ≤ (2 * |t| ^ 3 / 3) * (|p.1| ^ 3 + |p.2| ^ 3) := by
      rw [abs_mul, mul_pow]
      have := mul_le_mul_of_nonneg_left habs_diff (pow_nonneg (abs_nonneg t) 3)
      linarith
    have hsq_expand : (t * (p.1 - p.2)) ^ 2 / 2 =
        (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) := by ring
    linarith
  -- Integrate RHS over `μ.prod μ`
  have hi_cos_diff : Integrable (fun p : ℝ × ℝ ↦ Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hi_p1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := by
    simpa [mul_one] using h2_sq.mul_prod (integrable_const (1 : ℝ))
  have hi_p2_sq : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod h2_sq
  have hi_p12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) :=
    h1_id.mul_prod h1_id
  have hi_c1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := by
    simpa [mul_one] using h3.mul_prod (integrable_const (1 : ℝ))
  have hi_c2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod h3
  have hi_quad : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) (μ.prod μ) :=
    (hi_p1_sq.sub (hi_p12.const_mul 2)).add hi_p2_sq
  have hi_rhs : Integrable (fun p : ℝ × ℝ ↦
      1 - (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) +
        (2 * |t| ^ 3 / 3) * (|p.1| ^ 3 + |p.2| ^ 3)) (μ.prod μ) :=
    ((integrable_const 1).sub (hi_quad.const_mul _)).add ((hi_c1.add hi_c2).const_mul _)
  have hub_int := integral_mono hi_cos_diff hi_rhs hpt
  have hp1_sq_val : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = σ_sq := by
    simpa [mul_one] using
      integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2) (fun _ ↦ (1 : ℝ))
  have hp2_sq_val : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = σ_sq := by
    simpa [one_mul] using
      integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2)
  have hc1_val : ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = β := by
    simpa [mul_one] using
      integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ |x| ^ 3) (fun _ ↦ (1 : ℝ))
  have hc2_val : ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = β := by
    simpa [one_mul] using
      integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun x : ℝ ↦ |x| ^ 3)
  have hrhs_val : ∫ p : ℝ × ℝ,
      (1 - (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) +
        (2 * |t| ^ 3 / 3) * (|p.1| ^ 3 + |p.2| ^ 3)) ∂(μ.prod μ) =
      1 - σ_sq * t ^ 2 + (4 / 3) * β * |t| ^ 3 := by
    have h1 := integral_add (μ := μ.prod μ)
      (f := fun p : ℝ × ℝ ↦ 1 - (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2))
      (g := fun p : ℝ × ℝ ↦ (2 * |t| ^ 3 / 3) * (|p.1| ^ 3 + |p.2| ^ 3))
      ((integrable_const 1).sub (hi_quad.const_mul _)) ((hi_c1.add hi_c2).const_mul _)
    have h2 := integral_sub (μ := μ.prod μ) (f := fun _ : ℝ × ℝ ↦ (1 : ℝ))
      (g := fun p : ℝ × ℝ ↦ (t ^ 2 / 2) * (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2))
      (integrable_const 1) (hi_quad.const_mul _)
    have h3 : ∫ p : ℝ × ℝ, (p.1 ^ 2 - 2 * (p.1 * p.2) + p.2 ^ 2) ∂(μ.prod μ) = 2 * σ_sq := by
      have ha := integral_add (μ := μ.prod μ)
        (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) (g := fun p : ℝ × ℝ ↦ p.2 ^ 2)
        (hi_p1_sq.sub (hi_p12.const_mul 2)) hi_p2_sq
      have hb := integral_sub (μ := μ.prod μ)
        (f := fun p : ℝ × ℝ ↦ p.1 ^ 2) (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2))
        hi_p1_sq (hi_p12.const_mul 2)
      rw [ha, hb, integral_const_mul, hp1_sq_val, hp2_sq_val,
        integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hmean]
      ring
    have h4 : ∫ p : ℝ × ℝ, (|p.1| ^ 3 + |p.2| ^ 3) ∂(μ.prod μ) = 2 * β := by
      have hc := integral_add (μ := μ.prod μ)
        (f := fun p : ℝ × ℝ ↦ |p.1| ^ 3) (g := fun p : ℝ × ℝ ↦ |p.2| ^ 3) hi_c1 hi_c2
      rw [hc, hc1_val, hc2_val]; ring
    rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, h3, h4]
    ring
  rw [← hsq_eq, hrhs_val] at hub_int
  have hexp_sq : ‖charFun μ t‖ ^ 2 ≤
      (Real.exp (-(1 / 2) * σ_sq * t ^ 2 + (2 / 3) * β * |t| ^ 3)) ^ 2 := by
    calc ‖charFun μ t‖ ^ 2
        ≤ 1 + (-σ_sq * t ^ 2 + (4 / 3) * β * |t| ^ 3) := by linarith
      _ ≤ Real.exp (-σ_sq * t ^ 2 + (4 / 3) * β * |t| ^ 3) := by
          linarith [Real.add_one_le_exp (-σ_sq * t ^ 2 + (4 / 3) * β * |t| ^ 3)]
      _ = (Real.exp (-(1 / 2) * σ_sq * t ^ 2 + (2 / 3) * β * |t| ^ 3)) ^ 2 := by
          conv_rhs => rw [sq, ← Real.exp_add]
          congr 1; ring
  exact le_of_sq_le_sq hexp_sq (Real.exp_pos _).le

/-- Single-factor characteristic-function approximation by `cexp (-σ^2 t^2 / 2)`. -/
private theorem norm_charFun_sub_cexp_quad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (t : ℝ) :
    ‖charFun μ t - Complex.exp (-((∫ x, x ^ 2 ∂μ : ℝ) * (t : ℂ) ^ 2 / 2))‖ ≤
      (∫ x, |x| ^ 3 ∂μ) * |t| ^ 3 / 3 +
        ((∫ x, |x| ^ 3 ∂μ) ^ (1 / 3 : ℝ) * |t|) * ((∫ x, |x| ^ 3 ∂μ) * |t| ^ 3) / 8 := by
  have ⟨_, h1_id, h2_sq⟩ := integrable_moments_of_cube h3
  set σ_sq : ℝ := ∫ x, x ^ 2 ∂μ
  set β : ℝ := ∫ x, |x| ^ 3 ∂μ
  have hσ_nn : 0 ≤ σ_sq := integral_nonneg fun x ↦ sq_nonneg x
  -- Step 1: `‖charFun μ t - (1 - σ_sq * t^2 / 2)‖ ≤ β * |t|^3 / 3`
  have hint_cexp : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
      have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I])
  have hint_c1 : Integrable (fun x : ℝ ↦ (t * x : ℂ) * Complex.I) μ := by
    have : (fun x : ℝ ↦ (t * x : ℂ) * Complex.I) =
        fun x : ℝ ↦ ((t : ℂ) * Complex.I) * (x : ℂ) := funext fun x ↦ by ring
    rw [this]; exact h1_id.ofReal.const_mul _
  have hint_c2 : Integrable (fun x : ℝ ↦ (t * x : ℂ) ^ 2 / 2) μ := by
    have : (fun x : ℝ ↦ (t * x : ℂ) ^ 2 / 2) =
        fun x : ℝ ↦ ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) := funext fun x ↦ by push_cast; ring
    rw [this]; exact h2_sq.ofReal.const_mul _
  have hquad_int_eq : ∫ x : ℝ, (1 + (t * x : ℂ) * Complex.I - (t * x : ℂ) ^ 2 / 2) ∂μ =
      1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2 := by
    have hsub := integral_sub (μ := μ)
      (f := fun x : ℝ ↦ (1 : ℂ) + (t * x : ℂ) * Complex.I)
      (g := fun x : ℝ ↦ (t * x : ℂ) ^ 2 / 2)
      ((integrable_const 1).add hint_c1) hint_c2
    have hadd := integral_add (μ := μ) (f := fun _ : ℝ ↦ (1 : ℂ))
      (g := fun x : ℝ ↦ (t * x : ℂ) * Complex.I) (integrable_const 1) hint_c1
    rw [hsub, hadd, integral_const, probReal_univ, one_smul]
    have hi1 : ∫ x : ℝ, (t * x : ℂ) * Complex.I ∂μ = 0 := by
      have : (fun x : ℝ ↦ (t * x : ℂ) * Complex.I) =
          fun x : ℝ ↦ ((t : ℂ) * Complex.I) * (x : ℂ) := funext fun x ↦ by ring
      rw [this, integral_const_mul, integral_complex_ofReal, hmean, Complex.ofReal_zero, mul_zero]
    have hi2 : ∫ x : ℝ, (t * x : ℂ) ^ 2 / 2 ∂μ = (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2 := by
      have : (fun x : ℝ ↦ (t * x : ℂ) ^ 2 / 2) =
          fun x : ℝ ↦ ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) := funext fun x ↦ by push_cast; ring
      rw [this, integral_const_mul, integral_complex_ofReal]
      dsimp [σ_sq]; ring
    rw [hi1, hi2, add_zero]
  have hstep1 : ‖charFun μ t - (1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ β * |t| ^ 3 / 3 := by
    have hquad_i : Integrable
        (fun x : ℝ ↦ (1 : ℂ) + (t * x : ℂ) * Complex.I - (t * x : ℂ) ^ 2 / 2) μ :=
      ((integrable_const 1).add hint_c1).sub hint_c2
    have hsub_i := integral_sub (μ := μ)
      (f := fun x : ℝ ↦ Complex.exp ((t * x : ℂ) * Complex.I))
      (g := fun x : ℝ ↦ (1 : ℂ) + (t * x : ℂ) * Complex.I - (t * x : ℂ) ^ 2 / 2)
      hint_cexp hquad_i
    rw [charFun_apply_real, ← hquad_int_eq, ← hsub_i]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x : ℝ,
        ‖Complex.exp ((t * x : ℂ) * Complex.I) -
          (1 + (t * x : ℂ) * Complex.I - (t * x : ℂ) ^ 2 / 2)‖ ≤
          (|t| ^ 3 / 3) * |x| ^ 3 := fun x ↦ by
      have hc := norm_cexp_sub_quad_le (t * x)
      have hsub_eq :
          Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
            (1 + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2) =
          Complex.exp ((t * x : ℂ) * Complex.I) -
            (1 + (t * x : ℂ) * Complex.I - (t * x : ℂ) ^ 2 / 2) := by
        push_cast; ring
      have hrhs_eq : |t * x| ^ 3 / 3 = (|t| ^ 3 / 3) * |x| ^ 3 := by
        rw [abs_mul, mul_pow]; ring
      rwa [hsub_eq, hrhs_eq] at hc
    refine (integral_mono (hint_cexp.sub hquad_i).norm (h3.const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul]; dsimp [β]; ring
  -- Step 2: `|(1 - u) - exp(-u)| ≤ u^2 / 2` at `u = σ_sq * t^2 / 2 ≥ 0`
  have hexp_quad : ∀ u ≥ 0, |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := fun u hu ↦ by
    have hlb : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    let g : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (Real.exp (-s) - (1 - s))
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s _ ↦ by
        have hd : HasDerivAt g (s - (1 - Real.exp (-s))) s := by
          have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          exact (((hasDerivAt_pow 2 s).div_const 2).sub
            (he.sub ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)))).congr_deriv
            (by push_cast; ring)
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-s)]
    have hub : Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
      have hle := hg_mono (mem_Ici.2 le_rfl) hu hu
      dsimp [g] at hle; simp at hle; linarith
    exact abs_le.2 ⟨by linarith [sq_nonneg u], hub⟩
  have hstep2 : ‖(1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2) -
      Complex.exp (-((σ_sq : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤
      (β ^ (1 / 3 : ℝ) * |t|) * (β * |t| ^ 3) / 8 := by
    set u : ℝ := σ_sq * t ^ 2 / 2
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hcast_eq : (1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2) -
        Complex.exp (-((σ_sq : ℂ) * (t : ℂ) ^ 2 / 2)) =
        (((1 - u) - Real.exp (-u) : ℝ) : ℂ) := by
      dsimp [u]
      rw [Complex.ofReal_sub, Complex.ofReal_exp]
      push_cast; ring
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hlyap : σ_sq ≤ β ^ (2 / 3 : ℝ) := sq_moment_le_rpow_cube h3
    have hβ_nn : 0 ≤ β := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 3
    have hσ2 : σ_sq ^ 2 ≤ β ^ (1 / 3 : ℝ) * β := by
      calc σ_sq ^ 2
          ≤ (β ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hσ_nn hlyap 2
        _ = β ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ_nn]; norm_num
        _ = β ^ (1 / 3 : ℝ) * β := by
            rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by ring, Real.rpow_add' hβ_nn (by norm_num),
              Real.rpow_one]
    calc |Real.exp (-u) - (1 - u)|
        ≤ u ^ 2 / 2 := hexp_quad u hu_nn
      _ = σ_sq ^ 2 * |t| ^ 4 / 8 := by
          dsimp [u]
          have ht4 : t ^ 4 = |t| ^ 4 := by
            calc t ^ 4 = (t ^ 2) ^ 2 := by ring
              _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |t| ^ 4 := by ring
          rw [show (σ_sq * t ^ 2 / 2) ^ 2 / 2 = σ_sq ^ 2 * t ^ 4 / 8 by ring, ht4]
      _ ≤ (β ^ (1 / 3 : ℝ) * β) * |t| ^ 4 / 8 := by gcongr
      _ = (β ^ (1 / 3 : ℝ) * |t|) * (β * |t| ^ 3) / 8 := by ring
  calc ‖charFun μ t - Complex.exp (-((σ_sq : ℂ) * (t : ℂ) ^ 2 / 2))‖
      = ‖(charFun μ t - (1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2)) +
          ((1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2) -
            Complex.exp (-((σ_sq : ℂ) * (t : ℂ) ^ 2 / 2)))‖ := by ring_nf
    _ ≤ ‖charFun μ t - (1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2)‖ +
        ‖(1 - (σ_sq : ℂ) * (t : ℂ) ^ 2 / 2) -
          Complex.exp (-((σ_sq : ℂ) * (t : ℂ) ^ 2 / 2))‖ := norm_add_le _ _
    _ ≤ β * |t| ^ 3 / 3 + (β ^ (1 / 3 : ℝ) * |t|) * (β * |t| ^ 3) / 8 :=
        add_le_add hstep1 hstep2

/-- Symmetric product-telescoping inequality on any finite index set `s`. -/
private theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) (A : ι → ℝ) (hA_nn : ∀ i ∈ s, 0 ≤ A i)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A i) (hb : ∀ i ∈ s, ‖b i‖ ≤ A i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ j ∈ s, (∏ i ∈ s.erase j, A i) * ‖a j - b j‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
        Finset.erase_insert hk]
      have hsplit : a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i =
          (∏ i ∈ s, a i) * (a k - b k) + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
      have hprod_a : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, A i := by
        rw [norm_prod]
        gcongr with i hi
        exact ha i (Finset.mem_insert_of_mem hi)
      have hbk : ‖b k‖ ≤ A k := hb k (Finset.mem_insert_self k s)
      have hAk_nn : 0 ≤ A k := hA_nn k (Finset.mem_insert_self k s)
      have hih := ih (fun i hi ↦ hA_nn i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      calc ‖a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i‖
          = ‖(∏ i ∈ s, a i) * (a k - b k) + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by
            rw [hsplit]
        _ ≤ ‖(∏ i ∈ s, a i) * (a k - b k)‖ + ‖b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ :=
            norm_add_le _ _
        _ = ‖∏ i ∈ s, a i‖ * ‖a k - b k‖ + ‖b k‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (∏ i ∈ s, A i) * ‖a k - b k‖ +
            A k * ∑ j ∈ s, (∏ i ∈ s.erase j, A i) * ‖a j - b j‖ := by
            refine add_le_add (mul_le_mul_of_nonneg_right hprod_a (norm_nonneg _)) ?_
            exact le_trans (mul_le_mul_of_nonneg_right hbk (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hih hAk_nn)
        _ = (∏ i ∈ s, A i) * ‖a k - b k‖ +
            ∑ j ∈ s, (∏ i ∈ (insert k s).erase j, A i) * ‖a j - b j‖ := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
            rw [Finset.erase_insert_of_ne hjk.symm,
              Finset.prod_insert (fun h ↦ hk (Finset.mem_of_mem_erase h)), mul_assoc]

/-- **Sharp Centered Berry–Esseen Theorem (`berry_esseen_centered`)**: for any finite family of
independent centered $L^3$ real random variables $X_j$ with positive total variance
$V = \sum_j \mathbb{E}[X_j^2] > 0$ and third-moment sum $\kappa = \sum_j \mathbb{E}[|X_j|^3]$,
for every threshold $z \in \mathbb{R}$,
$\left|\Pr[\sum_j X_j \le z] - \Pr_{g \sim N(0, V)}[g \le z]\right| \le
20536 \cdot \frac{\kappa}{V^{3/2}}$. -/
theorem berry_esseen_centered {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX_cube : ∀ j, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hV_pos : 0 < ∑ j : ι, ∫ ω, (X j ω) ^ 2 ∂P) (z : ℝ) :
    |P.real {ω | ∑ j : ι, X j ω ≤ z} -
      (gaussianReal 0 ⟨∑ j : ι, ∫ ω, (X j ω) ^ 2 ∂P, hV_pos.le⟩).real (Iic z)| ≤
      20536 * (∑ j : ι, ∫ ω, |X j ω| ^ 3 ∂P) /
        (∑ j : ι, ∫ ω, (X j ω) ^ 2 ∂P) ^ (3 / 2 : ℝ) := by
  classical
  set V : ℝ := ∑ j : ι, ∫ ω, (X j ω) ^ 2 ∂P
  set sV : ℝ := √V
  have hsV_pos : 0 < sV := Real.sqrt_pos.2 hV_pos
  have hsV_sq : sV ^ 2 = V := Real.sq_sqrt hV_pos.le
  have hsV_cube : sV ^ 3 = V ^ (3 / 2 : ℝ) := by
    dsimp [sV]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hV_pos.le]
    norm_num
  -- Normalize `Y j ω := X j ω / sV` so `∑ j, E[Y_j^2] = 1`!
  let Y : ι → Ω → ℝ := fun j ω ↦ X j ω / sV
  have hY_meas : ∀ j, AEMeasurable (Y j) P := fun j ↦ (hX_meas j).div_const sV
  have hY_indep : iIndepFun Y P :=
    hX_indep.comp (fun _ x ↦ x / sV) (fun _ ↦ measurable_id.div_const sV)
  let μY : ι → Measure ℝ := fun j ↦ P.map (Y j)
  have hμY_prob : ∀ j, IsProbabilityMeasure (μY j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hY_meas j)).2 inferInstance
  have hμY_cube : ∀ j, Integrable (fun y : ℝ ↦ |y| ^ 3) (μY j) := fun j ↦ by
    rw [integrable_map_measure (by fun_prop) (hY_meas j)]
    have heq : (fun x : ℝ ↦ |x| ^ 3) ∘ Y j = fun ω ↦ |X j ω| ^ 3 / sV ^ 3 := by
      funext ω
      dsimp [Y]
      rw [abs_div, abs_of_pos hsV_pos, div_pow]
    rw [heq]
    exact (hX_cube j).div_const _
  have hμY_mean : ∀ j, ∫ y, y ∂μY j = 0 := fun j ↦ by
    rw [integral_map (hY_meas j) (integrable_moments_of_cube (hμY_cube j)).2.1.aestronglyMeasurable]
    dsimp [Y]
    rw [integral_div, hX_mean j, zero_div]
  have hμY_var : ∀ j, ∫ y, y ^ 2 ∂μY j = (∫ ω, (X j ω) ^ 2 ∂P) / V := fun j ↦ by
    rw [integral_map (hY_meas j) (integrable_moments_of_cube (hμY_cube j)).2.2.aestronglyMeasurable]
    dsimp [Y]
    simp_rw [div_pow]
    rw [integral_div, hsV_sq]
  have hμY_m3 : ∀ j, ∫ y, |y| ^ 3 ∂μY j = (∫ ω, |X j ω| ^ 3 ∂P) / V ^ (3 / 2 : ℝ) := fun j ↦ by
    rw [integral_map (hY_meas j) (hμY_cube j).aestronglyMeasurable]
    dsimp [Y]
    simp_rw [abs_div, abs_of_pos hsV_pos, div_pow]
    rw [integral_div, hsV_cube]
  have hsum_var : ∑ j : ι, ∫ y, y ^ 2 ∂μY j = 1 := by
    simp_rw [hμY_var, ← Finset.sum_div]
    exact div_self hV_pos.ne'
  set β : ℝ := ∑ j : ι, ∫ y, |y| ^ 3 ∂μY j
  have hβ_eq : β = (∑ j : ι, ∫ ω, |X j ω| ^ 3 ∂P) / V ^ (3 / 2 : ℝ) := by
    dsimp [β]
    simp_rw [hμY_m3, ← Finset.sum_div]
  -- Relate `P[∑ X_j ≤ z] - N(0, V)(Iic z)` to `μS.real (Iic (z / sV)) - N(0, 1)(Iic (z / sV))`
  let S : Ω → ℝ := fun ω ↦ ∑ j : ι, Y j ω
  have hS_meas : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hY_meas j
  set μS : Measure ℝ := P.map S
  have hμS_prob : IsProbabilityMeasure μS :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).2 inferInstance
  set y : ℝ := z / sV
  have hP_eq : P.real {ω | ∑ j : ι, X j ω ≤ z} = μS.real (Iic y) := by
    simp only [measureReal_def, μS, Measure.map_apply_of_aemeasurable hS_meas measurableSet_Iic]
    congr 2
    ext ω
    simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, S, Y, y, ← Finset.sum_div,
      div_le_div_iff_of_pos_right hsV_pos]
  set vNN : ℝ≥0 := ⟨V, hV_pos.le⟩
  have hG_eq : (gaussianReal 0 vNN).real (Iic z) = (gaussianReal 0 1).real (Iic y) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ sV * x) = gaussianReal 0 vNN := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; change sV ^ 2 * 1 = V; rw [mul_one, hsV_sq]
    rw [← hmap, map_measureReal_apply (measurable_const_mul sV) measurableSet_Iic]
    congr 1 with u
    simp only [Set.mem_preimage, Set.mem_Iic, y, le_div_iff₀' hsV_pos]
  change |P.real {ω | ∑ j : ι, X j ω ≤ z} - (gaussianReal 0 vNN).real (Iic z)| ≤
    20536 * (∑ j : ι, ∫ ω, |X j ω| ^ 3 ∂P) / V ^ (3 / 2 : ℝ)
  rw [hP_eq, hG_eq, mul_div_assoc, ← hβ_eq]
  -- Case 1: `1 / 4 ≤ β` (`20536 * β ≥ 5134 ≥ 1`)
  rcases le_or_gt (1 / 4 : ℝ) β with hβ_big | hβ_small
  · have hdiff_le1 : |μS.real (Iic y) - (gaussianReal 0 1).real (Iic y)| ≤ 1 := by
      have h1 : 0 ≤ μS.real (Iic y) := measureReal_nonneg
      have h2 : μS.real (Iic y) ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ (gaussianReal 0 1).real (Iic y) := measureReal_nonneg
      have h4 : (gaussianReal 0 1).real (Iic y) ≤ 1 := measureReal_le_one
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  -- Case 2: `0 < β < 1 / 4`
  have hβ_pos : 0 < β := by
    by_contra! hβ_le0
    have hβ_nn : 0 ≤ β := Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
    have hβ0 : β = 0 := le_antisymm hβ_le0 hβ_nn
    have hall0 : ∀ j ∈ (Finset.univ : Finset ι), ∫ u, |u| ^ 3 ∂μY j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3).1 hβ0
    have hvar0 : ∑ j : ι, ∫ u, u ^ 2 ∂μY j ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hly := sq_moment_le_rpow_cube (hμY_cube j)
      rw [hall0 j hj, Real.zero_rpow (by norm_num)] at hly
      exact hly
    linarith [hsum_var]
  -- Finite first moment of `μS`
  have hμS_m1 : Integrable (fun u : ℝ ↦ |u|) μS := by
    rw [integrable_map_measure (by fun_prop) hS_meas]
    have hdom_S : Integrable (fun ω ↦ ∑ j : ι, |Y j ω|) P :=
      integrable_finsetSum _ fun j _ ↦ by
        have h1 := (integrable_moments_of_cube (hμY_cube j)).1
        rwa [integrable_map_measure (by fun_prop) (hY_meas j)] at h1
    refine hdom_S.mono' hS_meas.norm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs, S]
    exact Finset.abs_sum_le_sum_abs _ _
  -- Apply `esseen_smoothing` at `T := 3 / (8 * β)` with smooth majorant `g_maj t := 2560 * β / (1 +
  -- t^2)`!
  set T : ℝ := 3 / (8 * β)
  have hT_pos : 0 < T := by positivity
  set T₁ : ℝ := (1 / 2) * β ^ (-1 / 3 : ℝ)
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₁_cube : T₁ ^ 3 = (8 * β)⁻¹ := by
    dsimp [T₁]
    rw [mul_pow, ← Real.rpow_natCast (β ^ (-1 / 3 : ℝ)) 3, ← Real.rpow_mul hβ_pos.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have hT₁_gt_half : 1 / 2 < T₁ := by
    have h1 : (1 : ℝ) < β ^ (-1 / 3 : ℝ) := by
      rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hβ_pos.le,
        one_lt_inv₀ (Real.rpow_pos_of_pos hβ_pos _)]
      calc β ^ (1 / 3 : ℝ) < (1 / 4 : ℝ) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow hβ_pos.le hβ_small (by norm_num)
        _ < 1 ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 1 := Real.one_rpow _
    dsimp [T₁]; linarith
  let g_maj : ℝ → ℝ := fun t ↦ (2560 * β) / (1 + t ^ 2)
  have hg_cont : Continuous g_maj :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
  have hg_int : IntegrableOn g_maj (Icc (-T) T) volume :=
    hg_cont.continuousOn.integrableOn_Icc
  -- Characteristic function factorization: `charFun μS t = ∏ j, charFun (μY j) t`
  have hcf_prod : ∀ t : ℝ, charFun μS t = ∏ j : ι, charFun (μY j) t := fun t ↦ by
    have h := congrFun (hY_indep.charFun_map_fun_sum_eq_prod hY_meas) t
    simpa [μS, S, μY] using h
  -- Majorant verification on `Icc (-T) T \ {0}`
  have hg_bound : ∀ t ∈ Icc (-T) T, t ≠ 0 →
      ‖charFun μS t - charFun (gaussianReal 0 1) t‖ / |t| ≤ g_maj t := by
    intro t ht ht0
    have habs_t_le_T : |t| ≤ T := abs_le.2 ht
    have habs_t_pos : 0 < |t| := abs_pos.2 ht0
    have hcf_g : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [hcf_prod t, hcf_g]
    -- Write `cexp (-t^2 / 2) = ∏ j, cexp (-σ_j^2 * t^2 / 2)`
    let σj : ι → ℝ := fun j ↦ ∫ u, u ^ 2 ∂μY j
    let βj : ι → ℝ := fun j ↦ ∫ u, |u| ^ 3 ∂μY j
    have hgauss_prod : Complex.exp (-(t : ℂ) ^ 2 / 2) =
        ∏ j : ι, Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [← Complex.exp_sum]
      congr 1
      have hsum_c : (∑ j : ι, (σj j : ℂ)) = 1 := by
        exact_mod_cast hsum_var
      calc -(t : ℂ) ^ 2 / 2 = -(1 : ℂ) * ((t : ℂ) ^ 2 / 2) := by ring
        _ = -(∑ j : ι, (σj j : ℂ)) * ((t : ℂ) ^ 2 / 2) := by rw [hsum_c]
        _ = ∑ j : ι, -((σj j : ℂ) * (t : ℂ) ^ 2 / 2) := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    let A : ι → ℝ := fun j ↦ Real.exp (-(1 / 2) * σj j * t ^ 2 + (2 / 3) * βj j * |t| ^ 3)
    have hA_nn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ A j := fun j _ ↦ (Real.exp_pos _).le
    have ha_le : ∀ j ∈ (Finset.univ : Finset ι), ‖charFun (μY j) t‖ ≤ A j :=
      fun j _ ↦ norm_charFun_le_exp_feller (hμY_mean j) (hμY_cube j) t
    have hb_le : ∀ j ∈ (Finset.univ : Finset ι),
        ‖Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤ A j := fun j _ ↦ by
      have hcast : -((σj j : ℂ) * (t : ℂ) ^ 2 / 2) = (((-(1 / 2) * σj j * t ^ 2 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.2 (by
        have hβj_nn : 0 ≤ βj j := integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hβj_nn)
          (pow_nonneg (abs_nonneg t) 3)])
    rcases le_or_gt |t| T₁ with ht_small | ht_mid
    · -- Regime 1: `|t| ≤ T₁ = (1 / 2) * β^(-1/3)`
      rw [hgauss_prod]
      have htel := norm_prod_sub_prod_le Finset.univ
        (fun j ↦ charFun (μY j) t)
        (fun j ↦ Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))) A hA_nn ha_le hb_le
      have hβ13_t : β ^ (1 / 3 : ℝ) * |t| ≤ 1 / 2 := by
        calc β ^ (1 / 3 : ℝ) * |t|
            ≤ β ^ (1 / 3 : ℝ) * ((1 / 2) * β ^ (-1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_small (Real.rpow_pos_of_pos hβ_pos _).le
          _ = (1 / 2) * (β ^ (1 / 3 : ℝ) * β ^ (-1 / 3 : ℝ)) := by ring
          _ = 1 / 2 := by
              rw [← Real.rpow_add hβ_pos, show (1 / 3 : ℝ) + (-1 / 3) = 0 by ring,
                Real.rpow_zero, mul_one]
      have hβ_t3 : β * |t| ^ 3 ≤ 1 / 8 := by
        calc β * |t| ^ 3 ≤ β * T₁ ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_small 3) hβ_pos.le
          _ = β * (8 * β)⁻¹ := by rw [hT₁_cube]
          _ = 1 / 8 := by field_simp
      have herase_ub : ∀ j : ι, ∏ i ∈ Finset.univ.erase j, A i ≤ 3 * Real.exp (-t ^ 2 / 2) := by
        intro j
        dsimp [A]
        rw [← Real.exp_sum]
        have hσj_ub : σj j * t ^ 2 ≤ 1 / 4 := by
          have hly : σj j ≤ β ^ (2 / 3 : ℝ) := by
            have h1 := sq_moment_le_rpow_cube (hμY_cube j)
            have h2 : βj j ≤ β := Finset.single_le_sum
              (fun k _ ↦ integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3) (Finset.mem_univ j)
            exact h1.trans (Real.rpow_le_rpow
              (integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3) h2 (by norm_num))
          calc σj j * t ^ 2
              ≤ β ^ (2 / 3 : ℝ) * |t| ^ 2 := by
                rw [sq_abs]
                exact mul_le_mul_of_nonneg_right hly (sq_nonneg _)
            _ = (β ^ (1 / 3 : ℝ) * |t|) ^ 2 := by
                conv_rhs => rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ_pos.le]
                norm_num
            _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hβ13_t 2
            _ = 1 / 4 := by norm_num
        have hsum_er_σ : ∑ i ∈ Finset.univ.erase j, σj i = 1 - σj j := by
          have h := Finset.add_sum_erase Finset.univ σj (Finset.mem_univ j)
          linarith [hsum_var]
        have hsum_er_β : ∑ i ∈ Finset.univ.erase j, βj i ≤ β :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦
            integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
        have hexp_le : ∑ i ∈ Finset.univ.erase j,
            (-(1 / 2) * σj i * t ^ 2 + (2 / 3) * βj i * |t| ^ 3) ≤ 1 - t ^ 2 / 2 := by
          rw [Finset.sum_add_distrib]
          have hs1 : ∑ i ∈ Finset.univ.erase j, -(1 / 2) * σj i * t ^ 2 =
              -(1 / 2) * (1 - σj j) * t ^ 2 := by
            simp_rw [show ∀ i, -(1 / 2) * σj i * t ^ 2 = (-(1 / 2) * t ^ 2) * σj i from
              fun _ ↦ by ring]
            rw [← Finset.mul_sum, hsum_er_σ]; ring
          have hs2 : ∑ i ∈ Finset.univ.erase j, (2 / 3) * βj i * |t| ^ 3 ≤ (2 / 3) * (1 / 8) := by
            simp_rw [show ∀ i, (2 / 3) * βj i * |t| ^ 3 = ((2 / 3) * |t| ^ 3) * βj i from
              fun _ ↦ by ring]
            rw [← Finset.mul_sum]
            calc ((2 / 3) * |t| ^ 3) * ∑ i ∈ Finset.univ.erase j, βj i
                ≤ ((2 / 3) * |t| ^ 3) * β :=
                  mul_le_mul_of_nonneg_left hsum_er_β (by positivity)
              _ = (2 / 3) * (β * |t| ^ 3) := by ring
              _ ≤ (2 / 3) * (1 / 8) := mul_le_mul_of_nonneg_left hβ_t3 (by norm_num)
          linarith
        calc Real.exp (∑ i ∈ Finset.univ.erase j,
              (-(1 / 2) * σj i * t ^ 2 + (2 / 3) * βj i * |t| ^ 3))
            ≤ Real.exp (1 - t ^ 2 / 2) := Real.exp_le_exp.2 hexp_le
          _ = Real.exp 1 * Real.exp (-t ^ 2 / 2) := by
              rw [show 1 - t ^ 2 / 2 = 1 + (-t ^ 2 / 2) by ring, Real.exp_add]
          _ ≤ 3 * Real.exp (-t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
      have hdiff_j : ∀ j : ι,
          ‖charFun (μY j) t - Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤
            (1 / 2) * βj j * |t| ^ 3 := fun j ↦ by
        have h1 := norm_charFun_sub_cexp_quad_le (hμY_mean j) (hμY_cube j) t
        change ‖charFun (μY j) t - Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤
          βj j * |t| ^ 3 / 3 + (βj j ^ (1 / 3 : ℝ) * |t|) * (βj j * |t| ^ 3) / 8 at h1
        have hβj_le : βj j ≤ β := Finset.single_le_sum
          (fun k _ ↦ integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3) (Finset.mem_univ j)
        have hβj_nn : 0 ≤ βj j := integral_nonneg fun u ↦ pow_nonneg (abs_nonneg u) 3
        have h13 : βj j ^ (1 / 3 : ℝ) * |t| ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hβj_nn hβj_le (by norm_num))
            (abs_nonneg t)).trans hβ13_t
        have hprod_le : (βj j ^ (1 / 3 : ℝ) * |t|) * (βj j * |t| ^ 3) / 8 ≤
            (1 / 2) * (βj j * |t| ^ 3) / 8 := by gcongr
        have hbt_nn : 0 ≤ βj j * |t| ^ 3 := mul_nonneg hβj_nn (pow_nonneg (abs_nonneg t) 3)
        have hdiv3 : βj j * |t| ^ 3 / 3 = (1 / 3) * (βj j * |t| ^ 3) := by ring
        have hdiv8 : (1 / 2 : ℝ) * (βj j * |t| ^ 3) / 8 = (1 / 16) * (βj j * |t| ^ 3) := by ring
        have hlin_eq : (1 / 2 : ℝ) * βj j * |t| ^ 3 = (1 / 2) * (βj j * |t| ^ 3) := by ring
        linarith
      have hsum_ub : ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A i) *
          ‖charFun (μY j) t - Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖ ≤
          (3 / 2) * β * |t| ^ 3 * Real.exp (-t ^ 2 / 2) := by
        calc ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A i) *
              ‖charFun (μY j) t - Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖
            ≤ ∑ j : ι, (3 * Real.exp (-t ^ 2 / 2)) * ((1 / 2) * βj j * |t| ^ 3) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul (herase_ub j) (hdiff_j j) (norm_nonneg _) (by positivity)
          _ = ((3 / 2) * |t| ^ 3 * Real.exp (-t ^ 2 / 2)) * ∑ j : ι, βj j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (3 / 2) * β * |t| ^ 3 * Real.exp (-t ^ 2 / 2) := by dsimp [β, βj]; ring
      -- Bound `t^2 * exp(-t^2 / 2) ≤ 8 / (1 + t^2)` via `1 + u + u^2 / 2 ≤ exp u` at `u = t^2 / 2`!
      have ht2_exp : t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ 8 / (1 + t ^ 2) := by
        set u : ℝ := t ^ 2 / 2
        have hu_nn : 0 ≤ u := by dsimp [u]; positivity
        have hexp_u : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
          have h := Real.sum_le_exp_of_nonneg hu_nn 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          linarith
        have hpoly : (1 + t ^ 2) * t ^ 2 ≤ 8 * Real.exp u := by
          have h1 : (1 + t ^ 2) * t ^ 2 ≤ 8 * (1 + u + u ^ 2 / 2) := by
            dsimp [u]; nlinarith [sq_nonneg t]
          linarith
        have hneg_u2 : -t ^ 2 / 2 = -u := by dsimp [u]; ring
        rw [le_div_iff₀' (by positivity)]
        calc (1 + t ^ 2) * (t ^ 2 * Real.exp (-t ^ 2 / 2))
            = ((1 + t ^ 2) * t ^ 2) * Real.exp (-u) := by rw [hneg_u2]; ring
          _ ≤ (8 * Real.exp u) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
          _ = 8 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      calc ‖∏ j : ι, charFun (μY j) t -
              ∏ j : ι, Complex.exp (-((σj j : ℂ) * (t : ℂ) ^ 2 / 2))‖ / |t|
          ≤ ((3 / 2) * β * |t| ^ 3 * Real.exp (-t ^ 2 / 2)) / |t| :=
            div_le_div_of_nonneg_right (htel.trans hsum_ub) habs_t_pos.le
        _ = (3 / 2) * β * (t ^ 2 * Real.exp (-t ^ 2 / 2)) := by
            have habs_cub : |t| ^ 3 / |t| = t ^ 2 := by
              rw [show |t| ^ 3 = |t| ^ 2 * |t| by ring, mul_div_cancel_right₀ _ habs_t_pos.ne',
                sq_abs]
            calc ((3 / 2) * β * |t| ^ 3 * Real.exp (-t ^ 2 / 2)) / |t|
                = (3 / 2) * β * (|t| ^ 3 / |t|) * Real.exp (-t ^ 2 / 2) := by ring
              _ = (3 / 2) * β * (t ^ 2 * Real.exp (-t ^ 2 / 2)) := by rw [habs_cub]; ring
        _ ≤ (3 / 2) * β * (8 / (1 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left ht2_exp (by positivity)
        _ = (12 * β) / (1 + t ^ 2) := by ring
        _ ≤ g_maj t := by
            dsimp [g_maj]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · -- Regime 2: `T₁ < |t| ≤ T = 3 / (8 * β)`
      have hprod_feller : ‖∏ j : ι, charFun (μY j) t‖ ≤ Real.exp (-t ^ 2 / 4) := by
        rw [norm_prod]
        calc ∏ j : ι, ‖charFun (μY j) t‖
            ≤ ∏ j : ι, A j := by
              gcongr with j hj
              exact ha_le j hj
          _ = Real.exp (∑ j : ι, (-(1 / 2) * σj j * t ^ 2 + (2 / 3) * βj j * |t| ^ 3)) := by
              dsimp [A]; rw [Real.exp_sum]
          _ = Real.exp (-(1 / 2) * t ^ 2 + (2 / 3) * β * |t| ^ 3) := by
              congr 1
              rw [Finset.sum_add_distrib]
              have hs1 : ∑ j : ι, -(1 / 2) * σj j * t ^ 2 = -(1 / 2) * t ^ 2 := by
                simp_rw [show ∀ j, -(1 / 2) * σj j * t ^ 2 = (-(1 / 2) * t ^ 2) * σj j from
                  fun _ ↦ by ring]
                rw [← Finset.mul_sum, hsum_var, mul_one]
              have hs2 : ∑ j : ι, (2 / 3) * βj j * |t| ^ 3 = (2 / 3) * β * |t| ^ 3 := by
                simp_rw [show ∀ j, (2 / 3) * βj j * |t| ^ 3 = ((2 / 3) * |t| ^ 3) * βj j from
                  fun _ ↦ by ring]
                rw [← Finset.mul_sum]; dsimp [β, βj]; ring
              rw [hs1, hs2]
          _ ≤ Real.exp (-t ^ 2 / 4) := by
              refine Real.exp_le_exp.2 ?_
              have hβt : (2 / 3) * β * |t| ≤ 1 / 4 := by
                calc (2 / 3) * β * |t| ≤ (2 / 3) * β * (3 / (8 * β)) :=
                      mul_le_mul_of_nonneg_left habs_t_le_T (by positivity)
                  _ = 1 / 4 := by field_simp; ring
              have hcub : (2 / 3) * β * |t| ^ 3 ≤ (1 / 4) * t ^ 2 := by
                calc (2 / 3) * β * |t| ^ 3 = ((2 / 3) * β * |t|) * |t| ^ 2 := by ring
                  _ ≤ (1 / 4) * |t| ^ 2 := mul_le_mul_of_nonneg_right hβt (sq_nonneg _)
                  _ = (1 / 4) * t ^ 2 := by rw [sq_abs]
              linarith
      have hgauss_ub : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ ≤ Real.exp (-t ^ 2 / 4) := by
        have hcast : -(t : ℂ) ^ 2 / 2 = (((-t ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.norm_exp_ofReal]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
      have hexp_t4 : Real.exp (-t ^ 2 / 4) ≤ 32 / t ^ 4 := by
        set u : ℝ := t ^ 2 / 4
        have hu_nn : 0 ≤ u := by dsimp [u]; positivity
        have hexp_u : t ^ 4 / 32 ≤ Real.exp u := by
          have h := Real.sum_le_exp_of_nonneg hu_nn 3
          simp [Finset.sum_range_succ, Nat.factorial] at h
          have hu2 : u ^ 2 / 2 = t ^ 4 / 32 := by dsimp [u]; ring
          linarith
        have ht4_pos : 0 < t ^ 4 := by positivity
        have hneg_u : -t ^ 2 / 4 = -u := by dsimp [u]; ring
        rw [le_div_iff₀ ht4_pos]
        calc Real.exp (-t ^ 2 / 4) * t ^ 4
            = Real.exp (-u) * (32 * (t ^ 4 / 32)) := by rw [hneg_u]; ring
          _ ≤ Real.exp (-u) * (32 * Real.exp u) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_u (by norm_num))
                (Real.exp_pos _).le
          _ = 32 := by rw [← mul_assoc, mul_comm (Real.exp (-u)) 32, mul_assoc,
              ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have ht_gt_half : 1 / 2 < |t| := hT₁_gt_half.trans ht_mid
      have ht2_gt : 1 / 4 < t ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have h1_plus_t2 : 1 + t ^ 2 ≤ 5 * t ^ 2 := by linarith
      calc ‖∏ j : ι, charFun (μY j) t - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ / |t|
          ≤ (‖∏ j : ι, charFun (μY j) t‖ + ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖) / |t| :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) habs_t_pos.le
        _ ≤ (2 * Real.exp (-t ^ 2 / 4)) / |t| := by
            refine div_le_div_of_nonneg_right ?_ habs_t_pos.le
            linarith
        _ ≤ (2 * (32 / t ^ 4)) / |t| :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t4 two_pos.le) habs_t_pos.le
        _ = 64 / (|t| ^ 3 * t ^ 2) := by
            have : |t| * t ^ 4 = |t| ^ 3 * t ^ 2 := by
              calc |t| * t ^ 4 = |t| * (t ^ 2) ^ 2 := by ring
                _ = |t| * (|t| ^ 2 * t ^ 2) := by rw [sq (t ^ 2), ← sq_abs]
                _ = |t| ^ 3 * t ^ 2 := by ring
            have ht4_ne : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
            have habs_ne : |t| ≠ 0 := habs_t_pos.ne'
            rw [← this]
            field_simp
            ring
        _ ≤ 64 / (T₁ ^ 3 * ((1 + t ^ 2) / 5)) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact mul_le_mul (pow_le_pow_left₀ hT₁_pos.le ht_mid.le 3)
              (by linarith) (by positivity) (pow_nonneg (abs_nonneg t) 3)
        _ = g_maj t := by
            dsimp [g_maj]
            rw [hT₁_cube]
            field_simp; ring
  -- Bound `∫ t in Icc (-T) T, g_maj t ≤ 2560 * β * π ≤ 10240 * β` via `arctan`!
  have hg_integral_ub : ∫ t in Icc (-T) T, g_maj t ≤ 10240 * β := by
    have hIcc_eq : ∫ t in Icc (-T) T, g_maj t = ∫ t in (-T)..T, g_maj t := by
      rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (2560 * β) * Real.arctan s) (g_maj t) t :=
      fun t ↦ ((Real.hasDerivAt_arctan t).const_mul (2560 * β)).congr_deriv
        (by dsimp [g_maj]; ring)
    rw [hIcc_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hg_cont.intervalIntegrable _ _), Real.arctan_neg]
    have harctan : Real.arctan T ≤ 2 :=
      (Real.arctan_lt_pi_div_two T).le.trans (by linarith [Real.pi_lt_d2])
    nlinarith
  have hesseen := esseen_smoothing hμS_m1 hT_pos hg_int hg_bound y
  have h21_T : 21 / T = 56 * β := by dsimp [T]; field_simp; ring
  linarith

/-- **Theorem 33 (`thm:be`, `two-sided-nonadaptive.tex:84-93`)**: general (non-centered) sharp
Berry–Esseen theorem for independent $L^3$ real random variables $X_1, \dots, X_n$ with means
$\mu_j = \mathbb{E}[X_j]$, variances $\sigma_j^2 = \mathbb{E}[(X_j - \mu_j)^2]$, positive total
variance $V = \sum_j \sigma_j^2 > 0$, and centered third-moment sum
$\kappa = \sum_j \mathbb{E}[|X_j - \mu_j|^3]$. -/
theorem berry_esseen {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_int : ∀ j, Integrable (X j) P)
    (hX_cube : ∀ j, Integrable (fun ω ↦ |X j ω - ∫ ω', X j ω' ∂P| ^ 3) P)
    (hV_pos : 0 < ∑ j : ι, ∫ ω, (X j ω - ∫ ω', X j ω' ∂P) ^ 2 ∂P) (z : ℝ) :
    |P.real {ω | ∑ j : ι, X j ω ≤ z} -
      (gaussianReal (∑ j : ι, ∫ ω', X j ω' ∂P)
        ⟨∑ j : ι, ∫ ω, (X j ω - ∫ ω', X j ω' ∂P) ^ 2 ∂P, hV_pos.le⟩).real (Iic z)| ≤
      20536 * (∑ j : ι, ∫ ω, |X j ω - ∫ ω', X j ω' ∂P| ^ 3 ∂P) /
        (∑ j : ι, ∫ ω, (X j ω - ∫ ω', X j ω' ∂P) ^ 2 ∂P) ^ (3 / 2 : ℝ) := by
  let μ : ι → ℝ := fun j ↦ ∫ ω', X j ω' ∂P
  let Xc : ι → Ω → ℝ := fun j ω ↦ X j ω - μ j
  have hXc_meas : ∀ j, AEMeasurable (Xc j) P := fun j ↦ (hX_meas j).sub_const (μ j)
  have hXc_indep : iIndepFun Xc P :=
    hX_indep.comp (fun j x ↦ x - μ j) (fun j ↦ measurable_id.sub_const (μ j))
  have hXc_mean : ∀ j, ∫ ω, Xc j ω ∂P = 0 := fun j ↦ by
    dsimp [Xc, μ]
    rw [integral_sub (hX_int j) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  set M_sum : ℝ := ∑ j : ι, μ j
  set V_sum : ℝ := ∑ j : ι, ∫ ω, (Xc j ω) ^ 2 ∂P
  have hset_eq : {ω | ∑ j : ι, X j ω ≤ z} = {ω | ∑ j : ι, Xc j ω ≤ z - M_sum} := by
    ext ω
    simp only [mem_ofPred_eq, Xc, Finset.sum_sub_distrib, M_sum]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  set vNN_sum : ℝ≥0 := ⟨V_sum, hV_pos.le⟩
  have hgauss_shift :
      (gaussianReal M_sum vNN_sum).real (Iic z) =
        (gaussianReal 0 vNN_sum).real (Iic (z - M_sum)) := by
    have hmap := gaussianReal_map_add_const (μ := 0) (v := vNN_sum) M_sum
    rw [zero_add] at hmap
    rw [← hmap, map_measureReal_apply (measurable_add_const M_sum) measurableSet_Iic]
    congr 1 with u
    simp only [Set.mem_preimage, mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change |P.real {ω | ∑ j : ι, X j ω ≤ z} - (gaussianReal M_sum vNN_sum).real (Iic z)| ≤ _
  rw [hset_eq, hgauss_shift]
  exact berry_esseen_centered hXc_meas hXc_indep hXc_mean hX_cube hV_pos (z - M_sum)

end Papers.arxiv_2410_17958
