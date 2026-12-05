module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Generalized Hypergeometric Generating Integral and Quartic Moments

Formalization of the one-dimensional generalized hypergeometric generating integral setup of
Ariel Edery, *Two types of series expansions valid at strong coupling* (`arXiv:2406.01454v1`),
proven under standard Lean axioms:

1. The generalized hypergeometric function `genHypergeom` (`_pF_q`) built on Mathlib's
   `Complex.regularizedHGFun`, together with its evaluation at zero (`genHypergeom_zero`), power
   series expansion (`hasSum_genHypergeom`), and derivative identity (`hasDerivAt_genHypergeom`).
2. The one-dimensional quartic generating integral `quarticGenIntegral` (`I[J]`), its
   integrability (`integrable_exp_neg_quartic_add_quad_abs`,
   `integrable_exp_neg_quartic_add_linear`, `integrable_pow_mul_exp_neg_quartic_add_linear`),
   odd and even raw quartic moment integrals (`integral_pow_odd_mul_exp_neg_quartic`,
   `integral_pow_even_mul_exp_neg_quartic`), its `_0F_2` hypergeometric representation
   (`quarticGenIntegral_eq_hypergeom`), its iterated derivatives at `J = 0`
   (`iteratedDeriv_quarticGenIntegral`, `iteratedDeriv_quarticGenIntegral_zero_odd`,
   `iteratedDeriv_quarticGenIntegral_zero_even`), and the normalized quartic moments
   `quarticMoment` and `quarticMomentRatio`.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory Filter Topology

/-! ### 1. Generalized Hypergeometric Function `_pF_q` -/

/-- The generalized hypergeometric function `_pF_q(a; b; z)`, defined via Mathlib's
regularized hypergeometric function `Complex.regularizedHGFun`. -/
noncomputable def genHypergeom (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z

/-- Unfolding lemma for `genHypergeom`. -/
theorem genHypergeom_def (a b : Multiset ℂ) (z : ℂ) :
    genHypergeom a b z = (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z := by rfl

private lemma prod_map_gamma_ne_zero {b : Multiset ℂ} (hb : ∀ c ∈ b, ∀ k : ℕ, c ≠ -(k : ℂ)) :
    (b.map Complex.Gamma).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h ↦ ?_
  rcases Multiset.mem_map.mp h with ⟨c, hc, h0⟩
  exact Complex.Gamma_ne_zero (hb c hc) h0

private lemma prod_map_gamma_add_nat {b : Multiset ℂ} (hb : ∀ c ∈ b, ∀ k : ℕ, c ≠ -(k : ℂ))
    (k : ℕ) :
    (b.map (fun c ↦ Complex.Gamma (c + k))).prod =
      (b.map (ascPochhammer ℂ k).eval).prod * (b.map Complex.Gamma).prod := by
  rw [← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun c hc ↦ ?_
  have hne : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero (hb c hc)
  have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := k) c (hb c hc)
  exact (div_eq_iff hne).mp hdiv

/-- At `z = 0`, the generalized hypergeometric function equals `1` when no lower parameter is a
nonpositive integer. -/
theorem genHypergeom_zero {a b : Multiset ℂ} (hb : ∀ c ∈ b, ∀ k : ℕ, c ≠ -(k : ℂ)) :
    genHypergeom a b 0 = 1 := by
  rw [genHypergeom_def, Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff]
  have hne : (b.map Complex.Gamma).prod ≠ 0 := prod_map_gamma_ne_zero hb
  simp [mul_inv_cancel₀ hne]

/-- Power series expansion of the generalized hypergeometric function `_pF_q(a; b; z)` when
`a.card ≤ b.card` and no lower parameter is a nonpositive integer. -/
theorem hasSum_genHypergeom {a b : Multiset ℂ} (hcard : a.card ≤ b.card)
    (hb : ∀ c ∈ b, ∀ k : ℕ, c ≠ -(k : ℂ)) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      (a.map (ascPochhammer ℂ k).eval).prod / (b.map (ascPochhammer ℂ k).eval).prod *
        (z ^ k / (k.factorial : ℂ)))
      (genHypergeom a b z) := by
  have hbase := (Complex.hasSum_regularizedHGFun hcard z).mul_left (b.map Complex.Gamma).prod
  have hne : (b.map Complex.Gamma).prod ≠ 0 := prod_map_gamma_ne_zero hb
  rw [← genHypergeom_def] at hbase
  refine hbase.congr_fun fun k ↦ ?_
  rw [Complex.regularizedHGFunCoeff, prod_map_gamma_add_nat hb k]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpoch : (b.map (ascPochhammer ℂ k).eval).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h ↦ ?_
    rcases Multiset.mem_map.mp h with ⟨c, hc, h0⟩
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    exact hb c hc j (by linear_combination hj)
  field_simp

/-- Derivative formula for the generalized hypergeometric function `_pF_q(a; b; z)` with
respect to `z`. -/
theorem hasDerivAt_genHypergeom {a b : Multiset ℂ} (hcard : a.card ≤ b.card)
    (hb : ∀ c ∈ b, ∀ k : ℕ, c ≠ -(k : ℂ)) (z : ℂ) :
    HasDerivAt (genHypergeom a b)
      (a.prod / b.prod * genHypergeom (a.map (· + 1)) (b.map (· + 1)) z) z := by
  have hdiff : DifferentiableAt ℂ (Complex.regularizedHGFun a b) z :=
    (Complex.analyticAt_regularizedHGFun_of_card_le hcard z).differentiableAt
  have hd : HasDerivAt (genHypergeom a b)
      ((b.map Complex.Gamma).prod * deriv (Complex.regularizedHGFun a b) z) z := by
    have hfun : genHypergeom a b =
        fun y ↦ (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b y := by
      funext y
      exact genHypergeom_def a b y
    rw [hfun]
    exact hdiff.hasDerivAt.const_mul (b.map Complex.Gamma).prod
  suffices heq : (b.map Complex.Gamma).prod * deriv (Complex.regularizedHGFun a b) z =
      a.prod / b.prod * genHypergeom (a.map (· + 1)) (b.map (· + 1)) z by
    rwa [heq] at hd
  have hcard' : (a.map (· + 1)).card ≤ (b.map (· + 1)).card := by simpa using hcard
  have hderiv_eq : deriv (Complex.regularizedHGFun a b) z =
      a.prod * Complex.regularizedHGFun (a.map (· + 1)) (b.map (· + 1)) z := by
    have hs1 := Complex.hasSum_deriv_regularizedHGFun hcard z
    have hs2 := (Complex.hasSum_regularizedHGFun hcard' z).mul_left a.prod
    refine hs1.unique (hs2.congr_fun fun n ↦ ?_)
    rw [Complex.regularizedHGFunCoeff, Complex.regularizedHGFunCoeff]
    have ha_map : (a.map (ascPochhammer ℂ (n + 1)).eval).prod =
        a.prod * ((a.map (· + 1)).map (ascPochhammer ℂ n).eval).prod := by
      have ha_id : a.prod = (a.map (fun c : ℂ ↦ c)).prod := by simp
      rw [ha_id, Multiset.map_map, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun c _ ↦ ?_
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      rfl
    have hb_map : (b.map (fun c ↦ Complex.Gamma (c + (n + 1 : ℕ)))).prod =
        ((b.map (· + 1)).map (fun c ↦ Complex.Gamma (c + n))).prod := by
      rw [Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ ↦ ?_)
      dsimp only [Function.comp_apply]
      congr 1
      push_cast
      ring
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [ha_map, hb_map, Nat.factorial_succ]
    push_cast
    field_simp
  have hgamma_shift : ((b.map (· + 1)).map Complex.Gamma).prod =
      b.prod * (b.map Complex.Gamma).prod := by
    have hb_id : b.prod = (b.map (fun c : ℂ ↦ c)).prod := by simp
    rw [hb_id, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hc0 : c ≠ 0 := by simpa using hb c hc 0
    exact Complex.Gamma_add_one c hc0
  have hb_ne : b.prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h ↦ ?_
    exact hb 0 h 0 (by simp)
  rw [hderiv_eq, genHypergeom_def, hgamma_shift]
  field_simp

/-! ### 2. One-Dimensional Quartic Generating Integral `I[J]` and Moments -/

/-- The one-dimensional quartic generating integral
`I[J] = ∫_{-∞}^{∞} exp(-α x⁴ + J x) dx`. -/
noncomputable def quarticGenIntegral (α J : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-α * x ^ 4 + J * x)

/-- Unfolding lemma for `quarticGenIntegral`. -/
theorem quarticGenIntegral_def (α J : ℝ) :
    quarticGenIntegral α J = ∫ x : ℝ, Real.exp (-α * x ^ 4 + J * x) := by rfl

private lemma quartic_exp_quad_bound {α : ℝ} (hα : 0 < α) (c M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    -α * x ^ 4 + c * x ^ 2 + M * |x| ≤
      ((|c| + M + 1) ^ 2 / (4 * α) + M) - x ^ 2 := by
  set B : ℝ := |c| + M + 1
  have h1 : c * x ^ 2 ≤ |c| * x ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg x)
  have h2 : |x| ≤ x ^ 2 + 1 := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h3 : M * |x| ≤ M * x ^ 2 + M := by nlinarith
  have h4 : B * x ^ 2 ≤ α * x ^ 4 + B ^ 2 / (4 * α) := by
    have hsq : 0 ≤ α * (x ^ 2 - B / (2 * α)) ^ 2 := by positivity
    have h4α : (4 * α : ℝ) ≠ 0 := by positivity
    have hid : α * (x ^ 2 - B / (2 * α)) ^ 2 = α * x ^ 4 - B * x ^ 2 + B ^ 2 / (4 * α) := by
      field_simp; ring
    linarith
  linarith

private lemma abs_pow_mul_exp_neg_quartic_le {α : ℝ} (hα : 0 < α) (c M : ℝ) (hM : 0 ≤ M)
    (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (-α * x ^ 4 + c * x ^ 2 + M * |x|) ≤
      Real.exp ((|c| + (M + k) + 1) ^ 2 / (4 * α) + (M + k)) * Real.exp (-1 * x ^ 2) := by
  have hpow : |x| ^ k ≤ Real.exp ((k : ℝ) * |x|) := by
    calc |x| ^ k ≤ (Real.exp |x|) ^ k :=
          pow_le_pow_left₀ (abs_nonneg x) (by linarith [Real.add_one_le_exp |x|]) k
      _ = Real.exp ((k : ℝ) * |x|) := (Real.exp_nat_mul |x| k).symm
  have hmul : |x| ^ k * Real.exp (-α * x ^ 4 + c * x ^ 2 + M * |x|) ≤
      Real.exp (-α * x ^ 4 + c * x ^ 2 + (M + k) * |x|) := by
    calc |x| ^ k * Real.exp (-α * x ^ 4 + c * x ^ 2 + M * |x|)
        ≤ Real.exp ((k : ℝ) * |x|) * Real.exp (-α * x ^ 4 + c * x ^ 2 + M * |x|) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = Real.exp (-α * x ^ 4 + c * x ^ 2 + (M + k) * |x|) := by
          rw [← Real.exp_add]; ring_nf
  refine hmul.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hq := quartic_exp_quad_bound hα c (M + k) (by positivity) x
  linarith

/-- Integrability of `x ↦ exp(-α x⁴ + c x² + M |x|)` on `ℝ` for `α > 0` and `M ≥ 0`. -/
theorem integrable_exp_neg_quartic_add_quad_abs {α : ℝ} (hα : 0 < α) (c M : ℝ)
    (hM : 0 ≤ M) :
    Integrable (fun x : ℝ ↦ Real.exp (-α * x ^ 4 + c * x ^ 2 + M * |x|)) := by
  have hdom : Integrable (fun x : ℝ ↦
      Real.exp ((|c| + (M + (0 : ℕ)) + 1) ^ 2 / (4 * α) + (M + (0 : ℕ))) *
        Real.exp (-1 * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simpa using abs_pow_mul_exp_neg_quartic_le hα c M hM 0 x

/-- Integrability of `x ↦ exp(-α x⁴ + J x)` on `ℝ` for `α > 0`. -/
theorem integrable_exp_neg_quartic_add_linear {α : ℝ} (hα : 0 < α) (J : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-α * x ^ 4 + J * x)) := by
  refine (integrable_exp_neg_quartic_add_quad_abs hα 0 |J| (abs_nonneg J)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), zero_mul, add_zero]
  exact Real.exp_le_exp.mpr (by linarith [le_abs_self (J * x), abs_mul J x])

/-- Integrability of `x ↦ xᵏ exp(-α x⁴ + J x)` on `ℝ` for `α > 0`. -/
theorem integrable_pow_mul_exp_neg_quartic_add_linear {α : ℝ} (hα : 0 < α) (J : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-α * x ^ 4 + J * x)) := by
  have hdom : Integrable (fun x : ℝ ↦
      Real.exp ((|(0 : ℝ)| + (|J| + k) + 1) ^ 2 / (4 * α) + (|J| + k)) *
        Real.exp (-1 * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hle : |x| ^ k * Real.exp (-α * x ^ 4 + J * x) ≤
      |x| ^ k * Real.exp (-α * x ^ 4 + 0 * x ^ 2 + |J| * |x|) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg x) k)
    linarith [le_abs_self (J * x), abs_mul J x]
  exact hle.trans (abs_pow_mul_exp_neg_quartic_le hα 0 |J| (abs_nonneg J) k x)

/-- Odd moments of the quartic weight `x ↦ exp(-α x⁴)` vanish on `ℝ` by symmetry. -/
theorem integral_pow_odd_mul_exp_neg_quartic (α : ℝ) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) * Real.exp (-α * x ^ 4) = 0 := by
  have hA : MeasurableEmbedding fun x : ℝ ↦ -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hneg := hA.integral_map (μ := volume)
    (fun x : ℝ ↦ x ^ (2 * n + 1) * Real.exp (-α * x ^ 4))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hneg
  have hfun : (fun x : ℝ ↦ (-x) ^ (2 * n + 1) * Real.exp (-α * (-x) ^ 4)) =
      fun x : ℝ ↦ -(x ^ (2 * n + 1) * Real.exp (-α * x ^ 4)) := by
    ext x
    rw [Odd.neg_pow ⟨n, rfl⟩, Even.neg_pow ⟨2, rfl⟩]
    ring
  rw [hfun, integral_neg] at hneg
  linarith

/-- Evaluation of even moments `∫ x^{2n} exp(-α x⁴) dx` for `α > 0` in terms of `Real.Gamma`. -/
theorem integral_pow_even_mul_exp_neg_quartic {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-α * x ^ 4) =
      (1 / 2) * Real.Gamma ((2 * (n : ℝ) + 1) / 4) * α ^ (-((2 * (n : ℝ) + 1) / 4)) := by
  have habs : (fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-α * x ^ 4)) =
      fun x : ℝ ↦ |x| ^ (2 * n) * Real.exp (-α * |x| ^ 4) := by
    ext x
    rw [pow_mul, pow_mul, sq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [habs, integral_comp_abs (f := fun x : ℝ ↦ x ^ (2 * n) * Real.exp (-α * x ^ 4))]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) * Real.exp (-α * x ^ 4) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * (n : ℝ)) * Real.exp (-α * x ^ (4 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 4)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < 2 * (n : ℝ)) hα, neg_div]
  ring

private lemma gamma_one_fourth_eq : Real.Gamma (1 / 4) = 4 * Real.Gamma (5 / 4) := by
  have h := Real.Gamma_add_one (s := (1 / 4 : ℝ)) (by norm_num)
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h
  linarith

/-- Evaluation of `quarticGenIntegral α 0` in terms of `Real.Gamma (5 / 4)`. -/
theorem quarticGenIntegral_zero {α : ℝ} (hα : 0 < α) :
    quarticGenIntegral α 0 = 2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ)) := by
  rw [quarticGenIntegral_def]
  have h0 := integral_pow_even_mul_exp_neg_quartic hα 0
  simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add] at h0
  simp only [zero_mul, add_zero]
  rw [h0, gamma_one_fourth_eq]
  ring

/-- Strict positivity of `quarticGenIntegral α 0` for `α > 0`. -/
theorem quarticGenIntegral_zero_pos {α : ℝ} (hα : 0 < α) : 0 < quarticGenIntegral α 0 := by
  rw [quarticGenIntegral_zero hα]
  have hg : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hr : 0 < α ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hα _
  positivity

private lemma ascPochhammer_ofReal (k : ℕ) (r : ℝ) :
    (ascPochhammer ℂ k).eval (r : ℂ) = (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl

private lemma real_gamma_add_nat {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Real.Gamma (s + k) = (ascPochhammer ℝ k).eval s * Real.Gamma s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

private lemma factorial_four_mul (k : ℕ) :
    ((4 * k).factorial : ℝ) =
      256 ^ k * (ascPochhammer ℝ k).eval (1 / 4) * (ascPochhammer ℝ k).eval (1 / 2) *
        (ascPochhammer ℝ k).eval (3 / 4) * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((4 * (k + 1)).factorial : ℝ) =
        (4 * (k : ℝ) + 4) * (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 2) * (4 * (k : ℝ) + 1) *
          ((4 * k).factorial : ℝ) := by
      have hnat : (4 * (k + 1)).factorial =
          (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).factorial := by
        rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 3 = (4 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 2 = (4 * k + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    rw [hstep, ih, pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    ring

private lemma factorial_four_mul_add_two (k : ℕ) :
    ((4 * k + 2).factorial : ℝ) =
      2 * 256 ^ k * (ascPochhammer ℝ k).eval (3 / 4) * (ascPochhammer ℝ k).eval (5 / 4) *
        (ascPochhammer ℝ k).eval (3 / 2) * (k.factorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((4 * (k + 1) + 2).factorial : ℝ) =
        (4 * (k : ℝ) + 6) * (4 * (k : ℝ) + 5) * (4 * (k : ℝ) + 4) * (4 * (k : ℝ) + 3) *
          ((4 * k + 2).factorial : ℝ) := by
      have hnat : (4 * (k + 1) + 2).factorial =
          (4 * k + 6) * (4 * k + 5) * (4 * k + 4) * (4 * k + 3) * (4 * k + 2).factorial := by
        rw [show 4 * (k + 1) + 2 = (4 * k + 5) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 5 = (4 * k + 4) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 4 = (4 * k + 3) + 1 by omega, Nat.factorial_succ,
          show 4 * k + 3 = (4 * k + 2) + 1 by omega, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    rw [hstep, ih, pow_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    ring

private lemma ofReal_pos_ne_neg_nat {r : ℝ} (hr : 0 < r) (k : ℕ) : (r : ℂ) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma hasSum_genHypergeom_zero_pair_re {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (z : ℝ) :
    HasSum (fun k : ℕ ↦
      1 / ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂) *
        (z ^ k / (k.factorial : ℝ)))
      (genHypergeom 0 {(b₁ : ℂ), (b₂ : ℂ)} (z : ℂ)).re := by
  have hb : ∀ c ∈ ({(b₁ : ℂ), (b₂ : ℂ)} : Multiset ℂ), ∀ k : ℕ, c ≠ -(k : ℂ) := by
    intro c hc k
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ofReal_pos_ne_neg_nat hb₁ k
    · exact ofReal_pos_ne_neg_nat hb₂ k
  have hC := hasSum_genHypergeom (a := 0) (b := {(b₁ : ℂ), (b₂ : ℂ)}) (by simp) hb (z : ℂ)
  have hR := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply] at hR
  refine hR.congr_fun fun k ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.map_zero, Multiset.prod_zero, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, ascPochhammer_ofReal]
  norm_cast

/-- Representation of the one-dimensional quartic generating integral `I[J]` as a linear
combination of two `_0F_2` generalized hypergeometric functions. -/
theorem quarticGenIntegral_eq_hypergeom {α : ℝ} (hα : 0 < α) (J : ℝ) :
    quarticGenIntegral α J =
      2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ)) *
        (genHypergeom 0 {(1 / 2 : ℂ), (3 / 4 : ℂ)} (((J ^ 4 / (256 * α) : ℝ) : ℂ))).re +
      (1 / 4) * Real.Gamma (3 / 4) * α ^ (-(3 / 4 : ℝ)) *
        (genHypergeom 0 {(5 / 4 : ℂ), (3 / 2 : ℂ)} (((J ^ 4 / (256 * α) : ℝ) : ℂ))).re *
        J ^ 2 := by
  let t : ℕ → ℝ := fun m ↦ ∫ x : ℝ, (J * x) ^ m / (m.factorial : ℝ) * Real.exp (-α * x ^ 4)
  have hsum_t : HasSum t (quarticGenIntegral α J) := by
    rw [quarticGenIntegral_def]
    refine hasSum_integral_of_dominated_convergence
      (bound := fun m x ↦ (|J| * |x|) ^ m / (m.factorial : ℝ) * Real.exp (-α * x ^ 4))
      (fun m ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_) ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), abs_of_pos (Real.exp_pos _)]
    · exact ((NormedSpace.expSeries_div_hasSum_exp (|J| * |x|)).mul_right
        (Real.exp (-α * x ^ 4))).summable
    · have htsum : (fun x : ℝ ↦ ∑' m : ℕ,
          (|J| * |x|) ^ m / (m.factorial : ℝ) * Real.exp (-α * x ^ 4)) =
          fun x : ℝ ↦ Real.exp (-α * x ^ 4 + 0 * x ^ 2 + |J| * |x|) := by
        ext x
        rw [((NormedSpace.expSeries_div_hasSum_exp (|J| * |x|)).mul_right
          (Real.exp (-α * x ^ 4))).tsum_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
        ring_nf
      rw [htsum]
      exact integrable_exp_neg_quartic_add_quad_abs hα 0 |J| (abs_nonneg J)
    · have hs := (NormedSpace.expSeries_div_hasSum_exp (J * x)).mul_right
        (Real.exp (-α * x ^ 4))
      rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_comm (J * x)] at hs
  have ht_odd : ∀ n : ℕ, t (2 * n + 1) = 0 := fun n ↦ by
    have hfun : (fun x : ℝ ↦ (J * x) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        Real.exp (-α * x ^ 4)) =
        fun x : ℝ ↦ (J ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
          (x ^ (2 * n + 1) * Real.exp (-α * x ^ 4)) := by
      ext x
      rw [mul_pow]
      ring
    change ∫ x : ℝ, (J * x) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
      Real.exp (-α * x ^ 4) = 0
    rw [hfun, integral_const_mul, integral_pow_odd_mul_exp_neg_quartic, mul_zero]
  set z : ℝ := J ^ 4 / (256 * α)
  have hsum0 : HasSum (fun k : ℕ ↦ t (4 * k))
      (2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ)) *
        (genHypergeom 0 {(1 / 2 : ℂ), (3 / 4 : ℂ)} (z : ℂ)).re) := by
    have h0 := (hasSum_genHypergeom_zero_pair_re (b₁ := 1 / 2) (b₂ := 3 / 4)
      (by norm_num) (by norm_num) z).mul_left (2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ)))
    push_cast at h0
    refine h0.congr_fun fun k ↦ ?_
    have hpull : t (4 * k) = (J ^ (4 * k) / ((4 * k).factorial : ℝ)) *
        ∫ x : ℝ, x ^ (4 * k) * Real.exp (-α * x ^ 4) := by
      simp only [t, mul_pow,
        show ∀ x : ℝ, J ^ (4 * k) * x ^ (4 * k) / ((4 * k).factorial : ℝ) *
          Real.exp (-α * x ^ 4) =
          (J ^ (4 * k) / ((4 * k).factorial : ℝ)) * (x ^ (4 * k) * Real.exp (-α * x ^ 4)) by
          intro x; ring]
      rw [integral_const_mul]
    rw [hpull, show 4 * k = 2 * (2 * k) by omega, integral_pow_even_mul_exp_neg_quartic hα (2 * k)]
    have hgamma : Real.Gamma ((2 * ((2 * k : ℕ) : ℝ) + 1) / 4) =
        (ascPochhammer ℝ k).eval (1 / 4) * (4 * Real.Gamma (5 / 4)) := by
      rw [show (2 * ((2 * k : ℕ) : ℝ) + 1) / 4 = 1 / 4 + (k : ℝ) by push_cast; ring,
        real_gamma_add_nat (by norm_num) k, gamma_one_fourth_eq]
    have hrpow : α ^ (-((2 * ((2 * k : ℕ) : ℝ) + 1) / 4)) =
        α ^ (-(1 / 4 : ℝ)) * (α ^ k)⁻¹ := by
      rw [show -((2 * ((2 * k : ℕ) : ℝ) + 1) / 4) = -(1 / 4 : ℝ) + -(k : ℝ) by push_cast; ring,
        Real.rpow_add hα, Real.rpow_neg hα.le (k : ℝ), Real.rpow_natCast]
    have hp14 : (ascPochhammer ℝ k).eval (1 / 4) ≠ 0 :=
      (ascPochhammer_pos k (1 / 4 : ℝ) (by norm_num)).ne'
    have hp12 : (ascPochhammer ℝ k).eval (1 / 2) ≠ 0 :=
      (ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)).ne'
    have hp34 : (ascPochhammer ℝ k).eval (3 / 4) ≠ 0 :=
      (ascPochhammer_pos k (3 / 4 : ℝ) (by norm_num)).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hαk : α ^ k ≠ 0 := (pow_pos hα k).ne'
    rw [hgamma, hrpow, show 2 * (2 * k) = 4 * k by omega, factorial_four_mul k]
    simp only [z, div_pow, mul_pow]
    rw [show (J ^ 4) ^ k = J ^ (4 * k) by rw [← pow_mul]]
    field_simp
    ring
  have hsum2 : HasSum (fun k : ℕ ↦ t (4 * k + 2))
      ((1 / 4) * Real.Gamma (3 / 4) * α ^ (-(3 / 4 : ℝ)) *
        (genHypergeom 0 {(5 / 4 : ℂ), (3 / 2 : ℂ)} (z : ℂ)).re * J ^ 2) := by
    have h2 := ((hasSum_genHypergeom_zero_pair_re (b₁ := 5 / 4) (b₂ := 3 / 2)
      (by norm_num) (by norm_num) z).mul_left
        ((1 / 4) * Real.Gamma (3 / 4) * α ^ (-(3 / 4 : ℝ)))).mul_right (J ^ 2)
    push_cast at h2
    refine h2.congr_fun fun k ↦ ?_
    have hpull : t (4 * k + 2) = (J ^ (4 * k + 2) / ((4 * k + 2).factorial : ℝ)) *
        ∫ x : ℝ, x ^ (4 * k + 2) * Real.exp (-α * x ^ 4) := by
      simp only [t, mul_pow,
        show ∀ x : ℝ, J ^ (4 * k + 2) * x ^ (4 * k + 2) / ((4 * k + 2).factorial : ℝ) *
          Real.exp (-α * x ^ 4) =
          (J ^ (4 * k + 2) / ((4 * k + 2).factorial : ℝ)) *
            (x ^ (4 * k + 2) * Real.exp (-α * x ^ 4)) by intro x; ring]
      rw [integral_const_mul]
    rw [hpull, show 4 * k + 2 = 2 * (2 * k + 1) by omega,
      integral_pow_even_mul_exp_neg_quartic hα (2 * k + 1)]
    have hgamma : Real.Gamma ((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 4) =
        (ascPochhammer ℝ k).eval (3 / 4) * Real.Gamma (3 / 4) := by
      rw [show (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 4 = 3 / 4 + (k : ℝ) by push_cast; ring,
        real_gamma_add_nat (by norm_num) k]
    have hrpow : α ^ (-((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 4)) =
        α ^ (-(3 / 4 : ℝ)) * (α ^ k)⁻¹ := by
      rw [show -((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 4) = -(3 / 4 : ℝ) + -(k : ℝ) by
        push_cast; ring, Real.rpow_add hα, Real.rpow_neg hα.le (k : ℝ), Real.rpow_natCast]
    have hp34 : (ascPochhammer ℝ k).eval (3 / 4) ≠ 0 :=
      (ascPochhammer_pos k (3 / 4 : ℝ) (by norm_num)).ne'
    have hp54 : (ascPochhammer ℝ k).eval (5 / 4) ≠ 0 :=
      (ascPochhammer_pos k (5 / 4 : ℝ) (by norm_num)).ne'
    have hp32 : (ascPochhammer ℝ k).eval (3 / 2) ≠ 0 :=
      (ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)).ne'
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hαk : α ^ k ≠ 0 := (pow_pos hα k).ne'
    rw [hgamma, hrpow, show 2 * (2 * k + 1) = 4 * k + 2 by omega, factorial_four_mul_add_two k]
    simp only [z, div_pow, mul_pow]
    rw [pow_add, show (J ^ 4) ^ k = J ^ (4 * k) by rw [← pow_mul]]
    field_simp
    ring
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (4 * N), t m) atTop
      (𝓝 (quarticGenIntegral α J)) :=
    hsum_t.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (t (4 * k) + t (4 * k + 2))) atTop
      (𝓝 (2 * Real.Gamma (5 / 4) * α ^ (-(1 / 4 : ℝ)) *
          (genHypergeom 0 {(1 / 2 : ℂ), (3 / 4 : ℂ)} (z : ℂ)).re +
        (1 / 4) * Real.Gamma (3 / 4) * α ^ (-(3 / 4 : ℝ)) *
          (genHypergeom 0 {(5 / 4 : ℂ), (3 / 2 : ℂ)} (z : ℂ)).re * J ^ 2)) :=
    (hsum0.add hsum2).tendsto_sum_nat
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range (4 * N), t m =
      ∑ k ∈ Finset.range N, (t (4 * k) + t (4 * k + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 4 * (N + 1) = 4 * N + 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : t (4 * N + 1) = 0 := by
        simpa [show 2 * (2 * N) + 1 = 4 * N + 1 by omega] using ht_odd (2 * N)
      have h3 : t (4 * N + 3) = 0 := by
        simpa [show 2 * (2 * N + 1) + 1 = 4 * N + 3 by omega] using ht_odd (2 * N + 1)
      linarith
  simp_rw [hpartial] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- The `k`-th derivative of `quarticGenIntegral α` brings down `x ^ k` under the integral. -/
theorem iteratedDeriv_quarticGenIntegral {α : ℝ} (hα : 0 < α) (k : ℕ) (J : ℝ) :
    iteratedDeriv k (quarticGenIntegral α) J =
      ∫ x : ℝ, x ^ k * Real.exp (-α * x ^ 4 + J * x) := by
  induction k generalizing J with
  | zero =>
    simp [quarticGenIntegral_def]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (quarticGenIntegral α) =
        fun t : ℝ ↦ ∫ x : ℝ, x ^ k * Real.exp (-α * x ^ 4 + t * x) := funext ih
    rw [hfun]
    have hderiv : HasDerivAt (fun t : ℝ ↦ ∫ x : ℝ, x ^ k * Real.exp (-α * x ^ 4 + t * x))
        (∫ x : ℝ, x ^ (k + 1) * Real.exp (-α * x ^ 4 + J * x)) J := by
      let bound : ℝ → ℝ := fun x ↦
        Real.exp ((|(0 : ℝ)| + ((|J| + 1) + (k + 1 : ℕ)) + 1) ^ 2 / (4 * α) +
          ((|J| + 1) + (k + 1 : ℕ))) * Real.exp (-1 * x ^ 2)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t x ↦ x ^ k * Real.exp (-α * x ^ 4 + t * x))
        (F' := fun t x ↦ x ^ (k + 1) * Real.exp (-α * x ^ 4 + t * x))
        (bound := bound) (s := Metric.ball J 1)
        (Metric.ball_mem_nhds J zero_lt_one)
        (Filter.Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (integrable_pow_mul_exp_neg_quartic_add_linear hα J k)
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun x t ht ↦ ?_)
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _)
        (Filter.Eventually.of_forall fun x t _ ↦ ?_)).2
      · rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_le : |t| ≤ |J| + 1 := by linarith [abs_sub_abs_le_abs_sub t J]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have hle : |x| ^ (k + 1) * Real.exp (-α * x ^ 4 + t * x) ≤
            |x| ^ (k + 1) * Real.exp (-α * x ^ 4 + 0 * x ^ 2 + (|J| + 1) * |x|) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have htx : t * x ≤ (|J| + 1) * |x| := by
            calc t * x ≤ |t * x| := le_abs_self _
              _ = |t| * |x| := abs_mul t x
              _ ≤ (|J| + 1) * |x| := mul_le_mul_of_nonneg_right ht_le (abs_nonneg x)
          linarith
        exact hle.trans (abs_pow_mul_exp_neg_quartic_le hα 0 (|J| + 1) (by positivity) (k + 1) x)
      · have h1 : HasDerivAt (fun t : ℝ ↦ -α * x ^ 4 + t * x) x t := by
          simpa using ((hasDerivAt_id t).mul_const x).const_add (-α * x ^ 4)
        have h2 : HasDerivAt (fun t : ℝ ↦ x ^ k * Real.exp (-α * x ^ 4 + t * x))
            (x ^ k * (Real.exp (-α * x ^ 4 + t * x) * x)) t :=
          (h1.exp).const_mul (x ^ k)
        convert h2 using 1
        rw [pow_succ]
        ring
    exact hderiv.deriv

/-- Odd-order derivatives of `quarticGenIntegral α` vanish at `J = 0`. -/
theorem iteratedDeriv_quarticGenIntegral_zero_odd {α : ℝ} (hα : 0 < α) (n : ℕ) :
    iteratedDeriv (2 * n + 1) (quarticGenIntegral α) 0 = 0 := by
  rw [iteratedDeriv_quarticGenIntegral hα]
  simpa using integral_pow_odd_mul_exp_neg_quartic α n

/-- Even-order derivatives of `quarticGenIntegral α` at `J = 0` evaluate in terms of
`Real.Gamma`. -/
theorem iteratedDeriv_quarticGenIntegral_zero_even {α : ℝ} (hα : 0 < α) (n : ℕ) :
    iteratedDeriv (2 * n) (quarticGenIntegral α) 0 =
      (1 / 2) * Real.Gamma ((2 * (n : ℝ) + 1) / 4) * α ^ (-((2 * (n : ℝ) + 1) / 4)) := by
  rw [iteratedDeriv_quarticGenIntegral hα]
  simpa using integral_pow_even_mul_exp_neg_quartic hα n

/-- The `2k`-th raw moment `G(k) = ∫_{-∞}^{∞} x^{2k} exp(-α x⁴) dx` of the quartic weight. -/
noncomputable def quarticMoment (α : ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * Real.Gamma ((2 * (k : ℝ) + 1) / 4) * α ^ (-((2 * (k : ℝ) + 1) / 4))

/-- Unfolding lemma for `quarticMoment`. -/
theorem quarticMoment_def (α : ℝ) (k : ℕ) :
    quarticMoment α k =
      (1 / 2) * Real.Gamma ((2 * (k : ℝ) + 1) / 4) * α ^ (-((2 * (k : ℝ) + 1) / 4)) := by rfl

/-- Dimensionless moment ratio `G(k) / (I[0] α^{-k/2})`. -/
noncomputable def quarticMomentRatio (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.Gamma ((2 * (k : ℝ) + 1) / 4) / (4 * Real.Gamma (5 / 4))

/-- Unfolding lemma for `quarticMomentRatio`. -/
theorem quarticMomentRatio_def (k : ℕ) :
    quarticMomentRatio k =
      if k = 0 then 1 else Real.Gamma ((2 * (k : ℝ) + 1) / 4) / (4 * Real.Gamma (5 / 4)) := by rfl

/-- Uniform Gamma-ratio formula for `quarticMomentRatio`, valid including `k = 0`. -/
theorem quarticMomentRatio_eq_div (k : ℕ) :
    quarticMomentRatio k = Real.Gamma ((2 * (k : ℝ) + 1) / 4) / (4 * Real.Gamma (5 / 4)) := by
  rw [quarticMomentRatio_def]
  split_ifs with hk
  · subst hk
    have hne : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [gamma_one_fourth_eq, div_self (by positivity)]
  · rfl

/-- Strict positivity of `quarticMomentRatio k` for all `k`. -/
theorem quarticMomentRatio_pos (k : ℕ) : 0 < quarticMomentRatio k := by
  rw [quarticMomentRatio_eq_div]
  have h1 : 0 < Real.Gamma ((2 * (k : ℝ) + 1) / 4) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

/-- Factorization of `quarticMoment α k` into `I[0]`, the dimensionless ratio
`quarticMomentRatio k`, and `α ^ (-k / 2)`. -/
theorem quarticMoment_eq_ratio {α : ℝ} (hα : 0 < α) (k : ℕ) :
    quarticMoment α k =
      quarticGenIntegral α 0 * quarticMomentRatio k * α ^ (-((k : ℝ) / 2)) := by
  rw [quarticMoment_def, quarticGenIntegral_zero hα, quarticMomentRatio_eq_div]
  have hg : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hrpow : α ^ (-((2 * (k : ℝ) + 1) / 4)) = α ^ (-(1 / 4 : ℝ)) * α ^ (-((k : ℝ) / 2)) := by
    rw [← Real.rpow_add hα]
    congr 1
    ring
  rw [hrpow]
  field_simp
  ring


end Papers.arxiv_2406_01454
