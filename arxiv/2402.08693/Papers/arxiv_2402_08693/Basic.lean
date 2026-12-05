module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Foundational Beta, Pochhammer, and Hypergeometric Identities

This module establishes the real Beta integral, ascending Pochhammer shift and multiplication
identities, Euler's integral representation for the Gauss hypergeometric function `₂F₁`, and
the generalized hypergeometric function ${}_p F_q$ used throughout `Papers.arxiv-2402.08693`.

## Main declarations

- `realBetaIntegral`: the real Beta integral $\int_0^1 x^{a-1} (1-x)^{b-1}\,dx$.
- `realBetaIntegral_eq_gamma`: evaluation $\mathrm{B}(a,b) = \Gamma(a)\Gamma(b)/\Gamma(a+b)$
  for $a, b > 0$.
- `ascPochhammer_eval_shift_prod` and `gamma_add_nat_eq_prod`: shift product identities
  corresponding to equation (2.4) in `main.tex`.
- `ascPochhammer_eval_mul_nat`: Gauss multiplication formula for ascending Pochhammer symbols
  corresponding to equation (2.5).
- `generalizedHypergeometric` and `hypergeometric3F2`: series definitions for ${}_p F_q$ and
  ${}_3 F_2$.
- `ordinaryHypergeometric_one_eq_euler_integral` and `hypergeometric3F2_one_eq_euler_integral`:
  Euler integral representations corresponding to equations (2.6), (5.1), and (5.2).

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): equations (2.4),
  (2.5), (2.6), (5.1), and (5.2).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide statement notes.
-/

@[expose] public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Set
open scoped Topology Nat

/-! ### Real Beta Integral -/

/-- The real Beta integral $\int_0^1 x^{a - 1} (1 - x)^{b - 1}\,dx$. -/
noncomputable def realBetaIntegral (a b : ℝ) : ℝ :=
  ∫ x : ℝ in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1)

theorem realBetaIntegral_def (a b : ℝ) :
    realBetaIntegral a b = ∫ x : ℝ in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) :=
  rfl

lemma complex_beta_integrand_eq_ofReal {a b x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      (((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le, Complex.ofReal_cpow h1x.le]
  push_cast
  rfl

/-- Integrability of the real Beta integrand $x^{a - 1} (1 - x)^{b - 1}$ on $[0, 1]$ for
`0 < a` and `0 < b`. -/
theorem realBetaIntegral_convergent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hre : IntervalIntegrable
      (fun x : ℝ ↦ Complex.reCLM ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)))
      volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hc.1, Complex.reCLM.integrable_comp hc.2⟩
  refine hre.congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Complex.reCLM_apply]
  rw [complex_beta_integrand_eq_ofReal hx.1 hx.2, Complex.ofReal_re]

/-- Evaluation of the real Beta integral in terms of `Real.Gamma` for `0 < a` and `0 < b`. -/
theorem realBetaIntegral_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    realBetaIntegral a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hc := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hre : (Complex.betaIntegral a b).re = realBetaIntegral a b := by
    rw [Complex.betaIntegral, realBetaIntegral, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hc]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards with x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · by_cases hb1 : b = 1 <;> simp [hb1, sub_ne_zero]
    · simp only [Complex.reCLM_apply]
      rw [complex_beta_integrand_eq_ofReal hx.1 hx1, Complex.ofReal_re]
  rw [← hre, Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Beta integral in shifted exponents $\int_0^1 x^a (1 - x)^b\,dx$ for `-1 < a` and `-1 < b`. -/
theorem integral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have h := realBetaIntegral_eq_gamma ha1 hb1
  rw [realBetaIntegral_def] at h
  have hab : a + 1 + (b + 1) = a + b + 2 := by ring
  simpa only [add_sub_cancel_right, hab] using h

/-! ### Ascending Pochhammer and Gamma Identities -/

section Pochhammer

variable {𝕂 : Type*} [CommSemiring 𝕂]

/-- `(ascPochhammer 𝕂 n).eval a` expressed as a product over `Finset.range n`. -/
theorem ascPochhammer_eval_eq_prod_range (a : 𝕂) (n : ℕ) :
    (ascPochhammer 𝕂 n).eval a = ∏ j ∈ Finset.range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ, mul_comm]

/-- `(ascPochhammer 𝕂 n).eval 1` equals `n !`. -/
theorem ascPochhammer_eval_one_eq_factorial (n : ℕ) :
    (ascPochhammer 𝕂 n).eval 1 = (n ! : 𝕂) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Additive splitting `(ascPochhammer 𝕂 (m + n)).eval a`. -/
theorem ascPochhammer_eval_add_nat (a : 𝕂) (m n : ℕ) :
    (ascPochhammer 𝕂 (m + n)).eval a =
      (ascPochhammer 𝕂 m).eval a * (ascPochhammer 𝕂 n).eval (a + m) := by
  rw [← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

end Pochhammer

/-- Gamma shift identity $\Gamma(a + p + 1) = \left(\prod_{g=1}^p (a + g)\right) \Gamma(a + 1)$
(equation (2.4)). -/
theorem gamma_add_nat_eq_prod {a : ℝ} (ha : -1 < a) (p : ℕ) :
    Real.Gamma (a + p + 1) = (∏ g ∈ Finset.Icc 1 p, (a + g)) * Real.Gamma (a + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp : a + (p + 1 : ℕ) + 1 = (a + p + 1) + 1 := by push_cast; ring
    have hne : a + p + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      linarith
    rw [hp, Real.Gamma_add_one hne, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 p)]
    push_cast
    ring

/-- Gamma shift identity $\Gamma(a + b + p + 2) = \left(\prod_{g=1}^p (a+b+g+1)\right)
\Gamma(a + b + 2)$ (equation (2.4)). -/
theorem gamma_add_two_nat_eq_prod {a b : ℝ} (hab : -2 < a + b) (p : ℕ) :
    Real.Gamma (a + b + p + 2) =
      (∏ g ∈ Finset.Icc 1 p, (a + b + g + 1)) * Real.Gamma (a + b + 2) := by
  have h := gamma_add_nat_eq_prod (a := a + b + 1) (by linarith) p
  have h1 : a + b + 1 + p + 1 = a + b + p + 2 := by ring
  have h2 : a + b + 1 + 1 = a + b + 2 := by ring
  rw [h1, h2] at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun g _ ↦ by ring

/-- Ascending Pochhammer shift identity for $(a + p + 1)_{kn}$ (equation (2.4)). -/
theorem ascPochhammer_eval_shift_prod {𝕂 : Type*} [CommSemiring 𝕂]
    (a : 𝕂) (k n p : ℕ) :
    (ascPochhammer 𝕂 (k * n)).eval (a + p + 1) * (∏ g ∈ Finset.Icc 1 p, (a + g)) =
      (∏ g ∈ Finset.Icc 1 p, (a + g + k * n)) * (ascPochhammer 𝕂 (k * n)).eval (a + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : a + (p + 1 : ℕ) + 1 = (a + p + 1) + 1 := by push_cast; ring
    have hmul : (a + p + 1) * (ascPochhammer 𝕂 (k * n)).eval (a + p + 1 + 1) =
        (ascPochhammer 𝕂 (k * n)).eval (a + p + 1) * (a + p + 1 + k * n) := by
      have hsucc := ascPochhammer_succ_eval (S := 𝕂) (k := a + p + 1) (n := k * n)
      have hsucc' : (ascPochhammer 𝕂 (k * n + 1)).eval (a + p + 1) =
          (a + p + 1) * (ascPochhammer 𝕂 (k * n)).eval (a + p + 1 + 1) := by
        rw [Nat.add_comm, ← ascPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp]
        simp [ascPochhammer_one, add_comm]
      push_cast at hsucc hsucc'
      rw [hsucc] at hsucc'
      exact hsucc'.symm
    rw [h1, Finset.prod_Icc_succ_top (Nat.le_add_left 1 p),
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 p)]
    push_cast
    calc
      (ascPochhammer 𝕂 (k * n)).eval (a + p + 1 + 1) *
          ((∏ g ∈ Finset.Icc 1 p, (a + g)) * (a + (p + 1)))
        = ((a + p + 1) * (ascPochhammer 𝕂 (k * n)).eval (a + p + 1 + 1)) *
            (∏ g ∈ Finset.Icc 1 p, (a + g)) := by ring
      _ = ((ascPochhammer 𝕂 (k * n)).eval (a + p + 1) * (a + p + 1 + k * n)) *
            (∏ g ∈ Finset.Icc 1 p, (a + g)) := by rw [hmul]
      _ = (a + p + 1 + k * n) *
            ((ascPochhammer 𝕂 (k * n)).eval (a + p + 1) * (∏ g ∈ Finset.Icc 1 p, (a + g))) := by
          ring
      _ = (a + p + 1 + k * n) *
            ((∏ g ∈ Finset.Icc 1 p, (a + g + k * n)) * (ascPochhammer 𝕂 (k * n)).eval (a + 1)) := by
          rw [ih]
      _ = (∏ g ∈ Finset.Icc 1 p, (a + g + k * n)) * (a + (p + 1) + k * n) *
            (ascPochhammer 𝕂 (k * n)).eval (a + 1) := by ring

/-- Ascending Pochhammer shift identity for $(a + b + p + 2)_{(k+s)n}$ (equation (2.4)). -/
theorem ascPochhammer_eval_shift_prod_add_two {𝕂 : Type*} [CommSemiring 𝕂]
    (a b : 𝕂) (k s n p : ℕ) :
    (ascPochhammer 𝕂 ((k + s) * n)).eval (a + b + p + 2) *
        (∏ g ∈ Finset.Icc 1 p, (a + b + g + 1)) =
      (∏ g ∈ Finset.Icc 1 p, (a + b + g + 1 + (k + s) * n)) *
        (ascPochhammer 𝕂 ((k + s) * n)).eval (a + b + 2) := by
  have h := ascPochhammer_eval_shift_prod (a := a + b + 1) (k := k + s) (n := n) (p := p)
  have h1 : a + b + 1 + p + 1 = a + b + p + 2 := by ring
  have h2 : a + b + 1 + 1 = a + b + 2 := by ring
  rw [h1, h2] at h
  have hp1 : ∏ g ∈ Finset.Icc 1 p, (a + b + 1 + (g : 𝕂)) =
      ∏ g ∈ Finset.Icc 1 p, (a + b + (g : 𝕂) + 1) :=
    Finset.prod_congr rfl fun g _ ↦ by ring
  have hp2 : ∏ g ∈ Finset.Icc 1 p, (a + b + 1 + (g : 𝕂) + ((k + s : ℕ) : 𝕂) * (n : 𝕂)) =
      ∏ g ∈ Finset.Icc 1 p, (a + b + (g : 𝕂) + 1 + ((k + s : ℕ) : 𝕂) * (n : 𝕂)) :=
    Finset.prod_congr rfl fun g _ ↦ by ring
  rw [hp1, hp2] at h
  push_cast at h ⊢
  exact h

/-- Gauss multiplication formula for ascending Pochhammer symbols (equation (2.5)):
$(a)_{nk} = \left(\prod_{y=0}^{k-1} \left(\frac{a+y}{k}\right)_n\right) k^{kn}$. -/
theorem ascPochhammer_eval_mul_nat {𝕂 : Type*} [Field 𝕂]
    (a : 𝕂) (n k : ℕ) (hk : (k : 𝕂) ≠ 0) :
    (ascPochhammer 𝕂 (n * k)).eval a =
      (∏ y ∈ Finset.range k, (ascPochhammer 𝕂 n).eval ((a + y) / k)) * (k : 𝕂) ^ (k * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (n + 1) * k = n * k + k := Nat.succ_mul n k
    rw [hsplit, ascPochhammer_eval_add_nat, ih]
    simp_rw [ascPochhammer_succ_eval]
    rw [Finset.prod_mul_distrib]
    have hpow : (k : 𝕂) ^ (k * (n + 1)) = (k : 𝕂) ^ k * (k : 𝕂) ^ (k * n) := by
      rw [← pow_add]; congr 1; ring
    have hstep : (ascPochhammer 𝕂 k).eval (a + (n * k : ℕ)) =
        (∏ y ∈ Finset.range k, ((a + y) / k + n)) * (k : 𝕂) ^ k := by
      rw [ascPochhammer_eval_eq_prod_range]
      have hconst : (k : 𝕂) ^ k = ∏ _y ∈ Finset.range k, (k : 𝕂) := by simp
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      rw [Nat.cast_mul]
      field_simp [hk]
      ring
    rw [hstep, hpow]
    ring

/-! ### Euler Integrals and Generalized Hypergeometric Series -/

/-- The generalized hypergeometric function ${}_p F_q(a_1, \dots, a_p; b_1, \dots, b_q; z)$
defined as the power series $\sum_{n=0}^\infty \frac{\prod_{i=1}^p (a_i)_n}{\prod_{j=1}^q (b_j)_n}
\frac{z^n}{n!}$. -/
noncomputable def generalizedHypergeometric {𝕂 : Type*} {𝔸 : Type*}
    [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    {p q : ℕ} (a : Fin p → 𝕂) (b : Fin q → 𝕂) (z : 𝔸) : 𝔸 :=
  ∑' n : ℕ,
    ((n !⁻¹ : 𝕂) * (∏ i : Fin p, (ascPochhammer 𝕂 n).eval (a i)) *
      (∏ j : Fin q, ((ascPochhammer 𝕂 n).eval (b j))⁻¹)) • z ^ n

/-- The ${}_3 F_2(a_1, a_2, a_3; b_1, b_2; z)$ specialization of `generalizedHypergeometric`. -/
noncomputable def hypergeometric3F2 {𝕂 : Type*} {𝔸 : Type*}
    [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    (a₁ a₂ a₃ b₁ b₂ : 𝕂) (z : 𝔸) : 𝔸 :=
  generalizedHypergeometric ![a₁, a₂, a₃] ![b₁, b₂] z

theorem generalizedHypergeometric_def {𝕂 : Type*} {𝔸 : Type*}
    [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸] [TopologicalSpace 𝔸]
    {p q : ℕ} (a : Fin p → 𝕂) (b : Fin q → 𝕂) (z : 𝔸) :
    generalizedHypergeometric a b z =
      ∑' n : ℕ,
        ((n !⁻¹ : 𝕂) * (∏ i : Fin p, (ascPochhammer 𝕂 n).eval (a i)) *
          (∏ j : Fin q, ((ascPochhammer 𝕂 n).eval (b j))⁻¹)) • z ^ n :=
  rfl

/-- Series expansion of ${}_2 F_1(1, b; c; z)$ when the first upper parameter is `1`. -/
theorem ordinaryHypergeometric_one_eq_tsum (b c z : ℝ) :
    ₂F₁ (1 : ℝ) b c z =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c) * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [ascPochhammer_eval_one_eq_factorial, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  ring

/-- Series expansion of ${}_3 F_2(1, x_1, x_2; y_1, y_2; z)$ when the first upper parameter
is `1`. -/
theorem hypergeometric3F2_one_eq_tsum (x₁ x₂ y₁ y₂ z : ℝ) :
    hypergeometric3F2 (1 : ℝ) x₁ x₂ y₁ y₂ z =
      ∑' n : ℕ,
        ((ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ /
          ((ascPochhammer ℝ n).eval y₁ * (ascPochhammer ℝ n).eval y₂)) * z ^ n := by
  rw [hypergeometric3F2, generalizedHypergeometric_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ascPochhammer_eval_one_eq_factorial, smul_eq_mul]
  have hfac : ((n ! : ℝ))⁻¹ * (n ! : ℝ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  calc
    ((n ! : ℝ))⁻¹ * ((n ! : ℝ) * (ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂) *
        (((ascPochhammer ℝ n).eval y₁)⁻¹ * ((ascPochhammer ℝ n).eval y₂)⁻¹) * z ^ n
      = (((n ! : ℝ))⁻¹ * (n ! : ℝ)) * (ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ *
          (((ascPochhammer ℝ n).eval y₁)⁻¹ * ((ascPochhammer ℝ n).eval y₂)⁻¹) * z ^ n := by ring
    _ = 1 * (ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ *
          (((ascPochhammer ℝ n).eval y₁)⁻¹ * ((ascPochhammer ℝ n).eval y₂)⁻¹) * z ^ n := by
        rw [hfac]
    _ = (ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ /
          ((ascPochhammer ℝ n).eval y₁ * (ascPochhammer ℝ n).eval y₂) * z ^ n := by ring

/-- Helper: Beta integral recurrence for shifting the first parameter by `n : ℕ`. -/
lemma integral_rpow_add_nat_mul_one_sub_rpow {b c : ℝ} (hb : 0 < b) (hbc : b < c) (n : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ (b + n - 1) * (1 - x) ^ (c - b - 1) =
      (Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c) *
        ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c) := by
  have hbn : 0 < b + n := by positivity
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hc : 0 < c := lt_trans hb hbc
  have h1 := realBetaIntegral_eq_gamma hbn hcb
  rw [realBetaIntegral_def] at h1
  have hsum : b + n + (c - b) = c + n := by ring
  rw [hsum] at h1
  have hg1 : Real.Gamma (b + n) = (ascPochhammer ℝ n).eval b * Real.Gamma b := by
    have hz : ∀ k : ℕ, (b : ℂ) ≠ -k := by
      intro k hk
      have := congrArg Complex.re hk
      simp at this
      linarith
    have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (b : ℂ) hz
    have hne : Complex.Gamma (b : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hb)
    have hmul := (div_eq_iff hne).mp hdiv
    have hre := congrArg Complex.re hmul
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.ofReal_re] at hre
    have heval : ((ascPochhammer ℂ n).eval (b : ℂ) * (Real.Gamma b : ℂ)).re =
        (ascPochhammer ℝ n).eval b * Real.Gamma b := by
      have hpe : ((ascPochhammer ℂ n).eval (b : ℂ)).re = (ascPochhammer ℝ n).eval b := by
        rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range]
        have hcast : ∏ j ∈ Finset.range n, ((b : ℂ) + j) =
            ((∏ j ∈ Finset.range n, (b + j) : ℝ) : ℂ) := by
          induction n with
          | zero => simp
          | succ n => simp [Finset.prod_range_succ]
        rw [hcast, Complex.ofReal_re]
      simp [Complex.mul_re, hpe]
    rw [heval] at hre
    exact hre
  have hg2 : Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c := by
    have hz : ∀ k : ℕ, (c : ℂ) ≠ -k := by
      intro k hk
      have := congrArg Complex.re hk
      simp at this
      linarith
    have hdiv := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (c : ℂ) hz
    have hne : Complex.Gamma (c : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hc)
    have hmul := (div_eq_iff hne).mp hdiv
    have hre := congrArg Complex.re hmul
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.ofReal_re] at hre
    have heval : ((ascPochhammer ℂ n).eval (c : ℂ) * (Real.Gamma c : ℂ)).re =
        (ascPochhammer ℝ n).eval c * Real.Gamma c := by
      have hpe : ((ascPochhammer ℂ n).eval (c : ℂ)).re = (ascPochhammer ℝ n).eval c := by
        rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range]
        have hcast : ∏ j ∈ Finset.range n, ((c : ℂ) + j) =
            ((∏ j ∈ Finset.range n, (c + j) : ℝ) : ℂ) := by
          induction n with
          | zero => simp
          | succ n => simp [Finset.prod_range_succ]
        rw [hcast, Complex.ofReal_re]
      simp [Complex.mul_re, hpe]
    rw [heval] at hre
    exact hre
  have hgc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hpc_ne : (ascPochhammer ℝ n).eval c ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    positivity
  rw [h1, hg1, hg2]
  field_simp [hgc_ne, hpc_ne]

lemma ascPochhammer_ratio_nonneg_le_one {x y : ℝ} (hx : 0 < x) (hxy : x < y) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval y ∧
      (ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval y ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
    have hx' : 0 < x + n := by positivity
    have hy' : 0 < y + n := by linarith
    have hfrac0 : 0 ≤ (x + n) / (y + n) := div_nonneg hx'.le hy'.le
    have hfrac1 : (x + n) / (y + n) ≤ 1 := (div_le_one hy').mpr (by linarith)
    have hih2 := ih.2
    refine ⟨mul_nonneg ih.1 hfrac0, ?_⟩
    calc
      (ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval y * ((x + n) / (y + n))
        ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1

/-- Euler's integral representation for ${}_2 F_1(1, b; c; z)$ (equations (2.6) and (5.2)):
for `0 < b < c` and `|z| < 1`,
$${}_2 F_1(1, b; c; z) = \frac{\Gamma(c)}{\Gamma(b)\Gamma(c-b)}
\int_0^1 \frac{x^{b-1}(1-x)^{c-b-1}}{1 - zx}\,dx.$$ -/
theorem ordinaryHypergeometric_one_eq_euler_integral {b c z : ℝ}
    (hb : 0 < b) (hbc : b < c) (hz : |z| < 1) :
    ₂F₁ (1 : ℝ) b c z =
      (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (b - 1) * (1 - x) ^ (c - b - 1) / (1 - z * x) := by
  have hc : 0 < c := lt_trans hb hbc
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hg_pos : 0 < Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c := by
    have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos hcb
    have := Real.Gamma_pos_of_pos hc
    positivity
  let F : ℕ → ℝ → ℝ := fun n x ↦ z ^ n * (x ^ (b + n - 1) * (1 - x) ^ (c - b - 1))
  let w : ℕ → ℝ → ℝ := fun n x ↦ |z| ^ n * (x ^ (b - 1) * (1 - x) ^ (c - b - 1))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 1)) := by
    intro n
    have hint := realBetaIntegral_convergent (a := b + n) (b := c - b) (by positivity) hcb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    exact hint.aestronglyMeasurable.const_mul _
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), ‖F n x‖ ≤ w n x := by
    intro n
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hxpow : x ^ (b + n - 1) = x ^ (b - 1) * x ^ n := by
      have : b + n - 1 = (b - 1) + (n : ℝ) := by ring
      rw [this, Real.rpow_add hx0, Real.rpow_natCast]
    have hxn_le : x ^ n ≤ 1 := pow_le_one₀ hx0.le hx.2.le
    simp only [F, w, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      abs_of_pos (Real.rpow_pos_of_pos h1x _)]
    rw [hxpow]
    calc
      |z| ^ n * (x ^ (b - 1) * x ^ n * (1 - x) ^ (c - b - 1))
        ≤ |z| ^ n * (x ^ (b - 1) * 1 * (1 - x) ^ (c - b - 1)) := by gcongr
      _ = |z| ^ n * (x ^ (b - 1) * (1 - x) ^ (c - b - 1)) := by ring
  have hw_sum : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), Summable (fun n ↦ w n x) := by
    filter_upwards with x
    exact (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_right _
  have hw_int : Integrable (fun x ↦ ∑' n, w n x) (volume.restrict (Ioc 0 1)) := by
    have hint := realBetaIntegral_convergent hb hcb
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    have heq : (fun x ↦ ∑' n, w n x) =
        fun x ↦ (1 - |z|)⁻¹ * (x ^ (b - 1) * (1 - x) ^ (c - b - 1)) := by
      ext x
      simp only [w, tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg z) hz]
    rw [heq]
    exact hint.const_mul _
  have hsum_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)),
      HasSum (fun n ↦ F n x) (x ^ (b - 1) * (1 - x) ^ (c - b - 1) / (1 - z * x)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hzx : |z * x| < 1 := by
      rw [abs_mul, abs_of_pos hx0]
      nlinarith [abs_nonneg z, hx.2]
    have hgeom := hasSum_geometric_of_abs_lt_one hzx
    have hmul := hgeom.mul_right (x ^ (b - 1) * (1 - x) ^ (c - b - 1))
    convert hmul using 2 with n
    · simp only [F]
      have hxpow : x ^ (b + n - 1) = x ^ (b - 1) * x ^ n := by
        have : b + n - 1 = (b - 1) + (n : ℝ) := by ring
        rw [this, Real.rpow_add hx0, Real.rpow_natCast]
      rw [hxpow, mul_pow]
      ring
    · ring
  have hdom := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 1))
    w hF_meas hbound hw_sum hw_int hsum_pt
  have hterm : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1, F n x) =
      (Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c) *
        (((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c) * z ^ n) := by
    intro n
    simp only [F, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    rw [integral_rpow_add_nat_mul_one_sub_rpow hb hbc n]
    ring
  simp_rw [hterm] at hdom
  have hdom_scaled := hdom.mul_left (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)))
  have hcancel : (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
      (Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c) = 1 := by
    field_simp [hg_pos.ne']
  have hdom_final : HasSum
      (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c) * z ^ n)
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (b - 1) * (1 - x) ^ (c - b - 1) / (1 - z * x)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    convert hdom_scaled using 2 with n
    rw [← mul_assoc, hcancel, one_mul]
  rw [ordinaryHypergeometric_one_eq_tsum, hdom_final.tsum_eq]

/-- Euler's integral representation for ${}_3 F_2(1, x_1, x_2; y_1, y_2; z)$ (equation (5.1)):
for `0 < x₁ < y₁`, `0 < x₂ < y₂`, and `|z| < 1`,
$${}_3 F_2(1, x_1, x_2; y_1, y_2; z) = \frac{\Gamma(y_2)}{\Gamma(x_2)\Gamma(y_2 - x_2)}
\int_0^1 x^{x_2 - 1}(1-x)^{y_2 - x_2 - 1} {}_2 F_1(1, x_1; y_1; xz)\,dx.$$ -/
theorem hypergeometric3F2_one_eq_euler_integral {x₁ x₂ y₁ y₂ z : ℝ}
    (hx₁ : 0 < x₁) (hxy₁ : x₁ < y₁) (hx₂ : 0 < x₂) (hxy₂ : x₂ < y₂) (hz : |z| < 1) :
    hypergeometric3F2 (1 : ℝ) x₁ x₂ y₁ y₂ z =
      (Real.Gamma y₂ / (Real.Gamma x₂ * Real.Gamma (y₂ - x₂))) *
        ∫ x : ℝ in (0 : ℝ)..1,
          x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1) * ₂F₁ (1 : ℝ) x₁ y₁ (x * z) := by
  have hy₂ : 0 < y₂ := lt_trans hx₂ hxy₂
  have hyx₂ : 0 < y₂ - x₂ := sub_pos.mpr hxy₂
  have hg_pos : 0 < Real.Gamma x₂ * Real.Gamma (y₂ - x₂) / Real.Gamma y₂ := by
    have := Real.Gamma_pos_of_pos hx₂
    have := Real.Gamma_pos_of_pos hyx₂
    have := Real.Gamma_pos_of_pos hy₂
    positivity
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ((ascPochhammer ℝ n).eval x₁ / (ascPochhammer ℝ n).eval y₁) * z ^ n *
      (x ^ (x₂ + n - 1) * (1 - x) ^ (y₂ - x₂ - 1))
  let w : ℕ → ℝ → ℝ := fun n x ↦ |z| ^ n * (x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 1)) := by
    intro n
    have hint := realBetaIntegral_convergent (a := x₂ + n) (b := y₂ - x₂) (by positivity) hyx₂
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    exact hint.aestronglyMeasurable.const_mul _
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), ‖F n x‖ ≤ w n x := by
    intro n
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    obtain ⟨hpoch_nonneg, hpoch_le⟩ := ascPochhammer_ratio_nonneg_le_one hx₁ hxy₁ n
    have hxpow : x ^ (x₂ + n - 1) = x ^ (x₂ - 1) * x ^ n := by
      have : x₂ + n - 1 = (x₂ - 1) + (n : ℝ) := by ring
      rw [this, Real.rpow_add hx0, Real.rpow_natCast]
    have hxn_le : x ^ n ≤ 1 := pow_le_one₀ hx0.le hx.2.le
    simp only [F, w, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg hpoch_nonneg, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      abs_of_pos (Real.rpow_pos_of_pos h1x _)]
    rw [hxpow]
    calc
      (ascPochhammer ℝ n).eval x₁ / (ascPochhammer ℝ n).eval y₁ * |z| ^ n *
          (x ^ (x₂ - 1) * x ^ n * (1 - x) ^ (y₂ - x₂ - 1))
        ≤ 1 * |z| ^ n * (x ^ (x₂ - 1) * 1 * (1 - x) ^ (y₂ - x₂ - 1)) := by gcongr
      _ = |z| ^ n * (x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1)) := by ring
  have hw_sum : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)), Summable (fun n ↦ w n x) := by
    filter_upwards with x
    exact (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_right _
  have hw_int : Integrable (fun x ↦ ∑' n, w n x) (volume.restrict (Ioc 0 1)) := by
    have hint := realBetaIntegral_convergent hx₂ hyx₂
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    have heq : (fun x ↦ ∑' n, w n x) =
        fun x ↦ (1 - |z|)⁻¹ * (x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1)) := by
      ext x
      simp only [w, tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg z) hz]
    rw [heq]
    exact hint.const_mul _
  have hsum_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 1)),
      HasSum (fun n ↦ F n x)
        (x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1) * ₂F₁ (1 : ℝ) x₁ y₁ (x * z)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hsummable : Summable (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval x₁ / (ascPochhammer ℝ n).eval y₁) * (x * z) ^ n) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ |z| ^ n)
        (summable_geometric_of_lt_one (abs_nonneg z) hz) fun n ↦ ?_
      obtain ⟨hpoch_nonneg, hpoch_le⟩ := ascPochhammer_ratio_nonneg_le_one hx₁ hxy₁ n
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hpoch_nonneg,
        abs_of_pos hx0, mul_pow]
      have hxn_le : x ^ n ≤ 1 := pow_le_one₀ hx0.le hx.2.le
      calc
        (ascPochhammer ℝ n).eval x₁ / (ascPochhammer ℝ n).eval y₁ * (x ^ n * |z| ^ n)
          ≤ 1 * (1 * |z| ^ n) := by gcongr
        _ = |z| ^ n := by ring
    have hhs := hsummable.hasSum
    rw [← ordinaryHypergeometric_one_eq_tsum] at hhs
    have hmul := hhs.mul_left (x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1))
    convert hmul using 2 with n
    · simp only [F]
      have hxpow : x ^ (x₂ + n - 1) = x ^ (x₂ - 1) * x ^ n := by
        have : x₂ + n - 1 = (x₂ - 1) + (n : ℝ) := by ring
        rw [this, Real.rpow_add hx0, Real.rpow_natCast]
      rw [hxpow, mul_pow]
      ring
  have hdom := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 1))
    w hF_meas hbound hw_sum hw_int hsum_pt
  have hterm : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1, F n x) =
      (Real.Gamma x₂ * Real.Gamma (y₂ - x₂) / Real.Gamma y₂) *
        (((ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ /
          ((ascPochhammer ℝ n).eval y₁ * (ascPochhammer ℝ n).eval y₂)) * z ^ n) := by
    intro n
    simp only [F, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    rw [integral_rpow_add_nat_mul_one_sub_rpow hx₂ hxy₂ n]
    ring
  simp_rw [hterm] at hdom
  have hdom_scaled := hdom.mul_left (Real.Gamma y₂ / (Real.Gamma x₂ * Real.Gamma (y₂ - x₂)))
  have hcancel : (Real.Gamma y₂ / (Real.Gamma x₂ * Real.Gamma (y₂ - x₂))) *
      (Real.Gamma x₂ * Real.Gamma (y₂ - x₂) / Real.Gamma y₂) = 1 := by
    field_simp [hg_pos.ne']
  have hdom_final : HasSum
      (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval x₁ * (ascPochhammer ℝ n).eval x₂ /
          ((ascPochhammer ℝ n).eval y₁ * (ascPochhammer ℝ n).eval y₂)) * z ^ n)
      ((Real.Gamma y₂ / (Real.Gamma x₂ * Real.Gamma (y₂ - x₂))) *
        ∫ x : ℝ in (0 : ℝ)..1,
          x ^ (x₂ - 1) * (1 - x) ^ (y₂ - x₂ - 1) * ₂F₁ (1 : ℝ) x₁ y₁ (x * z)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    convert hdom_scaled using 2 with n
    rw [← mul_assoc, hcancel, one_mul]
  rw [hypergeometric3F2_one_eq_tsum, hdom_final.tsum_eq]

end Papers.arxiv_2402_08693
