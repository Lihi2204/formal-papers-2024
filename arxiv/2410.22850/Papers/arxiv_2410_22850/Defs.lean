module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v2), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Core Definitions, Integral Representations, and Decay Bounds for Nearly Trigonometric Functions

Foundational definitions and analytical APIs for the generalized trigonometric, exponential,
Gaussian, and auxiliary power series in Curcio, Dattoli, Di Palma, Natalini, and Ricci
(`arXiv:2410.22850v2`):

1. Real and complex Pochhammer symbols (`realPochhammer`, `complexPochhammer`) and natural-index
   agreement with `ascPochhammer`.
2. Series definitions and analytic APIs (`hasSum`, `analyticOnNhd`, `contDiff`, `continuous`,
   `hasDerivAt`, parity, zero evaluations, and `₁F₂` links) for `complexNearlyCos`, `nearlyCos`,
   `complexNearlySin`, `nearlySin`, `complexNearlyExp`, `nearlyExp`, `nearlyCosDerivAux`,
   `nearlyCosPower`, `nearlyGauss`, and `nearlyHalfGauss`.
3. Beta-kernel integral representations for `m > 0` (`complexNearlyExp_eq_integral`,
   `nearlyCos_eq_integral`, `nearlySin_eq_integral`, `nearlyGauss_eq_integral`).
4. Uniform and algebraic decay bounds (`abs_nearlyCos_le_of_pos`, `abs_nearlyCos_le_of_one_lt`,
   `abs_nearlySin_le_of_pos`).

## Source correspondence

* `main.tex` (`arXiv:2410.22850v2`):
  `\label{GrindEQ__1_}` (`realPochhammer`, `nearlyCos`), `\label{GrindEQ__7_}`
  (`realPochhammer_neg_one`), `\label{GrindEQ__10_}` & `\label{GrindEQ__32_}` (`nearlySin`,
  `complexNearlyExp_I_mul`), `\label{GrindEQ__15_}` (`nearlyCosDerivAux`), `\label{GrindEQ__16_}`
  & `\label{GrindEQ__17_}` (`nearlyCosPower`), `\label{GrindEQ__19_}` (`nearlyGauss`),
  `\label{GrindEQ__23b_}` (`nearlyHalfGauss`), `\label{GrindEQ__31_}` (`nearlyExp`).

## Formalization Notes

* Equation `\label{GrindEQ__10_}` (`main.tex:239`) retains `(-1)^r` in the middle umbral sum
  but carries an extraneous leading `-` sign (evaluating to `-\sin_m(x)` rather than
  `+\sin_m(x)`), while the RHS shifts the denominator to `(m + 1)_{2r+2}` and multiplies by
  `\cos_m(x)`; `nearlySin` and `complexNearlySin` follow the mathematically consistent series
  matching `\label{GrindEQ__24b_}`, and `\label{GrindEQ__32_}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter Finset MeasureTheory Polynomial Topology
open scoped ContDiff Interval Nat

/-! ### 1. Private Algebraic and Analytic Helpers -/

private lemma ofReal_add_natCast_ne_zero {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (k : ℕ) : (m : ℂ) + 1 + (k : ℂ) ≠ 0 := by exact_mod_cast hm k

private lemma add_one_add_natCast_ne_zero_of_pos {m : ℝ} (hm : 0 < m) (k : ℕ) :
    m + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma half_add_one_ne_zero {K : Type*} [Field K] [CharZero K] {m : K}
    (hm : ∀ k : ℕ, m + 1 + (k : K) ≠ 0) (n : ℕ) : (m + 1) / 2 + (n : K) ≠ 0 := fun h ↦
  hm (2 * n) (by push_cast; linear_combination 2 * h)

private lemma half_add_two_ne_zero {K : Type*} [Field K] [CharZero K] {m : K}
    (hm : ∀ k : ℕ, m + 1 + (k : K) ≠ 0) (n : ℕ) : (m + 2) / 2 + (n : K) ≠ 0 := fun h ↦
  hm (2 * n + 1) (by push_cast; linear_combination 2 * h)

private lemma shift_add_one_ne_zero {K : Type*} [Field K] {m : K}
    (hm : ∀ k : ℕ, m + 1 + (k : K) ≠ 0) (k : ℕ) : (m + 1) + 1 + (k : K) ≠ 0 := fun h ↦
  hm (k + 1) (by push_cast; linear_combination h)

private lemma ascPochhammer_eval_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma prod_range_add_eq_ascPochhammer {K : Type*} [CommSemiring K] (d : K) (n : ℕ) :
    ∏ j ∈ Finset.range n, (d + (j : K)) = (ascPochhammer K n).eval d := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval]

private lemma ascPochhammer_eval_add_mul {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + (m : R)) := by
  rw [← ascPochhammer_mul]
  have hm : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [eval_mul, hm, ascPochhammer_eval_comp]; simp

private lemma hasSum_of_complex_ofReal {f : ℕ → ℝ} {F : ℕ → ℂ} {s : ℝ}
    (hF : HasSum F (s : ℂ)) (hf : ∀ r : ℕ, F r = (f r : ℂ)) : HasSum f s := by
  refine (Complex.hasSum_re hF).congr_fun fun r ↦ ?_
  rw [hf r, Complex.ofReal_re]

private lemma neg_sq_div_four_pow {K : Type*} [Field K] (z : K) (r : ℕ) :
    (-z ^ 2 / 4) ^ r = (-1 : K) ^ r * z ^ (2 * r) / (2 : K) ^ (2 * r) := by
  rw [show -z ^ 2 / 4 = (-1 : K) * z ^ 2 / (2 : K) ^ 2 by ring, div_pow, mul_pow,
    ← pow_mul, ← pow_mul]

/-! ### 2. Pochhammer Symbols and Gamma Ratios -/

/-- The rising Pochhammer symbol `(d)_r = Γ(d + r) / Γ(d)` on `ℝ`. -/
def realPochhammer (d r : ℝ) : ℝ := Real.Gamma (d + r) / Real.Gamma d

/-- Defining formula for `realPochhammer`. -/
theorem realPochhammer_def (d r : ℝ) :
    realPochhammer d r = Real.Gamma (d + r) / Real.Gamma d := by rfl

/-- The rising Pochhammer symbol `(d)_r = Γ(d + r) / Γ(d)` on `ℂ`. -/
def complexPochhammer (d r : ℂ) : ℂ := Complex.Gamma (d + r) / Complex.Gamma d

/-- Defining formula for `complexPochhammer`. -/
theorem complexPochhammer_def (d r : ℂ) :
    complexPochhammer d r = Complex.Gamma (d + r) / Complex.Gamma d := by rfl

@[simp] theorem realPochhammer_zero_right {d : ℝ} (hd : ∀ k : ℕ, d ≠ -(k : ℝ)) :
    realPochhammer d 0 = 1 := by
  rw [realPochhammer_def, add_zero, div_self (Real.Gamma_ne_zero hd)]

@[simp] theorem complexPochhammer_zero_right {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(k : ℂ)) :
    complexPochhammer d 0 = 1 := by
  rw [complexPochhammer_def, add_zero, div_self (Complex.Gamma_ne_zero hd)]

/-- At nonnegative integer shifts `n : ℕ`, `realPochhammer d n` equals
`(ascPochhammer ℝ n).eval d` whenever `d` is not a nonpositive integer. -/
theorem realPochhammer_natCast {d : ℝ} (hd : ∀ k : ℕ, d ≠ -(k : ℝ)) (n : ℕ) :
    realPochhammer d (n : ℝ) = (ascPochhammer ℝ n).eval d := by
  rw [realPochhammer_def]; exact Real.Gamma_add_nat_div_Gamma_eq d hd

/-- At nonnegative integer shifts `n : ℕ`, `complexPochhammer d n` equals
`(ascPochhammer ℂ n).eval d` whenever `d` is not a nonpositive integer. -/
theorem complexPochhammer_natCast {d : ℂ} (hd : ∀ k : ℕ, d ≠ -(k : ℂ)) (n : ℕ) :
    complexPochhammer d (n : ℂ) = (ascPochhammer ℂ n).eval d := by
  rw [complexPochhammer_def]; exact Complex.Gamma_add_nat_div_Gamma_eq d hd

/-- Negative-unit Pochhammer evaluation `(m + 1)_{-1} = 1 / m` when `m ≠ 0` and `m + 1 ∉ -ℕ`. -/
theorem realPochhammer_neg_one {m : ℝ} (hm : m ≠ 0) (hm_neg : ∀ k : ℕ, m + 1 ≠ -(k : ℝ)) :
    realPochhammer (m + 1) (-1) = 1 / m := by
  rw [realPochhammer_def, add_neg_cancel_right, Real.Gamma_add_one hm]
  have hm_ne : Real.Gamma m ≠ 0 := Real.Gamma_ne_zero fun k hk ↦ by
    cases k with
    | zero => exact hm (by simpa using hk)
    | succ k => exact hm_neg k (by push_cast at hk ⊢; linarith)
  field_simp [hm, hm_ne]

/-- Positive-parameter specialization `(m + 1)_{-1} = 1 / m` for `0 < m`. -/
theorem realPochhammer_neg_one_of_pos {m : ℝ} (hm : 0 < m) :
    realPochhammer (m + 1) (-1) = 1 / m :=
  realPochhammer_neg_one hm.ne' fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Positivity of `(ascPochhammer ℝ n).eval (m + 1)` whenever `-1 < m`. -/
theorem ascPochhammer_eval_pos_of_gt_neg_one {m : ℝ} (hm : -1 < m) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (m + 1) :=
  ascPochhammer_pos n (m + 1) (by linarith)

/-- Nonvanishing of `(ascPochhammer K n).eval (m + 1)` in an integral domain whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem ascPochhammer_eval_add_one_ne_zero {K : Type*} [CommRing K] [IsDomain K] {m : K}
    (hm : ∀ k : ℕ, m + 1 + (k : K) ≠ 0) (n : ℕ) :
    (ascPochhammer K n).eval (m + 1) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hm k (by rw [hkc, add_neg_cancel])

/-- Real-to-complex compatibility of `ascPochhammer` evaluations. -/
theorem ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Doubling identity `(a)_{2n} = 2^{2n} (a/2)_n ((a+1)/2)_n`. -/
theorem ascPochhammer_eval_two_mul {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (ascPochhammer K (2 * n)).eval a =
      2 ^ (2 * n) * (ascPochhammer K n).eval (a / 2) *
        (ascPochhammer K n).eval ((a + 1) / 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast; ring

/-! ### 3. Core Nearly Trigonometric and Generalized Exponential Functions -/

/-- Complex nearly cosine `cos_m(z) = ∑' r, (-1) ^ r / (m + 1)_{2r} * z ^ (2r)`. -/
def complexNearlyCos (m z : ℂ) : ℂ :=
  ∑' r : ℕ, (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r)).eval (m + 1) * z ^ (2 * r)

/-- Defining series formula for `complexNearlyCos`. -/
theorem complexNearlyCos_def (m z : ℂ) :
    complexNearlyCos m z =
      ∑' r : ℕ, (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r)).eval (m + 1) * z ^ (2 * r) := by rfl

/-- Real nearly cosine `cos_m(x) = ∑' r, (-1) ^ r / (m + 1)_{2r} * x ^ (2r)`. -/
def nearlyCos (m x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * x ^ (2 * r)

/-- Defining series formula for `nearlyCos`. -/
theorem nearlyCos_def (m x : ℝ) :
    nearlyCos m x =
      ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * x ^ (2 * r) := by rfl

/-- Complex nearly sine `sin_m(z) = ∑' r, (-1) ^ r / (m + 1)_{2r + 1} * z ^ (2r + 1)`. -/
def complexNearlySin (m z : ℂ) : ℂ :=
  ∑' r : ℕ, (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r + 1)).eval (m + 1) * z ^ (2 * r + 1)

/-- Defining series formula for `complexNearlySin`. -/
theorem complexNearlySin_def (m z : ℂ) :
    complexNearlySin m z =
      ∑' r : ℕ, (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r + 1)).eval (m + 1) * z ^ (2 * r + 1) := by
  rfl

/-- Real nearly sine `sin_m(x) = ∑' r, (-1) ^ r / (m + 1)_{2r + 1} * x ^ (2r + 1)`. -/
def nearlySin (m x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 1)).eval (m + 1) * x ^ (2 * r + 1)

/-- Defining series formula for `nearlySin`. -/
theorem nearlySin_def (m x : ℝ) :
    nearlySin m x =
      ∑' r : ℕ, (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 1)).eval (m + 1) * x ^ (2 * r + 1) := by
  rfl

/-- Complex generalized exponential function `exp_m(z) = ∑' r, z ^ r / (m + 1)_r`. -/
def complexNearlyExp (m z : ℂ) : ℂ :=
  ∑' r : ℕ, z ^ r / (ascPochhammer ℂ r).eval (m + 1)

/-- Defining series formula for `complexNearlyExp`. -/
theorem complexNearlyExp_def (m z : ℂ) :
    complexNearlyExp m z = ∑' r : ℕ, z ^ r / (ascPochhammer ℂ r).eval (m + 1) := by rfl

/-- Real generalized exponential function `exp_m(x) = ∑' r, x ^ r / (m + 1)_r`. -/
def nearlyExp (m x : ℝ) : ℝ :=
  ∑' r : ℕ, x ^ r / (ascPochhammer ℝ r).eval (m + 1)

/-- Defining series formula for `nearlyExp`. -/
theorem nearlyExp_def (m x : ℝ) :
    nearlyExp m x = ∑' r : ℕ, x ^ r / (ascPochhammer ℝ r).eval (m + 1) := by rfl

/-- Auxiliary Bessel-type function appearing in higher derivatives of `nearlyCos`:
`j_{m,α}(x) = ∑' r, (-1) ^ r * x ^ (2r) * (1 + r)_α / (1 + m)_{2(r + α)}`. -/
def nearlyCosDerivAux (m : ℝ) (α : ℕ) (x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) * (ascPochhammer ℝ α).eval (1 + (r : ℝ)) /
    (ascPochhammer ℝ (2 * (r + α))).eval (1 + m)

/-- Defining series formula for `nearlyCosDerivAux`. -/
theorem nearlyCosDerivAux_def (m : ℝ) (α : ℕ) (x : ℝ) :
    nearlyCosDerivAux m α x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) * (ascPochhammer ℝ α).eval (1 + (r : ℝ)) /
        (ascPochhammer ℝ (2 * (r + α))).eval (1 + m) := by rfl

/-- Power-umbral generalized cosine function
`os_m^{(ν)}(x) = ∑' r, (-1) ^ r * (ν)_r / (r! * (1 + m)_{2r}) * x ^ (2r)`. -/
def nearlyCosPower (m ν x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
    ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) * x ^ (2 * r)

/-- Defining series formula for `nearlyCosPower`. -/
theorem nearlyCosPower_def (m ν x : ℝ) :
    nearlyCosPower m ν x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) * x ^ (2 * r) := by rfl

/-- Generalized umbral Gaussian function `e_m(x) = ∑' r, (-1) ^ r * x ^ (2r) / (1 + m)_r`. -/
def nearlyGauss (m x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) / (ascPochhammer ℝ r).eval (1 + m)

/-- Defining series formula for `nearlyGauss`. -/
theorem nearlyGauss_def (m x : ℝ) :
    nearlyGauss m x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * x ^ (2 * r) / (ascPochhammer ℝ r).eval (1 + m) := by rfl

/-- Half-order Gaussian-type integral kernel
`e_m^{(1/2)}(z) = ∑' r, (-1) ^ r * Γ(r / 2 + 1) / (r! * Γ(m + r + 1)) * z ^ r`. -/
def nearlyHalfGauss (m : ℝ) (z : ℂ) : ℂ :=
  ∑' r : ℕ, (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) /
    ((r ! : ℂ) * Complex.Gamma ((m : ℂ) + (r : ℂ) + 1)) * z ^ r

/-- Defining series formula for `nearlyHalfGauss`. -/
theorem nearlyHalfGauss_def (m : ℝ) (z : ℂ) :
    nearlyHalfGauss m z =
      ∑' r : ℕ, (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) /
        ((r ! : ℂ) * Complex.Gamma ((m : ℂ) + (r : ℂ) + 1)) * z ^ r := by rfl

/-! ### 4. Real-Complex Compatibility and Hypergeometric Links -/

/-- On real arguments and parameters, `complexNearlyCos` coerces from `nearlyCos`. -/
theorem complexNearlyCos_ofReal (m x : ℝ) :
    complexNearlyCos (m : ℂ) (x : ℂ) = (nearlyCos m x : ℂ) := by
  rw [complexNearlyCos_def, nearlyCos_def, Complex.ofReal_tsum]
  exact tsum_congr fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- Real part identity `nearlyCos m x = (complexNearlyCos m x).re`. -/
theorem nearlyCos_eq_re (m x : ℝ) :
    nearlyCos m x = (complexNearlyCos (m : ℂ) (x : ℂ)).re := by
  rw [complexNearlyCos_ofReal, Complex.ofReal_re]

/-- On real arguments and parameters, `complexNearlySin` coerces from `nearlySin`. -/
theorem complexNearlySin_ofReal (m x : ℝ) :
    complexNearlySin (m : ℂ) (x : ℂ) = (nearlySin m x : ℂ) := by
  rw [complexNearlySin_def, nearlySin_def, Complex.ofReal_tsum]
  exact tsum_congr fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- Real part identity `nearlySin m x = (complexNearlySin m x).re`. -/
theorem nearlySin_eq_re (m x : ℝ) :
    nearlySin m x = (complexNearlySin (m : ℂ) (x : ℂ)).re := by
  rw [complexNearlySin_ofReal, Complex.ofReal_re]

/-- On real arguments and parameters, `complexNearlyExp` coerces from `nearlyExp`. -/
theorem complexNearlyExp_ofReal (m x : ℝ) :
    complexNearlyExp (m : ℂ) (x : ℂ) = (nearlyExp m x : ℂ) := by
  rw [complexNearlyExp_def, nearlyExp_def, Complex.ofReal_tsum]
  exact tsum_congr fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- Real part identity `nearlyExp m x = (complexNearlyExp m x).re`. -/
theorem nearlyExp_eq_re (m x : ℝ) :
    nearlyExp m x = (complexNearlyExp (m : ℂ) (x : ℂ)).re := by
  rw [complexNearlyExp_ofReal, Complex.ofReal_re]

private lemma complexNearlyCos_term_eq (m z : ℂ) (r : ℕ) :
    (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r)).eval (m + 1) * z ^ (2 * r) =
      (ascPochhammer ℂ r).eval 1 /
        ((ascPochhammer ℂ r).eval ((m + 1) / 2) *
          (ascPochhammer ℂ r).eval ((m + 2) / 2) * (r ! : ℂ)) * (-z ^ 2 / 4) ^ r := by
  rw [ascPochhammer_eval_one ℂ r, ascPochhammer_eval_two_mul (m + 1) r,
    show (m + 1 + 1) / 2 = (m + 2) / 2 by ring, neg_sq_div_four_pow]
  field_simp [pow_ne_zero (2 * r) (two_ne_zero (α := ℂ)),
    Nat.cast_ne_zero.mpr r.factorial_ne_zero]

/-- Link between `complexNearlyCos` and `Complex.hypergeometric1F2`:
`cos_m(z) = ₁F₂(1; (m + 1) / 2, (m + 2) / 2; -z ^ 2 / 4)`. -/
theorem complexNearlyCos_eq_hypergeometric1F2 (m z : ℂ) :
    complexNearlyCos m z =
      Complex.hypergeometric1F2 1 ((m + 1) / 2) ((m + 2) / 2) (-z ^ 2 / 4) := by
  rw [complexNearlyCos_def, Complex.hypergeometric1F2_def]
  exact tsum_congr (complexNearlyCos_term_eq m z)

/-- Link between `nearlyCos` and `Real.hypergeometric1F2`:
`cos_m(x) = ₁F₂(1; (m + 1) / 2, (m + 2) / 2; -x ^ 2 / 4)`. -/
theorem nearlyCos_eq_hypergeometric1F2 (m x : ℝ) :
    nearlyCos m x = Real.hypergeometric1F2 1 ((m + 1) / 2) ((m + 2) / 2) (-x ^ 2 / 4) := by
  rw [nearlyCos_eq_re, Real.hypergeometric1F2_def, complexNearlyCos_eq_hypergeometric1F2]
  push_cast; rfl

/-- Shift identity `sin_m(z) = z / (m + 1) * cos_{m + 1}(z)` on `ℂ`. -/
theorem complexNearlySin_eq_mul_complexNearlyCos (m z : ℂ) :
    complexNearlySin m z = z / (m + 1) * complexNearlyCos (m + 1) z := by
  rw [complexNearlySin_def, complexNearlyCos_def, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [ascPochhammer_eval_succ_left (2 * r) (m + 1), pow_succ']
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Shift identity `sin_m(x) = x / (m + 1) * cos_{m + 1}(x)` on `ℝ`. -/
theorem nearlySin_eq_mul_nearlyCos (m x : ℝ) :
    nearlySin m x = x / (m + 1) * nearlyCos (m + 1) x := by
  rw [nearlySin_def, nearlyCos_def, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [ascPochhammer_eval_succ_left (2 * r) (m + 1), pow_succ']
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Link between `nearlySin` and `Real.hypergeometric1F2`:
`sin_m(x) = x / (m + 1) * ₁F₂(1; (m + 2) / 2, (m + 3) / 2; -x ^ 2 / 4)`. -/
theorem nearlySin_eq_hypergeometric1F2 (m x : ℝ) :
    nearlySin m x =
      x / (m + 1) * Real.hypergeometric1F2 1 ((m + 2) / 2) ((m + 3) / 2) (-x ^ 2 / 4) := by
  rw [nearlySin_eq_mul_nearlyCos, nearlyCos_eq_hypergeometric1F2,
    show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring]

/-- Identification `e_m(x) = exp_m(-x ^ 2)`. -/
theorem nearlyGauss_eq_nearlyExp (m x : ℝ) :
    nearlyGauss m x = nearlyExp m (-x ^ 2) := by
  rw [nearlyGauss_def, nearlyExp_def]
  refine tsum_congr fun r ↦ ?_
  rw [add_comm 1 m, ← neg_one_mul (x ^ 2), mul_pow, ← pow_mul]

private lemma nearlyCosPower_term_eq (m ν x : ℝ) (r : ℕ) :
    (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) * x ^ (2 * r) =
      (ascPochhammer ℝ r).eval ν / ((ascPochhammer ℝ r).eval ((m + 1) / 2) *
        (ascPochhammer ℝ r).eval ((m + 2) / 2) * (r ! : ℝ)) * (-x ^ 2 / 4) ^ r := by
  rw [add_comm 1 m, ascPochhammer_eval_two_mul (m + 1) r,
    show (m + 1 + 1) / 2 = (m + 2) / 2 by ring, neg_sq_div_four_pow]
  field_simp [pow_ne_zero (2 * r) (two_ne_zero (α := ℝ))]

private lemma real_hypergeometric1F2_eq_tsum (a b₁ b₂ z : ℝ) :
    Real.hypergeometric1F2 a b₁ b₂ z =
      ∑' r : ℕ, (ascPochhammer ℝ r).eval a /
        ((ascPochhammer ℝ r).eval b₁ * (ascPochhammer ℝ r).eval b₂ * (r ! : ℝ)) * z ^ r := by
  rw [Real.hypergeometric1F2_def, Complex.hypergeometric1F2_def,
    tsum_congr fun r ↦ show _ = (((ascPochhammer ℝ r).eval a / ((ascPochhammer ℝ r).eval b₁ *
      (ascPochhammer ℝ r).eval b₂ * (r ! : ℝ)) * z ^ r : ℝ) : ℂ) from by
      push_cast [ofReal_ascPochhammer_eval]; rfl, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Link between `nearlyCosPower` and `Real.hypergeometric1F2`:
`os_m^{(ν)}(x) = ₁F₂(ν; (m + 1) / 2, (m + 2) / 2; -x ^ 2 / 4)`. -/
theorem nearlyCosPower_eq_hypergeometric1F2 (m ν x : ℝ) :
    nearlyCosPower m ν x =
      Real.hypergeometric1F2 ν ((m + 1) / 2) ((m + 2) / 2) (-x ^ 2 / 4) := by
  rw [nearlyCosPower_def, real_hypergeometric1F2_eq_tsum]
  exact tsum_congr (nearlyCosPower_term_eq m ν x)

private lemma nearlyCosDerivAux_term_eq (m : ℝ) (α : ℕ) (x : ℝ) (r : ℕ) :
    (-1 : ℝ) ^ r * x ^ (2 * r) * (ascPochhammer ℝ α).eval (1 + (r : ℝ)) /
        (ascPochhammer ℝ (2 * (r + α))).eval (1 + m) =
      (α ! : ℝ) / (ascPochhammer ℝ (2 * α)).eval (1 + m) *
        ((ascPochhammer ℝ r).eval ((α : ℝ) + 1) /
          ((ascPochhammer ℝ r).eval ((m + 2 * (α : ℝ) + 1) / 2) *
            (ascPochhammer ℝ r).eval ((m + 2 * (α : ℝ) + 2) / 2) * (r ! : ℝ)) *
          (-x ^ 2 / 4) ^ r) := by
  have hfac : (r ! : ℝ) * (ascPochhammer ℝ α).eval ((r : ℝ) + 1) =
      (α ! : ℝ) * (ascPochhammer ℝ r).eval ((α : ℝ) + 1) := by
    rw [show (r ! : ℝ) * (ascPochhammer ℝ α).eval ((r : ℝ) + 1) = (((r + α)! : ℕ) : ℝ) from by
        exact_mod_cast factorial_mul_ascPochhammer ℝ r α,
      add_comm r α]
    exact_mod_cast (factorial_mul_ascPochhammer ℝ α r).symm
  have hswap : (ascPochhammer ℝ α).eval (1 + (r : ℝ)) =
      (α ! : ℝ) * (ascPochhammer ℝ r).eval ((α : ℝ) + 1) / (r ! : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero)).mpr
      (by rw [mul_comm, add_comm 1 (r : ℝ), hfac])
  have hpoch_den : (ascPochhammer ℝ (2 * (r + α))).eval (1 + m) =
      (ascPochhammer ℝ (2 * α)).eval (1 + m) * (2 : ℝ) ^ (2 * r) *
        (ascPochhammer ℝ r).eval ((m + 2 * (α : ℝ) + 1) / 2) *
          (ascPochhammer ℝ r).eval ((m + 2 * (α : ℝ) + 2) / 2) := by
    rw [show 2 * (r + α) = 2 * α + 2 * r by ring, ascPochhammer_eval_add_mul,
      ascPochhammer_eval_two_mul (1 + m + ((2 * α : ℕ) : ℝ)) r,
      show (1 + m + ((2 * α : ℕ) : ℝ)) / 2 = (m + 2 * (α : ℝ) + 1) / 2 by push_cast; ring,
      show (1 + m + ((2 * α : ℕ) : ℝ) + 1) / 2 = (m + 2 * (α : ℝ) + 2) / 2 by push_cast; ring]
    ring
  rw [hpoch_den, neg_sq_div_four_pow, hswap]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Link between `nearlyCosDerivAux` and `Real.hypergeometric1F2`:
`j_{m,α}(x) = α! / (1 + m)_{2α} * ₁F₂(α + 1; (m + 2α + 1)/2, (m + 2α + 2)/2; -x ^ 2 / 4)`. -/
theorem nearlyCosDerivAux_eq_hypergeometric1F2 (m : ℝ) (α : ℕ) (x : ℝ) :
    nearlyCosDerivAux m α x =
      (α ! : ℝ) / (ascPochhammer ℝ (2 * α)).eval (1 + m) *
        Real.hypergeometric1F2 ((α : ℝ) + 1) ((m + 2 * (α : ℝ) + 1) / 2)
          ((m + 2 * (α : ℝ) + 2) / 2) (-x ^ 2 / 4) := by
  rw [nearlyCosDerivAux_def, real_hypergeometric1F2_eq_tsum, ← tsum_mul_left]
  exact tsum_congr (nearlyCosDerivAux_term_eq m α x)

private lemma complexNearlyExp_term_eq {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ)
    (r : ℕ) :
    Complex.Gamma (m + 1) * (Complex.regularizedHGFunCoeff {1} {m + 1} r * z ^ r) =
      z ^ r / (ascPochhammer ℂ r).eval (m + 1) := by
  have hm' : ∀ k : ℕ, m + 1 ≠ -(k : ℂ) := fun k hk ↦ hm k (by linear_combination hk)
  have hG : Complex.Gamma (m + 1) ≠ 0 := Complex.Gamma_ne_zero hm'
  have hG_r : Complex.Gamma (m + 1 + r) =
      (ascPochhammer ℂ r).eval (m + 1) * Complex.Gamma (m + 1) :=
    (div_eq_iff hG).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := r) (m + 1) hm')
  rw [Complex.regularizedHGFunCoeff_one_singleton, hG_r]; field_simp [hG]

private lemma complexNearlyExp_eq_Gamma_mul_regularizedHGFun {m : ℂ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    complexNearlyExp m z = Complex.Gamma (m + 1) * Complex.regularizedHGFun {1} {m + 1} z := by
  have hreg := (Complex.hasSum_regularizedHGFun (a := {1}) (b := {m + 1}) (by simp) z).mul_left
    (Complex.Gamma (m + 1))
  rw [complexNearlyExp_def]
  exact (hreg.congr_fun fun r ↦ (complexNearlyExp_term_eq hm z r).symm).tsum_eq

/-! ### 5. Zero Evaluations, Parameter Specializations, and Parity -/

@[simp] theorem complexNearlyCos_zero_arg (m : ℂ) : complexNearlyCos m 0 = 1 := by
  rw [complexNearlyCos_def, tsum_eq_single 0] <;> simp +contextual
@[simp] theorem nearlyCos_zero_arg (m : ℝ) : nearlyCos m 0 = 1 := by
  rw [nearlyCos_eq_re, Complex.ofReal_zero, complexNearlyCos_zero_arg, Complex.one_re]
@[simp] theorem complexNearlySin_zero_arg (m : ℂ) : complexNearlySin m 0 = 0 := by
  simp [complexNearlySin_def]
@[simp] theorem nearlySin_zero_arg (m : ℝ) : nearlySin m 0 = 0 := by
  simp [nearlySin_def]
@[simp] theorem complexNearlyExp_zero_arg (m : ℂ) : complexNearlyExp m 0 = 1 := by
  rw [complexNearlyExp_def, tsum_eq_single 0] <;> simp +contextual
@[simp] theorem nearlyExp_zero_arg (m : ℝ) : nearlyExp m 0 = 1 := by
  rw [nearlyExp_eq_re, Complex.ofReal_zero, complexNearlyExp_zero_arg, Complex.one_re]
@[simp] theorem nearlyCosDerivAux_zero_arg (m : ℝ) (α : ℕ) :
    nearlyCosDerivAux m α 0 = (α ! : ℝ) / (ascPochhammer ℝ (2 * α)).eval (1 + m) := by
  rw [nearlyCosDerivAux_def, tsum_eq_single 0]
  · simp [ascPochhammer_eval_one]
  · intro r hr; simp [zero_pow (by omega : 2 * r ≠ 0)]
@[simp] theorem nearlyCosPower_zero_arg (m ν : ℝ) : nearlyCosPower m ν 0 = 1 := by
  rw [nearlyCosPower_eq_hypergeometric1F2]; simp
@[simp] theorem nearlyGauss_zero_arg (m : ℝ) : nearlyGauss m 0 = 1 := by
  rw [nearlyGauss_eq_nearlyExp]; simp
@[simp] theorem nearlyHalfGauss_zero_arg (m : ℝ) :
    nearlyHalfGauss m 0 = (Complex.Gamma ((m : ℂ) + 1))⁻¹ := by
  rw [nearlyHalfGauss_def, tsum_eq_single 0] <;> simp +contextual

@[simp] theorem complexNearlyCos_zero_param (z : ℂ) : complexNearlyCos 0 z = Complex.cos z := by
  rw [complexNearlyCos_def, Complex.cos_eq_tsum]
  exact tsum_congr fun r ↦ by rw [zero_add, ascPochhammer_eval_one]; ring
@[simp] theorem nearlyCos_zero_param (x : ℝ) : nearlyCos 0 x = Real.cos x := by
  rw [nearlyCos_eq_re, Complex.ofReal_zero, complexNearlyCos_zero_param, ← Complex.cos_ofReal_re]
@[simp] theorem complexNearlySin_zero_param (z : ℂ) : complexNearlySin 0 z = Complex.sin z := by
  rw [complexNearlySin_def, Complex.sin_eq_tsum]
  exact tsum_congr fun r ↦ by rw [zero_add, ascPochhammer_eval_one]; ring
@[simp] theorem nearlySin_zero_param (x : ℝ) : nearlySin 0 x = Real.sin x := by
  rw [nearlySin_eq_re, Complex.ofReal_zero, complexNearlySin_zero_param, ← Complex.sin_ofReal_re]
@[simp] theorem complexNearlyExp_zero_param (z : ℂ) : complexNearlyExp 0 z = Complex.exp z := by
  rw [complexNearlyExp_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun r ↦ by rw [zero_add, ascPochhammer_eval_one]
@[simp] theorem nearlyExp_zero_param (x : ℝ) : nearlyExp 0 x = Real.exp x := by
  rw [nearlyExp_eq_re, Complex.ofReal_zero, complexNearlyExp_zero_param,
    ← Complex.ofReal_exp, Complex.ofReal_re]
@[simp] theorem nearlyGauss_zero_param (x : ℝ) : nearlyGauss 0 x = Real.exp (-x ^ 2) := by
  rw [nearlyGauss_eq_nearlyExp, nearlyExp_zero_param]
@[simp] theorem nearlyCosPower_one_param (m x : ℝ) : nearlyCosPower m 1 x = nearlyCos m x := by
  rw [nearlyCosPower_def, nearlyCos_def]
  exact tsum_congr fun r ↦ by
    rw [ascPochhammer_eval_one, add_comm 1 m]
    field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]
@[simp] theorem nearlyCosPower_zero_param_right (m x : ℝ) : nearlyCosPower m 0 x = 1 := by
  rw [nearlyCosPower_eq_hypergeometric1F2, Real.hypergeometric1F2_zero_left]

@[simp] theorem complexNearlyCos_neg (m z : ℂ) :
    complexNearlyCos m (-z) = complexNearlyCos m z := by simp [complexNearlyCos_def]
@[simp] theorem nearlyCos_neg (m x : ℝ) : nearlyCos m (-x) = nearlyCos m x := by
  simp [nearlyCos_def]
@[simp] theorem complexNearlySin_neg (m z : ℂ) :
    complexNearlySin m (-z) = -complexNearlySin m z := by
  rw [complexNearlySin_eq_mul_complexNearlyCos, complexNearlySin_eq_mul_complexNearlyCos,
    complexNearlyCos_neg]; ring
@[simp] theorem nearlySin_neg (m x : ℝ) : nearlySin m (-x) = -nearlySin m x := by
  rw [nearlySin_eq_mul_nearlyCos, nearlySin_eq_mul_nearlyCos, nearlyCos_neg]; ring
@[simp] theorem nearlyCosDerivAux_neg (m : ℝ) (α : ℕ) (x : ℝ) :
    nearlyCosDerivAux m α (-x) = nearlyCosDerivAux m α x := by simp [nearlyCosDerivAux_def]
@[simp] theorem nearlyCosPower_neg (m ν x : ℝ) :
    nearlyCosPower m ν (-x) = nearlyCosPower m ν x := by simp [nearlyCosPower_def]
@[simp] theorem nearlyGauss_neg (m x : ℝ) : nearlyGauss m (-x) = nearlyGauss m x := by
  simp [nearlyGauss_def]

/-! ### 6. Convergent Series (`HasSum`) and Euler-Type Complex Decomposition -/

/-- The defining series of `complexNearlyCos m z` sums to `complexNearlyCos m z` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_complexNearlyCos {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    HasSum (fun r : ℕ ↦ (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r)).eval (m + 1) * z ^ (2 * r))
      (complexNearlyCos m z) := by
  have h := Complex.hasSum_hypergeometric1F2 1
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm) (-z ^ 2 / 4)
  rw [← complexNearlyCos_eq_hypergeometric1F2] at h
  exact h.congr_fun (complexNearlyCos_term_eq m z)

/-- The defining series of `nearlyCos m x` sums to `nearlyCos m x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * x ^ (2 * r))
      (nearlyCos m x) :=
  hasSum_of_complex_ofReal
    (by rw [← complexNearlyCos_ofReal]
        exact hasSum_complexNearlyCos (ofReal_add_natCast_ne_zero hm) (x : ℂ))
    fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- The defining series of `complexNearlySin m z` sums to `complexNearlySin m z` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_complexNearlySin {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℂ) ^ r / (ascPochhammer ℂ (2 * r + 1)).eval (m + 1) * z ^ (2 * r + 1))
      (complexNearlySin m z) := by
  have h := (hasSum_complexNearlyCos (shift_add_one_ne_zero hm) z).mul_left (z / (m + 1))
  rw [← complexNearlySin_eq_mul_complexNearlyCos] at h
  refine h.congr_fun fun r ↦ ?_
  rw [ascPochhammer_eval_succ_left (2 * r) (m + 1), pow_succ']
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- The defining series of `nearlySin m x` sums to `nearlySin m x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlySin {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r + 1)).eval (m + 1) * x ^ (2 * r + 1))
      (nearlySin m x) :=
  hasSum_of_complex_ofReal
    (by rw [← complexNearlySin_ofReal]
        exact hasSum_complexNearlySin (ofReal_add_natCast_ne_zero hm) (x : ℂ))
    fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- The defining series of `complexNearlyExp m z` sums to `complexNearlyExp m z` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_complexNearlyExp {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    HasSum (fun r : ℕ ↦ z ^ r / (ascPochhammer ℂ r).eval (m + 1)) (complexNearlyExp m z) := by
  have hreg := (Complex.hasSum_regularizedHGFun (a := {1}) (b := {m + 1}) (by simp) z).mul_left
    (Complex.Gamma (m + 1))
  rw [← complexNearlyExp_eq_Gamma_mul_regularizedHGFun hm z] at hreg
  exact hreg.congr_fun fun r ↦ (complexNearlyExp_term_eq hm z r).symm

/-- The defining series of `nearlyExp m x` sums to `nearlyExp m x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / (ascPochhammer ℝ r).eval (m + 1)) (nearlyExp m x) :=
  hasSum_of_complex_ofReal
    (by rw [← complexNearlyExp_ofReal]
        exact hasSum_complexNearlyExp (ofReal_add_natCast_ne_zero hm) (x : ℂ))
    fun r ↦ by push_cast [ofReal_ascPochhammer_eval]; rfl

/-- The defining series of `nearlyCosPower m ν x` sums to `nearlyCosPower m ν x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlyCosPower {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (ν x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) * x ^ (2 * r))
      (nearlyCosPower m ν x) := by
  have h := Real.hasSum_hypergeometric1F2 ν
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm) (-x ^ 2 / 4)
  rw [← nearlyCosPower_eq_hypergeometric1F2] at h
  exact h.congr_fun (nearlyCosPower_term_eq m ν x)

/-- The defining series of `nearlyCosDerivAux m α x` sums to `nearlyCosDerivAux m α x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlyCosDerivAux {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (α : ℕ) (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ r * x ^ (2 * r) * (ascPochhammer ℝ α).eval (1 + (r : ℝ)) /
        (ascPochhammer ℝ (2 * (r + α))).eval (1 + m))
      (nearlyCosDerivAux m α x) := by
  have hm_s : ∀ k : ℕ, m + 2 * (α : ℝ) + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hm (2 * α + k) (by push_cast; linear_combination h)
  have h := (Real.hasSum_hypergeometric1F2 ((α : ℝ) + 1)
    (b₁ := (m + 2 * (α : ℝ) + 1) / 2) (b₂ := (m + 2 * (α : ℝ) + 2) / 2)
    (fun n h ↦ hm_s (2 * n) (by push_cast; linear_combination 2 * h))
    (fun n h ↦ hm_s (2 * n + 1) (by push_cast; linear_combination 2 * h))
    (-x ^ 2 / 4)).mul_left ((α ! : ℝ) / (ascPochhammer ℝ (2 * α)).eval (1 + m))
  rw [← nearlyCosDerivAux_eq_hypergeometric1F2] at h
  exact h.congr_fun (nearlyCosDerivAux_term_eq m α x)

/-- The defining series of `nearlyGauss m x` sums to `nearlyGauss m x` whenever
`m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem hasSum_nearlyGauss {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * x ^ (2 * r) / (ascPochhammer ℝ r).eval (1 + m))
      (nearlyGauss m x) := by
  rw [nearlyGauss_eq_nearlyExp]
  refine (hasSum_nearlyExp hm (-x ^ 2)).congr_fun fun r ↦ ?_
  rw [add_comm 1 m, ← neg_one_mul (x ^ 2), mul_pow, ← pow_mul]

private lemma real_Gamma_half_nat_le_factorial (r : ℕ) :
    0 < Real.Gamma ((r : ℝ) / 2 + 1) ∧ Real.Gamma ((r : ℝ) / 2 + 1) ≤ (r ! : ℝ) := by
  refine ⟨Real.Gamma_pos_of_pos (by positivity), ?_⟩
  rcases r with _ | _ | r
  · simp
  · norm_num [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, Real.Gamma_three_div_two_lt_one.le]
  · have h2 : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) / 2 + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hle : ((r + 2 : ℕ) : ℝ) / 2 + 1 ≤ ((r + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact (Real.Gamma_strictMonoOn_Ici.monotoneOn h2 (h2.trans hle) hle).trans_eq
      (Real.Gamma_nat_eq_factorial (r + 2))

private def nearlyHalfGaussCoeff (m : ℝ) (r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) /
    ((r ! : ℂ) * Complex.Gamma ((m : ℂ) + (r : ℂ) + 1))

private lemma summable_norm_nearlyHalfGauss_mul_pow (m R : ℝ) :
    Summable (fun r : ℕ ↦ ‖nearlyHalfGaussCoeff m r‖ * R ^ r) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-m)
  have hs_re : 1 ≤ ((m : ℂ) + (K : ℂ) + 1).re := by simp; linarith
  have hmaj : Summable (fun k : ℕ ↦ ‖(Complex.Gamma ((m : ℂ) + (K : ℂ) + 1))⁻¹‖ *
      (|R| ^ K * (|R| ^ k / (k ! : ℝ)))) :=
    ((Real.summable_pow_div_factorial |R|).mul_left (|R| ^ K)).mul_left _
  rw [← summable_nat_add_iff K]
  refine Summable.of_norm_bounded hmaj fun k ↦ ?_
  have hgam := real_Gamma_half_nat_le_factorial (k + K)
  have hinv := Complex.norm_inv_Gamma_add_natCast_le hs_re k
  rw [show (m : ℂ) + (K : ℂ) + 1 + (k : ℂ) = (m : ℂ) + ((k + K : ℕ) : ℂ) + 1 by
    push_cast; ring] at hinv
  have hnorm : ‖nearlyHalfGaussCoeff m (k + K)‖ ≤
      ‖(Complex.Gamma ((m : ℂ) + (K : ℂ) + 1))⁻¹‖ / (k ! : ℝ) := by
    dsimp only [nearlyHalfGaussCoeff]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hgam.1.le,
      norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
    exact (mul_le_mul ((div_le_one (by positivity)).2 hgam.2) hinv (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  rw [norm_mul, norm_norm, norm_pow, Real.norm_eq_abs, pow_add, mul_comm (|R| ^ k) (|R| ^ K)]
  exact (mul_le_mul_of_nonneg_right hnorm (by positivity)).trans_eq (by ring)

/-- The defining series of `nearlyHalfGauss m z` sums to `nearlyHalfGauss m z` for all
`m : ℝ` and `z : ℂ`. -/
theorem hasSum_nearlyHalfGauss (m : ℝ) (z : ℂ) :
    HasSum (fun r : ℕ ↦ (-1 : ℂ) ^ r * (Real.Gamma ((r : ℝ) / 2 + 1) : ℂ) /
      ((r ! : ℂ) * Complex.Gamma ((m : ℂ) + (r : ℂ) + 1)) * z ^ r) (nearlyHalfGauss m z) := by
  have hsum : Summable (fun r : ℕ ↦ nearlyHalfGaussCoeff m r * z ^ r) :=
    (summable_norm_nearlyHalfGauss_mul_pow m ‖z‖).of_norm_bounded fun r ↦ by
      rw [norm_mul, norm_pow]
  rw [nearlyHalfGauss_def]; exact hsum.hasSum

/-- Euler-type decomposition `exp_m(i * z) = cos_m(z) + i * sin_m(z)` for `m + 1 ∉ -ℕ`. -/
theorem complexNearlyExp_I_mul {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    complexNearlyExp m (Complex.I * z) =
      complexNearlyCos m z + Complex.I * complexNearlySin m z := by
  have he : HasSum
      (fun k : ℕ ↦ (Complex.I * z) ^ (2 * k) / (ascPochhammer ℂ (2 * k)).eval (m + 1))
      (complexNearlyCos m z) :=
    (hasSum_complexNearlyCos hm z).congr_fun fun r ↦ by rw [mul_pow, pow_mul, Complex.I_sq]; ring
  have ho : HasSum (fun k : ℕ ↦
      (Complex.I * z) ^ (2 * k + 1) / (ascPochhammer ℂ (2 * k + 1)).eval (m + 1))
      (Complex.I * complexNearlySin m z) :=
    ((hasSum_complexNearlySin hm z).mul_left Complex.I).congr_fun fun r ↦ by
      rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]; ring
  exact ((HasSum.even_add_odd
    (f := fun r : ℕ ↦ (Complex.I * z) ^ r / (ascPochhammer ℂ r).eval (m + 1))
    he ho).unique (hasSum_complexNearlyExp hm (Complex.I * z))).symm

/-- Euler-type cosine formula `cos_m(z) = (exp_m(i * z) + exp_m(-i * z)) / 2`. -/
theorem complexNearlyCos_eq_avg_exp {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    complexNearlyCos m z =
      (complexNearlyExp m (Complex.I * z) + complexNearlyExp m (-Complex.I * z)) / 2 := by
  rw [show -Complex.I * z = Complex.I * (-z) by ring, complexNearlyExp_I_mul hm z,
    complexNearlyExp_I_mul hm (-z), complexNearlyCos_neg, complexNearlySin_neg]; ring

/-- Euler-type sine formula `sin_m(z) = (exp_m(i * z) - exp_m(-i * z)) / (2 * i)`. -/
theorem complexNearlySin_eq_avg_exp {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    complexNearlySin m z =
      (complexNearlyExp m (Complex.I * z) - complexNearlyExp m (-Complex.I * z)) /
        (2 * Complex.I) := by
  rw [show -Complex.I * z = Complex.I * (-z) by ring, complexNearlyExp_I_mul hm z,
    complexNearlyExp_I_mul hm (-z), complexNearlyCos_neg, complexNearlySin_neg]
  field_simp [Complex.I_ne_zero]; ring

/-! ### 7. Analyticity, Smoothness, Continuity, and Derivatives -/

/-- `complexNearlyCos m` is entire on `ℂ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem analyticOnNhd_complexNearlyCos {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (complexNearlyCos m) Set.univ := by
  rw [funext (complexNearlyCos_eq_hypergeometric1F2 m)]
  have hF := Complex.analyticOnNhd_hypergeometric1F2 1
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm)
  have hid : AnalyticOnNhd ℂ (fun z : ℂ ↦ z) Set.univ := analyticOnNhd_id
  simp_rw [div_eq_mul_inv]
  exact hF.comp ((hid.pow 2).neg.mul analyticOnNhd_const) (fun _ _ ↦ Set.mem_univ _)

/-- `complexNearlySin m` is entire on `ℂ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem analyticOnNhd_complexNearlySin {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (complexNearlySin m) Set.univ := by
  rw [funext (complexNearlySin_eq_mul_complexNearlyCos m)]
  have hid : AnalyticOnNhd ℂ (fun z : ℂ ↦ z) Set.univ := analyticOnNhd_id
  simp_rw [div_eq_mul_inv]
  exact (hid.mul analyticOnNhd_const).mul
    (analyticOnNhd_complexNearlyCos (shift_add_one_ne_zero hm))

/-- `complexNearlyExp m` is entire on `ℂ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem analyticOnNhd_complexNearlyExp {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (complexNearlyExp m) Set.univ := by
  rw [funext (complexNearlyExp_eq_Gamma_mul_regularizedHGFun hm)]
  exact analyticOnNhd_const.mul (Complex.analyticOnNhd_regularizedHGFun_of_card_le (by simp))

/-- `nearlyHalfGauss m` is entire on `ℂ` for all `m : ℝ`. -/
theorem analyticOnNhd_nearlyHalfGauss (m : ℝ) :
    AnalyticOnNhd ℂ (nearlyHalfGauss m) Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (nearlyHalfGaussCoeff m)
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using
        summable_norm_nearlyHalfGauss_mul_pow m (r : ℝ)
  have hfun : nearlyHalfGauss m = p.sum := by
    ext z
    rw [nearlyHalfGauss_def, show p.sum z = FormalMultilinearSeries.ofScalarsSum
      (nearlyHalfGaussCoeff m) z by rfl, FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  rw [hfun]
  exact p.analyticOnNhd.mono fun z _ ↦ by rw [hrad]; simp

private lemma contDiff_re_of_analytic {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Set.univ) (hf : ∀ x : ℝ, f x = (F (x : ℂ)).re) :
    ContDiff ℝ ∞ f := by
  have hc : ContDiff ℝ ∞ F := (hF.contDiff (n := ∞)).restrict_scalars ℝ
  have heq : f = fun x : ℝ ↦ Complex.reCLM (F (Complex.ofRealCLM x)) := funext hf
  rw [heq]; exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- `nearlyCos m` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (nearlyCos m) :=
  contDiff_re_of_analytic (analyticOnNhd_complexNearlyCos (ofReal_add_natCast_ne_zero hm))
    (nearlyCos_eq_re m)

/-- `nearlyCos m` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    Continuous (nearlyCos m) := (contDiff_nearlyCos hm).continuous

/-- `nearlySin m` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlySin {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (nearlySin m) :=
  contDiff_re_of_analytic (analyticOnNhd_complexNearlySin (ofReal_add_natCast_ne_zero hm))
    (nearlySin_eq_re m)

/-- `nearlySin m` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlySin {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    Continuous (nearlySin m) := (contDiff_nearlySin hm).continuous

/-- `nearlyExp m` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (nearlyExp m) :=
  contDiff_re_of_analytic (analyticOnNhd_complexNearlyExp (ofReal_add_natCast_ne_zero hm))
    (nearlyExp_eq_re m)

/-- `nearlyExp m` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    Continuous (nearlyExp m) := (contDiff_nearlyExp hm).continuous

/-- `nearlyGauss m` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlyGauss {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ContDiff ℝ ∞ (nearlyGauss m) := by
  rw [funext (nearlyGauss_eq_nearlyExp m)]
  exact (contDiff_nearlyExp hm).comp (contDiff_id.pow 2).neg

/-- `nearlyGauss m` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlyGauss {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    Continuous (nearlyGauss m) := (contDiff_nearlyGauss hm).continuous

/-- `nearlyCosPower m ν` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlyCosPower {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (ν : ℝ) :
    ContDiff ℝ ∞ (nearlyCosPower m ν) := by
  rw [funext (nearlyCosPower_eq_hypergeometric1F2 m ν)]
  exact (Real.contDiff_hypergeometric1F2 ν
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm)).comp
    ((contDiff_id.pow 2).neg.div_const 4)

/-- `nearlyCosPower m ν` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlyCosPower {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (ν : ℝ) :
    Continuous (nearlyCosPower m ν) := (contDiff_nearlyCosPower hm ν).continuous

/-- `nearlyCosDerivAux m α` is `C^∞`-smooth on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem contDiff_nearlyCosDerivAux {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (α : ℕ) :
    ContDiff ℝ ∞ (nearlyCosDerivAux m α) := by
  have hm_s : ∀ k : ℕ, m + 2 * (α : ℝ) + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hm (2 * α + k) (by push_cast; linear_combination h)
  rw [funext (nearlyCosDerivAux_eq_hypergeometric1F2 m α)]
  exact contDiff_const.mul ((Real.contDiff_hypergeometric1F2 ((α : ℝ) + 1)
    (fun n h ↦ hm_s (2 * n) (by push_cast; linear_combination 2 * h))
    (fun n h ↦ hm_s (2 * n + 1) (by push_cast; linear_combination 2 * h))).comp
    ((contDiff_id.pow 2).neg.div_const 4))

/-- `nearlyCosDerivAux m α` is continuous on `ℝ` whenever `m + 1 + k ≠ 0` for all `k : ℕ`. -/
theorem continuous_nearlyCosDerivAux {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (α : ℕ) :
    Continuous (nearlyCosDerivAux m α) := (contDiff_nearlyCosDerivAux hm α).continuous

/-- Derivative of `complexNearlyCos m` in `HasDerivAt` form via `Complex.hypergeometric1F2`. -/
theorem hasDerivAt_complexNearlyCos {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    HasDerivAt (complexNearlyCos m)
      (-2 * z / ((m + 1) * (m + 2)) *
        Complex.hypergeometric1F2 2 ((m + 3) / 2) ((m + 4) / 2) (-z ^ 2 / 4)) z := by
  have hF := Complex.hasDerivAt_hypergeometric1F2 1
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm) (-z ^ 2 / 4)
  have harg : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / 4) (-z / 2) z := by
    simpa [mul_comm] using (((hasDerivAt_pow 2 z).neg).div_const 4).congr_deriv (by ring)
  rw [funext (complexNearlyCos_eq_hypergeometric1F2 m)]
  refine (hF.comp z harg).congr_deriv ?_
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (m + 1) / 2 + 1 = (m + 3) / 2 by ring,
    show (m + 2) / 2 + 1 = (m + 4) / 2 by ring]
  field_simp [show m + 1 ≠ 0 from by simpa using hm 0,
    show m + 2 ≠ 0 from fun h ↦ hm 1 (by push_cast; linear_combination h)]

/-- Derivative of `nearlyCos m` in `HasDerivAt` form via `Real.hypergeometric1F2`. -/
theorem hasDerivAt_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasDerivAt (nearlyCos m)
      (-2 * x / ((m + 1) * (m + 2)) *
        Real.hypergeometric1F2 2 ((m + 3) / 2) ((m + 4) / 2) (-x ^ 2 / 4)) x := by
  have hF := Real.hasDerivAt_hypergeometric1F2 1
    (half_add_one_ne_zero hm) (half_add_two_ne_zero hm) (-x ^ 2 / 4)
  have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-x / 2) x := by
    simpa [mul_comm] using (((hasDerivAt_pow 2 x).neg).div_const 4).congr_deriv (by ring)
  rw [funext (nearlyCos_eq_hypergeometric1F2 m)]
  refine (hF.comp x harg).congr_deriv ?_
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (m + 1) / 2 + 1 = (m + 3) / 2 by ring,
    show (m + 2) / 2 + 1 = (m + 4) / 2 by ring]
  field_simp [show m + 1 ≠ 0 from by simpa using hm 0,
    show m + 2 ≠ 0 from fun h ↦ hm 1 (by push_cast; linear_combination h)]

/-- Termwise derivative series for `nearlyCos m`. -/
theorem hasSum_deriv_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ (r + 1) * (2 * ((r : ℝ) + 1)) /
        (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) * x ^ (2 * r + 1))
      (deriv (nearlyCos m) x) := by
  have hs := (Real.hasSum_hypergeometric1F2 2 (b₁ := (m + 3) / 2) (b₂ := (m + 4) / 2)
    (fun n h ↦ half_add_one_ne_zero hm (n + 1) (by push_cast; linear_combination h))
    (fun n h ↦ half_add_two_ne_zero hm (n + 1) (by push_cast; linear_combination h))
    (-x ^ 2 / 4)).mul_left (-2 * x / ((m + 1) * (m + 2)))
  rw [← (hasDerivAt_nearlyCos hm x).deriv] at hs
  refine hs.congr_fun fun r ↦ ?_
  have h2 : (ascPochhammer ℝ r).eval (2 : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    simpa [Nat.add_comm 1 r, Nat.factorial_succ, one_add_one_eq_two] using
      factorial_mul_ascPochhammer ℝ 1 r
  have hden : (ascPochhammer ℝ (2 * r + 2)).eval (m + 1) =
      (m + 1) * (m + 2) * (2 : ℝ) ^ (2 * r) * (ascPochhammer ℝ r).eval ((m + 3) / 2) *
        (ascPochhammer ℝ r).eval ((m + 4) / 2) := by
    rw [show 2 * r + 2 = 2 + 2 * r by ring, ascPochhammer_eval_add_mul,
      ascPochhammer_eval_two_mul, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    push_cast
    rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring,
      show m + 3 + 1 = m + 4 by ring]
    ring
  rw [h2, hden, neg_sq_div_four_pow, pow_succ (-1 : ℝ) r, pow_succ' x (2 * r)]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    pow_ne_zero (2 * r) (two_ne_zero (α := ℝ))]
  push_cast; ring

/-- Differential identity
`x * deriv (nearlyCos m) x = -x * nearlySin m x - m * (nearlyCos m x - 1)`. -/
theorem mul_deriv_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    x * deriv (nearlyCos m) x = -x * nearlySin m x - m * (nearlyCos m x - 1) := by
  have hd := (hasSum_deriv_nearlyCos hm x).mul_left x
  have hs := (hasSum_nearlySin hm x).mul_left (-x)
  have hc := ((hasSum_nat_add_iff' 1).mpr (hasSum_nearlyCos hm x)).mul_left m
  simp only [range_one, sum_singleton, mul_zero, ascPochhammer_zero, eval_one, div_one, pow_zero,
    mul_one] at hc
  refine hd.unique ((hs.sub hc).congr_fun fun r ↦ ?_)
  have h1 := ascPochhammer_eval_add_one_ne_zero hm (2 * r + 1)
  have h2 : m + 1 + (2 * (r : ℝ) + 1) ≠ 0 := by exact_mod_cast hm (2 * r + 1)
  rw [show 2 * (r + 1) = 2 * r + 2 by ring, ascPochhammer_succ_eval (2 * r + 1) (m + 1)]
  push_cast; field_simp [h1, h2]; ring

/-- Derivative of `nearlySin m` in `HasDerivAt` form via `nearlyCos (m + 1)`. -/
theorem hasDerivAt_nearlySin {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasDerivAt (nearlySin m)
      (1 / (m + 1) * nearlyCos (m + 1) x + x / (m + 1) * deriv (nearlyCos (m + 1)) x) x := by
  have h1 := (hasDerivAt_id x).div_const (m + 1)
  have h2 :=
    ((contDiff_nearlyCos (shift_add_one_ne_zero hm)).differentiable (by simp) x).hasDerivAt
  rw [funext (nearlySin_eq_mul_nearlyCos m)]
  exact (h1.mul h2).congr_deriv (by dsimp only [id])

/-- Differential identity `x * (nearlySin m)'(x) = x * nearlyCos m x - m * nearlySin m x`. -/
theorem mul_deriv_nearlySin {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    x * deriv (nearlySin m) x = x * nearlyCos m x - m * nearlySin m x := by
  have hm1 := shift_add_one_ne_zero hm
  have hm0 : m + 1 ≠ 0 := by simpa using hm 0
  let g : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) /
    (ascPochhammer ℝ (2 * r + 1)).eval (m + 1) * x ^ (2 * r)
  have hshift := ((hasSum_nat_add_iff' 1).mpr ((hasSum_nearlyCos hm1 x).mul_left
    (1 / (m + 1)))).add ((hasSum_deriv_nearlyCos hm1 x).mul_left (x / (m + 1)))
  have hsucc : HasSum (fun r ↦ g (r + 1)) (deriv (nearlySin m) x - g 0) := by
    have heq : 1 / (m + 1) * nearlyCos (m + 1) x - ∑ i ∈ range 1, 1 / (m + 1) *
        ((-1 : ℝ) ^ i / (ascPochhammer ℝ (2 * i)).eval (m + 1 + 1) * x ^ (2 * i)) +
        x / (m + 1) * deriv (nearlyCos (m + 1)) x = deriv (nearlySin m) x - g 0 := by
      rw [(hasDerivAt_nearlySin hm x).deriv]; simp [g, ascPochhammer_one]; ring
    rw [heq] at hshift
    refine hshift.congr_fun fun r ↦ ?_
    have hpoch : (ascPochhammer ℝ (2 * (r + 1) + 1)).eval (m + 1) =
        (m + 1) * (ascPochhammer ℝ (2 * r + 2)).eval (m + 1 + 1) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by ring, ascPochhammer_eval_succ_left]
    dsimp only [g]; rw [hpoch, show 2 * (r + 1) = 2 * r + 2 by ring]
    field_simp [hm0, ascPochhammer_eval_add_one_ne_zero hm1 (2 * r + 2)]; push_cast; ring
  have hsum : HasSum g (deriv (nearlySin m) x) := by
    simpa [sub_add_cancel] using
      (hasSum_nat_add_iff' 1 (f := g)).mp (by simpa [range_one, sum_singleton] using hsucc)
  refine (hsum.mul_left x).unique
    ((((hasSum_nearlyCos hm x).mul_left x).sub ((hasSum_nearlySin hm x).mul_left m)).congr_fun
      fun r ↦ ?_)
  have h1 := ascPochhammer_eval_add_one_ne_zero hm (2 * r)
  have h2 : m + 1 + 2 * (r : ℝ) ≠ 0 := by exact_mod_cast hm (2 * r)
  dsimp only [g]; rw [ascPochhammer_succ_eval (2 * r) (m + 1)]
  push_cast; field_simp [h1, h2]; ring

/-- Derivative series for `complexNearlyExp m`. -/
theorem hasDerivAt_complexNearlyExp {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    HasDerivAt (complexNearlyExp m)
      (∑' r : ℕ, ((r : ℂ) + 1) / (ascPochhammer ℂ (r + 1)).eval (m + 1) * z ^ r) z := by
  have hm' : ∀ k : ℕ, m + 1 ≠ -(k : ℂ) := fun k hk ↦ hm k (by linear_combination hk)
  have hG : Complex.Gamma (m + 1) ≠ 0 := Complex.Gamma_ne_zero hm'
  have hderiv : HasDerivAt (complexNearlyExp m)
      (Complex.Gamma (m + 1) * deriv (Complex.regularizedHGFun {1} {m + 1}) z) z := by
    rw [funext (complexNearlyExp_eq_Gamma_mul_regularizedHGFun hm)]
    exact ((Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := {1}) (b := {m + 1})
      (by simp) z (Set.mem_univ z)).differentiableAt.hasDerivAt).const_mul _
  have hsum : HasSum (fun r : ℕ ↦ ((r : ℂ) + 1) / (ascPochhammer ℂ (r + 1)).eval (m + 1) * z ^ r)
      (Complex.Gamma (m + 1) * deriv (Complex.regularizedHGFun {1} {m + 1}) z) :=
    ((Complex.hasSum_deriv_regularizedHGFun (a := {1}) (b := {m + 1}) (by simp) z).mul_left
      (Complex.Gamma (m + 1))).congr_fun fun r ↦ by
        have hG_r : Complex.Gamma (m + 1 + (r + 1 : ℕ)) =
            (ascPochhammer ℂ (r + 1)).eval (m + 1) * Complex.Gamma (m + 1) :=
          (div_eq_iff hG).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := r + 1) (m + 1) hm')
        rw [Complex.regularizedHGFunCoeff_one_singleton, hG_r]
        field_simp [hG, show ((r : ℂ) + 1) ≠ 0 by norm_cast]
  exact hderiv.congr_deriv hsum.tsum_eq.symm

/-- Derivative series for `nearlyExp m`. -/
theorem hasDerivAt_nearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasDerivAt (nearlyExp m)
      (∑' r : ℕ, ((r : ℝ) + 1) / (ascPochhammer ℝ (r + 1)).eval (m + 1) * x ^ r) x := by
  have hc := (hasDerivAt_complexNearlyExp (ofReal_add_natCast_ne_zero hm) (x : ℂ)).comp_ofReal
  rw [← show (fun t : ℝ ↦ (complexNearlyExp (m : ℂ) (t : ℂ)).re) = nearlyExp m from
    funext fun t ↦ (nearlyExp_eq_re m t).symm]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  have hcast : (fun r : ℕ ↦ ((r : ℂ) + 1) / (ascPochhammer ℂ (r + 1)).eval ((m : ℂ) + 1) *
      (x : ℂ) ^ r) = fun r : ℕ ↦ ((((r : ℝ) + 1) /
      (ascPochhammer ℝ (r + 1)).eval (m + 1) * x ^ r : ℝ) : ℂ) := by
    ext r; push_cast [ofReal_ascPochhammer_eval]; rfl
  change (∑' r : ℕ, ((r : ℂ) + 1) / (ascPochhammer ℂ (r + 1)).eval ((m : ℂ) + 1) *
    (x : ℂ) ^ r).re = _
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-! ### 8. Beta Integral Representations for `0 < m` -/

private lemma intervalIntegrable_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ r) volume 0 1 := by
  simpa only [sub_self, sub_zero] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr).comp_sub_left 1).symm

private lemma intervalIntegrable_one_sub_rpow_smul_exp {m : ℝ} (hm : 0 < m) (c : ℂ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t : ℝ) ^ (m - 1) • Complex.exp (c * (t : ℂ))) volume 0 1 :=
  (intervalIntegrable_one_sub_rpow (by linarith)).smul_continuousOn (by fun_prop)

private lemma integral_one_sub_rpow_mul_pow {m : ℝ} (hm : 0 < m) (n : ℕ) :
    (m : ℂ) * ∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (m - 1) • (t : ℂ) ^ n =
      (n ! : ℂ) / (ascPochhammer ℂ n).eval ((m : ℂ) + 1) := by
  have hbeta := Complex.betaIntegral_eval_nat_add_one_right (by simpa using hm : 0 < (m : ℂ).re) n
  rw [← Complex.betaIntegral_symm, Complex.betaIntegral] at hbeta
  have hprod : ∏ j ∈ Finset.range (n + 1), ((m : ℂ) + (j : ℂ)) =
      (m : ℂ) * (ascPochhammer ℂ n).eval ((m : ℂ) + 1) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm _ (m : ℂ)]
    congr 1; rw [← prod_range_add_eq_ascPochhammer]
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  have hint : ∫ t : ℝ in (0 : ℝ)..1,
      (t : ℂ) ^ (((n : ℂ) + 1) - 1) * (1 - (t : ℂ)) ^ ((m : ℂ) - 1) =
      ∫ t : ℝ in (0 : ℝ)..1, (1 - t : ℝ) ^ (m - 1) • (t : ℂ) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [add_sub_cancel_right, Complex.cpow_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2) (m - 1),
      Complex.real_smul, mul_comm]
  rw [hint, hprod] at hbeta; rw [hbeta]; field_simp [Complex.ofReal_ne_zero.mpr hm.ne']

/-- Beta-kernel integral representation for `complexNearlyExp` (`0 < m`):
`exp_m(z) = m * ∫ t in 0..1, (1 - t)^(m - 1) • exp(z * t)`. -/
theorem complexNearlyExp_eq_integral {m : ℝ} (hm : 0 < m) (z : ℂ) :
    complexNearlyExp m z =
      (m : ℂ) * ∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (m - 1) • Complex.exp (z * (t : ℂ)) := by
  have hm_c := ofReal_add_natCast_ne_zero (add_one_add_natCast_ne_zero_of_pos hm)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (1 - t : ℝ) ^ (m - 1) • ((z * (t : ℂ)) ^ n / (n ! : ℂ))
  have hbase_ii := intervalIntegrable_one_sub_rpow (r := m - 1) (by linarith)
  have hbase_on : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (m - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbase_ii
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦ by
    have hpow_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hbase_ii.mul_continuousOn (continuous_pow n).continuousOn)
    have heq : F n = fun t ↦ (z ^ n / (n ! : ℂ)) * (((1 - t) ^ (m - 1) * t ^ n : ℝ) : ℂ) := by
      ext t
      simp only [F, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]; ring
    rw [heq]; exact (Complex.ofRealCLM.integrable_comp hpow_on).const_mul _
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      norm_nonneg _) (fun n ↦ ?_) ((Real.summable_pow_div_factorial ‖z‖).mul_left
        (∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) ^ (m - 1)))
    rw [← MeasureTheory.integral_mul_const]
    refine setIntegral_mono_on (hF_int n).norm (hbase_on.mul_const _) measurableSet_Ioc
      fun t ht ↦ ?_
    have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    have hpow_le : (‖z‖ * |t|) ^ n ≤ ‖z‖ ^ n := by
      rw [mul_pow]; exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    simp only [F, Complex.real_smul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h1t, norm_pow, Complex.norm_natCast]; gcongr
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : ∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, F n t =
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t : ℝ) ^ (m - 1) • Complex.exp (z * (t : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      have hpow : (fun n : ℕ ↦ F n t) =
          fun n ↦ (((1 - t) ^ (m - 1) : ℝ) : ℂ) * ((z * (t : ℂ)) ^ n / (n ! : ℂ)) :=
        funext fun n ↦ Complex.real_smul ..
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, hpow, tsum_mul_left,
        ← Complex.real_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← hpt, ← htsum]
  have hterm : ∀ n : ℕ, (m : ℂ) * ∫ t in Set.Ioc (0 : ℝ) 1, F n t =
      z ^ n / (ascPochhammer ℂ n).eval ((m : ℂ) + 1) := fun n ↦ by
    have heq : F n = fun t ↦ (z ^ n / (n ! : ℂ)) * ((1 - t : ℝ) ^ (m - 1) • (t : ℂ) ^ n) := by
      ext t; simp only [F, Complex.real_smul, mul_pow]; ring
    rw [heq, MeasureTheory.integral_const_mul, mul_left_comm (m : ℂ) (z ^ n / (n ! : ℂ)) _,
      ← intervalIntegral.integral_of_le zero_le_one, integral_one_sub_rpow_mul_pow hm n]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have hsum_int : Summable fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, F n t :=
    Summable.of_norm_bounded hF_sum fun n ↦ norm_integral_le_integral_norm _
  rw [← hsum_int.tsum_mul_left]
  exact ((hasSum_complexNearlyExp hm_c z).congr_fun hterm).tsum_eq.symm

private lemma re_intervalIntegral {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
  (intervalIntegral.intervalIntegral_re hf).symm

private lemma im_intervalIntegral {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).im = ∫ t in a..b, (f t).im :=
  (intervalIntegral.intervalIntegral_im hf).symm

private lemma re_integral_one_sub_rpow_exp_I {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (α - 1) •
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (α - 1) * Real.cos (x * t) := by
  rw [re_intervalIntegral (intervalIntegrable_one_sub_rpow_smul_exp hα (Complex.I * (x : ℂ)))]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Complex.real_smul, Complex.re_ofReal_mul, show Complex.I * (x : ℂ) * (t : ℂ) =
      ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private lemma im_integral_one_sub_rpow_exp_I {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (α - 1) •
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).im =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (α - 1) * Real.sin (x * t) := by
  rw [im_intervalIntegral (intervalIntegrable_one_sub_rpow_smul_exp hα (Complex.I * (x : ℂ)))]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Complex.real_smul, Complex.im_ofReal_mul, show Complex.I * (x : ℂ) * (t : ℂ) =
      ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- Beta-kernel integral representation for `nearlyCos` (`0 < m`):
`cos_m(x) = m * ∫ t in 0..1, (1 - t)^(m - 1) * cos(x * t)`. -/
theorem nearlyCos_eq_integral {m : ℝ} (hm : 0 < m) (x : ℝ) :
    nearlyCos m x = m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.cos (x * t) := by
  have hint := complexNearlyExp_eq_integral hm (Complex.I * (x : ℂ))
  rw [complexNearlyExp_I_mul (ofReal_add_natCast_ne_zero (add_one_add_natCast_ne_zero_of_pos hm))
    (x : ℂ), complexNearlyCos_ofReal, complexNearlySin_ofReal] at hint
  have hre := congrArg Complex.re hint
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
  rw [hre, re_integral_one_sub_rpow_exp_I hm x]

/-- Beta-kernel integral representation for `nearlySin` (`0 < m`):
`sin_m(x) = m * ∫ t in 0..1, (1 - t)^(m - 1) * sin(x * t)`. -/
theorem nearlySin_eq_integral {m : ℝ} (hm : 0 < m) (x : ℝ) :
    nearlySin m x = m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.sin (x * t) := by
  have hint := complexNearlyExp_eq_integral hm (Complex.I * (x : ℂ))
  rw [complexNearlyExp_I_mul (ofReal_add_natCast_ne_zero (add_one_add_natCast_ne_zero_of_pos hm))
    (x : ℂ), complexNearlyCos_ofReal, complexNearlySin_ofReal] at hint
  have him := congrArg Complex.im hint
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_mul, one_mul, add_zero, zero_add] at him
  rw [him, im_integral_one_sub_rpow_exp_I hm x]

/-- Beta-kernel integral representation for `nearlyGauss` (`0 < m`):
`e_m(x) = m * ∫ t in 0..1, (1 - t)^(m - 1) * exp(-t * x ^ 2)`. -/
theorem nearlyGauss_eq_integral {m : ℝ} (hm : 0 < m) (x : ℝ) :
    nearlyGauss m x = m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.exp (-t * x ^ 2) := by
  have hint := complexNearlyExp_eq_integral hm ((-x ^ 2 : ℝ) : ℂ)
  rw [complexNearlyExp_ofReal, ← nearlyGauss_eq_nearlyExp] at hint
  have hre := congrArg Complex.re hint
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre, re_intervalIntegral (intervalIntegrable_one_sub_rpow_smul_exp hm ((-x ^ 2 : ℝ) : ℂ))]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.real_smul, Complex.re_ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.ofReal_re]; ring_nf

/-! ### 9. Uniform and Algebraic Decay Bounds -/

private lemma integral_one_sub_rpow_eq {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ∫ t in a..1, (1 - t) ^ (α - 1) = (1 - a) ^ α / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) 1, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)), show α - 1 + 1 = α by ring,
    Real.zero_rpow hα.ne', sub_zero]

private lemma integral_one_sub_rpow_sub_two_le {α δ : ℝ} (hα1 : α < 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (1 - α) * ∫ t in (0 : ℝ)..(1 - δ), (1 - t) ^ (α - 2) ≤ δ ^ (α - 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 2)) 1, sub_sub_cancel,
    sub_zero]
  have h0 : (0 : ℝ) ∉ Set.uIcc δ 1 := by
    rw [Set.uIcc_of_le hδ1]; exact fun h ↦ absurd h.1 hδ0.not_ge
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow, show α - 2 + 1 = α - 1 by ring]
  have hne : 1 - α ≠ 0 := by linarith
  have hne' : α - 1 ≠ 0 := by linarith
  calc (1 - α) * ((1 - δ ^ (α - 1)) / (α - 1))
      = (1 - α) * ((δ ^ (α - 1) - 1) / (1 - α)) := by congr 1; field_simp [hne, hne']; ring
    _ = δ ^ (α - 1) - 1 := mul_div_cancel₀ _ hne
    _ ≤ δ ^ (α - 1) := sub_le_self _ zero_le_one

private lemma continuousOn_one_sub_rpow {p b : ℝ} (hb0 : 0 ≤ b) (hp : 0 ≤ p ∨ b < 1) :
    ContinuousOn (fun t : ℝ ↦ (1 - t) ^ p) (Set.uIcc 0 b) := by
  rcases hp with hp | hb
  · exact ((Real.continuous_rpow_const hp).comp (continuous_const.sub continuous_id)).continuousOn
  · refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    rw [Set.uIcc_of_le hb0] at ht
    exact (Real.continuousAt_rpow_const (1 - t) p
      (Or.inl (by linarith [ht.2] : 1 - t ≠ 0))).comp (continuousAt_const.sub continuousAt_id)

private lemma ibp_one_sub_rpow_exp {α x b : ℝ} (hx : x ≠ 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcase : 1 < α ∨ b < 1) :
    ∫ t in (0 : ℝ)..b, (1 - t : ℝ) ^ (α - 1) • Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) =
      (1 - b : ℝ) ^ (α - 1) •
        ((Complex.exp (Complex.I * (x : ℂ) * (b : ℂ)) - 1) / (Complex.I * (x : ℂ))) -
      ∫ t in (0 : ℝ)..b, (-(α - 1) * (1 - t) ^ (α - 2)) •
        ((Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))) := by
  have hc_ne : Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
  let V : ℝ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))
  have hV_deriv : ∀ t : ℝ, HasDerivAt V (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) t :=
    fun t ↦ (((Complex.hasDerivAt_exp _).comp t (by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (Complex.I * (x : ℂ)))).sub_const 1).div_const _ |>.congr_deriv
      (mul_div_cancel_right₀ _ hc_ne)
  have hu_deriv : ∀ t ∈ Set.Ioo (min 0 b) (max 0 b),
      HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (α - 1)) (-(α - 1) * (1 - t) ^ (α - 2)) t :=
    fun t ht ↦ by
      rw [min_eq_left hb0, max_eq_right hb0] at ht
      exact ((Real.hasDerivAt_rpow_const (p := α - 1)
        (Or.inl (sub_pos.mpr (ht.2.trans_le hb1)).ne')).comp t
        (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by ring_nf)
  have hu'_ii : IntervalIntegrable (fun t : ℝ ↦ -(α - 1) * (1 - t) ^ (α - 2)) volume 0 b := by
    rcases hcase with hα | hb
    · exact ((intervalIntegrable_one_sub_rpow (r := α - 2) (by linarith)).mono_set
        (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb0]
            exact fun t ht ↦ ⟨ht.1, ht.2.trans hb1⟩)).const_mul _
    · exact (continuousOn_const.mul
        (continuousOn_one_sub_rpow hb0 (Or.inr hb))).intervalIntegrable
  simpa [V, show V 0 = 0 by simp [V] ] using
    intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (continuousOn_one_sub_rpow hb0 (hcase.imp (fun h ↦ by linarith) id))
      (continuous_iff_continuousAt.mpr fun t ↦ (hV_deriv t).continuousAt).continuousOn
      hu_deriv (fun t _ ↦ hV_deriv t) hu'_ii
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).intervalIntegrable 0 b)

private lemma norm_integral_deriv_rpow_smul_le {α x b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hV : ∀ t : ℝ, ‖(Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) /
      (Complex.I * (x : ℂ))‖ ≤ 2 / |x|)
    (hu'_ii : IntervalIntegrable (fun t : ℝ ↦ -(α - 1) * (1 - t) ^ (α - 2)) volume 0 b)
    (hii : IntervalIntegrable (fun t : ℝ ↦ |α - 1| * (1 - t) ^ (α - 2)) volume 0 b) :
    ‖∫ t in (0 : ℝ)..b, (-(α - 1) * (1 - t) ^ (α - 2)) •
      ((Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ)))‖ ≤
      2 / |x| * (|α - 1| * ∫ t in (0 : ℝ)..b, (1 - t) ^ (α - 2)) := by
  have hV_cont : Continuous (fun t : ℝ ↦
      (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))) := by fun_prop
  calc ‖∫ t in (0 : ℝ)..b, _‖
      ≤ ∫ t in (0 : ℝ)..b, ‖(-(α - 1) * (1 - t) ^ (α - 2)) •
          ((Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hb0
    _ ≤ ∫ t in (0 : ℝ)..b, |α - 1| * (1 - t) ^ (α - 2) * (2 / |x|) := by
        refine intervalIntegral.integral_mono_on hb0 (hu'_ii.smul_continuousOn
          hV_cont.continuousOn).norm (hii.mul_const _) fun t ht ↦ ?_
        have h1t : 0 ≤ (1 - t) ^ (α - 2) := Real.rpow_nonneg (by linarith [ht.2, hb1]) _
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg h1t]
        exact mul_le_mul_of_nonneg_left (hV t) (mul_nonneg (abs_nonneg _) h1t)
    _ = 2 / |x| * (|α - 1| * ∫ t in (0 : ℝ)..b, (1 - t) ^ (α - 2)) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring

private lemma norm_integral_one_sub_rpow_mul_exp_I_le {α x : ℝ} (hα : 0 < α) (hx : 1 < |x|) :
    ‖∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (α - 1) •
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ ≤ (4 + α⁻¹) * |x| ^ (-min α 1) := by
  have hx_ne : x ≠ 0 := fun h ↦ by subst h; norm_num at hx
  have hc_ne : Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx_ne)
  let V : ℝ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (x * t)
  have hV_norm : ∀ t : ℝ, ‖V t‖ ≤ 2 / |x| := fun t ↦ by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) (abs_nonneg x)
    rw [hexp_norm t, norm_one]; norm_num
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · rw [min_eq_left hα1.le]
    set δ : ℝ := |x|⁻¹
    have hδ0 : 0 < δ := inv_pos.mpr (by linarith)
    have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ hx
    have h1δ0 : 0 ≤ 1 - δ := by linarith
    have h1δ1 : 1 - δ ≤ 1 := by linarith
    have hfull := intervalIntegrable_one_sub_rpow_smul_exp hα (Complex.I * (x : ℂ))
    have h_ii1 : IntervalIntegrable _ volume 0 (1 - δ) := hfull.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1δ0]
      exact fun t ht ↦ ⟨ht.1, ht.2.trans h1δ1⟩)
    have h_ii2 : IntervalIntegrable _ volume (1 - δ) 1 := hfull.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le h1δ1]
      exact fun t ht ↦ ⟨h1δ0.trans ht.1, ht.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2]
    have htail : ‖∫ t in (1 - δ)..1, (1 - t : ℝ) ^ (α - 1) •
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ ≤ α⁻¹ * |x| ^ (-α) := by
      refine (intervalIntegral.norm_integral_le_integral_norm h1δ1).trans_eq ?_
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, integral_one_sub_rpow_eq hα (1 - δ),
        sub_sub_cancel, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
        div_eq_mul_inv, mul_comm]
      rw [Set.uIcc_of_le h1δ1] at ht
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _),
        hexp_norm t, mul_one]
    have hibp := ibp_one_sub_rpow_exp (α := α) hx_ne h1δ0 h1δ1 (Or.inr (by linarith))
    rw [sub_sub_cancel] at hibp
    have hpow_d : δ ^ (α - 1) * (2 / |x|) = 2 * |x| ^ (-α) := by
      calc δ ^ (α - 1) * (2 / |x|) = 2 * (δ ^ (α - 1) * δ ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * δ ^ α := by rw [← Real.rpow_add hδ0, sub_add_cancel]
        _ = 2 * |x| ^ (-α) := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
    have hpow_ii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (α - 2)) volume 0 (1 - δ) :=
      (continuousOn_one_sub_rpow (p := α - 2) h1δ0 (Or.inr (by linarith))).intervalIntegrable
    have h1 : ‖δ ^ (α - 1) • V (1 - δ)‖ ≤ 2 * |x| ^ (-α) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
      exact (mul_le_mul_of_nonneg_left (hV_norm _) (Real.rpow_nonneg hδ0.le _)).trans_eq hpow_d
    have h2 : ‖∫ t in (0 : ℝ)..(1 - δ), (-(α - 1) * (1 - t) ^ (α - 2)) • V t‖ ≤
        2 * |x| ^ (-α) := by
      refine (norm_integral_deriv_rpow_smul_le h1δ0 h1δ1 hV_norm (hpow_ii.const_mul _)
        (hpow_ii.const_mul _)).trans ?_
      rw [abs_of_neg (by linarith : α - 1 < 0), neg_sub]
      exact (mul_le_mul_of_nonneg_left (integral_one_sub_rpow_sub_two_le hα1 hδ0 hδ1.le)
        (by positivity)).trans_eq (by rw [mul_comm]; exact hpow_d)
    have hhead : ‖∫ t in (0 : ℝ)..(1 - δ), (1 - t : ℝ) ^ (α - 1) •
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ ≤ 4 * |x| ^ (-α) := by
      rw [hibp]; exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))
  · rw [min_self, Real.rpow_neg (abs_nonneg x), Real.rpow_one]
    have heq : ∫ t in (0 : ℝ)..1,
        (1 - t : ℝ) ^ ((1 : ℝ) - 1) • Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) = V 1 := by
      simp only [sub_self, Real.rpow_zero, one_smul, V]
      rw [intervalIntegral.integral_congr (fun t _ ↦ by rw [mul_assoc] :
          ∀ t ∈ Set.uIcc (0 : ℝ) 1, _ = Complex.exp ((Complex.I * (x : ℂ)) * t)),
        integral_exp_mul_complex hc_ne, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
    rw [heq, ← div_eq_mul_inv]
    exact (hV_norm 1).trans (div_le_div_of_nonneg_right (by norm_num) (abs_nonneg x))
  · rw [min_eq_right hα1.le, Real.rpow_neg (abs_nonneg x), Real.rpow_one]
    have hibp := ibp_one_sub_rpow_exp (α := α) hx_ne zero_le_one le_rfl (Or.inl hα1)
    rw [sub_self, Real.zero_rpow (by linarith : α - 1 ≠ 0), zero_smul, zero_sub] at hibp
    have hpow_ii := intervalIntegrable_one_sub_rpow (r := α - 2) (by linarith)
    rw [hibp, norm_neg]
    refine (norm_integral_deriv_rpow_smul_le zero_le_one le_rfl hV_norm (hpow_ii.const_mul _)
      (hpow_ii.const_mul _)).trans ?_
    rw [abs_of_pos (by linarith : 0 < α - 1), intervalIntegral.integral_congr
        (fun _ _ ↦ by ring_nf : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          (1 - t) ^ (α - 2) = (1 - t) ^ ((α - 1) - 1)),
      integral_one_sub_rpow_eq (by linarith : 0 < α - 1) 0, sub_zero, Real.one_rpow,
      mul_div_cancel₀ _ (by linarith : α - 1 ≠ 0), div_eq_mul_inv, mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hα])
      (inv_nonneg.mpr (abs_nonneg x))

private lemma abs_le_decay_of_rpow {f : ℝ → ℝ} {p M : ℝ} (hp : 0 ≤ p) (hM : 0 < M)
    (h0 : ∀ x : ℝ, |x| ≤ 1 → |f x| ≤ 1) (h1 : ∀ x : ℝ, 1 < |x| → |f x| ≤ M * |x| ^ (-p)) :
    ∃ C > 0, ∀ x : ℝ, |f x| ≤ C * (1 + |x|) ^ (-p) := by
  refine ⟨max 1 M * 2 ^ p,
    mul_pos (lt_max_of_lt_left zero_lt_one) (Real.rpow_pos_of_pos two_pos _), fun x ↦ ?_⟩
  have h1x : 0 < 1 + |x| := by positivity
  have hinv : ∀ A : ℝ, 0 < A → 1 + |x| ≤ 2 * A → A ^ (-p) ≤ 2 ^ p * (1 + |x|) ^ (-p) :=
    fun A hA hle ↦ by
      have hAp : (1 + |x|) ^ p ≤ 2 ^ p * A ^ p := by
        rw [← Real.mul_rpow (by positivity) hA.le]; exact Real.rpow_le_rpow h1x.le hle hp
      rw [Real.rpow_neg hA.le, Real.rpow_neg h1x.le]
      calc (A ^ p)⁻¹ = 2 ^ p * (2 ^ p * A ^ p)⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne',
              one_mul]
        _ ≤ 2 ^ p * ((1 + |x|) ^ p)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos h1x _) hAp) (by positivity)
  rcases le_or_gt |x| 1 with hx | hx
  · have h1p := hinv 1 zero_lt_one (by linarith)
    rw [Real.one_rpow] at h1p
    exact (h0 x hx).trans (h1p.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (le_max_left 1 M)) (Real.rpow_nonneg h1x.le (-p))))
  · exact (h1 x hx).trans (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hinv |x| (by linarith) (by linarith)) hM.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 M)
          (mul_nonneg (Real.rpow_pos_of_pos two_pos p).le (Real.rpow_nonneg h1x.le (-p)))))

private lemma nearlyCos_eq_mul_integral_sin_of_one_lt {m : ℝ} (hm : 1 < m) {x : ℝ}
    (hx : x ≠ 0) :
    nearlyCos m x =
      m * (m - 1) / x * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 2) * Real.sin (x * t) := by
  have hibp := ibp_one_sub_rpow_exp (α := m) hx zero_le_one le_rfl (Or.inl hm)
  rw [sub_self, Real.zero_rpow (by linarith : m - 1 ≠ 0), zero_smul, zero_sub] at hibp
  have hi : IntervalIntegrable (fun t : ℝ ↦ (-(m - 1) * (1 - t) ^ (m - 2)) •
      ((Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))))
      volume 0 1 :=
    ((intervalIntegrable_one_sub_rpow (r := m - 2) (by linarith)).const_mul _).smul_continuousOn
      (by fun_prop)
  have hdiv : ∀ w : ℂ, (w / (Complex.I * (x : ℂ))).re = w.im / x := fun w ↦ by
    simp only [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre2 : (-(∫ t in (0 : ℝ)..1, (-(m - 1) * (1 - t) ^ (m - 2)) •
      ((Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) - 1) / (Complex.I * (x : ℂ))))).re =
      (m - 1) / x * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 2) * Real.sin (x * t) := by
    rw [Complex.neg_re, re_intervalIntegral hi, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.real_smul, Complex.re_ofReal_mul, hdiv, Complex.sub_im, Complex.one_im, sub_zero,
      show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]; ring
  rw [nearlyCos_eq_integral (by linarith), ← re_integral_one_sub_rpow_exp_I (by linarith) x,
    congrArg Complex.re hibp, hre2]; ring

private lemma abs_one_sub_rpow_integral_le_one {m : ℝ} (hm : 0 < m) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ t : ℝ, |g t| ≤ 1) :
    |m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * g t| ≤ 1 := by
  rw [abs_mul, abs_of_pos hm]
  have hr := intervalIntegrable_one_sub_rpow (r := m - 1) (by linarith)
  calc m * |∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * g t|
      ≤ m * ∫ t in (0 : ℝ)..1, |(1 - t) ^ (m - 1) * g t| :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.abs_integral_le_integral_abs zero_le_one) hm.le
    _ ≤ m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
          (hr.mul_continuousOn hg_cont.continuousOn).abs hr fun t ht ↦ ?_) hm.le
        have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
        rw [abs_mul, abs_of_nonneg h1t]; exact mul_le_of_le_one_right h1t (hg_bd t)
    _ = 1 := by
        rw [integral_one_sub_rpow_eq hm 0, sub_zero, Real.one_rpow]
        exact mul_div_cancel₀ 1 hm.ne'

/-- Uniform bound `|nearlyCos m x| ≤ 1` for `0 < m`. -/
theorem abs_nearlyCos_le_one {m : ℝ} (hm : 0 < m) (x : ℝ) : |nearlyCos m x| ≤ 1 := by
  rw [nearlyCos_eq_integral hm]
  exact abs_one_sub_rpow_integral_le_one hm (by fun_prop) fun t ↦ Real.abs_cos_le_one _

/-- Uniform bound `|nearlySin m x| ≤ 1` for `0 < m`. -/
theorem abs_nearlySin_le_one {m : ℝ} (hm : 0 < m) (x : ℝ) : |nearlySin m x| ≤ 1 := by
  rw [nearlySin_eq_integral hm]
  exact abs_one_sub_rpow_integral_le_one hm (by fun_prop) fun t ↦ Real.abs_sin_le_one _

/-- Algebraic decay bound for `nearlyCos m` when `0 < m`:
`|nearlyCos m x| ≤ C * (1 + |x|) ^ (-min m 1)`. -/
theorem abs_nearlyCos_le_of_pos {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ x : ℝ, |nearlyCos m x| ≤ C * (1 + |x|) ^ (-min m 1) := by
  refine abs_le_decay_of_rpow (M := m * (4 + m⁻¹)) (le_min hm.le zero_le_one) (by positivity)
    (fun x _ ↦ abs_nearlyCos_le_one hm x) fun x hx ↦ ?_
  calc |nearlyCos m x|
      = m * |∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.cos (x * t)| := by
        rw [nearlyCos_eq_integral hm, abs_mul, abs_of_pos hm]
    _ ≤ m * ‖∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ (m - 1) •
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ := by
        rw [← re_integral_one_sub_rpow_exp_I hm x]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hm.le
    _ ≤ m * (4 + m⁻¹) * |x| ^ (-min m 1) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (norm_integral_one_sub_rpow_mul_exp_I_le hm hx) hm.le

/-- Algebraic decay bound for `nearlyCos m` when `1 < m`:
`|nearlyCos m x| ≤ C * (1 + |x|) ^ (-min m 2)`. -/
theorem abs_nearlyCos_le_of_one_lt {m : ℝ} (hm : 1 < m) :
    ∃ C > 0, ∀ x : ℝ, |nearlyCos m x| ≤ C * (1 + |x|) ^ (-min m 2) := by
  have hm1 : 0 < m - 1 := by linarith
  refine abs_le_decay_of_rpow (M := m * (m - 1) * (4 + (m - 1)⁻¹))
    (le_min (by linarith) zero_le_two) (by positivity)
    (fun x _ ↦ abs_nearlyCos_le_one (by linarith) x) fun x hx ↦ ?_
  have hmin : -min m 2 = -(1 : ℝ) + -min (m - 1) 1 := by
    rcases le_total m 2 with hm2 | hm2
    · rw [min_eq_left hm2, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hm2, min_eq_right (by linarith)]; ring
  calc |nearlyCos m x|
      = m * (m - 1) * |x|⁻¹ *
          |∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 2) * Real.sin (x * t)| := by
        rw [nearlyCos_eq_mul_integral_sin_of_one_lt hm (fun h ↦ by subst h; norm_num at hx),
          abs_mul, abs_div, abs_of_pos (mul_pos (by linarith) hm1), div_eq_mul_inv]
    _ ≤ m * (m - 1) * |x|⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t : ℝ) ^ ((m - 1) - 1) •
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ := by
        rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring_nf :
            ∀ t ∈ Set.uIcc (0 : ℝ) 1, (1 - t) ^ (m - 2) * Real.sin (x * t) =
              (1 - t) ^ ((m - 1) - 1) * Real.sin (x * t)), ← im_integral_one_sub_rpow_exp_I hm1 x]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by positivity)
    _ ≤ m * (m - 1) * |x|⁻¹ * ((4 + (m - 1)⁻¹) * |x| ^ (-min (m - 1) 1)) :=
        mul_le_mul_of_nonneg_left (norm_integral_one_sub_rpow_mul_exp_I_le hm1 hx) (by positivity)
    _ = m * (m - 1) * (4 + (m - 1)⁻¹) * |x| ^ (-min m 2) := by
        rw [show m * (m - 1) * |x|⁻¹ * ((4 + (m - 1)⁻¹) * |x| ^ (-min (m - 1) 1)) =
            m * (m - 1) * (4 + (m - 1)⁻¹) * (|x|⁻¹ * |x| ^ (-min (m - 1) 1)) by ring,
          hmin, Real.rpow_add (by linarith : 0 < |x|), Real.rpow_neg_one]

/-- Algebraic decay bound for `nearlySin m` when `0 < m`:
`|nearlySin m x| ≤ C * (1 + |x|) ^ (-min m 1)`. -/
theorem abs_nearlySin_le_of_pos {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ x : ℝ, |nearlySin m x| ≤ C * (1 + |x|) ^ (-min m 1) := by
  obtain ⟨C, hC, hbound⟩ := abs_nearlyCos_le_of_one_lt (by linarith : 1 < m + 1)
  have hmin : min (m + 1) 2 = min m 1 + 1 := by
    rcases le_total m 1 with hm1 | hm1
    · rw [min_eq_left hm1, min_eq_left (by linarith)]
    · rw [min_eq_right hm1, min_eq_right (by linarith)]; norm_num
  refine ⟨C / (m + 1), div_pos hC (by linarith), fun x ↦ ?_⟩
  have h1x : 0 < 1 + |x| := by positivity
  have hpow : (1 + |x|) * (1 + |x|) ^ (-min (m + 1) 2) = (1 + |x|) ^ (-min m 1) := by
    rw [hmin, show -(min m 1 + 1) = -1 + -min m 1 by ring, Real.rpow_add h1x,
      Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ h1x.ne', one_mul]
  rw [nearlySin_eq_mul_nearlyCos, abs_mul, abs_div, abs_of_pos (by linarith : 0 < m + 1)]
  calc |x| / (m + 1) * |nearlyCos (m + 1) x|
      ≤ (1 + |x|) / (m + 1) * (C * (1 + |x|) ^ (-min (m + 1) 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by linarith))
          (hbound x) (abs_nonneg _) (by positivity)
    _ = C / (m + 1) * (1 + |x|) ^ (-min m 1) := by rw [← hpow]; ring

end Papers.arxiv_2410_22850

end
