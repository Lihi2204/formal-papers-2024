module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Terminating Hypergeometric, Confluent, and Hermite Eigenfunctions

This module develops the polynomial eigenfunction families appearing in the hypergeometric Pearson
diffusion processes (Table 1 of Saber Jafarizadeh, *Optimal Diffusion Processes*,
`arXiv:2412.20934v1`):

1. **Terminating ordinary hypergeometric polynomials** `₂F₁(-n, b; c; x)`: finite-sum collapse,
   global $C^\infty$ smoothness on `ℝ`, explicit first and second derivative formulas, Gauss's
   second-order hypergeometric differential equation on `ℝ`, and affine-rescaled differential
   equations for `₂F₁(-n, b; c; p + q * x)` (covering Beta, Jacobi, and Fisher–Snedecor
   eigenfunctions).
2. **Terminating confluent hypergeometric polynomials** `confluentHypergeometricPoly n c x`
   (`₁F₁(-n; c; x)`): finite-sum definition, base evaluations, global $C^\infty$ smoothness,
   derivative shift formula, and Kummer's confluent differential equation on `ℝ` (covering
   Cox–Ingersoll–Ross / Laguerre eigenfunctions).
3. **Rescaled probabilists' Hermite eigenfunctions** `ouHermitePoly n x₀ σ x`: definition via
   `Polynomial.hermite`, base evaluations, $C^\infty$ smoothness, derivative formula, and the
   Ornstein–Uhlenbeck differential equation on `ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_20934.ordinaryHypergeometric_neg_nat_eq_sum`,
  `Papers.arxiv_2412_20934.contDiff_ordinaryHypergeometric_neg_nat`,
  `Papers.arxiv_2412_20934.deriv_ordinaryHypergeometric_neg_nat`,
  `Papers.arxiv_2412_20934.deriv_deriv_ordinaryHypergeometric_neg_nat`,
  `Papers.arxiv_2412_20934.ordinaryHypergeometric_neg_nat_ode`,
  `Papers.arxiv_2412_20934.ordinaryHypergeometric_neg_nat_comp_ode`.
* `Papers.arxiv_2412_20934.confluentHypergeometricPoly`,
  `Papers.arxiv_2412_20934.confluentHypergeometricPoly_def`,
  `Papers.arxiv_2412_20934.deriv_confluentHypergeometricPoly`,
  `Papers.arxiv_2412_20934.confluentHypergeometricPoly_ode`.
* `Papers.arxiv_2412_20934.ouHermitePoly`,
  `Papers.arxiv_2412_20934.ouHermitePoly_def`,
  `Papers.arxiv_2412_20934.ouHermitePoly_ode`,
  `Papers.arxiv_2412_20934.ouHermitePoly_std_ode`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1 and Appendix B:
  - Row 1 (Hypergeometric / Beta), Row 2 (Jacobi), Row 7 (Fisher–Snedecor):
    `ordinaryHypergeometric_neg_nat_eq_sum`, `ordinaryHypergeometric_neg_nat_ode`,
    `ordinaryHypergeometric_neg_nat_comp_ode`.
  - Row 3 (CIR / Gamma): `confluentHypergeometricPoly`, `confluentHypergeometricPoly_ode`.
  - Row 4 (Ornstein–Uhlenbeck / Normal): `ouHermitePoly`, `ouHermitePoly_ode`,
    `ouHermitePoly_std_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Polynomial
open scoped ContDiff Nat

namespace Papers.arxiv_2412_20934

/-! ### 1. Terminating Ordinary Hypergeometric Polynomial `₂F₁(-n, b; c; x)` -/

section OrdinaryHypergeometricPoly

private lemma eval_ascPochhammer_succ_left (r : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (r + 1)).eval a = a * (ascPochhammer ℝ r).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma hasDerivAt_finset_poly (n : ℕ) (d : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)
      (∑ r ∈ range (n + 1), (r : ℝ) * d r * x ^ (r - 1)) x := by
  have hterm : ∀ r ∈ range (n + 1),
      HasDerivAt (fun z : ℝ => d r * z ^ r) ((r : ℝ) * d r * x ^ (r - 1)) x := fun r _ => by
    convert (hasDerivAt_pow r x).const_mul (d r) using 1; ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ r ∈ range (n + 1), fun z : ℝ => d r * z ^ r) =
      fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r := by ext z; simp
  rwa [hfun] at hsum

private lemma hasDerivAt_finset_poly_deriv (n : ℕ) (d : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∑ r ∈ range (n + 1), (r : ℝ) * d r * z ^ (r - 1))
      (∑ r ∈ range (n + 1), (r : ℝ) * ((r : ℝ) - 1) * d r * x ^ (r - 2)) x := by
  have hterm : ∀ r ∈ range (n + 1),
      HasDerivAt (fun z : ℝ => (r : ℝ) * d r * z ^ (r - 1))
        ((r : ℝ) * ((r : ℝ) - 1) * d r * x ^ (r - 2)) x := by
    intro r _
    rcases r with _ | _ | k
    · simp [hasDerivAt_const]
    · simp [hasDerivAt_const]
    · have hk1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hk2 : k + 1 + 1 - 2 = k := by omega
      simp only [hk1, hk2]
      convert (hasDerivAt_pow (k + 1) x).const_mul (((k + 1 + 1 : ℕ) : ℝ) * d (k + 1 + 1)) using 1
      push_cast; ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ r ∈ range (n + 1), fun z : ℝ => (r : ℝ) * d r * z ^ (r - 1)) =
      fun z : ℝ => ∑ r ∈ range (n + 1), (r : ℝ) * d r * z ^ (r - 1) := by ext z; simp
  rwa [hfun] at hsum

private lemma contDiff_finset_poly (n : ℕ) (d : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => ∑ r ∈ range (n + 1), d r * x ^ r) :=
  ContDiff.sum fun r _ => contDiff_const.mul (contDiff_id.pow r)

private lemma finset_poly_deriv_shift (n : ℕ) (d : ℕ → ℝ) (hd : d (n + 1) = 0) (x : ℝ) :
    deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) x =
      ∑ r ∈ range (n + 1), ((r : ℝ) + 1) * d (r + 1) * x ^ r := by
  rw [(hasDerivAt_finset_poly n d x).deriv]
  have hshift : ∑ r ∈ range (n + 1), (r : ℝ) * d r * x ^ (r - 1) =
      ∑ r ∈ range (n + 2), (r : ℝ) * d r * x ^ (r - 1) := by
    rw [sum_range_succ _ (n + 1), hd]; simp
  rw [hshift, sum_range_succ']; simp

private lemma finset_poly_mul_deriv (n : ℕ) (d : ℕ → ℝ) (x : ℝ) :
    x * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) x =
      ∑ r ∈ range (n + 1), (r : ℝ) * d r * x ^ r := by
  rw [(hasDerivAt_finset_poly n d x).deriv, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  cases r with | zero => simp | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma finset_poly_mul_second_deriv (n : ℕ) (d : ℕ → ℝ) (hd : d (n + 1) = 0) (x : ℝ) :
    x * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)) x =
      ∑ r ∈ range (n + 1), ((r : ℝ) + 1) * (r : ℝ) * d (r + 1) * x ^ r := by
  have hd1 : deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) =
      fun z : ℝ => ∑ r ∈ range (n + 1), (r : ℝ) * d r * z ^ (r - 1) :=
    funext fun z => (hasDerivAt_finset_poly n d z).deriv
  rw [hd1, (hasDerivAt_finset_poly_deriv n d x).deriv]
  have hshift : ∑ r ∈ range (n + 1), (r : ℝ) * ((r : ℝ) - 1) * d r * x ^ (r - 2) =
      ∑ r ∈ range (n + 2), (r : ℝ) * ((r : ℝ) - 1) * d r * x ^ (r - 2) := by
    rw [sum_range_succ _ (n + 1), hd]; simp
  rw [hshift, sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  cases r with
  | zero => simp
  | succ k => have hk : k + 1 + 1 - 2 = k := by omega
              rw [hk, Nat.cast_succ, pow_succ]; ring

private lemma finset_poly_sq_mul_second_deriv (n : ℕ) (d : ℕ → ℝ) (x : ℝ) :
    x ^ 2 * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)) x =
      ∑ r ∈ range (n + 1), (r : ℝ) * ((r : ℝ) - 1) * d r * x ^ r := by
  have hd1 : deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) =
      fun z : ℝ => ∑ r ∈ range (n + 1), (r : ℝ) * d r * z ^ (r - 1) :=
    funext fun z => (hasDerivAt_finset_poly n d z).deriv
  rw [hd1, (hasDerivAt_finset_poly_deriv n d x).deriv, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rcases r with _ | _ | k
  · simp
  · simp
  · have hk : k + 1 + 1 - 2 = k := by omega
    rw [hk, show x ^ 2 * ((k + 1 + 1 : ℕ) * ((k + 1 + 1 : ℕ) - 1) * d (k + 1 + 1) * x ^ k) =
        (k + 1 + 1 : ℕ) * ((k + 1 + 1 : ℕ) - 1) * d (k + 1 + 1) * (x ^ k * x ^ 2) by ring,
      ← pow_add]

/-- When the first parameter is a nonpositive integer `-(n : ℝ)`, Gauss's ordinary hypergeometric
function `₂F₁ (-(n : ℝ)) b c x` collapses to a terminating polynomial sum of degree at most `n`
for every `x : ℝ`. -/
theorem ordinaryHypergeometric_neg_nat_eq_sum (n : ℕ) (b c x : ℝ) :
    ₂F₁ (-(n : ℝ)) b c x =
      ∑ r ∈ range (n + 1),
        (r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
          (ascPochhammer ℝ r).eval b * ((ascPochhammer ℝ r).eval c)⁻¹ * x ^ r := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_sum (s := range (n + 1))]
  · refine sum_congr rfl fun r _ => ?_; simp only [smul_eq_mul]
  · intro r hr
    have hlt : n < r := by rw [Finset.mem_range, not_lt] at hr; omega
    simp [ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- Terminating `₂F₁ (-(n : ℝ)) b c` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_ordinaryHypergeometric_neg_nat (n : ℕ) (b c : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ => ₂F₁ (-(n : ℝ)) b c x) := by
  have hfn : (fun x : ℝ => ₂F₁ (-(n : ℝ)) b c x) =
      fun x : ℝ => ∑ r ∈ range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : ℝ)) b c r * x ^ r :=
    funext (ordinaryHypergeometric_neg_nat_eq_sum n b c)
  rw [hfn]; exact contDiff_finset_poly n _

private lemma neg_nat_coeff_mul_succ (n r : ℕ) (b c : ℝ) :
    ((r + 1 : ℕ) : ℝ) *
        ordinaryHypergeometricCoefficient (-((n + 1 : ℕ) : ℝ)) b c (r + 1) =
      (-((n + 1 : ℕ) : ℝ)) * b / c *
        ordinaryHypergeometricCoefficient (-(n : ℝ)) (b + 1) (c + 1) r := by
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1) = (r ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((r : ℝ) + 1)⁻¹,
      mul_assoc, inv_mul_cancel₀ hr1, mul_one]
  have ha : -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left, ha, mul_inv]
  calc
    ((r + 1 : ℕ) : ℝ) *
        (((r + 1)! : ℝ)⁻¹ * ((-((n + 1 : ℕ) : ℝ)) * (ascPochhammer ℝ r).eval (-(n : ℝ))) *
          (b * (ascPochhammer ℝ r).eval (b + 1)) *
          (c⁻¹ * ((ascPochhammer ℝ r).eval (c + 1))⁻¹))
      = (((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1)) * (-((n + 1 : ℕ) : ℝ)) * b * c⁻¹ *
          ((ascPochhammer ℝ r).eval (-(n : ℝ)) * (ascPochhammer ℝ r).eval (b + 1) *
            ((ascPochhammer ℝ r).eval (c + 1))⁻¹) := by push_cast; ring
    _ = (-((n + 1 : ℕ) : ℝ)) * b / c *
          ((r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
            (ascPochhammer ℝ r).eval (b + 1) * ((ascPochhammer ℝ r).eval (c + 1))⁻¹) := by
      rw [hfac, div_eq_mul_inv]; ring

/-- `HasDerivAt` formula for `₂F₁ (-(n : ℝ)) b c` on all of `ℝ`. -/
theorem hasDerivAt_ordinaryHypergeometric_neg_nat (n : ℕ) (b c x : ℝ) :
    HasDerivAt (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z)
      ((-(n : ℝ)) * b / c * ₂F₁ (-(n : ℝ) + 1) (b + 1) (c + 1) x) x := by
  have hfn : (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z) =
      fun z : ℝ => ∑ r ∈ range (n + 1),
        ordinaryHypergeometricCoefficient (-(n : ℝ)) b c r * z ^ r :=
    funext (ordinaryHypergeometric_neg_nat_eq_sum n b c)
  rw [hfn]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div]
    convert hasDerivAt_const x (1 : ℝ) using 1
    ext z; simp [ordinaryHypergeometricCoefficient]
  | succ m =>
    have hsum := hasDerivAt_finset_poly (m + 1)
      (ordinaryHypergeometricCoefficient (-((m + 1 : ℕ) : ℝ)) b c) x
    refine hsum.congr_deriv ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have ha : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
    rw [ha, ordinaryHypergeometric_neg_nat_eq_sum m (b + 1) (c + 1) x, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [neg_nat_coeff_mul_succ m r b c]; ring

/-- Explicit first-derivative formula for terminating `₂F₁ (-(n : ℝ)) b c` on `ℝ`. -/
theorem deriv_ordinaryHypergeometric_neg_nat (n : ℕ) (b c x : ℝ) :
    deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z) x =
      (-(n : ℝ)) * b / c * ₂F₁ (-(n : ℝ) + 1) (b + 1) (c + 1) x :=
  (hasDerivAt_ordinaryHypergeometric_neg_nat n b c x).deriv

/-- Derivative formula for `₂F₁ (-((n + 1 : ℕ) : ℝ)) b c` on `ℝ`. -/
theorem deriv_ordinaryHypergeometric_neg_succ (n : ℕ) (b c x : ℝ) :
    deriv (fun z : ℝ => ₂F₁ (-((n + 1 : ℕ) : ℝ)) b c z) x =
      (-((n + 1 : ℕ) : ℝ)) * b / c * ₂F₁ (-(n : ℝ)) (b + 1) (c + 1) x := by
  have ha : -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
  simpa [ha] using deriv_ordinaryHypergeometric_neg_nat (n + 1) b c x

/-- `HasDerivAt` formula for the first derivative of `₂F₁ (-(n : ℝ)) b c` on `ℝ`. -/
theorem hasDerivAt_deriv_ordinaryHypergeometric_neg_nat (n : ℕ) (b c x : ℝ) :
    HasDerivAt (deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z))
      ((-(n : ℝ)) * (-(n : ℝ) + 1) * b * (b + 1) / (c * (c + 1)) *
        ₂F₁ (-(n : ℝ) + 2) (b + 2) (c + 2) x) x := by
  have hd_fun : deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z) =
      fun z : ℝ => (-(n : ℝ)) * b / c * ₂F₁ (-(n : ℝ) + 1) (b + 1) (c + 1) z :=
    funext (deriv_ordinaryHypergeometric_neg_nat n b c)
  rw [hd_fun]
  rcases n with _ | _ | m
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div]; exact hasDerivAt_const x 0
  · have hfn : (fun z : ℝ => (-((1 : ℕ) : ℝ)) * b / c *
        ₂F₁ (-((1 : ℕ) : ℝ) + 1) (b + 1) (c + 1) z) = fun _ : ℝ => -b / c := by
      ext z
      have harg : -((1 : ℕ) : ℝ) + 1 = -((0 : ℕ) : ℝ) := by push_cast; ring
      rw [harg, ordinaryHypergeometric_neg_nat_eq_sum 0 (b + 1) (c + 1) z]; simp [div_eq_mul_inv]
    rw [hfn]; convert hasDerivAt_const x (-b / c) using 1; norm_num
  · have hfn : (fun z : ℝ => (-((m + 2 : ℕ) : ℝ)) * b / c *
        ₂F₁ (-((m + 2 : ℕ) : ℝ) + 1) (b + 1) (c + 1) z) =
        fun z : ℝ => (-((m + 2 : ℕ) : ℝ)) * b / c *
          ₂F₁ (-((m + 1 : ℕ) : ℝ)) (b + 1) (c + 1) z := by ext z; congr 2; push_cast; ring
    rw [hfn]
    refine ((hasDerivAt_ordinaryHypergeometric_neg_nat (m + 1) (b + 1) (c + 1) x).const_mul
      ((-((m + 2 : ℕ) : ℝ)) * b / c)).congr_deriv ?_
    have ha2 : -((m + 1 : ℕ) : ℝ) + 1 = -((m + 2 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [ha2, show b + 1 + 1 = b + 2 by ring, show c + 1 + 1 = c + 2 by ring,
      ← mul_assoc, div_mul_div_comm]
    congr 2; push_cast; ring

/-- Explicit second-derivative formula for terminating `₂F₁ (-(n : ℝ)) b c` on `ℝ`. -/
theorem deriv_deriv_ordinaryHypergeometric_neg_nat (n : ℕ) (b c x : ℝ) :
    deriv (deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z)) x =
      (-(n : ℝ)) * (-(n : ℝ) + 1) * b * (b + 1) / (c * (c + 1)) *
        ₂F₁ (-(n : ℝ) + 2) (b + 2) (c + 2) x :=
  (hasDerivAt_deriv_ordinaryHypergeometric_neg_nat n b c x).deriv

private lemma neg_nat_coeff_recurrence (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) {r : ℕ} (hrn : r ≤ n) :
    ((r : ℝ) + 1) * ((r : ℝ) + c) *
        ordinaryHypergeometricCoefficient (-(n : ℝ)) b c (r + 1) =
      (-(n : ℝ) + r) * (b + r) * ordinaryHypergeometricCoefficient (-(n : ℝ)) b c r := by
  rcases eq_or_lt_of_le hrn with rfl | hlt
  · simp [ordinaryHypergeometricCoefficient,
      ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self r)]
  · have hcr : (r : ℝ) + c ≠ 0 := by rw [add_comm]; exact hc r hlt
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1) = (r ! : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((r : ℝ) + 1)⁻¹,
        mul_assoc, inv_mul_cancel₀ hr1, mul_one]
    have hpoch_c : ((ascPochhammer ℝ (r + 1)).eval c)⁻¹ * ((r : ℝ) + c) =
        ((ascPochhammer ℝ r).eval c)⁻¹ := by
      rw [ascPochhammer_succ_eval, mul_inv, mul_assoc, add_comm c (r : ℝ),
        inv_mul_cancel₀ hcr, mul_one]
    simp only [ordinaryHypergeometricCoefficient]
    calc
      ((r : ℝ) + 1) * ((r : ℝ) + c) *
          (((r + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (r + 1)).eval (-(n : ℝ)) *
            (ascPochhammer ℝ (r + 1)).eval b * ((ascPochhammer ℝ (r + 1)).eval c)⁻¹)
        = (((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1)) *
            (((ascPochhammer ℝ (r + 1)).eval c)⁻¹ * ((r : ℝ) + c)) *
            ((ascPochhammer ℝ r).eval (-(n : ℝ)) * (-(n : ℝ) + r)) *
            ((ascPochhammer ℝ r).eval b * (b + r)) := by
          rw [ascPochhammer_succ_eval r (-(n : ℝ)), ascPochhammer_succ_eval r b]; ring
      _ = (-(n : ℝ) + r) * (b + r) *
            ((r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
              (ascPochhammer ℝ r).eval b * ((ascPochhammer ℝ r).eval c)⁻¹) := by
        rw [hfac, hpoch_c]; ring

/-- **Gauss's hypergeometric differential equation on `ℝ`** for terminating `₂F₁ (-(n : ℝ)) b c`:
assuming `c + k ≠ 0` for all `k < n`, the equation
`x * (1 - x) * f''(x) + (c - (-n + b + 1) * x) * f'(x) + n * b * f(x) = 0` holds for all `x : ℝ`. -/
theorem ordinaryHypergeometric_neg_nat_ode (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) (x : ℝ) :
    x * (1 - x) * deriv (deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z)) x +
      (c - (-(n : ℝ) + b + 1) * x) * deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z) x +
      (n : ℝ) * b * ₂F₁ (-(n : ℝ)) b c x = 0 := by
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient (-(n : ℝ)) b c
  have hf_eq : (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c z) =
      fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r :=
    funext (ordinaryHypergeometric_neg_nat_eq_sum n b c)
  have hd_top : d (n + 1) = 0 := by
    simp only [d, ordinaryHypergeometricCoefficient,
      ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n), mul_zero, zero_mul]
  rw [hf_eq, congrFun hf_eq x]
  have hdecomp :
      x * (1 - x) * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)) x +
        (c - (-(n : ℝ) + b + 1) * x) *
          deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) x +
        (n : ℝ) * b * ∑ r ∈ range (n + 1), d r * x ^ r =
      x * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)) x -
        x ^ 2 * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r)) x +
        c * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) x -
        (-(n : ℝ) + b + 1) * (x * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), d r * z ^ r) x) +
        (n : ℝ) * b * ∑ r ∈ range (n + 1), d r * x ^ r := by ring
  rw [hdecomp, finset_poly_mul_second_deriv n d hd_top x, finset_poly_sq_mul_second_deriv n d x,
    finset_poly_mul_deriv n d x, finset_poly_deriv_shift n d hd_top x, mul_sum, mul_sum, mul_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrec := neg_nat_coeff_recurrence n b hc hrn
  dsimp only [d] at hrec ⊢
  linear_combination x ^ r * hrec

/-- Cleared-denominator affine-rescaled hypergeometric differential equation for
`φ(x) = ₂F₁ (-(n : ℝ)) b c (p + q * x)` on `ℝ`. -/
theorem ordinaryHypergeometric_neg_nat_comp_ode_mul (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) (p q x : ℝ) :
    (p + q * x) * (1 - (p + q * x)) *
        deriv (deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c (p + q * z))) x +
      q * (c - (-(n : ℝ) + b + 1) * (p + q * x)) *
        deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c (p + q * z)) x +
      q ^ 2 * (n : ℝ) * b * ₂F₁ (-(n : ℝ)) b c (p + q * x) = 0 := by
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient (-(n : ℝ)) b c
  let f : ℝ → ℝ := fun z => ₂F₁ (-(n : ℝ)) b c z
  have hf_diff : Differentiable ℝ f :=
    (contDiff_ordinaryHypergeometric_neg_nat n b c).differentiable (by simp)
  have hf1_diff : Differentiable ℝ (deriv f) := fun y => by
    have h1 : deriv f = fun z : ℝ => ∑ r ∈ range (n + 1), (r : ℝ) * d r * z ^ (r - 1) := by
      ext z; rw [show f = fun w : ℝ => ∑ r ∈ range (n + 1), d r * w ^ r from
        funext (ordinaryHypergeometric_neg_nat_eq_sum n b c)]
      exact (hasDerivAt_finset_poly n d z).deriv
    rw [h1]; exact (hasDerivAt_finset_poly_deriv n d y).differentiableAt
  have hd1 : ∀ y : ℝ, deriv (fun z : ℝ => f (p + q * z)) y = q * deriv f (p + q * y) := fun y => by
    have haff : HasDerivAt (fun z : ℝ => p + q * z) q y := by
      simpa using ((hasDerivAt_id y).const_mul q).const_add p
    have hcomp : HasDerivAt (f ∘ fun z : ℝ => p + q * z) (deriv f (p + q * y) * q) y :=
      (hf_diff (p + q * y)).hasDerivAt.comp y haff
    change HasDerivAt (fun z : ℝ => f (p + q * z)) (deriv f (p + q * y) * q) y at hcomp
    rw [hcomp.deriv, mul_comm]
  have hd2 : deriv (deriv (fun z : ℝ => f (p + q * z))) x =
      q ^ 2 * deriv (deriv f) (p + q * x) := by
    rw [funext hd1]
    have haff : HasDerivAt (fun z : ℝ => p + q * z) q x := by
      simpa using ((hasDerivAt_id x).const_mul q).const_add p
    have hcomp : HasDerivAt ((fun w : ℝ => q * deriv f w) ∘ fun z : ℝ => p + q * z)
        ((q * deriv (deriv f) (p + q * x)) * q) x :=
      ((hf1_diff (p + q * x)).hasDerivAt.const_mul q).comp x haff
    change HasDerivAt (fun z : ℝ => q * deriv f (p + q * z))
      ((q * deriv (deriv f) (p + q * x)) * q) x at hcomp
    rw [hcomp.deriv]; ring
  have hode := ordinaryHypergeometric_neg_nat_ode n b hc (p + q * x)
  change (p + q * x) * (1 - (p + q * x)) * deriv (deriv (fun z : ℝ => f (p + q * z))) x +
    q * (c - (-(n : ℝ) + b + 1) * (p + q * x)) * deriv (fun z : ℝ => f (p + q * z)) x +
    q ^ 2 * (n : ℝ) * b * f (p + q * x) = 0
  rw [hd2, hd1 x]; linear_combination q ^ 2 * hode

/-- Affine-rescaled hypergeometric differential equation for `φ(x) = ₂F₁ (-(n : ℝ)) b c (p + q * x)`
with `q ≠ 0` on all of `ℝ`. -/
theorem ordinaryHypergeometric_neg_nat_comp_ode (n : ℕ) (b : ℝ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) (p : ℝ) {q : ℝ} (hq : q ≠ 0) (x : ℝ) :
    ((p + q * x) * (1 - (p + q * x)) / q ^ 2) *
        deriv (deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c (p + q * z))) x +
      ((c - (-(n : ℝ) + b + 1) * (p + q * x)) / q) *
        deriv (fun z : ℝ => ₂F₁ (-(n : ℝ)) b c (p + q * z)) x +
      (n : ℝ) * b * ₂F₁ (-(n : ℝ)) b c (p + q * x) = 0 := by
  have hmul := ordinaryHypergeometric_neg_nat_comp_ode_mul n b hc p q x
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  field_simp [hq, hq2]; linarith

end OrdinaryHypergeometricPoly

/-! ### 2. Terminating Confluent Hypergeometric Polynomial `₁F₁(-n; c; x)` -/

section ConfluentHypergeometricPoly

/-- Terminating Kummer confluent hypergeometric polynomial
`₁F₁(-n; c; x) = ∑_{r=0}^n ((-n)_r / ((c)_r r!)) x^r`. -/
def confluentHypergeometricPoly (n : ℕ) (c x : ℝ) : ℝ :=
  ∑ r ∈ range (n + 1),
    (r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
      ((ascPochhammer ℝ r).eval c)⁻¹ * x ^ r

/-- Definitional unfolding of `confluentHypergeometricPoly`. -/
theorem confluentHypergeometricPoly_def (n : ℕ) (c x : ℝ) :
    confluentHypergeometricPoly n c x =
      ∑ r ∈ range (n + 1),
        (r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
          ((ascPochhammer ℝ r).eval c)⁻¹ * x ^ r :=
  (rfl)

/-- Base evaluation `₁F₁(0; c; x) = 1`. -/
@[simp]
theorem confluentHypergeometricPoly_zero (c x : ℝ) :
    confluentHypergeometricPoly 0 c x = 1 := by simp [confluentHypergeometricPoly]

/-- First-degree evaluation `₁F₁(-1; c; x) = 1 - x / c`. -/
@[simp]
theorem confluentHypergeometricPoly_one (c x : ℝ) :
    confluentHypergeometricPoly 1 c x = 1 - x / c := by
  rw [confluentHypergeometricPoly_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, Nat.factorial_zero, inv_one, ascPochhammer_zero,
    eval_one, mul_one, pow_zero, Nat.factorial_one, ascPochhammer_one, eval_X, pow_one]; ring

/-- Value at the origin `₁F₁(-n; c; 0) = 1`. -/
@[simp]
theorem confluentHypergeometricPoly_eval_zero (n : ℕ) (c : ℝ) :
    confluentHypergeometricPoly n c 0 = 1 := by
  rw [confluentHypergeometricPoly_def, sum_eq_single 0]
  · simp
  · intro r _ hr; simp [zero_pow hr]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

/-- `confluentHypergeometricPoly n c` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_confluentHypergeometricPoly (n : ℕ) (c : ℝ) :
    ContDiff ℝ ⊤ (confluentHypergeometricPoly n c) := contDiff_finset_poly n _

private def confluentCoeff (n : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  (r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) * ((ascPochhammer ℝ r).eval c)⁻¹

private lemma confluentCoeff_mul_succ (n r : ℕ) (c : ℝ) :
    ((r + 1 : ℕ) : ℝ) * confluentCoeff (n + 1) c (r + 1) =
      (-((n + 1 : ℕ) : ℝ)) / c * confluentCoeff n (c + 1) r := by
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1) = (r ! : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((r : ℝ) + 1)⁻¹,
      mul_assoc, inv_mul_cancel₀ hr1, mul_one]
  have ha : -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) := by push_cast; ring
  simp only [confluentCoeff, eval_ascPochhammer_succ_left, ha, mul_inv]
  calc
    ((r + 1 : ℕ) : ℝ) *
        (((r + 1)! : ℝ)⁻¹ * ((-((n + 1 : ℕ) : ℝ)) * (ascPochhammer ℝ r).eval (-(n : ℝ))) *
          (c⁻¹ * ((ascPochhammer ℝ r).eval (c + 1))⁻¹))
      = (((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1)) * (-((n + 1 : ℕ) : ℝ)) * c⁻¹ *
          ((ascPochhammer ℝ r).eval (-(n : ℝ)) * ((ascPochhammer ℝ r).eval (c + 1))⁻¹) := by
        push_cast; ring
    _ = (-((n + 1 : ℕ) : ℝ)) / c *
          ((r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
            ((ascPochhammer ℝ r).eval (c + 1))⁻¹) := by rw [hfac, div_eq_mul_inv]; ring

/-- `HasDerivAt` formula for `confluentHypergeometricPoly n c` on `ℝ`. -/
theorem hasDerivAt_confluentHypergeometricPoly (n : ℕ) (c x : ℝ) :
    HasDerivAt (confluentHypergeometricPoly n c)
      (-(n : ℝ) / c * confluentHypergeometricPoly (n - 1) (c + 1) x) x := by
  have hfn : confluentHypergeometricPoly n c =
      fun z : ℝ => ∑ r ∈ range (n + 1), confluentCoeff n c r * z ^ r := rfl
  rw [hfn]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_div, zero_mul]
    convert hasDerivAt_const x (1 : ℝ) using 1
    ext z; simp [confluentCoeff]
  | succ m =>
    have hsum := hasDerivAt_finset_poly (m + 1) (confluentCoeff (m + 1) c) x
    refine hsum.congr_deriv ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_one_sub_one]
    rw [confluentHypergeometricPoly_def, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have hstep := confluentCoeff_mul_succ m r c
    dsimp only [confluentCoeff] at hstep ⊢
    linear_combination x ^ r * hstep

/-- Explicit derivative formula for `confluentHypergeometricPoly n c` on `ℝ`. -/
theorem deriv_confluentHypergeometricPoly (n : ℕ) (c x : ℝ) :
    deriv (confluentHypergeometricPoly n c) x =
      -(n : ℝ) / c * confluentHypergeometricPoly (n - 1) (c + 1) x :=
  (hasDerivAt_confluentHypergeometricPoly n c x).deriv

private lemma confluentCoeff_recurrence (n : ℕ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) {r : ℕ} (hrn : r ≤ n) :
    ((r : ℝ) + 1) * ((r : ℝ) + c) * confluentCoeff n c (r + 1) =
      (-(n : ℝ) + r) * confluentCoeff n c r := by
  rcases eq_or_lt_of_le hrn with rfl | hlt
  · simp [confluentCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self r)]
  · have hcr : (r : ℝ) + c ≠ 0 := by rw [add_comm]; exact hc r hlt
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hfac : ((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1) = (r ! : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_comm ((r : ℝ) + 1)⁻¹,
        mul_assoc, inv_mul_cancel₀ hr1, mul_one]
    have hpoch_c : ((ascPochhammer ℝ (r + 1)).eval c)⁻¹ * ((r : ℝ) + c) =
        ((ascPochhammer ℝ r).eval c)⁻¹ := by
      rw [ascPochhammer_succ_eval, mul_inv, mul_assoc, add_comm c (r : ℝ),
        inv_mul_cancel₀ hcr, mul_one]
    simp only [confluentCoeff]
    calc
      ((r : ℝ) + 1) * ((r : ℝ) + c) *
          (((r + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (r + 1)).eval (-(n : ℝ)) *
            ((ascPochhammer ℝ (r + 1)).eval c)⁻¹)
        = (((r + 1)! : ℝ)⁻¹ * ((r : ℝ) + 1)) *
            (((ascPochhammer ℝ (r + 1)).eval c)⁻¹ * ((r : ℝ) + c)) *
            ((ascPochhammer ℝ r).eval (-(n : ℝ)) * (-(n : ℝ) + r)) := by
          rw [ascPochhammer_succ_eval r (-(n : ℝ))]; ring
      _ = (-(n : ℝ) + r) *
            ((r !⁻¹ : ℝ) * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
              ((ascPochhammer ℝ r).eval c)⁻¹) := by rw [hfac, hpoch_c]; ring

/-- **Kummer's confluent hypergeometric differential equation on `ℝ`**: assuming `c + k ≠ 0` for
all `k < n`, `x * g''(x) + (c - x) * g'(x) + n * g(x) = 0` holds for all `x : ℝ`. -/
theorem confluentHypergeometricPoly_ode (n : ℕ) {c : ℝ}
    (hc : ∀ k < n, c + (k : ℝ) ≠ 0) (x : ℝ) :
    x * deriv (deriv (confluentHypergeometricPoly n c)) x +
      (c - x) * deriv (confluentHypergeometricPoly n c) x +
      (n : ℝ) * confluentHypergeometricPoly n c x = 0 := by
  let e : ℕ → ℝ := confluentCoeff n c
  have he_top : e (n + 1) = 0 := by
    simp only [e, confluentCoeff, ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n),
      mul_zero, zero_mul]
  have hf_eq : confluentHypergeometricPoly n c =
      fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r := rfl
  have hdecomp :
      x * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r)) x +
        (c - x) * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r) x +
        (n : ℝ) * ∑ r ∈ range (n + 1), e r * x ^ r =
      x * deriv (deriv (fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r)) x +
        c * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r) x -
        x * deriv (fun z : ℝ => ∑ r ∈ range (n + 1), e r * z ^ r) x +
        (n : ℝ) * ∑ r ∈ range (n + 1), e r * x ^ r := by ring
  rw [hf_eq, hdecomp, finset_poly_mul_second_deriv n e he_top x,
    finset_poly_mul_deriv n e x, finset_poly_deriv_shift n e he_top x, mul_sum, mul_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrec := confluentCoeff_recurrence n hc hrn
  dsimp only [e] at hrec ⊢
  linear_combination x ^ r * hrec

end ConfluentHypergeometricPoly

/-! ### 3. Rescaled Probabilists' Hermite Eigenfunctions `ouHermitePoly` -/

section HermiteEigenfunctions

/-- Rescaled probabilists' Hermite eigenfunction `H_n((x - x₀) / σ)` for the Ornstein–Uhlenbeck
process with mean `x₀` and standard deviation `σ`. -/
def ouHermitePoly (n : ℕ) (x₀ σ x : ℝ) : ℝ :=
  aeval ((x - x₀) / σ) (hermite n)

/-- Definitional unfolding of `ouHermitePoly`. -/
theorem ouHermitePoly_def (n : ℕ) (x₀ σ x : ℝ) :
    ouHermitePoly n x₀ σ x = aeval ((x - x₀) / σ) (hermite n) := (rfl)

/-- Zeroth-degree Ornstein–Uhlenbeck Hermite polynomial `H_0((x - x₀) / σ) = 1`. -/
@[simp]
theorem ouHermitePoly_zero (x₀ σ x : ℝ) : ouHermitePoly 0 x₀ σ x = 1 := by simp [ouHermitePoly]

/-- First-degree Ornstein–Uhlenbeck Hermite polynomial `H_1((x - x₀) / σ) = (x - x₀) / σ`. -/
@[simp]
theorem ouHermitePoly_one (x₀ σ x : ℝ) : ouHermitePoly 1 x₀ σ x = (x - x₀) / σ := by
  simp [ouHermitePoly]

/-- Standard parameter specialization `ouHermitePoly n 0 1 x = aeval x (hermite n)`. -/
@[simp]
theorem ouHermitePoly_zero_one (n : ℕ) (x : ℝ) :
    ouHermitePoly n 0 1 x = aeval x (hermite n) := by simp [ouHermitePoly]

/-- `ouHermitePoly n x₀ σ` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_ouHermitePoly (n : ℕ) (x₀ σ : ℝ) :
    ContDiff ℝ ⊤ (ouHermitePoly n x₀ σ) := by
  have hfun : ouHermitePoly n x₀ σ = fun x : ℝ =>
      ∑ i ∈ range ((hermite n).natDegree + 1),
        ((hermite n).coeff i : ℝ) * ((x - x₀) / σ) ^ i := by
    ext x; rw [ouHermitePoly_def, aeval_eq_sum_range]; simp [Algebra.smul_def]
  rw [hfun]
  exact ContDiff.sum fun i _ =>
    contDiff_const.mul (((contDiff_id.sub contDiff_const).div_const σ).pow i)

private lemma hasDerivAt_aeval_aff (p : ℤ[X]) (x₀ σ x : ℝ) :
    HasDerivAt (fun z : ℝ => aeval ((z - x₀) / σ) p)
      (σ⁻¹ * aeval ((x - x₀) / σ) (derivative p)) x := by
  have haff : HasDerivAt (fun z : ℝ => (z - x₀) / σ) σ⁻¹ x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x₀).div_const σ
  have hcomp : HasDerivAt ((fun w : ℝ => aeval w p) ∘ fun z : ℝ => (z - x₀) / σ)
      (aeval ((x - x₀) / σ) (derivative p) * σ⁻¹) x :=
    (p.hasDerivAt_aeval ((x - x₀) / σ)).comp x haff
  change HasDerivAt (fun z : ℝ => aeval ((z - x₀) / σ) p)
    (aeval ((x - x₀) / σ) (derivative p) * σ⁻¹) x at hcomp
  exact hcomp.congr_deriv (mul_comm _ _)

/-- `HasDerivAt` formula for `ouHermitePoly n x₀ σ` on `ℝ`. -/
theorem hasDerivAt_ouHermitePoly (n : ℕ) (x₀ σ x : ℝ) :
    HasDerivAt (ouHermitePoly n x₀ σ)
      (σ⁻¹ * aeval ((x - x₀) / σ) (derivative (hermite n))) x :=
  hasDerivAt_aeval_aff (hermite n) x₀ σ x

/-- Explicit first-derivative formula for `ouHermitePoly n x₀ σ` on `ℝ`. -/
theorem deriv_ouHermitePoly (n : ℕ) (x₀ σ x : ℝ) :
    deriv (ouHermitePoly n x₀ σ) x =
      σ⁻¹ * aeval ((x - x₀) / σ) (derivative (hermite n)) :=
  (hasDerivAt_ouHermitePoly n x₀ σ x).deriv

private lemma hermite_ode_poly (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + n • hermite n = 0 := by
  have h1 := congrArg derivative (hermite_succ n)
  rw [derivative_hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul,
    succ_nsmul] at h1
  calc
    derivative (derivative (hermite n)) - X * derivative (hermite n) + n • hermite n
      = (n • hermite n + hermite n) - (hermite n + X * derivative (hermite n) -
          derivative (derivative (hermite n))) := by abel
    _ = 0 := by rw [h1, sub_self]

/-- **Ornstein–Uhlenbeck differential equation on `ℝ`** for `ouHermitePoly n x₀ σ` (`σ ≠ 0`):
`σ ^ 2 * φ''(x) - (x - x₀) * φ'(x) + n * φ(x) = 0`. -/
theorem ouHermitePoly_ode (n : ℕ) (x₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    σ ^ 2 * deriv (deriv (ouHermitePoly n x₀ σ)) x -
      (x - x₀) * deriv (ouHermitePoly n x₀ σ) x +
      (n : ℝ) * ouHermitePoly n x₀ σ x = 0 := by
  have hd1 : deriv (ouHermitePoly n x₀ σ) =
      fun z : ℝ => σ⁻¹ * aeval ((z - x₀) / σ) (derivative (hermite n)) :=
    funext (deriv_ouHermitePoly n x₀ σ)
  have hd2 : deriv (deriv (ouHermitePoly n x₀ σ)) x =
      (σ ^ 2)⁻¹ * aeval ((x - x₀) / σ) (derivative (derivative (hermite n))) := by
    rw [hd1]
    have h := (hasDerivAt_aeval_aff (derivative (hermite n)) x₀ σ x).const_mul σ⁻¹
    simpa [sq, mul_inv, mul_assoc] using h.deriv
  have hpoly := congrArg (aeval ((x - x₀) / σ)) (hermite_ode_poly n)
  simp only [map_add, map_sub, map_mul, aeval_X, nsmul_eq_mul, map_natCast, map_zero] at hpoly
  rw [hd2, deriv_ouHermitePoly, ouHermitePoly_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [show σ ^ 2 * ((σ ^ 2)⁻¹ * aeval ((x - x₀) / σ) (derivative (derivative (hermite n)))) =
        aeval ((x - x₀) / σ) (derivative (derivative (hermite n))) by
      rw [← mul_assoc, mul_inv_cancel₀ hσ2, one_mul],
    show (x - x₀) * (σ⁻¹ * aeval ((x - x₀) / σ) (derivative (hermite n))) =
        ((x - x₀) / σ) * aeval ((x - x₀) / σ) (derivative (hermite n)) by
      rw [div_eq_mul_inv]; ring]
  exact hpoly

/-- Standard Ornstein–Uhlenbeck differential equation (`x₀ = 0, σ = 1`) for
`ouHermitePoly n 0 1`. -/
theorem ouHermitePoly_std_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (ouHermitePoly n 0 1)) x -
      x * deriv (ouHermitePoly n 0 1) x +
      (n : ℝ) * ouHermitePoly n 0 1 x = 0 := by
  simpa using ouHermitePoly_ode n 0 one_ne_zero x

end HermiteEigenfunctions

end Papers.arxiv_2412_20934
