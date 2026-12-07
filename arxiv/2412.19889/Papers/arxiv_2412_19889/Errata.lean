module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Diaz, Esmeralda Mainar, "Cauchy-type
   identities through collocation matrices", arXiv:2412.19889v1, https://arxiv.org/abs/2412.19889.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DenseDiffeomorphism
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_19889.MainTheorem

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Source Discrepancies and Joint Non-Vacuity Witnesses

This module proves counterexamples for all seven mathematical discrepancies identified in
`main.tex`, together with joint non-vacuity witnesses for the
repaired Theorem 1 hypotheses at `n = 2` and `n = 3`, using standard Lean axioms only.

## Main declarations

* `expNegInvSq_iteratedDeriv_zero`, `expNegInvSq_maclaurin_radius`,
  `erratum_1_smooth_not_sufficient`: smoothness (`C^∞`) without analyticity fails Theorem 1.
* `erratum_2_cauchy_det_sign`: missing `(-1)^{n(n-1)/2}` sign in the Cauchy determinant identity.
* `erratum_3_poly_degree_lt_n`: polynomial degree `m < n` does not force vanishing at `m = n - 1`.
* `erratum_4_poly_b0_omitted`: omitting `b_0 = 1` does not force `B_λ = 1`.
* `erratum_5_inv_one_add_sq_coeff_sign`, `erratum_5_inv_one_add_sq_sum_sign`:
  sign error `2|λ| - n(n-1)` in `G_λ` and the resulting collocation series for `(1 + x^2)⁻¹`.
* `erratum_6_sin_coeff_sign`, `erratum_6_sin_sum_sign`:
  sign error `2|λ| + n(n+1)` in `G_λ` and the resulting series for `sin x`.
* `erratum_7_log_coeff_bot`, `erratum_7_log_coeff_one`, `erratum_7_log_coeff_two_one`,
  `erratum_7_log_sum`: errors in `G_λ` and the series for `log (1 - x)`.
* `nonvacuity_n2`, `nonvacuity_n3`: joint non-vacuity witnesses for `n = 2` and `n = 3`.

## Source correspondence

* `main.tex`, line 102 (`erratum_1_smooth_not_sufficient`).
* `main.tex`, line 198 (`erratum_2_cauchy_det_sign`).
* `main.tex`, line 223 (`erratum_3_poly_degree_lt_n`).
* `main.tex`, line 225 (`erratum_4_poly_b0_omitted`).
* `main.tex`, line 279 (`erratum_5_*`).
* `main.tex`, lines 325 and 329 (`erratum_6_*`).
* `main.tex`, lines 342–343 (`erratum_7_*`).
-/

public section

namespace Papers.arxiv_2412_19889

open scoped BigOperators ContDiff Matrix Nat Polynomial

section Helpers

private theorem fin_one_injective {α : Type*} (v : Fin 1 → α) : Function.Injective v :=
  fun i j _ ↦ Subsingleton.elim i j

private theorem fin2_injective {α : Type*} {v : Fin 2 → α} (h : v 0 ≠ v 1) :
    Function.Injective v := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private theorem fin3_injective {α : Type*} {v : Fin 3 → α}
    (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2) (h12 : v 1 ≠ v 2) : Function.Injective v :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private theorem mem_eball_one_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    x ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one]
  exact hx

private theorem vandermondeDet_fin_one {R : Type*} [CommRing R] (x : Fin 1 → R) :
    vandermondeDet x = 1 := by
  rw [vandermondeDet_eq_prod_sub, Fin.prod_univ_one]
  have hIoi : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; simp [Fin.eq_zero j]
  rw [hIoi, Finset.prod_empty]

private theorem ofRowLens_one_specs :
    let μ := YoungDiagram.ofRowLens [1] (by decide)
    μ.colLen 0 = 1 ∧ μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 0 ∧ μ.card = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl
  · simpa using YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]
      decide)
  · rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl

private theorem inv_one_sub_hasFPowerSeries :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ (1 - t)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ (fun _ : ℕ ↦ (1 : ℝ))) 0 1 := by
  refine hasFPowerSeriesOnBall_ofScalars zero_lt_one ?_ ?_
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      ← Real.norm_eq_abs] at hy
    simpa [one_mul] using hasSum_geometric_of_norm_lt_one hy
  · intro r' hr'
    simpa [norm_one, one_mul] using
      summable_geometric_of_lt_one r'.coe_nonneg (by exact_mod_cast hr')

private theorem inv_one_add_sq_hasFPowerSeries :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ if Even k then (-1 : ℝ) ^ (k / 2) else 0))
      0 1 := by
  let c : ℕ → ℝ := fun k ↦ if Even k then (-1 : ℝ) ^ (k / 2) else 0
  refine hasFPowerSeriesOnBall_ofScalars zero_lt_one ?_ ?_
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hy
    have hny : ‖-(y ^ 2)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_pow]
      exact pow_lt_one₀ (abs_nonneg y) hy two_ne_zero
    have hgeom : HasSum (fun n : ℕ ↦ (-(y ^ 2)) ^ n) (1 + y ^ 2)⁻¹ := by
      simpa [sub_neg_eq_add] using hasSum_geometric_of_norm_lt_one hny
    have hcomp : HasSum (fun n : ℕ ↦ c (2 * n) * y ^ (2 * n)) (1 + y ^ 2)⁻¹ := by
      refine hgeom.congr_fun fun n ↦ ?_
      simp only [c, show Even (2 * n) from ⟨n, two_mul n⟩, ↓reduceIte,
        Nat.mul_div_right _ zero_lt_two]
      rw [pow_mul, ← mul_pow, neg_one_mul]
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff ?_).mp hcomp
    intro k hk
    by_cases hev : Even k
    · obtain ⟨n, rfl⟩ := hev; exact False.elim (hk ⟨n, two_mul n⟩)
    · simp [hev]
  · intro r' hr'
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one r'.coe_nonneg (by exact_mod_cast hr'))
    have hck : ‖c k‖ ≤ 1 := by by_cases hev : Even k <;> simp [c, hev]
    exact (mul_le_mul_of_nonneg_right hck (pow_nonneg r'.coe_nonneg k)).trans_eq (one_mul _)

private theorem sin_hasFPowerSeries :
    HasFPowerSeriesOnBall Real.sin
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ if Odd k then (-1 : ℝ) ^ ((k - 1) / 2) / (k ! : ℝ) else 0)) 0 ⊤ := by
  let c : ℕ → ℝ := fun k ↦ if Odd k then (-1 : ℝ) ^ ((k - 1) / 2) / (k ! : ℝ) else 0
  refine hasFPowerSeriesOnBall_ofScalars ENNReal.zero_lt_top ?_ ?_
  · intro y _
    have hcomp : HasSum (fun n : ℕ ↦ c (2 * n + 1) * y ^ (2 * n + 1)) (Real.sin y) := by
      refine (Real.hasSum_sin y).congr_fun fun n ↦ ?_
      simp only [c, show Odd (2 * n + 1) from ⟨n, rfl⟩, ↓reduceIte, Nat.add_sub_cancel,
        Nat.mul_div_right _ zero_lt_two]
      ring
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
    refine (hinj.hasSum_iff ?_).mp hcomp
    intro k hk
    by_cases hodd : Odd k
    · obtain ⟨n, rfl⟩ := hodd; exact False.elim (hk ⟨n, rfl⟩)
    · simp [hodd]
  · intro r' _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (Real.summable_pow_div_factorial (r' : ℝ))
    have hck : ‖c k‖ ≤ ((k ! : ℝ))⁻¹ := by
      by_cases hodd : Odd k
      · simp [c, hodd]
      · simp only [c, hodd, ↓reduceIte, norm_zero]; positivity
    exact (mul_le_mul_of_nonneg_right hck (pow_nonneg r'.coe_nonneg k)).trans_eq
      (div_eq_inv_mul _ _).symm

private theorem log_one_sub_hasFPowerSeries :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ Real.log (1 - t))
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ if k = 0 then 0 else -(k : ℝ)⁻¹)) 0 1 := by
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -(k : ℝ)⁻¹
  refine hasFPowerSeriesOnBall_ofScalars zero_lt_one ?_ ?_
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hy
    have hlog : HasSum (fun n : ℕ ↦ -(y ^ (n + 1) / ((n : ℝ) + 1))) (Real.log (1 - y)) := by
      simpa using (Real.hasSum_pow_div_log_of_abs_lt_one hy).neg
    have hcomp : HasSum (fun n : ℕ ↦ c (n + 1) * y ^ (n + 1)) (Real.log (1 - y)) := by
      refine hlog.congr_fun fun n ↦ ?_; simp [c, div_eq_inv_mul, mul_comm]
    refine (Nat.succ_injective.hasSum_iff ?_).mp hcomp
    intro k hk
    cases k with
    | zero => simp
    | succ m => exact False.elim (hk ⟨m, rfl⟩)
  · intro r' hr'
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one r'.coe_nonneg (by exact_mod_cast hr'))
    have hck : ‖c k‖ ≤ 1 := by
      cases k with
      | zero => simp [c]
      | succ m =>
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_neg,
          Real.norm_eq_abs, abs_inv]
        rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
    exact (mul_le_mul_of_nonneg_right hck (pow_nonneg r'.coe_nonneg k)).trans_eq (one_mul _)

end Helpers

section Erratum1

private theorem expNegInvSq_poly_iteratedDeriv_zero (k : ℕ) (p : ℝ[X]) :
    iteratedDeriv k (fun x : ℝ ↦ p.eval x⁻¹ * Real.expNegInvSq x) 0 = 0 := by
  induction k generalizing p with
  | zero => simp [Real.expNegInvSq_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun x : ℝ ↦ p.eval x⁻¹ * Real.expNegInvSq x) = fun x : ℝ ↦
        (Polynomial.X ^ 2 * (2 * Polynomial.X * p - Polynomial.derivative p)).eval x⁻¹ *
          Real.expNegInvSq x :=
      funext fun x ↦ (Real.hasDerivAt_polynomial_eval_inv_mul_sq p x).deriv
    rw [hderiv]
    exact ih _

/-- Every iterated derivative of `Real.expNegInvSq` at `0` vanishes. -/
theorem expNegInvSq_iteratedDeriv_zero (k : ℕ) :
    iteratedDeriv k Real.expNegInvSq 0 = 0 := by
  have hfun : Real.expNegInvSq = fun x : ℝ ↦ (1 : ℝ[X]).eval x⁻¹ * Real.expNegInvSq x := by
    ext x; simp
  rw [hfun]
  exact expNegInvSq_poly_iteratedDeriv_zero k 1

/-- The Maclaurin power series of `Real.expNegInvSq` has infinite radius of convergence `⊤`. -/
theorem expNegInvSq_maclaurin_radius :
    (FormalMultilinearSeries.ofScalars ℝ
      (fun k ↦ iteratedDeriv k Real.expNegInvSq 0 / (k ! : ℝ))).radius = ⊤ := by
  refine top_le_iff.mp (ENNReal.le_of_forall_nnreal_lt fun r _ ↦ ?_)
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  simp [expNegInvSq_iteratedDeriv_zero, summable_zero]

/-- Smoothness (`C^∞`) without analyticity does not suffice for the collocation identity:
`Real.expNegInvSq` is `C^∞` with Maclaurin radius `⊤`, yet at `n = 1`, `a = ![1]`, `x = ![1]`
all series terms vanish while the collocation ratio equals `Real.exp (-1) ≠ 0`. -/
theorem erratum_1_smooth_not_sufficient :
    let g : ℝ → ℝ := Real.expNegInvSq
    let a : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![1]
    ContDiff ℝ ∞ g ∧
    (FormalMultilinearSeries.ofScalars ℝ
      (fun k ↦ iteratedDeriv k g 0 / (k ! : ℝ))).radius = ⊤ ∧
    Function.Injective a ∧ Function.Injective x ∧
    (∀ i j : Fin 1, a j * x i ∈ Metric.eball (0 : ℝ) ⊤) ∧
    HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff 1 g μ / (hookFactorial 1 μ : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ))
      0 ∧
    (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) =
      Real.exp (-1) ∧
    (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) ≠ 0 ∧
    ¬ HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff 1 g μ / (hookFactorial 1 μ : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  dsimp only
  have hterm : ∀ μ : YoungDiagram,
      (collocationCoeff 1 Real.expNegInvSq μ / (hookFactorial 1 μ : ℝ)) *
        MvPolynomial.eval (![(1 : ℝ)]) (TauCeti.diagramSchurPoly 1 ℝ μ) *
        MvPolynomial.eval (![(1 : ℝ)]) (TauCeti.diagramSchurPoly 1 ℝ μ) = 0 := fun μ ↦ by
    have hcoeff : collocationCoeff 1 Real.expNegInvSq μ = 0 := by
      rw [collocationCoeff_def, Fin.prod_univ_one, expNegInvSq_iteratedDeriv_zero]
    simp [hcoeff]
  have hsum0 : HasSum
      (fun μ : YoungDiagram ↦
        (collocationCoeff 1 Real.expNegInvSq μ / (hookFactorial 1 μ : ℝ)) *
          MvPolynomial.eval (![(1 : ℝ)]) (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval (![(1 : ℝ)]) (TauCeti.diagramSchurPoly 1 ℝ μ))
      0 := hasSum_zero.congr_fun hterm
  have hrhs : (collocationMatrix Real.expNegInvSq ![1] ![1]).det /
      (vandermondeDet ![(1 : ℝ)] * vandermondeDet ![(1 : ℝ)]) = Real.exp (-1) := by
    rw [Matrix.det_fin_one, collocationMatrix_apply, vandermondeDet_fin_one]
    simp [Real.expNegInvSq_def]
  have hne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
  refine ⟨Real.contDiff_expNegInvSq, expNegInvSq_maclaurin_radius, fin_one_injective _,
    fin_one_injective _, fun _ _ ↦ Metric.mem_eball.mpr (edist_lt_top _ _), hsum0, hrhs,
    hrhs ▸ hne, fun hbad ↦ hne (hrhs ▸ hbad.unique hsum0)⟩

end Erratum1

section Erratum2

/-- The literal Cauchy determinant identity without the factor `(-1)^{n(n-1)/2}` fails over
`ℚ` at `n = 2`, `x = ![0, 1]`, `y = ![2, 3]`: the LHS is `-1 / 12` while the RHS is `1 / 12`. -/
theorem erratum_2_cauchy_det_sign :
    let x : Fin 2 → ℚ := ![0, 1]
    let y : Fin 2 → ℚ := ![2, 3]
    Function.Injective x ∧ Function.Injective y ∧
    (∀ i j : Fin 2, x i - y j ≠ 0) ∧
    (Matrix.cauchySubMatrix x y).det = (-1 : ℚ) / 12 ∧
    (vandermondeDet x * vandermondeDet y) / (∏ i : Fin 2, ∏ j : Fin 2, (x i - y j)) =
      (1 : ℚ) / 12 ∧
    (Matrix.cauchySubMatrix x y).det ≠
      (vandermondeDet x * vandermondeDet y) / (∏ i : Fin 2, ∏ j : Fin 2, (x i - y j)) := by
  dsimp only
  have hxy : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℚ) i - (![2, 3] : Fin 2 → ℚ) j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num
  have hdet : (Matrix.cauchySubMatrix (![0, 1] : Fin 2 → ℚ) (![2, 3] : Fin 2 → ℚ)).det =
      (-1 : ℚ) / 12 := by
    rw [Matrix.det_fin_two]; simp [Matrix.cauchySubMatrix_apply]; norm_num
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hrhs : (vandermondeDet (![0, 1] : Fin 2 → ℚ) * vandermondeDet (![2, 3] : Fin 2 → ℚ)) /
      (∏ i : Fin 2, ∏ j : Fin 2, ((![0, 1] : Fin 2 → ℚ) i - (![2, 3] : Fin 2 → ℚ) j)) =
      (1 : ℚ) / 12 := by
    rw [vandermondeDet_eq_prod_sub, vandermondeDet_eq_prod_sub]
    simp [Fin.prod_univ_two, hIoi0, hIoi1]; norm_num
  refine ⟨fin2_injective (by norm_num), fin2_injective (by norm_num), hxy, hdet, hrhs, ?_⟩
  rw [hdet, hrhs]; norm_num

end Erratum2

section Erratum3

/-- A polynomial of degree `m = n - 1` (`m < n`) need not have vanishing `G_λ` or vanishing
collocation determinant: at `n = 2`, `m = 1`, `g t = 1 + t`, `a = ![0, 1]`, `x = ![0, 1]`,
both `collocationCoeff 2 g ⊥ = 1 ≠ 0` and `(collocationMatrix g a x).det = 1 ≠ 0`. -/
theorem erratum_3_poly_degree_lt_n :
    let g : ℝ → ℝ := fun t ↦ 1 + t
    let a : Fin 2 → ℝ := ![0, 1]
    let x : Fin 2 → ℝ := ![0, 1]
    (Polynomial.C (1 : ℝ) + Polynomial.X).natDegree < 2 ∧
    (∀ t : ℝ, g t = (Polynomial.C (1 : ℝ) + Polynomial.X).eval t) ∧
    Function.Injective a ∧ Function.Injective x ∧
    collocationCoeff 2 g ⊥ = 1 ∧ collocationCoeff 2 g ⊥ ≠ 0 ∧
    (collocationMatrix g a x).det = 1 ∧ (collocationMatrix g a x).det ≠ 0 := by
  dsimp only
  have hdeg : (Polynomial.C (1 : ℝ) + Polynomial.X).natDegree < 2 := by
    rw [add_comm, Polynomial.natDegree_X_add_C]; norm_num
  have hinj : Function.Injective (![0, 1] : Fin 2 → ℝ) := fin2_injective (by norm_num)
  have hderiv : deriv (fun t : ℝ ↦ (1 : ℝ) + t) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv
  have hcoeff : collocationCoeff 2 (fun t : ℝ ↦ 1 + t) ⊥ = 1 := by
    rw [collocationCoeff_def, Fin.prod_univ_two]
    simp [YoungDiagram.betaNumber_def, iteratedDeriv_one, hderiv]
  have hdet : (collocationMatrix (fun t : ℝ ↦ 1 + t) ![0, 1] ![0, 1]).det = 1 := by
    rw [Matrix.det_fin_two]; simp [collocationMatrix_apply]
  refine ⟨hdeg, fun t ↦ by simp, hinj, hinj, hcoeff, by rw [hcoeff]; norm_num, hdet,
    by rw [hdet]; norm_num⟩

end Erratum3

section Erratum4

/-- Omitting `b_0 = 1` from the truncation hypothesis `b_1 = ... = b_m = 1` does not yield
`B_λ = 1`: at `n = 2`, `m = 2`, `g t = t + t ^ 2` satisfies `b_1 = b_2 = 1`, yet
`B_⊥ = b_1 * b_0 = 0 ≠ 1` and `collocationCoeff 2 g ⊥ = 0 ≠ hookFactorial 2 ⊥`. -/
theorem erratum_4_poly_b0_omitted :
    let P : Polynomial ℝ := Polynomial.X + Polynomial.X ^ 2
    let g : ℝ → ℝ := fun t ↦ t + t ^ 2
    P.natDegree = 2 ∧
    (∀ t : ℝ, g t = P.eval t) ∧
    (∀ k ∈ Finset.Icc 1 2, P.coeff k = 1) ∧
    (∏ l : Fin 2, P.coeff ((⊥ : YoungDiagram).betaNumber 2 l)) = 0 ∧
    collocationCoeff 2 g ⊥ = 0 ∧
    collocationCoeff 2 g ⊥ ≠ (hookFactorial 2 ⊥ : ℝ) := by
  dsimp only
  have hdeg : (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
    have hlt : (Polynomial.X : Polynomial ℝ).natDegree <
        (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by simp
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]; simp
  have hbk : ∀ k ∈ Finset.Icc 1 2,
      (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ).coeff k = 1 := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    interval_cases k <;> simp [Polynomial.coeff_X]
  have hB : (∏ l : Fin 2,
      (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ).coeff
        ((⊥ : YoungDiagram).betaNumber 2 l)) = 0 := by
    rw [Fin.prod_univ_two]; simp [YoungDiagram.betaNumber_def]
  have hG : collocationCoeff 2 (fun t : ℝ ↦ t + t ^ 2) ⊥ = 0 := by
    rw [collocationCoeff_def, Fin.prod_univ_two]; simp [YoungDiagram.betaNumber_def]
  have hC : (hookFactorial 2 ⊥ : ℝ) = 1 := by
    rw [hookFactorial_def, Fin.prod_univ_two]; simp [YoungDiagram.betaNumber_def]
  refine ⟨hdeg, fun t ↦ by simp, hbk, hB, hG, ?_⟩
  rw [hG, hC]; norm_num

end Erratum4

section Erratum5

/-- For `g t = (1 + t ^ 2)⁻¹`, at `n = 2` and `μ = ofRowLens [1]`, `collocationCoeff 2 g μ = -2`,
whereas the literal formula `(-1) ^ ((2 * |μ| - n * (n - 1)) / 4) * C_μ` evaluates to `2 ≠ -2`. -/
theorem erratum_5_inv_one_add_sq_coeff_sign :
    let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    μ ∈ evenPartitions 2 ∧ μ.colLen 0 ≤ 2 ∧ μ.card = 1 ∧
    collocationCoeff 2 g μ = -2 ∧
    (-1 : ℝ) ^ ((2 * μ.card - 2 * (2 - 1)) / 4) * (hookFactorial 2 μ : ℝ) = 2 ∧
    collocationCoeff 2 g μ ≠
      (-1 : ℝ) ^ ((2 * μ.card - 2 * (2 - 1)) / 4) * (hookFactorial 2 μ : ℝ) := by
  obtain ⟨hcol0, hrow0, hrow1, hcard⟩ := ofRowLens_one_specs
  have heven : YoungDiagram.ofRowLens [1] (by decide) ∈ evenPartitions 2 := by
    rw [mem_evenPartitions_iff]
    intro l
    fin_cases l <;> simp [YoungDiagram.betaNumber_def, hrow0, hrow1]
  have hderiv0 : iteratedDeriv 0 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 = 1 := by simp
  have hderiv2 : iteratedDeriv 2 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 0 = -2 := by
    simpa using iteratedDeriv_zero_of_hasFPowerSeriesOnBall inv_one_add_sq_hasFPowerSeries 2
  have hG : collocationCoeff 2 (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (YoungDiagram.ofRowLens [1] (by decide)) = -2 := by
    rw [collocationCoeff_def, Fin.prod_univ_two]
    simp [YoungDiagram.betaNumber_def, hrow0, hrow1, hderiv2, hderiv0]
  have hC : (hookFactorial 2 (YoungDiagram.ofRowLens [1] (by decide)) : ℝ) = 2 := by
    rw [hookFactorial_def, Fin.prod_univ_two]
    simp [YoungDiagram.betaNumber_def, hrow0, hrow1]
  have hlit : (-1 : ℝ) ^ ((2 * (YoungDiagram.ofRowLens [1] (by decide)).card - 2 * (2 - 1)) / 4) *
      (hookFactorial 2 (YoungDiagram.ofRowLens [1] (by decide)) : ℝ) = 2 := by
    rw [hcard, hC]; norm_num
  refine ⟨heven, hcol0.le.trans (by norm_num), hcard, hG, hlit, ?_⟩
  rw [hG, hlit]; norm_num

/-- At `n = 2`, `a = ![1 / 2, 0]`, `x = ![1 / 2, 0]`, substituting the literal `G_λ` formula with
exponent `(2 * |λ| - n * (n - 1)) / 4` into Equation (1) gives `4 / 17`, whereas the actual
collocation ratio equals `-(4 / 17) ≠ 4 / 17`. -/
theorem erratum_5_inv_one_add_sq_sum_sign :
    let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    let a : Fin 2 → ℝ := ![1 / 2, 0]
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    Function.Injective a ∧ Function.Injective x ∧
    HasSum
      (fun μ : evenPartitions 2 ↦
        (-1 : ℝ) ^ (((2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1)) / 4)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 2 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 2 ℝ μ.1))
      (4 / 17) ∧
    (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) = -(4 / 17) ∧
    ¬ HasSum
      (fun μ : evenPartitions 2 ↦
        (-1 : ℝ) ^ (((2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1)) / 4)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 2 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 2 ℝ μ.1))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  let g : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  let a : Fin 2 → ℝ := ![1 / 2, 0]
  let x : Fin 2 → ℝ := ![1 / 2, 0]
  have hinj : Function.Injective a := fin2_injective (by norm_num [a])
  have hax : ∀ i j : Fin 2, a j * x i ∈ Metric.eball (0 : ℝ) 1 := fun i j ↦
    mem_eball_one_of_abs_lt (by fin_cases i <;> fin_cases j <;> norm_num [a, x])
  have htrue := cauchyTypeIdentity_of_even inv_one_add_sq_hasFPowerSeries (fun t ↦ by simp)
    hinj hinj hax
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hrhs : (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) =
      -(4 / 17) := by
    rw [Matrix.det_fin_two, vandermondeDet_eq_prod_sub]
    simp [g, a, x, collocationMatrix_apply, Fin.prod_univ_two, hIoi0, hIoi1]; norm_num
  have hneg : HasSum
      (fun μ : evenPartitions 2 ↦
        (-1 : ℝ) ^ (((2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1)) / 4)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 2 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 2 ℝ μ.1))
      (4 / 17) := by
    rw [hrhs] at htrue
    refine (by simpa using htrue.neg : HasSum (fun μ : evenPartitions 2 ↦
      -((collocationCoeff 2 g μ.1 / (hookFactorial 2 μ.1 : ℝ)) *
        MvPolynomial.eval a (TauCeti.diagramSchurPoly 2 ℝ μ.1) *
        MvPolynomial.eval x (TauCeti.diagramSchurPoly 2 ℝ μ.1))) (4 / 17)).congr_fun
      fun μ ↦ ?_
    by_cases hcol : μ.1.colLen 0 ≤ 2
    · have hcoeff : collocationCoeff 2 g μ.1 / (hookFactorial 2 μ.1 : ℝ) =
          (-1 : ℝ) ^ ((2 * μ.1.card + 2 * (2 - 1)) / 4) := by
        have hm := (mem_evenPartitions_iff).mp μ.2
        have hg_prod : collocationCoeff 2 g μ.1 =
            (∏ l : Fin 2, (-1 : ℝ) ^ (μ.1.betaNumber 2 l / 2)) *
              (hookFactorial 2 μ.1 : ℝ) := by
          rw [collocationCoeff_def, hookFactorial_def, Nat.cast_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall inv_one_add_sq_hasFPowerSeries]
          simp [hm l, mul_comm]
        rw [hg_prod, mul_div_cancel_right₀ _ (hookFactorial_ne_zero 2 μ.1),
          neg_one_pow_evenPartitions hcol μ.2]
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ 2 * (μ.1.card : ℤ) + 2 := by
        simpa using Int.natCast_dvd_natCast.mpr
          (dvd_two_mul_card_add_mul_of_mem_evenPartitions hcol μ.2)
      have hexp_pos : (2 * μ.1.card + 2 * (2 - 1)) / 4 = k.toNat := by omega
      have hexp_neg : (2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1)) / 4 = k - 1 := by
        have hksub : 2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1) = 4 * (k - 1) := by omega
        rw [hksub, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hpow : -((-1 : ℝ) ^ ((2 * μ.1.card + 2 * (2 - 1)) / 4)) =
          (-1 : ℝ) ^ (((2 * (μ.1.card : ℤ) - (2 : ℤ) * ((2 : ℤ) - 1)) / 4)) := by
        rw [hexp_pos, hexp_neg, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
          zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        ring
      rw [hcoeff, ← neg_mul, ← neg_mul, hpow]
    · simp [diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]
  refine ⟨hinj, hinj, hneg, hrhs, fun hbad ↦ ?_⟩
  rw [hrhs] at hbad; have heq := hneg.unique hbad; norm_num at heq

end Erratum5

section Erratum6

/-- For `g = Real.sin`, at `n = 1` and `μ = ofRowLens [1]`, `collocationCoeff 1 Real.sin μ = 1`,
whereas the literal formula `(-1) ^ ((2 * |μ| + 1 * (1 + 1)) / 4)` evaluates to `-1 ≠ 1`. -/
theorem erratum_6_sin_coeff_sign :
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    μ ∈ oddPartitions 1 ∧ μ.colLen 0 ≤ 1 ∧ μ.card = 1 ∧
    collocationCoeff 1 Real.sin μ = 1 ∧
    (-1 : ℝ) ^ ((2 * μ.card + 1 * (1 + 1)) / 4) = -1 ∧
    collocationCoeff 1 Real.sin μ ≠ (-1 : ℝ) ^ ((2 * μ.card + 1 * (1 + 1)) / 4) := by
  obtain ⟨hcol0, hrow0, _, hcard⟩ := ofRowLens_one_specs
  have hodd : YoungDiagram.ofRowLens [1] (by decide) ∈ oddPartitions 1 := by
    rw [mem_oddPartitions_iff]; intro l; fin_cases l; simp [YoungDiagram.betaNumber_def, hrow0]
  have hG : collocationCoeff 1 Real.sin (YoungDiagram.ofRowLens [1] (by decide)) = 1 := by
    rw [collocationCoeff_def, Fin.prod_univ_one]
    simp [YoungDiagram.betaNumber_def, hrow0, iteratedDeriv_one, Real.deriv_sin]
  have hlit : (-1 : ℝ) ^ ((2 * (YoungDiagram.ofRowLens [1] (by decide)).card + 1 * (1 + 1)) / 4) =
      -1 := by rw [hcard]; norm_num
  refine ⟨hodd, hcol0.le, hcard, hG, hlit, ?_⟩
  rw [hG, hlit]; norm_num

/-- At `n = 1`, `a = ![1]`, `x = ![1]`, the literal series for `Real.sin` with exponent
`(2 * |λ| + n * (n + 1)) / 4` converges to `-Real.sin 1`, while the collocation ratio equals
`Real.sin 1 ≠ -Real.sin 1`. -/
theorem erratum_6_sin_sum_sign :
    let a : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![1]
    Function.Injective a ∧ Function.Injective x ∧
    HasSum
      (fun μ : oddPartitions 1 ↦
        ((-1 : ℝ) ^ ((2 * μ.1.card + 1 * (1 + 1)) / 4) / (hookFactorial 1 μ.1 : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ.1))
      (-Real.sin 1) ∧
    (collocationMatrix Real.sin a x).det / (vandermondeDet x * vandermondeDet a) =
      Real.sin 1 ∧
    Real.sin 1 ≠ -Real.sin 1 ∧
    ¬ HasSum
      (fun μ : oddPartitions 1 ↦
        ((-1 : ℝ) ^ ((2 * μ.1.card + 1 * (1 + 1)) / 4) / (hookFactorial 1 μ.1 : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ.1))
      ((collocationMatrix Real.sin a x).det / (vandermondeDet x * vandermondeDet a)) := by
  let a : Fin 1 → ℝ := ![1]
  let x : Fin 1 → ℝ := ![1]
  have htrue := cauchyTypeIdentity_of_odd sin_hasFPowerSeries Real.sin_neg
    (fin_one_injective a) (fin_one_injective x) (fun _ _ ↦ Metric.mem_eball.mpr (edist_lt_top _ _))
  have hrhs : (collocationMatrix Real.sin a x).det / (vandermondeDet x * vandermondeDet a) =
      Real.sin 1 := by
    rw [Matrix.det_fin_one, collocationMatrix_apply, vandermondeDet_fin_one]; simp [a, x]
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hne : Real.sin 1 ≠ -Real.sin 1 := by linarith
  have hneg : HasSum
      (fun μ : oddPartitions 1 ↦
        ((-1 : ℝ) ^ ((2 * μ.1.card + 1 * (1 + 1)) / 4) / (hookFactorial 1 μ.1 : ℝ)) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ.1) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ.1))
      (-Real.sin 1) := by
    rw [hrhs] at htrue
    refine htrue.neg.congr_fun fun μ ↦ ?_
    by_cases hcol : μ.1.colLen 0 ≤ 1
    · have hm0 : Odd (μ.1.betaNumber 1 0) := by simpa using (mem_oddPartitions_iff).mp μ.2 0
      have hsign := neg_one_pow_oddPartitions (R := ℝ) hcol μ.2
      simp only [Nat.cast_one] at hsign
      have hG : collocationCoeff 1 Real.sin μ.1 =
          (-1 : ℝ) ^ ((2 * (μ.1.card : ℤ) + (1 : ℤ) * ((1 : ℤ) - 3)) / 4) := by
        rw [collocationCoeff_def, ← hsign, Fin.prod_univ_one, Fin.prod_univ_one]
        change iteratedDeriv (μ.1.betaNumber 1 0) Real.sin 0 =
          (-1 : ℝ) ^ ((μ.1.betaNumber 1 0 - 1) / 2)
        rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall sin_hasFPowerSeries,
          ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
      obtain ⟨k, hk⟩ := by
        simpa only [Nat.cast_one] using dvd_two_mul_card_add_sub_of_mem_oddPartitions hcol μ.2
      have hexp_true : (2 * (μ.1.card : ℤ) + (1 : ℤ) * ((1 : ℤ) - 3)) / 4 = k := by
        rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hexp_lit : (2 * μ.1.card + 1 * (1 + 1)) / 4 = k.toNat + 1 := by omega
      have hpow : -((-1 : ℝ) ^ ((2 * (μ.1.card : ℤ) + (1 : ℤ) * ((1 : ℤ) - 3)) / 4)) =
          (-1 : ℝ) ^ ((2 * μ.1.card + 1 * (1 + 1)) / 4) := by
        rw [hexp_true, hexp_lit, pow_succ, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]; ring
      rw [hG, ← neg_mul, ← neg_mul, ← neg_div, hpow]
    · simp [diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]
  refine ⟨fin_one_injective a, fin_one_injective x, hneg, hrhs, hne, fun hbad ↦ ?_⟩
  rw [hrhs] at hbad; exact hne (hbad.unique hneg)

end Erratum6

section Erratum7

/-- For `g t = Real.log (1 - t)` at `n = 1` and `μ = ⊥`, `collocationCoeff 1 g ⊥ = 0` whereas
the literal `C_⊥ / P_⊥` formula gives `1 ≠ 0`. -/
theorem erratum_7_log_coeff_bot :
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t)
    (⊥ : YoungDiagram).colLen 0 < 1 ∧ collocationCoeff 1 g ⊥ = 0 ∧
    (hookFactorial 1 ⊥ : ℝ) /
      (∏ l : Fin 1, if (⊥ : YoungDiagram).rowLen l = 0 then (1 : ℝ)
        else ((⊥ : YoungDiagram).rowLen l : ℝ)) = 1 ∧
    (hookFactorial 1 ⊥ : ℝ) /
      (∏ i ∈ Finset.range ((⊥ : YoungDiagram).colLen 0),
        ((⊥ : YoungDiagram).rowLen i : ℝ)) = 1 ∧
    collocationCoeff 1 g ⊥ ≠
      (hookFactorial 1 ⊥ : ℝ) /
        (∏ l : Fin 1, if (⊥ : YoungDiagram).rowLen l = 0 then (1 : ℝ)
          else ((⊥ : YoungDiagram).rowLen l : ℝ)) := by
  have hG : collocationCoeff 1 (fun t : ℝ ↦ Real.log (1 - t)) ⊥ = 0 := by
    rw [collocationCoeff_def, Fin.prod_univ_one]; simp [YoungDiagram.betaNumber_def]
  have hC : (hookFactorial 1 ⊥ : ℝ) = 1 := by
    rw [hookFactorial_def, Fin.prod_univ_one]; simp [YoungDiagram.betaNumber_def]
  have hcol : (⊥ : YoungDiagram).colLen 0 = 0 := by simp
  refine ⟨by simp, hG, by simp [hC], by simp [hC, hcol], by simp [hG, hC]⟩

/-- For `g t = Real.log (1 - t)` at `n = 1` and `μ = ofRowLens [1]`, `collocationCoeff 1 g μ = -1`
whereas the literal `C_μ / P_μ` formula evaluates to `1 ≠ -1`. -/
theorem erratum_7_log_coeff_one :
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t)
    let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
    collocationCoeff 1 g μ = -1 ∧
    (hookFactorial 1 μ : ℝ) /
      (∏ l : Fin 1, if μ.rowLen l = 0 then (1 : ℝ) else (μ.rowLen l : ℝ)) = 1 ∧
    (hookFactorial 1 μ : ℝ) / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) = 1 ∧
    collocationCoeff 1 g μ ≠
      (hookFactorial 1 μ : ℝ) / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) := by
  obtain ⟨hcol0, hrow0, _, _⟩ := ofRowLens_one_specs
  have hG : collocationCoeff 1 (fun t : ℝ ↦ Real.log (1 - t))
      (YoungDiagram.ofRowLens [1] (by decide)) = -1 := by
    rw [collocationCoeff_def, Fin.prod_univ_one]
    simpa [YoungDiagram.betaNumber_def, hrow0] using
      iteratedDeriv_zero_of_hasFPowerSeriesOnBall log_one_sub_hasFPowerSeries 1
  have hC : (hookFactorial 1 (YoungDiagram.ofRowLens [1] (by decide)) : ℝ) = 1 := by
    rw [hookFactorial_def, Fin.prod_univ_one]; simp [YoungDiagram.betaNumber_def, hrow0]
  have hP1 : (∏ l : Fin 1,
      if (YoungDiagram.ofRowLens [1] (by decide)).rowLen l = 0 then (1 : ℝ)
      else ((YoungDiagram.ofRowLens [1] (by decide)).rowLen l : ℝ)) = 1 := by simp [hrow0]
  have hP2 : (∏ i ∈ Finset.range ((YoungDiagram.ofRowLens [1] (by decide)).colLen 0),
      ((YoungDiagram.ofRowLens [1] (by decide)).rowLen i : ℝ)) = 1 := by simp [hcol0, hrow0]
  refine ⟨hG, by rw [hC, hP1, div_one], by rw [hC, hP2, div_one], ?_⟩
  rw [hG, hC, hP2]; norm_num

/-- At `n = 2` and `μ = ofRowLens [2, 1]`, `collocationCoeff 2 (fun t ↦ Real.log (1 - t)) μ = 2`,
whereas `C_μ / P_μ = (3! * 1!) / (2 * 1) = 3 ≠ 2`, showing that `P_λ` differs from the product of
beta-numbers when `n ≥ 2`. -/
theorem erratum_7_log_coeff_two_one :
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t)
    let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
    collocationCoeff 2 g μ = 2 ∧
    (hookFactorial 2 μ : ℝ) / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) = 3 ∧
    collocationCoeff 2 g μ ≠
      (hookFactorial 2 μ : ℝ) / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) := by
  let μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)
  have hcol0 : μ.colLen 0 = 2 := by
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl
  have hrow0 : μ.rowLen 0 = 2 := by
    simpa using YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨0, by decide⟩
  have hrow1 : μ.rowLen 1 = 1 := by
    simpa using YoungDiagram.rowLen_ofRowLens (w := [2, 1]) (hw := by decide) ⟨1, by decide⟩
  have hG : collocationCoeff 2 (fun t : ℝ ↦ Real.log (1 - t)) μ = 2 := by
    rw [collocationCoeff_def, Fin.prod_univ_two]
    have hid3 := iteratedDeriv_zero_of_hasFPowerSeriesOnBall log_one_sub_hasFPowerSeries 3
    have hid1 := iteratedDeriv_zero_of_hasFPowerSeriesOnBall log_one_sub_hasFPowerSeries 1
    simp only [YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one, hrow0, hrow1]
    norm_num at hid3 hid1 ⊢; rw [hid3, hid1]; norm_num
  have hCP : (hookFactorial 2 μ : ℝ) /
      (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) = 3 := by
    rw [hookFactorial_def, Fin.prod_univ_two, hcol0, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one, hrow0, hrow1]; norm_num
  refine ⟨hG, hCP, ?_⟩
  rw [hG, hCP]; norm_num

/-- At `n = 1`, `a = ![1 / 2]`, `x = ![1 / 2]`, the literal series for `Real.log (1 - x)` with
coefficient `1 / P_λ` converges to `1 - Real.log (1 - 1 / 4)`, whereas the collocation ratio equals
`Real.log (1 - 1 / 4) ≠ 1 - Real.log (1 - 1 / 4)`. -/
theorem erratum_7_log_sum :
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t)
    let a : Fin 1 → ℝ := ![1 / 2]
    let x : Fin 1 → ℝ := ![1 / 2]
    Function.Injective a ∧ Function.Injective x ∧
    (∀ i j : Fin 1, a j * x i ∈ Metric.eball (0 : ℝ) 1) ∧
    HasSum
      (fun μ : YoungDiagram ↦
        (1 / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ))) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ))
      (1 - Real.log (1 - 1 / 4)) ∧
    (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) =
      Real.log (1 - 1 / 4) ∧
    1 - Real.log (1 - 1 / 4) ≠ Real.log (1 - 1 / 4) ∧
    ¬ HasSum
      (fun μ : YoungDiagram ↦
        (1 / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ))) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ))
      ((collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a)) := by
  classical
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t)
  let a : Fin 1 → ℝ := ![1 / 2]
  let x : Fin 1 → ℝ := ![1 / 2]
  have hax : ∀ i j : Fin 1, a j * x i ∈ Metric.eball (0 : ℝ) 1 := fun i j ↦
    mem_eball_one_of_abs_lt (by fin_cases i; fin_cases j; norm_num [a, x])
  have htrue := cauchyTypeIdentity_of_hasFPowerSeriesOnBall log_one_sub_hasFPowerSeries
    (fin_one_injective a) (fin_one_injective x) hax
  have hrhs : (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) =
      Real.log (1 - 1 / 4) := by
    rw [Matrix.det_fin_one, collocationMatrix_apply, vandermondeDet_fin_one]; norm_num [g, a, x]
  have hlog_neg : Real.log (1 - 1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hne : 1 - Real.log (1 - 1 / 4 : ℝ) ≠ Real.log (1 - 1 / 4 : ℝ) := by linarith
  have hbot : HasSum (fun μ : YoungDiagram ↦ if μ = (⊥ : YoungDiagram) then (1 : ℝ) else 0) 1 :=
    hasSum_ite_eq (⊥ : YoungDiagram) (1 : ℝ)
  have hsum_lit : HasSum
      (fun μ : YoungDiagram ↦
        (1 / (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ))) *
          MvPolynomial.eval a (TauCeti.diagramSchurPoly 1 ℝ μ) *
          MvPolynomial.eval x (TauCeti.diagramSchurPoly 1 ℝ μ))
      (1 - Real.log (1 - 1 / 4)) := by
    rw [hrhs] at htrue
    refine (hbot.sub htrue).congr_fun fun μ ↦ ?_
    by_cases hμbot : μ = ⊥
    · subst hμbot
      have hG0 : collocationCoeff 1 (fun t : ℝ ↦ Real.log (1 - t)) ⊥ = 0 := by
        rw [collocationCoeff_def, Fin.prod_univ_one]; simp [YoungDiagram.betaNumber_def]
      have hcol0 : (⊥ : YoungDiagram).colLen 0 = 0 := by simp
      simp [TauCeti.diagramSchurPoly_bot, hcol0, hG0]
    · by_cases hcol : μ.colLen 0 ≤ 1
      · have hcol1 : μ.colLen 0 = 1 := by
          have hpos : 0 < μ.colLen 0 := by
            by_contra h0
            exact hμbot (YoungDiagram.eq_of_betaNumber_eq (Nat.eq_zero_of_not_pos h0).le
              (by simp) fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
          omega
        have hrow_pos : 0 < μ.rowLen 0 :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        have hG : collocationCoeff 1 (fun t : ℝ ↦ Real.log (1 - t)) μ /
            (hookFactorial 1 μ : ℝ) = -(μ.rowLen 0 : ℝ)⁻¹ := by
          rw [collocationCoeff_def, hookFactorial_def, Fin.prod_univ_one, Fin.prod_univ_one]
          simp only [Fin.val_zero]
          rw [iteratedDeriv_zero_of_hasFPowerSeriesOnBall log_one_sub_hasFPowerSeries]
          have hβ : μ.betaNumber 1 0 = μ.rowLen 0 := by simp [YoungDiagram.betaNumber_def]
          have hfac : ((μ.rowLen 0)! : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
          rw [hβ, ite_eq_right_iff.mpr (fun h ↦ absurd h hrow_pos.ne'),
            mul_div_cancel_left₀ _ hfac]
        have hP : (∏ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℝ)) = (μ.rowLen 0 : ℝ) := by
          rw [hcol1, Finset.prod_range_one]
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hμbot), zero_sub]
        rw [hG, hP]
        ring
      · simp [hμbot, diagramSchurPoly_eq_zero_of_colLen_gt (Nat.lt_of_not_le hcol)]
  refine ⟨fin_one_injective a, fin_one_injective x, hax, hsum_lit, hrhs, hne, fun hbad ↦ ?_⟩
  rw [hrhs] at hbad; exact hne (hsum_lit.unique hbad)

end Erratum7

section NonVacuity

/-- Joint non-vacuity witness for the standing hypotheses of Theorem 1 at `n = 2`, using
`g t = (1 - t)⁻¹`, `R = 1`, `a = ![1 / 2, -1 / 3]`, and `x = ![1 / 2, 1 / 4]`. -/
theorem nonvacuity_n2 :
    ∃ (g : ℝ → ℝ) (c : ℕ → ℝ) (R : ENNReal) (a x : Fin 2 → ℝ),
      0 < R ∧ HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 R ∧
      Function.Injective a ∧ Function.Injective x ∧
      (∀ i j : Fin 2, a j * x i ∈ Metric.eball (0 : ℝ) R) ∧
      (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) ≠ 0 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  let a : Fin 2 → ℝ := ![1 / 2, -1 / 3]
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have ha : Function.Injective a := fin2_injective (by norm_num [a])
  have hx : Function.Injective x := fin2_injective (by norm_num [x])
  have hax : ∀ i j : Fin 2, a j * x i ∈ Metric.eball (0 : ℝ) 1 := fun i j ↦
    mem_eball_one_of_abs_lt (by fin_cases i <;> fin_cases j <;> norm_num [a, x])
  have hdet : (collocationMatrix g a x).det ≠ 0 := by
    rw [Matrix.det_fin_two]; simp [g, a, x, collocationMatrix_apply]; norm_num
  exact ⟨g, fun _ ↦ 1, 1, a, x, zero_lt_one, inv_one_sub_hasFPowerSeries, ha, hx, hax,
    div_ne_zero hdet (mul_ne_zero ((vandermondeDet_ne_zero_iff x).mpr hx)
      ((vandermondeDet_ne_zero_iff a).mpr ha))⟩

/-- Joint non-vacuity witness for the standing hypotheses of Theorem 1 at `n = 3`, using
`g t = (1 - t)⁻¹`, `R = 1`, `a = ![1 / 2, 1 / 3, 1 / 4]`, and `x = ![1 / 2, 1 / 3, 1 / 4]`. -/
theorem nonvacuity_n3 :
    ∃ (g : ℝ → ℝ) (c : ℕ → ℝ) (R : ENNReal) (a x : Fin 3 → ℝ),
      0 < R ∧ HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ c) 0 R ∧
      Function.Injective a ∧ Function.Injective x ∧
      (∀ i j : Fin 3, a j * x i ∈ Metric.eball (0 : ℝ) R) ∧
      (collocationMatrix g a x).det / (vandermondeDet x * vandermondeDet a) ≠ 0 := by
  let g : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  let a : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
  let x : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
  have ha : Function.Injective a :=
    fin3_injective (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hax : ∀ i j : Fin 3, a j * x i ∈ Metric.eball (0 : ℝ) 1 := fun i j ↦
    mem_eball_one_of_abs_lt (by fin_cases i <;> fin_cases j <;> norm_num [a, x])
  have hdet : (collocationMatrix g a x).det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp [g, a, x, collocationMatrix_apply]; norm_num
  have hva : vandermondeDet a ≠ 0 := (vandermondeDet_ne_zero_iff a).mpr ha
  exact ⟨g, fun _ ↦ 1, 1, a, x, zero_lt_one, inv_one_sub_hasFPowerSeries, ha, ha, hax,
    div_ne_zero hdet (mul_ne_zero hva hva)⟩

end NonVacuity

end Papers.arxiv_2412_19889
