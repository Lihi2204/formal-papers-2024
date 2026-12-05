module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Grandati, Christiane Quesne, "$m$-step
   rational extensions of the trigonometric Darboux-Pöschl-Teller potential based on para-Jacobi
   polynomials", arXiv:2410.05003, https://arxiv.org/abs/2410.05003. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ParaJacobi
public import Papers.arxiv_2410_05003.Basic
public import Papers.arxiv_2410_05003.SpectralTools
public import Papers.arxiv_2410_05003.TwoStep
public import Papers.arxiv_2410_05003.ExplicitExample

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Section V Statement Discrepancies: Two-Step Cofactor Sign and Explicit Potential Offset

Formalizes the repaired identities and explicit regular-regime counterexamples for the two algebraic
statement discrepancies in Section V of `arXiv:2410.05003v2` (*"$m$-step rational extensions of the
trigonometric Darboux–Pöschl–Teller potential based on para-Jacobi polynomials"*, Yves Grandati and
Christiane Quesne, J. Math. Phys. 66 (2025) 102101):

1. **Cofactor sign on `U_{n₁n₂}^{(-N,-M)}` in `Q_k^{(n₁,n₂)}` (Eq. (5.28))**:
   Expanding the `3 × 3` polynomial Wronskian determinant along its third column combines the
   `(3, 2)` cofactor `-U_{n₁n₂}^{(-N,-M)}` with the negative first-derivative factor `-2(k + 1)`
   from `((1 - X)^N (1 + X)^M P_k^{(N,M)})'`, giving `+2(k + 1) U_{n₁n₂}^{(-N,-M)}` (`twoStepPolyQ`)
   rather than the printed sign `-2(k + 1) U_{n₁n₂}^{(-N,-M)}` (`printedTwoStepPolyQ`). At the
   regular confining witness `(N, M, n₁, n₂, λ₁, λ₂, k, z) = (3, 3, 4, 3, -1, 1, 0, 1 / 5)`, the
   printed polynomial differs pointwise from `exampleEOP (-1) 1 0` and has a strictly positive inner
   product against `Q_{-5}^{(4,3)} = p_3^{(-3,-3)}(·; 1)` in `L²((-1, 1), μ_{4,3})` (Eq. (5.34)),
   certified via a piecewise degree-13 integer Bernstein bound on `[-1, 1]`.
2. **Constant offset `-17` vs. `-49 = -9 + E_{-2}(3, 3)` in `V^{(-5,-4)}` (Eq. (5.41))**:
   Combining `V(x; 1, 1) = 3 / (1 - z²) - 9` and `E_{-2}(3, 3) = -40` from Eq. (5.38) produces the
   constant term `-49` in `examplePotential54` rather than the printed constant `-17` in
   `printedExamplePotential54`, shifting the potential by `-32` everywhere on `(0, π / 2)` (at
   `(λ₁, λ₂, x) = (-1, 1, π / 4)`, `examplePotential54` evaluates to `-2398 / 81` while
   `printedExamplePotential54` evaluates to `194 / 81`).

## Main declarations

* `printedTwoStepPolyQ`, `printedTwoStepPolyQ_def`, `twoStepPolyQ_nat_sub_printedTwoStepPolyQ`:
  printed Eq. (5.28) polynomial with `-2(k + 1) U` and its exact difference from `twoStepPolyQ`.
* `erratum4_cofactor_sign_repaired`, `exampleEOP_eq_twoStepPolyQ`:
  repaired `3 × 3` polynomial Wronskian identity with `+2(k + 1) U`, exact Wronskian residual of
  `printedTwoStepPolyQ`, and agreement of `exampleEOP` with `twoStepPolyQ 3 3 4 3`.
* `erratum4_cofactor_sign_counterexample`:
  pointwise discrepancy at `z = 1 / 5` and failure of `L²((-1, 1), μ_{4,3})` orthogonality (Eq.
  (5.34)) for `printedTwoStepPolyQ 3 3 4 3 (-1) 1 0` against `p_3^{(-3,-3)}(·; 1)`.
* `printedExamplePotential54`, `printedExamplePotential54_def`:
  printed Eq. (5.41) rational potential with constant offset `-17`.
* `erratum5_potential_offset_repaired`, `erratum5_potential_offset_counterexample`:
  repaired Eq. (5.41) identity with constant offset `-49` (`-32` shift relative to `-17`) and
  pointwise evaluation `-2398 / 81 ≠ 194 / 81` at `(λ₁, λ₂, x) = (-1, 1, π / 4)`.

## Source correspondence

* `arXiv:2410.05003v2` (J. Math. Phys. 66 (2025) 102101), Section V:
  - Eq. (5.28) & Eq. (5.34): `printedTwoStepPolyQ`,
    `erratum4_cofactor_sign_repaired`, `exampleEOP_eq_twoStepPolyQ`,
    `erratum4_cofactor_sign_counterexample`.
  - Eq. (5.38) & Eq. (5.41):
    `printedExamplePotential54`, `erratum5_potential_offset_repaired`,
    `erratum5_potential_offset_counterexample`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2410_05003

/-! ### 1. Discrepancy 4: Cofactor Sign `-2(k + 1) U` vs. `+2(k + 1) U` in `Q_k^{(n₁,n₂)}` -/

/-- Printed Eq. (5.28) polynomial for `Q_k^{(n₁,n₂)}(X; N, M; λ₁, λ₂)` (`k : ℕ`), carrying the
printed sign `-2(k + 1)` on `twoStepPolyU N M n₁ n₂ lam₁ lam₂` rather than `+2(k + 1)`. -/
def printedTwoStepPolyQ (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) : ℝ[X] :=
  4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) * twoStepPolyT N M n₁ n₂ lam₁ lam₂ *
      Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2) -
    2 * C ((k : ℝ) + 1) * twoStepPolyU N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) *
      Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) +
    twoStepPolyV N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) ^ 2 *
      Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k

/-- Definitional formula for `printedTwoStepPolyQ`. -/
theorem printedTwoStepPolyQ_def (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) :
    printedTwoStepPolyQ N M n₁ n₂ lam₁ lam₂ k =
      4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) * twoStepPolyT N M n₁ n₂ lam₁ lam₂ *
          Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2) -
        2 * C ((k : ℝ) + 1) * twoStepPolyU N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) *
          Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) +
        twoStepPolyV N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) ^ 2 *
          Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k := by
  rfl

/-- Algebraic difference between the repaired two-step exceptional polynomial `twoStepPolyQ` at
`(k : ℤ)` and the printed Eq. (5.28) expression `printedTwoStepPolyQ`. -/
theorem twoStepPolyQ_nat_sub_printedTwoStepPolyQ (N M n₁ n₂ : ℕ) (lam₁ lam₂ : ℝ) (k : ℕ) :
    twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ) - printedTwoStepPolyQ N M n₁ n₂ lam₁ lam₂ k =
      4 * C ((k : ℝ) + 1) * twoStepPolyU N M n₁ n₂ lam₁ lam₂ * (1 - X ^ 2) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) := by
  rw [twoStepPolyQ_nat, printedTwoStepPolyQ_def]
  ring

private lemma second_deriv_paraJacobi (N M n : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hnN : N ≤ n) (hnM : M ≤ n) (lam : ℝ) :
    (Polynomial.paraJacobiPoly ℝ N M n lam).derivative.derivative =
      C ((n : ℝ) * ((n : ℝ) - 1)) *
        Polynomial.paraJacobiPoly ℝ (N - 2) (M - 2) (n - 2)
          ((Polynomial.paraJacobiShiftCoeff ℝ (N - 1) (M - 1) (n - 1) *
            Polynomial.paraJacobiShiftCoeff ℝ N M n) * lam) := by
  rw [Polynomial.derivative_paraJacobiPoly ℝ N M n (by omega) (by omega) hnN hnM lam,
    derivative_C_mul,
    Polynomial.derivative_paraJacobiPoly ℝ (N - 1) (M - 1) (n - 1) (by omega) (by omega)
      (by omega) (by omega),
    ← mul_assoc, ← map_mul, show N - 1 - 1 = N - 2 by omega, show M - 1 - 1 = M - 2 by omega,
    show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_assoc]

/-- Repaired Eq. (5.28) Wronskian identity: for `3 ≤ N`, `3 ≤ M`, `N ≤ n₁`, `M ≤ n₁`, `N ≤ n₂`,
and `M ≤ n₂`, the `3 × 3` polynomial Wronskian of `p_{n₁}^{(-N,-M)}`, `p_{n₂}^{(-N,-M)}`, and
`(1 - X)^N (1 + X)^M P_k^{(N,M)}` equals `(1 - X)^{N - 2} (1 + X)^{M - 2} twoStepPolyQ ... k`
(carrying `+2(k + 1) U`), and differs from `(1 - X)^{N - 2} (1 + X)^{M - 2} printedTwoStepPolyQ`
by `4(k + 1) (1 - X)^{N - 1} (1 + X)^{M - 1} twoStepPolyU ... P_{k+1}^{(N - 1, M - 1)}`. -/
theorem erratum4_cofactor_sign_repaired (N M n₁ n₂ : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hn1N : N ≤ n₁) (hn1M : M ≤ n₁) (hn2N : N ≤ n₂) (hn2M : M ≤ n₂)
    (lam₁ lam₂ : ℝ) (k : ℕ) :
    polyWronskian
        ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
          Polynomial.paraJacobiPoly ℝ N M n₂ lam₂,
          (1 - X) ^ N * (1 + X) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k] =
      (1 - X) ^ (N - 2) * (1 + X) ^ (M - 2) *
        twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ) ∧
    polyWronskian
        ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
          Polynomial.paraJacobiPoly ℝ N M n₂ lam₂,
          (1 - X) ^ N * (1 + X) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k] -
      (1 - X) ^ (N - 2) * (1 + X) ^ (M - 2) *
        printedTwoStepPolyQ N M n₁ n₂ lam₁ lam₂ k =
      4 * C ((k : ℝ) + 1) * (1 - X) ^ (N - 1) * (1 + X) ^ (M - 1) *
        twoStepPolyU N M n₁ n₂ lam₁ lam₂ *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1) := by
  let R : ℝ[X] := (1 - X) ^ N * (1 + X) ^ M * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k
  have hT : twoStepPolyT N M n₁ n₂ lam₁ lam₂ =
      Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ *
        (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative -
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative *
        Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := by
    rw [twoStepPolyT_def,
      Polynomial.derivative_paraJacobiPoly ℝ N M n₁ (by omega) (by omega) hn1N hn1M lam₁,
      Polynomial.derivative_paraJacobiPoly ℝ N M n₂ (by omega) (by omega) hn2N hn2M lam₂]
    ring
  have hU : twoStepPolyU N M n₁ n₂ lam₁ lam₂ =
      Polynomial.paraJacobiPoly ℝ N M n₁ lam₁ *
        (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative.derivative -
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative.derivative *
        Polynomial.paraJacobiPoly ℝ N M n₂ lam₂ := by
    rw [twoStepPolyU_def, second_deriv_paraJacobi N M n₁ hN hM hn1N hn1M lam₁,
      second_deriv_paraJacobi N M n₂ hN hM hn2N hn2M lam₂]
    ring
  have hV : twoStepPolyV N M n₁ n₂ lam₁ lam₂ =
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative *
        (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative.derivative -
      (Polynomial.paraJacobiPoly ℝ N M n₁ lam₁).derivative.derivative *
        (Polynomial.paraJacobiPoly ℝ N M n₂ lam₂).derivative := by
    rw [twoStepPolyV_def, second_deriv_paraJacobi N M n₁ hN hM hn1N hn1M lam₁,
      second_deriv_paraJacobi N M n₂ hN hM hn2N hn2M lam₂,
      Polynomial.derivative_paraJacobiPoly ℝ N M n₁ (by omega) (by omega) hn1N hn1M lam₁,
      Polynomial.derivative_paraJacobiPoly ℝ N M n₂ (by omega) (by omega) hn2N hn2M lam₂]
    simp only [map_mul]
    ring
  have hdet : polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂, R] =
      twoStepPolyT N M n₁ n₂ lam₁ lam₂ * R.derivative.derivative -
        twoStepPolyU N M n₁ n₂ lam₁ lam₂ * R.derivative +
        twoStepPolyV N M n₁ n₂ lam₁ lam₂ * R := by
    rw [polyWronskian_def, polyWronskianMatrix_def, Matrix.det_fin_three, hT, hU, hV]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
      Function.iterate_succ_apply', id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply]
    ring
  have hR0 : R = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      ((1 - X ^ 2 : ℝ[X]) ^ 2 * Polynomial.jacobiPoly ℝ (N : ℝ) (M : ℝ) k) := by
    change (1 - X : ℝ[X]) ^ N * (1 + X : ℝ[X]) ^ M * _ = _
    rw [show (1 - X : ℝ[X]) ^ N = (1 - X : ℝ[X]) ^ (N - 2) * (1 - X) ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ N)],
      show (1 + X : ℝ[X]) ^ M = (1 + X : ℝ[X]) ^ (M - 2) * (1 + X) ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ M)]]
    ring
  have hR1 : R.derivative = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      (-(2 * C ((k : ℝ) + 1)) * (1 - X ^ 2 : ℝ[X]) *
        Polynomial.jacobiPoly ℝ ((N - 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) (k + 1)) := by
    have hd := jacobiPoly_mul_pow_iteratedDeriv 1 N M k (by omega) (by omega)
    rw [Function.iterate_one, Polynomial.paraJacobiFalling_def, Nat.descFactorial_one] at hd
    change R.derivative = _
    rw [hd, show C ((-2 : ℝ) ^ 1 * ↑(k + 1)) = -2 * (C (k : ℝ) + 1) by
        rw [Nat.cast_add, Nat.cast_one]
        simp only [map_mul, map_pow, map_neg, map_add, map_one, map_ofNat]; ring,
      show N - 1 = (N - 2) + 1 by omega, pow_succ, show M - 1 = (M - 2) + 1 by omega, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hR2 : R.derivative.derivative = (1 - X : ℝ[X]) ^ (N - 2) * (1 + X : ℝ[X]) ^ (M - 2) *
      (4 * C ((k : ℝ) + 1) * C ((k : ℝ) + 2) *
        Polynomial.jacobiPoly ℝ ((N - 2 : ℕ) : ℝ) ((M - 2 : ℕ) : ℝ) (k + 2)) := by
    have hd := jacobiPoly_mul_pow_iteratedDeriv 2 N M k (by omega) (by omega)
    change R.derivative.derivative = _
    rw [show (derivative^[2] R) = R.derivative.derivative from rfl] at hd
    rw [hd, Polynomial.paraJacobiFalling_def, Nat.descFactorial_succ, Nat.descFactorial_one,
      show k + 2 - 1 = k + 1 by omega,
      show C ((-2 : ℝ) ^ 2 * ↑((k + 1) * (k + 2))) = 4 * (C (k : ℝ) + 1) * (C (k : ℝ) + 2) by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        simp only [map_mul, map_pow, map_neg, map_add, map_one, map_ofNat]; ring]
    simp only [map_add, map_one, map_ofNat]
    ring
  have hw : polyWronskian ![Polynomial.paraJacobiPoly ℝ N M n₁ lam₁,
      Polynomial.paraJacobiPoly ℝ N M n₂ lam₂, R] =
      (1 - X) ^ (N - 2) * (1 + X) ^ (M - 2) * twoStepPolyQ N M n₁ n₂ lam₁ lam₂ (k : ℤ) :=
    hdet.trans (by rw [hR2, hR1, hR0, twoStepPolyQ_nat]; ring)
  refine ⟨hw, ?_⟩
  rw [hw, ← mul_sub, twoStepPolyQ_nat_sub_printedTwoStepPolyQ,
    show (1 - X : ℝ[X]) ^ (N - 1) = (1 - X : ℝ[X]) ^ (N - 2) * (1 - X) by
      rw [← pow_succ, show N - 2 + 1 = N - 1 by omega],
    show (1 + X : ℝ[X]) ^ (M - 1) = (1 + X : ℝ[X]) ^ (M - 2) * (1 + X) by
      rw [← pow_succ, show M - 2 + 1 = M - 1 by omega]]
  ring

/-- Exact agreement between `exampleEOP` in Section V.C and the general two-step exceptional
para-Jacobi polynomial `twoStepPolyQ 3 3 4 3` for all `lam₁ lam₂ : ℝ` and `k : ℕ`. -/
theorem exampleEOP_eq_twoStepPolyQ (lam₁ lam₂ : ℝ) (k : ℕ) :
    exampleEOP lam₁ lam₂ k = twoStepPolyQ 3 3 4 3 lam₁ lam₂ (k : ℤ) := by
  have h1mX : (1 - X : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  have h1pX : (1 + X : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  have hw1 := polyWronskian_seed_jacobi_eq lam₁ lam₂ k
  have hw2 := (erratum4_cofactor_sign_repaired 3 3 4 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) lam₁ lam₂ k).1
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hw2
  exact mul_left_cancel₀ (mul_ne_zero h1mX h1pX) (hw1.symm.trans hw2)

/-! ### 2. Integer-Coefficient Bernstein Certificate and Counterexample for Eq. (5.28) -/

private def evalRZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: rest, x => (c : ℝ) + x * evalRZ rest x

private def evalUVZ : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: rest, u, v => (c : ℝ) * u ^ rest.length + v * evalUVZ rest u v

private lemma evalUVZ_nonneg {cs : List ℤ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcs : cs.all (fun c ↦ decide (0 ≤ c)) = true) : 0 ≤ evalUVZ cs u v := by
  induction cs with
  | nil => simp [evalUVZ]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hcs
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcs.1
    rw [evalUVZ]
    exact add_nonneg (mul_nonneg hc (pow_nonneg hu _)) (mul_nonneg hv (ih hcs.2))

private lemma evalUVZ_map_mul (α : ℤ) (cs : List ℤ) (u v : ℝ) :
    evalUVZ (cs.map (α * ·)) u v = (α : ℝ) * evalUVZ cs u v := by
  induction cs with
  | nil => simp [evalUVZ]
  | cons c rest ih =>
    simp only [List.map_cons, evalUVZ, List.length_map, Int.cast_mul, ih]
    ring

private lemma evalUVZ_append_zero (cs : List ℤ) (u v : ℝ) :
    evalUVZ (cs ++ [0]) u v = u * evalUVZ cs u v := by
  induction cs with
  | nil => simp [evalUVZ]
  | cons c rest ih =>
    simp only [List.cons_append, evalUVZ, List.length_append, List.length_singleton, ih, pow_succ]
    ring

private def zipAddZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddZ xs ys

private lemma zipAddZ_length : ∀ xs ys : List ℤ,
    xs.length = ys.length → (zipAddZ xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [zipAddZ, zipAddZ_length xs ys h]

private lemma evalUVZ_zipAddZ : ∀ xs ys : List ℤ, xs.length = ys.length →
    ∀ u v : ℝ, evalUVZ (zipAddZ xs ys) u v = evalUVZ xs u v + evalUVZ ys u v
  | [], [], _, _, _ => by simp [zipAddZ, evalUVZ]
  | x :: xs, y :: ys, h, u, v => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [zipAddZ, evalUVZ, zipAddZ_length xs ys h, evalUVZ_zipAddZ xs ys h u v,
      Int.cast_add, ← h]
    ring

private lemma evalRZ_zipAddZ : ∀ xs ys : List ℤ, ∀ z : ℝ,
    evalRZ (zipAddZ xs ys) z = evalRZ xs z + evalRZ ys z
  | [], ys, z => by simp [zipAddZ, evalRZ]
  | x :: xs, [], z => by simp [zipAddZ, evalRZ]
  | x :: xs, y :: ys, z => by
    simp only [zipAddZ, evalRZ, Int.cast_add, evalRZ_zipAddZ xs ys z]
    ring

private lemma evalRZ_map_mul (a : ℤ) (xs : List ℤ) (z : ℝ) :
    evalRZ (xs.map (a * ·)) z = (a : ℝ) * evalRZ xs z := by
  induction xs with
  | nil => simp [evalRZ]
  | cons x xs ih =>
    simp only [List.map_cons, evalRZ, Int.cast_mul, ih]
    ring

private def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: xs, ys => zipAddZ (ys.map (a * ·)) (0 :: polyMulZ xs ys)

private lemma evalRZ_polyMulZ : ∀ xs ys : List ℤ, ∀ z : ℝ,
    evalRZ (polyMulZ xs ys) z = evalRZ xs z * evalRZ ys z
  | [], _, _ => by simp [polyMulZ, evalRZ]
  | a :: xs, ys, z => by
    rw [polyMulZ, evalRZ_zipAddZ, evalRZ_map_mul]
    simp only [evalRZ, Int.cast_zero, zero_add, evalRZ_polyMulZ xs ys z]
    ring

private def mulLinUVZ (α β : ℤ) (cs : List ℤ) : List ℤ :=
  zipAddZ (cs.map (α * ·) ++ [0]) (0 :: cs.map (β * ·))

private lemma mulLinUVZ_length (α β : ℤ) (cs : List ℤ) :
    (mulLinUVZ α β cs).length = cs.length + 1 := by
  rw [mulLinUVZ, zipAddZ_length] <;> simp

private lemma evalUVZ_mulLinUVZ (α β : ℤ) (cs : List ℤ) (u v : ℝ) :
    evalUVZ (mulLinUVZ α β cs) u v = ((α : ℝ) * u + (β : ℝ) * v) * evalUVZ cs u v := by
  rw [mulLinUVZ, evalUVZ_zipAddZ _ _ (by simp), evalUVZ_append_zero, evalUVZ_map_mul]
  simp only [evalUVZ, Int.cast_zero, zero_mul, zero_add, evalUVZ_map_mul]
  ring

private def iterMulLinUVZ : ℕ → ℤ → ℤ → List ℤ → List ℤ
  | 0, _, _, acc => acc
  | k + 1, α, β, acc => mulLinUVZ α β (iterMulLinUVZ k α β acc)

private lemma iterMulLinUVZ_length (k : ℕ) (α β : ℤ) (acc : List ℤ) :
    (iterMulLinUVZ k α β acc).length = acc.length + k := by
  induction k with
  | zero => simp [iterMulLinUVZ]
  | succ k ih => simp [iterMulLinUVZ, mulLinUVZ_length, ih, Nat.add_assoc]

private lemma evalUVZ_iterMulLinUVZ (k : ℕ) (α β : ℤ) (acc : List ℤ) (u v : ℝ) :
    evalUVZ (iterMulLinUVZ k α β acc) u v =
      ((α : ℝ) * u + (β : ℝ) * v) ^ k * evalUVZ acc u v := by
  induction k with
  | zero => simp [iterMulLinUVZ]
  | succ k ih =>
    simp only [iterMulLinUVZ, evalUVZ_mulLinUVZ, ih, pow_succ']
    ring

private def bernsteinMonomialZ (d i : ℕ) (q aNum bNum : ℤ) : List ℤ :=
  iterMulLinUVZ (d - i) q q (iterMulLinUVZ i aNum bNum [1])

private lemma bernsteinMonomialZ_length (d i : ℕ) (hi : i ≤ d) (q aNum bNum : ℤ) :
    (bernsteinMonomialZ d i q aNum bNum).length = d + 1 := by
  simp only [bernsteinMonomialZ, iterMulLinUVZ_length, List.length_singleton]
  omega

private lemma evalUVZ_bernsteinMonomialZ (d i : ℕ) (hi : i ≤ d) (q aNum bNum : ℤ) (z : ℝ) :
    evalUVZ (bernsteinMonomialZ d i q aNum bNum)
        ((bNum : ℝ) - (q : ℝ) * z) ((q : ℝ) * z - (aNum : ℝ)) =
      ((q : ℝ) * ((bNum : ℝ) - (aNum : ℝ))) ^ d * z ^ i := by
  simp only [bernsteinMonomialZ, evalUVZ_iterMulLinUVZ, evalUVZ, List.length_nil, pow_zero,
    Int.cast_one, mul_zero, add_zero, mul_one]
  have h1 : (q : ℝ) * ((bNum : ℝ) - (q : ℝ) * z) + (q : ℝ) * ((q : ℝ) * z - (aNum : ℝ)) =
      (q : ℝ) * ((bNum : ℝ) - (aNum : ℝ)) := by ring
  have h2 : (aNum : ℝ) * ((bNum : ℝ) - (q : ℝ) * z) + (bNum : ℝ) * ((q : ℝ) * z - (aNum : ℝ)) =
      ((q : ℝ) * ((bNum : ℝ) - (aNum : ℝ))) * z := by ring
  rw [h1, h2, mul_pow ((q : ℝ) * ((bNum : ℝ) - (aNum : ℝ))) z i, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hi]

private def bernsteinPolyAuxZ (d : ℕ) (q aNum bNum : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => List.replicate (d + 1) 0
  | i, c :: rest =>
    zipAddZ ((bernsteinMonomialZ d i q aNum bNum).map (c * ·))
      (bernsteinPolyAuxZ d q aNum bNum (i + 1) rest)

private lemma bernsteinPolyAuxZ_length (d : ℕ) (q aNum bNum : ℤ) :
    ∀ (i : ℕ) (p : List ℤ), i + p.length ≤ d + 1 →
      (bernsteinPolyAuxZ d q aNum bNum i p).length = d + 1
  | _, [], _ => by simp [bernsteinPolyAuxZ]
  | i, _ :: rest, h => by
    simp only [List.length_cons] at h
    rw [bernsteinPolyAuxZ, zipAddZ_length]
    · simp [bernsteinMonomialZ_length d i (by omega) q aNum bNum]
    · rw [List.length_map, bernsteinMonomialZ_length d i (by omega) q aNum bNum,
        bernsteinPolyAuxZ_length d q aNum bNum (i + 1) rest (by omega)]

private lemma evalUVZ_bernsteinPolyAuxZ (d : ℕ) (q aNum bNum : ℤ) :
    ∀ (i : ℕ) (p : List ℤ), i + p.length ≤ d + 1 → ∀ z : ℝ,
      evalUVZ (bernsteinPolyAuxZ d q aNum bNum i p)
          ((bNum : ℝ) - (q : ℝ) * z) ((q : ℝ) * z - (aNum : ℝ)) =
        ((q : ℝ) * ((bNum : ℝ) - (aNum : ℝ))) ^ d * (z ^ i * evalRZ p z)
  | i, [], _, z => by
    have hz : ∀ n : ℕ, evalUVZ (List.replicate n 0)
        ((bNum : ℝ) - (q : ℝ) * z) ((q : ℝ) * z - (aNum : ℝ)) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, evalUVZ, ih]
    simp [bernsteinPolyAuxZ, evalRZ, hz]
  | i, c :: rest, h, z => by
    simp only [List.length_cons] at h
    rw [bernsteinPolyAuxZ, evalUVZ_zipAddZ _ _ (by
        rw [List.length_map, bernsteinMonomialZ_length d i (by omega) q aNum bNum,
          bernsteinPolyAuxZ_length d q aNum bNum (i + 1) rest (by omega)]),
      evalUVZ_map_mul, evalUVZ_bernsteinMonomialZ d i (by omega) q aNum bNum z,
      evalUVZ_bernsteinPolyAuxZ d q aNum bNum (i + 1) rest (by omega) z]
    simp only [evalRZ, pow_succ]
    ring

private lemma evalRZ_nonneg_of_bernsteinZ (d : ℕ) (p : List ℤ) (a4 b4 : ℤ)
    (hlen : p.length ≤ d + 1) (hab : a4 < b4)
    (hpos : (bernsteinPolyAuxZ d 4 a4 b4 0 p).all (fun c ↦ decide (0 ≤ c)) = true)
    {z : ℝ} (hza : (a4 : ℝ) / 4 ≤ z) (hzb : z ≤ (b4 : ℝ) / 4) : 0 ≤ evalRZ p z := by
  have hba : (0 : ℝ) < ((4 : ℤ) : ℝ) * ((b4 : ℝ) - (a4 : ℝ)) := by
    have : (a4 : ℝ) < (b4 : ℝ) := by exact_mod_cast hab
    norm_num
    linarith
  have hev := evalUVZ_bernsteinPolyAuxZ d 4 a4 b4 0 p (by omega) z
  simp only [pow_zero, one_mul] at hev
  have hu : 0 ≤ (b4 : ℝ) - ((4 : ℤ) : ℝ) * z := by norm_num; linarith
  have hv : 0 ≤ ((4 : ℤ) : ℝ) * z - (a4 : ℝ) := by norm_num; linarith
  have huv := evalUVZ_nonneg hu hv hpos
  rw [hev] at huv
  exact nonneg_of_mul_nonneg_right huv (pow_pos hba d)

private def errata4NumZ : List ℤ :=
  [0, 8, 0, -624, 192, 3256, 768, -3616, -1920, -8, 768, 912, 192, 72]

private def errata4Om2Z : List ℤ :=
  [729, 324, -1422, -108, 3207, 648, -2180, 72, 1911, 564, 306, 36, 9]

private def errata4Segs : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-4, -3, -128, -114),
   (-3, -2,  135,  220),
   (-2, -1,  -16,  -84),
   (-1,  0,   -3,  -22),
   ( 0,  1,   -1,  -12),
   ( 1,  2,  -31,   68),
   ( 2,  3,  -84,  194),
   ( 3,  4,  240, -250)]

private def checkErrata4Segs : List (ℤ × ℤ × ℤ × ℤ) → ℤ → Bool
  | [], cur4 => decide (cur4 = 4)
  | (a4, b4, c0, c1) :: rest, cur4 =>
    let diff := zipAddZ (errata4NumZ.map (576 * ·)) (polyMulZ [-c0, -c1] errata4Om2Z)
    decide (a4 = cur4) && decide (a4 < b4) && decide (diff.length ≤ 14) &&
      (bernsteinPolyAuxZ 13 4 a4 b4 0 diff).all (fun c ↦ decide (0 ≤ c)) &&
      checkErrata4Segs rest b4

private def errata4LowerSumZ : List (ℤ × ℤ × ℤ × ℤ) → ℤ
  | [] => 0
  | (a4, b4, c0, c1) :: rest =>
    8 * c0 * (b4 - a4) + c1 * (b4 ^ 2 - a4 ^ 2) + errata4LowerSumZ rest

private lemma errata4Segs_ok : checkErrata4Segs errata4Segs (-4) = true := by
  decide

private lemma errata4LowerSumZ_pos : (0 : ℤ) < errata4LowerSumZ errata4Segs := by
  decide

private lemma intervalIntegral_ratio_ge_of_check
    (hOm2 : ∀ z ∈ Icc (-1 : ℝ) 1, 0 < evalRZ errata4Om2Z z)
    (hint : IntervalIntegrable
      (fun z ↦ 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z) volume (-1) 1) :
    ∀ (segs : List (ℤ × ℤ × ℤ × ℤ)) (cur4 : ℤ), (-4 : ℤ) ≤ cur4 →
      checkErrata4Segs segs cur4 = true →
      (errata4LowerSumZ segs : ℝ) / 2048 ≤
        ∫ z in ((cur4 : ℝ) / 4)..1, 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z := by
  intro segs
  induction segs with
  | nil =>
    intro cur4 _ hok
    simp only [checkErrata4Segs, decide_eq_true_eq] at hok
    subst hok
    norm_num [errata4LowerSumZ]
  | cons seg rest ih =>
    rcases seg with ⟨a4, b4, c0, c1⟩
    intro cur4 hcur hok
    simp only [checkErrata4Segs, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨rfl, hab⟩, hlen⟩, hbern⟩, hrest⟩
    have hrest_le := ih b4 (le_trans hcur hab.le) hrest
    have hb4_le : b4 ≤ 4 := by
      have hbd : ∀ (s : List (ℤ × ℤ × ℤ × ℤ)) (c : ℤ), checkErrata4Segs s c = true → c ≤ 4 := by
        intro s
        induction s with
        | nil =>
          intro c h
          simp only [checkErrata4Segs, decide_eq_true_eq] at h
          exact h.le
        | cons x xs ihx =>
          rcases x with ⟨u, v, _, _⟩
          intro c h
          simp only [checkErrata4Segs, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨⟨⟨⟨rfl, huv⟩, _⟩, _⟩, hxs⟩
          exact le_trans huv.le (ihx v hxs)
      exact hbd rest b4 hrest
    have ha_ge : (-1 : ℝ) ≤ (a4 : ℝ) / 4 := by
      have : (-4 : ℝ) ≤ (a4 : ℝ) := by exact_mod_cast hcur
      linarith
    have hb_le : (b4 : ℝ) / 4 ≤ 1 := by
      have : (b4 : ℝ) ≤ 4 := by exact_mod_cast hb4_le
      linarith
    have hab_r : (a4 : ℝ) / 4 ≤ (b4 : ℝ) / 4 := by
      have : (a4 : ℝ) < (b4 : ℝ) := by exact_mod_cast hab
      linarith
    have hsub_ab : uIcc ((a4 : ℝ) / 4) ((b4 : ℝ) / 4) ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le hab_r, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ha_ge hb_le
    have hsub_b1 : uIcc ((b4 : ℝ) / 4) 1 ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le hb_le, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (le_trans ha_ge hab_r) le_rfl
    have hint_ab := hint.mono_set hsub_ab
    have hint_b1 := hint.mono_set hsub_b1
    have hsplit : ∫ z in ((a4 : ℝ) / 4)..1, 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z =
        (∫ z in ((a4 : ℝ) / 4)..((b4 : ℝ) / 4),
          9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z) +
        (∫ z in ((b4 : ℝ) / 4)..1,
          9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_ab hint_b1).symm
    have hlin_int : IntervalIntegrable (fun z : ℝ ↦ ((c0 : ℝ) + (c1 : ℝ) * z) / 64)
        volume ((a4 : ℝ) / 4) ((b4 : ℝ) / 4) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).div_const 64).intervalIntegrable
        _ _
    have hmono : ∫ z in ((a4 : ℝ) / 4)..((b4 : ℝ) / 4), ((c0 : ℝ) + (c1 : ℝ) * z) / 64 ≤
        ∫ z in ((a4 : ℝ) / 4)..((b4 : ℝ) / 4),
          9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z := by
      refine intervalIntegral.integral_mono_on hab_r hlin_int hint_ab fun z hz ↦ ?_
      have hz_icc : z ∈ Icc (-1 : ℝ) 1 := ⟨le_trans ha_ge hz.1, le_trans hz.2 hb_le⟩
      have hOm2_pos := hOm2 z hz_icc
      have hdiff_nn := evalRZ_nonneg_of_bernsteinZ 13 _ a4 b4 hlen hab hbern hz.1 hz.2
      rw [evalRZ_zipAddZ, evalRZ_map_mul, evalRZ_polyMulZ] at hdiff_nn
      have hlin_eq : evalRZ [-c0, -c1] z = -((c0 : ℝ) + (c1 : ℝ) * z) := by
        simp only [evalRZ, Int.cast_neg]
        ring
      rw [hlin_eq] at hdiff_nn
      norm_num at hdiff_nn
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) hOm2_pos]
      linarith
    have hexact : ∫ z in ((a4 : ℝ) / 4)..((b4 : ℝ) / 4), ((c0 : ℝ) + (c1 : ℝ) * z) / 64 =
        (8 * (c0 : ℝ) * ((b4 : ℝ) - (a4 : ℝ)) +
          (c1 : ℝ) * ((b4 : ℝ) ^ 2 - (a4 : ℝ) ^ 2)) / 2048 := by
      let F : ℝ → ℝ := fun z ↦ ((c0 : ℝ) * z + (c1 : ℝ) * (z ^ 2 / 2)) / 64
      have hderiv : ∀ z ∈ uIcc ((a4 : ℝ) / 4) ((b4 : ℝ) / 4),
          HasDerivAt F (((c0 : ℝ) + (c1 : ℝ) * z) / 64) z := fun z _ ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ (c0 : ℝ) * t) (c0 : ℝ) z := by
          simpa using (hasDerivAt_id z).const_mul (c0 : ℝ)
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z z := by
          convert ((hasDerivAt_pow 2 z).div_const 2) using 1; ring
        exact (hd1.add (by simpa using hsq.const_mul (c1 : ℝ))).div_const 64
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlin_int]; dsimp only [F]; ring
    rw [hsplit, errata4LowerSumZ]; push_cast; linarith

private lemma jacobiPoly_1_1_2 :
    Polynomial.jacobiPoly ℝ 1 1 2 = C (15 / 4 : ℝ) * X ^ 2 - C (3 / 4 : ℝ) := by
  have hc1 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Ring.choose_natCast]; norm_num [Nat.choose]
  have hc4 : Ring.choose (6 : ℝ) 2 = 15 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) from rfl, Ring.choose_natCast]; norm_num [Nat.choose]
  rw [Polynomial.jacobiPoly_eq_sum_sub_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_zero_right]
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  norm_num; rw [hc1, hc4]; ring

private lemma twoStepRegCond_example_witness : twoStepRegCond 3 3 4 3 (-1) 1 := by
  rw [twoStepRegCond_def]
  simp only [Nat.reduceSub, show ¬Even 3 by decide, show ¬Even 1 by decide, Even.zero, ↓reduceIte,
    example_critParams.1, example_critParams.2.1]
  norm_num

private lemma continuousOn_exampleWeight_mul (P Q : ℝ[X]) :
    ContinuousOn
      (fun z ↦ ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2) * P.eval z * Q.eval z)
      (Icc (-1 : ℝ) 1) :=
  ((((continuous_const.sub continuous_id).mul (continuous_const.add continuous_id)
      ).continuousOn.div
    ((exampleOmegaPoly (-1) 1).continuous.pow 2).continuousOn
    fun _ hz ↦ pow_ne_zero 2 (exampleOmega_witness_neg hz).ne).mul
    P.continuous.continuousOn).mul Q.continuous.continuousOn

/-- Regular confining counterexample to the printed sign in Eq. (5.28) at
`(N, M, n₁, n₂, lam₁, lam₂, k, z) = (3, 3, 4, 3, -1, 1, 0, 1 / 5)`:
1. `(3, 3, 4, 3, -1, 1)` satisfies `twoStepRegCond` (`-2 < -1 < 0` and `0 < 1 < 3`), and
   `exampleOmegaPoly (-1) 1` is nonvanishing on `[-1, 1]`.
2. At `z = 1 / 5 ∈ [-1, 1]`, `printedTwoStepPolyQ 3 3 4 3 (-1) 1 0` evaluates to
   `28462592 / 390625`, whereas `exampleEOP (-1) 1 0` evaluates to `29310464 / 390625`.
3. With respect to the rational weight `(1 - z)(1 + z) / Ω(z; -1, 1)²` on `(-1, 1)` (Eq. (5.34)),
   `exampleEOP (-1) 1 0` is integrable and strictly orthogonal (`∫ = 0`) to the lower state
   `Q_{-5}^{(4,3)} = p_3^{(-3,-3)}(·; 1)`, whereas `printedTwoStepPolyQ 3 3 4 3 (-1) 1 0` has a
   strictly positive integral (`0 < ∫`). -/
theorem erratum4_cofactor_sign_counterexample :
    twoStepRegCond 3 3 4 3 (-1) 1 ∧
      ((-2 < (-1 : ℝ) ∧ (-1 : ℝ) < 0) ∧ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 3)) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly (-1) 1).eval z ≠ 0) ∧
      (1 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
      (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval (1 / 5) = 28462592 / 390625 ∧
      (exampleEOP (-1) 1 0).eval (1 / 5) = 29310464 / 390625 ∧
      (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval (1 / 5) ≠
        (exampleEOP (-1) 1 0).eval (1 / 5) ∧
      IntegrableOn
        (fun z ↦ ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2) *
          (exampleEOP (-1) 1 0).eval z * (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z)
        (Ioo (-1 : ℝ) 1) volume ∧
      (∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2) *
          (exampleEOP (-1) 1 0).eval z *
          (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z = 0) ∧
      0 < ∫ z in Ioo (-1 : ℝ) 1,
        ((1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2) *
          (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z *
          (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z := by
  have hreg := twoStepRegCond_example_witness
  have hΩ_ne : ∀ z ∈ Icc (-1 : ℝ) 1, (exampleOmegaPoly (-1) 1).eval z ≠ 0 :=
    fun z hz ↦ (exampleOmega_witness_neg hz).ne
  have hT_eq : twoStepPolyT 3 3 4 3 (-1) 1 = exampleOmegaPoly (-1) 1 := by
    rw [twoStepPolyT_eq_polyWronskian 3 3 4 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), exampleOmegaPoly_eq_polyWronskian]
  have hU_eq : twoStepPolyU 3 3 4 3 (-1) 1 = (exampleOmegaPoly (-1) 1).derivative := by
    have hT_sub : exampleOmegaPoly (-1) 1 =
        Polynomial.paraJacobiPoly ℝ 3 3 4 (-1) *
          (Polynomial.paraJacobiPoly ℝ 3 3 3 1).derivative -
        (Polynomial.paraJacobiPoly ℝ 3 3 4 (-1)).derivative *
          Polynomial.paraJacobiPoly ℝ 3 3 3 1 := by
      rw [← hT_eq, twoStepPolyT_def,
        Polynomial.derivative_paraJacobiPoly ℝ 3 3 4 (by decide) (by decide) (by decide)
          (by decide),
        Polynomial.derivative_paraJacobiPoly ℝ 3 3 3 (by decide) (by decide) (by decide)
          (by decide)]
      ring
    rw [hT_sub, derivative_sub, derivative_mul, derivative_mul, twoStepPolyU_def,
      second_deriv_paraJacobi 3 3 4 (by decide) (by decide) (by decide) (by decide),
      second_deriv_paraJacobi 3 3 3 (by decide) (by decide) (by decide) (by decide)]
    ring
  have hQ_true := exampleEOP_eq_twoStepPolyQ (-1) 1 0
  have hQ_diff : printedTwoStepPolyQ 3 3 4 3 (-1) 1 0 - exampleEOP (-1) 1 0 =
      -4 * (exampleOmegaPoly (-1) 1).derivative * (1 - X ^ 2) * (3 * X) := by
    have hsub := twoStepPolyQ_nat_sub_printedTwoStepPolyQ 3 3 4 3 (-1) 1 0
    rw [← hQ_true, hU_eq] at hsub
    simp only [Nat.reduceSub, Nat.cast_zero, zero_add, Nat.cast_ofNat, Polynomial.jacobiPoly_one]
      at hsub
    norm_num at hsub
    simp only [map_ofNat] at hsub
    linear_combination -hsub
  have hval_true : (exampleEOP (-1) 1 0).eval (1 / 5) = 29310464 / 390625 := by
    rw [exampleEOP_def]; dsimp only
    rw [derivative_exampleOmegaPoly, example_paraJacobi_p4, example_paraJacobi_p3, jacobiPoly_1_1_2,
      Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_zero]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_pow, derivative_ofNat, zero_mul, add_zero, sub_zero, mul_one, Nat.cast_ofNat]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_one,
      eval_zero, eval_ofNat]
    rw [exampleOmegaPoly_def, exampleAPoly_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
    norm_num
  have hval_print : (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval (1 / 5) = 28462592 / 390625 := by
    have hsub := congrArg (eval (1 / 5 : ℝ)) hQ_diff
    rw [eval_sub, hval_true, derivative_exampleOmegaPoly, exampleAPoly_def] at hsub
    simp only [eval_mul, eval_neg, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one,
      eval_ofNat] at hsub
    linarith
  set w : ℝ → ℝ := fun z ↦ (1 - z) * (1 + z) / (exampleOmegaPoly (-1) 1).eval z ^ 2
  have horth_true : ∫ z in Ioo (-1 : ℝ) 1, w z * (exampleEOP (-1) 1 0).eval z *
      (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z = 0 := by
    have ho := (twoStep_l2_orthogonality 3 3 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (-1) 1 hreg (i := ((0 : ℕ) : ℤ)) (j := -((4 : ℕ) : ℤ) - 1)
      (Or.inr ⟨0, rfl⟩) (Or.inl (Or.inl rfl)) (by decide)).1
    rw [twoStepPolyQ_neg_one, ← hQ_true, hT_eq] at ho
    simpa only [Nat.reduceSub, pow_one] using ho
  have hint_true : IntegrableOn (fun z ↦ w z * (exampleEOP (-1) 1 0).eval z *
      (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z) (Ioo (-1 : ℝ) 1) volume :=
    (continuousOn_exampleWeight_mul _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_print : IntegrableOn (fun z ↦ w z * (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z *
      (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z) (Ioo (-1 : ℝ) 1) volume :=
    (continuousOn_exampleWeight_mul _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnum_eq : ∀ z : ℝ, (1 - z) * (1 + z) *
      ((printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z - (exampleEOP (-1) 1 0).eval z) *
      (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z = evalRZ errata4NumZ z := by
    intro z
    have hsub := congrArg (eval z) hQ_diff
    rw [eval_sub, derivative_exampleOmegaPoly, exampleAPoly_def] at hsub
    simp only [eval_mul, eval_neg, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one,
      eval_ofNat] at hsub
    rw [hsub, example_paraJacobi_p3]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, errata4NumZ, evalRZ]
    norm_num; ring
  have hom2_eq : ∀ z : ℝ, 9 * (exampleOmegaPoly (-1) 1).eval z ^ 2 = evalRZ errata4Om2Z z := by
    intro z; rw [exampleOmegaPoly_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat,
      errata4Om2Z, evalRZ]
    norm_num; ring
  have hratio_eq : ∀ z : ℝ, 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z =
      w z * (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z *
        (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z -
      w z * (exampleEOP (-1) 1 0).eval z *
        (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z := by
    intro z; rw [← hnum_eq, ← hom2_eq]; dsimp only [w]
    by_cases h0 : (exampleOmegaPoly (-1) 1).eval z ^ 2 = 0 <;> [simp [h0]; field_simp [h0]]
  have hratio_cont : ContinuousOn
      (fun z ↦ 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z) (Icc (-1 : ℝ) 1) :=
    ((continuousOn_exampleWeight_mul _ _).sub (continuousOn_exampleWeight_mul _ _)).congr
      fun z _ ↦ hratio_eq z
  have hint_ratio : IntervalIntegrable
      (fun z ↦ 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z) volume (-1) 1 :=
    hratio_cont.intervalIntegrable_of_Icc (by norm_num)
  have hOm2_pos : ∀ z ∈ Icc (-1 : ℝ) 1, 0 < evalRZ errata4Om2Z z := fun z hz ↦ by
    rw [← hom2_eq]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero (hΩ_ne z hz))
  have hlb := intervalIntegral_ratio_ge_of_check hOm2_pos hint_ratio errata4Segs (-4) le_rfl
    errata4Segs_ok
  norm_num at hlb
  have hlb_pos : (0 : ℝ) < (errata4LowerSumZ errata4Segs : ℝ) / 2048 :=
    div_pos (Int.cast_pos.mpr errata4LowerSumZ_pos) (by norm_num)
  have hint_ioo_pos : 0 < ∫ z in Ioo (-1 : ℝ) 1,
      w z * (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z *
        (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z := by
    have hdiff_int : ∫ z in (-1 : ℝ)..1, 9 * evalRZ errata4NumZ z / evalRZ errata4Om2Z z =
        (∫ z in Ioo (-1 : ℝ) 1,
          w z * (printedTwoStepPolyQ 3 3 4 3 (-1) 1 0).eval z *
            (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z) -
        (∫ z in Ioo (-1 : ℝ) 1,
          w z * (exampleEOP (-1) 1 0).eval z *
            (Polynomial.paraJacobiPoly ℝ 3 3 3 1).eval z) := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_sub hint_print hint_true]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ hratio_eq z
    rw [horth_true, sub_zero] at hdiff_int; linarith
  exact ⟨hreg, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, hΩ_ne,
    ⟨by norm_num, by norm_num⟩, hval_print, hval_true,
    by rw [hval_print, hval_true]; norm_num, hint_true, horth_true, hint_ioo_pos⟩

/-! ### 3. Discrepancy 5: Constant Offset `-17` vs. `-49` in `V^{(-5,-4)}` (Eq. (5.41)) -/

/-- Printed Eq. (5.41) rational expression for `V^{(-5,-4)}(x; 3, 3; λ₁, λ₂)` carrying the printed
constant offset `-17` instead of `-49 = -9 + E_{-2}(3, 3)`. -/
def printedExamplePotential54 (lam₁ lam₂ x : ℝ) : ℝ :=
  3 / (1 - Real.cos (2 * x) ^ 2) - 17 +
    32 * (1 - Real.cos (2 * x) ^ 2) *
      ((exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
        (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ^ 2 -
    16 * ((exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
      (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)))

/-- Definitional formula for `printedExamplePotential54`. -/
theorem printedExamplePotential54_def (lam₁ lam₂ x : ℝ) :
    printedExamplePotential54 lam₁ lam₂ x =
      3 / (1 - Real.cos (2 * x) ^ 2) - 17 +
        32 * (1 - Real.cos (2 * x) ^ 2) *
          ((exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
            (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ^ 2 -
        16 * ((exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
          (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) := by
  rfl

/-- Repaired Eq. (5.41) identity: on `(0, π / 2)` wherever `Ω(cos 2x; λ₁, λ₂) ≠ 0`, the two-step
Crum potential `examplePotential54` carries constant offset `-49 = -9 + E_{-2}(3, 3)` (Eq. (5.38))
and equals `printedExamplePotential54 lam₁ lam₂ x - 32` (hence differs from
`printedExamplePotential54` everywhere on this domain). -/
theorem erratum5_potential_offset_repaired (lam₁ lam₂ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (π / 2))
    (hΩ : (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x)) ≠ 0) :
    examplePotential54 lam₁ lam₂ x =
      3 / (1 - Real.cos (2 * x) ^ 2) - 49 +
        32 * (1 - Real.cos (2 * x) ^ 2) *
          ((exampleAPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
            (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ^ 2 -
        16 * ((exampleBPoly lam₁ lam₂).eval (Real.cos (2 * x)) /
          (exampleOmegaPoly lam₁ lam₂).eval (Real.cos (2 * x))) ∧
    examplePotential54 lam₁ lam₂ x = printedExamplePotential54 lam₁ lam₂ x - 32 ∧
    examplePotential54 lam₁ lam₂ x ≠ printedExamplePotential54 lam₁ lam₂ x := by
  have heq := examplePotential54_eq_crum lam₁ lam₂ hx hΩ
  have hdiff : examplePotential54 lam₁ lam₂ x = printedExamplePotential54 lam₁ lam₂ x - 32 := by
    rw [heq, printedExamplePotential54_def]; ring
  exact ⟨heq, hdiff, fun h ↦ by linarith⟩

/-- Regular-strip counterexample to the printed constant offset in Eq. (5.41) at
`(lam₁, lam₂, x) = (-1, 1, π / 4)`:
`(3, 3, 4, 3, -1, 1)` satisfies `twoStepRegCond` (`-2 < -1 < 0` and `0 < 1 < 3`),
`π / 4 ∈ (0, π / 2)`, `Ω(cos(2 * (π / 4)); -1, 1) ≠ 0`,
`examplePotential54 (-1) 1 (π / 4) = -2398 / 81`, and
`printedExamplePotential54 (-1) 1 (π / 4) = 194 / 81 ≠ -2398 / 81`. -/
theorem erratum5_potential_offset_counterexample :
    twoStepRegCond 3 3 4 3 (-1) 1 ∧
      ((-2 < (-1 : ℝ) ∧ (-1 : ℝ) < 0) ∧ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 3)) ∧
      (π / 4 : ℝ) ∈ Ioo 0 (π / 2) ∧
      (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4))) ≠ 0 ∧
      examplePotential54 (-1) 1 (π / 4) = -2398 / 81 ∧
      printedExamplePotential54 (-1) 1 (π / 4) = 194 / 81 ∧
      examplePotential54 (-1) 1 (π / 4) ≠ printedExamplePotential54 (-1) 1 (π / 4) := by
  have hx : (π / 4 : ℝ) ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hΩ : (exampleOmegaPoly (-1) 1).eval (Real.cos (2 * (π / 4))) ≠ 0 :=
    (exampleOmega_witness_neg (cos_two_mul_mem_Icc (π / 4))).ne
  have hrep := erratum5_potential_offset_repaired (-1) 1 hx hΩ
  have hcos : Real.cos (2 * (π / 4 : ℝ)) = 0 := by
    rw [show 2 * (π / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two]
  have hval : examplePotential54 (-1) 1 (π / 4) = -2398 / 81 := by
    rw [hrep.1, hcos, exampleOmegaPoly_def, exampleAPoly_def, exampleBPoly_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C, eval_ofNat]
    norm_num
  have hpr : printedExamplePotential54 (-1) 1 (π / 4) = 194 / 81 := by linarith [hrep.2.1]
  exact ⟨twoStepRegCond_example_witness, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    hx, hΩ, hval, hpr, hrep.2.2⟩

end Papers.arxiv_2410_05003
