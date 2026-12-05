module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Ahmadi, Grigoriy Blekherman, Pablo
   A. Parrilo, "Convex Ternary Quartics Are SOS-Convex", arXiv:2404.14440,
   https://arxiv.org/abs/2404.14440, DOI: https://doi.org/10.1137/24m1655834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14440.BiquadraticTypes

import Mathlib.Tactic.FinCases

/-!
# Symmetric Nonnegative Non-SOS Ternary Biquadratic Counterexample

This module formalizes Theorem `\label{thm:sym.biquad.psd.not.sos}` and the Appendix proof of
Amir Ali Ahmadi, Grigoriy Blekherman, and Pablo A. Parrilo, *Convex Ternary Quartics Are
SOS-Convex* (`arXiv:2404.14440`, `ternary_quartics_sosconvex.tex`),
strictly inside `namespace Papers.arxiv_2404_14440` under standard Lean axioms:

1. **Shifted-integer Cholesky certification**: the matrix positive-semidefiniteness certificate
   `dotProduct_mulVec_nonneg_of_sq_mul_eq_transpose_mul_add_diagDom`.
2. **Explicit symmetric nonnegative non-SOS ternary biquadratic form**: `symBiquadCounterexample`,
   global nonnegativity proved via the exact identity
   `C 384 * ((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) * symBiquadCounterexample) = zᵀ Q z`
   and continuous boundary extension to `x 0 = x 1 = 0`; non-SOS proved via the separating dual
   linear functional `dualFunctional` satisfying `dualFunctional symBiquadCounterexample = -37`
   and `0 ≤ dualFunctional (g ^ 2)` for all `(1, 1)`-bihomogeneous `g`; non-Hessian membership
   proved via Euler recovery; and the existential summary
   `exists_symBiquadratic_nonneg_not_isSumSq`.

## Main declarations

- `Papers.arxiv_2404_14440.dotProduct_mulVec_nonneg_of_sq_mul_eq_transpose_mul_add_diagDom`,
  `Papers.arxiv_2404_14440.symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.isBiquadratic_symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.isSymBiquadratic_symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.eval_symBiquadCounterexample_nonneg`,
  `Papers.arxiv_2404_14440.deg2Exp`,
  `Papers.arxiv_2404_14440.biquadExps`,
  `Papers.arxiv_2404_14440.dualCoeffs`,
  `Papers.arxiv_2404_14440.dualFunctional`,
  `Papers.arxiv_2404_14440.dualFunctional_symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.dualFunctional_sq_nonneg_of_isBihomogeneous_one_one`,
  `Papers.arxiv_2404_14440.not_isBidegreeSOS_symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.not_isSumSq_symBiquadCounterexample`,
  `Papers.arxiv_2404_14440.symBiquadCounterexample_not_mem_hessianQuarticSubmodule`,
  `Papers.arxiv_2404_14440.exists_symBiquadratic_nonneg_not_isSumSq`.

## Source correspondence

Corresponds to Section 2 (`\label{thm:sym.biquad.psd.not.sos}`, lines 454–485) and the Appendix
(lines 489–853) of `ternary_quartics_sosconvex.tex`:
- `\label{thm:sym.biquad.psd.not.sos}` and `\label{eq:sym.biquad.psd.not.sos}`:
  `symBiquadCounterexample`, `isBiquadratic_symBiquadCounterexample`,
  `isSymBiquadratic_symBiquadCounterexample`, `eval_symBiquadCounterexample_nonneg`,
  `dualFunctional`, `dualFunctional_symBiquadCounterexample`,
  `dualFunctional_sq_nonneg_of_isBihomogeneous_one_one`,
  `not_isBidegreeSOS_symBiquadCounterexample`, `not_isSumSq_symBiquadCounterexample`,
  `symBiquadCounterexample_not_mem_hessianQuarticSubmodule`,
  `exists_symBiquadratic_nonneg_not_isSumSq`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix

namespace Papers.arxiv_2404_14440

section ShiftedCholesky

/-- **Shifted-integer Cholesky positive-semidefiniteness certificate**: if `(S : ℤ) ^ 2 • M =
Bᵀ * B + R` with `S ≠ 0`, `R` symmetric, and `R` diagonally dominant (`∑_{j ≠ i} |R i j| ≤ R i i`),
then the real quadratic form `v ↦ v ⬝ᵥ (M.map Int.cast) *ᵥ v` is everywhere nonnegative. -/
theorem dotProduct_mulVec_nonneg_of_sq_mul_eq_transpose_mul_add_diagDom
    {n : ℕ} {S : ℤ} {M B R : Matrix (Fin n) (Fin n) ℤ}
    (hS : S ≠ 0) (hEq : (S : ℤ) ^ 2 • M = Bᵀ * B + R) (hRsym : Rᵀ = R)
    (hRdom : ∀ i : Fin n,
      ∑ j : Fin n, (if i = j then 0 else Int.natAbs (R i j)) ≤ R i i)
    (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((M.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  let Mℝ : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  let Bℝ : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  let Rℝ : Matrix (Fin n) (Fin n) ℝ := R.map (Int.cast : ℤ → ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) ^ 2 := by
    have hne : (S : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hS
    exact sq_pos_of_ne_zero hne
  have hEqℝ : (S : ℝ) ^ 2 • Mℝ = Bℝᵀ * Bℝ + Rℝ := by
    ext i j
    have hij := congrFun (congrFun hEq i) j
    have hij' : (S : ℝ) ^ 2 * (M i j : ℝ) =
        ((∑ k : Fin n, B k i * B k j + R i j : ℤ) : ℝ) := by
      simpa only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using
          congrArg (Int.cast : ℤ → ℝ) hij
    simpa [Mℝ, Bℝ, Rℝ, Matrix.mul_apply] using hij'
  have hquad : (S : ℝ) ^ 2 * dotProduct v (Mℝ *ᵥ v) =
      dotProduct v ((Bℝᵀ * Bℝ) *ᵥ v) + dotProduct v (Rℝ *ᵥ v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hEqℝ,
      Matrix.add_mulVec, dotProduct_add]
  have hB : 0 ≤ dotProduct v ((Bℝᵀ * Bℝ) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  have hR_symm : ∀ i j : Fin n, Rℝ j i = Rℝ i j := fun i j ↦ by
    simpa only [Rℝ, Matrix.map_apply, Matrix.transpose_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hRsym i) j)
  have hR_dom : ∀ i : Fin n,
      (∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j|) ≤ Rℝ i i := by
    intro i
    have h1 : (∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j|) =
        ((∑ j : Fin n, if i = j then 0 else Int.natAbs (R i j) : ℕ) : ℝ) := by
      simp only [Rℝ, Matrix.map_apply, Nat.cast_sum, apply_ite, Nat.cast_zero, Nat.cast_natAbs,
        Int.cast_abs]
    rw [h1, ← Int.cast_natCast (R := ℝ)]
    exact (Int.cast_le (R := ℝ)).mpr (hRdom i)
  have hR : 0 ≤ dotProduct v (Rℝ *ᵥ v) := by
    have h2R : 2 * dotProduct v (Rℝ *ᵥ v) = 2 * (∑ i : Fin n, Rℝ i i * v i ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else 2 * Rℝ i j * v i * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hsplit : ∀ i : Fin n, (∑ j : Fin n, 2 * (v i * (Rℝ i j * v j))) =
          2 * (Rℝ i i * v i ^ 2) +
            ∑ j : Fin n, if i = j then 0 else 2 * Rℝ i j * v i * v j := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          show 2 * (v i * (Rℝ i i * v i)) = 2 * (Rℝ i i * v i ^ 2) by ring]
        congr 1
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp only [hij, ↓reduceIte]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hdom_sum :
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v i ^ 2) +
          (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v j ^ 2) ≤
        2 * (∑ i : Fin n, Rℝ i i * v i ^ 2) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v i ^ 2) ≤
          ∑ i : Fin n, Rℝ i i * v i ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmul : (∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v i ^ 2) =
            (∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j|) * v i ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
        rw [hmul]; exact mul_le_mul_of_nonneg_right (hR_dom i) (sq_nonneg _)
      have h2 : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v j ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij, hR_symm j i]
      linarith
    have hpair : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
        |Rℝ i j| * v i ^ 2 + |Rℝ i j| * v j ^ 2 + 2 * Rℝ i j * v i * v j := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · rcases abs_choice (Rℝ i j) with hpos | hneg
        · have hnonneg : 0 ≤ Rℝ i j := by
            by_contra hlt; rw [abs_of_neg (not_le.mp hlt)] at hpos; linarith
          rw [show |Rℝ i j| * v i ^ 2 + |Rℝ i j| * v j ^ 2 + 2 * Rℝ i j * v i * v j =
            Rℝ i j * (v i + v j) ^ 2 by rw [hpos]; ring]
          exact mul_nonneg hnonneg (sq_nonneg _)
        · have hnonpos : Rℝ i j ≤ 0 := by
            by_contra hgt; rw [abs_of_pos (not_le.mp hgt)] at hneg; linarith
          rw [show |Rℝ i j| * v i ^ 2 + |Rℝ i j| * v j ^ 2 + 2 * Rℝ i j * v i * v j =
            (-Rℝ i j) * (v i - v j) ^ 2 by rw [hneg]; ring]
          exact mul_nonneg (neg_nonneg.mpr hnonpos) (sq_nonneg _)
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
          |Rℝ i j| * v i ^ 2 + |Rℝ i j| * v j ^ 2 + 2 * Rℝ i j * v i * v j) =
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else |Rℝ i j| * v j ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 2 * Rℝ i j * v i * v j) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    linarith
  exact nonneg_of_mul_nonneg_right (hquad ▸ add_nonneg hB hR) hS_pos

end ShiftedCholesky

section SymmetricCounterexample

/-- The explicit symmetric nonnegative non-SOS ternary biquadratic form. -/
noncomputable def symBiquadCounterexample : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ :=
  let x : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := fun i ↦ X (Sum.inl i)
  let y : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := fun i ↦ X (Sum.inr i)
  12 * (x 0 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 1 ^ 2 + x 2 ^ 2 * y 2 ^ 2) +
    31 * x 0 * x 1 * y 0 * y 1 - 10 * x 0 * x 2 * y 0 * y 2 - 5 * x 1 * x 2 * y 1 * y 2 +
    12 * (x 1 ^ 2 * y 0 ^ 2 + y 1 ^ 2 * x 0 ^ 2) + 6 * (x 2 ^ 2 * y 0 ^ 2 + y 2 ^ 2 * x 0 ^ 2) +
    12 * (x 1 ^ 2 * y 2 ^ 2 + y 1 ^ 2 * x 2 ^ 2) + 4 * (x 0 * x 1 * y 0 ^ 2 + y 0 * y 1 * x 0 ^ 2) +
    9 * (x 0 * x 2 * y 0 ^ 2 + y 0 * y 2 * x 0 ^ 2) -
    10 * (x 1 * x 2 * y 0 ^ 2 + y 1 * y 2 * x 0 ^ 2) +
    13 * (x 0 * x 2 * y 1 ^ 2 + y 0 * y 2 * x 1 ^ 2) +
    13 * (x 1 * x 2 * y 1 ^ 2 + y 1 * y 2 * x 1 ^ 2) +
    23 * (x 0 * x 1 * y 1 ^ 2 + y 0 * y 1 * x 1 ^ 2) +
    5 * (x 0 * x 1 * y 2 ^ 2 + y 0 * y 1 * x 2 ^ 2) +
    3 * (x 0 * x 2 * y 2 ^ 2 + y 0 * y 2 * x 2 ^ 2) +
    7 * (x 1 * x 2 * y 2 ^ 2 + y 1 * y 2 * x 2 ^ 2) +
    5 * (x 0 * x 1 * y 1 * y 2 + y 0 * y 1 * x 1 * x 2) -
    11 * (x 0 * x 2 * y 1 * y 2 + y 0 * y 2 * x 1 * x 2) +
    3 * (x 0 * x 2 * y 0 * y 1 + y 0 * y 2 * x 0 * x 1)

/-- Definitional formula for `Papers.arxiv_2404_14440.symBiquadCounterexample`. -/
theorem symBiquadCounterexample_def :
    symBiquadCounterexample =
      let x : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := fun i ↦ X (Sum.inl i)
      let y : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ := fun i ↦ X (Sum.inr i)
      12 * (x 0 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 1 ^ 2 + x 2 ^ 2 * y 2 ^ 2) +
        31 * x 0 * x 1 * y 0 * y 1 - 10 * x 0 * x 2 * y 0 * y 2 - 5 * x 1 * x 2 * y 1 * y 2 +
        12 * (x 1 ^ 2 * y 0 ^ 2 + y 1 ^ 2 * x 0 ^ 2) + 6 * (x 2 ^ 2 * y 0 ^ 2 + y 2 ^ 2 * x 0 ^ 2) +
        12 * (x 1 ^ 2 * y 2 ^ 2 + y 1 ^ 2 * x 2 ^ 2) +
        4 * (x 0 * x 1 * y 0 ^ 2 + y 0 * y 1 * x 0 ^ 2) +
        9 * (x 0 * x 2 * y 0 ^ 2 + y 0 * y 2 * x 0 ^ 2) -
        10 * (x 1 * x 2 * y 0 ^ 2 + y 1 * y 2 * x 0 ^ 2) +
        13 * (x 0 * x 2 * y 1 ^ 2 + y 0 * y 2 * x 1 ^ 2) +
        13 * (x 1 * x 2 * y 1 ^ 2 + y 1 * y 2 * x 1 ^ 2) +
        23 * (x 0 * x 1 * y 1 ^ 2 + y 0 * y 1 * x 1 ^ 2) +
        5 * (x 0 * x 1 * y 2 ^ 2 + y 0 * y 1 * x 2 ^ 2) +
        3 * (x 0 * x 2 * y 2 ^ 2 + y 0 * y 2 * x 2 ^ 2) +
        7 * (x 1 * x 2 * y 2 ^ 2 + y 1 * y 2 * x 2 ^ 2) +
        5 * (x 0 * x 1 * y 1 * y 2 + y 0 * y 1 * x 1 * x 2) -
        11 * (x 0 * x 2 * y 1 * y 2 + y 0 * y 2 * x 1 * x 2) +
        3 * (x 0 * x 2 * y 0 * y 1 + y 0 * y 2 * x 0 * x 1) := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2404_14440.symBiquadCounterexample`. -/
@[simp, grind =]
theorem eval_symBiquadCounterexample (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) symBiquadCounterexample =
      12 * (x 0 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 1 ^ 2 + x 2 ^ 2 * y 2 ^ 2) +
        31 * x 0 * x 1 * y 0 * y 1 - 10 * x 0 * x 2 * y 0 * y 2 - 5 * x 1 * x 2 * y 1 * y 2 +
        12 * (x 1 ^ 2 * y 0 ^ 2 + y 1 ^ 2 * x 0 ^ 2) + 6 * (x 2 ^ 2 * y 0 ^ 2 + y 2 ^ 2 * x 0 ^ 2) +
        12 * (x 1 ^ 2 * y 2 ^ 2 + y 1 ^ 2 * x 2 ^ 2) +
        4 * (x 0 * x 1 * y 0 ^ 2 + y 0 * y 1 * x 0 ^ 2) +
        9 * (x 0 * x 2 * y 0 ^ 2 + y 0 * y 2 * x 0 ^ 2) -
        10 * (x 1 * x 2 * y 0 ^ 2 + y 1 * y 2 * x 0 ^ 2) +
        13 * (x 0 * x 2 * y 1 ^ 2 + y 0 * y 2 * x 1 ^ 2) +
        13 * (x 1 * x 2 * y 1 ^ 2 + y 1 * y 2 * x 1 ^ 2) +
        23 * (x 0 * x 1 * y 1 ^ 2 + y 0 * y 1 * x 1 ^ 2) +
        5 * (x 0 * x 1 * y 2 ^ 2 + y 0 * y 1 * x 2 ^ 2) +
        3 * (x 0 * x 2 * y 2 ^ 2 + y 0 * y 2 * x 2 ^ 2) +
        7 * (x 1 * x 2 * y 2 ^ 2 + y 1 * y 2 * x 2 ^ 2) +
        5 * (x 0 * x 1 * y 1 * y 2 + y 0 * y 1 * x 1 * x 2) -
        11 * (x 0 * x 2 * y 1 * y 2 + y 0 * y 2 * x 1 * x 2) +
        3 * (x 0 * x 2 * y 0 * y 1 + y 0 * y 2 * x 0 * x 1) := by
  rw [symBiquadCounterexample_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, Sum.elim_inl, Sum.elim_inr]

/-- The six degree-`2` exponent multi-indices in `Fin 3 →₀ ℕ` ordered as
`x₂², x₁x₂, x₁², x₀x₂, x₀x₁, x₀²`. -/
noncomputable def deg2Exp : Fin 6 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 2 2 | 1 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 1 2 | 3 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 4 => Finsupp.single 0 1 + Finsupp.single 1 1 | 5 => Finsupp.single 0 2

/-- The `36` biquadratic monomial exponent multi-indices in `Fin 3 ⊕ Fin 3 →₀ ℕ` ordered
lexicographically in `(deg2Exp i, deg2Exp j)`. -/
noncomputable def biquadExps (k : Fin 36) : Fin 3 ⊕ Fin 3 →₀ ℕ :=
  (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩).sumElim
    (deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩)

/-- The `36`-entry separating dual functional coefficient vector `c` in the lexicographic
`(x₂², x₁x₂, x₁², x₀x₂, x₀x₁, x₀²) ⊗ (y₂², y₁y₂, y₁², y₀y₂, y₀y₁, y₀²)` basis. -/
def dualCoeffs (k : Fin 36) : ℤ :=
  [ 37, -18,  18, -23,  -1,  66,
   -18,  12, -15,   1,  -1,  35,
    18, -15,  96,  -5, -37,  64,
   -23,   1,  -5,  34,  -7, -48,
    -1,  -1, -37,  -7, -15,   0,
    66,  35,  64, -48,   0,  61].getD k.1 0

/-- Separating dual linear functional `ξ(F) = ∑ k, c_k * coeff(F, m_k)` on
`MvPolynomial (Fin 3 ⊕ Fin 3) ℝ`. -/
noncomputable def dualFunctional : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ →ₗ[ℝ] ℝ where
  toFun F := ∑ k : Fin 36, (dualCoeffs k : ℝ) * F.coeff (biquadExps k)
  map_add' F G := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r F := by
    simp only [coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Definitional formula for `Papers.arxiv_2404_14440.dualFunctional`. -/
theorem dualFunctional_def (F : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    dualFunctional F = ∑ k : Fin 36, (dualCoeffs k : ℝ) * F.coeff (biquadExps k) := rfl

/-- Evaluation formula for `Papers.arxiv_2404_14440.dualFunctional`. -/
@[simp, grind =]
lemma dualFunctional_apply (F : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) :
    dualFunctional F = ∑ k : Fin 36, (dualCoeffs k : ℝ) * F.coeff (biquadExps k) := rfl

private def bCoeffs (k : Fin 36) : ℤ :=
  [12,   7, 12,   3,  5,   6,
    7,  -5, 13, -11,  5, -10,
   12,  13, 12,  13, 23,  12,
    3, -11, 13, -10,  3,   9,
    5,   5, 23,   3, 31,   4,
    6, -10, 12,   9,  4,  12].getD k.1 0

private lemma deg2Exp_left_right (i : Fin 6) : (deg2Exp i).degree = 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; fin_cases i <;> simp [deg2Exp]

private lemma biquadExps_deg (k : Fin 36) :
    degLeft (biquadExps k) = 2 ∧ degRight (biquadExps k) = 2 := by
  rw [biquadExps, degLeft_def, degRight_def, Finsupp.sum_sumElim, Finsupp.sum_sumElim]
  have hi := deg2Exp_left_right ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩
  have hj := deg2Exp_left_right ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have h0 : ∀ a : Fin 3 →₀ ℕ, a.sum (fun _ _ ↦ (0 : ℕ)) = 0 := fun a ↦ by simp [Finsupp.sum]
  rw [h0, h0]
  simpa [Finsupp.degree_apply, Finsupp.sum] using And.intro hi hj

private lemma deg2Exp_inj : Function.Injective deg2Exp := by
  intro i j h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  fin_cases i <;> fin_cases j <;> first | rfl | simp [deg2Exp] at h0 h1 h2

private lemma biquadExps_inj : Function.Injective biquadExps := by
  intro k₁ k₂ h
  have hl : deg2Exp ⟨k₁.1 / 6, Nat.div_lt_of_lt_mul k₁.2⟩ =
      deg2Exp ⟨k₂.1 / 6, Nat.div_lt_of_lt_mul k₂.2⟩ := by
    ext a; simpa [biquadExps] using DFunLike.congr_fun h (Sum.inl a)
  have hr : deg2Exp ⟨k₁.1 % 6, Nat.mod_lt _ (by decide)⟩ =
      deg2Exp ⟨k₂.1 % 6, Nat.mod_lt _ (by decide)⟩ := by
    ext a; simpa [biquadExps] using DFunLike.congr_fun h (Sum.inr a)
  have hdiv : k₁.1 / 6 = k₂.1 / 6 := Fin.val_eq_of_eq (deg2Exp_inj hl)
  have hmod : k₁.1 % 6 = k₂.1 % 6 := Fin.val_eq_of_eq (deg2Exp_inj hr)
  ext; omega

private noncomputable def deg2Poly : Fin 6 → MvPolynomial (Fin 3) ℝ
  | 0 => X 2 ^ 2 | 1 => X 1 * X 2 | 2 => X 1 ^ 2 | 3 => X 0 * X 2 | 4 => X 0 * X 1 | 5 => X 0 ^ 2

private lemma deg2Poly_eq_monomial (i : Fin 6) : deg2Poly i = monomial (deg2Exp i) 1 := by
  fin_cases i <;> simp [deg2Poly, deg2Exp, X, sq, monomial_mul_monomial, ← Finsupp.single_add]

private lemma rename_monomial_sumElim (a b : Fin 3 →₀ ℕ) :
    (monomial a (1 : ℝ)).rename Sum.inl * (monomial b (1 : ℝ)).rename Sum.inr =
      monomial (a.sumElim b) 1 := by
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, mul_one]
  refine congrArg (fun d ↦ monomial d (1 : ℝ)) ?_
  ext (i | j)
  · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.sumElim_inl,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range b (Sum.inl i) (by simp), add_zero]
  · rw [Finsupp.coe_add, Pi.add_apply, Finsupp.sumElim_inr,
      Finsupp.mapDomain_of_notMem_range a (Sum.inr j) (by simp),
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

private lemma symBiquadCounterexample_eq_sum_monomial :
    symBiquadCounterexample =
      ∑ k : Fin 36, C (bCoeffs k : ℝ) * monomial (biquadExps k) 1 := by
  have hre : (∑ k : Fin 36, C (bCoeffs k : ℝ) * monomial (biquadExps k) 1) =
      ∑ i : Fin 6, ∑ j : Fin 6,
        C (bCoeffs ⟨6 * i.1 + j.1, by omega⟩ : ℝ) *
          ((deg2Poly i).rename Sum.inl * (deg2Poly j).rename Sum.inr) := by
    have hbij : ∀ k : Fin 36, C (bCoeffs k : ℝ) * monomial (biquadExps k) 1 =
        C (bCoeffs k : ℝ) *
          ((deg2Poly ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩).rename Sum.inl *
            (deg2Poly ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩).rename Sum.inr) := fun k ↦ by
      rw [deg2Poly_eq_monomial, deg2Poly_eq_monomial, rename_monomial_sumElim, biquadExps]
    simp_rw [hbij]
    let e : Fin 6 × Fin 6 ≃ Fin 36 := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have he : (e (i, j)).1 = 6 * i.1 + j.1 := Nat.add_comm _ _
    have hdiv : (⟨(e (i, j)).1 / 6, Nat.div_lt_of_lt_mul (e (i, j)).2⟩ : Fin 6) = i :=
      Fin.ext (by dsimp only; rw [he]; omega)
    have hmod : (⟨(e (i, j)).1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j :=
      Fin.ext (by dsimp only; rw [he]; omega)
    have he_fin : e (i, j) = ⟨6 * i.1 + j.1, by omega⟩ := Fin.ext he
    rw [hdiv, hmod, he_fin]
  have hb_val : ∀ i j : Fin 6, bCoeffs ⟨6 * i.1 + j.1, by omega⟩ =
      match i, j with
      | 0, 0 => 12 | 0, 1 => 7 | 0, 2 => 12 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 6
      | 1, 0 => 7 | 1, 1 => -5 | 1, 2 => 13 | 1, 3 => -11 | 1, 4 => 5 | 1, 5 => -10
      | 2, 0 => 12 | 2, 1 => 13 | 2, 2 => 12 | 2, 3 => 13 | 2, 4 => 23 | 2, 5 => 12
      | 3, 0 => 3 | 3, 1 => -11 | 3, 2 => 13 | 3, 3 => -10 | 3, 4 => 3 | 3, 5 => 9
      | 4, 0 => 5 | 4, 1 => 5 | 4, 2 => 23 | 4, 3 => 3 | 4, 4 => 31 | 4, 5 => 4
      | 5, 0 => 6 | 5, 1 => -10 | 5, 2 => 12 | 5, 3 => 9 | 5, 4 => 4 | 5, 5 => 12 :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  rw [hre, symBiquadCounterexample_def]
  simp only [hb_val, Fin.sum_univ_six, deg2Poly, map_mul, map_pow, rename_X,
    Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

/-- `symBiquadCounterexample` is a `(2, 2)`-bihomogeneous (biquadratic) form. -/
theorem isBiquadratic_symBiquadCounterexample : IsBiquadratic symBiquadCounterexample := by
  rw [isBiquadratic_iff, symBiquadCounterexample_eq_sum_monomial]
  refine IsBihomogeneous.sum _ _ fun k _ ↦ ?_
  have hk := biquadExps_deg k
  have hm := (isBihomogeneous_monomial (biquadExps k) (1 : ℝ)).C_mul (bCoeffs k : ℝ)
  rwa [hk.1, hk.2] at hm

/-- `symBiquadCounterexample` is symmetric under swapping `x` and `y`. -/
theorem isSymBiquadratic_symBiquadCounterexample : IsSymBiquadratic symBiquadCounterexample := by
  refine ⟨isBiquadratic_symBiquadCounterexample, ?_⟩
  rw [symBiquadCounterexample_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
    factorSwapAlgEquiv_X_inl, factorSwapAlgEquiv_X_inr]
  ring

private def listAt (l : List ℤ) (n : ℕ) : ℤ := l.getD n 0

private def matAt (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  match rows, i with
  | [], _ => 0
  | r :: _, 0 => listAt r j
  | _ :: rs, k + 1 => matAt rs k j

private def qRows : List (List ℤ) :=
  [ [4608, 1344, 576, 1344, -504, -264, 0, -900, -264, 1392, -612, -303, 972, -612, 576],
    [1344, 4608, 960, -456, 2496, 2340, 900, 0, 864, 264, 3072, 1572, 396, 672, 240],
    [576, 960, 2304, -1848, -1380, -1920, 264, -864, 0, -483, -1440, 1200, -888, 240, -1164],
    [1344, -456, -1848, 4608, 2496, 2496, -816, -1548, -1047, 960, 840, 24, 1896, -1944, 1452],
    [-504, 2496, -1380, 2496, 4608, 4416, -216, -576, 312, 120, 4416, 1356, 1380, -284, 1620],
    [-264, 2340, -1920, 2496, 4416, 4608, -87, 132, 528, 552, 4596, 768, 1512, -24, 1892],
    [0, 900, 264, -816, -216, -87, 4608, 1344, 576, 372, -2400, -1980, 576, -1572, -2400],
    [-900, 0, -864, -1548, -576, 132, 1344, 4608, 960, 1656, 1824, -828, -540, 2496, -84],
    [-264, 864, 0, -1047, 312, 528, 576, 960, 2304, 180, 1308, -756, 480, 660, 1728],
    [1392, 264, -483, 960, 120, 552, 372, 1656, 180, 3120, 1140, 1260, 960, 876, 1152],
    [-612, 3072, -1440, 840, 4416, 4596, -2400, 1824, 1308, 1140, 9784, 3588, 84, 4416, 3660],
    [-303, 1572, 1200, 24, 1356, 768, -1980, -828, -756, 1260, 3588, 5432, -576, 2292, 768],
    [972, 396, -888, 1896, 1380, 1512, 576, -540, 480, 960, 84, -576, 2304, -1920, 1728],
    [-612, 672, 240, -1944, -284, -24, -1572, 2496, 660, 876, 4416, 2292, -1920, 4608, 768],
    [576, 240, -1164, 1452, 1620, 1892, -2400, -84, 1728, 1152, 3660, 768, 1728, 768, 4608] ]

private def uQRows : List (List ℤ) :=
  [ [34752, 10138, 4345, 10138, -3802, -1991, 0, -6789, -1991,
      10500, -4616, -2286, 7332, -4616, 4345],
    [0, 33240, 6246, -6688, 20844, 19061, 7098, 2071, 7421, -1121, 25635, 13094, 887, 6708, 568],
    [0, 0, 23363, -20833, -20349, -26269, 1065, -8985, -1614,
      -7073, -22152, 10389, -11564, 1758, -14020],
    [0, 0, 0, 25023, 16318, 10180, -5765, -20393, -9521, -385, -920, 13327, 7501, -15238, 1930],
    [0, 0, 0, 0, 8855, 5881, -10032, -7910, 4750, -4846, 19197, 7656, 1516, 5943, 12712],
    [0, 0, 0, 0, 0, 3483, -3573, -86, 5625, 9647, 6187, 11311, 1437, 6609, 8931],
    [0, 0, 0, 0, 0, 0, 31773, 4720, 3553, 3041, -18195, -13502, 6943, -14672, -14090],
    [0, 0, 0, 0, 0, 0, 0, 23997, 1475, 16021, 17259, 9614, -2718, 17959, 3646],
    [0, 0, 0, 0, 0, 0, 0, 0, 19555, -222, 621, -11375, 7704, -3475, 19803],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 16535, 1894, 15729, 6917, 808, 7430],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18836, 9847, -5244, 13698, 594],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5143, -618, 1772, 520],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12811, -8937, 9297],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2434, 701],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 344] ]

private def qMat : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j ↦ matAt qRows i.1 j.1
private def uQMat : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun i j ↦ matAt uQRows i.1 j.1
private def rQMat : Matrix (Fin 15) (Fin 15) ℤ := (512 : ℤ) ^ 2 • qMat - uQMatᵀ * uQMat

private lemma sum_fin_eq_foldl {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f i = Fin.foldl n (fun acc i ↦ acc + f i) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, Fin.foldl_succ_last, ih (fun i ↦ f i.castSucc)]

private lemma forall_fin₂_int_eq_of_all {m n : ℕ} (f g : Fin m → Fin n → ℤ)
    (h : (List.finRange m).all
      (fun i ↦ (List.finRange n).all (fun j ↦ decide (f i j = g i j))) = true) :
    ∀ i j, f i j = g i j := fun i j ↦ by
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa using List.all_eq_true.mp h1 j (List.mem_finRange j)

private lemma qMat_mulVec_nonneg (v : Fin 15 → ℝ) :
    0 ≤ dotProduct v ((qMat.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  refine dotProduct_mulVec_nonneg_of_sq_mul_eq_transpose_mul_add_diagDom
    (S := 512) (M := qMat) (B := uQMat) (R := rQMat) (by decide) ?_ ?_ ?_ v
  · simp [rQMat]
  · have hq : qMatᵀ = qMat := by
      ext i j; rw [Matrix.transpose_apply]
      exact forall_fin₂_int_eq_of_all (fun i j : Fin 15 ↦ qMat j i) qMat (by decide) i j
    rw [rQMat, Matrix.transpose_sub, Matrix.transpose_smul, hq, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro i
    simp only [rQMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, sum_fin_eq_foldl]
    fin_cases i <;> decide

private noncomputable def qVec : Fin 15 → MvPolynomial (Fin 3 ⊕ Fin 3) ℝ
  | 0 => X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inr 2)
  | 1 => X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inr 1)
  | 2 => X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inr 0)
  | 3 => X (Sum.inl 1) ^ 2 * X (Sum.inr 2) | 4 => X (Sum.inl 1) ^ 2 * X (Sum.inr 1)
  | 5 => X (Sum.inl 1) ^ 2 * X (Sum.inr 0)
  | 6 => X (Sum.inl 0) * X (Sum.inl 2) * X (Sum.inr 2)
  | 7 => X (Sum.inl 0) * X (Sum.inl 2) * X (Sum.inr 1)
  | 8 => X (Sum.inl 0) * X (Sum.inl 2) * X (Sum.inr 0)
  | 9 => X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 2)
  | 10 => X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 1)
  | 11 => X (Sum.inl 0) * X (Sum.inl 1) * X (Sum.inr 0)
  | 12 => X (Sum.inl 0) ^ 2 * X (Sum.inr 2) | 13 => X (Sum.inl 0) ^ 2 * X (Sum.inr 1)
  | 14 => X (Sum.inl 0) ^ 2 * X (Sum.inr 0)

private noncomputable def x4Exp : Fin 12 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 1 2 + Finsupp.single 2 2
  | 1 => Finsupp.single 1 3 + Finsupp.single 2 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 2
  | 3 => Finsupp.single 0 1 + Finsupp.single 1 2 + Finsupp.single 2 1
  | 4 => Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
  | 5 => Finsupp.single 1 4 | 6 => Finsupp.single 0 1 + Finsupp.single 1 3
  | 7 => Finsupp.single 0 2 + Finsupp.single 1 2 | 8 => Finsupp.single 0 2 + Finsupp.single 2 2
  | 9 => Finsupp.single 0 3 + Finsupp.single 2 1 | 10 => Finsupp.single 0 3 + Finsupp.single 1 1
  | 11 => Finsupp.single 0 4

private def leftIdx : Fin 6 → Fin 12 | 0 => 8 | 1 => 4 | 2 => 7 | 3 => 9 | 4 => 10 | 5 => 11
private def rightIdx : Fin 6 → Fin 12 | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 3 | 4 => 6 | 5 => 7

private def prodIdx : Fin 5 → Fin 5 → Fin 12
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4
  | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 3 | 1, 3 => 6 | 1, 4 => 7
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 8 | 2, 3 => 4 | 2, 4 => 9
  | 3, 0 => 3 | 3, 1 => 6 | 3, 2 => 4 | 3, 3 => 7 | 3, 4 => 10
  | 4, 0 => 4 | 4, 1 => 7 | 4, 2 => 9 | 4, 3 => 10 | 4, 4 => 11

private def yProdIdx : Fin 3 → Fin 3 → Fin 6
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 4 | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 5

private lemma deg2_mul_box (i : Fin 6) :
    (X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) *
      (monomial (deg2Exp i) 1).rename Sum.inl =
      (monomial (x4Exp (leftIdx i)) 1).rename Sum.inl +
        (monomial (x4Exp (rightIdx i)) 1).rename Sum.inl := by
  have h0 : (X (Sum.inl 0) ^ 2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) =
      (monomial (Finsupp.single 0 2) 1).rename Sum.inl := by
    simp [X, sq, rename_monomial, Finsupp.mapDomain_single, ← Finsupp.single_add]
  have h1 : (X (Sum.inl 1) ^ 2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) =
      (monomial (Finsupp.single 1 2) 1).rename Sum.inl := by
    simp [X, sq, rename_monomial, Finsupp.mapDomain_single, ← Finsupp.single_add]
  rw [h0, h1, add_mul, ← map_mul, ← map_mul, monomial_mul_monomial, monomial_mul_monomial, one_mul]
  congr 1
  · refine congrArg (fun d ↦ (monomial d (1 : ℝ)).rename Sum.inl) ?_
    ext x; fin_cases i <;> fin_cases x <;> simp [deg2Exp, x4Exp, leftIdx]
  · refine congrArg (fun d ↦ (monomial d (1 : ℝ)).rename Sum.inl) ?_
    ext x; fin_cases i <;> fin_cases x <;> simp [deg2Exp, x4Exp, rightIdx]

private noncomputable def uExp : Fin 5 → (Fin 3 →₀ ℕ)
  | 0 => deg2Exp 1 | 1 => deg2Exp 2 | 2 => deg2Exp 3 | 3 => deg2Exp 4 | 4 => deg2Exp 5

private noncomputable def vExp : Fin 3 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 2 1 | 1 => Finsupp.single 1 1 | 2 => Finsupp.single 0 1

private lemma qVec_eq_monomial (a : Fin 5) (b : Fin 3) :
    qVec (finProdFinEquiv (a, b)) =
      monomial ((uExp a).sumElim (vExp b)) 1 := by
  have h1 : ∀ i : Fin 3, (X (Sum.inl i) ^ 2 : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) =
      X (Sum.inl i) * X (Sum.inl i) := fun i ↦ sq _
  have hmul : ∀ (i₁ i₂ j : Fin 3),
      (X (Sum.inl i₁) : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ) * X (Sum.inl i₂) * X (Sum.inr j) =
        monomial ((Finsupp.single i₁ 1 + Finsupp.single i₂ 1).sumElim (Finsupp.single j 1)) 1 := by
    intro i₁ i₂ j
    simp only [X, monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ monomial d (1 : ℝ)) ?_
    ext (x | y) <;> simp [Finsupp.single_apply]
  have hpair : ∀ i : Fin 3, Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 :=
    fun i ↦ by
      ext x
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
  fin_cases a <;> fin_cases b <;>
    simp [finProdFinEquiv, qVec, uExp, vExp, deg2Exp, h1, hmul, hpair]

private lemma uExp_add_uExp (a c : Fin 5) :
    uExp a + uExp c = x4Exp (prodIdx a c) := by
  ext x; fin_cases a <;> fin_cases c <;> fin_cases x <;>
    simp [uExp, deg2Exp, x4Exp, prodIdx]

private lemma vExp_add_vExp (b d : Fin 3) :
    vExp b + vExp d = deg2Exp (yProdIdx b d) := by
  ext x; fin_cases b <;> fin_cases d <;> fin_cases x <;>
    simp [vExp, deg2Exp, yProdIdx]

private def lhsX4Y2 (j : Fin 6) (m : Fin 12) : ℤ :=
  ∑ i : Fin 6,
    ((if leftIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0) +
     (if rightIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0))

private def rhsX4Y2 (j : Fin 6) (m : Fin 12) : ℤ :=
  ∑ a : Fin 5, ∑ b : Fin 3, ∑ c : Fin 5, ∑ d : Fin 3,
    if yProdIdx b d = j ∧ prodIdx a c = m then
      matAt qRows (3 * a.1 + b.1) (3 * c.1 + d.1)
    else 0

private lemma lhsX4Y2_eq_rhsX4Y2 :
    ∀ j : Fin 6, ∀ m : Fin 12, lhsX4Y2 j m = rhsX4Y2 j m := by
  have hfold : ∀ j : Fin 6, ∀ m : Fin 12,
      Fin.foldl 6 (fun acc i ↦ acc +
        ((if leftIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0) +
         (if rightIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0))) 0 =
      Fin.foldl 5 (fun aAcc a ↦ aAcc + Fin.foldl 3 (fun bAcc b ↦ bAcc +
        Fin.foldl 5 (fun cAcc c ↦ cAcc + Fin.foldl 3 (fun dAcc d ↦ dAcc +
          if yProdIdx b d = j ∧ prodIdx a c = m then
            matAt qRows (3 * a.1 + b.1) (3 * c.1 + d.1)
          else 0) 0) 0) 0) 0 :=
    forall_fin₂_int_eq_of_all _ _ (by decide)
  intro j m
  simp only [lhsX4Y2, rhsX4Y2, sum_fin_eq_foldl]
  exact hfold j m

private lemma eq_sum_ite_univ {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (a : α) (f : α → M) : f a = ∑ x : α, if a = x then f x else 0 := by
  rw [Finset.sum_ite_eq]; simp

private lemma box_mul_symBiquadCounterexample_eq :
    C (384 : ℝ) * ((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) * symBiquadCounterexample) =
      ∑ p : Fin 15, ∑ q : Fin 15, C (qMat p q : ℝ) * qVec p * qVec q := by
  have hlhs : C (384 : ℝ) * ((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) * symBiquadCounterexample) =
      ∑ j : Fin 6, ∑ m : Fin 12,
        C (lhsX4Y2 j m : ℝ) * monomial ((x4Exp m).sumElim (deg2Exp j)) 1 := by
    rw [symBiquadCounterexample_eq_sum_monomial]
    let e : Fin 6 × Fin 6 ≃ Fin 36 := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    have hterm : ∀ i j : Fin 6,
        C (384 : ℝ) * ((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) *
          (C (bCoeffs (e (i, j)) : ℝ) * monomial (biquadExps (e (i, j))) 1)) =
        C ((384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ : ℤ) : ℝ) *
          (monomial ((x4Exp (leftIdx i)).sumElim (deg2Exp j)) 1 +
            monomial ((x4Exp (rightIdx i)).sumElim (deg2Exp j)) 1) := by
      intro i j
      have he : (e (i, j)).1 = 6 * i.1 + j.1 := Nat.add_comm _ _
      have hdiv : (⟨(e (i, j)).1 / 6, Nat.div_lt_of_lt_mul (e (i, j)).2⟩ : Fin 6) = i :=
        Fin.ext (by dsimp only; rw [he]; omega)
      have hmod : (⟨(e (i, j)).1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j :=
        Fin.ext (by dsimp only; rw [he]; omega)
      have hmon : monomial (biquadExps (e (i, j))) (1 : ℝ) =
          (monomial (deg2Exp i) 1).rename Sum.inl * (monomial (deg2Exp j) 1).rename Sum.inr := by
        rw [rename_monomial_sumElim, biquadExps, hdiv, hmod]
      have hbc : bCoeffs (e (i, j)) = bCoeffs ⟨6 * i.1 + j.1, by omega⟩ := by
        congr 1; exact Fin.ext he
      rw [hmon, hbc]
      calc C (384 : ℝ) * ((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) *
            (C (bCoeffs ⟨6 * i.1 + j.1, _⟩ : ℝ) *
              ((monomial (deg2Exp i) 1).rename Sum.inl *
                (monomial (deg2Exp j) 1).rename Sum.inr)))
          = C ((384 * bCoeffs ⟨6 * i.1 + j.1, _⟩ : ℤ) : ℝ) *
              (((X (Sum.inl 0) ^ 2 + X (Sum.inl 1) ^ 2) *
                (monomial (deg2Exp i) 1).rename Sum.inl) *
                (monomial (deg2Exp j) 1).rename Sum.inr) := by
              rw [Int.cast_mul, map_mul]; norm_num; ring
        _ = C ((384 * bCoeffs ⟨6 * i.1 + j.1, _⟩ : ℤ) : ℝ) *
              (monomial ((x4Exp (leftIdx i)).sumElim (deg2Exp j)) 1 +
                monomial ((x4Exp (rightIdx i)).sumElim (deg2Exp j)) 1) := by
              rw [deg2_mul_box, add_mul, rename_monomial_sumElim, rename_monomial_sumElim]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexpand : ∀ i : Fin 6,
        C ((384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ : ℤ) : ℝ) *
          (monomial ((x4Exp (leftIdx i)).sumElim (deg2Exp j)) 1 +
            monomial ((x4Exp (rightIdx i)).sumElim (deg2Exp j)) 1) =
        ∑ m : Fin 12,
          C (((if leftIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0) +
              (if rightIdx i = m then 384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ else 0) : ℤ) : ℝ) *
            monomial ((x4Exp m).sumElim (deg2Exp j)) 1 := fun i ↦ by
      rw [mul_add, eq_sum_ite_univ (leftIdx i)
          (fun m ↦ C ((384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ : ℤ) : ℝ) *
            monomial ((x4Exp m).sumElim (deg2Exp j)) 1),
        eq_sum_ite_univ (rightIdx i)
          (fun m ↦ C ((384 * bCoeffs ⟨6 * i.1 + j.1, by omega⟩ : ℤ) : ℝ) *
            monomial ((x4Exp m).sumElim (deg2Exp j)) 1),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [add_mul]
    simp_rw [hexpand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [lhsX4Y2, Int.cast_sum, map_sum, ← Finset.sum_mul]
  have hrhs : (∑ p : Fin 15, ∑ q : Fin 15, C (qMat p q : ℝ) * qVec p * qVec q) =
      ∑ j : Fin 6, ∑ m : Fin 12,
        C (rhsX4Y2 j m : ℝ) * monomial ((x4Exp m).sumElim (deg2Exp j)) 1 := by
    let e15 : Fin 5 × Fin 3 ≃ Fin 15 := finProdFinEquiv
    rw [← Equiv.sum_comp e15]
    simp_rw [← Equiv.sum_comp e15, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin 5) (b : Fin 3) (c : Fin 5) (d : Fin 3),
        C (qMat (e15 (a, b)) (e15 (c, d)) : ℝ) * qVec (e15 (a, b)) * qVec (e15 (c, d)) =
          ∑ j : Fin 6, ∑ m : Fin 12,
            C ((if yProdIdx b d = j ∧ prodIdx a c = m then
              matAt qRows (3 * a.1 + b.1) (3 * c.1 + d.1) else 0 : ℤ) : ℝ) *
              monomial ((x4Exp m).sumElim (deg2Exp j)) 1 := fun a b c d ↦ by
      have hp : (e15 (a, b)).1 = 3 * a.1 + b.1 := Nat.add_comm _ _
      have hq : (e15 (c, d)).1 = 3 * c.1 + d.1 := Nat.add_comm _ _
      rw [qVec_eq_monomial a b, qVec_eq_monomial c d, mul_assoc, monomial_mul_monomial, mul_one,
        ← Finsupp.sumElim_add, uExp_add_uExp, vExp_add_vExp]
      simp only [qMat, Matrix.of_apply, hp, hq]
      rw [eq_sum_ite_univ (yProdIdx b d) (fun j ↦
          C ((matAt qRows (3 * a.1 + b.1) (3 * c.1 + d.1) : ℤ) : ℝ) *
            monomial ((x4Exp (prodIdx a c)).sumElim (deg2Exp j)) 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eq_sum_ite_univ (prodIdx a c) (fun m ↦ if yProdIdx b d = j then
          C ((matAt qRows (3 * a.1 + b.1) (3 * c.1 + d.1) : ℤ) : ℝ) *
            monomial ((x4Exp m).sumElim (deg2Exp j)) 1 else 0)]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp_all
    simp_rw [hterm]
    simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 6)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 12)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [rhsX4Y2, Int.cast_sum, map_sum, ← Finset.sum_mul]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    rw [lhsX4Y2_eq_rhsX4Y2 j m]

private lemma continuous_eval_sumElim_fst (p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ)
    (x₁ x₂ : ℝ) (y : Fin 3 → ℝ) :
    Continuous fun t : ℝ ↦ eval (Sum.elim ![t, x₁, x₂] y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ v hp =>
    simp only [map_mul, eval_X]
    refine hp.mul ?_
    rcases v with i | _
    · fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
    · exact continuous_const

/-- `symBiquadCounterexample` is globally nonnegative on `ℝ³ × ℝ³`. -/
theorem eval_symBiquadCounterexample_nonneg (x y : Fin 3 → ℝ) :
    0 ≤ eval (Sum.elim x y) symBiquadCounterexample := by
  have hpos_mul : ∀ x' : Fin 3 → ℝ,
      0 ≤ 384 * (x' 0 ^ 2 + x' 1 ^ 2) * eval (Sum.elim x' y) symBiquadCounterexample := by
    intro x'
    have hid := congrArg (eval (Sum.elim x' y)) box_mul_symBiquadCounterexample_eq
    simp only [map_sum, map_mul, map_add, map_pow, eval_C, eval_X, Sum.elim_inl] at hid
    have hmul : 384 * (x' 0 ^ 2 + x' 1 ^ 2) * eval (Sum.elim x' y) symBiquadCounterexample =
        dotProduct (fun p ↦ eval (Sum.elim x' y) (qVec p))
          ((qMat.map (Int.cast : ℤ → ℝ)) *ᵥ fun p ↦ eval (Sum.elim x' y) (qVec p)) := by
      rw [mul_assoc, hid]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; ring
    rw [hmul]; exact qMat_mulVec_nonneg _
  have hnonzero : ∀ x' : Fin 3 → ℝ, x' 0 ^ 2 + x' 1 ^ 2 ≠ 0 →
      0 ≤ eval (Sum.elim x' y) symBiquadCounterexample := fun x' hne ↦ by
    have hpos : 0 < 384 * (x' 0 ^ 2 + x' 1 ^ 2) :=
      mul_pos (by norm_num) (lt_of_le_of_ne (by positivity) hne.symm)
    exact nonneg_of_mul_nonneg_right (hpos_mul x') hpos
  by_cases h01 : x 0 ^ 2 + x 1 ^ 2 = 0
  · have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hxε0 : ![0, x 1, x 2] = x := by ext i; fin_cases i <;> simp [hx0]
    have hcont : Continuous fun t : ℝ ↦ eval (Sum.elim ![t, x 1, x 2] y) symBiquadCounterexample :=
      continuous_eval_sumElim_fst symBiquadCounterexample (x 1) (x 2) y
    have htend : Filter.Tendsto (fun t : ℝ ↦
        eval (Sum.elim ![t, x 1, x 2] y) symBiquadCounterexample)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (eval (Sum.elim x y) symBiquadCounterexample)) := by
      have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hxε0] at ht
    refine ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have htpos : (0 : ℝ) < t := ht
    refine hnonzero ![t, x 1, x 2] ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
  · exact hnonzero x h01

/-- Evaluating `dualFunctional` on `symBiquadCounterexample` gives `-37 < 0`. -/
theorem dualFunctional_symBiquadCounterexample :
    dualFunctional symBiquadCounterexample = -37 := by
  rw [dualFunctional_apply, symBiquadCounterexample_eq_sum_monomial]
  have hcoeff : ∀ k : Fin 36,
      (∑ m : Fin 36, C (bCoeffs m : ℝ) * monomial (biquadExps m) 1).coeff (biquadExps k) =
        (bCoeffs k : ℝ) := fun k ↦ by
    rw [coeff_sum]; simp_rw [C_mul_monomial, mul_one, coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [show biquadExps m ≠ biquadExps k from fun h ↦ hmk (biquadExps_inj h)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hcoeff]
  have hdot : (∑ k : Fin 36, dualCoeffs k * bCoeffs k) = -37 := by
    simp only [sum_fin_eq_foldl]; decide
  simpa using congrArg (Int.cast : ℤ → ℝ) hdot

private def cTildeRows : List (List ℤ) :=
  [ [61, 0, -48, 0, -15, -7, -48, -7, 34],
    [0, 64, 35, -15, -37, -1, -7, -5, 1],
    [-48, 35, 66, -7, -1, -1, 34, 1, -23],
    [0, -15, -7, 64, -37, -5, 35, -1, 1],
    [-15, -37, -1, -37, 96, -15, -1, -15, 12],
    [-7, -1, -1, -5, -15, 18, 1, 12, -18],
    [-48, -7, 34, 35, -1, 1, 66, -1, -23],
    [-7, -5, 1, -1, -15, 12, -1, 18, -18],
    [34, 1, -23, 1, 12, -18, -23, -18, 37] ]

private def uCTildeRows : List (List ℤ) :=
  [ [998, 0, -788, 0, -246, -115, -788, -115, 558],
    [0, 1022, 561, -240, -593, -16, -112, -80, 16],
    [0, 0, 378, 53, 323, -259, -2, -77, 143],
    [0, 0, 0, 992, -772, -73, 551, -32, 13],
    [0, 0, 0, 0, 676, -378, 221, -475, 454],
    [0, 0, 0, 0, 0, 250, 187, -79, -83],
    [0, 0, 0, 0, 0, 0, 240, 87, -111],
    [0, 0, 0, 0, 0, 0, 0, 160, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 212] ]

private def cTildeMat : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j ↦ matAt cTildeRows i.1 j.1
private def uCTildeMat : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j ↦ matAt uCTildeRows i.1 j.1
private def rCTildeMat : Matrix (Fin 9) (Fin 9) ℤ :=
  (128 : ℤ) ^ 2 • cTildeMat - uCTildeMatᵀ * uCTildeMat

private lemma cTildeMat_mulVec_nonneg (v : Fin 9 → ℝ) :
    0 ≤ dotProduct v ((cTildeMat.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  refine dotProduct_mulVec_nonneg_of_sq_mul_eq_transpose_mul_add_diagDom
    (S := 128) (M := cTildeMat) (B := uCTildeMat) (R := rCTildeMat) (by decide) ?_ ?_ ?_ v
  · simp [rCTildeMat]
  · have hc : cTildeMatᵀ = cTildeMat := by
      ext i j; rw [Matrix.transpose_apply]
      exact forall_fin₂_int_eq_of_all (fun i j : Fin 9 ↦ cTildeMat j i) cTildeMat (by decide) i j
    rw [rCTildeMat, Matrix.transpose_sub, Matrix.transpose_smul, hc, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro i
    simp only [rCTildeMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, sum_fin_eq_foldl]
    fin_cases i <;> decide

private def pairIdx (a b : Fin 3) : Fin 6 :=
  match a, b with
  | 2, 2 => 0 | 1, 2 => 1 | 2, 1 => 1 | 1, 1 => 2
  | 0, 2 => 3 | 2, 0 => 3 | 0, 1 => 4 | 1, 0 => 4 | 0, 0 => 5

private lemma single_add_single_eq_deg2Exp (a b : Fin 3) :
    Finsupp.single a 1 + Finsupp.single b 1 = deg2Exp (pairIdx a b) := by
  ext x; fin_cases a <;> fin_cases b <;> fin_cases x <;>
    simp [pairIdx, deg2Exp]

private noncomputable def segre9 (a : Fin 9) : Fin 3 ⊕ Fin 3 →₀ ℕ :=
  segreExponent (⟨a.1 / 3, Nat.div_lt_of_lt_mul a.2⟩, ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩)

private def idx99 (a b : Fin 9) : Fin 36 :=
  let i₁ : Fin 3 := ⟨a.1 / 3, Nat.div_lt_of_lt_mul a.2⟩
  let j₁ : Fin 3 := ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩
  let i₂ : Fin 3 := ⟨b.1 / 3, Nat.div_lt_of_lt_mul b.2⟩
  let j₂ : Fin 3 := ⟨b.1 % 3, Nat.mod_lt _ (by decide)⟩
  ⟨6 * (pairIdx i₁ i₂).1 + (pairIdx j₁ j₂).1, by omega⟩

private lemma segre9_add_segre9 (a b : Fin 9) :
    segre9 a + segre9 b = biquadExps (idx99 a b) := by
  let i₁ : Fin 3 := ⟨a.1 / 3, Nat.div_lt_of_lt_mul a.2⟩
  let j₁ : Fin 3 := ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩
  let i₂ : Fin 3 := ⟨b.1 / 3, Nat.div_lt_of_lt_mul b.2⟩
  let j₂ : Fin 3 := ⟨b.1 % 3, Nat.mod_lt _ (by decide)⟩
  have hsum : segre9 a + segre9 b = (Finsupp.single i₁ 1 + Finsupp.single i₂ 1).sumElim
      (Finsupp.single j₁ 1 + Finsupp.single j₂ 1) := by
    ext (i | j) <;> simp [segre9, segreExponent_def, i₁, i₂, j₁, j₂]
  have hdiv : (⟨(idx99 a b).1 / 6, Nat.div_lt_of_lt_mul (idx99 a b).2⟩ : Fin 6) =
      pairIdx i₁ i₂ := Fin.ext (by dsimp [idx99, i₁, i₂, j₁, j₂]; omega)
  have hmod : (⟨(idx99 a b).1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
      pairIdx j₁ j₂ := Fin.ext (by dsimp [idx99, i₁, i₂, j₁, j₂]; omega)
  rw [hsum, single_add_single_eq_deg2Exp, single_add_single_eq_deg2Exp, biquadExps, hdiv, hmod]

private lemma dualCoeffs_idx99 : ∀ a b : Fin 9, dualCoeffs (idx99 a b) = cTildeMat a b :=
  forall_fin₂_int_eq_of_all (fun a b ↦ dualCoeffs (idx99 a b)) cTildeMat (by decide)

/-- The separating dual functional `dualFunctional` is nonnegative on the square of every
`(1, 1)`-bihomogeneous polynomial `g`. -/
theorem dualFunctional_sq_nonneg_of_isBihomogeneous_one_one {g : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ}
    (hg : IsBihomogeneous 1 1 g) :
    0 ≤ dualFunctional (g ^ 2) := by
  let w : Fin 9 → ℝ := fun a ↦ g.coeff (segre9 a)
  have hg_sum : g = ∑ a : Fin 9, C (w a) * monomial (segre9 a) 1 := by
    rw [eq_sum_segreExponent_of_isBihomogeneous_one_one hg]
    let e9 : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e9]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have he9 : (e9 p).1 = 3 * p.1.1 + p.2.1 := Nat.add_comm _ _
    have hs : segre9 (e9 p) = segreExponent p := by
      simp only [segre9]; congr 1
      apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [he9] <;> omega
    dsimp only [w]
    rw [mul_assoc, ← segreGen_def, segreGen_eq_monomial, C_mul_monomial, mul_one,
      C_mul_monomial, mul_one, hs]
  have hsq : g ^ 2 = ∑ a : Fin 9, ∑ b : Fin 9,
      C (w a * w b) * monomial (biquadExps (idx99 a b)) 1 := by
    conv_lhs => rw [hg_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [C_mul_monomial, C_mul_monomial, mul_one, mul_one, monomial_mul_monomial,
      segre9_add_segre9, C_mul_monomial, mul_one]
  have hdual_mon : ∀ m : Fin 36,
      dualFunctional (monomial (biquadExps m) 1) = (dualCoeffs m : ℝ) := fun m ↦ by
    rw [dualFunctional_apply]; simp_rw [coeff_monomial]; rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [show biquadExps m ≠ biquadExps k from fun h ↦ hk (biquadExps_inj h).symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hval : dualFunctional (g ^ 2) =
      dotProduct w ((cTildeMat.map (Int.cast : ℤ → ℝ)) *ᵥ w) := by
    rw [hsq, map_sum]
    simp_rw [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul, hdual_mon, dualCoeffs_idx99]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hval]; exact cTildeMat_mulVec_nonneg w

/-- `symBiquadCounterexample` is not a `(1, 1)`-bidegree sum of squares. -/
theorem not_isBidegreeSOS_symBiquadCounterexample :
    ¬ IsBidegreeSOS 1 1 symBiquadCounterexample := by
  rintro ⟨r, g, hg, hsum⟩
  have hnonneg : 0 ≤ dualFunctional symBiquadCounterexample := by
    rw [hsum, map_sum]
    exact Finset.sum_nonneg fun k _ ↦ dualFunctional_sq_nonneg_of_isBihomogeneous_one_one (hg k)
  rw [dualFunctional_symBiquadCounterexample] at hnonneg; linarith

/-- `symBiquadCounterexample` is not a sum of squares in `MvPolynomial (Fin 3 ⊕ Fin 3) ℝ`. -/
theorem not_isSumSq_symBiquadCounterexample : ¬ IsSumSq symBiquadCounterexample := fun h ↦
  not_isBidegreeSOS_symBiquadCounterexample
    (isBidegreeSOS_iff_isBihomogeneous_and_isSumSq.mpr ⟨isBiquadratic_symBiquadCounterexample, h⟩)

private lemma eval_pderiv_one_pderiv_one_monomial (e : Fin 3 →₀ ℕ) :
    eval ![1, 0, 0] (pderiv 1 (pderiv 1 (monomial e (1 : ℝ)))) =
      if e 1 = 2 ∧ e 2 = 0 then 2 else 0 := by
  rw [pderiv_monomial, pderiv_monomial, eval_monomial, one_mul]
  have hprod : (e - Finsupp.single 1 1 - Finsupp.single 1 1).prod (fun i k ↦ (![1, 0, 0] i) ^ k) =
      if e 1 - 1 - 1 = 0 ∧ e 2 = 0 then (1 : ℝ) else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul,
      Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h12, ↓reduceIte]
    by_cases h1 : e 1 - 1 - 1 = 0 <;> by_cases h2 : e 2 = 0 <;> simp [h1, h2]
  rw [hprod]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
  by_cases h2 : e 1 = 2 ∧ e 2 = 0
  · simp [h2.1, h2.2]
  · by_cases ha : e 1 - 1 - 1 = 0 ∧ e 2 = 0
    · obtain ⟨ha1, ha2⟩ := ha
      rcases (by omega : e 1 = 0 ∨ e 1 = 1) with h1 | h1 <;> simp [h1]
    · simp [ha, h2]

private def deg2ExpTable (i : Fin 6) (a : Fin 3) : ℕ :=
  ([[0, 0, 2], [0, 1, 1], [0, 2, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]].getD i.1 []).getD a.1 0

private lemma deg2Exp_apply_eq_table (i : Fin 6) (a : Fin 3) :
    deg2Exp i a = deg2ExpTable i a := by
  fin_cases i <;> fin_cases a <;> simp [deg2Exp, deg2ExpTable]

/-- `symBiquadCounterexample` does not lie in the Hessian quartic subspace. -/
theorem symBiquadCounterexample_not_mem_hessianQuarticSubmodule :
    symBiquadCounterexample ∉ hessianQuarticSubmodule (Fin 3) ℝ := by
  intro hmem
  obtain ⟨p, hp, hpeq⟩ := (mem_hessianQuarticSubmodule_iff symBiquadCounterexample).mp hmem
  have hhess : hessianForm ((12⁻¹ : ℝ) • diagonalRestrictAlgHom (Fin 3) ℝ symBiquadCounterexample) =
      symBiquadCounterexample := by rw [← hpeq, euler_hessian_recovery hp]
  have hev := congrArg (eval (Sum.elim ![1, 0, 0] ![0, 1, 0])) hhess
  rw [eval_hessianForm, eval_symBiquadCounterexample] at hev
  have hlhs : (∑ i : Fin 3, ∑ j : Fin 3,
      eval ![1, 0, 0] (pderiv i (pderiv j ((12⁻¹ : ℝ) •
        diagonalRestrictAlgHom (Fin 3) ℝ symBiquadCounterexample))) *
        ![0, 1, 0] i * ![0, 1, 0] j) =
      (12⁻¹ : ℝ) * eval ![1, 0, 0] (pderiv 1 (pderiv 1
        (diagonalRestrictAlgHom (Fin 3) ℝ symBiquadCounterexample))) := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add,
      mul_one]
    rw [smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, map_mul, eval_C]
  rw [hlhs] at hev
  have hdiag : diagonalRestrictAlgHom (Fin 3) ℝ symBiquadCounterexample =
      ∑ k : Fin 36, C (bCoeffs k : ℝ) *
        monomial (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
          deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 1 := by
    rw [symBiquadCounterexample_eq_sum_monomial, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diagonalRestrictAlgHom_def, map_mul, rename_C, biquadExps, ← rename_monomial_sumElim,
      map_mul, rename_rename, rename_rename]
    change C (bCoeffs k : ℝ) * ((monomial _ 1).rename id * (monomial _ 1).rename id) = _
    simp only [rename_id, AlgHom.id_apply, monomial_mul_monomial, mul_one]
  have hpderiv : eval ![1, 0, 0] (pderiv 1 (pderiv 1
      (diagonalRestrictAlgHom (Fin 3) ℝ symBiquadCounterexample))) = 110 := by
    rw [hdiag, map_sum, map_sum, map_sum]
    have hterm : ∀ k : Fin 36, eval ![1, 0, 0] (pderiv 1 (pderiv 1 (C (bCoeffs k : ℝ) *
          monomial (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
            deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 1))) =
        ((if (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
            deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 1 = 2 ∧
            (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
            deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 2 = 0
          then 2 * bCoeffs k else 0 : ℤ) : ℝ) := fun k ↦ by
      rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, eval_pderiv_one_pderiv_one_monomial]
      split_ifs with h
      · simp only [Int.cast_mul, Int.cast_ofNat]; ring
      · simp only [Int.cast_zero, mul_zero]
    simp_rw [hterm]
    have hval : (∑ k : Fin 36,
        if (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
            deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 1 = 2 ∧
            (deg2Exp ⟨k.1 / 6, Nat.div_lt_of_lt_mul k.2⟩ +
            deg2Exp ⟨k.1 % 6, Nat.mod_lt _ (by decide)⟩) 2 = 0
        then 2 * bCoeffs k else 0) = 110 := by
      simp only [Finsupp.coe_add, Pi.add_apply, deg2Exp_apply_eq_table, sum_fin_eq_foldl]; decide
    simpa using congrArg (Int.cast : ℤ → ℝ) hval
  rw [hpderiv] at hev; norm_num at hev

/-- **Existence of symmetric nonnegative non-SOS ternary biquadratic forms**: there exists a
symmetric ternary biquadratic form that is globally nonnegative on `ℝ³ × ℝ³`, is neither a sum
of squares nor a `(1, 1)`-bidegree sum of squares, and does not lie in the Hessian quartic
subspace. -/
theorem exists_symBiquadratic_nonneg_not_isSumSq :
    ∃ b : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ,
      IsSymBiquadratic b ∧
      (∀ x y : Fin 3 → ℝ, 0 ≤ eval (Sum.elim x y) b) ∧
      ¬ IsSumSq b ∧
      ¬ IsBidegreeSOS 1 1 b ∧
      b ∉ hessianQuarticSubmodule (Fin 3) ℝ :=
  ⟨symBiquadCounterexample,
    isSymBiquadratic_symBiquadCounterexample,
    eval_symBiquadCounterexample_nonneg,
    not_isSumSq_symBiquadCounterexample,
    not_isBidegreeSOS_symBiquadCounterexample,
    symBiquadCounterexample_not_mem_hessianQuarticSubmodule⟩

end SymmetricCounterexample

end Papers.arxiv_2404_14440
