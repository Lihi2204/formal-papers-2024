module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Theory of general theta
   relations, addition formulas, and theta constants identities", arXiv:2412.06076 (v1),
   https://arxiv.org/abs/2412.06076. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06076.ThetaRelations

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ternary Addition Formulas, Theta Constants Identities, and Genus-2 Witnesses

This module formalizes Section 3 of Kiyoshi Sogo's paper *Theory of general theta relations,
addition formulas, and theta constants identities* (`arXiv:2412.06076v1`) under standard Lean
axioms, together with concrete genus-`2` joint non-vacuity and non-vanishing witnesses:

1. **Explicit `n = 3` Coordinate Transformation (`eq. (3.3)`)**: `reflectionAction_three_explicit`
   computes the `S_3` action on `Fin 3 → M` over `ℂ`.
2. **Repaired `n = 3` Addition Formulas (Section 3.1)**:
   - Arbitrary genus `g`: `ternary_addition_formula_arbitrary_genus` specializes
     `odd_zero_char_theta_relation` to `n = 3` (`λ = 3`, phase coefficient `3(3 - 1)/2 = 3`).
   - Genus `1` (`eq. (3.4)`, repaired `ω ↔ ω^2`):
     `ternary_addition_formula_genus_one` and its diagonal specialization
     `ternary_theta_functions_identity` (`eq. (3.6)`).
   - Genus `2` (`eq. (3.5)`): `card_ternary_genus_two_chars` (81 terms),
     `ternary_genus_two_coeff_mem` (coefficients in `{1, ω, ω^2}`), and
     `ternary_addition_formula_genus_two`.
3. **Theta Constants Identities (Section 3.2)**:
   - `ternary_theta_constants_nine_term` (`eq. (3.8)`) and the reduced four-term identity
     `ternary_theta_constants_identity` (`eq. (3.14)`, repaired `ω ↔ ω^2`) obtained via the
     cubic theta-constant symmetries from `ThetaConstants.lean`.
   - Jacobi's quartic theta-constants identities (`eq. (3.15)`):
     `jacobi_quartic_theta_constants_identity` and
     `jacobi_quartic_half_theta_constants_identity`.
4. **Higher-Genus Joint Non-Vacuity Witnesses**:
   - `nonDiagGenusTwoPeriod` and `isSiegelUpperHalf_nonDiagGenusTwoPeriod`: non-diagonal matrix
     `[[2i, i], [i, 2i]]` in `𝔖_2`.
   - `genus_two_ternary_lhs_ne_zero`: non-vanishing of the genus-`2` ternary left-hand side at
     `τ = i I_2` and `z = 0`.

All definitions and theorems in this module hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_06076.reflectionAction_three_explicit`
- `Papers.arxiv_2412_06076.ternary_addition_formula_arbitrary_genus`
- `Papers.arxiv_2412_06076.ternary_addition_formula_genus_one`
- `Papers.arxiv_2412_06076.card_ternary_genus_two_chars`,
  `Papers.arxiv_2412_06076.ternary_genus_two_coeff_mem`,
  `Papers.arxiv_2412_06076.ternary_addition_formula_genus_two`
- `Papers.arxiv_2412_06076.ternary_theta_functions_identity`
- `Papers.arxiv_2412_06076.ternary_theta_constants_nine_term`,
  `Papers.arxiv_2412_06076.ternary_theta_constants_identity`
- `Papers.arxiv_2412_06076.jacobi_quartic_theta_constants_identity`,
  `Papers.arxiv_2412_06076.jacobi_quartic_half_theta_constants_identity`
- `Papers.arxiv_2412_06076.nonDiagGenusTwoPeriod`,
  `Papers.arxiv_2412_06076.isSiegelUpperHalf_nonDiagGenusTwoPeriod`,
  `Papers.arxiv_2412_06076.genus_two_ternary_lhs_ne_zero`

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  - Section 3.1, lines 520–583 (`eqs. (3.1)–(3.6)`):
    `reflectionAction_three_explicit`, `ternary_addition_formula_arbitrary_genus`,
    `ternary_addition_formula_genus_one`, `card_ternary_genus_two_chars`,
    `ternary_genus_two_coeff_mem`, `ternary_addition_formula_genus_two`,
    `ternary_theta_functions_identity`.
  - Section 3.2, lines 595–662 (`eqs. (3.8)`, `(3.14)`, `(3.15)`):
    `ternary_theta_constants_nine_term`, `ternary_theta_constants_identity`,
    `jacobi_quartic_theta_constants_identity`, `jacobi_quartic_half_theta_constants_identity`.

## Formalization notes

- In `main.tex` lines 523, 552–553, 577–578, 602–606, and
  650–652 (`eqs. (3.1)`, `(3.4)`, `(3.6)`, `(3.8)`, and `(3.14)`), Sogo prints
  phase factor `e[-3 a' · a'']`, swapping `ω` and `ω^2`. As established in
  `odd_zero_char_theta_relation` (`Papers/arxiv_2412_06076/ThetaRelations.lean`), the true
  phase factor for `n = 3` is `e[3 a' · a'']`, assigning `ω` to the `(1/3, 1/3)` and `(2/3, 2/3)`
  terms and `ω^2` to the `(1/3, 2/3)` and `(2/3, 1/3)` terms. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators Matrix

/-! ### Explicit `n = 3` Coordinate Transformation (`eq. (3.3)`) -/

section ReflectionThree

/-- Explicit coordinate formulas for the `n = 3` Smith–Sogo reflection action (`eq. (3.3)`):
`y_0 = (-x_0 + 2 x_1 + 2 x_2) / 3`, `y_1 = (2 x_0 - x_1 + 2 x_2) / 3`, and
`y_2 = (2 x_0 + 2 x_1 - x_2) / 3`. -/
theorem reflectionAction_three_explicit {M : Type*} [AddCommGroup M] [Module ℂ M]
    (x : Fin 3 → M) :
    reflectionAction ℂ 3 x 0 =
        (1 / 3 : ℂ) • (-x 0 + (2 : ℂ) • x 1 + (2 : ℂ) • x 2) ∧
      reflectionAction ℂ 3 x 1 =
        (1 / 3 : ℂ) • ((2 : ℂ) • x 0 - x 1 + (2 : ℂ) • x 2) ∧
      reflectionAction ℂ 3 x 2 =
        (1 / 3 : ℂ) • ((2 : ℂ) • x 0 + (2 : ℂ) • x 1 - x 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [reflectionAction_apply, Fin.sum_univ_three]
      module

end ReflectionThree

/-! ### Repaired Section 3.1 `n = 3` Addition Formulas -/

section TernaryAdditionFormulas

private lemma cubeRootOmega_pow_nat (k : ℕ) :
    cubeRootOmega ^ k = cexpTwoPiI ((k : ℂ) / 3) := by
  rw [cubeRootOmega_def, cexpTwoPiI_apply, cexpTwoPiI_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma cexpTwoPiI_three_mul_complexDot_ratCharVec {g : ℕ}
    (m' m'' : Fin g → ZMod 3) :
    cexpTwoPiI
        ((3 : ℂ) * AlgebraicGeometry.complexDot g (ratCharVec 3 m') (ratCharVec 3 m'')) =
      cubeRootOmega ^ ((∑ i : Fin g, m' i * m'' i).val) := by
  let N : ℕ := ∑ i : Fin g, (m' i).val * (m'' i).val
  have hexp :
      (3 : ℂ) * AlgebraicGeometry.complexDot g (ratCharVec 3 m') (ratCharVec 3 m'') =
        (N : ℂ) / 3 := by
    simp only [AlgebraicGeometry.complexDot_apply, ratCharVec_apply, N, Nat.cast_sum,
      Nat.cast_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hzmod : (N : ZMod 3) = ∑ i : Fin g, m' i * m'' i := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hval : (∑ i : Fin g, m' i * m'' i).val = N % 3 := by
    rw [← hzmod, ZMod.val_natCast]
  have hdiv : N = 3 * (N / 3) + (∑ i : Fin g, m' i * m'' i).val := by
    rw [hval, Nat.div_add_mod]
  have hsplit : (N : ℂ) / 3 =
      (((∑ i : Fin g, m' i * m'' i).val : ℂ) / 3) + (((N / 3 : ℕ) : ℤ) : ℂ) := by
    have hdivC :
        (N : ℂ) = 3 * ((N / 3 : ℕ) : ℂ) + ((∑ i : Fin g, m' i * m'' i).val : ℂ) := by
      exact_mod_cast hdiv
    rw [hdivC, Int.cast_natCast]
    ring
  rw [hexp, hsplit, cexpTwoPiI_add_int, cubeRootOmega_pow_nat]

private def zmod3EquivCycleThree : ZMod 3 ≃ ZMod (cycleNumber 3) where
  toFun a := (a.val : ZMod (cycleNumber 3))
  invFun b := (b.val : ZMod 3)
  left_inv a := by
    have h3 : cycleNumber 3 = 3 := cycleNumber_table.1
    dsimp only
    rw [ZMod.val_natCast_of_lt (h3.symm ▸ ZMod.val_lt a), ZMod.natCast_zmod_val]
  right_inv b := by
    have h3 : cycleNumber 3 = 3 := cycleNumber_table.1
    have hlt : b.val < 3 := lt_of_lt_of_eq (ZMod.val_lt b) h3
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

private lemma ratCharVec_zmod3EquivCycleThree {g : ℕ} (m : Fin g → ZMod 3) :
    ratCharVec (cycleNumber 3) (fun i ↦ zmod3EquivCycleThree (m i)) = ratCharVec 3 m := by
  have h3 : cycleNumber 3 = 3 := cycleNumber_table.1
  ext i
  rw [ratCharVec_apply, ratCharVec_apply]
  have hlt : (m i).val < cycleNumber 3 := h3.symm ▸ ZMod.val_lt (m i)
  change (((m i).val : ZMod (cycleNumber 3)).val : ℂ) / (cycleNumber 3 : ℂ) = ((m i).val : ℂ) / 3
  rw [ZMod.val_natCast_of_lt hlt, h3, Nat.cast_ofNat]

/-- Repaired arbitrary-genus `n = 3` addition formula (`eq. (3.1)`), obtained by specializing
`odd_zero_char_theta_relation` to `n = 3` (`λ = 3`, phase coefficient `3(3 - 1)/2 = 3`). -/
theorem ternary_addition_formula_arbitrary_genus {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSiegelUpperHalf)
    (x : Fin 3 → Fin g → ℂ) :
    (3 : ℂ) ^ g *
        ∏ j : Fin 3,
          AlgebraicGeometry.thetaChar g τ
            (AlgebraicGeometry.riemannTheta g τ) 0 0 (x j) =
      ∑ m'' : Fin g → ZMod 3,
        ∑ m' : Fin g → ZMod 3,
          cexpTwoPiI
              ((3 : ℂ) * AlgebraicGeometry.complexDot g
                (ratCharVec 3 m') (ratCharVec 3 m'')) *
            ∏ j : Fin 3,
              AlgebraicGeometry.thetaChar g τ
                (AlgebraicGeometry.riemannTheta g τ)
                (ratCharVec 3 m') (ratCharVec 3 m'')
                (reflectionAction ℂ 3 x j) := by
  have hrel := odd_zero_char_theta_relation (by decide : Odd 3) hτ x
  have hcoeff : ((3 * (3 - 1) / 2 : ℕ) : ℂ) = (3 : ℂ) := by norm_num
  have h3 : (cycleNumber 3 : ℂ) = (3 : ℂ) := by exact_mod_cast cycleNumber_table.1
  rw [hcoeff, h3] at hrel
  let e : (Fin g → ZMod 3) ≃ (Fin g → ZMod (cycleNumber 3)) :=
    Equiv.piCongrRight fun _ ↦ zmod3EquivCycleThree
  have he : ∀ m : Fin g → ZMod 3, e m = fun i ↦ zmod3EquivCycleThree (m i) := fun _ ↦ rfl
  rw [hrel, ← e.sum_comp]
  refine Finset.sum_congr rfl fun m'' _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [he m', he m'', ratCharVec_zmod3EquivCycleThree, ratCharVec_zmod3EquivCycleThree]

private def zmod3EquivFin1 : ZMod 3 ≃ (Fin 1 → ZMod 3) where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i; rfl

private lemma ratCharVec_zmod3EquivFin1 (a : ZMod 3) :
    ratCharVec 3 (zmod3EquivFin1 a) = fun _ ↦ (a.val : ℂ) / 3 := by
  ext i
  rw [ratCharVec_apply]
  rfl

/-- Repaired genus-`1` nine-term ternary addition formula (`eq. (3.4)`, with
corrected `ω ↔ ω^2` phases on `(1/3, 1/3)`, `(1/3, 2/3)`, `(2/3, 1/3)`, and `(2/3, 2/3)`). -/
theorem ternary_addition_formula_genus_one {τ : ℂ} (hτ : 0 < τ.im)
    (x : Fin 3 → ℂ) :
    3 * ∏ j : Fin 3, ellipticThetaChar 0 0 (x j) τ =
      (∏ j : Fin 3, ellipticThetaChar 0 0 (reflectionAction ℂ 3 x j) τ) +
      (∏ j : Fin 3, ellipticThetaChar 0 (1 / 3) (reflectionAction ℂ 3 x j) τ) +
      (∏ j : Fin 3, ellipticThetaChar 0 (2 / 3) (reflectionAction ℂ 3 x j) τ) +
      (∏ j : Fin 3, ellipticThetaChar (1 / 3) 0 (reflectionAction ℂ 3 x j) τ) +
      cubeRootOmega *
        (∏ j : Fin 3,
          ellipticThetaChar (1 / 3) (1 / 3) (reflectionAction ℂ 3 x j) τ) +
      cubeRootOmega ^ 2 *
        (∏ j : Fin 3,
          ellipticThetaChar (1 / 3) (2 / 3) (reflectionAction ℂ 3 x j) τ) +
      (∏ j : Fin 3, ellipticThetaChar (2 / 3) 0 (reflectionAction ℂ 3 x j) τ) +
      cubeRootOmega ^ 2 *
        (∏ j : Fin 3,
          ellipticThetaChar (2 / 3) (1 / 3) (reflectionAction ℂ 3 x j) τ) +
      cubeRootOmega *
        (∏ j : Fin 3,
          ellipticThetaChar (2 / 3) (2 / 3) (reflectionAction ℂ 3 x j) τ) := by
  let τ₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ τ
  have hτ₁ : τ₁.IsSiegelUpperHalf := (isSiegelUpperHalf_one_iff τ).mpr hτ
  let x₁ : Fin 3 → Fin 1 → ℂ := fun j _ ↦ x j
  have hgen := ternary_addition_formula_arbitrary_genus hτ₁ x₁
  have hlhs :
      (3 : ℂ) ^ 1 *
          ∏ j : Fin 3,
            AlgebraicGeometry.thetaChar 1 τ₁
              (AlgebraicGeometry.riemannTheta 1 τ₁) 0 0 (x₁ j) =
        3 * ∏ j : Fin 3, ellipticThetaChar 0 0 (x j) τ := by
    rw [pow_one]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ellipticThetaChar_apply]
    rfl
  have hrefl : ∀ j : Fin 3,
      reflectionAction ℂ 3 x₁ j = fun _ ↦ reflectionAction ℂ 3 x j := fun j ↦ by
    ext i
    simp [reflectionAction_apply, x₁]
  rw [hlhs, Finset.sum_comm, ← zmod3EquivFin1.sum_comp] at hgen
  have hsum :
      (∑ a : ZMod 3, ∑ m'' : Fin 1 → ZMod 3,
          cexpTwoPiI
              ((3 : ℂ) * AlgebraicGeometry.complexDot 1
                (ratCharVec 3 (zmod3EquivFin1 a)) (ratCharVec 3 m'')) *
            ∏ j : Fin 3,
              AlgebraicGeometry.thetaChar 1 τ₁
                (AlgebraicGeometry.riemannTheta 1 τ₁)
                (ratCharVec 3 (zmod3EquivFin1 a)) (ratCharVec 3 m'')
                (reflectionAction ℂ 3 x₁ j)) =
        ∑ a : ZMod 3, ∑ b : ZMod 3,
          cubeRootOmega ^ (a * b).val *
            ∏ j : Fin 3,
              ellipticThetaChar ((a.val : ℂ) / 3) ((b.val : ℂ) / 3)
                (reflectionAction ℂ 3 x j) τ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← zmod3EquivFin1.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [cexpTwoPiI_three_mul_complexDot_ratCharVec, Fin.sum_univ_one]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hrefl j, ratCharVec_zmod3EquivFin1 a, ratCharVec_zmod3EquivFin1 b,
      ellipticThetaChar_apply]
  rw [hsum] at hgen
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h012 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  simp_rw [huniv3, Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton]
    at hgen
  have hv0 : ((0 : ZMod 3).val : ℂ) / 3 = 0 := by
    rw [ZMod.val_zero, Nat.cast_zero, zero_div]
  have hv1 : ((1 : ZMod 3).val : ℂ) / 3 = 1 / 3 := by
    rw [show (1 : ZMod 3).val = 1 by decide, Nat.cast_one]
  have hv2 : ((2 : ZMod 3).val : ℂ) / 3 = 2 / 3 := by
    rw [show (2 : ZMod 3).val = 2 by decide, Nat.cast_ofNat]
  have hm00 : ((0 * 0 : ZMod 3).val) = 0 := by decide
  have hm01 : ((0 * 1 : ZMod 3).val) = 0 := by decide
  have hm02 : ((0 * 2 : ZMod 3).val) = 0 := by decide
  have hm10 : ((1 * 0 : ZMod 3).val) = 0 := by decide
  have hm11 : ((1 * 1 : ZMod 3).val) = 1 := by decide
  have hm12 : ((1 * 2 : ZMod 3).val) = 2 := by decide
  have hm20 : ((2 * 0 : ZMod 3).val) = 0 := by decide
  have hm21 : ((2 * 1 : ZMod 3).val) = 2 := by decide
  have hm22 : ((2 * 2 : ZMod 3).val) = 1 := by decide
  rw [hv0, hv1, hv2, hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22,
    pow_zero, pow_one, one_mul] at hgen
  rw [hgen]
  ring

/-- Cardinality of the genus-`2` ternary characteristic index set `(Fin 2 → ZMod 3)^2` (`81 = 9^2`
terms in `eq. (3.5)`). -/
theorem card_ternary_genus_two_chars :
    Fintype.card ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) = 81 := by
  simp

/-- Every genus-`2` ternary phase coefficient `e[3 a' · a'']` belongs to `{1, ω, ω^2}`
(`eq. (3.5)`). -/
theorem ternary_genus_two_coeff_mem (m' m'' : Fin 2 → ZMod 3) :
    cexpTwoPiI
        ((3 : ℂ) * AlgebraicGeometry.complexDot 2 (ratCharVec 3 m') (ratCharVec 3 m'')) ∈
      ({1, cubeRootOmega, cubeRootOmega ^ 2} : Set ℂ) := by
  rw [cexpTwoPiI_three_mul_complexDot_ratCharVec, Fin.sum_univ_two]
  have hlt : (m' 0 * m'' 0 + m' 1 * m'' 1).val < 3 := ZMod.val_lt _
  have hcases :
      (m' 0 * m'' 0 + m' 1 * m'' 1).val = 0 ∨
        (m' 0 * m'' 0 + m' 1 * m'' 1).val = 1 ∨
        (m' 0 * m'' 0 + m' 1 * m'' 1).val = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp

/-- Repaired genus-`2` 81-term ternary addition formula (`eq. (3.5)`). -/
theorem ternary_addition_formula_genus_two {τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hτ : τ.IsSiegelUpperHalf) (x : Fin 3 → Fin 2 → ℂ) :
    (3 : ℂ) ^ 2 *
        ∏ j : Fin 3,
          AlgebraicGeometry.thetaChar 2 τ
            (AlgebraicGeometry.riemannTheta 2 τ) 0 0 (x j) =
      ∑ p : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3),
        cubeRootOmega ^ ((p.1 0 * p.2 0 + p.1 1 * p.2 1).val) *
          ∏ j : Fin 3,
            AlgebraicGeometry.thetaChar 2 τ
              (AlgebraicGeometry.riemannTheta 2 τ)
              (ratCharVec 3 p.1) (ratCharVec 3 p.2)
              (reflectionAction ℂ 3 x j) := by
  rw [ternary_addition_formula_arbitrary_genus hτ x, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun m'' _ ↦ ?_
  rw [cexpTwoPiI_three_mul_complexDot_ratCharVec, Fin.sum_univ_two]

/-- Repaired ternary theta functions identity (`eq. (3.6)`), obtained by specializing
`ternary_addition_formula_genus_one` to the diagonal tuple `x_0 = x_1 = x_2 = x`. -/
theorem ternary_theta_functions_identity {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    3 * ellipticThetaChar 0 0 x τ ^ 3 =
      ellipticThetaChar 0 0 x τ ^ 3 +
      ellipticThetaChar 0 (1 / 3) x τ ^ 3 +
      ellipticThetaChar 0 (2 / 3) x τ ^ 3 +
      ellipticThetaChar (1 / 3) 0 x τ ^ 3 +
      ellipticThetaChar (2 / 3) 0 x τ ^ 3 +
      cubeRootOmega * ellipticThetaChar (1 / 3) (1 / 3) x τ ^ 3 +
      cubeRootOmega * ellipticThetaChar (2 / 3) (2 / 3) x τ ^ 3 +
      cubeRootOmega ^ 2 * ellipticThetaChar (1 / 3) (2 / 3) x τ ^ 3 +
      cubeRootOmega ^ 2 * ellipticThetaChar (2 / 3) (1 / 3) x τ ^ 3 := by
  have h1 := ternary_addition_formula_genus_one hτ (fun _ ↦ x)
  have hconst : reflectionAction ℂ 3 (fun _ : Fin 3 ↦ x) = fun _ ↦ x :=
    reflectionAction_const ℂ 3 (by norm_num) x
  simp only [hconst, Finset.prod_const, Finset.card_fin] at h1
  rw [h1]
  ring

end TernaryAdditionFormulas

/-! ### Section 3.2 Theta Constants Identities -/

section ThetaConstantsIdentities

/-- Repaired nine-term genus-`1` ternary theta-constants relation (`eq. (3.8)`), obtained from
`ternary_theta_functions_identity` at `x = 0`. -/
theorem ternary_theta_constants_nine_term {τ : ℂ} (hτ : 0 < τ.im) :
    3 * thetaConst 0 0 τ ^ 3 =
      thetaConst 0 0 τ ^ 3 +
      thetaConst 0 (1 / 3) τ ^ 3 +
      thetaConst 0 (2 / 3) τ ^ 3 +
      thetaConst (1 / 3) 0 τ ^ 3 +
      cubeRootOmega * thetaConst (1 / 3) (1 / 3) τ ^ 3 +
      cubeRootOmega ^ 2 * thetaConst (1 / 3) (2 / 3) τ ^ 3 +
      thetaConst (2 / 3) 0 τ ^ 3 +
      cubeRootOmega ^ 2 * thetaConst (2 / 3) (1 / 3) τ ^ 3 +
      cubeRootOmega * thetaConst (2 / 3) (2 / 3) τ ^ 3 := by
  have h0 := ternary_theta_functions_identity hτ 0
  simp only [← thetaConst_apply] at h0
  rw [h0]
  ring

/-- Repaired four-term ternary theta-constants identity (`eq. (3.14)`, with `ω ↔ ω^2`), deduced
from `ternary_theta_constants_nine_term` and the cubic theta-constant symmetries. -/
theorem ternary_theta_constants_identity {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst 0 0 τ ^ 3 =
      thetaConst 0 (1 / 3) τ ^ 3 +
      thetaConst (1 / 3) 0 τ ^ 3 +
      cubeRootOmega * thetaConst (1 / 3) (1 / 3) τ ^ 3 +
      cubeRootOmega ^ 2 * thetaConst (1 / 3) (2 / 3) τ ^ 3 := by
  have h9 := ternary_theta_constants_nine_term hτ
  rw [← thetaConst_one_third_zero_pow_three hτ,
    ← thetaConst_zero_one_third_pow_three hτ,
    ← thetaConst_one_third_one_third_pow_three hτ,
    thetaConst_two_third_one_third_pow_three hτ] at h9
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  linear_combination h9

/-- Jacobi's quartic theta-constants identity (`eq. (3.15)`) in half-characteristic theta
notation `ϑ_{αβ}(0, τ)^4`. -/
theorem jacobi_quartic_half_theta_constants_identity {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiHalfTheta 0 0 0 τ ^ 4 =
      jacobiHalfTheta 0 1 0 τ ^ 4 + jacobiHalfTheta 1 0 0 τ ^ 4 := by
  have h := jacobi_quartic_theta_identity hτ 0
  rw [jacobiHalfTheta_one_one_zero hτ] at h
  linear_combination h

/-- Jacobi's quartic theta-constants identity (`eq. (3.15)`) in `[α, β](τ)^4` notation. -/
theorem jacobi_quartic_theta_constants_identity {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst 0 0 τ ^ 4 = thetaConst 0 (1 / 2) τ ^ 4 + thetaConst (1 / 2) 0 τ ^ 4 := by
  rw [← jacobiHalfTheta_zero_zero_zero, ← jacobiHalfTheta_zero_one_zero,
    ← jacobiHalfTheta_one_zero_zero]
  exact jacobi_quartic_half_theta_constants_identity hτ

end ThetaConstantsIdentities

/-! ### Higher-Genus Joint Non-Vacuity Witnesses -/

section GenusTwoWitnesses

/-- Concrete non-diagonal `2 × 2` complex matrix `[[2i, i], [i, 2i]]` witnessing that the
genus-`2` Siegel upper half-space hypothesis in `ternary_addition_formula_genus_two` is
non-vacuously satisfied outside diagonal period matrices. -/
noncomputable def nonDiagGenusTwoPeriod : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 2 * Complex.I else Complex.I

/-- Unfolding identity for `nonDiagGenusTwoPeriod`. -/
theorem nonDiagGenusTwoPeriod_def :
    nonDiagGenusTwoPeriod =
      Matrix.of fun i j ↦ if i = j then 2 * Complex.I else Complex.I := by
  rfl

/-- Pointwise evaluation formula for `nonDiagGenusTwoPeriod`. -/
@[simp, grind =]
lemma nonDiagGenusTwoPeriod_apply (i j : Fin 2) :
    nonDiagGenusTwoPeriod i j = if i = j then 2 * Complex.I else Complex.I := by
  rfl

/-- `nonDiagGenusTwoPeriod` lies in the genus-`2` Siegel upper half-space `𝔖_2`. -/
theorem isSiegelUpperHalf_nonDiagGenusTwoPeriod :
    nonDiagGenusTwoPeriod.IsSiegelUpperHalf := by
  rw [Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      apply hx
      ext i
      fin_cases i
      · exact not_ne_iff.mp fun h0 ↦ h (Or.inl h0)
      · exact not_ne_iff.mp fun h1 ↦ h (Or.inr h1)
    have hform :
        dotProduct x ((nonDiagGenusTwoPeriod.map Complex.im).mulVec x) =
          x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, nonDiagGenusTwoPeriod_apply,
        Fin.sum_univ_two, Fin.isValue]
      norm_num
      ring
    rw [hform]
    rcases hx_ne with h0 | h1
    · have h0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have h1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- Non-vanishing of the genus-`2` ternary addition formula left-hand side at `τ = i I_2` and
`z = 0`. -/
theorem genus_two_ternary_lhs_ne_zero :
    (3 : ℂ) ^ 2 *
        (∏ _ : Fin 3,
          AlgebraicGeometry.thetaChar 2 (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (AlgebraicGeometry.riemannTheta 2
              (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0 0) ≠ 0 := by
  simp only [AlgebraicGeometry.thetaChar_zero_zero, Finset.prod_const, Finset.card_fin]
  exact mul_ne_zero (by norm_num)
    (pow_ne_zero 3 (AlgebraicGeometry.riemannTheta_I_smul_one_zero_ne_zero 2))

end GenusTwoWitnesses

end Papers.arxiv_2412_06076
