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

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Discrepancies in `arXiv:2412.06076v1`

This module formalizes genuine-carrier counterexamples under standard Lean axioms for all
compiled mathematical discrepancies recorded in `README.md#formalization-notes` for Kiyoshi
Sogo's paper *Theory of general theta relations, addition formulas, and theta constants
identities* (`arXiv:2412.06076v1`):

1. **Dual-Character Formula on `L / L_1` (`eq. (2.17)`)**: `eq_2_17_nontrivial_on_latticeL1` shows
   that for all `n ≥ 3` and `g ≥ 1`, the naive character formula fails to be trivial on
   `latticeL1 n g`.
2. **Intermediate Un-halved Formulas at `n = 4, g = 1` (`eqs. (2.21)`, `(2.23)`)**:
   `unhalved_corollary_false_at_four` and `unhalved_theorem_false_at_four` verify the failure at
   `τ = i` and `z_j = -(i + 1) / 2`.
3. **Odd-`n` Phase Swap (`n = 3`) at `τ = 6i` (`eqs. (2.27)`, `(2.28)`, `(3.4)`, `(3.6)`,
   `(3.8)`, `(3.14)`)**: `sogo_ternary_theta_constants_identity_false`,
   `sogo_ternary_nine_term_constants_false`, `sogo_ternary_theta_functions_identity_false`,
   `sogo_ternary_addition_formula_genus_one_false`,
   `sogo_halved_corollary_modified_false_at_three`, and `sogo_theorem_modified_false_at_three`
   refute the swapped `ω`/`ω²` identities at `τ = 6i`.
4. **Unsquared Series in `eq. (3.9)`**: `eq_3_9_unsquared_not_summable` proves divergence on the
   entire upper half-plane `0 < τ.im` for all `α : ℂ` and `β : ℝ`.

## Main declarations

- `Papers.arxiv_2412_06076.eq_2_17_nontrivial_on_latticeL1`
- `Papers.arxiv_2412_06076.unhalved_corollary_false_at_four`,
  `Papers.arxiv_2412_06076.unhalved_theorem_false_at_four`
- `Papers.arxiv_2412_06076.sogo_ternary_theta_constants_identity_false`,
  `Papers.arxiv_2412_06076.sogo_ternary_nine_term_constants_false`,
  `Papers.arxiv_2412_06076.sogo_ternary_theta_functions_identity_false`,
  `Papers.arxiv_2412_06076.sogo_ternary_addition_formula_genus_one_false`,
  `Papers.arxiv_2412_06076.sogo_halved_corollary_modified_false_at_three`,
  `Papers.arxiv_2412_06076.sogo_theorem_modified_false_at_three`
- `Papers.arxiv_2412_06076.eq_3_9_unsquared_not_summable`

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  - Section 2.3, line 318 (`eq. (2.17)`): `eq_2_17_nontrivial_on_latticeL1`.
  - Section 2.3, lines 400–436 (`eqs. (2.21)`, `(2.23)`):
    `unhalved_corollary_false_at_four`, `unhalved_theorem_false_at_four`.
  - Section 2.3, lines 486–506:
    `sogo_halved_corollary_modified_false_at_three`, `sogo_theorem_modified_false_at_three`.
  - Section 3, lines 548–653 (`eqs. (3.4)`, `(3.6)`, `(3.8)`, `(3.14)`):
    `sogo_ternary_theta_constants_identity_false`, `sogo_ternary_nine_term_constants_false`,
    `sogo_ternary_theta_functions_identity_false`,
    `sogo_ternary_addition_formula_genus_one_false`.
  - Section 3.2, line 611 (`eq. (3.9)`): `eq_3_9_unsquared_not_summable`.

## Formalization Notes

See `README.md#formalization-notes` for detailed analysis and sharp repairs of every
counterexample proved in this module.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators Matrix

/-! ### Counterexample 1: `eq. (2.17)` Non-trivial on `latticeL1` -/

section Eq217Counterexample

private lemma two_le_cycleNumber {n : ℕ} (hn : 3 ≤ n) : 2 ≤ cycleNumber n := by
  by_cases he : Even n
  · rcases he with ⟨k, rfl⟩
    rw [show k + k = 2 * k by omega, cycleNumber_of_even (even_two_mul k),
      Nat.mul_div_right _ zero_lt_two]
    omega
  · rw [cycleNumber_of_odd (Nat.not_even_iff_odd.mp he)]
    omega

/-- Counterexample showing that the naive dual-character formula in `eq. (2.17)` fails to vanish
on `latticeL1 n g` for all `n ≥ 3` and `g ≥ 1`. -/
theorem eq_2_17_nontrivial_on_latticeL1 {n g : ℕ} (hn : 3 ≤ n) (hg : 1 ≤ g) :
    ∃ (x : Fin n → Fin g → ℚ), x ∈ latticeL1 n g ∧
      ∃ m'' : Fin g → ZMod (cycleNumber n),
        cexpTwoPiI
          (∑ j : Fin n,
            AlgebraicGeometry.complexDot g (fun i ↦ (x j i : ℂ))
              (ratCharVec (cycleNumber n) m'')) ≠ 1 := by
  have hlam : 2 ≤ cycleNumber n := two_le_cycleNumber hn
  have hfact : Fact (1 < cycleNumber n) := ⟨by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let i₀ : Fin g := ⟨0, hg⟩
  let ξ : Fin n → Fin g → ℤ := fun j i ↦ if j = j₀ ∧ i = i₀ then 1 else 0
  let x : Fin n → Fin g → ℚ := fun j i ↦ (ξ j i : ℚ)
  let m'' : Fin g → ZMod (cycleNumber n) := fun i ↦ if i = i₀ then 1 else 0
  refine ⟨x, (mem_latticeL1_iff x).mpr ⟨ξ, rfl⟩, m'', ?_⟩
  have hdot : ∀ j : Fin n,
      AlgebraicGeometry.complexDot g (fun i ↦ (x j i : ℂ))
          (ratCharVec (cycleNumber n) m'') =
        if j = j₀ then 1 / (cycleNumber n : ℂ) else 0 := by
    intro j
    rw [AlgebraicGeometry.complexDot_apply]
    by_cases hj : j = j₀
    · subst hj
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i₀]
      · simp [x, ξ, m'', ratCharVec_apply, ZMod.val_one]
      · intro i _ hi
        simp [x, ξ, hi]
      · intro hi0
        exact (hi0 (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [x, ξ, hj]
  have hsum :
      (∑ j : Fin n,
        AlgebraicGeometry.complexDot g (fun i ↦ (x j i : ℂ))
          (ratCharVec (cycleNumber n) m'')) = 1 / (cycleNumber n : ℂ) := by
    simp_rw [hdot]
    simp
  rw [hsum, cexpTwoPiI_apply]
  intro h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk_eq : (1 / (cycleNumber n : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * (1 / (cycleNumber n : ℂ))
        = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := mul_comm _ _
  have hlam0 : (cycleNumber n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_c : ((1 : ℤ) : ℂ) = (((k * (cycleNumber n : ℤ) : ℤ)) : ℂ) := by
    push_cast
    calc
      (1 : ℂ) = (1 / (cycleNumber n : ℂ)) * (cycleNumber n : ℂ) := by field_simp
      _ = (k : ℂ) * (cycleNumber n : ℂ) := by rw [hk_eq]
  have hmul_z : (1 : ℤ) = k * (cycleNumber n : ℤ) := Int.cast_inj.mp hmul_c
  have hlam_z : (2 : ℤ) ≤ (cycleNumber n : ℤ) := by exact_mod_cast hlam
  by_cases hkpos : 0 < k
  · nlinarith
  · nlinarith

end Eq217Counterexample

/-! ### Counterexamples 2a–2b: Un-halved Formulas at `n = 4, g = 1` -/

section UnhalvedFourCounterexamples

private def fin2EquivFin1Cycle4 : Fin 2 ≃ (Fin 1 → ZMod (cycleNumber 4)) where
  toFun a _ := ((a : ℕ) : ZMod (cycleNumber 4))
  invFun m := ⟨(m 0).val, lt_of_lt_of_eq (ZMod.val_lt (m 0)) cycleNumber_table.2.1⟩
  left_inv a := by
    ext
    dsimp only
    have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
    exact ZMod.val_natCast_of_lt (by rw [h4]; exact a.isLt)
  right_inv m := by
    ext i
    fin_cases i
    exact ZMod.natCast_zmod_val (m 0)

private lemma ratCharVec_fin2EquivFin1Cycle4 (a : Fin 2) :
    ratCharVec (cycleNumber 4) (fin2EquivFin1Cycle4 a) = fun _ ↦ ((a : ℕ) : ℂ) / 2 := by
  have h4 : cycleNumber 4 = 2 := cycleNumber_table.2.1
  have hlt : (a : ℕ) < cycleNumber 4 := by rw [h4]; exact a.isLt
  ext i
  rw [ratCharVec_apply]
  change (((a : ℕ) : ZMod (cycleNumber 4)).val : ℂ) / (cycleNumber 4 : ℂ) = ((a : ℕ) : ℂ) / 2
  rw [ZMod.val_natCast_of_lt hlt, h4, Nat.cast_ofNat]

private lemma thetaChar_one_one_shift_I_eq (w : ℂ) :
    AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ Complex.I)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ Complex.I))
        (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ w) =
      jacobiHalfTheta 1 1 w Complex.I := by
  have h1 : ((1 : ZMod 2).val : ℂ) / 2 = (1 / 2 : ℂ) := by
    rw [ZMod.val_one, Nat.cast_one]
  rw [jacobiHalfTheta_apply, ellipticThetaChar_apply, h1]

/-- Counterexample showing that the un-halved `eq. (2.23)` fails at
`n = 4, g = 1` for `τ = i` and `z_j = -(i + 1) / 2`. -/
theorem unhalved_corollary_false_at_four :
    ∃ (τ : Matrix (Fin 1) (Fin 1) ℂ), τ.IsSiegelUpperHalf ∧
      ∃ (z : Fin 4 → Fin 1 → ℂ),
        ((cycleNumber 4 : ℂ) ^ 1) *
            (∏ j : Fin 4,
              AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ) 0 0 (z j)) ≠
          ∑ m'' : Fin 1 → ZMod (cycleNumber 4),
            ∑ m' : Fin 1 → ZMod (cycleNumber 4),
              cexpTwoPiI
                (-(4 : ℂ) *
                  AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 4) m')
                    (ratCharVec (cycleNumber 4) m'')) *
                ∏ j : Fin 4,
                  AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                    (ratCharVec (cycleNumber 4) m') (ratCharVec (cycleNumber 4) m'')
                    (reflectionAction ℂ 4 z j) := by
  let τ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  have hτ : τ.IsSiegelUpperHalf := (isSiegelUpperHalf_one_iff Complex.I).mpr (by simp)
  let w : ℂ := -(Complex.I + 1) / 2
  let z : Fin 4 → Fin 1 → ℂ := fun _ _ ↦ w
  refine ⟨τ, hτ, z, ?_⟩
  intro hfalse
  have htrue := even_zero_char_theta_relation (n := 4) (g := 1) (by decide : Even 4) hτ z
  have hdiff := hfalse.symm.trans htrue
  rw [← fin2EquivFin1Cycle4.sum_comp] at hdiff
  conv_rhs at hdiff => rw [← fin2EquivFin1Cycle4.sum_comp]
  have hinner :
      ∀ (c : ℂ) (m'' : Fin 1 → ZMod (cycleNumber 4)),
        (∑ m' : Fin 1 → ZMod (cycleNumber 4),
          cexpTwoPiI
            (c * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 4) m')
              (ratCharVec (cycleNumber 4) m'')) *
            ∏ j : Fin 4,
              AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                (ratCharVec (cycleNumber 4) m') (ratCharVec (cycleNumber 4) m'')
                (reflectionAction ℂ 4 z j)) =
          ∑ a' : Fin 2,
            cexpTwoPiI
              (c * AlgebraicGeometry.complexDot 1
                (ratCharVec (cycleNumber 4) (fin2EquivFin1Cycle4 a'))
                (ratCharVec (cycleNumber 4) m'')) *
              ∏ j : Fin 4,
                AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                  (ratCharVec (cycleNumber 4) (fin2EquivFin1Cycle4 a'))
                  (ratCharVec (cycleNumber 4) m'')
                  (reflectionAction ℂ 4 z j) := fun c m'' ↦
    (fin2EquivFin1Cycle4.sum_comp _).symm
  simp_rw [hinner] at hdiff
  have hz_refl : ∀ j : Fin 4, reflectionAction ℂ 4 z j = fun _ ↦ w := fun j ↦
    congrFun (reflectionAction_const ℂ 4 (by norm_num) (fun _ : Fin 1 ↦ w)) j
  simp_rw [hz_refl, ratCharVec_fin2EquivFin1Cycle4, Fin.sum_univ_two] at hdiff
  have h4 : (cycleNumber 4 : ℂ) = 2 := by rw [cycleNumber_table.2.1]; norm_num
  have hdot : ∀ u v : ℂ,
      AlgebraicGeometry.complexDot 1 (fun _ ↦ u) (fun _ ↦ v) = u * v := by
    intro u v
    simp [AlgebraicGeometry.complexDot_apply]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_div, h4, hdot] at hdiff
  have he_neg1 : cexpTwoPiI (-(4 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) = 1 := by
    rw [show -(4 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = ((-1 : ℤ) : ℂ) by norm_num,
      cexpTwoPiI_int]
  have he_neg_half : cexpTwoPiI (-(2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ))) = -1 := by
    rw [show -(2 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (-1 / 2 : ℂ) by norm_num,
      cexpTwoPiI_neg_half]
  simp only [mul_zero, zero_mul, cexpTwoPiI_zero, one_mul, he_neg1, he_neg_half,
    neg_one_mul] at hdiff
  have hprod_eq :
      (∏ j : Fin 4,
        AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
          (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ w)) =
        jacobiHalfTheta 1 1 w Complex.I ^ 4 := by
    dsimp only [τ]
    rw [Finset.prod_const, Finset.card_fin, thetaChar_one_one_shift_I_eq]
  have hzero : 2 * jacobiHalfTheta 1 1 w Complex.I ^ 4 = 0 := by
    have hsub :
        2 * (∏ j : Fin 4,
          AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
            (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ (1 / 2 : ℂ)) (fun _ ↦ w)) = 0 := by
      linear_combination hdiff
    rwa [hprod_eq] at hsub
  have hjne := jacobiHalfTheta_one_one_shift_I_ne_zero
  exact pow_ne_zero 4 hjne ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)

/-- Counterexample showing that the un-halved `eq. (2.21)` fails at
`n = 4, g = 1`. -/
theorem unhalved_theorem_false_at_four :
    ∃ (τ : Matrix (Fin 1) (Fin 1) ℂ), τ.IsSiegelUpperHalf ∧
      ∃ (μ' μ'' z : Fin 4 → Fin 1 → ℂ),
        ((cycleNumber 4 : ℂ) ^ 1) *
            (∏ j : Fin 4,
              AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                (μ' j) (μ'' j) (z j)) ≠
          ∑ m'' : Fin 1 → ZMod (cycleNumber 4),
            ∑ m' : Fin 1 → ZMod (cycleNumber 4),
              cexpTwoPiI
                (-AlgebraicGeometry.complexDot 1
                    ((∑ j : Fin 4, μ' j) + (4 : ℂ) • ratCharVec (cycleNumber 4) m')
                    (ratCharVec (cycleNumber 4) m'')) *
                ∏ j : Fin 4,
                  AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                    (reflectionAction ℂ 4 μ' j + ratCharVec (cycleNumber 4) m')
                    (reflectionAction ℂ 4 μ'' j + ratCharVec (cycleNumber 4) m'')
                    (reflectionAction ℂ 4 z j) := by
  obtain ⟨τ, hτ, z, hne⟩ := unhalved_corollary_false_at_four
  refine ⟨τ, hτ, 0, 0, z, ?_⟩
  have hrefl0 : ∀ j : Fin 4, reflectionAction ℂ 4 (0 : Fin 4 → Fin 1 → ℂ) j = 0 := fun j ↦ by
    simp [reflectionAction_apply]
  have hdot4 : ∀ m' m'' : Fin 1 → ZMod (cycleNumber 4),
      -AlgebraicGeometry.complexDot 1 ((4 : ℂ) • ratCharVec (cycleNumber 4) m')
          (ratCharVec (cycleNumber 4) m'') =
        -(4 : ℂ) * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 4) m')
          (ratCharVec (cycleNumber 4) m'') := by
    intro m' m''
    simp [AlgebraicGeometry.complexDot_apply]
    ring
  simpa only [Pi.zero_apply, Finset.sum_const_zero, hrefl0, zero_add, hdot4] using hne

end UnhalvedFourCounterexamples

/-! ### Counterexamples 2c–2h: Odd-`n` Phase Swap (`n = 3`) at `τ = 6i` -/

section OddThreeCounterexamples

private def fin3EquivFin1Cycle3 : Fin 3 ≃ (Fin 1 → ZMod (cycleNumber 3)) where
  toFun a _ := ((a : ℕ) : ZMod (cycleNumber 3))
  invFun m := ⟨(m 0).val, lt_of_lt_of_eq (ZMod.val_lt (m 0)) cycleNumber_table.1⟩
  left_inv a := by
    ext
    dsimp only
    have h3 : cycleNumber 3 = 3 := cycleNumber_table.1
    exact ZMod.val_natCast_of_lt (by rw [h3]; exact a.isLt)
  right_inv m := by
    ext i
    fin_cases i
    exact ZMod.natCast_zmod_val (m 0)

private lemma ratCharVec_fin3EquivFin1Cycle3 (a : Fin 3) :
    ratCharVec (cycleNumber 3) (fin3EquivFin1Cycle3 a) = fun _ ↦ ((a : ℕ) : ℂ) / 3 := by
  have h3 : cycleNumber 3 = 3 := cycleNumber_table.1
  have hlt : (a : ℕ) < cycleNumber 3 := by rw [h3]; exact a.isLt
  ext i
  rw [ratCharVec_apply]
  change (((a : ℕ) : ZMod (cycleNumber 3)).val : ℂ) / (cycleNumber 3 : ℂ) = ((a : ℕ) : ℂ) / 3
  rw [ZMod.val_natCast_of_lt hlt, h3, Nat.cast_ofNat]

private lemma prod_three_thetaChar_zero (τ α β : ℂ) :
    (∏ _j : Fin 3,
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
        (fun _ ↦ α) (fun _ ↦ β) 0) =
      thetaConst α β τ ^ 3 := by
  have h0 : (0 : Fin 1 → ℂ) = fun _ ↦ (0 : ℂ) := rfl
  simp only [thetaConst_apply, ellipticThetaChar_apply, h0, Finset.prod_const, Finset.card_fin]

private lemma prod_three_thetaChar_zero_zero (τ : ℂ) :
    (∏ _j : Fin 3,
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ)) 0 0 0) =
      thetaConst 0 0 τ ^ 3 :=
  prod_three_thetaChar_zero τ 0 0

private lemma cexpTwoPiI_two_third : cexpTwoPiI (2 / 3 : ℂ) = cubeRootOmega ^ 2 :=
  cubeRootOmega_sq.symm

private lemma cexpTwoPiI_four_third : cexpTwoPiI (4 / 3 : ℂ) = cubeRootOmega := by
  rw [show (4 / 3 : ℂ) = 1 / 3 + ((1 : ℤ) : ℂ) by norm_num, cexpTwoPiI_add_int,
    cubeRootOmega_def]

private lemma cexpTwoPiI_neg_one_third : cexpTwoPiI (-1 / 3 : ℂ) = cubeRootOmega ^ 2 := by
  rw [show (-1 / 3 : ℂ) = 2 / 3 + ((-1 : ℤ) : ℂ) by norm_num, cexpTwoPiI_add_int,
    cexpTwoPiI_two_third]

private lemma cexpTwoPiI_neg_two_third : cexpTwoPiI (-2 / 3 : ℂ) = cubeRootOmega := by
  rw [show (-2 / 3 : ℂ) = 1 / 3 + ((-1 : ℤ) : ℂ) by norm_num, cexpTwoPiI_add_int,
    cubeRootOmega_def]

private lemma cexpTwoPiI_neg_four_third : cexpTwoPiI (-4 / 3 : ℂ) = cubeRootOmega ^ 2 := by
  rw [show (-4 / 3 : ℂ) = 2 / 3 + ((-2 : ℤ) : ℂ) by norm_num, cexpTwoPiI_add_int,
    cexpTwoPiI_two_third]

private lemma sum_cycle3_theta_zero (τ c : ℂ) :
    (∑ m'' : Fin 1 → ZMod (cycleNumber 3),
      ∑ m' : Fin 1 → ZMod (cycleNumber 3),
        cexpTwoPiI
            (c * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 3) m')
              (ratCharVec (cycleNumber 3) m'')) *
          ∏ j : Fin 3,
            AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
              (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
              (ratCharVec (cycleNumber 3) m') (ratCharVec (cycleNumber 3) m'')
              (reflectionAction ℂ 3 (0 : Fin 3 → Fin 1 → ℂ) j)) =
      thetaConst 0 0 τ ^ 3 + thetaConst 0 (1 / 3) τ ^ 3 + thetaConst 0 (2 / 3) τ ^ 3 +
        thetaConst (1 / 3) 0 τ ^ 3 +
        cexpTwoPiI (c / 9) * thetaConst (1 / 3) (1 / 3) τ ^ 3 +
        cexpTwoPiI (2 * c / 9) * thetaConst (1 / 3) (2 / 3) τ ^ 3 +
        thetaConst (2 / 3) 0 τ ^ 3 +
        cexpTwoPiI (2 * c / 9) * thetaConst (2 / 3) (1 / 3) τ ^ 3 +
        cexpTwoPiI (4 * c / 9) * thetaConst (2 / 3) (2 / 3) τ ^ 3 := by
  have hrefl0 : ∀ j : Fin 3, reflectionAction ℂ 3 (0 : Fin 3 → Fin 1 → ℂ) j = 0 := fun j ↦ by
    simp [reflectionAction_apply]
  have hinner :
      ∀ m'' : Fin 1 → ZMod (cycleNumber 3),
        (∑ m' : Fin 1 → ZMod (cycleNumber 3),
          cexpTwoPiI
              (c * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 3) m')
                (ratCharVec (cycleNumber 3) m'')) *
            ∏ j : Fin 3,
              AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
                (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
                (ratCharVec (cycleNumber 3) m') (ratCharVec (cycleNumber 3) m'') 0) =
          ∑ a' : Fin 3,
            cexpTwoPiI
                (c * AlgebraicGeometry.complexDot 1
                  (ratCharVec (cycleNumber 3) (fin3EquivFin1Cycle3 a'))
                  (ratCharVec (cycleNumber 3) m'')) *
              ∏ j : Fin 3,
                AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
                  (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ))
                  (ratCharVec (cycleNumber 3) (fin3EquivFin1Cycle3 a'))
                  (ratCharVec (cycleNumber 3) m'') 0 := fun m'' ↦
    (fin3EquivFin1Cycle3.sum_comp _).symm
  have hdot : ∀ u v : ℂ, AlgebraicGeometry.complexDot 1 (fun _ ↦ u) (fun _ ↦ v) = u * v := by
    intro u v
    simp [AlgebraicGeometry.complexDot_apply]
  rw [← fin3EquivFin1Cycle3.sum_comp]
  simp_rw [hrefl0, hinner, ratCharVec_fin3EquivFin1Cycle3, hdot, prod_three_thetaChar_zero,
    Fin.sum_univ_three]
  have hc0 : (((0 : Fin 3) : ℕ) : ℂ) / 3 = 0 := by norm_num
  have hc1 : (((1 : Fin 3) : ℕ) : ℂ) / 3 = 1 / 3 := by norm_num
  have hc2 : (((2 : Fin 3) : ℕ) : ℂ) / 3 = 2 / 3 := by norm_num
  simp only [hc0, hc1, hc2, mul_zero, zero_mul, cexpTwoPiI_zero, one_mul]
  rw [show c * ((1 / 3 : ℂ) * (1 / 3 : ℂ)) = c / 9 by ring,
    show c * ((1 / 3 : ℂ) * (2 / 3 : ℂ)) = 2 * c / 9 by ring,
    show c * ((2 / 3 : ℂ) * (1 / 3 : ℂ)) = 2 * c / 9 by ring,
    show c * ((2 / 3 : ℂ) * (2 / 3 : ℂ)) = 4 * c / 9 by ring]
  ring

private lemma true_ternary_nine_term_constants {τ : ℂ} (hτ : 0 < τ.im) :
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
  have hodd := odd_zero_char_theta_relation (n := 3) (g := 1) (by decide : Odd 3)
    ((isSiegelUpperHalf_one_iff τ).mpr hτ) 0
  dsimp only at hodd
  have h3 : (cycleNumber 3 : ℂ) = 3 := by rw [cycleNumber_table.1]; norm_num
  have h32 : ((3 * (3 - 1) / 2 : ℕ) : ℂ) = 3 := by norm_num
  simp only [Pi.zero_apply] at hodd
  change ((cycleNumber 3 : ℂ) ^ 1) * (∏ _j : Fin 3,
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ τ)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ τ)) 0 0 0) = _ at hodd
  rw [h3, pow_one, prod_three_thetaChar_zero_zero, h32, sum_cycle3_theta_zero] at hodd
  rw [show (3 : ℂ) / 9 = 1 / 3 by norm_num, show 2 * (3 : ℂ) / 9 = 2 / 3 by norm_num,
    show 4 * (3 : ℂ) / 9 = 4 / 3 by norm_num, ← cubeRootOmega_def, cexpTwoPiI_two_third,
    cexpTwoPiI_four_third] at hodd
  linear_combination hodd

private lemma true_ternary_four_term_constants {τ : ℂ} (hτ : 0 < τ.im) :
    thetaConst 0 0 τ ^ 3 =
      thetaConst 0 (1 / 3) τ ^ 3 +
        thetaConst (1 / 3) 0 τ ^ 3 +
        cubeRootOmega * thetaConst (1 / 3) (1 / 3) τ ^ 3 +
        cubeRootOmega ^ 2 * thetaConst (1 / 3) (2 / 3) τ ^ 3 := by
  have h9 := true_ternary_nine_term_constants hτ
  rw [← thetaConst_one_third_zero_pow_three hτ, ← thetaConst_zero_one_third_pow_three hτ,
    ← thetaConst_one_third_one_third_pow_three hτ,
    thetaConst_two_third_one_third_pow_three hτ] at h9
  have h2 :
      (2 : ℂ) * thetaConst 0 0 τ ^ 3 =
        2 * (thetaConst 0 (1 / 3) τ ^ 3 + thetaConst (1 / 3) 0 τ ^ 3 +
          cubeRootOmega * thetaConst (1 / 3) (1 / 3) τ ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (1 / 3) (2 / 3) τ ^ 3) := by
    linear_combination h9
  exact mul_left_cancel₀ two_ne_zero h2

/-- Counterexample refuting Sogo's 4-term ternary theta constants identity (`eq. (3.14)`) at
`τ = 6i` due to the swapped `ω`/`ω²` phase coefficients. -/
theorem sogo_ternary_theta_constants_identity_false :
    0 < (6 * Complex.I : ℂ).im ∧
      thetaConst 0 0 (6 * Complex.I) ^ 3 ≠
        thetaConst 0 (1 / 3) (6 * Complex.I) ^ 3 +
          thetaConst (1 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3 := by
  have hτ : 0 < (6 * Complex.I : ℂ).im := by simp
  refine ⟨hτ, fun hfalse ↦ ?_⟩
  have htrue := true_ternary_four_term_constants hτ
  have hprod :
      (cubeRootOmega - cubeRootOmega ^ 2) *
          (thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3 -
            thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3) = 0 := by
    linear_combination hfalse - htrue
  exact mul_ne_zero (sub_ne_zero.mpr cubeRootOmega_ne_sq)
    (sub_ne_zero.mpr thetaConst_one_third_pow_three_ne_two_third) hprod

/-- Counterexample refuting Sogo's 9-term ternary theta constants identity (`eq. (3.8)`) at
`τ = 6i`. -/
theorem sogo_ternary_nine_term_constants_false :
    0 < (6 * Complex.I : ℂ).im ∧
      3 * thetaConst 0 0 (6 * Complex.I) ^ 3 ≠
        thetaConst 0 0 (6 * Complex.I) ^ 3 +
          thetaConst 0 (1 / 3) (6 * Complex.I) ^ 3 +
          thetaConst 0 (2 / 3) (6 * Complex.I) ^ 3 +
          thetaConst (1 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3 +
          thetaConst (2 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (2 / 3) (1 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (2 / 3) (2 / 3) (6 * Complex.I) ^ 3 := by
  have hτ : 0 < (6 * Complex.I : ℂ).im := by simp
  refine ⟨hτ, fun hfalse ↦ ?_⟩
  rw [← thetaConst_one_third_zero_pow_three hτ, ← thetaConst_zero_one_third_pow_three hτ,
    ← thetaConst_one_third_one_third_pow_three hτ,
    thetaConst_two_third_one_third_pow_three hτ] at hfalse
  have h2 :
      (2 : ℂ) * thetaConst 0 0 (6 * Complex.I) ^ 3 =
        2 * (thetaConst 0 (1 / 3) (6 * Complex.I) ^ 3 +
          thetaConst (1 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3) := by
    linear_combination hfalse
  exact sogo_ternary_theta_constants_identity_false.2 (mul_left_cancel₀ two_ne_zero h2)

/-- Counterexample refuting Sogo's ternary theta functions identity (`eq. (3.6)`) at `τ = 6i`
and `x = 0`. -/
theorem sogo_ternary_theta_functions_identity_false :
    ∃ (τ : ℂ), 0 < τ.im ∧
      ∃ (x : ℂ),
        3 * ellipticThetaChar 0 0 x τ ^ 3 ≠
          ellipticThetaChar 0 0 x τ ^ 3 +
            ellipticThetaChar 0 (1 / 3) x τ ^ 3 +
            ellipticThetaChar 0 (2 / 3) x τ ^ 3 +
            ellipticThetaChar (1 / 3) 0 x τ ^ 3 +
            ellipticThetaChar (2 / 3) 0 x τ ^ 3 +
            cubeRootOmega * ellipticThetaChar (1 / 3) (2 / 3) x τ ^ 3 +
            cubeRootOmega * ellipticThetaChar (2 / 3) (1 / 3) x τ ^ 3 +
            cubeRootOmega ^ 2 * ellipticThetaChar (1 / 3) (1 / 3) x τ ^ 3 +
            cubeRootOmega ^ 2 * ellipticThetaChar (2 / 3) (2 / 3) x τ ^ 3 := by
  refine ⟨6 * Complex.I, by simp, 0, fun hfalse ↦ ?_⟩
  simp only [← thetaConst_apply] at hfalse
  apply sogo_ternary_nine_term_constants_false.2
  linear_combination hfalse

/-- Counterexample refuting Sogo's genus-`1` ternary addition formula (`eq. (3.4)`) at
`τ = 6i` and `x = 0`. -/
theorem sogo_ternary_addition_formula_genus_one_false :
    ∃ (τ : ℂ), 0 < τ.im ∧
      ∃ (x : Fin 3 → ℂ),
        3 * (∏ j : Fin 3, ellipticThetaChar 0 0 (x j) τ) ≠
          (∏ j : Fin 3, ellipticThetaChar 0 0 (reflectionAction ℂ 3 x j) τ) +
            (∏ j : Fin 3, ellipticThetaChar 0 (1 / 3) (reflectionAction ℂ 3 x j) τ) +
            (∏ j : Fin 3, ellipticThetaChar 0 (2 / 3) (reflectionAction ℂ 3 x j) τ) +
            (∏ j : Fin 3, ellipticThetaChar (1 / 3) 0 (reflectionAction ℂ 3 x j) τ) +
            cubeRootOmega ^ 2 *
              (∏ j : Fin 3, ellipticThetaChar (1 / 3) (1 / 3) (reflectionAction ℂ 3 x j) τ) +
            cubeRootOmega *
              (∏ j : Fin 3, ellipticThetaChar (1 / 3) (2 / 3) (reflectionAction ℂ 3 x j) τ) +
            (∏ j : Fin 3, ellipticThetaChar (2 / 3) 0 (reflectionAction ℂ 3 x j) τ) +
            cubeRootOmega *
              (∏ j : Fin 3, ellipticThetaChar (2 / 3) (1 / 3) (reflectionAction ℂ 3 x j) τ) +
            cubeRootOmega ^ 2 *
              (∏ j : Fin 3, ellipticThetaChar (2 / 3) (2 / 3) (reflectionAction ℂ 3 x j) τ) := by
  refine ⟨6 * Complex.I, by simp, 0, fun hfalse ↦ ?_⟩
  have hrefl0 : ∀ j : Fin 3, reflectionAction ℂ 3 (0 : Fin 3 → ℂ) j = 0 := fun j ↦ by
    simp [reflectionAction_apply]
  simp only [Pi.zero_apply, hrefl0, ← thetaConst_apply, Finset.prod_const,
    Finset.card_fin] at hfalse
  exact sogo_ternary_nine_term_constants_false.2 hfalse

/-- Counterexample refuting Sogo's literal `(Corollary modified)` (`eq. (2.28)`)
at `n = 3, g = 1`, `τ = 6i`, and `z = 0`. -/
theorem sogo_halved_corollary_modified_false_at_three :
    ∃ (τ : Matrix (Fin 1) (Fin 1) ℂ), τ.IsSiegelUpperHalf ∧
      ∃ (z : Fin 3 → Fin 1 → ℂ),
        ((cycleNumber 3 : ℂ) ^ 1) *
            (∏ j : Fin 3,
              AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ) 0 0 (z j)) ≠
          ∑ m'' : Fin 1 → ZMod (cycleNumber 3),
            ∑ m' : Fin 1 → ZMod (cycleNumber 3),
              cexpTwoPiI
                (-(cycleNumber 3 : ℂ) *
                  AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 3) m')
                    (ratCharVec (cycleNumber 3) m'')) *
                ∏ j : Fin 3,
                  AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                    (ratCharVec (cycleNumber 3) m') (ratCharVec (cycleNumber 3) m'')
                    (reflectionAction ℂ 3 z j) := by
  let τ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 6 * Complex.I
  have hτ : τ.IsSiegelUpperHalf := (isSiegelUpperHalf_one_iff (6 * Complex.I)).mpr (by simp)
  refine ⟨τ, hτ, 0, fun hfalse ↦ ?_⟩
  have h3 : (cycleNumber 3 : ℂ) = 3 := by rw [cycleNumber_table.1]; norm_num
  dsimp only [τ] at hfalse
  rw [h3, pow_one] at hfalse
  simp only [Pi.zero_apply] at hfalse
  change (3 : ℂ) * (∏ _j : Fin 3,
      AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ 6 * Complex.I)
        (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ 6 * Complex.I)) 0 0 0) = _
    at hfalse
  rw [prod_three_thetaChar_zero_zero] at hfalse
  have hrhs := sum_cycle3_theta_zero (6 * Complex.I) (-3)
  have hsum_eq :
      (∑ m'' : Fin 1 → ZMod (cycleNumber 3),
        ∑ m' : Fin 1 → ZMod (cycleNumber 3),
          cexpTwoPiI
              (-(3 : ℂ) * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 3) m')
                (ratCharVec (cycleNumber 3) m'')) *
            ∏ j : Fin 3,
              AlgebraicGeometry.thetaChar 1 (Matrix.of fun _ _ ↦ 6 * Complex.I)
                (AlgebraicGeometry.riemannTheta 1 (Matrix.of fun _ _ ↦ 6 * Complex.I))
                (ratCharVec (cycleNumber 3) m') (ratCharVec (cycleNumber 3) m'')
                (reflectionAction ℂ 3 0 j)) =
        thetaConst 0 0 (6 * Complex.I) ^ 3 + thetaConst 0 (1 / 3) (6 * Complex.I) ^ 3 +
          thetaConst 0 (2 / 3) (6 * Complex.I) ^ 3 + thetaConst (1 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (1 / 3) (1 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (1 / 3) (2 / 3) (6 * Complex.I) ^ 3 +
          thetaConst (2 / 3) 0 (6 * Complex.I) ^ 3 +
          cubeRootOmega * thetaConst (2 / 3) (1 / 3) (6 * Complex.I) ^ 3 +
          cubeRootOmega ^ 2 * thetaConst (2 / 3) (2 / 3) (6 * Complex.I) ^ 3 := by
    rw [hrhs, show (-3 : ℂ) / 9 = -1 / 3 by norm_num,
      show 2 * (-3 : ℂ) / 9 = -2 / 3 by norm_num, show 4 * (-3 : ℂ) / 9 = -4 / 3 by norm_num,
      cexpTwoPiI_neg_one_third, cexpTwoPiI_neg_two_third, cexpTwoPiI_neg_four_third]
  rw [hsum_eq] at hfalse
  exact sogo_ternary_nine_term_constants_false.2 hfalse

/-- Counterexample refuting Sogo's literal `(Theorem modified)` (`eq. (2.27)`) at `n = 3, g = 1`. -/
theorem sogo_theorem_modified_false_at_three :
    ∃ (τ : Matrix (Fin 1) (Fin 1) ℂ), τ.IsSiegelUpperHalf ∧
      ∃ (μ' μ'' z : Fin 3 → Fin 1 → ℂ),
        ((cycleNumber 3 : ℂ) ^ 1) *
            (∏ j : Fin 3,
              AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                (μ' j) (μ'' j) (z j)) ≠
          ∑ m'' : Fin 1 → ZMod (cycleNumber 3),
            ∑ m' : Fin 1 → ZMod (cycleNumber 3),
              cexpTwoPiI
                (-AlgebraicGeometry.complexDot 1
                    ((∑ j : Fin 3, μ' j) + (cycleNumber 3 : ℂ) • ratCharVec (cycleNumber 3) m')
                    (ratCharVec (cycleNumber 3) m'')) *
                ∏ j : Fin 3,
                  AlgebraicGeometry.thetaChar 1 τ (AlgebraicGeometry.riemannTheta 1 τ)
                    (reflectionAction ℂ 3 μ' j + ratCharVec (cycleNumber 3) m')
                    (reflectionAction ℂ 3 μ'' j + ratCharVec (cycleNumber 3) m'')
                    (reflectionAction ℂ 3 z j) := by
  obtain ⟨τ, hτ, z, hne⟩ := sogo_halved_corollary_modified_false_at_three
  refine ⟨τ, hτ, 0, 0, z, ?_⟩
  have hrefl0 : ∀ j : Fin 3, reflectionAction ℂ 3 (0 : Fin 3 → Fin 1 → ℂ) j = 0 := fun j ↦ by
    simp [reflectionAction_apply]
  have hdot3 : ∀ m' m'' : Fin 1 → ZMod (cycleNumber 3),
      -AlgebraicGeometry.complexDot 1 ((cycleNumber 3 : ℂ) • ratCharVec (cycleNumber 3) m')
          (ratCharVec (cycleNumber 3) m'') =
        -(cycleNumber 3 : ℂ) * AlgebraicGeometry.complexDot 1 (ratCharVec (cycleNumber 3) m')
          (ratCharVec (cycleNumber 3) m'') := by
    intro m' m''
    simp [AlgebraicGeometry.complexDot_apply]
    ring
  simpa only [Pi.zero_apply, Finset.sum_const_zero, hrefl0, zero_add, hdot3] using hne

end OddThreeCounterexamples

/-! ### Counterexample 3: Unsquared Series in `eq. (3.9)` Diverges -/

section Eq39Counterexample

/-- Divergence of the unsquared displayed series in `eq. (3.9)` across the entire upper
half-plane `0 < τ.im` for every `α : ℂ` and `β : ℝ`. -/
theorem eq_3_9_unsquared_not_summable {τ : ℂ} (hτ : 0 < τ.im) (α : ℂ) (β : ℝ) :
    ¬ Summable
      (fun n : ℤ ↦ cexpTwoPiI ((1 / 2 : ℂ) * ((n : ℂ) + α) * τ + ((n : ℂ) + α) * (β : ℂ))) := by
  let f : ℤ → ℂ := fun n ↦
    cexpTwoPiI ((1 / 2 : ℂ) * ((n : ℂ) + α) * τ + ((n : ℂ) + α) * (β : ℂ))
  let c : ℂ := cexpTwoPiI ((1 / 2 : ℂ) * α * τ + α * (β : ℂ))
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (cexpTwoPiI_ne_zero _)
  intro hf
  let g : ℕ → ℤ := fun k ↦ -((k : ℤ) + 1)
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    dsimp only [g] at h
    omega
  have hsub : Summable (f ∘ g) := hf.comp_injective hg_inj
  have htend : Filter.Tendsto (fun k : ℕ ↦ ‖f (g k)‖) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using hsub.tendsto_atTop_zero.norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend ‖c‖ hc_pos
  have hlt : ‖f (g K)‖ < ‖c‖ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hK K le_rfl
  have hge : ‖c‖ ≤ ‖f (g K)‖ := by
    have hsplit :
        f (g K) =
          c * cexpTwoPiI (-(((K : ℝ) + 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * τ + (β : ℂ))) := by
      dsimp only [f, c, g]
      rw [← cexpTwoPiI_add]
      congr 1
      push_cast
      ring
    have hre :
        (2 * (Real.pi : ℂ) * Complex.I *
          (-(((K : ℝ) + 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * τ + (β : ℂ)))).re =
          Real.pi * ((K : ℝ) + 1) * τ.im := by
      simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im]
      ring
    have hnorm :
        ‖cexpTwoPiI (-(((K : ℝ) + 1 : ℝ) : ℂ) * ((1 / 2 : ℂ) * τ + (β : ℂ)))‖ =
          Real.exp (Real.pi * ((K : ℝ) + 1) * τ.im) := by
      rw [cexpTwoPiI_apply, Complex.norm_exp, hre]
    have hexp_ge : (1 : ℝ) ≤ Real.exp (Real.pi * ((K : ℝ) + 1) * τ.im) :=
      Real.one_le_exp (by positivity)
    rw [hsplit, norm_mul, hnorm]
    exact le_mul_of_one_le_right hc_pos.le hexp_ge
  linarith

end Eq39Counterexample

end Papers.arxiv_2412_06076
