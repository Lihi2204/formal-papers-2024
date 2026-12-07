module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14019.GammaAbelianization
public import Papers.arxiv_2407_14019.GammaFormulas

import Mathlib.Tactic.Ring

/-!
# Explicit Commutators and Commutator Generators in `\Gamma_k(\mathbb{Z})` (`5 ≤ k`)

This module formalizes the first half of Section 3.3.1 of `arXiv:2407.14019` (`v1`), proved under
standard Lean axioms:

1. Explicit closed-form commutator formulas in `GammaGroup ℤ k hk2` (`\Gamma_k(\mathbb{Z})`) for
   `5 ≤ k` split according to `k % 4 ∈ {3, 2, 1, 0}`.
2. Explicit finite generating sets of the commutator subgroup `commutator (GammaGroup ℤ k hk2)`
   (`[\Gamma_k, \Gamma_k]`) in each residue class of `k` modulo `4`, together with the key
   commutator-product identity isolating the `x^{3k+1}` generator when `k % 4 = 0`.
3. A concrete counterexample at `k = 8` demonstrating that omitting the comma between the fifth
   and sixth generators in the `k ≡ 0 (mod 4)` case yields a strict subgroup of
   `[\Gamma_8, \Gamma_8]`.

## Main declarations

* `Papers.arxiv_2407_14019.gammaIntCommCoeffsModThree`,
  `Papers.arxiv_2407_14019.gammaIntCommCoeffsModTwo`,
  `Papers.arxiv_2407_14019.gammaIntCommCoeffsModOne`, and
  `Papers.arxiv_2407_14019.gammaIntCommCoeffsModZero` (with `_def` unfolding theorems):
  integer coefficient functions for commutators in `\Gamma_k(\mathbb{Z})` (`5 ≤ k`).
* `Papers.arxiv_2407_14019.gammaIntComm_ofCoeffs_mod_four_eq_three`,
  `Papers.arxiv_2407_14019.gammaIntComm_ofCoeffs_mod_four_eq_two`,
  `Papers.arxiv_2407_14019.gammaIntComm_ofCoeffs_mod_four_eq_one`, and
  `Papers.arxiv_2407_14019.gammaIntComm_ofCoeffs_mod_four_eq_zero`: explicit commutator formulas
  in `GammaGroup ℤ k hk2` for `5 ≤ k`.
* `Papers.arxiv_2407_14019.commutator_gammaGroup_int_mod_four_eq_three`,
  `Papers.arxiv_2407_14019.commutator_gammaGroup_int_mod_four_eq_two`,
  `Papers.arxiv_2407_14019.commutator_gammaGroup_int_mod_four_eq_one`,
  `Papers.arxiv_2407_14019.gammaInt_comm_three_mul_add_one_generator`, and
  `Papers.arxiv_2407_14019.commutator_gammaGroup_int_mod_four_eq_zero`: explicit generating sets
  of `commutator (GammaGroup ℤ k hk2)` for `5 ≤ k`.
* `Papers.arxiv_2407_14019.commutator_gammaGroup_mod_four_zero_missing_comma_counterexample`:
  counterexample at `k = 8` for the missing comma in the `k ≡ 0 (mod 4)` generating list.

## Source correspondence

* Section 3.3.1, Proposition 3.3.1 (`arXiv:2407.14019v2`, lines 927–947):
  `gammaIntComm_ofCoeffs_mod_four_eq_three`, `gammaIntComm_ofCoeffs_mod_four_eq_two`,
  `gammaIntComm_ofCoeffs_mod_four_eq_one`, and `gammaIntComm_ofCoeffs_mod_four_eq_zero`.
* Section 3.3.1, Corollary 3.3.2 and its proof (`arXiv:2407.14019v2`, lines 951–974):
  `commutator_gammaGroup_int_mod_four_eq_three`, `commutator_gammaGroup_int_mod_four_eq_two`,
  `commutator_gammaGroup_int_mod_four_eq_one`, `gammaInt_comm_three_mul_add_one_generator`, and
  `commutator_gammaGroup_int_mod_four_eq_zero`.

## Formalization Notes

* Section 3.3.1, Corollary 3.3.2(d) (`arXiv:2407.14019v2`, line 962): in the displayed generating
  set of `[\Gamma_k, \Gamma_k]` for `k ≡ 0 (mod 4)`, a comma is omitted between
  `p'(x + 4 x^{2k+3} + O(x^{3k+4}))` and `p'(x + 2 x^{2k+3} + x^{3k+3} + O(x^{3k+4}))`, turning
  those two generators into their product `p'(x + 6 x^{2k+3} + x^{3k+3} + O(x^{3k+4}))`. At
  `k = 8`, every element of the resulting 5-generator subgroup has degree-`19` exact coefficient
  divisible by `6`, whereas `g₅ = [p'(x + x^{12} + O(x^{28})), p'(x + x^8 + O(x^{28}))] =
  p'(x + 4 x^{19} + O(x^{28})) ∈ [\Gamma_8, \Gamma_8]` has degree-`19` exact coefficient `4`
  (`commutator_gammaGroup_mod_four_zero_missing_comma_counterexample`). Restoring the comma gives
  the 6-generator identity (`commutator_gammaGroup_int_mod_four_eq_zero`).
-/

public section

namespace Papers.arxiv_2407_14019

open scoped commutatorElement

/-! ### Explicit commutator coefficient functions over `ℤ` (`5 ≤ k`) -/

/-- Integer commutator coefficient function in `\Gamma_k(\mathbb{Z})` for `5 ≤ k` and
`k % 4 = 3`. -/
def gammaIntCommCoeffsModThree (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
  else if i = 3 * k then α (k + 1) * β k - α k * β (k + 1)
  else 0

/-- Explicit unfolding of `gammaIntCommCoeffsModThree`. -/
theorem gammaIntCommCoeffsModThree_def (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) :
    gammaIntCommCoeffsModThree k α β i =
      if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
      else if i = 3 * k then α (k + 1) * β k - α k * β (k + 1)
      else 0 := by
  unfold gammaIntCommCoeffsModThree
  rfl

/-- Integer commutator coefficient function in `\Gamma_k(\mathbb{Z})` for `5 ≤ k` and
`k % 4 = 2`. -/
def gammaIntCommCoeffsModTwo (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
  else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
  else if i = 3 * k - 1 then α (k + 1) * β k - α k * β (k + 1)
  else 0

/-- Explicit unfolding of `gammaIntCommCoeffsModTwo`. -/
theorem gammaIntCommCoeffsModTwo_def (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) :
    gammaIntCommCoeffsModTwo k α β i =
      if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
      else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
      else if i = 3 * k - 1 then α (k + 1) * β k - α k * β (k + 1)
      else 0 := by
  unfold gammaIntCommCoeffsModTwo
  rfl

/-- Integer commutator coefficient function in `\Gamma_k(\mathbb{Z})` for `5 ≤ k` and
`k % 4 = 1`. -/
def gammaIntCommCoeffsModOne (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
  else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
  else if i = 3 * k then α (k + 2) * β k - α k * β (k + 2)
  else 0

/-- Explicit unfolding of `gammaIntCommCoeffsModOne`. -/
theorem gammaIntCommCoeffsModOne_def (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) :
    gammaIntCommCoeffsModOne k α β i =
      if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
      else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
      else if i = 3 * k then α (k + 2) * β k - α k * β (k + 2)
      else 0 := by
  unfold gammaIntCommCoeffsModOne
  rfl

/-- Integer commutator coefficient function in `\Gamma_k(\mathbb{Z})` for `5 ≤ k` and
`k % 4 = 0`. -/
def gammaIntCommCoeffsModZero (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
  else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
  else if i = 2 * k + 2 then
    3 * (α (k + 3) * β k - α k * β (k + 3)) + (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2))
  else if i = 2 * k + 3 then
    4 * (α (k + 4) * β k - α k * β (k + 4)) + 2 * (α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3))
  else if i = 3 * k + 1 then α (k + 3) * β k + β (k + 3) * α k
  else if i = 3 * k + 3 then α (k + 3) * β (k + 1) - β (k + 3) * α (k + 1)
  else 0

/-- Explicit unfolding of `gammaIntCommCoeffsModZero`. -/
theorem gammaIntCommCoeffsModZero_def (k : ℕ) (α β : ℕ → ℤ) (i : ℕ) :
    gammaIntCommCoeffsModZero k α β i =
      if i = 2 * k then α (k + 1) * β k - α k * β (k + 1)
      else if i = 2 * k + 1 then 2 * (α (k + 2) * β k - α k * β (k + 2))
      else if i = 2 * k + 2 then
        3 * (α (k + 3) * β k - α k * β (k + 3)) +
          (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2))
      else if i = 2 * k + 3 then
        4 * (α (k + 4) * β k - α k * β (k + 4)) +
          2 * (α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3))
      else if i = 3 * k + 1 then α (k + 3) * β k + β (k + 3) * α k
      else if i = 3 * k + 3 then α (k + 3) * β (k + 1) - β (k + 3) * α (k + 1)
      else 0 := by
  unfold gammaIntCommCoeffsModZero
  rfl

/-! ### Local coordinate and `ZMod 2` helpers -/

section Helpers

private theorem zmod_two_sq (x : ZMod 2) : x ^ 2 = x := by
  revert x
  decide

private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

private theorem zmod_two_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  revert x y
  decide

private theorem quotientSpanNatEquivZMod_two_mk (z : ℤ) :
    Int.quotientSpanNatEquivZMod 2 (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) z) = (z : ZMod 2) :=
  rfl

private theorem choose_two_zmod_two_of_mod_four_one {n : ℕ} (hn : n % 4 = 1) :
    (n.choose 2 : ZMod 2) = 0 := by
  set m := n / 4
  have h1 : n = 4 * m + 1 := by omega
  have h2 : n - 1 = 4 * m := by omega
  rw [Nat.choose_two_right, h2, h1,
    show (4 * m + 1) * (4 * m) = 2 * (2 * ((4 * m + 1) * m)) by ring,
    Nat.mul_div_cancel_left _ (by decide), Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
    zero_mul]

private theorem choose_two_zmod_two_of_mod_four_three {n : ℕ} (hn : n % 4 = 3) :
    (n.choose 2 : ZMod 2) = 1 := by
  set m := n / 4
  have h1 : n = 4 * m + 3 := by omega
  have h2 : n - 1 = 4 * m + 2 := by omega
  rw [Nat.choose_two_right, h2, h1,
    show (4 * m + 3) * (4 * m + 2) = 2 * (2 * (4 * m ^ 2 + 5 * m + 1) + 1) by ring,
    Nat.mul_div_cancel_left _ (by decide), Nat.cast_add, Nat.cast_mul,
    show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]

private theorem intCast_mul_sq_add_symm_zmod_two (a b : ℤ) :
    ((a * b ^ 2 + b * a ^ 2 : ℤ) : ZMod 2) = 0 := by
  push_cast
  rw [zmod_two_sq, zmod_two_sq, mul_comm (b : ZMod 2), zmod_two_add_self]

private theorem intCast_mul_sq_add_sub_zmod_two (a₁ b₁ a₂ b₂ : ℤ) :
    ((a₁ * b₁ ^ 2 + b₂ * a₂ ^ 2 : ℤ) : ZMod 2) = ((a₁ * b₁ - a₂ * b₂ : ℤ) : ZMod 2) := by
  push_cast
  rw [zmod_two_sq, zmod_two_sq, zmod_two_sub_eq_add, mul_comm (b₂ : ZMod 2)]

private theorem intCast_mul_sq_add_eq_add_zmod_two (a₁ b₁ a₂ b₂ : ℤ) :
    ((a₁ * b₁ ^ 2 + b₂ * a₂ ^ 2 : ℤ) : ZMod 2) = ((a₁ * b₁ + b₂ * a₂ : ℤ) : ZMod 2) := by
  push_cast
  rw [zmod_two_sq, zmod_two_sq]

private theorem gammaComm_exactCoeff_two_mul {k : ℕ} (hk : 5 ≤ k) (α β : ℕ → ℤ)
    {hl_d : 2 * k < reductionBound k} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 (2 * k) hl_d
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      α (k + 1) * β k - α k * β (k + 1) := by
  intro hk2
  rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β le_rfl hl_d,
    show 2 * k - k + 1 = k + 1 by omega, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.sum_singleton]
  simp only [Int.cast_id, show 2 * k - k + 1 = k + 1 by omega,
    show 2 * k - (k + 1) + 1 = k by omega]
  push_cast
  ring

private theorem gammaComm_exactCoeff_two_mul_add_one {k : ℕ} (hk : 5 ≤ k) (α β : ℕ → ℤ)
    {hl_d : 2 * k + 1 < reductionBound k} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 (2 * k + 1) hl_d
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      2 * (α (k + 2) * β k - α k * β (k + 2)) := by
  intro hk2
  rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hl_d,
    show 2 * k + 1 - k + 1 = k + 2 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp only [Int.cast_id, show 2 * k + 1 - k + 1 = k + 2 by omega,
    show 2 * k + 1 - (k + 1) + 1 = k + 1 by omega, show 2 * k + 1 - (k + 2) + 1 = k by omega]
  push_cast
  ring

private theorem gammaComm_exactCoeff_two_mul_add_two {k : ℕ} (hk : 5 ≤ k) (α β : ℕ → ℤ)
    {hl_d : 2 * k + 2 < reductionBound k} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 (2 * k + 2) hl_d
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      3 * (α (k + 3) * β k - α k * β (k + 3)) +
        (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2)) := by
  intro hk2
  rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hl_d,
    show 2 * k + 2 - k + 1 = k + 3 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.sum_singleton]
  simp only [Int.cast_id, show 2 * k + 2 - k + 1 = k + 3 by omega,
    show 2 * k + 2 - (k + 1) + 1 = k + 2 by omega, show 2 * k + 2 - (k + 2) + 1 = k + 1 by omega,
    show 2 * k + 2 - (k + 3) + 1 = k by omega]
  push_cast
  ring

private theorem gammaComm_exactCoeff_two_mul_add_three {k : ℕ} (hk : 5 ≤ k) (α β : ℕ → ℤ)
    {hl_d : 2 * k + 3 < reductionBound k} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.exactCoeff hk2 (2 * k + 3) hl_d
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      4 * (α (k + 4) * β k - α k * β (k + 4)) +
        2 * (α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3)) := by
  intro hk2
  rw [gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hl_d,
    show 2 * k + 3 - k + 1 = k + 4 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp only [Int.cast_id, show 2 * k + 3 - k + 1 = k + 4 by omega,
    show 2 * k + 3 - (k + 1) + 1 = k + 3 by omega, show 2 * k + 3 - (k + 2) + 1 = k + 2 by omega,
    show 2 * k + 3 - (k + 3) + 1 = k + 1 by omega, show 2 * k + 3 - (k + 4) + 1 = k by omega]
  push_cast
  ring

private theorem gammaComm_zmodTwoCoeff_three_mul_sub_two_eq_zero {k : ℕ} (hk : 5 ≤ k)
    (hk_odd : k % 2 = 1) (α β : ℕ → ℤ) {hld : reductionBound k ≤ 3 * k - 2}
    {hlc : 3 * k - 2 < commutatorBound k} {hodd : (3 * k - 2) % 2 = 1} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.zmodTwoCoeff hk2 (3 * k - 2) hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ = 0 := by
  intro hk2
  rw [GammaGroup.zmodTwoCoeff_def, gammaComm_modTwoCoeff_three_mul_sub_two hk hk_odd α β,
    quotientSpanNatEquivZMod_two_mk, Int.cast_mul, intCast_mul_sq_add_symm_zmod_two, mul_zero]

private theorem gammaComm_zmodTwoCoeff_three_mul_sub_one {k : ℕ} (hk : 5 ≤ k)
    (hk_even : k % 2 = 0) (α β : ℕ → ℤ) {hld : reductionBound k ≤ 3 * k - 1}
    {hlc : 3 * k - 1 < commutatorBound k} {hodd : (3 * k - 1) % 2 = 1} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.zmodTwoCoeff hk2 (3 * k - 1) hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      ((k + 1).choose 2 : ZMod 2) * ((α (k + 1) * β k - α k * β (k + 1) : ℤ) : ZMod 2) := by
  intro hk2
  rw [GammaGroup.zmodTwoCoeff_def, gammaComm_modTwoCoeff_three_mul_sub_one hk hk_even α β,
    quotientSpanNatEquivZMod_two_mk, Int.cast_mul, Int.cast_natCast,
    intCast_mul_sq_add_sub_zmod_two]

private theorem gammaComm_zmodTwoCoeff_three_mul {k : ℕ} (hk : 5 ≤ k)
    (hk_odd : k % 2 = 1) (α β : ℕ → ℤ) {hld : reductionBound k ≤ 3 * k}
    {hlc : 3 * k < commutatorBound k} {hodd : (3 * k) % 2 = 1} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.zmodTwoCoeff hk2 (3 * k) hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      (k.choose 2 : ZMod 2) * ((α (k + 1) * β k - α k * β (k + 1) : ℤ) : ZMod 2) +
        ((k + 2).choose 2 : ZMod 2) * ((α (k + 2) * β k - α k * β (k + 2) : ℤ) : ZMod 2) := by
  intro hk2
  rw [GammaGroup.zmodTwoCoeff_def, gammaComm_modTwoCoeff_three_mul hk hk_odd α β,
    quotientSpanNatEquivZMod_two_mk, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast, add_comm (α k * β (k + 1) ^ 2), intCast_mul_sq_add_sub_zmod_two,
    intCast_mul_sq_add_sub_zmod_two, mul_comm (β k) (α (k + 1)), mul_comm (β (k + 1)) (α k)]

private theorem gammaComm_zmodTwoCoeff_three_mul_add_one {k : ℕ} (hk : 5 ≤ k)
    (hk_even : k % 2 = 0) (α β : ℕ → ℤ) {hld : reductionBound k ≤ 3 * k + 1}
    {hlc : 3 * k + 1 < commutatorBound k} {hodd : (3 * k + 1) % 2 = 1} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.zmodTwoCoeff hk2 (3 * k + 1) hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      ((k + 3).choose 2 : ZMod 2) * ((α (k + 3) * β k + β (k + 3) * α k : ℤ) : ZMod 2) := by
  intro hk2
  rw [GammaGroup.zmodTwoCoeff_def, gammaComm_modTwoCoeff_three_mul_add_one_int hk hk_even α β,
    quotientSpanNatEquivZMod_two_mk, Int.cast_mul, Int.cast_natCast,
    intCast_mul_sq_add_eq_add_zmod_two]

private theorem gammaComm_zmodTwoCoeff_three_mul_add_three {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 0) (α β : ℕ → ℤ) {hld : reductionBound k ≤ 3 * k + 3}
    {hlc : 3 * k + 3 < commutatorBound k} {hodd : (3 * k + 3) % 2 = 1} :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    GammaGroup.zmodTwoCoeff hk2 (3 * k + 3) hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      ((α (k + 3) * β (k + 1) - β (k + 3) * α (k + 1) : ℤ) : ZMod 2) := by
  intro hk2
  rw [GammaGroup.zmodTwoCoeff_def, gammaComm_modTwoCoeff_three_mul_add_three hk hk4 α β,
    quotientSpanNatEquivZMod_two_mk, intCast_mul_sq_add_eq_add_zmod_two]
  push_cast
  rw [zmod_two_sub_eq_add]

private theorem gammaComm_ofCoeffs_int_eq_of_coords {k : ℕ} (hk : 5 ≤ k) (α β γ : ℕ → ℤ)
    (hγ_lt : ∀ i < 2 * k, γ i = 0)
    (hexact : ∀ l, 2 * k ≤ l → (hl_d : l < reductionBound k) →
      GammaGroup.exactCoeff ((Nat.le_add_left 2 3).trans hk) l hl_d
        ⁅GammaGroup.ofCoeffs ℤ k ((Nat.le_add_left 2 3).trans hk) α,
          GammaGroup.ofCoeffs ℤ k ((Nat.le_add_left 2 3).trans hk) β⁆ = γ l)
    (hγ_mid : ∀ l, reductionBound k ≤ l → l ≤ 3 * k - 3 → l % 2 = 1 → γ l = 0)
    (hmod : ∀ l, 3 * k - 2 ≤ l → (hld : reductionBound k ≤ l) →
      (hlc : l < commutatorBound k) → (hodd : l % 2 = 1) →
      GammaGroup.zmodTwoCoeff ((Nat.le_add_left 2 3).trans hk) l hld hlc hodd
        ⁅GammaGroup.ofCoeffs ℤ k ((Nat.le_add_left 2 3).trans hk) α,
          GammaGroup.ofCoeffs ℤ k ((Nat.le_add_left 2 3).trans hk) β⁆ = (γ l : ZMod 2)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      GammaGroup.ofCoeffs ℤ k hk2 γ := by
  intro hk2
  rw [GammaGroup.ext_coords_int hk2]
  refine ⟨fun l hkl hl_d ↦ ?_, fun l hld hlc hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk2 γ hkl hl_d]
    rcases lt_or_ge l (2 * k) with hl2k | hl2k
    · rw [gammaComm_exactCoeff_of_le_two_mul_sub_one hk α β hkl (by omega), hγ_lt l hl2k]
    · exact hexact l hl2k hl_d
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk2 γ hld hlc hodd]
    rcases le_or_gt l (3 * k - 3) with hl3 | hl3
    · rw [GammaGroup.zmodTwoCoeff_def,
        gammaComm_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd, map_zero,
        hγ_mid l hld hl3 hodd, Int.cast_zero]
    · exact hmod l (by omega) hld hlc hodd

end Helpers

/-! ### Explicit commutators in `GammaGroup ℤ k hk2` (`5 ≤ k`) -/

/-- Explicit commutator formula in `GammaGroup ℤ k hk2` for `5 ≤ k` and `k % 4 = 3`. -/
theorem gammaIntComm_ofCoeffs_mod_four_eq_three {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3)
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      GammaGroup.ofCoeffs ℤ k hk2 (gammaIntCommCoeffsModThree k α β) := by
  have hk_odd : k % 2 = 1 := by omega
  have hrb : reductionBound k = 2 * k + 1 := by rw [reductionBound_def, ite_eq_left hk4]
  have hcb : commutatorBound k = 3 * k + 1 := by rw [commutatorBound_def, ite_eq_left hk_odd]
  refine gammaComm_ofCoeffs_int_eq_of_coords hk α β (gammaIntCommCoeffsModThree k α β)
    (fun i hi ↦ ?_) (fun l hl2k hl_d ↦ ?_) (fun l hld hl3 _ ↦ ?_) (fun l hl3 hld hlc hodd ↦ ?_)
  · rw [gammaIntCommCoeffsModThree_def]; split_ifs <;> omega
  · have hl_eq : l = 2 * k := by omega
    subst hl_eq
    rw [gammaComm_exactCoeff_two_mul hk α β, gammaIntCommCoeffsModThree_def, ite_eq_left rfl]
  · rw [gammaIntCommCoeffsModThree_def]; split_ifs <;> omega
  · rcases (by omega : l = 3 * k - 2 ∨ l = 3 * k) with hl_eq | rfl
    · subst hl_eq
      rw [gammaComm_zmodTwoCoeff_three_mul_sub_two_eq_zero hk hk_odd α β,
        gammaIntCommCoeffsModThree_def, ite_eq_right (by omega), ite_eq_right (by omega),
        Int.cast_zero]
    · rw [gammaComm_zmodTwoCoeff_three_mul hk hk_odd α β,
        choose_two_zmod_two_of_mod_four_three hk4,
        choose_two_zmod_two_of_mod_four_one (by omega), one_mul, zero_mul, add_zero,
        gammaIntCommCoeffsModThree_def, ite_eq_right (by omega), ite_eq_left rfl]

/-- Explicit commutator formula in `GammaGroup ℤ k hk2` for `5 ≤ k` and `k % 4 = 2`. -/
theorem gammaIntComm_ofCoeffs_mod_four_eq_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2)
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      GammaGroup.ofCoeffs ℤ k hk2 (gammaIntCommCoeffsModTwo k α β) := by
  have hrb : reductionBound k = 2 * k + 2 := by rw [reductionBound_def]; split_ifs <;> omega
  have hcb : commutatorBound k = 3 * k + 2 := by rw [commutatorBound_def]; split_ifs <;> omega
  have hk_even : k % 2 = 0 := by omega
  refine gammaComm_ofCoeffs_int_eq_of_coords hk α β (gammaIntCommCoeffsModTwo k α β)
    (fun i hi ↦ ?_) (fun l hl2k hl_d ↦ ?_) (fun l hld hl3 _ ↦ ?_) (fun l hl3 hld hlc hodd ↦ ?_)
  · rw [gammaIntCommCoeffsModTwo_def]; split_ifs <;> omega
  · rcases (by omega : l = 2 * k ∨ l = 2 * k + 1) with rfl | rfl
    · rw [gammaComm_exactCoeff_two_mul hk α β, gammaIntCommCoeffsModTwo_def, ite_eq_left rfl]
    · rw [gammaComm_exactCoeff_two_mul_add_one hk α β, gammaIntCommCoeffsModTwo_def,
        ite_eq_right (by omega), ite_eq_left rfl]
  · rw [gammaIntCommCoeffsModTwo_def]; split_ifs <;> omega
  · rcases (by omega : l = 3 * k - 1 ∨ l = 3 * k + 1) with hl_eq | rfl
    · subst hl_eq
      rw [gammaComm_zmodTwoCoeff_three_mul_sub_one hk hk_even α β,
        choose_two_zmod_two_of_mod_four_three (by omega), one_mul, gammaIntCommCoeffsModTwo_def,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [gammaComm_zmodTwoCoeff_three_mul_add_one hk hk_even α β,
        choose_two_zmod_two_of_mod_four_one (by omega), zero_mul, gammaIntCommCoeffsModTwo_def,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Int.cast_zero]

/-- Explicit commutator formula in `GammaGroup ℤ k hk2` for `5 ≤ k` and `k % 4 = 1`. -/
theorem gammaIntComm_ofCoeffs_mod_four_eq_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1)
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      GammaGroup.ofCoeffs ℤ k hk2 (gammaIntCommCoeffsModOne k α β) := by
  have hrb : reductionBound k = 2 * k + 2 := by rw [reductionBound_def]; split_ifs <;> omega
  have hcb : commutatorBound k = 3 * k + 1 := by rw [commutatorBound_def]; split_ifs <;> omega
  have hk_odd : k % 2 = 1 := by omega
  refine gammaComm_ofCoeffs_int_eq_of_coords hk α β (gammaIntCommCoeffsModOne k α β)
    (fun i hi ↦ ?_) (fun l hl2k hl_d ↦ ?_) (fun l hld hl3 _ ↦ ?_) (fun l hl3 hld hlc hodd ↦ ?_)
  · rw [gammaIntCommCoeffsModOne_def]; split_ifs <;> omega
  · rcases (by omega : l = 2 * k ∨ l = 2 * k + 1) with rfl | rfl
    · rw [gammaComm_exactCoeff_two_mul hk α β, gammaIntCommCoeffsModOne_def, ite_eq_left rfl]
    · rw [gammaComm_exactCoeff_two_mul_add_one hk α β, gammaIntCommCoeffsModOne_def,
        ite_eq_right (by omega), ite_eq_left rfl]
  · rw [gammaIntCommCoeffsModOne_def]; split_ifs <;> omega
  · rcases (by omega : l = 3 * k - 2 ∨ l = 3 * k) with hl_eq | rfl
    · subst hl_eq
      rw [gammaComm_zmodTwoCoeff_three_mul_sub_two_eq_zero hk hk_odd α β,
        gammaIntCommCoeffsModOne_def, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Int.cast_zero]
    · rw [gammaComm_zmodTwoCoeff_three_mul hk hk_odd α β,
        choose_two_zmod_two_of_mod_four_one hk4,
        choose_two_zmod_two_of_mod_four_three (by omega), zero_mul, one_mul, zero_add,
        gammaIntCommCoeffsModOne_def, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]

/-- Explicit commutator formula in `GammaGroup ℤ k hk2` for `5 ≤ k` and `k % 4 = 0`. -/
theorem gammaIntComm_ofCoeffs_mod_four_eq_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0)
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      GammaGroup.ofCoeffs ℤ k hk2 (gammaIntCommCoeffsModZero k α β) := by
  have hrb : reductionBound k = 2 * k + 4 := by rw [reductionBound_def]; split_ifs <;> omega
  have hcb : commutatorBound k = 3 * k + 4 := by rw [commutatorBound_def]; split_ifs <;> omega
  have hk_even : k % 2 = 0 := by omega
  refine gammaComm_ofCoeffs_int_eq_of_coords hk α β (gammaIntCommCoeffsModZero k α β)
    (fun i hi ↦ ?_) (fun l hl2k hl_d ↦ ?_) (fun l hld hl3 _ ↦ ?_) (fun l hl3 hld hlc hodd ↦ ?_)
  · rw [gammaIntCommCoeffsModZero_def]; split_ifs <;> omega
  · rcases (by omega : l = 2 * k ∨ l = 2 * k + 1 ∨ l = 2 * k + 2 ∨ l = 2 * k + 3) with
      rfl | rfl | rfl | rfl
    · rw [gammaComm_exactCoeff_two_mul hk α β, gammaIntCommCoeffsModZero_def, ite_eq_left rfl]
    · rw [gammaComm_exactCoeff_two_mul_add_one hk α β, gammaIntCommCoeffsModZero_def,
        ite_eq_right (by omega), ite_eq_left rfl]
    · rw [gammaComm_exactCoeff_two_mul_add_two hk α β, gammaIntCommCoeffsModZero_def,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [gammaComm_exactCoeff_two_mul_add_three hk α β, gammaIntCommCoeffsModZero_def,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
  · rw [gammaIntCommCoeffsModZero_def]; split_ifs <;> omega
  · rcases (by omega : l = 3 * k - 1 ∨ l = 3 * k + 1 ∨ l = 3 * k + 3) with hl_eq | rfl | rfl
    · subst hl_eq
      rw [gammaComm_zmodTwoCoeff_three_mul_sub_one hk hk_even α β,
        choose_two_zmod_two_of_mod_four_one (by omega), zero_mul, gammaIntCommCoeffsModZero_def]
      split_ifs <;> first | omega | exact Int.cast_zero.symm
    · rw [gammaComm_zmodTwoCoeff_three_mul_add_one hk hk_even α β,
        choose_two_zmod_two_of_mod_four_three (by omega), one_mul, gammaIntCommCoeffsModZero_def]
      split_ifs <;> first | omega | rfl
    · rw [gammaComm_zmodTwoCoeff_three_mul_add_three hk hk4 α β, gammaIntCommCoeffsModZero_def]
      split_ifs <;> first | omega | rfl

/-! ### Generating sets of `commutator (GammaGroup ℤ k hk2)` and `k = 8` counterexample -/

section Generators

private def singleCoeff (m : ℕ) : ℕ → ℤ :=
  fun i ↦ if i = m then 1 else 0

private theorem comm_singleCoeff_mem {k : ℕ} (hk2 : 2 ≤ k) (a b : ℕ) :
    ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff a),
      GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff b)⁆ ∈
      commutator (GammaGroup ℤ k hk2) :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private theorem ofCoeffs_pow_of_vanish {k : ℕ} (hk2 : 2 ≤ k) {α : ℕ → ℤ}
    (hα : ∀ i < 2 * k, α i = 0) (n : ℕ) :
    (GammaGroup.ofCoeffs ℤ k hk2 α) ^ n =
      GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ (n : ℤ) * α i) := by
  induction n with
  | zero =>
    rw [pow_zero, ← GammaGroup.ofCoeffs_zero hk2]
    exact congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ (zero_mul (α i)).symm)
  | succ n ih =>
    rw [pow_succ, ih, GammaGroup.ofCoeffs_mul_ofCoeffs hk2
      (fun i hi ↦ by rw [hα i hi, mul_zero]) hα]
    exact congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ by push_cast; ring)

private theorem ofCoeffs_zpow_of_vanish {k : ℕ} (hk2 : 2 ≤ k) {α : ℕ → ℤ}
    (hα : ∀ i < 2 * k, α i = 0) (z : ℤ) :
    (GammaGroup.ofCoeffs ℤ k hk2 α) ^ z = GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ z * α i) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ofCoeffs_pow_of_vanish hk2 hα n]
  | negSucc n =>
    rw [zpow_negSucc, ofCoeffs_pow_of_vanish hk2 hα (n + 1),
      GammaGroup.ofCoeffs_inv_of_vanish hk2 (fun i hi ↦ by rw [hα i hi, mul_zero])]
    refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
    rw [Int.negSucc_eq]
    push_cast
    ring

private theorem commutator_gammaGroup_eq_of_le {k : ℕ} {hk2 : 2 ≤ k}
    {H : Subgroup (GammaGroup ℤ k hk2)}
    (h_le : H ≤ commutator (GammaGroup ℤ k hk2))
    (h_comm : ∀ α β : ℕ → ℤ,
      ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ ∈ H) :
    commutator (GammaGroup ℤ k hk2) = H := by
  refine le_antisymm ?_ h_le
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 x
  obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk2 y
  exact h_comm α β

private theorem commutator_gammaGroup_eq_closure_pair {k : ℕ} (hk2 : 2 ≤ k) (γ₁ γ₂ : ℕ → ℤ)
    (hγ₁ : ∀ i < 2 * k, γ₁ i = 0) (hγ₂ : ∀ i < 2 * k, γ₂ i = 0)
    (hg₁ : GammaGroup.ofCoeffs ℤ k hk2 γ₁ ∈ commutator (GammaGroup ℤ k hk2))
    (hg₂ : GammaGroup.ofCoeffs ℤ k hk2 γ₂ ∈ commutator (GammaGroup ℤ k hk2))
    (hspan : ∀ α β : ℕ → ℤ, ∃ c₁ c₂ : ℤ,
      ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
        GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ c₁ * γ₁ i + c₂ * γ₂ i)) :
    commutator (GammaGroup ℤ k hk2) =
      Subgroup.closure {GammaGroup.ofCoeffs ℤ k hk2 γ₁, GammaGroup.ofCoeffs ℤ k hk2 γ₂} := by
  set S : Set (GammaGroup ℤ k hk2) :=
    {GammaGroup.ofCoeffs ℤ k hk2 γ₁, GammaGroup.ofCoeffs ℤ k hk2 γ₂}
  refine commutator_gammaGroup_eq_of_le ?_ fun α β ↦ ?_
  · rw [Subgroup.closure_le]
    intro g hg
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hg₁
    · exact hg₂
  · obtain ⟨c₁, c₂, heq⟩ := hspan α β
    have hmem : (GammaGroup.ofCoeffs ℤ k hk2 γ₁) ^ c₁ * (GammaGroup.ofCoeffs ℤ k hk2 γ₂) ^ c₂ ∈
        Subgroup.closure S :=
      mul_mem (zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) c₁)
        (zpow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) c₂)
    rw [ofCoeffs_zpow_of_vanish hk2 hγ₁, ofCoeffs_zpow_of_vanish hk2 hγ₂,
      GammaGroup.ofCoeffs_mul_ofCoeffs hk2 (fun i hi ↦ by rw [hγ₁ i hi, mul_zero])
        (fun i hi ↦ by rw [hγ₂ i hi, mul_zero])] at hmem
    exact heq ▸ hmem

/-- For `5 ≤ k` and `k % 4 = 3`, `commutator (GammaGroup ℤ k hk2)` is the cyclic subgroup
generated by `ofCoeffs (x^{2k} + x^{3k})`. -/
theorem commutator_gammaGroup_int_mod_four_eq_three {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    commutator (GammaGroup ℤ k hk2) =
      Subgroup.zpowers
        (GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k ∨ i = 3 * k then 1 else 0)) := by
  intro hk2
  set γ : ℕ → ℤ := fun i ↦ if i = 2 * k ∨ i = 3 * k then 1 else 0
  have hγ : ∀ i < 2 * k, γ i = 0 := fun i hi ↦ by dsimp only [γ]; split_ifs <;> omega
  refine commutator_gammaGroup_eq_of_le (Subgroup.zpowers_le.mpr ?_) fun α β ↦ ?_
  · have heq : GammaGroup.ofCoeffs ℤ k hk2 γ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 1)),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_three hk hk4]
      refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
      rw [gammaIntCommCoeffsModThree_def]
      dsimp only [γ, singleCoeff]
      split_ifs <;> omega
    exact heq ▸ comm_singleCoeff_mem hk2 (k + 1) k
  · rw [Subgroup.mem_zpowers_iff]
    refine ⟨α (k + 1) * β k - α k * β (k + 1), ?_⟩
    rw [ofCoeffs_zpow_of_vanish hk2 hγ, gammaIntComm_ofCoeffs_mod_four_eq_three hk hk4]
    refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
    rw [gammaIntCommCoeffsModThree_def]
    dsimp only [γ]
    split_ifs <;> omega

/-- For `5 ≤ k` and `k % 4 = 2`, `commutator (GammaGroup ℤ k hk2)` is generated by
`ofCoeffs (x^{2k} + x^{3k-1})` and `ofCoeffs (2 x^{2k+1})`. -/
theorem commutator_gammaGroup_int_mod_four_eq_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    commutator (GammaGroup ℤ k hk2) =
      Subgroup.closure
        {GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k ∨ i = 3 * k - 1 then 1 else 0),
         GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k + 1 then 2 else 0)} := by
  intro hk2
  set γ₁ : ℕ → ℤ := fun i ↦ if i = 2 * k ∨ i = 3 * k - 1 then 1 else 0
  set γ₂ : ℕ → ℤ := fun i ↦ if i = 2 * k + 1 then 2 else 0
  refine commutator_gammaGroup_eq_closure_pair hk2 γ₁ γ₂
    (fun i hi ↦ by dsimp only [γ₁]; split_ifs <;> omega)
    (fun i hi ↦ by dsimp only [γ₂]; split_ifs <;> omega) ?_ ?_ fun α β ↦ ?_
  · have heq : GammaGroup.ofCoeffs ℤ k hk2 γ₁ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 1)),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_two hk hk4]
      refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
      rw [gammaIntCommCoeffsModTwo_def]
      dsimp only [γ₁, singleCoeff]
      split_ifs <;> omega
    exact heq ▸ comm_singleCoeff_mem hk2 (k + 1) k
  · have heq : GammaGroup.ofCoeffs ℤ k hk2 γ₂ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 2)),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_two hk hk4]
      refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
      rw [gammaIntCommCoeffsModTwo_def]
      dsimp only [γ₂, singleCoeff]
      split_ifs <;> omega
    exact heq ▸ comm_singleCoeff_mem hk2 (k + 2) k
  · refine ⟨α (k + 1) * β k - α k * β (k + 1), α (k + 2) * β k - α k * β (k + 2), ?_⟩
    rw [gammaIntComm_ofCoeffs_mod_four_eq_two hk hk4]
    refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
    rw [gammaIntCommCoeffsModTwo_def]
    dsimp only [γ₁, γ₂]
    split_ifs <;> omega

/-- For `5 ≤ k` and `k % 4 = 1`, `commutator (GammaGroup ℤ k hk2)` is generated by
`ofCoeffs (x^{2k})` and `ofCoeffs (2 x^{2k+1} + x^{3k})`. -/
theorem commutator_gammaGroup_int_mod_four_eq_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    commutator (GammaGroup ℤ k hk2) =
      Subgroup.closure
        {GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k then 1 else 0),
         GammaGroup.ofCoeffs ℤ k hk2
           (fun i ↦ if i = 2 * k + 1 then 2 else if i = 3 * k then 1 else 0)} := by
  intro hk2
  set γ₁ : ℕ → ℤ := fun i ↦ if i = 2 * k then 1 else 0
  set γ₂ : ℕ → ℤ := fun i ↦ if i = 2 * k + 1 then 2 else if i = 3 * k then 1 else 0
  refine commutator_gammaGroup_eq_closure_pair hk2 γ₁ γ₂
    (fun i hi ↦ by dsimp only [γ₁]; split_ifs <;> omega)
    (fun i hi ↦ by dsimp only [γ₂]; split_ifs <;> omega) ?_ ?_ fun α β ↦ ?_
  · have heq : GammaGroup.ofCoeffs ℤ k hk2 γ₁ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 1)),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_one hk hk4]
      refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
      rw [gammaIntCommCoeffsModOne_def]
      dsimp only [γ₁, singleCoeff]
      split_ifs <;> omega
    exact heq ▸ comm_singleCoeff_mem hk2 (k + 1) k
  · have heq : GammaGroup.ofCoeffs ℤ k hk2 γ₂ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 2)),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_one hk hk4]
      refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
      rw [gammaIntCommCoeffsModOne_def]
      dsimp only [γ₂, singleCoeff]
      split_ifs <;> omega
    exact heq ▸ comm_singleCoeff_mem hk2 (k + 2) k
  · refine ⟨α (k + 1) * β k - α k * β (k + 1), α (k + 2) * β k - α k * β (k + 2), ?_⟩
    rw [gammaIntComm_ofCoeffs_mod_four_eq_one hk hk4]
    refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
    rw [gammaIntCommCoeffsModOne_def]
    dsimp only [γ₁, γ₂]
    split_ifs <;> omega

private def modZeroVec (k : ℕ) (v₀ v₁ v₂ v₃ v₄ v₅ : ℤ) (i : ℕ) : ℤ :=
  if i = 2 * k then v₀
  else if i = 2 * k + 1 then v₁
  else if i = 2 * k + 2 then v₂
  else if i = 2 * k + 3 then v₃
  else if i = 3 * k + 1 then v₄
  else if i = 3 * k + 3 then v₅
  else 0

private theorem gammaIntCommCoeffsModZero_eq_modZeroVec (k : ℕ) (α β : ℕ → ℤ) :
    gammaIntCommCoeffsModZero k α β =
      modZeroVec k (α (k + 1) * β k - α k * β (k + 1))
        (2 * (α (k + 2) * β k - α k * β (k + 2)))
        (3 * (α (k + 3) * β k - α k * β (k + 3)) +
          (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2)))
        (4 * (α (k + 4) * β k - α k * β (k + 4)) +
          2 * (α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3)))
        (α (k + 3) * β k + β (k + 3) * α k)
        (α (k + 3) * β (k + 1) - β (k + 3) * α (k + 1)) := by
  funext i
  exact gammaIntCommCoeffsModZero_def k α β i

private theorem modZeroVec_vanish (k : ℕ) (v₀ v₁ v₂ v₃ v₄ v₅ : ℤ) {i : ℕ} (hi : i < 2 * k) :
    modZeroVec k v₀ v₁ v₂ v₃ v₄ v₅ i = 0 := by
  dsimp only [modZeroVec]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem ofCoeffs_modZeroVec_mul {k : ℕ} (hk2 : 2 ≤ k)
    (a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : ℤ) :
    GammaGroup.ofCoeffs ℤ k hk2 (modZeroVec k a₀ a₁ a₂ a₃ a₄ a₅) *
      GammaGroup.ofCoeffs ℤ k hk2 (modZeroVec k b₀ b₁ b₂ b₃ b₄ b₅) =
      GammaGroup.ofCoeffs ℤ k hk2
        (modZeroVec k (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅)) := by
  rw [GammaGroup.ofCoeffs_mul_ofCoeffs hk2 (fun _ hi ↦ modZeroVec_vanish k _ _ _ _ _ _ hi)
    (fun _ hi ↦ modZeroVec_vanish k _ _ _ _ _ _ hi)]
  refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
  dsimp only [modZeroVec]
  split_ifs <;> ring

private theorem ofCoeffs_modZeroVec_zpow {k : ℕ} (hk2 : 2 ≤ k) (a₀ a₁ a₂ a₃ a₄ a₅ z : ℤ) :
    (GammaGroup.ofCoeffs ℤ k hk2 (modZeroVec k a₀ a₁ a₂ a₃ a₄ a₅)) ^ z =
      GammaGroup.ofCoeffs ℤ k hk2
        (modZeroVec k (z * a₀) (z * a₁) (z * a₂) (z * a₃) (z * a₄) (z * a₅)) := by
  rw [ofCoeffs_zpow_of_vanish hk2 (fun _ hi ↦ modZeroVec_vanish k _ _ _ _ _ _ hi)]
  refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
  dsimp only [modZeroVec]
  split_ifs <;> ring

@[simp]
private theorem singleCoeff_add_eq (k a b : ℕ) :
    singleCoeff (k + a) (k + b) = if b = a then 1 else 0 := by
  dsimp only [singleCoeff]
  by_cases h : b = a
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right h]

@[simp]
private theorem singleCoeff_add_zero_right (k a : ℕ) :
    singleCoeff (k + a) k = if 0 = a then 1 else 0 := by
  simpa using singleCoeff_add_eq k a 0

@[simp]
private theorem singleCoeff_zero_add (k b : ℕ) :
    singleCoeff k (k + b) = if b = 0 then 1 else 0 := by
  simpa using singleCoeff_add_eq k 0 b

@[simp]
private theorem singleCoeff_self (k : ℕ) : singleCoeff k k = 1 :=
  ite_eq_left rfl

/-- Commutator-product identity isolating the `x^{3k+1}` generator in `GammaGroup ℤ k hk2` when
`5 ≤ k` and `k % 4 = 0`:
`⁅ofCoeffs (x^{k+3}), ofCoeffs (x^k)⁆ * ⁅ofCoeffs (x^{k+2}), ofCoeffs (x^{k+1})⁆ ^ (-3 : ℤ) =
ofCoeffs (x^{3k+1})`. -/
theorem gammaInt_comm_three_mul_add_one_generator {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    ⁅GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = k + 3 then 1 else 0),
      GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = k then 1 else 0)⁆ *
    ⁅GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = k + 2 then 1 else 0),
      GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = k + 1 then 1 else 0)⁆ ^ (-3 : ℤ) =
      GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 3 * k + 1 then 1 else 0) := by
  intro hk2
  change ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 3)),
      GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff k)⁆ *
    ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 2)),
      GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff (k + 1))⁆ ^ (-3 : ℤ) = _
  rw [gammaIntComm_ofCoeffs_mod_four_eq_zero hk hk4,
    gammaIntComm_ofCoeffs_mod_four_eq_zero hk hk4, gammaIntCommCoeffsModZero_eq_modZeroVec,
    gammaIntCommCoeffsModZero_eq_modZeroVec]
  simp only [singleCoeff_add_eq, singleCoeff_add_zero_right, singleCoeff_zero_add,
    singleCoeff_self, reduceCtorEq, Nat.reduceEqDiff, reduceIte]
  rw [ofCoeffs_modZeroVec_zpow hk2, ofCoeffs_modZeroVec_mul hk2]
  refine congrArg (GammaGroup.ofCoeffs ℤ k hk2) (funext fun i ↦ ?_)
  dsimp only [modZeroVec]
  split_ifs <;> omega

/-- For `5 ≤ k` and `k % 4 = 0`, `commutator (GammaGroup ℤ k hk2)` is generated by the six
elements corresponding to `x^{2k}`, `2 x^{2k+1}`, `x^{2k+2}`, `x^{3k+1}`, `4 x^{2k+3}`, and
`2 x^{2k+3} + x^{3k+3}`. -/
theorem commutator_gammaGroup_int_mod_four_eq_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    commutator (GammaGroup ℤ k hk2) =
      Subgroup.closure
        {GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k then 1 else 0),
         GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k + 1 then 2 else 0),
         GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k + 2 then 1 else 0),
         GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 3 * k + 1 then 1 else 0),
         GammaGroup.ofCoeffs ℤ k hk2 (fun i ↦ if i = 2 * k + 3 then 4 else 0),
         GammaGroup.ofCoeffs ℤ k hk2
           (fun i ↦ if i = 2 * k + 3 then 2 else if i = 3 * k + 3 then 1 else 0)} := by
  intro hk2
  set γ₁ : ℕ → ℤ := fun i ↦ if i = 2 * k then 1 else 0
  set γ₂ : ℕ → ℤ := fun i ↦ if i = 2 * k + 1 then 2 else 0
  set γ₃ : ℕ → ℤ := fun i ↦ if i = 2 * k + 2 then 1 else 0
  set γ₄ : ℕ → ℤ := fun i ↦ if i = 3 * k + 1 then 1 else 0
  set γ₅ : ℕ → ℤ := fun i ↦ if i = 2 * k + 3 then 4 else 0
  set γ₆ : ℕ → ℤ := fun i ↦ if i = 2 * k + 3 then 2 else if i = 3 * k + 3 then 1 else 0
  have hγ₁ : γ₁ = modZeroVec k 1 0 0 0 0 0 := funext fun _ ↦ by
    dsimp only [γ₁, modZeroVec]; split_ifs <;> omega
  have hγ₂ : γ₂ = modZeroVec k 0 2 0 0 0 0 := funext fun _ ↦ by
    dsimp only [γ₂, modZeroVec]; split_ifs <;> omega
  have hγ₃ : γ₃ = modZeroVec k 0 0 1 0 0 0 := funext fun _ ↦ by
    dsimp only [γ₃, modZeroVec]; split_ifs <;> omega
  have hγ₄ : γ₄ = modZeroVec k 0 0 0 0 1 0 := funext fun _ ↦ by
    dsimp only [γ₄, modZeroVec]; split_ifs <;> omega
  have hγ₅ : γ₅ = modZeroVec k 0 0 0 4 0 0 := funext fun _ ↦ by
    dsimp only [γ₅, modZeroVec]; split_ifs <;> omega
  have hγ₆ : γ₆ = modZeroVec k 0 0 0 2 0 1 := funext fun _ ↦ by
    dsimp only [γ₆, modZeroVec]; split_ifs <;> omega
  set g₁ := GammaGroup.ofCoeffs ℤ k hk2 γ₁
  set g₂ := GammaGroup.ofCoeffs ℤ k hk2 γ₂
  set g₃ := GammaGroup.ofCoeffs ℤ k hk2 γ₃
  set g₄ := GammaGroup.ofCoeffs ℤ k hk2 γ₄
  set g₅ := GammaGroup.ofCoeffs ℤ k hk2 γ₅
  set g₆ := GammaGroup.ofCoeffs ℤ k hk2 γ₆
  set S : Set (GammaGroup ℤ k hk2) := {g₁, g₂, g₃, g₄, g₅, g₆}
  have hcomm_vec (a b : ℕ) {γ : ℕ → ℤ}
      (heval : gammaIntCommCoeffsModZero k (singleCoeff a) (singleCoeff b) = γ) :
      GammaGroup.ofCoeffs ℤ k hk2 γ ∈ commutator (GammaGroup ℤ k hk2) := by
    have heq : GammaGroup.ofCoeffs ℤ k hk2 γ =
        ⁅GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff a),
          GammaGroup.ofCoeffs ℤ k hk2 (singleCoeff b)⁆ := by
      rw [gammaIntComm_ofCoeffs_mod_four_eq_zero hk hk4, heval]
    exact heq ▸ comm_singleCoeff_mem hk2 a b
  refine commutator_gammaGroup_eq_of_le ?_ fun α β ↦ ?_
  · rw [Subgroup.closure_le]
    intro g hg
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcomm_vec (k + 1) k (by rw [gammaIntCommCoeffsModZero_eq_modZeroVec, hγ₁]; simp)
    · exact hcomm_vec (k + 2) k (by rw [gammaIntCommCoeffsModZero_eq_modZeroVec, hγ₂]; simp)
    · exact hcomm_vec (k + 2) (k + 1) (by rw [gammaIntCommCoeffsModZero_eq_modZeroVec, hγ₃]; simp)
    · rw [show g₄ = _ from (gammaInt_comm_three_mul_add_one_generator hk hk4).symm]
      exact mul_mem (comm_singleCoeff_mem hk2 (k + 3) k)
        (zpow_mem (comm_singleCoeff_mem hk2 (k + 2) (k + 1)) (-3))
    · exact hcomm_vec (k + 4) k (by rw [gammaIntCommCoeffsModZero_eq_modZeroVec, hγ₅]; simp)
    · exact hcomm_vec (k + 3) (k + 1) (by rw [gammaIntCommCoeffsModZero_eq_modZeroVec, hγ₆]; simp)
  · set c₁ := α (k + 1) * β k - α k * β (k + 1)
    set c₂ := α (k + 2) * β k - α k * β (k + 2)
    set c₃ := 3 * (α (k + 3) * β k - α k * β (k + 3)) +
      (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2))
    set c₄ := α (k + 3) * β k + β (k + 3) * α k
    set c₅ := α (k + 4) * β k - α k * β (k + 4)
    set c₆ := α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3)
    have hs (x : GammaGroup ℤ k hk2) (hx : x ∈ S) : x ∈ Subgroup.closure S :=
      Subgroup.subset_closure hx
    have hmem : g₁ ^ c₁ * g₂ ^ c₂ * g₃ ^ c₃ * g₄ ^ c₄ * g₅ ^ c₅ * g₆ ^ c₆ ∈
        Subgroup.closure S :=
      mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
        (zpow_mem (hs g₁ (by simp [S])) c₁)
        (zpow_mem (hs g₂ (by simp [S])) c₂))
        (zpow_mem (hs g₃ (by simp [S])) c₃))
        (zpow_mem (hs g₄ (by simp [S])) c₄))
        (zpow_mem (hs g₅ (by simp [S])) c₅))
        (zpow_mem (hs g₆ (by simp [S])) c₆)
    suffices heq : ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
        g₁ ^ c₁ * g₂ ^ c₂ * g₃ ^ c₃ * g₄ ^ c₄ * g₅ ^ c₅ * g₆ ^ c₆ from
      heq ▸ hmem
    dsimp only [g₁, g₂, g₃, g₄, g₅, g₆]
    rw [hγ₁, hγ₂, hγ₃, hγ₄, hγ₅, hγ₆, ofCoeffs_modZeroVec_zpow hk2,
      ofCoeffs_modZeroVec_zpow hk2, ofCoeffs_modZeroVec_zpow hk2, ofCoeffs_modZeroVec_zpow hk2,
      ofCoeffs_modZeroVec_zpow hk2, ofCoeffs_modZeroVec_zpow hk2, ofCoeffs_modZeroVec_mul hk2,
      ofCoeffs_modZeroVec_mul hk2, ofCoeffs_modZeroVec_mul hk2, ofCoeffs_modZeroVec_mul hk2,
      ofCoeffs_modZeroVec_mul hk2, gammaIntComm_ofCoeffs_mod_four_eq_zero hk hk4,
      gammaIntCommCoeffsModZero_eq_modZeroVec]
    exact congrArg (GammaGroup.ofCoeffs ℤ k hk2)
      (by congr 1 <;> dsimp only [c₁, c₂, c₃, c₄, c₅, c₆] <;> ring)

/-- Counterexample at `k = 8` (`5 ≤ 8`, `8 % 4 = 0`): if the comma between the fifth generator
`g₅ = ofCoeffs (4 x^{19})` and sixth generator `g₆ = ofCoeffs (2 x^{19} + x^{27})` is omitted so
that `{g₅, g₆}` is replaced by `{g₅ * g₆}`, then `g₅ = ⁅ofCoeffs (x^{12}), ofCoeffs (x^8)⁆` lies
in `commutator (GammaGroup ℤ 8 hk2)` but not in `Subgroup.closure {g₁, g₂, g₃, g₄, g₅ * g₆}`. -/
theorem commutator_gammaGroup_mod_four_zero_missing_comma_counterexample :
    let hk2 : 2 ≤ 8 := by decide
    let g₁ := GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 2 * 8 then 1 else 0)
    let g₂ := GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 2 * 8 + 1 then 2 else 0)
    let g₃ := GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 2 * 8 + 2 then 1 else 0)
    let g₄ := GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 3 * 8 + 1 then 1 else 0)
    let g₅ := GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 2 * 8 + 3 then 4 else 0)
    let g₆ := GammaGroup.ofCoeffs ℤ 8 hk2
      (fun i ↦ if i = 2 * 8 + 3 then 2 else if i = 3 * 8 + 3 then 1 else 0)
    g₅ = ⁅GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 12 then 1 else 0),
          GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 8 then 1 else 0)⁆ ∧
      g₅ ∈ commutator (GammaGroup ℤ 8 hk2) ∧
      g₅ ∉ Subgroup.closure ({g₁, g₂, g₃, g₄, g₅ * g₆} : Set (GammaGroup ℤ 8 hk2)) ∧
      commutator (GammaGroup ℤ 8 hk2) ≠
        Subgroup.closure ({g₁, g₂, g₃, g₄, g₅ * g₆} : Set (GammaGroup ℤ 8 hk2)) := by
  intro hk2 g₁ g₂ g₃ g₄ g₅ g₆
  have hk8 : 5 ≤ 8 := by decide
  have hk4 : 8 % 4 = 0 := by decide
  have h19 : 19 < reductionBound 8 := by decide
  have hg₅_eq : g₅ = ⁅GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 12 then 1 else 0),
      GammaGroup.ofCoeffs ℤ 8 hk2 (fun i ↦ if i = 8 then 1 else 0)⁆ := by
    rw [gammaIntComm_ofCoeffs_mod_four_eq_zero hk8 hk4]
    refine congrArg (GammaGroup.ofCoeffs ℤ 8 hk2) (funext fun i ↦ ?_)
    rw [gammaIntCommCoeffsModZero_def]
    split_ifs <;> omega
  have hg₅_comm : g₅ ∈ commutator (GammaGroup ℤ 8 hk2) :=
    hg₅_eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let H6 : Subgroup (GammaGroup ℤ 8 hk2) :=
    { carrier := {x | x ∈ gammaTwoMulSubgroup ℤ 8 hk2 ∧
        (6 : ℤ) ∣ GammaGroup.exactCoeff hk2 19 h19 x}
      one_mem' := ⟨(gammaTwoMulSubgroup ℤ 8 hk2).one_mem, by
        rw [GammaGroup.exactCoeff_one hk2 (by decide) h19]
        exact dvd_zero 6⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨(gammaTwoMulSubgroup ℤ 8 hk2).mul_mem ha.1 hb.1, by
        rw [exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk2 ha.1 hb.1 (by decide) h19]
        exact dvd_add ha.2 hb.2⟩
      inv_mem' := fun {a} ha ↦ by
        have hinv_mem : a⁻¹ ∈ gammaTwoMulSubgroup ℤ 8 hk2 :=
          (gammaTwoMulSubgroup ℤ 8 hk2).inv_mem ha.1
        refine ⟨hinv_mem, ?_⟩
        have hsum : GammaGroup.exactCoeff hk2 19 h19 a + GammaGroup.exactCoeff hk2 19 h19 a⁻¹ =
            0 := by
          rw [← exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk2 ha.1 hinv_mem (by decide) h19,
            mul_inv_cancel, GammaGroup.exactCoeff_one hk2 (by decide) h19]
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact dvd_neg.mpr ha.2 }
  have hzero_mem {γ : ℕ → ℤ} (hvan : ∀ i < 2 * 8, γ i = 0) (h0 : γ 19 = 0) :
      GammaGroup.ofCoeffs ℤ 8 hk2 γ ∈ H6 :=
    ⟨ofCoeffs_mem_gammaTwoMulSubgroup hk2 hvan, by
      rw [GammaGroup.exactCoeff_ofCoeffs hk2 γ (by decide) h19, h0]
      exact dvd_zero 6⟩
  have hle : Subgroup.closure ({g₁, g₂, g₃, g₄, g₅ * g₆} : Set (GammaGroup ℤ 8 hk2)) ≤ H6 := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hg₅_mem : g₅ ∈ gammaTwoMulSubgroup ℤ 8 hk2 :=
      ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ by split_ifs <;> omega
    have hg₆_mem : g₆ ∈ gammaTwoMulSubgroup ℤ 8 hk2 :=
      ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ by split_ifs <;> omega
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hzero_mem (fun i hi ↦ by split_ifs <;> omega) rfl
    · exact hzero_mem (fun i hi ↦ by split_ifs <;> omega) rfl
    · exact hzero_mem (fun i hi ↦ by split_ifs <;> omega) rfl
    · exact hzero_mem (fun i hi ↦ by split_ifs <;> omega) rfl
    · refine ⟨(gammaTwoMulSubgroup ℤ 8 hk2).mul_mem hg₅_mem hg₆_mem, ?_⟩
      rw [exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk2 hg₅_mem hg₆_mem (by decide) h19,
        GammaGroup.exactCoeff_ofCoeffs hk2 _ (by decide) h19,
        GammaGroup.exactCoeff_ofCoeffs hk2 _ (by decide) h19]
      decide
  have hg₅_not_mem :
      g₅ ∉ Subgroup.closure ({g₁, g₂, g₃, g₄, g₅ * g₆} : Set (GammaGroup ℤ 8 hk2)) := by
    intro hmem
    have hdvd := (hle hmem).2
    rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ (by decide) h19] at hdvd
    revert hdvd
    decide
  have hne : commutator (GammaGroup ℤ 8 hk2) ≠
      Subgroup.closure ({g₁, g₂, g₃, g₄, g₅ * g₆} : Set (GammaGroup ℤ 8 hk2)) := by
    intro heq
    exact hg₅_not_mem (heq ▸ hg₅_comm)
  exact ⟨hg₅_eq, hg₅_comm, hg₅_not_mem, hne⟩

end Generators

end Papers.arxiv_2407_14019
