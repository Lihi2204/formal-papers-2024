module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pavez-Cornejo, "On the
   abelianization of certain groups of formal power series", arXiv:2407.14019,
   https://arxiv.org/abs/2407.14019v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14019.GammaAbelianization
public import Papers.arxiv_2407_14019.GammaFormulas

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Torsion Subgroups and Generator Independence in `H_1(\mathcal{J}_k(\mathbb{Z}))` (`5 ≤ k`)

This module formalizes the second half of Section 3.3.1 of `arXiv:2407.14019` (`v1`), determining
the exact torsion subgroup `T(H_1(\mathcal{J}_k(\mathbb{Z})))` and the orders, relations, and
minimality of the odd-degree elementary generators `\pi(X + X^{2i+1})` in
`JenningsAbelianization ℤ k` for every `5 ≤ k`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntGeFiveModThreeEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntGeFiveModTwoEquiv`,
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntGeFiveModOneEquiv`, and
  `Papers.arxiv_2407_14019.torsionJenningsAbelianizationIntGeFiveModZeroEquiv`: explicit
  multiplicative group isomorphisms identifying `CommGroup.torsion (JenningsAbelianization ℤ k)`
  for `5 ≤ k` according to `k % 4`.
* `Papers.arxiv_2407_14019.orderOf_piElem_of_mod_four_three`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_ne_of_mod_four_three`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_sdiff_of_mod_four_three`,
  `Papers.arxiv_2407_14019.orderOf_piElem_two_mul_add_one_of_mod_four_two`,
  `Papers.arxiv_2407_14019.orderOf_piElem_of_mod_four_two`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_ne_of_mod_four_two`, and
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_sdiff_of_mod_four_two`: generator orders and
  minimal generating independence for `k % 4 = 3` and `k % 4 = 2`.
* `Papers.arxiv_2407_14019.piElem_two_mul_add_one_sq_of_mod_four_one`,
  `Papers.arxiv_2407_14019.orderOf_piElem_two_mul_add_one_of_mod_four_one`,
  `Papers.arxiv_2407_14019.piElem_three_mul_ne_one_of_mod_four_one`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_ne_of_mod_four_one`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_sdiff_of_mod_four_one`,
  `Papers.arxiv_2407_14019.piElem_two_mul_add_three_sq_of_mod_four_zero`,
  `Papers.arxiv_2407_14019.orderOf_piElem_two_mul_add_three_of_mod_four_zero`,
  `Papers.arxiv_2407_14019.piElem_three_mul_add_three_ne_one_of_mod_four_zero`,
  `Papers.arxiv_2407_14019.orderOf_piElem_two_mul_add_one_of_mod_four_zero`,
  `Papers.arxiv_2407_14019.piElem_three_mul_add_one_eq_one_of_mod_four_zero`,
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_ne_of_mod_four_zero`, and
  `Papers.arxiv_2407_14019.piElem_not_mem_closure_sdiff_of_mod_four_zero`: generator relations,
  orders, and minimal generating independence for `k % 4 = 1` and `k % 4 = 0`.

## Source correspondence

* Section 3.3.1, Proposition 3.3.3 (`arXiv:2407.14019v1`, lines 978–1015): generator orders,
  relations, and minimal generating independence in `JenningsAbelianization ℤ k` for `5 ≤ k`
  (`orderOf_piElem_of_mod_four_three` through `piElem_not_mem_closure_sdiff_of_mod_four_zero`).
* Section 3.3.1, Theorem 3.3.4 (`\label{thm:tors}`, `arXiv:2407.14019v1`, lines 1021–1038): exact
  structure of `T(H_1(\mathcal{J}_k(\mathbb{Z})))` for `5 ≤ k` across the four residue classes
  modulo `4` (`torsionJenningsAbelianizationIntGeFiveMod{Three,Two,One,Zero}Equiv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14019

open scoped commutatorElement

/-! ### Local coordinate, arithmetic, and retraction helpers -/

section Helpers

private noncomputable abbrev cExact {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hi : i < reductionBound k)
    (x : GammaGroup ℤ k hk) : ℤ :=
  GammaGroup.exactCoeff hk i hi x

private noncomputable abbrev cMod2 {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : GammaGroup ℤ k hk) : ZMod 2 :=
  GammaGroup.zmodTwoCoeff hk i hid hic hodd x

private theorem cExact_sub_mul {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hik : k ≤ i)
    (hi : i < reductionBound k) (x y : ↥(gammaTwoMulSubgroup ℤ k hk)) :
    cExact hk i hi (x * y).1 = cExact hk i hi x.1 + cExact hk i hi y.1 :=
  exactCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 hik hi

private theorem cExact_sub_zpow {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hik : k ≤ i)
    (hi : i < reductionBound k) (x : ↥(gammaTwoMulSubgroup ℤ k hk)) (n : ℤ) :
    cExact hk i hi (x ^ n).1 = n * cExact hk i hi x.1 := by
  let φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative ℤ :=
    { toFun := fun y ↦ Multiplicative.ofAdd (cExact hk i hi y.1)
      map_one' := congrArg Multiplicative.ofAdd (GammaGroup.exactCoeff_one hk (hk.trans hik) hi)
      map_mul' := fun a b ↦ congrArg Multiplicative.ofAdd (cExact_sub_mul hk i hik hi a b) }
  simpa [φ, zsmul_eq_mul] using congrArg Multiplicative.toAdd (map_zpow φ x n)

private theorem cMod2_sub_mul {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x y : ↥(gammaTwoMulSubgroup ℤ k hk)) :
    cMod2 hk i hid hic hodd (x * y).1 =
      cMod2 hk i hid hic hodd x.1 + cMod2 hk i hid hic hodd y.1 :=
  zmodTwoCoeff_mul_of_mem_gammaTwoMulSubgroup hk x.2 y.2 hid hic hodd

private theorem cMod2_sub_zpow {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hid : reductionBound k ≤ i)
    (hic : i < commutatorBound k) (hodd : i % 2 = 1) (x : ↥(gammaTwoMulSubgroup ℤ k hk))
    (n : ℤ) :
    cMod2 hk i hid hic hodd (x ^ n).1 = (n : ZMod 2) * cMod2 hk i hid hic hodd x.1 := by
  let φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative (ZMod 2) :=
    { toFun := fun y ↦ Multiplicative.ofAdd (cMod2 hk i hid hic hodd y.1)
      map_one' := congrArg Multiplicative.ofAdd (GammaGroup.zmodTwoCoeff_one hk i hid hic hodd)
      map_mul' := fun a b ↦ congrArg Multiplicative.ofAdd (cMod2_sub_mul hk i hid hic hodd a b) }
  simpa [φ, Int.zsmul_eq_mul] using congrArg Multiplicative.toAdd (map_zpow φ x n)

private theorem ext_twoMul_coords {k : ℕ} (hk : 2 ≤ k) {x y : ↥(gammaTwoMulSubgroup ℤ k hk)}
    (hexact : ∀ i, 2 * k ≤ i → (hid : i < reductionBound k) →
      cExact hk i hid x.1 = cExact hk i hid y.1)
    (hmod2 : ∀ i (hid : reductionBound k ≤ i) (hic : i < commutatorBound k) (hodd : i % 2 = 1),
      cMod2 hk i hid hic hodd x.1 = cMod2 hk i hid hic hodd y.1) :
    x.1 = y.1 := by
  rw [GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, hmod2⟩
  rcases lt_or_ge i (2 * k) with hi2k | hi2k
  · rw [(mem_gammaTwoMulSubgroup_iff hk).mp x.2 i hik hi2k,
      (mem_gammaTwoMulSubgroup_iff hk).mp y.2 i hik hi2k]
  · exact hexact i hi2k hid

private def mkMulOfAddHom {G A : Type*} [Group G] [AddGroup A] (f : G → A) (h1 : f 1 = 0)
    (hmul : ∀ x y, f (x * y) = f x + f y) : G →* Multiplicative A where
  toFun x := Multiplicative.ofAdd (f x)
  map_one' := by rw [h1, ofAdd_zero]
  map_mul' x y := by rw [hmul, ofAdd_add]

@[simp]
private theorem toAdd_mkMulOfAddHom {G A : Type*} [Group G] [AddGroup A] (f : G → A)
    (h1 : f 1 = 0) (hmul : ∀ x y, f (x * y) = f x + f y) (x : G) :
    Multiplicative.toAdd (mkMulOfAddHom f h1 hmul x) = f x := rfl

private theorem gamma_commutator_subgroupOf_le_ker {k : ℕ} (hk : 2 ≤ k) {A : Type*} [AddGroup A]
    (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (hcomm : ∀ α β : ℕ → ℤ, Multiplicative.toAdd (φ ⟨⁅GammaGroup.ofCoeffs ℤ k hk α,
      GammaGroup.ofCoeffs ℤ k hk β⁆, commutator_gammaGroup_le_gammaTwoMulSubgroup hk
        (Subgroup.commutator_mem_commutator trivial trivial)⟩) = 0) :
    (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) ≤ φ.ker := by
  have hK : commutator (GammaGroup ℤ k hk) ≤ φ.ker.map (gammaTwoMulSubgroup ℤ k hk).subtype := by
    rw [commutator_def, Subgroup.commutator_le]
    intro f _ g _
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    exact ⟨⟨_, commutator_gammaGroup_le_gammaTwoMulSubgroup hk
      (Subgroup.commutator_mem_commutator trivial trivial)⟩,
      Multiplicative.toAdd.injective (hcomm α β), rfl⟩
  rintro ⟨x, hxH⟩ hxN
  obtain ⟨⟨_, _⟩, hy_ker, rfl⟩ := hK hxN
  exact hy_ker

private theorem zmod_two_sq (x : ZMod 2) : x ^ 2 = x := by revert x; decide
private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private theorem zmod_two_sub_eq_add (x y : ZMod 2) : x - y = x + y := by revert x y; decide

private def zmodTwoToFourHom : ZMod 2 →+ ZMod 4 where
  toFun z := (2 : ZMod 4) * (z.val : ZMod 4)
  map_zero' := by decide
  map_add' x y := by revert x y; decide

private theorem zmodFour_castHom_zmodTwoToFour (z : ZMod 2) :
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (zmodTwoToFourHom z) = 0 := by
  revert z; decide

private theorem zmodTwoToFourHom_intCast (n : ℤ) :
    zmodTwoToFourHom (n : ZMod 2) = (2 : ZMod 4) * (n : ZMod 4) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : ((m + m : ℤ) : ZMod 2) = 0 := by push_cast; exact zmod_two_add_self (m : ZMod 2)
    rw [hm2, map_zero]; push_cast
    rw [show (2 : ZMod 4) * ((m : ZMod 4) + (m : ZMod 4)) = (4 : ZMod 4) * (m : ZMod 4) by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul]
  · have hm2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    rw [hm2, show zmodTwoToFourHom 1 = 2 by decide]; push_cast
    rw [show (2 : ZMod 4) * (2 * (m : ZMod 4) + 1) = (4 : ZMod 4) * (m : ZMod 4) + 2 by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]

private theorem two_mul_sub_zmodTwoToFour (u v : ℤ) :
    ((2 * (u - v) : ℤ) : ZMod 4) - zmodTwoToFourHom ((u : ZMod 2) + (v : ZMod 2)) = 0 := by
  rw [show (u : ZMod 2) + (v : ZMod 2) = ((u + v : ℤ) : ZMod 2) by push_cast; rfl,
    zmodTwoToFourHom_intCast]
  push_cast
  rw [show (2 : ZMod 4) * ((u : ZMod 4) - (v : ZMod 4)) - 2 * ((u : ZMod 4) + (v : ZMod 4)) =
      -(4 : ZMod 4) * (v : ZMod 4) by ring, show (4 : ZMod 4) = 0 by decide]
  simp

private theorem choose_two_zmod_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ZMod 2) = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    have hm : (m : ZMod 2) = if m % 2 = 1 then 1 else 0 := by
      apply ZMod.val_injective; rw [ZMod.val_natCast]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> decide
    rw [hm]; split_ifs <;> first | decide | omega

private theorem zmodTwo_of_modTwoCoeff_int {k : ℕ} (hk : 2 ≤ k) {i : ℕ}
    (hid : reductionBound k ≤ i) (hic : i < commutatorBound k) (hodd : i % 2 = 1)
    {x : GammaGroup ℤ k hk} {a : ℤ}
    (h : GammaGroup.modTwoCoeff hk i hid hic hodd x =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) a) :
    cMod2 hk i hid hic hodd x = (a : ZMod 2) := by
  rw [cMod2, GammaGroup.zmodTwoCoeff_def, h]; rfl

private theorem ofCoeffs_jkElem_int {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (hkn : k ≤ n) (r : ℤ) :
    jkToGamma ℤ k hk (jkElem ℤ hk n hkn r) =
      GammaGroup.ofCoeffs ℤ k hk (fun i ↦ if i = n then r else 0) := by
  rw [GammaGroup.ext_coords hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, jkElem_coe,
      coeff_jenningsElem, ite_eq_right (by omega), zero_add]
  · rw [GammaGroup.modTwoCoeff_jkToGamma, GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
      jkElem_coe, coeff_jenningsElem,
      ite_eq_right (by have := le_reductionBound k; omega), zero_add]

private theorem exactCoeff_comm_two_mul {k : ℕ} (hk : 5 ≤ k) {hd : 2 * k < reductionBound k}
    (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    cExact hk2 (2 * k) hd ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      α (k + 1) * β k - α k * β (k + 1) := by
  intro hk2
  rw [cExact, gammaComm_exactCoeff_of_lt_reductionBound hk α β le_rfl hd,
    show 2 * k - k + 1 = k + 1 by omega,
    show Finset.Icc k (k + 1) = {k, k + 1} by ext j; simp; omega, Finset.sum_pair (by omega),
    show 2 * k - k + 1 = k + 1 by omega, show 2 * k - (k + 1) + 1 = k by omega]
  push_cast; ring

private theorem exactCoeff_comm_two_mul_add_one {k : ℕ} (hk : 5 ≤ k)
    {hd : 2 * k + 1 < reductionBound k} (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    cExact hk2 (2 * k + 1) hd ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      2 * (α (k + 2) * β k - α k * β (k + 2)) := by
  intro hk2
  rw [cExact, gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hd,
    show 2 * k + 1 - k + 1 = k + 2 by omega,
    show Finset.Icc k (k + 2) = {k, k + 1, k + 2} by ext j; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_pair (by omega),
    show 2 * k + 1 - k + 1 = k + 2 by omega, show 2 * k + 1 - (k + 1) + 1 = k + 1 by omega,
    show 2 * k + 1 - (k + 2) + 1 = k by omega]
  push_cast; ring

private theorem exactCoeff_comm_two_mul_add_two {k : ℕ} (hk : 5 ≤ k)
    {hd : 2 * k + 2 < reductionBound k} (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    cExact hk2 (2 * k + 2) hd ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      3 * (α (k + 3) * β k - α k * β (k + 3)) + (α (k + 2) * β (k + 1) - α (k + 1) * β (k + 2)) :=
  by
  intro hk2
  rw [cExact, gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hd,
    show 2 * k + 2 - k + 1 = k + 3 by omega,
    show Finset.Icc k (k + 3) = {k, k + 1, k + 2, k + 3} by ext j; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega),
    show 2 * k + 2 - k + 1 = k + 3 by omega, show 2 * k + 2 - (k + 1) + 1 = k + 2 by omega,
    show 2 * k + 2 - (k + 2) + 1 = k + 1 by omega, show 2 * k + 2 - (k + 3) + 1 = k by omega]
  push_cast; ring

private theorem exactCoeff_comm_two_mul_add_three {k : ℕ} (hk : 5 ≤ k)
    {hd : 2 * k + 3 < reductionBound k} (α β : ℕ → ℤ) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    cExact hk2 (2 * k + 3) hd ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      4 * (α (k + 4) * β k - α k * β (k + 4)) +
        2 * (α (k + 3) * β (k + 1) - α (k + 1) * β (k + 3)) := by
  intro hk2
  rw [cExact, gammaComm_exactCoeff_of_lt_reductionBound hk α β (by omega) hd,
    show 2 * k + 3 - k + 1 = k + 4 by omega,
    show Finset.Icc k (k + 4) = {k, k + 1, k + 2, k + 3, k + 4} by ext j; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_pair (by omega),
    show 2 * k + 3 - k + 1 = k + 4 by omega, show 2 * k + 3 - (k + 1) + 1 = k + 3 by omega,
    show 2 * k + 3 - (k + 2) + 1 = k + 2 by omega, show 2 * k + 3 - (k + 3) + 1 = k + 1 by omega,
    show 2 * k + 3 - (k + 4) + 1 = k by omega]
  push_cast; ring

private theorem cMod2_comm_ofCoeffs {k : ℕ} (hk : 5 ≤ k) (α β : ℕ → ℤ) {l : ℕ}
    (hld : reductionBound k ≤ l) (hlc : l < commutatorBound k) (hodd : l % 2 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    cMod2 hk2 l hld hlc hodd ⁅GammaGroup.ofCoeffs ℤ k hk2 α, GammaGroup.ofCoeffs ℤ k hk2 β⁆ =
      if l = 3 * k - 1 ∧ k % 4 = 2 then
        (α (k + 1) : ZMod 2) * (β k : ZMod 2) + (β (k + 1) : ZMod 2) * (α k : ZMod 2)
      else if l = 3 * k ∧ k % 4 = 3 then
        (α k : ZMod 2) * (β (k + 1) : ZMod 2) + (β k : ZMod 2) * (α (k + 1) : ZMod 2)
      else if l = 3 * k ∧ k % 4 = 1 then
        (α (k + 2) : ZMod 2) * (β k : ZMod 2) + (β (k + 2) : ZMod 2) * (α k : ZMod 2)
      else if l = 3 * k + 1 ∧ k % 4 = 0 then
        (α (k + 3) : ZMod 2) * (β k : ZMod 2) + (β (k + 3) : ZMod 2) * (α k : ZMod 2)
      else if l = 3 * k + 3 ∧ k % 4 = 0 then
        (α (k + 3) : ZMod 2) * (β (k + 1) : ZMod 2) + (β (k + 3) : ZMod 2) * (α (k + 1) : ZMod 2)
      else 0 := by
  intro hk2
  have hcb := commutatorBound_def k
  by_cases hl3 : l ≤ 3 * k - 3
  · rw [cMod2, GammaGroup.zmodTwoCoeff_def,
      gammaComm_modTwoCoeff_of_le_three_mul_sub_three hk α β hld hl3 hodd, map_zero]
    split_ifs <;> first | rfl | omega
  rcases eq_or_ne l (3 * k - 2) with rfl | h32
  · rw [zmodTwo_of_modTwoCoeff_int hk2 _ _ _
      (gammaComm_modTwoCoeff_three_mul_sub_two hk (by omega) α β)]
    have h0 : ((α k * β k ^ 2 + β k * α k ^ 2 : ℤ) : ZMod 2) = 0 := by
      push_cast; rw [zmod_two_sq, zmod_two_sq, mul_comm (β k : ZMod 2), zmod_two_add_self]
    push_cast at h0 ⊢; rw [h0, mul_zero]; split_ifs <;> first | rfl | omega
  rcases eq_or_ne l (3 * k - 1) with rfl | h31
  · rw [zmodTwo_of_modTwoCoeff_int hk2 _ _ _
      (gammaComm_modTwoCoeff_three_mul_sub_one hk (by omega) α β)]
    push_cast; rw [choose_two_zmod_two (k + 1), zmod_two_sq, zmod_two_sq]
    by_cases h2 : k % 4 = 2
    · rw [ite_eq_left (by omega), one_mul, ite_eq_left ⟨rfl, h2⟩]
    · rw [ite_eq_right (by omega), zero_mul]; split_ifs <;> first | rfl | omega
  rcases eq_or_ne l (3 * k) with rfl | h30
  · rw [zmodTwo_of_modTwoCoeff_int hk2 _ _ _ (gammaComm_modTwoCoeff_three_mul hk (by omega) α β)]
    push_cast; rw [choose_two_zmod_two k, choose_two_zmod_two (k + 2), zmod_two_sq, zmod_two_sq,
      zmod_two_sq, zmod_two_sq]
    by_cases h3 : k % 4 = 3
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ⟨rfl, h3⟩]; ring
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩]; ring
  rcases eq_or_ne l (3 * k + 1) with rfl | h3p1
  · rw [zmodTwo_of_modTwoCoeff_int hk2 _ _ _
      (gammaComm_modTwoCoeff_three_mul_add_one_int hk (by omega) α β)]
    push_cast; rw [choose_two_zmod_two (k + 3), zmod_two_sq, zmod_two_sq]
    by_cases h0 : k % 4 = 0
    · rw [ite_eq_left (by omega), one_mul, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ⟨rfl, h0⟩]
    · rw [ite_eq_right (by omega), zero_mul]; split_ifs <;> first | rfl | omega
  · have hk0 : k % 4 = 0 ∧ l = 3 * k + 3 := by split_ifs at hcb <;> omega
    rcases hk0 with ⟨h0, rfl⟩
    rw [zmodTwo_of_modTwoCoeff_int hk2 _ _ _ (gammaComm_modTwoCoeff_three_mul_add_three hk h0 α β)]
    push_cast; rw [zmod_two_sq, zmod_two_sq, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, h0⟩]

private noncomputable def commGen {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    ↥(gammaTwoMulSubgroup ℤ k hk) :=
  ⟨⁅GammaGroup.ofCoeffs ℤ k hk (fun i ↦ if i = k + a then 1 else 0),
    GammaGroup.ofCoeffs ℤ k hk (fun i ↦ if i = k + b then 1 else 0)⁆,
    commutator_gammaGroup_le_gammaTwoMulSubgroup hk
      (Subgroup.commutator_mem_commutator trivial trivial)⟩

private theorem commGen_mem_comm {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    (commGen hk a b).1 ∈ commutator (GammaGroup ℤ k hk) :=
  Subgroup.commutator_mem_commutator trivial trivial

private theorem shift_eq_iff (k c a : ℕ) : (k + c = k + a) ↔ c = a := Nat.add_left_cancel_iff
private theorem shift_zero_iff (k a : ℕ) : (k = k + a) ↔ 0 = a := by omega

private theorem jkElem_gamma_mem {k : ℕ} (hk : 2 ≤ k) {d : ℕ} (hd : 2 * k ≤ d) :
    jkToGamma ℤ k hk (jkElem ℤ hk d (by omega) 1) ∈ gammaTwoMulSubgroup ℤ k hk :=
  ⟨jkElem ℤ hk d (by omega) 1, jkElem_mem_jenningsSubgroup hk (by omega) hd 1, rfl⟩

private noncomputable def gammaTwoMulElem {k : ℕ} (hk : 2 ≤ k) (d : ℕ) (hd : 2 * k ≤ d) :
    ↥(gammaTwoMulSubgroup ℤ k hk) :=
  ⟨jkToGamma ℤ k hk (jkElem ℤ hk d (by omega) 1), jkElem_gamma_mem hk hd⟩

private theorem gammaTwoMulElem_congr {k d₁ d₂ : ℕ} (hk : 2 ≤ k) (hd₁ : 2 * k ≤ d₁)
    (hd₂ : 2 * k ≤ d₂) (heq : d₁ = d₂) :
    gammaTwoMulElem hk d₁ hd₁ = gammaTwoMulElem hk d₂ hd₂ := by subst heq; rfl

private noncomputable def torsionEquivOfRetraction {k : ℕ} (hk : 5 ≤ k) {M : Type*} [Group M]
    (φ : ↥(gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) →* M)
    (hker : (commutator (GammaGroup ℤ k ((Nat.le_add_left 2 3).trans hk))).subgroupOf
      (gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) = φ.ker)
    (hsurj : Function.Surjective φ) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃* M :=
  ((gammaTwoMulQuotCommutatorEquivTorsion (R := ℤ)
    ((Nat.le_add_left 2 3).trans hk)).symm).trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj))

private theorem gammaToAbelianization_eq_iff_retract {k : ℕ} (hk : 2 ≤ k) {M : Type*} [Group M]
    (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* M)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (x y : ↥(gammaTwoMulSubgroup ℤ k hk)) :
    gammaToAbelianization ℤ k hk x.1 = gammaToAbelianization ℤ k hk y.1 ↔ φ x = φ y := by
  constructor <;> intro h
  · have hmem : x * y⁻¹ ∈ φ.ker := by
      rw [← hker, Subgroup.mem_subgroupOf, ← ker_gammaToAbelianization hk, MonoidHom.mem_ker,
        Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h, mul_inv_cancel]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hmem
  · have hmem : x * y⁻¹ ∈ (commutator (GammaGroup ℤ k hk)).subgroupOf
        (gammaTwoMulSubgroup ℤ k hk) := by
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rwa [Subgroup.mem_subgroupOf, ← ker_gammaToAbelianization hk, MonoidHom.mem_ker,
      Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_eq_one] at hmem

private theorem piElem_sq_eq_of_retract {k d₁ d₂ : ℕ} (hk : 2 ≤ k) (hd₁ : 2 * k ≤ d₁)
    (hd₂ : 2 * k ≤ d₂) {A : Type*} [AddGroup A]
    (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hsq : (2 : ℕ) • Multiplicative.toAdd (φ (gammaTwoMulElem hk d₁ hd₁)) =
      Multiplicative.toAdd (φ (gammaTwoMulElem hk d₂ hd₂))) :
    (jenningsAbelianizationMk ℤ k (jkElem ℤ hk d₁ (by omega) 1)) ^ 2 =
      jenningsAbelianizationMk ℤ k (jkElem ℤ hk d₂ (by omega) 1) := by
  have hcast : gammaToAbelianization ℤ k hk (gammaTwoMulElem hk d₁ hd₁ ^ 2).1 =
      gammaToAbelianization ℤ k hk (gammaTwoMulElem hk d₂ hd₂).1 := by
    rw [gammaToAbelianization_eq_iff_retract hk φ hker]
    exact Multiplicative.toAdd.injective (by rw [map_pow, toAdd_pow]; exact hsq)
  simpa only [gammaTwoMulElem, Subgroup.coe_pow, map_pow, gammaToAbelianization_jkToGamma]
    using hcast

private theorem piElem_eq_one_of_retract {k d : ℕ} (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    {A : Type*} [AddGroup A] (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (h0 : Multiplicative.toAdd (φ (gammaTwoMulElem hk d hd)) = 0) :
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk d (by omega) 1) = 1 := by
  have hcast : gammaToAbelianization ℤ k hk (gammaTwoMulElem hk d hd).1 =
      gammaToAbelianization ℤ k hk (1 : ↥(gammaTwoMulSubgroup ℤ k hk)).1 := by
    rw [gammaToAbelianization_eq_iff_retract hk φ hker, map_one]
    exact Multiplicative.toAdd.injective h0
  simpa only [gammaTwoMulElem, Subgroup.coe_one, map_one, gammaToAbelianization_jkToGamma]
    using hcast

private theorem piElem_ne_one_of_retract {k d : ℕ} (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    {A : Type*} [AddGroup A] (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hne : Multiplicative.toAdd (φ (gammaTwoMulElem hk d hd)) ≠ 0) :
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk d (by omega) 1) ≠ 1 := fun h1 ↦ by
  have hcast : gammaToAbelianization ℤ k hk (gammaTwoMulElem hk d hd).1 =
      gammaToAbelianization ℤ k hk (1 : ↥(gammaTwoMulSubgroup ℤ k hk)).1 := by
    simpa only [gammaTwoMulElem, Subgroup.coe_one, map_one, gammaToAbelianization_jkToGamma]
      using h1
  rw [gammaToAbelianization_eq_iff_retract hk φ hker, map_one] at hcast
  exact hne (congrArg Multiplicative.toAdd hcast)

private theorem orderOf_piElem_eq_two_of_retract {k d : ℕ} (hk : 2 ≤ k) (hd : 2 * k ≤ d)
    {A : Type*} [AddGroup A] (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hsq : (2 : ℕ) • Multiplicative.toAdd (φ (gammaTwoMulElem hk d hd)) = 0)
    (hne : Multiplicative.toAdd (φ (gammaTwoMulElem hk d hd)) ≠ 0) :
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk d (by omega) 1)) = 2 := by
  refine orderOf_eq_prime ?_ (piElem_ne_one_of_retract hk hd φ hker hne)
  have hcast : gammaToAbelianization ℤ k hk (gammaTwoMulElem hk d hd ^ 2).1 =
      gammaToAbelianization ℤ k hk (1 : ↥(gammaTwoMulSubgroup ℤ k hk)).1 := by
    rw [gammaToAbelianization_eq_iff_retract hk φ hker, map_pow, map_one]
    exact Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; exact hsq)
  simpa only [gammaTwoMulElem, Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one,
    gammaToAbelianization_jkToGamma] using hcast

private theorem orderOf_eq_four_of_dvd_four_sq_ne_one {G : Type*} [Group G] {g : G}
    (hdvd : orderOf g ∣ 4) (hsq : g ^ 2 ≠ 1) : orderOf g = 4 := by
  have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have h1 : orderOf g ≠ 1 := fun h ↦ hsq (by rw [orderOf_eq_one_iff.mp h, one_pow])
  have h2 : orderOf g ≠ 2 := fun h ↦ hsq (h ▸ pow_orderOf_eq_one g)
  have h3 : orderOf g ≠ 3 := fun h ↦ absurd (h ▸ hdvd) (by decide)
  omega

private theorem piElem_not_mem_closure_of_proj {k u i : ℕ} (hk : 2 ≤ k) {A B : Type*}
    [AddGroup A] [AddGroup B] (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative A)
    (f : A → B) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hki : k ≤ i)
    (hother : ∀ j (hkj : k ≤ j), j ≤ u → j ≠ i →
      f (Multiplicative.toAdd (φ (gammaTwoMulElem hk (2 * j + 1) (by omega)))) = 0)
    (hself : f (Multiplicative.toAdd (φ (gammaTwoMulElem hk (2 * i + 1) (by omega)))) ≠ 0) :
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j), j ≤ u ∧ j ≠ i ∧
          z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * j + 1) (by omega) 1)} := by
  let p : Multiplicative A →* Multiplicative B :=
    mkMulOfAddHom (fun z ↦ f (Multiplicative.toAdd z)) (by rw [toAdd_one, hf0])
      (fun x y ↦ by rw [toAdd_mul, hfadd])
  let K : Subgroup (JenningsAbelianization ℤ k) :=
    (((p.comp φ).ker).map (gammaTwoMulSubgroup ℤ k hk).subtype).map (gammaToAbelianization ℤ k hk)
  have hleK : Subgroup.closure
      {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j), j ≤ u ∧ j ≠ i ∧
        z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * j + 1) (by omega) 1)} ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, hkj, hju, hji, rfl⟩
    refine ⟨(gammaTwoMulElem hk (2 * j + 1) (by omega)).1,
      ⟨gammaTwoMulElem hk (2 * j + 1) (by omega),
        Multiplicative.toAdd.injective (hother j hkj hju hji), rfl⟩,
      gammaToAbelianization_jkToGamma hk _⟩
  intro hmem
  obtain ⟨_, ⟨y, hy_ker, rfl⟩, hy_eq⟩ := hleK hmem
  have hφ : φ y = φ (gammaTwoMulElem hk (2 * i + 1) (by omega)) :=
    (gammaToAbelianization_eq_iff_retract hk φ hker y _).mp
      (hy_eq.trans (gammaToAbelianization_jkToGamma hk _).symm)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, hφ] at hy_ker
  exact hself (congrArg Multiplicative.toAdd hy_ker)

private theorem piElem_not_mem_closure_sdiff_of_ne {k u i : ℕ} (hk : 2 ≤ k) (hki : k ≤ i)
    (hne : jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j), j ≤ u ∧ j ≠ i ∧
          z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * j + 1) (by omega) 1)}) :
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        ({z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j), j ≤ u ∧
          z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * j + 1) (by omega) 1)} \
          {jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1)}) := by
  intro hmem
  refine hne (Subgroup.closure_mono ?_ hmem)
  rintro _ ⟨⟨j, hkj, hju, rfl⟩, hne'⟩
  exact ⟨j, hkj, hju, fun h ↦ hne' (by subst h; rfl), rfl⟩

private theorem orderOf_of_piZModTwoRetract {k m i : ℕ} (hk : 2 ≤ k)
    (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative (Fin m → ZMod 2))
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hki : k ≤ i) (him : i - k < m)
    (hodd : ∀ t : Fin m, Multiplicative.toAdd (φ (gammaTwoMulElem hk (2 * i + 1) (by omega))) t =
      if k + t.1 = i then 1 else 0) :
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1)) = 2 :=
  orderOf_piElem_eq_two_of_retract hk (by omega) φ hker
    (funext fun t ↦ by
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_mul])
    fun h0 ↦ by
      have ht := congrFun h0 ⟨i - k, him⟩
      rw [hodd ⟨i - k, him⟩, Pi.zero_apply, ite_eq_left (by dsimp only; omega)] at ht
      exact one_ne_zero ht

private theorem not_mem_closure_of_piZModTwoRetract {k m u i : ℕ} (hk : 2 ≤ k)
    (φ : ↥(gammaTwoMulSubgroup ℤ k hk) →* Multiplicative (Fin m → ZMod 2))
    (hker : (commutator (GammaGroup ℤ k hk)).subgroupOf (gammaTwoMulSubgroup ℤ k hk) = φ.ker)
    (hki : k ≤ i) (him : i - k < m)
    (hodd : ∀ {j : ℕ} (hkj : k ≤ j) (t : Fin m),
      Multiplicative.toAdd (φ (gammaTwoMulElem hk (2 * j + 1) (by omega))) t =
        if k + t.1 = j then 1 else 0) :
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j), j ≤ u ∧ j ≠ i ∧
          z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk (2 * j + 1) (by omega) 1)} := by
  let t₀ : Fin m := ⟨i - k, him⟩
  refine piElem_not_mem_closure_of_proj hk φ (fun v ↦ v t₀) rfl (fun _ _ ↦ rfl) hker hki
    (fun j hkj _ hji ↦ ?_) ?_
  · rw [hodd hkj t₀, ite_eq_right (by dsimp [t₀]; omega)]
  · rw [hodd hki t₀, ite_eq_left (by dsimp [t₀]; omega)]; exact one_ne_zero

end Helpers

/-! ### Case 1: `k ≥ 5` with `k % 4 = 3` (`d_k = 2k + 1`, `c_k = 3k + 1`) -/

section ModThree

private theorem bounds_of_mod_three {k : ℕ} (hk4 : k % 4 = 3) :
    reductionBound k = 2 * k + 1 ∧ commutatorBound k = 3 * k + 1 :=
  ⟨by rw [reductionBound_def, ite_eq_left hk4], by rw [commutatorBound_def, ite_eq_left (by omega)]⟩

private noncomputable def retractModThree {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) :
    ↥(gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) →*
      Multiplicative (Fin ((k + 1) / 2) → ZMod 2) :=
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  let hdk := (bounds_of_mod_three hk4).1
  let hck := (bounds_of_mod_three hk4).2
  mkMulOfAddHom
    (fun x t ↦
      let d := 2 * (k + t.1) + 1
      cMod2 hk2 d (by omega) (by omega) (by omega) x.1 -
        if d = 3 * k then (cExact hk2 (2 * k) (by omega) x.1 : ZMod 2) else 0)
    (funext fun t ↦ by
      simp only [Pi.zero_apply, Subgroup.coe_one, cMod2, cExact, GammaGroup.zmodTwoCoeff_one,
        GammaGroup.exactCoeff_one hk2 (i := 2 * k) (by omega) (by omega), Int.cast_zero, ite_self,
        sub_self])
    (fun x y ↦ funext fun t ↦ by
      simp only [Pi.add_apply,
        cMod2_sub_mul hk2 (2 * (k + t.1) + 1) (by omega) (by omega) (by omega) x y,
        cExact_sub_mul hk2 (2 * k) (by omega) (by omega) x y, Int.cast_add]
      split_ifs <;> ring)

private theorem retractModThree_surjective {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) :
    Function.Surjective (retractModThree hk hk4) := by
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  obtain ⟨hdk, hck⟩ := bounds_of_mod_three hk4
  intro y
  set v : Fin ((k + 1) / 2) → ZMod 2 := Multiplicative.toAdd y
  let α : ℕ → ℤ := fun i ↦
    if h : 2 * k + 1 ≤ i ∧ i < 3 * k + 1 ∧ i % 2 = 1 then
      ((v ⟨(i - (2 * k + 1)) / 2, by omega⟩).val : ℤ)
    else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ k hk2 α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ dite_eq_right (by omega)⟩, ?_⟩
  apply Multiplicative.toAdd.injective; funext t
  dsimp only [retractModThree, toAdd_mkMulOfAddHom, cMod2, cExact]
  rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega),
    GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega)]
  have hd : α (2 * (k + t.1) + 1) = ((v t).val : ℤ) := by
    dsimp only [α]; rw [dite_eq_left ⟨by omega, by omega, by omega⟩]
    exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext (by dsimp only; omega))
  rw [hd, show α (2 * k) = 0 from dite_eq_right (by omega), Int.cast_zero, ite_self, sub_zero,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem retractModThree_ker {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (commutator (GammaGroup ℤ k hk2)).subgroupOf (gammaTwoMulSubgroup ℤ k hk2) =
      (retractModThree hk hk4).ker := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_three hk4
  apply le_antisymm
  · refine gamma_commutator_subgroupOf_le_ker hk2 (retractModThree hk hk4)
      fun α β ↦ funext fun t ↦ ?_
    dsimp only [retractModThree, toAdd_mkMulOfAddHom, Pi.zero_apply]
    rw [cMod2_comm_ofCoeffs hk, exactCoeff_comm_two_mul hk]
    by_cases hd3k : 2 * (k + t.1) + 1 = 3 * k
    · rw [ite_eq_right (by omega), ite_eq_left ⟨hd3k, hk4⟩, ite_eq_left hd3k]
      push_cast; rw [zmod_two_sub_eq_add, zmod_two_sub_eq_add]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · simp only [ite_eq_right hd3k, sub_zero]; split_ifs <;> first | rfl | omega
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ k hk2)
    have hfun := congrFun (congrArg Multiplicative.toAdd hker)
    let a := cExact hk2 (2 * k) (by omega) x
    let P : ↥(gammaTwoMulSubgroup ℤ k hk2) := commGen hk2 1 0 ^ a
    suffices hx_eq : x = P.1 from hx_eq ▸ zpow_mem (commGen_mem_comm hk2 1 0) a
    refine ext_twoMul_coords hk2 (x := ⟨x, hx⟩) (y := P) (fun i hi2k hid ↦ ?_)
      (fun i hid hic hodd ↦ ?_)
    · obtain rfl : i = 2 * k := by omega
      simp only [P, commGen, cExact_sub_zpow hk2 (2 * k) (by omega) hid,
        exactCoeff_comm_two_mul hk, shift_eq_iff, shift_zero_iff]; simp [a]
    · simp only [P, commGen, cMod2_sub_zpow hk2 i hid hic hodd, cMod2_comm_ofCoeffs hk,
        shift_eq_iff, shift_zero_iff]
      let t : Fin ((k + 1) / 2) := ⟨(i - (2 * k + 1)) / 2, by omega⟩
      have ht_eq : 2 * (k + t.1) + 1 = i := by dsimp [t]; omega
      have hft := hfun t
      dsimp only [retractModThree, toAdd_mkMulOfAddHom, toAdd_one, Pi.zero_apply] at hft
      simp only [ht_eq] at hft
      by_cases hi3k : i = 3 * k
      · subst hi3k; rw [ite_eq_left rfl, sub_eq_zero] at hft; simp [hk4, hft, a]
      · rw [ite_eq_right hi3k, sub_zero] at hft; simp [hk4, hi3k, hft]

/-- Explicit torsion isomorphism for `5 ≤ k` with `k % 4 = 3`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (Fin ((k + 1) / 2) → ZMod 2)`. -/
noncomputable def torsionJenningsAbelianizationIntGeFiveModThreeEquiv {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 3) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (Fin ((k + 1) / 2) → ZMod 2) :=
  torsionEquivOfRetraction hk (retractModThree hk hk4) (retractModThree_ker hk hk4)
    (retractModThree_surjective hk hk4)

private theorem retractModThree_jkElem_odd {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) {j : ℕ}
    (hkj : k ≤ j) (t : Fin ((k + 1) / 2)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    Multiplicative.toAdd (retractModThree hk hk4 (gammaTwoMulElem hk2 (2 * j + 1) (by omega))) t =
      if k + t.1 = j then 1 else 0 := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_three hk4
  dsimp only [retractModThree, gammaTwoMulElem, toAdd_mkMulOfAddHom, cMod2, cExact]
  rw [ofCoeffs_jkElem_int hk2 (2 * j + 1) (by omega) 1,
    GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega),
    GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega)]
  split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 3` and `k ≤ i ≤ (3 * k - 1) / 2`, the generator
`\pi(X + X^{2i+1})` has order `2` in `JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_of_mod_four_three {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3) {i : ℕ}
    (hki : k ≤ i) (hi : i ≤ (3 * k - 1) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)) = 2 :=
  orderOf_of_piZModTwoRetract ((Nat.le_add_left 2 3).trans hk) (retractModThree hk hk4)
    (retractModThree_ker hk hk4) hki (by omega) (retractModThree_jkElem_odd hk hk4 hki)

/-- For `5 ≤ k` with `k % 4 = 3` and `k ≤ i ≤ (3 * k - 1) / 2`, `\pi(X + X^{2i+1})` does not lie
in the subgroup generated by `{\pi(X + X^{2j+1}) | k ≤ j ≤ (3 * k - 1) / 2, j ≠ i}`. -/
theorem piElem_not_mem_closure_ne_of_mod_four_three {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 1) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 1) / 2 ∧ j ≠ i ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} :=
  not_mem_closure_of_piZModTwoRetract ((Nat.le_add_left 2 3).trans hk) (retractModThree hk hk4)
    (retractModThree_ker hk hk4) hki (by omega) (retractModThree_jkElem_odd hk hk4)

/-- Set-difference form of generator independence for `5 ≤ k` with `k % 4 = 3`:
`\pi(X + X^{2i+1}) ∉ Subgroup.closure (S \ {\pi(X + X^{2i+1})})`. -/
theorem piElem_not_mem_closure_sdiff_of_mod_four_three {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 3)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 1) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        ({z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 1) / 2 ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} \
          {jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)}) :=
  piElem_not_mem_closure_sdiff_of_ne ((Nat.le_add_left 2 3).trans hk) hki
    (piElem_not_mem_closure_ne_of_mod_four_three hk hk4 hki hi)

end ModThree

/-! ### Case 2: `k ≥ 5` with `k % 4 = 2` (`d_k = 2k + 2`, `c_k = 3k + 2`) -/

section ModTwo

private theorem bounds_of_mod_two {k : ℕ} (hk4 : k % 4 = 2) :
    reductionBound k = 2 * k + 2 ∧ commutatorBound k = 3 * k + 2 :=
  ⟨by rw [reductionBound_def, ite_eq_right (by omega), ite_eq_right (by omega)],
    by rw [commutatorBound_def, ite_eq_right (by omega), ite_eq_left hk4]⟩

private noncomputable def retractModTwo {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) :
    ↥(gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) →*
      Multiplicative (Fin ((k + 2) / 2) → ZMod 2) :=
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  let hdk := (bounds_of_mod_two hk4).1
  let hck := (bounds_of_mod_two hk4).2
  mkMulOfAddHom
    (fun x t ↦
      if ht0 : t.1 = 0 then (cExact hk2 (2 * k + 1) (by omega) x.1 : ZMod 2)
      else
        let d := 2 * (k + t.1) + 1
        cMod2 hk2 d (by omega) (by omega) (by omega) x.1 -
          if d = 3 * k - 1 then (cExact hk2 (2 * k) (by omega) x.1 : ZMod 2) else 0)
    (funext fun t ↦ by
      dsimp only [Pi.zero_apply, Subgroup.coe_one]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left ht0, cExact, GammaGroup.exactCoeff_one hk2 (by omega) (by omega),
          Int.cast_zero]
      · rw [dite_eq_right ht0, cMod2, cExact, GammaGroup.zmodTwoCoeff_one,
          GammaGroup.exactCoeff_one hk2 (by omega) (by omega), Int.cast_zero, ite_self, sub_self])
    (fun x y ↦ funext fun t ↦ by
      dsimp only [Pi.add_apply]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left ht0, dite_eq_left ht0, dite_eq_left ht0,
          cExact_sub_mul hk2 (2 * k + 1) (by omega) (by omega) x y, Int.cast_add]
      · rw [dite_eq_right ht0, dite_eq_right ht0, dite_eq_right ht0,
          cMod2_sub_mul hk2 (2 * (k + t.1) + 1) (by omega) (by omega) (by omega) x y,
          cExact_sub_mul hk2 (2 * k) (by omega) (by omega) x y, Int.cast_add]
        split_ifs <;> ring)

private theorem retractModTwo_surjective {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) :
    Function.Surjective (retractModTwo hk hk4) := by
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  obtain ⟨hdk, hck⟩ := bounds_of_mod_two hk4
  intro y
  set v : Fin ((k + 2) / 2) → ZMod 2 := Multiplicative.toAdd y
  let α : ℕ → ℤ := fun i ↦
    if h : 2 * k + 1 ≤ i ∧ i < 3 * k + 2 ∧ i % 2 = 1 then
      ((v ⟨(i - (2 * k + 1)) / 2, by omega⟩).val : ℤ)
    else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ k hk2 α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ dite_eq_right (by omega)⟩, ?_⟩
  apply Multiplicative.toAdd.injective; funext t
  dsimp only [retractModTwo, toAdd_mkMulOfAddHom, cMod2, cExact]
  by_cases ht0 : t.1 = 0
  · rw [dite_eq_left ht0, GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega)]
    have hval : α (2 * k + 1) = ((v t).val : ℤ) := by
      dsimp only [α]; rw [dite_eq_left ⟨by omega, by omega, by omega⟩]
      exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext (by dsimp only; omega))
    rw [hval, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [dite_eq_right ht0,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega),
      GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega)]
    have hd : α (2 * (k + t.1) + 1) = ((v t).val : ℤ) := by
      dsimp only [α]; rw [dite_eq_left ⟨by omega, by omega, by omega⟩]
      exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext (by dsimp only; omega))
    rw [hd, show α (2 * k) = 0 from dite_eq_right (by omega), Int.cast_zero, ite_self, sub_zero,
      Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem retractModTwo_ker {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (commutator (GammaGroup ℤ k hk2)).subgroupOf (gammaTwoMulSubgroup ℤ k hk2) =
      (retractModTwo hk hk4).ker := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_two hk4
  apply le_antisymm
  · refine gamma_commutator_subgroupOf_le_ker hk2 (retractModTwo hk hk4)
      fun α β ↦ funext fun t ↦ ?_
    dsimp only [retractModTwo, toAdd_mkMulOfAddHom, Pi.zero_apply]
    by_cases ht0 : t.1 = 0
    · rw [dite_eq_left ht0, exactCoeff_comm_two_mul_add_one hk α β]
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · rw [dite_eq_right ht0, cMod2_comm_ofCoeffs hk, exactCoeff_comm_two_mul hk]
      by_cases hd31 : 2 * (k + t.1) + 1 = 3 * k - 1
      · rw [ite_eq_left ⟨hd31, hk4⟩, ite_eq_left hd31]
        push_cast; rw [zmod_two_sub_eq_add, zmod_two_sub_eq_add]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      · simp only [ite_eq_right hd31, sub_zero]; split_ifs <;> first | rfl | omega
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ k hk2)
    have hfun := congrFun (congrArg Multiplicative.toAdd hker)
    have h0 := hfun ⟨0, by omega⟩
    dsimp only [retractModTwo, toAdd_mkMulOfAddHom, toAdd_one, Pi.zero_apply] at h0
    rw [dite_eq_left rfl] at h0
    let a2k := cExact hk2 (2 * k) (by omega) x
    let a2k1 := cExact hk2 (2 * k + 1) (by omega) x
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a2k1 2).mp h0
    let P : ↥(gammaTwoMulSubgroup ℤ k hk2) := commGen hk2 1 0 ^ a2k * commGen hk2 2 0 ^ m
    suffices hx_eq : x = P.1 from
      hx_eq ▸ mul_mem (zpow_mem (commGen_mem_comm hk2 1 0) a2k)
        (zpow_mem (commGen_mem_comm hk2 2 0) m)
    refine ext_twoMul_coords hk2 (x := ⟨x, hx⟩) (y := P) (fun i hi2k hid ↦ ?_)
      (fun i hid hic hodd ↦ ?_)
    · rcases (by omega : i = 2 * k ∨ i = 2 * k + 1) with rfl | rfl
      · simp only [P, commGen, cExact_sub_mul hk2 (2 * k) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k) (by omega) hid, exactCoeff_comm_two_mul hk, shift_eq_iff,
          shift_zero_iff]; simp [a2k]
      · simp only [P, commGen, cExact_sub_mul hk2 (2 * k + 1) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k + 1) (by omega) hid, exactCoeff_comm_two_mul_add_one hk,
          shift_eq_iff, shift_zero_iff]
        dsimp [a2k1, cExact] at hm ⊢; omega
    · simp only [P, commGen, cMod2_sub_mul hk2 i hid hic hodd, cMod2_sub_zpow hk2 i hid hic hodd,
        cMod2_comm_ofCoeffs hk, shift_eq_iff, shift_zero_iff]
      let t : Fin ((k + 2) / 2) := ⟨(i - (2 * k + 1)) / 2, by omega⟩
      have ht_ne : t.1 ≠ 0 := by dsimp [t]; omega
      have ht_eq : 2 * (k + t.1) + 1 = i := by dsimp [t]; omega
      have hft := hfun t
      dsimp only [retractModTwo, toAdd_mkMulOfAddHom, toAdd_one, Pi.zero_apply] at hft
      rw [dite_eq_right ht_ne] at hft; simp only [ht_eq] at hft
      by_cases hi31 : i = 3 * k - 1
      · subst hi31; rw [ite_eq_left rfl, sub_eq_zero] at hft; simp [hk4, hft, a2k]
      · rw [ite_eq_right hi31, sub_zero] at hft; simp [hk4, hi31, hft]

/-- Explicit torsion isomorphism for `5 ≤ k` with `k % 4 = 2`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (Fin ((k + 2) / 2) → ZMod 2)`. -/
noncomputable def torsionJenningsAbelianizationIntGeFiveModTwoEquiv {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 2) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (Fin ((k + 2) / 2) → ZMod 2) :=
  torsionEquivOfRetraction hk (retractModTwo hk hk4) (retractModTwo_ker hk hk4)
    (retractModTwo_surjective hk hk4)

private theorem retractModTwo_jkElem_odd {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) {j : ℕ}
    (hkj : k ≤ j) (t : Fin ((k + 2) / 2)) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    Multiplicative.toAdd (retractModTwo hk hk4 (gammaTwoMulElem hk2 (2 * j + 1) (by omega))) t =
      if k + t.1 = j then 1 else 0 := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_two hk4
  dsimp only [retractModTwo, gammaTwoMulElem, toAdd_mkMulOfAddHom, cMod2, cExact]
  rw [ofCoeffs_jkElem_int hk2 (2 * j + 1) (by omega) 1]
  by_cases ht0 : t.1 = 0
  · rw [dite_eq_left ht0, GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega)]
    split_ifs <;> first | decide | omega
  · rw [dite_eq_right ht0, GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega),
      GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega)]
    split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 2` and `k ≤ i ≤ 3 * k / 2`, the generator `\pi(X + X^{2i+1})` has
order `2` in `JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_of_mod_four_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) {i : ℕ}
    (hki : k ≤ i) (hi : i ≤ 3 * k / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)) = 2 :=
  orderOf_of_piZModTwoRetract ((Nat.le_add_left 2 3).trans hk) (retractModTwo hk hk4)
    (retractModTwo_ker hk hk4) hki (by omega) (retractModTwo_jkElem_odd hk hk4 hki)

/-- For `5 ≤ k` with `k % 4 = 2`, the generator `\pi(X + X^{2k+1})` has order `2` in
`JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_two_mul_add_one_of_mod_four_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 1) (by omega) 1)) = 2 :=
  orderOf_piElem_of_mod_four_two hk hk4 le_rfl (by omega)

/-- For `5 ≤ k` with `k % 4 = 2` and `k ≤ i ≤ 3 * k / 2`, `\pi(X + X^{2i+1})` does not lie in
the subgroup generated by `{\pi(X + X^{2j+1}) | k ≤ j ≤ 3 * k / 2, j ≠ i}`. -/
theorem piElem_not_mem_closure_ne_of_mod_four_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ 3 * k / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ 3 * k / 2 ∧ j ≠ i ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} :=
  not_mem_closure_of_piZModTwoRetract ((Nat.le_add_left 2 3).trans hk) (retractModTwo hk hk4)
    (retractModTwo_ker hk hk4) hki (by omega) (retractModTwo_jkElem_odd hk hk4)

/-- Set-difference form of generator independence for `5 ≤ k` with `k % 4 = 2`:
`\pi(X + X^{2i+1}) ∉ Subgroup.closure (S \ {\pi(X + X^{2i+1})})`. -/
theorem piElem_not_mem_closure_sdiff_of_mod_four_two {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 2)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ 3 * k / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        ({z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ 3 * k / 2 ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} \
          {jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)}) :=
  piElem_not_mem_closure_sdiff_of_ne ((Nat.le_add_left 2 3).trans hk) hki
    (piElem_not_mem_closure_ne_of_mod_four_two hk hk4 hki hi)

end ModTwo

/-! ### Case 3: `k ≥ 5` with `k % 4 = 1` (`d_k = 2k + 2`, `c_k = 3k + 1`) -/

section ModOne

private theorem bounds_of_mod_one {k : ℕ} (hk4 : k % 4 = 1) :
    reductionBound k = 2 * k + 2 ∧ commutatorBound k = 3 * k + 1 :=
  ⟨by rw [reductionBound_def, ite_eq_right (by omega), ite_eq_right (by omega)],
    by rw [commutatorBound_def, ite_eq_left (by omega)]⟩

private noncomputable def retractModOne {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    ↥(gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) →*
      Multiplicative (ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2)) :=
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  let hdk := (bounds_of_mod_one hk4).1
  let hck := (bounds_of_mod_one hk4).2
  mkMulOfAddHom
    (fun x ↦
      ((cExact hk2 (2 * k + 1) (by omega) x.1 : ZMod 4) -
          zmodTwoToFourHom (cMod2 hk2 (3 * k) (by omega) (by omega) (by omega) x.1),
        fun t ↦ cMod2 hk2 (2 * (k + 1 + t.1) + 1) (by omega) (by omega) (by omega) x.1))
    (Prod.ext
      (by
        dsimp only [Prod.fst_zero, Subgroup.coe_one, cExact, cMod2]
        rw [GammaGroup.exactCoeff_one hk2 (by omega) (by omega), GammaGroup.zmodTwoCoeff_one]
        simp)
      (funext fun _ ↦ GammaGroup.zmodTwoCoeff_one hk2 _ _ _ _))
    (fun x y ↦ Prod.ext
      (by
        dsimp only [Prod.fst_add]
        rw [cExact_sub_mul hk2 (2 * k + 1) (by omega) (by omega) x y,
          cMod2_sub_mul hk2 (3 * k) (by omega) (by omega) (by omega) x y, Int.cast_add, map_add]
        ring)
      (funext fun t ↦
        cMod2_sub_mul hk2 (2 * (k + 1 + t.1) + 1) (by omega) (by omega) (by omega) x y))

private theorem retractModOne_surjective {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    Function.Surjective (retractModOne hk hk4) := by
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  obtain ⟨hdk, hck⟩ := bounds_of_mod_one hk4
  intro y
  rcases hy : Multiplicative.toAdd y with ⟨z, v⟩
  let α : ℕ → ℤ := fun i ↦
    if i = 2 * k + 1 then (z.val : ℤ)
    else if h : 2 * k + 3 ≤ i ∧ i < 3 * k ∧ i % 2 = 1 then
      ((v ⟨(i - (2 * k + 3)) / 2, by omega⟩).val : ℤ)
    else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ k hk2 α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ by
      dsimp only [α]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]⟩, ?_⟩
  apply Multiplicative.toAdd.injective; rw [hy]
  dsimp only [retractModOne, toAdd_mkMulOfAddHom, cExact, cMod2]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only
    rw [GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega),
      show α (2 * k + 1) = (z.val : ℤ) from ite_eq_left rfl,
      show α (3 * k) = 0 by dsimp only [α]; rw [ite_eq_right (by omega), dite_eq_right (by omega)],
      Int.cast_zero, map_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
  · dsimp only
    rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega)]
    have hd : α (2 * (k + 1 + t.1) + 1) = ((v t).val : ℤ) := by
      dsimp only [α]; rw [ite_eq_right (by omega), dite_eq_left ⟨by omega, by omega, by omega⟩]
      exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext (by dsimp only; omega))
    rw [hd, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem retractModOne_ker {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (commutator (GammaGroup ℤ k hk2)).subgroupOf (gammaTwoMulSubgroup ℤ k hk2) =
      (retractModOne hk hk4).ker := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_one hk4
  apply le_antisymm
  · refine gamma_commutator_subgroupOf_le_ker hk2 (retractModOne hk hk4) fun α β ↦ ?_
    dsimp only [retractModOne, toAdd_mkMulOfAddHom]
    refine Prod.ext ?_ (funext fun t ↦ ?_)
    · dsimp only [Prod.fst_zero]
      rw [exactCoeff_comm_two_mul_add_one hk α β, cMod2_comm_ofCoeffs hk,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, hk4⟩,
        show (α (k + 2) : ZMod 2) * (β k : ZMod 2) + (β (k + 2) : ZMod 2) * (α k : ZMod 2) =
          ((α (k + 2) * β k : ℤ) : ZMod 2) + ((α k * β (k + 2) : ℤ) : ZMod 2) by push_cast; ring]
      exact two_mul_sub_zmodTwoToFour (α (k + 2) * β k) (α k * β (k + 2))
    · dsimp only [Prod.snd_zero, Pi.zero_apply]
      rw [cMod2_comm_ofCoeffs hk]; split_ifs <;> first | rfl | omega
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ k hk2)
    have hcoords := congrArg Multiplicative.toAdd hker
    dsimp only [retractModOne, toAdd_mkMulOfAddHom, toAdd_one] at hcoords
    have hfst := congrArg Prod.fst hcoords
    have hsnd := congrFun (congrArg Prod.snd hcoords)
    let a2k := cExact hk2 (2 * k) (by omega) x
    let a2k1 := cExact hk2 (2 * k + 1) (by omega) x
    let b3k := cMod2 hk2 (3 * k) (by omega) (by omega) (by omega) x
    let r3k : ℤ := b3k.val
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ a2k1 := by
      have h4 := congrArg (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) hfst
      dsimp only [Prod.fst_zero] at h4
      rw [map_sub, map_intCast, zmodFour_castHom_zmodTwoToFour, sub_zero, map_zero] at h4
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a2k1 2).mp h4
    have hm_mod2 : (m : ZMod 2) = b3k := by
      have hcast : ((2 * m - 2 * r3k : ℤ) : ZMod 4) = 0 := by
        dsimp only [Prod.fst_zero] at hfst
        have hr : zmodTwoToFourHom b3k = (2 : ZMod 4) * (r3k : ZMod 4) := rfl
        rw [← hm]; push_cast; rwa [← hr]
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast
      have hmz : ((m - r3k : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨q, by omega⟩
      push_cast at hmz; rw [sub_eq_zero] at hmz; simpa [r3k] using hmz
    let P : ↥(gammaTwoMulSubgroup ℤ k hk2) := commGen hk2 1 0 ^ a2k * commGen hk2 2 0 ^ m
    suffices hx_eq : x = P.1 from
      hx_eq ▸ mul_mem (zpow_mem (commGen_mem_comm hk2 1 0) a2k)
        (zpow_mem (commGen_mem_comm hk2 2 0) m)
    refine ext_twoMul_coords hk2 (x := ⟨x, hx⟩) (y := P) (fun i hi2k hid ↦ ?_)
      (fun i hid hic hodd ↦ ?_)
    · rcases (by omega : i = 2 * k ∨ i = 2 * k + 1) with rfl | rfl
      · simp only [P, commGen, cExact_sub_mul hk2 (2 * k) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k) (by omega) hid, exactCoeff_comm_two_mul hk, shift_eq_iff,
          shift_zero_iff]; simp [a2k]
      · simp only [P, commGen, cExact_sub_mul hk2 (2 * k + 1) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k + 1) (by omega) hid, exactCoeff_comm_two_mul_add_one hk,
          shift_eq_iff, shift_zero_iff]
        dsimp [a2k1, cExact] at hm ⊢; omega
    · simp only [P, commGen, cMod2_sub_mul hk2 i hid hic hodd, cMod2_sub_zpow hk2 i hid hic hodd,
        cMod2_comm_ofCoeffs hk, shift_eq_iff, shift_zero_iff]
      by_cases hi3k : i = 3 * k
      · subst hi3k; simp [hk4, hm_mod2, b3k]
      · let t : Fin ((k - 3) / 2) := ⟨(i - (2 * k + 3)) / 2, by omega⟩
        have ht_eq : 2 * (k + 1 + t.1) + 1 = i := by dsimp [t]; omega
        have hx0 := hsnd t; dsimp only [Prod.snd_zero, Pi.zero_apply] at hx0
        simp only [ht_eq] at hx0; simp [hk4, hi3k, hx0]

/-- Explicit torsion isomorphism for `5 ≤ k` with `k % 4 = 1`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2))`. -/
noncomputable def torsionJenningsAbelianizationIntGeFiveModOneEquiv {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 1) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (ZMod 4 × (Fin ((k - 3) / 2) → ZMod 2)) :=
  torsionEquivOfRetraction hk (retractModOne hk hk4) (retractModOne_ker hk hk4)
    (retractModOne_surjective hk hk4)

private theorem retractModOne_jkElem_odd {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) {j : ℕ}
    (hkj : k ≤ j) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    Multiplicative.toAdd (retractModOne hk hk4 (gammaTwoMulElem hk2 (2 * j + 1) (by omega))) =
      (if j = k then 1 else if 2 * j + 1 = 3 * k then 2 else 0,
        fun t ↦ if k + 1 + t.1 = j then 1 else 0) := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_one hk4
  dsimp only [retractModOne, gammaTwoMulElem, toAdd_mkMulOfAddHom, cExact, cMod2]
  rw [ofCoeffs_jkElem_int hk2 (2 * j + 1) (by omega) 1]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only
    rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega)]
    split_ifs <;> first | decide | omega
  · dsimp only
    rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega)]
    split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 1`, `\pi(X + X^{2k+1})^2 = \pi(X + X^{3k})` in
`JenningsAbelianization ℤ k`. -/
theorem piElem_two_mul_add_one_sq_of_mod_four_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 1) (by omega) 1)) ^ 2 =
      jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (3 * k) (by omega) 1) := by
  intro hk2
  refine piElem_sq_eq_of_retract hk2 (by omega) (by omega) (retractModOne hk hk4)
    (retractModOne_ker hk hk4) ?_
  have hdeg : 2 * ((3 * k - 1) / 2) + 1 = 3 * k := by omega
  rw [retractModOne_jkElem_odd hk hk4 (j := k) le_rfl,
    gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg.symm,
    retractModOne_jkElem_odd hk hk4 (j := (3 * k - 1) / 2) (by omega)]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only [Prod.smul_fst]; split_ifs <;> first | decide | omega
  · dsimp only [Prod.smul_snd, Pi.smul_apply]; split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 1`, `\pi(X + X^{3k}) ≠ 1` in `JenningsAbelianization ℤ k`. -/
theorem piElem_three_mul_ne_one_of_mod_four_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (3 * k) (by omega) 1) ≠ 1 := by
  intro hk2
  refine piElem_ne_one_of_retract hk2 (by omega) (retractModOne hk hk4)
    (retractModOne_ker hk hk4) fun h0 ↦ ?_
  have hdeg : 2 * ((3 * k - 1) / 2) + 1 = 3 * k := by omega
  have hfst := congrArg Prod.fst h0
  rw [gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg.symm,
    retractModOne_jkElem_odd hk hk4 (j := (3 * k - 1) / 2) (by omega), Prod.fst_zero,
    ite_eq_right (by omega : (3 * k - 1) / 2 ≠ k), ite_eq_left hdeg] at hfst
  exact (by decide : (2 : ZMod 4) ≠ 0) hfst

/-- For `5 ≤ k` with `k % 4 = 1`, `orderOf (\pi(X + X^{2k+1})) = 4` in
`JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_two_mul_add_one_of_mod_four_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 1) (by omega) 1)) = 4 := by
  intro hk2
  refine orderOf_eq_four_of_dvd_four_sq_ne_one
    (orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_one_dvd_four hk2 (by omega) 1) ?_
  rw [piElem_two_mul_add_one_sq_of_mod_four_one hk hk4]
  exact piElem_three_mul_ne_one_of_mod_four_one hk hk4

/-- For `5 ≤ k` with `k % 4 = 1` and `k ≤ i ≤ (3 * k - 3) / 2`, `\pi(X + X^{2i+1})` does not lie
in the subgroup generated by `{\pi(X + X^{2j+1}) | k ≤ j ≤ (3 * k - 3) / 2, j ≠ i}`. -/
theorem piElem_not_mem_closure_ne_of_mod_four_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 3) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 3) / 2 ∧ j ≠ i ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} := by
  intro hk2
  rcases eq_or_lt_of_le hki with rfl | hki_lt
  · refine piElem_not_mem_closure_of_proj hk2 (retractModOne hk hk4) Prod.fst rfl
      (fun _ _ ↦ rfl) (retractModOne_ker hk hk4) le_rfl (fun j hkj _ hjk ↦ ?_) ?_
    · rw [retractModOne_jkElem_odd hk hk4 hkj]; dsimp only
      split_ifs <;> first | rfl | omega
    · rw [retractModOne_jkElem_odd hk hk4 le_rfl]; dsimp only; rw [ite_eq_left rfl]; decide
  · let t₀ : Fin ((k - 3) / 2) := ⟨i - (k + 1), by omega⟩
    refine piElem_not_mem_closure_of_proj hk2 (retractModOne hk hk4) (fun p ↦ p.2 t₀) rfl
      (fun _ _ ↦ rfl) (retractModOne_ker hk hk4) hki (fun j hkj _ hji ↦ ?_) ?_
    · rw [retractModOne_jkElem_odd hk hk4 hkj]; dsimp only [t₀]
      exact ite_eq_right (by omega)
    · rw [retractModOne_jkElem_odd hk hk4 hki]; dsimp only [t₀]
      rw [ite_eq_left (by omega)]; exact one_ne_zero

/-- Set-difference form of generator independence for `5 ≤ k` with `k % 4 = 1`:
`\pi(X + X^{2i+1}) ∉ Subgroup.closure (S \ {\pi(X + X^{2i+1})})`. -/
theorem piElem_not_mem_closure_sdiff_of_mod_four_one {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 1)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 3) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        ({z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 3) / 2 ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} \
          {jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)}) :=
  piElem_not_mem_closure_sdiff_of_ne ((Nat.le_add_left 2 3).trans hk) hki
    (piElem_not_mem_closure_ne_of_mod_four_one hk hk4 hki hi)

end ModOne

/-! ### Case 4: `k ≥ 5` with `k % 4 = 0` (`d_k = 2k + 4`, `c_k = 3k + 4`) -/

section ModZero

private theorem bounds_of_mod_zero {k : ℕ} (hk4 : k % 4 = 0) :
    reductionBound k = 2 * k + 4 ∧ commutatorBound k = 3 * k + 4 :=
  ⟨by rw [reductionBound_def, ite_eq_right (by omega), ite_eq_left hk4],
    by rw [commutatorBound_def, ite_eq_right (by omega), ite_eq_right (by omega)]⟩

private noncomputable def retractModZero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    ↥(gammaTwoMulSubgroup ℤ k ((Nat.le_add_left 2 3).trans hk)) →*
      Multiplicative (ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2)) :=
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  let hdk := (bounds_of_mod_zero hk4).1
  let hck := (bounds_of_mod_zero hk4).2
  mkMulOfAddHom
    (fun x ↦
      ((cExact hk2 (2 * k + 3) (by omega) x.1 : ZMod 4) -
          zmodTwoToFourHom (cMod2 hk2 (3 * k + 3) (by omega) (by omega) (by omega) x.1),
        fun t ↦
          if ht0 : t.1 = 0 then (cExact hk2 (2 * k + 1) (by omega) x.1 : ZMod 2)
          else cMod2 hk2 (2 * (k + 1 + t.1) + 1) (by omega) (by omega) (by omega) x.1))
    (Prod.ext
      (by
        dsimp only [Prod.fst_zero, Subgroup.coe_one, cExact, cMod2]
        rw [GammaGroup.exactCoeff_one hk2 (by omega) (by omega), GammaGroup.zmodTwoCoeff_one]
        simp)
      (funext fun t ↦ by
        dsimp only [Prod.snd_zero, Pi.zero_apply, Subgroup.coe_one]
        by_cases ht0 : t.1 = 0
        · rw [dite_eq_left ht0, cExact, GammaGroup.exactCoeff_one hk2 (by omega) (by omega),
            Int.cast_zero]
        · rw [dite_eq_right ht0, cMod2, GammaGroup.zmodTwoCoeff_one]))
    (fun x y ↦ Prod.ext
      (by
        dsimp only [Prod.fst_add]
        rw [cExact_sub_mul hk2 (2 * k + 3) (by omega) (by omega) x y,
          cMod2_sub_mul hk2 (3 * k + 3) (by omega) (by omega) (by omega) x y, Int.cast_add, map_add]
        ring)
      (funext fun t ↦ by
        dsimp only [Prod.snd_add, Pi.add_apply]
        by_cases ht0 : t.1 = 0
        · rw [dite_eq_left ht0, dite_eq_left ht0, dite_eq_left ht0,
            cExact_sub_mul hk2 (2 * k + 1) (by omega) (by omega) x y, Int.cast_add]
        · rw [dite_eq_right ht0, dite_eq_right ht0, dite_eq_right ht0,
            cMod2_sub_mul hk2 (2 * (k + 1 + t.1) + 1) (by omega) (by omega) (by omega) x y]))

private theorem retractModZero_surjective {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    Function.Surjective (retractModZero hk hk4) := by
  let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
  obtain ⟨hdk, hck⟩ := bounds_of_mod_zero hk4
  intro y
  rcases hy : Multiplicative.toAdd y with ⟨z, v⟩
  let α : ℕ → ℤ := fun i ↦
    if i = 2 * k + 3 then (z.val : ℤ)
    else if i = 2 * k + 1 then ((v ⟨0, by omega⟩).val : ℤ)
    else if h : 2 * k + 5 ≤ i ∧ i < 3 * k + 1 ∧ i % 2 = 1 then
      ((v ⟨(i - (2 * k + 3)) / 2, by omega⟩).val : ℤ)
    else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ k hk2 α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk2 fun i hi ↦ by
      dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]⟩, ?_⟩
  apply Multiplicative.toAdd.injective; rw [hy]
  dsimp only [retractModZero, toAdd_mkMulOfAddHom, cExact, cMod2]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only
    rw [GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega),
      show α (2 * k + 3) = (z.val : ℤ) from ite_eq_left rfl,
      show α (3 * k + 3) = 0 by
        dsimp only [α]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)],
      Int.cast_zero, map_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
  · dsimp only
    by_cases ht0 : t.1 = 0
    · rw [dite_eq_left ht0, GammaGroup.exactCoeff_ofCoeffs hk2 α (by omega) (by omega)]
      have h2k1 : α (2 * k + 1) = ((v t).val : ℤ) := by
        dsimp only [α]; rw [ite_eq_right (by omega), ite_eq_left rfl]
        exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext ht0.symm)
      rw [h2k1, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [dite_eq_right ht0,
        GammaGroup.zmodTwoCoeff_ofCoeffs hk2 α (by omega) (by omega) (by omega)]
      have hd : α (2 * (k + 1 + t.1) + 1) = ((v t).val : ℤ) := by
        dsimp only [α]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          dite_eq_left ⟨by omega, by omega, by omega⟩]
        exact congrArg (fun u ↦ ((v u).val : ℤ)) (Fin.ext (by dsimp only; omega))
      rw [hd, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem retractModZero_ker {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (commutator (GammaGroup ℤ k hk2)).subgroupOf (gammaTwoMulSubgroup ℤ k hk2) =
      (retractModZero hk hk4).ker := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_zero hk4
  apply le_antisymm
  · refine gamma_commutator_subgroupOf_le_ker hk2 (retractModZero hk hk4) fun α β ↦ ?_
    dsimp only [retractModZero, toAdd_mkMulOfAddHom]
    refine Prod.ext ?_ (funext fun t ↦ ?_)
    · dsimp only [Prod.fst_zero]
      rw [exactCoeff_comm_two_mul_add_three hk α β, cMod2_comm_ofCoeffs hk,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ⟨rfl, hk4⟩,
        show (α (k + 3) : ZMod 2) * (β (k + 1) : ZMod 2) +
            (β (k + 3) : ZMod 2) * (α (k + 1) : ZMod 2) =
          ((α (k + 3) * β (k + 1) : ℤ) : ZMod 2) + ((α (k + 1) * β (k + 3) : ℤ) : ZMod 2) by
          push_cast; ring,
        Int.cast_add, show ((4 * (α (k + 4) * β k - α k * β (k + 4)) : ℤ) : ZMod 4) = 0 by
          push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul], zero_add]
      exact two_mul_sub_zmodTwoToFour (α (k + 3) * β (k + 1)) (α (k + 1) * β (k + 3))
    · dsimp only [Prod.snd_zero, Pi.zero_apply]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left ht0, exactCoeff_comm_two_mul_add_one hk α β]
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      · rw [dite_eq_right ht0, cMod2_comm_ofCoeffs hk]; split_ifs <;> first | rfl | omega
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ k hk2)
    have hcoords := congrArg Multiplicative.toAdd hker
    dsimp only [retractModZero, toAdd_mkMulOfAddHom, toAdd_one] at hcoords
    have hfst := congrArg Prod.fst hcoords; dsimp only [Prod.fst_zero] at hfst
    have hsnd := congrFun (congrArg Prod.snd hcoords)
    have h2k1_z2 : (cExact hk2 (2 * k + 1) (by omega) x : ZMod 2) = 0 := by
      have h0 := hsnd ⟨0, by omega⟩; dsimp only [Prod.snd_zero, Pi.zero_apply] at h0
      rwa [dite_eq_left rfl] at h0
    let a2k := cExact hk2 (2 * k) (by omega) x
    let a2k1 := cExact hk2 (2 * k + 1) (by omega) x
    let a2k2 := cExact hk2 (2 * k + 2) (by omega) x
    let a2k3 := cExact hk2 (2 * k + 3) (by omega) x
    let b3p1 := cMod2 hk2 (3 * k + 1) (by omega) (by omega) (by omega) x
    let b3p3 := cMod2 hk2 (3 * k + 3) (by omega) (by omega) (by omega) x
    let r3p1 : ℤ := b3p1.val
    let r3p3 : ℤ := b3p3.val
    obtain ⟨m1, hm1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a2k1 2).mp h2k1_z2
    have hcast3 : ((a2k3 - 2 * r3p3 : ℤ) : ZMod 4) = 0 := by
      have hr : zmodTwoToFourHom b3p3 = (2 : ZMod 4) * (r3p3 : ZMod 4) := rfl
      push_cast; rwa [← hr]
    obtain ⟨m4, hm4⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hcast3
    let W (a b : ℕ) := commGen hk2 a b
    let P : ↥(gammaTwoMulSubgroup ℤ k hk2) :=
      W 1 0 ^ a2k * W 2 0 ^ m1 * W 2 1 ^ (a2k2 - 3 * r3p1) *
        W 3 0 ^ r3p1 * W 4 0 ^ m4 * W 3 1 ^ r3p3
    suffices hx_eq : x = P.1 from
      hx_eq ▸ mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
        (zpow_mem (commGen_mem_comm hk2 1 0) a2k) (zpow_mem (commGen_mem_comm hk2 2 0) m1))
        (zpow_mem (commGen_mem_comm hk2 2 1) (a2k2 - 3 * r3p1)))
        (zpow_mem (commGen_mem_comm hk2 3 0) r3p1)) (zpow_mem (commGen_mem_comm hk2 4 0) m4))
        (zpow_mem (commGen_mem_comm hk2 3 1) r3p3)
    refine ext_twoMul_coords hk2 (x := ⟨x, hx⟩) (y := P) (fun i hi2k hid ↦ ?_)
      (fun i hid hic hodd ↦ ?_)
    · rcases (by omega : i = 2 * k ∨ i = 2 * k + 1 ∨ i = 2 * k + 2 ∨ i = 2 * k + 3) with
        rfl | rfl | rfl | rfl
      · simp only [P, W, commGen, cExact_sub_mul hk2 (2 * k) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k) (by omega) hid, exactCoeff_comm_two_mul hk, shift_eq_iff,
          shift_zero_iff]
        dsimp [a2k]; ring
      · simp only [P, W, commGen, cExact_sub_mul hk2 (2 * k + 1) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k + 1) (by omega) hid, exactCoeff_comm_two_mul_add_one hk,
          shift_eq_iff, shift_zero_iff]
        dsimp [a2k1, cExact] at hm1 ⊢; omega
      · simp only [P, W, commGen, cExact_sub_mul hk2 (2 * k + 2) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k + 2) (by omega) hid, exactCoeff_comm_two_mul_add_two hk,
          shift_eq_iff, shift_zero_iff]
        dsimp [a2k2]; ring
      · simp only [P, W, commGen, cExact_sub_mul hk2 (2 * k + 3) (by omega) hid,
          cExact_sub_zpow hk2 (2 * k + 3) (by omega) hid, exactCoeff_comm_two_mul_add_three hk,
          shift_eq_iff, shift_zero_iff]
        dsimp [a2k3, cExact] at hm4 ⊢; omega
    · simp only [P, W, commGen, cMod2_sub_mul hk2 i hid hic hodd,
        cMod2_sub_zpow hk2 i hid hic hodd, cMod2_comm_ofCoeffs hk, shift_eq_iff, shift_zero_iff]
      by_cases hi3p1 : i = 3 * k + 1
      · subst hi3p1; simp [hk4, r3p1, b3p1]
      · by_cases hi3p3 : i = 3 * k + 3
        · subst hi3p3; simp [hk4, r3p3, b3p3]
        · let t : Fin ((k - 2) / 2) := ⟨(i - (2 * k + 3)) / 2, by omega⟩
          have ht_ne : t.1 ≠ 0 := by dsimp [t]; omega
          have ht_eq : 2 * (k + 1 + t.1) + 1 = i := by dsimp [t]; omega
          have hx0 := hsnd t; dsimp only [Prod.snd_zero, Pi.zero_apply] at hx0
          rw [dite_eq_right ht_ne] at hx0; simp only [ht_eq] at hx0
          simp [hk4, hi3p1, hi3p3, hx0]

/-- Explicit torsion isomorphism for `5 ≤ k` with `k % 4 = 0`:
`T(H_1(\mathcal{J}_k(\mathbb{Z}))) ≃* Multiplicative (ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2))`. -/
noncomputable def torsionJenningsAbelianizationIntGeFiveModZeroEquiv {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 0) :
    ↥(CommGroup.torsion (JenningsAbelianization ℤ k)) ≃*
      Multiplicative (ZMod 4 × (Fin ((k - 2) / 2) → ZMod 2)) :=
  torsionEquivOfRetraction hk (retractModZero hk hk4) (retractModZero_ker hk hk4)
    (retractModZero_surjective hk hk4)

private theorem retractModZero_jkElem_odd {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) {j : ℕ}
    (hkj : k ≤ j) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    Multiplicative.toAdd (retractModZero hk hk4 (gammaTwoMulElem hk2 (2 * j + 1) (by omega))) =
      (if j = k + 1 then 1 else if 2 * j + 1 = 3 * k + 3 then 2 else 0,
        fun t ↦
          if t.1 = 0 then (if j = k then 1 else 0)
          else if k + 1 + t.1 = j then 1 else 0) := by
  intro hk2
  obtain ⟨hdk, hck⟩ := bounds_of_mod_zero hk4
  dsimp only [retractModZero, gammaTwoMulElem, toAdd_mkMulOfAddHom, cExact, cMod2]
  rw [ofCoeffs_jkElem_int hk2 (2 * j + 1) (by omega) 1]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only
    rw [GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega)]
    split_ifs <;> first | decide | omega
  · dsimp only
    by_cases ht0 : t.1 = 0
    · rw [dite_eq_left ht0, ite_eq_left ht0,
        GammaGroup.exactCoeff_ofCoeffs hk2 _ (by omega) (by omega)]
      split_ifs <;> first | decide | omega
    · rw [dite_eq_right ht0, ite_eq_right ht0,
        GammaGroup.zmodTwoCoeff_ofCoeffs hk2 _ (by omega) (by omega) (by omega)]
      split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 0`, `\pi(X + X^{2k+3})^2 = \pi(X + X^{3k+3})` in
`JenningsAbelianization ℤ k`. -/
theorem piElem_two_mul_add_three_sq_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 3) (by omega) 1)) ^ 2 =
      jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (3 * k + 3) (by omega) 1) := by
  intro hk2
  refine piElem_sq_eq_of_retract hk2 (by omega) (by omega) (retractModZero hk hk4)
    (retractModZero_ker hk hk4) ?_
  have hdeg1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have hdeg2 : 2 * ((3 * k + 2) / 2) + 1 = 3 * k + 3 := by omega
  rw [gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg1.symm,
    gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg2.symm,
    retractModZero_jkElem_odd hk hk4 (j := k + 1) (by omega),
    retractModZero_jkElem_odd hk hk4 (j := (3 * k + 2) / 2) (by omega)]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only [Prod.smul_fst]; split_ifs <;> first | decide | omega
  · dsimp only [Prod.smul_snd, Pi.smul_apply]; split_ifs <;> first | decide | omega

/-- For `5 ≤ k` with `k % 4 = 0`, `\pi(X + X^{3k+3}) ≠ 1` in `JenningsAbelianization ℤ k`. -/
theorem piElem_three_mul_add_three_ne_one_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (3 * k + 3) (by omega) 1) ≠ 1 := by
  intro hk2
  refine piElem_ne_one_of_retract hk2 (by omega) (retractModZero hk hk4)
    (retractModZero_ker hk hk4) fun h0 ↦ ?_
  have hdeg : 2 * ((3 * k + 2) / 2) + 1 = 3 * k + 3 := by omega
  have hfst := congrArg Prod.fst h0
  rw [gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg.symm,
    retractModZero_jkElem_odd hk hk4 (j := (3 * k + 2) / 2) (by omega), Prod.fst_zero,
    ite_eq_right (by omega : (3 * k + 2) / 2 ≠ k + 1), ite_eq_left hdeg] at hfst
  exact (by decide : (2 : ZMod 4) ≠ 0) hfst

/-- For `5 ≤ k` with `k % 4 = 0`, `orderOf (\pi(X + X^{2k+3})) = 4` in
`JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_two_mul_add_three_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k)
    (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 3) (by omega) 1)) = 4 := by
  intro hk2
  refine orderOf_eq_four_of_dvd_four_sq_ne_one
    (orderOf_jenningsAbelianizationMk_jkElem_two_mul_add_three_dvd_four hk2 hk4 1) ?_
  rw [piElem_two_mul_add_three_sq_of_mod_four_zero hk hk4]
  exact piElem_three_mul_add_three_ne_one_of_mod_four_zero hk hk4

/-- For `5 ≤ k` with `k % 4 = 0`, `orderOf (\pi(X + X^{2k+1})) = 2` in
`JenningsAbelianization ℤ k`. -/
theorem orderOf_piElem_two_mul_add_one_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    orderOf (jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * k + 1) (by omega) 1)) = 2 := by
  intro hk2
  refine orderOf_piElem_eq_two_of_retract hk2 (by omega)
    (retractModZero hk hk4) (retractModZero_ker hk hk4) ?_ ?_
  · rw [retractModZero_jkElem_odd hk hk4 (j := k) le_rfl]
    refine Prod.ext ?_ (funext fun t ↦ ?_)
    · dsimp only [Prod.smul_fst, Prod.fst_zero]; split_ifs <;> first | decide | omega
    · simp only [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply]
      rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  · intro h0
    have hsnd := congrFun (congrArg Prod.snd h0) ⟨0, by omega⟩
    rw [retractModZero_jkElem_odd hk hk4 (j := k) le_rfl] at hsnd
    dsimp only [Prod.snd_zero, Pi.zero_apply] at hsnd
    rw [ite_eq_left rfl, ite_eq_left rfl] at hsnd; exact one_ne_zero hsnd

/-- For `5 ≤ k` with `k % 4 = 0`, `\pi(X + X^{3k+1}) = 1` in `JenningsAbelianization ℤ k`. -/
theorem piElem_three_mul_add_one_eq_one_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (3 * k + 1) (by omega) 1) = 1 := by
  intro hk2
  refine piElem_eq_one_of_retract hk2 (by omega) (retractModZero hk hk4)
    (retractModZero_ker hk hk4) ?_
  have hdeg : 2 * (3 * k / 2) + 1 = 3 * k + 1 := by omega
  rw [gammaTwoMulElem_congr hk2 (by omega) (by omega) hdeg.symm,
    retractModZero_jkElem_odd hk hk4 (j := 3 * k / 2) (by omega)]
  refine Prod.ext ?_ (funext fun t ↦ ?_)
  · dsimp only [Prod.fst_zero]; split_ifs <;> first | rfl | omega
  · dsimp only [Prod.snd_zero, Pi.zero_apply]; split_ifs <;> first | rfl | omega

/-- For `5 ≤ k` with `k % 4 = 0` and `k ≤ i ≤ (3 * k - 2) / 2`, `\pi(X + X^{2i+1})` does not lie
in the subgroup generated by `{\pi(X + X^{2j+1}) | k ≤ j ≤ (3 * k - 2) / 2, j ≠ i}`. -/
theorem piElem_not_mem_closure_ne_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 2) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        {z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 2) / 2 ∧ j ≠ i ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} := by
  intro hk2
  rcases eq_or_lt_of_le hki with rfl | hki_lt
  · let t₀ : Fin ((k - 2) / 2) := ⟨0, by omega⟩
    refine piElem_not_mem_closure_of_proj hk2 (retractModZero hk hk4) (fun p ↦ p.2 t₀) rfl
      (fun _ _ ↦ rfl) (retractModZero_ker hk hk4) le_rfl (fun j hkj _ hjk ↦ ?_) ?_
    · rw [retractModZero_jkElem_odd hk hk4 hkj]; dsimp only [t₀]
      rw [ite_eq_left rfl, ite_eq_right hjk]
    · rw [retractModZero_jkElem_odd hk hk4 le_rfl]; dsimp only [t₀]
      rw [ite_eq_left rfl, ite_eq_left rfl]; exact one_ne_zero
  · rcases eq_or_lt_of_le (by omega : k + 1 ≤ i) with rfl | hki2
    · refine piElem_not_mem_closure_of_proj hk2 (retractModZero hk hk4) Prod.fst rfl
        (fun _ _ ↦ rfl) (retractModZero_ker hk hk4) hki (fun j hkj _ hji ↦ ?_) ?_
      · rw [retractModZero_jkElem_odd hk hk4 hkj]; dsimp only
        split_ifs <;> first | rfl | omega
      · rw [retractModZero_jkElem_odd hk hk4 hki]; dsimp only; rw [ite_eq_left rfl]; decide
    · let t₀ : Fin ((k - 2) / 2) := ⟨i - (k + 1), by omega⟩
      refine piElem_not_mem_closure_of_proj hk2 (retractModZero hk hk4) (fun p ↦ p.2 t₀) rfl
        (fun _ _ ↦ rfl) (retractModZero_ker hk hk4) hki (fun j hkj _ hji ↦ ?_) ?_
      · rw [retractModZero_jkElem_odd hk hk4 hkj]; dsimp only [t₀]
        split_ifs <;> first | rfl | omega
      · rw [retractModZero_jkElem_odd hk hk4 hki]; dsimp only [t₀]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact one_ne_zero

/-- Set-difference form of generator independence for `5 ≤ k` with `k % 4 = 0`:
`\pi(X + X^{2i+1}) ∉ Subgroup.closure (S \ {\pi(X + X^{2i+1})})`. -/
theorem piElem_not_mem_closure_sdiff_of_mod_four_zero {k : ℕ} (hk : 5 ≤ k) (hk4 : k % 4 = 0)
    {i : ℕ} (hki : k ≤ i) (hi : i ≤ (3 * k - 2) / 2) :
    let hk2 : 2 ≤ k := (Nat.le_add_left 2 3).trans hk
    jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1) ∉
      Subgroup.closure
        ({z : JenningsAbelianization ℤ k | ∃ (j : ℕ) (_ : k ≤ j),
          j ≤ (3 * k - 2) / 2 ∧
            z = jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * j + 1) (by omega) 1)} \
          {jenningsAbelianizationMk ℤ k (jkElem ℤ hk2 (2 * i + 1) (by omega) 1)}) :=
  piElem_not_mem_closure_sdiff_of_ne ((Nat.le_add_left 2 3).trans hk) hki
    (piElem_not_mem_closure_ne_of_mod_four_zero hk hk4 hki hi)

end ModZero

end Papers.arxiv_2407_14019
