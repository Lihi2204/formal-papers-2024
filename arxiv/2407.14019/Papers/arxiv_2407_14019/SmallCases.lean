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

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2407_14019.CommutatorBound
public import Papers.arxiv_2407_14019.GammaAbelianization
public import Papers.arxiv_2407_14019.GammaQuotient

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Small-Order Reduction Quotients `\Gamma_k(\mathbb{Z})` for `k \in \{2, 3, 4\}`

This module formalizes Sections 3.3.2 and 3.3.3 of `arXiv:2407.14019` (`v1`) under standard Lean
axioms, establishing the explicit group multiplication, inversion, commutator formulas, and
torsion abelianization quotients in `GammaGroup ℤ k`
(`\Gamma_k = \mathcal{J}_k^{c_k}(\mathbb{Z}) / H_k`) for the three small filtration parameters
`k = 2`, `k = 4`, and `k = 3` excluded from the general `k \ge 5` multinomial classification.

## Main declarations

* `Papers.arxiv_2407_14019.gammaTwoMulQuotEquivMapAbelianization`: isomorphism between
  `p'(\mathcal{J}_{2k}^{c_k}(R)) / [\Gamma_k, \Gamma_k]` and its image in the abelianization
  `\Gamma_k / [\Gamma_k, \Gamma_k]`.
* Case `k = 2` (`d_2 = 6`, `c_2 = 8`):
  `Papers.arxiv_2407_14019.gammaTwoProdCoeffs`, `Papers.arxiv_2407_14019.gammaTwoInvCoeffs`,
  `Papers.arxiv_2407_14019.gammaTwoCommCoeffs`,
  `Papers.arxiv_2407_14019.gammaTwo_ofCoeffs_mul`,
  `Papers.arxiv_2407_14019.gammaTwo_ofCoeffs_inv`,
  `Papers.arxiv_2407_14019.gammaTwo_ofCoeffs_commutator`,
  `Papers.arxiv_2407_14019.orderOf_gammaTwo_coset_five`,
  `Papers.arxiv_2407_14019.gammaTwo_coset_seven_not_mem_zpowers_five`,
  `Papers.arxiv_2407_14019.gammaTwoTorsionQuotEquivProd`, and
  `Papers.arxiv_2407_14019.gammaTwoTorsionQuotEquiv`.
* Case `k = 4` (`d_4 = 12`, `c_4 = 16`):
  `Papers.arxiv_2407_14019.gammaFourProdCoeffs`, `Papers.arxiv_2407_14019.gammaFourInvCoeffs`,
  `Papers.arxiv_2407_14019.gammaFourCommCoeffs`,
  `Papers.arxiv_2407_14019.gammaFour_ofCoeffs_mul`,
  `Papers.arxiv_2407_14019.gammaFour_ofCoeffs_inv`,
  `Papers.arxiv_2407_14019.gammaFour_inv_eleven_counterexample_eq`,
  `Papers.arxiv_2407_14019.gammaFour_inv_eleven_counterexample_ne`,
  `Papers.arxiv_2407_14019.gammaFour_ofCoeffs_commutator`,
  `Papers.arxiv_2407_14019.gammaFour_commutator_eleven_counterexample_eq`,
  `Papers.arxiv_2407_14019.gammaFour_commutator_eleven_counterexample_ne`, and
  `Papers.arxiv_2407_14019.gammaFourTorsionQuotEquiv`.
* Case `k = 3` (`d_3 = 7`, `c_3 = 10`):
  `Papers.arxiv_2407_14019.gammaThreeProdCoeffs`,
  `Papers.arxiv_2407_14019.gammaThreeInvCoeffs`,
  `Papers.arxiv_2407_14019.gammaThreeCommCoeffs`,
  `Papers.arxiv_2407_14019.gammaThree_ofCoeffs_mul`,
  `Papers.arxiv_2407_14019.gammaThree_mul_three_counterexample_eq`,
  `Papers.arxiv_2407_14019.gammaThree_mul_three_counterexample_ne`,
  `Papers.arxiv_2407_14019.gammaThree_ofCoeffs_inv`,
  `Papers.arxiv_2407_14019.gammaThree_ofCoeffs_commutator`,
  `Papers.arxiv_2407_14019.gammaThreeTorsionQuotEquivProd`, and
  `Papers.arxiv_2407_14019.gammaThreeTorsionQuotEquiv`.

## Source correspondence

* Section 3.3.2 (`k = 2`, lines 1043–1128): Proposition on product in `\Gamma_2`
  (`gammaTwo_ofCoeffs_mul`), Corollary on inverse (`gammaTwo_ofCoeffs_inv`), Corollary on
  commutator (`gammaTwo_ofCoeffs_commutator`), Proposition on element order and independence
  modulo `[\Gamma_2, \Gamma_2]` (`orderOf_gammaTwo_coset_five`,
  `gammaTwo_coset_seven_not_mem_zpowers_five`), and Proposition on the `k = 2` torsion quotient
  (`gammaTwoTorsionQuotEquivProd`, `gammaTwoTorsionQuotEquiv`).
* Section 3.3.2 (`k = 4`, lines 1132–1158): Proposition on product in `\Gamma_4`
  (`gammaFour_ofCoeffs_mul`), Proposition on inverse (`gammaFour_ofCoeffs_inv`,
  `gammaFour_inv_eleven_counterexample_eq`, `gammaFour_inv_eleven_counterexample_ne`), Corollary
  on commutator (`gammaFour_ofCoeffs_commutator`, `gammaFour_commutator_eleven_counterexample_eq`,
  `gammaFour_commutator_eleven_counterexample_ne`), and Proposition on the `k = 4` torsion
  quotient (`gammaFourTorsionQuotEquiv`).
* Section 3.3.3 (`k = 3`, lines 1160–1181): Proposition on product in `\Gamma_3`
  (`gammaThree_ofCoeffs_mul`, `gammaThree_mul_three_counterexample_eq`,
  `gammaThree_mul_three_counterexample_ne`), Corollary on inverse (`gammaThree_ofCoeffs_inv`),
  Corollary on commutator (`gammaThree_ofCoeffs_commutator`), and Proposition on the `k = 3`
  torsion quotient (`gammaThreeTorsionQuotEquivProd`, `gammaThreeTorsionQuotEquiv`).

## Formalization Notes

* Section 3.3.2, `k = 4` inverse formula (`arXiv:2407.14019v1`, lines 1140–1146): the displayed
  expression writes `+(\alpha_{11} + 12\alpha_8\alpha_4 + 12\alpha_7\alpha_5 + 6\alpha_6^2 -
  78\alpha_5\beta_4^2) x^{11}` and `\alpha_7\beta_4 x^{13}`. Besides the typographic variable
  `\beta_4` for `\alpha_4`, the linear term at exact degree `11 < d_4 = 12` has sign
  `-\alpha_{11}` rather than `+\alpha_{11}`. Evaluating on `f = p'(x + x^{11} + O(x^{16}))` gives
  degree-`11` coefficient `-1 \ne 1` (`gammaFour_inv_eleven_counterexample_eq`,
  `gammaFour_inv_eleven_counterexample_ne`). The sharp repaired formula is proved in
  `gammaFour_ofCoeffs_inv`.
* Section 3.3.2, `k = 4` commutator formula (`arXiv:2407.14019v1`, lines 1148–1154): at degree
  `11`, the displayed formula lists `10(\alpha_5\beta_4^2 - \beta_5\alpha_4^2) +
  12\alpha_4\beta_4(\beta_5 - \alpha_5)`, whereas the composition `[f, g] = f \circ g \circ f^{-1}
  \circ g^{-1}` has degree-`11` nonlinear part `2(\alpha_5\beta_4^2 - \beta_5\alpha_4^2) +
  20\alpha_4\beta_4(\beta_5 - \alpha_5)`. For `f = p'(x + x^5 + O(x^{16}))` and
  `g = p'(x + x^4 + O(x^{16}))`, the degree-`11` coefficient of `[f, g]` is `2 \ne 10`
  (`gammaFour_commutator_eleven_counterexample_eq`,
  `gammaFour_commutator_eleven_counterexample_ne`). The sharp repaired formula is proved in
  `gammaFour_ofCoeffs_commutator`.
* Section 3.3.3, `k = 3` product formula (`arXiv:2407.14019v1`, lines 1164–1168): at degree `3`,
  the displayed formula writes `(\alpha_3 + \beta_4) x^3` instead of `(\alpha_3 + \beta_3) x^3`.
  For `f = 1` (`p'(x + O(x^{10}))`) and `g = p'(x + x^3 + O(x^{10}))`, the degree-`3` coefficient
  of `f \circ g` is `1 \ne 0` (`gammaThree_mul_three_counterexample_eq`,
  `gammaThree_mul_three_counterexample_ne`). The sharp repaired formula is proved in
  `gammaThree_ofCoeffs_mul`.
-/

public section

namespace Papers.arxiv_2407_14019

open PowerSeries
open scoped commutatorElement

/-! ### Degree bounds for `k \in \{2, 3, 4\}` and general commutator quotient helpers -/

private theorem commutatorElement_mul_swap {G : Type*} [Group G] (f g : G) :
    ⁅f, g⁆ * (g * f) = f * g := by group

/-- Explicit value `c_2 = 8`. -/
@[simp, grind =]
theorem commutatorBound_two : commutatorBound 2 = 8 := by decide

/-- Explicit value `d_2 = 6`. -/
@[simp, grind =]
theorem reductionBound_two : reductionBound 2 = 6 := by decide

/-- Explicit value `c_3 = 10`. -/
@[simp, grind =]
theorem commutatorBound_three : commutatorBound 3 = 10 := by decide

/-- Explicit value `d_3 = 7`. -/
@[simp, grind =]
theorem reductionBound_three : reductionBound 3 = 7 := by decide

/-- Explicit value `c_4 = 16`. -/
@[simp, grind =]
theorem commutatorBound_four : commutatorBound 4 = 16 := by decide

/-- Explicit value `d_4 = 12`. -/
@[simp, grind =]
theorem reductionBound_four : reductionBound 4 = 12 := by decide

/-- Canonical isomorphism between `↥(gammaTwoMulSubgroup R k hk)` modulo
`(commutator (GammaGroup R k hk)).subgroupOf _` and the image of `gammaTwoMulSubgroup R k hk` in
the abelianization `GammaGroup R k hk ⧸ commutator (GammaGroup R k hk)`. -/
noncomputable def gammaTwoMulQuotEquivMapAbelianization {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) :
    (↥(gammaTwoMulSubgroup R k hk) ⧸
        (commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk)) ≃*
      ↥((gammaTwoMulSubgroup R k hk).map
        (QuotientGroup.mk' (commutator (GammaGroup R k hk)))) := by
  let φ : ↥(gammaTwoMulSubgroup R k hk) →*
      GammaGroup R k hk ⧸ commutator (GammaGroup R k hk) :=
    (QuotientGroup.mk' (commutator (GammaGroup R k hk))).comp
      (gammaTwoMulSubgroup R k hk).subtype
  have hker :
      (commutator (GammaGroup R k hk)).subgroupOf (gammaTwoMulSubgroup R k hk) = φ.ker := by
    ext ⟨x, hx⟩; simp [φ, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrange : φ.range = (gammaTwoMulSubgroup R k hk).map
      (QuotientGroup.mk' (commutator (GammaGroup R k hk))) := by simp [φ, MonoidHom.range_comp]
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

private theorem commutator_subgroupOf_le_ker {G Q : Type*} [Group G] [Group Q]
    {H : Subgroup G} (hle : commutator G ≤ H) (φ : H →* Q)
    (hcomm : ∀ f g : G,
      φ ⟨⁅f, g⁆, hle (Subgroup.commutator_mem_commutator trivial trivial)⟩ = 1) :
    (commutator G).subgroupOf H ≤ φ.ker := by
  have hK : commutator G ≤ φ.ker.map H.subtype := by
    rw [commutator_def, Subgroup.commutator_le]
    intro f _ g _
    exact ⟨⟨⁅f, g⁆, hle (Subgroup.commutator_mem_commutator trivial trivial)⟩, hcomm f g, rfl⟩
  rintro ⟨x, hxH⟩ hxN
  obtain ⟨⟨y, hyH⟩, hy_ker, rfl⟩ := hK hxN
  exact hy_ker

private def prodZModTwoMulEquivPi :
    Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (Fin 2 → ZMod 2) :=
  AddEquiv.toMultiplicative
    { toFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }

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

private theorem zmod_two_sq (x : ZMod 2) : x ^ 2 = x := by revert x; decide
private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private theorem zmod_two_neg (x : ZMod 2) : -x = x := by revert x; decide

private theorem zmod_two_ofNat (a : ℕ) [a.AtLeastTwo] :
    (ofNat(a) : ZMod 2) = if a % 2 = 0 then 0 else 1 := by
  apply ZMod.val_injective
  rw [ZMod.val_ofNat]
  change a % 2 = ZMod.val (if a % 2 = 0 then (0 : ZMod 2) else 1)
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> decide

private theorem zmod_two_pow_ofNat (x : ZMod 2) (a : ℕ) [h : a.AtLeastTwo] :
    x ^ ofNat(a) = x := by
  have ha : 1 ≤ a := Nat.le_trans (by decide : 1 ≤ 2) h.prop
  have hpow (n : ℕ) : x ^ (n + 1) = x := by
    induction n with
    | zero => exact pow_one x
    | succ n ih => rw [pow_succ, ih, ← sq, zmod_two_sq]
  change x ^ a = x
  rw [← Nat.sub_add_cancel ha]
  exact hpow (a - 1)

attribute [local simp] zmod_two_pow_ofNat zmod_two_add_self

private theorem ofCoeffs_jkElem {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (hkn : k ≤ n) (r : R) :
    jkToGamma R k hk (jkElem R hk n hkn r) =
      GammaGroup.ofCoeffs R k hk (fun i ↦ if i = n then r else 0) := by
  rw [GammaGroup.ext_coords hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, jkElem_coe,
      coeff_jenningsElem, ite_eq_right (by omega), zero_add]
  · rw [GammaGroup.modTwoCoeff_jkToGamma, GammaGroup.modTwoCoeff_ofCoeffs hk _ hid hic hodd,
      jkElem_coe, coeff_jenningsElem, ite_eq_right (by have := le_reductionBound k; omega),
      zero_add]

/-! ### Cubic Taylor truncation for formal power series composition -/

private theorem pow_add_sub_cubic_dvd {A : Type*} [CommRing A] (x h : A) (l : ℕ) :
    h ^ 4 ∣ (x + h) ^ l -
      (x ^ l + (l : A) * x ^ (l - 1) * h + (l.choose 2 : A) * x ^ (l - 2) * h ^ 2 +
        (l.choose 3 : A) * x ^ (l - 3) * h ^ 3) := by
  induction l with
  | zero =>
    rw [show (0 : ℕ).choose 2 = 0 from rfl, show (0 : ℕ).choose 3 = 0 from rfl]
    push_cast; exact ⟨0, by ring⟩
  | succ l ih =>
    rcases lt_or_ge l 3 with hl3 | hl3
    · interval_cases l
      · rw [show (1 : ℕ).choose 2 = 0 from rfl, show (1 : ℕ).choose 3 = 0 from rfl]
        push_cast; exact ⟨0, by ring⟩
      · rw [show (2 : ℕ).choose 2 = 1 from rfl, show (2 : ℕ).choose 3 = 0 from rfl]
        push_cast; exact ⟨0, by ring⟩
      · rw [show (3 : ℕ).choose 2 = 3 from rfl, show (3 : ℕ).choose 3 = 1 from rfl]
        push_cast; exact ⟨0, by ring⟩
    · obtain ⟨q, hq⟩ := ih
      have hp1 : x ^ l = x * x ^ (l - 1) := by rw [← pow_succ', show l - 1 + 1 = l by omega]
      have hp2 : x ^ (l - 1) = x * x ^ (l - 2) := by
        rw [← pow_succ', show l - 2 + 1 = l - 1 by omega]
      have hp3 : x ^ (l - 2) = x * x ^ (l - 3) := by
        rw [← pow_succ', show l - 3 + 1 = l - 2 by omega]
      have hc2 : ((l + 1).choose 2 : A) = (l : A) + (l.choose 2 : A) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ l 1, Nat.choose_one_right]
        push_cast; rfl
      have hc3 : ((l + 1).choose 3 : A) = (l.choose 2 : A) + (l.choose 3 : A) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ l 2]
        push_cast; rfl
      refine ⟨q * (x + h) + (l.choose 3 : A) * x ^ (l - 3), ?_⟩
      rw [show l + 1 - 1 = l by omega, show l + 1 - 2 = l - 1 by omega,
        show l + 1 - 3 = l - 2 by omega, hc2, hc3, pow_succ (x + h) l]
      have hl_eq : (x + h) ^ l = x ^ l + (l : A) * x ^ (l - 1) * h +
          (l.choose 2 : A) * x ^ (l - 2) * h ^ 2 +
          (l.choose 3 : A) * x ^ (l - 3) * h ^ 3 + h ^ 4 * q := by linear_combination hq
      rw [hl_eq, pow_succ' x l, hp1, hp2, hp3]; push_cast; ring

private noncomputable def tailSeries (k : ℕ) (β : ℕ → ℤ) : ℤ⟦X⟧ :=
  ∑ j ∈ Finset.Ico k (commutatorBound k), C (β j) * X ^ j

private noncomputable def cubicApprox (k : ℕ) (α β : ℕ → ℤ) : ℤ⟦X⟧ :=
  X + tailSeries k β +
    ∑ l ∈ Finset.Ico k (commutatorBound k),
      C (α l) * (X ^ l + C (l : ℤ) * (X ^ (l - 1) * tailSeries k β) +
        C (l.choose 2 : ℤ) * (X ^ (l - 2) * tailSeries k β ^ 2) +
        C (l.choose 3 : ℤ) * (X ^ (l - 3) * tailSeries k β ^ 3))

private theorem X_pow_commutatorBound_dvd_mkOfCoeffs_mul_sub_cubicApprox {k : ℕ} (hk : 2 ≤ k)
    (α β : ℕ → ℤ) :
    X ^ commutatorBound k ∣
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α *
        JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β).1.val - cubicApprox k α β := by
  let g₀ := JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β
  have hg_hs : HasSubst g₀.1.val := g₀.1.hasSubst
  have hg_eq : g₀.1.val = X + tailSeries k β := rfl
  have hsubst :
      (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α * g₀).1.val =
        (X + tailSeries k β) +
          ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * (X + tailSeries k β) ^ l := by
    change (X + ∑ l ∈ Finset.Ico k (commutatorBound k), C (α l) * X ^ l).subst g₀.1.val = _
    rw [subst_add hg_hs, subst_X hg_hs, hg_eq]; congr 1
    have hsum_subst (S : Finset ℕ) :
        (∑ l ∈ S, C (α l) * X ^ l).subst g₀.1.val =
          ∑ l ∈ S, C (α l) * (X + tailSeries k β) ^ l := by
      classical
      induction S using Finset.induction_on with
      | empty => simp [subst_zero]
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, subst_add hg_hs, ih,
          subst_mul hg_hs, subst_pow hg_hs, subst_X hg_hs, subst_C, hg_eq]; rfl
    exact hsum_subst _
  have hdvd_tail : (X : ℤ⟦X⟧) ^ k ∣ tailSeries k β :=
    Finset.dvd_sum fun j hj ↦ (pow_dvd_pow X (Finset.mem_Ico.mp hj).1).mul_left _
  have hdvd_four : (X : ℤ⟦X⟧) ^ commutatorBound k ∣ tailSeries k β ^ 4 :=
    (pow_dvd_pow X (commutatorBound_le_four_mul hk)).trans
      (by rw [mul_comm 4 k, pow_mul]; exact pow_dvd_pow_of_dvd hdvd_tail 4)
  rw [hsubst, cubicApprox, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun l _ ↦ ?_
  rw [← mul_sub]
  refine (hdvd_four.trans ?_).mul_left (C (α l))
  convert pow_add_sub_cubic_dvd (X : ℤ⟦X⟧) (tailSeries k β) l using 2
  simp only [map_natCast]; ring

private theorem coeff_mkOfCoeffs_mul_eq {k : ℕ} (hk : 2 ≤ k) (α β : ℕ → ℤ) {d : ℕ}
    (hd : d < commutatorBound k) :
    PowerSeries.coeff d
        (JenningsQuot.mkOfCoeffs k (commutatorBound k) hk α *
          JenningsQuot.mkOfCoeffs k (commutatorBound k) hk β).1.val =
      (if d = 1 then 1 else 0) + PowerSeries.coeff d (tailSeries k β) +
        ∑ l ∈ Finset.Ico k (commutatorBound k),
          α l * ((if d = l then 1 else 0) +
            (l : ℤ) *
              (if l - 1 ≤ d then PowerSeries.coeff (d - (l - 1)) (tailSeries k β) else 0) +
            (l.choose 2 : ℤ) *
              (if l - 2 ≤ d then PowerSeries.coeff (d - (l - 2)) (tailSeries k β ^ 2) else 0) +
            (l.choose 3 : ℤ) *
              (if l - 3 ≤ d then
                PowerSeries.coeff (d - (l - 3)) (tailSeries k β ^ 3) else 0)) := by
  have h0 := X_pow_dvd_iff.mp
    (X_pow_commutatorBound_dvd_mkOfCoeffs_mul_sub_cubicApprox hk α β) d hd
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, cubicApprox, map_add, map_add, coeff_X, map_sum]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coeff_C_mul, map_add, map_add, map_add, coeff_X_pow, coeff_C_mul, coeff_X_pow_mul',
    coeff_C_mul, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow_mul']

@[simp]
private theorem coeff_tailSeries (k : ℕ) (β : ℕ → ℤ) (m : ℕ) :
    PowerSeries.coeff m (tailSeries k β) = if k ≤ m ∧ m < commutatorBound k then β m else 0 := by
  rw [tailSeries, map_sum]; simp_rw [coeff_C_mul_X_pow]
  by_cases hm : k ≤ m ∧ m < commutatorBound k
  · rw [ite_eq_left hm, Finset.sum_eq_single m
      (fun j _ hjm ↦ ite_eq_right (Ne.symm hjm))
      (fun hnot ↦ absurd (Finset.mem_Ico.mpr hm) hnot), ite_eq_left rfl]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right fun (hmj : m = j) ↦ hm (hmj ▸ Finset.mem_Ico.mp hj)

private theorem coeff_tailSeries_sq_of_lt {k : ℕ} (hk : 2 ≤ k) (β : ℕ → ℤ) {m : ℕ}
    (hm : m < 2 * k + 2) :
    PowerSeries.coeff m (tailSeries k β ^ 2) =
      if m = 2 * k then β k ^ 2
      else if m = 2 * k + 1 then 2 * β k * β (k + 1) else 0 := by
  have hcb := (commutatorBound_bounds k).1
  rw [sq, PowerSeries.coeff_mul]
  rcases lt_or_ge m (2 * k) with hlt | hge
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [coeff_tailSeries, coeff_tailSeries]; split_ifs <;> omega
  · rcases eq_or_ne m (2 * k) with rfl | hne
    · rw [ite_eq_left rfl, Finset.sum_eq_single (k, k)]
      · simp only [coeff_tailSeries]; split_ifs <;> first | omega | ring
      · intro p hp hpne
        have hsum := Finset.mem_antidiagonal.mp hp
        have hne1 : p.1 ≠ k ∨ p.2 ≠ k := by
          by_contra h; push Not at h; exact hpne (Prod.ext h.1 h.2)
        rw [coeff_tailSeries, coeff_tailSeries]; split_ifs <;> omega
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    · have hm_eq : m = 2 * k + 1 := by omega
      subst hm_eq
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      have hsub :
          ∑ p ∈ Finset.antidiagonal (2 * k + 1),
              PowerSeries.coeff p.1 (tailSeries k β) * PowerSeries.coeff p.2 (tailSeries k β) =
            ∑ p ∈ ({(k, k + 1), (k + 1, k)} : Finset (ℕ × ℕ)),
              PowerSeries.coeff p.1 (tailSeries k β) *
                PowerSeries.coeff p.2 (tailSeries k β) := by
        symm
        refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hpnot ↦ ?_)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
        · have hsum := Finset.mem_antidiagonal.mp hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
          have h1 : p.1 ≠ k ∨ p.2 ≠ k + 1 := by
            by_contra h; push Not at h; exact hpnot.1 (Prod.ext h.1 h.2)
          have h2 : p.1 ≠ k + 1 ∨ p.2 ≠ k := by
            by_contra h; push Not at h; exact hpnot.2 (Prod.ext h.1 h.2)
          rw [coeff_tailSeries, coeff_tailSeries]; split_ifs <;> omega
      rw [hsub, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
      simp only [coeff_tailSeries]; split_ifs <;> first | omega | ring

private theorem coeff_tailSeries_cube_of_lt {k : ℕ} (hk : 2 ≤ k) (β : ℕ → ℤ) {m : ℕ}
    (hm : m < 3 * k + 2) :
    PowerSeries.coeff m (tailSeries k β ^ 3) =
      if m = 3 * k then β k ^ 3
      else if m = 3 * k + 1 then 3 * β k ^ 2 * β (k + 1) else 0 := by
  have hcb := (commutatorBound_bounds k).1
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, PowerSeries.coeff_mul]
  rcases lt_or_ge m (3 * k) with hlt | hge
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rcases lt_or_ge p.2 k with hp2 | hp2
    · rw [coeff_tailSeries, ite_eq_right (by omega), mul_zero]
    · rw [coeff_tailSeries_sq_of_lt hk β (by omega)]; split_ifs <;> omega
  · rcases eq_or_ne m (3 * k) with rfl | hne
    · rw [ite_eq_left rfl, Finset.sum_eq_single (2 * k, k)]
      · rw [coeff_tailSeries_sq_of_lt hk β (by omega), coeff_tailSeries]
        split_ifs <;> first | omega | ring
      · intro p hp hpne
        have hsum := Finset.mem_antidiagonal.mp hp
        have hne1 : p.1 ≠ 2 * k ∨ p.2 ≠ k := by
          by_contra h; push Not at h; exact hpne (Prod.ext h.1 h.2)
        rcases lt_or_ge p.2 k with hp2 | hp2
        · rw [coeff_tailSeries, ite_eq_right (by omega), mul_zero]
        · rw [coeff_tailSeries_sq_of_lt hk β (by omega)]; split_ifs <;> omega
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    · have hm_eq : m = 3 * k + 1 := by omega
      subst hm_eq
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      have hsub :
          ∑ p ∈ Finset.antidiagonal (3 * k + 1),
              PowerSeries.coeff p.1 (tailSeries k β ^ 2) *
                PowerSeries.coeff p.2 (tailSeries k β) =
            ∑ p ∈ ({(2 * k, k + 1), (2 * k + 1, k)} : Finset (ℕ × ℕ)),
              PowerSeries.coeff p.1 (tailSeries k β ^ 2) *
                PowerSeries.coeff p.2 (tailSeries k β) := by
        symm
        refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hpnot ↦ ?_)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
        · have hsum := Finset.mem_antidiagonal.mp hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
          have h1 : p.1 ≠ 2 * k ∨ p.2 ≠ k + 1 := by
            by_contra h; push Not at h; exact hpnot.1 (Prod.ext h.1 h.2)
          have h2 : p.1 ≠ 2 * k + 1 ∨ p.2 ≠ k := by
            by_contra h; push Not at h; exact hpnot.2 (Prod.ext h.1 h.2)
          rcases lt_or_ge p.2 k with hp2 | hp2
          · rw [coeff_tailSeries, ite_eq_right (by omega), mul_zero]
          · rw [coeff_tailSeries_sq_of_lt hk β (by omega)]; split_ifs <;> omega
      rw [hsub, Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
      rw [coeff_tailSeries_sq_of_lt hk β (by omega), coeff_tailSeries_sq_of_lt hk β (by omega),
        coeff_tailSeries, coeff_tailSeries]
      split_ifs <;> first | omega | ring

@[simp]
private theorem coeff_sq_zmod_two (p : ℤ⟦X⟧) (m : ℕ) :
    ((PowerSeries.coeff m (p ^ 2) : ℤ) : ZMod 2) =
      if m % 2 = 0 then ((PowerSeries.coeff (m / 2) p : ℤ) : ZMod 2) else 0 := by
  rw [sq, PowerSeries.coeff_mul, Int.cast_sum]; simp_rw [Int.cast_mul]
  let term : ℕ × ℕ → ZMod 2 := fun ij ↦
    ((PowerSeries.coeff ij.1 p : ℤ) : ZMod 2) * ((PowerSeries.coeff ij.2 p : ℤ) : ZMod 2)
  change ∑ ij ∈ Finset.antidiagonal m, term ij = _
  rcases Nat.mod_two_eq_zero_or_one m with heven | hodd
  · rw [ite_eq_left heven]
    have hmem : (m / 2, m / 2) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : ∑ ij ∈ (Finset.antidiagonal m).erase (m / 2, m / 2), term ij = 0 := by
      refine Finset.sum_involution (fun ij _ ↦ ij.swap)
        (fun ij _ ↦ by
          dsimp only [term, Prod.fst_swap, Prod.snd_swap]; rw [mul_comm, zmod_two_add_self])
        (fun ij hij _ hswap ↦ ?_) (fun ij hij ↦ ?_) (fun ij _ ↦ Prod.swap_swap ij)
      · obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hij
        rw [Finset.mem_antidiagonal] at hsum
        have h12 : ij.1 = ij.2 := congrArg Prod.fst hswap.symm
        exact hne (Prod.ext (by omega) (by omega))
      · obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hij
        rw [Finset.mem_antidiagonal] at hsum
        refine Finset.mem_erase.mpr ⟨fun hs ↦ hne ?_,
          Finset.mem_antidiagonal.mpr (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)⟩
        have hs1 := congrArg Prod.fst hs; have hs2 := congrArg Prod.snd hs
        dsimp only [Prod.fst_swap, Prod.snd_swap] at hs1 hs2; exact Prod.ext hs2 hs1
    rw [herase, add_zero]; dsimp only [term]; rw [← sq, zmod_two_sq]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_involution (fun ij _ ↦ ij.swap)
      (fun ij _ ↦ by
        dsimp only [term, Prod.fst_swap, Prod.snd_swap]; rw [mul_comm, zmod_two_add_self])
      (fun ij hij _ hswap ↦ ?_) (fun ij hij ↦ ?_) (fun ij _ ↦ Prod.swap_swap ij)
    · have hsum := Finset.mem_antidiagonal.mp hij
      have h12 : ij.1 = ij.2 := congrArg Prod.fst hswap.symm; omega
    · have hsum := Finset.mem_antidiagonal.mp hij
      exact Finset.mem_antidiagonal.mpr (by simp only [Prod.fst_swap, Prod.snd_swap]; omega)

/-! ### Case `k = 2` (`\Gamma_2(\mathbb{Z})`, `d_2 = 6`, `c_2 = 8`) -/

/-- Product coefficient function in `\Gamma_2(\mathbb{Z})`. -/
def gammaTwoProdCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 then α 2 + β 2
  else if i = 3 then α 3 + β 3 + 2 * α 2 * β 2
  else if i = 4 then α 4 + β 4 + 3 * α 3 * β 2 + 2 * α 2 * β 3 + α 2 * β 2 ^ 2
  else if i = 5 then α 5 + β 5 + 4 * α 4 * β 2 + 3 * α 3 * β 3 + 2 * α 2 * β 4 +
    3 * α 3 * β 2 ^ 2 + 2 * α 2 * β 2 * β 3
  else if i = 7 then α 7 + β 7 + α 5 * β 3 + α 3 * β 3 + α 3 * β 5 + α 3 * β 2 * β 3 else 0

/-- Explicit unfolding of `gammaTwoProdCoeffs`. -/
theorem gammaTwoProdCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaTwoProdCoeffs α β i =
      if i = 2 then α 2 + β 2
      else if i = 3 then α 3 + β 3 + 2 * α 2 * β 2
      else if i = 4 then α 4 + β 4 + 3 * α 3 * β 2 + 2 * α 2 * β 3 + α 2 * β 2 ^ 2
      else if i = 5 then α 5 + β 5 + 4 * α 4 * β 2 + 3 * α 3 * β 3 + 2 * α 2 * β 4 +
        3 * α 3 * β 2 ^ 2 + 2 * α 2 * β 2 * β 3
      else if i = 7 then α 7 + β 7 + α 5 * β 3 + α 3 * β 3 + α 3 * β 5 + α 3 * β 2 * β 3
      else 0 := by unfold gammaTwoProdCoeffs; rfl

/-- Inverse coefficient function in `\Gamma_2(\mathbb{Z})`. -/
def gammaTwoInvCoeffs (α : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 then -α 2 else if i = 3 then -α 3 + 2 * α 2 ^ 2
  else if i = 4 then -α 4 + 5 * α 3 * α 2 - 5 * α 2 ^ 3
  else if i = 5 then -α 5 + 6 * α 4 * α 2 + 14 * α 2 ^ 4 + 3 * α 3 ^ 2 - 21 * α 3 * α 2 ^ 2
  else if i = 7 then α 7 else 0

/-- Explicit unfolding of `gammaTwoInvCoeffs`. -/
theorem gammaTwoInvCoeffs_def (α : ℕ → ℤ) (i : ℕ) :
    gammaTwoInvCoeffs α i =
      if i = 2 then -α 2 else if i = 3 then -α 3 + 2 * α 2 ^ 2
      else if i = 4 then -α 4 + 5 * α 3 * α 2 - 5 * α 2 ^ 3
      else if i = 5 then -α 5 + 6 * α 4 * α 2 + 14 * α 2 ^ 4 + 3 * α 3 ^ 2 - 21 * α 3 * α 2 ^ 2
      else if i = 7 then α 7 else 0 := by unfold gammaTwoInvCoeffs; rfl

/-- Commutator coefficient function in `\Gamma_2(\mathbb{Z})`. -/
def gammaTwoCommCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 4 then α 2 * β 2 * (β 2 - α 2) + (α 3 * β 2 - α 2 * β 3)
  else if i = 5 then 2 * α 2 * β 2 * (2 * (α 2 ^ 2 - β 2 ^ 2) + 3 * (β 3 - α 3)) +
    2 * (α 4 * β 2 - α 2 * β 4) - (α 3 * β 2 ^ 2 - β 3 * α 2 ^ 2)
  else if i = 7 then α 3 * β 2 - α 2 * β 3 else 0

/-- Explicit unfolding of `gammaTwoCommCoeffs`. -/
theorem gammaTwoCommCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaTwoCommCoeffs α β i =
      if i = 4 then α 2 * β 2 * (β 2 - α 2) + (α 3 * β 2 - α 2 * β 3)
      else if i = 5 then 2 * α 2 * β 2 * (2 * (α 2 ^ 2 - β 2 ^ 2) + 3 * (β 3 - α 3)) +
        2 * (α 4 * β 2 - α 2 * β 4) - (α 3 * β 2 ^ 2 - β 3 * α 2 ^ 2)
      else if i = 7 then α 3 * β 2 - α 2 * β 3 else 0 := by unfold gammaTwoCommCoeffs; rfl

/-- Explicit multiplication formula in `GammaGroup ℤ 2`. -/
theorem gammaTwo_ofCoeffs_mul (α β : ℕ → ℤ) :
    GammaGroup.ofCoeffs ℤ 2 (by decide) α * GammaGroup.ofCoeffs ℤ 2 (by decide) β =
      GammaGroup.ofCoeffs ℤ 2 (by decide) (gammaTwoProdCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  let f := JenningsQuot.mkOfCoeffs 2 (commutatorBound 2) hk α
  let g := JenningsQuot.mkOfCoeffs 2 (commutatorBound 2) hk β
  have hmul : GammaGroup.ofCoeffs ℤ 2 hk α * GammaGroup.ofCoeffs ℤ 2 hk β =
      jkToGamma ℤ 2 hk (f * g) := by
    change gammaMk ℤ 2 hk (jenningsQuotMk ℤ 2 _ f) * gammaMk ℤ 2 hk (jenningsQuotMk ℤ 2 _ g) =
      gammaMk ℤ 2 hk (jenningsQuotMk ℤ 2 _ (f * g))
    rw [← map_mul, ← map_mul]
  rw [hmul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      coeff_mkOfCoeffs_mul_eq hk α β (hid.trans_le (reductionBound_bounds 2).2)]
    rw [reductionBound_two] at hid
    interval_cases i <;>
      · simp +decide only [commutatorBound_two, Finset.sum_Ico_eq_sum_range,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
          coeff_tailSeries, coeff_tailSeries_sq_of_lt hk β, coeff_tailSeries_cube_of_lt hk β,
          gammaTwoProdCoeffs_def, reduceIte]
        dsimp [Nat.choose]; ring
  · rw [GammaGroup.zmodTwoCoeff_jkToGamma, GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      coeff_mkOfCoeffs_mul_eq hk α β hic]
    rw [reductionBound_two] at hid; rw [commutatorBound_two] at hic
    have hi7 : i = 7 := by omega
    subst hi7
    simp +decide only [commutatorBound_two, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, coeff_tailSeries,
      coeff_tailSeries_cube_of_lt hk β, gammaTwoProdCoeffs_def, reduceIte]
    dsimp [Nat.choose]; push_cast
    rw [← sub_eq_zero]; simp [zmod_two_ofNat]; ring_nf

/-- Explicit inversion formula in `GammaGroup ℤ 2`. -/
theorem gammaTwo_ofCoeffs_inv (α : ℕ → ℤ) :
    (GammaGroup.ofCoeffs ℤ 2 (by decide) α)⁻¹ =
      GammaGroup.ofCoeffs ℤ 2 (by decide) (gammaTwoInvCoeffs α) := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  apply mul_left_cancel (a := GammaGroup.ofCoeffs ℤ 2 hk α)
  rw [mul_inv_cancel, gammaTwo_ofCoeffs_mul, ← GammaGroup.ofCoeffs_zero hk,
    GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      Pi.zero_apply]
    rw [reductionBound_two] at hid
    interval_cases i <;>
      · simp +decide only [gammaTwoProdCoeffs_def, gammaTwoInvCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd, Pi.zero_apply, Int.cast_zero]
    rw [reductionBound_two] at hid; rw [commutatorBound_two] at hic
    have hi7 : i = 7 := by omega
    subst hi7
    simp +decide only [gammaTwoProdCoeffs_def, gammaTwoInvCoeffs_def, reduceIte]
    push_cast; simp [zmod_two_ofNat]; ring_nf; simp [zmod_two_ofNat]

/-- Explicit commutator formula in `GammaGroup ℤ 2`. -/
theorem gammaTwo_ofCoeffs_commutator (α β : ℕ → ℤ) :
    ⁅GammaGroup.ofCoeffs ℤ 2 (by decide) α, GammaGroup.ofCoeffs ℤ 2 (by decide) β⁆ =
      GammaGroup.ofCoeffs ℤ 2 (by decide) (gammaTwoCommCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  apply mul_right_cancel (b := GammaGroup.ofCoeffs ℤ 2 hk β * GammaGroup.ofCoeffs ℤ 2 hk α)
  rw [commutatorElement_mul_swap, gammaTwo_ofCoeffs_mul, gammaTwo_ofCoeffs_mul,
    gammaTwo_ofCoeffs_mul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
    rw [reductionBound_two] at hid
    rcases lt_or_ge i 4 with hi4 | hi4
    · interval_cases i <;>
        · simp +decide only [gammaTwoProdCoeffs_def, reduceIte]
          simp +decide only [gammaTwoCommCoeffs_def, reduceIte]; ring
    · interval_cases i <;>
        · simp +decide only [gammaTwoProdCoeffs_def, gammaTwoCommCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
    rw [reductionBound_two] at hid; rw [commutatorBound_two] at hic
    have hi7 : i = 7 := by omega
    subst hi7
    simp +decide only [gammaTwoProdCoeffs_def, gammaTwoCommCoeffs_def, reduceIte]
    rw [← sub_eq_zero]; push_cast; simp [zmod_two_ofNat]; ring_nf; simp [zmod_two_ofNat]

private noncomputable def gammaTwoRetraction :
    ↥(gammaTwoMulSubgroup ℤ 2 (by decide)) →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := Multiplicative.ofAdd
    ((cExact (by decide) 4 (by decide) x.1 : ZMod 2) +
        (cExact (by decide) 5 (by decide) x.1 : ZMod 2),
      (cExact (by decide) 4 (by decide) x.1 : ZMod 2) +
        cMod2 (by decide) 7 (by decide) (by decide) (by decide) x.1)
  map_one' := by apply Multiplicative.toAdd.injective; simp [cExact, cMod2]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add,
        cExact_sub_mul (by decide) 4 (by decide) (by decide) x y,
        cExact_sub_mul (by decide) 5 (by decide) (by decide) x y, Int.cast_add]; ring
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.snd_add,
        cExact_sub_mul (by decide) 4 (by decide) (by decide) x y,
        cMod2_sub_mul (by decide) 7 (by decide) (by decide) (by decide) x y, Int.cast_add]; ring

private theorem gammaTwoRetraction_surjective : Function.Surjective gammaTwoRetraction := by
  intro y
  rcases h : Multiplicative.toAdd y with ⟨z₁, z₂⟩
  have hk : (2 : ℕ) ≤ 2 := by decide
  let α : ℕ → ℤ := fun i ↦ if i = 5 then (z₁.val : ℤ) else if i = 7 then (z₂.val : ℤ) else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ 2 hk α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ by dsimp [α]; split_ifs <;> omega⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  dsimp only [gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
  rw [h, GammaGroup.exactCoeff_ofCoeffs hk α (i := 4) (by decide) (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk α (i := 5) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk α (i := 7) (by decide) (by decide) (by decide)]
  ext <;> simp [α]

private theorem gammaTwoRetraction_ker :
    (commutator (GammaGroup ℤ 2 (by decide))).subgroupOf
      (gammaTwoMulSubgroup ℤ 2 (by decide)) = gammaTwoRetraction.ker := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  apply le_antisymm
  · refine commutator_subgroupOf_le_ker
      (commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk) gammaTwoRetraction fun f g ↦ ?_
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (gammaTwoRetraction ⟨⁅_, _⁆, _⟩) = (0, 0)
    dsimp only [gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
    rw [gammaTwo_ofCoeffs_commutator,
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 4) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 5) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 7) (by decide) (by decide) (by decide)]
    simp +decide only [gammaTwoCommCoeffs_def, reduceIte]
    ext
    · push_cast; ring_nf; simp [zmod_two_ofNat]
    · push_cast; ring_nf; simp [zmod_two_ofNat]
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ 2 hk)
    have hcoords := congrArg Multiplicative.toAdd hker
    dsimp only [gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one]
      at hcoords
    have hc1 := congrArg Prod.fst hcoords
    have hc2 := congrArg Prod.snd hcoords
    let a4 := cExact hk 4 (by decide) x
    let a5 := cExact hk 5 (by decide) x
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a4 + a5) 2).mp (by push_cast; exact hc1)
    let elem (d : ℕ) := GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = d then 1 else 0)
    let u₁ := ⁅elem 4, elem 2⁆; let u₂ := ⁅elem 3, elem 2⁆
    have hu₁ : u₁ ∈ commutator (GammaGroup ℤ 2 hk) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hu₂ : u₂ ∈ commutator (GammaGroup ℤ 2 hk) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hsub := commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk
    let P : ↥(gammaTwoMulSubgroup ℤ 2 hk) := ⟨u₂, hsub hu₂⟩ ^ a4 * ⟨u₁, hsub hu₁⟩ ^ m
    suffices hx_eq : x = P.1 from hx_eq ▸ mul_mem (zpow_mem hu₂ a4) (zpow_mem hu₁ m)
    rw [GammaGroup.ext_coords_int hk]
    refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · change cExact hk i hid x = cExact hk i hid P.1
      simp only [P, cExact_sub_mul hk i hik hid, cExact_sub_zpow hk i hik hid]
      dsimp only [cExact, u₁, u₂, elem]
      rw [gammaTwo_ofCoeffs_commutator, gammaTwo_ofCoeffs_commutator,
        GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
      rw [reductionBound_two] at hid
      rcases lt_or_ge i 4 with hi4 | hi4
      · have := (mem_gammaTwoMulSubgroup_iff hk).mp hx i hik hi4
        interval_cases i <;> · simp +decide only [gammaTwoCommCoeffs_def, reduceIte]; omega
      · interval_cases i <;>
          · simp +decide only [gammaTwoCommCoeffs_def, reduceIte]
            dsimp [a4, a5, cExact] at hm ⊢; omega
    · change cMod2 hk i hid hic hodd x = cMod2 hk i hid hic hodd P.1
      simp only [P, cMod2_sub_mul hk i hid hic hodd, cMod2_sub_zpow hk i hid hic hodd]
      dsimp only [cMod2, u₁, u₂, elem]
      rw [gammaTwo_ofCoeffs_commutator, gammaTwo_ofCoeffs_commutator,
        GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
        GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
      rw [reductionBound_two] at hid; rw [commutatorBound_two] at hic
      have hi7 : i = 7 := by omega
      subst hi7
      simp +decide only [gammaTwoCommCoeffs_def, reduceIte]
      have ha7 := eq_neg_of_add_eq_zero_right hc2
      rw [zmod_two_neg] at ha7
      dsimp [a4, cExact, cMod2] at ha7 ⊢
      rw [← ha7]; simp

/-- In `GammaGroup ℤ 2 ⧸ commutator (GammaGroup ℤ 2 _)`, the coset of `X + X^5` has order `2`. -/
theorem orderOf_gammaTwo_coset_five :
    orderOf (QuotientGroup.mk' (commutator (GammaGroup ℤ 2 (by decide)))
      (jkToGamma ℤ 2 (by decide) (jkElem ℤ (by decide) 5 (by decide) 1))) = 2 := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  let g5 := jkToGamma ℤ 2 hk (jkElem ℤ hk 5 (by decide) 1)
  have hg5 : g5 = GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = 5 then 1 else 0) :=
    ofCoeffs_jkElem hk 5 (by decide) (1 : ℤ)
  refine orderOf_eq_prime ?_ ?_
  · rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hcomm_eq : g5 ^ 2 =
        ⁅GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = 4 then 1 else 0),
          GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = 2 then 1 else 0)⁆ := by
      rw [sq, hg5, gammaTwo_ofCoeffs_mul, gammaTwo_ofCoeffs_commutator,
        GammaGroup.ext_coords_int hk]
      refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
      · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
          GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
        rw [reductionBound_two] at hid; interval_cases i <;> decide
      · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
          GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
        rw [reductionBound_two] at hid; rw [commutatorBound_two] at hic
        have hi7 : i = 7 := by omega
        subst hi7; decide
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator trivial trivial
  · intro h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    have hg5_mem : g5 ∈ gammaTwoMulSubgroup ℤ 2 hk :=
      commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk h1
    have hker : (⟨g5, hg5_mem⟩ : ↥(gammaTwoMulSubgroup ℤ 2 hk)) ∈ gammaTwoRetraction.ker := by
      rw [← gammaTwoRetraction_ker]; exact h1
    have hfst := congrArg (Prod.fst ∘ Multiplicative.toAdd) hker
    dsimp only [Function.comp_apply, gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, toAdd_one, cExact] at hfst
    rw [hg5, GammaGroup.exactCoeff_ofCoeffs hk _ (i := 4) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 5) (by decide) (by decide)] at hfst
    revert hfst; decide

/-- In `GammaGroup ℤ 2 ⧸ commutator (GammaGroup ℤ 2 _)`, the coset of `X + X^7` does not lie in
the cyclic subgroup generated by the coset of `X + X^5`. -/
theorem gammaTwo_coset_seven_not_mem_zpowers_five :
    QuotientGroup.mk' (commutator (GammaGroup ℤ 2 (by decide)))
      (jkToGamma ℤ 2 (by decide) (jkElem ℤ (by decide) 7 (by decide) 1)) ∉
    Subgroup.zpowers
      (QuotientGroup.mk' (commutator (GammaGroup ℤ 2 (by decide)))
        (jkToGamma ℤ 2 (by decide) (jkElem ℤ (by decide) 5 (by decide) 1))) := by
  have hk : (2 : ℕ) ≤ 2 := by decide
  rintro ⟨n, hn⟩
  let g5 := jkToGamma ℤ 2 hk (jkElem ℤ hk 5 (by decide) 1)
  let g7 := jkToGamma ℤ 2 hk (jkElem ℤ hk 7 (by decide) 1)
  have hg5 : g5 = GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = 5 then 1 else 0) :=
    ofCoeffs_jkElem hk 5 (by decide) (1 : ℤ)
  have hg7 : g7 = GammaGroup.ofCoeffs ℤ 2 hk (fun i ↦ if i = 7 then 1 else 0) :=
    ofCoeffs_jkElem hk 7 (by decide) (1 : ℤ)
  change (QuotientGroup.mk' (commutator (GammaGroup ℤ 2 hk)) g5) ^ n =
    QuotientGroup.mk' (commutator (GammaGroup ℤ 2 hk)) g7 at hn
  rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hn
  have hg5_mem : g5 ∈ gammaTwoMulSubgroup ℤ 2 hk :=
    hg5 ▸ ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ ite_eq_right (by omega)
  have hg7_mem : g7 ∈ gammaTwoMulSubgroup ℤ 2 hk :=
    hg7 ▸ ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ ite_eq_right (by omega)
  let x5 : ↥(gammaTwoMulSubgroup ℤ 2 hk) := ⟨g5, hg5_mem⟩
  let x7 : ↥(gammaTwoMulSubgroup ℤ 2 hk) := ⟨g7, hg7_mem⟩
  have happ : gammaTwoRetraction ((x5 ^ n)⁻¹ * x7) = 1 := by
    change (x5 ^ n)⁻¹ * x7 ∈ gammaTwoRetraction.ker
    rw [← gammaTwoRetraction_ker]; exact hn
  rw [map_mul, map_inv, map_zpow] at happ
  have hx5 : gammaTwoRetraction x5 = Multiplicative.ofAdd (1, 0) := by
    apply Multiplicative.toAdd.injective
    dsimp only [gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2,
      x5]
    rw [hg5, GammaGroup.exactCoeff_ofCoeffs hk _ (i := 4) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 5) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 7) (by decide) (by decide) (by decide)]
    decide
  have hx7 : gammaTwoRetraction x7 = Multiplicative.ofAdd (0, 1) := by
    apply Multiplicative.toAdd.injective
    dsimp only [gammaTwoRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2,
      x7]
    rw [hg7, GammaGroup.exactCoeff_ofCoeffs hk _ (i := 4) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 5) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 7) (by decide) (by decide) (by decide)]
    decide
  have hsnd := congrArg (Prod.snd ∘ Multiplicative.toAdd) happ
  rw [hx5, hx7] at hsnd
  simp only [Function.comp_apply, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, toAdd_one,
    Prod.snd_add, Prod.snd_neg, Prod.smul_snd, zsmul_zero, neg_zero, zero_add] at hsnd
  exact one_ne_zero hsnd

/-- Group isomorphism `p'(\mathcal{J}_4^8(\mathbb{Z})) / [\Gamma_2, \Gamma_2] \simeq*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def gammaTwoTorsionQuotEquivProd :
    ↥(gammaTwoMulSubgroup ℤ 2 (by decide)) ⧸
      (commutator (GammaGroup ℤ 2 (by decide))).subgroupOf
        (gammaTwoMulSubgroup ℤ 2 (by decide)) ≃*
    Multiplicative (ZMod 2 × ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq gammaTwoRetraction_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective gammaTwoRetraction gammaTwoRetraction_surjective)

/-- Group isomorphism `p'(\mathcal{J}_4^8(\mathbb{Z})) / [\Gamma_2, \Gamma_2] \simeq*
\mathrm{Multiplicative}(\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def gammaTwoTorsionQuotEquiv :
    ↥(gammaTwoMulSubgroup ℤ 2 (by decide)) ⧸
      (commutator (GammaGroup ℤ 2 (by decide))).subgroupOf
        (gammaTwoMulSubgroup ℤ 2 (by decide)) ≃*
    Multiplicative (Fin 2 → ZMod 2) :=
  gammaTwoTorsionQuotEquivProd.trans prodZModTwoMulEquivPi

/-! ### Case `k = 4` (`\Gamma_4(\mathbb{Z})`, `d_4 = 12`, `c_4 = 16`) -/

/-- Product coefficient function in `\Gamma_4(\mathbb{Z})`. -/
def gammaFourProdCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 4 then α 4 + β 4 else if i = 5 then α 5 + β 5 else if i = 6 then α 6 + β 6
  else if i = 7 then α 7 + β 7 + 4 * α 4 * β 4
  else if i = 8 then α 8 + β 8 + 5 * α 5 * β 4 + 4 * α 4 * β 5
  else if i = 9 then α 9 + β 9 + 6 * α 6 * β 4 + 5 * α 5 * β 5 + 4 * α 4 * β 6
  else if i = 10 then α 10 + β 10 + 7 * α 7 * β 4 + 6 * α 6 * β 5 + 5 * α 5 * β 6 +
    4 * α 4 * β 7 + 6 * α 4 * β 4 ^ 2
  else if i = 11 then α 11 + β 11 + 8 * α 8 * β 4 + 7 * α 7 * β 5 + 6 * α 6 * β 6 +
    5 * α 5 * β 7 + 4 * α 4 * β 8 + 10 * α 5 * β 4 ^ 2 + 12 * α 4 * β 4 * β 5
  else if i = 13 then α 13 + β 13 + α 9 * β 5 + α 7 * β 7 + α 5 * β 9 + α 7 * β 4
  else if i = 15 then α 15 + β 15 + α 11 * β 5 + α 9 * β 7 + α 7 * β 9 + α 5 * β 11 + α 7 * β 5
  else 0

/-- Explicit unfolding of `gammaFourProdCoeffs`. -/
theorem gammaFourProdCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaFourProdCoeffs α β i =
      if i = 4 then α 4 + β 4 else if i = 5 then α 5 + β 5 else if i = 6 then α 6 + β 6
      else if i = 7 then α 7 + β 7 + 4 * α 4 * β 4
      else if i = 8 then α 8 + β 8 + 5 * α 5 * β 4 + 4 * α 4 * β 5
      else if i = 9 then α 9 + β 9 + 6 * α 6 * β 4 + 5 * α 5 * β 5 + 4 * α 4 * β 6
      else if i = 10 then α 10 + β 10 + 7 * α 7 * β 4 + 6 * α 6 * β 5 + 5 * α 5 * β 6 +
        4 * α 4 * β 7 + 6 * α 4 * β 4 ^ 2
      else if i = 11 then α 11 + β 11 + 8 * α 8 * β 4 + 7 * α 7 * β 5 + 6 * α 6 * β 6 +
        5 * α 5 * β 7 + 4 * α 4 * β 8 + 10 * α 5 * β 4 ^ 2 + 12 * α 4 * β 4 * β 5
      else if i = 13 then α 13 + β 13 + α 9 * β 5 + α 7 * β 7 + α 5 * β 9 + α 7 * β 4
      else if i = 15 then
        α 15 + β 15 + α 11 * β 5 + α 9 * β 7 + α 7 * β 9 + α 5 * β 11 + α 7 * β 5
      else 0 := by unfold gammaFourProdCoeffs; rfl

/-- Repaired inverse coefficient function in `\Gamma_4(\mathbb{Z})`. -/
def gammaFourInvCoeffs (α : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 4 then -α 4 else if i = 5 then -α 5 else if i = 6 then -α 6
  else if i = 7 then -α 7 + 4 * α 4 ^ 2 else if i = 8 then -α 8 + 9 * α 5 * α 4
  else if i = 9 then -α 9 + 10 * α 6 * α 4 + 5 * α 5 ^ 2
  else if i = 10 then -α 10 + 11 * α 7 * α 4 + 11 * α 6 * α 5 - 22 * α 4 ^ 3
  else if i = 11 then -α 11 + 12 * α 8 * α 4 + 12 * α 7 * α 5 + 6 * α 6 ^ 2 - 78 * α 5 * α 4 ^ 2
  else if i = 13 then α 13 + α 7 + α 5 + α 7 * α 4 else if i = 15 then α 15 else 0

/-- Explicit unfolding of `gammaFourInvCoeffs`. -/
theorem gammaFourInvCoeffs_def (α : ℕ → ℤ) (i : ℕ) :
    gammaFourInvCoeffs α i =
      if i = 4 then -α 4 else if i = 5 then -α 5 else if i = 6 then -α 6
      else if i = 7 then -α 7 + 4 * α 4 ^ 2 else if i = 8 then -α 8 + 9 * α 5 * α 4
      else if i = 9 then -α 9 + 10 * α 6 * α 4 + 5 * α 5 ^ 2
      else if i = 10 then -α 10 + 11 * α 7 * α 4 + 11 * α 6 * α 5 - 22 * α 4 ^ 3
      else if i = 11 then
        -α 11 + 12 * α 8 * α 4 + 12 * α 7 * α 5 + 6 * α 6 ^ 2 - 78 * α 5 * α 4 ^ 2
      else if i = 13 then α 13 + α 7 + α 5 + α 7 * α 4
      else if i = 15 then α 15 else 0 := by unfold gammaFourInvCoeffs; rfl

/-- Repaired commutator coefficient function in `\Gamma_4(\mathbb{Z})`. -/
def gammaFourCommCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 8 then α 5 * β 4 - β 5 * α 4 else if i = 9 then 2 * (α 6 * β 4 - β 6 * α 4)
  else if i = 10 then 3 * (α 7 * β 4 - β 7 * α 4) + (α 6 * β 5 - β 6 * α 5) +
    6 * α 4 * β 4 * (β 4 - α 4)
  else if i = 11 then 4 * (α 8 * β 4 - β 8 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) +
    2 * (α 5 * β 4 ^ 2 - β 5 * α 4 ^ 2) + 20 * α 4 * β 4 * (β 5 - α 5)
  else if i = 13 then α 7 * β 4 - β 7 * α 4 else if i = 15 then α 7 * β 5 - β 7 * α 5 else 0

/-- Explicit unfolding of `gammaFourCommCoeffs`. -/
theorem gammaFourCommCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaFourCommCoeffs α β i =
      if i = 8 then α 5 * β 4 - β 5 * α 4 else if i = 9 then 2 * (α 6 * β 4 - β 6 * α 4)
      else if i = 10 then 3 * (α 7 * β 4 - β 7 * α 4) + (α 6 * β 5 - β 6 * α 5) +
        6 * α 4 * β 4 * (β 4 - α 4)
      else if i = 11 then 4 * (α 8 * β 4 - β 8 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) +
        2 * (α 5 * β 4 ^ 2 - β 5 * α 4 ^ 2) + 20 * α 4 * β 4 * (β 5 - α 5)
      else if i = 13 then α 7 * β 4 - β 7 * α 4
      else if i = 15 then α 7 * β 5 - β 7 * α 5 else 0 := by unfold gammaFourCommCoeffs; rfl

/-- Explicit multiplication formula in `GammaGroup ℤ 4`. -/
theorem gammaFour_ofCoeffs_mul (α β : ℕ → ℤ) :
    GammaGroup.ofCoeffs ℤ 4 (by decide) α * GammaGroup.ofCoeffs ℤ 4 (by decide) β =
      GammaGroup.ofCoeffs ℤ 4 (by decide) (gammaFourProdCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 4 := by decide
  let f := JenningsQuot.mkOfCoeffs 4 (commutatorBound 4) hk α
  let g := JenningsQuot.mkOfCoeffs 4 (commutatorBound 4) hk β
  have hmul : GammaGroup.ofCoeffs ℤ 4 hk α * GammaGroup.ofCoeffs ℤ 4 hk β =
      jkToGamma ℤ 4 hk (f * g) := by
    change gammaMk ℤ 4 hk (jenningsQuotMk ℤ 4 _ f) * gammaMk ℤ 4 hk (jenningsQuotMk ℤ 4 _ g) =
      gammaMk ℤ 4 hk (jenningsQuotMk ℤ 4 _ (f * g))
    rw [← map_mul, ← map_mul]
  rw [hmul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      coeff_mkOfCoeffs_mul_eq hk α β (hid.trans_le (reductionBound_bounds 4).2)]
    rw [reductionBound_four] at hid
    interval_cases i <;>
      · simp +decide only [commutatorBound_four, Finset.sum_Ico_eq_sum_range,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
          coeff_tailSeries, coeff_tailSeries_sq_of_lt hk β, coeff_tailSeries_cube_of_lt hk β,
          gammaFourProdCoeffs_def, reduceIte]
        dsimp [Nat.choose]; ring
  · rw [GammaGroup.zmodTwoCoeff_jkToGamma, GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      coeff_mkOfCoeffs_mul_eq hk α β hic]
    rw [reductionBound_four] at hid; rw [commutatorBound_four] at hic
    have hi_cases : i = 13 ∨ i = 15 := by omega
    rcases hi_cases with rfl | rfl <;>
      · simp +decide only [commutatorBound_four, Finset.sum_Ico_eq_sum_range,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
          coeff_tailSeries, gammaFourProdCoeffs_def, reduceIte]
        dsimp [Nat.choose]; push_cast
        simp only [coeff_sq_zmod_two, Nat.reduceMod, one_ne_zero, ↓reduceIte, mul_zero, add_zero,
          Nat.reduceDiv, coeff_tailSeries, Nat.reduceLeDiff, commutatorBound_four, Nat.reduceLT,
          and_self, Std.le_refl, and_true, Int.cast_zero, zero_add, Nat.mod_self, Order.lt_two_iff,
          zero_le, Nat.div_self, Nat.not_ofNat_le_one, Nat.one_lt_ofNat, Nat.mod_succ,
          coeff_zero_eq_constantCoeff, map_pow, Int.cast_pow, zmod_two_pow_ofNat, zmod_two_ofNat]
        simp +decide only [coeff_tailSeries_cube_of_lt hk β, reduceIte]
        rw [← sub_eq_zero]
        try rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_tailSeries]
        simp +decide only [reduceIte, Int.cast_zero, mul_zero]; ring_nf

/-- Sharp repaired inversion formula in `GammaGroup ℤ 4`. -/
theorem gammaFour_ofCoeffs_inv (α : ℕ → ℤ) :
    (GammaGroup.ofCoeffs ℤ 4 (by decide) α)⁻¹ =
      GammaGroup.ofCoeffs ℤ 4 (by decide) (gammaFourInvCoeffs α) := by
  have hk : (2 : ℕ) ≤ 4 := by decide
  apply mul_left_cancel (a := GammaGroup.ofCoeffs ℤ 4 hk α)
  rw [mul_inv_cancel, gammaFour_ofCoeffs_mul, ← GammaGroup.ofCoeffs_zero hk,
    GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      Pi.zero_apply]
    rw [reductionBound_four] at hid
    interval_cases i <;>
      · simp +decide only [gammaFourProdCoeffs_def, gammaFourInvCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd, Pi.zero_apply, Int.cast_zero]
    rw [reductionBound_four] at hid; rw [commutatorBound_four] at hic
    have hi_cases : i = 13 ∨ i = 15 := by omega
    rcases hi_cases with rfl | rfl
    · simp +decide only [gammaFourProdCoeffs_def, gammaFourInvCoeffs_def, reduceIte]
      push_cast; simp [zmod_two_ofNat]; ring_nf; simp [zmod_two_ofNat]
    · simp +decide only [gammaFourProdCoeffs_def, gammaFourInvCoeffs_def, reduceIte]
      push_cast; simp [zmod_two_ofNat]; ring_nf; simp [zmod_two_ofNat]

/-- Concrete evaluation at `f = p'(x + x^{11} + O(x^{16}))` showing that the degree-`11`
coefficient of `f⁻¹` in `GammaGroup ℤ 4` equals `-1`. -/
theorem gammaFour_inv_eleven_counterexample_eq :
    GammaGroup.exactCoeff (by decide) 11 (by decide)
      (GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 11 then 1 else 0))⁻¹ = -1 := by
  rw [gammaFour_ofCoeffs_inv,
    GammaGroup.exactCoeff_ofCoeffs (by decide) _ (by decide) (by decide)]
  decide

/-- Concrete counterexample showing that the degree-`11` coefficient of `f⁻¹` for
`f = p'(x + x^{11} + O(x^{16}))` in `GammaGroup ℤ 4` is not `+1` (`+\alpha_{11}`). -/
theorem gammaFour_inv_eleven_counterexample_ne :
    GammaGroup.exactCoeff (by decide) 11 (by decide)
      (GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 11 then 1 else 0))⁻¹ ≠ 1 := by
  rw [gammaFour_inv_eleven_counterexample_eq]; decide

/-- Sharp repaired commutator formula in `GammaGroup ℤ 4`. -/
theorem gammaFour_ofCoeffs_commutator (α β : ℕ → ℤ) :
    ⁅GammaGroup.ofCoeffs ℤ 4 (by decide) α, GammaGroup.ofCoeffs ℤ 4 (by decide) β⁆ =
      GammaGroup.ofCoeffs ℤ 4 (by decide) (gammaFourCommCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 4 := by decide
  apply mul_right_cancel (b := GammaGroup.ofCoeffs ℤ 4 hk β * GammaGroup.ofCoeffs ℤ 4 hk α)
  rw [commutatorElement_mul_swap, gammaFour_ofCoeffs_mul, gammaFour_ofCoeffs_mul,
    gammaFour_ofCoeffs_mul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
    rw [reductionBound_four] at hid
    rcases lt_or_ge i 7 with hi7 | hi7
    · interval_cases i <;>
        · simp +decide only [gammaFourProdCoeffs_def, reduceIte]
          simp +decide only [gammaFourCommCoeffs_def, reduceIte]; ring
    · interval_cases i <;>
        · simp +decide only [gammaFourProdCoeffs_def, gammaFourCommCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
    rw [reductionBound_four] at hid; rw [commutatorBound_four] at hic
    have hi_cases : i = 13 ∨ i = 15 := by omega
    rcases hi_cases with rfl | rfl <;>
      · simp +decide only [gammaFourProdCoeffs_def, gammaFourCommCoeffs_def, reduceIte]
        rw [← sub_eq_zero]; push_cast; ring_nf; simp [zmod_two_ofNat]

/-- Concrete evaluation at `f = p'(x + x^5 + O(x^{16}))` and `g = p'(x + x^4 + O(x^{16}))` showing
that the degree-`11` coefficient of `⁅f, g⁆` in `GammaGroup ℤ 4` equals `2`. -/
theorem gammaFour_commutator_eleven_counterexample_eq :
    GammaGroup.exactCoeff (by decide) 11 (by decide)
      ⁅GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 5 then 1 else 0),
        GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 4 then 1 else 0)⁆ = 2 := by
  rw [gammaFour_ofCoeffs_commutator,
    GammaGroup.exactCoeff_ofCoeffs (by decide) _ (by decide) (by decide)]
  decide

/-- Concrete counterexample showing that for `f = p'(x + x^5 + O(x^{16}))` and
`g = p'(x + x^4 + O(x^{16}))`, the degree-`11` coefficient of `⁅f, g⁆` in `GammaGroup ℤ 4` is not
`10`. -/
theorem gammaFour_commutator_eleven_counterexample_ne :
    GammaGroup.exactCoeff (by decide) 11 (by decide)
      ⁅GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 5 then 1 else 0),
        GammaGroup.ofCoeffs ℤ 4 (by decide) (fun i ↦ if i = 4 then 1 else 0)⁆ ≠ 10 := by
  rw [gammaFour_commutator_eleven_counterexample_eq]; decide

private def zmodTwoToFour (z : ZMod 2) : ZMod 4 := (2 : ZMod 4) * (z.val : ZMod 4)
private theorem zmodTwoToFour_zero : zmodTwoToFour 0 = 0 := by decide

private theorem zmodTwoToFour_add (z₁ z₂ : ZMod 2) :
    zmodTwoToFour (z₁ + z₂) = zmodTwoToFour z₁ + zmodTwoToFour z₂ := by revert z₁ z₂; decide

private theorem zmodTwoToFour_intCast (n : ℤ) :
    zmodTwoToFour (n : ZMod 2) = (2 : ZMod 4) * (n : ZMod 4) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : ((m + m : ℤ) : ZMod 2) = 0 := by push_cast; exact zmod_two_add_self (m : ZMod 2)
    rw [hm2, zmodTwoToFour_zero]; push_cast
    rw [show (2 : ZMod 4) * ((m : ZMod 4) + (m : ZMod 4)) = (4 : ZMod 4) * (m : ZMod 4) by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul]
  · have hm2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by push_cast; simp [zmod_two_ofNat]
    rw [hm2, show zmodTwoToFour 1 = 2 by decide]; push_cast
    rw [show (2 : ZMod 4) * (2 * (m : ZMod 4) + 1) = (4 : ZMod 4) * (m : ZMod 4) + 2 by ring,
      show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]

private noncomputable def gammaFourRetraction :
    ↥(gammaTwoMulSubgroup ℤ 4 (by decide)) →* Multiplicative (ZMod 4 × ZMod 2) where
  toFun x := Multiplicative.ofAdd
    ((cExact (by decide) 11 (by decide) x.1 : ZMod 4) -
        2 * (cExact (by decide) 8 (by decide) x.1 : ZMod 4) +
        zmodTwoToFour (cMod2 (by decide) 15 (by decide) (by decide) (by decide) x.1),
      (cExact (by decide) 9 (by decide) x.1 : ZMod 2))
  map_one' := by apply Multiplicative.toAdd.injective; simp [cExact, cMod2, zmodTwoToFour_zero]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add,
        cExact_sub_mul (by decide) 11 (by decide) (by decide) x y,
        cExact_sub_mul (by decide) 8 (by decide) (by decide) x y,
        cMod2_sub_mul (by decide) 15 (by decide) (by decide) (by decide) x y,
        Int.cast_add, zmodTwoToFour_add]; ring
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.snd_add,
        cExact_sub_mul (by decide) 9 (by decide) (by decide) x y, Int.cast_add]

private theorem gammaFourRetraction_surjective : Function.Surjective gammaFourRetraction := by
  intro y
  rcases h : Multiplicative.toAdd y with ⟨z₁, z₂⟩
  have hk : (2 : ℕ) ≤ 4 := by decide
  let α : ℕ → ℤ := fun i ↦ if i = 11 then (z₁.val : ℤ) else if i = 9 then (z₂.val : ℤ) else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ 4 hk α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ by dsimp [α]; split_ifs <;> omega⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  dsimp only [gammaFourRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
  rw [h, GammaGroup.exactCoeff_ofCoeffs hk α (i := 11) (by decide) (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk α (i := 8) (by decide) (by decide),
    GammaGroup.exactCoeff_ofCoeffs hk α (i := 9) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk α (i := 15) (by decide) (by decide) (by decide)]
  ext <;> simp [α, zmodTwoToFour_zero]

private theorem two_dvd_sq_sub_self (a : ℤ) : 2 ∣ a ^ 2 - a := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

private theorem gammaFourRetraction_ker :
    (commutator (GammaGroup ℤ 4 (by decide))).subgroupOf
      (gammaTwoMulSubgroup ℤ 4 (by decide)) = gammaFourRetraction.ker := by
  have hk : (2 : ℕ) ≤ 4 := by decide
  apply le_antisymm
  · refine commutator_subgroupOf_le_ker
      (commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk) gammaFourRetraction fun f g ↦ ?_
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (gammaFourRetraction ⟨⁅_, _⁆, _⟩) = (0, 0)
    dsimp only [gammaFourRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
    rw [gammaFour_ofCoeffs_commutator,
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 11) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 8) (by decide) (by decide),
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 9) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 15) (by decide) (by decide) (by decide),
      zmodTwoToFour_intCast]
    simp +decide only [gammaFourCommCoeffs_def, reduceIte]
    ext
    · obtain ⟨mβ, hmβ⟩ := two_dvd_sq_sub_self (β 4)
      obtain ⟨mα, hmα⟩ := two_dvd_sq_sub_self (α 4)
      have hdvd4 : (4 : ℤ) ∣
          (4 * (α 8 * β 4 - β 8 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) +
              2 * (α 5 * β 4 ^ 2 - β 5 * α 4 ^ 2) + 20 * α 4 * β 4 * (β 5 - α 5)) -
            2 * (α 5 * β 4 - β 5 * α 4) + 2 * (α 7 * β 5 - β 7 * α 5) :=
        ⟨(α 8 * β 4 - β 8 * α 4) + (α 7 * β 5 - β 7 * α 5) + α 5 * mβ - β 5 * mα +
          5 * α 4 * β 4 * (β 5 - α 5), by linear_combination 2 * α 5 * hmβ - 2 * β 5 * hmα⟩
      have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hdvd4
      push_cast at hz0 ⊢; exact hz0
    · push_cast; simp [zmod_two_ofNat]
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ 4 hk)
    have hcoords := congrArg Multiplicative.toAdd hker
    dsimp only [gammaFourRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one]
      at hcoords
    have hc1 := congrArg Prod.fst hcoords
    have hc2 := congrArg Prod.snd hcoords
    let a8 := cExact hk 8 (by decide) x; let a9 := cExact hk 9 (by decide) x
    let a10 := cExact hk 10 (by decide) x; let a11 := cExact hk 11 (by decide) x
    let a13 := cMod2 hk 13 (by decide) (by decide) (by decide) x
    let a15 := cMod2 hk 15 (by decide) (by decide) (by decide) x
    let r13 : ℤ := a13.val; let r15 : ℤ := a15.val
    obtain ⟨m9, hm9⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a9 2).mp hc2
    have hc1_cast : ((a11 - 2 * a8 - 2 * r15 : ℤ) : ZMod 4) = 0 := by
      have hr15 : zmodTwoToFour a15 = (2 : ZMod 4) * (r15 : ZMod 4) := rfl
      have hneg2 : -(2 : ZMod 4) * (r15 : ZMod 4) = (2 : ZMod 4) * (r15 : ZMod 4) := by
        rw [show -(2 : ZMod 4) = (2 : ZMod 4) by decide]
      push_cast; rw [sub_eq_add_neg _ (2 * (r15 : ZMod 4)), ← neg_mul, hneg2, ← hr15]; exact hc1
    obtain ⟨m11, hm11⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hc1_cast
    let elem (d : ℕ) := GammaGroup.ofCoeffs ℤ 4 hk (fun i ↦ if i = d then 1 else 0)
    have hw (a b : ℕ) : ⁅elem a, elem b⁆ ∈ commutator (GammaGroup ℤ 4 hk) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hsub := commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk
    let W (a b : ℕ) : ↥(gammaTwoMulSubgroup ℤ 4 hk) := ⟨⁅elem a, elem b⁆, hsub (hw a b)⟩
    let P := W 8 4 ^ m11 * W 6 4 ^ m9 * W 6 5 ^ (a10 - 3 * r13) *
      W 5 4 ^ a8 * W 7 4 ^ r13 * W 7 5 ^ r15
    suffices hx_eq : x = P.1 from
      hx_eq ▸ mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (zpow_mem (hw 8 4) _)
        (zpow_mem (hw 6 4) _)) (zpow_mem (hw 6 5) _)) (zpow_mem (hw 5 4) _))
        (zpow_mem (hw 7 4) _)) (zpow_mem (hw 7 5) _)
    rw [GammaGroup.ext_coords_int hk]
    refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · change cExact hk i hid x = cExact hk i hid P.1
      simp only [P, cExact_sub_mul hk i hik hid, cExact_sub_zpow hk i hik hid]
      dsimp only [cExact, W, elem]
      simp only [gammaFour_ofCoeffs_commutator, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
      rw [reductionBound_four] at hid
      rcases lt_or_ge i 8 with hi8 | hi8
      · have := (mem_gammaTwoMulSubgroup_iff hk).mp hx i hik hi8
        interval_cases i <;> · simp +decide only [gammaFourCommCoeffs_def, reduceIte]; omega
      · interval_cases i <;>
          · simp +decide only [gammaFourCommCoeffs_def, reduceIte]
            dsimp [a8, a9, a10, a11, cExact] at hm9 hm11 ⊢; omega
    · change cMod2 hk i hid hic hodd x = cMod2 hk i hid hic hodd P.1
      simp only [P, cMod2_sub_mul hk i hid hic hodd, cMod2_sub_zpow hk i hid hic hodd]
      dsimp only [cMod2, W, elem]
      simp only [gammaFour_ofCoeffs_commutator,
        GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
      rw [reductionBound_four] at hid; rw [commutatorBound_four] at hic
      have hi_cases : i = 13 ∨ i = 15 := by omega
      rcases hi_cases with rfl | rfl
      · simp +decide only [gammaFourCommCoeffs_def, reduceIte]; dsimp [r13, a13, cMod2]; simp
      · simp +decide only [gammaFourCommCoeffs_def, reduceIte]; dsimp [r15, a15, cMod2]; simp

/-- Group isomorphism `p'(\mathcal{J}_8^{16}(\mathbb{Z})) / [\Gamma_4, \Gamma_4] \simeq*
\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def gammaFourTorsionQuotEquiv :
    ↥(gammaTwoMulSubgroup ℤ 4 (by decide)) ⧸
      (commutator (GammaGroup ℤ 4 (by decide))).subgroupOf
        (gammaTwoMulSubgroup ℤ 4 (by decide)) ≃*
    Multiplicative (ZMod 4 × ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq gammaFourRetraction_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      gammaFourRetraction gammaFourRetraction_surjective)

/-! ### Case `k = 3` (`\Gamma_3(\mathbb{Z})`, `d_3 = 7`, `c_3 = 10`) -/

/-- Repaired product coefficient function in `\Gamma_3(\mathbb{Z})`. -/
def gammaThreeProdCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 3 then α 3 + β 3 else if i = 4 then α 4 + β 4
  else if i = 5 then α 5 + β 5 + 3 * α 3 * β 3
  else if i = 6 then α 6 + β 6 + 4 * α 4 * β 3 + 3 * α 3 * β 4
  else if i = 7 then α 7 + β 7 + α 5 * β 3 + α 3 * β 3 + α 3 * β 5
  else if i = 9 then α 9 + β 9 + α 7 * β 3 + α 5 * β 5 + α 3 * β 7 + α 3 * β 3 + α 3 * β 4 else 0

/-- Explicit unfolding of `gammaThreeProdCoeffs`. -/
theorem gammaThreeProdCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaThreeProdCoeffs α β i =
      if i = 3 then α 3 + β 3 else if i = 4 then α 4 + β 4
      else if i = 5 then α 5 + β 5 + 3 * α 3 * β 3
      else if i = 6 then α 6 + β 6 + 4 * α 4 * β 3 + 3 * α 3 * β 4
      else if i = 7 then α 7 + β 7 + α 5 * β 3 + α 3 * β 3 + α 3 * β 5
      else if i = 9 then α 9 + β 9 + α 7 * β 3 + α 5 * β 5 + α 3 * β 7 + α 3 * β 3 + α 3 * β 4
      else 0 := by unfold gammaThreeProdCoeffs; rfl

/-- Inverse coefficient function in `\Gamma_3(\mathbb{Z})`. -/
def gammaThreeInvCoeffs (α : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 3 then -α 3 else if i = 4 then -α 4 else if i = 5 then -α 5 + 3 * α 3 ^ 2
  else if i = 6 then -α 6 + 4 * α 4 * α 3 + 3 * α 3 * α 4 else if i = 7 then α 7
  else if i = 9 then α 9 + α 3 + α 5 + α 3 * α 4 + α 3 * α 5 else 0

/-- Explicit unfolding of `gammaThreeInvCoeffs`. -/
theorem gammaThreeInvCoeffs_def (α : ℕ → ℤ) (i : ℕ) :
    gammaThreeInvCoeffs α i =
      if i = 3 then -α 3 else if i = 4 then -α 4 else if i = 5 then -α 5 + 3 * α 3 ^ 2
      else if i = 6 then -α 6 + 4 * α 4 * α 3 + 3 * α 3 * α 4 else if i = 7 then α 7
      else if i = 9 then
        α 9 + α 3 + α 5 + α 3 * α 4 + α 3 * α 5 else 0 := by unfold gammaThreeInvCoeffs; rfl

/-- Commutator coefficient function in `\Gamma_3(\mathbb{Z})`. -/
def gammaThreeCommCoeffs (α β : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 6 then α 4 * β 3 - β 4 * α 3 else if i = 9 then α 4 * β 3 - β 4 * α 3 else 0

/-- Explicit unfolding of `gammaThreeCommCoeffs`. -/
theorem gammaThreeCommCoeffs_def (α β : ℕ → ℤ) (i : ℕ) :
    gammaThreeCommCoeffs α β i =
      if i = 6 then α 4 * β 3 - β 4 * α 3
      else if i = 9 then α 4 * β 3 - β 4 * α 3 else 0 := by unfold gammaThreeCommCoeffs; rfl

/-- Sharp repaired multiplication formula in `GammaGroup ℤ 3`. -/
theorem gammaThree_ofCoeffs_mul (α β : ℕ → ℤ) :
    GammaGroup.ofCoeffs ℤ 3 (by decide) α * GammaGroup.ofCoeffs ℤ 3 (by decide) β =
      GammaGroup.ofCoeffs ℤ 3 (by decide) (gammaThreeProdCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  let f := JenningsQuot.mkOfCoeffs 3 (commutatorBound 3) hk α
  let g := JenningsQuot.mkOfCoeffs 3 (commutatorBound 3) hk β
  have hmul : GammaGroup.ofCoeffs ℤ 3 hk α * GammaGroup.ofCoeffs ℤ 3 hk β =
      jkToGamma ℤ 3 hk (f * g) := by
    change gammaMk ℤ 3 hk (jenningsQuotMk ℤ 3 _ f) * gammaMk ℤ 3 hk (jenningsQuotMk ℤ 3 _ g) =
      gammaMk ℤ 3 hk (jenningsQuotMk ℤ 3 _ (f * g))
    rw [← map_mul, ← map_mul]
  rw [hmul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_jkToGamma, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      coeff_mkOfCoeffs_mul_eq hk α β (hid.trans_le (reductionBound_bounds 3).2)]
    rw [reductionBound_three] at hid
    interval_cases i <;>
      · simp +decide only [commutatorBound_three, Finset.sum_Ico_eq_sum_range,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
          coeff_tailSeries, coeff_tailSeries_sq_of_lt hk β, coeff_tailSeries_cube_of_lt hk β,
          gammaThreeProdCoeffs_def, reduceIte]
        dsimp [Nat.choose]; ring
  · rw [GammaGroup.zmodTwoCoeff_jkToGamma, GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      coeff_mkOfCoeffs_mul_eq hk α β hic]
    rw [reductionBound_three] at hid; rw [commutatorBound_three] at hic
    have hi_cases : i = 7 ∨ i = 9 := by omega
    rcases hi_cases with rfl | rfl <;>
      · simp +decide only [commutatorBound_three, Finset.sum_Ico_eq_sum_range,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
          coeff_tailSeries, coeff_tailSeries_cube_of_lt hk β, gammaThreeProdCoeffs_def, reduceIte]
        dsimp [Nat.choose]; push_cast
        rw [← sub_eq_zero]; simp [zmod_two_ofNat]; ring_nf

/-- Concrete evaluation at `f = 1` and `g = p'(x + x^3 + O(x^{10}))` showing that the degree-`3`
coefficient of `f * g` in `GammaGroup ℤ 3` equals `1`. -/
theorem gammaThree_mul_three_counterexample_eq :
    GammaGroup.exactCoeff (by decide) 3 (by decide)
      ((1 : GammaGroup ℤ 3 (by decide)) *
        GammaGroup.ofCoeffs ℤ 3 (by decide) (fun i ↦ if i = 3 then 1 else 0)) = 1 := by
  rw [one_mul, GammaGroup.exactCoeff_ofCoeffs (by decide) _ (by decide) (by decide)]
  decide

/-- Concrete counterexample showing that for `f = 1` and `g = p'(x + x^3 + O(x^{10}))` in
`GammaGroup ℤ 3`, the degree-`3` coefficient of `f * g` is not `0` (`\alpha_3 + \beta_4`). -/
theorem gammaThree_mul_three_counterexample_ne :
    GammaGroup.exactCoeff (by decide) 3 (by decide)
      ((1 : GammaGroup ℤ 3 (by decide)) *
        GammaGroup.ofCoeffs ℤ 3 (by decide) (fun i ↦ if i = 3 then 1 else 0)) ≠ 0 := by
  rw [gammaThree_mul_three_counterexample_eq]; decide

/-- Explicit inversion formula in `GammaGroup ℤ 3`. -/
theorem gammaThree_ofCoeffs_inv (α : ℕ → ℤ) :
    (GammaGroup.ofCoeffs ℤ 3 (by decide) α)⁻¹ =
      GammaGroup.ofCoeffs ℤ 3 (by decide) (gammaThreeInvCoeffs α) := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  apply mul_left_cancel (a := GammaGroup.ofCoeffs ℤ 3 hk α)
  rw [mul_inv_cancel, gammaThree_ofCoeffs_mul, ← GammaGroup.ofCoeffs_zero hk,
    GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid,
      Pi.zero_apply]
    rw [reductionBound_three] at hid
    interval_cases i <;>
      · simp +decide only [gammaThreeProdCoeffs_def, gammaThreeInvCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd, Pi.zero_apply, Int.cast_zero]
    rw [reductionBound_three] at hid; rw [commutatorBound_three] at hic
    have hi_cases : i = 7 ∨ i = 9 := by omega
    rcases hi_cases with rfl | rfl
    · simp +decide only [gammaThreeProdCoeffs_def, gammaThreeInvCoeffs_def, reduceIte]
      push_cast; ring_nf; simp [zmod_two_ofNat]
    · simp +decide only [gammaThreeProdCoeffs_def, gammaThreeInvCoeffs_def, reduceIte]
      push_cast; simp [zmod_two_ofNat]; ring_nf; simp [zmod_two_ofNat]

/-- Explicit commutator formula in `GammaGroup ℤ 3`. -/
theorem gammaThree_ofCoeffs_commutator (α β : ℕ → ℤ) :
    ⁅GammaGroup.ofCoeffs ℤ 3 (by decide) α, GammaGroup.ofCoeffs ℤ 3 (by decide) β⁆ =
      GammaGroup.ofCoeffs ℤ 3 (by decide) (gammaThreeCommCoeffs α β) := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  apply mul_right_cancel (b := GammaGroup.ofCoeffs ℤ 3 hk β * GammaGroup.ofCoeffs ℤ 3 hk α)
  rw [commutatorElement_mul_swap, gammaThree_ofCoeffs_mul, gammaThree_ofCoeffs_mul,
    gammaThree_ofCoeffs_mul, GammaGroup.ext_coords_int hk]
  refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
  · rw [GammaGroup.exactCoeff_ofCoeffs hk _ hik hid, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
    rw [reductionBound_three] at hid
    interval_cases i <;>
      · simp +decide only [gammaThreeProdCoeffs_def, reduceIte]
        simp +decide only [gammaThreeCommCoeffs_def, reduceIte]; ring
  · rw [GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd,
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
    rw [reductionBound_three] at hid; rw [commutatorBound_three] at hic
    have hi_cases : i = 7 ∨ i = 9 := by omega
    rcases hi_cases with rfl | rfl
    · simp +decide only [gammaThreeProdCoeffs_def, reduceIte]
      simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
      rw [← sub_eq_zero]; push_cast; ring_nf
    · simp +decide only [gammaThreeProdCoeffs_def, reduceIte]
      simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
      rw [← sub_eq_zero]; push_cast; ring_nf; simp [zmod_two_ofNat]

private noncomputable def gammaThreeRetraction :
    ↥(gammaTwoMulSubgroup ℤ 3 (by decide)) →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := Multiplicative.ofAdd
    (cMod2 (by decide) 7 (by decide) (by decide) (by decide) x.1,
      (cExact (by decide) 6 (by decide) x.1 : ZMod 2) +
        cMod2 (by decide) 9 (by decide) (by decide) (by decide) x.1)
  map_one' := by apply Multiplicative.toAdd.injective; simp [cExact, cMod2]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add,
        cMod2_sub_mul (by decide) 7 (by decide) (by decide) (by decide) x y]
    · simp only [toAdd_ofAdd, toAdd_mul, Prod.snd_add,
        cExact_sub_mul (by decide) 6 (by decide) (by decide) x y,
        cMod2_sub_mul (by decide) 9 (by decide) (by decide) (by decide) x y, Int.cast_add]; ring

private theorem gammaThreeRetraction_surjective : Function.Surjective gammaThreeRetraction := by
  intro y
  rcases h : Multiplicative.toAdd y with ⟨z₁, z₂⟩
  have hk : (2 : ℕ) ≤ 3 := by decide
  let α : ℕ → ℤ := fun i ↦ if i = 7 then (z₁.val : ℤ) else if i = 9 then (z₂.val : ℤ) else 0
  refine ⟨⟨GammaGroup.ofCoeffs ℤ 3 hk α,
    ofCoeffs_mem_gammaTwoMulSubgroup hk fun i hi ↦ by dsimp [α]; split_ifs <;> omega⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  dsimp only [gammaThreeRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
  rw [h, GammaGroup.exactCoeff_ofCoeffs hk α (i := 6) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk α (i := 7) (by decide) (by decide) (by decide),
    GammaGroup.zmodTwoCoeff_ofCoeffs hk α (i := 9) (by decide) (by decide) (by decide)]
  ext <;> simp [α]

private theorem gammaThreeRetraction_ker :
    (commutator (GammaGroup ℤ 3 (by decide))).subgroupOf
      (gammaTwoMulSubgroup ℤ 3 (by decide)) = gammaThreeRetraction.ker := by
  have hk : (2 : ℕ) ≤ 3 := by decide
  apply le_antisymm
  · refine commutator_subgroupOf_le_ker
      (commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk) gammaThreeRetraction fun f g ↦ ?_
    obtain ⟨α, rfl⟩ := GammaGroup.exists_ofCoeffs hk f
    obtain ⟨β, rfl⟩ := GammaGroup.exists_ofCoeffs hk g
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (gammaThreeRetraction ⟨⁅_, _⁆, _⟩) = (0, 0)
    dsimp only [gammaThreeRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cExact, cMod2]
    rw [gammaThree_ofCoeffs_commutator,
      GammaGroup.exactCoeff_ofCoeffs hk _ (i := 6) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 7) (by decide) (by decide) (by decide),
      GammaGroup.zmodTwoCoeff_ofCoeffs hk _ (i := 9) (by decide) (by decide) (by decide)]
    simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
    ext
    · rfl
    · exact zmod_two_add_self _
  · rintro ⟨x, hx⟩ hker
    change x ∈ commutator (GammaGroup ℤ 3 hk)
    have hcoords := congrArg Multiplicative.toAdd hker
    dsimp only [gammaThreeRetraction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one]
      at hcoords
    have hc1 := congrArg Prod.fst hcoords
    have hc2 := congrArg Prod.snd hcoords
    let a6 := cExact hk 6 (by decide) x
    let v₁ : GammaGroup ℤ 3 hk :=
      ⁅GammaGroup.ofCoeffs ℤ 3 hk (fun i ↦ if i = 4 then 1 else 0),
        GammaGroup.ofCoeffs ℤ 3 hk (fun i ↦ if i = 3 then 1 else 0)⁆
    have hv₁ : v₁ ∈ commutator (GammaGroup ℤ 3 hk) :=
      Subgroup.commutator_mem_commutator trivial trivial
    have hsub := commutator_gammaGroup_le_gammaTwoMulSubgroup (R := ℤ) hk
    let P : ↥(gammaTwoMulSubgroup ℤ 3 hk) := ⟨v₁, hsub hv₁⟩ ^ a6
    suffices hx_eq : x = P.1 from hx_eq ▸ zpow_mem hv₁ a6
    rw [GammaGroup.ext_coords_int hk]
    refine ⟨fun i hik hid ↦ ?_, fun i hid hic hodd ↦ ?_⟩
    · change cExact hk i hid x = cExact hk i hid P.1
      simp only [P, cExact_sub_zpow hk i hik hid]
      dsimp only [cExact, v₁]
      rw [gammaThree_ofCoeffs_commutator, GammaGroup.exactCoeff_ofCoeffs hk _ hik hid]
      rw [reductionBound_three] at hid
      rcases lt_or_ge i 6 with hi6 | hi6
      · have := (mem_gammaTwoMulSubgroup_iff hk).mp hx i hik hi6
        interval_cases i <;> · simp +decide only [gammaThreeCommCoeffs_def, reduceIte]; omega
      · have hi6_eq : i = 6 := by omega
        subst hi6_eq
        simp +decide only [gammaThreeCommCoeffs_def, reduceIte]; dsimp [a6, cExact]; omega
    · change cMod2 hk i hid hic hodd x = cMod2 hk i hid hic hodd P.1
      simp only [P, cMod2_sub_zpow hk i hid hic hodd]
      dsimp only [cMod2, v₁]
      rw [gammaThree_ofCoeffs_commutator, GammaGroup.zmodTwoCoeff_ofCoeffs hk _ hid hic hodd]
      rw [reductionBound_three] at hid; rw [commutatorBound_three] at hic
      have hi_cases : i = 7 ∨ i = 9 := by omega
      rcases hi_cases with rfl | rfl
      · simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
        dsimp [cMod2] at hc1 ⊢; rw [hc1, Int.cast_zero, mul_zero]
      · simp +decide only [gammaThreeCommCoeffs_def, reduceIte]
        have ha9 := eq_neg_of_add_eq_zero_right hc2
        rw [zmod_two_neg] at ha9
        dsimp [a6, cExact, cMod2] at ha9 ⊢
        rw [← ha9, Int.cast_one, mul_one]

/-- Group isomorphism `p'(\mathcal{J}_6^{10}(\mathbb{Z})) / [\Gamma_3, \Gamma_3] \simeq*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def gammaThreeTorsionQuotEquivProd :
    ↥(gammaTwoMulSubgroup ℤ 3 (by decide)) ⧸
      (commutator (GammaGroup ℤ 3 (by decide))).subgroupOf
        (gammaTwoMulSubgroup ℤ 3 (by decide)) ≃*
    Multiplicative (ZMod 2 × ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq gammaThreeRetraction_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      gammaThreeRetraction gammaThreeRetraction_surjective)

/-- Group isomorphism `p'(\mathcal{J}_6^{10}(\mathbb{Z})) / [\Gamma_3, \Gamma_3] \simeq*
\mathrm{Multiplicative}(\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z})`. -/
noncomputable def gammaThreeTorsionQuotEquiv :
    ↥(gammaTwoMulSubgroup ℤ 3 (by decide)) ⧸
      (commutator (GammaGroup ℤ 3 (by decide))).subgroupOf
        (gammaTwoMulSubgroup ℤ 3 (by decide)) ≃*
    Multiplicative (Fin 2 → ZMod 2) :=
  gammaThreeTorsionQuotEquivProd.trans prodZModTwoMulEquivPi

end Papers.arxiv_2407_14019
