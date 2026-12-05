module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2408_16242.CentralQuotient
public import Papers.arxiv_2408_16242.Dihedral
public import Papers.arxiv_2408_16242.QuaternionCore

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber

/-!
# Harada's Number for Generalized Quaternion Groups (Section 4.3, Proposition 4.3)

This module completes Section 4.3 of Toshiyuki Abe's preprint by combining the faithful-character
Gramian evaluations in `QuaternionCore` with Corollary 3.7 (`CentralQuotient`) and Proposition 4.2
(`Dihedral`) via the central quotient isomorphism `QuaternionGroup n ⧸ Z(Q_{4n}) ≃* DihedralGroup n`
to establish Proposition 4.3 (`\label{prop4-34}`):
$$
  h(Q_{4n}) = n^2 = |Q_{4n}'|^2 \qquad (n \ge 2).
$$

## Main declarations

* `Papers.«arxiv-2408.16242».haradaNumber_quaternionGroup`: **Proposition 4.3 (`\label{prop4-34}`)**
  showing `Group.haradaNumber (QuaternionGroup n) = (n : ℚ) ^ 2` for every `n ≥ 2`.
* `Papers.«arxiv-2408.16242».haradaNumber_quaternionGroup_eq_card_commutator_sq`: commutator-order
  form `h(Q_{4n}) = |Q_{4n}'| ^ 2` for `n ≥ 2`.
* `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_quaternionGroup`: Harada–Chigira
  divisibility for all generalized quaternion groups `Q_{4n}` (`n ≥ 2`).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 4.3, Proposition 4.3 (`\label{prop4-34}`, lines 1550–1639):
    `haradaNumber_quaternionGroup`, `haradaNumber_quaternionGroup_eq_card_commutator_sq`,
    `card_commutator_dvd_haradaNumber_quaternionGroup`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators

section QuaternionAll

private theorem haradaNumber_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    [Finite (QuaternionGroup n)] :
    Group.haradaNumber (QuaternionGroup n) = (n : ℚ) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  set Z := Subgroup.center (QuaternionGroup n)
  have hZcard : Nat.card Z = 2 := natCard_center_quaternionGroup hn
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
    omega
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  obtain ⟨φ, hφ⟩ := exists_ne (1 : Z →* ℂˣ)
  have hmu : muVal (QuaternionGroup n) =
      (2 : ℝ) ^ (2 * orbitIndexCard (le_refl Z) Z) * muVal (QuaternionGroup n ⧸ Z) *
        ∏ a ∈ Finset.Ico 1 2, muPhi (le_refl Z) (φ ^ a) :=
    muVal_eq_prime_pow_mul_prod_Ico (le_refl Z) Nat.prime_two hZcard φ hφ
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.prod_singleton, pow_one,
    orbitIndexCard_center_quaternionGroup_of_odd hn hodd,
    muPhi_quaternionGroup_of_odd hn hodd φ hφ,
    muVal_congr (QuaternionGroup.quotientCenterMulEquiv hn),
    muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq,
    haradaNumber_dihedralGroup_of_odd hodd] at hmu
  have hsq : (Group.haradaNumber (QuaternionGroup n) : ℝ) ^ 2 = ((n : ℝ) ^ 2) ^ 2 := by
    rw [hmu]
    push_cast
    ring
  have hnn1 : (0 : ℝ) ≤ (Group.haradaNumber (QuaternionGroup n) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (QuaternionGroup n)).le
  have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hreal : (Group.haradaNumber (QuaternionGroup n) : ℝ) = (n : ℝ) ^ 2 := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  exact_mod_cast hreal

private theorem haradaNumber_quaternionGroup_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    [Finite (QuaternionGroup n)] :
    Group.haradaNumber (QuaternionGroup n) = (n : ℚ) ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  set Z := Subgroup.center (QuaternionGroup n)
  have hZcard : Nat.card Z = 2 := natCard_center_quaternionGroup hn
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
    omega
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  obtain ⟨φ, hφ⟩ := exists_ne (1 : Z →* ℂˣ)
  have hmu : muVal (QuaternionGroup n) =
      (2 : ℝ) ^ (2 * orbitIndexCard (le_refl Z) Z) * muVal (QuaternionGroup n ⧸ Z) *
        ∏ a ∈ Finset.Ico 1 2, muPhi (le_refl Z) (φ ^ a) :=
    muVal_eq_prime_pow_mul_prod_Ico (le_refl Z) Nat.prime_two hZcard φ hφ
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.prod_singleton, pow_one,
    orbitIndexCard_center_quaternionGroup_of_even hn heven,
    muPhi_quaternionGroup_of_even hn heven φ hφ,
    muVal_congr (QuaternionGroup.quotientCenterMulEquiv hn),
    muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq,
    haradaNumber_dihedralGroup_of_even (by omega) heven] at hmu
  have hsq : (Group.haradaNumber (QuaternionGroup n) : ℝ) ^ 2 = ((n : ℝ) ^ 2) ^ 2 := by
    rw [hmu]
    push_cast
    ring
  have hnn1 : (0 : ℝ) ≤ (Group.haradaNumber (QuaternionGroup n) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (QuaternionGroup n)).le
  have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hreal : (Group.haradaNumber (QuaternionGroup n) : ℝ) = (n : ℝ) ^ 2 := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  exact_mod_cast hreal

/-- **Proposition 4.3 (`\label{prop4-34}`, lines 1559–1561)**:
for every integer `n ≥ 2`, `h(QuaternionGroup n) = n ^ 2`. -/
theorem haradaNumber_quaternionGroup {n : ℕ} (hn : 2 ≤ n) [Finite (QuaternionGroup n)] :
    Group.haradaNumber (QuaternionGroup n) = (n : ℚ) ^ 2 := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact haradaNumber_quaternionGroup_of_even hn heven
  · exact haradaNumber_quaternionGroup_of_odd hn hodd

/-- **Proposition 4.3 (`\label{prop4-34}`), commutator-order form**:
for every integer `n ≥ 2`, `h(QuaternionGroup n) = |Q_{4n}'| ^ 2`. -/
theorem haradaNumber_quaternionGroup_eq_card_commutator_sq {n : ℕ} (hn : 2 ≤ n)
    [Finite (QuaternionGroup n)] :
    Group.haradaNumber (QuaternionGroup n) =
      (Nat.card (commutator (QuaternionGroup n)) : ℚ) ^ 2 := by
  rw [haradaNumber_quaternionGroup hn, natCard_commutator_quaternionGroup hn]

/-- Harada–Chigira divisibility for all generalized quaternion groups `Q_{4n}` (`n ≥ 2`). -/
theorem card_commutator_dvd_haradaNumber_quaternionGroup {n : ℕ} (hn : 2 ≤ n)
    [Finite (QuaternionGroup n)] :
    ∃ k : ℤ, Group.haradaNumber (QuaternionGroup n) =
      (Nat.card (commutator (QuaternionGroup n)) : ℚ) * k := by
  rw [haradaNumber_quaternionGroup_eq_card_commutator_sq hn]
  exact ⟨(Nat.card (commutator (QuaternionGroup n)) : ℤ), by push_cast; ring⟩

end QuaternionAll

end Papers.arxiv_2408_16242
