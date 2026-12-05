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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2408_16242.CentralQuotient
public import Papers.arxiv_2408_16242.DihedralCore

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber

/-!
# Harada's Number for All Dihedral Groups (Section 4.2, Proposition 4.2)

This module completes Section 4.2 of Toshiyuki Abe's preprint by combining the faithful-character
Gramian evaluation (`DihedralCore`) with Corollary 3.7 (`CentralQuotient.muPhi_one`) to establish
the recurrence $h(D_{8q}) = 4 h(D_{4q})$ for $q \ge 2$ and Proposition 4.2 (`\label{prop4-222}`)
for every positive integer $n$:
$$
  h(D_{2n}) = \begin{cases}
    n = |D_{2n}'| & \text{if } n \text{ is odd}, \\
    n^2 / 4 = |D_{2n}'|^2 & \text{if } n \text{ is even}.
  \end{cases}
$$

## Main declarations

* `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_four_mul_eq_four_mul`: the recurrence
  $h(D_{8q}) = 4 h(D_{4q})$ for $q \ge 2$.
* `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_of_even`: $h(D_{2n}) = (n/2)^2$ for
  every positive even integer $n$.
* `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup`: **Proposition 4.2 (`\label{prop4-222}`)**
  in full generality for every $n > 0$.
* `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_eq_card_commutator`: commutator-order form
  of Proposition 4.2.
* `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_dihedralGroup`: Harada–Chigira
  divisibility for all $D_{2n}$ ($n > 0$).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 4.2, Proposition 4.2 (`\label{prop4-222}`, lines 1360–1547):
    `haradaNumber_dihedralGroup_four_mul_eq_four_mul`, `haradaNumber_dihedralGroup_of_even`,
    `haradaNumber_dihedralGroup`, `haradaNumber_dihedralGroup_eq_card_commutator`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators

section DihedralAll

private theorem natCard_center_dihedralGroup_four_mul {q : ℕ} (hq : 2 ≤ q) :
    Nat.card (Subgroup.center (DihedralGroup (4 * q))) = 2 := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  have hmul : Nat.card (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) *
      Nat.card (Subgroup.center (DihedralGroup (4 * q))) =
      Nat.card (DihedralGroup (4 * q)) :=
    Subgroup.index_mul_card (Subgroup.center (DihedralGroup (4 * q)))
  have hqcard : Nat.card (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) =
      4 * q := by
    rw [Nat.card_congr (dihedralQuotCenterMulEquiv hq).toEquiv, Nat.card_eq_fintype_card,
      DihedralGroup.card]
    omega
  have hgcard : Nat.card (DihedralGroup (4 * q)) = 8 * q := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    omega
  rw [hqcard, hgcard] at hmul
  nlinarith

/-- **Recurrence for `n = 4 * q` (`q ≥ 2`, line 1529)**:
`h(DihedralGroup (4 * q)) = 4 * h(DihedralGroup (2 * q))`. -/
theorem haradaNumber_dihedralGroup_four_mul_eq_four_mul {q : ℕ} (hq : 2 ≤ q)
    [Finite (DihedralGroup (4 * q))] [Finite (DihedralGroup (2 * q))] :
    Group.haradaNumber (DihedralGroup (4 * q)) =
      4 * Group.haradaNumber (DihedralGroup (2 * q)) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  set Z := Subgroup.center (DihedralGroup (4 * q))
  have hZcard : Nat.card Z = 2 := natCard_center_dihedralGroup_four_mul hq
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
    omega
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  obtain ⟨φ, hφ⟩ := exists_ne (1 : Z →* ℂˣ)
  have hmu : muVal (DihedralGroup (4 * q)) =
      (2 : ℝ) ^ (2 * orbitIndexCard (le_refl Z) Z) * muVal (DihedralGroup (4 * q) ⧸ Z) *
        ∏ a ∈ Finset.Ico 1 2, muPhi (le_refl Z) (φ ^ a) :=
    muVal_eq_prime_pow_mul_prod_Ico (le_refl Z) Nat.prime_two hZcard φ hφ
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.prod_singleton, pow_one,
    orbitIndexCard_center_dihedralGroup_four_mul hq,
    muPhi_dihedralGroup_four_mul hq φ hφ,
    muVal_congr (dihedralQuotCenterMulEquiv hq),
    muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq] at hmu
  have hsq : (Group.haradaNumber (DihedralGroup (4 * q)) : ℝ) ^ 2 =
      (4 * (Group.haradaNumber (DihedralGroup (2 * q)) : ℝ)) ^ 2 := by
    rw [hmu]
    ring
  have hnn1 : (0 : ℝ) ≤ (Group.haradaNumber (DihedralGroup (4 * q)) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (DihedralGroup (4 * q))).le
  have hnn2 : (0 : ℝ) ≤ 4 * (Group.haradaNumber (DihedralGroup (2 * q)) : ℝ) :=
    mul_nonneg (by norm_num) (by exact_mod_cast (Group.haradaNumber_pos (DihedralGroup (2 * q))).le)
  have hreal : (Group.haradaNumber (DihedralGroup (4 * q)) : ℝ) =
      4 * (Group.haradaNumber (DihedralGroup (2 * q)) : ℝ) := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  exact_mod_cast hreal

/-- **Proposition 4.2 (`\label{prop4-222}`), even case**:
for every positive even integer `2 * m` (`m ≥ 1`),
`h(DihedralGroup (2 * m)) = m ^ 2`. -/
theorem haradaNumber_dihedralGroup_two_mul {m : ℕ} (hm : 0 < m)
    [Finite (DihedralGroup (2 * m))] :
    Group.haradaNumber (DihedralGroup (2 * m)) = (m : ℚ) ^ 2 := by
  have hmain : ∀ m : ℕ, 0 < m → ∀ [Finite (DihedralGroup (2 * m))],
      Group.haradaNumber (DihedralGroup (2 * m)) = (m : ℚ) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm _
      by_cases hm2 : m = 2
      · subst hm2
        rw [Group.haradaNumber_congr (MulEquiv.refl (DihedralGroup 4)),
          Group.haradaNumber_dihedralGroup_four]
        norm_num
      · rcases Nat.even_or_odd m with hev | hodd
        · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev
          have hk2 : 2 ≤ k := by omega
          have hkpos : 0 < k := by omega
          have : NeZero (4 * k) := ⟨by omega⟩
          have : NeZero (2 * k) := ⟨by omega⟩
          have hrec := haradaNumber_dihedralGroup_four_mul_eq_four_mul (q := k) hk2
          have hih := ih k (by omega) hkpos
          have hsub : Group.haradaNumber (DihedralGroup (2 * (2 * k))) =
              Group.haradaNumber (DihedralGroup (4 * k)) :=
            Group.haradaNumber_congr (by rw [← mul_assoc]; exact MulEquiv.refl _)
          rw [hsub, hrec, hih]
          push_cast
          ring
        · exact haradaNumber_dihedralGroup_two_mul_of_odd hodd
  exact hmain m hm

/-- **Proposition 4.2 (`\label{prop4-222}`), even case in `n`**:
for every positive even integer `n`, `h(DihedralGroup n) = (n : ℚ) ^ 2 / 4`. -/
theorem haradaNumber_dihedralGroup_of_even {n : ℕ} (hn : 0 < n) (heven : Even n)
    [Finite (DihedralGroup n)] :
    Group.haradaNumber (DihedralGroup n) = (n : ℚ) ^ 2 / 4 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 0 < m := by omega
  rw [haradaNumber_dihedralGroup_two_mul hm]
  push_cast
  ring

/-- **Proposition 4.2 (`\label{prop4-222}`, lines 1360–1370)**:
for every positive integer `n`,
`h(DihedralGroup n) = if Odd n then n else n ^ 2 / 4`. -/
theorem haradaNumber_dihedralGroup {n : ℕ} (hn : 0 < n) [Finite (DihedralGroup n)] :
    Group.haradaNumber (DihedralGroup n) =
      if Odd n then (n : ℚ) else (n : ℚ) ^ 2 / 4 := by
  split_ifs with hodd
  · exact haradaNumber_dihedralGroup_of_odd hodd
  · exact haradaNumber_dihedralGroup_of_even hn (Nat.not_odd_iff_even.mp hodd)

/-- **Proposition 4.2 (`\label{prop4-222}`), commutator-order form**:
for every positive integer `n`,
`h(DihedralGroup n) = if Odd n then |D_{2n}'| else |D_{2n}'| ^ 2`. -/
theorem haradaNumber_dihedralGroup_eq_card_commutator {n : ℕ} (hn : 0 < n)
    [Finite (DihedralGroup n)] :
    Group.haradaNumber (DihedralGroup n) =
      if Odd n then (Nat.card (commutator (DihedralGroup n)) : ℚ)
      else (Nat.card (commutator (DihedralGroup n)) : ℚ) ^ 2 := by
  split_ifs with hodd
  · exact haradaNumber_dihedralGroup_of_odd_eq_card_commutator hodd
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
    have hm : 0 < m := by omega
    rw [haradaNumber_dihedralGroup_two_mul hm, DihedralGroup.natCard_commutator_mul_two m]

/-- Harada–Chigira divisibility for all finite dihedral groups `DihedralGroup n` (`n > 0`). -/
theorem card_commutator_dvd_haradaNumber_dihedralGroup {n : ℕ} (hn : 0 < n)
    [Finite (DihedralGroup n)] :
    ∃ k : ℤ, Group.haradaNumber (DihedralGroup n) =
      (Nat.card (commutator (DihedralGroup n)) : ℚ) * k := by
  rw [haradaNumber_dihedralGroup_eq_card_commutator hn]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨(Nat.card (commutator (DihedralGroup n)) : ℤ), by push_cast; ring⟩

end DihedralAll

end Papers.arxiv_2408_16242
