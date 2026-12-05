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

public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber
public import Papers.arxiv_2408_16242.CyclicMaximalOdd
public import Papers.arxiv_2408_16242.Dihedral
public import Papers.arxiv_2408_16242.NilpotentClassTwo
public import Papers.arxiv_2408_16242.Quaternion
public import Papers.arxiv_2408_16242.Semidihedral

import Mathlib.GroupTheory.Nilpotent

/-!
# Non-Abelian $p$-Groups with a Cyclic Maximal Subgroup (Section 4.4, Remark after Prop. 4.6)

This module formalizes the remark following Proposition 4.6 in Section 4.4 of Toshiyuki Abe's
preprint (`main.tex`, lines 1809–1813): combining Suzuki's classification of non-abelian $p$-groups
containing a cyclic maximal subgroup (for $p = 2$ via `PaperLib.GroupTheory.PGroup.CyclicMaximal`
and for odd prime $p$ via `CyclicMaximalOdd`) with Propositions 4.2, 4.3, 4.5, and 4.6 proves both
Harada's conjecture II and the Harada–Chigira conjecture for every finite non-abelian $p$-group
admitting a cyclic maximal subgroup.

## Main declarations

* `Papers.«arxiv-2408.16242».nonabelian_two_group_cyclic_maximal_classification`: Suzuki's
  classification for non-abelian $2$-groups with a cyclic maximal subgroup (yielding $M(2^n)$,
  $D_{2^n}$, $Q_{2^n}$, or $\mathrm{SD}_{2^n}$).
* `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal`:
  the Harada–Chigira divisibility $|G'| \mid h(G)$ for every finite non-abelian $p$-group $G$
  containing a cyclic maximal subgroup.
* `Papers.«arxiv-2408.16242».haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal`: Harada's
  conjecture II ($h(G) \in \mathbb{Z}$) for every finite non-abelian $p$-group $G$ containing a
  cyclic maximal subgroup.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Section 4.4, Remark following Proposition 4.6 (lines 1809–1813):
    `nonabelian_two_group_cyclic_maximal_classification`,
    `card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal`,
    `haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

section CyclicMaximalRemark

private theorem natCard_commutator_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (commutator G) = Nat.card (commutator H) := by
  have hmap : Subgroup.map e.toMonoidHom (commutator G) = commutator H := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [← hmap]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv

private theorem isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) [hH : IsMulCommutative H] : IsMulCommutative G :=
  ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, hH.is_comm.comm])⟩⟩

private theorem card_commutator_dvd_haradaNumber_congr {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (e : G ≃* H)
    (hH : ∃ k : ℤ, Group.haradaNumber H = (Nat.card (commutator H) : ℚ) * k) :
    ∃ k : ℤ, Group.haradaNumber G = (Nat.card (commutator G) : ℚ) * k := by
  obtain ⟨k, hk⟩ := hH
  exact ⟨k, by rw [Group.haradaNumber_congr e, natCard_commutator_congr e, hk]⟩

/-- **Suzuki's classification for non-abelian $2$-groups with a cyclic maximal subgroup**
(Section 4.4, Remark after Proposition 4.6, lines 1810–1811):
every finite non-abelian $2$-group $G$ containing a cyclic maximal subgroup $A$ has order $2^n$
and is isomorphic to `ModularMaximalCyclicGroup 2 (n - 3)` ($n \ge 4$),
`DihedralGroup (2 ^ (n - 1))` ($n \ge 3$), `QuaternionGroup (2 ^ (n - 2))` ($n \ge 3$), or
`SemidihedralGroup (n - 4)` ($n \ge 4$). -/
theorem nonabelian_two_group_cyclic_maximal_classification
    {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA_cyc : IsCyclic A) (hA_max : IsCoatom A) :
    ∃ n : ℕ, Nat.card G = 2 ^ n ∧
      ((4 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3))) ∨
       (3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
       (3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
       (4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4)))) := by
  have _ : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨n, hcard⟩ := (IsPGroup.iff_card (p := 2) (G := G)).mp hG
  have hA_idx : A.index = 2 := (hG.isCoatom_iff_index_eq_prime).mp hA_max
  have hnot_cyc : ¬ IsCyclic G := fun hcyc ↦ hnc inferInstance
  refine ⟨n, hcard, ?_⟩
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
      hcard hnot_cyc hA_idx with hprod | hmod | hdih | hquat | hsd
  · obtain ⟨e⟩ := hprod
    exact False.elim (hnc (isMulCommutative_of_mulEquiv e))
  · exact Or.inl hmod
  · exact Or.inr (Or.inl hdih)
  · exact Or.inr (Or.inr (Or.inl hquat))
  · exact Or.inr (Or.inr (Or.inr hsd))

/-- **Section 4.4, Remark after Proposition 4.6 (lines 1809–1813)**:
the Harada–Chigira conjecture (`|G'| ∣ h(G)`) holds for every finite non-abelian $p$-group $G$
containing a cyclic maximal subgroup. -/
theorem card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA_cyc : IsCyclic A) (hA_max : IsCoatom A) :
    ∃ k : ℤ, Group.haradaNumber G = (Nat.card (commutator G) : ℚ) * k := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨n, _, hclass⟩ :=
      nonabelian_two_group_cyclic_maximal_classification hG hnc hA_cyc hA_max
    rcases hclass with ⟨_, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
    · exact card_commutator_dvd_haradaNumber_congr e
        (card_commutator_dvd_haradaNumber_modularMaximalCyclicGroup Nat.prime_two (n - 3))
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ (by decide)⟩
      exact card_commutator_dvd_haradaNumber_congr e
        (card_commutator_dvd_haradaNumber_dihedralGroup (pow_pos (by decide) _))
    · have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero _ (by decide)⟩
      have h2le : 2 ≤ 2 ^ (n - 2) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      exact card_commutator_dvd_haradaNumber_congr e
        (card_commutator_dvd_haradaNumber_quaternionGroup h2le)
    · exact card_commutator_dvd_haradaNumber_congr e
        (card_commutator_dvd_haradaNumber_semidihedralGroup (n - 4))
  · have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨k, ⟨e⟩⟩ :=
      exists_mulEquiv_modularMaximalCyclicGroup_of_odd_prime_isCoatom hp hp2 hG hnc hA_cyc hA_max
    exact card_commutator_dvd_haradaNumber_congr e
      (card_commutator_dvd_haradaNumber_modularMaximalCyclicGroup hp k)

/-- **Section 4.4, Remark after Proposition 4.6 (lines 1809–1813)**:
Harada's conjecture II (`h(G) ∈ ℤ`) holds for every finite non-abelian $p$-group $G$
containing a cyclic maximal subgroup. -/
theorem haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hnc : ¬ IsMulCommutative G)
    {A : Subgroup G} (hA_cyc : IsCyclic A) (hA_max : IsCoatom A) :
    ∃ m : ℤ, Group.haradaNumber G = m := by
  obtain ⟨k, hk⟩ :=
    card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal hp hG hnc hA_cyc hA_max
  exact ⟨(Nat.card (commutator G) : ℤ) * k, by rw [hk]; push_cast; ring⟩

/-- Concrete non-vacuity witness for
`card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal` and
`haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal` exhibiting both a non-abelian $2$-group
(`DihedralGroup 4`) and a non-abelian odd-prime $p$-group (`ModularMaximalCyclicGroup 3 0`). -/
theorem cyclic_maximal_harada_witness :
    (Nat.Prime 2 ∧ IsPGroup 2 (DihedralGroup 4) ∧ ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∃ A : Subgroup (DihedralGroup 4), IsCyclic A ∧ IsCoatom A) ∧
      (∃ k : ℤ, Group.haradaNumber (DihedralGroup 4) =
        (Nat.card (commutator (DihedralGroup 4)) : ℚ) * k) ∧
      (∃ m : ℤ, Group.haradaNumber (DihedralGroup 4) = m)) ∧
    (Nat.Prime 3 ∧ IsPGroup 3 (ModularMaximalCyclicGroup 3 0) ∧
      ¬ IsMulCommutative (ModularMaximalCyclicGroup 3 0) ∧
      (∃ A : Subgroup (ModularMaximalCyclicGroup 3 0), IsCyclic A ∧ IsCoatom A) ∧
      (∃ k : ℤ, Group.haradaNumber (ModularMaximalCyclicGroup 3 0) =
        (Nat.card (commutator (ModularMaximalCyclicGroup 3 0)) : ℚ) * k) ∧
      (∃ m : ℤ, Group.haradaNumber (ModularMaximalCyclicGroup 3 0) = m)) := by
  obtain ⟨_, hcardD, _, A_D, hA_D_cyc, hA_D_idx⟩ := IsPGroup.witness_dihedral_four
  have hG_D : IsPGroup 2 (DihedralGroup 4) :=
    (IsPGroup.iff_card (p := 2) (G := DihedralGroup 4)).mpr ⟨3, hcardD⟩
  have hnc_D : ¬ IsMulCommutative (DihedralGroup 4) := by
    intro hcomm
    exact absurd (mul_comm' (DihedralGroup.r 1 : DihedralGroup 4) (DihedralGroup.sr 0)) (by decide)
  have _ : Group.IsNilpotent (DihedralGroup 4) := hG_D.isNilpotent
  have hA_D_max : IsCoatom A_D := (hG_D.isCoatom_iff_index_eq_prime).mpr hA_D_idx
  have hp3 : Nat.Prime 3 := by decide
  have hG_M : IsPGroup 3 (ModularMaximalCyclicGroup 3 0) :=
    ModularMaximalCyclicGroup.isPGroup 3 0
  have hnc_M : ¬ IsMulCommutative (ModularMaximalCyclicGroup 3 0) :=
    ModularMaximalCyclicGroup.not_isMulCommutative hp3 0
  let A_M : Subgroup (ModularMaximalCyclicGroup 3 0) :=
    SplitMetacyclicGroup.baseSubgroup (3 ^ (0 + 2)) 3
      (ModularMaximalCyclicGroup.scaleUnit 3 0) (ModularMaximalCyclicGroup.scaleUnit_pow 3 0)
  have hA_M_cyc : IsCyclic A_M := SplitMetacyclicGroup.isCyclic_baseSubgroup _ _ _ _
  have _ : Group.IsNilpotent (ModularMaximalCyclicGroup 3 0) := hG_M.isNilpotent
  have hA_M_max : IsCoatom A_M :=
    (hG_M.isCoatom_iff_index_eq_prime).mpr (SplitMetacyclicGroup.index_baseSubgroup _ _ _ _)
  exact ⟨⟨Nat.prime_two, hG_D, hnc_D, ⟨A_D, hA_D_cyc, hA_D_max⟩,
      card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal
        Nat.prime_two hG_D hnc_D hA_D_cyc hA_D_max,
      haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal
        Nat.prime_two hG_D hnc_D hA_D_cyc hA_D_max⟩,
    ⟨hp3, hG_M, hnc_M, ⟨A_M, hA_M_cyc, hA_M_max⟩,
      card_commutator_dvd_haradaNumber_of_nonabelian_pgroup_cyclic_maximal
        hp3 hG_M hnc_M hA_M_cyc hA_M_max,
      haradaNumber_isInt_of_nonabelian_pgroup_cyclic_maximal
        hp3 hG_M hnc_M hA_M_cyc hA_M_max⟩⟩

end CyclicMaximalRemark

end Papers.arxiv_2408_16242
