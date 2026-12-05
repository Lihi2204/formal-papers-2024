module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import Papers.arxiv_2401_09645.Defs

import Papers.arxiv_2401_09645.Dihedral
import Papers.arxiv_2401_09645.Modular
import Papers.arxiv_2401_09645.ModularGenerators
import Papers.arxiv_2401_09645.Quaternion
import Papers.arxiv_2401_09645.Semidihedral
import Papers.arxiv_2401_09645.TwoGroupGenerators

/-!
# Conjugacy Diameters of Non-Abelian Finite $p$-Groups with Cyclic Maximal Subgroups

This module combines Gorenstein's classification of finite non-abelian $p$-groups admitting a
cyclic maximal subgroup (`nonempty_mulEquiv_of_card_cyclic_pred`) with the exact conjugacy
diameters of finite dihedral groups (`Dihedral.conjugacyDiameter_eq`), semidihedral $2$-groups
(`Semidihedral.conjugacyDiameter_ofOrderTwoPow`), generalized quaternion groups
(`Quaternion.conjugacyDiameter_ofOrderTwoPow`), and modular $p$-groups
(`Modular.conjugacyDiameter_eq`), completing the determination of $\Delta(P)$ for every finite
non-abelian $p$-group $P$ with a cyclic maximal subgroup (`arXiv:2401.09645v1`, Section 1.2 and
Section 6) inside `namespace Papers.«arxiv-2401.09645»`.

## Main declarations

- `Papers.«arxiv-2401.09645».conjugacyDiameter_of_two_three_of_card_cyclic`: every non-abelian
  group of order $8$ containing a cyclic subgroup of order $4$ is isomorphic to $D_8$ or $Q_3$ and
  has conjugacy diameter $2$.
- `Papers.«arxiv-2401.09645».conjugacyDiameter_of_odd_of_card_cyclic_pred`: every non-abelian group
  of odd prime-power order $p^n$ containing a cyclic subgroup of order $p^{n - 1}$ satisfies
  $3 \le n$, is isomorphic to $M_n(p)$, and has conjugacy diameter $\frac{p^{n - 2} + p - 2}{2}$.
- `Papers.«arxiv-2401.09645».conjugacyDiameter_of_card_cyclic_pred`: complete classification and
  conjugacy-diameter determination for every finite non-abelian $p$-group $P$ of order $p^n$
  containing a cyclic subgroup $H$ of order $p^{n - 1}$ across all primes $p$ and exponents $n$.
- `Papers.«arxiv-2401.09645».witness_conjugacyDiameter_dihedral_eight`,
  `Papers.«arxiv-2401.09645».witness_conjugacyDiameter_semidihedral_sixteen`,
  `Papers.«arxiv-2401.09645».witness_conjugacyDiameter_modular_twenty_seven`: concrete
  intended-domain witnesses inhabiting all hypotheses of `conjugacyDiameter_of_card_cyclic_pred` at
  $(p, n) = (2, 3)$, $(2, 4)$, and $(3, 3)$.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.2 (classification and concluding synthesis combining `\label{FawazResult}` and
  `\label{MainResult1}`–`\label{Result3}`, lines 234–335) and Section 6 (line 2204) —
  `conjugacyDiameter_of_two_three_of_card_cyclic`,
  `conjugacyDiameter_of_odd_of_card_cyclic_pred`,
  `conjugacyDiameter_of_card_cyclic_pred`.
-/

public section

namespace Papers.arxiv_2401_09645

open IsPGroup

/-- Every non-abelian group $P$ of order $2^3 = 8$ possessing a cyclic subgroup $H$ of order $4$
is isomorphic to `DihedralGroup 4` ($D_8$) or `QuaternionGroupOfOrderTwoPow 3` ($Q_3$), and in
either case has conjugacy diameter $\Delta(P) = 2$. -/
theorem conjugacyDiameter_of_two_three_of_card_cyclic {P : Type*} [Group P]
    (hcard : Nat.card P = 2 ^ 3) (hnc : ¬ IsMulCommutative P)
    {H : Subgroup P} [IsCyclic H] (hcardH : Nat.card H = 2 ^ 2) :
    (Nonempty (P ≃* DihedralGroup 4) ∨ Nonempty (P ≃* QuaternionGroupOfOrderTwoPow 3)) ∧
      Group.conjugacyDiameter P = 2 := by
  have hor :=
    (nonempty_mulEquiv_of_card_cyclic_pred Nat.prime_two hcard hnc (n := 3) hcardH).1 ⟨rfl, rfl⟩
  refine ⟨hor, ?_⟩
  rcases hor with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (Group.conjugacyDiameter_congr e).trans Dihedral.conjugacyDiameter_four
  · exact (Group.conjugacyDiameter_congr e).trans
      Quaternion.conjugacyDiameter_ofOrderTwoPow_three

/-- Every non-abelian group $P$ of odd prime-power order $p^n$ possessing a cyclic subgroup $H$ of
order $p^{n - 1}$ satisfies $3 \le n$, is isomorphic to `ModularGroupOfOrderPrimePow p n`
($M_n(p)$), and has conjugacy diameter $\Delta(P) = \frac{p^{n - 2} + p - 2}{2}$. -/
theorem conjugacyDiameter_of_odd_of_card_cyclic_pred {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hcard : Nat.card P = p ^ n) (hnc : ¬ IsMulCommutative P)
    {H : Subgroup P} [IsCyclic H] (hcardH : Nat.card H = p ^ (n - 1)) :
    3 ≤ n ∧ Nonempty (P ≃* ModularGroupOfOrderPrimePow p n) ∧
      Group.conjugacyDiameter P = (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat) := by
  have hn3 := three_le_of_card_pow_not_isMulCommutative hp hcard hnc
  obtain ⟨e⟩ := (nonempty_mulEquiv_of_card_cyclic_pred hp hcard hnc hcardH).2.2 hp_odd
  exact ⟨hn3, ⟨e⟩, (Group.conjugacyDiameter_congr e).trans
    (Modular.conjugacyDiameter_odd_eq hp hp_odd hn3)⟩

/-- **Complete conjugacy-diameter classification for non-abelian finite $p$-groups with cyclic
maximal subgroups**: let $P$ be a non-abelian group of order $p^n$ ($p$ prime) containing a cyclic
subgroup $H$ of order $p^{n - 1}$. Then $3 \le n$, and:
- if $p = 2$ and $n = 3$, then $P \cong D_8$ or $P \cong Q_3$, and $\Delta(P) = 2$;
- if $p = 2$ and $3 < n$, then either
  - $P \cong M_n(2)$ and $\Delta(P) = 2^{n - 3} + 1$,
  - $P \cong D_{2^n}$ and $\Delta(P) = 3$,
  - $P \cong Q_n$ and $\Delta(P) = 3$, or
  - $P \cong SD_n$ and $\Delta(P) = 2$ (for $n = 4$) or $3$ (for $n \ge 5$);
- if $p$ is odd, then $P \cong M_n(p)$ and $\Delta(P) = \frac{p^{n - 2} + p - 2}{2}$. -/
theorem conjugacyDiameter_of_card_cyclic_pred {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card P = p ^ n) (hnc : ¬ IsMulCommutative P)
    {H : Subgroup P} [IsCyclic H] (hcardH : Nat.card H = p ^ (n - 1)) :
    3 ≤ n ∧
      (p = 2 ∧ n = 3 →
        (Nonempty (P ≃* DihedralGroup 4) ∨ Nonempty (P ≃* QuaternionGroupOfOrderTwoPow 3)) ∧
          Group.conjugacyDiameter P = 2) ∧
      (p = 2 ∧ 3 < n →
        (Nonempty (P ≃* ModularGroupOfOrderPrimePow 2 n) ∧
            Group.conjugacyDiameter P = ((2 ^ (n - 3) + 1 : ℕ) : ENat)) ∨
          (Nonempty (P ≃* DihedralGroup (2 ^ (n - 1))) ∧ Group.conjugacyDiameter P = 3) ∨
          (Nonempty (P ≃* QuaternionGroupOfOrderTwoPow n) ∧ Group.conjugacyDiameter P = 3) ∨
          (Nonempty (P ≃* SemidihedralGroupOfOrderTwoPow n) ∧
            Group.conjugacyDiameter P = if n = 4 then 2 else 3)) ∧
      (Odd p →
        Nonempty (P ≃* ModularGroupOfOrderPrimePow p n) ∧
          Group.conjugacyDiameter P = (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat)) := by
  have hn3 := three_le_of_card_pow_not_isMulCommutative hp hcard hnc
  obtain ⟨h23, h2gt, hodd⟩ := nonempty_mulEquiv_of_card_cyclic_pred hp hcard hnc hcardH
  refine ⟨hn3, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact conjugacyDiameter_of_two_three_of_card_cyclic hcard hnc hcardH
  · rintro ⟨rfl, hngt⟩
    have hn4 : 4 ≤ n := by omega
    rcases h2gt ⟨rfl, hngt⟩ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Or.inl ⟨⟨e⟩, (Group.conjugacyDiameter_congr e).trans
        (Modular.conjugacyDiameter_two_eq hn4)⟩
    · have h6 : 6 ≤ 2 ^ (n - 1) :=
        (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have heven : Even (2 ^ (n - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      exact Or.inr (Or.inl ⟨⟨e⟩, (Group.conjugacyDiameter_congr e).trans
        (Dihedral.conjugacyDiameter_eq_three_of_even h6 heven)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e⟩, (Group.conjugacyDiameter_congr e).trans
        (Quaternion.conjugacyDiameter_ofOrderTwoPow_of_four_le hn4)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨e⟩,
        Semidihedral.conjugacyDiameter_of_mulEquiv hn4 e⟩))
  · intro hp_odd
    exact (conjugacyDiameter_of_odd_of_card_cyclic_pred hp hp_odd hcard hnc hcardH).2

/-- Concrete intended-domain witness inhabiting all hypotheses of
`conjugacyDiameter_of_card_cyclic_pred` on `DihedralGroup 4` ($D_8$, $p = 2$, $n = 3$). -/
theorem witness_conjugacyDiameter_dihedral_eight :
    Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ ¬ IsMulCommutative (DihedralGroup 4) ∧
      ∃ H : Subgroup (DihedralGroup 4), IsCyclic H ∧ Nat.card H = 2 ^ 2 ∧
        Group.conjugacyDiameter (DihedralGroup 4) = 2 := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]; decide
  have hnc : ¬ IsMulCommutative (DihedralGroup 4) := fun h ↦
    absurd (h.is_comm.comm (DihedralGroup.sr 0 : DihedralGroup 4) (DihedralGroup.r 1)) (by decide)
  let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)
  have hcyc : IsCyclic H := Subgroup.isCyclic_zpowers _
  have hcardH : Nat.card H = 2 ^ 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]; decide
  exact ⟨hcard, hnc, H, hcyc, hcardH,
    (conjugacyDiameter_of_two_three_of_card_cyclic hcard hnc hcardH).2⟩

/-- Concrete intended-domain witness inhabiting all hypotheses of
`conjugacyDiameter_of_card_cyclic_pred` on `SemidihedralGroupOfOrderTwoPow 4` ($SD_4$, $p = 2$,
$n = 4$, order $16$). -/
theorem witness_conjugacyDiameter_semidihedral_sixteen :
    Nat.card (SemidihedralGroupOfOrderTwoPow 4) = 2 ^ 4 ∧
      ¬ IsMulCommutative (SemidihedralGroupOfOrderTwoPow 4) ∧
      ∃ H : Subgroup (SemidihedralGroupOfOrderTwoPow 4), IsCyclic H ∧ Nat.card H = 2 ^ 3 ∧
        Group.conjugacyDiameter (SemidihedralGroupOfOrderTwoPow 4) = 2 := by
  have hcard : Nat.card (SemidihedralGroupOfOrderTwoPow 4) = 2 ^ 4 :=
    natCard_semidihedralGroupOfOrderTwoPow le_rfl
  have hnc : ¬ IsMulCommutative (SemidihedralGroupOfOrderTwoPow 4) :=
    not_isMulCommutative_semidihedralGroupOfOrderTwoPow 4
  have hab := isSemidihedralStdGenPair_canonical (n := 4) le_rfl
  let a : SemidihedralGroupOfOrderTwoPow 4 := SplitMetacyclicGroup.a _ _ _ _
  let H : Subgroup (SemidihedralGroupOfOrderTwoPow 4) := Subgroup.zpowers a
  have hcyc : IsCyclic H := Subgroup.isCyclic_zpowers a
  have hcardH : Nat.card H = 2 ^ (4 - 1) := by rw [Nat.card_zpowers, hab.orderOf_a]
  exact ⟨hcard, hnc, H, hcyc, hcardH, Semidihedral.conjugacyDiameter_ofOrderTwoPow_four⟩

/-- Concrete intended-domain witness inhabiting all hypotheses of
`conjugacyDiameter_of_card_cyclic_pred` on `ModularGroupOfOrderPrimePow 3 3` ($M_3(3)$,
order $27$). -/
theorem witness_conjugacyDiameter_modular_twenty_seven :
    Nat.card (ModularGroupOfOrderPrimePow 3 3) = 3 ^ 3 ∧
      ¬ IsMulCommutative (ModularGroupOfOrderPrimePow 3 3) ∧
      ∃ H : Subgroup (ModularGroupOfOrderPrimePow 3 3), IsCyclic H ∧ Nat.card H = 3 ^ 2 ∧
        Group.conjugacyDiameter (ModularGroupOfOrderPrimePow 3 3) = 2 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hcard : Nat.card (ModularGroupOfOrderPrimePow 3 3) = 3 ^ 3 :=
    natCard_modularGroupOfOrderPrimePow le_rfl
  have hnc : ¬ IsMulCommutative (ModularGroupOfOrderPrimePow 3 3) :=
    not_isMulCommutative_modularGroupOfOrderPrimePow hp 3
  have hab := isModularStdGenPair_canonical hp le_rfl
  let a : ModularGroupOfOrderPrimePow 3 3 := SplitMetacyclicGroup.a _ _ _ _
  let H : Subgroup (ModularGroupOfOrderPrimePow 3 3) := Subgroup.zpowers a
  have hcyc : IsCyclic H := Subgroup.isCyclic_zpowers a
  have hcardH : Nat.card H = 3 ^ (3 - 1) := by rw [Nat.card_zpowers, hab.orderOf_a]
  have hdiam := (conjugacyDiameter_of_odd_of_card_cyclic_pred hp (by decide) hcard hnc hcardH).2.2
  rw [show ((3 ^ (3 - 2) + 3 - 2) / 2 : ℕ) = 2 by decide] at hdiam
  exact ⟨hcard, hnc, H, hcyc, hcardH, hdiam⟩

end Papers.arxiv_2401_09645

end
