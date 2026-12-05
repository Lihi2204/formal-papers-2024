module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "Counting up-up-or-down-down
   permutations", arXiv:2411.16113, https://arxiv.org/abs/2411.16113. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16113.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Knuth's Recurrence, Small Values, and Derived Identities for `p n k`

This module formalizes the recurrence for the centered up-up-or-down-down permutation counts
`p n k`, the table of small values, and the three derived identities used to pass to Seidel
arrays, from Ira M. Gessel, "Counting up-up-or-down-down permutations" (`arXiv:2411.16113`),
using standard Lean axioms:

- Knuth's recurrence `p (n + 1) k = ∑ j ∈ Icc (-n) n, (j - k).natAbs * p n j`
  (`p_succ_eq_sum`, `p_succ_eq_sum_int`) and uniqueness (`p_unique_of_recurrence`).
- Reflection symmetry `p n (-k) = p n k` (`p_neg`, `p_neg_all`).
- Table of small values for `n = 2, 3, 4` and total counts `uuddCount 5 = 14`,
  `uuddCount 7 = 204`, `uuddCount 9 = 5104`.
- Second-difference identity (`p_second_diff`, `p_second_diff_nat`).
- Boundary recurrence (`p_succ_boundary_rel`, `p_boundary_rel`, `p_boundary_rel_int`).

## Main declarations

* `p_succ_eq_sum`, `p_succ_eq_sum_int`, `p_unique_of_recurrence`: Knuth's recurrence and
  uniqueness.
* `p_neg`, `p_neg_all`: reflection symmetry `p n (-k) = p n k`.
* `p_two_*`, `p_three_*`, `p_four_*`, `uuddCount_five`, `uuddCount_seven`, `uuddCount_nine`:
  small values of `p n k` and `uuddCount (2 * n + 1)`.
* `p_second_diff`, `p_second_diff_nat`: second-difference identity.
* `p_succ_boundary_rel`, `p_boundary_rel`, `p_boundary_rel_int`: boundary recurrence.

## Source correspondence

* `up-up-or-down-down.tex`:
  * Section 1 (`L65-L85`): `\eqref{e-1}` (`p_succ_eq_sum`, `p_succ_eq_sum_int`) and small table
    (`p_two_*`, `p_three_*`, `p_four_*`, `uuddCount_five`, `uuddCount_seven`, `uuddCount_nine`).
  * Section 2 (`L92-L109`): Lemma `\ref{l-red}` (`p_succ_eq_sum`).
  * Section 2 (`L114-L120`): Lemma `\ref{l-0}` (`p_neg`, `p_neg_all`).
  * Section 2 (`L122-L143`): Lemma `\ref{l-1}` (`p_second_diff`, `p_second_diff_nat`).
  * Section 2 (`L145-L167`): Lemma `\ref{l-2}` (`p_succ_boundary_rel`, `p_boundary_rel`,
    `p_boundary_rel_int`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_16113

/-! ### Knuth's recurrence -/

section Recurrence

private def shrink (m k x : ℤ) : ℤ :=
  if x < min m k then x + 1 else if x < max m k then x else x - 1

private def expand (m k y : ℤ) : ℤ :=
  if y ≤ min m k then y - 1 else if y < max m k then y else y + 1

private lemma shrink_mem_Icc {n : ℕ} {m k x : ℤ} (hmk : m ≠ k)
    (hm : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1) (hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1)
    (hx : -(n + 1 : ℤ) ≤ x ∧ x ≤ n + 1) (hxm : x ≠ m) (hxk : x ≠ k) :
    -(n : ℤ) ≤ shrink m k x ∧ shrink m k x ≤ n := by
  dsimp only [shrink]
  split_ifs <;> omega

private lemma shrink_strictMonoOn {m k x₁ x₂ : ℤ} (hmk : m ≠ k)
    (hx₁m : x₁ ≠ m) (hx₁k : x₁ ≠ k) (hx₂m : x₂ ≠ m) (hx₂k : x₂ ≠ k) (hlt : x₁ < x₂) :
    shrink m k x₁ < shrink m k x₂ := by
  dsimp only [shrink]; split_ifs <;> omega

private lemma shrink_lt_shrink_iff {m k x₁ x₂ : ℤ} (hmk : m ≠ k)
    (hx₁m : x₁ ≠ m) (hx₁k : x₁ ≠ k) (hx₂m : x₂ ≠ m) (hx₂k : x₂ ≠ k) :
    shrink m k x₁ < shrink m k x₂ ↔ x₁ < x₂ :=
  ⟨fun h ↦ by
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (shrink_strictMonoOn hmk hx₂m hx₂k hx₁m hx₁k hgt) (lt_asymm h),
   shrink_strictMonoOn hmk hx₁m hx₁k hx₂m hx₂k⟩

private lemma shrink_injOn {m k x₁ x₂ : ℤ} (hmk : m ≠ k)
    (hx₁m : x₁ ≠ m) (hx₁k : x₁ ≠ k) (hx₂m : x₂ ≠ m) (hx₂k : x₂ ≠ k)
    (heq : shrink m k x₁ = shrink m k x₂) : x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (shrink_strictMonoOn hmk hx₁m hx₁k hx₂m hx₂k hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (shrink_strictMonoOn hmk hx₂m hx₂k hx₁m hx₁k hgt))

private lemma expand_mem_Icc {n : ℕ} {m k y : ℤ} (hy : -(n : ℤ) ≤ y ∧ y ≤ n) :
    -(n + 1 : ℤ) ≤ expand m k y ∧ expand m k y ≤ n + 1 := by
  dsimp only [expand]; split_ifs <;> omega

private lemma expand_ne {m k y : ℤ} : expand m k y ≠ m ∧ expand m k y ≠ k := by
  dsimp only [expand]; split_ifs <;> omega

private lemma expand_strictMono (m k : ℤ) : StrictMono (expand m k) := by
  intro y₁ y₂ hlt; dsimp only [expand]; split_ifs <;> omega

private lemma shrink_expand {m k y : ℤ} : shrink m k (expand m k y) = y := by
  dsimp only [shrink, expand]; split_ifs <;> omega

private lemma coe_equiv_ne {N : ℕ} {s : Finset ℤ} (a : Fin N ≃ s) {i j : Fin N}
    (hij : i.val ≠ j.val) : (a i : ℤ) ≠ (a j : ℤ) :=
  fun h ↦ hij (congrArg Fin.val (a.injective (Subtype.ext h)))

private noncomputable def shrinkEquiv (n : ℕ)
    (a : Fin (2 * (n + 1) + 1) ≃ Finset.Icc (-(n + 1 : ℤ)) (n + 1)) :
    Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n :=
  let iMid : Fin (2 * (n + 1) + 1) := ⟨2 * n + 1, by omega⟩
  let iLast : Fin (2 * (n + 1) + 1) := Fin.last (2 * (n + 1))
  let m : ℤ := (a iMid : ℤ)
  let k : ℤ := (a iLast : ℤ)
  have hmk : m ≠ k := coe_equiv_ne a (by dsimp [iMid, iLast]; omega)
  have hm := Finset.mem_Icc.mp (a iMid).2
  have hk := Finset.mem_Icc.mp (a iLast).2
  have hne : ∀ i : Fin (2 * n + 1),
      (a ⟨i.val, by omega⟩ : ℤ) ≠ m ∧ (a ⟨i.val, by omega⟩ : ℤ) ≠ k := fun i ↦
    ⟨coe_equiv_ne a (by dsimp [iMid]; omega), coe_equiv_ne a (by dsimp [iLast]; omega)⟩
  let f : Fin (2 * n + 1) → Finset.Icc (-(n : ℤ)) n := fun i ↦
    ⟨shrink m k (a ⟨i.val, by omega⟩ : ℤ),
      Finset.mem_Icc.mpr (shrink_mem_Icc hmk hm hk
        (Finset.mem_Icc.mp (a ⟨i.val, by omega⟩).2) (hne i).1 (hne i).2)⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hval : shrink m k (a ⟨i₁.val, by omega⟩ : ℤ) =
        shrink m k (a ⟨i₂.val, by omega⟩ : ℤ) := congrArg Subtype.val heq
    have hax := shrink_injOn hmk (hne i₁).1 (hne i₁).2 (hne i₂).1 (hne i₂).2 hval
    have hfin := congrArg Fin.val (a.injective (Subtype.ext hax))
    exact Fin.ext hfin
  Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_coe, card_centeredIcc]⟩)

private lemma shrinkEquiv_apply (n : ℕ)
    (a : Fin (2 * (n + 1) + 1) ≃ Finset.Icc (-(n + 1 : ℤ)) (n + 1))
    (i : Fin (2 * n + 1)) :
    (shrinkEquiv n a i : ℤ) =
      shrink (a ⟨2 * n + 1, by omega⟩ : ℤ) (a (Fin.last (2 * (n + 1))) : ℤ)
        (a ⟨i.val, by omega⟩ : ℤ) := by
  simp [shrinkEquiv, Equiv.ofBijective_apply]

private noncomputable def expandEquiv (n : ℕ) (m k : ℤ) (hmk : m ≠ k)
    (hm : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1) (hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1)
    (b : Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) :
    Fin (2 * (n + 1) + 1) ≃ Finset.Icc (-(n + 1 : ℤ)) (n + 1) :=
  let g : Fin (2 * (n + 1) + 1) → Finset.Icc (-(n + 1 : ℤ)) (n + 1) := fun i ↦
    if hi : i.val < 2 * n + 1 then
      ⟨expand m k (b ⟨i.val, hi⟩ : ℤ),
        Finset.mem_Icc.mpr (expand_mem_Icc (Finset.mem_Icc.mp (b ⟨i.val, hi⟩).2))⟩
    else if i.val = 2 * n + 1 then
      ⟨m, Finset.mem_Icc.mpr hm⟩
    else
      ⟨k, Finset.mem_Icc.mpr hk⟩
  have hginj : Function.Injective g := by
    intro i₁ i₂ heq
    have hval : (g i₁ : ℤ) = (g i₂ : ℤ) := congrArg Subtype.val heq
    dsimp only [g] at hval
    split_ifs at hval with h₁ h₁' h₂ h₂' h₂ h₂'
    · have hy := (expand_strictMono m k).injective hval
      have hfin := congrArg Fin.val (b.injective (Subtype.ext hy))
      exact Fin.ext hfin
    · exact absurd hval expand_ne.1
    · exact absurd hval expand_ne.2
    · exact absurd hval.symm expand_ne.1
    · exact Fin.ext (by omega)
    · exact absurd hval hmk
    · exact absurd hval.symm expand_ne.2
    · exact absurd hval.symm hmk
    · exact Fin.ext (by omega)
  Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [Fintype.card_fin, Fintype.card_coe, Int.card_Icc]; omega⟩)

private lemma expandEquiv_apply_lt {n : ℕ} {m k : ℤ} {hmk : m ≠ k}
    {hm : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1} {hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1}
    (b : Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n)
    {i : Fin (2 * (n + 1) + 1)} (hi : i.val < 2 * n + 1) :
    (expandEquiv n m k hmk hm hk b i : ℤ) = expand m k (b ⟨i.val, hi⟩ : ℤ) := by
  simp only [expandEquiv, Equiv.ofBijective_apply]
  split_ifs; rfl

private lemma expandEquiv_apply_mid {n : ℕ} {m k : ℤ} {hmk : m ≠ k}
    {hm : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1} {hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1}
    (b : Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) :
    (expandEquiv n m k hmk hm hk b ⟨2 * n + 1, by omega⟩ : ℤ) = m := by
  simp only [expandEquiv, Equiv.ofBijective_apply]
  split_ifs <;> first | rfl | omega

private lemma expandEquiv_apply_last {n : ℕ} {m k : ℤ} {hmk : m ≠ k}
    {hm : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1} {hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1}
    (b : Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) :
    (expandEquiv n m k hmk hm hk b (Fin.last (2 * (n + 1))) : ℤ) = k := by
  simp only [expandEquiv, Equiv.ofBijective_apply, Fin.val_last]
  split_ifs <;> first | rfl | omega

private def allowedM (j k : ℤ) : Finset ℤ :=
  if j < k then Finset.Ico j k else Finset.Ioc k j

private lemma card_allowedM (j k : ℤ) : (allowedM j k).card = (j - k).natAbs := by
  dsimp only [allowedM]
  split_ifs <;> first | (rw [Int.card_Ico]; omega) | (rw [Int.card_Ioc]; omega)

private lemma mem_allowedM_iff {j k m : ℤ} :
    m ∈ allowedM j k ↔ (j < k ∧ j ≤ m ∧ m < k) ∨ (k < j ∧ k < m ∧ m ≤ j) := by
  dsimp only [allowedM]
  split_ifs <;> simp only [Finset.mem_Ico, Finset.mem_Ioc] <;> omega

/-- Knuth's recurrence for the centered up-up-or-down-down counts `p n k`. -/
theorem p_succ_eq_sum (n : ℕ) {k : ℤ} (hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1) :
    p (n + 1) k = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j - k).natAbs * p n j := by
  classical
  rw [p_def]
  let S : Finset (ℤ × (Fin (2 * n + 1) ≃ Finset.Icc (-(n : ℤ)) n) × ℤ) :=
    (Finset.Icc (-(n : ℤ)) n).biUnion fun j ↦
      ({j} : Finset ℤ) ×ˢ uuddCenteredEndingAt n j ×ˢ allowedM j k
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(n : ℤ)) n : Set ℤ)
      fun j ↦ ({j} : Finset ℤ) ×ˢ uuddCenteredEndingAt n j ×ˢ allowedM j k := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨x, b, m⟩ hx₁ hx₂
    simp only [Finset.mem_product, Finset.mem_singleton] at hx₁ hx₂
    exact hne (hx₁.1.symm.trans hx₂.1)
  have hScard : S.card = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j - k).natAbs * p n j := by
    dsimp only [S]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      ← p_def, card_allowedM, Nat.mul_comm]
  rw [← hScard]
  refine Finset.card_bij
    (fun a _ ↦
      let b := shrinkEquiv n a
      ((b (Fin.last (2 * n)) : ℤ), b, (a ⟨2 * n + 1, by omega⟩ : ℤ)))
    ?_ ?_ ?_
  · intro a ha
    obtain ⟨hseq, hlast⟩ := (mem_uuddCenteredEndingAt_iff a).mp ha
    set b := shrinkEquiv n a
    set j : ℤ := (b (Fin.last (2 * n)) : ℤ)
    set m : ℤ := (a ⟨2 * n + 1, by omega⟩ : ℤ)
    set prev : ℤ := (a ⟨2 * n, by omega⟩ : ℤ)
    have hk' : (a (Fin.last (2 * (n + 1))) : ℤ) = k := hlast
    have hmk : m ≠ k := hk' ▸ coe_equiv_ne a (by simp; omega)
    have hpm : prev ≠ m := coe_equiv_ne a (by dsimp; omega)
    have hstep := (isUpUpOrDownDownSeq_iff _).mp hseq n (by omega)
    rw [show (⟨2 * n + 2, by omega⟩ : Fin (2 * (n + 1) + 1)) = Fin.last (2 * (n + 1)) from
      Fin.ext (by simp; omega), hk'] at hstep
    have hstep' : prev < m ↔ m < k := hstep
    have hj_shrink : j = shrink m k prev := by
      have hb := shrinkEquiv_apply n a (Fin.last (2 * n))
      simpa [j, b, m, prev, hk'] using hb
    have hb_mem : b ∈ uuddCenteredEndingAt n j := by
      rw [mem_uuddCenteredEndingAt_iff]
      refine ⟨?_, rfl⟩
      rw [isUpUpOrDownDownSeq_iff]
      intro i hi
      have hne : ∀ (r : Fin (2 * n + 1)),
          (a ⟨r.val, by omega⟩ : ℤ) ≠ m ∧ (a ⟨r.val, by omega⟩ : ℤ) ≠ k := fun r ↦
        ⟨coe_equiv_ne a (by dsimp; omega), hk' ▸ coe_equiv_ne a (by simp; omega)⟩
      rw [shrinkEquiv_apply n a ⟨2 * i, by omega⟩,
        shrinkEquiv_apply n a ⟨2 * i + 1, by omega⟩,
        shrinkEquiv_apply n a ⟨2 * i + 2, hi⟩, hk',
        shrink_lt_shrink_iff hmk (hne _).1 (hne _).2 (hne _).1 (hne _).2,
        shrink_lt_shrink_iff hmk (hne _).1 (hne _).2 (hne _).1 (hne _).2]
      exact (isUpUpOrDownDownSeq_iff _).mp hseq i (by omega)
    have hm_mem : m ∈ allowedM j k := by
      rw [mem_allowedM_iff]
      rcases lt_or_gt_of_ne hpm with hlt | hgt
      · have hmk_lt : m < k := hstep'.mp hlt
        have hj_eq : j = prev + 1 := by
          rw [hj_shrink]; dsimp only [shrink]; split_ifs <;> omega
        left; omega
      · have hkm_lt : k < m := by
          rcases lt_or_gt_of_ne hmk.symm with hlt' | hgt'
          · exact hlt'
          · exact absurd (hstep'.mpr hgt') (lt_asymm hgt)
        have hj_eq : j = prev - 1 := by
          rw [hj_shrink]; dsimp only [shrink]; split_ifs <;> omega
        right; omega
    refine Finset.mem_biUnion.mpr ⟨j, (b (Fin.last (2 * n))).2, ?_⟩
    simp only [Finset.mem_product, Finset.mem_singleton]
    exact ⟨rfl, hb_mem, hm_mem⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨_, hk₁⟩ := (mem_uuddCenteredEndingAt_iff a₁).mp ha₁
    obtain ⟨_, hk₂⟩ := (mem_uuddCenteredEndingAt_iff a₂).mp ha₂
    have hb_eq : shrinkEquiv n a₁ = shrinkEquiv n a₂ := congrArg (fun x ↦ x.2.1) heq
    have hm_eq : (a₁ ⟨2 * n + 1, by omega⟩ : ℤ) = (a₂ ⟨2 * n + 1, by omega⟩ : ℤ) :=
      congrArg (fun x ↦ x.2.2) heq
    set m : ℤ := (a₁ ⟨2 * n + 1, by omega⟩ : ℤ)
    have hmk : m ≠ k := hk₁ ▸ coe_equiv_ne a₁ (by simp; omega)
    ext i
    rcases lt_trichotomy i.val (2 * n + 1) with hi | hi | hi
    · have he1 : (shrinkEquiv n a₁ ⟨i.val, hi⟩ : ℤ) =
          (shrinkEquiv n a₂ ⟨i.val, hi⟩ : ℤ) :=
        congrArg (fun b ↦ (b ⟨i.val, hi⟩ : ℤ)) hb_eq
      rw [shrinkEquiv_apply, shrinkEquiv_apply, hk₁, hk₂, ← hm_eq] at he1
      have hne1 : (a₁ ⟨i.val, by omega⟩ : ℤ) ≠ m ∧ (a₁ ⟨i.val, by omega⟩ : ℤ) ≠ k :=
        ⟨coe_equiv_ne a₁ (by dsimp; omega), hk₁ ▸ coe_equiv_ne a₁ (by simp; omega)⟩
      have hne2 : (a₂ ⟨i.val, by omega⟩ : ℤ) ≠ m ∧ (a₂ ⟨i.val, by omega⟩ : ℤ) ≠ k :=
        ⟨hm_eq ▸ coe_equiv_ne a₂ (by dsimp; omega), hk₂ ▸ coe_equiv_ne a₂ (by simp; omega)⟩
      exact shrink_injOn hmk hne1.1 hne1.2 hne2.1 hne2.2 he1
    · rw [show i = ⟨2 * n + 1, by omega⟩ from Fin.ext hi]; exact hm_eq
    · rw [show i = Fin.last (2 * (n + 1)) from Fin.ext (by simp; omega)]
      exact hk₁.trans hk₂.symm
  · rintro ⟨j, b, m⟩ hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨j', hj', hprod⟩
    simp only [Finset.mem_product, Finset.mem_singleton] at hprod
    obtain ⟨hj_eq, hb, hm_mem⟩ := hprod
    rw [← hj_eq] at hj' hb hm_mem
    obtain ⟨hb_seq, hb_last⟩ := (mem_uuddCenteredEndingAt_iff b).mp hb
    have hj_icc := Finset.mem_Icc.mp hj'
    have hm_cases := mem_allowedM_iff.mp hm_mem
    have hmk : m ≠ k := by omega
    have hm_icc : -(n + 1 : ℤ) ≤ m ∧ m ≤ n + 1 := by omega
    let a := expandEquiv n m k hmk hm_icc hk b
    refine ⟨a, ?_, ?_⟩
    · rw [mem_uuddCenteredEndingAt_iff]
      refine ⟨?_, expandEquiv_apply_last b⟩
      rw [isUpUpOrDownDownSeq_iff]
      intro i hi
      by_cases hin : i < n
      · rw [expandEquiv_apply_lt b (by dsimp; omega),
          expandEquiv_apply_lt b (by dsimp; omega),
          expandEquiv_apply_lt b (by dsimp; omega),
          (expand_strictMono m k).lt_iff_lt, (expand_strictMono m k).lt_iff_lt]
        exact (isUpUpOrDownDownSeq_iff _).mp hb_seq i (by omega)
      · have hin_eq : i = n := by omega
        have ha0 : (a ⟨2 * i, by omega⟩ : ℤ) = expand m k j := by
          rw [show (⟨2 * i, by omega⟩ : Fin (2 * (n + 1) + 1)) = ⟨2 * n, by omega⟩ from
              Fin.ext (by dsimp; omega),
            expandEquiv_apply_lt b (by dsimp; omega)]
          simpa [Fin.last] using congrArg (expand m k) hb_last
        have ha1 : (a ⟨2 * i + 1, by omega⟩ : ℤ) = m := by
          rw [show (⟨2 * i + 1, by omega⟩ : Fin (2 * (n + 1) + 1)) = ⟨2 * n + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
          exact expandEquiv_apply_mid b
        have ha2 : (a ⟨2 * i + 2, hi⟩ : ℤ) = k := by
          rw [show (⟨2 * i + 2, hi⟩ : Fin (2 * (n + 1) + 1)) = Fin.last (2 * (n + 1)) from
            Fin.ext (by simp; omega)]
          exact expandEquiv_apply_last b
        rw [ha0, ha1, ha2]
        rcases hm_cases with ⟨hjk, hjm, hmk'⟩ | ⟨hkj, hkm, hmj⟩
        · have heq : expand m k j = j - 1 := by dsimp only [expand]; split_ifs <;> omega
          rw [heq]; exact iff_of_true (by omega) (by omega)
        · have heq : expand m k j = j + 1 := by dsimp only [expand]; split_ifs <;> omega
          rw [heq]; exact iff_of_false (by omega) (by omega)
    · have hb_back : shrinkEquiv n a = b := by
        ext i
        have hi : (⟨i.val, by omega⟩ : Fin (2 * (n + 1) + 1)).val < 2 * n + 1 := i.isLt
        rw [shrinkEquiv_apply, expandEquiv_apply_lt b hi, expandEquiv_apply_mid b,
          expandEquiv_apply_last b, shrink_expand]
      have ha_mid : (a ⟨2 * n + 1, by omega⟩ : ℤ) = m := expandEquiv_apply_mid b
      simp only [hb_back, ha_mid, hb_last]

/-- Integer-valued form of Knuth's recurrence for `p n k`. -/
theorem p_succ_eq_sum_int (n : ℕ) {k : ℤ} (hk : -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1) :
    (p (n + 1) k : ℤ) = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, |j - k| * (p n j : ℤ) := by
  rw [p_succ_eq_sum n hk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, Int.natCast_natAbs]

/-- Any sequence satisfying `q 0 0 = 1` and Knuth's recurrence agrees with `p n k` for
`-n ≤ k ≤ n`. -/
theorem p_unique_of_recurrence (q : ℕ → ℤ → ℕ) (hq0 : q 0 0 = 1)
    (hq : ∀ n : ℕ, ∀ k : ℤ, -(n + 1 : ℤ) ≤ k ∧ k ≤ n + 1 →
      q (n + 1) k = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j - k).natAbs * q n j)
    (n : ℕ) {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    q n k = p n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hq0.trans p_zero_zero.symm
  | succ n ih =>
    rw [hq n k hk, p_succ_eq_sum n hk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih (Finset.mem_Icc.mp hj)]

end Recurrence

/-! ### Reflection symmetry -/

section Symmetry

/-- Reflection symmetry `p n (-k) = p n k` for `-n ≤ k ≤ n`. -/
theorem p_neg (n : ℕ) {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) : p n (-k) = p n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    have hk_neg : -(n + 1 : ℤ) ≤ -k ∧ -k ≤ n + 1 := by omega
    rw [p_succ_eq_sum n hk_neg, p_succ_eq_sum n hk]
    refine Finset.sum_bij (fun j _ ↦ -j)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), neg_neg j⟩)
      fun j hj ↦ ?_
    have hj_icc := Finset.mem_Icc.mp hj
    have habs : (-j - k).natAbs = (j - -k).natAbs := by
      rw [show -j - k = -(j - -k) by ring, Int.natAbs_neg]
    rw [habs, ih hj_icc]

/-- Reflection symmetry `p n (-k) = p n k` for all `k : ℤ`. -/
theorem p_neg_all (n : ℕ) (k : ℤ) : p n (-k) = p n k := by
  by_cases hk : -(n : ℤ) ≤ k ∧ k ≤ n
  · exact p_neg n hk
  · have hk1 : k ∉ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; exact hk
    have hk2 : -k ∉ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
    rw [p_eq_zero_of_not_mem hk2, p_eq_zero_of_not_mem hk1]

end Symmetry

/-! ### Table of small values -/

section SmallValues

private lemma Icc_neg_one : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
private lemma Icc_neg_two : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
private lemma Icc_neg_three : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
private lemma Icc_neg_four :
    Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide

private lemma p_two_eval {k : ℤ} (hk : -(2 : ℤ) ≤ k ∧ k ≤ 2) :
    p 2 k = (-1 - k).natAbs + (1 - k).natAbs := by
  rw [p_succ_eq_sum 1 hk]
  change ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (j - k).natAbs * p 1 j = _
  rw [Icc_neg_one, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, p_one_neg_one, p_one_zero, p_one_one]
  ring

/-- Small value `p 2 0 = 2`. -/
theorem p_two_zero : p 2 0 = 2 := by rw [p_two_eval (by omega)]; decide

/-- Small value `p 2 1 = 2`. -/
theorem p_two_one : p 2 1 = 2 := by rw [p_two_eval (by omega)]; decide

/-- Small value `p 2 2 = 4`. -/
theorem p_two_two : p 2 2 = 4 := by rw [p_two_eval (by omega)]; decide

/-- Small value `p 2 (-1) = 2`. -/
theorem p_two_neg_one : p 2 (-1) = 2 := (p_neg 2 (k := 1) (by omega)).trans p_two_one

/-- Small value `p 2 (-2) = 4`. -/
theorem p_two_neg_two : p 2 (-2) = 4 := (p_neg 2 (k := 2) (by omega)).trans p_two_two

/-- Total count `uuddCount 5 = 14`. -/
theorem uuddCount_five : uuddCount 5 = 14 := by
  rw [← sum_Icc_p_eq_uuddCount 2]
  change ∑ k ∈ Finset.Icc (-2 : ℤ) 2, p 2 k = 14
  rw [Icc_neg_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    p_two_neg_two, p_two_neg_one, p_two_zero, p_two_one, p_two_two]
  norm_num

private lemma p_three_eval {k : ℤ} (hk : -(3 : ℤ) ≤ k ∧ k ≤ 3) :
    p 3 k = 4 * (-2 - k).natAbs + 2 * (-1 - k).natAbs + 2 * (0 - k).natAbs +
      2 * (1 - k).natAbs + 4 * (2 - k).natAbs := by
  rw [p_succ_eq_sum 2 hk]
  change ∑ j ∈ Finset.Icc (-2 : ℤ) 2, (j - k).natAbs * p 2 j = _
  rw [Icc_neg_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    p_two_neg_two, p_two_neg_one, p_two_zero, p_two_one, p_two_two]
  ring

/-- Small value `p 3 0 = 20`. -/
theorem p_three_zero : p 3 0 = 20 := by rw [p_three_eval (by omega)]; decide

/-- Small value `p 3 1 = 22`. -/
theorem p_three_one : p 3 1 = 22 := by rw [p_three_eval (by omega)]; decide

/-- Small value `p 3 2 = 28`. -/
theorem p_three_two : p 3 2 = 28 := by rw [p_three_eval (by omega)]; decide

/-- Small value `p 3 3 = 42`. -/
theorem p_three_three : p 3 3 = 42 := by rw [p_three_eval (by omega)]; decide

/-- Small value `p 3 (-1) = 22`. -/
theorem p_three_neg_one : p 3 (-1) = 22 := (p_neg 3 (k := 1) (by omega)).trans p_three_one

/-- Small value `p 3 (-2) = 28`. -/
theorem p_three_neg_two : p 3 (-2) = 28 := (p_neg 3 (k := 2) (by omega)).trans p_three_two

/-- Small value `p 3 (-3) = 42`. -/
theorem p_three_neg_three : p 3 (-3) = 42 := (p_neg 3 (k := 3) (by omega)).trans p_three_three

/-- Total count `uuddCount 7 = 204`. -/
theorem uuddCount_seven : uuddCount 7 = 204 := by
  rw [← sum_Icc_p_eq_uuddCount 3]
  change ∑ k ∈ Finset.Icc (-3 : ℤ) 3, p 3 k = 204
  rw [Icc_neg_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    p_three_neg_three, p_three_neg_two, p_three_neg_one, p_three_zero,
    p_three_one, p_three_two, p_three_three]
  norm_num

private lemma p_four_eval {k : ℤ} (hk : -(4 : ℤ) ≤ k ∧ k ≤ 4) :
    p 4 k = 42 * (-3 - k).natAbs + 28 * (-2 - k).natAbs + 22 * (-1 - k).natAbs +
      20 * (0 - k).natAbs + 22 * (1 - k).natAbs + 28 * (2 - k).natAbs +
      42 * (3 - k).natAbs := by
  rw [p_succ_eq_sum 3 hk]
  change ∑ j ∈ Finset.Icc (-3 : ℤ) 3, (j - k).natAbs * p 3 j = _
  rw [Icc_neg_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    p_three_neg_three, p_three_neg_two, p_three_neg_one, p_three_zero,
    p_three_one, p_three_two, p_three_three]
  ring

/-- Small value `p 4 0 = 408`. -/
theorem p_four_zero : p 4 0 = 408 := by rw [p_four_eval (by omega)]; decide

/-- Small value `p 4 1 = 428`. -/
theorem p_four_one : p 4 1 = 428 := by rw [p_four_eval (by omega)]; decide

/-- Small value `p 4 2 = 492`. -/
theorem p_four_two : p 4 2 = 492 := by rw [p_four_eval (by omega)]; decide

/-- Small value `p 4 3 = 612`. -/
theorem p_four_three : p 4 3 = 612 := by rw [p_four_eval (by omega)]; decide

/-- Small value `p 4 4 = 816`. -/
theorem p_four_four : p 4 4 = 816 := by rw [p_four_eval (by omega)]; decide

/-- Small value `p 4 (-1) = 428`. -/
theorem p_four_neg_one : p 4 (-1) = 428 := (p_neg 4 (k := 1) (by omega)).trans p_four_one

/-- Small value `p 4 (-2) = 492`. -/
theorem p_four_neg_two : p 4 (-2) = 492 := (p_neg 4 (k := 2) (by omega)).trans p_four_two

/-- Small value `p 4 (-3) = 612`. -/
theorem p_four_neg_three : p 4 (-3) = 612 := (p_neg 4 (k := 3) (by omega)).trans p_four_three

/-- Small value `p 4 (-4) = 816`. -/
theorem p_four_neg_four : p 4 (-4) = 816 := (p_neg 4 (k := 4) (by omega)).trans p_four_four

/-- Total count `uuddCount 9 = 5104`. -/
theorem uuddCount_nine : uuddCount 9 = 5104 := by
  rw [← sum_Icc_p_eq_uuddCount 4]
  change ∑ k ∈ Finset.Icc (-4 : ℤ) 4, p 4 k = 5104
  rw [Icc_neg_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    p_four_neg_four, p_four_neg_three, p_four_neg_two, p_four_neg_one,
    p_four_zero, p_four_one, p_four_two, p_four_three, p_four_four]
  norm_num

end SmallValues

/-! ### Second-difference identity -/

section SecondDifference

/-- Second-difference identity for `p n k` in `ℤ`. -/
theorem p_second_diff (n : ℕ) {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    (p (n + 1) (k + 1) : ℤ) - 2 * (p (n + 1) k : ℤ) + (p (n + 1) (k - 1) : ℤ) =
      2 * (p n k : ℤ) := by
  rw [p_succ_eq_sum_int n (by omega), p_succ_eq_sum_int n (by omega),
    p_succ_eq_sum_int n (by omega)]
  have hcomb :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) n, |j - (k + 1)| * (p n j : ℤ)) -
        2 * (∑ j ∈ Finset.Icc (-(n : ℤ)) n, |j - k| * (p n j : ℤ)) +
        (∑ j ∈ Finset.Icc (-(n : ℤ)) n, |j - (k - 1)| * (p n j : ℤ)) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (|j - (k + 1)| - 2 * |j - k| + |j - (k - 1)|) * (p n j : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcomb]
  have hterm :
      (∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (|j - (k + 1)| - 2 * |j - k| + |j - (k - 1)|) * (p n j : ℤ)) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, if j = k then 2 * (p n j : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j k with hlt | hjk | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt)),
        abs_of_neg (by omega), abs_of_neg (by omega), abs_of_nonpos (by omega)]
      ring
    · subst hjk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        show j - (j + 1) = -1 by ring, show j - j = 0 by ring, show j - (j - 1) = 1 by ring]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hgt)),
        abs_of_nonneg (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]
      ring
  rw [hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr hk) h)]

/-- Natural-number form of the second-difference identity for `p n k`. -/
theorem p_second_diff_nat (n : ℕ) {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    p (n + 1) (k + 1) + p (n + 1) (k - 1) = 2 * p (n + 1) k + 2 * p n k := by
  have h := p_second_diff n hk
  omega

end SecondDifference

/-! ### Boundary recurrence -/

section Boundary

private lemma sum_Icc_neg_self (n : ℕ) (f : ℤ → ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, f j =
      f 0 + ∑ j ∈ Finset.Icc (1 : ℤ) n, (f (-j) + f j) := by
  have hsplit : Finset.Icc (-(n : ℤ)) n =
      insert 0 (Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hdisj_union : Disjoint (Finset.Icc (-(n : ℤ)) (-1)) (Finset.Icc (1 : ℤ) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Icc] at hj1 hj2
    omega
  have hnot0 : (0 : ℤ) ∉ Finset.Icc (-(n : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnot0, Finset.sum_union hdisj_union]
  have hneg : ∑ j ∈ Finset.Icc (-(n : ℤ)) (-1), f j = ∑ j ∈ Finset.Icc (1 : ℤ) n, f (-j) := by
    refine Finset.sum_bij (fun j _ ↦ -j)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), neg_neg j⟩)
      fun j _ ↦ by simp
  rw [hneg, Finset.sum_add_distrib]

private lemma p_succ_nat_of_ge (n m : ℕ) (hnm : n ≤ m ∧ m ≤ n + 1) :
    p (n + 1) (m : ℤ) = m * p n 0 + 2 * m * ∑ j ∈ Finset.Icc (1 : ℤ) n, p n j := by
  rw [p_succ_eq_sum n (by omega), sum_Icc_neg_self]
  have h0 : (0 - (m : ℤ)).natAbs * p n 0 = m * p n 0 := by
    rw [show (0 - (m : ℤ)).natAbs = m by omega]
  have hsum :
      (∑ j ∈ Finset.Icc (1 : ℤ) n,
        ((-j - (m : ℤ)).natAbs * p n (-j) + (j - (m : ℤ)).natAbs * p n j)) =
      2 * m * ∑ j ∈ Finset.Icc (1 : ℤ) n, p n j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_icc := Finset.mem_Icc.mp hj
    have hpneg : p n (-j) = p n j := p_neg n (by omega)
    have hcoeff : (-j - (m : ℤ)).natAbs + (j - (m : ℤ)).natAbs = 2 * m := by omega
    rw [hpneg, ← Nat.add_mul, hcoeff]
  rw [h0, hsum]

/-- Boundary recurrence in successor form `n * p (n + 1) (n + 1) = (n + 1) * p (n + 1) n`. -/
theorem p_succ_boundary_rel (n : ℕ) :
    n * p (n + 1) (n + 1 : ℤ) = (n + 1) * p (n + 1) (n : ℤ) := by
  have h1 := p_succ_nat_of_ge n (n + 1) (by omega)
  have h2 := p_succ_nat_of_ge n n (by omega)
  rw [Nat.cast_succ] at h1
  rw [h1, h2]
  ring

/-- Boundary recurrence `(n - 1) * p n n = n * p n (n - 1)` for `1 ≤ n`. -/
theorem p_boundary_rel {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * p n (n : ℤ) = n * p n ((n : ℤ) - 1) := by
  rcases n with _ | m
  · omega
  · have hm1 : m + 1 - 1 = m := by omega
    have hz : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hm1, hz, Nat.cast_succ]
    exact p_succ_boundary_rel m

/-- Integer-cast form of the boundary recurrence for `1 ≤ n`. -/
theorem p_boundary_rel_int {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) - 1) * (p n (n : ℤ) : ℤ) = (n : ℤ) * (p n ((n : ℤ) - 1) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (p_boundary_rel hn)
  push_cast [hn] at h
  exact h

end Boundary

end Papers.arxiv_2411_16113
