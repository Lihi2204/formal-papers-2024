module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs
public import Papers.arxiv_2405_04106.SingleClass
public import Papers.arxiv_2405_04106.ClassSizes
public import Papers.arxiv_2405_04106.LModules
public import Papers.arxiv_2405_04106.SQDBubbles
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.ZMod

/-!
# Enumeration of core and noncore subsets in SQD classes of `M_2(F_q)`

This module formalizes `Theorem \ref{theorem:SQD}` and `Corollary \ref{SQD cor}` for split
quadratic distinct-root (`SQD`) minimal polynomial classes of `M_2(F_q)` from Rissner and Werner
(`arXiv:2405.04106`), working under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in arbitrary characteristic.

## Main declarations

* `Papers.arxiv_2405_04106.natCard_noncore_subsets_isSQD` and
  `Papers.arxiv_2405_04106.natCard_core_subsets_isSQD`: exact enumeration of noncore and core
  subsets of an SQD minimal polynomial class (`Theorem \ref{theorem:SQD}`).
* `Papers.arxiv_2405_04106.natCard_nonempty_singular_diff_subsets_isSQD`: sharp nonempty repair
  of `Corollary \ref{SQD cor}`.
* `Papers.arxiv_2405_04106.natCard_singular_diff_subsets_isSQD` and
  `Papers.arxiv_2405_04106.sqd_cor_disproof`: exact unguarded count (`+ 1` from `∅`) and
  disproof of the literal `Corollary \ref{SQD cor}`.

## Source correspondence

* `section-SQD.tex:331-353`: `Theorem \ref{theorem:SQD}`.
* `section-SQD.tex:355-363`: `Corollary \ref{SQD cor}` (disproved and repaired).

## Formalization Notes

* `Corollary \ref{SQD cor}` (`section-SQD.tex:359-363`, `arXiv:2405.04106`): omits the
  nonemptiness condition on `S` (present in `Corollary \ref{SQR cor}`), causing the literal
  count of subsets `S ⊆ C(m)` with `A - B` singular for all `A, B ∈ S` to exceed
  `(q + 1) * (2 ^ (q + 1) - q - 2)` by `1` (from `S = ∅`). Disproved in `sqd_cor_disproof`
  (witnessed over `ZMod 2` for `m = X * (X - 1)`, where the literal count is `13 ≠ 12`) and
  repaired in `natCard_nonempty_singular_diff_subsets_isSQD`.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section SQDTheoremAndCorollary

variable {F : Type*} [Field F]

private local instance instFiniteSetSQD {α : Type*} [Finite α] : Finite (Set α) := by
  classical
  exact Finite.of_equiv (α → Bool)
    { toFun := fun f => { a | f a = true }
      invFun := fun S a => decide (a ∈ S)
      left_inv := fun f => funext fun a => by cases h : f a <;> simp [h]
      right_inv := fun S => Set.ext fun a => by simp }

private lemma nat_add_one_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_add_one_le_two_pow n
    rw [pow_succ, mul_two]
    omega

private lemma natCard_powerset_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T } = 2 ^ T.ncard := by
  classical
  let e : { S : Set α // S ⊆ T } ≃ (↑T → Bool) :=
    { toFun := fun ⟨S, _⟩ x => if x.1 ∈ S then true else false
      invFun := fun f =>
        ⟨{ a | ∃ ha : a ∈ T, f ⟨a, ha⟩ = true }, fun _ ⟨ha, _⟩ => ha⟩
      left_inv := fun ⟨S, hS⟩ => by
        ext a
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h⟩
          split_ifs at h with ha
          exact ha
        · intro ha
          exact ⟨hS ha, by simp [ha]⟩
      right_inv := fun f => by
        ext x
        dsimp only
        split_ifs with hx
        · exact hx.2.symm
        · cases hval : f x
          · rfl
          · exact absurd ⟨x.2, hval⟩ hx }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_coe_set_eq]

private lemma natCard_subsets_two_le {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T ∧ 2 ≤ S.ncard } = 2 ^ T.ncard - (T.ncard + 1) := by
  classical
  let e : { S : Set α // S ⊆ T } ≃
      { S : Set α // S ⊆ T ∧ 2 ≤ S.ncard } ⊕ (Unit ⊕ ↑T) :=
    { toFun := fun ⟨S, hS⟩ =>
        if h2 : 2 ≤ S.ncard then .inl ⟨S, hS, h2⟩
        else if h0 : S.ncard = 0 then .inr (.inl ())
        else
          have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr (by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            subst hempty
            simp at h0)
          have h1 : S.ncard = 1 := by omega
          .inr (.inr ⟨(Set.ncard_eq_one.mp h1).choose, hS (Eq.mpr (congrArg (_ ∈ ·)
            (Set.ncard_eq_one.mp h1).choose_spec) (Set.mem_singleton _))⟩)
      invFun := fun
        | .inl ⟨S, hS, _⟩ => ⟨S, hS⟩
        | .inr (.inl ()) => ⟨∅, Set.empty_subset _⟩
        | .inr (.inr ⟨x, hx⟩) => ⟨{x}, Set.singleton_subset_iff.mpr hx⟩
      left_inv := fun ⟨S, hS⟩ => by
        dsimp only
        split_ifs with h2 h0
        · rfl
        · have hempty : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp h0
          subst hempty
          rfl
        · have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr (by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            subst hempty
            simp at h0)
          have h1 : S.ncard = 1 := by omega
          exact Subtype.ext (Set.ncard_eq_one.mp h1).choose_spec.symm
      right_inv := fun
        | .inl ⟨S, hS, h2⟩ => by simp [h2]
        | .inr (.inl ()) => by simp
        | .inr (.inr ⟨x, hx⟩) => by
          dsimp only
          have h1 : ({x} : Set α).ncard = 1 := Set.ncard_singleton x
          split_ifs with h2 h0
          · omega
          · omega
          · congr 2
            apply Subtype.ext
            exact Set.singleton_eq_singleton_iff.mp (Set.ncard_eq_one.mp h1).choose_spec.symm }
  have hsum := Nat.card_congr e
  rw [natCard_powerset_eq, Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit),
    Nat.card_coe_set_eq] at hsum
  omega

/-- `Theorem \ref{theorem:SQD}`: every SQD minimal polynomial class over `F_q` contains
`(q + 1) * (2 ^ (q + 1) - q - 2)` noncore subsets. -/
theorem natCard_noncore_subsets_isSQD [Fintype F] {m : F[X]} (hm : IsSQD m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } =
      (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := isSQD_iff.mp hm
  let C_mc := minpolyClass F ((X - C a) * (X - C b))
  let BubA := (fun A => bubbleSet ((X - C a) * (X - C b)) A a) '' C_mc
  let BubB := (fun A => bubbleSet ((X - C a) * (X - C b)) A b) '' C_mc
  let Bset : ↑BubA ⊕ ↑BubB → Set (Matrix (Fin 2) (Fin 2) F) :=
    Sum.elim Subtype.val Subtype.val
  have hBset_sub : ∀ i : ↑BubA ⊕ ↑BubB, Bset i ⊆ C_mc := by
    rintro (⟨B, A, hA, rfl⟩ | ⟨B, A, hA, rfl⟩)
    · exact bubbleSet_subset_minpolyClass _ A a
    · exact bubbleSet_subset_minpolyClass _ A b
  have hBset_nc : ∀ i : ↑BubA ⊕ ↑BubB,
      ∀ {S : Set (Matrix (Fin 2) (Fin 2) F)}, S ⊆ Bset i → 2 ≤ S.ncard → ¬ IsCore S := by
    rintro (⟨B, A, hA, rfl⟩ | ⟨B, A, hA, rfl⟩) S hSB h2
    · exact not_isCore_of_subset_bubbleSet rfl hA (.inl rfl) hSB
        ((Set.ncard_pos (Set.toFinite S)).mp (by omega))
    · exact not_isCore_of_subset_bubbleSet rfl hA (.inr rfl) hSB
        ((Set.ncard_pos (Set.toFinite S)).mp (by omega))
  have hsplit : { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ C_mc ∧ ¬ IsCore S } ≃
      ↑C_mc ⊕ (Σ i : ↑BubA ⊕ ↑BubB,
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ Bset i ∧ 2 ≤ S.ncard }) := by
    let g : (Σ i : ↑BubA ⊕ ↑BubB,
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ Bset i ∧ 2 ≤ S.ncard }) →
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ C_mc ∧ ¬ IsCore S ∧ 2 ≤ S.ncard } :=
      fun ⟨i, S, hSB, h2⟩ => ⟨S, hSB.trans (hBset_sub i), hBset_nc i hSB h2, h2⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · rintro ⟨i₁, S₁, h₁, h2₁⟩ ⟨i₂, S₂, h₂, h2₂⟩ heq
        have hS : S₁ = S₂ := congrArg Subtype.val heq
        subst hS
        obtain ⟨X_m, Y_m, hXS, hYS, hXY⟩ :=
          (Set.one_lt_ncard_iff (Set.toFinite S₁)).mp (by omega : 1 < S₁.ncard)
        have hi : i₁ = i₂ := by
          rcases i₁ with ⟨B₁, A₁, hA₁, rfl⟩ | ⟨B₁, A₁, hA₁, rfl⟩ <;>
            rcases i₂ with ⟨B₂, A₂, hA₂, rfl⟩ | ⟨B₂, A₂, hA₂, rfl⟩
          · congr 1; apply Subtype.ext
            by_contra hne
            exact (bubbleSet_image_pairwiseDisjoint rfl (.inl rfl)
              ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩ hne).notMem_of_mem_left (h₁ hXS) (h₂ hXS)
          · exfalso
            have hX₁ : lModule {X_m} a = lModule {A₁} a :=
              ((bubbleSet_eq_setOf_lModule_eq rfl (.inl rfl) hA₁).subset (h₁ hXS)).2
            have hX₂ : lModule {X_m} b = lModule {A₂} b :=
              ((bubbleSet_eq_setOf_lModule_eq rfl (.inr rfl) hA₂).subset (h₂ hXS)).2
            have hXm : X_m ∈ C_mc := bubbleSet_subset_minpolyClass _ A₁ a (h₁ hXS)
            have hBa : bubbleSet ((X - C a) * (X - C b)) A₁ a =
                bubbleSet ((X - C a) * (X - C b)) X_m a :=
              (bubbleSet_eq_iff rfl (.inl rfl) hA₁ hXm).mpr hX₁.symm
            have hBb : bubbleSet ((X - C a) * (X - C b)) A₂ b =
                bubbleSet ((X - C a) * (X - C b)) X_m b :=
              (bubbleSet_eq_iff rfl (.inr rfl) hA₂ hXm).mpr hX₂.symm
            have hYinter : Y_m ∈ bubbleSet ((X - C a) * (X - C b)) X_m a ∩
                bubbleSet ((X - C a) * (X - C b)) X_m b := ⟨hBa ▸ h₁ hYS, hBb ▸ h₂ hYS⟩
            rw [bubbleSet_inter_eq_singleton hab rfl hXm, Set.mem_singleton_iff] at hYinter
            exact hXY hYinter.symm
          · exfalso
            have hX₁ : lModule {X_m} b = lModule {A₁} b :=
              ((bubbleSet_eq_setOf_lModule_eq rfl (.inr rfl) hA₁).subset (h₁ hXS)).2
            have hX₂ : lModule {X_m} a = lModule {A₂} a :=
              ((bubbleSet_eq_setOf_lModule_eq rfl (.inl rfl) hA₂).subset (h₂ hXS)).2
            have hXm : X_m ∈ C_mc := bubbleSet_subset_minpolyClass _ A₁ b (h₁ hXS)
            have hBb : bubbleSet ((X - C a) * (X - C b)) A₁ b =
                bubbleSet ((X - C a) * (X - C b)) X_m b :=
              (bubbleSet_eq_iff rfl (.inr rfl) hA₁ hXm).mpr hX₁.symm
            have hBa : bubbleSet ((X - C a) * (X - C b)) A₂ a =
                bubbleSet ((X - C a) * (X - C b)) X_m a :=
              (bubbleSet_eq_iff rfl (.inl rfl) hA₂ hXm).mpr hX₂.symm
            have hYinter : Y_m ∈ bubbleSet ((X - C a) * (X - C b)) X_m a ∩
                bubbleSet ((X - C a) * (X - C b)) X_m b := ⟨hBa ▸ h₂ hYS, hBb ▸ h₁ hYS⟩
            rw [bubbleSet_inter_eq_singleton hab rfl hXm, Set.mem_singleton_iff] at hYinter
            exact hXY hYinter.symm
          · congr 1; apply Subtype.ext
            by_contra hne
            exact (bubbleSet_image_pairwiseDisjoint rfl (.inr rfl)
              ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩ hne).notMem_of_mem_left (h₁ hXS) (h₂ hXS)
        subst hi
        rfl
      · rintro ⟨S, hSC, hnc, h2⟩
        obtain ⟨A, hAS⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
        rcases subset_bubbleSet_or_of_not_isCore hab rfl hSC hnc hAS with ha | hb
        · exact ⟨⟨.inl ⟨bubbleSet ((X - C a) * (X - C b)) A a, A, hSC hAS, rfl⟩,
            S, ha, h2⟩, rfl⟩
        · exact ⟨⟨.inr ⟨bubbleSet ((X - C a) * (X - C b)) A b, A, hSC hAS, rfl⟩,
            S, hb, h2⟩, rfl⟩
    let e₂ := (Equiv.ofBijective g hg_bij).symm
    let e₁ : { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ C_mc ∧ ¬ IsCore S } ≃
        ↑C_mc ⊕ { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ C_mc ∧ ¬ IsCore S ∧ 2 ≤ S.ncard } :=
      { toFun := fun ⟨S, hSC, hnc⟩ =>
          if h2 : 2 ≤ S.ncard then .inr ⟨S, hSC, hnc, h2⟩
          else
            have hne : S.Nonempty := by
              by_contra hempty
              rw [Set.not_nonempty_iff_eq_empty] at hempty
              subst hempty
              exact hnc isCore_empty
            have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
            have h1 : S.ncard = 1 := by omega
            .inl ⟨(Set.ncard_eq_one.mp h1).choose, hSC (Eq.mpr (congrArg (_ ∈ ·)
              (Set.ncard_eq_one.mp h1).choose_spec) (Set.mem_singleton _))⟩
        invFun := fun
          | .inl ⟨A, hA⟩ =>
            ⟨{A}, Set.singleton_subset_iff.mpr hA,
              not_isCore_of_subset_bubbleSet rfl hA (.inl rfl)
                (Set.singleton_subset_iff.mpr (self_mem_bubbleSet rfl hA).1)
                (Set.singleton_nonempty A)⟩
          | .inr ⟨S, hSC, hnc, _⟩ => ⟨S, hSC, hnc⟩
        left_inv := fun ⟨S, hSC, hnc⟩ => by
          dsimp only
          split_ifs with h2
          · rfl
          · have hne : S.Nonempty := by
              by_contra hempty
              rw [Set.not_nonempty_iff_eq_empty] at hempty
              subst hempty
              exact hnc isCore_empty
            have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
            have h1 : S.ncard = 1 := by omega
            exact Subtype.ext (Set.ncard_eq_one.mp h1).choose_spec.symm
        right_inv := fun
          | .inl ⟨A, hA⟩ => by
            dsimp only
            have h1 : ({A} : Set (Matrix (Fin 2) (Fin 2) F)).ncard = 1 := Set.ncard_singleton A
            split_ifs with h2
            · omega
            · congr 1
              apply Subtype.ext
              exact Set.singleton_eq_singleton_iff.mp (Set.ncard_eq_one.mp h1).choose_spec.symm
          | .inr ⟨S, hSC, hnc, h2⟩ => by simp [h2] }
    exact e₁.trans (Equiv.sumCongr (Equiv.refl _) e₂)
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_coe_set_eq,
    ncard_minpolyClass_isSQD (isSQD_iff.mpr ⟨a, b, hab, rfl⟩), Nat.card_sigma]
  have hterm : ∀ i : ↑BubA ⊕ ↑BubB,
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ Bset i ∧ 2 ≤ S.ncard } =
      2 ^ Fintype.card F - (Fintype.card F + 1) := fun i => by
    rw [natCard_subsets_two_le]
    rcases i with ⟨B, A, hA, rfl⟩ | ⟨B, A, hA, rfl⟩
    · dsimp only [Bset, Sum.elim]
      rw [ncard_bubbleSet hab rfl (.inl rfl) hA]
    · dsimp only [Bset, Sum.elim]
      rw [ncard_bubbleSet hab rfl (.inr rfl) hA]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_sum, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  dsimp only [BubA, BubB, C_mc]
  rw [ncard_bubbleSet_image hab rfl (.inl rfl), ncard_bubbleSet_image hab rfl (.inr rfl),
    Nat.card_eq_fintype_card]
  have hq : Fintype.card F + 1 ≤ 2 ^ Fintype.card F := nat_add_one_le_two_pow _
  have hq' : Fintype.card F ≤ 2 ^ (Fintype.card F + 1) := by
    have := nat_add_one_le_two_pow (Fintype.card F + 1)
    omega
  have hq_sub : 2 ≤ 2 ^ (Fintype.card F + 1) - Fintype.card F := by
    have := nat_add_one_le_two_pow (Fintype.card F + 1)
    omega
  zify [hq, hq', hq_sub]
  ring

/-- Every SQD minimal polynomial class over `F_q` contains
`2 ^ (q ^ 2 + q) - (q + 1) * (2 ^ (q + 1) - q - 2)` core subsets (`Theorem \ref{theorem:SQD}`). -/
theorem natCard_core_subsets_isSQD [Fintype F] {m : F[X]} (hm : IsSQD m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } =
      2 ^ (Fintype.card F ^ 2 + Fintype.card F) -
        (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2) := by
  classical
  let eSplit : { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ IsCore S } ⊕
        { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } :=
    { toFun := fun ⟨S, hS⟩ =>
        if hc : IsCore S then .inl ⟨S, hS, hc⟩ else .inr ⟨S, hS, hc⟩
      invFun := fun
        | .inl ⟨S, hS, _⟩ => ⟨S, hS⟩
        | .inr ⟨S, hS, _⟩ => ⟨S, hS⟩
      left_inv := fun ⟨S, hS⟩ => by by_cases hc : IsCore S <;> simp [hc]
      right_inv := fun
        | .inl ⟨S, hS, hc⟩ => by simp [hc]
        | .inr ⟨S, hS, hc⟩ => by simp [hc] }
  have hsum := Nat.card_congr eSplit
  rw [natCard_powerset_eq, ncard_minpolyClass_isSQD hm, Nat.card_sum,
    natCard_noncore_subsets_isSQD hm] at hsum
  omega

/-- Sharp repair of `Corollary \ref{SQD cor}`: every SQD minimal polynomial class `C(m)` over
`F_q` contains `(q + 1) * (2 ^ (q + 1) - q - 2)` nonempty subsets `S` such that `A - B` is
singular for all `A, B ∈ S`. -/
theorem natCard_nonempty_singular_diff_subsets_isSQD [Fintype F] {m : F[X]} (hm : IsSQD m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
      S ⊆ minpolyClass F m ∧ S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } =
      (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2) := by
  let e : { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F m ∧ S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) // S ⊆ minpolyClass F m ∧ ¬ IsCore S } :=
    Equiv.subtypeEquivRight fun S => by
      refine and_congr_right fun hS => ?_
      by_cases hne : S.Nonempty
      · simp only [hne, true_and]
        rw [isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD (.inr hm) hS hne]
        push Not
        simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp [isCore_empty]
  rw [Nat.card_congr e, natCard_noncore_subsets_isSQD hm]

/-- Exact count for the unguarded predicate of `Corollary \ref{SQD cor}`: `C(m)` contains
`(q + 1) * (2 ^ (q + 1) - q - 2) + 1` subsets `S` (including `∅`) such that `A - B` is singular
for all `A, B ∈ S`. -/
theorem natCard_singular_diff_subsets_isSQD [Fintype F] {m : F[X]} (hm : IsSQD m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
      S ⊆ minpolyClass F m ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } =
      (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2) + 1 := by
  classical
  let e : { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F m ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } ≃
      { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F m ∧ S.Nonempty ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } ⊕ Unit :=
    { toFun := fun ⟨S, hS, hdet⟩ =>
        if hne : S.Nonempty then .inl ⟨S, hS, hne, hdet⟩ else .inr ()
      invFun := fun
        | .inl ⟨S, hS, _, hdet⟩ => ⟨S, hS, hdet⟩
        | .inr () => ⟨∅, Set.empty_subset _, fun _ h => h.elim⟩
      left_inv := fun ⟨S, hS, hdet⟩ => by
        dsimp only
        split_ifs with hne
        · rfl
        · exact Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hne).symm
      right_inv := fun
        | .inl ⟨S, hS, hne, hdet⟩ => by simp [hne]
        | .inr () => by simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique (α := Unit),
    natCard_nonempty_singular_diff_subsets_isSQD hm]

/-- Without the nonemptiness hypothesis, the literal count of singular-difference subsets differs
from `(q + 1) * (2 ^ (q + 1) - q - 2)` for every SQD class over every finite field. -/
theorem natCard_singular_diff_subsets_isSQD_ne [Fintype F] {m : F[X]} (hm : IsSQD m) :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
      S ⊆ minpolyClass F m ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } ≠
      (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2) := by
  rw [natCard_singular_diff_subsets_isSQD hm]
  omega

/-- Disproof of the literal statement of `Corollary \ref{SQD cor}` (`section-SQD.tex:359-363`),
which omits the nonemptiness requirement on `S`: over `F_2` with `m = X * (X - 1)`, there are
`13` such subsets (`∅` plus the `12` noncore subsets) rather than `12`. -/
theorem sqd_cor_disproof :
    ¬ (∀ {F : Type} [Field F] [Fintype F] (m : F[X]), IsSQD m →
      Nat.card { S : Set (Matrix (Fin 2) (Fin 2) F) //
        S ⊆ minpolyClass F m ∧ ∀ A ∈ S, ∀ B ∈ S, (A - B).det = 0 } =
        (Fintype.card F + 1) * (2 ^ (Fintype.card F + 1) - Fintype.card F - 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  have hsqd : IsSQD ((X - C (0 : ZMod 2)) * (X - C 1)) :=
    isSQD_iff.mpr ⟨0, 1, zero_ne_one, rfl⟩
  exact natCard_singular_diff_subsets_isSQD_ne hsqd (h _ hsqd)

end SQDTheoremAndCorollary

end Papers.arxiv_2405_04106
