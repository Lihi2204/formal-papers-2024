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
public import Papers.arxiv_2405_04106.LModules
public import Papers.arxiv_2405_04106.SQDBubbles
public import Mathlib.Data.Set.Card

import Papers.arxiv_2405_04106.LModuleTheory
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fixed `L`-module subset counts and `Lemma \ref{L-module lem 3}` in SQD classes

This module formalizes parts `(2)` and `(4)` of `Lemma \ref{L-module lem 3}` together with the
fixed minimal-left-ideal subset counts in SQD classes of `M_2(F_q)` used in
`Example \ref{M_2(2) example}`, `Example \ref{M_2(3) SQD example}`, and
`Example \ref{M_2(3) example}` from Rissner and Werner (`arXiv:2405.04106`), working under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.lModule_eq_singleton_of_subset_bubbleSet`,
  `Papers.arxiv_2405_04106.lModule_other_eq_bot_of_subset_bubbleSet`: `L`-modules of subsets of
  `B`-sets.
* `Papers.arxiv_2405_04106.lModule_xor_eq_bot_of_not_isCore`:
  `Lemma \ref{L-module lem 3}` `(2)`.
* `Papers.arxiv_2405_04106.lModule_empty_ne_bot`,
  `Papers.arxiv_2405_04106.lModule_eq_bot_nonempty`: nonemptiness from vanishing `L`-modules.
* `Papers.arxiv_2405_04106.bubbleOfLModule`, `isAtomEquivBubbleImage`, `ncard_bubbleOfLModule`:
  bijection between minimal left ideals of `M_2(F_q)` and `B`-sets `B(-, r)` of an SQD class.
* `Papers.arxiv_2405_04106.lModule_eq_isAtom_iff_subset_bubbleOfLModule`,
  `natCard_subsets_lModule_fst_eq_isAtom`,
  `natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom` (and symmetric forms): fixed-`L₀` counts.
* `Papers.arxiv_2405_04106.natCard_subsets_lModule_fst_eq_bot_snd_ne_bot`,
  `Papers.arxiv_2405_04106.natCard_subsets_lModule_snd_eq_bot_fst_ne_bot`:
  `Lemma \ref{L-module lem 3}` `(4)`.
* `Papers.arxiv_2405_04106.natCard_isAtom_pair_ne`: ordered distinct minimal-left-ideal pairs.

## Source correspondence

* `section-examples.tex:19-57`: `Lemma \ref{L-module lem 3}` parts `(2)` and `(4)`.
* `section-examples.tex:141-151, 333-340, 484-491`: fixed minimal-left-ideal counts and distinct
  minimal-left-ideal pairs in `M_2(F_q)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section BubbleLModules

variable {F : Type*} [Field F]

/-- Any nonempty subset `T` of `B(A, r)` (`A ∈ C((X - a)(X - b))`, `r ∈ {a, b}`) has
`L(T, r) = L({A}, r)`. -/
theorem lModule_eq_singleton_of_subset_bubbleSet {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m)
    {T : Set (Matrix (Fin 2) (Fin 2) F)} (hT : T ⊆ bubbleSet m A r) (hne : T.Nonempty) :
    lModule T r = lModule {A} r := by
  have hbub := bubbleSet_eq_setOf_lModule_eq hm hr hA
  ext α
  simp only [mem_lModule_iff, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hα => ?_, fun hα B hBT => ?_⟩
  · obtain ⟨B, hBT⟩ := hne
    have hB : B ∈ { D ∈ minpolyClass F m | lModule {D} r = lModule {A} r } := hbub ▸ hT hBT
    have hαB : α ∈ lModule {B} r := mem_lModule_iff.mpr fun C hC =>
      (Set.mem_singleton_iff.mp hC) ▸ hα B hBT
    exact mem_lModule_iff.mp (hB.2 ▸ hαB) A rfl
  · have hB : B ∈ { D ∈ minpolyClass F m | lModule {D} r = lModule {A} r } := hbub ▸ hT hBT
    have hαA : α ∈ lModule {A} r := mem_lModule_iff.mpr fun C hC =>
      (Set.mem_singleton_iff.mp hC) ▸ hα
    exact mem_lModule_iff.mp (hB.2.symm ▸ hαA) B rfl

/-- If `a ≠ b`, `A ∈ C((X - a)(X - b))`, `T ⊆ B(A, a)`, and `2 ≤ |T|`, then `L(T, b) = ⊥`. -/
theorem lModule_other_eq_bot_of_subset_bubbleSet {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ⊆ bubbleSet m A a) (hcard : 2 ≤ T.ncard) :
    lModule T b = ⊥ := by
  obtain ⟨B, C, hBT, hCT, hBC⟩ :=
    (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp (by omega : 1 < T.ncard)
  have hbub := bubbleSet_eq_setOf_lModule_eq hm (.inl rfl) hA
  have hB : B ∈ { D ∈ minpolyClass F m | lModule {D} a = lModule {A} a } := hbub ▸ hT hBT
  have hC : C ∈ { D ∈ minpolyClass F m | lModule {D} a = lModule {A} a } := hbub ▸ hT hCT
  by_contra hne
  have heqB : lModule T b = lModule {B} b :=
    ((isAtom_lModule_singleton hm (.inr rfl) hB.1).le_iff.mp fun α hα =>
      mem_lModule_iff.mpr fun D hD => hD ▸ mem_lModule_iff.mp hα B hBT).resolve_left hne
  have heqC : lModule T b = lModule {C} b :=
    ((isAtom_lModule_singleton hm (.inr rfl) hC.1).le_iff.mp fun α hα =>
      mem_lModule_iff.mpr fun D hD => hD ▸ mem_lModule_iff.mp hα C hCT).resolve_left hne
  have hCa : C ∈ bubbleSet m B a := by
    rw [bubbleSet_eq_setOf_lModule_eq hm (.inl rfl) hB.1]
    exact ⟨hC.1, hC.2.trans hB.2.symm⟩
  have hCb : C ∈ bubbleSet m B b := by
    rw [bubbleSet_eq_setOf_lModule_eq hm (.inr rfl) hB.1]
    exact ⟨hC.1, heqC.symm.trans heqB⟩
  have hCB : C ∈ ({B} : Set (Matrix (Fin 2) (Fin 2) F)) :=
    bubbleSet_inter_eq_singleton hab hm hB.1 ▸ ⟨hCa, hCb⟩
  exact hBC (Set.mem_singleton_iff.mp hCB).symm

/-- Symmetric form: if `T ⊆ B(A, b)` and `2 ≤ |T|`, then `L(T, a) = ⊥`. -/
theorem lModule_other_eq_bot_of_subset_bubbleSet_snd {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) {T : Set (Matrix (Fin 2) (Fin 2) F)}
    (hT : T ⊆ bubbleSet m A b) (hcard : 2 ≤ T.ncard) :
    lModule T a = ⊥ :=
  lModule_other_eq_bot_of_subset_bubbleSet hab.symm (hm.trans (mul_comm _ _)) hA hT hcard

/-- Part `(2)` of `Lemma \ref{L-module lem 3}`: if `S ⊆ C((X - a)(X - b))` (`a ≠ b`) is noncore
with `2 ≤ |S|`, then exactly one of `L(S, a)` or `L(S, b)` is `⊥`. -/
theorem lModule_xor_eq_bot_of_not_isCore [Finite F] {a b : F} (hab : a ≠ b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ minpolyClass F ((X - C a) * (X - C b)))
    (hnc : ¬ IsCore S) (hcard : 2 ≤ S.ncard) :
    Xor (lModule S a = ⊥) (lModule S b = ⊥) := by
  obtain ⟨A, hA⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  rcases subset_bubbleSet_or_of_not_isCore hab rfl hS hnc hA with ha | hb
  · have hLa : lModule S a ≠ ⊥ := by
      rw [lModule_eq_singleton_of_subset_bubbleSet rfl (.inl rfl) (hS hA) ha ⟨A, hA⟩]
      exact (isAtom_lModule_singleton rfl (.inl rfl) (hS hA)).1
    exact .inr ⟨lModule_other_eq_bot_of_subset_bubbleSet hab rfl (hS hA) ha hcard, hLa⟩
  · have hLb : lModule S b ≠ ⊥ := by
      rw [lModule_eq_singleton_of_subset_bubbleSet rfl (.inr rfl) (hS hA) hb ⟨A, hA⟩]
      exact (isAtom_lModule_singleton rfl (.inr rfl) (hS hA)).1
    exact .inl ⟨lModule_other_eq_bot_of_subset_bubbleSet_snd hab rfl (hS hA) hb hcard, hLb⟩

@[simp]
theorem lModule_empty (r : F) : lModule (∅ : Set (Matrix (Fin 2) (Fin 2) F)) r = ⊤ := by
  ext α; simp

/-- The empty set has `L(∅, r) = ⊤ ≠ ⊥`. -/
theorem lModule_empty_ne_bot (r : F) :
    lModule (∅ : Set (Matrix (Fin 2) (Fin 2) F)) r ≠ ⊥ := by
  rw [lModule_empty]; exact top_ne_bot

/-- If `L(T, r) = ⊥`, then `T` is nonempty. -/
theorem lModule_eq_bot_nonempty {T : Set (Matrix (Fin 2) (Fin 2) F)} {r : F}
    (h : lModule T r = ⊥) : T.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  subst hempty
  exact lModule_empty_ne_bot r h

end BubbleLModules

section LModuleCounts

variable {F : Type*} [Field F]

/-- The `B`-set in `C(m)` associated with a left ideal `L₀` at `r`:
`{ B ∈ C(m) | L({B}, r) = L₀ }`. -/
def bubbleOfLModule (m : F[X]) (r : F) (L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)) :
    Set (Matrix (Fin 2) (Fin 2) F) :=
  { B ∈ minpolyClass F m | lModule {B} r = L₀ }

@[simp]
theorem mem_bubbleOfLModule_iff {m : F[X]} {r : F}
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} {B : Matrix (Fin 2) (Fin 2) F} :
    B ∈ bubbleOfLModule m r L₀ ↔ B ∈ minpolyClass F m ∧ lModule {B} r = L₀ := Iff.rfl

theorem bubbleOfLModule_def (m : F[X]) (r : F) (L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)) :
    bubbleOfLModule m r L₀ = { B ∈ minpolyClass F m | lModule {B} r = L₀ } :=
  Set.ext fun _ => mem_bubbleOfLModule_iff

theorem bubbleOfLModule_subset_minpolyClass (m : F[X]) (r : F)
    (L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)) :
    bubbleOfLModule m r L₀ ⊆ minpolyClass F m :=
  fun _ h => (mem_bubbleOfLModule_iff.mp h).1

theorem bubbleOfLModule_lModule_singleton {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    bubbleOfLModule m r (lModule {A} r) = bubbleSet m A r := by
  rw [bubbleOfLModule_def, bubbleSet_eq_setOf_lModule_eq hm hr hA]

private lemma self_mem_bubbleSet_or {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) : A ∈ bubbleSet m A r :=
  hr.elim (fun h => h ▸ (self_mem_bubbleSet hm hA).1)
    (fun h => h ▸ (self_mem_bubbleSet hm hA).2)

private lemma lModule_bubbleSet_eq {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    lModule (bubbleSet m A r) r = lModule {A} r :=
  lModule_eq_singleton_of_subset_bubbleSet hm hr hA Set.Subset.rfl
    ⟨A, self_mem_bubbleSet_or hm hr hA⟩

private lemma not_isAtom_top_ideal : ¬ IsAtom (⊤ : Ideal (Matrix (Fin 2) (Fin 2) F)) := by
  intro htop
  have h1 : IsAtom (lModuleVec (![0, 1] : Fin 2 → F)) :=
    isAtom_lModuleVec (fun h => one_ne_zero (α := F) (by simpa using congrFun h 1))
  have h2 : IsAtom (lModuleVec (![1, 0] : Fin 2 → F)) :=
    isAtom_lModuleVec (fun h => one_ne_zero (α := F) (by simpa using congrFun h 0))
  exact lModuleVec_e1_ne_e0_add 0 (((htop.le_iff.mp le_top).resolve_left h1.1).trans
    ((htop.le_iff.mp le_top).resolve_left h2.1).symm)

private local instance instFiniteAtomIdealLMC [Finite F] :
    Finite { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } :=
  Finite.of_equiv (Option F) isAtomEquivOption

private local instance instFiniteSetLMC {α : Type*} [Finite α] : Finite (Set α) := by
  classical
  exact Finite.of_equiv (α → Bool)
    { toFun := fun f => { a | f a = true }
      invFun := fun S a => decide (a ∈ S)
      left_inv := fun f => funext fun a => by cases h : f a <;> simp [h]
      right_inv := fun S => Set.ext fun a => by simp }

private lemma exists_mem_minpolyClass_lModule_eq [Finite F] {m : F[X]} {a b r : F}
    (hab : a ≠ b) (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    ∃ A ∈ minpolyClass F m, lModule {A} r = L₀ := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let Bub := (fun A => bubbleSet m A r) '' minpolyClass F m
  have : Fintype ↑Bub := Fintype.ofFinite ↑Bub
  have : Fintype { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } := Fintype.ofFinite _
  let g : ↑Bub → { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } := fun S =>
    ⟨lModule S.1 r, by
      obtain ⟨A, hA, hS⟩ := S.2; dsimp only at hS
      rw [← hS, lModule_bubbleSet_eq hm hr hA]; exact isAtom_lModule_singleton hm hr hA⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨S₁, A₁, hA₁, hS₁⟩ ⟨S₂, A₂, hA₂, hS₂⟩ heq
    dsimp only at hS₁ hS₂
    have hLeq : lModule {A₁} r = lModule {A₂} r :=
      (hS₁ ▸ lModule_bubbleSet_eq hm hr hA₁).symm.trans
        ((congrArg Subtype.val heq).trans (hS₂ ▸ lModule_bubbleSet_eq hm hr hA₂))
    exact Subtype.ext (hS₁ ▸ hS₂ ▸ (bubbleSet_eq_iff hm hr hA₁ hA₂).mpr hLeq)
  have hcard : Fintype.card ↑Bub =
      Fintype.card { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L } := by
    simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [ncard_bubbleSet_image hab hm hr, card_isAtom_ideal_fin_two, Nat.card_eq_fintype_card]
  obtain ⟨⟨S, A, hA, hS⟩, hSA⟩ :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩).2 ⟨L₀, hL₀⟩
  dsimp only at hS
  exact ⟨A, hA, (hS ▸ lModule_bubbleSet_eq hm hr hA).symm.trans (congrArg Subtype.val hSA)⟩

/-- For every minimal left ideal `L₀` of `M_2(F_q)` and `r ∈ {a, b}`, `bubbleOfLModule m r L₀`
is one of the `B`-sets `B(A, r)` (`A ∈ C(m)`). -/
theorem bubbleOfLModule_mem_bubbleSet_image [Finite F] {m : F[X]} {a b r : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    bubbleOfLModule m r L₀ ∈ (fun A => bubbleSet m A r) '' minpolyClass F m := by
  obtain ⟨A, hA, rfl⟩ := exists_mem_minpolyClass_lModule_eq hab hm hr hL₀
  exact ⟨A, hA, (bubbleOfLModule_lModule_singleton hm hr hA).symm⟩

/-- Over `F_q`, every `bubbleOfLModule m r L₀` (`IsAtom L₀`, `r ∈ {a, b}`) has size `q`. -/
theorem ncard_bubbleOfLModule [Fintype F] {m : F[X]} {a b r : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    (bubbleOfLModule m r L₀).ncard = Fintype.card F := by
  obtain ⟨A, hA, hEq⟩ := bubbleOfLModule_mem_bubbleSet_image hab hm hr hL₀
  rw [← hEq]; exact ncard_bubbleSet hab hm hr hA

/-- Explicit bijection between minimal left ideals of `M_2(F_q)` and `B`-sets `B(-, r)` of an
SQD class `C((X - a)(X - b))` (`r ∈ {a, b}`). -/
noncomputable def isAtomEquivBubbleImage [Finite F] {m : F[X]} {a b r : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b) :
    { L₀ : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L₀ } ≃
      ↑((fun A => bubbleSet m A r) '' minpolyClass F m) where
  toFun L₀ := ⟨bubbleOfLModule m r L₀.1, bubbleOfLModule_mem_bubbleSet_image hab hm hr L₀.2⟩
  invFun S := ⟨lModule S.1 r, by
    obtain ⟨A, hA, hS⟩ := S.2; dsimp only at hS
    rw [← hS, lModule_bubbleSet_eq hm hr hA]; exact isAtom_lModule_singleton hm hr hA⟩
  left_inv L₀ := by
    obtain ⟨A, hA, hLA⟩ := exists_mem_minpolyClass_lModule_eq hab hm hr L₀.2
    apply Subtype.ext; dsimp only
    rw [← hLA, bubbleOfLModule_lModule_singleton hm hr hA, lModule_bubbleSet_eq hm hr hA]
  right_inv S := by
    obtain ⟨A, hA, hS⟩ := S.2; apply Subtype.ext; dsimp only at hS ⊢
    rw [← hS, lModule_bubbleSet_eq hm hr hA, bubbleOfLModule_lModule_singleton hm hr hA]

private lemma natCard_powerset_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T } = 2 ^ T.ncard := by
  classical
  let e : { S : Set α // S ⊆ T } ≃ (↑T → Bool) :=
    { toFun := fun ⟨S, _⟩ x => if x.1 ∈ S then true else false
      invFun := fun f => ⟨{ a | ∃ ha : a ∈ T, f ⟨a, ha⟩ = true }, fun _ ⟨ha, _⟩ => ha⟩
      left_inv := fun ⟨S, hS⟩ => by
        ext a; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, h⟩ => by split_ifs at h with ha; exact ha,
          fun ha => ⟨hS ha, by simp [ha]⟩⟩
      right_inv := fun f => by
        ext x; dsimp only; split_ifs with hx
        · exact hx.2.symm
        · cases hval : f x
          · rfl
          · exact absurd ⟨x.2, hval⟩ hx }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_coe_set_eq]

private lemma natCard_nonempty_subsets_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T ∧ S.Nonempty } = 2 ^ T.ncard - 1 := by
  classical
  let e : { S : Set α // S ⊆ T } ≃ { S : Set α // S ⊆ T ∧ S.Nonempty } ⊕ Unit :=
    { toFun := fun ⟨S, hS⟩ => if h : S.Nonempty then .inl ⟨S, hS, h⟩ else .inr ()
      invFun := fun
        | .inl ⟨S, hS, _⟩ => ⟨S, hS⟩
        | .inr () => ⟨∅, Set.empty_subset _⟩
      left_inv := fun ⟨S, hS⟩ => by
        dsimp only; split_ifs with h
        · rfl
        · exact Subtype.ext (Set.not_nonempty_iff_eq_empty.mp h).symm
      right_inv := fun | .inl ⟨_, _, h⟩ => by simp [h] | .inr () => by simp }
  have hsum := Nat.card_congr e
  rw [natCard_powerset_eq, Nat.card_sum, Nat.card_unique (α := Unit)] at hsum
  omega

private lemma natCard_subsets_two_le_eq {α : Type*} [Finite α] (T : Set α) :
    Nat.card { S : Set α // S ⊆ T ∧ 2 ≤ S.ncard } = 2 ^ T.ncard - T.ncard - 1 := by
  classical
  let e : { S : Set α // S ⊆ T ∧ S.Nonempty } ≃
      { S : Set α // S ⊆ T ∧ 2 ≤ S.ncard } ⊕ ↑T :=
    { toFun := fun ⟨S, hS, hne⟩ =>
        if h2 : 2 ≤ S.ncard then .inl ⟨S, hS, h2⟩
        else
          have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
          have h1 : S.ncard = 1 := by omega
          .inr ⟨(Set.ncard_eq_one.mp h1).choose, hS (Eq.mpr (congrArg (_ ∈ ·)
            (Set.ncard_eq_one.mp h1).choose_spec) (Set.mem_singleton _))⟩
      invFun := fun
        | .inl ⟨S, hS, h2⟩ => ⟨S, hS, (Set.ncard_pos (Set.toFinite S)).mp (by omega)⟩
        | .inr ⟨x, hx⟩ => ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.singleton_nonempty x⟩
      left_inv := fun ⟨S, hS, hne⟩ => by
        dsimp only; split_ifs with h2
        · rfl
        · have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hne
          have h1 : S.ncard = 1 := by omega
          exact Subtype.ext (Set.ncard_eq_one.mp h1).choose_spec.symm
      right_inv := fun
        | .inl ⟨S, hS, h2⟩ => by simp [h2]
        | .inr ⟨x, hx⟩ => by
          dsimp only
          have h1 : ({x} : Set α).ncard = 1 := Set.ncard_singleton x
          split_ifs with h2
          · omega
          · congr 1; apply Subtype.ext
            exact Set.singleton_eq_singleton_iff.mp (Set.ncard_eq_one.mp h1).choose_spec.symm }
  have hsum := Nat.card_congr e
  rw [natCard_nonempty_subsets_eq, Nat.card_sum, Nat.card_coe_set_eq] at hsum
  omega

private lemma lModule_eq_isAtom_iff_subset_bubbleOfLModule_of_mem {a b r : F}
    (hr : r = a ∨ r = b) {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀)
    {T : Set (Matrix (Fin 2) (Fin 2) F)} (hT : T ⊆ minpolyClass F ((X - C a) * (X - C b))) :
    lModule T r = L₀ ↔ T ⊆ bubbleOfLModule ((X - C a) * (X - C b)) r L₀ ∧ T.Nonempty := by
  constructor
  · intro hEq
    have hne : T.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
      rw [lModule_empty] at hEq; exact not_isAtom_top_ideal (hEq ▸ hL₀)
    refine ⟨fun B hBT => ⟨hT hBT, ?_⟩, hne⟩
    have hAt : IsAtom (lModule {B} r) := isAtom_lModule_singleton rfl hr (hT hBT)
    have hle : lModule T r ≤ lModule {B} r := fun α hα =>
      mem_lModule_iff.mpr fun C hC => hC ▸ mem_lModule_iff.mp hα B hBT
    exact ((hAt.le_iff.mp (hEq ▸ hle)).resolve_left hL₀.1).symm
  · rintro ⟨hsub, A, hAT⟩
    have hA : lModule {A} r = L₀ := (hsub hAT).2
    ext α
    simp only [mem_lModule_iff]
    refine ⟨fun hα => ?_, fun hαL B hBT => ?_⟩
    · have hαA : α ∈ lModule {A} r := mem_lModule_iff.mpr fun B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hα A hAT
      exact hA ▸ hαA
    · exact mem_lModule_iff.mp (((hsub hBT).2.symm ▸ hαL) : α ∈ lModule {B} r) B rfl

/-- For a minimal left ideal `L₀` and `T ⊆ C((X - a)(X - b))`, `L(T, a) = L₀` iff `T` is a
nonempty subset of `bubbleOfLModule ((X - C a) * (X - C b)) a L₀`. -/
theorem lModule_eq_isAtom_iff_subset_bubbleOfLModule {a b : F}
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀)
    {T : Set (Matrix (Fin 2) (Fin 2) F)} (hT : T ⊆ minpolyClass F ((X - C a) * (X - C b))) :
    lModule T a = L₀ ↔ T ⊆ bubbleOfLModule ((X - C a) * (X - C b)) a L₀ ∧ T.Nonempty :=
  lModule_eq_isAtom_iff_subset_bubbleOfLModule_of_mem (.inl rfl) hL₀ hT

/-- Symmetric form of `lModule_eq_isAtom_iff_subset_bubbleOfLModule` at `b`. -/
theorem lModule_eq_isAtom_iff_subset_bubbleOfLModule_snd {a b : F}
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀)
    {T : Set (Matrix (Fin 2) (Fin 2) F)} (hT : T ⊆ minpolyClass F ((X - C a) * (X - C b))) :
    lModule T b = L₀ ↔ T ⊆ bubbleOfLModule ((X - C a) * (X - C b)) b L₀ ∧ T.Nonempty :=
  lModule_eq_isAtom_iff_subset_bubbleOfLModule_of_mem (.inr rfl) hL₀ hT

private lemma natCard_subsets_lModule_eq_isAtom_of_mem [Fintype F] {a b r : F} (hab : a ≠ b)
    (hr : r = a ∨ r = b) {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T r = L₀ } =
      2 ^ Fintype.card F - 1 := by
  let B₀ := bubbleOfLModule ((X - C a) * (X - C b)) r L₀
  have hB₀sub : B₀ ⊆ minpolyClass F ((X - C a) * (X - C b)) :=
    bubbleOfLModule_subset_minpolyClass _ r L₀
  let e : { T : Set (Matrix (Fin 2) (Fin 2) F) //
        T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T r = L₀ } ≃
      { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ B₀ ∧ T.Nonempty } :=
    { toFun := fun ⟨T, hT, hEq⟩ =>
        ⟨T, (lModule_eq_isAtom_iff_subset_bubbleOfLModule_of_mem hr hL₀ hT).mp hEq⟩
      invFun := fun ⟨T, hTB, hne⟩ =>
        ⟨T, hTB.trans hB₀sub, (lModule_eq_isAtom_iff_subset_bubbleOfLModule_of_mem hr hL₀
          (hTB.trans hB₀sub)).mpr ⟨hTB, hne⟩⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr e, natCard_nonempty_subsets_eq, ncard_bubbleOfLModule hab rfl hr hL₀]

/-- Over `F_q`, `C((X - a)(X - b))` (`a ≠ b`) has `2 ^ q - 1` subsets `T` with `L(T, a) = L₀`. -/
theorem natCard_subsets_lModule_fst_eq_isAtom [Fintype F] {a b : F} (hab : a ≠ b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = L₀ } =
      2 ^ Fintype.card F - 1 :=
  natCard_subsets_lModule_eq_isAtom_of_mem hab (.inl rfl) hL₀

/-- Symmetric form: `C((X - a)(X - b))` has `2 ^ q - 1` subsets `T` with `L(T, b) = L₀`. -/
theorem natCard_subsets_lModule_snd_eq_isAtom [Fintype F] {a b : F} (hab : a ≠ b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T b = L₀ } =
      2 ^ Fintype.card F - 1 :=
  natCard_subsets_lModule_eq_isAtom_of_mem hab (.inr rfl) hL₀

/-- Over `F_q`, `C((X - a)(X - b))` (`a ≠ b`) has `2 ^ q - q - 1` subsets `T` with
`L(T, a) = ⊥` and `L(T, b) = L₀` (`IsAtom L₀`). -/
theorem natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom [Fintype F] {a b : F} (hab : a ≠ b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b = L₀ } =
      2 ^ Fintype.card F - Fintype.card F - 1 := by
  let B₀ := bubbleOfLModule ((X - C a) * (X - C b)) b L₀
  have hB₀sub : B₀ ⊆ minpolyClass F ((X - C a) * (X - C b)) :=
    bubbleOfLModule_subset_minpolyClass _ b L₀
  obtain ⟨A, hA, hB₀eq⟩ := bubbleOfLModule_mem_bubbleSet_image hab rfl (.inr rfl) hL₀
  dsimp only at hB₀eq
  let e : { T : Set (Matrix (Fin 2) (Fin 2) F) //
        T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b = L₀ } ≃
      { T : Set (Matrix (Fin 2) (Fin 2) F) // T ⊆ B₀ ∧ 2 ≤ T.ncard } :=
    { toFun := fun ⟨T, hT, hLa, hLb⟩ => by
        obtain ⟨hsub, hne⟩ := (lModule_eq_isAtom_iff_subset_bubbleOfLModule_snd hL₀ hT).mp hLb
        refine ⟨T, hsub, ?_⟩
        by_contra! hlt
        have hpos : 0 < T.ncard := (Set.ncard_pos (Set.toFinite T)).mpr hne
        exact (lModule_ne_bot_of_ncard_eq_one rfl hT (by omega)).1 hLa
      invFun := fun ⟨T, hTB, h2⟩ =>
        ⟨T, hTB.trans hB₀sub,
          lModule_other_eq_bot_of_subset_bubbleSet_snd hab rfl hA (hB₀eq ▸ hTB) h2,
          (lModule_eq_isAtom_iff_subset_bubbleOfLModule_snd hL₀ (hTB.trans hB₀sub)).mpr
            ⟨hTB, (Set.ncard_pos (Set.toFinite T)).mp (by omega)⟩⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Nat.card_congr e, natCard_subsets_two_le_eq, ncard_bubbleOfLModule hab rfl (.inr rfl) hL₀]

/-- Symmetric form: `C((X - a)(X - b))` has `2 ^ q - q - 1` subsets `T` with `L(T, b) = ⊥` and
`L(T, a) = L₀` (`IsAtom L₀`). -/
theorem natCard_subsets_lModule_snd_eq_bot_fst_eq_isAtom [Fintype F] {a b : F} (hab : a ≠ b)
    {L₀ : Ideal (Matrix (Fin 2) (Fin 2) F)} (hL₀ : IsAtom L₀) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T b = ⊥ ∧ lModule T a = L₀ } =
      2 ^ Fintype.card F - Fintype.card F - 1 := by
  simpa [mul_comm] using
    natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom (F := F) hab.symm hL₀

/-- Part `(4)` of `Lemma \ref{L-module lem 3}`: `C((X - a)(X - b))` contains
`(q + 1) * (2 ^ q - q - 1)` subsets `T` such that `L(T, a) = ⊥` and `L(T, b) ≠ ⊥`. -/
theorem natCard_subsets_lModule_fst_eq_bot_snd_ne_bot [Fintype F] {a b : F} (hab : a ≠ b) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b ≠ ⊥ } =
      (Fintype.card F + 1) * (2 ^ Fintype.card F - Fintype.card F - 1) := by
  classical
  let e : { T : Set (Matrix (Fin 2) (Fin 2) F) //
        T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b ≠ ⊥ } ≃
      Σ L₀ : { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L },
        { T : Set (Matrix (Fin 2) (Fin 2) F) //
          T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b = L₀.1 } :=
    { toFun := fun ⟨T, hT, hLa, hLb⟩ =>
        ⟨⟨lModule T b, isAtom_lModule_of_ne_bot rfl (.inr rfl) hT
          (lModule_eq_bot_nonempty hLa) hLb⟩, ⟨T, hT, hLa, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.symm ▸ p.1.2.1⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := by
        rintro ⟨⟨L₀, hL₀⟩, ⟨T, hT, hLa, hLb⟩⟩
        dsimp only at hLb ⊢; subst hLb; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hterm : ∀ L₀ : { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L },
      Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
        T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T a = ⊥ ∧ lModule T b = L₀.1 } =
        2 ^ Fintype.card F - Fintype.card F - 1 := fun L₀ =>
    natCard_subsets_lModule_fst_eq_bot_snd_eq_isAtom hab L₀.2
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_isAtom_ideal_fin_two]

/-- Part `(4)` of `Lemma \ref{L-module lem 3}` (symmetric form): `C((X - a)(X - b))` contains
`(q + 1) * (2 ^ q - q - 1)` subsets `T` such that `L(T, b) = ⊥` and `L(T, a) ≠ ⊥`. -/
theorem natCard_subsets_lModule_snd_eq_bot_fst_ne_bot [Fintype F] {a b : F} (hab : a ≠ b) :
    Nat.card { T : Set (Matrix (Fin 2) (Fin 2) F) //
      T ⊆ minpolyClass F ((X - C a) * (X - C b)) ∧ lModule T b = ⊥ ∧ lModule T a ≠ ⊥ } =
      (Fintype.card F + 1) * (2 ^ Fintype.card F - Fintype.card F - 1) := by
  simpa [mul_comm] using natCard_subsets_lModule_fst_eq_bot_snd_ne_bot (F := F) hab.symm

/-- Over `F_q`, there are `(q + 1)^2 - (q + 1)` ordered pairs of distinct minimal left ideals of
`M_2(F_q)`. -/
theorem natCard_isAtom_pair_ne [Fintype F] :
    Nat.card { p : { L₁ : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L₁ } ×
        { L₂ : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L₂ } // p.1.1 ≠ p.2.1 } =
      (Fintype.card F + 1) ^ 2 - (Fintype.card F + 1) := by
  classical
  let Atom := { L : Ideal (Matrix (Fin 2) (Fin 2) F) // IsAtom L }
  let e : Atom × Atom ≃ { p : Atom × Atom // p.1.1 ≠ p.2.1 } ⊕ Atom :=
    { toFun := fun ⟨L₁, L₂⟩ => if h : L₁.1 ≠ L₂.1 then .inl ⟨(L₁, L₂), h⟩ else .inr L₁
      invFun := Sum.elim Subtype.val (fun L => (L, L))
      left_inv := fun ⟨L₁, L₂⟩ => by
        dsimp only; split_ifs with h
        · rfl
        · rw [not_ne_iff] at h; exact Prod.ext rfl (Subtype.ext h)
      right_inv := fun | .inl ⟨p, hp⟩ => by simp [hp] | .inr L => by simp }
  have hsum := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_sum, card_isAtom_ideal_fin_two, Nat.card_eq_fintype_card,
    ← sq] at hsum
  rw [hsum, Nat.add_sub_cancel]

end LModuleCounts

end Papers.arxiv_2405_04106
