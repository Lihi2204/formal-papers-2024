module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_18932.GradedPoset

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Sort
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Top Chains, Chow Polynomials, and the Chain Reflection Bridge

This module formalizes chains $\mathcal{C} = \{\mathcal{C}_1 < \dots < \mathcal{C}_{k+1}\}$
ending in $\mathcal{C}_{k+1} = \hat{1}$, chain Poincaré and reduced characteristic products, the
Chow and augmented Chow polynomials (`Definition 2.1` of `arXiv:2406.18932`), order-isomorphism
invariance, and the polynomial reflection bridge linking `chainReducedChi` to `chainPoin`.

## Main declarations

- `Papers.«arxiv-2406.18932».TopChain`, `Papers.«arxiv-2406.18932».TopChain.toList`,
  `Papers.«arxiv-2406.18932».TopChain.minElem`, `Papers.«arxiv-2406.18932».TopChain.rankSet`,
  `Papers.«arxiv-2406.18932».TopChain.chainPoin`,
  `Papers.«arxiv-2406.18932».TopChain.chainReducedChi`: chains ending in `⊤`, their canonical
  strictly increasing enumerations, minimum element, relative rank set, and chain polynomial
  products.
- `Papers.«arxiv-2406.18932».TopChain.one_sub_X_pow_mul_reflect_chainReducedChi`,
  `Papers.«arxiv-2406.18932».TopChain.reflect_X_pow_mul_chainReducedChi`: the chain-level
  reflection bridge connecting `chainReducedChi` to `chainPoin.comp (-X)`.
- `Papers.«arxiv-2406.18932».chowPoly`, `Papers.«arxiv-2406.18932».augChowPoly`: Chow and
  augmented Chow polynomials of finite graded bounded posets, with degree bounds and `OrderIso`
  invariance.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:evaluation}`):

- Lines 284--297 (`\Poin_{P,\cC}`, `\redChi_{P,\cC}`): `TopChain`, `TopChain.chainPoin`,
  `TopChain.chainReducedChi`.
- Definition 2.1 (`\label{def:Chow}`, lines 304--319): `chowPoly`, `augChowPoly`.
- Lines 503--528 (chain reflection algebra):
  `TopChain.one_sub_X_pow_mul_reflect_chainReducedChi`,
  `TopChain.reflect_X_pow_mul_chainReducedChi`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Chains Ending at `⊤` and Chain Polynomial Products -/

/-- Non-empty chain $\mathcal{C} = \{\mathcal{C}_1 < \dots < \mathcal{C}_{k+1}\}$ in a poset `P`
with top element `⊤`, ending in $\mathcal{C}_{k+1} = \top$. -/
@[expose] def TopChain (P : Type*) [PartialOrder P] [OrderTop P] : Type _ :=
  {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ ⊤ ∈ C}

/-- Extensionality for `TopChain P`. -/
@[ext]
theorem TopChain.ext {P : Type*} [PartialOrder P] [OrderTop P] {C₁ C₂ : TopChain P}
    (h : C₁.1 = C₂.1) : C₁ = C₂ :=
  Subtype.ext h

/-- Decidable equality on `TopChain P`. -/
instance instDecidableEqTopChain {P : Type*} [PartialOrder P] [OrderTop P] [DecidableEq P] :
    DecidableEq (TopChain P) :=
  inferInstanceAs (DecidableEq {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ ⊤ ∈ C})

/-- Finiteness of `TopChain P` when `P` is finite. -/
instance instFiniteTopChain {P : Type*} [PartialOrder P] [OrderTop P] [Finite P] :
    Finite (TopChain P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  exact Subtype.finite

namespace TopChain

private theorem list_eq_of_pairwise_lt {P : Type*} [PartialOrder P] {l₁ l₂ : List P}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have : b ∈ ([] : List P) := (hmem b).mpr List.mem_cons_self
      exact absurd this List.not_mem_nil
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have : a ∈ ([] : List P) := (hmem a).mp List.mem_cons_self
      exact absurd this List.not_mem_nil
    | cons b t₂ =>
      obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.mp h₂
      have ha_in : a ∈ b :: t₂ := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: t₁ := (hmem b).mpr List.mem_cons_self
      have hab : a ≤ b := (List.mem_cons.mp hb_in).elim (· ▸ le_rfl) fun hb' ↦ (ha_lt b hb').le
      have hba : b ≤ a := (List.mem_cons.mp ha_in).elim (· ▸ le_rfl) fun ha' ↦ (hb_lt a ha').le
      have heq : a = b := le_antisymm hab hba
      subst heq
      have ha_not1 : a ∉ t₁ := fun ha ↦ (ha_lt a ha).false
      have ha_not2 : a ∉ t₂ := fun ha ↦ (hb_lt a ha).false
      congr 1
      refine ih ht₁ ht₂ fun x ↦ ?_
      by_cases hx : x = a
      · subst hx; simp [ha_not1, ha_not2]
      · have := hmem x; simpa [List.mem_cons, hx] using this

private lemma pairwise_lt_of_le_nodup {α : Type*} [PartialOrder α] :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => .nil
  | a :: t, hle, hnd => by
    obtain ⟨ha_le, ht_le⟩ := List.pairwise_cons.mp hle
    obtain ⟨ha_mem, ht_nd⟩ := List.nodup_cons.mp hnd
    exact List.pairwise_cons.mpr ⟨fun b hb ↦
      lt_of_le_of_ne (ha_le b hb) fun hba ↦ ha_mem (hba ▸ hb),
      pairwise_lt_of_le_nodup ht_le ht_nd⟩

section OrderTopOnly

variable {P Q : Type*} [PartialOrder P] [OrderTop P] [PartialOrder Q] [OrderTop Q]

/-- Strictly increasing list of elements of a `TopChain P`, ending in `⊤`. -/
noncomputable def toList (C : TopChain P) : List P :=
  let _ : Std.Total ((· ≤ ·) : C.1 → C.1 → Prop) := ⟨fun a b ↦ C.2.1.total a.2 b.2⟩
  let _ : DecidableRel ((· ≤ ·) : C.1 → C.1 → Prop) := Classical.decRel _
  ((Finset.univ : Finset C.1).sort (· ≤ ·)).map Subtype.val

/-- Membership in `C.toList` agrees with membership in `C.1`. -/
@[simp]
theorem mem_toList {C : TopChain P} {x : P} : x ∈ C.toList ↔ x ∈ C.1 := by
  let _ : Std.Total ((· ≤ ·) : C.1 → C.1 → Prop) := ⟨fun a b ↦ C.2.1.total a.2 b.2⟩
  let _ : DecidableRel ((· ≤ ·) : C.1 → C.1 → Prop) := Classical.decRel _
  dsimp only [toList]
  rw [List.mem_map]
  refine ⟨fun ⟨a, _, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ?_⟩
  exact ⟨⟨x, hx⟩, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩

/-- `C.toList` is pairwise strictly increasing. -/
theorem pairwise_lt_toList (C : TopChain P) : C.toList.Pairwise (· < ·) := by
  let _ : Std.Total ((· ≤ ·) : C.1 → C.1 → Prop) := ⟨fun a b ↦ C.2.1.total a.2 b.2⟩
  let _ : DecidableRel ((· ≤ ·) : C.1 → C.1 → Prop) := Classical.decRel _
  dsimp only [toList]
  have hle : ((Finset.univ : Finset C.1).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort univ (· ≤ ·)
  have hnd : ((Finset.univ : Finset C.1).sort (· ≤ ·)).Nodup :=
    Finset.sort_nodup univ (· ≤ ·)
  exact List.pairwise_map.mpr ((pairwise_lt_of_le_nodup hle hnd).imp fun {a b} hab ↦ hab)

/-- Length of `C.toList` equals `C.1.card`. -/
@[simp]
theorem length_toList (C : TopChain P) : C.toList.length = C.1.card := by
  let _ : Std.Total ((· ≤ ·) : C.1 → C.1 → Prop) := ⟨fun a b ↦ C.2.1.total a.2 b.2⟩
  let _ : DecidableRel ((· ≤ ·) : C.1 → C.1 → Prop) := Classical.decRel _
  dsimp only [toList]
  rw [List.length_map, Finset.length_sort, Finset.card_univ, Fintype.card_coe]

/-- `C.toList` is non-empty. -/
theorem toList_ne_nil (C : TopChain P) : C.toList ≠ [] := by
  intro h
  have hmem : (⊤ : P) ∈ C.toList := mem_toList.mpr C.2.2
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-- The last element of `C.toList` is `⊤`. -/
@[simp]
theorem getLast_toList (C : TopChain P) : C.toList.getLast C.toList_ne_nil = ⊤ := by
  have hmem : (⊤ : P) ∈ C.toList := mem_toList.mpr C.2.2
  refine le_antisymm le_top ?_
  by_contra hlt
  have hne : (⊤ : P) ≠ C.toList.getLast C.toList_ne_nil := fun heq ↦ hlt (heq ▸ le_rfl)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hpw := C.pairwise_lt_toList
  rw [hl] at hpw
  have hgl_eq : C.toList.getLast C.toList_ne_nil =
      (l₁ ++ ⊤ :: l₂).getLast (by simp) := by
    simp only [hl]
  cases l₂ with
  | nil =>
    have hlast : (l₁ ++ [⊤]).getLast (by simp) = ⊤ := by simp
    rw [hlast] at hgl_eq
    exact hne hgl_eq.symm
  | cons z t =>
    have hgt : (⊤ : P) < C.toList.getLast C.toList_ne_nil := by
      have hp := (List.pairwise_append.mp hpw).2.1
      rw [hgl_eq, List.getLast_append_of_ne_nil _ (by simp)]
      exact (List.pairwise_cons.mp hp).1 _ (List.getLast_mem _)
    exact not_le_of_gt hgt le_top

/-- Minimum element $\mathcal{C}_1$ of a chain `C : TopChain P`. -/
noncomputable def minElem (C : TopChain P) : P :=
  C.toList.head C.toList_ne_nil

/-- `C.minElem` belongs to `C.1`. -/
theorem minElem_mem (C : TopChain P) : C.minElem ∈ C.1 :=
  mem_toList.mp (List.head_mem C.toList_ne_nil)

/-- Every element of `C.1` is at least `C.minElem`. -/
theorem minElem_le (C : TopChain P) {x : P} (hx : x ∈ C.1) : C.minElem ≤ x := by
  have hx_mem : x ∈ C.toList := mem_toList.mpr hx
  cases h : C.toList with
  | nil => exact absurd h C.toList_ne_nil
  | cons a t =>
    have ha : C.minElem = a := by simp [minElem, h]
    rw [ha]
    rw [h] at hx_mem
    rcases List.mem_cons.mp hx_mem with rfl | hxt
    · exact le_rfl
    · have hpw := C.pairwise_lt_toList
      rw [h, List.pairwise_cons] at hpw
      exact (hpw.1 x hxt).le

/-- `C.minElem = ⊥` iff `⊥ ∈ C.1` when `P` has a bottom element. -/
theorem minElem_eq_bot_iff [OrderBot P] (C : TopChain P) : C.minElem = ⊥ ↔ ⊥ ∈ C.1 :=
  ⟨fun h ↦ h ▸ C.minElem_mem, fun h ↦ le_antisymm (C.minElem_le h) bot_le⟩

/-- `C.minElem = ⊤` iff `C.1 = {⊤}`. -/
theorem minElem_eq_top_iff (C : TopChain P) : C.minElem = ⊤ ↔ C.1 = {⊤} := by
  refine ⟨fun h ↦ Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ C.2.2⟩,
    fun h ↦ le_antisymm le_top ?_⟩
  · exact Finset.mem_singleton.mpr (le_antisymm le_top (h ▸ C.minElem_le hx))
  · have hm := C.minElem_mem
    rw [h, Finset.mem_singleton] at hm
    rw [hm]

/-- Image of a `TopChain P` under an order isomorphism `e : P ≃o Q`. -/
noncomputable def mapOrderIso (e : P ≃o Q) (C : TopChain P) : TopChain Q :=
  let _ : DecidableEq Q := Classical.decEq Q
  ⟨C.1.image e, fun x hx y hy _ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (C.2.1.total ha hb).elim (fun h ↦ Or.inl (e.monotone h))
      fun h ↦ Or.inr (e.monotone h),
    Finset.mem_image.mpr ⟨⊤, C.2.2, e.map_top⟩⟩

/-- Order-isomorphism induced equivalence `TopChain P ≃ TopChain Q`. -/
noncomputable def orderIsoEquiv (e : P ≃o Q) : TopChain P ≃ TopChain Q where
  toFun := mapOrderIso e
  invFun := mapOrderIso e.symm
  left_inv C := TopChain.ext (by
    classical
    ext x
    simp only [mapOrderIso]
    rw [Finset.mem_image]
    refine ⟨fun ⟨y, hy, hx⟩ ↦ ?_, fun hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩⟩
    · rw [Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [e.symm_apply_apply] at hx
      exact hx ▸ hz
    · rw [Finset.mem_image]
      exact ⟨x, hx, rfl⟩)
  right_inv C := TopChain.ext (by
    classical
    ext y
    simp only [mapOrderIso]
    rw [Finset.mem_image]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rw [Finset.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [e.apply_symm_apply] at hy
      exact hy ▸ hz
    · rw [Finset.mem_image]
      exact ⟨y, hy, rfl⟩)

/-- `toList` commutes with `orderIsoEquiv`. -/
theorem toList_orderIsoEquiv (e : P ≃o Q) (C : TopChain P) :
    (orderIsoEquiv e C).toList = C.toList.map e := by
  refine list_eq_of_pairwise_lt (pairwise_lt_toList _) ?_ ?_
  · exact List.pairwise_map.mpr (C.pairwise_lt_toList.imp fun h ↦ e.strictMono h)
  · intro y
    classical
    rw [mem_toList, orderIsoEquiv, Equiv.coe_fn_mk, mapOrderIso]
    dsimp only
    rw [Finset.mem_image, List.mem_map]
    simp only [mem_toList]

/-- `minElem` commutes with `orderIsoEquiv`. -/
@[simp]
theorem minElem_orderIsoEquiv (e : P ≃o Q) (C : TopChain P) :
    (orderIsoEquiv e C).minElem = e C.minElem := by
  simp [minElem, toList_orderIsoEquiv, List.head_map]

/-- When `C.1 = {⊤}`, `C.toList = [⊤]`. -/
theorem toList_of_eq_singleton_top {C : TopChain P} (h : C.1 = {⊤}) :
    C.toList = [⊤] := by
  refine list_eq_of_pairwise_lt C.pairwise_lt_toList (List.pairwise_singleton _ _) fun x ↦ ?_
  rw [mem_toList, h, Finset.mem_singleton, List.mem_singleton]

/-- When `C.minElem = ⊤`, `C.toList = [⊤]`. -/
theorem toList_of_minElem_eq_top {C : TopChain P} (h : C.minElem = ⊤) :
    C.toList = [⊤] :=
  toList_of_eq_singleton_top ((minElem_eq_top_iff C).mp h)

/-- Removing `C.minElem` from a chain `C : TopChain P` with `C.minElem ≠ ⊤`. -/
noncomputable def eraseMin [DecidableEq P] (C : TopChain P) (h : C.minElem ≠ ⊤) : TopChain P :=
  ⟨C.1.erase C.minElem,
    C.2.1.mono (Finset.erase_subset _ _),
    Finset.mem_erase.mpr ⟨h.symm, C.2.2⟩⟩

/-- Underlying finset of `C.eraseMin h`. -/
@[simp]
theorem coe_eraseMin [DecidableEq P] (C : TopChain P) (h : C.minElem ≠ ⊤) :
    (C.eraseMin h).1 = C.1.erase C.minElem := by
  rw [eraseMin]

/-- Every element of `(C.eraseMin h).1` is strictly greater than `C.minElem`. -/
theorem minElem_lt_of_mem_eraseMin [DecidableEq P] {C : TopChain P} (h : C.minElem ≠ ⊤)
    {x : P} (hx : x ∈ (C.eraseMin h).1) : C.minElem < x := by
  rw [coe_eraseMin] at hx
  have hx' := Finset.mem_erase.mp hx
  exact lt_of_le_of_ne (C.minElem_le hx'.2) hx'.1.symm

/-- When `C.minElem ≠ ⊤`, `C.minElem < (C.eraseMin h).minElem`. -/
theorem minElem_lt_minElem_eraseMin [DecidableEq P] (C : TopChain P) (h : C.minElem ≠ ⊤) :
    C.minElem < (C.eraseMin h).minElem :=
  minElem_lt_of_mem_eraseMin h (C.eraseMin h).minElem_mem

/-- Prepending an element `u < C.minElem` to a chain `C : TopChain P`. -/
noncomputable def insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    TopChain P :=
  ⟨insert u C.1,
    fun x hx y hy hxy ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact Or.inl (hu.le.trans (C.minElem_le hy'))
      · exact Or.inr (hu.le.trans (C.minElem_le hx'))
      · exact C.2.1 hx' hy' hxy,
    Finset.mem_insert_of_mem C.2.2⟩

/-- Underlying finset of `insertBelow u C hu`. -/
@[simp]
theorem coe_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).1 = insert u C.1 := by
  rw [insertBelow]

/-- `toList` of `insertBelow u C hu` is `u :: C.toList`. -/
theorem toList_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).toList = u :: C.toList := by
  refine list_eq_of_pairwise_lt (pairwise_lt_toList _) ?_ fun x ↦ ?_
  · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, C.pairwise_lt_toList⟩
    exact hu.trans_le (C.minElem_le (mem_toList.mp hy))
  · simp only [mem_toList, List.mem_cons, coe_insertBelow, Finset.mem_insert]

/-- Minimum element of `insertBelow u C hu` is `u`. -/
@[simp]
theorem minElem_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).minElem = u := by
  simp [minElem, toList_insertBelow]

/-- `eraseMin` followed by `insertBelow` recovers `C`. -/
@[simp]
theorem insertBelow_eraseMin [DecidableEq P] (C : TopChain P) (h : C.minElem ≠ ⊤) :
    insertBelow C.minElem (C.eraseMin h) (C.minElem_lt_minElem_eraseMin h) = C := by
  apply TopChain.ext
  rw [coe_insertBelow, coe_eraseMin]
  exact Finset.insert_erase C.minElem_mem

/-- `insertBelow` followed by `eraseMin` recovers `C`. -/
@[simp]
theorem eraseMin_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).eraseMin (ne_of_lt (by simpa using hu.trans_le le_top)) = C := by
  apply TopChain.ext
  have hu_notMem : u ∉ C.1 := fun hm ↦ not_lt_of_ge (C.minElem_le hm) hu
  rw [coe_eraseMin, coe_insertBelow, minElem_insertBelow]
  exact Finset.erase_insert hu_notMem

end OrderTopOnly

private noncomputable def pairProd {P : Type*} (f : P → P → ℤ[X]) : List P → ℤ[X]
  | a :: b :: t => f a b * pairProd f (b :: t)
  | _ => 1

private lemma pairProd_cons_of_ne_nil {P : Type*} (f : P → P → ℤ[X]) (u : P) :
    ∀ (l : List P) (hl : l ≠ []), pairProd f (u :: l) = f u (l.head hl) * pairProd f l
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

private lemma pairProd_map_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    (fP : P → P → ℤ[X]) (fQ : Q → Q → ℤ[X])
    (hf : ∀ u v : P, fQ (e u) (e v) = fP u v) :
    ∀ l : List P, pairProd fQ (l.map e) = pairProd fP l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, pairProd]
    rw [hf a b]
    congr 1
    exact pairProd_map_orderIso e fP fQ hf (b :: t)

private lemma length_sub_one_le_grade_sub {P : Type*} [PartialOrder P] [GradeOrder ℕ P] :
    ∀ (l : List P) (hl : l ≠ []) (_ : l.Pairwise (· < ·)),
      l.length - 1 ≤ grade ℕ (l.getLast hl) - grade ℕ (l.head hl)
  | [], h, _ => absurd rfl h
  | [_], _, _ => by simp
  | x :: y :: ys, _, hpw => by
    obtain ⟨hxy_all, hyt⟩ := List.pairwise_cons.mp hpw
    have hxy : x < y := hxy_all y List.mem_cons_self
    have ih := length_sub_one_le_grade_sub (y :: ys) (by simp) hyt
    have hy_last : grade ℕ y ≤ grade ℕ ((y :: ys).getLast (by simp)) := by
      rcases List.mem_cons.mp (List.getLast_mem (l := y :: ys) (by simp)) with heq | hmem
      · rw [heq]
      · exact (grade_strictMono ((List.pairwise_cons.mp hyt).1 _ hmem)).le
    have hgx : grade ℕ x < grade ℕ y := grade_strictMono hxy
    rw [List.getLast_cons (by simp)]
    simp only [List.length_cons, List.head_cons, Nat.add_sub_cancel] at ih ⊢
    omega

section RankSet

variable {P Q : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
variable [PartialOrder Q] [BoundedOrder Q] [GradeOrder ℕ Q]

/-- Relative rank set $\{\mathrm{rank}(\mathcal{C}_1), \dots, \mathrm{rank}(\mathcal{C}_k)\}$
of a chain $\mathcal{C} = \{\mathcal{C}_1 < \dots < \mathcal{C}_k < \top\}$. -/
noncomputable def rankSet (C : TopChain P) : Finset ℕ :=
  let _ : DecidableEq P := Classical.decEq P
  (C.1.erase ⊤).image relRank

/-- Membership in `C.rankSet`. -/
theorem mem_rankSet_iff {C : TopChain P} {k : ℕ} :
    k ∈ C.rankSet ↔ ∃ x ∈ C.1, x ≠ ⊤ ∧ relRank x = k := by
  classical
  dsimp only [rankSet]
  simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨x, ⟨hne, hx⟩, hr⟩ ↦ ⟨x, hx, hne, hr⟩, fun ⟨x, hx, hne, hr⟩ ↦ ⟨x, ⟨hne, hx⟩, hr⟩⟩

/-- Cardinality of `C.rankSet` equals `C.1.card - 1`. -/
@[simp]
theorem card_rankSet (C : TopChain P) : C.rankSet.card = C.1.card - 1 := by
  classical
  dsimp only [rankSet]
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_erase_of_mem C.2.2
  · intro a ha b hb hrank
    have ha' := Finset.mem_of_mem_erase ha
    have hb' := Finset.mem_of_mem_erase hb
    rcases C.2.1.total ha' hb' with h | h
    · exact eq_of_le_of_not_lt h fun hlt ↦ (relRank_strictMono hlt).ne hrank
    · exact (eq_of_le_of_not_lt h fun hlt ↦ (relRank_strictMono hlt).ne hrank.symm).symm

/-- Every rank in `C.rankSet` is strictly less than `totalRank P`. -/
theorem mem_rankSet_lt {C : TopChain P} {k : ℕ} (hk : k ∈ C.rankSet) : k < totalRank P := by
  obtain ⟨x, _, hxtop, rfl⟩ := mem_rankSet_iff.mp hk
  exact relRank_strictMono (lt_of_le_of_ne le_top hxtop)

/-- Order isomorphisms preserve `rankSet`. -/
@[simp]
theorem rankSet_orderIsoEquiv (e : P ≃o Q) (C : TopChain P) :
    (orderIsoEquiv e C).rankSet = C.rankSet := by
  ext k
  simp only [mem_rankSet_iff]
  refine ⟨fun ⟨y, hy, hytop, hr⟩ ↦ ?_, fun ⟨x, hx, hxtop, hr⟩ ↦ ?_⟩
  · have hy' : y ∈ (orderIsoEquiv e C).toList := mem_toList.mpr hy
    rw [toList_orderIsoEquiv, List.mem_map] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨x, mem_toList.mp hx, fun h ↦ hytop (h ▸ e.map_top), by simpa using hr⟩
  · have hx' : e x ∈ (orderIsoEquiv e C).toList := by
      rw [toList_orderIsoEquiv]
      exact List.mem_map_of_mem (mem_toList.mpr hx)
    refine ⟨e x, mem_toList.mp hx', fun h ↦ hxtop (e.injective ?_), by simpa using hr⟩
    exact h.trans e.map_top.symm

end RankSet

section GradedBounded

variable {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]
variable [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]

/-- Chain Poincaré polynomial $\mathrm{Poin}_{P,\mathcal{C}}(q) =
\prod_{i=1}^k \mathrm{Poin}_{[\mathcal{C}_i,\mathcal{C}_{i+1}]}(q)$. -/
noncomputable def chainPoin (C : TopChain P) : ℤ[X] :=
  pairProd intervalPoin C.toList

/-- Chain reduced characteristic polynomial $\overline{\chi}_{P,\mathcal{C}}(q) =
\prod_{i=1}^k \overline{\chi}_{[\mathcal{C}_i,\mathcal{C}_{i+1}]}(q)$. -/
noncomputable def chainReducedChi (C : TopChain P) : ℤ[X] :=
  pairProd intervalReducedChi C.toList

/-- Order isomorphisms preserve `chainPoin`. -/
@[simp]
theorem chainPoin_orderIsoEquiv (e : P ≃o Q) (C : TopChain P) :
    (orderIsoEquiv e C).chainPoin = C.chainPoin := by
  rw [chainPoin, chainPoin, toList_orderIsoEquiv]
  exact pairProd_map_orderIso e intervalPoin intervalPoin
    (fun u v ↦ orderIso_intervalPoin_map e u v) C.toList

/-- Order isomorphisms preserve `chainReducedChi`. -/
@[simp]
theorem chainReducedChi_orderIsoEquiv (e : P ≃o Q) (C : TopChain P) :
    (orderIsoEquiv e C).chainReducedChi = C.chainReducedChi := by
  rw [chainReducedChi, chainReducedChi, toList_orderIsoEquiv]
  exact pairProd_map_orderIso e intervalReducedChi intervalReducedChi
    (fun u v ↦ orderIso_intervalReducedChi_map e u v) C.toList

/-- `chainPoin` of any chain with `C.minElem = ⊤` (the singleton chain `{⊤}`) is `1`. -/
@[simp]
theorem chainPoin_of_minElem_eq_top {C : TopChain P} (h : C.minElem = ⊤) :
    C.chainPoin = 1 := by
  rw [chainPoin, toList_of_minElem_eq_top h]; rfl

/-- `chainReducedChi` of any chain with `C.minElem = ⊤` is `1`. -/
@[simp]
theorem chainReducedChi_of_minElem_eq_top {C : TopChain P} (h : C.minElem = ⊤) :
    C.chainReducedChi = 1 := by
  rw [chainReducedChi, toList_of_minElem_eq_top h]; rfl

/-- Splitting `chainPoin` on `insertBelow u C hu`. -/
theorem chainPoin_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).chainPoin = intervalPoin u C.minElem * C.chainPoin := by
  rw [chainPoin, chainPoin, toList_insertBelow]
  exact pairProd_cons_of_ne_nil intervalPoin u C.toList C.toList_ne_nil

/-- Splitting `chainReducedChi` on `insertBelow u C hu`. -/
theorem chainReducedChi_insertBelow [DecidableEq P] (u : P) (C : TopChain P) (hu : u < C.minElem) :
    (insertBelow u C hu).chainReducedChi = intervalReducedChi u C.minElem * C.chainReducedChi := by
  rw [chainReducedChi, chainReducedChi, toList_insertBelow]
  exact pairProd_cons_of_ne_nil intervalReducedChi u C.toList C.toList_ne_nil

omit [BoundedOrder P] in
private lemma natDegree_pairProd_intervalReducedChi_le :
    ∀ (l : List P) (hl : l ≠ []) (_ : l.Pairwise (· < ·)),
      (pairProd intervalReducedChi l).natDegree ≤
        grade ℕ (l.getLast hl) - grade ℕ (l.head hl) - (l.length - 1)
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [pairProd]
  | a :: b :: t, _, hpw => by
    obtain ⟨ha, hbt⟩ := List.pairwise_cons.mp hpw
    have hab : a < b := ha b List.mem_cons_self
    have ih := natDegree_pairProd_intervalReducedChi_le (b :: t) (by simp) hbt
    have hlen : t.length ≤ grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b := by
      simpa using length_sub_one_le_grade_sub (b :: t) (by simp) hbt
    have hgb_last : grade ℕ b ≤ grade ℕ ((b :: t).getLast (by simp)) := by
      rcases List.mem_cons.mp (List.getLast_mem (l := b :: t) (by simp)) with heq | hmem
      · rw [heq]
      · exact (grade_strictMono ((List.pairwise_cons.mp hbt).1 _ hmem)).le
    have hgab : grade ℕ a < grade ℕ b := grade_strictMono hab
    dsimp only [pairProd]
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_intervalReducedChi_le a b
    rw [List.getLast_cons (by simp)]
    simp only [List.length_cons, List.head_cons, Nat.add_sub_cancel] at ih ⊢
    omega

/-- Degree bound for `C.chainReducedChi`:
`(C.chainReducedChi).natDegree ≤ totalRank P - relRank C.minElem - (C.1.card - 1)`. -/
theorem natDegree_chainReducedChi_le (C : TopChain P) :
    C.chainReducedChi.natDegree ≤ totalRank P - relRank C.minElem - (C.1.card - 1) := by
  have h := natDegree_pairProd_intervalReducedChi_le C.toList C.toList_ne_nil C.pairwise_lt_toList
  rw [getLast_toList, length_toList] at h
  change C.chainReducedChi.natDegree ≤ grade ℕ (⊤ : P) - grade ℕ C.minElem - (C.1.card - 1) at h
  have hsub : totalRank P - relRank C.minElem = grade ℕ (⊤ : P) - grade ℕ C.minElem := by
    simpa [relRank_top] using relRank_sub_relRank (le_top : C.minElem ≤ ⊤)
  rwa [hsub]

omit [BoundedOrder P] in
private lemma pairProd_chain_bridge :
    ∀ (l : List P) (hl : l ≠ []) (_ : l.Pairwise (· < ·)),
      (1 - X) ^ (l.length - 1) *
          Polynomial.reflect (grade ℕ (l.getLast hl) - grade ℕ (l.head hl) - (l.length - 1))
            (pairProd intervalReducedChi l) =
        (pairProd intervalPoin l).comp (-X)
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [pairProd, reflect_one]
  | a :: b :: t, _, hpw => by
    obtain ⟨ha, hbt⟩ := List.pairwise_cons.mp hpw
    have hab : a < b := ha b List.mem_cons_self
    have ih := pairProd_chain_bridge (b :: t) (by simp) hbt
    have hlen : t.length ≤ grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b := by
      simpa using length_sub_one_le_grade_sub (b :: t) (by simp) hbt
    have hgb_last : grade ℕ b ≤ grade ℕ ((b :: t).getLast (by simp)) := by
      rcases List.mem_cons.mp (List.getLast_mem (l := b :: t) (by simp)) with heq | hmem
      · rw [heq]
      · exact (grade_strictMono ((List.pairwise_cons.mp hbt).1 _ hmem)).le
    have hgab : grade ℕ a < grade ℕ b := grade_strictMono hab
    have hdeg1 : (intervalReducedChi a b).natDegree ≤ grade ℕ b - grade ℕ a - 1 :=
      natDegree_intervalReducedChi_le a b
    have hdeg2 : (pairProd intervalReducedChi (b :: t)).natDegree ≤
        grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b - t.length := by
      simpa using natDegree_pairProd_intervalReducedChi_le (b :: t) (by simp) hbt
    have hsum_deg : grade ℕ ((b :: t).getLast (by simp)) - grade ℕ a - (t.length + 1) =
        (grade ℕ b - grade ℕ a - 1) +
          (grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b - t.length) := by
      omega
    dsimp only [pairProd]
    rw [List.getLast_cons (by simp), List.head_cons]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [hsum_deg, reflect_mul _ _ hdeg1 hdeg2, show t.length + 1 = 1 + t.length by omega,
      pow_add, pow_one, mul_assoc]
    have ih' :
        (1 - X) ^ t.length *
            Polynomial.reflect (grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b - t.length)
              (pairProd intervalReducedChi (b :: t)) =
          (pairProd intervalPoin (b :: t)).comp (-X) := by
      simpa using ih
    calc
      (1 - X) * ((1 - X) ^ t.length *
          (Polynomial.reflect (grade ℕ b - grade ℕ a - 1) (intervalReducedChi a b) *
            Polynomial.reflect (grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b - t.length)
              (pairProd intervalReducedChi (b :: t))))
        = ((1 - X) * Polynomial.reflect (grade ℕ b - grade ℕ a - 1) (intervalReducedChi a b)) *
            ((1 - X) ^ t.length *
              Polynomial.reflect (grade ℕ ((b :: t).getLast (by simp)) - grade ℕ b - t.length)
                (pairProd intervalReducedChi (b :: t))) := by ring
      _ = (intervalPoin a b).comp (-X) * (pairProd intervalPoin (b :: t)).comp (-X) := by
          rw [one_sub_X_mul_reflect_intervalReducedChi hab, ih']
      _ = (intervalPoin a b * pairProd intervalPoin (b :: t)).comp (-X) := by rw [mul_comp]

/-- Chain-level reflection identity: for every `C : TopChain P`,
`(1 - X) ^ (C.1.card - 1) *
  reflect (totalRank P - relRank C.minElem - (C.1.card - 1)) C.chainReducedChi =
  C.chainPoin.comp (-X)`. -/
theorem one_sub_X_pow_mul_reflect_chainReducedChi (C : TopChain P) :
    (1 - X) ^ (C.1.card - 1) *
        Polynomial.reflect (totalRank P - relRank C.minElem - (C.1.card - 1)) C.chainReducedChi =
      C.chainPoin.comp (-X) := by
  have h := pairProd_chain_bridge C.toList C.toList_ne_nil C.pairwise_lt_toList
  rw [getLast_toList, length_toList] at h
  have hsub : totalRank P - relRank C.minElem = grade ℕ (⊤ : P) - grade ℕ C.minElem := by
    simpa [relRank_top] using relRank_sub_relRank (le_top : C.minElem ≤ ⊤)
  change (1 - X) ^ (C.1.card - 1) *
      Polynomial.reflect (grade ℕ (⊤ : P) - grade ℕ C.minElem - (C.1.card - 1)) C.chainReducedChi =
    C.chainPoin.comp (-X) at h
  rwa [hsub]

/-- Reflecting `X ^ relRank C.minElem * C.chainReducedChi` at `totalRank P` pulls out
`X ^ (C.1.card - 1)`. -/
theorem reflect_X_pow_mul_chainReducedChi (C : TopChain P) :
    Polynomial.reflect (totalRank P) (X ^ relRank C.minElem * C.chainReducedChi) =
      X ^ (C.1.card - 1) *
        Polynomial.reflect (totalRank P - relRank C.minElem - (C.1.card - 1))
          C.chainReducedChi := by
  have hr_le : relRank C.minElem ≤ totalRank P := relRank_le_totalRank _
  have hlen : C.1.card - 1 ≤ totalRank P - relRank C.minElem := by
    have h1 := C.card_rankSet
    have h2 : C.rankSet ⊆ Finset.Ico (relRank C.minElem) (totalRank P) := fun k hk ↦ by
      obtain ⟨x, hx, hxtop, rfl⟩ := mem_rankSet_iff.mp hk
      exact Finset.mem_Ico.mpr
        ⟨relRank_mono (C.minElem_le hx), relRank_strictMono (lt_of_le_of_ne le_top hxtop)⟩
    have hcard := Finset.card_le_card h2
    rw [h1, Nat.card_Ico] at hcard
    exact hcard
  have hsplit : totalRank P =
      (relRank C.minElem + (C.1.card - 1)) +
        (totalRank P - relRank C.minElem - (C.1.card - 1)) := by omega
  have hXdeg : (X ^ relRank C.minElem : ℤ[X]).natDegree ≤ relRank C.minElem + (C.1.card - 1) :=
    (natDegree_X_pow_le _).trans (Nat.le_add_right _ _)
  rw [hsplit, reflect_mul _ _ hXdeg C.natDegree_chainReducedChi_le]
  congr 1
  · rw [reflect_monomial, revAt_le (Nat.le_add_right _ _)]
    have heq : relRank C.minElem + (C.1.card - 1) - relRank C.minElem = C.1.card - 1 := by omega
    rw [heq]
  · have heq :
        relRank C.minElem + (C.1.card - 1) + (totalRank P - relRank C.minElem - (C.1.card - 1)) -
          relRank C.minElem - (C.1.card - 1) =
        totalRank P - relRank C.minElem - (C.1.card - 1) := by omega
    rw [heq]

end GradedBounded

end TopChain

/-! ### 2. Chow and Augmented Chow Polynomials (`Definition 2.1`) -/

/-- Chow polynomial of a finite graded bounded poset `P`: equal to `1` when `totalRank P = 0`,
and otherwise $\sum_{\mathcal{C}} \overline{\chi}_{P,\mathcal{C}}(x)$ over chains ending in
`⊤` and starting at `⊥`. -/
noncomputable def chowPoly (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : ℤ[X] :=
  if totalRank P = 0 then 1
  else
    let _ : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    let _ : DecidablePred (fun C : TopChain P ↦ C.minElem = ⊥) := Classical.decPred _
    ∑ C : TopChain P with C.minElem = ⊥, C.chainReducedChi

/-- Augmented Chow polynomial of a finite graded bounded poset `P`: equal to `1` when
`totalRank P = 0`, and otherwise
$\sum_{\mathcal{C}} x^{\mathrm{rank}(\mathcal{C}_1)} \overline{\chi}_{P,\mathcal{C}}(x)$
over all chains ending in `⊤`. -/
noncomputable def augChowPoly (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : ℤ[X] :=
  if totalRank P = 0 then 1
  else
    let _ : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    ∑ C : TopChain P, X ^ relRank C.minElem * C.chainReducedChi

section ChowProps

variable {P Q : Type*} [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P]
variable [PartialOrder Q] [BoundedOrder Q] [Finite Q] [GradeOrder ℕ Q]

/-- Sum formula for `chowPoly P` when `1 ≤ totalRank P`. -/
theorem chowPoly_eq_sum (hr : 1 ≤ totalRank P) [instFT : Fintype (TopChain P)]
    [instDP : DecidablePred (fun C : TopChain P ↦ C.minElem = ⊥)] :
    chowPoly P = ∑ C : TopChain P with C.minElem = ⊥, C.chainReducedChi := by
  rw [chowPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  dsimp only
  have hft : Fintype.ofFinite (TopChain P) = instFT := Subsingleton.elim _ _
  have hdp : Classical.decPred (fun C : TopChain P ↦ C.minElem = ⊥) = instDP :=
    Subsingleton.elim _ _
  rw [hft, hdp]

/-- Sum formula for `augChowPoly P` when `1 ≤ totalRank P`. -/
theorem augChowPoly_eq_sum (hr : 1 ≤ totalRank P) [instFT : Fintype (TopChain P)] :
    augChowPoly P = ∑ C : TopChain P, X ^ relRank C.minElem * C.chainReducedChi := by
  rw [augChowPoly, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  dsimp only
  have hft : Fintype.ofFinite (TopChain P) = instFT := Subsingleton.elim _ _
  rw [hft]

/-- `chowPoly P = 1` when `totalRank P = 0`. -/
@[simp]
theorem chowPoly_of_totalRank_zero (hr : totalRank P = 0) : chowPoly P = 1 := by
  rw [chowPoly]; simp [hr]

/-- `augChowPoly P = 1` when `totalRank P = 0`. -/
@[simp]
theorem augChowPoly_of_totalRank_zero (hr : totalRank P = 0) : augChowPoly P = 1 := by
  rw [augChowPoly]; simp [hr]

/-- Degree bound `(chowPoly P).natDegree ≤ totalRank P - 1`. -/
theorem natDegree_chowPoly_le : (chowPoly P).natDegree ≤ totalRank P - 1 := by
  classical
  by_cases hr : totalRank P = 0
  · simp [hr]
  · let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    let _ := instFT
    rw [chowPoly_eq_sum (Nat.pos_of_ne_zero hr)]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun C hC ↦ ?_)
    have hbot : C.minElem = ⊥ := (Finset.mem_filter.mp hC).2
    have hcard : 2 ≤ C.1.card := by
      have hne : (⊥ : P) ≠ ⊤ := fun heq ↦ by
        rw [← relRank_top, ← heq, relRank_bot] at hr
        exact hr rfl
      have hmin_mem : (⊥ : P) ∈ C.1 := hbot ▸ C.minElem_mem
      have hpair : ({⊥, ⊤} : Finset P) ⊆ C.1 :=
        Finset.insert_subset_iff.mpr ⟨hmin_mem, Finset.singleton_subset_iff.mpr C.2.2⟩
      simpa [Finset.card_pair hne] using Finset.card_le_card hpair
    have hdeg := C.natDegree_chainReducedChi_le
    rw [hbot, relRank_bot, tsub_zero] at hdeg
    dsimp only [Function.comp_apply]
    omega

/-- Degree bound `(augChowPoly P).natDegree ≤ totalRank P`. -/
theorem natDegree_augChowPoly_le : (augChowPoly P).natDegree ≤ totalRank P := by
  classical
  by_cases hr : totalRank P = 0
  · simp [hr]
  · let instFT : Fintype (TopChain P) := Fintype.ofFinite (TopChain P)
    let _ := instFT
    rw [augChowPoly_eq_sum (Nat.pos_of_ne_zero hr)]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun C _ ↦ ?_)
    refine natDegree_mul_le.trans ?_
    have hdeg1 : (X ^ relRank C.minElem : ℤ[X]).natDegree ≤ relRank C.minElem :=
      natDegree_X_pow_le _
    have hdeg2 := C.natDegree_chainReducedChi_le
    have hle := relRank_le_totalRank C.minElem
    omega

/-- Order isomorphisms preserve `chowPoly`. -/
theorem orderIso_chowPoly_map (e : P ≃o Q) : chowPoly Q = chowPoly P := by
  classical
  by_cases hr : totalRank P = 0
  · have hr' : totalRank Q = 0 := by rw [orderIso_totalRank_map e, hr]
    simp [hr, hr']
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr
    have hr1' : 1 ≤ totalRank Q := by rw [orderIso_totalRank_map e]; exact hr1
    let instFTP : Fintype (TopChain P) := Fintype.ofFinite _
    let instFTQ : Fintype (TopChain Q) := Fintype.ofFinite _
    let _ := instFTP
    let _ := instFTQ
    rw [chowPoly_eq_sum hr1, chowPoly_eq_sum hr1']
    symm
    refine Finset.sum_bij (fun C _ ↦ TopChain.orderIsoEquiv e C) (fun C hC ↦ ?_)
      (fun _ _ _ _ h ↦ (TopChain.orderIsoEquiv e).injective h) (fun D hD ↦ ?_)
      (fun C _ ↦ (TopChain.chainReducedChi_orderIsoEquiv e C).symm)
    · rw [Finset.mem_filter] at hC ⊢
      exact ⟨Finset.mem_univ _, by rw [TopChain.minElem_orderIsoEquiv, hC.2, e.map_bot]⟩
    · refine ⟨(TopChain.orderIsoEquiv e).symm D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (TopChain.orderIsoEquiv e).apply_symm_apply D⟩
      rw [Finset.mem_filter] at hD
      change (TopChain.orderIsoEquiv e.symm D).minElem = ⊥
      rw [TopChain.minElem_orderIsoEquiv, hD.2, e.symm.map_bot]

/-- Order isomorphisms preserve `augChowPoly`. -/
theorem orderIso_augChowPoly_map (e : P ≃o Q) : augChowPoly Q = augChowPoly P := by
  classical
  by_cases hr : totalRank P = 0
  · have hr' : totalRank Q = 0 := by rw [orderIso_totalRank_map e, hr]
    simp [hr, hr']
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr
    have hr1' : 1 ≤ totalRank Q := by rw [orderIso_totalRank_map e]; exact hr1
    let instFTP : Fintype (TopChain P) := Fintype.ofFinite _
    let instFTQ : Fintype (TopChain Q) := Fintype.ofFinite _
    let _ := instFTP
    let _ := instFTQ
    rw [augChowPoly_eq_sum hr1, augChowPoly_eq_sum hr1']
    symm
    refine Finset.sum_bij (fun C _ ↦ TopChain.orderIsoEquiv e C) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (TopChain.orderIsoEquiv e).injective h)
      (fun D _ ↦ ⟨(TopChain.orderIsoEquiv e).symm D, Finset.mem_univ _,
        (TopChain.orderIsoEquiv e).apply_symm_apply D⟩)
      (fun C _ ↦ ?_)
    rw [TopChain.minElem_orderIsoEquiv, orderIso_relRank_map e,
      TopChain.chainReducedChi_orderIsoEquiv]

end ChowProps

end Papers.arxiv_2406_18932
