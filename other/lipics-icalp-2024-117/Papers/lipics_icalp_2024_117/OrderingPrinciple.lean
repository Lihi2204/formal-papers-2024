module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.lipics_icalp_2024_117.TotalCoeffSize

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
# Ordering Principle (`ORD_n`): Definitions and Small Upper Bounds

This module formalizes Definitions 30 and 31 of *Bounds on the Total Coefficient Size of
Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`), together with the base-case upper bounds for `n = 1` and
`n = 2`:

- **Definition 30**: The ordering principle `ORD_n` (`OrdVar n`, `ordNonMinAxiom`,
  `ordTransAxiom`, `ordAxioms n`) and tournament minimality `IsOrdMin`.
- **Definition 31**: Directed graph `ordWeakeningGraph`, edge count `ordWeakeningEdgeCount`,
  `IsNiceTransitivityWeakening`, and the vanishing lemma on assignments with a minimum element.
- Explicit Nullstellensatz proofs of size and total coefficient size `2^n - n` for `n = 1` and
  `n = 2` (`ord_upper_bound_one`, `ord_upper_bound_two`); the general `n ≥ 3` construction
  (Theorem 32) lives in `OrderingUpperBound.lean`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

/-! ### Definition 30: Ordering Principle (`ORD_n`) -/

/-- A variable `x_{i, j}` (`i < j`) of the ordering principle `ORD_n` (Definition 30). -/
@[ext]
structure OrdVar (n : ℕ) where
  /-- The smaller element `i`. -/
  fst : Fin n
  /-- The larger element `j`. -/
  snd : Fin n
  /-- Strict ordering `i < j`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Equivalence between `OrdVar n` and strict pairs in `Fin n`. -/
def ordVarEquiv (n : ℕ) : OrdVar n ≃ { p : Fin n × Fin n // p.1 < p.2 } where
  toFun e := ⟨(e.fst, e.snd), e.lt⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOrdVar (n : ℕ) : Fintype (OrdVar n) :=
  Fintype.ofEquiv _ (ordVarEquiv n).symm

/-- Index of a transitivity axiom of `ORD_n`: a triple `i < j < k` together with orientation
`isPos` (`true` for `x_{i, j} x_{j, k} x_{k, i}`, `false` for `x_{k, j} x_{j, i} x_{i, k}`). -/
@[ext]
structure OrdTransIndex (n : ℕ) where
  /-- First element `i`. -/
  i : Fin n
  /-- Middle element `j`. -/
  j : Fin n
  /-- Last element `k`. -/
  k : Fin n
  /-- Strict inequality `i < j`. -/
  hij : i < j
  /-- Strict inequality `j < k`. -/
  hjk : j < k
  /-- Orientation: `true` for `x_{i, j} x_{j, k} x_{k, i}`,
  `false` for `x_{k, j} x_{j, i} x_{i, k}`. -/
  isPos : Bool
  deriving DecidableEq

/-- Directed tournament relation `x_{i, j}` on a Boolean assignment `x : OrdVar n → Bool`
(`i < j` gives `x ⟨i, j, _⟩`; `j < i` gives `!x ⟨j, i, _⟩`; `i = j` gives `false`). -/
@[expose] def ordEdgeBool {n : ℕ} (x : OrdVar n → Bool) (i j : Fin n) : Bool :=
  if h : i < j then x ⟨i, j, h⟩
  else if h' : j < i then !x ⟨j, i, h'⟩
  else false

theorem ordEdgeBool_self {n : ℕ} (x : OrdVar n → Bool) (i : Fin n) :
    ordEdgeBool x i i = false := by
  simp [ordEdgeBool]

theorem ordEdgeBool_antisymm {n : ℕ} (x : OrdVar n → Bool) {i j : Fin n} (hne : i ≠ j) :
    ordEdgeBool x j i = !ordEdgeBool x i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [ordEdgeBool, h, not_lt_of_gt h]
  · simp [ordEdgeBool, h, not_lt_of_gt h]

theorem ordEdgeBool_lt {n : ℕ} (x : OrdVar n → Bool) {i j : Fin n} (h : i < j) :
    ordEdgeBool x i j = x ⟨i, j, h⟩ := by
  simp [ordEdgeBool, h]

theorem ordEdgeBool_gt {n : ℕ} (x : OrdVar n → Bool) {i j : Fin n} (h : j < i) :
    ordEdgeBool x i j = !x ⟨j, i, h⟩ := by
  simp [ordEdgeBool, h, not_lt_of_gt h]

theorem ordEdgeBool_eq_ite {n : ℕ} (x : OrdVar n → Bool) (i j : Fin n) :
    ordEdgeBool x i j =
      if h : i < j then x ⟨i, j, h⟩
      else if h' : j < i then !x ⟨j, i, h'⟩
      else false := rfl

/-- Boolean monomial for the non-minimality axiom `\prod_{j ≠ i} x_{i, j}` (Definition 30). -/
@[expose] def ordNonMinMonomial (n : ℕ) (i : Fin n) : BoolMonomial (OrdVar n) where
  pos := Finset.univ.filter fun e : OrdVar n ↦ e.fst = i
  neg := Finset.univ.filter fun e : OrdVar n ↦ e.snd = i
  disjoint := by
    rw [Finset.disjoint_left]
    intro e hp hn
    have h1 : e.fst = i := (Finset.mem_filter.1 hp).2
    have h2 : e.snd = i := (Finset.mem_filter.1 hn).2
    exact (ne_of_lt e.lt) (h1.trans h2.symm)

theorem pos_ordNonMinMonomial (n : ℕ) (i : Fin n) :
    (ordNonMinMonomial n i).pos = Finset.univ.filter fun e : OrdVar n ↦ e.fst = i := rfl

theorem neg_ordNonMinMonomial (n : ℕ) (i : Fin n) :
    (ordNonMinMonomial n i).neg = Finset.univ.filter fun e : OrdVar n ↦ e.snd = i := rfl

/-- The non-minimality axiom `\prod_{j ≠ i} x_{i, j}` as a polynomial (Definition 30). -/
@[expose] noncomputable def ordNonMinAxiom (n : ℕ) (i : Fin n) :
    MvPolynomial (Literal (OrdVar n)) ℝ :=
  (ordNonMinMonomial n i).toPoly ℝ

theorem ordNonMinAxiom_eq_toPoly (n : ℕ) (i : Fin n) :
    ordNonMinAxiom n i = (ordNonMinMonomial n i).toPoly ℝ := rfl

/-- Boolean monomial for a transitivity axiom indexed by `t : OrdTransIndex n` (Definition 30):
`x_{i, j} x_{j, k} x_{k, i}` if `t.isPos`, and `x_{k, j} x_{j, i} x_{i, k}` otherwise. -/
@[expose] def ordTransMonomial (n : ℕ) (t : OrdTransIndex n) : BoolMonomial (OrdVar n) :=
  let e1 : OrdVar n := ⟨t.i, t.j, t.hij⟩
  let e2 : OrdVar n := ⟨t.j, t.k, t.hjk⟩
  let e3 : OrdVar n := ⟨t.i, t.k, t.hij.trans t.hjk⟩
  if t.isPos then
    { pos := {e1, e2}
      neg := {e3}
      disjoint := by
        rw [Finset.disjoint_left]
        intro e hp hn
        have he3 : e = e3 := Finset.mem_singleton.1 hn
        subst he3
        rcases Finset.mem_insert.1 hp with h | h
        · exact ne_of_lt t.hjk (congrArg OrdVar.snd h).symm
        · exact ne_of_lt t.hij (congrArg OrdVar.fst (Finset.mem_singleton.1 h)) }
  else
    { pos := {e3}
      neg := {e1, e2}
      disjoint := by
        rw [Finset.disjoint_left]
        intro e hp hn
        have he3 : e = e3 := Finset.mem_singleton.1 hp
        subst he3
        rcases Finset.mem_insert.1 hn with h | h
        · exact ne_of_lt t.hjk (congrArg OrdVar.snd h).symm
        · exact ne_of_lt t.hij (congrArg OrdVar.fst (Finset.mem_singleton.1 h)) }

/-- The transitivity axiom polynomial for `t : OrdTransIndex n` (Definition 30). -/
@[expose] noncomputable def ordTransAxiom (n : ℕ) (t : OrdTransIndex n) :
    MvPolynomial (Literal (OrdVar n)) ℝ :=
  (ordTransMonomial n t).toPoly ℝ

theorem pos_ordTransMonomial_of_isPos {n : ℕ} {t : OrdTransIndex n} (h : t.isPos = true) :
    (ordTransMonomial n t).pos = {⟨t.i, t.j, t.hij⟩, ⟨t.j, t.k, t.hjk⟩} := by
  simp [ordTransMonomial, h]

theorem neg_ordTransMonomial_of_isPos {n : ℕ} {t : OrdTransIndex n} (h : t.isPos = true) :
    (ordTransMonomial n t).neg = {⟨t.i, t.k, t.hij.trans t.hjk⟩} := by
  simp [ordTransMonomial, h]

theorem pos_ordTransMonomial_of_not_isPos {n : ℕ} {t : OrdTransIndex n} (h : t.isPos = false) :
    (ordTransMonomial n t).pos = {⟨t.i, t.k, t.hij.trans t.hjk⟩} := by
  simp [ordTransMonomial, h]

theorem neg_ordTransMonomial_of_not_isPos {n : ℕ} {t : OrdTransIndex n} (h : t.isPos = false) :
    (ordTransMonomial n t).neg = {⟨t.i, t.j, t.hij⟩, ⟨t.j, t.k, t.hjk⟩} := by
  simp [ordTransMonomial, h]

theorem ordTransAxiom_eq_toPoly (n : ℕ) (t : OrdTransIndex n) :
    ordTransAxiom n t = (ordTransMonomial n t).toPoly ℝ := rfl

/-- Explicit duplicate-free list of all transitivity axiom indices of `ORD_n`. -/
def ordTransIndexList (n : ℕ) : List (OrdTransIndex n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).flatMap fun j ↦
      if hij : i < j then
        (List.finRange n).flatMap fun k ↦
          if hjk : j < k then
            [⟨i, j, k, hij, hjk, true⟩, ⟨i, j, k, hij, hjk, false⟩]
          else []
      else []

theorem mem_ordTransIndexList {n : ℕ} (t : OrdTransIndex n) :
    t ∈ ordTransIndexList n := by
  cases t with
  | mk i j k hij hjk isPos =>
    simp only [ordTransIndexList, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨i, j, ?_⟩
    simp only [hij, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨k, ?_⟩
    simp only [hjk, ↓reduceDIte]
    cases isPos <;> simp

theorem nodup_ordTransIndexList (n : ℕ) : (ordTransIndexList n).Nodup := by
  rw [ordTransIndexList, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · split_ifs with hij
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ ↦ ?_, ?_⟩
        · split_ifs with hjk
          · simp
          · exact List.nodup_nil
        · refine (List.nodup_finRange n).imp_of_mem fun {k₁ k₂} _ _ hne x hx₁ hx₂ ↦ ?_
          dsimp only at hx₁ hx₂
          split_ifs at hx₁ hx₂ with h1 h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
              exact hne (congrArg OrdTransIndex.k h)
          all_goals simp at hx₁ hx₂
      · exact List.nodup_nil
    · refine (List.nodup_finRange n).imp_of_mem fun {j₁ j₂} _ _ hne x hx₁ hx₂ ↦ ?_
      dsimp only at hx₁ hx₂
      split_ifs at hx₁ hx₂ with h1 h2
      · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨k₁, hk₁⟩
        rcases hx₂ with ⟨k₂, hk₂⟩
        split_ifs at hk₁ hk₂ with h1' h2'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk₁ hk₂
          rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;>
            exact hne (congrArg OrdTransIndex.j h)
        all_goals simp at hk₁ hk₂
      all_goals simp at hx₁ hx₂
  · refine (List.nodup_finRange n).imp_of_mem fun {i₁ i₂} _ _ hne x hx₁ hx₂ ↦ ?_
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, hj₁⟩
    rcases hx₂ with ⟨j₂, hj₂⟩
    split_ifs at hj₁ hj₂ with h1 h2
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hj₁ hj₂
      rcases hj₁ with ⟨k₁, hk₁⟩
      rcases hj₂ with ⟨k₂, hk₂⟩
      split_ifs at hk₁ hk₂ with h1' h2'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk₁ hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;>
          exact hne (congrArg OrdTransIndex.i h)
      all_goals simp at hk₁ hk₂
    all_goals simp at hj₁ hj₂

/-- The list of all axioms of `ORD_n`: first the `n` non-minimality axioms, then all transitivity
axioms (Definition 30). -/
noncomputable def ordAxiomList (n : ℕ) : List (MvPolynomial (Literal (OrdVar n)) ℝ) :=
  (List.finRange n).map (ordNonMinAxiom n) ++ (ordTransIndexList n).map (ordTransAxiom n)

/-- The `ORD_n` axiom family (Definition 30). -/
noncomputable def ordAxioms (n : ℕ) :
    Fin (ordAxiomList n).length → MvPolynomial (Literal (OrdVar n)) ℝ :=
  fun k ↦ (ordAxiomList n).get k

theorem ordAxiomList_length (n : ℕ) :
    (ordAxiomList n).length = n + (ordTransIndexList n).length := by
  simp [ordAxiomList]

/-- Index of the non-minimality axiom for `i : Fin n` in `ordAxioms n`. -/
def ordNonMinIdx (n : ℕ) (i : Fin n) : Fin (ordAxiomList n).length :=
  ⟨i.val, by rw [ordAxiomList_length]; omega⟩

theorem ordAxioms_ordNonMinIdx (n : ℕ) (i : Fin n) :
    ordAxioms n (ordNonMinIdx n i) = ordNonMinAxiom n i := by
  rw [ordAxioms, List.get_eq_getElem]
  have hlt : i.val < ((List.finRange n).map (ordNonMinAxiom n)).length := by simp
  have hlt_tot : i.val < ((List.finRange n).map (ordNonMinAxiom n) ++
      (ordTransIndexList n).map (ordTransAxiom n)).length := by
    simp; omega
  change ((List.finRange n).map (ordNonMinAxiom n) ++
      (ordTransIndexList n).map (ordTransAxiom n))[i.val]'hlt_tot = _
  rw [List.getElem_append_left hlt, List.getElem_map, List.getElem_finRange]
  rfl

theorem ordNonMinIdx_injective (n : ℕ) : Function.Injective (ordNonMinIdx n) := by
  intro a b h
  exact Fin.ext (by simpa [ordNonMinIdx] using congrArg Fin.val h)

theorem ordNonMinIdx_val (n : ℕ) (i : Fin n) : (ordNonMinIdx n i).val = i.val := by
  rfl

/-- Index of the transitivity axiom `t : OrdTransIndex n` in `ordAxioms n`. -/
def ordTransIdx (n : ℕ) (t : OrdTransIndex n) : Fin (ordAxiomList n).length :=
  let pos := (ordTransIndexList n).idxOf t
  have hlt : pos < (ordTransIndexList n).length :=
    List.idxOf_lt_length_of_mem (mem_ordTransIndexList t)
  ⟨n + pos, by rw [ordAxiomList_length]; omega⟩

theorem ordTransIdx_val_ge (n : ℕ) (t : OrdTransIndex n) : n ≤ (ordTransIdx n t).val := by
  simp [ordTransIdx]

theorem ordAxioms_ordTransIdx (n : ℕ) (t : OrdTransIndex n) :
    ordAxioms n (ordTransIdx n t) = ordTransAxiom n t := by
  rw [ordAxioms, List.get_eq_getElem]
  have hlen : ((List.finRange n).map (ordNonMinAxiom n)).length = n := by simp
  have hidx_lt : (ordTransIndexList n).idxOf t < (ordTransIndexList n).length :=
    List.idxOf_lt_length_of_mem (mem_ordTransIndexList t)
  have hlt_tot : n + (ordTransIndexList n).idxOf t <
      ((List.finRange n).map (ordNonMinAxiom n) ++
        (ordTransIndexList n).map (ordTransAxiom n)).length := by
    simp; omega
  change ((List.finRange n).map (ordNonMinAxiom n) ++
      (ordTransIndexList n).map (ordTransAxiom n))[n + (ordTransIndexList n).idxOf t]'hlt_tot = _
  rw [List.getElem_append_right (by omega), List.getElem_map]
  simp only [hlen, Nat.add_sub_cancel_left]
  rw [List.getElem_idxOf]

theorem ordTransIdx_injective (n : ℕ) : Function.Injective (ordTransIdx n) := by
  intro t₁ t₂ h
  have hval : (ordTransIndexList n).idxOf t₁ = (ordTransIndexList n).idxOf t₂ := by
    have := congrArg Fin.val h
    simp only [ordTransIdx] at this
    omega
  have h1 := List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (mem_ordTransIndexList t₁))
  have h2 := List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (mem_ordTransIndexList t₂))
  rw [← h1, ← h2]
  simp [hval]

theorem ordNonMinIdx_ne_ordTransIdx (n : ℕ) (i : Fin n) (t : OrdTransIndex n) :
    ordNonMinIdx n i ≠ ordTransIdx n t := by
  intro h
  have := congrArg Fin.val h
  simp only [ordNonMinIdx, ordTransIdx] at this
  omega

/-- Every index in `ordAxioms n` is either a non-minimality axiom or a transitivity axiom. -/
theorem ordAxiomIdx_dichotomy {n : ℕ} (k : Fin (ordAxiomList n).length) :
    (∃ i : Fin n, k = ordNonMinIdx n i) ∨ (∃ t : OrdTransIndex n, k = ordTransIdx n t) := by
  by_cases h : k.val < n
  · left
    exact ⟨⟨k.val, h⟩, Fin.ext rfl⟩
  · right
    have hk_lt : k.val < n + (ordTransIndexList n).length := ordAxiomList_length n ▸ k.isLt
    have hlt : k.val - n < (ordTransIndexList n).length := by omega
    let t : OrdTransIndex n := (ordTransIndexList n)[k.val - n]'hlt
    refine ⟨t, Fin.ext ?_⟩
    have hidx : (ordTransIndexList n).idxOf t = k.val - n :=
      (nodup_ordTransIndexList n).idxOf_getElem (k.val - n) hlt
    simp only [ordTransIdx, hidx]
    omega

/-! ### Satisfaction of `ORD_n` axioms and tournament minimality -/

/-- `i` is a minimum element of `Fin n` under the tournament `x : OrdVar n → Bool`. -/
@[expose] def IsOrdMin {n : ℕ} (x : OrdVar n → Bool) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → ordEdgeBool x i j = true

instance instDecidableIsOrdMin {n : ℕ} (x : OrdVar n → Bool) (i : Fin n) :
    Decidable (IsOrdMin x i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j ≠ i → ordEdgeBool x i j = true))

theorem isOrdMin_iff {n : ℕ} (x : OrdVar n → Bool) (i : Fin n) :
    IsOrdMin x i ↔ ∀ j : Fin n, j ≠ i → ordEdgeBool x i j = true := Iff.rfl

theorem isOrdMin_unique {n : ℕ} {x : OrdVar n → Bool} {i₁ i₂ : Fin n}
    (h1 : IsOrdMin x i₁) (h2 : IsOrdMin x i₂) : i₁ = i₂ := by
  by_contra hne
  have ha := h1 i₂ (Ne.symm hne)
  have hb := h2 i₁ hne
  rw [ordEdgeBool_antisymm x hne, ha] at hb
  simp at hb

theorem satisfies_ordNonMinMonomial_iff {n : ℕ} (i : Fin n) (x : OrdVar n → Bool) :
    (ordNonMinMonomial n i).satisfies x ↔ IsOrdMin x i := by
  constructor
  · intro h j hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [ordEdgeBool_gt x hlt]
      have hmem : (⟨j, i, hlt⟩ : OrdVar n) ∈ (ordNonMinMonomial n i).neg := by
        simp [ordNonMinMonomial]
      simp [h.2 _ hmem]
    · rw [ordEdgeBool_lt x hgt]
      have hmem : (⟨i, j, hgt⟩ : OrdVar n) ∈ (ordNonMinMonomial n i).pos := by
        simp [ordNonMinMonomial]
      exact h.1 _ hmem
  · intro hmin
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · have hf : e.fst = i := (Finset.mem_filter.1 he).2
      have hlt : i < e.snd := hf ▸ e.lt
      have := hmin e.snd (ne_of_gt hlt)
      rw [ordEdgeBool_lt x hlt] at this
      have heq : e = ⟨i, e.snd, hlt⟩ := OrdVar.ext hf rfl
      rw [heq]; exact this
    · have hs : e.snd = i := (Finset.mem_filter.1 he).2
      have hlt : e.fst < i := hs ▸ e.lt
      have := hmin e.fst (ne_of_lt hlt)
      rw [ordEdgeBool_gt x hlt] at this
      have hfalse : x ⟨e.fst, i, hlt⟩ = false := by simpa using this
      have heq : e = ⟨e.fst, i, hlt⟩ := OrdVar.ext rfl hs
      rw [heq]; exact hfalse

theorem satisfies_ordTransMonomial_iff {n : ℕ} (t : OrdTransIndex n) (x : OrdVar n → Bool) :
    (ordTransMonomial n t).satisfies x ↔
      if t.isPos then
        ordEdgeBool x t.i t.j = true ∧ ordEdgeBool x t.j t.k = true ∧
          ordEdgeBool x t.k t.i = true
      else
        ordEdgeBool x t.k t.j = true ∧ ordEdgeBool x t.j t.i = true ∧
          ordEdgeBool x t.i t.k = true := by
  cases hb : t.isPos
  · simp only [ordTransMonomial, hb, Bool.false_eq_true, ↓reduceIte, BoolMonomial.satisfies_iff,
      Finset.mem_singleton, Finset.mem_insert, forall_eq, forall_eq_or_imp]
    rw [ordEdgeBool_gt x t.hjk, ordEdgeBool_gt x t.hij, ordEdgeBool_lt x (t.hij.trans t.hjk)]
    constructor
    · rintro ⟨h3, h1, h2⟩
      exact ⟨by simp [h2], by simp [h1], h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨h3, by simpa using h1, by simpa using h2⟩
  · simp only [ordTransMonomial, hb, ↓reduceIte, BoolMonomial.satisfies_iff,
      Finset.mem_singleton, Finset.mem_insert, forall_eq, forall_eq_or_imp]
    rw [ordEdgeBool_lt x t.hij, ordEdgeBool_lt x t.hjk, ordEdgeBool_gt x (t.hij.trans t.hjk)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, by simp [h3]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, by simpa using h3⟩

theorem eval_ordNonMinAxiom (n : ℕ) (i : Fin n) (x : OrdVar n → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (ordNonMinAxiom n i) = if IsOrdMin x i then 1 else 0 := by
  simp only [ordNonMinAxiom, BoolMonomial.eval_toPoly, satisfies_ordNonMinMonomial_iff]

theorem eval_ordTransAxiom (n : ℕ) (t : OrdTransIndex n) (x : OrdVar n → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (ordTransAxiom n t) =
      if (ordTransMonomial n t).satisfies x then 1 else 0 := by
  rw [ordTransAxiom, BoolMonomial.eval_toPoly]

/-! ### Definition 31: Nice Transitivity Weakenings -/

/-- The directed graph `G(W)` associated to a Boolean monomial `W` on `OrdVar n` (Definition 31):
there is a directed edge `u → v` iff `W` contains `x_{u, v}` (positively when `u < v`, negatively
when `v < u`). -/
@[expose] def ordWeakeningGraph {n : ℕ} (W : BoolMonomial (OrdVar n)) (u v : Fin n) : Prop :=
  (∃ h : u < v, ⟨u, v, h⟩ ∈ W.pos) ∨ (∃ h : v < u, ⟨v, u, h⟩ ∈ W.neg)

/-- Number of directed edges of `G(W)` (equals `|W.pos| + |W.neg|`). -/
@[expose] def ordWeakeningEdgeCount {n : ℕ} (W : BoolMonomial (OrdVar n)) : ℕ :=
  W.pos.card + W.neg.card

theorem ordWeakeningEdgeCount_eq {n : ℕ} (W : BoolMonomial (OrdVar n)) :
    ordWeakeningEdgeCount W = W.pos.card + W.neg.card := rfl

/-- **Definition 31**: `W` is a *nice transitivity weakening* of transitivity axiom `t` if
`W` is a compatible weakening of `ordTransMonomial n t`, `G(W)` has exactly `n` directed edges,
and every vertex of `Fin n` is reachable from `t.i` in `G(W)`. -/
@[expose] def IsNiceTransitivityWeakening (n : ℕ) (t : OrdTransIndex n)
    (W : BoolMonomial (OrdVar n)) : Prop :=
  (ordTransMonomial n t).pos ⊆ W.pos ∧
  (ordTransMonomial n t).neg ⊆ W.neg ∧
  ordWeakeningEdgeCount W = n ∧
  ∀ v : Fin n, Relation.ReflTransGen (ordWeakeningGraph W) t.i v

theorem ordWeakeningGraph_implies_edgeBool {n : ℕ} {W : BoolMonomial (OrdVar n)}
    {x : OrdVar n → Bool} (hW : W.satisfies x) {u v : Fin n} (huv : ordWeakeningGraph W u v) :
    ordEdgeBool x u v = true := by
  rcases huv with ⟨h, hmem⟩ | ⟨h, hmem⟩
  · rw [ordEdgeBool_lt x h]
    exact hW.1 _ hmem
  · rw [ordEdgeBool_gt x h]
    simp [hW.2 _ hmem]

/-- Every nice transitivity weakening vanishes on any assignment with a minimum element
(remark after Definition 31). -/
theorem not_satisfies_of_isNiceTransitivityWeakening_of_isOrdMin {n : ℕ} {t : OrdTransIndex n}
    {W : BoolMonomial (OrdVar n)} (hnice : IsNiceTransitivityWeakening n t W)
    {x : OrdVar n → Bool} {m : Fin n} (hmin : IsOrdMin x m) : ¬ W.satisfies x := by
  intro hW
  rcases hnice with ⟨_, hneg, _, hreach⟩
  have hcyc : ∃ u : Fin n, u ≠ t.i ∧ ordWeakeningGraph W u t.i := by
    cases hb : t.isPos
    · refine ⟨t.j, ne_of_gt t.hij, Or.inr ⟨t.hij, hneg ?_⟩⟩
      simp [ordTransMonomial, hb]
    · refine ⟨t.k, ne_of_gt (t.hij.trans t.hjk), Or.inr ⟨t.hij.trans t.hjk, hneg ?_⟩⟩
      simp [ordTransMonomial, hb]
  have hin : ∃ u : Fin n, u ≠ m ∧ ordWeakeningGraph W u m := by
    rcases Relation.ReflTransGen.cases_tail (hreach m) with rfl | ⟨u, _, hum⟩
    · exact hcyc
    · refine ⟨u, ?_, hum⟩
      rintro rfl
      rcases hum with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h
  rcases hin with ⟨u, hum, hedge⟩
  have h1 : ordEdgeBool x u m = true := ordWeakeningGraph_implies_edgeBool hW hedge
  have h2 : ordEdgeBool x m u = true := hmin u hum
  rw [ordEdgeBool_antisymm x hum, h1] at h2
  simp at h2

/-! ### Base-case upper bounds for `ORD_1` and `ORD_2` -/

/-- Upper bound for `ORD_1`: single axiom `A_0 = 1`, size and total coefficient size `1 = 2^1 - 1`.
-/
theorem ord_upper_bound_one :
    ∃ P : UnaryNSProof (OrdVar 1) (ordAxioms 1),
      P.unarySize = 1 ∧ P.toNSProof.monomialSize ≤ 1 ∧ P.toNSProof.totalCoeffSize ≤ 1 := by
  let c : Fin (ordAxiomList 1).length → BoolMonomial (OrdVar 1) →₀ ℤ :=
    Pi.single (ordNonMinIdx 1 0) (Finsupp.single BoolMonomial.one 1)
  have heval : ∀ x : OrdVar 1 → Bool,
      eval (Literal.toPolyAssignment ℝ x)
        (∑ k, ordAxioms 1 k * ((c k).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ)) = 1 := by
    intro x
    rw [map_sum, Finset.sum_eq_single (ordNonMinIdx 1 0)]
    · rw [ordAxioms_ordNonMinIdx, show c (ordNonMinIdx 1 0) = Finsupp.single BoolMonomial.one 1
        from Pi.single_eq_same _ _, Finsupp.sum_single_index (by simp), ordNonMinAxiom]
      have hmin : (ordNonMinMonomial 1 0).satisfies x := by
        rw [satisfies_ordNonMinMonomial_iff]
        exact fun j hj ↦ (hj (Subsingleton.elim j 0)).elim
      simp [BoolMonomial.eval_toPoly, hmin]
    · intro k _ hne
      rw [show c k = 0 from Pi.single_eq_of_ne hne _, Finsupp.sum_zero_index, mul_zero, map_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  obtain ⟨P, hPc⟩ := exists_unaryNSProof_of_eval_eq_one c heval
  have hus : P.unarySize = 1 := by
    rw [UnaryNSProof.unarySize_eq_sum, hPc, Finset.sum_eq_single (ordNonMinIdx 1 0)]
    · simp [c]
    · intro k _ hne
      simp [c, Pi.single_eq_of_ne hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨P, hus, ?_, ?_⟩
  · exact P.monomialSize_toNSProof_le.trans_eq hus
  · exact (P.totalCoeffSize_toNSProof_le).trans_eq (by exact_mod_cast hus)

/-- Upper bound for `ORD_2`: `A_0 + A_1 = x_{0,1} + \bar{x}_{0,1} = 1`, size and total coefficient
size `2 = 2^2 - 2`. -/
theorem ord_upper_bound_two :
    ∃ P : UnaryNSProof (OrdVar 2) (ordAxioms 2),
      P.unarySize = 2 ∧ P.toNSProof.monomialSize ≤ 2 ∧ P.toNSProof.totalCoeffSize ≤ 2 := by
  classical
  let c : Fin (ordAxiomList 2).length → BoolMonomial (OrdVar 2) →₀ ℤ := fun k ↦
    if k.val < 2 then Finsupp.single BoolMonomial.one 1 else 0
  have hlen : (ordAxiomList 2).length = 2 := by
    rw [ordAxiomList_length]
    have htr : ordTransIndexList 2 = [] := by decide
    simp [htr]
  have heval : ∀ x : OrdVar 2 → Bool,
      eval (Literal.toPolyAssignment ℝ x)
        (∑ k, ordAxioms 2 k * ((c k).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ)) = 1 := by
    intro x
    rw [map_sum]
    have hbij :
        (∑ k : Fin (ordAxiomList 2).length,
          eval (Literal.toPolyAssignment ℝ x)
            (ordAxioms 2 k * ((c k).sum fun r a ↦ C (a : ℝ) * r.toPoly ℝ))) =
        ∑ i : Fin 2, if IsOrdMin x i then (1 : ℝ) else 0 := by
      refine Finset.sum_bij (fun k _ ↦ (⟨k.val, by omega⟩ : Fin 2)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun i _ ↦ ⟨ordNonMinIdx 2 i, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ ?_)
      have hk : k = ordNonMinIdx 2 ⟨k.val, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [hk, ordAxioms_ordNonMinIdx]
      have hlt : (ordNonMinIdx 2 ⟨k.val, by omega⟩).val < 2 := by rw [ordNonMinIdx_val]; omega
      simp only [c, hlt, ↓reduceIte, ordNonMinAxiom]
      rw [Finsupp.sum_single_index (by simp)]
      simp [BoolMonomial.eval_toPoly, satisfies_ordNonMinMonomial_iff]
    rw [hbij, Fin.sum_univ_two]
    have h0 : IsOrdMin x 0 ↔ x ⟨0, 1, by decide⟩ = true := by
      simp [IsOrdMin, Fin.forall_fin_two, ordEdgeBool_lt x (show (0 : Fin 2) < 1 by decide)]
    have h1 : IsOrdMin x 1 ↔ x ⟨0, 1, by decide⟩ = false := by
      simp [IsOrdMin, Fin.forall_fin_two, ordEdgeBool_gt x (show (0 : Fin 2) < 1 by decide)]
    cases h : x ⟨0, 1, by decide⟩ <;> simp [h0, h1, h]
  obtain ⟨P, hPc⟩ := exists_unaryNSProof_of_eval_eq_one c heval
  have hus : P.unarySize = 2 := by
    rw [UnaryNSProof.unarySize_eq_sum, hPc]
    have hterm (k : Fin (ordAxiomList 2).length) : ((c k).sum fun _ a ↦ a.natAbs) = 1 := by
      have hk : k.val < 2 := by omega
      simp only [c, hk, ↓reduceIte]
      rw [Finsupp.sum_single_index (by simp)]
      decide
    simp [hterm, hlen]
  refine ⟨P, hus, ?_, ?_⟩
  · exact P.monomialSize_toNSProof_le.trans_eq hus
  · exact (P.totalCoeffSize_toNSProof_le).trans_eq (by exact_mod_cast hus)

end Papers.lipics_icalp_2024_117
