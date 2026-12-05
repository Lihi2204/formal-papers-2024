module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2411_01810.BitComplexity
public import Papers.arxiv_2411_01810.HallReduction
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Executable List-Based Definitions for Algorithms 1–3 (`arxiv-2411.01810`)

This module defines the matrix representation (`IsValidMatrix`, `isValidMatrixB`,
`matrixToValuation`), rational list primitives (`ratListSum`, `optMinFold`, `optMaxFold`),
executable Hall checks (`isValidPrefixHallB`, `isValidHallMatrixB`), the correspondence relation
`StateRel`, and the list-based implementations of Algorithms 1–3 (`findSolutionStepList`,
`findSolutionList`, `mainAlgorithmListAux`, `mainAlgorithmList`).

## Main definitions

* `Papers.«arxiv-2411.01810».IsValidMatrix`, `isValidMatrixB`, `matrixToValuation`
* `Papers.«arxiv-2411.01810».isValidPrefixHallB`, `isValidHallMatrixB`
* `Papers.«arxiv-2411.01810».StateRel`, `findSolutionStepList`, `findSolutionList`,
  `mainAlgorithmListAux`, `mainAlgorithmList`
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### Matrix validation and list rational primitives -/

section MatrixAndPrimitives

/-- Number of goods (columns) in a matrix `mat : List (List ℚ)` (length of row 0, or `0`). -/
@[expose] def matNumGoods (mat : List (List ℚ)) : ℕ :=
  (mat.headD []).length

/-- Safe `(i, g)` lookup in `mat : List (List ℚ)`, defaulting to `0`. -/
@[expose] def matGet (mat : List (List ℚ)) (i g : ℕ) : ℚ :=
  (mat.getD i []).getD g 0

/-- Predicate asserting that `mat` is a valid `n × m` nonnegative rational valuation matrix. -/
@[expose] def IsValidMatrix (n m : ℕ) (mat : List (List ℚ)) : Prop :=
  mat.length = n ∧ ∀ row ∈ mat, row.length = m ∧ ∀ q ∈ row, 0 ≤ q

/-- Executable Boolean check for `IsValidMatrix n (matNumGoods mat) mat`. -/
@[expose] def isValidMatrixB (n : ℕ) (mat : List (List ℚ)) : Bool :=
  (mat.length == n) &&
    mat.all fun row => (row.length == matNumGoods mat) && row.all fun q => decide (0 ≤ q)

theorem matNumGoods_eq_of_isValidMatrix {n m : ℕ} {mat : List (List ℚ)}
    (hn : 0 < n) (h : IsValidMatrix n m mat) : matNumGoods mat = m := by
  cases mat with
  | nil => simp [IsValidMatrix] at h; omega
  | cons r rs =>
    simp only [matNumGoods, List.headD_cons]
    exact (h.2 r List.mem_cons_self).1

theorem isValidMatrixB_eq_true_iff {n : ℕ} (mat : List (List ℚ)) :
    isValidMatrixB n mat = true ↔ IsValidMatrix n (matNumGoods mat) mat := by
  simp only [isValidMatrixB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    IsValidMatrix]

/-- Convert a valid `n × m` nonnegative rational matrix into `AdditiveValuation n m ℚ`. -/
@[expose] def matrixToValuation {n m : ℕ} (mat : List (List ℚ)) (h : IsValidMatrix n m mat) :
    AdditiveValuation n m ℚ where
  weight i g := matGet mat i.val g.val
  weight_nonneg i g := by
    have hi : i.val < mat.length := h.1.symm ▸ i.isLt
    have hrow_mem : mat[i.val] ∈ mat := List.getElem_mem hi
    have hrow := h.2 mat[i.val] hrow_mem
    have hg : g.val < mat[i.val].length := hrow.1.symm ▸ g.isLt
    have hq_mem : mat[i.val][g.val] ∈ mat[i.val] := List.getElem_mem hg
    have hget : matGet mat i.val g.val = mat[i.val][g.val] := by
      simp [matGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hg]
    rw [hget]
    exact hrow.2 _ hq_mem

theorem matGet_mem_row_of_isValidMatrix {n m : ℕ} {mat : List (List ℚ)}
    (h : IsValidMatrix n m mat) (i : Fin n) (g : Fin m) :
    ∃ row ∈ mat, matGet mat i.val g.val ∈ row := by
  have hi : i.val < mat.length := h.1.symm ▸ i.isLt
  have hrow_mem : mat[i.val] ∈ mat := List.getElem_mem hi
  have hg : g.val < mat[i.val].length := (h.2 _ hrow_mem).1.symm ▸ g.isLt
  refine ⟨mat[i.val], hrow_mem, ?_⟩
  have hget : matGet mat i.val g.val = mat[i.val][g.val] := by
    simp [matGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hg]
  rw [hget]
  exact List.getElem_mem hg

/-- Left-fold rational list sum (`= l.sum`). -/
@[expose] def ratListSum (l : List ℚ) : ℚ :=
  l.foldl (· + ·) 0

theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  rw [ratListSum, List.sum_eq_foldl]

/-- Minimum of two optional rationals (`none` acts as `+∞`). -/
@[expose] def optMin (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => some (if x ≤ y then x else y)

/-- Maximum of two optional rationals (`none` acts as `-∞`). -/
@[expose] def optMax (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | none, y => y
  | some x, none => some x
  | some x, some y => some (if x ≤ y then y else x)

/-- Left-fold minimum of a list of optional rationals. -/
@[expose] def optMinFold (l : List (Option ℚ)) : Option ℚ :=
  l.foldl optMin none

/-- Left-fold maximum of a list of optional rationals. -/
@[expose] def optMaxFold (l : List (Option ℚ)) : Option ℚ :=
  l.foldl optMax none

/-- Convert `Option ℚ` to `WithTop ℚ` (`none ↦ ⊤`, `some q ↦ q`). -/
@[expose] def optToWithTop : Option ℚ → WithTop ℚ
  | none => ⊤
  | some q => (q : WithTop ℚ)

theorem optToWithTop_optMin (a b : Option ℚ) :
    optToWithTop (optMin a b) = min (optToWithTop a) (optToWithTop b) := by
  cases a with
  | none => cases b <;> simp [optMin, optToWithTop]
  | some x =>
    cases b with
    | none => simp [optMin, optToWithTop]
    | some y =>
      dsimp only [optMin, optToWithTop]
      split_ifs with h
      · exact (min_eq_left (WithTop.coe_le_coe.2 h)).symm
      · exact (min_eq_right (WithTop.coe_le_coe.2 (le_of_not_ge h))).symm

theorem optMin_eq_none_iff (a b : Option ℚ) : optMin a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optMin]

theorem optMax_eq_none_iff (a b : Option ℚ) : optMax a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optMax]

theorem optMin_mem_or (a b : Option ℚ) : optMin a b = a ∨ optMin a b = b := by
  cases a <;> cases b <;> dsimp only [optMin]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem optMax_mem_or (a b : Option ℚ) : optMax a b = a ∨ optMax a b = b := by
  cases a <;> cases b <;> dsimp only [optMax]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem foldl_optMin_toWithTop (l : List (Option ℚ)) (acc : Option ℚ) :
    optToWithTop (l.foldl optMin acc) =
      min (optToWithTop acc) (l.foldr (fun x y => min (optToWithTop x) y) ⊤) := by
  induction l generalizing acc with
  | nil => simp [optToWithTop]
  | cons a l ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, optToWithTop_optMin, min_assoc]

theorem optToWithTop_optMinFold_eq_finset_inf {α : Type*} [DecidableEq α]
    (l : List α) (f : α → Option ℚ) :
    optToWithTop (optMinFold (l.map f)) =
      l.toFinset.inf fun a => optToWithTop (f a) := by
  rw [optMinFold, foldl_optMin_toWithTop]
  simp only [optToWithTop, min_eq_right le_top]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.inf_insert, ih]

private theorem foldl_optMax_spec (l : List (Option ℚ)) (acc : Option ℚ) :
    (l.foldl optMax acc = none ↔ acc = none ∧ ∀ x ∈ l, x = none) ∧
    (∀ q : ℚ, l.foldl optMax acc = some q →
      (acc = some q ∨ some q ∈ l) ∧
      (∀ a : ℚ, acc = some a → a ≤ q) ∧
      (∀ a : ℚ, some a ∈ l → a ≤ q)) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨by simp, fun q hq => ?_⟩
    simp only [List.foldl_nil] at hq
    exact ⟨Or.inl hq, fun a ha => by rw [hq] at ha; exact le_of_eq (Option.some.inj ha).symm,
      fun _ ha => by simp at ha⟩
  | cons x xs ih =>
    obtain ⟨hnone, hsome⟩ := ih (optMax acc x)
    constructor
    · rw [List.foldl_cons, hnone, optMax_eq_none_iff]
      simp [and_assoc]
    · intro q hq
      rw [List.foldl_cons] at hq
      obtain ⟨hmem, hacc, hxs⟩ := hsome q hq
      have hle_acc : ∀ a : ℚ, acc = some a → a ≤ q := fun a ha => by
        cases x with
        | none => exact hacc a (by simp [optMax, ha])
        | some b =>
          have h1 := hacc (if a ≤ b then b else a) (by simp [optMax, ha])
          split_ifs at h1 with hab
          · exact hab.trans h1
          · exact h1
      have hle_x : ∀ a : ℚ, x = some a → a ≤ q := fun a ha => by
        cases acc with
        | none => exact hacc a (by simp [optMax, ha])
        | some b =>
          have h1 := hacc (if b ≤ a then a else b) (by simp [optMax, ha])
          split_ifs at h1 with hba
          · exact h1
          · exact (le_of_not_ge hba).trans h1
      refine ⟨?_, hle_acc, fun a ha => ?_⟩
      · rcases hmem with h1 | h2
        · rcases optMax_mem_or acc x with hopt | hopt
          · exact Or.inl (hopt.symm.trans h1)
          · exact Or.inr ((hopt.symm.trans h1) ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem x h2)
      · rcases List.mem_cons.1 ha with rfl | hmem_xs
        · exact hle_x a rfl
        · exact hxs a hmem_xs

theorem optMaxFold_eq_none_iff (l : List (Option ℚ)) :
    optMaxFold l = none ↔ ∀ x ∈ l, x = none := by
  simpa [optMaxFold] using (foldl_optMax_spec l none).1

theorem optMaxFold_eq_some_iff (l : List (Option ℚ)) (q : ℚ) :
    optMaxFold l = some q ↔ some q ∈ l ∧ ∀ a : ℚ, some a ∈ l → a ≤ q := by
  constructor
  · intro hq
    obtain ⟨hmem, _, hle⟩ := (foldl_optMax_spec l none).2 q hq
    exact ⟨hmem.resolve_left (by simp), hle⟩
  · rintro ⟨hq_mem, hle⟩
    cases hres : optMaxFold l with
    | none =>
      have := (optMaxFold_eq_none_iff l).1 hres (some q) hq_mem
      simp at this
    | some r =>
      obtain ⟨hr_mem, _, hr_le⟩ := (foldl_optMax_spec l none).2 r hres
      have h1 : q ≤ r := hr_le q hq_mem
      have h2 : r ≤ q := hle r (hr_mem.resolve_left (by simp))
      exact congrArg some (le_antisymm h2 h1)

theorem optMinFold_eq_some_iff (l : List (Option ℚ)) (q : ℚ) :
    optMinFold l = some q ↔ some q ∈ l ∧ ∀ a : ℚ, some a ∈ l → q ≤ a := by
  have hinf := optToWithTop_optMinFold_eq_finset_inf l id
  rw [List.map_id] at hinf
  change optToWithTop (optMinFold l) = l.toFinset.inf optToWithTop at hinf
  constructor
  · intro hq
    rw [hq] at hinf
    have hq_le : ∀ a : ℚ, some a ∈ l → q ≤ a := fun a ha => by
      have hle : optToWithTop (some q) ≤ optToWithTop (some a) := by
        rw [hinf]
        exact Finset.inf_le (f := optToWithTop) (List.mem_toFinset.2 ha)
      exact WithTop.coe_le_coe.1 hle
    have hne : l.toFinset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.inf_empty] at hinf
      exact WithTop.coe_ne_top hinf
    obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_inf l.toFinset hne optToWithTop
    rw [hx_eq] at hinf
    cases x with
    | none => exact (WithTop.coe_ne_top hinf).elim
    | some r =>
      have hr : q = r := WithTop.coe_injective hinf
      subst hr
      exact ⟨List.mem_toFinset.1 hx_mem, hq_le⟩
  · rintro ⟨hq_mem, hle⟩
    have hinf_eq : l.toFinset.inf optToWithTop = (q : WithTop ℚ) := by
      apply le_antisymm
      · exact Finset.inf_le (List.mem_toFinset.2 hq_mem)
      · rw [Finset.le_inf_iff]
        intro x hx
        cases x with
        | none => exact le_top
        | some a => exact WithTop.coe_le_coe.2 (hle a (List.mem_toFinset.1 hx))
    rw [hinf_eq] at hinf
    cases hres : optMinFold l with
    | none => rw [hres] at hinf; exact (WithTop.coe_ne_top hinf.symm).elim
    | some r => rw [hres] at hinf; exact congrArg some (WithTop.coe_injective hinf)

/-! ### Executable Hall-condition checks for fixed `k` -/

/-- Executable check that `mat` has at least `k` nonnegative rows of uniform length `m`, and
its first `k` rows satisfy Hall's condition on their active goods. -/
@[expose] def isValidPrefixHallB (k : ℕ) (mat : List (List ℚ)) : Bool :=
  let m := matNumGoods mat
  decide (k ≤ mat.length) &&
    (mat.all fun row => (row.length == m) && row.all fun q => decide (0 ≤ q)) &&
    (List.range k).sublists.all fun S =>
      decide (S.length ≤ (List.range m).countP fun g =>
        S.any fun i => decide (0 < matGet mat i g))

/-- Executable check that `mat` is a valid `n × m` nonnegative matrix satisfying `IsValidInstance`
and `SatisfiesHallCondition`. -/
@[expose] def isValidHallMatrixB (n : ℕ) (mat : List (List ℚ)) : Bool :=
  let m := matNumGoods mat
  isValidMatrixB n mat &&
    ((List.range m).all fun g => (List.range n).any fun i => decide (0 < matGet mat i g)) &&
    (List.range n).sublists.all fun S =>
      decide (S.length ≤ (List.range m).countP fun g =>
        S.any fun i => decide (0 < matGet mat i g))

theorem finset_to_sublist_range {k : ℕ} (S : Finset (Fin k)) :
    ∃ L ∈ (List.range k).sublists, L.Nodup ∧ L.length = S.card ∧
      ∀ i : ℕ, i ∈ L ↔ ∃ hi : i < k, (⟨i, hi⟩ : Fin k) ∈ S := by
  let L := (List.range k).filter fun i =>
    if hi : i < k then decide ((⟨i, hi⟩ : Fin k) ∈ S) else false
  refine ⟨L, List.mem_sublists.2 (List.filter_sublist), List.nodup_range.filter _, ?_, ?_⟩
  · have hmem : ∀ i : ℕ, i ∈ L ↔ ∃ hi : i < k, (⟨i, hi⟩ : Fin k) ∈ S := by
      intro i
      simp only [L, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hi, hdec⟩
        rw [dite_eq_left hi] at hdec
        exact ⟨hi, of_decide_eq_true hdec⟩
      · rintro ⟨hi, hS⟩
        exact ⟨hi, by rw [dite_eq_left hi]; exact decide_eq_true hS⟩
    have hcard : L.toFinset = S.map ⟨Fin.val, Fin.val_injective⟩ := by
      ext i
      simp only [List.mem_toFinset, hmem, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hi, hS⟩ => ⟨⟨i, hi⟩, hS, rfl⟩, fun ⟨a, hS, hEq⟩ => ⟨hEq ▸ a.isLt, hEq ▸ hS⟩⟩
    have hlen : L.length = L.toFinset.card := (List.toFinset_card_of_nodup
      (List.nodup_range.filter _)).symm
    rw [hlen, hcard, Finset.card_map]
  · intro i
    simp only [L, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hi, hdec⟩
      rw [dite_eq_left hi] at hdec
      exact ⟨hi, of_decide_eq_true hdec⟩
    · rintro ⟨hi, hS⟩
      exact ⟨hi, by rw [dite_eq_left hi]; exact decide_eq_true hS⟩

theorem sublist_range_to_finset {k : ℕ} {L : List ℕ} (hL : L ∈ (List.range k).sublists) :
    L.Nodup ∧ (∀ i ∈ L, i < k) ∧
      ∃ S : Finset (Fin k), S.card = L.length ∧
        ∀ i : Fin k, i ∈ S ↔ i.val ∈ L := by
  have hsub : List.Sublist L (List.range k) := List.mem_sublists.1 hL
  have hnodup : L.Nodup := List.nodup_range.sublist hsub
  have hlt : ∀ i ∈ L, i < k := fun i hi => List.mem_range.1 (hsub.subset hi)
  let S : Finset (Fin k) := Finset.univ.filter fun i => i.val ∈ L
  refine ⟨hnodup, hlt, S, ?_, fun i => by simp [S]⟩
  have hmap : S.map ⟨Fin.val, Fin.val_injective⟩ = L.toFinset := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, S, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset]
    exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun hx => ⟨⟨x, hlt x hx⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, List.toFinset_card_of_nodup hnodup]

theorem countP_range_eq_card_filter {m : ℕ} (p : ℕ → Bool) :
    (List.range m).countP p = (Finset.univ.filter fun g : Fin m => p g.val = true).card := by
  rw [List.countP_eq_length_filter]
  let fl := (List.range m).filter p
  have hnodup : fl.Nodup := List.nodup_range.filter _
  have hmap : (Finset.univ.filter fun g : Fin m => p g.val = true).map
      ⟨Fin.val, Fin.val_injective⟩ = fl.toFinset := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset, fl, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨g, hg, hEq⟩ => ⟨hEq ▸ g.isLt, hEq ▸ hg⟩, fun ⟨hx, hp⟩ => ⟨⟨x, hx⟩, hp, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, List.toFinset_card_of_nodup hnodup]

theorem isValidPrefixHallB_of_hall {n m : ℕ} {mat : List (List ℚ)}
    (hmat : IsValidMatrix n m mat) (hn : 0 < n)
    (hhall : SatisfiesHallCondition (matrixToValuation mat hmat))
    {k : ℕ} (hk : k ≤ n) :
    isValidPrefixHallB k mat = true := by
  have hm : matNumGoods mat = m := matNumGoods_eq_of_isValidMatrix hn hmat
  simp only [isValidPrefixHallB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, hm]
  refine ⟨⟨hmat.1.symm ▸ hk, fun row hrow => ⟨(hmat.2 row hrow).1, (hmat.2 row hrow).2⟩⟩,
    fun L hL => ?_⟩
  obtain ⟨_, _, S, hScard, hSmem⟩ := sublist_range_to_finset hL
  rw [← hScard, countP_range_eq_card_filter]
  let Sfull : Finset (Fin n) := S.map ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hcard_eq : S.card = Sfull.card := (Finset.card_map _).symm
  rw [hcard_eq]
  refine (hhall Sfull).trans (Finset.card_le_card fun g hg => ?_)
  obtain ⟨i, hi, hpos⟩ := mem_valNeighbors.1 hg
  obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, decide_eq_true_eq]
  exact ⟨i'.val, (hSmem i').1 hi', hpos⟩

theorem isValidHallMatrixB_eq_true_iff {n : ℕ} (mat : List (List ℚ)) :
    isValidHallMatrixB n mat = true ↔
      ∃ hmat : IsValidMatrix n (matNumGoods mat) mat,
        IsValidInstance (matrixToValuation mat hmat) ∧
        SatisfiesHallCondition (matrixToValuation mat hmat) := by
  constructor
  · intro h
    simp only [isValidHallMatrixB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.mem_range] at h
    have hmat : IsValidMatrix n (matNumGoods mat) mat :=
      (isValidMatrixB_eq_true_iff mat).1 h.1.1
    refine ⟨hmat, ?_, ?_⟩
    · refine ⟨fun g => ?_, fun i => ?_⟩
      · obtain ⟨i, hi, hpos⟩ := h.1.2 g.val g.isLt
        exact ⟨⟨i, hi⟩, hpos⟩
      · obtain ⟨L, hLmem, _, hLlen, hLiff⟩ := finset_to_sublist_range ({i} : Finset (Fin n))
        have hle := h.2 L hLmem
        rw [hLlen, Finset.card_singleton, countP_range_eq_card_filter] at hle
        obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hle)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
          decide_eq_true_eq] at hg
        obtain ⟨j, hjL, hpos⟩ := hg
        obtain ⟨hj_lt, hj_eq⟩ := (hLiff j).1 hjL
        have hj_eq' : (⟨j, hj_lt⟩ : Fin n) = i := Finset.mem_singleton.1 hj_eq
        exact ⟨g, by simpa [matrixToValuation, ← hj_eq'] using hpos⟩
    · intro S
      obtain ⟨L, hLmem, _, hLlen, hLiff⟩ := finset_to_sublist_range S
      have hle := h.2 L hLmem
      rw [hLlen, countP_range_eq_card_filter] at hle
      refine hle.trans (Finset.card_le_card fun g hg => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
        decide_eq_true_eq] at hg
      obtain ⟨j, hjL, hpos⟩ := hg
      obtain ⟨hj_lt, hjS⟩ := (hLiff j).1 hjL
      exact mem_valNeighbors.2 ⟨⟨j, hj_lt⟩, hjS, hpos⟩
  · rintro ⟨hmat, hvalid, hhall⟩
    simp only [isValidHallMatrixB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.mem_range]
    refine ⟨⟨(isValidMatrixB_eq_true_iff mat).2 hmat, fun g hg => ?_⟩, fun L hL => ?_⟩
    · obtain ⟨i, hpos⟩ := hvalid.1 ⟨g, hg⟩
      exact ⟨i.val, i.isLt, hpos⟩
    · obtain ⟨_, _, S, hScard, hSmem⟩ := sublist_range_to_finset hL
      rw [← hScard, countP_range_eq_card_filter]
      refine (hhall S).trans (Finset.card_le_card fun g hg => ?_)
      obtain ⟨i, hi, hpos⟩ := mem_valNeighbors.1 hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨i.val, (hSmem i).1 hi, hpos⟩

theorem isValidPrefixHallB_to_prefix {k m : ℕ} {mat : List (List ℚ)}
    (h : isValidPrefixHallB k mat = true) (hm : matNumGoods mat = m) :
    ∃ hmat : IsValidMatrix k m (mat.take k),
      ∀ S : Finset (Fin k),
        S.card ≤ (valNeighbors (matrixToValuation (mat.take k) hmat) S).card := by
  simp only [isValidPrefixHallB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, hm] at h
  have hmat : IsValidMatrix k m (mat.take k) := by
    refine ⟨by simp [h.1.1], fun row hrow => h.1.2 row (List.mem_of_mem_take hrow)⟩
  refine ⟨hmat, fun S => ?_⟩
  obtain ⟨L, hLmem, _, hLlen, hLiff⟩ := finset_to_sublist_range S
  have hle := h.2 L hLmem
  rw [hLlen, countP_range_eq_card_filter] at hle
  refine hle.trans (Finset.card_le_card fun g hg => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨j, hjL, hpos⟩ := hg
  obtain ⟨hj_lt, hjS⟩ := (hLiff j).1 hjL
  have hget : matGet (mat.take k) j g.val = matGet mat j g.val := by
    simp [matGet, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj_lt]
  exact mem_valNeighbors.2 ⟨⟨j, hj_lt⟩, hjS, by simpa [matrixToValuation, hget] using hpos⟩

end MatrixAndPrimitives

/-! ### State correspondence and executable Algorithms 2–3 -/

section ExecutableAlgorithms

/-- Correspondence between mathematical state `(A, p)` on `k` agents and `m` goods and the
list state `(owner, prices) : List ℕ × List ℚ`. -/
structure StateRel {k m : ℕ} (A : BundleAllocation k m) (p : Fin m → ℚ)
    (st : List ℕ × List ℚ) : Prop where
  /-- Ownership list has length `m`. -/
  owner_len : st.1.length = m
  /-- Price list has length `m`. -/
  price_len : st.2.length = m
  /-- Good `g` belongs to agent `i`'s bundle iff `owner[g] = i`. -/
  owner_spec : ∀ (i : Fin k) (g : Fin m), g ∈ A.bundle i ↔ st.1.getD g.val k = i.val
  /-- Unallocated goods carry sentinel owner `k`. -/
  owner_unalloc : ∀ (g : Fin m), g ∉ A.allocatedGoods → st.1.getD g.val k = k
  /-- Price list entry `g` equals `p g`. -/
  price_spec : ∀ (g : Fin m), st.2.getD g.val 0 = p g

theorem StateRel.owner_lt_iff {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) (g : Fin m) :
    st.1.getD g.val k < k ↔ g ∈ A.allocatedGoods := by
  by_cases hg : g ∈ A.allocatedGoods
  · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
    rw [(hrel.owner_spec i g).1 hi]
    exact ⟨fun _ => hg, fun _ => i.isLt⟩
  · rw [hrel.owner_unalloc g hg]
    exact ⟨fun h => (Nat.lt_irrefl k h).elim, fun h => (hg h).elim⟩

theorem StateRel.owner_le {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) {x : ℕ} (hx : x ∈ st.1) : x ≤ k := by
  obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
  have hg' : g < m := hrel.owner_len ▸ hg
  have hget : st.1.getD g k = st.1[g] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  rw [← hget]
  by_cases hall : (⟨g, hg'⟩ : Fin m) ∈ A.allocatedGoods
  · exact ((hrel.owner_lt_iff ⟨g, hg'⟩).2 hall).le
  · exact (hrel.owner_unalloc ⟨g, hg'⟩ hall).le

/-- Spending of agent `i` in list state `(owner, prices)`. -/
@[expose] def spendingList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) : ℚ :=
  ratListSum ((List.range m).map fun g =>
    if owner.getD g k == i then prices.getD g 0 else 0)

/-- Maximum price of a good in agent `i`'s bundle (`none` if empty). -/
@[expose] def maxBundlePriceList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) : Option ℚ :=
  optMaxFold ((List.range m).map fun g =>
    if owner.getD g k == i then some (prices.getD g 0) else none)

/-- `hatPrice` of agent `i` in list state `(owner, prices)`. -/
@[expose] def hatPriceList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) : ℚ :=
  match maxBundlePriceList k m owner prices i with
  | none => 0
  | some mx => spendingList k m owner prices i - mx

/-- Minimum spending across agents `0, ..., k - 1`. -/
@[expose] def minSpendingList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) : ℚ :=
  (optMinFold ((List.range k).map fun i => some (spendingList k m owner prices i))).getD 0

/-- Maximum `hatPrice` across agents `0, ..., k - 1`. -/
@[expose] def maxViolationList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) : ℚ :=
  (optMaxFold ((List.range k).map fun i => some (hatPriceList k m owner prices i))).getD 0

/-- Membership in `minSpenderSet` (`L`). -/
@[expose] def inMinSpenderList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) : Bool :=
  decide (spendingList k m owner prices i = minSpendingList k m owner prices)

/-- Membership in `maxViolatorSet` (`K`). -/
@[expose] def inMaxViolatorList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) : Bool :=
  decide (hatPriceList k m owner prices i = maxViolationList k m owner prices)

/-- MBB ratio `α_i` over active goods (`owner[g] < k`). -/
@[expose] def mbbRatioList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (i : ℕ) : ℚ :=
  (optMaxFold ((List.range m).map fun g =>
    if decide (owner.getD g k < k) then some (matGet mat i g / prices.getD g 0) else none)).getD 0

/-- Membership of good `g` in `mbbSetOn` for agent `i`. -/
@[expose] def inMbbSetList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (i g : ℕ) : Bool :=
  decide (owner.getD g k < k) &&
    decide (matGet mat i g / prices.getD g 0 = mbbRatioList k m mat owner prices i)

/-- Directed step `u → v` in the augmented MBB graph. -/
@[expose] def augStepList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (u v : ℕ) : Bool :=
  (List.range m).any fun g =>
    inMbbSetList k m mat owner prices u g && (owner.getD g k == v)

/-- Initial distance vector for `augDist` from `minSpenderSet`. -/
@[expose] def augDistInitList (k m : ℕ) (owner : List ℕ) (prices : List ℚ) : List ℕ :=
  (List.range k).map fun i => if inMinSpenderList k m owner prices i then 0 else k

/-- One Bellman–Ford relaxation step on distance list `d` (length `k`). -/
@[expose] def augDistStepList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (d : List ℕ) : List ℕ :=
  (List.range k).map fun v =>
    (List.range k).foldl (fun acc u =>
      if augStepList k m mat owner prices u v then min acc (min k (d.getD u k + 1)) else acc)
      (d.getD v k)

/-- Shortest-path distance vector from `minSpenderSet` after `k` Bellman–Ford steps. -/
@[expose] def augDistList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ) :
    List ℕ :=
  (augDistStepList k m mat owner prices)^[k] (augDistInitList k m owner prices)

/-- Whether some agent in `maxViolatorSet` is reachable (`dist < k`). -/
@[expose] def hasReachableViolatorList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) : Bool :=
  let dist := augDistList k m mat owner prices
  (List.range k).any fun j =>
    inMaxViolatorList k m owner prices j && decide (dist.getD j k < k)

/-- Bounded backward reconstruction of the canonical shortest path of length `r` ending at `target`.
-/
@[expose] def reconstructPathBounded (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (dist : List ℕ) : ℕ → ℕ → ℕ → List ℕ × List ℕ
  | 0, _, target => ([target], [])
  | fuel + 1, r, target =>
    if r == 0 then
      ([target], [])
    else
      let u := ((List.range k).find? fun u =>
        (dist.getD u k == r - 1) && augStepList k m mat owner prices u target).getD 0
      let g := ((List.range m).find? fun g =>
        inMbbSetList k m mat owner prices u g && (owner.getD g k == target)).getD 0
      let prev := reconstructPathBounded k m mat owner prices dist fuel (r - 1) u
      (prev.1 ++ [target], prev.2 ++ [g])

/-- Minimum distance among reachable agents in `maxViolatorSet` (defaults to `k`). -/
@[expose] def minViolatorDistList (k m : ℕ) (owner : List ℕ) (prices : List ℚ)
    (dist : List ℕ) : ℕ :=
  (List.range k).foldl (fun acc j =>
    if inMaxViolatorList k m owner prices j && decide (dist.getD j k < k) then
      min acc (dist.getD j k)
    else acc) k

/-- Executable Algorithm 3 (`Transfer`) returning the updated ownership list. -/
@[expose] def transferStepList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) : List ℕ :=
  let dist := augDistList k m mat owner prices
  let minD := minViolatorDistList k m owner prices dist
  let target := ((List.range k).find? fun j =>
    inMaxViolatorList k m owner prices j && (dist.getD j k == minD)).getD 0
  let path := reconstructPathBounded k m mat owner prices dist k minD target
  let pathAgents := path.1
  let pathGoods := path.2
  let maxV := maxViolationList k m owner prices
  let a := match (List.range k).find? fun r =>
      decide (r < minD) &&
      decide (maxV ≤ spendingList k m owner prices (pathAgents.getD (r + 1) 0) -
        prices.getD (pathGoods.getD r 0) 0) with
    | some r => r + 1
    | none => minD
  let b := (List.range k).foldl (fun acc r =>
    if decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
        decide (spendingList k m owner prices (pathAgents.getD r 0) +
          prices.getD (pathGoods.getD r 0) 0 -
          prices.getD (pathGoods.getD (r - 1) 0) 0 ≤ maxV) then r else acc) 0
  if decide (b < a) && decide (a ≤ minD) then
    (List.range m).map fun g =>
      match (List.range k).find? fun c =>
          decide (b ≤ c) && decide (c < a) && decide (c < minD) &&
            (pathGoods.getD c m == g) with
      | some c => pathAgents.getD c k
      | none => owner.getD g k
  else
    owner

/-- Executable `β₁` as `Option ℚ`. -/
@[expose] def beta1List (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (dist : List ℕ) : Option ℚ :=
  optMinFold ((List.range k).map fun j =>
    if decide (dist.getD j k < k) then
      let αj := mbbRatioList k m mat owner prices j
      optMinFold ((List.range m).map fun g =>
        let inRM := decide (owner.getD g k < k) &&
          (List.range k).any fun i =>
            decide (dist.getD i k < k) && inMbbSetList k m mat owner prices i g
        if decide (owner.getD g k < k) && !inRM && decide (0 < matGet mat j g) then
          some (prices.getD g 0 * αj / matGet mat j g)
        else none)
    else none)

/-- Executable `β₂` as `Option ℚ`. -/
@[expose] def beta2List (k m : ℕ) (owner : List ℕ) (prices : List ℚ)
    (dist : List ℕ) : Option ℚ :=
  let maxV := maxViolationList k m owner prices
  optMinFold ((List.range k).map fun j =>
    let hp := hatPriceList k m owner prices j
    if decide (dist.getD j k < k) && decide (0 < hp) then some (maxV / hp) else none)

/-- Executable `β₃` as `Option ℚ`. -/
@[expose] def beta3List (k m : ℕ) (owner : List ℕ) (prices : List ℚ) : Option ℚ :=
  let sp := spendingList k m owner prices (k - 1)
  if decide (0 < sp) then some (maxViolationList k m owner prices / sp) else none

/-- Executable price-increasing step of Algorithm 2. -/
@[expose] def priceIncreaseStepList (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) : List ℚ :=
  let dist := augDistList k m mat owner prices
  let b1 := beta1List k m mat owner prices dist
  let b2 := beta2List k m owner prices dist
  let b3 := beta3List k m owner prices
  let β := (optMin b1 (optMin b2 b3)).getD 1
  (List.range m).map fun g =>
    let inRM := decide (owner.getD g k < k) &&
      (List.range k).any fun i =>
        decide (dist.getD i k < k) && inMbbSetList k m mat owner prices i g
    if inRM then β * prices.getD g 0 else prices.getD g 0

/-- Executable single iteration of Algorithm 2 (`FindSolution`). -/
@[expose] def findSolutionStepList (k : ℕ) (mat : List (List ℚ))
    (st : List ℕ × List ℚ) : List ℕ × List ℚ :=
  if k == 0 then st
  else
    let m := matNumGoods mat
    let owner := st.1
    let prices := st.2
    if decide (maxViolationList k m owner prices ≤ minSpendingList k m owner prices) then
      st
    else if hasReachableViolatorList k m mat owner prices then
      (transferStepList k m mat owner prices, prices)
    else
      (owner, priceIncreaseStepList k m mat owner prices)

/-- Polynomial iteration upper bound `(k - 1) * (m + k) ^ k ≥ findSolutionFuel k m`. -/
@[expose] def fuelUpper (k m : ℕ) : ℕ :=
  (k - 1) * (m + k) ^ k

theorem findSolutionFuel_le_fuelUpper (k m : ℕ) :
    findSolutionFuel k m ≤ fuelUpper k m := by
  rw [findSolutionFuel_eq_mul_choose]
  dsimp only [fuelUpper]
  exact Nat.mul_le_mul_left (k - 1) (Nat.choose_le_pow (m + k) k)

/-- Executable Algorithm 2 (`FindSolution`) with Hall-guarded polynomial fuel. -/
@[expose] def findSolutionList (k : ℕ) (mat : List (List ℚ))
    (st : List ℕ × List ℚ) : List ℕ × List ℚ :=
  let steps := if isValidPrefixHallB k mat then fuelUpper k (matNumGoods mat) else 0
  (findSolutionStepList k mat)^[steps] st

/-- Executable owner update when adding agent `k` in Algorithm 1. -/
@[expose] def addAgentOwnerList (k : ℕ) (mat : List (List ℚ)) (ownerPrev : List ℕ) : List ℕ :=
  let m := matNumGoods mat
  (List.range m).map fun g =>
    if decide (ownerPrev.getD g k < k) then ownerPrev.getD g k
    else if decide (0 < matGet mat k g) then k
    else k + 1

/-- Executable initial price assignment for `newGoods` of agent `k` in Algorithm 1. -/
@[expose] def initPriceForNewList (k : ℕ) (mat : List (List ℚ))
    (ownerPrev : List ℕ) (pricesPrev : List ℚ) : List ℚ :=
  let m := matNumGoods mat
  let minP := (optMinFold ((List.range m).map fun g =>
    if decide (ownerPrev.getD g k < k) then some (pricesPrev.getD g 0) else none)).getD 1
  let maxV := (optMaxFold ((List.range m).map fun g => some (matGet mat k g))).getD 1
  (List.range m).map fun g =>
    if !decide (ownerPrev.getD g k < k) && decide (0 < matGet mat k g) then
      matGet mat k g * minP / ((m : ℚ) * maxV)
    else
      pricesPrev.getD g 0

/-- Executable outer loop of Algorithm 1 across the first `k` agents. -/
@[expose] def mainAlgorithmListAux : ℕ → List (List ℚ) → List ℕ × List ℚ
  | 0, mat => (List.replicate (matNumGoods mat) 0, List.replicate (matNumGoods mat) 1)
  | k + 1, mat =>
    let prev := mainAlgorithmListAux k mat
    let ownerInit := addAgentOwnerList k mat prev.1
    let pricesInit := initPriceForNewList k mat prev.1 prev.2
    findSolutionList (k + 1) mat (ownerInit, pricesInit)

/-- Executable Algorithm 1 (`Main Algorithm`) returning the length-`m` ownership list on valid
Hall-condition matrices (and `[]` on invalid inputs). -/
@[expose] def mainAlgorithmList (n : ℕ) (mat : List (List ℚ)) : List ℕ :=
  if isValidHallMatrixB n mat then (mainAlgorithmListAux n mat).1 else []

/-! ### Semantic equation and projection API lemmas for list definitions -/

theorem matNumGoods_eq_headD (mat : List (List ℚ)) :
    matNumGoods mat = (mat.headD []).length :=
  rfl

theorem matNumGoods_nil : matNumGoods [] = 0 :=
  rfl

theorem matNumGoods_cons (r : List ℚ) (rs : List (List ℚ)) :
    matNumGoods (r :: rs) = r.length :=
  rfl

theorem matGet_eq_getD (mat : List (List ℚ)) (i g : ℕ) :
    matGet mat i g = (mat.getD i []).getD g 0 :=
  rfl

theorem matrixToValuation_weight {n m : ℕ} (mat : List (List ℚ)) (h : IsValidMatrix n m mat)
    (i : Fin n) (g : Fin m) :
    (matrixToValuation mat h).weight i g = matGet mat i.val g.val :=
  rfl

theorem isValidMatrixB_eq_and (n : ℕ) (mat : List (List ℚ)) :
    isValidMatrixB n mat =
      ((mat.length == n) &&
        mat.all fun row => (row.length == matNumGoods mat) && row.all fun q => decide (0 ≤ q)) :=
  rfl

theorem isValidPrefixHallB_eq_and (k : ℕ) (mat : List (List ℚ)) :
    isValidPrefixHallB k mat =
      (let m := matNumGoods mat
      decide (k ≤ mat.length) &&
        (mat.all fun row => (row.length == m) && row.all fun q => decide (0 ≤ q)) &&
        (List.range k).sublists.all fun S =>
          decide (S.length ≤ (List.range m).countP fun g =>
            S.any fun i => decide (0 < matGet mat i g))) :=
  rfl

theorem isValidHallMatrixB_eq_and (n : ℕ) (mat : List (List ℚ)) :
    isValidHallMatrixB n mat =
      (let m := matNumGoods mat
      isValidMatrixB n mat &&
        ((List.range m).all fun g => (List.range n).any fun i => decide (0 < matGet mat i g)) &&
        (List.range n).sublists.all fun S =>
          decide (S.length ≤ (List.range m).countP fun g =>
            S.any fun i => decide (0 < matGet mat i g))) :=
  rfl

theorem ratListSum_eq_foldl (l : List ℚ) : ratListSum l = l.foldl (· + ·) 0 :=
  rfl

theorem optMin_eq_match (a b : Option ℚ) :
    optMin a b =
      match a, b with
      | none, y => y
      | some x, none => some x
      | some x, some y => some (if x ≤ y then x else y) :=
  rfl

theorem optMax_eq_match (a b : Option ℚ) :
    optMax a b =
      match a, b with
      | none, y => y
      | some x, none => some x
      | some x, some y => some (if x ≤ y then y else x) :=
  rfl

theorem optMinFold_eq_foldl (l : List (Option ℚ)) : optMinFold l = l.foldl optMin none :=
  rfl

theorem optMaxFold_eq_foldl (l : List (Option ℚ)) : optMaxFold l = l.foldl optMax none :=
  rfl

theorem optMaxFold_nil : optMaxFold [] = none :=
  rfl

theorem optToWithTop_none : optToWithTop none = ⊤ :=
  rfl

theorem optToWithTop_some (q : ℚ) : optToWithTop (some q) = (q : WithTop ℚ) :=
  rfl

theorem spendingList_eq_sum (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) :
    spendingList k m owner prices i =
      ratListSum ((List.range m).map fun g =>
        if owner.getD g k == i then prices.getD g 0 else 0) :=
  rfl

theorem maxBundlePriceList_eq_fold (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) :
    maxBundlePriceList k m owner prices i =
      optMaxFold ((List.range m).map fun g =>
        if owner.getD g k == i then some (prices.getD g 0) else none) :=
  rfl

theorem hatPriceList_eq_match (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) :
    hatPriceList k m owner prices i =
      match maxBundlePriceList k m owner prices i with
      | none => 0
      | some mx => spendingList k m owner prices i - mx :=
  rfl

theorem minSpendingList_eq_getD (k m : ℕ) (owner : List ℕ) (prices : List ℚ) :
    minSpendingList k m owner prices =
      (optMinFold ((List.range k).map fun i => some (spendingList k m owner prices i))).getD 0 :=
  rfl

theorem maxViolationList_eq_getD (k m : ℕ) (owner : List ℕ) (prices : List ℚ) :
    maxViolationList k m owner prices =
      (optMaxFold ((List.range k).map fun i => some (hatPriceList k m owner prices i))).getD 0 :=
  rfl

theorem inMinSpenderList_eq_decide (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) :
    inMinSpenderList k m owner prices i =
      decide (spendingList k m owner prices i = minSpendingList k m owner prices) :=
  rfl

theorem inMaxViolatorList_eq_decide (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (i : ℕ) :
    inMaxViolatorList k m owner prices i =
      decide (hatPriceList k m owner prices i = maxViolationList k m owner prices) :=
  rfl

theorem mbbRatioList_eq_getD (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (i : ℕ) :
    mbbRatioList k m mat owner prices i =
      (optMaxFold ((List.range m).map fun g =>
        if decide (owner.getD g k < k) then
          some (matGet mat i g / prices.getD g 0)
        else none)).getD 0 :=
  rfl

theorem inMbbSetList_eq_and (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (i g : ℕ) :
    inMbbSetList k m mat owner prices i g =
      (decide (owner.getD g k < k) &&
        decide (matGet mat i g / prices.getD g 0 = mbbRatioList k m mat owner prices i)) :=
  rfl

theorem augStepList_eq_any (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (u v : ℕ) :
    augStepList k m mat owner prices u v =
      ((List.range m).any fun g =>
        inMbbSetList k m mat owner prices u g && (owner.getD g k == v)) :=
  rfl

theorem augDistInitList_eq_map (k m : ℕ) (owner : List ℕ) (prices : List ℚ) :
    augDistInitList k m owner prices =
      ((List.range k).map fun i => if inMinSpenderList k m owner prices i then 0 else k) :=
  rfl

theorem augDistStepList_eq_map (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (d : List ℕ) :
    augDistStepList k m mat owner prices d =
      ((List.range k).map fun v =>
        (List.range k).foldl (fun acc u =>
          if augStepList k m mat owner prices u v then
            min acc (min k (d.getD u k + 1))
          else acc) (d.getD v k)) :=
  rfl

theorem augDistList_eq_iterate (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) :
    augDistList k m mat owner prices =
      (augDistStepList k m mat owner prices)^[k] (augDistInitList k m owner prices) :=
  rfl

theorem hasReachableViolatorList_eq_any (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) :
    hasReachableViolatorList k m mat owner prices =
      (let dist := augDistList k m mat owner prices
      (List.range k).any fun j =>
        inMaxViolatorList k m owner prices j && decide (dist.getD j k < k)) :=
  rfl

theorem reconstructPathBounded_zero (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (dist : List ℕ) (r target : ℕ) :
    reconstructPathBounded k m mat owner prices dist 0 r target = ([target], []) :=
  rfl

theorem reconstructPathBounded_succ (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) (dist : List ℕ) (fuel r target : ℕ) :
    reconstructPathBounded k m mat owner prices dist (fuel + 1) r target =
      if r == 0 then ([target], [])
      else
        let u := ((List.range k).find? fun u =>
          (dist.getD u k == r - 1) && augStepList k m mat owner prices u target).getD 0
        let g := ((List.range m).find? fun g =>
          inMbbSetList k m mat owner prices u g && (owner.getD g k == target)).getD 0
        let prev := reconstructPathBounded k m mat owner prices dist fuel (r - 1) u
        (prev.1 ++ [target], prev.2 ++ [g]) :=
  rfl

theorem minViolatorDistList_eq_foldl (k m : ℕ) (owner : List ℕ) (prices : List ℚ)
    (dist : List ℕ) :
    minViolatorDistList k m owner prices dist =
      ((List.range k).foldl (fun acc j =>
        if inMaxViolatorList k m owner prices j && decide (dist.getD j k < k) then
          min acc (dist.getD j k)
        else acc) k) :=
  rfl

theorem transferStepList_eq_ite (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) :
    transferStepList k m mat owner prices =
      let dist := augDistList k m mat owner prices
      let minD := minViolatorDistList k m owner prices dist
      let target := ((List.range k).find? fun j =>
        inMaxViolatorList k m owner prices j && (dist.getD j k == minD)).getD 0
      let path := reconstructPathBounded k m mat owner prices dist k minD target
      let pathAgents := path.1
      let pathGoods := path.2
      let maxV := maxViolationList k m owner prices
      let a := match (List.range k).find? fun r =>
          decide (r < minD) &&
          decide (maxV ≤ spendingList k m owner prices (pathAgents.getD (r + 1) 0) -
            prices.getD (pathGoods.getD r 0) 0) with
        | some r => r + 1
        | none => minD
      let b := (List.range k).foldl (fun acc r =>
        if decide (1 ≤ r) && decide (r < a) && decide (r < minD) &&
            decide (spendingList k m owner prices (pathAgents.getD r 0) +
              prices.getD (pathGoods.getD r 0) 0 -
              prices.getD (pathGoods.getD (r - 1) 0) 0 ≤ maxV) then r else acc) 0
      if decide (b < a) && decide (a ≤ minD) then
        (List.range m).map fun g =>
          match (List.range k).find? fun c =>
              decide (b ≤ c) && decide (c < a) && decide (c < minD) &&
                (pathGoods.getD c m == g) with
          | some c => pathAgents.getD c k
          | none => owner.getD g k
      else
        owner :=
  rfl

theorem beta1List_eq_fold (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ) (prices : List ℚ)
    (dist : List ℕ) :
    beta1List k m mat owner prices dist =
      optMinFold ((List.range k).map fun j =>
        if decide (dist.getD j k < k) then
          let αj := mbbRatioList k m mat owner prices j
          optMinFold ((List.range m).map fun g =>
            let inRM := decide (owner.getD g k < k) &&
              (List.range k).any fun i =>
                decide (dist.getD i k < k) && inMbbSetList k m mat owner prices i g
            if decide (owner.getD g k < k) && !inRM && decide (0 < matGet mat j g) then
              some (prices.getD g 0 * αj / matGet mat j g)
            else none)
        else none) :=
  rfl

theorem beta2List_eq_fold (k m : ℕ) (owner : List ℕ) (prices : List ℚ) (dist : List ℕ) :
    beta2List k m owner prices dist =
      (let maxV := maxViolationList k m owner prices
      optMinFold ((List.range k).map fun j =>
        let hp := hatPriceList k m owner prices j
        if decide (dist.getD j k < k) && decide (0 < hp) then some (maxV / hp) else none)) :=
  rfl

theorem beta3List_eq_ite (k m : ℕ) (owner : List ℕ) (prices : List ℚ) :
    beta3List k m owner prices =
      (let sp := spendingList k m owner prices (k - 1)
      if decide (0 < sp) then some (maxViolationList k m owner prices / sp) else none) :=
  rfl

theorem priceIncreaseStepList_eq_map (k m : ℕ) (mat : List (List ℚ)) (owner : List ℕ)
    (prices : List ℚ) :
    priceIncreaseStepList k m mat owner prices =
      let dist := augDistList k m mat owner prices
      let b1 := beta1List k m mat owner prices dist
      let b2 := beta2List k m owner prices dist
      let b3 := beta3List k m owner prices
      let β := (optMin b1 (optMin b2 b3)).getD 1
      (List.range m).map fun g =>
        let inRM := decide (owner.getD g k < k) &&
          (List.range k).any fun i =>
            decide (dist.getD i k < k) && inMbbSetList k m mat owner prices i g
        if inRM then β * prices.getD g 0 else prices.getD g 0 :=
  rfl

theorem findSolutionStepList_eq_ite (k : ℕ) (mat : List (List ℚ)) (st : List ℕ × List ℚ) :
    findSolutionStepList k mat st =
      if k == 0 then st
      else
        let m := matNumGoods mat
        let owner := st.1
        let prices := st.2
        if decide (maxViolationList k m owner prices ≤ minSpendingList k m owner prices) then
          st
        else if hasReachableViolatorList k m mat owner prices then
          (transferStepList k m mat owner prices, prices)
        else
          (owner, priceIncreaseStepList k m mat owner prices) :=
  rfl

theorem fuelUpper_eq_mul_pow (k m : ℕ) : fuelUpper k m = (k - 1) * (m + k) ^ k :=
  rfl

theorem findSolutionList_eq_iterate (k : ℕ) (mat : List (List ℚ)) (st : List ℕ × List ℚ) :
    findSolutionList k mat st =
      (findSolutionStepList k mat)^[if isValidPrefixHallB k mat then
        fuelUpper k (matNumGoods mat) else 0] st :=
  rfl

theorem addAgentOwnerList_eq_map (k : ℕ) (mat : List (List ℚ)) (ownerPrev : List ℕ) :
    addAgentOwnerList k mat ownerPrev =
      ((List.range (matNumGoods mat)).map fun g =>
        if decide (ownerPrev.getD g k < k) then ownerPrev.getD g k
        else if decide (0 < matGet mat k g) then k
        else k + 1) :=
  rfl

theorem initPriceForNewList_eq_map (k : ℕ) (mat : List (List ℚ)) (ownerPrev : List ℕ)
    (pricesPrev : List ℚ) :
    initPriceForNewList k mat ownerPrev pricesPrev =
      let m := matNumGoods mat
      let minP := (optMinFold ((List.range m).map fun g =>
        if decide (ownerPrev.getD g k < k) then some (pricesPrev.getD g 0) else none)).getD 1
      let maxV := (optMaxFold ((List.range m).map fun g => some (matGet mat k g))).getD 1
      (List.range m).map fun g =>
        if !decide (ownerPrev.getD g k < k) && decide (0 < matGet mat k g) then
          matGet mat k g * minP / ((m : ℚ) * maxV)
        else
          pricesPrev.getD g 0 :=
  rfl

theorem mainAlgorithmListAux_zero (mat : List (List ℚ)) :
    mainAlgorithmListAux 0 mat =
      (List.replicate (matNumGoods mat) 0, List.replicate (matNumGoods mat) 1) :=
  rfl

theorem mainAlgorithmListAux_succ (k : ℕ) (mat : List (List ℚ)) :
    mainAlgorithmListAux (k + 1) mat =
      let prev := mainAlgorithmListAux k mat
      findSolutionList (k + 1) mat
        (addAgentOwnerList k mat prev.1, initPriceForNewList k mat prev.1 prev.2) :=
  rfl

theorem mainAlgorithmList_eq_ite (n : ℕ) (mat : List (List ℚ)) :
    mainAlgorithmList n mat =
      if isValidHallMatrixB n mat then (mainAlgorithmListAux n mat).1 else [] :=
  rfl

end ExecutableAlgorithms

end Papers.arxiv_2411_01810
