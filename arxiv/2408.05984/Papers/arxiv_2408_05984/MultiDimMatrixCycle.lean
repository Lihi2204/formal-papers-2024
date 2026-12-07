module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Dun Qiu, "On a family of
   universal cycles for multi-dimensional permutations", arXiv:2408.05984,
   https://arxiv.org/abs/2408.05984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeBruijnCycle
import Mathlib.Data.Fintype.BigOperators

/-!
# Universal Cycles for Multi-Dimensional Matrices and Martin's Greedy Algorithm

This module formalizes the foundational constructions and results of Sections 1.2 and 1.3 of
Sergey Kitaev and Dun Qiu, *"On a family of universal cycles for multi-dimensional permutations"*
(`arXiv:2408.05984`), under standard Lean axioms:

1. **Multi-dimensional matrices and last-axis slice decomposition (Section 1.3)**:
   `MultiDimArray d dims α` represents $d$-dimensional $n_1 \times \cdots \times n_d$ arrays over
   an alphabet `α` as functions `(∀ i : Fin d, Fin (dims i)) → α`. For `1 ≤ d`,
   `MultiDimArray.sliceEquiv` identifies a $d$-dimensional array with an $n_d$-tuple of
   $(d - 1)$-dimensional $n_1 \times \cdots \times n_{d-1}$ arrays, with slice-space cardinality
   `MultiDimArray.card_slice` equal to `|α| ^ (n_1 ⋯ n_{d-1})`.
2. **Cyclic windows, universal cycles, and Theorem 1.2 (Section 1.3)**:
   `MultiDimArray.cyclicSliceWindow` extracts cyclic sliding blocks of depth `n_d` along the last
   axis of a cyclic $d$-dimensional array, `IsMultiDimMatrixUniversalCycle` characterizes
   universal cycles for $d$-dimensional $n_1 \times \cdots \times n_d$ matrices over `α`, and
   `exists_multiDimMatrix_universalCycle` (together with its `{1, ..., k}` specialization
   `exists_multiDimMatrix_universalCycle_fin`) proves Theorem 1.2 by viewing $d$-dimensional
   matrices as words over the alphabet of $(d - 1)$-dimensional slices and applying
   `exists_isDeBruijnSequence`.
3. **Martin's greedy algorithm for de Bruijn sequences (Section 1.2)**:
   `martinGreedyStep`, `martinGreedyIter`, and `martinGreedyCycle` formalize Martin's greedy
   construction starting from `(k - 1)^{n - 1}`, `martinGreedyStep_nodup_windows` proves that each
   greedy extension preserves distinctness of length-`n` factors, and
   `martin_greedy_trace_fin3_len2` and `martin_greedy_example_fin3_len2` verify the ternary
   order-`2` execution `2 → 20 → 200 → 2001 → 20010 → 200102 → 2001021 → 20010211 → 200102112 →
   2001021122 → 200102112`.

## Main declarations

- `MultiDimArray`, `MultiDimArray.card`, `MultiDimArray.sliceEquiv`,
  `MultiDimArray.sliceEquiv_apply`, `MultiDimArray.sliceEquiv_symm_apply`,
  `MultiDimArray.card_slice`
- `MultiDimArray.cyclicSliceWindow`, `MultiDimArray.cyclicSliceWindow_def`,
  `MultiDimArray.sliceEquiv_cyclicSliceWindow`, `IsMultiDimMatrixUniversalCycle`,
  `isMultiDimMatrixUniversalCycle_def`, `isMultiDimMatrixUniversalCycle_iff`
- `exists_multiDimMatrix_universalCycle`, `exists_multiDimMatrix_universalCycle_fin`,
  `IsMultiDimMatrixUniversalCycle.card_windows`
- `martinGreedyStep`, `martinGreedyStep_def`, `martinGreedyStep_eq_some_iff`,
  `martinGreedyStep_eq_none_iff`, `martinGreedyStep_length_of_some`,
  `martinGreedyStep_nodup_windows`, `martinGreedySeed`, `martinGreedyIter`,
  `martinGreedyCycle`, `martin_greedy_trace_fin3_len2`, `martin_greedy_example_fin3_len2`,
  `martin_greedy_example_fin2_len3`
-/

public section

namespace Papers.arxiv_2408_05984

open Finset Function

section MultiDimensionalArrays

/-- A $d$-dimensional $n_1 \times \cdots \times n_d$ array (matrix) over an alphabet `α`, modeled as
a function on multi-indices `∀ i : Fin d, Fin (dims i)`. -/
abbrev MultiDimArray (d : ℕ) (dims : Fin d → ℕ) (α : Type*) : Type _ :=
  (∀ i : Fin d, Fin (dims i)) → α

/-- The total number of $d$-dimensional $n_1 \times \cdots \times n_d$ arrays over a finite
alphabet `α` is `|α| ^ (n_1 ⋯ n_d)`. -/
theorem MultiDimArray.card (d : ℕ) (dims : Fin d → ℕ) (α : Type*) [Fintype α] :
    Fintype.card (MultiDimArray d dims α) = (Fintype.card α) ^ (∏ i : Fin d, dims i) := by
  simp [MultiDimArray]

/-- Last axis index `d - 1` of a `d`-dimensional array (`1 ≤ d`). -/
abbrev lastIndex {d : ℕ} (hd : 1 ≤ d) : Fin d :=
  ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩

/-- Embed a `(d - 1)`-dimensional axis index into the first `d - 1` axes of a `d`-dimensional
array (`1 ≤ d`). -/
abbrev initIndex {d : ℕ} (hd : 1 ≤ d) (i : Fin (d - 1)) : Fin d :=
  ⟨i.1, by have := i.2; omega⟩

/-- When `1 ≤ d` and `i : Fin d` does not satisfy `i.1 < d - 1`, `lastIndex hd = i`. -/
lemma lastIndex_eq_of_not_lt {d : ℕ} (hd : 1 ≤ d) {i : Fin d} (h : ¬ i.1 < d - 1) :
    lastIndex hd = i := by
  ext
  have := i.2
  dsimp [lastIndex]
  omega

/-- Decomposition of a $d$-dimensional $n_1 \times \cdots \times n_d$ array (`1 ≤ d`) along its
last coordinate into an $n_d$-tuple of $(d - 1)$-dimensional
$n_1 \times \cdots \times n_{d-1}$ arrays. -/
def MultiDimArray.sliceEquiv {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*) :
    MultiDimArray d dims α ≃
      (Fin (dims (lastIndex hd)) →
        MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α) where
  toFun M t idx := M fun i ↦
    if h : i.1 < d - 1 then idx ⟨i.1, h⟩
    else Fin.cast (congrArg dims (lastIndex_eq_of_not_lt hd h)) t
  invFun f idx :=
    f (idx (lastIndex hd)) (fun i : Fin (d - 1) ↦ idx (initIndex hd i))
  left_inv M := by
    funext idx
    dsimp only
    congr 1
    funext i
    by_cases h : i.1 < d - 1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Fin.ext (congrArg (fun j : Fin d ↦ (idx j).1) (lastIndex_eq_of_not_lt hd h))
  right_inv f := by
    funext t idx
    dsimp only
    congr 1
    · ext
      simp
    · funext i
      simp [i.2]

/-- Forward evaluation of `MultiDimArray.sliceEquiv`. -/
@[simp]
lemma MultiDimArray.sliceEquiv_apply {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    (M : MultiDimArray d dims α) (t : Fin (dims (lastIndex hd)))
    (idx : ∀ i : Fin (d - 1), Fin (dims (initIndex hd i))) :
    MultiDimArray.sliceEquiv hd dims α M t idx =
      M fun i ↦
        if h : i.1 < d - 1 then idx ⟨i.1, h⟩
        else Fin.cast (congrArg dims (lastIndex_eq_of_not_lt hd h)) t := by
  rfl

/-- Inverse evaluation of `MultiDimArray.sliceEquiv`. -/
@[simp]
lemma MultiDimArray.sliceEquiv_symm_apply {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    (f : Fin (dims (lastIndex hd)) →
      MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α)
    (idx : ∀ i : Fin d, Fin (dims i)) :
    (MultiDimArray.sliceEquiv hd dims α).symm f idx =
      f (idx (lastIndex hd)) (fun i : Fin (d - 1) ↦ idx (initIndex hd i)) := by
  rfl

/-- The number of $(d - 1)$-dimensional $n_1 \times \cdots \times n_{d-1}$ arrays over a finite
alphabet `α` is `|α| ^ (n_1 ⋯ n_{d-1})`. -/
theorem MultiDimArray.card_slice (d : ℕ) (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    [Fintype α] :
    Fintype.card (MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α) =
      (Fintype.card α) ^ (∏ i : Fin (d - 1), dims (initIndex hd i)) := by
  simp [MultiDimArray]

/-- Cyclic sliding window of depth `n_d = dims (lastIndex hd)` starting at position `pos` along
the last axis of a cyclic $d$-dimensional array `U` of last-axis length `L > 0`. -/
def MultiDimArray.cyclicSliceWindow {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) {L : ℕ}
    (hL : 0 < L) {α : Type*}
    (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α)
    (pos : ℕ) : MultiDimArray d dims α :=
  fun idx ↦
    U fun i ↦
      if hi : i = lastIndex hd then
        Fin.cast (by rw [hi, Function.update_self])
          ⟨(pos + (idx (lastIndex hd)).1) % L, Nat.mod_lt _ hL⟩
      else
        Fin.cast (by rw [Function.update_of_ne hi]) (idx i)

/-- Definitional unfolding of `MultiDimArray.cyclicSliceWindow`. -/
lemma MultiDimArray.cyclicSliceWindow_def {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) {L : ℕ}
    (hL : 0 < L) {α : Type*}
    (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α)
    (pos : ℕ) :
    MultiDimArray.cyclicSliceWindow hd dims hL U pos =
      fun idx ↦
        U fun i ↦
          if hi : i = lastIndex hd then
            Fin.cast (by rw [hi, Function.update_self])
              ⟨(pos + (idx (lastIndex hd)).1) % L, Nat.mod_lt _ hL⟩
          else
            Fin.cast (by rw [Function.update_of_ne hi]) (idx i) := by
  rfl

/-- Assemble a cyclic $d$-dimensional array of last-axis length `L` from an `L`-tuple of
$(d - 1)$-dimensional slices. -/
def MultiDimArray.ofSliceFn {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) {L : ℕ} {α : Type*}
    (f : Fin L → MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α) :
    MultiDimArray d (Function.update dims (lastIndex hd) L) α :=
  fun idx ↦
    f (Fin.cast (by simp) (idx (lastIndex hd)))
      (fun i : Fin (d - 1) ↦
        have hne : initIndex hd i ≠ lastIndex hd := by
          simp only [ne_eq, Fin.mk.injEq]
          have := i.2
          omega
        Fin.cast (Function.update_of_ne hne _ _) (idx (initIndex hd i)))

/-- The `t`-th $(d - 1)$-dimensional slice of
`cyclicSliceWindow hd dims hL (ofSliceFn hd dims f) pos` is the `(d - 1)`-dimensional slice
`f ((pos + t) mod L)`. -/
theorem MultiDimArray.sliceEquiv_cyclicSliceWindow_ofSliceFn {d : ℕ} (hd : 1 ≤ d)
    (dims : Fin d → ℕ) {L : ℕ} (hL : 0 < L) {α : Type*}
    (f : Fin L → MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α)
    (pos : ℕ) :
    MultiDimArray.sliceEquiv hd dims α
      (MultiDimArray.cyclicSliceWindow hd dims hL (MultiDimArray.ofSliceFn hd dims f) pos) =
      fun t : Fin (dims (lastIndex hd)) ↦
        f ⟨(pos + t.1) % L, Nat.mod_lt _ hL⟩ := by
  funext t idx
  simp only [MultiDimArray.sliceEquiv_apply, MultiDimArray.cyclicSliceWindow,
    MultiDimArray.ofSliceFn]
  congr 1
  · ext
    simp
  · funext i
    have hne : initIndex hd i ≠ lastIndex hd := by
      simp only [ne_eq, Fin.mk.injEq]
      have := i.2
      omega
    ext
    simp [hne, i.2]

/-- A $d$-dimensional array `U` of dimensions `n_1 × ⋯ × n_{d-1} × L` (`1 ≤ d`) is a **universal
cycle** for $d$-dimensional $n_1 \times \cdots \times n_d$ matrices over a finite alphabet `α` if
`L = |α| ^ (n_1 ⋯ n_d) > 0` and its `L` cyclic sliding windows of depth `n_d` along the last axis
biject onto all $d$-dimensional $n_1 \times \cdots \times n_d$ matrices over `α`. -/
@[expose] def IsMultiDimMatrixUniversalCycle {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    [Fintype α] {L : ℕ} (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α) :
    Prop :=
  L = (Fintype.card α) ^ (∏ i : Fin d, dims i) ∧ ∃ hL : 0 < L,
    Function.Bijective (fun pos : Fin L ↦ MultiDimArray.cyclicSliceWindow hd dims hL U pos.1)

/-- Definitional unfolding of `IsMultiDimMatrixUniversalCycle`. -/
lemma isMultiDimMatrixUniversalCycle_def {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    [Fintype α] {L : ℕ} (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α) :
    IsMultiDimMatrixUniversalCycle hd dims α U =
      (L = (Fintype.card α) ^ (∏ i : Fin d, dims i) ∧ ∃ hL : 0 < L,
        Function.Bijective
          (fun pos : Fin L ↦ MultiDimArray.cyclicSliceWindow hd dims hL U pos.1)) := by
  rfl

/-- Characterization of `IsMultiDimMatrixUniversalCycle`. -/
@[grind =]
theorem isMultiDimMatrixUniversalCycle_iff {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) (α : Type*)
    [Fintype α] {L : ℕ} (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α) :
    IsMultiDimMatrixUniversalCycle hd dims α U ↔
      L = (Fintype.card α) ^ (∏ i : Fin d, dims i) ∧ ∃ hL : 0 < L,
        Function.Bijective (fun pos : Fin L ↦ MultiDimArray.cyclicSliceWindow hd dims hL U pos.1) :=
  Iff.rfl

/-- Every universal cycle for $d$-dimensional `dims`-matrices over `α` has last-axis period equal
to `|α| ^ (∏ i, dims i)`. -/
theorem IsMultiDimMatrixUniversalCycle.card_windows {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ)
    (α : Type*) [Fintype α] {L : ℕ}
    {U : MultiDimArray d (Function.update dims (lastIndex hd) L) α}
    (hU : IsMultiDimMatrixUniversalCycle hd dims α U) :
    L = (Fintype.card α) ^ (∏ i : Fin d, dims i) :=
  hU.1

end MultiDimensionalArrays

section UniversalCycleExistence

private lemma prod_dims_eq_init_mul_last {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ) :
    (∏ i : Fin (d - 1), dims (initIndex hd i)) * dims (lastIndex hd) =
      ∏ i : Fin d, dims i := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Fin.prod_univ_castSucc]
  rfl

/-- **Existence of universal cycles for multi-dimensional matrices (general finite alphabet)**:
for every `d ≥ 1`, dimensions `dims : Fin d → ℕ`, and nonempty finite alphabet `α`, there exists
a universal cycle of length `L = |α| ^ (∏ i, dims i)` for $d$-dimensional `dims`-matrices over `α`,
constructed by viewing $d$-dimensional matrices as words of length `dims (lastIndex hd)` over the
alphabet of $(d - 1)$-dimensional slices and applying `List.exists_isDeBruijnSequence`. -/
theorem exists_multiDimMatrix_universalCycle {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ)
    (α : Type*) [Fintype α] [Nonempty α] :
    ∃ (L : ℕ) (U : MultiDimArray d (Function.update dims (lastIndex hd) L) α),
      IsMultiDimMatrixUniversalCycle hd dims α U := by
  let α' := MultiDimArray (d - 1) (fun i : Fin (d - 1) ↦ dims (initIndex hd i)) α
  let nd := dims (lastIndex hd)
  obtain ⟨u, hulen, hupos, hubij⟩ := List.exists_isDeBruijnSequence α' nd
  have hL_eq : u.length = (Fintype.card α) ^ (∏ i : Fin d, dims i) := by
    rw [hulen, MultiDimArray.card_slice d hd dims α, ← pow_mul,
      prod_dims_eq_init_mul_last hd dims]
  let f : Fin u.length → α' := fun r ↦ u[r.1]'r.2
  let U := MultiDimArray.ofSliceFn hd dims f
  refine ⟨u.length, U, hL_eq, hupos, ?_⟩
  have hcomp :
      (MultiDimArray.sliceEquiv hd dims α) ∘
        (fun pos : Fin u.length ↦ MultiDimArray.cyclicSliceWindow hd dims hupos U pos.1) =
      fun pos : Fin u.length ↦
        (fun t : Fin nd ↦ u[(pos.1 + t.1) % u.length]'(Nat.mod_lt _ hupos)) := by
    funext pos
    exact MultiDimArray.sliceEquiv_cyclicSliceWindow_ofSliceFn hd dims hupos f pos.1
  exact (Function.Bijective.of_comp_iff' (MultiDimArray.sliceEquiv hd dims α).bijective _).mp
    (hcomp ▸ hubij)

/-- **Existence of universal cycles for multi-dimensional matrices over `{0, ..., k - 1}`**:
for every `d ≥ 1`, dimensions `dims : Fin d → ℕ`, and alphabet size `k ≥ 1`, there exists a
universal cycle for $d$-dimensional `dims`-matrices over `Fin k`. -/
theorem exists_multiDimMatrix_universalCycle_fin {d : ℕ} (hd : 1 ≤ d) (dims : Fin d → ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L : ℕ) (U : MultiDimArray d (Function.update dims (lastIndex hd) L) (Fin k)),
      IsMultiDimMatrixUniversalCycle hd dims (Fin k) U := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact exists_multiDimMatrix_universalCycle hd dims (Fin k)

end UniversalCycleExistence

section MartinsGreedyAlgorithm

/-- One greedy extension step of Martin's algorithm: finds the smallest letter `a : Fin k` such
that the candidate suffix `(w.drop (w.length - (n - 1))) ++ [a]` does not occur as a length-`n`
infix of `w`, returning `some (w ++ [a])` if such a letter exists and `none` otherwise. -/
def martinGreedyStep (k n : ℕ) (w : List (Fin k)) : Option (List (Fin k)) :=
  ((List.finRange k).find? fun a : Fin k ↦
    let cand := w.drop (w.length - (n - 1)) ++ [a]
    cand.length == n && !decide (cand <:+: w)).map fun a ↦ w ++ [a]

/-- Definitional unfolding of `martinGreedyStep`. -/
lemma martinGreedyStep_def (k n : ℕ) (w : List (Fin k)) :
    martinGreedyStep k n w =
      ((List.finRange k).find? fun a : Fin k ↦
        let cand := w.drop (w.length - (n - 1)) ++ [a]
        cand.length == n && !decide (cand <:+: w)).map fun a ↦ w ++ [a] := by
  rfl

private lemma mem_left_of_finRange_eq_append {k : ℕ} {l₁ l₂ : List (Fin k)} {a b : Fin k}
    (hl : List.finRange k = l₁ ++ a :: l₂) (hba : b < a) : b ∈ l₁ := by
  have hmem : b ∈ l₁ ++ a :: l₂ := hl ▸ List.mem_finRange b
  rcases List.mem_append.mp hmem with hb | hb
  · exact hb
  · rcases List.mem_cons.mp hb with rfl | hb₂
    · exact absurd hba (lt_irrefl _)
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb₂
      have hfr : (List.finRange k).length = k := List.length_finRange
      have hlen_k : k = l₁.length + (l₂.length + 1) := by
        simpa using congrArg List.length hl
      have hget1 : (List.finRange k)[l₁.length]'(by omega) = a := by
        simp [hl]
      have hget2 : (List.finRange k)[l₁.length + 1 + i]'(by omega) = l₂[i]'hi := by
        simp only [hl, List.getElem_append_right (by omega : l₁.length ≤ l₁.length + 1 + i)]
        have hsub : l₁.length + 1 + i - l₁.length = i + 1 := by omega
        simp [hsub]
      simp only [List.getElem_finRange] at hget1 hget2
      have ha1 : a.1 = l₁.length := by simpa using congrArg Fin.val hget1.symm
      have hl2 : (l₂[i]'hi).1 = l₁.length + 1 + i := by
        simpa using congrArg Fin.val hget2.symm
      have : a.1 < (l₂[i]'hi).1 := by omega
      exact not_lt_of_gt this hba

private lemma lt_of_mem_left_finRange_eq_append {k : ℕ} {l₁ l₂ : List (Fin k)} {a b : Fin k}
    (hl : List.finRange k = l₁ ++ a :: l₂) (hb : b ∈ l₁) : b < a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hfr : (List.finRange k).length = k := List.length_finRange
  have hlen_k : k = l₁.length + (l₂.length + 1) := by
    simpa using congrArg List.length hl
  have hget1 : (List.finRange k)[i]'(by omega) = l₁[i]'hi := by
    simp [hl, List.getElem_append_left hi]
  have hget2 : (List.finRange k)[l₁.length]'(by omega) = a := by
    simp [hl]
  simp only [List.getElem_finRange] at hget1 hget2
  have ha1 : a.1 = l₁.length := by simpa using congrArg Fin.val hget2.symm
  have hl1 : (l₁[i]'hi).1 = i := by simpa using congrArg Fin.val hget1.symm
  change (l₁[i]'hi).1 < a.1
  omega

/-- Characterization of when `martinGreedyStep` produces a next word `w'`. -/
theorem martinGreedyStep_eq_some_iff {k n : ℕ} {w w' : List (Fin k)} :
    martinGreedyStep k n w = some w' ↔
      ∃ a : Fin k,
        let cand := w.drop (w.length - (n - 1)) ++ [a]
        cand.length = n ∧ ¬ cand <:+: w ∧
          (∀ b : Fin k, b < a →
            let cand' := w.drop (w.length - (n - 1)) ++ [b]
            cand'.length = n → cand' <:+: w) ∧
          w' = w ++ [a] := by
  simp only [martinGreedyStep, Option.map_eq_some_iff, List.find?_eq_some_iff_append,
    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨a, ⟨⟨hlen, hnot⟩, l₁, l₂, hrange, hprev⟩, hww'⟩
    refine ⟨a, hlen, hnot, fun b hb hlen' ↦ ?_, hww'.symm⟩
    by_contra hnot'
    have hmem := mem_left_of_finRange_eq_append hrange hb
    exact absurd (hprev b hmem) (by simp [hlen', hnot'])
  · rintro ⟨a, hlen, hnot, hmin, rfl⟩
    refine ⟨a, ⟨⟨hlen, hnot⟩, ?_⟩, rfl⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange a)
    refine ⟨l₁, l₂, hl, fun b hb ↦ ?_⟩
    have hidx := lt_of_mem_left_finRange_eq_append hl hb
    by_cases hlen' : w.length - (w.length - (n - 1)) + 1 = n <;> simp [hlen', hmin b hidx]

/-- Characterization of when `martinGreedyStep` halts (`none`). -/
theorem martinGreedyStep_eq_none_iff {k n : ℕ} {w : List (Fin k)} :
    martinGreedyStep k n w = none ↔
      ∀ a : Fin k,
        let cand := w.drop (w.length - (n - 1)) ++ [a]
        cand.length = n → cand <:+: w := by
  simp [martinGreedyStep, List.find?_eq_none]

/-- Every successful step of Martin's greedy algorithm appends a single letter, increasing the
word length by `1`. -/
theorem martinGreedyStep_length_of_some {k n : ℕ} {w w' : List (Fin k)}
    (h : martinGreedyStep k n w = some w') :
    w'.length = w.length + 1 := by
  obtain ⟨a, _, _, _, rfl⟩ := martinGreedyStep_eq_some_iff.mp h
  simp

/-- The list of consecutive linear sliding windows of length `n` in `w`. -/
def linearWindows {α : Type*} (n : ℕ) (w : List α) : List (List α) :=
  (List.range (w.length + 1 - n)).map fun i ↦ (w.drop i).take n

/-- Each successful step of Martin's greedy algorithm preserves pairwise distinctness of all
linear length-`n` factors. -/
theorem martinGreedyStep_nodup_windows {k n : ℕ} (hn : 1 ≤ n) {w w' : List (Fin k)}
    (hw : n - 1 ≤ w.length) (hnodup : (linearWindows n w).Nodup)
    (hstep : martinGreedyStep k n w = some w') :
    (linearWindows n w').Nodup := by
  obtain ⟨a, _, hnot_infix, _, rfl⟩ := martinGreedyStep_eq_some_iff.mp hstep
  set cand := w.drop (w.length - (n - 1)) ++ [a]
  have hcand_len : cand.length = n := by
    simp only [cand, List.length_append, List.length_drop, List.length_singleton]
    omega
  have hsplit : (w ++ [a]).length + 1 - n = (w.length + 1 - n) + 1 := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hwin_eq : linearWindows n (w ++ [a]) = linearWindows n w ++ [cand] := by
    simp only [linearWindows, hsplit, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    · congr 1
      have hidx_eq : w.length + 1 - n = w.length - (n - 1) := by omega
      rw [hidx_eq, List.drop_append_of_le_length (by omega),
        List.take_of_length_le (by simp; omega)]
  rw [hwin_eq, List.nodup_append]
  refine ⟨hnodup, List.nodup_singleton cand, ?_⟩
  intro x hx y hy hxy
  rw [List.mem_singleton] at hy
  simp only [linearWindows, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, hwin⟩ := hx
  apply hnot_infix
  have h1 : w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
  have h2 : w.drop i = (w.drop i).take n ++ w.drop (i + n) := by
    calc w.drop i = (w.drop i).take n ++ (w.drop i).drop n :=
          (List.take_append_drop n (w.drop i)).symm
      _ = (w.drop i).take n ++ w.drop (i + n) := by rw [List.drop_drop]
  rw [h2, hwin.trans (hxy.trans hy), ← List.append_assoc] at h1
  exact ⟨w.take i, w.drop (i + n), h1.symm⟩

/-- Initial seed word `(k - 1)^{n - 1}` of Martin's greedy algorithm (`[]` when `k = 0`). -/
def martinGreedySeed (k n : ℕ) : List (Fin k) :=
  if hk : 0 < k then List.replicate (n - 1) ⟨k - 1, by omega⟩ else []

/-- Result of running `steps` iterations of Martin's greedy extension rule starting from the seed
word `(k - 1)^{n - 1}` (halting early once no extension is possible). -/
def martinGreedyIter (k n steps : ℕ) : List (Fin k) :=
  Nat.rec (martinGreedySeed k n)
    (fun _ w ↦ (martinGreedyStep k n w).getD w) steps

/-- Output of Martin's greedy algorithm for alphabet size `k` and order `n`: runs `k ^ n` greedy
extension steps from `(k - 1)^{n - 1}` and removes the `n - 1` rightmost letters. -/
def martinGreedyCycle (k n : ℕ) : List (Fin k) :=
  let w := martinGreedyIter k n (k ^ n)
  w.take (w.length - (n - 1))

/-- Definitional unfolding of `martinGreedyCycle`. -/
lemma martinGreedyCycle_def (k n : ℕ) :
    martinGreedyCycle k n =
      (martinGreedyIter k n (k ^ n)).take ((martinGreedyIter k n (k ^ n)).length - (n - 1)) := by
  rfl

/-- Step-by-step verification of Martin's greedy algorithm for `k = 3` and `n = 2` (Section 1.2 of
the paper): `2 → 20 → 200 → 2001 → 20010 → 200102 → 2001021 → 20010211 → 200102112 → 2001021122`,
halting at step `9`. -/
theorem martin_greedy_trace_fin3_len2 :
    martinGreedyIter 3 2 0 = ([2] : List (Fin 3)) ∧
    martinGreedyIter 3 2 1 = ([2, 0] : List (Fin 3)) ∧
    martinGreedyIter 3 2 2 = ([2, 0, 0] : List (Fin 3)) ∧
    martinGreedyIter 3 2 3 = ([2, 0, 0, 1] : List (Fin 3)) ∧
    martinGreedyIter 3 2 4 = ([2, 0, 0, 1, 0] : List (Fin 3)) ∧
    martinGreedyIter 3 2 5 = ([2, 0, 0, 1, 0, 2] : List (Fin 3)) ∧
    martinGreedyIter 3 2 6 = ([2, 0, 0, 1, 0, 2, 1] : List (Fin 3)) ∧
    martinGreedyIter 3 2 7 = ([2, 0, 0, 1, 0, 2, 1, 1] : List (Fin 3)) ∧
    martinGreedyIter 3 2 8 = ([2, 0, 0, 1, 0, 2, 1, 1, 2] : List (Fin 3)) ∧
    martinGreedyIter 3 2 9 = ([2, 0, 0, 1, 0, 2, 1, 1, 2, 2] : List (Fin 3)) ∧
    martinGreedyStep 3 2 ([2, 0, 0, 1, 0, 2, 1, 1, 2, 2] : List (Fin 3)) = none := by
  decide

/-- Verification of Martin's greedy algorithm for `k = 3` and `n = 2` (Section 1.2): the algorithm
produces `[2, 0, 0, 1, 0, 2, 1, 1, 2]`, which is a de Bruijn sequence of order `2` over `Fin 3`. -/
theorem martin_greedy_example_fin3_len2 :
    martinGreedyCycle 3 2 = ([2, 0, 0, 1, 0, 2, 1, 1, 2] : List (Fin 3)) ∧
      (martinGreedyCycle 3 2).IsDeBruijnSequence (Fin 3) 2 := by
  have hcyc : martinGreedyCycle 3 2 = ([2, 0, 0, 1, 0, 2, 1, 1, 2] : List (Fin 3)) := by decide
  exact ⟨hcyc, hcyc ▸ List.isDeBruijnSequence_martin_fin3⟩

/-- Concrete binary witness of Martin's greedy algorithm for `k = 2` and `n = 3`: the algorithm
produces `[1, 1, 0, 0, 0, 1, 0, 1]`, which is a de Bruijn sequence of order `3` over `Fin 2`. -/
theorem martin_greedy_example_fin2_len3 :
    martinGreedyCycle 2 3 = ([1, 1, 0, 0, 0, 1, 0, 1] : List (Fin 2)) ∧
      (martinGreedyCycle 2 3).IsDeBruijnSequence (Fin 2) 3 := by
  have hcyc : martinGreedyCycle 2 3 = ([1, 1, 0, 0, 0, 1, 0, 1] : List (Fin 2)) := by decide
  refine ⟨hcyc, hcyc ▸ ?_⟩
  refine ⟨rfl, by decide, (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ ?_, rfl⟩⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd (congrFun h 0) (by decide) |
    exact absurd (congrFun h 1) (by decide) | exact absurd (congrFun h 2) (by decide)

end MartinsGreedyAlgorithm

end Papers.arxiv_2408_05984
