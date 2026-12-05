module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10927.ShiftedStaircase

/-!
# Simultaneous Binary Moves, Covering, and Meet Characterizations on `J(\mathrm{SS}_n)`

This module formalizes the descent index set `F(s)` (`descentSet`), the simultaneous binary move
operation `G(s, A)` (`binaryMove`), the covering characterization in
`LowerSet (ShiftedStaircase n)`, the simultaneous-move meet lemma (both for nonempty `T ⊆ F(s)`
and for `insert v` across all `T ⊆ F(s)`), and the resulting characterization of Ungar moves on
`J(\mathrm{SS}_n)` from Section 4 of Yunseo Choi and Katelyn Gan, *"Ungar Games on the
Young-Fibonacci and the Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».descentSet`, `Papers.«arxiv-2406.10927».binaryMove`: `F(s)` and
  `G(s, A)` with prefix/index-shift recursion APIs.
- `Papers.«arxiv-2406.10927».coe_fromBinary_binaryMove`,
  `Papers.«arxiv-2406.10927».covBy_shiftedStaircase_iff`: simultaneous lattice-point deletion and
  the covering characterization `u ⋖ v` in `LowerSet (ShiftedStaircase n)`.
- `Papers.«arxiv-2406.10927».isGLB_fromBinary_binaryMove_of_nonempty`,
  `Papers.«arxiv-2406.10927».isGLB_insert_fromBinary_binaryMove`,
  `Papers.«arxiv-2406.10927».not_isGLB_empty_shiftedStaircase_three`: meet characterization of
  simultaneous binary moves and non-degenerate `T = ∅` boundary disproof on `\mathrm{SS}_3`.
- `Papers.«arxiv-2406.10927».mem_ungarMoves_shiftedStaircase_iff`,
  `Papers.«arxiv-2406.10927».mem_ungarMoves_sdiff_singleton_shiftedStaircase_iff`: characterization
  of all and nontrivial Ungar moves on `LowerSet (ShiftedStaircase n)`.

## Source correspondence

- `bjourdoc.tex`, Section 4 (`\label{proof2}`, lines 292–300;
  `\label{lemma1}`, lines 352–359): `F(s)`, `G(s, A)`, covering in `J(\mathrm{SS}_n)`, and the
  simultaneous-move meet lemma.

## Formalization notes

In `\label{lemma1}` (`bjourdoc.tex`, lines 352–359, `arXiv:2406.10927v1`), taking `T = ∅ ⊆ F(s)`
yields the empty family of order ideals, whose greatest lower bound in the bounded lattice
`J(\mathrm{SS}_n)` is `⊤` (`11⋯1`) rather than the order ideal `v` with binary representation
`G(s, ∅) = s` whenever `v ≠ ⊤` (`not_isGLB_empty_shiftedStaircase_three`, witnessed at `n = 3` on
`s = 101` where `v ≠ ⊥`, `v ≠ ⊤`, and `F(101) = {1, 3}`). Both the `T.Nonempty` formulation
(`isGLB_fromBinary_binaryMove_of_nonempty`) and the `insert v` Ungar-move formulation valid for all
`T ⊆ F(s)` (`isGLB_insert_fromBinary_binaryMove`) are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-- The 1-indexed set `F(s)` of positions `i ∈ {1, …, |s|}` where `s_i s_{i+1} = 10` (for
`i ≤ |s| - 1`) or `s_i = 1` (for `i = |s|`). -/
def descentSet (s : List Bool) : Finset ℕ :=
  (Finset.Icc 1 s.length).filter fun i ↦
    (i ≤ s.length - 1 ∧ s[i - 1]? = some true ∧ s[i]? = some false) ∨
      (i = s.length ∧ s[i - 1]? = some true)

/-- Definitional unfolding of `descentSet`. -/
lemma descentSet_def (s : List Bool) :
    descentSet s = (Finset.Icc 1 s.length).filter fun i ↦
      (i ≤ s.length - 1 ∧ s[i - 1]? = some true ∧ s[i]? = some false) ∨
        (i = s.length ∧ s[i - 1]? = some true) := rfl

@[simp, grind =]
theorem mem_descentSet_iff {s : List Bool} {i : ℕ} :
    i ∈ descentSet s ↔
      (1 ≤ i ∧ i ≤ s.length) ∧
        ((i ≤ s.length - 1 ∧ s[i - 1]? = some true ∧ s[i]? = some false) ∨
          (i = s.length ∧ s[i - 1]? = some true)) := by
  rw [descentSet_def, Finset.mem_filter, Finset.mem_Icc]

/-- Benchmark check: `F(110101) = {2, 4, 6}`. -/
theorem descentSet_example :
    descentSet [true, true, false, true, false, true] = {2, 4, 6} := by decide

/-- Every `i ∈ descentSet s` has `s[i - 1]? = some true`. -/
theorem getElem?_true_of_mem_descentSet {s : List Bool} {i : ℕ} (hi : i ∈ descentSet s) :
    s[i - 1]? = some true := by
  rcases (mem_descentSet_iff.mp hi).2 with ⟨-, h, -⟩ | ⟨-, h⟩ <;> exact h

/-- Every interior `i ∈ descentSet s` (`i < s.length`) has `s[i]? = some false`. -/
theorem getElem?_false_of_mem_descentSet_of_lt {s : List Bool} {i : ℕ} (hi : i ∈ descentSet s)
    (hlt : i < s.length) : s[i]? = some false := by
  rcases (mem_descentSet_iff.mp hi).2 with ⟨-, -, h⟩ | ⟨rfl, -⟩
  · exact h
  · exact absurd hlt (lt_irrefl _)

/-- No two elements of `descentSet s` are consecutive integers. -/
theorem not_mem_descentSet_succ {s : List Bool} {i : ℕ} (hi : i ∈ descentSet s) :
    i + 1 ∉ descentSet s := by
  intro hi1
  have hbounds := (mem_descentSet_iff.mp hi1).1
  have hf := getElem?_false_of_mem_descentSet_of_lt hi (by omega)
  have ht := getElem?_true_of_mem_descentSet hi1
  rw [show i + 1 - 1 = i by omega, hf] at ht; cases ht

@[simp, grind =]
theorem descentSet_nil : descentSet [] = ∅ := rfl

/-- Recursive characterization of `descentSet (b :: s)`. -/
theorem mem_descentSet_cons_iff {b : Bool} {s : List Bool} {i : ℕ} :
    i ∈ descentSet (b :: s) ↔
      (i = 1 ∧ b = true ∧ (s = [] ∨ s[0]? = some false)) ∨
        (2 ≤ i ∧ i - 1 ∈ descentSet s) := by
  rw [mem_descentSet_iff, List.length_cons]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  rcases eq_or_ne i 1 with rfl | hi1
  · rcases s with _ | ⟨c, s'⟩ <;> simp
  · have hi2 : 2 ≤ i := by omega
    have hget1 : (b :: s)[i - 1]? = s[i - 2]? := by
      conv_lhs => rw [show i - 1 = (i - 2) + 1 by omega]
      exact List.getElem?_cons_succ ..
    have hget2 : (b :: s)[i]? = s[i - 1]? := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact List.getElem?_cons_succ ..
    simp only [hi1, false_and, false_or, hi2, true_and, mem_descentSet_iff,
      show i - 1 - 1 = i - 2 by omega, hget1, hget2]
    rcases s with _ | ⟨c, s'⟩
    · simp only [List.length_nil]; omega
    · simp only [List.length_cons, Nat.add_sub_cancel]
      exact and_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        (or_congr ⟨fun ⟨h, h1, h2⟩ ↦ ⟨by omega, h1, h2⟩, fun ⟨h, h1, h2⟩ ↦ ⟨by omega, h1, h2⟩⟩
          ⟨fun ⟨h, h1⟩ ↦ ⟨by omega, h1⟩, fun ⟨h, h1⟩ ↦ ⟨by omega, h1⟩⟩)

/-- Simultaneous binary move `G(s, A)` on `s : List Bool` for `A : Finset ℕ`: for each `i ∈ A`,
position `i` (1-indexed) is set to `false` (`0`) and position `i + 1` (if `i + 1 ≤ |s|`) is set to
`true` (`1`). -/
def binaryMove (s : List Bool) (A : Finset ℕ) : List Bool :=
  (List.range s.length).map fun idx ↦
    if idx + 1 ∈ A then false
    else if 1 ≤ idx ∧ idx ∈ A then true
    else s[idx]?.getD false

/-- Definitional unfolding of `binaryMove`. -/
lemma binaryMove_def (s : List Bool) (A : Finset ℕ) :
    binaryMove s A = (List.range s.length).map fun idx ↦
      if idx + 1 ∈ A then false
      else if 1 ≤ idx ∧ idx ∈ A then true
      else s[idx]?.getD false := rfl

@[simp, grind =]
theorem length_binaryMove (s : List Bool) (A : Finset ℕ) :
    (binaryMove s A).length = s.length := by simp [binaryMove_def]

/-- Indexing formula for `binaryMove s A` at 0-indexed position `idx < s.length`. -/
theorem getElem?_binaryMove (s : List Bool) (A : Finset ℕ) {idx : ℕ} (hidx : idx < s.length) :
    (binaryMove s A)[idx]? =
      some (if idx + 1 ∈ A then false
        else if 1 ≤ idx ∧ idx ∈ A then true
        else s[idx]?.getD false) := by simp [binaryMove_def, hidx]

@[simp, grind =]
theorem binaryMove_empty (s : List Bool) : binaryMove s ∅ = s := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  have h := getElem?_binaryMove s ∅ h2
  rw [List.getElem?_eq_getElem h1] at h
  simpa [List.getElem?_eq_getElem h2] using Option.some.inj h

/-- Benchmark check: `G(110101, {2, 6}) = 101100`. -/
theorem binaryMove_example :
    binaryMove [true, true, false, true, false, true] {2, 6} =
      [true, false, true, true, false, false] := by decide

/-- Predecessor shift `{i - 1 | i ∈ A, 2 ≤ i}` on 1-indexed move sets when stripping a head bit. -/
def shiftFinsetPred (A : Finset ℕ) : Finset ℕ :=
  (A.filter (fun i ↦ 2 ≤ i)).image (fun i ↦ i - 1)

@[simp]
theorem mem_shiftFinsetPred_iff {A : Finset ℕ} {k : ℕ} :
    k ∈ shiftFinsetPred A ↔ 1 ≤ k ∧ k + 1 ∈ A := by
  simp only [shiftFinsetPred, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨i, ⟨hiA, hi2⟩, hki⟩ ↦ ⟨by omega, by rwa [show k + 1 = i by omega]⟩,
    fun ⟨hk1, hkA⟩ ↦ ⟨k + 1, ⟨hkA, by omega⟩, by omega⟩⟩

/-- `shiftFinsetPred` maps subsets of `descentSet (b :: s)` into `descentSet s`. -/
theorem shiftFinsetPred_subset_descentSet {b : Bool} {s : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet (b :: s)) : shiftFinsetPred A ⊆ descentSet s := fun k hk ↦ by
  obtain ⟨hk1, hkA⟩ := mem_shiftFinsetPred_iff.mp hk
  rcases mem_descentSet_cons_iff.mp (hA hkA) with ⟨h1, -⟩ | ⟨-, hmem⟩
  · omega
  · simpa using hmem

/-- Prefix reduction of `binaryMove (b :: s) A` when `1 ∉ A`. -/
theorem binaryMove_cons_of_one_notMem (b : Bool) (s : List Bool) {A : Finset ℕ}
    (h1 : 1 ∉ A) : binaryMove (b :: s) A = b :: binaryMove s (shiftFinsetPred A) := by
  refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
  rcases idx with _ | idx
  · have h := getElem?_binaryMove (b :: s) A (Nat.zero_lt_succ s.length)
    rw [List.getElem?_eq_getElem hlt1] at h
    simpa [h1] using Option.some.inj h
  · have hlt_s : idx < s.length := by simp at hlt2; omega
    have hL := getElem?_binaryMove (b :: s) A (Nat.succ_lt_succ hlt_s)
    have hR := getElem?_binaryMove s (shiftFinsetPred A) hlt_s
    rw [List.getElem?_eq_getElem hlt1] at hL
    rw [List.getElem?_eq_getElem (by simp [hlt_s])] at hR
    change _ = (binaryMove s (shiftFinsetPred A))[idx]'(by simp [hlt_s])
    rw [Option.some.inj hL, Option.some.inj hR]
    simp only [mem_shiftFinsetPred_iff, List.getElem?_cons_succ]
    by_cases hc1 : idx + 1 + 1 ∈ A
    · simp [hc1, show 1 ≤ idx + 1 by omega]
    · simp only [hc1, and_false, ↓reduceIte]
      rcases idx with _ | idx'
      · simp [h1]
      · simp [show 1 ≤ idx' + 1 by omega, show 1 ≤ idx' + 1 + 1 by omega]

/-- Prefix reduction of `binaryMove (true :: false :: s) A` when `1 ∈ A` and `2 ∉ A`. -/
theorem binaryMove_cons_true_false {s : List Bool} {A : Finset ℕ}
    (h1 : 1 ∈ A) (h2not : 2 ∉ A) :
    binaryMove (true :: false :: s) A =
      false :: true :: binaryMove s (shiftFinsetPred (shiftFinsetPred A)) := by
  refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
  rcases idx with _ | _ | idx
  · have hL := getElem?_binaryMove (true :: false :: s) A (Nat.zero_lt_succ _)
    rw [List.getElem?_eq_getElem hlt1] at hL; simpa [h1] using Option.some.inj hL
  · have hL := getElem?_binaryMove (true :: false :: s) A (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    rw [List.getElem?_eq_getElem hlt1] at hL; simpa [h2not, h1] using Option.some.inj hL
  · have hlt_s : idx < s.length := by simp at hlt2; omega
    have hL := getElem?_binaryMove (true :: false :: s) A
      (Nat.succ_lt_succ (Nat.succ_lt_succ hlt_s))
    have hR := getElem?_binaryMove s (shiftFinsetPred (shiftFinsetPred A)) hlt_s
    rw [List.getElem?_eq_getElem hlt1] at hL
    rw [List.getElem?_eq_getElem (by simp [hlt_s])] at hR
    change _ = (binaryMove s (shiftFinsetPred (shiftFinsetPred A)))[idx]'(by simp [hlt_s])
    rw [Option.some.inj hL, Option.some.inj hR]
    simp only [mem_shiftFinsetPred_iff, List.getElem?_cons_succ]
    by_cases hc : idx + 1 + 1 + 1 ∈ A
    · simp [hc, show 1 ≤ idx + 1 by omega, show 1 ≤ idx + 1 + 1 by omega]
    · simp only [hc, and_false, ↓reduceIte]
      rcases idx with _ | idx'
      · simp [h2not]
      · simp [show 1 ≤ idx' + 1 by omega, show 1 ≤ idx' + 1 + 1 by omega,
          show 1 ≤ idx' + 1 + 1 + 1 by omega]

/-- Simultaneous binary move set-deletion formula: for any `v : LowerSet (ShiftedStaircase n)` and
`A ⊆ descentSet (toBinary v)`, `fromBinary ⟨binaryMove (toBinary v) A, …⟩` removes from `v`
precisely the points directly below each `i ∈ A`. -/
theorem coe_fromBinary_binaryMove {n : ℕ} (v : LowerSet (ShiftedStaircase n)) {A : Finset ℕ}
    (hA : A ⊆ descentSet (toBinary v)) :
    (fromBinary ⟨binaryMove (toBinary v) A,
      (length_binaryMove _ _).trans (length_toBinary v)⟩ : Set (ShiftedStaircase n)) =
      (v : Set (ShiftedStaircase n)) \
        {p | ∃ i, ∃ hi : i ∈ A, p = directlyBelowPt (toBinary v) (length_toBinary v)
          (mem_descentSet_iff.mp (hA hi)).1.1
          ((mem_descentSet_iff.mp (hA hi)).1.2.trans_eq (length_toBinary v))
          (getElem?_true_of_mem_descentSet (hA hi))} := by
  suffices h : ∀ (m : ℕ) (s : List Bool) (hs : s.length = m) (B : Finset ℕ)
      (hB : B ⊆ descentSet s),
      (fromBinary ⟨binaryMove s B, (length_binaryMove s B).trans hs⟩ :
        Set (ShiftedStaircase m)) =
        (fromBinary ⟨s, hs⟩ : Set (ShiftedStaircase m)) \
          {p | ∃ i, ∃ hi : i ∈ B, p = directlyBelowPt s hs
            (mem_descentSet_iff.mp (hB hi)).1.1
            ((mem_descentSet_iff.mp (hB hi)).1.2.trans_eq hs)
            (getElem?_true_of_mem_descentSet (hB hi))} by
    have hv := h n (toBinary v) (length_toBinary v) A hA
    rwa [fromBinary_toBinary v] at hv
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hs B hB
    by_cases hBemp : B = ∅
    · subst hBemp
      rw [show (⟨binaryMove s ∅, (length_binaryMove s ∅).trans hs⟩ : BinaryWord m) =
          ⟨s, hs⟩ from Subtype.ext (binaryMove_empty s)]; simp
    rcases s with _ | ⟨b, s'⟩
    · exact absurd (Finset.subset_empty.mp (by simpa using hB)) hBemp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨s'.length, hs.symm⟩
      have hs' : s'.length = m' := Nat.succ.inj hs
      by_cases h1 : 1 ∈ B
      · have hb_true : b = true := by
          rcases mem_descentSet_cons_iff.mp (hB h1) with ⟨-, hb, -⟩ | ⟨hge, -⟩
          · exact hb
          · omega
        subst hb_true
        have h2not : 2 ∉ B := fun h2 ↦ not_mem_descentSet_succ (hB h1) (hB h2)
        rcases mem_descentSet_cons_iff.mp (hB h1) with ⟨-, -, rfl | hs0⟩ | ⟨hge, -⟩
        · have hm'0 : m' = 0 := hs'.symm; subst hm'0
          have hB1 : B = {1} := by
            ext x
            refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_singleton.mp hx ▸ h1⟩
            have hbounds := (mem_descentSet_iff.mp (hB hx)).1
            simp at hbounds; exact Finset.mem_singleton.mpr (by omega)
          subst hB1
          have hbm : binaryMove [true] {1} = [false] := by decide
          have hw1 : (⟨binaryMove [true] {1}, (length_binaryMove _ _).trans hs⟩ : BinaryWord 1) =
              ⟨[false], rfl⟩ := Subtype.ext hbm
          have hw2 : (⟨[true], hs⟩ : BinaryWord 1) = ⟨[true], rfl⟩ := rfl
          rw [hw1, hw2, fromBinary_cons_false, fromBinary_cons_true]
          ext p
          have hpr : p.row = 1 := by
            have := p.one_le_row; have := p.row_le_col; have := p.col_le; omega
          have hpc : p.col = 1 := by
            have := p.one_le_row; have := p.row_le_col; have := p.col_le; omega
          simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hcol0, -⟩; omega
          · rintro ⟨-, hnot⟩
            refine False.elim (hnot ⟨1, Finset.mem_singleton_self 1, ?_⟩)
            ext
            · rw [hpr]; rfl
            · rw [hpc]; rfl
        · rcases s' with _ | ⟨c, s''⟩
          · simp at hs0
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0; subst hs0
            have hm'_eq : m' = s''.length + 1 := hs'.symm; subst hm'_eq
            let B'' := shiftFinsetPred (shiftFinsetPred B)
            have hB'' : B'' ⊆ descentSet s'' :=
              shiftFinsetPred_subset_descentSet (shiftFinsetPred_subset_descentSet hB)
            have hwL : (⟨binaryMove (true :: false :: s'') B,
                (length_binaryMove _ _).trans hs⟩ : BinaryWord (s''.length + 2)) =
                ⟨false :: true :: binaryMove s'' B'', by simp⟩ :=
              Subtype.ext (binaryMove_cons_true_false h1 h2not)
            have hih := ih s''.length (by omega) s'' rfl B'' hB''
            rw [hwL, fromBinary_cons_false, fromBinary_cons_true, fromBinary_cons_true,
              fromBinary_cons_false]
            ext p
            simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
            change (∃ hcol : p.col ≤ s''.length + 1, p.row = 1 ∨ ∃ hp2 : 2 ≤ p.row,
                (⟨p.row - 1, p.col - 1, _, _, _⟩ : ShiftedStaircase s''.length) ∈
                  fromBinary ⟨binaryMove s'' B'', _⟩) ↔
              (p.row = 1 ∨ ∃ hp2 : 2 ≤ p.row, ∃ hcol' : p.col - 1 ≤ s''.length,
                (⟨p.row - 1, p.col - 1, _, _, _⟩ : ShiftedStaircase s''.length) ∈
                  fromBinary ⟨s'', rfl⟩) ∧ ¬ ∃ i, ∃ hi : i ∈ B, p = _
            have hmem_B'' : ∀ k, k ∈ B'' ↔ 1 ≤ k ∧ k + 2 ∈ B := fun k ↦ by
              simp only [B'', mem_shiftFinsetPred_iff]
              exact ⟨fun ⟨_, hk1, hk2⟩ ↦ ⟨by omega, hk2⟩, fun ⟨hk1, hk2⟩ ↦ ⟨hk1, by omega, hk2⟩⟩
            have hcoord1 : directlyBelowCoord (true :: false :: s'') 1 = (1, s''.length + 2) := by
              simp [directlyBelowCoord_def]
            have hcoord_shift : ∀ k, directlyBelowCoord (true :: false :: s'') (k + 2) =
                ((directlyBelowCoord s'' k).1 + 1, (directlyBelowCoord s'' k).2 + 1) := fun k ↦ by
              rw [show k + 2 = (k + 1) + 1 from rfl, directlyBelowCoord_cons_true,
                directlyBelowCoord_cons_false]
            constructor
            · rintro ⟨hcol, hp1 | ⟨hp2, hp_mem⟩⟩
              · refine ⟨.inl hp1, fun ⟨i, hi, hpeq⟩ ↦ ?_⟩
                rcases eq_or_ne i 1 with rfl | hi1_ne
                · have hc := congrArg ShiftedStaircase.col hpeq
                  rw [directlyBelowPt_col, hcoord1] at hc; dsimp at hc; rw [hc] at hcol; omega
                · rcases eq_or_ne i 2 with rfl | hi2_ne
                  · exact h2not hi
                  · have hi_ge1 := (mem_descentSet_iff.mp (hB hi)).1.1
                    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
                    have hk_ds : k ∈ descentSet s'' := hB'' ((hmem_B'' k).mpr ⟨by omega, hi⟩)
                    have h1_row := (directlyBelowCoord_bounds rfl
                      (mem_descentSet_iff.mp hk_ds).1.1 (mem_descentSet_iff.mp hk_ds).1.2
                      (getElem?_true_of_mem_descentSet hk_ds)).1
                    have hr := congrArg ShiftedStaircase.row hpeq
                    rw [hp1, directlyBelowPt_row, hcoord_shift k] at hr; dsimp at hr; omega
              · have hcol_le : p.col ≤ s''.length + 1 := hcol
                have hp_sub_le : p.col - 1 ≤ s''.length := by omega
                have hp' := (Set.ext_iff.mp hih ⟨p.row - 1, p.col - 1, by omega,
                  by have := p.row_le_col; omega, hp_sub_le⟩).mp hp_mem
                simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq] at hp'
                refine ⟨.inr ⟨hp2, hp_sub_le, hp'.1⟩, fun ⟨i, hi, hpeq⟩ ↦ ?_⟩
                rcases eq_or_ne i 1 with rfl | hi1_ne
                · have := congrArg ShiftedStaircase.row hpeq
                  rw [directlyBelowPt_row, hcoord1] at this; dsimp at this; omega
                · rcases eq_or_ne i 2 with rfl | hi2_ne
                  · exact h2not hi
                  · have hi_ge1 := (mem_descentSet_iff.mp (hB hi)).1.1
                    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
                    refine hp'.2 ⟨k, (hmem_B'' k).mpr ⟨by omega, hi⟩, ?_⟩
                    ext
                    · have := congrArg ShiftedStaircase.row hpeq
                      rw [directlyBelowPt_row, hcoord_shift k] at this; dsimp at this ⊢; omega
                    · have := congrArg ShiftedStaircase.col hpeq
                      rw [directlyBelowPt_col, hcoord_shift k] at this
                      dsimp at this ⊢; have := p.row_le_col; omega
            · rintro ⟨hp1 | ⟨hp2, hcol', hp_in⟩, hnot⟩
              · refine ⟨?_, .inl hp1⟩
                by_contra hgt
                have hce : p.col = s''.length + 2 := by
                  have := p.col_le; change p.col ≤ s''.length + 2 at this; omega
                refine hnot ⟨1, h1, ?_⟩
                ext
                · rw [directlyBelowPt_row, hcoord1]; exact hp1
                · rw [directlyBelowPt_col, hcoord1]; exact hce
              · have hcol'_le : p.col - 1 ≤ s''.length := hcol'
                refine ⟨by have := p.row_le_col; omega, .inr ⟨hp2, (Set.ext_iff.mp hih
                  ⟨p.row - 1, p.col - 1, by omega, by have := p.row_le_col; omega, hcol'_le⟩).mpr
                  ?_⟩⟩
                simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
                refine ⟨hp_in, fun ⟨k, hkB'', hqeq⟩ ↦ hnot ⟨k + 2, ((hmem_B'' k).mp hkB'').2, ?_⟩⟩
                ext
                · have := congrArg ShiftedStaircase.row hqeq; dsimp at this
                  rw [directlyBelowPt_row, hcoord_shift k]; dsimp; omega
                · have := congrArg ShiftedStaircase.col hqeq; dsimp at this
                  rw [directlyBelowPt_col, hcoord_shift k]; dsimp; have := p.row_le_col; omega
        · omega
      · let B' := shiftFinsetPred B
        have hB' : B' ⊆ descentSet s' := shiftFinsetPred_subset_descentSet hB
        have hbm : binaryMove (b :: s') B = b :: binaryMove s' B' :=
          binaryMove_cons_of_one_notMem b s' h1
        have hih := ih m' (Nat.lt_succ_self m') s' hs' B' hB'
        have hi2_of_mem : ∀ {i : ℕ}, i ∈ B → 2 ≤ i := fun {i} hi ↦ by
          have hi1 := (mem_descentSet_iff.mp (hB hi)).1.1
          have hne : i ≠ 1 := fun heq ↦ h1 (heq ▸ hi)
          omega
        cases b
        · have hwL : (⟨binaryMove (false :: s') B, (length_binaryMove _ _).trans hs⟩ :
              BinaryWord (m' + 1)) = ⟨false :: binaryMove s' B', by simp [hs']⟩ := Subtype.ext hbm
          rw [hwL, fromBinary_cons_false, fromBinary_cons_false]
          ext p
          simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
          change (∃ hcol : p.col ≤ m',
              (⟨p.row, p.col, p.one_le_row, p.row_le_col, hcol⟩ : ShiftedStaircase m') ∈
                fromBinary ⟨binaryMove s' B', _⟩) ↔
            (∃ hcol : p.col ≤ m',
              (⟨p.row, p.col, p.one_le_row, p.row_le_col, hcol⟩ : ShiftedStaircase m') ∈
                fromBinary ⟨s', hs'⟩) ∧ ¬ ∃ i, ∃ hi : i ∈ B, p = _
          constructor
          · rintro ⟨hcol, hp_mem⟩
            have hp' := (Set.ext_iff.mp hih
              ⟨p.row, p.col, p.one_le_row, p.row_le_col, hcol⟩).mp hp_mem
            simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq] at hp'
            refine ⟨⟨hcol, hp'.1⟩, fun ⟨i, hi, hpeq⟩ ↦ ?_⟩
            have hi2 := hi2_of_mem hi
            have hiB' : i - 1 ∈ B' := mem_shiftFinsetPred_iff.mpr
              ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
            have hcoord : directlyBelowCoord (false :: s') i = directlyBelowCoord s' (i - 1) := by
              conv_lhs => rw [show i = (i - 1) + 1 by omega]
              exact directlyBelowCoord_cons_false s' (i - 1)
            refine hp'.2 ⟨i - 1, hiB', ?_⟩
            ext
            · have := congrArg ShiftedStaircase.row hpeq; simpa [hcoord] using this
            · have := congrArg ShiftedStaircase.col hpeq; simpa [hcoord] using this
          · rintro ⟨⟨hcol, hp_in⟩, hnot⟩
            refine ⟨hcol, (Set.ext_iff.mp hih
              ⟨p.row, p.col, p.one_le_row, p.row_le_col, hcol⟩).mpr ?_⟩
            simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
            refine ⟨hp_in, fun ⟨k, hkB', hqeq⟩ ↦
              hnot ⟨k + 1, (mem_shiftFinsetPred_iff.mp hkB').2, ?_⟩⟩
            have hcoord := directlyBelowCoord_cons_false s' k
            ext
            · have := congrArg ShiftedStaircase.row hqeq; simpa [hcoord] using this
            · have := congrArg ShiftedStaircase.col hqeq; simpa [hcoord] using this
        · have hwL : (⟨binaryMove (true :: s') B, (length_binaryMove _ _).trans hs⟩ :
              BinaryWord (m' + 1)) = ⟨true :: binaryMove s' B', by simp [hs']⟩ := Subtype.ext hbm
          rw [hwL, fromBinary_cons_true, fromBinary_cons_true]
          ext p
          simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
          change (p.row = 1 ∨ ∃ hp2 : 2 ≤ p.row,
              (⟨p.row - 1, p.col - 1, _, _, _⟩ : ShiftedStaircase m') ∈
                fromBinary ⟨binaryMove s' B', _⟩) ↔
            (p.row = 1 ∨ ∃ hp2 : 2 ≤ p.row,
              (⟨p.row - 1, p.col - 1, _, _, _⟩ : ShiftedStaircase m') ∈
                fromBinary ⟨s', hs'⟩) ∧ ¬ ∃ i, ∃ hi : i ∈ B, p = _
          constructor
          · rintro (hp1 | ⟨hp2, hp_mem⟩)
            · refine ⟨.inl hp1, fun ⟨i, hi, hpeq⟩ ↦ ?_⟩
              have hi2 := hi2_of_mem hi
              obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
              have hkB' : k ∈ B' := mem_shiftFinsetPred_iff.mpr ⟨by omega, hi⟩
              have h1_row := (directlyBelowCoord_bounds hs'
                (mem_descentSet_iff.mp (hB' hkB')).1.1
                ((mem_descentSet_iff.mp (hB' hkB')).1.2.trans_eq hs')
                (getElem?_true_of_mem_descentSet (hB' hkB'))).1
              have := congrArg ShiftedStaircase.row hpeq
              rw [hp1, directlyBelowPt_row, directlyBelowCoord_cons_true s' k] at this
              dsimp at this; omega
            · have hp' := (Set.ext_iff.mp hih ⟨p.row - 1, p.col - 1, by omega,
                by have := p.row_le_col; omega,
                by have := p.row_le_col; have := p.col_le; omega⟩).mp hp_mem
              simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq] at hp'
              refine ⟨.inr ⟨hp2, hp'.1⟩, fun ⟨i, hi, hpeq⟩ ↦ ?_⟩
              have hi2 := hi2_of_mem hi
              obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
              refine hp'.2 ⟨k, mem_shiftFinsetPred_iff.mpr ⟨by omega, hi⟩, ?_⟩
              ext
              · have := congrArg ShiftedStaircase.row hpeq
                rw [directlyBelowPt_row, directlyBelowCoord_cons_true s' k] at this
                dsimp at this ⊢; omega
              · have := congrArg ShiftedStaircase.col hpeq
                rw [directlyBelowPt_col, directlyBelowCoord_cons_true s' k] at this
                dsimp at this ⊢; have := p.row_le_col; omega
          · rintro ⟨hp1 | ⟨hp2, hp_in⟩, hnot⟩
            · exact .inl hp1
            · refine .inr ⟨hp2, (Set.ext_iff.mp hih ⟨p.row - 1, p.col - 1, by omega,
                by have := p.row_le_col; omega,
                by have := p.row_le_col; have := p.col_le; omega⟩).mpr ?_⟩
              simp only [SetLike.mem_coe, Set.mem_sdiff, Set.mem_ofPred_eq]
              refine ⟨hp_in, fun ⟨k, hkB', hqeq⟩ ↦
                hnot ⟨k + 1, (mem_shiftFinsetPred_iff.mp hkB').2, ?_⟩⟩
              ext
              · have := congrArg ShiftedStaircase.row hqeq; dsimp at this
                rw [directlyBelowPt_row, directlyBelowCoord_cons_true s' k]; dsimp; omega
              · have := congrArg ShiftedStaircase.col hqeq; dsimp at this
                rw [directlyBelowPt_col, directlyBelowCoord_cons_true s' k]; dsimp
                have := p.row_le_col; omega

/-- Single-move point deletion: for `i ∈ descentSet (toBinary v)`, `binaryMove (toBinary v) {i}`
deletes the single lattice point directly below the `i`-th step of `toBinary v`. -/
theorem coe_fromBinary_binaryMove_singleton {n : ℕ} (v : LowerSet (ShiftedStaircase n)) {i : ℕ}
    (hi : i ∈ descentSet (toBinary v)) :
    (fromBinary ⟨binaryMove (toBinary v) {i},
      (length_binaryMove _ _).trans (length_toBinary v)⟩ : Set (ShiftedStaircase n)) =
      (v : Set (ShiftedStaircase n)) \
        {directlyBelowPt (toBinary v) (length_toBinary v)
          (mem_descentSet_iff.mp hi).1.1
          ((mem_descentSet_iff.mp hi).1.2.trans_eq (length_toBinary v))
          (getElem?_true_of_mem_descentSet hi)} := by
  rw [coe_fromBinary_binaryMove v (Finset.singleton_subset_iff.mpr hi)]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, hp⟩
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    exact hp
  · intro hp
    exact ⟨i, Finset.mem_singleton_self i, hp⟩

private lemma binaryRank_binaryMove_singleton {s : List Bool} {i : ℕ} (hi : i ∈ descentSet s) :
    binaryRank (binaryMove s {i}) + 1 = binaryRank s := by
  have hv := coe_fromBinary_binaryMove_singleton (fromBinary ⟨s, rfl⟩) (by simpa using hi)
  have hp_mem : directlyBelowPt s rfl (mem_descentSet_iff.mp hi).1.1
      (mem_descentSet_iff.mp hi).1.2 (getElem?_true_of_mem_descentSet hi) ∈
      (fromBinary ⟨s, rfl⟩ : Set (ShiftedStaircase s.length)) := by
    change _ ∈ fromBinaryList s
    rw [mem_fromBinaryList_iff_exists_directlyBelow]
    exact ⟨i, (mem_descentSet_iff.mp hi).1.1, (mem_descentSet_iff.mp hi).1.2,
      getElem?_true_of_mem_descentSet hi, le_rfl⟩
  have hcard := Set.ncard_sdiff_singleton_add_one hp_mem (Set.toFinite _)
  have h1 := ncard_fromBinary ⟨binaryMove s {i}, length_binaryMove s {i}⟩
  have h2 := ncard_fromBinary ⟨s, rfl⟩
  have hv' : (fromBinary ⟨binaryMove s {i}, length_binaryMove s {i}⟩ :
      Set (ShiftedStaircase s.length)) =
      (fromBinary ⟨s, rfl⟩ : Set (ShiftedStaircase s.length)) \
        {directlyBelowPt s rfl (mem_descentSet_iff.mp hi).1.1
          (mem_descentSet_iff.mp hi).1.2 (getElem?_true_of_mem_descentSet hi)} := by
    simpa [toBinary_fromBinary] using hv
  rw [← h1, hv', hcard, h2]

private lemma exists_descentSet_of_maximal {n : ℕ} (v : LowerSet (ShiftedStaircase n))
    {t : ShiftedStaircase n} (ht : Maximal (· ∈ v) t) :
    ∃ i, ∃ hi : i ∈ descentSet (toBinary v),
      t = directlyBelowPt (toBinary v) (length_toBinary v)
        (mem_descentSet_iff.mp hi).1.1
        ((mem_descentSet_iff.mp hi).1.2.trans_eq (length_toBinary v))
        (getElem?_true_of_mem_descentSet hi) := by
  have ht_mem : t ∈ fromBinary ⟨toBinary v, length_toBinary v⟩ := by
    rw [fromBinary_toBinary v]; exact ht.prop
  obtain ⟨i, hi₁, hi₂, hsi, htle⟩ := (mem_fromBinary_iff_exists_directlyBelow _ t).mp ht_mem
  let pt := directlyBelowPt (toBinary v) (length_toBinary v) hi₁ hi₂ hsi
  have hpt_mem : pt ∈ v := by
    rw [← fromBinary_toBinary v]
    exact (mem_fromBinary_iff_exists_directlyBelow _ pt).mpr ⟨i, hi₁, hi₂, hsi, le_rfl⟩
  have ht_eq : t = pt := le_antisymm htle (ht.le_of_ge hpt_mem htle)
  have hi_desc : i ∈ descentSet (toBinary v) := by
    rw [mem_descentSet_iff, length_toBinary v]
    refine ⟨⟨hi₁, hi₂⟩, ?_⟩
    rcases eq_or_lt_of_le hi₂ with rfl | hlt
    · exact .inr ⟨rfl, hsi⟩
    · refine .inl ⟨by omega, hsi, ?_⟩
      have hlt' : i < (toBinary v).length := by rwa [length_toBinary v]
      rcases hnext : (toBinary v)[i]? with _ | b
      · rw [List.getElem?_eq_none_iff] at hnext; omega
      · cases b
        · rfl
        · exfalso
          let pt1 := directlyBelowPt (toBinary v) (length_toBinary v) (by omega : 1 ≤ i + 1)
            (by omega : i + 1 ≤ n) (by simpa using hnext)
          have hpt1_mem : pt1 ∈ v := by
            rw [← fromBinary_toBinary v]
            exact (mem_fromBinary_iff_exists_directlyBelow _ pt1).mpr
              ⟨i + 1, by omega, by omega, by simpa using hnext, le_rfl⟩
          have hsum_succ : (((toBinary v).take (i + 1)).map bitNat).sum =
              (((toBinary v).take i).map bitNat).sum + 1 := by
            rw [List.take_add_one, hnext]; simp
          have hlt_pt : pt < pt1 := by
            rw [ShiftedStaircase.lt_iff]
            dsimp [pt, pt1]
            rw [directlyBelowCoord_def, directlyBelowCoord_def, length_toBinary, hsum_succ]
            dsimp; omega
          have htle1 : t ≤ pt1 := ht_eq ▸ hlt_pt.le
          exact hlt_pt.not_ge (ht_eq ▸ ht.le_of_ge hpt1_mem htle1)
  exact ⟨i, hi_desc, ht_eq⟩

private lemma eq_fromBinary_of_toBinary_eq {n : ℕ} {u : LowerSet (ShiftedStaircase n)}
    (w : BinaryWord n) (hu : toBinary u = w.1) : u = fromBinary w :=
  toBinary_injective (hu.trans (toBinary_fromBinary w).symm)

/-- Covering characterization in `LowerSet (ShiftedStaircase n)`: `u ⋖ v` if and only if
`toBinary u = binaryMove (toBinary v) {i}` for some `i ∈ descentSet (toBinary v)`. -/
theorem covBy_shiftedStaircase_iff {n : ℕ} {u v : LowerSet (ShiftedStaircase n)} :
    u ⋖ v ↔ ∃ i ∈ descentSet (toBinary v), toBinary u = binaryMove (toBinary v) {i} := by
  constructor
  · intro huv
    obtain ⟨t, ht, rfl⟩ := LowerSet.covBy_iff.mp huv
    obtain ⟨i, hi, rfl⟩ := exists_descentSet_of_maximal v ht
    refine ⟨i, hi, ?_⟩
    have hset : (LowerSet.eraseMax v ht : Set (ShiftedStaircase n)) =
        (fromBinary ⟨binaryMove (toBinary v) {i},
          (length_binaryMove _ _).trans (length_toBinary v)⟩ : Set (ShiftedStaircase n)) := by
      rw [LowerSet.coe_eraseMax, coe_fromBinary_binaryMove_singleton v hi]
    rw [SetLike.ext' hset, toBinary_fromBinary]
  · rintro ⟨i, hi, hu⟩
    have hle : u ≤ v := by
      rw [eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary v) {i},
        (length_binaryMove _ _).trans (length_toBinary v)⟩ hu,
        ← LowerSet.coe_subset_coe, coe_fromBinary_binaryMove_singleton v hi]
      exact Set.sdiff_subset
    have hgr : grade ℕ u + 1 = grade ℕ v := by
      rw [grade_eq_binaryRank, grade_eq_binaryRank, hu]
      exact binaryRank_binaryMove_singleton hi
    have hlt : u < v := lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hgr; omega
    have hcov_nat : grade ℕ u ⋖ grade ℕ v := ⟨by omega, fun k hk1 hk2 ↦ by omega⟩
    exact covBy_iff_lt_covBy_grade.mpr ⟨hlt, hcov_nat⟩

/-- Meet lemma with `insert v` (valid for all `T ⊆ descentSet (toBinary v)`, including `T = ∅`):
the greatest lower bound of `insert v {u | ∃ i ∈ T, toBinary u = binaryMove (toBinary v) {i}}`
in `LowerSet (ShiftedStaircase n)` is the order ideal with binary representation
`binaryMove (toBinary v) T`. -/
theorem isGLB_insert_fromBinary_binaryMove {n : ℕ} (v : LowerSet (ShiftedStaircase n))
    {T : Finset ℕ} (hT : T ⊆ descentSet (toBinary v)) :
    IsGLB (insert v {u : LowerSet (ShiftedStaircase n) |
        ∃ i ∈ T, toBinary u = binaryMove (toBinary v) {i}})
      (fromBinary ⟨binaryMove (toBinary v) T,
        (length_binaryMove _ _).trans (length_toBinary v)⟩) := by
  have hw_coe := coe_fromBinary_binaryMove v hT
  refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← LowerSet.coe_subset_coe, hw_coe]
    rcases Set.mem_insert_iff.mp hu with rfl | ⟨i, hiT, hui⟩
    · exact Set.sdiff_subset
    · rw [eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary v) {i},
        (length_binaryMove _ _).trans (length_toBinary v)⟩ hui,
        coe_fromBinary_binaryMove_singleton v (hT hiT)]
      exact fun p ⟨hpv, hpnot⟩ ↦ ⟨hpv, fun hpeq ↦ hpnot ⟨i, hiT, Set.mem_singleton_iff.mp hpeq⟩⟩
  · rw [← LowerSet.coe_subset_coe, hw_coe]
    intro p hpz
    refine ⟨hz (Set.mem_insert v _) hpz, fun ⟨i, hiT, hpeq⟩ ↦ ?_⟩
    let ui := fromBinary ⟨binaryMove (toBinary v) {i},
      (length_binaryMove _ _).trans (length_toBinary v)⟩
    have hpui : p ∈ (ui : Set (ShiftedStaircase n)) :=
      hz (Set.mem_insert_of_mem v ⟨i, hiT, toBinary_fromBinary _⟩) hpz
    rw [coe_fromBinary_binaryMove_singleton v (hT hiT)] at hpui
    exact hpui.2 (Set.mem_singleton_iff.mpr hpeq)

/-- Nonempty meet lemma on `LowerSet (ShiftedStaircase n)`: for any `v` and any nonempty
`T ⊆ descentSet (toBinary v)`, the greatest lower bound of
`{u | ∃ i ∈ T, toBinary u = binaryMove (toBinary v) {i}}` is the order ideal with binary
representation `binaryMove (toBinary v) T`. -/
theorem isGLB_fromBinary_binaryMove_of_nonempty {n : ℕ} (v : LowerSet (ShiftedStaircase n))
    {T : Finset ℕ} (hT : T ⊆ descentSet (toBinary v)) (hne : T.Nonempty) :
    IsGLB {u : LowerSet (ShiftedStaircase n) |
        ∃ i ∈ T, toBinary u = binaryMove (toBinary v) {i}}
      (fromBinary ⟨binaryMove (toBinary v) T,
        (length_binaryMove _ _).trans (length_toBinary v)⟩) := by
  have hins := isGLB_insert_fromBinary_binaryMove v hT
  obtain ⟨i₀, hi₀⟩ := hne
  have hu₀_le : fromBinary ⟨binaryMove (toBinary v) {i₀},
      (length_binaryMove _ _).trans (length_toBinary v)⟩ ≤ v := by
    rw [← LowerSet.coe_subset_coe, coe_fromBinary_binaryMove_singleton v (hT hi₀)]
    exact Set.sdiff_subset
  refine ⟨fun u hu ↦ hins.1 (Set.mem_insert_of_mem v hu), fun z hz ↦ hins.2 ?_⟩
  rintro u (rfl | hu)
  · exact (hz ⟨i₀, hi₀, toBinary_fromBinary _⟩).trans hu₀_le
  · exact hz hu

/-- Complete-lattice infimum form of the nonempty meet lemma (`sInf`). -/
theorem sInf_fromBinary_binaryMove_of_nonempty {n : ℕ} (v : LowerSet (ShiftedStaircase n))
    {T : Finset ℕ} (hT : T ⊆ descentSet (toBinary v)) (hne : T.Nonempty) :
    sInf {u : LowerSet (ShiftedStaircase n) |
        ∃ i ∈ T, toBinary u = binaryMove (toBinary v) {i}} =
      fromBinary ⟨binaryMove (toBinary v) T,
        (length_binaryMove _ _).trans (length_toBinary v)⟩ :=
  (isGLB_sInf _).unique (isGLB_fromBinary_binaryMove_of_nonempty v hT hne)

/-- Non-degenerate empty-subset counterexample on `LowerSet (ShiftedStaircase 3)`: for the
interior order ideal `v = fromBinary ⟨[true, false, true], rfl⟩` (`s = 101`, `v ≠ ⊥`, `v ≠ ⊤`,
`descentSet s = {1, 3}`) and `T = ∅ ⊆ descentSet s`, the empty family of order ideals has unique
greatest lower bound `⊤` (`111`), whereas `fromBinary ⟨binaryMove [true, false, true] ∅, rfl⟩ = v`
is not its greatest lower bound. -/
theorem not_isGLB_empty_shiftedStaircase_three :
    let v : LowerSet (ShiftedStaircase 3) := fromBinary ⟨[true, false, true], rfl⟩
    let S : Set (LowerSet (ShiftedStaircase 3)) :=
      {u | ∃ i ∈ (∅ : Finset ℕ), toBinary u = binaryMove (toBinary v) {i}}
    v ≠ ⊥ ∧ v ≠ ⊤ ∧ descentSet (toBinary v) = {1, 3} ∧
      (∅ : Finset ℕ) ⊆ descentSet (toBinary v) ∧
      IsGLB S ⊤ ∧
      ¬ IsGLB S (fromBinary ⟨binaryMove [true, false, true] ∅, rfl⟩) := by
  let v : LowerSet (ShiftedStaircase 3) := fromBinary ⟨[true, false, true], rfl⟩
  have htv : toBinary v = [true, false, true] := toBinary_fromBinary _
  have hne_bot : v ≠ ⊥ := fun h ↦ by
    have := congrArg toBinary h
    rw [htv, toBinary_bot] at this; revert this; decide
  have hne_top : v ≠ ⊤ := fun h ↦ by
    have := congrArg toBinary h
    rw [htv, toBinary_top] at this; revert this; decide
  have hdesc : descentSet (toBinary v) = {1, 3} := by rw [htv]; decide
  have hS : {u : LowerSet (ShiftedStaircase 3) |
      ∃ i ∈ (∅ : Finset ℕ), toBinary u = binaryMove (toBinary v) {i}} = ∅ := by ext u; simp
  refine ⟨hne_bot, hne_top, hdesc, Finset.empty_subset _, hS ▸ isGLB_empty, fun hglb ↦ ?_⟩
  rw [hS] at hglb
  have htb : toBinary (fromBinary ⟨binaryMove [true, false, true] ∅, rfl⟩) =
      toBinary (⊤ : LowerSet (ShiftedStaircase 3)) :=
    congrArg toBinary (hglb.unique isGLB_empty)
  have hL : toBinary (fromBinary ⟨binaryMove [true, false, true] ∅, rfl⟩) =
      [true, false, true] := by rw [toBinary_fromBinary]; decide
  rw [hL, toBinary_top] at htb; revert htb; decide

/-- Characterization of Ungar moves on `LowerSet (ShiftedStaircase n)`: `u ∈ ungarMoves v` iff
`toBinary u = binaryMove (toBinary v) T` for some `T ⊆ descentSet (toBinary v)`. -/
theorem mem_ungarMoves_shiftedStaircase_iff {n : ℕ} {u v : LowerSet (ShiftedStaircase n)} :
    u ∈ ungarMoves v ↔
      ∃ T ⊆ descentSet (toBinary v), toBinary u = binaryMove (toBinary v) T := by
  rw [mem_ungarMoves_iff]
  constructor
  · rintro ⟨S, hS, hglb⟩
    classical
    let T : Finset ℕ := (descentSet (toBinary v)).filter fun i ↦
      fromBinary ⟨binaryMove (toBinary v) {i},
        (length_binaryMove _ _).trans (length_toBinary v)⟩ ∈ S
    have hT : T ⊆ descentSet (toBinary v) := Finset.filter_subset _ _
    have hset : S = {w : LowerSet (ShiftedStaircase n) |
        ∃ i ∈ T, toBinary w = binaryMove (toBinary v) {i}} := by
      ext w
      simp only [Set.mem_ofPred_eq, T, Finset.mem_filter]
      constructor
      · intro hwS
        obtain ⟨i, hi, hwi⟩ := covBy_shiftedStaircase_iff.mp (mem_lowerCovers_iff.mp (hS hwS))
        refine ⟨i, ⟨hi, ?_⟩, hwi⟩
        rwa [← eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary v) {i},
          (length_binaryMove _ _).trans (length_toBinary v)⟩ hwi]
      · rintro ⟨i, ⟨-, hmem⟩, hwi⟩
        rwa [eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary v) {i},
          (length_binaryMove _ _).trans (length_toBinary v)⟩ hwi]
    rw [hset] at hglb
    exact ⟨T, hT, by rw [hglb.unique (isGLB_insert_fromBinary_binaryMove v hT),
      toBinary_fromBinary]⟩
  · rintro ⟨T, hT, hu⟩
    refine ⟨{w | ∃ i ∈ T, toBinary w = binaryMove (toBinary v) {i}},
      fun w ⟨i, hiT, hwi⟩ ↦
        mem_lowerCovers_iff.mpr (covBy_shiftedStaircase_iff.mpr ⟨i, hT hiT, hwi⟩),
      eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary v) T,
        (length_binaryMove _ _).trans (length_toBinary v)⟩ hu ▸
        isGLB_insert_fromBinary_binaryMove v hT⟩

/-- Characterization of nontrivial Ungar moves (`u ∈ ungarMoves v \ {v}`) on
`LowerSet (ShiftedStaircase n)`. -/
theorem mem_ungarMoves_sdiff_singleton_shiftedStaircase_iff {n : ℕ}
    {u v : LowerSet (ShiftedStaircase n)} :
    u ∈ ungarMoves v \ {v} ↔
      ∃ T ⊆ descentSet (toBinary v), T.Nonempty ∧ toBinary u = binaryMove (toBinary v) T := by
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_ungarMoves_shiftedStaircase_iff]
  constructor
  · rintro ⟨⟨T, hT, hu⟩, hne⟩
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · rw [binaryMove_empty] at hu; exact absurd (toBinary_injective hu) hne
    · exact ⟨T, hT, hTne, hu⟩
  · rintro ⟨T, hT, ⟨i₀, hi₀⟩, hu⟩
    refine ⟨⟨T, hT, hu⟩, fun heq ↦ ?_⟩
    subst heq
    have hu_lt : binaryRank (binaryMove (toBinary u) {i₀}) + 1 = binaryRank (toBinary u) :=
      binaryRank_binaryMove_singleton (hT hi₀)
    have hle : fromBinary ⟨binaryMove (toBinary u) T,
        (length_binaryMove _ _).trans (length_toBinary u)⟩ ≤
      fromBinary ⟨binaryMove (toBinary u) {i₀},
        (length_binaryMove _ _).trans (length_toBinary u)⟩ :=
      (isGLB_insert_fromBinary_binaryMove u hT).1
        (Set.mem_insert_of_mem u ⟨i₀, hi₀, toBinary_fromBinary _⟩)
    have hfw : fromBinary ⟨binaryMove (toBinary u) T,
        (length_binaryMove _ _).trans (length_toBinary u)⟩ = u :=
      (eq_fromBinary_of_toBinary_eq ⟨binaryMove (toBinary u) T,
        (length_binaryMove _ _).trans (length_toBinary u)⟩ hu).symm
    rw [hfw] at hle
    have hgr : (u : Set (ShiftedStaircase n)).ncard ≤
        (fromBinary ⟨binaryMove (toBinary u) {i₀},
          (length_binaryMove _ _).trans (length_toBinary u)⟩ : Set _).ncard :=
      Set.ncard_le_ncard hle (Set.toFinite _)
    rw [← grade_lowerSet_shiftedStaircase, grade_eq_binaryRank, ncard_fromBinary] at hgr
    dsimp only at hgr
    omega

end Papers.arxiv_2406_10927
