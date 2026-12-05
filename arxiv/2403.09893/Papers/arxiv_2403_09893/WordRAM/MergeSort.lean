module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import Mathlib.Data.List.Perm.Basic

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Word-RAM Merge Sort on Key Pairs (`arXiv:2403.09893`, §4)

This module implements an `O(n log n)`-time, `O(n)`-space deterministic bottom-up iterative merge
sort in `Memory.Prog`, realized onto uniform width-blind Word-RAM code via `realize`. It sorts an
index array `bArr[0..n)` of indices `< n` lexicographically by the key pair
`(mem (bK1 + i), mem (bK2 + i))` using a caller-supplied scratch buffer `bTmp[0..n)` (zero
additional allocations), serving as the `O(n log n)` sorting primitive for prefix-doubling suffix
array construction in `WordRAM/SuffixArray.lean`.

## Main definitions

* `KeyLe`: lexicographic total preorder on indices induced by `(k1, k2)`.
* `memSlice`: length-`len` list slice read from `mem` starting at `base`.
* `MergeEnv`, `MergeState`, `SortEnv`, `ValidSortEnv`: word-encoded parameters, state, and layout
  validity for iterative merge sort.
* `mergePassProg`, `mergeSortPairsProg`: single bottom-up merge pass (`≤ 9 * n` memory ops) and
  full `L`-pass bottom-up merge sort (`≤ 9 * n * L` memory ops).

## Main results

* `mergeSortPairsProg_realizes`: Word-RAM realization certificate (`Realizes .exact`).
* `mergeSortPairsProg_spec`: exact permutation, full pairwise sortedness under `KeyLe`, frame
  preservation outside `bArr` and `bTmp`, admissibility, and `≤ 9 * n * L` memory-cost bound.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Key Preorder and Memory Slices -/

/-- Lexicographic preorder on indices induced by a key pair `(k1, k2)`. -/
@[expose] def KeyLe (k1 k2 : ℕ → ℕ) (a b : ℕ) : Prop :=
  k1 a < k1 b ∨ (k1 a = k1 b ∧ k2 a ≤ k2 b)

/-- Lexicographic pair comparison characterization of `KeyLe`. -/
theorem keyLe_iff (k1 k2 : ℕ → ℕ) (a b : ℕ) :
    KeyLe k1 k2 a b ↔ k1 a < k1 b ∨ (k1 a = k1 b ∧ k2 a ≤ k2 b) := Iff.rfl

/-- `KeyLe` is reflexive. -/
theorem keyLe_refl (k1 k2 : ℕ → ℕ) (a : ℕ) : KeyLe k1 k2 a a :=
  Or.inr ⟨rfl, le_rfl⟩

/-- `KeyLe` is transitive. -/
theorem keyLe_trans (k1 k2 : ℕ → ℕ) {a b c : ℕ}
    (hab : KeyLe k1 k2 a b) (hbc : KeyLe k1 k2 b c) : KeyLe k1 k2 a c := by
  unfold KeyLe at hab hbc ⊢; omega

/-- `KeyLe` is total. -/
theorem keyLe_total (k1 k2 : ℕ → ℕ) (a b : ℕ) : KeyLe k1 k2 a b ∨ KeyLe k1 k2 b a := by
  unfold KeyLe; omega

/-- Read a contiguous slice `[mem base, ..., mem (base + len - 1)]` from memory. -/
@[expose] def memSlice (mem : ℕ → ℕ) (base len : ℕ) : List ℕ :=
  (List.range len).map (fun k => mem (base + k))

/-- Empty memory slice (`len = 0`) is `[]`. -/
theorem memSlice_zero (mem : ℕ → ℕ) (base : ℕ) : memSlice mem base 0 = [] := rfl

/-- Length of `memSlice`. -/
@[simp] theorem length_memSlice (mem : ℕ → ℕ) (base len : ℕ) :
    (memSlice mem base len).length = len := by
  simp [memSlice]

/-- Indexing into `memSlice`. -/
@[simp] theorem getElem_memSlice (mem : ℕ → ℕ) (base len i : ℕ)
    (hi : i < (memSlice mem base len).length) :
    (memSlice mem base len)[i]'hi = mem (base + i) := by
  simp [memSlice]

/-- Splitting a `memSlice` at `a + b`. -/
theorem memSlice_add (mem : ℕ → ℕ) (base a b : ℕ) :
    memSlice mem base (a + b) = memSlice mem base a ++ memSlice mem (base + a) b := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [length_memSlice] at hi
  rw [getElem_memSlice]
  by_cases hia : i < a
  · rw [List.getElem_append_left (by simp [hia]), getElem_memSlice]
  · rw [List.getElem_append_right (by simp; omega), getElem_memSlice]
    simp only [length_memSlice]
    congr 1; omega

/-- `memSlice` is invariant under updates outside `[base, base + len)`. -/
theorem memSlice_congr {m₁ m₂ : ℕ → ℕ} {base len : ℕ}
    (h : ∀ k < len, m₁ (base + k) = m₂ (base + k)) :
    memSlice m₁ base len = memSlice m₂ base len := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [getElem_memSlice, getElem_memSlice]
  exact h i (by simpa using hi)

/-- Appending one element at the end of `memSlice`. -/
theorem memSlice_succ (mem : ℕ → ℕ) (base len : ℕ) :
    memSlice mem base (len + 1) = memSlice mem base len ++ [mem (base + len)] := by
  rw [memSlice_add]; simp [memSlice]

/-- Slice of a `memSlice` equals a sub-`memSlice`. -/
theorem drop_take_memSlice (mem : ℕ → ℕ) (base len lo hi : ℕ) (hhi : hi ≤ len) :
    ((memSlice mem base len).drop lo).take (hi - lo) = memSlice mem (base + lo) (hi - lo) := by
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  rw [List.getElem_take, List.getElem_drop, getElem_memSlice, getElem_memSlice]
  congr 1; omega

/-! ## Word-Encoded Environment and State Records -/

/-- Parameters for a single bottom-up merge pass of run width `runLen`. -/
@[ext]
structure MergeEnv where
  /-- Length of the array to sort. -/
  n : ℕ
  /-- Base address of the index array `bArr[0..n)`. -/
  bArr : ℕ
  /-- Base address of the scratch buffer `bTmp[0..n)`. -/
  bTmp : ℕ
  /-- Base address of the primary key array `bK1[0..n)`. -/
  bK1 : ℕ
  /-- Base address of the secondary key array `bK2[0..n)`. -/
  bK2 : ℕ
  /-- Current sorted run width `runLen`. -/
  runLen : ℕ
  deriving DecidableEq, Repr

/-- Faithful 6-word encoding of `MergeEnv`. -/
word_enc_structure encMergeEnv : MergeEnv where
  n : wordWords,
  bArr : wordWords,
  bTmp : wordWords,
  bK1 : wordWords,
  bK2 : wordWords,
  runLen : wordWords

/-- Registered `WordEncoding` for `MergeEnv`. -/
instance instWordEncodingMergeEnv : WordEncoding MergeEnv := ⟨6, encMergeEnv⟩

/-- State of the single-loop bottom-up merge pass. -/
@[ext]
structure MergeState where
  /-- Start of the active merged pair `[lo, hi)`. -/
  lo : ℕ
  /-- Split point `mid = min (lo + runLen) n`. -/
  mid : ℕ
  /-- End of the active merged pair `hi = min (mid + runLen) n`. -/
  hi : ℕ
  /-- Cursor in the left run `[lo, mid)`. -/
  i : ℕ
  /-- Cursor in the right run `[mid, hi)`. -/
  j : ℕ
  /-- Next output index `out ∈ [lo, hi)` written into `bTmp`. -/
  out : ℕ
  deriving DecidableEq, Repr

/-- Faithful 6-word encoding of `MergeState`. -/
word_enc_structure encMergeState : MergeState where
  lo : wordWords,
  mid : wordWords,
  hi : wordWords,
  i : wordWords,
  j : wordWords,
  out : wordWords

/-- Registered `WordEncoding` for `MergeState`. -/
instance instWordEncodingMergeState : WordEncoding MergeState := ⟨6, encMergeState⟩

/-- Parameters for full `L`-pass bottom-up merge sort (`n ≤ 2^L`). -/
@[ext]
structure SortEnv where
  /-- Length of the array to sort. -/
  n : ℕ
  /-- Base address of the index array `bArr[0..n)`. -/
  bArr : ℕ
  /-- Base address of the scratch buffer `bTmp[0..n)`. -/
  bTmp : ℕ
  /-- Base address of the primary key array `bK1[0..n)`. -/
  bK1 : ℕ
  /-- Base address of the secondary key array `bK2[0..n)`. -/
  bK2 : ℕ
  /-- Number of doubling passes `L` (`n ≤ 2^L`). -/
  L : ℕ
  deriving DecidableEq, Repr

/-- Faithful 6-word encoding of `SortEnv`. -/
word_enc_structure encSortEnv : SortEnv where
  n : wordWords,
  bArr : wordWords,
  bTmp : wordWords,
  bK1 : wordWords,
  bK2 : wordWords,
  L : wordWords

/-- Registered `WordEncoding` for `SortEnv`. -/
instance instWordEncodingSortEnv : WordEncoding SortEnv := ⟨6, encSortEnv⟩

/-- Disjointness and frontier layout validity for `SortEnv`. -/
structure ValidSortEnv (e : SortEnv) (s : Memory.State) : Prop where
  /-- `bArr` fits below frontier. -/
  hArr : e.bArr + e.n ≤ s.frontier
  /-- `bTmp` fits below frontier. -/
  hTmp : e.bTmp + e.n ≤ s.frontier
  /-- `bK1` fits below frontier. -/
  hK1 : e.bK1 + e.n ≤ s.frontier
  /-- `bK2` fits below frontier. -/
  hK2 : e.bK2 + e.n ≤ s.frontier
  /-- `bArr` and `bTmp` are disjoint. -/
  hDisjAT : e.bArr + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bArr
  /-- `bK1` is disjoint from `bArr`. -/
  hDisjK1A : e.bK1 + e.n ≤ e.bArr ∨ e.bArr + e.n ≤ e.bK1
  /-- `bK1` is disjoint from `bTmp`. -/
  hDisjK1T : e.bK1 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK1
  /-- `bK2` is disjoint from `bArr`. -/
  hDisjK2A : e.bK2 + e.n ≤ e.bArr ∨ e.bArr + e.n ≤ e.bK2
  /-- `bK2` is disjoint from `bTmp`. -/
  hDisjK2T : e.bK2 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK2

/-! ## Word-RAM Merge Pass and Full Merge Sort -/

/-- Advance `MergeState` after writing `bTmp[out]` and updating cursors to `(i', j')`. -/
private def advanceMergeState (e : MergeEnv) (st : MergeState) (i' j' : ℕ) : MergeState :=
  if st.out + 1 = st.hi then
    if st.hi + e.runLen ≤ e.n then
      if st.hi + e.runLen + e.runLen ≤ e.n then
        ⟨st.hi, st.hi + e.runLen, st.hi + e.runLen + e.runLen,
          st.hi, st.hi + e.runLen, st.out + 1⟩
      else
        ⟨st.hi, st.hi + e.runLen, e.n, st.hi, st.hi + e.runLen, st.out + 1⟩
    else
      ⟨st.hi, e.n, e.n, st.hi, e.n, st.out + 1⟩
  else
    ⟨st.lo, st.mid, st.hi, i', j', st.out + 1⟩

/-- Monadic version of `advanceMergeState` lifting conditionals for `realize` (zero memory ops). -/
private def advanceMergeProg (e : MergeEnv) (st : MergeState) (i' j' : ℕ) :
    Memory.Prog MergeState :=
  if st.out + 1 = st.hi then
    if st.hi + e.runLen ≤ e.n then
      if st.hi + e.runLen + e.runLen ≤ e.n then
        pure ⟨st.hi, st.hi + e.runLen, st.hi + e.runLen + e.runLen,
          st.hi, st.hi + e.runLen, st.out + 1⟩
      else
        pure ⟨st.hi, st.hi + e.runLen, e.n, st.hi, st.hi + e.runLen, st.out + 1⟩
    else
      pure ⟨st.hi, e.n, e.n, st.hi, e.n, st.out + 1⟩
  else
    pure ⟨st.lo, st.mid, st.hi, i', j', st.out + 1⟩

private theorem advanceMergeProg_result (e : MergeEnv) (st : MergeState) (i' j' : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (advanceMergeProg e st i' j') =
      advanceMergeState e st i' j' := by
  unfold advanceMergeProg advanceMergeState
  split_ifs <;> rfl

private theorem advanceMergeProg_state (e : MergeEnv) (st : MergeState) (i' j' : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (advanceMergeProg e st i' j') = s := by
  unfold advanceMergeProg
  split_ifs <;> rfl

private theorem advanceMergeProg_valid (w : ℕ) (e : MergeEnv) (st : MergeState) (i' j' : ℕ)
    (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (advanceMergeProg e st i' j')) := by
  unfold advanceMergeProg
  exact validHistory_ite
    (fun _ => validHistory_ite
      (fun _ => validHistory_ite
        (fun _ => validHistory_pure w _ _) (fun _ => validHistory_pure w _ _))
      (fun _ => validHistory_pure w _ _))
    (fun _ => validHistory_pure w _ _)

private theorem advanceMergeProg_cost (e : MergeEnv) (st : MergeState) (i' j' : ℕ)
    (s : Memory.State) :
    memoryCost (advanceMergeProg e st i' j') s = 0 := by
  unfold advanceMergeProg
  split_ifs <;> rfl

/-- One output-element step of the bottom-up merge pass (`≤ 7` memory operations). -/
private def mergeStepProg (x : MergeEnv × MergeState) : Memory.Prog MergeState := do
  let e := x.1
  let st := x.2
  if st.i < st.mid then
    if st.j < st.hi then
      let a ← Memory.read (e.bArr + st.i)
      let b ← Memory.read (e.bArr + st.j)
      let k1a ← Memory.read (e.bK1 + a)
      let k2a ← Memory.read (e.bK2 + a)
      let k1b ← Memory.read (e.bK1 + b)
      let k2b ← Memory.read (e.bK2 + b)
      if k1a < k1b ∨ (k1a = k1b ∧ k2a ≤ k2b) then
        Memory.write (e.bTmp + st.out) a
        advanceMergeProg e st (st.i + 1) st.j
      else
        Memory.write (e.bTmp + st.out) b
        advanceMergeProg e st st.i (st.j + 1)
    else
      let a ← Memory.read (e.bArr + st.i)
      Memory.write (e.bTmp + st.out) a
      advanceMergeProg e st (st.i + 1) st.j
  else
    let b ← Memory.read (e.bArr + st.j)
    Memory.write (e.bTmp + st.out) b
    advanceMergeProg e st st.i (st.j + 1)

private abbrev MergeStepSafe (w : ℕ) (x : MergeEnv × MergeState) (s : Memory.State) : Prop :=
  let e := x.1
  let st := x.2
  st.out < e.n ∧ st.hi ≤ e.n ∧
    Fits w (e.bArr + st.i) ∧ Fits w (e.bArr + st.j) ∧ Fits w (e.bTmp + st.out) ∧
    Fits w (st.i + 1) ∧ Fits w (st.j + 1) ∧ Fits w (st.out + 1) ∧
    Fits w (st.hi + e.runLen) ∧ Fits w (e.n + e.runLen) ∧
    (st.i < st.mid → st.j < st.hi →
      Fits w (e.bK1 + s.mem (e.bArr + st.i)) ∧ Fits w (e.bK2 + s.mem (e.bArr + st.i)) ∧
      Fits w (e.bK1 + s.mem (e.bArr + st.j)) ∧ Fits w (e.bK2 + s.mem (e.bArr + st.j)))

private theorem mergeStepProg_realizes :
    Realizes .exact mergeStepProg (appendWords encMergeEnv encMergeState) encMergeState
      MergeStepSafe (fun _ _ => 0) := by
  unfold mergeStepProg advanceMergeProg
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    first
    | assumption
    | exact h10.of_le (by omega)
    | (obtain ⟨_, _, _, _⟩ := h11 ‹_› ‹_›; assumption)

private theorem iterationSafe_map_env {δ₁ δ₂ σ : Type} (f : δ₁ → δ₂)
    (body : δ₂ × σ → Memory.Prog σ) (safe : ℕ → δ₂ × σ → Memory.State → Prop)
    (w : ℕ) (d : δ₁) (n : ℕ) (a : σ) (s : Memory.State)
    (h : iterationSafe body safe w (f d) n a s) :
    iterationSafe (fun x => body (f x.1, x.2)) (fun w x s => safe w (f x.1, x.2) s) w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih =>
    exact ⟨h.1, ih _ _ h.2⟩

/-- Copy one word from `src + idx` to `dst + idx` and return `idx + 1`. -/
private def copyArrayStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (x.1.1 + x.2)
  Memory.write (x.1.2 + x.2) v
  pure (x.2 + 1)

private abbrev CopyStepSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.1 + x.2) ∧ Fits w (x.1.2 + x.2) ∧ Fits w (x.2 + 1)

private theorem copyArrayStep_realizes :
    Realizes .exact copyArrayStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      CopyStepSafe (fun _ _ => 0) := by
  unfold copyArrayStep
  realize
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

/-- Single bottom-up merge pass of run width `e.runLen`: merges adjacent runs of `bArr` into
`bTmp` and copies `bTmp` back to `bArr` (`≤ 9 * e.n` memory ops, `0` allocations). -/
def mergePassProg (e : MergeEnv) : Memory.Prog ℕ := do
  let _ ←
    if e.runLen ≤ e.n then
      if e.runLen + e.runLen ≤ e.n then
        iterate mergeStepProg e e.n ⟨0, e.runLen, e.runLen + e.runLen, 0, e.runLen, 0⟩
      else
        iterate mergeStepProg e e.n ⟨0, e.runLen, e.n, 0, e.runLen, 0⟩
    else
      iterate mergeStepProg e e.n ⟨0, e.n, e.n, 0, e.n, 0⟩
  iterate copyArrayStep (e.bTmp, e.bArr) e.n 0

/-- Safety domain of `mergePassProg`. -/
def MergePassSafe (w : ℕ) (e : MergeEnv) (s : Memory.State) : Prop :=
  let mid0 := if e.runLen ≤ e.n then e.runLen else e.n
  let hi0 := if mid0 + e.runLen ≤ e.n then mid0 + e.runLen else e.n
  let s1 := (Memory.spec 0).clientState s
    (iterate mergeStepProg e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩)
  Fits w (e.n + e.runLen) ∧
    iterationSafe mergeStepProg MergeStepSafe w e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩ s ∧
    iterationSafe copyArrayStep CopyStepSafe w (e.bTmp, e.bArr) e.n 0 s1

/-- Word-RAM realization of `mergePassProg` (with local work `2 * e.n`). -/
theorem mergePassProg_realizes :
    Realizes .exact mergePassProg encMergeEnv wordWords MergePassSafe (fun e _ => 2 * e.n) := by
  unfold mergePassProg
  realize [mergeStepProg_realizes, copyArrayStep_realizes]
  all_goals
    rcases h with ⟨hfit, hs1, hs2⟩
    first
    | exact hfit.of_le (by omega)
    | (simp only [iterationWork_zero]; split_ifs <;> omega)
    | (split_ifs at hs1; all_goals first | exact hs1 | omega)
    | (exact iterationSafe_map_env (f := fun d' : MergeEnv × MergeState => (d'.1.bTmp, d'.1.bArr))
        copyArrayStep CopyStepSafe w _ d.n 0 _
        (by split_ifs at hs2; all_goals first | exact hs2 | omega))
    | (exact iterationSafe_map_env (f := fun d' : MergeEnv × ℕ => d'.1)
        mergeStepProg MergeStepSafe w _ d.n _ _
        (by split_ifs at hs1; all_goals first | exact hs1 | omega))
    | (exact iterationSafe_map_env
        (f := fun d' : (MergeEnv × ℕ) × MergeState => (d'.1.1.bTmp, d'.1.1.bArr))
        copyArrayStep CopyStepSafe w _ d.n 0 _
        (by split_ifs at hs2; all_goals first | exact hs2 | omega))

private def sortRoundStep (x : SortEnv × ℕ) : Memory.Prog ℕ := do
  let e := x.1
  let runLen := x.2
  let _ ← mergePassProg ⟨e.n, e.bArr, e.bTmp, e.bK1, e.bK2, runLen⟩
  pure (runLen + runLen)

private abbrev SortRoundSafe (w : ℕ) (x : SortEnv × ℕ) (s : Memory.State) : Prop :=
  let e := x.1
  let runLen := x.2
  MergePassSafe w ⟨e.n, e.bArr, e.bTmp, e.bK1, e.bK2, runLen⟩ s ∧ Fits w (runLen + runLen)

private theorem sortRoundStep_realizes :
    Realizes .exact sortRoundStep (appendWords encSortEnv wordWords) wordWords
      SortRoundSafe (fun x _ => 2 * x.1.n) := by
  unfold sortRoundStep
  realize [mergePassProg_realizes]
  all_goals
    rcases h with ⟨_, _⟩
    assumption

/-- Full `e.L`-pass bottom-up iterative merge sort on `bArr[0..n)` using `bTmp[0..n)` by keys
`(bK1, bK2)` (`≤ 9 * n * L` memory operations, `0` allocations). -/
def mergeSortPairsProg (e : SortEnv) : Memory.Prog ℕ :=
  iterate sortRoundStep e e.L 1

/-- Safety domain of `mergeSortPairsProg`. -/
def MergeSortSafe (w : ℕ) (e : SortEnv) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe sortRoundStep SortRoundSafe w e e.L 1 s

/-- Word-RAM realization of `mergeSortPairsProg` (local work `e.L * (2 * e.n + 1)`). -/
theorem mergeSortPairsProg_realizes :
    Realizes .exact mergeSortPairsProg encSortEnv wordWords MergeSortSafe
      (fun e _ => e.L * (2 * e.n + 1)) := by
  have hw : ∀ (d : SortEnv) m a t, iterationWork sortRoundStep (fun x _ => 2 * x.1.n) d m a t =
      m * (2 * d.n + 1) := by
    intro d m
    induction m with
    | zero => intro _ _; simp [iterationWork]
    | succ m ih =>
      intro a t
      simp only [iterationWork, ih]
      ring
  unfold mergeSortPairsProg
  realize [sortRoundStep_realizes]
  · exact h.1
  · exact h.2
  · dsimp only; rw [hw]

/-! ## Correctness and Cost Proofs for Bottom-Up Merge Sort -/

/-- Every block `[q * width, min ((q + 1) * width) n)` of `xs` is sorted under `R`. -/
def RunsSorted (R : ℕ → ℕ → Prop) (width : ℕ) (xs : List ℕ) : Prop :=
  ∀ q : ℕ, ((xs.drop (q * width)).take width).Pairwise R

private theorem pairwise_append_singleton {R : ℕ → ℕ → Prop} {xs : List ℕ} {x : ℕ}
    (hxs : xs.Pairwise R) (hle : ∀ y ∈ xs, R y x) : (xs ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hxs, List.pairwise_singleton R x, fun a ha b hb => by
    rw [List.mem_singleton.mp hb]; exact hle a ha⟩

private theorem pairwise_slice_rel {R : ℕ → ℕ → Prop} {xs : List ℕ}
    (h : xs.Pairwise R) {a b : ℕ} (hab : a < b) (hb : b < xs.length) :
    R xs[a] xs[b] :=
  List.pairwise_iff_getElem.mp h a b (lt_trans hab hb) hb hab

private theorem mergeStep_update_inv
    (e : MergeEnv) (s₀ s : Memory.State) (R : ℕ → ℕ → Prop)
    (hrun : 0 < e.runLen)
    (rem : ℕ) (st : MergeState) (q : ℕ) (v i' j' : ℕ)
    (hsum : st.out + (rem + 1) = e.n)
    (hfr : s.frontier = s₀.frontier)
    (hframe : ∀ a, ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) → s.mem a = s₀.mem a)
    (hlo_q : st.lo = min (q * (2 * e.runLen)) e.n)
    (hmid_eq : st.mid = min (st.lo + e.runLen) e.n)
    (hhi_eq : st.hi = min (st.mid + e.runLen) e.n)
    (hlo_i : st.lo ≤ st.i) (hi_mid : st.i ≤ st.mid)
    (hmid_j : st.mid ≤ st.j) (hj_hi : st.j ≤ st.hi)
    (hlo_out : st.lo ≤ st.out) (hout_lt_hi : st.out < st.hi)
    (hcnt : (st.i - st.lo) + (st.j - st.mid) = st.out - st.lo)
    (hperm_prev : (memSlice s.mem e.bTmp st.lo).Perm (memSlice s₀.mem e.bArr st.lo))
    (hsort_prev : ∀ q' < q,
      (((memSlice s.mem e.bTmp st.lo).drop (q' * (2 * e.runLen))).take (2 * e.runLen)).Pairwise R)
    (hperm_cur : (memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo)).Perm
      (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
       memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid)))
    (hsort_cur : (memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo)).Pairwise R)
    (hdom_cur : ∀ x ∈ memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo),
      (∀ p, st.i ≤ p → p < st.mid → R x (s₀.mem (e.bArr + p))) ∧
      (∀ p, st.j ≤ p → p < st.hi → R x (s₀.mem (e.bArr + p))))
    (hi'_ge : st.i ≤ i') (hi'_mid : i' ≤ st.mid)
    (hj'_ge : st.j ≤ j') (hj'_hi : j' ≤ st.hi)
    (hcnt' : (i' - st.lo) + (j' - st.mid) = st.out + 1 - st.lo)
    (hperm_step : (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
       memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid) ++ [v]).Perm
      (memSlice s₀.mem (e.bArr + st.lo) (i' - st.lo) ++
       memSlice s₀.mem (e.bArr + st.mid) (j' - st.mid)))
    (hv_ge : ∀ x ∈ memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo), R x v)
    (hv_le_l : ∀ p, i' ≤ p → p < st.mid → R v (s₀.mem (e.bArr + p)))
    (hv_le_r : ∀ p, j' ≤ p → p < st.hi → R v (s₀.mem (e.bArr + p))) :
    let st' := advanceMergeState e st i' j'
    let s' : Memory.State := ⟨Function.update s.mem (e.bTmp + st.out) v, s.frontier⟩
    st'.out + rem = e.n ∧
    s'.frontier = s₀.frontier ∧
    (∀ a, ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) → s'.mem a = s₀.mem a) ∧
    ∃ q', st'.lo = min (q' * (2 * e.runLen)) e.n ∧
      st'.mid = min (st'.lo + e.runLen) e.n ∧
      st'.hi = min (st'.mid + e.runLen) e.n ∧
      st'.lo ≤ st'.i ∧ st'.i ≤ st'.mid ∧
      st'.mid ≤ st'.j ∧ st'.j ≤ st'.hi ∧
      st'.lo ≤ st'.out ∧ st'.out ≤ st'.hi ∧
      (st'.out < e.n → st'.out < st'.hi) ∧
      (st'.out = st'.hi → st'.lo = st'.hi) ∧
      (st'.i - st'.lo) + (st'.j - st'.mid) = st'.out - st'.lo ∧
      (memSlice s'.mem e.bTmp st'.lo).Perm (memSlice s₀.mem e.bArr st'.lo) ∧
      (∀ q'' < q',
        (((memSlice s'.mem e.bTmp st'.lo).drop (q'' * (2 * e.runLen))).take
          (2 * e.runLen)).Pairwise R) ∧
      (memSlice s'.mem (e.bTmp + st'.lo) (st'.out - st'.lo)).Perm
        (memSlice s₀.mem (e.bArr + st'.lo) (st'.i - st'.lo) ++
         memSlice s₀.mem (e.bArr + st'.mid) (st'.j - st'.mid)) ∧
      (memSlice s'.mem (e.bTmp + st'.lo) (st'.out - st'.lo)).Pairwise R ∧
      (∀ x ∈ memSlice s'.mem (e.bTmp + st'.lo) (st'.out - st'.lo),
        (∀ p, st'.i ≤ p → p < st'.mid → R x (s₀.mem (e.bArr + p))) ∧
        (∀ p, st'.j ≤ p → p < st'.hi → R x (s₀.mem (e.bArr + p)))) := by
  dsimp only
  set s' : Memory.State := ⟨Function.update s.mem (e.bTmp + st.out) v, s.frontier⟩
  have hframe' : ∀ a, ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) → s'.mem a = s₀.mem a := by
    intro a ha
    have hne : a ≠ e.bTmp + st.out := by omega
    exact (Function.update_of_ne hne v s.mem).trans (hframe a ha)
  have hprev_eq : memSlice s'.mem e.bTmp st.lo = memSlice s.mem e.bTmp st.lo :=
    memSlice_congr fun k hk => Function.update_of_ne (by omega) v s.mem
  have hcur_eq : memSlice s'.mem (e.bTmp + st.lo) (st.out + 1 - st.lo) =
      memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo) ++ [v] := by
    rw [show st.out + 1 - st.lo = (st.out - st.lo) + 1 by omega, memSlice_succ]
    congr 1
    · exact memSlice_congr fun k hk => Function.update_of_ne (by omega) v s.mem
    · simp only [s', show e.bTmp + st.lo + (st.out - st.lo) = e.bTmp + st.out by omega,
        Function.update_self]
  have hcur_perm' : (memSlice s'.mem (e.bTmp + st.lo) (st.out + 1 - st.lo)).Perm
      (memSlice s₀.mem (e.bArr + st.lo) (i' - st.lo) ++
       memSlice s₀.mem (e.bArr + st.mid) (j' - st.mid)) := by
    rw [hcur_eq]
    exact (hperm_cur.append_right [v]).trans hperm_step
  have hcur_sort' : (memSlice s'.mem (e.bTmp + st.lo) (st.out + 1 - st.lo)).Pairwise R := by
    rw [hcur_eq]
    exact pairwise_append_singleton hsort_cur hv_ge
  have hcur_dom' : ∀ x ∈ memSlice s'.mem (e.bTmp + st.lo) (st.out + 1 - st.lo),
      (∀ p, i' ≤ p → p < st.mid → R x (s₀.mem (e.bArr + p))) ∧
      (∀ p, j' ≤ p → p < st.hi → R x (s₀.mem (e.bArr + p))) := by
    intro x hx
    rw [hcur_eq, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hd := hdom_cur x hx
      refine ⟨fun p hp1 hp2 => hd.1 p (by omega) hp2, fun p hp1 hp2 => hd.2 p (by omega) hp2⟩
    · exact ⟨hv_le_l, hv_le_r⟩
  unfold advanceMergeState
  by_cases hfin : st.out + 1 = st.hi
  · rw [ite_eq_left hfin]
    have hhi_le : st.hi ≤ e.n := by omega
    have hi'_eq : i' = st.mid := by omega
    have hj'_eq : j' = st.hi := by omega
    have hlo_exact : st.lo = q * (2 * e.runLen) := by omega
    have hhi_min : st.hi = min ((q + 1) * (2 * e.runLen)) e.n := by
      have : (q + 1) * (2 * e.runLen) = q * (2 * e.runLen) + e.runLen + e.runLen := by ring
      omega
    have hblock_perm : (memSlice s'.mem (e.bTmp + st.lo) (st.hi - st.lo)).Perm
        (memSlice s₀.mem (e.bArr + st.lo) (st.hi - st.lo)) := by
      have h1 : memSlice s₀.mem (e.bArr + st.lo) (st.hi - st.lo) =
          memSlice s₀.mem (e.bArr + st.lo) (i' - st.lo) ++
          memSlice s₀.mem (e.bArr + st.mid) (j' - st.mid) := by
        rw [hi'_eq, hj'_eq, show st.hi - st.lo = (st.mid - st.lo) + (st.hi - st.mid) by omega,
          memSlice_add, show e.bArr + st.lo + (st.mid - st.lo) = e.bArr + st.mid by omega]
      rw [h1, ← hfin]
      exact hcur_perm'
    have hfull_perm : (memSlice s'.mem e.bTmp st.hi).Perm (memSlice s₀.mem e.bArr st.hi) := by
      rw [show st.hi = st.lo + (st.hi - st.lo) by omega, memSlice_add, memSlice_add, hprev_eq]
      exact hperm_prev.append hblock_perm
    have hfull_sort : ∀ q'' < q + 1,
        (((memSlice s'.mem e.bTmp st.hi).drop (q'' * (2 * e.runLen))).take
          (2 * e.runLen)).Pairwise R := by
      intro q'' hq''
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq'' with hlt | rfl
      · have hle_lo : q'' * (2 * e.runLen) + 2 * e.runLen ≤ st.lo := by
          have : (q'' + 1) * (2 * e.runLen) ≤ q * (2 * e.runLen) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hdrop_eq : ((memSlice s'.mem e.bTmp st.hi).drop (q'' * (2 * e.runLen))).take
            (2 * e.runLen) =
            ((memSlice s.mem e.bTmp st.lo).drop (q'' * (2 * e.runLen))).take (2 * e.runLen) := by
          have h1 := drop_take_memSlice s'.mem e.bTmp st.hi (q'' * (2 * e.runLen))
            (q'' * (2 * e.runLen) + 2 * e.runLen) (by omega)
          have h2 := drop_take_memSlice s.mem e.bTmp st.lo (q'' * (2 * e.runLen))
            (q'' * (2 * e.runLen) + 2 * e.runLen) hle_lo
          simp only [Nat.add_sub_cancel_left] at h1 h2
          rw [h1, h2]
          exact memSlice_congr fun k hk => Function.update_of_ne (by omega) v s.mem
        rw [hdrop_eq]
        exact hsort_prev q'' hlt
      · have hspan : st.hi - st.lo ≤ 2 * e.runLen := by omega
        have hdrop_eq : ((memSlice s'.mem e.bTmp st.hi).drop (q'' * (2 * e.runLen))).take
            (2 * e.runLen) = memSlice s'.mem (e.bTmp + st.lo) (st.hi - st.lo) := by
          rw [← hlo_exact]
          have h1 := drop_take_memSlice s'.mem e.bTmp st.hi st.lo st.hi le_rfl
          have hlen : ((memSlice s'.mem e.bTmp st.hi).drop st.lo).length = st.hi - st.lo := by
            simp
          rw [← h1, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [hdrop_eq]
        simpa only [hfin] using hcur_sort'
    split_ifs <;> (dsimp only; exact ⟨by omega, hfr, hframe', q + 1, hhi_min, by omega,
      by omega, le_rfl, by omega, le_rfl,
      by omega, by omega, by omega, fun hlt => by omega,
      fun heq => by omega,
      by omega, hfull_perm, hfull_sort, by simp [hfin, memSlice],
      by simp [hfin, memSlice], fun x hx => by simp [hfin, memSlice] at hx⟩)
  · rw [ite_eq_right hfin]
    dsimp only
    refine ⟨by omega, hfr, hframe', q, hlo_q, hmid_eq, hhi_eq, by omega, hi'_mid,
      by omega, hj'_hi,
      by omega, by omega, fun _ => by omega, fun heq => by omega, hcnt', by rwa [hprev_eq],
      by rw [hprev_eq]; exact hsort_prev, hcur_perm', hcur_sort', hcur_dom'⟩

private theorem mergePass_core_spec {w : ℕ} (e : MergeEnv) (s₀ : Memory.State)
    (hArr : e.bArr + e.n ≤ s₀.frontier) (hTmp : e.bTmp + e.n ≤ s₀.frontier)
    (hK1 : e.bK1 + e.n ≤ s₀.frontier) (hK2 : e.bK2 + e.n ≤ s₀.frontier)
    (hDisjAT : e.bArr + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bArr)
    (hDisjK1T : e.bK1 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK1)
    (hDisjK2T : e.bK2 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK2)
    (hrun : 0 < e.runLen)
    (hfit_fr : Fits w s₀.frontier) (hfit_run : Fits w (e.n + e.runLen))
    (hbound : ∀ k < e.n, s₀.mem (e.bArr + k) < e.n)
    (hruns : RunsSorted (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a)))
      e.runLen (memSlice s₀.mem e.bArr e.n)) :
    let mid0 := if e.runLen ≤ e.n then e.runLen else e.n
    let hi0 := if mid0 + e.runLen ≤ e.n then mid0 + e.runLen else e.n
    let p := iterate mergeStepProg e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩
    let s1 := (Memory.spec 0).clientState s₀ p
    iterationSafe mergeStepProg MergeStepSafe w e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 7 * e.n ∧
      s1.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) → s1.mem a = s₀.mem a) ∧
      (memSlice s1.mem e.bTmp e.n).Perm (memSlice s₀.mem e.bArr e.n) ∧
      RunsSorted (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a)))
        (2 * e.runLen) (memSlice s1.mem e.bTmp e.n) := by
  set k1 : ℕ → ℕ := fun a => s₀.mem (e.bK1 + a)
  set k2 : ℕ → ℕ := fun a => s₀.mem (e.bK2 + a)
  set R : ℕ → ℕ → Prop := KeyLe k1 k2
  set mid0 := if e.runLen ≤ e.n then e.runLen else e.n
  set hi0 := if mid0 + e.runLen ≤ e.n then mid0 + e.runLen else e.n
  let Inv : ℕ → MergeState → Memory.State → Prop := fun rem st s =>
    st.out + rem = e.n ∧
    s.frontier = s₀.frontier ∧
    (∀ a, ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) → s.mem a = s₀.mem a) ∧
    ∃ q : ℕ, st.lo = min (q * (2 * e.runLen)) e.n ∧
      st.mid = min (st.lo + e.runLen) e.n ∧
      st.hi = min (st.mid + e.runLen) e.n ∧
      st.lo ≤ st.i ∧ st.i ≤ st.mid ∧
      st.mid ≤ st.j ∧ st.j ≤ st.hi ∧
      st.lo ≤ st.out ∧ st.out ≤ st.hi ∧
      (st.out < e.n → st.out < st.hi) ∧
      (st.out = st.hi → st.lo = st.hi) ∧
      (st.i - st.lo) + (st.j - st.mid) = st.out - st.lo ∧
      (memSlice s.mem e.bTmp st.lo).Perm (memSlice s₀.mem e.bArr st.lo) ∧
      (∀ q' < q,
        (((memSlice s.mem e.bTmp st.lo).drop (q' * (2 * e.runLen))).take
          (2 * e.runLen)).Pairwise R) ∧
      (memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo)).Perm
        (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
         memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid)) ∧
      (memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo)).Pairwise R ∧
      (∀ x ∈ memSlice s.mem (e.bTmp + st.lo) (st.out - st.lo),
        (∀ p, st.i ≤ p → p < st.mid → R x (s₀.mem (e.bArr + p))) ∧
        (∀ p, st.j ≤ p → p < st.hi → R x (s₀.mem (e.bArr + p))))
  have hstep : ∀ rem st s, Inv (rem + 1) st s →
      MergeStepSafe w (e, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mergeStepProg (e, st))) ∧
      memoryCost (mergeStepProg (e, st)) s ≤ 7 ∧
      Inv rem ((Memory.spec 0).clientResult s (mergeStepProg (e, st)))
              ((Memory.spec 0).clientState s (mergeStepProg (e, st))) := by
    intro rem st s hI
    obtain ⟨hsum, hfr, hframe, q, hlo_q, hmid_eq, hhi_eq, hlo_i, hi_mid, hmid_j, hj_hi,
      hlo_out, hout_hi, hout_lt_hi, _, hcnt, hperm_prev, hsort_prev, hperm_cur, hsort_cur,
      hdom_cur⟩ := hI
    have hout_lt : st.out < e.n := by omega
    have hout_lt_hi' : st.out < st.hi := hout_lt_hi hout_lt
    have hhi_le : st.hi ≤ e.n := by omega
    have hmid_le : st.mid ≤ e.n := by omega
    have hlo_exact : st.lo = q * (2 * e.runLen) := by omega
    have hmem_arr : ∀ k < e.n, s.mem (e.bArr + k) = s₀.mem (e.bArr + k) := fun k hk =>
      hframe _ (by omega)
    have hmem_k1 : ∀ a < e.n, s.mem (e.bK1 + a) = k1 a := fun a ha => hframe _ (by omega)
    have hmem_k2 : ∀ a < e.n, s.mem (e.bK2 + a) = k2 a := fun a ha => hframe _ (by omega)
    have hleft_sorted : ∀ a b, st.lo ≤ a → a < b → b < st.mid →
        R (s₀.mem (e.bArr + a)) (s₀.mem (e.bArr + b)) := by
      intro a b ha hab hb
      have hpw := hruns (2 * q)
      have hmul : 2 * q * e.runLen = st.lo := by rw [hlo_exact]; ring
      rw [hmul] at hpw
      have hsub_len : st.mid - st.lo ≤ e.runLen := by omega
      have h1 := drop_take_memSlice s₀.mem e.bArr e.n st.lo st.mid hmid_le
      have htake : ((memSlice s₀.mem e.bArr e.n).drop st.lo).take e.runLen =
          memSlice s₀.mem (e.bArr + st.lo) (st.mid - st.lo) := by
        by_cases hfull : st.lo + e.runLen ≤ e.n
        · have hme : st.mid - st.lo = e.runLen := by omega
          rw [← hme, h1]
        · have hlen : ((memSlice s₀.mem e.bArr e.n).drop st.lo).length = st.mid - st.lo := by
            simp; omega
          rw [← h1, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake] at hpw
      have hr := pairwise_slice_rel hpw (a := a - st.lo) (b := b - st.lo)
        (by omega) (by simp; omega)
      simp only [getElem_memSlice, show e.bArr + st.lo + (a - st.lo) = e.bArr + a by omega,
        show e.bArr + st.lo + (b - st.lo) = e.bArr + b by omega] at hr
      exact hr
    have hright_sorted : ∀ a b, st.mid ≤ a → a < b → b < st.hi →
        R (s₀.mem (e.bArr + a)) (s₀.mem (e.bArr + b)) := by
      intro a b ha hab hb
      have hpw := hruns (2 * q + 1)
      have hmul : (2 * q + 1) * e.runLen = st.mid := by
        have h1 : st.lo + e.runLen ≤ e.n := by omega
        rw [hmid_eq, Nat.min_eq_left h1, hlo_exact]; ring
      rw [hmul] at hpw
      have h1 := drop_take_memSlice s₀.mem e.bArr e.n st.mid st.hi hhi_le
      have htake : ((memSlice s₀.mem e.bArr e.n).drop st.mid).take e.runLen =
          memSlice s₀.mem (e.bArr + st.mid) (st.hi - st.mid) := by
        by_cases hfull : st.mid + e.runLen ≤ e.n
        · have hme : st.hi - st.mid = e.runLen := by omega
          rw [← hme, h1]
        · have hlen : ((memSlice s₀.mem e.bArr e.n).drop st.mid).length = st.hi - st.mid := by
            simp; omega
          rw [← h1, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [htake] at hpw
      have hr := pairwise_slice_rel hpw (a := a - st.mid) (b := b - st.mid) (by omega)
        (by simp; omega)
      simp only [getElem_memSlice, show e.bArr + st.mid + (a - st.mid) = e.bArr + a by omega,
        show e.bArr + st.mid + (b - st.mid) = e.bArr + b by omega] at hr
      exact hr
    have hsafe : MergeStepSafe w (e, st) s := by
      dsimp only [MergeStepSafe]
      refine ⟨hout_lt, hhi_le, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hfit_run.of_le (by omega), hfit_run, fun hi hj => ?_⟩
      have ha_lt : s₀.mem (e.bArr + st.i) < e.n := hbound _ (by omega)
      have hb_lt : s₀.mem (e.bArr + st.j) < e.n := hbound _ (by omega)
      rw [hmem_arr _ (by omega), hmem_arr _ (by omega)]
      exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    have hperm_take_left : ∀ (a : ℕ), a = s₀.mem (e.bArr + st.i) → st.i < st.mid →
        (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
         memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid) ++ [a]).Perm
        (memSlice s₀.mem (e.bArr + st.lo) (st.i + 1 - st.lo) ++
         memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid)) := by
      intro a ha _
      rw [show st.i + 1 - st.lo = (st.i - st.lo) + 1 by omega, memSlice_succ,
        show e.bArr + st.lo + (st.i - st.lo) = e.bArr + st.i by omega, ← ha]
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have hperm_take_right : ∀ (b : ℕ), b = s₀.mem (e.bArr + st.j) → st.j < st.hi →
        (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
         memSlice s₀.mem (e.bArr + st.mid) (st.j - st.mid) ++ [b]).Perm
        (memSlice s₀.mem (e.bArr + st.lo) (st.i - st.lo) ++
         memSlice s₀.mem (e.bArr + st.mid) (st.j + 1 - st.mid)) := by
      intro b hb _
      rw [show st.j + 1 - st.mid = (st.j - st.mid) + 1 by omega, memSlice_succ,
        show e.bArr + st.mid + (st.j - st.mid) = e.bArr + st.j by omega, ← hb, List.append_assoc]
    refine ⟨hsafe, ?_, ?_, ?_⟩
    · -- ValidHistory
      unfold mergeStepProg; dsimp only
      refine validHistory_ite (fun hi => validHistory_ite (fun hj => ?_) (fun _ => ?_))
        (fun hni => ?_)
      · have ha_lt : s₀.mem (e.bArr + st.i) < e.n := hbound _ (by omega)
        have hb_lt : s₀.mem (e.bArr + st.j) < e.n := hbound _ (by omega)
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hmem_arr _ (by omega), hmem_arr _ (by omega)]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
            (validHistory_ite
              (fun _ => validHistory_write_bind (by omega) (hfit_fr.of_le (by omega))
                (advanceMergeProg_valid w e st _ _ _))
              (fun _ => validHistory_write_bind (by omega) (hfit_fr.of_le (by omega))
                (advanceMergeProg_valid w e st _ _ _))))))
      · have ha_lt : s₀.mem (e.bArr + st.i) < e.n := hbound _ (by omega)
        refine validHistory_read_bind (by omega) ?_
        rw [hmem_arr _ (by omega)]
        exact validHistory_write_bind (by omega) (hfit_fr.of_le (by omega))
          (advanceMergeProg_valid w e st _ _ _)
      · have hj : st.j < st.hi := by omega
        have hb_lt : s₀.mem (e.bArr + st.j) < e.n := hbound _ (by omega)
        refine validHistory_read_bind (by omega) ?_
        rw [hmem_arr _ (by omega)]
        exact validHistory_write_bind (by omega) (hfit_fr.of_le (by omega))
          (advanceMergeProg_valid w e st _ _ _)
    · -- memoryCost ≤ 7
      unfold mergeStepProg; dsimp only
      refine memoryCost_ite_le
        (memoryCost_ite_le
          (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le
              (memoryCost_write_bind_le (k := 0) fun _ _ => (advanceMergeProg_cost _ _ _ _ _).le)
              (memoryCost_write_bind_le (k := 0) fun _ _ => (advanceMergeProg_cost _ _ _ _ _).le))
          (by
            have hmc2 : memoryCost (Memory.read (e.bArr + st.i) >>= fun a =>
                Memory.write (e.bTmp + st.out) a >>= fun _ =>
                advanceMergeProg e st (st.i + 1) st.j) s ≤ 2 :=
              memoryCost_read_bind_le (k := 1) fun _ _ =>
                memoryCost_write_bind_le (k := 0) fun _ _ => (advanceMergeProg_cost _ _ _ _ _).le
            exact hmc2.trans (by decide)))
        (by
          have hmc2 : memoryCost (Memory.read (e.bArr + st.j) >>= fun b =>
              Memory.write (e.bTmp + st.out) b >>= fun _ =>
              advanceMergeProg e st st.i (st.j + 1)) s ≤ 2 :=
            memoryCost_read_bind_le (k := 1) fun _ _ =>
              memoryCost_write_bind_le (k := 0) fun _ _ => (advanceMergeProg_cost _ _ _ _ _).le
          exact hmc2.trans (by decide))
    · -- Inv rem ...
      dsimp only [Inv]
      by_cases hi : st.i < st.mid
      · by_cases hj : st.j < st.hi
        · have ha_eq : s.mem (e.bArr + st.i) = s₀.mem (e.bArr + st.i) := hmem_arr _ (by omega)
          have hb_eq : s.mem (e.bArr + st.j) = s₀.mem (e.bArr + st.j) := hmem_arr _ (by omega)
          have ha_lt : s₀.mem (e.bArr + st.i) < e.n := hbound _ (by omega)
          have hb_lt : s₀.mem (e.bArr + st.j) < e.n := hbound _ (by omega)
          have hk1a : s.mem (e.bK1 + s₀.mem (e.bArr + st.i)) = k1 (s₀.mem (e.bArr + st.i)) :=
            hmem_k1 _ ha_lt
          have hk2a : s.mem (e.bK2 + s₀.mem (e.bArr + st.i)) = k2 (s₀.mem (e.bArr + st.i)) :=
            hmem_k2 _ ha_lt
          have hk1b : s.mem (e.bK1 + s₀.mem (e.bArr + st.j)) = k1 (s₀.mem (e.bArr + st.j)) :=
            hmem_k1 _ hb_lt
          have hk2b : s.mem (e.bK2 + s₀.mem (e.bArr + st.j)) = k2 (s₀.mem (e.bArr + st.j)) :=
            hmem_k2 _ hb_lt
          by_cases hcmp : k1 (s₀.mem (e.bArr + st.i)) < k1 (s₀.mem (e.bArr + st.j)) ∨
              (k1 (s₀.mem (e.bArr + st.i)) = k1 (s₀.mem (e.bArr + st.j)) ∧
               k2 (s₀.mem (e.bArr + st.i)) ≤ k2 (s₀.mem (e.bArr + st.j)))
          · have hres_eq : (Memory.spec 0).clientResult s (mergeStepProg (e, st)) =
                advanceMergeState e st (st.i + 1) st.j := by
              change (Memory.spec 0).clientResult s (if st.i < st.mid then _ else _) = _
              rw [ite_eq_left hi, ite_eq_left hj]
              simp only [clientResult_bind_read, ha_eq, hb_eq, hk1a, hk2a, hk1b, hk2b,
                ite_eq_left hcmp, clientResult_bind_write, advanceMergeProg_result]
            have hst_eq : (Memory.spec 0).clientState s (mergeStepProg (e, st)) =
                ⟨Function.update s.mem (e.bTmp + st.out) (s₀.mem (e.bArr + st.i)),
                  s.frontier⟩ := by
              change (Memory.spec 0).clientState s (if st.i < st.mid then _ else _) = _
              rw [ite_eq_left hi, ite_eq_left hj]
              change (Memory.spec 0).clientState s
                (if s.mem (e.bK1 + s.mem (e.bArr + st.i)) <
                      s.mem (e.bK1 + s.mem (e.bArr + st.j)) ∨
                    (s.mem (e.bK1 + s.mem (e.bArr + st.i)) =
                      s.mem (e.bK1 + s.mem (e.bArr + st.j)) ∧
                     s.mem (e.bK2 + s.mem (e.bArr + st.i)) ≤
                      s.mem (e.bK2 + s.mem (e.bArr + st.j)))
                 then Memory.write (e.bTmp + st.out) (s.mem (e.bArr + st.i)) >>= fun _ =>
                   advanceMergeProg e st (st.i + 1) st.j
                 else Memory.write (e.bTmp + st.out) (s.mem (e.bArr + st.j)) >>= fun _ =>
                   advanceMergeProg e st st.i (st.j + 1)) = _
              rw [ha_eq, hb_eq, hk1a, hk2a, hk1b, hk2b, ite_eq_left hcmp]
              exact advanceMergeProg_state e st (st.i + 1) st.j _
            rw [hres_eq, hst_eq]
            have hRab : R (s₀.mem (e.bArr + st.i)) (s₀.mem (e.bArr + st.j)) := hcmp
            exact mergeStep_update_inv e s₀ s R hrun rem st q (s₀.mem (e.bArr + st.i))
              (st.i + 1) st.j hsum hfr hframe hlo_q hmid_eq hhi_eq hlo_i hi_mid hmid_j hj_hi
              hlo_out hout_lt_hi' hcnt hperm_prev hsort_prev hperm_cur hsort_cur hdom_cur
              (by omega) (by omega) le_rfl hj_hi (by omega) (hperm_take_left _ rfl hi)
              (fun x hx => (hdom_cur x hx).1 st.i le_rfl hi)
              (fun p hp1 hp2 => hleft_sorted st.i p hlo_i (by omega) hp2)
              (fun p hp1 hp2 => by
                rcases eq_or_lt_of_le hp1 with rfl | hlt
                · exact hRab
                · exact keyLe_trans k1 k2 hRab (hright_sorted st.j p hmid_j hlt hp2))
          · have hres_eq : (Memory.spec 0).clientResult s (mergeStepProg (e, st)) =
                advanceMergeState e st st.i (st.j + 1) := by
              change (Memory.spec 0).clientResult s (if st.i < st.mid then _ else _) = _
              rw [ite_eq_left hi, ite_eq_left hj]
              simp only [clientResult_bind_read, ha_eq, hb_eq, hk1a, hk2a, hk1b, hk2b,
                ite_eq_right hcmp, clientResult_bind_write, advanceMergeProg_result]
            have hst_eq : (Memory.spec 0).clientState s (mergeStepProg (e, st)) =
                ⟨Function.update s.mem (e.bTmp + st.out) (s₀.mem (e.bArr + st.j)),
                  s.frontier⟩ := by
              change (Memory.spec 0).clientState s (if st.i < st.mid then _ else _) = _
              rw [ite_eq_left hi, ite_eq_left hj]
              change (Memory.spec 0).clientState s
                (if s.mem (e.bK1 + s.mem (e.bArr + st.i)) <
                      s.mem (e.bK1 + s.mem (e.bArr + st.j)) ∨
                    (s.mem (e.bK1 + s.mem (e.bArr + st.i)) =
                      s.mem (e.bK1 + s.mem (e.bArr + st.j)) ∧
                     s.mem (e.bK2 + s.mem (e.bArr + st.i)) ≤
                      s.mem (e.bK2 + s.mem (e.bArr + st.j)))
                 then Memory.write (e.bTmp + st.out) (s.mem (e.bArr + st.i)) >>= fun _ =>
                   advanceMergeProg e st (st.i + 1) st.j
                 else Memory.write (e.bTmp + st.out) (s.mem (e.bArr + st.j)) >>= fun _ =>
                   advanceMergeProg e st st.i (st.j + 1)) = _
              rw [ha_eq, hb_eq, hk1a, hk2a, hk1b, hk2b, ite_eq_right hcmp]
              exact advanceMergeProg_state e st st.i (st.j + 1) _
            rw [hres_eq, hst_eq]
            have hRba : R (s₀.mem (e.bArr + st.j)) (s₀.mem (e.bArr + st.i)) :=
              (keyLe_total k1 k2 _ _).resolve_left hcmp
            exact mergeStep_update_inv e s₀ s R hrun rem st q (s₀.mem (e.bArr + st.j))
              st.i (st.j + 1) hsum hfr hframe hlo_q hmid_eq hhi_eq hlo_i hi_mid hmid_j hj_hi
              hlo_out hout_lt_hi' hcnt hperm_prev hsort_prev hperm_cur hsort_cur hdom_cur
              le_rfl hi_mid (by omega) (by omega) (by omega) (hperm_take_right _ rfl hj)
              (fun x hx => (hdom_cur x hx).2 st.j le_rfl hj)
              (fun p hp1 hp2 => by
                rcases eq_or_lt_of_le hp1 with rfl | hlt
                · exact hRba
                · exact keyLe_trans k1 k2 hRba (hleft_sorted st.i p hlo_i hlt hp2))
              (fun p hp1 hp2 => hright_sorted st.j p hmid_j (by omega) hp2)
        · have ha_eq : s.mem (e.bArr + st.i) = s₀.mem (e.bArr + st.i) := hmem_arr _ (by omega)
          have hres_eq : (Memory.spec 0).clientResult s (mergeStepProg (e, st)) =
              advanceMergeState e st (st.i + 1) st.j := by
            change (Memory.spec 0).clientResult s (if st.i < st.mid then _ else _) = _
            rw [ite_eq_left hi, ite_eq_right hj]
            exact advanceMergeProg_result e st (st.i + 1) st.j _
          have hst_eq : (Memory.spec 0).clientState s (mergeStepProg (e, st)) =
              ⟨Function.update s.mem (e.bTmp + st.out) (s₀.mem (e.bArr + st.i)),
                s.frontier⟩ := by
            change (Memory.spec 0).clientState s (if st.i < st.mid then _ else _) = _
            rw [ite_eq_left hi, ite_eq_right hj]
            rw [← ha_eq]
            exact advanceMergeProg_state e st (st.i + 1) st.j _
          rw [hres_eq, hst_eq]
          exact mergeStep_update_inv e s₀ s R hrun rem st q (s₀.mem (e.bArr + st.i))
            (st.i + 1) st.j hsum hfr hframe hlo_q hmid_eq hhi_eq hlo_i hi_mid hmid_j hj_hi
            hlo_out hout_lt_hi' hcnt hperm_prev hsort_prev hperm_cur hsort_cur hdom_cur
            (by omega) (by omega) le_rfl hj_hi (by omega) (hperm_take_left _ rfl hi)
            (fun x hx => (hdom_cur x hx).1 st.i le_rfl hi)
            (fun p hp1 hp2 => hleft_sorted st.i p hlo_i (by omega) hp2)
            (fun p hp1 hp2 => by omega)
      · have hj : st.j < st.hi := by omega
        have hb_eq : s.mem (e.bArr + st.j) = s₀.mem (e.bArr + st.j) := hmem_arr _ (by omega)
        have hres_eq : (Memory.spec 0).clientResult s (mergeStepProg (e, st)) =
            advanceMergeState e st st.i (st.j + 1) := by
          change (Memory.spec 0).clientResult s (if st.i < st.mid then _ else _) = _
          rw [ite_eq_right hi]
          exact advanceMergeProg_result e st st.i (st.j + 1) _
        have hst_eq : (Memory.spec 0).clientState s (mergeStepProg (e, st)) =
            ⟨Function.update s.mem (e.bTmp + st.out) (s₀.mem (e.bArr + st.j)),
              s.frontier⟩ := by
          change (Memory.spec 0).clientState s (if st.i < st.mid then _ else _) = _
          rw [ite_eq_right hi]
          rw [← hb_eq]
          exact advanceMergeProg_state e st st.i (st.j + 1) _
        rw [hres_eq, hst_eq]
        exact mergeStep_update_inv e s₀ s R hrun rem st q (s₀.mem (e.bArr + st.j))
          st.i (st.j + 1) hsum hfr hframe hlo_q hmid_eq hhi_eq hlo_i hi_mid hmid_j hj_hi
          hlo_out hout_lt_hi' hcnt hperm_prev hsort_prev hperm_cur hsort_cur hdom_cur
          le_rfl hi_mid (by omega) (by omega) (by omega) (hperm_take_right _ rfl hj)
          (fun x hx => (hdom_cur x hx).2 st.j le_rfl hj)
          (fun p hp1 hp2 => by omega)
          (fun p hp1 hp2 => hright_sorted st.j p hmid_j (by omega) hp2)
  have hinit : Inv e.n ⟨0, mid0, hi0, 0, mid0, 0⟩ s₀ := by
    refine ⟨Nat.zero_add _, rfl, fun _ _ => rfl, 0, by simp,
      by simp only [mid0, Nat.zero_add]; split_ifs <;> omega,
      by simp only [hi0]; split_ifs <;> omega, le_rfl,
      by simp only [mid0]; split_ifs <;> omega,
      le_rfl, by simp only [hi0, mid0]; split_ifs <;> omega, le_rfl,
      by simp only [hi0, mid0]; split_ifs <;> omega,
      fun hlt => by simp only [hi0, mid0]; split_ifs <;> omega,
      fun heq => by omega,
      by simp, by simp [memSlice], fun _ h => by omega, by simp [memSlice],
      by simp [memSlice], fun _ h => by simp [memSlice] at h⟩
  have hsafe := iterationSafe_of_stepInv mergeStepProg MergeStepSafe w e Inv
    (fun rem st s hI => let h := hstep rem st s hI; ⟨h.1, h.2.2.2⟩) hinit
  have hvh : ∀ m st s, Inv m st s →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate mergeStepProg e m st)) := by
    intro m
    induction m with
    | zero => intro _ _ _; exact validHistory_pure w _ _
    | succ m ih =>
      intro st s hI
      obtain ⟨_, hv1, _, hI'⟩ := hstep m st s hI
      exact validHistory_bind_step hv1 (ih _ _ hI')
  have hmc : ∀ m st s, Inv m st s →
      memoryCost (iterate mergeStepProg e m st) s ≤ 7 * m := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [iterate]
    | succ m ih =>
      intro st s hI
      obtain ⟨_, _, hmc1, hI'⟩ := hstep m st s hI
      change memoryCost (mergeStepProg (e, st) >>= iterate mergeStepProg e m) s ≤ 7 * (m + 1)
      rw [memoryCost_bind']
      have h2 := ih _ _ hI'
      omega
  have hfin := iterate_invariant_of mergeStepProg e Inv
    (fun rem st s hI => (hstep rem st s hI).2.2.2) hinit
  obtain ⟨hout_end, hfr_end, hframe_end, q, hlo_q, _, hhi_eq, _, _, _, _, hlo_out, hout_hi, _,
    hout_eq_hi, _, hperm_prev, hsort_prev, _, _, _⟩ := hfin
  have hlo_eq_n : ((Memory.spec 0).clientResult s₀
      (iterate mergeStepProg e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩)).lo = e.n := by
    have hhi_le : ((Memory.spec 0).clientResult s₀
        (iterate mergeStepProg e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩)).hi ≤ e.n := by omega
    have heq := hout_eq_hi (by omega)
    omega
  rw [hlo_eq_n] at hperm_prev hsort_prev
  refine ⟨hsafe, hvh e.n _ s₀ hinit, hmc e.n _ s₀ hinit, hfr_end, hframe_end, hperm_prev,
    fun q' => ?_⟩
  by_cases hlt : q' < q
  · exact hsort_prev q' hlt
  · have hge : e.n ≤ q' * (2 * e.runLen) := by
      have : q * (2 * e.runLen) ≤ q' * (2 * e.runLen) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [List.drop_eq_nil_of_le (by simp [hge]), List.take_nil]
    exact List.Pairwise.nil

private theorem copyArray_spec {w : ℕ} (src dst n : ℕ) (s₀ : Memory.State)
    (hsrc : src + n ≤ s₀.frontier) (hdst : dst + n ≤ s₀.frontier)
    (hdisj : src + n ≤ dst ∨ dst + n ≤ src)
    (hfit_fr : Fits w s₀.frontier) (hfit_vals : ∀ k < n, Fits w (s₀.mem (src + k))) :
    let p := iterate copyArrayStep (src, dst) n 0
    let s1 := (Memory.spec 0).clientState s₀ p
    iterationSafe copyArrayStep CopyStepSafe w (src, dst) n 0 s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * n ∧
      s1.frontier = s₀.frontier ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + n) → s1.mem a = s₀.mem a) ∧
      memSlice s1.mem dst n = memSlice s₀.mem src n := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem idx s =>
    idx + rem = n ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(dst ≤ a ∧ a < dst + n) → s.mem a = s₀.mem a) ∧
    (∀ k < idx, s.mem (dst + k) = s₀.mem (src + k))
  have hstep : ∀ rem idx s, Inv (rem + 1) idx s →
      CopyStepSafe w ((src, dst), idx) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (copyArrayStep ((src, dst), idx))) ∧
      memoryCost (copyArrayStep ((src, dst), idx)) s ≤ 2 ∧
      Inv rem ((Memory.spec 0).clientResult s (copyArrayStep ((src, dst), idx)))
              ((Memory.spec 0).clientState s (copyArrayStep ((src, dst), idx))) := by
    intro rem idx s ⟨hsum, hfr, hframe, hdone⟩
    have hidx : idx < n := by omega
    have hsrc_eq : s.mem (src + idx) = s₀.mem (src + idx) := hframe _ (by omega)
    refine ⟨⟨by dsimp only; exact hfit_fr.of_le (by omega),
        by dsimp only; exact hfit_fr.of_le (by omega),
        by dsimp only; exact hfit_fr.of_le (by omega)⟩,
      validHistory_read_bind (by dsimp only; omega)
        (validHistory_write_bind (by dsimp only; omega)
          (by dsimp only; rw [hsrc_eq]; exact hfit_vals idx hidx)
          (validHistory_pure w _ _)),
      memoryCost_read_bind_le (k := 1) (fun _ _ =>
        memoryCost_write_bind_le (k := 0) (fun _ _ => le_rfl)), ?_⟩
    have hres_eq : (Memory.spec 0).clientResult s (copyArrayStep ((src, dst), idx)) = idx + 1 := rfl
    have hst_eq : (Memory.spec 0).clientState s (copyArrayStep ((src, dst), idx)) =
        ⟨Function.update s.mem (dst + idx) (s₀.mem (src + idx)), s.frontier⟩ := by
      change (⟨Function.update s.mem (dst + idx) (s.mem (src + idx)), s.frontier⟩ :
        Memory.State) = _
      rw [hsrc_eq]
    dsimp only [Inv]
    rw [hres_eq, hst_eq]
    refine ⟨by omega, hfr, fun a ha => (Function.update_of_ne (by omega) _ _).trans (hframe a ha),
      fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (hdone k hlt)
    · exact Function.update_self _ _ _
  have hinit : Inv n 0 s₀ := ⟨Nat.zero_add _, rfl, fun _ _ => rfl, fun _ h => by omega⟩
  have hsafe := iterationSafe_of_stepInv copyArrayStep CopyStepSafe w (src, dst) Inv
    (fun rem idx s hI => let h := hstep rem idx s hI; ⟨h.1, h.2.2.2⟩) hinit
  have hvh : ∀ m idx s, Inv m idx s →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate copyArrayStep (src, dst) m idx)) := by
    intro m
    induction m with
    | zero => intro _ _ _; exact validHistory_pure w _ _
    | succ m ih =>
      intro idx s hI
      obtain ⟨_, hv1, _, hI'⟩ := hstep m idx s hI
      exact validHistory_bind_step hv1 (ih _ _ hI')
  have hmc : memoryCost (iterate copyArrayStep (src, dst) n 0) s₀ ≤ 2 * n :=
    memoryCost_iterate_le_of copyArrayStep 2 (src, dst)
      (fun _ _ => memoryCost_read_bind_le (k := 1) fun _ _ =>
        memoryCost_write_bind_le (k := 0) fun _ _ => le_rfl)
      n 0 s₀
  have hfin := iterate_invariant_of copyArrayStep (src, dst) Inv
    (fun rem idx s hI => (hstep rem idx s hI).2.2.2) hinit
  obtain ⟨hidx, hfr, hframe, hdone⟩ := hfin
  refine ⟨hsafe, hvh n 0 s₀ hinit, hmc, hfr, hframe, ?_⟩
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [getElem_memSlice]
  exact hdone k (by simp at hk; omega)

/-- Specification of a single bottom-up merge pass `mergePassProg`. -/
theorem mergePassProg_spec {w : ℕ} (e : MergeEnv) (s₀ : Memory.State)
    (hArr : e.bArr + e.n ≤ s₀.frontier) (hTmp : e.bTmp + e.n ≤ s₀.frontier)
    (hK1 : e.bK1 + e.n ≤ s₀.frontier) (hK2 : e.bK2 + e.n ≤ s₀.frontier)
    (hDisjAT : e.bArr + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bArr)
    (hDisjK1T : e.bK1 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK1)
    (hDisjK2T : e.bK2 + e.n ≤ e.bTmp ∨ e.bTmp + e.n ≤ e.bK2)
    (hrun : 0 < e.runLen)
    (hfit_fr : Fits w s₀.frontier) (hfit_run : Fits w (e.n + e.runLen))
    (hbound : ∀ k < e.n, s₀.mem (e.bArr + k) < e.n)
    (hruns : RunsSorted (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a)))
      e.runLen (memSlice s₀.mem e.bArr e.n)) :
    let s' := (Memory.spec 0).clientState s₀ (mergePassProg e)
    MergePassSafe w e s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (mergePassProg e)) ∧
      memoryCost (mergePassProg e) s₀ ≤ 9 * e.n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bArr ≤ a ∧ a < e.bArr + e.n) → ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) →
        s'.mem a = s₀.mem a) ∧
      (memSlice s'.mem e.bArr e.n).Perm (memSlice s₀.mem e.bArr e.n) ∧
      RunsSorted (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a)))
        (2 * e.runLen) (memSlice s'.mem e.bArr e.n) := by
  obtain ⟨hsafe1, hv1, hmc1, hfr1, hframe1, hperm1, hruns1⟩ :=
    mergePass_core_spec e s₀ hArr hTmp hK1 hK2 hDisjAT hDisjK1T hDisjK2T hrun hfit_fr hfit_run
      hbound hruns
  set mid0 := if e.runLen ≤ e.n then e.runLen else e.n
  set hi0 := if mid0 + e.runLen ≤ e.n then mid0 + e.runLen else e.n
  set p1 := iterate mergeStepProg e e.n ⟨0, mid0, hi0, 0, mid0, 0⟩
  set s1 := (Memory.spec 0).clientState s₀ p1
  have hfit_tmp : ∀ k < e.n, Fits w (s1.mem (e.bTmp + k)) := by
    intro k hk
    have hmem : s1.mem (e.bTmp + k) ∈ memSlice s1.mem e.bTmp e.n := by
      have hlt : k < (memSlice s1.mem e.bTmp e.n).length := by simp [hk]
      rw [← getElem_memSlice s1.mem e.bTmp e.n k hlt]; exact List.getElem_mem hlt
    have hmem0 : s1.mem (e.bTmp + k) ∈ memSlice s₀.mem e.bArr e.n := hperm1.mem_iff.mp hmem
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem0
    rw [getElem_memSlice] at hj_eq
    simp only [length_memSlice] at hj
    have := hbound j hj
    exact hfit_fr.of_le (by omega)
  obtain ⟨hsafe2, hv2, hmc2, hfr2, hframe2, hcopy⟩ :=
    copyArray_spec e.bTmp e.bArr e.n s1 (by omega) (by omega) (by omega)
      (by rwa [hfr1]) hfit_tmp
  have hp_eq : mergePassProg e =
      (p1 >>= fun _ => iterate copyArrayStep (e.bTmp, e.bArr) e.n 0) := by
    unfold mergePassProg
    by_cases h1 : e.runLen ≤ e.n
    · rw [ite_eq_left h1]
      have hmid : mid0 = e.runLen := by simp [mid0, h1]
      by_cases h2 : e.runLen + e.runLen ≤ e.n
      · have hhi : hi0 = e.runLen + e.runLen := by simp [hi0, hmid, h2]
        rw [ite_eq_left h2]; simp only [p1, hmid, hhi]
      · have hhi : hi0 = e.n := by simp [hi0, hmid, h2]
        rw [ite_eq_right h2]; simp only [p1, hmid, hhi]
    · rw [ite_eq_right h1]
      have hmid : mid0 = e.n := by simp [mid0, h1]
      have hhi : hi0 = e.n := by simp only [hi0, hmid]; split_ifs <;> omega
      simp only [p1, hmid, hhi]
  refine ⟨⟨hfit_run, hsafe1, hsafe2⟩, ?_, ?_, ?_, fun a ha1 ha2 => ?_, ?_, ?_⟩
  · rw [hp_eq]; exact validHistory_bind_step hv1 hv2
  · rw [hp_eq, memoryCost_bind']; dsimp only [s1] at hmc2; omega
  · rw [hp_eq, clientState_bind]; exact hfr2.trans hfr1
  · rw [hp_eq, clientState_bind]; exact (hframe2 a ha1).trans (hframe1 a ha2)
  · rw [hp_eq, clientState_bind, hcopy]; exact hperm1
  · rw [hp_eq, clientState_bind, hcopy]; exact hruns1

/-- **Full bottom-up iterative merge sort specification (`O(n log n)` memory ops, `0` space):**
given `e.n ≤ 2 ^ e.L`, `ValidSortEnv e s₀`, and initial indices `< e.n` in `bArr[0..n)`,
`mergeSortPairsProg e` permutes `bArr[0..n)` into non-decreasing order under `KeyLe (bK1, bK2)`
within `9 * e.n * e.L` memory operations while leaving all memory outside `bArr` and `bTmp`
unchanged. -/
theorem mergeSortPairsProg_spec {w : ℕ} (e : SortEnv) (s₀ : Memory.State)
    (hvalid : ValidSortEnv e s₀) (hnL : e.n ≤ 2 ^ e.L)
    (hfit_fr : Fits w s₀.frontier) (hfit_1 : Fits w 1) (hfit_pow : Fits w (e.n + 2 ^ e.L))
    (hbound : ∀ k < e.n, s₀.mem (e.bArr + k) < e.n) :
    let s' := (Memory.spec 0).clientState s₀ (mergeSortPairsProg e)
    MergeSortSafe w e s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (mergeSortPairsProg e)) ∧
      memoryCost (mergeSortPairsProg e) s₀ ≤ 9 * e.n * e.L ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(e.bArr ≤ a ∧ a < e.bArr + e.n) → ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) →
        s'.mem a = s₀.mem a) ∧
      (memSlice s'.mem e.bArr e.n).Perm (memSlice s₀.mem e.bArr e.n) ∧
      (memSlice s'.mem e.bArr e.n).Pairwise
        (KeyLe (fun a => s₀.mem (e.bK1 + a)) (fun a => s₀.mem (e.bK2 + a))) := by
  set k1 : ℕ → ℕ := fun a => s₀.mem (e.bK1 + a)
  set k2 : ℕ → ℕ := fun a => s₀.mem (e.bK2 + a)
  set R : ℕ → ℕ → Prop := KeyLe k1 k2
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem runLen s =>
    runLen = 2 ^ (e.L - rem) ∧ rem ≤ e.L ∧
    s.frontier = s₀.frontier ∧
    (∀ a, ¬(e.bArr ≤ a ∧ a < e.bArr + e.n) → ¬(e.bTmp ≤ a ∧ a < e.bTmp + e.n) →
      s.mem a = s₀.mem a) ∧
    (memSlice s.mem e.bArr e.n).Perm (memSlice s₀.mem e.bArr e.n) ∧
    RunsSorted R runLen (memSlice s.mem e.bArr e.n)
  have hstep : ∀ rem runLen s, Inv (rem + 1) runLen s →
      SortRoundSafe w (e, runLen) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (sortRoundStep (e, runLen))) ∧
      memoryCost (sortRoundStep (e, runLen)) s ≤ 9 * e.n ∧
      Inv rem ((Memory.spec 0).clientResult s (sortRoundStep (e, runLen)))
              ((Memory.spec 0).clientState s (sortRoundStep (e, runLen))) := by
    intro rem runLen s ⟨hrun_eq, hrem_le, hfr, hframe, hperm, hruns⟩
    have hpow_le : runLen + runLen ≤ 2 ^ e.L := by
      have h1 : 2 ^ (e.L - (rem + 1) + 1) ≤ 2 ^ e.L :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [hrun_eq, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]; exact h1
    have hfit_run : Fits w (e.n + runLen) := hfit_pow.of_le (by omega)
    have hfit_dbl : Fits w (runLen + runLen) := hfit_pow.of_le (by omega)
    have hbound_s : ∀ k < e.n, s.mem (e.bArr + k) < e.n := by
      intro k hk
      have hmem : s.mem (e.bArr + k) ∈ memSlice s.mem e.bArr e.n := by
        have hlt : k < (memSlice s.mem e.bArr e.n).length := by simp [hk]
        rw [← getElem_memSlice s.mem e.bArr e.n k hlt]; exact List.getElem_mem hlt
      have hmem0 := hperm.mem_iff.mp hmem
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem0
      rw [getElem_memSlice] at hj_eq
      simp only [length_memSlice] at hj
      rw [← hj_eq]; exact hbound j hj
    have hruns_s : RunsSorted (KeyLe (fun a => s.mem (e.bK1 + a)) (fun a => s.mem (e.bK2 + a)))
        runLen (memSlice s.mem e.bArr e.n) := by
      intro q
      have hpw := hruns q
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpw
      have ha_mem : a ∈ memSlice s.mem e.bArr e.n :=
        List.mem_of_mem_drop (List.mem_of_mem_take ha)
      have hb_mem : b ∈ memSlice s.mem e.bArr e.n :=
        List.mem_of_mem_drop (List.mem_of_mem_take hb)
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha_mem
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb_mem
      simp only [getElem_memSlice] at hab ⊢
      simp only [length_memSlice] at hia hib
      have ha_lt := hbound_s ia hia; have hb_lt := hbound_s ib hib
      have h1a : s.mem (e.bK1 + s.mem (e.bArr + ia)) = k1 (s.mem (e.bArr + ia)) :=
        hframe _ (by cases hvalid.hDisjK1A <;> omega) (by cases hvalid.hDisjK1T <;> omega)
      have h2a : s.mem (e.bK2 + s.mem (e.bArr + ia)) = k2 (s.mem (e.bArr + ia)) :=
        hframe _ (by cases hvalid.hDisjK2A <;> omega) (by cases hvalid.hDisjK2T <;> omega)
      have h1b : s.mem (e.bK1 + s.mem (e.bArr + ib)) = k1 (s.mem (e.bArr + ib)) :=
        hframe _ (by cases hvalid.hDisjK1A <;> omega) (by cases hvalid.hDisjK1T <;> omega)
      have h2b : s.mem (e.bK2 + s.mem (e.bArr + ib)) = k2 (s.mem (e.bArr + ib)) :=
        hframe _ (by cases hvalid.hDisjK2A <;> omega) (by cases hvalid.hDisjK2T <;> omega)
      dsimp only [R, KeyLe] at hab ⊢; rw [h1a, h2a, h1b, h2b]; exact hab
    obtain ⟨hsafe_p, hv_p, hmc_p, hfr_p, hframe_p, hperm_p, hruns_p⟩ :=
      mergePassProg_spec ⟨e.n, e.bArr, e.bTmp, e.bK1, e.bK2, runLen⟩ s
        (by rw [hfr]; exact hvalid.hArr) (by rw [hfr]; exact hvalid.hTmp)
        (by rw [hfr]; exact hvalid.hK1) (by rw [hfr]; exact hvalid.hK2)
        hvalid.hDisjAT hvalid.hDisjK1T hvalid.hDisjK2T
        (by rw [hrun_eq]; exact Nat.two_pow_pos _) (by rwa [hfr]) hfit_run hbound_s hruns_s
    unfold sortRoundStep
    dsimp only
    refine ⟨⟨hsafe_p, hfit_dbl⟩,
      validHistory_bind_step hv_p (validHistory_pure w _ _),
      by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hmc_p, ?_⟩
    rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
    have hrun_next : runLen + runLen = 2 ^ (e.L - rem) := by
      rw [hrun_eq, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
      congr 1; omega
    refine ⟨hrun_next, by omega, hfr_p.trans hfr,
      fun a ha1 ha2 => (hframe_p a ha1 ha2).trans (hframe a ha1 ha2),
      hperm_p.trans hperm, fun q => ?_⟩
    have hpw := hruns_p q
    rw [show 2 * runLen = runLen + runLen by omega] at hpw
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpw
    have ha_mem : a ∈ memSlice ((Memory.spec 0).clientState s
        (mergePassProg ⟨e.n, e.bArr, e.bTmp, e.bK1, e.bK2, runLen⟩)).mem e.bArr e.n :=
      List.mem_of_mem_drop (List.mem_of_mem_take ha)
    have hb_mem : b ∈ memSlice ((Memory.spec 0).clientState s
        (mergePassProg ⟨e.n, e.bArr, e.bTmp, e.bK1, e.bK2, runLen⟩)).mem e.bArr e.n :=
      List.mem_of_mem_drop (List.mem_of_mem_take hb)
    have ha0 := (hperm_p.trans hperm).mem_iff.mp ha_mem
    have hb0 := (hperm_p.trans hperm).mem_iff.mp hb_mem
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha0
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb0
    simp only [getElem_memSlice] at hab ⊢
    simp only [length_memSlice] at hia hib
    have ha_lt := hbound ia hia; have hb_lt := hbound ib hib
    have h1a : s.mem (e.bK1 + s₀.mem (e.bArr + ia)) = k1 (s₀.mem (e.bArr + ia)) :=
      hframe _ (by cases hvalid.hDisjK1A <;> omega) (by cases hvalid.hDisjK1T <;> omega)
    have h2a : s.mem (e.bK2 + s₀.mem (e.bArr + ia)) = k2 (s₀.mem (e.bArr + ia)) :=
      hframe _ (by cases hvalid.hDisjK2A <;> omega) (by cases hvalid.hDisjK2T <;> omega)
    have h1b : s.mem (e.bK1 + s₀.mem (e.bArr + ib)) = k1 (s₀.mem (e.bArr + ib)) :=
      hframe _ (by cases hvalid.hDisjK1A <;> omega) (by cases hvalid.hDisjK1T <;> omega)
    have h2b : s.mem (e.bK2 + s₀.mem (e.bArr + ib)) = k2 (s₀.mem (e.bArr + ib)) :=
      hframe _ (by cases hvalid.hDisjK2A <;> omega) (by cases hvalid.hDisjK2T <;> omega)
    dsimp only [R, KeyLe] at hab ⊢; rw [h1a, h2a, h1b, h2b] at hab; exact hab
  have hinit : Inv e.L 1 s₀ := by
    refine ⟨by simp, le_rfl, rfl, fun _ _ _ => rfl, List.Perm.refl _, fun q => ?_⟩
    have hlen : (((memSlice s₀.mem e.bArr e.n).drop (q * 1)).take 1).length ≤ 1 :=
      List.length_take_le _ _
    cases h : ((memSlice s₀.mem e.bArr e.n).drop (q * 1)).take 1 with
    | nil => exact List.Pairwise.nil
    | cons x xs =>
      cases xs with
      | nil => exact List.pairwise_singleton R x
      | cons _ _ => rw [h] at hlen; simp at hlen
  have hsafe := iterationSafe_of_stepInv sortRoundStep SortRoundSafe w e Inv
    (fun rem rl s hI => let h := hstep rem rl s hI; ⟨h.1, h.2.2.2⟩) hinit
  have hvh : ∀ m rl s, Inv m rl s →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate sortRoundStep e m rl)) := by
    intro m
    induction m with
    | zero => intro _ _ _; exact validHistory_pure w _ _
    | succ m ih =>
      intro rl s hI
      obtain ⟨_, hv1, _, hI'⟩ := hstep m rl s hI
      exact validHistory_bind_step hv1 (ih _ _ hI')
  have hmc : ∀ m rl s, Inv m rl s →
      memoryCost (iterate sortRoundStep e m rl) s ≤ 9 * e.n * m := by
    intro m
    induction m with
    | zero => intro _ _ _; simp [iterate]
    | succ m ih =>
      intro rl s hI
      obtain ⟨_, _, hmc1, hI'⟩ := hstep m rl s hI
      change memoryCost (sortRoundStep (e, rl) >>= iterate sortRoundStep e m) s ≤
        9 * e.n * (m + 1)
      rw [memoryCost_bind']
      have h2 := ih _ _ hI'
      rw [Nat.mul_succ]; omega
  have hfin := iterate_invariant_of sortRoundStep e Inv
    (fun rem rl s hI => (hstep rem rl s hI).2.2.2) hinit
  obtain ⟨hrun_end, _, hfr_end, hframe_end, hperm_end, hruns_end⟩ := hfin
  refine ⟨⟨hfit_1, hsafe⟩, hvh e.L 1 s₀ hinit, hmc e.L 1 s₀ hinit, hfr_end, hframe_end,
    hperm_end, ?_⟩
  have h0 := hruns_end 0
  simp only [Nat.zero_mul, List.drop_zero] at h0
  rw [hrun_end, Nat.sub_zero] at h0
  rwa [List.take_of_length_le (by simp [hnL])] at h0

end Papers.arxiv_2403_09893
