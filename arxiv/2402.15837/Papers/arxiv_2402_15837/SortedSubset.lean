module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pre-Sorted Subsets and Linear-Time Bucket Partitioning

This module implements the RAM-faithful `SortedSubset` data structure supporting:

- `buildSortedSubset`: `O((d + 1) · n log n)` pre-sorting of all `n` input points by penalty and
  by each coordinate (`main.tex:296, 714`), directly reusing `Cslib.Algorithms.Lean.TimeM`.
- `scatterList` and `partitionByGroup`: `O((d + 1) · (|R| + k))` bucket partitioning that preserves
  all `d + 1` sorted orders in every resulting subset without re-sorting (`main.tex:417, 505`).
- `scanMonotoneGroups`: `O(|R|)` linear scan over a sorted list assigning consecutive group IDs
  whenever an integer key changes.
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

private theorem getElem_setIfInBounds_eq' {α : Type*} (a : Array α) (i j : ℕ) (v : α)
    (hj : j < (a.setIfInBounds i v).size) :
    (a.setIfInBounds i v)[j]'hj =
      if i = j then v else a[j]'(by simpa using hj) := by
  rw [Array.getElem_setIfInBounds]

private theorem getD_eq_getElem' {α : Type*} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) :
    a.getD i d = a[i]'hi := by
  simp [Array.getD, hi]

/-! ### `SortedSubset` definition and pre-sorting via `Cslib` MergeSort -/

/-- A subset `R ⊆ S` represented with local indices `0 .. size - 1`, pre-sorted by penalty and by
each coordinate `0 .. d - 1` (`main.tex:296, 417, 505`). -/
@[ext]
public structure SortedSubset (d : ℕ) (n : ℕ) where
  /-- Cardinality `|R|` of the subset. -/
  size : ℕ
  /-- Local-to-global point index map of size `size`. -/
  pts : Array (Fin n)
  /-- Local indices sorted in nondecreasing order of penalty. -/
  byPen : List (Fin size)
  /-- For each dimension `j : Fin d`, local indices sorted in nondecreasing order of coordinate. -/
  byCoord : Fin d → List (Fin size)

/-- Underlying finite point set of a `SortedSubset`. -/
public noncomputable def SortedSubset.toFinset {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (hn : I.size = n) (sub : SortedSubset d n) :
    Finset (LpPoint d p) := by
  classical
  exact (sub.pts.toList.map fun i => I.pt (i.cast hn.symm)).toFinset

/-- Validity invariant for a `SortedSubset` relative to `I` and penalty function `pen`. -/
public structure IsValidSortedSubset {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (sub : SortedSubset d n) : Prop where
  /-- The array `pts` has length `size`. -/
  size_eq : sub.pts.size = sub.size
  /-- Local points are pairwise distinct. -/
  nodup : sub.pts.toList.Nodup
  /-- `byPen` is a permutation of `Fin sub.size`. -/
  byPen_perm : sub.byPen.Perm (List.finRange sub.size)
  /-- `byPen` is sorted by `pen`. -/
  byPen_sorted : sub.byPen.Pairwise fun i j =>
    pen (I.pt ((sub.pts[i.1]'(by rw [size_eq]; exact i.2)).cast hn.symm)) ≤
      pen (I.pt ((sub.pts[j.1]'(by rw [size_eq]; exact j.2)).cast hn.symm))
  /-- Each `byCoord k` is a permutation of `Fin sub.size`. -/
  byCoord_perm : ∀ k : Fin d, (sub.byCoord k).Perm (List.finRange sub.size)
  /-- Each `byCoord k` is sorted in coordinate `k`. -/
  byCoord_sorted : ∀ k : Fin d, (sub.byCoord k).Pairwise fun i j =>
    I.pt ((sub.pts[i.1]'(by rw [size_eq]; exact i.2)).cast hn.symm) k ≤
      I.pt ((sub.pts[j.1]'(by rw [size_eq]; exact j.2)).cast hn.symm) k

/-- Cardinality of `sub.toFinset` equals `sub.size`. -/
theorem IsValidSortedSubset.card_toFinset {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    {I : IndexedPointSet d p C} {hn : I.size = n} {pen : LpPoint d p → ℝ}
    {sub : SortedSubset d n} (hsub : IsValidSortedSubset I hn pen sub) :
    (sub.toFinset I hn).card = sub.size := by
  classical
  have hinj : Function.Injective (fun i : Fin n => I.pt (i.cast hn.symm)) := fun a b hab => by
    have := I.pt_injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  rw [SortedSubset.toFinset, List.toFinset_card_of_nodup (hsub.nodup.map hinj),
    List.length_map, Array.length_toList, hsub.size_eq]

/-- Membership in `sub.toFinset` in terms of local indices. -/
theorem IsValidSortedSubset.mem_toFinset_iff {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    {I : IndexedPointSet d p C} {hn : I.size = n} {pen : LpPoint d p → ℝ}
    {sub : SortedSubset d n} (hsub : IsValidSortedSubset I hn pen sub) (x : LpPoint d p) :
    x ∈ sub.toFinset I hn ↔
      ∃ i : Fin sub.size,
        I.pt ((sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2)).cast hn.symm) = x := by
  classical
  have hsz := hsub.size_eq
  rw [SortedSubset.toFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨i, hi, rfl⟩
    have hi' : i < sub.size := by rw [Array.length_toList] at hi; omega
    exact ⟨⟨i, hi'⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    refine ⟨sub.pts[i]'(by omega), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [Array.length_toList]; omega, rfl⟩

/-- `sub.toFinset` is always a subset of `I.toFinset`. -/
theorem SortedSubset.toFinset_subset {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (hn : I.size = n) (sub : SortedSubset d n) :
    sub.toFinset I hn ⊆ I.toFinset := by
  classical
  intro x hx
  simp only [SortedSubset.toFinset, List.mem_toFinset, List.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩
  exact I.pt_mem_toFinset _

/-- Wrapper on `Fin n` ordered lexicographically by `(key i, i)` so `Cslib`'s `TimeM.mergeSort`
applies directly. -/
private structure KeyedIdx {n : ℕ} (key : Fin n → ℝ) where
  val : Fin n

@[instance_reducible]
private noncomputable def keyedIdxLinearOrder {n : ℕ} (key : Fin n → ℝ) :
    LinearOrder (KeyedIdx key) := by
  classical
  exact LinearOrder.lift' (fun x : KeyedIdx key => toLex (key x.val, x.val)) (fun a b h => by
    have hv := congrArg (fun z => (ofLex z).2) h
    cases a; cases b; simpa using hv)

/-- Sort `Fin n` in nondecreasing order of `key : Fin n → ℝ` using `Cslib`'s `TimeM.mergeSort`,
charging at most `n * Nat.clog 2 n` comparisons. -/
public noncomputable def sortFinByKey {n : ℕ} (key : Fin n → ℝ) : TimeM ℕ (List (Fin n)) :=
  (fun L => L.map KeyedIdx.val) <$>
    @TimeM.mergeSort (KeyedIdx key) (keyedIdxLinearOrder key)
      ((List.finRange n).map KeyedIdx.mk)

/-- Correctness and `O(n log n)` time bound for `sortFinByKey`. -/
theorem sortFinByKey_spec {n : ℕ} (key : Fin n → ℝ) :
    let res := sortFinByKey key
    res.ret.Perm (List.finRange n) ∧
    res.ret.Pairwise (fun i j => key i ≤ key j) ∧
    res.time ≤ n * Nat.clog 2 n := by
  have hcorr := @TimeM.mergeSort_correct (KeyedIdx key) (keyedIdxLinearOrder key)
    ((List.finRange n).map (KeyedIdx.mk (key := key)))
  have htime := @TimeM.mergeSort_time (KeyedIdx key) (keyedIdxLinearOrder key)
    ((List.finRange n).map (KeyedIdx.mk (key := key)))
  refine ⟨?_, ?_, ?_⟩
  · have hperm := hcorr.2.map KeyedIdx.val
    simpa [sortFinByKey, List.map_map, Function.comp_def] using hperm
  · have hpw : (@TimeM.mergeSort (KeyedIdx key) (keyedIdxLinearOrder key)
        ((List.finRange n).map (KeyedIdx.mk (key := key)))).ret.Pairwise
        (fun a b => key a.val ≤ key b.val) :=
      hcorr.1.imp fun {a b} hab => by
        change toLex (key a.val, a.val) ≤ toLex (key b.val, b.val) at hab
        rcases (Prod.Lex.le_iff (x := toLex (key a.val, a.val))
          (y := toLex (key b.val, b.val))).mp hab with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
    simpa [sortFinByKey, List.pairwise_map] using hpw
  · simpa [sortFinByKey] using htime

/-- Pre-sort the entire input `I` by `pen` and by each of the `d` coordinates (`main.tex:296`),
in `(d + 1) * (n * Nat.clog 2 n) + n` ticks. -/
public noncomputable def buildSortedSubset {d : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (pen : LpPoint d p → ℝ) :
    TimeM ℕ (SortedSubset d I.size) := do
  TimeM.tick I.size
  let ptsArr : Array (Fin I.size) := Array.ofFn id
  let penList ← sortFinByKey (fun i : Fin I.size => pen (I.pt i))
  let coordArr ← (List.finRange d).foldlM
    (fun (acc : Array (List (Fin I.size))) (k : Fin d) => do
      let L ← sortFinByKey (fun i : Fin I.size => I.pt i k)
      pure (acc.push L))
    #[]
  pure
    { size := I.size
      pts := ptsArr
      byPen := penList
      byCoord := fun k => coordArr.getD k.1 [] }

private theorem foldlM_sortCoords_time {d : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (L : List (Fin d)) (acc : Array (List (Fin I.size))) :
    (L.foldlM (fun (a : Array (List (Fin I.size))) (k : Fin d) => do
      let s ← sortFinByKey (fun i : Fin I.size => I.pt i k)
      pure (a.push s)) acc).time ≤ L.length * (I.size * Nat.clog 2 I.size) := by
  induction L generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldlM_cons, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
    have h1 := (sortFinByKey_spec (fun i : Fin I.size => I.pt i k)).2.2
    have h2 := ih (acc.push (sortFinByKey (fun i : Fin I.size => I.pt i k)).ret)
    calc (sortFinByKey (fun i : Fin I.size => I.pt i k)).time +
          (rest.foldlM (fun (a : Array (List (Fin I.size))) (k : Fin d) => do
            let s ← sortFinByKey (fun i : Fin I.size => I.pt i k)
            pure (a.push s)) (acc.push (sortFinByKey (fun i : Fin I.size => I.pt i k)).ret)).time
        ≤ I.size * Nat.clog 2 I.size + rest.length * (I.size * Nat.clog 2 I.size) :=
          Nat.add_le_add h1 h2
      _ = (rest.length + 1) * (I.size * Nat.clog 2 I.size) := by ring

private theorem foldlM_sortCoords_ret {d : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (L : List (Fin d)) (acc : Array (List (Fin I.size))) :
    ((L.foldlM (fun (a : Array (List (Fin I.size))) (k : Fin d) => do
      let s ← sortFinByKey (fun i : Fin I.size => I.pt i k)
      pure (a.push s)) acc).ret).toList =
      acc.toList ++ L.map (fun k => (sortFinByKey (fun i : Fin I.size => I.pt i k)).ret) := by
  induction L generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure, List.map_cons]
    rw [ih]
    simp [List.append_assoc]

/-- Correctness and `O((d + 1) · n log n)` time bound for `buildSortedSubset`. -/
theorem buildSortedSubset_spec {d : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (pen : LpPoint d p → ℝ) :
    let res := buildSortedSubset I pen
    IsValidSortedSubset I rfl pen res.ret ∧
    res.ret.toFinset I rfl = I.toFinset ∧
    res.time ≤ (d + 1) * (I.size * Nat.clog 2 I.size) + I.size := by
  classical
  have hpen := sortFinByKey_spec (fun i : Fin I.size => pen (I.pt i))
  let foldStep : Array (List (Fin I.size)) → Fin d → TimeM ℕ (Array (List (Fin I.size))) :=
    fun acc k => do
      let L ← sortFinByKey (fun i : Fin I.size => I.pt i k)
      pure (acc.push L)
  have hcoord_ret : ((List.finRange d).foldlM foldStep #[]).ret.toList =
      (List.finRange d).map (fun k => (sortFinByKey (fun i : Fin I.size => I.pt i k)).ret) := by
    simpa [foldStep] using foldlM_sortCoords_ret I (List.finRange d) #[]
  have hcoord_time : ((List.finRange d).foldlM foldStep #[]).time ≤
      d * (I.size * Nat.clog 2 I.size) := by
    simpa [foldStep, List.length_finRange] using foldlM_sortCoords_time I (List.finRange d) #[]
  let coordArr := ((List.finRange d).foldlM foldStep #[]).ret
  have hcoord_sz : coordArr.size = d := by
    rw [← Array.length_toList, hcoord_ret]
    simp
  have hcoord_get : ∀ k : Fin d,
      coordArr.getD k.1 [] = (sortFinByKey (fun i : Fin I.size => I.pt i k)).ret := by
    intro k
    have hk : k.1 < coordArr.size := by omega
    rw [getD_eq_getElem' _ _ _ hk]
    have h1 : coordArr[k.1]'hk = coordArr.toList[k.1]'(by rw [Array.length_toList]; exact hk) :=
      (Array.getElem_toList hk).symm
    rw [h1]
    simp only [coordArr, hcoord_ret, List.getElem_map, List.getElem_finRange]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [buildSortedSubset], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [buildSortedSubset, TimeM.ret_bind, TimeM.ret_pure, Array.toList_ofFn,
        List.ofFn_id]
      exact List.nodup_finRange I.size
    · simpa [buildSortedSubset] using hpen.1
    · simpa [buildSortedSubset] using hpen.2.1
    · intro k
      simp only [buildSortedSubset, TimeM.ret_bind, TimeM.ret_pure]
      change (coordArr.getD k.1 []).Perm (List.finRange I.size)
      rw [hcoord_get k]
      exact (sortFinByKey_spec (fun i : Fin I.size => I.pt i k)).1
    · intro k
      simp only [buildSortedSubset, TimeM.ret_bind, TimeM.ret_pure]
      change (coordArr.getD k.1 []).Pairwise fun i j => _
      rw [hcoord_get k]
      simpa using (sortFinByKey_spec (fun i : Fin I.size => I.pt i k)).2.1
  · ext x
    simp only [SortedSubset.toFinset, buildSortedSubset, TimeM.ret_bind, TimeM.ret_pure,
      Array.toList_ofFn, List.mem_toFinset, List.mem_map, List.mem_ofFn, I.mem_toFinset_iff]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, ⟨i, rfl⟩, rfl⟩
  · simp only [buildSortedSubset, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have h1 := hpen.2.2
    have h2 : ((List.finRange d).foldlM foldStep #[]).time ≤ d * (I.size * Nat.clog 2 I.size) :=
      hcoord_time
    change I.size + ((sortFinByKey (fun i : Fin I.size => pen (I.pt i))).time +
      ((List.finRange d).foldlM foldStep #[]).time) ≤ _
    calc I.size + ((sortFinByKey (fun i : Fin I.size => pen (I.pt i))).time +
            ((List.finRange d).foldlM foldStep #[]).time)
        ≤ I.size + (I.size * Nat.clog 2 I.size + d * (I.size * Nat.clog 2 I.size)) := by omega
      _ = (d + 1) * (I.size * Nat.clog 2 I.size) + I.size := by ring

/-! ### Linear-time bucket scatter and `partitionByGroup` -/

/-- Scatter a list `L : List (Fin m)` into `k` buckets indexed by `grp : Fin m → Fin k`, mapping
each element `i` to `loc i` while preserving relative order, in `O(m + k)` ticks. -/
public def scatterList {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) : TimeM ℕ (Array (List β)) := do
  TimeM.tick (k + L.length)
  let init : Array (List β) := Array.replicate k []
  let go := fun (acc : Array (List β)) (i : Fin m) =>
    let b := grp i
    acc.setIfInBounds b.1 (loc i :: acc.getD b.1 [])
  pure (L.reverse.foldl go init)

/-- Exact time of `scatterList`. -/
theorem scatterList_time {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) :
    (scatterList grp loc L).time = k + L.length := by
  simp [scatterList]

private theorem foldl_scatter_size {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) (acc : Array (List β)) :
    (L.foldl (fun a i => a.setIfInBounds (grp i).1 (loc i :: a.getD (grp i).1 [])) acc).size =
      acc.size := by
  induction L generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp

private theorem foldl_scatter_getElem {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) (acc : Array (List β)) (hacc : acc.size = k) (b : Fin k) :
    (L.foldl (fun a i => a.setIfInBounds (grp i).1 (loc i :: a.getD (grp i).1 [])) acc)[b.1]'(by
      rw [foldl_scatter_size, hacc]; exact b.2) =
      ((L.reverse.filter fun i => grp i == b).map loc) ++ acc[b.1]'(by omega) := by
  induction L generalizing acc with
  | nil => simp
  | cons i rest ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.filter_append, List.map_append,
      List.append_assoc]
    have hs : (acc.setIfInBounds (grp i).1 (loc i :: acc.getD (grp i).1 [])).size = k := by
      simp [hacc]
    rw [ih _ hs, getElem_setIfInBounds_eq']
    by_cases hgb : (grp i).1 = b.1
    · have heq : grp i = b := Fin.ext hgb
      simp [heq, Array.getD, hacc, b.2]
    · have hne : (grp i == b) = false := beq_false_of_ne fun h => hgb (congrArg Fin.val h)
      simp [hgb, hne]

/-- Size of the array returned by `scatterList`. -/
theorem scatterList_size {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) : (scatterList grp loc L).ret.size = k := by
  simp only [scatterList, TimeM.ret_bind, TimeM.ret_pure, foldl_scatter_size, Array.size_replicate]

/-- Every bucket `b` produced by `scatterList grp loc L` equals `(L.filter (grp · = b)).map loc`. -/
theorem scatterList_spec {m k : ℕ} {β : Type} (grp : Fin m → Fin k) (loc : Fin m → β)
    (L : List (Fin m)) :
    let arr := (scatterList grp loc L).ret
    arr.size = k ∧ ∀ b : Fin k,
      arr[b.1]'(by rw [scatterList_size]; exact b.2) =
        (L.filter fun i => grp i == b).map loc := by
  have hinit : (Array.replicate k ([] : List β)).size = k := by simp
  refine ⟨scatterList_size grp loc L, fun b => ?_⟩
  simp only [scatterList, TimeM.ret_bind, TimeM.ret_pure]
  rw [foldl_scatter_getElem grp loc L.reverse _ hinit b]
  simp

private def assignStep {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) (st : Array (Array (Fin n)) × Array ℕ) (i : Fin m) :
    Array (Array (Fin n)) × Array ℕ :=
  let b := grp i
  let bucket := st.1.getD b.1 #[]
  (st.1.setIfInBounds b.1 (bucket.push (pts[i.1]'(by omega))), st.2.setIfInBounds i.1 bucket.size)

/-- Helper assigning each `i : Fin m` its local index within bucket `grp i`, along with bucket
arrays of global points, in `O(m + k)` ticks. -/
def assignLocalIndices {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) : TimeM ℕ (Array (Array (Fin n)) × Array ℕ) := do
  TimeM.tick (k + m)
  pure ((List.finRange m).foldl (assignStep pts hpts grp)
    (Array.replicate k #[], Array.replicate m 0))

private theorem assignLocalIndices_time {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) :
    (assignLocalIndices pts hpts grp).time = k + m := by
  simp [assignLocalIndices]

private theorem foldl_assignStep_sizes {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) (L : List (Fin m))
    (buckets : Array (Array (Fin n))) (loc : Array ℕ) :
    (L.foldl (assignStep pts hpts grp) (buckets, loc)).1.size = buckets.size ∧
    (L.foldl (assignStep pts hpts grp) (buckets, loc)).2.size = loc.size := by
  induction L generalizing buckets loc with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    simp only [List.foldl_cons]
    let st1 := assignStep pts hpts grp (buckets, loc) i
    rcases ih st1.1 st1.2 with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simpa [st1, assignStep] using h1
    · simpa [st1, assignStep] using h2

private theorem foldl_assignStep_not_mem {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) (L : List (Fin m))
    (buckets : Array (Array (Fin n))) (loc : Array ℕ) (hl_size : loc.size = m)
    (j : Fin m) (hj : j ∉ L) :
    (L.foldl (assignStep pts hpts grp) (buckets, loc)).2[j.1]'(by
      rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact j.2) =
      loc[j.1]'(by omega) := by
  induction L generalizing buckets loc with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mem_cons, not_or] at hj
    simp only [List.foldl_cons]
    let st1 := assignStep pts hpts grp (buckets, loc) i
    have hl1 : st1.2.size = m := by simp [st1, assignStep, hl_size]
    rw [ih st1.1 st1.2 hl1 hj.2]
    simp only [st1, assignStep]
    rw [getElem_setIfInBounds_eq']
    have hne : i.1 ≠ j.1 := fun h => hj.1 (Fin.ext h.symm)
    simp [hne]

private theorem foldl_assignStep_bucket_ge {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) (L : List (Fin m)) (hL : L.Nodup)
    (buckets : Array (Array (Fin n))) (loc : Array ℕ)
    (hb_size : buckets.size = k) (hl_size : loc.size = m)
    (x : Fin m) (hx : x ∈ L) :
    (buckets[(grp x).1]'(by omega)).size ≤
      (L.foldl (assignStep pts hpts grp) (buckets, loc)).2[x.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact x.2) := by
  induction L generalizing buckets loc with
  | nil => cases hx
  | cons i rest ih =>
    rw [List.nodup_cons] at hL
    let st1 := assignStep pts hpts grp (buckets, loc) i
    have hb1 : st1.1.size = k := by simp [st1, assignStep, hb_size]
    have hl1 : st1.2.size = m := by simp [st1, assignStep, hl_size]
    rw [List.mem_cons] at hx
    rcases hx with hxi | hxrest
    · subst hxi
      simp only [List.foldl_cons]
      rw [foldl_assignStep_not_mem pts hpts grp rest st1.1 st1.2 hl1 x hL.1]
      simp only [st1, assignStep]
      rw [getElem_setIfInBounds_eq', ite_eq_left rfl]
      simp [Array.getD, hb_size, (grp x).2]
    · simp only [List.foldl_cons]
      have hstep := ih hL.2 st1.1 st1.2 hb1 hl1 hxrest
      have hmono : (buckets[(grp x).1]'(by omega)).size ≤ (st1.1[(grp x).1]'(by omega)).size := by
        simp only [st1, assignStep]
        rw [getElem_setIfInBounds_eq']
        split_ifs with hgx
        · simp [Array.getD, hb_size, hgx]
        · exact le_rfl
      exact hmono.trans hstep

private theorem foldl_assign_spec {m n k : ℕ} (pts : Array (Fin n)) (hpts : pts.size = m)
    (grp : Fin m → Fin k) (L : List (Fin m)) (hL : L.Nodup)
    (buckets : Array (Array (Fin n))) (loc : Array ℕ)
    (hb_size : buckets.size = k) (hl_size : loc.size = m) :
    let res := L.foldl (assignStep pts hpts grp) (buckets, loc)
    res.1.size = k ∧ res.2.size = m ∧
    (∀ b : Fin k,
      (res.1[b.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).1, hb_size]; exact b.2)).toList =
        (buckets[b.1]'(by omega)).toList ++
          (L.filter fun i => grp i == b).map (fun i => pts[i.1]'(by omega))) ∧
    (∀ i ∈ L,
      ∃ (hpos : res.2[i.1]'(by
          rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact i.2) <
        (res.1[(grp i).1]'(by
          rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).1, hb_size]
          exact (grp i).2)).size),
        (res.1[(grp i).1]'(by
          rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).1, hb_size]
          exact (grp i).2))[res.2[i.1]'(by
            rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]
            exact i.2)]'hpos = pts[i.1]'(by omega)) ∧
    (∀ i ∈ L, ∀ j ∈ L, grp i = grp j →
      res.2[i.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact i.2) =
      res.2[j.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact j.2) →
      i = j) ∧
    (∀ b : Fin k, ∀ idx : ℕ,
      (buckets[b.1]'(by omega)).size ≤ idx →
      idx < (res.1[b.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).1, hb_size]; exact b.2)).size →
      ∃ i ∈ L, grp i = b ∧ res.2[i.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp L buckets loc).2, hl_size]; exact i.2) = idx) := by
  induction L generalizing buckets loc with
  | nil =>
    refine ⟨hb_size, hl_size, fun b => by simp,
      fun i hi => False.elim (List.not_mem_nil hi),
      fun i hi => False.elim (List.not_mem_nil hi),
      fun b idx h1 h2 => by simp at h2; omega⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hL
    let b1 := (assignStep pts hpts grp (buckets, loc) i).1
    let l1 := (assignStep pts hpts grp (buckets, loc) i).2
    have hstep_eq : assignStep pts hpts grp (buckets, loc) i = (b1, l1) := rfl
    have hb1_size : b1.size = k := by simp [b1, assignStep, hb_size]
    have hl1_size : l1.size = m := by simp [l1, assignStep, hl_size]
    have hb1_get : ∀ b : Fin k,
        b1[b.1]'(by omega) =
          if grp i = b then (buckets[(grp i).1]'(by omega)).push (pts[i.1]'(by omega))
          else buckets[b.1]'(by omega) := by
      intro b
      simp only [b1, assignStep]
      rw [getElem_setIfInBounds_eq']
      by_cases h : grp i = b
      · subst h
        simp [Array.getD, hb_size, (grp i).2]
      · have hne : (grp i).1 ≠ b.1 := fun he => h (Fin.ext he)
        simp [h, hne]
    have hloc_i : (rest.foldl (assignStep pts hpts grp) (b1, l1)).2[i.1]'(by
        rw [(foldl_assignStep_sizes pts hpts grp rest b1 l1).2, hl1_size]; exact i.2) =
        (buckets[(grp i).1]'(by omega)).size := by
      rw [foldl_assignStep_not_mem pts hpts grp rest b1 l1 hl1_size i hL.1]
      simp only [l1, assignStep]
      rw [getElem_setIfInBounds_eq', ite_eq_left rfl]
      simp [Array.getD, hb_size, (grp i).2]
    obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := ih hL.2 b1 l1 hb1_size hl1_size
    refine ⟨hr1, hr2, ?_, ?_, ?_, ?_⟩
    · intro b
      simp only [List.foldl_cons, hstep_eq]
      rw [hr3 b, hb1_get b]
      by_cases hb : grp i = b
      · subst hb
        simp [List.append_assoc]
      · have hne : (grp i == b) = false := beq_false_of_ne hb
        simp [hb, hne]
    · intro j hj
      simp only [List.foldl_cons, hstep_eq]
      rw [List.mem_cons] at hj
      rcases hj with rfl | hjrest
      · have hlist := hr3 (grp j)
        rw [hb1_get (grp j), ite_eq_left rfl] at hlist
        have hpos_lt : (buckets[(grp j).1]'(by omega)).size <
            ((rest.foldl (assignStep pts hpts grp) (b1, l1)).1[(grp j).1]'(by omega)).size := by
          have hsz_eq : ((rest.foldl (assignStep pts hpts grp) (b1, l1)).1[
              (grp j).1]'(by omega)).size =
              ((rest.foldl (assignStep pts hpts grp) (b1, l1)).1[
                (grp j).1]'(by omega)).toList.length := by simp
          rw [hsz_eq, hlist]
          simp
        refine ⟨by rw [hloc_i]; exact hpos_lt, ?_⟩
        have hval :
            ((rest.foldl (assignStep pts hpts grp) (b1, l1)).1[(grp j).1]'(by omega))[
              (buckets[(grp j).1]'(by omega)).size]'hpos_lt = pts[j.1]'(by omega) := by
          change ((rest.foldl (assignStep pts hpts grp) (b1, l1)).1[(grp j).1]'(by omega)).toList[
            (buckets[(grp j).1]'(by omega)).size]'(by rw [Array.length_toList]; exact hpos_lt) = _
          simp only [hlist, Array.toList_push, List.append_assoc, List.singleton_append]
          rw [List.getElem_append_right (by simp)]
          simp
        simpa [hloc_i] using hval
      · exact hr4 j hjrest
    · intro a ha b hb hgrp hloc
      simp only [List.foldl_cons, hstep_eq] at hloc
      rw [List.mem_cons] at ha hb
      rcases ha with hai | ha <;> rcases hb with hbi | hb
      · exact hai.trans hbi.symm
      · subst hai
        exfalso
        have hge := foldl_assignStep_bucket_ge pts hpts grp rest hL.2 b1 l1 hb1_size hl1_size
          b hb
        have hst1_sz : (b1[(grp b).1]'(by omega)).size =
            (buckets[(grp a).1]'(by omega)).size + 1 := by
          rw [hb1_get (grp b), ite_eq_left hgrp]
          simp
        omega
      · subst hbi
        exfalso
        have hge := foldl_assignStep_bucket_ge pts hpts grp rest hL.2 b1 l1 hb1_size hl1_size
          a ha
        have hst1_sz : (b1[(grp a).1]'(by omega)).size =
            (buckets[(grp b).1]'(by omega)).size + 1 := by
          rw [hb1_get (grp a), ite_eq_left hgrp.symm]
          simp
        omega
      · exact hr5 a ha b hb hgrp hloc
    · intro b idx hlo hhi
      simp only [List.foldl_cons, hstep_eq] at hhi ⊢
      by_cases hb : grp i = b
      · subst hb
        by_cases hidx : idx = (buckets[(grp i).1]'(by omega)).size
        · exact ⟨i, List.mem_cons_self, rfl, by rw [hloc_i, hidx]⟩
        · have hb1_sz : (b1[(grp i).1]'(by omega)).size =
              (buckets[(grp i).1]'(by omega)).size + 1 := by
            rw [hb1_get (grp i), ite_eq_left rfl]
            simp
          obtain ⟨j, hj, hgb, hjidx⟩ := hr6 (grp i) idx (by omega) hhi
          exact ⟨j, List.mem_cons_of_mem i hj, hgb, hjidx⟩
      · have hb1_sz : (b1[b.1]'(by omega)).size = (buckets[b.1]'(by omega)).size := by
          rw [hb1_get b, ite_eq_right hb]
        obtain ⟨j, hj, hgb, hjidx⟩ := hr6 b idx (by omega) hhi
        exact ⟨j, List.mem_cons_of_mem i hj, hgb, hjidx⟩

/-- Cast a `List ℕ` into `List (Fin sz)` by keeping entries `< sz`. -/
private def castNatList (sz : ℕ) (L : List ℕ) : List (Fin sz) :=
  L.filterMap fun idx => if h : idx < sz then some ⟨idx, h⟩ else none

/-- Partition a `SortedSubset` of size `m` into `k` buckets indexed by `grp : Fin m → Fin k` in
`O((d + 1) * (m + k))` ticks, preserving all `d + 1` sorted lists in every bucket. -/
public def partitionByGroup {d n : ℕ} (sub : SortedSubset d n) (hsize : sub.pts.size = sub.size)
    (k : ℕ) (grp : Fin sub.size → Fin k) : TimeM ℕ (Array (SortedSubset d n)) := do
  let (subPts, localIdx) ← assignLocalIndices sub.pts hsize grp
  let locFn : Fin sub.size → ℕ := fun i => localIdx.getD i.1 0
  let penBuckets ← scatterList grp locFn sub.byPen
  let coordBuckets ← (List.finRange d).foldlM
    (fun (acc : Array (Array (List ℕ))) (j : Fin d) => do
      let b ← scatterList grp locFn (sub.byCoord j)
      pure (acc.push b))
    #[]
  TimeM.tick (k * (d + 1))
  let out := Array.ofFn fun b : Fin k =>
    let ptsB := subPts.getD b.1 #[]
    { size := ptsB.size
      pts := ptsB
      byPen := castNatList ptsB.size (penBuckets.getD b.1 [])
      byCoord := fun j => castNatList ptsB.size ((coordBuckets.getD j.1 #[]).getD b.1 []) }
  pure out

/-- `partitionByGroup` always returns an array of size `k`. -/
theorem partitionByGroup_size {d n : ℕ} (sub : SortedSubset d n) (hsize : sub.pts.size = sub.size)
    (k : ℕ) (grp : Fin sub.size → Fin k) :
    (partitionByGroup sub hsize k grp).ret.size = k := by
  simp [partitionByGroup]

private theorem foldlM_coordBuckets_time {d m k : ℕ} (L : List (Fin d))
    (grp : Fin m → Fin k) (locFn : Fin m → ℕ) (byCoord : Fin d → List (Fin m))
    (hlen : ∀ j : Fin d, (byCoord j).length = m)
    (acc : Array (Array (List ℕ))) :
    (L.foldlM (fun (a : Array (Array (List ℕ))) (j : Fin d) => do
      let b ← scatterList grp locFn (byCoord j)
      pure (a.push b)) acc).time = L.length * (k + m) := by
  induction L generalizing acc with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldlM_cons, TimeM.time_bind, TimeM.time_pure, scatterList_time, hlen j,
      add_zero]
    rw [ih]
    simp [Nat.succ_mul]
    omega

private theorem foldlM_coordBuckets_ret {d m k : ℕ} (L : List (Fin d))
    (grp : Fin m → Fin k) (locFn : Fin m → ℕ) (byCoord : Fin d → List (Fin m))
    (acc : Array (Array (List ℕ))) :
    ((L.foldlM (fun (a : Array (Array (List ℕ))) (j : Fin d) => do
      let b ← scatterList grp locFn (byCoord j)
      pure (a.push b)) acc).ret).toList =
      acc.toList ++ L.map (fun j => (scatterList grp locFn (byCoord j)).ret) := by
  induction L generalizing acc with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldlM_cons, TimeM.ret_bind, TimeM.ret_pure, List.map_cons]
    rw [ih]
    simp [List.append_assoc]

/-- Full correctness and linear-time specification of `partitionByGroup`:
every bucket `b : Fin k` is a valid `SortedSubset` whose underlying point set is
`{x ∈ R | grp x = b}`, the bucket sizes sum to `sub.size`, and the running time is
`(d + 2) * (k + sub.size) + k * (d + 1)`. -/
theorem partitionByGroup_spec {d n : ℕ} {p : ℝ≥0∞} {C : Type*}
    (I : IndexedPointSet d p C) (hn : I.size = n) (pen : LpPoint d p → ℝ)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (k : ℕ) (grp : Fin sub.size → Fin k) :
    let res := partitionByGroup sub hsub.size_eq k grp
    res.ret.size = k ∧
    res.time = (d + 2) * (k + sub.size) + k * (d + 1) ∧
    (∀ b : Fin k,
      let subB := res.ret[b.1]'(by simp [res, partitionByGroup])
      IsValidSortedSubset I hn pen subB ∧
      ∀ x : LpPoint d p, x ∈ subB.toFinset I hn ↔
        ∃ i : Fin sub.size, grp i = b ∧
          I.pt ((sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2)).cast hn.symm) = x) ∧
    (∑ b : Fin k, (res.ret[b.1]'(by simp [res, partitionByGroup])).size) = sub.size := by
  classical
  have hsub_sz := hsub.size_eq
  let assignRes := assignLocalIndices sub.pts hsub.size_eq grp
  let subPts := assignRes.ret.1
  let localIdx := assignRes.ret.2
  have hassign := foldl_assign_spec sub.pts hsub.size_eq grp (List.finRange sub.size)
    (List.nodup_finRange _) (Array.replicate k #[]) (Array.replicate sub.size 0)
    (by simp) (by simp)
  rcases hassign with ⟨hsp_sz, hli_sz, hsp_list, hsp_get, hsp_inj, hsp_surj⟩
  have hassign_eq : assignRes.ret =
      (List.finRange sub.size).foldl (assignStep sub.pts hsub.size_eq grp)
        (Array.replicate k #[], Array.replicate sub.size 0) := rfl
  have hsp_sz' : subPts.size = k := by simpa [subPts, hassign_eq] using hsp_sz
  have hli_sz' : localIdx.size = sub.size := by simpa [localIdx, hassign_eq] using hli_sz
  have hlen_pen : sub.byPen.length = sub.size := by
    simpa [List.length_finRange] using hsub.byPen_perm.length_eq
  have hlen_coord : ∀ j : Fin d, (sub.byCoord j).length = sub.size := fun j => by
    simpa [List.length_finRange] using (hsub.byCoord_perm j).length_eq
  let locFn : Fin sub.size → ℕ := fun i => localIdx.getD i.1 0
  have hlocFn_eq : ∀ i : Fin sub.size, locFn i = localIdx[i.1]'(by omega) := fun i => by
    simp [locFn, Array.getD, hli_sz']
  let coordBuckets := ((List.finRange d).foldlM
    (fun (acc : Array (Array (List ℕ))) (j : Fin d) => do
      let b ← scatterList grp locFn (sub.byCoord j)
      pure (acc.push b)) #[]).ret
  have hcoord_ret : coordBuckets.toList =
      (List.finRange d).map (fun j => (scatterList grp locFn (sub.byCoord j)).ret) := by
    simpa [coordBuckets] using foldlM_coordBuckets_ret (List.finRange d) grp locFn sub.byCoord #[]
  have hcoord_time := foldlM_coordBuckets_time (List.finRange d) grp locFn sub.byCoord
    hlen_coord #[]
  have hpen_spec := scatterList_spec grp locFn sub.byPen
  have htime : (partitionByGroup sub hsub.size_eq k grp).time =
      (d + 2) * (k + sub.size) + k * (d + 1) := by
    simp only [partitionByGroup, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      assignLocalIndices_time, scatterList_time, hlen_pen]
    rw [hcoord_time, List.length_finRange]
    ring
  have hlist_helper : ∀ (b : Fin k) (L : List (Fin sub.size)),
      L.Perm (List.finRange sub.size) →
      let ptsB := subPts[b.1]'(by omega)
      let castL : List (Fin ptsB.size) :=
        castNatList ptsB.size ((L.filter fun i => grp i == b).map locFn)
      castL.Perm (List.finRange ptsB.size) ∧
      ∀ (f : LpPoint d p → ℝ),
        (L.Pairwise fun i j =>
          f (I.pt ((sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2)).cast hn.symm)) ≤
            f (I.pt ((sub.pts[j.1]'(by rw [hsub.size_eq]; exact j.2)).cast hn.symm))) →
        castL.Pairwise fun i j =>
          f (I.pt ((ptsB[i.1]'i.2).cast hn.symm)) ≤ f (I.pt ((ptsB[j.1]'j.2).cast hn.symm)) := by
    intro b L hLperm
    let ptsB := subPts[b.1]'(by omega)
    have hlt_all : ∀ i : Fin sub.size, grp i = b → locFn i < ptsB.size := by
      intro i hgi
      have ⟨hpos, _⟩ := hsp_get i (List.mem_finRange i)
      have hpos' : localIdx[i.1]'(by omega) < (subPts[b.1]'(by omega)).size := by
        simpa [subPts, localIdx, hassign_eq, hgi] using hpos
      rw [hlocFn_eq i]
      exact hpos'
    have hget_all : ∀ (i : Fin sub.size) (hgi : grp i = b),
        ptsB[locFn i]'(hlt_all i hgi) = sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2) := by
      intro i hgi
      have ⟨hpos, hval⟩ := hsp_get i (List.mem_finRange i)
      have hval' : (subPts[(grp i).1]'(by omega))[localIdx[i.1]'(by omega)]'(by
          simpa [subPts, localIdx, hassign_eq] using hpos) =
          sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2) := by
        simpa [subPts, localIdx, hassign_eq] using hval
      subst hgi
      simpa [hlocFn_eq i, ptsB] using hval'
    let mapFin : List (Fin sub.size) → List (Fin ptsB.size) := fun M =>
      (M.filter fun i => grp i == b).attach.map fun ⟨i, hi⟩ =>
        ⟨locFn i, hlt_all i (beq_iff_eq.mp (List.mem_filter.mp hi).2)⟩
    have hcast_eq :
        castNatList ptsB.size ((L.filter fun i => grp i == b).map locFn) = mapFin L := by
      have haux : ∀ (M : List (Fin sub.size)) (hM : ∀ i ∈ M, grp i = b),
          castNatList ptsB.size (M.map locFn) =
            M.attach.map fun ⟨i, hi⟩ => ⟨locFn i, hlt_all i (hM i hi)⟩ := by
        intro M hM
        induction M with
        | nil => rfl
        | cons x xs ihM =>
          simp only [castNatList, List.map_cons, List.filterMap_cons, List.attach_cons,
            List.map_map]
          have hx : locFn x < ptsB.size := hlt_all x (hM x List.mem_cons_self)
          rw [dite_eq_left hx]
          dsimp only
          congr 1
          change castNatList ptsB.size (xs.map locFn) = _
          rw [ihM fun i hi => hM i (List.mem_cons_of_mem x hi)]
          exact List.map_congr_left fun ⟨_, _⟩ _ => rfl
      exact haux (L.filter fun i => grp i == b) fun i hi =>
        beq_iff_eq.mp (List.mem_filter.mp hi).2
    dsimp only
    rw [hcast_eq]
    have hnodup_L : L.Nodup := hLperm.nodup_iff.mpr (List.nodup_finRange _)
    have hnodup_f : (L.filter fun i => grp i == b).Nodup := hnodup_L.filter _
    have hnodup_map : (mapFin L).Nodup := by
      refine (hnodup_f.attach).map ?_
      rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hgi : grp i = b := beq_iff_eq.mp (List.mem_filter.mp hi).2
      have hgj : grp j = b := beq_iff_eq.mp (List.mem_filter.mp hj).2
      have hloc_eq : localIdx[i.1]'(by omega) = localIdx[j.1]'(by omega) := by
        have hv := congrArg Fin.val heq
        simpa [hlocFn_eq] using hv
      exact Subtype.ext (hsp_inj i (List.mem_finRange i) j (List.mem_finRange j)
        (hgi.trans hgj.symm) (by simpa [localIdx, hassign_eq] using hloc_eq))
    have hperm : (mapFin L).Perm (List.finRange ptsB.size) := by
      refine (List.perm_ext_iff_of_nodup hnodup_map (List.nodup_finRange _)).mpr fun x => ?_
      simp only [List.mem_finRange, iff_true, mapFin, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      have hxlt : x.1 < (((List.finRange sub.size).foldl (assignStep sub.pts hsub.size_eq grp)
          (Array.replicate k #[], Array.replicate sub.size 0)).1[b.1]'(by
            rw [(foldl_assignStep_sizes sub.pts hsub.size_eq grp _ _ _).1]; simp)).size := by
        simpa [ptsB, subPts, hassign_eq] using x.2
      have ⟨i, _, hgi, hloc_eq⟩ := hsp_surj b x.1 (by simp) hxlt
      have hiL : i ∈ L := hLperm.mem_iff.mpr (List.mem_finRange i)
      refine ⟨i, List.mem_filter.mpr ⟨hiL, beq_iff_eq.mpr hgi⟩, Fin.ext ?_⟩
      simpa [hlocFn_eq i, localIdx, hassign_eq] using hloc_eq
    refine ⟨hperm, fun f hpw => ?_⟩
    have hpw_f : (L.filter fun i => grp i == b).Pairwise fun i j =>
        f (I.pt ((sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2)).cast hn.symm)) ≤
          f (I.pt ((sub.pts[j.1]'(by rw [hsub.size_eq]; exact j.2)).cast hn.symm)) := hpw.filter _
    have hpw_att : (L.filter fun i => grp i == b).attach.Pairwise fun a c =>
        f (I.pt ((sub.pts[a.1.1]'(by rw [hsub.size_eq]; exact a.1.2)).cast hn.symm)) ≤
          f (I.pt ((sub.pts[c.1.1]'(by rw [hsub.size_eq]; exact c.1.2)).cast hn.symm)) := by
      rw [List.pairwise_iff_getElem] at hpw_f ⊢
      intro i j hi hj hij
      simpa using hpw_f i j (by simpa using hi) (by simpa using hj) hij
    rw [List.pairwise_map]
    refine hpw_att.imp fun {a c} hac => ?_
    have hga : grp a.1 = b := beq_iff_eq.mp (List.mem_filter.mp a.2).2
    have hgc : grp c.1 = b := beq_iff_eq.mp (List.mem_filter.mp c.2).2
    have ha' := hget_all a.1 hga
    have hc' := hget_all c.1 hgc
    dsimp only [ptsB] at ha' hc' ⊢
    rw [ha', hc']
    exact hac
  refine ⟨by simp [partitionByGroup], htime, ?_, ?_⟩
  · intro b
    have hptsB_eq : subPts.getD b.1 #[] = subPts[b.1]'(by omega) := by
      simp [Array.getD, hsp_sz', b.2]
    have hpenB_eq : ((scatterList grp locFn sub.byPen).ret).getD b.1 [] =
        (sub.byPen.filter fun i => grp i == b).map locFn := by
      have hlt : b.1 < (scatterList grp locFn sub.byPen).ret.size := by
        rw [hpen_spec.1]; exact b.2
      rw [Array.getD, dite_eq_left hlt]
      exact hpen_spec.2 b
    have hcoordB_eq : ∀ j : Fin d,
        (coordBuckets.getD j.1 #[]).getD b.1 [] =
          ((sub.byCoord j).filter fun i => grp i == b).map locFn := by
      intro j
      have hsz : coordBuckets.size = d := by
        rw [← Array.length_toList, hcoord_ret]
        simp
      have hjlt : j.1 < coordBuckets.size := by omega
      have hgetj : coordBuckets[j.1]'hjlt = (scatterList grp locFn (sub.byCoord j)).ret := by
        change coordBuckets.toList[j.1]'(by rw [Array.length_toList]; exact hjlt) = _
        simp [hcoord_ret]
      have hcspec := scatterList_spec grp locFn (sub.byCoord j)
      have hblt : b.1 < (scatterList grp locFn (sub.byCoord j)).ret.size := by
        rw [hcspec.1]; exact b.2
      have houter : coordBuckets.getD j.1 #[] = (scatterList grp locFn (sub.byCoord j)).ret := by
        rw [getD_eq_getElem' _ _ _ hjlt, hgetj]
      rw [houter, getD_eq_getElem' _ _ _ hblt]
      exact hcspec.2 b
    have hptsB_list : (subPts[b.1]'(by omega)).toList =
        ((List.finRange sub.size).filter fun i => grp i == b).map
          (fun i => sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2)) := by
      simpa [subPts, hassign_eq] using hsp_list b
    have hnodupB : (subPts[b.1]'(by omega)).toList.Nodup := by
      rw [hptsB_list]
      refine ((List.nodup_finRange _).filter _).map ?_
      intro i j hij
      have hlen : sub.pts.toList.length = sub.size := by rw [Array.length_toList, hsub.size_eq]
      have hi : i.1 < sub.pts.toList.length := by omega
      have hj : j.1 < sub.pts.toList.length := by omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff hsub.nodup).mp hij)
    have hpen_hlp := hlist_helper b sub.byPen hsub.byPen_perm
    have hcoord_hlp := fun j => hlist_helper b (sub.byCoord j) (hsub.byCoord_perm j)
    let targetSub : SortedSubset d n :=
      { size := (subPts[b.1]'(by omega)).size
        pts := subPts[b.1]'(by omega)
        byPen := castNatList (subPts[b.1]'(by omega)).size
          ((sub.byPen.filter fun i => grp i == b).map locFn)
        byCoord := fun j => castNatList (subPts[b.1]'(by omega)).size
          (((sub.byCoord j).filter fun i => grp i == b).map locFn) }
    have hsubB_eq :
        (partitionByGroup sub hsub.size_eq k grp).ret[b.1]'(by simp [partitionByGroup]) =
          targetSub := by
      simp only [partitionByGroup, TimeM.ret_bind, TimeM.ret_pure, Array.getElem_ofFn,
        targetSub]
      change SortedSubset.mk (subPts.getD b.1 #[]).size (subPts.getD b.1 #[]) _ _ = _
      have h1 : (fun j : Fin d =>
          castNatList (subPts.getD b.1 #[]).size ((coordBuckets.getD j.1 #[]).getD b.1 [])) =
          (fun j : Fin d =>
            castNatList (subPts.getD b.1 #[]).size
              (((sub.byCoord j).filter fun i => grp i == b).map locFn)) := by
        funext j; rw [hcoordB_eq j]
      rw [hpenB_eq, h1]
      generalize subPts.getD b.1 #[] = arr at *
      subst hptsB_eq
      rfl
    rw [hsubB_eq]
    refine ⟨⟨rfl, hnodupB, hpen_hlp.1, hpen_hlp.2 pen hsub.byPen_sorted,
      fun j => (hcoord_hlp j).1,
      fun j => (hcoord_hlp j).2 (fun x => x j) (hsub.byCoord_sorted j)⟩, fun x => ?_⟩
    simp only [SortedSubset.toFinset, targetSub, hptsB_list, List.mem_toFinset, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    constructor
    · rintro ⟨a, ⟨i, hgi, rfl⟩, rfl⟩
      exact ⟨i, hgi, rfl⟩
    · rintro ⟨i, hgi, rfl⟩
      exact ⟨sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2), ⟨i, hgi, rfl⟩, rfl⟩
  · simp only [partitionByGroup, TimeM.ret_bind, TimeM.ret_pure, Array.getElem_ofFn]
    have hsum_eq : ∑ b : Fin k, (subPts.getD b.1 #[]).size =
        ∑ b : Fin k, ((List.finRange sub.size).filter fun i => grp i == b).length := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hptsB_eq : subPts.getD b.1 #[] = subPts[b.1]'(by omega) := by
        simp [Array.getD, hsp_sz', b.2]
      rw [hptsB_eq, ← Array.length_toList]
      simpa [subPts, hassign_eq] using congrArg List.length (hsp_list b)
    rw [hsum_eq]
    have hcard_eq : ∀ b : Fin k,
        ((List.finRange sub.size).filter fun i => grp i == b).length =
          (Finset.univ.filter fun i : Fin sub.size => grp i = b).card := by
      intro b
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp
    simp_rw [hcard_eq]
    simpa using (Finset.card_eq_sum_card_fiberwise (f := grp) (s := Finset.univ)
      (t := Finset.univ) fun i _ => Finset.mem_univ (grp i)).symm

/-! ### Linear-time monotone grouping scan over a sorted list -/

private def scanGo {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m)) (kp : ℤ) (cur : ℕ)
    (arr : Array ℕ) : ℕ × Array ℕ :=
  match xs with
  | [] => (cur + 1, arr)
  | i :: rest =>
    let ki := key i
    if ki == kp then
      scanGo key rest ki cur (arr.setIfInBounds i.1 cur)
    else
      scanGo key rest ki (cur + 1) (arr.setIfInBounds i.1 (cur + 1))

/-- Scan a sorted list `L : List (Fin m)` and assign consecutive group IDs `0, 1, ..., k - 1`
(`k ≤ m`) whenever `key : Fin m → ℤ` changes, in `O(m)` ticks. -/
public def scanMonotoneGroups {m : ℕ} (key : Fin m → ℤ) (L : List (Fin m)) :
    TimeM ℕ (ℕ × Array ℕ) := do
  TimeM.tick (m + L.length)
  let init : Array ℕ := Array.replicate m 0
  match L with
  | [] => pure (0, init)
  | i :: rest => pure (scanGo key rest (key i) 0 (init.setIfInBounds i.1 0))

/-- Exact time of `scanMonotoneGroups`. -/
theorem scanMonotoneGroups_time {m : ℕ} (key : Fin m → ℤ) (L : List (Fin m)) :
    (scanMonotoneGroups key L).time = m + L.length := by
  cases L <;> simp [scanMonotoneGroups]

private theorem scanGo_size {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (kp : ℤ) (cur : ℕ) (arr : Array ℕ) :
    (scanGo key xs kp cur arr).2.size = arr.size := by
  induction xs generalizing kp cur arr with
  | nil => rfl
  | cons i rest ih =>
    simp only [scanGo]
    split_ifs
    · rw [ih]; simp
    · rw [ih]; simp

private theorem scanGo_not_mem {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (kp : ℤ) (cur : ℕ) (arr : Array ℕ) (hsz : arr.size = m) (j : Fin m) (hj : j ∉ xs) :
    (scanGo key xs kp cur arr).2[j.1]'(by rw [scanGo_size, hsz]; exact j.2) =
      arr[j.1]'(by omega) := by
  induction xs generalizing kp cur arr with
  | nil => rfl
  | cons i rest ih =>
    rw [List.mem_cons, not_or] at hj
    have hne : i.1 ≠ j.1 := fun h => hj.1 (Fin.ext h.symm)
    simp only [scanGo]
    split_ifs
    · rw [ih _ _ _ (by simp [hsz]) hj.2, getElem_setIfInBounds_eq']
      simp [hne]
    · rw [ih _ _ _ (by simp [hsz]) hj.2, getElem_setIfInBounds_eq']
      simp [hne]

private theorem scanGo_eq_of_key_eq {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (kp : ℤ) (cur : ℕ) (arr : Array ℕ) (hsz : arr.size = m)
    (hnd : xs.Nodup) (hmono : xs.Pairwise fun a b => key a ≤ key b)
    (hge : ∀ x ∈ xs, kp ≤ key x) (w : Fin m) (hw : w ∈ xs) (hkw : key w = kp) :
    (scanGo key xs kp cur arr).2[w.1]'(by rw [scanGo_size, hsz]; exact w.2) = cur := by
  induction xs generalizing cur arr with
  | nil => cases hw
  | cons z zs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hmono
    have hkz : key z = kp := by
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hkw
      · exact le_antisymm (hkw ▸ hmono.1 w hw) (hge z List.mem_cons_self)
    have hstep : scanGo key (z :: zs) kp cur arr =
        scanGo key zs kp cur (arr.setIfInBounds z.1 cur) := by
      simp [scanGo, hkz]
    simp only [hstep]
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [scanGo_not_mem key zs kp cur _ (by simp [hsz]) w hnd.1, getElem_setIfInBounds_eq',
        ite_eq_left rfl]
    · exact ih cur _ (by simp [hsz]) hnd.2 hmono.2
        (fun u hu => hge u (List.mem_cons_of_mem z hu)) hw

private theorem scanGo_spec {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (hnd : xs.Nodup) (hmono : xs.Pairwise fun a b => key a ≤ key b)
    (kp : ℤ) (cur : ℕ) (arr : Array ℕ) (hsz : arr.size = m)
    (hge : ∀ x ∈ xs, kp ≤ key x) :
    let res := scanGo key xs kp cur arr
    cur < res.1 ∧
    res.1 ≤ cur + 1 + xs.length ∧
    (∀ x ∈ xs,
      (if key x = kp then cur else cur + 1) ≤
        res.2[x.1]'(by rw [scanGo_size, hsz]; exact x.2) ∧
      res.2[x.1]'(by rw [scanGo_size, hsz]; exact x.2) < res.1) ∧
    (∀ x ∈ xs, ∀ y ∈ xs,
      res.2[x.1]'(by rw [scanGo_size, hsz]; exact x.2) =
      res.2[y.1]'(by rw [scanGo_size, hsz]; exact y.2) ↔ key x = key y) := by
  induction xs generalizing kp cur arr with
  | nil =>
    exact ⟨by simp [scanGo], by simp [scanGo],
      fun x hx => False.elim (List.not_mem_nil hx),
      fun x hx => False.elim (List.not_mem_nil hx)⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hmono
    have hkpi : kp ≤ key i := hge i List.mem_cons_self
    let nextCur := if key i = kp then cur else cur + 1
    have hgo_eq : scanGo key (i :: rest) kp cur arr =
        scanGo key rest (key i) nextCur (arr.setIfInBounds i.1 nextCur) := by
      simp only [scanGo, nextCur, beq_iff_eq]
      split_ifs <;> rfl
    obtain ⟨hpos, hcnt, hbnd, heq⟩ :=
      ih hnd.2 hmono.2 (key i) nextCur (arr.setIfInBounds i.1 nextCur) (by simp [hsz]) hmono.1
    have hi_val : (scanGo key rest (key i) nextCur
        (arr.setIfInBounds i.1 nextCur)).2[i.1]'(by rw [scanGo_size]; simp [hsz]) = nextCur := by
      rw [scanGo_not_mem key rest _ _ _ (by simp [hsz]) i hnd.1, getElem_setIfInBounds_eq',
        ite_eq_left rfl]
    have hnc_bounds : cur ≤ nextCur ∧ nextCur ≤ cur + 1 := by
      simp only [nextCur]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hgo_eq]; omega
    · simp only [hgo_eq, List.length_cons]; omega
    · intro x hx
      simp only [hgo_eq]
      rw [List.mem_cons] at hx
      rcases hx with rfl | hxrest
      · rw [hi_val]
        exact ⟨le_rfl, hpos⟩
      · have hb := hbnd x hxrest
        have hix : key i ≤ key x := hmono.1 x hxrest
        refine ⟨?_, hb.2⟩
        by_cases hxk : key x = kp
        · have hik : key i = kp := le_antisymm (hxk ▸ hix) hkpi
          simp only [nextCur, ite_eq_left hik, ite_eq_left hxk,
            ite_eq_left (hxk.trans hik.symm)] at hb ⊢
          exact hb.1
        · by_cases hik : key i = kp
          · have hxi : key x ≠ key i := by rwa [hik]
            simp only [nextCur, ite_eq_left hik, ite_eq_right hxk, ite_eq_right hxi] at hb ⊢
            exact hb.1
          · simp only [nextCur, ite_eq_right hik, ite_eq_right hxk] at hb ⊢
            split_ifs at hb <;> omega
    · intro x hx y hy
      simp only [hgo_eq]
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · simp
      · rw [hi_val]
        have hb := (hbnd y hy).1
        constructor
        · intro he
          by_contra hne
          have hne' : key y ≠ key x := fun h => hne h.symm
          simp only [ite_eq_right hne'] at hb
          omega
        · intro hk
          exact (scanGo_eq_of_key_eq key rest (key x) nextCur _ (by simp [hsz]) hnd.2 hmono.2
            hmono.1 y hy hk.symm).symm
      · rw [hi_val]
        have hb := (hbnd x hx).1
        constructor
        · intro he
          by_contra hne
          simp only [ite_eq_right hne] at hb
          omega
        · intro hk
          exact scanGo_eq_of_key_eq key rest (key y) nextCur _ (by simp [hsz]) hnd.2 hmono.2
            hmono.1 x hx hk
      · exact heq x hx y hy

/-- Correctness and linear-time specification of `scanMonotoneGroups`:
for any permutation `L` of `Fin m` sorted in nondecreasing order of `key : Fin m → ℤ`, it computes
a group count `k ≤ m` and group IDs `< k` in `2 * m` ticks such that two indices get the same
group ID iff they have the same key. -/
theorem scanMonotoneGroups_spec {m : ℕ} (key : Fin m → ℤ) (L : List (Fin m))
    (hperm : L.Perm (List.finRange m)) (hmono : L.Pairwise fun a b => key a ≤ key b) :
    let res := scanMonotoneGroups key L
    res.time = 2 * m ∧
    res.ret.1 ≤ m ∧
    res.ret.2.size = m ∧
    (∀ i : Fin m, res.ret.2[i.1]'(by
      cases L with
      | nil => simp [res, scanMonotoneGroups]
      | cons hd tl =>
        simp only [res, scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
        rw [scanGo_size]; simp) < res.ret.1) ∧
    (∀ i j : Fin m,
      res.ret.2[i.1]'(by
        cases L with
        | nil => simp [res, scanMonotoneGroups]
        | cons hd tl =>
          simp only [res, scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
          rw [scanGo_size]; simp) =
      res.ret.2[j.1]'(by
        cases L with
        | nil => simp [res, scanMonotoneGroups]
        | cons hd tl =>
          simp only [res, scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
          rw [scanGo_size]; simp) ↔ key i = key j) := by
  have hlen : L.length = m := by simpa [List.length_finRange] using hperm.length_eq
  have hnd : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
  have hmem : ∀ i : Fin m, i ∈ L := fun i => hperm.mem_iff.mpr (List.mem_finRange i)
  refine ⟨by rw [scanMonotoneGroups_time, hlen]; omega, ?_, ?_, ?_, ?_⟩
  · cases L with
    | nil => simp [scanMonotoneGroups]
    | cons hd tl =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hmono
      have hgo := scanGo_spec key tl hnd.2 hmono.2 (key hd) 0
        ((Array.replicate m 0).setIfInBounds hd.1 0) (by simp) hmono.1
      simp only [scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
      simp only [List.length_cons] at hlen
      omega
  · cases L with
    | nil => simp [scanMonotoneGroups]
    | cons hd tl =>
      simp only [scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
      rw [scanGo_size]; simp
  · intro i
    cases L with
    | nil =>
      exfalso
      have := hmem i
      cases this
    | cons hd tl =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hmono
      have hgo := scanGo_spec key tl hnd.2 hmono.2 (key hd) 0
        ((Array.replicate m 0).setIfInBounds hd.1 0) (by simp) hmono.1
      have hhd_val : (scanGo key tl (key hd) 0
          ((Array.replicate m 0).setIfInBounds hd.1 0)).2[hd.1]'(by
            rw [scanGo_size]; simp) = 0 := by
        rw [scanGo_not_mem key tl _ _ _ (by simp) hd hnd.1, getElem_setIfInBounds_eq',
          ite_eq_left rfl]
      simp only [scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
      have hi := hmem i
      rw [List.mem_cons] at hi
      rcases hi with rfl | hitl
      · rw [hhd_val]; exact hgo.1
      · exact (hgo.2.2.1 i hitl).2
  · intro i j
    cases L with
    | nil =>
      exfalso
      have := hmem i
      cases this
    | cons hd tl =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hmono
      have hgo := scanGo_spec key tl hnd.2 hmono.2 (key hd) 0
        ((Array.replicate m 0).setIfInBounds hd.1 0) (by simp) hmono.1
      have hhd_val : (scanGo key tl (key hd) 0
          ((Array.replicate m 0).setIfInBounds hd.1 0)).2[hd.1]'(by
            rw [scanGo_size]; simp) = 0 := by
        rw [scanGo_not_mem key tl _ _ _ (by simp) hd hnd.1, getElem_setIfInBounds_eq',
          ite_eq_left rfl]
      simp only [scanMonotoneGroups, TimeM.ret_bind, TimeM.ret_pure]
      have hi := hmem i
      have hj := hmem j
      rw [List.mem_cons] at hi hj
      rcases hi with rfl | hitl <;> rcases hj with rfl | hjtl
      · simp
      · rw [hhd_val]
        have hb := (hgo.2.2.1 j hjtl).1
        constructor
        · intro h0
          by_contra hne
          have hne' : key j ≠ key i := fun h => hne h.symm
          simp only [ite_eq_right hne'] at hb
          omega
        · intro hk
          exact (scanGo_eq_of_key_eq key tl (key i) 0 _ (by simp) hnd.2 hmono.2 hmono.1 j hjtl
            hk.symm).symm
      · rw [hhd_val]
        have hb := (hgo.2.2.1 i hitl).1
        constructor
        · intro h0
          by_contra hne
          simp only [ite_eq_right hne] at hb
          omega
        · intro hk
          exact scanGo_eq_of_key_eq key tl (key j) 0 _ (by simp) hnd.2 hmono.2 hmono.1 i hitl hk
      · exact hgo.2.2.2 i hitl j hjtl

end Papers.arxiv_2402_15837
