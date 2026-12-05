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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.SortedSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local-Index Edge Lists, Linear-Time Cost Evaluation, and Subset Partitioning

This module provides reusable `O(|R| + |E|)` local-index primitives shared by Section 3.1
(`FirstReduction.lean`), Section 3.2 (`SecondReduction.lean`), and Section 3.3 (`Subproblem.lean`):
- `localPt`, `edgesOfLocalList`, `IsNodupLocalEdges`: local-index point lookup and edge sets.
- `evalLocalPenCost`: evaluates `penCost` in `|E| + |R|` ticks using only arrays of size `|R|`.
- `partitionWithLocalView`: partitions a `SortedSubset` into `k` buckets preserving both
  parent-local indices `Fin |R|` and global indices `Fin n`, in `O(d · (k + |R|))` time.
- `solveBuckets`: runs a subproblem solver on each nonempty bucket and lifts edges back into
  `Fin |R| × Fin |R|` in `O(∑_b T(b) + |R|)` time while preserving duplicate-freeness.
- `pickMinCandidate`: selects the minimum-cost candidate from a nonempty list in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

/-! ### Local points, local edge lists, and linear-time penalized-cost evaluation -/

section LocalEdges

variable {d n : ℕ} {p : ℝ≥0∞} {C : Type*}

/-- Point in `ℝ^d` corresponding to local index `i : Fin sub.size` of `sub`. -/
public def localPt (I : IndexedPointSet d p C) (hn : I.size = n) (sub : SortedSubset d n)
    (hsz : sub.pts.size = sub.size) (i : Fin sub.size) : LpPoint d p :=
  I.pt ((sub.pts[i.1]'(by omega)).cast hn.symm)

/-- Explicit point-lookup formula for `localPt`. -/
theorem localPt_eq {I : IndexedPointSet d p C} {hn : I.size = n}
    {sub : SortedSubset d n} (hsz : sub.pts.size = sub.size) (i : Fin sub.size) :
    localPt I hn sub hsz i = I.pt ((sub.pts[i.1]'(by omega)).cast hn.symm) := by
  rfl

/-- Local point lookup is injective for any valid `SortedSubset`. -/
theorem localPt_injective {I : IndexedPointSet d p C} {hn : I.size = n}
    {pen : LpPoint d p → ℝ} {sub : SortedSubset d n}
    (hsub : IsValidSortedSubset I hn pen sub) :
    Function.Injective (localPt I hn sub hsub.size_eq) := by
  intro i j hij
  have hcast := I.pt_injective hij
  have hval : sub.pts[i.1]'(by rw [hsub.size_eq]; exact i.2) =
      sub.pts[j.1]'(by rw [hsub.size_eq]; exact j.2) :=
    Fin.ext (by simpa using congrArg Fin.val hcast)
  have hlen : sub.pts.toList.length = sub.size := by rw [Array.length_toList, hsub.size_eq]
  have hi : i.1 < sub.pts.toList.length := by omega
  have hj : j.1 < sub.pts.toList.length := by omega
  have hlist : sub.pts.toList[i.1]'hi = sub.pts.toList[j.1]'hj := hval
  have heq := (List.Nodup.getElem_inj_iff hsub.nodup).mp hlist
  exact Fin.ext heq

/-- Every local point belongs to `sub.toFinset I hn`. -/
theorem localPt_mem_toFinset {I : IndexedPointSet d p C} {hn : I.size = n}
    {pen : LpPoint d p → ℝ} {sub : SortedSubset d n}
    (hsub : IsValidSortedSubset I hn pen sub) (i : Fin sub.size) :
    localPt I hn sub hsub.size_eq i ∈ sub.toFinset I hn :=
  (hsub.mem_toFinset_iff _).mpr ⟨i, rfl⟩

/-- Unordered edge set represented by a list of local index pairs in `sub`. -/
public noncomputable def edgesOfLocalList (I : IndexedPointSet d p C) (hn : I.size = n)
    (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (E : List (Fin sub.size × Fin sub.size)) : Finset (Sym2 (LpPoint d p)) := by
  classical
  exact (E.map fun e => s(localPt I hn sub hsz e.1, localPt I hn sub hsz e.2)).toFinset

/-- Membership in `edgesOfLocalList`. -/
theorem mem_edgesOfLocalList_iff (I : IndexedPointSet d p C) (hn : I.size = n)
    (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (E : List (Fin sub.size × Fin sub.size)) (e : Sym2 (LpPoint d p)) :
    e ∈ edgesOfLocalList I hn sub hsz E ↔
      ∃ uv ∈ E, s(localPt I hn sub hsz uv.1, localPt I hn sub hsz uv.2) = e := by
  classical
  simp [edgesOfLocalList]

/-- `edgesOfLocalList` on the empty list is empty. -/
theorem edgesOfLocalList_nil (I : IndexedPointSet d p C) (hn : I.size = n)
    (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size) :
    edgesOfLocalList I hn sub hsz [] = ∅ := by
  ext e
  simp [mem_edgesOfLocalList_iff]

/-- A local edge list has no duplicate unordered edges. -/
public def IsNodupLocalEdges {m : ℕ} (E : List (Fin m × Fin m)) : Prop :=
  (E.map fun e => s(e.1, e.2)).Nodup

/-- Characterization of `IsNodupLocalEdges`. -/
theorem isNodupLocalEdges_iff {m : ℕ} {E : List (Fin m × Fin m)} :
    IsNodupLocalEdges E ↔ (E.map fun e => s(e.1, e.2)).Nodup := by
  rfl

/-- Helper marking all endpoints of `E` in a boolean array of length `m`. -/
private def markCovered {m : ℕ} (E : List (Fin m × Fin m)) : Array Bool :=
  E.foldl (fun (a : Array Bool) e => (a.setIfInBounds e.1.1 true).setIfInBounds e.2.1 true)
    (Array.replicate m false)

private theorem markCovered_foldl_size {m : ℕ} (E : List (Fin m × Fin m)) (a : Array Bool) :
    (E.foldl (fun (acc : Array Bool) e =>
      (acc.setIfInBounds e.1.1 true).setIfInBounds e.2.1 true) a).size = a.size := by
  induction E generalizing a with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp

private theorem markCovered_foldl_getElem {m : ℕ} (E : List (Fin m × Fin m)) (a : Array Bool)
    (hsz : a.size = m) (i : Fin m) :
    (E.foldl (fun (acc : Array Bool) e =>
      (acc.setIfInBounds e.1.1 true).setIfInBounds e.2.1 true) a)[i.1]'(by
        rw [markCovered_foldl_size, hsz]; exact i.2) = true ↔
      a[i.1]'(by omega) = true ∨ ∃ e ∈ E, e.1 = i ∨ e.2 = i := by
  induction E generalizing a with
  | nil => simp
  | cons e rest ih =>
    let a1 := (a.setIfInBounds e.1.1 true).setIfInBounds e.2.1 true
    have ha1_sz : a1.size = m := by simp [a1, hsz]
    have ha1_get : a1[i.1]'(by omega) = true ↔ a[i.1]'(by omega) = true ∨ e.1 = i ∨ e.2 = i := by
      simp only [a1]
      rw [Array.getElem_setIfInBounds (by simp [hsz])]
      by_cases h2 : e.2.1 = i.1
      · have h2' : e.2 = i := Fin.ext h2
        simp [h2']
      · have h2' : e.2 ≠ i := fun h => h2 (congrArg Fin.val h)
        rw [ite_eq_right h2, Array.getElem_setIfInBounds (by omega)]
        by_cases h1 : e.1.1 = i.1
        · have h1' : e.1 = i := Fin.ext h1
          simp [h1']
        · have h1' : e.1 ≠ i := fun h => h1 (congrArg Fin.val h)
          simp [h1, h1', h2']
    simp only [List.foldl_cons]
    rw [ih a1 ha1_sz, ha1_get]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- Evaluate the exact penalized cost `penCost` of a duplicate-free local edge list `E` in
`E.length + sub.size` ticks, without allocating any array of size `n`. -/
public noncomputable def evalLocalPenCost (I : IndexedPointSet d p C)
    (hn : I.size = n) (pen : LpPoint d p → ℝ) (sub : SortedSubset d n)
    (hsz : sub.pts.size = sub.size) (E : List (Fin sub.size × Fin sub.size)) : TimeM ℕ ℝ := do
  TimeM.tick (E.length + sub.size)
  let edgeSum : ℝ := (E.map fun e => dist (localPt I hn sub hsz e.1) (localPt I hn sub hsz e.2)).sum
  let cov := markCovered E
  let penSum : ℝ := ((List.finRange sub.size).map fun i =>
    if cov.getD i.1 false then 0 else pen (localPt I hn sub hsz i)).sum
  pure (edgeSum + penSum)

/-- Exactness and `O(|E| + |R|)` time bound for `evalLocalPenCost`. -/
theorem evalLocalPenCost_spec [Fact (1 ≤ p)] (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (sub : SortedSubset d n)
    (hsub : IsValidSortedSubset I hn pen sub) (E : List (Fin sub.size × Fin sub.size))
    (hnd : IsNodupLocalEdges E) :
    let res := evalLocalPenCost I hn pen sub hsub.size_eq E
    res.time = E.length + sub.size ∧
    res.ret = penCost (sub.toFinset I hn) pen (edgesOfLocalList I hn sub hsub.size_eq E) := by
  classical
  refine ⟨by simp [evalLocalPenCost], ?_⟩
  let f : Fin sub.size → LpPoint d p := localPt I hn sub hsub.size_eq
  have hf_inj : Function.Injective f := localPt_injective hsub
  have hsym_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf_inj
  have hmap_nd : (E.map fun e => s(f e.1, f e.2)).Nodup := by
    have hcomp : (E.map fun e => s(f e.1, f e.2)) =
        (E.map fun e => s(e.1, e.2)).map (Sym2.map f) := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp]
    exact hnd.map hsym_inj
  have hedge_eq : (E.map fun e => dist (f e.1) (f e.2)).sum =
      edgeCost (edgesOfLocalList I hn sub hsub.size_eq E) := by
    rw [edgeCost_eq_sum]
    have htoFin : edgesOfLocalList I hn sub hsub.size_eq E =
        (E.map fun e => s(f e.1, f e.2)).toFinset := rfl
    rw [htoFin, List.sum_toFinset _ hmap_nd, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    exact (edgeLen_mk (f e.1) (f e.2)).symm
  have hcov_iff : ∀ i : Fin sub.size,
      (markCovered E).getD i.1 false = true ↔
        f i ∈ endpoints (edgesOfLocalList I hn sub hsub.size_eq E) := by
    intro i
    have hsz_cov : (markCovered E).size = sub.size := by
      simp [markCovered, markCovered_foldl_size]
    have hget : (markCovered E).getD i.1 false = (markCovered E)[i.1]'(by omega) := by
      simp [Array.getD, hsz_cov]
    have hmk := markCovered_foldl_getElem E (Array.replicate sub.size false) (by simp) i
    change (markCovered E)[i.1]'(by omega) = true ↔ _ at hmk
    rw [hget, hmk]
    simp only [Array.getElem_replicate, Bool.false_eq_true, false_or, mem_endpoints_iff,
      mem_edgesOfLocalList_iff]
    constructor
    · rintro ⟨e, heE, h1 | h2⟩
      · refine ⟨s(f e.1, f e.2), ⟨e, heE, rfl⟩, ?_⟩
        rw [h1]; exact Sym2.mem_mk_left _ _
      · refine ⟨s(f e.1, f e.2), ⟨e, heE, rfl⟩, ?_⟩
        rw [h2]; exact Sym2.mem_mk_right _ _
    · rintro ⟨_, ⟨e, heE, rfl⟩, hmem⟩
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact ⟨e, heE, Or.inl (hf_inj h1.symm)⟩
      · exact ⟨e, heE, Or.inr (hf_inj h2.symm)⟩
  have hpen_eq : ((List.finRange sub.size).map fun i =>
      if (markCovered E).getD i.1 false then 0 else pen (f i)).sum =
      ∑ x ∈ sub.toFinset I hn \ endpoints (edgesOfLocalList I hn sub hsub.size_eq E), pen x := by
    have h1 : ((List.finRange sub.size).map fun i =>
        if (markCovered E).getD i.1 false then 0 else pen (f i)).sum =
        ∑ i : Fin sub.size, if (markCovered E).getD i.1 false then 0 else pen (f i) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange sub.size)]
      have htf : (List.finRange sub.size).toFinset = (Finset.univ : Finset (Fin sub.size)) := by
        ext i; simp
      rw [htf]
    rw [h1]
    have hbij : sub.toFinset I hn = Finset.univ.image f := by
      ext x
      rw [hsub.mem_toFinset_iff, Finset.mem_image]
      simp [f, localPt]
    rw [hbij]
    have hsdiff : Finset.univ.image f \ endpoints (edgesOfLocalList I hn sub hsub.size_eq E) =
        (Finset.univ.filter fun i : Fin sub.size =>
          f i ∉ endpoints (edgesOfLocalList I hn sub hsub.size_eq E)).image f := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩; exact ⟨i, hnot, rfl⟩
      · rintro ⟨i, hnot, rfl⟩; exact ⟨⟨i, rfl⟩, hnot⟩
    rw [hsdiff, Finset.sum_image (fun a _ b _ hab => hf_inj hab), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : (markCovered E).getD i.1 false = true
    · have hm : f i ∈ endpoints (edgesOfLocalList I hn sub hsub.size_eq E) := (hcov_iff i).mp hc
      simp [hc, hm]
    · have hm : f i ∉ endpoints (edgesOfLocalList I hn sub hsub.size_eq E) := fun h =>
        hc ((hcov_iff i).mpr h)
      simp [hc, hm]
  simp only [evalLocalPenCost, TimeM.ret_bind, TimeM.ret_pure, penCost_eq_edgeCost_add_sum]
  rw [hedge_eq, hpen_eq]

end LocalEdges

/-! ### Local-view partitioning, bucket solving, and candidate selection -/

section PartitionAndSolve

variable {d n : ℕ} {p : ℝ≥0∞} {C : Type*}

/-- View `sub : SortedSubset d n` with identity indices `Fin sub.size`. -/
public def localIdxView (sub : SortedSubset d n) : SortedSubset d sub.size where
  size := sub.size
  pts := Array.ofFn id
  byPen := sub.byPen
  byCoord := sub.byCoord

/-- Lift a bucket `b : SortedSubset d sub.size` back to global indices `Fin n`. -/
public def liftBucketSubset (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (b : SortedSubset d sub.size) : SortedSubset d n where
  size := b.size
  pts := b.pts.map fun u => sub.pts[u.1]'(by omega)
  byPen := b.byPen
  byCoord := b.byCoord

/-- `IndexedPointSet` whose points are the `sub.size` local points of `sub`. -/
private def localIndexedPointSet (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (sub : SortedSubset d n)
    (hsub : IsValidSortedSubset I hn pen sub) : IndexedPointSet d p C where
  pts := Array.ofFn (localPt I hn sub hsub.size_eq)
  nodup := by
    rw [Array.toList_ofFn]
    exact (List.nodup_finRange sub.size).map (localPt_injective hsub) |> fun h => by
      simpa [List.ofFn_eq_map] using h
  cl := I.cl

/-- Partition `sub` by `grp : Fin sub.size → Fin k` in `O(d · (k + |R|))` time, returning both the
parent-local buckets (`SortedSubset d sub.size`) and global buckets (`SortedSubset d n`). -/
public def partitionWithLocalView (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (k : ℕ) (grp : Fin sub.size → Fin k) :
    TimeM ℕ (Array (SortedSubset d sub.size) × Array (SortedSubset d n)) := do
  TimeM.tick sub.size
  let locParts ← partitionByGroup (localIdxView sub) (by simp [localIdxView]) k grp
  TimeM.tick sub.size
  let globParts := locParts.map (liftBucketSubset sub hsz)
  pure (locParts, globParts)

/-- The first array returned by `partitionWithLocalView` has size `k`. -/
theorem partitionWithLocalView_size_fst (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (k : ℕ) (grp : Fin sub.size → Fin k) :
    (partitionWithLocalView sub hsz k grp).ret.1.size = k := by
  simp only [partitionWithLocalView, TimeM.ret_bind, TimeM.ret_pure]
  exact partitionByGroup_size _ _ _ _

/-- The second array returned by `partitionWithLocalView` has size `k`. -/
theorem partitionWithLocalView_size_snd (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (k : ℕ) (grp : Fin sub.size → Fin k) :
    (partitionWithLocalView sub hsz k grp).ret.2.size = k := by
  simp only [partitionWithLocalView, TimeM.ret_bind, TimeM.ret_pure, Array.size_map]
  exact partitionByGroup_size _ _ _ _

/-- Full specification of `partitionWithLocalView`. -/
theorem partitionWithLocalView_spec (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (sub : SortedSubset d n)
    (hsub : IsValidSortedSubset I hn pen sub) (k : ℕ) (grp : Fin sub.size → Fin k) :
    let res := partitionWithLocalView sub hsub.size_eq k grp
    res.time = (d + 2) * (k + sub.size) + k * (d + 1) + 2 * sub.size ∧
    (∀ b : Fin k,
      let locB := res.ret.1[b.1]'(by rw [partitionWithLocalView_size_fst]; exact b.2)
      let globB := res.ret.2[b.1]'(by rw [partitionWithLocalView_size_snd]; exact b.2)
      ∃ (hvalid : IsValidSortedSubset I hn pen globB) (hloc_sz : locB.pts.size = locB.size)
        (hgsz : globB.size = locB.size),
        (∀ u : Fin globB.size,
          localPt I hn globB hvalid.size_eq u =
            localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by omega))) ∧
        (∀ u : Fin globB.size, grp (locB.pts[u.1]'(by omega)) = b) ∧
        (∀ x : LpPoint d p, x ∈ globB.toFinset I hn ↔
          ∃ i : Fin sub.size, grp i = b ∧ localPt I hn sub hsub.size_eq i = x)) ∧
    (∑ b : Fin k,
      (res.ret.2[b.1]'(by rw [partitionWithLocalView_size_snd]; exact b.2)).size) = sub.size := by
  classical
  let Iloc := localIndexedPointSet I hn pen sub hsub
  have hnloc : Iloc.size = sub.size := by
    rw [IndexedPointSet.size_eq_pts_size]
    simp [Iloc, localIndexedPointSet]
  have hpt_loc : ∀ u : Fin sub.size,
      Iloc.pt (u.cast hnloc.symm) = localPt I hn sub hsub.size_eq u := fun u => by
    rw [IndexedPointSet.pt_eq_getElem]
    simp only [Iloc, localIndexedPointSet, Array.getElem_ofFn]
    rfl
  have hvalid_loc : IsValidSortedSubset Iloc hnloc pen (localIdxView sub) :=
    { size_eq := by simp [localIdxView]
      nodup := by
        simp only [localIdxView, Array.toList_ofFn]
        simpa [List.ofFn_eq_map] using List.nodup_finRange sub.size
      byPen_perm := hsub.byPen_perm
      byPen_sorted := by
        refine hsub.byPen_sorted.imp fun {u v} huv => ?_
        have hu : Iloc.pt (((localIdxView sub).pts[u.1]'(by simp [localIdxView])).cast hnloc.symm) =
            localPt I hn sub hsub.size_eq u := by
          simpa [localIdxView] using hpt_loc u
        have hv : Iloc.pt (((localIdxView sub).pts[v.1]'(by simp [localIdxView])).cast hnloc.symm) =
            localPt I hn sub hsub.size_eq v := by
          simpa [localIdxView] using hpt_loc v
        rw [hu, hv]
        exact huv
      byCoord_perm := hsub.byCoord_perm
      byCoord_sorted := fun j => by
        refine (hsub.byCoord_sorted j).imp fun {u v} huv => ?_
        have hu : Iloc.pt (((localIdxView sub).pts[u.1]'(by simp [localIdxView])).cast hnloc.symm) =
            localPt I hn sub hsub.size_eq u := by
          simpa [localIdxView] using hpt_loc u
        have hv : Iloc.pt (((localIdxView sub).pts[v.1]'(by simp [localIdxView])).cast hnloc.symm) =
            localPt I hn sub hsub.size_eq v := by
          simpa [localIdxView] using hpt_loc v
        rw [hu, hv]
        exact huv }
  have hspec := partitionByGroup_spec Iloc hnloc pen (localIdxView sub) hvalid_loc k grp
  rcases hspec with ⟨hsz_pg, htime_loc, hbuckets, hsum_loc⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [partitionWithLocalView, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [htime_loc]
    simp only [localIdxView]
    omega
  · intro b
    obtain ⟨hb_valid, hb_mem⟩ := hbuckets b
    let locB := (partitionByGroup (localIdxView sub) hvalid_loc.size_eq k grp).ret[b.1]'(by
      rw [hsz_pg]; exact b.2)
    let globB := liftBucketSubset sub hsub.size_eq locB
    have hloc_sz : locB.pts.size = locB.size := hb_valid.size_eq
    have hgsz : globB.size = locB.size := rfl
    have hglob_sz : globB.pts.size = globB.size := by
      simp [globB, liftBucketSubset, hloc_sz]
    have hglob_pt : ∀ u : Fin globB.size,
        localPt I hn globB hglob_sz u =
          localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by omega)) := fun u => by
      simp only [localPt, globB, liftBucketSubset, Array.getElem_map]
    have hglob_valid : IsValidSortedSubset I hn pen globB :=
      { size_eq := hglob_sz
        nodup := by
          simp only [globB, liftBucketSubset, Array.toList_map]
          have hinj : Function.Injective (fun u : Fin sub.size =>
              sub.pts[u.1]'(by rw [hsub.size_eq]; exact u.2)) := fun u v huv => by
            have hpt : localPt I hn sub hsub.size_eq u = localPt I hn sub hsub.size_eq v := by
              simp [localPt, huv]
            exact localPt_injective hsub hpt
          exact hb_valid.nodup.map hinj
        byPen_perm := hb_valid.byPen_perm
        byPen_sorted := by
          refine hb_valid.byPen_sorted.imp fun {u v} huv => ?_
          have hu_eq : Iloc.pt ((locB.pts[u.1]'(by rw [hloc_sz]; exact u.2)).cast hnloc.symm) =
              localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by rw [hloc_sz]; exact u.2)) :=
            hpt_loc _
          have hv_eq : Iloc.pt ((locB.pts[v.1]'(by rw [hloc_sz]; exact v.2)).cast hnloc.symm) =
              localPt I hn sub hsub.size_eq (locB.pts[v.1]'(by rw [hloc_sz]; exact v.2)) :=
            hpt_loc _
          rw [hu_eq, hv_eq] at huv
          simpa only [globB, liftBucketSubset, Array.getElem_map, localPt] using huv
        byCoord_perm := hb_valid.byCoord_perm
        byCoord_sorted := fun j => by
          refine (hb_valid.byCoord_sorted j).imp fun {u v} huv => ?_
          have hu_eq : Iloc.pt ((locB.pts[u.1]'(by rw [hloc_sz]; exact u.2)).cast hnloc.symm) =
              localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by rw [hloc_sz]; exact u.2)) :=
            hpt_loc _
          have hv_eq : Iloc.pt ((locB.pts[v.1]'(by rw [hloc_sz]; exact v.2)).cast hnloc.symm) =
              localPt I hn sub hsub.size_eq (locB.pts[v.1]'(by rw [hloc_sz]; exact v.2)) :=
            hpt_loc _
          rw [hu_eq, hv_eq] at huv
          simpa only [globB, liftBucketSubset, Array.getElem_map, localPt] using huv }
    have hloc_res : (partitionWithLocalView sub hsub.size_eq k grp).ret.1[b.1]'(by
        rw [partitionWithLocalView_size_fst]; exact b.2) = locB := rfl
    have hglob_res : (partitionWithLocalView sub hsub.size_eq k grp).ret.2[b.1]'(by
        rw [partitionWithLocalView_size_snd]; exact b.2) = globB := by
      simp [partitionWithLocalView, globB, locB]
    have hgrp_b : ∀ u : Fin globB.size, grp (locB.pts[u.1]'(by omega)) = b := by
      intro u
      have hx_mem : localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by omega)) ∈
          locB.toFinset Iloc hnloc := by
        rw [hb_valid.mem_toFinset_iff]
        exact ⟨u, hpt_loc (locB.pts[u.1]'(by omega))⟩
      obtain ⟨i, hgi, hi_eq⟩ := (hb_mem _).mp hx_mem
      have hi_eq' : localPt I hn sub hsub.size_eq i =
          localPt I hn sub hsub.size_eq (locB.pts[u.1]'(by omega)) := by
        rw [← hpt_loc i]
        convert hi_eq using 2
        ext
        simp only [localIdxView, Array.getElem_ofFn, id_eq]
        rfl
      rw [← localPt_injective hsub hi_eq']
      exact hgi
    have hmem_glob : ∀ x : LpPoint d p, x ∈ globB.toFinset I hn ↔
        ∃ i : Fin sub.size, grp i = b ∧ localPt I hn sub hsub.size_eq i = x := by
      intro x
      rw [hglob_valid.mem_toFinset_iff]
      constructor
      · rintro ⟨u, rfl⟩
        change ∃ i : Fin sub.size, grp i = b ∧
          localPt I hn sub hsub.size_eq i = localPt I hn globB hglob_valid.size_eq u
        rw [hglob_pt u]
        exact ⟨locB.pts[u.1]'(by omega), hgrp_b u, rfl⟩
      · rintro ⟨i, hgi, rfl⟩
        have hmem_loc : localPt I hn sub hsub.size_eq i ∈ locB.toFinset Iloc hnloc := by
          rw [hb_mem]
          exact ⟨i, hgi, by simp [localIdxView, hpt_loc]⟩
        obtain ⟨u, hu_eq⟩ := (hb_valid.mem_toFinset_iff _).mp hmem_loc
        refine ⟨u, ?_⟩
        change localPt I hn globB hglob_valid.size_eq u = _
        rw [hglob_pt u]
        simpa [hpt_loc] using hu_eq
    have hpack : ∀ (lB : SortedSubset d sub.size) (gB : SortedSubset d n),
        lB = locB → gB = globB →
        ∃ (hvalid : IsValidSortedSubset I hn pen gB) (hloc_sz : lB.pts.size = lB.size)
          (hgsz : gB.size = lB.size),
          (∀ u : Fin gB.size,
            localPt I hn gB hvalid.size_eq u =
              localPt I hn sub hsub.size_eq (lB.pts[u.1]'(by omega))) ∧
          (∀ u : Fin gB.size, grp (lB.pts[u.1]'(by omega)) = b) ∧
          (∀ x : LpPoint d p, x ∈ gB.toFinset I hn ↔
            ∃ i : Fin sub.size, grp i = b ∧ localPt I hn sub hsub.size_eq i = x) := by
      rintro _ _ rfl rfl
      exact ⟨hglob_valid, hloc_sz, hgsz, hglob_pt, hgrp_b, hmem_glob⟩
    exact hpack _ _ hloc_res hglob_res
  · have heq : ∀ b : Fin k,
        ((partitionWithLocalView sub hsub.size_eq k grp).ret.2[b.1]'(by
          rw [partitionWithLocalView_size_snd]; exact b.2)).size =
        ((partitionByGroup (localIdxView sub) hvalid_loc.size_eq k grp).ret[b.1]'(by
          rw [hsz_pg]; exact b.2)).size := fun b => by
      simp [partitionWithLocalView, liftBucketSubset]
    simp only [heq]
    exact hsum_loc

/-- Empty placeholder `SortedSubset`. -/
private def emptySortedSubset (d n : ℕ) : SortedSubset d n where
  size := 0
  pts := #[]
  byPen := []
  byCoord := fun _ => []

/-- Lift edges from all buckets `locParts[b]` into `Fin m × Fin m`, returning their concatenated
edge list in `O(∑ b, (subAlgo (globParts b)).time + m)` ticks. -/
public noncomputable def solveBuckets {m : ℕ} (hm : 0 < m)
    (locParts : Array (SortedSubset d m)) (globParts : Array (SortedSubset d n))
    (subAlgo : ∀ (R : SortedSubset d n), TimeM ℕ (List (Fin R.size × Fin R.size))) :
    TimeM ℕ (List (Fin m × Fin m)) := do
  let rec go (idx : ℕ) (acc : List (Fin m × Fin m)) : TimeM ℕ (List (Fin m × Fin m)) := do
    if h : idx < locParts.size then
      let locB := locParts[idx]'h
      let globB := globParts.getD idx (emptySortedSubset d n)
      let edgesB ←
        if globB.size = 0 then pure []
        else subAlgo globB
      TimeM.tick edgesB.length
      let lifted : List (Fin m × Fin m) :=
        edgesB.map fun e => (locB.pts.getD e.1.1 ⟨0, hm⟩, locB.pts.getD e.2.1 ⟨0, hm⟩)
      go (idx + 1) (lifted ++ acc)
    else
      pure acc
  termination_by locParts.size - idx
  go 0 []

/-- Full specification of `solveBuckets` when buckets come from `partitionWithLocalView`. -/
theorem solveBuckets_spec
    (I : IndexedPointSet d p C) (hn : I.size = n) (pen : LpPoint d p → ℝ)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (hm : 0 < sub.size) (k : ℕ) (grp : Fin sub.size → Fin k)
    (subAlgo : ∀ (R : SortedSubset d n), TimeM ℕ (List (Fin R.size × Fin R.size)))
    (C_sub : ℕ)
    (hsub_ok : ∀ b : Fin k,
      let globB := (partitionWithLocalView sub hsub.size_eq k grp).ret.2[b.1]'(by
        rw [partitionWithLocalView_size_snd]; exact b.2)
      globB.size ≠ 0 →
      ∀ hvalid : IsValidSortedSubset I hn pen globB,
      let r := subAlgo globB
      r.time ≤ C_sub * globB.size ∧
      r.ret.length ≤ globB.size ∧
      IsNodupLocalEdges r.ret ∧
      edgesOfLocalList I hn globB hvalid.size_eq r.ret ⊆
        edgeSet (globB.toFinset I hn) I.cl) :
    let partRes := partitionWithLocalView sub hsub.size_eq k grp
    let res := solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo
    res.time ≤ (C_sub + 1) * sub.size ∧
    res.ret.length ≤ sub.size ∧
    IsNodupLocalEdges res.ret ∧
    ∀ e : Sym2 (LpPoint d p),
      e ∈ edgesOfLocalList I hn sub hsub.size_eq res.ret ↔
        ∃ b : Fin k,
          let globB := partRes.ret.2[b.1]'(by rw [partitionWithLocalView_size_snd]; exact b.2)
          ∃ (_ : globB.size ≠ 0) (hvalid : IsValidSortedSubset I hn pen globB),
            e ∈ edgesOfLocalList I hn globB hvalid.size_eq (subAlgo globB).ret := by
  classical
  let partRes := partitionWithLocalView sub hsub.size_eq k grp
  let locParts := partRes.ret.1
  let globParts := partRes.ret.2
  have hps := partitionWithLocalView_spec I hn pen sub hsub k grp
  have hloc_sz : locParts.size = k := partitionWithLocalView_size_fst sub hsub.size_eq k grp
  have hglob_sz : globParts.size = k := partitionWithLocalView_size_snd sub hsub.size_eq k grp
  have hsum_sz : (∑ b : Fin k, (globParts[b.1]'(by omega)).size) = sub.size := hps.2.2
  have hmain : ∀ fuel idx acc, k - idx ≤ fuel →
      IsNodupLocalEdges acc →
      (∀ e ∈ acc, (grp e.1).1 < idx ∧ (grp e.2).1 < idx) →
      let res := solveBuckets.go hm locParts globParts subAlgo idx acc
      res.time ≤ (C_sub + 1) * (∑ b : Fin k,
        if idx ≤ b.1 then (globParts[b.1]'(by omega)).size else 0) ∧
      res.ret.length ≤ acc.length + (∑ b : Fin k,
        if idx ≤ b.1 then (globParts[b.1]'(by omega)).size else 0) ∧
      IsNodupLocalEdges res.ret ∧
      (∀ e : Sym2 (LpPoint d p),
        e ∈ edgesOfLocalList I hn sub hsub.size_eq res.ret ↔
          e ∈ edgesOfLocalList I hn sub hsub.size_eq acc ∨
          ∃ b : Fin k, idx ≤ b.1 ∧ (globParts[b.1]'(by omega)).size ≠ 0 ∧
            ∃ hvalid : IsValidSortedSubset I hn pen (globParts[b.1]'(by omega)),
              e ∈ edgesOfLocalList I hn (globParts[b.1]'(by omega))
                hvalid.size_eq (subAlgo (globParts[b.1]'(by omega))).ret) := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx acc hle hnd hgrp
      have hge : ¬(idx < locParts.size) := by omega
      rw [solveBuckets.go, dite_eq_right hge]
      refine ⟨by simp, by simp, hnd, fun e => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨b, hb, _⟩)
        · exact h
        · omega
    | succ fuel ih =>
      intro idx acc hle hnd hgrp
      by_cases hlt : idx < locParts.size
      · have hidx_k : idx < k := by omega
        let b : Fin k := ⟨idx, hidx_k⟩
        let locB := locParts[b.1]'(by omega)
        let globB := globParts[b.1]'(by omega)
        have hget_glob : globParts.getD idx (emptySortedSubset d n) = globB := by
          simp [Array.getD, hglob_sz, hidx_k, globB, b]
        obtain ⟨hglob_valid, hloc_pts_sz, hgsz_eq, hpt_b, hgrp_b, _⟩ := hps.2.1 b
        have hloc_pts_sz' : locB.pts.size = locB.size := hloc_pts_sz
        have hgsz_eq' : globB.size = locB.size := hgsz_eq
        have hpt_eq : ∀ u : Fin globB.size,
            localPt I hn globB hglob_valid.size_eq u =
              localPt I hn sub hsub.size_eq (locB.pts.getD u.1 ⟨0, hm⟩) := by
          intro u
          have hu_lt : u.1 < locB.pts.size := by omega
          have hget_u : locB.pts.getD u.1 ⟨0, hm⟩ = locB.pts[u.1]'hu_lt := by
            simp [Array.getD, hu_lt]
          rw [hget_u]
          exact hpt_b u
        have hgrp_u : ∀ u : Fin globB.size, grp (locB.pts.getD u.1 ⟨0, hm⟩) = b := by
          intro u
          have hu_lt : u.1 < locB.pts.size := by omega
          have hget_u : locB.pts.getD u.1 ⟨0, hm⟩ = locB.pts[u.1]'hu_lt := by
            simp [Array.getD, hu_lt]
          rw [hget_u]
          exact hgrp_b u
        let edgesRes : TimeM ℕ (List (Fin globB.size × Fin globB.size)) :=
          if globB.size = 0 then pure [] else subAlgo globB
        let lifted : List (Fin sub.size × Fin sub.size) :=
          edgesRes.ret.map fun e => (locB.pts.getD e.1.1 ⟨0, hm⟩, locB.pts.getD e.2.1 ⟨0, hm⟩)
        have hstep_time : edgesRes.time + edgesRes.ret.length ≤ (C_sub + 1) * globB.size := by
          by_cases h0 : globB.size = 0
          · simp [edgesRes, h0]
          · simp only [edgesRes, ite_eq_right h0]
            have hok := hsub_ok b h0 hglob_valid
            have h1 : (subAlgo globB).time ≤ C_sub * globB.size := hok.1
            have h2 : (subAlgo globB).ret.length ≤ globB.size := hok.2.1
            have h3 : C_sub * globB.size + globB.size = (C_sub + 1) * globB.size := by ring
            omega
        have hlifted_len : lifted.length ≤ globB.size := by
          simp only [lifted, List.length_map]
          by_cases h0 : globB.size = 0
          · simp [edgesRes, h0]
          · simp only [edgesRes, ite_eq_right h0]
            exact (hsub_ok b h0 hglob_valid).2.1
        have hlocB_inj : Function.Injective (fun u : Fin globB.size =>
            locB.pts.getD u.1 ⟨0, hm⟩) := by
          intro u v huv
          dsimp only at huv
          have hpt : localPt I hn globB hglob_valid.size_eq u =
              localPt I hn globB hglob_valid.size_eq v := by
            rw [hpt_eq u, hpt_eq v, huv]
          exact localPt_injective hglob_valid hpt
        have hlifted_nd : IsNodupLocalEdges lifted := by
          rw [isNodupLocalEdges_iff]
          have hcomp : (lifted.map fun e => s(e.1, e.2)) =
              (edgesRes.ret.map fun e => s(e.1, e.2)).map
                (Sym2.map fun u : Fin globB.size => locB.pts.getD u.1 ⟨0, hm⟩) := by
            simp [lifted, List.map_map, Function.comp_def]
          rw [hcomp]
          have hnd_e : (edgesRes.ret.map fun e => s(e.1, e.2)).Nodup := by
            by_cases h0 : globB.size = 0
            · simp [edgesRes, h0]
            · simp only [edgesRes, ite_eq_right h0]
              exact (hsub_ok b h0 hglob_valid).2.2.1
          exact hnd_e.map (Sym2.map.injective hlocB_inj)
        have hlifted_grp : ∀ e ∈ lifted, (grp e.1).1 = idx ∧ (grp e.2).1 = idx := by
          intro e he
          simp only [lifted, List.mem_map] at he
          obtain ⟨uv, _, rfl⟩ := he
          exact ⟨by rw [hgrp_u uv.1], by rw [hgrp_u uv.2]⟩
        have hacc'_nd : IsNodupLocalEdges (lifted ++ acc) := by
          rw [isNodupLocalEdges_iff, List.map_append, List.nodup_append]
          refine ⟨hlifted_nd, hnd, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_map] at hx hy
          obtain ⟨e₁, he₁, rfl⟩ := hx
          obtain ⟨e₂, he₂, rfl⟩ := hy
          have h1 := (hlifted_grp e₁ he₁).1
          have h2 := hgrp e₂ he₂
          have hmem : e₁.1 ∈ s(e₂.1, e₂.2) := by rw [← hxy]; exact Sym2.mem_mk_left _ _
          rw [Sym2.mem_iff] at hmem
          rcases hmem with heq | heq <;> rw [heq] at h1 <;> omega
        have hacc'_grp : ∀ e ∈ lifted ++ acc, (grp e.1).1 < idx + 1 ∧ (grp e.2).1 < idx + 1 := by
          intro e he
          rw [List.mem_append] at he
          rcases he with h1 | h2
          · have := hlifted_grp e h1; omega
          · have := hgrp e h2; omega
        have hih := ih (idx + 1) (lifted ++ acc) (by omega) hacc'_nd hacc'_grp
        have hsum_split : (∑ b' : Fin k,
            if idx ≤ b'.1 then (globParts[b'.1]'(by omega)).size else 0) =
            globB.size + (∑ b' : Fin k,
              if idx + 1 ≤ b'.1 then (globParts[b'.1]'(by omega)).size else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hb_term : (if idx ≤ b.1 then (globParts[b.1]'(by omega)).size else 0) =
              globB.size := by
            simp [b, globB]
          rw [hb_term]
          congr 1
          have hb_zero : (if idx + 1 ≤ b.1 then (globParts[b.1]'(by omega)).size else 0) = 0 := by
            simp [b]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb_zero, zero_add]
          refine Finset.sum_congr rfl fun b' hb' => ?_
          have hne : b'.1 ≠ idx := fun h => (Finset.mem_erase.mp hb').1 (Fin.ext h)
          by_cases h1 : idx ≤ b'.1
          · have h2 : idx + 1 ≤ b'.1 := by omega
            simp [h1, h2]
          · have h2 : ¬(idx + 1 ≤ b'.1) := by omega
            simp [h1, h2]
        have hgo_eq : solveBuckets.go hm locParts globParts subAlgo idx acc =
            (do
              let edgesB ← edgesRes
              TimeM.tick edgesB.length
              let lifted' : List (Fin sub.size × Fin sub.size) :=
                edgesB.map fun e => (locB.pts.getD e.1.1 ⟨0, hm⟩, locB.pts.getD e.2.1 ⟨0, hm⟩)
              solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted' ++ acc)) := by
          rw [solveBuckets.go, dite_eq_left hlt]
          have hsub_eq : ∀ (g : SortedSubset d n), g = globB →
              (do
                let edgesB : List (Fin g.size × Fin g.size) ←
                  if g.size = 0 then pure [] else subAlgo g
                TimeM.tick edgesB.length
                let lifted' : List (Fin sub.size × Fin sub.size) :=
                  edgesB.map fun (e : Fin g.size × Fin g.size) =>
                    ((locParts[idx]'hlt).pts.getD e.1.1 ⟨0, hm⟩,
                     (locParts[idx]'hlt).pts.getD e.2.1 ⟨0, hm⟩)
                solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted' ++ acc)) =
              (do
                let edgesB : List (Fin globB.size × Fin globB.size) ← edgesRes
                TimeM.tick edgesB.length
                let lifted' : List (Fin sub.size × Fin sub.size) :=
                  edgesB.map fun (e : Fin globB.size × Fin globB.size) =>
                    (locB.pts.getD e.1.1 ⟨0, hm⟩, locB.pts.getD e.2.1 ⟨0, hm⟩)
                solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted' ++ acc)) := by
            rintro _ rfl
            by_cases h0 : globB.size = 0 <;> simp [h0, edgesRes, locB, b]
          exact hsub_eq _ hget_glob
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hgo_eq, TimeM.time_bind, TimeM.time_bind, TimeM.time_tick, hsum_split, Nat.mul_add]
          have h1 : (solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted ++ acc)).time ≤
              (C_sub + 1) * ∑ b' : Fin k,
                if idx + 1 ≤ b'.1 then (globParts[b'.1]'(by omega)).size else 0 := hih.1
          change edgesRes.time + (edgesRes.ret.length +
            (solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted ++ acc)).time) ≤ _
          omega
        · rw [hgo_eq, TimeM.ret_bind, TimeM.ret_bind, hsum_split]
          have h2 : (solveBuckets.go hm locParts globParts subAlgo (idx + 1)
              (lifted ++ acc)).ret.length ≤
              (lifted ++ acc).length + ∑ b' : Fin k,
                if idx + 1 ≤ b'.1 then (globParts[b'.1]'(by omega)).size else 0 := hih.2.1
          simp only [List.length_append] at h2
          change (solveBuckets.go hm locParts globParts subAlgo (idx + 1)
            (lifted ++ acc)).ret.length ≤ _
          omega
        · rw [hgo_eq, TimeM.ret_bind, TimeM.ret_bind]
          exact hih.2.2.1
        · intro e
          rw [hgo_eq, TimeM.ret_bind, TimeM.ret_bind]
          change e ∈ edgesOfLocalList I hn sub hsub.size_eq
              (solveBuckets.go hm locParts globParts subAlgo (idx + 1) (lifted ++ acc)).ret ↔ _
          rw [hih.2.2.2 e]
          have hlift_edges : ∀ e' : Sym2 (LpPoint d p),
              e' ∈ edgesOfLocalList I hn sub hsub.size_eq lifted ↔
                globB.size ≠ 0 ∧
                e' ∈ edgesOfLocalList I hn globB hglob_valid.size_eq (subAlgo globB).ret := by
            intro e'
            rw [mem_edgesOfLocalList_iff, mem_edgesOfLocalList_iff]
            by_cases h0 : globB.size = 0
            · simp [lifted, edgesRes, h0]
            · simp only [lifted, edgesRes, ite_eq_right h0, h0, ne_eq, not_false_eq_true, true_and,
                List.mem_map, Prod.exists]
              constructor
              · rintro ⟨a, c, ⟨u, v, huv, heq⟩, rfl⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨u, v, huv, by rw [hpt_eq u, hpt_eq v]⟩
              · rintro ⟨u, v, huv, rfl⟩
                exact ⟨locB.pts.getD u.1 ⟨0, hm⟩, locB.pts.getD v.1 ⟨0, hm⟩,
                  ⟨u, v, huv, rfl⟩, by rw [hpt_eq u, hpt_eq v]⟩
          have happ : ∀ e' : Sym2 (LpPoint d p),
              e' ∈ edgesOfLocalList I hn sub hsub.size_eq (lifted ++ acc) ↔
                e' ∈ edgesOfLocalList I hn sub hsub.size_eq lifted ∨
                e' ∈ edgesOfLocalList I hn sub hsub.size_eq acc := by
            intro e'
            simp only [mem_edgesOfLocalList_iff, List.mem_append]
            constructor
            · rintro ⟨uv, h1 | h2, rfl⟩
              · exact Or.inl ⟨uv, h1, rfl⟩
              · exact Or.inr ⟨uv, h2, rfl⟩
            · rintro (⟨uv, h1, rfl⟩ | ⟨uv, h2, rfl⟩)
              · exact ⟨uv, Or.inl h1, rfl⟩
              · exact ⟨uv, Or.inr h2, rfl⟩
          rw [happ e, hlift_edges e]
          constructor
          · rintro ((⟨h0, he⟩ | hacc) | ⟨b', hb', h0', hv', he'⟩)
            · exact Or.inr ⟨b, le_rfl, h0, hglob_valid, he⟩
            · exact Or.inl hacc
            · exact Or.inr ⟨b', by omega, h0', hv', he'⟩
          · rintro (hacc | ⟨b', hb', h0', hv', he'⟩)
            · exact Or.inl (Or.inr hacc)
            · rcases eq_or_lt_of_le hb' with heq | hlt'
              · have hb'eq : b' = b := Fin.ext heq.symm
                have hmatch : ∀ (x : Fin k), x = b →
                    (globParts[x.1]'(by omega)).size ≠ 0 →
                    (hv : IsValidSortedSubset I hn pen (globParts[x.1]'(by omega))) →
                    e ∈ edgesOfLocalList I hn (globParts[x.1]'(by omega)) hv.size_eq
                      (subAlgo (globParts[x.1]'(by omega))).ret →
                    globB.size ≠ 0 ∧
                    e ∈ edgesOfLocalList I hn globB hglob_valid.size_eq (subAlgo globB).ret := by
                  rintro _ rfl h0 hv he
                  exact ⟨h0, he⟩
                exact Or.inl (Or.inl (hmatch b' hb'eq h0' hv' he'))
              · exact Or.inr ⟨b', by omega, h0', hv', he'⟩
      · rw [solveBuckets.go, dite_eq_right hlt]
        refine ⟨by simp, by simp, hnd, fun e => ?_⟩
        constructor
        · exact Or.inl
        · rintro (h | ⟨b, hb, _⟩)
          · exact h
          · omega
  have hres := hmain k 0 [] (by omega) (by simp [isNodupLocalEdges_iff]) (fun _ h => by cases h)
  have hzero_sum : (∑ b : Fin k, if 0 ≤ b.1 then (globParts[b.1]'(by omega)).size else 0) =
      sub.size := by
    simpa using hsum_sz
  refine ⟨?_, ?_, hres.2.2.1, fun e => ?_⟩
  · have h1 := hres.1
    rw [hzero_sum] at h1
    exact h1
  · have h2 := hres.2.1
    rw [hzero_sum, List.length_nil, zero_add] at h2
    exact h2
  · change e ∈ edgesOfLocalList I hn sub hsub.size_eq
      (solveBuckets.go hm locParts globParts subAlgo 0 []).ret ↔ _
    rw [hres.2.2.2 e]
    have hempty : e ∉ edgesOfLocalList I hn sub hsub.size_eq [] := by
      simp [mem_edgesOfLocalList_iff]
    simp only [hempty, false_or, Nat.zero_le, true_and]
    constructor
    · rintro ⟨b, h0, hv, he⟩; exact ⟨b, h0, hv, he⟩
    · rintro ⟨b, h0, hv, he⟩; exact ⟨b, h0, hv, he⟩

/-- Evaluate a nonempty list of candidate `(solution, cost)` computations in `TimeM ℕ` and return
the candidate achieving minimum cost, charging `1` tick per comparison. -/
public noncomputable def pickMinCandidate {α β : Type*} (eval : α → TimeM ℕ (β × ℝ)) :
    (xs : List α) → xs ≠ [] → TimeM ℕ (β × ℝ)
  | [x], _ => eval x
  | x :: y :: rest, _ => do
    let r1 ← eval x
    let r2 ← pickMinCandidate eval (y :: rest) (List.cons_ne_nil y rest)
    TimeM.tick 1
    if r1.2 ≤ r2.2 then pure r1 else pure r2

/-- Correctness and time bound for `pickMinCandidate`. -/
theorem pickMinCandidate_spec {α β : Type*} (eval : α → TimeM ℕ (β × ℝ))
    (xs : List α) (hne : xs ≠ []) (T : ℕ) (hT : ∀ x ∈ xs, (eval x).time ≤ T) :
    let res := pickMinCandidate eval xs hne
    res.time ≤ xs.length * (T + 1) ∧
    (∃ x ∈ xs, res.ret = (eval x).ret) ∧
    (∀ x ∈ xs, res.ret.2 ≤ (eval x).ret.2) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil =>
      refine ⟨?_, ⟨x, by simp, rfl⟩, fun y hy => ?_⟩
      · simp only [pickMinCandidate, List.length_singleton, one_mul]
        have := hT x (by simp)
        omega
      · simp only [List.mem_singleton] at hy
        subst hy
        exact le_rfl
    | cons y tl =>
      have hne' : y :: tl ≠ [] := List.cons_ne_nil y tl
      have hih := ih hne' (fun z hz => hT z (List.mem_cons_of_mem x hz))
      have hxT : (eval x).time ≤ T := hT x (List.mem_cons_self ..)
      simp only [pickMinCandidate, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : (pickMinCandidate eval (y :: tl) hne').time ≤ (tl.length + 1) * (T + 1) := by
          simpa [List.length_cons] using hih.1
        have h2 : (if (eval x).ret.2 ≤ (pickMinCandidate eval (y :: tl) hne').ret.2
            then (pure (eval x).ret : TimeM ℕ (β × ℝ))
            else pure (pickMinCandidate eval (y :: tl) hne').ret).time = 0 := by
          split_ifs <;> rfl
        rw [h2, add_zero]
        simp only [List.length_cons]
        have h3 : (tl.length + 1 + 1) * (T + 1) = (T + 1) + (tl.length + 1) * (T + 1) := by ring
        omega
      · by_cases hle : (eval x).ret.2 ≤ (pickMinCandidate eval (y :: tl) hne').ret.2
        · refine ⟨x, List.mem_cons_self .., ?_⟩
          simp only [ite_eq_left hle, TimeM.ret_pure]
        · obtain ⟨z, hz, hz_eq⟩ := hih.2.1
          refine ⟨z, List.mem_cons_of_mem x hz, ?_⟩
          rw [ite_eq_right hle]
          exact hz_eq
      · intro z hz
        rw [List.mem_cons] at hz
        by_cases hle : (eval x).ret.2 ≤ (pickMinCandidate eval (y :: tl) hne').ret.2
        · simp only [ite_eq_left hle, TimeM.ret_pure]
          rcases hz with rfl | hzt
          · exact le_rfl
          · exact hle.trans (hih.2.2 z hzt)
        · simp only [ite_eq_right hle, TimeM.ret_pure]
          rcases hz with rfl | hzt
          · exact le_of_not_ge hle
          · exact hih.2.2 z hzt

end PartitionAndSolve

end Papers.arxiv_2402_15837
