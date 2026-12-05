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
public import Papers.arxiv_2402_15837.SortedSubset
import Mathlib.Tactic.Ring

/-!
# Linear-Time Multi-Coordinate Bucket Refinement

Given `d` coordinate-sorted lists of local point indices `Fin m` and coordinate-monotone integer
cell keys `Fin d → Fin m → ℤ`, `refineByCoords` partitions `Fin m` by exact `d`-tuple key equality
in `≤ 4 * d * m` ticks via repeated `scatterList` and monotonic bucket scanning.

## Main definitions

- `refineByCoords`: `O(d · m)` multi-coordinate radix/bucket grouping into `k ≤ m` dense groups.

## Main results

- `refineByCoords_size`, `refineByCoords_spec`: time bound `≤ 4 * d * m`, dense group range
  `0 < k ≤ m`, and exact key-tuple equivalence.

## References

- S. Bandyapadhyay, J. Xue, *An $O(n \log n)$-Time Approximation Scheme for Geometric Many-to-Many
  Matching*, arXiv:2402.15837, Section 3.2 (`main.tex:502-521`).
-/

public section

namespace Papers.arxiv_2402_15837

open Cslib.Algorithms.Lean

/-- Scan a single sorted list `xs : List (Fin m)` assigning consecutive group IDs starting at
`nextId`, returning the updated `(nextId', grpArr')`. -/
private def scanBucket {m : ℕ} (key : Fin m → ℤ) :
    List (Fin m) → ℕ → Array ℕ → ℕ × Array ℕ
  | [], nextId, arr => (nextId, arr)
  | hd :: tl, nextId, arr =>
    let rec go : List (Fin m) → ℤ → ℕ → Array ℕ → ℕ × Array ℕ
      | [], _, cur, a => (cur + 1, a)
      | u :: rest, lastK, cur, a =>
        let cur' := if key u = lastK then cur else cur + 1
        go rest (key u) cur' (a.setIfInBounds u.1 cur')
    go tl (key hd) nextId (arr.setIfInBounds hd.1 nextId)

private theorem scanBucket_go_size {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (lastK : ℤ) (cur : ℕ) (arr : Array ℕ) :
    (scanBucket.go key xs lastK cur arr).2.size = arr.size := by
  induction xs generalizing lastK cur arr with
  | nil => rfl
  | cons u rest ih =>
    simp only [scanBucket.go]
    rw [ih]
    simp

private theorem scanBucket_size {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (nextId : ℕ) (arr : Array ℕ) :
    (scanBucket key xs nextId arr).2.size = arr.size := by
  cases xs with
  | nil => rfl
  | cons hd tl =>
    simp only [scanBucket, scanBucket_go_size]
    simp

private theorem scanBucket_go_not_mem {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (lastK : ℤ) (cur : ℕ) (arr : Array ℕ) (hsz : arr.size = m) (u : Fin m) (hu : u ∉ xs) :
    (scanBucket.go key xs lastK cur arr).2[u.1]'(by rw [scanBucket_go_size, hsz]; exact u.2) =
      arr[u.1]'(by omega) := by
  induction xs generalizing lastK cur arr with
  | nil => rfl
  | cons v rest ih =>
    rw [List.mem_cons, not_or] at hu
    have hne : v.1 ≠ u.1 := fun h => hu.1 (Fin.ext h.symm)
    simp only [scanBucket.go]
    rw [ih _ _ _ (by simp [hsz]) hu.2, Array.getElem_setIfInBounds (by omega)]
    simp [hne]

private theorem scanBucket_go_spec {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (hnd : xs.Nodup) (hmono : xs.Pairwise fun a b => key a ≤ key b)
    (lastK : ℤ) (hlast : ∀ u ∈ xs, lastK ≤ key u) (cur : ℕ) (arr : Array ℕ) (hsz : arr.size = m) :
    let res := scanBucket.go key xs lastK cur arr
    cur < res.1 ∧
    res.1 ≤ cur + 1 + xs.length ∧
    (∀ u ∈ xs, cur ≤ res.2[u.1]'(by rw [scanBucket_go_size, hsz]; exact u.2) ∧
      res.2[u.1]'(by rw [scanBucket_go_size, hsz]; exact u.2) < res.1) ∧
    (∀ u ∈ xs, res.2[u.1]'(by rw [scanBucket_go_size, hsz]; exact u.2) = cur ↔ key u = lastK) ∧
    (∀ u ∈ xs, ∀ v ∈ xs,
      res.2[u.1]'(by rw [scanBucket_go_size, hsz]; exact u.2) =
      res.2[v.1]'(by rw [scanBucket_go_size, hsz]; exact v.2) ↔ key u = key v) := by
  induction xs generalizing lastK cur arr with
  | nil =>
    refine ⟨by simp [scanBucket.go], by simp [scanBucket.go], (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hmono
    let cur' := if key x = lastK then cur else cur + 1
    let arr' := arr.setIfInBounds x.1 cur'
    have harr'_sz : arr'.size = m := by simp [arr', hsz]
    have hih := ih hnd.2 hmono.2 (key x) hmono.1 cur' arr' harr'_sz
    have hx_val : (scanBucket.go key (x :: rest) lastK cur arr).2[x.1]'(by
        rw [scanBucket_go_size, hsz]; exact x.2) = cur' := by
      change (scanBucket.go key rest (key x) cur' arr').2[x.1]'(by
        rw [scanBucket_go_size, harr'_sz]; exact x.2) = cur'
      rw [scanBucket_go_not_mem key rest (key x) cur' arr' harr'_sz x hnd.1]
      simp only [arr']
      rw [Array.getElem_setIfInBounds (by omega)]
      simp
    have hcur_le : cur ≤ cur' := by simp only [cur']; split_ifs <;> omega
    have hcur'_le : cur' ≤ cur + 1 := by simp only [cur']; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change cur < (scanBucket.go key rest (key x) cur' arr').1
      have := hih.1; omega
    · change (scanBucket.go key rest (key x) cur' arr').1 ≤ cur + 1 + (x :: rest).length
      simp only [List.length_cons]
      have := hih.2.1; omega
    · intro u hu
      rw [List.mem_cons] at hu
      rcases hu with rfl | hurest
      · rw [hx_val]; exact ⟨hcur_le, hih.1⟩
      · have h := hih.2.2.1 u hurest
        exact ⟨hcur_le.trans h.1, h.2⟩
    · intro u hu
      rw [List.mem_cons] at hu
      rcases hu with rfl | hurest
      · rw [hx_val]
        simp only [cur']
        by_cases hkx : key u = lastK <;> simp [hkx]
      · have h1 := hih.2.2.1 u hurest
        have h2 := hih.2.2.2.1 u hurest
        have hkx_ge : lastK ≤ key x := hlast x (List.mem_cons_self ..)
        have hku_ge : key x ≤ key u := hmono.1 u hurest
        by_cases hkx : key x = lastK
        · have hcur'_eq : cur' = cur := by simp [cur', hkx]
          constructor
          · intro h; exact (h2.mp (h.trans hcur'_eq.symm)).trans hkx
          · intro h; exact (h2.mpr (h.trans hkx.symm)).trans hcur'_eq
        · have hcur'_eq : cur' = cur + 1 := by simp [cur', hkx]
          constructor
          · intro heq
            have h1' : cur' ≤ (scanBucket.go key (x :: rest) lastK cur arr).2[u.1]'(by
                rw [scanBucket_go_size, hsz]; exact u.2) := h1.1
            omega
          · intro hku; omega
    · intro u hu v hv
      rw [List.mem_cons] at hu hv
      rcases hu with rfl | hurest <;> rcases hv with rfl | hvrest
      · simp
      · rw [hx_val, eq_comm]
        exact (hih.2.2.2.1 v hvrest).trans eq_comm
      · rw [hx_val]
        exact hih.2.2.2.1 u hurest
      · exact hih.2.2.2.2 u hurest v hvrest

private theorem scanBucket_spec {m : ℕ} (key : Fin m → ℤ) (xs : List (Fin m))
    (hnd : xs.Nodup) (hmono : xs.Pairwise fun a b => key a ≤ key b)
    (nextId : ℕ) (arr : Array ℕ) (hsz : arr.size = m) :
    let res := scanBucket key xs nextId arr
    nextId ≤ res.1 ∧
    res.1 ≤ nextId + xs.length ∧
    (∀ u ∉ xs, res.2[u.1]'(by rw [scanBucket_size, hsz]; exact u.2) = arr[u.1]'(by omega)) ∧
    (∀ u ∈ xs, nextId ≤ res.2[u.1]'(by rw [scanBucket_size, hsz]; exact u.2) ∧
      res.2[u.1]'(by rw [scanBucket_size, hsz]; exact u.2) < res.1) ∧
    (∀ u ∈ xs, ∀ v ∈ xs,
      res.2[u.1]'(by rw [scanBucket_size, hsz]; exact u.2) =
      res.2[v.1]'(by rw [scanBucket_size, hsz]; exact v.2) ↔ key u = key v) := by
  cases xs with
  | nil =>
    refine ⟨le_rfl, by simp [scanBucket], fun _ _ => rfl, (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
  | cons hd tl =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hmono
    let arr1 := arr.setIfInBounds hd.1 nextId
    have harr1_sz : arr1.size = m := by simp [arr1, hsz]
    have hgo := scanBucket_go_spec key tl hnd.2 hmono.2 (key hd) hmono.1 nextId arr1 harr1_sz
    have hhd_val : (scanBucket.go key tl (key hd) nextId arr1).2[hd.1]'(by
        rw [scanBucket_go_size, harr1_sz]; exact hd.2) = nextId := by
      rw [scanBucket_go_not_mem key tl (key hd) nextId arr1 harr1_sz hd hnd.1]
      simp only [arr1]
      rw [Array.getElem_setIfInBounds (by omega)]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change nextId ≤ (scanBucket.go key tl (key hd) nextId arr1).1
      exact hgo.1.le
    · change (scanBucket.go key tl (key hd) nextId arr1).1 ≤ nextId + (hd :: tl).length
      simp only [List.length_cons]
      have := hgo.2.1; omega
    · intro u hu
      rw [List.mem_cons, not_or] at hu
      have hne : hd.1 ≠ u.1 := fun h => hu.1 (Fin.ext h.symm)
      simp only [scanBucket]
      rw [scanBucket_go_not_mem key tl (key hd) nextId arr1 harr1_sz u hu.2]
      simp only [arr1]
      rw [Array.getElem_setIfInBounds (by omega)]
      simp [hne]
    · intro u hu
      simp only [scanBucket]
      rw [List.mem_cons] at hu
      rcases hu with rfl | hutl
      · rw [hhd_val]; exact ⟨le_rfl, hgo.1⟩
      · exact hgo.2.2.1 u hutl
    · intro u hu v hv
      simp only [scanBucket]
      rw [List.mem_cons] at hu hv
      rcases hu with rfl | hutl <;> rcases hv with rfl | hvtl
      · simp
      · rw [hhd_val, eq_comm, hgo.2.2.2.1 v hvtl, eq_comm]
      · rw [hhd_val, hgo.2.2.2.1 u hutl]
      · exact hgo.2.2.2.2 u hutl v hvtl

/-- One coordinate-refinement step: scatter `byCoord j` into `k` buckets and scan each bucket
monotonically to refine `(k, grp)` by `key : Fin m → ℤ`, in `2 * (k + m)` ticks. -/
private def refineOneCoord {m : ℕ} (k : ℕ) (grp : Fin m → Fin k)
    (sortedList : List (Fin m)) (key : Fin m → ℤ) : TimeM ℕ (ℕ × Array ℕ) := do
  let buckets ← scatterList grp id sortedList
  TimeM.tick (k + m)
  let init : ℕ × Array ℕ := (0, Array.replicate m 0)
  let res := (List.finRange k).foldl (fun (st : ℕ × Array ℕ) (b : Fin k) =>
    scanBucket key (buckets.getD b.1 []) st.1 st.2) init
  pure res

private theorem foldl_scanBucket_size {m k : ℕ} (key : Fin m → ℤ)
    (buckets : Array (List (Fin m))) (bs : List (Fin k)) (st : ℕ × Array ℕ) :
    (bs.foldl (fun s b => scanBucket key (buckets.getD b.1 []) s.1 s.2) st).2.size = st.2.size := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rw [ih, scanBucket_size]

private theorem foldl_scanBucket_spec {m k : ℕ} (key : Fin m → ℤ)
    (buckets : Array (List (Fin m))) (hbk_sz : buckets.size = k)
    (grp : Fin m → Fin k)
    (hbk_mem : ∀ b : Fin k, ∀ u : Fin m, u ∈ buckets[b.1]'(by omega) ↔ grp u = b)
    (hbk_nd : ∀ b : Fin k, (buckets[b.1]'(by omega)).Nodup)
    (hbk_mono : ∀ b : Fin k, (buckets[b.1]'(by omega)).Pairwise fun a c => key a ≤ key c)
    (bs : List (Fin k)) (hbs_nd : bs.Nodup) (nextId : ℕ) (arr : Array ℕ) (hsz : arr.size = m) :
    let res := bs.foldl (fun s b => scanBucket key (buckets.getD b.1 []) s.1 s.2) (nextId, arr)
    nextId ≤ res.1 ∧
    res.1 ≤ nextId + (bs.map fun b => (buckets[b.1]'(by omega)).length).sum ∧
    (∀ u : Fin m, grp u ∉ bs →
      res.2[u.1]'(by rw [foldl_scanBucket_size, hsz]; exact u.2) = arr[u.1]'(by omega)) ∧
    (∀ u : Fin m, grp u ∈ bs →
      nextId ≤ res.2[u.1]'(by rw [foldl_scanBucket_size, hsz]; exact u.2) ∧
      res.2[u.1]'(by rw [foldl_scanBucket_size, hsz]; exact u.2) < res.1) ∧
    (∀ u v : Fin m, grp u ∈ bs → grp v ∈ bs →
      (res.2[u.1]'(by rw [foldl_scanBucket_size, hsz]; exact u.2) =
       res.2[v.1]'(by rw [foldl_scanBucket_size, hsz]; exact v.2) ↔
        grp u = grp v ∧ key u = key v)) := by
  induction bs generalizing nextId arr with
  | nil =>
    refine ⟨le_rfl, by simp, fun _ _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons b rest ih =>
    rw [List.nodup_cons] at hbs_nd
    have hget_b : buckets.getD b.1 [] = buckets[b.1]'(by omega) := by simp [Array.getD, hbk_sz]
    let st1 := scanBucket key (buckets[b.1]'(by omega)) nextId arr
    have hst1_sz : st1.2.size = m := by rw [scanBucket_size, hsz]
    have hsb := scanBucket_spec key (buckets[b.1]'(by omega)) (hbk_nd b) (hbk_mono b)
      nextId arr hsz
    have hih := ih hbs_nd.2 st1.1 st1.2 hst1_sz
    have hfold_eq : (b :: rest).foldl (fun s b' => scanBucket key (buckets.getD b'.1 []) s.1 s.2)
        (nextId, arr) =
        rest.foldl (fun s b' => scanBucket key (buckets.getD b'.1 []) s.1 s.2) (st1.1, st1.2) := by
      simp only [List.foldl_cons, hget_b, st1]
    have hEq_snd : ∀ x : Fin m,
        ((b :: rest).foldl (fun s b' => scanBucket key (buckets.getD b'.1 []) s.1 s.2)
          (nextId, arr)).2[x.1]'(by rw [foldl_scanBucket_size, hsz]; exact x.2) =
        (rest.foldl (fun s b' => scanBucket key (buckets.getD b'.1 []) s.1 s.2)
          (st1.1, st1.2)).2[x.1]'(by rw [foldl_scanBucket_size, hst1_sz]; exact x.2) := fun x => by
      have : ∀ (a c : Array ℕ) (h : a = c) (ha : x.1 < a.size) (hc : x.1 < c.size),
          a[x.1]'ha = c[x.1]'hc := fun _ _ h _ _ => by subst h; rfl
      exact this _ _ (congrArg Prod.snd hfold_eq) _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hfold_eq]; exact hsb.1.trans hih.1
    · rw [hfold_eq]
      simp only [List.map_cons, List.sum_cons]
      have h1 : st1.1 ≤ nextId + (buckets[b.1]'(by omega)).length := hsb.2.1
      have h2 : (rest.foldl (fun s b' => scanBucket key (buckets.getD b'.1 []) s.1 s.2)
          (st1.1, st1.2)).1 ≤
          st1.1 + (rest.map fun b' => (buckets[b'.1]'(by omega)).length).sum := hih.2.1
      omega
    · intro u hu
      rw [List.mem_cons, not_or] at hu
      have hnotb : u ∉ buckets[b.1]'(by omega) := fun hm => hu.1 ((hbk_mem b u).mp hm)
      exact (hEq_snd u).trans ((hih.2.2.1 u hu.2).trans (hsb.2.2.1 u hnotb))
    · intro u hu
      rw [hEq_snd u, hfold_eq]
      rw [List.mem_cons] at hu
      rcases hu with hgb | hgr
      · have hnotrest : grp u ∉ rest := by rw [hgb]; exact hbs_nd.1
        rw [hih.2.2.1 u hnotrest]
        have hu_mem : u ∈ buckets[b.1]'(by omega) := (hbk_mem b u).mpr hgb
        have h1 : nextId ≤ st1.2[u.1]'(by omega) ∧ st1.2[u.1]'(by omega) < st1.1 :=
          hsb.2.2.2.1 u hu_mem
        have h2 : st1.1 ≤ (rest.foldl (fun s b' =>
            scanBucket key (buckets.getD b'.1 []) s.1 s.2) (st1.1, st1.2)).1 := hih.1
        exact ⟨h1.1, lt_of_lt_of_le h1.2 h2⟩
      · have h1 := hih.2.2.2.1 u hgr
        exact ⟨hsb.1.trans h1.1, h1.2⟩
    · intro u v hu hv
      rw [hEq_snd u, hEq_snd v]
      rw [List.mem_cons] at hu hv
      rcases hu with hub | hur <;> rcases hv with hvb | hvr
      · have hnotu : grp u ∉ rest := by rw [hub]; exact hbs_nd.1
        have hnotv : grp v ∉ rest := by rw [hvb]; exact hbs_nd.1
        rw [hih.2.2.1 u hnotu, hih.2.2.1 v hnotv]
        have hmu : u ∈ buckets[b.1]'(by omega) := (hbk_mem b u).mpr hub
        have hmv : v ∈ buckets[b.1]'(by omega) := (hbk_mem b v).mpr hvb
        rw [hsb.2.2.2.2 u hmu v hmv, hub, hvb]
        simp
      · have hnotu : grp u ∉ rest := by rw [hub]; exact hbs_nd.1
        rw [hih.2.2.1 u hnotu]
        have hmu : u ∈ buckets[b.1]'(by omega) := (hbk_mem b u).mpr hub
        have h1 : st1.2[u.1]'(by omega) < st1.1 := (hsb.2.2.2.1 u hmu).2
        have h2 : st1.1 ≤ (rest.foldl (fun s b' =>
            scanBucket key (buckets.getD b'.1 []) s.1 s.2)
            (st1.1, st1.2)).2[v.1]'(by rw [foldl_scanBucket_size, hst1_sz]; exact v.2) :=
          (hih.2.2.2.1 v hvr).1
        have hne_g : grp u ≠ grp v := fun h => hbs_nd.1 (hub ▸ h ▸ hvr)
        constructor
        · intro heq; omega
        · rintro ⟨hg, _⟩; exact absurd hg hne_g
      · have hnotv : grp v ∉ rest := by rw [hvb]; exact hbs_nd.1
        rw [hih.2.2.1 v hnotv]
        have hmv : v ∈ buckets[b.1]'(by omega) := (hbk_mem b v).mpr hvb
        have h1 : st1.2[v.1]'(by omega) < st1.1 := (hsb.2.2.2.1 v hmv).2
        have h2 : st1.1 ≤ (rest.foldl (fun s b' =>
            scanBucket key (buckets.getD b'.1 []) s.1 s.2)
            (st1.1, st1.2)).2[u.1]'(by rw [foldl_scanBucket_size, hst1_sz]; exact u.2) :=
          (hih.2.2.2.1 u hur).1
        have hne_g : grp u ≠ grp v := fun h => hbs_nd.1 (hvb ▸ h.symm ▸ hur)
        constructor
        · intro heq; omega
        · rintro ⟨hg, _⟩; exact absurd hg hne_g
      · exact hih.2.2.2.2 u v hur hvr

/-- Multi-coordinate linear-time grouping across dimensions `0 .. d - 1` using `scatterList`
and `scanBucket`, in at most `4 * d * m` ticks. -/
public def refineByCoords {d m : ℕ}
    (byCoord : Fin d → List (Fin m)) (coordKey : Fin d → Fin m → ℤ) :
    TimeM ℕ (ℕ × Array ℕ) := do
  let rec go (j : ℕ) (k : ℕ) (arr : Array ℕ) : TimeM ℕ (ℕ × Array ℕ) := do
    if hj : j < d then
      if hk0 : k = 0 then
        pure (0, arr)
      else
        let grpFn : Fin m → Fin k := fun u =>
          if hlt : arr.getD u.1 0 < k then ⟨arr.getD u.1 0, hlt⟩
          else ⟨0, Nat.pos_of_ne_zero hk0⟩
        let (k', arr') ← refineOneCoord k grpFn (byCoord ⟨j, hj⟩) (coordKey ⟨j, hj⟩)
        go (j + 1) k' arr'
    else
      pure (k, arr)
  termination_by d - j
  go 0 1 (Array.replicate m 0)

private theorem sum_filter_length_eq {m k : ℕ} (grp : Fin m → Fin k) (L : List (Fin m)) :
    ((List.finRange k).map fun b => (L.filter fun u => decide (grp u = b)).length).sum =
      L.length := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    have hstep : ∀ b : Fin k,
        ((x :: rest).filter fun u => decide (grp u = b)).length =
          (if grp x = b then 1 else 0) + (rest.filter fun u => decide (grp u = b)).length := by
      intro b
      by_cases h : grp x = b
      · simp [h, Nat.add_comm]
      · simp [h]
    have hsplit : ((List.finRange k).map fun b =>
          ((x :: rest).filter fun u => decide (grp u = b)).length).sum =
        ((List.finRange k).map fun b => if grp x = b then 1 else 0).sum +
        ((List.finRange k).map fun b => (rest.filter fun u => decide (grp u = b)).length).sum := by
      have hgen : ∀ (bs : List (Fin k)) (f g : Fin k → ℕ),
          (bs.map fun b => f b + g b).sum = (bs.map f).sum + (bs.map g).sum := by
        intro bs f g
        induction bs with
        | nil => simp
        | cons a tl ihb => simp only [List.map_cons, List.sum_cons, ihb]; omega
      simp only [hstep]
      exact hgen (List.finRange k) (fun b => if grp x = b then 1 else 0)
        (fun b => (rest.filter fun u => decide (grp u = b)).length)
    have hone : ((List.finRange k).map fun b => if grp x = b then 1 else 0).sum = 1 := by
      rw [← List.sum_toFinset _ (List.nodup_finRange k)]
      have htf : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by
        ext b; simp
      rw [htf, Finset.sum_ite_eq Finset.univ (grp x)]
      simp
    rw [hsplit, hone, ih, List.length_cons]
    omega

private theorem refineOneCoord_size {m : ℕ} (k : ℕ) (grp : Fin m → Fin k)
    (sortedList : List (Fin m)) (key : Fin m → ℤ) :
    (refineOneCoord k grp sortedList key).ret.2.size = m := by
  simp only [refineOneCoord, TimeM.ret_bind, TimeM.ret_pure, foldl_scanBucket_size,
    Array.size_replicate]

private theorem refineOneCoord_spec {m : ℕ} (hm : 0 < m) (k : ℕ) (grp : Fin m → Fin k)
    (sortedList : List (Fin m)) (key : Fin m → ℤ)
    (hperm : sortedList.Perm (List.finRange m))
    (hmono : sortedList.Pairwise fun a b => key a ≤ key b) :
    let res := refineOneCoord k grp sortedList key
    res.time = 2 * (k + m) ∧
    0 < res.ret.1 ∧
    res.ret.1 ≤ m ∧
    (∀ u : Fin m, res.ret.2[u.1]'(by rw [refineOneCoord_size]; exact u.2) < res.ret.1) ∧
    (∀ u v : Fin m,
      res.ret.2[u.1]'(by rw [refineOneCoord_size]; exact u.2) =
      res.ret.2[v.1]'(by rw [refineOneCoord_size]; exact v.2) ↔
        grp u = grp v ∧ key u = key v) := by
  have hlen : sortedList.length = m := by
    simpa [List.length_finRange] using hperm.length_eq
  have hnd : sortedList.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
  have hscat_sz : (scatterList grp id sortedList).ret.size = k :=
    (scatterList_spec grp id sortedList).1
  have hscat_eq : ∀ b : Fin k,
      (scatterList grp id sortedList).ret[b.1]'(by omega) =
        sortedList.filter fun u => decide (grp u = b) := fun b => by
    have h := (scatterList_spec grp id sortedList).2 b
    rw [h, List.map_id]
    congr 1
  have hbk_mem : ∀ b : Fin k, ∀ u : Fin m,
      u ∈ (scatterList grp id sortedList).ret[b.1]'(by omega) ↔ grp u = b := fun b u => by
    rw [hscat_eq b, List.mem_filter]
    simp [hperm.mem_iff.mpr (List.mem_finRange u)]
  have hbk_nd : ∀ b : Fin k,
      ((scatterList grp id sortedList).ret[b.1]'(by omega)).Nodup := fun b => by
    rw [hscat_eq b]
    exact hnd.filter _
  have hbk_mono : ∀ b : Fin k,
      ((scatterList grp id sortedList).ret[b.1]'(by omega)).Pairwise fun a c => key a ≤ key c :=
    fun b => by
      rw [hscat_eq b]
      exact hmono.filter _
  have hfs := foldl_scanBucket_spec key (scatterList grp id sortedList).ret hscat_sz grp
    hbk_mem hbk_nd hbk_mono (List.finRange k) (List.nodup_finRange k) 0
    (Array.replicate m 0) (by simp)
  have hsum_len : ((List.finRange k).map fun b =>
      ((scatterList grp id sortedList).ret[b.1]'(by omega)).length).sum = m := by
    have hmap_eq : ((List.finRange k).map fun b =>
        ((scatterList grp id sortedList).ret[b.1]'(by omega)).length) =
        (List.finRange k).map fun b => (sortedList.filter fun u => decide (grp u = b)).length := by
      refine List.map_congr_left fun b _ => by rw [hscat_eq b]
    rw [hmap_eq, sum_filter_length_eq grp sortedList, hlen]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [refineOneCoord, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      scatterList_time, hlen, add_zero]
    omega
  · have hu0 := hfs.2.2.2.1 ⟨0, hm⟩ (List.mem_finRange _)
    exact lt_of_le_of_lt (Nat.zero_le _) hu0.2
  · have h1 := hfs.2.1
    rw [hsum_len, zero_add] at h1
    exact h1
  · intro u
    exact (hfs.2.2.2.1 u (List.mem_finRange _)).2
  · intro u v
    exact hfs.2.2.2.2 u v (List.mem_finRange _) (List.mem_finRange _)

private theorem refineByCoords_go_size {d m : ℕ}
    (byCoord : Fin d → List (Fin m)) (coordKey : Fin d → Fin m → ℤ)
    (j k : ℕ) (arr : Array ℕ) (hsz : arr.size = m) :
    (refineByCoords.go byCoord coordKey j k arr).ret.2.size = m := by
  have hmain : ∀ fuel j k arr, d - j ≤ fuel → arr.size = m →
      (refineByCoords.go byCoord coordKey j k arr).ret.2.size = m := by
    intro fuel
    induction fuel with
    | zero =>
      intro j k arr hle hsz'
      have hge : ¬(j < d) := by omega
      rw [refineByCoords.go, dite_eq_right hge]
      exact hsz'
    | succ fuel ih =>
      intro j k arr hle hsz'
      by_cases hj : j < d
      · rw [refineByCoords.go, dite_eq_left hj]
        by_cases hk0 : k = 0
        · rw [dite_eq_left hk0]; exact hsz'
        · rw [dite_eq_right hk0]
          simp only [TimeM.ret_bind]
          exact ih (j + 1) _ _ (by omega) (refineOneCoord_size _ _ _ _)
      · rw [refineByCoords.go, dite_eq_right hj]
        exact hsz'
  exact hmain (d - j) j k arr le_rfl hsz

/-- The array returned by `refineByCoords` has size `m`. -/
theorem refineByCoords_size {d m : ℕ}
    (byCoord : Fin d → List (Fin m)) (coordKey : Fin d → Fin m → ℤ) :
    (refineByCoords byCoord coordKey).ret.2.size = m :=
  refineByCoords_go_size byCoord coordKey 0 1 (Array.replicate m 0) (by simp)

/-- Full specification of `refineByCoords`: computes `0 < k ≤ m` and `arr : Array ℕ` of size `m`
in `≤ 4 * d * m` ticks such that two indices get the same group ID iff all `d` keys match. -/
theorem refineByCoords_spec {d m : ℕ} (hm : 0 < m)
    (byCoord : Fin d → List (Fin m)) (coordKey : Fin d → Fin m → ℤ)
    (hperm : ∀ j : Fin d, (byCoord j).Perm (List.finRange m))
    (hmono : ∀ j : Fin d, (byCoord j).Pairwise fun a b => coordKey j a ≤ coordKey j b) :
    let res := refineByCoords byCoord coordKey
    res.time ≤ 4 * d * m ∧
    0 < res.ret.1 ∧
    res.ret.1 ≤ m ∧
    (∀ u : Fin m, res.ret.2[u.1]'(by rw [refineByCoords_size]; exact u.2) < res.ret.1) ∧
    (∀ u v : Fin m,
      res.ret.2[u.1]'(by rw [refineByCoords_size]; exact u.2) =
      res.ret.2[v.1]'(by rw [refineByCoords_size]; exact v.2) ↔
        ∀ j : Fin d, coordKey j u = coordKey j v) := by
  have hmain : ∀ fuel j k arr, d - j ≤ fuel →
      0 < k → k ≤ m → ∀ hsz : arr.size = m,
      (∀ u : Fin m, arr[u.1]'(by omega) < k) →
      (∀ u v : Fin m, arr[u.1]'(by omega) = arr[v.1]'(by omega) ↔
        ∀ l : Fin d, l.1 < j → coordKey l u = coordKey l v) →
      let res := refineByCoords.go byCoord coordKey j k arr
      res.time ≤ 4 * (d - j) * m ∧
      0 < res.ret.1 ∧
      res.ret.1 ≤ m ∧
      (∀ u : Fin m, res.ret.2[u.1]'(by
        rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact u.2) < res.ret.1) ∧
      (∀ u v : Fin m,
        res.ret.2[u.1]'(by
          rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact u.2) =
        res.ret.2[v.1]'(by
          rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact v.2) ↔
          ∀ l : Fin d, coordKey l u = coordKey l v) := by
    intro fuel
    induction fuel with
    | zero =>
      intro j k arr hle hk_pos hk_le hsz hlt hiff
      have hge : ¬(j < d) := by omega
      have hgo : refineByCoords.go byCoord coordKey j k arr = pure (k, arr) := by
        rw [refineByCoords.go, dite_eq_right hge]
      refine ⟨by rw [hgo]; simp, by rw [hgo]; exact hk_pos, by rw [hgo]; exact hk_le, ?_, ?_⟩
      · intro u
        have hEq : (refineByCoords.go byCoord coordKey j k arr).ret.2[u.1]'(by
            rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact u.2) =
            arr[u.1]'(by omega) := by
          have : ∀ (a b : Array ℕ) (h : a = b) (ha : u.1 < a.size) (hb : u.1 < b.size),
              a[u.1]'ha = b[u.1]'hb := fun _ _ h _ _ => by subst h; rfl
          exact this _ _ (congrArg (fun r => r.ret.2) hgo) _ _
        rw [hEq, hgo]; exact hlt u
      · intro u v
        have hEq : ∀ x : Fin m,
            (refineByCoords.go byCoord coordKey j k arr).ret.2[x.1]'(by
              rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact x.2) =
            arr[x.1]'(by omega) := fun x => by
          have : ∀ (a b : Array ℕ) (h : a = b) (ha : x.1 < a.size) (hb : x.1 < b.size),
              a[x.1]'ha = b[x.1]'hb := fun _ _ h _ _ => by subst h; rfl
          exact this _ _ (congrArg (fun r => r.ret.2) hgo) _ _
        rw [hEq u, hEq v, hiff u v]
        refine forall_congr' fun l => ?_
        have hl : l.1 < j := by omega
        simp [hl]
    | succ fuel ih =>
      intro j k arr hle hk_pos hk_le hsz hlt hiff
      by_cases hj : j < d
      · have hk_ne : k ≠ 0 := by omega
        let grpFn : Fin m → Fin k := fun u =>
          if h : arr.getD u.1 0 < k then ⟨arr.getD u.1 0, h⟩
          else ⟨0, Nat.pos_of_ne_zero hk_ne⟩
        have hgrp_val : ∀ u : Fin m, (grpFn u).1 = arr[u.1]'(by omega) := fun u => by
          have hget : arr.getD u.1 0 = arr[u.1]'(by omega) := by simp [Array.getD, hsz]
          have hu_lt : arr.getD u.1 0 < k := by rw [hget]; exact hlt u
          simp only [grpFn, dite_eq_left hu_lt, hget]
        have hgrp_iff : ∀ u v : Fin m, grpFn u = grpFn v ↔
            ∀ l : Fin d, l.1 < j → coordKey l u = coordKey l v := fun u v => by
          rw [Fin.ext_iff, hgrp_val u, hgrp_val v, hiff u v]
        let step := refineOneCoord k grpFn (byCoord ⟨j, hj⟩) (coordKey ⟨j, hj⟩)
        have hstep := refineOneCoord_spec hm k grpFn (byCoord ⟨j, hj⟩) (coordKey ⟨j, hj⟩)
          (hperm ⟨j, hj⟩) (hmono ⟨j, hj⟩)
        have hstep_sz : step.ret.2.size = m := refineOneCoord_size k grpFn _ _
        have hstep_iff : ∀ u v : Fin m,
            step.ret.2[u.1]'(by omega) = step.ret.2[v.1]'(by omega) ↔
              ∀ l : Fin d, l.1 < j + 1 → coordKey l u = coordKey l v := fun u v => by
          rw [hstep.2.2.2.2 u v, hgrp_iff u v]
          constructor
          · rintro ⟨hprev, hcur⟩ l hl
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt' | heq
            · exact hprev l hlt'
            · have : l = ⟨j, hj⟩ := Fin.ext heq
              rwa [this]
          · intro hall
            exact ⟨fun l hl => hall l (by omega), hall ⟨j, hj⟩ (by dsimp only; omega)⟩
        have hih := ih (j + 1) step.ret.1 step.ret.2 (by omega) hstep.2.1 hstep.2.2.1 hstep_sz
          hstep.2.2.2.1 hstep_iff
        have hgo : refineByCoords.go byCoord coordKey j k arr =
            (do
              let r ← step
              refineByCoords.go byCoord coordKey (j + 1) r.1 r.2) := by
          rw [refineByCoords.go, dite_eq_left hj, dite_eq_right hk_ne]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hgo, TimeM.time_bind]
          have h1 : step.time = 2 * (k + m) := hstep.1
          have h2 : (refineByCoords.go byCoord coordKey (j + 1) step.ret.1 step.ret.2).time ≤
              4 * (d - (j + 1)) * m := hih.1
          have h3 : 2 * (k + m) ≤ 4 * m := by omega
          have h4 : 4 * m + 4 * (d - (j + 1)) * m = 4 * (d - j) * m := by
            have hd_eq : d - j = 1 + (d - (j + 1)) := by omega
            rw [hd_eq]; ring
          omega
        · rw [hgo, TimeM.ret_bind]; exact hih.2.1
        · rw [hgo, TimeM.ret_bind]; exact hih.2.2.1
        · intro u
          have hEq : (refineByCoords.go byCoord coordKey j k arr).ret.2[u.1]'(by
              rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact u.2) =
              (refineByCoords.go byCoord coordKey (j + 1) step.ret.1 step.ret.2).ret.2[u.1]'(by
                rw [refineByCoords_go_size byCoord coordKey (j + 1) _ _ hstep_sz]; exact u.2) := by
            have : ∀ (a b : Array ℕ) (h : a = b) (ha : u.1 < a.size) (hb : u.1 < b.size),
                a[u.1]'ha = b[u.1]'hb := fun _ _ h _ _ => by subst h; rfl
            exact this _ _ (by rw [hgo, TimeM.ret_bind]) _ _
          rw [hEq, hgo, TimeM.ret_bind]
          exact hih.2.2.2.1 u
        · intro u v
          have hEq : ∀ x : Fin m,
              (refineByCoords.go byCoord coordKey j k arr).ret.2[x.1]'(by
                rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact x.2) =
              (refineByCoords.go byCoord coordKey (j + 1) step.ret.1 step.ret.2).ret.2[x.1]'(by
                rw [refineByCoords_go_size byCoord coordKey (j + 1) _ _ hstep_sz]; exact x.2) :=
            fun x => by
              have : ∀ (a b : Array ℕ) (h : a = b) (ha : x.1 < a.size) (hb : x.1 < b.size),
                  a[x.1]'ha = b[x.1]'hb := fun _ _ h _ _ => by subst h; rfl
              exact this _ _ (by rw [hgo, TimeM.ret_bind]) _ _
          rw [hEq u, hEq v]
          exact hih.2.2.2.2 u v
      · have hgo : refineByCoords.go byCoord coordKey j k arr = pure (k, arr) := by
          rw [refineByCoords.go, dite_eq_right hj]
        refine ⟨by rw [hgo]; simp, by rw [hgo]; exact hk_pos, by rw [hgo]; exact hk_le, ?_, ?_⟩
        · intro u
          have hEq : (refineByCoords.go byCoord coordKey j k arr).ret.2[u.1]'(by
              rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact u.2) =
              arr[u.1]'(by omega) := by
            have : ∀ (a b : Array ℕ) (h : a = b) (ha : u.1 < a.size) (hb : u.1 < b.size),
                a[u.1]'ha = b[u.1]'hb := fun _ _ h _ _ => by subst h; rfl
            exact this _ _ (congrArg (fun r => r.ret.2) hgo) _ _
          rw [hEq, hgo]; exact hlt u
        · intro u v
          have hEq : ∀ x : Fin m,
              (refineByCoords.go byCoord coordKey j k arr).ret.2[x.1]'(by
                rw [refineByCoords_go_size byCoord coordKey j k arr hsz]; exact x.2) =
              arr[x.1]'(by omega) := fun x => by
            have : ∀ (a b : Array ℕ) (h : a = b) (ha : x.1 < a.size) (hb : x.1 < b.size),
                a[x.1]'ha = b[x.1]'hb := fun _ _ h _ _ => by subst h; rfl
            exact this _ _ (congrArg (fun r => r.ret.2) hgo) _ _
          rw [hEq u, hEq v, hiff u v]
          refine forall_congr' fun l => ?_
          have hl : l.1 < j := by omega
          simp [hl]
  have hres := hmain d 0 1 (Array.replicate m 0) le_rfl Nat.one_pos hm (by simp)
    (fun u => by simp) (fun u v => by simp)
  simp only [Nat.sub_zero] at hres
  exact hres


end Papers.arxiv_2402_15837
