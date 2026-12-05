module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20157.TimedBFS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-!
# Timed Hop-Parent Aggregation (`arXiv:2409.20157`, Step 3)

This module implements Step 3 of RSVP (`main.tex`, lines 208–218
and 383–387) in the `Cslib.Algorithms.Lean.TimeM ℕ` cost model: aggregating raw multi-source
modified-BFS entries `(w, h, p)` for a vertex `v₁` into per-target deduplicated `(h, pl)` tables
matching `rsvpActiveHops G v₁ w` and `rsvpParentSet G v₁ w h`.

Using two stable counting/bucket sorts (by parent `p < n`, then by hop `h < n + 2`), target
bucketing by `w < n`, and a single linear consecutive-grouping pass, aggregation for vertex `v₁`
runs in `≤ 9 * raw.length + 6 * n + 4` ticks (`O(m^2 + n^2)` summed over all `v₁`).

## Main definitions

- `Papers.arxiv_2409_20157.bucketInsertM`
- `Papers.arxiv_2409_20157.bucketSortM`
- `Papers.arxiv_2409_20157.groupSortedHopsM`
- `Papers.arxiv_2409_20157.aggregateHopParentM`

## Main results

- `Papers.arxiv_2409_20157.aggregateHopParentM_spec`
- `Papers.arxiv_2409_20157.aggregateHopParentM_time_le`
-/

public section

namespace Papers.arxiv_2409_20157

open Cslib.Algorithms.Lean Finset

/-- Insert elements of `xs` into `bound` buckets indexed by `key`, charging `1` tick per element. -/
def bucketInsertM {α : Type} (bound : ℕ) (key : α → ℕ) :
    List α → (Fin bound → List α) → TimeM ℕ (Fin bound → List α)
  | [], b => pure b
  | x :: xs, b => do
    TimeM.tick 1
    let b' : Fin bound → List α := fun i ↦ if i.val = key x then x :: b i else b i
    bucketInsertM bound key xs b'

private theorem time_bucketInsertM {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α)
    (b : Fin bound → List α) :
    (bucketInsertM bound key xs b).time = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [bucketInsertM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

private theorem bucketInsertM_ret_eq {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α)
    (b : Fin bound → List α) (i : Fin bound) :
    (bucketInsertM bound key xs b).ret i =
      (xs.filter fun x ↦ decide (i.val = key x)).reverse ++ b i := by
  induction xs generalizing b with
  | nil =>
    simp only [bucketInsertM, TimeM.ret_pure, List.filter_nil, List.reverse_nil, List.nil_append]
  | cons x xs ih =>
    dsimp only [bucketInsertM, TimeM.ret_bind]
    rw [ih]
    by_cases h : i.val = key x
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Flatten buckets `b 0, ..., b (bound - 1)` in index order, reversing each bucket to preserve
input order (stability). -/
def flattenBucketsLoopM {α : Type} {bound : ℕ} (b : Fin bound → List α) :
    List (Fin bound) → TimeM ℕ (List α)
  | [] => pure []
  | i :: is => do
    TimeM.tick 1
    let bi ← reverseAuxM (b i) []
    let rest ← flattenBucketsLoopM b is
    appendTimeM bi rest

private theorem ret_flattenBucketsLoopM {α : Type} {bound : ℕ} (b : Fin bound → List α)
    (is : List (Fin bound)) :
    (flattenBucketsLoopM b is).ret = (is.map fun i ↦ (b i).reverse).flatten := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    dsimp only [flattenBucketsLoopM, TimeM.ret_bind]
    rw [ret_appendTimeM, ret_reverseAuxM, ih]
    rfl

private theorem time_flattenBucketsLoopM {α : Type} {bound : ℕ} (b : Fin bound → List α)
    (is : List (Fin bound)) :
    (flattenBucketsLoopM b is).time =
      is.length + 2 * (is.map fun i ↦ (b i).length).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    dsimp only [flattenBucketsLoopM, TimeM.time_bind, TimeM.time_tick]
    rw [time_reverseAuxM, time_appendTimeM, ret_reverseAuxM, ih]
    have hrev : ((b i).reverseAux []).length = (b i).length := List.length_reverse (as := b i)
    rw [hrev]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Stable counting/bucket sort on keys in `[0, bound)` running in `≤ 3 * xs.length + 2 * bound`
ticks. -/
def bucketSortM {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α) : TimeM ℕ (List α) := do
  TimeM.tick bound
  let b ← bucketInsertM bound key xs (fun _ ↦ [])
  flattenBucketsLoopM b (List.finRange bound)

private theorem bucketSortM_ret_eq {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α) :
    (bucketSortM bound key xs).ret =
      ((List.finRange bound).map fun i ↦ xs.filter fun x ↦ decide (i.val = key x)).flatten := by
  simp only [bucketSortM, TimeM.ret_bind, ret_flattenBucketsLoopM]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [bucketInsertM_ret_eq, List.append_nil, List.reverse_reverse]

private theorem bucketSortM_perm {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α)
    (hbound : ∀ x ∈ xs, key x < bound) :
    (bucketSortM bound key xs).ret.Perm xs := by
  classical
  rw [bucketSortM_ret_eq, List.perm_iff_count]
  intro a
  have hcount_flat :
      (((List.finRange bound).map fun i ↦ xs.filter fun y ↦ decide (i.val = key y)).flatten).count
        a = ((List.finRange bound).map fun i ↦
          (xs.filter fun y ↦ decide (i.val = key y)).count a).sum := by
    rw [List.count_flatten, List.map_map]
    rfl
  rw [hcount_flat, ← Fin.sum_univ_def]
  by_cases ha : key a < bound
  · rw [Finset.sum_eq_single ⟨key a, ha⟩]
    · exact List.count_filter (decide_eq_true rfl)
    · intro i _ hi
      have hne : i.val ≠ key a := fun h ↦ hi (Fin.ext h)
      exact List.count_eq_zero.mpr fun hmem ↦ hne (of_decide_eq_true (List.mem_filter.mp hmem).2)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hzero : xs.count a = 0 := by
      rw [List.count_eq_zero]
      exact fun hmem ↦ ha (hbound a hmem)
    rw [hzero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.val ≠ key a := fun h ↦ ha (h ▸ i.isLt)
    exact List.count_eq_zero.mpr fun hmem ↦ hne (of_decide_eq_true (List.mem_filter.mp hmem).2)

private theorem bucketSortM_pairwise {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α)
    {R : α → α → Prop} (hR : xs.Pairwise R) :
    (bucketSortM bound key xs).ret.Pairwise fun x y ↦
      key x < key y ∨ (key x = key y ∧ R x y) := by
  rw [bucketSortM_ret_eq, List.pairwise_flatten]
  constructor
  · intro l hl
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    refine (hR.filter _).imp_of_mem fun {x y} hx hy hxy ↦ ?_
    have hx' : i.val = key x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' : i.val = key y := of_decide_eq_true (List.mem_filter.mp hy).2
    exact Or.inr ⟨hx'.symm.trans hy', hxy⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange bound).imp fun {i j} hij x hx y hy ↦ ?_
    have hx' : i.val = key x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' : j.val = key y := of_decide_eq_true (List.mem_filter.mp hy).2
    exact Or.inl (by omega)

private theorem time_bucketSortM_le {α : Type} (bound : ℕ) (key : α → ℕ) (xs : List α)
    (hbound : ∀ x ∈ xs, key x < bound) :
    (bucketSortM bound key xs).time ≤ 3 * xs.length + 2 * bound := by
  have hlen_sum :
      ((List.finRange bound).map fun i ↦
        ((bucketInsertM bound key xs fun _ ↦ []).ret i).length).sum = xs.length := by
    have hperm := bucketSortM_perm bound key xs hbound
    have hlen_eq : (bucketSortM bound key xs).ret.length = xs.length := hperm.length_eq
    rw [bucketSortM_ret_eq, List.length_flatten, List.map_map] at hlen_eq
    rw [← hlen_eq]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, bucketInsertM_ret_eq, List.append_nil, List.length_reverse]
  simp only [bucketSortM, TimeM.time_bind, TimeM.time_tick, time_bucketInsertM,
    time_flattenBucketsLoopM, List.length_finRange, hlen_sum]
  omega

/-- Linear pass deduplicating consecutive equal `(h, p)` pairs and grouping contiguous equal `h`
values into `(h, pl)` pairs (`main.tex:213-216`). -/
def groupSortedHopsM {n : ℕ} :
    List (ℕ × Fin n) → TimeM ℕ (List (ℕ × List (Fin n)))
  | [] => pure []
  | (h, p) :: rest => do
    TimeM.tick 1
    let grouped ← groupSortedHopsM rest
    match grouped with
    | [] => pure [(h, [p])]
    | (h', ps) :: tail =>
      if h = h' then
        match ps with
        | [] => pure ((h', [p]) :: tail)
        | p' :: ps' =>
          if p = p' then pure ((h', p' :: ps') :: tail)
          else pure ((h', p :: p' :: ps') :: tail)
      else
        pure ((h, [p]) :: (h', ps) :: tail)

private theorem time_groupSortedHopsM {n : ℕ} (xs : List (ℕ × Fin n)) :
    (groupSortedHopsM xs).time = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨h, p⟩
    simp only [groupSortedHopsM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    cases (groupSortedHopsM rest).ret with
    | nil => simp only [TimeM.time_pure]; omega
    | cons hd tl =>
      rcases hd with ⟨h', ps⟩
      dsimp only
      split_ifs
      · cases ps with
        | nil => simp only [TimeM.time_pure]; omega
        | cons p' ps' =>
          dsimp only
          split_ifs <;> (simp only [TimeM.time_pure]; omega)
      · simp only [TimeM.time_pure]; omega

private theorem groupSortedHopsM_spec {n : ℕ} (xs : List (ℕ × Fin n))
    (hsort : xs.Pairwise fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val ≤ b.2.val)) :
    let res := (groupSortedHopsM xs).ret
    (res.map Prod.fst).Pairwise (· < ·) ∧
    (∀ h ps, (h, ps) ∈ res → ps.Pairwise (fun p q ↦ p.val < q.val) ∧ ps ≠ []) ∧
    (∀ h p, (∃ ps, (h, ps) ∈ res ∧ p ∈ ps) ↔ (h, p) ∈ xs) ∧
    (∀ h₀ ps₀ tl, res = (h₀, ps₀) :: tl →
      ∃ p₀ ps', ps₀ = p₀ :: ps' ∧ xs.head? = some (h₀, p₀)) := by
  induction xs with
  | nil =>
    refine ⟨List.Pairwise.nil, fun _ _ h ↦ False.elim (List.not_mem_nil h),
      fun _ _ ↦ by simp only [groupSortedHopsM, TimeM.ret_pure, List.not_mem_nil, false_and,
        exists_false],
      fun _ _ _ h ↦ by simp only [groupSortedHopsM, TimeM.ret_pure] at h; cases h⟩
  | cons x rest ih =>
    rcases x with ⟨h, p⟩
    rw [List.pairwise_cons] at hsort
    obtain ⟨hhead, hrest⟩ := hsort
    obtain ⟨ih_keys, ih_ps, ih_mem, ih_hd⟩ := ih hrest
    dsimp only [groupSortedHopsM, TimeM.ret_bind]
    cases hg : (groupSortedHopsM rest).ret with
    | nil =>
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons y ys =>
          have hy : (y.1, y.2) ∈ y :: ys := List.mem_cons_self
          obtain ⟨ps, hmem, _⟩ := (ih_mem y.1 y.2).mpr hy
          rw [hg] at hmem
          exact False.elim (List.not_mem_nil hmem)
      subst hrest_nil
      simp only [TimeM.ret_pure]
      refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_⟩
      · intro h' ps' hmem
        rcases List.mem_singleton.mp hmem with heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨List.pairwise_singleton _ _, List.cons_ne_nil _ _⟩
      · intro h' p'
        simp only [List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨ps, ⟨rfl, rfl⟩, hp'⟩
          rw [List.mem_singleton.mp hp']
          exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨[p'], ⟨rfl, rfl⟩, List.mem_singleton_self _⟩
      · intro h₀ ps₀ tl heq
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, _⟩
        exact ⟨p, [], rfl, rfl⟩
    | cons hd tl =>
      rcases hd with ⟨h', ps⟩
      obtain ⟨p', ps', rfl, hhd_eq⟩ := ih_hd h' ps tl hg
      have hrest_head : (h', p') ∈ rest := List.mem_of_head? hhd_eq
      have hle_hp : h < h' ∨ (h = h' ∧ p.val ≤ p'.val) := hhead (h', p') hrest_head
      have ih_ps_hd := ih_ps h' (p' :: ps') (by rw [hg]; exact List.mem_cons_self)
      by_cases hh : h = h'
      · subst hh
        have hpp_le : p.val ≤ p'.val := by
          rcases hle_hp with hlt | ⟨_, hle⟩
          · omega
          · exact hle
        simp only [↓reduceIte]
        by_cases hpp : p = p'
        · subst hpp
          simp only [↓reduceIte, TimeM.ret_pure]
          refine ⟨by rwa [hg] at ih_keys, fun a b hab ↦ ih_ps a b (hg ▸ hab), ?_, ?_⟩
          · intro a b
            rw [← hg, ih_mem a b, List.mem_cons]
            exact ⟨fun hmem ↦ Or.inr hmem, fun hmem ↦ by
              rcases hmem with heq | hmem
              · rcases heq with ⟨rfl, rfl⟩; exact hrest_head
              · exact hmem⟩
          · intro h₀ ps₀ tl₀ heq
            simp only [List.cons.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨p, ps', rfl, rfl⟩
        · have hpp_lt : p.val < p'.val :=
            Nat.lt_of_le_of_ne hpp_le (fun hval ↦ hpp (Fin.ext hval))
          simp only [hpp, ↓reduceIte, TimeM.ret_pure]
          have ih_keys' : (h :: tl.map Prod.fst).Pairwise (· < ·) := by
            simpa only [hg, List.map_cons] using ih_keys
          refine ⟨by simpa only [List.map_cons] using ih_keys', ?_, ?_, ?_⟩
          · intro a b hab
            rcases List.mem_cons.mp hab with heq | htl
            · simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              refine ⟨List.pairwise_cons.mpr ⟨?_, ih_ps_hd.1⟩, List.cons_ne_nil _ _⟩
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hpp_lt
              · have hlt' := (List.pairwise_cons.mp ih_ps_hd.1).1 q hq'
                omega
            · exact ih_ps a b (hg ▸ List.mem_cons_of_mem _ htl)
          · intro a b
            constructor
            · rintro ⟨bs, hmem, hb⟩
              rcases List.mem_cons.mp hmem with heq | htl
              · simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                rcases List.mem_cons.mp hb with rfl | hb'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _
                    ((ih_mem a b).mp ⟨p' :: ps', hg ▸ List.mem_cons_self, hb'⟩)
              · exact List.mem_cons_of_mem _
                  ((ih_mem a b).mp ⟨bs, hg ▸ List.mem_cons_of_mem _ htl, hb⟩)
            · intro hmem
              rcases List.mem_cons.mp hmem with heq | hrest_mem
              · simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                exact ⟨b :: p' :: ps', List.mem_cons_self, List.mem_cons_self⟩
              · obtain ⟨bs, hbs, hb⟩ := (ih_mem a b).mpr hrest_mem
                rw [hg] at hbs
                rcases List.mem_cons.mp hbs with heq | htl
                · simp only [Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  exact ⟨p :: p' :: ps', List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
                · exact ⟨bs, List.mem_cons_of_mem _ htl, hb⟩
          · intro h₀ ps₀ tl₀ heq
            simp only [List.cons.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨p, p' :: ps', rfl, rfl⟩
      · have hlt : h < h' := by
          rcases hle_hp with hlt | ⟨heq, _⟩
          · exact hlt
          · exact absurd heq hh
        simp only [hh, ↓reduceIte, TimeM.ret_pure]
        have ih_keys' : (h' :: tl.map Prod.fst).Pairwise (· < ·) := by
          simpa only [hg, List.map_cons] using ih_keys
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons]
          refine List.pairwise_cons.mpr ⟨?_, ih_keys'⟩
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact hlt
          · have hlt' := (List.pairwise_cons.mp ih_keys').1 k hk'
            omega
        · intro a b hab
          rcases List.mem_cons.mp hab with heq | htail
          · simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨List.pairwise_singleton _ _, List.cons_ne_nil _ _⟩
          · exact ih_ps a b (hg ▸ htail)
        · intro a b
          constructor
          · rintro ⟨bs, hmem, hb⟩
            rcases List.mem_cons.mp hmem with heq | htail
            · simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [List.mem_singleton.mp hb]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((ih_mem a b).mp ⟨bs, hg ▸ htail, hb⟩)
          · intro hmem
            rcases List.mem_cons.mp hmem with heq | hrest_mem
            · simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              exact ⟨[b], List.mem_cons_self, List.mem_singleton_self _⟩
            · obtain ⟨bs, hbs, hb⟩ := (ih_mem a b).mpr hrest_mem
              exact ⟨bs, List.mem_cons_of_mem _ (hg ▸ hbs), hb⟩
        · intro h₀ ps₀ tl₀ heq
          simp only [List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨p, [], rfl, rfl⟩

/-- **Step 3 (`main.tex:208-218, 383-387`)**: Aggregates raw multi-source modified-BFS entries
`rawEntries` for vertex `v₁` into per-target deduplicated `(hop, parentList)` tables in
`O(rawEntries.length + n)` ticks using two stable bucket sorts (by `p`, then `h`), target
bucketing by `w`, and linear consecutive grouping. -/
def aggregateHopParentM {n : ℕ} (rawEntries : List (Fin n × ℕ × Fin n)) :
    TimeM ℕ (Fin n → List (ℕ × List (Fin n))) := do
  let byP ← bucketSortM n (fun e ↦ e.2.2.val) rawEntries
  let byHP ← bucketSortM (n + 2) (fun e ↦ e.2.1) byP
  TimeM.tick n
  let byW ← bucketInsertM n (fun e ↦ e.1.val) byHP (fun _ ↦ [])
  let tables ← mapTimeM (fun w : Fin n ↦ do
    TimeM.tick 1
    let rev ← reverseAuxM (byW w) []
    let pairs := rev.map fun e ↦ (e.2.1, e.2.2)
    groupSortedHopsM pairs) (List.finRange n)
  pure fun w ↦ tables.getD w.val []

/-- Helper: if `(h, pl)` and `(h, pl')` belong to a list with duplicate-free first coordinates,
then `pl = pl'`. -/
private theorem list_eq_of_mem_of_nodup_fst {α β : Type*} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h₁)
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
    rcases List.mem_cons.mp h₂ with h₂_eq | h₂'
    · exact (Prod.mk.injEq .. |>.mp h₂_eq).2.symm
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(a, b₂), h₂', rfl⟩))
    · rcases h₂_eq with rfl
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(a, b₁), h₁', rfl⟩))
    · exact ih hnd.2 h₁' h₂'

/-- Exact specification of Step 3 (`aggregateHopParentM`) when fed the output of Step 2
(`multiSourceReachM A v₁`). -/
theorem aggregateHopParentM_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjListGraph G) (v₁ : Fin n) :
    let raw := (multiSourceReachM A v₁).ret
    let tbl := (aggregateHopParentM raw).ret
    ∀ w : Fin n,
      ((tbl w).map Prod.fst).Nodup ∧
      (∀ h, h ∈ (tbl w).map Prod.fst ↔ h ∈ rsvpActiveHops G v₁ w) ∧
      (∀ h pl, (h, pl) ∈ tbl w →
        pl.Nodup ∧ pl.toFinset = rsvpParentSet G v₁ w h) := by
  classical
  set raw := (multiSourceReachM A v₁).ret
  have hraw_hbound : ∀ e ∈ raw, e.2.1 < n + 2 := by
    rintro ⟨w, h, p⟩ he
    have hp := (multiSourceReachM_mem_iff A v₁ w p h).mp he
    have hlt := lt_card_add_two_of_mem_rsvpParentSet hp
    simpa only [Fintype.card_fin] using hlt
  set byP := (bucketSortM n (fun e : Fin n × ℕ × Fin n ↦ e.2.2.val) raw).ret
  have hbyP_perm : byP.Perm raw := bucketSortM_perm n _ raw (fun e _ ↦ e.2.2.isLt)
  have hbyP_pw : byP.Pairwise fun a b ↦ a.2.2.val ≤ b.2.2.val :=
    (bucketSortM_pairwise n (fun e : Fin n × ℕ × Fin n ↦ e.2.2.val) raw
      (List.pairwise_of_forall fun _ _ ↦ trivial)).imp
      fun h ↦ by rcases h with h | ⟨h, _⟩ <;> omega
  set byHP := (bucketSortM (n + 2) (fun e : Fin n × ℕ × Fin n ↦ e.2.1) byP).ret
  have hbyHP_perm : byHP.Perm raw :=
    (bucketSortM_perm (n + 2) _ byP (fun e he ↦ hraw_hbound e (hbyP_perm.subset he))).trans
      hbyP_perm
  have hbyHP_pw : byHP.Pairwise fun a b ↦
      a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2.val ≤ b.2.2.val) :=
    bucketSortM_pairwise (n + 2) _ byP hbyP_pw
  dsimp only
  intro w
  have htbl_w : (aggregateHopParentM raw).ret w =
      (groupSortedHopsM ((byHP.filter fun e ↦ decide (w.val = e.1.val)).map
        fun e ↦ (e.2.1, e.2.2))).ret := by
    simp only [aggregateHopParentM, TimeM.ret_bind, TimeM.ret_pure, ret_mapTimeM]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_finRange, w.isLt])]
    simp only [List.getElem_map, List.getElem_finRange]
    rw [ret_reverseAuxM, bucketInsertM_ret_eq, List.append_nil]
    change (groupSortedHopsM ((byHP.filter fun e ↦ decide (w.val = e.1.val)).reverse.reverse.map
      fun e ↦ (e.2.1, e.2.2))).ret = _
    rw [List.reverse_reverse]
  rw [htbl_w]
  set pairs := (byHP.filter fun e ↦ decide (w.val = e.1.val)).map fun e ↦ (e.2.1, e.2.2)
  have hpairs_pw : pairs.Pairwise fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val ≤ b.2.val) := by
    rw [List.pairwise_map]
    exact hbyHP_pw.filter _
  obtain ⟨hkeys_lt, hps_lt, hmem_pairs, _⟩ := groupSortedHopsM_spec pairs hpairs_pw
  have hmem_pair_iff : ∀ h p, (h, p) ∈ pairs ↔ p ∈ rsvpParentSet G v₁ w h := by
    intro h p
    simp only [pairs, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨w', h', p'⟩, ⟨hmem, hw'⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hw_eq : w' = w := Fin.ext hw'.symm
      subst hw_eq
      exact (multiSourceReachM_mem_iff A v₁ w' p' h').mp (hbyHP_perm.subset hmem)
    · intro hp
      have hraw_mem : (w, h, p) ∈ raw := (multiSourceReachM_mem_iff A v₁ w p h).mpr hp
      exact ⟨(w, h, p), ⟨hbyHP_perm.symm.subset hraw_mem, rfl⟩, rfl⟩
  refine ⟨hkeys_lt.imp (fun {a b} h ↦ Nat.ne_of_lt h), ?_, ?_⟩
  · intro h
    rw [mem_rsvpActiveHops_iff]
    simp only [List.mem_map, Prod.exists]
    constructor
    · rintro ⟨a, ps, hmem, rfl⟩
      obtain ⟨_, hne⟩ := hps_lt a ps hmem
      obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact ⟨p, (hmem_pair_iff a p).mp ((hmem_pairs a p).mp ⟨p :: ps', hmem, List.mem_cons_self⟩)⟩
    · rintro ⟨p, hp⟩
      obtain ⟨ps, hmem, _⟩ := (hmem_pairs h p).mpr ((hmem_pair_iff h p).mpr hp)
      exact ⟨h, ps, hmem, rfl⟩
  · intro h pl hmem
    obtain ⟨hpl_lt, _⟩ := hps_lt h pl hmem
    refine ⟨hpl_lt.imp (fun {a b} hab h_eq ↦ by rw [h_eq] at hab; exact Nat.lt_irrefl _ hab), ?_⟩
    ext p
    rw [List.mem_toFinset, ← hmem_pair_iff h p, ← hmem_pairs h p]
    constructor
    · intro hp
      exact ⟨pl, hmem, hp⟩
    · rintro ⟨pl', hmem', hp'⟩
      have hpl_eq : pl = pl' := by
        have hnd : ((groupSortedHopsM pairs).ret.map Prod.fst).Nodup :=
          hkeys_lt.imp (fun {a b} hab ↦ Nat.ne_of_lt hab)
        exact list_eq_of_mem_of_nodup_fst hnd hmem hmem'
      rwa [hpl_eq]

theorem aggregateHopParentM_time_le {n : ℕ} (raw : List (Fin n × ℕ × Fin n))
    (hbound : ∀ e ∈ raw, e.2.1 < n + 2) :
    (aggregateHopParentM raw).time ≤ 9 * raw.length + 6 * n + 4 := by
  set byP := (bucketSortM n (fun e : Fin n × ℕ × Fin n ↦ e.2.2.val) raw).ret
  have hbyP_perm : byP.Perm raw := bucketSortM_perm n _ raw (fun e _ ↦ e.2.2.isLt)
  have hbyP_len : byP.length = raw.length := hbyP_perm.length_eq
  set byHP := (bucketSortM (n + 2) (fun e : Fin n × ℕ × Fin n ↦ e.2.1) byP).ret
  have hbyHP_perm : byHP.Perm raw :=
    (bucketSortM_perm (n + 2) _ byP (fun e he ↦ hbound e (hbyP_perm.subset he))).trans hbyP_perm
  have hbyHP_len : byHP.length = raw.length := hbyHP_perm.length_eq
  have ht1 := time_bucketSortM_le n (fun e : Fin n × ℕ × Fin n ↦ e.2.2.val) raw
    (fun e _ ↦ e.2.2.isLt)
  have ht2 := time_bucketSortM_le (n + 2) (fun e : Fin n × ℕ × Fin n ↦ e.2.1) byP
    (fun e he ↦ hbound e (hbyP_perm.subset he))
  set byW := (bucketInsertM n (fun e : Fin n × ℕ × Fin n ↦ e.1.val) byHP fun _ ↦ []).ret
  have hbucket_sum : ((List.finRange n).map fun w : Fin n ↦ (byW w).length).sum = raw.length := by
    have hperm := bucketSortM_perm n (fun e : Fin n × ℕ × Fin n ↦ e.1.val) byHP
      (fun e _ ↦ e.1.isLt)
    have hlen := hperm.length_eq
    rw [bucketSortM_ret_eq, List.length_flatten, List.map_map] at hlen
    rw [← hbyHP_len, ← hlen]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, byW, bucketInsertM_ret_eq, List.append_nil, List.length_reverse]
  have hrev_len : ∀ w : Fin n, ((reverseAuxM (byW w) []).ret.map
      fun e : Fin n × ℕ × Fin n ↦ (e.2.1, e.2.2)).length = (byW w).length := by
    intro w
    rw [List.length_map, ret_reverseAuxM]
    exact List.length_reverse (as := byW w)
  have htime_eq : (aggregateHopParentM raw).time =
      (bucketSortM n (fun e : Fin n × ℕ × Fin n ↦ e.2.2.val) raw).time +
      ((bucketSortM (n + 2) (fun e : Fin n × ℕ × Fin n ↦ e.2.1) byP).time +
      (n + (byHP.length +
      ((List.finRange n).map fun w : Fin n ↦ 1 + ((byW w).length + (byW w).length)).sum))) := by
    dsimp only [aggregateHopParentM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    rw [add_zero, time_bucketInsertM, time_mapTimeM]
    congr 5
    refine List.map_congr_left fun w _ ↦ ?_
    dsimp only [TimeM.time_bind, TimeM.time_tick]
    rw [time_reverseAuxM, time_groupSortedHopsM, hrev_len w]
  have hmap_sum :
      ((List.finRange n).map fun w : Fin n ↦ 1 + ((byW w).length + (byW w).length)).sum =
        n + 2 * raw.length := by
    rw [← Fin.sum_univ_def]
    calc
      ∑ w : Fin n, (1 + ((byW w).length + (byW w).length))
          = (∑ _w : Fin n, 1) + 2 * ∑ w : Fin n, (byW w).length := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun w _ ↦ by omega
      _ = n + 2 * raw.length := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
              Fin.sum_univ_def, hbucket_sum]
  rw [htime_eq, hmap_sum]
  omega

end Papers.arxiv_2409_20157
