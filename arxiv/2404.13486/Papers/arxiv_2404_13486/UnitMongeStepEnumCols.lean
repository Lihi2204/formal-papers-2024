module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.UnitMongeStepPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Active Subgrid Enumeration — Column Phase and Replication Helpers

This module provides:
- `wvec7` and exact index-recovery lemmas (`flatMap_replicate_zipIdx_eq`,
  `distArray_zipIdx_flatMap_eq`) for `fwPrefixScanExclNat` + `fwReplicateWVec`.
- Canonical lexicographically sorted active-triple list `activeTripleList` and 7-word record
  `activeTripleEntry`.
- Phase 1 protocol `enumActiveFromColsProto` and its correctness/space proof
  `enumActiveFromCols_correct_and_space`.

## Main definitions

- `wvec7`, `activeTripleList`, `activeTripleEntry`
- `enumColsRounds`, `enumColsSpace`, `enumActiveFromColsProto`

## Main results

- `flatMap_replicate_zipIdx_eq`, `distArray_zipIdx_flatMap_eq`
- `mem_activeTripleList_iff`, `activeTripleList_nodup`, `activeTripleList_length_le`
- `pairwise_lt_map_activeTripleEntry`, `enumActiveFromCols_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section ReplicationIndexHelpers

/-- Seven-word vector constructor. -/
def wvec7 {w : ℕ} (a b c d e f g : Fin (2 ^ w)) : WVec w 7 :=
  ⟨[a, b, c, d, e, f, g], rfl⟩

/-- Underlying list of `wvec7`. -/
theorem wvec7_toList {w : ℕ} (a b c d e f g : Fin (2 ^ w)) :
    (wvec7 a b c d e f g).toList = [a, b, c, d, e, f, g] := by rfl

/-- Strict lexicographic comparison on `wvec7` implied by strict ordering on the first three words.
-/
theorem wvec7_lt_of_prefix3 {w : ℕ}
    {a₁ b₁ c₁ d₁ e₁ f₁ g₁ a₂ b₂ c₂ d₂ e₂ f₂ g₂ : Fin (2 ^ w)}
    (h : a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) ∨ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ < c₂)) :
    wvec7 a₁ b₁ c₁ d₁ e₁ f₁ g₁ < wvec7 a₂ b₂ c₂ d₂ e₂ f₂ g₂ := by
  rw [WVec.lt_iff, wvec7_toList, wvec7_toList]
  rcases h with ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩
  · exact List.Lex.rel ha
  · exact List.Lex.cons (List.Lex.rel hb)
  · exact List.Lex.cons (List.Lex.cons (List.Lex.rel hc))

/-- Helper: `zipIdx` over `List.replicate cnt (a, acc₀)` starting at `acc₀ + k` recovers
`(a, k + j)` for `j ∈ Fin cnt`. -/
private lemma replicate_zipIdx_map {α : Type*} (a : α) (acc₀ : ℕ) :
    ∀ (cnt k : ℕ),
      ((List.replicate cnt (a, acc₀)).zipIdx (acc₀ + k)).map
        (fun q ↦ (q.1.1, q.2 - q.1.2)) =
      (List.finRange cnt).map fun j ↦ (a, k + j.val) := by
  intro cnt
  induction cnt with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    rw [List.replicate_succ, List.zipIdx_cons, List.map_cons, List.finRange_succ, List.map_cons,
      List.map_map]
    have hsub : acc₀ + k - acc₀ = k := Nat.add_sub_cancel_left acc₀ k
    have hadd : acc₀ + k + 1 = acc₀ + (k + 1) := by omega
    rw [hsub, hadd, ih (k + 1)]
    simp only [Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, Fin.val_succ, Prod.mk.injEq, true_and]; omega

/-- Exact index-recovery lemma for `scanListExcl (· + ·)` followed by `List.replicate`:
subtracting each replicated item's exclusive prefix offset `off` from its global position `gpos`
recovers the exact flat concatenation of `(item, 0), ..., (item, cnt - 1)`. -/
theorem flatMap_replicate_zipIdx_eq {α : Type*} (l : List (α × ℕ)) (acc : ℕ) :
    let sc := scanListExcl (· + ·) acc (l.map Prod.snd)
    let expanded := (l.zip sc).flatMap fun p ↦ List.replicate p.2.1 (p.1.1, p.2.2)
    (expanded.zipIdx acc).map (fun q ↦ (q.1.1, q.2 - q.1.2)) =
      l.flatMap fun p ↦ (List.finRange p.2).map fun j ↦ (p.1, j.val) := by
  induction l generalizing acc with
  | nil => simp [scanListExcl_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, cnt⟩
    simp only [List.map_cons, scanListExcl_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [List.zipIdx_append, List.map_append, List.length_replicate]
    have hhead := replicate_zipIdx_map a acc cnt 0
    simp only [Nat.add_zero, Nat.zero_add] at hhead
    rw [hhead, ih (acc + cnt)]

/-- Helper: `distArray b f u` equals `((List.ofFn f).drop (u * b)).take b`. -/
theorem distArray_eq_drop_take {m b N : ℕ} {X : Type*} (hb : 0 < b) (f : Fin N → X) (u : Fin m) :
    distArray b f u = ((List.ofFn f).drop (u.val * b)).take b := by
  rw [distArray_eq_finRange_b hb]
  have htk : List.finRange b =
      (List.finRange b).take (min b (N - u.val * b)) ++
        (List.finRange b).drop (min b (N - u.val * b)) :=
    (List.take_append_drop _ _).symm
  conv_lhs => rw [htk]
  rw [List.filterMap_append]
  have hdrop_nil : ((List.finRange b).drop (min b (N - u.val * b))).filterMap (fun off : Fin b ↦
      if hlt : u.val * b + off.val < N then some (f ⟨u.val * b + off.val, hlt⟩)
      else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro off hoff
    rcases List.mem_iff_getElem.mp hoff with ⟨t, ht, rfl⟩
    simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
    have ht' : min b (N - u.val * b) + t < b := by
      simp only [List.length_drop, List.length_finRange] at ht; omega
    have hge : N ≤ u.val * b + (min b (N - u.val * b) + t) := by omega
    simp [not_lt.mpr hge]
  rw [hdrop_nil, List.append_nil]
  have htake_eq : (List.finRange b).take (min b (N - u.val * b)) =
      (List.finRange (min b (N - u.val * b))).map fun t ↦
        ⟨t.val, lt_of_lt_of_le t.isLt (min_le_left _ _)⟩ := by
    refine List.ext_getElem (by simp) fun t h1 h2 ↦ ?_
    simp [List.getElem_take, List.getElem_finRange]
  rw [htake_eq, List.filterMap_map]
  have hfm : ∀ l : List (Fin (min b (N - u.val * b))),
      (l.filterMap fun t ↦
        if hlt : u.val * b + t.val < N then some (f ⟨u.val * b + t.val, hlt⟩) else none) =
      l.map fun t ↦ f ⟨u.val * b + t.val, by have := t.isLt; omega⟩ := fun l ↦ by
    induction l with
    | nil => rfl
    | cons t rest ih =>
      have hlt : u.val * b + t.val < N := by have := t.isLt; omega
      simp only [List.filterMap_cons, List.map_cons, hlt, ↓reduceDIte, ih]
  change ((List.finRange (min b (N - u.val * b))).filterMap fun t ↦
    if hlt : u.val * b + t.val < N then some (f ⟨u.val * b + t.val, hlt⟩) else none) = _
  rw [hfm]
  refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_take,
    List.getElem_drop, List.getElem_ofFn]

/-- Concatenating per-machine `(distArray b f u).zipIdx` tagged with global position `u * b + j`
recovers the exact global `((List.ofFn f).zipIdx).map`. -/
theorem distArray_zipIdx_flatMap_eq {m b N : ℕ} {X Y : Type*} (hb : 0 < b) (hN : N ≤ m * b)
    (f : Fin N → X) (g : X → ℕ → Y) :
    ((List.finRange m).flatMap fun u ↦
      (distArray b f u).zipIdx.map fun p ↦ g p.1 (u.val * b + p.2)) =
    ((List.ofFn f).zipIdx).map fun p ↦ g p.1 p.2 := by
  have hzip_shift : ∀ (l : List X) (h : X → ℕ → Y) (off : ℕ),
      (l.zipIdx off).map (fun p ↦ h p.1 p.2) =
      (l.zipIdx 0).map (fun p ↦ h p.1 (off + p.2)) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x t ih =>
      intro h off
      simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
      congr 1
      rw [ih h (off + 1), ih (fun a j ↦ h a (off + j)) 1]
      refine List.map_congr_left fun p _ ↦ ?_
      congr 1; omega
  have haux : ∀ k ≤ m,
      (((List.finRange m).take k).flatMap fun u ↦
        (distArray b f u).zipIdx.map fun p ↦ g p.1 (u.val * b + p.2)) =
      (((List.ofFn f).take (k * b)).zipIdx).map fun p ↦ g p.1 p.2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have htk : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.getElem_finRange]
        simp only [Fin.cast_mk]
      rw [htk, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
      have hof_split : (List.ofFn f).take ((k + 1) * b) =
          (List.ofFn f).take (k * b) ++ ((List.ofFn f).drop (k * b)).take b := by
        have hmul : (k + 1) * b = k * b + b := by ring
        rw [hmul, List.take_add]
      rw [hof_split, List.zipIdx_append, List.map_append, distArray_eq_drop_take hb f ⟨k, hk⟩]
      congr 1
      by_cases hkb : k * b ≤ N
      · have hlen : ((List.ofFn f).take (k * b)).length = k * b := by simp [hkb]
        rw [Nat.zero_add, hlen, hzip_shift]
      · have hnil : ((List.ofFn f).drop (k * b)).take b = [] := by
          rw [List.drop_eq_nil_of_le (by simp; omega), List.take_nil]
        simp [hnil]
  have hfull := haux m le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp [hN])] at hfull
  exact hfull

/-- Helper: `distArray b f u` on `f : Fin l.length → X` when `l.length ≤ m * b` has exact
concatenation `l`. -/
theorem distArray_flatMap_getElem {m b : ℕ} {X : Type*} (hb : 0 < b) {l : List X}
    (hl : l.length ≤ m * b) :
    (List.finRange m).flatMap (distArray b (fun i : Fin l.length ↦ l[i.val])) = l := by
  rw [distArray_flatMap_eq hb hl, List.ofFn_getElem]

/-- Helper: if `l` is a list of `a × ℕ` pairs with `sc = scanListExcl (· + ·) 0 (l.map Prod.snd)`,
the total count of `List.replicate p.2.1 ...` equals `(l.map Prod.snd).sum`. -/
private lemma zip_scanListExcl_snd_eq {α : Type*} (l : List (α × ℕ)) (acc : ℕ) :
    ((l.zip (scanListExcl (· + ·) acc (l.map Prod.snd))).map fun p ↦ p.2.1) = l.map Prod.snd := by
  induction l generalizing acc with
  | nil => simp [scanListExcl_nil]
  | cons hd tl ih =>
    simp only [List.map_cons, scanListExcl_cons, List.zip_cons_cons, ih]

/-- Helper: sum of a `flatMap` equals sum of mapped sums. -/
theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

end ReplicationIndexHelpers

section ActiveTripleDefinitions

/-- Canonical lexicographically sorted list of all active triples `(I, J, q)` (`I, J < M`,
`q + 1 < h`) for which demarcation line `q` intersects subgrid `(I, J)`. -/
noncomputable def activeTripleList {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M : ℕ) : List (Fin M × Fin M × Fin h) :=
  (List.finRange M).flatMap fun I ↦
    (List.finRange M).flatMap fun J ↦
      (List.finRange h).filterMap fun q ↦
        if q.val + 1 < h ∧ SubgridIntersected hH hB σA' σB' G q I.val J.val then
          some (I, J, q)
        else none

/-- Canonical 7-word fixed-width record `(I, J, q, rLo, rHi, cLo, cHi)` for an active triple
`(I, J, q)` constructed from vertical cut table `cutCol` and horizontal cut table `cutRow`. -/
@[expose] def activeTripleEntry (G w M h : ℕ)
    (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (t : Fin M × Fin M × Fin h) : WVec w 7 :=
  let I := t.1; let J := t.2.1; let q := t.2.2
  let cutL := cutCol J.castSucc q
  let cutR := cutCol J.succ q
  let cutT := cutRow I.castSucc q
  let cutB := cutRow I.succ q
  let rLo := max (I.val * G) (cutR - 1)
  let rHi := max rLo (min ((I.val + 1) * G) cutL)
  let cLo := max (J.val * G) (cutB - 1)
  let cHi := max cLo (min ((J.val + 1) * G) cutT)
  wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
    (encodeNatWord w rLo) (encodeNatWord w rHi) (encodeNatWord w cLo) (encodeNatWord w cHi)

/-- Equational characterization of `activeTripleEntry`. -/
theorem activeTripleEntry_eq (G w M h : ℕ) (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (t : Fin M × Fin M × Fin h) :
    activeTripleEntry G w M h cutCol cutRow t =
      let I := t.1; let J := t.2.1; let q := t.2.2
      let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
      let cutT := cutRow I.castSucc q; let cutB := cutRow I.succ q
      let rLo := max (I.val * G) (cutR - 1); let rHi := max rLo (min ((I.val + 1) * G) cutL)
      let cLo := max (J.val * G) (cutB - 1); let cHi := max cLo (min ((J.val + 1) * G) cutT)
      wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
        (encodeNatWord w rLo) (encodeNatWord w rHi)
        (encodeNatWord w cLo) (encodeNatWord w cHi) := by rfl

/-- Membership in `activeTripleList` characterizes intersected triples exactly. -/
theorem mem_activeTripleList_iff {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M : ℕ) (t : Fin M × Fin M × Fin h) :
    t ∈ activeTripleList hH hB σA' σB' G M ↔
      t.2.2.val + 1 < h ∧ SubgridIntersected hH hB σA' σB' G t.2.2 t.1.val t.2.1.val := by
  rcases t with ⟨I, J, q⟩
  simp only [activeTripleList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨I', J', q', heq⟩
    split_ifs at heq with hcond
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact hcond
  · intro hcond
    exact ⟨I, J, q, by simp [hcond]⟩

/-- `activeTripleList` has no duplicates. -/
theorem activeTripleList_nodup {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M : ℕ) :
    (activeTripleList hH hB σA' σB' G M).Nodup := by
  classical
  have h1 : ∀ (I J : Fin M),
      ((List.finRange h).filterMap fun q ↦
        if q.val + 1 < h ∧ SubgridIntersected hH hB σA' σB' G q I.val J.val then
          some (I, J, q) else none).Nodup := fun I J ↦ by
    refine List.Nodup.filterMap ?_ (List.nodup_finRange h)
    intro q₁ q₂ x h1' h2'
    simp only [Option.mem_def] at h1' h2'
    split_ifs at h1' h2'
    simp only [Option.some.injEq] at h1' h2'
    subst h1'; exact (Prod.mk.inj (Prod.mk.inj h2').2).2.symm
  refine List.nodup_flatMap.mpr ⟨fun I _ ↦ ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun J _ ↦ h1 I J, ?_⟩
    refine (List.nodup_finRange M).imp_of_mem fun {J₁ J₂} _ _ hne x hx1 hx2 ↦ ?_
    simp only [List.mem_filterMap] at hx1 hx2
    rcases hx1 with ⟨q₁, _, hq1⟩; rcases hx2 with ⟨q₂, _, hq2⟩
    split_ifs at hq1 hq2
    simp only [Option.some.injEq] at hq1 hq2
    subst hq1; exact hne (Prod.mk.inj (Prod.mk.inj hq2).2).1.symm
  · refine (List.nodup_finRange M).imp_of_mem fun {I₁ I₂} _ _ hne x hx1 hx2 ↦ ?_
    simp only [List.mem_flatMap, List.mem_filterMap] at hx1 hx2
    rcases hx1 with ⟨J₁, _, q₁, _, hq1⟩; rcases hx2 with ⟨J₂, _, q₂, _, hq2⟩
    split_ifs at hq1 hq2
    simp only [Option.some.injEq] at hq1 hq2
    subst hq1; exact hne (Prod.mk.inj hq2).1.symm

/-- Length of `activeTripleList` is bounded by `(h - 1) * (2 * M - 1)`. -/
theorem activeTripleList_length_le {h B_blk : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) (G M : ℕ) :
    (activeTripleList hH hB σA' σB' G M).length ≤ (h - 1) * (2 * M - 1) := by
  classical
  rw [← List.toFinset_card_of_nodup (activeTripleList_nodup hH hB σA' σB' G M)]
  have hcard : (activeTripleList hH hB σA' σB' G M).toFinset.card =
      (Finset.univ.filter fun t : Fin h × Fin M × Fin M ↦
        t.1.val + 1 < h ∧ SubgridIntersected hH hB σA' σB' G t.1 t.2.1.val t.2.2.val).card := by
    refine Finset.card_bij (fun t _ ↦ (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht
      rw [List.mem_toFinset, mem_activeTripleList_iff] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    · intro t₁ _ t₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2.1 (Prod.ext heq.2.2 heq.1)
    · intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      exact ⟨(t.2.1, t.2.2, t.1),
        List.mem_toFinset.mpr ((mem_activeTripleList_iff hH hB σA' σB' G M _).mpr ht'), rfl⟩
  rw [hcard]
  exact card_active_triples_le hH hB σA' σB' G M

/-- Mapping `activeTripleEntry` over `activeTripleList` is strictly increasing (`Pairwise (· < ·)`).
-/
theorem pairwise_lt_map_activeTripleEntry {h B_blk G M w : ℕ} (hH : 0 < h) (hB : 0 < B_blk)
    (hM_w : M < 2 ^ w) (hh_w : h < 2 ^ w)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk)))
    (cutCol cutRow : Fin (M + 1) → Fin h → ℕ) :
    ((activeTripleList hH hB σA' σB' G M).map
      (activeTripleEntry G w M h cutCol cutRow)).Pairwise (· < ·) := by
  classical
  have hpw_fin : ∀ k : ℕ, (List.finRange k).Pairwise (· < ·) := fun k ↦ by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]; exact hij
  have hlt_entry : ∀ t₁ t₂ : Fin M × Fin M × Fin h,
      (t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1) ∨
        (t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2 < t₂.2.2)) →
      activeTripleEntry G w M h cutCol cutRow t₁ <
        activeTripleEntry G w M h cutCol cutRow t₂ := fun t₁ t₂ hord ↦ by
    apply wvec7_lt_of_prefix3
    have hltW : ∀ {a b : ℕ}, a < b → b < 2 ^ w → encodeNatWord w a < encodeNatWord w b := by
      intro a b hab hb
      change (encodeNatWord w a).val < (encodeNatWord w b).val
      rw [encodeNatWord_val (lt_trans hab hb), encodeNatWord_val hb]; exact hab
    rcases hord with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (hltW h1 (lt_trans t₂.1.isLt hM_w))
    · exact Or.inr (Or.inl ⟨by rw [h1], hltW h2 (lt_trans t₂.2.1.isLt hM_w)⟩)
    · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2], hltW h3 (lt_trans t₂.2.2.isLt hh_w)⟩)
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {t₁ t₂} h ↦ hlt_entry t₁ t₂ h) ?_
  dsimp only [activeTripleList]
  refine List.pairwise_flatMap.mpr ⟨fun I _ ↦ ?_, ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun J _ ↦ ?_, ?_⟩
    · have hfm : ∀ (l : List (Fin h)), l.Pairwise (· < ·) →
          (l.filterMap fun q ↦
            if q.val + 1 < h ∧ SubgridIntersected hH hB σA' σB' G q I.val J.val then
              some (I, J, q) else none).Pairwise (fun t₁ t₂ ↦
            t₁.1 < t₂.1 ∨ (t₁.1 = t₂.1 ∧ t₁.2.1 < t₂.2.1) ∨
              (t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2 < t₂.2.2)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons q tl ih =>
          rcases List.pairwise_cons.mp hl with ⟨hq, htl⟩
          simp only [List.filterMap_cons]
          split_ifs with hc
          · refine List.pairwise_cons.mpr ⟨?_, ih htl⟩
            intro t ht
            rcases List.mem_filterMap.mp ht with ⟨q', hq'm, hq'e⟩
            split_ifs at hq'e with hc'
            simp only [Option.some.injEq] at hq'e; subst hq'e
            exact Or.inr (Or.inr ⟨rfl, rfl, hq q' hq'm⟩)
          · exact ih htl
      exact hfm _ (hpw_fin h)
    · refine (hpw_fin M).imp fun {J₁ J₂} hJ t₁ ht₁ t₂ ht₂ ↦ ?_
      rcases List.mem_filterMap.mp ht₁ with ⟨q₁, _, hq1⟩
      rcases List.mem_filterMap.mp ht₂ with ⟨q₂, _, hq2⟩
      split_ifs at hq1 hq2
      simp only [Option.some.injEq] at hq1 hq2
      subst hq1 hq2; exact Or.inr (Or.inl ⟨rfl, hJ⟩)
  · refine (hpw_fin M).imp fun {I₁ I₂} hI t₁ ht₁ t₂ ht₂ ↦ ?_
    simp only [List.mem_flatMap, List.mem_filterMap] at ht₁ ht₂
    rcases ht₁ with ⟨J₁, _, q₁, _, hq1⟩; rcases ht₂ with ⟨J₂, _, q₂, _, hq2⟩
    split_ifs at hq1 hq2
    simp only [Option.some.injEq] at hq1 hq2
    subst hq1 hq2; exact Or.inl hI

end ActiveTripleDefinitions

section EnumActiveProtocols

/-- Round count of `enumActiveFromColsProto`. -/
abbrev enumColsRounds (csLen L : ℕ) : ℕ :=
  2 * colSortRounds csLen + 10 * L + 49

/-- Equational formula for `enumColsRounds`. -/
theorem enumColsRounds_eq (csLen L : ℕ) :
    enumColsRounds csLen L = 2 * colSortRounds csLen + 10 * L + 49 := by rfl

/-- Space bound of `enumActiveFromColsProto`. -/
abbrev enumColsSpace (B L b : ℕ) : ℕ :=
  36 * ((L + 1) * B + 2) + 160 * b + 8

/-- Equational formula for `enumColsSpace`. -/
theorem enumColsSpace_eq (B L b : ℕ) :
    enumColsSpace B L b = 36 * ((L + 1) * B + 2) + 160 * b + 8 := by rfl

/-- Phase 1 of active-subgrid enumeration: given `colTable` distributed in `distArray ((qG+1)*h)`,
looks up `cutL = cutCol J q` and `cutR = cutCol (J+1) q` for all `J < m * qG`, `q < h - 1`,
replicates each active `(J, q)` across its intersected row range `I ∈ [iLo, iHi)`, and emits
`WVec w 5` records `(I, J, q, rLo, rHi)` (at most `4 * b` per machine). -/
def enumActiveFromColsProto (h G qG b B L w : ℕ)
    (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let M := m * qG
  let bT := (qG + 1) * h
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u colW ↦
    let reqs1 := (List.finRange qG).flatMap fun dj ↦
      (List.finRange (h - 1)).flatMap fun q ↦
        let J := u.val * qG + dj.val
        [encodeNatWord w (J * h + q.val), encodeNatWord w J, encodeNatWord w q.val]
    packPair w (packPair w colW reqs1) colW
  let p2 := (fwMultiLookupWVec 2 2 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).withSaved Rlk
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ans1W, colW) := unpackPair mem
    let ans1 := decodeStream 4 (by omega) (WVec.ofList? 4) ans1W
    let reqs2 := ans1.flatMap fun v ↦
      match v.toList with
      | [wJ, wq, wCutL, _] =>
        [encodeNatWord w ((wJ.val + 1) * h + wq.val), wJ, wq, wCutL]
      | _ => []
    packPair w colW reqs2
  let p4 := fwMultiLookupWVec 2 3 (by omega) (by omega) cs hcs1 B L bT (4 * b) w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ ans2W ↦
    let ans2 := decodeStream 5 (by omega) (WVec.ofList? 5) ans2W
    let cnts := ans2.map fun v ↦
      match v.toList with
      | [_, _, wCutL, wCutR, _] =>
        let iLo := min ((wCutR.val - 1) / G) M
        let iHi := min ((wCutL.val + G - 1) / G) M
        encodeNatWord w (iHi - iLo)
      | _ => encodeNatWord w 0
    packPair w cnts ans2W
  let p6 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, ans2W) := unpackPair mem
    let scs := decodeStream 2 (by omega)
      (fun l ↦ match l with | [c, off] => some (c, off) | _ => none) scanW
    let ans2 := decodeStream 5 (by omega) (WVec.ofList? 5) ans2W
    (ans2.zip scs).flatMap fun p ↦
      match p.1.toList with
      | [wJ, wq, wCutL, wCutR, _] =>
        let iLo := min ((wCutR.val - 1) / G) M
        p.2.1 :: (wvec6 wJ wq wCutL wCutR (encodeNatWord w iLo) p.2.2).toList
      | _ => []
  let p8 := fwReplicateWVec 6 m B L (4 * b) w hm
  let p9 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u repW ↦
    let vecs := decodeStream 6 (by omega) (WVec.ofList? 6) repW
    (vecs.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wJ, wq, wCutL, wCutR, wiLo, wOff] =>
        let gpos := u.val * (4 * b) + p.2
        let I := wiLo.val + (gpos - wOff.val)
        let rLo := max (I * G) (wCutR.val - 1)
        let rHi := max rLo (min ((I + 1) * G) wCutL.val)
        (wvec5 (encodeNatWord w I) wJ wq (encodeNatWord w rLo) (encodeNatWord w rHi)).toList
      | _ => [])
  p1.seq 1 <| p2.seq (Rlk + 2) <| p3.seq 1 <| p4.seq Rlk <|
    p5.seq 1 <| p6.seq (2 * L + 6) <| p7.seq 1 <| p8.seq (4 * L + 10) p9


/-- Correctness and space bound for `enumActiveFromColsProto`. -/
theorem enumActiveFromCols_correct_and_space {h G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h8n_w : 8 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : enumColsSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let M := m * qG
    let B_blk := cs_rest.prod * b
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let deltaCol : Fin (M + 1) → Fin h → ℤ := fun J k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (clampFin (h * B_blk) (cutCol J k - 1)) (subgridBound (h * B_blk) G J.val)
      else 0
    let colTable : Fin ((M + 1) * h) → WVec w 2 := fun idx ↦
      let J : Fin (M + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutCol J k)) (encodeBiasInt w n (deltaCol J k))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      (distArray ((qG + 1) * h) colTable u).flatMap WVec.toList
    let R := enumColsRounds cs.length L
    let S := enumColsSpace B L b
    let P := enumActiveFromColsProto h G qG b B L w cs hcs1
    let outVecs : Fin m → List (WVec w 5) := fun u ↦
      decodeStream 5 (by omega) (WVec.ofList? 5) (P.run init R u)
    let target5 : List (WVec w 5) := (activeTripleList (by omega) hB_blk σA' σB' G M).map fun t ↦
      let I := t.1; let J := t.2.1; let q := t.2.2
      let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
      let rLo := max (I.val * G) (cutR - 1)
      let rHi := max rLo (min ((I.val + 1) * G) cutL)
      wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
        (encodeNatWord w rLo) (encodeNatWord w rHi)
    (∀ u : Fin m, P.run init R u = (outVecs u).flatMap WVec.toList ∧ (outVecs u).length ≤ 4 * b) ∧
    ((List.finRange m).flatMap outVecs).Perm target5 ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hB_blk hEqN eN σA' σB' cutCol deltaCol colTable init R S P outVecs
    target5
  classical
  have hH : 0 < h := by omega
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hMG : M * G = h * B_blk := by
    rw [← hEqN]; dsimp only [n, M]; rw [hbEq]; ring
  have h8n_w' : 8 * n + 2 < 2 ^ w := h8n_w
  have hS_eq : S = 36 * ((L + 1) * B + 2) + 160 * b + 8 := rfl
  have hS_w' : 36 * ((L + 1) * B + 2) + 160 * b + 8 < 2 ^ w := hS_w
  let bT := (qG + 1) * h
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) hH
  have h2bT : 2 * bT ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    dsimp only [bT]; omega
  have hbT_le : bT ≤ b := by omega
  have hnT_le : (M + 1) * h ≤ m * bT := by
    have h1' : M + 1 ≤ m * (qG + 1) := by
      have : m * (qG + 1) = m * qG + m := by ring
      dsimp only [M]; omega
    calc (M + 1) * h ≤ (m * (qG + 1)) * h := Nat.mul_le_mul_right h h1'
      _ = m * bT := by dsimp only [bT]; ring
  have hmb_eq : m * b = n := rfl
  have hnT_w : (M + 1) * h < 2 ^ w := by
    have : m * bT ≤ m * b := Nat.mul_le_mul_left m hbT_le
    omega
  have hM_le_n : M ≤ n := by
    have : M ≤ M * G := Nat.le_mul_of_pos_right M hG
    omega
  have hh_w : h < 2 ^ w := by
    have h1' : h ≤ bT := Nat.le_mul_of_pos_left h (Nat.succ_pos qG)
    have h2' : b ≤ n := Nat.le_mul_of_pos_left b hm
    omega
  have hcut_le : ∀ J k, cutCol J k ≤ n + 1 := fun J k ↦ by
    have h1' := optCutFromCmp_le h (h * B_blk)
      (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    dsimp only [cutCol]; omega
  have hM_w : M ≤ 2 ^ w := by omega
  have hcut_w : ∀ J k, cutCol J k < 2 ^ w := fun J k ↦ lt_of_le_of_lt (hcut_le J k) (by omega)
  have hcolW_len : ∀ u, (init u).length ≤ 2 * b := fun u ↦ by
    dsimp only [init]; rw [length_flatMap_wvec]
    have h1' := distArray_length_le hbT colTable u
    change 2 * (distArray bT colTable u).length ≤ 2 * b; omega
  have hcolIdx_val : ∀ (J : Fin (M + 1)) (q : Fin h),
      colTable ⟨J.val * h + q.val, by
        have h1' : (J.val + 1) * h ≤ (M + 1) * h := Nat.mul_le_mul_right h J.isLt
        have h2' : (J.val + 1) * h = J.val * h + h := by ring
        have h3' := q.isLt; omega⟩ =
      wvec2 (encodeNatWord w (cutCol J q)) (encodeBiasInt w n (deltaCol J q)) := by
    intro J q
    dsimp only [colTable]
    have hdiv : (J.val * h + q.val) / h = J.val := by
      rw [mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt q.isLt, add_zero]
    have hmod : (J.val * h + q.val) % h = q.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hJ : ∀ hlt : (J.val * h + q.val) / h < M + 1,
        (⟨(J.val * h + q.val) / h, hlt⟩ : Fin (M + 1)) = J := fun _ ↦ Fin.ext hdiv
    have hq : ∀ hlt : (J.val * h + q.val) % h < h,
        (⟨(J.val * h + q.val) % h, hlt⟩ : Fin h) = q := fun _ ↦ Fin.ext hmod
    simp only [hJ, hq]
  have hcs2b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := hcs
  have hcs4b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 4 * b :=
    fun c hc ↦ ⟨(hcs c hc).1, le_trans (hcs c hc).2 (by omega)⟩
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u colW ↦
    let reqs1 := (List.finRange qG).flatMap fun dj ↦
      (List.finRange (h - 1)).flatMap fun q ↦
        let J := u.val * qG + dj.val
        [encodeNatWord w (J * h + q.val), encodeNatWord w J, encodeNatWord w q.val]
    packPair w (packPair w colW reqs1) colW
  let p2 := (fwMultiLookupWVec 2 2 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).withSaved Rlk
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ans1W, colW) := unpackPair mem
    let ans1 := decodeStream 4 (by omega) (WVec.ofList? 4) ans1W
    let reqs2 := ans1.flatMap fun v ↦
      match v.toList with
      | [wJ, wq, wCutL, _] =>
        [encodeNatWord w ((wJ.val + 1) * h + wq.val), wJ, wq, wCutL]
      | _ => []
    packPair w colW reqs2
  let p4 := fwMultiLookupWVec 2 3 (by omega) (by omega) cs hcs1 B L bT (4 * b) w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ ans2W ↦
    let ans2 := decodeStream 5 (by omega) (WVec.ofList? 5) ans2W
    let cnts := ans2.map fun v ↦
      match v.toList with
      | [_, _, wCutL, wCutR, _] =>
        let iLo := min ((wCutR.val - 1) / G) M
        let iHi := min ((wCutL.val + G - 1) / G) M
        encodeNatWord w (iHi - iLo)
      | _ => encodeNatWord w 0
    packPair w cnts ans2W
  let p6 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, ans2W) := unpackPair mem
    let scs := decodeStream 2 (by omega)
      (fun l ↦ match l with | [c, off] => some (c, off) | _ => none) scanW
    let ans2 := decodeStream 5 (by omega) (WVec.ofList? 5) ans2W
    (ans2.zip scs).flatMap fun p ↦
      match p.1.toList with
      | [wJ, wq, wCutL, wCutR, _] =>
        let iLo := min ((wCutR.val - 1) / G) M
        p.2.1 :: (wvec6 wJ wq wCutL wCutR (encodeNatWord w iLo) p.2.2).toList
      | _ => []
  let p8 := fwReplicateWVec 6 m B L (4 * b) w hm
  let p9 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u repW ↦
    let vecs := decodeStream 6 (by omega) (WVec.ofList? 6) repW
    (vecs.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wJ, wq, wCutL, wCutR, wiLo, wOff] =>
        let gpos := u.val * (4 * b) + p.2
        let I := wiLo.val + (gpos - wOff.val)
        let rLo := max (I * G) (wCutR.val - 1)
        let rHi := max rLo (min ((I + 1) * G) wCutL.val)
        (wvec5 (encodeNatWord w I) wJ wq (encodeNatWord w rLo) (encodeNatWord w rHi)).toList
      | _ => [])
  -- Step 1 & 2: lookup `colTable (J * h + q)`
  let reqs1 : Fin m → List (Fin ((M + 1) * h) × WVec w 2) := fun u ↦
    (List.finRange qG).flatMap fun dj ↦
      (List.finRange (h - 1)).map fun q ↦
        let J : Fin M := mulAddFin u dj
        let idx : Fin ((M + 1) * h) := ⟨J.val * h + q.val, by
          have h1' : (J.val + 1) * h ≤ (M + 1) * h :=
            Nat.mul_le_mul_right h (Nat.lt_succ_of_lt J.isLt)
          have h2' : (J.val + 1) * h = J.val * h + h := by ring
          have h3' := q.isLt; omega⟩
        (idx, wvec2 (encodeNatWord w J.val) (encodeNatWord w q.val))
  have hreqs1_len : ∀ u, (reqs1 u).length ≤ b := fun u ↦ by
    dsimp only [reqs1]
    rw [flatMap_const_len_length _ _ (h - 1) (fun _ _ ↦ by simp), List.length_finRange]
    have : qG * (h - 1) ≤ (qG + 1) * h := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hreqs1_enc : ∀ u,
      ((List.finRange qG).flatMap fun dj ↦
        (List.finRange (h - 1)).flatMap fun q ↦
          let J := u.val * qG + dj.val
          [encodeNatWord w (J * h + q.val), encodeNatWord w J, encodeNatWord w q.val]) =
      (reqs1 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList := fun u ↦ by
    dsimp only [reqs1]; rw [List.flatMap_assoc]
    refine List.flatMap_congr fun dj _ ↦ ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun q _ ↦ ?_
    simp [mulAddFin_val, wvec2_toList]
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (init u)
      ((reqs1 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList))
      (init u)
  have hp1_run : p1.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st1]; rw [hreqs1_enc u]
  have hp1_sp : p1.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hcolW_len u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [packPair_length, packPair_length,
          flatMap_const_len_length (reqs1 u) _ 3 (fun p _ ↦ by simp [p.2.hlen])]
        have h1' := hcolW_len u; have h2' := hreqs1_len u; rw [hS_eq]; omega)
  have hlk1 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 2) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 2 * b) ⟨b, by ring⟩ (by omega : bT + b ≤ 2 * b) cs hcs2b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega) (by omega) colTable reqs1 hreqs1_len
  let sLk1 := 2 * ((2 * 2 + 5) * ((L + 1) * B + 1 + 2 * b) + (2 + 2 + 2) * (2 * b)) + 1
  have hlk1W := MPCProtocol.withSaved_run_and_space h1 (by dsimp only [sLk1]; omega : sLk1 < 2 ^ w)
    hlk1.2.2 (saved := init) (sS := 2 * b) hcolW_len
  let ans1Vecs : Fin m → List (WVec w 4) := fun u ↦
    decodeStream 4 (by omega) (WVec.ofList? 4)
      ((fwMultiLookupWVec 2 2 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).run
        (fun v ↦ packPair w (init v)
          ((reqs1 v).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList))
        Rlk u)
  have hans1_len : ∀ u, (ans1Vecs u).length ≤ 2 * b := fun u ↦ (hlk1.1 u).2
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((ans1Vecs u).flatMap WVec.toList) (init u)
  have hp2_run : p2.run st1 (Rlk + 2) = st2 := by
    funext u; rw [hlk1W.1 u, (hlk1.1 u).1]
  have hp2_sp : p2.RespectsSpace st1 (Rlk + 2) S :=
    MPCProtocol.respectsSpace_mono hlk1W.2 (by rw [hS_eq]; dsimp only [sLk1]; omega)
  -- `ans1Vecs` global permutation
  let allJQ : List (Fin M × Fin h) := (List.finRange M).flatMap fun J ↦
    (List.finRange (h - 1)).map fun q ↦ (J, ⟨q.val, by omega⟩)
  have hflat_reqs1 :
      ((List.finRange m).flatMap reqs1).map (fun p ↦ WVec.append p.2 (colTable p.1)) =
      allJQ.map fun p ↦ wvec4 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
        (encodeNatWord w (cutCol p.1.castSucc p.2))
        (encodeBiasInt w n (deltaCol p.1.castSucc p.2)) := by
    have hfrM : List.finRange M = (List.finRange m).flatMap fun u ↦
        (List.finRange qG).map fun dj ↦ mulAddFin u dj := by
      have h1' : List.finRange M = List.ofFn (fun i : Fin M ↦ i) :=
        (List.ofFn_eq_map.trans (List.map_id' _)).symm
      rw [h1', ← distArray_flatMap_eq (m := m) (b := qG) (by omega) le_rfl (fun i : Fin M ↦ i)]
      refine List.flatMap_congr fun u _ ↦ distArray_eq_map_finRange (by omega) (fun i : Fin M ↦ i) u
    dsimp only [allJQ, reqs1]
    rw [hfrM, List.flatMap_assoc, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun u _ ↦ ?_
    rw [List.flatMap_map, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun dj _ ↦ ?_
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply]
    have hcol := hcolIdx_val (mulAddFin u dj).castSucc ⟨q.val, by omega⟩
    simp only [Fin.val_castSucc] at hcol
    apply WVec.ext
    rw [WVec.append_toList, wvec2_toList, wvec4_toList, hcol, wvec2_toList]
    rfl
  have hans1_perm : ((List.finRange m).flatMap ans1Vecs).Perm
      (allJQ.map fun p ↦ wvec4 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
        (encodeNatWord w (cutCol p.1.castSucc p.2))
        (encodeBiasInt w n (deltaCol p.1.castSucc p.2))) := by
    have h := hlk1.2.1; rw [hflat_reqs1] at h; exact h
  -- Step 3 & 4: lookup `colTable ((J + 1) * h + q)`
  have hans1_valid : ∀ u : Fin m, ∀ v ∈ ans1Vecs u,
      ∃ (J : Fin M) (q : Fin h), q.val + 1 < h ∧
        v = wvec4 (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w (cutCol J.castSucc q)) (encodeBiasInt w n (deltaCol J.castSucc q)) := by
    intro u v hv
    have hmem : v ∈ (List.finRange m).flatMap ans1Vecs :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    rw [hans1_perm.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨⟨J, q⟩, hJQ, rfl⟩
    simp only [allJQ, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hJQ
    rcases hJQ with ⟨J', q', hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨J', ⟨q'.val, by omega⟩, by dsimp only; omega, rfl⟩
  let toReq2 : WVec w 4 → Fin ((M + 1) * h) × WVec w 3 := fun v ↦
    match v.toList with
    | [wJ, wq, wCutL, _] =>
      let idxVal := (wJ.val + 1) * h + wq.val
      let idx : Fin ((M + 1) * h) :=
        if hlt : idxVal < (M + 1) * h then ⟨idxVal, hlt⟩ else ⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩
      (idx, wvec3 wJ wq wCutL)
    | _ => (⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩, WVec.zero w 3)
  let reqs2 : Fin m → List (Fin ((M + 1) * h) × WVec w 3) := fun u ↦ (ans1Vecs u).map toReq2
  have hreqs2_len : ∀ u, (reqs2 u).length ≤ 2 * b := fun u ↦ by
    dsimp only [reqs2]; rw [List.length_map]; exact (hlk1.1 u).2
  have htoReq2_valid : ∀ (J : Fin M) (q : Fin h) (d : Fin (2 ^ w)),
      let v := wvec4 (encodeNatWord w J.val) (encodeNatWord w q.val)
        (encodeNatWord w (cutCol J.castSucc q)) d
      toReq2 v = (⟨(J.val + 1) * h + q.val, by
          have h1' : (J.val + 1 + 1) * h ≤ (M + 1) * h :=
            Nat.mul_le_mul_right h (Nat.succ_le_succ J.isLt)
          have h2' : (J.val + 1 + 1) * h = (J.val + 1) * h + h := by ring
          have h3' := q.isLt; omega⟩,
        wvec3 (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w (cutCol J.castSucc q))) := by
    intro J q d
    have hlt : (J.val + 1) * h + q.val < (M + 1) * h := by
      have h1' : (J.val + 1 + 1) * h ≤ (M + 1) * h :=
        Nat.mul_le_mul_right h (Nat.succ_le_succ J.isLt)
      have h2' : (J.val + 1 + 1) * h = (J.val + 1) * h + h := by ring
      have h3' := q.isLt; omega
    dsimp only [toReq2]
    rw [wvec4_toList]; dsimp only []
    rw [encodeNatWord_val (lt_of_lt_of_le J.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
    simp only [hlt, ↓reduceDIte]
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (init u) ((reqs2 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  have hp3_run : p3.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3]
    have hl1 := hans1_len u
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; omega)]
    dsimp only []; rw [decodeStream_wvec (by omega)]; congr 1
    dsimp only [reqs2]; rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv ↦ ?_
    rcases hans1_valid u v hv with ⟨J, q, _, rfl⟩
    rw [htoReq2_valid]
    simp only [wvec4_toList, wvec3_toList,
      encodeNatWord_val (lt_of_lt_of_le J.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2]; rw [packPair_length, length_flatMap_wvec]
                  have := hans1_len u; have := hcolW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3]; rw [packPair_length,
          flatMap_const_len_length (reqs2 u) _ 4 (fun p _ ↦ by simp [p.2.hlen])]
        have := hcolW_len u; have := hreqs2_len u; rw [hS_eq]; omega)
  have hlk2 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 3) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 4 * b) ⟨2 * b, by ring⟩ (by omega : bT + 2 * b ≤ 4 * b) cs hcs4b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega) (by omega) colTable reqs2 hreqs2_len
  let ans2Vecs : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5) (p4.run st3 Rlk u)
  have hans2_len : ∀ u, (ans2Vecs u).length ≤ 4 * b := fun u ↦ (hlk2.1 u).2
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (ans2Vecs u).flatMap WVec.toList
  have hp4_run : p4.run st3 Rlk = st4 := funext fun u ↦ (hlk2.1 u).1
  have hp4_sp : p4.RespectsSpace st3 Rlk S :=
    MPCProtocol.respectsSpace_mono hlk2.2.2 (by rw [hS_eq]; omega)
  have hans2_perm : ((List.finRange m).flatMap ans2Vecs).Perm
      (allJQ.map fun p ↦ wvec5 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
        (encodeNatWord w (cutCol p.1.castSucc p.2))
        (encodeNatWord w (cutCol p.1.succ p.2))
        (encodeBiasInt w n (deltaCol p.1.succ p.2))) := by
    have h1' := hlk2.2.1
    have h2' : ((List.finRange m).flatMap reqs2).map (fun p ↦ WVec.append p.2 (colTable p.1)) =
        (((List.finRange m).flatMap ans1Vecs).map toReq2).map
          (fun p ↦ WVec.append p.2 (colTable p.1)) := by
      dsimp only [reqs2]; rw [← List.map_flatMap]
    rw [h2'] at h1'
    refine h1'.trans ((hans1_perm.map _).map _ |>.trans ?_)
    rw [List.map_map, List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun p _ ↦ ?_)
    simp only [Function.comp_apply, htoReq2_valid]
    have hcol := hcolIdx_val p.1.succ p.2
    simp only [Fin.val_succ] at hcol
    apply WVec.ext
    rw [WVec.append_toList, wvec3_toList, wvec5_toList, hcol, wvec2_toList]
    rfl
  have hans2_valid : ∀ u : Fin m, ∀ v ∈ ans2Vecs u,
      ∃ (J : Fin M) (q : Fin h), q.val + 1 < h ∧
        v = wvec5 (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w (cutCol J.castSucc q)) (encodeNatWord w (cutCol J.succ q))
          (encodeBiasInt w n (deltaCol J.succ q)) := by
    intro u v hv
    have hmem : v ∈ (List.finRange m).flatMap ans2Vecs :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    rw [hans2_perm.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨⟨J, q⟩, hJQ, rfl⟩
    simp only [allJQ, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hJQ
    rcases hJQ with ⟨J', q', hEq⟩
    simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    exact ⟨J', ⟨q'.val, by omega⟩, by dsimp only; omega, rfl⟩
  -- Step 5 & 6: prefix scan of active `I`-range counts
  let cntOf : WVec w 5 → ℕ := fun v ↦
    match v.toList with
    | [_, _, wCutL, wCutR, _] => min ((wCutL.val + G - 1) / G) M - min ((wCutR.val - 1) / G) M
    | _ => 0
  let iLoOf : WVec w 5 → ℕ := fun v ↦
    match v.toList with
    | [_, _, _, wCutR, _] => min ((wCutR.val - 1) / G) M
    | _ => 0
  let cnts : Fin m → List ℕ := fun u ↦ (ans2Vecs u).map cntOf
  have hcnt_jq : ∀ (J : Fin M) (q : Fin h),
      let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
      min ((cutL + G - 1) / G) M - min ((cutR - 1) / G) M =
        (Finset.univ.filter fun I : Fin M ↦
          SubgridIntersected hH hB_blk σA' σB' G q I.val J.val).card := by
    intro J q cutL cutR
    classical
    have hset : (Finset.univ.filter fun I : Fin M ↦
        SubgridIntersected hH hB_blk σA' σB' G q I.val J.val) =
        Finset.univ.filter fun I : Fin M ↦
          min ((cutR - 1) / G) M ≤ I.val ∧ I.val < min ((cutL + G - 1) / G) M := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := subgridIntersected_iff_cut hH hB_blk σA' σB' hG hMG q I.isLt J.isLt
      dsimp only at hiff; rw [hiff]
      have hI := I.isLt
      simp only [cutL, cutR, cutCol, Fin.val_castSucc, Fin.val_succ]; omega
    rw [hset]
    have hbij : (Finset.univ.filter fun I : Fin M ↦
          min ((cutR - 1) / G) M ≤ I.val ∧ I.val < min ((cutL + G - 1) / G) M).card =
        (Finset.Ico (min ((cutR - 1) / G) M) (min ((cutL + G - 1) / G) M)).card :=
      Finset.card_bij (fun I _ ↦ I.val)
        (fun I hI ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hI).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 (min_le_right _ _)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]
  have hcnt_sum_eq : ((List.finRange m).flatMap cnts).sum =
      (activeTripleList hH hB_blk σA' σB' G M).length := by
    classical
    have h1' : ((List.finRange m).flatMap cnts).sum =
        (((List.finRange m).flatMap ans2Vecs).map cntOf).sum := by
      dsimp only [cnts]; rw [List.map_flatMap]
    rw [h1', (hans2_perm.map cntOf).sum_eq, List.map_map]
    have h2' : (allJQ.map (cntOf ∘ fun p ↦ wvec5 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
          (encodeNatWord w (cutCol p.1.castSucc p.2)) (encodeNatWord w (cutCol p.1.succ p.2))
          (encodeBiasInt w n (deltaCol p.1.succ p.2)))).sum =
        ∑ J : Fin M, ∑ q : Fin (h - 1),
          (Finset.univ.filter fun I : Fin M ↦
            SubgridIntersected hH hB_blk σA' σB' G ⟨q.val, by omega⟩ I.val J.val).card := by
      dsimp only [allJQ]
      rw [List.map_flatMap, list_sum_flatMap]
      have hsum_fr : ∀ {k : ℕ} (f : Fin k → ℕ), ((List.finRange k).map f).sum = ∑ i : Fin k, f i :=
        fun f ↦ by
          rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
      rw [← hsum_fr]
      congr 1; refine List.map_congr_left fun J _ ↦ ?_
      rw [List.map_map, ← hsum_fr]
      congr 1; refine List.map_congr_left fun q _ ↦ ?_
      simp only [Function.comp_apply, cntOf, wvec5_toList,
        encodeNatWord_val (hcut_w _ _)]
      exact hcnt_jq J ⟨q.val, by omega⟩
    rw [h2']
    have hcard_all : (activeTripleList hH hB_blk σA' σB' G M).length =
        ∑ J : Fin M, ∑ q : Fin (h - 1),
          (Finset.univ.filter fun I : Fin M ↦
            SubgridIntersected hH hB_blk σA' σB' G ⟨q.val, by omega⟩ I.val J.val).card := by
      rw [← List.toFinset_card_of_nodup (activeTripleList_nodup hH hB_blk σA' σB' G M)]
      have hbi : (activeTripleList hH hB_blk σA' σB' G M).toFinset =
          (Finset.univ : Finset (Fin M)).biUnion fun J ↦
            (Finset.univ : Finset (Fin (h - 1))).biUnion fun q ↦
              (Finset.univ.filter fun I : Fin M ↦
                SubgridIntersected hH hB_blk σA' σB' G ⟨q.val, by omega⟩ I.val J.val).image
                fun I ↦ (I, J, ⟨q.val, by omega⟩) := by
        ext ⟨I, J, q⟩
        simp only [List.mem_toFinset, mem_activeTripleList_iff, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · intro ⟨hq, hint⟩
          exact ⟨J, ⟨q.val, by omega⟩, I, hint, rfl, rfl, Fin.ext rfl⟩
        · rintro ⟨J', q', I', hint, rfl, rfl, rfl⟩
          exact ⟨by dsimp only; omega, hint⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q _ ↦
            Finset.card_image_of_injective _ fun _ _ h' ↦ (Prod.mk.inj h').1
        · intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
          have hqv := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hEq).2).2
          dsimp only at hqv; exact hne (Fin.ext hqv.symm)
      · intro J₁ _ J₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1'⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2'⟩
        rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    exact hcard_all.symm
  have hcnt_sum_le : ((List.finRange m).flatMap cnts).sum ≤ m * b := by
    rw [hcnt_sum_eq]
    have h1' := activeTripleList_length_le hH hB_blk σA' σB' G M
    have h2' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : h * (2 * M) = m * (2 * qG * h) := by dsimp only [M]; ring
    have h4' : 2 * qG * h ≤ b := by
      have : 2 * qG * h ≤ 2 * (qG + 1) * h := Nat.mul_le_mul_right h (by omega)
      omega
    have h5' : m * (2 * qG * h) ≤ m * b := Nat.mul_le_mul_left m h4'
    omega
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((cnts u).map (encodeNatWord w)) (st4 u)
  have hp5_run : p5.run st4 1 = st5 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5, cnts]
    rw [decodeStream_wvec (by omega), List.map_map]; congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    rcases v with ⟨l, hl⟩
    match l, hl with
    | [a, b', c, d, e], _ => rfl
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st4]; rw [length_flatMap_wvec]
                  have := hans2_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5, st4, cnts]; rw [packPair_length, List.length_map, List.length_map,
          length_flatMap_wvec]; have := hans2_len u; rw [hS_eq]; omega)
  have hsc := fwPrefixScanExclNat_correct_and_space (b := 4 * b) hB hL hmL h2 hL_w hB_w
    cnts (fun u ↦ by dsimp only [cnts]; rw [List.length_map]; exact hans2_len u)
    (lt_of_le_of_lt hcnt_sum_le (by omega))
  let sSc := 4 * ((L + 1) * B + 1 + 4 * b)
  have hscW := MPCProtocol.withSaved_run_and_space h1 (by dsimp only [sSc]; omega : sSc < 2 ^ w)
    hsc.2 (saved := st4) (sS := 20 * b) (fun u ↦ by
      dsimp only [st4]; rw [length_flatMap_wvec]; have := hans2_len u; omega)
  let scPairs : Fin m → List (ℕ × ℕ) := fun u ↦
    scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun v ↦ (cnts v).sum) 0 u.val) (cnts u)
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) (st4 u)
  have hp6_run : p6.run st5 (2 * L + 6) = st6 := funext fun u ↦ by
    rw [hscW.1 u, hsc.1 u]
  have hp6_sp : p6.RespectsSpace st5 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hscW.2 (by rw [hS_eq]; dsimp only [sSc]; omega)
  -- Step 7 & 8: `fwReplicateWVec 6` with `b_rep = 4 * b`
  have hsc_flat : (List.finRange m).flatMap scPairs =
      scanListExcl (· + ·) 0 ((List.finRange m).flatMap cnts) := by
    have hfl : (fun v ↦ (cnts v).sum) = fun v ↦ (cnts v).foldl (· + ·) 0 :=
      funext fun v ↦ by rw [foldl_add_eq_add_sum, Nat.zero_add]
    dsimp only [scPairs]; rw [hfl]
    exact flatMap_scanListExcl (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero cnts
  have hsc_bnd : ∀ u : Fin m, ∀ p ∈ scPairs u, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := by
    intro u p hp
    have hmem : p ∈ scanListExcl (· + ·) 0 ((List.finRange m).flatMap cnts) := by
      rw [← hsc_flat]; exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hp⟩
    have hbnd : ∀ (l : List ℕ) (acc : ℕ), acc + l.sum ≤ m * b →
        ∀ q ∈ scanListExcl (· + ·) acc l, q.1 ≤ m * b ∧ q.2 ≤ m * b := by
      intro l; induction l with
      | nil => intro _ _ _ hq; simp [scanListExcl_nil] at hq
      | cons a t ih =>
        intro acc hacc q hq; rw [scanListExcl_cons, List.mem_cons] at hq
        simp only [List.sum_cons] at hacc
        rcases hq with rfl | ht
        · exact ⟨by omega, by omega⟩
        · exact ih (acc + a) (by omega) q ht
    have h := hbnd _ 0 (by simpa using hcnt_sum_le) p hmem
    exact ⟨by omega, by omega⟩
  let toRep : WVec w 5 × (ℕ × ℕ) → WVec w 6 × ℕ := fun p ↦
    match p.1.toList with
    | [wJ, wq, wCutL, wCutR, _] =>
      (wvec6 wJ wq wCutL wCutR (encodeNatWord w (min ((wCutR.val - 1) / G) M))
        (encodeNatWord w p.2.2), p.2.1)
    | _ => (WVec.zero w 6, 0)
  let repIn : Fin m → List (WVec w 6 × ℕ) := fun u ↦ ((ans2Vecs u).zip (scPairs u)).map toRep
  have hrepIn_len : ∀ u, (repIn u).length ≤ 4 * b := fun u ↦ by
    dsimp only [repIn]; rw [List.length_map, List.length_zip, scanListExcl_length]
    dsimp only [cnts]; rw [List.length_map, min_self]; exact hans2_len u
  have hrepIn_sum : (((List.finRange m).flatMap repIn).map Prod.snd).sum ≤ m * (4 * b) := by
    have h1' : ∀ u, ((repIn u).map Prod.snd) = cnts u := fun u ↦ by
      dsimp only [repIn]; rw [List.map_map]
      have hlen : (scPairs u).length = (ans2Vecs u).length := by
        dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
      have hfst : ((scPairs u).map Prod.fst) = cnts u := by
        have haux : ∀ (acc : ℕ) (l : List ℕ), (scanListExcl (· + ·) acc l).map Prod.fst = l := by
          intro acc l; induction l generalizing acc with
          | nil => simp [scanListExcl_nil]
          | cons a t ih => simp [scanListExcl_cons, ih]
        exact haux _ _
      rw [← hfst]
      refine List.ext_getElem (by simp [hlen]) fun i h1' h2' ↦ ?_
      have hi : i < (ans2Vecs u).length := by
        simp only [List.length_map, List.length_zip, hlen, min_self] at h1'; exact h1'
      simp only [List.getElem_map, List.getElem_zip, Function.comp_apply]
      rcases hans2_valid u (ans2Vecs u)[i] (List.getElem_mem hi) with ⟨J, q, _, hEq⟩
      dsimp only [toRep]; rw [hEq, wvec5_toList]
    have hflat_snd : ((List.finRange m).flatMap repIn).map Prod.snd =
        (List.finRange m).flatMap cnts := by
      rw [List.map_flatMap]; exact List.flatMap_congr fun u _ ↦ h1' u
    rw [hflat_snd]
    have : m * b ≤ m * (4 * b) := Nat.mul_le_mul_left m (by omega)
    omega
  let st7 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (repIn u).flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList
  have hp7_run : p7.run st6 1 = st7 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st6, st7]
    have hsc_len : ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]).length =
        2 * (ans2Vecs u).length := by
      rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl)]
      dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]; ring
    rw [unpackPair_packPair (by rw [hsc_len]; have := hans2_len u; omega)]
    dsimp only []; rw [decodeStream_wvec (by omega)]
    have hdec_sc : decodeStream 2 (by omega)
        (fun l ↦ match l with | [c, off] => some (c, off) | _ => none)
        ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) =
        (scPairs u).map fun p ↦ (encodeNatWord w p.1, encodeNatWord w p.2) := by
      have hmap : ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) =
          ((scPairs u).map fun p ↦ (encodeNatWord w p.1, encodeNatWord w p.2)).flatMap
            fun q ↦ [q.1, q.2] := by rw [List.flatMap_map]
      rw [hmap]
      exact decodeStream_flatMap_enc_of_good 2 (by omega) (fun _ ↦ True)
        (fun q : Fin (2 ^ w) × Fin (2 ^ w) ↦ [q.1, q.2])
        (fun l ↦ match l with | [c, off] => some (c, off) | _ => none)
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) _ (fun _ _ ↦ trivial)
    rw [hdec_sc]; dsimp only [repIn]; rw [List.flatMap_map]
    have hzip_map : (ans2Vecs u).zip ((scPairs u).map fun p ↦ (encodeNatWord w p.1,
      encodeNatWord w p.2)) =
        ((ans2Vecs u).zip (scPairs u)).map fun q ↦ (q.1, (encodeNatWord w q.2.1,
          encodeNatWord w q.2.2)) :=
      List.zip_map_right
    rw [hzip_map, List.flatMap_map]
    refine List.flatMap_congr fun q hq ↦ ?_
    have hv := List.of_mem_zip hq
    rcases hans2_valid u q.1 hv.1 with ⟨J, q', _, hEq⟩
    simp only [toRep, hEq, wvec5_toList]
  have hp7_sp : p7.RespectsSpace st6 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st6, st4]; rw [packPair_length,
          flatMap_const_len_length (scPairs u) _ 2 (fun _ _ ↦ rfl),
          length_flatMap_wvec]; dsimp only [scPairs, cnts]
        rw [scanListExcl_length, List.length_map]; have := hans2_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp7_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st7]
        rw [flatMap_const_len_length (repIn u) _ 7 (fun p _ ↦ by simp [p.1.hlen])]
        have := hrepIn_len u; rw [hS_eq]; omega)
  have h4mb_w : m * (4 * b) + 1 < 2 ^ w := by
    have : m * (4 * b) = 4 * n := by dsimp only [n]; ring
    omega
  have hrep := fwReplicateWVec_correct_and_space (k := 6) hm hB hL (by omega : 0 < 4 * b) hmL
    h10 hL_w hB_w h4mb_w repIn hrepIn_len hrepIn_sum
  let expanded : List (WVec w 6) :=
    ((List.finRange m).flatMap repIn).flatMap fun p ↦ List.replicate p.2 p.1
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray (4 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap WVec.toList
  have hp8_run : p8.run st7 (4 * L + 10) = st8 := funext hrep.1
  have hp8_sp : p8.RespectsSpace st7 (4 * L + 10) S :=
    MPCProtocol.respectsSpace_mono hrep.2 (by rw [hS_eq]; omega)
  -- Step 9: recover `(I, J, q, rLo, rHi)`
  let mk5 : WVec w 6 → ℕ → WVec w 5 := fun v gpos ↦
    match v.toList with
    | [wJ, wq, wCutL, wCutR, wiLo, wOff] =>
      let I := wiLo.val + (gpos - wOff.val)
      let rLo := max (I * G) (wCutR.val - 1)
      let rHi := max rLo (min ((I + 1) * G) wCutL.val)
      wvec5 (encodeNatWord w I) wJ wq (encodeNatWord w rLo) (encodeNatWord w rHi)
    | _ => WVec.zero w 5
  let res5 : Fin m → List (WVec w 5) := fun u ↦
    (distArray (4 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) u).zipIdx.map fun p ↦
      mk5 p.1 (u.val * (4 * b) + p.2)
  have hres5_len : ∀ u, (res5 u).length ≤ 4 * b := fun u ↦ by
    dsimp only [res5]; rw [List.length_map, List.length_zipIdx]
    exact distArray_length_le (by omega) _ u
  have hmem_zipIdx_fst : ∀ {α : Type} (l : List α) (k : ℕ) (x : α × ℕ),
      x ∈ l.zipIdx k → x.1 ∈ l := by
    intro α l; induction l with
    | nil => intro _ _ hx; simp at hx
    | cons a t ih =>
      intro k x hx; rw [List.zipIdx_cons, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (k + 1) x ht)
  have hp9_run : p9.run st8 1 = fun u ↦ (res5 u).flatMap WVec.toList := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st8, res5]
    rw [decodeStream_wvec (by omega), List.flatMap_map]
    refine List.flatMap_congr fun p hp ↦ ?_
    rcases p with ⟨p1, p2⟩
    have hmem : p1 ∈ expanded := by
      have h1' := hmem_zipIdx_fst _ 0 (p1, p2) hp
      rw [distArray_eq_drop_take (by omega)] at h1'
      have h2' := List.mem_of_mem_drop (List.mem_of_mem_take h1')
      rcases List.mem_ofFn.mp h2' with ⟨idx, rfl⟩
      exact List.getElem_mem idx.isLt
    rcases List.mem_flatMap.mp hmem with ⟨q', hq', hrep'⟩
    have hqeq := List.eq_of_mem_replicate hrep'; subst hqeq
    rcases List.mem_flatMap.mp hq' with ⟨u', _, hu'⟩
    rcases List.mem_map.mp hu' with ⟨r', hr', rfl⟩
    rcases hans2_valid u' r'.1 (List.of_mem_zip hr').1 with ⟨J, q, _, hEq⟩
    simp only [toRep, hEq, wvec5_toList, mk5, wvec6_toList]
  have hp9_sp : p9.RespectsSpace st8 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st8]; rw [length_flatMap_wvec]
                  have := distArray_length_le (by omega : 0 < 4 * b)
                    (fun i : Fin expanded.length ↦ expanded[i.val]) u
                  rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp9_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := hres5_len u; rw [hS_eq]; omega)
  -- Stitch all 9 phases
  have hRsplit : R =
    1 + ((Rlk + 2) + (1 + (Rlk + (1 + ((2 * L + 6) + (1 + ((4 * L + 10) + 1))))))) := by
    dsimp only [R, enumColsRounds, Rlk]; omega
  have hP_run : ∀ u, P.run init R u = (res5 u).flatMap WVec.toList := fun u ↦ by
    rw [hRsplit]; dsimp only [P]; unfold enumActiveFromColsProto
    change (p1.seq 1 (p2.seq (Rlk + 2) (p3.seq 1 (p4.seq Rlk (p5.seq 1 (p6.seq (2 * L + 6)
      (p7.seq 1 (p8.seq (4 * L + 10) p9)))))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      MPCProtocol.run_seq, hp7_run, MPCProtocol.run_seq, hp8_run, hp9_run]
  have hP_sp : P.RespectsSpace init R S := by
    rw [hRsplit]; dsimp only [P]; unfold enumActiveFromColsProto
    change (p1.seq 1 (p2.seq (Rlk + 2) (p3.seq 1 (p4.seq Rlk (p5.seq 1 (p6.seq (2 * L + 6)
      (p7.seq 1 (p8.seq (4 * L + 10) p9)))))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    refine MPCProtocol.respectsSpace_seq hp7_sp ?_; rw [hp7_run]
    refine MPCProtocol.respectsSpace_seq hp8_sp ?_; rw [hp8_run]
    exact hp9_sp
  have hout_eq : ∀ u, outVecs u = res5 u := fun u ↦ by
    dsimp only [outVecs]; rw [hP_run u, decodeStream_wvec (by omega)]
  -- Global permutation proof via `distArray_zipIdx_flatMap_eq` + `flatMap_replicate_zipIdx_eq`
  have hperm_out : ((List.finRange m).flatMap res5).Perm target5 := by
    have hexp_len : expanded.length ≤ m * (4 * b) := by
      dsimp only [expanded]
      rw [List.length_flatMap]
      simpa only [List.map_map, Function.comp_def, List.length_replicate] using hrepIn_sum
    have hflat_res : (List.finRange m).flatMap res5 =
        (expanded.zipIdx).map fun p ↦ mk5 p.1 p.2 := by
      dsimp only [res5]
      have h1' := distArray_zipIdx_flatMap_eq (by omega : 0 < 4 * b) hexp_len
        (fun i : Fin expanded.length ↦ expanded[i.val]) mk5
      rw [List.ofFn_getElem] at h1'
      exact h1'
    rw [hflat_res]
    -- Rewrite `expanded` as `(ansFlat.zip scFlat).flatMap ...`
    let ansFlat := (List.finRange m).flatMap ans2Vecs
    let lPair : List (WVec w 5 × ℕ) := ansFlat.map fun v ↦ (v, cntOf v)
    let scFlat := scanListExcl (· + ·) 0 (lPair.map Prod.snd)
    have hzip_flat : (List.finRange m).flatMap (fun u ↦ (ans2Vecs u).zip (scPairs u)) =
        ansFlat.zip scFlat := by
      have haux : ∀ l : List (Fin m),
          l.flatMap (fun u ↦ (ans2Vecs u).zip (scPairs u)) =
            (l.flatMap ans2Vecs).zip (l.flatMap scPairs) := by
        intro l; induction l with
        | nil => rfl
        | cons u t ih =>
          have hlen : (ans2Vecs u).length = (scPairs u).length := by
            dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
          simp only [List.flatMap_cons, List.zip_append hlen, ih]
      rw [haux, hsc_flat]
      congr 1; dsimp only [scFlat, lPair, ansFlat, cnts]
      rw [List.map_map, List.map_flatMap]; rfl
    have hexp_eq : expanded = ((lPair.zip scFlat).flatMap fun p ↦
        List.replicate p.2.1 (p.1.1, p.2.2)).map fun q ↦
          match q.1.toList with
          | [wJ, wq, wCutL, wCutR, _] =>
            wvec6 wJ wq wCutL wCutR (encodeNatWord w (min ((wCutR.val - 1) / G) M))
              (encodeNatWord w q.2)
          | _ => WVec.zero w 6 := by
      dsimp only [expanded, repIn]
      rw [← List.map_flatMap, hzip_flat, List.flatMap_map, List.map_flatMap]
      have hzip_l : lPair.zip scFlat =
        (ansFlat.zip scFlat).map fun p ↦ ((p.1, cntOf p.1), p.2) := by
        dsimp only [lPair]; exact List.zip_map_left
      rw [hzip_l, List.flatMap_map]
      refine List.flatMap_congr fun p _ ↦ ?_
      simp only [toRep]
      rcases p with ⟨⟨l, hl⟩, c, off⟩
      match l, hl with
      | [wJ, wq, wCutL, wCutR, wD], _ => simp [List.map_replicate]
    let pack5 : WVec w 5 → ℕ → WVec w 5 := fun v dI ↦
      match v.toList with
      | [wJ, wq, wCutL, wCutR, _] =>
        let I := min ((wCutR.val - 1) / G) M + dI
        let rLo := max (I * G) (wCutR.val - 1)
        let rHi := max rLo (min ((I + 1) * G) wCutL.val)
        wvec5 (encodeNatWord w I) wJ wq (encodeNatWord w rLo) (encodeNatWord w rHi)
      | _ => WVec.zero w 5
    have hmap_exp : (expanded.zipIdx).map (fun p ↦ mk5 p.1 p.2) =
        lPair.flatMap fun p ↦ (List.finRange p.2).map fun j ↦ pack5 p.1 j.val := by
      let rawExp := (lPair.zip scFlat).flatMap fun p ↦ List.replicate p.2.1 (p.1.1, p.2.2)
      let enc6 : WVec w 5 × ℕ → WVec w 6 := fun q ↦
        match q.1.toList with
        | [wJ, wq, wCutL, wCutR, _] =>
          wvec6 wJ wq wCutL wCutR (encodeNatWord w (min ((wCutR.val - 1) / G) M))
            (encodeNatWord w q.2)
        | _ => WVec.zero w 6
      have h1' : expanded = rawExp.map enc6 := hexp_eq
      rw [h1', List.zipIdx_map, List.map_map]
      have h2' := congrArg (List.map fun q : WVec w 5 × ℕ ↦ pack5 q.1 q.2)
        (flatMap_replicate_zipIdx_eq lPair 0)
      rw [List.map_map, List.map_flatMap] at h2'
      have h3' : ((rawExp.zipIdx).map ((fun p ↦ mk5 p.1 p.2) ∘ Prod.map enc6 id)) =
          ((rawExp.zipIdx).map (fun q ↦ pack5 q.1.1 (q.2 - q.1.2))) := by
        refine List.map_congr_left fun q hq ↦ ?_
        rcases q with ⟨q1, q2⟩
        have hmem_raw := hmem_zipIdx_fst _ 0 (q1, q2) hq
        rcases List.mem_flatMap.mp hmem_raw with ⟨r, hr, hrep'⟩
        have hreq := List.eq_of_mem_replicate hrep'
        have hr_mem := List.of_mem_zip hr
        have hsc_lt : r.2.2 < 2 ^ w := by
          have hscFlat_eq : scFlat = (List.finRange m).flatMap scPairs := by
            rw [hsc_flat]; dsimp only [scFlat, lPair, ansFlat, cnts]
            rw [List.map_map, List.map_flatMap]; rfl
          have : r.2 ∈ (List.finRange m).flatMap scPairs := hscFlat_eq ▸ hr_mem.2
          rcases List.mem_flatMap.mp this with ⟨u', _, hu'⟩
          exact (hsc_bnd u' r.2 hu').2
        have hv_mem : r.1.1 ∈ ansFlat := by
          rcases List.mem_map.mp hr_mem.1 with ⟨v, hv, hEq⟩
          rw [(Prod.mk.inj hEq).1.symm]; exact hv
        rcases List.mem_flatMap.mp hv_mem with ⟨u', _, hu'⟩
        rcases hans2_valid u' r.1.1 hu' with ⟨J, q', _, hEq⟩
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        dsimp only at hreq; rw [hreq]
        simp only [enc6, hEq, wvec5_toList, mk5, wvec6_toList, pack5,
          encodeNatWord_val hsc_lt,
          encodeNatWord_val (lt_of_le_of_lt (min_le_right _ M) (by omega : M < 2 ^ w))]
      rw [h3']; refine h2'.trans (List.flatMap_congr fun p _ ↦ by rw [List.map_map]; rfl)
    rw [hmap_exp]
    -- Apply `hans2_perm` to permute `lPair` to `allJQ`
    have hperm_lPair : lPair.Perm (allJQ.map fun p ↦
        (wvec5 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
          (encodeNatWord w (cutCol p.1.castSucc p.2))
          (encodeNatWord w (cutCol p.1.succ p.2))
          (encodeBiasInt w n (deltaCol p.1.succ p.2)),
         min ((cutCol p.1.castSucc p.2 + G - 1) / G) M -
           min ((cutCol p.1.succ p.2 - 1) / G) M)) := by
      refine (hans2_perm.map fun v ↦ (v, cntOf v)).trans (List.Perm.of_eq ?_)
      rw [List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      simp only [Function.comp_apply, cntOf, wvec5_toList,
        encodeNatWord_val (hcut_w _ _)]
    have hflat_perm : (lPair.flatMap fun p ↦ (List.finRange p.2).map fun j ↦ pack5 p.1 j.val).Perm
        (allJQ.flatMap fun p ↦
          let cutL := cutCol p.1.castSucc p.2; let cutR := cutCol p.1.succ p.2
          let iLo := min ((cutR - 1) / G) M; let iHi := min ((cutL + G - 1) / G) M
          (List.finRange (iHi - iLo)).map fun dI ↦
            let I := iLo + dI.val
            let rLo := max (I * G) (cutR - 1)
            let rHi := max rLo (min ((I + 1) * G) cutL)
            wvec5 (encodeNatWord w I) (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
              (encodeNatWord w rLo) (encodeNatWord w rHi)) := by
      refine (hperm_lPair.flatMap fun _ _ ↦ List.Perm.refl _).trans (List.Perm.of_eq ?_)
      rw [List.flatMap_map]
      refine List.flatMap_congr fun p _ ↦ List.map_congr_left fun dI _ ↦ ?_
      simp only [pack5, wvec5_toList,
        encodeNatWord_val (hcut_w _ _)]
    refine hflat_perm.trans ?_
    -- Both sides are images of `Fin M × Fin M × Fin h` active triples via the same function!
    let emit5 : Fin M × Fin M × Fin h → WVec w 5 := fun t ↦
      let I := t.1; let J := t.2.1; let q := t.2.2
      let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
      let rLo := max (I.val * G) (cutR - 1)
      let rHi := max rLo (min ((I.val + 1) * G) cutL)
      wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
        (encodeNatWord w rLo) (encodeNatWord w rHi)
    let lhsTriples : List (Fin M × Fin M × Fin h) :=
      allJQ.flatMap fun p ↦
        let cutL := cutCol p.1.castSucc p.2; let cutR := cutCol p.1.succ p.2
        let iLo := min ((cutR - 1) / G) M; let iHi := min ((cutL + G - 1) / G) M
        (List.finRange (iHi - iLo)).map fun dI ↦
          (⟨iLo + dI.val, by have := dI.isLt; have : iHi ≤ M := min_le_right _ _; omega⟩, p.1, p.2)
    have hlhs_map : (allJQ.flatMap fun p ↦
        let cutL := cutCol p.1.castSucc p.2; let cutR := cutCol p.1.succ p.2
        let iLo := min ((cutR - 1) / G) M; let iHi := min ((cutL + G - 1) / G) M
        (List.finRange (iHi - iLo)).map fun dI ↦
          let I := iLo + dI.val
          let rLo := max (I * G) (cutR - 1)
          let rHi := max rLo (min ((I + 1) * G) cutL)
          wvec5 (encodeNatWord w I) (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)
            (encodeNatWord w rLo) (encodeNatWord w rHi)) = lhsTriples.map emit5 := by
      dsimp only [lhsTriples, emit5]; rw [List.map_flatMap]
      refine List.flatMap_congr fun p _ ↦ by rw [List.map_map]; rfl
    rw [hlhs_map]
    refine List.Perm.map emit5 ?_
    have hnodup_allJQ : allJQ.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun J _ ↦ ?_, ?_⟩
      · exact (List.nodup_finRange (h - 1)).map fun _ _ h' ↦
          Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp only at this; exact this)
      · refine (List.nodup_finRange M).imp_of_mem fun {J₁ J₂} _ _ hne x hx1 hx2 ↦ ?_
        rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    have hnodup_lhs : lhsTriples.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun p _ ↦ ?_, ?_⟩
      · exact (List.nodup_finRange _).map fun a b h' ↦
          Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h').1; dsimp only at this; omega)
      · refine hnodup_allJQ.imp_of_mem fun {p₁ p₂} _ _ hne x hx1 hx2 ↦ ?_
        rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    refine (List.perm_ext_iff_of_nodup hnodup_lhs
      (activeTripleList_nodup hH hB_blk σA' σB' G M)).mpr ?_
    intro ⟨I, J, q⟩
    have hiff := subgridIntersected_iff_cut hH hB_blk σA' σB' hG hMG q I.isLt J.isLt
    dsimp only at hiff
    rw [mem_activeTripleList_iff, hiff]
    simp only [lhsTriples, allJQ, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨J', q'⟩, ⟨J'', q'', hJq⟩, dI, hI, hJe, hqe⟩
      rcases Prod.mk.inj hJq with ⟨rfl, rfl⟩
      subst hJe hqe
      refine ⟨by dsimp only; omega, ?_⟩
      have hIval : I.val = min ((cutCol J''.succ ⟨q''.val, by omega⟩ - 1) / G) M + dI.val :=
        congrArg Fin.val hI.symm
      have hdI := dI.isLt
      have hIlt := I.isLt
      simp only [cutCol, Fin.val_castSucc, Fin.val_succ] at hIval hdI ⊢; omega
    · rintro ⟨hq, h1', h2'⟩
      let q' : Fin (h - 1) := ⟨q.val, by omega⟩
      have hqeq : (⟨q'.val, by omega⟩ : Fin h) = q := Fin.ext rfl
      refine ⟨(J, q), ⟨J, q', Prod.ext rfl hqeq⟩, ?_⟩
      let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
      let iLo := min ((cutR - 1) / G) M; let iHi := min ((cutL + G - 1) / G) M
      have hdI : I.val - iLo < iHi - iLo := by
        have hIlt := I.isLt
        simp only [iLo, iHi, cutL, cutR, cutCol, Fin.val_castSucc, Fin.val_succ] at h1' h2' ⊢; omega
      refine ⟨⟨I.val - iLo, hdI⟩, Fin.ext ?_, rfl, rfl⟩
      simp only [iLo, cutR, cutCol, Fin.val_succ] at h1' ⊢; omega
  refine ⟨fun u ↦ ⟨by rw [hP_run u, hout_eq u], by rw [hout_eq u]; exact hres5_len u⟩, ?_, hP_sp⟩
  have hfl_eq : (List.finRange m).flatMap outVecs = (List.finRange m).flatMap res5 :=
    List.flatMap_congr fun u _ ↦ hout_eq u
  rw [hfl_eq]; exact hperm_out


end EnumActiveProtocols

end Papers.arxiv_2404_13486
