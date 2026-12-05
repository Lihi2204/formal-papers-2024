module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_11109.BraunHeap
public import Papers.arxiv_2402_11109.Defs
public import Papers.arxiv_2402_11109.MainAlgorithm
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `O(n log n)` Event-Driven Implementation of Algorithm `alg: main` on `Pow2MachineSpec`

This module formalizes the `O(n log n)` event-driven run-time analysis of Algorithm `alg: main`
and Algorithm `alg: type` (`main.tex:903-921`) on any normalized `Pow2MachineSpec`, tracked in
`Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

- `mainPow2RawTimed`: event-driven `TimeM ℕ` realization emitting raw batches `(jobIds, k, τ)`
  using `Cslib.Algorithms.Lean.TimeM.mergeSort`, `BraunHeap WaitingJob`, and per-type latest-batch
  tracking (`latest : List (Option (ℕ × ℕ))`).
- `mainPow2Timed`: `TimeM ℕ` realization returning `List (Batch ℕ ℕ)`.

## Main results

- `mainPow2RawTimed_spec`: `mainPow2RawTimed` matches `(mainPow2OnlineAlg M).run` with `Nodup` job
  lists, `≤ n` batches, `≤ n` total job occurrences, and `O(n log n)` ticks.
- `mainPow2Timed_spec`: `mainPow2Timed` outputs the exact same batch list as `mainPow2OnlineAlg`
  in `O(n log n)` ticks.
-/

public section

namespace Papers.arxiv_2402_11109

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open scoped List
open scoped Papers.arxiv_2402_11109

/-! ### Release-Time Keys and Sequential Type-Decision / Update Primitives -/

/-- Arrival-sorting key `(release, deadline, id)` for the event-driven simulation of Algorithm
`alg: main`. -/
private structure MainReleaseKey where
  release : ℕ
  deadline : ℕ
  id : ℕ
  deriving DecidableEq

private def MainReleaseKey.toWaitingJob (k : MainReleaseKey) : WaitingJob :=
  ⟨k.id, k.release, k.deadline⟩

private local instance instLinearOrderMainReleaseKey : LinearOrder MainReleaseKey :=
  LinearOrder.lift'
    (fun k : MainReleaseKey ↦ toLex (k.release, toLex (k.deadline, k.id)))
    fun a b h ↦ by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      cases a; cases b
      simp only [MainReleaseKey.mk.injEq]
      exact ⟨h.1, h.2.1, h.2.2⟩

private theorem mainReleaseKey_le_fst {a b : MainReleaseKey} (h : a ≤ b) :
    a.release ≤ b.release := by
  change toLex (a.release, toLex (a.deadline, a.id)) ≤
    toLex (b.release, toLex (b.deadline, b.id)) at h
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Helper adding `t` ticks to a `TimeM ℕ` computation without hiding recursive calls in bind. -/
private def addTimeMain {α : Type*} (t : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, t + m.time⟩

@[simp] private theorem addTimeMain_ret {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTimeMain t m).ret = m.ret := rfl

@[simp] private theorem addTimeMain_time {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTimeMain t m).time = t + m.time := rfl

private theorem mem_takeWhile_eq_true {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: tl, x, h => by
    simp only [List.takeWhile_cons] at h
    split_ifs at h with hp
    · rcases List.mem_cons.mp h with rfl | htl
      · exact hp
      · exact mem_takeWhile_eq_true htl
    · simp at h

private theorem head_dropWhile_eq_false {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {hd : α} {tl : List α}, l.dropWhile p = hd :: tl → p hd = false
  | [], _, _, h => by simp at h
  | a :: rest, hd, tl, h => by
    simp only [List.dropWhile_cons] at h
    cases hp : p a
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      exact h.1 ▸ hp
    · simp only [hp, ↓reduceIte] at h
      exact head_dropWhile_eq_false h

/-- Sequential `TimeM ℕ` implementation of the `while` loop in Algorithm `alg: type`: walks the
per-type latest-batch list `latest` (storing `some (τ(X_ℓ), τ'_ℓ)` at offset `ℓ - k`), charging
`1` tick per iteration (`k_out - k + 1` ticks total). -/
private def decideTypeTimed : List (Option (ℕ × ℕ)) → ℕ → ℕ → TimeM ℕ ℕ
  | [], k, _ => do ✓ return k
  | none :: _, k, _ => do ✓ return k
  | some (τ_k, minRel_k) :: tl, k, lo => do
    ✓
    if lo ≤ τ_k then
      decideTypeTimed tl (k + 1) (min lo minRel_k)
    else
      return k

private theorem decideTypeTimed_ge_and_time :
    ∀ (latest : List (Option (ℕ × ℕ))) (k lo : ℕ),
      k ≤ (decideTypeTimed latest k lo).ret ∧
      (decideTypeTimed latest k lo).time = (decideTypeTimed latest k lo).ret - k + 1
  | [], k, _ => by simp [decideTypeTimed]
  | none :: _, k, _ => by simp [decideTypeTimed]
  | some (τ_k, minRel_k) :: tl, k, lo => by
    by_cases hle : lo ≤ τ_k
    · obtain ⟨hge, htime⟩ := decideTypeTimed_ge_and_time tl (k + 1) (min lo minRel_k)
      simp only [decideTypeTimed, hle, ↓reduceIte, ret_bind, time_bind, time_tick, htime]
      exact ⟨by omega, by omega⟩
    · simp [decideTypeTimed, hle]

private theorem decideTypeTimed_eq_decideTypeLoop (hist : List BatchRecord) :
    ∀ (latest : List (Option (ℕ × ℕ))) (fuel k lo : ℕ) (prev : Option BatchRecord),
      (∀ i : ℕ, latest[i]?.join =
        (findLatestOfType hist (k + i)).map fun r ↦ (r.batch.time, r.minRelease)) →
      (decideTypeTimed latest k lo).ret - k ≤ fuel →
      (decideTypeTimed latest k lo).ret = (decideTypeLoop hist fuel k lo prev).1
  | [], fuel, k, lo, prev, hmatch, _ => by
    cases fuel with
    | zero => simp [decideTypeTimed, decideTypeLoop_zero]
    | succ f =>
      have h0 := hmatch 0
      simp only [List.getElem?_nil, Option.join_none, add_zero] at h0
      have hnone : findLatestOfType hist k = none := by
        cases hf : findLatestOfType hist k <;> simp [hf] at h0 ⊢
      simp [decideTypeTimed, decideTypeLoop_succ, hnone]
  | none :: tl, fuel, k, lo, prev, hmatch, _ => by
    cases fuel with
    | zero => simp [decideTypeTimed, decideTypeLoop_zero]
    | succ f =>
      have h0 := hmatch 0
      simp only [List.getElem?_cons_zero, Option.join_some, add_zero] at h0
      have hnone : findLatestOfType hist k = none := by
        cases hf : findLatestOfType hist k <;> simp [hf] at h0 ⊢
      simp [decideTypeTimed, decideTypeLoop_succ, hnone]
  | some (τ_k, minRel_k) :: tl, fuel, k, lo, prev, hmatch, hfuel => by
    have h0 := hmatch 0
    simp only [List.getElem?_cons_zero, Option.join_some, add_zero] at h0
    cases hfind : findLatestOfType hist k with
    | none => simp [hfind] at h0
    | some r =>
      rw [hfind] at h0
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
      rcases h0 with ⟨rfl, rfl⟩
      by_cases hle : lo ≤ r.batch.time
      · have hge := (decideTypeTimed_ge_and_time tl (k + 1) (min lo r.minRelease)).1
        have hret : (decideTypeTimed (some (r.batch.time, r.minRelease) :: tl) k lo).ret =
            (decideTypeTimed tl (k + 1) (min lo r.minRelease)).ret := by
          simp [decideTypeTimed, hle]
        rw [hret] at hfuel ⊢
        cases fuel with
        | zero => omega
        | succ f =>
          rw [decideTypeLoop_succ, hfind]
          simp only [hle, ↓reduceIte]
          apply decideTypeTimed_eq_decideTypeLoop hist tl f (k + 1) (min lo r.minRelease) (some r)
          · intro i
            have hi := hmatch (i + 1)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using hi
          · omega
      · cases fuel with
        | zero => simp [decideTypeTimed, hle, decideTypeLoop_zero]
        | succ f => simp [decideTypeTimed, hle, decideTypeLoop_succ, hfind]

private theorem findLatestOfType_some_mem (l : List BatchRecord) (j : ℕ) (r : BatchRecord)
    (hf : findLatestOfType l j = some r) : r ∈ l ∧ r.batch.machineType = j := by
  induction l using List.reverseRecOn with
  | nil => simp at hf
  | append_singleton init a ih =>
    rw [findLatestOfType_append_singleton] at hf
    split_ifs at hf with hty
    · cases Option.some.inj hf
      exact ⟨List.mem_append_right _ (List.mem_singleton_self _), hty⟩
    · obtain ⟨hm, ht⟩ := ih hf
      exact ⟨List.mem_append_left _ hm, ht⟩

private theorem decideTypeTimed_le_length (hist : List BatchRecord) :
    ∀ (latest : List (Option (ℕ × ℕ))) (k lo : ℕ),
      (∀ i : ℕ, latest[i]?.join =
        (findLatestOfType hist (k + i)).map fun r ↦ (r.batch.time, r.minRelease)) →
      ∀ j : ℕ, k ≤ j → j < (decideTypeTimed latest k lo).ret →
        ∃ r ∈ hist, r.batch.machineType = j
  | [], _, _, _, j, hkj, hlt => by simp [decideTypeTimed] at hlt; omega
  | none :: _, _, _, _, j, hkj, hlt => by simp [decideTypeTimed] at hlt; omega
  | some (τ_k, minRel_k) :: tl, k, lo, hmatch, j, hkj, hlt => by
    by_cases hle : lo ≤ τ_k
    · simp only [decideTypeTimed, hle, ↓reduceIte, ret_bind] at hlt
      rcases Nat.eq_or_lt_of_le hkj with rfl | hgt
      · have h0 := hmatch 0
        simp only [List.getElem?_cons_zero, Option.join_some, add_zero] at h0
        cases hfind : findLatestOfType hist k with
        | none => rw [hfind] at h0; simp at h0
        | some r =>
          obtain ⟨hm, ht⟩ := findLatestOfType_some_mem hist k r hfind
          exact ⟨r, hm, ht⟩
      · exact decideTypeTimed_le_length hist tl (k + 1) (min lo minRel_k)
          (fun i ↦ by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmatch (i + 1)) j hgt hlt
    · simp [decideTypeTimed, hle] at hlt; omega

private theorem decideTypeTimed_zero_le_hist_length (hist : List BatchRecord)
    (latest : List (Option (ℕ × ℕ))) (lo : ℕ)
    (hmatch : ∀ i : ℕ, latest[i]?.join =
      (findLatestOfType hist i).map fun r ↦ (r.batch.time, r.minRelease)) :
    (decideTypeTimed latest 0 lo).ret ≤ hist.length := by
  have hsub : Finset.range (decideTypeTimed latest 0 lo).ret ⊆
      (hist.map fun r ↦ r.batch.machineType).toFinset := by
    intro j hj
    have hlt : j < (decideTypeTimed latest 0 lo).ret := Finset.mem_range.mp hj
    obtain ⟨r, hr, rfl⟩ := decideTypeTimed_le_length hist latest 0 lo
      (by simpa using hmatch) j (Nat.zero_le _) hlt
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  calc
    (decideTypeTimed latest 0 lo).ret
      = (Finset.range (decideTypeTimed latest 0 lo).ret).card := (Finset.card_range _).symm
    _ ≤ (hist.map fun r ↦ r.batch.machineType).toFinset.card := Finset.card_le_card hsub
    _ ≤ (hist.map fun r ↦ r.batch.machineType).length := List.toFinset_card_le _
    _ = hist.length := List.length_map _

/-- Sequentially update index `k` in `latest` to `some val`, padding with `none` if needed,
charging `k + 1` ticks. -/
private def updateLatestTimed :
    List (Option (ℕ × ℕ)) → ℕ → ℕ × ℕ → TimeM ℕ (List (Option (ℕ × ℕ)))
  | [], 0, val => do ✓ return [some val]
  | [], k + 1, val => do
    ✓
    let tl ← updateLatestTimed [] k val
    return none :: tl
  | _ :: tl, 0, val => do ✓ return some val :: tl
  | x :: tl, k + 1, val => do
    ✓
    let tl' ← updateLatestTimed tl k val
    return x :: tl'

private theorem updateLatestTimed_spec :
    ∀ (latest : List (Option (ℕ × ℕ))) (k : ℕ) (val : ℕ × ℕ),
      (updateLatestTimed latest k val).time = k + 1 ∧
      ∀ i : ℕ, (updateLatestTimed latest k val).ret[i]?.join =
        if i = k then some val else latest[i]?.join
  | [], 0, val => by
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i <;> simp [updateLatestTimed]
  | [], k + 1, val => by
    obtain ⟨ht, hget⟩ := updateLatestTimed_spec [] k val
    refine ⟨by simp [updateLatestTimed, ht]; omega, fun i ↦ ?_⟩
    cases i with
    | zero => simp [updateLatestTimed]
    | succ i' =>
      simp only [updateLatestTimed, ret_bind, ret_pure, List.getElem?_cons_succ, hget i',
        Nat.succ.injEq, List.getElem?_nil]
  | x :: tl, 0, val => by
    refine ⟨rfl, fun i ↦ ?_⟩
    cases i <;> simp [updateLatestTimed]
  | x :: tl, k + 1, val => by
    obtain ⟨ht, hget⟩ := updateLatestTimed_spec tl k val
    refine ⟨by simp [updateLatestTimed, ht]; omega, fun i ↦ ?_⟩
    cases i with
    | zero => simp [updateLatestTimed]
    | succ i' =>
      simp only [updateLatestTimed, ret_bind, ret_pure, List.getElem?_cons_succ, hget i',
        Nat.succ.injEq]

/-! ### Timed Batch Extraction from `BraunHeap WaitingJob` -/

/-- Pop up to `cap` EDF-minimum waiting jobs from a `BraunHeap WaitingJob`, returning them in
sorted order, updated earliest release time `minRel`, and the remaining `BraunHeap`. -/
private def popBatchTimed :
    BraunHeap WaitingJob → ℕ → ℕ → TimeM ℕ (List WaitingJob × ℕ × BraunHeap WaitingJob)
  | h, 0, minRel => do ✓ return ([], minRel, h)
  | .leaf, _ + 1, minRel => do ✓ return ([], minRel, .leaf)
  | .node w l r, cap + 1, minRel => do
    ✓
    let ex ← BraunHeap.extractMin (.node w l r)
    match ex with
    | none => return ([], minRel, .leaf)
    | some (x, h') =>
      let res ← popBatchTimed h' cap (min minRel x.release)
      return (x :: res.1, res.2.1, res.2.2)

private theorem finset_sort_eq_cons_of_min {W W' : Finset WaitingJob} {x : WaitingJob}
    (hx_not : x ∉ W') (hins : W = insert x W') (hmin : ∀ y ∈ W', x ≤ y) :
    W.sort (· ≤ ·) = x :: W'.sort (· ≤ ·) := by
  have hL_nd : (x :: W'.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun hm ↦ hx_not ((Finset.mem_sort (· ≤ ·)).mp hm), Finset.sort_nodup W' (· ≤ ·)⟩
  have hperm : W.sort (· ≤ ·) ~ x :: W'.sort (· ≤ ·) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup W (· ≤ ·)) hL_nd]
    intro y
    simp only [Finset.mem_sort, hins, Finset.mem_insert, List.mem_cons]
  have hpw : (x :: W'.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    exact ⟨fun y hy ↦ hmin y ((Finset.mem_sort (· ≤ ·)).mp hy), Finset.pairwise_sort W' (· ≤ ·)⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (Finset.pairwise_sort W (· ≤ ·)) hpw hperm

private theorem popBatchTimed_spec (n : ℕ) :
    ∀ (cap : ℕ) (h : BraunHeap WaitingJob) (minRel : ℕ),
      h.IsBraun → h.IsHeap → h.toMultiset.Nodup → h.size ≤ n →
      let res := (popBatchTimed h cap minRel).ret
      let taken := res.1
      let minRel' := res.2.1
      let h' := res.2.2
      taken = (h.toMultiset.toFinset.sort (· ≤ ·)).take cap ∧
      minRel' = minReleaseList taken minRel ∧
      h'.IsBraun ∧ h'.IsHeap ∧ h'.toMultiset.Nodup ∧
      h'.toMultiset.toFinset = h.toMultiset.toFinset \ taken.toFinset ∧
      h'.size + taken.length = h.size ∧
      (popBatchTimed h cap minRel).time ≤ taken.length * (2 * Nat.clog 2 (n + 1) + 4) + 1
  | 0, h, minRel, hB, hH, hnd, _ => by
    simp [popBatchTimed, hB, hH, hnd]
  | _ + 1, .leaf, minRel, _, _, _, _ => by
    simp [popBatchTimed]
  | cap + 1, .node w l r, minRel, hB, hH, hnd, hsz => by
    obtain ⟨x, h₁, hex, h'ms, h'min, h'B, h'H, h'time⟩ :=
      BraunHeap.extractMin_spec (t := BraunHeap.node w l r) (by simp) hB hH
    have hnd_cons : (x ::ₘ h₁.toMultiset).Nodup := h'ms ▸ hnd
    have hx_not_h₁ : x ∉ h₁.toMultiset := (Multiset.nodup_cons.mp hnd_cons).1
    have h₁_nd : h₁.toMultiset.Nodup := (Multiset.nodup_cons.mp hnd_cons).2
    have h₁_sz : h₁.size + 1 = (BraunHeap.node w l r).size := by
      have hc := congrArg Multiset.card h'ms
      simp only [BraunHeap.card_toMultiset, Multiset.card_cons] at hc
      omega
    have hx_not_fin : x ∉ h₁.toMultiset.toFinset := by
      simpa [Multiset.mem_toFinset] using hx_not_h₁
    have hins : (BraunHeap.node w l r).toMultiset.toFinset = insert x h₁.toMultiset.toFinset := by
      ext y; simp [h'ms]
    have hmin_fin : ∀ y ∈ h₁.toMultiset.toFinset, x ≤ y := fun y hy ↦
      h'min y (Multiset.mem_toFinset.mp hy)
    have hsort_eq : (BraunHeap.node w l r).toMultiset.toFinset.sort (· ≤ ·) =
        x :: h₁.toMultiset.toFinset.sort (· ≤ ·) :=
      finset_sort_eq_cons_of_min hx_not_fin hins hmin_fin
    obtain ⟨ih_taken, ih_min, ih_B, ih_H, ih_nd, ih_fin, ih_sz, ih_time⟩ :=
      popBatchTimed_spec n cap h₁ (min minRel x.release) h'B h'H h₁_nd (by omega)
    have hret_eq : (popBatchTimed (.node w l r) (cap + 1) minRel).ret =
        (x :: (popBatchTimed h₁ cap (min minRel x.release)).ret.1,
         (popBatchTimed h₁ cap (min minRel x.release)).ret.2.1,
         (popBatchTimed h₁ cap (min minRel x.release)).ret.2.2) := by
      simp [popBatchTimed, hex]
    have htime_eq : (popBatchTimed (.node w l r) (cap + 1) minRel).time =
        1 + (BraunHeap.extractMin (.node w l r)).time +
          (popBatchTimed h₁ cap (min minRel x.release)).time := by
      simp [popBatchTimed, hex, add_assoc]
    have hlog_le : Nat.clog 2 (BraunHeap.node w l r).size ≤ Nat.clog 2 (n + 1) :=
      Nat.clog_mono_right 2 (by omega)
    dsimp only
    rw [hret_eq]
    refine ⟨?_, ?_, ih_B, ih_H, ih_nd, ?_, ?_, ?_⟩
    · rw [hsort_eq, List.take_succ_cons, ih_taken]
    · rw [minReleaseList_cons, ih_min]
    · rw [ih_fin, hins, List.toFinset_cons]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hy1, hy2⟩
        exact ⟨Or.inr hy1, fun hy3 ↦ hy3.elim (fun hxy ↦ hx_not_fin (hxy ▸ hy1)) hy2⟩
      · rintro ⟨rfl | hy1, hy2⟩
        · exact absurd (Or.inl rfl) hy2
        · exact ⟨hy1, fun hy3 ↦ hy2 (Or.inr hy3)⟩
    · simp only [List.length_cons]; omega
    · rw [htime_eq]
      simp only [List.length_cons]
      nlinarith [h'time, ih_time, hlog_le]

/-! ### Timed Arrival Insertion and Event-Driven Main Loop -/

private def insertArrivalsMain (τ : ℕ) :
    List MainReleaseKey → BraunHeap WaitingJob →
      TimeM ℕ (List MainReleaseKey × BraunHeap WaitingJob)
  | [], h => do ✓ return ([], h)
  | k :: rest, h =>
    if k.release = τ then do
      ✓
      let h' ← BraunHeap.insert k.toWaitingJob h
      insertArrivalsMain τ rest h'
    else do
      ✓
      return (k :: rest, h)

private theorem insertArrivalsMain_spec (n : ℕ) (τ : ℕ) :
    ∀ (xs : List MainReleaseKey) (h : BraunHeap WaitingJob),
      h.IsBraun → h.IsHeap → xs.length + h.size ≤ n →
      let res := (insertArrivalsMain τ xs h).ret
      let taken := xs.takeWhile fun k ↦ k.release == τ
      res.1 = xs.dropWhile (fun k ↦ k.release == τ) ∧
      res.2.IsBraun ∧ res.2.IsHeap ∧
      res.2.toMultiset = h.toMultiset + ↑(taken.map MainReleaseKey.toWaitingJob) ∧
      res.1.length + res.2.size = xs.length + h.size ∧
      (insertArrivalsMain τ xs h).time ≤ taken.length * (Nat.clog 2 (n + 1) + 2) + 1
  | [], h, hB, hH, _ => by simp [insertArrivalsMain, hB, hH]
  | k :: rest, h, hB, hH, hle => by
    by_cases heq : k.release = τ
    · have h'B := BraunHeap.isBraun_insert k.toWaitingJob hB
      have h'H := BraunHeap.isHeap_insert k.toWaitingJob hH
      have h'ms := BraunHeap.toMultiset_insert k.toWaitingJob h
      have h't := BraunHeap.insert_time_le k.toWaitingJob hB
      have h'sz := BraunHeap.size_insert k.toWaitingJob h
      obtain ⟨ih_rem, ih_B, ih_H, ih_ms, ih_sz, ih_t⟩ :=
        insertArrivalsMain_spec n τ rest (BraunHeap.insert k.toWaitingJob h).ret h'B h'H
          (by simp only [List.length_cons] at hle; omega)
      have hret : (insertArrivalsMain τ (k :: rest) h).ret =
          (insertArrivalsMain τ rest (BraunHeap.insert k.toWaitingJob h).ret).ret := by
        simp [insertArrivalsMain, heq]
      have htime : (insertArrivalsMain τ (k :: rest) h).time =
          1 + (BraunHeap.insert k.toWaitingJob h).time +
            (insertArrivalsMain τ rest (BraunHeap.insert k.toWaitingJob h).ret).time := by
        simp [insertArrivalsMain, heq, add_assoc]
      have hlog : Nat.clog 2 (h.size + 1) ≤ Nat.clog 2 (n + 1) :=
        Nat.clog_mono_right 2 (by simp only [List.length_cons] at hle; omega)
      simp only [hret, List.takeWhile_cons, List.dropWhile_cons, heq, beq_self_eq_true, ↓reduceIte]
      refine ⟨ih_rem, ih_B, ih_H, ?_, ?_, ?_⟩
      · rw [ih_ms, h'ms, List.map_cons, Multiset.cons_add, ← Multiset.add_cons]
        rfl
      · simp only [List.length_cons]; omega
      · rw [htime]
        simp only [List.length_cons]
        nlinarith [h't, ih_t, hlog]
    · have hne : (k.release == τ) = false := beq_false_of_ne heq
      simp [insertArrivalsMain, heq, hne, hB, hH]

/-- Helper deciding whether to process the next arrival `k` before dispatching from `h`. -/
private def shouldInsertMain (k : MainReleaseKey) : BraunHeap WaitingJob → Bool
  | .leaf => true
  | .node w _ _ => decide (k.release ≤ w.deadline)

/-- Single dispatch step at time `τ = jstar.deadline` for a nonempty heap `h = .node jstar l r`:
decides type `k` via `decideTypeTimed`, pops up to `M.capacity k` jobs via `popBatchTimed`,
and updates `latest` via `updateLatestTimed`. -/
private def dispatchOneTimed (M : Pow2MachineSpec) (jstar : WaitingJob)
    (l r : BraunHeap WaitingJob) (latest : List (Option (ℕ × ℕ))) :
    TimeM ℕ ((List ℕ × ℕ × ℕ) × BraunHeap WaitingJob × List (Option (ℕ × ℕ))) := do
  ✓
  let k ← decideTypeTimed latest 0 jstar.release
  let res ← popBatchTimed (.node jstar l r) (M.capacity k) jstar.release
  let taken := res.1
  let minRel := res.2.1
  let h' := res.2.2
  let latest' ← updateLatestTimed latest k (jstar.deadline, minRel)
  return ((taken.map WaitingJob.id, k, jstar.deadline), h', latest')

/-- Event-driven main loop simulating Algorithm `alg: main` on sorted arrivals `xs`, EDF min-heap
`h`, and sequential per-type latest-batch list `latest`, emitting raw batches `(jobIds, k, τ)`. -/
private def mainEventLoop (M : Pow2MachineSpec) :
    List MainReleaseKey → BraunHeap WaitingJob → List (Option (ℕ × ℕ)) →
      TimeM ℕ (List (List ℕ × ℕ × ℕ))
  | [], .leaf, _ => do ✓ return []
  | [], .node jstar l r, latest =>
    let d := dispatchOneTimed M jstar l r latest
    if hlt : d.ret.2.1.size < (BraunHeap.node jstar l r).size then
      let tail := mainEventLoop M [] d.ret.2.1 d.ret.2.2
      addTimeMain (1 + d.time) ⟨d.ret.1 :: tail.ret, tail.time⟩
    else
      addTimeMain (1 + d.time) ⟨[d.ret.1], 0⟩
  | k :: rest, h, latest =>
    if _hsi : shouldInsertMain k h = true then
      let ins := insertArrivalsMain k.release (k :: rest) h
      addTimeMain (1 + ins.time) (mainEventLoop M ins.ret.1 ins.ret.2 latest)
    else
      match _hh : h with
      | .leaf => do ✓ return []
      | .node jstar l r =>
        let d := dispatchOneTimed M jstar l r latest
        if hlt : d.ret.2.1.size < (BraunHeap.node jstar l r).size then
          let tail := mainEventLoop M (k :: rest) d.ret.2.1 d.ret.2.2
          addTimeMain (1 + d.time) ⟨d.ret.1 :: tail.ret, tail.time⟩
        else
          addTimeMain (1 + d.time) ⟨[d.ret.1], 0⟩
termination_by xs h _ => 2 * xs.length + h.size
decreasing_by
  · simpa [d] using hlt
  · have hstep : ∀ (xs : List MainReleaseKey) (hh : BraunHeap WaitingJob),
        (insertArrivalsMain k.release xs hh).ret.1.length +
          (insertArrivalsMain k.release xs hh).ret.2.size = xs.length + hh.size := by
      intro xs hh
      induction xs generalizing hh with
      | nil => simp [insertArrivalsMain]
      | cons a tl ih =>
        by_cases heq : a.release = k.release
        · simp only [insertArrivalsMain, heq, ↓reduceIte, ret_bind]
          have hsz := BraunHeap.size_insert a.toWaitingJob hh
          have := ih (BraunHeap.insert a.toWaitingJob hh).ret
          simp only [List.length_cons] at this ⊢; omega
        · simp [insertArrivalsMain, heq]
    have hcons :
        (insertArrivalsMain k.release (k :: rest) h).ret.1.length < (k :: rest).length := by
      have hle : ∀ (xs : List MainReleaseKey) (hh : BraunHeap WaitingJob),
          (insertArrivalsMain k.release xs hh).ret.1.length ≤ xs.length := by
        intro xs hh
        induction xs generalizing hh with
        | nil => simp [insertArrivalsMain]
        | cons a tl ih =>
          by_cases heq : a.release = k.release
          · simp only [insertArrivalsMain, heq, ↓reduceIte, ret_bind, List.length_cons]
            exact Nat.le_succ_of_le (ih _)
          · simp [insertArrivalsMain, heq]
      simp only [insertArrivalsMain, ↓reduceIte, ret_bind, List.length_cons]
      exact Nat.lt_succ_of_le (hle rest _)
    have hsum := hstep (k :: rest) h
    omega
  · have hlt' : (dispatchOneTimed M jstar l r latest).ret.2.1.size <
        (BraunHeap.node jstar l r).size := hlt
    omega

/-! ### Exact Simulation Equivalence & `O(n log n)` Runtime Proof -/

/-- Execute `mainPow2OnlineAlg M` starting from state `st` at time `t` through `T_end` inclusive. -/
private def stepMainFrom (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ)) (T_end : ℕ) :
    ℕ → MainState → MainState
  | t, st =>
    if ht : t ≤ T_end then
      let st' := ((mainPow2OnlineAlg M).step st t (arr t)).1
      stepMainFrom M arr T_end (t + 1) st'
    else st
termination_by t _ => T_end + 1 - t

private theorem stepMainFrom_gt (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ))
    {T_end t : ℕ} (hgt : T_end < t) (st : MainState) :
    stepMainFrom M arr T_end t st = st := by
  unfold stepMainFrom
  simp [Nat.not_le_of_gt hgt]

private theorem stepMainFrom_le (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ))
    {T_end t : ℕ} (hle : t ≤ T_end) (st : MainState) :
    stepMainFrom M arr T_end t st =
      stepMainFrom M arr T_end (t + 1) ((mainPow2OnlineAlg M).step st t (arr t)).1 := by
  conv_lhs => unfold stepMainFrom
  simp [hle]

private theorem stepMainFrom_eq_runUntilState (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ))
    (T_end : ℕ) :
    ∀ k : ℕ, k ≤ T_end →
      stepMainFrom M arr T_end (T_end - k + 1)
        ((mainPow2OnlineAlg M).runUntilState arr (T_end - k)).1 =
        ((mainPow2OnlineAlg M).runUntilState arr T_end).1
  | 0, _ => by
    simp only [Nat.sub_zero]
    exact stepMainFrom_gt M arr (Nat.lt_succ_self T_end) _
  | k + 1, hk => by
    have hle : T_end - (k + 1) + 1 ≤ T_end := by omega
    have hsub : T_end - (k + 1) + 1 = T_end - k := by omega
    have h1 := stepMainFrom_le M arr hle
      ((mainPow2OnlineAlg M).runUntilState arr (T_end - (k + 1))).1
    have hstep : ((mainPow2OnlineAlg M).step
        ((mainPow2OnlineAlg M).runUntilState arr (T_end - (k + 1))).1
        (T_end - (k + 1) + 1) (arr (T_end - (k + 1) + 1))).1 =
        ((mainPow2OnlineAlg M).runUntilState arr (T_end - k)).1 := by
      rw [← hsub, OnlineAlgorithm.runUntilState_succ]
    rw [h1, hstep, hsub]
    exact stepMainFrom_eq_runUntilState M arr T_end k (by omega)

private theorem stepMainFrom_zero (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ)) (T_end : ℕ) :
    stepMainFrom M arr T_end 0 ⟨∅, []⟩ =
      ((mainPow2OnlineAlg M).runUntilState arr T_end).1 := by
  rw [stepMainFrom_le M arr (Nat.zero_le T_end)]
  have h0 := stepMainFrom_eq_runUntilState M arr T_end T_end le_rfl
  simpa [Nat.sub_self, OnlineAlgorithm.runUntilState_zero, mainPow2OnlineAlg_init] using h0

private theorem stepMainFrom_skip (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ)) (T_end : ℕ)
    (st : MainState) :
    ∀ (d t₁ : ℕ), t₁ + d ≤ T_end + 1 →
      (∀ t, t₁ ≤ t → t < t₁ + d → arr t = ∅) →
      (∀ w ∈ st.waiting, ∀ t, t₁ ≤ t → t < t₁ + d → w.deadline ≠ t) →
      stepMainFrom M arr T_end t₁ st = stepMainFrom M arr T_end (t₁ + d) st
  | 0, t₁, _, _, _ => by simp
  | d + 1, t₁, hle, harr, hdl => by
    rw [stepMainFrom_le M arr (by omega)]
    have ha : arr t₁ = ∅ := harr t₁ le_rfl (by omega)
    have hno : ∀ w ∈ st.waiting, w.deadline ≠ t₁ := fun w hw ↦ hdl w hw t₁ le_rfl (by omega)
    have hst : ((mainPow2OnlineAlg M).step st t₁ (arr t₁)).1 = st := by
      simp only [mainPow2OnlineAlg_step, ha, Finset.image_empty, Finset.union_empty,
        mainDispatchAt_of_no_due hno]
      rfl
    rw [hst]
    have hih := stepMainFrom_skip M arr T_end st d (t₁ + 1) (by omega)
      (fun t h1 h2 ↦ harr t (by omega) (by omega))
      (fun w hw t h1 h2 ↦ hdl w hw t (by omega) (by omega))
    simpa [Nat.add_assoc, Nat.add_comm 1 d] using hih

private theorem stepMainFrom_prefix (M : Pow2MachineSpec) (arr : ℕ → Finset (ℕ × ℕ)) (T_end : ℕ) :
    ∀ (t : ℕ) (st : MainState), st.history <+: (stepMainFrom M arr T_end t st).history := by
  intro t st
  by_cases ht : t ≤ T_end
  · rw [stepMainFrom_le M arr ht]
    have h1 : st.history <+: ((mainPow2OnlineAlg M).step st t (arr t)).1.history :=
      mainDispatchAt_prefix M t _ st.history
    exact h1.trans (stepMainFrom_prefix M arr T_end (t + 1) _)
  · rw [stepMainFrom_gt M arr (Nat.lt_of_not_ge ht)]
termination_by t _ => T_end + 1 - t

/-- Unified target final record list corresponding to an intermediate state `(nextT, W, hist)`
of `mainEventLoop`. -/
private def targetRecords (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ℕ → Finset WaitingJob → List BatchRecord → List BatchRecord
  | 0, W, hist =>
      (stepMainFrom M (arrivalsAt job J) (maxDeadline job J) 0 ⟨W, hist⟩).history
  | τ + 1, W, hist =>
      let res := mainDispatchAt M τ W hist
      (stepMainFrom M (arrivalsAt job J) (maxDeadline job J) (τ + 1) ⟨res.1, res.2⟩).history

private theorem targetRecords_prefix (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ∀ (nextT : ℕ) (W : Finset WaitingJob) (hist : List BatchRecord),
      hist <+: targetRecords M job J nextT W hist
  | 0, W, hist => stepMainFrom_prefix M (arrivalsAt job J) (maxDeadline job J) 0 ⟨W, hist⟩
  | τ + 1, W, hist => by
      dsimp only [targetRecords]
      exact (mainDispatchAt_prefix M τ W hist).trans
        (stepMainFrom_prefix M (arrivalsAt job J) (maxDeadline job J) (τ + 1) ⟨_, _⟩)

/-- Bundled invariant for the event-driven simulation of `mainPow2OnlineAlg`. -/
private structure MainLoopInv (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (n : ℕ)
    (xs : List MainReleaseKey) (h : BraunHeap WaitingJob) (latest : List (Option (ℕ × ℕ)))
    (nextT : ℕ) (hist : List BatchRecord) : Prop where
  isBraun : h.IsBraun
  isHeap : h.IsHeap
  nodup_h : h.toMultiset.Nodup
  size_le : xs.length + h.size ≤ n
  xs_sorted : xs.Pairwise (fun a b ↦ a.release ≤ b.release)
  xs_nodup : (xs.map MainReleaseKey.id).Nodup
  xs_info : ∀ k ∈ xs, k.id ∈ J ∧ k.release = (job k.id).release ∧
    k.deadline = (job k.id).deadline ∧ nextT ≤ k.release
  xs_cov : ∀ j ∈ J, nextT ≤ (job j).release → ∃ k ∈ xs, k.id = j
  h_info : ∀ w ∈ h.toMultiset, w.id ∈ J ∧ w.release = (job w.id).release ∧
    w.deadline = (job w.id).deadline ∧ w.release < nextT ∧ nextT - 1 ≤ w.deadline
  zero_init : nextT = 0 → h = .leaf ∧ hist = []
  latest_match : ∀ i : ℕ, latest[i]?.join =
    (findLatestOfType hist i).map fun r ↦ (r.batch.time, r.minRelease)
  target_eq : targetRecords M job J nextT h.toMultiset.toFinset hist = mainPow2Records M job J

/-- Single dispatch-step invariant transition and amortized cost bound. -/
private theorem mainEventLoop_dispatch_step {M : Pow2MachineSpec} {job : ℕ → Job} {J : Finset ℕ}
    {n : ℕ} (hJ_card : J.card = n) {xs : List MainReleaseKey} {jstar : WaitingJob}
    {l r : BraunHeap WaitingJob} {latest : List (Option (ℕ × ℕ))}
    {nextT : ℕ} {hist : List BatchRecord}
    (hinv : MainLoopInv M job J n xs (.node jstar l r) latest nextT hist)
    (hxs_gt : ∀ k ∈ xs, jstar.deadline < k.release) :
    let d := dispatchOneTimed M jstar l r latest
    let m := d.ret.1.1.length
    ∃ rec : BatchRecord,
      MainLoopInv M job J n xs d.ret.2.1 d.ret.2.2 (jstar.deadline + 1) (hist ++ [rec]) ∧
      1 ≤ m ∧
      d.ret.2.1.size + m = (BraunHeap.node jstar l r).size ∧
      d.ret.1.1.Nodup ∧
      (⟨d.ret.1.1.toFinset, d.ret.1.2.1, d.ret.1.2.2⟩ : Batch ℕ ℕ) = rec.batch ∧
      (mainPow2Records M job J).drop hist.length =
        rec :: (mainPow2Records M job J).drop (hist ++ [rec]).length ∧
      1 + d.time ≤ m * (4 * Nat.clog 2 (n + 1) + 12) := by
  set h_nd := BraunHeap.node jstar l r
  set W := h_nd.toMultiset.toFinset
  set B := Nat.clog 2 (n + 1)
  have hjstar_ms : jstar ∈ h_nd.toMultiset := by simp [h_nd]
  have hjstar_info := hinv.h_info jstar hjstar_ms
  have hnext_pos : 0 < nextT := by omega
  obtain ⟨τ_prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nextT ≠ 0)
  set τ_d := jstar.deadline
  have hτ_prev_le : τ_prev ≤ τ_d := by have := hjstar_info.2.2.2.2; omega
  have hτ_d_le_max : τ_d ≤ maxDeadline job J := by
    rw [hjstar_info.2.2.1]; exact deadline_le_maxDeadline hjstar_info.1
  have hjstar_min_ms : ∀ y ∈ h_nd.toMultiset, jstar ≤ y :=
    (BraunHeap.peekMin_ret_isMin hinv.isHeap (BraunHeap.peekMin_ret_node jstar l r)).2
  have hjstar_min : ∀ y ∈ W, jstar ≤ y := fun y hy ↦ hjstar_min_ms y (Multiset.mem_toFinset.mp hy)
  have hW_dl_ge : ∀ w ∈ W, τ_d ≤ w.deadline := fun w hw ↦
    waitingJob_deadline_le_of_le (hjstar_min w hw)
  have hno_arr : ∀ t, τ_prev + 1 ≤ t → t ≤ τ_d → arrivalsAt job J t = ∅ := by
    intro t ht1 ht2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hjJ, hjr, _⟩ := mem_arrivalsAt_iff.mp hp
    obtain ⟨k, hk, hkid⟩ := hinv.xs_cov p.1 hjJ (by omega)
    have hrel := (hinv.xs_info k hk).2.1
    have hgt := hxs_gt k hk
    rw [hkid, hjr] at hrel; omega
  have htarget_at_d : targetRecords M job J (τ_d + 1) W hist = mainPow2Records M job J := by
    rcases Nat.eq_or_lt_of_le hτ_prev_le with rfl | hlt
    · exact hinv.target_eq
    · rw [← hinv.target_eq]
      simp only [targetRecords]
      have hno_prev : ∀ w ∈ W, w.deadline ≠ τ_prev := fun w hw ↦ by
        have := hW_dl_ge w hw; omega
      rw [mainDispatchAt_of_no_due hno_prev]
      have hskip := stepMainFrom_skip M (arrivalsAt job J) (maxDeadline job J) ⟨W, hist⟩
        (τ_d - (τ_prev + 1)) (τ_prev + 1) (by omega)
        (fun t h1 h2 ↦ hno_arr t h1 (by omega))
        (fun w hw t h1 h2 ↦ by have := hW_dl_ge w hw; omega)
      have hadd : τ_prev + 1 + (τ_d - (τ_prev + 1)) = τ_d := by omega
      rw [hadd] at hskip
      rw [hskip, stepMainFrom_le M (arrivalsAt job J) hτ_d_le_max]
      have ha_d : arrivalsAt job J τ_d = ∅ := hno_arr τ_d (by omega) le_rfl
      simp [mainPow2OnlineAlg_step, ha_d]
  have hW_sort_head : ∃ restW, W.sort (· ≤ ·) = jstar :: restW := by
    cases hs : W.sort (· ≤ ·) with
    | nil =>
      have : jstar ∈ W.sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr hjstar_ms)
      rw [hs] at this; simp at this
    | cons a tl =>
      have haW : a ∈ W := (Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self)
      have hle1 : jstar ≤ a := hjstar_min a haW
      have hjmem : jstar ∈ a :: tl := by
        rw [← hs]; exact (Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr hjstar_ms)
      rcases List.mem_cons.mp hjmem with rfl | htl
      · exact ⟨tl, rfl⟩
      · have hpw := Finset.pairwise_sort W (· ≤ ·)
        rw [hs, List.pairwise_cons] at hpw
        exact ⟨tl, by rw [le_antisymm hle1 (hpw.1 jstar htl)]⟩
  obtain ⟨restW, hW_sort⟩ := hW_sort_head
  have hdue : jstar.deadline = τ_d ∧ jstar.release ≤ τ_d :=
    ⟨rfl, by rw [hjstar_info.2.1, hjstar_info.2.2.1]; exact (job jstar.id).release_le_deadline⟩
  set k_out := (decideTypeTimed latest 0 jstar.release).ret
  have hk_le_len : k_out ≤ hist.length :=
    decideTypeTimed_zero_le_hist_length hist latest jstar.release hinv.latest_match
  have hk_eq_loop : k_out = (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).1 :=
    decideTypeTimed_eq_decideTypeLoop hist latest (hist.length + 1) 0 jstar.release none
      (by simpa using hinv.latest_match) (by omega)
  have ht_dec : (decideTypeTimed latest 0 jstar.release).time = k_out + 1 := by
    simpa using (decideTypeTimed_ge_and_time latest 0 jstar.release).2
  obtain ⟨hpop_taken, hpop_min, h'B, h'H, h'nd, h'fin, h'sz, hpop_time⟩ :=
    popBatchTimed_spec n (M.capacity k_out) h_nd jstar.release
      hinv.isBraun hinv.isHeap hinv.nodup_h (by have := hinv.size_le; omega)
  set popRes := (popBatchTimed h_nd (M.capacity k_out) jstar.release).ret
  set taken := popRes.1
  set minRel' := popRes.2.1
  set h' := popRes.2.2
  obtain ⟨hupd_time, hupd_get⟩ := updateLatestTimed_spec latest k_out (τ_d, minRel')
  set latest' := (updateLatestTimed latest k_out (τ_d, minRel')).ret
  set nb := decideNextBatch M τ_d W jstar hdue.2 hist
  have hnb_spec := decideNextBatch_spec M τ_d W jstar hdue.2 hist
  dsimp only at hnb_spec
  have htaken_eq : taken = (W.sort (· ≤ ·)).take (M.capacity k_out) := hpop_taken
  have hW'_eq : h'.toMultiset.toFinset = nb.1 := by
    rw [h'fin, hnb_spec.1, ← hk_eq_loop, htaken_eq]
  have hbatch_eq : (⟨(taken.map WaitingJob.id).toFinset, k_out, τ_d⟩ : Batch ℕ ℕ) =
      nb.2.batch := by
    rw [hnb_spec.2.1, ← hk_eq_loop, htaken_eq]
  have hminRel_eq : minRel' = nb.2.minRelease := by
    rw [hnb_spec.2.2, ← hk_eq_loop, ← htaken_eq, hpop_min]
  have htarget' : targetRecords M job J (τ_d + 1) h'.toMultiset.toFinset (hist ++ [nb.2]) =
      mainPow2Records M job J := by
    rw [hW'_eq, ← htarget_at_d]
    simp only [targetRecords, mainDispatchAt_cons_due hW_sort hdue, nb]
  have hnb_in_recs : nb.2 ∈ mainPow2Records M job J := by
    have hpref := targetRecords_prefix M job J (τ_d + 1) h'.toMultiset.toFinset (hist ++ [nb.2])
    rw [htarget'] at hpref
    exact hpref.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hk_le_clog : k_out ≤ B := by
    have hmax := mainPow2Alg_maxType_le M job J nb.2 hnb_in_recs
    have hmt : nb.2.batch.machineType = k_out := by rw [← hbatch_eq]
    rw [hmt, hJ_card] at hmax
    exact le_trans hmax (Nat.clog_mono_right 2 (Nat.le_succ n))
  have htaken_pos : 1 ≤ taken.length := by
    rw [htaken_eq, hW_sort]
    have hcp := M.capacity_pos k_out
    cases hc : M.capacity k_out with
    | zero => omega
    | succ c => simp
  have htaken_ids_nd : (taken.map WaitingJob.id).Nodup := by
    have htk_nd : taken.Nodup := by
      rw [htaken_eq]; exact (Finset.sort_nodup W (· ≤ ·)).sublist (List.take_sublist _ _)
    rw [List.nodup_map_iff_inj_on htk_nd]
    intro w₁ hw₁ w₂ hw₂ hid
    have h1 : w₁ ∈ h_nd.toMultiset := Multiset.mem_toFinset.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (htaken_eq ▸ hw₁)))
    have h2 : w₂ ∈ h_nd.toMultiset := Multiset.mem_toFinset.mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (htaken_eq ▸ hw₂)))
    have hi1 := hinv.h_info w₁ h1
    have hi2 := hinv.h_info w₂ h2
    exact WaitingJob.ext hid (by rw [hi1.2.1, hi2.2.1, hid])
      (by rw [hi1.2.2.1, hi2.2.2.1, hid])
  have hlatest' : ∀ i : ℕ, latest'[i]?.join =
      (findLatestOfType (hist ++ [nb.2]) i).map fun r ↦ (r.batch.time, r.minRelease) := by
    intro i
    rw [hupd_get i, findLatestOfType_append_singleton]
    have hmt : nb.2.batch.machineType = k_out := by rw [← hbatch_eq]
    have htm : nb.2.batch.time = τ_d := by rw [← hbatch_eq]
    rw [hmt]
    by_cases hi : i = k_out
    · subst hi; simp [htm, hminRel_eq]
    · have hne : k_out ≠ i := Ne.symm hi
      simp [hi, hne, hinv.latest_match i]
  have hh'_J : ∀ w ∈ h'.toMultiset, w.id ∈ J ∧ w.release = (job w.id).release ∧
      w.deadline = (job w.id).deadline ∧ w.release < τ_d + 1 ∧ τ_d + 1 - 1 ≤ w.deadline := by
    intro w hw
    have hwW : w ∈ W := by
      have : w ∈ h'.toMultiset.toFinset := Multiset.mem_toFinset.mpr hw
      rw [h'fin] at this; exact (Finset.mem_sdiff.mp this).1
    have hi := hinv.h_info w (Multiset.mem_toFinset.mp hwW)
    have hdl := hW_dl_ge w hwW
    exact ⟨hi.1, hi.2.1, hi.2.2.1, by omega, by omega⟩
  have hxs_J' : ∀ k ∈ xs, k.id ∈ J ∧ k.release = (job k.id).release ∧
      k.deadline = (job k.id).deadline ∧ τ_d + 1 ≤ k.release := fun k hk ↦ by
    have hi := hinv.xs_info k hk; have hgt := hxs_gt k hk
    exact ⟨hi.1, hi.2.1, hi.2.2.1, by omega⟩
  have hdrop_split : (mainPow2Records M job J).drop hist.length =
      nb.2 :: (mainPow2Records M job J).drop (hist ++ [nb.2]).length := by
    have hpref := targetRecords_prefix M job J (τ_d + 1) h'.toMultiset.toFinset (hist ++ [nb.2])
    rw [htarget'] at hpref
    obtain ⟨suffix, hsuf⟩ := hpref
    rw [← hsuf]
    simp [List.append_assoc]
  have hd_ret : (dispatchOneTimed M jstar l r latest).ret =
      ((taken.map WaitingJob.id, k_out, τ_d), h', latest') := rfl
  have hd_time : (dispatchOneTimed M jstar l r latest).time =
      1 + (decideTypeTimed latest 0 jstar.release).time +
        (popBatchTimed h_nd (M.capacity k_out) jstar.release).time +
        (updateLatestTimed latest k_out (τ_d, minRel')).time := by
    simp [dispatchOneTimed, h_nd, k_out, popRes, minRel', τ_d, add_assoc]
  have hh'_sz_le : h'.size ≤ (BraunHeap.node jstar l r).size := by
    have : h'.size + taken.length = (BraunHeap.node jstar l r).size := by simpa [h_nd] using h'sz
    omega
  refine ⟨nb.2, ?_, ?_, ?_, ?_, ?_, hdrop_split, ?_⟩
  · rw [hd_ret]; dsimp only
    exact ⟨h'B, h'H, h'nd, by have := hinv.size_le; omega, hinv.xs_sorted, hinv.xs_nodup,
      hxs_J', fun j hj hr ↦ hinv.xs_cov j hj (by omega), hh'_J,
      fun h0 ↦ absurd h0 (Nat.succ_ne_zero _), hlatest', htarget'⟩
  · rw [hd_ret]; simp [htaken_pos]
  · rw [hd_ret]; simpa using h'sz
  · rw [hd_ret]; exact htaken_ids_nd
  · rw [hd_ret]; exact hbatch_eq
  · rw [hd_ret, hd_time, ht_dec, hupd_time]
    simp only [List.length_map]
    nlinarith [hpop_time, hk_le_clog, htaken_pos]

/-- Single arrival-insertion step invariant transition and amortized cost bound. -/
private theorem mainEventLoop_insert_step {M : Pow2MachineSpec} {job : ℕ → Job} {J : Finset ℕ}
    {n : ℕ} {k : MainReleaseKey} {rest : List MainReleaseKey} {h : BraunHeap WaitingJob}
    {latest : List (Option (ℕ × ℕ))} {nextT : ℕ} {hist : List BatchRecord}
    (hinv : MainLoopInv M job J n (k :: rest) h latest nextT hist)
    (hsi : shouldInsertMain k h = true) :
    let ins := insertArrivalsMain k.release (k :: rest) h
    MainLoopInv M job J n ins.ret.1 ins.ret.2 latest (k.release + 1) hist ∧
    ins.ret.1.length + ins.ret.2.size = (k :: rest).length + h.size ∧
    ins.ret.1.length < (k :: rest).length ∧
    1 + ins.time ≤ ((k :: rest).length - ins.ret.1.length) * (Nat.clog 2 (n + 1) + 5) := by
  set τ_new := k.release
  obtain ⟨hrem_eq, h'B, h'H, h'ms, h'sz, hins_t⟩ :=
    insertArrivalsMain_spec n τ_new (k :: rest) h hinv.isBraun hinv.isHeap hinv.size_le
  set insRes := (insertArrivalsMain τ_new (k :: rest) h).ret
  set rem := insRes.1
  set h' := insRes.2
  set taken := (k :: rest).takeWhile fun x ↦ x.release == τ_new
  have hsplit : taken ++ rem = k :: rest := by
    rw [hrem_eq]; exact List.takeWhile_append_dropWhile
  have htaken_pos : 1 ≤ taken.length := by simp [taken, τ_new]
  have htaken_rel : ∀ x ∈ taken, x.release = τ_new := fun x hx ↦
    beq_iff_eq.mp (mem_takeWhile_eq_true (p := fun y : MainReleaseKey ↦ y.release == τ_new) hx)
  have hrem_gt : ∀ x ∈ rem, τ_new < x.release := by
    intro x hx
    have hpw : (taken ++ rem).Pairwise (fun a b ↦ a.release ≤ b.release) :=
      hsplit.symm ▸ hinv.xs_sorted
    have hk_tk : k ∈ taken := by simp [taken, τ_new]
    have hle : τ_new ≤ x.release := (List.pairwise_append.mp hpw).2.2 k hk_tk x hx
    have hne : x.release ≠ τ_new := by
      rw [hrem_eq] at hx
      cases hdw : (k :: rest).dropWhile (fun y ↦ y.release == τ_new) with
      | nil => rw [hdw] at hx; simp at hx
      | cons hd tl =>
        have hhd_ne : hd.release ≠ τ_new := by
          have hf := head_dropWhile_eq_false hdw
          exact fun heq ↦ by simp [heq] at hf
        rw [hdw] at hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hhd_ne
        · have hpw_rem : (hd :: tl).Pairwise (fun a b ↦ a.release ≤ b.release) := by
            rw [← hdw, ← hrem_eq]; exact (List.pairwise_append.mp hpw).2.1
          have hhd_ge : τ_new ≤ hd.release :=
            (List.pairwise_append.mp hpw).2.2 k hk_tk hd
              (by rw [hrem_eq, hdw]; exact List.mem_cons_self)
          have hhd_le : hd.release ≤ x.release := (List.pairwise_cons.mp hpw_rem).1 x htl
          omega
    omega
  have hk_info := hinv.xs_info k List.mem_cons_self
  have hnext_le : nextT ≤ τ_new := hk_info.2.2.2
  have hτ_le_max : τ_new ≤ maxDeadline job J := by
    have hdl := (job k.id).release_le_deadline
    have hmd := deadline_le_maxDeadline (job := job) hk_info.1
    rw [← hk_info.2.1] at hdl; omega
  have hW_dl_ge : ∀ w ∈ h.toMultiset, τ_new ≤ w.deadline := by
    cases h with
    | leaf => intro _ hw; simp at hw
    | node w₀ l₀ r₀ =>
      simp only [shouldInsertMain, decide_eq_true_eq] at hsi
      intro w hw
      have hle := (BraunHeap.peekMin_ret_isMin hinv.isHeap
        (BraunHeap.peekMin_ret_node w₀ l₀ r₀)).2 w hw
      exact le_trans hsi (waitingJob_deadline_le_of_le hle)
  have hno_arr : ∀ t, nextT ≤ t → t < τ_new → arrivalsAt job J t = ∅ := by
    intro t ht1 ht2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hjJ, hjr, _⟩ := mem_arrivalsAt_iff.mp hp
    obtain ⟨x, hx, hxid⟩ := hinv.xs_cov p.1 hjJ (by omega)
    have hx_rel := (hinv.xs_info x hx).2.1
    have hle_x : τ_new ≤ x.release := by
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_rfl
      · exact (List.pairwise_cons.mp hinv.xs_sorted).1 x hrest
    rw [hxid, hjr] at hx_rel; omega
  have htaken_eq_arr : (taken.map MainReleaseKey.toWaitingJob).toFinset =
      (arrivalsAt job J τ_new).image fun p ↦ (⟨p.1, τ_new, p.2⟩ : WaitingJob) := by
    ext w
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, mem_arrivalsAt_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_xs : x ∈ k :: rest := hsplit ▸ List.mem_append_left _ hx
      have hxi := hinv.xs_info x hx_xs
      have hxr := htaken_rel x hx
      exact ⟨(x.id, x.deadline), ⟨hxi.1, hxi.2.1.symm.trans hxr, hxi.2.2.1⟩,
        WaitingJob.ext rfl hxr.symm rfl⟩
    · rintro ⟨⟨j, dj⟩, ⟨hjJ, hjr, hjd⟩, rfl⟩
      dsimp only at hjJ hjr hjd
      obtain ⟨x, hx, rfl⟩ := hinv.xs_cov j hjJ (by omega)
      have hxi := hinv.xs_info x hx
      have hxr : x.release = τ_new := hxi.2.1.trans hjr
      have hx_tk : x ∈ taken := by
        rw [← hsplit, List.mem_append] at hx
        exact hx.resolve_right fun hr ↦ absurd hxr (ne_of_gt (hrem_gt x hr))
      exact ⟨x, hx_tk, WaitingJob.ext rfl hxr (hxi.2.2.1.trans hjd.symm)⟩
  have h'nd : h'.toMultiset.Nodup := by
    rw [h'ms, Multiset.nodup_add]
    refine ⟨hinv.nodup_h, ?_, ?_⟩
    · rw [Multiset.coe_nodup]
      have htk_id_nd : (taken.map MainReleaseKey.id).Nodup := by
        have h1 : (taken.map MainReleaseKey.id ++ rem.map MainReleaseKey.id).Nodup := by
          rw [← List.map_append, hsplit]; exact hinv.xs_nodup
        exact (List.nodup_append.mp h1).1
      rw [List.nodup_map_iff_inj_on (List.Nodup.of_map MainReleaseKey.id htk_id_nd)]
      intro a ha b hb heq
      have hid : a.id = b.id := congrArg WaitingJob.id heq
      have hai := hinv.xs_info a (hsplit ▸ List.mem_append_left _ ha)
      have hbi := hinv.xs_info b (hsplit ▸ List.mem_append_left _ hb)
      cases a; cases b
      simp only [MainReleaseKey.mk.injEq] at *
      exact ⟨by rw [hai.2.1, hbi.2.1, hid], by rw [hai.2.2.1, hbi.2.2.1, hid], hid⟩
    · rw [Multiset.disjoint_left]
      intro w hwh hwt
      rw [Multiset.mem_coe, List.mem_map] at hwt
      rcases hwt with ⟨x, hx, rfl⟩
      have hwi := hinv.h_info x.toWaitingJob hwh
      have hxr := htaken_rel x hx
      have : x.release < nextT := hwi.2.2.2.1
      omega
  have h'fin : h'.toMultiset.toFinset = h.toMultiset.toFinset ∪
      (arrivalsAt job J τ_new).image fun p ↦ (⟨p.1, τ_new, p.2⟩ : WaitingJob) := by
    rw [← htaken_eq_arr, h'ms]; ext w; simp
  have htarget' : targetRecords M job J (τ_new + 1) h'.toMultiset.toFinset hist =
      mainPow2Records M job J := by
    rw [← hinv.target_eq]
    have hstep_base : (stepMainFrom M (arrivalsAt job J) (maxDeadline job J) nextT
        ⟨h.toMultiset.toFinset, hist⟩).history =
        targetRecords M job J (τ_new + 1) h'.toMultiset.toFinset hist := by
      have hskip := stepMainFrom_skip M (arrivalsAt job J) (maxDeadline job J)
        ⟨h.toMultiset.toFinset, hist⟩ (τ_new - nextT) nextT (by omega)
        (fun t h1 h2 ↦ hno_arr t h1 (by omega))
        (fun w hw t h1 h2 ↦ by have := hW_dl_ge w (Multiset.mem_toFinset.mp hw); omega)
      have hadd : nextT + (τ_new - nextT) = τ_new := by omega
      rw [hadd] at hskip
      rw [hskip, stepMainFrom_le M (arrivalsAt job J) hτ_le_max]
      simp [mainPow2OnlineAlg_step, targetRecords, h'fin]
    cases nextT with
    | zero => exact hstep_base.symm
    | succ τ =>
      have hno_prev : ∀ w ∈ h.toMultiset.toFinset, w.deadline ≠ τ := fun w hw ↦ by
        have := hW_dl_ge w (Multiset.mem_toFinset.mp hw); omega
      simp only [targetRecords, mainDispatchAt_of_no_due hno_prev]
      exact hstep_base.symm
  have hrem_sort : rem.Pairwise (fun a b ↦ a.release ≤ b.release) :=
    (List.pairwise_append.mp (hsplit.symm ▸ hinv.xs_sorted)).2.1
  have hrem_nd : (rem.map MainReleaseKey.id).Nodup := by
    have h1 : (taken.map MainReleaseKey.id ++ rem.map MainReleaseKey.id).Nodup := by
      rw [← List.map_append, hsplit]; exact hinv.xs_nodup
    exact (List.nodup_append.mp h1).2.1
  have hrem_J : ∀ x ∈ rem, x.id ∈ J ∧ x.release = (job x.id).release ∧
      x.deadline = (job x.id).deadline ∧ τ_new + 1 ≤ x.release := fun x hx ↦ by
    have hxi := hinv.xs_info x (hsplit ▸ List.mem_append_right _ hx)
    have hgt := hrem_gt x hx
    exact ⟨hxi.1, hxi.2.1, hxi.2.2.1, by omega⟩
  have hcov_rem : ∀ j ∈ J, τ_new + 1 ≤ (job j).release → ∃ x ∈ rem, x.id = j := by
    intro j hj hr
    obtain ⟨x, hx, rfl⟩ := hinv.xs_cov j hj (by omega)
    have hxi := hinv.xs_info x hx
    rw [← hsplit, List.mem_append] at hx
    exact ⟨x, hx.resolve_left fun ht ↦ by have := htaken_rel x ht; omega, rfl⟩
  have hh'_J : ∀ w ∈ h'.toMultiset, w.id ∈ J ∧ w.release = (job w.id).release ∧
      w.deadline = (job w.id).deadline ∧ w.release < τ_new + 1 ∧ τ_new + 1 - 1 ≤ w.deadline := by
    intro w hw
    rw [h'ms, Multiset.mem_add] at hw
    rcases hw with hwh | hwt
    · have hi := hinv.h_info w hwh
      have hdl := hW_dl_ge w hwh
      exact ⟨hi.1, hi.2.1, hi.2.2.1, by omega, by omega⟩
    · rw [Multiset.mem_coe, List.mem_map] at hwt
      rcases hwt with ⟨x, hx, rfl⟩
      have hxi := hinv.xs_info x (hsplit ▸ List.mem_append_left _ hx)
      have hxr := htaken_rel x hx
      have hdl := (job x.id).release_le_deadline
      exact ⟨hxi.1, hxi.2.1, hxi.2.2.1, by dsimp [MainReleaseKey.toWaitingJob]; omega,
        by dsimp [MainReleaseKey.toWaitingJob]; omega⟩
  have hlen_split : taken.length + rem.length = (k :: rest).length := by
    rw [← List.length_append, hsplit]
  have hsub_eq : (k :: rest).length - rem.length = taken.length := by omega
  change MainLoopInv M job J n rem h' latest (τ_new + 1) hist ∧
    rem.length + h'.size = (k :: rest).length + h.size ∧
    rem.length < (k :: rest).length ∧
    1 + (insertArrivalsMain τ_new (k :: rest) h).time ≤
      ((k :: rest).length - rem.length) * (Nat.clog 2 (n + 1) + 5)
  refine ⟨⟨h'B, h'H, h'nd, by have := hinv.size_le; omega, hrem_sort, hrem_nd,
    hrem_J, hcov_rem, hh'_J, fun h0 ↦ absurd h0 (Nat.succ_ne_zero _),
    hinv.latest_match, htarget'⟩, h'sz, by omega, ?_⟩
  rw [hsub_eq]
  nlinarith [hins_t, htaken_pos]

/-- Joint simulation equivalence + `O(n log n)` runtime invariant for `mainEventLoop`. -/
private theorem mainEventLoop_spec (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ)
    (n : ℕ) (hJ_card : J.card = n) :
    ∀ (xs : List MainReleaseKey) (h : BraunHeap WaitingJob) (latest : List (Option (ℕ × ℕ)))
      (nextT : ℕ) (hist : List BatchRecord),
      MainLoopInv M job J n xs h latest nextT hist →
      let raw := (mainEventLoop M xs h latest).ret
      raw.map (fun b ↦ (⟨b.1.toFinset, b.2.1, b.2.2⟩ : Batch ℕ ℕ)) =
        ((mainPow2Records M job J).drop hist.length).map BatchRecord.batch ∧
      (∀ b ∈ raw, b.1.Nodup) ∧
      raw.length ≤ xs.length + h.size ∧
      (raw.map fun b ↦ b.1.length).sum ≤ xs.length + h.size ∧
      (mainEventLoop M xs h latest).time ≤
        xs.length * (5 * Nat.clog 2 (n + 1) + 17) +
          h.size * (4 * Nat.clog 2 (n + 1) + 12) + 1 := by
  intro xs h latest nextT hist hinv
  cases xs with
  | nil =>
    cases h with
    | leaf =>
      have hno_arr : ∀ t, nextT ≤ t → arrivalsAt job J t = ∅ := by
        intro t ht
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hjJ, hjr, _⟩ := mem_arrivalsAt_iff.mp hp
        obtain ⟨k, hk, _⟩ := hinv.xs_cov p.1 hjJ (by omega)
        simp at hk
      have hrec_eq_hist : mainPow2Records M job J = hist := by
        rw [← hinv.target_eq]
        have hW0 : (BraunHeap.leaf : BraunHeap WaitingJob).toMultiset.toFinset = ∅ := by simp
        rw [hW0]
        cases nextT with
        | zero =>
          simp only [targetRecords]
          have hskip := stepMainFrom_skip M (arrivalsAt job J) (maxDeadline job J) ⟨∅, hist⟩
            (maxDeadline job J + 1) 0 (by omega)
            (fun t h1 _ ↦ hno_arr t h1) (fun _ hw ↦ by simp at hw)
          simp only [zero_add] at hskip
          rw [hskip, stepMainFrom_gt M _ (Nat.lt_succ_self _)]
        | succ τ =>
          simp only [targetRecords, mainDispatchAt_empty]
          by_cases hle : τ + 1 ≤ maxDeadline job J + 1
          · have hskip := stepMainFrom_skip M (arrivalsAt job J) (maxDeadline job J) ⟨∅, hist⟩
              (maxDeadline job J + 1 - (τ + 1)) (τ + 1) (by omega)
              (fun t h1 _ ↦ hno_arr t h1) (fun _ hw ↦ by simp at hw)
            have hadd : τ + 1 + (maxDeadline job J + 1 - (τ + 1)) = maxDeadline job J + 1 := by
              omega
            rw [hadd] at hskip
            rw [hskip, stepMainFrom_gt M _ (Nat.lt_succ_self _)]
          · rw [stepMainFrom_gt M _ (by omega)]
      simp [mainEventLoop, hrec_eq_hist]
    | node jstar l r =>
      obtain ⟨rec, hinv', hm_pos, hsz', hnd_b, hbatch_eq, hdrop, hd_t⟩ :=
        mainEventLoop_dispatch_step hJ_card hinv (fun _ hk ↦ by simp at hk)
      set d := dispatchOneTimed M jstar l r latest
      have hlt_h : d.ret.2.1.size < (BraunHeap.node jstar l r).size := by omega
      have hih := mainEventLoop_spec M job J n hJ_card [] d.ret.2.1 d.ret.2.2
        (jstar.deadline + 1) (hist ++ [rec]) hinv'
      have hloop : mainEventLoop M [] (.node jstar l r) latest =
          addTimeMain (1 + d.time)
            ⟨d.ret.1 :: (mainEventLoop M [] d.ret.2.1 d.ret.2.2).ret,
             (mainEventLoop M [] d.ret.2.1 d.ret.2.2).time⟩ := by
        conv_lhs => unfold mainEventLoop
        dsimp only [d]
        rw [dite_eq_left_iff.mpr fun h ↦ absurd hlt_h h]
      rw [hloop, addTimeMain_ret, addTimeMain_time]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, hbatch_eq, hdrop, List.map_cons, hih.1]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact hnd_b
        · exact hih.2.1 b hbt
      · simp only [List.length_cons, List.length_nil, zero_add] at hih ⊢; omega
      · simp only [List.map_cons, List.sum_cons, List.length_nil, zero_add] at hih ⊢; omega
      · simp only [List.length_nil, zero_mul, zero_add] at hih ⊢
        have hih_t := hih.2.2.2.2
        nlinarith [hd_t, hih_t, hsz']
  | cons k rest =>
    cases hsi : shouldInsertMain k h with
    | true =>
      obtain ⟨hinv', hsz', hlen_lt, hins_t⟩ := mainEventLoop_insert_step hinv hsi
      set ins := insertArrivalsMain k.release (k :: rest) h
      have hmeas : 2 * ins.ret.1.length + ins.ret.2.size < 2 * (k :: rest).length + h.size := by
        omega
      have hih := mainEventLoop_spec M job J n hJ_card ins.ret.1 ins.ret.2 latest
        (k.release + 1) hist hinv'
      have hloop : mainEventLoop M (k :: rest) h latest =
          addTimeMain (1 + ins.time) (mainEventLoop M ins.ret.1 ins.ret.2 latest) := by
        conv_lhs => unfold mainEventLoop
        simp [hsi, ins]
      rw [hloop, addTimeMain_ret, addTimeMain_time]
      refine ⟨hih.1, hih.2.1, ?_, ?_, ?_⟩
      · have := hih.2.2.1; omega
      · have := hih.2.2.2.1; omega
      · have hih_t := hih.2.2.2.2
        set Δ := (k :: rest).length - ins.ret.1.length
        have hΔ_eq : ins.ret.1.length + Δ = (k :: rest).length := by omega
        have hsz_Δ : ins.ret.2.size = h.size + Δ := by omega
        nlinarith [hins_t, hih_t, hΔ_eq, hsz_Δ]
    | false =>
      cases h with
      | leaf => simp [shouldInsertMain] at hsi
      | node jstar l r =>
        have hlt_dl : jstar.deadline < k.release := by
          simpa [shouldInsertMain] using hsi
        have hxs_gt : ∀ x ∈ k :: rest, jstar.deadline < x.release := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact hlt_dl
          · exact lt_of_lt_of_le hlt_dl ((List.pairwise_cons.mp hinv.xs_sorted).1 x hrest)
        obtain ⟨rec, hinv', hm_pos, hsz', hnd_b, hbatch_eq, hdrop, hd_t⟩ :=
          mainEventLoop_dispatch_step hJ_card hinv hxs_gt
        set d := dispatchOneTimed M jstar l r latest
        have hlt_h : d.ret.2.1.size < (BraunHeap.node jstar l r).size := by omega
        have hmeas : 2 * (k :: rest).length + d.ret.2.1.size <
            2 * (k :: rest).length + (BraunHeap.node jstar l r).size := by omega
        have hih := mainEventLoop_spec M job J n hJ_card (k :: rest) d.ret.2.1 d.ret.2.2
          (jstar.deadline + 1) (hist ++ [rec]) hinv'
        have hloop : mainEventLoop M (k :: rest) (.node jstar l r) latest =
            addTimeMain (1 + d.time)
              ⟨d.ret.1 :: (mainEventLoop M (k :: rest) d.ret.2.1 d.ret.2.2).ret,
               (mainEventLoop M (k :: rest) d.ret.2.1 d.ret.2.2).time⟩ := by
          conv_lhs => unfold mainEventLoop
          simp only [hsi, Bool.false_eq_true, ↓reduceDIte]
          dsimp only [d]
          rw [dite_eq_left_iff.mpr fun h ↦ absurd hlt_h h]
        rw [hloop, addTimeMain_ret, addTimeMain_time]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_cons, hbatch_eq, hdrop, List.map_cons, hih.1]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact hnd_b
          · exact hih.2.1 b hbt
        · simp only [List.length_cons] at hih ⊢; have := hih.2.2.1; omega
        · simp only [List.map_cons, List.sum_cons] at hih ⊢; have := hih.2.2.2.1; omega
        · have hih_t := hih.2.2.2.2
          nlinarith [hd_t, hih_t, hsz']
termination_by xs h _ _ _ => 2 * xs.length + h.size

/-! ### Top-Level `Pow2MachineSpec` Realizations -/

/-- Event-driven `TimeM ℕ` realization of Algorithm `alg: main` on a normalized `Pow2MachineSpec`,
returning raw batches `(jobIds, machineType, time)` in `O(n log n)` time. -/
def mainPow2RawTimed (M : Pow2MachineSpec) (job : ℕ → Job) (JList : List ℕ) :
    TimeM ℕ (List (List ℕ × ℕ × ℕ)) := do
  let keys : List MainReleaseKey := JList.map fun j ↦ ⟨(job j).release, (job j).deadline, j⟩
  let sorted ← Cslib.Algorithms.Lean.TimeM.mergeSort keys
  mainEventLoop M sorted .leaf []

/-- Specification of `mainPow2RawTimed`: exact match with `mainPow2OnlineAlg`, `Nodup` job lists,
`≤ n` batches, `≤ n` total job occurrences, and `O(n log n)` ticks. -/
theorem mainPow2RawTimed_spec (M : Pow2MachineSpec) (job : ℕ → Job) (JList : List ℕ)
    (hnd : JList.Nodup) :
    let raw := (mainPow2RawTimed M job JList).ret
    raw.map (fun b ↦ (⟨b.1.toFinset, b.2.1, b.2.2⟩ : Batch ℕ ℕ)) =
      (mainPow2OnlineAlg M).run job JList.toFinset ∧
    (∀ b ∈ raw, b.1.Nodup) ∧
    raw.length ≤ JList.length ∧
    (raw.map fun b ↦ b.1.length).sum ≤ JList.length ∧
    (mainPow2RawTimed M job JList).time ≤
      JList.length * Nat.clog 2 JList.length +
        JList.length * (5 * Nat.clog 2 (JList.length + 1) + 17) + 1 := by
  set n := JList.length
  set keys : List MainReleaseKey := JList.map fun j ↦ ⟨(job j).release, (job j).deadline, j⟩
  have hsort_corr := Cslib.Algorithms.Lean.TimeM.mergeSort_correct keys
  have hsort_time := Cslib.Algorithms.Lean.TimeM.mergeSort_time keys
  set sorted := (Cslib.Algorithms.Lean.TimeM.mergeSort keys).ret
  have hlen_sorted : sorted.length = n := by rw [hsort_corr.2.length_eq, List.length_map]
  have hsorted_rel : sorted.Pairwise (fun a b ↦ a.release ≤ b.release) :=
    hsort_corr.1.imp fun {_ _} hab ↦ mainReleaseKey_le_fst hab
  have hids_perm : sorted.map MainReleaseKey.id ~ JList := by
    simpa [keys, List.map_map, Function.comp_def] using hsort_corr.2.map MainReleaseKey.id
  have hnd_sorted : (sorted.map MainReleaseKey.id).Nodup := hids_perm.nodup_iff.mpr hnd
  have hsorted_J : ∀ k ∈ sorted,
      k.id ∈ JList.toFinset ∧ k.release = (job k.id).release ∧
        k.deadline = (job k.id).deadline ∧ 0 ≤ k.release := by
    intro k hk
    rcases List.mem_map.mp (hsort_corr.2.mem_iff.mp hk) with ⟨j, hj, rfl⟩
    exact ⟨List.mem_toFinset.mpr hj, rfl, rfl, Nat.zero_le _⟩
  have hcov_J : ∀ j ∈ JList.toFinset, 0 ≤ (job j).release → ∃ k ∈ sorted, k.id = j := by
    intro j hj _
    exact ⟨⟨(job j).release, (job j).deadline, j⟩,
      hsort_corr.2.mem_iff.mpr (List.mem_map.mpr ⟨j, List.mem_toFinset.mp hj, rfl⟩), rfl⟩
  have hJ_card : JList.toFinset.card = n := List.toFinset_card_of_nodup hnd
  have htarget0 : targetRecords M job JList.toFinset 0
      (BraunHeap.leaf : BraunHeap WaitingJob).toMultiset.toFinset [] =
      mainPow2Records M job JList.toFinset := by
    simp only [targetRecords, BraunHeap.toMultiset_leaf, Multiset.toFinset_zero]
    rw [stepMainFrom_zero, mainPow2Records_eq]
  have hinv0 : MainLoopInv M job JList.toFinset n sorted .leaf [] 0 [] :=
    ⟨BraunHeap.isBraun_leaf, BraunHeap.isHeap_leaf, by simp, by simp [hlen_sorted],
      hsorted_rel, hnd_sorted, hsorted_J, hcov_J, by simp, fun _ ↦ ⟨rfl, rfl⟩,
      fun i ↦ by simp, htarget0⟩
  obtain ⟨hev_ret, hev_nd, hev_len, hev_sum, hev_time⟩ :=
    mainEventLoop_spec M job JList.toFinset n hJ_card sorted .leaf [] 0 [] hinv0
  have hklen : keys.length = n := List.length_map _
  simp only [hklen, hlen_sorted, BraunHeap.size_leaf, zero_mul, add_zero]
    at hsort_time hev_len hev_sum hev_time
  rw [List.length_nil, List.drop_zero, ← mainPow2OnlineAlg_run_eq_map_records] at hev_ret
  have hret_m : (mainPow2RawTimed M job JList).ret =
      (mainEventLoop M sorted .leaf []).ret := by
    simp [mainPow2RawTimed, keys, sorted]
  have htime_m : (mainPow2RawTimed M job JList).time =
      (Cslib.Algorithms.Lean.TimeM.mergeSort keys).time +
        (mainEventLoop M sorted .leaf []).time := by
    simp [mainPow2RawTimed, keys, sorted]
  dsimp only
  rw [hret_m, htime_m]
  exact ⟨hev_ret, hev_nd, hev_len, hev_sum, by omega⟩

/-- Convert raw batches `(jobIds, k, τ)` to `List (Batch ℕ ℕ)` charging `1` tick per batch. -/
private def rawToBatchesTimed : List (List ℕ × ℕ × ℕ) → TimeM ℕ (List (Batch ℕ ℕ))
  | [] => do ✓ return []
  | (ids, k, τ) :: tl => do
    ✓
    let rest ← rawToBatchesTimed tl
    return ⟨ids.toFinset, k, τ⟩ :: rest

private theorem rawToBatchesTimed_spec :
    ∀ raw : List (List ℕ × ℕ × ℕ),
      (rawToBatchesTimed raw).ret = raw.map (fun b ↦ ⟨b.1.toFinset, b.2.1, b.2.2⟩) ∧
      (rawToBatchesTimed raw).time = raw.length + 1
  | [] => ⟨rfl, rfl⟩
  | (ids, k, τ) :: tl => by
    obtain ⟨hr, ht⟩ := rawToBatchesTimed_spec tl
    refine ⟨by simp [rawToBatchesTimed, hr], by simp [rawToBatchesTimed, ht]; omega⟩

/-- Event-driven `TimeM ℕ` realization of Algorithm `alg: main` on `Pow2MachineSpec`. -/
def mainPow2Timed (M : Pow2MachineSpec) (job : ℕ → Job) (JList : List ℕ) :
    TimeM ℕ (List (Batch ℕ ℕ)) := do
  let raw ← mainPow2RawTimed M job JList
  rawToBatchesTimed raw

/-- `mainPow2Timed` outputs the exact same schedule as `mainPow2OnlineAlg` in `O(n log n)` time. -/
theorem mainPow2Timed_spec (M : Pow2MachineSpec) (job : ℕ → Job) (JList : List ℕ)
    (hnd : JList.Nodup) :
    (mainPow2Timed M job JList).ret = (mainPow2OnlineAlg M).run job JList.toFinset ∧
    (mainPow2Timed M job JList).time ≤
      JList.length * Nat.clog 2 JList.length +
        JList.length * (5 * Nat.clog 2 (JList.length + 1) + 18) + 2 := by
  obtain ⟨hev_ret, _, hev_len, _, hev_time⟩ := mainPow2RawTimed_spec M job JList hnd
  obtain ⟨hraw_ret, hraw_time⟩ := rawToBatchesTimed_spec (mainPow2RawTimed M job JList).ret
  refine ⟨?_, ?_⟩
  · simp only [mainPow2Timed, ret_bind, hraw_ret, hev_ret]
  · simp only [mainPow2Timed, time_bind, hraw_time]
    linarith

end Papers.arxiv_2402_11109
