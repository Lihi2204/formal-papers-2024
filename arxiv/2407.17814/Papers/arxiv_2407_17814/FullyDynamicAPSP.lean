module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.SuffixTreeInsert
public import Papers.arxiv_2407_17814.SuffixTreeDelete
public import Papers.arxiv_2407_17814.DynamicAPSP
public import Papers.arxiv_2407_17814.OrderedAC
public import Papers.arxiv_2407_17814.LinearAC
import Mathlib.Data.Fin.Basic

/-!
# Fully Dynamic APSP via Generalized Suffix Trees & Doubling/Halving Output Tables

Formalizes Section 6 (`main.tex:871–977`) of Kikuchi & Inenaga (arXiv:2407.17814):

* `DynamicOutputTable`: doubling/halving dynamic arrays `F` and `B` maintaining `ℱ_i^{≥ ℓ}`,
  `ℬ_i^{≥ ℓ}`, and `ℒ_𝒮^{≥ ℓ}` in amortized `O(k)` time per insertion or deletion with exact
  power-of-two capacity invariant `cap / 4 < k ≤ cap` (`main.tex:942–958`).
* `FullyDynamicAPSPState`: paired generalized suffix trees `STree(𝒮)` and `STree(𝒮^R)` together
  with `DynamicOutputTable`, wired into `Cslib.DataStructure.StateTransitionImpl` and
  `Cslib.DataStructure.Amortized` for `fullyDynamicAPSPSpec α ℓ`.
* Section 6.1 worst-case insert-only suffix-tree APSP theorem (`stree_insert_forward_backward`,
  `main.tex:871–897`).
* **Theorem 6** (`theo_fully_dynamic`, `main.tex:962–968`) and **Corollary 3**
  (`coro_fully_dynamic_length`, `main.tex:970–977`).
* Unconditional non-degenerate intended-domain witnesses (including the 9-string example from
  Figure 1, `main.tex:246–254`).

## Main definitions

* `DynamicOutputTable`, `DynamicOutputTable.insert`, `DynamicOutputTable.delete`,
  `tablePotential`.
* `FullyDynamicAPSPState`, `fullyDynamicAPSPImpl`, `fullyDynamicAPSPPotential`,
  `fullyDynamicAPSPCharge`.

## Main results

* `stree_insert_forward_backward`: Section 6.1 worst-case `O(|S_i| (log σ + 1) + k)` insertion.
* `theo_fully_dynamic`: Theorem 6 (`main.tex:962–968`).
* `coro_fully_dynamic_length`: Corollary 3 (`main.tex:970–977`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Section 1: Doubling/Halving Dynamic Output Arrays `F` and `B` (`main.tex:942–958`) -/

section OutputTable

/-- Dynamic doubling/halving output table maintaining arrays `F` and `B` of capacity `cap`, where
occupied slot `s` holding active string ID `i` stores `F[s] = ℱ_i^{≥ ℓ}` and `B[s] = ℬ_i^{≥ ℓ}`,
together with a free-slot stack `freeSlots` and materialized overlap table `allOut = ℒ_𝒮^{≥ ℓ}`
(`main.tex:942–958`). -/
structure DynamicOutputTable where
  /-- Current capacity `|F| = |B|` (`0` when empty, `2^m` with `m ≥ 1` otherwise). -/
  cap : ℕ
  /-- Number of currently occupied slots `k = |𝒮|`. -/
  count : ℕ
  /-- External string ID stored at each slot `s < cap` (`none` if vacant). -/
  slotId : Array (Option ℕ)
  /-- Inverse map from active external string ID `i` to its current slot `< cap`. -/
  idToSlot : ℕ → Option ℕ
  /-- Free-slot stack containing every vacant slot `< cap` without duplicates. -/
  freeSlots : List ℕ
  /-- Forward overlap rows: for occupied slot `s` holding `i`, `F[s] = ℱ_i^{≥ ℓ}`. -/
  F : Array (Finset (ℕ × ℕ × ℕ))
  /-- Backward overlap columns: for occupied slot `s` holding `i`, `B[s] = ℬ_i^{≥ ℓ}`. -/
  B : Array (Finset (ℕ × ℕ × ℕ))
  /-- Materialized union `ℒ_𝒮^{≥ ℓ} = ⋃_{s} F[s]`. -/
  allOut : Finset (ℕ × ℕ × ℕ)

/-- Initial empty output table (`cap = 0`, `count = 0`). -/
@[expose] def DynamicOutputTable.init : DynamicOutputTable where
  cap := 0
  count := 0
  slotId := #[]
  idToSlot _ := none
  freeSlots := []
  F := #[]
  B := #[]
  allOut := ∅

/-- Power-of-two capacity invariant: empty iff `cap = 0`, otherwise `cap = 2^m` (`m ≥ 1`) with
`cap / 4 < k ≤ cap` (i.e. `cap < 4 * k ∧ k ≤ cap`). -/
@[expose] def TableCapInv (k cap : ℕ) : Prop :=
  (k = 0 ∧ cap = 0) ∨ (1 ≤ k ∧ (∃ m ≥ 1, cap = 2 ^ m) ∧ cap < 4 * k ∧ k ≤ cap)

/-- Potential function `Φ(k, C) = 6 * C * |2 * k - C|` amortizing `O(C^2)` doubling/halving
rebuilds (with full entry re-indexing) to `O(k)` per insertion or deletion (`Φ(0, 0) = 0`). -/
@[expose] def tablePotential (k cap : ℕ) : ℕ :=
  6 * cap * (if 2 * k ≥ cap then 2 * k - cap else cap - 2 * k)

theorem tablePotential_zero : tablePotential 0 0 = 0 := rfl

private theorem tablePotential_step_le (k k' c : ℕ) (h1 : k' ≤ k + 1) (h2 : k ≤ k' + 1) :
    tablePotential k' c ≤ tablePotential k c + 12 * c := by
  unfold tablePotential
  set d := if 2 * k ≥ c then 2 * k - c else c - 2 * k
  set d' := if 2 * k' ≥ c then 2 * k' - c else c - 2 * k'
  have hd : d' ≤ d + 2 := by
    dsimp only [d, d']; split_ifs <;> omega
  have hm := Nat.mul_le_mul_left (6 * c) hd
  rw [Nat.mul_add] at hm
  omega

private theorem tablePotential_double_le (c : ℕ) :
    2 * (c * c) + 5 * c + 5 + tablePotential (c + 1) (2 * c) ≤
      50 * c + 15 + tablePotential c c := by
  have h1 : tablePotential (c + 1) (2 * c) = 24 * c := by
    unfold tablePotential
    have hge : 2 * (c + 1) ≥ 2 * c := by omega
    simp only [hge, ↓reduceIte, show 2 * (c + 1) - 2 * c = 2 by omega]
    omega
  have h2 : tablePotential c c = 6 * (c * c) := by
    unfold tablePotential
    have hge : 2 * c ≥ c := by omega
    simp only [hge, ↓reduceIte, show 2 * c - c = c by omega, Nat.mul_assoc]
  rw [h1, h2]; omega

private theorem tablePotential_halve_le (k' : ℕ) :
    2 * (k' * k') + 8 * k' + 5 + tablePotential k' (2 * k') ≤
      50 * (k' + 1) + 15 + tablePotential (k' + 1) (4 * k') := by
  have h0 : tablePotential k' (2 * k') = 0 := by
    unfold tablePotential; simp
  rw [h0, Nat.add_zero]
  by_cases h1 : k' ≤ 1
  · have hsq : k' * k' ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;> simp
    omega
  · have hge2 : 2 ≤ k' := by omega
    have hphi : tablePotential (k' + 1) (4 * k') = 24 * (k' * (2 * k' - 2)) := by
      unfold tablePotential
      have hlt : ¬ (2 * (k' + 1) ≥ 4 * k') := by omega
      simp only [hlt, ↓reduceIte, show 4 * k' - 2 * (k' + 1) = 2 * k' - 2 by omega]
      rw [show 6 * (4 * k') = 24 * k' by omega, Nat.mul_assoc]
    have hsq_le : k' * k' ≤ k' * (2 * k' - 2) := Nat.mul_le_mul_left k' (by omega)
    rw [hphi]; omega

/-- Core data-representation invariant of `DynamicOutputTable` (independent of capacity load
factor, so intermediate states before doubling/halving reuse the same lemmas). -/
structure DynamicOutputTable.ValidCore {α : Type} [DecidableEq α] (S : ActiveSet α) (ℓ : ℕ)
    (tbl : DynamicOutputTable) : Prop where
  /-- Cached count equals `S.card`. -/
  count_eq : tbl.count = S.card
  /-- Array sizes equal `cap`. -/
  slotId_size : tbl.slotId.size = tbl.cap
  /-- Forward array size equals `cap`. -/
  F_size : tbl.F.size = tbl.cap
  /-- Backward array size equals `cap`. -/
  B_size : tbl.B.size = tbl.cap
  /-- `idToSlot` and `slotId` form a bijection between `S.ids` and occupied slots `< cap`. -/
  idToSlot_some_iff : ∀ i s, tbl.idToSlot i = some s ↔
    i ∈ S.ids ∧ ∃ hs : s < tbl.cap, tbl.slotId[s]'(slotId_size ▸ hs) = some i
  /-- Every active string ID has a slot. -/
  idToSlot_isSome : ∀ i ∈ S.ids, ∃ s, tbl.idToSlot i = some s
  /-- Every occupied slot holds an active string ID mapped back to that slot. -/
  slotId_some_imp : ∀ s (hs : s < tbl.cap) i,
    tbl.slotId[s]'(slotId_size ▸ hs) = some i → i ∈ S.ids ∧ tbl.idToSlot i = some s
  /-- Free-slot stack has no duplicates. -/
  freeSlots_nodup : tbl.freeSlots.Nodup
  /-- Free-slot stack contains exactly the vacant slots `< cap`. -/
  freeSlots_mem : ∀ s, s ∈ tbl.freeSlots ↔
    ∃ hs : s < tbl.cap, tbl.slotId[s]'(slotId_size ▸ hs) = none
  /-- For every occupied slot holding `i`, `F[s] = ℱ_i^{≥ ℓ}` and `B[s] = ℬ_i^{≥ ℓ}`. -/
  FB_spec : ∀ s (hs : s < tbl.cap),
    match tbl.slotId[s]'(slotId_size ▸ hs) with
    | some i =>
      tbl.F[s]'(F_size ▸ hs) = S.forwardOverlapsBounded i ℓ ∧
      tbl.B[s]'(B_size ▸ hs) = S.backwardOverlapsBounded i ℓ
    | none =>
      tbl.F[s]'(F_size ▸ hs) = ∅ ∧ tbl.B[s]'(B_size ▸ hs) = ∅
  /-- Materialized union equals exact `ℒ_𝒮^{≥ ℓ}`. -/
  allOut_eq : tbl.allOut = S.allOverlapsBounded ℓ

/-- Full validity invariant of `DynamicOutputTable` (power-of-two load invariant + `ValidCore`). -/
@[expose] def DynamicOutputTable.Valid {α : Type} [DecidableEq α] (S : ActiveSet α) (ℓ : ℕ)
    (tbl : DynamicOutputTable) : Prop :=
  TableCapInv S.card tbl.cap ∧ tbl.ValidCore S ℓ

theorem DynamicOutputTable.init_valid {α : Type} [DecidableEq α] (ℓ : ℕ) :
    DynamicOutputTable.init.Valid (ActiveSet.empty (α := α)) ℓ :=
  ⟨Or.inl ⟨rfl, rfl⟩, {
    count_eq := rfl
    slotId_size := rfl
    F_size := rfl
    B_size := rfl
    idToSlot_some_iff := fun i s => by simp [DynamicOutputTable.init]
    idToSlot_isSome := fun i hi => absurd hi (Finset.notMem_empty i)
    slotId_some_imp := fun s hs => by simp [DynamicOutputTable.init] at hs
    freeSlots_nodup := List.nodup_nil
    freeSlots_mem := fun s => by simp [DynamicOutputTable.init]
    FB_spec := fun s hs => by simp [DynamicOutputTable.init] at hs
    allOut_eq := by simp [DynamicOutputTable.init]
  }⟩

theorem DynamicOutputTable.Valid.cap_le {α : Type} [DecidableEq α] {S : ActiveSet α} {ℓ : ℕ}
    {tbl : DynamicOutputTable} (hV : tbl.Valid S ℓ) : tbl.cap ≤ 4 * S.card := by
  rcases hV.1 with ⟨hk, hc⟩ | ⟨_, _, hlt, _⟩ <;> omega

/-- Collects all currently occupied `(id, F[s], B[s])` entries in slot order. -/
@[expose] def DynamicOutputTable.activeEntries (tbl : DynamicOutputTable) :
    List (ℕ × Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ × ℕ)) :=
  (List.range tbl.cap).filterMap fun s =>
    match tbl.slotId[s]?.join with
    | some i => some (i, tbl.F.getD s ∅, tbl.B.getD s ∅)
    | none => none

/-- Compacts all occupied entries into slots `0 .. count - 1` of fresh arrays of capacity `newCap`,
refreshing slot IDs and charging full `cap + newCap + 2 * |allOut| + 1` rebuild work. -/
@[expose] def DynamicOutputTable.rebuild (tbl : DynamicOutputTable) (newCap : ℕ) :
    DynamicOutputTable × ℕ :=
  let entries := tbl.activeEntries
  let k := entries.length
  let slotId' : Array (Option ℕ) := Array.ofFn (n := newCap) fun s =>
    (entries[s.1]?).map Prod.fst
  let F' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := newCap) fun s =>
    match entries[s.1]? with | some e => e.2.1 | none => ∅
  let B' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := newCap) fun s =>
    match entries[s.1]? with | some e => e.2.2 | none => ∅
  let idToSlot' : ℕ → Option ℕ := fun i => entries.findIdx? (fun e => e.1 == i)
  let freeSlots' : List ℕ := (List.range (newCap - k)).map (k + ·)
  let tbl' : DynamicOutputTable := {
    cap := newCap
    count := k
    slotId := slotId'
    idToSlot := idToSlot'
    freeSlots := freeSlots'
    F := F'
    B := B'
    allOut := tbl.allOut
  }
  (tbl', tbl.cap + newCap + 2 * tbl.allOut.card + 1)

private theorem nodup_filterMap_of_inj {α β : Type} {f : α → Option β} {L : List α}
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) (hnd : L.Nodup) :
    (L.filterMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hnd.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨fun hb => ?_, ih hnd.2⟩
      obtain ⟨a', ha', hf'⟩ := List.mem_filterMap.mp hb
      exact hnd.1 ((hinj a a' b hf hf') ▸ ha')

private theorem findIdx?_eq_some_iff_of_nodup {β : Type} {L : List (ℕ × β)}
    (hnd : (L.map Prod.fst).Nodup) (i s : ℕ) :
    L.findIdx? (fun e => e.1 == i) = some s ↔ ∃ hs : s < L.length, (L[s]'hs).1 = i := by
  induction L generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.findIdx?_cons]
    by_cases hai : a.1 = i
    · subst hai
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.zero_lt_succ _, rfl⟩
      · rintro ⟨hs, hget⟩
        cases s with
        | zero => rfl
        | succ m =>
          simp only [List.getElem_cons_succ] at hget
          exact absurd ⟨rest[m]'(by simp at hs; omega), List.getElem_mem _, hget⟩ hnd.1
    · have hbeq : (a.1 == i) = false := beq_eq_false_iff_ne.mpr hai
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨hml, hget⟩ := (ih hnd.2 m).mp hm
        exact ⟨Nat.succ_lt_succ hml, hget⟩
      · rintro ⟨hs, hget⟩
        cases s with
        | zero => exact absurd hget hai
        | succ m =>
          refine ⟨m, (ih hnd.2 m).mpr ⟨Nat.lt_of_succ_lt_succ hs, hget⟩, rfl⟩

private theorem DynamicOutputTable.activeEntries_spec {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.ValidCore S ℓ) :
    let entries := tbl.activeEntries
    (entries.map Prod.fst).Nodup ∧
    entries.length = S.card ∧
    (∀ i, i ∈ entries.map Prod.fst ↔ i ∈ S.ids) ∧
    (∀ e ∈ entries, e.1 ∈ S.ids ∧
      e.2.1 = S.forwardOverlapsBounded e.1 ℓ ∧
      e.2.2 = S.backwardOverlapsBounded e.1 ℓ) := by
  intro entries
  have hslot_join : ∀ s (hs : s < tbl.cap),
      tbl.slotId[s]?.join = tbl.slotId[s]'(hV.slotId_size ▸ hs) := fun s hs => by
    rw [Array.getElem?_eq_getElem (hV.slotId_size ▸ hs)]; rfl
  have hmem_e : ∀ e, e ∈ entries ↔
      ∃ s, ∃ hs : s < tbl.cap,
        tbl.slotId[s]'(hV.slotId_size ▸ hs) = some e.1 ∧
        e.2.1 = tbl.F[s]'(hV.F_size ▸ hs) ∧ e.2.2 = tbl.B[s]'(hV.B_size ▸ hs) := by
    intro e
    simp only [entries, DynamicOutputTable.activeEntries, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨s, hs, hEq⟩
      rw [hslot_join s hs] at hEq
      cases hst : tbl.slotId[s]'(hV.slotId_size ▸ hs) with
      | none => rw [hst] at hEq; simp at hEq
      | some i =>
        rw [hst] at hEq; simp only [Option.some.injEq] at hEq
        have hF : tbl.F.getD s ∅ = tbl.F[s]'(hV.F_size ▸ hs) := by
          simp [Array.getD, hV.F_size, hs]
        have hB : tbl.B.getD s ∅ = tbl.B[s]'(hV.B_size ▸ hs) := by
          simp [Array.getD, hV.B_size, hs]
        rw [← hEq]; exact ⟨s, hs, hst, hF, hB⟩
    · rintro ⟨s, hs, hst, hF, hB⟩
      refine ⟨s, hs, ?_⟩
      rw [hslot_join s hs, hst]
      have hFg : tbl.F.getD s ∅ = tbl.F[s]'(hV.F_size ▸ hs) := by
        simp [Array.getD, hV.F_size, hs]
      have hBg : tbl.B.getD s ∅ = tbl.B[s]'(hV.B_size ▸ hs) := by
        simp [Array.getD, hV.B_size, hs]
      rw [hFg, hBg, ← hF, ← hB]
  have hnd : (entries.map Prod.fst).Nodup := by
    have hmap_eq : entries.map Prod.fst =
        (List.range tbl.cap).filterMap (fun s => tbl.slotId[s]?.join) := by
      simp only [entries, DynamicOutputTable.activeEntries, List.map_filterMap]
      refine List.filterMap_congr fun s _ => ?_
      cases tbl.slotId[s]?.join <;> rfl
    rw [hmap_eq]
    refine nodup_filterMap_of_inj ?_ List.nodup_range
    intro s₁ s₂ i h1 h2
    have hlt1 : s₁ < tbl.cap := by
      by_contra hge
      rw [Array.getElem?_eq_none (by rw [hV.slotId_size]; omega)] at h1; simp at h1
    have hlt2 : s₂ < tbl.cap := by
      by_contra hge
      rw [Array.getElem?_eq_none (by rw [hV.slotId_size]; omega)] at h2; simp at h2
    rw [hslot_join s₁ hlt1] at h1; rw [hslot_join s₂ hlt2] at h2
    have h1' := (hV.slotId_some_imp s₁ hlt1 i h1).2
    have h2' := (hV.slotId_some_imp s₂ hlt2 i h2).2
    exact Option.some.inj (h1'.symm.trans h2')
  have hmem_fst : ∀ i, i ∈ entries.map Prod.fst ↔ i ∈ S.ids := by
    intro i; simp only [List.mem_map, hmem_e]
    constructor
    · rintro ⟨e, ⟨s, hs, hst, _, _⟩, rfl⟩
      exact (hV.slotId_some_imp s hs e.1 hst).1
    · intro hi
      obtain ⟨s, hs_eq⟩ := hV.idToSlot_isSome i hi
      obtain ⟨_, hs, hst⟩ := (hV.idToSlot_some_iff i s).mp hs_eq
      exact ⟨(i, tbl.F[s]'(hV.F_size ▸ hs), tbl.B[s]'(hV.B_size ▸ hs)),
        ⟨s, hs, hst, rfl, rfl⟩, rfl⟩
  have hlen : entries.length = S.card := by
    have hset : (entries.map Prod.fst).toFinset = S.ids := by
      ext i; simp [hmem_fst]
    calc entries.length = (entries.map Prod.fst).length := (List.length_map _).symm
      _ = (entries.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = S.ids.card := by rw [hset]
      _ = S.card := rfl
  have hall : ∀ e ∈ entries, e.1 ∈ S.ids ∧
      e.2.1 = S.forwardOverlapsBounded e.1 ℓ ∧ e.2.2 = S.backwardOverlapsBounded e.1 ℓ := by
    intro e he
    obtain ⟨s, hs, hst, hF, hB⟩ := (hmem_e e).mp he
    have hfb := hV.FB_spec s hs
    rw [hst] at hfb
    exact ⟨(hV.slotId_some_imp s hs e.1 hst).1, hF.trans hfb.1, hB.trans hfb.2⟩
  exact ⟨hnd, hlen, hmem_fst, hall⟩

private theorem DynamicOutputTable.rebuild_validCore {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.ValidCore S ℓ)
    {newCap : ℕ} (hk_le : S.card ≤ newCap) :
    let (tbl', cost) := tbl.rebuild newCap
    tbl'.ValidCore S ℓ ∧
    tbl'.cap = newCap ∧
    cost = tbl.cap + newCap + 2 * (S.allOverlapsBounded ℓ).card + 1 := by
  dsimp only [DynamicOutputTable.rebuild]
  obtain ⟨hnd, hlen, hmem_fst, hall⟩ := DynamicOutputTable.activeEntries_spec hV
  set entries := tbl.activeEntries
  have hk_le' : entries.length ≤ newCap := hlen ▸ hk_le
  have hfind := fun i s => findIdx?_eq_some_iff_of_nodup hnd i s
  refine ⟨{
    count_eq := hlen
    slotId_size := Array.size_ofFn
    F_size := Array.size_ofFn
    B_size := Array.size_ofFn
    idToSlot_some_iff := fun i s => by
      rw [hfind i s]
      constructor
      · rintro ⟨hs, hget⟩
        have he_mem : entries[s]'hs ∈ entries := List.getElem_mem hs
        have hi : i ∈ S.ids := hget ▸ (hall _ he_mem).1
        refine ⟨hi, lt_of_lt_of_le hs hk_le', ?_⟩
        simp [hs, hget]
      · rintro ⟨_, hs_cap, hget⟩
        simp only [Array.getElem_ofFn, Option.map_eq_some_iff] at hget
        obtain ⟨e, he_eq, he1⟩ := hget
        have hs_lt : s < entries.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at he_eq; simp at he_eq
        rw [List.getElem?_eq_getElem hs_lt, Option.some.injEq] at he_eq
        exact ⟨hs_lt, he_eq.symm ▸ he1⟩
    idToSlot_isSome := fun i hi => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hmem_fst i).mpr hi)
      obtain ⟨s, hs, hget⟩ := List.mem_iff_getElem.mp he
      exact ⟨s, (hfind _ s).mpr ⟨hs, by rw [hget]⟩⟩
    slotId_some_imp := fun s hs i hget => by
      simp only [Array.getElem_ofFn, Option.map_eq_some_iff] at hget
      obtain ⟨e, he_eq, rfl⟩ := hget
      have hs_lt : s < entries.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at he_eq; simp at he_eq
      rw [List.getElem?_eq_getElem hs_lt, Option.some.injEq] at he_eq
      exact ⟨(hall e (he_eq ▸ List.getElem_mem hs_lt)).1,
        (hfind e.1 s).mpr ⟨hs_lt, by rw [he_eq]⟩⟩
    freeSlots_nodup := List.Nodup.map (fun _ _ h => by omega) List.nodup_range
    freeSlots_mem := fun s => by
      simp only [List.mem_map, List.mem_range, Array.getElem_ofFn, Option.map_eq_none_iff,
        List.getElem?_eq_none_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨hs_cap, hge⟩; exact ⟨s - entries.length, by omega, by omega⟩
    FB_spec := fun s hs => by
      simp only [Array.getElem_ofFn]
      by_cases hslt : s < entries.length
      · simp only [List.getElem?_eq_getElem hslt, Option.map_some]
        have h := hall (entries[s]'hslt) (List.getElem_mem hslt)
        exact ⟨h.2.1, h.2.2⟩
      · simp only [List.getElem?_eq_none (show entries.length ≤ s by omega), Option.map_none,
          and_self]
    allOut_eq := hV.allOut_eq
  }, rfl, by rw [hV.allOut_eq]⟩

/-- Inserts fresh active string `i` with precomputed overlaps `(fwdRep, backRep)` into `tbl`
(assuming `tbl.freeSlots` is non-empty), updating `F`, `B`, and `allOut` in `O(k)` time. -/
@[expose] def DynamicOutputTable.insertRaw (tbl : DynamicOutputTable) (i : ℕ)
    (fwdRep backRep : Finset (ℕ × ℕ × ℕ)) : DynamicOutputTable × ℕ :=
  match tbl.freeSlots with
  | s :: rest =>
    let slotId' : Array (Option ℕ) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then some i else tbl.slotId.getD t.1 none
    let F' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then fwdRep
      else match tbl.slotId.getD t.1 none with
        | some j => tbl.F.getD t.1 ∅ ∪ (backRep.filter fun e => e.1 = j)
        | none => ∅
    let B' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then backRep
      else match tbl.slotId.getD t.1 none with
        | some j => tbl.B.getD t.1 ∅ ∪ (fwdRep.filter fun e => e.2.1 = j)
        | none => ∅
    let tbl' : DynamicOutputTable := {
      cap := tbl.cap
      count := tbl.count + 1
      slotId := slotId'
      idToSlot := fun x => if x = i then some s else tbl.idToSlot x
      freeSlots := rest
      F := F'
      B := B'
      allOut := tbl.allOut ∪ fwdRep ∪ backRep
    }
    (tbl', fwdRep.card + backRep.card + 2)
  | [] => (tbl, 1)

/-- Full doubling-backed insertion of `(i, fwdRep, backRep)` into `DynamicOutputTable`
(`main.tex:950–958`). -/
@[expose] def DynamicOutputTable.insert (tbl : DynamicOutputTable) (i : ℕ)
    (fwdRep backRep : Finset (ℕ × ℕ × ℕ)) : DynamicOutputTable × ℕ :=
  if tbl.count < tbl.cap then
    tbl.insertRaw i fwdRep backRep
  else
    let newCap := if tbl.cap = 0 then 2 else 2 * tbl.cap
    let (tbl1, cReb) := tbl.rebuild newCap
    let (tbl2, cIns) := tbl1.insertRaw i fwdRep backRep
    (tbl2, cReb + cIns)

/-- Removes active string `i` from `tbl` (without shrinking), clearing `F[s]`, `B[s]`, and
removing `i`'s entries from all other active rows/columns in `O(k)` time. -/
@[expose] def DynamicOutputTable.deleteRaw (tbl : DynamicOutputTable) (i : ℕ) :
    DynamicOutputTable × ℕ :=
  match tbl.idToSlot i with
  | some s =>
    let delCost := (tbl.F.getD s ∅).card + (tbl.B.getD s ∅).card + 2
    let slotId' : Array (Option ℕ) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then none else tbl.slotId.getD t.1 none
    let F' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then ∅
      else (tbl.F.getD t.1 ∅).filter fun e => e.2.1 ≠ i
    let B' : Array (Finset (ℕ × ℕ × ℕ)) := Array.ofFn (n := tbl.cap) fun t =>
      if t.1 = s then ∅
      else (tbl.B.getD t.1 ∅).filter fun e => e.1 ≠ i
    let tbl' : DynamicOutputTable := {
      cap := tbl.cap
      count := tbl.count - 1
      slotId := slotId'
      idToSlot := fun x => if x = i then none else tbl.idToSlot x
      freeSlots := s :: tbl.freeSlots
      F := F'
      B := B'
      allOut := tbl.allOut \ (tbl.F.getD s ∅ ∪ tbl.B.getD s ∅)
    }
    (tbl', delCost)
  | none => (tbl, 1)

/-- Full halving-backed deletion of `i` from `DynamicOutputTable` (`main.tex:947–958`). -/
@[expose] def DynamicOutputTable.delete (tbl : DynamicOutputTable) (i : ℕ) :
    DynamicOutputTable × ℕ :=
  let (tbl1, cDel) := tbl.deleteRaw i
  if tbl1.count = 0 then
    (DynamicOutputTable.init, cDel + tbl1.cap + 1)
  else if 4 * tbl1.count ≤ tbl1.cap then
    let (tbl2, cReb) := tbl1.rebuild (tbl1.cap / 2)
    (tbl2, cDel + cReb)
  else
    (tbl1, cDel)

private theorem forwardOverlapsBounded_insert_ne {α : Type} [DecidableEq α]
    {S : ActiveSet α} {i j : ℕ} {s : List α} {hcan : S.CanInsert i s} {ℓ : ℕ}
    (hj : j ∈ S.ids) :
    let S' := S.insert i s hcan
    S'.forwardOverlapsBounded j ℓ =
      S.forwardOverlapsBounded j ℓ ∪
        (S'.backwardOverlapsBounded i ℓ).filter (fun e => e.1 = j) := by
  intro S'
  have hji : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
  ext ⟨a, b, len⟩
  simp only [ActiveSet.forwardOverlapsBounded_eq_filter, ActiveSet.forwardOverlaps_eq_image,
    ActiveSet.backwardOverlapsBounded_eq_filter, ActiveSet.backwardOverlaps_eq_image,
    Finset.mem_union, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inr ⟨⟨⟨j, Finset.mem_insert_of_mem hj, rfl, rfl, rfl⟩, hℓ⟩, rfl⟩
    · left
      have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx')
      exact ⟨⟨x, hx', rfl, rfl, by simp [S', hji, hxi]⟩,
        by simpa [S', hji, hxi] using hℓ⟩
  · rintro (⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩ | ⟨⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩, hxj⟩)
    · have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx)
      exact ⟨⟨x, Finset.mem_insert_of_mem hx, rfl, rfl, by simp [S', hji, hxi]⟩,
        by simpa [S', hji, hxi] using hℓ⟩
    · subst hxj
      exact ⟨⟨i, Finset.mem_insert_self i S.ids, rfl, rfl, rfl⟩, hℓ⟩

private theorem backwardOverlapsBounded_insert_ne {α : Type} [DecidableEq α]
    {S : ActiveSet α} {i j : ℕ} {s : List α} {hcan : S.CanInsert i s} {ℓ : ℕ}
    (hj : j ∈ S.ids) :
    let S' := S.insert i s hcan
    S'.backwardOverlapsBounded j ℓ =
      S.backwardOverlapsBounded j ℓ ∪
        (S'.forwardOverlapsBounded i ℓ).filter (fun e => e.2.1 = j) := by
  intro S'
  have hji : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
  ext ⟨a, b, len⟩
  simp only [ActiveSet.forwardOverlapsBounded_eq_filter, ActiveSet.forwardOverlaps_eq_image,
    ActiveSet.backwardOverlapsBounded_eq_filter, ActiveSet.backwardOverlaps_eq_image,
    Finset.mem_union, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inr ⟨⟨⟨j, Finset.mem_insert_of_mem hj, rfl, rfl, rfl⟩, hℓ⟩, rfl⟩
    · left
      have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx')
      exact ⟨⟨x, hx', rfl, rfl, by simp [S', hji, hxi]⟩,
        by simpa [S', hji, hxi] using hℓ⟩
  · rintro (⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩ | ⟨⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩, hxj⟩)
    · have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx)
      exact ⟨⟨x, Finset.mem_insert_of_mem hx, rfl, rfl, by simp [S', hji, hxi]⟩,
        by simpa [S', hji, hxi] using hℓ⟩
    · subst hxj
      exact ⟨⟨i, Finset.mem_insert_self i S.ids, rfl, rfl, rfl⟩, hℓ⟩

private theorem forwardOverlapsBounded_erase_ne {α : Type} [DecidableEq α]
    {S : ActiveSet α} {i j : ℕ} {ℓ : ℕ} (hj : j ∈ (S.erase i).ids) :
    (S.erase i).forwardOverlapsBounded j ℓ =
      (S.forwardOverlapsBounded j ℓ).filter (fun e => e.2.1 ≠ i) := by
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  ext ⟨a, b, len⟩
  simp only [ActiveSet.forwardOverlapsBounded_eq_filter, ActiveSet.forwardOverlaps_eq_image,
    ActiveSet.erase_ids, ActiveSet.erase_strOf,
    Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, ⟨hxi, hx⟩, rfl, rfl, rfl⟩, hℓ⟩
    exact ⟨⟨⟨x, hx, rfl, rfl, by simp [hji, hxi]⟩, by simpa [hji, hxi] using hℓ⟩, hxi⟩
  · rintro ⟨⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩, hxi⟩
    exact ⟨⟨x, ⟨hxi, hx⟩, rfl, rfl, by simp [hji, hxi]⟩, by simpa [hji, hxi] using hℓ⟩

private theorem backwardOverlapsBounded_erase_ne {α : Type} [DecidableEq α]
    {S : ActiveSet α} {i j : ℕ} {ℓ : ℕ} (hj : j ∈ (S.erase i).ids) :
    (S.erase i).backwardOverlapsBounded j ℓ =
      (S.backwardOverlapsBounded j ℓ).filter (fun e => e.1 ≠ i) := by
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  ext ⟨a, b, len⟩
  simp only [ActiveSet.backwardOverlapsBounded_eq_filter, ActiveSet.backwardOverlaps_eq_image,
    ActiveSet.erase_ids, ActiveSet.erase_strOf,
    Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, ⟨hxi, hx⟩, rfl, rfl, rfl⟩, hℓ⟩
    exact ⟨⟨⟨x, hx, rfl, rfl, by simp [hji, hxi]⟩, by simpa [hji, hxi] using hℓ⟩, hxi⟩
  · rintro ⟨⟨⟨x, hx, rfl, rfl, rfl⟩, hℓ⟩, hxi⟩
    exact ⟨⟨x, ⟨hxi, hx⟩, rfl, rfl, by simp [hji, hxi]⟩, by simpa [hji, hxi] using hℓ⟩

private theorem card_allOverlapsBounded_le {α : Type} [DecidableEq α] (S : ActiveSet α) (ℓ : ℕ) :
    (S.allOverlapsBounded ℓ).card ≤ S.card * S.card := by
  calc (S.allOverlapsBounded ℓ).card
      ≤ S.allOverlaps.card := Finset.card_filter_le _ _
    _ ≤ (S.ids ×ˢ S.ids).card := Finset.card_image_le
    _ = S.card * S.card := Finset.card_product S.ids S.ids

private theorem card_forwardOverlapsBounded_le {α : Type} [DecidableEq α] (S : ActiveSet α)
    (i ℓ : ℕ) : (S.forwardOverlapsBounded i ℓ).card ≤ S.card := by
  calc (S.forwardOverlapsBounded i ℓ).card
      ≤ (S.forwardOverlaps i).card := Finset.card_filter_le _ _
    _ ≤ S.ids.card := Finset.card_image_le

private theorem card_backwardOverlapsBounded_le {α : Type} [DecidableEq α] (S : ActiveSet α)
    (i ℓ : ℕ) : (S.backwardOverlapsBounded i ℓ).card ≤ S.card := by
  calc (S.backwardOverlapsBounded i ℓ).card
      ≤ (S.backwardOverlaps i).card := Finset.card_filter_le _ _
    _ ≤ S.ids.card := Finset.card_image_le

private theorem DynamicOutputTable.insertRaw_validCore {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.ValidCore S ℓ)
    {i : ℕ} {s : List α} (hcan : S.CanInsert i s) (hlt : S.card < tbl.cap) :
    let S' := S.insert i s hcan
    let (tbl', cost) := tbl.insertRaw i (S'.forwardOverlapsBounded i ℓ)
      (S'.backwardOverlapsBounded i ℓ)
    tbl'.ValidCore S' ℓ ∧ tbl'.cap = tbl.cap ∧ cost ≤ 2 * S'.card + 2 := by
  intro S'
  have hfree_ne : tbl.freeSlots ≠ [] := by
    intro hnil
    have hinj : Set.InjOn (fun x => (tbl.slotId[x]?.join).getD 0)
        (Finset.range tbl.cap : Set ℕ) := by
      intro a ha b hb hEq
      have ha' : a < tbl.cap := Finset.mem_range.mp ha
      have hb' : b < tbl.cap := Finset.mem_range.mp hb
      have hna : tbl.slotId[a]'(hV.slotId_size ▸ ha') ≠ none := fun h => by
        have := (hV.freeSlots_mem a).mpr ⟨ha', h⟩; rw [hnil] at this; simp at this
      have hnb : tbl.slotId[b]'(hV.slotId_size ▸ hb') ≠ none := fun h => by
        have := (hV.freeSlots_mem b).mpr ⟨hb', h⟩; rw [hnil] at this; simp at this
      cases hga : tbl.slotId[a]'(hV.slotId_size ▸ ha') with
      | none => exact absurd hga hna
      | some ia =>
        cases hgb : tbl.slotId[b]'(hV.slotId_size ▸ hb') with
        | none => exact absurd hgb hnb
        | some ib =>
          dsimp only at hEq
          rw [Array.getElem?_eq_getElem (hV.slotId_size ▸ ha'),
            Array.getElem?_eq_getElem (hV.slotId_size ▸ hb'), hga, hgb] at hEq
          change ia = ib at hEq
          subst hEq
          exact Option.some.inj ((hV.slotId_some_imp a ha' ia hga).2.symm.trans
            (hV.slotId_some_imp b hb' ia hgb).2)
    have hsub : (Finset.range tbl.cap).image (fun x => (tbl.slotId[x]?.join).getD 0) ⊆ S.ids := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' : x < tbl.cap := Finset.mem_range.mp hx
      cases hgx : tbl.slotId[x]'(hV.slotId_size ▸ hx') with
      | none =>
        have := (hV.freeSlots_mem x).mpr ⟨hx', hgx⟩; rw [hnil] at this; simp at this
      | some ix =>
        rw [Array.getElem?_eq_getElem (hV.slotId_size ▸ hx'), hgx]
        exact (hV.slotId_some_imp x hx' ix hgx).1
    have hcard : tbl.cap ≤ S.card := by
      calc tbl.cap = (Finset.range tbl.cap).card := (Finset.card_range _).symm
        _ = ((Finset.range tbl.cap).image _).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S.ids.card := Finset.card_le_card hsub
    omega
  dsimp only [DynamicOutputTable.insertRaw]
  cases hfl : tbl.freeSlots with
  | nil => exact absurd hfl hfree_ne
  | cons sl rest =>
    dsimp only
    have hnd_fl := hV.freeSlots_nodup
    rw [hfl, List.nodup_cons] at hnd_fl
    obtain ⟨hsl_lt, hsl_none⟩ := (hV.freeSlots_mem sl).mp (hfl ▸ List.mem_cons_self)
    have hgetD_slot : ∀ t (ht : t < tbl.cap),
        tbl.slotId.getD t none = tbl.slotId[t]'(hV.slotId_size ▸ ht) := fun t ht => by
      simp [Array.getD, hV.slotId_size, ht]
    have hgetD_F : ∀ t (ht : t < tbl.cap),
        tbl.F.getD t ∅ = tbl.F[t]'(hV.F_size ▸ ht) := fun t ht => by
      simp [Array.getD, hV.F_size, ht]
    have hgetD_B : ∀ t (ht : t < tbl.cap),
        tbl.B.getD t ∅ = tbl.B[t]'(hV.B_size ▸ ht) := fun t ht => by
      simp [Array.getD, hV.B_size, ht]
    refine ⟨{
      count_eq := by rw [hV.count_eq, ActiveSet.card_insert]
      slotId_size := Array.size_ofFn
      F_size := Array.size_ofFn
      B_size := Array.size_ofFn
      idToSlot_some_iff := fun x t => by
        by_cases hxi : x = i
        · subst x
          simp only [↓reduceIte, Option.some.injEq, S', ActiveSet.insert_ids,
            Finset.mem_insert_self, true_and, Array.getElem_ofFn]
          constructor
          · rintro rfl; exact ⟨hsl_lt, by simp⟩
          · rintro ⟨ht, hget⟩
            by_cases hts : t = sl
            · exact hts.symm
            · simp only [hts, ↓reduceIte, hgetD_slot t ht] at hget
              exact absurd (hV.slotId_some_imp t ht i hget).1 hcan.2.1
        · simp only [hxi, ↓reduceIte, hV.idToSlot_some_iff x t, S', ActiveSet.insert_ids,
            Finset.mem_insert, false_or, Array.getElem_ofFn]
          constructor
          · rintro ⟨hx, ht, hget⟩
            have hts : t ≠ sl := fun h => by subst t; rw [hsl_none] at hget; simp at hget
            exact ⟨hx, ht, by simp [hts, hgetD_slot t ht, hget]⟩
          · rintro ⟨hx, ht, hget⟩
            have hts : t ≠ sl := fun h => by
              simp only [h, ↓reduceIte, Option.some.injEq] at hget; exact hxi hget.symm
            simp only [hts, ↓reduceIte, hgetD_slot t ht] at hget
            exact ⟨hx, ht, hget⟩
      idToSlot_isSome := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨sl, by simp⟩
        · have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx')
          obtain ⟨t, ht⟩ := hV.idToSlot_isSome x hx'
          exact ⟨t, by simp [hxi, ht]⟩
      slotId_some_imp := fun t ht x hget => by
        simp only [Array.getElem_ofFn] at hget
        by_cases hts : t = sl
        · subst t
          simp only [↓reduceIte, Option.some.injEq] at hget; subst x
          exact ⟨Finset.mem_insert_self i S.ids, by simp⟩
        · simp only [hts, ↓reduceIte, hgetD_slot t ht] at hget
          obtain ⟨hx, hid⟩ := hV.slotId_some_imp t ht x hget
          have hxi : x ≠ i := fun h => hcan.2.1 (h ▸ hx)
          exact ⟨Finset.mem_insert_of_mem hx, by simp [hxi, hid]⟩
      freeSlots_nodup := hnd_fl.2
      freeSlots_mem := fun t => by
        simp only [Array.getElem_ofFn]
        constructor
        · intro ht
          have hts : t ≠ sl := fun h => hnd_fl.1 (h ▸ ht)
          obtain ⟨hlt_t, hnone⟩ := (hV.freeSlots_mem t).mp (hfl ▸ List.mem_cons_of_mem sl ht)
          exact ⟨hlt_t, by simp [hts, hgetD_slot t hlt_t, hnone]⟩
        · rintro ⟨hlt_t, hnone⟩
          have hts : t ≠ sl := fun h => by simp [h] at hnone
          simp only [hts, ↓reduceIte, hgetD_slot t hlt_t] at hnone
          have hm := (hV.freeSlots_mem t).mpr ⟨hlt_t, hnone⟩
          rw [hfl, List.mem_cons] at hm
          exact hm.resolve_left hts
      FB_spec := fun t ht => by
        simp only [Array.getElem_ofFn]
        by_cases hts : t = sl
        · subst t; simp
        · simp only [hts, ↓reduceIte, hgetD_slot t ht, hgetD_F t ht, hgetD_B t ht]
          have hfb := hV.FB_spec t ht
          cases hgt : tbl.slotId[t]'(hV.slotId_size ▸ ht) with
          | none => rw [hgt] at hfb; dsimp only at hfb ⊢; exact ⟨rfl, rfl⟩
          | some j =>
            rw [hgt] at hfb; dsimp only at hfb ⊢
            have hj : j ∈ S.ids := (hV.slotId_some_imp t ht j hgt).1
            rw [hfb.1, hfb.2, forwardOverlapsBounded_insert_ne hj,
              backwardOverlapsBounded_insert_ne hj]
            exact ⟨rfl, rfl⟩
      allOut_eq := by rw [hV.allOut_eq, ActiveSet.allOverlapsBounded_insert]
    }, rfl, by
      have h1 := card_forwardOverlapsBounded_le S' i ℓ
      have h2 := card_backwardOverlapsBounded_le S' i ℓ
      omega⟩

private theorem DynamicOutputTable.deleteRaw_validCore {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.ValidCore S ℓ)
    {i : ℕ} (hi : i ∈ S.ids) :
    let (tbl', cost) := tbl.deleteRaw i
    tbl'.ValidCore (S.erase i) ℓ ∧ tbl'.cap = tbl.cap ∧ cost ≤ 2 * S.card + 2 := by
  dsimp only [DynamicOutputTable.deleteRaw]
  obtain ⟨sl, hsl_eq⟩ := hV.idToSlot_isSome i hi
  obtain ⟨_, hsl_lt, hsl_id⟩ := (hV.idToSlot_some_iff i sl).mp hsl_eq
  rw [hsl_eq]; dsimp only
  have hgetD_slot : ∀ t (ht : t < tbl.cap),
      tbl.slotId.getD t none = tbl.slotId[t]'(hV.slotId_size ▸ ht) := fun t ht => by
    simp [Array.getD, hV.slotId_size, ht]
  have hgetD_F : ∀ t (ht : t < tbl.cap),
      tbl.F.getD t ∅ = tbl.F[t]'(hV.F_size ▸ ht) := fun t ht => by
    simp [Array.getD, hV.F_size, ht]
  have hgetD_B : ∀ t (ht : t < tbl.cap),
      tbl.B.getD t ∅ = tbl.B[t]'(hV.B_size ▸ ht) := fun t ht => by
    simp [Array.getD, hV.B_size, ht]
  have hfb_sl := hV.FB_spec sl hsl_lt
  rw [hsl_id] at hfb_sl; dsimp only at hfb_sl
  have hsl_not_free : sl ∉ tbl.freeSlots := fun hm => by
    obtain ⟨_, hnone⟩ := (hV.freeSlots_mem sl).mp hm
    rw [hsl_id] at hnone; simp at hnone
  refine ⟨{
    count_eq := by
      rw [hV.count_eq, ActiveSet.card_eq_ids_card, ActiveSet.card_eq_ids_card,
        ActiveSet.erase_ids, Finset.card_erase_of_mem hi]
    slotId_size := Array.size_ofFn
    F_size := Array.size_ofFn
    B_size := Array.size_ofFn
    idToSlot_some_iff := fun x t => by
      by_cases hxi : x = i
      · subst x
        simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hx; exact absurd hx (Finset.notMem_erase i S.ids)
      · simp only [hxi, ↓reduceIte, hV.idToSlot_some_iff x t, ActiveSet.erase_ids,
          Finset.mem_erase, Array.getElem_ofFn]
        constructor
        · rintro ⟨hx, ht, hget⟩
          have hts : t ≠ sl := fun h => by
            subst t; rw [hsl_id] at hget; exact hxi (Option.some.inj hget).symm
          exact ⟨⟨hxi, hx⟩, ht, by simp [hts, hgetD_slot t ht, hget]⟩
        · rintro ⟨⟨_, hx⟩, ht, hget⟩
          have hts : t ≠ sl := fun h => by simp [h] at hget
          simp only [hts, ↓reduceIte, hgetD_slot t ht] at hget
          exact ⟨hx, ht, hget⟩
    idToSlot_isSome := fun x hx => by
      have hxe := Finset.mem_erase.mp hx
      obtain ⟨t, ht⟩ := hV.idToSlot_isSome x hxe.2
      exact ⟨t, by simp [hxe.1, ht]⟩
    slotId_some_imp := fun t ht x hget => by
      simp only [Array.getElem_ofFn] at hget
      have hts : t ≠ sl := fun h => by simp [h] at hget
      simp only [hts, ↓reduceIte, hgetD_slot t ht] at hget
      obtain ⟨hx, hid⟩ := hV.slotId_some_imp t ht x hget
      have hxi : x ≠ i := fun h => hts (Option.some.inj (hid.symm.trans (h ▸ hsl_eq)))
      exact ⟨Finset.mem_erase.mpr ⟨hxi, hx⟩, by simp [hxi, hid]⟩
    freeSlots_nodup := List.nodup_cons.mpr ⟨hsl_not_free, hV.freeSlots_nodup⟩
    freeSlots_mem := fun t => by
      simp only [List.mem_cons, Array.getElem_ofFn, hV.freeSlots_mem]
      constructor
      · rintro (rfl | ⟨ht, hnone⟩)
        · exact ⟨hsl_lt, by simp⟩
        · have hts : t ≠ sl := fun h => hsl_not_free (h ▸ (hV.freeSlots_mem t).mpr ⟨ht, hnone⟩)
          exact ⟨ht, by simp [hts, hgetD_slot t ht, hnone]⟩
      · rintro ⟨ht, hnone⟩
        by_cases hts : t = sl
        · exact Or.inl hts
        · simp only [hts, ↓reduceIte, hgetD_slot t ht] at hnone
          exact Or.inr ⟨ht, hnone⟩
    FB_spec := fun t ht => by
      simp only [Array.getElem_ofFn]
      by_cases hts : t = sl
      · subst t; simp
      · simp only [hts, ↓reduceIte, hgetD_slot t ht, hgetD_F t ht, hgetD_B t ht]
        have hfb := hV.FB_spec t ht
        cases hgt : tbl.slotId[t]'(hV.slotId_size ▸ ht) with
        | none => rw [hgt] at hfb; dsimp only at hfb; rw [hfb.1, hfb.2]; simp
        | some j =>
          rw [hgt] at hfb; dsimp only at hfb ⊢
          have hj_s : j ∈ S.ids := (hV.slotId_some_imp t ht j hgt).1
          have hji : j ≠ i := fun h =>
            hts (Option.some.inj ((hV.slotId_some_imp t ht j hgt).2.symm.trans (h ▸ hsl_eq)))
          have hj' : j ∈ (S.erase i).ids := Finset.mem_erase.mpr ⟨hji, hj_s⟩
          rw [hfb.1, hfb.2, forwardOverlapsBounded_erase_ne hj',
            backwardOverlapsBounded_erase_ne hj']
          exact ⟨rfl, rfl⟩
    allOut_eq := by
      rw [hV.allOut_eq, hgetD_F sl hsl_lt, hgetD_B sl hsl_lt, hfb_sl.1, hfb_sl.2,
        ActiveSet.allOverlapsBounded_erase]
  }, rfl, by
    rw [hgetD_F sl hsl_lt, hgetD_B sl hsl_lt, hfb_sl.1, hfb_sl.2]
    have h1 := card_forwardOverlapsBounded_le S i ℓ
    have h2 := card_backwardOverlapsBounded_le S i ℓ
    omega⟩

/-- Exact correctness and amortized `O(k)` time bound for `DynamicOutputTable.insert`. -/
theorem DynamicOutputTable.insert_spec {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.Valid S ℓ)
    {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    let S' := S.insert i s hcan
    let (tbl', cost) := tbl.insert i (S'.forwardOverlapsBounded i ℓ)
      (S'.backwardOverlapsBounded i ℓ)
    tbl'.Valid S' ℓ ∧
    cost + tablePotential S'.card tbl'.cap ≤
      50 * S.card + 15 + tablePotential S.card tbl.cap := by
  intro S'
  obtain ⟨hcap_inv, hcore⟩ := hV
  have hcard' : S'.card = S.card + 1 := ActiveSet.card_insert S i s hcan
  dsimp only [DynamicOutputTable.insert]
  rw [hcore.count_eq]
  by_cases hlt : S.card < tbl.cap
  · simp only [hlt, ↓reduceIte]
    have hins := DynamicOutputTable.insertRaw_validCore hcore hcan hlt
    dsimp only at hins
    rcases hr : tbl.insertRaw i (S'.forwardOverlapsBounded i ℓ)
        (S'.backwardOverlapsBounded i ℓ) with ⟨tbl', cost⟩
    rw [hr] at hins; dsimp only at hins ⊢
    obtain ⟨hcore', hcap_eq, hc⟩ := hins
    have hci' : TableCapInv S'.card tbl'.cap := by
      rw [hcap_eq]
      rcases hcap_inv with ⟨_, hc0⟩ | ⟨hk, hm, h4, _⟩
      · omega
      · exact Or.inr ⟨by omega, hm, by omega, by omega⟩
    refine ⟨⟨hci', hcore'⟩, ?_⟩
    have hcap_lt : tbl.cap < 4 * S.card := by
      rcases hcap_inv with ⟨_, hc0⟩ | ⟨_, _, h4, _⟩ <;> omega
    have hstep := tablePotential_step_le S.card (S.card + 1) tbl.cap le_rfl (by omega)
    rw [hcap_eq, hcard']
    rw [show (S.insert i s hcan).card = S.card + 1 from hcard'] at hc
    omega
  · simp only [hlt, ↓reduceIte]
    by_cases hc0 : tbl.cap = 0
    · simp only [hc0, ↓reduceIte]
      have hk0 : S.card = 0 := by
        rcases hcap_inv with ⟨hk, _⟩ | ⟨_, ⟨m, hm, hpow⟩, _, _⟩
        · exact hk
        · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm; omega
      have hreb := DynamicOutputTable.rebuild_validCore hcore (newCap := 2) (by omega)
      rcases hrb : tbl.rebuild 2 with ⟨tbl1, cReb⟩
      rw [hrb] at hreb; dsimp only at hreb ⊢
      obtain ⟨hcore1, hcap1, hcReb⟩ := hreb
      have hins := DynamicOutputTable.insertRaw_validCore hcore1 hcan (by omega)
      dsimp only at hins
      rcases hin : tbl1.insertRaw i (S'.forwardOverlapsBounded i ℓ)
          (S'.backwardOverlapsBounded i ℓ) with ⟨tbl2, cIns⟩
      rw [hin] at hins; dsimp only at hins ⊢
      obtain ⟨hcore2, hcap2, hcIns⟩ := hins
      have hall_le := card_allOverlapsBounded_le S ℓ
      refine ⟨⟨Or.inr ⟨by omega, ⟨1, le_rfl, by omega⟩, by omega, by omega⟩, hcore2⟩, ?_⟩
      rw [hcap2, hcap1, hcard', hk0]
      rw [hc0] at hcReb
      rw [show (S.insert i s hcan).card = S.card + 1 from hcard', hk0] at hcIns
      rw [hk0] at hall_le
      simp only [Nat.zero_add, tablePotential, ge_iff_le, le_refl, ↓reduceIte,
        Nat.sub_self, mul_zero] at hall_le ⊢
      omega
    · simp only [hc0, ↓reduceIte]
      have hk_eq : S.card = tbl.cap := by
        rcases hcap_inv with ⟨_, hc⟩ | ⟨_, _, _, hle⟩ <;> omega
      obtain ⟨m, hm, hpow⟩ : ∃ m ≥ 1, tbl.cap = 2 ^ m := by
        rcases hcap_inv with ⟨_, hc⟩ | ⟨_, h, _, _⟩
        · exact absurd hc hc0
        · exact h
      have hcap2 : 2 ≤ tbl.cap := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm; simpa [← hpow] using this
      have hreb := DynamicOutputTable.rebuild_validCore hcore (newCap := 2 * tbl.cap) (by omega)
      rcases hrb : tbl.rebuild (2 * tbl.cap) with ⟨tbl1, cReb⟩
      rw [hrb] at hreb; dsimp only at hreb ⊢
      obtain ⟨hcore1, hcap1, hcReb⟩ := hreb
      have hins := DynamicOutputTable.insertRaw_validCore hcore1 hcan (by omega)
      dsimp only at hins
      rcases hin : tbl1.insertRaw i (S'.forwardOverlapsBounded i ℓ)
          (S'.backwardOverlapsBounded i ℓ) with ⟨tbl2, cIns⟩
      rw [hin] at hins; dsimp only at hins ⊢
      obtain ⟨hcore2, hcap2, hcIns⟩ := hins
      have hall_le := card_allOverlapsBounded_le S ℓ
      have hci' : TableCapInv S'.card tbl2.cap := by
        rw [hcap2, hcap1, hcard']
        exact Or.inr ⟨by omega, ⟨m + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm, ← hpow]⟩,
          by omega, by omega⟩
      refine ⟨⟨hci', hcore2⟩, ?_⟩
      have hdbl := tablePotential_double_le tbl.cap
      rw [hcap2, hcap1, hcard', hk_eq]
      rw [show (S.insert i s hcan).card = S.card + 1 from hcard', hk_eq] at hcIns
      rw [hk_eq] at hall_le
      omega

/-- Exact correctness and amortized `O(k)` time bound for `DynamicOutputTable.delete`. -/
theorem DynamicOutputTable.delete_spec {α : Type} [DecidableEq α]
    {S : ActiveSet α} {ℓ : ℕ} {tbl : DynamicOutputTable} (hV : tbl.Valid S ℓ)
    {i : ℕ} (hi : i ∈ S.ids) :
    let S' := S.erase i
    let (tbl', cost) := tbl.delete i
    tbl'.Valid S' ℓ ∧
    cost + tablePotential S'.card tbl'.cap ≤
      50 * S.card + 15 + tablePotential S.card tbl.cap := by
  intro S'
  obtain ⟨hcap_inv, hcore⟩ := hV
  have hk_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hcard' : S'.card = S.card - 1 := by
    have := ActiveSet.card_erase S hi; change S'.card + 1 = S.card at this; omega
  obtain ⟨m, hm, hpow, h4lt, hkle⟩ :
      ∃ m ≥ 1, tbl.cap = 2 ^ m ∧ tbl.cap < 4 * S.card ∧ S.card ≤ tbl.cap := by
    rcases hcap_inv with ⟨hk0, _⟩ | ⟨_, ⟨m, hm, hpow⟩, h4, hle⟩
    · omega
    · exact ⟨m, hm, hpow, h4, hle⟩
  have hcap2 : 2 ≤ tbl.cap := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm; simpa [← hpow] using this
  dsimp only [DynamicOutputTable.delete]
  have hdel := DynamicOutputTable.deleteRaw_validCore hcore hi
  rcases hdr : tbl.deleteRaw i with ⟨tbl1, cDel⟩
  rw [hdr] at hdel; dsimp only at hdel ⊢
  obtain ⟨hcore1, hcap1, hcDel⟩ := hdel
  rw [hcore1.count_eq, hcap1]
  by_cases hk0' : (S.erase i).card = 0
  · simp only [hk0', ↓reduceIte]
    have hS'_ids : S'.ids = ∅ := Finset.card_eq_zero.mp hk0'
    have hS'_eq : S' = ActiveSet.empty := by
      ext j
      · simp [hS'_ids]
      · simp [S'.outside j (by simp [hS'_ids])]
    refine ⟨hS'_eq ▸ DynamicOutputTable.init_valid ℓ, ?_⟩
    rw [show S'.card = 0 from hk0']
    simp only [DynamicOutputTable.init, tablePotential_zero]
    omega
  · simp only [hk0', ↓reduceIte]
    have hk'_pos : 1 ≤ S'.card := by change 1 ≤ (S.erase i).card; omega
    by_cases hhalve : 4 * (S.erase i).card ≤ tbl.cap
    · simp only [hhalve, ↓reduceIte]
      change 4 * S'.card ≤ tbl.cap at hhalve
      have hm2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        rw [hm1] at hpow; omega
      have hdiv4 : 4 ∣ tbl.cap := by
        rw [hpow]
        refine ⟨2 ^ (m - 2), ?_⟩
        have hm_eq : m = 2 + (m - 2) := by omega
        conv_lhs => rw [hm_eq, Nat.pow_add]
      have hcap_eq : tbl.cap = 4 * S'.card := by
        obtain ⟨q, hq⟩ := hdiv4; omega
      have hhalf_eq : tbl.cap / 2 = 2 * S'.card := by omega
      have hhalf_pow : tbl.cap / 2 = 2 ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have h2 : tbl.cap = 2 ^ (m - 1) * 2 := by rw [hpow]; conv_lhs => rw [hm_eq, Nat.pow_succ]
        omega
      have hreb := DynamicOutputTable.rebuild_validCore hcore1 (newCap := tbl.cap / 2)
        (by change S'.card ≤ tbl.cap / 2; omega)
      rcases hrb : tbl1.rebuild (tbl.cap / 2) with ⟨tbl2, cReb⟩
      rw [hrb] at hreb; dsimp only at hreb ⊢
      obtain ⟨hcore2, hcap2_eq, hcReb⟩ := hreb
      have hci' : TableCapInv S'.card tbl2.cap :=
        Or.inr ⟨hk'_pos, ⟨m - 1, by omega, hcap2_eq.trans hhalf_pow⟩, by omega, by omega⟩
      refine ⟨⟨hci', hcore2⟩, ?_⟩
      have hall_le := card_allOverlapsBounded_le S' ℓ
      have hhlv := tablePotential_halve_le S'.card
      have hS_eq : S.card = S'.card + 1 := by omega
      rw [hcap2_eq, hhalf_eq, hcap_eq, hS_eq]
      rw [hcap1, hhalf_eq, hcap_eq] at hcReb
      rw [hS_eq] at hcDel
      change cReb = 4 * S'.card + 2 * S'.card + 2 * (S'.allOverlapsBounded ℓ).card + 1 at hcReb
      omega
    · simp only [hhalve, ↓reduceIte]
      change ¬ 4 * S'.card ≤ tbl.cap at hhalve
      have hci' : TableCapInv S'.card tbl1.cap := by
        rw [hcap1]; exact Or.inr ⟨hk'_pos, ⟨m, hm, hpow⟩, by omega, by omega⟩
      refine ⟨⟨hci', hcore1⟩, ?_⟩
      have hstep := tablePotential_step_le S.card S'.card tbl.cap (by omega) (by omega)
      rw [hcap1]
      omega

end OutputTable

/-! ## Section 2: Section 6.1 Insert-Only Worst-Case Suffix-Tree APSP (`main.tex:871–897`) -/

section SuffixTreeInsertOnly

variable {α : Type} [LinearOrder α] [Fintype α]

/-- **Section 6.1 (`main.tex:871–897`)**:
Using `STree(𝒮)` and `STree(𝒮^R)` of `O(‖𝒮‖)` space (`≤ 88 * ‖𝒮'‖ + 40`), inserting a fresh
non-empty string `S_i` updates both generalized suffix trees and computes exact
`(ℱ_i^{≥ ℓ}, ℬ_i^{≥ ℓ})` in **worst-case** `O(|S_i| (log σ + 1) + k)` time. -/
theorem stree_insert_forward_backward {S : ActiveSet α} {fwd rev : ConcreteSTree α}
    (hfwd : fwd.Valid S) (hrev : rev.Valid S.reverse)
    {i : ℕ} {s : List α} (hcan : S.CanInsert i s) (ℓ : ℕ) :
    let S' := S.insert i s hcan
    let (fwd', fwdRep, cFwd) := fwd.insertAndQueryForward i ℓ s
    let (rev', revRep, cRev) := rev.insertAndQueryForward i ℓ s.reverse
    let backRep := revRep.image fun e => (e.2.1, e.1, e.2.2)
    fwd'.Valid S' ∧
    rev'.Valid S'.reverse ∧
    fwd'.space + rev'.space ≤ 88 * S'.totalLen + 40 ∧
    fwdRep = S'.forwardOverlapsBounded i ℓ ∧
    backRep = S'.backwardOverlapsBounded i ℓ ∧
    cFwd + cRev ≤ 48 * s.length * (Nat.log 2 (Fintype.card α) + 1) +
      82 * s.length + 8 * S'.card + 44 := by
  have hcanR : S.reverse.CanInsert i s.reverse := by
    refine ⟨fun h => hcan.1 (List.reverse_eq_nil_iff.mp h), hcan.2.1, fun j hj heq => ?_⟩
    exact hcan.2.2 j hj (List.reverse_injective heq)
  have hrev_eq : S.reverse.insert i s.reverse hcanR = (S.insert i s hcan).reverse :=
    ActiveSet.reverse_insert S i s hcan hcanR
  have h1 := ConcreteSTree.insertAndQueryForward_spec hfwd hcan ℓ
  have h2 := ConcreteSTree.insertAndQueryForward_spec hrev hcanR ℓ
  rcases hf : fwd.insertAndQueryForward i ℓ s with ⟨fwd', fwdRep, cFwd⟩
  rcases hr : rev.insertAndQueryForward i ℓ s.reverse with ⟨rev', revRep, cRev⟩
  rw [hf] at h1; rw [hr] at h2; dsimp only at h1 h2 ⊢
  obtain ⟨hfV, hfSp, hfRep, hfCard, hfCost⟩ := h1
  obtain ⟨hrV, hrSp, hrRep, hrCard, hrCost⟩ := h2
  rw [hrev_eq] at hrV hrSp hrRep hrCard
  simp only [ActiveSet.reverse_totalLen, ActiveSet.reverse_card,
    List.length_reverse] at hrSp hrCard hrCost
  refine ⟨hfV, hrV, by omega, hfRep, ?_, ?_⟩
  · rw [hrRep, ActiveSet.backwardOverlapsBounded_eq_image_reverse]
  · have hadd : 24 * s.length * (Nat.log 2 (Fintype.card α) + 1) +
        24 * s.length * (Nat.log 2 (Fintype.card α) + 1) =
        48 * s.length * (Nat.log 2 (Fintype.card α) + 1) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega

end SuffixTreeInsertOnly

/-! ## Section 3: Fully Dynamic APSP Data Structure, Theorem 6 & Corollary 3 -/

section FullyDynamic

variable {α : Type} [LinearOrder α] [Fintype α]

/-- Fully dynamic APSP data structure (`main.tex:859–977`): paired generalized suffix trees
`STree(𝒮)` and `STree(𝒮^R)` together with the doubling/halving dynamic output arrays `F` and `B`.
-/
structure FullyDynamicAPSPState (α : Type) where
  /-- Generalized suffix tree + `ComTrie` over `𝒮`. -/
  fwd : ConcreteSTree α
  /-- Generalized suffix tree + `ComTrie` over `𝒮^R`. -/
  rev : ConcreteSTree α
  /-- Dynamic doubling/halving output arrays `F` and `B` storing `ℒ_𝒮^{≥ ℓ}`. -/
  tbl : DynamicOutputTable

/-- Initial empty fully dynamic APSP data structure. -/
@[expose] def FullyDynamicAPSPState.init : FullyDynamicAPSPState α where
  fwd := ConcreteSTree.init
  rev := ConcreteSTree.init
  tbl := DynamicOutputTable.init

/-- Working space of the indexing structures (`STree(𝒮)`, `STree(𝒮^R)`, and the `O(k)` dynamic
array headers of `F`, `B`, `slotId`), excluding the `O(k^2)` output entries stored inside
`ℒ_𝒮^{≥ ℓ}` (`main.tex:942–968`). -/
@[expose] def FullyDynamicAPSPState.indexSpace (st : FullyDynamicAPSPState α) : ℕ :=
  st.fwd.space + st.rev.space + 3 * st.tbl.cap

/-- Representation invariant tying `FullyDynamicAPSPState α` to `S : ActiveSet α` and threshold `ℓ`.
-/
@[expose] def FullyDynamicAPSPState.Rep (ℓ : ℕ) (S : ActiveSet α)
    (st : FullyDynamicAPSPState α) : Prop :=
  st.fwd.Valid S ∧ st.rev.Valid S.reverse ∧ st.tbl.Valid S ℓ

omit [Fintype α] in
theorem FullyDynamicAPSPState.init_rep (ℓ : ℕ) :
    FullyDynamicAPSPState.Rep ℓ (ActiveSet.empty (α := α)) FullyDynamicAPSPState.init :=
  ⟨ConcreteSTree.init_valid, by
    rw [ActiveSet.empty_reverse]; exact ConcreteSTree.init_valid,
    DynamicOutputTable.init_valid ℓ⟩

omit [Fintype α] in
theorem FullyDynamicAPSPState.Rep.indexSpace_le {ℓ : ℕ} {S : ActiveSet α}
    {st : FullyDynamicAPSPState α} (hR : st.Rep ℓ S) :
    st.indexSpace ≤ 100 * S.totalLen + 40 := by
  have h1 := hR.1.space_le
  have h2 : st.rev.space ≤ 44 * S.totalLen + 20 := by
    simpa [ActiveSet.reverse_totalLen] using hR.2.1.space_le
  have h3 := hR.2.2.cap_le
  have h4 := S.card_le_totalLen
  unfold FullyDynamicAPSPState.indexSpace
  omega

/-- Concrete execution step of `FullyDynamicAPSPState` for length threshold `ℓ`. -/
@[expose] def FullyDynamicAPSPState.stepImpl (ℓ : ℕ) (st : FullyDynamicAPSPState α) :
    (o : FullyDynamicAPSP.Op α) → FullyDynamicAPSPState α × FullyDynamicAPSP.Result o × ℕ
  | .insert i s =>
    let (fwd', fwdRep, cFwd) := st.fwd.insertAndQueryForward i ℓ s
    let (rev', revRep, cRev) := st.rev.insertAndQueryForward i ℓ s.reverse
    let backRep := revRep.image fun e => (e.2.1, e.1, e.2.2)
    let (tbl', cTbl) := st.tbl.insert i fwdRep backRep
    (⟨fwd', rev', tbl'⟩, tbl'.allOut, cFwd + cRev + cTbl)
  | .delete i =>
    let (fwd', cFwd) := st.fwd.deleteString i
    let (rev', cRev) := st.rev.deleteString i
    let (tbl', cTbl) := st.tbl.delete i
    (⟨fwd', rev', tbl'⟩, tbl'.allOut, cFwd + cRev + cTbl)

end FullyDynamic

/-- Native execution relation (`Cslib.DataStructure.Execution`) for `FullyDynamicAPSPState` with
exact operation-cost trace `ℕ`. -/
@[expose] def fullyDynamicAPSPExec (α : Type) [LinearOrder α] (ℓ : ℕ) :
    Execution (fullyDynamicAPSPSpec α ℓ) (FullyDynamicAPSPState α) ℕ :=
  fun c o a c' cost => (c', a, cost) = c.stepImpl ℓ o

/-- Nonnegative potential function amortizing `FullyDynamicAPSPState` (`0` on `init`). -/
@[expose] def fullyDynamicAPSPPotential {α : Type} (S : ActiveSet α)
    (st : FullyDynamicAPSPState α) : ℕ :=
  tablePotential S.card st.tbl.cap

/-- Per-operation amortized charge `O(|S_i| (log σ + 1) + k)` for fully dynamic APSP
(`main.tex:965, 974`). -/
@[expose] def fullyDynamicAPSPCharge (α : Type) [Fintype α] (S : ActiveSet α) :
    FullyDynamicAPSP.Op α → ℕ
  | .insert _ s =>
    (48 * (Nat.log 2 (Fintype.card α) + 1) + 82) * s.length + 58 * S.card + 67
  | .delete i =>
    (32 * (Nat.log 2 (Fintype.card α) + 1) + 20) * (S.strOf i).length + 50 * S.card + 35

theorem fullyDynamicAPSPPotential_init {α : Type} :
    fullyDynamicAPSPPotential (ActiveSet.empty : ActiveSet α) FullyDynamicAPSPState.init = 0 := rfl

/-- Single-step correctness, `O(n)` indexing space, and amortized `O(|S_i| (log σ + 1) + k)`
potential inequality for `FullyDynamicAPSPState.stepImpl`. -/
private theorem fullyDynamicAPSP_step_spec {α : Type} [LinearOrder α] [Fintype α]
    (ℓ : ℕ) {S : ActiveSet α}
    {st : FullyDynamicAPSPState α} {o : FullyDynamicAPSP.Op α} {a : FullyDynamicAPSP.Result o}
    {st' : FullyDynamicAPSPState α} {cost : ℕ}
    (hR : st.Rep ℓ S) (hv : (fullyDynamicAPSPSpec α ℓ).valid S o)
    (he : fullyDynamicAPSPExec α ℓ st o a st' cost) :
    let (S', res) := FullyDynamicAPSP.stepFn ℓ S o
    a = res ∧
    st'.Rep ℓ S' ∧
    st'.indexSpace ≤ 100 * S'.totalLen + 40 ∧
    cost + fullyDynamicAPSPPotential S' st' ≤
      fullyDynamicAPSPCharge α S o + fullyDynamicAPSPPotential S st := by
  cases o with
  | insert i s =>
    have hcan : S.CanInsert i s := hv
    have hstree := stree_insert_forward_backward hR.1 hR.2.1 hcan ℓ
    have htbl := DynamicOutputTable.insert_spec hR.2.2 hcan
    dsimp only at htbl
    simp only [fullyDynamicAPSPExec, FullyDynamicAPSPState.stepImpl] at he
    rcases hf : st.fwd.insertAndQueryForward i ℓ s with ⟨fwd', fwdRep, cFwd⟩
    rcases hr : st.rev.insertAndQueryForward i ℓ s.reverse with ⟨rev', revRep, cRev⟩
    rw [hf, hr] at hstree he
    dsimp only at hstree he
    obtain ⟨hfV, hrV, _, hfRep, hbRep, htreeCost⟩ := hstree
    rw [hfRep, hbRep] at he
    rcases ht : st.tbl.insert i ((S.insert i s hcan).forwardOverlapsBounded i ℓ)
        ((S.insert i s hcan).backwardOverlapsBounded i ℓ) with ⟨tbl', cTbl⟩
    rw [ht] at htbl he
    dsimp only at htbl he
    rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨htV, htAmort⟩ := htbl
    have hR' : FullyDynamicAPSPState.Rep ℓ (S.insert i s hcan) ⟨fwd', rev', tbl'⟩ :=
      ⟨hfV, hrV, htV⟩
    rw [FullyDynamicAPSP.stepFn_insert_of_can ℓ S hcan]
    dsimp only
    refine ⟨htV.2.allOut_eq, hR', hR'.indexSpace_le, ?_⟩
    unfold fullyDynamicAPSPPotential fullyDynamicAPSPCharge
    dsimp only
    have hcard' : (S.insert i s hcan).card = S.card + 1 := ActiveSet.card_insert S i s hcan
    rw [hcard'] at htreeCost
    have hmul : (48 * (Nat.log 2 (Fintype.card α) + 1) + 82) * s.length =
        48 * s.length * (Nat.log 2 (Fintype.card α) + 1) + 82 * s.length := by
      rw [Nat.add_mul, Nat.mul_right_comm]
    omega
  | delete i =>
    have hi : i ∈ S.ids := hv
    have hrev_er : S.reverse.erase i = (S.erase i).reverse := ActiveSet.reverse_erase S i
    have hfSpec := ConcreteSTree.deleteString_spec hR.1 hi
    have hrSpec := ConcreteSTree.deleteString_spec hR.2.1 (by simpa using hi)
    have htSpec := DynamicOutputTable.delete_spec hR.2.2 hi
    simp only [fullyDynamicAPSPExec, FullyDynamicAPSPState.stepImpl] at he
    rcases hf : st.fwd.deleteString i with ⟨fwd', cFwd⟩
    rcases hr : st.rev.deleteString i with ⟨rev', cRev⟩
    rcases ht : st.tbl.delete i with ⟨tbl', cTbl⟩
    rw [hf] at hfSpec he; rw [hr] at hrSpec he; rw [ht] at htSpec he
    dsimp only at hfSpec hrSpec htSpec he
    rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨hfV, _, hfCost⟩ := hfSpec
    obtain ⟨hrV, _, hrCost⟩ := hrSpec
    obtain ⟨htV, htAmort⟩ := htSpec
    rw [hrev_er] at hrV
    simp only [ActiveSet.reverse_strOf, List.length_reverse] at hrCost
    have hR' : FullyDynamicAPSPState.Rep ℓ (S.erase i) ⟨fwd', rev', tbl'⟩ := ⟨hfV, hrV, htV⟩
    rw [FullyDynamicAPSP.stepFn_delete]
    dsimp only
    refine ⟨htV.2.allOut_eq, hR', hR'.indexSpace_le, ?_⟩
    unfold fullyDynamicAPSPPotential fullyDynamicAPSPCharge
    dsimp only
    have hmul : (32 * (Nat.log 2 (Fintype.card α) + 1) + 20) * (S.strOf i).length =
        32 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) + 20 * (S.strOf i).length := by
      rw [Nat.add_mul, Nat.mul_right_comm]
    have hadd : 16 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) +
        16 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) =
        32 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega

/-- `Cslib.DataStructure.StateTransitionImpl` witnessing functional soundness and totality of
`FullyDynamicAPSPState` for `fullyDynamicAPSPSpec α ℓ` (`main.tex:962–977`). -/
def fullyDynamicAPSPImpl (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    StateTransitionImpl (fullyDynamicAPSPSpec α ℓ) (fullyDynamicAPSPExec α ℓ) where
  rep := FullyDynamicAPSPState.Rep ℓ
  total {s c} o _ _ :=
    let res := c.stepImpl ℓ o
    ⟨res.2.1, res.1, res.2.2, rfl⟩
  correct hr hv he := by
    have h := fullyDynamicAPSP_step_spec ℓ hr hv he
    dsimp only at h
    exact ⟨(FullyDynamicAPSP.stepFn ℓ _ _).1, Prod.ext rfl h.1, h.2.1⟩

/-- `Cslib.DataStructure.Amortized` certificate for `fullyDynamicAPSPImpl α ℓ` with potential
`fullyDynamicAPSPPotential` and charge `O(|S_i| (log σ + 1) + k)`. -/
theorem fullyDynamicAPSPAmortized (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    Amortized (fullyDynamicAPSPImpl α ℓ) id fullyDynamicAPSPPotential
      (fullyDynamicAPSPCharge α) where
  step hr hv he := by
    have h := fullyDynamicAPSP_step_spec ℓ hr hv he
    dsimp only at h
    exact ⟨(FullyDynamicAPSP.stepFn ℓ _ _).1, Prod.ext rfl h.1, h.2.1, h.2.2.2⟩

/-- **Theorem 6 (`theo:fully_dynamic`, `main.tex:962–968`)**:
There exists a suffix-tree-based data structure (`FullyDynamicAPSPState α`) of `O(n)` indexing
space (`≤ 100 n + 40`, with dynamic output arrays `F`, `B` of capacity `≤ 4 k` storing exact
`ℒ_𝒮`) solving the fully dynamic APSP problem (`fullyDynamicAPSPSpec α 0`) in amortized
`O(|S_i| (log σ + 1) + k)` time for every insertion and deletion, packaged with its
`Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Amortized` certificates and
zero initial potential. -/
theorem theo_fully_dynamic (α : Type) [LinearOrder α] [Fintype α] :
    (fullyDynamicAPSPImpl α 0).rep ActiveSet.empty FullyDynamicAPSPState.init ∧
    fullyDynamicAPSPPotential (ActiveSet.empty : ActiveSet α) FullyDynamicAPSPState.init = 0 ∧
    (∀ S st, (fullyDynamicAPSPImpl α 0).rep S st →
      st.indexSpace ≤ 100 * S.totalLen + 40 ∧
      st.tbl.cap ≤ 4 * S.card ∧
      st.tbl.allOut = S.allOverlapsBounded 0) ∧
    Amortized (fullyDynamicAPSPImpl α 0) id fullyDynamicAPSPPotential
      (fullyDynamicAPSPCharge α) :=
  ⟨FullyDynamicAPSPState.init_rep 0, fullyDynamicAPSPPotential_init,
    fun _ _ hR => ⟨hR.indexSpace_le, hR.2.2.cap_le, hR.2.2.2.allOut_eq⟩,
    fullyDynamicAPSPAmortized α 0⟩

/-- **Corollary 3 (`coro:fully_dynamic_length`, `main.tex:970–977`)**:
For any length threshold `ℓ > 0` (indeed any `ℓ : ℕ`), there exists a suffix-tree-based data
structure (`FullyDynamicAPSPState α`) of `O(n)` indexing space (`≤ 100 n + 40`, with dynamic
output arrays `F`, `B` of capacity `≤ 4 k` storing exact `ℒ_𝒮^{≥ ℓ}`) solving the length-bounded
fully dynamic APSP problem (`fullyDynamicAPSPSpec α ℓ`) in amortized `O(|S_i| (log σ + 1) + k)`
time for every insertion and deletion. -/
theorem coro_fully_dynamic_length (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    (fullyDynamicAPSPImpl α ℓ).rep ActiveSet.empty FullyDynamicAPSPState.init ∧
    fullyDynamicAPSPPotential (ActiveSet.empty : ActiveSet α) FullyDynamicAPSPState.init = 0 ∧
    (∀ S st, (fullyDynamicAPSPImpl α ℓ).rep S st →
      st.indexSpace ≤ 100 * S.totalLen + 40 ∧
      st.tbl.cap ≤ 4 * S.card ∧
      st.tbl.allOut = S.allOverlapsBounded ℓ) ∧
    Amortized (fullyDynamicAPSPImpl α ℓ) id fullyDynamicAPSPPotential
      (fullyDynamicAPSPCharge α) :=
  ⟨FullyDynamicAPSPState.init_rep ℓ, fullyDynamicAPSPPotential_init,
    fun _ _ hR => ⟨hR.indexSpace_le, hR.2.2.cap_le, hR.2.2.2.allOut_eq⟩,
    fullyDynamicAPSPAmortized α ℓ⟩

/-! ## Section 4: Unconditional Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Figure 1 (`main.tex:246–254`) 9-string benchmark over the 3-letter alphabet `Fin 3`
(`0 = a`, `1 = b`, `2 = c`): `{"abaa","abac","abb","abcb","bab","babaa","bb","bbaa","bbba"}`. -/
@[expose] def fig1Strings : List (List (Fin 3)) :=
  [ [0, 1, 0, 0], [0, 1, 0, 2], [0, 1, 1], [0, 1, 2, 1],
    [1, 0, 1], [1, 0, 1, 0, 0], [1, 1], [1, 1, 0, 0], [1, 1, 1, 0] ]

/-- Helper: exact `lspo [1, 0, 1] [0, 1, 0, 0] = [0, 1]` over `Fin 3`. -/
private theorem lspo_bab_abaa :
    lspo ([1, 0, 1] : List (Fin 3)) [0, 1, 0, 0] = [0, 1] := by
  symm
  refine eq_lspo (by decide) (by decide) fun u hus hup => ?_
  have hle : u.length ≤ 3 := hus.length_le
  by_contra hgt; push Not at hgt
  simp only [List.length_cons, List.length_nil] at hgt
  have hlen3 : u.length = 3 := by omega
  have hu : u = [1, 0, 1] := by
    obtain ⟨p, hp⟩ := hus
    have hplen : p.length = 0 := by
      have := congrArg List.length hp; simp at this; omega
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero hplen
    simpa [hp0] using hp
  subst hu; exact absurd hup (by decide)

/-- Helper: exact `lspo [1, 0, 1, 0, 0] [0, 1, 0, 0] = [0, 1, 0, 0]` over `Fin 3`. -/
private theorem lspo_babaa_abaa :
    lspo ([1, 0, 1, 0, 0] : List (Fin 3)) [0, 1, 0, 0] = [0, 1, 0, 0] := by
  symm
  exact eq_lspo (by decide) List.prefix_rfl fun _ _ hup => hup.length_le

/-- Helper: exact `lspo [0, 1, 0, 2] [0, 1, 0, 0] = []` over `Fin 3` (`"abac"` ends with `2`,
while `"abaa"` contains no `2`). -/
private theorem lspo_abac_abaa :
    lspo ([0, 1, 0, 2] : List (Fin 3)) [0, 1, 0, 0] = [] := by
  symm
  refine eq_lspo List.nil_suffix List.nil_prefix fun u hus hup => ?_
  by_cases hnil : u = []
  · simp [hnil]
  · exfalso
    have h2u : (2 : Fin 3) ∈ u := by
      obtain ⟨p, hp⟩ := hus
      have hlast : (p ++ u).getLast (by simp [hnil]) = (2 : Fin 3) := by simp [hp]
      rw [List.getLast_append_of_ne_nil (by simp [hnil]) hnil] at hlast
      exact hlast ▸ List.getLast_mem hnil
    have h2t : (2 : Fin 3) ∈ ([0, 1, 0, 0] : List (Fin 3)) := hup.subset h2u
    exact absurd h2t (by decide)

/-- Unconditional non-degenerate intended-domain witness verifying that the 9 strings from
Figure 1 (`main.tex:246–254`) satisfy all standing hypotheses of static APSP (`theo_static_ordered`
and `theo_static_integer`) with concrete non-trivial `lspo` values. -/
theorem witness_fig1_static :
    fig1Strings.length = 9 ∧
    (∀ s ∈ fig1Strings, s ≠ []) ∧
    fig1Strings.Nodup ∧
    (lspo ([1, 0, 1] : List (Fin 3)) [0, 1, 0, 0]).length = 2 ∧
    (lspo ([1, 0, 1, 0, 0] : List (Fin 3)) [0, 1, 0, 0]).length = 4 ∧
    (lspo ([0, 1, 0, 2] : List (Fin 3)) [0, 1, 0, 0]).length = 0 := by
  refine ⟨rfl, ?_, by decide, by rw [lspo_bab_abaa]; rfl, by rw [lspo_babaa_abaa]; rfl,
    by rw [lspo_abac_abaa]; rfl⟩
  intro s hs
  simp only [fig1Strings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness for `theo_fully_dynamic`,
`coro_fully_dynamic_length`, and `theo_STree_insert` on a concrete multi-step insert/delete
sequence over `Fin 3` (`"bab"`, `"abaa"`, then deleting `"bab"`), yielding exact non-trivial
overlap `(0, 1, 2)` (`"ab"`). -/
theorem witness_fully_dynamic_trace :
    ∃ (S₁ S₂ S₃ : ActiveSet (Fin 3)) (st₁ st₂ st₃ : FullyDynamicAPSPState (Fin 3)),
      S₁.card = 1 ∧ S₂.card = 2 ∧ S₃.card = 1 ∧
      (fullyDynamicAPSPImpl (Fin 3) 2).rep S₁ st₁ ∧
      (fullyDynamicAPSPImpl (Fin 3) 2).rep S₂ st₂ ∧
      (fullyDynamicAPSPImpl (Fin 3) 2).rep S₃ st₃ ∧
      (0, 1, 2) ∈ st₂.tbl.allOut ∧
      (0, 1, 2) ∉ st₃.tbl.allOut := by
  have hcan1 : (ActiveSet.empty (α := Fin 3)).CanInsert 0 [1, 0, 1] :=
    ⟨by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let S₁ : ActiveSet (Fin 3) := ActiveSet.empty.insert 0 [1, 0, 1] hcan1
  have hcan2 : S₁.CanInsert 1 [0, 1, 0, 0] := by
    refine ⟨by simp, by simp [S₁], fun j hj => ?_⟩
    have hj0 : j = 0 := by simpa [S₁] using hj
    subst hj0; simp [S₁]
  let S₂ : ActiveSet (Fin 3) := S₁.insert 1 [0, 1, 0, 0] hcan2
  have h0_mem : 0 ∈ S₂.ids := by simp [S₂, S₁]
  let S₃ : ActiveSet (Fin 3) := S₂.erase 0
  have hR0 := (coro_fully_dynamic_length (Fin 3) 2).1
  rcases hres1 : (FullyDynamicAPSPState.init (α := Fin 3)).stepImpl 2 (.insert 0 [1, 0, 1]) with
    ⟨st₁, a₁, c₁⟩
  have h1 := fullyDynamicAPSP_step_spec 2 hR0 hcan1 (o := .insert 0 [1, 0, 1]) hres1.symm
  rw [FullyDynamicAPSP.stepFn_insert_of_can 2 _ hcan1] at h1
  dsimp only at h1
  have hR1 : (fullyDynamicAPSPImpl (Fin 3) 2).rep S₁ st₁ := h1.2.1
  rcases hres2 : st₁.stepImpl 2 (.insert 1 [0, 1, 0, 0]) with ⟨st₂, a₂, c₂⟩
  have h2 := fullyDynamicAPSP_step_spec 2 hR1 hcan2 (o := .insert 1 [0, 1, 0, 0]) hres2.symm
  rw [FullyDynamicAPSP.stepFn_insert_of_can 2 _ hcan2] at h2
  dsimp only at h2
  have hR2 : (fullyDynamicAPSPImpl (Fin 3) 2).rep S₂ st₂ := h2.2.1
  rcases hres3 : st₂.stepImpl 2 (.delete 0) with ⟨st₃, a₃, c₃⟩
  have h3 := fullyDynamicAPSP_step_spec 2 hR2 h0_mem (o := .delete 0) hres3.symm
  rw [FullyDynamicAPSP.stepFn_delete] at h3
  dsimp only at h3
  have hR3 : (fullyDynamicAPSPImpl (Fin 3) 2).rep S₃ st₃ := h3.2.1
  have h012_in : (0, 1, 2) ∈ st₂.tbl.allOut := by
    rw [hR2.2.2.2.allOut_eq, ActiveSet.mem_allOverlapsBounded_iff]
    refine ⟨⟨0, h0_mem, 1, by simp [S₂], ?_⟩, le_rfl⟩
    have h0s : S₂.strOf 0 = [1, 0, 1] := by simp [S₂, S₁]
    have h1s : S₂.strOf 1 = [0, 1, 0, 0] := by simp [S₂]
    rw [h0s, h1s, lspo_bab_abaa]; rfl
  have h012_out : (0, 1, 2) ∉ st₃.tbl.allOut := by
    rw [hR3.2.2.2.allOut_eq, ActiveSet.mem_allOverlapsBounded_iff]
    rintro ⟨⟨a, ha, _, _, he⟩, _⟩
    have ha0 : a = 0 := (Prod.mk.inj he).1
    subst ha0
    exact (Finset.mem_erase.mp ha).1 rfl
  have hcard1 : S₁.card = 1 := by simp [S₁, ActiveSet.card_insert]
  have hcard2 : S₂.card = 2 := by rw [ActiveSet.card_insert, hcard1]
  have hcard3 : S₃.card = 1 := by
    have := ActiveSet.card_erase S₂ h0_mem; change S₃.card + 1 = S₂.card at this; omega
  exact ⟨S₁, S₂, S₃, st₁, st₂, st₃, hcard1, hcard2, hcard3, hR1, hR2, hR3, h012_in, h012_out⟩

end Witnesses

end Papers.arxiv_2407_17814
