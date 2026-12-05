module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.BuildingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Background Rebuilding (De-Amortization for Dynamic PPS Indexes)

This module formalizes the standard global background rebuilding technique (Overmars & van Leeuwen)
referenced in Section 3.2 and Appendices A & C (`main.tex:800, 940`) of Jinchao Huang and Sibo
Wang, *DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling* (`arXiv:2412.19415`), turning any
windowed dynamic PPS structure (valid while $N_0 / 4 \le |\mathcal{S}| \le 4 N_0$) into a
de-amortized dynamic PPS index with:

- Linear $O(n)$ space at every point in time;
- Linear $O(n)$ initialization time;
- $O(1)$ expected query time (preserving exact `ppsPMF` semantics);
- Strict $O(1)$ worst-case per-operation `changeWeight`, `insert`, and `delete` step count.

## Main definitions

* `Papers.arxiv_2412_19415.WindowedPPSCore`: interface for a dynamic PPS structure parameterized
  by a base size `baseN ≥ 64` valid while `baseN / 4 ≤ |S| ≤ 4 * baseN`.
* `Papers.arxiv_2412_19415.DeamortizedState`: active core + `DynamicWeightArray` element roster
  + optional incremental shadow rebuild state (`precompute` → `scan` → `drain`).
* `Papers.arxiv_2412_19415.deamortize`: transformer producing a `DynamicPPSIndex`.

## Main results

* `Papers.arxiv_2412_19415.DeamortizedState.valid_init`,
  `Papers.arxiv_2412_19415.DeamortizedState.query_spec`,
  `Papers.arxiv_2412_19415.DeamortizedState.valid_changeWeight`,
  `Papers.arxiv_2412_19415.DeamortizedState.valid_insert`,
  `Papers.arxiv_2412_19415.DeamortizedState.valid_delete`: full correctness, exact PPS
  distribution, linear space, $O(1)$ expected query time, and strict $O(1)$ per-operation update
  bounds.
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal

/-! ### Section 1: Windowed Core Interface -/

/-- A windowed dynamic PPS structure parameterized by a base size `baseN ≥ 64`.
`CoreValid` holds throughout incremental construction (for any `|S| ≤ 4 * baseN`), while `query`
achieves exact PPS sampling and $O(1)$ expected time whenever `baseN / 4 ≤ |S| ≤ 4 * baseN`. -/
structure WindowedPPSCore (α : Type*) [DecidableEq α] where
  /-- Concrete core state. -/
  State : Type*
  /-- Structural invariant (valid while `|S| ≤ 4 * baseN`). -/
  CoreValid : State → Prop
  /-- Base size parameter $N_0 \ge 64$. -/
  baseN : State → ℕ
  /-- Abstract ground set $\mathcal{S}$. -/
  elems : State → Finset α
  /-- Abstract weight function $w$. -/
  weight : State → α → ℝ
  /-- Scaling parameter $c \in (0, 1]$. -/
  paramC : State → ℝ
  /-- Actual space usage in words. -/
  space : State → ℕ
  /-- Constant bound on precomputation work per unit of `baseN` (e.g., shared lookup table). -/
  preConst : ℕ
  /-- Constant bound on space per unit of `baseN` and `|S|`. -/
  spaceConst : ℕ
  /-- Constant bound on expected query time. -/
  queryConst : ℕ
  /-- Constant bound on single-operation update step count. -/
  updConst : ℕ
  /-- Allocate an empty core configured for base size `N0` and scaling `c`. -/
  emptyFor : ℕ → ℝ → State
  /-- Answer a PPS query. -/
  query : State → CostedPMF (Finset α)
  /-- Update weight of an existing element `v ∈ elems`. -/
  changeWeight : State → α → ℝ → State × ℕ
  /-- Insert a fresh element `v ∉ elems`. -/
  insert : State → α → ℝ → State × ℕ
  /-- Delete an existing element `v ∈ elems`. -/
  delete : State → α → State × ℕ
  /-- `CoreValid` guarantees `64 ≤ baseN`, `0 < c ≤ 1`, `w ≥ 0`, and `|S| ≤ 4 * baseN`. -/
  valid_base : ∀ {s}, CoreValid s →
    64 ≤ baseN s ∧ 0 < paramC s ∧ paramC s ≤ 1 ∧
      (∀ v ∈ elems s, 0 ≤ weight s v) ∧ (elems s).card ≤ 4 * baseN s
  /-- Space of a valid core is bounded linearly by `spaceConst * (baseN s + |S| + 1)`. -/
  space_le : ∀ {s}, CoreValid s → space s ≤ spaceConst * (baseN s + (elems s).card + 1)
  /-- Correctness of `emptyFor`. -/
  valid_emptyFor : ∀ {N0 : ℕ} {c : ℝ}, 64 ≤ N0 → 0 < c → c ≤ 1 →
    let s := emptyFor N0 c
    CoreValid s ∧ baseN s = N0 ∧ elems s = ∅ ∧ paramC s = c
  /-- Correctness and $O(1)$ expected time of `query` inside the valid window. -/
  query_spec : ∀ {s} (hs : CoreValid s), baseN s / 4 ≤ (elems s).card →
    have hb := valid_base hs
    let Φ : PPSInstance α := ⟨elems s, weight s, paramC s, hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    (query s).output = ppsPMF Φ ∧ (query s).expectedTime ≤ queryConst
  /-- Correctness and $O(1)$ step bound of `changeWeight`. -/
  valid_changeWeight : ∀ {s v wNew}, CoreValid s → v ∈ elems s → 0 ≤ wNew →
    let r := changeWeight s v wNew
    CoreValid r.1 ∧ baseN r.1 = baseN s ∧ elems r.1 = elems s ∧
      weight r.1 = Function.update (weight s) v wNew ∧ paramC r.1 = paramC s ∧ r.2 ≤ updConst
  /-- Correctness and $O(1)$ step bound of `insert`. -/
  valid_insert : ∀ {s v wNew}, CoreValid s → v ∉ elems s → 0 ≤ wNew →
    (elems s).card + 1 ≤ 4 * baseN s →
    let r := insert s v wNew
    CoreValid r.1 ∧ baseN r.1 = baseN s ∧ elems r.1 = Insert.insert v (elems s) ∧
      weight r.1 = Function.update (weight s) v wNew ∧ paramC r.1 = paramC s ∧ r.2 ≤ updConst
  /-- Correctness and $O(1)$ step bound of `delete`. -/
  valid_delete : ∀ {s v}, CoreValid s → v ∈ elems s →
    let r := delete s v
    CoreValid r.1 ∧ baseN r.1 = baseN s ∧ elems r.1 = (elems s).erase v ∧
      weight r.1 = weight s ∧ paramC r.1 = paramC s ∧ r.2 ≤ updConst

namespace WindowedPPSCore

variable {α : Type*} [DecidableEq α] (C : WindowedPPSCore α)

/-- Synchronize key `v` in `s` to match `val : Option ℝ` (insert, update, or delete as needed). -/
def syncKey (s : C.State) (v : α) (val : Option ℝ) : C.State × ℕ :=
  match val with
  | some w =>
    if v ∈ C.elems s then C.changeWeight s v w else C.insert s v w
  | none =>
    if v ∈ C.elems s then C.delete s v else (s, 1)

/-- Correctness of `syncKey`: sets `v`'s membership and weight to match `val` in `≤ updConst + 1`
steps. -/
theorem valid_syncKey {s : C.State} (hs : C.CoreValid s) (v : α) (val : Option ℝ)
    (hw : ∀ w, val = some w → 0 ≤ w)
    (hcap : (val.isSome ∧ v ∉ C.elems s) → (C.elems s).card + 1 ≤ 4 * C.baseN s) :
    let r := C.syncKey s v val
    C.CoreValid r.1 ∧ C.baseN r.1 = C.baseN s ∧ C.paramC r.1 = C.paramC s ∧
      (∀ u, u ≠ v → (u ∈ C.elems r.1 ↔ u ∈ C.elems s) ∧
        (u ∈ C.elems s → C.weight r.1 u = C.weight s u)) ∧
      (∀ w, val = some w → v ∈ C.elems r.1 ∧ C.weight r.1 v = w) ∧
      (val = none → v ∉ C.elems r.1) ∧
      (C.elems r.1).card ≤ (C.elems s).card + 1 ∧
      r.2 ≤ C.updConst + 1 := by
  cases val with
  | none =>
    dsimp only [syncKey]
    by_cases hv : v ∈ C.elems s
    · rw [ite_eq_left hv]
      have hd := C.valid_delete hs hv
      refine ⟨hd.1, hd.2.1, hd.2.2.2.2.1, ?_, (fun _ h => by cases h), ?_, ?_, by omega⟩
      · intro u huv
        rw [hd.2.2.1, hd.2.2.2.1, Finset.mem_erase]
        exact ⟨⟨fun h => h.2, fun h => ⟨huv, h⟩⟩, fun _ => rfl⟩
      · intro _; rw [hd.2.2.1]; exact Finset.notMem_erase v _
      · rw [hd.2.2.1]; exact (Finset.card_erase_le).trans (Nat.le_succ _)
    · rw [ite_eq_right hv]
      exact ⟨hs, rfl, rfl, fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩,
        (fun _ h => by cases h), fun _ => hv, Nat.le_succ _, by omega⟩
  | some w =>
    have hw0 : 0 ≤ w := hw w rfl
    dsimp only [syncKey]
    by_cases hv : v ∈ C.elems s
    · rw [ite_eq_left hv]
      have hc := C.valid_changeWeight hs hv hw0
      refine ⟨hc.1, hc.2.1, hc.2.2.2.2.1, ?_, ?_, (fun h => by cases h), ?_, by omega⟩
      · intro u huv
        rw [hc.2.2.1, hc.2.2.2.1, Function.update_of_ne huv]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · intro w' hw'; injection hw' with hEq; subst hEq
        rw [hc.2.2.1, hc.2.2.2.1, Function.update_self]; exact ⟨hv, rfl⟩
      · rw [hc.2.2.1]; exact Nat.le_succ _
    · rw [ite_eq_right hv]
      have hi := C.valid_insert hs hv hw0 (hcap ⟨rfl, hv⟩)
      refine ⟨hi.1, hi.2.1, hi.2.2.2.2.1, ?_, ?_, (fun h => by cases h), ?_, by omega⟩
      · intro u huv
        rw [hi.2.2.1, hi.2.2.2.1, Finset.mem_insert, Function.update_of_ne huv]
        exact ⟨⟨fun h => h.resolve_left huv, Or.inr⟩, fun _ => rfl⟩
      · intro w' hw'; injection hw' with hEq; subst hEq
        rw [hi.2.2.1, hi.2.2.2.1, Function.update_self]
        exact ⟨Finset.mem_insert_self v _, rfl⟩
      · rw [hi.2.2.1, Finset.card_insert_of_notMem hv]

/-- Synchronize a key `v` in `DynamicWeightArray` to match `val : Option ℝ`. -/
def syncArray (d : DynamicWeightArray α) (v : α) (val : Option ℝ) : DynamicWeightArray α × ℕ :=
  match val with
  | some w => if v ∈ d.elems then d.changeWeight v w else d.insert v w
  | none => if v ∈ d.elems then d.delete v else (d, 1)

theorem valid_syncArray {d : DynamicWeightArray α} (hd : d.Valid) (v : α) (val : Option ℝ)
    (hw : ∀ w, val = some w → 0 ≤ w) :
    let r := syncArray d v val
    r.1.Valid ∧
      (∀ u, u ≠ v → (u ∈ r.1.elems ↔ u ∈ d.elems) ∧ (u ∈ d.elems → r.1.weights u = d.weights u)) ∧
      (∀ w, val = some w → v ∈ r.1.elems ∧ r.1.weights v = w) ∧
      (val = none → v ∉ r.1.elems) ∧ r.2 ≤ 8 := by
  cases val with
  | none =>
    dsimp only [syncArray]
    by_cases hv : v ∈ d.elems
    · rw [ite_eq_left hv]
      have hdel := d.valid_delete hd hv
      refine ⟨hdel.1, ?_, (fun _ h => by cases h), ?_, by omega⟩
      · intro u huv
        rw [hdel.2.1, hdel.2.2.1, Finset.mem_erase]
        exact ⟨⟨fun h => h.2, fun h => ⟨huv, h⟩⟩, fun _ => rfl⟩
      · intro _; rw [hdel.2.1]; exact Finset.notMem_erase v _
    · rw [ite_eq_right hv]
      exact ⟨hd, fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩,
        (fun _ h => by cases h), fun _ => hv, by omega⟩
  | some w =>
    have hw0 : 0 ≤ w := hw w rfl
    dsimp only [syncArray]
    by_cases hv : v ∈ d.elems
    · rw [ite_eq_left hv]
      have hcw := d.valid_changeWeight hd hv hw0
      refine ⟨hcw.1, ?_, ?_, (fun h => by cases h), by omega⟩
      · intro u huv
        rw [hcw.2.1, hcw.2.2.1, Function.update_of_ne huv]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · intro w' hw'; injection hw' with hEq; subst hEq
        rw [hcw.2.1, hcw.2.2.1, Function.update_self]; exact ⟨hv, rfl⟩
    · rw [ite_eq_right hv]
      have hins := d.valid_insert hd hv hw0
      refine ⟨hins.1, ?_, ?_, (fun h => by cases h), by omega⟩
      · intro u huv
        rw [hins.2.1, hins.2.2.1, Finset.mem_insert, Function.update_of_ne huv]
        exact ⟨⟨fun h => h.resolve_left huv, Or.inr⟩, fun _ => rfl⟩
      · intro w' hw'; injection hw' with hEq; subst hEq
        rw [hins.2.1, hins.2.2.1, Function.update_self]
        exact ⟨Finset.mem_insert_self v _, rfl⟩

/-- Insert a list of distinct elements into an initial `Core` and `DynamicWeightArray`. -/
def insertListAux (s : C.State) (d : DynamicWeightArray α) (w : α → ℝ) :
    List α → C.State × DynamicWeightArray α × ℕ
  | [] => (s, d, 0)
  | v :: vs =>
    let rC := C.insert s v (w v)
    let rD := d.insert v (w v)
    let rest := insertListAux rC.1 rD.1 w vs
    (rest.1, rest.2.1, rC.2 + rD.2 + rest.2.2)

theorem valid_insertListAux (w : α → ℝ) :
    ∀ (L : List α) (s : C.State) (d : DynamicWeightArray α),
      C.CoreValid s → d.Valid → d.elems = C.elems s →
      (∀ v ∈ d.elems, d.weights v = C.weight s v) →
      L.Nodup → (∀ v ∈ L, v ∉ C.elems s) → (∀ v ∈ L, 0 ≤ w v) →
      (C.elems s).card + L.length ≤ 4 * C.baseN s →
      let r := insertListAux C s d w L
      C.CoreValid r.1 ∧ r.2.1.Valid ∧ C.baseN r.1 = C.baseN s ∧ C.paramC r.1 = C.paramC s ∧
        C.elems r.1 = C.elems s ∪ L.toFinset ∧ r.2.1.elems = C.elems r.1 ∧
        (∀ v ∈ L, C.weight r.1 v = w v) ∧
        (∀ v ∈ C.elems s, C.weight r.1 v = C.weight s v) ∧
        (∀ v ∈ r.2.1.elems, r.2.1.weights v = C.weight r.1 v) ∧
        r.2.2 ≤ (C.updConst + 6) * L.length
  | [], s, d, hs, hd, heq, hweq, _, _, _, _ => by
    refine ⟨hs, hd, rfl, rfl, by simp [insertListAux], heq, (fun _ h => by cases h),
      fun _ _ => rfl, hweq, Nat.zero_le _⟩
  | v :: vs, s, d, hs, hd, heq, hweq, hnd, hdisj, hw, hcap => by
    rw [List.nodup_cons] at hnd
    have hvnot : v ∉ C.elems s := hdisj v (List.mem_cons_self ..)
    have hvnotD : v ∉ d.elems := heq ▸ hvnot
    have hwv : 0 ≤ w v := hw v (List.mem_cons_self ..)
    have hcap1 : (C.elems s).card + 1 ≤ 4 * C.baseN s := by
      simp only [List.length_cons] at hcap; omega
    have hiC := C.valid_insert hs hvnot hwv hcap1
    have hiD := d.valid_insert hd hvnotD hwv
    set rC := C.insert s v (w v)
    set rD := d.insert v (w v)
    have heq' : rD.1.elems = C.elems rC.1 := by rw [hiD.2.1, hiC.2.2.1, heq]
    have hweq' : ∀ u ∈ rD.1.elems, rD.1.weights u = C.weight rC.1 u := by
      intro u hu
      rw [hiD.2.2.1, hiC.2.2.2.1]
      by_cases huv : u = v
      · subst huv; simp
      · rw [Function.update_of_ne huv, Function.update_of_ne huv]
        rw [hiD.2.1, Finset.mem_insert] at hu
        exact hweq u (hu.resolve_left huv)
    have hdisj' : ∀ u ∈ vs, u ∉ C.elems rC.1 := by
      intro u hu
      rw [hiC.2.2.1, Finset.mem_insert]
      rintro (rfl | hmem)
      · exact hnd.1 hu
      · exact hdisj u (List.mem_cons_of_mem v hu) hmem
    have hcap' : (C.elems rC.1).card + vs.length ≤ 4 * C.baseN rC.1 := by
      rw [hiC.2.2.1, Finset.card_insert_of_notMem hvnot, hiC.2.1]
      simp only [List.length_cons] at hcap
      omega
    have ih := valid_insertListAux w vs rC.1 rD.1 hiC.1 hiD.1 heq' hweq' hnd.2 hdisj'
      (fun u hu => hw u (List.mem_cons_of_mem v hu)) hcap'
    dsimp only [insertListAux]
    refine ⟨ih.1, ih.2.1, ih.2.2.1.trans hiC.2.1, ih.2.2.2.1.trans hiC.2.2.2.2.1, ?_,
      ih.2.2.2.2.2.1, ?_, ?_, ih.2.2.2.2.2.2.2.2.1, ?_⟩
    · rw [ih.2.2.2.2.1, hiC.2.2.1, List.toFinset_cons]
      ext x; simp [or_comm]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · rw [ih.2.2.2.2.2.2.2.1 u (by rw [hiC.2.2.1]; exact Finset.mem_insert_self u _),
          hiC.2.2.2.1, Function.update_self]
      · exact ih.2.2.2.2.2.2.1 u hu'
    · intro u hu
      have hu' : u ∈ C.elems rC.1 := by rw [hiC.2.2.1]; exact Finset.mem_insert_of_mem hu
      have huv : u ≠ v := fun h => hvnot (h ▸ hu)
      rw [ih.2.2.2.2.2.2.2.1 u hu', hiC.2.2.2.1, Function.update_of_ne huv]
    · have hc1 : rC.2 ≤ C.updConst := hiC.2.2.2.2.2
      have hd1 : rD.2 = 6 := hiD.2.2.2.2
      have hrest := ih.2.2.2.2.2.2.2.2.2
      simp only [List.length_cons]
      nlinarith

end WindowedPPSCore

/-! ### Section 2: Global Background Rebuilding State and Transitions -/

/-- Phase of an active background rebuild. -/
inductive RebuildPhase
  /-- Precomputing the shared auxiliary table for the new base size `newBase`. -/
  | precompute (preRem : ℕ) (preOps : ℕ)
  /-- Scanning the active element array into `shadow` at 64 elements per external update. -/
  | scan (cursor : ℕ) (preOpsDone : ℕ) (scanOps : ℕ)
  /-- Draining the `dirty` key queue into `shadow` at 4 keys per external update. -/
  | drain (preOpsDone : ℕ) (scanOpsDone : ℕ) (drainOps : ℕ)

/-- State of an in-progress background rebuild. -/
structure ShadowBuild {α : Type*} [DecidableEq α] (C : WindowedPPSCore α) where
  /-- New core being constructed for `newBase`. -/
  shadow : C.State
  /-- Companion `DynamicWeightArray` for `shadow`. -/
  shadowArr : DynamicWeightArray α
  /-- Active set size at the moment rebuild started (`M_trig`). -/
  trigCard : ℕ
  /-- Current rebuild phase and progress counters. -/
  phase : RebuildPhase
  /-- Queue of keys modified since rebuild began. -/
  dirty : List α

/-- Full de-amortized dynamic PPS state wrapping a `WindowedPPSCore`. -/
structure DeamortizedState {α : Type*} [DecidableEq α] (C : WindowedPPSCore α) where
  /-- Currently serving core structure. -/
  active : C.State
  /-- Companion `DynamicWeightArray` tracking all live elements of `active`. -/
  activeArr : DynamicWeightArray α
  /-- Number of updates performed while idle in the current epoch. -/
  idleOps : ℕ
  /-- Optional in-progress background rebuild. -/
  rebuild : Option (ShadowBuild C)

namespace DeamortizedState

variable {α : Type*} [DecidableEq α] {C : WindowedPPSCore α}

/-- Total space usage (in words) of a `DeamortizedState`: active core + active array +
(when rebuilding) shadow core + shadow array + dirty queue. -/
def space (st : DeamortizedState C) : ℕ :=
  C.space st.active + st.activeArr.space +
    match st.rebuild with
    | none => 4
    | some sb => C.space sb.shadow + sb.shadowArr.space + sb.dirty.length + 8

/-- Current synchronization predicate: `u` agrees in membership and weight between `s₁` and `s₂`.
-/
def KeysAgree (s₁ s₂ : C.State) (u : α) : Prop :=
  (u ∈ C.elems s₁ ↔ u ∈ C.elems s₂) ∧ (u ∈ C.elems s₁ → C.weight s₁ u = C.weight s₂ u)

/-- Invariant for an active background rebuild `sb` relative to `(active, activeArr)`. -/
structure ShadowValid (active : C.State) (activeArr : DynamicWeightArray α)
    (sb : ShadowBuild C) : Prop where
  /-- `shadow` satisfies `CoreValid`. -/
  shadow_valid : C.CoreValid sb.shadow
  /-- `shadowArr` satisfies `DynamicWeightArray.Valid`. -/
  shadowArr_valid : sb.shadowArr.Valid
  /-- `shadowArr` matches `shadow` in elements and weights. -/
  shadowArr_elems : sb.shadowArr.elems = C.elems sb.shadow
  shadowArr_weights : ∀ v ∈ sb.shadowArr.elems, sb.shadowArr.weights v = C.weight sb.shadow v
  /-- `shadow` shares `active`'s scaling constant `c`. -/
  shadow_paramC : C.paramC sb.shadow = C.paramC active
  /-- `shadow` is configured with `baseN = max 64 trigCard`. -/
  shadow_baseN : C.baseN sb.shadow = max 64 sb.trigCard
  /-- Trigger-time bounds relative to `active`'s base size `M₀`. -/
  trig_hi : sb.trigCard * 8 ≤ C.baseN active * 12
  trig_lo : C.baseN active = 64 ∨ C.baseN active * 4 ≤ sb.trigCard * 8
  /-- Phase-specific progress, cardinality, and synchronization invariants. -/
  phase_inv : match sb.phase with
    | .precompute preRem preOps =>
      preRem + (64 * C.preConst + 1) * preOps ≤ C.preConst * C.baseN sb.shadow ∧
      sb.dirty.length ≤ 2 * preOps ∧
      (C.elems active).card ≤ sb.trigCard + preOps ∧
      sb.trigCard ≤ (C.elems active).card + preOps ∧
      C.elems sb.shadow = ∅
    | .scan cursor preOpsDone scanOps =>
      preOpsDone ≤ C.baseN sb.shadow / 64 + 1 ∧
      cursor = 64 * scanOps ∧
      cursor < activeArr.arr.length ∧
      sb.dirty.length ≤ 2 * (preOpsDone + scanOps) ∧
      (C.elems active).card ≤ sb.trigCard + preOpsDone + scanOps ∧
      sb.trigCard ≤ (C.elems active).card + preOpsDone + scanOps ∧
      (∀ u, KeysAgree active sb.shadow u ∨ u ∈ sb.dirty ∨
        ∃ i, cursor ≤ i ∧ activeArr.arr[i]? = some u) ∧
      (C.elems sb.shadow).card ≤ (C.elems active).card + sb.dirty.length
    | .drain preOpsDone scanOpsDone drainOps =>
      preOpsDone ≤ C.baseN sb.shadow / 64 + 1 ∧
      63 * scanOpsDone ≤ sb.trigCard + preOpsDone + 63 ∧
      sb.dirty.length + 2 * drainOps ≤ 2 * (preOpsDone + scanOpsDone) ∧
      (C.elems active).card ≤ sb.trigCard + preOpsDone + scanOpsDone + drainOps ∧
      sb.trigCard ≤ (C.elems active).card + preOpsDone + scanOpsDone + drainOps ∧
      (∀ u, KeysAgree active sb.shadow u ∨ u ∈ sb.dirty) ∧
      (C.elems sb.shadow).card ≤ (C.elems active).card + sb.dirty.length ∧
      0 < sb.dirty.length

/-- Global representation invariant of `DeamortizedState`. -/
structure Valid (st : DeamortizedState C) : Prop where
  /-- `active` satisfies `CoreValid`. -/
  active_valid : C.CoreValid st.active
  /-- `activeArr` satisfies `DynamicWeightArray.Valid`. -/
  activeArr_valid : st.activeArr.Valid
  /-- `activeArr` matches `active` in elements and weights. -/
  activeArr_elems : st.activeArr.elems = C.elems st.active
  activeArr_weights : ∀ v ∈ st.activeArr.elems, st.activeArr.weights v = C.weight st.active v
  /-- Epoch invariant depending on idle vs rebuilding mode. -/
  epoch_inv : match st.rebuild with
    | none =>
      st.idleOps ≤ C.baseN st.active / 8 ∧
      (C.elems st.active).card * 8 ≤ C.baseN st.active * 10 + st.idleOps * 8 ∧
      (C.baseN st.active = 64 ∨
        C.baseN st.active * 6 ≤ (C.elems st.active).card * 8 + st.idleOps * 8)
    | some sb => ShadowValid st.active st.activeArr sb

private theorem preOps_le_div {pConst base preRem preOps : ℕ}
    (h : preRem + (64 * pConst + 1) * preOps ≤ pConst * base) : preOps ≤ base / 64 := by
  by_cases hc0 : pConst = 0
  · rw [hc0, zero_mul, mul_zero, zero_add, one_mul] at h; omega
  · have h2 : pConst * (64 * preOps) ≤ pConst * base := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hc0)
    omega

private theorem rebuild_budget_le {N0 Mtrig Mnew p s d : ℕ}
    (hN0 : 64 ≤ N0) (hMnew : Mnew = max 64 Mtrig)
    (hhi : Mtrig * 8 ≤ N0 * 12) (hlo : N0 = 64 ∨ N0 * 4 ≤ Mtrig * 8)
    (hp : p ≤ Mnew / 64 + 1) (hs : 63 * s ≤ Mtrig + p + 63) (hd : d ≤ p + s) :
    6 * (p + s + d) ≤ Mnew ∧
    (Mtrig + (p + s + d)) * 4 ≤ Mnew * 5 ∧
    (Mnew = 64 ∨ Mnew * 3 ≤ (Mtrig - (p + s + d)) * 4) ∧
    (Mtrig + (p + s + d) + 1) ≤ 4 * N0 ∧
    (N0 = 64 ∨ N0 / 4 ≤ Mtrig - (p + s + d)) := by
  have hMnew64 : 64 ≤ Mnew := by omega
  have hMtrig_le : Mtrig ≤ Mnew := by omega
  have hMnew_hi : Mnew * 8 ≤ N0 * 12 := by omega
  have htot : 6 * (p + s + d) ≤ Mnew := by omega
  refine ⟨htot, by omega, ?_, by omega, ?_⟩
  · by_cases h64 : Mnew = 64
    · exact Or.inl h64
    · right; omega
  · rcases hlo with h64 | hge
    · exact Or.inl h64
    · right; omega

/-- Every valid `DeamortizedState` keeps `active` within its query window whenever
`64 < (C.elems st.active).card`, and keeps `baseN st.active ≤ 4 * max 64 |S|` always. -/
theorem valid_window_bounds {st : DeamortizedState C} (hst : st.Valid) :
    C.baseN st.active ≤ 4 * max 64 (C.elems st.active).card ∧
    (C.elems st.active).card + 1 ≤ 4 * C.baseN st.active ∧
    (64 < (C.elems st.active).card → C.baseN st.active / 4 ≤ (C.elems st.active).card) := by
  have hbase := (C.valid_base hst.active_valid).1
  cases hreb : st.rebuild with
  | none =>
    have hinv := hst.epoch_inv
    rw [hreb] at hinv
    rcases hinv with ⟨hidle, hhi, hlo⟩
    refine ⟨by omega, by omega, fun hgt => by omega⟩
  | some sb =>
    have hsb := hst.epoch_inv
    rw [hreb] at hsb
    have hMnew := hsb.shadow_baseN
    have hthi := hsb.trig_hi
    have htlo := hsb.trig_lo
    cases hph : sb.phase with
    | precompute preRem preOps =>
      have hp := hsb.phase_inv
      rw [hph] at hp
      have hpre_le : preOps ≤ C.baseN sb.shadow / 64 := preOps_le_div hp.1
      have hbud := rebuild_budget_le (p := preOps) (s := 0) (d := 0) hbase hMnew hthi htlo
        (by omega) (by omega) (by omega)
      refine ⟨by omega, by omega, fun hgt => by omega⟩
    | scan cursor preOpsDone scanOps =>
      have hp := hsb.phase_inv
      rw [hph] at hp
      have hlen : st.activeArr.arr.length = (C.elems st.active).card := by
        rw [hst.activeArr_valid.length_eq_card, hst.activeArr_elems]
      have hscan_le : 63 * scanOps ≤ sb.trigCard + preOpsDone := by omega
      have hbud := rebuild_budget_le (p := preOpsDone) (s := scanOps) (d := 0) hbase hMnew hthi
        htlo hp.1 (by omega) (by omega)
      refine ⟨by omega, by omega, fun hgt => by omega⟩
    | drain preOpsDone scanOpsDone drainOps =>
      have hp := hsb.phase_inv
      rw [hph] at hp
      have hbud := rebuild_budget_le (p := preOpsDone) (s := scanOpsDone) (d := drainOps) hbase
        hMnew hthi htlo hp.1 hp.2.1 (by omega)
      refine ⟨by omega, by omega, fun hgt => by omega⟩

/-- Space of every valid `DeamortizedState` is linear in `|S|` ($O(n)$). -/
theorem space_le_linear {st : DeamortizedState C} (hst : st.Valid) :
    st.space ≤ (45 * C.spaceConst + 107) * (C.elems st.active).card +
      (2818 * C.spaceConst + 6668) := by
  have hwin := valid_window_bounds hst
  have hbase := (C.valid_base hst.active_valid).1
  have hact_sp := C.space_le hst.active_valid
  have hact_arr : st.activeArr.space = 3 * (C.elems st.active).card + 2 := by
    rw [hst.activeArr_valid.space_eq_card, hst.activeArr_elems]
  have hM0 : C.baseN st.active ≤ 4 * (C.elems st.active).card + 256 := by omega
  have hact_sp' : C.space st.active ≤ C.spaceConst * (5 * (C.elems st.active).card + 257) := by
    have : C.baseN st.active + (C.elems st.active).card + 1 ≤
        5 * (C.elems st.active).card + 257 := by omega
    exact hact_sp.trans (Nat.mul_le_mul_left C.spaceConst this)
  unfold space
  cases hreb : st.rebuild with
  | none =>
    dsimp only
    calc C.space st.active + st.activeArr.space + 4
        ≤ C.spaceConst * (5 * (C.elems st.active).card + 257) +
            (3 * (C.elems st.active).card + 2) + 4 := by omega
      _ ≤ (45 * C.spaceConst + 107) * (C.elems st.active).card +
            (2818 * C.spaceConst + 6668) := by
          have hmul : C.spaceConst * (5 * (C.elems st.active).card + 257) =
              5 * C.spaceConst * (C.elems st.active).card + 257 * C.spaceConst := by ring
          have hbig : (45 * C.spaceConst + 107) * (C.elems st.active).card =
              45 * C.spaceConst * (C.elems st.active).card + 107 * (C.elems st.active).card := by
            ring
          have h5 : 5 * C.spaceConst * (C.elems st.active).card ≤
              45 * C.spaceConst * (C.elems st.active).card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          omega
  | some sb =>
    dsimp only
    have hsb := hst.epoch_inv
    rw [hreb] at hsb
    have hsh_sp := C.space_le hsb.shadow_valid
    have hsh_arr : sb.shadowArr.space = 3 * (C.elems sb.shadow).card + 2 := by
      rw [hsb.shadowArr_valid.space_eq_card, hsb.shadowArr_elems]
    have hsh_base : C.baseN sb.shadow ≤ 2 * C.baseN st.active := by
      have := hsb.shadow_baseN; have := hsb.trig_hi; omega
    have hsh_card : (C.elems sb.shadow).card ≤ 4 * C.baseN sb.shadow :=
      (C.valid_base hsb.shadow_valid).2.2.2.2
    have hdirty_le : sb.dirty.length ≤ C.baseN sb.shadow := by
      cases hph : sb.phase with
      | precompute preRem preOps =>
        have hp := hsb.phase_inv; rw [hph] at hp
        have hpre : preOps ≤ C.baseN sb.shadow / 64 := preOps_le_div hp.1
        have := (C.valid_base hsb.shadow_valid).1
        omega
      | scan cursor preOpsDone scanOps =>
        have hp := hsb.phase_inv; rw [hph] at hp
        have hlen : st.activeArr.arr.length = (C.elems st.active).card := by
          rw [hst.activeArr_valid.length_eq_card, hst.activeArr_elems]
        have := hsb.shadow_baseN
        have := (C.valid_base hsb.shadow_valid).1
        omega
      | drain preOpsDone scanOpsDone drainOps =>
        have hp := hsb.phase_inv; rw [hph] at hp
        have := hsb.shadow_baseN
        have := (C.valid_base hsb.shadow_valid).1
        omega
    have hsh_sp' : C.space sb.shadow ≤ C.spaceConst * (40 * (C.elems st.active).card + 2561) := by
      have : C.baseN sb.shadow + (C.elems sb.shadow).card + 1 ≤
          40 * (C.elems st.active).card + 2561 := by omega
      exact hsh_sp.trans (Nat.mul_le_mul_left C.spaceConst this)
    have hsh_arr' : sb.shadowArr.space ≤ 96 * (C.elems st.active).card + 6146 := by omega
    have hdirty' : sb.dirty.length ≤ 8 * (C.elems st.active).card + 512 := by omega
    have hmul1 : C.spaceConst * (5 * (C.elems st.active).card + 257) =
        5 * C.spaceConst * (C.elems st.active).card + 257 * C.spaceConst := by ring
    have hmul2 : C.spaceConst * (40 * (C.elems st.active).card + 2561) =
        40 * C.spaceConst * (C.elems st.active).card + 2561 * C.spaceConst := by ring
    have hbig : (45 * C.spaceConst + 107) * (C.elems st.active).card =
        45 * C.spaceConst * (C.elems st.active).card + 107 * (C.elems st.active).card := by ring
    have hadd : 5 * C.spaceConst * (C.elems st.active).card +
        40 * C.spaceConst * (C.elems st.active).card =
        45 * C.spaceConst * (C.elems st.active).card := by ring
    omega

/-- Initialize a `DeamortizedState` from `(S, w, c)` in linear time. -/
noncomputable def init (S : Finset α) (w : α → ℝ) (c : ℝ) : DeamortizedState C × ℕ :=
  let N0 := max 64 S.card
  let s0 := C.emptyFor N0 c
  let r := C.insertListAux s0 DynamicWeightArray.empty w S.toList
  ({ active := r.1
     activeArr := r.2.1
     idleOps := 0
     rebuild := none }, C.preConst * N0 + r.2.2 + 2)

/-- Correctness and linear initialization time of `DeamortizedState.init`. -/
theorem valid_init (S : Finset α) (w : α → ℝ) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hw : ∀ v ∈ S, 0 ≤ w v) :
    let r := init (C := C) S w c
    r.1.Valid ∧ C.elems r.1.active = S ∧
      (∀ v ∈ S, C.weight r.1.active v = w v) ∧ C.paramC r.1.active = c ∧
      r.2 ≤ (C.preConst + C.updConst + 6) * S.card + (64 * C.preConst + 2) := by
  dsimp only [init]
  set N0 := max 64 S.card
  have hN0 : 64 ≤ N0 := le_max_left _ _
  have hemp := C.valid_emptyFor hN0 hc0 hc1
  have hcap : (C.elems (C.emptyFor N0 c)).card + S.toList.length ≤
      4 * C.baseN (C.emptyFor N0 c) := by
    rw [hemp.2.2.1, hemp.2.1, Finset.card_empty, Finset.length_toList]
    omega
  have hins := C.valid_insertListAux w S.toList (C.emptyFor N0 c) DynamicWeightArray.empty
    hemp.1 DynamicWeightArray.valid_empty
    (by rw [hemp.2.2.1, DynamicWeightArray.elems_empty])
    (fun v hv => by
      rw [DynamicWeightArray.elems_empty] at hv; exact absurd hv (Finset.notMem_empty v))
    (Finset.nodup_toList S) (fun v _ => by rw [hemp.2.2.1]; exact Finset.notMem_empty v)
    (fun v hv => hw v (Finset.mem_toList.mp hv)) hcap
  have helems : C.elems
      (C.insertListAux (C.emptyFor N0 c) DynamicWeightArray.empty w S.toList).1 = S := by
    rw [hins.2.2.2.2.1, hemp.2.2.1, Finset.empty_union, Finset.toList_toFinset]
  refine ⟨?_, helems, fun v hv => hins.2.2.2.2.2.2.1 v (Finset.mem_toList.mpr hv),
    hins.2.2.2.1.trans hemp.2.2.2, ?_⟩
  · refine ⟨hins.1, hins.2.1, hins.2.2.2.2.2.1, hins.2.2.2.2.2.2.2.2.1, ?_⟩
    dsimp only
    rw [helems, hins.2.2.1, hemp.2.1]
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    by_cases h64 : max 64 S.card = 64
    · exact Or.inl h64
    · right; omega
  · have hlen := hins.2.2.2.2.2.2.2.2.2
    rw [Finset.length_toList] at hlen
    have hN0_le : N0 ≤ S.card + 64 := by omega
    nlinarith

/-- Answer a PPS query: scans `activeArr` directly when `|S| ≤ 64` (taking $\le 129$ steps), and
delegates to `C.query st.active` when `|S| > 64` (where `active` is guaranteed inside its valid
window `[baseN / 4, 4 * baseN]`). -/
noncomputable def query (st : DeamortizedState C) : CostedPMF (Finset α) := by
  classical
  exact if st.activeArr.arr.length ≤ 64 then
    let W := st.activeArr.totalWeight
    let c := C.paramC st.active
    thinListCosted
      (fun v => min 1 (max 0 (c * st.activeArr.weights v / W)))
      (fun _ => le_min zero_le_one (le_max_left 0 _))
      (fun _ => min_le_left 1 _)
      st.activeArr.arr
  else
    C.query st.active

/-- Exact PPS distribution and $O(1)$ expected time of `DeamortizedState.query`. -/
theorem query_spec {st : DeamortizedState C} (hst : st.Valid) :
    have hb := C.valid_base hst.active_valid
    let Φ : PPSInstance α := ⟨C.elems st.active, C.weight st.active, C.paramC st.active,
      hb.2.1, hb.2.2.1, hb.2.2.2.1⟩
    st.query.output = ppsPMF Φ ∧ st.query.expectedTime ≤ max C.queryConst 129 := by
  intro hb Φ
  have hlen : st.activeArr.arr.length = (C.elems st.active).card := by
    rw [hst.activeArr_valid.length_eq_card, hst.activeArr_elems]
  unfold query
  by_cases hsmall : st.activeArr.arr.length ≤ 64
  · rw [ite_eq_left hsmall]
    constructor
    · rw [output_thinListCosted _ _ _ hst.activeArr_valid.nodup, ppsPMF_eq_ssPMF]
      have hfin : st.activeArr.arr.toFinset = C.elems st.active := by
        rw [← hst.activeArr_elems]
        ext x; simp [DynamicWeightArray.mem_elems_iff_mem_arr, List.mem_toFinset]
      have hfinΦ : st.activeArr.arr.toFinset = Φ.elems := hfin
      have hW : st.activeArr.totalWeight = Φ.totalWeight := by
        rw [hst.activeArr_valid.totalWeight_eq, Φ.totalWeight_eq]
        dsimp only [Φ]
        rw [← hfin]
        exact Finset.sum_congr rfl fun v hv =>
          hst.activeArr_weights v
            (DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv))
      have hcongr : ∀ v ∈ st.activeArr.arr.toFinset,
          min 1 (max 0 (C.paramC st.active * st.activeArr.weights v / st.activeArr.totalWeight)) =
            Φ.inclProb v := by
        intro v hv
        have hvE : v ∈ st.activeArr.elems :=
          DynamicWeightArray.mem_elems_iff_mem_arr.mpr (List.mem_toFinset.mp hv)
        have hvS : v ∈ Φ.elems := hfinΦ ▸ hv
        rw [hst.activeArr_weights v hvE, hW, ← Φ.inclProb_eq]
        rw [max_eq_right (Φ.inclProb_nonneg hvS), min_eq_right (Φ.inclProb_le_one hvS)]
      rw [ssPMF_congr (hq0 := fun v hv => Φ.inclProb_nonneg (hfinΦ ▸ hv))
          (hq1 := fun v hv => Φ.inclProb_le_one (hfinΦ ▸ hv)) hcongr]
      ext X
      by_cases hX : X ⊆ Φ.elems
      · have hX' : X ⊆ st.activeArr.arr.toFinset := hfinΦ.symm ▸ hX
        rw [ssPMF_apply_of_subset _ _ hX', ssPMF_apply_of_subset _ _ hX, hfinΦ]
      · have hX' : ¬ X ⊆ st.activeArr.arr.toFinset := hfinΦ.symm ▸ hX
        rw [ssPMF_apply_of_not_subset _ _ hX', ssPMF_apply_of_not_subset _ _ hX]
    · rw [expectedTime_thinListCosted]
      have hle : 1 + 2 * (st.activeArr.arr.length : ℝ≥0∞) ≤ 129 := by
        have hnat : 1 + 2 * st.activeArr.arr.length ≤ 129 := by omega
        exact_mod_cast hnat
      have hmax : (129 : ℝ≥0∞) ≤ ((max C.queryConst 129 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast le_max_right C.queryConst 129
      exact hle.trans hmax
  · rw [ite_eq_right hsmall]
    have hgt : 64 < (C.elems st.active).card := by omega
    have hq := C.query_spec hst.active_valid ((valid_window_bounds hst).2.2 hgt)
    have hmax : (C.queryConst : ℝ≥0∞) ≤ ((max C.queryConst 129 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast le_max_left C.queryConst 129
    exact ⟨hq.1, hq.2.trans hmax⟩

/-! ### Section 3: Incremental Background Rebuild Step Helpers -/

/-- Perform `k` scan steps from `cursor`, syncing `activeArr.arr[cursor .. cursor + k - 1]` into
`(shadow, shadowArr)`. -/
def scanSteps (active : C.State) (activeArr : DynamicWeightArray α) :
    ℕ → ℕ → C.State → DynamicWeightArray α → C.State × DynamicWeightArray α × ℕ
  | 0, _, sh, shArr => (sh, shArr, 0)
  | k + 1, cursor, sh, shArr =>
    match activeArr.arr[cursor]? with
    | none => (sh, shArr, 1)
    | some u =>
      let val : Option ℝ := some (C.weight active u)
      let rC := C.syncKey sh u val
      let rD := WindowedPPSCore.syncArray shArr u val
      let rest := scanSteps active activeArr k (cursor + 1) rC.1 rD.1
      (rest.1, rest.2.1, rC.2 + rD.2 + rest.2.2)

private theorem valid_scanSteps (active : C.State) (activeArr : DynamicWeightArray α)
    (hact : C.CoreValid active) (harr : activeArr.Valid) (heq : activeArr.elems = C.elems active) :
    ∀ (k cursor : ℕ) (sh : C.State) (shArr : DynamicWeightArray α) (dirty : List α),
      C.CoreValid sh → shArr.Valid → shArr.elems = C.elems sh →
      (∀ v ∈ shArr.elems, shArr.weights v = C.weight sh v) →
      (C.elems sh).card + k ≤ 4 * C.baseN sh →
      (∀ u, KeysAgree active sh u ∨ u ∈ dirty ∨ ∃ i, cursor ≤ i ∧ activeArr.arr[i]? = some u) →
      (C.elems sh).card ≤ (C.elems active).card + dirty.length →
      let r := scanSteps active activeArr k cursor sh shArr
      C.CoreValid r.1 ∧ r.2.1.Valid ∧ C.baseN r.1 = C.baseN sh ∧ C.paramC r.1 = C.paramC sh ∧
        r.2.1.elems = C.elems r.1 ∧ (∀ v ∈ r.2.1.elems, r.2.1.weights v = C.weight r.1 v) ∧
        (∀ u, KeysAgree active r.1 u ∨ u ∈ dirty ∨
          ∃ i, cursor + k ≤ i ∧ activeArr.arr[i]? = some u) ∧
        (C.elems r.1).card ≤ (C.elems active).card + dirty.length ∧
        r.2.2 ≤ (C.updConst + 9) * k
  | 0, cursor, sh, shArr, dirty, hsh, hshArr, hshEq, hshW, _, hagree, hcard => by
    exact ⟨hsh, hshArr, rfl, rfl, hshEq, hshW, hagree, hcard, Nat.zero_le _⟩
  | k + 1, cursor, sh, shArr, dirty, hsh, hshArr, hshEq, hshW, hcap, hagree, hcard => by
    dsimp only [scanSteps]
    cases hget : activeArr.arr[cursor]? with
    | none =>
      have hge : activeArr.arr.length ≤ cursor := List.getElem?_eq_none_iff.mp hget
      refine ⟨hsh, hshArr, rfl, rfl, hshEq, hshW, ?_, hcard, by dsimp only; nlinarith⟩
      intro u
      rcases hagree u with ha | hd | ⟨i, hi, hgi⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl hd)
      · have hilt : i < activeArr.arr.length := by
          by_contra hnot
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hgi
          cases hgi
        omega
    | some u =>
      have huMem : u ∈ C.elems active := by
        rw [← heq, DynamicWeightArray.mem_elems_iff_mem_arr]
        exact List.mem_of_getElem? hget
      have hwu : 0 ≤ C.weight active u := (C.valid_base hact).2.2.2.1 u huMem
      have hsyncC := C.valid_syncKey hsh u (some (C.weight active u))
        (fun w hw => by injection hw with h; exact h ▸ hwu) (fun _ => by omega)
      have hsyncD := WindowedPPSCore.valid_syncArray hshArr u (some (C.weight active u))
        (fun w hw => by injection hw with h; exact h ▸ hwu)
      set rC := C.syncKey sh u (some (C.weight active u))
      set rD := WindowedPPSCore.syncArray shArr u (some (C.weight active u))
      have hC_u := hsyncC.2.2.2.2.1 (C.weight active u) rfl
      have hD_u := hsyncD.2.2.1 (C.weight active u) rfl
      have hshEq' : rD.1.elems = C.elems rC.1 := by
        ext x
        by_cases hxu : x = u
        · subst hxu; simp [hC_u.1, hD_u.1]
        · rw [(hsyncD.2.1 x hxu).1, (hsyncC.2.2.2.1 x hxu).1, hshEq]
      have hshW' : ∀ x ∈ rD.1.elems, rD.1.weights x = C.weight rC.1 x := by
        intro x hx
        by_cases hxu : x = u
        · subst hxu; rw [hD_u.2, hC_u.2]
        · have hxold : x ∈ shArr.elems := (hsyncD.2.1 x hxu).1.mp hx
          rw [(hsyncD.2.1 x hxu).2 hxold, (hsyncC.2.2.2.1 x hxu).2 (hshEq ▸ hxold), hshW x hxold]
      have hagree' : ∀ x, KeysAgree active rC.1 x ∨ x ∈ dirty ∨
          ∃ i, cursor + 1 ≤ i ∧ activeArr.arr[i]? = some x := by
        intro x
        by_cases hxu : x = u
        · subst hxu
          left
          exact ⟨⟨fun _ => hC_u.1, fun _ => huMem⟩, fun _ => hC_u.2.symm⟩
        · rcases hagree x with ⟨hiff, hwe⟩ | hd | ⟨i, hi, hgi⟩
          · left
            refine ⟨hiff.trans (hsyncC.2.2.2.1 x hxu).1.symm, fun hxA => ?_⟩
            rw [(hsyncC.2.2.2.1 x hxu).2 (hiff.mp hxA), hwe hxA]
          · exact Or.inr (Or.inl hd)
          · by_cases hic : i = cursor
            · subst hic; rw [hget] at hgi; injection hgi with hEq; exact absurd hEq.symm hxu
            · exact Or.inr (Or.inr ⟨i, by omega, hgi⟩)
      have hcard' : (C.elems rC.1).card ≤ (C.elems active).card + dirty.length := by
        have hsub : C.elems rC.1 ⊆ C.elems active ∪ dirty.toFinset := by
          intro x hx
          by_cases hxA : x ∈ C.elems active
          · exact Finset.mem_union_left _ hxA
          · rcases hagree' x with ⟨hiff, _⟩ | hd | ⟨i, _, hgi⟩
            · exact absurd (hiff.mpr hx) hxA
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hd)
            · have : x ∈ C.elems active := by
                rw [← heq, DynamicWeightArray.mem_elems_iff_mem_arr]
                exact List.mem_of_getElem? hgi
              exact absurd this hxA
        calc (C.elems rC.1).card ≤ (C.elems active ∪ dirty.toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ (C.elems active).card + dirty.toFinset.card := Finset.card_union_le _ _
          _ ≤ (C.elems active).card + dirty.length :=
              Nat.add_le_add_left (List.toFinset_card_le dirty) _
      have hcap' : (C.elems rC.1).card + k ≤ 4 * C.baseN rC.1 := by
        rw [hsyncC.2.1]; have := hsyncC.2.2.2.2.2.2.1; omega
      have ih := valid_scanSteps active activeArr hact harr heq k (cursor + 1) rC.1 rD.1 dirty
        hsyncC.1 hsyncD.1 hshEq' hshW' hcap' hagree' hcard'
      refine ⟨ih.1, ih.2.1, ih.2.2.1.trans hsyncC.2.1, ih.2.2.2.1.trans hsyncC.2.2.1,
        ih.2.2.2.2.1, ih.2.2.2.2.2.1, ?_, ih.2.2.2.2.2.2.2.1, ?_⟩
      · intro x
        rcases ih.2.2.2.2.2.2.1 x with ha | hd | ⟨i, hi, hgi⟩
        · exact Or.inl ha
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr ⟨i, by omega, hgi⟩)
      · have h1 := hsyncC.2.2.2.2.2.2.2
        have h2 := hsyncD.2.2.2.2
        have h3 := ih.2.2.2.2.2.2.2.2
        nlinarith

/-- Pop up to `k` keys from `dirty`, syncing each key to its current status in `active`. -/
def drainSteps (active : C.State) :
    ℕ → C.State → DynamicWeightArray α → List α → C.State × DynamicWeightArray α × List α × ℕ
  | 0, sh, shArr, dirty => (sh, shArr, dirty, 0)
  | _, sh, shArr, [] => (sh, shArr, [], 1)
  | k + 1, sh, shArr, u :: rest =>
    let val : Option ℝ := if u ∈ C.elems active then some (C.weight active u) else none
    let rC := C.syncKey sh u val
    let rD := WindowedPPSCore.syncArray shArr u val
    let tail := drainSteps active k rC.1 rD.1 rest
    (tail.1, tail.2.1, tail.2.2.1, rC.2 + rD.2 + tail.2.2.2)

private theorem valid_drainSteps (active : C.State) (hact : C.CoreValid active) :
    ∀ (k : ℕ) (sh : C.State) (shArr : DynamicWeightArray α) (dirty : List α),
      C.CoreValid sh → shArr.Valid → shArr.elems = C.elems sh →
      (∀ v ∈ shArr.elems, shArr.weights v = C.weight sh v) →
      (C.elems sh).card + k ≤ 4 * C.baseN sh →
      (∀ u, KeysAgree active sh u ∨ u ∈ dirty) →
      (C.elems sh).card ≤ (C.elems active).card + dirty.length →
      let r := drainSteps active k sh shArr dirty
      C.CoreValid r.1 ∧ r.2.1.Valid ∧ C.baseN r.1 = C.baseN sh ∧ C.paramC r.1 = C.paramC sh ∧
        r.2.1.elems = C.elems r.1 ∧ (∀ v ∈ r.2.1.elems, r.2.1.weights v = C.weight r.1 v) ∧
        (∀ u, KeysAgree active r.1 u ∨ u ∈ r.2.2.1) ∧
        (C.elems r.1).card ≤ (C.elems active).card + r.2.2.1.length ∧
        r.2.2.1.length = dirty.length - k ∧
        r.2.2.2 ≤ (C.updConst + 9) * k + 1
  | 0, sh, shArr, dirty, hsh, hshArr, hshEq, hshW, _, hagree, hcard => by
    exact ⟨hsh, hshArr, rfl, rfl, hshEq, hshW, hagree, hcard, Nat.sub_zero _, Nat.zero_le _⟩
  | k + 1, sh, shArr, [], hsh, hshArr, hshEq, hshW, _, hagree, hcard => by
    exact ⟨hsh, hshArr, rfl, rfl, hshEq, hshW, hagree, hcard, by simp [drainSteps],
      Nat.le_add_left 1 _⟩
  | k + 1, sh, shArr, u :: rest, hsh, hshArr, hshEq, hshW, hcap, hagree, hcard => by
    dsimp only [drainSteps]
    set val : Option ℝ := if u ∈ C.elems active then some (C.weight active u) else none
    have hwval : ∀ w, val = some w → 0 ≤ w := by
      intro w hw
      by_cases hu : u ∈ C.elems active
      · simp only [val, ite_eq_left hu] at hw
        injection hw with hEq
        exact hEq ▸ (C.valid_base hact).2.2.2.1 u hu
      · simp only [val, ite_eq_right hu] at hw; cases hw
    have hsyncC := C.valid_syncKey hsh u val hwval (fun _ => by omega)
    have hsyncD := WindowedPPSCore.valid_syncArray hshArr u val hwval
    set rC := C.syncKey sh u val
    set rD := WindowedPPSCore.syncArray shArr u val
    have hagree_u : KeysAgree active rC.1 u := by
      by_cases hu : u ∈ C.elems active
      · have hval : val = some (C.weight active u) := ite_eq_left hu
        have hmatch := hsyncC.2.2.2.2.1 (C.weight active u) hval
        exact ⟨⟨fun _ => hmatch.1, fun _ => hu⟩, fun _ => hmatch.2.symm⟩
      · have hval : val = none := ite_eq_right hu
        have hmatch := hsyncC.2.2.2.2.2.1 hval
        exact ⟨⟨fun h => absurd h hu, fun h => absurd h hmatch⟩, fun h => absurd h hu⟩
    have hshEq' : rD.1.elems = C.elems rC.1 := by
      ext x
      by_cases hxu : x = u
      · subst hxu
        cases hval : val with
        | none =>
          simp [hsyncC.2.2.2.2.2.1 hval, hsyncD.2.2.2.1 hval]
        | some w =>
          simp [(hsyncC.2.2.2.2.1 w hval).1, (hsyncD.2.2.1 w hval).1]
      · rw [(hsyncD.2.1 x hxu).1, (hsyncC.2.2.2.1 x hxu).1, hshEq]
    have hshW' : ∀ x ∈ rD.1.elems, rD.1.weights x = C.weight rC.1 x := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu
        cases hval : val with
        | none =>
          exact absurd hx (hsyncD.2.2.2.1 hval)
        | some w =>
          rw [(hsyncD.2.2.1 w hval).2, (hsyncC.2.2.2.2.1 w hval).2]
      · have hxold : x ∈ shArr.elems := (hsyncD.2.1 x hxu).1.mp hx
        rw [(hsyncD.2.1 x hxu).2 hxold, (hsyncC.2.2.2.1 x hxu).2 (hshEq ▸ hxold), hshW x hxold]
    have hagree' : ∀ x, KeysAgree active rC.1 x ∨ x ∈ rest := by
      intro x
      by_cases hxu : x = u
      · subst hxu; exact Or.inl hagree_u
      · rcases hagree x with ⟨hiff, hwe⟩ | hd
        · left
          refine ⟨hiff.trans (hsyncC.2.2.2.1 x hxu).1.symm, fun hxA => ?_⟩
          rw [(hsyncC.2.2.2.1 x hxu).2 (hiff.mp hxA), hwe hxA]
        · rcases List.mem_cons.mp hd with rfl | hrest
          · exact absurd rfl hxu
          · exact Or.inr hrest
    have hcard' : (C.elems rC.1).card ≤ (C.elems active).card + rest.length := by
      have hsub : C.elems rC.1 ⊆ C.elems active ∪ rest.toFinset := by
        intro x hx
        by_cases hxA : x ∈ C.elems active
        · exact Finset.mem_union_left _ hxA
        · rcases hagree' x with ⟨hiff, _⟩ | hd
          · exact absurd (hiff.mpr hx) hxA
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hd)
      calc (C.elems rC.1).card ≤ (C.elems active ∪ rest.toFinset).card := Finset.card_le_card hsub
        _ ≤ (C.elems active).card + rest.toFinset.card := Finset.card_union_le _ _
        _ ≤ (C.elems active).card + rest.length :=
            Nat.add_le_add_left (List.toFinset_card_le rest) _
    have hcap' : (C.elems rC.1).card + k ≤ 4 * C.baseN rC.1 := by
      rw [hsyncC.2.1]; have := hsyncC.2.2.2.2.2.2.1; omega
    have ih := valid_drainSteps active hact k rC.1 rD.1 rest hsyncC.1 hsyncD.1 hshEq' hshW'
      hcap' hagree' hcard'
    refine ⟨ih.1, ih.2.1, ih.2.2.1.trans hsyncC.2.1, ih.2.2.2.1.trans hsyncC.2.2.1,
      ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · rw [ih.2.2.2.2.2.2.2.2.1, List.length_cons]; omega
    · have h1 := hsyncC.2.2.2.2.2.2.2
      have h2 := hsyncD.2.2.2.2
      have h3 := ih.2.2.2.2.2.2.2.2.2
      nlinarith

/-- Advance the background rebuild state by one external update step (after `active` and `activeArr`
have already been updated and `newDirty` keys have been recorded). Returns the next
`DeamortizedState` and the exact background work step count. -/
def advanceRebuild (active : C.State) (activeArr : DynamicWeightArray α)
    (idleOps : ℕ) (reb : Option (ShadowBuild C)) (newDirty : List α) :
    DeamortizedState C × ℕ :=
  match reb with
  | none =>
    if idleOps + 1 ≤ C.baseN active / 8 then
      ({ active := active, activeArr := activeArr, idleOps := idleOps + 1, rebuild := none }, 1)
    else
      let trig := activeArr.arr.length
      let newBase := max 64 trig
      let sh := C.emptyFor newBase (C.paramC active)
      let preRem := C.preConst * newBase
      ({ active := active
         activeArr := activeArr
         idleOps := 0
         rebuild := some
           { shadow := sh
             shadowArr := DynamicWeightArray.empty
             trigCard := trig
             phase := .precompute preRem 0
             dirty := [] } }, 4)
  | some sb =>
    let dirty' := newDirty ++ sb.dirty
    match sb.phase with
    | .precompute preRem preOps =>
      let budget := 64 * C.preConst + 1
      if preRem ≤ budget then
        if activeArr.arr.length = 0 then
          ({ active := sb.shadow, activeArr := sb.shadowArr, idleOps := 0, rebuild := none },
            budget + 2)
        else
          ({ active := active
             activeArr := activeArr
             idleOps := 0
             rebuild := some { sb with
               phase := .scan 0 (preOps + 1) 0
               dirty := dirty' } }, budget + 2)
      else
        ({ active := active
           activeArr := activeArr
           idleOps := 0
           rebuild := some { sb with
             phase := .precompute (preRem - budget) (preOps + 1)
             dirty := dirty' } }, budget + 2)
    | .scan cursor preOpsDone scanOps =>
      let res := scanSteps active activeArr 64 cursor sb.shadow sb.shadowArr
      if cursor + 64 < activeArr.arr.length then
        ({ active := active
           activeArr := activeArr
           idleOps := 0
           rebuild := some { sb with
             shadow := res.1
             shadowArr := res.2.1
             phase := .scan (cursor + 64) preOpsDone (scanOps + 1)
             dirty := dirty' } }, res.2.2 + 2)
      else if dirty'.isEmpty then
        ({ active := res.1, activeArr := res.2.1, idleOps := 0, rebuild := none }, res.2.2 + 2)
      else
        ({ active := active
           activeArr := activeArr
           idleOps := 0
           rebuild := some { sb with
             shadow := res.1
             shadowArr := res.2.1
             phase := .drain preOpsDone (scanOps + 1) 0
             dirty := dirty' } }, res.2.2 + 2)
    | .drain preOpsDone scanOpsDone drainOps =>
      let res := drainSteps active 4 sb.shadow sb.shadowArr dirty'
      if res.2.2.1.isEmpty then
        ({ active := res.1, activeArr := res.2.1, idleOps := 0, rebuild := none }, res.2.2.2 + 2)
      else
        ({ active := active
           activeArr := activeArr
           idleOps := 0
           rebuild := some { sb with
             shadow := res.1
             shadowArr := res.2.1
             phase := .drain preOpsDone scanOpsDone (drainOps + 1)
             dirty := res.2.2.1 } }, res.2.2.2 + 2)

/-- Constant upper bound on the step count of a single `advanceRebuild` call. -/
def rebuildStepBound (C : WindowedPPSCore α) : ℕ :=
  64 * (C.updConst + C.preConst + 10) + 10

private theorem keysAgree_eq_all {s₁ s₂ : C.State} (h : ∀ u, KeysAgree s₁ s₂ u) :
    C.elems s₁ = C.elems s₂ ∧ ∀ v ∈ C.elems s₁, C.weight s₁ v = C.weight s₂ v :=
  ⟨by ext u; exact (h u).1, fun v hv => (h v).2 hv⟩

private theorem card_le_of_mem_or_dirty {act sh : C.State} {dirty : List α}
    (h : ∀ x ∈ C.elems sh, x ∈ C.elems act ∨ x ∈ dirty) :
    (C.elems sh).card ≤ (C.elems act).card + dirty.length := by
  have hsub : C.elems sh ⊆ C.elems act ∪ dirty.toFinset := fun x hx =>
    (h x hx).elim (Finset.mem_union_left _)
      (fun hd => Finset.mem_union_right _ (List.mem_toFinset.mpr hd))
  calc (C.elems sh).card ≤ (C.elems act ∪ dirty.toFinset).card := Finset.card_le_card hsub
    _ ≤ (C.elems act).card + dirty.toFinset.card := Finset.card_union_le _ _
    _ ≤ (C.elems act).card + dirty.length := Nat.add_le_add_left (List.toFinset_card_le dirty) _

private theorem valid_advanceRebuild {st : DeamortizedState C} (hst : st.Valid)
    {act' : C.State} {arr' : DynamicWeightArray α} {newDirty : List α}
    (hact' : C.CoreValid act') (harr' : arr'.Valid)
    (hbase' : C.baseN act' = C.baseN st.active) (hparam' : C.paramC act' = C.paramC st.active)
    (heq' : arr'.elems = C.elems act')
    (hweq' : ∀ v ∈ arr'.elems, arr'.weights v = C.weight act' v)
    (hcard_hi : (C.elems act').card ≤ (C.elems st.active).card + 1)
    (hcard_lo : (C.elems st.active).card ≤ (C.elems act').card + 1)
    (hdirty_len : newDirty.length ≤ 2)
    (hdiff_key : ∀ u, KeysAgree st.active act' u ∨ u ∈ newDirty)
    (hdiff_pos : ∀ (u : α) (i : ℕ), st.activeArr.arr[i]? = some u →
      arr'.arr[i]? = some u ∨ u ∈ newDirty) :
    let r := advanceRebuild act' arr' st.idleOps st.rebuild newDirty
    r.1.Valid ∧ C.elems r.1.active = C.elems act' ∧
      (∀ v ∈ C.elems act', C.weight r.1.active v = C.weight act' v) ∧
      C.paramC r.1.active = C.paramC act' ∧ r.2 ≤ rebuildStepBound C := by
  have hbase0 := (C.valid_base hst.active_valid).1
  have hlen' : arr'.arr.length = (C.elems act').card := by
    rw [harr'.length_eq_card, heq']
  dsimp only [advanceRebuild]
  cases hreb : st.rebuild with
  | none =>
    dsimp only
    have hinv := hst.epoch_inv; rw [hreb] at hinv
    rcases hinv with ⟨hidle, hhi, hlo⟩
    by_cases hstay : st.idleOps + 1 ≤ C.baseN act' / 8
    · rw [ite_eq_left hstay]
      refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
        by dsimp only; unfold rebuildStepBound; omega⟩
      dsimp only
      refine ⟨hstay, by omega, ?_⟩
      rcases hlo with h64 | hge
      · exact Or.inl (hbase'.trans h64)
      · right; omega
    · rw [ite_eq_right hstay]
      have hNnew : 64 ≤ max 64 arr'.arr.length := le_max_left _ _
      have hc := C.valid_base hact'
      have hemp := C.valid_emptyFor hNnew hc.2.1 hc.2.2.1
      refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
        by dsimp only; unfold rebuildStepBound; omega⟩
      dsimp only
      refine ⟨hemp.1, DynamicWeightArray.valid_empty,
        by rw [hemp.2.2.1, DynamicWeightArray.elems_empty],
        fun v hv => by
          rw [DynamicWeightArray.elems_empty] at hv; exact absurd hv (Finset.notMem_empty v),
        hemp.2.2.2, hemp.2.1, by dsimp only; omega, ?_, ?_⟩
      · rcases hlo with h64 | hge
        · exact Or.inl (hbase'.trans h64)
        · right; dsimp only; omega
      · dsimp only
        refine ⟨by simp [hemp.2.1], by simp, by omega, by omega, hemp.2.2.1⟩
  | some sb =>
    dsimp only
    have hsb := hst.epoch_inv; rw [hreb] at hsb
    have hsh_base := (C.valid_base hsb.shadow_valid).1
    have hMnew := hsb.shadow_baseN
    have hthi : sb.trigCard * 8 ≤ C.baseN act' * 12 := hbase' ▸ hsb.trig_hi
    have htlo : C.baseN act' = 64 ∨ C.baseN act' * 4 ≤ sb.trigCard * 8 := hbase' ▸ hsb.trig_lo
    set dirty' := newDirty ++ sb.dirty
    cases hph : sb.phase with
    | precompute preRem preOps =>
      dsimp only
      have hp := hsb.phase_inv; rw [hph] at hp
      set budget := 64 * C.preConst + 1
      have hpre_le : preOps ≤ C.baseN sb.shadow / 64 := preOps_le_div hp.1
      by_cases hdone : preRem ≤ budget
      · rw [ite_eq_left hdone]
        by_cases hempA : arr'.arr.length = 0
        · rw [ite_eq_left hempA]
          have hcard0 : (C.elems act').card = 0 := by omega
          have hAempty : C.elems act' = ∅ := Finset.card_eq_zero.mp hcard0
          have heqE : C.elems sb.shadow = C.elems act' := hp.2.2.2.2.trans hAempty.symm
          have hbud := rebuild_budget_le (p := preOps + 1) (s := 0) (d := 0)
            (hbase' ▸ hbase0) hMnew hthi htlo (by omega) (by omega) (by omega)
          refine ⟨⟨hsb.shadow_valid, hsb.shadowArr_valid, hsb.shadowArr_elems,
            hsb.shadowArr_weights, ?_⟩, heqE,
            fun v hv => absurd hv (hAempty ▸ Finset.notMem_empty v),
            hsb.shadow_paramC.trans hparam'.symm, by dsimp only; unfold rebuildStepBound; omega⟩
          dsimp only
          rw [heqE, hcard0]
          refine ⟨Nat.zero_le _, by omega, ?_⟩
          by_cases h64 : C.baseN sb.shadow = 64
          · exact Or.inl h64
          · right; omega
        · rw [ite_eq_right hempA]
          refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
            by dsimp only; unfold rebuildStepBound; omega⟩
          dsimp only
          refine ⟨hsb.shadow_valid, hsb.shadowArr_valid, hsb.shadowArr_elems,
            hsb.shadowArr_weights, hsb.shadow_paramC.trans hparam'.symm, hMnew, hthi, htlo, ?_⟩
          dsimp only
          refine ⟨by omega, rfl, Nat.pos_of_ne_zero hempA, by simp [dirty']; omega,
            by omega, by omega, ?_, by rw [hp.2.2.2.2]; simp⟩
          intro u
          by_cases hu : u ∈ C.elems act'
          · right; right
            have huArr : u ∈ arr'.arr :=
              DynamicWeightArray.mem_elems_iff_mem_arr.mp (heq'.symm ▸ hu)
            obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp huArr
            exact ⟨i, Nat.zero_le _, by rw [List.getElem?_eq_getElem hi_lt, hi_eq]⟩
          · left
            unfold KeysAgree; rw [hp.2.2.2.2]
            exact ⟨⟨fun h => absurd h hu, fun h => absurd h (Finset.notMem_empty u)⟩,
              fun h => absurd h hu⟩
      · rw [ite_eq_right hdone]
        refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
          by dsimp only; unfold rebuildStepBound; omega⟩
        dsimp only
        refine ⟨hsb.shadow_valid, hsb.shadowArr_valid, hsb.shadowArr_elems,
          hsb.shadowArr_weights, hsb.shadow_paramC.trans hparam'.symm, hMnew, hthi, htlo, ?_⟩
        dsimp only
        refine ⟨?_, by simp [dirty']; omega, by omega, by omega, hp.2.2.2.2⟩
        have hmul : (64 * C.preConst + 1) * (preOps + 1) =
            (64 * C.preConst + 1) * preOps + budget := by dsimp only [budget]; ring
        have hle_b : budget ≤ preRem := Nat.le_of_not_le hdone
        have hp0 : preRem + (64 * C.preConst + 1) * preOps ≤ C.preConst * C.baseN sb.shadow := hp.1
        omega
    | scan cursor preOpsDone scanOps =>
      dsimp only
      have hp := hsb.phase_inv; rw [hph] at hp
      have hlen_old : st.activeArr.arr.length = (C.elems st.active).card := by
        rw [hst.activeArr_valid.length_eq_card, hst.activeArr_elems]
      have hscan_le : 63 * scanOps ≤ sb.trigCard + preOpsDone := by omega
      have hbud := rebuild_budget_le (p := preOpsDone) (s := scanOps + 1) (d := 0)
        (hbase' ▸ hbase0) hMnew hthi htlo hp.1 (by omega) (by omega)
      have hagree' : ∀ u, KeysAgree act' sb.shadow u ∨ u ∈ dirty' ∨
          ∃ i, cursor ≤ i ∧ arr'.arr[i]? = some u := by
        intro u
        rcases hdiff_key u with hka | hnd
        · rcases hp.2.2.2.2.2.2.1 u with hks | hds | ⟨i, hi, hgi⟩
          · left
            exact ⟨hka.1.symm.trans hks.1,
              fun hu => (hka.2 (hka.1.mpr hu)).symm.trans (hks.2 (hka.1.mpr hu))⟩
          · exact Or.inr (Or.inl (List.mem_append_right _ hds))
          · rcases hdiff_pos u i hgi with hgi' | hnd
            · exact Or.inr (Or.inr ⟨i, hi, hgi'⟩)
            · exact Or.inr (Or.inl (List.mem_append_left _ hnd))
        · exact Or.inr (Or.inl (List.mem_append_left _ hnd))
      have hcard_sh' : (C.elems sb.shadow).card ≤ (C.elems act').card + dirty'.length := by
        refine card_le_of_mem_or_dirty fun x hx => ?_
        rcases hagree' x with ⟨hiff, _⟩ | hd | ⟨_, _, hgi⟩
        · exact Or.inl (hiff.mpr hx)
        · exact Or.inr hd
        · exact Or.inl (by
            rw [← heq', DynamicWeightArray.mem_elems_iff_mem_arr]; exact List.mem_of_getElem? hgi)
      have hcap_sh : (C.elems sb.shadow).card + 64 ≤ 4 * C.baseN sb.shadow := by
        have hdl : dirty'.length ≤ 2 * (preOpsDone + scanOps) + 2 := by simp [dirty']; omega
        omega
      have hsc := valid_scanSteps act' arr' hact' harr' heq' 64 cursor sb.shadow sb.shadowArr dirty'
        hsb.shadow_valid hsb.shadowArr_valid hsb.shadowArr_elems hsb.shadowArr_weights
        hcap_sh hagree' hcard_sh'
      set res := scanSteps act' arr' 64 cursor sb.shadow sb.shadowArr
      by_cases hmore : cursor + 64 < arr'.arr.length
      · rw [ite_eq_left hmore]
        refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
          by dsimp only; have := hsc.2.2.2.2.2.2.2.2; unfold rebuildStepBound; omega⟩
        dsimp only
        refine ⟨hsc.1, hsc.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1,
          hsc.2.2.2.1.trans (hsb.shadow_paramC.trans hparam'.symm),
          hsc.2.2.1.trans hMnew, hthi, htlo, ?_⟩
        dsimp only
        refine ⟨by rw [hsc.2.2.1]; exact hp.1, by omega, hmore, by simp [dirty']; omega,
          by omega, by omega, hsc.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2.1⟩
      · rw [ite_eq_right hmore]
        have hagree_all : ∀ u, KeysAgree act' res.1 u ∨ u ∈ dirty' := by
          intro u
          rcases hsc.2.2.2.2.2.2.1 u with ha | hd | ⟨i, hi, hgi⟩
          · exact Or.inl ha
          · exact Or.inr hd
          · have hilt : i < arr'.arr.length := by
              by_contra hnot
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hgi
              cases hgi
            omega
        by_cases hempD : dirty'.isEmpty
        · rw [ite_eq_left hempD]
          have hdNil : dirty' = [] := List.isEmpty_iff.mp hempD
          have hag := keysAgree_eq_all fun u => by
            rcases hagree_all u with ha | hd
            · exact ha
            · simp [hdNil] at hd
          refine ⟨⟨hsc.1, hsc.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1, ?_⟩, hag.1.symm,
            fun v hv => (hag.2 v hv).symm, hsc.2.2.2.1.trans (hsb.shadow_paramC.trans hparam'.symm),
            by dsimp only; have := hsc.2.2.2.2.2.2.2.2; unfold rebuildStepBound; omega⟩
          dsimp only
          rw [hsc.2.2.1, ← hag.1]
          refine ⟨Nat.zero_le _, by omega, ?_⟩
          rcases hbud.2.2.1 with h64 | hge
          · exact Or.inl h64
          · right; omega
        · rw [ite_eq_right hempD]
          have hposD' : 0 < dirty'.length := by
            by_contra h0
            have hnil : dirty' = [] := List.eq_nil_of_length_eq_zero (by omega)
            exact hempD (by simp [hnil])
          refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
            by dsimp only; have := hsc.2.2.2.2.2.2.2.2; unfold rebuildStepBound; omega⟩
          dsimp only
          refine ⟨hsc.1, hsc.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1,
            hsc.2.2.2.1.trans (hsb.shadow_paramC.trans hparam'.symm),
            hsc.2.2.1.trans hMnew, hthi, htlo, ?_⟩
          dsimp only
          refine ⟨by rw [hsc.2.2.1]; exact hp.1, by omega, by simp [dirty']; omega,
            by omega, by omega, hagree_all, hsc.2.2.2.2.2.2.2.1, hposD'⟩
    | drain preOpsDone scanOpsDone drainOps =>
      dsimp only
      have hp := hsb.phase_inv; rw [hph] at hp
      have hposD : 0 < sb.dirty.length := hp.2.2.2.2.2.2.2
      have hbud := rebuild_budget_le (p := preOpsDone) (s := scanOpsDone) (d := drainOps + 1)
        (hbase' ▸ hbase0) hMnew hthi htlo hp.1 hp.2.1 (by omega)
      have hagree' : ∀ u, KeysAgree act' sb.shadow u ∨ u ∈ dirty' := by
        intro u
        rcases hdiff_key u with hka | hnd
        · rcases hp.2.2.2.2.2.1 u with hks | hds
          · left
            exact ⟨hka.1.symm.trans hks.1,
              fun hu => (hka.2 (hka.1.mpr hu)).symm.trans (hks.2 (hka.1.mpr hu))⟩
          · exact Or.inr (List.mem_append_right _ hds)
        · exact Or.inr (List.mem_append_left _ hnd)
      have hcard_sh' : (C.elems sb.shadow).card ≤ (C.elems act').card + dirty'.length :=
        card_le_of_mem_or_dirty fun x hx =>
          (hagree' x).elim (fun h => Or.inl (h.1.mpr hx)) Or.inr
      have hcap_sh : (C.elems sb.shadow).card + 4 ≤ 4 * C.baseN sb.shadow := by
        have hdl : dirty'.length ≤ 2 * (preOpsDone + scanOpsDone) + 2 := by simp [dirty']; omega
        omega
      have hdr := valid_drainSteps act' hact' 4 sb.shadow sb.shadowArr dirty'
        hsb.shadow_valid hsb.shadowArr_valid hsb.shadowArr_elems hsb.shadowArr_weights
        hcap_sh hagree' hcard_sh'
      set res := drainSteps act' 4 sb.shadow sb.shadowArr dirty'
      by_cases hempD : res.2.2.1.isEmpty
      · rw [ite_eq_left hempD]
        have hdNil : res.2.2.1 = [] := List.isEmpty_iff.mp hempD
        have hag := keysAgree_eq_all fun u => by
          rcases hdr.2.2.2.2.2.2.1 u with ha | hd
          · exact ha
          · simp [hdNil] at hd
        refine ⟨⟨hdr.1, hdr.2.1, hdr.2.2.2.2.1, hdr.2.2.2.2.2.1, ?_⟩, hag.1.symm,
          fun v hv => (hag.2 v hv).symm, hdr.2.2.2.1.trans (hsb.shadow_paramC.trans hparam'.symm),
          by dsimp only; have := hdr.2.2.2.2.2.2.2.2.2; unfold rebuildStepBound; omega⟩
        dsimp only
        rw [hdr.2.2.1, ← hag.1]
        refine ⟨Nat.zero_le _, by omega, ?_⟩
        rcases hbud.2.2.1 with h64 | hge
        · exact Or.inl h64
        · right; omega
      · rw [ite_eq_right hempD]
        have hne : 0 < res.2.2.1.length := by
          by_contra h0
          have hnil : res.2.2.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact hempD (by simp [hnil])
        refine ⟨⟨hact', harr', heq', hweq', ?_⟩, rfl, fun _ _ => rfl, rfl,
          by dsimp only; have := hdr.2.2.2.2.2.2.2.2.2; unfold rebuildStepBound; omega⟩
        dsimp only
        refine ⟨hdr.1, hdr.2.1, hdr.2.2.2.2.1, hdr.2.2.2.2.2.1,
          hdr.2.2.2.1.trans (hsb.shadow_paramC.trans hparam'.symm),
          hdr.2.2.1.trans hMnew, hthi, htlo, ?_⟩
        dsimp only
        have hlen_res := hdr.2.2.2.2.2.2.2.2.1
        have hdl : dirty'.length = newDirty.length + sb.dirty.length := List.length_append
        refine ⟨by rw [hdr.2.2.1]; exact hp.1, hp.2.1, by omega, by omega, by omega,
          hdr.2.2.2.2.2.2.1, hdr.2.2.2.2.2.2.2.1, hne⟩

/-! ### Section 4: De-Amortized Dynamic Update Operations -/

/-- De-amortized `change_w(v, wNew)` in $O(1)$ worst-case steps. -/
def changeWeight (st : DeamortizedState C) (v : α) (wNew : ℝ) : DeamortizedState C × ℕ :=
  let rC := C.changeWeight st.active v wNew
  let rD := st.activeArr.changeWeight v wNew
  let rAdv := advanceRebuild rC.1 rD.1 st.idleOps st.rebuild [v]
  (rAdv.1, rC.2 + rD.2 + rAdv.2)

/-- De-amortized `insert(v, wNew)` in $O(1)$ worst-case steps. -/
def insert (st : DeamortizedState C) (v : α) (wNew : ℝ) : DeamortizedState C × ℕ :=
  let rC := C.insert st.active v wNew
  let rD := st.activeArr.insert v wNew
  let rAdv := advanceRebuild rC.1 rD.1 st.idleOps st.rebuild [v]
  (rAdv.1, rC.2 + rD.2 + rAdv.2)

/-- De-amortized `delete(v)` in $O(1)$ worst-case steps (recording both `v` and any element
swapped into `v`'s array slot in `dirty`). -/
def delete (st : DeamortizedState C) (v : α) : DeamortizedState C × ℕ :=
  let swapped : List α := match st.activeArr.arr.getLast? with
    | none => [v]
    | some u => [v, u]
  let rC := C.delete st.active v
  let rD := st.activeArr.delete v
  let rAdv := advanceRebuild rC.1 rD.1 st.idleOps st.rebuild swapped
  (rAdv.1, rC.2 + rD.2 + rAdv.2)

/-- Strict $O(1)$ per-operation step bound for `changeWeight`, `insert`, and `delete`. -/
def updateStepBound (C : WindowedPPSCore α) : ℕ :=
  C.updConst + 8 + rebuildStepBound C

/-- Closed-form expansion of `updateStepBound`. -/
theorem updateStepBound_eq (C : WindowedPPSCore α) :
    updateStepBound C = C.updConst + 8 + (64 * (C.updConst + C.preConst + 10) + 10) := by
  rfl

theorem valid_changeWeight {st : DeamortizedState C} (hst : st.Valid)
    {v : α} (hv : v ∈ C.elems st.active) {wNew : ℝ} (hwNew : 0 ≤ wNew) :
    let r := st.changeWeight v wNew
    r.1.Valid ∧ C.elems r.1.active = C.elems st.active ∧
      (∀ u ∈ C.elems st.active,
        C.weight r.1.active u = Function.update (C.weight st.active) v wNew u) ∧
      C.paramC r.1.active = C.paramC st.active ∧ r.2 ≤ updateStepBound C := by
  dsimp only [changeWeight]
  have hc := C.valid_changeWeight hst.active_valid hv hwNew
  have hd := st.activeArr.valid_changeWeight hst.activeArr_valid
    (hst.activeArr_elems.symm ▸ hv) hwNew
  set rC := C.changeWeight st.active v wNew
  set rD := st.activeArr.changeWeight v wNew
  have heq' : rD.1.elems = C.elems rC.1 := by rw [hd.2.1, hc.2.2.1, hst.activeArr_elems]
  have hweq' : ∀ u ∈ rD.1.elems, rD.1.weights u = C.weight rC.1 u := by
    intro u hu
    rw [hd.2.2.1, hc.2.2.2.1]
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv, Function.update_of_ne huv]
      exact hst.activeArr_weights u (hd.2.1 ▸ hu)
  have hadv := valid_advanceRebuild (newDirty := [v]) hst hc.1 hd.1 hc.2.1 hc.2.2.2.2.1 heq' hweq'
    (by rw [hc.2.2.1]; exact Nat.le_succ _) (by rw [hc.2.2.1]; exact Nat.le_succ _)
    (by simp)
    (fun u => by
      by_cases huv : u = v
      · exact Or.inr (by simp [huv])
      · left; unfold KeysAgree; rw [hc.2.2.1, hc.2.2.2.1, Function.update_of_ne huv]
        exact ⟨Iff.rfl, fun _ => rfl⟩)
    (fun u i hgi => Or.inl (by rw [DynamicWeightArray.changeWeight_arr]; exact hgi))
  refine ⟨hadv.1, hadv.2.1.trans hc.2.2.1, fun u hu => ?_,
    hadv.2.2.2.1.trans hc.2.2.2.2.1, ?_⟩
  · rw [hadv.2.2.1 u (hc.2.2.1.symm ▸ hu), hc.2.2.2.1]
  · have h1 := hc.2.2.2.2.2; have h2 := hd.2.2.2.2; have h3 := hadv.2.2.2.2
    unfold updateStepBound; omega

theorem valid_insert {st : DeamortizedState C} (hst : st.Valid)
    {v : α} (hv : v ∉ C.elems st.active) {wNew : ℝ} (hwNew : 0 ≤ wNew) :
    let r := st.insert v wNew
    r.1.Valid ∧ C.elems r.1.active = Insert.insert v (C.elems st.active) ∧
      (∀ u ∈ Insert.insert v (C.elems st.active),
        C.weight r.1.active u = Function.update (C.weight st.active) v wNew u) ∧
      C.paramC r.1.active = C.paramC st.active ∧ r.2 ≤ updateStepBound C := by
  dsimp only [insert]
  have hcap := (valid_window_bounds hst).2.1
  have hi := C.valid_insert hst.active_valid hv hwNew hcap
  have hd := st.activeArr.valid_insert hst.activeArr_valid (hst.activeArr_elems.symm ▸ hv) hwNew
  set rC := C.insert st.active v wNew
  set rD := st.activeArr.insert v wNew
  have heq' : rD.1.elems = C.elems rC.1 := by rw [hd.2.1, hi.2.2.1, hst.activeArr_elems]
  have hweq' : ∀ u ∈ rD.1.elems, rD.1.weights u = C.weight rC.1 u := by
    intro u hu
    rw [hd.2.2.1, hi.2.2.2.1]
    by_cases huv : u = v
    · subst huv; simp
    · rw [Function.update_of_ne huv, Function.update_of_ne huv]
      rw [hd.2.1, Finset.mem_insert] at hu
      exact hst.activeArr_weights u (hu.resolve_left huv)
  have hadv := valid_advanceRebuild (newDirty := [v]) hst hi.1 hd.1 hi.2.1 hi.2.2.2.2.1 heq' hweq'
    (by rw [hi.2.2.1, Finset.card_insert_of_notMem hv])
    (by rw [hi.2.2.1, Finset.card_insert_of_notMem hv]; omega)
    (by simp)
    (fun u => by
      by_cases huv : u = v
      · exact Or.inr (by simp [huv])
      · left; unfold KeysAgree
        rw [hi.2.2.1, hi.2.2.2.1, Finset.mem_insert, Function.update_of_ne huv]
        exact ⟨⟨Or.inr, fun h => h.resolve_left huv⟩, fun _ => rfl⟩)
    (fun u i hgi => by
      left
      have hilt : i < st.activeArr.arr.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgi
        cases hgi
      rw [DynamicWeightArray.insert_getElem?_of_lt hilt, hgi])
  refine ⟨hadv.1, hadv.2.1.trans hi.2.2.1, fun u hu => ?_,
    hadv.2.2.2.1.trans hi.2.2.2.2.1, ?_⟩
  · rw [hadv.2.2.1 u (hi.2.2.1.symm ▸ hu), hi.2.2.2.1]
  · have h1 := hi.2.2.2.2.2; have h2 := hd.2.2.2.2; have h3 := hadv.2.2.2.2
    unfold updateStepBound; omega

theorem valid_delete {st : DeamortizedState C} (hst : st.Valid)
    {v : α} (hv : v ∈ C.elems st.active) :
    let r := st.delete v
    r.1.Valid ∧ C.elems r.1.active = (C.elems st.active).erase v ∧
      (∀ u ∈ (C.elems st.active).erase v, C.weight r.1.active u = C.weight st.active u) ∧
      C.paramC r.1.active = C.paramC st.active ∧ r.2 ≤ updateStepBound C := by
  dsimp only [delete]
  have hdelC := C.valid_delete hst.active_valid hv
  have hdelD := st.activeArr.valid_delete hst.activeArr_valid (hst.activeArr_elems.symm ▸ hv)
  set swapped : List α := match st.activeArr.arr.getLast? with
    | none => [v]
    | some u => [v, u]
  set rC := C.delete st.active v
  set rD := st.activeArr.delete v
  have hvArr : v ∈ st.activeArr.arr :=
    DynamicWeightArray.mem_elems_iff_mem_arr.mp (hst.activeArr_elems.symm ▸ hv)
  have hlen_ne : st.activeArr.arr.length ≠ 0 := List.length_pos_of_mem hvArr |>.ne'
  set lastIdx := st.activeArr.arr.length - 1
  set uLast := st.activeArr.arr[lastIdx]'(by omega)
  have hgetLast : st.activeArr.arr.getLast? = some uLast := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  have hsw_eq : swapped = [v, uLast] := by simp [swapped, hgetLast]
  have heq' : rD.1.elems = C.elems rC.1 := by rw [hdelD.2.1, hdelC.2.2.1, hst.activeArr_elems]
  have hweq' : ∀ u ∈ rD.1.elems, rD.1.weights u = C.weight rC.1 u := by
    intro u hu
    rw [hdelD.2.2.1, hdelC.2.2.2.1]
    exact hst.activeArr_weights u (Finset.mem_of_mem_erase (hdelD.2.1 ▸ hu))
  have hpos_preserve : ∀ (x : α) (k : ℕ),
      st.activeArr.arr[k]? = some x → rD.1.arr[k]? = some x ∨ x ∈ swapped := by
    intro x k hgk
    by_cases hxv : x = v
    · right; rw [hsw_eq]; simp [hxv]
    · by_cases hxu : x = uLast
      · right; rw [hsw_eq]; simp [hxu]
      · left
        have hlast : st.activeArr.arr.getLast? ≠ some x := by
          rw [hgetLast]; intro h; injection h with hEq; exact hxu hEq.symm
        exact DynamicWeightArray.delete_getElem?_of_ne hst.activeArr_valid
          (hst.activeArr_elems.symm ▸ hv) hgk hxv hlast
  have hadv := valid_advanceRebuild hst hdelC.1 hdelD.1 hdelC.2.1 hdelC.2.2.2.2.1 heq' hweq'
    (by rw [hdelC.2.2.1]; exact Finset.card_erase_le.trans (Nat.le_succ _))
    (by rw [hdelC.2.2.1, Finset.card_erase_of_mem hv]; omega)
    (by rw [hsw_eq]; simp)
    (fun x => by
      by_cases hxv : x = v
      · right; rw [hsw_eq]; simp [hxv]
      · left; unfold KeysAgree; rw [hdelC.2.2.1, hdelC.2.2.2.1, Finset.mem_erase]
        exact ⟨⟨fun hx => ⟨hxv, hx⟩, fun hx => hx.2⟩, fun _ => rfl⟩)
    hpos_preserve
  refine ⟨hadv.1, hadv.2.1.trans hdelC.2.2.1, fun u hu => ?_,
    hadv.2.2.2.1.trans hdelC.2.2.2.2.1, ?_⟩
  · rw [hadv.2.2.1 u (hdelC.2.2.1.symm ▸ hu), hdelC.2.2.2.1]
  · have h1 := hdelC.2.2.2.2.2; have h2 := hdelD.2.2.2.2; have h3 := hadv.2.2.2.2
    unfold updateStepBound; omega

end DeamortizedState

/-- Package a `WindowedPPSCore` into a de-amortized `DynamicPPSIndex` with strict $O(1)$
per-operation update time, $O(1)$ expected query time, and $O(n)$ space and initialization time. -/
@[expose] noncomputable def deamortize {α : Type*} [DecidableEq α] (C : WindowedPPSCore α) :
    DynamicPPSIndex α where
  State := DeamortizedState C
  Valid := DeamortizedState.Valid
  elems := fun st => C.elems st.active
  weight := fun st => C.weight st.active
  paramC := fun st => C.paramC st.active
  space := DeamortizedState.space
  init := DeamortizedState.init
  query := DeamortizedState.query
  changeWeight := DeamortizedState.changeWeight
  insert := DeamortizedState.insert
  delete := DeamortizedState.delete

end Papers.arxiv_2412_19415
