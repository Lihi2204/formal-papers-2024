module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07341.LinearTimeBFS
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Node-Shrinking BFS Loop Invariant and Branch 1

This module defines the loop invariant `BfsInv`, progress counter `bfsProgress`, and termination
predicate `bfsDone` for `shrunkBfsStep`, proves initialization `bfsInv_init`, and proves invariant
preservation and strict progress for Branch 1 (edge scan).

## Main definitions

* `BfsDisj`, `poppedVerts`, `bfsProgress`, `bfsDone`, `BfsInv`.

## Main results

* `bfsInv_init`, `bfsInv_step_branch1`.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM SimpleGraph
open StateTransitionSpec (clientState_bind)

/-! ### Disjointness bundle, progress measure, and BFS loop invariant -/

/-- Non-overlap facts between the BFS output block `[outBase, outBase + 5 * n + 10)` and the
read-only CSR and input-partition arrays, factored without disjunctions for fast arithmetic. -/
structure BfsDisj (n m offBase edgeBase inPartBase outBase : ℕ) : Prop where
  /-- CSR offsets do not overlap the output block. -/
  off_out : ∀ i ≤ n, ∀ j < 5 * n + 10, offBase + i ≠ outBase + j
  /-- CSR edge targets do not overlap the output block. -/
  edge_out : ∀ i < m, ∀ j < 5 * n + 10, edgeBase + i ≠ outBase + j
  /-- Input partition arrays do not overlap the output block. -/
  in_out : ∀ i < 4 * n, ∀ j < 5 * n + 10, inPartBase + i ≠ outBase + j

/-- Range form of `BfsDisj.off_out`. -/
theorem BfsDisj.off_out_range {n m offBase edgeBase inPartBase outBase : ℕ}
    (h : BfsDisj n m offBase edgeBase inPartBase outBase)
    {i a : ℕ} (hi : i ≤ n) (ha1 : outBase ≤ a) (ha2 : a < outBase + 5 * n + 10) :
    offBase + i ≠ a := fun heq ↦ h.off_out i hi (a - outBase) (by omega) (by omega)

/-- Range form of `BfsDisj.edge_out`. -/
theorem BfsDisj.edge_out_range {n m offBase edgeBase inPartBase outBase : ℕ}
    (h : BfsDisj n m offBase edgeBase inPartBase outBase)
    {i a : ℕ} (hi : i < m) (ha1 : outBase ≤ a) (ha2 : a < outBase + 5 * n + 10) :
    edgeBase + i ≠ a := fun heq ↦ h.edge_out i hi (a - outBase) (by omega) (by omega)

/-- Range form of `BfsDisj.in_out`. -/
theorem BfsDisj.in_out_range {n m offBase edgeBase inPartBase outBase : ℕ}
    (h : BfsDisj n m offBase edgeBase inPartBase outBase)
    {i a : ℕ} (hi : i < 4 * n) (ha1 : outBase ≤ a) (ha2 : a < outBase + 5 * n + 10) :
    inPartBase + i ≠ a := fun heq ↦ h.in_out i hi (a - outBase) (by omega) (by omega)

/-- Construct `BfsDisj` from standard interval-disjointness disjunctions. -/
theorem bfsDisj_of_or {n m offBase edgeBase inPartBase outBase : ℕ}
    (hoff : offBase + n + 1 ≤ outBase ∨ outBase + 5 * n + 10 ≤ offBase)
    (hedge : edgeBase + m ≤ outBase ∨ outBase + 5 * n + 10 ≤ edgeBase)
    (hin : inPartBase + 4 * n ≤ outBase ∨ outBase + 5 * n + 10 ≤ inPartBase) :
    BfsDisj n m offBase edgeBase inPartBase outBase where
  off_out := fun i hi j hj ↦ by rcases hoff with h | h <;> omega
  edge_out := fun i hi j hj ↦ by rcases hedge with h | h <;> omega
  in_out := fun i hi j hj ↦ by rcases hin with h | h <;> omega

/-- Vertices whose component has been dequeued and that have already been popped from `verts`. -/
noncomputable def poppedVerts (n inPartBase outBase : ℕ) (mem : ℕ → ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦
    (∃ i < mem (outBase + 5 * n + 1), mem (outBase + 2 * n + i) = mem (inPartBase + u.1)) ∧
    (∀ j, mem (outBase + 5 * n + 3) ≤ j → j < mem (outBase + 5 * n + 4) →
      mem (inPartBase + n + j) ≠ u.1)

/-- Membership characterization of `poppedVerts`. -/
theorem mem_poppedVerts_iff {n inPartBase outBase : ℕ} {mem : ℕ → ℕ} {u : Fin n} :
    u ∈ poppedVerts n inPartBase outBase mem ↔
      (∃ i < mem (outBase + 5 * n + 1), mem (outBase + 2 * n + i) = mem (inPartBase + u.1)) ∧
      (∀ j, mem (outBase + 5 * n + 3) ≤ j → j < mem (outBase + 5 * n + 4) →
        mem (inPartBase + n + j) ≠ u.1) := by
  classical
  simp [poppedVerts]

/-- Exact strictly-increasing progress counter (`≤ 3 * n + m`) for `shrunkBfsStep`. -/
noncomputable def bfsProgress (n offBase inPartBase outBase : ℕ) (mem : ℕ → ℕ) : ℕ :=
  let scanV := mem (outBase + 5 * n)
  let head := mem (outBase + 5 * n + 1)
  let ePtr := mem (outBase + 5 * n + 5)
  let eEnd := mem (outBase + 5 * n + 6)
  let P := poppedVerts n inPartBase outBase mem
  scanV + head + P.card +
    ((∑ u ∈ P, (mem (offBase + u.1 + 1) - mem (offBase + u.1))) - (eEnd - ePtr))

/-- Semantic expansion of `bfsProgress`. -/
theorem bfsProgress_eq (n offBase inPartBase outBase : ℕ) (mem : ℕ → ℕ) :
    bfsProgress n offBase inPartBase outBase mem =
      mem (outBase + 5 * n) + mem (outBase + 5 * n + 1) +
        (poppedVerts n inPartBase outBase mem).card +
        ((∑ u ∈ poppedVerts n inPartBase outBase mem,
          (mem (offBase + u.1 + 1) - mem (offBase + u.1))) -
          (mem (outBase + 5 * n + 6) - mem (outBase + 5 * n + 5))) := by
  rfl

/-- Termination predicate for `shrunkBfsStep`. -/
def bfsDone (n outBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ¬mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6) ∧
  ¬mem (outBase + 5 * n + 3) < mem (outBase + 5 * n + 4) ∧
  ¬mem (outBase + 5 * n + 1) < mem (outBase + 5 * n + 2) ∧
  ¬mem (outBase + 5 * n) < n

/-- Characterization of `bfsDone`. -/
theorem bfsDone_iff (n outBase : ℕ) (mem : ℕ → ℕ) :
    bfsDone n outBase mem ↔
      ¬mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6) ∧
      ¬mem (outBase + 5 * n + 3) < mem (outBase + 5 * n + 4) ∧
      ¬mem (outBase + 5 * n + 1) < mem (outBase + 5 * n + 2) ∧
      ¬mem (outBase + 5 * n) < n := by
  rfl

private theorem sum_csr_deg_eq {n m offBase edgeBase : ℕ} {H : SimpleGraph (Fin n)} {mem : ℕ → ℕ}
    (hcsr : SymCSRAt n m H offBase edgeBase mem) :
    ∑ u : Fin n, (mem (offBase + u.1 + 1) - mem (offBase + u.1)) = m := by
  have haux : ∀ k ≤ n,
      ∑ u ∈ (Finset.univ : Finset (Fin n)).filter (fun u ↦ u.1 < k),
        (mem (offBase + u.1 + 1) - mem (offBase + u.1)) = mem (offBase + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hcsr.off_zero]
    | succ k ih =>
      intro hk
      have hset : (Finset.univ.filter (fun u : Fin n ↦ u.1 < k + 1)) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun u : Fin n ↦ u.1 < k)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun u : Fin n ↦ u.1 < k) := by simp
      rw [hset, Finset.sum_insert hnm, ih (by omega)]
      have hmono := hcsr.off_mono k hk
      dsimp only
      rw [← Nat.add_assoc]
      omega
  have hall : (Finset.univ.filter (fun u : Fin n ↦ u.1 < n)) = Finset.univ := by
    ext u; simp
  rw [← hall, haux n le_rfl, hcsr.off_end]

/-- Full loop invariant for `shrunkBfsStep`. -/
structure BfsInv (n m offBase edgeBase inPartBase outBase : ℕ)
    (H F_in : SimpleGraph (Fin n)) (rootIn : Fin n → Fin n) (baseMem mem : ℕ → ℕ) : Prop where
  /-- Addresses outside `[outBase, outBase + 5 * n + 10)` match `baseMem`. -/
  pres : ∀ a, a < outBase ∨ outBase + 5 * n + 10 ≤ a → mem a = baseMem a
  /-- Outer scan index is bounded by `n`. -/
  scan_le : mem (outBase + 5 * n) ≤ n
  /-- Queue head does not exceed queue tail. -/
  head_le : mem (outBase + 5 * n + 1) ≤ mem (outBase + 5 * n + 2)
  /-- Queue tail is bounded by `n`. -/
  tail_le : mem (outBase + 5 * n + 2) ≤ n
  /-- Active vertex-slice cursor does not exceed slice end. -/
  vPtr_le : mem (outBase + 5 * n + 3) ≤ mem (outBase + 5 * n + 4)
  /-- Active vertex-slice end is bounded by `n`. -/
  vEnd_le : mem (outBase + 5 * n + 4) ≤ n
  /-- Active adjacency-slice cursor does not exceed slice end. -/
  ePtr_le : mem (outBase + 5 * n + 5) ≤ mem (outBase + 5 * n + 6)
  /-- Active adjacency-slice end is bounded by `m`. -/
  eEnd_le : mem (outBase + 5 * n + 6) ≤ m
  /-- Emitted cross-edge count does not exceed `tail`. -/
  edgeCnt_le : mem (outBase + 5 * n + 9) ≤ mem (outBase + 5 * n + 2)
  /-- Every queued component root is `< n`. -/
  queue_lt : ∀ i < mem (outBase + 5 * n + 2), mem (outBase + 2 * n + i) < n
  /-- Every queued entry is an idempotent root of `rootIn`. -/
  queue_root : ∀ i (hi : i < mem (outBase + 5 * n + 2)),
    rootIn ⟨mem (outBase + 2 * n + i), queue_lt i hi⟩ = ⟨mem (outBase + 2 * n + i), queue_lt i hi⟩
  /-- Queued component roots are pairwise distinct. -/
  queue_inj : ∀ i₁ < mem (outBase + 5 * n + 2), ∀ i₂ < mem (outBase + 5 * n + 2),
    mem (outBase + 2 * n + i₁) = mem (outBase + 2 * n + i₂) → i₁ = i₂
  /-- A root has nonzero `superRoot` iff it appears in `queue[0..tail)`. -/
  vis_iff_queue : ∀ r : Fin n, mem (outBase + n + r.1) ≠ 0 ↔
    ∃ i < mem (outBase + 5 * n + 2), mem (outBase + 2 * n + i) = r.1
  /-- Every `superRoot` entry is bounded by `n`. -/
  sr_le : ∀ r : Fin n, mem (outBase + n + r.1) ≤ n
  /-- Positive `superRoot[r] = c + 1` points to a fixed root `c` with `superRoot[c] = c + 1`. -/
  sr_pos_root : ∀ r : Fin n, ∀ c, mem (outBase + n + r.1) = c + 1 →
    ∃ hc : c < n, rootIn ⟨c, hc⟩ = ⟨c, hc⟩ ∧ mem (outBase + n + c) = c + 1
  /-- Whenever a BFS component is active, `curRoot` is a valid fixed root. -/
  curRoot_ok : (mem (outBase + 5 * n + 1) < mem (outBase + 5 * n + 2) ∨
      mem (outBase + 5 * n + 3) < mem (outBase + 5 * n + 4) ∨
      mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6)) →
    ∃ hc : mem (outBase + 5 * n + 8) < n,
      rootIn ⟨mem (outBase + 5 * n + 8), hc⟩ = ⟨mem (outBase + 5 * n + 8), hc⟩ ∧
      mem (outBase + n + mem (outBase + 5 * n + 8)) = mem (outBase + 5 * n + 8) + 1
  /-- Every queued-but-undequed component belongs to `curRoot`. -/
  queue_curRoot : ∀ i, mem (outBase + 5 * n + 1) ≤ i → i < mem (outBase + 5 * n + 2) →
    mem (outBase + n + mem (outBase + 2 * n + i)) = mem (outBase + 5 * n + 8) + 1
  /-- Active vertex slice belongs to `queue[head - 1]` and `curRoot`. -/
  vSlice : mem (outBase + 5 * n + 3) < mem (outBase + 5 * n + 4) →
    1 ≤ mem (outBase + 5 * n + 1) ∧
    mem (inPartBase + 2 * n + mem (outBase + 2 * n + (mem (outBase + 5 * n + 1) - 1))) ≤
      mem (outBase + 5 * n + 3) ∧
    mem (outBase + 5 * n + 4) =
      mem (inPartBase + 3 * n + mem (outBase + 2 * n + (mem (outBase + 5 * n + 1) - 1))) ∧
    mem (outBase + n + mem (outBase + 2 * n + (mem (outBase + 5 * n + 1) - 1))) =
      mem (outBase + 5 * n + 8) + 1
  /-- Active adjacency slice belongs to popped vertex `curU` in `curRoot`. -/
  eSlice : mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6) →
    ∃ hu : mem (outBase + 5 * n + 7) < n,
      mem (outBase + n + (rootIn ⟨mem (outBase + 5 * n + 7), hu⟩).1) =
        mem (outBase + 5 * n + 8) + 1 ∧
      mem (offBase + mem (outBase + 5 * n + 7)) ≤ mem (outBase + 5 * n + 5) ∧
      mem (outBase + 5 * n + 6) = mem (offBase + mem (outBase + 5 * n + 7) + 1) ∧
      ⟨mem (outBase + 5 * n + 7), hu⟩ ∈ poppedVerts n inPartBase outBase mem
  /-- All vertices below `scanV` have visited `rootIn`-components. -/
  scan_vis : ∀ v : Fin n, v.1 < mem (outBase + 5 * n) → mem (outBase + n + (rootIn v).1) ≠ 0
  /-- Every emitted cross edge is a valid loopless pair in `Fin n`. -/
  edge_valid : ∀ e < mem (outBase + 5 * n + 9),
    mem (outBase + 3 * n + e) < n ∧ mem (outBase + 4 * n + e) < n ∧
    mem (outBase + 3 * n + e) ≠ mem (outBase + 4 * n + e)
  /-- Emitted cross edges form a subgraph of `H`. -/
  edge_sub_H : edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
    mem ≤ H
  /-- Emitted cross edges are disjoint from `F_in`. -/
  edge_disj : Disjoint F_in.edgeSet
    (edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n) mem).edgeSet
  /-- The emitted cross-edge graph has exactly `edgeCnt` undirected edges. -/
  edge_card : (edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n)
    (outBase + 4 * n) mem).edgeSet.ncard = mem (outBase + 5 * n + 9)
  /-- `F_in ⊔ E_out` remains acyclic. -/
  acyc : (F_in ⊔ edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n)
    (outBase + 4 * n) mem).IsAcyclic
  /-- Every visited vertex reaches its `superRoot` representative in `F_in ⊔ E_out`. -/
  reach_to_sr : ∀ u : Fin n, ∀ c (hc : c < n), mem (outBase + n + (rootIn u).1) = c + 1 →
    (F_in ⊔ edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n)
      (outBase + 4 * n) mem).Reachable u ⟨c, hc⟩
  /-- Both endpoints of every emitted cross edge are visited and share the same `superRoot`. -/
  edge_same_sr : ∀ e < mem (outBase + 5 * n + 9),
    ∀ (hu : mem (outBase + 3 * n + e) < n) (hv : mem (outBase + 4 * n + e) < n),
    mem (outBase + n + (rootIn ⟨mem (outBase + 3 * n + e), hu⟩).1) ≠ 0 ∧
    mem (outBase + n + (rootIn ⟨mem (outBase + 3 * n + e), hu⟩).1) =
      mem (outBase + n + (rootIn ⟨mem (outBase + 4 * n + e), hv⟩).1)
  /-- Every already-scanned `H`-edge from a popped vertex connects equal `superRoot` values. -/
  closed_H : ∀ u : Fin n, u ∈ poppedVerts n inPartBase outBase mem →
    ∀ j, mem (offBase + u.1) ≤ j →
    j < (if mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6) ∧
      u.1 = mem (outBase + 5 * n + 7) then mem (outBase + 5 * n + 5)
      else mem (offBase + u.1 + 1)) →
    ∀ hv : mem (edgeBase + j) < n,
    mem (outBase + n + (rootIn ⟨mem (edgeBase + j), hv⟩).1) =
      mem (outBase + n + (rootIn u).1)

/-! ### Derived facts from `BfsInv` -/

/-- `BfsInv` preserves the read-only `SymCSRAt` layout. -/
theorem BfsInv.csr {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem) :
    SymCSRAt n m H offBase edgeBase mem := by
  have hoff : ∀ u ≤ n, mem (offBase + u) = baseMem (offBase + u) := fun u hu ↦
    hinv.pres (offBase + u) (by
      by_contra h; push Not at h
      exact hdisj.off_out u hu (offBase + u - outBase) (by omega) (by omega))
  have hedge : ∀ j < m, mem (edgeBase + j) = baseMem (edgeBase + j) := fun j hj ↦
    hinv.pres (edgeBase + j) (by
      by_contra h; push Not at h
      exact hdisj.edge_out j hj (edgeBase + j - outBase) (by omega) (by omega))
  exact
    { off_zero := by
        have := hoff 0 (Nat.zero_le n); simpa only [Nat.add_zero] using this.trans hcsr.off_zero
      off_end := (hoff n le_rfl).trans hcsr.off_end
      off_mono := fun u hu ↦ by
        rw [hoff u (by omega), Nat.add_assoc, hoff (u + 1) (by omega), ← Nat.add_assoc]
        exact hcsr.off_mono u hu
      mem_adj := fun u j h1 h2 ↦ by
        rw [hoff u.1 (by omega)] at h1
        rw [Nat.add_assoc, hoff (u.1 + 1) (by omega), ← Nat.add_assoc] at h2
        have hjm : j < m := lt_of_lt_of_le h2 (by
          rw [Nat.add_assoc]; exact hcsr.off_le (u.1 + 1) (by omega))
        rw [hedge j hjm]
        exact hcsr.mem_adj u j h1 h2
      adj_mem := fun u v huv ↦ by
        obtain ⟨j, h1, h2, h3⟩ := hcsr.adj_mem u v huv
        have hjm : j < m := lt_of_lt_of_le h2 (by
          rw [Nat.add_assoc]; exact hcsr.off_le (u.1 + 1) (by omega))
        exact ⟨j, by rw [hoff u.1 (by omega)]; exact h1,
          by rw [Nat.add_assoc, hoff (u.1 + 1) (by omega), ← Nat.add_assoc]; exact h2,
          by rw [hedge j hjm]; exact h3⟩ }

/-- `BfsInv` preserves the read-only `PartitionAt` layout. -/
theorem BfsInv.part {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem) :
    PartitionAt n inPartBase rootIn mem := by
  have hin : ∀ k < 4 * n, mem (inPartBase + k) = baseMem (inPartBase + k) := fun k hk ↦
    hinv.pres (inPartBase + k) (by
      by_contra h; push Not at h
      exact hdisj.in_out k hk (inPartBase + k - outBase) (by omega) (by omega))
  exact
    { root_eq := fun v ↦ (hin v.1 (by omega)).trans (hpart.root_eq v)
      root_idem := hpart.root_idem
      verts_lt := fun j hj ↦ by
        rw [Nat.add_assoc, hin (n + j) (by omega), ← Nat.add_assoc]; exact hpart.verts_lt j hj
      verts_inj := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [Nat.add_assoc, hin (n + j₁) (by omega), Nat.add_assoc, hin (n + j₂) (by omega),
          ← Nat.add_assoc, ← Nat.add_assoc] at heq
        exact hpart.verts_inj j₁ hj₁ j₂ hj₂ heq
      start_le_end := fun r ↦ by
        rw [Nat.add_assoc, hin (2 * n + r.1) (by omega), Nat.add_assoc,
          hin (3 * n + r.1) (by omega), ← Nat.add_assoc, ← Nat.add_assoc]
        exact hpart.start_le_end r
      end_le_n := fun r ↦ by
        rw [Nat.add_assoc, hin (3 * n + r.1) (by omega), ← Nat.add_assoc]
        exact hpart.end_le_n r
      slice_iff := fun r hr j hj ↦ by
        have h1 : mem (inPartBase + 2 * n + r.1) = baseMem (inPartBase + 2 * n + r.1) := by
          rw [Nat.add_assoc, hin (2 * n + r.1) (by omega), ← Nat.add_assoc]
        have h2 : mem (inPartBase + 3 * n + r.1) = baseMem (inPartBase + 3 * n + r.1) := by
          rw [Nat.add_assoc, hin (3 * n + r.1) (by omega), ← Nat.add_assoc]
        have h3 : mem (inPartBase + n + j) = baseMem (inPartBase + n + j) := by
          rw [Nat.add_assoc, hin (n + j) (by omega), ← Nat.add_assoc]
        rw [h1, h2]
        simpa only [h3] using hpart.slice_iff r hr j hj }

/-- Reachability in `F_in ⊔ E_out` preserves `superRoot[rootIn ·]`. -/
theorem BfsInv.sr_eq_of_reachable {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem)
    {u v : Fin n}
    (hr : (F_in ⊔ edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n)
      (outBase + 4 * n) mem).Reachable u v) :
    mem (outBase + n + (rootIn u).1) = mem (outBase + n + (rootIn v).1) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [← ih]
    rcases (sup_adj _ _ _ _).mp hab with hF | hE
    · have hrt : rootIn a = rootIn b := (hF_reach a b).mp hF.reachable
      rw [hrt]
    · rw [edgeArrayGraph_adj_iff] at hE
      obtain ⟨_, e, he, hdir | hdir⟩ := hE
      · obtain ⟨hu_lt, hv_lt, _⟩ := hinv.edge_valid e he
        have h := (hinv.edge_same_sr e he hu_lt hv_lt).2
        have ha : (⟨mem (outBase + 3 * n + e), hu_lt⟩ : Fin n) = a := Fin.ext hdir.1
        have hb : (⟨mem (outBase + 4 * n + e), hv_lt⟩ : Fin n) = b := Fin.ext hdir.2
        rw [ha, hb] at h; exact h
      · obtain ⟨hu_lt, hv_lt, _⟩ := hinv.edge_valid e he
        have h := (hinv.edge_same_sr e he hu_lt hv_lt).2
        have hb : (⟨mem (outBase + 3 * n + e), hu_lt⟩ : Fin n) = b := Fin.ext hdir.1
        have ha : (⟨mem (outBase + 4 * n + e), hv_lt⟩ : Fin n) = a := Fin.ext hdir.2
        rw [hb, ha] at h; exact h.symm

/-- If some component root is unvisited, `tail < n`. -/
theorem BfsInv.tail_lt_of_unvisited {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem)
    {r : Fin n} (hsr : mem (outBase + n + r.1) = 0) :
    mem (outBase + 5 * n + 2) < n := by
  by_contra hge
  have hteq : mem (outBase + 5 * n + 2) = n := by have := hinv.tail_le; omega
  let f : Fin n → Fin n := fun i ↦
    ⟨mem (outBase + 2 * n + i.1), hinv.queue_lt i.1 (hteq.symm ▸ i.2)⟩
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦
    Fin.ext (hinv.queue_inj i₁.1 (hteq.symm ▸ i₁.2) i₂.1 (hteq.symm ▸ i₂.2)
      (congrArg Fin.val heq))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨i, hi⟩ := hsurj r
  have hvis := (hinv.vis_iff_queue r).mpr ⟨i.1, hteq.symm ▸ i.2, congrArg Fin.val hi⟩
  exact hvis hsr

/-- Under `BfsInv`, `bfsProgress ≤ 3 * n + m`. -/
theorem BfsInv.progress_le {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem) :
    bfsProgress n offBase inPartBase outBase mem ≤ 3 * n + m := by
  rw [bfsProgress_eq]
  have h1 : mem (outBase + 5 * n) ≤ n := hinv.scan_le
  have h2 : mem (outBase + 5 * n + 1) ≤ n := hinv.head_le.trans hinv.tail_le
  have h3 : (poppedVerts n inPartBase outBase mem).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h4 : ∑ u ∈ poppedVerts n inPartBase outBase mem,
      (mem (offBase + u.1 + 1) - mem (offBase + u.1)) ≤ m := by
    calc ∑ u ∈ poppedVerts n inPartBase outBase mem,
          (mem (offBase + u.1 + 1) - mem (offBase + u.1))
        ≤ ∑ u : Fin n, (mem (offBase + u.1 + 1) - mem (offBase + u.1)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = m := sum_csr_deg_eq (hinv.csr hdisj hcsr)
  omega

private theorem BfsInv.popped_deg_ge_rem {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem) :
    mem (outBase + 5 * n + 6) - mem (outBase + 5 * n + 5) ≤
      ∑ u ∈ poppedVerts n inPartBase outBase mem,
        (mem (offBase + u.1 + 1) - mem (offBase + u.1)) := by
  by_cases he : mem (outBase + 5 * n + 5) < mem (outBase + 5 * n + 6)
  · obtain ⟨hu, _, hlo, hhi, hpop⟩ := hinv.eSlice he
    have hle : mem (outBase + 5 * n + 6) - mem (outBase + 5 * n + 5) ≤
        mem (offBase + mem (outBase + 5 * n + 7) + 1) -
          mem (offBase + mem (outBase + 5 * n + 7)) := by omega
    exact hle.trans (Finset.single_le_sum (f := fun u : Fin n ↦
      mem (offBase + u.1 + 1) - mem (offBase + u.1)) (fun _ _ ↦ Nat.zero_le _) hpop)
  · have hz : mem (outBase + 5 * n + 6) - mem (outBase + 5 * n + 5) = 0 := by omega
    rw [hz]; exact Nat.zero_le _

/-- Every vertex whose `superRoot` is nonzero and distinct from `curRoot + 1` is already in
`poppedVerts` (since all earlier components were completely drained before starting `curRoot`). -/
private theorem BfsInv.other_comp_popped {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem mem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem)
    {v : Fin n} (hvis : mem (outBase + n + (rootIn v).1) ≠ 0)
    (hne : mem (outBase + n + (rootIn v).1) ≠ mem (outBase + 5 * n + 8) + 1) :
    v ∈ poppedVerts n inPartBase outBase mem := by
  have hp := hinv.part hdisj hpart
  obtain ⟨i, hi_tail, hi_eq⟩ := (hinv.vis_iff_queue (rootIn v)).mp hvis
  have hi_head : i < mem (outBase + 5 * n + 1) := by
    by_contra hge
    have hq := hinv.queue_curRoot i (by omega) hi_tail
    rw [hi_eq] at hq
    exact hne hq
  rw [mem_poppedVerts_iff]
  refine ⟨⟨i, hi_head, hi_eq.trans (hp.root_eq v).symm⟩, fun j hj1 hj2 heq ↦ ?_⟩
  have hvlt : mem (outBase + 5 * n + 3) < mem (outBase + 5 * n + 4) := by omega
  obtain ⟨hhead1, hvs, hve, hsr_act⟩ := hinv.vSlice hvlt
  have hj_n : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
  have hact_lt : mem (outBase + 5 * n + 1) - 1 < mem (outBase + 5 * n + 2) := by
    have := hinv.head_le; omega
  let rAct : Fin n := ⟨mem (outBase + 2 * n + (mem (outBase + 5 * n + 1) - 1)),
    hinv.queue_lt _ hact_lt⟩
  have hrAct_idem : rootIn rAct = rAct := hinv.queue_root _ hact_lt
  have hv_in_slice : rootIn ⟨mem (inPartBase + n + j), hp.verts_lt j hj_n⟩ = rAct :=
    (hp.slice_iff rAct hrAct_idem j hj_n).mp ⟨hvs.trans hj1, hve ▸ hj2⟩
  have hfin : (⟨mem (inPartBase + n + j), hp.verts_lt j hj_n⟩ : Fin n) = v := Fin.ext heq
  rw [hfin] at hv_in_slice
  rw [hv_in_slice] at hne
  exact hne hsr_act

/-! ### Helper for extending `edgeArrayGraph` by one fresh edge -/

/-- Congruence of `edgeArrayGraph` under memory agreement on `[0, L)`. -/
theorem edgeArrayGraph_congr {n L eU eV : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ e < L, mem₁ (eU + e) = mem₂ (eU + e) ∧ mem₁ (eV + e) = mem₂ (eV + e)) :
    edgeArrayGraph n L eU eV mem₁ = edgeArrayGraph n L eU eV mem₂ := by
  ext u v
  simp only [edgeArrayGraph_adj_iff]
  constructor
  · rintro ⟨hne, e, he, hdir⟩
    obtain ⟨h1, h2⟩ := h e he
    exact ⟨hne, e, he, by rwa [← h1, ← h2]⟩
  · rintro ⟨hne, e, he, hdir⟩
    obtain ⟨h1, h2⟩ := h e he
    exact ⟨hne, e, he, by rwa [h1, h2]⟩

private theorem edgeArrayGraph_succ_eq_sup {n L eU eV : ℕ} {mem₁ mem₂ : ℕ → ℕ} {u v : Fin n}
    (hne : u ≠ v)
    (hold : ∀ e < L, mem₂ (eU + e) = mem₁ (eU + e) ∧ mem₂ (eV + e) = mem₁ (eV + e))
    (hnewU : mem₂ (eU + L) = u.1) (hnewV : mem₂ (eV + L) = v.1) :
    edgeArrayGraph n (L + 1) eU eV mem₂ =
      edgeArrayGraph n L eU eV mem₁ ⊔ SimpleGraph.edge u v := by
  ext a b
  rw [edgeArrayGraph_adj_iff, sup_adj, edgeArrayGraph_adj_iff, SimpleGraph.edge_adj]
  constructor
  · rintro ⟨hab, e, he, hdir⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
    · left
      obtain ⟨h1, h2⟩ := hold e hlt
      exact ⟨hab, e, hlt, by rwa [← h1, ← h2]⟩
    · right
      rw [hnewU, hnewV] at hdir
      refine ⟨?_, hab⟩
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
      · exact Or.inr ⟨Fin.ext h2.symm, Fin.ext h1.symm⟩
  · rintro (⟨hab, e, he, hdir⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · obtain ⟨h1, h2⟩ := hold e he
      exact ⟨hab, e, Nat.lt_succ_of_lt he, by rwa [h1, h2]⟩
    · exact ⟨hne, L, Nat.lt_succ_self _, Or.inl ⟨hnewU, hnewV⟩⟩
    · exact ⟨hne.symm, L, Nat.lt_succ_self _, Or.inr ⟨hnewU, hnewV⟩⟩

/-! ### Initialization of `BfsInv` -/

/-- Initial zeroed `superRoot` and scalar cells satisfy `BfsInv`. -/
theorem bfsInv_init {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n}
    (hF_acyc : F_in.IsAcyclic)
    {baseMem mem : ℕ → ℕ}
    (hpres : ∀ a, a < outBase ∨ outBase + 5 * n + 10 ≤ a → mem a = baseMem a)
    (hsr0 : ∀ r < n, mem (outBase + n + r) = 0)
    (hscal0 : ∀ j < 10, mem (outBase + 5 * n + j) = 0) :
    BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem mem := by
  have hs0 : mem (outBase + 5 * n) = 0 := by simpa only [Nat.add_zero] using hscal0 0 (by omega)
  have hs1 : mem (outBase + 5 * n + 1) = 0 := hscal0 1 (by omega)
  have hs2 : mem (outBase + 5 * n + 2) = 0 := hscal0 2 (by omega)
  have hs3 : mem (outBase + 5 * n + 3) = 0 := hscal0 3 (by omega)
  have hs4 : mem (outBase + 5 * n + 4) = 0 := hscal0 4 (by omega)
  have hs5 : mem (outBase + 5 * n + 5) = 0 := hscal0 5 (by omega)
  have hs6 : mem (outBase + 5 * n + 6) = 0 := hscal0 6 (by omega)
  have hs9 : mem (outBase + 5 * n + 9) = 0 := hscal0 9 (by omega)
  have hEbot : edgeArrayGraph n (mem (outBase + 5 * n + 9)) (outBase + 3 * n)
      (outBase + 4 * n) mem = ⊥ := by
    ext u v
    rw [edgeArrayGraph_adj_iff, hs9]
    simp
  exact
    { pres := hpres
      scan_le := by rw [hs0]; exact Nat.zero_le _
      head_le := by rw [hs1, hs2]
      tail_le := by rw [hs2]; exact Nat.zero_le _
      vPtr_le := by rw [hs3, hs4]
      vEnd_le := by rw [hs4]; exact Nat.zero_le _
      ePtr_le := by rw [hs5, hs6]
      eEnd_le := by rw [hs6]; exact Nat.zero_le _
      edgeCnt_le := by rw [hs9, hs2]
      queue_lt := fun i hi ↦ by rw [hs2] at hi; omega
      queue_root := fun i hi ↦ by rw [hs2] at hi; omega
      queue_inj := fun i₁ hi₁ ↦ by rw [hs2] at hi₁; omega
      vis_iff_queue := fun r ↦ by rw [hsr0 r.1 r.2, hs2]; simp
      sr_le := fun r ↦ by rw [hsr0 r.1 r.2]; exact Nat.zero_le _
      sr_pos_root := fun r c hc ↦ by rw [hsr0 r.1 r.2] at hc; omega
      curRoot_ok := fun h ↦ by rw [hs1, hs2, hs3, hs4, hs5, hs6] at h; omega
      queue_curRoot := fun i h1 h2 ↦ by rw [hs2] at h2; omega
      vSlice := fun h ↦ by rw [hs3, hs4] at h; omega
      eSlice := fun h ↦ by rw [hs5, hs6] at h; omega
      scan_vis := fun v hv ↦ by rw [hs0] at hv; omega
      edge_valid := fun e he ↦ by rw [hs9] at he; omega
      edge_sub_H := by rw [hEbot]; exact bot_le
      edge_disj := by rw [hEbot, edgeSet_bot]; exact disjoint_bot_right
      edge_card := by rw [hEbot, edgeSet_bot, Set.ncard_empty, hs9]
      acyc := by rw [hEbot, sup_bot_eq]; exact hF_acyc
      reach_to_sr := fun u c hc heq ↦ by rw [hsr0 (rootIn u).1 (rootIn u).2] at heq; omega
      edge_same_sr := fun e he ↦ by rw [hs9] at he; omega
      closed_H := fun u hu ↦ by
        rw [mem_poppedVerts_iff, hs1] at hu
        obtain ⟨⟨i, hi, _⟩, _⟩ := hu
        omega }

/-! ### Per-branch step preservation lemmas -/

/-- Branch 1 (scanning one adjacency entry) preserves `BfsInv` and increments `bfsProgress`. -/
theorem bfsInv_step_branch1 {n m offBase edgeBase inPartBase outBase : ℕ}
    {H F_in : SimpleGraph (Fin n)} {rootIn : Fin n → Fin n} {baseMem : ℕ → ℕ}
    (hdisj : BfsDisj n m offBase edgeBase inPartBase outBase)
    (hcsr : SymCSRAt n m H offBase edgeBase baseMem)
    (hpart : PartitionAt n inPartBase rootIn baseMem)
    (hF_reach : ∀ u v : Fin n, F_in.Reachable u v ↔ rootIn u = rootIn v)
    {st : Memory.State}
    (hinv : BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st.mem)
    (he_lt : st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6)) :
    let st' := (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()))
    st'.frontier = st.frontier ∧
      BfsInv n m offBase edgeBase inPartBase outBase H F_in rootIn baseMem st'.mem ∧
      bfsProgress n offBase inPartBase outBase st'.mem =
        bfsProgress n offBase inPartBase outBase st.mem + 1 := by
  have hc := hinv.csr hdisj hcsr
  have hp := hinv.part hdisj hpart
  have he_m : st.mem (outBase + 5 * n + 5) < m := lt_of_lt_of_le he_lt hinv.eEnd_le
  obtain ⟨hu_lt, hu_sr, he_lo, he_hi, hu_pop⟩ := hinv.eSlice he_lt
  let u₀ : Fin n := ⟨st.mem (outBase + 5 * n + 7), hu_lt⟩
  have hne_edge : edgeBase + st.mem (outBase + 5 * n + 5) ≠ outBase + 5 * n + 5 :=
    hdisj.edge_out_range he_m (by omega) (by omega)
  have hv_adj_ex := hc.mem_adj u₀ (st.mem (outBase + 5 * n + 5)) he_lo (he_hi ▸ he_lt)
  obtain ⟨hv_lt, huv_adj⟩ := hv_adj_ex
  let v₀ : Fin n := ⟨st.mem (edgeBase + st.mem (outBase + 5 * n + 5)), hv_lt⟩
  have hne_in : inPartBase + v₀.1 ≠ outBase + 5 * n + 5 :=
    hdisj.in_out_range (by omega) (by omega) (by omega)
  have hrv_eq : st.mem (inPartBase + v₀.1) = (rootIn v₀).1 := hp.root_eq v₀
  have hrv_lt : st.mem (inPartBase + v₀.1) < n := hrv_eq ▸ (rootIn v₀).2
  have hpop_deg := hinv.popped_deg_ge_rem
  by_cases hsr0 : st.mem (outBase + n + st.mem (inPartBase + v₀.1)) = 0
  · -- Unvisited component `rv = rootIn v₀`: emit cross edge `(u₀, v₀)`!
    have hsr0' : st.mem (outBase + n + (rootIn v₀).1) = 0 := hrv_eq ▸ hsr0
    obtain ⟨hcr_lt, hcr_idem, hcr_sr⟩ := hinv.curRoot_ok (Or.inr (Or.inr he_lt))
    have htail_lt : st.mem (outBase + 5 * n + 2) < n := hinv.tail_lt_of_unvisited hsr0'
    have hedgeCnt_lt : st.mem (outBase + 5 * n + 9) < n :=
      lt_of_le_of_lt hinv.edgeCnt_le htail_lt
    have hstep := shrunkBfsStep_branch1_unvisited (offBase := offBase) he_lt he_m hne_edge hv_lt
      hne_in hrv_lt hsr0 hcr_lt htail_lt hedgeCnt_lt hu_lt
    set ePtr := st.mem (outBase + 5 * n + 5)
    set rv := st.mem (inPartBase + v₀.1)
    set curRoot := st.mem (outBase + 5 * n + 8)
    set tail := st.mem (outBase + 5 * n + 2)
    set edgeCnt := st.mem (outBase + 5 * n + 9)
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update st.mem (outBase + 5 * n + 5) (ePtr + 1))
                  (outBase + n + rv) (curRoot + 1))
                (outBase + 2 * n + tail) rv)
              (outBase + 5 * n + 2) (tail + 1))
            (outBase + 3 * n + edgeCnt) u₀.1)
          (outBase + 4 * n + edgeCnt) v₀.1)
        (outBase + 5 * n + 9) (edgeCnt + 1)
    have hst' : (Memory.spec 0).clientState st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
        ⟨mem', st.frontier⟩ := hstep
    rw [hst']; dsimp only
    -- Helper lookup lemmas on `mem'`.
    have h_pres : ∀ a, a < outBase ∨ outBase + 5 * n + 10 ≤ a → mem' a = baseMem a := by
      intro a ha
      have hna : ∀ b, outBase ≤ b → b < outBase + 5 * n + 10 → a ≠ b :=
        fun _ _ _ ↦ by rcases ha with h | h <;> omega
      dsimp only [mem']
      rw [Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)),
        Function.update_of_ne (hna _ (by omega) (by omega)), hinv.pres a ha]
    have h_other : ∀ a, a ≠ outBase + 5 * n + 5 → a ≠ outBase + n + rv →
        a ≠ outBase + 2 * n + tail → a ≠ outBase + 5 * n + 2 → a ≠ outBase + 3 * n + edgeCnt →
        a ≠ outBase + 4 * n + edgeCnt → a ≠ outBase + 5 * n + 9 → mem' a = st.mem a := by
      intro a h1 h2 h3 h4 h5 h6 h7
      dsimp only [mem']
      rw [Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h5,
        Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
        Function.update_of_ne h1]
    have h_scan : mem' (outBase + 5 * n) = st.mem (outBase + 5 * n) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_head : mem' (outBase + 5 * n + 1) = st.mem (outBase + 5 * n + 1) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_tail : mem' (outBase + 5 * n + 2) = tail + 1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    have h_vPtr : mem' (outBase + 5 * n + 3) = st.mem (outBase + 5 * n + 3) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_vEnd : mem' (outBase + 5 * n + 4) = st.mem (outBase + 5 * n + 4) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_ePtr : mem' (outBase + 5 * n + 5) = ePtr + 1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h_eEnd : mem' (outBase + 5 * n + 6) = st.mem (outBase + 5 * n + 6) :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_curU : mem' (outBase + 5 * n + 7) = u₀.1 :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_curRoot : mem' (outBase + 5 * n + 8) = curRoot :=
      h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h_edgeCnt : mem' (outBase + 5 * n + 9) = edgeCnt + 1 := by
      dsimp only [mem']; exact Function.update_self _ _ _
    have h_sr_self : mem' (outBase + n + rv) = curRoot + 1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    have h_sr_other : ∀ r < n, r ≠ rv → mem' (outBase + n + r) = st.mem (outBase + n + r) :=
      fun r hr hne ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    have h_q_self : mem' (outBase + 2 * n + tail) = rv := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h_q_other : ∀ i < tail, mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
      fun i hi ↦ h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    have h_eU_self : mem' (outBase + 3 * n + edgeCnt) = u₀.1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have h_eV_self : mem' (outBase + 4 * n + edgeCnt) = v₀.1 := by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_self]
    have h_e_old : ∀ e < edgeCnt,
        mem' (outBase + 3 * n + e) = st.mem (outBase + 3 * n + e) ∧
        mem' (outBase + 4 * n + e) = st.mem (outBase + 4 * n + e) := fun e he ↦
      ⟨h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
       h_other _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have hrv_lt' : rv < n := hrv_lt
    have htail_lt' : tail < n := htail_lt
    have hedgeCnt_lt' : edgeCnt < n := hedgeCnt_lt
    have h_in_eq : ∀ k < 4 * n, mem' (inPartBase + k) = st.mem (inPartBase + k) := by
      intro k hk; apply h_other <;> exact hdisj.in_out_range hk (by omega) (by omega)
    have h_off_eq : ∀ k ≤ n, mem' (offBase + k) = st.mem (offBase + k) := by
      intro k hk; apply h_other <;> exact hdisj.off_out_range hk (by omega) (by omega)
    have h_edge_eq : ∀ j < m, mem' (edgeBase + j) = st.mem (edgeBase + j) := by
      intro j hj; apply h_other <;> exact hdisj.edge_out_range hj (by omega) (by omega)
    -- Key graph-theoretic facts for the new cross edge `(u₀, v₀)`.
    have hnot_reach : ¬(F_in ⊔ edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n)
        st.mem).Reachable u₀ v₀ := by
      intro hr
      have hsr_eq := hinv.sr_eq_of_reachable hF_reach hr
      rw [hu_sr, hsr0'] at hsr_eq
      omega
    have huv_ne : u₀ ≠ v₀ := fun h ↦ hnot_reach (h ▸ Reachable.refl u₀)
    have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        mem' =
        edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n) st.mem ⊔
          SimpleGraph.edge u₀ v₀ := by
      rw [h_edgeCnt]
      exact edgeArrayGraph_succ_eq_sup huv_ne h_e_old h_eU_self h_eV_self
    have hpop_eq :
        poppedVerts n inPartBase outBase mem' = poppedVerts n inPartBase outBase st.mem := by
      ext x
      simp only [mem_poppedVerts_iff, h_head, h_vPtr, h_vEnd]
      have hix : mem' (inPartBase + x.1) = st.mem (inPartBase + x.1) := h_in_eq x.1 (by omega)
      rw [hix]
      constructor
      · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
        have hilt : i < tail := lt_of_lt_of_le hi hinv.head_le
        rw [h_q_other i hilt] at hqi
        refine ⟨⟨i, hi, hqi⟩, fun j hj1 hj2 ↦ ?_⟩
        have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
        have hxj := hnv j hj1 hj2
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc] at hxj
        exact hxj
      · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
        have hilt : i < tail := lt_of_lt_of_le hi hinv.head_le
        refine ⟨⟨i, hi, by rw [h_q_other i hilt]; exact hqi⟩, fun j hj1 hj2 ↦ ?_⟩
        have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc]
        exact hnv j hj1 hj2
    have hrv_ne_cr : rv ≠ curRoot := by
      intro h; rw [h, hcr_sr] at hsr0; omega
    have hrv_not_in_q : ∀ i < tail, st.mem (outBase + 2 * n + i) ≠ rv := fun i hi heq ↦ by
      have hvis := (hinv.vis_iff_queue (rootIn v₀)).mpr ⟨i, hi, heq.trans hrv_eq⟩
      exact hvis hsr0'
    refine ⟨rfl, ?_, ?_⟩
    · exact
        { pres := h_pres
          scan_le := by rw [h_scan]; exact hinv.scan_le
          head_le := by rw [h_head, h_tail]; have := hinv.head_le; omega
          tail_le := by rw [h_tail]; omega
          vPtr_le := by rw [h_vPtr, h_vEnd]; exact hinv.vPtr_le
          vEnd_le := by rw [h_vEnd]; exact hinv.vEnd_le
          ePtr_le := by rw [h_ePtr, h_eEnd]; omega
          eEnd_le := by rw [h_eEnd]; exact hinv.eEnd_le
          edgeCnt_le := by rw [h_edgeCnt, h_tail]; have := hinv.edgeCnt_le; omega
          queue_lt := fun i hi ↦ by
            rw [h_tail] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [h_q_other i hlt]; exact hinv.queue_lt i hlt
            · rw [h_q_self]; exact hrv_lt
          queue_root := fun i hi ↦ by
            have hi' : i < tail + 1 := h_tail ▸ hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
            · have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
                  ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hlt⟩ :=
                fun _ ↦ Fin.ext (h_q_other i hlt)
              rw [hfin]; exact hinv.queue_root i hlt
            · have hfin : ∀ h, (⟨mem' (outBase + 2 * n + tail), h⟩ : Fin n) = rootIn v₀ :=
                fun _ ↦ Fin.ext (h_q_self.trans hrv_eq)
              rw [hfin]; exact hp.root_idem v₀
          queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            rw [h_tail] at hi₁ hi₂
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with h1 | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi₂ with h2 | rfl
            · rw [h_q_other i₁ h1, h_q_other i₂ h2] at heq
              exact hinv.queue_inj i₁ h1 i₂ h2 heq
            · rw [h_q_other i₁ h1, h_q_self] at heq
              exact (hrv_not_in_q i₁ h1 heq).elim
            · rw [h_q_self, h_q_other i₂ h2] at heq
              exact (hrv_not_in_q i₂ h2 heq.symm).elim
            · rfl
          vis_iff_queue := fun r ↦ by
            rw [h_tail]
            by_cases hr : r.1 = rv
            · rw [hr, h_sr_self]
              exact ⟨fun _ ↦ ⟨tail, Nat.lt_succ_self _, h_q_self⟩, fun _ ↦ Nat.succ_ne_zero _⟩
            · rw [h_sr_other r.1 r.2 hr, hinv.vis_iff_queue r]
              constructor
              · rintro ⟨i, hi, hqi⟩
                exact ⟨i, Nat.lt_succ_of_lt hi, (h_q_other i hi).trans hqi⟩
              · rintro ⟨i, hi, hqi⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact ⟨i, hlt, (h_q_other i hlt).symm.trans hqi⟩
                · rw [h_q_self] at hqi; exact (hr hqi.symm).elim
          sr_le := fun r ↦ by
            by_cases hr : r.1 = rv
            · rw [hr, h_sr_self]; omega
            · rw [h_sr_other r.1 r.2 hr]; exact hinv.sr_le r
          sr_pos_root := fun r c hc ↦ by
            by_cases hr : r.1 = rv
            · rw [hr, h_sr_self] at hc
              have hceq : c = curRoot := by omega
              subst hceq
              refine ⟨hcr_lt, hcr_idem, ?_⟩
              rw [h_sr_other curRoot hcr_lt hrv_ne_cr.symm]; exact hcr_sr
            · rw [h_sr_other r.1 r.2 hr] at hc
              obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root r c hc
              have hc_ne : c ≠ rv := fun h ↦ by rw [h, hsr0] at hc_sr; omega
              exact ⟨hc_lt, hc_idem, by rw [h_sr_other c hc_lt hc_ne]; exact hc_sr⟩
          curRoot_ok := fun _ ↦ by
            rw [h_curRoot]
            refine ⟨hcr_lt, hcr_idem, ?_⟩
            rw [h_sr_other curRoot hcr_lt hrv_ne_cr.symm]; exact hcr_sr
          queue_curRoot := fun i hi1 hi2 ↦ by
            rw [h_head] at hi1; rw [h_tail] at hi2; rw [h_curRoot]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | rfl
            · rw [h_q_other i hlt]
              have hlt_n := hinv.queue_lt i hlt
              rw [h_sr_other _ hlt_n (hrv_not_in_q i hlt)]
              exact hinv.queue_curRoot i hi1 hlt
            · rw [h_q_self, h_sr_self]
          vSlice := fun hvlt' ↦ by
            rw [h_vPtr, h_vEnd] at hvlt' ⊢
            rw [h_head, h_curRoot]
            obtain ⟨hh1, h1, h2, h3⟩ := hinv.vSlice hvlt'
            have hact_lt : st.mem (outBase + 5 * n + 1) - 1 < tail := by
              have := hinv.head_le; omega
            rw [h_q_other _ hact_lt]
            have hr_lt := hinv.queue_lt _ hact_lt
            refine ⟨hh1, ?_, ?_, ?_⟩
            · rw [Nat.add_assoc, h_in_eq (2 * n + _) (by omega), ← Nat.add_assoc]; exact h1
            · conv_rhs => rw [Nat.add_assoc, h_in_eq (3 * n + _) (by omega), ← Nat.add_assoc]
              exact h2
            · rw [h_sr_other _ hr_lt (hrv_not_in_q _ hact_lt)]; exact h3
          eSlice := fun helt' ↦ by
            rw [h_ePtr, h_eEnd] at helt' ⊢
            rw [h_curU, h_curRoot, hpop_eq]
            refine ⟨hu_lt, ?_, ?_, ?_, hu_pop⟩
            · have hne_u : (rootIn u₀).1 ≠ rv := fun h ↦ by
                rw [h, hsr0] at hu_sr; omega
              rw [h_sr_other (rootIn u₀).1 (rootIn u₀).2 hne_u]; exact hu_sr
            · rw [h_off_eq u₀.1 (by omega)]; exact le_trans he_lo (Nat.le_succ _)
            · conv_rhs => rw [Nat.add_assoc, h_off_eq (u₀.1 + 1) (by omega), ← Nat.add_assoc]
              exact he_hi
          scan_vis := fun v hv ↦ by
            rw [h_scan] at hv
            have hvis := hinv.scan_vis v hv
            by_cases hr : (rootIn v).1 = rv
            · rw [hr, h_sr_self]; exact Nat.succ_ne_zero _
            · rw [h_sr_other (rootIn v).1 (rootIn v).2 hr]; exact hvis
          edge_valid := fun e he ↦ by
            rw [h_edgeCnt] at he
            rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
            · obtain ⟨h1, h2⟩ := h_e_old e hlt
              rw [h1, h2]; exact hinv.edge_valid e hlt
            · rw [h_eU_self, h_eV_self]
              exact ⟨u₀.2, v₀.2, Fin.val_ne_of_ne huv_ne⟩
          edge_sub_H := by
            rw [hE_eq]
            refine sup_le hinv.edge_sub_H ?_
            intro a b hab
            rw [SimpleGraph.edge_adj] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv_adj
            · exact huv_adj.symm
          edge_disj := by
            rw [hE_eq, edgeSet_sup, Set.disjoint_union_right]
            refine ⟨hinv.edge_disj, ?_⟩
            rw [Set.disjoint_right]
            intro e he heF
            rw [SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff] at he
            rw [he.1] at heF
            exact hnot_reach ((F_in.mem_edgeSet.mp heF).reachable.mono le_sup_left)
          edge_card := by
            have hedgeSet : (SimpleGraph.edge u₀ v₀).edgeSet = {s(u₀, v₀)} := by
              ext e
              simp only [SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff,
                and_iff_left_iff_imp]
              rintro rfl
              change ¬s(u₀, v₀).IsDiag
              simpa using huv_ne
            rw [hE_eq, h_edgeCnt, edgeSet_sup, hedgeSet, Set.union_singleton]
            have hnm : s(u₀, v₀) ∉
                (edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n) st.mem).edgeSet :=
              fun hm ↦ hnot_reach
                (((edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n)
                  st.mem).mem_edgeSet.mp hm).reachable.mono le_sup_right)
            rw [Set.ncard_insert_of_notMem hnm (Set.toFinite _), hinv.edge_card]
          acyc := by
            rw [hE_eq, ← sup_assoc]
            exact hinv.acyc.sup_edge_of_not_reachable hnot_reach
          reach_to_sr := fun u c hc hsr_u ↦ by
            rw [hE_eq, ← sup_assoc]
            by_cases hr : (rootIn u).1 = rv
            · rw [hr, h_sr_self] at hsr_u
              have hceq : c = curRoot := by omega
              subst hceq
              have h1 : F_in.Reachable u v₀ :=
                (hF_reach u v₀).mpr (Fin.ext (hr.trans hrv_eq))
              have h2 : (F_in ⊔ edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n)
                  st.mem ⊔ SimpleGraph.edge u₀ v₀).Reachable u v₀ :=
                h1.mono (le_sup_left.trans le_sup_left)
              have h3 : (F_in ⊔ edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n)
                  st.mem ⊔ SimpleGraph.edge u₀ v₀).Reachable v₀ u₀ :=
                (Adj.reachable (by
                  rw [sup_adj]; right; rw [SimpleGraph.edge_adj]
                  exact ⟨Or.inr ⟨rfl, rfl⟩, huv_ne.symm⟩))
              have h4 : (F_in ⊔ edgeArrayGraph n edgeCnt (outBase + 3 * n) (outBase + 4 * n)
                  st.mem ⊔ SimpleGraph.edge u₀ v₀).Reachable u₀ ⟨curRoot, hc⟩ :=
                (hinv.reach_to_sr u₀ curRoot hc hu_sr).mono le_sup_left
              exact (h2.trans h3).trans h4
            · rw [h_sr_other (rootIn u).1 (rootIn u).2 hr] at hsr_u
              exact (hinv.reach_to_sr u c hc hsr_u).mono le_sup_left
          edge_same_sr := fun e he hu' hv' ↦ by
            rw [h_edgeCnt] at he
            rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
            · obtain ⟨h1, h2⟩ := h_e_old e hlt
              have hu_old : st.mem (outBase + 3 * n + e) < n := h1 ▸ hu'
              have hv_old : st.mem (outBase + 4 * n + e) < n := h2 ▸ hv'
              obtain ⟨hpos, heq_sr⟩ := hinv.edge_same_sr e hlt hu_old hv_old
              have hfu : (⟨mem' (outBase + 3 * n + e), hu'⟩ : Fin n) =
                  ⟨st.mem (outBase + 3 * n + e), hu_old⟩ := Fin.ext h1
              have hfv : (⟨mem' (outBase + 4 * n + e), hv'⟩ : Fin n) =
                  ⟨st.mem (outBase + 4 * n + e), hv_old⟩ := Fin.ext h2
              rw [hfu, hfv]
              have hne1 : (rootIn ⟨st.mem (outBase + 3 * n + e), hu_old⟩).1 ≠ rv := fun h ↦ by
                rw [h, hsr0] at hpos; exact hpos rfl
              have hne2 : (rootIn ⟨st.mem (outBase + 4 * n + e), hv_old⟩).1 ≠ rv := fun h ↦ by
                rw [h, hsr0] at heq_sr; exact hpos heq_sr
              rw [h_sr_other _ (rootIn _).2 hne1, h_sr_other _ (rootIn _).2 hne2]
              exact ⟨hpos, heq_sr⟩
            · have hfu : (⟨mem' (outBase + 3 * n + edgeCnt), hu'⟩ : Fin n) = u₀ :=
                Fin.ext h_eU_self
              have hfv : (⟨mem' (outBase + 4 * n + edgeCnt), hv'⟩ : Fin n) = v₀ :=
                Fin.ext h_eV_self
              rw [hfu, hfv]
              have hne_u : (rootIn u₀).1 ≠ rv := fun h ↦ by rw [h, hsr0] at hu_sr; omega
              rw [h_sr_other (rootIn u₀).1 (rootIn u₀).2 hne_u, hu_sr, ← hrv_eq, h_sr_self]
              exact ⟨Nat.succ_ne_zero _, rfl⟩
          closed_H := fun u hu j hj1 hj2 hv' ↦ by
            rw [hpop_eq] at hu
            rw [h_off_eq u.1 (by omega)] at hj1
            rw [h_ePtr, h_eEnd, h_curU] at hj2
            have hj_m : j < m := by
              have hle_end : j < st.mem (offBase + u.1 + 1) := by
                split_ifs at hj2 with hcond
                · have hu_eq : u = u₀ := Fin.ext hcond.2
                  rw [hu_eq, ← he_hi]; omega
                · rwa [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc] at hj2
              exact lt_of_lt_of_le hle_end (by
                rw [Nat.add_assoc]; exact hc.off_le (u.1 + 1) (by omega))
            have hjeq := h_edge_eq j hj_m
            have hv_old : st.mem (edgeBase + j) < n := hjeq ▸ hv'
            have hfv : (⟨mem' (edgeBase + j), hv'⟩ : Fin n) = ⟨st.mem (edgeBase + j), hv_old⟩ :=
              Fin.ext hjeq
            rw [hfv]
            by_cases hju : u.1 = u₀.1 ∧ j = ePtr
            · have hu_eq : u = u₀ := Fin.ext hju.1
              subst hu_eq
              have hfv' : (⟨st.mem (edgeBase + j), hv_old⟩ : Fin n) = v₀ :=
                Fin.ext (congrArg (fun t ↦ st.mem (edgeBase + t)) hju.2)
              rw [hfv']
              have hne_u : (rootIn u₀).1 ≠ rv := fun h ↦ by rw [h, hsr0] at hu_sr; omega
              rw [← hrv_eq, h_sr_self, h_sr_other (rootIn u₀).1 (rootIn u₀).2 hne_u, hu_sr]
            · have hj2_old : j < (if ePtr < st.mem (outBase + 5 * n + 6) ∧ u.1 = u₀.1 then ePtr
                  else st.mem (offBase + u.1 + 1)) := by
                by_cases hu_eq : u.1 = u₀.1
                · simp only [he_lt, hu_eq, and_self, ↓reduceIte]
                  split_ifs at hj2 with hcond
                  · omega
                  · rw [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc] at hj2
                    have heq_end : st.mem (offBase + u.1 + 1) = st.mem (outBase + 5 * n + 6) := by
                      rw [hu_eq]; exact he_hi.symm
                    omega
                · simp only [hu_eq, and_false, ↓reduceIte] at hj2 ⊢
                  rwa [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc] at hj2
              dsimp only [ePtr, u₀] at hj2_old
              have hold_eq := hinv.closed_H u hu j hj1 hj2_old hv_old
              have hu_vis : st.mem (outBase + n + (rootIn u).1) ≠ 0 := by
                rw [mem_poppedVerts_iff] at hu
                obtain ⟨⟨i, hi, hqi⟩, _⟩ := hu
                exact (hinv.vis_iff_queue (rootIn u)).mpr
                  ⟨i, lt_of_lt_of_le hi hinv.head_le, hqi.trans (hp.root_eq u)⟩
              have hne1 : (rootIn u).1 ≠ rv := fun h ↦ by rw [h, hsr0] at hu_vis; exact hu_vis rfl
              have hne2 : (rootIn ⟨st.mem (edgeBase + j), hv_old⟩).1 ≠ rv := fun h ↦ by
                rw [h, hsr0] at hold_eq; exact hu_vis hold_eq.symm
              rw [h_sr_other _ (rootIn _).2 hne2, h_sr_other _ (rootIn _).2 hne1, hold_eq] }
    · rw [bfsProgress_eq, bfsProgress_eq, h_scan, h_head, h_ePtr, h_eEnd, hpop_eq]
      have hsum_eq : ∑ u ∈ poppedVerts n inPartBase outBase st.mem,
          (mem' (offBase + u.1 + 1) - mem' (offBase + u.1)) =
          ∑ u ∈ poppedVerts n inPartBase outBase st.mem,
            (st.mem (offBase + u.1 + 1) - st.mem (offBase + u.1)) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc,
            h_off_eq u.1 (by omega)]
      rw [hsum_eq]; omega
  · -- Already-visited target component `rv = rootIn v₀`: ONLY `ePtr` advances!
    have hsr_ne' : st.mem (outBase + n + (rootIn v₀).1) ≠ 0 := hrv_eq ▸ hsr0
    have hstep := shrunkBfsStep_branch1_visited (offBase := offBase) he_lt he_m hne_edge hv_lt
      hne_in hrv_lt hsr0
    set ePtr := st.mem (outBase + 5 * n + 5)
    let mem' := Function.update st.mem (outBase + 5 * n + 5) (ePtr + 1)
    have hst' : (Memory.spec 0).clientState st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
        ⟨mem', st.frontier⟩ := hstep
    rw [hst']; dsimp only
    have h_other : ∀ a, a ≠ outBase + 5 * n + 5 → mem' a = st.mem a :=
      fun a ha ↦ Function.update_of_ne ha _ _
    have h_scan : mem' (outBase + 5 * n) = st.mem (outBase + 5 * n) := h_other _ (by omega)
    have h_head : mem' (outBase + 5 * n + 1) = st.mem (outBase + 5 * n + 1) := h_other _ (by omega)
    have h_tail : mem' (outBase + 5 * n + 2) = st.mem (outBase + 5 * n + 2) := h_other _ (by omega)
    have h_vPtr : mem' (outBase + 5 * n + 3) = st.mem (outBase + 5 * n + 3) := h_other _ (by omega)
    have h_vEnd : mem' (outBase + 5 * n + 4) = st.mem (outBase + 5 * n + 4) := h_other _ (by omega)
    have h_ePtr : mem' (outBase + 5 * n + 5) = ePtr + 1 := Function.update_self _ _ _
    have h_eEnd : mem' (outBase + 5 * n + 6) = st.mem (outBase + 5 * n + 6) := h_other _ (by omega)
    have h_curU : mem' (outBase + 5 * n + 7) = u₀.1 := h_other _ (by omega)
    have h_curRoot : mem' (outBase + 5 * n + 8) = st.mem (outBase + 5 * n + 8) :=
      h_other _ (by omega)
    have h_edgeCnt : mem' (outBase + 5 * n + 9) = st.mem (outBase + 5 * n + 9) :=
      h_other _ (by omega)
    have h_sr : ∀ x < n, mem' (outBase + n + x) = st.mem (outBase + n + x) :=
      fun _ _ ↦ h_other _ (by omega)
    have h_q : ∀ i < n, mem' (outBase + 2 * n + i) = st.mem (outBase + 2 * n + i) :=
      fun _ _ ↦ h_other _ (by omega)
    have h_in_eq : ∀ k < 4 * n, mem' (inPartBase + k) = st.mem (inPartBase + k) := fun k hk ↦
      h_other _ (hdisj.in_out_range hk (by omega) (by omega))
    have h_off_eq : ∀ k ≤ n, mem' (offBase + k) = st.mem (offBase + k) := fun k hk ↦
      h_other _ (hdisj.off_out_range hk (by omega) (by omega))
    have h_edge_eq : ∀ j < m, mem' (edgeBase + j) = st.mem (edgeBase + j) := fun j hj ↦
      h_other _ (hdisj.edge_out_range hj (by omega) (by omega))
    have hpop_eq :
        poppedVerts n inPartBase outBase mem' = poppedVerts n inPartBase outBase st.mem := by
      ext x
      simp only [mem_poppedVerts_iff, h_other _ (by omega : outBase + 5 * n + 1 ≠ _),
        h_other _ (by omega : outBase + 5 * n + 3 ≠ _),
        h_other _ (by omega : outBase + 5 * n + 4 ≠ _), h_in_eq x.1 (by omega)]
      constructor
      · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
        have hilt : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
        rw [h_other _ (by omega)] at hqi
        refine ⟨⟨i, hi, hqi⟩, fun j hj1 hj2 ↦ ?_⟩
        have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
        have hxj := hnv j hj1 hj2
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc] at hxj; exact hxj
      · rintro ⟨⟨i, hi, hqi⟩, hnv⟩
        have hilt : i < n := lt_of_lt_of_le hi (hinv.head_le.trans hinv.tail_le)
        refine ⟨⟨i, hi, by rw [h_other _ (by omega)]; exact hqi⟩, fun j hj1 hj2 ↦ ?_⟩
        have hjn : j < n := lt_of_lt_of_le hj2 hinv.vEnd_le
        rw [Nat.add_assoc, h_in_eq (n + j) (by omega), ← Nat.add_assoc]
        exact hnv j hj1 hj2
    -- Crucial symmetry step: `v₀` MUST already have `superRoot = curRoot + 1`!
    have hv_sr_eq : st.mem (outBase + n + (rootIn v₀).1) = st.mem (outBase + 5 * n + 8) + 1 := by
      by_contra hne
      have hv_pop : v₀ ∈ poppedVerts n inPartBase outBase st.mem :=
        hinv.other_comp_popped hdisj hpart hsr_ne' hne
      have hv_ne_u : v₀.1 ≠ u₀.1 := fun h ↦ by
        have hv_eq : v₀ = u₀ := Fin.ext h
        rw [hv_eq, hu_sr] at hne; exact hne rfl
      obtain ⟨j, hj1, hj2, hj3⟩ := hc.adj_mem v₀ u₀ huv_adj.symm
      dsimp only [u₀] at hv_ne_u
      have hcl := hinv.closed_H v₀ hv_pop j hj1
        (by simp only [hv_ne_u, and_false, ↓reduceIte]; exact hj2)
        (by rw [hj3]; exact u₀.2)
      have hfu : (⟨st.mem (edgeBase + j), by rw [hj3]; exact u₀.2⟩ : Fin n) = u₀ := Fin.ext hj3
      rw [hfu, hu_sr] at hcl
      exact hne hcl.symm
    have hE_eq : edgeArrayGraph n (mem' (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
        mem' =
        edgeArrayGraph n (st.mem (outBase + 5 * n + 9)) (outBase + 3 * n) (outBase + 4 * n)
          st.mem := by
      rw [h_other _ (by omega)]
      refine edgeArrayGraph_congr fun e he ↦ ?_
      have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
      exact ⟨h_other _ (by omega), h_other _ (by omega)⟩
    refine ⟨rfl, ?_, ?_⟩
    · exact
        { pres := fun a ha ↦ by
            rw [h_other a (by rcases ha with h | h <;> omega), hinv.pres a ha]
          scan_le := by rw [h_other _ (by omega)]; exact hinv.scan_le
          head_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.head_le
          tail_le := by rw [h_other _ (by omega)]; exact hinv.tail_le
          vPtr_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.vPtr_le
          vEnd_le := by rw [h_other _ (by omega)]; exact hinv.vEnd_le
          ePtr_le := by rw [h_ePtr, h_other _ (by omega)]; omega
          eEnd_le := by rw [h_other _ (by omega)]; exact hinv.eEnd_le
          edgeCnt_le := by rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.edgeCnt_le
          queue_lt := fun i hi ↦ by
            rw [h_other _ (by omega)] at hi
            have hi_n : i < n := lt_of_lt_of_le hi hinv.tail_le
            rw [h_other _ (by omega)]; exact hinv.queue_lt i hi
          queue_root := fun i hi ↦ by
            have hi' : i < st.mem (outBase + 5 * n + 2) := h_tail ▸ hi
            have hi_n : i < n := lt_of_lt_of_le hi' hinv.tail_le
            have hfin : ∀ h, (⟨mem' (outBase + 2 * n + i), h⟩ : Fin n) =
                ⟨st.mem (outBase + 2 * n + i), hinv.queue_lt i hi'⟩ :=
              fun _ ↦ Fin.ext (h_q i hi_n)
            rw [hfin]; exact hinv.queue_root i hi'
          queue_inj := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            rw [h_tail] at hi₁ hi₂
            have h1n : i₁ < n := lt_of_lt_of_le hi₁ hinv.tail_le
            have h2n : i₂ < n := lt_of_lt_of_le hi₂ hinv.tail_le
            rw [h_q i₁ h1n, h_q i₂ h2n] at heq
            exact hinv.queue_inj i₁ hi₁ i₂ hi₂ heq
          vis_iff_queue := fun r ↦ by
            rw [h_sr r.1 r.2, h_tail, hinv.vis_iff_queue r]
            constructor
            · rintro ⟨i, hi, hqi⟩
              have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
              exact ⟨i, hi, by rw [h_q i hin]; exact hqi⟩
            · rintro ⟨i, hi, hqi⟩
              have hin : i < n := lt_of_lt_of_le hi hinv.tail_le
              rw [h_q i hin] at hqi
              exact ⟨i, hi, hqi⟩
          sr_le := fun r ↦ by rw [h_sr r.1 r.2]; exact hinv.sr_le r
          sr_pos_root := fun r c hc ↦ by
            rw [h_sr r.1 r.2] at hc
            obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.sr_pos_root r c hc
            exact ⟨hc_lt, hc_idem, by rw [h_sr c hc_lt]; exact hc_sr⟩
          curRoot_ok := fun _ ↦ by
            rw [h_curRoot]
            obtain ⟨hc_lt, hc_idem, hc_sr⟩ := hinv.curRoot_ok (Or.inr (Or.inr he_lt))
            exact ⟨hc_lt, hc_idem, by rw [h_sr _ hc_lt]; exact hc_sr⟩
          queue_curRoot := fun i hi1 hi2 ↦ by
            rw [h_head] at hi1; rw [h_tail] at hi2
            have hi_n : i < n := lt_of_lt_of_le hi2 hinv.tail_le
            have hq_lt := hinv.queue_lt i hi2
            rw [h_q i hi_n, h_sr _ hq_lt, h_curRoot]
            exact hinv.queue_curRoot i hi1 hi2
          vSlice := fun hvlt' ↦ by
            rw [h_vPtr, h_vEnd] at hvlt' ⊢
            rw [h_head, h_curRoot]
            obtain ⟨hh1, h1, h2, h3⟩ := hinv.vSlice hvlt'
            have hact_lt : st.mem (outBase + 5 * n + 1) - 1 < st.mem (outBase + 5 * n + 2) := by
              have := hinv.head_le; omega
            have hact_n : st.mem (outBase + 5 * n + 1) - 1 < n :=
              lt_of_lt_of_le hact_lt hinv.tail_le
            rw [h_q _ hact_n]
            have hr_lt := hinv.queue_lt _ hact_lt
            refine ⟨hh1, ?_, ?_, ?_⟩
            · rw [Nat.add_assoc, h_in_eq (2 * n + _) (by omega), ← Nat.add_assoc]; exact h1
            · conv_rhs => rw [Nat.add_assoc, h_in_eq (3 * n + _) (by omega), ← Nat.add_assoc]
              exact h2
            · rw [h_sr _ hr_lt]; exact h3
          eSlice := fun helt' ↦ by
            rw [h_ePtr, h_eEnd] at helt' ⊢
            rw [h_curU, h_curRoot, hpop_eq]
            refine ⟨hu_lt, ?_, ?_, ?_, hu_pop⟩
            · rw [h_sr _ (rootIn u₀).2]; exact hu_sr
            · rw [h_off_eq u₀.1 (by omega)]; exact le_trans he_lo (Nat.le_succ _)
            · conv_rhs => rw [Nat.add_assoc, h_off_eq (u₀.1 + 1) (by omega), ← Nat.add_assoc]
              exact he_hi
          scan_vis := fun v hv ↦ by
            rw [h_scan] at hv; rw [h_sr _ (rootIn v).2]; exact hinv.scan_vis v hv
          edge_valid := fun e he ↦ by
            rw [h_edgeCnt] at he
            have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
            rw [h_other _ (by omega), h_other _ (by omega)]; exact hinv.edge_valid e he
          edge_sub_H := hE_eq ▸ hinv.edge_sub_H
          edge_disj := hE_eq ▸ hinv.edge_disj
          edge_card := by rw [hE_eq, h_edgeCnt]; exact hinv.edge_card
          acyc := hE_eq ▸ hinv.acyc
          reach_to_sr := fun u c hc hsr_u ↦ by
            rw [hE_eq]
            rw [h_sr _ (rootIn u).2] at hsr_u
            exact hinv.reach_to_sr u c hc hsr_u
          edge_same_sr := fun e he hu' hv' ↦ by
            rw [h_edgeCnt] at he
            have he_n : e < n := lt_of_lt_of_le he (hinv.edgeCnt_le.trans hinv.tail_le)
            have h1 := h_other (outBase + 3 * n + e) (by omega)
            have h2 := h_other (outBase + 4 * n + e) (by omega)
            have hu_old : st.mem (outBase + 3 * n + e) < n := h1 ▸ hu'
            have hv_old : st.mem (outBase + 4 * n + e) < n := h2 ▸ hv'
            have hfu : (⟨mem' (outBase + 3 * n + e), hu'⟩ : Fin n) =
                ⟨st.mem (outBase + 3 * n + e), hu_old⟩ := Fin.ext h1
            have hfv : (⟨mem' (outBase + 4 * n + e), hv'⟩ : Fin n) =
                ⟨st.mem (outBase + 4 * n + e), hv_old⟩ := Fin.ext h2
            rw [hfu, hfv, h_sr _ (rootIn _).2, h_sr _ (rootIn _).2]
            exact hinv.edge_same_sr e he hu_old hv_old
          closed_H := fun u hu j hj1 hj2 hv' ↦ by
            rw [hpop_eq] at hu
            rw [h_off_eq u.1 (by omega)] at hj1
            have h_off1 : mem' (offBase + u.1 + 1) = st.mem (offBase + u.1 + 1) := by
              rw [Nat.add_assoc]; exact h_off_eq (u.1 + 1) (by omega)
            rw [h_ePtr, h_eEnd, h_curU, h_off1] at hj2
            have hj_m : j < m := by
              have hle_end : j < st.mem (offBase + u.1 + 1) := by
                split_ifs at hj2 with hcond
                · have hu_eq : u = u₀ := Fin.ext hcond.2
                  rw [hu_eq, ← he_hi]; omega
                · exact hj2
              exact lt_of_lt_of_le hle_end (by
                rw [Nat.add_assoc]; exact hc.off_le (u.1 + 1) (by omega))
            have hjeq := h_edge_eq j hj_m
            have hv_old : st.mem (edgeBase + j) < n := hjeq ▸ hv'
            have hfv : (⟨mem' (edgeBase + j), hv'⟩ : Fin n) = ⟨st.mem (edgeBase + j), hv_old⟩ :=
              Fin.ext hjeq
            rw [hfv, h_sr _ (rootIn _).2, h_sr _ (rootIn _).2]
            by_cases hju : u.1 = u₀.1 ∧ j = ePtr
            · have hu_eq : u = u₀ := Fin.ext hju.1
              subst hu_eq
              have hfv' : (⟨st.mem (edgeBase + j), hv_old⟩ : Fin n) = v₀ :=
                Fin.ext (congrArg (fun t ↦ st.mem (edgeBase + t)) hju.2)
              rw [hfv', hv_sr_eq, hu_sr]
            · have hj2_old : j < (if ePtr < st.mem (outBase + 5 * n + 6) ∧ u.1 = u₀.1 then ePtr
                  else st.mem (offBase + u.1 + 1)) := by
                by_cases hu_eq : u.1 = u₀.1
                · simp only [he_lt, hu_eq, and_self, ↓reduceIte]
                  split_ifs at hj2 with hcond
                  · omega
                  · have heq_end : st.mem (offBase + u.1 + 1) = st.mem (outBase + 5 * n + 6) := by
                      rw [hu_eq]; exact he_hi.symm
                    omega
                · simp only [hu_eq, and_false, ↓reduceIte] at hj2 ⊢
                  exact hj2
              dsimp only [ePtr, u₀] at hj2_old
              exact hinv.closed_H u hu j hj1 hj2_old hv_old }
    · rw [bfsProgress_eq, bfsProgress_eq, h_scan, h_head, h_ePtr, h_eEnd, hpop_eq]
      have hsum_eq : ∑ u ∈ poppedVerts n inPartBase outBase st.mem,
          (mem' (offBase + u.1 + 1) - mem' (offBase + u.1)) =
          ∑ u ∈ poppedVerts n inPartBase outBase st.mem,
            (st.mem (offBase + u.1 + 1) - st.mem (offBase + u.1)) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [Nat.add_assoc, h_off_eq (u.1 + 1) (by omega), ← Nat.add_assoc,
            h_off_eq u.1 (by omega)]
      rw [hsum_eq]; omega

end Papers.arxiv_2401_07341

end
