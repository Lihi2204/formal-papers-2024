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

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Memory-Client Primitives for CSR Graphs and Vertex Partitions

This module provides the `O(n)` Word-RAM `Memory.Prog` building blocks used by our linear-time
node-shrinking BFS and `k`-red spanning tree algorithms:

* `SymCSRAt`: order-independent symmetric compressed-sparse-row (CSR) representation of a simple
  graph on `Fin n` in Word-RAM memory.
* `PartitionAt`: contiguous bucketed representation of an idempotent component-root partition
  `rootOf : Fin n → Fin n` (`root`, `verts`, `start`, `end`, each of length `n`), implementing
  the component lists of Section 3 (`main.tex:125-135`).
* `fillRange`, `copyRange`, `initDiscretePart`: `O(len)` range fill/copy and discrete partition
  initialization.
* `buildPartitionProg`: `O(n)` counting/bucket-sort construction of `PartitionAt` from an array
  of component roots.

Each primitive is certified with `Realizes .exact` (with zero local work), linear `memoryCost`,
`ValidHistory`, `PreservesAt`, and functional correctness.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Memory-layout predicates: `SymCSRAt` and `PartitionAt` -/

/-- Order-independent symmetric CSR adjacency-list representation of a simple graph `H` on
`Fin n` with `m` directed adjacency entries, stored with offsets `off[0..n]` at `offBase` and
targets `edge[0..m-1]` at `edgeBase`. -/
structure SymCSRAt (n m : ℕ) (H : SimpleGraph (Fin n)) (offBase edgeBase : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Initial offset is `0`. -/
  off_zero : mem offBase = 0
  /-- Final offset equals `m`. -/
  off_end : mem (offBase + n) = m
  /-- Offsets are monotone nondecreasing. -/
  off_mono : ∀ u < n, mem (offBase + u) ≤ mem (offBase + u + 1)
  /-- Every entry in vertex `u`'s slice is a valid neighbor of `u` in `H`. -/
  mem_adj : ∀ (u : Fin n) (j : ℕ),
    mem (offBase + u.1) ≤ j → j < mem (offBase + u.1 + 1) →
    ∃ hv : mem (edgeBase + j) < n, H.Adj u ⟨mem (edgeBase + j), hv⟩
  /-- Every edge `H.Adj u v` appears in vertex `u`'s slice. -/
  adj_mem : ∀ u v : Fin n, H.Adj u v →
    ∃ j, mem (offBase + u.1) ≤ j ∧ j < mem (offBase + u.1 + 1) ∧ mem (edgeBase + j) = v.1

/-- For a valid `SymCSRAt`, every offset `mem (offBase + u)` (`u ≤ n`) is bounded by `m`. -/
theorem SymCSRAt.off_le {n m : ℕ} {H : SimpleGraph (Fin n)} {offBase edgeBase : ℕ}
    {mem : ℕ → ℕ} (h : SymCSRAt n m H offBase edgeBase mem) :
    ∀ u ≤ n, mem (offBase + u) ≤ m := by
  intro u hu
  have hstep : ∀ d : ℕ, ∀ k : ℕ, k + d ≤ n → mem (offBase + k) ≤ mem (offBase + (k + d)) := by
    intro d
    induction d with
    | zero => intro k _; exact le_rfl
    | succ d ih =>
      intro k hk
      have h1 := h.off_mono k (by omega)
      have h2 := ih (k + 1) (by omega)
      have heq : k + 1 + d = k + (d + 1) := by omega
      rw [heq] at h2
      have h1' : mem (offBase + k) ≤ mem (offBase + (k + 1)) := by
        simpa only [Nat.add_assoc] using h1
      exact h1'.trans h2
  have := hstep (n - u) u (by omega)
  have heq : u + (n - u) = n := by omega
  rw [heq, h.off_end] at this
  exact this

/-- Bucketed component-partition layout of `Fin n` at `partBase` (`4 * n` words):
`root[v]` at `partBase + v`, `verts[j]` at `partBase + n + j`, `start[r]` at
`partBase + 2 * n + r`, and `end[r]` at `partBase + 3 * n + r`. -/
structure PartitionAt (n partBase : ℕ) (rootOf : Fin n → Fin n) (mem : ℕ → ℕ) : Prop where
  /-- `root[v]` stores `rootOf v`. -/
  root_eq : ∀ v : Fin n, mem (partBase + v.1) = (rootOf v).1
  /-- `rootOf` is idempotent (every component root is its own root). -/
  root_idem : ∀ v : Fin n, rootOf (rootOf v) = rootOf v
  /-- Every entry of `verts[0..n-1]` is a valid vertex `< n`. -/
  verts_lt : ∀ j < n, mem (partBase + n + j) < n
  /-- `verts[0..n-1]` has no duplicates (hence is a permutation of `Fin n`). -/
  verts_inj : ∀ j₁ < n, ∀ j₂ < n,
    mem (partBase + n + j₁) = mem (partBase + n + j₂) → j₁ = j₂
  /-- For every vertex `r`, `start[r] ≤ end[r]`. -/
  start_le_end : ∀ r : Fin n, mem (partBase + 2 * n + r.1) ≤ mem (partBase + 3 * n + r.1)
  /-- For every vertex `r`, `end[r] ≤ n`. -/
  end_le_n : ∀ r : Fin n, mem (partBase + 3 * n + r.1) ≤ n
  /-- For every root `r`, `[start[r], end[r])` indexes exactly the vertices with `rootOf v = r`. -/
  slice_iff : ∀ r : Fin n, rootOf r = r → ∀ j (hj : j < n),
    (mem (partBase + 2 * n + r.1) ≤ j ∧ j < mem (partBase + 3 * n + r.1)) ↔
      rootOf ⟨mem (partBase + n + j), verts_lt j hj⟩ = r

/-- Every vertex `v : Fin n` occurs at a unique index `j` in its root's slice
`[start[rootOf v], end[rootOf v])`. -/
theorem PartitionAt.exists_idx_in_slice {n partBase : ℕ} {rootOf : Fin n → Fin n}
    {mem : ℕ → ℕ} (h : PartitionAt n partBase rootOf mem) (v : Fin n) :
    ∃ j < n,
      mem (partBase + 2 * n + (rootOf v).1) ≤ j ∧
      j < mem (partBase + 3 * n + (rootOf v).1) ∧
      mem (partBase + n + j) = v.1 := by
  let f : Fin n → Fin n := fun j ↦ ⟨mem (partBase + n + j.1), h.verts_lt j.1 j.2⟩
  have hinj : Function.Injective f := fun j₁ j₂ heq ↦
    Fin.ext (h.verts_inj j₁.1 j₁.2 j₂.1 j₂.2 (congrArg Fin.val heq))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨j, hj⟩ := hsurj v
  have hval : mem (partBase + n + j.1) = v.1 := congrArg Fin.val hj
  have hslice := (h.slice_iff (rootOf v) (h.root_idem v) j.1 j.2).mpr (by
    change rootOf (f j) = rootOf v
    rw [hj])
  exact ⟨j.1, j.2, hslice.1, hslice.2, hval⟩

/-- The simple graph formed by an array of undirected edges `(edgeU[i], edgeV[i])` (`0 ≤ i < L`). -/
def edgeArrayGraph (n L edgeU edgeV : ℕ) (mem : ℕ → ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i < L,
    (mem (edgeU + i) = u.1 ∧ mem (edgeV + i) = v.1) ∨
    (mem (edgeU + i) = v.1 ∧ mem (edgeV + i) = u.1)
  symm := ⟨fun _ _ ⟨hne, i, hi, h⟩ ↦ ⟨hne.symm, i, hi, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `edgeArrayGraph`. -/
theorem edgeArrayGraph_adj_iff (n L edgeU edgeV : ℕ) (mem : ℕ → ℕ) (u v : Fin n) :
    (edgeArrayGraph n L edgeU edgeV mem).Adj u v ↔
      u ≠ v ∧ ∃ i < L,
        (mem (edgeU + i) = u.1 ∧ mem (edgeV + i) = v.1) ∨
        (mem (edgeU + i) = v.1 ∧ mem (edgeV + i) = u.1) := by
  rfl

/-! ### `fillRange` primitive -/

private def fillStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1.1 + d.2) d.1.2
  pure (d.2 + 1)

/-- Write `val` to the `len` consecutive addresses starting at `base` (`d = ((base, val), len)`). -/
def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ ↦ 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization of `fillRange` with zero local work. -/
theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ Fits w (d.1.1 + d.2)) (fun _ _ ↦ 0) := by
  unfold fillRange
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (idx : ℕ) _ ↦ idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, hfit⟩
  dsimp only [fillStep]
  rw [clientResult_bind_write, clientResult_pure]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- `fillRange` performs `len` memory writes. -/
theorem memoryCost_fillRange_le (base val len : ℕ) (s : Memory.State) :
    memoryCost (fillRange ((base, val), len)) s ≤ len := by
  unfold fillRange
  rw [memoryCost_bind']
  simp only [memoryCost_pure, add_zero]
  have hstep : ∀ a t, memoryCost (fillStep ((base, val), a)) t ≤ 1 := fun a t ↦ by
    unfold fillStep
    rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
  exact (memoryCost_iterate_le_of fillStep 1 (base, val) hstep len 0 s).trans (by omega)

/-- `ValidHistory` for `fillRange`. -/
theorem validHistory_fillRange {w base val len : ℕ} {s : Memory.State}
    (hfr : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRange ((base, val), len))) := by
  unfold fillRange
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  have hinv : ∀ k idx (t : Memory.State), idx + k = len → base + len ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate fillStep (base, val) k idx)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro idx t hsum hft
      change (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (fillStep ((base, val), idx) >>=
          iterate fillStep (base, val) k))
      refine validHistory_bind_step ?_ ?_
      · unfold fillStep
        dsimp only
        exact validHistory_write_bind (by omega) hval (validHistory_pure w _ _)
      · unfold fillStep
        dsimp only
        rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
        exact ih (idx + 1) _ (by omega) hft
  exact hinv len 0 s (Nat.zero_add _) hfr

/-- Functional specification of `fillRange`: writes `val` to `[base, base + len)`, preserves all
other addresses and the frontier. -/
theorem fillRange_spec (base val len : ℕ) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    t.frontier = s.frontier ∧
      (∀ i < len, t.mem (base + i) = val) ∧
      (∀ a, a < base ∨ base + len ≤ a → t.mem a = s.mem a) := by
  have hinv : ∀ k idx (st : Memory.State), idx + k = len →
      let t := (Memory.spec 0).clientState st (iterate fillStep (base, val) k idx)
      t.frontier = st.frontier ∧
        (∀ i, idx ≤ i → i < len → t.mem (base + i) = val) ∧
        (∀ a, a < base + idx ∨ base + len ≤ a → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro idx st hsum
      refine ⟨rfl, fun i h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro idx st hsum
      dsimp only
      rw [show iterate fillStep (base, val) (k + 1) idx =
        (fillStep ((base, val), idx) >>= iterate fillStep (base, val) k) from rfl,
        clientState_bind]
      dsimp only [fillStep]
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      obtain ⟨hfr, hset, hpres⟩ := ih (idx + 1) ⟨Function.update st.mem (base + idx) val,
        st.frontier⟩ (by omega)
      refine ⟨hfr, fun i h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
      · rcases eq_or_lt_of_le h1 with rfl | hlt
        · rw [hpres (base + idx) (Or.inl (by omega))]
          exact Function.update_self _ _ _
        · exact hset i (by omega) h2
      · rw [hpres a (by omega)]
        exact Function.update_of_ne (by omega) _ _
  dsimp only [fillRange]
  rw [clientState_bind, clientState_pure]
  obtain ⟨hfr, hset, hpres⟩ := hinv len 0 s (Nat.zero_add _)
  exact ⟨hfr, fun i hi ↦ hset i (Nat.zero_le _) hi, fun a ha ↦ hpres a (by omega)⟩

/-! ### `copyRange` primitive -/

private def copyStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let v ← Memory.read (d.1.1 + d.2)
  Memory.write (d.1.2 + d.2) v
  pure (d.2 + 1)

/-- Copy `len` consecutive words from `src` to `dst` (`d = ((src, dst), len)`). -/
def copyRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizes :
    Realizes .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ ↦ 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Exact-basis realization of `copyRange` with zero local work. -/
theorem copyRange_realizes :
    Realizes .exact copyRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2)) (fun _ _ ↦ 0) := by
  unfold copyRange
  realize [copyStep_realizes]
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (idx : ℕ) _ ↦ idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, h1, h2⟩
  dsimp only [copyStep]
  rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
  exact ⟨⟨h1.of_le (by omega), h2.of_le (by omega), h1.of_le (by omega)⟩, by omega, h1, h2⟩

/-- `copyRange` performs `2 * len` memory operations. -/
theorem memoryCost_copyRange_le (src dst len : ℕ) (s : Memory.State) :
    memoryCost (copyRange ((src, dst), len)) s ≤ 2 * len := by
  unfold copyRange
  rw [memoryCost_bind']
  simp only [memoryCost_pure, add_zero]
  have hstep : ∀ a t, memoryCost (copyStep ((src, dst), a)) t ≤ 2 := fun a t ↦ by
    unfold copyStep
    rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
  exact (memoryCost_iterate_le_of copyStep 2 (src, dst) hstep len 0 s).trans (by omega)

/-- `ValidHistory` for `copyRange`. -/
theorem validHistory_copyRange {w src dst len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : src + len ≤ s.frontier)
    (hdst : dst + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRange ((src, dst), len))) := by
  unfold copyRange
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  have hinv : ∀ k idx (t : Memory.State), idx + k = len →
      Memory.WellFormed w t → src + len ≤ t.frontier → dst + len ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate copyStep (src, dst) k idx)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro idx t hsum hwf' hs' hd'
      change (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (copyStep ((src, dst), idx) >>=
          iterate copyStep (src, dst) k))
      have hfitv : Fits w (t.mem (src + idx)) := hwf'.2 (src + idx)
      have hv1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (copyStep ((src, dst), idx))) := by
        unfold copyStep
        dsimp only
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) hfitv (validHistory_pure w _ _))
      refine validHistory_bind_step hv1 ?_
      have hwf'' := wellFormed_clientState hwf' hv1
      have hst_eq : (Memory.spec 0).clientState t (copyStep ((src, dst), idx)) =
          ⟨Function.update t.mem (dst + idx) (t.mem (src + idx)), t.frontier⟩ := by
        unfold copyStep; dsimp only
        rw [clientState_bind_read, clientState_bind_write, clientState_pure]
      have hres_eq : (Memory.spec 0).clientResult t (copyStep ((src, dst), idx)) = idx + 1 := by
        unfold copyStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
      rw [hst_eq] at hwf'' ⊢
      rw [hres_eq]
      exact ih (idx + 1) _ (by omega) hwf'' hs' hd'
  exact hinv len 0 s (Nat.zero_add _) hwf hsrc hdst

/-- Functional specification of `copyRange` on disjoint source and destination slices. -/
theorem copyRange_spec (src dst len : ℕ) (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (copyRange ((src, dst), len))
    t.frontier = s.frontier ∧
      (∀ i < len, t.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, a < dst ∨ dst + len ≤ a → t.mem a = s.mem a) := by
  have hinv : ∀ k idx (st : Memory.State), idx + k = len →
      let t := (Memory.spec 0).clientState st (iterate copyStep (src, dst) k idx)
      t.frontier = st.frontier ∧
        (∀ i, idx ≤ i → i < len → t.mem (dst + i) = st.mem (src + i)) ∧
        (∀ a, a < dst + idx ∨ dst + len ≤ a → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro idx st hsum
      refine ⟨rfl, fun i h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro idx st hsum
      dsimp only
      rw [show iterate copyStep (src, dst) (k + 1) idx =
        (copyStep ((src, dst), idx) >>= iterate copyStep (src, dst) k) from rfl,
        clientState_bind]
      dsimp only [copyStep]
      rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_write, clientState_pure]
      obtain ⟨hfr, hcp, hpres⟩ := ih (idx + 1)
        ⟨Function.update st.mem (dst + idx) (st.mem (src + idx)), st.frontier⟩ (by omega)
      refine ⟨hfr, fun i h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
      · rcases eq_or_lt_of_le h1 with rfl | hlt
        · rw [hpres (dst + idx) (Or.inl (by omega))]
          exact Function.update_self _ _ _
        · rw [hcp i (by omega) h2]
          exact Function.update_of_ne (by omega) _ _
      · rw [hpres a (by omega)]
        exact Function.update_of_ne (by omega) _ _
  dsimp only [copyRange]
  rw [clientState_bind, clientState_pure]
  obtain ⟨hfr, hcp, hpres⟩ := hinv len 0 s (Nat.zero_add _)
  exact ⟨hfr, fun i hi ↦ hcp i (Nat.zero_le _) hi, fun a ha ↦ hpres a (by omega)⟩

/-! ### `initDiscretePart`: discrete partition of `Fin n` in `O(n)` -/

private def initDiscStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((n, partBase), i) := d
  Memory.write (partBase + i) i
  Memory.write (partBase + n + i) i
  Memory.write (partBase + 2 * n + i) i
  Memory.write (partBase + 3 * n + i) (i + 1)
  pure (i + 1)

/-- Initialize the discrete partition (`rootOf := id`) of `Fin n` at `partBase` in `4 * n`
writes. -/
def initDiscretePart (d : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate initDiscStep d d.1 0
  pure ()

private theorem initDiscStep_realizes :
    Realizes .exact initDiscStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.2 + 4 * d.1.1) ∧ d.2 < d.1.1) (fun _ _ ↦ 0) := by
  unfold initDiscStep
  realize
  all_goals
    rcases d with ⟨⟨n, pB⟩, i⟩
    dsimp only at *
    exact h.1.of_le (by omega)

/-- Exact-basis realization of `initDiscretePart` with zero local work. -/
theorem initDiscretePart_realizes :
    Realizes .exact initDiscretePart (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ Fits w (d.2 + 4 * d.1)) (fun _ _ ↦ 0) := by
  unfold initDiscretePart
  realize [initDiscStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (i : ℕ) _ ↦ i + rem = d.1 ∧ Fits w (d.2 + 4 * d.1)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem i _ ⟨hsum, hfit⟩
  dsimp only [initDiscStep]
  rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
    clientResult_bind_write, clientResult_pure]
  exact ⟨⟨hfit, by omega⟩, by omega, hfit⟩

/-- `initDiscretePart` performs `4 * n` memory writes. -/
theorem memoryCost_initDiscretePart_le (n partBase : ℕ) (s : Memory.State) :
    memoryCost (initDiscretePart (n, partBase)) s ≤ 4 * n := by
  unfold initDiscretePart
  rw [memoryCost_bind']
  simp only [memoryCost_pure, add_zero]
  have hstep : ∀ a t, memoryCost (initDiscStep ((n, partBase), a)) t ≤ 4 := fun a t ↦ by
    unfold initDiscStep
    rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
      memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
  exact (memoryCost_iterate_le_of initDiscStep 4 (n, partBase) hstep n 0 s).trans (by omega)

/-- `ValidHistory` for `initDiscretePart`. -/
theorem validHistory_initDiscretePart {w n partBase : ℕ} {s : Memory.State}
    (hfr : partBase + 4 * n ≤ s.frontier) (hfit : Fits w (partBase + 4 * n)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (initDiscretePart (n, partBase))) := by
  unfold initDiscretePart
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  have hinv : ∀ k i (t : Memory.State), i + k = n → partBase + 4 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate initDiscStep (n, partBase) k i)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro i t hsum hft
      change (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (initDiscStep ((n, partBase), i) >>=
          iterate initDiscStep (n, partBase) k))
      refine validHistory_bind_step ?_ ?_
      · unfold initDiscStep
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                (validHistory_pure w _ _))))
      · unfold initDiscStep
        rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, clientResult_pure, clientState_bind_write,
          clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
        exact ih (i + 1) _ (by omega) hft
  exact hinv n 0 s (Nat.zero_add _) hfr

/-- Functional specification of `initDiscretePart`: establishes `PartitionAt n partBase id`
while preserving all addresses outside `[partBase, partBase + 4 * n)`. -/
theorem initDiscretePart_spec (n partBase : ℕ) (s : Memory.State) :
    let t := (Memory.spec 0).clientState s (initDiscretePart (n, partBase))
    t.frontier = s.frontier ∧
      PartitionAt n partBase id t.mem ∧
      (∀ a, a < partBase ∨ partBase + 4 * n ≤ a → t.mem a = s.mem a) := by
  have hinv : ∀ k idx (st : Memory.State), idx + k = n →
      let t := (Memory.spec 0).clientState st (iterate initDiscStep (n, partBase) k idx)
      t.frontier = st.frontier ∧
        (∀ i, idx ≤ i → i < n →
          t.mem (partBase + i) = i ∧
          t.mem (partBase + n + i) = i ∧
          t.mem (partBase + 2 * n + i) = i ∧
          t.mem (partBase + 3 * n + i) = i + 1) ∧
        (∀ a, (∀ i, idx ≤ i → i < n →
          a ≠ partBase + i ∧ a ≠ partBase + n + i ∧
          a ≠ partBase + 2 * n + i ∧ a ≠ partBase + 3 * n + i) → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro idx st hsum
      refine ⟨rfl, fun i h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro idx st hsum
      dsimp only
      rw [show iterate initDiscStep (n, partBase) (k + 1) idx =
        (initDiscStep ((n, partBase), idx) >>= iterate initDiscStep (n, partBase) k) from rfl,
        clientState_bind]
      dsimp only [initDiscStep]
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_pure, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
      dsimp only
      obtain ⟨hfr, hset, hpres⟩ := ih (idx + 1) _ (by omega)
      refine ⟨hfr, fun i h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
      · rcases eq_or_lt_of_le h1 with rfl | hlt
        · have h0 : ∀ j, idx + 1 ≤ j → j < n →
              partBase + idx ≠ partBase + j ∧ partBase + idx ≠ partBase + n + j ∧
              partBase + idx ≠ partBase + 2 * n + j ∧ partBase + idx ≠ partBase + 3 * n + j :=
            fun j _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
          have h1' : ∀ j, idx + 1 ≤ j → j < n →
              partBase + n + idx ≠ partBase + j ∧ partBase + n + idx ≠ partBase + n + j ∧
              partBase + n + idx ≠ partBase + 2 * n + j ∧
              partBase + n + idx ≠ partBase + 3 * n + j :=
            fun j _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
          have h2' : ∀ j, idx + 1 ≤ j → j < n →
              partBase + 2 * n + idx ≠ partBase + j ∧ partBase + 2 * n + idx ≠ partBase + n + j ∧
              partBase + 2 * n + idx ≠ partBase + 2 * n + j ∧
              partBase + 2 * n + idx ≠ partBase + 3 * n + j :=
            fun j _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
          have h3' : ∀ j, idx + 1 ≤ j → j < n →
              partBase + 3 * n + idx ≠ partBase + j ∧ partBase + 3 * n + idx ≠ partBase + n + j ∧
              partBase + 3 * n + idx ≠ partBase + 2 * n + j ∧
              partBase + 3 * n + idx ≠ partBase + 3 * n + j :=
            fun j _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hpres _ h0]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self]
          · rw [hpres _ h1']; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [hpres _ h2']; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_self]
          · rw [hpres _ h3']; dsimp only
            rw [Function.update_self]
        · exact hset i (by omega) h2
      · rw [hpres a (fun j h1 h2 ↦ ha j (by omega) h2)]; dsimp only
        have ha0 := ha idx le_rfl (by omega)
        rw [Function.update_of_ne ha0.2.2.2, Function.update_of_ne ha0.2.2.1,
          Function.update_of_ne ha0.2.1, Function.update_of_ne ha0.1]
  dsimp only [initDiscretePart]
  rw [clientState_bind, clientState_pure]
  obtain ⟨hfr, hset, hpres⟩ := hinv n 0 s (Nat.zero_add _)
  refine ⟨hfr, ?_, fun a ha ↦ hpres a (fun i _ hi ↦ ⟨by omega, by omega, by omega, by omega⟩)⟩
  exact
    { root_eq := fun v ↦ (hset v.1 (Nat.zero_le _) v.2).1
      root_idem := fun _ ↦ rfl
      verts_lt := fun j hj ↦ by rw [(hset j (Nat.zero_le _) hj).2.1]; exact hj
      verts_inj := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [(hset j₁ (Nat.zero_le _) hj₁).2.1, (hset j₂ (Nat.zero_le _) hj₂).2.1] at heq
        exact heq
      start_le_end := fun r ↦ by
        rw [(hset r.1 (Nat.zero_le _) r.2).2.2.1, (hset r.1 (Nat.zero_le _) r.2).2.2.2]
        omega
      end_le_n := fun r ↦ by
        rw [(hset r.1 (Nat.zero_le _) r.2).2.2.2]
        omega
      slice_iff := fun r _ j hj ↦ by
        rw [(hset r.1 (Nat.zero_le _) r.2).2.2.1, (hset r.1 (Nat.zero_le _) r.2).2.2.2]
        have hvj := (hset j (Nat.zero_le _) hj).2.1
        simp only [id_eq, Fin.ext_iff, hvj]
        omega }

/-! ### `buildPartitionProg`: bucket-sort `root[0..n-1]` into `PartitionAt` in `O(n)` -/

private def countRootStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((n, partBase), auxBase), i) := d
  let r ← Memory.read (partBase + i)
  if r < n then
    let c ← Memory.read (auxBase + r)
    if c < n then
      Memory.write (auxBase + r) (c + 1)
  pure (i + 1)

private def prefixPartStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (((n, partBase), auxBase), (r, acc)) := d
  let c ← Memory.read (auxBase + r)
  if c ≤ n - acc then
    Memory.write (partBase + 2 * n + r) acc
    Memory.write (auxBase + n + r) acc
    Memory.write (partBase + 3 * n + r) (acc + c)
    pure (r + 1, acc + c)
  else
    pure (r + 1, acc)

private def backfillPartStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let (((n, partBase), auxBase), i) := d
  let r ← Memory.read (partBase + i)
  if r < n then
    let pos ← Memory.read (auxBase + n + r)
    if pos < n then
      Memory.write (partBase + n + pos) i
      Memory.write (auxBase + n + r) (pos + 1)
  pure (i + 1)

/-- Given `root[0..n-1]` stored at `partBase + 0 .. partBase + n - 1`, build the bucketed arrays
`verts`, `start`, `end` at `partBase + n .. partBase + 4 * n - 1` using `2 * n` scratch words at
`auxBase`, in `O(n)` memory operations (`d = ((n, partBase), auxBase)`). -/
def buildPartitionProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((n, _), auxBase) := d
  fillRange ((auxBase, 0), n)
  let _ ← iterate countRootStep d n 0
  let _ ← iterate prefixPartStep d n (0, 0)
  let _ ← iterate backfillPartStep d n 0
  pure ()

private theorem countRootStep_realizes :
    Realizes .exact countRootStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1.2 + 4 * d.1.1.1) ∧ Fits w (d.1.2 + 2 * d.1.1.1) ∧
        d.2 < d.1.1.1) (fun _ _ ↦ 0) := by
  unfold countRootStep
  realize
  all_goals
    rcases d with ⟨⟨⟨n, pB⟩, aB⟩, i⟩
    dsimp only at *
    first | exact h.1.of_le (by omega) | exact h.2.1.of_le (by omega)

private theorem prefixPartStep_realizes :
    Realizes .exact prefixPartStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦ Fits w (d.1.1.2 + 4 * d.1.1.1) ∧ Fits w (d.1.2 + 2 * d.1.1.1) ∧
        d.2.1 < d.1.1.1 ∧ d.2.2 ≤ d.1.1.1) (fun _ _ ↦ 0) := by
  unfold prefixPartStep
  realize
  all_goals
    rcases d with ⟨⟨⟨n, pB⟩, aB⟩, ⟨r, acc⟩⟩
    dsimp only at *
    first | omega | exact h.1.of_le (by omega) | exact h.2.1.of_le (by omega)

private theorem backfillPartStep_realizes :
    Realizes .exact backfillPartStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.1.1.2 + 4 * d.1.1.1) ∧ Fits w (d.1.2 + 2 * d.1.1.1) ∧
        d.2 < d.1.1.1) (fun _ _ ↦ 0) := by
  unfold backfillPartStep
  realize
  all_goals
    rcases d with ⟨⟨⟨n, pB⟩, aB⟩, i⟩
    dsimp only at *
    first | exact h.1.of_le (by omega) | exact h.2.1.of_le (by omega)

/-- Exact-basis realization of `buildPartitionProg` with zero local work. -/
theorem buildPartitionProg_realizes :
    Realizes .exact buildPartitionProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦ Fits w (d.1.2 + 4 * d.1.1) ∧ Fits w (d.2 + 2 * d.1.1)) (fun _ _ ↦ 0) := by
  unfold buildPartitionProg
  realize [fillRange_realizes, countRootStep_realizes, prefixPartStep_realizes,
    backfillPartStep_realizes]
  · exact h.2.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ ↦ i + rem = d.1.1 ∧ Fits w (d.1.2 + 4 * d.1.1) ∧
        Fits w (d.2 + 2 * d.1.1)) ?_ ⟨Nat.zero_add _, h⟩
    intro rem i s ⟨hsum, h1, h2⟩
    refine ⟨⟨h1, h2, by dsimp only; omega⟩, ?_, h1, h2⟩
    dsimp only [countRootStep]
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs <;> simp only [clientResult_bind, clientResult_pure] <;> omega
    · rw [clientResult_pure]; omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ × ℕ) _ ↦ p.1 + rem = d.1.1 ∧ p.2 ≤ d.1.1 ∧
        Fits w (d.1.2 + 4 * d.1.1) ∧ Fits w (d.2 + 2 * d.1.1)) ?_
      ⟨Nat.zero_add _, Nat.zero_le _, h⟩
    intro rem ⟨r, acc⟩ s ⟨hsum, hacc, h1, h2⟩
    rcases d with ⟨⟨n, pB⟩, aB⟩
    dsimp only at hsum hacc h1 h2 ⊢
    refine ⟨⟨h1, h2, by omega, by omega⟩, ?_⟩
    dsimp only [prefixPartStep]
    rw [clientResult_bind_read]
    split_ifs with hle
    · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]
      exact ⟨by omega, by omega, h1, h2⟩
    · rw [clientResult_pure]
      exact ⟨by omega, hacc, h1, h2⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ ↦ i + rem = d.1.1 ∧ Fits w (d.1.2 + 4 * d.1.1) ∧
        Fits w (d.2 + 2 * d.1.1)) ?_ ⟨Nat.zero_add _, h⟩
    intro rem i s ⟨hsum, h1, h2⟩
    refine ⟨⟨h1, h2, by dsimp only; omega⟩, ?_, h1, h2⟩
    dsimp only [backfillPartStep]
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs <;> simp only [clientResult_bind, clientResult_pure] <;> omega
    · rw [clientResult_pure]; omega

/-- `buildPartitionProg` performs at most `12 * n` memory operations. -/
theorem memoryCost_buildPartitionProg_le (n partBase auxBase : ℕ) (s : Memory.State) :
    memoryCost (buildPartitionProg ((n, partBase), auxBase)) s ≤ 12 * n := by
  unfold buildPartitionProg
  simp only [memoryCost_bind', memoryCost_pure, add_zero]
  have h1 := memoryCost_fillRange_le auxBase 0 n s
  have h2 : ∀ a t, memoryCost (countRootStep (((n, partBase), auxBase), a)) t ≤ 3 := fun a t ↦ by
    unfold countRootStep
    rw [memoryCost_bind', memoryCost_read, memoryCost_ite, memoryCost_pure]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read, memoryCost_ite]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      · rw [memoryCost_pure]; omega
    · omega
  have h3 : ∀ a t, memoryCost (prefixPartStep (((n, partBase), auxBase), a)) t ≤ 4 := fun a t ↦ by
    unfold prefixPartStep
    rw [memoryCost_bind', memoryCost_read, memoryCost_ite]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
    · simp only [memoryCost_pure]; omega
  have h4 : ∀ a t, memoryCost (backfillPartStep (((n, partBase), auxBase), a)) t ≤ 4 :=
    fun a t ↦ by
      unfold backfillPartStep
      rw [memoryCost_bind', memoryCost_read, memoryCost_ite, memoryCost_pure]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, memoryCost_ite]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_pure]
        · rw [memoryCost_pure]; omega
      · omega
  have c2 := memoryCost_iterate_le_of countRootStep 3 ((n, partBase), auxBase) h2 n 0
    ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
  have c3 := memoryCost_iterate_le_of prefixPartStep 4 ((n, partBase), auxBase) h3 n (0, 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
      (iterate countRootStep ((n, partBase), auxBase) n 0))
  have c4 := memoryCost_iterate_le_of backfillPartStep 4 ((n, partBase), auxBase) h4 n 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
        (iterate countRootStep ((n, partBase), auxBase) n 0))
      (iterate prefixPartStep ((n, partBase), auxBase) n (0, 0)))
  omega

/-- `ValidHistory` for `buildPartitionProg`. -/
theorem validHistory_buildPartitionProg {w n partBase auxBase : ℕ} {s : Memory.State}
    (hfr1 : partBase + 4 * n ≤ s.frontier) (hfr2 : auxBase + 2 * n ≤ s.frontier)
    (hfit1 : Fits w (partBase + 4 * n)) (hfit2 : Fits w (auxBase + 2 * n)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildPartitionProg ((n, partBase), auxBase))) := by
  unfold buildPartitionProg
  have h0 := validHistory_fillRange (w := w) (base := auxBase) (val := 0) (len := n)
    (s := s) (by omega) (hfit2.of_le (by omega))
  refine validHistory_bind_step h0 ?_
  have hfr_inv : ∀ (F : ℕ) (t : Memory.State), F ≤ s.frontier → s.frontier ≤ t.frontier →
      F ≤ t.frontier := fun _ _ h1 h2 ↦ h1.trans h2
  have h1 : ∀ t : Memory.State, partBase + 4 * n ≤ t.frontier → auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate countRootStep ((n, partBase), auxBase) n 0)) := by
    intro t ht1 ht2
    have hloop : ∀ k i (st : Memory.State), i + k = n →
        partBase + 4 * n ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate countRootStep ((n, partBase), auxBase) k i)) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _; exact validHistory_pure w _ _
      | succ k ih =>
        intro i st hsum hs1 hs2
        change (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st (countRootStep (((n, partBase), auxBase), i) >>=
            iterate countRootStep ((n, partBase), auxBase) k))
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st (countRootStep (((n, partBase), auxBase), i))) := by
          unfold countRootStep
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hr ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hc ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_write_bind (by omega) (hfit2.of_le (by omega))
            (validHistory_pure w _ _)
        refine validHistory_bind_step hv ?_
        have hres : (Memory.spec 0).clientResult st
            (countRootStep (((n, partBase), auxBase), i)) = i + 1 := by
          unfold countRootStep
          rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs <;> simp only [clientResult_bind, clientResult_pure]
          · rfl
        have hst_fr := Memory.frontier_le_clientState (w := 0) st
          (countRootStep (((n, partBase), auxBase), i))
        rw [hres]
        exact ih (i + 1) _ (by omega) (hs1.trans hst_fr) (hs2.trans hst_fr)
    exact hloop n 0 t (Nat.zero_add _) ht1 ht2
  have h2 : ∀ t : Memory.State, partBase + 4 * n ≤ t.frontier → auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate prefixPartStep ((n, partBase), auxBase) n (0, 0))) := by
    intro t ht1 ht2
    have hloop : ∀ k r acc (st : Memory.State), r + k = n → acc ≤ n →
        partBase + 4 * n ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate prefixPartStep ((n, partBase), auxBase) k (r, acc))) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure w _ _
      | succ k ih =>
        intro r acc st hsum hacc hs1 hs2
        change (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (prefixPartStep (((n, partBase), auxBase), (r, acc)) >>=
              iterate prefixPartStep ((n, partBase), auxBase) k))
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st
              (prefixPartStep (((n, partBase), auxBase), (r, acc)))) := by
          unfold prefixPartStep
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hle ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_write_bind (by omega) (hfit1.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit1.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit1.of_le (by omega))
                (validHistory_pure w _ _)))
        refine validHistory_bind_step hv ?_
        have hst_fr := Memory.frontier_le_clientState (w := 0) st
          (prefixPartStep (((n, partBase), auxBase), (r, acc)))
        dsimp only [prefixPartStep]
        rw [clientResult_bind_read]
        split_ifs with hle
        · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
            clientResult_pure]
          exact ih (r + 1) (acc + st.mem (auxBase + r)) _ (by omega) (by omega)
            (hs1.trans hst_fr) (hs2.trans hst_fr)
        · rw [clientResult_pure]
          exact ih (r + 1) acc _ (by omega) hacc (hs1.trans hst_fr) (hs2.trans hst_fr)
    exact hloop n 0 0 t (Nat.zero_add _) (Nat.zero_le _) ht1 ht2
  have h3 : ∀ t : Memory.State, partBase + 4 * n ≤ t.frontier → auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate backfillPartStep ((n, partBase), auxBase) n 0)) := by
    intro t ht1 ht2
    have hloop : ∀ k i (st : Memory.State), i + k = n →
        partBase + 4 * n ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate backfillPartStep ((n, partBase), auxBase) k i)) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _; exact validHistory_pure w _ _
      | succ k ih =>
        intro i st hsum hs1 hs2
        change (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st (backfillPartStep (((n, partBase), auxBase), i) >>=
            iterate backfillPartStep ((n, partBase), auxBase) k))
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st
              (backfillPartStep (((n, partBase), auxBase), i))) := by
          unfold backfillPartStep
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hr ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hp ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_write_bind (by omega) (hfit1.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit2.of_le (by omega))
              (validHistory_pure w _ _))
        refine validHistory_bind_step hv ?_
        have hres : (Memory.spec 0).clientResult st
            (backfillPartStep (((n, partBase), auxBase), i)) = i + 1 := by
          unfold backfillPartStep
          rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs <;> simp only [clientResult_bind, clientResult_pure]
          · rfl
        have hst_fr := Memory.frontier_le_clientState (w := 0) st
          (backfillPartStep (((n, partBase), auxBase), i))
        rw [hres]
        exact ih (i + 1) _ (by omega) (hs1.trans hst_fr) (hs2.trans hst_fr)
    exact hloop n 0 t (Nat.zero_add _) ht1 ht2
  have hfr0 := Memory.frontier_le_clientState (w := 0) s (fillRange ((auxBase, 0), n))
  refine validHistory_bind_step (h1 _ (hfr_inv _ _ hfr1 hfr0) (hfr_inv _ _ hfr2 hfr0)) ?_
  have hfr1' := hfr0.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
    (iterate countRootStep ((n, partBase), auxBase) n 0))
  refine validHistory_bind_step (h2 _ (hfr_inv _ _ hfr1 hfr1') (hfr_inv _ _ hfr2 hfr1')) ?_
  have hfr2' := hfr1'.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
      (iterate countRootStep ((n, partBase), auxBase) n 0))
    (iterate prefixPartStep ((n, partBase), auxBase) n (0, 0)))
  exact validHistory_bind_step (h3 _ (hfr_inv _ _ hfr1 hfr2') (hfr_inv _ _ hfr2 hfr2'))
    (validHistory_pure w _ _)

/-- Number of vertices `v < m` with `rootOf v = r`. -/
private def rootCountPrefix {n : ℕ} (rootOf : Fin n → Fin n) (r : Fin n) (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun v ↦ v.1 < m ∧ rootOf v = r)).card

private theorem rootCountPrefix_zero {n : ℕ} (rootOf : Fin n → Fin n) (r : Fin n) :
    rootCountPrefix rootOf r 0 = 0 := by
  simp [rootCountPrefix]

private theorem rootCountPrefix_succ {n : ℕ} (rootOf : Fin n → Fin n) (r : Fin n)
    {m : ℕ} (hm : m < n) :
    rootCountPrefix rootOf r (m + 1) =
      rootCountPrefix rootOf r m + (if rootOf ⟨m, hm⟩ = r then 1 else 0) := by
  unfold rootCountPrefix
  by_cases heq : rootOf ⟨m, hm⟩ = r
  · have hset : (Finset.univ.filter (fun v : Fin n ↦ v.1 < m + 1 ∧ rootOf v = r)) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ rootOf v = r)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hv, hrv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hveq
        · exact Or.inr ⟨hlt, hrv⟩
        · exact Or.inl hveq
      · rintro (hveq | ⟨hlt, hrv⟩)
        · have hv : v = ⟨m, hm⟩ := Fin.ext hveq
          subst hv
          exact ⟨Nat.lt_succ_self _, congrArg Fin.val heq⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hrv⟩
    have hnm : (⟨m, hm⟩ : Fin n) ∉
        Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ rootOf v = r) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnm]
    simp only [heq, ↓reduceIte]
  · have hset : (Finset.univ.filter (fun v : Fin n ↦ v.1 < m + 1 ∧ rootOf v = r)) =
        Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ rootOf v = r) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hrv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hveq
        · exact ⟨hlt, hrv⟩
        · exfalso
          have hv' : v = ⟨m, hm⟩ := Fin.ext hveq
          exact heq (hv' ▸ hrv)
      · rintro ⟨hlt, hrv⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hrv⟩
    rw [hset]
    simp only [heq, ↓reduceIte, Nat.add_zero]

private theorem rootCountPrefix_le {n : ℕ} (rootOf : Fin n → Fin n) (r : Fin n) (m : ℕ) :
    rootCountPrefix rootOf r m ≤ n := by
  unfold rootCountPrefix
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem sum_rootCountPrefix_full {n : ℕ} (rootOf : Fin n → Fin n) (k : ℕ) :
    ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.1 < k), rootCountPrefix rootOf r n =
      ((Finset.univ : Finset (Fin n)).filter (fun v ↦ (rootOf v).1 < k)).card := by
  have h : ∀ r : Fin n, rootCountPrefix rootOf r n =
      ((Finset.univ : Finset (Fin n)).filter (fun v ↦ rootOf v = r)).card := fun r ↦ by
    unfold rootCountPrefix
    congr 1
    ext v
    simp
  simp_rw [h]
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hr, hrv⟩ ↦ hrv ▸ hr, fun hv ↦ ⟨rootOf v, hv, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- Functional specification of `buildPartitionProg`: given `root[0..n-1]` storing an idempotent
`rootOf : Fin n → Fin n` at `partBase`, establishes `PartitionAt n partBase rootOf` while
preserving `root[0..n-1]` and all addresses outside `[partBase + n, partBase + 4 * n)` and
`[auxBase, auxBase + 2 * n)`. -/
theorem buildPartitionProg_spec {n partBase auxBase : ℕ} (rootOf : Fin n → Fin n)
    (hidem : ∀ v : Fin n, rootOf (rootOf v) = rootOf v)
    (hdisj : partBase + 4 * n ≤ auxBase ∨ auxBase + 2 * n ≤ partBase)
    {s : Memory.State} (hroot : ∀ v : Fin n, s.mem (partBase + v.1) = (rootOf v).1) :
    let t := (Memory.spec 0).clientState s (buildPartitionProg ((n, partBase), auxBase))
    t.frontier = s.frontier ∧
      PartitionAt n partBase rootOf t.mem ∧
      (∀ a, (a < partBase + n ∨ partBase + 4 * n ≤ a) →
        (a < auxBase ∨ auxBase + 2 * n ≤ a) → t.mem a = s.mem a) := by
  dsimp only [buildPartitionProg]
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  -- Phase 0: `fillRange` zeroes `auxBase .. auxBase + n - 1`.
  set s₀ := (Memory.spec 0).clientState s (fillRange ((auxBase, 0), n))
  obtain ⟨hfr₀, hzero₀, hpres₀⟩ := fillRange_spec auxBase 0 n s
  -- Phase 1: `countRootStep` counts occurrences of each root in `auxBase + r`.
  have hphase1 : ∀ k i (st : Memory.State), i + k = n →
      (∀ v : Fin n, st.mem (partBase + v.1) = (rootOf v).1) →
      (∀ r : Fin n, st.mem (auxBase + r.1) = rootCountPrefix rootOf r i) →
      let t := (Memory.spec 0).clientState st (iterate countRootStep ((n, partBase), auxBase) k i)
      t.frontier = st.frontier ∧
        (∀ r : Fin n, t.mem (auxBase + r.1) = rootCountPrefix rootOf r n) ∧
        (∀ a, a < auxBase ∨ auxBase + n ≤ a → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro i st hsum _ hcnt
      have hi : i = n := by omega
      subst hi
      exact ⟨rfl, hcnt, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro i st hsum hrt hcnt
      dsimp only
      rw [show iterate countRootStep ((n, partBase), auxBase) (k + 1) i =
        (countRootStep (((n, partBase), auxBase), i) >>=
          iterate countRootStep ((n, partBase), auxBase) k) from rfl,
        clientState_bind]
      have hi : i < n := by omega
      have hri : st.mem (partBase + i) = (rootOf ⟨i, hi⟩).1 := hrt ⟨i, hi⟩
      have hri_lt : (rootOf ⟨i, hi⟩).1 < n := (rootOf ⟨i, hi⟩).2
      have hci_lt : st.mem (auxBase + (rootOf ⟨i, hi⟩).1) < n := by
        rw [hcnt (rootOf ⟨i, hi⟩)]
        unfold rootCountPrefix
        have hsub : (Finset.univ.filter (fun v : Fin n ↦ v.1 < i ∧ rootOf v = rootOf ⟨i, hi⟩)) ⊂
            (Finset.univ : Finset (Fin n)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
          have hmem : (⟨i, hi⟩ : Fin n) ∈
              Finset.univ.filter (fun v : Fin n ↦ v.1 < i ∧ rootOf v = rootOf ⟨i, hi⟩) := by
            rw [heq]; exact Finset.mem_univ _
          simp at hmem
        exact (Finset.card_lt_card hsub).trans_eq (Fintype.card_fin n)
      have hstep_res : (Memory.spec 0).clientResult st
          (countRootStep (((n, partBase), auxBase), i)) = i + 1 := by
        unfold countRootStep; dsimp only
        rw [clientResult_bind_read, hri]
        simp only [hri_lt, ↓reduceIte]
        rw [clientResult_bind_read]
        simp only [hci_lt, ↓reduceIte, clientResult_bind_write, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState st
          (countRootStep (((n, partBase), auxBase), i)) =
          ⟨Function.update st.mem (auxBase + (rootOf ⟨i, hi⟩).1)
            (st.mem (auxBase + (rootOf ⟨i, hi⟩).1) + 1), st.frontier⟩ := by
        unfold countRootStep; dsimp only
        rw [clientState_bind_read, hri]
        simp only [hri_lt, ↓reduceIte]
        rw [clientState_bind_read]
        simp only [hci_lt, ↓reduceIte]
        rw [clientState_bind_write, clientState_pure]
      rw [hstep_res, hstep_st]
      have hrt' : ∀ v : Fin n,
          Function.update st.mem (auxBase + (rootOf ⟨i, hi⟩).1)
            (st.mem (auxBase + (rootOf ⟨i, hi⟩).1) + 1) (partBase + v.1) = (rootOf v).1 := by
        intro v
        rw [Function.update_of_ne (by omega), hrt v]
      have hcnt' : ∀ r : Fin n,
          Function.update st.mem (auxBase + (rootOf ⟨i, hi⟩).1)
            (st.mem (auxBase + (rootOf ⟨i, hi⟩).1) + 1) (auxBase + r.1) =
          rootCountPrefix rootOf r (i + 1) := by
        intro r
        rw [rootCountPrefix_succ rootOf r hi]
        by_cases heq : rootOf ⟨i, hi⟩ = r
        · subst heq
          rw [Function.update_self, hcnt (rootOf ⟨i, hi⟩)]
          simp only [↓reduceIte]
        · have hne : auxBase + r.1 ≠ auxBase + (rootOf ⟨i, hi⟩).1 := fun h ↦
            heq (Fin.ext (by omega))
          rw [Function.update_of_ne hne, hcnt r]
          simp only [heq, ↓reduceIte, Nat.add_zero]
      obtain ⟨hfr', hcnt_end, hpres'⟩ := ih (i + 1)
        ⟨Function.update st.mem (auxBase + (rootOf ⟨i, hi⟩).1)
          (st.mem (auxBase + (rootOf ⟨i, hi⟩).1) + 1), st.frontier⟩
        (by omega) hrt' hcnt'
      refine ⟨hfr', hcnt_end, fun a ha ↦ ?_⟩
      rw [hpres' a ha]; dsimp only
      rw [Function.update_of_ne (by omega)]
  set s₁ := (Memory.spec 0).clientState s₀ (iterate countRootStep ((n, partBase), auxBase) n 0)
  have hrt₀ : ∀ v : Fin n, s₀.mem (partBase + v.1) = (rootOf v).1 := fun v ↦ by
    rw [hpres₀ (partBase + v.1) (by omega), hroot v]
  have hcnt₀ : ∀ r : Fin n, s₀.mem (auxBase + r.1) = rootCountPrefix rootOf r 0 := fun r ↦ by
    rw [hzero₀ r.1 r.2, rootCountPrefix_zero]
  obtain ⟨hfr₁, hcnt₁, hpres₁⟩ := hphase1 n 0 s₀ (Nat.zero_add _) hrt₀ hcnt₀
  -- Phase 2: `prefixPartStep` computes prefix sums into `start`, `cur`, `end`.
  let pref : ℕ → ℕ := fun k ↦
    ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.1 < k), rootCountPrefix rootOf r n
  have hpref_le : ∀ k ≤ n, pref k ≤ n := fun k _ ↦ by
    dsimp only [pref]
    rw [sum_rootCountPrefix_full rootOf k]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hpref_succ : ∀ (r : Fin n), pref (r.1 + 1) = pref r.1 + rootCountPrefix rootOf r n := by
    intro r
    dsimp only [pref]
    have hset : (Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1 + 1)) =
        insert r (Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnm : r ∉ Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1) := by simp
    rw [hset, Finset.sum_insert hnm, add_comm]
  have hphase2 : ∀ k idx (st : Memory.State), idx + k = n →
      (∀ r : Fin n, st.mem (auxBase + r.1) = rootCountPrefix rootOf r n) →
      let t := (Memory.spec 0).clientState st
        (iterate prefixPartStep ((n, partBase), auxBase) k (idx, pref idx))
      t.frontier = st.frontier ∧
        (∀ r : Fin n, idx ≤ r.1 →
          t.mem (partBase + 2 * n + r.1) = pref r.1 ∧
          t.mem (auxBase + n + r.1) = pref r.1 ∧
          t.mem (partBase + 3 * n + r.1) = pref (r.1 + 1)) ∧
        (∀ a, (∀ j, idx ≤ j → j < n →
          a ≠ partBase + 2 * n + j ∧ a ≠ auxBase + n + j ∧ a ≠ partBase + 3 * n + j) →
          t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro idx st hsum _
      refine ⟨rfl, fun r hr ↦ by omega, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro idx st hsum hcnt
      dsimp only
      rw [show iterate prefixPartStep ((n, partBase), auxBase) (k + 1) (idx, pref idx) =
        (prefixPartStep (((n, partBase), auxBase), (idx, pref idx)) >>=
          iterate prefixPartStep ((n, partBase), auxBase) k) from rfl,
        clientState_bind]
      have hidx : idx < n := by omega
      have hc : st.mem (auxBase + idx) = rootCountPrefix rootOf ⟨idx, hidx⟩ n :=
        hcnt ⟨idx, hidx⟩
      have hsum_le : st.mem (auxBase + idx) ≤ n - pref idx := by
        have h1 := hpref_le (idx + 1) (by omega)
        have h2 := hpref_succ ⟨idx, hidx⟩
        dsimp only at h2
        omega
      have hacc_eq : pref idx + st.mem (auxBase + idx) = pref (idx + 1) := by
        rw [hc]; exact (hpref_succ ⟨idx, hidx⟩).symm
      have hstep_res : (Memory.spec 0).clientResult st
          (prefixPartStep (((n, partBase), auxBase), (idx, pref idx))) =
          (idx + 1, pref (idx + 1)) := by
        unfold prefixPartStep; dsimp only
        rw [clientResult_bind_read]
        simp only [hsum_le, ↓reduceIte]
        rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure, hacc_eq]
      have hstep_st : (Memory.spec 0).clientState st
          (prefixPartStep (((n, partBase), auxBase), (idx, pref idx))) =
          ⟨Function.update
            (Function.update
              (Function.update st.mem (partBase + 2 * n + idx) (pref idx))
              (auxBase + n + idx) (pref idx))
            (partBase + 3 * n + idx) (pref (idx + 1)), st.frontier⟩ := by
        unfold prefixPartStep; dsimp only
        rw [clientState_bind_read]
        simp only [hsum_le, ↓reduceIte]
        rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_pure, hacc_eq]
      rw [hstep_res, hstep_st]
      have hcnt' : ∀ r : Fin n,
          (Function.update
            (Function.update
              (Function.update st.mem (partBase + 2 * n + idx) (pref idx))
              (auxBase + n + idx) (pref idx))
            (partBase + 3 * n + idx) (pref (idx + 1))) (auxBase + r.1) =
          rootCountPrefix rootOf r n := fun r ↦ by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hcnt r]
      obtain ⟨hfr', hset', hpres'⟩ := ih (idx + 1)
        ⟨Function.update
          (Function.update
            (Function.update st.mem (partBase + 2 * n + idx) (pref idx))
            (auxBase + n + idx) (pref idx))
          (partBase + 3 * n + idx) (pref (idx + 1)), st.frontier⟩
        (by omega) hcnt'
      refine ⟨hfr', fun r hr ↦ ?_, fun a ha ↦ ?_⟩
      · rcases eq_or_lt_of_le hr with heq | hlt
        · rw [← heq]
          refine ⟨?_, ?_, ?_⟩
          · rw [hpres' _ (fun j h1 h2 ↦ ⟨by omega, by omega, by omega⟩)]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [hpres' _ (fun j h1 h2 ↦ ⟨by omega, by omega, by omega⟩)]; dsimp only
            rw [Function.update_of_ne (by omega), Function.update_self]
          · rw [hpres' _ (fun j h1 h2 ↦ ⟨by omega, by omega, by omega⟩)]; dsimp only
            rw [Function.update_self]
        · exact hset' r (by omega)
      · rw [hpres' a (fun j h1 h2 ↦ ha j (by omega) h2)]; dsimp only
        have ha0 := ha idx le_rfl hidx
        rw [Function.update_of_ne ha0.2.2, Function.update_of_ne ha0.2.1,
          Function.update_of_ne ha0.1]
  have hpref_zero : pref 0 = 0 := by
    dsimp only [pref]
    simp
  have hpref_n : pref n = n := by
    dsimp only [pref]
    rw [sum_rootCountPrefix_full rootOf n]
    have hfilt : (Finset.univ.filter (fun v : Fin n ↦ (rootOf v).1 < n)) = Finset.univ := by
      ext v; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hpref_mono : ∀ a b, a ≤ b → pref a ≤ pref b := fun a b hab ↦ by
    dsimp only [pref]
    exact Finset.sum_le_sum_of_subset (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      omega)
  set s₂ := (Memory.spec 0).clientState s₁
    (iterate prefixPartStep ((n, partBase), auxBase) n (0, 0))
  have hphase2_0 := hphase2 n 0 s₁ (Nat.zero_add _) hcnt₁
  rw [hpref_zero] at hphase2_0
  obtain ⟨hfr₂, hset₂, hpres₂⟩ := hphase2_0
  -- Phase 3: `backfillPartStep` scatters each vertex `i` into its root's bucket.
  have hrt₂ : ∀ v : Fin n, s₂.mem (partBase + v.1) = (rootOf v).1 := fun v ↦ by
    rw [hpres₂ (partBase + v.1) (fun j _ _ ↦ ⟨by omega, by omega, by omega⟩),
      hpres₁ (partBase + v.1) (by omega), hrt₀ v]
  have hcur₂ : ∀ r : Fin n, s₂.mem (auxBase + n + r.1) = pref r.1 + rootCountPrefix rootOf r 0 :=
    fun r ↦ by rw [(hset₂ r (Nat.zero_le _)).2.1, rootCountPrefix_zero, Nat.add_zero]
  have hphase3 : ∀ k i (st : Memory.State) (hsum : i + k = n),
      (∀ v : Fin n, st.mem (partBase + v.1) = (rootOf v).1) →
      (∀ r : Fin n, st.mem (auxBase + n + r.1) = pref r.1 + rootCountPrefix rootOf r i) →
      (∀ r : Fin n, ∀ j, pref r.1 ≤ j → j < pref r.1 + rootCountPrefix rootOf r i →
        ∃ hv : st.mem (partBase + n + j) < i,
          rootOf ⟨st.mem (partBase + n + j), hv.trans_le (by omega)⟩ = r) →
      (∀ v : Fin n, v.1 < i → ∃ j, pref (rootOf v).1 ≤ j ∧
        j < pref (rootOf v).1 + rootCountPrefix rootOf (rootOf v) i ∧
        st.mem (partBase + n + j) = v.1) →
      let t := (Memory.spec 0).clientState st
        (iterate backfillPartStep ((n, partBase), auxBase) k i)
      t.frontier = st.frontier ∧
        (∀ r : Fin n, ∀ j, pref r.1 ≤ j → j < pref (r.1 + 1) →
          ∃ hv : t.mem (partBase + n + j) < n,
            rootOf ⟨t.mem (partBase + n + j), hv⟩ = r) ∧
        (∀ v : Fin n, ∃ j, pref (rootOf v).1 ≤ j ∧ j < pref ((rootOf v).1 + 1) ∧
          t.mem (partBase + n + j) = v.1) ∧
        (∀ a, (a < partBase + n ∨ partBase + 2 * n ≤ a) →
          (a < auxBase + n ∨ auxBase + 2 * n ≤ a) → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro i st hsum _ _ hdom hsurj
      have hi : i = n := by omega
      subst hi
      refine ⟨rfl, fun r j h1 h2 ↦ ?_, fun v ↦ ?_, fun _ _ _ ↦ rfl⟩
      · rw [hpref_succ r] at h2
        exact hdom r j h1 h2
      · obtain ⟨j, h1, h2, h3⟩ := hsurj v v.2
        rw [← hpref_succ (rootOf v)] at h2
        exact ⟨j, h1, h2, h3⟩
    | succ k ih =>
      intro i st hsum hrt hcur hdom hsurj
      dsimp only
      rw [show iterate backfillPartStep ((n, partBase), auxBase) (k + 1) i =
        (backfillPartStep (((n, partBase), auxBase), i) >>=
          iterate backfillPartStep ((n, partBase), auxBase) k) from rfl,
        clientState_bind]
      have hi : i < n := by omega
      let r₀ : Fin n := rootOf ⟨i, hi⟩
      have hri : st.mem (partBase + i) = r₀.1 := hrt ⟨i, hi⟩
      have hpos_eq : st.mem (auxBase + n + r₀.1) = pref r₀.1 + rootCountPrefix rootOf r₀ i :=
        hcur r₀
      have hcnt_lt : rootCountPrefix rootOf r₀ i < rootCountPrefix rootOf r₀ n := by
        have hstep := rootCountPrefix_succ rootOf r₀ hi
        simp only [show rootOf ⟨i, hi⟩ = r₀ from rfl, ↓reduceIte] at hstep
        have hmono : rootCountPrefix rootOf r₀ (i + 1) ≤ rootCountPrefix rootOf r₀ n := by
          unfold rootCountPrefix
          exact Finset.card_le_card (fun v hv ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨v.2, hv.2⟩)
        omega
      have hpos_lt_end : st.mem (auxBase + n + r₀.1) < pref (r₀.1 + 1) := by
        rw [hpos_eq, hpref_succ r₀]
        omega
      have hpos_lt_n : st.mem (auxBase + n + r₀.1) < n :=
        lt_of_lt_of_le hpos_lt_end (hpref_le (r₀.1 + 1) (by omega))
      set pos := st.mem (auxBase + n + r₀.1)
      let mem' := Function.update
        (Function.update st.mem (partBase + n + pos) i) (auxBase + n + r₀.1) (pos + 1)
      have hstep_res : (Memory.spec 0).clientResult st
          (backfillPartStep (((n, partBase), auxBase), i)) = i + 1 := by
        unfold backfillPartStep; dsimp only
        rw [clientResult_bind_read, hri]
        simp only [r₀.2, ↓reduceIte]
        rw [clientResult_bind_read]
        have hpos_lt_n' : st.mem (auxBase + n + r₀.1) < n := hpos_lt_n
        simp only [hpos_lt_n', ↓reduceIte, clientResult_bind_write, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState st
          (backfillPartStep (((n, partBase), auxBase), i)) = ⟨mem', st.frontier⟩ := by
        unfold backfillPartStep; dsimp only
        rw [clientState_bind_read, hri]
        simp only [r₀.2, ↓reduceIte]
        rw [clientState_bind_read]
        have hpos_lt_n' : st.mem (auxBase + n + r₀.1) < n := hpos_lt_n
        simp only [hpos_lt_n', ↓reduceIte]
        rw [clientState_bind_write, clientState_bind_write, clientState_pure]
      rw [hstep_res, hstep_st]
      have hrt' : ∀ v : Fin n, mem' (partBase + v.1) = (rootOf v).1 := fun v ↦ by
        dsimp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hrt v]
      have hcur' : ∀ r : Fin n, mem' (auxBase + n + r.1) =
          pref r.1 + rootCountPrefix rootOf r (i + 1) := by
        intro r
        dsimp only [mem']
        rw [rootCountPrefix_succ rootOf r hi]
        by_cases heq : r₀ = r
        · subst heq
          rw [Function.update_self, hpos_eq]
          simp only [show rootOf ⟨i, hi⟩ = r₀ from rfl, ↓reduceIte]
          omega
        · have hne : auxBase + n + r.1 ≠ auxBase + n + r₀.1 := fun h ↦ heq (Fin.ext (by omega))
          rw [Function.update_of_ne hne, Function.update_of_ne (by omega), hcur r]
          simp only [show rootOf ⟨i, hi⟩ ≠ r from heq, ↓reduceIte, Nat.add_zero]
      have hdom' : ∀ r : Fin n, ∀ j, pref r.1 ≤ j →
          j < pref r.1 + rootCountPrefix rootOf r (i + 1) →
          ∃ hv : mem' (partBase + n + j) < i + 1,
            rootOf ⟨mem' (partBase + n + j), hv.trans_le (by omega)⟩ = r := by
        intro r j h1 h2
        rw [rootCountPrefix_succ rootOf r hi] at h2
        by_cases hj : j = pos
        · subst hj
          have hreq : r = r₀ := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hle := hpref_mono (r.1 + 1) r₀.1 (by omega)
              have hlt' : pos < pref (r.1 + 1) := by
                rw [hpref_succ r]
                have hle_cnt : rootCountPrefix rootOf r (i + 1) ≤ rootCountPrefix rootOf r n := by
                  unfold rootCountPrefix
                  exact Finset.card_le_card (fun v hv ↦ by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                    exact ⟨v.2, hv.2⟩)
                rw [rootCountPrefix_succ rootOf r hi] at hle_cnt
                omega
              omega
            · have hle := hpref_mono (r₀.1 + 1) r.1 (by omega)
              omega
          subst hreq
          have hval : mem' (partBase + n + pos) = i := by
            dsimp only [mem']
            rw [Function.update_of_ne (by omega), Function.update_self]
          refine ⟨by omega, ?_⟩
          have hfin : (⟨mem' (partBase + n + pos), by omega⟩ : Fin n) = ⟨i, hi⟩ :=
            Fin.ext hval
          rw [hfin]
        · have hj_old : j < pref r.1 + rootCountPrefix rootOf r i := by
            by_cases heq : r₀ = r
            · subst heq
              simp only [show rootOf ⟨i, hi⟩ = r₀ from rfl, ↓reduceIte] at h2
              omega
            · simp only [show rootOf ⟨i, hi⟩ ≠ r from heq, ↓reduceIte, Nat.add_zero] at h2
              exact h2
          have hj_lt_n : j < n := by
            have hle_cnt : rootCountPrefix rootOf r i ≤ rootCountPrefix rootOf r n := by
              unfold rootCountPrefix
              exact Finset.card_le_card (fun v hv ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact ⟨v.2, hv.2⟩)
            have h1' := hpref_le (r.1 + 1) (by omega)
            have h2' := hpref_succ r
            omega
          have hval : mem' (partBase + n + j) = st.mem (partBase + n + j) := by
            dsimp only [mem']
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          obtain ⟨hv, hrv⟩ := hdom r j h1 hj_old
          refine ⟨by omega, ?_⟩
          have hfin : (⟨mem' (partBase + n + j), by omega⟩ : Fin n) =
              ⟨st.mem (partBase + n + j), hv.trans_le (by omega)⟩ := Fin.ext hval
          rw [hfin, hrv]
      have hsurj' : ∀ v : Fin n, v.1 < i + 1 → ∃ j, pref (rootOf v).1 ≤ j ∧
          j < pref (rootOf v).1 + rootCountPrefix rootOf (rootOf v) (i + 1) ∧
          mem' (partBase + n + j) = v.1 := by
        intro v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
        · obtain ⟨j, h1, h2, h3⟩ := hsurj v hlt
          have hne_pos : j ≠ pos := by
            intro hj
            subst hj
            have hreq : rootOf v = r₀ := by
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
              · have hle := hpref_mono ((rootOf v).1 + 1) r₀.1 (by omega)
                have hlt'' : pos < pref ((rootOf v).1 + 1) := by
                  rw [hpref_succ (rootOf v)]
                  have hle_cnt : rootCountPrefix rootOf (rootOf v) i ≤
                      rootCountPrefix rootOf (rootOf v) n := by
                    unfold rootCountPrefix
                    exact Finset.card_le_card (fun x hx ↦ by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                      exact ⟨x.2, hx.2⟩)
                  omega
                omega
              · have hle := hpref_mono (r₀.1 + 1) (rootOf v).1 (by omega)
                omega
            rw [hreq] at h2
            omega
          have hj_lt_n : j < n := by
            have hle_cnt : rootCountPrefix rootOf (rootOf v) i ≤
                rootCountPrefix rootOf (rootOf v) n := by
              unfold rootCountPrefix
              exact Finset.card_le_card (fun x hx ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact ⟨x.2, hx.2⟩)
            have h1' := hpref_le ((rootOf v).1 + 1) (by omega)
            have h2' := hpref_succ (rootOf v)
            omega
          have hcnt_mono : rootCountPrefix rootOf (rootOf v) i ≤
              rootCountPrefix rootOf (rootOf v) (i + 1) := by
            rw [rootCountPrefix_succ rootOf (rootOf v) hi]; omega
          refine ⟨j, h1, by omega, ?_⟩
          dsimp only [mem']
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h3]
        · have hv' : v = ⟨i, hi⟩ := Fin.ext heq
          subst hv'
          refine ⟨pos, ?_, ?_, ?_⟩
          · change pref r₀.1 ≤ pos; omega
          · change pos < pref r₀.1 + rootCountPrefix rootOf r₀ (i + 1)
            rw [rootCountPrefix_succ rootOf r₀ hi]
            simp only [show rootOf ⟨i, hi⟩ = r₀ from rfl, ↓reduceIte]
            omega
          · dsimp only [mem']
            rw [Function.update_of_ne (by omega), Function.update_self]
      obtain ⟨hfr', hdom_end, hsurj_end, hpres'⟩ := ih (i + 1) ⟨mem', st.frontier⟩ (by omega)
        hrt' hcur' hdom' hsurj'
      refine ⟨hfr', hdom_end, hsurj_end, fun a ha1 ha2 ↦ ?_⟩
      rw [hpres' a ha1 ha2]
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  obtain ⟨hfr₃, hdom₃, hsurj₃, hpres₃⟩ := hphase3 n 0 s₂ (Nat.zero_add _) hrt₂ hcur₂
    (fun r j h1 h2 ↦ by rw [rootCountPrefix_zero] at h2; omega)
    (fun v hv ↦ by omega)
  set t := (Memory.spec 0).clientState s₂ (iterate backfillPartStep ((n, partBase), auxBase) n 0)
  have hpres_all : ∀ a, (a < partBase + n ∨ partBase + 4 * n ≤ a) →
      (a < auxBase ∨ auxBase + 2 * n ≤ a) → t.mem a = s.mem a := by
    intro a ha1 ha2
    rw [hpres₃ a (by omega) (by omega),
      hpres₂ a (fun j _ _ ↦ ⟨by omega, by omega, by omega⟩),
      hpres₁ a (by omega), hpres₀ a (by omega)]
  have hstart_t : ∀ r : Fin n, t.mem (partBase + 2 * n + r.1) = pref r.1 := fun r ↦ by
    rw [hpres₃ (partBase + 2 * n + r.1) (by omega) (by omega), (hset₂ r (Nat.zero_le _)).1]
  have hend_t : ∀ r : Fin n, t.mem (partBase + 3 * n + r.1) = pref (r.1 + 1) := fun r ↦ by
    rw [hpres₃ (partBase + 3 * n + r.1) (by omega) (by omega), (hset₂ r (Nat.zero_le _)).2.2]
  have hex_bucket : ∀ j < n, ∃ r : Fin n, pref r.1 ≤ j ∧ j < pref (r.1 + 1) := by
    intro j hj
    have haux : ∀ m, m ≤ n → j < pref m → ∃ r : Fin n, r.1 < m ∧ pref r.1 ≤ j ∧
        j < pref (r.1 + 1) := by
      intro m
      induction m with
      | zero => intro _ hlt; rw [hpref_zero] at hlt; omega
      | succ m ih =>
        intro hm hlt
        by_cases hlt' : j < pref m
        · obtain ⟨r, hr, h1, h2⟩ := ih (by omega) hlt'
          exact ⟨r, by omega, h1, h2⟩
        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self _, by dsimp only; omega, by dsimp only; exact hlt⟩
    obtain ⟨r, _, h1, h2⟩ := haux n le_rfl (hpref_n.symm ▸ hj)
    exact ⟨r, h1, h2⟩
  have hverts_lt : ∀ j < n, t.mem (partBase + n + j) < n := by
    intro j hj
    obtain ⟨r, h1, h2⟩ := hex_bucket j hj
    exact (hdom₃ r j h1 h2).1
  have hverts_inj : ∀ j₁ < n, ∀ j₂ < n,
      t.mem (partBase + n + j₁) = t.mem (partBase + n + j₂) → j₁ = j₂ := by
    let f : Fin n → Fin n := fun j ↦ ⟨t.mem (partBase + n + j.1), hverts_lt j.1 j.2⟩
    have hsurj_f : Function.Surjective f := by
      intro v
      obtain ⟨j, h1, h2, h3⟩ := hsurj₃ v
      have hj : j < n := lt_of_lt_of_le h2 (hpref_le ((rootOf v).1 + 1) (by omega))
      exact ⟨⟨j, hj⟩, Fin.ext h3⟩
    have hinj_f : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj_f
    intro j₁ hj₁ j₂ hj₂ heq
    have hf : f ⟨j₁, hj₁⟩ = f ⟨j₂, hj₂⟩ := Fin.ext heq
    exact congrArg Fin.val (hinj_f hf)
  refine ⟨hfr₃.trans (hfr₂.trans (hfr₁.trans hfr₀)), ?_, hpres_all⟩
  exact
    { root_eq := fun v ↦ by
        rw [hpres_all (partBase + v.1) (by omega) (by omega), hroot v]
      root_idem := hidem
      verts_lt := hverts_lt
      verts_inj := hverts_inj
      start_le_end := fun r ↦ by
        rw [hstart_t r, hend_t r]
        exact hpref_mono r.1 (r.1 + 1) (Nat.le_succ _)
      end_le_n := fun r ↦ by
        rw [hend_t r]
        exact hpref_le (r.1 + 1) (by omega)
      slice_iff := fun r _ j hj ↦ by
        rw [hstart_t r, hend_t r]
        constructor
        · rintro ⟨h1, h2⟩
          exact (hdom₃ r j h1 h2).2
        · intro heq
          obtain ⟨r', h1, h2⟩ := hex_bucket j hj
          have hr' : rootOf ⟨t.mem (partBase + n + j), hverts_lt j hj⟩ = r' :=
            (hdom₃ r' j h1 h2).2
          have : r' = r := hr'.symm.trans heq
          subst this
          exact ⟨h1, h2⟩ }

end Papers.arxiv_2401_07341
