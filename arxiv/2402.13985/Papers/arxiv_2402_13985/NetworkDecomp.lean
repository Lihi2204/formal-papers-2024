module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.BallIso

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Rozhoň–Ghaffari Network Decomposition (Correctness)

This module implements the deterministic Rozhoň–Ghaffari network decomposition (`rgDecompColor`,
`rgDecompCid`) and proves that for any `1 ≤ b` and injective `b`-bit vertex identifiers
`id : V → ℕ` (`∀ v, id v < 2 ^ b`), it produces a `(b + 1, 6 * b ^ 3)`-network decomposition
(`rgDecomp_isNetworkDecomposition`). Its `O(b ^ 7)` `LOCAL` locality is proved in
`NetworkDecompLocality.lean`.
-/

public section

namespace Papers.arxiv_2402_13985

section RozhonGhaffari

/-- A `(c, d)`-network decomposition of a simple graph `H`: every vertex receives a color `< c` and
a cluster ID such that adjacent vertices of the same color share the same cluster ID, and every two
vertices in the same cluster lie at distance at most `d` in `H` (weak diameter `≤ d`). -/
def IsNetworkDecomposition {V : Type*} (H : SimpleGraph V) (c d : ℕ)
    (color : V → ℕ) (cid : V → ℕ) : Prop :=
  (∀ v, color v < c) ∧
  (∀ u v, H.Adj u v → color u = color v → cid u = cid v) ∧
  (∀ u v, color u = color v → cid u = cid v → H.edist u v ≤ (d : ℕ∞))

/-- Characterization of `IsNetworkDecomposition`. -/
theorem isNetworkDecomposition_iff {V : Type*} {H : SimpleGraph V} {c d : ℕ}
    {color cid : V → ℕ} :
    IsNetworkDecomposition H c d color cid ↔
      (∀ v, color v < c) ∧
      (∀ u v, H.Adj u v → color u = color v → cid u = cid v) ∧
      (∀ u v, color u = color v → cid u = cid v → H.edist u v ≤ (d : ℕ∞)) :=
  Iff.rfl

/-- Inner per-vertex state during a single color phase of Rozhoň–Ghaffari. -/
structure RGPhaseState where
  /-- Whether the vertex is still alive (not yet killed in this color phase and not yet colored). -/
  active : Bool
  /-- Current cluster identifier (initially `id v`). -/
  cid : ℕ
  /-- Whether the vertex's Red cluster has stopped growing in the current bit-phase. -/
  stopped : Bool
deriving DecidableEq

/-- Outer per-vertex state across the `b + 1` color phases of Rozhoň–Ghaffari. -/
structure RGGlobalState where
  /-- Final assigned color (`none` if not yet colored). -/
  color : Option ℕ
  /-- Final cluster identifier (valid once `color` is `some _`). -/
  cid : ℕ
deriving DecidableEq

/-- Number of growth steps per bit-phase in Rozhoň–Ghaffari: `2 * b ^ 2 + 1`. -/
@[expose] def rgStepsPerBit (b : ℕ) : ℕ := 2 * b ^ 2 + 1

/-- Maximum cluster radius within a single color phase: `b * (2 * b ^ 2 + 1)`. -/
@[expose] def rgRadMax (b : ℕ) : ℕ := b * rgStepsPerBit b

/-- Formula for `rgRadMax`. -/
theorem rgRadMax_eq (b : ℕ) : rgRadMax b = b * rgStepsPerBit b := rfl

/-- Per-step locality overhead in `H`: `2 * rgRadMax b + 3`. -/
@[expose] def rgStepRadius (b : ℕ) : ℕ := 2 * rgRadMax b + 3

/-- Formula for `rgStepRadius`. -/
theorem rgStepRadius_eq (b : ℕ) : rgStepRadius b = 2 * rgRadMax b + 3 := rfl

/-- Total `LOCAL` radius in `H` of the deterministic Rozhoň–Ghaffari network decomposition:
`(b + 1) * b * (2 * b ^ 2 + 1) * (2 * b * (2 * b ^ 2 + 1) + 3) = O(b ^ 7)`. -/
@[expose] def rgRadius (b : ℕ) : ℕ :=
  (b + 1) * (b * (rgStepsPerBit b * rgStepRadius b))

/-- Polynomial upper bound `rgRadius b ≤ 54 * b ^ 7` for `1 ≤ b`. -/
theorem rgRadius_le {b : ℕ} (hb : 1 ≤ b) : rgRadius b ≤ 54 * b ^ 7 := by
  have hb2 : 1 ≤ b ^ 2 := by nlinarith
  have hb3 : 1 ≤ b ^ 3 := by nlinarith
  have h1 : b + 1 ≤ 2 * b := by omega
  have h2 : rgStepsPerBit b ≤ 3 * b ^ 2 := by unfold rgStepsPerBit; omega
  have h3 : rgStepRadius b ≤ 9 * b ^ 3 := by
    unfold rgStepRadius rgRadMax rgStepsPerBit
    nlinarith
  unfold rgRadius
  calc (b + 1) * (b * (rgStepsPerBit b * rgStepRadius b))
      ≤ (2 * b) * (b * ((3 * b ^ 2) * (9 * b ^ 3))) := by gcongr
    _ = 54 * b ^ 7 := by ring

/-- Weak-diameter upper bound `2 * rgRadMax b ≤ 6 * b ^ 3` for `1 ≤ b`. -/
theorem two_mul_rgRadMax_le {b : ℕ} (hb : 1 ≤ b) : 2 * rgRadMax b ≤ 6 * b ^ 3 := by
  unfold rgRadMax rgStepsPerBit
  nlinarith

/-- Predicate: `v` is an active, unstopped Red vertex in bit-phase `bit`. -/
@[expose] def rgIsActiveRed {V : Type*} (st : V → RGPhaseState) (bit : ℕ) (v : V) : Bool :=
  (st v).active && !(st v).stopped && !Nat.testBit (st v).cid bit

/-- Pointwise evaluation of `rgIsActiveRed`. -/
theorem rgIsActiveRed_eq {V : Type*} (st : V → RGPhaseState) (bit : ℕ) (v : V) :
    rgIsActiveRed st bit v = ((st v).active && !(st v).stopped && !Nat.testBit (st v).cid bit) :=
  rfl

/-- Active unstopped Red vertices are active. -/
theorem rgIsActiveRed_active {V : Type*} {st : V → RGPhaseState} {bit : ℕ} {v : V}
    (h : rgIsActiveRed st bit v = true) : (st v).active = true := by
  simp only [rgIsActiveRed, Bool.and_eq_true] at h
  exact h.1.1

/-- Predicate: `v` is an active Blue vertex in bit-phase `bit`. -/
@[expose] def rgIsActiveBlue {V : Type*} (st : V → RGPhaseState) (bit : ℕ) (v : V) : Bool :=
  (st v).active && Nat.testBit (st v).cid bit

/-- Pointwise evaluation of `rgIsActiveBlue`. -/
theorem rgIsActiveBlue_eq {V : Type*} (st : V → RGPhaseState) (bit : ℕ) (v : V) :
    rgIsActiveBlue st bit v = ((st v).active && Nat.testBit (st v).cid bit) := rfl

/-- Cluster ID proposed to by an active Blue vertex `u` (the cluster ID of its minimum-ID active
unstopped Red neighbor, or `none` if none exists). -/
@[expose] noncomputable def rgProposesTo {V : Type*} [Fintype V] (H : SimpleGraph V) (id : V → ℕ)
    (bit : ℕ) (st : V → RGPhaseState) (u : V) : Option ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel H.Adj
  if rgIsActiveBlue st bit u then
    let reds := Finset.univ.filter fun w => H.Adj u w ∧ rgIsActiveRed st bit w = true
    if h : (reds.image id).Nonempty then
      let m := (reds.image id).min' h
      let hw : ∃ w ∈ reds, id w = m := by
        obtain ⟨w, hw, hwm⟩ := Finset.mem_image.mp (Finset.min'_mem (reds.image id) h)
        exact ⟨w, hw, hwm⟩
      some (st (Classical.choose hw)).cid
    else none
  else none

/-- Local congruence for `rgProposesTo`: equal on any two vertices with identical states and
matching active-Red neighbor ID/cluster pairs. -/
theorem rgProposesTo_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {id₁ : V₁ → ℕ} {id₂ : V₂ → ℕ}
    {bit : ℕ} {st₁ : V₁ → RGPhaseState} {st₂ : V₂ → RGPhaseState} {u₁ : V₁} {u₂ : V₂}
    (hst : st₁ u₁ = st₂ u₂)
    (h12 : ∀ w₁, H₁.Adj u₁ w₁ → rgIsActiveRed st₁ bit w₁ = true →
      ∃ w₂, H₂.Adj u₂ w₂ ∧ rgIsActiveRed st₂ bit w₂ = true ∧
        id₁ w₁ = id₂ w₂ ∧ (st₁ w₁).cid = (st₂ w₂).cid)
    (h21 : ∀ w₂, H₂.Adj u₂ w₂ → rgIsActiveRed st₂ bit w₂ = true →
      ∃ w₁, H₁.Adj u₁ w₁ ∧ rgIsActiveRed st₁ bit w₁ = true ∧
        id₁ w₁ = id₂ w₂ ∧ (st₁ w₁).cid = (st₂ w₂).cid)
    (hid₂ : Function.Injective id₂) :
    rgProposesTo H₁ id₁ bit st₁ u₁ = rgProposesTo H₂ id₂ bit st₂ u₂ := by
  dsimp only [rgProposesTo]
  have hblue : rgIsActiveBlue st₁ bit u₁ = rgIsActiveBlue st₂ bit u₂ := by
    simp [rgIsActiveBlue, hst]
  rw [hblue]
  split_ifs with hb hne₁ hne₂ hne₂
  · generalize_proofs hw₁ hw₂
    have hspec₁ := Classical.choose_spec hw₁
    have hspec₂ := Classical.choose_spec hw₂
    have hm : Finset.min' _ hne₁ = Finset.min' _ hne₂ := by
      congr 1
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w₁, ⟨hadj, hred⟩, rfl⟩
        obtain ⟨w₂, hadj₂, hred₂, hid_eq, _⟩ := h12 w₁ hadj hred
        exact ⟨w₂, ⟨hadj₂, hred₂⟩, hid_eq.symm⟩
      · rintro ⟨w₂, ⟨hadj, hred⟩, rfl⟩
        obtain ⟨w₁, hadj₁, hred₁, hid_eq, _⟩ := h21 w₂ hadj hred
        exact ⟨w₁, ⟨hadj₁, hred₁⟩, hid_eq⟩
    have hmem₁ : H₁.Adj u₁ (Classical.choose hw₁) ∧
        rgIsActiveRed st₁ bit (Classical.choose hw₁) = true := by
      set w₁ := Classical.choose hw₁
      have h : w₁ ∈ _ := hspec₁.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    obtain ⟨w₂, hadj₂, hred₂, hid_eq, hcid_eq⟩ := h12 _ hmem₁.1 hmem₁.2
    have hw₂_eq : w₂ = Classical.choose hw₂ :=
      hid₂ ((hid_eq.symm.trans hspec₁.2).trans (hm.trans hspec₂.2.symm))
    exact congrArg some (hcid_eq.trans (congrArg (fun x => (st₂ x).cid) hw₂_eq))
  · exfalso
    obtain ⟨k, hk⟩ := hne₁
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨w₁, ⟨hadj, hred⟩, rfl⟩ := hk
    obtain ⟨w₂, hadj₂, hred₂, _, _⟩ := h12 w₁ hadj hred
    apply hne₂
    refine ⟨id₂ w₂, ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w₂, ⟨hadj₂, hred₂⟩, rfl⟩
  · exfalso
    obtain ⟨k, hk⟩ := hne₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨w₂, ⟨hadj, hred⟩, rfl⟩ := hk
    obtain ⟨w₁, hadj₁, hred₁, _, _⟩ := h21 w₂ hadj hred
    apply hne₁
    refine ⟨id₁ w₁, ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w₁, ⟨hadj₁, hred₁⟩, rfl⟩
  · rfl
  · rfl

/-- Active vertices currently belonging to cluster `c`. -/
@[expose] noncomputable def rgClusterOf {V : Type*} [Fintype V] (st : V → RGPhaseState)
    (c : ℕ) : Finset V :=
  let _ := Classical.decEq V
  Finset.univ.filter fun x => (st x).active = true ∧ (st x).cid = c

/-- Membership characterization of `rgClusterOf`. -/
theorem mem_rgClusterOf_iff {V : Type*} [Fintype V] {st : V → RGPhaseState} {c : ℕ} {x : V} :
    x ∈ rgClusterOf st c ↔ (st x).active = true ∧ (st x).cid = c := by
  classical
  simp [rgClusterOf]

/-- Active Blue vertices currently proposing to cluster `c`. -/
@[expose] noncomputable def rgProposersOf {V : Type*} [Fintype V] (H : SimpleGraph V) (id : V → ℕ)
    (bit : ℕ) (st : V → RGPhaseState) (c : ℕ) : Finset V :=
  let _ := Classical.decEq V
  Finset.univ.filter fun u => rgProposesTo H id bit st u = some c

/-- Membership characterization of `rgProposersOf`. -/
theorem mem_rgProposersOf_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {id : V → ℕ}
    {bit : ℕ} {st : V → RGPhaseState} {c : ℕ} {u : V} :
    u ∈ rgProposersOf H id bit st c ↔ rgProposesTo H id bit st u = some c := by
  classical
  simp [rgProposersOf]

/-- Acceptance test for cluster `c`: accept iff `|C| ≤ 2 * b * |P(C)|`. -/
@[expose] noncomputable def rgAccepts {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (st : V → RGPhaseState) (c : ℕ) : Bool :=
  decide ((rgClusterOf st c).card ≤ 2 * b * (rgProposersOf H id bit st c).card)

/-- Evaluation of `rgAccepts`. -/
theorem rgAccepts_eq {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (st : V → RGPhaseState) (c : ℕ) :
    rgAccepts b H id bit st c =
      decide ((rgClusterOf st c).card ≤ 2 * b * (rgProposersOf H id bit st c).card) := rfl

/-- One growth step of Rozhoň–Ghaffari in bit-phase `bit`. -/
@[expose] noncomputable def rgStep {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (st : V → RGPhaseState) (v : V) : RGPhaseState :=
  if rgIsActiveRed st bit v then
    if rgAccepts b H id bit st (st v).cid then st v
    else { st v with stopped := true }
  else if rgIsActiveBlue st bit v then
    match rgProposesTo H id bit st v with
    | none => st v
    | some c =>
        if rgAccepts b H id bit st c then { active := true, cid := c, stopped := false }
        else { st v with active := false }
  else st v

/-- Local congruence for `rgStep`. -/
theorem rgStep_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {b : ℕ} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {id₁ : V₁ → ℕ} {id₂ : V₂ → ℕ}
    {bit : ℕ} {st₁ : V₁ → RGPhaseState} {st₂ : V₂ → RGPhaseState} {u₁ : V₁} {u₂ : V₂}
    (hu : st₁ u₁ = st₂ u₂)
    (hacc_red : rgIsActiveRed st₁ bit u₁ = true →
      rgAccepts b H₁ id₁ bit st₁ (st₁ u₁).cid = rgAccepts b H₂ id₂ bit st₂ (st₂ u₂).cid)
    (hprop : rgProposesTo H₁ id₁ bit st₁ u₁ = rgProposesTo H₂ id₂ bit st₂ u₂)
    (hacc_blue : ∀ c, rgProposesTo H₁ id₁ bit st₁ u₁ = some c →
      rgAccepts b H₁ id₁ bit st₁ c = rgAccepts b H₂ id₂ bit st₂ c) :
    rgStep b H₁ id₁ bit st₁ u₁ = rgStep b H₂ id₂ bit st₂ u₂ := by
  dsimp only [rgStep]
  have hred : rgIsActiveRed st₁ bit u₁ = rgIsActiveRed st₂ bit u₂ := by simp [rgIsActiveRed, hu]
  have hblue : rgIsActiveBlue st₁ bit u₁ = rgIsActiveBlue st₂ bit u₂ := by simp [rgIsActiveBlue, hu]
  by_cases hr : rgIsActiveRed st₁ bit u₁ = true
  · have hr₂ : rgIsActiveRed st₂ bit u₂ = true := hred.symm.trans hr
    rw [ite_eq_left hr, ite_eq_left hr₂, hacc_red hr, hu]
  · have hr₂ : rgIsActiveRed st₂ bit u₂ ≠ true := fun h => hr (hred.trans h)
    rw [ite_eq_right hr, ite_eq_right hr₂]
    by_cases hb : rgIsActiveBlue st₁ bit u₁ = true
    · have hb₂ : rgIsActiveBlue st₂ bit u₂ = true := hblue.symm.trans hb
      rw [ite_eq_left hb, ite_eq_left hb₂]
      cases hp : rgProposesTo H₁ id₁ bit st₁ u₁ with
      | none => rw [← hprop, hp, hu]
      | some c =>
        rw [← hprop, hp]
        dsimp only
        rw [hacc_blue c hp, hu]
    · have hb₂ : rgIsActiveBlue st₂ bit u₂ ≠ true := fun h => hb (hblue.trans h)
      rw [ite_eq_right hb, ite_eq_right hb₂, hu]

/-- Iterate `rgStep` for `t` steps in bit-phase `bit`. -/
@[expose] noncomputable def rgSteps {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) : ℕ → (V → RGPhaseState) → (V → RGPhaseState)
  | 0, st => st
  | t + 1, st => rgStep b H id bit (rgSteps b H id bit t st)

/-- Zero-step equation for `rgSteps`. -/
@[simp] theorem rgSteps_zero {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (st : V → RGPhaseState) :
    rgSteps b H id bit 0 st = st := rfl

/-- Successor-step equation for `rgSteps`. -/
theorem rgSteps_succ {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (t : ℕ) (st : V → RGPhaseState) :
    rgSteps b H id bit (t + 1) st = rgStep b H id bit (rgSteps b H id bit t st) := rfl

/-- Execute one full bit-phase: reset `stopped := false`, then run `rgStepsPerBit b` steps. -/
@[expose] noncomputable def rgBitPhase {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (bit : ℕ) (st : V → RGPhaseState) : V → RGPhaseState :=
  rgSteps b H id bit (rgStepsPerBit b) (fun v => { st v with stopped := false })

/-- Run the first `k` bit-phases (`0, 1, ..., k - 1`) of a color phase. -/
@[expose] noncomputable def rgBitPhases {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) : ℕ → (V → RGPhaseState) → (V → RGPhaseState)
  | 0, st => st
  | k + 1, st => rgBitPhase b H id k (rgBitPhases b H id k st)

/-- Zero-phase equation for `rgBitPhases`. -/
@[simp] theorem rgBitPhases_zero {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (st : V → RGPhaseState) :
    rgBitPhases b H id 0 st = st := rfl

/-- Successor-phase equation for `rgBitPhases`. -/
theorem rgBitPhases_succ {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (k : ℕ) (st : V → RGPhaseState) :
    rgBitPhases b H id (k + 1) st = rgBitPhase b H id k (rgBitPhases b H id k st) := rfl

/-- Execute color phase `p`, updating the outer `RGGlobalState`. -/
@[expose] noncomputable def rgColorPhase {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (p : ℕ) (g : V → RGGlobalState) : V → RGGlobalState :=
  let st0 : V → RGPhaseState := fun v =>
    { active := (g v).color.isNone, cid := id v, stopped := false }
  let stEnd := rgBitPhases b H id b st0
  fun v =>
    if (g v).color.isSome then g v
    else if (stEnd v).active then { color := some p, cid := (stEnd v).cid }
    else g v

/-- Evaluation of `rgColorPhase` at a vertex `v`. -/
theorem rgColorPhase_eq {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (p : ℕ) (g : V → RGGlobalState) (v : V) :
    rgColorPhase b H id p g v =
      let stEnd := rgBitPhases b H id b
        (fun w => { active := (g w).color.isNone, cid := id w, stopped := false })
      if (g v).color.isSome then g v
      else if (stEnd v).active then { color := some p, cid := (stEnd v).cid }
      else g v := rfl

/-- Run the first `m` color phases (`0, 1, ..., m - 1`). -/
@[expose] noncomputable def rgRun {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) : ℕ → (V → RGGlobalState)
  | 0 => fun v => { color := none, cid := id v }
  | m + 1 => rgColorPhase b H id m (rgRun b H id m)

/-- Zero-phase equation for `rgRun`. -/
@[simp] theorem rgRun_zero {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (v : V) :
    rgRun b H id 0 v = { color := none, cid := id v } := rfl

/-- Successor-phase equation for `rgRun`. -/
theorem rgRun_succ {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (m : ℕ) :
    rgRun b H id (m + 1) = rgColorPhase b H id m (rgRun b H id m) := rfl

/-- Color assigned to vertex `v` by the deterministic Rozhoň–Ghaffari network decomposition. -/
@[expose] noncomputable def rgDecompColor {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (v : V) : ℕ :=
  ((rgRun b H id (b + 1) v).color).getD 0

/-- Cluster ID assigned to vertex `v` by the deterministic Rozhoň–Ghaffari network decomposition. -/
@[expose] noncomputable def rgDecompCid {V : Type*} [Fintype V] (b : ℕ) (H : SimpleGraph V)
    (id : V → ℕ) (v : V) : ℕ :=
  (rgRun b H id (b + 1) v).cid

/-! #### Structural Invariants of `rgStep` -/

theorem rgProposesTo_some_exists {V : Type*} [Fintype V] {H : SimpleGraph V} {id : V → ℕ}
    {bit : ℕ} {st : V → RGPhaseState} {u : V} {c : ℕ}
    (h : rgProposesTo H id bit st u = some c) :
    rgIsActiveBlue st bit u = true ∧
    ∃ w : V, H.Adj u w ∧ rgIsActiveRed st bit w = true ∧ (st w).cid = c := by
  classical
  dsimp only [rgProposesTo] at h
  split_ifs at h with hblue hne
  · cases h
    let reds := Finset.univ.filter fun w => H.Adj u w ∧ rgIsActiveRed st bit w = true
    have hspec := Classical.choose_spec
      (show ∃ w ∈ reds, id w = (reds.image id).min' hne from by
        obtain ⟨w, hw, hwm⟩ := Finset.mem_image.mp (Finset.min'_mem (reds.image id) hne)
        exact ⟨w, hw, hwm⟩)
    have hmem : Classical.choose _ ∈ reds := hspec.1
    rw [Finset.mem_filter] at hmem
    exact ⟨hblue, Classical.choose _, hmem.2.1, hmem.2.2, rfl⟩

private lemma rgProposesTo_ne_none_of_adj_red {V : Type*} [Fintype V] {H : SimpleGraph V}
    {id : V → ℕ} {bit : ℕ} {st : V → RGPhaseState} {u w : V}
    (hblue : rgIsActiveBlue st bit u = true) (hred : rgIsActiveRed st bit w = true)
    (huw : H.Adj u w) :
    ∃ c : ℕ, rgProposesTo H id bit st u = some c := by
  classical
  dsimp only [rgProposesTo]
  have hne :
      ((Finset.univ.filter fun x => H.Adj u x ∧ rgIsActiveRed st bit x = true).image id).Nonempty :=
    ⟨id w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hred⟩, rfl⟩⟩
  simp only [hblue, ↓reduceIte, hne, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Radius invariant: every active vertex `v` belongs to a cluster whose root `r` has `id r = cid`
and `H.edist r v ≤ rad`. -/
@[expose] def RGHasRadiusBound {V : Type*} (H : SimpleGraph V) (id : V → ℕ) (rad : ℕ)
    (st : V → RGPhaseState) : Prop :=
  ∀ v : V, (st v).active = true → ∃ r : V, id r = (st v).cid ∧ H.edist r v ≤ (rad : ℕ∞)

private lemma hasRadiusBound_rgStep {V : Type*} [Fintype V] {b rad : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit : ℕ} {st : V → RGPhaseState}
    (hinv : RGHasRadiusBound H id rad st) :
    RGHasRadiusBound H id (rad + 1) (rgStep b H id bit st) := by
  intro v hv
  dsimp only [rgStep] at hv ⊢
  split_ifs at hv ⊢ with hred hacc hblue
  · obtain ⟨r, hr, hd⟩ := hinv v hv
    exact ⟨r, hr, hd.trans (by exact_mod_cast Nat.le_succ rad)⟩
  · obtain ⟨r, hr, hd⟩ := hinv v hv
    exact ⟨r, hr, hd.trans (by exact_mod_cast Nat.le_succ rad)⟩
  · cases hprop : rgProposesTo H id bit st v with
    | none =>
      rw [hprop] at hv
      obtain ⟨r, hr, hd⟩ := hinv v hv
      exact ⟨r, hr, hd.trans (by exact_mod_cast Nat.le_succ rad)⟩
    | some c =>
      rw [hprop] at hv
      dsimp only at hv ⊢
      split_ifs at hv ⊢ with hacc'
      · obtain ⟨_, w, hvw, hwred, hwc⟩ := rgProposesTo_some_exists hprop
        have hwact : (st w).active = true := by
          simp only [rgIsActiveRed, Bool.and_eq_true] at hwred; exact hwred.1.1
        obtain ⟨r, hr, hd⟩ := hinv w hwact
        refine ⟨r, hr.trans hwc, ?_⟩
        calc H.edist r v ≤ H.edist r w + H.edist w v := H.edist_triangle
          _ ≤ (rad : ℕ∞) + 1 :=
            add_le_add hd (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hvw.symm))
          _ = ((rad + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  · obtain ⟨r, hr, hd⟩ := hinv v hv
    exact ⟨r, hr, hd.trans (by exact_mod_cast Nat.le_succ rad)⟩

theorem hasRadiusBound_rgSteps {V : Type*} [Fintype V] {b rad : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit t : ℕ} {st : V → RGPhaseState}
    (hinv : RGHasRadiusBound H id rad st) :
    RGHasRadiusBound H id (rad + t) (rgSteps b H id bit t st) := by
  induction t with
  | zero => simpa [rgSteps] using hinv
  | succ t ih =>
    simpa [rgSteps, Nat.add_assoc] using hasRadiusBound_rgStep (b := b) (bit := bit) ih

theorem hasRadiusBound_rgBitPhases {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {st : V → RGPhaseState} (h0 : RGHasRadiusBound H id 0 st) (k : ℕ) :
    RGHasRadiusBound H id (k * rgStepsPerBit b) (rgBitPhases b H id k st) := by
  induction k with
  | zero => simpa [rgBitPhases] using h0
  | succ k ih =>
    have hreset : RGHasRadiusBound H id (k * rgStepsPerBit b)
        (fun v => { rgBitPhases b H id k st v with stopped := false }) := fun v hv => ih v hv
    simpa [rgBitPhases, rgBitPhase, Nat.add_mul, Nat.one_mul] using
      hasRadiusBound_rgSteps (b := b) (bit := k) (t := rgStepsPerBit b) hreset

/-- `rgStep` monotonicity of activity: inactive vertices stay inactive. -/
private lemma rgStep_active_imp {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V} {id : V → ℕ}
    {bit : ℕ} {st : V → RGPhaseState} {v : V}
    (h : (rgStep b H id bit st v).active = true) : (st v).active = true := by
  dsimp only [rgStep] at h
  split_ifs at h with hred hacc hblue
  · exact h
  · exact h
  · simp only [rgIsActiveBlue, Bool.and_eq_true] at hblue; exact hblue.1
  · exact h

/-- `rgSteps` monotonicity of activity. -/
private lemma rgSteps_active_imp {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V} {id : V → ℕ}
    {bit t : ℕ} {st : V → RGPhaseState} {v : V}
    (h : (rgSteps b H id bit t st v).active = true) : (st v).active = true := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (rgStep_active_imp h)

/-- Active Red vertices never lose activity, never change `cid`, and once stopped remain stopped. -/
private lemma rgStep_of_red {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V} {id : V → ℕ}
    {bit : ℕ} {st : V → RGPhaseState} {v : V}
    (hact : (st v).active = true) (hbit : Nat.testBit (st v).cid bit = false) :
    (rgStep b H id bit st v).active = true ∧
    (rgStep b H id bit st v).cid = (st v).cid ∧
    ((st v).stopped = true → (rgStep b H id bit st v).stopped = true) ∧
    ((st v).stopped = false →
      (rgStep b H id bit st v).stopped = !rgAccepts b H id bit st (st v).cid) := by
  have hnb : rgIsActiveBlue st bit v = false := by simp [rgIsActiveBlue, hbit]
  cases hst : (st v).stopped
  · have hred : rgIsActiveRed st bit v = true := by simp [rgIsActiveRed, hact, hst, hbit]
    dsimp only [rgStep]
    simp only [hred, ↓reduceIte]
    cases hacc : rgAccepts b H id bit st (st v).cid <;> simp [hact, hst]
  · have hnr : rgIsActiveRed st bit v = false := by simp [rgIsActiveRed, hst]
    dsimp only [rgStep]
    simp [hnr, hnb, hact, hst]

/-- Active Blue vertices either stay Blue with the same `cid`, become active unstopped Red with
some cluster's `cid`, or become inactive (killed). -/
private lemma rgStep_of_blue {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V} {id : V → ℕ}
    {bit : ℕ} {st : V → RGPhaseState} {v : V}
    (hact : (st v).active = true) (hbit : Nat.testBit (st v).cid bit = true) :
    (rgProposesTo H id bit st v = none ∧ rgStep b H id bit st v = st v) ∨
    (∃ c, rgProposesTo H id bit st v = some c ∧ Nat.testBit c bit = false ∧
      ((rgAccepts b H id bit st c = true ∧
        rgStep b H id bit st v = { active := true, cid := c, stopped := false }) ∨
       (rgAccepts b H id bit st c = false ∧
        rgStep b H id bit st v = { st v with active := false }))) := by
  have hnr : rgIsActiveRed st bit v = false := by simp [rgIsActiveRed, hbit]
  have hbl : rgIsActiveBlue st bit v = true := by simp [rgIsActiveBlue, hact, hbit]
  dsimp only [rgStep]
  simp only [hnr, Bool.false_eq_true, ↓reduceIte, hbl]
  cases hprop : rgProposesTo H id bit st v with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some c =>
    obtain ⟨_, w, _, hwred, hwc⟩ := rgProposesTo_some_exists hprop
    have hcbit : Nat.testBit c bit = false := by
      simp only [rgIsActiveRed, Bool.and_eq_true, Bool.not_eq_true'] at hwred
      rw [← hwc]; exact hwred.2
    right
    refine ⟨c, rfl, hcbit, ?_⟩
    cases hacc : rgAccepts b H id bit st c <;> simp [hacc]

/-- Uniform-stopped invariant: all active Red vertices with the same `cid` share `stopped`. -/
private def UniformStopped {V : Type*} (bit : ℕ) (st : V → RGPhaseState) : Prop :=
  ∀ u v : V, (st u).active = true → (st v).active = true →
    Nat.testBit (st u).cid bit = false → (st u).cid = (st v).cid →
    (st u).stopped = (st v).stopped

private lemma uniformStopped_rgStep {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit : ℕ} {st : V → RGPhaseState} (hinv : UniformStopped bit st) :
    UniformStopped bit (rgStep b H id bit st) := by
  intro u v hu hv hubit hcid
  have hu0 := rgStep_active_imp hu
  have hv0 := rgStep_active_imp hv
  have hcase : ∀ x, (rgStep b H id bit st x).active = true →
      Nat.testBit (rgStep b H id bit st x).cid bit = false →
      ((st x).active = true ∧ (st x).cid = (rgStep b H id bit st x).cid ∧
        Nat.testBit (st x).cid bit = false ∧
        (((st x).stopped = true ∧ (rgStep b H id bit st x).stopped = true) ∨
         ((st x).stopped = false ∧
           (rgStep b H id bit st x).stopped = !rgAccepts b H id bit st (st x).cid))) ∨
      (∃ w, rgIsActiveRed st bit w = true ∧ (st w).cid = (rgStep b H id bit st x).cid ∧
        rgAccepts b H id bit st (st w).cid = true ∧ (rgStep b H id bit st x).stopped = false) := by
    intro x hx hxbit
    have hx0 := rgStep_active_imp hx
    cases hxb0 : Nat.testBit (st x).cid bit with
    | false =>
      obtain ⟨_, hxc, hs1, hs2⟩ := rgStep_of_red (b := b) (H := H) (id := id) hx0 hxb0
      left
      refine ⟨hx0, hxc.symm, rfl, ?_⟩
      cases hsx : (st x).stopped
      · exact Or.inr ⟨rfl, hs2 hsx⟩
      · exact Or.inl ⟨rfl, hs1 hsx⟩
    | true =>
      rcases rgStep_of_blue (b := b) (H := H) (id := id) hx0 hxb0 with ⟨_, hstx⟩ |
        ⟨c, hprop, _, ⟨hacc, hstx⟩ | ⟨_, hstx⟩⟩
      · rw [hstx] at hxbit; rw [hxb0] at hxbit; cases hxbit
      · right
        obtain ⟨_, w, _, hwred, hwc⟩ := rgProposesTo_some_exists hprop
        rw [hstx]
        exact ⟨w, hwred, hwc, hwc.symm ▸ hacc, rfl⟩
      · rw [hstx] at hx; cases hx
  have hvbit : Nat.testBit (rgStep b H id bit st v).cid bit = false := hcid ▸ hubit
  rcases hcase u hu hubit with ⟨hu0', huc, hub0, ⟨hus, hus'⟩ | ⟨hus, hus'⟩⟩ |
      ⟨wu, hwured, hwuc, hwuacc, hus'⟩ <;>
    rcases hcase v hv hvbit with ⟨hv0', hvc, hvb0, ⟨hvs, hvs'⟩ | ⟨hvs, hvs'⟩⟩ |
      ⟨wv, hwvred, hwvc, hwvacc, hvs'⟩
  · rw [hus', hvs']
  · have h := hinv u v hu0' hv0' hub0 (huc.trans (hcid.trans hvc.symm))
    rw [hus, hvs] at h; cases h
  · have hwvact : (st wv).active = true := by
      simp only [rgIsActiveRed, Bool.and_eq_true] at hwvred; exact hwvred.1.1
    have hwvst : (st wv).stopped = false := by
      simp only [rgIsActiveRed, Bool.and_eq_true, Bool.not_eq_true'] at hwvred; exact hwvred.1.2
    have h := hinv u wv hu0' hwvact hub0 (huc.trans (hcid.trans hwvc.symm))
    rw [hus, hwvst] at h; cases h
  · have h := hinv u v hu0' hv0' hub0 (huc.trans (hcid.trans hvc.symm))
    rw [hus, hvs] at h; cases h
  · rw [hus', hvs', huc, hvc, hcid]
  · rw [hus', hvs', huc, hcid, ← hwvc, hwvacc]; rfl
  · have hwuact : (st wu).active = true := by
      simp only [rgIsActiveRed, Bool.and_eq_true] at hwured; exact hwured.1.1
    have hwust : (st wu).stopped = false := by
      simp only [rgIsActiveRed, Bool.and_eq_true, Bool.not_eq_true'] at hwured; exact hwured.1.2
    have h := hinv v wu hv0' hwuact hvb0 (hvc.trans (hcid.symm.trans hwuc.symm))
    rw [hvs, hwust] at h; cases h
  · rw [hus', hvs', hvc, ← hcid, ← hwuc, hwuacc]; rfl
  · rw [hus', hvs']

private lemma uniformStopped_rgSteps {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit t : ℕ} {st : V → RGPhaseState} (hinv : UniformStopped bit st) :
    UniformStopped bit (rgSteps b H id bit t st) := by
  induction t with
  | zero => exact hinv
  | succ t ih => exact uniformStopped_rgStep ih

/-! #### Termination of Red Clusters Within `2 * b ^ 2 + 1` Steps -/

/-- Bernoulli inequality `2 * (2 * b) ^ (2 * b) ≤ (2 * b + 1) ^ (2 * b)` for `1 ≤ b`. -/
private lemma bernoulli_two_mul_pow {b : ℕ} :
    ∀ k : ℕ, (2 * b + k) * (2 * b) ^ k ≤ 2 * b * (2 * b + 1) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * b + (k + 1)) * (2 * b) ≤ (2 * b + k) * (2 * b + 1) := by nlinarith
    calc (2 * b + (k + 1)) * (2 * b) ^ (k + 1)
        = ((2 * b + (k + 1)) * (2 * b)) * (2 * b) ^ k := by ring
      _ ≤ ((2 * b + k) * (2 * b + 1)) * (2 * b) ^ k := Nat.mul_le_mul_right _ hstep
      _ = (2 * b + 1) * ((2 * b + k) * (2 * b) ^ k) := by ring
      _ ≤ (2 * b + 1) * (2 * b * (2 * b + 1) ^ k) := Nat.mul_le_mul_left _ ih
      _ = 2 * b * (2 * b + 1) ^ (k + 1) := by ring

private lemma two_mul_pow_le_succ_pow {b : ℕ} (hb : 1 ≤ b) :
    2 * (2 * b) ^ (2 * b) ≤ (2 * b + 1) ^ (2 * b) := by
  have h := bernoulli_two_mul_pow (b := b) (2 * b)
  have h1 : 2 * b * (2 * (2 * b) ^ (2 * b)) ≤ 2 * b * (2 * b + 1) ^ (2 * b) := by
    calc 2 * b * (2 * (2 * b) ^ (2 * b)) = (2 * b + 2 * b) * (2 * b) ^ (2 * b) := by ring
      _ ≤ 2 * b * (2 * b + 1) ^ (2 * b) := h
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

/-- If a Red cluster `c` rgAccepts at step `t`, its size grows by `|P(c)|`, so
`2 * b * |C_{t+1}| ≥ (2 * b + 1) * |C_t|`. -/
private lemma cluster_growth_of_rgAccepts {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit : ℕ} {st : V → RGPhaseState} {c : ℕ}
    (hcbit : Nat.testBit c bit = false) (hacc : rgAccepts b H id bit st c = true) :
    (2 * b + 1) * (rgClusterOf st c).card ≤
      2 * b * (rgClusterOf (rgStep b H id bit st) c).card := by
  classical
  have hdisj : Disjoint (rgClusterOf st c) (rgProposersOf H id bit st c) := by
    rw [Finset.disjoint_left]
    intro x hx hp
    rw [rgClusterOf, Finset.mem_filter] at hx
    rw [rgProposersOf, Finset.mem_filter] at hp
    obtain ⟨hbl, _⟩ := rgProposesTo_some_exists hp.2
    simp only [rgIsActiveBlue, Bool.and_eq_true, hx.2.2, hcbit] at hbl
    exact Bool.noConfusion hbl.2
  have hsub : rgClusterOf st c ∪ rgProposersOf H id bit st c ⊆
      rgClusterOf (rgStep b H id bit st) c := by
    intro x hx
    rw [rgClusterOf, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with hC | hP
    · rw [rgClusterOf, Finset.mem_filter] at hC
      obtain ⟨hact, hcid, _, _⟩ :=
        rgStep_of_red (b := b) (H := H) (id := id) hC.2.1 (hC.2.2 ▸ hcbit)
      exact ⟨hact, hcid.trans hC.2.2⟩
    · rw [rgProposersOf, Finset.mem_filter] at hP
      obtain ⟨hbl, _⟩ := rgProposesTo_some_exists hP.2
      simp only [rgIsActiveBlue, Bool.and_eq_true] at hbl
      rcases rgStep_of_blue (b := b) (H := H) (id := id) hbl.1 hbl.2 with ⟨hnone, _⟩ |
        ⟨c', hprop, _, ⟨_, hst'⟩ | ⟨hrej, _⟩⟩
      · rw [hP.2] at hnone; cases hnone
      · have heq : c' = c := Option.some.inj (hprop.symm.trans hP.2)
        subst heq; rw [hst']; exact ⟨rfl, rfl⟩
      · have heq : c' = c := Option.some.inj (hprop.symm.trans hP.2)
        subst heq; rw [hacc] at hrej; cases hrej
  have hcard : (rgClusterOf st c).card + (rgProposersOf H id bit st c).card ≤
      (rgClusterOf (rgStep b H id bit st) c).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hle : (rgClusterOf st c).card ≤ 2 * b * (rgProposersOf H id bit st c).card :=
    of_decide_eq_true hacc
  nlinarith

/-- After `rgStepsPerBit b = 2 * b ^ 2 + 1` steps, every active Red vertex has `stopped = true`. -/
private lemma all_red_stopped_after_bitPhase {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    {H : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) (bit : ℕ) (st0 : V → RGPhaseState)
    (h0 : ∀ v, (st0 v).stopped = false) :
    let stEnd := rgSteps b H id bit (rgStepsPerBit b) st0
    ∀ v : V, (stEnd v).active = true → Nat.testBit (stEnd v).cid bit = false →
      (stEnd v).stopped = true := by
  classical
  intro stEnd v hvact hvbit
  by_contra hns
  have hvns : (stEnd v).stopped = false := by cases h : (stEnd v).stopped <;> simp_all
  let c := (stEnd v).cid
  have hunif : ∀ t, UniformStopped bit (rgSteps b H id bit t st0) := fun t =>
    uniformStopped_rgSteps (fun _ _ _ _ _ _ => by rw [h0, h0])
  have hstep_acc : ∀ t ≤ 2 * b ^ 2,
      (rgClusterOf (rgSteps b H id bit t st0) c).Nonempty ∧
      ∀ x ∈ rgClusterOf (rgSteps b H id bit t st0) c,
        (rgSteps b H id bit t st0 x).stopped = false ∧
        rgAccepts b H id bit (rgSteps b H id bit t st0) c = true := by
    have hdown : ∀ t ≤ 2 * b ^ 2 + 1,
        ∃ x : V, (rgSteps b H id bit t st0 x).active = true ∧
          (rgSteps b H id bit t st0 x).cid = c ∧
          (rgSteps b H id bit t st0 x).stopped = false := by
      intro t ht
      have hback : ∀ d t, t + d = 2 * b ^ 2 + 1 →
          ∃ x : V, (rgSteps b H id bit t st0 x).active = true ∧
            (rgSteps b H id bit t st0 x).cid = c ∧
            (rgSteps b H id bit t st0 x).stopped = false := by
        intro d
        induction d with
        | zero =>
          intro t hteq
          have heq : t = rgStepsPerBit b := by unfold rgStepsPerBit; omega
          subst heq
          exact ⟨v, hvact, rfl, hvns⟩
        | succ d ih =>
          intro t hteq
          obtain ⟨y, hyact, hyc, hyns⟩ := ih (t + 1) (by omega)
          rw [rgSteps] at hyact hyc hyns
          have hy0 := rgStep_active_imp hyact
          cases hyb0 : Nat.testBit (rgSteps b H id bit t st0 y).cid bit with
          | false =>
            obtain ⟨_, hyc0, hs1, _⟩ :=
              rgStep_of_red (b := b) (H := H) (id := id) hy0 hyb0
            have hyns0 : (rgSteps b H id bit t st0 y).stopped = false := by
              cases h : (rgSteps b H id bit t st0 y).stopped
              · rfl
              · have := hs1 h; rw [this] at hyns; cases hyns
            exact ⟨y, hy0, hyc0.symm.trans hyc, hyns0⟩
          | true =>
            rcases rgStep_of_blue (b := b) (H := H) (id := id) hy0 hyb0 with ⟨_, hsty⟩ |
              ⟨c', hprop, _, ⟨_, hsty⟩ | ⟨_, hsty⟩⟩
            · rw [hsty] at hyc; rw [hyc, hvbit] at hyb0; cases hyb0
            · obtain ⟨_, w, _, hwred, hwc⟩ := rgProposesTo_some_exists hprop
              rw [hsty] at hyc
              simp only [rgIsActiveRed, Bool.and_eq_true, Bool.not_eq_true'] at hwred
              exact ⟨w, hwred.1.1, hwc.trans hyc, hwred.1.2⟩
            · rw [hsty] at hyact; cases hyact
      exact hback (2 * b ^ 2 + 1 - t) t (by omega)
    intro t ht
    obtain ⟨x₀, hx₀act, hx₀c, hx₀ns⟩ := hdown t (by omega)
    have hne : (rgClusterOf (rgSteps b H id bit t st0) c).Nonempty :=
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀act, hx₀c⟩⟩
    refine ⟨hne, fun x hx => ?_⟩
    rw [rgClusterOf, Finset.mem_filter] at hx
    have hxbit : Nat.testBit (rgSteps b H id bit t st0 x).cid bit = false := by
      rw [hx.2.2]; exact hvbit
    have hxns : (rgSteps b H id bit t st0 x).stopped = false :=
      (hunif t x x₀ hx.2.1 hx₀act hxbit (hx.2.2.trans hx₀c.symm)).trans hx₀ns
    refine ⟨hxns, ?_⟩
    obtain ⟨y, hyact, hyc, hyns⟩ := hdown (t + 1) (by omega)
    obtain ⟨hx1act, hxc1, _, hs2⟩ :=
      rgStep_of_red (b := b) (H := H) (id := id) hx.2.1 hxbit
    have hstop1 : (rgSteps b H id bit (t + 1) st0 x).stopped =
        !rgAccepts b H id bit (rgSteps b H id bit t st0) c := by
      simpa [rgSteps, hx.2.2] using hs2 hxns
    have hx1bit : Nat.testBit (rgSteps b H id bit (t + 1) st0 x).cid bit = false := by
      change Nat.testBit (rgStep b H id bit (rgSteps b H id bit t st0) x).cid bit = false
      rw [hxc1]; exact hxbit
    have hsame := hunif (t + 1) x y hx1act hyact hx1bit ((hxc1.trans hx.2.2).trans hyc.symm)
    rw [hstop1, hyns] at hsame
    cases ha : rgAccepts b H id bit (rgSteps b H id bit t st0) c <;> simp_all
  have hgrow : ∀ t ≤ 2 * b ^ 2,
      (2 * b + 1) ^ t ≤ (2 * b) ^ t * (rgClusterOf (rgSteps b H id bit t st0) c).card := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨hne, _⟩ := hstep_acc 0 (by omega)
      have := Finset.card_pos.mpr hne
      simpa using this
    | succ t ih =>
      obtain ⟨hne, hacc_all⟩ := hstep_acc t (by omega)
      obtain ⟨x, hx⟩ := hne
      have hacc : rgAccepts b H id bit (rgSteps b H id bit t st0) c = true := (hacc_all x hx).2
      have hstep := cluster_growth_of_rgAccepts hvbit hacc
      have ih' := ih (by omega)
      calc (2 * b + 1) ^ (t + 1)
          = (2 * b + 1) * (2 * b + 1) ^ t := by ring
        _ ≤ (2 * b + 1) * ((2 * b) ^ t * (rgClusterOf (rgSteps b H id bit t st0) c).card) :=
          Nat.mul_le_mul_left _ ih'
        _ = (2 * b) ^ t * ((2 * b + 1) * (rgClusterOf (rgSteps b H id bit t st0) c).card) := by ring
        _ ≤ (2 * b) ^ t * (2 * b * (rgClusterOf (rgSteps b H id bit (t + 1) st0) c).card) :=
          Nat.mul_le_mul_left _ hstep
        _ = (2 * b) ^ (t + 1) * (rgClusterOf (rgSteps b H id bit (t + 1) st0) c).card := by ring
  have hbig : 2 ^ b ≤ (rgClusterOf (rgSteps b H id bit (2 * b ^ 2) st0) c).card := by
    have hg := hgrow (2 * b ^ 2) le_rfl
    have hpow : 2 ^ b * (2 * b) ^ (2 * b ^ 2) ≤ (2 * b + 1) ^ (2 * b ^ 2) := by
      have h1 := Nat.pow_le_pow_left (two_mul_pow_le_succ_pow hb) b
      calc 2 ^ b * (2 * b) ^ (2 * b ^ 2)
          = 2 ^ b * ((2 * b) ^ (2 * b)) ^ b := by rw [← pow_mul]; ring_nf
        _ = (2 * (2 * b) ^ (2 * b)) ^ b := by rw [← mul_pow]
        _ ≤ ((2 * b + 1) ^ (2 * b)) ^ b := h1
        _ = (2 * b + 1) ^ (2 * b ^ 2) := by rw [← pow_mul]; ring_nf
    have hpos : 0 < (2 * b) ^ (2 * b ^ 2) := pow_pos (by omega) _
    exact Nat.le_of_mul_le_mul_left (by linarith) hpos
  have hcardV : Fintype.card V ≤ 2 ^ b := by
    let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
    have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hfull : rgClusterOf (rgSteps b H id bit (2 * b ^ 2) st0) c = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have : Fintype.card V = (Finset.univ : Finset V).card := rfl
    omega
  obtain ⟨hne, hacc_all⟩ := hstep_acc (2 * b ^ 2) le_rfl
  obtain ⟨x, hx⟩ := hne
  have hacc : rgAccepts b H id bit (rgSteps b H id bit (2 * b ^ 2) st0) c = true :=
    (hacc_all x hx).2
  have hno_prop : rgProposersOf H id bit (rgSteps b H id bit (2 * b ^ 2) st0) c = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [rgProposersOf, Finset.mem_filter] at hu
    obtain ⟨hbl, _⟩ := rgProposesTo_some_exists hu.2
    have huC : u ∈ rgClusterOf (rgSteps b H id bit (2 * b ^ 2) st0) c := by
      rw [hfull]; exact Finset.mem_univ u
    rw [rgClusterOf, Finset.mem_filter] at huC
    simp only [rgIsActiveBlue, Bool.and_eq_true] at hbl
    rw [huC.2.2, hvbit] at hbl
    exact Bool.noConfusion hbl.2
  have hle : (rgClusterOf (rgSteps b H id bit (2 * b ^ 2) st0) c).card ≤
      2 * b * (rgProposersOf H id bit (rgSteps b H id bit (2 * b ^ 2) st0) c).card :=
    of_decide_eq_true hacc
  rw [hno_prop, Finset.card_empty, mul_zero] at hle
  have hpos := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-! #### Bit-Agreement and Survival Analysis -/

/-- After bit-phase `bit`, no surviving active Blue vertex is adjacent to any surviving active Red
vertex. -/
private lemma no_adj_blue_red_after_bitPhase {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    {H : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) (bit : ℕ) (st0 : V → RGPhaseState) :
    let stEnd := rgBitPhase b H id bit st0
    ∀ u w : V, H.Adj u w → (stEnd u).active = true → (stEnd w).active = true →
      Nat.testBit (stEnd u).cid bit = Nat.testBit (stEnd w).cid bit := by
  intro stEnd u w huw huact hwact
  let stInit := fun x => { st0 x with stopped := false }
  have hst0 : ∀ x, (stInit x).stopped = false := fun _ => rfl
  have haux : ∀ a c : V, H.Adj a c → (stEnd a).active = true → (stEnd c).active = true →
      Nat.testBit (stEnd a).cid bit = true → Nat.testBit (stEnd c).cid bit = false → False := by
    intro a c hac haact hcact hab hcb
    have hcstop : (stEnd c).stopped = true :=
      all_red_stopped_after_bitPhase hb hid hid_lt bit stInit hst0 c hcact hcb
    have hblue_all : ∀ t ≤ rgStepsPerBit b,
        rgIsActiveBlue (rgSteps b H id bit t stInit) bit a = true := by
      intro t ht
      have hback : ∀ d t, t + d = rgStepsPerBit b →
          (rgSteps b H id bit t stInit a).active = true ∧
          Nat.testBit (rgSteps b H id bit t stInit a).cid bit = true := by
        intro d
        induction d with
        | zero =>
          intro t hteq
          have heq : t = rgStepsPerBit b := by omega
          subst heq
          exact ⟨haact, hab⟩
        | succ d ih =>
          intro t hteq
          obtain ⟨h1, h2⟩ := ih (t + 1) (by omega)
          rw [rgSteps] at h1 h2
          have h0 := rgStep_active_imp h1
          cases hb0 : Nat.testBit (rgSteps b H id bit t stInit a).cid bit with
          | false =>
            have hc0 := (rgStep_of_red (b := b) (H := H) (id := id) h0 hb0).2.1
            rw [hc0, hb0] at h2; cases h2
          | true => exact ⟨h0, rfl⟩
      obtain ⟨h1, h2⟩ := hback (rgStepsPerBit b - t) t (by omega)
      simp [rgIsActiveBlue, h1, h2]
    have hfirst_stop : ∃ t < rgStepsPerBit b,
        rgIsActiveRed (rgSteps b H id bit t stInit) bit c = true := by
      have hex : ∃ t ≤ rgStepsPerBit b,
          (rgSteps b H id bit t stInit c).active = true ∧
          Nat.testBit (rgSteps b H id bit t stInit c).cid bit = false ∧
          (rgSteps b H id bit t stInit c).stopped = true :=
        ⟨rgStepsPerBit b, le_rfl, hcact, hcb, hcstop⟩
      set t0 := Nat.find hex
      have ht0_spec : t0 ≤ rgStepsPerBit b ∧
          (rgSteps b H id bit t0 stInit c).active = true ∧
          Nat.testBit (rgSteps b H id bit t0 stInit c).cid bit = false ∧
          (rgSteps b H id bit t0 stInit c).stopped = true := Nat.find_spec hex
      have ht0_pos : 0 < t0 := by
        by_contra h0
        have heq : t0 = 0 := by omega
        have hst := ht0_spec.2.2.2
        rw [heq, rgSteps] at hst
        simp [stInit] at hst
      refine ⟨t0 - 1, by omega, ?_⟩
      have hsucc : (t0 - 1) + 1 = t0 := by omega
      have hcact_prev : (rgSteps b H id bit (t0 - 1) stInit c).active = true := by
        have h1 := ht0_spec.2.1
        rw [← hsucc, rgSteps] at h1
        exact rgStep_active_imp h1
      have hcb_prev : Nat.testBit (rgSteps b H id bit (t0 - 1) stInit c).cid bit = false := by
        cases h : Nat.testBit (rgSteps b H id bit (t0 - 1) stInit c).cid bit with
        | false => rfl
        | true =>
          have h1 := ht0_spec.2.1
          have h2 := ht0_spec.2.2.1
          have h3 := ht0_spec.2.2.2
          rw [← hsucc, rgSteps] at h1 h2 h3
          rcases rgStep_of_blue (b := b) (H := H) (id := id) hcact_prev h with ⟨_, heq⟩ |
            ⟨_, _, _, ⟨_, heq⟩ | ⟨_, heq⟩⟩
          · rw [heq, h] at h2; cases h2
          · rw [heq] at h3; cases h3
          · rw [heq] at h1; cases h1
      have hns_prev : (rgSteps b H id bit (t0 - 1) stInit c).stopped = false := by
        by_contra hns
        have hst : (rgSteps b H id bit (t0 - 1) stInit c).stopped = true := by
          cases h : (rgSteps b H id bit (t0 - 1) stInit c).stopped <;> simp_all
        have hlt : t0 - 1 < t0 := by omega
        exact Nat.find_min hex hlt ⟨by omega, hcact_prev, hcb_prev, hst⟩
      simp [rgIsActiveRed, hcact_prev, hcb_prev, hns_prev]
    obtain ⟨t, htlt, hcred⟩ := hfirst_stop
    have habl := hblue_all t (by omega)
    obtain ⟨k, hprop⟩ := rgProposesTo_ne_none_of_adj_red habl hcred hac
    have ha_next := hblue_all (t + 1) (by omega)
    simp only [rgIsActiveBlue, Bool.and_eq_true] at habl ha_next
    rcases rgStep_of_blue (b := b) (H := H) (id := id) habl.1 habl.2 with ⟨hnone, _⟩ |
      ⟨k', hprop', hk'bit, ⟨_, hst'⟩ | ⟨_, hst'⟩⟩
    · rw [hprop] at hnone; cases hnone
    · rw [rgSteps, hst'] at ha_next
      rw [hk'bit] at ha_next; exact Bool.noConfusion ha_next.2
    · rw [rgSteps, hst'] at ha_next
      exact Bool.noConfusion ha_next.1
  cases hu : Nat.testBit (stEnd u).cid bit <;> cases hw : Nat.testBit (stEnd w).cid bit
  · rfl
  · exact (haux w u huw.symm hwact huact hw hu).elim
  · exact (haux u w huw huact hwact hu hw).elim
  · rfl

/-- If every surviving edge agrees on bits `< k`, then a single `rgStep` preserves bit-agreement
on bits `< k` (assuming every cluster is rooted in the surviving subgraph; in fact, any step only
copies `cid` across an active edge!). -/
private lemma rgBitPhase_preserves_lower_bits {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {bit j : ℕ} {st0 : V → RGPhaseState}
    (hagree : ∀ u v, H.Adj u v → (st0 u).active = true → (st0 v).active = true →
      Nat.testBit (st0 u).cid j = Nat.testBit (st0 v).cid j) :
    ∀ t (u : V), (rgSteps b H id bit t st0 u).active = true →
      Nat.testBit (rgSteps b H id bit t st0 u).cid j = Nat.testBit (st0 u).cid j := by
  intro t
  induction t with
  | zero => intro u _; rfl
  | succ t ih =>
    intro u hu
    have hu0 := rgStep_active_imp hu
    cases hub0 : Nat.testBit (rgSteps b H id bit t st0 u).cid bit with
    | false =>
      have hc := (rgStep_of_red (b := b) (H := H) (id := id) hu0 hub0).2.1
      rw [rgSteps, hc]; exact ih u hu0
    | true =>
      rcases rgStep_of_blue (b := b) (H := H) (id := id) hu0 hub0 with ⟨_, heq⟩ |
        ⟨c, hprop, _, ⟨_, heq⟩ | ⟨_, heq⟩⟩
      · rw [rgSteps, heq]; exact ih u hu0
      · obtain ⟨_, w, huw, hwred, hwc⟩ := rgProposesTo_some_exists hprop
        have hwact : (rgSteps b H id bit t st0 w).active = true := by
          simp only [rgIsActiveRed, Bool.and_eq_true] at hwred; exact hwred.1.1
        rw [rgSteps, heq, ← hwc, ih w hwact]
        exact (hagree u w huw (rgSteps_active_imp hu0) (rgSteps_active_imp hwact)).symm
      · rw [rgSteps, heq] at hu; cases hu

/-- Also `rgBitPhases` preserves `< 2 ^ b` on all active `cid`s. -/
private lemma rgBitPhases_cid_lt {V : Type*} [Fintype V] {b : ℕ} {H : SimpleGraph V}
    {id : V → ℕ} {st0 : V → RGPhaseState} (hlt : ∀ v, (st0 v).active = true → (st0 v).cid < 2 ^ b) :
    ∀ k v, (rgBitPhases b H id k st0 v).active = true →
      (rgBitPhases b H id k st0 v).cid < 2 ^ b := by
  have hstep : ∀ bit (st : V → RGPhaseState),
      (∀ v, (st v).active = true → (st v).cid < 2 ^ b) →
      ∀ v, (rgStep b H id bit st v).active = true → (rgStep b H id bit st v).cid < 2 ^ b := by
    intro bit st hst v hv
    have hv0 := rgStep_active_imp hv
    cases hvb : Nat.testBit (st v).cid bit with
    | false =>
      rw [(rgStep_of_red (b := b) (H := H) (id := id) hv0 hvb).2.1]; exact hst v hv0
    | true =>
      rcases rgStep_of_blue (b := b) (H := H) (id := id) hv0 hvb with ⟨_, heq⟩ |
        ⟨c, hprop, _, ⟨_, heq⟩ | ⟨_, heq⟩⟩
      · rw [heq]; exact hst v hv0
      · obtain ⟨_, w, _, hwred, hwc⟩ := rgProposesTo_some_exists hprop
        have hwact : (st w).active = true := by
          simp only [rgIsActiveRed, Bool.and_eq_true] at hwred; exact hwred.1.1
        rw [heq, ← hwc]; exact hst w hwact
      · rw [heq] at hv; cases hv
  have hsteps : ∀ bit t (st : V → RGPhaseState),
      (∀ v, (st v).active = true → (st v).cid < 2 ^ b) →
      ∀ v, (rgSteps b H id bit t st v).active = true → (rgSteps b H id bit t st v).cid < 2 ^ b := by
    intro bit t
    induction t with
    | zero => intro st hst; exact hst
    | succ t ih => intro st hst; exact hstep bit _ (ih st hst)
  intro k
  induction k with
  | zero => exact hlt
  | succ k ih => exact hsteps k (rgStepsPerBit b) _ ih

/-- After `k` bit-phases, every adjacent pair of surviving active vertices agrees on all bits
`< k`. -/
private lemma rgBitPhases_agree_lt {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    {H : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) (st0 : V → RGPhaseState) :
    ∀ k j, j < k →
      ∀ u v : V, H.Adj u v →
        (rgBitPhases b H id k st0 u).active = true →
        (rgBitPhases b H id k st0 v).active = true →
        Nat.testBit (rgBitPhases b H id k st0 u).cid j =
          Nat.testBit (rgBitPhases b H id k st0 v).cid j := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj u v huv hu hv
    by_cases hjk : j < k
    · have hprev := fun a c hac ha hc => ih j hjk a c hac ha hc
      let stInit := fun x => { rgBitPhases b H id k st0 x with stopped := false }
      have hu_eq := rgBitPhase_preserves_lower_bits (b := b) (H := H) (id := id) (bit := k)
        (j := j) (st0 := stInit) hprev (rgStepsPerBit b) u hu
      have hv_eq := rgBitPhase_preserves_lower_bits (b := b) (H := H) (id := id) (bit := k)
        (j := j) (st0 := stInit) hprev (rgStepsPerBit b) v hv
      have hu0 := rgSteps_active_imp hu
      have hv0 := rgSteps_active_imp hv
      exact hu_eq.trans ((hprev u v huv hu0 hv0).trans hv_eq.symm)
    · have heq : j = k := by omega
      subst heq
      exact no_adj_blue_red_after_bitPhase hb hid hid_lt j (rgBitPhases b H id j st0) u v huv hu hv

/-- Counting lemma for one bit-phase: the number of vertices killed in bit-phase `bit` satisfies
`2 * b * |killed| < |active_before|` whenever `active_before` is nonempty. -/
private lemma killed_in_bitPhase_bound {V : Type*} [Fintype V] {b : ℕ}
    {H : SimpleGraph V} {id : V → ℕ} (bit : ℕ) (st0 : V → RGPhaseState) :
    let active0 := Finset.univ.filter fun v => (st0 v).active = true
    let stEnd := rgBitPhase b H id bit st0
    let killed := Finset.univ.filter fun v => (st0 v).active = true ∧ (stEnd v).active = false
    active0.Nonempty → 2 * b * killed.card < active0.card := by
  classical
  intro active0 stEnd killed hne
  let stInit := fun x => { st0 x with stopped := false }
  let stepSt := fun t => rgSteps b H id bit t stInit
  have hunif : ∀ t, UniformStopped bit (stepSt t) := fun t =>
    uniformStopped_rgSteps (fun _ _ _ _ _ _ => rfl)
  -- Each killed vertex is killed at a unique step `t < rgStepsPerBit b` by a unique cluster `c`
  -- that transitions from unstopped to stopped at step `t` (hence stays fixed from `t` onward).
  let killedAt (t : ℕ) (c : ℕ) : Finset V :=
    Finset.univ.filter fun u =>
      rgProposesTo H id bit (stepSt t) u = some c ∧ rgAccepts b H id bit (stepSt t) c = false
  -- Every vertex in `killed` belongs to `killedAt t c` for some `t < rgStepsPerBit b` and `c`.
  have hkilled_mem : ∀ u ∈ killed,
      ∃ t ∈ Finset.range (rgStepsPerBit b), ∃ c ∈ (Finset.univ.image fun x => (stepSt t x).cid),
        u ∈ killedAt t c := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hex : ∃ t ≤ rgStepsPerBit b, (stepSt t u).active = false :=
      ⟨rgStepsPerBit b, le_rfl, hu.2.2⟩
    set t0 := Nat.find hex
    have ht0 : t0 ≤ rgStepsPerBit b ∧ (stepSt t0 u).active = false := Nat.find_spec hex
    have ht0_pos : 0 < t0 := by
      by_contra h0
      have heq : t0 = 0 := by omega
      have hact := ht0.2
      rw [heq] at hact
      simp [stepSt, stInit, hu.2.1] at hact
    have hu_prev : (stepSt (t0 - 1) u).active = true := by
      by_contra hna
      have hf : (stepSt (t0 - 1) u).active = false := by
        cases h : (stepSt (t0 - 1) u).active <;> simp_all
      exact Nat.find_min hex (by omega : t0 - 1 < t0) ⟨by omega, hf⟩
    have hsucc : (t0 - 1) + 1 = t0 := by omega
    have hu_next : (rgStep b H id bit (stepSt (t0 - 1)) u).active = false := by
      have h := ht0.2
      rw [← hsucc] at h
      exact h
    have hblue : Nat.testBit (stepSt (t0 - 1) u).cid bit = true := by
      cases h : Nat.testBit (stepSt (t0 - 1) u).cid bit with
      | true => rfl
      | false =>
        have h1 := (rgStep_of_red (b := b) (H := H) (id := id) hu_prev h).1
        rw [h1] at hu_next; cases hu_next
    rcases rgStep_of_blue (b := b) (H := H) (id := id) hu_prev hblue with ⟨_, heq⟩ |
      ⟨c, hprop, _, ⟨_, heq⟩ | ⟨hrej, _⟩⟩
    · rw [heq, hu_prev] at hu_next; cases hu_next
    · rw [heq] at hu_next; cases hu_next
    · obtain ⟨_, w, _, _, hwc⟩ := rgProposesTo_some_exists hprop
      exact ⟨t0 - 1, Finset.mem_range.mpr (by omega), c,
        Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hwc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop, hrej⟩⟩
  -- For any `t, c` with `killedAt t c` nonempty: cluster `c` has active unstopped Red vertices at
  -- step `t`, becomes stopped at step `t + 1`, never changes membership after step `t`, and has
  -- `2 * b * |killedAt t c| < |rgClusterOf (stepSt t) c|`.
  have hstop_spec : ∀ t c, (killedAt t c).Nonempty →
      Nat.testBit c bit = false ∧
      (∀ x ∈ rgClusterOf (stepSt t) c, (stepSt t x).stopped = false) ∧
      (∀ x ∈ rgClusterOf (stepSt t) c, (stepSt (t + 1) x).active = true ∧
        (stepSt (t + 1) x).cid = c ∧ (stepSt (t + 1) x).stopped = true) ∧
      2 * b * (killedAt t c).card < (rgClusterOf (stepSt t) c).card := by
    intro t c ⟨u, hu⟩
    rw [Finset.mem_filter] at hu
    obtain ⟨_, w, _, hwred, hwc⟩ := rgProposesTo_some_exists hu.2.1
    simp only [rgIsActiveRed, Bool.and_eq_true, Bool.not_eq_true'] at hwred
    have hcbit : Nat.testBit c bit = false := hwc ▸ hwred.2
    have hns : ∀ x ∈ rgClusterOf (stepSt t) c, (stepSt t x).stopped = false := by
      intro x hx
      rw [rgClusterOf, Finset.mem_filter] at hx
      exact (hunif t x w hx.2.1 hwred.1.1 (hx.2.2.symm ▸ hcbit) (hx.2.2.trans hwc.symm)).trans
        hwred.1.2
    have hst1 : ∀ x ∈ rgClusterOf (stepSt t) c, (stepSt (t + 1) x).active = true ∧
        (stepSt (t + 1) x).cid = c ∧ (stepSt (t + 1) x).stopped = true := by
      intro x hx
      have hxn := hns x hx
      rw [rgClusterOf, Finset.mem_filter] at hx
      obtain ⟨h1, h2, _, h4⟩ :=
        rgStep_of_red (b := b) (H := H) (id := id) hx.2.1 (hx.2.2.symm ▸ hcbit)
      refine ⟨h1, h2.trans hx.2.2, ?_⟩
      simpa [stepSt, rgSteps, hx.2.2, hu.2.2] using h4 hxn
    have hsub : killedAt t c ⊆ rgProposersOf H id bit (stepSt t) c := fun x hx => by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1⟩
    have hlt :
        2 * b * (rgProposersOf H id bit (stepSt t) c).card < (rgClusterOf (stepSt t) c).card := by
      have hnot : ¬ ((rgClusterOf (stepSt t) c).card ≤
          2 * b * (rgProposersOf H id bit (stepSt t) c).card) := of_decide_eq_false hu.2.2
      omega
    exact ⟨hcbit, hns, hst1, lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) hlt⟩
  -- Once a Red vertex is active & stopped at step `t`, it remains active, same `cid`, and stopped
  -- at all steps `t' ≥ t`.
  have hstay : ∀ t t' x, t ≤ t' →
      (stepSt t x).active = true → Nat.testBit (stepSt t x).cid bit = false →
      (stepSt t x).stopped = true →
      (stepSt t' x).active = true ∧ (stepSt t' x).cid = (stepSt t x).cid ∧
        (stepSt t' x).stopped = true := by
    intro t t' x hle
    induction t' with
    | zero =>
      have : t = 0 := by omega
      subst this; intro h1 _ h3; exact ⟨h1, rfl, h3⟩
    | succ t' ih =>
      intro h1 h2 h3
      by_cases heq : t = t' + 1
      · subst heq; exact ⟨h1, rfl, h3⟩
      · obtain ⟨ha, hc, hs⟩ := ih (by omega) h1 h2 h3
        obtain ⟨ha', hc', hs', _⟩ :=
          rgStep_of_red (b := b) (H := H) (id := id) ha (hc.symm ▸ h2)
        exact ⟨ha', hc'.trans hc, hs' hs⟩
  -- Let `S` be the finite set of pairs `(t, c)` with `t < rgStepsPerBit b` and `killedAt t c`
  -- nonempty; map each `(t, c) ∈ S` to its cluster `rgClusterOf (stepSt t) c ⊆ active0`.
  -- These clusters are pairwise disjoint subsets of `active0`!
  let allCids : Finset ℕ := (Finset.range (rgStepsPerBit b)).biUnion fun t =>
    Finset.univ.image fun x => (stepSt t x).cid
  let S : Finset (ℕ × ℕ) := (Finset.range (rgStepsPerBit b) ×ˢ allCids).filter fun p =>
    (killedAt p.1 p.2).Nonempty
  have hS_cover : killed ⊆ S.biUnion fun p => killedAt p.1 p.2 := by
    intro u hu
    obtain ⟨t, ht, c, hc, huk⟩ := hkilled_mem u hu
    refine Finset.mem_biUnion.mpr ⟨(t, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, ?_⟩,
      ⟨u, huk⟩⟩, huk⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, hc⟩
  have hS_disj : Set.PairwiseDisjoint (S : Set (ℕ × ℕ)) (fun p => rgClusterOf (stepSt p.1) p.2)
    := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨hc₁, hns₁, hst₁, _⟩ := hstop_spec p₁.1 p₁.2 hp₁.2
    obtain ⟨hc₂, hns₂, hst₂, _⟩ := hstop_spec p₂.1 p₂.2 hp₂.2
    rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
    · obtain ⟨_, _, hstop_end⟩ :=
        hstay (p₁.1 + 1) p₂.1 x (by omega) (hst₁ x hx₁).1 ((hst₁ x hx₁).2.1.symm ▸ hc₁)
          (hst₁ x hx₁).2.2
      rw [hns₂ x hx₂] at hstop_end; cases hstop_end
    · rw [rgClusterOf, Finset.mem_filter] at hx₁ hx₂
      have hc_eq : p₁.2 = p₂.2 := by
        rw [← hx₁.2.2, heq, hx₂.2.2]
      exact hne (Prod.ext heq hc_eq)
    · obtain ⟨_, _, hstop_end⟩ :=
        hstay (p₂.1 + 1) p₁.1 x (by omega) (hst₂ x hx₂).1 ((hst₂ x hx₂).2.1.symm ▸ hc₂)
          (hst₂ x hx₂).2.2
      rw [hns₁ x hx₁] at hstop_end; cases hstop_end
  have hS_sub : S.biUnion (fun p => rgClusterOf (stepSt p.1) p.2) ⊆ active0 := by
    intro x hx
    obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
    rw [rgClusterOf, Finset.mem_filter] at hxp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [stInit] using rgSteps_active_imp hxp.2.1⟩
  by_cases hSempty : S = ∅
  · have hk0 : killed.card = 0 := by
      have : killed ⊆ ∅ := by simpa [hSempty] using hS_cover
      simp [Finset.subset_empty.mp this]
    rw [hk0, mul_zero]
    exact Finset.card_pos.mpr hne
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
    have hsum_lt : ∑ p ∈ S, 2 * b * (killedAt p.1 p.2).card <
        ∑ p ∈ S, (rgClusterOf (stepSt p.1) p.2).card :=
      Finset.sum_lt_sum_of_nonempty hSne fun p hp =>
        (hstop_spec p.1 p.2 (Finset.mem_filter.mp hp).2).2.2.2
    calc 2 * b * killed.card
        ≤ 2 * b * (S.biUnion fun p => killedAt p.1 p.2).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hS_cover)
      _ ≤ 2 * b * ∑ p ∈ S, (killedAt p.1 p.2).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ S, 2 * b * (killedAt p.1 p.2).card := Finset.mul_sum _ _ _
      _ < ∑ p ∈ S, (rgClusterOf (stepSt p.1) p.2).card := hsum_lt
      _ = (S.biUnion fun p => rgClusterOf (stepSt p.1) p.2).card :=
          (Finset.card_biUnion hS_disj).symm
      _ ≤ active0.card := Finset.card_le_card hS_sub

/-- Across all `b` bit-phases of a color phase, at least half of the remaining vertices survive:
`2 * |remaining_after| < |remaining_before|` whenever `remaining_before` is nonempty. -/
private lemma remaining_halves_colorPhase {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    {H : SimpleGraph V} {id : V → ℕ} (p : ℕ) (g : V → RGGlobalState) :
    let rem0 := Finset.univ.filter fun v => (g v).color.isNone = true
    let rem1 := Finset.univ.filter fun v => (rgColorPhase b H id p g v).color.isNone = true
    rem0.Nonempty → 2 * rem1.card < rem0.card := by
  classical
  intro rem0 rem1 hne
  let st0 : V → RGPhaseState := fun v =>
    { active := (g v).color.isNone, cid := id v, stopped := false }
  have hact_mono : ∀ k v, (rgBitPhases b H id k st0 v).active = true →
      (st0 v).active = true := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      have h1 : (rgBitPhases b H id k st0 v).active = true :=
        rgSteps_active_imp (t := rgStepsPerBit b)
          (st := fun w => { rgBitPhases b H id k st0 w with stopped := false }) hv
      exact ih v h1
  let K (k : ℕ) : Finset V := Finset.univ.filter fun v =>
    (rgBitPhases b H id k st0 v).active = true ∧
    (rgBitPhases b H id (k + 1) st0 v).active = false
  have hrem1_sub : rem1 ⊆ (Finset.range b).biUnion K := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hv0 : (g v).color.isNone = true := by
      dsimp only [rgColorPhase] at hv
      cases hgc : (g v).color with
      | none => rfl
      | some _ => simp [hgc] at hv
    have hvend : (rgBitPhases b H id b st0 v).active = false := by
      dsimp only [rgColorPhase] at hv
      have hns : (g v).color.isSome = false := by
        cases h : (g v).color <;> simp_all
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hv
      cases ha : (rgBitPhases b H id b st0 v).active
      · rfl
      · rw [ha] at hv; simp at hv
    have hex : ∃ k ≤ b, (rgBitPhases b H id k st0 v).active = false := ⟨b, le_rfl, hvend⟩
    set k0 := Nat.find hex
    have hk0 : k0 ≤ b ∧ (rgBitPhases b H id k0 st0 v).active = false := Nat.find_spec hex
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have heq : k0 = 0 := by omega
      have hf := hk0.2
      rw [heq, rgBitPhases] at hf
      simp [st0, hv0] at hf
    have hprev : (rgBitPhases b H id (k0 - 1) st0 v).active = true := by
      by_contra hna
      have hf : (rgBitPhases b H id (k0 - 1) st0 v).active = false := by
        cases h : (rgBitPhases b H id (k0 - 1) st0 v).active <;> simp_all
      exact Nat.find_min hex (by omega : k0 - 1 < k0) ⟨by omega, hf⟩
    have hsucc : (k0 - 1) + 1 = k0 := by omega
    refine Finset.mem_biUnion.mpr ⟨k0 - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, by rw [hsucc]; exact hk0.2⟩⟩
  have hK_bound : ∀ k, 2 * b * (K k).card < rem0.card := by
    intro k
    let actK := Finset.univ.filter fun v => (rgBitPhases b H id k st0 v).active = true
    by_cases hneK : actK.Nonempty
    · have h1 := killed_in_bitPhase_bound (b := b) (H := H) (id := id) k
        (rgBitPhases b H id k st0) hneK
      have hsub : actK ⊆ rem0 := fun v hv => by
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, hact_mono k v hv.2⟩
      exact lt_of_lt_of_le h1 (Finset.card_le_card hsub)
    · rw [Finset.not_nonempty_iff_eq_empty] at hneK
      have hK0 : K k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        have : v ∈ actK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1⟩
        rw [hneK] at this; exact Finset.notMem_empty _ this
      rw [hK0, Finset.card_empty, mul_zero]
      exact Finset.card_pos.mpr hne
  have hsum : ∑ k ∈ Finset.range b, 2 * b * (K k).card < ∑ _k ∈ Finset.range b, rem0.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun k _ => hK_bound k
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have h1 : 2 * b * rem1.card < b * rem0.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((Finset.card_le_card hrem1_sub).trans Finset.card_biUnion_le)) hsum
  nlinarith

/-- After `b + 1` color phases, every vertex has been assigned a color `< b + 1`. -/
private lemma rgRun_all_colored {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    {H : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) :
    ∀ v : V, (rgRun b H id (b + 1) v).color.isSome = true := by
  classical
  let rem (m : ℕ) : Finset V := Finset.univ.filter fun v => (rgRun b H id m v).color.isNone = true
  have hpow : ∀ m, 2 ^ m * (rem m).card ≤ Fintype.card V := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, one_mul]
      exact Finset.card_le_univ _
    | succ m ih =>
      by_cases hne : (rem m).Nonempty
      · have hhalf := remaining_halves_colorPhase hb (H := H) (id := id) m (rgRun b H id m) hne
        change 2 * (rem (m + 1)).card < (rem m).card at hhalf
        calc 2 ^ (m + 1) * (rem (m + 1)).card
            = 2 ^ m * (2 * (rem (m + 1)).card) := by ring
          _ ≤ 2 ^ m * (rem m).card := Nat.mul_le_mul_left _ (by omega)
          _ ≤ Fintype.card V := ih
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hrem1 : rem (m + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rw [Finset.mem_filter] at hv
          have hv0 : (rgRun b H id m v).color.isNone = true := by
            dsimp only [rgRun, rgColorPhase] at hv
            cases hgc : (rgRun b H id m v).color with
            | none => rfl
            | some _ => simp [hgc] at hv
          have : v ∈ rem m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
          rw [hne] at this; exact Finset.notMem_empty _ this
        rw [hrem1, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  have hcardV : Fintype.card V ≤ 2 ^ b := by
    let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
    have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hle1 : (rem b).card ≤ 1 := by
    have h1 := (hpow b).trans hcardV
    have hpos : 0 < 2 ^ b := pow_pos (by omega) b
    nlinarith
  have hzero : (rem (b + 1)).card = 0 := by
    by_cases hne : (rem b).Nonempty
    · have hhalf := remaining_halves_colorPhase hb (H := H) (id := id) b (rgRun b H id b) hne
      change 2 * (rem (b + 1)).card < (rem b).card at hhalf
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hrem1 : rem (b + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_filter] at hv
        have hv0 : (rgRun b H id b v).color.isNone = true := by
          dsimp only [rgRun, rgColorPhase] at hv
          cases hgc : (rgRun b H id b v).color with
          | none => rfl
          | some _ => simp [hgc] at hv
        have : v ∈ rem b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
        rw [hne] at this; exact Finset.notMem_empty _ this
      simp [hrem1]
  intro v
  by_contra hns
  have hnone : (rgRun b H id (b + 1) v).color.isNone = true := by
    cases h : (rgRun b H id (b + 1) v).color <;> simp_all
  have hmem : v ∈ rem (b + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩
  have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
  omega

/-- Main correctness theorem for deterministic Rozhoň–Ghaffari network decomposition:
for any `1 ≤ b` and injective `id : V → ℕ` with `id v < 2 ^ b`, `(rgDecompColor, rgDecompCid)`
is a `(b + 1, 6 * b ^ 3)`-network decomposition of `H`. -/
theorem rgDecomp_isNetworkDecomposition {V : Type*} [Fintype V] {b : ℕ} (hb : 1 ≤ b)
    (H : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) :
    IsNetworkDecomposition H (b + 1) (6 * b ^ 3)
      (rgDecompColor b H id) (rgDecompCid b H id) := by
  have hinv : ∀ m,
      (∀ v p, (rgRun b H id m v).color = some p → p < m) ∧
      (∀ u v p, H.Adj u v → (rgRun b H id m u).color = some p →
        (rgRun b H id m v).color = some p → (rgRun b H id m u).cid = (rgRun b H id m v).cid) ∧
      (∀ u v p, (rgRun b H id m u).color = some p →
        (rgRun b H id m v).color = some p →
        (rgRun b H id m u).cid = (rgRun b H id m v).cid →
        H.edist u v ≤ ((2 * rgRadMax b : ℕ) : ℕ∞)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨(fun _ _ h => by cases h), (fun _ _ _ _ h _ => by cases h),
        (fun _ _ _ h _ _ => by cases h)⟩
    | succ m ih =>
      obtain ⟨hcol_lt, hadj_eq, hdiam⟩ := ih
      let st0 : V → RGPhaseState := fun v =>
        { active := (rgRun b H id m v).color.isNone, cid := id v, stopped := false }
      let stEnd := rgBitPhases b H id b st0
      have hrad : RGHasRadiusBound H id (rgRadMax b) stEnd := by
        simpa [rgRadMax] using hasRadiusBound_rgBitPhases (b := b) (H := H) (id := id) (st := st0)
          (fun v _ => ⟨v, rfl, by simp⟩) b
      have hlt_cid : ∀ v, (stEnd v).active = true → (stEnd v).cid < 2 ^ b :=
        rgBitPhases_cid_lt (fun v _ => hid_lt v) b
      have hstep_same : ∀ v p, (rgRun b H id (m + 1) v).color = some p →
          (p < m ∧ rgRun b H id (m + 1) v = rgRun b H id m v) ∨
          (p = m ∧ (rgRun b H id m v).color = none ∧ (stEnd v).active = true ∧
            (rgRun b H id (m + 1) v).cid = (stEnd v).cid) := by
        intro v p hvp
        have hdef : rgRun b H id (m + 1) v =
            if (rgRun b H id m v).color.isSome then rgRun b H id m v
            else if (stEnd v).active then { color := some m, cid := (stEnd v).cid }
            else rgRun b H id m v := rfl
        rw [hdef] at hvp ⊢
        cases hprev : (rgRun b H id m v).color with
        | some q =>
          simp only [hprev, Option.isSome_some, ↓reduceIte] at hvp ⊢
          have hpq : q = p := Option.some.inj hvp
          subst hpq
          exact Or.inl ⟨hcol_lt v q hprev, trivial⟩
        | none =>
          simp only [hprev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hvp ⊢
          cases hact : (stEnd v).active with
          | false =>
            simp only [hact, Bool.false_eq_true, ↓reduceIte, hprev] at hvp
            cases hvp
          | true =>
            simp only [hact, ↓reduceIte] at hvp ⊢
            cases hvp
            exact Or.inr ⟨rfl, trivial, trivial, trivial⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v p hvp
        rcases hstep_same v p hvp with ⟨hlt, _⟩ | ⟨rfl, _⟩ <;> omega
      · intro u v p huv hup hvp
        rcases hstep_same u p hup with ⟨hltu, hueq⟩ | ⟨rfl, _, huact, hucid⟩ <;>
          rcases hstep_same v p hvp with ⟨hltv, hveq⟩ | ⟨_, _, hvact, hvcid⟩
        · rw [hueq, hveq]
          exact hadj_eq u v p huv (hueq ▸ hup) (hveq ▸ hvp)
        · omega
        · omega
        · rw [hucid, hvcid]
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases hjb : j < b
          · exact rgBitPhases_agree_lt hb hid hid_lt st0 b j hjb u v huv huact hvact
          · rw [Nat.testBit_lt_two_pow ((hlt_cid u huact).trans_le
                (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow ((hlt_cid v hvact).trans_le
                (Nat.pow_le_pow_right (by omega) (by omega)))]
      · intro u v p hup hvp hcid
        rcases hstep_same u p hup with ⟨_, hueq⟩ | ⟨rfl, _, huact, hucid⟩ <;>
          rcases hstep_same v p hvp with ⟨_, hveq⟩ | ⟨_, _, hvact, hvcid⟩
        · exact hdiam u v p (hueq ▸ hup) (hveq ▸ hvp) (by rwa [← hueq, ← hveq])
        · omega
        · omega
        · obtain ⟨r₁, hr₁, hd₁⟩ := hrad u huact
          obtain ⟨r₂, hr₂, hd₂⟩ := hrad v hvact
          have hr : r₁ = r₂ :=
            hid (hr₁.trans (hucid.symm.trans (hcid.trans (hvcid.trans hr₂.symm))))
          subst hr
          calc H.edist u v ≤ H.edist u r₁ + H.edist r₁ v := H.edist_triangle
            _ = H.edist r₁ u + H.edist r₁ v := by rw [SimpleGraph.edist_comm]
            _ ≤ (rgRadMax b : ℕ∞) + (rgRadMax b : ℕ∞) := add_le_add hd₁ hd₂
            _ = ((2 * rgRadMax b : ℕ) : ℕ∞) := by push_cast; ring
  obtain ⟨hcol_lt, hadj_eq, hdiam⟩ := hinv (b + 1)
  have hall := rgRun_all_colored hb (H := H) hid hid_lt
  have hget : ∀ v, (rgRun b H id (b + 1) v).color = some (rgDecompColor b H id v) := by
    intro v
    have h := hall v
    dsimp only [rgDecompColor]
    cases hc : (rgRun b H id (b + 1) v).color with
    | none => simp [hc] at h
    | some p => simp
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact hcol_lt v (rgDecompColor b H id v) (hget v)
  · intro u v huv heq
    exact hadj_eq u v (rgDecompColor b H id u) huv (hget u) (heq ▸ hget v)
  · intro u v heq hcid
    exact (hdiam u v (rgDecompColor b H id u) (hget u) (heq ▸ hget v) hcid).trans
      (Nat.cast_le.mpr (two_mul_rgRadMax_le hb))


end RozhonGhaffari

end Papers.arxiv_2402_13985
