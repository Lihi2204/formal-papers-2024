module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Shortest $M$-link Paths in Monge DAGs

This module establishes the foundational definitions and basic API for Joy Z. Wan,
*Finding a Shortest $M$-link Path in a Monge Directed Acyclic Graph* (`arXiv:2408.00227`,
Sections 1–4):

* `ResourceCost` and `CostM`: time and peak working space via `Cslib.Algorithms.Lean.TimeM`.
* `MongeDAG`: complete directed acyclic graphs $G_s$ on $[s : N]$ with submodular edge lengths,
  connected to `TauCeti.IsSubmodular` on the edge and link lattices (`EdgePoint`, `LinkPoint`).
* `DAGPath`: strictly increasing $m$-link directed paths, path concatenation/slicing, and the
  binomial path-count symmetry $\binom{N - 2}{m - 1} = \binom{N - 2}{N - m - 1}$ (Section 1).
* `minLinkLen`, `shortestLinkPaths`: $f_s(m, n)$ and $\mathcal{P}_s^*(m, n)$ with the Bellman-Ford
  recurrence (Section 2, eq. `eq_BF`).
* `minDist`, `optParents`, `minParent`, `maxParent`, `sptDepth`, `sptPath`, `shortestLinkSet`,
  `dMin`, `dMax`: shortest-path distances $F_s$, optimal parents $\Pi_s$, minimal/maximal
  shortest-path trees $T_s^{\min}, T_s^{\max}$, and link-count sets $D_s$ (Section 3).
* `MongeDAG.shift`, `paramMinDist`, `paramLinkSet`, `paramDMin`, `paramDMax`, `delta`,
  `lambdaInterval`: parametric edge shifts $G_s(\lambda)$, marginal differences $\delta_s(m, n)$,
  and parameter intervals $\Lambda_s(m, n)$ (Section 4).
-/

public section

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

/-! ### Time and Peak Working Space Cost Model -/

/-- Joint time (elementary real-RAM operations) and peak working space (memory cells) cost.
Sequential composition sums time steps and takes the maximum peak space. -/
@[ext]
structure ResourceCost where
  /-- Number of elementary real-RAM operations (oracle queries, arithmetic, comparisons, steps). -/
  steps : ℕ
  /-- Peak number of memory cells simultaneously live during the computation. -/
  space : ℕ
  deriving DecidableEq, Repr

namespace ResourceCost

instance : Zero ResourceCost := ⟨⟨0, 0⟩⟩

instance : Add ResourceCost := ⟨fun a b ↦ ⟨a.steps + b.steps, max a.space b.space⟩⟩

@[simp] theorem zero_steps : (0 : ResourceCost).steps = 0 := by rfl
@[simp] theorem zero_space : (0 : ResourceCost).space = 0 := by rfl

@[simp] theorem add_steps (a b : ResourceCost) : (a + b).steps = a.steps + b.steps := by rfl
@[simp] theorem add_space (a b : ResourceCost) : (a + b).space = max a.space b.space := by rfl

instance : AddCommMonoid ResourceCost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc, max_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm, max_comm]
  nsmul := nsmulRec

end ResourceCost

/-- Cost-tracked computation monad on `ResourceCost` using `Cslib.Algorithms.Lean.TimeM`. -/
abbrev CostM (α : Type*) := TimeM ResourceCost α

namespace CostM

universe u

/-- Record `k` elementary real-RAM time steps. -/
@[expose] def tickSteps (k : ℕ) : CostM PUnit := TimeM.tick ⟨k, 0⟩

/-- Record peak workspace of `sz` cells for a local operation. -/
@[expose] def tickSpace (sz : ℕ) : CostM PUnit := TimeM.tick ⟨0, sz⟩

/-- Record `k` steps and `sz` workspace simultaneously. -/
@[expose] def tickBoth (k sz : ℕ) : CostM PUnit := TimeM.tick ⟨k, sz⟩

/-- Execute `m` while holding `live` memory cells across the call. -/
@[expose] def withLiveSpace {α : Type u} (live : ℕ) (m : CostM α) : CostM α :=
  ⟨m.ret, ⟨m.time.steps, live + m.time.space⟩⟩

@[simp] theorem ret_tickSteps (k : ℕ) : (tickSteps k).ret = () := rfl
@[simp] theorem steps_tickSteps (k : ℕ) : (tickSteps k).time.steps = k := rfl
@[simp] theorem space_tickSteps (k : ℕ) : (tickSteps k).time.space = 0 := rfl

@[simp] theorem ret_tickSpace (sz : ℕ) : (tickSpace sz).ret = () := rfl
@[simp] theorem steps_tickSpace (sz : ℕ) : (tickSpace sz).time.steps = 0 := rfl
@[simp] theorem space_tickSpace (sz : ℕ) : (tickSpace sz).time.space = sz := rfl

@[simp] theorem ret_tickBoth (k sz : ℕ) : (tickBoth k sz).ret = () := rfl
@[simp] theorem steps_tickBoth (k sz : ℕ) : (tickBoth k sz).time.steps = k := rfl
@[simp] theorem space_tickBoth (k sz : ℕ) : (tickBoth k sz).time.space = sz := rfl

@[simp] theorem ret_withLiveSpace {α : Type u} (live : ℕ) (m : CostM α) :
    (withLiveSpace live m).ret = m.ret := rfl
@[simp] theorem steps_withLiveSpace {α : Type u} (live : ℕ) (m : CostM α) :
    (withLiveSpace live m).time.steps = m.time.steps := rfl
@[simp] theorem space_withLiveSpace {α : Type u} (live : ℕ) (m : CostM α) :
    (withLiveSpace live m).time.space = live + m.time.space := rfl

theorem steps_pure {α : Type u} (a : α) : (pure a : CostM α).time.steps = 0 := by rfl
theorem space_pure {α : Type u} (a : α) : (pure a : CostM α).time.space = 0 := by rfl

theorem steps_bind {α β : Type u} (m : CostM α) (f : α → CostM β) :
    (m >>= f).time.steps = m.time.steps + (f m.ret).time.steps := by rfl

theorem space_bind {α β : Type u} (m : CostM α) (f : α → CostM β) :
    (m >>= f).time.space = max m.time.space (f m.ret).time.space := by rfl

end CostM

/-! ### Lattices, Submodularity, and Monge DAGs (Section 1) -/

/-- A subset `L ⊆ ℕ × ℕ` is a lattice (Section 1, lines 190–193) if whenever `(i₁, j₁)` and
`(i₂, j₂)` lie in `L` with `i₁ < i₂` and `j₂ < j₁`, both `(i₁, j₂)` and `(i₂, j₁)` lie in `L`. -/
def IsLatticeSet (L : Set (ℕ × ℕ)) : Prop :=
  ∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁.1 < p₂.1 → p₂.2 < p₁.2 → (p₁.1, p₂.2) ∈ L ∧ (p₂.1, p₁.2) ∈ L

/-- A real-valued function `ρ` is submodular on a lattice set `L ⊆ ℕ × ℕ` (Section 1,
lines 194–200) if `ρ i₁ j₁ + ρ i₂ j₂ ≥ ρ i₁ j₂ + ρ i₂ j₁` for `(i₁, j₁), (i₂, j₂) ∈ L` with
`i₁ < i₂` and `j₂ < j₁`. -/
def IsSubmodularOn (L : Set (ℕ × ℕ)) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁.1 < p₂.1 → p₂.2 < p₁.2 →
    ρ p₁.1 p₂.2 + ρ p₂.1 p₁.2 ≤ ρ p₁.1 p₁.2 + ρ p₂.1 p₂.2

theorem isSubmodularOn_iff {L : Set (ℕ × ℕ)} {ρ : ℕ → ℕ → ℝ} :
    IsSubmodularOn L ρ ↔
      ∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁.1 < p₂.1 → p₂.2 < p₁.2 →
        ρ p₁.1 p₂.2 + ρ p₂.1 p₁.2 ≤ ρ p₁.1 p₁.2 + ρ p₂.1 p₂.2 := by
  rfl

/-- The edge lattice $\{(i, j) : s \le i < j \le N\}$ of a complete DAG on $[s : N]$. -/
def EdgeLattice (s N : ℕ) : Set (ℕ × ℕ) :=
  { p | s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N }

/-- The link-vertex lattice $\mathcal{L}_s = \{(m, n) : n \in [s+1 : N], m \in [1 : n - s]\}$
(Section 2, lines 229–233). -/
def LinkLattice (s N : ℕ) : Set (ℕ × ℕ) :=
  { p | s < p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 ≤ p.2 - s }

theorem mem_edgeLattice_iff {s N : ℕ} {p : ℕ × ℕ} :
    p ∈ EdgeLattice s N ↔ s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N := by
  simp [EdgeLattice]

theorem mem_linkLattice_iff {s N : ℕ} {p : ℕ × ℕ} :
    p ∈ LinkLattice s N ↔ s < p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 ≤ p.2 - s := by
  simp [LinkLattice]

theorem isLatticeSet_edgeLattice (s N : ℕ) : IsLatticeSet (EdgeLattice s N) := by
  rintro ⟨i₁, j₁⟩ ⟨hi₁, hij₁, hj₁⟩ ⟨i₂, j₂⟩ ⟨hi₂, hij₂, hj₂⟩ hlt₁ hlt₂
  exact ⟨⟨hi₁, lt_trans hlt₁ hij₂, hj₂⟩, ⟨hi₂, lt_trans hij₂ hlt₂, hj₁⟩⟩

theorem isLatticeSet_linkLattice (s N : ℕ) : IsLatticeSet (LinkLattice s N) := by
  rintro ⟨m₁, n₁⟩ ⟨hn₁, hN₁, hm₁, hle₁⟩ ⟨m₂, n₂⟩ ⟨hn₂, hN₂, hm₂, hle₂⟩ hlt₁ hlt₂
  refine ⟨⟨hn₂, hN₂, hm₁, ?_⟩, ⟨hn₁, hN₁, hm₂, ?_⟩⟩ <;> omega

/-- Bundled element of the edge lattice $\{(i, j) : s \le i < j \le N\}$ carrying the canonical
componentwise `Lattice` structure. -/
@[ext]
structure EdgePoint (s N : ℕ) where
  /-- Tail vertex $i$. -/
  fst : ℕ
  /-- Head vertex $j$. -/
  snd : ℕ
  /-- Lower bound $s \le i$. -/
  fst_ge : s ≤ fst
  /-- Strict edge orientation $i < j$. -/
  fst_lt_snd : fst < snd
  /-- Upper bound $j \le N$. -/
  snd_le : snd ≤ N

instance {s N : ℕ} : Lattice (EdgePoint s N) where
  le a b := a.fst ≤ b.fst ∧ a.snd ≤ b.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := EdgePoint.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  sup a b := ⟨max a.fst b.fst, max a.snd b.snd, le_max_of_le_left a.fst_ge,
    max_lt_max a.fst_lt_snd b.fst_lt_snd, max_le a.snd_le b.snd_le⟩
  le_sup_left _ _ := ⟨le_max_left _ _, le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_max_right _ _⟩
  sup_le _ _ _ h₁ h₂ := ⟨max_le h₁.1 h₂.1, max_le h₁.2 h₂.2⟩
  inf a b := ⟨min a.fst b.fst, min a.snd b.snd, le_min a.fst_ge b.fst_ge,
    min_lt_min a.fst_lt_snd b.fst_lt_snd, min_le_of_left_le a.snd_le⟩
  inf_le_left _ _ := ⟨min_le_left _ _, min_le_left _ _⟩
  inf_le_right _ _ := ⟨min_le_right _ _, min_le_right _ _⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_min h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

/-- Bundled element of the link-vertex lattice $\mathcal{L}_s$ carrying the canonical
componentwise `Lattice` structure. -/
@[ext]
structure LinkPoint (s N : ℕ) where
  /-- Link count $m \in [1 : n - s]$. -/
  links : ℕ
  /-- Target vertex $n \in [s + 1 : N]$. -/
  vertex : ℕ
  /-- Lower bound $s < n$. -/
  vertex_gt : s < vertex
  /-- Upper bound $n \le N$. -/
  vertex_le : vertex ≤ N
  /-- Lower bound $1 \le m$. -/
  links_pos : 1 ≤ links
  /-- Feasibility bound $m \le n - s$. -/
  links_le : links ≤ vertex - s

instance {s N : ℕ} : Lattice (LinkPoint s N) where
  le a b := a.links ≤ b.links ∧ a.vertex ≤ b.vertex
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := LinkPoint.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  sup a b := ⟨max a.links b.links, max a.vertex b.vertex, lt_max_of_lt_left a.vertex_gt,
    max_le a.vertex_le b.vertex_le, le_max_of_le_left a.links_pos, by
      have ha := a.links_le; have hb := b.links_le; omega⟩
  le_sup_left _ _ := ⟨le_max_left _ _, le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_max_right _ _⟩
  sup_le _ _ _ h₁ h₂ := ⟨max_le h₁.1 h₂.1, max_le h₁.2 h₂.2⟩
  inf a b := ⟨min a.links b.links, min a.vertex b.vertex, lt_min a.vertex_gt b.vertex_gt,
    min_le_of_left_le a.vertex_le, le_min a.links_pos b.links_pos, by
      have ha := a.links_le; have hb := b.links_le; omega⟩
  inf_le_left _ _ := ⟨min_le_left _ _, min_le_left _ _⟩
  inf_le_right _ _ := ⟨min_le_right _ _, min_le_right _ _⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_min h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

/-- Submodularity on `EdgeLattice s N` coincides with `TauCeti.IsSubmodular` on `EdgePoint s N`. -/
theorem isSubmodularOn_edgeLattice_iff_tauCeti {s N : ℕ} {ρ : ℕ → ℕ → ℝ} :
    IsSubmodularOn (EdgeLattice s N) ρ ↔
      TauCeti.IsSubmodular (fun p : EdgePoint s N ↦ ρ p.fst p.snd) := by
  rw [TauCeti.isSubmodular_def]
  constructor
  · intro h a b
    change ρ (max a.fst b.fst) (max a.snd b.snd) + ρ (min a.fst b.fst) (min a.snd b.snd) ≤
      ρ a.fst a.snd + ρ b.fst b.snd
    rcases le_total a.fst b.fst with h1 | h1 <;> rcases le_total a.snd b.snd with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, min_eq_left h1, min_eq_left h2]; linarith
    · rcases eq_or_lt_of_le h1 with heq1 | h1'
      · rw [heq1, max_self, min_self, max_eq_left h2, min_eq_right h2]
      · rcases eq_or_lt_of_le h2 with heq2 | h2'
        · rw [heq2, max_self, min_self, max_eq_right h1, min_eq_left h1]; linarith
        · rw [max_eq_right h1, max_eq_left h2, min_eq_left h1, min_eq_right h2, add_comm]
          exact h (a.fst, a.snd) ⟨a.fst_ge, a.fst_lt_snd, a.snd_le⟩
            (b.fst, b.snd) ⟨b.fst_ge, b.fst_lt_snd, b.snd_le⟩ h1' h2'
    · rcases eq_or_lt_of_le h1 with heq1 | h1'
      · rw [heq1, max_self, min_self, max_eq_right h2, min_eq_left h2]; linarith
      · rcases eq_or_lt_of_le h2 with heq2 | h2'
        · rw [heq2, max_self, min_self, max_eq_left h1, min_eq_right h1]
        · rw [max_eq_left h1, max_eq_right h2, min_eq_right h1, min_eq_left h2, add_comm]
          have := h (b.fst, b.snd) ⟨b.fst_ge, b.fst_lt_snd, b.snd_le⟩
            (a.fst, a.snd) ⟨a.fst_ge, a.fst_lt_snd, a.snd_le⟩ h1' h2'
          linarith
    · rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right h2]
  · intro h p₁ hp₁ p₂ hp₂ hlt₁ hlt₂
    let a : EdgePoint s N := ⟨p₁.1, p₁.2, hp₁.1, hp₁.2.1, hp₁.2.2⟩
    let b : EdgePoint s N := ⟨p₂.1, p₂.2, hp₂.1, hp₂.2.1, hp₂.2.2⟩
    have hab := h a b
    change ρ (max p₁.1 p₂.1) (max p₁.2 p₂.2) + ρ (min p₁.1 p₂.1) (min p₁.2 p₂.2) ≤
      ρ p₁.1 p₁.2 + ρ p₂.1 p₂.2 at hab
    rw [max_eq_right (le_of_lt hlt₁), max_eq_left (le_of_lt hlt₂),
      min_eq_left (le_of_lt hlt₁), min_eq_right (le_of_lt hlt₂)] at hab
    linarith

/-- Submodularity on `LinkLattice s N` coincides with `TauCeti.IsSubmodular` on `LinkPoint s N`. -/
theorem isSubmodularOn_linkLattice_iff_tauCeti {s N : ℕ} {ρ : ℕ → ℕ → ℝ} :
    IsSubmodularOn (LinkLattice s N) ρ ↔
      TauCeti.IsSubmodular (fun p : LinkPoint s N ↦ ρ p.links p.vertex) := by
  rw [TauCeti.isSubmodular_def]
  constructor
  · intro h a b
    change ρ (max a.links b.links) (max a.vertex b.vertex) +
      ρ (min a.links b.links) (min a.vertex b.vertex) ≤
      ρ a.links a.vertex + ρ b.links b.vertex
    rcases le_total a.links b.links with h1 | h1 <;> rcases le_total a.vertex b.vertex with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, min_eq_left h1, min_eq_left h2]; linarith
    · rcases eq_or_lt_of_le h1 with heq1 | h1'
      · rw [heq1, max_self, min_self, max_eq_left h2, min_eq_right h2]
      · rcases eq_or_lt_of_le h2 with heq2 | h2'
        · rw [heq2, max_self, min_self, max_eq_right h1, min_eq_left h1]; linarith
        · rw [max_eq_right h1, max_eq_left h2, min_eq_left h1, min_eq_right h2, add_comm]
          exact h (a.links, a.vertex) ⟨a.vertex_gt, a.vertex_le, a.links_pos, a.links_le⟩
            (b.links, b.vertex) ⟨b.vertex_gt, b.vertex_le, b.links_pos, b.links_le⟩ h1' h2'
    · rcases eq_or_lt_of_le h1 with heq1 | h1'
      · rw [heq1, max_self, min_self, max_eq_right h2, min_eq_left h2]; linarith
      · rcases eq_or_lt_of_le h2 with heq2 | h2'
        · rw [heq2, max_self, min_self, max_eq_left h1, min_eq_right h1]
        · rw [max_eq_left h1, max_eq_right h2, min_eq_right h1, min_eq_left h2, add_comm]
          have := h (b.links, b.vertex) ⟨b.vertex_gt, b.vertex_le, b.links_pos, b.links_le⟩
            (a.links, a.vertex) ⟨a.vertex_gt, a.vertex_le, a.links_pos, a.links_le⟩ h1' h2'
          linarith
    · rw [max_eq_left h1, max_eq_left h2, min_eq_right h1, min_eq_right h2]
  · intro h p₁ hp₁ p₂ hp₂ hlt₁ hlt₂
    let a : LinkPoint s N := ⟨p₁.1, p₁.2, hp₁.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2⟩
    let b : LinkPoint s N := ⟨p₂.1, p₂.2, hp₂.1, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2⟩
    have hab := h a b
    change ρ (max p₁.1 p₂.1) (max p₁.2 p₂.2) + ρ (min p₁.1 p₂.1) (min p₁.2 p₂.2) ≤
      ρ p₁.1 p₁.2 + ρ p₂.1 p₂.2 at hab
    rw [max_eq_right (le_of_lt hlt₁), max_eq_left (le_of_lt hlt₂),
      min_eq_left (le_of_lt hlt₁), min_eq_right (le_of_lt hlt₂)] at hab
    linarith

/-- A Monge directed acyclic graph $G_s$ on the integer interval $[s : N]$ ($1 \le s < N$),
with real-valued edge-length function `c` satisfying the Monge (submodularity) inequality on
$\{(i, j) : s \le i < j \le N\}$ (Section 1, lines 77–84 and 201–205). -/
@[ext]
structure MongeDAG (s N : ℕ) where
  /-- Standing lower bound $1 \le s$. -/
  hs : 1 ≤ s
  /-- Non-degeneracy $s < N$. -/
  hsN : s < N
  /-- Edge-length function $c_s(i, j)$ evaluated in constant time. -/
  c : ℕ → ℕ → ℝ
  /-- Submodularity (Monge inequality): $c(i, l) + c(j, k) \ge c(i, k) + c(j, l)$ for
  $s \le i < j < k < l \le N$. -/
  monge : ∀ {i j k l : ℕ}, s ≤ i → i < j → j < k → k < l → l ≤ N →
    c i k + c j l ≤ c i l + c j k

namespace MongeDAG

variable {s N : ℕ}

/-- Monge inequality with weak endpoint inequalities $s \le i \le j < k \le l \le N$. -/
theorem monge_le (G : MongeDAG s N) {i j k l : ℕ}
    (hi : s ≤ i) (hij : i ≤ j) (hjk : j < k) (hkl : k ≤ l) (hl : l ≤ N) :
    G.c i k + G.c j l ≤ G.c i l + G.c j k := by
  rcases eq_or_lt_of_le hij with rfl | hij'
  · linarith
  · rcases eq_or_lt_of_le hkl with rfl | hkl'
    · linarith
    · exact G.monge hi hij' hjk hkl' hl

/-- The edge-length function of a `MongeDAG` is submodular on `EdgeLattice s N`. -/
theorem isSubmodularOn_edgeLattice (G : MongeDAG s N) :
    IsSubmodularOn (EdgeLattice s N) G.c := by
  rintro ⟨i₁, j₁⟩ ⟨hi₁, _, hj₁⟩ ⟨i₂, j₂⟩ ⟨_, hij₂, _⟩ hlt₁ hlt₂
  exact G.monge hi₁ hlt₁ hij₂ hlt₂ hj₁

/-- The edge-length function of a `MongeDAG` satisfies `TauCeti.IsSubmodular` on `EdgePoint s N`. -/
theorem tauCeti_isSubmodular (G : MongeDAG s N) :
    TauCeti.IsSubmodular (fun p : EdgePoint s N ↦ G.c p.fst p.snd) :=
  isSubmodularOn_edgeLattice_iff_tauCeti.mp G.isSubmodularOn_edgeLattice

/-- The shifted Monge DAG $G_s(\lambda)$ obtained by subtracting $\lambda \in \mathbb{R}$ from
every edge length (Section 4, lines 631–633). -/
def shift (G : MongeDAG s N) (lam : ℝ) : MongeDAG s N where
  hs := G.hs
  hsN := G.hsN
  c i j := G.c i j - lam
  monge hi hij hjk hkl hl := by
    have h := G.monge hi hij hjk hkl hl
    linarith

@[simp] theorem shift_c (G : MongeDAG s N) (lam : ℝ) (i j : ℕ) :
    (G.shift lam).c i j = G.c i j - lam := by
  simp [shift]

end MongeDAG

/-! ### Directed Paths in Complete DAGs (Section 1) -/

/-- An $m$-link directed path $(v_0, v_1, \dots, v_m)$ in the complete DAG on $[s : N]$
(Section 1, lines 86–93). -/
@[ext]
structure DAGPath (s N m : ℕ) where
  /-- Strictly increasing sequence of vertices $v_0 < v_1 < \cdots < v_m$. -/
  node : Fin (m + 1) → ℕ
  /-- Each edge goes strictly forward: $v_i < v_j$ for $i < j$. -/
  strictMono : StrictMono node
  /-- The starting vertex lies in $[s : N]$. -/
  start_ge : s ≤ node 0
  /-- The ending vertex lies in $[s : N]$. -/
  end_le : node (Fin.last m) ≤ N

namespace DAGPath

variable {s N m : ℕ}

/-- Starting vertex $v_0$ of a path. -/
@[expose] def start (P : DAGPath s N m) : ℕ := P.node 0

/-- Ending vertex $v_m$ of a path. -/
@[expose] def finish (P : DAGPath s N m) : ℕ := P.node (Fin.last m)

/-- Total edge length $\sum_{i=0}^{m-1} c(v_i, v_{i+1})$ of a path. -/
def length (c : ℕ → ℕ → ℝ) (P : DAGPath s N m) : ℝ :=
  ∑ i : Fin m, c (P.node i.castSucc) (P.node i.succ)

theorem length_eq_sum (c : ℕ → ℕ → ℝ) (P : DAGPath s N m) :
    P.length c = ∑ i : Fin m, c (P.node i.castSucc) (P.node i.succ) := by
  simp [length]

theorem mem_bounds (P : DAGPath s N m) (i : Fin (m + 1)) :
    s ≤ P.node i ∧ P.node i ≤ N := by
  constructor
  · exact le_trans P.start_ge (P.strictMono.monotone (Fin.zero_le i))
  · exact le_trans (P.strictMono.monotone (Fin.le_last i)) P.end_le

theorem start_le_finish (P : DAGPath s N m) : P.start ≤ P.finish :=
  P.strictMono.monotone (Fin.zero_le _)

theorem start_lt_finish (P : DAGPath s N m) (hm : 0 < m) : P.start < P.finish :=
  P.strictMono (Fin.mk_lt_mk.mpr hm)

theorem node_ge_add (P : DAGPath s N m) (i : Fin (m + 1)) :
    P.node 0 + i.val ≤ P.node i := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hlt : P.node k.castSucc < P.node k.succ := P.strictMono Fin.castSucc_lt_succ
    simp only [Fin.val_succ]
    simp only [Fin.val_castSucc] at ih
    omega

theorem node_le_sub (P : DAGPath s N m) (i : Fin (m + 1)) :
    P.node i + (m - i.val) ≤ P.node (Fin.last m) := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast k ih =>
    have hlt : P.node k.castSucc < P.node k.succ := P.strictMono Fin.castSucc_lt_succ
    simp only [Fin.val_castSucc]
    simp only [Fin.val_succ] at ih
    omega

theorem links_le_diff (P : DAGPath s N m) : m ≤ P.finish - P.start := by
  have h := P.node_ge_add (Fin.last m)
  simp only [Fin.val_last] at h
  change P.start + m ≤ P.finish at h
  omega

/-- Injection of `DAGPath s N m` into finite functions `Fin (m + 1) → Fin (N + 1)`. -/
def toFinFun (P : DAGPath s N m) : Fin (m + 1) → Fin (N + 1) :=
  fun i ↦ ⟨P.node i, Nat.lt_succ_of_le (P.mem_bounds i).2⟩

theorem toFinFun_injective : Function.Injective (toFinFun (s := s) (N := N) (m := m)) := by
  intro P Q h
  ext i
  exact congrArg Fin.val (congrFun h i)

instance instFinite : Finite (DAGPath s N m) :=
  Finite.of_injective toFinFun toFinFun_injective

/-- The $0$-link path consisting of a single vertex `v ∈ [s : N]`. -/
def nil (v : ℕ) (hsv : s ≤ v) (hvN : v ≤ N) : DAGPath s N 0 where
  node _ := v
  strictMono a b hab := absurd hab (by omega)
  start_ge := hsv
  end_le := hvN

@[simp] theorem start_nil (v : ℕ) (hsv : s ≤ v) (hvN : v ≤ N) :
    (nil v hsv hvN).start = v := by simp [start, nil]
@[simp] theorem finish_nil (v : ℕ) (hsv : s ≤ v) (hvN : v ≤ N) :
    (nil v hsv hvN).finish = v := by simp [finish, nil]
@[simp] theorem length_nil (c : ℕ → ℕ → ℝ) (v : ℕ) (hsv : s ≤ v) (hvN : v ≤ N) :
    (nil v hsv hvN).length c = 0 := by
  simp [length]

/-- The $1$-link path `(u, v)` for `s ≤ u < v ≤ N`. -/
def singleEdge (u v : ℕ) (hsu : s ≤ u) (huv : u < v) (hvN : v ≤ N) : DAGPath s N 1 where
  node i := if i.val = 0 then u else v
  strictMono a b hab := by
    have ha : a.val = 0 := by omega
    have hb : b.val ≠ 0 := by omega
    simp [ha, hb, huv]
  start_ge := hsu
  end_le := hvN

@[simp] theorem start_singleEdge (u v : ℕ) (hsu : s ≤ u) (huv : u < v) (hvN : v ≤ N) :
    (singleEdge u v hsu huv hvN).start = u := by simp [start, singleEdge]
@[simp] theorem finish_singleEdge (u v : ℕ) (hsu : s ≤ u) (huv : u < v) (hvN : v ≤ N) :
    (singleEdge u v hsu huv hvN).finish = v := by simp [finish, singleEdge]
@[simp] theorem length_singleEdge (c : ℕ → ℕ → ℝ) (u v : ℕ) (hsu : s ≤ u) (huv : u < v)
    (hvN : v ≤ N) : (singleEdge u v hsu huv hvN).length c = c u v := by
  simp [length, singleEdge]

/-- Extend an $m$-link path `P` by appending vertex `v` (`P.finish < v ≤ N`). -/
def snoc (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v) (hvN : v ≤ N) : DAGPath s N (m + 1) where
  node := Fin.snoc (α := fun _ ↦ ℕ) P.node v
  strictMono := by
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · intro hab
      exact absurd hab (not_lt_of_ge (Fin.le_last b))
    · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · intro _
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (P.strictMono.monotone (Fin.le_last a')) hv
      · intro hab
        simp only [Fin.snoc_castSucc]
        exact P.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
  start_ge := by
    change s ≤ Fin.snoc (α := fun _ ↦ ℕ) P.node v (0 : Fin (m + 2))
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact P.start_ge
  end_le := by
    change Fin.snoc (α := fun _ ↦ ℕ) P.node v (Fin.last (m + 1)) ≤ N
    rw [Fin.snoc_last]
    exact hvN

@[simp] theorem node_snoc_castSucc (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v) (hvN : v ≤ N)
    (i : Fin (m + 1)) : (P.snoc v hv hvN).node i.castSucc = P.node i := by
  simp [snoc]

@[simp] theorem node_snoc_last (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v) (hvN : v ≤ N) :
    (P.snoc v hv hvN).node (Fin.last (m + 1)) = v := by
  simp [snoc]

@[simp] theorem start_snoc (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v) (hvN : v ≤ N) :
    (P.snoc v hv hvN).start = P.start := by
  change Fin.snoc (α := fun _ ↦ ℕ) P.node v (0 : Fin (m + 2)) = P.node 0
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

@[simp] theorem finish_snoc (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v) (hvN : v ≤ N) :
    (P.snoc v hv hvN).finish = v := by
  simp [finish, snoc]

theorem length_snoc (c : ℕ → ℕ → ℝ) (P : DAGPath s N m) (v : ℕ) (hv : P.finish < v)
    (hvN : v ≤ N) : (P.snoc v hv hvN).length c = P.length c + c P.finish v := by
  simp only [length, Fin.sum_univ_castSucc, node_snoc_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc := rfl
    rw [h1, node_snoc_castSucc]
  · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast, node_snoc_last]
    rfl

/-- Drop the last vertex of an `(m + 1)`-link path. -/
def init (P : DAGPath s N (m + 1)) : DAGPath s N m where
  node i := P.node i.castSucc
  strictMono _ _ hab := P.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)
  start_ge := P.start_ge
  end_le := (P.mem_bounds _).2

@[simp] theorem node_init (P : DAGPath s N (m + 1)) (i : Fin (m + 1)) :
    P.init.node i = P.node i.castSucc := by simp [init]

@[simp] theorem start_init (P : DAGPath s N (m + 1)) : P.init.start = P.start := by
  simp [start, init]

@[simp] theorem finish_init (P : DAGPath s N (m + 1)) :
    P.init.finish = P.node (Fin.last m).castSucc := by
  simp [finish, init]

theorem init_finish_lt (P : DAGPath s N (m + 1)) : P.init.finish < P.finish :=
  P.strictMono (Fin.castSucc_lt_last (Fin.last m))

theorem length_eq_init_add (c : ℕ → ℕ → ℝ) (P : DAGPath s N (m + 1)) :
    P.length c = P.init.length c + c P.init.finish P.finish := by
  simp only [length, init, finish, Fin.sum_univ_castSucc]
  rfl

/-- Prefix $(v_0, \dots, v_k)$ of an $m$-link path for $k \le m$. -/
def take (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) : DAGPath s N k where
  node i := P.node ⟨i.val, by omega⟩
  strictMono _ _ hab := P.strictMono (Fin.mk_lt_mk.mpr hab)
  start_ge := P.start_ge
  end_le := (P.mem_bounds _).2

@[simp] theorem node_take (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) (i : Fin (k + 1)) :
    (P.take k hk).node i = P.node ⟨i.val, by omega⟩ := by simp [take]

@[simp] theorem start_take (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) :
    (P.take k hk).start = P.start := by simp [start, take]

@[simp] theorem finish_take (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) :
    (P.take k hk).finish = P.node ⟨k, by omega⟩ := by simp [finish, take]

/-- Suffix $(v_k, \dots, v_m)$ of an $m$-link path for $k \le m$. -/
def drop (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) : DAGPath s N (m - k) where
  node i := P.node ⟨k + i.val, by omega⟩
  strictMono _ _ hab := P.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab k))
  start_ge := (P.mem_bounds _).1
  end_le := by
    have : (⟨k + (Fin.last (m - k)).val, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp; omega
    rw [this]
    exact P.end_le

@[simp] theorem node_drop (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) (i : Fin (m - k + 1)) :
    (P.drop k hk).node i = P.node ⟨k + i.val, by omega⟩ := by simp [drop]

@[simp] theorem start_drop (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) :
    (P.drop k hk).start = P.node ⟨k, by omega⟩ := by
  simp [start, drop]

@[simp] theorem finish_drop (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) :
    (P.drop k hk).finish = P.finish := by
  simp only [finish, drop, Fin.val_last]
  congr 1
  ext
  simp; omega

theorem length_take_add_drop (c : ℕ → ℕ → ℝ) (P : DAGPath s N m) (k : ℕ) (hk : k ≤ m) :
    (P.take k hk).length c + (P.drop k hk).length c = P.length c := by
  simp only [length, take, drop]
  have hsplit : ∀ f : ℕ → ℝ,
      (∑ i : Fin k, f i.val) + (∑ i : Fin (m - k), f (k + i.val)) = ∑ i : Fin m, f i.val := by
    intro f
    rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j ↦ f (k + j)),
      Fin.sum_univ_eq_sum_range]
    have hadd : k + (m - k) = m := Nat.add_sub_cancel' hk
    conv_rhs => rw [← hadd, Finset.sum_range_add]
  let f : ℕ → ℝ := fun idx ↦
    if h : idx < m then c (P.node ⟨idx, by omega⟩) (P.node ⟨idx + 1, by omega⟩) else 0
  have h1 : (∑ i : Fin k, c (P.node ⟨i.castSucc.val, by omega⟩)
      (P.node ⟨i.succ.val, by omega⟩)) = ∑ i : Fin k, f i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < m := by omega
    simp [f, hi]
  have h2 : (∑ i : Fin (m - k), c (P.node ⟨k + i.castSucc.val, by omega⟩)
      (P.node ⟨k + i.succ.val, by omega⟩)) = ∑ i : Fin (m - k), f (k + i.val) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : k + i.val < m := by omega
    simp only [f, hi, dite_true, Fin.val_castSucc, Fin.val_succ]
    congr 2
  have h3 : (∑ i : Fin m, c (P.node i.castSucc) (P.node i.succ)) = ∑ i : Fin m, f i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, i.isLt, dite_true]
    congr 2
  rw [h1, h2, h3, hsplit]

/-- Concatenate an $m_1$-link path `P` and an $m_2$-link path `Q` sharing `P.finish = Q.start`. -/
def concat {m₁ m₂ : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (h : P.finish = Q.start) : DAGPath s N (m₁ + m₂) where
  node i :=
    if hi : i.val ≤ m₁ then P.node ⟨i.val, by omega⟩
    else Q.node ⟨i.val - m₁, by omega⟩
  strictMono a b hab := by
    have hab' : a.val < b.val := hab
    by_cases ha : a.val ≤ m₁ <;> by_cases hb : b.val ≤ m₁
    · simp only [ha, hb, dite_true]
      exact P.strictMono (Fin.mk_lt_mk.mpr hab')
    · simp only [ha, hb, dite_true, dite_false]
      have h1 : P.node ⟨a.val, by omega⟩ ≤ P.finish :=
        P.strictMono.monotone (Fin.le_last _)
      have h2 : Q.start < Q.node ⟨b.val - m₁, by omega⟩ :=
        Q.strictMono (by
          change (0 : Fin (m₂ + 1)).val < b.val - m₁
          simp only [Fin.val_zero]; omega)
      omega
    · omega
    · simp only [ha, hb, dite_false]
      exact Q.strictMono (Fin.mk_lt_mk.mpr (by omega))
  start_ge := by
    simp only [Fin.val_zero, Nat.zero_le]
    exact P.start_ge
  end_le := by
    by_cases h0 : m₂ = 0
    · subst h0
      simp only [Nat.add_zero, Fin.val_last, le_refl, dite_true]
      exact P.end_le
    · have hlt : ¬ (m₁ + m₂ ≤ m₁) := by omega
      simp only [Fin.val_last, hlt, dite_false]
      have : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by ext; simp
      rw [this]
      exact Q.end_le

@[simp] theorem start_concat {m₁ m₂ : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (h : P.finish = Q.start) : (P.concat Q h).start = P.start := by
  simp [start, concat]

@[simp] theorem finish_concat {m₁ m₂ : ℕ} (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (h : P.finish = Q.start) : (P.concat Q h).finish = Q.finish := by
  by_cases h0 : m₂ = 0
  · subst h0
    simp only [finish, concat, Nat.add_zero, Fin.val_last, le_refl, dite_true]
    exact h
  · have hlt : ¬ (m₁ + m₂ ≤ m₁) := by omega
    simp only [finish, concat, Fin.val_last, hlt, dite_false]
    congr 1; ext; simp

theorem length_concat {m₁ m₂ : ℕ} (c : ℕ → ℕ → ℝ) (P : DAGPath s N m₁) (Q : DAGPath s N m₂)
    (h : P.finish = Q.start) : (P.concat Q h).length c = P.length c + Q.length c := by
  rw [← (P.concat Q h).length_take_add_drop c m₁ (Nat.le_add_right m₁ m₂)]
  congr 1
  · congr 1
    ext i
    simp [take, concat, Nat.le_of_lt_succ i.isLt]
  · have hdrop : ∀ i : Fin (m₁ + m₂ - m₁ + 1),
        ((P.concat Q h).drop m₁ (Nat.le_add_right m₁ m₂)).node i =
          Q.node ⟨i.val, by omega⟩ := by
      intro i
      simp only [drop, concat]
      by_cases hi : i.val = 0
      · simp only [hi, Nat.add_zero, le_refl, dite_true]
        exact h
      · have hgt : ¬ (m₁ + i.val ≤ m₁) := by omega
        simp only [hgt, dite_false]
        congr 1; ext; simp
    simp only [length]
    refine Finset.sum_equiv (finCongr (Nat.add_sub_cancel_left m₁ m₂))
      (fun _ ↦ by simp) (fun i _ ↦ ?_)
    rw [hdrop, hdrop]
    rfl

theorem length_shift (c : ℕ → ℕ → ℝ) (lam : ℝ) (P : DAGPath s N m) :
    P.length (fun i j ↦ c i j - lam) = P.length c - m * lam := by
  simp [length, Finset.sum_sub_distrib]

/-- Canonical $m$-link $s$-$n$ path $(s, s+1, \dots, s+m-1, n)$ for $(m, n) \in \mathcal{L}_s$. -/
def canonical {s N : ℕ} (m n : ℕ) (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ n - s) : DAGPath s N m where
  node i := if i.val < m then s + i.val else n
  strictMono a b hab := by
    have hab' : a.val < b.val := hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [ha, hb, ite_true]; omega
    · simp only [ha, hb, ite_true, ite_false]; omega
    · omega
    · omega
  start_ge := by
    have h0 : 0 < m := by omega
    simp [h0]
  end_le := by simp [hN]

@[simp] theorem start_canonical {s N : ℕ} (m n : ℕ) (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ n - s) : (canonical (s := s) (N := N) m n hn hN hm₁ hm₂).start = s := by
  have h0 : 0 < m := by omega
  simp [start, canonical, h0]

@[simp] theorem finish_canonical {s N : ℕ} (m n : ℕ) (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m)
    (hm₂ : m ≤ n - s) : (canonical (s := s) (N := N) m n hn hN hm₁ hm₂).finish = n := by
  simp [finish, canonical]

/-- Section 1 path-count symmetry (lines 158–162): the number of $m$-link $1$-$N$ paths equals
$\binom{N - 2}{m - 1} = \binom{N - 2}{N - m - 1}$ for $1 \le m \le N - 1$. -/
theorem ncard_stPaths_eq_choose {N m : ℕ} (hN : 1 < N) (hm₁ : 1 ≤ m) (hm₂ : m ≤ N - 1) :
    Set.ncard { P : DAGPath 1 N m | P.start = 1 ∧ P.finish = N } = (N - 2).choose (m - 1) ∧
    (N - 2).choose (m - 1) = (N - 2).choose (N - m - 1) := by
  classical
  have hsymm : (N - 2).choose (m - 1) = (N - 2).choose (N - m - 1) := by
    have hsub : N - 2 - (m - 1) = N - m - 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  refine ⟨?_, hsymm⟩
  let S : Finset (Finset ℕ) := (Finset.Icc 2 (N - 1)).powersetCard (m - 1)
  have hScard : S.card = (N - 2).choose (m - 1) := by
    rw [Finset.card_powersetCard, Nat.card_Icc]
    have hsub : N - 1 + 1 - 2 = N - 2 := by omega
    rw [hsub]
  rw [← hScard]
  let toSet : { P : DAGPath 1 N m // P.start = 1 ∧ P.finish = N } → { t : Finset ℕ // t ∈ S } :=
    fun ⟨P, hP⟩ ↦
      let t : Finset ℕ := (Finset.univ : Finset (Fin (m - 1))).image
        (fun i ↦ P.node ⟨i.val + 1, by omega⟩)
      ⟨t, by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rw [Finset.mem_Icc]
          have h1 : P.node 0 < P.node ⟨i.val + 1, by omega⟩ :=
            P.strictMono (by
              change (0 : Fin (m + 1)).val < i.val + 1
              simp only [Fin.val_zero]; omega)
          have h2 : P.node ⟨i.val + 1, by omega⟩ < P.node (Fin.last m) :=
            P.strictMono (by
              change i.val + 1 < (Fin.last m).val
              simp only [Fin.val_last]; omega)
          have hs1 : P.node 0 = 1 := hP.1
          have hsN : P.node (Fin.last m) = N := hP.2
          omega
        · rw [Finset.card_image_of_injective]
          · simp
          · intro a b hab
            have hinj := P.strictMono.injective hab
            exact Fin.ext (by simpa using congrArg Fin.val hinj)⟩
  have hbij : Function.Bijective toSet := by
    constructor
    · rintro ⟨P, hP⟩ ⟨Q, hQ⟩ hEq
      have hsetEq : (Finset.univ : Finset (Fin (m - 1))).image
          (fun i ↦ P.node ⟨i.val + 1, by omega⟩) =
          (Finset.univ : Finset (Fin (m - 1))).image
          (fun i ↦ Q.node ⟨i.val + 1, by omega⟩) :=
        congrArg Subtype.val hEq
      have hfun : ∀ i : Fin (m - 1),
          P.node ⟨i.val + 1, by omega⟩ = Q.node ⟨i.val + 1, by omega⟩ := by
        let fp : Fin (m - 1) ↪o ℕ :=
          OrderEmbedding.ofStrictMono (fun i ↦ P.node ⟨i.val + 1, by omega⟩)
            (fun a b hab ↦ P.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1)))
        let fq : Fin (m - 1) ↪o ℕ :=
          OrderEmbedding.ofStrictMono (fun i ↦ Q.node ⟨i.val + 1, by omega⟩)
            (fun a b hab ↦ Q.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1)))
        have hr : Set.range fp = Set.range fq := by
          ext x
          have hmem := Finset.ext_iff.mp hsetEq x
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
          exact hmem
        have hcard : (Finset.univ.image fp).card = m - 1 := by
          rw [Finset.card_image_of_injective _ fp.injective, Finset.card_fin]
        have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ.image fp) hcard
          (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) fp.strictMono
        have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ.image fp) hcard
          (fun i ↦ by
            have : fq i ∈ Set.range fq := ⟨i, rfl⟩
            rw [← hr] at this
            rcases this with ⟨j, hj⟩
            exact hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
          fq.strictMono
        intro i
        exact congrFun (h1.trans h2.symm) i
      apply Subtype.ext
      ext i
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0
        rw [hi]
        exact hP.1.trans hQ.1.symm
      · by_cases him : i.val = m
        · have hi : i = Fin.last m := Fin.ext him
          rw [hi]
          exact hP.2.trans hQ.2.symm
        · have := hfun ⟨i.val - 1, by omega⟩
          convert this using 2 <;> ext <;> simp <;> omega
    · rintro ⟨t, ht⟩
      rw [Finset.mem_powersetCard] at ht
      let e := t.orderEmbOfFin ht.2
      let f : Fin (m + 1) → ℕ := fun i ↦
        if hi0 : i.val = 0 then 1
        else if him : i.val = m then N
        else e ⟨i.val - 1, by omega⟩
      have he_mem : ∀ j : Fin (m - 1), 2 ≤ e j ∧ e j ≤ N - 1 := by
        intro j
        have hmj : e j ∈ Finset.Icc 2 (N - 1) := ht.1 (Finset.orderEmbOfFin_mem t ht.2 j)
        exact Finset.mem_Icc.mp hmj
      let P : DAGPath 1 N m :=
        { node := f
          strictMono := by
            intro a b hab
            have hab' : a.val < b.val := hab
            have hm0 : m ≠ 0 := by omega
            by_cases ha0 : a.val = 0
            · have hb0 : b.val ≠ 0 := by omega
              by_cases hbm : b.val = m
              · simp only [f, ha0, hbm, hm0, dite_true, dite_false]; omega
              · have := (he_mem ⟨b.val - 1, by omega⟩).1
                simp only [f, ha0, hb0, hbm, dite_true, dite_false]; omega
            · have ham : a.val ≠ m := by omega
              have hb0 : b.val ≠ 0 := by omega
              by_cases hbm : b.val = m
              · have := (he_mem ⟨a.val - 1, by omega⟩).2
                simp only [f, ha0, ham, hbm, hm0, dite_true, dite_false]; omega
              · simp only [f, ha0, ham, hb0, hbm, dite_false]
                exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
          start_ge := by simp [f]
          end_le := by simp [f, show m ≠ 0 by omega] }
      refine ⟨⟨P, by simp [P, start, f], by simp [P, finish, f, show m ≠ 0 by omega]⟩, ?_⟩
      apply Subtype.ext
      ext x
      simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have h1 : i.val + 1 ≠ 0 := by omega
        have h2 : i.val + 1 ≠ m := by omega
        simp only [P, f, h1, h2, dite_false, Nat.add_sub_cancel]
        exact Finset.orderEmbOfFin_mem t ht.2 i
      · intro hx
        have hrange : Set.range e = (t : Set ℕ) := Finset.range_orderEmbOfFin t ht.2
        have hx' : x ∈ Set.range e := hrange.symm ▸ hx
        rcases hx' with ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        have h2 : i.val + 1 ≠ m := by omega
        simp [P, f, h2]
  have hfin : { P : DAGPath 1 N m | P.start = 1 ∧ P.finish = N }.Finite := Set.toFinite _
  let _ : Fintype { P : DAGPath 1 N m // P.start = 1 ∧ P.finish = N } := hfin.fintype
  have heq : Fintype.card { P : DAGPath 1 N m // P.start = 1 ∧ P.finish = N } =
      Fintype.card { t : Finset ℕ // t ∈ S } :=
    Fintype.card_of_bijective hbij
  have hcard1 : hfin.toFinset.card =
      Fintype.card { P : DAGPath 1 N m // P.start = 1 ∧ P.finish = N } := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset)
  rw [Set.ncard_eq_toFinset_card _ hfin, hcard1]
  simpa [Fintype.card_coe] using heq

end DAGPath

/-! ### Shortest $m$-link Paths and Bellman-Ford Recurrence (Section 2) -/

namespace MongeDAG

variable {s N : ℕ}

/-- Minimum length $f_s(m, n)$ of all $m$-link $s$-$n$ paths in $G_s$ (Section 2, lines 234–236). -/
noncomputable def minLinkLen (G : MongeDAG s N) (m n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ P : DAGPath s N m, P.start = s ∧ P.finish = n ∧ P.length G.c = r }

/-- Set $\mathcal{P}_s^*(m, n)$ of all shortest $m$-link $s$-$n$ paths in $G_s$
(Section 2, lines 236–237). -/
def shortestLinkPaths (G : MongeDAG s N) (m n : ℕ) : Set (DAGPath s N m) :=
  { P : DAGPath s N m | P.start = s ∧ P.finish = n ∧ P.length G.c = G.minLinkLen m n }

theorem mem_shortestLinkPaths_eq_iff (G : MongeDAG s N) {m n : ℕ} {P : DAGPath s N m} :
    P ∈ G.shortestLinkPaths m n ↔
      P.start = s ∧ P.finish = n ∧ P.length G.c = G.minLinkLen m n := by
  simp [shortestLinkPaths]

private theorem pathLenSet_finite (G : MongeDAG s N) (m n : ℕ) :
    { r : ℝ | ∃ P : DAGPath s N m, P.start = s ∧ P.finish = n ∧ P.length G.c = r }.Finite := by
  refine (Set.toFinite (Set.univ : Set (DAGPath s N m))).image (DAGPath.length G.c) |>.subset ?_
  rintro r ⟨P, _, _, rfl⟩
  exact ⟨P, trivial, rfl⟩

theorem minLinkLen_le_length (G : MongeDAG s N) {m n : ℕ} (P : DAGPath s N m)
    (hs : P.start = s) (hn : P.finish = n) : G.minLinkLen m n ≤ P.length G.c :=
  csInf_le (G.pathLenSet_finite m n).bddBelow ⟨P, hs, hn, rfl⟩

theorem exists_shortestLinkPath (G : MongeDAG s N) {m n : ℕ}
    (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n - s) :
    ∃ P : DAGPath s N m, P ∈ G.shortestLinkPaths m n := by
  let S : Set ℝ :=
    { r : ℝ | ∃ P : DAGPath s N m, P.start = s ∧ P.finish = n ∧ P.length G.c = r }
  have hfin : S.Finite := G.pathLenSet_finite m n
  have hne : S.Nonempty := by
    let P := DAGPath.canonical (s := s) (N := N) m n hn hN hm₁ hm₂
    exact ⟨P.length G.c, P, by simp [P], by simp [P], rfl⟩
  obtain ⟨r, hrS, hrmin⟩ := hfin.exists_minimal hne
  have hsInf : sInf S = r := by
    apply le_antisymm
    · exact csInf_le hfin.bddBelow hrS
    · refine le_csInf hne fun x hx ↦ ?_
      by_contra hlt
      push Not at hlt
      exact absurd (hrmin hx (le_of_lt hlt)) (not_le_of_gt hlt)
  rcases hrS with ⟨P, hPs, hPn, hPl⟩
  exact ⟨P, hPs, hPn, hPl.trans hsInf.symm⟩

theorem mem_shortestLinkPaths_iff (G : MongeDAG s N) {m n : ℕ} {P : DAGPath s N m} :
    P ∈ G.shortestLinkPaths m n ↔
      P.start = s ∧ P.finish = n ∧
      ∀ Q : DAGPath s N m, Q.start = s → Q.finish = n → P.length G.c ≤ Q.length G.c := by
  constructor
  · rintro ⟨hPs, hPn, hPl⟩
    exact ⟨hPs, hPn, fun Q hQs hQn ↦ hPl ▸ G.minLinkLen_le_length Q hQs hQn⟩
  · rintro ⟨hPs, hPn, hmin⟩
    refine ⟨hPs, hPn, le_antisymm ?_ (G.minLinkLen_le_length P hPs hPn)⟩
    exact le_csInf ⟨P.length G.c, P, hPs, hPn, rfl⟩ (by
      rintro r ⟨Q, hQs, hQn, rfl⟩
      exact hmin Q hQs hQn)

theorem minLinkLen_zero (G : MongeDAG s N) : G.minLinkLen 0 s = 0 := by
  let P := DAGPath.nil (s := s) (N := N) s le_rfl (le_of_lt G.hsN)
  have hle : G.minLinkLen 0 s ≤ 0 := by
    have := G.minLinkLen_le_length (n := s) P (by simp [P]) (by simp [P])
    simpa [P] using this
  have hge : 0 ≤ G.minLinkLen 0 s :=
    le_csInf ⟨0, P, by simp [P], by simp [P], by simp [P]⟩ (by
      rintro r ⟨Q, _, _, rfl⟩
      simp [DAGPath.length])
  exact le_antisymm hle hge

/-- Base case of Bellman-Ford recurrence (Section 2, line 255): $f_s(1, j) = c_s(s, j)$. -/
theorem minLinkLen_one (G : MongeDAG s N) {j : ℕ} (hsj : s < j) (hjN : j ≤ N) :
    G.minLinkLen 1 j = G.c s j := by
  let P := DAGPath.singleEdge (s := s) (N := N) s j le_rfl hsj hjN
  apply le_antisymm
  · have := G.minLinkLen_le_length (n := j) P (by simp [P]) (by simp [P])
    simpa [P] using this
  · refine le_csInf ⟨G.c s j, P, by simp [P], by simp [P], by simp [P]⟩ ?_
    rintro r ⟨Q, hQs, hQj, rfl⟩
    have hQ : Q.length G.c = G.c s j := by
      simp only [DAGPath.length, Fin.sum_univ_one]
      have h0 : Q.node (0 : Fin 1).castSucc = s := hQs
      have h1 : Q.node (0 : Fin 1).succ = j := hQj
      rw [h0, h1]
    linarith

/-- Bellman-Ford recurrence (Section 2, eq. `eq_BF`, lines 260 and 308):
$f_s(k + 1, j) = \min_{i \in [s + k : j - 1]} (f_s(k, i) + c_s(i, j))$ for $k \ge 1$ and
$s + k < j \le N$. -/
theorem minLinkLen_succ_eq_min (G : MongeDAG s N) {k j : ℕ} (hk : 1 ≤ k)
    (hkj : s + k < j) (hjN : j ≤ N) :
    G.minLinkLen (k + 1) j =
      (Finset.Icc (s + k) (j - 1)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun i ↦ G.minLinkLen k i + G.c i j) := by
  have hne : (Finset.Icc (s + k) (j - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    obtain ⟨P, hPs, hPi, hPl⟩ := G.exists_shortestLinkPath (m := k) (n := i)
      (by omega) (by omega) hk (by omega)
    let P' := P.snoc j (by omega) hjN
    calc G.minLinkLen (k + 1) j
        ≤ P'.length G.c := G.minLinkLen_le_length P' (by simp [P', hPs]) (by simp [P'])
      _ = P.length G.c + G.c i j := by simp [P', DAGPath.length_snoc, hPi]
      _ = G.minLinkLen k i + G.c i j := by rw [hPl]
  · obtain ⟨P, hPs, hPj, hPl⟩ := G.exists_shortestLinkPath (m := k + 1) (n := j)
      (by omega) hjN (by omega) (by omega)
    let i := P.init.finish
    have hi₁ : s + k ≤ i := by
      have h := P.init.links_le_diff
      rw [DAGPath.start_init, hPs] at h
      omega
    have hi₂ : i ≤ j - 1 := by
      have h := P.init_finish_lt
      omega
    have himem : i ∈ Finset.Icc (s + k) (j - 1) := Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩
    calc (Finset.Icc (s + k) (j - 1)).inf' hne (fun u ↦ G.minLinkLen k u + G.c u j)
        ≤ G.minLinkLen k i + G.c i j := Finset.inf'_le _ himem
      _ ≤ P.init.length G.c + G.c i j := by
          gcongr
          exact G.minLinkLen_le_length P.init (by simp [hPs]) rfl
      _ = P.length G.c := by rw [P.length_eq_init_add, hPj]
      _ = G.minLinkLen (k + 1) j := hPl

/-- Optimal substructure: every prefix of a shortest $m$-link $s$-$n$ path is itself a shortest
$k$-link $s$-$v_k$ path. -/
theorem shortestLinkPaths_take (G : MongeDAG s N) {m n k : ℕ} {P : DAGPath s N m}
    (hP : P ∈ G.shortestLinkPaths m n) (hk : k ≤ m) :
    P.take k hk ∈ G.shortestLinkPaths k (P.node ⟨k, by omega⟩) := by
  rw [mem_shortestLinkPaths_iff] at hP ⊢
  refine ⟨by simp [hP.1], by simp, fun Q hQs hQf ↦ ?_⟩
  have hcat : Q.finish = (P.drop k hk).start := by simp [hQf]
  let R := Q.concat (P.drop k hk) hcat
  have hlenR : R.length G.c = Q.length G.c + (P.drop k hk).length G.c :=
    DAGPath.length_concat G.c Q (P.drop k hk) hcat
  let R' : DAGPath s N m :=
    { node := fun i ↦ R.node ⟨i.val, by omega⟩
      strictMono := fun _ _ hab ↦ R.strictMono (Fin.mk_lt_mk.mpr hab)
      start_ge := R.start_ge
      end_le := by
        have heq : (⟨(Fin.last m).val, by omega⟩ : Fin (k + (m - k) + 1)) =
            Fin.last (k + (m - k)) := by ext; simp; omega
        rw [heq]
        exact R.end_le }
  have hR's : R'.start = s := by
    change R.start = s
    simpa [R] using hQs
  have hR'f : R'.finish = n := by
    have heq : (⟨(Fin.last m).val, by omega⟩ : Fin (k + (m - k) + 1)) =
        Fin.last (k + (m - k)) := by ext; simp; omega
    change R.node ⟨(Fin.last m).val, by omega⟩ = n
    rw [heq]
    change R.finish = n
    simp [R, hP.2.1]
  have hR'len : R'.length G.c = R.length G.c := by
    simp only [DAGPath.length, R']
    refine Finset.sum_equiv (finCongr (Nat.add_sub_cancel' hk).symm) (fun _ ↦ by simp) ?_
    intro i _
    rfl
  have hPle := hP.2.2 R' hR's hR'f
  have hPsplit := P.length_take_add_drop G.c k hk
  linarith

/-- Shifting edge weights by `lam` shifts path length by `-m * lam`. -/
theorem length_shift_dag (G : MongeDAG s N) (lam : ℝ) {m : ℕ} (P : DAGPath s N m) :
    P.length (G.shift lam).c = P.length G.c - m * lam := by
  have hc : (G.shift lam).c = fun i j ↦ G.c i j - lam := by
    funext i j; exact G.shift_c lam i j
  rw [hc]
  exact P.length_shift G.c lam

/-- Shifting edge weights by `lam` shifts $f_s(m, n)$ by $-m \lambda$ (Section 4, line 638). -/
theorem minLinkLen_shift (G : MongeDAG s N) (lam : ℝ) {m n : ℕ}
    (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n - s) :
    (G.shift lam).minLinkLen m n = G.minLinkLen m n - m * lam := by
  obtain ⟨P, hP⟩ := G.exists_shortestLinkPath hn hN hm₁ hm₂
  obtain ⟨Q, hQ⟩ := (G.shift lam).exists_shortestLinkPath hn hN hm₁ hm₂
  have h1 : (G.shift lam).minLinkLen m n ≤ G.minLinkLen m n - m * lam := by
    calc (G.shift lam).minLinkLen m n
        ≤ P.length (G.shift lam).c := (G.shift lam).minLinkLen_le_length P hP.1 hP.2.1
      _ = P.length G.c - m * lam := P.length_shift G.c lam
      _ = G.minLinkLen m n - m * lam := by rw [hP.2.2]
  have h2 : G.minLinkLen m n - m * lam ≤ (G.shift lam).minLinkLen m n := by
    have hle := G.minLinkLen_le_length Q hQ.1 hQ.2.1
    have hQl : Q.length (G.shift lam).c = Q.length G.c - m * lam := Q.length_shift G.c lam
    linarith [hQ.2.2]
  exact le_antisymm h1 h2

/-- The set of shortest $m$-link $s$-$n$ paths is invariant under edge shifts $G_s(\lambda)$
(Section 4, lines 634–636). -/
theorem shortestLinkPaths_shift (G : MongeDAG s N) (lam : ℝ) {m n : ℕ}
    (hn : s < n) (hN : n ≤ N) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n - s) :
    (G.shift lam).shortestLinkPaths m n = G.shortestLinkPaths m n := by
  ext P
  simp only [shortestLinkPaths, Set.mem_ofPred_eq, G.minLinkLen_shift lam hn hN hm₁ hm₂,
    show P.length (G.shift lam).c = P.length G.c - m * lam from P.length_shift G.c lam]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by linarith⟩

/-! ### Shortest-Path Distances, Parents, Trees, and Link Sets (Section 3) -/

/-- Minimum length $F_s(n)$ of all $s$-$n$ paths in $G_s$ (Section 3, lines 403–410). -/
noncomputable def minDist (G : MongeDAG s N) (n : ℕ) : ℝ :=
  if h : s < n then
    (Finset.Icc 1 (n - s)).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun m ↦ G.minLinkLen m n)
  else 0

theorem minDist_self (G : MongeDAG s N) : G.minDist s = 0 := by
  simp [minDist]

theorem minDist_eq_min_minLinkLen (G : MongeDAG s N) {n : ℕ} (hn : s < n) :
    G.minDist n =
      (Finset.Icc 1 (n - s)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun m ↦ G.minLinkLen m n) := by
  simp [minDist, hn]

theorem minDist_le_minLinkLen (G : MongeDAG s N) {m n : ℕ}
    (hn : s < n) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n - s) :
    G.minDist n ≤ G.minLinkLen m n := by
  rw [G.minDist_eq_min_minLinkLen hn]
  exact Finset.inf'_le (f := fun k ↦ G.minLinkLen k n) (Finset.mem_Icc.mpr ⟨hm₁, hm₂⟩)

theorem minDist_le_length (G : MongeDAG s N) {m n : ℕ} (P : DAGPath s N m)
    (hs : P.start = s) (hn : P.finish = n) : G.minDist n ≤ P.length G.c := by
  by_cases hm : m = 0
  · subst hm
    have hsn : s = n := by
      have h1 : P.node 0 = P.node (Fin.last 0) := rfl
      rw [← hs, ← hn]; exact h1
    subst hsn
    simp [minDist_self, DAGPath.length]
  · have hsn : s < n := by
      rw [← hs, ← hn]; exact P.start_lt_finish (Nat.pos_of_ne_zero hm)
    have hm₂ : m ≤ n - s := by
      have := P.links_le_diff; rw [hs, hn] at this; exact this
    exact le_trans (G.minDist_le_minLinkLen hsn (Nat.pos_of_ne_zero hm) hm₂)
      (G.minLinkLen_le_length P hs hn)

theorem exists_shortestPath (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    ∃ m, ∃ P : DAGPath s N m, P.start = s ∧ P.finish = n ∧ P.length G.c = G.minDist n := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · exact ⟨0, DAGPath.nil s le_rfl (le_of_lt G.hsN), by simp, by simp, by simp [minDist_self]⟩
  · have hne : (Finset.Icc 1 (n - s)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hne (fun m ↦ G.minLinkLen m n)
    rcases Finset.mem_Icc.mp hm with ⟨hm₁, hm₂⟩
    obtain ⟨P, hPs, hPn, hPl⟩ := G.exists_shortestLinkPath hlt hnN hm₁ hm₂
    refine ⟨m, P, hPs, hPn, ?_⟩
    rw [hPl, G.minDist_eq_min_minLinkLen hlt, hmeq]

/-- Dynamic programming recurrence for $F_s(n)$ (Section 3, lines 406–410):
$F_s(n) = \min_{i \in [s : n - 1]} (F_s(i) + c_s(i, n))$ for $n \in [s + 1 : N]$. -/
theorem minDist_eq_min_pred (G : MongeDAG s N) {n : ℕ} (hn : s < n) (hnN : n ≤ N) :
    G.minDist n =
      (Finset.Ico s n).inf' (Finset.nonempty_Ico.mpr hn) (fun i ↦ G.minDist i + G.c i n) := by
  have hne : (Finset.Ico s n).Nonempty := Finset.nonempty_Ico.mpr hn
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hsi, hin⟩
    obtain ⟨m, P, hPs, hPi, hPl⟩ := G.exists_shortestPath hsi (by omega)
    let P' := P.snoc n (by omega) hnN
    calc G.minDist n
        ≤ P'.length G.c := G.minDist_le_length P' (by simp [P', hPs]) (by simp [P'])
      _ = P.length G.c + G.c i n := by simp [P', DAGPath.length_snoc, hPi]
      _ = G.minDist i + G.c i n := by rw [hPl]
  · obtain ⟨m, P, hPs, hPn, hPl⟩ := G.exists_shortestPath (le_of_lt hn) hnN
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have : P.start = P.finish := rfl
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
    let i := P.init.finish
    have himem : i ∈ Finset.Ico s n := Finset.mem_Ico.mpr
      ⟨by rw [← hPs, ← DAGPath.start_init]; exact P.init.start_le_finish,
       by rw [← hPn]; exact P.init_finish_lt⟩
    calc (Finset.Ico s n).inf' hne (fun u ↦ G.minDist u + G.c u n)
        ≤ G.minDist i + G.c i n := Finset.inf'_le (f := fun u ↦ G.minDist u + G.c u n) himem
      _ ≤ P.init.length G.c + G.c i n := by
          gcongr
          exact G.minDist_le_length P.init (by simp [hPs]) rfl
      _ = P.length G.c := by rw [P.length_eq_init_add, hPn]
      _ = G.minDist n := hPl

theorem minDist_le_pred (G : MongeDAG s N) {i n : ℕ} (hsi : s ≤ i) (hin : i < n) (hnN : n ≤ N) :
    G.minDist n ≤ G.minDist i + G.c i n := by
  rw [G.minDist_eq_min_pred (lt_of_le_of_lt hsi hin) hnN]
  exact Finset.inf'_le (f := fun u ↦ G.minDist u + G.c u n) (Finset.mem_Ico.mpr ⟨hsi, hin⟩)

/-- Optimal parent set $\Pi_s(n)$ (Section 3, lines 413–418):
$\Pi_s(s) = \{0\}$, and $\Pi_s(n) = \arg\min_{i \in [s : n - 1]} (F_s(i) + c_s(i, n))$ for
$n \in [s + 1 : N]$. -/
noncomputable def optParents (G : MongeDAG s N) (n : ℕ) : Finset ℕ :=
  if s < n then
    (Finset.Ico s n).filter (fun i ↦ G.minDist i + G.c i n = G.minDist n)
  else {0}

theorem optParents_self (G : MongeDAG s N) : G.optParents s = {0} := by
  simp [optParents]

theorem mem_optParents_iff (G : MongeDAG s N) {i n : ℕ} (hn : s < n) :
    i ∈ G.optParents n ↔ s ≤ i ∧ i < n ∧ G.minDist i + G.c i n = G.minDist n := by
  simp [optParents, hn, and_assoc]

theorem optParents_nonempty (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    (G.optParents n).Nonempty := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · simp [optParents_self]
  · have hne : (Finset.Ico s n).Nonempty := Finset.nonempty_Ico.mpr hlt
    obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_inf' hne (fun u ↦ G.minDist u + G.c u n)
    refine ⟨i, (G.mem_optParents_iff hlt).mpr ?_⟩
    rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
    exact ⟨h1, h2, by rw [G.minDist_eq_min_pred hlt hnN, hieq]⟩

/-- Minimal optimal parent $\pi_s^{\min}(n) = \min \Pi_s(n)$ (Section 3, lines 422–425). -/
noncomputable def minParent (G : MongeDAG s N) (n : ℕ) : ℕ :=
  if h : (G.optParents n).Nonempty then (G.optParents n).min' h else 0

/-- Maximal optimal parent $\pi_s^{\max}(n) = \max \Pi_s(n)$ (Section 3, lines 422–425). -/
noncomputable def maxParent (G : MongeDAG s N) (n : ℕ) : ℕ :=
  if h : (G.optParents n).Nonempty then (G.optParents n).max' h else 0

theorem minParent_self (G : MongeDAG s N) : G.minParent s = 0 := by
  simp [minParent, optParents_self]

theorem maxParent_self (G : MongeDAG s N) : G.maxParent s = 0 := by
  simp [maxParent, optParents_self]

theorem minParent_mem (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    G.minParent n ∈ G.optParents n := by
  have hne := G.optParents_nonempty hsn hnN
  simp only [minParent, hne, dite_true]
  exact Finset.min'_mem _ hne

theorem maxParent_mem (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) (hnN : n ≤ N) :
    G.maxParent n ∈ G.optParents n := by
  have hne := G.optParents_nonempty hsn hnN
  simp only [maxParent, hne, dite_true]
  exact Finset.max'_mem _ hne

theorem minParent_le_of_mem (G : MongeDAG s N) {i n : ℕ} (hi : i ∈ G.optParents n) :
    G.minParent n ≤ i := by
  have hne : (G.optParents n).Nonempty := ⟨i, hi⟩
  simp only [minParent, hne, dite_true]
  exact Finset.min'_le _ i hi

theorem le_maxParent_of_mem (G : MongeDAG s N) {i n : ℕ} (hi : i ∈ G.optParents n) :
    i ≤ G.maxParent n := by
  have hne : (G.optParents n).Nonempty := ⟨i, hi⟩
  simp only [maxParent, hne, dite_true]
  exact Finset.le_max' _ i hi

/-- A parent selection $\pi : [s + 1 : N] \to [s : N - 1]$ defining a shortest-path tree in $G_s$
(Section 3, lines 419–422). -/
def IsParentSelection (G : MongeDAG s N) (π : ℕ → ℕ) : Prop :=
  π s = 0 ∧ ∀ n, s < n → n ≤ N → π n ∈ G.optParents n

theorem isParentSelection_minParent (G : MongeDAG s N) : G.IsParentSelection G.minParent :=
  ⟨G.minParent_self, fun _ hn hnN ↦ G.minParent_mem (le_of_lt hn) hnN⟩

theorem isParentSelection_maxParent (G : MongeDAG s N) : G.IsParentSelection G.maxParent :=
  ⟨G.maxParent_self, fun _ hn hnN ↦ G.maxParent_mem (le_of_lt hn) hnN⟩

/-- Depth of node `n` in the tree defined by a parent selection `π` with `s ≤ π k < k` for
`k ∈ [s + 1 : N]`. -/
def sptDepth (s : ℕ) (π : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : s < n ∧ π n < n then 1 + sptDepth s π (π n) else 0
termination_by n
decreasing_by exact h.2

theorem sptDepth_self (s : ℕ) (π : ℕ → ℕ) : sptDepth s π s = 0 := by
  rw [sptDepth]; simp

theorem sptDepth_of_parentSelection (G : MongeDAG s N) {π : ℕ → ℕ}
    (hπ : G.IsParentSelection π) {n : ℕ} (hn : s < n) (hnN : n ≤ N) :
    sptDepth s π n = 1 + sptDepth s π (π n) := by
  have hlt : π n < n := ((G.mem_optParents_iff hn).mp (hπ.2 n hn hnN)).2.1
  rw [sptDepth]
  simp [hn, hlt]

private theorem dagPath_cast_start {k₁ k₂ : ℕ} (hk : k₁ = k₂) (P : DAGPath s N k₁) :
    (hk ▸ P).start = P.start := by subst hk; rfl

private theorem dagPath_cast_finish {k₁ k₂ : ℕ} (hk : k₁ = k₂) (P : DAGPath s N k₁) :
    (hk ▸ P).finish = P.finish := by subst hk; rfl

private theorem dagPath_cast_length {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c : ℕ → ℕ → ℝ)
    (P : DAGPath s N k₁) : (hk ▸ P).length c = P.length c := by subst hk; rfl

private def sptPathAux (G : MongeDAG s N) (π : ℕ → ℕ) (hπ : G.IsParentSelection π) :
    (n : ℕ) → s ≤ n → n ≤ N →
      { P : DAGPath s N (sptDepth s π n) //
        P.start = s ∧ P.finish = n ∧ P.length G.c = G.minDist n }
  | n, hsn, hnN =>
    if h : s < n then
      have hmem := (G.mem_optParents_iff h).mp (hπ.2 n h hnN)
      have hlt : π n < n := hmem.2.1
      have hd : sptDepth s π (π n) + 1 = sptDepth s π n := by
        rw [G.sptDepth_of_parentSelection hπ h hnN, Nat.add_comm]
      let prev := sptPathAux G π hπ (π n) hmem.1 (by omega)
      let Pext := prev.val.snoc n (by rw [prev.property.2.1]; exact hlt) hnN
      ⟨hd ▸ Pext, by
        refine ⟨?_, ?_, ?_⟩
        · rw [dagPath_cast_start, DAGPath.start_snoc, prev.property.1]
        · rw [dagPath_cast_finish, DAGPath.finish_snoc]
        · rw [dagPath_cast_length, DAGPath.length_snoc, prev.property.2.1, prev.property.2.2,
            hmem.2.2]⟩
    else
      have heq : n = s := by omega
      have hd : 0 = sptDepth s π n := by rw [heq, sptDepth_self]
      ⟨hd ▸ DAGPath.nil n hsn hnN, by
        refine ⟨?_, ?_, ?_⟩
        · rw [dagPath_cast_start, DAGPath.start_nil, heq]
        · rw [dagPath_cast_finish, DAGPath.finish_nil]
        · rw [dagPath_cast_length, DAGPath.length_nil, heq, minDist_self]⟩
termination_by n _ _ => n
decreasing_by exact hlt

/-- Tree path from `s` to `n` in the shortest-path tree defined by parent selection `π`. -/
def sptPath (G : MongeDAG s N) (π : ℕ → ℕ) (hπ : G.IsParentSelection π)
    (n : ℕ) (hsn : s ≤ n) (hnN : n ≤ N) : DAGPath s N (sptDepth s π n) :=
  (G.sptPathAux π hπ n hsn hnN).val

/-- Every tree path in an SPT starts at `s`, ends at `n`, and has length `F_s(n)`
(Section 3, lines 395–397). -/
theorem sptPath_spec (G : MongeDAG s N) (π : ℕ → ℕ) (hπ : G.IsParentSelection π)
    (n : ℕ) (hsn : s ≤ n) (hnN : n ≤ N) :
    (G.sptPath π hπ n hsn hnN).start = s ∧
    (G.sptPath π hπ n hsn hnN).finish = n ∧
    (G.sptPath π hπ n hsn hnN).length G.c = G.minDist n :=
  (G.sptPathAux π hπ n hsn hnN).property

/-- The set $D_s(n)$ of link counts of all shortest $s$-$n$ paths in $G_s$
(Section 3, lines 435–449). -/
noncomputable def shortestLinkSet (G : MongeDAG s N) (n : ℕ) : Finset ℕ :=
  if s < n then
    (Finset.Icc 1 (n - s)).filter (fun m ↦ G.minLinkLen m n = G.minDist n)
  else {0}

theorem shortestLinkSet_self (G : MongeDAG s N) : G.shortestLinkSet s = {0} := by
  simp [shortestLinkSet]

theorem mem_shortestLinkSet_iff (G : MongeDAG s N) {m n : ℕ} (hn : s < n) :
    m ∈ G.shortestLinkSet n ↔ 1 ≤ m ∧ m ≤ n - s ∧ G.minLinkLen m n = G.minDist n := by
  simp [shortestLinkSet, hn, and_assoc]

theorem shortestLinkSet_nonempty (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) :
    (G.shortestLinkSet n).Nonempty := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · simp [shortestLinkSet_self]
  · have hne : (Finset.Icc 1 (n - s)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hne (fun m ↦ G.minLinkLen m n)
    rcases Finset.mem_Icc.mp hm with ⟨hm₁, hm₂⟩
    exact ⟨m, (G.mem_shortestLinkSet_iff hlt).mpr ⟨hm₁, hm₂, by
      rw [G.minDist_eq_min_minLinkLen hlt, hmeq]⟩⟩

/-- Least number of links $d_s^{\min}(n) = \min D_s(n)$ of a shortest $s$-$n$ path
(Section 3, lines 436–438). -/
noncomputable def dMin (G : MongeDAG s N) (n : ℕ) : ℕ :=
  if h : (G.shortestLinkSet n).Nonempty then (G.shortestLinkSet n).min' h else 0

/-- Greatest number of links $d_s^{\max}(n) = \max D_s(n)$ of a shortest $s$-$n$ path
(Section 3, lines 437–438). -/
noncomputable def dMax (G : MongeDAG s N) (n : ℕ) : ℕ :=
  if h : (G.shortestLinkSet n).Nonempty then (G.shortestLinkSet n).max' h else 0

theorem dMin_self (G : MongeDAG s N) : G.dMin s = 0 := by
  simp [dMin, shortestLinkSet_self]

theorem dMax_self (G : MongeDAG s N) : G.dMax s = 0 := by
  simp [dMax, shortestLinkSet_self]

theorem dMin_mem (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) :
    G.dMin n ∈ G.shortestLinkSet n := by
  have hne := G.shortestLinkSet_nonempty hsn
  simp only [dMin, hne, dite_true]
  exact Finset.min'_mem _ hne

theorem dMax_mem (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) :
    G.dMax n ∈ G.shortestLinkSet n := by
  have hne := G.shortestLinkSet_nonempty hsn
  simp only [dMax, hne, dite_true]
  exact Finset.max'_mem _ hne

theorem dMin_le_of_mem (G : MongeDAG s N) {m n : ℕ} (hm : m ∈ G.shortestLinkSet n) :
    G.dMin n ≤ m := by
  have hne : (G.shortestLinkSet n).Nonempty := ⟨m, hm⟩
  simp only [dMin, hne, dite_true]
  exact Finset.min'_le _ m hm

theorem le_dMax_of_mem (G : MongeDAG s N) {m n : ℕ} (hm : m ∈ G.shortestLinkSet n) :
    m ≤ G.dMax n := by
  have hne : (G.shortestLinkSet n).Nonempty := ⟨m, hm⟩
  simp only [dMax, hne, dite_true]
  exact Finset.le_max' _ m hm

theorem dMin_le_dMax (G : MongeDAG s N) {n : ℕ} (hsn : s ≤ n) : G.dMin n ≤ G.dMax n :=
  G.dMin_le_of_mem (G.dMax_mem hsn)

theorem dMin_pos (G : MongeDAG s N) {n : ℕ} (hn : s < n) : 1 ≤ G.dMin n :=
  ((G.mem_shortestLinkSet_iff hn).mp (G.dMin_mem (le_of_lt hn))).1

theorem dMax_le_sub (G : MongeDAG s N) {n : ℕ} (hn : s < n) : G.dMax n ≤ n - s :=
  ((G.mem_shortestLinkSet_iff hn).mp (G.dMax_mem (le_of_lt hn))).2.1

/-! ### Parametric Shortest-Path Quantities (Section 4) -/

/-- Minimum $s$-$n$ path length $F_s(\lambda, n)$ in the shifted DAG $G_s(\lambda)$
(Section 4, lines 652–665). -/
noncomputable abbrev paramMinDist (G : MongeDAG s N) (lam : ℝ) (n : ℕ) : ℝ :=
  (G.shift lam).minDist n

/-- Set $D_s(\lambda, n)$ of link counts of shortest $s$-$n$ paths in $G_s(\lambda)$
(Section 4, lines 654–665). -/
noncomputable abbrev paramLinkSet (G : MongeDAG s N) (lam : ℝ) (n : ℕ) : Finset ℕ :=
  (G.shift lam).shortestLinkSet n

/-- Minimal link count $d_s^{\min}(\lambda, n)$ of a shortest $s$-$n$ path in $G_s(\lambda)$. -/
noncomputable abbrev paramDMin (G : MongeDAG s N) (lam : ℝ) (n : ℕ) : ℕ :=
  (G.shift lam).dMin n

/-- Maximal link count $d_s^{\max}(\lambda, n)$ of a shortest $s$-$n$ path in $G_s(\lambda)$. -/
noncomputable abbrev paramDMax (G : MongeDAG s N) (lam : ℝ) (n : ℕ) : ℕ :=
  (G.shift lam).dMax n

/-- Marginal difference $\delta_s(m, n) = f_s(m + 1, n) - f_s(m, n) \in [-\infty, +\infty]$
for $0 \le m \le n - s$ (Section 4, lines 702–713):
$\delta_s(0, n) = -\infty$, $\delta_s(n - s, n) = +\infty$, and
$\delta_s(m, n) = f_s(m + 1, n) - f_s(m, n)$ for $1 \le m < n - s$. -/
noncomputable def delta (G : MongeDAG s N) (m n : ℕ) : EReal :=
  if m = 0 then ⊥
  else if m < n - s then ((G.minLinkLen (m + 1) n - G.minLinkLen m n : ℝ) : EReal)
  else ⊤

/-- Finite real value of $\delta_s(m, n) = f_s(m + 1, n) - f_s(m, n)$ when $1 \le m < n - s$. -/
noncomputable abbrev deltaReal (G : MongeDAG s N) (m n : ℕ) : ℝ :=
  G.minLinkLen (m + 1) n - G.minLinkLen m n

theorem delta_zero (G : MongeDAG s N) (n : ℕ) : G.delta 0 n = ⊥ := by
  simp [delta]

theorem delta_eq_coe (G : MongeDAG s N) {m n : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m < n - s) :
    G.delta m n = (G.deltaReal m n : EReal) := by
  simp [delta, deltaReal, show m ≠ 0 by omega, hm₂]

theorem delta_top (G : MongeDAG s N) {m n : ℕ} (hm₁ : 1 ≤ m) (hm₂ : n - s ≤ m) :
    G.delta m n = ⊤ := by
  simp [delta, show m ≠ 0 by omega, not_lt_of_ge hm₂]

/-- Parameter interval $\Lambda_s(m, n) = \{\lambda \in \mathbb{R} :
\delta_s(m - 1, n) \le \lambda \le \delta_s(m, n)\}$ (excluding infinite endpoints,
Section 4, lines 808–816). -/
def lambdaInterval (G : MongeDAG s N) (m n : ℕ) : Set ℝ :=
  { lam : ℝ | G.delta (m - 1) n ≤ (lam : EReal) ∧ (lam : EReal) ≤ G.delta m n }

theorem mem_lambdaInterval_iff (G : MongeDAG s N) {m n : ℕ} {lam : ℝ} :
    lam ∈ G.lambdaInterval m n ↔
      G.delta (m - 1) n ≤ (lam : EReal) ∧ (lam : EReal) ≤ G.delta m n := by
  simp [lambdaInterval]

end MongeDAG

end Papers.arxiv_2408_00227
