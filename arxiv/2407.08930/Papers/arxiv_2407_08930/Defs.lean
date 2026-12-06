module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Bhoumik, Ritajit Majumdar,
   Susmita Sur-Kolay, "Resource-aware scheduling of multiple quantum circuits on a hardware
   device", arXiv:2407.08930, https://arxiv.org/abs/2407.08930. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Resource-Aware Intra-Device Quantum Circuit Scheduling

This module formalizes the core mathematical definitions from Sections 2--4 of
*Resource-aware scheduling of multiple quantum circuits on a hardware device*
(`arXiv:2407.08930`, `main.tex`):

- Hardware coupling maps as `SimpleGraph V` with canonical graph distance `SimpleGraph.edist`.
- Layout overlap distance (`layoutDist`), `b`-overlap (`HasBOverlap`, `main.tex:136`),
  `b`-non-overlapping layouts (`IsBNonOverlapping`, `main.tex:136`), the `≤ b` variant used in
  Algorithm 2 (`HasLeBOverlap`, `main.tex:199`), and inner boundary qubits (`boundaryQubits`,
  `main.tex:143, 596`).
- `ε`-filtered layout subsets (`epsilonLayouts`, `main.tex:218`).
- Scheduling instances (`SchedulingInstance`), compatibility graph vertices (`CompatVertex`),
  the compatibility graph (`compatibilityGraph`, `main.tex:313, 318-349`), and raw/inverted edge
  weights (`rawEdgeWeight`, `compatEdgeWeight`, `main.tex:339-346`).
- The integer linear program constraints (literal `eq:constraint2` at `main.tex:269-272` and
  repaired pairwise/big-M variants) and objective function (`ilpObjective`, `main.tex:281`).

All definitions and results live inside `namespace Papers.arxiv_2407_08930` and use standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_08930

section OverlapAndBoundary

variable {V : Type*}

/-- Minimum graph distance (`ℕ∞`) between any qubit in layout `l₁` and any qubit in layout `l₂`
on hardware coupling map `H` (`main.tex:136, 596`). Returns `⊤` if either layout is empty or no
pair of qubits across `l₁` and `l₂` lies in the same connected component. -/
noncomputable def layoutDist (H : SimpleGraph V) (l₁ l₂ : Set V) : ℕ∞ :=
  ⨅ q₁ ∈ l₁, ⨅ q₂ ∈ l₂, H.edist q₁ q₂

/-- Two layouts `l₁` and `l₂` have **`b`-overlap** if there exist `q₁ ∈ l₁` and `q₂ ∈ l₂` with
graph distance `d(q₁, q₂) < b` (`main.tex:136`). -/
def HasBOverlap (H : SimpleGraph V) (b : ℕ) (l₁ l₂ : Set V) : Prop :=
  ∃ q₁ ∈ l₁, ∃ q₂ ∈ l₂, H.edist q₁ q₂ < b

/-- Two layouts `l₁` and `l₂` are **`b`-non-overlapping** if every `q₁ ∈ l₁` and `q₂ ∈ l₂`
satisfy `d(q₁, q₂) ≥ b` (`main.tex:136`). -/
def IsBNonOverlapping (H : SimpleGraph V) (b : ℕ) (l₁ l₂ : Set V) : Prop :=
  ∀ q₁ ∈ l₁, ∀ q₂ ∈ l₂, (b : ℕ∞) ≤ H.edist q₁ q₂

/-- The closed-threshold overlap predicate `∃ q₁ ∈ l₁, ∃ q₂ ∈ l₂, d(q₁, q₂) ≤ b` corresponding
to the `d ≤ b` test in Algorithm 2 (`main.tex:199`) and the `b`-qubit gap convention in
Section 5.2 (`main.tex:513`). -/
def HasLeBOverlap (H : SimpleGraph V) (b : ℕ) (l₁ l₂ : Set V) : Prop :=
  ∃ q₁ ∈ l₁, ∃ q₂ ∈ l₂, H.edist q₁ q₂ ≤ b

/-- The **boundary qubits** of a layout `l` on hardware coupling map `H`: qubits `q ∈ l` that
are adjacent to at least one qubit `q' ∉ l` (`main.tex:143, 596`). -/
def boundaryQubits (H : SimpleGraph V) (l : Set V) : Set V :=
  {q ∈ l | ∃ q', H.Adj q q' ∧ q' ∉ l}

/-- Finite-set version of `boundaryQubits` for a layout `l : Finset V`. -/
def boundaryQubitsFinset [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (l : Finset V) : Finset V :=
  l.filter fun q ↦ ∃ q' : V, H.Adj q q' ∧ q' ∉ l

/-- Characterization of `HasBOverlap` (`main.tex:136`). -/
theorem hasBOverlap_iff {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasBOverlap H b l₁ l₂ ↔ ∃ q₁ ∈ l₁, ∃ q₂ ∈ l₂, H.edist q₁ q₂ < b :=
  Iff.rfl

/-- Characterization of `IsBNonOverlapping` (`main.tex:136`). -/
theorem isBNonOverlapping_iff {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    IsBNonOverlapping H b l₁ l₂ ↔ ∀ q₁ ∈ l₁, ∀ q₂ ∈ l₂, (b : ℕ∞) ≤ H.edist q₁ q₂ :=
  Iff.rfl

/-- Characterization of `HasLeBOverlap` (`main.tex:199`). -/
theorem hasLeBOverlap_iff {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasLeBOverlap H b l₁ l₂ ↔ ∃ q₁ ∈ l₁, ∃ q₂ ∈ l₂, H.edist q₁ q₂ ≤ b :=
  Iff.rfl

/-- Characterization of membership in `boundaryQubits`. -/
theorem mem_boundaryQubits_iff {H : SimpleGraph V} {l : Set V} {q : V} :
    q ∈ boundaryQubits H l ↔ q ∈ l ∧ ∃ q', H.Adj q q' ∧ q' ∉ l :=
  Iff.rfl

/-- Every boundary qubit of `l` belongs to `l`. -/
theorem boundaryQubits_subset (H : SimpleGraph V) (l : Set V) :
    boundaryQubits H l ⊆ l :=
  fun _ hq ↦ hq.1

/-- Characterization of membership in `boundaryQubitsFinset`. -/
theorem mem_boundaryQubitsFinset_iff [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {l : Finset V} {q : V} :
    q ∈ boundaryQubitsFinset H l ↔ q ∈ l ∧ ∃ q' : V, H.Adj q q' ∧ q' ∉ l := by
  simp [boundaryQubitsFinset]

/-- Coercion of `boundaryQubitsFinset` matches `boundaryQubits`. -/
theorem coe_boundaryQubitsFinset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (l : Finset V) :
    (boundaryQubitsFinset H l : Set V) = boundaryQubits H (l : Set V) := by
  ext q
  simp [mem_boundaryQubitsFinset_iff, mem_boundaryQubits_iff]

/-- `boundaryQubitsFinset H l` is a subset of `l`. -/
theorem boundaryQubitsFinset_subset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (l : Finset V) :
    boundaryQubitsFinset H l ⊆ l :=
  Finset.filter_subset _ l

/-- `layoutDist` is bounded above by every pairwise distance between `l₁` and `l₂`. -/
theorem layoutDist_le {H : SimpleGraph V} {l₁ l₂ : Set V} {q₁ q₂ : V}
    (h₁ : q₁ ∈ l₁) (h₂ : q₂ ∈ l₂) :
    layoutDist H l₁ l₂ ≤ H.edist q₁ q₂ := by
  unfold layoutDist
  exact iInf₂_le_of_le q₁ h₁ (iInf₂_le q₂ h₂)

/-- Lower bound characterization for `layoutDist`. -/
theorem le_layoutDist_iff {H : SimpleGraph V} {l₁ l₂ : Set V} {d : ℕ∞} :
    d ≤ layoutDist H l₁ l₂ ↔ ∀ q₁ ∈ l₁, ∀ q₂ ∈ l₂, d ≤ H.edist q₁ q₂ := by
  simp only [layoutDist, le_iInf_iff]

/-- Symmetry of `layoutDist`. -/
theorem layoutDist_comm (H : SimpleGraph V) (l₁ l₂ : Set V) :
    layoutDist H l₁ l₂ = layoutDist H l₂ l₁ := by
  apply le_antisymm
  · rw [le_layoutDist_iff]
    intro q₂ h₂ q₁ h₁
    rw [SimpleGraph.edist_comm]
    exact layoutDist_le h₁ h₂
  · rw [le_layoutDist_iff]
    intro q₁ h₁ q₂ h₂
    rw [SimpleGraph.edist_comm]
    exact layoutDist_le h₂ h₁

/-- `layoutDist` is antitone in both layouts. -/
theorem layoutDist_anti {H : SimpleGraph V} {l₁ l₁' l₂ l₂' : Set V}
    (h₁ : l₁ ⊆ l₁') (h₂ : l₂ ⊆ l₂') :
    layoutDist H l₁' l₂' ≤ layoutDist H l₁ l₂ := by
  rw [le_layoutDist_iff]
  intro q₁ hq₁ q₂ hq₂
  exact layoutDist_le (h₁ hq₁) (h₂ hq₂)

/-- `layoutDist` is zero whenever two layouts share a qubit. -/
theorem layoutDist_eq_zero_of_not_disjoint {H : SimpleGraph V} {l₁ l₂ : Set V}
    (h : ¬ Disjoint l₁ l₂) :
    layoutDist H l₁ l₂ = 0 := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨q, hq₁, hq₂⟩ := h
  have hle : layoutDist H l₁ l₂ ≤ 0 := by
    simpa [SimpleGraph.edist_self] using layoutDist_le (H := H) hq₁ hq₂
  exact le_antisymm hle bot_le

/-- `IsBNonOverlapping` is the exact negation of `HasBOverlap`. -/
theorem isBNonOverlapping_iff_not_hasBOverlap {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    IsBNonOverlapping H b l₁ l₂ ↔ ¬ HasBOverlap H b l₁ l₂ := by
  simp only [IsBNonOverlapping, HasBOverlap, not_exists, not_and, not_lt]

/-- `IsBNonOverlapping` is equivalent to `b ≤ layoutDist H l₁ l₂`. -/
theorem isBNonOverlapping_iff_le_layoutDist {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    IsBNonOverlapping H b l₁ l₂ ↔ (b : ℕ∞) ≤ layoutDist H l₁ l₂ :=
  le_layoutDist_iff.symm

/-- `HasBOverlap` is equivalent to `layoutDist H l₁ l₂ < b`. -/
theorem hasBOverlap_iff_layoutDist_lt {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasBOverlap H b l₁ l₂ ↔ layoutDist H l₁ l₂ < b := by
  rw [← not_iff_not, not_lt, ← isBNonOverlapping_iff_le_layoutDist,
    isBNonOverlapping_iff_not_hasBOverlap]

/-- `HasLeBOverlap H b l₁ l₂` is equivalent to `HasBOverlap H (b + 1) l₁ l₂`. -/
theorem hasLeBOverlap_iff_hasBOverlap_succ {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasLeBOverlap H b l₁ l₂ ↔ HasBOverlap H (b + 1) l₁ l₂ := by
  simp only [HasLeBOverlap, HasBOverlap, Nat.cast_add, Nat.cast_one,
    ENat.lt_add_one_iff (ENat.natCast_ne_top b)]

/-- `HasLeBOverlap` is equivalent to `layoutDist H l₁ l₂ ≤ b`. -/
theorem hasLeBOverlap_iff_layoutDist_le {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V} :
    HasLeBOverlap H b l₁ l₂ ↔ layoutDist H l₁ l₂ ≤ b := by
  rw [hasLeBOverlap_iff_hasBOverlap_succ, hasBOverlap_iff_layoutDist_lt,
    Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top b)]

/-- Symmetry of `HasBOverlap`. -/
theorem HasBOverlap.symm {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (h : HasBOverlap H b l₁ l₂) : HasBOverlap H b l₂ l₁ := by
  obtain ⟨q₁, h₁, q₂, h₂, hd⟩ := h
  exact ⟨q₂, h₂, q₁, h₁, by rwa [SimpleGraph.edist_comm]⟩

/-- Symmetry of `IsBNonOverlapping`. -/
theorem IsBNonOverlapping.symm {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (h : IsBNonOverlapping H b l₁ l₂) : IsBNonOverlapping H b l₂ l₁ :=
  fun q₂ h₂ q₁ h₁ ↦ by rw [SimpleGraph.edist_comm]; exact h q₁ h₁ q₂ h₂

/-- Symmetry of `HasLeBOverlap`. -/
theorem HasLeBOverlap.symm {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (h : HasLeBOverlap H b l₁ l₂) : HasLeBOverlap H b l₂ l₁ := by
  obtain ⟨q₁, h₁, q₂, h₂, hd⟩ := h
  exact ⟨q₂, h₂, q₁, h₁, by rwa [SimpleGraph.edist_comm]⟩

/-- For `b ≥ 1`, `b`-non-overlapping layouts are necessarily disjoint. -/
theorem IsBNonOverlapping.disjoint {H : SimpleGraph V} {b : ℕ} {l₁ l₂ : Set V}
    (hb : 1 ≤ b) (h : IsBNonOverlapping H b l₁ l₂) : Disjoint l₁ l₂ := by
  rw [Set.disjoint_left]
  intro q h₁ h₂
  have hle := h q h₁ q h₂
  rw [SimpleGraph.edist_self] at hle
  have hpos : (0 : ℕ∞) < (b : ℕ∞) := by exact_mod_cast (by omega : 0 < b)
  exact not_lt_of_ge hle hpos

end OverlapAndBoundary

section EpsilonFiltering

variable {L : Type*}

/-- The `ε`-filtered layout subset `L_ε ⊆ L` retaining layouts whose mapomatic score is within
`ε` of the minimum score `s₁` in `L` (`main.tex:218`). For empty `L`, returns `∅`. -/
noncomputable def epsilonLayouts (Lset : Finset L) (Q : L → ℝ) (ε : ℝ) : Finset L :=
  by
    classical
    exact if h : Lset.Nonempty then
      let s₁ := (Lset.image Q).min' (h.image Q)
      Lset.filter fun l' ↦ Q l' - s₁ ≤ ε
    else ∅

/-- Every layout in `epsilonLayouts Lset Q ε` belongs to `Lset`. -/
theorem epsilonLayouts_subset (Lset : Finset L) (Q : L → ℝ) (ε : ℝ) :
    epsilonLayouts Lset Q ε ⊆ Lset := by
  classical
  unfold epsilonLayouts
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- Membership characterization for `epsilonLayouts` on a nonempty layout set. -/
theorem mem_epsilonLayouts_iff {Lset : Finset L} (h : Lset.Nonempty) (Q : L → ℝ) (ε : ℝ)
    {l' : L} :
    l' ∈ epsilonLayouts Lset Q ε ↔
      l' ∈ Lset ∧ Q l' - (Lset.image Q).min' (h.image Q) ≤ ε := by
  classical
  simp [epsilonLayouts, h]

/-- When `0 ≤ ε`, an optimal-score layout always belongs to `epsilonLayouts`. -/
theorem optimal_mem_epsilonLayouts {Lset : Finset L} (h : Lset.Nonempty) (Q : L → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ l ∈ epsilonLayouts Lset Q ε, ∀ l' ∈ Lset, Q l ≤ Q l' := by
  classical
  have hmem : (Lset.image Q).min' (h.image Q) ∈ Lset.image Q := Finset.min'_mem _ _
  rw [Finset.mem_image] at hmem
  obtain ⟨l, hl, hQl⟩ := hmem
  refine ⟨l, ?_, ?_⟩
  · rw [mem_epsilonLayouts_iff h]
    exact ⟨hl, by linarith⟩
  · intro l' hl'
    rw [hQl]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem Q hl')

end EpsilonFiltering

section SchedulingAndCompatibility

/-- A noise-aware intra-device scheduling instance on hardware coupling map `H` (`main.tex:119,
225, 244, 285, 323`). Here `V` indexes physical qubits, `C` indexes quantum circuits, and `L`
indexes candidate layouts. -/
@[ext]
structure SchedulingInstance (V C L : Type*) where
  /-- Hardware coupling map `H` on physical qubits `V`. -/
  hardware : SimpleGraph V
  /-- Desired buffer distance `b` between layouts of simultaneously scheduled circuits. -/
  buffer : ℕ
  /-- Physical qubit subset assigned to each layout `j ∈ L`. -/
  qubits : L → Finset V
  /-- Feasible candidate layouts `L_i` for each circuit `i ∈ C`. -/
  feasible : C → Finset L
  /-- Mapomatic noise score `q_{ij} ∈ [0, 1]` for placing circuit `i` on layout `j`. -/
  score : C → L → ℝ
  /-- Normalized circuit area `A_i ∈ (0, 1]` for circuit `i`. -/
  normArea : C → ℝ
  /-- Lower bound `0 ≤ q_{ij}` on mapomatic scores (`main.tex:119`). -/
  score_nonneg : ∀ i j, 0 ≤ score i j
  /-- Upper bound `q_{ij} ≤ 1` on mapomatic scores (`main.tex:119`). -/
  score_le_one : ∀ i j, score i j ≤ 1
  /-- Positivity `0 < A_i` of normalized circuit areas (`main.tex:285`). -/
  normArea_pos : ∀ i, 0 < normArea i
  /-- Upper bound `A_i ≤ 1` on normalized circuit areas (`main.tex:285`). -/
  normArea_le_one : ∀ i, normArea i ≤ 1

/-- A vertex `(i, j)` of the compatibility graph (`main.tex:328`), pairing a circuit `i` with
one of its feasible layouts `j ∈ L_i`. -/
@[ext]
structure CompatVertex {V C L : Type*} (inst : SchedulingInstance V C L) where
  /-- The circuit index `i ∈ C`. -/
  circuit : C
  /-- The layout index `j ∈ L_i`. -/
  layout : L
  /-- Proof that `layout` is feasible for `circuit`. -/
  mem_feasible : layout ∈ inst.feasible circuit

instance instDecidableEqCompatVertex {V C L : Type*} [DecidableEq C] [DecidableEq L]
    {inst : SchedulingInstance V C L} : DecidableEq (CompatVertex inst) := fun u v ↦
  decidable_of_iff (u.circuit = v.circuit ∧ u.layout = v.layout)
    ⟨fun ⟨h₁, h₂⟩ ↦ CompatVertex.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Lexicographic `LinearOrder` on `CompatVertex inst` induced by `(circuit, layout)`. -/
instance instLinearOrderCompatVertex {V C L : Type*} [LinearOrder C] [LinearOrder L]
    {inst : SchedulingInstance V C L} : LinearOrder (CompatVertex inst) :=
  { LinearOrder.lift' (fun v : CompatVertex inst ↦ toLex (v.circuit, v.layout))
      (fun a b h ↦ by
        have h' := Prod.mk.inj (ofLex_inj.2 h)
        exact CompatVertex.ext h'.1 h'.2) with
    toDecidableEq := inferInstance }

/-- The **compatibility graph** `G` constructed in Algorithm 3 (`main.tex:313, 318-349`):
vertices are feasible `(circuit, layout)` pairs, and two vertices `(i, j)` and `(k, l)` are
adjacent iff `i ≠ k` and their layouts are `b`-non-overlapping on `inst.hardware`. -/
def compatibilityGraph {V C L : Type*} (inst : SchedulingInstance V C L) :
    SimpleGraph (CompatVertex inst) where
  Adj u v :=
    u.circuit ≠ v.circuit ∧
      IsBNonOverlapping inst.hardware inst.buffer
        (inst.qubits u.layout : Set V) (inst.qubits v.layout : Set V)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `compatibilityGraph`. -/
theorem compatibilityGraph_adj_iff {V C L : Type*} {inst : SchedulingInstance V C L}
    {u v : CompatVertex inst} :
    (compatibilityGraph inst).Adj u v ↔
      u.circuit ≠ v.circuit ∧
        IsBNonOverlapping inst.hardware inst.buffer
          (inst.qubits u.layout : Set V) (inst.qubits v.layout : Set V) :=
  Iff.rfl

/-- Initial (raw) edge weight `w₀((i,j), (k,l)) = q_{ij} A_i + q_{kl} A_k` assigned in
Algorithm 3 (`main.tex:339`). -/
def rawEdgeWeight {V C L : Type*} (inst : SchedulingInstance V C L)
    (u v : CompatVertex inst) : ℝ :=
  inst.score u.circuit u.layout * inst.normArea u.circuit +
    inst.score v.circuit v.layout * inst.normArea v.circuit

/-- Symmetry of `rawEdgeWeight`. -/
theorem rawEdgeWeight_comm {V C L : Type*} (inst : SchedulingInstance V C L)
    (u v : CompatVertex inst) :
    rawEdgeWeight inst u v = rawEdgeWeight inst v u := by
  unfold rawEdgeWeight
  exact add_comm (inst.score u.circuit u.layout * inst.normArea u.circuit) _

/-- Nonnegativity of `rawEdgeWeight`. -/
theorem rawEdgeWeight_nonneg {V C L : Type*} (inst : SchedulingInstance V C L)
    (u v : CompatVertex inst) :
    0 ≤ rawEdgeWeight inst u v := by
  unfold rawEdgeWeight
  have h1 : 0 ≤ inst.score u.circuit u.layout * inst.normArea u.circuit :=
    mul_nonneg (inst.score_nonneg _ _) (le_of_lt (inst.normArea_pos _))
  have h2 : 0 ≤ inst.score v.circuit v.layout * inst.normArea v.circuit :=
    mul_nonneg (inst.score_nonneg _ _) (le_of_lt (inst.normArea_pos _))
  linarith

/-- Upper bound `rawEdgeWeight ≤ 2` from `q_{ij} ≤ 1` and `A_i ≤ 1`. -/
theorem rawEdgeWeight_le_two {V C L : Type*} (inst : SchedulingInstance V C L)
    (u v : CompatVertex inst) :
    rawEdgeWeight inst u v ≤ 2 := by
  unfold rawEdgeWeight
  have h1 : inst.score u.circuit u.layout * inst.normArea u.circuit ≤ 1 := by
    have := mul_le_mul (inst.score_le_one u.circuit u.layout) (inst.normArea_le_one u.circuit)
      (le_of_lt (inst.normArea_pos u.circuit)) zero_le_one
    linarith
  have h2 : inst.score v.circuit v.layout * inst.normArea v.circuit ≤ 1 := by
    have := mul_le_mul (inst.score_le_one v.circuit v.layout) (inst.normArea_le_one v.circuit)
      (le_of_lt (inst.normArea_pos v.circuit)) zero_le_one
    linarith
  linarith

/-- `rawEdgeWeight` lifted to undirected edges `Sym2 (CompatVertex inst)`. -/
def rawSym2Weight {V C L : Type*} (inst : SchedulingInstance V C L) :
    Sym2 (CompatVertex inst) → ℝ :=
  Sym2.lift ⟨rawEdgeWeight inst, rawEdgeWeight_comm inst⟩

@[simp]
theorem rawSym2Weight_mk {V C L : Type*} (inst : SchedulingInstance V C L)
    (u v : CompatVertex inst) :
    rawSym2Weight inst s(u, v) = rawEdgeWeight inst u v := by
  exact Sym2.lift_mk ⟨rawEdgeWeight inst, rawEdgeWeight_comm inst⟩ u v

/-- Maximum raw edge weight across all edges in a finite edge set `E` (`main.tex:343`), or `0`
when `E` is empty. -/
noncomputable def maxRawEdgeWeight {V C L : Type*} (inst : SchedulingInstance V C L)
    (E : Finset (Sym2 (CompatVertex inst))) : ℝ :=
  by
    classical
    exact if h : E.Nonempty then (E.image (rawSym2Weight inst)).max' (h.image _) else 0

/-- `maxRawEdgeWeight` on the empty edge set is `0`. -/
@[simp]
theorem maxRawEdgeWeight_empty {V C L : Type*} (inst : SchedulingInstance V C L) :
    maxRawEdgeWeight inst ∅ = 0 := by
  classical
  unfold maxRawEdgeWeight
  have hne : ¬ (∅ : Finset (Sym2 (CompatVertex inst))).Nonempty := Finset.not_nonempty_empty
  simp [hne]

/-- Every edge `e ∈ E` has raw weight at most `maxRawEdgeWeight inst E`. -/
theorem le_maxRawEdgeWeight {V C L : Type*} (inst : SchedulingInstance V C L)
    {E : Finset (Sym2 (CompatVertex inst))} {e : Sym2 (CompatVertex inst)} (he : e ∈ E) :
    rawSym2Weight inst e ≤ maxRawEdgeWeight inst E := by
  classical
  unfold maxRawEdgeWeight
  have hne : E.Nonempty := ⟨e, he⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)

/-- Upper bound for `maxRawEdgeWeight inst E` on a nonempty edge set `E`. -/
theorem maxRawEdgeWeight_le {V C L : Type*} (inst : SchedulingInstance V C L)
    {E : Finset (Sym2 (CompatVertex inst))} (hne : E.Nonempty) {m : ℝ}
    (hm : ∀ e ∈ E, rawSym2Weight inst e ≤ m) :
    maxRawEdgeWeight inst E ≤ m := by
  classical
  unfold maxRawEdgeWeight
  simp only [hne, ↓reduceDIte]
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  rw [Finset.mem_image] at hy
  obtain ⟨e, he, rfl⟩ := hy
  exact hm e he

/-- Witness achieving `maxRawEdgeWeight inst E` on a nonempty edge set `E`. -/
theorem exists_eq_maxRawEdgeWeight {V C L : Type*} (inst : SchedulingInstance V C L)
    {E : Finset (Sym2 (CompatVertex inst))} (hne : E.Nonempty) :
    ∃ e ∈ E, maxRawEdgeWeight inst E = rawSym2Weight inst e := by
  classical
  unfold maxRawEdgeWeight
  simp only [hne, ↓reduceDIte]
  have hmem := Finset.max'_mem (E.image (rawSym2Weight inst)) (hne.image _)
  rw [Finset.mem_image] at hmem
  obtain ⟨e, he, heq⟩ := hmem
  exact ⟨e, he, heq.symm⟩

/-- Final inverted edge weight `w(e) = max_weight - w₀(e)` produced by Algorithm 3
(`main.tex:345`). -/
noncomputable def compatEdgeWeight {V C L : Type*} (inst : SchedulingInstance V C L)
    (E : Finset (Sym2 (CompatVertex inst))) (e : Sym2 (CompatVertex inst)) : ℝ :=
  maxRawEdgeWeight inst E - rawSym2Weight inst e

/-- Unfolding lemma for `compatEdgeWeight`. -/
theorem compatEdgeWeight_eq {V C L : Type*} (inst : SchedulingInstance V C L)
    (E : Finset (Sym2 (CompatVertex inst))) (e : Sym2 (CompatVertex inst)) :
    compatEdgeWeight inst E e = maxRawEdgeWeight inst E - rawSym2Weight inst e := by
  unfold compatEdgeWeight
  exact (rfl : maxRawEdgeWeight inst E - rawSym2Weight inst e = _)

/-- Every edge in `E` has nonnegative inverted weight (`main.tex:345`). -/
theorem compatEdgeWeight_nonneg {V C L : Type*} (inst : SchedulingInstance V C L)
    {E : Finset (Sym2 (CompatVertex inst))} {e : Sym2 (CompatVertex inst)} (he : e ∈ E) :
    0 ≤ compatEdgeWeight inst E e := by
  classical
  unfold compatEdgeWeight maxRawEdgeWeight
  have hne : E.Nonempty := ⟨e, he⟩
  simp only [hne, ↓reduceDIte, sub_nonneg]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)

/-- Weight inversion reverses edge-weight order (`main.tex:359`): less noisy edges (smaller raw
weight) receive larger inverted weights. -/
theorem compatEdgeWeight_le_iff {V C L : Type*} (inst : SchedulingInstance V C L)
    (E : Finset (Sym2 (CompatVertex inst))) (e₁ e₂ : Sym2 (CompatVertex inst)) :
    compatEdgeWeight inst E e₁ ≤ compatEdgeWeight inst E e₂ ↔
      rawSym2Weight inst e₂ ≤ rawSym2Weight inst e₁ := by
  rw [compatEdgeWeight_eq inst E e₁, compatEdgeWeight_eq inst E e₂]
  constructor <;> intro h <;> linarith

/-- On a 1-edge compatibility graph `{e}`, Algorithm 3's weight inversion sets `w(e) = 0`. -/
theorem compatEdgeWeight_singleton {V C L : Type*} (inst : SchedulingInstance V C L)
    (e : Sym2 (CompatVertex inst)) :
    compatEdgeWeight inst {e} e = 0 := by
  classical
  unfold compatEdgeWeight maxRawEdgeWeight
  have hne : ({e} : Finset (Sym2 (CompatVertex inst))).Nonempty := Finset.singleton_nonempty e
  simp [hne]

/-- A valid simultaneous batch placement is a set of feasible `(circuit, layout)` pairs with
pairwise distinct circuits and pairwise `b`-non-overlapping layouts (`main.tex:124, 221, 359`). -/
def IsValidParallelSchedule {V C L : Type*} (inst : SchedulingInstance V C L)
    (S : Set (CompatVertex inst)) : Prop :=
  S.Pairwise fun u v ↦
    u.circuit ≠ v.circuit ∧
      IsBNonOverlapping inst.hardware inst.buffer
        (inst.qubits u.layout : Set V) (inst.qubits v.layout : Set V)

/-- A set of vertices is a valid simultaneous batch placement if and only if it is a clique in
`compatibilityGraph inst` (`main.tex:359, 373`). -/
theorem isValidParallelSchedule_iff_isClique {V C L : Type*} (inst : SchedulingInstance V C L)
    (S : Set (CompatVertex inst)) :
    IsValidParallelSchedule inst S ↔ (compatibilityGraph inst).IsClique S :=
  (Iff.rfl : IsValidParallelSchedule inst S ↔ (compatibilityGraph inst).IsClique S)

end SchedulingAndCompatibility

section ILPDefinitions

variable {V C L : Type*}

/-- The double sum `∑_{k ≠ i} ∑_{l ∈ L_k, j ∩_b l ≠ ∅} x_{kl}` appearing in `eq:constraint2`
(`main.tex:270`). -/
noncomputable def ilpOverlapSum [Fintype C] (inst : SchedulingInstance V C L)
    (x : C → L → ℕ) (i : C) (j : L) : ℕ := by
  classical
  exact ∑ k ∈ Finset.univ.filter (· ≠ i),
    ∑ l ∈ (inst.feasible k).filter (fun l ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V)),
    x k l

/-- Literal ILP constraints from Section 3.2 (`eq:constraint3`, `eq:constraint1`, and literal
`eq:constraint2`, `main.tex:253-273`). Here `x i j ∈ {0, 1}` is `0` whenever `j ∉ feasible i`. -/
structure SatisfiesILPLiteral [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) : Prop where
  /-- Indicator variables take values in `{0, 1}` (`eq:constraint3`, `main.tex:255`). -/
  binary : ∀ i j, x i j = 0 ∨ x i j = 1
  /-- Unfeasible `(i, j)` pairs are never selected. -/
  feasible_only : ∀ i j, j ∉ inst.feasible i → x i j = 0
  /-- Each circuit is assigned to at most one layout (`eq:constraint1`, `main.tex:261`). -/
  at_most_one : ∀ i, ∑ j : L, x i j ≤ 1
  /-- Literal overlap constraint (`eq:constraint2`, `main.tex:270`). -/
  overlap_literal : ∀ i j, j ∈ inst.feasible i → x i j + ilpOverlapSum inst x i j ≤ 1

/-- Repaired pairwise ILP constraints replacing the over-restrictive sum in `eq:constraint2` with
exact pairwise non-overlap constraints (`x_{ij} + x_{kl} ≤ 1` whenever `i ≠ k` and `j, l`
`b`-overlap). -/
structure SatisfiesILPPairwise [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) : Prop where
  /-- Indicator variables take values in `{0, 1}` (`eq:constraint3`, `main.tex:255`). -/
  binary : ∀ i j, x i j = 0 ∨ x i j = 1
  /-- Unfeasible `(i, j)` pairs are never selected. -/
  feasible_only : ∀ i j, j ∉ inst.feasible i → x i j = 0
  /-- Each circuit is assigned to at most one layout (`eq:constraint1`, `main.tex:261`). -/
  at_most_one : ∀ i, ∑ j : L, x i j ≤ 1
  /-- Pairwise non-overlap constraint for distinct circuits on `b`-overlapping layouts. -/
  no_overlap : ∀ i j k l, i ≠ k →
    HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V) →
    x i j + x k l ≤ 1

/-- Equivalent big-M linearized form of `eq:constraint2`: when `x_{ij} = 1`, no other circuit
may use a `b`-overlapping layout; when `x_{ij} = 0`, the constraint becomes slack. -/
structure SatisfiesILPBigM [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) : Prop where
  /-- Indicator variables take values in `{0, 1}` (`eq:constraint3`, `main.tex:255`). -/
  binary : ∀ i j, x i j = 0 ∨ x i j = 1
  /-- Unfeasible `(i, j)` pairs are never selected. -/
  feasible_only : ∀ i j, j ∉ inst.feasible i → x i j = 0
  /-- Each circuit is assigned to at most one layout (`eq:constraint1`, `main.tex:261`). -/
  at_most_one : ∀ i, ∑ j : L, x i j ≤ 1
  /-- Big-M overlap constraint with `M = |C|`. -/
  overlap_bigM : ∀ i j, j ∈ inst.feasible i →
    Fintype.card C * x i j + ilpOverlapSum inst x i j ≤ Fintype.card C

/-- Semantic characterization: `ilpOverlapSum inst x i j` vanishes iff every `k ≠ i` and every
feasible `l ∈ inst.feasible k` that `b`-overlaps `j` has `x k l = 0`. -/
theorem ilpOverlapSum_eq_zero_iff [Fintype C] {inst : SchedulingInstance V C L}
    {x : C → L → ℕ} {i : C} {j : L} :
    ilpOverlapSum inst x i j = 0 ↔
      ∀ k, k ≠ i → ∀ l ∈ inst.feasible k,
        HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V) →
        x k l = 0 := by
  classical
  simp [ilpOverlapSum, Finset.sum_eq_zero_iff]

/-- Every individual term `x k l` with `k ≠ i`, `l ∈ inst.feasible k`, and `b`-overlapping
`j` and `l` is at most `ilpOverlapSum inst x i j`. -/
theorem le_ilpOverlapSum [Fintype C] {inst : SchedulingInstance V C L} {x : C → L → ℕ}
    {i k : C} {j l : L} (hk : k ≠ i) (hl : l ∈ inst.feasible k)
    (hov : HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V)) :
    x k l ≤ ilpOverlapSum inst x i j := by
  classical
  unfold ilpOverlapSum
  have hk' : k ∈ Finset.univ.filter (· ≠ i) := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
  have hl' : l ∈ (inst.feasible k).filter (fun l' ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)) :=
    Finset.mem_filter.2 ⟨hl, hov⟩
  have h1 : x k l ≤ ∑ l' ∈ (inst.feasible k).filter (fun l' ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)),
      x k l' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl'
  have h2 : (∑ l' ∈ (inst.feasible k).filter (fun l' ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)),
      x k l') ≤ ∑ k' ∈ Finset.univ.filter (· ≠ i),
        ∑ l' ∈ (inst.feasible k').filter (fun l' ↦
          HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)),
        x k' l' :=
    Finset.single_le_sum (f := fun k' ↦ ∑ l' ∈ (inst.feasible k').filter (fun l' ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)),
      x k' l') (fun _ _ ↦ Nat.zero_le _) hk'
  exact h1.trans h2

/-- Two distinct circuits `k₁ ≠ k₂` (both `≠ i`) placed on feasible layouts `b`-overlapping `j`
contribute at least `x k₁ l₁ + x k₂ l₂` to `ilpOverlapSum inst x i j`. -/
theorem add_le_ilpOverlapSum [Fintype C] {inst : SchedulingInstance V C L} {x : C → L → ℕ}
    {i k₁ k₂ : C} {j l₁ l₂ : L} (hk₁ : k₁ ≠ i) (hk₂ : k₂ ≠ i) (hk12 : k₁ ≠ k₂)
    (hl₁ : l₁ ∈ inst.feasible k₁) (hl₂ : l₂ ∈ inst.feasible k₂)
    (hov₁ : HasBOverlap inst.hardware inst.buffer
      (inst.qubits j : Set V) (inst.qubits l₁ : Set V))
    (hov₂ : HasBOverlap inst.hardware inst.buffer
      (inst.qubits j : Set V) (inst.qubits l₂ : Set V)) :
    x k₁ l₁ + x k₂ l₂ ≤ ilpOverlapSum inst x i j := by
  classical
  unfold ilpOverlapSum
  let F : C → ℕ := fun k ↦
    ∑ l ∈ (inst.feasible k).filter (fun l' ↦
      HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l' : Set V)),
      x k l
  have h1 : x k₁ l₁ ≤ F k₁ :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.2 ⟨hl₁, hov₁⟩)
  have h2 : x k₂ l₂ ≤ F k₂ :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.2 ⟨hl₂, hov₂⟩)
  have hsub : ({k₁, k₂} : Finset C) ⊆ Finset.univ.filter (· ≠ i) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₁⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₂⟩
  have hpair : F k₁ + F k₂ ≤ ∑ k ∈ Finset.univ.filter (· ≠ i), F k := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := F) hsub (fun _ _ _ ↦ Nat.zero_le _)
    simpa [Finset.sum_pair hk12] using hs
  exact (Nat.add_le_add h1 h2).trans hpair

/-- Under `at_most_one`, `ilpOverlapSum inst x i j` is bounded above by `|C| - 1 ≤ |C|`. -/
theorem ilpOverlapSum_le_card [Fintype C] [Fintype L] {inst : SchedulingInstance V C L}
    {x : C → L → ℕ} (h1 : ∀ k, ∑ l : L, x k l ≤ 1) (i : C) (j : L) :
    ilpOverlapSum inst x i j ≤ Fintype.card C := by
  classical
  unfold ilpOverlapSum
  calc
    ∑ k ∈ Finset.univ.filter (· ≠ i),
        ∑ l ∈ (inst.feasible k).filter (fun l ↦
          HasBOverlap inst.hardware inst.buffer (inst.qubits j : Set V) (inst.qubits l : Set V)),
        x k l
      ≤ ∑ k ∈ Finset.univ.filter (· ≠ i), ∑ l : L, x k l := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ ∑ _k ∈ Finset.univ.filter (· ≠ i), 1 := Finset.sum_le_sum fun k _ ↦ h1 k
    _ = (Finset.univ.filter (· ≠ i)).card := by simp
    _ ≤ (Finset.univ : Finset C).card := Finset.card_filter_le _ _
    _ = Fintype.card C := Finset.card_univ

/-- The ILP objective function (`eq:obj`, `main.tex:281`):
`∑_{i ∈ C} ∑_{j ∈ L} q_{ij} A_i x_{ij} - ∑_{i ∈ C} ∑_{j ∈ L} x_{ij}`. -/
def ilpObjective [Fintype C] [Fintype L] (inst : SchedulingInstance V C L)
    (x : C → L → ℕ) : ℝ :=
  (∑ i : C, ∑ j : L, inst.score i j * inst.normArea i * (x i j : ℝ)) -
    ∑ i : C, ∑ j : L, (x i j : ℝ)

/-- Factored form of `ilpObjective` as `∑ i, ∑ j, (q_{ij} A_i - 1) * x_{ij}`. -/
theorem ilpObjective_eq_sum_sub_one [Fintype C] [Fintype L]
    (inst : SchedulingInstance V C L) (x : C → L → ℕ) :
    ilpObjective inst x =
      ∑ i : C, ∑ j : L, (inst.score i j * inst.normArea i - 1) * (x i j : ℝ) := by
  change (∑ i : C, ∑ j : L, inst.score i j * inst.normArea i * (x i j : ℝ)) -
      ∑ i : C, ∑ j : L, (x i j : ℝ) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ILPDefinitions

end Papers.arxiv_2407_08930
