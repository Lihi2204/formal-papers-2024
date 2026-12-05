module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac D. Smith, Hendrik Poulsen Nautrup,
   Hans J. Briegel, "Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing",
   arXiv:2401.10079, https://arxiv.org/abs/2401.10079, DOI:
   https://doi.org/10.1103/PhysRevLett.132.220602. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Generalized Flow (gflow) and YZ-Plane MBQC Graph Characterization

This module formalizes Appendix A of Isaac D. Smith, Hendrik Poulsen Nautrup, and Hans J. Briegel,
*Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing* (`arXiv:2401.10079`),
covering generalized flow (gflow) in measurement-based quantum computation (`def:gflow`), the
auxiliary lemmas (`lem:I_equal_O`, `lem:po_restricted`, `lem:no_g_neighbours`), and the bipartite
characterization of YZ-plane gflow (`thm:rewrite`).

## Main definitions

* `Papers.«arxiv-2401.10079».MeasurementPlane`: the three equatorial Bloch-sphere measurement
  planes `XY`, `XZ`, and `YZ`.
* `Papers.«arxiv-2401.10079».oddNeighborhood`: the odd neighborhood `Odd(K)` of a finite vertex
  subset `K` in a simple graph `G` (`main.tex:285`).
* `Papers.«arxiv-2401.10079».withoutInputEdges`: the graph obtained from `G` by deleting edges
  with both endpoints in the input set `I`, matching the effective graph-state edge set `E`
  (`main.tex:182`).
* `Papers.«arxiv-2401.10079».GFlow` and `Papers.«arxiv-2401.10079».HasGFlow`: generalized flow
  `(g, <)` for `(G, I, O, ω)` (`def:gflow`, `main.tex:277-286`).

## Main results

* `Papers.«arxiv-2401.10079».lemma_input_eq_output_of_hasGFlow_yz` (`lem:I_equal_O`,
  `main.tex:295-299`): if `(G, I, O, ω ≡ YZ)` with `|I| = |O|` has gflow, then `I = O`.
* `Papers.«arxiv-2401.10079».lemma_maximal_gflow_eq_singleton_and_yz` (`lem:po_restricted`,
  `main.tex:301-305`): for `I = O`, every maximal element `v` of `<` restricted to `V \ I`
  satisfies `g(v) = {v}` and `ω(v) = YZ`.
* `Papers.«arxiv-2401.10079».lemma_no_gflow_neighbors` (`lem:no_g_neighbours`,
  `main.tex:310-325`): for `I = O` and `ω ≡ YZ`, no element of `g(u)` is adjacent to any element
  of `g(v)`.
* `Papers.«arxiv-2401.10079».theorem_rewrite_withoutInputEdges`,
  `Papers.«arxiv-2401.10079».theorem_rewrite_fixed_output`, and
  `Papers.«arxiv-2401.10079».theorem_rewrite_exists_output` (`thm:rewrite`, `main.tex:290-291`):
  sharp characterizations of YZ-plane gflow in terms of bipartiteness with partition `I`.
* `Papers.«arxiv-2401.10079».counterexample_rewrite_distinct_IO` and
  `Papers.«arxiv-2401.10079».counterexample_rewrite_input_edge`: explicit counterexamples to the
  unqualified literal reading of `thm:rewrite` when `I ≠ O` or when `G` retains edges inside `I`.
-/

public section

namespace Papers.arxiv_2401_10079

/-- The three measurement planes of the Bloch sphere used in MBQC (`def:gflow`, `main.tex:277`). -/
inductive MeasurementPlane : Type
  /-- The equatorial XY-plane of the Bloch sphere. -/
  | XY
  /-- The XZ-plane of the Bloch sphere. -/
  | XZ
  /-- The YZ-plane of the Bloch sphere. -/
  | YZ
  deriving DecidableEq

/-- The odd neighborhood `Odd(K) = {v ∈ V | |N_v^G ∩ K| ≡ 1 (mod 2)}` of a finite vertex subset
`K` in a simple graph `G` (`def:gflow`, `main.tex:285`). -/
noncomputable def oddNeighborhood {V : Type*} (G : SimpleGraph V) (K : Finset V) : Set V :=
  by classical exact {v : V | Odd (K.filter (G.Adj v)).card}

/-- Characterization of membership in `oddNeighborhood G K` in terms of filtered cardinality. -/
theorem mem_oddNeighborhood_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (v : V) :
    v ∈ oddNeighborhood G K ↔ Odd (K.filter (G.Adj v)).card := by
  classical
  simp only [oddNeighborhood, Set.mem_ofPred_eq]
  convert Iff.rfl

/-- Characterization of `oddNeighborhood G K` via `G.neighborFinset v ∩ K`. -/
theorem mem_oddNeighborhood_iff_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (v : V) :
    v ∈ oddNeighborhood G K ↔ Odd (G.neighborFinset v ∩ K).card := by
  rw [mem_oddNeighborhood_iff]
  suffices h : K.filter (G.Adj v) = G.neighborFinset v ∩ K by rw [h]
  ext w
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- The odd neighborhood of the empty set is empty. -/
@[simp]
theorem oddNeighborhood_empty {V : Type*} (G : SimpleGraph V) :
    oddNeighborhood G ∅ = ∅ := by
  classical
  ext v
  simp [mem_oddNeighborhood_iff]

/-- The odd neighborhood of a singleton `{u}` is the neighbor set of `u` in `G`. -/
@[simp]
theorem oddNeighborhood_singleton {V : Type*} (G : SimpleGraph V) (u : V) :
    oddNeighborhood G {u} = G.neighborSet u := by
  classical
  ext v
  rw [mem_oddNeighborhood_iff, SimpleGraph.mem_neighborSet, Finset.filter_singleton]
  by_cases h : G.Adj v u
  · simp [h, h.symm]
  · have h' : ¬ G.Adj u v := fun hadj ↦ h hadj.symm
    simp [h, h']

/-- A vertex does not belong to the odd neighborhood of its own singleton `{v}`. -/
theorem notMem_oddNeighborhood_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    v ∉ oddNeighborhood G {v} := by
  rw [oddNeighborhood_singleton, SimpleGraph.mem_neighborSet]
  exact G.loopless.irrefl v

/-- The graph obtained from `G` by discarding edges whose endpoints both lie in `I`, matching the
effective graph-state edge set `E` in `main.tex:182`. -/
def withoutInputEdges {V : Type*} (G : SimpleGraph V) (I : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u ∈ I ∧ v ∈ I)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `withoutInputEdges`. -/
theorem withoutInputEdges_adj {V : Type*} (G : SimpleGraph V) (I : Set V) {u v : V} :
    (withoutInputEdges G I).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ I ∧ v ∈ I) :=
  Iff.rfl

/-- Decidable adjacency instance for `withoutInputEdges`. -/
instance instDecidableRelWithoutInputEdges {V : Type*} (G : SimpleGraph V) (I : Set V)
    [DecidableRel G.Adj] [DecidablePred (· ∈ I)] :
    DecidableRel (withoutInputEdges G I).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ ¬ (u ∈ I ∧ v ∈ I)) (withoutInputEdges_adj G I).symm

/-- `I` is always an independent set in `withoutInputEdges G I`. -/
theorem isIndepSet_withoutInputEdges {V : Type*} (G : SimpleGraph V) (I : Set V) :
    (withoutInputEdges G I).IsIndepSet I := by
  intro u hu v hv _ hadj
  exact hadj.2 ⟨hu, hv⟩

/-- When `I` is already an independent set in `G`, `withoutInputEdges G I = G`. -/
theorem withoutInputEdges_eq_self {V : Type*} {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) : withoutInputEdges G I = G := by
  ext u v
  rw [withoutInputEdges_adj, and_iff_left_iff_imp]
  intro hadj ⟨hu, hv⟩
  exact hI hu hv (G.ne_of_adj hadj) hadj

/-- `withoutInputEdges G I` is bipartite with partition `(I, Iᶜ)` iff `Iᶜ` is independent in `G`. -/
theorem isBipartiteWith_withoutInputEdges_iff {V : Type*} (G : SimpleGraph V) (I : Set V) :
    (withoutInputEdges G I).IsBipartiteWith I Iᶜ ↔ G.IsIndepSet Iᶜ := by
  constructor
  · intro hB u hu v hv _ hadj
    have hadj' : (withoutInputEdges G I).Adj u v := ⟨hadj, fun ⟨huI, _⟩ ↦ hu huI⟩
    rcases hB.mem_of_adj hadj' with ⟨huI, _⟩ | ⟨_, hvI⟩
    · exact hu huI
    · exact hv hvI
  · intro hC
    refine ⟨disjoint_compl_right, fun u v hadj ↦ ?_⟩
    by_cases hu : u ∈ I
    · by_cases hv : v ∈ I
      · exact (hadj.2 ⟨hu, hv⟩).elim
      · exact Or.inl ⟨hu, hv⟩
    · by_cases hv : v ∈ I
      · exact Or.inr ⟨hu, hv⟩
      · exact (hC hu hv (G.ne_of_adj hadj.1) hadj.1).elim

/-- `G` is bipartite with partition `(I, Iᶜ)` iff both `I` and `Iᶜ` are independent sets in `G`. -/
theorem isBipartiteWith_compl_iff {V : Type*} (G : SimpleGraph V) (I : Set V) :
    G.IsBipartiteWith I Iᶜ ↔ G.IsIndepSet I ∧ G.IsIndepSet Iᶜ := by
  constructor
  · intro hB
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu v hv _ hadj ↦ ?_⟩
    · rcases hB.mem_of_adj hadj with ⟨_, hv'⟩ | ⟨hu', _⟩
      · exact hv' hv
      · exact hu' hu
    · rcases hB.mem_of_adj hadj with ⟨huI, _⟩ | ⟨_, hvI⟩
      · exact hu huI
      · exact hv hvI
  · rintro ⟨hI, hC⟩
    rw [← withoutInputEdges_eq_self hI, isBipartiteWith_withoutInputEdges_iff]
    exact hC

/-- Deleting edges inside `I` preserves `oddNeighborhood G K` for every `K` disjoint from `I`. -/
theorem oddNeighborhood_withoutInputEdges_eq {V : Type*} (G : SimpleGraph V) {I : Set V}
    {K : Finset V} (hK : ∀ u ∈ K, u ∉ I) :
    oddNeighborhood (withoutInputEdges G I) K = oddNeighborhood G K := by
  classical
  ext v
  simp only [mem_oddNeighborhood_iff]
  suffices h : K.filter ((withoutInputEdges G I).Adj v) = K.filter (G.Adj v) by rw [h]
  ext u
  simp only [Finset.mem_filter, withoutInputEdges_adj]
  constructor
  · rintro ⟨huK, hadj, _⟩
    exact ⟨huK, hadj⟩
  · rintro ⟨huK, hadj⟩
    exact ⟨huK, hadj, fun ⟨_, huI⟩ ↦ hK u huK huI⟩

/-- Generalized flow `(g, <)` for an open graph `(G, I, O)` with measurement plane assignment
`ω : V \ O → {XY, XZ, YZ}` (`def:gflow`, `main.tex:277-286`). -/
@[ext]
structure GFlow {V : Type*} (G : SimpleGraph V) (I O : Finset V)
    (ω : {v : V // v ∉ O} → MeasurementPlane) where
  /-- Correction-set map `g : V \ O → P(V \ I)`. -/
  g : {v : V // v ∉ O} → Finset V
  /-- Strict partial order `<` on `V` giving measurement and correction causality. -/
  lt : V → V → Prop
  /-- `lt` is a strict partial order (irreflexive and transitive). -/
  isStrictOrder : IsStrictOrder V lt
  /-- Every correction set `g(v)` is contained in `V \ I`. -/
  g_subset : ∀ v, ∀ u ∈ g v, u ∉ I
  /-- Criterion 1: if `v' ∈ g(v)` and `v' ≠ v`, then `v < v'`. -/
  cond_g : ∀ v v', v' ∈ g v → v' ≠ v.1 → lt v.1 v'
  /-- Criterion 2: if `v' ∈ Odd(g(v))` and `v' ≠ v`, then `v < v'`. -/
  cond_odd : ∀ v v', v' ∈ oddNeighborhood G (g v) → v' ≠ v.1 → lt v.1 v'
  /-- Criterion 3: if `ω(v) = XY`, then `v ∉ g(v)` and `v ∈ Odd(g(v))`. -/
  cond_xy : ∀ v, ω v = .XY → v.1 ∉ g v ∧ v.1 ∈ oddNeighborhood G (g v)
  /-- Criterion 4: if `ω(v) = XZ`, then `v ∈ g(v)` and `v ∈ Odd(g(v))`. -/
  cond_xz : ∀ v, ω v = .XZ → v.1 ∈ g v ∧ v.1 ∈ oddNeighborhood G (g v)
  /-- Criterion 5: if `ω(v) = YZ`, then `v ∈ g(v)` and `v ∉ Odd(g(v))`. -/
  cond_yz : ∀ v, ω v = .YZ → v.1 ∈ g v ∧ v.1 ∉ oddNeighborhood G (g v)

/-- Predicate stating that `(G, I, O, ω)` admits a generalized flow (`def:gflow`). -/
def HasGFlow {V : Type*} (G : SimpleGraph V) (I O : Finset V)
    (ω : {v : V // v ∉ O} → MeasurementPlane) : Prop :=
  Nonempty (GFlow G I O ω)

/-- Unfolding characterization of `HasGFlow`. -/
theorem hasGFlow_iff_nonempty {V : Type*} (G : SimpleGraph V) (I O : Finset V)
    (ω : {v : V // v ∉ O} → MeasurementPlane) :
    HasGFlow G I O ω ↔ Nonempty (GFlow G I O ω) :=
  Iff.rfl

/-- Existence of gflow is invariant under deleting edges with both endpoints in `I`. -/
theorem hasGFlow_iff_withoutInputEdges {V : Type*} (G : SimpleGraph V) (I O : Finset V)
    (ω : {v : V // v ∉ O} → MeasurementPlane) :
    HasGFlow G I O ω ↔ HasGFlow (withoutInputEdges G (I : Set V)) I O ω := by
  constructor
  · rintro ⟨f⟩
    refine ⟨{
      g := f.g
      lt := f.lt
      isStrictOrder := f.isStrictOrder
      g_subset := f.g_subset
      cond_g := f.cond_g
      cond_odd := fun v v' hv' hne ↦ by
        rw [oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)] at hv'
        exact f.cond_odd v v' hv' hne
      cond_xy := fun v hω ↦ by
        rw [oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_xy v hω
      cond_xz := fun v hω ↦ by
        rw [oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_xz v hω
      cond_yz := fun v hω ↦ by
        rw [oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_yz v hω
    }⟩
  · rintro ⟨f⟩
    refine ⟨{
      g := f.g
      lt := f.lt
      isStrictOrder := f.isStrictOrder
      g_subset := f.g_subset
      cond_g := f.cond_g
      cond_odd := fun v v' hv' hne ↦ by
        rw [← oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)] at hv'
        exact f.cond_odd v v' hv' hne
      cond_xy := fun v hω ↦ by
        rw [← oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_xy v hω
      cond_xz := fun v hω ↦ by
        rw [← oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_xz v hω
      cond_yz := fun v hω ↦ by
        rw [← oddNeighborhood_withoutInputEdges_eq G (f.g_subset v)]
        exact f.cond_yz v hω
    }⟩

/-- Every correction set `g(v)` in a valid gflow is nonempty (used in `lem:po_restricted`,
`main.tex:304`). -/
theorem GFlow.g_nonempty {V : Type*} {G : SimpleGraph V} {I O : Finset V}
    {ω : {v : V // v ∉ O} → MeasurementPlane} (f : GFlow G I O ω) (v : {v : V // v ∉ O}) :
    (f.g v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  cases hω : ω v with
  | XY =>
    have hodd := (f.cond_xy v hω).2
    rw [h, oddNeighborhood_empty] at hodd
    exact hodd
  | XZ =>
    have hmem := (f.cond_xz v hω).1
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  | YZ =>
    have hmem := (f.cond_yz v hω).1
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem

/-- **Lemma 1 (`lem:I_equal_O`, `main.tex:295-299`)**: If `(G, I, O, ω ≡ YZ)` has gflow and
`|I| = |O|`, then `I = O`. -/
theorem lemma_input_eq_output_of_hasGFlow_yz {V : Type*} {G : SimpleGraph V} {I O : Finset V}
    (hcard : I.card = O.card) (hgf : HasGFlow G I O (fun _ ↦ .YZ)) : I = O := by
  obtain ⟨f⟩ := hgf
  have hsub : I ⊆ O := by
    intro v hvI
    by_contra hvO
    have hv_in : v ∈ f.g ⟨v, hvO⟩ := (f.cond_yz ⟨v, hvO⟩ rfl).1
    exact f.g_subset ⟨v, hvO⟩ v hv_in hvI
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- **Lemma 2 (`lem:po_restricted`, `main.tex:301-305`)**: Let `(G, I, I, ω)` have gflow `(g, <)`,
and let `v ∈ V \ I` be maximal with respect to the restriction of `<` to `V \ I`. Then
`g(v) = {v}` and `ω(v) = YZ`. -/
theorem lemma_maximal_gflow_eq_singleton_and_yz {V : Type*} {G : SimpleGraph V} {I : Finset V}
    {ω : {v : V // v ∉ I} → MeasurementPlane} (f : GFlow G I I ω) (v : {v : V // v ∉ I})
    (hmax : ∀ w : {x : V // x ∉ I}, ¬ f.lt v.1 w.1) :
    f.g v = {v.1} ∧ ω v = .YZ := by
  have hg_sub : f.g v ⊆ {v.1} := by
    intro u hu
    rw [Finset.mem_singleton]
    by_contra hne
    have huI : u ∉ I := f.g_subset v u hu
    exact hmax ⟨u, huI⟩ (f.cond_g v u hu hne)
  obtain ⟨u₀, hu₀⟩ := f.g_nonempty v
  have hu₀_eq : u₀ = v.1 := Finset.mem_singleton.mp (hg_sub hu₀)
  have hg_eq : f.g v = {v.1} := by
    ext u
    constructor
    · intro hu; exact hg_sub hu
    · intro hu; rw [Finset.mem_singleton.mp hu, ← hu₀_eq]; exact hu₀
  refine ⟨hg_eq, ?_⟩
  cases hω : ω v with
  | XY =>
    have hnot := (f.cond_xy v hω).1
    rw [hg_eq] at hnot
    exact (hnot (Finset.mem_singleton_self v.1)).elim
  | XZ =>
    have hodd := (f.cond_xz v hω).2
    rw [hg_eq] at hodd
    exact (notMem_oddNeighborhood_singleton G v.1 hodd).elim
  | YZ => rfl

/-- Core inductive step for Lemma 3: if `(G, I, I, ω ≡ YZ)` has gflow `f` on a finite graph `G`
and `w, x ∈ V \ I` are adjacent in `G`, then `f.lt x w`. -/
private theorem lt_of_adj_compl {V : Type*} [Finite V] {G : SimpleGraph V} {I : Finset V}
    (f : GFlow G I I (fun _ ↦ .YZ)) (w : {v : V // v ∉ I}) :
    ∀ x : {v : V // v ∉ I}, G.Adj w.1 x.1 → f.lt x.1 w.1 := by
  classical
  let r : {v : V // v ∉ I} → {v : V // v ∉ I} → Prop := fun a b ↦ f.lt b.1 a.1
  have hr_irrefl : Std.Irrefl r := ⟨fun a h ↦ f.isStrictOrder.irrefl a.1 h⟩
  have hr_trans : IsTrans {v : V // v ∉ I} r :=
    ⟨fun _ _ _ h1 h2 ↦ f.isStrictOrder.trans _ _ _ h2 h1⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  intro x
  refine hwf.induction (C := fun x ↦ G.Adj w.1 x.1 → f.lt x.1 w.1) x ?_
  intro x ih hadj
  have hne : w.1 ≠ x.1 := G.ne_of_adj hadj
  by_cases hodd : w.1 ∈ oddNeighborhood G (f.g x)
  · exact f.cond_odd x w.1 hodd hne
  · -- Since `x ∈ g(x)` and `w ~ x`, `x ∈ N_w ∩ g(x)`. Because `|N_w ∩ g(x)|` is even, there is
    -- another neighbor `x₁ ∈ g(x) \ {x}` of `w`, which satisfies `x < x₁` and hence `x₁ < w`.
    rw [mem_oddNeighborhood_iff, Nat.not_odd_iff_even] at hodd
    have hx_mem : x.1 ∈ (f.g x).filter (G.Adj w.1) :=
      Finset.mem_filter.mpr ⟨(f.cond_yz x rfl).1, hadj⟩
    have hcard_ne_one : ((f.g x).filter (G.Adj w.1)).card ≠ 1 := by
      intro h1
      rw [h1] at hodd
      exact Nat.not_even_one hodd
    have hcard_pos : 0 < ((f.g x).filter (G.Adj w.1)).card := Finset.card_pos.mpr ⟨x.1, hx_mem⟩
    have hgt : 1 < ((f.g x).filter (G.Adj w.1)).card := by omega
    obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := Finset.exists_mem_ne hgt x.1
    rw [Finset.mem_filter] at hx₁_mem
    have hx₁_notI : x₁ ∉ I := f.g_subset x x₁ hx₁_mem.1
    have hlt_x_x₁ : f.lt x.1 x₁ := f.cond_g x x₁ hx₁_mem.1 hx₁_ne
    have hlt_x₁_w : f.lt x₁ w.1 := ih ⟨x₁, hx₁_notI⟩ hlt_x_x₁ hx₁_mem.2
    exact f.isStrictOrder.trans x.1 x₁ w.1 hlt_x_x₁ hlt_x₁_w

/-- **Lemma 3 (`lem:no_g_neighbours`, `main.tex:310-325`)**: Let `(G, I, I, ω ≡ YZ)` on a finite
vertex set `V` have gflow `f`. Then for every `u, v ∈ V \ I`, `w ∈ g(u)`, and `x ∈ g(v)`, `w` is
not adjacent to `x` in `G`. -/
theorem lemma_no_gflow_neighbors {V : Type*} [Finite V] {G : SimpleGraph V} {I : Finset V}
    (f : GFlow G I I (fun _ ↦ .YZ)) (u v : {y : V // y ∉ I}) {w x : V}
    (hw : w ∈ f.g u) (hx : x ∈ f.g v) : ¬ G.Adj w x := by
  intro hadj
  have hwI : w ∉ I := f.g_subset u w hw
  have hxI : x ∉ I := f.g_subset v x hx
  have h1 : f.lt x w := lt_of_adj_compl f ⟨w, hwI⟩ ⟨x, hxI⟩ hadj
  have h2 : f.lt w x := lt_of_adj_compl f ⟨x, hxI⟩ ⟨w, hwI⟩ hadj.symm
  exact f.isStrictOrder.irrefl x (f.isStrictOrder.trans x w x h1 h2)

/-- Consequence of Lemma 3 (`main.tex:313, 329`): if `(G, I, I, ω ≡ YZ)` has gflow on a finite
graph `G`, then `V \ I` is an independent set in `G`. -/
theorem isIndepSet_compl_of_hasGFlow_yz {V : Type*} [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hgf : HasGFlow G I I (fun _ ↦ .YZ)) : G.IsIndepSet (I : Set V)ᶜ := by
  obtain ⟨f⟩ := hgf
  intro w hw x hx _
  exact lemma_no_gflow_neighbors f ⟨w, hw⟩ ⟨x, hx⟩
    (f.cond_yz ⟨w, hw⟩ rfl).1 (f.cond_yz ⟨x, hx⟩ rfl).1

/-- Canonical YZ-plane gflow on any graph where `V \ I` is independent: `g(v) = {v}` and `lt`
places every vertex in `V \ I` strictly before every vertex in `I` (`main.tex:327`). -/
def canonicalYZGFlow {V : Type*} {G : SimpleGraph V} {I : Finset V}
    (hC : G.IsIndepSet (I : Set V)ᶜ) : GFlow G I I (fun _ ↦ .YZ) where
  g v := {v.1}
  lt a b := a ∉ I ∧ b ∈ I
  isStrictOrder := {
    irrefl := fun _ h ↦ h.1 h.2
    trans := fun _ _ _ h1 h2 ↦ ⟨h1.1, h2.2⟩
  }
  g_subset v u hu := by
    rw [Finset.mem_singleton.mp hu]
    exact v.2
  cond_g v v' hv' hne := (hne (Finset.mem_singleton.mp hv')).elim
  cond_odd v v' hv' _ := by
    rw [oddNeighborhood_singleton, SimpleGraph.mem_neighborSet] at hv'
    refine ⟨v.2, ?_⟩
    by_contra hv'I
    exact hC v.2 hv'I (G.ne_of_adj hv') hv'
  cond_xy _ h := by cases h
  cond_xz _ h := by cases h
  cond_yz v _ := ⟨Finset.mem_singleton_self v.1, notMem_oddNeighborhood_singleton G v.1⟩

/-- **Theorem 3 (`thm:rewrite`, unconditional `withoutInputEdges` form, `main.tex:290-291`)**:
For any finite simple graph `G` and `I, O ⊆ V` with `|I| = |O|`, `(G, I, O, ω ≡ YZ)` has gflow if
and only if `I = O` and the effective graph `withoutInputEdges G I` is bipartite with partition
`(I, Iᶜ)`. -/
theorem theorem_rewrite_withoutInputEdges {V : Type*} [Finite V] (G : SimpleGraph V)
    (I O : Finset V) (hcard : I.card = O.card) :
    HasGFlow G I O (fun _ ↦ .YZ) ↔
      I = O ∧ (withoutInputEdges G (I : Set V)).IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  constructor
  · intro hgf
    have hIO : I = O := lemma_input_eq_output_of_hasGFlow_yz hcard hgf
    subst hIO
    refine ⟨rfl, ?_⟩
    rw [isBipartiteWith_withoutInputEdges_iff]
    exact isIndepSet_compl_of_hasGFlow_yz hgf
  · rintro ⟨rfl, hB⟩
    rw [isBipartiteWith_withoutInputEdges_iff] at hB
    exact ⟨canonicalYZGFlow hB⟩

/-- **Theorem 3 (`thm:rewrite`, sharp fixed-output form under the `main.tex:182` edge convention)**:
When `G` has no edges entirely inside `I` (`G.IsIndepSet I`) and `|I| = |O|`, `(G, I, O, ω ≡ YZ)`
has gflow if and only if `I = O` and `G` is bipartite with `I` forming one partition. -/
theorem theorem_rewrite_fixed_output {V : Type*} [Finite V] (G : SimpleGraph V)
    (I O : Finset V) (hI : G.IsIndepSet (I : Set V)) (hcard : I.card = O.card) :
    HasGFlow G I O (fun _ ↦ .YZ) ↔
      I = O ∧ G.IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  rw [theorem_rewrite_withoutInputEdges G I O hcard, withoutInputEdges_eq_self hI]

/-- **Theorem 3 (`thm:rewrite`, existential-output form matching `main.tex:327`)**:
When `G` has no edges entirely inside `I` (`G.IsIndepSet I`), there exists an output subset `O`
with `|I| = |O|` such that `(G, I, O, ω ≡ YZ)` has gflow if and only if `G` is bipartite with
`I` forming one partition. -/
theorem theorem_rewrite_exists_output {V : Type*} [Finite V] (G : SimpleGraph V)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (∃ O : Finset V, I.card = O.card ∧ HasGFlow G I O (fun _ ↦ .YZ)) ↔
      G.IsBipartiteWith (I : Set V) (I : Set V)ᶜ := by
  constructor
  · rintro ⟨O, hcard, hgf⟩
    exact ((theorem_rewrite_fixed_output G I O hI hcard).mp hgf).2
  · intro hB
    exact ⟨I, rfl, (theorem_rewrite_fixed_output G I I hI rfl).mpr ⟨rfl, hB⟩⟩

/-! ### Counterexamples to the unqualified literal reading of Theorem 3 (`main.tex:290`) -/

/-- Counterexample 1 to the backward direction of literal `thm:rewrite` when `O` is fixed and
`I ≠ O`: on the complete graph `K₂` (`Fin 2`, simple and connected) with `I = {0}` and `O = {1}`,
`I` is independent, `K₂` is bipartite with `I` forming one partition, and `|I| = |O| = 1`, yet
`(K₂, {0}, {1}, YZ)` does not have gflow. -/
theorem counterexample_rewrite_distinct_IO :
    let G : SimpleGraph (Fin 2) := ⊤
    let I : Finset (Fin 2) := {0}
    let O : Finset (Fin 2) := {1}
    G.Connected ∧ G.IsIndepSet (I : Set (Fin 2)) ∧
      G.IsBipartiteWith (I : Set (Fin 2)) (I : Set (Fin 2))ᶜ ∧
      I.card = O.card ∧ ¬ HasGFlow G I O (fun _ ↦ .YZ) := by
  refine ⟨SimpleGraph.connected_top, ?_, ?_, by decide, ?_⟩
  · intro u hu v hv hne _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact hne (hu.trans hv.symm)
  · rw [isBipartiteWith_compl_iff]
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      exact hne (hu.trans hv.symm)
    · intro u hu v hv hne _
      simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
      fin_cases u <;> fin_cases v <;> simp_all
  · intro hgf
    have hIO := lemma_input_eq_output_of_hasGFlow_yz (by decide) hgf
    have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hIO ▸ Finset.mem_singleton_self 0
    simp at h0

/-- Counterexample 2 to the forward direction of literal `thm:rewrite` when edges inside `I` are
not excluded: on the triangle `K₃` (`Fin 3`, simple and connected) with `I = O = {0, 1}`,
`|I| = |O| = 2` and `(K₃, {0, 1}, {0, 1}, YZ)` has gflow, yet `K₃` is not bipartite. -/
theorem counterexample_rewrite_input_edge :
    let G : SimpleGraph (Fin 3) := ⊤
    let I : Finset (Fin 3) := {0, 1}
    G.Connected ∧ I.card = I.card ∧ HasGFlow G I I (fun _ ↦ .YZ) ∧ ¬ G.IsBipartite := by
  refine ⟨SimpleGraph.connected_top, rfl, ?_, ?_⟩
  · refine ⟨canonicalYZGFlow ?_⟩
    intro u hu v hv hne _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    fin_cases u <;> fin_cases v <;> simp_all
  · intro hB
    obtain ⟨s, t, hst⟩ := hB.exists_isBipartiteWith
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    rcases hst.mem_of_adj h01 with ⟨h0s, h1t⟩ | ⟨h0t, h1s⟩
    · have h2t : (2 : Fin 3) ∈ t := hst.mem_of_mem_adj h0s h02
      have h2s : (2 : Fin 3) ∈ s := hst.mem_of_mem_adj' h1t h12.symm
      exact Set.disjoint_left.mp hst.disjoint h2s h2t
    · have h2s : (2 : Fin 3) ∈ s := hst.mem_of_mem_adj' h0t h02.symm
      have h2t : (2 : Fin 3) ∈ t := hst.mem_of_mem_adj h1s h12
      exact Set.disjoint_left.mp hst.disjoint h2s h2t

end Papers.arxiv_2401_10079
