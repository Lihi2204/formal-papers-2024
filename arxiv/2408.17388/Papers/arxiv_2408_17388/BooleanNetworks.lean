module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Stoltz, Cliff A. Joslyn,
   "Dynamical Properties of Random Boolean Hypernetworks", arXiv:2408.17388,
   https://arxiv.org/abs/2408.17388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.BooleanNetwork.Schedule
public import Papers.arxiv_2408_17388.Hypergraphs

import Mathlib.Tactic.FinCases

/-!
# Boolean Networks, Bipartite Boolean Networks, and Boolean Hypernetworks

This module formalizes Definitions 4, 5, and 6 and the `BN → BBN → BH` constructions from
Sections 3.2 and 4 of Stoltz and Joslyn, *Dynamical Properties of Random Boolean Hypernetworks*
(`arXiv:2408.17388`):

- `BooleanNetwork`: directed graph `digraph : Digraph V` on a finite vertex type `V` with fixed
  in-degree `k` (`inOrder : ∀ v, Fin k ≃ digraph.inNeighborSet v`), Boolean node states, local
  update rules `updateFun`, synchronous step `step`, and trajectory `trajectory`.
- `BipartiteBooleanNetwork`: directed bipartite graph on `V ⊕ E` with `V`-indegree `k`,
  `E`-indegree `1`, `E`-outdegree `1`, alternating-step update scheme (`altTrajectory`), and
  equivalence with a `2`-block `Dynamics.PeriodicSchedule` (`bipartiteAltSchedule`).
- `BipartiteBooleanHypernetwork`: generalization to `E`-indegree `l ≥ 1` and update rules
  `Fin l → Bool → Bool`, with `bhOneEquivBbn` witnessing the `l = 1` collapse `BH = BBN` and
  `toDirectedHypergraph` witnessing that every `BH` is a B-network.
- `BooleanNetwork.toBipartite` and `BooleanNetwork.toBipartite_altTrajectory_two_mul`: the
  `5`-step derivation of a `BBN` from a `BN` and the exact theorem that `2t` alternating steps
  of `BN.toBipartite` reproduce `t` steps of `BN` on `V` for every initial `E`-state.
- `BipartiteBooleanHypernetwork.IsExtensionOf`: extending a `BBN` to a `BH` by adding inputs to
  `E`, agreeing with `BBN` whenever `l = 1` and `E` retains the original rules.

## Main declarations

- `Papers.arxiv_2408_17388.BooleanNetwork`,
  `Papers.arxiv_2408_17388.BooleanNetwork.Arc`,
  `Papers.arxiv_2408_17388.BooleanNetwork.step`,
  `Papers.arxiv_2408_17388.BooleanNetwork.trajectory`
- `Papers.arxiv_2408_17388.BipartiteBooleanNetwork`,
  `Papers.arxiv_2408_17388.BipartiteBooleanNetwork.altTrajectory`,
  `Papers.arxiv_2408_17388.bipartiteAltSchedule`,
  `Papers.arxiv_2408_17388.BipartiteBooleanNetwork.completeTrajectory_bipartiteAltSchedule`
- `Papers.arxiv_2408_17388.BipartiteBooleanHypernetwork`,
  `Papers.arxiv_2408_17388.bhOneEquivBbn`,
  `Papers.arxiv_2408_17388.BipartiteBooleanHypernetwork.isBNetwork_toDirectedHypergraph`,
  `Papers.arxiv_2408_17388.BipartiteBooleanHypernetwork.IsExtensionOf`
- `Papers.arxiv_2408_17388.BooleanNetwork.toBipartite`,
  `Papers.arxiv_2408_17388.BooleanNetwork.toBipartite_altTrajectory_two_mul`

## Source correspondence

- `main.tex` (`arXiv:2408.17388`, Sections 3.2 and 4):
  - Definition 4: `BooleanNetwork`, `BooleanNetwork.Arc`,
    `BooleanNetwork.card_arc_eq`, `BooleanNetwork.step`, `BooleanNetwork.trajectory`.
  - Definition 5 (Bipartite Random Boolean Network): `BipartiteBooleanNetwork`,
    `BipartiteBooleanNetwork.isDirectedBipartiteNetworkGraph`,
    `BipartiteBooleanNetwork.altTrajectory`.
  - Definition 6 (Bipartite Random Boolean Hypernetwork) and `l = 1` identity:
    `BipartiteBooleanHypernetwork`, `bhOneEquivBbn`,
    `BipartiteBooleanHypernetwork.toDirectedHypergraph`,
    `BipartiteBooleanHypernetwork.isBNetwork_toDirectedHypergraph`.
  - Section 4 `BN → BBN` construction and alternating-step trajectory equivalence:
    `BooleanNetwork.toBipartite`, `BooleanNetwork.toBipartite_altTrajectory_two_mul`,
    `BooleanNetwork.toBipartite_altTrajectory_two_mul_add_one`,
    `BipartiteBooleanHypernetwork.IsExtensionOf`,
    `BipartiteBooleanHypernetwork.IsExtensionOf.altTrajectory_eq_of_l_one`.

## Formalization Notes

None in Definitions 4–6 or the `BN → BBN` trajectory equivalence.
-/

@[expose] public section

namespace Papers.arxiv_2408_17388

open Finset Function PaperLib

/-! ### Boolean Networks (Definition 4) -/

section BooleanNetworkSection

/-- A Boolean network `BN = (G, S, F)` on finite vertex type `V` with fixed in-degree `k`:
a directed graph `digraph : Digraph V`, an ordering `inOrder v` of the `k` incoming neighbors of
each vertex `v`, and local Boolean transition rules `updateFun v : (Fin k → Bool) → Bool`. -/
@[ext]
structure BooleanNetwork (V : Type*) (k : ℕ) where
  /-- The underlying directed interaction graph `G = (V, E)`. -/
  digraph : Digraph V
  /-- Ordering of the `k` incoming neighbors of each vertex `v`. -/
  inOrder : ∀ v : V, Fin k ≃ digraph.inNeighborSet v
  /-- Local state transition function `f_v : {0, 1}^k → {0, 1}` at each vertex `v`. -/
  updateFun : V → (Fin k → Bool) → Bool

namespace BooleanNetwork

variable {V : Type*} {k : ℕ}

/-- A directed arc `(src, dst)` of a Boolean network `BN`. -/
@[ext]
structure Arc (BN : BooleanNetwork V k) where
  /-- Source vertex of the arc. -/
  src : V
  /-- Target vertex of the arc. -/
  dst : V
  /-- Adjacency witness `BN.digraph.Adj src dst`. -/
  adj : BN.digraph.Adj src dst

/-- Explicit equivalence between `BN.Arc` and `V × Fin k`, indexing each arc `(u, v)` by its
target vertex `v` and incoming slot `j : Fin k`. -/
def arcEquivProdFin (BN : BooleanNetwork V k) : BN.Arc ≃ V × Fin k where
  toFun a := (a.dst, (BN.inOrder a.dst).symm ⟨a.src, a.adj⟩)
  invFun p := ⟨(BN.inOrder p.1 p.2).1, p.1, (BN.inOrder p.1 p.2).2⟩
  left_inv a := by
    ext
    · simp only [Equiv.apply_symm_apply]
    · rfl
  right_inv p := by
    ext1
    · rfl
    · exact (BN.inOrder p.1).symm_apply_apply p.2

/-- Canonical `Finite` instance on `BN.Arc` induced by `BN.arcEquivProdFin` whenever `[Finite V]`.
-/
instance instFiniteArc [Finite V] (BN : BooleanNetwork V k) : Finite BN.Arc :=
  Finite.of_equiv (V × Fin k) BN.arcEquivProdFin.symm

/-- Canonical `Fintype` instance on `BN.Arc` induced by `BN.arcEquivProdFin` whenever `[Fintype V]`.
-/
noncomputable instance instFintypeArc [Fintype V] (BN : BooleanNetwork V k) :
    Fintype BN.Arc :=
  Fintype.ofEquiv (V × Fin k) BN.arcEquivProdFin.symm

/-- Every vertex in `BN` has in-degree `k`. -/
theorem inDegree_eq [Fintype V] (BN : BooleanNetwork V k) (v : V) :
    BN.digraph.inDegree v = k := by
  rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr (BN.inOrder v).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The number of directed arcs `m` of `BN` equals `|V| * k` (Definition 4). -/
theorem card_arc_eq [Fintype V] (BN : BooleanNetwork V k) :
    Fintype.card BN.Arc = Fintype.card V * k := by
  rw [Fintype.card_congr BN.arcEquivProdFin, Fintype.card_prod, Fintype.card_fin]

/-- Synchronous single-step state transition `S^t ↦ S^{t+1}` of `BN`:
`s_i^{t+1} = f_i(s_{w_1}^t, ..., s_{w_k}^t)`. -/
def step (BN : BooleanNetwork V k) (s : V → Bool) (v : V) : Bool :=
  BN.updateFun v fun j ↦ s (BN.inOrder v j).1

/-- Definitional unfolding of `BooleanNetwork.step`. -/
lemma step_def (BN : BooleanNetwork V k) (s : V → Bool) (v : V) :
    BN.step s v = BN.updateFun v fun j ↦ s (BN.inOrder v j).1 :=
  rfl

/-- State space trajectory `t ↦ S^t` of `BN` from initial state `s₀ : V → Bool`. -/
def trajectory (BN : BooleanNetwork V k) (s₀ : V → Bool) (t : ℕ) : V → Bool :=
  (BN.step^[t]) s₀

/-- Definitional unfolding of `BooleanNetwork.trajectory`. -/
lemma trajectory_def (BN : BooleanNetwork V k) (s₀ : V → Bool) (t : ℕ) :
    BN.trajectory s₀ t = (BN.step^[t]) s₀ :=
  rfl

/-- At time `0`, `BN.trajectory s₀ 0 = s₀`. -/
@[simp]
theorem trajectory_zero (BN : BooleanNetwork V k) (s₀ : V → Bool) :
    BN.trajectory s₀ 0 = s₀ :=
  rfl

/-- Step recurrence `BN.trajectory s₀ (t + 1) = BN.step (BN.trajectory s₀ t)`. -/
@[simp]
theorem trajectory_succ (BN : BooleanNetwork V k) (s₀ : V → Bool) (t : ℕ) :
    BN.trajectory s₀ (t + 1) = BN.step (BN.trajectory s₀ t) :=
  Function.iterate_succ_apply' BN.step t s₀

end BooleanNetwork

end BooleanNetworkSection

/-! ### Bipartite Random Boolean Networks (Definition 5) -/

section BipartiteBooleanNetworkSection

/-- A bipartite random Boolean network `BBN = (𝒢, 𝒮, ℱ)` on parts `V` and `E`:
a directed bipartite graph `digraph : Digraph (V ⊕ E)` where every `v ∈ V` has in-degree `k` and
every `e ∈ E` has in-degree `1` and out-degree `1`, equipped with ordered incoming slots and local
Boolean transition functions `updateV` and `updateE`. -/
@[ext]
structure BipartiteBooleanNetwork (V E : Type*) (k : ℕ) where
  /-- The underlying directed bipartite graph on `V ⊕ E`. -/
  digraph : Digraph (V ⊕ E)
  /-- Bipartiteness: all arcs cross between `V` and `E`. -/
  isBipartite : IsBipartiteDigraph digraph
  /-- Ordering of the `k` incoming neighbors of each `v ∈ V` (all in `E`). -/
  vInOrder : ∀ v : V, Fin k ≃ digraph.inNeighborSet (Sum.inl v)
  /-- Ordering of the unique incoming neighbor of each `e ∈ E` (in `V`). -/
  eInOrder : ∀ e : E, Fin 1 ≃ digraph.inNeighborSet (Sum.inr e)
  /-- Every `e ∈ E` has a unique outgoing neighbor in `V`. -/
  eOutUnique : ∀ e : E, ∃! v : V, digraph.Adj (Sum.inr e) (Sum.inl v)
  /-- Local state transition functions on `V`: `f_v : {0, 1}^k → {0, 1}`. -/
  updateV : V → (Fin k → Bool) → Bool
  /-- Local state transition functions on `E`: `f_e : {0, 1}^1 → {0, 1}`. -/
  updateE : E → (Fin 1 → Bool) → Bool

namespace BipartiteBooleanNetwork

variable {V E : Type*} {k : ℕ}

/-- Every `v : V` has in-degree `k` in `BBN.digraph`. -/
theorem inDegree_inl [Fintype V] [Fintype E] (BBN : BipartiteBooleanNetwork V E k) (v : V) :
    BBN.digraph.inDegree (Sum.inl v) = k := by
  rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr (BBN.vInOrder v).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every `e : E` has in-degree `1` in `BBN.digraph`. -/
theorem inDegree_inr [Fintype V] [Fintype E] (BBN : BipartiteBooleanNetwork V E k) (e : E) :
    BBN.digraph.inDegree (Sum.inr e) = 1 := by
  rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr (BBN.eInOrder e).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every `e : E` has out-degree `1` in `BBN.digraph`. -/
theorem outDegree_inr [Fintype V] [Fintype E] (BBN : BipartiteBooleanNetwork V E k) (e : E) :
    BBN.digraph.outDegree (Sum.inr e) = 1 := by
  classical
  obtain ⟨v₀, hv₀, huniq⟩ := BBN.eOutUnique e
  rw [Digraph.outDegree_eq_card_filter]
  have hfilter :
      @Finset.filter (V ⊕ E) (fun w ↦ BBN.digraph.Adj (Sum.inr e) w) (Classical.decPred _)
        Finset.univ = {Sum.inl v₀} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      cases w with
      | inl v => exact congrArg Sum.inl (huniq v hw)
      | inr e' =>
        exfalso
        exact ((isBipartiteDigraph_iff BBN.digraph).mp BBN.isBipartite).2 e e' hw
    · rintro rfl
      exact hv₀
  rw [hfilter, Finset.card_singleton]

/-- Every `BBN.digraph` satisfies Definition 3 (`IsDirectedBipartiteNetworkGraph BBN.digraph k 1`).
-/
theorem isDirectedBipartiteNetworkGraph [Fintype V] [Fintype E]
    (BBN : BipartiteBooleanNetwork V E k) :
    IsDirectedBipartiteNetworkGraph BBN.digraph k 1 :=
  ⟨BBN.isBipartite, BBN.inDegree_inl, fun e ↦ ⟨BBN.inDegree_inr e, BBN.outDegree_inr e⟩⟩

/-- In any `BBN`, `|E| = k * |V|`. -/
theorem card_edge_eq_mul [Fintype V] [Fintype E] (BBN : BipartiteBooleanNetwork V E k) :
    Fintype.card E = k * Fintype.card V :=
  BBN.isDirectedBipartiteNetworkGraph.card_edge_eq_mul

/-- The total state `(V → Bool) × (E → Bool)` viewed as a single configuration on `V ⊕ E`. -/
def toCombinedState (s : (V → Bool) × (E → Bool)) : V ⊕ E → Bool :=
  Sum.elim s.1 s.2

/-- Definitional unfolding of `BipartiteBooleanNetwork.toCombinedState`. -/
lemma toCombinedState_def (s : (V → Bool) × (E → Bool)) :
    toCombinedState s = Sum.elim s.1 s.2 :=
  rfl

/-- Recover a pair `(V → Bool) × (E → Bool)` from a configuration on `V ⊕ E`. -/
def ofCombinedState (x : V ⊕ E → Bool) : (V → Bool) × (E → Bool) :=
  (fun v ↦ x (Sum.inl v), fun e ↦ x (Sum.inr e))

/-- Definitional unfolding of `BipartiteBooleanNetwork.ofCombinedState`. -/
lemma ofCombinedState_def (x : V ⊕ E → Bool) :
    ofCombinedState x = (fun v ↦ x (Sum.inl v), fun e ↦ x (Sum.inr e)) :=
  rfl

/-- `ofCombinedState ∘ toCombinedState = id`. -/
@[simp]
theorem ofCombinedState_toCombinedState (s : (V → Bool) × (E → Bool)) :
    ofCombinedState (toCombinedState s) = s := by
  ext <;> rfl

/-- `toCombinedState ∘ ofCombinedState = id`. -/
@[simp]
theorem toCombinedState_ofCombinedState (x : V ⊕ E → Bool) :
    toCombinedState (ofCombinedState x) = x := by
  funext u
  cases u <;> rfl

/-- Full simultaneous transition map on `(V ⊕ E) → Bool` induced by `BBN` (combining `updateV` on
`Sum.inl` and `updateE` on `Sum.inr`). -/
def fullTransition (BBN : BipartiteBooleanNetwork V E k) (x : V ⊕ E → Bool) : V ⊕ E → Bool
  | Sum.inl v => BBN.updateV v fun j ↦ x (BBN.vInOrder v j).1
  | Sum.inr e => BBN.updateE e fun j ↦ x (BBN.eInOrder e j).1

/-- Definitional unfolding of `BipartiteBooleanNetwork.fullTransition`. -/
lemma fullTransition_def (BBN : BipartiteBooleanNetwork V E k) (x : V ⊕ E → Bool) :
    BBN.fullTransition x = fun u ↦ match u with
      | Sum.inl v => BBN.updateV v fun j ↦ x (BBN.vInOrder v j).1
      | Sum.inr e => BBN.updateE e fun j ↦ x (BBN.eInOrder e j).1 :=
  rfl

/-- Update the `E`-states using the current configuration on `V ⊕ E`, leaving `V`-states unchanged.
-/
def updateEState (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  (s.1, fun e ↦ BBN.updateE e fun j ↦ toCombinedState s (BBN.eInOrder e j).1)

/-- Definitional unfolding of `BipartiteBooleanNetwork.updateEState`. -/
lemma updateEState_def (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    BBN.updateEState s =
      (s.1, fun e ↦ BBN.updateE e fun j ↦ toCombinedState s (BBN.eInOrder e j).1) :=
  rfl

/-- Update the `V`-states using the current configuration on `V ⊕ E`, leaving `E`-states unchanged.
-/
def updateVState (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  (fun v ↦ BBN.updateV v fun j ↦ toCombinedState s (BBN.vInOrder v j).1, s.2)

/-- Definitional unfolding of `BipartiteBooleanNetwork.updateVState`. -/
lemma updateVState_def (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    BBN.updateVState s =
      (fun v ↦ BBN.updateV v fun j ↦ toCombinedState s (BBN.vInOrder v j).1, s.2) :=
  rfl

/-- One full two-step alternating cycle (`E` updated first, then `V`). -/
def twoStep (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  BBN.updateVState (BBN.updateEState s)

/-- Definitional unfolding of `BipartiteBooleanNetwork.twoStep`. -/
lemma twoStep_def (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    BBN.twoStep s = BBN.updateVState (BBN.updateEState s) :=
  rfl

/-- Alternating single-step update at step `t`: updates `E` on even `t`, and `V` on odd `t`. -/
def altStep (BBN : BipartiteBooleanNetwork V E k) (t : ℕ)
    (s : (V → Bool) × (E → Bool)) : (V → Bool) × (E → Bool) :=
  if t % 2 = 0 then BBN.updateEState s else BBN.updateVState s

/-- Definitional unfolding of `BipartiteBooleanNetwork.altStep`. -/
lemma altStep_def (BBN : BipartiteBooleanNetwork V E k) (t : ℕ)
    (s : (V → Bool) × (E → Bool)) :
    BBN.altStep t s = if t % 2 = 0 then BBN.updateEState s else BBN.updateVState s :=
  rfl

/-- Alternating-step trajectory of `BBN` from initial state `s₀ : (V → Bool) × (E → Bool)`. -/
def altTrajectory (BBN : BipartiteBooleanNetwork V E k) (s₀ : (V → Bool) × (E → Bool)) :
    ℕ → (V → Bool) × (E → Bool)
  | 0 => s₀
  | t + 1 => BBN.altStep t (BBN.altTrajectory s₀ t)

/-- At time `0`, `altTrajectory` equals `s₀`. -/
@[simp]
theorem altTrajectory_zero (BBN : BipartiteBooleanNetwork V E k)
    (s₀ : (V → Bool) × (E → Bool)) :
    BBN.altTrajectory s₀ 0 = s₀ :=
  rfl

/-- Step recurrence `BBN.altTrajectory s₀ (t + 1) = BBN.altStep t (BBN.altTrajectory s₀ t)`. -/
@[simp]
theorem altTrajectory_succ (BBN : BipartiteBooleanNetwork V E k)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BBN.altTrajectory s₀ (t + 1) = BBN.altStep t (BBN.altTrajectory s₀ t) :=
  rfl

/-- At even step `2 * t`, `altTrajectory` equals `(BBN.twoStep^[t]) s₀`. -/
theorem altTrajectory_two_mul (BBN : BipartiteBooleanNetwork V E k)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BBN.altTrajectory s₀ (2 * t) = (BBN.twoStep^[t]) s₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hmul : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [hmul, altTrajectory, altTrajectory, ih]
    have heven : (2 * t) % 2 = 0 := by omega
    have hodd : (2 * t + 1) % 2 ≠ 0 := by omega
    simp only [altStep, heven, ↓reduceIte, hodd, Function.iterate_succ_apply']
    rfl

/-- At odd step `2 * t + 1`, `altTrajectory` equals `BBN.updateEState ((BBN.twoStep^[t]) s₀)`. -/
theorem altTrajectory_two_mul_add_one (BBN : BipartiteBooleanNetwork V E k)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BBN.altTrajectory s₀ (2 * t + 1) = BBN.updateEState ((BBN.twoStep^[t]) s₀) := by
  rw [altTrajectory, altTrajectory_two_mul]
  have heven : (2 * t) % 2 = 0 := by omega
  simp [altStep, heven]

end BipartiteBooleanNetwork

/-- The `2`-block periodic schedule on `V ⊕ E` updating `E` (`Sum.inr`) in block `0` and
`V` (`Sum.inl`) in block `1`, realizing the alternating-step update scheme via
`Dynamics.PeriodicSchedule` (`PaperLib.Dynamics.BooleanNetwork.Schedule`). -/
def bipartiteAltSchedule (V E : Type*) [Fintype V] [Fintype E] [Nonempty V] [Nonempty E] :
    Dynamics.PeriodicSchedule (V ⊕ E) where
  blocks :=
    [ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩,
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ]
  nonempty B hB := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact Finset.Nonempty.map (Finset.univ_nonempty (α := E))
    · exact Finset.Nonempty.map (Finset.univ_nonempty (α := V))

/-- `bipartiteAltSchedule V E` has period `2`. -/
theorem period_bipartiteAltSchedule (V E : Type*) [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] :
    (bipartiteAltSchedule V E).period = 2 :=
  rfl

/-- `bipartiteAltSchedule V E` is a fair periodic schedule. -/
theorem isFair_bipartiteAltSchedule (V E : Type*) [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] :
    (bipartiteAltSchedule V E).IsFair := by
  intro u
  cases u with
  | inl v =>
    refine ⟨Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩, by simp [bipartiteAltSchedule], ?_⟩
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩
  | inr e =>
    refine ⟨Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩, by simp [bipartiteAltSchedule], ?_⟩
    exact Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩

/-- `bipartiteAltSchedule V E` is a block-sequential periodic schedule. -/
theorem isBlockSequential_bipartiteAltSchedule (V E : Type*) [Fintype V] [Fintype E]
    [Nonempty V] [Nonempty E] :
    (bipartiteAltSchedule V E).IsBlockSequential := by
  refine ⟨isFair_bipartiteAltSchedule V E, ?_⟩
  simp only [bipartiteAltSchedule, List.pairwise_cons, List.mem_singleton, forall_eq,
    List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_self, and_true]
  rw [Finset.disjoint_left]
  intro u hu hv
  rcases Finset.mem_map.mp hu with ⟨e, _, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨v, _, h⟩
  cases h

private lemma updateBlock_inr_eq {V E : Type*} [Fintype E] {k : ℕ}
    (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    Dynamics.updateBlock BBN.fullTransition
        ((Finset.univ : Finset E).map (⟨Sum.inr, Sum.inr_injective⟩ : E ↪ V ⊕ E))
        (BipartiteBooleanNetwork.toCombinedState s) =
      BipartiteBooleanNetwork.toCombinedState (BBN.updateEState s) := by
  funext u
  cases u with
  | inl v =>
    have hnot :
        Sum.inl v ∉
          ((Finset.univ : Finset E).map (⟨Sum.inr, Sum.inr_injective⟩ : E ↪ V ⊕ E)) := by
      simp
    rw [Dynamics.updateBlock_of_notMem hnot]
    rfl
  | inr e =>
    have hmem :
        Sum.inr e ∈
          ((Finset.univ : Finset E).map (⟨Sum.inr, Sum.inr_injective⟩ : E ↪ V ⊕ E)) := by
      simp
    rw [Dynamics.updateBlock_of_mem hmem]
    rfl

private lemma updateBlock_inl_eq {V E : Type*} [Fintype V] {k : ℕ}
    (BBN : BipartiteBooleanNetwork V E k) (s : (V → Bool) × (E → Bool)) :
    Dynamics.updateBlock BBN.fullTransition
        ((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ E))
        (BipartiteBooleanNetwork.toCombinedState s) =
      BipartiteBooleanNetwork.toCombinedState (BBN.updateVState s) := by
  funext u
  cases u with
  | inl v =>
    have hmem :
        Sum.inl v ∈
          ((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ E)) := by
      simp
    rw [Dynamics.updateBlock_of_mem hmem]
    rfl
  | inr e =>
    have hnot :
        Sum.inr e ∉
          ((Finset.univ : Finset V).map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ E)) := by
      simp
    rw [Dynamics.updateBlock_of_notMem hnot]
    rfl

/-- The complete step trajectory of `bipartiteAltSchedule V E` on `BBN.fullTransition` coincides
at every step `t` with `BBN.altTrajectory`. -/
theorem BipartiteBooleanNetwork.completeTrajectory_bipartiteAltSchedule
    {V E : Type*} [Fintype V] [Fintype E] [Nonempty V] [Nonempty E] {k : ℕ}
    (BBN : BipartiteBooleanNetwork V E k) (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    (bipartiteAltSchedule V E).completeTrajectory BBN.fullTransition
        (toCombinedState s₀) t =
      toCombinedState (BBN.altTrajectory s₀ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hpos : 0 < (bipartiteAltSchedule V E).period := by
      rw [period_bipartiteAltSchedule]
      omega
    rw [Dynamics.PeriodicSchedule.completeTrajectory_succ _ hpos, ih, altTrajectory]
    simp only [period_bipartiteAltSchedule, altStep]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · simp only [bipartiteAltSchedule, h0, List.getElem_cons_zero, ↓reduceIte]
      exact updateBlock_inr_eq BBN (BBN.altTrajectory s₀ t)
    · have hne : t % 2 ≠ 0 := by omega
      split_ifs with hc
      · exact absurd hc hne
      · simp only [bipartiteAltSchedule, h1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact updateBlock_inl_eq BBN (BipartiteBooleanNetwork.altTrajectory BBN s₀ t)

end BipartiteBooleanNetworkSection

/-! ### Bipartite Random Boolean Hypernetworks (Definition 6) -/

section BipartiteBooleanHypernetworkSection

/-- A bipartite random Boolean hypernetwork `BH` extending `BBN`: directed bipartite graph on
`V ⊕ E` where every `v ∈ V` has in-degree `k`, every `e ∈ E` has in-degree `l ≥ 1` and
out-degree `1`, and `E`-vertices have Boolean update functions `Fin l → Bool → Bool`. -/
@[ext]
structure BipartiteBooleanHypernetwork (V E : Type*) (k l : ℕ) where
  /-- Hyperedge input multiplicity constraint `l ≥ 1` (Definition 6). -/
  l_pos : 1 ≤ l
  /-- The underlying directed bipartite graph on `V ⊕ E`. -/
  digraph : Digraph (V ⊕ E)
  /-- Bipartiteness: all arcs cross between `V` and `E`. -/
  isBipartite : IsBipartiteDigraph digraph
  /-- Ordering of the `k` incoming neighbors of each `v ∈ V`. -/
  vInOrder : ∀ v : V, Fin k ≃ digraph.inNeighborSet (Sum.inl v)
  /-- Ordering of the `l` incoming neighbors of each `e ∈ E`. -/
  eInOrder : ∀ e : E, Fin l ≃ digraph.inNeighborSet (Sum.inr e)
  /-- Every `e ∈ E` has a unique outgoing neighbor in `V`. -/
  eOutUnique : ∀ e : E, ∃! v : V, digraph.Adj (Sum.inr e) (Sum.inl v)
  /-- Local state transition functions on `V`: `f_v : {0, 1}^k → {0, 1}`. -/
  updateV : V → (Fin k → Bool) → Bool
  /-- Local state transition functions on `E`: `f_e : {0, 1}^l → {0, 1}`. -/
  updateE : E → (Fin l → Bool) → Bool

namespace BipartiteBooleanHypernetwork

variable {V E : Type*} {k l : ℕ}

/-- Every `v : V` has in-degree `k` in `BH.digraph`. -/
theorem inDegree_inl [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) (v : V) :
    BH.digraph.inDegree (Sum.inl v) = k := by
  rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr (BH.vInOrder v).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every `e : E` has in-degree `l` in `BH.digraph`. -/
theorem inDegree_inr [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) (e : E) :
    BH.digraph.inDegree (Sum.inr e) = l := by
  rw [Digraph.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr (BH.eInOrder e).symm,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every `e : E` has out-degree `1` in `BH.digraph`. -/
theorem outDegree_inr [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) (e : E) :
    BH.digraph.outDegree (Sum.inr e) = 1 := by
  classical
  obtain ⟨v₀, hv₀, huniq⟩ := BH.eOutUnique e
  rw [Digraph.outDegree_eq_card_filter]
  have hfilter :
      @Finset.filter (V ⊕ E) (fun w ↦ BH.digraph.Adj (Sum.inr e) w) (Classical.decPred _)
        Finset.univ = {Sum.inl v₀} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      cases w with
      | inl v => exact congrArg Sum.inl (huniq v hw)
      | inr e' =>
        exfalso
        exact ((isBipartiteDigraph_iff BH.digraph).mp BH.isBipartite).2 e e' hw
    · rintro rfl
      exact hv₀
  rw [hfilter, Finset.card_singleton]

/-- Every `BH.digraph` is `(k, l, 1)`-regular (`IsDirectedBipartiteNetworkGraph`). -/
theorem isDirectedBipartiteNetworkGraph [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) :
    IsDirectedBipartiteNetworkGraph BH.digraph k l :=
  ⟨BH.isBipartite, BH.inDegree_inl, fun e ↦ ⟨BH.inDegree_inr e, BH.outDegree_inr e⟩⟩

/-- In any `BH`, `|E| = k * |V|`. -/
theorem card_edge_eq_mul [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) :
    Fintype.card E = k * Fintype.card V :=
  BH.isDirectedBipartiteNetworkGraph.card_edge_eq_mul

/-- Convert a `BipartiteBooleanHypernetwork V E k l` to its underlying `DirectedHypergraph V E`. -/
noncomputable def toDirectedHypergraph [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) : DirectedHypergraph V E :=
  bipartiteDigraphToDirected BH.digraph

/-- Every `BH` corresponds to a B-network in the sense of Gallo et al. (Section 6), because every
hyperedge `e` has a single vertex in its head (`#(head e) = 1`). -/
theorem isBNetwork_toDirectedHypergraph [Fintype V] [Fintype E]
    (BH : BipartiteBooleanHypernetwork V E k l) :
    BH.toDirectedHypergraph.IsBNetwork := by
  classical
  intro e _
  obtain ⟨v₀, hv₀, huniq⟩ := BH.eOutUnique e
  have hhead : BH.toDirectedHypergraph.head e = {v₀} := by
    ext v
    simp only [toDirectedHypergraph, mem_bipartiteDigraphToDirected_head, Finset.mem_singleton]
    exact ⟨fun hv ↦ huniq v hv, fun hv ↦ hv ▸ hv₀⟩
  rw [DirectedHypergraph.isBHyperedge_def, hhead, Finset.card_singleton]

/-- Update the `E`-states in `BH`, leaving `V`-states unchanged. -/
def updateEState (BH : BipartiteBooleanHypernetwork V E k l) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  (s.1, fun e ↦ BH.updateE e fun j ↦
    BipartiteBooleanNetwork.toCombinedState s (BH.eInOrder e j).1)

/-- Definitional unfolding of `BipartiteBooleanHypernetwork.updateEState`. -/
lemma updateEState_def (BH : BipartiteBooleanHypernetwork V E k l)
    (s : (V → Bool) × (E → Bool)) :
    BH.updateEState s =
      (s.1, fun e ↦ BH.updateE e fun j ↦
        BipartiteBooleanNetwork.toCombinedState s (BH.eInOrder e j).1) :=
  rfl

/-- Update the `V`-states in `BH`, leaving `E`-states unchanged. -/
def updateVState (BH : BipartiteBooleanHypernetwork V E k l) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  (fun v ↦ BH.updateV v fun j ↦
    BipartiteBooleanNetwork.toCombinedState s (BH.vInOrder v j).1, s.2)

/-- Definitional unfolding of `BipartiteBooleanHypernetwork.updateVState`. -/
lemma updateVState_def (BH : BipartiteBooleanHypernetwork V E k l)
    (s : (V → Bool) × (E → Bool)) :
    BH.updateVState s =
      (fun v ↦ BH.updateV v fun j ↦
        BipartiteBooleanNetwork.toCombinedState s (BH.vInOrder v j).1, s.2) :=
  rfl

/-- One full two-step alternating cycle (`E` updated first, then `V`) in `BH`. -/
def twoStep (BH : BipartiteBooleanHypernetwork V E k l) (s : (V → Bool) × (E → Bool)) :
    (V → Bool) × (E → Bool) :=
  BH.updateVState (BH.updateEState s)

/-- Definitional unfolding of `BipartiteBooleanHypernetwork.twoStep`. -/
lemma twoStep_def (BH : BipartiteBooleanHypernetwork V E k l) (s : (V → Bool) × (E → Bool)) :
    BH.twoStep s = BH.updateVState (BH.updateEState s) :=
  rfl

/-- Alternating single-step update at step `t` in `BH`. -/
def altStep (BH : BipartiteBooleanHypernetwork V E k l) (t : ℕ)
    (s : (V → Bool) × (E → Bool)) : (V → Bool) × (E → Bool) :=
  if t % 2 = 0 then BH.updateEState s else BH.updateVState s

/-- Definitional unfolding of `BipartiteBooleanHypernetwork.altStep`. -/
lemma altStep_def (BH : BipartiteBooleanHypernetwork V E k l) (t : ℕ)
    (s : (V → Bool) × (E → Bool)) :
    BH.altStep t s = if t % 2 = 0 then BH.updateEState s else BH.updateVState s :=
  rfl

/-- Alternating-step trajectory of `BH` from initial state `s₀`. -/
def altTrajectory (BH : BipartiteBooleanHypernetwork V E k l) (s₀ : (V → Bool) × (E → Bool)) :
    ℕ → (V → Bool) × (E → Bool)
  | 0 => s₀
  | t + 1 => BH.altStep t (BH.altTrajectory s₀ t)

/-- At time `0`, `BH.altTrajectory s₀ 0 = s₀`. -/
@[simp]
theorem altTrajectory_zero (BH : BipartiteBooleanHypernetwork V E k l)
    (s₀ : (V → Bool) × (E → Bool)) :
    BH.altTrajectory s₀ 0 = s₀ :=
  rfl

/-- Step recurrence `BH.altTrajectory s₀ (t + 1) = BH.altStep t (BH.altTrajectory s₀ t)`. -/
@[simp]
theorem altTrajectory_succ (BH : BipartiteBooleanHypernetwork V E k l)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BH.altTrajectory s₀ (t + 1) = BH.altStep t (BH.altTrajectory s₀ t) :=
  rfl

/-- At even step `2 * t`, `BH.altTrajectory` equals `(BH.twoStep^[t]) s₀`. -/
theorem altTrajectory_two_mul (BH : BipartiteBooleanHypernetwork V E k l)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BH.altTrajectory s₀ (2 * t) = (BH.twoStep^[t]) s₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hmul : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [hmul, altTrajectory, altTrajectory, ih]
    have heven : (2 * t) % 2 = 0 := by omega
    have hodd : (2 * t + 1) % 2 ≠ 0 := by omega
    simp only [altStep, heven, ↓reduceIte, hodd, Function.iterate_succ_apply']
    rfl

end BipartiteBooleanHypernetwork

/-- Explicit equivalence witnessing that when `l = 1`, `BipartiteBooleanHypernetwork V E k 1`
coincides with `BipartiteBooleanNetwork V E k` (Section 3.2: "In the case where `l = 1`,
`BH = BBN`"). -/
def bhOneEquivBbn (V E : Type*) (k : ℕ) :
    BipartiteBooleanHypernetwork V E k 1 ≃ BipartiteBooleanNetwork V E k where
  toFun BH :=
    { digraph := BH.digraph
      isBipartite := BH.isBipartite
      vInOrder := BH.vInOrder
      eInOrder := BH.eInOrder
      eOutUnique := BH.eOutUnique
      updateV := BH.updateV
      updateE := BH.updateE }
  invFun BBN :=
    { l_pos := le_rfl
      digraph := BBN.digraph
      isBipartite := BBN.isBipartite
      vInOrder := BBN.vInOrder
      eInOrder := BBN.eInOrder
      eOutUnique := BBN.eOutUnique
      updateV := BBN.updateV
      updateE := BBN.updateE }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward field preservation for `bhOneEquivBbn`. -/
@[simp]
lemma bhOneEquivBbn_apply {V E : Type*} (k : ℕ) (BH : BipartiteBooleanHypernetwork V E k 1) :
    bhOneEquivBbn V E k BH =
      { digraph := BH.digraph
        isBipartite := BH.isBipartite
        vInOrder := BH.vInOrder
        eInOrder := BH.eInOrder
        eOutUnique := BH.eOutUnique
        updateV := BH.updateV
        updateE := BH.updateE } :=
  rfl

/-- Inverse field preservation for `bhOneEquivBbn`. -/
@[simp]
lemma bhOneEquivBbn_symm_apply {V E : Type*} (k : ℕ) (BBN : BipartiteBooleanNetwork V E k) :
    (bhOneEquivBbn V E k).symm BBN =
      { l_pos := le_rfl
        digraph := BBN.digraph
        isBipartite := BBN.isBipartite
        vInOrder := BBN.vInOrder
        eInOrder := BBN.eInOrder
        eOutUnique := BBN.eOutUnique
        updateV := BBN.updateV
        updateE := BBN.updateE } :=
  rfl

/-- `bhOneEquivBbn` preserves alternating-step trajectories identically. -/
theorem bhOneEquivBbn_altTrajectory {V E : Type*} {k : ℕ}
    (BH : BipartiteBooleanHypernetwork V E k 1) (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    (bhOneEquivBbn V E k BH).altTrajectory s₀ t = BH.altTrajectory s₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [BipartiteBooleanNetwork.altTrajectory, BipartiteBooleanHypernetwork.altTrajectory,
      ih, BipartiteBooleanNetwork.altStep, BipartiteBooleanHypernetwork.altStep]
    split_ifs <;> rfl

end BipartiteBooleanHypernetworkSection

/-! ### `BN → BBN` Derivation, Trajectory Equivalence, and `BH` Extensions (Section 4) -/

section DerivationAndEquivalence

namespace BooleanNetwork

variable {V : Type*} {k : ℕ}

/-- Directed bipartite graph on `V ⊕ BN.Arc` associated to `BN`: arcs `(p, e)` and `(e, q)`
for each `e = (p, q)` in `BN.Arc`. -/
def toBipartiteDigraph (BN : BooleanNetwork V k) : Digraph (V ⊕ BN.Arc) where
  Adj
    | Sum.inl p, Sum.inr e => p = e.src
    | Sum.inr e, Sum.inl q => q = e.dst
    | _, _ => False

/-- `BN.toBipartiteDigraph` is bipartite between `V` and `BN.Arc`. -/
theorem isBipartite_toBipartiteDigraph (BN : BooleanNetwork V k) :
    IsBipartiteDigraph BN.toBipartiteDigraph := by
  rw [isBipartiteDigraph_iff]
  exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Incoming neighbor ordering at `Sum.inl v` in `BN.toBipartiteDigraph`. -/
def toBipartiteVInOrder (BN : BooleanNetwork V k) (v : V) :
    Fin k ≃ BN.toBipartiteDigraph.inNeighborSet (Sum.inl v) where
  toFun j := ⟨Sum.inr ⟨(BN.inOrder v j).1, v, (BN.inOrder v j).2⟩, rfl⟩
  invFun w := match w with
    | ⟨Sum.inl _, h⟩ => False.elim h
    | ⟨Sum.inr a, h⟩ => (BN.inOrder v).symm ⟨a.src, by
        change v = a.dst at h
        rw [h]
        exact a.adj⟩
  left_inv j := by
    dsimp only
    exact (BN.inOrder v).symm_apply_apply j
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inl _ => exact False.elim hu
    | inr a =>
      change v = a.dst at hu
      ext
      simp only [Equiv.apply_symm_apply, Sum.inr.injEq]
      cases a
      cases hu
      rfl

/-- Incoming neighbor ordering at `Sum.inr e` in `BN.toBipartiteDigraph`. -/
def toBipartiteEInOrder (BN : BooleanNetwork V k) (e : BN.Arc) :
    Fin 1 ≃ BN.toBipartiteDigraph.inNeighborSet (Sum.inr e) where
  toFun _ := ⟨Sum.inl e.src, rfl⟩
  invFun _ := 0
  left_inv j := (Fin.eq_zero j).symm
  right_inv w := by
    rcases w with ⟨u, hu⟩
    cases u with
    | inl p =>
      change p = e.src at hu
      subst hu
      rfl
    | inr _ => exact False.elim hu

/-- The `5`-step construction deriving the isomorphic bipartite Boolean network `BN.toBipartite`
from a Boolean network `BN` (Section 4):
1. `V` becomes the left part `V`, `BN.Arc` becomes the right part `E`;
2. each arc `e = (p, q)` creates bipartite arcs `(p, e)` and `(e, q)`;
3. `V` retains `BN.updateFun`;
4. each `e ∈ E` receives the Boolean identity update rule `x ↦ x 0`. -/
def toBipartite (BN : BooleanNetwork V k) : BipartiteBooleanNetwork V BN.Arc k where
  digraph := BN.toBipartiteDigraph
  isBipartite := BN.isBipartite_toBipartiteDigraph
  vInOrder := BN.toBipartiteVInOrder
  eInOrder := BN.toBipartiteEInOrder
  eOutUnique e := ⟨e.dst, rfl, fun _ h ↦ h⟩
  updateV := BN.updateFun
  updateE _ x := x 0

/-- Vertex update rules of `BN.toBipartite` agree with `BN.updateFun`. -/
@[simp]
lemma toBipartite_updateV (BN : BooleanNetwork V k) :
    BN.toBipartite.updateV = BN.updateFun :=
  rfl

/-- Edge update rules of `BN.toBipartite` are the single-input identity rule `x ↦ x 0`. -/
@[simp]
lemma toBipartite_updateE (BN : BooleanNetwork V k) (e : BN.Arc) (x : Fin 1 → Bool) :
    BN.toBipartite.updateE e x = x 0 :=
  rfl

/-- One full two-step cycle of `BN.toBipartite` reproduces `BN.step` on `V` and copies the
previous `V`-state of `e.src` onto `e`. -/
theorem toBipartite_twoStep (BN : BooleanNetwork V k) (s : (V → Bool) × (BN.Arc → Bool)) :
    BN.toBipartite.twoStep s = (BN.step s.1, fun e ↦ s.1 e.src) := by
  ext1
  · funext v
    rfl
  · funext e
    rfl

/-- **Main Trajectory Equivalence Theorem (Section 4)**: under the alternating update scheme,
for every initial vertex state `sV₀ : V → Bool`, every initial edge-node state `sE₀ : BN.Arc →
Bool`, and every `t : ℕ`, the `V`-projection of `BN.toBipartite` at step `2 * t` equals
`BN.trajectory sV₀ t` (and similarly at step `2 * t + 1`). -/
theorem toBipartite_altTrajectory_two_mul (BN : BooleanNetwork V k)
    (sV₀ : V → Bool) (sE₀ : BN.Arc → Bool) (t : ℕ) :
    (BN.toBipartite.altTrajectory (sV₀, sE₀) (2 * t)).1 = BN.trajectory sV₀ t := by
  rw [BipartiteBooleanNetwork.altTrajectory_two_mul]
  induction t generalizing sV₀ sE₀ with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, toBipartite_twoStep, trajectory_succ]
    have hstep : ((BN.toBipartite.twoStep^[t]) (BN.step sV₀, fun e ↦ sV₀ e.src)).1 =
        BN.trajectory (BN.step sV₀) t :=
      ih (BN.step sV₀) (fun e ↦ sV₀ e.src)
    rw [hstep, trajectory, trajectory, ← Function.iterate_succ_apply]
    exact Function.iterate_succ_apply' BN.step t sV₀

/-- At odd steps `2 * t + 1`, the `V`-projection of `BN.toBipartite` also equals
`BN.trajectory sV₀ t` (since only `E` updates on the `2 * t → 2 * t + 1` transition). -/
theorem toBipartite_altTrajectory_two_mul_add_one (BN : BooleanNetwork V k)
    (sV₀ : V → Bool) (sE₀ : BN.Arc → Bool) (t : ℕ) :
    (BN.toBipartite.altTrajectory (sV₀, sE₀) (2 * t + 1)).1 = BN.trajectory sV₀ t := by
  rw [BipartiteBooleanNetwork.altTrajectory_two_mul_add_one]
  change (BN.toBipartite.twoStep^[t] (sV₀, sE₀)).1 = BN.trajectory sV₀ t
  rw [← BipartiteBooleanNetwork.altTrajectory_two_mul]
  exact BN.toBipartite_altTrajectory_two_mul sV₀ sE₀ t

end BooleanNetwork

namespace BipartiteBooleanHypernetwork

/-- A `BipartiteBooleanHypernetwork V E k l` extends a `BipartiteBooleanNetwork V E k`
(Section 4) if it keeps all arcs of `BBN`, preserves all `V` incoming orderings, preserves all
`E → V` outgoing arcs and `updateV` rules, and preserves each `e`'s original `BBN` input at
slot `0`. -/
def IsExtensionOf {V E : Type*} {k l : ℕ}
    (BH : BipartiteBooleanHypernetwork V E k l) (BBN : BipartiteBooleanNetwork V E k) : Prop :=
  BBN.digraph ≤ BH.digraph ∧
    (∀ v j, (BH.vInOrder v j).1 = (BBN.vInOrder v j).1) ∧
    (∀ e v, BH.digraph.Adj (Sum.inr e) (Sum.inl v) ↔ BBN.digraph.Adj (Sum.inr e) (Sum.inl v)) ∧
    BH.updateV = BBN.updateV ∧
    (∀ e, (BH.eInOrder e ⟨0, BH.l_pos⟩).1 = (BBN.eInOrder e 0).1)

/-- Definitional unfolding of `IsExtensionOf`. -/
lemma isExtensionOf_def {V E : Type*} {k l : ℕ}
    (BH : BipartiteBooleanHypernetwork V E k l) (BBN : BipartiteBooleanNetwork V E k) :
    BH.IsExtensionOf BBN =
      (BBN.digraph ≤ BH.digraph ∧
        (∀ v j, (BH.vInOrder v j).1 = (BBN.vInOrder v j).1) ∧
        (∀ e v, BH.digraph.Adj (Sum.inr e) (Sum.inl v) ↔
          BBN.digraph.Adj (Sum.inr e) (Sum.inl v)) ∧
        BH.updateV = BBN.updateV ∧
        (∀ e, (BH.eInOrder e ⟨0, BH.l_pos⟩).1 = (BBN.eInOrder e 0).1)) :=
  rfl

/-- When `l = 1` and `BH` extends `BBN` while retaining the `BBN` edge update rules, `BH` and
`BBN` produce identical trajectories from any initial state `s₀`. -/
theorem IsExtensionOf.altTrajectory_eq_of_l_one {V E : Type*} {k : ℕ}
    {BH : BipartiteBooleanHypernetwork V E k 1} {BBN : BipartiteBooleanNetwork V E k}
    (hext : BH.IsExtensionOf BBN)
    (hE : ∀ e (x : Fin 1 → Bool), BH.updateE e x = BBN.updateE e x)
    (s₀ : (V → Bool) × (E → Bool)) (t : ℕ) :
    BH.altTrajectory s₀ t = BBN.altTrajectory s₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [altTrajectory, BipartiteBooleanNetwork.altTrajectory, ih,
      altStep, BipartiteBooleanNetwork.altStep]
    split_ifs
    · ext1
      · rfl
      · funext e
        simp only [updateEState, BipartiteBooleanNetwork.updateEState, hE]
        congr 1
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        exact congrArg (BipartiteBooleanNetwork.toCombinedState (BBN.altTrajectory s₀ t))
          (hext.2.2.2.2 e)
    · ext1
      · funext v
        rw [updateVState, BipartiteBooleanNetwork.updateVState, hext.2.2.2.1]
        dsimp only
        congr 1
        funext j
        rw [hext.2.1 v j]
      · rfl

end BipartiteBooleanHypernetwork

end DerivationAndEquivalence

end Papers.arxiv_2408_17388
