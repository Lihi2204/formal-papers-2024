module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Paz, Camilo Rocha, Luis Tobòn, Frank
   Valencia, "Consensus in Models for Opinion Dynamics with Generalized-Bias", arXiv:2409.10809
   (v1), https://arxiv.org/abs/2409.10809. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Order.Basic

/-!
# Definitions for Generalized-Bias Opinion Models

Core definitions for influence graphs, opinion states, opinion models, consensus convergence,
DeGroot updates, generalized-bias updates, update matrices, and the matrix/dynamical-systems
preliminaries from Paz, Rocha, Tobón, and Valencia (`arXiv:2409.10809v1`).

## Main declarations

* `Papers.«arxiv-2409.10809».InfluenceGraph`: weighted directed influence graph `(V, E, I)`.
* `Papers.«arxiv-2409.10809».OpinionState`: opinion vector `V → Set.Icc (0 : ℝ) 1`.
* `Papers.«arxiv-2409.10809».OpinionModel`: tuple `(G, x⁰, μ_G)` and trajectory `state`.
* `Papers.«arxiv-2409.10809».OpinionModel.ConvergesToConsensus`: convergence of a subset of
  agents to a common limit opinion.
* `Papers.«arxiv-2409.10809».InfluenceGraph.IsGeneralizedBiasFactor`: continuity, positivity on
  disagreeing pairs, and non-saturation conditions on bias factors `α_{i,j}`.
* `Papers.«arxiv-2409.10809».InfluenceGraph.generalizedBiasUpdate`: nonlinear generalized-bias
  opinion update map on `OpinionState V`.
* `Papers.«arxiv-2409.10809».InfluenceGraph.updateMatrix`: state-dependent transition matrix
  `A(x)` representing the generalized-bias update.
* `Papers.«arxiv-2409.10809».DiscreteDynamicalSystem`, `IsInvariantSet`, `IsAttractor`,
  `discreteOmegaLimitSet`: dynamical systems definitions from Appendix A.

## Source correspondence

* `model.tex:32-37`: `InfluenceGraph`, `InfluenceGraph.inNeighbors`, `IsStronglyConnected`
* `model.tex:60-78`: `OpinionState`, `OpinionModel`, `OpinionModel.state`
* `model.tex:89-96`: `OpinionModel.ConvergesTo`, `OpinionModel.ConvergesToConsensus`
* `model.tex:102-114`: `InfluenceGraph.normWeight`, `InfluenceGraph.degrootUpdate`
* `model.tex:176-199`: `InfluenceGraph.IsGeneralizedBiasFactor`, `generalizedBiasUpdate`
* `model.tex:228-256`: `InfluenceGraph.updateMatrix`, `OpinionModel.IsGeneralizedBiasModel`
* `prelimapp.tex:11-45`: `adjMatQuiver` (edges `a_{ij} ≠ 0`), `unitEntryQuiver` (literal
  `a_{ij} = 1` of `prelimapp.tex:15`; see `Errata.lean`), `Matrix.rowStochastic`
* `prelimapp.tex:64-160`: `DiscreteDynamicalSystem`, `IsInvariantSet`, `IsAttractor`,
  `discreteOmegaLimitSet`
-/

public section

namespace Papers.arxiv_2409_10809

open Filter Finset Set
open scoped Matrix Topology

/-! ### Influence graphs and normalized weights -/

/-- An influence graph `G = (V, E, I)` on a finite set of agents `V`, with directed edges
`E ⊆ V × V` and edge weights `I : V → V → ℝ` in `[0, 1]` vanishing precisely outside `E`. -/
@[ext]
structure InfluenceGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The set of directed influence edges `(i, j)` meaning agent `i` influences agent `j`. -/
  edges : Finset (V × V)
  /-- The influence weight function `I(i, j) ∈ [0, 1]`. -/
  weight : V → V → ℝ
  /-- All influence weights are nonnegative. -/
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  /-- All influence weights are at most `1`. -/
  weight_le_one : ∀ i j, weight i j ≤ 1
  /-- An edge has weight zero if and only if it does not belong to `edges`. -/
  weight_eq_zero_iff : ∀ i j, weight i j = 0 ↔ (i, j) ∉ edges

namespace InfluenceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : InfluenceGraph V)

/-- Membership in `G.edges` is equivalent to strictly positive influence weight. -/
@[simp]
lemma mem_edges_iff_weight_pos (i j : V) : (i, j) ∈ G.edges ↔ 0 < G.weight i j := by
  constructor
  · intro hij
    exact lt_of_le_of_ne (G.weight_nonneg i j)
      (Ne.symm (mt (G.weight_eq_zero_iff i j).mp (by simp [hij])))
  · intro hpos
    by_contra hnot
    exact (ne_of_gt hpos) ((G.weight_eq_zero_iff i j).mpr hnot)

/-- The inbound neighbors `A_i` of agent `i`: agents `j` with `I(j, i) > 0`. -/
@[expose] def inNeighbors (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ (j, i) ∈ G.edges

lemma mem_inNeighbors_iff (i j : V) : j ∈ G.inNeighbors i ↔ 0 < G.weight j i := by
  simp [inNeighbors]

/-- The quiver induced by positive influence edges `(i, j) ∈ E`. -/
@[expose, instance_reducible]
def toQuiver : Quiver V :=
  ⟨fun i j ↦ PLift ((i, j) ∈ G.edges)⟩

/-- Strong connectivity of an influence graph: every ordered pair of agents is joined by a
directed influence path of positive length. -/
@[expose] def IsStronglyConnected : Prop :=
  @Quiver.IsSStronglyConnected V G.toQuiver

lemma isStronglyConnected_def :
    G.IsStronglyConnected ↔ @Quiver.IsSStronglyConnected V G.toQuiver :=
  Iff.rfl

/-- Every agent in a strongly connected influence graph has at least one inbound influencer. -/
lemma IsStronglyConnected.inNeighbors_nonempty (hG : G.IsStronglyConnected) (i : V) :
    (G.inNeighbors i).Nonempty := by
  let : Quiver V := G.toQuiver
  obtain ⟨p, hp⟩ := hG i i
  cases p with
  | nil => simp at hp
  | @cons b _ _ e =>
    exact ⟨b, by simpa [inNeighbors] using e.down⟩

/-- When there are at least two agents, positive-length strong connectivity agrees with
`Quiver.IsStronglyConnected`. -/
lemma isStronglyConnected_iff_quiver [Nontrivial V] :
    G.IsStronglyConnected ↔ @Quiver.IsStronglyConnected V G.toQuiver := by
  let : Quiver V := G.toQuiver
  constructor
  · exact fun h ↦ Quiver.IsSStronglyConnected.isStronglyConnected V h
  · intro h i j
    rcases ne_or_eq i j with hij | rfl
    · obtain ⟨p⟩ := h i j
      have hlen : p.length ≠ 0 := fun h0 ↦ hij (Quiver.Path.eq_of_length_zero p h0)
      exact ⟨p, Nat.pos_of_ne_zero hlen⟩
    · obtain ⟨k, hki⟩ := exists_ne i
      obtain ⟨p₁⟩ := h i k
      obtain ⟨p₂⟩ := h k i
      have hlen₁ : p₁.length ≠ 0 := fun h0 ↦ hki.symm (Quiver.Path.eq_of_length_zero p₁ h0)
      refine ⟨p₁.comp p₂, ?_⟩
      rw [Quiver.Path.length_comp]
      exact Nat.add_pos_left (Nat.pos_of_ne_zero hlen₁) _

/-- The total inbound influence weight `∑_{k ∈ A_i} I_{k,i}` onto agent `i`. -/
@[expose] def totalInWeight (i : V) : ℝ :=
  ∑ k ∈ G.inNeighbors i, G.weight k i

lemma totalInWeight_def (i : V) :
    G.totalInWeight i = ∑ k ∈ G.inNeighbors i, G.weight k i :=
  rfl

lemma totalInWeight_eq_sum_univ (i : V) : G.totalInWeight i = ∑ k : V, G.weight k i := by
  rw [totalInWeight, ← Finset.sum_subset (Finset.subset_univ _)]
  intro k _ hk
  rw [mem_inNeighbors_iff, not_lt] at hk
  exact le_antisymm hk (G.weight_nonneg k i)

lemma totalInWeight_pos_of_inNeighbors_nonempty {i : V} (hi : (G.inNeighbors i).Nonempty) :
    0 < G.totalInWeight i := by
  rw [totalInWeight]
  exact Finset.sum_pos (fun k hk ↦ (G.mem_inNeighbors_iff i k).mp hk) hi

/-- The normalized influence weight `\overline{I_{j,i}} = I_{j,i} / ∑_{k ∈ A_i} I_{k,i}`. -/
@[expose] noncomputable def normWeight (j i : V) : ℝ :=
  G.weight j i / G.totalInWeight i

lemma normWeight_def (j i : V) : G.normWeight j i = G.weight j i / G.totalInWeight i := rfl

lemma normWeight_nonneg (j i : V) : 0 ≤ G.normWeight j i :=
  div_nonneg (G.weight_nonneg j i)
    (Finset.sum_nonneg fun k _ ↦ G.weight_nonneg k i)

lemma normWeight_pos_iff {i : V} (hi : (G.inNeighbors i).Nonempty) (j : V) :
    0 < G.normWeight j i ↔ j ∈ G.inNeighbors i := by
  rw [normWeight, div_pos_iff_of_pos_right (G.totalInWeight_pos_of_inNeighbors_nonempty hi),
    G.mem_inNeighbors_iff]

lemma sum_normWeight_inNeighbors {i : V} (hi : (G.inNeighbors i).Nonempty) :
    ∑ j ∈ G.inNeighbors i, G.normWeight j i = 1 := by
  simp only [normWeight, ← Finset.sum_div]
  exact div_self (G.totalInWeight_pos_of_inNeighbors_nonempty hi).ne'

private lemma normWeight_eq_zero_of_notMem_inNeighbors {i j : V} (hj : j ∉ G.inNeighbors i) :
    G.normWeight j i = 0 := by
  have h0 : G.weight j i = 0 := by
    rw [G.weight_eq_zero_iff]
    simpa [inNeighbors] using hj
  simp [normWeight, h0]

lemma sum_normWeight_univ {i : V} (hi : (G.inNeighbors i).Nonempty) :
    ∑ j : V, G.normWeight j i = 1 := by
  rw [← G.sum_normWeight_inNeighbors hi, ← Finset.sum_subset (Finset.subset_univ _)]
  intro j _ hj
  exact G.normWeight_eq_zero_of_notMem_inNeighbors hj

lemma normWeight_le_one (j i : V) : G.normWeight j i ≤ 1 := by
  rw [normWeight, div_le_one_iff]
  rcases (G.inNeighbors i).eq_empty_or_nonempty with hemp | hne
  · right
    simp [totalInWeight, hemp]
  · left
    refine ⟨G.totalInWeight_pos_of_inNeighbors_nonempty hne, ?_⟩
    rw [totalInWeight_eq_sum_univ]
    exact Finset.single_le_sum (fun k _ ↦ G.weight_nonneg k i) (Finset.mem_univ j)

end InfluenceGraph

/-! ### Opinion states, opinion models, and consensus -/

/-- An opinion state of agents `V`, assigning each agent a belief value in `[0, 1]`. -/
abbrev OpinionState (V : Type*) : Type _ :=
  V → Set.Icc (0 : ℝ) 1

namespace OpinionState

variable {V : Type*}

/-- View an opinion state as a real-valued vector `V → ℝ`. -/
@[expose] def toVec (x : OpinionState V) : V → ℝ :=
  fun i ↦ (x i : ℝ)

@[simp]
lemma toVec_apply (x : OpinionState V) (i : V) : x.toVec i = (x i : ℝ) := rfl

lemma toVec_nonneg (x : OpinionState V) (i : V) : 0 ≤ x.toVec i :=
  (x i).2.1

lemma toVec_le_one (x : OpinionState V) (i : V) : x.toVec i ≤ 1 :=
  (x i).2.2

lemma continuous_toVec : Continuous (toVec (V := V)) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

/-- Every constant opinion `c ∈ [0, 1]` defines a consensual opinion state. -/
@[expose] def const (V : Type*) (c : Set.Icc (0 : ℝ) 1) : OpinionState V :=
  fun _ ↦ c

@[simp]
lemma const_apply (c : Set.Icc (0 : ℝ) 1) (i : V) : const V c i = c := rfl

end OpinionState

/-- A discrete-time opinion model `M = (G, x⁰, μ_G)` consisting of an influence graph `G`,
an initial opinion state `x⁰`, and a deterministic update map `μ_G`. -/
@[ext]
structure OpinionModel (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The underlying influence graph. -/
  graph : InfluenceGraph V
  /-- The initial opinion state at `t = 0`. -/
  init : OpinionState V
  /-- The deterministic state-transition update function. -/
  update : OpinionState V → OpinionState V

namespace OpinionModel

variable {V : Type*} [Fintype V] [DecidableEq V] (M : OpinionModel V)

/-- The opinion state `x^t = μ_G^[t](x⁰)` at discrete time `t : ℕ`. -/
@[expose] def state (t : ℕ) : OpinionState V :=
  M.update^[t] M.init

@[simp]
lemma state_zero : M.state 0 = M.init := rfl

@[simp]
lemma state_succ (t : ℕ) : M.state (t + 1) = M.update (M.state t) :=
  Function.iterate_succ_apply' M.update t M.init

/-- A subset of agents `B ⊆ V` converges to opinion value `v` if `lim_{t → ∞} x^t_i = v`
for every `i ∈ B`. -/
@[expose] def ConvergesTo (B : Set V) (v : ℝ) : Prop :=
  ∀ i ∈ B, Tendsto (fun t ↦ (M.state t i : ℝ)) atTop (𝓝 v)

/-- A subset of agents `B ⊆ V` converges to consensus if it converges to some value `v`. -/
@[expose] def ConvergesToConsensus (B : Set V) : Prop :=
  ∃ v : ℝ, M.ConvergesTo B v

lemma convergesToConsensus_def (B : Set V) :
    M.ConvergesToConsensus B ↔ ∃ v : ℝ, ∀ i ∈ B, Tendsto (fun t ↦ (M.state t i : ℝ)) atTop (𝓝 v) :=
  Iff.rfl

end OpinionModel

/-! ### DeGroot and generalized-bias update functions -/

namespace InfluenceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : InfluenceGraph V)

/-- Auxiliary real-valued expression for the DeGroot update of agent `i`. -/
@[expose] noncomputable def degrootCoord (x : OpinionState V) (i : V) : ℝ :=
  (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * ((x j : ℝ) - (x i : ℝ))

lemma degrootCoord_eq_sum_univ (x : OpinionState V) (i : V) :
    G.degrootCoord x i =
      (x i : ℝ) + ∑ j : V, G.normWeight j i * ((x j : ℝ) - (x i : ℝ)) := by
  rw [degrootCoord, ← Finset.sum_subset (Finset.subset_univ _)]
  intro j _ hj
  simp [G.normWeight_eq_zero_of_notMem_inNeighbors hj]

lemma degrootCoord_mem_Icc (x : OpinionState V) (i : V) :
    G.degrootCoord x i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (G.inNeighbors i).eq_empty_or_nonempty with hemp | hne
  · simp [degrootCoord, hemp]
  · have hsum : G.degrootCoord x i = ∑ j ∈ G.inNeighbors i, G.normWeight j i * (x j : ℝ) := by
      simp only [degrootCoord, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        G.sum_normWeight_inNeighbors hne, one_mul]
      ring
    rw [hsum]
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.normWeight_nonneg j i) (x j).2.1, ?_⟩
    calc
      ∑ j ∈ G.inNeighbors i, G.normWeight j i * (x j : ℝ)
        ≤ ∑ j ∈ G.inNeighbors i, G.normWeight j i * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (x j).2.2 (G.normWeight_nonneg j i)
      _ = 1 := by simp [G.sum_normWeight_inNeighbors hne]

/-- The standard DeGroot opinion update function
`μ_G(x)_i = x_i + ∑_{j ∈ A_i} \overline{I_{j,i}}(x_j - x_i)`. -/
@[expose] noncomputable def degrootUpdate (x : OpinionState V) : OpinionState V :=
  fun i ↦ ⟨G.degrootCoord x i, G.degrootCoord_mem_Icc x i⟩

@[simp]
lemma degrootUpdate_apply (x : OpinionState V) (i : V) :
    (G.degrootUpdate x i : ℝ) =
      (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * ((x j : ℝ) - (x i : ℝ)) :=
  rfl

/-- Conditions defining a family of generalized bias factors `α_{i,j} : [0, 1]^V → [0, 1]`. -/
structure IsGeneralizedBiasFactor (α : V → V → OpinionState V → ℝ) : Prop where
  /-- Each bias factor `α_{i,j}` is continuous on `[0, 1]^V`. -/
  continuous : ∀ i j, Continuous (α i j)
  /-- Each bias factor takes values in `[0, 1]`. -/
  mem_Icc : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1
  /-- Disagreeing agents carry strictly positive bias weight. -/
  pos_of_ne : ∀ i j x, (x i : ℝ) ≠ (x j : ℝ) → 0 < α i j x
  /-- Every agent retains some non-saturated neighbor `j ∈ A_i` with `α_{i,j}(x) < 1`. -/
  exists_lt_one : ∀ i x, ∃ j ∈ G.inNeighbors i, α i j x < 1

/-- Real-valued coordinate formula for the generalized-bias update. -/
@[expose] noncomputable def generalizedBiasCoord (α : V → V → OpinionState V → ℝ)
    (x : OpinionState V) (i : V) : ℝ :=
  (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x * ((x j : ℝ) - (x i : ℝ))

lemma generalizedBiasCoord_eq_sum_univ (α : V → V → OpinionState V → ℝ) (x : OpinionState V)
    (i : V) :
    G.generalizedBiasCoord α x i =
      (x i : ℝ) + ∑ j : V, G.normWeight j i * α i j x * ((x j : ℝ) - (x i : ℝ)) := by
  rw [generalizedBiasCoord, ← Finset.sum_subset (Finset.subset_univ _)]
  intro j _ hj
  simp [G.normWeight_eq_zero_of_notMem_inNeighbors hj]

lemma generalizedBiasCoord_mem_Icc {α : V → V → OpinionState V → ℝ}
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1) (x : OpinionState V) (i : V) :
    G.generalizedBiasCoord α x i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (G.inNeighbors i).eq_empty_or_nonempty with hemp | hne
  · simp [generalizedBiasCoord, hemp]
  · have hsum_le : ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x ≤ 1 := by
      calc
        ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x
          ≤ ∑ j ∈ G.inNeighbors i, G.normWeight j i * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hα i j x).2 (G.normWeight_nonneg j i)
        _ = 1 := by simp [G.sum_normWeight_inNeighbors hne]
    have hsum_nonneg : 0 ≤ ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.normWeight_nonneg j i) (hα i j x).1
    have hconvex :
        G.generalizedBiasCoord α x i =
          (1 - ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x) * (x i : ℝ) +
            ∑ j ∈ G.inNeighbors i, (G.normWeight j i * α i j x) * (x j : ℝ) := by
      simp only [generalizedBiasCoord, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hconvex]
    constructor
    · refine add_nonneg (mul_nonneg (sub_nonneg.mpr hsum_le) (x i).2.1) ?_
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (G.normWeight_nonneg j i) (hα i j x).1) (x j).2.1
    · calc
        (1 - ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x) * (x i : ℝ) +
            ∑ j ∈ G.inNeighbors i, (G.normWeight j i * α i j x) * (x j : ℝ)
          ≤ (1 - ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x) * 1 +
              ∑ j ∈ G.inNeighbors i, (G.normWeight j i * α i j x) * 1 := by
            refine add_le_add (mul_le_mul_of_nonneg_left (x i).2.2 (sub_nonneg.mpr hsum_le)) ?_
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (x j).2.2
              (mul_nonneg (G.normWeight_nonneg j i) (hα i j x).1)
        _ = 1 := by simp only [mul_one]; ring

/-- The generalized-bias opinion update function `μ_G : [0, 1]^V → [0, 1]^V`. -/
@[expose] noncomputable def generalizedBiasUpdate (α : V → V → OpinionState V → ℝ)
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1) (x : OpinionState V) : OpinionState V :=
  fun i ↦ ⟨G.generalizedBiasCoord α x i, G.generalizedBiasCoord_mem_Icc hα x i⟩

@[simp]
lemma generalizedBiasUpdate_apply (α : V → V → OpinionState V → ℝ)
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1) (x : OpinionState V) (i : V) :
    (G.generalizedBiasUpdate α hα x i : ℝ) =
      (x i : ℝ) + ∑ j ∈ G.inNeighbors i, G.normWeight j i * α i j x * ((x j : ℝ) - (x i : ℝ)) :=
  rfl

/-- The state-dependent update matrix `A(x) ∈ ℝ^{V × V}` associated to bias factors `α`. -/
@[expose] noncomputable def updateMatrix (α : V → V → OpinionState V → ℝ) (x : OpinionState V) :
    Matrix V V ℝ :=
  fun i j ↦
    if i = j then
      1 - ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * α i k x
    else
      G.normWeight j i * α i j x

lemma updateMatrix_diag (α : V → V → OpinionState V → ℝ) (x : OpinionState V) (i : V) :
    G.updateMatrix α x i i =
      1 - ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * α i k x := by
  simp [updateMatrix]

lemma updateMatrix_diag_of_weight_eq_zero (α : V → V → OpinionState V → ℝ) (x : OpinionState V)
    {i : V} (hi : G.weight i i = 0) :
    G.updateMatrix α x i i = 1 - ∑ k ∈ G.inNeighbors i, G.normWeight k i * α i k x := by
  have hnotmem : i ∉ G.inNeighbors i := by
    rw [mem_inNeighbors_iff]
    linarith
  simp [updateMatrix, Finset.erase_eq_of_notMem hnotmem]

lemma updateMatrix_offDiag (α : V → V → OpinionState V → ℝ) (x : OpinionState V) {i j : V}
    (hij : i ≠ j) :
    G.updateMatrix α x i j = G.normWeight j i * α i j x := by
  simp [updateMatrix, hij]

/-- Vectorial representation `μ_G(x) = A(x) x` of the generalized-bias update. -/
theorem generalizedBiasUpdate_eq_mulVec (α : V → V → OpinionState V → ℝ)
    (hα : ∀ i j x, α i j x ∈ Set.Icc (0 : ℝ) 1) (x : OpinionState V) (i : V) :
    (G.generalizedBiasUpdate α hα x i : ℝ) = (G.updateMatrix α x *ᵥ x.toVec) i := by
  change G.generalizedBiasCoord α x i = (G.updateMatrix α x *ᵥ x.toVec) i
  rw [generalizedBiasCoord_eq_sum_univ, Matrix.mulVec, dotProduct]
  have hsplit :
      ∑ j : V, G.updateMatrix α x i j * x.toVec j =
        G.updateMatrix α x i i * (x i : ℝ) +
          ∑ j ∈ Finset.univ.erase i, G.updateMatrix α x i j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rfl
  rw [hsplit, updateMatrix_diag]
  have herase :
      ∑ j ∈ Finset.univ.erase i, G.updateMatrix α x i j * (x j : ℝ) =
        ∑ j ∈ Finset.univ.erase i, G.normWeight j i * α i j x * (x j : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [updateMatrix_offDiag _ _ _ (Finset.ne_of_mem_erase hj).symm]
  rw [herase]
  have hdiag_in :
      ∑ k ∈ (G.inNeighbors i).erase i, G.normWeight k i * α i k x =
        ∑ k ∈ Finset.univ.erase i, G.normWeight k i * α i k x := by
    rw [← Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _))]
    intro k hk hnotmem
    have h0 : G.weight k i = 0 := by
      rw [G.weight_eq_zero_iff]
      have hk_ne : k ≠ i := Finset.ne_of_mem_erase hk
      simpa [inNeighbors, hk_ne] using hnotmem
    simp [normWeight, h0]
  rw [hdiag_in, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [sub_self, mul_zero, zero_add, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end InfluenceGraph

/-- An opinion model `M = (G, x⁰, μ_G)` is a generalized-bias model if `μ_G` arises from
a family of generalized bias factors `α`. -/
@[expose] def OpinionModel.IsGeneralizedBiasModel {V : Type*} [Fintype V] [DecidableEq V]
    (M : OpinionModel V) : Prop :=
  ∃ (α : V → V → OpinionState V → ℝ) (hα : M.graph.IsGeneralizedBiasFactor α),
    M.update = M.graph.generalizedBiasUpdate α hα.mem_Icc

/-! ### Appendix A definitions: matrix graphs and discrete dynamical systems -/

/-- The standard directed graph associated to a matrix `A` with edges `{(i, j) | A_{i,j} ≠ 0}`. -/
@[expose, instance_reducible]
def adjMatQuiver {V R : Type*} [Zero R] (A : Matrix V V R) : Quiver V :=
  ⟨fun i j ↦ PLift (A i j ≠ 0)⟩

/-- The literal quiver of `prelimapp.tex:15` with edges `{(i, j) | A_{i,j} = 1}`. -/
@[expose, instance_reducible]
def unitEntryQuiver {V R : Type*} [One R] (A : Matrix V V R) : Quiver V :=
  ⟨fun i j ↦ PLift (A i j = 1)⟩

/-- A discrete-time dynamical system `(S, ϕ)` indexed by an additive monoid `T`. -/
structure DiscreteDynamicalSystem (S T : Type*) [AddZero T] where
  /-- The evolution family `ϕ_t : S → S`. -/
  evol : T → S → S
  /-- Identity at `t = 0`. -/
  evol_zero : ∀ x, evol 0 x = x
  /-- Semigroup composition law `ϕ_s (ϕ_t x) = ϕ_{s + t} x`. -/
  evol_add : ∀ s t x, evol s (evol t x) = evol (s + t) x

/-- Forward invariance of a subset `Λ ⊆ S` under a discrete dynamical system. -/
@[expose] def IsInvariantSet {S T : Type*} [AddZero T] (sys : DiscreteDynamicalSystem S T)
    (Λ : Set S) : Prop :=
  ∀ x ∈ Λ, ∀ t : T, sys.evol t x ∈ Λ

/-- Definition of an attractor set `U ⊆ S` from `prelimapp.tex:135-146`. -/
@[expose] def IsAttractor {S : Type*} [PseudoMetricSpace S] (sys : DiscreteDynamicalSystem S ℕ)
    (U : Set S) : Prop :=
  IsInvariantSet sys U ∧ ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (sys.evol n x) U) atTop (𝓝 0)

/-- The `ω`-limit set of `x` defined via strictly increasing subsequences (`prelimapp.tex:157`). -/
@[expose] def discreteOmegaLimitSet {S : Type*} [TopologicalSpace S]
    (sys : DiscreteDynamicalSystem S ℕ) (x : S) : Set S :=
  {y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ sys.evol (φ k) x) atTop (𝓝 y)}

end Papers.arxiv_2409_10809
