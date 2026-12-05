module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei
   Wei, Yan-Ru Wang, Ze-Jin Xu, Wei-Kun Chen, Yu-Hong Dai, "Distributed Recursion Revisited",
   arXiv:2411.09554, https://arxiv.org/abs/2411.09554. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_09554/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Combinatorics.Network.Acyclic

/-!
# Standard Pooling Network

This module formalizes the tripartite directed acyclic network structure, parameter bundle,
arc-indexed flow variables, nodewise flow totals, and objective function of the standard pooling
problem (P-formulation), following the convention of Gupte et al. (2017) as formulated by Zhang
et al. (`arXiv:2411.09554`).

A standard pooling network partitions its vertices into input nodes `I`, pool nodes `L`, and
output nodes `J` (`Vertex I L J`), with candidate directed arcs in
`(I × L) ∪ (I × J) ∪ (L × J)` (`CandidateArc I L J`). Since every candidate arc strictly
increases the vertex height (`0 < 1 < 2`), every arrow assignment on active arcs is automatically
acyclic (`Network.toAssignment_isAcyclic`).

## Main declarations

* `Vertex`, `vertexEquiv`, and `Vertex.height`: the tripartite vertex type
  `I ⊔ L ⊔ J` with height `0`, `1`, `2`.
* `CandidateArc`, `candidateArcEquiv`, `CandidateArc.src`, and
  `CandidateArc.dst`: the candidate arc families `(I × L) ⊕ (I × J) ⊕ (L × J)` and
  strict height monotonicity `CandidateArc.src_height_lt_dst_height`.
* `Network` and `Network.IsWellPosed`: the pooling network parameter structure and its
  well-posedness predicate.
* `Network.Arc`, `Network.Hom`, `Network.toAssignment`, and
  `Network.toAssignment_isAcyclic`: active arcs, simple quiver arrow family, embedding into
  `TauCeti.Assignment`, and unconditional acyclicity.
* `Network.flowIL`, `Network.flowIJ`, `Network.flowLJ`,
  `Network.inputOutflow`, `Network.poolInflow`, `Network.poolOutflow`,
  `Network.outputInflow`, and `Network.objective`: flow accessors, nodewise flow
  sums, objective, linearity/calculus APIs, and `TauCeti` excess and conservation bridges.

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_problem-arXiv.tex`):
* Section 2.1: tripartite network `G = (N, A)` with
  `A ⊆ (I × L) ∪ (I × J) ∪ (L × J)`, node and arc capacities, arc weights, and attribute bounds.
* Problem (P) and flow conservation:
  objective `Network.objective`, pool conservation `poolInflow` / `poolOutflow`, and
  nodewise capacity sums `inputOutflow`, `poolOutflow`, `outputInflow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset

/-! ### Tripartite vertices and candidate arcs -/

/-- A vertex of a standard pooling network, partitioned into input nodes `I`, pool nodes `L`, and
output nodes `J`. -/
inductive Vertex (I L J : Type*) where
  /-- An input (raw material) node. -/
  | input : I → Vertex I L J
  /-- A pool (blending) node. -/
  | pool : L → Vertex I L J
  /-- An output (product) node. -/
  | output : J → Vertex I L J
  deriving DecidableEq

/-- Canonical equivalence identifying `Vertex I L J` with `I ⊕ L ⊕ J`. -/
def vertexEquiv (I L J : Type*) : Vertex I L J ≃ I ⊕ L ⊕ J where
  toFun
    | .input i => Sum.inl i
    | .pool l => Sum.inr (Sum.inl l)
    | .output j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl i => .input i
    | Sum.inr (Sum.inl l) => .pool l
    | Sum.inr (Sum.inr j) => .output j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with i | (l | j) <;> rfl

@[simp] theorem vertexEquiv_input (I L J : Type*) (i : I) :
    vertexEquiv I L J (.input i) = Sum.inl i := rfl
@[simp] theorem vertexEquiv_pool (I L J : Type*) (l : L) :
    vertexEquiv I L J (.pool l) = Sum.inr (Sum.inl l) := rfl
@[simp] theorem vertexEquiv_output (I L J : Type*) (j : J) :
    vertexEquiv I L J (.output j) = Sum.inr (Sum.inr j) := rfl
@[simp] theorem vertexEquiv_symm_inl (I L J : Type*) (i : I) :
    (vertexEquiv I L J).symm (Sum.inl i) = .input i := rfl
@[simp] theorem vertexEquiv_symm_inr_inl (I L J : Type*) (l : L) :
    (vertexEquiv I L J).symm (Sum.inr (Sum.inl l)) = .pool l := rfl
@[simp] theorem vertexEquiv_symm_inr_inr (I L J : Type*) (j : J) :
    (vertexEquiv I L J).symm (Sum.inr (Sum.inr j)) = .output j := rfl

namespace Vertex

/-- Finite enumeration of vertices induced by `vertexEquiv`. -/
instance instFintype (I L J : Type*) [Fintype I] [Fintype L] [Fintype J] :
    Fintype (Vertex I L J) :=
  Fintype.ofEquiv (I ⊕ L ⊕ J) (vertexEquiv I L J).symm

/-- Layer height of a vertex: `0` for inputs, `1` for pools, and `2` for outputs. -/
def height {I L J : Type*} : Vertex I L J → Fin 3
  | .input _ => 0
  | .pool _ => 1
  | .output _ => 2

@[simp, grind =] theorem height_input {I L J : Type*} (i : I) :
    (input i : Vertex I L J).height = 0 := rfl
@[simp, grind =] theorem height_pool {I L J : Type*} (l : L) :
    (pool l : Vertex I L J).height = 1 := rfl
@[simp, grind =] theorem height_output {I L J : Type*} (j : J) :
    (output j : Vertex I L J).height = 2 := rfl

end Vertex

/-- Splitting a finite sum over `Vertex I L J` into sums over `I`, `L`, and `J`. -/
theorem sum_vertex {I L J M : Type*} [Fintype I] [Fintype L] [Fintype J] [AddCommMonoid M]
    (f : Vertex I L J → M) :
    ∑ v : Vertex I L J, f v =
      ∑ i : I, f (.input i) + ∑ l : L, f (.pool l) + ∑ j : J, f (.output j) := by
  rw [← Equiv.sum_comp (vertexEquiv I L J).symm f]
  simp [Fintype.sum_sum_type, add_assoc]

/-- A candidate directed arc in a standard pooling network, belonging to
`(I × L) ∪ (I × J) ∪ (L × J)`. -/
inductive CandidateArc (I L J : Type*) where
  /-- An arc from an input node to a pool node. -/
  | inToPool : I → L → CandidateArc I L J
  /-- An arc from an input node to an output node. -/
  | inToOut : I → J → CandidateArc I L J
  /-- An arc from a pool node to an output node. -/
  | poolToOut : L → J → CandidateArc I L J
  deriving DecidableEq

/-- Canonical equivalence identifying `CandidateArc I L J` with `(I × L) ⊕ (I × J) ⊕ (L × J)`. -/
def candidateArcEquiv (I L J : Type*) :
    CandidateArc I L J ≃ (I × L) ⊕ (I × J) ⊕ (L × J) where
  toFun
    | .inToPool i l => Sum.inl (i, l)
    | .inToOut i j => Sum.inr (Sum.inl (i, j))
    | .poolToOut l j => Sum.inr (Sum.inr (l, j))
  invFun
    | Sum.inl (i, l) => .inToPool i l
    | Sum.inr (Sum.inl (i, j)) => .inToOut i j
    | Sum.inr (Sum.inr (l, j)) => .poolToOut l j
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with ⟨i, l⟩ | (⟨i, j⟩ | ⟨l, j⟩) <;> rfl

@[simp] theorem candidateArcEquiv_inToPool (I L J : Type*) (i : I) (l : L) :
    candidateArcEquiv I L J (.inToPool i l) = Sum.inl (i, l) := rfl
@[simp] theorem candidateArcEquiv_inToOut (I L J : Type*) (i : I) (j : J) :
    candidateArcEquiv I L J (.inToOut i j) = Sum.inr (Sum.inl (i, j)) := rfl
@[simp] theorem candidateArcEquiv_poolToOut (I L J : Type*) (l : L) (j : J) :
    candidateArcEquiv I L J (.poolToOut l j) = Sum.inr (Sum.inr (l, j)) := rfl
@[simp] theorem candidateArcEquiv_symm_inl (I L J : Type*) (p : I × L) :
    (candidateArcEquiv I L J).symm (Sum.inl p) = .inToPool p.1 p.2 := rfl
@[simp] theorem candidateArcEquiv_symm_inr_inl (I L J : Type*) (p : I × J) :
    (candidateArcEquiv I L J).symm (Sum.inr (Sum.inl p)) = .inToOut p.1 p.2 := rfl
@[simp] theorem candidateArcEquiv_symm_inr_inr (I L J : Type*) (p : L × J) :
    (candidateArcEquiv I L J).symm (Sum.inr (Sum.inr p)) = .poolToOut p.1 p.2 := rfl

namespace CandidateArc

/-- Finite enumeration of candidate arcs induced by `candidateArcEquiv`. -/
instance instFintype (I L J : Type*) [Fintype I] [Fintype L] [Fintype J] :
    Fintype (CandidateArc I L J) :=
  Fintype.ofEquiv ((I × L) ⊕ (I × J) ⊕ (L × J)) (candidateArcEquiv I L J).symm

/-- Source vertex of a candidate arc. -/
def src {I L J : Type*} : CandidateArc I L J → Vertex I L J
  | .inToPool i _ => .input i
  | .inToOut i _ => .input i
  | .poolToOut l _ => .pool l

/-- Target vertex of a candidate arc. -/
def dst {I L J : Type*} : CandidateArc I L J → Vertex I L J
  | .inToPool _ l => .pool l
  | .inToOut _ j => .output j
  | .poolToOut _ j => .output j

@[simp, grind =] theorem src_inToPool {I L J : Type*} (i : I) (l : L) :
    (inToPool i l : CandidateArc I L J).src = .input i := rfl
@[simp, grind =] theorem src_inToOut {I L J : Type*} (i : I) (j : J) :
    (inToOut i j : CandidateArc I L J).src = .input i := rfl
@[simp, grind =] theorem src_poolToOut {I L J : Type*} (l : L) (j : J) :
    (poolToOut l j : CandidateArc I L J).src = .pool l := rfl
@[simp, grind =] theorem dst_inToPool {I L J : Type*} (i : I) (l : L) :
    (inToPool i l : CandidateArc I L J).dst = .pool l := rfl
@[simp, grind =] theorem dst_inToOut {I L J : Type*} (i : I) (j : J) :
    (inToOut i j : CandidateArc I L J).dst = .output j := rfl
@[simp, grind =] theorem dst_poolToOut {I L J : Type*} (l : L) (j : J) :
    (poolToOut l j : CandidateArc I L J).dst = .output j := rfl

/-- Every candidate arc strictly increases vertex height. -/
theorem src_height_lt_dst_height {I L J : Type*} (a : CandidateArc I L J) :
    a.src.height < a.dst.height := by
  cases a <;> simp [Fin.lt_def]

/-- No candidate arc has identical source and target vertices. -/
theorem src_ne_dst {I L J : Type*} (a : CandidateArc I L J) : a.src ≠ a.dst :=
  fun h ↦ absurd (h ▸ a.src_height_lt_dst_height) (lt_irrefl _)

/-- Candidate arcs are uniquely determined by their source and target vertices. -/
theorem ext_src_dst {I L J : Type*} {a b : CandidateArc I L J}
    (hs : a.src = b.src) (hd : a.dst = b.dst) : a = b := by
  cases a <;> cases b <;> simp_all

end CandidateArc

/-- Splitting a finite sum over `CandidateArc I L J` into sums over the three arc families. -/
theorem sum_candidateArc {I L J M : Type*} [Fintype I] [Fintype L] [Fintype J] [AddCommMonoid M]
    (f : CandidateArc I L J → M) :
    ∑ a : CandidateArc I L J, f a =
      ∑ i : I, ∑ l : L, f (.inToPool i l) +
        ∑ i : I, ∑ j : J, f (.inToOut i j) +
        ∑ l : L, ∑ j : J, f (.poolToOut l j) := by
  rw [← Equiv.sum_comp (candidateArcEquiv I L J).symm f]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

/-! ### Standard pooling network structure and well-posedness -/

/-- Parameter bundle for a standard pooling network on input nodes `I`, pool nodes `L`, output
nodes `J`, and attribute indices `K`. -/
@[ext]
structure Network (I L J K : Type*) where
  /-- Active directed arcs `A ⊆ (I × L) ∪ (I × J) ∪ (L × J)`. -/
  arcs : Finset (CandidateArc I L J)
  /-- Node capacities `u_t` (raw material supply at inputs, processing capacity at pools, and
  maximum product demand at outputs). -/
  nodeCap : Vertex I L J → ℝ
  /-- Maximum flow capacity `u_{ij}` on each candidate arc. -/
  arcCap : CandidateArc I L J → ℝ
  /-- Unit flow weight `w_{ij}` on each candidate arc. -/
  arcWeight : CandidateArc I L J → ℝ
  /-- Known attribute quality `λ_{ik}` at input node `i` for attribute `k`. -/
  inputQuality : I → K → ℝ
  /-- Minimum required attribute quality `λ^{\min}_{jk}` at output node `j` for attribute `k`. -/
  outputMinQuality : J → K → ℝ
  /-- Maximum allowed attribute quality `λ^{\max}_{jk}` at output node `j` for attribute `k`. -/
  outputMaxQuality : J → K → ℝ

namespace Network

section Basic

variable {I L J K : Type*} (N : Network I L J K)

/-- A pooling network is *well-posed* when all node capacities and active arc capacities are
nonnegative, and every output attribute's lower bound does not exceed its upper bound. -/
def IsWellPosed : Prop :=
  (∀ t, 0 ≤ N.nodeCap t) ∧ (∀ a ∈ N.arcs, 0 ≤ N.arcCap a) ∧
    (∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k)

theorem isWellPosed_def : N.IsWellPosed =
    ((∀ t, 0 ≤ N.nodeCap t) ∧ (∀ a ∈ N.arcs, 0 ≤ N.arcCap a) ∧
      (∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k)) := rfl

theorem isWellPosed_iff : N.IsWellPosed ↔
    (∀ t, 0 ≤ N.nodeCap t) ∧ (∀ a ∈ N.arcs, 0 ≤ N.arcCap a) ∧
      (∀ j k, N.outputMinQuality j k ≤ N.outputMaxQuality j k) := Iff.rfl

/-- Node capacities in a well-posed network are nonnegative. -/
theorem IsWellPosed.nodeCap_nonneg {N : Network I L J K} (h : N.IsWellPosed) (t : Vertex I L J) :
    0 ≤ N.nodeCap t := h.1 t

/-- Active arc capacities in a well-posed network are nonnegative. -/
theorem IsWellPosed.arcCap_nonneg {N : Network I L J K} (h : N.IsWellPosed)
    {a : CandidateArc I L J} (ha : a ∈ N.arcs) : 0 ≤ N.arcCap a := h.2.1 a ha

/-- Output minimum attribute bounds do not exceed maximum bounds in a well-posed network. -/
theorem IsWellPosed.outputMinQuality_le_outputMaxQuality {N : Network I L J K}
    (h : N.IsWellPosed) (j : J) (k : K) :
    N.outputMinQuality j k ≤ N.outputMaxQuality j k := h.2.2 j k

/-! ### Active arcs, arrow family, and acyclicity -/

/-- The subtype of active directed arcs in `N`. -/
abbrev Arc := { a : CandidateArc I L J // a ∈ N.arcs }

/-- The arrow family on `Vertex I L J` induced by the active arcs of `N`. -/
abbrev Hom (u v : Vertex I L J) := { a : N.Arc // a.1.src = u ∧ a.1.dst = v }

/-- Finite enumeration of active arcs induced by `N.arcs`. -/
instance instFintypeArc : Fintype N.Arc := inferInstanceAs (Fintype { a // a ∈ N.arcs })

/-- Finite enumeration of arrows from `u` to `v` in `N`. -/
instance instFintypeHom [DecidableEq I] [DecidableEq L] [DecidableEq J] (u v : Vertex I L J) :
    Fintype (N.Hom u v) :=
  Subtype.fintype (fun a : N.Arc ↦ a.1.src = u ∧ a.1.dst = v)

/-- Every pair of vertices has at most one active arc between them. -/
instance instSubsingletonHom (u v : Vertex I L J) : Subsingleton (N.Hom u v) :=
  ⟨fun a b ↦ Subtype.ext (Subtype.ext (CandidateArc.ext_src_dst
    (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm)))⟩

/-- No active arc runs from a vertex whose height is at least the target's height. -/
theorem isEmpty_hom_of_le_height {u v : Vertex I L J} (h : v.height ≤ u.height) :
    IsEmpty (N.Hom u v) :=
  ⟨fun e ↦ not_lt_of_ge h (by simpa [e.2.1, e.2.2] using e.1.1.src_height_lt_dst_height)⟩

/-- No active arc forms a self-loop. -/
instance instIsEmptyHomSelf (v : Vertex I L J) : IsEmpty (N.Hom v v) :=
  N.isEmpty_hom_of_le_height le_rfl

/-- No active arc leaves an output node. -/
theorem isEmpty_hom_output_left (j : J) (v : Vertex I L J) : IsEmpty (N.Hom (.output j) v) :=
  N.isEmpty_hom_of_le_height (by cases v <;> simp [Fin.le_def])

/-- No active arc enters an input node. -/
theorem isEmpty_hom_input_right (u : Vertex I L J) (i : I) : IsEmpty (N.Hom u (.input i)) :=
  N.isEmpty_hom_of_le_height (by cases u <;> simp)

/-- No active arc connects two pool nodes. -/
theorem isEmpty_hom_pool_pool (l₁ l₂ : L) : IsEmpty (N.Hom (.pool l₁) (.pool l₂)) :=
  N.isEmpty_hom_of_le_height le_rfl

/-- View an arc-indexed flow vector `y : N.Arc → ℝ` as a `TauCeti.Assignment` on `N.Hom`. -/
def toAssignment (y : N.Arc → ℝ) : TauCeti.Assignment N.Hom ℝ := fun _ _ e ↦ y e.1

theorem toAssignment_def (y : N.Arc → ℝ) : N.toAssignment y = fun _ _ e ↦ y e.1 := rfl
@[simp, grind =] theorem toAssignment_apply (y : N.Arc → ℝ) {u v : Vertex I L J}
    (e : N.Hom u v) : N.toAssignment y e = y e.1 := rfl
@[simp, grind =] theorem toAssignment_zero : N.toAssignment (0 : N.Arc → ℝ) = 0 := rfl
@[simp, grind =] theorem toAssignment_add (y₁ y₂ : N.Arc → ℝ) :
    N.toAssignment (y₁ + y₂) = N.toAssignment y₁ + N.toAssignment y₂ := rfl
@[simp, grind =] theorem toAssignment_neg (y : N.Arc → ℝ) :
    N.toAssignment (-y) = -N.toAssignment y := rfl
@[simp, grind =] theorem toAssignment_sub (y₁ y₂ : N.Arc → ℝ) :
    N.toAssignment (y₁ - y₂) = N.toAssignment y₁ - N.toAssignment y₂ := rfl
@[simp, grind =] theorem toAssignment_smul (c : ℝ) (y : N.Arc → ℝ) :
    N.toAssignment (c • y) = c • N.toAssignment y := rfl
theorem toAssignment_smul_apply (c : ℝ) (y : N.Arc → ℝ) {u v : Vertex I L J} (e : N.Hom u v) :
    N.toAssignment (c • y) e = c * N.toAssignment y e := rfl

/-- Nonnegativity of `N.toAssignment y` is equivalent to nonnegativity of `y`. -/
theorem toAssignment_nonneg_iff (y : N.Arc → ℝ) : 0 ≤ N.toAssignment y ↔ 0 ≤ y :=
  ⟨fun h e ↦ h e.1.src e.1.dst ⟨e, rfl, rfl⟩, fun h _ _ e ↦ h e.1⟩

/-- A nonnegative flow vector induces a nonnegative `TauCeti.Assignment`. -/
theorem toAssignment_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) : 0 ≤ N.toAssignment y :=
  (N.toAssignment_nonneg_iff y).2 hy

/-- Any non-empty directed walk along active arcs strictly increases vertex height. -/
theorem hom_transGen_height_lt {u v : Vertex I L J}
    (h : Relation.TransGen (fun x z ↦ Nonempty (N.Hom x z)) u v) : u.height < v.height := by
  induction h with
  | single he => obtain ⟨e⟩ := he; simpa [e.2.1, e.2.2] using e.1.1.src_height_lt_dst_height
  | tail _ he ih =>
    obtain ⟨e⟩ := he
    exact lt_trans ih (by simpa [e.2.1, e.2.2] using e.1.1.src_height_lt_dst_height)

/-- Every flow assignment on a standard pooling network is acyclic, regardless of sign. -/
theorem toAssignment_isAcyclic (y : N.Arc → ℝ) : (N.toAssignment y).IsAcyclic := by
  rw [TauCeti.Assignment.isAcyclic_iff_forall_not_transGen]
  exact fun v hv ↦ lt_irrefl v.height
    (N.hom_transGen_height_lt (Relation.TransGen.mono (fun _ _ ⟨e, _⟩ ↦ ⟨e⟩) _ _ hv))

/-- Every path-cycle decomposition of a flow on a standard pooling network has no cycles. -/
theorem toAssignment_cycles_eq_nil [Fintype I] [Fintype L] [Fintype J]
    [∀ u v, Fintype (N.Hom u v)] (y : N.Arc → ℝ)
    (D : TauCeti.PathCycleDecomposition (N.toAssignment y)) : D.cycles = [] :=
  D.cycles_eq_nil_of_isAcyclic (N.toAssignment_isAcyclic y)

/-- Every path-cycle decomposition of a flow on a standard pooling network has path assignment
equal to the flow itself. -/
theorem toAssignment_pathAssignment_eq [Fintype I] [Fintype L] [Fintype J]
    [∀ u v, Fintype (N.Hom u v)] (y : N.Arc → ℝ)
    (D : TauCeti.PathCycleDecomposition (N.toAssignment y)) :
    D.pathAssignment = N.toAssignment y :=
  D.pathAssignment_eq_of_isAcyclic (N.toAssignment_isAcyclic y)

end Basic

section CLMHelpers

private theorem hasFDerivAt_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : E → ℝ} (hf : ∀ y, L y = f y) (y : E) : HasFDerivAt f L y := by
  simpa only [show (L : E → ℝ) = f from funext hf] using L.hasFDerivAt
private theorem hasStrictFDerivAt_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : E → ℝ} (hf : ∀ y, L y = f y) (y : E) : HasStrictFDerivAt f L y := by
  simpa only [show (L : E → ℝ) = f from funext hf] using L.hasStrictFDerivAt
private theorem contDiff_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : E → ℝ} (hf : ∀ y, L y = f y) : ContDiff ℝ ⊤ f := by
  simpa only [show (L : E → ℝ) = f from funext hf] using L.contDiff
private theorem continuous_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : E → ℝ} (hf : ∀ y, L y = f y) : Continuous f := by
  simpa only [show (L : E → ℝ) = f from funext hf] using L.continuous

end CLMHelpers

/-! ### Extended arc flow accessors -/

section FlowAccessors

variable {I L J K : Type*} [DecidableEq I] [DecidableEq L] [DecidableEq J] (N : Network I L J K)

/-- Flow along the candidate input-to-pool arc `(i, l)`, extended by `0` outside `N.arcs`. -/
noncomputable def flowIL (y : N.Arc → ℝ) (i : I) (l : L) : ℝ :=
  if h : CandidateArc.inToPool i l ∈ N.arcs then y ⟨CandidateArc.inToPool i l, h⟩ else 0

/-- Flow along the candidate input-to-output arc `(i, j)`, extended by `0` outside `N.arcs`. -/
noncomputable def flowIJ (y : N.Arc → ℝ) (i : I) (j : J) : ℝ :=
  if h : CandidateArc.inToOut i j ∈ N.arcs then y ⟨CandidateArc.inToOut i j, h⟩ else 0

/-- Flow along the candidate pool-to-output arc `(l, j)`, extended by `0` outside `N.arcs`. -/
noncomputable def flowLJ (y : N.Arc → ℝ) (l : L) (j : J) : ℝ :=
  if h : CandidateArc.poolToOut l j ∈ N.arcs then y ⟨CandidateArc.poolToOut l j, h⟩ else 0

theorem flowIL_def (y : N.Arc → ℝ) (i : I) (l : L) :
    N.flowIL y i l =
      if h : CandidateArc.inToPool i l ∈ N.arcs then y ⟨CandidateArc.inToPool i l, h⟩ else 0 := rfl
theorem flowIJ_def (y : N.Arc → ℝ) (i : I) (j : J) :
    N.flowIJ y i j =
      if h : CandidateArc.inToOut i j ∈ N.arcs then y ⟨CandidateArc.inToOut i j, h⟩ else 0 := rfl
theorem flowLJ_def (y : N.Arc → ℝ) (l : L) (j : J) :
    N.flowLJ y l j =
      if h : CandidateArc.poolToOut l j ∈ N.arcs then y ⟨CandidateArc.poolToOut l j, h⟩ else 0 :=
  rfl

@[simp] theorem flowIL_of_mem (y : N.Arc → ℝ) {i : I} {l : L}
    (h : CandidateArc.inToPool i l ∈ N.arcs) :
    N.flowIL y i l = y ⟨CandidateArc.inToPool i l, h⟩ := dite_eq_left h
@[simp] theorem flowIL_of_notMem (y : N.Arc → ℝ) {i : I} {l : L}
    (h : CandidateArc.inToPool i l ∉ N.arcs) : N.flowIL y i l = 0 := dite_eq_right h
@[simp] theorem flowIJ_of_mem (y : N.Arc → ℝ) {i : I} {j : J}
    (h : CandidateArc.inToOut i j ∈ N.arcs) :
    N.flowIJ y i j = y ⟨CandidateArc.inToOut i j, h⟩ := dite_eq_left h
@[simp] theorem flowIJ_of_notMem (y : N.Arc → ℝ) {i : I} {j : J}
    (h : CandidateArc.inToOut i j ∉ N.arcs) : N.flowIJ y i j = 0 := dite_eq_right h
@[simp] theorem flowLJ_of_mem (y : N.Arc → ℝ) {l : L} {j : J}
    (h : CandidateArc.poolToOut l j ∈ N.arcs) :
    N.flowLJ y l j = y ⟨CandidateArc.poolToOut l j, h⟩ := dite_eq_left h
@[simp] theorem flowLJ_of_notMem (y : N.Arc → ℝ) {l : L} {j : J}
    (h : CandidateArc.poolToOut l j ∉ N.arcs) : N.flowLJ y l j = 0 := dite_eq_right h

@[simp, grind =] theorem flowIL_zero (i : I) (l : L) : N.flowIL 0 i l = 0 := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIL_add (y₁ y₂ : N.Arc → ℝ) (i : I) (l : L) :
    N.flowIL (y₁ + y₂) i l = N.flowIL y₁ i l + N.flowIL y₂ i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIL_neg (y : N.Arc → ℝ) (i : I) (l : L) :
    N.flowIL (-y) i l = -N.flowIL y i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIL_sub (y₁ y₂ : N.Arc → ℝ) (i : I) (l : L) :
    N.flowIL (y₁ - y₂) i l = N.flowIL y₁ i l - N.flowIL y₂ i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIL_smul (c : ℝ) (y : N.Arc → ℝ) (i : I) (l : L) :
    N.flowIL (c • y) i l = c * N.flowIL y i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [h]

/-- Nonnegative arc flows yield nonnegative `flowIL` values. -/
theorem flowIL_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (i : I) (l : L) : 0 ≤ N.flowIL y i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs
  · rw [N.flowIL_of_mem y h]; exact hy _
  · rw [N.flowIL_of_notMem y h]

@[simp, grind =] theorem flowIJ_zero (i : I) (j : J) : N.flowIJ 0 i j = 0 := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIJ_add (y₁ y₂ : N.Arc → ℝ) (i : I) (j : J) :
    N.flowIJ (y₁ + y₂) i j = N.flowIJ y₁ i j + N.flowIJ y₂ i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIJ_neg (y : N.Arc → ℝ) (i : I) (j : J) :
    N.flowIJ (-y) i j = -N.flowIJ y i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIJ_sub (y₁ y₂ : N.Arc → ℝ) (i : I) (j : J) :
    N.flowIJ (y₁ - y₂) i j = N.flowIJ y₁ i j - N.flowIJ y₂ i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowIJ_smul (c : ℝ) (y : N.Arc → ℝ) (i : I) (j : J) :
    N.flowIJ (c • y) i j = c * N.flowIJ y i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [h]

/-- Nonnegative arc flows yield nonnegative `flowIJ` values. -/
theorem flowIJ_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (i : I) (j : J) : 0 ≤ N.flowIJ y i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs
  · rw [N.flowIJ_of_mem y h]; exact hy _
  · rw [N.flowIJ_of_notMem y h]

@[simp, grind =] theorem flowLJ_zero (l : L) (j : J) : N.flowLJ 0 l j = 0 := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowLJ_add (y₁ y₂ : N.Arc → ℝ) (l : L) (j : J) :
    N.flowLJ (y₁ + y₂) l j = N.flowLJ y₁ l j + N.flowLJ y₂ l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowLJ_neg (y : N.Arc → ℝ) (l : L) (j : J) :
    N.flowLJ (-y) l j = -N.flowLJ y l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowLJ_sub (y₁ y₂ : N.Arc → ℝ) (l : L) (j : J) :
    N.flowLJ (y₁ - y₂) l j = N.flowLJ y₁ l j - N.flowLJ y₂ l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [h]
@[simp, grind =] theorem flowLJ_smul (c : ℝ) (y : N.Arc → ℝ) (l : L) (j : J) :
    N.flowLJ (c • y) l j = c * N.flowLJ y l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [h]

/-- Nonnegative arc flows yield nonnegative `flowLJ` values. -/
theorem flowLJ_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (l : L) (j : J) : 0 ≤ N.flowLJ y l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs
  · rw [N.flowLJ_of_mem y h]; exact hy _
  · rw [N.flowLJ_of_notMem y h]

/-- Continuous linear map realizing `N.flowIL · i l`. -/
noncomputable def flowILCLM (i : I) (l : L) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  if h : CandidateArc.inToPool i l ∈ N.arcs then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) ⟨CandidateArc.inToPool i l, h⟩
  else 0

/-- Continuous linear map realizing `N.flowIJ · i j`. -/
noncomputable def flowIJCLM (i : I) (j : J) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  if h : CandidateArc.inToOut i j ∈ N.arcs then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) ⟨CandidateArc.inToOut i j, h⟩
  else 0

/-- Continuous linear map realizing `N.flowLJ · l j`. -/
noncomputable def flowLJCLM (l : L) (j : J) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  if h : CandidateArc.poolToOut l j ∈ N.arcs then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) ⟨CandidateArc.poolToOut l j, h⟩
  else 0

@[simp] theorem flowILCLM_apply (i : I) (l : L) (y : N.Arc → ℝ) :
    N.flowILCLM i l y = N.flowIL y i l := by
  by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [flowILCLM, h]
@[simp] theorem flowIJCLM_apply (i : I) (j : J) (y : N.Arc → ℝ) :
    N.flowIJCLM i j y = N.flowIJ y i j := by
  by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [flowIJCLM, h]
@[simp] theorem flowLJCLM_apply (l : L) (j : J) (y : N.Arc → ℝ) :
    N.flowLJCLM l j y = N.flowLJ y l j := by
  by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [flowLJCLM, h]

@[fun_prop] theorem hasFDerivAt_flowIL (i : I) (l : L) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.flowIL y i l) (N.flowILCLM i l) y :=
  hasFDerivAt_of_clm (N.flowILCLM i l) (N.flowILCLM_apply i l) y
@[fun_prop] theorem hasStrictFDerivAt_flowIL (i : I) (l : L) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.flowIL y i l) (N.flowILCLM i l) y :=
  hasStrictFDerivAt_of_clm (N.flowILCLM i l) (N.flowILCLM_apply i l) y
@[simp] theorem fderiv_flowIL (i : I) (l : L) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.flowIL y i l) y = N.flowILCLM i l :=
  (N.hasFDerivAt_flowIL i l y).fderiv
@[fun_prop] theorem differentiableAt_flowIL (i : I) (l : L) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.flowIL y i l) y :=
  (N.hasFDerivAt_flowIL i l y).differentiableAt
@[fun_prop] theorem contDiff_flowIL (i : I) (l : L) : ContDiff ℝ ⊤ (fun y ↦ N.flowIL y i l) :=
  contDiff_of_clm (N.flowILCLM i l) (N.flowILCLM_apply i l)
@[fun_prop] theorem continuous_flowIL (i : I) (l : L) : Continuous (fun y ↦ N.flowIL y i l) :=
  continuous_of_clm (N.flowILCLM i l) (N.flowILCLM_apply i l)

@[fun_prop] theorem hasFDerivAt_flowIJ (i : I) (j : J) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.flowIJ y i j) (N.flowIJCLM i j) y :=
  hasFDerivAt_of_clm (N.flowIJCLM i j) (N.flowIJCLM_apply i j) y
@[fun_prop] theorem hasStrictFDerivAt_flowIJ (i : I) (j : J) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.flowIJ y i j) (N.flowIJCLM i j) y :=
  hasStrictFDerivAt_of_clm (N.flowIJCLM i j) (N.flowIJCLM_apply i j) y
@[simp] theorem fderiv_flowIJ (i : I) (j : J) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.flowIJ y i j) y = N.flowIJCLM i j :=
  (N.hasFDerivAt_flowIJ i j y).fderiv
@[fun_prop] theorem differentiableAt_flowIJ (i : I) (j : J) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.flowIJ y i j) y :=
  (N.hasFDerivAt_flowIJ i j y).differentiableAt
@[fun_prop] theorem contDiff_flowIJ (i : I) (j : J) : ContDiff ℝ ⊤ (fun y ↦ N.flowIJ y i j) :=
  contDiff_of_clm (N.flowIJCLM i j) (N.flowIJCLM_apply i j)
@[fun_prop] theorem continuous_flowIJ (i : I) (j : J) : Continuous (fun y ↦ N.flowIJ y i j) :=
  continuous_of_clm (N.flowIJCLM i j) (N.flowIJCLM_apply i j)

@[fun_prop] theorem hasFDerivAt_flowLJ (l : L) (j : J) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.flowLJ y l j) (N.flowLJCLM l j) y :=
  hasFDerivAt_of_clm (N.flowLJCLM l j) (N.flowLJCLM_apply l j) y
@[fun_prop] theorem hasStrictFDerivAt_flowLJ (l : L) (j : J) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.flowLJ y l j) (N.flowLJCLM l j) y :=
  hasStrictFDerivAt_of_clm (N.flowLJCLM l j) (N.flowLJCLM_apply l j) y
@[simp] theorem fderiv_flowLJ (l : L) (j : J) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.flowLJ y l j) y = N.flowLJCLM l j :=
  (N.hasFDerivAt_flowLJ l j y).fderiv
@[fun_prop] theorem differentiableAt_flowLJ (l : L) (j : J) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.flowLJ y l j) y :=
  (N.hasFDerivAt_flowLJ l j y).differentiableAt
@[fun_prop] theorem contDiff_flowLJ (l : L) (j : J) : ContDiff ℝ ⊤ (fun y ↦ N.flowLJ y l j) :=
  contDiff_of_clm (N.flowLJCLM l j) (N.flowLJCLM_apply l j)
@[fun_prop] theorem continuous_flowLJ (l : L) (j : J) : Continuous (fun y ↦ N.flowLJ y l j) :=
  continuous_of_clm (N.flowLJCLM l j) (N.flowLJCLM_apply l j)

end FlowAccessors

/-! ### Nodewise flow sums -/

section InputOutflow

variable {I L J K : Type*} [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J] (N : Network I L J K)

/-- Total flow leaving input node `i` into pool and output nodes. -/
noncomputable def inputOutflow (y : N.Arc → ℝ) (i : I) : ℝ :=
  ∑ l : L, N.flowIL y i l + ∑ j : J, N.flowIJ y i j

theorem inputOutflow_def (y : N.Arc → ℝ) (i : I) :
    N.inputOutflow y i = ∑ l : L, N.flowIL y i l + ∑ j : J, N.flowIJ y i j := rfl

@[simp, grind =] theorem inputOutflow_zero (i : I) : N.inputOutflow 0 i = 0 := by
  simp [inputOutflow_def]
@[simp, grind =] theorem inputOutflow_add (y₁ y₂ : N.Arc → ℝ) (i : I) :
    N.inputOutflow (y₁ + y₂) i = N.inputOutflow y₁ i + N.inputOutflow y₂ i := by
  simp only [inputOutflow_def, flowIL_add, flowIJ_add, sum_add_distrib]; ring
@[simp, grind =] theorem inputOutflow_neg (y : N.Arc → ℝ) (i : I) :
    N.inputOutflow (-y) i = -N.inputOutflow y i := by
  simp only [inputOutflow_def, flowIL_neg, flowIJ_neg, sum_neg_distrib]; ring
@[simp, grind =] theorem inputOutflow_sub (y₁ y₂ : N.Arc → ℝ) (i : I) :
    N.inputOutflow (y₁ - y₂) i = N.inputOutflow y₁ i - N.inputOutflow y₂ i := by
  simp only [inputOutflow_def, flowIL_sub, flowIJ_sub, sum_sub_distrib]; ring
@[simp, grind =] theorem inputOutflow_smul (c : ℝ) (y : N.Arc → ℝ) (i : I) :
    N.inputOutflow (c • y) i = c * N.inputOutflow y i := by
  simp only [inputOutflow_def, flowIL_smul, flowIJ_smul, ← mul_sum, mul_add]

/-- Nonnegative arc flows yield nonnegative total outflow from input node `i`. -/
theorem inputOutflow_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (i : I) : 0 ≤ N.inputOutflow y i :=
  add_nonneg (sum_nonneg fun l _ ↦ N.flowIL_nonneg hy i l)
    (sum_nonneg fun j _ ↦ N.flowIJ_nonneg hy i j)

/-- Continuous linear map realizing `N.inputOutflow · i`. -/
noncomputable def inputOutflowCLM (i : I) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  ∑ l : L, N.flowILCLM i l + ∑ j : J, N.flowIJCLM i j

@[simp] theorem inputOutflowCLM_apply (i : I) (y : N.Arc → ℝ) :
    N.inputOutflowCLM i y = N.inputOutflow y i := by simp [inputOutflowCLM, inputOutflow_def]
@[fun_prop] theorem hasFDerivAt_inputOutflow (i : I) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.inputOutflow y i) (N.inputOutflowCLM i) y :=
  hasFDerivAt_of_clm (N.inputOutflowCLM i) (N.inputOutflowCLM_apply i) y
@[fun_prop] theorem hasStrictFDerivAt_inputOutflow (i : I) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.inputOutflow y i) (N.inputOutflowCLM i) y :=
  hasStrictFDerivAt_of_clm (N.inputOutflowCLM i) (N.inputOutflowCLM_apply i) y
@[simp] theorem fderiv_inputOutflow (i : I) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.inputOutflow y i) y = N.inputOutflowCLM i :=
  (N.hasFDerivAt_inputOutflow i y).fderiv
@[fun_prop] theorem differentiableAt_inputOutflow (i : I) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.inputOutflow y i) y :=
  (N.hasFDerivAt_inputOutflow i y).differentiableAt
@[fun_prop] theorem contDiff_inputOutflow (i : I) : ContDiff ℝ ⊤ (fun y ↦ N.inputOutflow y i) :=
  contDiff_of_clm (N.inputOutflowCLM i) (N.inputOutflowCLM_apply i)
@[fun_prop] theorem continuous_inputOutflow (i : I) : Continuous (fun y ↦ N.inputOutflow y i) :=
  continuous_of_clm (N.inputOutflowCLM i) (N.inputOutflowCLM_apply i)

end InputOutflow

section PoolInflow

variable {I L J K : Type*} [Fintype I] [DecidableEq I] [DecidableEq L] [DecidableEq J]
  (N : Network I L J K)

/-- Total flow entering pool node `l` from all input nodes. -/
noncomputable def poolInflow (y : N.Arc → ℝ) (l : L) : ℝ := ∑ i : I, N.flowIL y i l

theorem poolInflow_def (y : N.Arc → ℝ) (l : L) : N.poolInflow y l = ∑ i : I, N.flowIL y i l := rfl

@[simp, grind =] theorem poolInflow_zero (l : L) : N.poolInflow 0 l = 0 := by simp [poolInflow_def]
@[simp, grind =] theorem poolInflow_add (y₁ y₂ : N.Arc → ℝ) (l : L) :
    N.poolInflow (y₁ + y₂) l = N.poolInflow y₁ l + N.poolInflow y₂ l := by
  simp [poolInflow_def, sum_add_distrib]
@[simp, grind =] theorem poolInflow_neg (y : N.Arc → ℝ) (l : L) :
    N.poolInflow (-y) l = -N.poolInflow y l := by simp [poolInflow_def, sum_neg_distrib]
@[simp, grind =] theorem poolInflow_sub (y₁ y₂ : N.Arc → ℝ) (l : L) :
    N.poolInflow (y₁ - y₂) l = N.poolInflow y₁ l - N.poolInflow y₂ l := by
  simp [poolInflow_def, sum_sub_distrib]
@[simp, grind =] theorem poolInflow_smul (c : ℝ) (y : N.Arc → ℝ) (l : L) :
    N.poolInflow (c • y) l = c * N.poolInflow y l := by simp [poolInflow_def, ← mul_sum]

/-- Nonnegative arc flows yield nonnegative total inflow into pool node `l`. -/
theorem poolInflow_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (l : L) : 0 ≤ N.poolInflow y l :=
  sum_nonneg fun i _ ↦ N.flowIL_nonneg hy i l

/-- Continuous linear map realizing `N.poolInflow · l`. -/
noncomputable def poolInflowCLM (l : L) : (N.Arc → ℝ) →L[ℝ] ℝ := ∑ i : I, N.flowILCLM i l

@[simp] theorem poolInflowCLM_apply (l : L) (y : N.Arc → ℝ) :
    N.poolInflowCLM l y = N.poolInflow y l := by simp [poolInflowCLM, poolInflow_def]
@[fun_prop] theorem hasFDerivAt_poolInflow (l : L) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.poolInflow y l) (N.poolInflowCLM l) y :=
  hasFDerivAt_of_clm (N.poolInflowCLM l) (N.poolInflowCLM_apply l) y
@[fun_prop] theorem hasStrictFDerivAt_poolInflow (l : L) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.poolInflow y l) (N.poolInflowCLM l) y :=
  hasStrictFDerivAt_of_clm (N.poolInflowCLM l) (N.poolInflowCLM_apply l) y
@[simp] theorem fderiv_poolInflow (l : L) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.poolInflow y l) y = N.poolInflowCLM l :=
  (N.hasFDerivAt_poolInflow l y).fderiv
@[fun_prop] theorem differentiableAt_poolInflow (l : L) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.poolInflow y l) y :=
  (N.hasFDerivAt_poolInflow l y).differentiableAt
@[fun_prop] theorem contDiff_poolInflow (l : L) : ContDiff ℝ ⊤ (fun y ↦ N.poolInflow y l) :=
  contDiff_of_clm (N.poolInflowCLM l) (N.poolInflowCLM_apply l)
@[fun_prop] theorem continuous_poolInflow (l : L) : Continuous (fun y ↦ N.poolInflow y l) :=
  continuous_of_clm (N.poolInflowCLM l) (N.poolInflowCLM_apply l)

end PoolInflow

section PoolOutflow

variable {I L J K : Type*} [Fintype J] [DecidableEq I] [DecidableEq L] [DecidableEq J]
  (N : Network I L J K)

/-- Total flow leaving pool node `l` to all output nodes. -/
noncomputable def poolOutflow (y : N.Arc → ℝ) (l : L) : ℝ := ∑ j : J, N.flowLJ y l j

theorem poolOutflow_def (y : N.Arc → ℝ) (l : L) :
    N.poolOutflow y l = ∑ j : J, N.flowLJ y l j := rfl

@[simp, grind =] theorem poolOutflow_zero (l : L) : N.poolOutflow 0 l = 0 := by
  simp [poolOutflow_def]
@[simp, grind =] theorem poolOutflow_add (y₁ y₂ : N.Arc → ℝ) (l : L) :
    N.poolOutflow (y₁ + y₂) l = N.poolOutflow y₁ l + N.poolOutflow y₂ l := by
  simp [poolOutflow_def, sum_add_distrib]
@[simp, grind =] theorem poolOutflow_neg (y : N.Arc → ℝ) (l : L) :
    N.poolOutflow (-y) l = -N.poolOutflow y l := by simp [poolOutflow_def, sum_neg_distrib]
@[simp, grind =] theorem poolOutflow_sub (y₁ y₂ : N.Arc → ℝ) (l : L) :
    N.poolOutflow (y₁ - y₂) l = N.poolOutflow y₁ l - N.poolOutflow y₂ l := by
  simp [poolOutflow_def, sum_sub_distrib]
@[simp, grind =] theorem poolOutflow_smul (c : ℝ) (y : N.Arc → ℝ) (l : L) :
    N.poolOutflow (c • y) l = c * N.poolOutflow y l := by simp [poolOutflow_def, ← mul_sum]

/-- Nonnegative arc flows yield nonnegative total outflow from pool node `l`. -/
theorem poolOutflow_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (l : L) : 0 ≤ N.poolOutflow y l :=
  sum_nonneg fun j _ ↦ N.flowLJ_nonneg hy l j

/-- Continuous linear map realizing `N.poolOutflow · l`. -/
noncomputable def poolOutflowCLM (l : L) : (N.Arc → ℝ) →L[ℝ] ℝ := ∑ j : J, N.flowLJCLM l j

@[simp] theorem poolOutflowCLM_apply (l : L) (y : N.Arc → ℝ) :
    N.poolOutflowCLM l y = N.poolOutflow y l := by simp [poolOutflowCLM, poolOutflow_def]
@[fun_prop] theorem hasFDerivAt_poolOutflow (l : L) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.poolOutflow y l) (N.poolOutflowCLM l) y :=
  hasFDerivAt_of_clm (N.poolOutflowCLM l) (N.poolOutflowCLM_apply l) y
@[fun_prop] theorem hasStrictFDerivAt_poolOutflow (l : L) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.poolOutflow y l) (N.poolOutflowCLM l) y :=
  hasStrictFDerivAt_of_clm (N.poolOutflowCLM l) (N.poolOutflowCLM_apply l) y
@[simp] theorem fderiv_poolOutflow (l : L) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.poolOutflow y l) y = N.poolOutflowCLM l :=
  (N.hasFDerivAt_poolOutflow l y).fderiv
@[fun_prop] theorem differentiableAt_poolOutflow (l : L) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.poolOutflow y l) y :=
  (N.hasFDerivAt_poolOutflow l y).differentiableAt
@[fun_prop] theorem contDiff_poolOutflow (l : L) : ContDiff ℝ ⊤ (fun y ↦ N.poolOutflow y l) :=
  contDiff_of_clm (N.poolOutflowCLM l) (N.poolOutflowCLM_apply l)
@[fun_prop] theorem continuous_poolOutflow (l : L) : Continuous (fun y ↦ N.poolOutflow y l) :=
  continuous_of_clm (N.poolOutflowCLM l) (N.poolOutflowCLM_apply l)

end PoolOutflow

section OutputInflow

variable {I L J K : Type*} [Fintype I] [Fintype L]
  [DecidableEq I] [DecidableEq L] [DecidableEq J] (N : Network I L J K)

/-- Total flow entering output node `j` from all input and pool nodes. -/
noncomputable def outputInflow (y : N.Arc → ℝ) (j : J) : ℝ :=
  ∑ i : I, N.flowIJ y i j + ∑ l : L, N.flowLJ y l j

theorem outputInflow_def (y : N.Arc → ℝ) (j : J) :
    N.outputInflow y j = ∑ i : I, N.flowIJ y i j + ∑ l : L, N.flowLJ y l j := rfl

@[simp, grind =] theorem outputInflow_zero (j : J) : N.outputInflow 0 j = 0 := by
  simp [outputInflow_def]
@[simp, grind =] theorem outputInflow_add (y₁ y₂ : N.Arc → ℝ) (j : J) :
    N.outputInflow (y₁ + y₂) j = N.outputInflow y₁ j + N.outputInflow y₂ j := by
  simp only [outputInflow_def, flowIJ_add, flowLJ_add, sum_add_distrib]; ring
@[simp, grind =] theorem outputInflow_neg (y : N.Arc → ℝ) (j : J) :
    N.outputInflow (-y) j = -N.outputInflow y j := by
  simp only [outputInflow_def, flowIJ_neg, flowLJ_neg, sum_neg_distrib]; ring
@[simp, grind =] theorem outputInflow_sub (y₁ y₂ : N.Arc → ℝ) (j : J) :
    N.outputInflow (y₁ - y₂) j = N.outputInflow y₁ j - N.outputInflow y₂ j := by
  simp only [outputInflow_def, flowIJ_sub, flowLJ_sub, sum_sub_distrib]; ring
@[simp, grind =] theorem outputInflow_smul (c : ℝ) (y : N.Arc → ℝ) (j : J) :
    N.outputInflow (c • y) j = c * N.outputInflow y j := by
  simp only [outputInflow_def, flowIJ_smul, flowLJ_smul, ← mul_sum, mul_add]

/-- Nonnegative arc flows yield nonnegative total inflow into output node `j`. -/
theorem outputInflow_nonneg {y : N.Arc → ℝ} (hy : 0 ≤ y) (j : J) : 0 ≤ N.outputInflow y j :=
  add_nonneg (sum_nonneg fun i _ ↦ N.flowIJ_nonneg hy i j)
    (sum_nonneg fun l _ ↦ N.flowLJ_nonneg hy l j)

/-- Continuous linear map realizing `N.outputInflow · j`. -/
noncomputable def outputInflowCLM (j : J) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  ∑ i : I, N.flowIJCLM i j + ∑ l : L, N.flowLJCLM l j

@[simp] theorem outputInflowCLM_apply (j : J) (y : N.Arc → ℝ) :
    N.outputInflowCLM j y = N.outputInflow y j := by simp [outputInflowCLM, outputInflow_def]
@[fun_prop] theorem hasFDerivAt_outputInflow (j : J) (y : N.Arc → ℝ) :
    HasFDerivAt (fun y ↦ N.outputInflow y j) (N.outputInflowCLM j) y :=
  hasFDerivAt_of_clm (N.outputInflowCLM j) (N.outputInflowCLM_apply j) y
@[fun_prop] theorem hasStrictFDerivAt_outputInflow (j : J) (y : N.Arc → ℝ) :
    HasStrictFDerivAt (fun y ↦ N.outputInflow y j) (N.outputInflowCLM j) y :=
  hasStrictFDerivAt_of_clm (N.outputInflowCLM j) (N.outputInflowCLM_apply j) y
@[simp] theorem fderiv_outputInflow (j : J) (y : N.Arc → ℝ) :
    fderiv ℝ (fun y ↦ N.outputInflow y j) y = N.outputInflowCLM j :=
  (N.hasFDerivAt_outputInflow j y).fderiv
@[fun_prop] theorem differentiableAt_outputInflow (j : J) (y : N.Arc → ℝ) :
    DifferentiableAt ℝ (fun y ↦ N.outputInflow y j) y :=
  (N.hasFDerivAt_outputInflow j y).differentiableAt
@[fun_prop] theorem contDiff_outputInflow (j : J) : ContDiff ℝ ⊤ (fun y ↦ N.outputInflow y j) :=
  contDiff_of_clm (N.outputInflowCLM j) (N.outputInflowCLM_apply j)
@[fun_prop] theorem continuous_outputInflow (j : J) : Continuous (fun y ↦ N.outputInflow y j) :=
  continuous_of_clm (N.outputInflowCLM j) (N.outputInflowCLM_apply j)

end OutputInflow

/-! ### Objective function -/

section Objective

variable {I L J K : Type*} (N : Network I L J K)

/-- Total weighted flow objective `∑ (i, j) ∈ A, w_{ij} y_{ij}`. -/
noncomputable def objective (y : N.Arc → ℝ) : ℝ := ∑ e : N.Arc, N.arcWeight e.1 * y e

theorem objective_def (y : N.Arc → ℝ) : N.objective y = ∑ e : N.Arc, N.arcWeight e.1 * y e := rfl

@[simp, grind =] theorem objective_zero : N.objective 0 = 0 := by simp [objective_def]
@[simp, grind =] theorem objective_add (y₁ y₂ : N.Arc → ℝ) :
    N.objective (y₁ + y₂) = N.objective y₁ + N.objective y₂ := by
  simp [objective_def, mul_add, sum_add_distrib]
@[simp, grind =] theorem objective_neg (y : N.Arc → ℝ) :
    N.objective (-y) = -N.objective y := by simp [objective_def, sum_neg_distrib]
@[simp, grind =] theorem objective_sub (y₁ y₂ : N.Arc → ℝ) :
    N.objective (y₁ - y₂) = N.objective y₁ - N.objective y₂ := by
  simp [objective_def, mul_sub, sum_sub_distrib]
@[simp, grind =] theorem objective_smul (c : ℝ) (y : N.Arc → ℝ) :
    N.objective (c • y) = c * N.objective y := by
  simp only [objective_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun e _ ↦ by ring

/-- Nonnegative arc weights and nonnegative flows yield a nonnegative objective value. -/
theorem objective_nonneg (hw : ∀ a ∈ N.arcs, 0 ≤ N.arcWeight a) {y : N.Arc → ℝ} (hy : 0 ≤ y) :
    0 ≤ N.objective y :=
  sum_nonneg fun e _ ↦ mul_nonneg (hw e.1 e.2) (hy e)

/-- Continuous linear map realizing `N.objective`. -/
noncomputable def objectiveCLM : (N.Arc → ℝ) →L[ℝ] ℝ :=
  ∑ e : N.Arc, N.arcWeight e.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e

@[simp] theorem objectiveCLM_apply (y : N.Arc → ℝ) : N.objectiveCLM y = N.objective y := by
  simp [objectiveCLM, objective_def, smul_eq_mul]
@[fun_prop] theorem hasFDerivAt_objective (y : N.Arc → ℝ) :
    HasFDerivAt N.objective N.objectiveCLM y :=
  hasFDerivAt_of_clm N.objectiveCLM N.objectiveCLM_apply y
@[fun_prop] theorem hasStrictFDerivAt_objective (y : N.Arc → ℝ) :
    HasStrictFDerivAt N.objective N.objectiveCLM y :=
  hasStrictFDerivAt_of_clm N.objectiveCLM N.objectiveCLM_apply y
@[simp] theorem fderiv_objective (y : N.Arc → ℝ) : fderiv ℝ N.objective y = N.objectiveCLM :=
  (N.hasFDerivAt_objective y).fderiv
@[fun_prop] theorem differentiableAt_objective (y : N.Arc → ℝ) : DifferentiableAt ℝ N.objective y :=
  (N.hasFDerivAt_objective y).differentiableAt
@[fun_prop] theorem contDiff_objective : ContDiff ℝ ⊤ N.objective :=
  contDiff_of_clm N.objectiveCLM N.objectiveCLM_apply
@[fun_prop] theorem continuous_objective : Continuous N.objective :=
  continuous_of_clm N.objectiveCLM N.objectiveCLM_apply

/-- Expand `N.objective y` as the sum over the three candidate arc families. -/
theorem objective_eq_sum [Fintype I] [Fintype L] [Fintype J]
    [DecidableEq I] [DecidableEq L] [DecidableEq J] (y : N.Arc → ℝ) :
    N.objective y =
      ∑ i : I, ∑ l : L, N.arcWeight (.inToPool i l) * N.flowIL y i l +
        ∑ i : I, ∑ j : J, N.arcWeight (.inToOut i j) * N.flowIJ y i j +
        ∑ l : L, ∑ j : J, N.arcWeight (.poolToOut l j) * N.flowLJ y l j := by
  rw [objective_def, Finset.sum_coe_sort_eq_attach]
  let g : CandidateArc I L J → ℝ := fun a ↦
    if h : a ∈ N.arcs then N.arcWeight a * y ⟨a, h⟩ else 0
  have hattach : ∑ e ∈ N.arcs.attach, N.arcWeight e.1 * y e = ∑ a : CandidateArc I L J, g a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (CandidateArc I L J))
      (· ∈ N.arcs)]
    have hzero : ∑ a ∈ Finset.univ.filter (· ∉ N.arcs), g a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        simp only [mem_filter, mem_univ, true_and] at ha; simp [g, ha]
    have hfilt : Finset.univ.filter (· ∈ N.arcs) = N.arcs := by ext a; simp
    rw [hzero, add_zero, hfilt, ← Finset.sum_attach (s := N.arcs)]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [g, e.2]
  rw [hattach, sum_candidateArc]
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ ?_
      by_cases h : CandidateArc.inToPool i l ∈ N.arcs <;> simp [g, h]
    · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases h : CandidateArc.inToOut i j ∈ N.arcs <;> simp [g, h]
  · refine sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases h : CandidateArc.poolToOut l j ∈ N.arcs <;> simp [g, h]

end Objective

/-! ### Bridges to `TauCeti` network flows and excess -/

section TauCetiHomHelpers

variable {I L J K : Type*} (N : Network I L J K)

private theorem sum_hom_toAssignment [DecidableEq I] [DecidableEq L] [DecidableEq J]
    (y : N.Arc → ℝ) (a : CandidateArc I L J) :
    ∑ e : N.Hom a.src a.dst, N.toAssignment y e = if h : a ∈ N.arcs then y ⟨a, h⟩ else 0 := by
  by_cases ha : a ∈ N.arcs
  · rw [dite_eq_left ha]
    let e₀ : N.Hom a.src a.dst := ⟨⟨a, ha⟩, rfl, rfl⟩
    rw [Fintype.sum_eq_single e₀ fun e he ↦ absurd (Subsingleton.elim e e₀) he]
    rfl
  · rw [dite_eq_right ha]
    exact Finset.sum_eq_zero fun e _ ↦
      False.elim (ha (CandidateArc.ext_src_dst e.2.1 e.2.2 ▸ e.1.2))

private theorem sum_hom_empty (y : N.Arc → ℝ) {u v : Vertex I L J} [Fintype (N.Hom u v)]
    (h : IsEmpty (N.Hom u v)) :
    ∑ e : N.Hom u v, N.toAssignment y e = 0 :=
  Finset.sum_eq_zero fun e _ ↦ False.elim (h.false e)

end TauCetiHomHelpers

section TauCetiBridges

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J] (N : Network I L J K)

/-- Pool inflow equals the `TauCeti.arrowSum` of `N.toAssignment y` entering `{Vertex.pool l}`. -/
theorem poolInflow_eq_arrowSum (y : N.Arc → ℝ) (l : L) :
    N.poolInflow y l = TauCeti.arrowSum (N.toAssignment y) Finset.univ {Vertex.pool l} := by
  rw [TauCeti.arrowSum_def, poolInflow_def]
  simp only [sum_singleton, sum_vertex]
  rw [sum_eq_zero fun l' _ ↦ N.sum_hom_empty y (N.isEmpty_hom_pool_pool l' l),
    sum_eq_zero fun j _ ↦ N.sum_hom_empty y (N.isEmpty_hom_output_left j (.pool l)),
    add_zero, add_zero]
  exact sum_congr rfl fun i _ ↦ (N.sum_hom_toAssignment y (.inToPool i l)).symm

/-- Pool outflow equals the `TauCeti.arrowSum` of `N.toAssignment y` leaving `{Vertex.pool l}`. -/
theorem poolOutflow_eq_arrowSum (y : N.Arc → ℝ) (l : L) :
    N.poolOutflow y l = TauCeti.arrowSum (N.toAssignment y) {Vertex.pool l} Finset.univ := by
  rw [TauCeti.arrowSum_def, poolOutflow_def]
  simp only [sum_singleton, sum_vertex]
  rw [sum_eq_zero fun i _ ↦ N.sum_hom_empty y (N.isEmpty_hom_input_right (.pool l) i),
    sum_eq_zero fun l' _ ↦ N.sum_hom_empty y (N.isEmpty_hom_pool_pool l l'), zero_add, zero_add]
  exact sum_congr rfl fun j _ ↦ (N.sum_hom_toAssignment y (.poolToOut l j)).symm

/-- Input outflow equals the `TauCeti.arrowSum` of `N.toAssignment y` leaving `{Vertex.input i}`. -/
theorem inputOutflow_eq_arrowSum (y : N.Arc → ℝ) (i : I) :
    N.inputOutflow y i = TauCeti.arrowSum (N.toAssignment y) {Vertex.input i} Finset.univ := by
  rw [TauCeti.arrowSum_def, inputOutflow_def]
  simp only [sum_singleton, sum_vertex]
  rw [sum_eq_zero fun i' _ ↦ N.sum_hom_empty y (N.isEmpty_hom_input_right (.input i) i'), zero_add]
  congr 1
  · exact sum_congr rfl fun l _ ↦ (N.sum_hom_toAssignment y (.inToPool i l)).symm
  · exact sum_congr rfl fun j _ ↦ (N.sum_hom_toAssignment y (.inToOut i j)).symm

/-- Output inflow equals the `TauCeti.arrowSum` of `N.toAssignment y` entering
`{Vertex.output j}`. -/
theorem outputInflow_eq_arrowSum (y : N.Arc → ℝ) (j : J) :
    N.outputInflow y j = TauCeti.arrowSum (N.toAssignment y) Finset.univ {Vertex.output j} := by
  rw [TauCeti.arrowSum_def, outputInflow_def]
  simp only [sum_singleton, sum_vertex]
  rw [sum_eq_zero fun j' _ ↦ N.sum_hom_empty y (N.isEmpty_hom_output_left j' (.output j)), add_zero]
  congr 1
  · exact sum_congr rfl fun i _ ↦ (N.sum_hom_toAssignment y (.inToOut i j)).symm
  · exact sum_congr rfl fun l _ ↦ (N.sum_hom_toAssignment y (.poolToOut l j)).symm

/-- The `TauCeti.excessAt` of `N.toAssignment y` at input node `i` is `-N.inputOutflow y i`. -/
theorem excessAt_input_eq (y : N.Arc → ℝ) (i : I) :
    TauCeti.excessAt (N.toAssignment y) (.input i) = -N.inputOutflow y i := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, ← N.inputOutflow_eq_arrowSum, TauCeti.arrowSum_def]
  simp only [sum_singleton]
  rw [sum_eq_zero fun v _ ↦ N.sum_hom_empty y (N.isEmpty_hom_input_right v i), zero_sub]

/-- The `TauCeti.excessAt` of `N.toAssignment y` at pool node `l` is
`N.poolInflow y l - N.poolOutflow y l`. -/
theorem excessAt_pool_eq (y : N.Arc → ℝ) (l : L) :
    TauCeti.excessAt (N.toAssignment y) (.pool l) = N.poolInflow y l - N.poolOutflow y l := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, N.poolInflow_eq_arrowSum, N.poolOutflow_eq_arrowSum]

/-- The `TauCeti.excessAt` of `N.toAssignment y` at output node `j` is `N.outputInflow y j`. -/
theorem excessAt_output_eq (y : N.Arc → ℝ) (j : J) :
    TauCeti.excessAt (N.toAssignment y) (.output j) = N.outputInflow y j := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, ← N.outputInflow_eq_arrowSum, TauCeti.arrowSum_def]
  simp only [sum_singleton]
  rw [sum_eq_zero fun w _ ↦ N.sum_hom_empty y (N.isEmpty_hom_output_left j w), sub_zero]

/-- Flow conservation at a single pool `l` holds iff the `TauCeti` excess at `pool l` vanishes. -/
theorem poolInflow_eq_poolOutflow_iff_excessAt_eq_zero (y : N.Arc → ℝ) (l : L) :
    N.poolInflow y l = N.poolOutflow y l ↔ TauCeti.excessAt (N.toAssignment y) (.pool l) = 0 := by
  rw [N.excessAt_pool_eq, sub_eq_zero]

/-- Pool flow conservation holds across all pools iff the `TauCeti` excess vanishes at every
pool node. -/
theorem flowConservation_iff_excessAt_eq_zero (y : N.Arc → ℝ) :
    (∀ l : L, N.poolInflow y l = N.poolOutflow y l) ↔
      ∀ l : L, TauCeti.excessAt (N.toAssignment y) (.pool l) = 0 := by
  simp only [N.poolInflow_eq_poolOutflow_iff_excessAt_eq_zero]

/-- Under pool flow conservation, total input outflow equals total output inflow. -/
theorem sum_inputOutflow_eq_sum_outputInflow_of_conserve (y : N.Arc → ℝ)
    (h : ∀ l : L, N.poolInflow y l = N.poolOutflow y l) :
    ∑ i : I, N.inputOutflow y i = ∑ j : J, N.outputInflow y j := by
  have hsum := TauCeti.sum_excessAt (N.toAssignment y)
  rw [sum_vertex] at hsum
  simp only [N.excessAt_input_eq, N.excessAt_pool_eq, N.excessAt_output_eq] at hsum
  rw [sum_eq_zero fun l _ ↦ sub_eq_zero.mpr (h l), add_zero, sum_neg_distrib,
    neg_add_eq_zero] at hsum
  exact hsum

end TauCetiBridges

end Network

end Papers.arxiv_2411_09554
