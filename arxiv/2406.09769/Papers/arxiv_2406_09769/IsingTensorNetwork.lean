module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v3), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09769.Defs
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Ferromagnetic Ising Tensor Network Contraction

Formalization of the ferromagnetic Ising tensor network construction and partition function
identity from `arXiv:2406.09769v3` (`exp.tex:31-47`, `subsec:imple`):

1. **Edge factorization matrix (`isingEdgeFactor`)**: the symmetric `2 × 2` real matrix `W` with
   diagonal entries `(√(cosh β) + √(sinh β)) / √2` and off-diagonal entries
   `(√(cosh β) - √(sinh β)) / √2`, together with its inner-product factorization
   `isingEdgeFactor_dot_eq_exp` for `0 ≤ β`.
2. **Graph-to-tensor-network construction (`simpleGraphTensorGraph`, `isingTensorNetwork`)**:
   realizes any finite `SimpleGraph V` as a closed `TensorNetwork V G.edgeSet ℝ` with mode size
   `2` and vertex cores `t^(v)_{E(v)}(α) = ∑ i : Bool, ∏ e ∈ E(v), W i (α e)`.
3. **Partition function identities (`isingTensorNetwork_eval_eq_sum_prod`,
   `isingTensorNetwork_eval_eq_isingPartition`)**: proves that full network contraction equals
   both `∑ σ : V → Bool, ∏ e : G.edgeSet, exp (β * σ_u * σ_v)` and
   `isingPartition β (G.adjMatrix ℝ) 0`, plus a concrete evaluation on `K₂`
   (`completeGraph (Fin 2)`).

## Main declarations

* `Papers.arxiv_2406_09769.isingEdgeFactor`,
  `Papers.arxiv_2406_09769.isingEdgeFactor_dot_eq_exp`.
* `Papers.arxiv_2406_09769.simpleGraphTensorGraph`,
  `Papers.arxiv_2406_09769.isingTensorNetwork`,
  `Papers.arxiv_2406_09769.isingEdgeBoltzmann`.
* `Papers.arxiv_2406_09769.isingTensorNetwork_eval_eq_sum_prod`,
  `Papers.arxiv_2406_09769.isingTensorNetwork_eval_eq_isingPartition`,
  `Papers.arxiv_2406_09769.isingTensorNetwork_completeGraph_fin_two_eval`.

## Source correspondence

* `exp.tex:31-47` (`subsec:imple`): `isingEdgeFactor`, `isingEdgeFactor_dot_eq_exp`,
  `isingTensorNetwork`, `isingTensorNetwork_eval_eq_sum_prod`,
  `isingTensorNetwork_eval_eq_isingPartition`.

## Formalization notes

None. All definitions and identities in `exp.tex:31-47` are formalized directly under standard
Lean axioms for ferromagnetic inverse temperature `0 ≤ β`.
-/

public section

namespace Papers.arxiv_2406_09769

open ProbabilityTheory

/-! ### 1. Ferromagnetic Ising Edge Factorization Matrix -/

section EdgeFactor

/-- Edge factorization matrix `W` for the ferromagnetic Ising model (`exp.tex:42-46`):
diagonal entries `(√(cosh β) + √(sinh β)) / √2` and off-diagonal entries
`(√(cosh β) - √(sinh β)) / √2`. -/
noncomputable def isingEdgeFactor (β : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a b ↦
    if a = b then (Real.sqrt (Real.cosh β) + Real.sqrt (Real.sinh β)) / Real.sqrt 2
    else (Real.sqrt (Real.cosh β) - Real.sqrt (Real.sinh β)) / Real.sqrt 2

theorem isingEdgeFactor_def (β : ℝ) :
    isingEdgeFactor β = Matrix.of fun a b ↦
      if a = b then (Real.sqrt (Real.cosh β) + Real.sqrt (Real.sinh β)) / Real.sqrt 2
      else (Real.sqrt (Real.cosh β) - Real.sqrt (Real.sinh β)) / Real.sqrt 2 := by
  simp only [isingEdgeFactor]

@[simp] theorem isingEdgeFactor_apply (β : ℝ) (a b : Bool) :
    isingEdgeFactor β a b =
      if a = b then (Real.sqrt (Real.cosh β) + Real.sqrt (Real.sinh β)) / Real.sqrt 2
      else (Real.sqrt (Real.cosh β) - Real.sqrt (Real.sinh β)) / Real.sqrt 2 := by
  simp only [isingEdgeFactor, Matrix.of_apply]

theorem isingEdgeFactor_symm (β : ℝ) (a b : Bool) :
    isingEdgeFactor β a b = isingEdgeFactor β b a := by
  simp only [isingEdgeFactor_apply, eq_comm]

/-- Inner product of two rows of `isingEdgeFactor β` reproduces the Boltzmann edge factor
`exp (β * σ_a * σ_b)` for ferromagnetic inverse temperatures `0 ≤ β` (`exp.tex:33, 38-46`). -/
theorem isingEdgeFactor_dot_eq_exp {β : ℝ} (hβ : 0 ≤ β) (a b : Bool) :
    ∑ i : Bool, isingEdgeFactor β a i * isingEdgeFactor β b i =
      Real.exp (β * isingSpin a * isingSpin b) := by
  have hcsq : Real.sqrt (Real.cosh β) ^ 2 = Real.cosh β := Real.sq_sqrt (Real.cosh_pos β).le
  have hssq : Real.sqrt (Real.sinh β) ^ 2 = Real.sinh β :=
    Real.sq_sqrt (Real.sinh_nonneg_iff.mpr hβ)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let c := Real.sqrt (Real.cosh β)
  let s := Real.sqrt (Real.sinh β)
  let d := Real.sqrt 2
  have hdiag : ((c + s) / d) * ((c + s) / d) + ((c - s) / d) * ((c - s) / d) =
      Real.cosh β + Real.sinh β := by
    rw [show ((c + s) / d) * ((c + s) / d) + ((c - s) / d) * ((c - s) / d) =
      2 * (c ^ 2 + s ^ 2) / d ^ 2 by ring, hcsq, hssq, h2sq]; ring
  have hoff : ((c + s) / d) * ((c - s) / d) + ((c - s) / d) * ((c + s) / d) =
      Real.cosh β - Real.sinh β := by
    rw [show ((c + s) / d) * ((c - s) / d) + ((c - s) / d) * ((c + s) / d) =
      2 * (c ^ 2 - s ^ 2) / d ^ 2 by ring, hcsq, hssq, h2sq]; ring
  rw [Fintype.sum_bool]
  cases a <;> cases b <;>
    simp only [isingSpin_true, isingSpin_false, isingEdgeFactor_apply, Bool.true_eq_false,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, neg_neg]
  · rw [show (c - s) / d * ((c - s) / d) + (c + s) / d * ((c + s) / d) =
      ((c + s) / d) * ((c + s) / d) + ((c - s) / d) * ((c - s) / d) by ring,
      hdiag, Real.cosh_add_sinh]
  · rw [show (c - s) / d * ((c + s) / d) + (c + s) / d * ((c - s) / d) =
      ((c + s) / d) * ((c - s) / d) + ((c - s) / d) * ((c + s) / d) by ring,
      hoff, Real.cosh_sub_sinh]
  · rw [hoff, Real.cosh_sub_sinh]
  · rw [hdiag, Real.cosh_add_sinh]

/-- Column-index form of `isingEdgeFactor_dot_eq_exp`, matching `t^(v)_{E(v)}` (`exp.tex:38`). -/
theorem isingEdgeFactor_dot_left_eq_exp {β : ℝ} (hβ : 0 ≤ β) (a b : Bool) :
    ∑ i : Bool, isingEdgeFactor β i a * isingEdgeFactor β i b =
      Real.exp (β * isingSpin a * isingSpin b) := by
  simpa only [isingEdgeFactor_symm] using isingEdgeFactor_dot_eq_exp hβ a b

end EdgeFactor

/-! ### 2. SimpleGraph Tensor Network Construction -/

section IsingNetwork

/-- Closed `TensorGraph` obtained from a simple graph `G : SimpleGraph V` by making every edge
`e : G.edgeSet` a contracted edge connecting its two distinct endpoints. -/
def simpleGraphTensorGraph {V : Type*} (G : SimpleGraph V) : TensorGraph V G.edgeSet where
  ends e := Sym2.map some e.1
  no_both_none e := by
    rcases e with ⟨⟨a, b⟩, _⟩; intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  no_self_loop e v := by
    rcases e with ⟨⟨a, b⟩, hab⟩; intro h
    rcases Sym2.eq_iff.mp (show s(some a, some b) = s(some v, some v) from h) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab.ne (Option.some.inj h1 |>.trans (Option.some.inj h2).symm)
    · exact hab.ne (Option.some.inj h1 |>.trans (Option.some.inj h2).symm)

@[simp] theorem simpleGraphTensorGraph_ends {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (simpleGraphTensorGraph G).ends e = Sym2.map some e.1 := by
  simp only [simpleGraphTensorGraph]

theorem simpleGraphTensorGraph_not_isUncontracted {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) : ¬ (simpleGraphTensorGraph G).isUncontracted e := by
  rw [TensorGraph.isUncontracted_iff, simpleGraphTensorGraph_ends]
  rcases e with ⟨⟨a, b⟩, _⟩
  simp only [Sym2.mem_map, not_exists, not_and]
  exact fun x _ ↦ Option.some_ne_none x

theorem simpleGraphTensorGraph_isContracted {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (simpleGraphTensorGraph G).isContracted e :=
  (TensorGraph.not_isUncontracted_iff_isContracted (simpleGraphTensorGraph G) e).mp
    (simpleGraphTensorGraph_not_isUncontracted G e)

@[simp] theorem simpleGraphTensorGraph_uncontractedEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (simpleGraphTensorGraph G).uncontractedEdges = ∅ := by
  ext e; simp only [TensorGraph.mem_uncontractedEdges, Finset.notMem_empty, iff_false]
  exact simpleGraphTensorGraph_not_isUncontracted G e

@[simp] theorem simpleGraphTensorGraph_contractedEdges {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (simpleGraphTensorGraph G).contractedEdges = Finset.univ := by
  ext e; simp only [TensorGraph.mem_contractedEdges, Finset.mem_univ, iff_true]
  exact simpleGraphTensorGraph_isContracted G e

theorem simpleGraphTensorGraph_incident_iff {V : Type*} (G : SimpleGraph V) (v : V)
    (e : G.edgeSet) : (simpleGraphTensorGraph G).incident v e ↔ v ∈ e.1 := by
  rw [TensorGraph.incident_iff, simpleGraphTensorGraph_ends, Sym2.mem_map]
  exact ⟨fun ⟨_, hw, hweq⟩ ↦ Option.some.inj hweq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- Ferromagnetic Ising tensor network on `G : SimpleGraph V` (`exp.tex:35-47`), with bond
dimension `2` (`Fin 2 ≃ Bool`) on every edge and core
`t^(v)_{E(v)}(α) = ∑ i : Bool, ∏ e ∈ E(v), W_{i, α(e)}`. -/
noncomputable def isingTensorNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (β : ℝ) :
    TensorNetwork V G.edgeSet ℝ where
  graph := simpleGraphTensorGraph G
  modeSize _ := 2
  modeSize_pos _ := by norm_num
  core v α :=
    ∑ i : Bool, ∏ e : (simpleGraphTensorGraph G).incidentEdges v,
      isingEdgeFactor β i (finTwoEquiv (α e))

@[simp] theorem isingTensorNetwork_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (β : ℝ) :
    (isingTensorNetwork G β).graph = simpleGraphTensorGraph G := by
  simp only [isingTensorNetwork]

@[simp] theorem isingTensorNetwork_modeSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (β : ℝ) (e : G.edgeSet) :
    (isingTensorNetwork G β).modeSize e = 2 := by
  simp only [isingTensorNetwork]

theorem isingTensorNetwork_core_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (β : ℝ) (v : V)
    (α : (e : (isingTensorNetwork G β).graph.incidentEdges v) →
      Fin ((isingTensorNetwork G β).modeSize e.1)) :
    (isingTensorNetwork G β).core v α =
      ∑ i : Bool, ∏ e : (isingTensorNetwork G β).graph.incidentEdges v,
        isingEdgeFactor β i
          (finTwoEquiv (Fin.cast (isingTensorNetwork_modeSize G β e.1) (α e))) := by
  simp only [isingTensorNetwork]; rfl

/-- Canonical empty boundary assignment on `isingTensorNetwork G β`, whose graph has no
uncontracted edges. -/
def isingEmptyAssign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (β : ℝ) :
    (e : (isingTensorNetwork G β).graph.uncontractedEdges) →
      Fin ((isingTensorNetwork G β).modeSize e.1) :=
  fun ⟨e, he⟩ ↦ absurd
    (by simp [isingTensorNetwork_graph, simpleGraphTensorGraph_uncontractedEdges] at he)
    (Finset.notMem_empty e)

/-- Edge Boltzmann factor `exp (β * isingSpin (σ u) * isingSpin (σ v))` lifted symmetrically to
unordered pairs `s(u, v) : Sym2 V` (`exp.tex:33`). -/
noncomputable def isingEdgeBoltzmann {V : Type*} (β : ℝ) (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift
    ⟨fun u v ↦ Real.exp (β * isingSpin (σ u) * isingSpin (σ v)), fun u v ↦ by ring_nf⟩

theorem isingEdgeBoltzmann_def {V : Type*} (β : ℝ) (σ : V → Bool) (e : Sym2 V) :
    isingEdgeBoltzmann β σ e =
      Sym2.lift
        ⟨fun u v ↦ Real.exp (β * isingSpin (σ u) * isingSpin (σ v)),
          fun u v ↦ by ring_nf⟩ e := by
  simp only [isingEdgeBoltzmann]

@[simp] theorem isingEdgeBoltzmann_mk {V : Type*} (β : ℝ) (σ : V → Bool) (u v : V) :
    isingEdgeBoltzmann β σ s(u, v) = Real.exp (β * isingSpin (σ u) * isingSpin (σ v)) :=
  Sym2.lift_mk _ u v

end IsingNetwork

/-! ### 3. Partition Function Contraction Identities -/

section EvalIdentities

private theorem prod_incidentEdges_eq_prod_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (f : V → G.edgeSet → ℝ) :
    (∏ v : V, ∏ e : (simpleGraphTensorGraph G).incidentEdges v, f v e.1) =
      ∏ e : G.edgeSet, ∏ v : V, if v ∈ e.1 then f v e else 1 := by
  classical
  have h1 : ∀ v : V, (∏ e : (simpleGraphTensorGraph G).incidentEdges v, f v e.1) =
      ∏ e : G.edgeSet, if v ∈ e.1 then f v e else 1 := by
    intro v
    rw [Finset.prod_coe_sort ((simpleGraphTensorGraph G).incidentEdges v) (fun e ↦ f v e),
      ← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext e; simp [TensorGraph.mem_incidentEdges]
  simp_rw [h1]; exact Finset.prod_comm

private theorem prod_mem_sym2_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {u w : V} (h : u ≠ w) (g : V → ℝ) :
    (∏ v : V, if v ∈ s(u, w) then g v else 1) = g u * g w := by
  rw [← Finset.prod_filter]
  have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
    ext v; simp [Sym2.mem_iff]
  rw [hfilt, Finset.prod_pair h]

/-- Full contraction of `isingTensorNetwork G β` equals the ferromagnetic Ising edge-product
partition sum over all spin configurations `σ : V → Bool` (`exp.tex:33`). -/
theorem isingTensorNetwork_eval_eq_sum_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] {β : ℝ} (hβ : 0 ≤ β)
    (i_empty : (e : (isingTensorNetwork G β).graph.uncontractedEdges) →
      Fin ((isingTensorNetwork G β).modeSize e.1)) :
    (isingTensorNetwork G β).eval i_empty =
      ∑ σ : V → Bool, ∏ e : G.edgeSet, isingEdgeBoltzmann β σ e.1 := by
  classical
  rw [TensorNetwork.eval_def]
  let eqB : ((e : (isingTensorNetwork G β).graph.contractedEdges) →
      Fin ((isingTensorNetwork G β).modeSize e.1)) ≃ (G.edgeSet → Bool) :=
    { toFun := fun α e ↦ finTwoEquiv (Fin.cast (isingTensorNetwork_modeSize G β e)
        (α ⟨e, by simp [isingTensorNetwork_graph, simpleGraphTensorGraph_contractedEdges]⟩))
      invFun := fun γ e ↦ Fin.cast (isingTensorNetwork_modeSize G β e.1).symm
        (finTwoEquiv.symm (γ e.1))
      left_inv := fun α ↦ funext fun ⟨e, he⟩ ↦ by apply Fin.ext; dsimp [Fin.cast]; simp
      right_inv := fun γ ↦ funext fun e ↦ by simp }
  rw [Fintype.sum_equiv eqB _ (fun γ ↦
      ∏ v : V, ∑ i : Bool, ∏ e : (simpleGraphTensorGraph G).incidentEdges v,
        isingEdgeFactor β i (γ e.1)) (fun α ↦ by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [isingTensorNetwork_core_def]
    let eInc : (isingTensorNetwork G β).graph.incidentEdges v ≃
        (simpleGraphTensorGraph G).incidentEdges v :=
      { toFun := fun e ↦ ⟨e.1, isingTensorNetwork_graph G β ▸ e.2⟩
        invFun := fun e ↦ ⟨e.1, (isingTensorNetwork_graph G β).symm ▸ e.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.prod_equiv eInc _ _ fun e ↦ ?_
    congr 1
    let e0 : G.edgeSet := e.1
    have hc : (isingTensorNetwork G β).graph.isContracted e0 := by
      rw [← TensorGraph.not_isUncontracted_iff_isContracted, isingTensorNetwork_graph]
      exact simpleGraphTensorGraph_not_isUncontracted G e0
    rw [combineAssign_of_isContracted (isingTensorNetwork G β) i_empty α v e hc]; rfl)]
  have hprodsum : ∀ γ : G.edgeSet → Bool,
      (∏ v : V, ∑ i : Bool, ∏ e : (simpleGraphTensorGraph G).incidentEdges v,
        isingEdgeFactor β i (γ e.1)) =
      ∑ σ : V → Bool, ∏ v : V, ∏ e : (simpleGraphTensorGraph G).incidentEdges v,
        isingEdgeFactor β (σ v) (γ e.1) :=
    fun γ ↦ Fintype.prod_sum
      (fun v i ↦ ∏ e : (simpleGraphTensorGraph G).incidentEdges v, isingEdgeFactor β i (γ e.1))
  simp_rw [hprodsum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hswap : ∀ γ : G.edgeSet → Bool,
      (∏ v : V, ∏ e : (simpleGraphTensorGraph G).incidentEdges v,
        isingEdgeFactor β (σ v) (γ e.1)) =
      ∏ e : G.edgeSet, ∏ v : V, if v ∈ e.1 then isingEdgeFactor β (σ v) (γ e) else 1 :=
    fun γ ↦ prod_incidentEdges_eq_prod_edges G (fun v e ↦ isingEdgeFactor β (σ v) (γ e))
  simp_rw [hswap]
  have hps : (∏ e : G.edgeSet, ∑ b : Bool,
      ∏ v : V, if v ∈ e.1 then isingEdgeFactor β (σ v) b else 1) =
      ∑ γ : G.edgeSet → Bool, ∏ e : G.edgeSet,
        ∏ v : V, if v ∈ e.1 then isingEdgeFactor β (σ v) (γ e) else 1 :=
    Fintype.prod_sum (fun (e : G.edgeSet) (b : Bool) ↦
      ∏ v : V, if v ∈ e.1 then isingEdgeFactor β (σ v) b else 1)
  rw [← hps]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases e with ⟨⟨u, w⟩, huw⟩
  have heq : ∀ b : Bool,
      (∏ v : V, if v ∈ (⟨s(u, w), huw⟩ : G.edgeSet).1 then
        isingEdgeFactor β (σ v) b else 1) =
      isingEdgeFactor β (σ u) b * isingEdgeFactor β (σ w) b :=
    fun b ↦ prod_mem_sym2_of_ne (G.ne_of_adj huw) (fun v ↦ isingEdgeFactor β (σ v) b)
  simp_rw [heq]
  rw [isingEdgeFactor_dot_eq_exp hβ (σ u) (σ w), isingEdgeBoltzmann_mk]

private theorem sum_adjMatrix_eq_twice_sum_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (g : V → V → ℝ) (hg : ∀ u v, g u v = g v u) :
    (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * g i j) =
      2 * ∑ e : G.edgeSet, Sym2.lift ⟨g, hg⟩ e.1 := by
  classical
  let sAdj : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  let eDart : G.Dart ≃ {p : V × V // p ∈ sAdj} :=
    { toFun := fun d ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hlhs : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * g i j) = ∑ d : G.Dart, g d.fst d.snd := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ G.adjMatrix ℝ p.1 p.2 * g p.1 p.2)]
    have h1 : ∀ p : V × V, G.adjMatrix ℝ p.1 p.2 * g p.1 p.2 =
        if G.Adj p.1 p.2 then g p.1 p.2 else 0 := by
      intro ⟨i, j⟩; rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    change ∑ p ∈ sAdj, g p.1 p.2 = ∑ d : G.Dart, g d.fst d.snd
    rw [← Finset.sum_coe_sort sAdj (fun p : V × V ↦ g p.1 p.2)]
    exact (Fintype.sum_equiv eDart _ (fun p ↦ g p.1.1 p.1.2) (fun _ ↦ rfl)).symm
  have hfib : (∑ d : G.Dart, g d.fst d.snd) =
      ∑ e : G.edgeSet, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
        (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e), Sym2.lift ⟨g, hg⟩ d.edge := by
    symm
    rw [Finset.sum_fiberwise Finset.univ (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (fun d : G.Dart ↦ Sym2.lift ⟨g, hg⟩ d.edge)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases d with ⟨⟨u, w⟩, huw⟩
    exact Sym2.lift_mk _ u w
  have hpair : ∀ e : G.edgeSet,
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦
        (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e), Sym2.lift ⟨g, hg⟩ d.edge) =
      2 * Sym2.lift ⟨g, hg⟩ e.1 := by
    intro e
    rcases e with ⟨⟨u, w⟩, huw⟩
    let d0 : G.Dart := ⟨(u, w), huw⟩
    have hfib_eq : Finset.univ.filter (fun d : G.Dart ↦
        (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨s(u, w), huw⟩) = {d0, d0.symm} := by
      ext d
      have hmem := Finset.ext_iff.mp (SimpleGraph.Dart.edge_fiber d0) d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff] at hmem ⊢
      exact hmem
    have hne_dart : d0 ≠ d0.symm := fun h ↦
      huw.ne (congrArg (fun x : G.Dart ↦ x.toProd.1) h)
    rw [hfib_eq, Finset.sum_pair hne_dart]
    have hd0 : d0.edge = s(u, w) := rfl
    have hd0s : d0.symm.edge = s(u, w) := d0.edge_symm
    rw [hd0, hd0s]; ring
  rw [hlhs, hfib, Finset.sum_congr rfl fun e _ ↦ hpair e, ← Finset.mul_sum]

private theorem isingPartition_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition β J h = ∑ ω : V → Bool, isingBoltzmannWeight β J h ω := by
  rw [isingPartition_def]
  exact congrArg (fun inst ↦ @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) inst)
    (isingBoltzmannWeight β J h)) (Subsingleton.elim _ _)

/-- Full contraction of `isingTensorNetwork G β` equals `PaperLib`'s Ising partition function
`isingPartition β (G.adjMatrix ℝ) 0` for ferromagnetic inverse temperatures `0 ≤ β`
(`exp.tex:31-47`). -/
theorem isingTensorNetwork_eval_eq_isingPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    {β : ℝ} (hβ : 0 ≤ β)
    (i_empty : (e : (isingTensorNetwork G β).graph.uncontractedEdges) →
      Fin ((isingTensorNetwork G β).modeSize e.1)) :
    (isingTensorNetwork G β).eval i_empty = isingPartition β (G.adjMatrix ℝ) 0 := by
  rw [isingTensorNetwork_eval_eq_sum_prod G hβ i_empty, isingPartition_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hg : ∀ u v : V, isingSpin (σ u) * isingSpin (σ v) = isingSpin (σ v) * isingSpin (σ u) :=
    fun u v ↦ mul_comm _ _
  have hsum : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * isingSpin (σ i) * isingSpin (σ j)) =
      2 * ∑ e : G.edgeSet, Sym2.lift
        ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v), hg⟩ e.1 := by
    simp_rw [fun i j ↦ mul_assoc (G.adjMatrix ℝ i j) (isingSpin (σ i)) (isingSpin (σ j))]
    exact sum_adjMatrix_eq_twice_sum_edgeSet G _ hg
  have hexp : -β * (-(1 / 2 : ℝ) *
      ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * isingSpin (σ i) * isingSpin (σ j)) =
      ∑ e : G.edgeSet, β * Sym2.lift
        ⟨fun u v ↦ isingSpin (σ u) * isingSpin (σ v), hg⟩ e.1 := by
    rw [hsum, ← Finset.mul_sum]; ring
  rw [hexp, Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases e with ⟨⟨u, w⟩, _⟩
  rw [isingEdgeBoltzmann_mk, Sym2.lift_mk, mul_assoc]

end EvalIdentities

/-! ### 4. Concrete Witness (`K₂ = completeGraph (Fin 2)`) -/

section ConcreteWitness

/-- Concrete nontrivial evaluation on `K₂ = SimpleGraph.completeGraph (Fin 2)`: both the tensor
network contraction and `isingPartition β ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0`
equal `4 * cosh β` for `0 ≤ β`. -/
theorem isingTensorNetwork_completeGraph_fin_two_eval {β : ℝ} (hβ : 0 ≤ β) :
    (isingTensorNetwork (SimpleGraph.completeGraph (Fin 2)) β).eval
        (isingEmptyAssign (SimpleGraph.completeGraph (Fin 2)) β) = 4 * Real.cosh β ∧
    isingPartition β ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0 = 4 * Real.cosh β := by
  have heval := isingTensorNetwork_eval_eq_isingPartition (SimpleGraph.completeGraph (Fin 2)) hβ
    (isingEmptyAssign (SimpleGraph.completeGraph (Fin 2)) β)
  have hpart : isingPartition β ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0 =
      4 * Real.cosh β := by
    rw [isingPartition_eq_sum]
    let eqBool : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun σ ↦ (σ 0, σ 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun σ ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv eqBool _
      (fun p ↦ isingBoltzmannWeight β ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0
        (eqBool.symm p))
      (fun σ ↦ congrArg (isingBoltzmannWeight _ _ _) (eqBool.left_inv σ).symm)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hweight : ∀ a b : Bool,
        isingBoltzmannWeight β ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) 0
          (eqBool.symm (a, b)) = Real.exp (β * isingSpin a * isingSpin b) := by
      intro a b
      rw [isingBoltzmannWeight_def, isingHamiltonian_def]
      simp only [Fin.sum_univ_two, SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top,
        SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add,
        Fin.isValue, Fin.reduceEq, not_false_eq_true, one_mul, add_zero, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero, eqBool, Equiv.coe_fn_symm_mk]
      congr 1; ring
    simp only [hweight, isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg]
    rw [Real.cosh_eq]; ring
  exact ⟨heval.trans hpart, hpart⟩

end ConcreteWitness

end Papers.arxiv_2406_09769
