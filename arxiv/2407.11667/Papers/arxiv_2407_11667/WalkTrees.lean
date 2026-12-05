module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2407_11667.WalkDiagrams

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Walk Tree Diagrams, `(E, V)` Plane Bounds, and Minimal Tree Enumeration

This module formalizes normalized heterogeneous loopless walk diagrams (`HeteroWalkDiagram`), the
bipartite walk-edge incidence graph (`HeteroWalkDiagram.incGraph`), the Section 4.1 `(E, V)` plane
bounds and tree-diagram characterizations, and the minimal walk-tree enumeration (`2 ^ (k - 1)`) of
`arXiv:2407.11667` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.11667».HeteroWalkDiagram`,
  `Papers.«arxiv-2407.11667».walkDiagramEquivHeteroConst`,
  `Papers.«arxiv-2407.11667».HeteroWalkDiagram.incGraph`,
  `Papers.«arxiv-2407.11667».HeteroWalkDiagram.IsMaxTreeDiagram.incGraph_isTree_and_card_walkEdges`:
  normalized heterogeneous loopless walk diagrams, constant-step equivalence, and incidence tree
  characterization.
- `Papers.«arxiv-2407.11667».WalkDiagram.one_le_edgeCard`,
  `Papers.«arxiv-2407.11667».WalkDiagram.V_le_edgeCard_add_one`,
  `Papers.«arxiv-2407.11667».WalkDiagram.isTreeDiagram_iff_isTree`,
  `Papers.«arxiv-2407.11667».WalkDiagram.edgeCard_le_max`,
  `Papers.«arxiv-2407.11667».WalkDiagram.isMaxTreeDiagram_iff`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsMaxTreeDiagram.isTreeDiagram`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsMinTreeDiagram.isTreeDiagram`: Section 4.1 `(E, V)`
  bounds and tree-diagram characterizations.
- `Papers.«arxiv-2407.11667».minWalkTreeEquiv`,
  `Papers.«arxiv-2407.11667».card_minWalkTreeDiagrams`,
  `Papers.«arxiv-2407.11667».sum_minWalkTreeDiagrams_prod_mult`,
  `Papers.«arxiv-2407.11667».WalkDiagram.IsMinTreeDiagram.edgeFinset_eq`: minimal walk-tree
  bijection with `Fin (k - 1) → Bool` (`2 ^ (k - 1)` diagrams) and multiplicity sum.

## Source correspondence

`LTWT-06-26.tex`:
- Section 4.1 `(E, V)` classification and minimal/maximal tree bounds (pp. 23–25), `(2.10)`,
  `(2.17)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_11667

open Function
open scoped BigOperators

/-! ### 1. Heterogeneous Walk Diagrams and Constant-Length Equivalence -/

section HeteroWalkDiagramDef

/-- Normalized heterogeneous loopless walk diagram on `k` walks with step counts `r : Fin k → ℕ`,
having `V` canonically ordered vertices labeled `0, ..., V - 1` by first appearance across
lexicographically ordered `(j, t) : (j : Fin k) × Fin (r j + 1)`. -/
structure HeteroWalkDiagram {k : ℕ} (r : Fin k → ℕ) where
  /-- Number of distinct vertices in the diagram. -/
  V : ℕ
  /-- Vertex assignment along the `j`-th walk of `r j` steps (`r j + 1` vertices). -/
  vmap : ∀ j : Fin k, Fin (r j + 1) → Fin V
  /-- Surjectivity onto `Fin V`. -/
  surj : Function.Surjective (fun p : (j : Fin k) × Fin (r j + 1) ↦ vmap p.1 p.2)
  /-- Canonical first-appearance ordering across `finSigmaFinEquiv`. -/
  canonical : IsCanonicalSeq (fun i : Fin (∑ j : Fin k, (r j + 1)) ↦
    vmap (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
  /-- Loopless condition: consecutive vertices along every walk are distinct. -/
  loopless : ∀ (j : Fin k) (t : Fin (r j)), vmap j t.castSucc ≠ vmap j t.succ

/-- Extensionality for `HeteroWalkDiagram r` via equality of `V` and heterogeneous equality of
`vmap`. -/
theorem HeteroWalkDiagram.ext {k : ℕ} {r : Fin k → ℕ} {D₁ D₂ : HeteroWalkDiagram r}
    (hV : D₁.V = D₂.V) (hv : HEq D₁.vmap D₂.vmap) : D₁ = D₂ := by
  cases D₁
  cases D₂
  dsimp only at hV hv
  subst hV
  cases hv
  rfl

/-- Vertex count upper bound `D.V ≤ ∑ j, (r j + 1)` from surjectivity. -/
theorem HeteroWalkDiagram.V_le {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    D.V ≤ ∑ j : Fin k, (r j + 1) := by
  simpa only [Fintype.card_fin, Fintype.card_sigma] using
    Fintype.card_le_of_surjective _ D.surj

/-- Equivalence between `HeteroWalkDiagram r` and its bounded Sigma representation. -/
def heteroWalkDiagramEquivSigma {k : ℕ} (r : Fin k → ℕ) :
    HeteroWalkDiagram r ≃
      { p : Σ V : Fin ((∑ j : Fin k, (r j + 1)) + 1), (∀ j : Fin k, Fin (r j + 1) → Fin V.1) //
        Function.Surjective (fun q : (j : Fin k) × Fin (r j + 1) ↦ p.2 q.1 q.2) ∧
          IsCanonicalSeq (fun i : Fin (∑ j : Fin k, (r j + 1)) ↦
            p.2 (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2) ∧
          ∀ (j : Fin k) (t : Fin (r j)), p.2 j t.castSucc ≠ p.2 j t.succ } where
  toFun D := ⟨⟨⟨D.V, Nat.lt_succ_of_le D.V_le⟩, D.vmap⟩, D.surj, D.canonical, D.loopless⟩
  invFun p := ⟨p.1.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality for `HeteroWalkDiagram r`. -/
instance instDecidableEqHeteroWalkDiagram {k : ℕ} (r : Fin k → ℕ) :
    DecidableEq (HeteroWalkDiagram r) :=
  Equiv.decidableEq (heteroWalkDiagramEquivSigma r)

/-- Finite enumeration instance for `HeteroWalkDiagram r`. -/
instance instFintypeHeteroWalkDiagram {k : ℕ} (r : Fin k → ℕ) :
    Fintype (HeteroWalkDiagram r) :=
  Fintype.ofEquiv _ (heteroWalkDiagramEquivSigma r).symm

/-- Underlying simple graph `G(D)` on `Fin D.V` of a heterogeneous walk diagram `D`. -/
def HeteroWalkDiagram.graph {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    SimpleGraph (Fin D.V) where
  Adj u v := ∃ (j : Fin k) (t : Fin (r j)), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v)
  symm := ⟨fun _ _ ⟨j, t, h⟩ ↦ ⟨j, t, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨j, t, h⟩ ↦ D.loopless j t (by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm)⟩

/-- Adjacency characterization for `HeteroWalkDiagram.graph`. -/
@[simp, grind =]
theorem HeteroWalkDiagram.graph_adj_iff {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (u v : Fin D.V) :
    D.graph.Adj u v ↔
      ∃ (j : Fin k) (t : Fin (r j)), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v) := by
  rfl

/-- Decidability of adjacency in `HeteroWalkDiagram.graph`. -/
instance instDecidableRelHeteroWalkDiagramGraphAdj {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) : DecidableRel D.graph.Adj :=
  fun u v ↦ decidable_of_iff
    (∃ (j : Fin k) (t : Fin (r j)), s(D.vmap j t.castSucc, D.vmap j t.succ) = s(u, v))
    (D.graph_adj_iff u v).symm

/-- Multiplicity `m(e)` of unordered vertex pair `e : Sym2 (Fin D.V)` across all steps of `D`. -/
def HeteroWalkDiagram.mult {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (e : Sym2 (Fin D.V)) : ℕ :=
  ((Finset.univ : Finset ((j : Fin k) × Fin (r j))).filter
    (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e)).card

/-- Definitional unfolding of `HeteroWalkDiagram.mult`. -/
theorem HeteroWalkDiagram.mult_def {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (e : Sym2 (Fin D.V)) :
    D.mult e = ((Finset.univ : Finset ((j : Fin k) × Fin (r j))).filter
      (fun p ↦ s(D.vmap p.1 p.2.castSucc, D.vmap p.1 p.2.succ) = e)).card := by
  rfl

/-- Simple edge set traversed by the `j`-th walk of `D`. -/
def HeteroWalkDiagram.walkEdges {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) (j : Fin k) :
    Finset (Sym2 (Fin D.V)) :=
  Finset.univ.image (fun t : Fin (r j) ↦ s(D.vmap j t.castSucc, D.vmap j t.succ))

/-- Definitional unfolding of `HeteroWalkDiagram.walkEdges`. -/
theorem HeteroWalkDiagram.walkEdges_def {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (j : Fin k) :
    D.walkEdges j =
      Finset.univ.image (fun t : Fin (r j) ↦ s(D.vmap j t.castSucc, D.vmap j t.succ)) := by
  rfl

/-- Walk `j` traverses at most `r j` distinct simple edges. -/
theorem HeteroWalkDiagram.card_walkEdges_le {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (j : Fin k) : (D.walkEdges j).card ≤ r j := by
  rw [D.walkEdges_def]
  exact Finset.card_image_le.trans (by simp)

/-- Every edge of `D.walkEdges j` belongs to `D.graph.edgeFinset`. -/
theorem HeteroWalkDiagram.walkEdges_subset_edgeFinset {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (j : Fin k) :
    D.walkEdges j ⊆ D.graph.edgeFinset := by
  intro e he
  rw [D.walkEdges_def, Finset.mem_image] at he
  obtain ⟨t, _, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (D.graph_adj_iff _ _).mpr ⟨j, t, rfl⟩

/-- `D.graph.edgeFinset` is the union of `D.walkEdges j` over all `j : Fin k`. -/
theorem HeteroWalkDiagram.edgeFinset_eq_biUnion_walkEdges {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) :
    D.graph.edgeFinset = Finset.univ.biUnion D.walkEdges := by
  ext e
  rcases e with ⟨u, v⟩
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, D.graph_adj_iff,
    Finset.mem_biUnion, Finset.mem_univ, true_and, D.walkEdges_def, Finset.mem_image]

/-- Walk-connectivity graph on `Fin k` for a heterogeneous walk diagram. -/
def HeteroWalkDiagram.stepGraph {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    SimpleGraph (Fin k) where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `HeteroWalkDiagram.stepGraph`. -/
@[simp, grind =]
theorem HeteroWalkDiagram.stepGraph_adj_iff {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (j₁ j₂ : Fin k) :
    D.stepGraph.Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂) := by
  rfl

/-- Decidability of adjacency in `HeteroWalkDiagram.stepGraph`. -/
instance instDecidableRelHeteroWalkDiagramStepGraphAdj {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) : DecidableRel D.stepGraph.Adj :=
  fun j₁ j₂ ↦ decidable_of_iff
    (j₁ ≠ j₂ ∧ ¬Disjoint (D.walkEdges j₁) (D.walkEdges j₂))
    (D.stepGraph_adj_iff j₁ j₂).symm

/-- A heterogeneous walk diagram `D` is e-connected when `D.stepGraph` is connected. -/
def HeteroWalkDiagram.IsEConnected {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) : Prop :=
  D.stepGraph.Connected

/-- Definitional unfolding of `HeteroWalkDiagram.IsEConnected`. -/
theorem HeteroWalkDiagram.isEConnected_def {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    D.IsEConnected = D.stepGraph.Connected := by
  rfl

/-- Equivalence characterization of `HeteroWalkDiagram.IsEConnected`. -/
@[simp, grind =]
theorem HeteroWalkDiagram.isEConnected_iff {k : ℕ} {r : Fin k → ℕ} {D : HeteroWalkDiagram r} :
    D.IsEConnected ↔ D.stepGraph.Connected := by
  rfl

/-- Decidability of `HeteroWalkDiagram.IsEConnected`. -/
instance instDecidablePredHeteroIsEConnected {k : ℕ} (r : Fin k → ℕ) :
    DecidablePred (HeteroWalkDiagram.IsEConnected (r := r)) :=
  fun D ↦ decidable_of_iff D.stepGraph.Connected D.isEConnected_iff.symm

/-- A heterogeneous walk diagram `D` is a maximal tree-type diagram when it is e-connected with
`V = (∑ j, r j) - k + 2` vertices and `E = (∑ j, r j) - k + 1` edges. -/
def HeteroWalkDiagram.IsMaxTreeDiagram {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) : Prop :=
  D.IsEConnected ∧ D.V = (∑ j : Fin k, r j) - k + 2 ∧
    D.graph.edgeFinset.card = (∑ j : Fin k, r j) - k + 1

/-- Definitional unfolding of `HeteroWalkDiagram.IsMaxTreeDiagram`. -/
theorem HeteroWalkDiagram.isMaxTreeDiagram_def {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    D.IsMaxTreeDiagram =
      (D.IsEConnected ∧ D.V = (∑ j : Fin k, r j) - k + 2 ∧
        D.graph.edgeFinset.card = (∑ j : Fin k, r j) - k + 1) := by
  rfl

/-- Decidability of `HeteroWalkDiagram.IsMaxTreeDiagram`. -/
instance instDecidablePredHeteroIsMaxTreeDiagram {k : ℕ} (r : Fin k → ℕ) :
    DecidablePred (HeteroWalkDiagram.IsMaxTreeDiagram (r := r)) :=
  fun D ↦ decidable_of_iff
    (D.IsEConnected ∧ D.V = (∑ j : Fin k, r j) - k + 2 ∧
      D.graph.edgeFinset.card = (∑ j : Fin k, r j) - k + 1)
    (by rw [D.isMaxTreeDiagram_def])

private lemma finSigma_const_eq_finProd {k m : ℕ} (j : Fin k) (t : Fin m) :
    (finSigmaFinEquiv (n := fun _ : Fin k ↦ m) ⟨j, t⟩ : ℕ) = (finProdFinEquiv (j, t) : ℕ) := by
  rw [finSigmaFinEquiv_apply]
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma isCanonicalSeq_const_iff {k m V : ℕ} (vmap : Fin k → Fin m → Fin V) :
    IsCanonicalSeq (fun i : Fin (∑ _ : Fin k, m) ↦
        vmap (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2) ↔
      IsCanonicalSeq (fun i : Fin (k * m) ↦ Function.uncurry vmap (finProdFinEquiv.symm i)) := by
  have hsum : (∑ _ : Fin k, m) = k * m := by simp
  let e : Fin (∑ _ : Fin k, m) ≃ Fin (k * m) := finCongr hsum
  have he : ∀ i : Fin (∑ _ : Fin k, m),
      finProdFinEquiv.symm (e i) =
        ((finSigmaFinEquiv.symm i).1, (finSigmaFinEquiv.symm i).2) := fun i ↦ by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨⟨j, t⟩, rfl⟩ := finSigmaFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    exact Fin.ext (finSigma_const_eq_finProd j t)
  simp only [isCanonicalSeq_iff]
  constructor
  · intro h idx u hu
    obtain ⟨j, hj, hfj⟩ := h (e.symm idx) u (by
      have h1 := he (e.symm idx)
      rw [e.apply_symm_apply] at h1
      simpa [h1] using hu)
    refine ⟨e j, Fin.lt_def.mpr (by simpa [e] using Fin.lt_def.mp hj), ?_⟩
    simpa [he j] using hfj
  · intro h i u hu
    obtain ⟨j, hj, hfj⟩ := h (e i) u (by simpa [he i] using hu)
    refine ⟨e.symm j, Fin.lt_def.mpr (by simpa [e] using Fin.lt_def.mp hj), ?_⟩
    have h1 := he (e.symm j)
    rw [e.apply_symm_apply] at h1
    simpa [h1] using hfj

/-- Canonical equivalence between homogeneous `WalkDiagram k q` and `HeteroWalkDiagram` at constant
step length `fun _ : Fin k ↦ q`. -/
def walkDiagramEquivHeteroConst (k q : ℕ) :
    WalkDiagram k q ≃ HeteroWalkDiagram (fun _ : Fin k ↦ q) where
  toFun D :=
    { V := D.V
      vmap := D.vmap
      surj := fun v ↦ let ⟨⟨j, t⟩, h⟩ := D.surj v; ⟨⟨j, t⟩, h⟩
      canonical := (isCanonicalSeq_const_iff D.vmap).mpr D.canonical
      loopless := D.loopless }
  invFun D :=
    { V := D.V
      vmap := D.vmap
      surj := fun v ↦ let ⟨⟨j, t⟩, h⟩ := D.surj v; ⟨(j, t), h⟩
      canonical := (isCanonicalSeq_const_iff D.vmap).mp D.canonical
      loopless := D.loopless }
  left_inv _ := rfl
  right_inv _ := rfl

/-- `walkDiagramEquivHeteroConst` preserves the vertex count `V`. -/
@[simp, grind =]
theorem walkDiagramEquivHeteroConst_V {k q : ℕ} (D : WalkDiagram k q) :
    (walkDiagramEquivHeteroConst k q D).V = D.V := by
  rfl

private lemma walkDiagramEquivHeteroConst_edgeFinset_eq {k q : ℕ} (D : WalkDiagram k q) :
    let D' : HeteroWalkDiagram (fun _ : Fin k ↦ q) :=
      ⟨D.V, D.vmap, (walkDiagramEquivHeteroConst k q D).surj,
        (walkDiagramEquivHeteroConst k q D).canonical, D.loopless⟩
    D'.graph.edgeFinset = D.graph.edgeFinset := by
  intro D'
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    HeteroWalkDiagram.graph_adj_iff, WalkDiagram.graph_adj_iff]
  rfl

private lemma walkDiagramEquivHeteroConst_mult_eq {k q : ℕ} (D : WalkDiagram k q)
    (e : Sym2 (Fin D.V)) :
    let D' : HeteroWalkDiagram (fun _ : Fin k ↦ q) :=
      ⟨D.V, D.vmap, (walkDiagramEquivHeteroConst k q D).surj,
        (walkDiagramEquivHeteroConst k q D).canonical, D.loopless⟩
    D'.mult e = D.mult e := by
  intro D'
  rw [HeteroWalkDiagram.mult_def, WalkDiagram.mult_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ by simpa [D'] using hp)
    (fun ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    (fun ⟨j, t⟩ hp ↦ ⟨⟨j, t⟩, by simpa [D'] using hp, rfl⟩)

/-- `walkDiagramEquivHeteroConst` preserves `graph.edgeFinset.card`. -/
@[simp, grind =]
theorem walkDiagramEquivHeteroConst_edgeCard {k q : ℕ} (D : WalkDiagram k q) :
    (walkDiagramEquivHeteroConst k q D).graph.edgeFinset.card = D.graph.edgeFinset.card := by
  change (HeteroWalkDiagram.mk D.V D.vmap _ _ _).graph.edgeFinset.card = D.graph.edgeFinset.card
  rw [walkDiagramEquivHeteroConst_edgeFinset_eq D]

/-- `walkDiagramEquivHeteroConst` preserves `stepGraph`. -/
@[simp, grind =]
theorem walkDiagramEquivHeteroConst_stepGraph {k q : ℕ} (D : WalkDiagram k q) :
    (walkDiagramEquivHeteroConst k q D).stepGraph = D.stepGraph := by
  ext j₁ j₂
  rw [HeteroWalkDiagram.stepGraph_adj_iff, WalkDiagram.stepGraph_adj_iff]
  let D' : HeteroWalkDiagram (fun _ : Fin k ↦ q) :=
    ⟨D.V, D.vmap, (walkDiagramEquivHeteroConst k q D).surj,
      (walkDiagramEquivHeteroConst k q D).canonical, D.loopless⟩
  change (j₁ ≠ j₂ ∧ ¬Disjoint (D'.walkEdges j₁) (D'.walkEdges j₂)) ↔ _
  rw [HeteroWalkDiagram.walkEdges_def, HeteroWalkDiagram.walkEdges_def,
    WalkDiagram.walkEdges_def, WalkDiagram.walkEdges_def]

/-- `walkDiagramEquivHeteroConst` preserves `IsEConnected`. -/
@[grind =]
theorem walkDiagramEquivHeteroConst_isEConnected_iff {k q : ℕ} (D : WalkDiagram k q) :
    (walkDiagramEquivHeteroConst k q D).IsEConnected ↔ D.IsEConnected := by
  rw [HeteroWalkDiagram.isEConnected_iff, WalkDiagram.isEConnected_iff,
    walkDiagramEquivHeteroConst_stepGraph]

/-- `walkDiagramEquivHeteroConst` preserves edge-multiplicity products over `edgeFinset`. -/
theorem walkDiagramEquivHeteroConst_prod_mult {k q : ℕ} {M : Type*} [CommMonoid M]
    (D : WalkDiagram k q) (f : ℕ → M) :
    (∏ e ∈ (walkDiagramEquivHeteroConst k q D).graph.edgeFinset,
      f ((walkDiagramEquivHeteroConst k q D).mult e)) =
      ∏ e ∈ D.graph.edgeFinset, f (D.mult e) := by
  let D' : HeteroWalkDiagram (fun _ : Fin k ↦ q) :=
    ⟨D.V, D.vmap, (walkDiagramEquivHeteroConst k q D).surj,
      (walkDiagramEquivHeteroConst k q D).canonical, D.loopless⟩
  change (∏ e ∈ D'.graph.edgeFinset, f (D'.mult e)) = ∏ e ∈ D.graph.edgeFinset, f (D.mult e)
  rw [walkDiagramEquivHeteroConst_edgeFinset_eq D]
  exact Finset.prod_congr rfl fun e _ ↦ congrArg f (walkDiagramEquivHeteroConst_mult_eq D e)

/-- `walkDiagramEquivHeteroConst` preserves `IsMaxTreeDiagram`. -/
@[simp, grind =]
theorem walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff {k q : ℕ} (D : WalkDiagram k q) :
    (walkDiagramEquivHeteroConst k q D).IsMaxTreeDiagram ↔ D.IsMaxTreeDiagram := by
  rw [HeteroWalkDiagram.isMaxTreeDiagram_def, WalkDiagram.isMaxTreeDiagram_def,
    walkDiagramEquivHeteroConst_isEConnected_iff, walkDiagramEquivHeteroConst_edgeCard,
    walkDiagramEquivHeteroConst_V]
  have hsub : (∑ _ : Fin k, q) - k = k * (q - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hsub]

end HeteroWalkDiagramDef

/-! ### 2. Section 4.1 `(E, V)` Plane Bounds and Walk-Edge Incidence Graph -/

section PlaneBounds

private lemma card_le_edgeCard_add_one_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at h

private lemma isTree_iff_connected_and_edgeCard {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

/-- Bipartite walk-edge incidence graph on `Fin k ⊕ D.graph.edgeFinset` where walk `j` is adjacent
to edge `e` iff `e.1 ∈ D.walkEdges j`. -/
def HeteroWalkDiagram.incGraph {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    SimpleGraph (Fin k ⊕ D.graph.edgeFinset) where
  Adj x y := match x, y with
    | Sum.inl j, Sum.inr e => e.1 ∈ D.walkEdges j
    | Sum.inr e, Sum.inl j => e.1 ∈ D.walkEdges j
    | _, _ => False
  symm := ⟨by rintro (j | e) (j' | e') h <;> exact h⟩
  loopless := ⟨by rintro (j | e) h <;> exact h⟩

/-- Adjacency `(Sum.inl j) ~ (Sum.inr e)` in `D.incGraph` iff `e.1 ∈ D.walkEdges j`. -/
@[simp, grind =]
theorem HeteroWalkDiagram.incGraph_adj_inl_inr {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (j : Fin k) (e : D.graph.edgeFinset) :
    D.incGraph.Adj (Sum.inl j) (Sum.inr e) ↔ e.1 ∈ D.walkEdges j := by
  rfl

/-- Adjacency `(Sum.inr e) ~ (Sum.inl j)` in `D.incGraph` iff `e.1 ∈ D.walkEdges j`. -/
@[simp, grind =]
theorem HeteroWalkDiagram.incGraph_adj_inr_inl {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (e : D.graph.edgeFinset) (j : Fin k) :
    D.incGraph.Adj (Sum.inr e) (Sum.inl j) ↔ e.1 ∈ D.walkEdges j := by
  rfl

/-- Walk vertices `Sum.inl j₁` and `Sum.inl j₂` are never adjacent in `D.incGraph`. -/
@[simp]
theorem HeteroWalkDiagram.not_incGraph_adj_inl_inl {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (j₁ j₂ : Fin k) :
    ¬ D.incGraph.Adj (Sum.inl j₁) (Sum.inl j₂) := by
  exact not_false

/-- Edge vertices `Sum.inr e₁` and `Sum.inr e₂` are never adjacent in `D.incGraph`. -/
@[simp]
theorem HeteroWalkDiagram.not_incGraph_adj_inr_inr {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (e₁ e₂ : D.graph.edgeFinset) :
    ¬ D.incGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := by
  exact not_false

/-- Decidable adjacency on `HeteroWalkDiagram.incGraph`. -/
instance HeteroWalkDiagram.instDecidableRelIncGraphAdj {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) : DecidableRel D.incGraph.Adj := by
  rintro (j | e) (j' | e')
  · exact isFalse (D.not_incGraph_adj_inl_inl j j')
  · exact decidable_of_iff (e'.1 ∈ D.walkEdges j) (D.incGraph_adj_inl_inr j e').symm
  · exact decidable_of_iff (e.1 ∈ D.walkEdges j') (D.incGraph_adj_inr_inl e j').symm
  · exact isFalse (D.not_incGraph_adj_inr_inr e e')

private lemma card_edgeFinset_incGraph {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r) :
    D.incGraph.edgeFinset.card = ∑ j : Fin k, (D.walkEdges j).card := by
  let S : Finset (Σ j : Fin k, {e : Sym2 (Fin D.V) // e ∈ D.walkEdges j}) := Finset.univ
  have hS_card : S.card = ∑ j : Fin k, (D.walkEdges j).card := by
    simp only [S, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe]
  rw [← hS_card]
  symm
  refine Finset.card_bij
    (fun p _ ↦ s(Sum.inl p.1, Sum.inr ⟨p.2.1, D.walkEdges_subset_edgeFinset p.1 p.2.2⟩))
    (fun p _ ↦ SimpleGraph.mem_edgeFinset.mpr p.2.2)
    (fun ⟨j₁, e₁, he₁⟩ _ ⟨j₂, e₂, he₂⟩ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · injection h1 with hj
        subst hj
        injection h2 with he
        obtain rfl : e₁ = e₂ := congrArg Subtype.val he
        rfl
      · cases h1)
    (fun f hf ↦ ?_)
  rcases f with ⟨x, y⟩
  have hadj : D.incGraph.Adj x y := SimpleGraph.mem_edgeFinset.mp hf
  rcases x with j | e <;> rcases y with j' | e'
  · cases hadj
  · exact ⟨⟨j, e'.1, hadj⟩, Finset.mem_univ _, rfl⟩
  · exact ⟨⟨j', e.1, hadj⟩, Finset.mem_univ _, Sym2.eq_swap⟩
  · cases hadj

private lemma connected_incGraph {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} {D : HeteroWalkDiagram r}
    (hD : D.IsEConnected) : D.incGraph.Connected := by
  let j₀ : Fin k := ⟨0, hk⟩
  have hstep : ∀ {a b : Fin k}, D.stepGraph.Adj a b →
      D.incGraph.Reachable (Sum.inl a) (Sum.inl b) := fun {a b} hab ↦ by
    obtain ⟨e, hea, heb⟩ := Finset.not_disjoint_iff.mp ((D.stepGraph_adj_iff a b).mp hab).2
    let e' : D.graph.edgeFinset := ⟨e, D.walkEdges_subset_edgeFinset a hea⟩
    have ha' : D.incGraph.Adj (Sum.inl a) (Sum.inr e') := hea
    have hb' : D.incGraph.Adj (Sum.inl b) (Sum.inr e') := heb
    exact ha'.reachable.trans hb'.reachable.symm
  have hwalk : ∀ {a b : Fin k}, D.stepGraph.Walk a b →
      D.incGraph.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b w
    induction w with
    | nil => exact .rfl
    | cons hab _ ih => exact (hstep hab).trans ih
  have hinl : ∀ j : Fin k, D.incGraph.Reachable (Sum.inl j₀) (Sum.inl j) := fun j ↦
    let ⟨w⟩ := hD.preconnected j₀ j
    hwalk w
  have hreach : ∀ x : Fin k ⊕ D.graph.edgeFinset, D.incGraph.Reachable (Sum.inl j₀) x := by
    rintro (j | e)
    · exact hinl j
    · have he : e.1 ∈ Finset.univ.biUnion D.walkEdges := by
        rw [← D.edgeFinset_eq_biUnion_walkEdges]; exact e.2
      obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp he
      have hadj : D.incGraph.Adj (Sum.inl j) (Sum.inr e) := hje
      exact (hinl j).trans hadj.reachable
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨Sum.inl j₀⟩ }

private lemma HeteroWalkDiagram.graph_reachable_vmap {k : ℕ} {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) (j : Fin k) (t : Fin (r j + 1)) :
    D.graph.Reachable (D.vmap j 0) (D.vmap j t) := by
  obtain ⟨m, hm⟩ := t
  induction m with
  | zero => exact .rfl
  | succ m ih =>
    let t' : Fin (r j) := ⟨m, by omega⟩
    exact (ih (Nat.lt_of_succ_lt hm)).trans ((D.graph_adj_iff _ _).mpr ⟨j, t', rfl⟩).reachable

/-- If `D : HeteroWalkDiagram r` is e-connected and `1 ≤ k`, then `D.graph` is connected. -/
theorem HeteroWalkDiagram.graph_connected_of_isEConnected {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    {D : HeteroWalkDiagram r} (hD : D.IsEConnected) : D.graph.Connected := by
  let j₀ : Fin k := ⟨0, hk⟩
  have hwalk_conn : ∀ {j₁ j₂ : Fin k}, D.stepGraph.Adj j₁ j₂ →
      D.graph.Reachable (D.vmap j₁ 0) (D.vmap j₂ 0) := fun {j₁ j₂} hadj ↦ by
    obtain ⟨_, hnd⟩ := (D.stepGraph_adj_iff j₁ j₂).mp hadj
    obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
    rw [D.walkEdges_def, Finset.mem_image] at he1 he2
    obtain ⟨t₁, _, ht1⟩ := he1
    obtain ⟨t₂, _, ht2⟩ := he2
    rcases Sym2.eq_iff.mp (ht1.trans ht2.symm) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (D.graph_reachable_vmap j₁ t₁.castSucc).trans
        (h1 ▸ (D.graph_reachable_vmap j₂ t₂.castSucc).symm)
    · exact (D.graph_reachable_vmap j₁ t₁.castSucc).trans
        (h1 ▸ (D.graph_reachable_vmap j₂ t₂.succ).symm)
  have hwalk_reach : ∀ {a b : Fin k}, D.stepGraph.Walk a b →
      D.graph.Reachable (D.vmap a 0) (D.vmap b 0) := by
    intro a b w
    induction w with
    | nil => exact .rfl
    | cons huv _ ih => exact (hwalk_conn huv).trans ih
  have hstep_reach : ∀ j : Fin k, D.graph.Reachable (D.vmap j₀ 0) (D.vmap j 0) := fun j ↦
    let ⟨w⟩ := hD.preconnected j₀ j
    hwalk_reach w
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨D.vmap j₀ 0⟩ }
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := D.surj u
  obtain ⟨⟨j₂, t₂⟩, rfl⟩ := D.surj v
  exact (D.graph_reachable_vmap j₁ t₁).symm.trans
    ((hstep_reach j₁).symm.trans ((hstep_reach j₂).trans (D.graph_reachable_vmap j₂ t₂)))

/-- Vertex-edge bound `D.V ≤ E + 1` for e-connected heterogeneous walk diagrams (`1 ≤ k`). -/
theorem HeteroWalkDiagram.V_le_edgeCard_add_one {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    {D : HeteroWalkDiagram r} (hD : D.IsEConnected) :
    D.V ≤ D.graph.edgeFinset.card + 1 := by
  simpa using card_le_edgeCard_add_one_of_connected D.graph
    (D.graph_connected_of_isEConnected hk hD)

/-- Upper bound `E ≤ (∑ j, r j) - k + 1` on the number of edges of an e-connected heterogeneous
walk diagram (`1 ≤ k`). -/
theorem HeteroWalkDiagram.edgeCard_le_max {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    {D : HeteroWalkDiagram r} (hD : D.IsEConnected) :
    D.graph.edgeFinset.card ≤ (∑ j : Fin k, r j) - k + 1 := by
  have hconn := connected_incGraph hk hD
  have hle := card_le_edgeCard_add_one_of_connected D.incGraph hconn
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_edgeFinset_incGraph] at hle
  have hsum : ∑ j : Fin k, (D.walkEdges j).card ≤ ∑ j : Fin k, r j :=
    Finset.sum_le_sum fun j _ ↦ D.card_walkEdges_le j
  omega

/-- Vertex-count characterization of `HeteroWalkDiagram.IsMaxTreeDiagram` (`1 ≤ k`). -/
theorem HeteroWalkDiagram.isMaxTreeDiagram_iff {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (D : HeteroWalkDiagram r) :
    D.IsMaxTreeDiagram ↔ D.IsEConnected ∧ D.V = (∑ j : Fin k, r j) - k + 2 := by
  rw [D.isMaxTreeDiagram_def]
  refine ⟨fun ⟨hc, hV, _⟩ ↦ ⟨hc, hV⟩, fun ⟨hc, hV⟩ ↦ ⟨hc, hV, ?_⟩⟩
  have h1 := D.V_le_edgeCard_add_one hk hc
  have h2 := D.edgeCard_le_max hk hc
  omega

/-- For any maximal heterogeneous walk-tree diagram `D` (`1 ≤ k`, `∀ i, 1 ≤ r i`), the walk-edge
incidence graph `D.incGraph` is a tree and every walk `j` traverses `r j` distinct edges. -/
theorem HeteroWalkDiagram.IsMaxTreeDiagram.incGraph_isTree_and_card_walkEdges {k : ℕ} (hk : 1 ≤ k)
    {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) {D : HeteroWalkDiagram r} (hD : D.IsMaxTreeDiagram) :
    D.incGraph.IsTree ∧ ∀ j : Fin k, (D.walkEdges j).card = r j := by
  rw [D.isMaxTreeDiagram_def] at hD
  obtain ⟨hc, _, hE⟩ := hD
  have hk_le : k ≤ ∑ j : Fin k, r j := by
    calc k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, r j := Finset.sum_le_sum fun j _ ↦ hr j
  have hconn := connected_incGraph hk hc
  have hle := card_le_edgeCard_add_one_of_connected D.incGraph hconn
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_edgeFinset_incGraph] at hle
  have hsum_le : ∑ j : Fin k, (D.walkEdges j).card ≤ ∑ j : Fin k, r j :=
    Finset.sum_le_sum fun j _ ↦ D.card_walkEdges_le j
  have hsum_eq : ∑ j : Fin k, (D.walkEdges j).card = ∑ j : Fin k, r j := by omega
  refine ⟨(isTree_iff_connected_and_edgeCard D.incGraph).mpr ⟨hconn, ?_⟩, fun j ↦ ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_edgeFinset_incGraph,
      hsum_eq, hE]
    omega
  · exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ D.card_walkEdges_le i).mp hsum_eq j
      (Finset.mem_univ j)

/-- Any walk diagram with `1 ≤ k` and `1 ≤ q` has at least one edge (`1 ≤ E`). -/
theorem WalkDiagram.one_le_edgeCard {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (D : WalkDiagram k q) :
    1 ≤ D.graph.edgeFinset.card := by
  let j₀ : Fin k := ⟨0, hk⟩
  let t₀ : Fin q := ⟨0, hq⟩
  exact Finset.card_pos.mpr ⟨s(D.vmap j₀ t₀.castSucc, D.vmap j₀ t₀.succ),
    SimpleGraph.mem_edgeFinset.mpr ((D.graph_adj_iff _ _).mpr ⟨j₀, t₀, rfl⟩)⟩

/-- For any e-connected walk diagram (`1 ≤ k`), `D.V ≤ E + 1`. -/
theorem WalkDiagram.V_le_edgeCard_add_one {k q : ℕ} (hk : 1 ≤ k) {D : WalkDiagram k q}
    (hD : D.IsEConnected) :
    D.V ≤ D.graph.edgeFinset.card + 1 := by
  simpa using card_le_edgeCard_add_one_of_connected D.graph
    (D.graph_connected_of_isEConnected hk hD)

/-- A walk diagram `D` (`1 ≤ k`) satisfies `D.IsTreeDiagram` iff `D` is e-connected and `D.graph`
is a tree. -/
theorem WalkDiagram.isTreeDiagram_iff_isTree {k q : ℕ} (hk : 1 ≤ k) (D : WalkDiagram k q) :
    D.IsTreeDiagram ↔ D.IsEConnected ∧ D.graph.IsTree := by
  rw [D.isTreeDiagram_iff, isTree_iff_connected_and_edgeCard, Fintype.card_fin]
  exact ⟨fun ⟨hc, hV⟩ ↦ ⟨hc, D.graph_connected_of_isEConnected hk hc, hV.symm⟩,
    fun ⟨hc, _, hV⟩ ↦ ⟨hc, hV.symm⟩⟩

/-- Upper bound `E ≤ k * (q - 1) + 1` on the edge count of any e-connected walk diagram
(`1 ≤ k`, `1 ≤ q`). -/
theorem WalkDiagram.edgeCard_le_max {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) {D : WalkDiagram k q}
    (hD : D.IsEConnected) :
    D.graph.edgeFinset.card ≤ k * (q - 1) + 1 := by
  have _ := hq
  have h := (walkDiagramEquivHeteroConst k q D).edgeCard_le_max hk
    ((walkDiagramEquivHeteroConst_isEConnected_iff D).mpr hD)
  simpa only [walkDiagramEquivHeteroConst_edgeCard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, show k * q - k = k * (q - 1) by
      rw [Nat.mul_sub_left_distrib, mul_one]] using h

/-- Vertex-count characterization of maximal tree-type walk diagrams (`1 ≤ k`, `1 ≤ q`). -/
theorem WalkDiagram.isMaxTreeDiagram_iff {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (D : WalkDiagram k q) :
    D.IsMaxTreeDiagram ↔ D.IsEConnected ∧ D.V = k * (q - 1) + 2 := by
  have _ := hq
  rw [← walkDiagramEquivHeteroConst_isMaxTreeDiagram_iff,
    (walkDiagramEquivHeteroConst k q D).isMaxTreeDiagram_iff hk]
  simp only [walkDiagramEquivHeteroConst_isEConnected_iff, walkDiagramEquivHeteroConst_V,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    show k * q - k = k * (q - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]

/-- Every maximal tree-type walk diagram is a tree-type diagram. -/
theorem WalkDiagram.IsMaxTreeDiagram.isTreeDiagram {k q : ℕ} {D : WalkDiagram k q}
    (h : D.IsMaxTreeDiagram) : D.IsTreeDiagram := by
  rw [WalkDiagram.isMaxTreeDiagram_def] at h
  rw [WalkDiagram.isTreeDiagram_iff]
  exact ⟨h.1, by omega⟩

/-- Every minimal tree-type walk diagram is a tree-type diagram. -/
theorem WalkDiagram.IsMinTreeDiagram.isTreeDiagram {k q : ℕ} {D : WalkDiagram k q}
    (h : D.IsMinTreeDiagram) : D.IsTreeDiagram := by
  rw [WalkDiagram.isMinTreeDiagram_iff] at h
  rw [WalkDiagram.isTreeDiagram_iff]
  exact ⟨h.1, by omega⟩

end PlaneBounds

/-! ### 3. Minimal Walk Tree Enumeration (`2 ^ (k - 1)`) -/

section MinWalkTrees

/-- Every minimal tree-type walk diagram has a single edge `e₀` of multiplicity `k * q`. -/
theorem WalkDiagram.IsMinTreeDiagram.edgeFinset_eq {k q : ℕ} {D : WalkDiagram k q}
    (h : D.IsMinTreeDiagram) :
    ∃ e₀, D.graph.edgeFinset = {e₀} ∧ D.mult e₀ = k * q := by
  rw [WalkDiagram.isMinTreeDiagram_iff] at h
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h.2.2
  refine ⟨e₀, he₀, ?_⟩
  have hsum := D.sum_mult_edgeFinset
  rwa [he₀, Finset.sum_singleton] at hsum

private def minStartBit {k : ℕ} (b : Fin (k - 1) → Bool) (j : Fin k) : ℕ :=
  if hj : j.1 = 0 then 0 else if b ⟨j.1 - 1, by omega⟩ then 1 else 0

private lemma loopless_fin_two_mod {q : ℕ} (w : Fin (q + 1) → Fin 2)
    (hw : ∀ t : Fin q, w t.castSucc ≠ w t.succ) (t : Fin (q + 1)) :
    (w t).1 = ((w 0).1 + t.1) % 2 := by
  obtain ⟨m, hm⟩ := t
  induction m with
  | zero =>
    change (w 0).1 = ((w 0).1 + 0) % 2
    have h0 := (w 0).2
    omega
  | succ m ih =>
    have hprev := ih (Nat.lt_of_succ_lt hm)
    dsimp only at hprev ⊢
    have hne : (w ⟨m, Nat.lt_of_succ_lt hm⟩).1 ≠ (w ⟨m + 1, hm⟩).1 :=
      fun h ↦ hw ⟨m, by omega⟩ (Fin.ext h)
    have h1 := (w ⟨m, Nat.lt_of_succ_lt hm⟩).2
    have h2 := (w ⟨m + 1, hm⟩).2
    omega

private lemma sym2_fin_two_eq {u v : Fin 2} (huv : u ≠ v) :
    (s(u, v) : Sym2 (Fin 2)) = s(0, 1) := by
  have hu := u.2
  have hv := v.2
  have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  rcases (by omega : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
  · rw [show u = 0 from Fin.ext hu0, show v = 1 from Fin.ext hv1]
  · rw [show u = 1 from Fin.ext hu1, show v = 0 from Fin.ext hv0]
    exact Sym2.eq_swap

private def mkMinWalkDiagram {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (b : Fin (k - 1) → Bool) : {D : WalkDiagram k q // D.IsMinTreeDiagram} :=
  let vmap : Fin k → Fin (q + 1) → Fin 2 := fun j t ↦
    ⟨(minStartBit b j + t.1) % 2, Nat.mod_lt _ (by omega)⟩
  have hj0 : minStartBit b ⟨0, hk⟩ = 0 := by simp [minStartBit]
  have hsurj : Function.Surjective (Function.uncurry vmap) := fun v ↦ by
    rcases (by have := v.2; omega : v.1 = 0 ∨ v.1 = 1) with hv0 | hv1
    · exact ⟨(⟨0, hk⟩, 0), Fin.ext (by simp [vmap, hj0, hv0])⟩
    · exact ⟨(⟨0, hk⟩, ⟨1, by omega⟩), Fin.ext (by simp [vmap, hj0, hv1])⟩
  have hzero_idx : finProdFinEquiv.symm (⟨0, by nlinarith⟩ : Fin (k * (q + 1))) = (⟨0, hk⟩, 0) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv]
  have hcan : IsCanonicalSeq (fun i ↦ Function.uncurry vmap (finProdFinEquiv.symm i)) := by
    rw [isCanonicalSeq_iff]
    intro i u hu
    have hu0 : u = 0 := Fin.ext
      (by have := (Function.uncurry vmap (finProdFinEquiv.symm i)).2; omega)
    subst hu0
    let i₀ : Fin (k * (q + 1)) := ⟨0, by nlinarith⟩
    have hi₀_val : Function.uncurry vmap (finProdFinEquiv.symm i₀) = 0 := by
      rw [hzero_idx]
      exact Fin.ext (by simp [vmap, hj0])
    have hne : i₀ ≠ i := fun h ↦ by rw [← h, hi₀_val] at hu; exact lt_irrefl 0 hu
    exact ⟨i₀, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne.symm), hi₀_val⟩
  have hloop : ∀ (j : Fin k) (t : Fin q), vmap j t.castSucc ≠ vmap j t.succ := fun j t h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [vmap, Fin.val_castSucc, Fin.val_succ] at hv
    omega
  let D : WalkDiagram k q := ⟨2, vmap, hsurj, hcan, hloop⟩
  have hmem_walk : ∀ j : Fin k, (s(0, 1) : Sym2 (Fin 2)) ∈ D.walkEdges j := fun j ↦ by
    rw [D.walkEdges_def, Finset.mem_image]
    exact ⟨⟨0, hq⟩, Finset.mem_univ _, sym2_fin_two_eq (hloop j ⟨0, hq⟩)⟩
  have hconn : D.IsEConnected := by
    rw [D.isEConnected_iff]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨⟨0, hk⟩⟩ }
    by_cases h12 : j₁ = j₂
    · subst h12; exact .rfl
    · exact SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff j₁ j₂).mpr
        ⟨h12, Finset.not_disjoint_iff.mpr ⟨s(0, 1), hmem_walk j₁, hmem_walk j₂⟩⟩)
  have hedge : D.graph.edgeFinset = {s(0, 1)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    rcases e with ⟨u, v⟩
    simp only [SimpleGraph.mem_edgeSet, D.graph_adj_iff]
    refine ⟨fun ⟨j, t, h⟩ ↦ h.symm.trans (sym2_fin_two_eq (hloop j t)), fun h ↦ ?_⟩
    exact ⟨⟨0, hk⟩, ⟨0, hq⟩, (sym2_fin_two_eq (hloop ⟨0, hk⟩ ⟨0, hq⟩)).trans h.symm⟩
  ⟨D, D.isMinTreeDiagram_iff.mpr ⟨hconn, rfl, by rw [hedge, Finset.card_singleton]⟩⟩

/-- Explicit bijection between minimal tree-type walk diagrams `D : WalkDiagram k q` and
relative orientation vectors `Fin (k - 1) → Bool` (`1 ≤ k`, `1 ≤ q`). -/
def minWalkTreeEquiv {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    {D : WalkDiagram k q // D.IsMinTreeDiagram} ≃ (Fin (k - 1) → Bool) where
  toFun D := fun i ↦ decide ((D.1.vmap ⟨i.1 + 1, by omega⟩ 0).1 = 1)
  invFun b := mkMinWalkDiagram hk hq b
  left_inv := fun ⟨D, hD⟩ ↦ by
    have hV : D.V = 2 := (D.isMinTreeDiagram_iff.mp hD).2.1
    rcases D with ⟨V, vmap, surj, canonical, loopless⟩
    dsimp only at hV ⊢
    subst hV
    apply Subtype.ext
    refine WalkDiagram.ext rfl (heq_of_eq ?_)
    funext j t
    have hmod := loopless_fin_two_mod (vmap j) (loopless j) t
    have hj0_zero : (vmap ⟨0, hk⟩ 0).1 = 0 := by
      by_contra hne0
      let i₀ : Fin (k * (q + 1)) := finProdFinEquiv (⟨0, hk⟩, 0)
      have hi₀_0 : i₀.1 = 0 := by simp [i₀, finProdFinEquiv]
      have hpos : (0 : Fin 2) < vmap ⟨0, hk⟩ 0 :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero hne0)
      obtain ⟨m, hm, _⟩ := isCanonicalSeq_iff.mp canonical i₀ 0 (by
        simpa [i₀, Equiv.symm_apply_apply] using hpos)
      have hm_lt : m.1 < i₀.1 := hm
      omega
    apply Fin.ext
    dsimp only [mkMinWalkDiagram]
    rw [hmod]
    by_cases hj : j.1 = 0
    · have hjeq : j = ⟨0, hk⟩ := Fin.ext hj
      subst hjeq
      simp [minStartBit, hj0_zero]
    · have hsucc : (⟨(j.1 - 1) + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
      have hv_bound := (vmap j 0).2
      simp only [minStartBit, hj, ↓reduceDIte, hsucc]
      by_cases hv1 : (vmap j 0).1 = 1
      · simp [hv1]
      · have hv0 : (vmap j 0).1 = 0 := by omega
        simp [hv0]
  right_inv b := by
    funext i
    dsimp only [mkMinWalkDiagram, minStartBit]
    have hne : i.1 + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_zero, add_zero]
    cases b i <;> simp

/-- Enumeration of minimal tree-type walk diagrams: there are exactly `2 ^ (k - 1)` diagrams
satisfying `WalkDiagram.IsMinTreeDiagram` (`1 ≤ k`, `1 ≤ q`). -/
theorem card_minWalkTreeDiagrams {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsMinTreeDiagram)).card = 2 ^ (k - 1) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (minWalkTreeEquiv hk hq),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Weighted multiplicity sum over minimal tree-type walk diagrams (`1 ≤ k`, `1 ≤ q`). -/
theorem sum_minWalkTreeDiagrams_prod_mult {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (V : ℕ → ℝ) :
    (∑ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsMinTreeDiagram),
      ∏ e ∈ D.graph.edgeFinset, V (D.mult e)) = (2 : ℝ) ^ (k - 1) * V (k * q) := by
  have hconst : ∀ D ∈ Finset.univ.filter (fun D : WalkDiagram k q ↦ D.IsMinTreeDiagram),
      (∏ e ∈ D.graph.edgeFinset, V (D.mult e)) = V (k * q) := fun D hD ↦ by
    obtain ⟨e₀, he₀, hm⟩ := (Finset.mem_filter.mp hD).2.edgeFinset_eq
    rw [he₀, Finset.prod_singleton, hm]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_minWalkTreeDiagrams hk hq,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end MinWalkTrees

end Papers.arxiv_2407_11667
