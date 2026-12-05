module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Ethan Semrad, "Stability of
   Hypergraph Invariants and Transformations", arXiv:2412.02020v1,
   https://arxiv.org/abs/2412.02020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.02020/README.md.
-/

public import Papers.arxiv_2412_02020.Invariants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Hypergraph and Node-Affinity Example

Formalizes the concrete $5$-node, $4$-hyperedge hypergraph and weighted hypergraph instantiations
from Section 2 (`\label{def:hypergraph}`, `\label{ex:hypernetworks}`) together with worked Example
`\label{ex:affinity}` (`main_body.tex:613–620`) from Section 3.4 of Needham and Semrad, *Stability
of Hypergraph Invariants and Transformations* (`arXiv:2412.02020v1`).

## Main declarations

- **Concrete hypergraph & weighted hypergraph instantiations**: `exampleHyperedge`,
  `exampleHypergraph`, `exampleWeightedHypergraph`, `exampleIncidenceWeightedHypergraph`,
  `strongIso_exampleWeightedHypergraph`, `strongIso_exampleIncidenceWeightedHypergraph`.
- **Worked node-affinity example (`\label{ex:affinity}`)**: `exampleAffinityChain`,
  `energy_exampleAffinityChain`, `nodeAffinity_exampleLeft_zero_four`,
  `exampleAffinityMatrix`, `nodeAffinity_exampleLeft_eq`.

## Source correspondence

`main_body.tex` (`arXiv:2412.02020v1`):
- `\label{def:hypergraph}`, `\label{ex:hypernetworks}`, `\label{fig:weighted_hyper}`,
  `\label{fig:weightedomegas}`: `exampleHypergraph`, `exampleWeightedHypergraph`,
  `exampleIncidenceWeightedHypergraph`, `strongIso_exampleWeightedHypergraph`.
- `\label{ex:affinity}`, `\label{fig:affinity}` (`main_body.tex:603–620`):
  `exampleAffinityChain`, `energy_exampleAffinityChain`, `nodeAffinity_exampleLeft_zero_four`,
  `exampleAffinityMatrix`, `nodeAffinity_exampleLeft_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02020

section ConcreteHypergraph

private def affinityLeftMat : Fin 5 → Fin 4 → ℝ
  | 0, 0 => 0.2 | 0, 1 => 0.4 | 0, 2 => 0   | 0, 3 => 0
  | 1, 0 => 0.6 | 1, 1 => 0   | 1, 2 => 0.2 | 1, 3 => 0
  | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => 0.8 | 2, 3 => 0
  | 3, 0 => 0   | 3, 1 => 0.2 | 3, 2 => 0.6 | 3, 3 => 0.4
  | 4, 0 => 0   | 4, 1 => 0.6 | 4, 2 => 0   | 4, 3 => 0.4

private lemma exampleWeightLeft_eq (i : Fin 5) (j : Fin 4) :
    exampleWeightLeft i j = affinityLeftMat i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma exampleHypernetworkLeft_kernel (i : Fin 5) (j : Fin 4) :
    exampleHypernetworkLeft.kernel i j = affinityLeftMat i j :=
  exampleWeightLeft_eq i j

/-- The four nonempty hyperedges $A = \{0, 1\}$, $B = \{0, 3, 4\}$, $C = \{1, 2, 3\}$, and
$D = \{3, 4\}$ on `Fin 5` (corresponding to $1$-indexed nodes $\{1, 2\}$, $\{1, 4, 5\}$,
$\{2, 3, 4\}$, and $\{4, 5\}$) forming the support of `exampleWeightLeft`. -/
def exampleHyperedge : Fin 4 → Set (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 3, 4}
  | 2 => {1, 2, 3}
  | 3 => {3, 4}

/-- Membership in `exampleHyperedge j` coincides with positive weight in `exampleWeightLeft`. -/
theorem mem_exampleHyperedge_iff (i : Fin 5) (j : Fin 4) :
    i ∈ exampleHyperedge j ↔ exampleWeightLeft i j ≠ 0 := by
  rw [exampleWeightLeft_eq]
  fin_cases i <;> fin_cases j <;> norm_num [exampleHyperedge, affinityLeftMat]

/-- Distinct hyperedge indices give distinct subsets of `Fin 5`. -/
theorem exampleHyperedge_injective : Function.Injective exampleHyperedge := by
  intro j₁ j₂ h
  have hmem : ∀ i : Fin 5, affinityLeftMat i j₁ ≠ 0 ↔ affinityLeftMat i j₂ ≠ 0 := fun i ↦ by
    rw [← exampleWeightLeft_eq, ← exampleWeightLeft_eq,
      ← mem_exampleHyperedge_iff, ← mem_exampleHyperedge_iff, h]
  have hand := And.intro (hmem 0) (hmem 1)
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | norm_num [affinityLeftMat] at hand

/-- Concrete canonical `_root_.Hypergraph (Fin 5)` with vertex set `Set.univ` and the four
nonempty hyperedges $A = \{0, 1\}$, $B = \{0, 3, 4\}$, $C = \{1, 2, 3\}$, $D = \{3, 4\}$. -/
def exampleHypergraph : _root_.Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.range exampleHyperedge
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

/-- Every hyperedge in `exampleHypergraph` is nonempty. -/
theorem nonempty_of_mem_exampleHypergraph {e : Set (Fin 5)} (he : e ∈ exampleHypergraph.edgeSet) :
    e.Nonempty := by
  obtain ⟨j, rfl⟩ := he
  fin_cases j <;> simp [exampleHyperedge]

/-- Both node and edge sets of `Hypernetwork.ofHypergraph exampleHypergraph` are finite. -/
theorem finite_ofHypergraph_exampleHypergraph :
    Finite (Hypernetwork.ofHypergraph exampleHypergraph).node ∧
      Finite (Hypernetwork.ofHypergraph exampleHypergraph).edge :=
  Hypernetwork.finite_ofHypergraph_of_finite_vertexSet Set.finite_univ

/-- Concrete `WeightedHypergraph (Fin 5)` assigning the incidence weights `exampleWeightLeft` to
the four hyperedges of `exampleHypergraph`. -/
noncomputable def exampleWeightedHypergraph : WeightedHypergraph (Fin 5) :=
  WeightedHypergraph.ofWeight exampleHypergraph fun x e ↦
    if h : e ∈ Set.range exampleHyperedge then exampleWeightLeft x h.choose else 0

/-- Concrete `IncidenceWeightedHypergraph (Fin 5) (Fin 4)` built from `exampleWeightLeft`. -/
def exampleIncidenceWeightedHypergraph : IncidenceWeightedHypergraph (Fin 5) (Fin 4) :=
  IncidenceWeightedHypergraph.ofWeight exampleWeightLeft

/-- `Hypernetwork.ofIncidenceWeightedHypergraph exampleIncidenceWeightedHypergraph` coincides with
`exampleHypernetworkLeft`. -/
theorem ofIncidenceWeightedHypergraph_example_eq :
    Hypernetwork.ofIncidenceWeightedHypergraph exampleIncidenceWeightedHypergraph =
      exampleHypernetworkLeft := rfl

/-- Strong isomorphism between `Hypernetwork.ofIncidenceWeightedHypergraph
exampleIncidenceWeightedHypergraph` and `exampleHypernetworkLeft`. -/
theorem strongIso_exampleIncidenceWeightedHypergraph :
    (Hypernetwork.ofIncidenceWeightedHypergraph exampleIncidenceWeightedHypergraph).StrongIso
      exampleHypernetworkLeft :=
  ofIncidenceWeightedHypergraph_example_eq ▸ Hypernetwork.StrongIso.refl _

/-- Strong isomorphism between `exampleWeightedHypergraph.toHypernetwork` and
`exampleHypernetworkLeft`. -/
theorem strongIso_exampleWeightedHypergraph :
    exampleWeightedHypergraph.toHypernetwork.StrongIso exampleHypernetworkLeft := by
  let ψ : Fin 4 ≃ ↥(Set.range exampleHyperedge) :=
    Equiv.ofInjective exampleHyperedge exampleHyperedge_injective
  refine ⟨Equiv.Set.univ (Fin 5), ψ.symm, fun x e ↦ ?_⟩
  obtain ⟨j, hj⟩ := e.2
  have he : (⟨e.1, e.2⟩ : ↥(Set.range exampleHyperedge)) = ψ j := Subtype.ext hj.symm
  have hsymm : ψ.symm ⟨e.1, e.2⟩ = j := by rw [he, ψ.symm_apply_apply]
  change exampleWeightedHypergraph.weight x.1 e.1 = exampleWeightLeft x.1 (ψ.symm ⟨e.1, e.2⟩)
  rw [hsymm, ← hj]
  have hmem : exampleHyperedge j ∈ exampleHypergraph.edgeSet := ⟨j, rfl⟩
  have hmem' : exampleHyperedge j ∈ Set.range exampleHyperedge := ⟨j, rfl⟩
  have hchoose : hmem'.choose = j := exampleHyperedge_injective hmem'.choose_spec
  by_cases hx : x.1 ∈ exampleHyperedge j
  · dsimp only [exampleWeightedHypergraph]
    rw [WeightedHypergraph.ofWeight_weight_of_mem _ _ hmem hx]
    simp [hmem', hchoose]
  · dsimp only [exampleWeightedHypergraph]
    rw [WeightedHypergraph.ofWeight_weight_of_not_mem _ _ (Or.inr hx)]
    symm
    by_contra hne
    exact hx ((mem_exampleHyperedge_iff x.1 j).mpr hne)

end ConcreteHypergraph

section WorkedAffinityExample

/-- The explicit node chain $c' = ((1, A), (2, A), (2, C), (4, C), (4, D), (5, D))$ between node
$1$ (`0 : Fin 5`) and node $5$ (`4 : Fin 5`) in `exampleHypernetworkLeft`. -/
def exampleAffinityChain : NodeChain (Fin 5) (Fin 4) 0 4 :=
  NodeChain.cons (x₁ := 1) 0 (NodeChain.cons (x₁ := 3) 2 (NodeChain.step 3))

/-- The node chain `exampleAffinityChain` has energy
$\min(|0.2|, |0.6|, |0.2|, |0.6|, |0.4|, |0.4|) = 0.2$. -/
theorem energy_exampleAffinityChain :
    exampleAffinityChain.energy exampleHypernetworkLeft.kernel = 0.2 := by
  simp only [exampleAffinityChain, NodeChain.energy_cons, NodeChain.energy_step,
    exampleWeightLeft_eq]
  norm_num [affinityLeftMat]

/-- Weighted adjacency matrix of the node-affinity network `nodeAffinityGraph
exampleHypernetworkLeft`. -/
def exampleAffinityMatrix : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 0.4 | 0, 1 => 0.2 | 0, 2 => 0.4 | 0, 3 => 0.4 | 0, 4 => 0.4
  | 1, 0 => 0.2 | 1, 1 => 0.6 | 1, 2 => 0.2 | 1, 3 => 0.2 | 1, 4 => 0.2
  | 2, 0 => 0.4 | 2, 1 => 0.2 | 2, 2 => 0.8 | 2, 3 => 0.6 | 2, 4 => 0.4
  | 3, 0 => 0.4 | 3, 1 => 0.2 | 3, 2 => 0.6 | 3, 3 => 0.6 | 3, 4 => 0.4
  | 4, 0 => 0.4 | 4, 1 => 0.2 | 4, 2 => 0.4 | 4, 3 => 0.4 | 4, 4 => 0.6

private lemma energy_le_exampleAffinityMatrix {i k : Fin 5}
    (c : NodeChain (Fin 5) (Fin 4) i k) :
    c.energy exampleHypernetworkLeft.kernel ≤ exampleAffinityMatrix i k := by
  induction c with
  | @step a b y =>
    rw [NodeChain.energy_step, exampleHypernetworkLeft_kernel, exampleHypernetworkLeft_kernel]
    fin_cases a <;> fin_cases b <;> fin_cases y <;>
      norm_num [affinityLeftMat, exampleAffinityMatrix]
  | @cons a b d y c ih =>
    rw [NodeChain.energy_cons]
    have hstep : min |exampleHypernetworkLeft.kernel a y| |exampleHypernetworkLeft.kernel b y| ≤
        exampleAffinityMatrix a b := by
      rw [exampleHypernetworkLeft_kernel, exampleHypernetworkLeft_kernel]
      fin_cases a <;> fin_cases b <;> fin_cases y <;>
        norm_num [affinityLeftMat, exampleAffinityMatrix]
    have hmin : min (exampleAffinityMatrix a b) (exampleAffinityMatrix b d) ≤
        exampleAffinityMatrix a d := by
      fin_cases a <;> fin_cases b <;> fin_cases d <;> norm_num [exampleAffinityMatrix]
    exact (min_le_min hstep ih).trans hmin

private lemma exampleAffinityMatrix_le_nodeAffinity (i k : Fin 5) :
    exampleAffinityMatrix i k ≤ nodeAffinity exampleHypernetworkLeft i k := by
  have hb := Hypernetwork.IsBounded.of_finite exampleHypernetworkLeft
  have hstep : ∀ {a b : Fin 5} (y : Fin 4) {v : ℝ},
      min |affinityLeftMat a y| |affinityLeftMat b y| = v →
        v ≤ nodeAffinity exampleHypernetworkLeft a b := by
    intro a b y v hv
    rw [← hv, ← exampleHypernetworkLeft_kernel, ← exampleHypernetworkLeft_kernel,
      ← NodeChain.energy_step]
    exact energy_le_nodeAffinity exampleHypernetworkLeft hb
      (NodeChain.step (X := Fin 5) (x₀ := a) (x₁ := b) y)
  have h04 : (0.4 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 0 4 :=
    hstep 1 (by norm_num [affinityLeftMat])
  have h43 : (0.4 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 4 3 :=
    hstep 3 (by norm_num [affinityLeftMat])
  have h32 : (0.6 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 3 2 :=
    hstep 2 (by norm_num [affinityLeftMat])
  have h03 : (0.4 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 0 3 :=
    (by norm_num : (0.4 : ℝ) ≤ min 0.4 0.4).trans
      ((min_le_min h04 h43).trans (nodeAffinity_ge_min exampleHypernetworkLeft 0 4 3))
  have h02 : (0.4 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 0 2 :=
    (by norm_num : (0.4 : ℝ) ≤ min 0.4 0.6).trans
      ((min_le_min h03 h32).trans (nodeAffinity_ge_min exampleHypernetworkLeft 0 3 2))
  have h42 : (0.4 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 4 2 :=
    (by norm_num : (0.4 : ℝ) ≤ min 0.4 0.6).trans
      ((min_le_min h43 h32).trans (nodeAffinity_ge_min exampleHypernetworkLeft 4 3 2))
  have h01 : (0.2 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 0 1 :=
    hstep 0 (by norm_num [affinityLeftMat])
  have h12 : (0.2 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 1 2 :=
    hstep 2 (by norm_num [affinityLeftMat])
  have h13 : (0.2 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 1 3 :=
    hstep 2 (by norm_num [affinityLeftMat])
  have h14 : (0.2 : ℝ) ≤ nodeAffinity exampleHypernetworkLeft 1 4 :=
    (by norm_num : (0.2 : ℝ) ≤ min 0.2 0.4).trans
      ((min_le_min h13 (nodeAffinity_symm exampleHypernetworkLeft 4 3 ▸ h43)).trans
        (nodeAffinity_ge_min exampleHypernetworkLeft 1 3 4))
  fin_cases i <;> fin_cases k
  · exact hstep 1 (by norm_num [affinityLeftMat, exampleAffinityMatrix])
  · simpa [exampleAffinityMatrix] using h01
  · simpa [exampleAffinityMatrix] using h02
  · simpa [exampleAffinityMatrix] using h03
  · simpa [exampleAffinityMatrix] using h04
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 1 0] using h01
  · exact hstep 0 (by norm_num [affinityLeftMat, exampleAffinityMatrix])
  · simpa [exampleAffinityMatrix] using h12
  · simpa [exampleAffinityMatrix] using h13
  · simpa [exampleAffinityMatrix] using h14
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 2 0] using h02
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 2 1] using h12
  · exact hstep 2 (by norm_num [affinityLeftMat, exampleAffinityMatrix])
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 2 3] using h32
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 2 4] using h42
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 3 0] using h03
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 3 1] using h13
  · simpa [exampleAffinityMatrix] using h32
  · exact hstep 2 (by norm_num [affinityLeftMat, exampleAffinityMatrix])
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 3 4] using h43
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 4 0] using h04
  · simpa [exampleAffinityMatrix, nodeAffinity_symm exampleHypernetworkLeft 4 1] using h14
  · simpa [exampleAffinityMatrix] using h42
  · simpa [exampleAffinityMatrix] using h43
  · exact hstep 1 (by norm_num [affinityLeftMat, exampleAffinityMatrix])

/-- Complete $5 \times 5$ evaluation of the node-affinity kernel `nodeAffinity
exampleHypernetworkLeft`. -/
theorem nodeAffinity_exampleLeft_eq (i k : Fin 5) :
    nodeAffinity exampleHypernetworkLeft i k = exampleAffinityMatrix i k := by
  refine le_antisymm ?_ (exampleAffinityMatrix_le_nodeAffinity i k)
  obtain ⟨c, hc⟩ := exists_nodeChain_energy_eq_nodeAffinity exampleHypernetworkLeft i k
  rw [← hc]
  exact energy_le_exampleAffinityMatrix c

/-- The node affinity between node $1$ (`0 : Fin 5`) and node $5$ (`4 : Fin 5`) in
`exampleHypernetworkLeft` equals `0.4` (realized via hyperedge $B$, `1 : Fin 4`). -/
theorem nodeAffinity_exampleLeft_zero_four :
    nodeAffinity exampleHypernetworkLeft 0 4 = 0.4 := by
  rw [nodeAffinity_exampleLeft_eq]
  rfl

end WorkedAffinityExample

end Papers.arxiv_2412_02020
