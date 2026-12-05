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

public import Papers.arxiv_2412_02020.DowkerPersistence
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

import Papers.arxiv_2412_02020.DowkerBarcodeHelpers
import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Dowker Persistence Barcode Example

Formalizes Example `\label{ex:dowker}` (`main_body.tex:859–861`) for the worked hypernetworks
`exampleHypernetworkLeft` ($H$) and `exampleHypernetworkRight` ($H'$) from Example
`\label{ex:lowerbounds}` (`arXiv:2412.02020v1`), computing the explicit degree-$0$ persistence
barcode decompositions of both node filtrations ($PH_0(\mathfrak{D}^n_H)$ and
$PH_0(\mathfrak{D}^n_{H'})$) and edge filtrations ($PH_0(\mathfrak{D}^e_H)$ and
$PH_0(\mathfrak{D}^e_{H'})$) over any field $\mathbb{F}$, their identification
($PH_0(\mathfrak{D}^n_H) \cong PH_0(\mathfrak{D}^e_H)$ and
$PH_0(\mathfrak{D}^n_{H'}) \cong PH_0(\mathfrak{D}^e_{H'})$), their exact interleaving distance
$d_I(PH_0(\mathfrak{D}^*_H), PH_0(\mathfrak{D}^*_{H'})) = 0.1$, and the resulting repaired Dowker
lower bound $0.05 \le d_{\mathcal{H}}(H, H')$.

## Main declarations

- **Interval persistence barcodes**: `dowkerNodePersistenceExampleLeftIso`,
  `dowkerNodePersistenceExampleRightIso`, `dowkerEdgePersistenceExampleLeftIso`,
  `dowkerEdgePersistenceExampleRightIso`, `dowkerNodePersistenceExampleLeftIsoEdge`,
  `dowkerNodePersistenceExampleRightIsoEdge`.
- **Exact interleaving distance and lower bound**: `realInterleavingDist_dowkerExample`,
  `realInterleavingDist_dowkerExample_edge`, `toReal_realInterleavingDist_dowkerExample`,
  `dowker_bound_example`.

## Source correspondence

Section 4.2 (`\label{sec:persistent_homology}`), Example `\label{ex:dowker}`
(`main_body.tex:859–861`) of `main_body.tex` (`arXiv:2412.02020v1`).
-/

public section

open CategoryTheory PaperLib.CategoryTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_02020

universe v

section WorkedExampleMatrices

private def leftMat : Fin 5 → Fin 4 → ℝ
  | 0, 0 => 0.2 | 0, 1 => 0.4 | 0, 2 => 0   | 0, 3 => 0
  | 1, 0 => 0.6 | 1, 1 => 0   | 1, 2 => 0.2 | 1, 3 => 0
  | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => 0.8 | 2, 3 => 0
  | 3, 0 => 0   | 3, 1 => 0.2 | 3, 2 => 0.6 | 3, 3 => 0.4
  | 4, 0 => 0   | 4, 1 => 0.6 | 4, 2 => 0   | 4, 3 => 0.4

private def rightMat : Fin 5 → Fin 3 → ℝ
  | 0, 0 => 0.7 | 0, 1 => 0   | 0, 2 => 0
  | 1, 0 => 0.5 | 1, 1 => 0.3 | 1, 2 => 0
  | 2, 0 => 0   | 2, 1 => 0.7 | 2, 2 => 0
  | 3, 0 => 0   | 3, 1 => 0.1 | 3, 2 => 0.7
  | 4, 0 => 0.3 | 4, 1 => 0   | 4, 2 => 0.5

private lemma exampleLeft_kernel (i : Fin 5) (j : Fin 4) :
    exampleHypernetworkLeft.kernel i j = leftMat i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma exampleRight_kernel (i : Fin 5) (j : Fin 3) :
    exampleHypernetworkRight.kernel i j = rightMat i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma node_adj_of_witness {H : Hypernetwork.{0}} [DecidableEq H.node]
    {δ : ℝ} {u v : H.node} (y : H.edge) (hu : δ ≤ H.kernel u y) (hv : δ ≤ H.kernel v y) :
    (dowkerNodeComplex H δ).Adj u v := by
  rw [PreAbstractSimplicialComplex.adj_iff, mem_dowkerNodeComplex_iff]
  refine ⟨⟨u, Finset.mem_insert_self u _⟩, y, fun x hx ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hxv
  · exact hu
  · rw [Finset.mem_singleton.mp hxv]; exact hv

private lemma edge_adj_of_witness {H : Hypernetwork.{0}} [DecidableEq H.edge]
    {δ : ℝ} {u v : H.edge} (x : H.node) (hu : δ ≤ H.kernel x u) (hv : δ ≤ H.kernel x v) :
    (dowkerEdgeComplex H δ).Adj u v := by
  rw [PreAbstractSimplicialComplex.adj_iff, mem_dowkerEdgeComplex_iff]
  refine ⟨⟨u, Finset.mem_insert_self u _⟩, x, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hyv
  · exact hu
  · rw [Finset.mem_singleton.mp hyv]; exact hv

private lemma node_singleton_mem {H : Hypernetwork.{0}} {δ : ℝ} {v : H.node} (y : H.edge)
    (hv : δ ≤ H.kernel v y) : ({v} : Finset H.node) ∈ dowkerNodeComplex H δ := by
  rw [mem_dowkerNodeComplex_iff]
  refine ⟨Finset.singleton_nonempty v, y, fun x hx ↦ ?_⟩
  rw [Finset.mem_singleton.mp hx]; exact hv

private lemma edge_singleton_mem {H : Hypernetwork.{0}} {δ : ℝ} {v : H.edge} (x : H.node)
    (hv : δ ≤ H.kernel x v) : ({v} : Finset H.edge) ∈ dowkerEdgeComplex H δ := by
  rw [mem_dowkerEdgeComplex_iff]
  refine ⟨Finset.singleton_nonempty v, x, fun y hy ↦ ?_⟩
  rw [Finset.mem_singleton.mp hy]; exact hv

private lemma left_node_adj {t : ℝ} {u v : Fin 5} (y : Fin 4)
    (hu : -t ≤ leftMat u y) (hv : -t ≤ leftMat v y) :
    (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj u v :=
  node_adj_of_witness y (by rwa [exampleLeft_kernel]) (by rwa [exampleLeft_kernel])

private lemma left_edge_adj {t : ℝ} {u v : Fin 4} (x : Fin 5)
    (hu : -t ≤ leftMat x u) (hv : -t ≤ leftMat x v) :
    (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj u v :=
  edge_adj_of_witness x (by rwa [exampleLeft_kernel]) (by rwa [exampleLeft_kernel])

private lemma right_node_adj {t : ℝ} {u v : Fin 5} (y : Fin 3)
    (hu : -t ≤ rightMat u y) (hv : -t ≤ rightMat v y) :
    (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj u v :=
  node_adj_of_witness y (by rwa [exampleRight_kernel]) (by rwa [exampleRight_kernel])

private lemma right_edge_adj {t : ℝ} {u v : Fin 3} (x : Fin 5)
    (hu : -t ≤ rightMat x u) (hv : -t ≤ rightMat x v) :
    (dowkerEdgeComplex exampleHypernetworkRight (-t)).Adj u v :=
  edge_adj_of_witness x (by rwa [exampleRight_kernel]) (by rwa [exampleRight_kernel])

end WorkedExampleMatrices

section LeftBarcodes

private lemma left_node_empty_below (t : ℝ) (ht : t < -0.8) (v : Fin 5) :
    ({v} : Finset (Fin 5)) ∉ dowkerNodeComplex exampleHypernetworkLeft (-t) := by
  rw [mem_dowkerNodeComplex_iff]
  rintro ⟨-, y, hy⟩
  have hv := hy v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hv
  fin_cases v <;> fin_cases y <;> norm_num [leftMat] at hv <;> linarith

private lemma left_node_adj_4_2 {t : ℝ} (ht : -0.4 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 4 2 := by
  have h43 : (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 4 3 :=
    left_node_adj 3 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith)
  have h32 : (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 3 2 :=
    left_node_adj 2 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith)
  exact (Relation.ReflTransGen.single h43).tail h32

private lemma left_node_adj_1_2 {t : ℝ} (ht : -0.2 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 1 2 :=
  Relation.ReflTransGen.single
    (left_node_adj 2 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith))

private lemma left_node_adj_3_2 {t : ℝ} (ht : -0.6 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 3 2 :=
  Relation.ReflTransGen.single
    (left_node_adj 2 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith))

private lemma left_node_adj_0_2 {t : ℝ} (ht : -0.4 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 0 2 := by
  have h04 : (dowkerNodeComplex exampleHypernetworkLeft (-t)).Adj 0 4 :=
    left_node_adj 1 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith)
  exact Relation.ReflTransGen.head h04 (left_node_adj_4_2 ht)

private lemma left_node_S1_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.6 : ℝ) (-0.2))
    (σ : Finset (Fin 5)) (hσ : σ ∈ dowkerNodeComplex exampleHypernetworkLeft (-t))
    (u : Fin 5) (hu : u ∈ σ) (w : Fin 5) (hw : w ∈ σ) :
    (u ∈ ({1} : Set (Fin 5)) ↔ w ∈ ({1} : Set (Fin 5))) := by
  rw [mem_dowkerNodeComplex_iff] at hσ
  obtain ⟨-, y, hy⟩ := hσ
  have h02 : (0.2 : ℝ) < -t := by linarith [ht.2]
  have hyu := hy u hu
  have hyw := hy w hw
  rw [exampleLeft_kernel] at hyu hyw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases y <;>
    norm_num [leftMat] at hyu hyw <;> simp_all <;> linarith

private lemma left_node_S2_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.6 : ℝ) (-0.4))
    (σ : Finset (Fin 5)) (hσ : σ ∈ dowkerNodeComplex exampleHypernetworkLeft (-t))
    (u : Fin 5) (hu : u ∈ σ) (w : Fin 5) (hw : w ∈ σ) :
    (u ∈ ({4} : Set (Fin 5)) ↔ w ∈ ({4} : Set (Fin 5))) := by
  rw [mem_dowkerNodeComplex_iff] at hσ
  obtain ⟨-, y, hy⟩ := hσ
  have h04 : (0.4 : ℝ) < -t := by linarith [ht.2]
  have hyu := hy u hu
  have hyw := hy w hw
  rw [exampleLeft_kernel] at hyu hyw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases y <;>
    norm_num [leftMat] at hyu hyw <;> simp_all <;> linarith

private lemma left_node_birth_le_06 (t : ℝ) (ht : t < -0.6) (v : Fin 5)
    (hv : v ∈ (dowkerNodeComplex exampleHypernetworkLeft (-t)).vertices)
    (h14 : v = 1 ∨ v = 4) : False := by
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerNodeComplex_iff] at hv
  obtain ⟨-, y, hy⟩ := hv
  have hv' := hy v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hv'
  rcases h14 with rfl | rfl <;> fin_cases y <;> norm_num [leftMat] at hv' <;> linarith

/-- Explicit degree-$0$ persistence barcode for the Dowker node filtration of
`exampleHypernetworkLeft`:
`[-0.8, ∞) ⊕ [-0.6, -0.2) ⊕ [-0.6, -0.4)`. -/
noncomputable def dowkerNodePersistenceExampleLeftIso (𝔽 : Type v) [Field 𝔽] :
    dowkerNodePersistence 𝔽 exampleHypernetworkLeft 0 ≅
      (intervalModule 𝔽 (Set.Ici (-0.8)) ⊞ intervalModule 𝔽 (Set.Ico (-0.6) (-0.2))) ⊞
        intervalModule 𝔽 (Set.Ico (-0.6) (-0.4)) := by
  rw [dowkerNodePersistence_def]
  refine h0ThreeIntervalIso (dowkerNodeComplex_antitone exampleHypernetworkLeft) 𝔽
    (b₀ := -0.8) (b₁ := -0.6) (e₁ := -0.2) (b₂ := -0.6) (e₂ := -0.4)
    (by norm_num) (by norm_num) 2 1 4 ({1}) ({4})
    left_node_empty_below
    (fun t ht ↦ node_singleton_mem 2 (by rw [exampleLeft_kernel]; norm_num [leftMat]; linarith))
    (fun t ht ↦ node_singleton_mem 0 (by
      rw [exampleLeft_kernel]; norm_num [leftMat]; linarith [ht.1]))
    (fun t ht ↦ left_node_adj_1_2 ht)
    (fun t ht ↦ node_singleton_mem 1 (by
      rw [exampleLeft_kernel]; norm_num [leftMat]; linarith [ht.1]))
    (fun t ht ↦ left_node_adj_4_2 ht)
    (by decide) (by decide) rfl rfl (by simp)
    left_node_S1_closed
    (fun t ht v hv hmem ↦ left_node_birth_le_06 t ht v hv (Or.inl hmem))
    left_node_S2_closed
    (fun t ht v hv hmem ↦ left_node_birth_le_06 t ht v hv (Or.inr hmem))
    ?_
  intro t _ v hv
  refine ⟨fun _ hv1 ↦ by rw [Set.mem_singleton_iff.mp hv1],
    fun _ hv4 ↦ by rw [Set.mem_singleton_iff.mp hv4], fun hnot1 hnot2 ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerNodeComplex_iff] at hv
  obtain ⟨-, y, hy⟩ := hv
  have hvy := hy v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hvy
  fin_cases v
  · have h04 : -0.4 ≤ t := by fin_cases y <;> norm_num [leftMat] at hvy <;> linarith
    exact left_node_adj_0_2 h04
  · have h06 : -0.6 ≤ t := by fin_cases y <;> norm_num [leftMat] at hvy <;> linarith
    have h02 : -0.2 ≤ t := by
      by_contra hlt
      exact hnot1 ⟨⟨h06, not_le.mp hlt⟩, rfl⟩
    exact left_node_adj_1_2 h02
  · exact Relation.ReflTransGen.refl
  · have h06 : -0.6 ≤ t := by fin_cases y <;> norm_num [leftMat] at hvy <;> linarith
    exact left_node_adj_3_2 h06
  · have h06 : -0.6 ≤ t := by fin_cases y <;> norm_num [leftMat] at hvy <;> linarith
    have h04 : -0.4 ≤ t := by
      by_contra hlt
      exact hnot2 ⟨⟨h06, not_le.mp hlt⟩, rfl⟩
    exact left_node_adj_4_2 h04

private lemma left_edge_empty_below (t : ℝ) (ht : t < -0.8) (v : Fin 4) :
    ({v} : Finset (Fin 4)) ∉ dowkerEdgeComplex exampleHypernetworkLeft (-t) := by
  rw [mem_dowkerEdgeComplex_iff]
  rintro ⟨-, x, hx⟩
  have hv := hx v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hv
  fin_cases v <;> fin_cases x <;> norm_num [leftMat] at hv <;> linarith

private lemma left_edge_adj_0_2 {t : ℝ} (ht : -0.2 ≤ t) :
    Relation.ReflTransGen (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj 0 2 :=
  Relation.ReflTransGen.single
    (left_edge_adj 1 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith))

private lemma left_edge_adj_1_2 {t : ℝ} (ht : -0.4 ≤ t) :
    Relation.ReflTransGen (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj 1 2 := by
  have h13 : (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj 1 3 :=
    left_edge_adj 4 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith)
  have h32 : (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj 3 2 :=
    left_edge_adj 3 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith)
  exact (Relation.ReflTransGen.single h13).tail h32

private lemma left_edge_adj_3_2 {t : ℝ} (ht : -0.4 ≤ t) :
    Relation.ReflTransGen (dowkerEdgeComplex exampleHypernetworkLeft (-t)).Adj 3 2 :=
  Relation.ReflTransGen.single
    (left_edge_adj 3 (by norm_num [leftMat]; linarith) (by norm_num [leftMat]; linarith))

private lemma left_edge_S1_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.6 : ℝ) (-0.2))
    (σ : Finset (Fin 4)) (hσ : σ ∈ dowkerEdgeComplex exampleHypernetworkLeft (-t))
    (u : Fin 4) (hu : u ∈ σ) (w : Fin 4) (hw : w ∈ σ) :
    (u ∈ ({0} : Set (Fin 4)) ↔ w ∈ ({0} : Set (Fin 4))) := by
  rw [mem_dowkerEdgeComplex_iff] at hσ
  obtain ⟨-, x, hx⟩ := hσ
  have h02 : (0.2 : ℝ) < -t := by linarith [ht.2]
  have hxu := hx u hu
  have hxw := hx w hw
  rw [exampleLeft_kernel] at hxu hxw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases x <;>
    norm_num [leftMat] at hxu hxw <;> simp_all <;> linarith

private lemma left_edge_S2_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.6 : ℝ) (-0.4))
    (σ : Finset (Fin 4)) (hσ : σ ∈ dowkerEdgeComplex exampleHypernetworkLeft (-t))
    (u : Fin 4) (hu : u ∈ σ) (w : Fin 4) (hw : w ∈ σ) :
    (u ∈ ({1} : Set (Fin 4)) ↔ w ∈ ({1} : Set (Fin 4))) := by
  rw [mem_dowkerEdgeComplex_iff] at hσ
  obtain ⟨-, x, hx⟩ := hσ
  have h04 : (0.4 : ℝ) < -t := by linarith [ht.2]
  have hxu := hx u hu
  have hxw := hx w hw
  rw [exampleLeft_kernel] at hxu hxw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases x <;>
    norm_num [leftMat] at hxu hxw <;> simp_all <;> linarith

private lemma left_edge_birth_le_06 (t : ℝ) (ht : t < -0.6) (v : Fin 4)
    (hv : v ∈ (dowkerEdgeComplex exampleHypernetworkLeft (-t)).vertices)
    (h01 : v = 0 ∨ v = 1) : False := by
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerEdgeComplex_iff] at hv
  obtain ⟨-, x, hx⟩ := hv
  have hv' := hx v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hv'
  rcases h01 with rfl | rfl <;> fin_cases x <;> norm_num [leftMat] at hv' <;> linarith

/-- Explicit degree-$0$ persistence barcode for the Dowker edge filtration of
`exampleHypernetworkLeft`:
`[-0.8, ∞) ⊕ [-0.6, -0.2) ⊕ [-0.6, -0.4)`. -/
noncomputable def dowkerEdgePersistenceExampleLeftIso (𝔽 : Type v) [Field 𝔽] :
    dowkerEdgePersistence 𝔽 exampleHypernetworkLeft 0 ≅
      (intervalModule 𝔽 (Set.Ici (-0.8)) ⊞ intervalModule 𝔽 (Set.Ico (-0.6) (-0.2))) ⊞
        intervalModule 𝔽 (Set.Ico (-0.6) (-0.4)) := by
  rw [dowkerEdgePersistence_def]
  refine h0ThreeIntervalIso (dowkerEdgeComplex_antitone exampleHypernetworkLeft) 𝔽
    (b₀ := -0.8) (b₁ := -0.6) (e₁ := -0.2) (b₂ := -0.6) (e₂ := -0.4)
    (by norm_num) (by norm_num) 2 0 1 ({0}) ({1})
    left_edge_empty_below
    (fun t ht ↦ edge_singleton_mem 2 (by rw [exampleLeft_kernel]; norm_num [leftMat]; linarith))
    (fun t ht ↦ edge_singleton_mem 1 (by
      rw [exampleLeft_kernel]; norm_num [leftMat]; linarith [ht.1]))
    (fun t ht ↦ left_edge_adj_0_2 ht)
    (fun t ht ↦ edge_singleton_mem 4 (by
      rw [exampleLeft_kernel]; norm_num [leftMat]; linarith [ht.1]))
    (fun t ht ↦ left_edge_adj_1_2 ht)
    (by decide) (by decide) rfl rfl (by simp)
    left_edge_S1_closed
    (fun t ht v hv hmem ↦ left_edge_birth_le_06 t ht v hv (Or.inl hmem))
    left_edge_S2_closed
    (fun t ht v hv hmem ↦ left_edge_birth_le_06 t ht v hv (Or.inr hmem))
    ?_
  intro t _ v hv
  refine ⟨fun _ hv0 ↦ by rw [Set.mem_singleton_iff.mp hv0],
    fun _ hv1 ↦ by rw [Set.mem_singleton_iff.mp hv1], fun hnot1 hnot2 ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerEdgeComplex_iff] at hv
  obtain ⟨-, x, hx⟩ := hv
  have hvx := hx v (Finset.mem_singleton_self v)
  rw [exampleLeft_kernel] at hvx
  fin_cases v
  · have h06 : -0.6 ≤ t := by fin_cases x <;> norm_num [leftMat] at hvx <;> linarith
    have h02 : -0.2 ≤ t := by
      by_contra hlt
      exact hnot1 ⟨⟨h06, not_le.mp hlt⟩, rfl⟩
    exact left_edge_adj_0_2 h02
  · have h06 : -0.6 ≤ t := by fin_cases x <;> norm_num [leftMat] at hvx <;> linarith
    have h04 : -0.4 ≤ t := by
      by_contra hlt
      exact hnot2 ⟨⟨h06, not_le.mp hlt⟩, rfl⟩
    exact left_edge_adj_1_2 h04
  · exact Relation.ReflTransGen.refl
  · have h04 : -0.4 ≤ t := by fin_cases x <;> norm_num [leftMat] at hvx <;> linarith
    exact left_edge_adj_3_2 h04

/-- Degree-$0$ Dowker persistence equivalence $PH_0(\mathfrak{D}^n_H) \cong PH_0(\mathfrak{D}^e_H)$
for `exampleHypernetworkLeft`. -/
noncomputable def dowkerNodePersistenceExampleLeftIsoEdge (𝔽 : Type v) [Field 𝔽] :
    dowkerNodePersistence 𝔽 exampleHypernetworkLeft 0 ≅
      dowkerEdgePersistence 𝔽 exampleHypernetworkLeft 0 :=
  dowkerNodePersistenceExampleLeftIso 𝔽 ≪≫ (dowkerEdgePersistenceExampleLeftIso 𝔽).symm

end LeftBarcodes

section RightBarcodes

private lemma right_node_empty_below (t : ℝ) (ht : t < -0.7) (v : Fin 5) :
    ({v} : Finset (Fin 5)) ∉ dowkerNodeComplex exampleHypernetworkRight (-t) := by
  rw [mem_dowkerNodeComplex_iff]
  rintro ⟨-, y, hy⟩
  have hv := hy v (Finset.mem_singleton_self v)
  rw [exampleRight_kernel] at hv
  fin_cases v <;> fin_cases y <;> norm_num [rightMat] at hv <;> linarith

private lemma right_node_adj_1_0 {t : ℝ} (ht : -0.5 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 1 0 :=
  Relation.ReflTransGen.single
    (right_node_adj 0 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith))

private lemma right_node_adj_2_0 {t : ℝ} (ht : -0.3 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 2 0 := by
  have h21 : (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 2 1 :=
    right_node_adj 1 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith)
  exact Relation.ReflTransGen.head h21 (right_node_adj_1_0 (by linarith))

private lemma right_node_adj_4_0 {t : ℝ} (ht : -0.3 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 4 0 :=
  Relation.ReflTransGen.single
    (right_node_adj 0 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith))

private lemma right_node_adj_3_0 {t : ℝ} (ht : -0.3 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 3 0 := by
  have h34 : (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 3 4 :=
    right_node_adj 2 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith)
  exact Relation.ReflTransGen.head h34 (right_node_adj_4_0 ht)

private lemma right_node_adj_4_3 {t : ℝ} (ht : -0.5 ≤ t) :
    Relation.ReflTransGen (dowkerNodeComplex exampleHypernetworkRight (-t)).Adj 4 3 :=
  Relation.ReflTransGen.single
    (right_node_adj 2 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith))

private lemma right_node_S1_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.7 : ℝ) (-0.3))
    (σ : Finset (Fin 5)) (hσ : σ ∈ dowkerNodeComplex exampleHypernetworkRight (-t))
    (u : Fin 5) (hu : u ∈ σ) (w : Fin 5) (hw : w ∈ σ) :
    (u ∈ ({2} : Set (Fin 5)) ↔ w ∈ ({2} : Set (Fin 5))) := by
  rw [mem_dowkerNodeComplex_iff] at hσ
  obtain ⟨-, y, hy⟩ := hσ
  have h03 : (0.3 : ℝ) < -t := by linarith [ht.2]
  have hyu := hy u hu
  have hyw := hy w hw
  rw [exampleRight_kernel] at hyu hyw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases y <;>
    norm_num [rightMat] at hyu hyw <;> simp_all <;> linarith

private lemma right_node_S2_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.7 : ℝ) (-0.3))
    (σ : Finset (Fin 5)) (hσ : σ ∈ dowkerNodeComplex exampleHypernetworkRight (-t))
    (u : Fin 5) (hu : u ∈ σ) (w : Fin 5) (hw : w ∈ σ) :
    (u ∈ ({3, 4} : Set (Fin 5)) ↔ w ∈ ({3, 4} : Set (Fin 5))) := by
  rw [mem_dowkerNodeComplex_iff] at hσ
  obtain ⟨-, y, hy⟩ := hσ
  have h03 : (0.3 : ℝ) < -t := by linarith [ht.2]
  have hyu := hy u hu
  have hyw := hy w hw
  rw [exampleRight_kernel] at hyu hyw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases y <;>
    norm_num [rightMat] at hyu hyw <;> simp_all <;> linarith

private lemma right_node_birth_lt_07 (t : ℝ) (ht : t < -0.7) (v : Fin 5)
    (hv : v ∈ (dowkerNodeComplex exampleHypernetworkRight (-t)).vertices) : False := by
  rw [PreAbstractSimplicialComplex.mem_vertices] at hv
  exact right_node_empty_below t ht v hv

/-- Explicit degree-$0$ persistence barcode for the Dowker node filtration of
`exampleHypernetworkRight`:
`[-0.7, ∞) ⊕ [-0.7, -0.3) ⊕ [-0.7, -0.3)`. -/
noncomputable def dowkerNodePersistenceExampleRightIso (𝔽 : Type v) [Field 𝔽] :
    dowkerNodePersistence 𝔽 exampleHypernetworkRight 0 ≅
      (intervalModule 𝔽 (Set.Ici (-0.7)) ⊞ intervalModule 𝔽 (Set.Ico (-0.7) (-0.3))) ⊞
        intervalModule 𝔽 (Set.Ico (-0.7) (-0.3)) := by
  rw [dowkerNodePersistence_def]
  refine h0ThreeIntervalIso (dowkerNodeComplex_antitone exampleHypernetworkRight) 𝔽
    (b₀ := -0.7) (b₁ := -0.7) (e₁ := -0.3) (b₂ := -0.7) (e₂ := -0.3)
    le_rfl le_rfl 0 2 3 ({2}) ({3, 4})
    right_node_empty_below
    (fun t ht ↦ node_singleton_mem 0 (by rw [exampleRight_kernel]; norm_num [rightMat]; linarith))
    (fun t ht ↦ node_singleton_mem 1 (by
      rw [exampleRight_kernel]; norm_num [rightMat]; linarith [ht.1]))
    (fun t ht ↦ right_node_adj_2_0 ht)
    (fun t ht ↦ node_singleton_mem 2 (by
      rw [exampleRight_kernel]; norm_num [rightMat]; linarith [ht.1]))
    (fun t ht ↦ right_node_adj_3_0 ht)
    (by decide) (by decide) rfl (by simp) (by simp)
    right_node_S1_closed
    (fun t ht v hv _ ↦ right_node_birth_lt_07 t ht v hv)
    right_node_S2_closed
    (fun t ht v hv _ ↦ right_node_birth_lt_07 t ht v hv)
    ?_
  intro t ht0 v hv
  refine ⟨fun _ hv2 ↦ by rw [Set.mem_singleton_iff.mp hv2], fun ht2 hv34 ↦ ?_,
    fun hnot1 hnot2 ↦ ?_⟩
  · rcases hv34 with rfl | hv4
    · exact Relation.ReflTransGen.refl
    · obtain rfl := Set.mem_singleton_iff.mp hv4
      rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerNodeComplex_iff] at hv
      obtain ⟨-, y, hy⟩ := hv
      have h4y := hy 4 (Finset.mem_singleton_self 4)
      rw [exampleRight_kernel] at h4y
      have h05 : -0.5 ≤ t := by
        have hlt : t < -0.3 := ht2.2
        fin_cases y <;> norm_num [rightMat] at h4y <;> linarith
      exact right_node_adj_4_3 h05
  · rw [PreAbstractSimplicialComplex.mem_vertices, mem_dowkerNodeComplex_iff] at hv
    obtain ⟨-, y, hy⟩ := hv
    have hvy := hy v (Finset.mem_singleton_self v)
    rw [exampleRight_kernel] at hvy
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · have h05 : -0.5 ≤ t := by fin_cases y <;> norm_num [rightMat] at hvy <;> linarith
      exact right_node_adj_1_0 h05
    · have h03 : -0.3 ≤ t := by
        by_contra hlt
        exact hnot1 ⟨⟨ht0, not_le.mp hlt⟩, rfl⟩
      exact right_node_adj_2_0 h03
    · have h03 : -0.3 ≤ t := by
        by_contra hlt
        exact hnot2 ⟨⟨ht0, not_le.mp hlt⟩, by simp⟩
      exact right_node_adj_3_0 h03
    · have h03 : -0.3 ≤ t := by
        by_contra hlt
        exact hnot2 ⟨⟨ht0, not_le.mp hlt⟩, by simp⟩
      exact right_node_adj_4_0 h03

private lemma right_edge_empty_below (t : ℝ) (ht : t < -0.7) (v : Fin 3) :
    ({v} : Finset (Fin 3)) ∉ dowkerEdgeComplex exampleHypernetworkRight (-t) := by
  rw [mem_dowkerEdgeComplex_iff]
  rintro ⟨-, x, hx⟩
  have hv := hx v (Finset.mem_singleton_self v)
  rw [exampleRight_kernel] at hv
  fin_cases v <;> fin_cases x <;> norm_num [rightMat] at hv <;> linarith

private lemma right_edge_adj_1_0 {t : ℝ} (ht : -0.3 ≤ t) :
    Relation.ReflTransGen (dowkerEdgeComplex exampleHypernetworkRight (-t)).Adj 1 0 :=
  Relation.ReflTransGen.single
    (right_edge_adj 1 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith))

private lemma right_edge_adj_2_0 {t : ℝ} (ht : -0.3 ≤ t) :
    Relation.ReflTransGen (dowkerEdgeComplex exampleHypernetworkRight (-t)).Adj 2 0 :=
  Relation.ReflTransGen.single
    (right_edge_adj 4 (by norm_num [rightMat]; linarith) (by norm_num [rightMat]; linarith))

private lemma right_edge_S1_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.7 : ℝ) (-0.3))
    (σ : Finset (Fin 3)) (hσ : σ ∈ dowkerEdgeComplex exampleHypernetworkRight (-t))
    (u : Fin 3) (hu : u ∈ σ) (w : Fin 3) (hw : w ∈ σ) :
    (u ∈ ({1} : Set (Fin 3)) ↔ w ∈ ({1} : Set (Fin 3))) := by
  rw [mem_dowkerEdgeComplex_iff] at hσ
  obtain ⟨-, x, hx⟩ := hσ
  have h03 : (0.3 : ℝ) < -t := by linarith [ht.2]
  have hxu := hx u hu
  have hxw := hx w hw
  rw [exampleRight_kernel] at hxu hxw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases x <;>
    norm_num [rightMat] at hxu hxw <;> simp_all <;> linarith

private lemma right_edge_S2_closed (t : ℝ) (ht : t ∈ Set.Ico (-0.7 : ℝ) (-0.3))
    (σ : Finset (Fin 3)) (hσ : σ ∈ dowkerEdgeComplex exampleHypernetworkRight (-t))
    (u : Fin 3) (hu : u ∈ σ) (w : Fin 3) (hw : w ∈ σ) :
    (u ∈ ({2} : Set (Fin 3)) ↔ w ∈ ({2} : Set (Fin 3))) := by
  rw [mem_dowkerEdgeComplex_iff] at hσ
  obtain ⟨-, x, hx⟩ := hσ
  have h03 : (0.3 : ℝ) < -t := by linarith [ht.2]
  have hxu := hx u hu
  have hxw := hx w hw
  rw [exampleRight_kernel] at hxu hxw
  simp only [Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> fin_cases x <;>
    norm_num [rightMat] at hxu hxw <;> simp_all <;> linarith

private lemma right_edge_birth_lt_07 (t : ℝ) (ht : t < -0.7) (v : Fin 3)
    (hv : v ∈ (dowkerEdgeComplex exampleHypernetworkRight (-t)).vertices) : False := by
  rw [PreAbstractSimplicialComplex.mem_vertices] at hv
  exact right_edge_empty_below t ht v hv

/-- Explicit degree-$0$ persistence barcode for the Dowker edge filtration of
`exampleHypernetworkRight`:
`[-0.7, ∞) ⊕ [-0.7, -0.3) ⊕ [-0.7, -0.3)`. -/
noncomputable def dowkerEdgePersistenceExampleRightIso (𝔽 : Type v) [Field 𝔽] :
    dowkerEdgePersistence 𝔽 exampleHypernetworkRight 0 ≅
      (intervalModule 𝔽 (Set.Ici (-0.7)) ⊞ intervalModule 𝔽 (Set.Ico (-0.7) (-0.3))) ⊞
        intervalModule 𝔽 (Set.Ico (-0.7) (-0.3)) := by
  rw [dowkerEdgePersistence_def]
  refine h0ThreeIntervalIso (dowkerEdgeComplex_antitone exampleHypernetworkRight) 𝔽
    (b₀ := -0.7) (b₁ := -0.7) (e₁ := -0.3) (b₂ := -0.7) (e₂ := -0.3)
    le_rfl le_rfl 0 1 2 ({1}) ({2})
    right_edge_empty_below
    (fun t ht ↦ edge_singleton_mem 0 (by rw [exampleRight_kernel]; norm_num [rightMat]; linarith))
    (fun t ht ↦ edge_singleton_mem 2 (by
      rw [exampleRight_kernel]; norm_num [rightMat]; linarith [ht.1]))
    (fun t ht ↦ right_edge_adj_1_0 ht)
    (fun t ht ↦ edge_singleton_mem 3 (by
      rw [exampleRight_kernel]; norm_num [rightMat]; linarith [ht.1]))
    (fun t ht ↦ right_edge_adj_2_0 ht)
    (by decide) (by decide) rfl rfl (by simp)
    right_edge_S1_closed
    (fun t ht v hv _ ↦ right_edge_birth_lt_07 t ht v hv)
    right_edge_S2_closed
    (fun t ht v hv _ ↦ right_edge_birth_lt_07 t ht v hv)
    ?_
  intro t ht0 v _
  refine ⟨fun _ hv1 ↦ by rw [Set.mem_singleton_iff.mp hv1],
    fun _ hv2 ↦ by rw [Set.mem_singleton_iff.mp hv2], fun hnot1 hnot2 ↦ ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · have h03 : -0.3 ≤ t := by
      by_contra hlt
      exact hnot1 ⟨⟨ht0, not_le.mp hlt⟩, rfl⟩
    exact right_edge_adj_1_0 h03
  · have h03 : -0.3 ≤ t := by
      by_contra hlt
      exact hnot2 ⟨⟨ht0, not_le.mp hlt⟩, rfl⟩
    exact right_edge_adj_2_0 h03

/-- Degree-$0$ Dowker persistence equivalence $PH_0(\mathfrak{D}^n_{H'}) \cong
PH_0(\mathfrak{D}^e_{H'})$ for `exampleHypernetworkRight`. -/
noncomputable def dowkerNodePersistenceExampleRightIsoEdge (𝔽 : Type v) [Field 𝔽] :
    dowkerNodePersistence 𝔽 exampleHypernetworkRight 0 ≅
      dowkerEdgePersistence 𝔽 exampleHypernetworkRight 0 :=
  dowkerNodePersistenceExampleRightIso 𝔽 ≪≫ (dowkerEdgePersistenceExampleRightIso 𝔽).symm

end RightBarcodes

section ExactInterleavingAndBound

/-- Exact degree-$0$ interleaving distance for the worked Dowker node filtrations:
$d_I(PH_0(\mathfrak{D}^n_H), PH_0(\mathfrak{D}^n_{H'})) = 0.1$. -/
theorem realInterleavingDist_dowkerExample (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist
      (dowkerNodePersistence 𝔽 exampleHypernetworkLeft 0)
      (dowkerNodePersistence 𝔽 exampleHypernetworkRight 0) = ENNReal.ofReal 0.1 := by
  let L₀ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ici (-0.8))
  let L₁ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ico (-0.6) (-0.2))
  let L₂ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ico (-0.6) (-0.4))
  let R₀ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ici (-0.7))
  let R₁ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ico (-0.7) (-0.3))
  let R₂ : Preorder.Diagram ℝ (ModuleCat.{v} 𝔽) := intervalModule 𝔽 (Set.Ico (-0.7) (-0.3))
  rw [realInterleavingDist_congr_iso
    (dowkerNodePersistenceExampleLeftIso 𝔽) (dowkerNodePersistenceExampleRightIso 𝔽)]
  refine le_antisymm ?_ ?_
  · refine realInterleavingDist_biprod_le (realInterleavingDist_biprod_le ?_ ?_) ?_
    · refine (realInterleavingDist_intervalModule_Ici_le 𝔽 (-0.8) (-0.7)).trans_eq ?_
      norm_num
    · exact realInterleavingDist_intervalModule_Ico_le 𝔽 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact realInterleavingDist_intervalModule_Ico_le 𝔽 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · by_contra! hlt
    let ε₀ : ℝ≥0 := ⟨0.1, by norm_num⟩
    have hcoe : ENNReal.ofReal 0.1 = (ε₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (by norm_num)
    obtain ⟨δ, hδ_lt, ⟨I⟩⟩ :=
      PaperLib.CategoryTheory.exists_lt_interleaving_of_interleavingDist_lt (hcoe ▸ hlt)
    have hδ_nonneg : 0 ≤ (δ : ℝ) := δ.2
    have hδ_lt_real : (δ : ℝ) < 0.1 := NNReal.coe_lt_coe.mpr hδ_lt
    have hshift : Preorder.realShiftRay δ = (δ : ℝ) := rfl
    have hero := rankInvariant_add_two_smul_le_of_interleaving I (a := (-0.8 : ℝ)) (b := (-0.8 : ℝ))
      le_rfl
    have hleL : (-0.8 : ℝ) ≤ -0.8 + (Preorder.realShiftRay δ + Preorder.realShiftRay δ) :=
      (le_refl (-0.8 : ℝ)).trans (le_add_of_nonneg_right
        (add_nonneg (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)
          (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)))
    have hlhs : 1 ≤ rankInvariant ((L₀ ⊞ L₁) ⊞ L₂) hleL := by
      rw [rankInvariant_biprod, rankInvariant_biprod]
      have hL0 : rankInvariant L₀ hleL = 1 :=
        rankInvariant_intervalModule_eq_one_of_mem 𝔽 hleL
          (show (-0.8 : ℝ) ∈ Set.Ici (-0.8) from le_rfl) (by
            change (-0.8 : ℝ) ≤ -0.8 + (Preorder.realShiftRay δ + Preorder.realShiftRay δ)
            rw [hshift]; linarith)
      rw [hL0]
      exact le_self_add.trans le_self_add
    have hnot0 : (-0.8 : ℝ) + Preorder.realShiftRay δ ∉ Set.Ici (-0.7 : ℝ) := by
      rw [Set.mem_Ici, hshift]; linarith
    have hnot1 : (-0.8 : ℝ) + Preorder.realShiftRay δ ∉ Set.Ico (-0.7 : ℝ) (-0.3) := by
      rw [Set.mem_Ico, hshift]; rintro ⟨h, _⟩; linarith
    have hrhs : rankInvariant ((R₀ ⊞ R₁) ⊞ R₂)
        (add_le_add_left (le_refl (-0.8 : ℝ)) (Preorder.realShiftRay δ)) = 0 := by
      rw [rankInvariant_biprod, rankInvariant_biprod,
        rankInvariant_intervalModule_eq_zero_of_notMem_left 𝔽 _ hnot0,
        rankInvariant_intervalModule_eq_zero_of_notMem_left 𝔽 _ hnot1,
        add_zero, add_zero]
    have hbad : (1 : Cardinal) ≤ 0 := (hlhs.trans hero).trans_eq hrhs
    exact absurd hbad (by norm_num)

/-- Exact degree-$0$ interleaving distance for the worked Dowker edge filtrations:
$d_I(PH_0(\mathfrak{D}^e_H), PH_0(\mathfrak{D}^e_{H'})) = 0.1$. -/
theorem realInterleavingDist_dowkerExample_edge (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist
      (dowkerEdgePersistence 𝔽 exampleHypernetworkLeft 0)
      (dowkerEdgePersistence 𝔽 exampleHypernetworkRight 0) = ENNReal.ofReal 0.1 := by
  rw [← realInterleavingDist_congr_iso
    (dowkerNodePersistenceExampleLeftIsoEdge 𝔽) (dowkerNodePersistenceExampleRightIsoEdge 𝔽)]
  exact realInterleavingDist_dowkerExample 𝔽

/-- Real-valued degree-$0$ Dowker interleaving distance between `exampleHypernetworkLeft` and
`exampleHypernetworkRight`: `d_I = 0.1`. -/
theorem toReal_realInterleavingDist_dowkerExample (𝔽 : Type v) [Field 𝔽] :
    (realInterleavingDist
      (dowkerNodePersistence 𝔽 exampleHypernetworkLeft 0)
      (dowkerNodePersistence 𝔽 exampleHypernetworkRight 0)).toReal = 0.1 := by
  rw [realInterleavingDist_dowkerExample, ENNReal.toReal_ofReal (by norm_num)]

/-- Dowker persistence lower bound on `hypernetworkDist exampleHypernetworkLeft
exampleHypernetworkRight`: $0.05 \le d_{\mathcal{H}}(H, H')$. -/
theorem dowker_bound_example :
    (0.05 : ℝ) ≤ hypernetworkDist exampleHypernetworkLeft exampleHypernetworkRight := by
  have hfin : hypernetworkEDist exampleHypernetworkLeft exampleHypernetworkRight ≠ ⊤ :=
    hypernetworkEDist_ne_top_of_isBounded
      (Hypernetwork.IsBounded.of_finite exampleHypernetworkLeft)
      (Hypernetwork.IsBounded.of_finite exampleHypernetworkRight)
      (iff_of_true inferInstance inferInstance)
      (iff_of_true inferInstance inferInstance)
  have hle := toReal_realInterleavingDist_dowkerNodePersistence_le ℝ 0 hfin
  rw [toReal_realInterleavingDist_dowkerExample ℝ] at hle
  linarith

end ExactInterleavingAndBound

end Papers.arxiv_2412_02020
