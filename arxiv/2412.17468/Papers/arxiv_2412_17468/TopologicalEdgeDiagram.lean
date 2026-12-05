module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2412_17468.GraphPersistence
public import Papers.arxiv_2412_17468.LineGraphConstruction
public import Papers.arxiv_2412_17468.PersistenceDiagram
public import Papers.arxiv_2412_17468.WLAndGNN

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Topological Edge Diagram (TED) and Expressivity Comparison with 1-WL

This module formalizes the Topological Edge Diagram `TED(G, ef^C)` (Section 4.1, Definitions
`\ref{defn:edge_filtration}` and `\ref{defn:top_edge_filt}`), the Degree Assumption, the core
node-color preservation lemma (Lemma `\ref{lem:core}`), the strict expressivity comparison
against the 1-Weisfeiler-Lehman test (Theorem `\ref{thm:wl_vr_comparison}` and Figure
`\ref{fig:thm_fig}`), and the explicit Lean counterexample to the literal matrix condition in
Definition `\ref{defn:edge_filtration}` (2).

## Main declarations

- `edgeFiltrationWeight`, `phVR`, `tedDiagram`, `phVR_eq_persistenceDiagram`:
  edge-filtration Vietoris-Rips 1-skeleton persistence diagrams `ph_VR^i(G, ef^C)` and
  `TED(G, ef^C) = (ph_VR^0(G, ef^C), ph_VR^1(G, ef^C))`.
- `coloredEdgeMultiset_eq_of_persistenceDiagram_eq_of_edge_inj`,
  `coloredEdgeMultiset_eq_of_tedDiagram_eq`, `sum_degree_filter_color_eq`:
  reconstruction of the colored-edge multiset `E^C(G)` and per-color degree sums from `TED`.
- `SatisfiesDegreeAssumption`, `lem_core`: Degree Assumption and Lemma `\ref{lem:core}` on
  graphs without isolated nodes.
- `cycleSixGraph`, `twoTrianglesGraph`, `not_iso_cycleSixGraph_twoTrianglesGraph`,
  `thm_wl_vr_comparison_distinguishes`, `thm_wl_vr_comparison_strict_example`:
  Theorem `\ref{thm:wl_vr_comparison}` (`1-WL` dominance without isolated-node restriction and
  strict separation on `C_6` vs `K_3 ⊔ K_3`).
- `literalEdgeFiltrationMatrix`, `defn_edge_filtration_literal_counterexample`:
  counterexample to the literal condition
  `\{\{\mathcal{C}(u_i), \mathcal{C}(u_j)\}\} \in E^{\mathcal{C}}(G)`
  in Definition `\ref{defn:edge_filtration}` (2) (`main.tex:373`).

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 4.1:
  `edgeFiltrationWeight`, `phVR`, `tedDiagram`, `phVR_eq_persistenceDiagram`,
  `defn_edge_filtration_literal_counterexample`.
- Section 4.2 (`Degree Assumption`): `SatisfiesDegreeAssumption`, `lem_core`,
  `thm_wl_vr_comparison_distinguishes`, `thm_wl_vr_comparison_strict_example`,
  `cycleSixGraph`, `twoTrianglesGraph`.

## Formalization Notes

- Definition `\ref{defn:edge_filtration}` (2) (`main.tex:373`): the displayed condition
  `\{\{\mathcal{C}(u_i), \mathcal{C}(u_j)\}\} \in E^{\mathcal{C}}(G)` omits `i \neq j` and
  `\{\{u_i, u_j\}\} \in E(G)`; `defn_edge_filtration_literal_counterexample` constructs the
  explicit counterexample on `C_6` vs `K_3 \sqcup K_3` with constant coloring, and `phVR`
  uses the repaired adjacency-gated matrix `graphDistanceMatrix G (edgeFiltrationWeight C ef)`.
-/

public section

open scoped ENNReal BigOperators
open CategoryTheory
open PreAbstractSimplicialComplex

namespace Papers.arxiv_2412_17468

section TopologicalEdgeDiagram

private noncomputable def edgeWeight {V : Type*} [DecidableEq V] (w : Finset V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ w {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩

/-- Simplex weight function on `Finset V` induced by a node coloring `C : V → α` and an edge
filtration map `ef : Sym2 α → ℝ`: assigns `0` to vertices and `ef s(C u, C v)` to `{u, v}`. -/
@[expose] noncomputable def edgeFiltrationWeight {V α : Type*} [DecidableEq V]
    (C : V → α) (ef : Sym2 α → ℝ) (σ : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ σ, ∑ y ∈ σ, if x = y then 0 else ef s(C x, C y)

@[simp]
lemma edgeFiltrationWeight_singleton {V α : Type*} [DecidableEq V]
    (C : V → α) (ef : Sym2 α → ℝ) (v : V) :
    edgeFiltrationWeight C ef {v} = 0 := by
  simp [edgeFiltrationWeight]

@[simp]
lemma edgeFiltrationWeight_pair {V α : Type*} [DecidableEq V]
    (C : V → α) (ef : Sym2 α → ℝ) {u v : V} (huv : u ≠ v) :
    edgeFiltrationWeight C ef {u, v} = ef s(C u, C v) := by
  simp only [edgeFiltrationWeight]
  rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
  simp only [↓reduceIte, huv, huv.symm, Sym2.eq_swap]
  ring

/-- Nonnegative edge filtrations induce face-monotone simplex weights on `graphComplex G`. -/
lemma isFaceMonotone_edgeFiltrationWeight {V α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ)
    (hef : ∀ u v, G.Adj u v → 0 ≤ ef s(C u, C v)) :
    (graphComplex G).IsFaceMonotone (edgeFiltrationWeight C ef) :=
  isFaceMonotone_graphComplex_of_nonneg G (edgeFiltrationWeight C ef)
    (edgeFiltrationWeight_singleton C ef)
    (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair C ef hadj.ne]; exact hef u v hadj)

/-- `i`-th Vietoris-Rips 1-skeleton persistence diagram `ph_VR^i(G, ef^C)` of `(G, C)` with
respect to edge filtration `ef`. -/
@[expose] noncomputable def phVR {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ) (i : ℕ) :
    Multiset (ℝ × WithTop ℝ) :=
  vrOneSkeletonDiagram (graphDistanceMatrix G (edgeFiltrationWeight C ef)) i

/-- Definitional unfolding of `phVR`. -/
lemma phVR_def {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ) (i : ℕ) :
    phVR G C ef i = vrOneSkeletonDiagram (graphDistanceMatrix G (edgeFiltrationWeight C ef)) i :=
  rfl

/-- Topological Edge Diagram `TED(G, ef^C) = (ph_VR^0(G, ef^C), ph_VR^1(G, ef^C))`. -/
@[expose] noncomputable def tedDiagram {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ) :
    Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) :=
  (phVR G C ef 0, phVR G C ef 1)

/-- Definitional unfolding of `tedDiagram`. -/
lemma tedDiagram_def {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ) :
    tedDiagram G C ef = (phVR G C ef 0, phVR G C ef 1) := rfl

/-- Identification of `phVR G C ef i` with `persistenceDiagram` of `(graphComplex G)`. -/
theorem phVR_eq_persistenceDiagram {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ)
    (hef : ∀ u v, G.Adj u v → 0 ≤ ef s(C u, C v)) (i : ℕ) :
    phVR G C ef i =
      persistenceDiagram (graphComplex G) (finite_faces_graphComplex G)
        (edgeFiltrationWeight C ef)
        (isFaceMonotone_edgeFiltrationWeight G C ef hef) i :=
  vrOneSkeletonDiagram_graphDistanceMatrix G (finite_faces_graphComplex G)
    (edgeFiltrationWeight C ef) (isFaceMonotone_edgeFiltrationWeight G C ef hef)
    (edgeFiltrationWeight_singleton C ef)
    (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair C ef hadj.ne]; exact hef u v hadj) i

private lemma edgeWeight_edgeFiltrationWeight_eq {V α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : V → α) (ef : Sym2 α → ℝ) (e : G.edgeSet) :
    edgeWeight (edgeFiltrationWeight C ef) e.1 = ef (coloredEdge G C e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    rw [coloredEdge_mk G C hadj]
    change edgeFiltrationWeight C ef {u, v} = ef s(C u, C v)
    exact edgeFiltrationWeight_pair C ef hadj.ne

private lemma finset_val_eq_sum_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (D : Finset β) (g : α → β) (hg : ∀ x ∈ s, g x ∈ D) :
    s.val = ∑ d ∈ D, (s.filter (fun x ↦ g x = d)).val := by
  classical
  have hgen : ∀ S : Finset β,
      (s.filter (fun x ↦ g x ∈ S)).val = ∑ d ∈ S, (s.filter (fun x ↦ g x = d)).val := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      ext x; simp
    | @insert a S ha ih =>
      ext x
      rw [Finset.sum_insert ha, Multiset.count_add, ← ih]
      simp only [Finset.filter_val, Multiset.count_filter, Finset.mem_insert]
      by_cases hx : x ∈ s <;> by_cases hga : g x = a <;> by_cases hgd : g x ∈ S <;>
        simp [hx, hga, hgd, ha]
  have hfull : s.filter (fun x ↦ g x ∈ D) = s :=
    Finset.filter_true_of_mem hg
  rw [← hgen D, hfull]

private lemma multiset_map_finset_sum {α β : Type*} (f : α → β) (S : Finset ℝ)
    (M : ℝ → Multiset α) :
    Multiset.map f (∑ d ∈ S, M d) = ∑ d ∈ S, (M d).map f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

/-- **General Colored-Edge Multiset Reconstruction**: if two finite edge-weighted graphs `(G, wG)`
and `(H, wH)` have identical degree-0 and degree-1 persistence diagrams and their edge weights
jointly determine colored edges (`wG e₁ = wH e₂ → coloredEdge G CG e₁ = coloredEdge H CH e₂`),
then `G` and `H` have the exact same colored-edge multiset `coloredEdgeMultiset`. -/
theorem coloredEdgeMultiset_eq_of_persistenceDiagram_eq_of_edge_inj {V W α : Type*}
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) [Fintype H.edgeSet]
    (CG : V → α) (CH : W → α)
    (hKG : (graphComplex G).faces.Finite) (hKH : (graphComplex H).faces.Finite)
    (wG : Finset V → ℝ) (hwG : (graphComplex G).IsFaceMonotone wG)
    (hwG_vert : ∀ v, wG {v} = 0) (hwG_edge : ∀ u v, G.Adj u v → 0 < wG {u, v})
    (wH : Finset W → ℝ) (hwH : (graphComplex H).IsFaceMonotone wH)
    (hwH_vert : ∀ v, wH {v} = 0) (hwH_edge : ∀ u v, H.Adj u v → 0 < wH {u, v})
    (hinj : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
      Sym2.lift ⟨fun u v ↦ wG {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e₁.1 =
        Sym2.lift ⟨fun u v ↦ wH {u, v}, fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e₂.1 →
      coloredEdge G CG e₁ = coloredEdge H CH e₂)
    (h_diag :
      (persistenceDiagram (graphComplex G) hKG wG hwG 0,
        persistenceDiagram (graphComplex G) hKG wG hwG 1) =
      (persistenceDiagram (graphComplex H) hKH wH hwH 0,
        persistenceDiagram (graphComplex H) hKH wH hwH 1)) :
    coloredEdgeMultiset G CG = coloredEdgeMultiset H CH := by
  classical
  have hw_mult := edgeWeights_multiset_eq_of_persistenceDiagram_eq
    G H hKG hKH wG hwG hwG_vert hwG_edge wH hwH hwH_vert hwH_edge h_diag
  change G.edgeFinset.val.map (edgeWeight wG) = H.edgeFinset.val.map (edgeWeight wH) at hw_mult
  have hattach_G : G.edgeFinset.val.map (edgeWeight wG) =
      (Finset.univ : Finset G.edgeSet).val.map (fun e : G.edgeSet ↦ edgeWeight wG e.1) := by
    have hbij : (Finset.univ : Finset G.edgeSet).val.map Subtype.val = G.edgeFinset.val := by
      refine (Multiset.Nodup.ext (Finset.univ.nodup.map Subtype.val_injective)
        G.edgeFinset.nodup).mpr fun e ↦ ?_
      simp [SimpleGraph.mem_edgeFinset]
    rw [← hbij, Multiset.map_map]; rfl
  have hattach_H : H.edgeFinset.val.map (edgeWeight wH) =
      (Finset.univ : Finset H.edgeSet).val.map (fun e : H.edgeSet ↦ edgeWeight wH e.1) := by
    have hbij : (Finset.univ : Finset H.edgeSet).val.map Subtype.val = H.edgeFinset.val := by
      refine (Multiset.Nodup.ext (Finset.univ.nodup.map Subtype.val_injective)
        H.edgeFinset.nodup).mpr fun e ↦ ?_
      simp [SimpleGraph.mem_edgeFinset]
    rw [← hbij, Multiset.map_map]; rfl
  rw [hattach_G, hattach_H] at hw_mult
  let D : Finset ℝ :=
    ((Finset.univ : Finset G.edgeSet).image (fun e : G.edgeSet ↦ edgeWeight wG e.1)) ∪
      ((Finset.univ : Finset H.edgeSet).image (fun e : H.edgeSet ↦ edgeWeight wH e.1))
  have hdecomp_G : (Finset.univ : Finset G.edgeSet).val =
      ∑ d ∈ D, ((Finset.univ : Finset G.edgeSet).filter (fun e ↦ edgeWeight wG e.1 = d)).val :=
    finset_val_eq_sum_filter Finset.univ D (fun e : G.edgeSet ↦ edgeWeight wG e.1)
      fun e _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hdecomp_H : (Finset.univ : Finset H.edgeSet).val =
      ∑ d ∈ D, ((Finset.univ : Finset H.edgeSet).filter (fun e ↦ edgeWeight wH e.1 = d)).val :=
    finset_val_eq_sum_filter Finset.univ D (fun e : H.edgeSet ↦ edgeWeight wH e.1)
      fun e _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hmap_G :
      Multiset.map (coloredEdge G CG)
        (∑ d ∈ D, ((Finset.univ : Finset G.edgeSet).filter
          (fun e ↦ edgeWeight wG e.1 = d)).val) =
      ∑ d ∈ D, (((Finset.univ : Finset G.edgeSet).filter
        (fun e ↦ edgeWeight wG e.1 = d)).val).map (coloredEdge G CG) :=
    multiset_map_finset_sum (coloredEdge G CG) D _
  have hmap_H :
      Multiset.map (coloredEdge H CH)
        (∑ d ∈ D, ((Finset.univ : Finset H.edgeSet).filter
          (fun e ↦ edgeWeight wH e.1 = d)).val) =
      ∑ d ∈ D, (((Finset.univ : Finset H.edgeSet).filter
        (fun e ↦ edgeWeight wH e.1 = d)).val).map (coloredEdge H CH) :=
    multiset_map_finset_sum (coloredEdge H CH) D _
  rw [coloredEdgeMultiset_def, coloredEdgeMultiset_def, hdecomp_G, hdecomp_H, hmap_G, hmap_H]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let FG := (Finset.univ : Finset G.edgeSet).filter (fun e ↦ edgeWeight wG e.1 = d)
  let FH := (Finset.univ : Finset H.edgeSet).filter (fun e ↦ edgeWeight wH e.1 = d)
  have hcard_eq : FG.card = FH.card := by
    have hc := congrArg (Multiset.count d) hw_mult
    rw [Multiset.count_map, Multiset.count_map] at hc
    simpa only [FG, FH, Finset.card_def, Finset.filter_val,
      Multiset.filter_congr (fun _ _ ↦ eq_comm)] using hc
  rcases Nat.eq_zero_or_pos FG.card with h0 | hpos
  · have hFG0 : FG = ∅ := Finset.card_eq_zero.mp h0
    have hFH0 : FH = ∅ := Finset.card_eq_zero.mp (hcard_eq.symm.trans h0)
    simp [FG, FH, hFG0, hFH0]
  · obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hpos
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (hcard_eq ▸ hpos)
    have hw₁ : edgeWeight wG e₁.1 = d := (Finset.mem_filter.mp he₁).2
    have hw₂ : edgeWeight wH e₂.1 = d := (Finset.mem_filter.mp he₂).2
    have hmapG : FG.val.map (coloredEdge G CG) =
        Multiset.replicate FG.card (coloredEdge H CH e₂) := by
      rw [← Finset.card_val, Multiset.eq_replicate]
      refine ⟨by simp, fun c hc ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
      exact hinj e e₂ ((Finset.mem_filter.mp he).2.trans hw₂.symm)
    have hmapH : FH.val.map (coloredEdge H CH) =
        Multiset.replicate FH.card (coloredEdge H CH e₂) := by
      rw [← Finset.card_val, Multiset.eq_replicate]
      refine ⟨by simp, fun c hc ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
      exact (hinj e₁ e (hw₁.trans (Finset.mem_filter.mp he).2.symm)).symm.trans
        (hinj e₁ e₂ (hw₁.trans hw₂.symm))
    rw [hmapG, hmapH, hcard_eq]

/-- Corollary of `coloredEdgeMultiset_eq_of_persistenceDiagram_eq_of_edge_inj` for `tedDiagram`
with an injective positive edge filtration `ef`. -/
theorem coloredEdgeMultiset_eq_of_tedDiagram_eq {V W α : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) [Fintype H.edgeSet]
    (CG : V → α) (CH : W → α) (ef : Sym2 α → ℝ)
    (hef_pos : (∀ u v, G.Adj u v → 0 < ef s(CG u, CG v)) ∧
      (∀ u v, H.Adj u v → 0 < ef s(CH u, CH v)))
    (hef_inj : Set.InjOn ef (Set.range (coloredEdge G CG) ∪ Set.range (coloredEdge H CH)))
    (hted : tedDiagram G CG ef = tedDiagram H CH ef) :
    coloredEdgeMultiset G CG = coloredEdgeMultiset H CH := by
  have hefG : ∀ u v, G.Adj u v → 0 ≤ ef s(CG u, CG v) := fun u v h ↦ (hef_pos.1 u v h).le
  have hefH : ∀ u v, H.Adj u v → 0 ≤ ef s(CH u, CH v) := fun u v h ↦ (hef_pos.2 u v h).le
  rw [tedDiagram_def, tedDiagram_def,
    phVR_eq_persistenceDiagram G CG ef hefG 0, phVR_eq_persistenceDiagram G CG ef hefG 1,
    phVR_eq_persistenceDiagram H CH ef hefH 0, phVR_eq_persistenceDiagram H CH ef hefH 1] at hted
  refine coloredEdgeMultiset_eq_of_persistenceDiagram_eq_of_edge_inj G H CG CH
    (finite_faces_graphComplex G) (finite_faces_graphComplex H)
    (edgeFiltrationWeight CG ef) (isFaceMonotone_edgeFiltrationWeight G CG ef hefG)
    (edgeFiltrationWeight_singleton CG ef)
    (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CG ef hadj.ne]; exact hef_pos.1 u v hadj)
    (edgeFiltrationWeight CH ef) (isFaceMonotone_edgeFiltrationWeight H CH ef hefH)
    (edgeFiltrationWeight_singleton CH ef)
    (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CH ef hadj.ne]; exact hef_pos.2 u v hadj)
    (fun e₁ e₂ heq ↦ ?_) hted
  change edgeWeight (edgeFiltrationWeight CG ef) e₁.1 =
    edgeWeight (edgeFiltrationWeight CH ef) e₂.1 at heq
  rw [edgeWeight_edgeFiltrationWeight_eq G CG ef e₁,
    edgeWeight_edgeFiltrationWeight_eq H CH ef e₂] at heq
  exact hef_inj (Or.inl ⟨e₁, rfl⟩) (Or.inr ⟨e₂, rfl⟩) heq

/-- Multiplicity (`0`, `1`, or `2`) of color `c` in an unordered color pair `Sym2 α`. -/
@[expose] def sym2ColorCount {α : Type*} [DecidableEq α] (c : α) : Sym2 α → ℕ :=
  Sym2.lift ⟨fun x y ↦ (if x = c then 1 else 0) + (if y = c then 1 else 0),
    fun _ _ ↦ Nat.add_comm _ _⟩

/-- Colored degree-sum identity: the sum of degrees of nodes of color `c` in `G` is determined
solely by the colored-edge multiset `coloredEdgeMultiset G C`. -/
theorem sum_degree_filter_color_eq {V α : Type*} [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] (C : V → α) (c : α) :
    (∑ u ∈ Finset.univ.filter (fun u : V ↦ C u = c), G.degree u) =
      ((coloredEdgeMultiset G C).map (sym2ColorCount c)).sum := by
  classical
  have h1 : (∑ u ∈ Finset.univ.filter (fun u : V ↦ C u = c), G.degree u) =
      ((Finset.univ : Finset G.Dart).filter (fun d : G.Dart ↦ C d.fst = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : G.Dart ↦ d.fst)
      (t := (Finset.univ : Finset V).filter (fun u : V ↦ C u = c))
      (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← G.dart_fst_fiber_card_eq_degree u]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hu).2, h⟩, fun h ↦ h.2⟩
  have h2 : ((Finset.univ : Finset G.Dart).filter (fun d : G.Dart ↦ C d.fst = c)).card =
      ∑ e ∈ G.edgeFinset,
        ((Finset.univ : Finset G.Dart).filter
          (fun d : G.Dart ↦ d.edge = e ∧ C d.fst = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : G.Dart ↦ d.edge) (t := G.edgeFinset)
      (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h3 : (∑ e ∈ G.edgeFinset,
        ((Finset.univ : Finset G.Dart).filter
          (fun d : G.Dart ↦ d.edge = e ∧ C d.fst = c)).card) =
      ((coloredEdgeMultiset G C).map (sym2ColorCount c)).sum := by
    rw [coloredEdgeMultiset_def, Multiset.map_map, ← Finset.sum_coe_sort (s := G.edgeFinset)]
    refine Finset.sum_equiv
      (Equiv.subtypeEquivRight fun e ↦ SimpleGraph.mem_edgeFinset)
      (fun _ ↦ by simp) fun ⟨e, he⟩ _ ↦ ?_
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      let d₀ : G.Dart := ⟨(u, v), hadj⟩
      have hfib : (Finset.univ : Finset G.Dart).filter (fun d : G.Dart ↦ d.edge = s(u, v)) =
          {d₀, d₀.symm} := by
        ext d
        simpa [d₀] using G.dart_edge_eq_iff d d₀
      have hsplit : (Finset.univ : Finset G.Dart).filter
          (fun d : G.Dart ↦ d.edge = s(u, v) ∧ C d.fst = c) =
          ({d₀, d₀.symm} : Finset G.Dart).filter (fun d : G.Dart ↦ C d.fst = c) := by
        rw [← hfib, Finset.filter_filter]
      rw [hsplit, Finset.filter_insert, Finset.filter_singleton]
      have hne : d₀ ≠ d₀.symm := d₀.symm_ne.symm
      change _ = sym2ColorCount c
        (coloredEdge G C ⟨s(u, v), SimpleGraph.mem_edgeFinset.mp he⟩)
      rw [coloredEdge_mk G C hadj]
      simp only [sym2ColorCount, Sym2.lift_mk]
      have hfst1 : d₀.fst = u := rfl
      have hfst2 : d₀.symm.fst = v := rfl
      rw [hfst1, hfst2]
      by_cases hCu : C u = c <;> by_cases hCv : C v = c <;>
        simp [hCu, hCv, Finset.card_pair hne]
  exact h1.trans (h2.trans h3)

/-- Degree Assumption: a node coloring `C` across a graph family `{G_i}_{i ∈ ι}` satisfies the
Degree Assumption if `C i u = C j v` implies `deg(u) = deg(v)`. -/
@[expose] def SatisfiesDegreeAssumption {ι α : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (C : ∀ i, V i → α) : Prop :=
  ∀ (i j : ι) (u : V i) (v : V j), C i u = C j v → (G i).degree u = (G j).degree v

/-- Definitional unfolding of `SatisfiesDegreeAssumption`. -/
lemma satisfiesDegreeAssumption_def {ι α : Type*} {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (C : ∀ i, V i → α) :
    SatisfiesDegreeAssumption G C ↔
      ∀ (i j : ι) (u : V i) (v : V j), C i u = C j v → (G i).degree u = (G j).degree v :=
  Iff.rfl

/-- Core TED preservation lemma: let `G, H` be finite simple graphs with no isolated nodes, and
let `(CG, CH)` be a node coloring satisfying the Degree Assumption
(`CG u = CH v → deg(u) = deg(v)`). If the node-color multisets `{{CG(u) | u ∈ V(G)}}` and
`{{CH(v) | v ∈ V(H)}}` differ, then `TED(G, ef^C) ≠ TED(H, ef^C)` for every positive injective
edge filtration `ef`. -/
theorem lem_core {V W α : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hG_no_iso : ∀ u : V, 0 < G.degree u) (hH_no_iso : ∀ v : W, 0 < H.degree v)
    (CG : V → α) (CH : W → α)
    (hdeg : ∀ (u : V) (v : W), CG u = CH v → G.degree u = H.degree v)
    (hne_hist : (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH)
    (ef : Sym2 α → ℝ)
    (hef_pos : (∀ u v, G.Adj u v → 0 < ef s(CG u, CG v)) ∧
      (∀ u v, H.Adj u v → 0 < ef s(CH u, CH v)))
    (hef_inj : Set.InjOn ef (Set.range (coloredEdge G CG) ∪ Set.range (coloredEdge H CH))) :
    tedDiagram G CG ef ≠ tedDiagram H CH ef := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  intro hted
  have hem := coloredEdgeMultiset_eq_of_tedDiagram_eq G H CG CH ef hef_pos hef_inj hted
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : α,
      Multiset.count c₀ ((Finset.univ : Finset V).val.map CG) ≠
        Multiset.count c₀ ((Finset.univ : Finset W).val.map CH) := by
    by_contra hall
    push Not at hall
    exact hne_hist (Multiset.ext.mpr hall)
  let A := (Finset.univ : Finset V).filter (fun u : V ↦ CG u = c₀)
  let B := (Finset.univ : Finset W).filter (fun v : W ↦ CH v = c₀)
  have hcard_ne : A.card ≠ B.card := by
    simpa only [A, B, Finset.card_def, Finset.filter_val, Multiset.count_map, eq_comm] using hc₀
  have hsum_eq : (∑ u ∈ A, G.degree u) = ∑ v ∈ B, H.degree v := by
    rw [sum_degree_filter_color_eq G CG c₀, sum_degree_filter_color_eq H CH c₀, hem]
  by_cases hA : A.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hA
    have hu₀_col : CG u₀ = c₀ := (Finset.mem_filter.mp hu₀).2
    by_cases hB : B.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hB
      have hv₀_col : CH v₀ = c₀ := (Finset.mem_filter.mp hv₀).2
      have hdeg_A : ∀ u ∈ A, G.degree u = H.degree v₀ :=
        fun u hu ↦ hdeg u v₀ ((Finset.mem_filter.mp hu).2.trans hv₀_col.symm)
      have hdeg_B : ∀ v ∈ B, H.degree v = H.degree v₀ := fun v hv ↦
        (hdeg u₀ v (hu₀_col.trans (Finset.mem_filter.mp hv).2.symm)).symm.trans
          (hdeg u₀ v₀ (hu₀_col.trans hv₀_col.symm))
      rw [Finset.sum_congr rfl hdeg_A, Finset.sum_congr rfl hdeg_B,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_eq
      exact hcard_ne (Nat.eq_of_mul_eq_mul_right (hH_no_iso v₀) hsum_eq)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hB0 : B.card = 0 := by rw [hB, Finset.card_empty]
      rw [hB, Finset.sum_empty] at hsum_eq
      have hle : G.degree u₀ ≤ ∑ u ∈ A, G.degree u :=
        Finset.single_le_sum (f := fun u ↦ G.degree u) (fun _ _ ↦ Nat.zero_le _) hu₀
      have hpos := hG_no_iso u₀
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hA0 : A.card = 0 := by rw [hA, Finset.card_empty]
    by_cases hB : B.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hB
      rw [hA, Finset.sum_empty] at hsum_eq
      have hle : H.degree v₀ ≤ ∑ v ∈ B, H.degree v :=
        Finset.single_le_sum (f := fun v ↦ H.degree v) (fun _ _ ↦ Nat.zero_le _) hv₀
      have hpos := hH_no_iso v₀
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact hcard_ne (by simp [A, B, hA, hB])

/-- Canonical `t`-round `1-WL` color of an isolated vertex starting from uniform color `c₀`. -/
def isolatedWLColor {α : Type*} (c₀ : α) : (t : ℕ) → OneWLColorType α t
  | 0 => c₀
  | t + 1 => (isolatedWLColor c₀ t, 0)

private lemma oneWLColor_eq_isolated_of_degree_zero {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : α) {u : V} (hdeg : G.degree u = 0) :
    ∀ t : ℕ, oneWLColor G (fun _ ↦ c₀) t u = isolatedWLColor c₀ t
  | 0 => rfl
  | t + 1 => by
    rw [oneWLColor_succ, oneWLColor_eq_isolated_of_degree_zero G c₀ hdeg t]
    have hnb : G.neighborFinset u = ∅ :=
      Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree u).trans hdeg)
    simp [isolatedWLColor, hnb]

/-- Under uniform initial coloring `c₀` and `t ≥ 1`, a vertex `u` is isolated if and only if its
`t`-round `1-WL` color equals `isolatedWLColor c₀ t`. -/
lemma degree_eq_zero_iff_oneWLColor_eq_isolated {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : α) {t : ℕ} (ht : 1 ≤ t) (u : V) :
    G.degree u = 0 ↔ oneWLColor G (fun _ ↦ c₀) t u = isolatedWLColor c₀ t := by
  refine ⟨fun h ↦ oneWLColor_eq_isolated_of_degree_zero G c₀ h t, fun h ↦ ?_⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have h2 := congrArg Prod.snd h
  simp only [oneWLColor_succ, isolatedWLColor, Multiset.map_eq_zero, Finset.val_eq_zero] at h2
  rw [← G.card_neighborFinset_eq_degree, h2, Finset.card_empty]

private def regWLColor {α : Type*} (c₀ : α) (d : ℕ) : (t : ℕ) → OneWLColorType α t
  | 0 => c₀
  | t + 1 => (regWLColor c₀ d t, Multiset.replicate d (regWLColor c₀ d t))

private lemma oneWLColor_of_regular {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : α) {d : ℕ} (hreg : ∀ v : V, G.degree v = d) :
    ∀ (t : ℕ) (v : V), oneWLColor G (fun _ ↦ c₀) t v = regWLColor c₀ d t
  | 0, _ => rfl
  | t + 1, v => by
    rw [oneWLColor_succ]
    have hfn : oneWLColor G (fun _ ↦ c₀) t = fun _ ↦ regWLColor c₀ d t :=
      funext (oneWLColor_of_regular G c₀ hreg t)
    rw [hfn, Multiset.map_const', Finset.card_val, G.card_neighborFinset_eq_degree, hreg v]
    rfl

private lemma oneWLHist_of_regular {V α : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c₀ : α) {d : ℕ} (hreg : ∀ v : V, G.degree v = d)
    (t : ℕ) :
    oneWLHist G (fun _ ↦ c₀) t = Multiset.replicate (Fintype.card V) (regWLColor c₀ d t) := by
  rw [oneWLHist_def]
  have hfn : oneWLColor G (fun _ ↦ c₀) t = fun _ ↦ regWLColor c₀ d t :=
    funext (oneWLColor_of_regular G c₀ hreg t)
  rw [hfn, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- The 6-cycle graph `C_6` on `Fin 6`. -/
@[expose] def cycleSixGraph : SimpleGraph (Fin 6) where
  Adj i j := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance : DecidableRel cycleSixGraph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The disjoint union of two triangles `K_3 ⊔ K_3` on `Fin 6`. -/
@[expose] def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel twoTrianglesGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

lemma cycleSixGraph_degree : ∀ v : Fin 6, cycleSixGraph.degree v = 2 := by
  intro v; fin_cases v <;> decide

lemma twoTrianglesGraph_degree : ∀ v : Fin 6, twoTrianglesGraph.degree v = 2 := by
  intro v; fin_cases v <;> decide

private lemma cycleSixGraph_reachable_zero : ∀ v : Fin 6, cycleSixGraph.Reachable 0 v := by
  intro v; fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : cycleSixGraph.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact ((SimpleGraph.Adj.reachable (by decide : cycleSixGraph.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : cycleSixGraph.Adj 1 2))).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (by decide : cycleSixGraph.Adj 0 5)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)

lemma card_connectedComponent_cycleSixGraph :
    Nat.card cycleSixGraph.ConnectedComponent = 1 := by
  have hsub : Subsingleton cycleSixGraph.ConnectedComponent := by
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    refine SimpleGraph.ConnectedComponent.ind (fun u ↦ ?_) c₁
    refine SimpleGraph.ConnectedComponent.ind (fun v ↦ ?_) c₂
    exact SimpleGraph.ConnectedComponent.sound
      ((cycleSixGraph_reachable_zero u).symm.trans (cycleSixGraph_reachable_zero v))
  exact Nat.card_unique

private lemma twoTrianglesGraph_side_eq {u v : Fin 6}
    (h : twoTrianglesGraph.Reachable u v) : decide (u.val < 3) = decide (v.val < 3) := by
  have adj_side : ∀ x y : Fin 6,
      twoTrianglesGraph.Adj x y → decide (x.val < 3) = decide (y.val < 3) := by decide
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih => exact (adj_side a b hadj).trans ih

lemma card_connectedComponent_twoTrianglesGraph :
    Nat.card twoTrianglesGraph.ConnectedComponent = 2 := by
  let e : twoTrianglesGraph.ConnectedComponent ≃ Bool :=
    { toFun := Quot.lift (fun v : Fin 6 ↦ decide (v.val < 3))
        (fun _ _ h ↦ twoTrianglesGraph_side_eq h)
      invFun := fun b ↦ if b then twoTrianglesGraph.connectedComponentMk 0
        else twoTrianglesGraph.connectedComponentMk 3
      left_inv := SimpleGraph.ConnectedComponent.ind (fun v ↦ by
        fin_cases v
        · rfl
        · exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable (by decide : twoTrianglesGraph.Adj 0 1))
        · exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable (by decide : twoTrianglesGraph.Adj 0 2))
        · rfl
        · exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable (by decide : twoTrianglesGraph.Adj 3 4))
        · exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable (by decide : twoTrianglesGraph.Adj 3 5)))
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_bool]

/-- `cycleSixGraph` (`C_6`) and `twoTrianglesGraph` (`K_3 ⊔ K_3`) are non-isomorphic. -/
theorem not_iso_cycleSixGraph_twoTrianglesGraph :
    ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) := by
  rintro ⟨φ⟩
  have h03 : cycleSixGraph.Reachable (φ.symm 0) (φ.symm 3) :=
    (cycleSixGraph_reachable_zero (φ.symm 0)).symm.trans (cycleSixGraph_reachable_zero (φ.symm 3))
  obtain ⟨w⟩ := h03
  have hw : twoTrianglesGraph.Walk (φ (φ.symm 0)) (φ (φ.symm 3)) := w.map φ.toHom
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at hw
  exact Bool.noConfusion (twoTrianglesGraph_side_eq hw.reachable)

private lemma card_filter_eq_add_ne {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) (b : β) :
    ((Finset.univ : Finset U).filter (fun u ↦ f u = b)).card +
      ((Finset.univ : Finset U).filter (fun u ↦ f u ≠ b)).card = Fintype.card U := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  ext u
  simp [em]

/-- `1-WL` dominance for TED without an isolated-node restriction: for any round `t : ℕ` and
uniform initial coloring `c₀`, if `G` and `H` are distinguished by `t`-round `1-WL`, then
`TED(G, ef^C) ≠ TED(H, ef^C)` for any positive injective edge filtration `ef`. -/
theorem thm_wl_vr_comparison_distinguishes {V W α : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (c₀ : α) (t : ℕ)
    (hwl : oneWLHist G (fun _ ↦ c₀) t ≠ oneWLHist H (fun _ ↦ c₀) t)
    (ef : Sym2 (OneWLColorType α t) → ℝ)
    (hef_pos :
      (∀ u v, G.Adj u v →
        0 < ef s(oneWLColor G (fun _ ↦ c₀) t u, oneWLColor G (fun _ ↦ c₀) t v)) ∧
      (∀ u v, H.Adj u v →
        0 < ef s(oneWLColor H (fun _ ↦ c₀) t u, oneWLColor H (fun _ ↦ c₀) t v)))
    (hef_inj : Set.InjOn ef
      (Set.range (coloredEdge G (oneWLColor G (fun _ ↦ c₀) t)) ∪
        Set.range (coloredEdge H (oneWLColor H (fun _ ↦ c₀) t)))) :
    tedDiagram G (oneWLColor G (fun _ ↦ c₀) t) ef ≠
      tedDiagram H (oneWLColor H (fun _ ↦ c₀) t) ef := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  intro hted
  let CG := oneWLColor G (fun _ ↦ c₀) t
  let CH := oneWLColor H (fun _ ↦ c₀) t
  have hefG : ∀ u v, G.Adj u v → 0 ≤ ef s(CG u, CG v) := fun u v h ↦ (hef_pos.1 u v h).le
  have hefH : ∀ u v, H.Adj u v → 0 ≤ ef s(CH u, CH v) := fun u v h ↦ (hef_pos.2 u v h).le
  have hph0 : phVR G CG ef 0 = phVR H CH ef 0 := congrArg Prod.fst hted
  rw [phVR_eq_persistenceDiagram G CG ef hefG 0,
    phVR_eq_persistenceDiagram H CH ef hefH 0] at hph0
  have hcard : Fintype.card V = Fintype.card W := by
    have hc := congrArg Multiset.card hph0
    rw [card_persistenceDiagram_zero G (finite_faces_graphComplex G) (edgeFiltrationWeight CG ef)
        (isFaceMonotone_edgeFiltrationWeight G CG ef hefG) (edgeFiltrationWeight_singleton CG ef)
        (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CG ef hadj.ne]; exact hef_pos.1 u v hadj),
      card_persistenceDiagram_zero H (finite_faces_graphComplex H) (edgeFiltrationWeight CH ef)
        (isFaceMonotone_edgeFiltrationWeight H CH ef hefH) (edgeFiltrationWeight_singleton CH ef)
        (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CH ef hadj.ne]; exact hef_pos.2 u v hadj),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact hc
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · apply hwl
    have hG0 : oneWLHist G (fun _ ↦ c₀) 0 = Multiset.replicate (Fintype.card V) c₀ := by
      rw [oneWLHist_def]
      change Multiset.map (Function.const V c₀) Finset.univ.val = _
      rw [Multiset.map_const, Finset.card_val, Finset.card_univ]
    have hH0 : oneWLHist H (fun _ ↦ c₀) 0 = Multiset.replicate (Fintype.card W) c₀ := by
      rw [oneWLHist_def]
      change Multiset.map (Function.const W c₀) Finset.univ.val = _
      rw [Multiset.map_const, Finset.card_val, Finset.card_univ]
    rw [hG0, hH0, hcard]
  · have hem := coloredEdgeMultiset_eq_of_tedDiagram_eq G H CG CH ef hef_pos hef_inj hted
    let isoCol := isolatedWLColor c₀ t
    have hcount_ne_iso : ∀ c : OneWLColorType α t, c ≠ isoCol →
        ((Finset.univ : Finset V).filter (fun u ↦ CG u = c)).card =
          ((Finset.univ : Finset W).filter (fun v ↦ CH v = c)).card := by
      intro c hc
      let A := (Finset.univ : Finset V).filter (fun u ↦ CG u = c)
      let B := (Finset.univ : Finset W).filter (fun v ↦ CH v = c)
      have hsum_eq : (∑ u ∈ A, G.degree u) = ∑ v ∈ B, H.degree v := by
        rw [sum_degree_filter_color_eq G CG c, sum_degree_filter_color_eq H CH c, hem]
      by_cases hA : A.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hA
        have hu₀_col : CG u₀ = c := (Finset.mem_filter.mp hu₀).2
        have hdeg_pos : 0 < G.degree u₀ := Nat.pos_of_ne_zero fun h0 ↦
          hc (hu₀_col.symm.trans ((degree_eq_zero_iff_oneWLColor_eq_isolated G c₀ ht u₀).mp h0))
        have hdeg_A : ∀ u ∈ A, G.degree u = G.degree u₀ := fun u hu ↦
          oneWLColor_satisfiesDegreeAssumption G G (fun _ ↦ c₀) (fun _ ↦ c₀) ht u u₀
            ((Finset.mem_filter.mp hu).2.trans hu₀_col.symm)
        have hdeg_B : ∀ v ∈ B, H.degree v = G.degree u₀ := fun v hv ↦
          (oneWLColor_satisfiesDegreeAssumption G H (fun _ ↦ c₀) (fun _ ↦ c₀) ht u₀ v
            (hu₀_col.trans (Finset.mem_filter.mp hv).2.symm)).symm
        rw [Finset.sum_congr rfl hdeg_A, Finset.sum_congr rfl hdeg_B,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_eq
        exact Nat.eq_of_mul_eq_mul_right hdeg_pos hsum_eq
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        by_cases hB : B.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hB
          have hv₀_col : CH v₀ = c := (Finset.mem_filter.mp hv₀).2
          have hdeg_pos : 0 < H.degree v₀ := Nat.pos_of_ne_zero fun h0 ↦
            hc (hv₀_col.symm.trans ((degree_eq_zero_iff_oneWLColor_eq_isolated H c₀ ht v₀).mp h0))
          rw [hA, Finset.sum_empty] at hsum_eq
          have hle : H.degree v₀ ≤ ∑ v ∈ B, H.degree v :=
            Finset.single_le_sum (f := fun v ↦ H.degree v) (fun _ _ ↦ Nat.zero_le _) hv₀
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hB
          simp [A, B, hA, hB]
    let S : Finset (OneWLColorType α t) :=
      ((Finset.univ : Finset V).image CG ∪ (Finset.univ : Finset W).image CH).erase isoCol
    have hne_card_G : ((Finset.univ : Finset V).filter (fun u ↦ CG u ≠ isoCol)).card =
        ∑ c ∈ S, ((Finset.univ : Finset V).filter (fun u ↦ CG u = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          S, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        exact ⟨fun hu ↦ ⟨CG u, ⟨hu, Or.inl ⟨u, rfl⟩⟩, rfl⟩, fun ⟨_, ⟨hc, _⟩, hcu⟩ ↦ hcu ▸ hc⟩
      · intro c₁ _ c₂ _ h12
        exact Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ h12 (h1.symm.trans h2)
    have hne_card_H : ((Finset.univ : Finset W).filter (fun v ↦ CH v ≠ isoCol)).card =
        ∑ c ∈ S, ((Finset.univ : Finset W).filter (fun v ↦ CH v = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          S, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        exact ⟨fun hv ↦ ⟨CH v, ⟨hv, Or.inr ⟨v, rfl⟩⟩, rfl⟩, fun ⟨_, ⟨hc, _⟩, hcv⟩ ↦ hcv ▸ hc⟩
      · intro c₁ _ c₂ _ h12
        exact Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ h12 (h1.symm.trans h2)
    have hne_eq : ((Finset.univ : Finset V).filter (fun u ↦ CG u ≠ isoCol)).card =
        ((Finset.univ : Finset W).filter (fun v ↦ CH v ≠ isoCol)).card := by
      rw [hne_card_G, hne_card_H]
      refine Finset.sum_congr rfl fun c hc ↦ hcount_ne_iso c (Finset.mem_erase.mp hc).1
    have hiso_eq : ((Finset.univ : Finset V).filter (fun u ↦ CG u = isoCol)).card =
        ((Finset.univ : Finset W).filter (fun v ↦ CH v = isoCol)).card := by
      have hG := card_filter_eq_add_ne CG isoCol
      have hH := card_filter_eq_add_ne CH isoCol
      omega
    apply hwl
    ext c
    rw [oneWLHist_def, oneWLHist_def]
    simp only [Multiset.count_map]
    by_cases hc : c = isoCol
    · subst hc
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hiso_eq
    · simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hcount_ne_iso c hc

/-- Strict separation witness `C_6` vs `K_3 ⊔ K_3`: `cycleSixGraph` and `twoTrianglesGraph` are
non-isomorphic and indistinguishable by `1-WL` at every round `t`, yet for every positive edge
filtration `ef`, `ph_VR^0` has `5` non-essential points on `C_6` vs `4` on `K_3 ⊔ K_3`, so
`TED(C_6, ef^C) ≠ TED(K_3 ⊔ K_3, ef^C)`. -/
theorem thm_wl_vr_comparison_strict_example {α : Type*} (c₀ : α) (t : ℕ)
    (ef : Sym2 (OneWLColorType α t) → ℝ)
    (hef_pos :
      (∀ u v, cycleSixGraph.Adj u v →
        0 < ef s(oneWLColor cycleSixGraph (fun _ ↦ c₀) t u,
          oneWLColor cycleSixGraph (fun _ ↦ c₀) t v)) ∧
      (∀ u v, twoTrianglesGraph.Adj u v →
        0 < ef s(oneWLColor twoTrianglesGraph (fun _ ↦ c₀) t u,
          oneWLColor twoTrianglesGraph (fun _ ↦ c₀) t v))) :
    ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
      oneWLHist cycleSixGraph (fun _ ↦ c₀) t = oneWLHist twoTrianglesGraph (fun _ ↦ c₀) t ∧
      ((phVR cycleSixGraph (oneWLColor cycleSixGraph (fun _ ↦ c₀) t) ef 0).filter
        (fun p ↦ p.2 ≠ ⊤)).card = 5 ∧
      ((phVR twoTrianglesGraph (oneWLColor twoTrianglesGraph (fun _ ↦ c₀) t) ef 0).filter
        (fun p ↦ p.2 ≠ ⊤)).card = 4 ∧
      tedDiagram cycleSixGraph (oneWLColor cycleSixGraph (fun _ ↦ c₀) t) ef ≠
        tedDiagram twoTrianglesGraph (oneWLColor twoTrianglesGraph (fun _ ↦ c₀) t) ef := by
  classical
  let CG := oneWLColor cycleSixGraph (fun _ ↦ c₀) t
  let CH := oneWLColor twoTrianglesGraph (fun _ ↦ c₀) t
  have hefG : ∀ u v, cycleSixGraph.Adj u v → 0 ≤ ef s(CG u, CG v) :=
    fun u v h ↦ (hef_pos.1 u v h).le
  have hefH : ∀ u v, twoTrianglesGraph.Adj u v → 0 ≤ ef s(CH u, CH v) :=
    fun u v h ↦ (hef_pos.2 u v h).le
  have h5 : ((phVR cycleSixGraph CG ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 5 := by
    rw [phVR_eq_persistenceDiagram cycleSixGraph CG ef hefG 0,
      card_filter_ne_top_persistenceDiagram_zero cycleSixGraph (finite_faces_graphComplex _)
        (edgeFiltrationWeight CG ef) (isFaceMonotone_edgeFiltrationWeight cycleSixGraph CG ef hefG)
        (edgeFiltrationWeight_singleton CG ef)
        (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CG ef hadj.ne]; exact hef_pos.1 u v hadj),
      Nat.card_eq_fintype_card, Fintype.card_fin, card_connectedComponent_cycleSixGraph]
  have h4 : ((phVR twoTrianglesGraph CH ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 4 := by
    rw [phVR_eq_persistenceDiagram twoTrianglesGraph CH ef hefH 0,
      card_filter_ne_top_persistenceDiagram_zero twoTrianglesGraph (finite_faces_graphComplex _)
        (edgeFiltrationWeight CH ef)
        (isFaceMonotone_edgeFiltrationWeight twoTrianglesGraph CH ef hefH)
        (edgeFiltrationWeight_singleton CH ef)
        (fun u v hadj ↦ by rw [edgeFiltrationWeight_pair CH ef hadj.ne]; exact hef_pos.2 u v hadj),
      Nat.card_eq_fintype_card, Fintype.card_fin, card_connectedComponent_twoTrianglesGraph]
  refine ⟨not_iso_cycleSixGraph_twoTrianglesGraph, ?_, h5, h4, fun hted ↦ ?_⟩
  · rw [oneWLHist_of_regular cycleSixGraph c₀ cycleSixGraph_degree t,
      oneWLHist_of_regular twoTrianglesGraph c₀ twoTrianglesGraph_degree t]
  · have h0 := congrArg (fun d ↦ (d.1.filter (fun p ↦ p.2 ≠ ⊤)).card) hted
    change ((phVR cycleSixGraph CG ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card =
      ((phVR twoTrianglesGraph CH ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card at h0
    omega

/-- Literal (unrepaired) edge-filtration matrix testing only `s(C u, C v) ∈ E^C(G)` without
requiring `u ≠ v` and `G.Adj u v`. -/
@[expose] noncomputable def literalEdgeFiltrationMatrix {V α : Type*}
    (G : SimpleGraph V) [Fintype G.edgeSet] (C : V → α) (ef : Sym2 α → ℝ)
    (u v : V) : ℝ≥0∞ := by
  classical
  exact if s(C u, C v) ∈ coloredEdgeMultiset G C then
    ENNReal.ofReal (ef s(C u, C v))
  else ⊤

/-- Counterexample to the literal color-only edge-filtration matrix formula on the Euclidean
feature carrier `χ = {0} ⊆ (Fin 1 → ℝ)`: on `C_6` and `K_3 ⊔ K_3` with constant node coloring
`C ≡ 0 : Fin 6 → (Fin 1 → ℝ)` (`0 ∈ χ`) and bounded positive edge filtration `ef ≡ 1` (injective
on the colored-edge domain `E^C(C_6) ∪ E^C(K_3 ⊔ K_3)`), `literalEdgeFiltrationMatrix` is
identically `1` on all pairs `(u, v)`, so `(vrComplex M_G 1).skeleton 1` contains
`{0, 3} ∉ graphComplex cycleSixGraph` and `vrOneSkeletonDiagram M_G k = vrOneSkeletonDiagram M_H k`
for all `k`, whereas the repaired `tedDiagram` distinguishes `C_6` from `K_3 ⊔ K_3`. -/
theorem defn_edge_filtration_literal_counterexample :
    let χ : Set (Fin 1 → ℝ) := {0}
    let C : Fin 6 → (Fin 1 → ℝ) := fun _ ↦ 0
    let ef : Sym2 (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let M_G := literalEdgeFiltrationMatrix cycleSixGraph C ef
    let M_H := literalEdgeFiltrationMatrix twoTrianglesGraph C ef
    (0 : Fin 1 → ℝ) ∈ χ ∧
      (∀ u, C u ∈ χ) ∧
      Set.InjOn ef
        (Set.range (coloredEdge cycleSixGraph C) ∪
          Set.range (coloredEdge twoTrianglesGraph C)) ∧
      (∀ p, 0 < ef p ∧ ef p ≤ 1) ∧
      ¬ ((vrComplex M_G 1).skeleton 1 ≤ graphComplex cycleSixGraph) ∧
      (∀ k : ℕ, vrOneSkeletonDiagram M_G k = vrOneSkeletonDiagram M_H k) ∧
      tedDiagram cycleSixGraph C ef ≠ tedDiagram twoTrianglesGraph C ef := by
  classical
  dsimp only
  let C : Fin 6 → (Fin 1 → ℝ) := fun _ ↦ 0
  let ef : Sym2 (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  have hmemG : s((0 : Fin 1 → ℝ), 0) ∈ coloredEdgeMultiset cycleSixGraph C := by
    rw [mem_coloredEdgeMultiset_iff]
    exact ⟨⟨s(0, 1), cycleSixGraph.mem_edgeSet.mpr (by decide)⟩, coloredEdge_mk cycleSixGraph C _⟩
  have hmemH : s((0 : Fin 1 → ℝ), 0) ∈ coloredEdgeMultiset twoTrianglesGraph C := by
    rw [mem_coloredEdgeMultiset_iff]
    exact ⟨⟨s(0, 1), twoTrianglesGraph.mem_edgeSet.mpr (by decide)⟩,
      coloredEdge_mk twoTrianglesGraph C _⟩
  have hMG : ∀ u v : Fin 6, literalEdgeFiltrationMatrix cycleSixGraph C ef u v = 1 := fun u v ↦ by
    simp [literalEdgeFiltrationMatrix, C, ef, hmemG]
  have hMH : ∀ u v : Fin 6, literalEdgeFiltrationMatrix twoTrianglesGraph C ef u v = 1 :=
    fun u v ↦ by simp [literalEdgeFiltrationMatrix, C, ef, hmemH]
  have hM_eq : literalEdgeFiltrationMatrix cycleSixGraph C ef =
      literalEdgeFiltrationMatrix twoTrianglesGraph C ef := by
    funext u v; rw [hMG u v, hMH u v]
  have hinj : Set.InjOn ef
      (Set.range (coloredEdge cycleSixGraph C) ∪
        Set.range (coloredEdge twoTrianglesGraph C)) := by
    have hzero : ∀ {H : SimpleGraph (Fin 6)} (e : H.edgeSet),
        coloredEdge H C e = s((0 : Fin 1 → ℝ), 0) := by
      intro H ⟨e, _⟩
      induction e using Sym2.inductionOn with
      | _ u v => rfl
    rintro p (⟨e₁, rfl⟩ | ⟨e₁, rfl⟩) q (⟨e₂, rfl⟩ | ⟨e₂, rfl⟩) _ <;>
      rw [hzero e₁, hzero e₂]
  refine ⟨rfl, fun _ ↦ rfl, hinj, fun _ ↦ ⟨zero_lt_one, le_rfl⟩, fun hle ↦ ?_,
    fun k ↦ by rw [hM_eq], ?_⟩
  · have h03 : ({0, 3} : Finset (Fin 6)) ∈
        (vrComplex (literalEdgeFiltrationMatrix cycleSixGraph C ef) 1).skeleton 1 := by
      refine mem_skeleton.mpr
        ⟨mem_vrComplex_iff.mpr
          ⟨(by norm_num : (0 : ℝ) ≤ 1), ⟨(0 : Fin 6), Finset.mem_insert_self 0 _⟩, ?_⟩, ?_⟩
      · intro x _ y _; rw [hMG x y, ENNReal.ofReal_one]
      · rw [Finset.card_pair (by decide)]
    have hadj := mem_graphComplex_iff.mp (hle h03)
    rcases hadj with ⟨w, hw⟩ | ⟨x, y, hxy, hpair⟩
    · have hc := congrArg Finset.card hw
      rw [Finset.card_pair (by decide), Finset.card_singleton] at hc
      omega
    · exact absurd hpair (by revert x y hxy; decide)
  · have h5 := (thm_wl_vr_comparison_strict_example (0 : Fin 1 → ℝ) 0 ef
      ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ _ ↦ zero_lt_one⟩).2.2.1
    have h4 := (thm_wl_vr_comparison_strict_example (0 : Fin 1 → ℝ) 0 ef
      ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ _ ↦ zero_lt_one⟩).2.2.2.1
    have h5' : ((phVR cycleSixGraph C ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 5 := h5
    have h4' : ((phVR twoTrianglesGraph C ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 4 := h4
    intro hted
    have h0 := congrArg (fun d ↦ (d.1.filter (fun p ↦ p.2 ≠ ⊤)).card) hted
    change ((phVR cycleSixGraph C ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card =
      ((phVR twoTrianglesGraph C ef 0).filter (fun p ↦ p.2 ≠ ⊤)).card at h0
    omega

end TopologicalEdgeDiagram

end Papers.arxiv_2412_17468
