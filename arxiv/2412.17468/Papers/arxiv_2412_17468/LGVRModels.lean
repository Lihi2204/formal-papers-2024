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

public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2412_17468.GraphPersistence
public import Papers.arxiv_2412_17468.LineGraphConstruction
public import Papers.arxiv_2412_17468.LineGraphRealization
public import Papers.arxiv_2412_17468.PersistenceDiagram
public import Papers.arxiv_2412_17468.TopologicalEdgeDiagram
public import Papers.arxiv_2412_17468.WLAndGNN

import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LGVR Persistence Diagram and Expressivity Theorems (`thm:main`)

This module formalizes the Line Graph Vietoris-Rips (`LGVR`) persistence diagram of Algorithm
`\ref{algo:lgvr_algo}` and Theorem `\ref{thm:main}` from Shin, Jeon, Cho, Cho, and Gwon (*Line Graph
Vietoris-Rips Persistence Diagram for Topological Graph Representation Learning*,
`arXiv:2412.17468v1`), under standard Lean axioms.

## Main declarations

- `lgvrPH`, `lgvrDiagram`, `edgeSetWeight`, `lgvrPH_eq_persistenceDiagram`,
  `mem_lgvrPH_zero_eq_top_or_edge`, `mem_lgvrPH_one_eq_edge`, `card_lgvrPH_zero`,
  `card_lgvrPH_one_le`, `coloredEdgeMultiset_eq_of_lgvrDiagram_eq`:
  the `[0, 1 / 2]` 1-skeleton Vietoris-Rips persistence diagrams
  `ph^i({VR_1^ε(V(G), A_G^C)}_{ε ∈ [0, 0.5]})` of Algorithm `\ref{algo:lgvr_algo}`, their exact
  identification with `persistenceDiagram (graphComplex G)` whenever actual edges lie in
  `[0, 1 / 2]` and virtual edges lie strictly above `1 / 2`, support and cardinality bounds, and
  colored-edge multiset reconstruction from `lgvrDiagram`.
- `lem_core_from_lgvr`, `wl_distinguishes_via_lgvr`, `strict_witness_via_lgvr`:
  LGVR analogues of Lemma `\ref{lem:core}` and Theorem `\ref{thm:wl_vr_comparison}`.
- `uliftTopEdgeEquiv`, `lgvrEdgeFiltration_ulift`, `algo1_params_transfer`:
  `ULift` invariance and universe-polymorphic parameter transfer for the 1-layer line-graph GIN
  edge filtration `lgvrEdgeFiltration`.
- `thm_main_countable`: countable-universe 1-layer line-graph GIN realization of Theorem
  `\ref{thm:main}` on `lgvrEdgeFiltration`, proving (1) node-color multiset preservation under the
  Degree Assumption on graphs without isolated nodes, and (2) strict superiority over `1-WL`
  (`1-WL` dominance for every round `t : ℕ` without isolated-node restrictions plus `C_6` vs
  `K_3 ⊔ K_3`).
- `thm_main_sigmoid_ann`: genuine `Real.sigmoid`-activated `NeuralNetwork.ANN` + 1-layer GIN
  realization of Theorem `\ref{thm:main}` on bounded-size graphs (`Fintype.card V ≤ B`).

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 5.2: `lgvrPH`, `lgvrDiagram`, `edgeSetWeight`,
  `lgvrPH_eq_persistenceDiagram`, `lgvrEdgeFiltration_ulift`, `algo1_params_transfer`.
- Section 5.3: `thm_main_countable`, `thm_main_sigmoid_ann`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators
open PreAbstractSimplicialComplex

namespace Papers.arxiv_2412_17468

section LGVRPersistenceDiagram

/-- `i`-th persistence diagram `ph^i({VR_1^ε(V(G), A_G^C)}_{ε ∈ [0, 0.5]})` of the LGVR
edge filtration matrix `edgeFiltrationMatrix c_tilde`. -/
noncomputable def lgvrPH {V : Type*} [Fintype V] [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (i : ℕ) :
    Multiset (ℝ × WithTop ℝ) :=
  vrOneSkeletonDiagramOnIcc (edgeFiltrationMatrix c_tilde) 0 (1 / 2) (by norm_num) i

lemma lgvrPH_def {V : Type*} [Fintype V] [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (i : ℕ) :
    lgvrPH c_tilde i =
      vrOneSkeletonDiagramOnIcc (edgeFiltrationMatrix c_tilde) 0 (1 / 2) (by norm_num) i := by
  rfl

/-- Line Graph Vietoris-Rips (LGVR) Persistence Diagram
`LGVR(G, C) = (ph^0({VR_1^ε(V(G), A_G^C)}_{ε ∈ [0, 0.5]}),
ph^1({VR_1^ε(V(G), A_G^C)}_{ε ∈ [0, 0.5]}))`. -/
noncomputable def lgvrDiagram {V : Type*} [Fintype V] [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    Multiset (ℝ × WithTop ℝ) × Multiset (ℝ × WithTop ℝ) :=
  (lgvrPH c_tilde 0, lgvrPH c_tilde 1)

lemma lgvrDiagram_def {V : Type*} [Fintype V] [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) :
    lgvrDiagram c_tilde = (lgvrPH c_tilde 0, lgvrPH c_tilde 1) := by
  rfl

/-- Simplex weight `Finset V → ℝ` induced on `graphComplex G` by `c_tilde` on
`(⊤ : SimpleGraph V).edgeSet`: assigns `0` to vertices and `c_tilde s(x, y)` to edges. -/
noncomputable def edgeSetWeight {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (σ : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ σ, ∑ y ∈ σ,
    if hxy : x = y then 0 else c_tilde ⟨s(x, y), (SimpleGraph.top_adj x y).mpr hxy⟩

lemma edgeSetWeight_def {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (σ : Finset V) :
    edgeSetWeight c_tilde σ = (1 / 2 : ℝ) * ∑ x ∈ σ, ∑ y ∈ σ,
      if hxy : x = y then 0 else c_tilde ⟨s(x, y), (SimpleGraph.top_adj x y).mpr hxy⟩ := by
  rfl

@[simp]
lemma edgeSetWeight_singleton {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (v : V) :
    edgeSetWeight c_tilde {v} = 0 := by
  simp [edgeSetWeight]

@[simp]
lemma edgeSetWeight_pair {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) {u v : V} (huv : u ≠ v) :
    edgeSetWeight c_tilde {u, v} =
      c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩ := by
  simp only [edgeSetWeight]
  rw [Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
  simp only [↓reduceDIte, huv, huv.symm]
  have hswap : (⟨s(v, u), (SimpleGraph.top_adj v u).mpr huv.symm⟩ : (⊤ : SimpleGraph V).edgeSet) =
      ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩ := Subtype.ext Sym2.eq_swap
  rw [hswap]
  ring

@[scoped simp]
lemma sym2_lift_edgeSetWeight_eq {V : Type*} [DecidableEq V]
    (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ) (G : SimpleGraph V) (e : G.edgeSet) :
    Sym2.lift ⟨fun u v ↦ edgeSetWeight c_tilde {u, v},
        fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e.1 =
      c_tilde (completeLineEmbedding G e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    have hpair : edgeSetWeight c_tilde {u, v} =
        c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr hadj.ne⟩ :=
      edgeSetWeight_pair c_tilde hadj.ne
    have hemb : completeLineEmbedding G ⟨s(u, v), he⟩ =
        ⟨s(u, v), (SimpleGraph.top_adj u v).mpr hadj.ne⟩ := by
      apply Subtype.ext; rw [coe_completeLineEmbedding]
    rw [hemb]
    exact hpair

lemma isFaceMonotone_edgeSetWeight {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact_nonneg : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e)) :
    (graphComplex G).IsFaceMonotone (edgeSetWeight c_tilde) := by
  refine isFaceMonotone_graphComplex_of_nonneg G (edgeSetWeight c_tilde)
    (edgeSetWeight_singleton c_tilde) fun u v hadj ↦ ?_
  rw [edgeSetWeight_pair c_tilde hadj.ne]
  have hact := hact_nonneg ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
  have hemb : completeLineEmbedding G ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ =
      ⟨s(u, v), (SimpleGraph.top_adj u v).mpr hadj.ne⟩ := by
    apply Subtype.ext; rw [coe_completeLineEmbedding]
  rwa [← hemb]

private lemma edge_weight_range_eq_completeLineEmbedding {V : Type*}
    (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
    ∃ e : G.edgeSet, completeLineEmbedding G e =
      ⟨s(u, v), (SimpleGraph.top_adj u v).mpr hadj.ne⟩ :=
  ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, Subtype.ext (coe_completeLineEmbedding G _)⟩

/-- Whenever `c_tilde` assigns values in `[0, 1 / 2]` to actual edges of `G` and values
strictly greater than `1 / 2` to virtual edges outside `G`, the `[0, 1 / 2]` Vietoris-Rips
1-skeleton persistence diagram `lgvrPH c_tilde k` coincides with the global persistence diagram
`persistenceDiagram (graphComplex G) (finite_faces_graphComplex G) (edgeSetWeight c_tilde) hw k`. -/
theorem lgvrPH_eq_persistenceDiagram {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet,
      0 ≤ c_tilde (completeLineEmbedding G e) ∧ c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e)
    (k : ℕ) :
    lgvrPH c_tilde k =
      persistenceDiagram (graphComplex G) (finite_faces_graphComplex G)
        (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1) k := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hact_nonneg : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) := fun e ↦ (hact e).1
  let hw := isFaceMonotone_edgeSetWeight G c_tilde hact_nonneg
  have hbounds : ∀ σ ∈ graphComplex G,
      0 ≤ edgeSetWeight c_tilde σ ∧ edgeSetWeight c_tilde σ ≤ 1 / 2 := by
    intro σ hσ
    rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
    · rw [edgeSetWeight_singleton]; exact ⟨le_rfl, hhalf⟩
    · rw [edgeSetWeight_pair c_tilde hadj.ne]
      obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
      rw [← he]; exact hact e
  have hpair_le : ∀ {u v : V} (huv : u ≠ v) {ε : ℝ} (hε0 : 0 ≤ ε) (_hε_half : ε ≤ 1 / 2),
      edgeFiltrationMatrix c_tilde u v ≤ ENNReal.ofReal ε ↔
        G.Adj u v ∧ edgeSetWeight c_tilde {u, v} ≤ ε := by
    intro u v huv ε hε0 hε_half
    let e : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩
    rw [edgeFiltrationMatrix_of_ne c_tilde huv, edgeSetWeight_pair c_tilde huv]
    by_cases hadj : G.Adj u v
    · obtain ⟨e₀, he₀⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
      have hnonneg : 0 ≤ c_tilde e := by
        rw [← he₀.trans (Subtype.ext rfl : _ = e)]; exact (hact e₀).1
      rw [max_eq_right hnonneg, ENNReal.ofReal_le_ofReal_iff hε0]
      exact ⟨fun h ↦ ⟨hadj, h⟩, fun h ↦ h.2⟩
    · have hnot_mem : e ∉ Set.range (completeLineEmbedding G) := by
        intro hmem
        rw [mem_range_completeLineEmbedding_iff] at hmem
        exact hadj (G.mem_edgeSet.mp hmem)
      have hgt : 1 / 2 < c_tilde e := hvirt e hnot_mem
      have hnonneg : 0 ≤ c_tilde e := hhalf.trans hgt.le
      rw [max_eq_right hnonneg, ENNReal.ofReal_le_ofReal_iff hε0]
      exact ⟨fun h ↦ False.elim (by linarith), fun h ↦ False.elim (hadj h.1)⟩
  have hsub : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (vrComplex (edgeFiltrationMatrix c_tilde) ε).skeleton 1 =
        (graphComplex G).weightSublevel hw ε := fun ε hε0 hε_half ↦
    skeleton_one_vrComplex_eq_weightSublevel G (edgeFiltrationMatrix c_tilde)
      (edgeFiltrationMatrix_diag c_tilde) (edgeSetWeight c_tilde) hw
      (edgeSetWeight_singleton c_tilde) hε0 fun u v huv ↦ hpair_le huv hε0 hε_half
  have hthresh :
      insert (0 : ℝ) (insert (1 / 2 : ℝ)
        ((matrixThresholds (edgeFiltrationMatrix c_tilde)).filter
          (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2))) =
      insert (0 : ℝ) (insert (1 / 2 : ℝ)
        (((finite_faces_graphComplex G).toFinset.image (edgeSetWeight c_tilde)).filter
          (fun x ↦ 0 ≤ x ∧ x ≤ 1 / 2))) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, mem_matrixThresholds_iff, Finset.mem_image,
      Set.Finite.mem_toFinset]
    constructor
    · rintro (rfl | rfl | ⟨⟨u, v, _, rfl⟩, hx0, hx_half⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases huv : u = v
        · subst huv; simp [edgeFiltrationMatrix_diag]
        · let e : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, v), (SimpleGraph.top_adj u v).mpr huv⟩
          have hval : (edgeFiltrationMatrix c_tilde u v).toReal = max 0 (c_tilde e) := by
            rw [edgeFiltrationMatrix_of_ne c_tilde huv, ENNReal.toReal_ofReal (le_max_left _ _)]
          rw [hval] at hx0 hx_half ⊢
          by_cases hadj : G.Adj u v
          · obtain ⟨e₀, he₀⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
            have hnonneg : 0 ≤ c_tilde e := by
              rw [← he₀.trans (Subtype.ext rfl : _ = e)]; exact (hact e₀).1
            rw [max_eq_right hnonneg] at hx0 hx_half ⊢
            right; right
            refine ⟨⟨{u, v}, mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩),
              edgeSetWeight_pair c_tilde huv⟩, hx0, hx_half⟩
          · have hnot_mem : e ∉ Set.range (completeLineEmbedding G) := by
              intro hmem; rw [mem_range_completeLineEmbedding_iff] at hmem
              exact hadj (G.mem_edgeSet.mp hmem)
            have hgt : 1 / 2 < c_tilde e := hvirt e hnot_mem
            rw [max_eq_right (hhalf.trans hgt.le)] at hx_half
            exact False.elim (by linarith)
    · rintro (rfl | rfl | ⟨⟨σ, hσ, rfl⟩, hx0, hx_half⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
        · rw [edgeSetWeight_singleton]; exact Or.inl rfl
        · obtain ⟨e₀, he₀⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
          have hnonneg : 0 ≤ c_tilde ⟨s(u, v), (SimpleGraph.top_adj u v).mpr hadj.ne⟩ := by
            rw [← he₀]; exact (hact e₀).1
          right; right
          refine ⟨⟨u, v, edgeFiltrationMatrix_lt_top c_tilde u v, ?_⟩, hx0, hx_half⟩
          rw [edgeFiltrationMatrix_of_ne c_tilde hadj.ne, max_eq_right hnonneg,
            ENNReal.toReal_ofReal hnonneg, edgeSetWeight_pair c_tilde hadj.ne]
  rw [lgvrPH_def]
  exact vrOneSkeletonDiagramOnIcc_eq_persistenceDiagram_of_threshold_eq G
    (finite_faces_graphComplex G) (edgeFiltrationMatrix c_tilde) (edgeSetWeight c_tilde) hw
    hhalf hbounds hsub hthresh k

/-- Every point `p ∈ lgvrPH c_tilde 0` is either `(0, ⊤)` or
`(0, c_tilde (completeLineEmbedding G e))` for an actual edge `e : G.edgeSet`. -/
theorem mem_lgvrPH_zero_eq_top_or_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet,
      0 < c_tilde (completeLineEmbedding G e) ∧ c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e)
    {p : ℝ × WithTop ℝ} (hp : p ∈ lgvrPH c_tilde 0) :
    p = (0, ⊤) ∨ ∃ e : G.edgeSet, p = (0, (c_tilde (completeLineEmbedding G e) : WithTop ℝ)) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hact0 : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hact e).1.le, (hact e).2⟩
  rw [lgvrPH_eq_persistenceDiagram G c_tilde hact0 hvirt 0] at hp
  rcases mem_persistenceDiagram_zero_eq_top_or_edge G (finite_faces_graphComplex G)
      (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1.le)
      (edgeSetWeight_singleton c_tilde)
      (fun u v hadj ↦ by
        rw [edgeSetWeight_pair c_tilde hadj.ne]
        obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
        rw [← he]; exact (hact e).1) hp with htop | ⟨u, v, hadj, rfl⟩
  · exact Or.inl htop
  · right
    obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
    exact ⟨e, by rw [edgeSetWeight_pair c_tilde hadj.ne, ← he]⟩

/-- Every point `p ∈ lgvrPH c_tilde 1` has the form `(c_tilde (completeLineEmbedding G e), ⊤)`
for an actual edge `e : G.edgeSet`. -/
theorem mem_lgvrPH_one_eq_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet,
      0 < c_tilde (completeLineEmbedding G e) ∧ c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e)
    {p : ℝ × WithTop ℝ} (hp : p ∈ lgvrPH c_tilde 1) :
    ∃ e : G.edgeSet, p = (c_tilde (completeLineEmbedding G e), ⊤) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hact0 : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hact e).1.le, (hact e).2⟩
  rw [lgvrPH_eq_persistenceDiagram G c_tilde hact0 hvirt 1] at hp
  obtain ⟨u, v, hadj, rfl⟩ := mem_persistenceDiagram_one_eq_edge G (finite_faces_graphComplex G)
    (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1.le)
    (edgeSetWeight_singleton c_tilde)
    (fun u v hadj ↦ by
      rw [edgeSetWeight_pair c_tilde hadj.ne]
      obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
      rw [← he]; exact (hact e).1) hp
  obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
  exact ⟨e, by rw [edgeSetWeight_pair c_tilde hadj.ne, ← he]⟩

/-- The cardinality of `lgvrPH c_tilde 0` equals the vertex count `Nat.card V`. -/
theorem card_lgvrPH_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet, 0 < c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e) :
    (lgvrPH c_tilde 0).card = Nat.card V := by
  have hact0 : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hact e).1.le, (hact e).2⟩
  rw [lgvrPH_eq_persistenceDiagram G c_tilde hact0 hvirt 0]
  refine card_persistenceDiagram_zero G (finite_faces_graphComplex G)
    (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1.le)
    (edgeSetWeight_singleton c_tilde) fun u v hadj ↦ ?_
  rw [edgeSetWeight_pair c_tilde hadj.ne]
  obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
  rw [← he]; exact (hact e).1

/-- The cardinality of `lgvrPH c_tilde 1` is bounded above by `Fintype.card V * Fintype.card V`. -/
theorem card_lgvrPH_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet, 0 < c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e) :
    (lgvrPH c_tilde 1).card ≤ Fintype.card V * Fintype.card V := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hact0 : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hact e).1.le, (hact e).2⟩
  rw [lgvrPH_eq_persistenceDiagram G c_tilde hact0 hvirt 1]
  have h1 := card_persistenceDiagram_one_le_edgeFinset_card G (finite_faces_graphComplex G)
    (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1.le)
    (edgeSetWeight_singleton c_tilde) fun u v hadj ↦ by
      rw [edgeSetWeight_pair c_tilde hadj.ne]
      obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
      rw [← he]; exact (hact e).1
  have h2 : G.edgeFinset.card ≤ Fintype.card (Sym2 V) :=
    (Finset.card_le_univ G.edgeFinset).trans (le_of_eq rfl)
  have h3 : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) := by
    refine Fintype.card_le_of_surjective (fun p : V × V ↦ s(p.1, p.2)) ?_
    intro e
    induction e using Sym2.inductionOn with
    | _ u v => exact ⟨(u, v), rfl⟩
  rw [Fintype.card_prod] at h3
  exact h1.trans (h2.trans h3)

end LGVRPersistenceDiagram

section TheoremMain

/-- Colored-edge multiset reconstruction from `lgvrDiagram`: if `cG` and `cH` place actual edges
in `(0, 1 / 2]` and virtual edges in `(1 / 2, ∞)`, and equality of actual-edge filtration values
forces equality of colored edges, then `lgvrDiagram cG = lgvrDiagram cH` implies
`coloredEdgeMultiset G CG = coloredEdgeMultiset H CH`. -/
lemma coloredEdgeMultiset_eq_of_lgvrDiagram_eq {V W α : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [Fintype G.edgeSet] (H : SimpleGraph W) [Fintype H.edgeSet]
    (CG : V → α) (CH : W → α)
    (cG : (⊤ : SimpleGraph V).edgeSet → ℝ) (cH : (⊤ : SimpleGraph W).edgeSet → ℝ)
    (hG_act : ∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2)
    (hG_virt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e)
    (hH_act : ∀ e : H.edgeSet, 0 < cH (completeLineEmbedding H e) ∧
      cH (completeLineEmbedding H e) ≤ 1 / 2)
    (hH_virt : ∀ e : (⊤ : SimpleGraph W).edgeSet,
      e ∉ Set.range (completeLineEmbedding H) → 1 / 2 < cH e)
    (hinj : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
      cG (completeLineEmbedding G e₁) = cH (completeLineEmbedding H e₂) →
      coloredEdge G CG e₁ = coloredEdge H CH e₂)
    (hlgvr : lgvrDiagram cG = lgvrDiagram cH) :
    coloredEdgeMultiset G CG = coloredEdgeMultiset H CH := by
  have hG0 : ∀ e : G.edgeSet, 0 ≤ cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hG_act e).1.le, (hG_act e).2⟩
  have hH0 : ∀ e : H.edgeSet, 0 ≤ cH (completeLineEmbedding H e) ∧
      cH (completeLineEmbedding H e) ≤ 1 / 2 := fun e ↦ ⟨(hH_act e).1.le, (hH_act e).2⟩
  rw [lgvrDiagram_def, lgvrDiagram_def,
    lgvrPH_eq_persistenceDiagram G cG hG0 hG_virt 0,
    lgvrPH_eq_persistenceDiagram G cG hG0 hG_virt 1,
    lgvrPH_eq_persistenceDiagram H cH hH0 hH_virt 0,
    lgvrPH_eq_persistenceDiagram H cH hH0 hH_virt 1] at hlgvr
  refine coloredEdgeMultiset_eq_of_persistenceDiagram_eq_of_edge_inj G H CG CH
    (finite_faces_graphComplex G) (finite_faces_graphComplex H)
    (edgeSetWeight cG) (isFaceMonotone_edgeSetWeight G cG fun e ↦ (hG_act e).1.le)
    (edgeSetWeight_singleton cG)
    (fun u v hadj ↦ by
      rw [edgeSetWeight_pair cG hadj.ne]
      obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
      rw [← he]; exact (hG_act e).1)
    (edgeSetWeight cH) (isFaceMonotone_edgeSetWeight H cH fun e ↦ (hH_act e).1.le)
    (edgeSetWeight_singleton cH)
    (fun u v hadj ↦ by
      rw [edgeSetWeight_pair cH hadj.ne]
      obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding H hadj
      rw [← he]; exact (hH_act e).1)
    (fun e₁ e₂ heq ↦ ?_) hlgvr
  change Sym2.lift ⟨fun u v ↦ edgeSetWeight cG {u, v},
      fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e₁.1 =
    Sym2.lift ⟨fun u v ↦ edgeSetWeight cH {u, v},
      fun u v ↦ by dsimp only; rw [Finset.pair_comm]⟩ e₂.1 at heq
  rw [sym2_lift_edgeSetWeight_eq, sym2_lift_edgeSetWeight_eq] at heq
  exact hinj e₁ e₂ heq

/-- LGVR node-color multiset preservation on graphs without isolated nodes under the Degree
Assumption. -/
theorem lem_core_from_lgvr {V W α : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hG_no_iso : ∀ u : V, 0 < G.degree u) (hH_no_iso : ∀ v : W, 0 < H.degree v)
    (CG : V → α) (CH : W → α)
    (hdeg : ∀ (u : V) (v : W), CG u = CH v → G.degree u = H.degree v)
    (hne_hist : (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH)
    (cG : (⊤ : SimpleGraph V).edgeSet → ℝ) (cH : (⊤ : SimpleGraph W).edgeSet → ℝ)
    (hG_act : ∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2)
    (hG_virt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e)
    (hH_act : ∀ e : H.edgeSet, 0 < cH (completeLineEmbedding H e) ∧
      cH (completeLineEmbedding H e) ≤ 1 / 2)
    (hH_virt : ∀ e : (⊤ : SimpleGraph W).edgeSet,
      e ∉ Set.range (completeLineEmbedding H) → 1 / 2 < cH e)
    (hinj : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
      cG (completeLineEmbedding G e₁) = cH (completeLineEmbedding H e₂) →
      coloredEdge G CG e₁ = coloredEdge H CH e₂) :
    lgvrDiagram cG ≠ lgvrDiagram cH := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  intro hlgvr
  have hem := coloredEdgeMultiset_eq_of_lgvrDiagram_eq G H CG CH cG cH
    hG_act hG_virt hH_act hH_virt hinj hlgvr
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
      rw [hB, Finset.sum_empty] at hsum_eq
      have hle : G.degree u₀ ≤ ∑ u ∈ A, G.degree u :=
        Finset.single_le_sum (f := fun u ↦ G.degree u) (fun _ _ ↦ Nat.zero_le _) hu₀
      have hpos := hG_no_iso u₀
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    by_cases hB : B.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hB
      rw [hA, Finset.sum_empty] at hsum_eq
      have hle : H.degree v₀ ≤ ∑ v ∈ B, H.degree v :=
        Finset.single_le_sum (f := fun v ↦ H.degree v) (fun _ _ ↦ Nat.zero_le _) hv₀
      have hpos := hH_no_iso v₀
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact hcard_ne (by simp [A, B, hA, hB])

private lemma card_filter_ne_top_lgvrPH_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c_tilde : (⊤ : SimpleGraph V).edgeSet → ℝ)
    (hact : ∀ e : G.edgeSet, 0 < c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2)
    (hvirt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e) :
    ((lgvrPH c_tilde 0).filter (fun p ↦ p.2 ≠ ⊤)).card =
      Nat.card V - Nat.card G.ConnectedComponent := by
  have hact0 : ∀ e : G.edgeSet, 0 ≤ c_tilde (completeLineEmbedding G e) ∧
      c_tilde (completeLineEmbedding G e) ≤ 1 / 2 := fun e ↦ ⟨(hact e).1.le, (hact e).2⟩
  rw [lgvrPH_eq_persistenceDiagram G c_tilde hact0 hvirt 0]
  refine card_filter_ne_top_persistenceDiagram_zero G (finite_faces_graphComplex G)
    (edgeSetWeight c_tilde) (isFaceMonotone_edgeSetWeight G c_tilde fun e ↦ (hact e).1.le)
    (edgeSetWeight_singleton c_tilde) fun u v hadj ↦ ?_
  rw [edgeSetWeight_pair c_tilde hadj.ne]
  obtain ⟨e, he⟩ := edge_weight_range_eq_completeLineEmbedding G hadj
  rw [← he]; exact (hact e).1

private lemma card_filter_eq_add_ne' {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) (b : β) :
    ((Finset.univ : Finset U).filter (fun u ↦ f u = b)).card +
      ((Finset.univ : Finset U).filter (fun u ↦ f u ≠ b)).card = Fintype.card U := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1; ext u; simp [em]

/-- LGVR dominance without isolated-node restrictions when the node coloring satisfies the Degree
Assumption and assigns a unique shared color `c_iso` to all isolated nodes. -/
theorem wl_distinguishes_via_lgvr {V W α : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (CG : V → α) (CH : W → α)
    (hdeg_GH : ∀ (u : V) (v : W), CG u = CH v → G.degree u = H.degree v)
    (hdeg_GG : ∀ (u₁ u₂ : V), CG u₁ = CG u₂ → G.degree u₁ = G.degree u₂)
    (hiso_col : ∃ c_iso : α,
      (∀ u : V, G.degree u = 0 ↔ CG u = c_iso) ∧
      (∀ v : W, H.degree v = 0 ↔ CH v = c_iso))
    (hwl_diff : (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH)
    (cG : (⊤ : SimpleGraph V).edgeSet → ℝ) (cH : (⊤ : SimpleGraph W).edgeSet → ℝ)
    (hG_act : ∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2)
    (hG_virt : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e)
    (hH_act : ∀ e : H.edgeSet, 0 < cH (completeLineEmbedding H e) ∧
      cH (completeLineEmbedding H e) ≤ 1 / 2)
    (hH_virt : ∀ e : (⊤ : SimpleGraph W).edgeSet,
      e ∉ Set.range (completeLineEmbedding H) → 1 / 2 < cH e)
    (hinj : ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
      cG (completeLineEmbedding G e₁) = cH (completeLineEmbedding H e₂) →
      coloredEdge G CG e₁ = coloredEdge H CH e₂) :
    lgvrDiagram cG ≠ lgvrDiagram cH := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  intro hlgvr
  have hph0 : lgvrPH cG 0 = lgvrPH cH 0 := congrArg Prod.fst hlgvr
  have hcard : Fintype.card V = Fintype.card W := by
    have hc := congrArg Multiset.card hph0
    rw [card_lgvrPH_zero G cG hG_act hG_virt, card_lgvrPH_zero H cH hH_act hH_virt,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact hc
  have hem := coloredEdgeMultiset_eq_of_lgvrDiagram_eq G H CG CH cG cH
    hG_act hG_virt hH_act hH_virt hinj hlgvr
  obtain ⟨c_iso, hisoG, hisoH⟩ := hiso_col
  have hcount_ne_iso : ∀ c : α, c ≠ c_iso →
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
        hc (hu₀_col.symm.trans ((hisoG u₀).mp h0))
      have hdeg_A : ∀ u ∈ A, G.degree u = G.degree u₀ := fun u hu ↦
        hdeg_GG u u₀ ((Finset.mem_filter.mp hu).2.trans hu₀_col.symm)
      have hdeg_B : ∀ v ∈ B, H.degree v = G.degree u₀ := fun v hv ↦
        (hdeg_GH u₀ v (hu₀_col.trans (Finset.mem_filter.mp hv).2.symm)).symm
      rw [Finset.sum_congr rfl hdeg_A, Finset.sum_congr rfl hdeg_B,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_eq
      exact Nat.eq_of_mul_eq_mul_right hdeg_pos hsum_eq
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      by_cases hB : B.Nonempty
      · obtain ⟨v₀, hv₀⟩ := hB
        have hv₀_col : CH v₀ = c := (Finset.mem_filter.mp hv₀).2
        have hdeg_pos : 0 < H.degree v₀ := Nat.pos_of_ne_zero fun h0 ↦
          hc (hv₀_col.symm.trans ((hisoH v₀).mp h0))
        rw [hA, Finset.sum_empty] at hsum_eq
        have hle : H.degree v₀ ≤ ∑ v ∈ B, H.degree v :=
          Finset.single_le_sum (f := fun v ↦ H.degree v) (fun _ _ ↦ Nat.zero_le _) hv₀
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        simp [A, B, hA, hB]
  let S : Finset α :=
    ((Finset.univ : Finset V).image CG ∪ (Finset.univ : Finset W).image CH).erase c_iso
  have hne_card_G : ((Finset.univ : Finset V).filter (fun u ↦ CG u ≠ c_iso)).card =
      ∑ c ∈ S, ((Finset.univ : Finset V).filter (fun u ↦ CG u = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      exact ⟨fun hu ↦ ⟨CG u, ⟨hu, Or.inl ⟨u, rfl⟩⟩, rfl⟩, fun ⟨_, ⟨hc, _⟩, hcu⟩ ↦ hcu ▸ hc⟩
    · intro c₁ _ c₂ _ h12
      exact Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ h12 (h1.symm.trans h2)
  have hne_card_H : ((Finset.univ : Finset W).filter (fun v ↦ CH v ≠ c_iso)).card =
      ∑ c ∈ S, ((Finset.univ : Finset W).filter (fun v ↦ CH v = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      exact ⟨fun hv ↦ ⟨CH v, ⟨hv, Or.inr ⟨v, rfl⟩⟩, rfl⟩, fun ⟨_, ⟨hc, _⟩, hcv⟩ ↦ hcv ▸ hc⟩
    · intro c₁ _ c₂ _ h12
      exact Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ h12 (h1.symm.trans h2)
  have hne_eq : ((Finset.univ : Finset V).filter (fun u ↦ CG u ≠ c_iso)).card =
      ((Finset.univ : Finset W).filter (fun v ↦ CH v ≠ c_iso)).card := by
    rw [hne_card_G, hne_card_H]
    refine Finset.sum_congr rfl fun c hc ↦ hcount_ne_iso c (Finset.mem_erase.mp hc).1
  have hiso_eq : ((Finset.univ : Finset V).filter (fun u ↦ CG u = c_iso)).card =
      ((Finset.univ : Finset W).filter (fun v ↦ CH v = c_iso)).card := by
    have hG := card_filter_eq_add_ne' CG c_iso
    have hH := card_filter_eq_add_ne' CH c_iso
    omega
  apply hwl_diff
  ext c
  simp only [Multiset.count_map]
  by_cases hc : c = c_iso
  · subst hc
    simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hiso_eq
  · simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hcount_ne_iso c hc

private def regWLColor {α : Type*} (c₀ : α) (d : ℕ) : (k : ℕ) → OneWLColorType α k
  | 0 => c₀
  | k + 1 => (regWLColor c₀ d k, Multiset.replicate d (regWLColor c₀ d k))

private lemma oneWLColor_of_regular' {V α : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (c₀ : α) {d : ℕ} (hreg : ∀ v, F.degree v = d) :
    ∀ (k : ℕ) (v : V), oneWLColor F (fun _ ↦ c₀) k v = regWLColor c₀ d k
  | 0, _ => rfl
  | k + 1, v => by
    rw [oneWLColor_succ]
    have hfn : oneWLColor F (fun _ ↦ c₀) k = fun _ ↦ regWLColor c₀ d k :=
      funext (oneWLColor_of_regular' F c₀ hreg k)
    rw [hfn, Multiset.map_const', Finset.card_val, F.card_neighborFinset_eq_degree, hreg v]
    rfl

private lemma oneWLHist_of_regular' {V α : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (c₀ : α) {d : ℕ} (hreg : ∀ v, F.degree v = d) (k : ℕ) :
    oneWLHist F (fun _ ↦ c₀) k = Multiset.replicate (Fintype.card V) (regWLColor c₀ d k) := by
  rw [oneWLHist_def]
  have hfn : oneWLColor F (fun _ ↦ c₀) k = fun _ ↦ regWLColor c₀ d k :=
    funext (oneWLColor_of_regular' F c₀ hreg k)
  rw [hfn, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- Strict separation of `cycleSixGraph` (`C_6`) and `twoTrianglesGraph` (`K_3 ⊔ K_3`) by
`lgvrDiagram`: the two graphs are non-isomorphic and indistinguishable by `1-WL` at every round
`t`, yet any LGVR filtration placing actual edges in `(0, 1 / 2]` and virtual edges in `(1 / 2, ∞)`
produces distinct `lgvrDiagram`s. -/
theorem strict_witness_via_lgvr {N : ℕ}
    (x₀ : Fin N → ℝ) (t : ℕ)
    (cG : (⊤ : SimpleGraph (Fin 6)).edgeSet → ℝ)
    (cH : (⊤ : SimpleGraph (Fin 6)).edgeSet → ℝ)
    (hG_act : ∀ e : cycleSixGraph.edgeSet, 0 < cG (completeLineEmbedding cycleSixGraph e) ∧
      cG (completeLineEmbedding cycleSixGraph e) ≤ 1 / 2)
    (hG_virt : ∀ e : (⊤ : SimpleGraph (Fin 6)).edgeSet,
      e ∉ Set.range (completeLineEmbedding cycleSixGraph) → 1 / 2 < cG e)
    (hH_act : ∀ e : twoTrianglesGraph.edgeSet,
      0 < cH (completeLineEmbedding twoTrianglesGraph e) ∧
      cH (completeLineEmbedding twoTrianglesGraph e) ≤ 1 / 2)
    (hH_virt : ∀ e : (⊤ : SimpleGraph (Fin 6)).edgeSet,
      e ∉ Set.range (completeLineEmbedding twoTrianglesGraph) → 1 / 2 < cH e) :
    ¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
      oneWLHist cycleSixGraph (fun _ ↦ x₀) t = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) t ∧
      lgvrDiagram cG ≠ lgvrDiagram cH := by
  refine ⟨not_iso_cycleSixGraph_twoTrianglesGraph, ?_, fun hlgvr ↦ ?_⟩
  · rw [oneWLHist_of_regular' cycleSixGraph x₀ cycleSixGraph_degree t,
      oneWLHist_of_regular' twoTrianglesGraph x₀ twoTrianglesGraph_degree t]
  · have h5 : ((lgvrPH cG 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 5 := by
      rw [card_filter_ne_top_lgvrPH_zero cycleSixGraph cG hG_act hG_virt,
        Nat.card_eq_fintype_card, Fintype.card_fin, card_connectedComponent_cycleSixGraph]
    have h4 : ((lgvrPH cH 0).filter (fun p ↦ p.2 ≠ ⊤)).card = 4 := by
      rw [card_filter_ne_top_lgvrPH_zero twoTrianglesGraph cH hH_act hH_virt,
        Nat.card_eq_fintype_card, Fintype.card_fin, card_connectedComponent_twoTrianglesGraph]
    have h0 := congrArg (fun d ↦ (d.1.filter (fun p ↦ p.2 ≠ ⊤)).card) hlgvr
    change ((lgvrPH cG 0).filter (fun p ↦ p.2 ≠ ⊤)).card =
      ((lgvrPH cH 0).filter (fun p ↦ p.2 ≠ ⊤)).card at h0
    omega

private lemma lgvrEdgeFiltration_congr_equiv {U U' : Type*} {N d₁ : ℕ}
    [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph U') [DecidableRel G'.Adj]
    (iso : G ≃g G') (C : U → Fin N → ℝ) (C' : U' → Fin N → ℝ) (hC : ∀ u, C' (iso u) = C u)
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (ε₁ : ℝ) (mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ))
    (ε₂ : ℝ) (mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ))
    (a b : U) (hab : a ≠ b) :
    lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
      ⟨s(a, b), (SimpleGraph.top_adj a b).mpr hab⟩ =
    lgvrEdgeFiltration G' C' m η ε₁ mlp₁ ε₂ mlp₂
      ⟨s(iso a, iso b), (SimpleGraph.top_adj (iso a) (iso b)).mpr (iso.injective.ne hab)⟩ := by
  classical
  let isoTop : (⊤ : SimpleGraph U) ≃g (⊤ : SimpleGraph U') :=
    { toEquiv := iso.toEquiv, map_rel_iff' := by intro x y; simp }
  let liso : G.lineGraph ≃g G'.lineGraph := iso.lineGraph
  let lisoTop : (⊤ : SimpleGraph U).lineGraph ≃g (⊤ : SimpleGraph U').lineGraph :=
    isoTop.lineGraph
  have htphi : ∀ x : G.edgeSet, tPhiVec G' C' m η (liso x) = tPhiVec G C m η x := by
    rintro ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ u₁ u₂ =>
      have hadj : G.Adj u₁ u₂ := G.mem_edgeSet.mp hx
      have hadj' : G'.Adj (iso u₁) (iso u₂) := iso.map_rel_iff.mpr hadj
      change tPhiVec G' C' m η ⟨s(iso u₁, iso u₂), hadj'⟩ = tPhiVec G C m η ⟨s(u₁, u₂), hadj⟩
      simp [hC]
  have hgin1 : ∀ x : G.edgeSet,
      ginNodeLayer G'.lineGraph ε₁ mlp₁ (tPhiVec G' C' m η) (liso x) =
        ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η) x := by
    intro x
    rw [ginNodeLayer_apply, ginNodeLayer_apply, htphi x]
    congr 2
    symm
    refine Finset.sum_equiv liso.toEquiv (fun y ↦ ?_) (fun y _ ↦ (htphi y).symm)
    simp only [SimpleGraph.mem_neighborFinset, RelIso.coe_fn_toEquiv, liso.map_rel_iff]
  have hzpad : ∀ x : (⊤ : SimpleGraph U).edgeSet,
      zeroPadLineColor G' (ginNodeLayer G'.lineGraph ε₁ mlp₁ (tPhiVec G' C' m η)) (lisoTop x) =
        zeroPadLineColor G (ginNodeLayer G.lineGraph ε₁ mlp₁ (tPhiVec G C m η)) x := by
    intro x
    by_cases hx : x ∈ Set.range (completeLineEmbedding G)
    · obtain ⟨y, rfl⟩ := hx
      have htop_eq : lisoTop (completeLineEmbedding G y) = completeLineEmbedding G' (liso y) := by
        rcases y with ⟨y, hy⟩
        induction y using Sym2.inductionOn with
        | _ u₁ u₂ => apply Subtype.ext; rfl
      rw [htop_eq, zeroPadLineColor_completeLineEmbedding, zeroPadLineColor_completeLineEmbedding,
        hgin1 y]
    · have hx' : lisoTop x ∉ Set.range (completeLineEmbedding G') := by
        intro hmem; rw [mem_range_completeLineEmbedding_iff] at hmem
        apply hx; rw [mem_range_completeLineEmbedding_iff]
        rcases x with ⟨x, hx_top⟩
        induction x using Sym2.inductionOn with
        | _ u₁ u₂ =>
          have h' : G'.Adj (iso u₁) (iso u₂) := G'.mem_edgeSet.mp hmem
          exact G.mem_edgeSet.mpr (iso.map_rel_iff.mp h')
      rw [zeroPadLineColor_of_not_mem_range G' _ hx', zeroPadLineColor_of_not_mem_range G _ hx]
  let x₀ : (⊤ : SimpleGraph U).edgeSet := ⟨s(a, b), (SimpleGraph.top_adj a b).mpr hab⟩
  have hx₀ : lisoTop x₀ =
      ⟨s(iso a, iso b), (SimpleGraph.top_adj (iso a) (iso b)).mpr (iso.injective.ne hab)⟩ :=
    Subtype.ext rfl
  rw [← hx₀, lgvrEdgeFiltration_apply, lgvrEdgeFiltration_apply, ginNodeLayer_apply,
    ginNodeLayer_apply, hzpad x₀]
  congr 2
  refine Finset.sum_equiv lisoTop.toEquiv (fun y ↦ ?_) (fun y _ ↦ (hzpad y).symm)
  simp only [SimpleGraph.mem_neighborFinset, RelIso.coe_fn_toEquiv, lisoTop.map_rel_iff]; rfl

/-- Canonical equivalence between edges of the complete graph on `U` and on `ULift.{v} U`. -/
def uliftTopEdgeEquiv.{u, v} (U : Type u) :
    (⊤ : SimpleGraph U).edgeSet ≃ (⊤ : SimpleGraph (ULift.{v} U)).edgeSet where
  toFun e := ⟨e.1.map ULift.up, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : x ≠ y := (SimpleGraph.top_adj x y).mp ((⊤ : SimpleGraph U).mem_edgeSet.mp he)
      exact (⊤ : SimpleGraph (ULift.{v} U)).mem_edgeSet.mpr
        ((SimpleGraph.top_adj _ _).mpr fun h ↦ hxy (congrArg ULift.down h))⟩
  invFun e' := ⟨e'.1.map ULift.down, by
    rcases e' with ⟨e', he'⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hxy : x ≠ y :=
        (SimpleGraph.top_adj x y).mp ((⊤ : SimpleGraph (ULift.{v} U)).mem_edgeSet.mp he')
      exact (⊤ : SimpleGraph U).mem_edgeSet.mpr
        ((SimpleGraph.top_adj _ _).mpr fun h ↦ hxy (ULift.ext h))⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e' := Subtype.ext (by simp [Sym2.map_map])

@[simp]
lemma coe_uliftTopEdgeEquiv.{u, v} {U : Type u} (e : (⊤ : SimpleGraph U).edgeSet) :
    (uliftTopEdgeEquiv.{u, v} U e).1 = e.1.map ULift.up := by
  rfl

/-- `ULift` invariance of `lgvrEdgeFiltration`: lifting `G : SimpleGraph U` to
`SimpleGraph.comap ULift.down G` on `ULift.{v} U` and `C` to `C ∘ ULift.down` preserves the
1-layer line-graph GIN edge filtration on every edge of the complete graph. -/
theorem lgvrEdgeFiltration_ulift.{u, v} {U : Type u} {N d₁ : ℕ}
    [Fintype U] [DecidableEq U]
    [Fintype (ULift.{v} U)] [DecidableEq (ULift.{v} U)]
    (G : SimpleGraph U) [DecidableRel G.Adj]
    [DecidableRel (SimpleGraph.comap ULift.down.{v} G).Adj]
    (C : U → Fin N → ℝ)
    (m : (Fin N → ℝ) → (Fin N → ℝ)) (η : ℝ)
    (ε₁ : ℝ) (mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ))
    (ε₂ : ℝ) (mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ))
    (e : (⊤ : SimpleGraph U).edgeSet) :
    lgvrEdgeFiltration (SimpleGraph.comap ULift.down.{v} G) (C ∘ ULift.down.{v})
      m η ε₁ mlp₁ ε₂ mlp₂ (uliftTopEdgeEquiv.{u, v} U e) =
    lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ e := by
  let iso : G ≃g SimpleGraph.comap ULift.down.{v} G :=
    { toEquiv := Equiv.ulift.symm, map_rel_iff' := by intro x y; rfl }
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : a ≠ b := (SimpleGraph.top_adj a b).mp ((⊤ : SimpleGraph U).mem_edgeSet.mp he)
    exact (lgvrEdgeFiltration_congr_equiv G (SimpleGraph.comap ULift.down.{v} G) iso
      C (C ∘ ULift.down.{v}) (fun _ ↦ by rfl) m η ε₁ mlp₁ ε₂ mlp₂ a b hab).symm

private lemma algo1_params_transfer_single.{u, v} {N d₁ : ℕ}
    {χ : Set (Fin N → ℝ)} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : (Fin N → ℝ) → (Fin N → ℝ)} {η ε₁ : ℝ}
    {mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ)}
    {ε₂ : ℝ} {mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ)}
    {ef : Sym2 χ → ℝ}
    (hef_bounds : ∀ p, 0 < ef p ∧ ef p < δ)
    (hspec : ∀ {U : Type (max u v)} [Fintype U] [DecidableEq U]
      (G : SimpleGraph U) [DecidableRel G.Adj]
      (C : U → (Fin N → ℝ)) (hC : ∀ u, C u ∈ χ),
      let c_tilde := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
      (∀ e : G.edgeSet,
        c_tilde (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e) ∧
        c_tilde (completeLineEmbedding G e) ∈ Set.Ioo 0 δ) ∧
      (∀ e : (⊤ : SimpleGraph U).edgeSet,
        e ∉ Set.range (completeLineEmbedding G) → c_tilde e = 1) ∧
      lgvrLoss G c_tilde ≤ δ ^ 2)
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : V → (Fin N → ℝ)) (hC : ∀ u, C u ∈ χ) :
    let cG := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
    (∀ e : G.edgeSet, cG (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e)) ∧
    (∀ e : G.edgeSet,
      0 < cG (completeLineEmbedding G e) ∧ cG (completeLineEmbedding G e) ≤ 1 / 2) ∧
    (∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e) ∧
    lgvrLoss G cG ≤ δ ^ 2 := by
  classical
  dsimp only
  let G' : SimpleGraph (ULift.{v} V) := SimpleGraph.comap ULift.down G
  let C' : ULift.{v} V → (Fin N → ℝ) := C ∘ ULift.down
  have hC' : ∀ u, C' u ∈ χ := fun u ↦ hC u.down
  have hspecG := hspec G' C' hC'
  have hact_eq : ∀ e : G.edgeSet,
      lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding G e) =
        ef (coloredEdgeSub G C hC e) := by
    intro e
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u₁ u₂ =>
      have hadj : G.Adj u₁ u₂ := G.mem_edgeSet.mp he
      let e' : G'.edgeSet := ⟨s(ULift.up u₁, ULift.up u₂), hadj⟩
      have htop_eq : uliftTopEdgeEquiv.{u, v} V (completeLineEmbedding G ⟨s(u₁, u₂), he⟩) =
          completeLineEmbedding G' e' :=
        Subtype.ext (by rw [coe_uliftTopEdgeEquiv, coe_completeLineEmbedding,
          coe_completeLineEmbedding]; rfl)
      rw [← lgvrEdgeFiltration_ulift.{u, v} G C m η ε₁ mlp₁ ε₂ mlp₂
        (completeLineEmbedding G ⟨s(u₁, u₂), he⟩), htop_eq, (hspecG.1 e').1]
      rfl
  have hvirt_eq : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) →
        lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂ e = 1 := by
    intro e he
    let e' := uliftTopEdgeEquiv.{u, v} V e
    have he' : e' ∉ Set.range (completeLineEmbedding G') := by
      intro hmem
      rw [mem_range_completeLineEmbedding_iff] at hmem
      apply he
      rw [mem_range_completeLineEmbedding_iff]
      rcases e with ⟨e, he_top⟩
      induction e using Sym2.inductionOn with
      | _ u₁ u₂ => exact hmem
    rw [← lgvrEdgeFiltration_ulift.{u, v} G C m η ε₁ mlp₁ ε₂ mlp₂ e, hspecG.2.1 e' he']
  refine ⟨hact_eq, fun e ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rw [hact_eq e]
    exact ⟨(hef_bounds _).1, (hef_bounds _).2.le.trans hδ.2.le⟩
  · rw [hvirt_eq e he]
    norm_num
  · refine lgvrLoss_le_of_bounds G _ (fun e he ↦ ?_) (fun e he ↦ ?_)
    · obtain ⟨e₀, rfl⟩ := he
      rw [hact_eq e₀, abs_of_pos (hef_bounds _).1]
      exact (hef_bounds _).2.le
    · rw [hvirt_eq e he, sub_self, abs_zero]
      exact hδ.1.le

/-- Universe-polymorphic evaluation properties of the 1-layer line-graph GIN parameters produced
by `exists_algo1_params_countable`: transfers exact actual-edge values, `(0, 1 / 2]` bounds,
virtual-edge bounds above `1 / 2`, the `lgvrLoss` bound `≤ δ ^ 2`, and cross-universe actual-edge
injectivity to arbitrary vertex types `V : Type u` and `W : Type v`. -/
lemma algo1_params_transfer.{u, v} {N d₁ : ℕ}
    {χ : Set (Fin N → ℝ)} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {m : (Fin N → ℝ) → (Fin N → ℝ)} {η ε₁ : ℝ}
    {mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ)}
    {ε₂ : ℝ} {mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ)}
    {ef : Sym2 χ → ℝ}
    (hef_inj : Function.Injective ef)
    (hef_bounds : ∀ p, 0 < ef p ∧ ef p < δ)
    (hspec : ∀ {U : Type (max u v)} [Fintype U] [DecidableEq U]
      (G : SimpleGraph U) [DecidableRel G.Adj]
      (C : U → (Fin N → ℝ)) (hC : ∀ u, C u ∈ χ),
      let c_tilde := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
      (∀ e : G.edgeSet,
        c_tilde (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e) ∧
        c_tilde (completeLineEmbedding G e) ∈ Set.Ioo 0 δ) ∧
      (∀ e : (⊤ : SimpleGraph U).edgeSet,
        e ∉ Set.range (completeLineEmbedding G) → c_tilde e = 1) ∧
      lgvrLoss G c_tilde ≤ δ ^ 2) :
    (∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (C : V → (Fin N → ℝ)) (hC : ∀ u, C u ∈ χ),
      let cG := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
      (∀ e : G.edgeSet, cG (completeLineEmbedding G e) = ef (coloredEdgeSub G C hC e)) ∧
      (∀ e : G.edgeSet,
        0 < cG (completeLineEmbedding G e) ∧ cG (completeLineEmbedding G e) ≤ 1 / 2) ∧
      (∀ e : (⊤ : SimpleGraph V).edgeSet,
        e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e) ∧
      lgvrLoss G cG ≤ δ ^ 2) ∧
    (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (CG : V → (Fin N → ℝ)) (CH : W → (Fin N → ℝ)),
      (∀ u, CG u ∈ χ) → (∀ w, CH w ∈ χ) →
      let cG := lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂
      let cH := lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂
      ∀ (e₁ : G.edgeSet) (e₂ : H.edgeSet),
        cG (completeLineEmbedding G e₁) = cH (completeLineEmbedding H e₂) →
        coloredEdge G CG e₁ = coloredEdge H CH e₂) := by
  refine ⟨fun {V} _ _ G _ C hC ↦ algo1_params_transfer_single.{u, v} hδ hef_bounds hspec G C hC,
    fun {V} {W} _ _ _ _ G _ H _ CG CH hCG hCH e₁ e₂ heq ↦ ?_⟩
  rw [(algo1_params_transfer_single.{u, v} hδ hef_bounds hspec G CG hCG).1 e₁,
    (algo1_params_transfer_single.{v, u} hδ hef_bounds hspec H CH hCH).1 e₂] at heq
  have hsub := hef_inj heq
  rw [← map_subtype_coloredEdgeSub G CG hCG e₁, ← map_subtype_coloredEdgeSub H CH hCH e₂, hsub]

private def mapOneWLColor {α β : Type*} (f : α → β) :
    (t : ℕ) → OneWLColorType α t → OneWLColorType β t
  | 0, x => f x
  | t + 1, p => (mapOneWLColor f t p.1, p.2.map (mapOneWLColor f t))

private lemma mapOneWLColor_oneWLColor {V α β : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : α → β) (x₀ : V → α) (t : ℕ) (v : V) :
    mapOneWLColor f t (oneWLColor G x₀ t v) = oneWLColor G (f ∘ x₀) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [oneWLColor_succ, mapOneWLColor, ih, Multiset.map_map, Function.comp_apply]
    rfl

private lemma mapOneWLHist_oneWLHist {V α β : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : α → β) (x₀ : V → α) (t : ℕ) :
    (oneWLHist G x₀ t).map (mapOneWLColor f t) = oneWLHist G (f ∘ x₀) t := by
  simp only [oneWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun v _ ↦ mapOneWLColor_oneWLColor G f x₀ t v

/-- **Countable-Universe 1-Layer Line-Graph GIN Realization of LGVR Expressivity**:
for any node-feature dimension `N ≥ 1` and countable feature universe `χ : Set (Fin N → ℝ)`:
1. there exist feature perturbation parameters `(m, η)` with `η > 0`, a 1-layer line-graph GIN
   `(ε₁, mlp₁)` on `L_G`, and a `[0, 1]`-valued 1-layer line-graph GIN `(ε₂, mlp₂)` on `L_{K_V}`
   such that for any finite graphs `G, H` with no isolated nodes and any node colorings `CG, CH`
   into `χ` satisfying the Degree Assumption, distinct node-color multisets yield distinct
   `lgvrDiagram`s under `lgvrEdgeFiltration`;
2. for any uniform initial feature `x₀ : Fin N → ℝ` and round `t : ℕ`, there exist a countable
   feature space `χ'`, an injective embedding `emb : OneWLColorType Unit t → Fin N → ℝ` into `χ'`,
   and 1-layer line-graph GIN parameters `(m, η, ε₁, mlp₁, ε₂, mlp₂)` with `η > 0` and
   `mlp₂` valued in `[0, 1]` such that:
   (a) any two finite graphs `G, H` distinguished by `t`-round `1-WL` have distinct `lgvrDiagram`s,
   and (b) `cycleSixGraph` (`C_6`) and `twoTrianglesGraph` (`K_3 ⊔ K_3`) are non-isomorphic and
   indistinguishable by `1-WL`, yet have distinct `lgvrDiagram`s. -/
theorem thm_main_countable.{u, v} {N : ℕ} (hN : 1 ≤ N)
    (χ : Set (Fin N → ℝ)) [Countable χ] :
    (∃ (m : (Fin N → ℝ) → (Fin N → ℝ)) (η ε₁ : ℝ)
      (mlp₁ : (Fin (2 * N) → ℝ) → (Fin 1 → ℝ))
      (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
        (∀ u : V, 0 < G.degree u) → (∀ w : W, 0 < H.degree w) →
        ∀ (CG : V → (Fin N → ℝ)) (CH : W → (Fin N → ℝ)),
        (∀ u, CG u ∈ χ) → (∀ w, CH w ∈ χ) →
        (∀ u w, CG u = CH w → G.degree u = H.degree w) →
        (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH →
        let cG := lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂
        let cH := lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂
        lgvrDiagram cG ≠ lgvrDiagram cH) ∧
    (∀ (x₀ : Fin N → ℝ) (t : ℕ),
      ∃ (χ' : Set (Fin N → ℝ)) (_ : Countable χ')
        (emb : OneWLColorType Unit t → (Fin N → ℝ))
        (m : (Fin N → ℝ) → (Fin N → ℝ)) (η ε₁ : ℝ)
        (mlp₁ : (Fin (2 * N) → ℝ) → (Fin 1 → ℝ))
        (ε₂ : ℝ) (mlp₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
        0 < η ∧ (∀ z, mlp₂ z 0 ∈ Set.Icc (0 : ℝ) 1) ∧
        Function.Injective emb ∧ (∀ c, emb c ∈ χ') ∧
        (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
          oneWLHist G (fun _ ↦ x₀) t ≠ oneWLHist H (fun _ ↦ x₀) t →
          let CG := fun u : V ↦ emb (oneWLColor G (fun _ ↦ ()) t u)
          let CH := fun w : W ↦ emb (oneWLColor H (fun _ ↦ ()) t w)
          let cG := lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂
          lgvrDiagram cG ≠ lgvrDiagram cH) ∧
        (¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
          oneWLHist cycleSixGraph (fun _ ↦ x₀) t = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) t ∧
          let CG := fun u : Fin 6 ↦ emb (oneWLColor cycleSixGraph (fun _ ↦ ()) t u)
          let CH := fun w : Fin 6 ↦ emb (oneWLColor twoTrianglesGraph (fun _ ↦ ()) t w)
          let cG := lgvrEdgeFiltration cycleSixGraph CG m η ε₁ mlp₁ ε₂ mlp₂
          let cH := lgvrEdgeFiltration twoTrianglesGraph CH m η ε₁ mlp₁ ε₂ mlp₂
          lgvrDiagram cG ≠ lgvrDiagram cH)) := by
  classical
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
  constructor
  · obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, hη_pos, hmlp₂_icc, hef_inj, hef_bounds, hspec⟩ :=
      exists_algo1_params_countable.{max u v} χ hδ
    have htrG := algo1_params_transfer.{u, v} hδ hef_inj hef_bounds hspec
    have htrH := algo1_params_transfer.{v, u} hδ hef_inj hef_bounds hspec
    refine ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, hη_pos, hmlp₂_icc,
      fun {V} {W} _ _ _ _ G _ H _ hG_no hH_no CG CH hCG hCH hdeg hne ↦ ?_⟩
    exact lem_core_from_lgvr G H hG_no hH_no CG CH hdeg hne _ _
      (htrG.1 G CG hCG).2.1 (htrG.1 G CG hCG).2.2.1
      (htrH.1 H CH hCH).2.1 (htrH.1 H CH hCH).2.2.1
      (htrG.2 G H CG CH hCG hCH)
  · intro x₀ t
    have hcnt : Countable (OneWLColorType Unit t) :=
      countable_oneWLColorType (inferInstance : Countable Unit) t
    obtain ⟨code, hcode⟩ := @exists_injective_nat (OneWLColorType Unit t) hcnt
    let j₀ : Fin N := ⟨0, hN⟩
    let emb : OneWLColorType Unit t → (Fin N → ℝ) := fun c i ↦ if i = j₀ then (code c : ℝ) else 0
    have hemb_inj : Function.Injective emb := fun c₁ c₂ h ↦ by
      have h0 := congrFun h j₀
      simp only [emb, ↓reduceIte, Nat.cast_inj] at h0
      exact hcode h0
    let χ' : Set (Fin N → ℝ) := Set.range emb
    have hχ'_cnt : Countable χ' := (Set.countable_range emb).to_subtype
    obtain ⟨m, η, ε₁, mlp₁, ε₂, mlp₂, ef, hη_pos, hmlp₂_icc, hef_inj, hef_bounds, hspec⟩ :=
      exists_algo1_params_countable.{max u v} χ' hδ
    have htrG := algo1_params_transfer.{u, v} hδ hef_inj hef_bounds hspec
    have htrH := algo1_params_transfer.{v, u} hδ hef_inj hef_bounds hspec
    have htr0 := algo1_params_transfer.{0, max u v} hδ hef_inj hef_bounds hspec
    refine ⟨χ', hχ'_cnt, emb, m, η, ε₁, mlp₁, ε₂, mlp₂, hη_pos, hmlp₂_icc, hemb_inj,
      fun c ↦ ⟨c, rfl⟩, ?_, ?_⟩
    · intro V W _ _ _ _ G _ H _ hwl_ne
      dsimp only
      let CG : V → Fin N → ℝ := fun u ↦ emb (oneWLColor G (fun _ ↦ ()) t u)
      let CH : W → Fin N → ℝ := fun w ↦ emb (oneWLColor H (fun _ ↦ ()) t w)
      have hCG : ∀ u, CG u ∈ χ' := fun u ↦ ⟨_, rfl⟩
      have hCH : ∀ w, CH w ∈ χ' := fun w ↦ ⟨_, rfl⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have hcard_ne : Fintype.card V ≠ Fintype.card W := by
          intro hcard
          apply hwl_ne
          have hG0 : oneWLHist G (fun _ ↦ x₀) 0 = Multiset.replicate (Fintype.card V) x₀ := by
            rw [oneWLHist_def]
            change Multiset.map (fun _ : V ↦ x₀) Finset.univ.val = _
            rw [Multiset.map_const', Finset.card_val, Finset.card_univ]
          have hH0 : oneWLHist H (fun _ ↦ x₀) 0 = Multiset.replicate (Fintype.card W) x₀ := by
            rw [oneWLHist_def]
            change Multiset.map (fun _ : W ↦ x₀) Finset.univ.val = _
            rw [Multiset.map_const', Finset.card_val, Finset.card_univ]
          rw [hG0, hH0, hcard]
        intro hlgvr
        have hc := congrArg (fun d ↦ d.1.card) hlgvr
        dsimp only [lgvrDiagram] at hc
        rw [card_lgvrPH_zero G _ (htrG.1 G CG hCG).2.1 (htrG.1 G CG hCG).2.2.1,
          card_lgvrPH_zero H _ (htrH.1 H CH hCH).2.1 (htrH.1 H CH hCH).2.2.1,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
        exact hcard_ne hc
      · have hdeg_GH : ∀ u w, CG u = CH w → G.degree u = H.degree w := fun u w h ↦
          oneWLColor_satisfiesDegreeAssumption G H (fun _ ↦ ()) (fun _ ↦ ()) ht u w (hemb_inj h)
        have hdeg_GG : ∀ u₁ u₂, CG u₁ = CG u₂ → G.degree u₁ = G.degree u₂ := fun u₁ u₂ h ↦
          oneWLColor_satisfiesDegreeAssumption G G (fun _ ↦ ()) (fun _ ↦ ()) ht u₁ u₂ (hemb_inj h)
        have hiso : ∃ c_iso : Fin N → ℝ,
            (∀ u : V, G.degree u = 0 ↔ CG u = c_iso) ∧
            (∀ w : W, H.degree w = 0 ↔ CH w = c_iso) :=
          ⟨emb (isolatedWLColor () t),
            fun u ↦ (degree_eq_zero_iff_oneWLColor_eq_isolated G () ht u).trans
              hemb_inj.eq_iff.symm,
            fun w ↦ (degree_eq_zero_iff_oneWLColor_eq_isolated H () ht w).trans
              hemb_inj.eq_iff.symm⟩
        have hdiff : (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH := by
          intro heq
          have hunit : oneWLHist G (fun _ ↦ ()) t = oneWLHist H (fun _ ↦ ()) t := by
            apply Multiset.map_injective hemb_inj
            simpa only [oneWLHist_def, Multiset.map_map, Function.comp_def, CG, CH] using heq
          apply hwl_ne
          have hGmap := mapOneWLHist_oneWLHist G (fun _ : Unit ↦ x₀) (fun _ ↦ ()) t
          have hHmap := mapOneWLHist_oneWLHist H (fun _ : Unit ↦ x₀) (fun _ ↦ ()) t
          change oneWLHist G ((fun _ : Unit ↦ x₀) ∘ fun _ ↦ ()) t =
            oneWLHist H ((fun _ : Unit ↦ x₀) ∘ fun _ ↦ ()) t
          rw [← hGmap, ← hHmap, hunit]
        exact wl_distinguishes_via_lgvr G H CG CH hdeg_GH hdeg_GG hiso hdiff _ _
          (htrG.1 G CG hCG).2.1 (htrG.1 G CG hCG).2.2.1
          (htrH.1 H CH hCH).2.1 (htrH.1 H CH hCH).2.2.1
          (htrG.2 G H CG CH hCG hCH)
    · let CG₆ : Fin 6 → Fin N → ℝ := fun u ↦ emb (oneWLColor cycleSixGraph (fun _ ↦ ()) t u)
      let CH₆ : Fin 6 → Fin N → ℝ := fun w ↦ emb (oneWLColor twoTrianglesGraph (fun _ ↦ ()) t w)
      have hCG₆ : ∀ u, CG₆ u ∈ χ' := fun u ↦ ⟨_, rfl⟩
      have hCH₆ : ∀ w, CH₆ w ∈ χ' := fun w ↦ ⟨_, rfl⟩
      exact strict_witness_via_lgvr x₀ t _ _
        (htr0.1 cycleSixGraph CG₆ hCG₆).2.1 (htr0.1 cycleSixGraph CG₆ hCG₆).2.2.1
        (htr0.1 twoTrianglesGraph CH₆ hCH₆).2.1 (htr0.1 twoTrianglesGraph CH₆ hCH₆).2.2.1

/-- Set of `t`-round `1-WL` colors over `Unit` with neighbor-multiset cardinalities bounded by `B`
at every refinement round. -/
def boundedOneWLSet (B : ℕ) : (t : ℕ) → Set (OneWLColorType Unit t)
  | 0 => Set.univ
  | t + 1 =>
    {p | p.1 ∈ boundedOneWLSet B t ∧ p.2.card ≤ B ∧ ∀ c ∈ p.2, c ∈ boundedOneWLSet B t}

lemma boundedOneWLSet_finite (B : ℕ) : ∀ t : ℕ, (boundedOneWLSet B t).Finite
  | 0 => by
    change (Set.univ : Set Unit).Finite
    exact Set.finite_univ
  | t + 1 => by
    have hS : (boundedOneWLSet B t).Finite := boundedOneWLSet_finite B t
    let _ : Finite (boundedOneWLSet B t) := hS.to_subtype
    let toMultiset : (Σ k : Fin (B + 1), Fin k.1 → boundedOneWLSet B t) →
        Multiset (OneWLColorType Unit t) :=
      fun ⟨k, f⟩ ↦ (Finset.univ : Finset (Fin k.1)).val.map (fun i ↦ (f i).1)
    have hM_fin : {M : Multiset (OneWLColorType Unit t) |
        M.card ≤ B ∧ ∀ c ∈ M, c ∈ boundedOneWLSet B t}.Finite := by
      refine (Set.finite_range toMultiset).subset ?_
      rintro M ⟨hcard, hmem⟩
      induction M using Quotient.inductionOn with
      | _ l =>
        have hlen : l.length ≤ B := hcard
        let k : Fin (B + 1) := ⟨l.length, Nat.lt_succ_of_le hlen⟩
        let f : Fin k.1 → boundedOneWLSet B t := fun i ↦
          ⟨l.get i, hmem (l.get i) (List.get_mem l i)⟩
        refine ⟨⟨k, f⟩, ?_⟩
        change ((Finset.univ : Finset (Fin l.length)).val.map (fun i ↦ l.get i)) =
          (l : Multiset (OneWLColorType Unit t))
        rw [Fin.univ_val_map, List.ofFn_get]
    exact (hS.prod hM_fin).subset fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩

lemma oneWLColor_mem_boundedOneWLSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : ℕ} (hcard : Fintype.card V ≤ B) :
    ∀ (t : ℕ) (v : V), oneWLColor G (fun _ ↦ ()) t v ∈ boundedOneWLSet B t
  | 0, _ => Set.mem_univ _
  | t + 1, v => by
    refine ⟨oneWLColor_mem_boundedOneWLSet G hcard t v, ?_, ?_⟩
    · simp only [oneWLColor_succ, Multiset.card_map, Finset.card_val]
      exact (Finset.card_le_univ _).trans hcard
    · intro c hc
      rw [oneWLColor_succ, Multiset.mem_map] at hc
      obtain ⟨w, _, rfl⟩ := hc
      exact oneWLColor_mem_boundedOneWLSet G hcard t w

private lemma sigmoid_bounds_transfer.{u, w} {N d₁ : ℕ} {χ : Set (Fin N → ℝ)} {B : ℕ}
    {m : (Fin N → ℝ) → (Fin N → ℝ)} {η ε₁ : ℝ} {mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ)}
    {ε₂ : ℝ} {mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ)}
    (hbounds : ∀ {U : Type (max u w)} [Fintype U] [DecidableEq U]
      (G : SimpleGraph U) [DecidableRel G.Adj] (C : U → Fin N → ℝ),
      Fintype.card U ≤ B → (∀ u, C u ∈ χ) →
      let c_tilde := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
      (∀ e : G.edgeSet, 0 < c_tilde (completeLineEmbedding G e) ∧
        c_tilde (completeLineEmbedding G e) < 1 / 2) ∧
      (∀ e : (⊤ : SimpleGraph U).edgeSet,
        e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < c_tilde e ∧ c_tilde e < 1))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : V → Fin N → ℝ) (hV : Fintype.card V ≤ B) (hC : ∀ v, C v ∈ χ) :
    let cG := lgvrEdgeFiltration G C m η ε₁ mlp₁ ε₂ mlp₂
    (∀ e : G.edgeSet, 0 < cG (completeLineEmbedding G e) ∧
      cG (completeLineEmbedding G e) ≤ 1 / 2) ∧
    (∀ e : (⊤ : SimpleGraph V).edgeSet,
      e ∉ Set.range (completeLineEmbedding G) → 1 / 2 < cG e) := by
  classical
  dsimp only
  let eV : V ≃ ULift.{w} V := Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{w} V) := SimpleGraph.comap eV.symm G
  let iso : G ≃g G' := { toEquiv := eV, map_rel_iff' := by intro x y; simp [G'] }
  have hG'_card : Fintype.card (ULift.{w} V) ≤ B := by rwa [Fintype.card_ulift]
  have hb := hbounds G' (C ∘ eV.symm) hG'_card (fun u ↦ hC (eV.symm u))
  have hC' : ∀ u : V, (C ∘ eV.symm) (iso u) = C u := fun u ↦ by simp [iso]
  refine ⟨fun e ↦ ?_, fun e hnot ↦ ?_⟩
  · rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u₁ u₂ =>
      have hadj : G.Adj u₁ u₂ := G.mem_edgeSet.mp he
      have heq := lgvrEdgeFiltration_congr_equiv G G' iso C (C ∘ eV.symm) hC'
        m η ε₁ mlp₁ ε₂ mlp₂ u₁ u₂ hadj.ne
      let e' : G'.edgeSet := ⟨s(iso u₁, iso u₂), iso.map_rel_iff.mpr hadj⟩
      have h' := hb.1 e'
      have hsub : completeLineEmbedding G ⟨s(u₁, u₂), he⟩ =
          ⟨s(u₁, u₂), (SimpleGraph.top_adj u₁ u₂).mpr hadj.ne⟩ := Subtype.ext rfl
      have hsub' : completeLineEmbedding G' e' =
          ⟨s(iso u₁, iso u₂), (SimpleGraph.top_adj (iso u₁) (iso u₂)).mpr
            (iso.injective.ne hadj.ne)⟩ := Subtype.ext rfl
      rw [hsub, heq, ← hsub']
      exact ⟨h'.1, h'.2.le⟩
  · rcases e with ⟨e, he_top⟩
    induction e using Sym2.inductionOn with
    | _ u₁ u₂ =>
      have hne' : u₁ ≠ u₂ :=
        (SimpleGraph.top_adj u₁ u₂).mp ((⊤ : SimpleGraph V).mem_edgeSet.mp he_top)
      have heq := lgvrEdgeFiltration_congr_equiv G G' iso C (C ∘ eV.symm) hC'
        m η ε₁ mlp₁ ε₂ mlp₂ u₁ u₂ hne'
      let e' : (⊤ : SimpleGraph (ULift.{w} V)).edgeSet :=
        ⟨s(iso u₁, iso u₂), (SimpleGraph.top_adj _ _).mpr (iso.injective.ne hne')⟩
      have hnot' : e' ∉ Set.range (completeLineEmbedding G') := by
        intro hmem; rw [mem_range_completeLineEmbedding_iff] at hmem
        have hadj' : G'.Adj (iso u₁) (iso u₂) := G'.mem_edgeSet.mp hmem
        exact hnot ((mem_range_completeLineEmbedding_iff G _).mpr
          (G.mem_edgeSet.mpr (iso.map_rel_iff.mp hadj')))
      rw [heq]; exact (hb.2 e' hnot').1

private lemma sigmoid_inj_transfer.{u, v} {N d₁ : ℕ} {χ : Set (Fin N → ℝ)} {B : ℕ}
    {m : (Fin N → ℝ) → (Fin N → ℝ)} {η ε₁ : ℝ} {mlp₁ : (Fin (2 * N) → ℝ) → (Fin d₁ → ℝ)}
    {ε₂ : ℝ} {mlp₂ : (Fin d₁ → ℝ) → (Fin 1 → ℝ)}
    (hinj : ∀ {U₁ : Type (max u v)} [Fintype U₁] [DecidableEq U₁]
      (G₁ : SimpleGraph U₁) [DecidableRel G₁.Adj] (C₁ : U₁ → Fin N → ℝ)
      {U₂ : Type (max u v)} [Fintype U₂] [DecidableEq U₂]
      (G₂ : SimpleGraph U₂) [DecidableRel G₂.Adj] (C₂ : U₂ → Fin N → ℝ),
      Fintype.card U₁ ≤ B → Fintype.card U₂ ≤ B → (∀ u, C₁ u ∈ χ) → (∀ w, C₂ w ∈ χ) →
      ∀ (e₁ : G₁.edgeSet) (e₂ : G₂.edgeSet),
        lgvrEdgeFiltration G₁ C₁ m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding G₁ e₁) =
        lgvrEdgeFiltration G₂ C₂ m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding G₂ e₂) →
        coloredEdge G₁ C₁ e₁ = coloredEdge G₂ C₂ e₂)
    {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (CG : V → Fin N → ℝ) (CH : W → Fin N → ℝ)
    (hV : Fintype.card V ≤ B) (hW : Fintype.card W ≤ B)
    (hCG : ∀ u, CG u ∈ χ) (hCH : ∀ w, CH w ∈ χ)
    (e₁ : G.edgeSet) (e₂ : H.edgeSet)
    (heq : lgvrEdgeFiltration G CG m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding G e₁) =
      lgvrEdgeFiltration H CH m η ε₁ mlp₁ ε₂ mlp₂ (completeLineEmbedding H e₂)) :
    coloredEdge G CG e₁ = coloredEdge H CH e₂ := by
  classical
  let eV : V ≃ ULift.{v} V := Equiv.ulift.symm
  let eW : W ≃ ULift.{u} W := Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{v} V) := SimpleGraph.comap eV.symm G
  let H' : SimpleGraph (ULift.{u} W) := SimpleGraph.comap eW.symm H
  let isoG : G ≃g G' := { toEquiv := eV, map_rel_iff' := by intro x y; simp [G'] }
  let isoH : H ≃g H' := { toEquiv := eW, map_rel_iff' := by intro x y; simp [H'] }
  have hG'_card : Fintype.card (ULift.{v} V) ≤ B := by rwa [Fintype.card_ulift]
  have hH'_card : Fintype.card (ULift.{u} W) ≤ B := by rwa [Fintype.card_ulift]
  have hCG' : ∀ u : V, (CG ∘ eV.symm) (isoG u) = CG u := fun u ↦ by simp [isoG]
  have hCH' : ∀ w : W, (CH ∘ eW.symm) (isoH w) = CH w := fun w ↦ by simp [isoH]
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.inductionOn with
  | _ u₁ u₂ =>
    induction e₂ using Sym2.inductionOn with
    | _ w₁ w₂ =>
      have h1 : G.Adj u₁ u₂ := G.mem_edgeSet.mp he₁
      have h2 : H.Adj w₁ w₂ := H.mem_edgeSet.mp he₂
      let e₁' : G'.edgeSet := ⟨s(isoG u₁, isoG u₂), isoG.map_rel_iff.mpr h1⟩
      let e₂' : H'.edgeSet := ⟨s(isoH w₁, isoH w₂), isoH.map_rel_iff.mpr h2⟩
      have hl1 := lgvrEdgeFiltration_congr_equiv G G' isoG CG (CG ∘ eV.symm) hCG'
        m η ε₁ mlp₁ ε₂ mlp₂ u₁ u₂ h1.ne
      have hl2 := lgvrEdgeFiltration_congr_equiv H H' isoH CH (CH ∘ eW.symm) hCH'
        m η ε₁ mlp₁ ε₂ mlp₂ w₁ w₂ h2.ne
      have hsub1 : completeLineEmbedding G ⟨s(u₁, u₂), he₁⟩ =
          ⟨s(u₁, u₂), (SimpleGraph.top_adj u₁ u₂).mpr h1.ne⟩ := Subtype.ext rfl
      have hsub2 : completeLineEmbedding H ⟨s(w₁, w₂), he₂⟩ =
          ⟨s(w₁, w₂), (SimpleGraph.top_adj w₁ w₂).mpr h2.ne⟩ := Subtype.ext rfl
      have hsub1' : completeLineEmbedding G' e₁' =
          ⟨s(isoG u₁, isoG u₂), (SimpleGraph.top_adj (isoG u₁) (isoG u₂)).mpr
            (isoG.injective.ne h1.ne)⟩ := Subtype.ext rfl
      have hsub2' : completeLineEmbedding H' e₂' =
          ⟨s(isoH w₁, isoH w₂), (SimpleGraph.top_adj (isoH w₁) (isoH w₂)).mpr
            (isoH.injective.ne h2.ne)⟩ := Subtype.ext rfl
      rw [hsub1, hl1, ← hsub1', hsub2, hl2, ← hsub2'] at heq
      have hce := hinj G' (CG ∘ eV.symm) H' (CH ∘ eW.symm) hG'_card hH'_card
        (fun u ↦ hCG (eV.symm u)) (fun w ↦ hCH (eW.symm w)) e₁' e₂' heq
      change s(CG u₁, CG u₂) = s(CH w₁, CH w₂)
      change s((CG ∘ eV.symm) (isoG u₁), (CG ∘ eV.symm) (isoG u₂)) =
        s((CH ∘ eW.symm) (isoH w₁), (CH ∘ eW.symm) (isoH w₂)) at hce
      rwa [hCG', hCG', hCH', hCH'] at hce

/-- **Bounded-Size Genuine `Real.sigmoid` `ANN` + 1-Layer GIN Realization of LGVR Expressivity**:
for any feature dimension `N ≥ 1`, finite feature set `χ : Set (Fin N → ℝ)`, and vertex-size
bound `B : ℕ`:
1. there exist genuine `Real.sigmoid`-activated `NeuralNetwork.ANN` networks `(Φ_m, Φ₁, Φ₂)`
   (with single-hidden-layer GIN MLPs `Φ₁`, `Φ₂` of depth `2`) and scalars `η > 0, ε₁, ε₂` such
   that on all graphs `G, H` of order `≤ B` with no isolated nodes and vertex colorings in `χ`
   satisfying the Degree Assumption, distinct node-color multisets yield distinct `lgvrDiagram`s;
2. for any uniform initial feature `x₀ : Fin N → ℝ`, round `t ≥ 1`, and `B ≥ 6`, there exist a
   finite feature set `χ'`, an embedding `emb : OneWLColorType Unit t → Fin N → ℝ` injective on
   `boundedOneWLSet B t`, and genuine `Real.sigmoid`-activated `NeuralNetwork.ANN` networks
   `(Φ_m, Φ₁, Φ₂)` + 1-layer GINs such that (a) every pair `(G, H)` of order `≤ B` (including
   graphs with isolated nodes) distinguished by `t`-round `1-WL` has distinct `lgvrDiagram`s, and
   (b) `cycleSixGraph` (`C_6`) and `twoTrianglesGraph` (`K_3 ⊔ K_3`) are non-isomorphic and
   indistinguishable by `1-WL`, yet have distinct `lgvrDiagram`s. -/
theorem thm_main_sigmoid_ann.{u, v} {N : ℕ} (hN : 1 ≤ N)
    (χ : Set (Fin N → ℝ)) (hχ : χ.Finite) (B : ℕ) :
    (∃ (d₁ : ℕ) (η ε₁ ε₂ : ℝ) (Φ_m Φ₁ Φ₂ : NeuralNetwork.ANN)
      (hm_in : Φ_m.inDim = N) (hm_out : Φ_m.outDim = N)
      (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = d₁)
      (h₂_in : Φ₂.inDim = d₁) (h₂_out : Φ₂.outDim = 1),
      0 < η ∧ Φ₁.length = 2 ∧ Φ₂.length = 2 ∧
      ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card V ≤ B → Fintype.card W ≤ B →
        (∀ u : V, 0 < G.degree u) → (∀ w : W, 0 < H.degree w) →
        ∀ (CG : V → (Fin N → ℝ)) (CH : W → (Fin N → ℝ)),
        (∀ u, CG u ∈ χ) → (∀ w, CH w ∈ χ) →
        (∀ u w, CG u = CH w → G.degree u = H.degree w) →
        (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH →
        let cG := lgvrEdgeFiltration G CG
          (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
          ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
          ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
        let cH := lgvrEdgeFiltration H CH
          (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
          ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
          ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
        lgvrDiagram cG ≠ lgvrDiagram cH) ∧
    (6 ≤ B → ∀ (x₀ : Fin N → ℝ) (t : ℕ), 1 ≤ t →
      ∃ (χ' : Set (Fin N → ℝ)) (_ : χ'.Finite)
        (emb : OneWLColorType Unit t → (Fin N → ℝ))
        (d₁ : ℕ) (η ε₁ ε₂ : ℝ) (Φ_m Φ₁ Φ₂ : NeuralNetwork.ANN)
        (hm_in : Φ_m.inDim = N) (hm_out : Φ_m.outDim = N)
        (h₁_in : Φ₁.inDim = 2 * N) (h₁_out : Φ₁.outDim = d₁)
        (h₂_in : Φ₂.inDim = d₁) (h₂_out : Φ₂.outDim = 1),
        0 < η ∧ Φ₁.length = 2 ∧ Φ₂.length = 2 ∧
        Set.InjOn emb (boundedOneWLSet B t) ∧
        (∀ c ∈ boundedOneWLSet B t, emb c ∈ χ') ∧
        (∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card V ≤ B → Fintype.card W ≤ B →
          oneWLHist G (fun _ ↦ x₀) t ≠ oneWLHist H (fun _ ↦ x₀) t →
          let CG := fun u : V ↦ emb (oneWLColor G (fun _ ↦ ()) t u)
          let CH := fun w : W ↦ emb (oneWLColor H (fun _ ↦ ()) t w)
          let cG := lgvrEdgeFiltration G CG
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
          let cH := lgvrEdgeFiltration H CH
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
          lgvrDiagram cG ≠ lgvrDiagram cH) ∧
        (¬ Nonempty (cycleSixGraph ≃g twoTrianglesGraph) ∧
          oneWLHist cycleSixGraph (fun _ ↦ x₀) t = oneWLHist twoTrianglesGraph (fun _ ↦ x₀) t ∧
          let CG := fun u : Fin 6 ↦ emb (oneWLColor cycleSixGraph (fun _ ↦ ()) t u)
          let CH := fun w : Fin 6 ↦ emb (oneWLColor twoTrianglesGraph (fun _ ↦ ()) t w)
          let cG := lgvrEdgeFiltration cycleSixGraph CG
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
          let cH := lgvrEdgeFiltration twoTrianglesGraph CH
            (Φ_m.realizeAt Real.sigmoid hm_in hm_out) η
            ε₁ (Φ₁.realizeAt Real.sigmoid h₁_in h₁_out)
            ε₂ (Φ₂.realizeAt Real.sigmoid h₂_in h₂_out)
          lgvrDiagram cG ≠ lgvrDiagram cH)) := by
  classical
  constructor
  · obtain ⟨d₁, η, ε₁, ε₂, Φ_m, Φ₁, Φ₂, hm_in, hm_out, h₁_in, h₁_out, h₂_in, h₂_out,
        hη_pos, h₁_len, h₂_len, hbounds, hinj⟩ :=
      exists_algo1_sigmoid_ann_finite.{max u v, max u v} χ hχ B
    refine ⟨d₁, η, ε₁, ε₂, Φ_m, Φ₁, Φ₂, hm_in, hm_out, h₁_in, h₁_out, h₂_in, h₂_out,
      hη_pos, h₁_len, h₂_len, fun {V} {W} _ _ _ _ G _ H _ hV hW hG_no hH_no CG CH
        hCG hCH hdeg hne ↦ ?_⟩
    have hbG := sigmoid_bounds_transfer.{u, v} hbounds G CG hV hCG
    have hbH := sigmoid_bounds_transfer.{v, u} hbounds H CH hW hCH
    exact lem_core_from_lgvr G H hG_no hH_no CG CH hdeg hne _ _ hbG.1 hbG.2 hbH.1 hbH.2
      (sigmoid_inj_transfer.{u, v} hinj G H CG CH hV hW hCG hCH)
  · intro hB6 x₀ t ht
    have hS_fin : (boundedOneWLSet B t).Finite := boundedOneWLSet_finite B t
    have hS_cnt : Countable (OneWLColorType Unit t) :=
      countable_oneWLColorType (inferInstance : Countable Unit) t
    obtain ⟨code, hcode⟩ := @exists_injective_nat (OneWLColorType Unit t) hS_cnt
    let j₀ : Fin N := ⟨0, hN⟩
    let emb : OneWLColorType Unit t → (Fin N → ℝ) := fun c i ↦ if i = j₀ then (code c : ℝ) else 0
    have hemb_inj : Function.Injective emb := fun c₁ c₂ h ↦ by
      have h0 := congrFun h j₀
      simp only [emb, ↓reduceIte, Nat.cast_inj] at h0
      exact hcode h0
    let χ' : Set (Fin N → ℝ) := emb '' boundedOneWLSet B t
    have hχ'_fin : χ'.Finite := hS_fin.image emb
    obtain ⟨d₁, η, ε₁, ε₂, Φ_m, Φ₁, Φ₂, hm_in, hm_out, h₁_in, h₁_out, h₂_in, h₂_out,
        hη_pos, h₁_len, h₂_len, hbounds, hinj⟩ :=
      exists_algo1_sigmoid_ann_finite.{max u v, max u v} χ' hχ'_fin B
    refine ⟨χ', hχ'_fin, emb, d₁, η, ε₁, ε₂, Φ_m, Φ₁, Φ₂, hm_in, hm_out, h₁_in, h₁_out,
      h₂_in, h₂_out, hη_pos, h₁_len, h₂_len, hemb_inj.injOn,
      fun c hc ↦ ⟨c, hc, rfl⟩, ?_, ?_⟩
    · intro V W _ _ _ _ G _ H _ hV hW hwl_ne
      let CG : V → Fin N → ℝ := fun u ↦ emb (oneWLColor G (fun _ ↦ ()) t u)
      let CH : W → Fin N → ℝ := fun w ↦ emb (oneWLColor H (fun _ ↦ ()) t w)
      have hCG : ∀ u, CG u ∈ χ' := fun u ↦ ⟨_, oneWLColor_mem_boundedOneWLSet G hV t u, rfl⟩
      have hCH : ∀ w, CH w ∈ χ' := fun w ↦ ⟨_, oneWLColor_mem_boundedOneWLSet H hW t w, rfl⟩
      have hdeg_GH : ∀ u w, CG u = CH w → G.degree u = H.degree w := fun u w h ↦
        oneWLColor_satisfiesDegreeAssumption G H (fun _ ↦ ()) (fun _ ↦ ()) ht u w (hemb_inj h)
      have hdeg_GG : ∀ u₁ u₂, CG u₁ = CG u₂ → G.degree u₁ = G.degree u₂ := fun u₁ u₂ h ↦
        oneWLColor_satisfiesDegreeAssumption G G (fun _ ↦ ()) (fun _ ↦ ()) ht u₁ u₂ (hemb_inj h)
      have hiso : ∃ c_iso : Fin N → ℝ,
          (∀ u : V, G.degree u = 0 ↔ CG u = c_iso) ∧
          (∀ w : W, H.degree w = 0 ↔ CH w = c_iso) :=
        ⟨emb (isolatedWLColor () t),
          fun u ↦ (degree_eq_zero_iff_oneWLColor_eq_isolated G () ht u).trans hemb_inj.eq_iff.symm,
          fun w ↦ (degree_eq_zero_iff_oneWLColor_eq_isolated H () ht w).trans hemb_inj.eq_iff.symm⟩
      have hdiff : (Finset.univ : Finset V).val.map CG ≠ (Finset.univ : Finset W).val.map CH := by
        intro heq
        have hunit : oneWLHist G (fun _ ↦ ()) t = oneWLHist H (fun _ ↦ ()) t := by
          apply Multiset.map_injective hemb_inj
          simpa only [oneWLHist_def, Multiset.map_map, Function.comp_def, CG, CH] using heq
        apply hwl_ne
        have hGmap := mapOneWLHist_oneWLHist G (fun _ : Unit ↦ x₀) (fun _ ↦ ()) t
        have hHmap := mapOneWLHist_oneWLHist H (fun _ : Unit ↦ x₀) (fun _ ↦ ()) t
        change oneWLHist G ((fun _ : Unit ↦ x₀) ∘ fun _ ↦ ()) t =
          oneWLHist H ((fun _ : Unit ↦ x₀) ∘ fun _ ↦ ()) t
        rw [← hGmap, ← hHmap, hunit]
      have hbG := sigmoid_bounds_transfer.{u, v} hbounds G CG hV hCG
      have hbH := sigmoid_bounds_transfer.{v, u} hbounds H CH hW hCH
      exact wl_distinguishes_via_lgvr G H CG CH hdeg_GH hdeg_GG hiso hdiff _ _
        hbG.1 hbG.2 hbH.1 hbH.2 (sigmoid_inj_transfer.{u, v} hinj G H CG CH hV hW hCG hCH)
    · let CG₆ : Fin 6 → Fin N → ℝ := fun u ↦ emb (oneWLColor cycleSixGraph (fun _ ↦ ()) t u)
      let CH₆ : Fin 6 → Fin N → ℝ := fun w ↦ emb (oneWLColor twoTrianglesGraph (fun _ ↦ ()) t w)
      have h6B : Fintype.card (Fin 6) ≤ B := by simpa using hB6
      have hCG₆ : ∀ u, CG₆ u ∈ χ' := fun u ↦
        ⟨_, oneWLColor_mem_boundedOneWLSet cycleSixGraph h6B t u, rfl⟩
      have hCH₆ : ∀ w, CH₆ w ∈ χ' := fun w ↦
        ⟨_, oneWLColor_mem_boundedOneWLSet twoTrianglesGraph h6B t w, rfl⟩
      have hbG₆ := sigmoid_bounds_transfer.{0, max u v} hbounds cycleSixGraph CG₆ h6B hCG₆
      have hbH₆ := sigmoid_bounds_transfer.{0, max u v} hbounds twoTrianglesGraph CH₆ h6B hCH₆
      exact strict_witness_via_lgvr x₀ t _ _ hbG₆.1 hbG₆.2 hbH₆.1 hbH₆.2

end TheoremMain

end Papers.arxiv_2412_17468
