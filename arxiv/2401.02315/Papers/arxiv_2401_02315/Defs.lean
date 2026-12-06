module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Flip Colouring Foundations

Foundational definitions and structural lemmas for flip colourings of graphs, flip sequences,
the minimum flip order $h(a_1, \dots, a_k)$, the unbounded flip-prefix threshold $q(k)$, Cayley
graph neighbourhood counts, and modular interval ordering in `ZMod n`, staged from
`arXiv:2401.02315` (`sections/section1.tex`). All declarations live
inside `namespace Papers.«arxiv-2401.02315»`.

## Main declarations

- **Color-induced degrees and neighborhood counts (`SimpleGraph.EdgeLabeling`)**:
  `labelDegree`, `labelDegree_eq_degree`, `labelDegree_le_degree`, `sum_labelDegree_eq_degree`,
  `labelDegree_compRight`, `labelDegree_congr`, `colorInducedEdges`, `inducedColorCount`,
  `openNbhdColorCount`, `closedNbhdColorCount`,
  `closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount`,
  `labelDegree_le_closedNbhdColorCount`,
  `inducedColorCount_le_choose`, `sum_inducedColorCount_le_choose`, `inducedColorCount_congr`,
  `openNbhdColorCount_congr`, `closedNbhdColorCount_congr`, `inducedColorCount_const`,
  `inducedColorCount_compRight`, `closedNbhdColorCount_compRight`.
- **Flip colorings, flip graphs, and extremal functions**:
  `IsFlipColoring`, `IsFlipGraph`, `IsFlipGraph.congr`, `IsFlipGraph.isRegularOfDegree`,
  `IsFlipGraph.lt_card`, `IsFlipSeq`, `IsFlipSeq.of_isFlipGraph`, `minFlipOrder`,
  `minFlipOrder_le_card`, `pos_minFlipOrder`, `exists_isFlipGraph_card_eq_minFlipOrder`,
  `lt_minFlipOrder`, `last_lt_minFlipOrder`, `IsUnboundedFlipPrefix`,
  `isUnboundedFlipPrefix_iff_exists_prefix`, `maxUnboundedFlipPrefix`,
  `maxUnboundedFlipPrefix_lt_of_forall`, `le_maxUnboundedFlipPrefix`.
- **Cayley graph neighborhoods, modular intervals, and negative witness**:
  `mulCayley_neighborSet_eq`, `addCayley_neighborSet_eq`, `ncard_neighborSet_mulCayley`,
  `ncard_neighborSet_addCayley`, `mulCayley_leftMulIso`, `addCayley_leftAddIso`,
  `openNbhdColorCount_eq_zero_of_isMulFree`, `openNbhdColorCount_eq_zero_of_isSumFree`,
  `closedNbhdColorCount_const_of_isMulFree`, `closedNbhdColorCount_const_of_isSumFree`, `SetLt`,
  `not_isFlipGraph_top_fin_three`.

## Source correspondence

Section 1 (`sections/section1.tex`) of `arXiv:2401.02315`:
- Color counts $E_j^G(S)$, $e_j^G(S)$, $e_j^G(v)$, $e_j^G[v]$, $\deg_j(v)$:
  `colorInducedEdges`, `inducedColorCount`, `openNbhdColorCount`, `closedNbhdColorCount`,
  `labelDegree`.
- Flip colouring, $(a_1, \dots, a_k)$-flip graph, $k$-flip sequence:
  `IsFlipColoring`, `IsFlipGraph`, `IsFlipSeq`.
- Smallest realising order $h(a_1, \dots, a_k)$ and unbounded prefix threshold $q(k)$:
  `minFlipOrder`, `IsUnboundedFlipPrefix`, `maxUnboundedFlipPrefix`.
- Cayley graphs, sum-free sets, and interval ordering $A < B$ in $\mathbb{Z}_n$:
  `mulCayley_neighborSet_eq`, `addCayley_neighborSet_eq`, `mulCayley_leftMulIso`,
  `addCayley_leftAddIso`, `openNbhdColorCount_eq_zero_of_isSumFree`, `SetLt`.

-/

public section

namespace Papers.arxiv_2401_02315

open _root_.SimpleGraph


private lemma ncard_biUnion_finset_eq_sum {α ι : Type*} {s : Finset ι} {f : ι → Set α}
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) :=
      fun i hi j hj hij ↦ hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦
        hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj ha).symm
    have hfin_u : (⋃ i ∈ s, f i).Finite := Set.Finite.biUnion (Finset.finite_toSet s) hfin_s
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj_a hfin_a hfin_u, ih hfin_s hdisj_s]

/-! ### 1. Color Degrees and Induced Color Counts -/


section ColorCounts

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The color-`j` degree $\deg_j(v)$ of vertex `v` under an edge labeling `C`, defined as the
cardinality of its neighbor set in `C.labelGraph j`. -/
@[nolint defsWithUnderscore]
noncomputable def labelDegree (C : G.EdgeLabeling K) (j : K) (v : V) : ℕ :=
  ((C.labelGraph j).neighborSet v).ncard

lemma labelDegree_def (C : G.EdgeLabeling K) (j : K) (v : V) :
    labelDegree C j v = ((C.labelGraph j).neighborSet v).ncard := by
  rfl

/-- When the color-`j` neighbor set of `v` is a `Fintype` (for instance under `[Fintype V]`,
`[DecidableRel G.Adj]`, and `[DecidableEq K]`), `labelDegree C j v` equals
`(C.labelGraph j).degree v`. -/
theorem labelDegree_eq_degree (C : G.EdgeLabeling K) (j : K) (v : V)
    [Fintype ((C.labelGraph j).neighborSet v)] :
    labelDegree C j v = (C.labelGraph j).degree v := by
  rw [labelDegree_def, SimpleGraph.ncard_neighborSet]

/-- In a finite graph, the color-`j` degree of `v` is at most the total number of neighbors of
`v` in `G`. -/
theorem labelDegree_le_degree [Finite V] (C : G.EdgeLabeling K) (j : K) (v : V) :
    labelDegree C j v ≤ (G.neighborSet v).ncard := by
  rw [labelDegree_def]
  exact Set.ncard_le_ncard (SimpleGraph.neighborSet_mono C.labelGraph_le v) (Set.toFinite _)

/-- In a finite graph colored by a finite type `K`, the color degrees at `v` sum to
`|(G.neighborSet v)|`. -/
theorem sum_labelDegree_eq_degree [Finite V] [Fintype K] (C : G.EdgeLabeling K) (v : V) :
    (∑ j : K, labelDegree C j v) = (G.neighborSet v).ncard := by
  have hunion : G.neighborSet v =
      ⋃ j ∈ (Finset.univ : Finset K), (C.labelGraph j).neighborSet v := by
    ext w
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_neighborSet,
      EdgeLabeling.labelGraph_adj]
    exact ⟨fun hadj ↦ ⟨C ⟨s(v, w), hadj⟩, hadj, rfl⟩, fun ⟨_, hadj, _⟩ ↦ hadj⟩
  have hsum := ncard_biUnion_finset_eq_sum (s := (Finset.univ : Finset K))
    (f := fun j : K ↦ (C.labelGraph j).neighborSet v)
    (fun j _ ↦ Set.toFinite _)
    (fun i _ j _ hij ↦
      SimpleGraph.disjoint_neighborSet.mpr (C.pairwise_disjoint_labelGraph hij) v)
  simpa only [← hunion, labelDegree_def] using hsum.symm

/-- Reindexing the colors via `g : K → K'` adds the color degrees of fibers `g ⁻¹' {j'}`. -/
theorem labelDegree_compRight [Finite V] [Fintype K] [DecidableEq K']
    (C : G.EdgeLabeling K) (g : K → K') (j' : K') (v : V) :
    labelDegree (C.compRight g) j' v = ∑ j : K with g j = j', labelDegree C j v := by
  classical
  have hunion : ((C.compRight g).labelGraph j').neighborSet v =
      ⋃ j ∈ Finset.univ.filter (fun j : K ↦ g j = j'), (C.labelGraph j).neighborSet v := by
    ext w
    simp only [mem_neighborSet, EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨hadj, hgj⟩ ↦ ⟨C ⟨s(v, w), hadj⟩, hgj, hadj, rfl⟩,
      fun ⟨j, hgj, hadj, hcj⟩ ↦ ⟨hadj, hcj.symm ▸ hgj⟩⟩
  have hsum := ncard_biUnion_finset_eq_sum
    (s := Finset.univ.filter (fun j : K ↦ g j = j'))
    (f := fun j : K ↦ (C.labelGraph j).neighborSet v)
    (fun j _ ↦ Set.toFinite _)
    (fun i _ j _ hij ↦
      SimpleGraph.disjoint_neighborSet.mpr (C.pairwise_disjoint_labelGraph hij) v)
  simpa only [labelDegree_def, hunion] using hsum

/-- Pulling back an edge labeling along an isomorphism `e : G ≃g G'` preserves color degrees. -/
theorem labelDegree_pullback_iso (C' : G'.EdgeLabeling K) (e : G ≃g G') (j : K) (v : V) :
    labelDegree (C'.pullback e.toHom) j v = labelDegree C' j (e v) := by
  rw [labelDegree_def, labelDegree_def]
  have himg : e '' ((C'.pullback e.toHom).labelGraph j).neighborSet v =
      (C'.labelGraph j).neighborSet (e v) := by
    ext w'
    simp only [Set.mem_image, mem_neighborSet, EdgeLabeling.labelGraph_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hadj, hcol⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hadj, hcol⟩
    · intro ⟨hadj', hcol'⟩
      refine ⟨e.symm w', ⟨e.map_adj_iff.mp (by simpa using hadj'), ?_⟩, e.apply_symm_apply w'⟩
      have hsub : e.toHom.mapEdgeSet ⟨s(v, e.symm w'), e.map_adj_iff.mp (by simpa using hadj')⟩ =
          ⟨s(e v, w'), hadj'⟩ := Subtype.ext (by simp)
      rw [EdgeLabeling.pullback_apply, hsub]
      exact hcol'
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Transporting an edge labeling forward along an isomorphism `e : G ≃g G'` via `e.symm.toHom`
preserves color degrees at `e v`. -/
theorem labelDegree_congr (C : G.EdgeLabeling K) (e : G ≃g G') (j : K) (v : V) :
    labelDegree (C.pullback e.symm.toHom) j (e v) = labelDegree C j v := by
  rw [labelDegree_pullback_iso C e.symm j (e v), e.symm_apply_apply]

/-- The set $E_j^G(S)$ of edges colored `j` whose endpoints both lie in `S`. -/
@[nolint defsWithUnderscore]
def colorInducedEdges (C : G.EdgeLabeling K) (S : Set V) (j : K) : Set (Sym2 V) :=
  {e ∈ (C.labelGraph j).edgeSet | ∀ u ∈ e, u ∈ S}

lemma colorInducedEdges_def (C : G.EdgeLabeling K) (S : Set V) (j : K) :
    colorInducedEdges C S j = {e ∈ (C.labelGraph j).edgeSet | ∀ u ∈ e, u ∈ S} := by
  rfl

@[simp, grind =]
lemma mem_colorInducedEdges_iff (C : G.EdgeLabeling K) (S : Set V) (j : K) (e : Sym2 V) :
    e ∈ colorInducedEdges C S j ↔ e ∈ (C.labelGraph j).edgeSet ∧ ∀ u ∈ e, u ∈ S := by
  exact Iff.rfl

@[simp]
theorem colorInducedEdges_empty (C : G.EdgeLabeling K) (j : K) :
    colorInducedEdges C ∅ j = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
    Sym2.inductionOn e (fun u v h ↦ h.2 u (Sym2.mem_mk_left u v)) he

@[gcongr]
theorem colorInducedEdges_mono (C : G.EdgeLabeling K) {S T : Set V} (hST : S ⊆ T) (j : K) :
    colorInducedEdges C S j ⊆ colorInducedEdges C T j :=
  fun _ ⟨he, hu⟩ ↦ ⟨he, fun u hue ↦ hST (hu u hue)⟩

/-- Color-induced edge sets for distinct colors are pairwise disjoint. -/
theorem colorInducedEdges_pairwiseDisjoint (C : G.EdgeLabeling K) (S : Set V) :
    Pairwise fun j₁ j₂ ↦ Disjoint (colorInducedEdges C S j₁) (colorInducedEdges C S j₂) := by
  intro j₁ j₂ hj
  rw [Set.disjoint_left]
  intro e h₁ h₂
  have hd : Disjoint (C.labelGraph j₁).edgeSet (C.labelGraph j₂).edgeSet :=
    SimpleGraph.disjoint_edgeSet.mpr (C.pairwise_disjoint_labelGraph hj)
  exact Set.disjoint_left.mp hd h₁.1 h₂.1

/-- The number $e_j^G(S) = |E_j^G(S)|$ of edges colored `j` induced by vertex set `S`. -/
@[nolint defsWithUnderscore]
noncomputable def inducedColorCount (C : G.EdgeLabeling K) (S : Set V) (j : K) : ℕ :=
  (colorInducedEdges C S j).ncard

lemma inducedColorCount_def (C : G.EdgeLabeling K) (S : Set V) (j : K) :
    inducedColorCount C S j = (colorInducedEdges C S j).ncard := by
  rfl

@[simp]
theorem inducedColorCount_empty (C : G.EdgeLabeling K) (j : K) :
    inducedColorCount C ∅ j = 0 := by
  rw [inducedColorCount_def, colorInducedEdges_empty, Set.ncard_empty]

theorem inducedColorCount_mono [Finite V] (C : G.EdgeLabeling K) {S T : Set V}
    (hST : S ⊆ T) (j : K) :
    inducedColorCount C S j ≤ inducedColorCount C T j := by
  rw [inducedColorCount_def, inducedColorCount_def]
  exact Set.ncard_le_ncard (colorInducedEdges_mono C hST j) (Set.toFinite _)

/-- The open-neighborhood color count $e_j^G(v) = e_j^G(N^G(v))$ of color `j` at `v`. -/
@[nolint defsWithUnderscore]
noncomputable def openNbhdColorCount (C : G.EdgeLabeling K) (v : V) (j : K) : ℕ :=
  inducedColorCount C (G.neighborSet v) j

lemma openNbhdColorCount_def (C : G.EdgeLabeling K) (v : V) (j : K) :
    openNbhdColorCount C v j = inducedColorCount C (G.neighborSet v) j := by
  rfl

/-- The closed-neighborhood color count $e_j^G[v] = e_j^G(N^G[v])$ of color `j` at `v`. -/
@[nolint defsWithUnderscore]
noncomputable def closedNbhdColorCount (C : G.EdgeLabeling K) (v : V) (j : K) : ℕ :=
  inducedColorCount C (G.closedNeighborSet v) j

lemma closedNbhdColorCount_def (C : G.EdgeLabeling K) (v : V) (j : K) :
    closedNbhdColorCount C v j = inducedColorCount C (G.closedNeighborSet v) j := by
  rfl

/-- In a finite graph, the closed-neighborhood color count $e_j^G[v]$ splits into the color
degree $\deg_j(v)$ plus the open-neighborhood color count $e_j^G(v)$. -/
theorem closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount [Finite V]
    (C : G.EdgeLabeling K) (v : V) (j : K) :
    closedNbhdColorCount C v j = labelDegree C j v + openNbhdColorCount C v j := by
  classical
  have hunion : colorInducedEdges C (G.closedNeighborSet v) j =
      (C.labelGraph j).incidenceSet v ∪ colorInducedEdges C (G.neighborSet v) j := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_colorInducedEdges_iff, Set.mem_union, SimpleGraph.mk'_mem_incidenceSet_iff,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        SimpleGraph.mem_closedNeighborSet, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨hab, ha, hb⟩
        by_cases hve : v = a ∨ v = b
        · exact Or.inl ⟨hab, hve⟩
        · refine Or.inr ⟨hab, ?_, ?_⟩
          · exact ha.resolve_left (fun h ↦ hve (Or.inl h.symm))
          · exact hb.resolve_left (fun h ↦ hve (Or.inr h.symm))
      · rintro (⟨hab, rfl | rfl⟩ | ⟨hab, ha, hb⟩)
        · exact ⟨hab, Or.inl rfl, Or.inr (C.labelGraph_le hab)⟩
        · exact ⟨hab, Or.inr (C.labelGraph_le hab.symm), Or.inl rfl⟩
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
  have hdisj : Disjoint ((C.labelGraph j).incidenceSet v)
      (colorInducedEdges C (G.neighborSet v) j) := by
    rw [Set.disjoint_left]
    intro e he₁ he₂
    exact G.notMem_neighborSet_self (he₂.2 v he₁.2)
  have hinc : ((C.labelGraph j).incidenceSet v).ncard = labelDegree C j v := by
    rw [labelDegree_def]
    exact Set.ncard_congr' ((C.labelGraph j).incidenceSetEquivNeighborSet v)
  rw [closedNbhdColorCount_def, inducedColorCount_def, openNbhdColorCount_def,
    inducedColorCount_def, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hinc]

/-- In a finite graph, the color-`j` degree at `v` is at most the closed-neighborhood color count
$e_j^G[v]$. -/
theorem labelDegree_le_closedNbhdColorCount [Finite V]
    (C : G.EdgeLabeling K) (j : K) (v : V) :
    labelDegree C j v ≤ closedNbhdColorCount C v j := by
  rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C v j]
  exact Nat.le_add_right _ _

private lemma iUnion_colorInducedEdges_subset_top (C : G.EdgeLabeling K) (S : Set V) :
    (⋃ j : K, colorInducedEdges C S j) ⊆
      (Function.Embedding.subtype (· ∈ S)).sym2Map '' (⊤ : SimpleGraph S).edgeSet := by
  intro e he
  rw [Set.mem_iUnion] at he
  obtain ⟨j, hej⟩ := he
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases (mem_colorInducedEdges_iff C S j s(a, b)).mp hej with ⟨hab, hsub⟩
    have ha : a ∈ S := hsub a (Sym2.mem_mk_left a b)
    have hb : b ∈ S := hsub b (Sym2.mem_mk_right a b)
    have hne : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ :=
      fun h ↦ (C.labelGraph j).ne_of_adj hab (congrArg Subtype.val h)
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hne, rfl⟩

private lemma ncard_image_top_edgeSet_eq_choose [Finite V] (S : Set V) :
    ((Function.Embedding.subtype (· ∈ S)).sym2Map '' (⊤ : SimpleGraph S).edgeSet).ncard =
      S.ncard.choose 2 := by
  classical
  have hSfin : Finite S := Subtype.finite
  have hft : Fintype S := Fintype.ofFinite S
  rw [Set.ncard_image_of_injective _ (Function.Embedding.subtype (· ∈ S)).sym2Map.injective,
    ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph S), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- In a finite graph, the sum of induced color counts over all colors in `K` is at most
`S.ncard.choose 2`. -/
theorem sum_inducedColorCount_le_choose [Finite V] [Fintype K]
    (C : G.EdgeLabeling K) (S : Set V) :
    (∑ j : K, inducedColorCount C S j) ≤ S.ncard.choose 2 := by
  have hsum := ncard_biUnion_finset_eq_sum (s := (Finset.univ : Finset K))
    (f := fun j : K ↦ colorInducedEdges C S j)
    (fun j _ ↦ Set.toFinite _)
    (fun i _ j _ hij ↦ colorInducedEdges_pairwiseDisjoint C S hij)
  have hbi : (⋃ j ∈ (Finset.univ : Finset K), colorInducedEdges C S j) =
      ⋃ j : K, colorInducedEdges C S j := by simp
  rw [hbi] at hsum
  simp only [inducedColorCount_def, ← hsum, ← ncard_image_top_edgeSet_eq_choose S]
  exact Set.ncard_le_ncard (iUnion_colorInducedEdges_subset_top C S) (Set.toFinite _)

/-- In a finite graph, the induced color count of any single color `j` on `S` is at most
`S.ncard.choose 2`. -/
theorem inducedColorCount_le_choose [Finite V]
    (C : G.EdgeLabeling K) (S : Set V) (j : K) :
    inducedColorCount C S j ≤ S.ncard.choose 2 := by
  rw [inducedColorCount_def, ← ncard_image_top_edgeSet_eq_choose S]
  exact Set.ncard_le_ncard
    ((Set.subset_iUnion (colorInducedEdges C S) j).trans (iUnion_colorInducedEdges_subset_top C S))
    (Set.toFinite _)

/-- Pulling back an edge labeling along an isomorphism `e : G ≃g G'` preserves induced color
counts on `S` via the image `e '' S`. -/
theorem inducedColorCount_pullback_iso (C' : G'.EdgeLabeling K) (e : G ≃g G')
    (S : Set V) (j : K) :
    inducedColorCount (C'.pullback e.toHom) S j = inducedColorCount C' (e '' S) j := by
  have himg : e.toEmbedding.sym2Map '' colorInducedEdges (C'.pullback e.toHom) S j =
      colorInducedEdges C' (e '' S) j := by
    ext e'
    induction e' using Sym2.inductionOn with
    | _ x' y' =>
      constructor
      · rintro ⟨e₀, he₀, he₀'⟩
        induction e₀ using Sym2.inductionOn with
        | _ x y =>
          rw [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
            EdgeLabeling.labelGraph_adj] at he₀
          rcases he₀ with ⟨⟨hadj, hcol⟩, hsub⟩
          have hsub_edge : e.toHom.mapEdgeSet ⟨s(x, y), hadj⟩ =
              ⟨s(e x, e y), e.map_adj_iff.mpr hadj⟩ := rfl
          rw [EdgeLabeling.pullback_apply, hsub_edge] at hcol
          simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he₀'
          rw [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj]
          rcases he₀' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨⟨e.map_adj_iff.mpr hadj, hcol⟩, fun u hu ↦ ?_⟩
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ⟨x, hsub x (Sym2.mem_mk_left x y), rfl⟩
            · exact ⟨y, hsub y (Sym2.mem_mk_right x y), rfl⟩
          · refine ⟨⟨e.map_adj_iff.mpr hadj.symm, ?_⟩, fun u hu ↦ ?_⟩
            · have hsub_swap : (⟨s(e.toEmbedding y, e.toEmbedding x),
                  e.map_adj_iff.mpr hadj.symm⟩ : G'.edgeSet) =
                  ⟨s(e x, e y), e.map_adj_iff.mpr hadj⟩ := Subtype.ext Sym2.eq_swap
              exact hsub_swap ▸ hcol
            · rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact ⟨y, hsub y (Sym2.mem_mk_right x y), rfl⟩
              · exact ⟨x, hsub x (Sym2.mem_mk_left x y), rfl⟩
      · rintro he'
        rw [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
          EdgeLabeling.labelGraph_adj] at he'
        rcases he' with ⟨⟨hadj', hcol'⟩, hS'⟩
        obtain ⟨x, hx, hxe⟩ := hS' x' (Sym2.mem_mk_left x' y')
        obtain ⟨y, hy, hye⟩ := hS' y' (Sym2.mem_mk_right x' y')
        subst hxe hye
        refine ⟨s(x, y), ?_, rfl⟩
        rw [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj]
        refine ⟨⟨e.map_adj_iff.mp hadj', hcol'⟩, fun u hu ↦ ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  rw [inducedColorCount_def, inducedColorCount_def, ← himg,
    Set.ncard_image_of_injective _ e.toEmbedding.sym2Map.injective]

/-- Transporting an edge labeling forward along an isomorphism `e : G ≃g G'` via `e.symm.toHom`
preserves induced color counts. -/
theorem inducedColorCount_congr (C : G.EdgeLabeling K) (e : G ≃g G') (S : Set V) (j : K) :
    inducedColorCount (C.pullback e.symm.toHom) (e '' S) j = inducedColorCount C S j := by
  rw [inducedColorCount_pullback_iso C e.symm (e '' S) j]
  congr 1
  ext x
  simp [e.symm_apply_apply]

private lemma iso_image_neighborSet (e : G ≃g G') (v : V) :
    e '' G.neighborSet v = G'.neighborSet (e v) := by
  ext w'
  simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
  exact ⟨fun ⟨w, hw, hwe⟩ ↦ hwe ▸ e.map_adj_iff.mpr hw,
    fun hw' ↦ ⟨e.symm w', e.map_adj_iff.mp (by simpa using hw'), e.apply_symm_apply w'⟩⟩

/-- Pulling back an edge labeling along an isomorphism `e : G ≃g G'` preserves open-neighborhood
color counts. -/
theorem openNbhdColorCount_pullback_iso (C' : G'.EdgeLabeling K) (e : G ≃g G')
    (v : V) (j : K) :
    openNbhdColorCount (C'.pullback e.toHom) v j = openNbhdColorCount C' (e v) j := by
  rw [openNbhdColorCount_def, openNbhdColorCount_def,
    inducedColorCount_pullback_iso C' e (G.neighborSet v) j, iso_image_neighborSet e v]

/-- Transporting an edge labeling forward along an isomorphism `e : G ≃g G'` via `e.symm.toHom`
preserves open-neighborhood color counts at `e v`. -/
theorem openNbhdColorCount_congr (C : G.EdgeLabeling K) (e : G ≃g G') (v : V) (j : K) :
    openNbhdColorCount (C.pullback e.symm.toHom) (e v) j = openNbhdColorCount C v j := by
  rw [openNbhdColorCount_pullback_iso C e.symm (e v) j, e.symm_apply_apply]

/-- Pulling back an edge labeling along an isomorphism `e : G ≃g G'` preserves closed-neighborhood
color counts. -/
theorem closedNbhdColorCount_pullback_iso (C' : G'.EdgeLabeling K) (e : G ≃g G')
    (v : V) (j : K) :
    closedNbhdColorCount (C'.pullback e.toHom) v j = closedNbhdColorCount C' (e v) j := by
  rw [closedNbhdColorCount_def, closedNbhdColorCount_def,
    inducedColorCount_pullback_iso C' e (G.closedNeighborSet v) j, e.image_closedNeighborSet v]

/-- Transporting an edge labeling forward along an isomorphism `e : G ≃g G'` via `e.symm.toHom`
preserves closed-neighborhood color counts at `e v`. -/
theorem closedNbhdColorCount_congr (C : G.EdgeLabeling K) (e : G ≃g G') (v : V) (j : K) :
    closedNbhdColorCount (C.pullback e.symm.toHom) (e v) j = closedNbhdColorCount C v j := by
  rw [closedNbhdColorCount_pullback_iso C e.symm (e v) j, e.symm_apply_apply]

/-- Every `Unit`-valued edge labeling of `G` has `labelGraph u = G`. -/
theorem labelGraph_unit (C : G.EdgeLabeling Unit) (u : Unit) : C.labelGraph u = G := by
  ext x y
  simp [EdgeLabeling.labelGraph_adj]

/-- For any `Unit`-valued edge labeling of `G`, `inducedColorCount` on `S` equals the number of
edges of `G` with both endpoints in `S`. -/
theorem inducedColorCount_unit (C : G.EdgeLabeling Unit) (S : Set V) (u : Unit) :
    inducedColorCount C S u = {e ∈ G.edgeSet | ∀ w ∈ e, w ∈ S}.ncard := by
  rw [inducedColorCount_def, colorInducedEdges_def, labelGraph_unit]

/-- For the canonical monochromatic edge labeling of `G`, `inducedColorCount` on `S` equals the
number of edges of `G` with both endpoints in `S`. -/
theorem inducedColorCount_const (G : SimpleGraph V) (S : Set V) :
    inducedColorCount (EdgeLabeling.mk (G := G) (fun _ _ _ ↦ ()) (fun _ _ _ ↦ rfl)) S () =
      {e ∈ G.edgeSet | ∀ u ∈ e, u ∈ S}.ncard :=
  inducedColorCount_unit _ S ()

/-- Reindexing the colors via `g : K → K'` adds the induced color counts of fibers `g ⁻¹' {j'}`. -/
theorem inducedColorCount_compRight [Finite V] [Fintype K] [DecidableEq K']
    (C : G.EdgeLabeling K) (g : K → K') (S : Set V) (j' : K') :
    inducedColorCount (C.compRight g) S j' = ∑ j : K with g j = j', inducedColorCount C S j := by
  classical
  have hunion : colorInducedEdges (C.compRight g) S j' =
      ⋃ j ∈ Finset.univ.filter (fun j : K ↦ g j = j'), colorInducedEdges C S j := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj,
        EdgeLabeling.compRight_apply, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · rintro ⟨⟨hadj, hgj⟩, hS⟩
        exact ⟨C ⟨s(u, v), hadj⟩, hgj, ⟨hadj, rfl⟩, hS⟩
      · rintro ⟨j, hgj, ⟨hadj, hcj⟩, hS⟩
        exact ⟨⟨hadj, hcj.symm ▸ hgj⟩, hS⟩
  have hsum := ncard_biUnion_finset_eq_sum
    (s := Finset.univ.filter (fun j : K ↦ g j = j'))
    (f := fun j : K ↦ colorInducedEdges C S j)
    (fun j _ ↦ Set.toFinite _)
    (fun i _ j _ hij ↦ colorInducedEdges_pairwiseDisjoint C S hij)
  simpa only [inducedColorCount_def, hunion] using hsum

/-- Reindexing the colors via `g : K → K'` adds the closed-neighborhood color counts of fibers
`g ⁻¹' {j'}`. -/
theorem closedNbhdColorCount_compRight [Finite V] [Fintype K] [DecidableEq K']
    (C : G.EdgeLabeling K) (g : K → K') (v : V) (j' : K') :
    closedNbhdColorCount (C.compRight g) v j' =
      ∑ j : K with g j = j', closedNbhdColorCount C v j :=
  inducedColorCount_compRight C g (G.closedNeighborSet v) j'

end ColorCounts

/-! ### 2. Flip Colourings, Flip Graphs, Flip Sequences, `h(a)`, and `q(k)` -/

section FlipColoring

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- An edge labeling `C : G.EdgeLabeling (Fin k)` is a **flip coloring** for degree sequence `a`
if each color `j` spans an `a j`-regular subgraph and for every vertex `v`, the closed-neighborhood
color counts $e_j^G[v]$ are strictly decreasing in `j`. -/
@[nolint defsWithUnderscore]
def IsFlipColoring {k : ℕ} (C : G.EdgeLabeling (Fin k)) (a : Fin k → ℕ) : Prop :=
  (∀ j v, labelDegree C j v = a j) ∧ (∀ v, StrictAnti fun j ↦ closedNbhdColorCount C v j)

lemma isFlipColoring_def {k : ℕ} (C : G.EdgeLabeling (Fin k)) (a : Fin k → ℕ) :
    IsFlipColoring C a =
      ((∀ j v, labelDegree C j v = a j) ∧
        (∀ v, StrictAnti fun j ↦ closedNbhdColorCount C v j)) := by
  rfl

@[simp, grind =]
lemma isFlipColoring_iff {k : ℕ} (C : G.EdgeLabeling (Fin k)) (a : Fin k → ℕ) :
    IsFlipColoring C a ↔
      (∀ j v, labelDegree C j v = a j) ∧
        (∀ v, StrictAnti fun j ↦ closedNbhdColorCount C v j) := by
  exact Iff.rfl

/-- Graph isomorphisms preserve flip colorings via pullback along `e.symm.toHom`. -/
theorem IsFlipColoring.congr {k : ℕ} {C : G.EdgeLabeling (Fin k)} {a : Fin k → ℕ}
    (hC : IsFlipColoring C a) (e : G ≃g G') :
    IsFlipColoring (C.pullback e.symm.toHom) a := by
  refine ⟨fun j v' ↦ ?_, fun v' i j hij ↦ ?_⟩
  · simpa [e.apply_symm_apply v'] using
      (labelDegree_congr C e j (e.symm v')).trans (hC.1 j (e.symm v'))
  · have hi := closedNbhdColorCount_congr C e (e.symm v') i
    have hj := closedNbhdColorCount_congr C e (e.symm v') j
    simp only [e.apply_symm_apply v'] at hi hj
    dsimp only
    rw [hi, hj]
    exact hC.2 (e.symm v') hij

end FlipColoring


section FlipGraph

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A finite nonempty simple graph `G` is an **`a`-flip graph** (for `a : Fin k → ℕ`) if `k ≥ 2`,
`a` is strictly increasing and positive, and `G` admits a flip coloring for `a`. -/
@[nolint defsWithUnderscore]
def IsFlipGraph (G : SimpleGraph V) {k : ℕ} (a : Fin k → ℕ) : Prop :=
  2 ≤ k ∧ StrictMono a ∧ (∀ j, 0 < a j) ∧ Finite V ∧ Nonempty V ∧
    ∃ C : G.EdgeLabeling (Fin k), IsFlipColoring C a

lemma isFlipGraph_def (G : SimpleGraph V) {k : ℕ} (a : Fin k → ℕ) :
    IsFlipGraph G a =
      (2 ≤ k ∧ StrictMono a ∧ (∀ j, 0 < a j) ∧ Finite V ∧ Nonempty V ∧
        ∃ C : G.EdgeLabeling (Fin k), IsFlipColoring C a) := by
  rfl

@[simp, grind =]
lemma isFlipGraph_iff (G : SimpleGraph V) {k : ℕ} (a : Fin k → ℕ) :
    IsFlipGraph G a ↔
      2 ≤ k ∧ StrictMono a ∧ (∀ j, 0 < a j) ∧ Finite V ∧ Nonempty V ∧
        ∃ C : G.EdgeLabeling (Fin k), IsFlipColoring C a := by
  exact Iff.rfl

theorem IsFlipGraph.two_le {k : ℕ} {a : Fin k → ℕ} (h : IsFlipGraph G a) : 2 ≤ k :=
  h.1

theorem IsFlipGraph.strictMono {k : ℕ} {a : Fin k → ℕ} (h : IsFlipGraph G a) : StrictMono a :=
  h.2.1

theorem IsFlipGraph.pos {k : ℕ} {a : Fin k → ℕ} (h : IsFlipGraph G a) : ∀ j, 0 < a j :=
  h.2.2.1

/-- Graph isomorphisms preserve the property of being an `a`-flip graph. -/
theorem IsFlipGraph.congr {k : ℕ} {a : Fin k → ℕ} (h : IsFlipGraph G a) (e : G ≃g G') :
    IsFlipGraph G' a := by
  rcases h with ⟨hk, hmono, hpos, hfin, hne, C, hC⟩
  exact ⟨hk, hmono, hpos, Finite.of_equiv V e.toEquiv, hne.map e,
    C.pullback e.symm.toHom, hC.congr e⟩

/-- Every `a`-flip graph is regular of degree `∑ j, a j`. -/
theorem IsFlipGraph.isRegularOfDegree [G.LocallyFinite] {k : ℕ} {a : Fin k → ℕ}
    (h : IsFlipGraph G a) :
    G.IsRegularOfDegree (∑ j, a j) := by
  rcases h with ⟨_, _, _, hfin, _, C, hC⟩
  intro v
  rw [← G.ncard_neighborSet v, ← sum_labelDegree_eq_degree C v]
  exact Finset.sum_congr rfl fun j _ ↦ hC.1 j v

/-- In any `a`-flip graph, the total degree `∑ j, a j` is strictly less than the vertex order
`Nat.card V`. -/
theorem IsFlipGraph.lt_card {k : ℕ} {a : Fin k → ℕ} (h : IsFlipGraph G a) :
    ∑ j, a j < Nat.card V := by
  rcases h with ⟨_, _, _, hfin, ⟨v⟩, C, hC⟩
  have hsum : ∑ j, a j = (G.neighborSet v).ncard := by
    rw [← sum_labelDegree_eq_degree C v]
    exact Finset.sum_congr rfl fun j _ ↦ (hC.1 j v).symm
  rw [hsum]
  exact Set.ncard_lt_card (G.neighborSet_ne_univ v)

/-- A sequence `a : Fin k → ℕ` is a **`k`-flip sequence** if there exists a finite nonempty
`a`-flip graph on some vertex type in `Type`. -/
@[nolint defsWithUnderscore]
def IsFlipSeq {k : ℕ} (a : Fin k → ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V), IsFlipGraph G a

lemma isFlipSeq_def {k : ℕ} (a : Fin k → ℕ) :
    IsFlipSeq a =
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V), IsFlipGraph G a := by
  rfl

@[simp, grind =]
lemma isFlipSeq_iff {k : ℕ} (a : Fin k → ℕ) :
    IsFlipSeq a ↔
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V), IsFlipGraph G a := by
  exact Iff.rfl

private lemma exists_fin_isFlipGraph_of_isFlipGraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {a : Fin k → ℕ} (h : IsFlipGraph G a) :
    ∃ G' : SimpleGraph (Fin (Nat.card V)), IsFlipGraph G' a := by
  classical
  have hfin : Finite V := h.2.2.2.1
  have hft : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) := (Fintype.equivFin V).trans (finCongr Fintype.card_eq_nat_card)
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  have iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by simp [G'] }
  exact ⟨G', h.congr iso⟩

/-- Any `a`-flip graph in any universe witnesses that `a` is a flip sequence. -/
theorem IsFlipSeq.of_isFlipGraph {V : Type*} {G : SimpleGraph V} {k : ℕ} {a : Fin k → ℕ}
    (h : IsFlipGraph G a) : IsFlipSeq a := by
  obtain ⟨G', hG'⟩ := exists_fin_isFlipGraph_of_isFlipGraph h
  have hne : Nonempty (Fin (Nat.card V)) := hG'.2.2.2.2.1
  exact ⟨Fin (Nat.card V), inferInstance, hne, G', hG'⟩

theorem IsFlipSeq.two_le {k : ℕ} {a : Fin k → ℕ} (h : IsFlipSeq a) : 2 ≤ k :=
  let ⟨_, _, _, _, hG⟩ := h; hG.two_le

theorem IsFlipSeq.strictMono {k : ℕ} {a : Fin k → ℕ} (h : IsFlipSeq a) : StrictMono a :=
  let ⟨_, _, _, _, hG⟩ := h; hG.strictMono

theorem IsFlipSeq.pos {k : ℕ} {a : Fin k → ℕ} (h : IsFlipSeq a) : ∀ j, 0 < a j :=
  let ⟨_, _, _, _, hG⟩ := h; hG.pos

/-- The **minimum flip order** $h(a_1, \dots, a_k)$: the smallest number of vertices of an
`a`-flip graph (and `0` if `a` is not a flip sequence). -/
@[nolint defsWithUnderscore]
noncomputable def minFlipOrder {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), IsFlipGraph G a}

lemma minFlipOrder_def {k : ℕ} (a : Fin k → ℕ) :
    minFlipOrder a = sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), IsFlipGraph G a} := by
  rfl

/-- If `G` is an `a`-flip graph, then `minFlipOrder a ≤ Nat.card V`. -/
theorem minFlipOrder_le_card {V : Type*} {G : SimpleGraph V} {k : ℕ} {a : Fin k → ℕ}
    (h : IsFlipGraph G a) : minFlipOrder a ≤ Nat.card V :=
  Nat.sInf_le (exists_fin_isFlipGraph_of_isFlipGraph h)

/-- Every flip sequence `a` is realized by an `a`-flip graph on `Fin (minFlipOrder a)`. -/
theorem exists_isFlipGraph_card_eq_minFlipOrder {k : ℕ} {a : Fin k → ℕ} (ha : IsFlipSeq a) :
    ∃ G : SimpleGraph (Fin (minFlipOrder a)), IsFlipGraph G a := by
  obtain ⟨V, _, _, G, hG⟩ := ha
  exact Nat.sInf_mem (⟨Nat.card V, exists_fin_isFlipGraph_of_isFlipGraph hG⟩ :
    {n : ℕ | ∃ G' : SimpleGraph (Fin n), IsFlipGraph G' a}.Nonempty)

/-- For any flip sequence `a`, `minFlipOrder a` is strictly positive. -/
theorem pos_minFlipOrder {k : ℕ} {a : Fin k → ℕ} (ha : IsFlipSeq a) : 0 < minFlipOrder a := by
  obtain ⟨G, hG⟩ := exists_isFlipGraph_card_eq_minFlipOrder ha
  obtain ⟨⟨v, hv⟩⟩ := hG.2.2.2.2.1
  omega

/-- For any flip sequence `a`, the total degree `∑ j, a j` is strictly less than
`minFlipOrder a`. -/
theorem lt_minFlipOrder {k : ℕ} {a : Fin k → ℕ} (ha : IsFlipSeq a) :
    ∑ j, a j < minFlipOrder a := by
  obtain ⟨G, hG⟩ := exists_isFlipGraph_card_eq_minFlipOrder ha
  simpa using hG.lt_card

/-- For any flip sequence `a` and color index `j : Fin k`, `a j < minFlipOrder a`. -/
theorem apply_lt_minFlipOrder {k : ℕ} {a : Fin k → ℕ} (ha : IsFlipSeq a) (j : Fin k) :
    a j < minFlipOrder a :=
  lt_of_le_of_lt
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    (lt_minFlipOrder ha)

/-- For any flip sequence `a` (with `0 < k`), the largest color degree `a ⟨k - 1, ...⟩` is
strictly less than `minFlipOrder a`. -/
theorem last_lt_minFlipOrder {k : ℕ} {a : Fin k → ℕ} (ha : IsFlipSeq a) (hk : 0 < k) :
    a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < minFlipOrder a :=
  apply_lt_minFlipOrder ha ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

/-- Predicate expressing that `q` (`1 ≤ q < k`) admits an unbounded flip prefix in length `k`:
there exists `m : ℕ` such that for every `N : ℕ`, some `k`-flip sequence `a` satisfies
`a_{q-1} = m` and `a_{k-1} > N`. -/
@[nolint defsWithUnderscore]
def IsUnboundedFlipPrefix (k q : ℕ) : Prop :=
  1 ≤ q ∧ q < k ∧ ∃ m : ℕ, ∀ N : ℕ,
    ∃ (a : Fin k → ℕ) (hk : k - 1 < k) (hq : q - 1 < k),
      IsFlipSeq a ∧ a ⟨q - 1, hq⟩ = m ∧ N < a ⟨k - 1, hk⟩

lemma isUnboundedFlipPrefix_def (k q : ℕ) :
    IsUnboundedFlipPrefix k q =
      (1 ≤ q ∧ q < k ∧ ∃ m : ℕ, ∀ N : ℕ,
        ∃ (a : Fin k → ℕ) (hk : k - 1 < k) (hq : q - 1 < k),
          IsFlipSeq a ∧ a ⟨q - 1, hq⟩ = m ∧ N < a ⟨k - 1, hk⟩) := by
  rfl

@[simp, grind =]
lemma isUnboundedFlipPrefix_iff (k q : ℕ) :
    IsUnboundedFlipPrefix k q ↔
      1 ≤ q ∧ q < k ∧ ∃ m : ℕ, ∀ N : ℕ,
        ∃ (a : Fin k → ℕ) (hk : k - 1 < k) (hq : q - 1 < k),
          IsFlipSeq a ∧ a ⟨q - 1, hq⟩ = m ∧ N < a ⟨k - 1, hk⟩ := by
  exact Iff.rfl

/-- By pigeonhole on the bounded increasing prefix `(a_0, ..., a_{q-1})`, fixing `a_{q-1} = m` for
arbitrarily large `a_{k-1}` is equivalent to fixing the entire `q`-prefix `p : Fin q → ℕ`. -/
theorem isUnboundedFlipPrefix_iff_exists_prefix {k q : ℕ} :
    IsUnboundedFlipPrefix k q ↔
      1 ≤ q ∧ q < k ∧ ∃ p : Fin q → ℕ, ∀ N : ℕ,
        ∃ (a : Fin k → ℕ) (hk : k - 1 < k),
          IsFlipSeq a ∧ (∀ i : Fin q, ∃ hi : i.1 < k, a ⟨i.1, hi⟩ = p i) ∧
            N < a ⟨k - 1, hk⟩ := by
  classical
  constructor
  · rintro ⟨hq1, hqk, m, hm⟩
    refine ⟨hq1, hqk, ?_⟩
    choose seq hkseq hqseq hflip hqm hgt using hm
    let pref : ℕ → Fin q → Fin (m + 1) := fun N i ↦
      ⟨seq N ⟨i.1, lt_trans i.2 hqk⟩, Nat.lt_succ_of_le (by
        have hle : (⟨i.1, lt_trans i.2 hqk⟩ : Fin k) ≤ ⟨q - 1, hqseq N⟩ := by
          change i.1 ≤ q - 1
          omega
        exact (hflip N).strictMono.monotone hle |>.trans_eq (hqm N))⟩
    obtain ⟨p₀, hp₀_inf⟩ := Finite.exists_infinite_fiber pref
    refine ⟨fun i ↦ (p₀ i).1, fun N ↦ ?_⟩
    have hnot : ¬ (pref ⁻¹' {p₀} ⊆ Set.Iic N) := fun hsub ↦
      Set.infinite_coe_iff.mp hp₀_inf ((Set.finite_Iic N).subset hsub)
    obtain ⟨M, hMp, hMN⟩ := Set.not_subset.mp hnot
    have hNltM : N < M := Nat.lt_of_not_ge hMN
    have hpeq : pref M = p₀ := by simpa using hMp
    refine ⟨seq M, hkseq M, hflip M, fun i ↦ ⟨lt_trans i.2 hqk, ?_⟩, lt_trans hNltM (hgt M)⟩
    exact congrArg Fin.val (congrFun hpeq i)
  · rintro ⟨hq1, hqk, p, hp⟩
    refine ⟨hq1, hqk, p ⟨q - 1, by omega⟩, fun N ↦ ?_⟩
    obtain ⟨a, hk, hflip, hpref, hgt⟩ := hp N
    obtain ⟨hq', hqeq⟩ := hpref ⟨q - 1, by omega⟩
    exact ⟨a, hk, hq', hflip, hqeq, hgt⟩

/-- Unboundedness of flip prefixes is downward closed for `1 ≤ q' ≤ q`. -/
theorem IsUnboundedFlipPrefix.mono {k q q' : ℕ} (hq : IsUnboundedFlipPrefix k q)
    (hq'1 : 1 ≤ q') (hq'q : q' ≤ q) : IsUnboundedFlipPrefix k q' := by
  rw [isUnboundedFlipPrefix_iff_exists_prefix] at hq ⊢
  rcases hq with ⟨_, hqk, p, hp⟩
  refine ⟨hq'1, lt_of_le_of_lt hq'q hqk, fun i ↦ p ⟨i.1, lt_of_lt_of_le i.2 hq'q⟩, fun N ↦ ?_⟩
  obtain ⟨a, hk, hflip, hpref, hgt⟩ := hp N
  exact ⟨a, hk, hflip, fun i ↦ hpref ⟨i.1, lt_of_lt_of_le i.2 hq'q⟩, hgt⟩

/-- The **maximum unbounded flip prefix** $q(k)$: the supremum of all `q` satisfying
`IsUnboundedFlipPrefix k q` (and `0` when no such `q` exists). -/
@[nolint defsWithUnderscore]
noncomputable def maxUnboundedFlipPrefix (k : ℕ) : ℕ :=
  sSup {q : ℕ | IsUnboundedFlipPrefix k q}

lemma maxUnboundedFlipPrefix_def (k : ℕ) :
    maxUnboundedFlipPrefix k = sSup {q : ℕ | IsUnboundedFlipPrefix k q} := by
  rfl

theorem bddAbove_isUnboundedFlipPrefix (k : ℕ) :
    BddAbove {q : ℕ | IsUnboundedFlipPrefix k q} :=
  ⟨k, fun _ hq ↦ hq.2.1.le⟩

/-- Any unbounded flip prefix length `q` satisfies `q ≤ maxUnboundedFlipPrefix k`. -/
theorem le_maxUnboundedFlipPrefix {k q : ℕ} (hq : IsUnboundedFlipPrefix k q) :
    q ≤ maxUnboundedFlipPrefix k :=
  le_csSup (bddAbove_isUnboundedFlipPrefix k) hq

/-- If `0 < b` and every unbounded flip prefix length `q` is strictly less than `b`, then
`maxUnboundedFlipPrefix k < b`. -/
theorem maxUnboundedFlipPrefix_lt_of_forall {k b : ℕ} (hb : 0 < b)
    (h : ∀ q, IsUnboundedFlipPrefix k q → q < b) :
    maxUnboundedFlipPrefix k < b := by
  have hle : maxUnboundedFlipPrefix k ≤ b - 1 := by
    rw [maxUnboundedFlipPrefix_def]
    exact csSup_le' fun q hq ↦ Nat.le_sub_one_of_lt (h q hq)
  omega

end FlipGraph

/-! ### 3. Cayley Graph Neighborhoods, Modular Intervals, and Negative Witness -/

section Cayley

open scoped Pointwise

/-- In a Cayley graph `mulCayley S` where `1 ∉ S` and `S⁻¹ = S`, the open neighborhood of `x` is
the left-translate `(x * ·) '' S`. -/
@[to_additive
/-- In an additive Cayley graph `addCayley S` where `0 ∉ S` and `-S = S`, the open neighborhood of
`x` is the translate `(x + ·) '' S`. -/]
theorem mulCayley_neighborSet_eq {Γ : Type*} [Group Γ] {S : Set Γ}
    (h1 : (1 : Γ) ∉ S) (hinv : S⁻¹ = S) (x : Γ) :
    (mulCayley S).neighborSet x = (x * ·) '' S := by
  ext y
  simp only [mem_neighborSet, mulCayley_adj, Set.mem_image]
  constructor
  · rintro ⟨_, hxy | hyx⟩
    · exact ⟨x⁻¹ * y, hxy, mul_inv_cancel_left x y⟩
    · refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
      have hmem : (y⁻¹ * x)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hyx
      rw [hinv, mul_inv_rev, inv_inv] at hmem
      exact hmem
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, Or.inl ?_⟩
    · intro heq
      have hs1 : s = 1 := mul_left_cancel (heq.symm.trans (mul_one x).symm)
      exact h1 (hs1 ▸ hs)
    · simpa only [inv_mul_cancel_left] using hs

/-- In a Cayley graph `mulCayley S` where `1 ∉ S` and `S⁻¹ = S`, every vertex has open
neighborhood cardinality equal to `S.ncard`. -/
@[to_additive
/-- In an additive Cayley graph `addCayley S` where `0 ∉ S` and `-S = S`, every vertex has open
neighborhood cardinality equal to `S.ncard`. -/]
theorem ncard_neighborSet_mulCayley {Γ : Type*} [Group Γ] {S : Set Γ}
    (h1 : (1 : Γ) ∉ S) (hinv : S⁻¹ = S) (x : Γ) :
    ((mulCayley S).neighborSet x).ncard = S.ncard := by
  rw [mulCayley_neighborSet_eq h1 hinv x, Set.ncard_image_of_injective S (mul_right_injective x)]

/-- Left multiplication by `d` as a graph automorphism of `mulCayley S`. -/
@[to_additive (attr := nolint defsWithUnderscore)
/-- Left addition by `d` as a graph automorphism of `addCayley S`. -/]
def mulCayley_leftMulIso {Γ : Type*} [Group Γ] (S : Set Γ) (d : Γ) :
    mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft d
  map_rel_iff' := mulCayley_adj_mul_iff_right

@[to_additive (attr := simp)]
lemma mulCayley_leftMulIso_apply {Γ : Type*} [Group Γ] (S : Set Γ) (d x : Γ) :
    mulCayley_leftMulIso S d x = d * x := by
  rfl

@[to_additive (attr := simp)]
lemma mulCayley_leftMulIso_symm_apply {Γ : Type*} [Group Γ] (S : Set Γ) (d x : Γ) :
    (mulCayley_leftMulIso S d).symm x = d⁻¹ * x := by
  rfl


/-- If `S` is product-free and inverse-closed in `Γ`, then every open neighborhood in
`mulCayley S` is independent, so `openNbhdColorCount` vanishes for every edge labeling and
color. -/
@[to_additive openNbhdColorCount_eq_zero_of_isSumFree
/-- If `S` is sum-free and negation-closed in `Γ`, then every open neighborhood in `addCayley S` is
independent, so `openNbhdColorCount` vanishes for every edge labeling and color. -/]
theorem openNbhdColorCount_eq_zero_of_isMulFree {Γ K : Type*} [Group Γ] {S : Set Γ}
    (C : (mulCayley S).EdgeLabeling K) (hS : S.IsMulFree) (hinv : S⁻¹ = S) (x : Γ) (j : K) :
    openNbhdColorCount C x j = 0 := by
  have h1 : (1 : Γ) ∉ S := fun h ↦ hS h h (by simpa using h)
  have hempty : colorInducedEdges C ((mulCayley S).neighborSet x) j = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_colorInducedEdges_iff, SimpleGraph.mem_edgeSet,
        EdgeLabeling.labelGraph_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hadj, _⟩ hu hv
      rw [mulCayley_neighborSet_eq h1 hinv x] at hu hv
      rcases hu with ⟨s, hs, rfl⟩
      rcases hv with ⟨t, ht, rfl⟩
      have hst : (mulCayley S).Adj s t := mulCayley_adj_mul_iff_right.mp hadj
      rw [mulCayley_adj] at hst
      rcases hst.2 with h1' | h2'
      · exact hS hs h1' (by simpa using ht)
      · exact hS ht h2' (by simpa using hs)
  rw [openNbhdColorCount_def, inducedColorCount_def, hempty, Set.ncard_empty]

/-- If `S` is product-free and inverse-closed in a finite group `Γ`, then for any edge labeling
of `mulCayley S`, the closed-neighborhood color count equals the color degree. -/
@[to_additive closedNbhdColorCount_eq_labelDegree_of_isSumFree
/-- If `S` is sum-free and negation-closed in a finite additive group `Γ`, then for any edge
labeling of `addCayley S`, the closed-neighborhood color count equals the color degree. -/]
theorem closedNbhdColorCount_eq_labelDegree_of_isMulFree {Γ K : Type*} [Group Γ] [Finite Γ]
    {S : Set Γ} (C : (mulCayley S).EdgeLabeling K) (hS : S.IsMulFree) (hinv : S⁻¹ = S)
    (x : Γ) (j : K) :
    closedNbhdColorCount C x j = labelDegree C j x := by
  rw [closedNbhdColorCount_eq_labelDegree_add_openNbhdColorCount C x j,
    openNbhdColorCount_eq_zero_of_isMulFree C hS hinv x j, add_zero]

/-- If `S` is product-free and inverse-closed in a finite group `Γ`, then under the monochromatic
`Unit`-labeling of `mulCayley S`, every vertex has closed-neighborhood color count `S.ncard`. -/
@[to_additive closedNbhdColorCount_const_of_isSumFree
/-- If `S` is sum-free and negation-closed in a finite additive group `Γ`, then under the
monochromatic `Unit`-labeling of `addCayley S`, every vertex has closed-neighborhood color count
`S.ncard`. -/]
theorem closedNbhdColorCount_const_of_isMulFree {Γ : Type*} [Group Γ] [Finite Γ]
    {S : Set Γ} (hS : S.IsMulFree) (hinv : S⁻¹ = S) (x : Γ) :
    closedNbhdColorCount
      (EdgeLabeling.mk (G := mulCayley S) (fun _ _ _ ↦ ()) (fun _ _ _ ↦ rfl)) x () = S.ncard := by
  have h1 : (1 : Γ) ∉ S := fun h ↦ hS h h (by simpa using h)
  rw [closedNbhdColorCount_eq_labelDegree_of_isMulFree _ hS hinv x (),
    labelDegree_def, labelGraph_unit, ncard_neighborSet_mulCayley h1 hinv x]


end Cayley



/-- Residue-ordering predicate `A < B` on subsets of `ZMod n` (`n ≠ 0`): every element of `A` has
canonical representative `x.val` strictly smaller than `y.val` for every `y ∈ B`. -/
@[nolint unusedArguments defsWithUnderscore]
def SetLt {n : ℕ} [NeZero n] (A B : Set (ZMod n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x.val < y.val

lemma setLt_def {n : ℕ} [NeZero n] (A B : Set (ZMod n)) :
    SetLt A B = ∀ x ∈ A, ∀ y ∈ B, x.val < y.val := by
  rfl

@[simp, grind =]
lemma setLt_iff {n : ℕ} [NeZero n] (A B : Set (ZMod n)) :
    SetLt A B ↔ ∀ x ∈ A, ∀ y ∈ B, x.val < y.val := by
  exact Iff.rfl

/-- Sets related by `SetLt` are disjoint. -/
theorem SetLt.disjoint {n : ℕ} [NeZero n] {A B : Set (ZMod n)} (h : SetLt A B) : Disjoint A B :=
  Set.disjoint_left.mpr fun x hxA hxB ↦ (h x hxA x hxB).false

/-- `SetLt` is antimonotone in both arguments. -/
theorem SetLt.mono {n : ℕ} [NeZero n] {A A' B B' : Set (ZMod n)}
    (hAB : SetLt A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : SetLt A' B' :=
  fun x hx y hy ↦ hAB x (hA hx) y (hB hy)



/-- Negative witness: the complete graph on 3 vertices (`K_3`) is not a flip graph for any
sequence `a : Fin k → ℕ`. -/
theorem not_isFlipGraph_top_fin_three {k : ℕ} (a : Fin k → ℕ) :
    ¬ IsFlipGraph (⊤ : SimpleGraph (Fin 3)) a := by
  intro h
  have hk : 2 ≤ k := h.two_le
  have hlt : ∑ j, a j < Nat.card (Fin 3) := h.lt_card
  have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have ha0 : 1 ≤ a ⟨0, by omega⟩ := h.pos ⟨0, by omega⟩
  have ha01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := h.strictMono h01
  have hpair : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ ∑ j, a j := by
    have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := ne_of_lt h01
    simpa [Finset.sum_pair hne] using
      Finset.sum_le_sum_of_subset_of_nonneg (f := a)
        (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
        (fun _ _ _ ↦ Nat.zero_le _)
  rw [Nat.card_fin] at hlt
  omega


end Papers.arxiv_2401_02315
