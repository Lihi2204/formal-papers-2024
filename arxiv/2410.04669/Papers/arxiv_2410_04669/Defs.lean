module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04669.Errata
public import PaperLib.Combinatorics.SimpleGraph.ChromaticSymmetric.Basic

/-!
# Spanning Subgraphs and Component Orderings (`arXiv:2410.04669v1`)

This module formalizes the foundational digraph-subset and component-ordering constructions from
Section 3.1 ("Construction and well-definedness") of John M. Campbell, *"A lift of chromatic
symmetric functions to $\textsf{NSym}$"* (`arXiv:2410.04669v1`):

1. **Directed arc sets and spanning undirected subgraphs**:
   `undirEdgeOfArc`, `spanningSimpleGraph`, `arcFinset`, `componentFinsets`, and their relation to
   `Digraph.toSimpleGraphInclusive` and `SimpleGraph.componentPartition`.
2. **Component tuple** (Definition 2):
   `tupleCompLe` and `componentTuple`, ordering the connected components of the spanning
   undirected subgraph `(V, S')` by weakly decreasing cardinality and reverse lexicographic order.
3. **Total-degree component preorder** (Definition 3 & Remark):
   `compLe` and its order-theoretic properties (`compLe_refl`, `compLe_trans`, `compLe_antisymm`,
   `compLe_total`, `isTrans_compLe`, `stdAntisymm_compLe`, `stdTotal_compLe`).

## Main declarations

- `Papers.arxiv_2410_04669.undirEdgeOfArc`, `Papers.arxiv_2410_04669.spanningSimpleGraph`,
  `Papers.arxiv_2410_04669.arcFinset`, `Papers.arxiv_2410_04669.componentFinsets`,
  `Papers.arxiv_2410_04669.map_card_componentFinsets_eq_partition`
- `Papers.arxiv_2410_04669.tupleCompLe`, `Papers.arxiv_2410_04669.componentTuple`,
  `Papers.arxiv_2410_04669.componentTuple_perm_componentFinsets`,
  `Papers.arxiv_2410_04669.componentTuple_pairwise`,
  `Papers.arxiv_2410_04669.mem_componentTuple_pos`
- `Papers.arxiv_2410_04669.compLe`, `Papers.arxiv_2410_04669.isTrans_compLe`,
  `Papers.arxiv_2410_04669.stdAntisymm_compLe`, `Papers.arxiv_2410_04669.stdTotal_compLe`

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`), Section 3.1:
  - Spanning subgraph $(V, S')$ (`main.tex:347-349`): `undirEdgeOfArc`, `spanningSimpleGraph`,
    `arcFinset`, `componentFinsets`.
  - Definition 2 (`\label{componenttuple}`, `main.tex:341-358`): `tupleCompLe`, `componentTuple`.
  - Remark (`main.tex:431-433`): repaired preorder `compLe`.

## Formalization notes

- Definition 3 (`main.tex:420-422`) omits $\mathrm{td}\,C_j = \mathrm{td}\,C_k$ in clause 3;
  `compLe` is the reflexive closure of the repaired comparison `compRel` from `Errata.lean`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset

section ComponentConstruction

variable {V : Type*}

/-- The undirected vertex-pair `{u, v} : Sym2 V` underlying an arc `(u, v) : V × V`. -/
def undirEdgeOfArc (e : V × V) : Sym2 V := s(e.1, e.2)

@[simp, grind =] theorem undirEdgeOfArc_apply (e : V × V) :
    undirEdgeOfArc e = s(e.1, e.2) := (rfl)

/-- The spanning undirected subgraph induced by a subset of arcs $S \subseteq E(D)$ (keeping all
edges `s(u, v)` with `(u, v) ∈ S` and $u \ne v$). -/
def spanningSimpleGraph (S : Finset (V × V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (undirEdgeOfArc '' (S : Set (V × V)))

/-- Definitional expansion of `spanningSimpleGraph`. -/
theorem spanningSimpleGraph_def (S : Finset (V × V)) :
    spanningSimpleGraph S =
      SimpleGraph.fromEdgeSet (undirEdgeOfArc '' (S : Set (V × V))) := (rfl)

/-- When `[DecidableEq V]` is available, `spanningSimpleGraph S` equals
`SimpleGraph.fromEdgeSet ↑(S.image undirEdgeOfArc)`. -/
theorem spanningSimpleGraph_eq_fromEdgeSet_image [DecidableEq V] (S : Finset (V × V)) :
    spanningSimpleGraph S =
      SimpleGraph.fromEdgeSet ((S.image undirEdgeOfArc : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rw [spanningSimpleGraph_def, Finset.coe_image]

@[simp, grind =] theorem spanningSimpleGraph_adj (S : Finset (V × V)) (u v : V) :
    (spanningSimpleGraph S).Adj u v ↔ ((u, v) ∈ S ∨ (v, u) ∈ S) ∧ u ≠ v := by
  rw [spanningSimpleGraph_def, SimpleGraph.fromEdgeSet_adj, Set.mem_image]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨⟨a, b⟩, habS, hsym⟩
    change s(a, b) = s(u, v) at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Finset.mem_coe.mp habS)
    · exact Or.inr (Finset.mem_coe.mp habS)
  · rintro (hS | hS)
    · exact ⟨(u, v), Finset.mem_coe.mpr hS, rfl⟩
    · exact ⟨(v, u), Finset.mem_coe.mpr hS, Sym2.eq_swap⟩

/-- Component comparator used in Definition 2 (`main.tex:354-356`): `C₁` precedes `C₂` iff
$|C_1| > |C_2|$, or ($|C_1| = |C_2|$ and $C_1 \ge_{\mathrm{lex}} C_2$). -/
def tupleCompLe [LinearOrder V] (C₁ C₂ : Finset V) : Prop :=
  C₁.card > C₂.card ∨ (C₁.card = C₂.card ∧ (C₁ = C₂ ∨ subsetLexLt C₂ C₁))

/-- Definitional expansion of `tupleCompLe`. -/
theorem tupleCompLe_def [LinearOrder V] (C₁ C₂ : Finset V) :
    tupleCompLe C₁ C₂ ↔
      C₁.card > C₂.card ∨ (C₁.card = C₂.card ∧ (C₁ = C₂ ∨ subsetLexLt C₂ C₁)) := by
  rw [tupleCompLe]

theorem tupleCompLe_refl [LinearOrder V] (C : Finset V) : tupleCompLe C C := by
  rw [tupleCompLe_def]
  exact Or.inr ⟨rfl, Or.inl rfl⟩

theorem tupleCompLe_trans [LinearOrder V] {C₁ C₂ C₃ : Finset V}
    (h12 : tupleCompLe C₁ C₂) (h23 : tupleCompLe C₂ C₃) : tupleCompLe C₁ C₃ := by
  rw [tupleCompLe_def] at h12 h23 ⊢
  rcases h12 with hc12 | ⟨hc12, hlex12⟩ <;> rcases h23 with hc23 | ⟨hc23, hlex23⟩
  · exact Or.inl (lt_trans hc23 hc12)
  · exact Or.inl (hc23 ▸ hc12)
  · exact Or.inl (hc12 ▸ hc23)
  · refine Or.inr ⟨hc12.trans hc23, ?_⟩
    rcases hlex12 with rfl | hlt12 <;> rcases hlex23 with rfl | hlt23
    · exact Or.inl rfl
    · exact Or.inr hlt23
    · exact Or.inr hlt12
    · exact Or.inr (subsetLexLt_trans hlt23 hlt12)

theorem tupleCompLe_antisymm [LinearOrder V] {C₁ C₂ : Finset V}
    (h12 : tupleCompLe C₁ C₂) (h21 : tupleCompLe C₂ C₁) : C₁ = C₂ := by
  rw [tupleCompLe_def] at h12 h21
  rcases h12 with hc12 | ⟨hc12, hlex12⟩ <;> rcases h21 with hc21 | ⟨hc21, hlex21⟩
  · omega
  · omega
  · omega
  · rcases hlex12 with rfl | hlt12
    · rfl
    · rcases hlex21 with rfl | hlt21
      · rfl
      · exact absurd hlt12 (fun h ↦ subsetLexLt_asymm h hlt21)

theorem tupleCompLe_total [LinearOrder V] (C₁ C₂ : Finset V) :
    tupleCompLe C₁ C₂ ∨ tupleCompLe C₂ C₁ := by
  rw [tupleCompLe_def, tupleCompLe_def]
  rcases lt_trichotomy C₁.card C₂.card with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · by_cases hC : C₁ = C₂
    · exact Or.inl (Or.inr ⟨heq, Or.inl hC⟩)
    · rcases subsetLexLt_trichotomy_of_card_eq heq hC with h12 | h21
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr h12⟩)
      · exact Or.inl (Or.inr ⟨heq, Or.inr h21⟩)
  · exact Or.inl (Or.inl hgt)

theorem isTrans_tupleCompLe [LinearOrder V] : IsTrans (Finset V) tupleCompLe :=
  ⟨fun _ _ _ ↦ tupleCompLe_trans⟩

theorem stdAntisymm_tupleCompLe [LinearOrder V] : Std.Antisymm (tupleCompLe (V := V)) :=
  ⟨fun _ _ ↦ tupleCompLe_antisymm⟩

theorem stdTotal_tupleCompLe [LinearOrder V] : Std.Total (tupleCompLe (V := V)) :=
  ⟨fun _ _ ↦ tupleCompLe_total _ _⟩

section FiniteDigraph

variable [Fintype V]

/-- The finite set of directed arcs $E(D) \subseteq V \times V$ of a digraph $D$ on a finite
vertex type `V`. -/
noncomputable def arcFinset (D : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2

/-- Definitional expansion of `arcFinset`. -/
theorem arcFinset_def (D : Digraph V) :
    arcFinset D = @Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2)
      (Classical.decPred _) Finset.univ := (rfl)

@[simp, grind =] theorem mem_arcFinset_iff {D : Digraph V} {e : V × V} :
    e ∈ arcFinset D ↔ D.Adj e.1 e.2 := by
  classical
  rw [arcFinset_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

@[simp, grind =] theorem card_arcFinset (D : Digraph V) :
    (arcFinset D).card = D.arcCount := by
  classical
  rw [arcFinset_def, arcCount_eq_card_filter]

/-- On a decidable adjacency relation, `arcFinset D` equals `Finset.univ.filter`. -/
theorem arcFinset_eq_filter (D : Digraph V) [DecidableRel D.Adj] :
    arcFinset D = Finset.univ.filter (fun e : V × V ↦ D.Adj e.1 e.2) := by
  ext e; simp

/-- `spanningSimpleGraph (arcFinset D)` equals `D.toSimpleGraphInclusive`. -/
theorem spanningSimpleGraph_arcFinset_eq (D : Digraph V) :
    spanningSimpleGraph (arcFinset D) = D.toSimpleGraphInclusive := by
  ext u v
  rw [spanningSimpleGraph_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    mem_arcFinset_iff, mem_arcFinset_iff]
  tauto

/-- The finite set of vertex subsets forming the connected components of a simple graph `G`. -/
noncomputable def componentFinsets (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset G.ConnectedComponent).image fun c ↦ c.supp.toFinset

@[simp, grind =] theorem mem_componentFinsets_iff {G : SimpleGraph V} {C : Finset V} :
    C ∈ componentFinsets G ↔ ∃ c : G.ConnectedComponent, (C : Set V) = c.supp := by
  classical
  rw [componentFinsets]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact ⟨c, Set.coe_toFinset _⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, Finset.mem_univ _, ?_⟩
    ext v
    rw [Set.mem_toFinset, ← hc, Finset.mem_coe]

theorem card_pos_of_mem_componentFinsets {G : SimpleGraph V} {C : Finset V}
    (hC : C ∈ componentFinsets G) : 0 < C.card := by
  obtain ⟨c, hc⟩ := mem_componentFinsets_iff.mp hC
  obtain ⟨v, hv⟩ := c.nonempty_supp
  exact Finset.card_pos.mpr ⟨v, Finset.mem_coe.mp (hc ▸ hv)⟩

private noncomputable def compSuppFinset (G : SimpleGraph V) (c : G.ConnectedComponent) :
    Finset V := by
  classical
  exact c.supp.toFinset

private lemma coe_compSuppFinset (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (compSuppFinset G c : Set V) = c.supp := by
  classical
  rw [compSuppFinset]
  exact Set.coe_toFinset _

private lemma mem_compSuppFinset_iff (G : SimpleGraph V) (c : G.ConnectedComponent) (v : V) :
    v ∈ compSuppFinset G c ↔ v ∈ c.supp := by
  rw [← Finset.mem_coe, coe_compSuppFinset]

private lemma componentFinsets_eq_image_compSupp (G : SimpleGraph V)
    [DecidableEq V] [Fintype G.ConnectedComponent] :
    componentFinsets G = Finset.univ.image (compSuppFinset G) ∧
      Set.InjOn (compSuppFinset G)
        ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent) := by
  refine ⟨?_, ?_⟩
  · ext C
    rw [mem_componentFinsets_iff, Finset.mem_image]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, Finset.mem_univ _, ?_⟩
      ext v
      rw [mem_compSuppFinset_iff, ← hc, Finset.mem_coe]
    · rintro ⟨c, _, rfl⟩
      exact ⟨c, coe_compSuppFinset G c⟩
  · intro c₁ _ c₂ _ h
    obtain ⟨v, hv₁⟩ := c₁.nonempty_supp
    have hv₂ : v ∈ c₂.supp := by
      have hm : v ∈ compSuppFinset G c₁ := (mem_compSuppFinset_iff G c₁ v).mpr hv₁
      rw [h] at hm
      exact (mem_compSuppFinset_iff G c₂ v).mp hm
    have h1 : G.connectedComponentMk v = c₁ := by
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | h u => exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.ConnectedComponent.exact hv₁)
    have h2 : G.connectedComponentMk v = c₂ := by
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | h u => exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.ConnectedComponent.exact hv₂)
    exact h1.symm.trans h2

theorem sum_card_componentFinsets (G : SimpleGraph V) :
    ∑ C ∈ componentFinsets G, C.card = Fintype.card V := by
  classical
  obtain ⟨hcomp, hinj⟩ := componentFinsets_eq_image_compSupp G
  rw [hcomp, Finset.sum_image (fun c₁ hc₁ c₂ hc₂ h ↦ hinj hc₁ hc₂ h)]
  have huniv : (Finset.univ : Finset V) = Finset.univ.biUnion (compSuppFinset G) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, mem_compSuppFinset_iff,
      SimpleGraph.ConnectedComponent.mem_supp_iff, true_iff]
    exact ⟨G.connectedComponentMk v, rfl⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent)
      (compSuppFinset G) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
      ((mem_compSuppFinset_iff G c₁ v).mp hv₁)
      ((mem_compSuppFinset_iff G c₂ v).mp hv₂)
  rw [← Finset.card_biUnion hdisj, ← huniv, Finset.card_univ]

theorem map_card_componentFinsets_eq_partition (G : SimpleGraph V) :
    (componentFinsets G).val.map Finset.card = (SimpleGraph.componentPartition G).parts := by
  classical
  obtain ⟨hcomp, hinj⟩ := componentFinsets_eq_image_compSupp G
  rw [hcomp, SimpleGraph.componentPartition_parts, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  rw [Function.comp_apply, ← Set.ncard_coe_finset, coe_compSuppFinset]

/-- **Definition 2** (`\label{componenttuple}`, `main.tex:341-358`): the ordered component tuple
$(C_1^{S, D}, \dots, C_r^{S, D})$ of connected components of the spanning subgraph induced by $S$,
ordered by weakly decreasing cardinality and broken on equal sizes by reverse lexicographic order
with respect to the linear ordering on `V`. -/
noncomputable def componentTuple [LinearOrder V] (S : Finset (V × V)) : List (Finset V) := by
  classical
  let _ := isTrans_tupleCompLe (V := V)
  let _ := stdAntisymm_tupleCompLe (V := V)
  let _ := stdTotal_tupleCompLe (V := V)
  exact (componentFinsets (spanningSimpleGraph S)).sort tupleCompLe

/-- Definitional expansion of `componentTuple`. -/
theorem componentTuple_def [LinearOrder V] (S : Finset (V × V)) :
    componentTuple S =
      @Finset.sort (Finset V) (componentFinsets (spanningSimpleGraph S)) tupleCompLe
        (Classical.decRel _) isTrans_tupleCompLe stdAntisymm_tupleCompLe stdTotal_tupleCompLe := by
  classical
  rw [componentTuple]

theorem componentTuple_perm_componentFinsets [LinearOrder V] (S : Finset (V × V)) :
    (componentTuple S).Perm (componentFinsets (spanningSimpleGraph S)).toList := by
  classical
  rw [componentTuple_def]
  exact @Finset.sort_perm_toList (Finset V) (componentFinsets (spanningSimpleGraph S)) tupleCompLe
    (Classical.decRel _) isTrans_tupleCompLe stdAntisymm_tupleCompLe stdTotal_tupleCompLe

theorem componentTuple_pairwise [LinearOrder V] (S : Finset (V × V)) :
    (componentTuple S).Pairwise tupleCompLe := by
  classical
  rw [componentTuple_def]
  exact @Finset.pairwise_sort (Finset V) (componentFinsets (spanningSimpleGraph S)) tupleCompLe
    (Classical.decRel _) isTrans_tupleCompLe stdAntisymm_tupleCompLe stdTotal_tupleCompLe

/-- Every entry of `componentTuple S` has positive cardinality. -/
theorem mem_componentTuple_pos [LinearOrder V] {S : Finset (V × V)} {C : Finset V}
    (hC : C ∈ componentTuple S) : 0 < C.card := by
  have hmem : C ∈ (componentFinsets (spanningSimpleGraph S)).toList :=
    (componentTuple_perm_componentFinsets S).subset hC
  exact card_pos_of_mem_componentFinsets (Finset.mem_toList.mp hmem)

/-- Total-degree + component-size + lexicographic preorder $\unrhd^{>}$ on vertex subsets
(repaired Remark, `main.tex:431-433`): $C_1 \unrhd^> C_2$ iff $C_1 \triangleright^> C_2$ or
$C_1 = C_2$. -/
noncomputable def compLe [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) : Prop :=
  compRel D C₁ C₂ ∨ C₁ = C₂

/-- Definitional expansion of `compLe`. -/
theorem compLe_def [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    compLe D C₁ C₂ ↔ compRel D C₁ C₂ ∨ C₁ = C₂ := by
  rw [compLe]

theorem compLe_refl [LinearOrder V] (D : Digraph V) (C : Finset V) : compLe D C C := by
  rw [compLe_def]
  exact Or.inr rfl

theorem compLe_trans [LinearOrder V] (D : Digraph V) {C₁ C₂ C₃ : Finset V}
    (h12 : compLe D C₁ C₂) (h23 : compLe D C₂ C₃) : compLe D C₁ C₃ := by
  rw [compLe_def] at h12 h23 ⊢
  rcases h12 with h | rfl
  · rcases h23 with h' | rfl
    · exact Or.inl (compRel_trans D h h')
    · exact Or.inl h
  · exact h23

theorem compLe_antisymm [LinearOrder V] (D : Digraph V) {C₁ C₂ : Finset V}
    (h12 : compLe D C₁ C₂) (h21 : compLe D C₂ C₁) : C₁ = C₂ := by
  rw [compLe_def] at h12 h21
  rcases h12 with h | rfl
  · rcases h21 with h' | rfl
    · exact (compRel_asymm D h h').elim
    · rfl
  · rfl

theorem compLe_total [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    compLe D C₁ C₂ ∨ compLe D C₂ C₁ := by
  rw [compLe_def, compLe_def]
  rcases compRel_trichotomous D C₁ C₂ with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem isTrans_compLe [LinearOrder V] (D : Digraph V) : IsTrans (Finset V) (compLe D) :=
  ⟨fun _ _ _ ↦ compLe_trans D⟩

theorem stdAntisymm_compLe [LinearOrder V] (D : Digraph V) :
    Std.Antisymm (compLe D) :=
  ⟨fun _ _ ↦ compLe_antisymm D⟩

theorem stdTotal_compLe [LinearOrder V] (D : Digraph V) : Std.Total (compLe D) :=
  ⟨fun _ _ ↦ compLe_total D _ _⟩

end FiniteDigraph

end ComponentConstruction

end Papers.arxiv_2410_04669
