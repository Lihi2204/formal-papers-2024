module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.BipartitePathsCycles

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Auxiliary Edge Graph and Component Bounds for Graph Embedding

Construction and component analysis of the auxiliary bipartite edge graph `\mathcal{T}(f, g)`
associated with a pair of vertex injections `f, g : U ↪ V` in the random graph embedding problem
for `(G(U, p), G(V, 1/2))`:

1. Midpoint probability `halfProb = 1 / 2`, single-injection embedding probability
   `prob_isEmbedMap_half`, and exact first moment `integral_embedCount_half`.
2. Edge-pair correspondence set `embedEdgePairs`, agreement predicate `agreesOnEdgePair`, right
   vertex set `embedRightSet` (`EmbedRightVerts`), and auxiliary bipartite simple graph
   `embedAuxGraph f g` on `EdgePair U ⊕ EmbedRightVerts f g`, together with `IsBipartiteSum`,
   `HasDegOneOrTwo`, left/right degree characterizations, and `agreesOnEmbedComp`.
3. Component classes `embedCompClass f g j k`, single-component coincidence probability
   `prob_agreesOnEmbedComp_eq`, joint embedding probability `prob_both_isEmbedMap_eq`, and exact
   second-moment expansion `integral_embedCount_sq_eq`.
4. Elimination of `(j + 1, j)` components (`leftCount_ne_rightCount_add_one_embedAuxGraph`),
   forward component-size classification `embedCompClass_nonempty_imp`, and spanning path/cycle
   trichotomy (`isComponentPath_of_mem_embedCompClass_one_one`,
   `isComponentPath_of_mem_embedCompClass_succ`,
   `isAllDegTwo_and_isComponentCycle_of_mem_embedCompClass_diag`,
   `embedAuxGraph_component_trichotomy`).
5. Exact identities and bounds on component-class cardinalities in terms of
   `r = |f(U) ∩ g(U)|` and `l = #{u ∈ U : f u = g u}`, plus the resulting lower bound on
   `\binom{|U|}{2} - |\mathcal{C}(f, g)|`.

## Main declarations

- `halfProb`, `prob_isEmbedMap_half`, `integral_embedCount_half`.
- `embedEdgePairs`, `agreesOnEdgePair`, `isEmbedMap_and_iff_forall_embedEdgePairs`,
  `embedRightSet`, `EmbedRightVerts`, `embedAuxGraph`, `isBipartiteSum_embedAuxGraph`,
  `hasDegOneOrTwo_embedAuxGraph`, `agreesOnEmbedComp`.
- `embedCompClass`, `prob_agreesOnEmbedComp_eq`, `prob_both_isEmbedMap_eq`,
  `integral_embedCount_sq_eq`.
- `leftCount_ne_rightCount_add_one_embedAuxGraph`, `embedCompClass_nonempty_imp`,
  `embedAuxGraph_component_trichotomy`.
- `card_embedComponents_eq`, `sum_left_embedCompClass_eq`, `card_embedRightVerts_eq`,
  `sum_right_embedCompClass_eq`, `card_biUnion_embedZigzag_eq`,
  `card_embedCompClass_one_one_bounds`, `card_biUnion_embedCycles_le`,
  `card_embedComponents_eq_of_inter_eq_zero`, `sub_card_embedComponents_ge`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{ENone}` (L721–731):
  `prob_isEmbedMap_half`, `integral_embedCount_half`.
- `isomphasetr_arxivV2.tex` `\label{croesus}`, `\label{Tgraph}` (L843–926):
  `embedEdgePairs`, `agreesOnEdgePair`, `isEmbedMap_and_iff_forall_embedEdgePairs`,
  `embedRightSet`, `embedAuxGraph`, `agreesOnEmbedComp`.
- `isomphasetr_arxivV2.tex` `\label{taujkuno}`, `\label{N2bis}` (L939–976):
  `embedCompClass`, `prob_agreesOnEmbedComp_eq`, `prob_both_isEmbedMap_eq`,
  `integral_embedCount_sq_eq`.
- `isomphasetr_arxivV2.tex` `\label{classlem}`, `\label{fig2}` (L981–1020):
  `embedCompClass_nonempty_imp`, `isComponentPath_of_mem_embedCompClass_one_one`,
  `isComponentPath_of_mem_embedCompClass_succ`,
  `isAllDegTwo_and_isComponentCycle_of_mem_embedCompClass_diag`,
  `embedAuxGraph_component_trichotomy`.
- `isomphasetr_arxivV2.tex` `\label{escc}`, `\label{X1}`–`\label{X6}` (L1138–1236) and
  L1500–1509: `card_embedComponents_eq`, `sum_left_embedCompClass_eq`,
  `card_embedRightVerts_eq`, `card_biUnion_embedZigzag_eq`,
  `card_embedCompClass_one_one_bounds`, `card_biUnion_embedCycles_le`,
  `sub_card_embedComponents_ge`.

## Formalization Notes

- `isomphasetr_arxivV2.tex` `\label{classlem}` (L981–984) states an equivalence `↔` whose
  converse direction `←` fails on finite vertex sets (for example whenever `j` exceeds
  `(Fintype.card U).choose 2`, or when `f = g` so every component lies in `\mathcal{C}_{1,1}`);
  the forward implication `→` holds unconditionally and is formalized here as
  `embedCompClass_nonempty_imp` (an explicit counterexample to `←` is given in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2410_00214

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Finset

/-! ### 1. First moment of the embedding count -/

section FirstMoment

/-- The midpoint probability `1 / 2` in `unitInterval`. -/
@[expose] noncomputable def halfProb : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion of `halfProb` to `ℝ`. -/
@[simp]
theorem coe_halfProb : ((halfProb : unitInterval) : ℝ) = 1 / 2 := rfl

/-- Evaluation `\tau_{1,1}(p, 1/2) = 1 / 2`. -/
theorem taujk_half_one_one (p : ℝ) : taujk p (1 / 2) 1 1 = 1 / 2 := by
  rw [taujk_def]; ring

private def matchingEdgeGraph (U : Type*) : SimpleGraph (EdgePair U ⊕ EdgePair U) where
  Adj
    | .inl e₁, .inr e₂ => e₁ = e₂
    | .inr e₁, .inl e₂ => e₁ = e₂
    | _, _ => False
  symm := ⟨by rintro (e₁ | e₁) (e₂ | e₂) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (e | e) h <;> exact h⟩

private lemma isBipartiteSum_matchingEdgeGraph (U : Type*) :
    IsBipartiteSum (matchingEdgeGraph U) := by
  rw [isBipartiteSum_iff]
  rintro (e₁ | e₁) (e₂ | e₂) hadj <;> simp [matchingEdgeGraph] at hadj ⊢

private lemma matchingEdgeGraph_reachable_iff {U : Type*} (x y : EdgePair U ⊕ EdgePair U) :
    (matchingEdgeGraph U).Reachable x y ↔ Sum.elim id id x = Sum.elim id id y := by
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih => refine Eq.trans ?_ ih; cases a <;> cases b <;> cases hadj <;> rfl
  · intro heq; cases x <;> cases y <;> obtain rfl := heq <;>
      first | exact Reachable.rfl | exact Adj.reachable rfl

/-- Probability that a fixed injection `f : U ↪ V` embeds `G(U, p)` into `G(V, 1/2)`. -/
theorem prob_isEmbedMap_half {U V : Type*} [Fintype U] [Finite V] (f : U ↪ V)
    (p : unitInterval) :
    (pairGraphMeasure U V p halfProb).real
        {z : SimpleGraph U × SimpleGraph V | isEmbedMap f z.1 z.2} =
      (1 / 2 : ℝ) ^ (Fintype.card U).choose 2 := by
  classical
  let M := matchingEdgeGraph U
  have hset :
      {z : SimpleGraph U × SimpleGraph V | isEmbedMap f z.1 z.2} =
        {z : SimpleGraph U × SimpleGraph V |
          ∀ (a b : EdgePair U), M.Adj (.inl a) (.inr b) →
            ((Function.Embedding.refl (EdgePair U) a).1 ∈ z.1.edgeSet ↔
              (edgePairEmb f b).1 ∈ z.2.edgeSet)} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isEmbedMap_iff_forall_edgePair]
    exact ⟨fun h a b hadj ↦ hadj ▸ h a, fun h e ↦ h e e rfl⟩
  rw [hset, bipartiteEdgeGraph_prob_all_eq (Function.Embedding.refl _) (edgePairEmb f) M
    (isBipartiteSum_matchingEdgeGraph U) p halfProb]
  have hterm : ∀ C : M.ConnectedComponent,
      taujk (p : ℝ) (halfProb : ℝ) (leftCount M C) (rightCount M C) = 1 / 2 := by
    intro C
    rcases C.nonempty_supp with ⟨v, hv⟩
    rw [ConnectedComponent.mem_supp_iff] at hv
    let e₀ : EdgePair U := Sum.elim id id v
    have he₀ : M.connectedComponentMk (.inl e₀) = C :=
      hv ▸ ConnectedComponent.sound ((matchingEdgeGraph_reachable_iff _ _).mpr rfl)
    have hL : leftVerts M C = {e₀} := by
      ext a
      rw [mem_leftVerts_iff, Finset.mem_singleton, ← he₀, ConnectedComponent.eq,
        matchingEdgeGraph_reachable_iff]; rfl
    have hR : rightVerts M C = {e₀} := by
      ext b
      rw [mem_rightVerts_iff, Finset.mem_singleton, ← he₀, ConnectedComponent.eq,
        matchingEdgeGraph_reachable_iff]; rfl
    rw [leftCount_def, rightCount_def, hL, hR, Finset.card_singleton, coe_halfProb,
      taujk_half_one_one]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card M.ConnectedComponent = Fintype.card (EdgePair U) := by
    refine Fintype.card_congr
      (Equiv.ofBijective (fun e : EdgePair U ↦ M.connectedComponentMk (.inl e)) ⟨?_, ?_⟩).symm
    · intro e₁ e₂ heq
      exact (matchingEdgeGraph_reachable_iff (.inl e₁) (.inl e₂)).mp
        (ConnectedComponent.exact heq)
    · intro C
      rcases C.nonempty_supp with ⟨v, hv⟩
      rw [ConnectedComponent.mem_supp_iff] at hv
      exact ⟨Sum.elim id id v,
        hv ▸ ConnectedComponent.sound ((matchingEdgeGraph_reachable_iff _ _).mpr rfl)⟩
  rw [hcard, card_edgePair U]

/-- Exact expectation of `embedCount U V` under `(G(U, p), G(V, 1/2))`. -/
theorem integral_embedCount_half {U V : Type*} [Fintype U] [Fintype V] (p : unitInterval) :
    ∫ z, (embedCount U V z : ℝ) ∂(pairGraphMeasure U V p halfProb) =
      ((Fintype.card V).descFactorial (Fintype.card U) : ℝ) *
        (1 / 2 : ℝ) ^ (Fintype.card U).choose 2 := by
  classical
  let S : (U ↪ V) → Set (SimpleGraph U × SimpleGraph V) := fun f ↦ {z | isEmbedMap f z.1 z.2}
  have hexp : ∀ z : SimpleGraph U × SimpleGraph V,
      (embedCount U V z : ℝ) =
        ∑ f ∈ (Finset.univ : Finset (U ↪ V)),
          (S f).indicator (1 : (SimpleGraph U × SimpleGraph V) → ℝ) z := by
    intro z
    rw [embedCount_eq_sum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : isEmbedMap f z.1 z.2 <;> simp [S, hf]
  simp_rw [hexp]
  rw [integral_sum_indicator_one _ Finset.univ S (fun _ _ ↦ (Set.toFinite _).measurableSet),
    Finset.sum_congr rfl (fun f _ ↦ prob_isEmbedMap_half f p),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq]

end FirstMoment

/-! ### 2. The auxiliary bipartite edge graph `\mathcal{T}(f, g)` -/

section AuxGraph

/-- Edge agreement `X = Y` on a pair `ee = (e, e')` of potential edges. -/
def agreesOnEdgePair {U V : Type*} (X : SimpleGraph U) (Y : SimpleGraph V)
    (ee : EdgePair U × EdgePair V) : Prop :=
  ee.1.1 ∈ X.edgeSet ↔ ee.2.1 ∈ Y.edgeSet

/-- Unfolding lemma for `agreesOnEdgePair`. -/
theorem agreesOnEdgePair_def {U V : Type*} (X : SimpleGraph U) (Y : SimpleGraph V) :
    agreesOnEdgePair X Y = fun ee ↦ (ee.1.1 ∈ X.edgeSet ↔ ee.2.1 ∈ Y.edgeSet) := by
  unfold agreesOnEdgePair; rfl

/-- Characterization of `agreesOnEdgePair`. -/
@[simp]
theorem agreesOnEdgePair_iff {U V : Type*} (X : SimpleGraph U) (Y : SimpleGraph V)
    (ee : EdgePair U × EdgePair V) :
    agreesOnEdgePair X Y ee ↔ (ee.1.1 ∈ X.edgeSet ↔ ee.2.1 ∈ Y.edgeSet) := by
  unfold agreesOnEdgePair; rfl

variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]

/-- Directed edge-pair correspondences `\mathcal{E}(f, g)` induced by `f, g : U ↪ V`. -/
def embedEdgePairs (f g : U ↪ V) : Finset (EdgePair U × EdgePair V) :=
  Finset.univ.image (fun e : EdgePair U ↦ (e, mapEdgePair f e)) ∪
    Finset.univ.image (fun e : EdgePair U ↦ (e, mapEdgePair g e))

/-- Unfolding lemma for `embedEdgePairs`. -/
theorem embedEdgePairs_def (f g : U ↪ V) :
    embedEdgePairs f g =
      Finset.univ.image (fun e : EdgePair U ↦ (e, mapEdgePair f e)) ∪
        Finset.univ.image (fun e : EdgePair U ↦ (e, mapEdgePair g e)) := by
  unfold embedEdgePairs; rfl

/-- Membership criterion for `embedEdgePairs`. -/
@[simp]
theorem mem_embedEdgePairs_iff (f g : U ↪ V) (ee : EdgePair U × EdgePair V) :
    ee ∈ embedEdgePairs f g ↔ ee.2 = mapEdgePair f ee.1 ∨ ee.2 = mapEdgePair g ee.1 := by
  unfold embedEdgePairs; rcases ee with ⟨e, e'⟩; simp [eq_comm]

/-- Simultaneous embedding by `f` and `g` is equivalent to agreement on `embedEdgePairs f g`. -/
theorem isEmbedMap_and_iff_forall_embedEdgePairs (f g : U ↪ V)
    (X : SimpleGraph U) (Y : SimpleGraph V) :
    (isEmbedMap f X Y ∧ isEmbedMap g X Y) ↔
      ∀ ee ∈ embedEdgePairs f g, agreesOnEdgePair X Y ee := by
  rw [isEmbedMap_iff_forall_edgePair, isEmbedMap_iff_forall_edgePair]
  constructor
  · rintro ⟨hf, hg⟩ ⟨e, e'⟩ hmem
    rw [agreesOnEdgePair_iff]
    rcases (mem_embedEdgePairs_iff f g (e, e')).mp hmem with h | h <;> dsimp at h ⊢ <;> rw [h]
    · exact hf e
    · exact hg e
  · intro h
    exact ⟨fun e ↦ (agreesOnEdgePair_iff X Y _).mp
        (h (e, mapEdgePair f e) ((mem_embedEdgePairs_iff f g _).mpr (Or.inl rfl))),
      fun e ↦ (agreesOnEdgePair_iff X Y _).mp
        (h (e, mapEdgePair g e) ((mem_embedEdgePairs_iff f g _).mpr (Or.inr rfl)))⟩

/-- Finset of right vertices `\mathcal{R}(f, g)` in `EdgePair V`. -/
def embedRightSet (f g : U ↪ V) : Finset (EdgePair V) :=
  Finset.univ.image (mapEdgePair f) ∪ Finset.univ.image (mapEdgePair g)

/-- Unfolding lemma for `embedRightSet`. -/
theorem embedRightSet_def (f g : U ↪ V) :
    embedRightSet f g =
      Finset.univ.image (mapEdgePair f) ∪ Finset.univ.image (mapEdgePair g) := by
  unfold embedRightSet; rfl

/-- Membership criterion for `embedRightSet`. -/
@[simp]
theorem mem_embedRightSet_iff (f g : U ↪ V) (e' : EdgePair V) :
    e' ∈ embedRightSet f g ↔
      (∃ e : EdgePair U, mapEdgePair f e = e') ∨ (∃ e : EdgePair U, mapEdgePair g e = e') := by
  unfold embedRightSet; simp

/-- Subtype of right vertices `\mathcal{R}(f, g)` of `\mathcal{T}(f, g)`. -/
abbrev EmbedRightVerts (f g : U ↪ V) : Type _ :=
  {e' : EdgePair V // e' ∈ embedRightSet f g}

/-- Right vertex in `EmbedRightVerts f g` induced by `f` on `e : EdgePair U`. -/
def embedRightOfLeft (f g : U ↪ V) (e : EdgePair U) : EmbedRightVerts f g :=
  ⟨mapEdgePair f e, (mem_embedRightSet_iff f g _).mpr (Or.inl ⟨e, rfl⟩)⟩

/-- Underlying edge pair of `embedRightOfLeft`. -/
@[simp]
theorem embedRightOfLeft_val (f g : U ↪ V) (e : EdgePair U) :
    (embedRightOfLeft f g e).1 = mapEdgePair f e := by
  unfold embedRightOfLeft; rfl

/-- Right vertex in `EmbedRightVerts f g` induced by `g` on `e : EdgePair U`. -/
def embedRightOfRight (f g : U ↪ V) (e : EdgePair U) : EmbedRightVerts f g :=
  ⟨mapEdgePair g e, (mem_embedRightSet_iff f g _).mpr (Or.inr ⟨e, rfl⟩)⟩

/-- Underlying edge pair of `embedRightOfRight`. -/
@[simp]
theorem embedRightOfRight_val (f g : U ↪ V) (e : EdgePair U) :
    (embedRightOfRight f g e).1 = mapEdgePair g e := by
  unfold embedRightOfRight; rfl

/-- Auxiliary bipartite simple graph `\mathcal{T}(f, g)` on
`EdgePair U ⊕ EmbedRightVerts f g`. -/
def embedAuxGraph (f g : U ↪ V) : SimpleGraph (EdgePair U ⊕ EmbedRightVerts f g) where
  Adj x y :=
    match x, y with
    | .inl e, .inr e' => e'.1 = mapEdgePair f e ∨ e'.1 = mapEdgePair g e
    | .inr e', .inl e => e'.1 = mapEdgePair f e ∨ e'.1 = mapEdgePair g e
    | _, _ => False
  symm := ⟨by rintro (e₁ | e₁) (e₂ | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (e | e) h <;> exact h⟩

/-- Left-to-right adjacency in `embedAuxGraph f g`. -/
@[simp]
theorem embedAuxGraph_adj_inl_inr (f g : U ↪ V) (e : EdgePair U) (e' : EmbedRightVerts f g) :
    (embedAuxGraph f g).Adj (.inl e) (.inr e') ↔
      e'.1 = mapEdgePair f e ∨ e'.1 = mapEdgePair g e := by
  unfold embedAuxGraph; rfl

/-- Right-to-left adjacency in `embedAuxGraph f g`. -/
@[simp]
theorem embedAuxGraph_adj_inr_inl (f g : U ↪ V) (e' : EmbedRightVerts f g) (e : EdgePair U) :
    (embedAuxGraph f g).Adj (.inr e') (.inl e) ↔
      e'.1 = mapEdgePair f e ∨ e'.1 = mapEdgePair g e := by
  unfold embedAuxGraph; rfl

/-- No edges join two left vertices in `embedAuxGraph f g`. -/
@[simp]
theorem not_embedAuxGraph_adj_inl_inl (f g : U ↪ V) (e₁ e₂ : EdgePair U) :
    ¬ (embedAuxGraph f g).Adj (.inl e₁) (.inl e₂) := by
  unfold embedAuxGraph; exact id

/-- No edges join two right vertices in `embedAuxGraph f g`. -/
@[simp]
theorem not_embedAuxGraph_adj_inr_inr (f g : U ↪ V) (e₁ e₂ : EmbedRightVerts f g) :
    ¬ (embedAuxGraph f g).Adj (.inr e₁) (.inr e₂) := by
  unfold embedAuxGraph; exact id

/-- Decidability of adjacency in `embedAuxGraph f g`. -/
instance instDecidableRelEmbedAuxGraphAdj (f g : U ↪ V) :
    DecidableRel (embedAuxGraph f g).Adj
  | .inl _, .inl _ => decidable_of_iff False (by simp)
  | .inl e, .inr e' => decidable_of_iff _ (embedAuxGraph_adj_inl_inr f g e e').symm
  | .inr e', .inl e => decidable_of_iff _ (embedAuxGraph_adj_inr_inl f g e' e).symm
  | .inr _, .inr _ => decidable_of_iff False (by simp)

/-- Classical decidable equality on connected components of `embedAuxGraph f g`. -/
noncomputable instance instDecidableEqEmbedAuxGraphComp (f g : U ↪ V) :
    DecidableEq (embedAuxGraph f g).ConnectedComponent :=
  Classical.decEq _

/-- `embedAuxGraph f g` is bipartite between left and right vertices. -/
theorem isBipartiteSum_embedAuxGraph (f g : U ↪ V) :
    IsBipartiteSum (embedAuxGraph f g) := by
  rw [isBipartiteSum_iff]
  rintro (e₁ | e₁) (e₂ | e₂) hadj <;> simp at hadj ⊢

private lemma neighborFinset_embedAuxGraph_inl (f g : U ↪ V) (e : EdgePair U) :
    (embedAuxGraph f g).neighborFinset (.inl e) =
      {.inr (embedRightOfLeft f g e), .inr (embedRightOfRight f g e)} := by
  ext w; rw [SimpleGraph.mem_neighborFinset]
  cases w with
  | inl e₂ => simp
  | inr e' =>
    simp only [embedAuxGraph_adj_inl_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
      Subtype.ext_iff, embedRightOfLeft_val, embedRightOfRight_val]

private lemma neighborFinset_embedAuxGraph_inr (f g : U ↪ V) (e' : EmbedRightVerts f g) :
    (embedAuxGraph f g).neighborFinset (.inr e') =
      ((Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair f e = e'.1) ∪
        (Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair g e = e'.1)).map
        ⟨.inl, Sum.inl_injective⟩ := by
  ext w; rw [SimpleGraph.mem_neighborFinset]
  cases w with
  | inl e => simp [eq_comm]
  | inr e₂ => simp

/-- Left vertex `.inl e` has degree `1` in `embedAuxGraph f g` iff `f` and `g` agree on `e`. -/
theorem degree_embedAuxGraph_inl_eq_one_iff (f g : U ↪ V) (e : EdgePair U) :
    (embedAuxGraph f g).degree (.inl e) = 1 ↔ mapEdgePair f e = mapEdgePair g e := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_embedAuxGraph_inl]
  by_cases h : mapEdgePair f e = mapEdgePair g e
  · have heq : embedRightOfLeft f g e = embedRightOfRight f g e := Subtype.ext h
    rw [heq]; simp [h]
  · have hne : (.inr (embedRightOfLeft f g e) : EdgePair U ⊕ EmbedRightVerts f g) ≠
        .inr (embedRightOfRight f g e) := fun hc ↦ h (congrArg Subtype.val (Sum.inr.inj hc))
    rw [Finset.card_pair hne]; simp [h]

/-- Left vertex `.inl e` has degree `2` in `embedAuxGraph f g` iff `f` and `g` differ on `e`. -/
theorem degree_embedAuxGraph_inl_eq_two_iff (f g : U ↪ V) (e : EdgePair U) :
    (embedAuxGraph f g).degree (.inl e) = 2 ↔ mapEdgePair f e ≠ mapEdgePair g e := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_embedAuxGraph_inl]
  by_cases h : mapEdgePair f e = mapEdgePair g e
  · have heq : embedRightOfLeft f g e = embedRightOfRight f g e := Subtype.ext h
    rw [heq]; simp [h]
  · have hne : (.inr (embedRightOfLeft f g e) : EdgePair U ⊕ EmbedRightVerts f g) ≠
        .inr (embedRightOfRight f g e) := fun hc ↦ h (congrArg Subtype.val (Sum.inr.inj hc))
    rw [Finset.card_pair hne]; simp [h]

/-- Every vertex of `embedAuxGraph f g` has degree `1` or `2`. -/
theorem hasDegOneOrTwo_embedAuxGraph (f g : U ↪ V) :
    HasDegOneOrTwo (embedAuxGraph f g) := by
  rw [hasDegOneOrTwo_iff]
  rintro (e | e')
  · by_cases h : mapEdgePair f e = mapEdgePair g e
    · exact Or.inl ((degree_embedAuxGraph_inl_eq_one_iff f g e).mpr h)
    · exact Or.inr ((degree_embedAuxGraph_inl_eq_two_iff f g e).mpr h)
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_embedAuxGraph_inr,
      Finset.card_map]
    let Sf := Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair f e = e'.1
    let Sg := Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair g e = e'.1
    have hSf : Sf.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      mapEdgePair_injective f ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hSg : Sg.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      mapEdgePair_injective g ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hle2 : (Sf ∪ Sg).card ≤ 2 := le_trans (Finset.card_union_le Sf Sg) (by omega)
    have hpos : 1 ≤ (Sf ∪ Sg).card := by
      rcases (mem_embedRightSet_iff f g e'.1).mp e'.2 with ⟨e, he⟩ | ⟨e, he⟩
      · exact Finset.card_pos.mpr ⟨e, Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
      · exact Finset.card_pos.mpr ⟨e, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
    change (Sf ∪ Sg).card = 1 ∨ (Sf ∪ Sg).card = 2
    omega

/-- When `mapEdgePair f e = mapEdgePair g e`, the shared right neighbor also has degree `1`. -/
theorem degree_embedAuxGraph_inr_eq_one_of_mapEdgePair_eq (f g : U ↪ V) {e : EdgePair U}
    (hfg : mapEdgePair f e = mapEdgePair g e) :
    (embedAuxGraph f g).degree (.inr (embedRightOfLeft f g e)) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hn : (embedAuxGraph f g).neighborFinset (.inr (embedRightOfLeft f g e)) = {.inl e} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    cases w with
    | inl e₂ =>
      simp only [embedAuxGraph_adj_inr_inl, embedRightOfLeft_val, Sum.inl.injEq]
      exact ⟨by rintro (h | h); exacts [(mapEdgePair_injective f h).symm,
        (mapEdgePair_injective g (hfg.symm.trans h)).symm], fun h ↦ Or.inl (h ▸ rfl)⟩
    | inr e₂ => simp
  rw [hn, Finset.card_singleton]

private lemma reachable_of_mapEdgePair_eq (f g : U ↪ V) {e : EdgePair U}
    (hfg : mapEdgePair f e = mapEdgePair g e) (w : EdgePair U ⊕ EmbedRightVerts f g) :
    (embedAuxGraph f g).Reachable (.inl e) w ↔
      w = .inl e ∨ w = .inr (embedRightOfLeft f g e) := by
  constructor
  · rintro ⟨q⟩
    have hclosed : ∀ {a b : EdgePair U ⊕ EmbedRightVerts f g},
        (embedAuxGraph f g).Walk a b →
        (a = .inl e ∨ a = .inr (embedRightOfLeft f g e)) →
        (b = .inl e ∨ b = .inr (embedRightOfLeft f g e)) := by
      intro a b w' ha
      induction w' with
      | nil => exact ha
      | @cons x y z hadj _ ih =>
        apply ih
        rcases ha with rfl | rfl
        · cases y with
          | inl _ => simp at hadj
          | inr e' =>
            right; rw [Sum.inr.injEq]; apply Subtype.ext
            rcases (embedAuxGraph_adj_inl_inr f g _ _).mp hadj with h₁ | h₂
            · exact h₁
            · exact h₂.trans hfg.symm
        · cases y with
          | inl e₂ =>
            left; rw [Sum.inl.injEq]
            rcases (embedAuxGraph_adj_inr_inl f g _ _).mp hadj with h₁ | h₂
            · exact (mapEdgePair_injective f h₁).symm
            · exact (mapEdgePair_injective g (hfg.symm.trans h₂)).symm
          | inr _ => simp at hadj
    exact hclosed q (Or.inl rfl)
  · rintro (rfl | rfl)
    · exact Reachable.rfl
    · exact Adj.reachable ((embedAuxGraph_adj_inl_inr f g _ _).mpr (Or.inl rfl))

/-- When `mapEdgePair f e = mapEdgePair g e`, the component of `.inl e` has `leftVerts = {e}` and
`rightVerts = {embedRightOfLeft f g e}`. -/
theorem leftVerts_and_rightVerts_of_mapEdgePair_eq (f g : U ↪ V) {e : EdgePair U}
    (hfg : mapEdgePair f e = mapEdgePair g e) :
    leftVerts (embedAuxGraph f g) ((embedAuxGraph f g).connectedComponentMk (.inl e)) = {e} ∧
      rightVerts (embedAuxGraph f g) ((embedAuxGraph f g).connectedComponentMk (.inl e)) =
        {embedRightOfLeft f g e} := by
  refine ⟨?_, ?_⟩
  · ext e₂
    rw [mem_leftVerts_iff, Finset.mem_singleton, eq_comm, ConnectedComponent.eq,
      reachable_of_mapEdgePair_eq f g hfg]; simp [eq_comm]
  · ext e'
    rw [mem_rightVerts_iff, Finset.mem_singleton, eq_comm, ConnectedComponent.eq,
      reachable_of_mapEdgePair_eq f g hfg]; simp [eq_comm]

/-- Edge agreement `X = Y` on all edges of `embedAuxGraph f g` belonging to component `C`. -/
def agreesOnEmbedComp (f g : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V)
    (C : (embedAuxGraph f g).ConnectedComponent) : Prop :=
  ∀ (e : EdgePair U) (e' : EmbedRightVerts f g),
    (embedAuxGraph f g).connectedComponentMk (.inl e) = C →
    (embedAuxGraph f g).Adj (.inl e) (.inr e') →
      agreesOnEdgePair X Y (e, e'.1)

/-- Unfolding lemma for `agreesOnEmbedComp`. -/
theorem agreesOnEmbedComp_def (f g : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V) :
    agreesOnEmbedComp f g X Y = fun C ↦
      ∀ (e : EdgePair U) (e' : EmbedRightVerts f g),
        (embedAuxGraph f g).connectedComponentMk (.inl e) = C →
        (embedAuxGraph f g).Adj (.inl e) (.inr e') →
          agreesOnEdgePair X Y (e, e'.1) := by
  unfold agreesOnEmbedComp; rfl

/-- Characterization of `agreesOnEmbedComp`. -/
@[simp]
theorem agreesOnEmbedComp_iff (f g : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V)
    (C : (embedAuxGraph f g).ConnectedComponent) :
    agreesOnEmbedComp f g X Y C ↔
      ∀ (e : EdgePair U) (e' : EmbedRightVerts f g),
        (embedAuxGraph f g).connectedComponentMk (.inl e) = C →
        (embedAuxGraph f g).Adj (.inl e) (.inr e') →
          agreesOnEdgePair X Y (e, e'.1) := by
  unfold agreesOnEmbedComp; rfl

/-- Simultaneous embedding by `f` and `g` is equivalent to `agreesOnEmbedComp` on all components. -/
theorem forall_agreesOnEmbedComp_iff (f g : U ↪ V) (X : SimpleGraph U) (Y : SimpleGraph V) :
    (∀ C : (embedAuxGraph f g).ConnectedComponent, agreesOnEmbedComp f g X Y C) ↔
      (isEmbedMap f X Y ∧ isEmbedMap g X Y) := by
  rw [isEmbedMap_and_iff_forall_embedEdgePairs]
  constructor
  · intro h ⟨e, e'⟩ hmem
    rcases (mem_embedEdgePairs_iff f g (e, e')).mp hmem with hfg | hfg <;>
      dsimp at hfg <;> subst hfg
    · exact h _ e (embedRightOfLeft f g e) rfl
        ((embedAuxGraph_adj_inl_inr f g _ _).mpr (Or.inl rfl))
    · exact h _ e (embedRightOfRight f g e) rfl
        ((embedAuxGraph_adj_inl_inr f g _ _).mpr (Or.inr rfl))
  · intro h C e e' _ hadj
    exact h (e, e'.1) ((mem_embedEdgePairs_iff f g (e, e'.1)).mpr
      ((embedAuxGraph_adj_inl_inr f g e e').mp hadj))

end AuxGraph

/-! ### 3. Component classes, component coincidence probability, and second moment -/

section SecondMoment

variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]

private lemma leftCount_embedAuxGraph_le (f g : U ↪ V)
    (C : (embedAuxGraph f g).ConnectedComponent) :
    leftCount (embedAuxGraph f g) C ≤ (Fintype.card U).choose 2 := by
  rw [leftCount_def, ← card_edgePair U, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- Connected components of `embedAuxGraph f g` with `j` left vertices and `k` right vertices. -/
noncomputable def embedCompClass (f g : U ↪ V) (j k : ℕ) :
    Finset (embedAuxGraph f g).ConnectedComponent :=
  Finset.univ.filter fun C ↦
    leftCount (embedAuxGraph f g) C = j ∧ rightCount (embedAuxGraph f g) C = k

/-- Unfolding lemma for `embedCompClass`. -/
theorem embedCompClass_def (f g : U ↪ V) (j k : ℕ) :
    embedCompClass f g j k =
      Finset.univ.filter fun C ↦
        leftCount (embedAuxGraph f g) C = j ∧ rightCount (embedAuxGraph f g) C = k := by
  unfold embedCompClass; rfl

/-- Membership criterion for `embedCompClass`. -/
@[simp]
theorem mem_embedCompClass_iff (f g : U ↪ V) (j k : ℕ)
    (C : (embedAuxGraph f g).ConnectedComponent) :
    C ∈ embedCompClass f g j k ↔
      leftCount (embedAuxGraph f g) C = j ∧ rightCount (embedAuxGraph f g) C = k := by
  unfold embedCompClass; simp

/-- Coincidence probability on a single `(j, k)`-component of `embedAuxGraph f g`. -/
theorem prob_agreesOnEmbedComp_eq [Finite V] (f g : U ↪ V) (p : unitInterval) {j k : ℕ}
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g j k) :
    (pairGraphMeasure U V p halfProb).real
        {z : SimpleGraph U × SimpleGraph V | agreesOnEmbedComp f g z.1 z.2 C} =
      ((p : ℝ) ^ j + (1 - (p : ℝ)) ^ j) * (1 / 2 : ℝ) ^ k := by
  classical
  obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g j k C).mp hC
  have hpos := leftCount_pos_and_rightCount_pos (isBipartiteSum_embedAuxGraph f g)
    (hasDegOneOrTwo_embedAuxGraph f g) C
  obtain ⟨e₀, he₀⟩ : (leftVerts (embedAuxGraph f g) C).Nonempty :=
    Finset.card_pos.mp (by rw [← leftCount_def]; exact hpos.1)
  have he₀C : (embedAuxGraph f g).connectedComponentMk (.inl e₀) = C :=
    (mem_leftVerts_iff _ C e₀).mp he₀
  let Lset : Finset (EdgePair U) := leftVerts (embedAuxGraph f g) C
  let Rset : Finset (EdgePair V) :=
    (rightVerts (embedAuxGraph f g) C).map ⟨Subtype.val, Subtype.val_injective⟩
  let E₁ : Set (SimpleGraph U × SimpleGraph V) :=
    {z | ((∀ e ∈ Lset, e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ (∅ : Finset (EdgePair U)), e.1 ∉ z.1.edgeSet)) ∧
         ((∀ e ∈ Rset, e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ (∅ : Finset (EdgePair V)), e.1 ∉ z.2.edgeSet))}
  let E₀ : Set (SimpleGraph U × SimpleGraph V) :=
    {z | ((∀ e ∈ (∅ : Finset (EdgePair U)), e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ Lset, e.1 ∉ z.1.edgeSet)) ∧
         ((∀ e ∈ (∅ : Finset (EdgePair V)), e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ Rset, e.1 ∉ z.2.edgeSet))}
  have hunion : {z : SimpleGraph U × SimpleGraph V | agreesOnEmbedComp f g z.1 z.2 C} =
      E₁ ∪ E₀ := by
    ext z; rw [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hz
      let P : EdgePair U ⊕ EmbedRightVerts f g → Prop
        | .inl e => e.1 ∈ z.1.edgeSet
        | .inr e' => e'.1.1 ∈ z.2.edgeSet
      have hwalk : ∀ {u v : EdgePair U ⊕ EmbedRightVerts f g},
          (embedAuxGraph f g).connectedComponentMk u = C →
          (embedAuxGraph f g).Walk u v → (P u ↔ P v) := by
        intro u v huC w
        induction w with
        | nil => exact Iff.rfl
        | @cons a b d hadj w' ih =>
          have hbC : (embedAuxGraph f g).connectedComponentMk b = C :=
            huC ▸ (ConnectedComponent.sound hadj.reachable).symm
          have hstep : P a ↔ P b := by
            cases a with
            | inl e =>
              cases b with
              | inl _ => simp at hadj
              | inr e' => exact (agreesOnEmbedComp_iff f g z.1 z.2 C).mp hz e e' huC hadj
            | inr e' =>
              cases b with
              | inl e =>
                exact ((agreesOnEmbedComp_iff f g z.1 z.2 C).mp hz e e' hbC hadj.symm).symm
              | inr _ => simp at hadj
          exact hstep.trans (ih hbC)
      have hconst : ∀ w : EdgePair U ⊕ EmbedRightVerts f g,
          (embedAuxGraph f g).connectedComponentMk w = C → (P w ↔ e₀.1 ∈ z.1.edgeSet) :=
        fun w hwC ↦ (ConnectedComponent.exact (he₀C.trans hwC.symm)).elim fun q ↦
          (hwalk he₀C q).symm
      by_cases h₀ : e₀.1 ∈ z.1.edgeSet
      · left
        refine ⟨⟨fun e he ↦ (hconst (.inl e) ((mem_leftVerts_iff _ C e).mp he)).mpr h₀,
          by simp⟩, ⟨fun v hv ↦ ?_, by simp⟩⟩
        rcases Finset.mem_map.mp hv with ⟨e', he', rfl⟩
        exact (hconst (.inr e') ((mem_rightVerts_iff _ C e').mp he')).mpr h₀
      · right
        refine ⟨⟨by simp,
          fun e he ↦ mt (hconst (.inl e) ((mem_leftVerts_iff _ C e).mp he)).mp h₀⟩,
          ⟨by simp, fun v hv ↦ ?_⟩⟩
        rcases Finset.mem_map.mp hv with ⟨e', he', rfl⟩
        exact mt (hconst (.inr e') ((mem_rightVerts_iff _ C e').mp he')).mp h₀
    · rintro (hz₁ | hz₀) <;> rw [agreesOnEmbedComp_iff] <;> intro e e' heC hadj
      · have he'R : e'.1 ∈ Rset := Finset.mem_map.mpr ⟨e', (mem_rightVerts_iff _ C e').mpr
          (heC ▸ (ConnectedComponent.sound hadj.reachable).symm), rfl⟩
        exact iff_of_true (hz₁.1.1 e ((mem_leftVerts_iff _ C e).mpr heC)) (hz₁.2.1 e'.1 he'R)
      · have he'R : e'.1 ∈ Rset := Finset.mem_map.mpr ⟨e', (mem_rightVerts_iff _ C e').mpr
          (heC ▸ (ConnectedComponent.sound hadj.reachable).symm), rfl⟩
        exact iff_of_false (hz₀.1.2 e ((mem_leftVerts_iff _ C e).mpr heC)) (hz₀.2.2 e'.1 he'R)
  have hdisj : Disjoint E₁ E₀ :=
    Set.disjoint_left.mpr fun z hz₁ hz₀ ↦ hz₀.1.2 e₀ he₀ (hz₁.1.1 e₀ he₀)
  have hLcard : Lset.card = j := by rw [← leftCount_def]; exact hj
  have hRcard : Rset.card = k := by rw [Finset.card_map, ← rightCount_def]; exact hk
  rw [hunion, MeasureTheory.measureReal_union hdisj (Set.toFinite E₀).measurableSet,
    pairGraphMeasure_real_cylinder p halfProb (Finset.disjoint_empty_right Lset)
      (Finset.disjoint_empty_right Rset),
    pairGraphMeasure_real_cylinder p halfProb (Finset.disjoint_empty_left Lset)
      (Finset.disjoint_empty_left Rset),
    hLcard, hRcard, Finset.card_empty, Finset.card_empty, coe_halfProb]
  norm_num; ring

/-- `taujk` form of `prob_agreesOnEmbedComp_eq`. -/
theorem prob_agreesOnEmbedComp_eq_taujk [Finite V] (f g : U ↪ V) (p : unitInterval) {j k : ℕ}
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g j k) :
    (pairGraphMeasure U V p halfProb).real
        {z : SimpleGraph U × SimpleGraph V | agreesOnEmbedComp f g z.1 z.2 C} =
      taujk (p : ℝ) (1 / 2) j k := by
  rw [prob_agreesOnEmbedComp_eq f g p hC, taujk_def]; norm_num; ring

/-- Joint probability that both `f` and `g` embed `G(U, p)` into `G(V, 1/2)`. -/
theorem prob_both_isEmbedMap_eq [Finite V] (f g : U ↪ V) (p : unitInterval) :
    (pairGraphMeasure U V p halfProb).real
        {z : SimpleGraph U × SimpleGraph V | isEmbedMap f z.1 z.2 ∧ isEmbedMap g z.1 z.2} =
      ∏ C : (embedAuxGraph f g).ConnectedComponent,
        taujk (p : ℝ) (1 / 2)
          (leftCount (embedAuxGraph f g) C) (rightCount (embedAuxGraph f g) C) := by
  let ιR : EmbedRightVerts f g ↪ EdgePair V := ⟨Subtype.val, Subtype.val_injective⟩
  have hset :
      {z : SimpleGraph U × SimpleGraph V | isEmbedMap f z.1 z.2 ∧ isEmbedMap g z.1 z.2} =
        {z : SimpleGraph U × SimpleGraph V |
          ∀ (e : EdgePair U) (e' : EmbedRightVerts f g),
            (embedAuxGraph f g).Adj (.inl e) (.inr e') →
              ((Function.Embedding.refl (EdgePair U) e).1 ∈ z.1.edgeSet ↔
                (ιR e').1 ∈ z.2.edgeSet)} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← forall_agreesOnEmbedComp_iff f g z.1 z.2]
    exact ⟨fun h e e' hadj ↦ h _ e e' rfl hadj, fun h C e e' _ hadj ↦ h e e' hadj⟩
  rw [hset, bipartiteEdgeGraph_prob_all_eq (Function.Embedding.refl _) ιR (embedAuxGraph f g)
    (isBipartiteSum_embedAuxGraph f g) p halfProb, coe_halfProb]

/-- Grouped product identity rewriting the component product over `embedCompClass f g j k`. -/
theorem prod_taujk_embedAuxGraph_eq (f g : U ↪ V) (p : ℝ) :
    (∏ C : (embedAuxGraph f g).ConnectedComponent,
        taujk p (1 / 2) (leftCount (embedAuxGraph f g) C) (rightCount (embedAuxGraph f g) C)) =
      ∏ jk ∈ Finset.Icc 1 ((Fintype.card U).choose 2) ×ˢ
          Finset.Icc 1 ((Fintype.card U).choose 2 + 1),
        taujk p (1 / 2) jk.1 jk.2 ^ (embedCompClass f g jk.1 jk.2).card := by
  classical
  have hmaps : ∀ C ∈ (Finset.univ : Finset (embedAuxGraph f g).ConnectedComponent),
      (leftCount (embedAuxGraph f g) C, rightCount (embedAuxGraph f g) C) ∈
        Finset.Icc 1 ((Fintype.card U).choose 2) ×ˢ
          Finset.Icc 1 ((Fintype.card U).choose 2 + 1) := by
    intro C _
    have hpos := leftCount_pos_and_rightCount_pos (isBipartiteSum_embedAuxGraph f g)
      (hasDegOneOrTwo_embedAuxGraph f g) C
    have hLle := leftCount_embedAuxGraph_le f g C
    have hRle : rightCount (embedAuxGraph f g) C ≤ leftCount (embedAuxGraph f g) C + 1 := by
      rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
          (hasDegOneOrTwo_embedAuxGraph f g) C with
        ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;> omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos.1, hLle⟩,
      Finset.mem_Icc.mpr ⟨hpos.2, by omega⟩⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun ⟨j, k⟩ _ ↦ ?_
  have hfib : (Finset.univ.filter fun C : (embedAuxGraph f g).ConnectedComponent ↦
      (leftCount (embedAuxGraph f g) C, rightCount (embedAuxGraph f g) C) = (j, k)) =
      embedCompClass f g j k := by
    ext C; simp [Prod.ext_iff]
  have hcongr : (∏ C ∈ Finset.univ.filter (fun C : (embedAuxGraph f g).ConnectedComponent ↦
        (leftCount (embedAuxGraph f g) C, rightCount (embedAuxGraph f g) C) = (j, k)),
        taujk p (1 / 2) (leftCount (embedAuxGraph f g) C) (rightCount (embedAuxGraph f g) C)) =
      ∏ _C ∈ embedCompClass f g j k, taujk p (1 / 2) j k := by
    rw [hfib]
    refine Finset.prod_congr rfl fun C hC ↦ ?_
    obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g j k C).mp hC
    rw [hj, hk]
  rw [hcongr, Finset.prod_const]

/-- Second moment of `embedCount U V` expressed as a double sum of component products. -/
theorem integral_embedCount_sq_eq_prod_comp [Fintype V] (p : unitInterval) :
    ∫ z, (embedCount U V z : ℝ) ^ 2 ∂(pairGraphMeasure U V p halfProb) =
      ∑ f : U ↪ V, ∑ g : U ↪ V,
        ∏ C : (embedAuxGraph f g).ConnectedComponent,
          taujk (p : ℝ) (1 / 2)
            (leftCount (embedAuxGraph f g) C) (rightCount (embedAuxGraph f g) C) := by
  classical
  let S : (U ↪ V) → Set (SimpleGraph U × SimpleGraph V) := fun f ↦ {z | isEmbedMap f z.1 z.2}
  have hexp : ∀ z : SimpleGraph U × SimpleGraph V,
      (embedCount U V z : ℝ) =
        ∑ f ∈ (Finset.univ : Finset (U ↪ V)),
          (S f).indicator (1 : (SimpleGraph U × SimpleGraph V) → ℝ) z := by
    intro z
    rw [embedCount_eq_sum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : isEmbedMap f z.1 z.2 <;> simp [S, hf]
  simp_rw [hexp]
  rw [integral_sq_sum_indicator_one _ Finset.univ S (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ prob_both_isEmbedMap_eq f g p

/-- Exact second moment of `embedCount U V` grouped over component classes `embedCompClass`. -/
theorem integral_embedCount_sq_eq [Fintype V] (p : unitInterval) :
    ∫ z, (embedCount U V z : ℝ) ^ 2 ∂(pairGraphMeasure U V p halfProb) =
      ∑ f : U ↪ V, ∑ g : U ↪ V,
        ∏ jk ∈ Finset.Icc 1 ((Fintype.card U).choose 2) ×ˢ
            Finset.Icc 1 ((Fintype.card U).choose 2 + 1),
          taujk (p : ℝ) (1 / 2) jk.1 jk.2 ^ (embedCompClass f g jk.1 jk.2).card := by
  rw [integral_embedCount_sq_eq_prod_comp p]
  exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦
    prod_taujk_embedAuxGraph_eq f g (p : ℝ)

end SecondMoment

/-! ### 4. Component size classification and path/cycle trichotomy -/

section ComponentStructure

variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]

/-- Component of `.inl e` lies in `embedCompClass f g 1 1` iff `mapEdgePair f e = mapEdgePair g e`.
-/
theorem connectedComponentMk_mem_embedCompClass_one_one_iff (f g : U ↪ V) (e : EdgePair U) :
    (embedAuxGraph f g).connectedComponentMk (.inl e) ∈ embedCompClass f g 1 1 ↔
      mapEdgePair f e = mapEdgePair g e := by
  rw [mem_embedCompClass_iff]
  constructor
  · rintro ⟨_, hR⟩
    by_contra hne
    have hsub : ({embedRightOfLeft f g e, embedRightOfRight f g e} : Finset (EmbedRightVerts f g))
        ⊆ rightVerts (embedAuxGraph f g) ((embedAuxGraph f g).connectedComponentMk (.inl e)) := by
      intro b hb; rw [mem_rightVerts_iff]
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (ConnectedComponent.sound
          (Adj.reachable ((embedAuxGraph_adj_inl_inr f g _ _).mpr (Or.inl rfl)))).symm
      · rw [Finset.mem_singleton.mp hb']
        exact (ConnectedComponent.sound
          (Adj.reachable ((embedAuxGraph_adj_inl_inr f g _ _).mpr (Or.inr rfl)))).symm
    have hpair : embedRightOfLeft f g e ≠ embedRightOfRight f g e :=
      fun hc ↦ hne (congrArg Subtype.val hc)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hpair, ← rightCount_def, hR] at hcard; omega
  · intro hfg
    obtain ⟨hL, hR⟩ := leftVerts_and_rightVerts_of_mapEdgePair_eq f g hfg
    rw [leftCount_def, rightCount_def, hL, hR, Finset.card_singleton, Finset.card_singleton]
    exact ⟨rfl, rfl⟩

/-- No connected component of `embedAuxGraph f g` has `leftCount = rightCount + 1`. -/
theorem leftCount_ne_rightCount_add_one_embedAuxGraph (f g : U ↪ V)
    (C : (embedAuxGraph f g).ConnectedComponent) :
    leftCount (embedAuxGraph f g) C ≠ rightCount (embedAuxGraph f g) C + 1 := by
  intro hbad
  rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
      (hasDegOneOrTwo_embedAuxGraph f g) C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, hrl, _⟩
  · omega
  · omega
  · obtain ⟨e, he⟩ : ((leftVerts (embedAuxGraph f g) C).filter
        fun e ↦ (embedAuxGraph f g).degree (.inl e) = 1).Nonempty :=
      Finset.card_pos.mp (by rw [← leftDegOneCount_def]; omega)
    obtain ⟨heC, hdeg⟩ := Finset.mem_filter.mp he
    have hfg := (degree_embedAuxGraph_inl_eq_one_iff f g e).mp hdeg
    have hCeq : (embedAuxGraph f g).connectedComponentMk (.inl e) = C :=
      (mem_leftVerts_iff _ _ _).mp heC
    obtain ⟨hL, hR⟩ := (mem_embedCompClass_iff f g 1 1 C).mp
      (hCeq ▸ (connectedComponentMk_mem_embedCompClass_one_one_iff f g e).mpr hfg)
    omega
  · omega

/-- If `C` has `leftCount = rightCount` and `¬ isAllDegTwo`, then `C ∈ embedCompClass f g 1 1`. -/
theorem mem_embedCompClass_one_one_of_eq_of_not_isAllDegTwo (f g : U ↪ V)
    {C : (embedAuxGraph f g).ConnectedComponent}
    (heq : leftCount (embedAuxGraph f g) C = rightCount (embedAuxGraph f g) C)
    (hnot : ¬ isAllDegTwo (embedAuxGraph f g) C) :
    C ∈ embedCompClass f g 1 1 := by
  rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
      (hasDegOneOrTwo_embedAuxGraph f g) C with
    ⟨_, _, _, _, hall⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩
  · exact absurd hall hnot
  · obtain ⟨e, he⟩ : ((leftVerts (embedAuxGraph f g) C).filter
        fun e ↦ (embedAuxGraph f g).degree (.inl e) = 1).Nonempty :=
      Finset.card_pos.mp (by rw [← leftDegOneCount_def]; omega)
    obtain ⟨heC, hdeg⟩ := Finset.mem_filter.mp he
    have hfg := (degree_embedAuxGraph_inl_eq_one_iff f g e).mp hdeg
    have hCeq : (embedAuxGraph f g).connectedComponentMk (.inl e) = C :=
      (mem_leftVerts_iff _ _ _).mp heC
    exact hCeq ▸ (connectedComponentMk_mem_embedCompClass_one_one_iff f g e).mpr hfg
  · omega
  · omega

private lemma not_isAllDegTwo_of_mem_embedCompClass_one_one (f g : U ↪ V)
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g 1 1) :
    ¬ isAllDegTwo (embedAuxGraph f g) C := by
  obtain ⟨hj, _⟩ := (mem_embedCompClass_iff f g 1 1 C).mp hC
  intro hall
  rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
      (hasDegOneOrTwo_embedAuxGraph f g) C with
    ⟨_, _, _, h2le, _⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
  · omega
  · exact hnot hall
  · exact hnot hall
  · exact hnot hall

/-- Forward component-size classification: if `embedCompClass f g j k` is nonempty, then
`1 ≤ j` and either `k = j` or `k = j + 1`. -/
theorem embedCompClass_nonempty_imp (f g : U ↪ V) {j k : ℕ}
    (hne : (embedCompClass f g j k).Nonempty) :
    1 ≤ j ∧ (k = j ∨ k = j + 1) := by
  obtain ⟨C, hC⟩ := hne
  obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g j k C).mp hC
  have hpos := (leftCount_pos_and_rightCount_pos (isBipartiteSum_embedAuxGraph f g)
    (hasDegOneOrTwo_embedAuxGraph f g) C).1
  have hne_add := leftCount_ne_rightCount_add_one_embedAuxGraph f g C
  rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
      (hasDegOneOrTwo_embedAuxGraph f g) C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact absurd hlr hne_add
  · exact ⟨by omega, Or.inr (by omega)⟩

/-- Every `(1, 1)`-component of `embedAuxGraph f g` is a spanning path (single edge). -/
theorem isComponentPath_of_mem_embedCompClass_one_one (f g : U ↪ V)
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g 1 1) :
    IsComponentPath (embedAuxGraph f g) C :=
  isComponentPath_of_not_isAllDegTwo (isBipartiteSum_embedAuxGraph f g)
    (hasDegOneOrTwo_embedAuxGraph f g) (not_isAllDegTwo_of_mem_embedCompClass_one_one f g hC)

/-- Any `(j, j)`-component with `¬ isAllDegTwo` must have `j = 1`. -/
theorem eq_one_of_mem_embedCompClass_diag_of_not_isAllDegTwo (f g : U ↪ V) {j : ℕ}
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g j j)
    (hnot : ¬ isAllDegTwo (embedAuxGraph f g) C) :
    j = 1 := by
  obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g j j C).mp hC
  have h11 := mem_embedCompClass_one_one_of_eq_of_not_isAllDegTwo f g (hj.trans hk.symm) hnot
  obtain ⟨h1, _⟩ := (mem_embedCompClass_iff f g 1 1 C).mp h11
  omega

/-- Every `(j, j + 1)`-component of `embedAuxGraph f g` is a spanning path (zigzag component). -/
theorem isComponentPath_of_mem_embedCompClass_succ (f g : U ↪ V) {j : ℕ}
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g j (j + 1)) :
    IsComponentPath (embedAuxGraph f g) C := by
  obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g j (j + 1) C).mp hC
  exact isComponentPath_of_count_diff_one (isBipartiteSum_embedAuxGraph f g)
    (hasDegOneOrTwo_embedAuxGraph f g) (Or.inr (by omega))

/-- Every `(j, j)`-component with `2 ≤ j` is all-degree-`2` and a spanning cycle. -/
theorem isAllDegTwo_and_isComponentCycle_of_mem_embedCompClass_diag (f g : U ↪ V) {j : ℕ}
    {C : (embedAuxGraph f g).ConnectedComponent} (hC : C ∈ embedCompClass f g j j) (hj : 2 ≤ j) :
    isAllDegTwo (embedAuxGraph f g) C ∧ IsComponentCycle (embedAuxGraph f g) C := by
  have hall : isAllDegTwo (embedAuxGraph f g) C := by
    by_contra hnot
    have := eq_one_of_mem_embedCompClass_diag_of_not_isAllDegTwo f g hC hnot
    omega
  exact ⟨hall, isComponentCycle_of_isAllDegTwo (isBipartiteSum_embedAuxGraph f g)
    (hasDegOneOrTwo_embedAuxGraph f g) hall⟩

/-- Three-way structural trichotomy of connected components of `embedAuxGraph f g`:
every component is either a `(1, 1)` single-edge path, a `(j, j + 1)` zigzag path (`j ≥ 1`), or a
`(j, j)` cycle (`j ≥ 2`). -/
theorem embedAuxGraph_component_trichotomy (f g : U ↪ V)
    (C : (embedAuxGraph f g).ConnectedComponent) :
    (C ∈ embedCompClass f g 1 1 ∧ IsComponentPath (embedAuxGraph f g) C) ∨
      (∃ j : ℕ, 1 ≤ j ∧ C ∈ embedCompClass f g j (j + 1) ∧
        IsComponentPath (embedAuxGraph f g) C) ∨
      (∃ j : ℕ, 2 ≤ j ∧ C ∈ embedCompClass f g j j ∧
        isAllDegTwo (embedAuxGraph f g) C ∧ IsComponentCycle (embedAuxGraph f g) C) := by
  set j := leftCount (embedAuxGraph f g) C
  set k := rightCount (embedAuxGraph f g) C
  have hmem : C ∈ embedCompClass f g j k := (mem_embedCompClass_iff f g j k C).mpr ⟨rfl, rfl⟩
  rcases embedCompClass_nonempty_imp f g ⟨C, hmem⟩ with ⟨hj1, hkj | hkj⟩
  · rw [hkj] at hmem
    by_cases hj2 : 2 ≤ j
    · obtain ⟨hall, hcyc⟩ :=
        isAllDegTwo_and_isComponentCycle_of_mem_embedCompClass_diag f g hmem hj2
      exact Or.inr (Or.inr ⟨j, hj2, hmem, hall, hcyc⟩)
    · have hjeq : j = 1 := by omega
      rw [hjeq] at hmem
      exact Or.inl ⟨hmem, isComponentPath_of_mem_embedCompClass_one_one f g hmem⟩
  · rw [hkj] at hmem
    exact Or.inr (Or.inl ⟨j, hj1, hmem, isComponentPath_of_mem_embedCompClass_succ f g hmem⟩)

end ComponentStructure

/-! ### 5. Component-class cardinality identities and bounds -/

private lemma mapEdgePair_val {U V : Type*} (f : U ↪ V) (e : EdgePair U) :
    (mapEdgePair f e).1 = Sym2.map f e.1 := rfl

private lemma inter_card_le_card_domain {U V : Type*} [Fintype U] [DecidableEq V]
    (f g : U ↪ V) :
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ Fintype.card U := by
  calc
    (Finset.univ.image f ∩ Finset.univ.image g).card ≤ (Finset.univ.image f).card :=
      Finset.card_le_card Finset.inter_subset_left
    _ = Fintype.card U := by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]

private lemma cast_choose_two (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ m =>
    rw [Nat.choose_two_right, add_tsub_cancel_right]
    have hdvd : 2 ∣ (m + 1) * m := by
      rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    rw [Nat.cast_div hdvd (by norm_num)]; push_cast; ring

section ComponentBounds

variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]

private lemma univ_eq_biUnion_embedCompClass (f g : U ↪ V) :
    (Finset.univ : Finset (embedAuxGraph f g).ConnectedComponent) =
      (Finset.Icc 1 ((Fintype.card U).choose 2)).biUnion
        (fun j ↦ embedCompClass f g j j ∪ embedCompClass f g j (j + 1)) := by
  ext C
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union,
    mem_embedCompClass_iff, true_iff]
  set j := leftCount (embedAuxGraph f g) C
  set k := rightCount (embedAuxGraph f g) C
  have hmem : C ∈ embedCompClass f g j k := (mem_embedCompClass_iff f g j k C).mpr ⟨rfl, rfl⟩
  have hjle : j ≤ (Fintype.card U).choose 2 := leftCount_embedAuxGraph_le f g C
  obtain ⟨hj1, hkj | hkj⟩ := embedCompClass_nonempty_imp f g ⟨C, hmem⟩
  · exact ⟨j, ⟨hj1, hjle⟩, Or.inl ⟨rfl, hkj⟩⟩
  · exact ⟨j, ⟨hj1, hjle⟩, Or.inr ⟨rfl, hkj⟩⟩

private lemma pairwiseDisjoint_embedCompClass_union (f g : U ↪ V) :
    (↑(Finset.Icc 1 ((Fintype.card U).choose 2)) : Set ℕ).PairwiseDisjoint
      (fun j ↦ embedCompClass f g j j ∪ embedCompClass f g j (j + 1)) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro C h₁ h₂
  have hj₁ : leftCount (embedAuxGraph f g) C = j₁ := by
    rcases Finset.mem_union.mp h₁ with h | h <;> exact ((mem_embedCompClass_iff _ _ _ _ C).mp h).1
  have hj₂ : leftCount (embedAuxGraph f g) C = j₂ := by
    rcases Finset.mem_union.mp h₂ with h | h <;> exact ((mem_embedCompClass_iff _ _ _ _ C).mp h).1
  exact hne (hj₁.symm.trans hj₂)

private lemma pairwiseDisjoint_embedCompClass_diag (f g : U ↪ V) :
    (↑(Finset.Icc 2 ((Fintype.card U).choose 2)) : Set ℕ).PairwiseDisjoint
      (fun j ↦ embedCompClass f g j j) := by
  intro j₁ hj₁ j₂ hj₂ hne
  have hj₁' : j₁ ∈ Finset.Icc 1 ((Fintype.card U).choose 2) :=
    Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hj₁).1], (Finset.mem_Icc.mp hj₁).2⟩
  have hj₂' : j₂ ∈ Finset.Icc 1 ((Fintype.card U).choose 2) :=
    Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hj₂).1], (Finset.mem_Icc.mp hj₂).2⟩
  exact (pairwiseDisjoint_embedCompClass_union f g hj₁' hj₂' hne).mono
    Finset.subset_union_left Finset.subset_union_left

private lemma disjoint_embedCompClass_diag_succ (f g : U ↪ V) (j : ℕ) :
    Disjoint (embedCompClass f g j j) (embedCompClass f g j (j + 1)) := by
  rw [Finset.disjoint_left]; intro C h₁ h₂
  have hk₁ := ((mem_embedCompClass_iff f g j j C).mp h₁).2
  have hk₂ := ((mem_embedCompClass_iff f g j (j + 1) C).mp h₂).2
  omega

/-- Total number of connected components of `embedAuxGraph f g` decomposed by `j`. -/
theorem card_embedComponents_eq (f g : U ↪ V) :
    Fintype.card (embedAuxGraph f g).ConnectedComponent =
      ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
        ((embedCompClass f g j j).card + (embedCompClass f g j (j + 1)).card) := by
  rw [← Finset.card_univ, univ_eq_biUnion_embedCompClass f g,
    Finset.card_biUnion (pairwiseDisjoint_embedCompClass_union f g)]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.card_union_of_disjoint (disjoint_embedCompClass_diag_succ f g j)

/-- Weighted sum of left vertex counts over component classes equals `Fintype.card (EdgePair U)`. -/
theorem sum_left_embedCompClass_eq_card_edgePair (f g : U ↪ V) :
    ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
        (j * (embedCompClass f g j j).card + j * (embedCompClass f g j (j + 1)).card) =
      Fintype.card (EdgePair U) := by
  rw [← sum_leftCount_eq_card (embedAuxGraph f g), univ_eq_biUnion_embedCompClass f g,
    Finset.sum_biUnion (pairwiseDisjoint_embedCompClass_union f g)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_union (disjoint_embedCompClass_diag_succ f g j)]
  have h1 : ∑ C ∈ embedCompClass f g j j, leftCount (embedAuxGraph f g) C =
      j * (embedCompClass f g j j).card := by
    rw [Finset.sum_congr rfl (fun C hC ↦ ((mem_embedCompClass_iff f g j j C).mp hC).1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ C ∈ embedCompClass f g j (j + 1), leftCount (embedAuxGraph f g) C =
      j * (embedCompClass f g j (j + 1)).card := by
    rw [Finset.sum_congr rfl (fun C hC ↦ ((mem_embedCompClass_iff f g j (j + 1) C).mp hC).1),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2]

/-- Weighted sum of left vertex counts over component classes equals `(Fintype.card U).choose 2`. -/
theorem sum_left_embedCompClass_eq (f g : U ↪ V) :
    ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
        (j * (embedCompClass f g j j).card + j * (embedCompClass f g j (j + 1)).card) =
      (Fintype.card U).choose 2 := by
  rw [sum_left_embedCompClass_eq_card_edgePair, card_edgePair U]

/-- The number of connected components of `embedAuxGraph f g` is at most
`(Fintype.card U).choose 2`. -/
theorem card_embedComponents_le_choose_two (f g : U ↪ V) :
    Fintype.card (embedAuxGraph f g).ConnectedComponent ≤ (Fintype.card U).choose 2 :=
  calc
    Fintype.card (embedAuxGraph f g).ConnectedComponent
        = ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
            ((embedCompClass f g j j).card + (embedCompClass f g j (j + 1)).card) :=
      card_embedComponents_eq f g
    _ ≤ ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
          (j * (embedCompClass f g j j).card + j * (embedCompClass f g j (j + 1)).card) :=
      Finset.sum_le_sum fun _ hj ↦
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hj).1)
          (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hj).1)
    _ = (Fintype.card U).choose 2 := sum_left_embedCompClass_eq f g

/-- Image of `EdgePair U` under `mapEdgePair f` equals `pairFinset (Finset.univ.image f)`. -/
theorem image_mapEdgePair_eq_pairFinset [Fintype V] (f : U ↪ V) :
    (Finset.univ : Finset (EdgePair U)).image (mapEdgePair f) =
      pairFinset (Finset.univ.image f) := by
  ext ⟨e', he'⟩
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨e, _, hmap⟩
    rw [mem_pairFinset]; intro v hv
    have hv' : v ∈ (mapEdgePair f e).1 := by rwa [hmap]
    rcases Sym2.mem_map.mp hv' with ⟨u, _, rfl⟩
    exact Finset.mem_image_of_mem f (Finset.mem_univ u)
  · intro hmem
    rw [mem_pairFinset] at hmem
    induction e' using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := by simpa using he'
    rcases Finset.mem_image.mp (hmem x (by simp)) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp (hmem y (by simp)) with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg f h)
    exact Finset.mem_image.mpr ⟨mkEdgePair huv, Finset.mem_univ _,
      by rw [mapEdgePair_mk]; rfl⟩

/-- Intersection of `f`- and `g`-pushed edge pairs equals `pairFinset` of `f(U) ∩ g(U)`. -/
theorem image_mapEdgePair_inter_eq_pairFinset [Fintype V] (f g : U ↪ V) :
    (Finset.univ : Finset (EdgePair U)).image (mapEdgePair f) ∩
        (Finset.univ : Finset (EdgePair U)).image (mapEdgePair g) =
      pairFinset (Finset.univ.image f ∩ Finset.univ.image g) := by
  rw [image_mapEdgePair_eq_pairFinset f, image_mapEdgePair_eq_pairFinset g, pairFinset_inter]

private lemma card_image_mapEdgePair_inter (f g : U ↪ V) :
    ((Finset.univ : Finset (EdgePair U)).image (mapEdgePair f) ∩
        (Finset.univ : Finset (EdgePair U)).image (mapEdgePair g)).card =
      (Finset.univ.image f ∩ Finset.univ.image g).card.choose 2 := by
  let V' : Finset V := Finset.univ.image f ∪ Finset.univ.image g
  let ι : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let f' : U ↪ V' := ⟨fun u ↦ ⟨f u, Finset.mem_union_left _
    (Finset.mem_image_of_mem f (Finset.mem_univ u))⟩,
    fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩
  let g' : U ↪ V' := ⟨fun u ↦ ⟨g u, Finset.mem_union_right _
    (Finset.mem_image_of_mem g (Finset.mem_univ u))⟩,
    fun _ _ h ↦ g.injective (congrArg Subtype.val h)⟩
  have hcomp_f : mapEdgePair f = mapEdgePair ι ∘ mapEdgePair f' := by
    funext ⟨e, _⟩; apply Subtype.ext; induction e using Sym2.ind with | _ u v => rfl
  have hcomp_g : mapEdgePair g = mapEdgePair ι ∘ mapEdgePair g' := by
    funext ⟨e, _⟩; apply Subtype.ext; induction e using Sym2.ind with | _ u v => rfl
  have himg_inter :
      (Finset.univ : Finset (EdgePair U)).image (mapEdgePair f) ∩
        (Finset.univ : Finset (EdgePair U)).image (mapEdgePair g) =
      ((Finset.univ : Finset (EdgePair U)).image (mapEdgePair f') ∩
        (Finset.univ : Finset (EdgePair U)).image (mapEdgePair g')).image (mapEdgePair ι) := by
    rw [hcomp_f, hcomp_g, ← Finset.image_image, ← Finset.image_image,
      Finset.image_inter _ _ (mapEdgePair_injective ι)]
  have hv_inter : (Finset.univ.image f' ∩ Finset.univ.image g').image ι =
      Finset.univ.image f ∩ Finset.univ.image g := by
    rw [Finset.image_inter _ _ ι.injective, Finset.image_image, Finset.image_image]; rfl
  rw [himg_inter, Finset.card_image_of_injective _ (mapEdgePair_injective ι),
    image_mapEdgePair_inter_eq_pairFinset f' g', card_pairFinset, ← hv_inter,
    Finset.card_image_of_injective _ ι.injective]

/-- Cardinality of `EmbedRightVerts f g` when `|f(U) ∩ g(U)| = r`. -/
theorem card_embedRightVerts_eq (f g : U ↪ V) {r : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r) :
    Fintype.card (EmbedRightVerts f g) = 2 * (Fintype.card U).choose 2 - r.choose 2 := by
  rw [Fintype.card_coe, embedRightSet_def]
  let A := (Finset.univ : Finset (EdgePair U)).image (mapEdgePair f)
  let B := (Finset.univ : Finset (EdgePair U)).image (mapEdgePair g)
  have hA : A.card = (Fintype.card U).choose 2 := by
    rw [Finset.card_image_of_injective _ (mapEdgePair_injective f), Finset.card_univ,
      card_edgePair U]
  have hB : B.card = (Fintype.card U).choose 2 := by
    rw [Finset.card_image_of_injective _ (mapEdgePair_injective g), Finset.card_univ,
      card_edgePair U]
  have hAB : (A ∩ B).card = r.choose 2 := by rw [card_image_mapEdgePair_inter f g, hr]
  have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hunion := Finset.card_union_add_card_inter A B
  change (A ∪ B).card = _
  omega

/-- Weighted sum of right vertex counts over component classes when `|f(U) ∩ g(U)| = r`. -/
theorem sum_right_embedCompClass_eq (f g : U ↪ V) {r : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r) :
    ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
        (j * (embedCompClass f g j j).card + (j + 1) * (embedCompClass f g j (j + 1)).card) =
      2 * (Fintype.card U).choose 2 - r.choose 2 := by
  rw [← card_embedRightVerts_eq f g hr, ← sum_rightCount_eq_card (embedAuxGraph f g),
    univ_eq_biUnion_embedCompClass f g,
    Finset.sum_biUnion (pairwiseDisjoint_embedCompClass_union f g)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_union (disjoint_embedCompClass_diag_succ f g j)]
  have h1 : ∑ C ∈ embedCompClass f g j j, rightCount (embedAuxGraph f g) C =
      j * (embedCompClass f g j j).card := by
    rw [Finset.sum_congr rfl (fun C hC ↦ ((mem_embedCompClass_iff f g j j C).mp hC).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ C ∈ embedCompClass f g j (j + 1), rightCount (embedAuxGraph f g) C =
      (j + 1) * (embedCompClass f g j (j + 1)).card := by
    rw [Finset.sum_congr rfl (fun C hC ↦ ((mem_embedCompClass_iff f g j (j + 1) C).mp hC).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2]

/-- Total number of `(j, j + 1)` zigzag components summed over `j`. -/
theorem sum_embedCompClass_succ_eq (f g : U ↪ V) {r : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r) :
    ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2), (embedCompClass f g j (j + 1)).card =
      (Fintype.card U).choose 2 - r.choose 2 := by
  have hL := sum_left_embedCompClass_eq f g
  have hR := sum_right_embedCompClass_eq f g hr
  have hsplit : ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
      (j * (embedCompClass f g j j).card + (j + 1) * (embedCompClass f g j (j + 1)).card) =
      (∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
        (j * (embedCompClass f g j j).card + j * (embedCompClass f g j (j + 1)).card)) +
      ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2), (embedCompClass f g j (j + 1)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hchoose_le : r.choose 2 ≤ (Fintype.card U).choose 2 :=
    Nat.choose_le_choose 2 (hr ▸ inter_card_le_card_domain f g)
  rw [hsplit, hL] at hR
  omega

/-- Cardinality of the union of all `(j, j + 1)` zigzag component classes. -/
theorem card_biUnion_embedZigzag_eq (f g : U ↪ V) {r : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r) :
    ((Finset.Icc 1 ((Fintype.card U).choose 2)).biUnion
        fun j ↦ embedCompClass f g j (j + 1)).card =
      (Fintype.card U).choose 2 - r.choose 2 := by
  have hdisj : (↑(Finset.Icc 1 ((Fintype.card U).choose 2)) : Set ℕ).PairwiseDisjoint
      (fun j ↦ embedCompClass f g j (j + 1)) := fun j₁ hj₁ j₂ hj₂ hne ↦
    (pairwiseDisjoint_embedCompClass_union f g hj₁ hj₂ hne).mono
      Finset.subset_union_right Finset.subset_union_right
  rw [Finset.card_biUnion hdisj, sum_embedCompClass_succ_eq f g hr]

/-- Number of `(1, 1)`-components equals the number of edge pairs on which `f` and `g` agree. -/
theorem card_embedCompClass_one_one_eq (f g : U ↪ V) :
    (embedCompClass f g 1 1).card =
      (Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair f e = mapEdgePair g e).card := by
  symm
  refine Finset.card_bij
    (fun e _ ↦ (embedAuxGraph f g).connectedComponentMk (.inl e)) ?_ ?_ ?_
  · intro e he
    exact (connectedComponentMk_mem_embedCompClass_one_one_iff f g e).mpr
      (Finset.mem_filter.mp he).2
  · intro e₁ he₁ e₂ _ heq
    have hL := (leftVerts_and_rightVerts_of_mapEdgePair_eq f g (Finset.mem_filter.mp he₁).2).1
    have hmem : e₂ ∈ leftVerts (embedAuxGraph f g)
        ((embedAuxGraph f g).connectedComponentMk (.inl e₁)) :=
      (mem_leftVerts_iff _ _ e₂).mpr heq.symm
    rw [hL, Finset.mem_singleton] at hmem; exact hmem.symm
  · intro C hC
    obtain ⟨hj, _⟩ := (mem_embedCompClass_iff f g 1 1 C).mp hC
    obtain ⟨e, he⟩ : (leftVerts (embedAuxGraph f g) C).Nonempty :=
      Finset.card_pos.mp (by rw [← leftCount_def]; omega)
    have heC : (embedAuxGraph f g).connectedComponentMk (.inl e) = C :=
      (mem_leftVerts_iff _ C e).mp he
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (connectedComponentMk_mem_embedCompClass_one_one_iff f g e).mp (heC ▸ hC)⟩, heC⟩

/-- Natural-number lower and upper bounds on `(embedCompClass f g 1 1).card` in terms of
`r = |f(U) ∩ g(U)|` and `l = #{u ∈ U : f u = g u}`. -/
theorem card_embedCompClass_one_one_bounds (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    l ≤ r ∧ 2 * l.choose 2 ≤ 2 * (embedCompClass f g 1 1).card ∧
      2 * (embedCompClass f g 1 1).card ≤ 2 * l.choose 2 + (r - l) := by
  let L : Finset U := Finset.univ.filter fun u : U ↦ f u = g u
  let I : Finset V := Finset.univ.image f ∩ Finset.univ.image g
  have hLsub : L.image f ⊆ I := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ u),
      (Finset.mem_filter.mp hu).2 ▸ Finset.mem_image_of_mem g (Finset.mem_univ u)⟩
  have hLf_card : (L.image f).card = l := by
    rw [Finset.card_image_of_injective L f.injective]; exact hl
  have hlr : l ≤ r := by rw [← hLf_card, ← hr]; exact Finset.card_le_card hLsub
  set Eeq : Finset (EdgePair U) :=
    Finset.univ.filter fun e : EdgePair U ↦ mapEdgePair f e = mapEdgePair g e
  have hpair_sub : pairFinset L ⊆ Eeq := by
    intro ⟨e, he⟩ hmem; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    induction e using Sym2.ind with | _ u v =>
    have huL : f u = g u := (Finset.mem_filter.mp ((mem_pairFinset.mp hmem) u (by simp))).2
    have hvL : f v = g v := (Finset.mem_filter.mp ((mem_pairFinset.mp hmem) v (by simp))).2
    rw [mapEdgePair_val, mapEdgePair_val, Sym2.map_mk, Sym2.map_mk, huL, hvL]
  set Sswap : Finset (EdgePair U) := Eeq \ pairFinset L
  let W : Finset V := I \ L.image f
  have hWcard : W.card = r - l := by rw [Finset.card_sdiff_of_subset hLsub, hr, hLf_card]
  let fib : EdgePair U → Finset V := fun e ↦ W.filter fun w ↦ w ∈ (mapEdgePair f e).1
  have hswap_prop : ∀ e ∈ Sswap,
      (fib e).card = 2 ∧ ∀ w ∈ fib e, ∃ a : U, f a = w ∧ (mapEdgePair f e).1 = s(f a, g a) := by
    rintro ⟨e, he⟩ hS
    obtain ⟨heEq, heNot⟩ := Finset.mem_sdiff.mp hS
    have hfg : mapEdgePair f ⟨e, he⟩ = mapEdgePair g ⟨e, he⟩ := (Finset.mem_filter.mp heEq).2
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using he
    have hs : s(f u, f v) = s(g u, g v) := by
      simpa [mapEdgePair_val, Sym2.map_mk] using congrArg Subtype.val hfg
    rcases Sym2.eq_iff.mp hs with ⟨hfu, hfv⟩ | ⟨hfugv, hfvgu⟩
    · exfalso; apply heNot; rw [mem_pairFinset]; intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
    · have hfuW : f u ∈ W := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ u),
           hfugv ▸ Finset.mem_image_of_mem g (Finset.mem_univ v)⟩, fun hvL ↦ ?_⟩
        rcases Finset.mem_image.mp hvL with ⟨u', hu', hu'eq⟩
        obtain rfl := f.injective hu'eq
        exact huv (g.injective ((Finset.mem_filter.mp hu').2.symm.trans hfugv))
      have hfvW : f v ∈ W := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem f (Finset.mem_univ v),
           hfvgu ▸ Finset.mem_image_of_mem g (Finset.mem_univ u)⟩, fun hvL ↦ ?_⟩
        rcases Finset.mem_image.mp hvL with ⟨v', hv', hv'eq⟩
        obtain rfl := f.injective hv'eq
        exact huv (g.injective (hfvgu.symm.trans (Finset.mem_filter.mp hv').2))
      have hfib_eq : fib ⟨s(u, v), he⟩ = {f u, f v} := by
        ext w
        simp only [fib, Finset.mem_filter, mapEdgePair_val, Sym2.map_mk, Sym2.mem_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> simp [hfuW, hfvW]⟩
      refine ⟨by rw [hfib_eq, Finset.card_pair (f.injective.ne huv)], fun w hw ↦ ?_⟩
      rw [hfib_eq, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨u, rfl, by simp [mapEdgePair_val, Sym2.map_mk, hfvgu]⟩
      · exact ⟨v, rfl, by simp [mapEdgePair_val, Sym2.map_mk, hfugv, Sym2.eq_swap]⟩
  have hdisj : (↑Sswap : Set (EdgePair U)).PairwiseDisjoint fib := by
    intro e₁ he₁ e₂ he₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
    obtain ⟨a₁, ha₁, hs₁⟩ := (hswap_prop e₁ he₁).2 w hw₁
    obtain ⟨a₂, ha₂, hs₂⟩ := (hswap_prop e₂ he₂).2 w hw₂
    obtain rfl : a₁ = a₂ := f.injective (ha₁.trans ha₂.symm)
    exact hne (mapEdgePair_injective f (Subtype.ext (hs₁.trans hs₂.symm)))
  have hswap_bound : 2 * Sswap.card ≤ r - l := by
    have hsum : 2 * Sswap.card = (Sswap.biUnion fib).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun e he ↦ (hswap_prop e he).1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum, ← hWcard]
    exact Finset.card_le_card fun w hw ↦ by
      rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwe⟩
      exact (Finset.mem_filter.mp hwe).1
  have hpart : Sswap.card + l.choose 2 = Eeq.card := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hpair_sub
    rwa [card_pairFinset, hl] at hsdiff
  have hcard_eq : (embedCompClass f g 1 1).card = Eeq.card := card_embedCompClass_one_one_eq f g
  rw [hcard_eq]
  exact ⟨hlr, by omega, by omega⟩

/-- Real-valued bounds on `(embedCompClass f g 1 1).card`. -/
theorem card_embedCompClass_one_one_real_bounds (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    (l.choose 2 : ℝ) ≤ ((embedCompClass f g 1 1).card : ℝ) ∧
      ((embedCompClass f g 1 1).card : ℝ) ≤ (l.choose 2 : ℝ) + ((r : ℝ) - (l : ℝ)) / 2 := by
  obtain ⟨hlr, hlow, hhigh⟩ := card_embedCompClass_one_one_bounds f g hr hl
  have hlowR : (2 : ℝ) * (l.choose 2 : ℝ) ≤ 2 * ((embedCompClass f g 1 1).card : ℝ) := by
    exact_mod_cast hlow
  have hhighR : (2 : ℝ) * ((embedCompClass f g 1 1).card : ℝ) ≤
      2 * (l.choose 2 : ℝ) + (((r - l : ℕ) : ℝ)) := by
    exact_mod_cast hhigh
  rw [Nat.cast_sub hlr] at hhighR
  exact ⟨by linarith, by linarith⟩

private lemma filter_isAllDegTwo_embedAuxGraph_eq (f g : U ↪ V) :
    (Finset.univ.filter fun C : (embedAuxGraph f g).ConnectedComponent ↦
        isAllDegTwo (embedAuxGraph f g) C) =
      (Finset.Icc 2 ((Fintype.card U).choose 2)).biUnion fun j ↦ embedCompClass f g j j := by
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
    mem_embedCompClass_iff]
  constructor
  · intro hall
    rcases component_degOne_and_counts_cases (isBipartiteSum_embedAuxGraph f g)
        (hasDegOneOrTwo_embedAuxGraph f g) C with
      ⟨_, _, hlr, h2le, _⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩
    · exact ⟨leftCount (embedAuxGraph f g) C, ⟨h2le, leftCount_embedAuxGraph_le f g C⟩,
        rfl, hlr.symm⟩
    · exact absurd hall hnot
    · exact absurd hall hnot
    · exact absurd hall hnot
  · rintro ⟨j, ⟨hj2, _⟩, hj, hk⟩
    exact (isAllDegTwo_and_isComponentCycle_of_mem_embedCompClass_diag f g
      ((mem_embedCompClass_iff f g j j C).mpr ⟨hj, hk⟩) hj2).1

/-- Twice the number of cycle components `(j, j)` with `j ≥ 2` is at most
`r.choose 2 - l.choose 2`. -/
theorem sum_embedCycles_le (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    2 * ∑ j ∈ Finset.Icc 2 ((Fintype.card U).choose 2), (embedCompClass f g j j).card ≤
      r.choose 2 - l.choose 2 := by
  have hdeg2 := two_mul_card_allDegTwo_le_card_right_sub_degOne
    (isBipartiteSum_embedAuxGraph f g) (hasDegOneOrTwo_embedAuxGraph f g)
  have hdeg1R := card_degOne_right_eq_sum_cases
    (isBipartiteSum_embedAuxGraph f g) (hasDegOneOrTwo_embedAuxGraph f g)
  have hC11_eq : (Finset.univ.filter fun C : (embedAuxGraph f g).ConnectedComponent ↦
      leftCount (embedAuxGraph f g) C = rightCount (embedAuxGraph f g) C ∧
        ¬ isAllDegTwo (embedAuxGraph f g) C) = embedCompClass f g 1 1 := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨heq, hnot⟩ ↦ mem_embedCompClass_one_one_of_eq_of_not_isAllDegTwo f g heq hnot,
      fun hC ↦ ?_⟩
    obtain ⟨hj, hk⟩ := (mem_embedCompClass_iff f g 1 1 C).mp hC
    exact ⟨hj.trans hk.symm, not_isAllDegTwo_of_mem_embedCompClass_one_one f g hC⟩
  have hZig_eq : (Finset.univ.filter fun C : (embedAuxGraph f g).ConnectedComponent ↦
      rightCount (embedAuxGraph f g) C = leftCount (embedAuxGraph f g) C + 1) =
      (Finset.Icc 1 ((Fintype.card U).choose 2)).biUnion
        fun j ↦ embedCompClass f g j (j + 1) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      mem_embedCompClass_iff]
    refine ⟨fun hrl ↦ ⟨leftCount (embedAuxGraph f g) C,
      ⟨(leftCount_pos_and_rightCount_pos (isBipartiteSum_embedAuxGraph f g)
        (hasDegOneOrTwo_embedAuxGraph f g) C).1, leftCount_embedAuxGraph_le f g C⟩, rfl, hrl⟩, ?_⟩
    rintro ⟨j, _, hj, hk⟩; omega
  rw [filter_isAllDegTwo_embedAuxGraph_eq f g,
    Finset.card_biUnion (pairwiseDisjoint_embedCompClass_diag f g),
    card_embedRightVerts_eq f g hr, hdeg1R, hC11_eq, hZig_eq,
    card_biUnion_embedZigzag_eq f g hr] at hdeg2
  have hchoose_le : r.choose 2 ≤ (Fintype.card U).choose 2 :=
    Nat.choose_le_choose 2 (hr ▸ inter_card_le_card_domain f g)
  obtain ⟨_, hlow11, _⟩ := card_embedCompClass_one_one_bounds f g hr hl
  omega

/-- BiUnion form of the upper bound on cycle components `(j, j)` with `j ≥ 2`. -/
theorem card_biUnion_embedCycles_le (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    2 * ((Finset.Icc 2 ((Fintype.card U).choose 2)).biUnion
        fun j ↦ embedCompClass f g j j).card ≤
      r.choose 2 - l.choose 2 := by
  rw [Finset.card_biUnion (pairwiseDisjoint_embedCompClass_diag f g)]
  exact sum_embedCycles_le f g hr hl

/-- Real-valued biUnion upper bound on cycle components `(j, j)` with `j ≥ 2`. -/
theorem card_biUnion_embedCycles_real_le (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    (((Finset.Icc 2 ((Fintype.card U).choose 2)).biUnion
        fun j ↦ embedCompClass f g j j).card : ℝ) ≤
      ((r.choose 2 : ℝ) - (l.choose 2 : ℝ)) / 2 := by
  obtain ⟨hlr, _, _⟩ := card_embedCompClass_one_one_bounds f g hr hl
  have hnat : (2 : ℝ) * (((Finset.Icc 2 ((Fintype.card U).choose 2)).biUnion
      fun j ↦ embedCompClass f g j j).card : ℝ) ≤ ((r.choose 2 - l.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast card_biUnion_embedCycles_le f g hr hl
  rw [Nat.cast_sub (Nat.choose_le_choose 2 hlr)] at hnat
  linarith

private lemma sum_embedCompClass_diag_split (f g : U ↪ V) :
    ∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2), (embedCompClass f g j j).card =
      (embedCompClass f g 1 1).card +
        ∑ j ∈ Finset.Icc 2 ((Fintype.card U).choose 2), (embedCompClass f g j j).card := by
  by_cases hM : 1 ≤ (Fintype.card U).choose 2
  · have hins : Finset.Icc 1 ((Fintype.card U).choose 2) =
        insert 1 (Finset.Icc 2 ((Fintype.card U).choose 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
  · have hM0 : (Fintype.card U).choose 2 = 0 := by omega
    have hempty : embedCompClass f g 1 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
      obtain ⟨hj, _⟩ := (mem_embedCompClass_iff f g 1 1 C).mp hC
      have hjle := leftCount_embedAuxGraph_le f g C
      omega
    rw [hM0, hempty]; simp

/-- When `f(U) ∩ g(U)` is empty (`r = 0`), `embedAuxGraph f g` has `(Fintype.card U).choose 2`
connected components. -/
theorem card_embedComponents_eq_of_inter_eq_zero (f g : U ↪ V)
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = 0) :
    Fintype.card (embedAuxGraph f g).ConnectedComponent = (Fintype.card U).choose 2 := by
  set l := (Finset.univ.filter fun u : U ↦ f u = g u).card
  obtain ⟨hl0, _, hhigh11⟩ := card_embedCompClass_one_one_bounds f g hr (rfl : _ = l)
  have hl_eq : l = 0 := by omega
  have h11 : (embedCompClass f g 1 1).card = 0 := by
    rw [hl_eq] at hhigh11
    simp only [Nat.choose_zero_succ, Nat.sub_self, mul_zero, add_zero] at hhigh11
    omega
  have hcyc := sum_embedCycles_le f g hr
    (show (Finset.univ.filter fun u : U ↦ f u = g u).card = 0 from hl_eq)
  simp only [Nat.choose_zero_succ, Nat.sub_zero] at hcyc
  have hzig := sum_embedCompClass_succ_eq f g hr
  simp only [Nat.choose_zero_succ, Nat.sub_zero] at hzig
  rw [card_embedComponents_eq f g, Finset.sum_add_distrib, sum_embedCompClass_diag_split f g,
    h11, hzig]
  omega

/-- Lower bound `((r - l) * (r - 3)) / 4 ≤ \binom{|U|}{2} - |\mathcal{C}(f, g)|` for any pair of
injections `f, g : U ↪ V` with `|f(U) ∩ g(U)| = r` and `#{u ∈ U : f u = g u} = l`. -/
theorem sub_card_embedComponents_ge (f g : U ↪ V) {r l : ℕ}
    (hr : (Finset.univ.image f ∩ Finset.univ.image g).card = r)
    (hl : (Finset.univ.filter fun u : U ↦ f u = g u).card = l) :
    (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 3)) / 4 ≤
      ((Fintype.card U).choose 2 : ℝ) -
        (Fintype.card (embedAuxGraph f g).ConnectedComponent : ℝ) := by
  obtain ⟨hlr, _, _⟩ := card_embedCompClass_one_one_bounds f g hr hl
  have h11 := (card_embedCompClass_one_one_real_bounds f g hr hl).2
  have hcyc : ((∑ j ∈ Finset.Icc 2 ((Fintype.card U).choose 2),
      (embedCompClass f g j j).card : ℕ) : ℝ) ≤ ((r.choose 2 : ℝ) - (l.choose 2 : ℝ)) / 2 := by
    rw [← Finset.card_biUnion (pairwiseDisjoint_embedCompClass_diag f g)]
    exact card_biUnion_embedCycles_real_le f g hr hl
  have hchoose_le : r.choose 2 ≤ (Fintype.card U).choose 2 :=
    Nat.choose_le_choose 2 (hr ▸ inter_card_le_card_domain f g)
  have hzig : ((∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
      (embedCompClass f g j (j + 1)).card : ℕ) : ℝ) =
      ((Fintype.card U).choose 2 : ℝ) - (r.choose 2 : ℝ) := by
    rw [sum_embedCompClass_succ_eq f g hr, Nat.cast_sub hchoose_le]
  have hnat : Fintype.card (embedAuxGraph f g).ConnectedComponent =
      (embedCompClass f g 1 1).card +
        (∑ j ∈ Finset.Icc 2 ((Fintype.card U).choose 2), (embedCompClass f g j j).card) +
        (∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
          (embedCompClass f g j (j + 1)).card) := by
    rw [card_embedComponents_eq f g, Finset.sum_add_distrib, sum_embedCompClass_diag_split f g,
      add_assoc]
  have htot : (Fintype.card (embedAuxGraph f g).ConnectedComponent : ℝ) =
      ((embedCompClass f g 1 1).card : ℝ) +
        ((∑ j ∈ Finset.Icc 2 ((Fintype.card U).choose 2), (embedCompClass f g j j).card : ℕ) : ℝ) +
        ((∑ j ∈ Finset.Icc 1 ((Fintype.card U).choose 2),
          (embedCompClass f g j (j + 1)).card : ℕ) : ℝ) := by exact_mod_cast hnat
  have hrl_nn : 0 ≤ (r : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlr)
  have hl_nn : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  rw [htot, hzig, cast_choose_two r]
  rw [cast_choose_two l] at h11
  rw [cast_choose_two r, cast_choose_two l] at hcyc
  nlinarith

end ComponentBounds

end Papers.arxiv_2410_00214
