module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Abrishami, Marcin Briański, Jadwiga
   Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak, "Excluding a
   Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth", arXiv:2405.04617,
   https://arxiv.org/abs/2405.04617, DOI: https://doi.org/10.1137/24m1659960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_04617.Preliminaries
public import Papers.arxiv_2405_04617.RamseyLemmas

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Excluding a Biclique in Graphs of Bounded Induced Matching Treewidth

This module formalizes under standard Lean axioms the structural upper bound on tree-independence
number for induced-biclique-free graphs of bounded induced matching treewidth, the hereditary
functional-equivalence classification, the treewidth and $\chi$-boundedness consequences, the
open-problem reductions, and a non-chordal joint non-vacuity witness from `arXiv:2405.04617`:

1. **Ramsey thresholds and light/heavy vertices**: `lightThreshold`
   ($\mathsf{C}(\mu, t) = \mathsf{N}(\mathsf{M}(\mu, t), t, \mathsf{M}(\mu, t))$),
   `bicliqueTreeAlphaBound`
   ($\mathsf{K}(\mu, t) = 2 \cdot \mathsf{M}(\mu, t) + \mu \cdot \mathsf{C}(\mu, t)$), and
   `IsLightVertex` / `IsHeavyVertex` ($\alpha(G[N_G(v)]) < \mathsf{C}(\mu, t)$ vs.\ $\ge$).
2. **Bag interaction bounds relative to a maximum independent set**:
   `indepNum_bag_diff_maxIndepSet_lt` ($\alpha(G[\beta(x) \setminus S]) < \mathsf{M}(\mu, t)$),
   `indepNum_openNeighborhood_bag_inter_light_lt`
   ($\alpha(G[N_G(\beta(x) \cap S_\ell)]) < \mu \cdot \mathsf{C}(\mu, t)$), and
   `ncard_bag_inter_heavy_lt` ($|\beta(x) \cap S_h| < \mathsf{M}(\mu, t)$).
3. **Leaf-modified tree decomposition and $\alpha(\mathcal{T}')$ bound**: `leafModifiedTree`,
   `leafModifiedBag`, `isTreeDecomposition_leafModified`, and `decompIndepNum_leafModified_lt`.
4. **Main biclique theorem and hereditary functional equivalence**:
   `treeAlpha_lt_bicliqueTreeAlphaBound`, `exists_bound_treeAlpha_lt_of_bicliqueFree`, and
   `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff` (plus balanced and unrestricted variants).
5. **Treewidth consequences, open-problem reductions, and non-vacuity witness**:
   `hasTreewidthLe_of_treeAlpha_cliqueNum`,
   `isPolynomiallyChiBoundedClass_of_hasBoundedTreeAlphaClass`,
   `isChiBoundedClass_of_hasBoundedTreeAlphaClass`,
   `exists_treewidth_bound_of_not_completeBipartite_isContained`,
   `bicliqueFreeBoundedParamBoundsTreeAlpha_iff_treeMu`,
   `bicliqueFreeBoundedParamBoundsTreeMu_of_tObstructionFree`, and
   `cycleGraph_five_bicliqueFree_witness` on $C_5$.

## Main declarations

* Thresholds & vertex classes: `lightThreshold`, `bicliqueTreeAlphaBound`, `IsLightVertex`,
  `IsHeavyVertex`.
* Five structural claims: `indepNum_bag_diff_maxIndepSet_lt`,
  `indepNum_openNeighborhood_bag_inter_light_lt`, `ncard_bag_inter_heavy_lt`,
  `leafModifiedTree`, `leafModifiedBag`, `isTreeDecomposition_leafModified`,
  `decompIndepNum_leafModified_lt`.
* Main theorem & corollary: `treeAlpha_lt_bicliqueTreeAlphaBound`,
  `exists_bound_treeAlpha_lt_of_bicliqueFree`,
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff`,
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_not_forall`,
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_exists_not_mem`.
* Treewidth & open-problem implications: `hasTreewidthLe_of_treeAlpha_cliqueNum`,
  `isPolynomiallyChiBoundedClass_of_hasBoundedTreeAlphaClass`,
  `isChiBoundedClass_of_hasBoundedTreeAlphaClass`,
  `exists_treewidth_bound_of_not_completeBipartite_isContained`,
  `BicliqueFreeBoundedParamBoundsTreeAlpha`, `BicliqueFreeBoundedParamBoundsTreeMu`,
  `TObstructionFreeParamBoundsTreeMu`, `bicliqueFreeBoundedParamBoundsTreeAlpha_iff_treeMu`,
  `bicliqueFreeBoundedParamBoundsTreeMu_of_tObstructionFree`.
* Intended-domain witness: `cycleGraph_five_bicliqueFree_witness`.

## Source correspondence

Corresponds to `arXiv:2405.04617`:
* `bicliques.tex` lines 8–11, 31–32 — `lightThreshold`, `bicliqueTreeAlphaBound`, `IsLightVertex`,
  `IsHeavyVertex`.
* `bicliques.tex` lines 16–29 —
  `indepNum_bag_diff_maxIndepSet_lt`.
* `bicliques.tex` lines 35–50 —
  `indepNum_openNeighborhood_bag_inter_light_lt`.
* `bicliques.tex` lines 52–69 — `ncard_bag_inter_heavy_lt`.
* `bicliques.tex` lines 72–107 — `leafModifiedTree`, `leafModifiedBag`,
  `isTree_leafModifiedTree`, `isTreeDecomposition_leafModified`.
* `bicliques.tex` lines 109–127 — `decompIndepNum_leafModified_lt`.
* `intro.tex` lines 36–40 and `bicliques.tex` line 128 —
  `treeAlpha_lt_bicliqueTreeAlphaBound`, `exists_bound_treeAlpha_lt_of_bicliqueFree`.
* `intro.tex` lines 45–48 —
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff`,
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_not_forall`,
  `areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_exists_not_mem`.
* `intro.tex` lines 50–60 and `open.tex` lines 40–41 —
  `hasTreewidthLe_of_treeAlpha_cliqueNum`,
  `isPolynomiallyChiBoundedClass_of_hasBoundedTreeAlphaClass`,
  `isChiBoundedClass_of_hasBoundedTreeAlphaClass`,
  `exists_treewidth_bound_of_not_completeBipartite_isContained`.
* `open.tex` lines 8–36 — `BicliqueFreeBoundedParamBoundsTreeAlpha`,
  `BicliqueFreeBoundedParamBoundsTreeMu`, `TObstructionFreeParamBoundsTreeMu`,
  `bicliqueFreeBoundedParamBoundsTreeAlpha_iff_treeMu`,
  `bicliqueFreeBoundedParamBoundsTreeMu_of_tObstructionFree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04617

open scoped SimpleGraph

universe u

/-! ### 1. Thresholds $\mathsf{C}(\mu, t)$ and $\mathsf{K}(\mu, t)$ and Light/Heavy Vertices -/

section Thresholds

/-- The Ramsey threshold
$\mathsf{C}(\mu, t) = \mathsf{N}(\mathsf{M}(\mu, t), t, \mathsf{M}(\mu, t))$ separating light and
heavy vertices by the independence number of their open neighborhoods. -/
noncomputable def lightThreshold (μ t : ℕ) : ℕ :=
  indepSetExtractionBound (inducedMatchingRamseyBound μ t) t (inducedMatchingRamseyBound μ t)

/-- Definitional expansion of `lightThreshold`. -/
lemma lightThreshold_def (μ t : ℕ) :
    lightThreshold μ t =
      indepSetExtractionBound (inducedMatchingRamseyBound μ t) t
        (inducedMatchingRamseyBound μ t) := rfl

/-- For `1 ≤ t`, `1 ≤ lightThreshold μ t`. -/
theorem lightThreshold_pos {μ t : ℕ} (ht : 1 ≤ t) : 1 ≤ lightThreshold μ t := by
  rw [lightThreshold_def]
  exact indepSetExtractionBound_pos (inducedMatchingRamseyBound_pos ht) ht
    (inducedMatchingRamseyBound_pos ht)

/-- For `1 ≤ μ` and `1 ≤ t`, `2 ≤ lightThreshold μ t`. -/
theorem two_le_lightThreshold {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t) : 2 ≤ lightThreshold μ t := by
  rw [lightThreshold_def]
  have hM : 2 ≤ inducedMatchingRamseyBound μ t := two_le_inducedMatchingRamseyBound hμ ht
  exact two_le_indepSetExtractionBound ht (by nlinarith)

/-- The upper bound $\mathsf{K}(\mu, t) = 2 \cdot \mathsf{M}(\mu, t) + \mu \cdot \mathsf{C}(\mu, t)$
on the tree-independence number of induced-$K_{t,t}$-free graphs of induced matching treewidth at
most `μ`. -/
noncomputable def bicliqueTreeAlphaBound (μ t : ℕ) : ℕ :=
  2 * inducedMatchingRamseyBound μ t + μ * lightThreshold μ t

/-- Definitional expansion of `bicliqueTreeAlphaBound`. -/
lemma bicliqueTreeAlphaBound_def (μ t : ℕ) :
    bicliqueTreeAlphaBound μ t = 2 * inducedMatchingRamseyBound μ t + μ * lightThreshold μ t := rfl

/-- For `1 ≤ t`, `1 ≤ bicliqueTreeAlphaBound μ t`. -/
theorem bicliqueTreeAlphaBound_pos {μ t : ℕ} (ht : 1 ≤ t) : 1 ≤ bicliqueTreeAlphaBound μ t := by
  rw [bicliqueTreeAlphaBound_def]
  have hM := inducedMatchingRamseyBound_pos (s := μ) ht
  omega

/-- For `1 ≤ μ`, `lightThreshold μ t ≤ bicliqueTreeAlphaBound μ t`. -/
theorem lightThreshold_le_bicliqueTreeAlphaBound {μ t : ℕ} (hμ : 1 ≤ μ) :
    lightThreshold μ t ≤ bicliqueTreeAlphaBound μ t := by
  rw [bicliqueTreeAlphaBound_def]
  calc lightThreshold μ t = 1 * lightThreshold μ t := (one_mul _).symm
    _ ≤ μ * lightThreshold μ t := Nat.mul_le_mul_right _ hμ
    _ ≤ 2 * inducedMatchingRamseyBound μ t + μ * lightThreshold μ t := Nat.le_add_left _ _

/-- A vertex `v` of a simple graph `G` is *light* at parameters `(μ, t)` if the independence
number of its open neighborhood `G.neighborSet v` is strictly less than `lightThreshold μ t`. -/
def IsLightVertex {V : Type*} (G : SimpleGraph V) (μ t : ℕ) (v : V) : Prop :=
  (G.induce (G.neighborSet v)).indepNum < lightThreshold μ t
/-- Definitional expansion of `IsLightVertex`. -/
lemma isLightVertex_def {V : Type*} (G : SimpleGraph V) (μ t : ℕ) (v : V) :
    IsLightVertex G μ t v = ((G.induce (G.neighborSet v)).indepNum < lightThreshold μ t) := rfl
/-- Logical characterization of `IsLightVertex`. -/
@[simp, grind =]
lemma isLightVertex_iff {V : Type*} {G : SimpleGraph V} {μ t : ℕ} {v : V} :
    IsLightVertex G μ t v ↔ (G.induce (G.neighborSet v)).indepNum < lightThreshold μ t := Iff.rfl

/-- A vertex `v` of a simple graph `G` is *heavy* at parameters `(μ, t)` if the independence
number of its open neighborhood `G.neighborSet v` is at least `lightThreshold μ t`. -/
def IsHeavyVertex {V : Type*} (G : SimpleGraph V) (μ t : ℕ) (v : V) : Prop :=
  lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum
/-- Definitional expansion of `IsHeavyVertex`. -/
lemma isHeavyVertex_def {V : Type*} (G : SimpleGraph V) (μ t : ℕ) (v : V) :
    IsHeavyVertex G μ t v = (lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum) := rfl
/-- Logical characterization of `IsHeavyVertex`. -/
@[simp, grind =]
lemma isHeavyVertex_iff {V : Type*} {G : SimpleGraph V} {μ t : ℕ} {v : V} :
    IsHeavyVertex G μ t v ↔ lightThreshold μ t ≤ (G.induce (G.neighborSet v)).indepNum := Iff.rfl

/-- A vertex is heavy if and only if it is not light. -/
lemma not_isLightVertex_iff_isHeavyVertex {V : Type*} {G : SimpleGraph V} {μ t : ℕ}
    {v : V} : ¬ IsLightVertex G μ t v ↔ IsHeavyVertex G μ t v := by
  rw [isLightVertex_iff, isHeavyVertex_iff, not_lt]

end Thresholds

/-! ### 2. Bag Interaction Bounds Relative to a Maximum Independent Set -/

section BagInteractionClaims

private lemma exists_subset_isIndepSet_ncard_eq_indepNum {V : Type*}
    (G : SimpleGraph V) (X : Set V) :
    ∃ I : Set V, I ⊆ X ∧ G.IsIndepSet I ∧ I.ncard = (G.induce X).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce X).exists_isNIndepSet_indepNum
  refine ⟨Subtype.val '' (s : Set X), Subtype.coe_image_subset X _, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hs.isIndepSet ha hb (fun h ↦ hne (congrArg Subtype.val h))
  · rw [Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset, hs.card_eq]

private lemma ncard_le_indepNum_induce_of_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {I X : Set V} (hsub : I ⊆ X) (hind : G.IsIndepSet I) :
    I.ncard ≤ (G.induce X).indepNum := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let s : Finset X := Finset.univ.filter fun x ↦ x.1 ∈ I
  have hs_ind : (G.induce X).IsIndepSet (s : Set X) := fun a ha b hb hne ↦
    hind (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Subtype.coe_ne_coe.mpr hne)
  have hcard : s.card = I.ncard := by
    have himg : Subtype.val '' (s : Set X) = I := by
      ext v
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ (Finset.mem_filter.mp hx).2,
        fun hv ↦ ⟨⟨v, hsub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]
  exact hcard ▸ hs_ind.card_le_indepNum

/-- Given a bag family `β : I_idx → Set V` of a finite induced-$K_{t,t}$-free graph `G` with
`decompMatchingWidth G β ≤ μ` and a maximum independent set `S` of `G` (`S.ncard = G.indepNum`),
every bag `β x` satisfies `(G.induce (β x \ S)).indepNum < inducedMatchingRamseyBound μ t`. -/
theorem indepNum_bag_diff_maxIndepSet_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {I_idx : Type*} {β : I_idx → Set V} {μ t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hmu : decompMatchingWidth G β ≤ μ) {S : Set V}
    (hS_indep : G.IsIndepSet S) (hS_max : S.ncard = G.indepNum) (x : I_idx) :
    (G.induce (β x \ S)).indepNum < inducedMatchingRamseyBound μ t := by
  classical
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ :=
    exists_subset_isIndepSet_ncard_eq_indepNum G (β x \ S)
  rw [← hI_card]
  by_contra! hge
  have hdisj : Disjoint S I := Set.disjoint_left.mpr fun _ hvS hvI ↦ (hI_sub hvI).2 hvS
  let H := G.induce (S ∪ I)
  have hbip : H.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if u.1 ∈ S then (0 : Fin 2) else 1)
      fun {u v} hadj ↦ ?_⟩
    change G.Adj u.1 v.1 at hadj
    rcases u.2 with huS | huI <;> rcases v.2 with hvS | hvI
    · exact False.elim (hS_indep huS hvS (G.ne_of_adj hadj) hadj)
    · have hv_notS : v.1 ∉ S := (hI_sub hvI).2; simp [huS, hv_notS]
    · have hu_notS : u.1 ∉ S := (hI_sub huI).2; simp [hu_notS, hvS]
    · exact False.elim (hI_indep huI hvI (G.ne_of_adj hadj) hadj)
  have hH_indep : H.indepNum = S.ncard := le_antisymm
    (hS_max ▸ (SimpleGraph.Embedding.induce (S ∪ I)).indepNum_le)
    (ncard_le_indepNum_induce_of_subset (X := S ∪ I) Set.subset_union_left hS_indep)
  have hH_match : H.matchingNumber = I.ncard := by
    rw [matchingNumber_eq_natCard_sub_indepNum_of_isBipartite hbip, Nat.card_coe_set_eq,
      Set.ncard_union_eq hdisj (Set.toFinite S) (Set.toFinite I), hH_indep,
      Nat.add_sub_cancel_left]
  obtain ⟨M₀, hM₀, hM₀_card⟩ :=
    exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree hbip (hfree.induce (S ∪ I))
      (hH_match.symm ▸ hge)
  let ι : H ↪g G := SimpleGraph.Embedding.induce (S ∪ I)
  let M : Set (Sym2 V) := Sym2.map ι '' M₀
  have hM : G.IsInducedMatching M := hM₀.of_embedding ι
  have hM_card : M.ncard = μ + 1 := by
    rw [Set.ncard_image_of_injective M₀ (Sym2.map.injective ι.injective), hM₀_card]
  have htouch : Touches M (β x) := touches_iff.mpr fun _ ⟨e, he, h_eq⟩ ↦ by
    subst h_eq
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u.1 v.1 := hM₀.subset_edgeSet he
    rcases u.2 with huS | huI
    · rcases v.2 with hvS | hvI
      · exact False.elim (hS_indep huS hvS (G.ne_of_adj huv) huv)
      · exact ⟨v.1, (hI_sub hvI).1, Sym2.mem_mk_right _ _⟩
    · exact ⟨u.1, (hI_sub huI).1, Sym2.mem_mk_left _ _⟩
  have hle := (ncard_le_decompMatchingWidth_of_touches hM x htouch).trans hmu
  omega

/-- Given `1 ≤ μ`, `1 ≤ t`, a bag family `β : I_idx → Set V` of a finite graph `G` with
`decompMatchingWidth G β ≤ μ`, and an independent set `S_ℓ` of light vertices at `(μ, t)`, every
bag `β x` satisfies
`(G.induce (openNeighborhood G (β x ∩ S_ℓ))).indepNum < μ * lightThreshold μ t`. -/
theorem indepNum_openNeighborhood_bag_inter_light_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {I_idx : Type*} {β : I_idx → Set V} {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    {S_ℓ : Set V} (hS_indep : G.IsIndepSet S_ℓ)
    (hS_light : ∀ s ∈ S_ℓ, IsLightVertex G μ t s)
    (hmu : decompMatchingWidth G β ≤ μ) (x : I_idx) :
    (G.induce (openNeighborhood G (β x ∩ S_ℓ))).indepNum < μ * lightThreshold μ t := by
  classical
  set Sx : Set V := β x ∩ S_ℓ
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ :=
    exists_subset_isIndepSet_ncard_eq_indepNum G (openNeighborhood G Sx)
  rw [← hI_card]
  have hI_cov₀ : I ⊆ ⋃ s ∈ Sx, G.neighborSet s :=
    hI_sub.trans (openNeighborhood_subset_biUnion_neighborSet G Sx)
  obtain ⟨U, hU_sub, hU_cov, hU_card_eq⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ U : Set V, U ⊆ Sx ∧ (I ⊆ ⋃ s ∈ U, G.neighborSet s) ∧ U.ncard = k})
    ⟨Sx.ncard, Sx, Set.Subset.refl Sx, hI_cov₀, rfl⟩
  have hU_min : ∀ U' : Set V, U' ⊆ Sx → (I ⊆ ⋃ s ∈ U', G.neighborSet s) → U.ncard ≤ U'.ncard :=
    fun U' hU'_sub hU'_cov ↦ hU_card_eq ▸ Nat.sInf_le ⟨U', hU'_sub, hU'_cov, rfl⟩
  have hpriv : ∀ s : U, ∃ v ∈ I, G.Adj s.1 v ∧ ∀ u : U, u ≠ s → ¬ G.Adj u.1 v := fun s ↦ by
    have hcard_lt : (U \ {s.1}).ncard < U.ncard :=
      Set.ncard_sdiff_singleton_lt_of_mem s.2 (Set.toFinite U)
    have hnot_cov : ¬ (I ⊆ ⋃ u ∈ U \ {s.1}, G.neighborSet u) := fun hcov' ↦
      hcard_lt.not_ge (hU_min (U \ {s.1}) (Set.sdiff_subset.trans hU_sub) hcov')
    obtain ⟨v, hvI, hv_not⟩ := Set.not_subset.mp hnot_cov
    obtain ⟨u₀, hu₀U, hadj₀⟩ := Set.mem_iUnion₂.mp (hU_cov hvI)
    have hu₀_eq : u₀ = s.1 := by_contra fun hne ↦
      hv_not (Set.mem_iUnion₂.mpr ⟨u₀, ⟨hu₀U, hne⟩, hadj₀⟩)
    exact ⟨v, hvI, hu₀_eq ▸ hadj₀, fun u hne hadj_u ↦
      hv_not (Set.mem_iUnion₂.mpr ⟨u.1, ⟨u.2, fun h ↦ hne (Subtype.ext h)⟩, hadj_u⟩)⟩
  let vOf : U → V := fun s ↦ Classical.choose (hpriv s)
  have hv_mem : ∀ s : U, vOf s ∈ I := fun s ↦ (Classical.choose_spec (hpriv s)).1
  have hv_adj : ∀ s : U, G.Adj s.1 (vOf s) := fun s ↦ (Classical.choose_spec (hpriv s)).2.1
  have hv_priv : ∀ (s u : U), u ≠ s → ¬ G.Adj u.1 (vOf s) :=
    fun s u hne ↦ (Classical.choose_spec (hpriv s)).2.2 u hne
  have hdisj_UI : ∀ (u s : U), u.1 ≠ vOf s := fun u s heq ↦
    Set.disjoint_left.mp (disjoint_openNeighborhood_self G Sx)
      (hI_sub (hv_mem s)) (heq ▸ hU_sub u.2)
  have hv_inj : Function.Injective vOf := fun s₁ s₂ heq ↦
    by_contra fun hne ↦ hv_priv s₂ s₁ hne (heq ▸ hv_adj s₁)
  have hU_indep : G.IsIndepSet U := hS_indep.mono (hU_sub.trans Set.inter_subset_right)
  let edgeOf : U → Sym2 V := fun s ↦ s(s.1, vOf s)
  have hedge_inj : Function.Injective edgeOf := fun s₁ s₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [Subtype.ext h1, False.elim (hdisj_UI s₁ s₂ h1)]
  have hM : G.IsInducedMatching (Set.range edgeOf) := by
    rw [SimpleGraph.isInducedMatching_iff]
    refine ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ hv_adj s, ?_⟩
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne a ha b hb
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg edgeOf h)
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
    · exact ⟨Subtype.coe_ne_coe.mpr hs_ne, hU_indep s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hs_ne)⟩
    · exact ⟨hdisj_UI s₁ s₂, hv_priv s₂ s₁ hs_ne⟩
    · exact ⟨(hdisj_UI s₂ s₁).symm, fun hadj ↦ hv_priv s₁ s₂ hs_ne.symm hadj.symm⟩
    · exact ⟨hv_inj.ne hs_ne, hI_indep (hv_mem s₁) (hv_mem s₂) (hv_inj.ne hs_ne)⟩
  have htouch : Touches (Set.range edgeOf) (β x) :=
    touches_iff.mpr fun _ ⟨s, hs⟩ ↦ hs ▸ ⟨s.1, (hU_sub s.2).1, Sym2.mem_mk_left _ _⟩
  have hU_le_mu : U.ncard ≤ μ := by
    have hcard_M : (Set.range edgeOf).ncard = U.ncard := by
      rw [Set.ncard_range_of_injective hedge_inj, Nat.card_coe_set_eq]
    exact hcard_M ▸ (ncard_le_decompMatchingWidth_of_touches hM x htouch).trans hmu
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · have hI_empty : I = ∅ := Set.subset_empty_iff.mp (by simpa using hU_cov)
    rw [hI_empty, Set.ncard_empty]
    exact Nat.mul_pos hμ (lightThreshold_pos ht)
  · let Uf : Finset V := (Set.toFinite U).toFinset
    have hUf_ne : Uf.Nonempty := (Set.Finite.toFinset_nonempty (Set.toFinite U)).mpr hU_ne
    let If : Finset V := (Set.toFinite I).toFinset
    let partF : V → Finset V := fun s ↦ (Set.toFinite (I ∩ G.neighborSet s)).toFinset
    have hIf_sub : If ⊆ Uf.biUnion partF := fun w hw ↦ by
      have hwI : w ∈ I := (Set.Finite.mem_toFinset (Set.toFinite I)).mp hw
      obtain ⟨s, hsU, hadj⟩ := Set.mem_iUnion₂.mp (hU_cov hwI)
      exact Finset.mem_biUnion.mpr ⟨s, (Set.Finite.mem_toFinset (Set.toFinite U)).mpr hsU,
        (Set.Finite.mem_toFinset _).mpr ⟨hwI, hadj⟩⟩
    have hpart_lt : ∀ s ∈ Uf, (partF s).card < lightThreshold μ t := fun s hs ↦ by
      have hsU : s ∈ U := (Set.Finite.mem_toFinset (Set.toFinite U)).mp hs
      have hcard_part : (partF s).card = (I ∩ G.neighborSet s).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcard_part]
      exact (ncard_le_indepNum_induce_of_subset Set.inter_subset_right
        (hI_indep.mono Set.inter_subset_left)).trans_lt
        (isLightVertex_iff.mp (hS_light s (hU_sub hsU).2))
    have hIf_card : I.ncard = If.card := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hUf_card : Uf.card = U.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    calc I.ncard = If.card := hIf_card
      _ ≤ (Uf.biUnion partF).card := Finset.card_le_card hIf_sub
      _ ≤ ∑ s ∈ Uf, (partF s).card := Finset.card_biUnion_le
      _ < ∑ _s ∈ Uf, lightThreshold μ t := Finset.sum_lt_sum_of_nonempty hUf_ne hpart_lt
      _ = Uf.card * lightThreshold μ t := by simp
      _ ≤ μ * lightThreshold μ t := by rw [hUf_card]; exact Nat.mul_le_mul_right _ hU_le_mu

private lemma exists_injective_mem_of_ncard_ge {α : Type*} {m : ℕ}
    {F : Fin m → Set α} (hcard : ∀ i : Fin m, m ≤ (F i).ncard) :
    ∃ b : Fin m → α, Function.Injective b ∧ ∀ i, b i ∈ F i := by
  classical
  suffices ∀ k : ℕ, (hk : k ≤ m) →
      ∃ b : Fin k → α, Function.Injective b ∧ ∀ j : Fin k, b j ∈ F ⟨j.1, by omega⟩ from
    this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨b₀, hb₀_inj, hb₀_mem⟩ := ih (Nat.le_of_succ_le hk)
    let used : Set α := Set.range b₀
    have hused_card : used.ncard = k := by
      rw [Set.ncard_range_of_injective hb₀_inj, Nat.card_fin]
    have hdiff_ne : (F ⟨k, hk⟩ \ used).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      have hle := Set.ncard_le_ncard h_empty (Set.toFinite used)
      have hm := hcard ⟨k, hk⟩; omega
    obtain ⟨w, hwF, hw_not⟩ := hdiff_ne
    let b : Fin (k + 1) → α := fun j ↦ if hj : j.1 < k then b₀ ⟨j.1, hj⟩ else w
    refine ⟨b, fun j₁ j₂ heq ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [b] at heq
      split_ifs at heq with h₁ h₂ h₂
      · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hb₀_inj heq))
      · exact False.elim (hw_not ⟨⟨j₁.1, h₁⟩, heq⟩)
      · exact False.elim (hw_not ⟨⟨j₂.1, h₂⟩, heq.symm⟩)
      · have hj₁ := j₁.2; have hj₂ := j₂.2; exact Fin.ext (by omega)
    · dsimp only [b]
      split_ifs with hj
      · exact hb₀_mem ⟨j.1, hj⟩
      · have hj_lt : j.1 < k + 1 := j.2
        have hj_eq : j.1 = k := by omega
        have hjk : (⟨j.1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hj_eq
        exact hjk ▸ hwF

/-- Given a bag family `β : I_idx → Set V` of a finite induced-$K_{t,t}$-free graph `G` with
`decompMatchingWidth G β ≤ μ` and an independent set `S_h` of heavy vertices at `(μ, t)`, every
bag `β x` satisfies `(β x ∩ S_h).ncard < inducedMatchingRamseyBound μ t`. -/
theorem ncard_bag_inter_heavy_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {I_idx : Type*} {β : I_idx → Set V} {μ t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    {S_h : Set V} (hS_indep : G.IsIndepSet S_h)
    (hS_heavy : ∀ s ∈ S_h, IsHeavyVertex G μ t s)
    (hmu : decompMatchingWidth G β ≤ μ) (x : I_idx) :
    (β x ∩ S_h).ncard < inducedMatchingRamseyBound μ t := by
  classical
  set m : ℕ := inducedMatchingRamseyBound μ t
  by_contra! hm_le
  let Sx : Set V := β x ∩ S_h
  let _ : Fintype Sx := Fintype.ofFinite Sx
  have hcard_fin : Fintype.card (Fin m) ≤ Fintype.card Sx := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hm_le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_fin
  let s : Fin m → V := fun i ↦ (emb i).1
  have hs_inj : Function.Injective s := Subtype.coe_injective.comp emb.injective
  have hex_I : ∀ i : Fin m, ∃ I : Set V, I ⊆ G.neighborSet (s i) ∧ G.IsIndepSet I ∧
      indepSetExtractionBound m t m ≤ I.ncard := fun i ↦ by
    obtain ⟨I, hI_sub, hI_ind, hI_card⟩ :=
      exists_subset_isIndepSet_ncard_eq_indepNum G (G.neighborSet (s i))
    have hheavy := isHeavyVertex_iff.mp (hS_heavy (s i) (emb i).2.2)
    rw [lightThreshold_def] at hheavy
    exact ⟨I, hI_sub, hI_ind, hI_card ▸ hheavy⟩
  let I_fam : Fin m → Set V := fun i ↦ Classical.choose (hex_I i)
  obtain ⟨J, hJ_ind, -, hJ_inter⟩ := exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite hfree
    (I := I_fam) (fun i ↦ (Classical.choose_spec (hex_I i)).2.1)
    (fun i ↦ (Classical.choose_spec (hex_I i)).2.2)
  obtain ⟨b, hb_inj, hb_mem⟩ := exists_injective_mem_of_ncard_ge hJ_inter
  obtain ⟨S_idx, -, hM, hM_card⟩ := exists_isInducedMatching_of_isIndepSet_of_bicliqueFree
    hS_indep hJ_ind hfree hs_inj hb_inj (fun i ↦ (emb i).2.2) (fun i ↦ (hb_mem i).1)
    (fun i ↦ (Classical.choose_spec (hex_I i)).1 (hb_mem i).2)
  have htouch : Touches ((fun i ↦ s(s i, b i)) '' (S_idx : Set (Fin m))) (β x) := by
    rw [touches_iff]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨s i, (emb i).2.1, Sym2.mem_mk_left _ _⟩
  have hle := (ncard_le_decompMatchingWidth_of_touches hM x htouch).trans hmu
  omega

end BagInteractionClaims

/-! ### 3. Leaf-Modified Tree Decomposition and $\alpha(\mathcal{T}') < \mathsf{K}(\mu, t)$ -/

section LeafModifiedDecomp

/-- Given an index graph `T : SimpleGraph I_idx` and an attachment map `attach : α → I_idx`,
`leafModifiedTree T attach` is the graph on `I_idx ⊕ α` obtained from `T` by adjoining, for each
`s : α`, a pendant leaf `.inr s` adjacent solely to `.inl (attach s)`. -/
def leafModifiedTree {I_idx α : Type*} (T : SimpleGraph I_idx) (attach : α → I_idx) :
    SimpleGraph (I_idx ⊕ α) where
  Adj
    | .inl x, .inl y => T.Adj x y
    | .inl x, .inr s => x = attach s
    | .inr s, .inl x => x = attach s
    | .inr _, .inr _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [T.adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

/-- Adjacency between two original nodes in `leafModifiedTree`. -/
@[simp, grind =]
lemma leafModifiedTree_adj_inl_inl {I_idx α : Type*} (T : SimpleGraph I_idx) (attach : α → I_idx)
    (x y : I_idx) : (leafModifiedTree T attach).Adj (.inl x) (.inl y) ↔ T.Adj x y := Iff.rfl
/-- Adjacency between an original node and an attached leaf in `leafModifiedTree`. -/
@[simp, grind =]
lemma leafModifiedTree_adj_inl_inr {I_idx α : Type*} (T : SimpleGraph I_idx) (attach : α → I_idx)
    (x : I_idx) (s : α) : (leafModifiedTree T attach).Adj (.inl x) (.inr s) ↔ x = attach s :=
  Iff.rfl
/-- Adjacency between an attached leaf and an original node in `leafModifiedTree`. -/
@[simp, grind =]
lemma leafModifiedTree_adj_inr_inl {I_idx α : Type*} (T : SimpleGraph I_idx) (attach : α → I_idx)
    (s : α) (x : I_idx) : (leafModifiedTree T attach).Adj (.inr s) (.inl x) ↔ x = attach s :=
  Iff.rfl
/-- Attached leaves are pairwise non-adjacent in `leafModifiedTree`. -/
@[simp]
lemma leafModifiedTree_adj_inr_inr {I_idx α : Type*} (T : SimpleGraph I_idx) (attach : α → I_idx)
    (s₁ s₂ : α) : ¬ (leafModifiedTree T attach).Adj (.inr s₁) (.inr s₂) := id

/-- Adjoining pendant leaves to a tree `T` along any attachment map `attach` yields a tree. -/
theorem isTree_leafModifiedTree {I_idx α : Type*} {T : SimpleGraph I_idx} (hT : T.IsTree)
    (attach : α → I_idx) : (leafModifiedTree T attach).IsTree := by
  classical
  obtain ⟨t₀⟩ := hT.connected.nonempty
  refine ⟨?_, ?_⟩
  · have to_t₀ : ∀ z : I_idx ⊕ α, (leafModifiedTree T attach).Reachable (.inl t₀) z
      | .inl x => let ⟨p⟩ := hT.connected t₀ x; ⟨p.map { toFun := Sum.inl, map_rel' := id }⟩
      | .inr s =>
        let ⟨p⟩ := hT.connected t₀ (attach s)
        SimpleGraph.Reachable.trans ⟨p.map { toFun := Sum.inl, map_rel' := id }⟩
          (SimpleGraph.Adj.reachable
            (rfl : (leafModifiedTree T attach).Adj (.inl (attach s)) (.inr s)))
    exact (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b), ⟨.inl t₀⟩⟩
  · intro a c hc
    by_cases hinr : ∃ s : α, Sum.inr s ∈ c.support
    · obtain ⟨s, hs⟩ := hinr
      have hc' := hc.rotate hs
      let cr := c.rotate (.inr s) hs
      have hadj1 := cr.adj_snd hc'.not_nil; have hadj2 := cr.adj_penultimate hc'.not_nil
      have hsnd : cr.snd = .inl (attach s) := by
        rcases h1 : cr.snd with x | s' <;> rw [h1] at hadj1
        exacts [congrArg Sum.inl hadj1.symm, False.elim hadj1]
      have hpen : cr.penultimate = .inl (attach s) := by
        rcases h2 : cr.penultimate with x | s' <;> rw [h2] at hadj2
        exacts [congrArg Sum.inl hadj2, False.elim hadj2]
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · let L : Set (I_idx ⊕ α) := {z | z.isLeft}
      have hsub : ∀ z ∈ c.support, z ∈ L := fun z hz ↦ by
        cases z with | inl _ => rfl | inr s => exact False.elim (hinr ⟨s, hz⟩)
      let cL := c.induce L hsub
      have hcL : cL.IsCycle :=
        SimpleGraph.Walk.IsCycle.of_map ((SimpleGraph.Walk.map_induce c hsub).symm ▸ hc)
      let proj : (leafModifiedTree T attach).induce L →g T :=
        { toFun := fun z ↦ match z with
            | ⟨.inl x, _⟩ => x
            | ⟨.inr _, h⟩ => False.elim (Bool.noConfusion h)
          map_rel' := fun {z₁ z₂} hadj ↦ by
            rcases z₁ with ⟨x₁ | _, h₁⟩ <;> rcases z₂ with ⟨x₂ | _, h₂⟩
            exacts [hadj, False.elim (Bool.noConfusion h₂),
              False.elim (Bool.noConfusion h₁), False.elim (Bool.noConfusion h₁)] }
      have hproj_inj : Function.Injective proj := fun z₁ z₂ heq ↦ by
        rcases z₁ with ⟨x₁ | _, h₁⟩ <;> rcases z₂ with ⟨x₂ | _, h₂⟩
        exacts [Subtype.ext (congrArg Sum.inl heq), False.elim (Bool.noConfusion h₂),
          False.elim (Bool.noConfusion h₁), False.elim (Bool.noConfusion h₁)]
      exact hT.isAcyclic (cL.map proj) (hcL.map hproj_inj)

/-- The modified bag map on `I_idx ⊕ S_ℓ`, mapping `.inl x` to
`(β x \ S_ℓ) ∪ openNeighborhood G (β x ∩ S_ℓ)` and `.inr s` (`s : S_ℓ`) to
`closedVertexNeighborhood G s.1`. -/
def leafModifiedBag {V I_idx : Type*} (G : SimpleGraph V) (β : I_idx → Set V) (S_ℓ : Set V) :
    I_idx ⊕ S_ℓ → Set V
  | .inl x => (β x \ S_ℓ) ∪ openNeighborhood G (β x ∩ S_ℓ)
  | .inr s => closedVertexNeighborhood G s.1
/-- Definitional expansion of `leafModifiedBag`. -/
lemma leafModifiedBag_def {V I_idx : Type*} (G : SimpleGraph V) (β : I_idx → Set V)
    (S_ℓ : Set V) : leafModifiedBag G β S_ℓ = fun
      | .inl x => (β x \ S_ℓ) ∪ openNeighborhood G (β x ∩ S_ℓ)
      | .inr s => closedVertexNeighborhood G s.1 := rfl
/-- Evaluation of `leafModifiedBag` on an original tree node `.inl x`. -/
@[simp, grind =]
lemma leafModifiedBag_inl {V I_idx : Type*} (G : SimpleGraph V) (β : I_idx → Set V)
    (S_ℓ : Set V) (x : I_idx) :
    leafModifiedBag G β S_ℓ (.inl x) = (β x \ S_ℓ) ∪ openNeighborhood G (β x ∩ S_ℓ) := rfl
/-- Evaluation of `leafModifiedBag` on an attached leaf `.inr s`. -/
@[simp, grind =]
lemma leafModifiedBag_inr {V I_idx : Type*} (G : SimpleGraph V) (β : I_idx → Set V)
    (S_ℓ : Set V) (s : S_ℓ) :
    leafModifiedBag G β S_ℓ (.inr s) = closedVertexNeighborhood G s.1 := rfl

/-- Given a tree decomposition `(T, β)` of `G`, an independent set `S_ℓ` of `G`, and an attachment
map `attach : S_ℓ → I_idx` satisfying `s.1 ∈ β (attach s)` for every `s : S_ℓ`, the pair
`(leafModifiedTree T attach, leafModifiedBag G β S_ℓ)` is a tree decomposition of `G`. -/
theorem isTreeDecomposition_leafModified {V I_idx : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I_idx} {β : I_idx → Set V} (hTD : G.IsTreeDecomposition T β)
    {S_ℓ : Set V} (hS_indep : G.IsIndepSet S_ℓ) {attach : S_ℓ → I_idx}
    (hattach : ∀ s : S_ℓ, s.1 ∈ β (attach s)) :
    G.IsTreeDecomposition (leafModifiedTree T attach) (leafModifiedBag G β S_ℓ) := by
  classical
  let T' := leafModifiedTree T attach
  let β' := leafModifiedBag G β S_ℓ
  rw [SimpleGraph.isTreeDecomposition_iff]
  refine ⟨isTree_leafModifiedTree hTD.isTree attach, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hv : v ∈ S_ℓ
    · exact ⟨.inr ⟨v, hv⟩, self_mem_closedVertexNeighborhood G v⟩
    · obtain ⟨x, hvx⟩ := hTD.exists_mem_of_vertex v; exact ⟨.inl x, Or.inl ⟨hvx, hv⟩⟩
  · intro u v hadj
    by_cases hu : u ∈ S_ℓ
    · exact ⟨.inr ⟨u, hu⟩, self_mem_closedVertexNeighborhood G u,
        mem_closedVertexNeighborhood_iff.mpr (Or.inl hadj)⟩
    · by_cases hv : v ∈ S_ℓ
      · exact ⟨.inr ⟨v, hv⟩, mem_closedVertexNeighborhood_iff.mpr (Or.inl hadj.symm),
          self_mem_closedVertexNeighborhood G v⟩
      · obtain ⟨x, hux, hvx⟩ := hTD.exists_bag_of_adj hadj
        exact ⟨.inl x, Or.inl ⟨hux, hu⟩, Or.inl ⟨hvx, hv⟩⟩
  · intro v
    let F' : Set (I_idx ⊕ S_ℓ) := {z | v ∈ β' z}
    change (T'.induce F').Preconnected
    by_cases hv : v ∈ S_ℓ
    · have hF_eq : F' = {.inr ⟨v, hv⟩} := by
        ext z; simp only [F', Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rcases z with x | s
        · simp only [β', leafModifiedBag_inl, Set.mem_union, Set.mem_sdiff,
            mem_openNeighborhood_iff, Set.mem_inter_iff, reduceCtorEq, iff_false, not_or, not_and]
          exact ⟨fun _ hnot ↦ hnot hv,
            fun _ ⟨u, ⟨_, huS⟩, hadj⟩ ↦ hS_indep huS hv (G.ne_of_adj hadj) hadj⟩
        · simp only [β', leafModifiedBag_inr, mem_closedVertexNeighborhood_iff, Sum.inr.injEq]
          exact ⟨fun h ↦ h.elim (fun hadj ↦ False.elim (hS_indep s.2 hv (G.ne_of_adj hadj) hadj))
              (fun heq ↦ Subtype.ext heq.symm),
            fun h ↦ Or.inr (congrArg Subtype.val h.symm)⟩
      rw [hF_eq]; exact SimpleGraph.Preconnected.of_subsingleton
    · obtain ⟨x₀, hx₀⟩ := hTD.exists_mem_of_vertex v
      have hx₀' : Sum.inl x₀ ∈ F' := Or.inl ⟨hx₀, hv⟩
      have liftFiber : ∀ {w : V} (hsub : ∀ x : I_idx, w ∈ β x → Sum.inl x ∈ F')
          {x₁ x₂ : I_idx} (hw₁ : w ∈ β x₁) (hw₂ : w ∈ β x₂),
          (T'.induce F').Reachable ⟨.inl x₁, hsub x₁ hw₁⟩ ⟨.inl x₂, hsub x₂ hw₂⟩ := by
        intro w hsub x₁ x₂ hw₁ hw₂
        obtain ⟨p⟩ := hTD.preconnected_fiber w ⟨x₁, hw₁⟩ ⟨x₂, hw₂⟩
        let φ : T.induce {x | w ∈ β x} →g T'.induce F' :=
          { toFun := fun z ↦ ⟨.inl z.1, hsub z.1 z.2⟩, map_rel' := id }
        exact ⟨p.map φ⟩
      have hv_in : ∀ x : I_idx, v ∈ β x → Sum.inl x ∈ F' := fun _ hvx ↦ Or.inl ⟨hvx, hv⟩
      have hs_in : ∀ {s : S_ℓ}, G.Adj s.1 v → ∀ x : I_idx, s.1 ∈ β x → Sum.inl x ∈ F' :=
        fun {s} hadj x hsx ↦ Or.inr (mem_openNeighborhood_iff.mpr
          ⟨fun hmem ↦ hv hmem.2, s.1, ⟨hsx, s.2⟩, hadj⟩)
      have reach_s_bag : ∀ {s : S_ℓ} (hadj : G.Adj s.1 v) (x : I_idx) (hsx : s.1 ∈ β x),
          (T'.induce F').Reachable ⟨.inl x₀, hx₀'⟩ ⟨.inl x, hs_in hadj x hsx⟩ := by
        intro s hadj x hsx
        obtain ⟨x_sv, hs_sv, hv_sv⟩ := hTD.exists_bag_of_adj hadj
        exact (liftFiber hv_in hx₀ hv_sv).trans (liftFiber (hs_in hadj) hs_sv hsx)
      have to_x₀ : ∀ z : F', (T'.induce F').Reachable ⟨.inl x₀, hx₀'⟩ z := by
        rintro ⟨x | s, hz⟩
        · rcases hz with ⟨hvx, _⟩ | hopen
          · exact liftFiber hv_in hx₀ hvx
          · obtain ⟨_, ⟨u, ⟨hux, huS⟩, hadj⟩⟩ := mem_openNeighborhood_iff.mp hopen
            exact reach_s_bag (s := ⟨u, huS⟩) hadj x hux
        · have hadj : G.Adj s.1 v :=
            (mem_closedVertexNeighborhood_iff.mp hz).resolve_right (fun heq ↦ hv (heq ▸ s.2))
          have hadj_leaf : (T'.induce F').Adj
              ⟨.inl (attach s), hs_in hadj (attach s) (hattach s)⟩ ⟨.inr s, hz⟩ := rfl
          exact (reach_s_bag hadj (attach s) (hattach s)).trans hadj_leaf.reachable
      exact fun a b ↦ (to_x₀ a).symm.trans (to_x₀ b)

/-- Given `1 ≤ μ`, `1 ≤ t`, a bag family `β : I_idx → Set V` of a finite induced-$K_{t,t}$-free
graph `G` with `decompMatchingWidth G β ≤ μ`, a maximum independent set `S` of `G`, and a subset
`S_ℓ ⊆ S` of light vertices whose complement `S \ S_ℓ` consists of heavy vertices,
`decompIndepNum G (leafModifiedBag G β S_ℓ) < bicliqueTreeAlphaBound μ t`. -/
theorem decompIndepNum_leafModified_lt {V I_idx : Type*} [Finite V]
    {G : SimpleGraph V} {β : I_idx → Set V} {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hmu : decompMatchingWidth G β ≤ μ)
    {S S_ℓ : Set V} (hS_indep : G.IsIndepSet S) (hS_max : S.ncard = G.indepNum)
    (hS_ℓ_sub : S_ℓ ⊆ S) (hS_light : ∀ s ∈ S_ℓ, IsLightVertex G μ t s)
    (hS_heavy : ∀ s ∈ S \ S_ℓ, IsHeavyVertex G μ t s) :
    decompIndepNum G (leafModifiedBag G β S_ℓ) < bicliqueTreeAlphaBound μ t := by
  have hK_pos : 1 ≤ bicliqueTreeAlphaBound μ t := bicliqueTreeAlphaBound_pos ht
  suffices hle : decompIndepNum G (leafModifiedBag G β S_ℓ) ≤ bicliqueTreeAlphaBound μ t - 1 by
    omega
  rw [decompIndepNum_le_iff]
  rintro (x | s)
  · rw [leafModifiedBag_inl]
    let S_h : Set V := S \ S_ℓ
    have hsplit : β x \ S_ℓ = (β x \ S) ∪ (β x ∩ S_h) := by
      ext v; simp only [S_h, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      by_cases hvS : v ∈ S
      · exact ⟨fun ⟨hbx, hnℓ⟩ ↦ Or.inr ⟨hbx, hvS, hnℓ⟩,
          fun h ↦ h.elim (fun ⟨_, hnS⟩ ↦ False.elim (hnS hvS)) (fun ⟨hbx, _, hnℓ⟩ ↦ ⟨hbx, hnℓ⟩)⟩
      · exact ⟨fun ⟨hbx, _⟩ ↦ Or.inl ⟨hbx, hvS⟩,
          fun h ↦ h.elim (fun ⟨hbx, _⟩ ↦ ⟨hbx, fun hℓ ↦ hvS (hS_ℓ_sub hℓ)⟩)
            (fun ⟨_, hvS', _⟩ ↦ False.elim (hvS hvS'))⟩
    rw [hsplit]
    have h1 := indepNum_bag_diff_maxIndepSet_lt hfree hmu hS_indep hS_max x
    have h2 : (G.induce (β x ∩ S_h)).indepNum < inducedMatchingRamseyBound μ t :=
      (indepNum_induce_le_ncard G (β x ∩ S_h)).trans_lt
        (ncard_bag_inter_heavy_lt hfree (hS_indep.mono Set.sdiff_subset) hS_heavy hmu x)
    have h3 := indepNum_openNeighborhood_bag_inter_light_lt hμ ht
      (hS_indep.mono hS_ℓ_sub) hS_light hmu x
    have hunion := (indepNum_induce_union_le G ((β x \ S) ∪ (β x ∩ S_h))
      (openNeighborhood G (β x ∩ S_ℓ))).trans
      (Nat.add_le_add_right (indepNum_induce_union_le G (β x \ S) (β x ∩ S_h)) _)
    rw [bicliqueTreeAlphaBound_def]; omega
  · rw [leafModifiedBag_inr, indepNum_induce_closedVertexNeighborhood_eq]
    have hlight : (G.induce (G.neighborSet s.1)).indepNum < lightThreshold μ t :=
      isLightVertex_iff.mp (hS_light s.1 s.2)
    have h2 : 2 ≤ lightThreshold μ t := two_le_lightThreshold hμ ht
    have hCK : lightThreshold μ t ≤ bicliqueTreeAlphaBound μ t :=
      lightThreshold_le_bicliqueTreeAlphaBound hμ
    omega

end LeafModifiedDecomp

/-! ### 4. Main Biclique Theorem and Hereditary Functional Equivalence -/

section MainResults

/-- Every finite induced-$K_{t,t}$-free simple graph `G` (`1 ≤ μ`, `1 ≤ t`) with
`treeMu G ≤ μ` satisfies `treeAlpha G < bicliqueTreeAlphaBound μ t`. -/
theorem treeAlpha_lt_bicliqueTreeAlphaBound {V : Type*} [Finite V] {G : SimpleGraph V} {μ t : ℕ}
    (hμ : 1 ≤ μ) (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hmu : treeMu G ≤ μ) :
    treeAlpha G < bicliqueTreeAlphaBound μ t := by
  classical
  obtain ⟨n, T, β, hTD, hw⟩ := treeMu_le_iff.mp hmu
  obtain ⟨S_fin, hS_nind⟩ := G.exists_isNIndepSet_indepNum
  let S : Set V := (S_fin : Set V)
  have hS_indep : G.IsIndepSet S := hS_nind.isIndepSet
  have hS_max : S.ncard = G.indepNum := by rw [Set.ncard_coe_finset, hS_nind.card_eq]
  let S_ℓ : Set V := {v ∈ S | IsLightVertex G μ t v}
  have hS_ℓ_sub : S_ℓ ⊆ S := fun _ hv ↦ hv.1
  let attach : S_ℓ → Fin n := fun s ↦ Classical.choose (hTD.exists_mem_of_vertex s.1)
  have hattach : ∀ s : S_ℓ, s.1 ∈ β (attach s) :=
    fun s ↦ Classical.choose_spec (hTD.exists_mem_of_vertex s.1)
  have hTD' := isTreeDecomposition_leafModified hTD (hS_indep.mono hS_ℓ_sub) hattach
  have hlt := decompIndepNum_leafModified_lt hμ ht hfree hw hS_indep hS_max hS_ℓ_sub
    (fun _ hs ↦ hs.2)
    (fun _ hs ↦ not_isLightVertex_iff_isHeavyVertex.mp fun hl ↦ hs.2 ⟨hs.1, hl⟩)
  exact (treeAlpha_le_decompIndepNum hTD').trans_lt hlt

/-- Existential upper-bound formulation: for all positive integers `μ` and `t`, there exists a
positive integer `K` such that every finite induced-$K_{t,t}$-free simple graph `G` with
`treeMu G ≤ μ` satisfies `treeAlpha G < K`. -/
theorem exists_bound_treeAlpha_lt_of_bicliqueFree {μ t : ℕ} (hμ : 1 ≤ μ) (ht : 1 ≤ t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
      treeMu G ≤ μ → treeAlpha G < K :=
  ⟨bicliqueTreeAlphaBound μ t, bicliqueTreeAlphaBound_pos ht,
    fun _ hfree hmu ↦ treeAlpha_lt_bicliqueTreeAlphaBound hμ ht hfree hmu⟩

private def completeBipartiteEmbeddingOfLe {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    completeBipartiteGraph (Fin a) (Fin b) ↪g completeBipartiteGraph (Fin a') (Fin b') where
  toFun := Sum.map (Fin.castLEEmb ha) (Fin.castLEEmb hb)
  inj' := Sum.map_injective.mpr ⟨(Fin.castLEEmb ha).injective, (Fin.castLEEmb hb).injective⟩
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [completeBipartiteGraph_adj]

/-- Balanced exclusion characterization of functional equivalence between `treeAlpha` and `treeMu`
on a hereditary graph class `𝒢`: `treeAlpha` and `treeMu` are functionally equivalent on `𝒢` if
and only if `∃ t : ℕ, 1 ≤ t ∧ ¬ 𝒢 (completeBipartiteGraph (Fin t) (Fin t))`. -/
theorem areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_exists_not_mem
    {𝒢 : SimpleGraph.GraphClass} (hHer : SimpleGraph.IsHereditaryGraphClass 𝒢) :
    AreFunctionallyEquivalentOn 𝒢 (fun {_} _ ↦ treeAlpha) (fun {_} _ ↦ treeMu) ↔
      ∃ t : ℕ, 1 ≤ t ∧ ¬ 𝒢 (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [areFunctionallyEquivalentOn_iff]
  refine ⟨fun ⟨⟨f, hf⟩, _⟩ ↦ ?_, fun ⟨t, ht, hnotK⟩ ↦ ?_⟩
  · refine ⟨f 1 + 1, by omega, fun hK ↦ ?_⟩
    have hle := hf (completeBipartiteGraph (Fin (f 1 + 1)) (Fin (f 1 + 1))) hK
    rw [treeAlpha_completeBipartiteGraph, treeMu_completeBipartiteGraph (by omega)] at hle
    omega
  · refine ⟨⟨fun μ ↦ bicliqueTreeAlphaBound (max 1 μ) t, fun {V} _ G hG ↦ ?_⟩,
      ⟨id, fun {V} _ G _ ↦ treeMu_le_treeAlpha G⟩⟩
    have hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) :=
      (SimpleGraph.isInducedSubgraphFree_def G _).mpr fun hcont ↦
        hnotK (hHer.of_isIndContained hcont hG)
    exact Nat.le_of_lt (treeAlpha_lt_bicliqueTreeAlphaBound
      (le_max_left 1 (treeMu G)) ht hfree (le_max_right 1 (treeMu G)))

/-- On any hereditary graph class `𝒢`, `treeAlpha` and `treeMu` are functionally equivalent if and
only if `𝒢` does not contain all complete bipartite graphs $K_{a,b}$ (`1 ≤ a`, `1 ≤ b`). -/
theorem areFunctionallyEquivalentOn_treeAlpha_treeMu_iff {𝒢 : SimpleGraph.GraphClass}
    (hHer : SimpleGraph.IsHereditaryGraphClass 𝒢) :
    AreFunctionallyEquivalentOn 𝒢 (fun {_} _ ↦ treeAlpha) (fun {_} _ ↦ treeMu) ↔
      ¬ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 𝒢 (completeBipartiteGraph (Fin a) (Fin b)) := by
  rw [areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_exists_not_mem hHer]
  refine ⟨fun ⟨t, ht, hnot⟩ hall ↦ hnot (hall t t ht ht), fun hnot_all ↦ ?_⟩
  by_contra! hall_diag
  refine hnot_all fun a b _ _ ↦ ?_
  let t : ℕ := max 1 (max a b)
  exact hHer.of_embedding
    (completeBipartiteEmbeddingOfLe
      ((le_max_left a b).trans (le_max_right 1 (max a b)))
      ((le_max_right a b).trans (le_max_right 1 (max a b))))
    (hall_diag t (le_max_left 1 (max a b)))

/-- Unrestricted-index formulation of hereditary functional equivalence: on any hereditary graph
class `𝒢`, `treeAlpha` and `treeMu` are functionally equivalent if and only if
`¬ ∀ a b : ℕ, 𝒢 (completeBipartiteGraph (Fin a) (Fin b))`. -/
theorem areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_not_forall {𝒢 : SimpleGraph.GraphClass}
    (hHer : SimpleGraph.IsHereditaryGraphClass 𝒢) :
    AreFunctionallyEquivalentOn 𝒢 (fun {_} _ ↦ treeAlpha) (fun {_} _ ↦ treeMu) ↔
      ¬ ∀ a b : ℕ, 𝒢 (completeBipartiteGraph (Fin a) (Fin b)) := by
  rw [areFunctionallyEquivalentOn_treeAlpha_treeMu_iff_exists_not_mem hHer]
  refine ⟨fun ⟨t, _, hnot⟩ hall ↦ hnot (hall t t), fun hnot_all ↦ ?_⟩
  by_contra! hall_diag
  refine hnot_all fun a b ↦ ?_
  let t : ℕ := max 1 (max a b)
  exact hHer.of_embedding
    (completeBipartiteEmbeddingOfLe
      ((le_max_left a b).trans (le_max_right 1 (max a b)))
      ((le_max_right a b).trans (le_max_right 1 (max a b))))
    (hall_diag t (le_max_left 1 (max a b)))

end MainResults

/-! ### 5. Treewidth Consequences and Open-Problem Reductions -/

section TreewidthAndOpenProblems

/-- Ramsey vertex-count bound: every finite simple graph `G` has strictly fewer than
`SimpleGraph.cliqueRamsey (G.cliqueNum + 1) (G.indepNum + 1)` vertices. -/
theorem natCard_lt_cliqueRamsey_cliqueNum_indepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card V < SimpleGraph.cliqueRamsey (G.cliqueNum + 1) (G.indepNum + 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set R := SimpleGraph.cliqueRamsey (G.cliqueNum + 1) (G.indepNum + 1)
  by_contra! hge
  have hcard : Fintype.card (Fin R) ≤ Fintype.card V := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hge
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let C : SimpleGraph.TopEdgeLabeling (Fin R) (Fin 2) :=
    SimpleGraph.EdgeLabeling.mk (fun i j _ ↦ if G.Adj (emb i) (emb j) then 0 else 1)
      (fun i j _ ↦ by simp [G.adj_comm])
  rcases SimpleGraph.isEdgeRamsey₂_iff.mp
      (SimpleGraph.isEdgeRamsey₂_top_cliqueRamsey (G.cliqueNum + 1) (G.indepNum + 1)) C with
    h0 | h1
  · obtain ⟨f⟩ := h0
    let emb₀ : Fin (G.cliqueNum + 1) ↪ V := ⟨fun i ↦ emb (f i), emb.injective.comp f.injective⟩
    let s : Finset V := Finset.univ.map emb₀
    have hcl : G.IsClique (s : Set V) := fun a ha b hb hne ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
      have hadj_lg := f.toHom.map_adj (show i ≠ j from fun h ↦ hne (congrArg emb₀ h))
      obtain ⟨_, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp hadj_lg
      change (if G.Adj (emb (f i)) (emb (f j)) then (0 : Fin 2) else 1) = 0 at hget
      split_ifs at hget with hadj
      · exact hadj
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hget)
    have hle := hcl.card_le_cliqueNum
    simp only [s, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
  · obtain ⟨f⟩ := h1
    let emb₁ : Fin (G.indepNum + 1) ↪ V := ⟨fun i ↦ emb (f i), emb.injective.comp f.injective⟩
    let s : Finset V := Finset.univ.map emb₁
    have hind : G.IsIndepSet (s : Set V) := fun a ha b hb hne ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
      have hadj_lg := f.toHom.map_adj (show i ≠ j from fun h ↦ hne (congrArg emb₁ h))
      obtain ⟨_, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f i) (f j)).mp hadj_lg
      change (if G.Adj (emb (f i)) (emb (f j)) then (0 : Fin 2) else 1) = 1 at hget
      split_ifs at hget with hadj
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hget)
      · exact hadj
    have hle := hind.card_le_indepNum
    simp only [s, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega

/-- Every finite simple graph `G` with `treeAlpha G ≤ α` and `G.cliqueNum ≤ ω` satisfies
`G.HasTreewidthLe (SimpleGraph.cliqueRamsey (ω + 1) (α + 1) - 2)`. -/
theorem hasTreewidthLe_of_treeAlpha_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    {α ω : ℕ} (hα : treeAlpha G ≤ α) (hω : G.cliqueNum ≤ ω) :
    G.HasTreewidthLe (SimpleGraph.cliqueRamsey (ω + 1) (α + 1) - 2) := by
  by_cases hne : Nonempty V
  · have hα_pos : 1 ≤ α := by
      have hne0 : treeAlpha G ≠ 0 := mt treeAlpha_eq_zero_iff.mp (not_isEmpty_of_nonempty V)
      omega
    have hω_pos : 1 ≤ ω := (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite).trans_le hω
    have hR2 : 2 ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1) :=
      (SimpleGraph.cliqueRamsey_two_left (by decide)).symm.trans_le
        (SimpleGraph.cliqueRamsey_mono (by omega) (by omega))
    obtain ⟨n, T, β, hTD, hbags⟩ := treeAlpha_le_iff.mp hα
    refine SimpleGraph.hasTreewidthLe_iff.mpr
      ⟨n, T, β, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr ⟨hTD, fun i ↦ ?_⟩⟩
    have hcard_lt : (β i).ncard < SimpleGraph.cliqueRamsey (ω + 1) (α + 1) := by
      rw [← Nat.card_coe_set_eq]
      exact (natCard_lt_cliqueRamsey_cliqueNum_indepNum (G.induce (β i))).trans_le
        (SimpleGraph.cliqueRamsey_mono
          (Nat.add_le_add_right ((G.cliqueNum_induce_le (β i)).trans hω) 1)
          (Nat.add_le_add_right (decompIndepNum_le_iff.mp hbags i) 1))
    exact ⟨Set.toFinite (β i), by omega⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact G.hasTreewidthLe_natCard_sub_one.mono (by simp)

/-- Subtraction-free Ramsey bound `G.treewidth + 1 ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1)`
whenever `treeAlpha G ≤ α` and `G.cliqueNum ≤ ω`. -/
theorem treewidth_add_one_le_cliqueRamsey_of_treeAlpha_cliqueNum {V : Type*} [Finite V]
    {G : SimpleGraph V} {α ω : ℕ} (hα : treeAlpha G ≤ α) (hω : G.cliqueNum ≤ ω) :
    G.treewidth + 1 ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1) := by
  have htw : G.treewidth ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1) - 2 :=
    SimpleGraph.treewidth_le_iff.mpr (hasTreewidthLe_of_treeAlpha_cliqueNum hα hω)
  have hR1 : 1 ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1) :=
    (SimpleGraph.cliqueRamsey_one_left le_rfl).symm.trans_le
      (SimpleGraph.cliqueRamsey_mono (Nat.le_add_left 1 ω) (Nat.le_add_left 1 α))
  by_cases hne : Nonempty V
  · have hα_pos : 1 ≤ α := by
      have hne0 : treeAlpha G ≠ 0 := mt treeAlpha_eq_zero_iff.mp (not_isEmpty_of_nonempty V)
      omega
    have hω_pos : 1 ≤ ω := (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite).trans_le hω
    have hR2 : 2 ≤ SimpleGraph.cliqueRamsey (ω + 1) (α + 1) :=
      (SimpleGraph.cliqueRamsey_two_left (by decide)).symm.trans_le
        (SimpleGraph.cliqueRamsey_mono (by omega) (by omega))
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hle0 : G.treewidth ≤ 0 := by simpa using G.treewidth_le_natCard_sub_one
    omega

/-- Every graph class of bounded tree-independence number is polynomially $\chi$-bounded. -/
theorem isPolynomiallyChiBoundedClass_of_hasBoundedTreeAlphaClass {𝒢 : SimpleGraph.GraphClass}
    (h : HasBoundedTreeAlphaClass 𝒢) : IsPolynomiallyChiBoundedClass 𝒢 := by
  obtain ⟨α, hα⟩ := hasBoundedTreeAlphaClass_iff.mp h
  refine isPolynomiallyChiBoundedClass_iff.mpr ⟨(Polynomial.X + Polynomial.C α) ^ α,
    fun {V} _ G hG ↦ ?_⟩
  have hchr : G.chromaticNumber ≤ ((G.treewidth + 1 : ℕ) : ℕ∞) := by
    simpa using G.chromaticNumber_le_treewidth_add_one
  have htw : G.treewidth + 1 ≤ SimpleGraph.cliqueRamsey (G.cliqueNum + 1) (α + 1) :=
    treewidth_add_one_le_cliqueRamsey_of_treeAlpha_cliqueNum (hα G hG) le_rfl
  have hchoose : SimpleGraph.cliqueRamsey (G.cliqueNum + 1) (α + 1) ≤
      (G.cliqueNum + α).choose α := by
    rw [SimpleGraph.cliqueRamsey_comm]
    have hle := SimpleGraph.cliqueRamsey_le_choose (Nat.le_add_left 1 α)
      (Nat.le_add_left 1 G.cliqueNum)
    rwa [show α + 1 + (G.cliqueNum + 1) - 2 = G.cliqueNum + α by omega,
      show α + 1 - 1 = α by omega] at hle
  have hpow : (G.cliqueNum + α).choose α ≤ (G.cliqueNum + α) ^ α :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos α)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose (G.cliqueNum + α) α).symm ▸
        Nat.descFactorial_le_pow (G.cliqueNum + α) α)
  have heval : Polynomial.eval G.cliqueNum ((Polynomial.X + Polynomial.C α) ^ α) =
      (G.cliqueNum + α) ^ α := by
    simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
  exact hchr.trans (Nat.cast_le.mpr (heval ▸ htw.trans (hchoose.trans hpow)))

/-- Every graph class of bounded tree-independence number is $\chi$-bounded. -/
theorem isChiBoundedClass_of_hasBoundedTreeAlphaClass {𝒢 : SimpleGraph.GraphClass}
    (h : HasBoundedTreeAlphaClass 𝒢) : IsChiBoundedClass 𝒢 :=
  (isPolynomiallyChiBoundedClass_of_hasBoundedTreeAlphaClass h).isChiBoundedClass

/-- Any finite graph `G` not containing $K_{t,t}$ as a subgraph satisfies `G.cliqueNum < 2 * t`. -/
theorem cliqueNum_lt_two_mul_of_not_completeBipartite_isContained {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (hsub : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G) :
    G.cliqueNum < 2 * t := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_contra! hge
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card (Fin (2 * t)) ≤ Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hge
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin t ⊕ Fin t → V :=
    Sum.elim (fun i ↦ (emb ⟨i.1, by omega⟩).1) (fun j ↦ (emb ⟨t + j.1, by omega⟩).1)
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · exact congrArg Sum.inl (Fin.ext (by
        simpa using congrArg Fin.val (emb.injective (Subtype.ext heq))))
    · have hval : i₁.1 = t + j₂.1 := congrArg Fin.val (emb.injective (Subtype.ext heq)); omega
    · have hval : t + j₁.1 = i₂.1 := congrArg Fin.val (emb.injective (Subtype.ext heq)); omega
    · have hval : t + j₁.1 = t + j₂.1 := congrArg Fin.val (emb.injective (Subtype.ext heq))
      exact congrArg Sum.inr (Fin.ext (by omega))
  refine hsub ⟨⟨⟨f, fun {x y} hadj ↦ ?_⟩, hf_inj⟩⟩
  have hxy_ne : x ≠ y := (completeBipartiteGraph (Fin t) (Fin t)).ne_of_adj hadj
  have hfx : f x ∈ s := by cases x <;> exact (emb _).2
  have hfy : f y ∈ s := by cases y <;> exact (emb _).2
  exact hs.isClique hfx hfy (hf_inj.ne hxy_ne)

/-- Subgraph-$K_{t,t}$-free corollary: for all `μ, t : ℕ`, there exists a positive integer `K'`
such that every finite simple graph `G` with `treeMu G ≤ μ` and no $K_{t,t}$ subgraph
(`¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G`) satisfies `G.treewidth < K'`. -/
theorem exists_treewidth_bound_of_not_completeBipartite_isContained (μ t : ℕ) :
    ∃ K' : ℕ, 1 ≤ K' ∧ ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G →
      treeMu G ≤ μ → G.treewidth < K' := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨1, le_rfl, fun G hsub _ ↦ False.elim (hsub ?_)⟩
    exact ⟨⟨⟨Sum.elim Fin.elim0 Fin.elim0, fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩⟩
  · let K := bicliqueTreeAlphaBound (max 1 μ) t
    have hK_pos : 1 ≤ K := bicliqueTreeAlphaBound_pos ht
    let K' := SimpleGraph.cliqueRamsey (2 * t) K
    have hK'_pos : 1 ≤ K' := (SimpleGraph.cliqueRamsey_one_left le_rfl).symm.trans_le
      (SimpleGraph.cliqueRamsey_mono (by omega) hK_pos)
    refine ⟨K', hK'_pos, fun G hsub hmu ↦ ?_⟩
    have hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) :=
      (SimpleGraph.isInducedSubgraphFree_def G _).mpr fun hcont ↦ hsub hcont.isContained
    have hα_lt : treeAlpha G < K :=
      treeAlpha_lt_bicliqueTreeAlphaBound (le_max_left 1 μ) ht hfree
        (hmu.trans (le_max_right 1 μ))
    have hω_lt : G.cliqueNum < 2 * t :=
      cliqueNum_lt_two_mul_of_not_completeBipartite_isContained hsub
    have htw_le : G.treewidth + 1 ≤ SimpleGraph.cliqueRamsey (2 * t - 1 + 1) (K - 1 + 1) :=
      treewidth_add_one_le_cliqueRamsey_of_treeAlpha_cliqueNum (by omega) (by omega)
    rw [show 2 * t - 1 + 1 = 2 * t by omega, show K - 1 + 1 = K by omega] at htw_le
    change G.treewidth < K'; omega

/-- Class-level open-problem predicate for a finite-graph invariant `p`: every graph class of
bounded `p` excluding some fixed biclique $K_{t,t}$ (`1 ≤ t`) as an induced subgraph has bounded
`treeAlpha`. -/
def BicliqueFreeBoundedParamBoundsTreeAlpha
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) : Prop :=
  ∀ (𝒢 : SimpleGraph.GraphClass),
    (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
    (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
    HasBoundedTreeAlphaClass 𝒢
/-- Definitional expansion of `BicliqueFreeBoundedParamBoundsTreeAlpha`. -/
lemma bicliqueFreeBoundedParamBoundsTreeAlpha_def
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) :
    BicliqueFreeBoundedParamBoundsTreeAlpha p =
      (∀ (𝒢 : SimpleGraph.GraphClass),
        (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
        (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
        HasBoundedTreeAlphaClass 𝒢) := rfl
/-- Logical characterization of `BicliqueFreeBoundedParamBoundsTreeAlpha`. -/
@[simp, grind =]
lemma bicliqueFreeBoundedParamBoundsTreeAlpha_iff
    {p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ} :
    BicliqueFreeBoundedParamBoundsTreeAlpha p ↔
      ∀ (𝒢 : SimpleGraph.GraphClass),
        (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
        (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
        HasBoundedTreeAlphaClass 𝒢 := Iff.rfl

/-- Class-level open-problem predicate for a finite-graph invariant `p`: every graph class of
bounded `p` excluding some fixed biclique $K_{t,t}$ (`1 ≤ t`) as an induced subgraph has bounded
`treeMu`. -/
def BicliqueFreeBoundedParamBoundsTreeMu
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) : Prop :=
  ∀ (𝒢 : SimpleGraph.GraphClass),
    (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
    (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
    HasBoundedTreeMuClass 𝒢
/-- Definitional expansion of `BicliqueFreeBoundedParamBoundsTreeMu`. -/
lemma bicliqueFreeBoundedParamBoundsTreeMu_def
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) :
    BicliqueFreeBoundedParamBoundsTreeMu p =
      (∀ (𝒢 : SimpleGraph.GraphClass),
        (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
        (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
        HasBoundedTreeMuClass 𝒢) := rfl
/-- Logical characterization of `BicliqueFreeBoundedParamBoundsTreeMu`. -/
@[simp, grind =]
lemma bicliqueFreeBoundedParamBoundsTreeMu_iff
    {p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ} :
    BicliqueFreeBoundedParamBoundsTreeMu p ↔
      ∀ (𝒢 : SimpleGraph.GraphClass),
        (∃ s : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G → p G ≤ s) →
        (∃ t : ℕ, 1 ≤ t ∧ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), 𝒢 G →
          G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) →
        HasBoundedTreeMuClass 𝒢 := Iff.rfl

/-- Open-problem predicate for $t$-obstructions: there exists `μ : ℕ → ℕ → ℕ` such that every
finite graph `G` with `p G ≤ s` containing no induced $t$-obstruction (`1 ≤ t`) satisfies
`treeMu G ≤ μ s t`. -/
def TObstructionFreeParamBoundsTreeMu
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) : Prop :=
  ∃ μ : ℕ → ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V) (s t : ℕ),
    1 ≤ t → p G ≤ s →
    (∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W), IsTObstruction H t →
      G.IsInducedSubgraphFree H) →
    treeMu G ≤ μ s t
/-- Definitional expansion of `TObstructionFreeParamBoundsTreeMu`. -/
lemma tObstructionFreeParamBoundsTreeMu_def
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) :
    TObstructionFreeParamBoundsTreeMu p =
      (∃ μ : ℕ → ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V) (s t : ℕ),
        1 ≤ t → p G ≤ s →
        (∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W), IsTObstruction H t →
          G.IsInducedSubgraphFree H) →
        treeMu G ≤ μ s t) := rfl
/-- Logical characterization of `TObstructionFreeParamBoundsTreeMu`. -/
@[simp, grind =]
lemma tObstructionFreeParamBoundsTreeMu_iff
    {p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ} :
    TObstructionFreeParamBoundsTreeMu p ↔
      ∃ μ : ℕ → ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V) (s t : ℕ),
        1 ≤ t → p G ≤ s →
        (∀ ⦃W : Type⦄ [Finite W] (H : SimpleGraph W), IsTObstruction H t →
          G.IsInducedSubgraphFree H) →
        treeMu G ≤ μ s t := Iff.rfl

/-- Equivalence of the two biclique-free open problems for any finite-graph parameter `p`:
bounding `treeAlpha` on `K_{t,t}`-free classes of bounded `p` is equivalent to bounding `treeMu` on
`K_{t,t}`-free classes of bounded `p`. -/
theorem bicliqueFreeBoundedParamBoundsTreeAlpha_iff_treeMu
    (p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ) :
    BicliqueFreeBoundedParamBoundsTreeAlpha p ↔ BicliqueFreeBoundedParamBoundsTreeMu p := by
  rw [bicliqueFreeBoundedParamBoundsTreeAlpha_iff, bicliqueFreeBoundedParamBoundsTreeMu_iff]
  refine ⟨fun hα 𝒢 hp hbic ↦ (hα 𝒢 hp hbic).hasBoundedTreeMuClass, fun hμ 𝒢 hp hbic ↦ ?_⟩
  obtain ⟨μ₀, hμ₀⟩ := hasBoundedTreeMuClass_iff.mp (hμ 𝒢 hp hbic)
  obtain ⟨t, ht, hfree⟩ := hbic
  exact hasBoundedTreeAlphaClass_iff.mpr ⟨bicliqueTreeAlphaBound (max 1 μ₀) t, fun {V} _ G hG ↦
    Nat.le_of_lt (treeAlpha_lt_bicliqueTreeAlphaBound (le_max_left 1 μ₀) ht (hfree G hG)
      ((hμ₀ G hG).trans (le_max_right 1 μ₀)))⟩

/-- Because every $t$-obstruction contains $K_{t,t}$ as an induced subgraph, bounding `treeMu` on
$t$-obstruction-free graphs of bounded `p` implies bounding `treeMu` (and hence `treeAlpha`) on
$K_{t,t}$-free graph classes of bounded `p`. -/
theorem bicliqueFreeBoundedParamBoundsTreeMu_of_tObstructionFree
    {p : ∀ {V : Type} [Finite V], SimpleGraph V → ℕ}
    (h : TObstructionFreeParamBoundsTreeMu p) :
    BicliqueFreeBoundedParamBoundsTreeMu p := by
  obtain ⟨μ_fn, hμ_fn⟩ := tObstructionFreeParamBoundsTreeMu_iff.mp h
  rw [bicliqueFreeBoundedParamBoundsTreeMu_iff]
  intro 𝒢 ⟨s, hs⟩ ⟨t, ht, hfree⟩
  exact hasBoundedTreeMuClass_iff.mpr ⟨μ_fn s t, fun {V} _ G hG ↦
    hμ_fn G s t ht (hs G hG) fun {W} _ H hH ↦
      (hfree G hG).mono_right (completeBipartiteGraph_isIndContained_of_isTObstruction hH)⟩

end TreewidthAndOpenProblems

/-! ### 6. Non-Degenerate Intended-Domain Joint Non-Vacuity Witness ($C_5$) -/

section NonVacuityWitness

private lemma cycleGraph_five_not_isBipartite : ¬ (SimpleGraph.cycleGraph 5).IsBipartite := by
  rintro ⟨col⟩
  have v01 := Fin.val_ne_of_ne (col.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1))
  have v12 := Fin.val_ne_of_ne (col.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 1 2))
  have v23 := Fin.val_ne_of_ne (col.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 2 3))
  have v34 := Fin.val_ne_of_ne (col.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 3 4))
  have v40 := Fin.val_ne_of_ne (col.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 4 0))
  have hc0 := (col 0).2; have hc1 := (col 1).2; have hc2 := (col 2).2
  have hc3 := (col 3).2; have hc4 := (col 4).2
  omega

private lemma cycleGraph_five_not_isChordal : ¬ (SimpleGraph.cycleGraph 5).IsChordal :=
  fun hch ↦ (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 5
    (by decide)).false SimpleGraph.Embedding.refl

private lemma cycleGraph_five_no_four_cycle_neighbors :
    ∀ u v x y : Fin 5, u ≠ v → x ≠ y →
      (SimpleGraph.cycleGraph 5).Adj u x → (SimpleGraph.cycleGraph 5).Adj u y →
      (SimpleGraph.cycleGraph 5).Adj v x → (SimpleGraph.cycleGraph 5).Adj v y → False := by
  decide

private lemma cycleGraph_five_bicliqueFree_two :
    (SimpleGraph.cycleGraph 5).IsInducedSubgraphFree
      (completeBipartiteGraph (Fin 2) (Fin 2)) :=
  (SimpleGraph.isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦
    cycleGraph_five_no_four_cycle_neighbors (f (.inl 0)) (f (.inl 1)) (f (.inr 0)) (f (.inr 1))
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))
      (f.map_adj_iff.mpr (by simp)) (f.map_adj_iff.mpr (by simp))⟩

private lemma cycleGraph_five_no_two_induced_matching_aux :
    ∀ a b c d : Fin 5,
      (SimpleGraph.cycleGraph 5).Adj a b → (SimpleGraph.cycleGraph 5).Adj c d →
      ¬ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
        ¬ (SimpleGraph.cycleGraph 5).Adj a c ∧ ¬ (SimpleGraph.cycleGraph 5).Adj a d ∧
        ¬ (SimpleGraph.cycleGraph 5).Adj b c ∧ ¬ (SimpleGraph.cycleGraph 5).Adj b d) := by
  decide

private lemma treeMu_cycleGraph_five : treeMu (SimpleGraph.cycleGraph 5) = 1 := by
  refine le_antisymm ?_ ?_
  · refine (treeMu_le_decompMatchingWidth
      (SimpleGraph.cycleGraph 5).isTreeDecomposition_trivial).trans
      (decompMatchingWidth_le_iff.mpr fun _ ↦ touchingMatchingNum_le_iff.mpr fun M hM _ ↦ ?_)
    by_contra! hgt
    let _ : Fintype M := Fintype.ofFinite M
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hgt
    obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hne_sub⟩ := hgt
    have hpair : ({e₁, e₂} : Set (Sym2 (Fin 5))) ⊆ M := fun e he ↦
      (Set.mem_insert_iff.mp he).elim (· ▸ he₁) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ he₂)
    obtain ⟨a, b, c, d, _, hac, had, hbc, hbd, _, hab_adj, hcd_adj, hnac, hnad, hnbc, hnbd⟩ :=
      SimpleGraph.exists_isInducedMatching_card_two_iff.mp
        ⟨e₁, e₂, fun h ↦ hne_sub (Subtype.ext h), hM.mono_subset hpair⟩
    exact cycleGraph_five_no_two_induced_matching_aux a b c d hab_adj hcd_adj
      ⟨hac, had, hbc, hbd, hnac, hnad, hnbc, hnbd⟩
  · refine Nat.one_le_iff_ne_zero.mpr (mt treeMu_eq_zero_iff.mp fun hbot ↦ ?_)
    have hadj : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj

private lemma cycleGraph_five_no_three_indep :
    ∀ x y z : Fin 5, ¬ (x < y ∧ y < z ∧ ¬ (SimpleGraph.cycleGraph 5).Adj x y ∧
      ¬ (SimpleGraph.cycleGraph 5).Adj x z ∧ ¬ (SimpleGraph.cycleGraph 5).Adj y z) := by
  decide

private lemma treeAlpha_cycleGraph_five : treeAlpha (SimpleGraph.cycleGraph 5) = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · refine (treeAlpha_le_indepNum (SimpleGraph.cycleGraph 5)).trans ?_
    obtain ⟨s, hs⟩ := (SimpleGraph.cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]; by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    let e : Fin 3 ↪o Fin 5 := t.orderEmbOfFin hcard
    have hmem : ∀ i : Fin 3, e i ∈ s := fun i ↦ hts (Finset.orderEmbOfFin_mem t hcard i)
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have h12 : e 1 < e 2 := e.strictMono (by decide)
    exact cycleGraph_five_no_three_indep (e 0) (e 1) (e 2)
      ⟨h01, h12, hs.isIndepSet (hmem 0) (hmem 1) h01.ne,
        hs.isIndepSet (hmem 0) (hmem 2) (h01.trans h12).ne,
        hs.isIndepSet (hmem 1) (hmem 2) h12.ne⟩
  · have hnot1 := mt treeAlpha_le_one_iff_isChordal.mp cycleGraph_five_not_isChordal; omega

/-- Non-degenerate intended-domain joint non-vacuity witness on the `5`-cycle $C_5$
(`SimpleGraph.cycleGraph 5`): $C_5$ is non-edgeless, non-complete, non-bipartite, non-chordal,
induced-$K_{2,2}$-free, satisfies `treeMu (SimpleGraph.cycleGraph 5) = 1` and
`treeAlpha (SimpleGraph.cycleGraph 5) = 2`, and strictly satisfies the upper bound
`treeAlpha (SimpleGraph.cycleGraph 5) < bicliqueTreeAlphaBound 1 2`. -/
theorem cycleGraph_five_bicliqueFree_witness :
    SimpleGraph.cycleGraph 5 ≠ ⊥ ∧
      SimpleGraph.cycleGraph 5 ≠ ⊤ ∧
      ¬ (SimpleGraph.cycleGraph 5).IsBipartite ∧
      ¬ (SimpleGraph.cycleGraph 5).IsChordal ∧
      (SimpleGraph.cycleGraph 5).IsInducedSubgraphFree
        (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      treeMu (SimpleGraph.cycleGraph 5) = 1 ∧
      treeAlpha (SimpleGraph.cycleGraph 5) = 2 ∧
      treeAlpha (SimpleGraph.cycleGraph 5) < bicliqueTreeAlphaBound 1 2 := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_, cycleGraph_five_not_isBipartite,
    cycleGraph_five_not_isChordal, cycleGraph_five_bicliqueFree_two, treeMu_cycleGraph_five,
    treeAlpha_cycleGraph_five,
    treeAlpha_lt_bicliqueTreeAlphaBound le_rfl (by decide) cycleGraph_five_bicliqueFree_two
      treeMu_cycleGraph_five.le⟩
  · have hadj : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj
  · have hnadj : ¬ (SimpleGraph.cycleGraph 5).Adj 0 2 := by decide
    rw [htop] at hnadj; exact hnadj (by decide)

end NonVacuityWitness

end Papers.arxiv_2405_04617
