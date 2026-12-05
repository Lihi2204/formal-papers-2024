module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Emanuel Juliano, Aldo
   Procacci, "A remark on the Whitney Broken Circuit Theorem", arXiv:2407.04035 (v1),
   https://arxiv.org/abs/2407.04035v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04035.PottsPolymer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Penrose Tree-Graph Identity and Scheme-Free Forest Polymer Reduction

This module develops under standard Lean axioms the Boolean subgraph interval bijection, the
Penrose tree-graph identity, and its specialization to unit negative edge weights reducing the
hard-core polymer gas partition function to a sum over scheme-free forests from Paula M. S.
Fialho, Emanuel Juliano, and Aldo Procacci, *"A remark on the Whitney Broken Circuit Theorem"*
(`arXiv:2407.04035v1`, Section 2):

1. **Chord edges and Boolean subgraph interval bijection**: disjoint decomposition of lifted
   edges `spannedEdges` and ambient `G.edgeSet` subsets `subgraphEdgesIn` across graph differences
   `g \ τ`, characterization of empty chord sets `(mτ \ τ = ⊥ ↔ mτ = τ)`, and the explicit
   equivalence `schemeIntervalEquivPowerset` between a Boolean subgraph interval
   `schemeInterval G R τ mτ` and the powerset of chord edges `(spannedEdges (mτ \ τ)).powerset`.
2. **Penrose tree-graph identity**: general commutative-ring formulation
   `penrose_identity_localScheme` for any `LocalPartitionScheme`, together with real-valued
   polymer formulations for `PartitionScheme` (`penrose_identity`, `penrose_identity_sdiff`,
   `penrose_identity_edgeSet`, and `penrose_identity_edgeSet_sdiff`).
3. **Specialization to `w_e = -1` and forest reduction**: finite set `schemeFixedTrees` of
   partition-scheme-fixed spanning trees on a polymer, alternating connected-subgraph sum
   `sum_connectedSpanningSubgraphs_neg_one_pow`, rewritten polymer activity
   `polymerActivity_eq_sum_schemeFixedTrees`, component-tree bijection
   `schemeFreeForestsEquivSigmaFixedTrees`, and polymer partition function identities
   `polymerPartition_eq_one_add_tsum_schemeFixedTrees` and
   `polymerPartition_eq_sum_schemeFreeForests`.

## Main declarations

- `Papers.arxiv_2407_04035.disjoint_spannedEdges_sdiff`,
  `Papers.arxiv_2407_04035.spannedEdges_eq_disjUnion_sdiff`,
  `Papers.arxiv_2407_04035.spannedEdges_sdiff`,
  `Papers.arxiv_2407_04035.subgraphEdgesIn_sdiff`,
  `Papers.arxiv_2407_04035.spannedEdges_sdiff_eq_empty_iff`,
  `Papers.arxiv_2407_04035.schemeIntervalEquivPowerset`
- `Papers.arxiv_2407_04035.penrose_identity_localScheme`,
  `Papers.arxiv_2407_04035.penrose_identity_localScheme_edgeSet`,
  `Papers.arxiv_2407_04035.penrose_identity`,
  `Papers.arxiv_2407_04035.penrose_identity_sdiff`,
  `Papers.arxiv_2407_04035.penrose_identity_edgeSet`,
  `Papers.arxiv_2407_04035.penrose_identity_edgeSet_sdiff`
- `Papers.arxiv_2407_04035.schemeFixedTrees`,
  `Papers.arxiv_2407_04035.sum_connectedSpanningSubgraphs_neg_one_pow`,
  `Papers.arxiv_2407_04035.polymerActivity_eq_sum_schemeFixedTrees`,
  `Papers.arxiv_2407_04035.polymerPartition_eq_one_add_tsum_schemeFixedTrees`,
  `Papers.arxiv_2407_04035.schemeFreeForestsEquivSigmaFixedTrees`,
  `Papers.arxiv_2407_04035.polymerPartition_eq_sum_schemeFreeForests`

## Source correspondence

- `main.tex` (`arXiv:2407.04035v1`, Section 2, lines 512–550):
  - Proposition 2.2, `(2.7)` (lines 512–522):
    `disjoint_spannedEdges_sdiff`, `spannedEdges_eq_disjUnion_sdiff`, `spannedEdges_sdiff`,
    `subgraphEdgesIn_sdiff`, `schemeIntervalEquivPowerset`, `penrose_identity_localScheme`,
    `penrose_identity`, `penrose_identity_sdiff`, `penrose_identity_edgeSet`,
    `penrose_identity_edgeSet_sdiff`
  - Lines 526–534 and `(2.8)`: `spannedEdges_sdiff_eq_empty_iff`,
    `schemeFixedTrees`, `sum_connectedSpanningSubgraphs_neg_one_pow`,
    `sum_connectedSpanningSubgraphs_neg_one_pow_eq_card`
  - Lines 535–540 and `(2.9)`: `polymerActivity_eq_sum_schemeFixedTrees`
  - Lines 541–550 and `(2.10)`:
    `polymerPartition_eq_sum_polymerGasConfigs_schemeFixedTrees`,
    `polymerPartition_eq_one_add_tsum_schemeFixedTrees`,
    `schemeFreeForestsEquivSigmaFixedTrees`, `polymerPartition_eq_sum_schemeFreeForests`,
    `sum_schemeFreeForests_eq_one_add_erase_empty`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04035

/-! ### 1. Chord edges and Boolean subgraph interval bijection -/

/-- Lifted edges of `τ` and of the chord graph `g \ τ` are disjoint. -/
theorem disjoint_spannedEdges_sdiff {V : Type*} {R : Finset V} (τ g : SimpleGraph R) :
    Disjoint (spannedEdges τ) (spannedEdges (g \ τ)) := by
  rw [Finset.disjoint_left]
  intro e heτ heg
  obtain ⟨e₁, he₁, rfl⟩ := mem_spannedEdges.mp heτ
  obtain ⟨e₂, he₂, hmap⟩ := mem_spannedEdges.mp heg
  have heq : e₂ = e₁ := Sym2.map.injective Subtype.val_injective hmap
  subst heq
  induction e₂ with | h x y =>
    exact ((SimpleGraph.sdiff_adj g τ x y).mp ((g \ τ).mem_edgeSet.mp he₂)).2
      (τ.mem_edgeSet.mp he₁)

/-- When `τ ≤ g`, `spannedEdges g` decomposes as the disjoint union of `spannedEdges τ` and
`spannedEdges (g \ τ)`. -/
theorem spannedEdges_eq_disjUnion_sdiff {V : Type*} {R : Finset V} {τ g : SimpleGraph R}
    (h : τ ≤ g) :
    spannedEdges g =
      (spannedEdges τ).disjUnion (spannedEdges (g \ τ)) (disjoint_spannedEdges_sdiff τ g) := by
  ext e
  rw [Finset.mem_disjUnion, mem_spannedEdges, mem_spannedEdges, mem_spannedEdges]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := hmem
    induction e' with | h x y =>
      have hg : g.Adj x y := g.mem_edgeSet.mp he'
      by_cases hτ : τ.Adj x y
      · exact .inl ⟨s(x, y), τ.mem_edgeSet.mpr hτ, rfl⟩
      · exact .inr ⟨s(x, y),
          (g \ τ).mem_edgeSet.mpr ((SimpleGraph.sdiff_adj g τ x y).mpr ⟨hg, hτ⟩), rfl⟩
  · rcases hmem with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact ⟨e', SimpleGraph.edgeSet_mono h he', rfl⟩
    · exact ⟨e', SimpleGraph.edgeSet_mono sdiff_le he', rfl⟩

/-- With decidable vertex equality, `spannedEdges` commutes with graph difference. -/
@[simp] theorem spannedEdges_sdiff {V : Type*} [DecidableEq V] {R : Finset V}
    (g₁ g₂ : SimpleGraph R) :
    spannedEdges (g₁ \ g₂) = spannedEdges g₁ \ spannedEdges g₂ := by
  ext e
  rw [Finset.mem_sdiff, mem_spannedEdges, mem_spannedEdges, mem_spannedEdges]
  refine ⟨fun hmem ↦ ?_, fun ⟨hmem, hnot⟩ ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := hmem
    induction e' with | h x y =>
      obtain ⟨h₁, h₂⟩ := (SimpleGraph.sdiff_adj g₁ g₂ x y).mp ((g₁ \ g₂).mem_edgeSet.mp he')
      refine ⟨⟨s(x, y), g₁.mem_edgeSet.mpr h₁, rfl⟩, fun ⟨e'', he'', hmap⟩ ↦ h₂ ?_⟩
      have heq : e'' = s(x, y) := Sym2.map.injective Subtype.val_injective hmap
      exact g₂.mem_edgeSet.mp (heq ▸ he'')
  · obtain ⟨e', he'₁, rfl⟩ := hmem
    induction e' with | h x y =>
      have h₁ : g₁.Adj x y := g₁.mem_edgeSet.mp he'₁
      have h₂ : ¬ g₂.Adj x y := fun hg₂ ↦ hnot ⟨s(x, y), g₂.mem_edgeSet.mpr hg₂, rfl⟩
      exact ⟨s(x, y),
        (g₁ \ g₂).mem_edgeSet.mpr ((SimpleGraph.sdiff_adj g₁ g₂ x y).mpr ⟨h₁, h₂⟩), rfl⟩

/-- Ambient edge sets `subgraphEdgesIn G τ` and `subgraphEdgesIn G (g \ τ)` are disjoint. -/
theorem disjoint_subgraphEdgesIn_sdiff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Finset V} (τ g : SimpleGraph R) :
    Disjoint (subgraphEdgesIn G τ) (subgraphEdgesIn G (g \ τ)) := by
  rw [Finset.disjoint_left]
  intro e heτ heg
  exact Finset.disjoint_left.mp (disjoint_spannedEdges_sdiff τ g)
    (mem_subgraphEdgesIn.mp heτ) (mem_subgraphEdgesIn.mp heg)

/-- With decidable equality on `G.edgeSet`, `subgraphEdgesIn G` commutes with graph difference. -/
@[simp] theorem subgraphEdgesIn_sdiff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableEq G.edgeSet] {R : Finset V} (g₁ g₂ : SimpleGraph R) :
    subgraphEdgesIn G (g₁ \ g₂) = subgraphEdgesIn G g₁ \ subgraphEdgesIn G g₂ := by
  classical
  ext e
  rw [Finset.mem_sdiff, mem_subgraphEdgesIn, mem_subgraphEdgesIn, mem_subgraphEdgesIn,
    spannedEdges_sdiff, Finset.mem_sdiff]

/-- When `τ ≤ mτ`, the chord edge set `spannedEdges (mτ \ τ)` is empty if and only if `mτ = τ`. -/
theorem spannedEdges_sdiff_eq_empty_iff {V : Type*} {R : Finset V} {τ mτ : SimpleGraph R}
    (h : τ ≤ mτ) :
    spannedEdges (mτ \ τ) = ∅ ↔ mτ = τ := by
  rw [← spannedEdges_bot, spannedEdges_inj]
  refine ⟨fun hbot ↦ le_antisymm (fun x y hmτ ↦ ?_) h, fun heq ↦ ?_⟩
  · by_contra hτ
    have hadj : (mτ \ τ).Adj x y := (SimpleGraph.sdiff_adj mτ τ x y).mpr ⟨hmτ, hτ⟩
    rw [hbot] at hadj
    exact hadj
  · subst heq
    ext x y
    simp

private def chordGraph {V : Type*} (R : Finset V) (S : Finset (Sym2 V)) : SimpleGraph R :=
  SimpleGraph.fromEdgeSet {e : Sym2 R | Sym2.map Subtype.val e ∈ S}

private lemma chordGraph_adj {V : Type*} {R : Finset V} {S : Finset (Sym2 V)} {x y : R} :
    (chordGraph R S).Adj x y ↔ s(x.1, y.1) ∈ S ∧ x ≠ y := by
  simp [chordGraph, SimpleGraph.fromEdgeSet_adj]

private lemma chordGraph_le_of_subset_spannedEdges {V : Type*} {R : Finset V}
    {h : SimpleGraph R} {S : Finset (Sym2 V)} (hS : S ⊆ spannedEdges h) :
    chordGraph R S ≤ h := by
  intro x y hadj
  obtain ⟨hmem, -⟩ := chordGraph_adj.mp hadj
  obtain ⟨e', he', hmap⟩ := mem_spannedEdges.mp (hS hmem)
  have heq : e' = s(x, y) := Sym2.map.injective Subtype.val_injective hmap
  exact h.mem_edgeSet.mp (heq ▸ he')

private lemma sup_chordGraph_sdiff {V : Type*} {R : Finset V} {τ mτ : SimpleGraph R}
    {S : Finset (Sym2 V)} (hS : S ⊆ spannedEdges (mτ \ τ)) :
    (τ ⊔ chordGraph R S) \ τ = chordGraph R S := by
  have hle : chordGraph R S ≤ mτ \ τ := chordGraph_le_of_subset_spannedEdges hS
  ext x y
  rw [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
  refine ⟨fun ⟨hor, hnτ⟩ ↦ hor.resolve_left hnτ, fun hc ↦ ⟨.inr hc, ?_⟩⟩
  exact ((SimpleGraph.sdiff_adj mτ τ x y).mp (hle hc)).2

private lemma spannedEdges_chordGraph {V : Type*} {R : Finset V} {h : SimpleGraph R}
    {S : Finset (Sym2 V)} (hS : S ⊆ spannedEdges h) :
    spannedEdges (chordGraph R S) = S := by
  ext e
  rw [mem_spannedEdges]
  refine ⟨fun hmem ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := hmem
    induction e' with | h x y =>
      exact (chordGraph_adj.mp ((chordGraph R S).mem_edgeSet.mp he')).1
  · obtain ⟨e', he', rfl⟩ := mem_spannedEdges.mp (hS he)
    induction e' with | h x y =>
      have hadj : h.Adj x y := h.mem_edgeSet.mp he'
      exact ⟨s(x, y), (chordGraph R S).mem_edgeSet.mpr (chordGraph_adj.mpr ⟨he, hadj.ne⟩), rfl⟩

private lemma chordGraph_spannedEdges {V : Type*} {R : Finset V} (h : SimpleGraph R) :
    chordGraph R (spannedEdges h) = h := by
  ext x y
  rw [chordGraph_adj]
  refine ⟨fun ⟨hmem, _⟩ ↦ ?_, fun hadj ↦
    ⟨mem_spannedEdges.mpr ⟨s(x, y), h.mem_edgeSet.mpr hadj, rfl⟩, hadj.ne⟩⟩
  obtain ⟨e', he', hmap⟩ := mem_spannedEdges.mp hmem
  have heq : e' = s(x, y) := Sym2.map.injective Subtype.val_injective hmap
  exact h.mem_edgeSet.mp (heq ▸ he')

/-- **Boolean subgraph interval bijection**: for `τ ∈ spanningTrees G R` and
`mτ ∈ connectedSpanningSubgraphs G R` with `τ ≤ mτ`, the interval `schemeInterval G R τ mτ`
is in canonical bijection with `(spannedEdges (mτ \ τ)).powerset` via `g ↦ spannedEdges (g \ τ)`.
-/
noncomputable def schemeIntervalEquivPowerset {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ) :
    schemeInterval G R τ mτ ≃ (spannedEdges (mτ \ τ)).powerset where
  toFun g :=
    ⟨spannedEdges (g.1 \ τ), Finset.mem_powerset.mpr <|
      spannedEdges_subset_iff_le.mpr <|
        sdiff_le_sdiff_right ((mem_schemeInterval_iff_le hτ hmτ).mp g.2).2⟩
  invFun S :=
    ⟨τ ⊔ chordGraph R S.1, (mem_schemeInterval_iff_le hτ hmτ).mpr
      ⟨le_sup_left, sup_le hle <|
        (chordGraph_le_of_subset_spannedEdges (Finset.mem_powerset.mp S.2)).trans sdiff_le⟩⟩
  left_inv g := by
    obtain ⟨h₁, _⟩ := (mem_schemeInterval_iff_le hτ hmτ).mp g.2
    ext x y
    change (τ ⊔ chordGraph R (spannedEdges (g.1 \ τ))).Adj x y ↔ g.1.Adj x y
    rw [chordGraph_spannedEdges, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    exact ⟨fun h ↦ h.elim (fun hτxy ↦ h₁ hτxy) (fun hgxy ↦ hgxy.1),
      fun hgxy ↦ by by_cases hτxy : τ.Adj x y; exacts [.inl hτxy, .inr ⟨hgxy, hτxy⟩]⟩
  right_inv S := by
    have hS : S.1 ⊆ spannedEdges (mτ \ τ) := Finset.mem_powerset.mp S.2
    apply Subtype.ext
    change spannedEdges ((τ ⊔ chordGraph R S.1) \ τ) = S.1
    rw [sup_chordGraph_sdiff hS, spannedEdges_chordGraph hS]

/-- Underlying chord edge subset assigned by `schemeIntervalEquivPowerset`. -/
@[simp] theorem schemeIntervalEquivPowerset_apply_coe {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ)
    (g : schemeInterval G R τ mτ) :
    ((schemeIntervalEquivPowerset hτ hmτ hle g) : Finset (Sym2 V)) =
      spannedEdges (g.1 \ τ) := by rfl

/-- For `g : schemeInterval G R τ mτ`, `spannedEdges τ` and
`(schemeIntervalEquivPowerset hτ hmτ hle g).1` are disjoint. -/
theorem disjoint_spannedEdges_schemeIntervalEquivPowerset {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ)
    (g : schemeInterval G R τ mτ) :
    Disjoint (spannedEdges τ) (schemeIntervalEquivPowerset hτ hmτ hle g).1 :=
  disjoint_spannedEdges_sdiff τ g.1

/-- For `g : schemeInterval G R τ mτ`, `spannedEdges g.1` is the disjoint union of
`spannedEdges τ` and `(schemeIntervalEquivPowerset hτ hmτ hle g).1`. -/
theorem spannedEdges_eq_disjUnion_schemeIntervalEquivPowerset {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ)
    (g : schemeInterval G R τ mτ) :
    spannedEdges g.1 =
      (spannedEdges τ).disjUnion (schemeIntervalEquivPowerset hτ hmτ hle g).1
        (disjoint_spannedEdges_schemeIntervalEquivPowerset hτ hmτ hle g) :=
  spannedEdges_eq_disjUnion_sdiff ((mem_schemeInterval_iff_le hτ hmτ).mp g.2).1

/-- Lifted edges of `(schemeIntervalEquivPowerset hτ hmτ hle).symm S` decompose as the disjoint
union of `spannedEdges τ` and `S.1`. -/
@[simp] theorem spannedEdges_schemeIntervalEquivPowerset_symm {V : Type*} {G : SimpleGraph V}
    {R : Finset V} {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ)
    (S : (spannedEdges (mτ \ τ)).powerset) :
    spannedEdges ((schemeIntervalEquivPowerset hτ hmτ hle).symm S).1 =
      (spannedEdges τ).disjUnion S.1
        ((disjoint_spannedEdges_sdiff τ mτ).mono_right (Finset.mem_powerset.mp S.2)) := by
  have heq := spannedEdges_eq_disjUnion_schemeIntervalEquivPowerset hτ hmτ hle
    ((schemeIntervalEquivPowerset hτ hmτ hle).symm S)
  rw [heq]
  ext e
  simp only [Finset.mem_disjUnion, Equiv.apply_symm_apply]

/-- Cardinality of a Boolean subgraph interval `schemeInterval G R τ mτ`. -/
theorem card_schemeInterval {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {τ mτ : SimpleGraph R} (hτ : τ ∈ spanningTrees G R)
    (hmτ : mτ ∈ connectedSpanningSubgraphs G R) (hle : τ ≤ mτ) :
    (schemeInterval G R τ mτ).card = 2 ^ (spannedEdges (mτ \ τ)).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (schemeIntervalEquivPowerset hτ hmτ hle),
    Fintype.card_coe, Finset.card_powerset]

/-! ### 2. Penrose tree-graph identity -/

private lemma sum_powerset_prod_eq_prod_one_add {α A : Type*} [CommSemiring A] (E : Finset α)
    (w : α → A) :
    ∑ S ∈ E.powerset, ∏ e ∈ S, w e = ∏ e ∈ E, (1 + w e) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, add_mul, one_mul, ← ih]
    · congr 1
      rw [Finset.sum_image
        (fun x hx y hy hxy ↦ Finset.insert_erase_invOn.2.injOn
          (fun h ↦ ha (Finset.mem_powerset.mp hx h))
          (fun h ↦ ha (Finset.mem_powerset.mp hy h)) hxy), Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦
        Finset.prod_insert (fun h ↦ ha (Finset.mem_powerset.mp hS h))
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hS₂
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a _))

/-- **Penrose tree-graph identity (general local partition scheme form)**: for any commutative
ring `A`, local partition scheme `m : LocalPartitionScheme G R`, and edge weights
`w : Sym2 V → A`, the sum of `∏ e ∈ spannedEdges g, w e` over
`g ∈ connectedSpanningSubgraphs G R` factors over `τ : spanningTrees G R` as
`(∏ e ∈ spannedEdges τ.1, w e) * ∏ e ∈ spannedEdges ((m τ).1 \ τ.1), (1 + w e)`. -/
theorem penrose_identity_localScheme {V A : Type*} [CommRing A] {G : SimpleGraph V}
    {R : Finset V} (m : LocalPartitionScheme G R) (w : Sym2 V → A) :
    ∑ g ∈ connectedSpanningSubgraphs G R, ∏ e ∈ spannedEdges g, w e =
      ∑ τ : spanningTrees G R,
        (∏ e ∈ spannedEdges τ.1, w e) *
          ∏ e ∈ spannedEdges ((m τ).1 \ τ.1), (1 + w e) := by
  rw [m.sum_connectedSpanningSubgraphs]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  let eqv := schemeIntervalEquivPowerset τ.2 (m τ).2 (m.tree_le τ)
  rw [← Finset.sum_coe_sort (schemeInterval G R τ.1 (m τ).1),
    Fintype.sum_equiv eqv _
      (fun S ↦ (∏ e ∈ spannedEdges τ.1, w e) * ∏ e ∈ S.1, w e)]
  · rw [Finset.sum_coe_sort ((spannedEdges ((m τ).1 \ τ.1)).powerset)
        (fun S ↦ (∏ e ∈ spannedEdges τ.1, w e) * ∏ e ∈ S, w e),
      ← Finset.mul_sum, sum_powerset_prod_eq_prod_one_add]
  · intro g
    have hdisj :=
      spannedEdges_eq_disjUnion_schemeIntervalEquivPowerset τ.2 (m τ).2 (m.tree_le τ) g
    change ∏ e ∈ spannedEdges g.1, w e =
      (∏ e ∈ spannedEdges τ.1, w e) * ∏ e ∈ (eqv g).1, w e
    rw [hdisj, Finset.prod_disjUnion]

/-- General local partition scheme Penrose identity over `G.edgeSet`-indexed weights in any
commutative ring `A`. -/
theorem penrose_identity_localScheme_edgeSet {V A : Type*} [Fintype V] [CommRing A]
    {G : SimpleGraph V} {R : Finset V} (m : LocalPartitionScheme G R) (w : G.edgeSet → A) :
    ∑ g ∈ connectedSpanningSubgraphs G R, ∏ e ∈ subgraphEdgesIn G g, w e =
      ∑ τ : spanningTrees G R,
        (∏ e ∈ subgraphEdgesIn G τ.1, w e) *
          ∏ e ∈ subgraphEdgesIn G ((m τ).1 \ τ.1), (1 + w e) := by
  classical
  let w' : Sym2 V → A := fun e ↦ if he : e ∈ G.edgeSet then w ⟨e, he⟩ else 0
  have hprod : ∀ {h : SimpleGraph R}, h ≤ inducedGraph G R → ∀ f : A → A,
      ∏ e ∈ spannedEdges h, f (w' e) = ∏ e ∈ subgraphEdgesIn G h, f (w e) := by
    intro h hh f
    rw [← map_val_subgraphEdgesIn_of_le hh, Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp [w', e.2]
  have hlhs : ∑ g ∈ connectedSpanningSubgraphs G R, ∏ e ∈ subgraphEdgesIn G g, w e =
      ∑ g ∈ connectedSpanningSubgraphs G R, ∏ e ∈ spannedEdges g, w' e :=
    Finset.sum_congr rfl fun g hg ↦
      (hprod (mem_connectedSpanningSubgraphs.mp hg).1 (fun x ↦ x)).symm
  rw [hlhs, penrose_identity_localScheme m w']
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hτle : τ.1 ≤ inducedGraph G R := (mem_spanningTrees.mp τ.2).1
  have hsle : (m τ).1 \ τ.1 ≤ inducedGraph G R :=
    sdiff_le.trans (mem_connectedSpanningSubgraphs.mp (m τ).2).1
  rw [hprod hτle (fun x ↦ x), hprod hsle (fun x ↦ 1 + x)]

/-- **Penrose tree-graph identity**: for any partition scheme `m` in `G`, real edge weights
`w : Sym2 V → ℝ`, and polymer `R : polymers G`,
`∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ spannedEdges g, w e` equals
`∑ τ : spanningTrees G R.1, (∏ e ∈ spannedEdges τ.1, w e) * ∏ e ∈ spannedEdges ((m R τ).1 \ τ.1),
(1 + w e)`. -/
theorem penrose_identity {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : PartitionScheme G) (w : Sym2 V → ℝ) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ spannedEdges g, w e =
      ∑ τ : spanningTrees G R.1,
        (∏ e ∈ spannedEdges τ.1, w e) *
          ∏ e ∈ spannedEdges ((m R τ).1 \ τ.1), (1 + w e) :=
  penrose_identity_localScheme (m R) w

/-- Explicit set-difference form of the Penrose tree-graph identity over `Sym2 V`-indexed real
weights when `V` has decidable equality. -/
theorem penrose_identity_sdiff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (m : PartitionScheme G) (w : Sym2 V → ℝ) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ spannedEdges g, w e =
      ∑ τ : spanningTrees G R.1,
        (∏ e ∈ spannedEdges τ.1, w e) *
          ∏ e ∈ spannedEdges (m R τ).1 \ spannedEdges τ.1, (1 + w e) := by
  simpa only [spannedEdges_sdiff] using penrose_identity m w R

/-- **Penrose tree-graph identity (`G.edgeSet` weights)**: for any partition scheme `m` in `G`,
real weights `w : G.edgeSet → ℝ` indexed by the edges of `G`, and polymer `R : polymers G`,
`∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ subgraphEdgesIn G g, w e` equals
`∑ τ : spanningTrees G R.1, (∏ e ∈ subgraphEdgesIn G τ.1, w e) *
∏ e ∈ subgraphEdgesIn G ((m R τ).1 \ τ.1), (1 + w e)`. -/
theorem penrose_identity_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : PartitionScheme G) (w : G.edgeSet → ℝ) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ subgraphEdgesIn G g, w e =
      ∑ τ : spanningTrees G R.1,
        (∏ e ∈ subgraphEdgesIn G τ.1, w e) *
          ∏ e ∈ subgraphEdgesIn G ((m R τ).1 \ τ.1), (1 + w e) :=
  penrose_identity_localScheme_edgeSet (m R) w

/-- Explicit set-difference form of the `G.edgeSet`-indexed Penrose tree-graph identity when
`G.edgeSet` has decidable equality. -/
theorem penrose_identity_edgeSet_sdiff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableEq G.edgeSet] (m : PartitionScheme G) (w : G.edgeSet → ℝ) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, ∏ e ∈ subgraphEdgesIn G g, w e =
      ∑ τ : spanningTrees G R.1,
        (∏ e ∈ subgraphEdgesIn G τ.1, w e) *
          ∏ e ∈ subgraphEdgesIn G (m R τ).1 \ subgraphEdgesIn G τ.1, (1 + w e) := by
  simpa only [subgraphEdgesIn_sdiff] using penrose_identity_edgeSet m w R

/-! ### 3. Specialization to unit negative weights and scheme-free forests -/

/-- Finite set of spanning trees `τ` of `inducedGraph G R.1` fixed by the partition scheme `m`
(`(m R τ).1 = τ.1`). -/
noncomputable def schemeFixedTrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : PartitionScheme G) (R : polymers G) : Finset (spanningTrees G R.1) :=
  have _ : DecidablePred (fun τ : spanningTrees G R.1 ↦ (m R τ).1 = τ.1) :=
    Classical.decPred _
  Finset.univ.filter (fun τ ↦ (m R τ).1 = τ.1)

/-- Definitional unfolding of `schemeFixedTrees`. -/
theorem schemeFixedTrees_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : PartitionScheme G) (R : polymers G) :
    schemeFixedTrees m R =
      have _ : DecidablePred (fun τ : spanningTrees G R.1 ↦ (m R τ).1 = τ.1) :=
        Classical.decPred _
      Finset.univ.filter (fun τ ↦ (m R τ).1 = τ.1) := by rfl

/-- Membership in `schemeFixedTrees m R` holds if and only if `(m R τ).1 = τ.1`. -/
@[simp, grind =] theorem mem_schemeFixedTrees {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m : PartitionScheme G} {R : polymers G} {τ : spanningTrees G R.1} :
    τ ∈ schemeFixedTrees m R ↔ (m R τ).1 = τ.1 := by
  classical
  simp [schemeFixedTrees]

/-- On an acyclic graph `G`, every polymer spanning tree is fixed by `acyclicPartitionScheme hG`.
-/
@[simp] theorem schemeFixedTrees_acyclicPartitionScheme {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (R : polymers G) :
    schemeFixedTrees (acyclicPartitionScheme hG) R = Finset.univ := by
  ext τ
  simp

/-- **Alternating connected-subgraph sum identity**: specializing the Penrose identity to
`w_e = -1` kills all trees with `(m R τ).1 ≠ τ.1` and evaluates
`∑ g ∈ connectedSpanningSubgraphs G R.1, (-1) ^ (spannedEdges g).card` to
`(-1) ^ (R.1.card - 1) * ∑ _τ ∈ schemeFixedTrees m R, 1`. -/
theorem sum_connectedSpanningSubgraphs_neg_one_pow {V A : Type*} [Fintype V] [CommRing A]
    {G : SimpleGraph V} (m : PartitionScheme G) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, (-1 : A) ^ (spannedEdges g).card =
      (-1 : A) ^ (R.1.card - 1) * ∑ _τ ∈ schemeFixedTrees m R, (1 : A) := by
  classical
  have hpen := penrose_identity_localScheme (m R) (fun _ ↦ (-1 : A))
  simp only [Finset.prod_const, add_neg_cancel] at hpen
  rw [hpen]
  have hterm : ∀ τ : spanningTrees G R.1,
      (-1 : A) ^ (spannedEdges τ.1).card * (0 : A) ^ (spannedEdges ((m R τ).1 \ τ.1)).card =
        if τ ∈ schemeFixedTrees m R then (-1 : A) ^ (R.1.card - 1) * (1 : A) else 0 := by
    intro τ
    split_ifs with hmem
    · have hfix : (m R τ).1 = τ.1 := mem_schemeFixedTrees.mp hmem
      have hempty : spannedEdges ((m R τ).1 \ τ.1) = ∅ :=
        (spannedEdges_sdiff_eq_empty_iff ((m R).tree_le τ)).mpr hfix
      have hcard : (spannedEdges τ.1).card = R.1.card - 1 :=
        card_spannedEdges_of_isTree (mem_spanningTrees.mp τ.2).2
      rw [hempty, Finset.card_empty, pow_zero, hcard]
    · have hfix : (m R τ).1 ≠ τ.1 := fun hf ↦ hmem (mem_schemeFixedTrees.mpr hf)
      have hne : spannedEdges ((m R τ).1 \ τ.1) ≠ ∅ := fun hemp ↦
        hfix ((spannedEdges_sdiff_eq_empty_iff ((m R).tree_le τ)).mp hemp)
      have hpos : (spannedEdges ((m R τ).1 \ τ.1)).card ≠ 0 :=
        Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [zero_pow hpos, mul_zero]
  rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ schemeFixedTrees m R) = schemeFixedTrees m R := by
    ext τ
    simp
  rw [hfilt, ← Finset.mul_sum]

/-- Cardinality form of `sum_connectedSpanningSubgraphs_neg_one_pow`. -/
theorem sum_connectedSpanningSubgraphs_neg_one_pow_eq_card {V A : Type*} [Fintype V] [CommRing A]
    {G : SimpleGraph V} (m : PartitionScheme G) (R : polymers G) :
    ∑ g ∈ connectedSpanningSubgraphs G R.1, (-1 : A) ^ (spannedEdges g).card =
      (-1 : A) ^ (R.1.card - 1) * ((schemeFixedTrees m R).card : A) := by
  rw [sum_connectedSpanningSubgraphs_neg_one_pow m R, Finset.sum_const, nsmul_one]

/-- **Polymer activity over scheme-fixed spanning trees**: for any partition scheme `m`, polymer
`R : polymers G`, and nonzero parameter `q ≠ 0` in a field `K`,
`polymerActivity G R.1 q = ∑ τ ∈ schemeFixedTrees m R, (-1 / q) ^ (spannedEdges τ.1).card`. -/
theorem polymerActivity_eq_sum_schemeFixedTrees {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} (m : PartitionScheme G) (R : polymers G) {q : K} (hq : q ≠ 0) :
    polymerActivity G R.1 q =
      ∑ τ ∈ schemeFixedTrees m R, (-1 / q) ^ (spannedEdges τ.1).card := by
  rw [polymerActivity_def, sum_connectedSpanningSubgraphs_neg_one_pow m R, ← mul_assoc]
  have hqn : q ^ (R.1.card - 1) ≠ 0 := pow_ne_zero _ hq
  have hpow : (1 / q ^ (R.1.card - 1)) * (-1 : K) ^ (R.1.card - 1) =
      (-1 / q) ^ (R.1.card - 1) := by
    refine mul_right_cancel₀ hqn ?_
    calc
      (1 / q ^ (R.1.card - 1)) * (-1 : K) ^ (R.1.card - 1) * q ^ (R.1.card - 1)
          = (1 / q ^ (R.1.card - 1) * q ^ (R.1.card - 1)) * (-1 : K) ^ (R.1.card - 1) := by ring
      _ = (-1 : K) ^ (R.1.card - 1) := by rw [one_div_mul_cancel hqn, one_mul]
      _ = (-1 / q * q) ^ (R.1.card - 1) := by rw [div_mul_cancel₀ (-1 : K) hq]
      _ = (-1 / q) ^ (R.1.card - 1) * q ^ (R.1.card - 1) := mul_pow _ _ _
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [mul_one, card_spannedEdges_of_isTree (mem_spanningTrees.mp τ.2).2]

/-- Finite-sum representation of `polymerPartition G q` over hard-core polymer configurations
with each polymer activity expanded over `schemeFixedTrees`. -/
theorem polymerPartition_eq_sum_polymerGasConfigs_schemeFixedTrees {V K : Type*} [Fintype V]
    [Field K] {G : SimpleGraph V} (m : PartitionScheme G) {q : K} (hq : q ≠ 0) :
    polymerPartition G q =
      ∑ S : polymerGasConfigs G,
        ∏ R : S.1,
          ∑ τ ∈ schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩,
            (-1 / q) ^ (spannedEdges τ.1).card := by
  rw [polymerPartition_eq_sum_polymerGasConfigs, ← Finset.sum_coe_sort (polymerGasConfigs G)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_coe_sort S.1]
  refine Finset.prod_congr rfl fun R _ ↦ ?_
  exact polymerActivity_eq_sum_schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩ hq

/-- **Cluster-series representation of `polymerPartition` over scheme-fixed trees**: over any
field `K` equipped with a topology and `q ≠ 0`, `polymerPartition G q` equals `1` plus the
`k ≥ 1` polymer-cluster series of products of sums over `schemeFixedTrees`. -/
theorem polymerPartition_eq_one_add_tsum_schemeFixedTrees {V K : Type*} [Fintype V]
    [Field K] [TopologicalSpace K] {G : SimpleGraph V} (m : PartitionScheme G)
    {q : K} (hq : q ≠ 0) :
    polymerPartition G q =
      1 + ∑' k : {k : ℕ // 1 ≤ k},
        ∑ S ∈ ((polymerGasConfigs G).filter (fun S ↦ S.card = k.1)).attach,
          ∏ R ∈ S.1.attach,
            ∑ τ ∈ schemeFixedTrees m
                ⟨R.1, (mem_polymerGasConfigs.mp (Finset.mem_filter.mp S.2).1).1 R.2⟩,
              (-1 / q) ^ (spannedEdges τ.1).card := by
  rw [polymerPartition_eq_one_add_tsum]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_attach]
  refine Finset.prod_congr rfl fun R _ ↦ ?_
  exact polymerActivity_eq_sum_schemeFixedTrees m
    ⟨R.1, (mem_polymerGasConfigs.mp (Finset.mem_filter.mp S.2).1).1 R.2⟩ hq

/-- **Component-tree bijection for scheme-free forests**: canonical equivalence between
`schemeFreeForests G m` and pairs `(S, τ)` consisting of a hard-core polymer configuration
`S : polymerGasConfigs G` and a choice of `m`-fixed spanning tree
`τ R : schemeFixedTrees m ⟨R.1, ...⟩` on each polymer `R : S.1`. -/
noncomputable def schemeFreeForestsEquivSigmaFixedTrees {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    schemeFreeForests G m ≃
      (S : polymerGasConfigs G) ×
        (∀ R : S.1, schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩) where
  toFun F :=
    let F' : forests G := ⟨F.1, schemeFreeForests_subset_forests G m F.2⟩
    let p := forestsEquivSigmaPolymerTrees G F'
    ⟨p.1, fun R ↦ ⟨p.2 R, mem_schemeFixedTrees.mpr <|
      (mem_schemeFreeForests_iff_forall_sigma m F').mp F.2 R⟩⟩
  invFun p :=
    ⟨((forestsEquivSigmaPolymerTrees G).symm ⟨p.1, fun R ↦ (p.2 R).1⟩).1,
      (mem_schemeFreeForests_forestsEquivSigmaPolymerTrees_symm m p.1
        (fun R ↦ (p.2 R).1)).mpr fun R ↦ mem_schemeFixedTrees.mp (p.2 R).2⟩
  left_inv F := by
    apply Subtype.ext
    exact congrArg (Subtype.val : forests G → Finset (Sym2 V))
      ((forestsEquivSigmaPolymerTrees G).symm_apply_apply
        ⟨F.1, schemeFreeForests_subset_forests G m F.2⟩)
  right_inv := fun ⟨S, τ⟩ ↦ by
    have hsymm := (forestsEquivSigmaPolymerTrees G).apply_symm_apply ⟨S, fun R ↦ (τ R).1⟩
    have hS : (forestsEquivSigmaPolymerTrees G
        ((forestsEquivSigmaPolymerTrees G).symm ⟨S, fun R ↦ (τ R).1⟩)).1 = S :=
      congrArg Sigma.fst hsymm
    have hsig :
        ∀ (S' : polymerGasConfigs G) (hSS' : S' = S)
          (τ' : ∀ R : S'.1, schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S'.2).1 R.2⟩),
          (∀ (R : Finset V) (hR' : R ∈ S'.1) (hR : R ∈ S.1),
            (τ' ⟨R, hR'⟩).1.1 = (τ ⟨R, hR⟩).1.1) →
          (⟨S', τ'⟩ :
            (S : polymerGasConfigs G) ×
              (∀ R : S.1, schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩)) =
            ⟨S, τ⟩ := by
      rintro _ rfl τ' hτ'
      congr 1
      funext ⟨R, hR⟩
      exact Subtype.ext (Subtype.ext (hτ' R hR hR))
    refine hsig _ hS _ fun R hR' hR ↦ ?_
    have hfun : ∀ (p q : (S : polymerGasConfigs G) × (∀ R : S.1, spanningTrees G R.1))
        (hpq : p = q) (hRp : R ∈ p.1.1) (hRq : R ∈ q.1.1),
        (p.2 ⟨R, hRp⟩).1 = (q.2 ⟨R, hRq⟩).1 := by
      rintro _ _ rfl hRp hRq
      rfl
    exact hfun _ _ hsymm hR' hR

/-- First projection of `schemeFreeForestsEquivSigmaFixedTrees G m F`. -/
@[simp] theorem schemeFreeForestsEquivSigmaFixedTrees_fst {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) (F : schemeFreeForests G m) :
    ((schemeFreeForestsEquivSigmaFixedTrees G m F).1 : Finset (Finset V)) =
      nontrivialComponentSets F.1 :=
  forestsEquivSigmaPolymerTrees_fst G ⟨F.1, schemeFreeForests_subset_forests G m F.2⟩

/-- Edge cardinality of `(schemeFreeForestsEquivSigmaFixedTrees G m).symm ⟨S, τ⟩` equals the sum
of edge counts of its component `m`-fixed spanning trees. -/
@[simp] theorem card_schemeFreeForestsEquivSigmaFixedTrees_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : PartitionScheme G) (S : polymerGasConfigs G)
    (τ : ∀ R : S.1, schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩) :
    ((schemeFreeForestsEquivSigmaFixedTrees G m).symm ⟨S, τ⟩).1.card =
      ∑ R : S.1, (spannedEdges (τ R).1.1).card :=
  card_forestsEquivSigmaPolymerTrees_symm G S (fun R ↦ (τ R).1)

/-- **Scheme-free forest representation of the polymer partition function**: for any partition
scheme `m` in `G` and nonzero parameter `q ≠ 0` in a field `K`,
`polymerPartition G q = ∑ F ∈ schemeFreeForests G m, (-1 / q) ^ F.card`. -/
theorem polymerPartition_eq_sum_schemeFreeForests {V K : Type*} [Fintype V] [Field K]
    {G : SimpleGraph V} (m : PartitionScheme G) {q : K} (hq : q ≠ 0) :
    polymerPartition G q = ∑ F ∈ schemeFreeForests G m, (-1 / q) ^ F.card := by
  classical
  rw [polymerPartition_eq_sum_polymerGasConfigs_schemeFixedTrees m hq]
  have hprod : ∀ S : polymerGasConfigs G,
      (∏ R : S.1,
        ∑ τ ∈ schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩,
          (-1 / q) ^ (spannedEdges τ.1).card) =
        ∑ τ : (∀ R : S.1, schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩),
          (-1 / q) ^ ((schemeFreeForestsEquivSigmaFixedTrees G m).symm ⟨S, τ⟩).1.card := by
    intro S
    have hcoe : ∀ R : S.1,
        (∑ τ ∈ schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩,
          (-1 / q) ^ (spannedEdges τ.1).card) =
          ∑ τ : schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩,
            (-1 / q) ^ (spannedEdges τ.1.1).card :=
      fun R ↦ (Finset.sum_coe_sort
        (schemeFixedTrees m ⟨R.1, (mem_polymerGasConfigs.mp S.2).1 R.2⟩)
        (fun τ ↦ (-1 / q) ^ (spannedEdges τ.1).card)).symm
    simp_rw [hcoe]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, card_schemeFreeForestsEquivSigmaFixedTrees_symm]
  simp_rw [hprod]
  rw [← Fintype.sum_sigma
      (f := fun p ↦ (-1 / q) ^ ((schemeFreeForestsEquivSigmaFixedTrees G m).symm p).1.card),
    Fintype.sum_equiv (schemeFreeForestsEquivSigmaFixedTrees G m).symm _
      (fun F ↦ (-1 / q) ^ F.1.card),
    Finset.sum_coe_sort (schemeFreeForests G m) (fun F ↦ (-1 / q) ^ F.card)]
  intro p
  rfl

/-- Separating the empty forest `∅ ∈ schemeFreeForests G m` splits the sum over
`schemeFreeForests G m` into `1` plus the sum over nonempty scheme-free forests. -/
theorem sum_schemeFreeForests_eq_one_add_erase_empty {V A : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring A] (G : SimpleGraph V) (m : PartitionScheme G) (x : A) :
    ∑ F ∈ schemeFreeForests G m, x ^ F.card =
      1 + ∑ F ∈ (schemeFreeForests G m).erase ∅, x ^ F.card := by
  have he : ∅ ∈ schemeFreeForests G m := empty_mem_schemeFreeForests G m
  rw [← Finset.add_sum_erase _ _ he, Finset.card_empty, pow_zero]

end Papers.arxiv_2407_04035
