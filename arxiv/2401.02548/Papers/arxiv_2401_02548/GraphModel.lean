module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548
(2024-01-04), https://arxiv.org/abs/2401.02548. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_02548.PointSampling
public import Papers.arxiv_2401_02548.ProbTools
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Data.Finset.Sum

/-!
# Intersection Graph, Random Coloring, Edge Sampling, and Coordinate Independence

This module formalizes Section 4.2 of Mubayi and Verstraete,
*On the order of Erdős–Rogers functions* (`arXiv:2401.02548`), defining the intersection graph $G$
of lines in a partial linear space $\mathcal{H} = (P, L)$, establishing structural properties `(A)`
and `(B)` for $(s + 1)$-cliques, constructing the joint probability space for the random vertex
colorings $\chi_p$ ($p \in P$) and random edge subgraph $G_\rho \subseteq G$, and proving
coordinate-level independence and block-$\sigma$-algebra measurability bridges.

## Main declarations

* `Papers.arxiv_2401_02548.intersectionGraph`: the intersection graph $G$ on lines $L$, joining
  distinct lines sharing a point in $P$, with property `(A)` in
  `intersectionGraph_clique_concurrent_or_isFan_of_property`.
* `Papers.arxiv_2401_02548.coloredSubgraph`,
  `Papers.arxiv_2401_02548.edgeSampledSubgraph`, `Papers.arxiv_2401_02548.sampledSubgraph`: the
  random subgraphs $G_\chi$, $G_\rho$, and $H = G_\rho \cap G_\chi$, with property `(B)` in
  `coloredSubgraph_isNClique_isFan` and `sampledSubgraph_isNClique_isFan`, and the
  induced-subgraph bridge `sampledSubgraph_induce_eq_randomMultipartiteGraph`.
* `Papers.arxiv_2401_02548.SampleSpace`, `Papers.arxiv_2401_02548.colorMeasure`,
  `Papers.arxiv_2401_02548.sampleMeasure`, `Papers.arxiv_2401_02548.coordFun`: the product
  probability space for independent uniform $s$-colorings $(\chi_p)_{p \in P}$ and independent
  edge sampling with probability $\rho$, together with `iIndepFun_coordFun`, pushforward laws onto
  coordinate restrictions (`colorMeasure_map_restrict`, `map_decide_colorMeasure_restrict`), and
  `TauCeti.Probability.blockSigma` measurability lemmas.

## Source correspondence

* `ErdosRogers-revised.tex` (`arXiv:2401.02548`), Section 4.2
  (`\label{randomlines}`, lines 320–353): `intersectionGraph`, property `(A)`, `coloredSubgraph`
  ($G_\chi$), property `(B)`, `edgeSampledSubgraph` ($G_\rho$), and `sampledSubgraph` ($H$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02548

open Configuration MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. The Intersection Graph and Property `(A)` -/

section IntersectionGraph

/-- The intersection graph $G$ on the lines $L$ of an incidence geometry `(P, L)`: two distinct
lines are adjacent iff they share at least one point `p : P`. -/
@[expose]
def intersectionGraph (P L : Type*) [Membership P L] : SimpleGraph L where
  Adj l₁ l₂ := l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨p, hp₁, hp₂⟩ := h.2; ⟨p, hp₂, hp₁⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `intersectionGraph`. -/
lemma intersectionGraph_def (P L : Type*) [Membership P L] :
    intersectionGraph P L =
      { Adj := fun l₁ l₂ ↦ l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨p, hp₁, hp₂⟩ := h.2; ⟨p, hp₂, hp₁⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency in `intersectionGraph P L` holds iff `l₁ ≠ l₂` and `∃ p : P, p ∈ l₁ ∧ p ∈ l₂`. -/
@[simp, grind =]
lemma intersectionGraph_adj {P L : Type*} [Membership P L] (l₁ l₂ : L) :
    (intersectionGraph P L).Adj l₁ l₂ ↔ l₁ ≠ l₂ ∧ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := Iff.rfl

/-- All lines concurrent with a fixed point `p : P` form a clique in `intersectionGraph P L`. -/
theorem intersectionGraph_isClique_through {P L : Type*} [Membership P L] (p : P) :
    (intersectionGraph P L).IsClique {l : L | p ∈ l} := fun _ hl₁ _ hl₂ hne ↦
  ⟨hne, p, hl₁, hl₂⟩

/-- For any `X : Finset L` and `p : P`, `concurrentLines X p` induces a clique in
`intersectionGraph P L`. -/
theorem intersectionGraph_isClique_concurrentLines {P L : Type*} [Membership P L]
    (X : Finset L) (p : P) :
    (intersectionGraph P L).IsClique (concurrentLines X p : Set L) := fun _ hl₁ _ hl₂ hne ↦
  ⟨hne, p, (mem_concurrentLines_iff.mp (Finset.mem_coe.mp hl₁)).2,
    (mem_concurrentLines_iff.mp (Finset.mem_coe.mp hl₂)).2⟩

/-- In a partial linear space, any two adjacent lines in `intersectionGraph P L` share a unique
point of `P`. -/
theorem existsUnique_point_of_intersectionGraph_adj {P L : Type*} [Membership P L]
    [PartialLinear P L] {l₁ l₂ : L} (hadj : (intersectionGraph P L).Adj l₁ l₂) :
    ∃! p : P, p ∈ l₁ ∧ p ∈ l₂ := by
  rcases (intersectionGraph_adj l₁ l₂).mp hadj with ⟨hne, p, hp₁, hp₂⟩
  exact ⟨p, ⟨hp₁, hp₂⟩, fun q ⟨hq₁, hq₂⟩ ↦ PartialLinear.eq_of_ne_line hne hq₁ hp₁ hq₂ hp₂⟩

/-- In a partial linear space, distinct points `p₁ ≠ p₂` yield edge-disjoint cliques of
concurrent lines in `intersectionGraph P L`. -/
theorem not_mem_both_of_ne_of_adj {P L : Type*} [Membership P L] [PartialLinear P L]
    {p₁ p₂ : P} (hne : p₁ ≠ p₂) {l₁ l₂ : L} (hadj : (intersectionGraph P L).Adj l₁ l₂) :
    ¬ (p₁ ∈ l₁ ∧ p₁ ∈ l₂ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂) := by
  rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  exact hne (PartialLinear.eq_of_ne_line hadj.ne h₁₁ h₂₁ h₁₂ h₂₂)

/-- Two distinct points share at most one concurrent line in a partial linear space. -/
theorem card_inter_concurrentLines_le_one {P L : Type*} [Membership P L] [PartialLinear P L]
    [DecidableEq L] {p₁ p₂ : P} (hne : p₁ ≠ p₂) (X : Finset L) :
    (concurrentLines X p₁ ∩ concurrentLines X p₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro l₁ hl₁ l₂ hl₂
  rcases Finset.mem_inter.mp hl₁ with ⟨ha₁, hb₁⟩
  rcases Finset.mem_inter.mp hl₂ with ⟨ha₂, hb₂⟩
  exact PartialLinear.eq_of_ne_point hne
    (mem_concurrentLines_iff.mp ha₁).2 (mem_concurrentLines_iff.mp hb₁).2
    (mem_concurrentLines_iff.mp ha₂).2 (mem_concurrentLines_iff.mp hb₂).2

/-- **Property `(A)` (from Lemma 2(v))**: every `(s + 1)`-clique in `intersectionGraph P L` is
either concurrent at some point or forms an `(s + 1)`-fan. -/
theorem intersectionGraph_clique_concurrent_or_isFan_of_property {P L : Type*} [Membership P L]
    {s : ℕ}
    (hconn : ∀ F : Finset L, F.card = s + 1 →
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) →
      (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P (s + 1) F)
    {K : Finset L} (hK : (intersectionGraph P L).IsNClique (s + 1) K) :
    (∃ p : P, ∀ l ∈ K, p ∈ l) ∨ IsFan P (s + 1) K :=
  hconn K hK.card_eq fun _ hl₁ _ hl₂ hne ↦
    ((intersectionGraph_adj _ _).mp (hK.isClique hl₁ hl₂ hne)).2

/-- **Property `(A)` (from absence of O'Nan configurations)**: in any O'Nan-free partial linear
space, every `(s + 1)`-clique with `3 ≤ s + 1` in `intersectionGraph P L` is either concurrent or
an `(s + 1)`-fan. -/
theorem intersectionGraph_clique_concurrent_or_isFan_of_not_isONanConfig {P L : Type*}
    [Membership P L] [PartialLinear P L] (hONan : ∀ C : Finset L, ¬ IsONanConfig P C)
    {s : ℕ} (hs : 2 ≤ s) {K : Finset L} (hK : (intersectionGraph P L).IsNClique (s + 1) K) :
    (∃ p : P, ∀ l ∈ K, p ∈ l) ∨ IsFan P (s + 1) K :=
  concurrent_or_isFan_of_not_isONanConfig hONan (by omega) hK.card_eq fun _ hl₁ _ hl₂ hne ↦
    ((intersectionGraph_adj _ _).mp (hK.isClique hl₁ hl₂ hne)).2

end IntersectionGraph

/-! ### 2. Random Subgraphs `G_χ`, `G_ρ`, `H` and Property `(B)` -/

section RandomSubgraphs

/-- The random subgraph $G_\chi \subseteq G$ obtained from `intersectionGraph P L` by assigning an
$s$-coloring $\chi_p$ to lines concurrent with each $p \in P$ and keeping edges `{l₁, l₂}` whose
endpoints receive distinct colors at every common point $p$. -/
@[expose]
def coloredSubgraph (P : Type*) {L : Type*} [Membership P L] {s : ℕ} (χ : P × L → Fin s) :
    SimpleGraph L where
  Adj l₁ l₂ := (intersectionGraph P L).Adj l₁ l₂ ∧ ∀ p : P, p ∈ l₁ → p ∈ l₂ → χ (p, l₁) ≠ χ (p, l₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun p hp₂ hp₁ ↦ (h.2 p hp₁ hp₂).symm⟩⟩
  loopless := ⟨fun _ h ↦ (intersectionGraph P L).loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `coloredSubgraph`. -/
lemma coloredSubgraph_def (P : Type*) {L : Type*} [Membership P L] {s : ℕ} (χ : P × L → Fin s) :
    coloredSubgraph P χ =
      { Adj := fun l₁ l₂ ↦
          (intersectionGraph P L).Adj l₁ l₂ ∧ ∀ p : P, p ∈ l₁ → p ∈ l₂ → χ (p, l₁) ≠ χ (p, l₂)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun p hp₂ hp₁ ↦ (h.2 p hp₁ hp₂).symm⟩⟩
        loopless := ⟨fun _ h ↦ (intersectionGraph P L).loopless.irrefl _ h.1⟩ } := rfl

/-- Adjacency in `coloredSubgraph P χ`. -/
@[simp, grind =]
lemma coloredSubgraph_adj {P L : Type*} [Membership P L] {s : ℕ} (χ : P × L → Fin s)
    (l₁ l₂ : L) :
    (coloredSubgraph P χ).Adj l₁ l₂ ↔
      (intersectionGraph P L).Adj l₁ l₂ ∧ ∀ p : P, p ∈ l₁ → p ∈ l₂ → χ (p, l₁) ≠ χ (p, l₂) :=
  Iff.rfl

/-- `coloredSubgraph P χ` is a subgraph of `intersectionGraph P L`. -/
theorem coloredSubgraph_le {P L : Type*} [Membership P L] {s : ℕ} (χ : P × L → Fin s) :
    coloredSubgraph P χ ≤ intersectionGraph P L := fun _ _ h ↦ h.1

/-- In a partial linear space, two distinct lines sharing `p : P` are adjacent in
`coloredSubgraph P χ` iff `χ (p, l₁) ≠ χ (p, l₂)`. -/
theorem coloredSubgraph_adj_of_mem {P L : Type*} [Membership P L] [PartialLinear P L] {s : ℕ}
    (χ : P × L → Fin s) {p : P} {l₁ l₂ : L} (hne : l₁ ≠ l₂) (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) :
    (coloredSubgraph P χ).Adj l₁ l₂ ↔ χ (p, l₁) ≠ χ (p, l₂) := by
  rw [coloredSubgraph_adj, intersectionGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h p hp₁ hp₂, fun hχ ↦ ⟨⟨hne, p, hp₁, hp₂⟩, fun q hq₁ hq₂ ↦ ?_⟩⟩
  obtain rfl : q = p := PartialLinear.eq_of_ne_line hne hq₁ hp₁ hq₂ hp₂
  exact hχ

/-- The edge-sampled subgraph $G_\rho \subseteq G$ retaining each edge `{l₁, l₂}` of
`intersectionGraph P L` with `e s(l₁, l₂) = true`. -/
@[expose]
def edgeSampledSubgraph (P : Type*) {L : Type*} [Membership P L] (e : Sym2 L → Bool) :
    SimpleGraph L where
  Adj l₁ l₂ := (intersectionGraph P L).Adj l₁ l₂ ∧ e s(l₁, l₂) = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ (intersectionGraph P L).loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `edgeSampledSubgraph`. -/
lemma edgeSampledSubgraph_def (P : Type*) {L : Type*} [Membership P L] (e : Sym2 L → Bool) :
    edgeSampledSubgraph P e =
      { Adj := fun l₁ l₂ ↦ (intersectionGraph P L).Adj l₁ l₂ ∧ e s(l₁, l₂) = true
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ (intersectionGraph P L).loopless.irrefl _ h.1⟩ } := rfl

/-- Adjacency in `edgeSampledSubgraph P e`. -/
@[simp, grind =]
lemma edgeSampledSubgraph_adj {P L : Type*} [Membership P L] (e : Sym2 L → Bool) (l₁ l₂ : L) :
    (edgeSampledSubgraph P e).Adj l₁ l₂ ↔
      (intersectionGraph P L).Adj l₁ l₂ ∧ e s(l₁, l₂) = true := Iff.rfl

/-- `edgeSampledSubgraph P e` is a subgraph of `intersectionGraph P L`. -/
theorem edgeSampledSubgraph_le {P L : Type*} [Membership P L] (e : Sym2 L → Bool) :
    edgeSampledSubgraph P e ≤ intersectionGraph P L := fun _ _ h ↦ h.1

/-- The final random subgraph $H = G_\rho \cap G_\chi$ on line set `L`. -/
@[expose]
def sampledSubgraph (P : Type*) {L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) : SimpleGraph L :=
  edgeSampledSubgraph P e ⊓ coloredSubgraph P χ

/-- Definitional unfolding of `sampledSubgraph`. -/
lemma sampledSubgraph_def (P : Type*) {L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) :
    sampledSubgraph P χ e = edgeSampledSubgraph P e ⊓ coloredSubgraph P χ := rfl

/-- Adjacency in `sampledSubgraph P χ e`. -/
@[simp, grind =]
lemma sampledSubgraph_adj {P L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) (l₁ l₂ : L) :
    (sampledSubgraph P χ e).Adj l₁ l₂ ↔
      (intersectionGraph P L).Adj l₁ l₂ ∧ e s(l₁, l₂) = true ∧
        ∀ p : P, p ∈ l₁ → p ∈ l₂ → χ (p, l₁) ≠ χ (p, l₂) := by
  rw [sampledSubgraph_def]
  simp only [inf_adj, edgeSampledSubgraph_adj, coloredSubgraph_adj]
  tauto

/-- `sampledSubgraph P χ e` is a subgraph of `edgeSampledSubgraph P e`. -/
theorem sampledSubgraph_le_edgeSampledSubgraph {P L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) :
    sampledSubgraph P χ e ≤ edgeSampledSubgraph P e := inf_le_left

/-- `sampledSubgraph P χ e` is a subgraph of `coloredSubgraph P χ`. -/
theorem sampledSubgraph_le_coloredSubgraph {P L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) :
    sampledSubgraph P χ e ≤ coloredSubgraph P χ := inf_le_right

/-- `sampledSubgraph P χ e` is a subgraph of `intersectionGraph P L`. -/
theorem sampledSubgraph_le_intersectionGraph {P L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) (e : Sym2 L → Bool) :
    sampledSubgraph P χ e ≤ intersectionGraph P L :=
  (sampledSubgraph_le_coloredSubgraph χ e).trans (coloredSubgraph_le χ)

/-- No `(s + 1)`-clique in `coloredSubgraph P χ` can consist of lines all concurrent at one point
`p : P`, by pigeonhole on the `s`-coloring `χ (p, ·)`. -/
theorem not_forall_mem_of_isNClique_coloredSubgraph {P L : Type*} [Membership P L] {s : ℕ}
    (χ : P × L → Fin s) {K : Finset L} (hK : (coloredSubgraph P χ).IsNClique (s + 1) K) (p : P) :
    ¬ ∀ l ∈ K, p ∈ l := by
  intro hall
  have hinj : Set.InjOn (fun l ↦ χ (p, l)) (K : Set L) := by
    intro l₁ hl₁ l₂ hl₂ heq
    by_contra hne
    exact ((coloredSubgraph_adj χ l₁ l₂).mp (hK.isClique hl₁ hl₂ hne)).2 p (hall l₁ hl₁)
      (hall l₂ hl₂) heq
  have hle : K.card ≤ (Finset.univ : Finset (Fin s)).card :=
    Finset.card_le_card_of_injOn (fun l ↦ χ (p, l)) (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [hK.card_eq, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Under the `(s + 1)`-line concurrent-or-fan dichotomy, every `(s + 1)`-clique in
`coloredSubgraph P χ` is an `(s + 1)`-fan. -/
theorem coloredSubgraph_isNClique_isFan {P L : Type*} [Membership P L] {s : ℕ}
    (hconn : ∀ F : Finset L, F.card = s + 1 →
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) →
      (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P (s + 1) F)
    (χ : P × L → Fin s) {K : Finset L} (hK : (coloredSubgraph P χ).IsNClique (s + 1) K) :
    IsFan P (s + 1) K := by
  have hG : (intersectionGraph P L).IsNClique (s + 1) K :=
    ⟨hK.isClique.mono (coloredSubgraph_le χ), hK.card_eq⟩
  rcases intersectionGraph_clique_concurrent_or_isFan_of_property hconn hG with ⟨p, hp⟩ | hfan
  · exact absurd hp (not_forall_mem_of_isNClique_coloredSubgraph χ hK p)
  · exact hfan

/-- Under the `(s + 1)`-line concurrent-or-fan dichotomy, every `(s + 1)`-clique in
`sampledSubgraph P χ e` is an `(s + 1)`-fan and induces a clique of `edgeSampledSubgraph P e`. -/
theorem sampledSubgraph_isNClique_isFan {P L : Type*} [Membership P L] {s : ℕ}
    (hconn : ∀ F : Finset L, F.card = s + 1 →
      (∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂) →
      (∃ p : P, ∀ l ∈ F, p ∈ l) ∨ IsFan P (s + 1) F)
    (χ : P × L → Fin s) (e : Sym2 L → Bool) {K : Finset L}
    (hK : (sampledSubgraph P χ e).IsNClique (s + 1) K) :
    IsFan P (s + 1) K ∧ (edgeSampledSubgraph P e).IsClique (K : Set L) :=
  ⟨coloredSubgraph_isNClique_isFan hconn χ
      ⟨hK.isClique.mono (sampledSubgraph_le_coloredSubgraph χ e), hK.card_eq⟩,
    hK.isClique.mono (sampledSubgraph_le_edgeSampledSubgraph χ e)⟩

/-- On any subset `Y : Finset L` of lines all passing through a point `p : P` in a partial linear
space, the induced subgraph `(sampledSubgraph P χ e).induce Y` equals `randomMultipartiteGraph`
for the coloring `fun l : Y ↦ χ (p, l.1)` and edge set
`Sym2.map Subtype.val ⁻¹' {u | e u = true}`. -/
theorem sampledSubgraph_induce_eq_randomMultipartiteGraph {P L : Type*} [Membership P L]
    [PartialLinear P L] {s : ℕ} (χ : P × L → Fin s) (e : Sym2 L → Bool) (p : P) (Y : Finset L)
    (hp : ∀ l ∈ Y, p ∈ l) :
    (sampledSubgraph P χ e).induce (Y : Set L) =
      randomMultipartiteGraph (fun l : Y ↦ χ (p, l.1))
        (Sym2.map (Subtype.val : Y → L) ⁻¹' {u : Sym2 L | e u = true}) := by
  ext l₁ l₂
  simp only [comap_adj, Function.Embedding.coe_subtype, sampledSubgraph_adj,
    randomMultipartiteGraph_adj, Set.mem_preimage, Set.mem_ofPred_eq, Sym2.map_mk, ne_eq]
  constructor
  · rintro ⟨_, he, hχ⟩
    exact ⟨he, hχ p (hp l₁.1 l₁.2) (hp l₂.1 l₂.2)⟩
  · rintro ⟨he, hcol⟩
    have hne : l₁.1 ≠ l₂.1 := fun h ↦ hcol (by rw [h])
    refine ⟨⟨hne, p, hp l₁.1 l₁.2, hp l₂.1 l₂.2⟩, he, fun q hq₁ hq₂ ↦ ?_⟩
    obtain rfl : q = p :=
      PartialLinear.eq_of_ne_line hne hq₁ (hp l₁.1 l₁.2) hq₂ (hp l₂.1 l₂.2)
    exact hcol

end RandomSubgraphs

/-! ### 3. Joint Probability Space, Independence, and Coordinate Supports -/

section ProbabilitySpace

/-- Joint sample space `((P × L) → Fin s) × (Sym2 L → Bool)` carrying the independent uniform
$s$-colorings `χ` and independent $\rho$-edge indicators `e`. -/
abbrev SampleSpace (P L : Type*) (s : ℕ) : Type _ :=
  ((P × L) → Fin s) × (Sym2 L → Bool)

/-- Product of uniform distributions over `Fin s` across all pairs `(p, l) : P × L`. -/
@[expose]
noncomputable def colorMeasure (P L : Type*) [Fintype P] [Fintype L] (s : ℕ) :
    Measure ((P × L) → Fin s) :=
  Measure.pi fun _ : P × L ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin s))

/-- Definitional unfolding of `colorMeasure`. -/
lemma colorMeasure_def (P L : Type*) [Fintype P] [Fintype L] (s : ℕ) :
    colorMeasure P L s =
      Measure.pi fun _ : P × L ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin s)) := rfl

/-- Joint probability measure `sampleMeasure P L s ρ` on `SampleSpace P L s`. -/
@[expose]
noncomputable def sampleMeasure (P L : Type*) [Fintype P] [Fintype L] (s : ℕ)
    (ρ : unitInterval) : Measure (SampleSpace P L s) :=
  (colorMeasure P L s).prod (bernoulliHomMeasure (Sym2 L) ρ)

/-- Definitional unfolding of `sampleMeasure`. -/
lemma sampleMeasure_def (P L : Type*) [Fintype P] [Fintype L] (s : ℕ) (ρ : unitInterval) :
    sampleMeasure P L s ρ = (colorMeasure P L s).prod (bernoulliHomMeasure (Sym2 L) ρ) := rfl

/-- Uniform distribution on `Fin s` is a probability measure whenever `0 < s`. -/
theorem isProbabilityMeasure_uniformFin {s : ℕ} (hs : 0 < s) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin s))) where
  measure_univ := by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by exact_mod_cast hs.ne') (ENNReal.natCast_ne_top s)

/-- `colorMeasure P L s` is a probability measure whenever `0 < s`. -/
theorem isProbabilityMeasure_colorMeasure (P L : Type*) [Fintype P] [Fintype L] {s : ℕ}
    (hs : 0 < s) : IsProbabilityMeasure (colorMeasure P L s) := by
  let _ := isProbabilityMeasure_uniformFin hs
  rw [colorMeasure_def]
  infer_instance

/-- `sampleMeasure P L s ρ` is a probability measure whenever `0 < s`. -/
theorem isProbabilityMeasure_sampleMeasure (P L : Type*) [Fintype P] [Fintype L] {s : ℕ}
    (hs : 0 < s) (ρ : unitInterval) : IsProbabilityMeasure (sampleMeasure P L s ρ) := by
  let _ := isProbabilityMeasure_colorMeasure P L hs
  rw [sampleMeasure_def]
  infer_instance

/-- Pushing `sampleMeasure P L s ρ` forward along `Prod.fst` recovers `colorMeasure P L s`. -/
theorem map_fst_sampleMeasure (P L : Type*) [Fintype P] [Fintype L] {s : ℕ} (hs : 0 < s)
    (ρ : unitInterval) : (sampleMeasure P L s ρ).map Prod.fst = colorMeasure P L s := by
  let _ := isProbabilityMeasure_colorMeasure P L hs
  rw [sampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Pushing `sampleMeasure P L s ρ` forward along `Prod.snd` recovers
`bernoulliHomMeasure (Sym2 L) ρ`. -/
theorem map_snd_sampleMeasure (P L : Type*) [Fintype P] [Fintype L] {s : ℕ} (hs : 0 < s)
    (ρ : unitInterval) :
    (sampleMeasure P L s ρ).map Prod.snd = bernoulliHomMeasure (Sym2 L) ρ := by
  let _ := isProbabilityMeasure_colorMeasure P L hs
  rw [sampleMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Any measurable functions of the coloring `ω.1` and the edge sample `ω.2` are independent
under `sampleMeasure P L s ρ`. -/
theorem indepFun_comp_sampleMeasure {P L α β : Type*} [Fintype P] [Fintype L]
    [MeasurableSpace α] [MeasurableSpace β] {s : ℕ} (hs : 0 < s) (ρ : unitInterval)
    {f : ((P × L) → Fin s) → α} {g : (Sym2 L → Bool) → β}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω : SampleSpace P L s ↦ f ω.1) (fun ω : SampleSpace P L s ↦ g ω.2)
      (sampleMeasure P L s ρ) := by
  let _ := isProbabilityMeasure_colorMeasure P L hs
  rw [sampleMeasure_def]
  exact indepFun_prod hf hg

/-- Pushing `sampleMeasure P L s ρ` forward along `(ω ↦ (f ω.1, g ω.2))` yields the product
of the pushforwards `(colorMeasure P L s).map f` and `(bernoulliHomMeasure (Sym2 L) ρ).map g`. -/
theorem map_pair_sampleMeasure {P L α β : Type*} [Fintype P] [Fintype L]
    [MeasurableSpace α] [MeasurableSpace β] {s : ℕ} (hs : 0 < s) (ρ : unitInterval)
    {f : ((P × L) → Fin s) → α} {g : (Sym2 L → Bool) → β}
    (hf : Measurable f) (hg : Measurable g) :
    (sampleMeasure P L s ρ).map (fun ω : SampleSpace P L s ↦ (f ω.1, g ω.2)) =
      ((colorMeasure P L s).map f).prod ((bernoulliHomMeasure (Sym2 L) ρ).map g) := by
  let _ := isProbabilityMeasure_colorMeasure P L hs
  rw [sampleMeasure_def]
  exact (Measure.map_prod_map (colorMeasure P L s) (bernoulliHomMeasure (Sym2 L) ρ) hf hg).symm

/-- Pushing `colorMeasure P L s` forward along an injective coordinate embedding `g : ι → P × L`
gives the product of uniform distributions on `ι → Fin s`. -/
theorem colorMeasure_map_restrict {P L ι : Type*} [Fintype P] [Fintype L] [Fintype ι]
    {s : ℕ} (hs : 0 < s) {g : ι → P × L} (hg : Function.Injective g) :
    (colorMeasure P L s).map (fun χ i ↦ χ (g i)) =
      Measure.pi fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin s)) := by
  let _ := isProbabilityMeasure_uniformFin hs
  let _ := isProbabilityMeasure_colorMeasure P L hs
  have hind : iIndepFun (fun i (χ : (P × L) → Fin s) ↦ χ (g i)) (colorMeasure P L s) := by
    rw [colorMeasure_def]
    exact (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).precomp hg
  rw [hind.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (g i)).aemeasurable)]
  congr 1 with i
  rw [colorMeasure_def, (measurePreserving_eval _ (g i)).map_eq]

/-- Pushing the uniform measure on `Fin s` along `fun x ↦ decide (x = c)` yields `Ber(true, false,
1 / s)`. -/
theorem map_decide_uniformFin {s : ℕ} (hs : 0 < s) (c : Fin s)
    (hp : (1 : ℝ) / s ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin s))).map (fun x : Fin s ↦ decide (x = c)) =
      bernoulliMeasure true false ⟨(1 : ℝ) / s, hp⟩ := by
  let _ := isProbabilityMeasure_uniformFin hs
  refine Measure.ext_of_measureReal_singleton fun b ↦ ?_
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by decide) rfl]
    have hpre : (fun x : Fin s ↦ decide (x = c)) ⁻¹' {false} =
        ((Finset.univ.erase c : Finset (Fin s)) : Set (Fin s)) := by
      ext x; simp [eq_comm]
    rw [hpre, measureReal_def, Measure.uniformOfFinset_apply]
    simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ c)]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_sub hs, Nat.cast_one]
    change (s - 1 : ℝ) / s = 1 - (1 : ℝ) / s
    field_simp [hs_pos.ne']
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by decide)]
    have hpre : (fun x : Fin s ↦ decide (x = c)) ⁻¹' {true} = ({c} : Set (Fin s)) := by
      ext x; simp
    rw [hpre, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ c)]
    simp only [Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    change (s : ℝ)⁻¹ = (1 : ℝ) / s
    rw [one_div]

/-- For a fixed color `c : Fin s` and injective `g : ι → P × L`, the indicator set
`{i | χ (g i) = c}` under `colorMeasure P L s` has law `setBer(Set.univ, 1 / s)`. -/
theorem map_decide_colorMeasure_restrict {P L ι : Type*} [Fintype P] [Fintype L] [Finite ι]
    {s : ℕ} (hs : 0 < s) {g : ι → P × L} (hg : Function.Injective g) (c : Fin s)
    (hp : (1 : ℝ) / s ∈ Set.Icc (0 : ℝ) 1) :
    (colorMeasure P L s).map (fun χ ↦ {i : ι | χ (g i) = c}) =
      setBer((Set.univ : Set ι), ⟨(1 : ℝ) / s, hp⟩) := by
  let _ := Fintype.ofFinite ι
  let _ := isProbabilityMeasure_uniformFin hs
  let f₁ : ((P × L) → Fin s) → (ι → Fin s) := fun χ i ↦ χ (g i)
  let f₂ : (ι → Fin s) → (ι → Bool) := fun χ₀ i ↦ decide (χ₀ i = c)
  let f₃ : (ι → Bool) → Set ι := fun ω ↦ {i : ι | ω i = true}
  have hm₁ : Measurable f₁ := Measurable.of_eval fun i ↦ measurable_pi_apply (g i)
  have hm₂ : Measurable f₂ := Measurable.of_eval fun i ↦
    (measurable_of_countable (fun x : Fin s ↦ decide (x = c))).comp (measurable_pi_apply i)
  have hm₃ : Measurable f₃ := MeasurableEquiv.setOfPred.measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply i))
  have hcomp : (fun χ ↦ {i : ι | χ (g i) = c}) = f₃ ∘ f₂ ∘ f₁ := by
    ext χ i
    simp [f₁, f₂, f₃]
  have hfm : ∀ _ : ι,
      AEMeasurable (fun x : Fin s ↦ decide (x = c))
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin s))) :=
    fun _ ↦ (measurable_of_countable (fun x : Fin s ↦ decide (x = c))).aemeasurable
  rw [hcomp, ← Measure.map_map hm₃ (hm₂.comp hm₁), ← Measure.map_map hm₂ hm₁,
    colorMeasure_map_restrict hs hg, Measure.pi_map_pi hfm]
  have hpi : Measure.pi (fun _ : ι ↦
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin s))).map
        (fun x : Fin s ↦ decide (x = c))) =
      bernoulliHomMeasure ι ⟨(1 : ℝ) / s, hp⟩ := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
    congr 1
    funext _
    exact map_decide_uniformFin hs c hp
  rw [hpi]
  exact map_trueSet_bernoulliHomMeasure_eq_setBernoulli ι ⟨(1 : ℝ) / s, hp⟩

/-- Unified coordinate map `coordFun v ω` extracting the `Fin s`-color at `Sum.inl pl` and the
`Bool`-edge indicator at `Sum.inr e`. -/
@[expose]
def coordFun {P L : Type*} {s : ℕ} :
    (P × L) ⊕ Sym2 L → SampleSpace P L s → Fin s ⊕ Bool
  | Sum.inl pl, ω => Sum.inl (ω.1 pl)
  | Sum.inr e, ω => Sum.inr (ω.2 e)

/-- Evaluation of `coordFun` on a coloring coordinate `Sum.inl pl`. -/
@[simp, grind =]
lemma coordFun_inl {P L : Type*} {s : ℕ} (pl : P × L) (ω : SampleSpace P L s) :
    coordFun (Sum.inl pl) ω = Sum.inl (ω.1 pl) := rfl

/-- Evaluation of `coordFun` on an edge coordinate `Sum.inr e`. -/
@[simp, grind =]
lemma coordFun_inr {P L : Type*} {s : ℕ} (e : Sym2 L) (ω : SampleSpace P L s) :
    coordFun (Sum.inr e) ω = Sum.inr (ω.2 e) := rfl

/-- Each coordinate map `coordFun v` is measurable on `SampleSpace P L s`. -/
theorem measurable_coordFun {P L : Type*} {s : ℕ} (v : (P × L) ⊕ Sym2 L) :
    Measurable (coordFun (P := P) (L := L) (s := s) v) := by
  cases v with
  | inl pl =>
    exact measurable_inl.comp ((measurable_pi_apply pl).comp measurable_fst)
  | inr e =>
    exact measurable_inr.comp ((measurable_pi_apply e).comp measurable_snd)

/-- Mutual independence of all coordinate projections `coordFun v` under `sampleMeasure P L s ρ`. -/
theorem iIndepFun_coordFun (P L : Type*) [Fintype P] [Fintype L] {s : ℕ} (hs : 0 < s)
    (ρ : unitInterval) :
    iIndepFun (coordFun (P := P) (L := L) (s := s)) (sampleMeasure P L s ρ) := by
  classical
  let _ := isProbabilityMeasure_uniformFin hs
  let _ := isProbabilityMeasure_colorMeasure P L hs
  let _ := isProbabilityMeasure_sampleMeasure P L hs ρ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let S₁ : Finset (P × L) := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Sym2 L) := S.preimage Sum.inr Sum.inr_injective.injOn
  let A₁ : Set ((P × L) → Fin s) :=
    ⋂ pl ∈ S₁, (fun χ ↦ χ pl) ⁻¹' (Sum.inl ⁻¹' sets (Sum.inl pl))
  let A₂ : Set (Sym2 L → Bool) :=
    ⋂ e ∈ S₂, (fun η ↦ η e) ⁻¹' (Sum.inr ⁻¹' sets (Sum.inr e))
  have hmA₁ : MeasurableSet A₁ := Finset.measurableSet_biInter S₁ fun pl _ ↦
    (Set.Countable.measurableSet (Set.to_countable _)).preimage (measurable_pi_apply pl)
  have hmA₂ : MeasurableSet A₂ := Finset.measurableSet_biInter S₂ fun e _ ↦
    (Set.Countable.measurableSet (Set.to_countable _)).preimage (measurable_pi_apply e)
  have hinter_eq : (⋂ v ∈ S, coordFun v ⁻¹' sets v) = A₁ ×ˢ A₂ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂, S₁, S₂,
      Finset.mem_preimage]
    constructor
    · intro h
      exact ⟨fun pl hpl ↦ h (Sum.inl pl) hpl, fun e he ↦ h (Sum.inr e) he⟩
    · rintro ⟨h₁, h₂⟩ v hv
      cases v with
      | inl pl => exact h₁ pl hv
      | inr e => exact h₂ e hv
  have hS_eq : S =
      S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v with
    | inl pl => simp [S₁]
    | inr e => simp [S₂]
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨pl, _, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨e, _, h⟩
    cases h
  have hind₁ : iIndepFun (fun (pl : P × L) (χ : (P × L) → Fin s) ↦ χ pl) (colorMeasure P L s) :=
    by rw [colorMeasure_def]; exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hind₂ : iIndepFun (fun (e : Sym2 L) (η : Sym2 L → Bool) ↦ η e)
      (bernoulliHomMeasure (Sym2 L) ρ) :=
    iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ ρ)
  have hmeas₁ : colorMeasure P L s A₁ =
      ∏ pl ∈ S₁, colorMeasure P L s ((fun χ ↦ χ pl) ⁻¹' (Sum.inl ⁻¹' sets (Sum.inl pl))) :=
    hind₁.meas_biInter fun pl _ ↦
      ⟨Sum.inl ⁻¹' sets (Sum.inl pl), Set.Countable.measurableSet (Set.to_countable _), rfl⟩
  have hmeas₂ : bernoulliHomMeasure (Sym2 L) ρ A₂ =
      ∏ e ∈ S₂, bernoulliHomMeasure (Sym2 L) ρ
        ((fun η ↦ η e) ⁻¹' (Sum.inr ⁻¹' sets (Sum.inr e))) :=
    hind₂.meas_biInter fun e _ ↦
      ⟨Sum.inr ⁻¹' sets (Sum.inr e), Set.Countable.measurableSet (Set.to_countable _), rfl⟩
  have hcoord₁ : ∀ pl : P × L,
      sampleMeasure P L s ρ (coordFun (Sum.inl pl) ⁻¹' sets (Sum.inl pl)) =
        colorMeasure P L s ((fun χ ↦ χ pl) ⁻¹' (Sum.inl ⁻¹' sets (Sum.inl pl))) := fun pl ↦ by
    have hpre : coordFun (P := P) (L := L) (s := s) (Sum.inl pl) ⁻¹' sets (Sum.inl pl) =
        ((fun χ ↦ χ pl) ⁻¹' (Sum.inl ⁻¹' sets (Sum.inl pl))) ×ˢ Set.univ := by
      ext ω; simp
    rw [hpre, sampleMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  have hcoord₂ : ∀ e : Sym2 L,
      sampleMeasure P L s ρ (coordFun (Sum.inr e) ⁻¹' sets (Sum.inr e)) =
        bernoulliHomMeasure (Sym2 L) ρ ((fun η ↦ η e) ⁻¹' (Sum.inr ⁻¹' sets (Sum.inr e))) :=
    fun e ↦ by
      have hpre : coordFun (P := P) (L := L) (s := s) (Sum.inr e) ⁻¹' sets (Sum.inr e) =
          Set.univ ×ˢ ((fun η ↦ η e) ⁻¹' (Sum.inr ⁻¹' sets (Sum.inr e))) := by
        ext ω; simp
      rw [hpre, sampleMeasure_def, Measure.prod_prod, measure_univ, one_mul]
  rw [hinter_eq, sampleMeasure_def, Measure.prod_prod, hmeas₁, hmeas₂]
  conv_rhs => rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  congr 1
  · exact Finset.prod_congr rfl fun pl _ ↦ (hcoord₁ pl).symm
  · exact Finset.prod_congr rfl fun e _ ↦ (hcoord₂ e).symm

/-- If `Sum.inl (p, l) ∈ S`, then `ω ↦ ω.1 (p, l)` is measurable with respect to
`TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) S`. -/
theorem measurable_color_blockSigma {P L : Type*} {s : ℕ}
    {S : Set ((P × L) ⊕ Sym2 L)} {p : P} {l : L} (hmem : Sum.inl (p, l) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) S]
      (fun ω : SampleSpace P L s ↦ ω.1 (p, l)) := by
  intro t _
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := coordFun (P := P) (L := L) (s := s)) hmem
  have hpre : (fun ω : SampleSpace P L s ↦ ω.1 (p, l)) ⁻¹' t =
      coordFun (P := P) (L := L) (s := s) (Sum.inl (p, l)) ⁻¹' (Sum.inl '' t) := by
    ext ω; simp
  rw [hpre]
  exact hm (Set.Countable.measurableSet (Set.to_countable t)).inl_image

/-- If `Sum.inr e ∈ S`, then `ω ↦ ω.2 e` is measurable with respect to
`TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) S`. -/
theorem measurable_edge_blockSigma {P L : Type*} {s : ℕ}
    {S : Set ((P × L) ⊕ Sym2 L)} {e : Sym2 L} (hmem : Sum.inr e ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) S]
      (fun ω : SampleSpace P L s ↦ ω.2 e) := by
  intro t _
  have hm := TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := coordFun (P := P) (L := L) (s := s)) hmem
  have hpre : (fun ω : SampleSpace P L s ↦ ω.2 e) ⁻¹' t =
      coordFun (P := P) (L := L) (s := s) (Sum.inr e) ⁻¹' (Sum.inr '' t) := by
    ext ω; simp
  rw [hpre]
  exact hm (Set.Countable.measurableSet (Set.to_countable t)).inr_image

end ProbabilitySpace

end Papers.arxiv_2401_02548
