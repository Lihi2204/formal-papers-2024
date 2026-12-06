module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17819.Defs

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded

/-!
# Triangle-Free `4`-Colorability and the Diamond-Containing `K₄`-Free `6`-Colorability Bound

Unconditional proofs under standard Lean axioms of the Randerath–Schiermeyer–Tewes
`4`-colorability bound for finite `(P₂ + P₃, K₃)`-free graphs and the diamond-containing
`6`-colorability decomposition for finite `(P₂ + P₃, gem)`-free graphs with `ω(G) ≤ 3` from
Arnab Char and T. Karthick, *An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs*
(`arXiv:2405.17819`, `P2P3-Gem-27-05-Final.tex`, Section 1 and
Section 2).

## Main declarations

- **Randerath–Schiermeyer–Tewes `(P₂ + P₃, K₃)`-free bound**:
  `colorable_four_of_p2PlusP3_free_cliqueFree_three`,
  `chromaticNumber_le_four_of_p2PlusP3_free_cliqueFree_three`,
  `colorable_four_of_p2PlusP3_free_cliqueNum_le_two`,
  `chromaticNumber_le_four_of_p2PlusP3_free_cliqueNum_le_two`,
  `colorable_four_of_isP2P3GemFree_cliqueNum_le_two`,
  `chromaticNumber_le_four_of_isP2P3GemFree_cliqueNum_le_two`.
- **Diamond vertex partition (`C`, `R`, `S₁`, `S₂`, `S₃`)**:
  `diamondCore`, `diamondRest`, `mem_diamondRest_iff_neighborSet_inter`,
  `diamondPartOne`, `diamondPartTwo`, `diamondPartThree`,
  `isInducedSubgraphFree_pathThree_induce_diamondRest`,
  `colorable_three_induce_diamondRest`, `chromaticNumber_induce_diamondRest_le_three`.
- **Structural claims and `6`-colorability in the diamond-containing case**:
  `compl_diamondRest_union_diamondCore_eq`,
  `isIndepSet_diamondPartOne`, `isIndepSet_diamondPartTwo`,
  `isIndepSet_diamondPartOne_and_diamondPartTwo`, `isIndepSet_diamondPartThree`,
  `isIndepSet_diamondPartOne_union_singleton`, `isIndepSet_diamondPartTwo_union_singleton`,
  `isIndepSet_diamondPartThree_union_singleton`,
  `chromaticNumber_induce_compl_diamondRest_eq_three`,
  `colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four_of_diamond`,
  `colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond`,
  `isP2P3GemFree_diamondGraph`.

## Source correspondence

- **Section 1, line 108 & Corollary `\ref{optchrombd}` (line 137)**:
  `colorable_four_of_p2PlusP3_free_cliqueFree_three`,
  `chromaticNumber_le_four_of_p2PlusP3_free_cliqueFree_three`,
  `chromaticNumber_le_four_of_isP2P3GemFree_cliqueNum_le_two`.
- **Section 2 (`\label{sec:K4}`, lines 203–206)**:
  `diamondCore`, `diamondRest`, `mem_diamondRest_iff_neighborSet_inter`,
  `diamondPartOne`, `diamondPartTwo`, `diamondPartThree`,
  `isInducedSubgraphFree_pathThree_induce_diamondRest`,
  `chromaticNumber_induce_diamondRest_le_three`.
- **Section 2, Claim 1 (`\label{K4freeVpart}`, lines 207–211)**:
  `compl_diamondRest_union_diamondCore_eq`.
- **Section 2, Claim 2 (`\label{K4freest12}`, lines 212–216)**:
  `isIndepSet_diamondPartOne`, `isIndepSet_diamondPartTwo`,
  `isIndepSet_diamondPartOne_and_diamondPartTwo`.
- **Section 2, Claim 3 (`\label{K4freest3}`, lines 218–222)**:
  `isIndepSet_diamondPartThree`.
- **Section 2, conclusion of `\ref{thm:p2p3K4-bnd}` in the diamond case (lines 225–226)**:
  `isIndepSet_diamondPartOne_union_singleton`, `isIndepSet_diamondPartTwo_union_singleton`,
  `isIndepSet_diamondPartThree_union_singleton`,
  `chromaticNumber_induce_compl_diamondRest_eq_three`,
  `colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Private Coloring and Clique-Freeness Helpers -/

section Helpers

private lemma cliqueFree_succ_iff_cliqueNum_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} : G.CliqueFree (k + 1) ↔ G.cliqueNum ≤ k := by
  constructor
  · intro hcf
    by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact hcf.mono hgt s hs
  · intro hle s hs
    have hcard := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hcard
    omega

private lemma colorable_one_induce_of_isIndepSet {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : G.IsIndepSet s) : (G.induce s).Colorable 1 :=
  ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {u v} hadj ↦
    (hs u.2 v.2 (G.ne_of_adj hadj) hadj).elim⟩

private lemma colorable_three_induce_of_cover_isIndepSet {V : Type*} {G : SimpleGraph V}
    {S s₀ s₁ s₂ : Set V} (hcov : S ⊆ s₀ ∪ (s₁ ∪ s₂))
    (h₀ : G.IsIndepSet s₀) (h₁ : G.IsIndepSet s₁) (h₂ : G.IsIndepSet s₂) :
    (G.induce S).Colorable 3 := by
  have h12 : (G.induce (s₁ ∪ s₂)).Colorable 2 :=
    colorable_induce_of_subset_union Set.Subset.rfl
      (colorable_one_induce_of_isIndepSet h₁) (colorable_one_induce_of_isIndepSet h₂)
  exact colorable_induce_of_subset_union hcov (colorable_one_induce_of_isIndepSet h₀) h12

private lemma colorable_four_of_cover_isIndepSet {V : Type*} {G : SimpleGraph V}
    {s₀ s₁ s₂ s₃ : Set V} (hcov : ∀ v : V, v ∈ s₀ ∪ s₁ ∨ v ∈ s₂ ∪ s₃)
    (h₀ : G.IsIndepSet s₀) (h₁ : G.IsIndepSet s₁)
    (h₂ : G.IsIndepSet s₂) (h₃ : G.IsIndepSet s₃) :
    G.Colorable 4 := by
  have h01 : (G.induce (s₀ ∪ s₁)).Colorable 2 :=
    colorable_induce_of_subset_union Set.Subset.rfl
      (colorable_one_induce_of_isIndepSet h₀) (colorable_one_induce_of_isIndepSet h₁)
  have h23 : (G.induce (s₂ ∪ s₃)).Colorable 2 :=
    colorable_induce_of_subset_union Set.Subset.rfl
      (colorable_one_induce_of_isIndepSet h₂) (colorable_one_induce_of_isIndepSet h₃)
  exact colorable_of_union_induce hcov h01 h23

private lemma not_four_clique_of_cliqueFree_four {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 4) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  let f : Fin 4 ↪ V :=
    ⟨![a, b, c, d], fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd heq (by first
            | exact hab.ne | exact hab.ne.symm
            | exact hac.ne | exact hac.ne.symm
            | exact had.ne | exact had.ne.symm
            | exact hbc.ne | exact hbc.ne.symm
            | exact hbd.ne | exact hbd.ne.symm
            | exact hcd.ne | exact hcd.ne.symm)⟩
  refine hcf (Finset.univ.map f) ⟨?_, by simp⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hab | exact hab.symm
    | exact hac | exact hac.symm
    | exact had | exact had.symm
    | exact hbc | exact hbc.symm
    | exact hbd | exact hbd.symm
    | exact hcd | exact hcd.symm

/-- In a `(gem, K₄)`-free graph, if `z` is complete to `{u₁, u₂, c, d}`, `u₁u₂` and `cd` are edges,
and `d` is anticomplete to `{u₁, u₂}`, then `c` is also anticomplete to `{u₁, u₂}`. -/
private lemma not_adj_pair_of_gem_free_cliqueFree_four {V : Type*} {G : SimpleGraph V}
    (hgem : G.IsInducedSubgraphFree gemGraph) (hcf : G.CliqueFree 4)
    {z u₁ u₂ c d : V}
    (hzu₁ : G.Adj z u₁) (hzu₂ : G.Adj z u₂) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hu₁₂ : G.Adj u₁ u₂) (hcd : G.Adj c d)
    (hnu₁d : ¬ G.Adj u₁ d) (hnu₂d : ¬ G.Adj u₂ d) :
    ¬ G.Adj u₁ c ∧ ¬ G.Adj u₂ c := by
  have step {a b : V} (hab : G.Adj a b) (hza : G.Adj z a) (hzb : G.Adj z b)
      (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) (hnac : ¬ G.Adj a c) : ¬ G.Adj b c := fun hbc ↦ by
    have hac_ne : a ≠ c := fun h ↦ hnad (h ▸ hcd)
    have had_ne : a ≠ d := fun h ↦ hnbd (h ▸ hab.symm)
    have hbd_ne : b ≠ d := fun h ↦ hnad (h ▸ hab)
    exact ((isInducedSubgraphFree_iff G gemGraph).mp hgem).false
      (gemEmbeddingOfVertices z a b c d hac_ne had_ne hbd_ne hza hzb hzc hzd hab hbc hcd
        hnac hnad hnbd)
  have hnot_both : ¬ (G.Adj u₁ c ∧ G.Adj u₂ c) := fun ⟨h1c, h2c⟩ ↦
    not_four_clique_of_cliqueFree_four hcf hzu₁ hzu₂ hzc hu₁₂ h1c h2c
  refine ⟨fun h1c ↦ ?_, fun h2c ↦ ?_⟩
  · have hn2c : ¬ G.Adj u₂ c := fun h2c ↦ hnot_both ⟨h1c, h2c⟩
    exact step hu₁₂.symm hzu₂ hzu₁ hnu₂d hnu₁d hn2c h1c
  · have hn1c : ¬ G.Adj u₁ c := fun h1c ↦ hnot_both ⟨h1c, h2c⟩
    exact step hu₁₂ hzu₁ hzu₂ hnu₁d hnu₂d hn1c h2c

private lemma isIndepSet_union_singleton {V : Type*} {G : SimpleGraph V} {S : Set V} {v : V}
    (hS : G.IsIndepSet S) (hv : ∀ u ∈ S, ¬ G.Adj u v) :
    G.IsIndepSet (S ∪ {v}) := by
  rintro a (ha | rfl) b (hb | rfl) hab
  · exact hS ha hb hab
  · exact hv a ha
  · exact fun h ↦ hv b hb h.symm
  · exact (hab rfl).elim

end Helpers

/-! ### 2. Randerath–Schiermeyer–Tewes `(P₂ + P₃, K₃)`-Free `4`-Colorability Bound -/

section TriangleFreeBound

/-- Every finite `(P₂ + P₃, K₃)`-free simple graph is `4`-colorable (in Lean with standard
axioms). -/
theorem colorable_four_of_p2PlusP3_free_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hK3 : G.CliqueFree 3) :
    G.Colorable 4 := by
  by_cases hP3 : G.IsInducedSubgraphFree (pathGraph 3)
  · have hcl : G.cliqueNum ≤ 2 := (cliqueFree_succ_iff_cliqueNum_le (k := 2)).mp hK3
    exact (colorable_cliqueNum_of_pathGraph_three_free hP3).mono (by omega)
  · have hne : Nonempty (pathGraph 3 ↪g G) :=
      not_isEmpty_iff.mp fun he ↦ hP3 ((isInducedSubgraphFree_iff G (pathGraph 3)).mpr he)
    obtain ⟨e⟩ := hne
    let v₀ := e 0
    let v₁ := e 1
    let v₂ := e 2
    have hv₀₂ : v₀ ≠ v₂ := e.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    have h01 : G.Adj v₀ v₁ := e.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
    have h12 : G.Adj v₁ v₂ := e.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
    have hn02 : ¬ G.Adj v₀ v₂ :=
      mt (e.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
    let N₀ : Set V := G.neighborSet v₀
    let N₁ : Set V := G.neighborSet v₁
    let N₂ : Set V := G.neighborSet v₂
    let S₃ : Set V := (N₀ ∪ N₁ ∪ N₂)ᶜ
    have hS₃ : G.IsIndepSet S₃ := by
      intro u hu w hw _ huw
      simp only [S₃, N₀, N₁, N₂, Set.mem_compl_iff, Set.mem_union, mem_neighborSet] at hu hw
      push Not at hu hw
      exact ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hP).false
        (p2PlusP3EmbeddingOfVertices u w v₀ v₁ v₂ hv₀₂ huw h01 h12 hn02
          (mt Adj.symm hu.1.1) (mt Adj.symm hu.1.2) (mt Adj.symm hu.2)
          (mt Adj.symm hw.1.1) (mt Adj.symm hw.1.2) (mt Adj.symm hw.2))
    refine colorable_four_of_cover_isIndepSet (s₀ := N₀) (s₁ := N₁) (s₂ := N₂) (s₃ := S₃)
      (fun v ↦ ?_)
      (G.isIndepSet_neighborSet_of_triangleFree hK3 v₀)
      (G.isIndepSet_neighborSet_of_triangleFree hK3 v₁)
      (G.isIndepSet_neighborSet_of_triangleFree hK3 v₂)
      hS₃
    by_cases hv : v ∈ N₀ ∪ N₁ ∪ N₂
    · rcases hv with hv01 | hv2
      · exact .inl hv01
      · exact .inr (.inl hv2)
    · exact .inr (.inr hv)

/-- Every finite `(P₂ + P₃, K₃)`-free simple graph satisfies `χ(G) ≤ 4` (in Lean with standard
axioms). -/
theorem chromaticNumber_le_four_of_p2PlusP3_free_cliqueFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hK3 : G.CliqueFree 3) :
    G.chromaticNumber ≤ 4 := by
  simpa using (colorable_four_of_p2PlusP3_free_cliqueFree_three hP hK3).chromaticNumber_le

/-- Every finite `(P₂ + P₃)`-free simple graph with `ω(G) ≤ 2` is `4`-colorable. -/
theorem colorable_four_of_p2PlusP3_free_cliqueNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hcl : G.cliqueNum ≤ 2) :
    G.Colorable 4 :=
  colorable_four_of_p2PlusP3_free_cliqueFree_three hP
    ((cliqueFree_succ_iff_cliqueNum_le (k := 2)).mpr hcl)

/-- Every finite `(P₂ + P₃)`-free simple graph with `ω(G) ≤ 2` satisfies `χ(G) ≤ 4`. -/
theorem chromaticNumber_le_four_of_p2PlusP3_free_cliqueNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hcl : G.cliqueNum ≤ 2) :
    G.chromaticNumber ≤ 4 := by
  simpa using (colorable_four_of_p2PlusP3_free_cliqueNum_le_two hP hcl).chromaticNumber_le

/-- Every finite `(P₂ + P₃, gem)`-free simple graph with `ω(G) ≤ 2` is `4`-colorable. -/
theorem colorable_four_of_isP2P3GemFree_cliqueNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 2) :
    G.Colorable 4 :=
  colorable_four_of_p2PlusP3_free_cliqueNum_le_two hG.1 hcl

/-- Every finite `(P₂ + P₃, gem)`-free simple graph with `ω(G) ≤ 2` satisfies `χ(G) ≤ 4`. -/
theorem chromaticNumber_le_four_of_isP2P3GemFree_cliqueNum_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 2) :
    G.chromaticNumber ≤ 4 := by
  simpa using (colorable_four_of_isP2P3GemFree_cliqueNum_le_two hG hcl).chromaticNumber_le

end TriangleFreeBound

/-! ### 3. Diamond Vertex Partition (`C`, `R`, `S₁`, `S₂`, `S₃`) and `6`-Colorability Bound -/

section DiamondPartition

variable {V : Type*} {G : SimpleGraph V}

private lemma diamond_adj_zero_one (e : diamondGraph ↪g G) : G.Adj (e 0) (e 1) :=
  e.map_adj_iff.mpr (by decide : diamondGraph.Adj 0 1)

private lemma diamond_adj_one_two (e : diamondGraph ↪g G) : G.Adj (e 1) (e 2) :=
  e.map_adj_iff.mpr (by decide : diamondGraph.Adj 1 2)

private lemma diamond_adj_zero_two (e : diamondGraph ↪g G) : G.Adj (e 0) (e 2) :=
  e.map_adj_iff.mpr (by decide : diamondGraph.Adj 0 2)

private lemma diamond_adj_three_one (e : diamondGraph ↪g G) : G.Adj (e 3) (e 1) :=
  e.map_adj_iff.mpr (by decide : diamondGraph.Adj 3 1)

private lemma diamond_adj_three_two (e : diamondGraph ↪g G) : G.Adj (e 3) (e 2) :=
  e.map_adj_iff.mpr (by decide : diamondGraph.Adj 3 2)

private lemma diamond_not_adj_three_zero (e : diamondGraph ↪g G) : ¬ G.Adj (e 3) (e 0) :=
  mt (e.map_adj_iff (v := 3) (w := 0)).mp (by decide : ¬ diamondGraph.Adj 3 0)

/-- Given an induced diamond `e : diamondGraph ↪g G` (with triangle `v₁ = e 0`, `v₂ = e 1`,
`v₃ = e 2` and fourth vertex `x = e 3` adjacent to `v₂, v₃` and nonadjacent to `v₁`),
`diamondCore e` is the triangle vertex set `C = {v₁, v₂, v₃}`. -/
def diamondCore (e : diamondGraph ↪g G) : Set V :=
  {e 0, e 1, e 2}

lemma diamondCore_def (e : diamondGraph ↪g G) :
    diamondCore e = ({e 0, e 1, e 2} : Set V) := rfl

@[simp, grind =]
theorem mem_diamondCore_iff {e : diamondGraph ↪g G} {v : V} :
    v ∈ diamondCore e ↔ v = e 0 ∨ v = e 1 ∨ v = e 2 := by
  simp [diamondCore]

/-- Given an induced diamond `e : diamondGraph ↪g G`, `diamondRest e` is the subset `R` of vertices
outside `C = {e 0, e 1, e 2}` whose neighborhood in `C` is either `{e 0}` or `∅`. -/
def diamondRest (e : diamondGraph ↪g G) : Set V :=
  {v ∈ (diamondCore e)ᶜ |
    (G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2)) ∨
    (¬ G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2))}

lemma diamondRest_def (e : diamondGraph ↪g G) :
    diamondRest e =
      {v ∈ (diamondCore e)ᶜ |
        (G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2)) ∨
        (¬ G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2))} := rfl

@[simp, grind =]
theorem mem_diamondRest_iff {e : diamondGraph ↪g G} {v : V} :
    v ∈ diamondRest e ↔
      v ∉ diamondCore e ∧
        ((G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2)) ∨
          (¬ G.Adj v (e 0) ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2))) := Iff.rfl

/-- Simplified adjacency characterization of `diamondRest e`: a vertex outside `diamondCore e`
belongs to `diamondRest e` iff it is anticomplete to `{e 1, e 2}`. -/
theorem mem_diamondRest_iff_not_adj {e : diamondGraph ↪g G} {v : V} :
    v ∈ diamondRest e ↔ v ∉ diamondCore e ∧ ¬ G.Adj v (e 1) ∧ ¬ G.Adj v (e 2) := by
  rw [mem_diamondRest_iff]
  constructor
  · rintro ⟨hv, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;> exact ⟨hv, h1, h2⟩
  · rintro ⟨hv, h1, h2⟩
    by_cases h0 : G.Adj v (e 0)
    · exact ⟨hv, .inl ⟨h0, h1, h2⟩⟩
    · exact ⟨hv, .inr ⟨h0, h1, h2⟩⟩

/-- Equivalence of `diamondRest e` with the neighborhood-intersection formulation
`N(v) ∩ C = {v₁} ∨ N(v) ∩ C = ∅` for `v ∈ V \ C`. -/
theorem mem_diamondRest_iff_neighborSet_inter {e : diamondGraph ↪g G} {v : V} :
    v ∈ diamondRest e ↔
      v ∉ diamondCore e ∧
        (G.neighborSet v ∩ diamondCore e = {e 0} ∨
          G.neighborSet v ∩ diamondCore e = ∅) := by
  rw [mem_diamondRest_iff]
  have h10 : e 1 ≠ e 0 := e.injective.ne (by decide : (1 : Fin 4) ≠ 0)
  have h20 : e 2 ≠ e 0 := e.injective.ne (by decide : (2 : Fin 4) ≠ 0)
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨h0, hn1, hn2⟩ | ⟨hn0, hn1, hn2⟩)
    · left
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, mem_diamondCore_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, rfl | rfl | rfl⟩
        · rfl
        · exact (hn1 hw).elim
        · exact (hn2 hw).elim
      · rintro rfl
        exact ⟨h0, .inl rfl⟩
    · right
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, mem_diamondCore_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro hw (rfl | rfl | rfl)
      · exact hn0 hw
      · exact hn1 hw
      · exact hn2 hw
  · rintro (hsingleton | hempty)
    · left
      have h0_mem : e 0 ∈ G.neighborSet v ∩ diamondCore e := by simp [hsingleton]
      have h1_not : e 1 ∉ G.neighborSet v ∩ diamondCore e := by simp [hsingleton, h10]
      have h2_not : e 2 ∉ G.neighborSet v ∩ diamondCore e := by simp [hsingleton, h20]
      refine ⟨h0_mem.1, ?_, ?_⟩
      · exact fun h1 ↦ h1_not ⟨h1, .inr (.inl rfl)⟩
      · exact fun h2 ↦ h2_not ⟨h2, .inr (.inr rfl)⟩
    · right
      have hnot (w : V) (hw : w ∈ diamondCore e) : ¬ G.Adj v w := fun hadj ↦ by
        have : w ∈ (∅ : Set V) := hempty ▸ ⟨hadj, hw⟩
        exact this
      exact ⟨hnot (e 0) (.inl rfl), hnot (e 1) (.inr (.inl rfl)), hnot (e 2) (.inr (.inr rfl))⟩

/-- The part `S₁ = {u ∈ (R ∪ C)ᶜ | ¬ G.Adj u v₁ ∧ G.Adj u v₂}` associated with an induced
diamond `e : diamondGraph ↪g G`. -/
def diamondPartOne (e : diamondGraph ↪g G) : Set V :=
  {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 0) ∧ G.Adj u (e 1)}

lemma diamondPartOne_def (e : diamondGraph ↪g G) :
    diamondPartOne e =
      {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 0) ∧ G.Adj u (e 1)} := rfl

@[simp, grind =]
theorem mem_diamondPartOne_iff {e : diamondGraph ↪g G} {u : V} :
    u ∈ diamondPartOne e ↔
      u ∉ diamondRest e ∪ diamondCore e ∧ ¬ G.Adj u (e 0) ∧ G.Adj u (e 1) := Iff.rfl

/-- The part `S₂ = {u ∈ (R ∪ C)ᶜ | ¬ G.Adj u v₂ ∧ G.Adj u v₃}` associated with an induced
diamond `e : diamondGraph ↪g G`. -/
def diamondPartTwo (e : diamondGraph ↪g G) : Set V :=
  {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 1) ∧ G.Adj u (e 2)}

lemma diamondPartTwo_def (e : diamondGraph ↪g G) :
    diamondPartTwo e =
      {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 1) ∧ G.Adj u (e 2)} := rfl

@[simp, grind =]
theorem mem_diamondPartTwo_iff {e : diamondGraph ↪g G} {u : V} :
    u ∈ diamondPartTwo e ↔
      u ∉ diamondRest e ∪ diamondCore e ∧ ¬ G.Adj u (e 1) ∧ G.Adj u (e 2) := Iff.rfl

/-- The part `S₃ = {u ∈ (R ∪ C)ᶜ | ¬ G.Adj u v₃ ∧ G.Adj u v₁}` associated with an induced
diamond `e : diamondGraph ↪g G`. -/
def diamondPartThree (e : diamondGraph ↪g G) : Set V :=
  {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 2) ∧ G.Adj u (e 0)}

lemma diamondPartThree_def (e : diamondGraph ↪g G) :
    diamondPartThree e =
      {u ∈ (diamondRest e ∪ diamondCore e)ᶜ | ¬ G.Adj u (e 2) ∧ G.Adj u (e 0)} := rfl

@[simp, grind =]
theorem mem_diamondPartThree_iff {e : diamondGraph ↪g G} {u : V} :
    u ∈ diamondPartThree e ↔
      u ∉ diamondRest e ∪ diamondCore e ∧ ¬ G.Adj u (e 2) ∧ G.Adj u (e 0) := Iff.rfl

/-- The fourth diamond vertex `x = e 3` belongs to `diamondPartOne e`, and `diamondCore e` is
contained in `(diamondRest e)ᶜ`. -/
theorem diamond_three_mem_diamondPartOne (e : diamondGraph ↪g G) :
    e 3 ∈ diamondPartOne e ∧ diamondCore e ⊆ (diamondRest e)ᶜ := by
  refine ⟨⟨?_, diamond_not_adj_three_zero e, diamond_adj_three_one e⟩,
    fun v hv hr ↦ hr.1 hv⟩
  rintro (hr | hc)
  · exact (mem_diamondRest_iff_not_adj.mp hr).2.1 (diamond_adj_three_one e)
  · rcases hc with h | h | h
    · exact absurd (e.injective h) (by decide)
    · exact absurd (e.injective h) (by decide)
    · exact absurd (e.injective h) (by decide)

/-- In a `(P₂ + P₃)`-free graph `G`, the subgraph `G[R]` induced by `diamondRest e` is `P₃`-free,
since the edge `{e 1, e 2}` is anticomplete to `diamondRest e`. -/
theorem isInducedSubgraphFree_pathThree_induce_diamondRest
    (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)).IsInducedSubgraphFree (pathGraph 3) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let w₁ := (f 0).1
  let w₂ := (f 1).1
  let w₃ := (f 2).1
  have hw₁₃ : w₁ ≠ w₃ := fun h ↦
    have : (0 : Fin 3) = 2 := f.injective (Subtype.ext h)
    by contradiction
  have hw₁₂ : G.Adj w₁ w₂ := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
  have hw₂₃ : G.Adj w₂ w₃ := f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
  have hnw₁₃ : ¬ G.Adj w₁ w₃ :=
    mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 3).Adj 0 2)
  have hr₁ := (mem_diamondRest_iff_not_adj.mp (f 0).2).2
  have hr₂ := (mem_diamondRest_iff_not_adj.mp (f 1).2).2
  have hr₃ := (mem_diamondRest_iff_not_adj.mp (f 2).2).2
  exact ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hP).false
    (p2PlusP3EmbeddingOfVertices (e 1) (e 2) w₁ w₂ w₃ hw₁₃ (diamond_adj_one_two e)
      hw₁₂ hw₂₃ hnw₁₃
      (mt Adj.symm hr₁.1) (mt Adj.symm hr₂.1) (mt Adj.symm hr₃.1)
      (mt Adj.symm hr₁.2) (mt Adj.symm hr₂.2) (mt Adj.symm hr₃.2))

/-- In a finite `(P₂ + P₃)`-free, `K₄`-free graph `G`, the subgraph `G[R]` induced by
`diamondRest e` is `3`-colorable. -/
theorem colorable_three_induce_diamondRest [Finite V]
    (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)).Colorable 3 := by
  have hP3 := isInducedSubgraphFree_pathThree_induce_diamondRest hP e
  have hcl : G.cliqueNum ≤ 3 := (cliqueFree_succ_iff_cliqueNum_le (k := 3)).mp hcf
  exact (colorable_cliqueNum_of_pathGraph_three_free hP3).mono
    ((G.cliqueNum_induce_le (diamondRest e)).trans hcl)

/-- In a finite `(P₂ + P₃)`-free, `K₄`-free graph `G`, `χ(G[R]) ≤ 3`. -/
theorem chromaticNumber_induce_diamondRest_le_three [Finite V]
    (hP : G.IsInducedSubgraphFree p2PlusP3Graph) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)).chromaticNumber ≤ 3 := by
  simpa using (colorable_three_induce_diamondRest hP hcf e).chromaticNumber_le

/-- Partition of `V \ (R ∪ C)` in a `K₄`-free graph containing an induced diamond:
`(R ∪ C)ᶜ = S₁ ∪ S₂ ∪ S₃`. -/
theorem compl_diamondRest_union_diamondCore_eq (hcf : G.CliqueFree 4) (e : diamondGraph ↪g G) :
    (diamondRest e ∪ diamondCore e)ᶜ =
      diamondPartOne e ∪ diamondPartTwo e ∪ diamondPartThree e := by
  ext u
  constructor
  · intro hu
    have huR : u ∉ diamondRest e := fun hr ↦ hu (.inl hr)
    have huC : u ∉ diamondCore e := fun hc ↦ hu (.inr hc)
    have hadj12 : G.Adj u (e 1) ∨ G.Adj u (e 2) := by
      by_contra hnot
      push Not at hnot
      exact huR (mem_diamondRest_iff_not_adj.mpr ⟨huC, hnot.1, hnot.2⟩)
    by_cases hu1 : G.Adj u (e 1)
    · by_cases hu0 : G.Adj u (e 0)
      · have hnu2 : ¬ G.Adj u (e 2) := fun hu2 ↦
          not_four_clique_of_cliqueFree_four hcf hu0 hu1 hu2
            (diamond_adj_zero_one e) (diamond_adj_zero_two e) (diamond_adj_one_two e)
        exact .inr ⟨hu, hnu2, hu0⟩
      · exact .inl (.inl ⟨hu, hu0, hu1⟩)
    · have hu2 : G.Adj u (e 2) := hadj12.resolve_left hu1
      exact .inl (.inr ⟨hu, hu1, hu2⟩)
  · rintro ((⟨hu, -⟩ | ⟨hu, -⟩) | ⟨hu, -⟩) <;> exact hu

/-- Stability of `S₁ = diamondPartOne e` in a `(P₂ + P₃, gem, K₄)`-free graph. -/
theorem isIndepSet_diamondPartOne (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartOne e) := by
  intro u₁ hu₁ u₂ hu₂ _ hu₁₂
  obtain ⟨-, hnu₁0, hu₁1⟩ := hu₁
  obtain ⟨-, hnu₂0, hu₂1⟩ := hu₂
  have ⟨hnu₁2, hnu₂2⟩ :=
    not_adj_pair_of_gem_free_cliqueFree_four hG.2 hcf
      hu₁1.symm hu₂1.symm (diamond_adj_one_two e) (diamond_adj_zero_one e).symm
      hu₁₂ (diamond_adj_zero_two e).symm hnu₁0 hnu₂0
  have ⟨hnu₁3, hnu₂3⟩ :=
    not_adj_pair_of_gem_free_cliqueFree_four hG.2 hcf
      hu₁1.symm hu₂1.symm (diamond_adj_three_one e).symm (diamond_adj_one_two e)
      hu₁₂ (diamond_adj_three_two e) hnu₁2 hnu₂2
  exact hG.not_p2PlusP3
    (e.injective.ne (by decide : (3 : Fin 4) ≠ 0))
    hu₁₂ (diamond_adj_three_two e) (diamond_adj_zero_two e).symm (diamond_not_adj_three_zero e)
    hnu₁3 hnu₁2 hnu₁0 hnu₂3 hnu₂2 hnu₂0

/-- Stability of `S₂ = diamondPartTwo e` in a `(P₂ + P₃, gem, K₄)`-free graph. -/
theorem isIndepSet_diamondPartTwo (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartTwo e) := by
  intro u₁ hu₁ u₂ hu₂ _ hu₁₂
  obtain ⟨-, hnu₁1, hu₁2⟩ := hu₁
  obtain ⟨-, hnu₂1, hu₂2⟩ := hu₂
  have ⟨hnu₁0, hnu₂0⟩ :=
    not_adj_pair_of_gem_free_cliqueFree_four hG.2 hcf
      hu₁2.symm hu₂2.symm (diamond_adj_zero_two e).symm (diamond_adj_one_two e).symm
      hu₁₂ (diamond_adj_zero_one e) hnu₁1 hnu₂1
  have ⟨hnu₁3, hnu₂3⟩ :=
    not_adj_pair_of_gem_free_cliqueFree_four hG.2 hcf
      hu₁2.symm hu₂2.symm (diamond_adj_three_two e).symm (diamond_adj_one_two e).symm
      hu₁₂ (diamond_adj_three_one e) hnu₁1 hnu₂1
  exact hG.not_p2PlusP3
    (e.injective.ne (by decide : (3 : Fin 4) ≠ 0))
    hu₁₂ (diamond_adj_three_one e) (diamond_adj_zero_one e).symm (diamond_not_adj_three_zero e)
    hnu₁3 hnu₁1 hnu₁0 hnu₂3 hnu₂1 hnu₂0

/-- Combined stability of `S₁` and `S₂` in a `(P₂ + P₃, gem, K₄)`-free graph. -/
theorem isIndepSet_diamondPartOne_and_diamondPartTwo (hG : IsP2P3GemFree G)
    (hcf : G.CliqueFree 4) (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartOne e) ∧ G.IsIndepSet (diamondPartTwo e) :=
  ⟨isIndepSet_diamondPartOne hG hcf e, isIndepSet_diamondPartTwo hG hcf e⟩

/-- Stability of `S₃ = diamondPartThree e` in a `K₄`-free graph. -/
theorem isIndepSet_diamondPartThree (hcf : G.CliqueFree 4) (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartThree e) := by
  intro u₁ hu₁ u₂ hu₂ _ hu₁₂
  obtain ⟨hu₁RC, hnu₁2, hu₁0⟩ := hu₁
  obtain ⟨hu₂RC, hnu₂2, hu₂0⟩ := hu₂
  have hu₁1 : G.Adj u₁ (e 1) := by
    by_contra hnu₁1
    exact hu₁RC (.inl (mem_diamondRest_iff_not_adj.mpr
      ⟨fun hc ↦ hu₁RC (.inr hc), hnu₁1, hnu₁2⟩))
  have hu₂1 : G.Adj u₂ (e 1) := by
    by_contra hnu₂1
    exact hu₂RC (.inl (mem_diamondRest_iff_not_adj.mpr
      ⟨fun hc ↦ hu₂RC (.inr hc), hnu₂1, hnu₂2⟩))
  exact not_four_clique_of_cliqueFree_four hcf
    hu₁₂ hu₁0 hu₁1 hu₂0 hu₂1 (diamond_adj_zero_one e)

/-- `S₁ ∪ {v₁}` is an independent set in a `(P₂ + P₃, gem, K₄)`-free graph. -/
theorem isIndepSet_diamondPartOne_union_singleton (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartOne e ∪ {e 0}) :=
  isIndepSet_union_singleton (isIndepSet_diamondPartOne hG hcf e) fun _ hu ↦ hu.2.1

/-- `S₂ ∪ {v₂}` is an independent set in a `(P₂ + P₃, gem, K₄)`-free graph. -/
theorem isIndepSet_diamondPartTwo_union_singleton (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartTwo e ∪ {e 1}) :=
  isIndepSet_union_singleton (isIndepSet_diamondPartTwo hG hcf e) fun _ hu ↦ hu.2.1

/-- `S₃ ∪ {v₃}` is an independent set in a `K₄`-free graph. -/
theorem isIndepSet_diamondPartThree_union_singleton (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    G.IsIndepSet (diamondPartThree e ∪ {e 2}) :=
  isIndepSet_union_singleton (isIndepSet_diamondPartThree hcf e) fun _ hu ↦ hu.2.1

/-- Decomposition of `V \ R` into the three independent sets `S₁ ∪ {v₁}`, `S₂ ∪ {v₂}`, and
`S₃ ∪ {v₃}` in a `K₄`-free graph. -/
theorem compl_diamondRest_eq_union (hcf : G.CliqueFree 4) (e : diamondGraph ↪g G) :
    (diamondRest e)ᶜ =
      (diamondPartOne e ∪ {e 0}) ∪ (diamondPartTwo e ∪ {e 1}) ∪ (diamondPartThree e ∪ {e 2}) := by
  have hpart := compl_diamondRest_union_diamondCore_eq hcf e
  have hCsub : diamondCore e ⊆ (diamondRest e)ᶜ := (diamond_three_mem_diamondPartOne e).2
  ext u
  constructor
  · intro hu
    by_cases huC : u ∈ diamondCore e
    · rcases huC with rfl | rfl | rfl
      · exact .inl (.inl (.inr rfl))
      · exact .inl (.inr (.inr rfl))
      · exact .inr (.inr rfl)
    · have huRC : u ∈ (diamondRest e ∪ diamondCore e)ᶜ := fun h ↦ h.elim hu huC
      rw [hpart] at huRC
      rcases huRC with (h1 | h2) | h3
      · exact .inl (.inl (.inl h1))
      · exact .inl (.inr (.inl h2))
      · exact .inr (.inl h3)
  · rintro (((⟨hu, -⟩ | rfl) | (⟨hu, -⟩ | rfl)) | (⟨hu, -⟩ | rfl))
    · exact fun hr ↦ hu (.inl hr)
    · exact hCsub (.inl rfl)
    · exact fun hr ↦ hu (.inl hr)
    · exact hCsub (.inr (.inl rfl))
    · exact fun hr ↦ hu (.inl hr)
    · exact hCsub (.inr (.inr rfl))

/-- In a `(P₂ + P₃, gem, K₄)`-free graph `G`, the induced subgraph `G[V \ R]` is `3`-colorable. -/
theorem colorable_three_induce_compl_diamondRest (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)ᶜ).Colorable 3 := by
  refine colorable_three_induce_of_cover_isIndepSet
    (s₀ := diamondPartOne e ∪ {e 0})
    (s₁ := diamondPartTwo e ∪ {e 1})
    (s₂ := diamondPartThree e ∪ {e 2})
    (fun u hu ↦ ?_)
    (isIndepSet_diamondPartOne_union_singleton hG hcf e)
    (isIndepSet_diamondPartTwo_union_singleton hG hcf e)
    (isIndepSet_diamondPartThree_union_singleton hcf e)
  rw [compl_diamondRest_eq_union hcf e] at hu
  rcases hu with (h1 | h2) | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr h3)

/-- Exact chromatic number `χ(G[V \ R]) = 3` in any `(P₂ + P₃, gem, K₄)`-free graph `G`
containing an induced diamond `e : diamondGraph ↪g G`. -/
theorem chromaticNumber_induce_compl_diamondRest_eq_three (hG : IsP2P3GemFree G)
    (hcf : G.CliqueFree 4) (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)ᶜ).chromaticNumber = 3 := by
  apply le_antisymm
  · simpa using (colorable_three_induce_compl_diamondRest hG hcf e).chromaticNumber_le
  · have hCsub : diamondCore e ⊆ (diamondRest e)ᶜ := (diamond_three_mem_diamondPartOne e).2
    let f : Fin 3 → ((diamondRest e)ᶜ : Set V)
      | 0 => ⟨e 0, hCsub (.inl rfl)⟩
      | 1 => ⟨e 1, hCsub (.inr (.inl rfl))⟩
      | 2 => ⟨e 2, hCsub (.inr (.inr rfl))⟩
    have hf : Pairwise fun i j ↦ (G.induce (diamondRest e)ᶜ).Adj (f i) (f j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact diamond_adj_zero_one e
        | exact (diamond_adj_zero_one e).symm
        | exact diamond_adj_zero_two e
        | exact (diamond_adj_zero_two e).symm
        | exact diamond_adj_one_two e
        | exact (diamond_adj_one_two e).symm
    simpa using le_chromaticNumber_of_pairwise_adj (n := 3) (by simp) f hf

/-- Exact chromatic number `χ(G[V \ R]) = 3` in a finite `(P₂ + P₃, gem)`-free graph `G` with
`ω(G) ≤ 3` containing an induced diamond `e : diamondGraph ↪g G`. -/
theorem chromaticNumber_induce_compl_diamondRest_eq_three_of_cliqueNum_le_three [Finite V]
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3) (e : diamondGraph ↪g G) :
    (G.induce (diamondRest e)ᶜ).chromaticNumber = 3 :=
  chromaticNumber_induce_compl_diamondRest_eq_three hG
    ((cliqueFree_succ_iff_cliqueNum_le (k := 3)).mpr hcl) e

/-- Every finite `(P₂ + P₃, gem, K₄)`-free graph containing an induced diamond is
`6`-colorable (under standard Lean axioms). -/
theorem colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond [Finite V]
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4) (hdiam : Nonempty (diamondGraph ↪g G)) :
    G.Colorable 6 := by
  obtain ⟨e⟩ := hdiam
  exact colorable_of_union_induce (t₁ := diamondRest e) (t₂ := (diamondRest e)ᶜ)
    (fun v ↦ em (v ∈ diamondRest e))
    (colorable_three_induce_diamondRest hG.1 hcf e)
    (colorable_three_induce_compl_diamondRest hG hcf e)

/-- Every finite `(P₂ + P₃, gem, K₄)`-free graph containing an induced diamond satisfies
`χ(G) ≤ 6` (under standard Lean axioms). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four_of_diamond [Finite V]
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4) (hdiam : Nonempty (diamondGraph ↪g G)) :
    G.chromaticNumber ≤ 6 := by
  simpa using
    (colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond hG hcf hdiam).chromaticNumber_le

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≤ 3` containing an induced diamond is
`6`-colorable (under standard Lean axioms). -/
theorem colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond [Finite V]
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3) (hdiam : Nonempty (diamondGraph ↪g G)) :
    G.Colorable 6 :=
  colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond hG
    ((cliqueFree_succ_iff_cliqueNum_le (k := 3)).mpr hcl) hdiam

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≤ 3` containing an induced diamond
satisfies `χ(G) ≤ 6` (under standard Lean axioms). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond [Finite V]
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3) (hdiam : Nonempty (diamondGraph ↪g G)) :
    G.chromaticNumber ≤ 6 := by
  simpa using
    (colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond hG hcl hdiam).chromaticNumber_le

/-- Non-vacuity witness: `diamondGraph` itself is `(P₂ + P₃, gem)`-free with `ω = 3` and
contains an induced diamond (`Embedding.refl`). -/
theorem isP2P3GemFree_diamondGraph : IsP2P3GemFree diamondGraph := by
  constructor
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hle : Fintype.card (Fin 2 ⊕ Fin 3) ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective f f.injective
    simp at hle
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hle : Fintype.card (Fin 1 ⊕ Fin 4) ≤ Fintype.card (Fin 4) :=
      Fintype.card_le_of_injective f f.injective
    simp at hle

end DiamondPartition

end Papers.arxiv_2405_17819
