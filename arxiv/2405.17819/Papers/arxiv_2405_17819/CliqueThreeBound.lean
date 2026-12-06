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

public import Papers.arxiv_2405_17819.CycleFiveBounds
public import Papers.arxiv_2405_17819.DiamondBound

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The `6`-Colorability Bound for `(P₂ + P₃, gem)`-Free Graphs with `ω(G) = 3`

Formalization (using Lean's standard axioms together with the Strong Perfect Graph Theorem
megatheorem `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` via
`IsP2P3GemFree.colorable_cliqueNum_of_cycleFive_free`) of the `6`-colorability bound for finite
diamond-free `(P₂ + P₃, gem, K₄)`-free graphs and the main `χ(G) ≤ 6` theorem for all finite
`(P₂ + P₃, gem)`-free graphs with `ω(G) = 3` (or `ω(G) ≤ 3`) from Arnab Char and T. Karthick,
*An optimal chromatic bound for ($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819v1`,
`P2P3-Gem-27-05-Final.tex`, Section 1 and Section 2).

Rather than importing the external `(P₂ + P₃, diamond)`-free `χ`-bound of Cameron, Huang, and
Merkel cited in Section 2, we prove the needed diamond-free `(P₂ + P₃, gem, K₄)`-free `6`-coloring
directly using the `C₅`-partition infrastructure from `CycleFiveParts` and `CycleFiveBounds`:
if `G` is `C₅`-free then `G` is perfect (`χ(G) = ω(G) ≤ 3 ≤ 6`), and if `G` contains an induced
`C₅` then diamond-freeness forces `F₁`- and `F₂`-freeness and yields a `(3 + 1 + 2)`-coloring
across `A ∪ B ∪ C ∪ T ∪ X₀`, `X₁ ∪ (Z \ Z₁)`, and `(X₂ ∪ X₃ ∪ X₄) ∪ Z₁`. Combining this with
`colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond` from `DiamondBound` establishes
`χ(G) ≤ 6` for every finite `(P₂ + P₃, gem)`-free graph with `ω(G) ≤ 3`.

## Main declarations

- **Diamond-free structural lemmas and `6`-colorability**:
  `isInducedSubgraphFree_specialF1_of_diamond_free`,
  `isInducedSubgraphFree_specialF2_of_diamond_free`,
  `colorable_two_induce_setX_two_three_four_of_diamond_free`,
  `colorable_six_of_isP2P3GemFree_of_cycleFive_of_diamond_free`,
  `colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free`,
  `colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond_free`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond_free`.
- **Main `ω(G) ≤ 3` and `ω(G) = 3` chromatic bounds**:
  `colorable_six_of_isP2P3GemFree_cliqueFree_four`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four`,
  `colorable_six_of_isP2P3GemFree_cliqueNum_le_three`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three`,
  `colorable_six_of_isP2P3GemFree_cliqueNum_eq_three`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three`.

## Source correspondence

- **Section 1, Theorem 1 (`\label{thm:p2p3K4-bnd}`, lines 113–115)**:
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three`,
  `chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three`,
  `colorable_six_of_isP2P3GemFree_cliqueFree_four`.
- **Section 2 (`\label{sec:K4}`, lines 200–226)**:
  `colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free` (diamond-free branch) combined
  with `colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond` (diamond-containing branch).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Diamond-Free Structural Consequences Around an Induced `C₅` -/

section DiamondFreeHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma cliqueFree_succ_iff_cliqueNum_le [Finite V] {k : ℕ} :
    G.CliqueFree (k + 1) ↔ G.cliqueNum ≤ k := by
  constructor
  · intro hcf
    by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact hcf.mono hgt s hs
  · intro hle s hs
    have hcard := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hcard
    omega

/-- In a diamond-free graph, no edge `uv` can have two distinct nonadjacent common neighbors
`x` and `y`. -/
private lemma not_diamond (hdiam : G.IsInducedSubgraphFree diamondGraph)
    {u v x y : V} (huv : G.Adj u v) (hxy_ne : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxu : G.Adj x u) (hxv : G.Adj x v) (hyu : G.Adj y u) (hyv : G.Adj y v) : False :=
  ((isInducedSubgraphFree_iff G diamondGraph).mp hdiam).false
    (diamondEmbeddingOfVertices x u v y hxy_ne hxu huv hxv hyu hyv hnxy)

private lemma colorable_of_univ_subset_induce {S : Set V} {k : ℕ}
    (hcov : (Set.univ : Set V) ⊆ S) (hcol : (G.induce S).Colorable k) :
    G.Colorable k :=
  hcol.of_hom ⟨fun v ↦ ⟨v, hcov (Set.mem_univ v)⟩, fun {_ _} h ↦ h⟩

/-- Every diamond-free graph is `F₁`-free (`specialF1`-free). -/
theorem isInducedSubgraphFree_specialF1_of_diamond_free
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.IsInducedSubgraphFree specialF1 := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨c, y, _, hy4, hy0, hy1, _, _⟩ := exists_of_specialF1_embedding e
  exact not_diamond hdiam hy0.symm
    (c.injective.ne (by decide)) (mt c.map_adj_iff.mp (by decide))
    (c.map_adj_iff.mpr (by decide)) hy4.symm
    (c.map_adj_iff.mpr (by decide)) hy1.symm

/-- Every diamond-free graph is `F₂`-free (`specialF2`-free). -/
theorem isInducedSubgraphFree_specialF2_of_diamond_free
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.IsInducedSubgraphFree specialF2 := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨c, z₁, z₂, _, _, _, hz₁₀, _, hz₁₂, _, _, hz₂₀, _, hz₂₂, _, _, hz₁₂'⟩ :=
    exists_of_specialF2_embedding e
  exact not_diamond hdiam hz₁₂'
    (c.injective.ne (by decide)) (mt c.map_adj_iff.mp (by decide))
    hz₁₀.symm hz₂₀.symm hz₁₂.symm hz₂₂.symm

/-- In a `(P₂ + P₃, gem)`-free, diamond-free graph containing an induced `5`-cycle `c`, the full
union `unionZ c` is an independent set. -/
private lemma isIndepSet_unionZ_of_diamond_free (hG : IsP2P3GemFree G)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) (c : cycleGraph 5 ↪g G) :
    G.IsIndepSet (unionZ c) := by
  have hF2 := isInducedSubgraphFree_specialF2_of_diamond_free hdiam
  intro u hu v hv hne hadj
  obtain ⟨i, hui⟩ := mem_unionZ.mp hu
  obtain ⟨j, hvj⟩ := mem_unionZ.mp hv
  rcases eq_or_ne i j with rfl | hij
  · exact isIndepSet_setZ_of_specialF2_free hF2 c i hui hvj hne hadj
  · exact lem_YZ_M6_anticomplete hG c i hui
      (.inl (.inl ⟨hv, Set.disjoint_left.mp (disjoint_setZ hij.symm) hvj⟩)) hadj

private lemma areAnticomplete_setX_zero_setZ_two_three
    (hdiam : G.IsInducedSubgraphFree diamondGraph) (c : cycleGraph 5 ↪g G) :
    AreAnticomplete G (setX c 0) (setZ c 2 ∪ setZ c 3) := by
  intro x hx z hz hadj
  have hx0_ne : x ≠ c 0 := fun h ↦ hx.1 ⟨0, h.symm⟩
  have hnx0 : ¬ G.Adj x (c 0) := mt (hx.2 0).mp (by decide)
  rcases hz with hz2 | hz3
  · exact not_diamond hdiam ((hz2.2 4).mpr (.inr (.inr rfl))) hx0_ne hnx0
      hadj ((hx.2 4).mpr (.inl rfl))
      ((hz2.2 0).mpr (.inl rfl)).symm (c.map_adj_iff.mpr (by decide))
  · exact not_diamond hdiam ((hz3.2 1).mpr (.inl rfl)) hx0_ne hnx0
      hadj ((hx.2 1).mpr (.inr rfl))
      ((hz3.2 0).mpr (.inr (.inr rfl))).symm (c.map_adj_iff.mpr (by decide))

/-- In a `(P₂ + P₃, gem)`-free, diamond-free graph containing an induced `5`-cycle `c`, `setX c i`
is anticomplete to `setZ c j` whenever `i ≠ j`. -/
private lemma areAnticomplete_setX_setZ_of_ne (hG : IsP2P3GemFree G)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) (c : cycleGraph 5 ↪g G)
    {i j : Fin 5} (hij : i ≠ j) :
    AreAnticomplete G (setX c i) (setZ c j) := by
  have hcases : j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 := by decide +revert
  rcases hcases with rfl | rfl | rfl | rfl
  · exact fun x hx z hz hadj ↦
      lem_YZ_M6_anticomplete hG c (i + 1) hz (.inr (by simpa using hx)) hadj.symm
  · exact fun x hx z hz hadj ↦
      lem_YZ_M6_anticomplete hG c (i - 1) hz (.inl (.inr (by simpa using hx))) hadj.symm
  · let c' := c.comp (cycleFiveRotate i).toEmbedding
    exact fun x hx z hz hadj ↦
      areAnticomplete_setX_zero_setZ_two_three hdiam c'
        (by simpa [c', zero_add] using hx)
        (.inl (by simpa [c', add_comm (2 : Fin 5) i] using hz)) hadj
  · let c' := c.comp (cycleFiveRotate i).toEmbedding
    have h3 : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
    exact fun x hx z hz hadj ↦
      areAnticomplete_setX_zero_setZ_two_three hdiam c'
        (by simpa [c', zero_add] using hx)
        (.inr (by simpa [c', h3] using hz)) hadj

end DiamondFreeHelpers

/-! ### 2. `2`-Colorability of `X₂ ∪ X₃ ∪ X₄` and Diamond-Free `6`-Colorability -/

section DiamondFreeBound

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def setXTwoThreeFourColor (c : cycleGraph 5 ↪g G)
    (u : (setX c 2 ∪ setX c 3 ∪ setX c 4 : Set V)) : Fin 3 := by
  classical
  exact if u.1 ∈ setX c 2 then 0 else if u.1 ∈ setX c 3 then 1 else 2

private lemma mem_setX_of_setXTwoThreeFourColor {c : cycleGraph 5 ↪g G}
    (u : (setX c 2 ∪ setX c 3 ∪ setX c 4 : Set V)) :
    (setXTwoThreeFourColor c u = 0 → u.1 ∈ setX c 2) ∧
    (setXTwoThreeFourColor c u = 1 → u.1 ∈ setX c 3) ∧
    (setXTwoThreeFourColor c u = 2 → u.1 ∈ setX c 4) := by
  classical
  dsimp [setXTwoThreeFourColor]
  split_ifs with h2 h3
  · exact ⟨fun _ ↦ h2, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ h3, fun h ↦ absurd h (by decide)⟩
  · have h4 : u.1 ∈ setX c 4 := u.2.resolve_left fun h ↦ h.elim h2 h3
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ h4⟩

private lemma setXTwoThreeFourColor_ne_of_adj (hdiam : G.IsInducedSubgraphFree diamondGraph)
    {c : cycleGraph 5 ↪g G} {u v : (setX c 2 ∪ setX c 3 ∪ setX c 4 : Set V)}
    (hadj : (G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4)).Adj u v) :
    setXTwoThreeFourColor c u ≠ setXTwoThreeFourColor c v := by
  have hF1 := isInducedSubgraphFree_specialF1_of_diamond_free hdiam
  have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hadj.ne
  intro heq
  generalize hcol : setXTwoThreeFourColor c u = k
  fin_cases k
  · exact lem_F3claim_isIndepSet_setX hF1 c 2
      ((mem_setX_of_setXTwoThreeFourColor u).1 hcol)
      ((mem_setX_of_setXTwoThreeFourColor v).1 (heq.symm.trans hcol)) hne hadj
  · exact lem_F3claim_isIndepSet_setX hF1 c 3
      ((mem_setX_of_setXTwoThreeFourColor u).2.1 hcol)
      ((mem_setX_of_setXTwoThreeFourColor v).2.1 (heq.symm.trans hcol)) hne hadj
  · exact lem_F3claim_isIndepSet_setX hF1 c 4
      ((mem_setX_of_setXTwoThreeFourColor u).2.2 hcol)
      ((mem_setX_of_setXTwoThreeFourColor v).2.2 (heq.symm.trans hcol)) hne hadj

private lemma cliqueFree_three_induce_setX_two_three_four
    (hdiam : G.IsInducedSubgraphFree diamondGraph) (c : cycleGraph 5 ↪g G) :
    (G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4)).CliqueFree 3 := by
  let U : Set V := setX c 2 ∪ setX c 3 ∪ setX c 4
  intro s hs
  let f : s → Fin 3 := fun x ↦ setXTwoThreeFourColor c x.1
  have hf_inj : Injective f := fun x y hxy ↦ by
    by_contra hne
    exact setXTwoThreeFourColor_ne_of_adj hdiam
      (hs.isClique x.2 y.2 (Subtype.coe_ne_coe.mpr hne)) hxy
  have hf_surj : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_coe, hs.card_eq, Fintype.card_fin]⟩).2
  obtain ⟨x₂, hx₂⟩ := hf_surj 0
  obtain ⟨x₃, hx₃⟩ := hf_surj 1
  obtain ⟨x₄, hx₄⟩ := hf_surj 2
  have hu₂ : x₂.1.1 ∈ setX c 2 := (mem_setX_of_setXTwoThreeFourColor x₂.1).1 hx₂
  have hu₃ : x₃.1.1 ∈ setX c 3 := (mem_setX_of_setXTwoThreeFourColor x₃.1).2.1 hx₃
  have hu₄ : x₄.1.1 ∈ setX c 4 := (mem_setX_of_setXTwoThreeFourColor x₄.1).2.2 hx₄
  have h24 : G.Adj x₂.1.1 x₄.1.1 := hs.isClique x₂.2 x₄.2 fun h ↦ by
    have : f x₂ = f x₄ := congrArg (setXTwoThreeFourColor c) h
    exact absurd (hx₂.symm.trans (this.trans hx₄)) (by decide)
  have h32 : G.Adj x₃.1.1 x₂.1.1 := hs.isClique x₃.2 x₂.2 fun h ↦ by
    have : f x₃ = f x₂ := congrArg (setXTwoThreeFourColor c) h
    exact absurd (hx₃.symm.trans (this.trans hx₂)) (by decide)
  have h34 : G.Adj x₃.1.1 x₄.1.1 := hs.isClique x₃.2 x₄.2 fun h ↦ by
    have : f x₃ = f x₄ := congrArg (setXTwoThreeFourColor c) h
    exact absurd (hx₃.symm.trans (this.trans hx₄)) (by decide)
  exact not_diamond hdiam h24
    (fun h ↦ hu₃.1 ⟨3, h⟩) (fun h ↦ mt (hu₃.2 3).mp (by decide) h.symm)
    ((hu₂.2 3).mpr (.inr rfl)).symm ((hu₄.2 3).mpr (.inl rfl)).symm h32 h34

private lemma cycleFive_three_coloring_normal_form (col : Fin 5 → Fin 3)
    (hcol : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → col i ≠ col j) :
    ∃ (k : Fin 5) (b : Bool),
      let f : Fin 5 → Fin 3 := fun j ↦ col ((if b then -j else j) + k)
      (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 1 ∧ f 4 = 2) ∨
      (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 2 ∧ f 3 = 0 ∧ f 4 = 2) ∨
      (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 1 ∧ f 3 = 0 ∧ f 4 = 1) := by
  have hex : ∃ k : Fin 5, col (2 + k) ≠ col k ∧ col (3 + k) ≠ col k := by
    by_contra hall
    have h0 : (col 2).val = (col 0).val ∨ (col 3).val = (col 0).val := by
      by_contra h
      exact hall ⟨0, fun e ↦ h (.inl (congrArg Fin.val e)), fun e ↦ h (.inr (congrArg Fin.val e))⟩
    have h1 : (col 3).val = (col 1).val ∨ (col 4).val = (col 1).val := by
      by_contra h
      exact hall ⟨1, fun e ↦ h (.inl (congrArg Fin.val e)), fun e ↦ h (.inr (congrArg Fin.val e))⟩
    have h2 : (col 4).val = (col 2).val ∨ (col 0).val = (col 2).val := by
      by_contra h
      exact hall ⟨2, fun e ↦ h (.inl (congrArg Fin.val e)), fun e ↦ h (.inr (congrArg Fin.val e))⟩
    have h3 : (col 0).val = (col 3).val ∨ (col 1).val = (col 3).val := by
      by_contra h
      exact hall ⟨3, fun e ↦ h (.inl (congrArg Fin.val e)), fun e ↦ h (.inr (congrArg Fin.val e))⟩
    have h4 : (col 1).val = (col 4).val ∨ (col 2).val = (col 4).val := by
      by_contra h
      exact hall ⟨4, fun e ↦ h (.inl (congrArg Fin.val e)), fun e ↦ h (.inr (congrArg Fin.val e))⟩
    have e01 := Fin.val_ne_of_ne (hcol 0 1 (by decide))
    have e12 := Fin.val_ne_of_ne (hcol 1 2 (by decide))
    have e23 := Fin.val_ne_of_ne (hcol 2 3 (by decide))
    have e34 := Fin.val_ne_of_ne (hcol 3 4 (by decide))
    have e40 := Fin.val_ne_of_ne (hcol 4 0 (by decide))
    have b0 := (col 0).isLt; have b1 := (col 1).isLt; have b2 := (col 2).isLt
    have b3 := (col 3).isLt; have b4 := (col 4).isLt
    omega
  obtain ⟨k, hk2, hk3⟩ := hex
  let g : Fin 5 → Fin 3 := fun j ↦ col (j + k)
  have hg0 : g 0 = col k := congrArg col (zero_add k)
  have hg_adj : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → g i ≠ g j :=
    fun i j h ↦ hcol (i + k) (j + k) ((cycleFiveRotate k).map_adj_iff.mpr h)
  have hg20 : g 2 ≠ g 0 := hg0 ▸ hk2
  have hg30 : g 3 ≠ g 0 := hg0 ▸ hk3
  have n10 := Fin.val_ne_of_ne (hg_adj 1 0 (by decide))
  have n20 := Fin.val_ne_of_ne hg20
  have n30 := Fin.val_ne_of_ne hg30
  have n40 := Fin.val_ne_of_ne (hg_adj 4 0 (by decide))
  have n12 := Fin.val_ne_of_ne (hg_adj 1 2 (by decide))
  have n23 := Fin.val_ne_of_ne (hg_adj 2 3 (by decide))
  have n34 := Fin.val_ne_of_ne (hg_adj 3 4 (by decide))
  have l0 := (g 0).isLt; have l1 := (g 1).isLt; have l2 := (g 2).isLt
  have l3 := (g 3).isLt; have l4 := (g 4).isLt
  have hg13 : g 1 = g 3 := Fin.ext (by omega)
  have hg24 : g 2 = g 4 := Fin.ext (by omega)
  have hne01 : g 0 ≠ g 1 := (hg_adj 1 0 (by decide)).symm
  have hne02 : g 0 ≠ g 2 := hg20.symm
  have hne12 : g 1 ≠ g 2 := hg_adj 1 2 (by decide)
  generalize hx : g 0 = x at hne01 hne02
  generalize hy : g 1 = y at hne01 hne12
  generalize hz : g 2 = z at hne02 hne12
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals try exact absurd rfl hne01
  all_goals try exact absurd rfl hne02
  all_goals try exact absurd rfl hne12
  · exact ⟨k, false, .inl ⟨hx, hy, hz, hg13.symm.trans hy, hg24.symm.trans hz⟩⟩
  · exact ⟨k, true, .inl ⟨hx, hg24.symm.trans hz, hg13.symm.trans hy, hz, hy⟩⟩
  · exact ⟨k, false, .inr (.inl ⟨hx, hy, hz, hg13.symm.trans hy, hg24.symm.trans hz⟩)⟩
  · exact ⟨k, true, .inr (.inl ⟨hx, hg24.symm.trans hz, hg13.symm.trans hy, hz, hy⟩)⟩
  · exact ⟨k, false, .inr (.inr ⟨hx, hy, hz, hg13.symm.trans hy, hg24.symm.trans hz⟩)⟩
  · exact ⟨k, true, .inr (.inr ⟨hx, hg24.symm.trans hz, hg13.symm.trans hy, hz, hy⟩)⟩

private lemma isInducedSubgraphFree_cycleFive_induce_setX_two_three_four
    (hG : IsP2P3GemFree G) (hdiam : G.IsInducedSubgraphFree diamondGraph)
    (c : cycleGraph 5 ↪g G) :
    (G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4)).IsInducedSubgraphFree (cycleGraph 5) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun d ↦ ?_⟩
  let col : Fin 5 → Fin 3 := fun j ↦ setXTwoThreeFourColor c (d j)
  have hcol : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → col i ≠ col j :=
    fun _ _ hadj ↦ setXTwoThreeFourColor_ne_of_adj hdiam (d.map_adj_iff.mpr hadj)
  obtain ⟨k, b, hpat⟩ := cycleFive_three_coloring_normal_form col hcol
  let sym : cycleGraph 5 ≃g cycleGraph 5 :=
    if b then cycleFiveReflect.trans (cycleFiveRotate k) else cycleFiveRotate k
  have hsym : ∀ j : Fin 5, sym j = (if b then -j else j) + k := fun j ↦ by cases b <;> rfl
  let d' : cycleGraph 5 ↪g G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4) := d.comp sym.toEmbedding
  have hd'_col : ∀ j : Fin 5, setXTwoThreeFourColor c (d' j) = col ((if b then -j else j) + k) :=
    fun j ↦ congrArg (fun idx ↦ setXTwoThreeFourColor c (d idx)) (hsym j)
  let w : cycleGraph 5 ↪g G :=
    ⟨⟨fun j ↦ (d' j).1, fun _ _ h ↦ d'.injective (Subtype.ext h)⟩, d'.map_rel_iff⟩
  rcases hpat with ⟨h0, _, h2, h3, _⟩ | ⟨_, h1, h2, h3, _⟩ | ⟨h0, _, h2, h3, _⟩
  · have hw0 : w 0 ∈ setX c 2 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 0)).1 ((hd'_col 0).trans h0)
    have hw2 : w 2 ∈ setX c 4 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 2)).2.2 ((hd'_col 2).trans h2)
    have hw3 : w 3 ∈ setX c 3 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 3)).2.1 ((hd'_col 3).trans h3)
    exact hG.not_p2PlusP3 (u₁ := c 1) (u₂ := w 0) (w₁ := c 4) (w₂ := w 3) (w₃ := w 2)
      (fun h ↦ hw2.1 ⟨4, h⟩)
      ((hw0.2 1).mpr (.inl rfl)).symm
      ((hw3.2 4).mpr (.inr rfl)).symm (w.map_adj_iff.mpr (by decide))
      (fun h ↦ mt (hw2.2 4).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide))
      (fun h ↦ mt (hw3.2 1).mp (by decide) h.symm)
      (fun h ↦ mt (hw2.2 1).mp (by decide) h.symm)
      (mt (hw0.2 4).mp (by decide))
      (mt w.map_adj_iff.mp (by decide)) (mt w.map_adj_iff.mp (by decide))
  · have hw1 : w 1 ∈ setX c 2 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 1)).1 ((hd'_col 1).trans h1)
    have hw2 : w 2 ∈ setX c 4 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 2)).2.2 ((hd'_col 2).trans h2)
    have hw3 : w 3 ∈ setX c 2 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 3)).1 ((hd'_col 3).trans h3)
    exact not_diamond hdiam ((hw2.2 3).mpr (.inl rfl))
      (w.injective.ne (by decide)) (mt w.map_adj_iff.mp (by decide))
      (w.map_adj_iff.mpr (by decide)) ((hw1.2 3).mpr (.inr rfl))
      (w.map_adj_iff.mpr (by decide)) ((hw3.2 3).mpr (.inr rfl))
  · have hw0 : w 0 ∈ setX c 4 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 0)).2.2 ((hd'_col 0).trans h0)
    have hw2 : w 2 ∈ setX c 3 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 2)).2.1 ((hd'_col 2).trans h2)
    have hw3 : w 3 ∈ setX c 2 :=
      (mem_setX_of_setXTwoThreeFourColor (d' 3)).1 ((hd'_col 3).trans h3)
    exact hG.not_p2PlusP3 (u₁ := c 0) (u₂ := w 0) (w₁ := c 2) (w₂ := w 2) (w₃ := w 3)
      (fun h ↦ hw3.1 ⟨2, h⟩)
      ((hw0.2 0).mpr (.inr rfl)).symm
      ((hw2.2 2).mpr (.inl rfl)).symm (w.map_adj_iff.mpr (by decide))
      (fun h ↦ mt (hw3.2 2).mp (by decide) h.symm)
      (mt c.map_adj_iff.mp (by decide))
      (fun h ↦ mt (hw2.2 0).mp (by decide) h.symm)
      (fun h ↦ mt (hw3.2 0).mp (by decide) h.symm)
      (mt (hw0.2 2).mp (by decide))
      (mt w.map_adj_iff.mp (by decide)) (mt w.map_adj_iff.mp (by decide))

/-- In a finite `(P₂ + P₃, gem)`-free, diamond-free graph containing an induced `5`-cycle `c`,
the induced subgraph on `setX c 2 ∪ setX c 3 ∪ setX c 4` is `2`-colorable (via the Strong Perfect
Graph Theorem). -/
theorem colorable_two_induce_setX_two_three_four_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (hdiam : G.IsInducedSubgraphFree diamondGraph)
    (c : cycleGraph 5 ↪g G) :
    (G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4)).Colorable 2 := by
  have hcl : (G.induce (setX c 2 ∪ setX c 3 ∪ setX c 4)).cliqueNum ≤ 2 :=
    cliqueFree_succ_iff_cliqueNum_le.mp (cliqueFree_three_induce_setX_two_three_four hdiam c)
  exact ((hG.induce _).colorable_cliqueNum_of_cycleFive_free
    (isInducedSubgraphFree_cycleFive_induce_setX_two_three_four hG hdiam c)).mono hcl

/-- Every finite `(P₂ + P₃, gem)`-free, diamond-free graph containing an induced `5`-cycle is
`6`-colorable (via the Strong Perfect Graph Theorem). -/
theorem colorable_six_of_isP2P3GemFree_of_cycleFive_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (c : cycleGraph 5 ↪g G)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.Colorable 6 := by
  have hF1 := isInducedSubgraphFree_specialF1_of_diamond_free hdiam
  have hF2 := isInducedSubgraphFree_specialF2_of_diamond_free hdiam
  have hY_emp := lem_F3claim_Y_empty hF1 c
  let P₁ : Set V := unionA c ∪ unionB c ∪ Set.range c ∪ setT c ∪ setX c 0
  let P₂ : Set V := setX c 1 ∪ (unionZ c \ setZ c 1)
  let U : Set V := setX c 2 ∪ setX c 3 ∪ setX c 4
  let P₃ : Set V := U ∪ setZ c 1
  have hcol₁ : (G.induce P₁).Colorable 3 :=
    colorable_three_claim_C5caseAiXicol hG hF1 c 0
  have hind₂ : G.IsIndepSet P₂ := by
    refine isIndepSet_union_of_areAnticomplete
      (lem_F3claim_isIndepSet_setX hF1 c 1)
      ((isIndepSet_unionZ_of_diamond_free hG hdiam c).mono Set.sdiff_subset) ?_
    intro x hx z hz
    obtain ⟨j, hj⟩ := mem_unionZ.mp hz.1
    have hij : (1 : Fin 5) ≠ j := fun h ↦ hz.2 (h ▸ hj)
    exact areAnticomplete_setX_setZ_of_ne hG hdiam c hij hx hj
  have hcol₂ : (G.induce P₂).Colorable 1 := colorable_one_of_isIndepSet hind₂
  have hanti_UZ₁ : AreAnticomplete G U (setZ c 1) := by
    rw [areAnticomplete_union_left, areAnticomplete_union_left]
    exact ⟨⟨areAnticomplete_setX_setZ_of_ne hG hdiam c (by decide),
        areAnticomplete_setX_setZ_of_ne hG hdiam c (by decide)⟩,
      areAnticomplete_setX_setZ_of_ne hG hdiam c (by decide)⟩
  have hcol₃ : (G.induce P₃).Colorable 2 :=
    colorable_induce_union_max_of_areAnticomplete hanti_UZ₁
      (colorable_two_induce_setX_two_three_four_of_diamond_free hG hdiam c)
      (colorable_one_of_isIndepSet (isIndepSet_setZ_of_specialF2_free hF2 c 1))
  have hcov : (Set.univ : Set V) ⊆ (P₁ ∪ P₂) ∪ P₃ := by
    intro u _
    rcases mem_cycleFive_partition hG c u with
        hCu | hAu | hBu | hXu | hYu | hZu | hTu
    · exact .inl (.inl (.inl (.inl (.inr hCu))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl hAu)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr hBu)))))
    · obtain ⟨i, hi⟩ := mem_unionX.mp hXu
      fin_cases i
      · exact .inl (.inl (.inr hi))
      · exact .inl (.inr (.inl hi))
      · exact .inr (.inl (.inl (.inl hi)))
      · exact .inr (.inl (.inl (.inr hi)))
      · exact .inr (.inl (.inr hi))
    · rw [hY_emp] at hYu; exact hYu.elim
    · by_cases hu1 : u ∈ setZ c 1
      · exact .inr (.inr hu1)
      · exact .inl (.inr (.inr ⟨hZu, hu1⟩))
    · exact .inl (.inl (.inl (.inr hTu)))
  exact colorable_of_univ_subset_induce hcov
    (colorable_induce_union_add (colorable_induce_union_add hcol₁ hcol₂) hcol₃)

/-- Every finite `(P₂ + P₃, gem, K₄)`-free, diamond-free graph is `6`-colorable (via the Strong
Perfect Graph Theorem). -/
theorem colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.Colorable 6 := by
  by_cases hC5 : G.IsInducedSubgraphFree (cycleGraph 5)
  · have hcl : G.cliqueNum ≤ 3 := cliqueFree_succ_iff_cliqueNum_le.mp hcf
    exact (hG.colorable_cliqueNum_of_cycleFive_free hC5).mono (by omega)
  · obtain ⟨c⟩ := not_isEmpty_iff.mp fun he ↦
      hC5 ((isInducedSubgraphFree_iff G (cycleGraph 5)).mpr he)
    exact colorable_six_of_isP2P3GemFree_of_cycleFive_of_diamond_free hG c hdiam

/-- Every finite `(P₂ + P₃, gem, K₄)`-free, diamond-free graph satisfies `χ(G) ≤ 6` (via the
Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.chromaticNumber ≤ 6 := by
  simpa using
    (colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free hG hcf hdiam).chromaticNumber_le

/-- Every finite `(P₂ + P₃, gem)`-free, diamond-free graph `G` with `ω(G) ≤ 3` is `6`-colorable
(via the Strong Perfect Graph Theorem). -/
theorem colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.Colorable 6 :=
  colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free hG
    (cliqueFree_succ_iff_cliqueNum_le.mpr hcl) hdiam

/-- Every finite `(P₂ + P₃, gem)`-free, diamond-free graph `G` with `ω(G) ≤ 3` satisfies `χ(G) ≤ 6`
(via the Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond_free [Finite V]
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3)
    (hdiam : G.IsInducedSubgraphFree diamondGraph) :
    G.chromaticNumber ≤ 6 := by
  simpa using
    (colorable_six_of_isP2P3GemFree_cliqueNum_le_three_of_diamond_free
      hG hcl hdiam).chromaticNumber_le

end DiamondFreeBound

/-! ### 3. Combined `6`-Colorability Bound for `(P₂ + P₃, gem)`-Free Graphs with `ω(G) ≤ 3` -/

section MainCliqueThreeBound

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every finite `(P₂ + P₃, gem, K₄)`-free graph is `6`-colorable (via the Strong Perfect Graph
Theorem). -/
theorem colorable_six_of_isP2P3GemFree_cliqueFree_four
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4) :
    G.Colorable 6 := by
  by_cases hdiam : G.IsInducedSubgraphFree diamondGraph
  · exact colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond_free hG hcf hdiam
  · have hne : Nonempty (diamondGraph ↪g G) :=
      not_isEmpty_iff.mp fun he ↦ hdiam ((isInducedSubgraphFree_iff G diamondGraph).mpr he)
    exact colorable_six_of_isP2P3GemFree_cliqueFree_four_of_diamond hG hcf hne

/-- Every finite `(P₂ + P₃, gem, K₄)`-free graph satisfies `χ(G) ≤ 6` (via the Strong Perfect Graph
Theorem). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueFree_four
    (hG : IsP2P3GemFree G) (hcf : G.CliqueFree 4) :
    G.chromaticNumber ≤ 6 := by
  simpa using (colorable_six_of_isP2P3GemFree_cliqueFree_four hG hcf).chromaticNumber_le

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≤ 3` is `6`-colorable (via the Strong
Perfect Graph Theorem). -/
theorem colorable_six_of_isP2P3GemFree_cliqueNum_le_three
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3) :
    G.Colorable 6 :=
  colorable_six_of_isP2P3GemFree_cliqueFree_four hG (cliqueFree_succ_iff_cliqueNum_le.mpr hcl)

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) ≤ 3` satisfies `χ(G) ≤ 6` (via the
Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum ≤ 3) :
    G.chromaticNumber ≤ 6 := by
  simpa using (colorable_six_of_isP2P3GemFree_cliqueNum_le_three hG hcl).chromaticNumber_le

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) = 3` is `6`-colorable (via the Strong
Perfect Graph Theorem). -/
theorem colorable_six_of_isP2P3GemFree_cliqueNum_eq_three
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum = 3) :
    G.Colorable 6 :=
  colorable_six_of_isP2P3GemFree_cliqueNum_le_three hG hcl.le

/-- Every finite `(P₂ + P₃, gem)`-free graph `G` with `ω(G) = 3` satisfies `χ(G) ≤ 6` (via the
Strong Perfect Graph Theorem). -/
theorem chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_eq_three
    (hG : IsP2P3GemFree G) (hcl : G.cliqueNum = 3) :
    G.chromaticNumber ≤ 6 :=
  chromaticNumber_le_six_of_isP2P3GemFree_cliqueNum_le_three hG hcl.le

end MainCliqueThreeBound

end Papers.arxiv_2405_17819
