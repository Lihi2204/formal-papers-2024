module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elaroussi, Lhouari Nourine, Simon
   Vilmin, "Half-space separation in monophonic convexity", arXiv:2404.17564 (v3),
   https://arxiv.org/abs/2404.17564v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Complexity
public import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness

import PaperLib.Combinatorics.GraphConvexity.Basic
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Completeness of Half-Space Separation for Carathéodory Number 3

This module formalizes Section 4 (Conclusion) of Mohammed Elaroussi, Lhouari Nourine, and Simon
Vilmin, *"Half-space separation in monophonic convexity"* (`arXiv:2404.17564v3`), under standard
Lean axioms:

1. **Carathéodory-3 convexity space construction (`content.tex` §4)**:
   - Given a finite 3-uniform hypergraph `H : Computability.ThreeUniformHypergraph`, we adjoin two
     distinguished vertices `cara3LeftVert H.1` (`n`) and `cara3RightVert H.1` (`n + 1`) via
     `hypergraphLift H.1 : Fin H.1 ↪ Fin (H.1 + 2)` and define the convexity family
     `hypergraphCara3Convexity H : Set (Set (Fin (H.1 + 2)))` whose closed sets satisfy: whenever
     a hyperedge `e ∈ H.2.edges` lies in `C`, both `cara3LeftVert H.1` and `cara3RightVert H.1`
     also belong to `C`.
   - `isConvexityFamily_hypergraphCara3Convexity` establishes `Set.IsConvexityFamily` and
     `convexityHull_hypergraphCara3Convexity_eq` computes `Set.convexityHull` explicitly as
     `hypergraphCara3Hull H X`.
   - `hasCaratheodoryBound_hypergraphCara3Convexity_three`,
     `isCaratheodoryNumber_hypergraphCara3Convexity`, and
     `caratheodoryNumber_hypergraphCara3Convexity_eq_three` show that for every nonempty-edge
     3-uniform hypergraph `H`, `hypergraphCara3Convexity H` has exact Carathéodory number `3`.
2. **Canonical decision language & polynomial-time hull $\mathrm{NP}$ upper bound**:
   - `Cara3HullSepInstance` packages a nonempty-edge 3-uniform hypergraph with Boolean subsets
     `leftSet` and `rightSet` on `Fin (hypergraph.1 + 2)`; every instance literally has exact
     Carathéodory number `3` (`Cara3HullSepInstance.isCaratheodoryNumber`).
   - `encodeCara3HullSep` provides a canonical injective finite-alphabet encoding, and
     `cara3HullSepLanguage` records half-space separability in `hypergraphCara3Convexity`.
   - `inNP_halfSpaceSeparable_of_polyTimeHull` wraps `Computability.inNP_of_polyTimeHullConvexity`
     for general polynomial-time-hull convexity spaces, and `cara3HullSepLanguage_inNP` proves
     `Computability.InNP encodeCara3HullSep cara3HullSepLanguage` via `cara3HullBit`.
3. **Karp reduction from 3-uniform hypergraph 2-coloring and $\mathrm{NP}$-completeness**:
   - `threeUniformToCara3HullSep` maps `H` to `(H, {a}, {b})` when `H.2.edges.Nonempty` (and a
     fixed non-separable fallback otherwise), proved exact in `threeUniformToCara3HullSep_mem_iff`
     and polynomial-time computable in `computableInPolyTime_threeUniformToCara3HullSep`.
   - `cara3HullSepLanguage_isNPHard` and `cara3HullSepLanguage_isNPComplete` establish
     unconditional $\mathrm{NP}$-completeness, accompanied by concrete witnesses on
     $K_4^{(3)}$ (`Fin 4`) and the Fano plane $\mathrm{PG}(2, 2)$ (`Fin 7`).

## Main declarations

- `Papers.arxiv_2404_17564.hypergraphLift`
- `Papers.arxiv_2404_17564.cara3LeftVert`, `Papers.arxiv_2404_17564.cara3RightVert`
- `Papers.arxiv_2404_17564.hypergraphCara3Convexity`
- `Papers.arxiv_2404_17564.isConvexityFamily_hypergraphCara3Convexity`
- `Papers.arxiv_2404_17564.hypergraphCara3Hull`
- `Papers.arxiv_2404_17564.convexityHull_hypergraphCara3Convexity_eq`
- `Papers.arxiv_2404_17564.hasCaratheodoryBound_hypergraphCara3Convexity_three`
- `Papers.arxiv_2404_17564.isCaratheodoryNumber_hypergraphCara3Convexity`
- `Papers.arxiv_2404_17564.caratheodoryNumber_hypergraphCara3Convexity_eq_three`
- `Papers.arxiv_2404_17564.Cara3HullSepInstance`, `Papers.arxiv_2404_17564.encodeCara3HullSep`
- `Papers.arxiv_2404_17564.encodeCara3HullSep_injective`
- `Papers.arxiv_2404_17564.cara3HullSepLanguage`
- `Papers.arxiv_2404_17564.inNP_halfSpaceSeparable_of_polyTimeHull`
- `Papers.arxiv_2404_17564.cara3HullBit`, `Papers.arxiv_2404_17564.cara3HullSepLanguage_inNP`
- `Papers.arxiv_2404_17564.threeUniformToCara3HullSep`
- `Papers.arxiv_2404_17564.threeUniformToCara3HullSep_mem_iff`
- `Papers.arxiv_2404_17564.computableInPolyTime_threeUniformToCara3HullSep`
- `Papers.arxiv_2404_17564.polyTimeManyOneReducible_threeUniform_cara3`
- `Papers.arxiv_2404_17564.cara3HullSepLanguage_isNPHard`
- `Papers.arxiv_2404_17564.cara3HullSepLanguage_isNPComplete`
- `Papers.arxiv_2404_17564.k4Cara3Witness`, `Papers.arxiv_2404_17564.fanoCara3Witness`

## Source correspondence

Corresponds to `content.tex` (§4 lines 902–948):
- `\label{thm:hardness-cara}`:
  `Papers.arxiv_2404_17564.inNP_halfSpaceSeparable_of_polyTimeHull`,
  `Papers.arxiv_2404_17564.cara3HullSepLanguage_inNP`,
  `Papers.arxiv_2404_17564.isCaratheodoryNumber_hypergraphCara3Convexity`,
  `Papers.arxiv_2404_17564.threeUniformToCara3HullSep_mem_iff`,
  `Papers.arxiv_2404_17564.cara3HullSepLanguage_isNPHard`, and
  `Papers.arxiv_2404_17564.cara3HullSepLanguage_isNPComplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17564

/-! ### 1. Convexity Space Construction from a 3-Uniform Hypergraph -/

section ConvexityConstruction

/-- Canonical vertex embedding `Fin n ↪ Fin (n + 2)` via `Fin.castAdd 2`, reserving the last two
indices `n` and `n + 1` for the distinguished target vertices. -/
def hypergraphLift (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨Fin.castAdd 2, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) h)⟩

/-- Definitional unfolding of `hypergraphLift`. -/
lemma hypergraphLift_def (n : ℕ) :
    hypergraphLift n =
      ⟨Fin.castAdd 2, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 2) → ℕ) h)⟩ := by rfl

/-- Evaluation of `hypergraphLift` on a hypergraph vertex. -/
@[simp, grind =]
lemma hypergraphLift_apply (n : ℕ) (i : Fin n) :
    hypergraphLift n i = Fin.castAdd 2 i := by rfl

/-- Numeric value of `hypergraphLift n i`. -/
lemma hypergraphLift_val (n : ℕ) (i : Fin n) : (hypergraphLift n i).1 = i.1 := by rfl

/-- First distinguished auxiliary vertex `a = n` in `Fin (n + 2)`. -/
def cara3LeftVert (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- Definitional unfolding of `cara3LeftVert`. -/
lemma cara3LeftVert_def (n : ℕ) : cara3LeftVert n = ⟨n, by omega⟩ := by rfl

/-- Numeric value of `cara3LeftVert n`. -/
@[simp, grind =]
lemma cara3LeftVert_val (n : ℕ) : (cara3LeftVert n).1 = n := by rfl

/-- Second distinguished auxiliary vertex `b = n + 1` in `Fin (n + 2)`. -/
def cara3RightVert (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- Definitional unfolding of `cara3RightVert`. -/
lemma cara3RightVert_def (n : ℕ) : cara3RightVert n = ⟨n + 1, by omega⟩ := by rfl

/-- Numeric value of `cara3RightVert n`. -/
@[simp, grind =]
lemma cara3RightVert_val (n : ℕ) : (cara3RightVert n).1 = n + 1 := by rfl

private lemma cara3LeftVert_ne_right (n : ℕ) : cara3LeftVert n ≠ cara3RightVert n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cara3LeftVert_val, cara3RightVert_val] at hv
  omega

private lemma hypergraphLift_ne_cara3LeftVert (n : ℕ) (i : Fin n) :
    hypergraphLift n i ≠ cara3LeftVert n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [hypergraphLift_val, cara3LeftVert_val] at hv
  omega

private lemma hypergraphLift_ne_cara3RightVert (n : ℕ) (i : Fin n) :
    hypergraphLift n i ≠ cara3RightVert n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [hypergraphLift_val, cara3RightVert_val] at hv
  omega

/-- Convexity space `(V', C)` associated to a 3-uniform hypergraph `H` on `Fin (H.1 + 2)`: a
subset `C` is convex iff whenever `C` contains the embedded vertex set of a hyperedge `e`, it also
contains both distinguished auxiliary vertices `cara3LeftVert H.1` and `cara3RightVert H.1`. -/
def hypergraphCara3Convexity (H : Computability.ThreeUniformHypergraph) :
    Set (Set (Fin (H.1 + 2))) :=
  {C | ∀ e ∈ H.2.edges,
    ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2))) ⊆ C →
      cara3LeftVert H.1 ∈ C ∧ cara3RightVert H.1 ∈ C}

/-- Definitional unfolding of `hypergraphCara3Convexity`. -/
lemma hypergraphCara3Convexity_def (H : Computability.ThreeUniformHypergraph) :
    hypergraphCara3Convexity H =
      {C | ∀ e ∈ H.2.edges,
        ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2))) ⊆ C →
          cara3LeftVert H.1 ∈ C ∧ cara3RightVert H.1 ∈ C} := by rfl

/-- Membership characterization for `hypergraphCara3Convexity`. -/
@[simp, grind =]
lemma mem_hypergraphCara3Convexity_iff {H : Computability.ThreeUniformHypergraph}
    {C : Set (Fin (H.1 + 2))} :
    C ∈ hypergraphCara3Convexity H ↔
      ∀ e ∈ H.2.edges,
        ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2))) ⊆ C →
          cara3LeftVert H.1 ∈ C ∧ cara3RightVert H.1 ∈ C := by rfl

/-- `hypergraphCara3Convexity H` is an abstract convexity family on `Fin (H.1 + 2)`. -/
theorem isConvexityFamily_hypergraphCara3Convexity (H : Computability.ThreeUniformHypergraph) :
    Set.IsConvexityFamily (hypergraphCara3Convexity H) := by
  refine Set.isConvexityFamily_of_finite ?_ ?_ ?_
  · rw [mem_hypergraphCara3Convexity_iff]
    intro e he hsub
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.2.edge_card e he]; omega)
    obtain ⟨u, hu⟩ := hne
    have hmem : hypergraphLift H.1 u ∈
        ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)
    exact (hsub hmem).elim
  · rw [mem_hypergraphCara3Convexity_iff]
    intro _ _ _
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · intro S T hS hT
    rw [mem_hypergraphCara3Convexity_iff] at hS hT ⊢
    intro e he hsub
    have hST := hS e he (hsub.trans Set.inter_subset_left)
    have hTT := hT e he (hsub.trans Set.inter_subset_right)
    exact ⟨⟨hST.1, hTT.1⟩, ⟨hST.2, hTT.2⟩⟩

/-- Explicit convex hull operator `h(X)` for `hypergraphCara3Convexity H`: equals
`X ∪ {cara3LeftVert H.1, cara3RightVert H.1}` if `X` contains the lifted image of some
hyperedge of `H`, and `X` otherwise. -/
def hypergraphCara3Hull (H : Computability.ThreeUniformHypergraph)
    (X : Set (Fin (H.1 + 2))) : Set (Fin (H.1 + 2)) :=
  {v | v ∈ X ∨
    ((v = cara3LeftVert H.1 ∨ v = cara3RightVert H.1) ∧
      ∃ e ∈ H.2.edges,
        ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
          Set (Fin (H.1 + 2))) ⊆ X)}

/-- Definitional unfolding of `hypergraphCara3Hull`. -/
lemma hypergraphCara3Hull_def (H : Computability.ThreeUniformHypergraph)
    (X : Set (Fin (H.1 + 2))) :
    hypergraphCara3Hull H X =
      {v | v ∈ X ∨
        ((v = cara3LeftVert H.1 ∨ v = cara3RightVert H.1) ∧
          ∃ e ∈ H.2.edges,
            ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
              Set (Fin (H.1 + 2))) ⊆ X)} := by rfl

/-- Membership characterization for `hypergraphCara3Hull`. -/
@[simp, grind =]
theorem mem_hypergraphCara3Hull_iff {H : Computability.ThreeUniformHypergraph}
    {X : Set (Fin (H.1 + 2))} {v : Fin (H.1 + 2)} :
    v ∈ hypergraphCara3Hull H X ↔
      v ∈ X ∨
        ((v = cara3LeftVert H.1 ∨ v = cara3RightVert H.1) ∧
          ∃ e ∈ H.2.edges,
            ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
              Set (Fin (H.1 + 2))) ⊆ X) := by rfl

/-- Piecewise hull formula when `X` contains the image of some hyperedge of `H`. -/
theorem hypergraphCara3Hull_eq_union_of_exists {H : Computability.ThreeUniformHypergraph}
    {X : Set (Fin (H.1 + 2))}
    (hex : ∃ e ∈ H.2.edges,
      ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
        Set (Fin (H.1 + 2))) ⊆ X) :
    hypergraphCara3Hull H X = X ∪ {cara3LeftVert H.1, cara3RightVert H.1} := by
  ext v
  simp only [mem_hypergraphCara3Hull_iff, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, hex, and_true]

/-- Piecewise hull formula when `X` contains no hyperedge image of `H`. -/
theorem hypergraphCara3Hull_eq_self_of_not_exists {H : Computability.ThreeUniformHypergraph}
    {X : Set (Fin (H.1 + 2))}
    (hnot : ¬ ∃ e ∈ H.2.edges,
      ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
        Set (Fin (H.1 + 2))) ⊆ X) :
    hypergraphCara3Hull H X = X := by
  ext v
  simp only [mem_hypergraphCara3Hull_iff]
  exact ⟨fun h ↦ h.elim id fun hc ↦ (hnot hc.2).elim, Or.inl⟩

/-- Exact formula for `Set.convexityHull (hypergraphCara3Convexity H) X`. -/
theorem convexityHull_hypergraphCara3Convexity_eq (H : Computability.ThreeUniformHypergraph)
    (X : Set (Fin (H.1 + 2))) :
    Set.convexityHull (hypergraphCara3Convexity H) X = hypergraphCara3Hull H X := by
  apply Set.Subset.antisymm
  · refine Set.convexityHull_min ?_ ?_
    · intro v hv
      exact mem_hypergraphCara3Hull_iff.mpr (Or.inl hv)
    · rw [mem_hypergraphCara3Convexity_iff]
      intro e he hsub
      by_cases hex : ∃ e' ∈ H.2.edges,
          ((e'.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
            Set (Fin (H.1 + 2))) ⊆ X
      · exact ⟨mem_hypergraphCara3Hull_iff.mpr (Or.inr ⟨Or.inl rfl, hex⟩),
          mem_hypergraphCara3Hull_iff.mpr (Or.inr ⟨Or.inr rfl, hex⟩)⟩
      · exfalso
        apply hex
        refine ⟨e, he, fun w hw ↦ ?_⟩
        rcases mem_hypergraphCara3Hull_iff.mp (hsub hw) with hwX | ⟨_, hex'⟩
        · exact hwX
        · exact (hex hex').elim
  · intro v hv
    rcases mem_hypergraphCara3Hull_iff.mp hv with hvX | ⟨hvr, e, he, hsub⟩
    · exact Set.subset_convexityHull _ X hvX
    · rw [Set.mem_convexityHull_iff]
      intro T hT hXT
      have hAB := (mem_hypergraphCara3Convexity_iff.mp hT) e he (hsub.trans hXT)
      rcases hvr with rfl | rfl
      · exact hAB.1
      · exact hAB.2

end ConvexityConstruction

/-! ### 2. Exact Carathéodory Number 3 -/

section CaratheodoryNumber

/-- Upper Carathéodory bound `3` for `hypergraphCara3Convexity H` for every 3-uniform
hypergraph `H`. -/
theorem hasCaratheodoryBound_hypergraphCara3Convexity_three
    (H : Computability.ThreeUniformHypergraph) :
    Set.HasCaratheodoryBound (hypergraphCara3Convexity H) 3 := by
  rw [Set.hasCaratheodoryBound_iff_finset]
  intro X v hv
  rw [convexityHull_hypergraphCara3Convexity_eq, mem_hypergraphCara3Hull_iff] at hv
  rcases hv with hvX | ⟨hvr, e, he, hsub⟩
  · refine ⟨{v}, by simpa using hvX, by simp,
      Set.subset_convexityHull _ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))⟩
  · refine ⟨e.image (hypergraphLift H.1), hsub, ?_, ?_⟩
    · exact Finset.card_image_le.trans (H.2.edge_card e he).le
    · rw [convexityHull_hypergraphCara3Convexity_eq, mem_hypergraphCara3Hull_iff]
      exact Or.inr ⟨hvr, e, he, Set.Subset.rfl⟩

/-- Exact Carathéodory number `3` for `hypergraphCara3Convexity H` whenever `H` has at least one
hyperedge. -/
theorem isCaratheodoryNumber_hypergraphCara3Convexity (H : Computability.ThreeUniformHypergraph)
    (hne : H.2.edges.Nonempty) :
    Set.IsCaratheodoryNumber (hypergraphCara3Convexity H) 3 := by
  rw [Set.isCaratheodoryNumber_iff]
  refine ⟨hasCaratheodoryBound_hypergraphCara3Convexity_three H, fun d' hd' hbd ↦ ?_⟩
  have h2 : Set.HasCaratheodoryBound (hypergraphCara3Convexity H) 2 :=
    hbd.mono (Nat.lt_succ_iff.mp hd')
  rw [Set.hasCaratheodoryBound_iff_finset] at h2
  obtain ⟨e₀, he₀⟩ := hne
  let X : Set (Fin (H.1 + 2)) :=
    ((e₀.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2)))
  have hv_hull : cara3LeftVert H.1 ∈ Set.convexityHull (hypergraphCara3Convexity H) X := by
    rw [convexityHull_hypergraphCara3Convexity_eq, mem_hypergraphCara3Hull_iff]
    exact Or.inr ⟨Or.inl rfl, e₀, he₀, Set.Subset.rfl⟩
  have hv_notX : cara3LeftVert H.1 ∉ X := by
    intro hm
    rw [Finset.mem_coe, Finset.mem_image] at hm
    obtain ⟨u, _, hu⟩ := hm
    exact hypergraphLift_ne_cara3LeftVert H.1 u hu
  obtain ⟨s, hsX, hscard, hvs⟩ := h2 X (cara3LeftVert H.1) hv_hull
  rw [convexityHull_hypergraphCara3Convexity_eq, mem_hypergraphCara3Hull_iff] at hvs
  rcases hvs with hvs | ⟨_, e, he, hsub⟩
  · exact hv_notX (hsX hvs)
  · have hcard3 : (e.image (hypergraphLift H.1)).card = 3 := by
      rw [Finset.card_image_of_injective e (hypergraphLift H.1).injective, H.2.edge_card e he]
    have hle : (e.image (hypergraphLift H.1)).card ≤ s.card :=
      Finset.card_le_card (Finset.coe_subset.mp hsub)
    omega

/-- `Set.caratheodoryNumber (hypergraphCara3Convexity H) = 3` whenever `H.2.edges.Nonempty`. -/
theorem caratheodoryNumber_hypergraphCara3Convexity_eq_three
    (H : Computability.ThreeUniformHypergraph) (hne : H.2.edges.Nonempty) :
    Set.caratheodoryNumber (hypergraphCara3Convexity H) = 3 :=
  (isCaratheodoryNumber_hypergraphCara3Convexity H hne).eq_caratheodoryNumber

end CaratheodoryNumber

/-! ### 3. Canonical Decision Language, Encoding, and NP Membership -/

section CarrierAndEncoding

/-- Canonical instance of half-space separation on a 3-uniform-hypergraph Carathéodory-3
convexity space: a nonempty-edge 3-uniform hypergraph `hypergraph` together with Boolean vertex
subsets `leftSet` and `rightSet` on `Fin (hypergraph.1 + 2)`. Every instance literally has exact
Carathéodory number `3`. -/
structure Cara3HullSepInstance where
  /-- The underlying finite 3-uniform hypergraph. -/
  hypergraph : Computability.ThreeUniformHypergraph
  /-- Nonemptiness of `hypergraph.2.edges`, ensuring exact Carathéodory number `3`. -/
  edges_nonempty : hypergraph.2.edges.Nonempty
  /-- Characteristic predicate of the left subset `A` on `Fin (hypergraph.1 + 2)`. -/
  leftSet : Fin (hypergraph.1 + 2) → Bool
  /-- Characteristic predicate of the right subset `B` on `Fin (hypergraph.1 + 2)`. -/
  rightSet : Fin (hypergraph.1 + 2) → Bool

/-- Extensionality for `Cara3HullSepInstance`. -/
@[ext]
theorem Cara3HullSepInstance.ext {x y : Cara3HullSepInstance}
    (hh : x.hypergraph = y.hypergraph)
    (hl : HEq x.leftSet y.leftSet)
    (hr : HEq x.rightSet y.rightSet) : x = y := by
  cases x; cases y; simp only at hh hl hr; subst hh; cases hl; cases hr; rfl

/-- Every `I : Cara3HullSepInstance` induces a convexity family of exact Carathéodory number `3`.
-/
theorem Cara3HullSepInstance.isCaratheodoryNumber (I : Cara3HullSepInstance) :
    Set.IsCaratheodoryNumber (hypergraphCara3Convexity I.hypergraph) 3 :=
  isCaratheodoryNumber_hypergraphCara3Convexity I.hypergraph I.edges_nonempty

/-- Every `I : Cara3HullSepInstance` satisfies `Set.caratheodoryNumber = 3`. -/
theorem Cara3HullSepInstance.caratheodoryNumber_eq_three (I : Cara3HullSepInstance) :
    Set.caratheodoryNumber (hypergraphCara3Convexity I.hypergraph) = 3 :=
  I.isCaratheodoryNumber.eq_caratheodoryNumber

/-- Canonical finite-alphabet encoding of `I : Cara3HullSepInstance`, pairing
`encodeThreeUniformHypergraph I.hypergraph` with the two subset bit-vectors via
`encodeProdList`. -/
def encodeCara3HullSep (I : Cara3HullSepInstance) : List (Bool ⊕ (Bool ⊕ Bool)) :=
  Computability.encodeProdList Computability.encodeThreeUniformHypergraph
    (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (I.hypergraph,
      ((List.finRange (I.hypergraph.1 + 2)).map I.leftSet,
       (List.finRange (I.hypergraph.1 + 2)).map I.rightSet))

/-- Definitional unfolding of `encodeCara3HullSep`. -/
lemma encodeCara3HullSep_def (I : Cara3HullSepInstance) :
    encodeCara3HullSep I =
      Computability.encodeProdList Computability.encodeThreeUniformHypergraph
        (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        (I.hypergraph,
          ((List.finRange (I.hypergraph.1 + 2)).map I.leftSet,
           (List.finRange (I.hypergraph.1 + 2)).map I.rightSet)) := by rfl

/-- Exact symbol length of `encodeCara3HullSep I`. -/
@[simp, grind =]
lemma length_encodeCara3HullSep (I : Cara3HullSepInstance) :
    (encodeCara3HullSep I).length =
      I.hypergraph.1 + 1 + I.hypergraph.1 ^ 3 + 2 * (I.hypergraph.1 + 2) := by
  simp [encodeCara3HullSep]; omega

private lemma filterMap_const_none {γ δ : Type*} :
    ∀ l : List γ, l.filterMap (fun _ ↦ (none : Option δ)) = []
  | [] => rfl
  | _ :: l => filterMap_const_none l

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (Computability.encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  simp only [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr,
    List.filterMap_some, filterMap_const_none, List.append_nil, List.nil_append] at h1 h2
  exact Prod.ext (ha h1) (hb h2)

private lemma list_getD_map_finRange {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n) :
    ((List.finRange n).map f).getD i false = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]; rfl

private lemma map_finRange_inj {n : ℕ} {f g : Fin n → Bool}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g := funext fun i ↦ by
  have hg := congrArg (fun l : List Bool ↦ l.getD i.1 false) h
  simpa [list_getD_map_finRange _ i.1 i.2] using hg

/-- Injectivity of `encodeCara3HullSep` on `Cara3HullSepInstance`. -/
theorem encodeCara3HullSep_injective : Function.Injective encodeCara3HullSep := by
  rintro ⟨h₁, e₁, l₁, r₁⟩ ⟨h₂, e₂, l₂, r₂⟩ heq
  have hp := encodeProdList_inj Computability.encodeThreeUniformHypergraph_injective
    (encodeProdList_inj Function.injective_id Function.injective_id) heq
  obtain ⟨rfl, hpair⟩ := Prod.ext_iff.mp hp
  obtain ⟨hl, hr⟩ := Prod.ext_iff.mp hpair
  exact Cara3HullSepInstance.ext rfl
    (heq_of_eq (map_finRange_inj hl)) (heq_of_eq (map_finRange_inj hr))

/-- Half-space separability decision language for Carathéodory-3 hypergraph convexity spaces. -/
def cara3HullSepLanguage : Set Cara3HullSepInstance :=
  {I | Set.AreHalfSpaceSeparable (hypergraphCara3Convexity I.hypergraph)
    {v | I.leftSet v = true} {v | I.rightSet v = true}}

/-- Definitional unfolding of `cara3HullSepLanguage`. -/
lemma cara3HullSepLanguage_def :
    cara3HullSepLanguage =
      {I : Cara3HullSepInstance |
        Set.AreHalfSpaceSeparable (hypergraphCara3Convexity I.hypergraph)
          {v | I.leftSet v = true} {v | I.rightSet v = true}} := by rfl

/-- Membership characterization for `cara3HullSepLanguage`. -/
@[simp, grind =]
lemma mem_cara3HullSepLanguage_iff {I : Cara3HullSepInstance} :
    I ∈ cara3HullSepLanguage ↔
      Set.AreHalfSpaceSeparable (hypergraphCara3Convexity I.hypergraph)
        {v | I.leftSet v = true} {v | I.rightSet v = true} := by rfl

end CarrierAndEncoding

section NPMembership

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) ea Prod.fst :=
  Computability.computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    Computability.ComputableInPolyTime (Computability.encodeProdList ea eb) eb Prod.snd :=
  Computability.computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    Computability.ComputableInPolyTime ea eb (fun _ ↦ b) :=
  Computability.computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea Computability.unaryUnit f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : Computability.ComputableInPolyTime ea id f)
    (hg : Computability.ComputableInPolyTime ea Computability.unaryUnit g) :
    Computability.ComputableInPolyTime ea Computability.encodeBool
      (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp Computability.computableInPolyTime_list_getD

private lemma reencode_out {α β γ αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : Computability.ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    Computability.ComputableInPolyTime ea ec g := by
  rcases Computability.computableInPolyTime_iff.mp hf with ⟨M⟩
  exact Computability.computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    have hge : (f a).length ≤ (k + 1) * m + j := by rw [hf, Nat.add_one_mul]; omega
    rw [List.flatMap_cons, List.getElem?_append_right hge,
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma getD_encodeThreeUniformHypergraph (H : Computability.ThreeUniformHypergraph)
    (a b c : Fin H.1) :
    (Computability.encodeThreeUniformHypergraph H).getD
        (H.1 + 1 + (a.1 * (H.1 * H.1) + (b.1 * H.1 + c.1))) false =
      decide (a.1 < b.1 ∧ b.1 < c.1 ∧ ({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges) := by
  let row : Fin H.1 → Fin H.1 → List Bool := fun a' b' ↦
    (List.finRange H.1).map fun c' ↦
      decide (a'.1 < b'.1 ∧ b'.1 < c'.1 ∧ ({a', b', c'} : Finset (Fin H.1)) ∈ H.2.edges)
  have hrow : ∀ a' b', (row a' b').length = H.1 := fun _ _ ↦ by simp [row]
  let mat : Fin H.1 → List Bool := fun a' ↦ (List.finRange H.1).flatMap (row a')
  have hmat : ∀ a', (mat a').length = H.1 * H.1 := fun a' ↦ by
    simp only [mat, List.length_flatMap, List.map_congr_left (fun b' _ ↦ hrow a' b'),
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  rw [Computability.encodeThreeUniformHypergraph_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  rw [show H.1 + 1 + (a.1 * (H.1 * H.1) + (b.1 * H.1 + c.1)) -
      (Computability.encodeUnaryNat H.1).length =
      a.1 * (H.1 * H.1) + (b.1 * H.1 + c.1) by
    rw [Computability.length_encodeUnaryNat]; omega]
  have hbc : b.1 * H.1 + c.1 < H.1 * H.1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.2 _)
      ((Nat.succ_mul b.1 H.1).symm.le.trans (Nat.mul_le_mul_right H.1 b.2))
  change (((List.finRange H.1).flatMap mat)[a.1 * (H.1 * H.1) + (b.1 * H.1 + c.1)]?).getD
      false = _
  rw [getElem?_flatMap_const hmat _ a.1 (b.1 * H.1 + c.1) hbc,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange, Option.bind_some]
  rw [show (Fin.cast (by simp) ⟨a.1, (by simp : a.1 < (List.finRange H.1).length)⟩ : Fin H.1) = a
    from Fin.ext rfl]
  rw [getElem?_flatMap_const (hrow a) _ b.1 c.1 c.2,
    List.getElem?_eq_getElem (by simp), List.getElem_finRange, Option.bind_some]
  rw [show (Fin.cast (by simp) ⟨b.1, (by simp : b.1 < (List.finRange H.1).length)⟩ : Fin H.1) = b
    from Fin.ext rfl]
  simp [row]

private lemma exists_triple_lt_of_card_three {n : ℕ} {e : Finset (Fin n)} (h : e.card = 3) :
    ∃ a b c : Fin n, a.1 < b.1 ∧ b.1 < c.1 ∧ e = {a, b, c} := by
  rcases Finset.card_eq_three.mp h with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hxyn : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
  have hxzn : x.1 ≠ z.1 := Fin.val_ne_of_ne hxz
  have hyzn : y.1 ≠ z.1 := Fin.val_ne_of_ne hyz
  rcases lt_or_gt_of_ne hxyn with h1 | h1 <;>
    rcases lt_or_gt_of_ne hyzn with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxzn with h3 | h3
  · exact ⟨x, y, z, h1, h2, rfl⟩
  · exact (by omega : False).elim
  · exact ⟨x, z, y, h3, h2, by ext w; simp [or_comm]⟩
  · exact ⟨z, x, y, h3, h1, by ext w; simp [or_left_comm, or_comm]⟩
  · exact ⟨y, x, z, h1, h3, by ext w; simp [or_left_comm]⟩
  · exact ⟨y, z, x, h2, h3, by ext w; simp [or_left_comm, or_comm]⟩
  · exact (by omega : False).elim
  · exact ⟨z, y, x, h2, h1, by ext w; simp [or_left_comm, or_comm]⟩

/-- Generic $\mathrm{NP}$ upper bound for half-space separation in finite convexity spaces whose
convex hull membership is decidable in polynomial time: a certificate `H` is verified by checking
`A ⊆ cl(H) = H` and `B ⊆ cl(Hᶜ) = Hᶜ` (`content.tex` §4). -/
theorem inNP_halfSpaceSeparable_of_polyTimeHull {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (numVerts : α → ℕ)
    (leftSet rightSet : ∀ x : α, Fin (numVerts x) → Bool)
    (family : ∀ x : α, Set (Set (Fin (numVerts x))))
    (hfam : ∀ x : α, Set.IsConvexityFamily (family x))
    (hullTest : (α × List Bool) × ℕ → Bool)
    (hnumVerts : Computability.ComputableInPolyTime ea Computability.unaryUnit numVerts)
    (hleft : Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.finRange (numVerts x)).map (leftSet x)))
    (hright : Computability.ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (List.finRange (numVerts x)).map (rightSet x)))
    (hhull : Computability.ComputableInPolyTime
      (Computability.encodeProdList (Computability.encodeProdList ea (id : List Bool → List Bool))
        Computability.unaryUnit)
      Computability.encodeBool hullTest)
    (hhull_spec : ∀ (x : α) (X : List Bool), X.length = numVerts x → ∀ v : Fin (numVerts x),
      hullTest ((x, X), v.1) = true ↔
        v ∈ Set.convexityHull (family x) {u : Fin (numVerts x) | X.getD u.1 false = true}) :
    Computability.InNP ea {x : α |
      Set.AreHalfSpaceSeparable (family x)
        {u : Fin (numVerts x) | leftSet x u = true}
        {u : Fin (numVerts x) | rightSet x u = true}} := by
  have hmain := Computability.inNP_of_polyTimeHullConvexity ea numVerts
    (fun x ↦ (List.finRange (numVerts x)).map (leftSet x))
    (fun x ↦ (List.finRange (numVerts x)).map (rightSet x))
    family hfam hullTest hnumVerts hleft hright hhull hhull_spec
  have hL : ∀ x : α,
      {u : Fin (numVerts x) |
          ((List.finRange (numVerts x)).map (leftSet x)).getD u.1 false = true} =
        {u : Fin (numVerts x) | leftSet x u = true} := fun x ↦ by
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [list_getD_map_finRange _ u.1 u.2]
  have hR : ∀ x : α,
      {u : Fin (numVerts x) |
          ((List.finRange (numVerts x)).map (rightSet x)).getD u.1 false = true} =
        {u : Fin (numVerts x) | rightSet x u = true} := fun x ↦ by
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [list_getD_map_finRange _ u.1 u.2]
  have hset :
      {x : α | Set.AreHalfSpaceSeparable (family x)
        {u : Fin (numVerts x) |
          ((List.finRange (numVerts x)).map (leftSet x)).getD u.1 false = true}
        {u : Fin (numVerts x) |
          ((List.finRange (numVerts x)).map (rightSet x)).getD u.1 false = true}} =
      {x : α | Set.AreHalfSpaceSeparable (family x)
        {u : Fin (numVerts x) | leftSet x u = true}
        {u : Fin (numVerts x) | rightSet x u = true}} := by
    ext x
    simp only [Set.mem_ofPred_eq, hL x, hR x]
  rwa [← hset]

/-- Bit lookup in `encodeThreeUniformHypergraph H` for ordered triples `(a, b, c)`. -/
def threeUniformEdgeBit (H : Computability.ThreeUniformHypergraph) (a b c : ℕ) : Bool :=
  (Computability.encodeThreeUniformHypergraph H).getD
    (H.1 + 1 + (a * (H.1 * H.1) + (b * H.1 + c))) false

/-- Definitional unfolding of `threeUniformEdgeBit`. -/
lemma threeUniformEdgeBit_def (H : Computability.ThreeUniformHypergraph) (a b c : ℕ) :
    threeUniformEdgeBit H a b c =
      (Computability.encodeThreeUniformHypergraph H).getD
        (H.1 + 1 + (a * (H.1 * H.1) + (b * H.1 + c))) false := by rfl

private lemma threeUniformEdgeBit_eq_true_iff (H : Computability.ThreeUniformHypergraph)
    {a b c : ℕ} (ha : a < H.1) (hb : b < H.1) (hc : c < H.1) :
    threeUniformEdgeBit H a b c = true ↔
      a < b ∧ b < c ∧ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset (Fin H.1)) ∈ H.2.edges := by
  rw [threeUniformEdgeBit_def,
    getD_encodeThreeUniformHypergraph H ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩, decide_eq_true_eq]

/-- Boolean test checking whether bit-vector `X` contains all three vertices of some hyperedge of
`H`. -/
def cara3HasEdgeInSubset (H : Computability.ThreeUniformHypergraph) (X : List Bool) : Bool :=
  (List.range H.1).any fun a ↦
    (List.range H.1).any fun b ↦
      (List.range H.1).any fun c ↦
        threeUniformEdgeBit H a b c && X.getD a false && X.getD b false && X.getD c false

/-- Definitional unfolding of `cara3HasEdgeInSubset`. -/
lemma cara3HasEdgeInSubset_def (H : Computability.ThreeUniformHypergraph) (X : List Bool) :
    cara3HasEdgeInSubset H X =
      (List.range H.1).any fun a ↦
        (List.range H.1).any fun b ↦
          (List.range H.1).any fun c ↦
            threeUniformEdgeBit H a b c && X.getD a false && X.getD b false &&
              X.getD c false := by rfl

private lemma cara3HasEdgeInSubset_eq_true_iff (H : Computability.ThreeUniformHypergraph)
    (X : List Bool) :
    cara3HasEdgeInSubset H X = true ↔
      ∃ e ∈ H.2.edges,
        ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) : Set (Fin (H.1 + 2))) ⊆
          {u : Fin (H.1 + 2) | X.getD u.1 false = true} := by
  rw [cara3HasEdgeInSubset_def]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, ⟨⟨⟨hed, hXa⟩, hXb⟩, hXc⟩⟩
    rw [threeUniformEdgeBit_eq_true_iff H ha hb hc] at hed
    refine ⟨{⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}, hed.2.2, fun w hw ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simpa [Set.mem_ofPred_eq]
  · rintro ⟨e, he, hsub⟩
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_triple_lt_of_card_three (H.2.edge_card e he)
    refine ⟨a.1, a.2, b.1, b.2, c.1, c.2, ?_⟩
    have haX : X.getD a.1 false = true :=
      hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)))
    have hbX : X.getD b.1 false = true :=
      hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)))
    have hcX : X.getD c.1 false = true :=
      hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)))
    exact ⟨⟨⟨(threeUniformEdgeBit_eq_true_iff H a.2 b.2 c.2).mpr ⟨hab, hbc, he⟩, haX⟩, hbX⟩, hcX⟩

/-- Polynomial-time convex hull membership decider for `hypergraphCara3Convexity`: tests whether
vertex `v` already belongs to `X` or `v ∈ {H.1, H.1 + 1}` and `X` contains a hyperedge of `H`. -/
def cara3HullBit (q : (Cara3HullSepInstance × List Bool) × ℕ) : Bool :=
  q.1.2.getD q.2 false ||
    ((decide (q.2 = q.1.1.hypergraph.1) || decide (q.2 = q.1.1.hypergraph.1 + 1)) &&
      cara3HasEdgeInSubset q.1.1.hypergraph q.1.2)

/-- Definitional unfolding of `cara3HullBit`. -/
lemma cara3HullBit_def (q : (Cara3HullSepInstance × List Bool) × ℕ) :
    cara3HullBit q =
      (q.1.2.getD q.2 false ||
        ((decide (q.2 = q.1.1.hypergraph.1) || decide (q.2 = q.1.1.hypergraph.1 + 1)) &&
          cara3HasEdgeInSubset q.1.1.hypergraph q.1.2)) := by rfl

/-- Exact agreement of `cara3HullBit` with `Set.convexityHull (hypergraphCara3Convexity _)`. -/
theorem cara3HullBit_spec (I : Cara3HullSepInstance) (X : List Bool)
    (v : Fin (I.hypergraph.1 + 2)) :
    cara3HullBit ((I, X), v.1) = true ↔
      v ∈ Set.convexityHull (hypergraphCara3Convexity I.hypergraph)
        {u : Fin (I.hypergraph.1 + 2) | X.getD u.1 false = true} := by
  rw [cara3HullBit_def, convexityHull_hypergraphCara3Convexity_eq, mem_hypergraphCara3Hull_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq,
    cara3HasEdgeInSubset_eq_true_iff, Fin.ext_iff, cara3LeftVert_val, cara3RightVert_val]

private lemma computableInPolyTime_numVerts_threeUniform :
    Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      Computability.unaryUnit (fun H ↦ H.1) :=
  let hEnc : Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      (id : List Bool → List Bool) Computability.encodeThreeUniformHypergraph :=
    (Computability.computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  ((hEnc.prodMk (pconst 0)).comp Computability.computableInPolyTime_nthUnaryToken).of_eq fun H ↦
    Computability.nthUnaryToken_encodeThreeUniformHypergraph_zero H

private lemma computableInPolyTime_encodeThreeUniform_id :
    Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      (id : List Bool → List Bool) Computability.encodeThreeUniformHypergraph :=
  (Computability.computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_threeUniformEdgeBit :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList
          (Computability.encodeProdList Computability.encodeThreeUniformHypergraph
            Computability.unaryUnit)
          Computability.unaryUnit)
        Computability.unaryUnit)
      Computability.encodeBool
      (fun q : ((Computability.ThreeUniformHypergraph × ℕ) × ℕ) × ℕ ↦
        threeUniformEdgeBit q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let encA := Computability.encodeProdList Computability.encodeThreeUniformHypergraph
    Computability.unaryUnit
  let encB := Computability.encodeProdList encA Computability.unaryUnit
  let encC := Computability.encodeProdList encB Computability.unaryUnit
  have hB : Computability.ComputableInPolyTime encC encB Prod.fst := pfst
  have hA : Computability.ComputableInPolyTime encC encA (fun q ↦ q.1.1) := hB.comp pfst
  have hH : Computability.ComputableInPolyTime encC Computability.encodeThreeUniformHypergraph
      (fun q ↦ q.1.1.1) := hA.comp pfst
  have hN := hH.comp computableInPolyTime_numVerts_threeUniform
  have hEnc := hH.comp computableInPolyTime_encodeThreeUniform_id
  have ha : Computability.ComputableInPolyTime encC Computability.unaryUnit (fun q ↦ q.1.1.2) :=
    hA.comp psnd
  have hb : Computability.ComputableInPolyTime encC Computability.unaryUnit (fun q ↦ q.1.2) :=
    hB.comp psnd
  have hc : Computability.ComputableInPolyTime encC Computability.unaryUnit Prod.snd := psnd
  exact (pgetD hEnc (padd (padd hN (pconst 1))
    (padd (pmul ha (pmul hN hN)) (padd (pmul hb hN) hc)))).of_eq fun _ ↦ rfl

private lemma pthreeUniformEdgeBit {α αΓ : Type} {ea : α → List αΓ}
    {fH : α → Computability.ThreeUniformHypergraph} {fa fb fc : α → ℕ}
    (hH : Computability.ComputableInPolyTime ea Computability.encodeThreeUniformHypergraph fH)
    (ha : Computability.ComputableInPolyTime ea Computability.unaryUnit fa)
    (hb : Computability.ComputableInPolyTime ea Computability.unaryUnit fb)
    (hc : Computability.ComputableInPolyTime ea Computability.unaryUnit fc) :
    Computability.ComputableInPolyTime ea Computability.encodeBool
      (fun x ↦ threeUniformEdgeBit (fH x) (fa x) (fb x) (fc x)) :=
  (((hH.prodMk ha).prodMk hb).prodMk hc).comp computableInPolyTime_threeUniformEdgeBit

private lemma computableInPolyTime_cara3HasEdgeInSubset :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList Computability.encodeThreeUniformHypergraph
        (id : List Bool → List Bool))
      Computability.encodeBool
      (fun p ↦ cara3HasEdgeInSubset p.1 p.2) := by
  let enc0 := Computability.encodeProdList Computability.encodeThreeUniformHypergraph
    (id : List Bool → List Bool)
  let encA := Computability.encodeProdList enc0 Computability.unaryUnit
  let encB := Computability.encodeProdList encA Computability.unaryUnit
  let encC := Computability.encodeProdList encB Computability.unaryUnit
  have hB : Computability.ComputableInPolyTime encC encB Prod.fst := pfst
  have hA : Computability.ComputableInPolyTime encC encA (fun q ↦ q.1.1) := hB.comp pfst
  have h0 : Computability.ComputableInPolyTime encC enc0 (fun q ↦ q.1.1.1) := hA.comp pfst
  have hH_C : Computability.ComputableInPolyTime encC Computability.encodeThreeUniformHypergraph
      (fun q ↦ q.1.1.1.1) := h0.comp pfst
  have hX_C : Computability.ComputableInPolyTime encC (id : List Bool → List Bool)
      (fun q ↦ q.1.1.1.2) := h0.comp psnd
  have ha_C : Computability.ComputableInPolyTime encC Computability.unaryUnit
      (fun q ↦ q.1.1.2) := hA.comp psnd
  have hb_C : Computability.ComputableInPolyTime encC Computability.unaryUnit
      (fun q ↦ q.1.2) := hB.comp psnd
  have hc_C : Computability.ComputableInPolyTime encC Computability.unaryUnit Prod.snd := psnd
  have hBodyC :=
    (((pthreeUniformEdgeBit hH_C ha_C hb_C hc_C).and (pgetD hX_C ha_C)).and
      (pgetD hX_C hb_C)).and (pgetD hX_C hc_C)
  have hN_0 : Computability.ComputableInPolyTime enc0 Computability.unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVerts_threeUniform
  have hN_A : Computability.ComputableInPolyTime encA Computability.unaryUnit (fun q ↦ q.1.1.1) :=
    pfst.comp hN_0
  have hN_B : Computability.ComputableInPolyTime encB Computability.unaryUnit
      (fun q ↦ q.1.1.1.1) := pfst.comp hN_A
  exact (hN_0.exists_lt (hN_A.exists_lt (hN_B.exists_lt hBodyC))).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_cara3_pair :
    Computability.ComputableInPolyTime encodeCara3HullSep
      (Computability.encodeProdList Computability.encodeThreeUniformHypergraph
        (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (fun I : Cara3HullSepInstance ↦
        (I.hypergraph,
          ((List.finRange (I.hypergraph.1 + 2)).map I.leftSet,
           (List.finRange (I.hypergraph.1 + 2)).map I.rightSet))) :=
  (Computability.computableInPolyTime_id _).reencode fun _ ↦ rfl

/-- The convex hull predicate `cara3HullBit` of `hypergraphCara3Convexity` is computable in
polynomial time (`content.tex` line 937). -/
theorem computableInPolyTime_cara3HullBit :
    Computability.ComputableInPolyTime
      (Computability.encodeProdList
        (Computability.encodeProdList encodeCara3HullSep (id : List Bool → List Bool))
        Computability.unaryUnit)
      Computability.encodeBool cara3HullBit := by
  let enc := Computability.encodeProdList encodeCara3HullSep (id : List Bool → List Bool)
  let encV := Computability.encodeProdList enc Computability.unaryUnit
  have hH_I : Computability.ComputableInPolyTime encodeCara3HullSep
      Computability.encodeThreeUniformHypergraph (fun I ↦ I.hypergraph) :=
    computableInPolyTime_cara3_pair.comp pfst
  have hP_V : Computability.ComputableInPolyTime encV enc Prod.fst := pfst
  have hI_V : Computability.ComputableInPolyTime encV encodeCara3HullSep (fun q ↦ q.1.1) :=
    hP_V.comp pfst
  have hX_V : Computability.ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun q ↦ q.1.2) := hP_V.comp psnd
  have hv_V : Computability.ComputableInPolyTime encV Computability.unaryUnit Prod.snd := psnd
  have hH_V := hI_V.comp hH_I
  have hN_V := hH_V.comp computableInPolyTime_numVerts_threeUniform
  have hInX := pgetD hX_V hv_V
  have hInAB := (peq hv_V hN_V).or (peq hv_V (padd hN_V (pconst 1)))
  have hHasEdge := (hH_V.prodMk hX_V).comp computableInPolyTime_cara3HasEdgeInSubset
  exact (hInX.or (hInAB.and hHasEdge)).of_eq fun _ ↦ rfl

/-- `cara3HullSepLanguage` belongs to `Computability.InNP encodeCara3HullSep` (`content.tex`
lines 907–910). -/
theorem cara3HullSepLanguage_inNP :
    Computability.InNP encodeCara3HullSep cara3HullSepLanguage := by
  have hH_I : Computability.ComputableInPolyTime encodeCara3HullSep
      Computability.encodeThreeUniformHypergraph (fun I ↦ I.hypergraph) :=
    computableInPolyTime_cara3_pair.comp pfst
  have hNumVerts : Computability.ComputableInPolyTime encodeCara3HullSep Computability.unaryUnit
      (fun I ↦ I.hypergraph.1 + 2) :=
    padd (hH_I.comp computableInPolyTime_numVerts_threeUniform) (pconst 2)
  have hPair : Computability.ComputableInPolyTime encodeCara3HullSep
      (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (fun I : Cara3HullSepInstance ↦
        ((List.finRange (I.hypergraph.1 + 2)).map I.leftSet,
         (List.finRange (I.hypergraph.1 + 2)).map I.rightSet)) :=
    computableInPolyTime_cara3_pair.comp psnd
  have hmain := inNP_halfSpaceSeparable_of_polyTimeHull encodeCara3HullSep
    (fun I ↦ I.hypergraph.1 + 2) (fun I ↦ I.leftSet) (fun I ↦ I.rightSet)
    (fun I ↦ hypergraphCara3Convexity I.hypergraph)
    (fun I ↦ isConvexityFamily_hypergraphCara3Convexity I.hypergraph)
    cara3HullBit hNumVerts (hPair.comp pfst) (hPair.comp psnd)
    computableInPolyTime_cara3HullBit
    (fun I X _ v ↦ cara3HullBit_spec I X v)
  exact hmain

end NPMembership

/-! ### 4. Karp Reduction from 3-Uniform Hypergraph 2-Coloring and NP-Completeness -/

section HardnessReduction

/-- Fixed non-separable Carathéodory-3 instance on $K_4^{(3)}$ used as fallback for
edge-empty 3-uniform hypergraphs. -/
def cara3EmptyEdgeFallback : Cara3HullSepInstance where
  hypergraph := Computability.k4ThreeUniformHypergraph
  edges_nonempty :=
    (Computability.mem_threeUniformTwoColorableLanguage_iff.mp
      Computability.k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage).1
  leftSet _ := true
  rightSet _ := true

/-- Definitional unfolding of `cara3EmptyEdgeFallback`. -/
lemma cara3EmptyEdgeFallback_def :
    cara3EmptyEdgeFallback =
      { hypergraph := Computability.k4ThreeUniformHypergraph
        edges_nonempty :=
          (Computability.mem_threeUniformTwoColorableLanguage_iff.mp
            Computability.k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage).1
        leftSet := fun _ ↦ true
        rightSet := fun _ ↦ true } := by rfl

private lemma cara3EmptyEdgeFallback_not_mem : cara3EmptyEdgeFallback ∉ cara3HullSepLanguage := by
  rw [mem_cara3HullSepLanguage_iff]
  intro hsep
  have hdisj := hsep.disjoint
  have h0L : (0 : Fin (cara3EmptyEdgeFallback.hypergraph.1 + 2)) ∈
      {v | cara3EmptyEdgeFallback.leftSet v = true} := by
    rw [cara3EmptyEdgeFallback_def]; rfl
  have h0R : (0 : Fin (cara3EmptyEdgeFallback.hypergraph.1 + 2)) ∈
      {v | cara3EmptyEdgeFallback.rightSet v = true} := by
    rw [cara3EmptyEdgeFallback_def]; rfl
  exact Set.disjoint_left.mp hdisj h0L h0R

/-- Karp reduction from `threeUniformTwoColorableLanguage` to `cara3HullSepLanguage`
(`content.tex` lines 925–947): maps any nonempty-edge 3-uniform hypergraph `H` to
`cara3HullSepInstance` on `Fin (H.1 + 2)` separating `{cara3LeftVert H.1}` from
`{cara3RightVert H.1}`, and edge-empty hypergraphs to the fixed non-separable fallback
`cara3EmptyEdgeFallback`. -/
def threeUniformToCara3HullSep (H : Computability.ThreeUniformHypergraph) :
    Cara3HullSepInstance :=
  if h : H.2.edges.Nonempty then
    { hypergraph := H
      edges_nonempty := h
      leftSet := fun v ↦ decide (v.1 = H.1)
      rightSet := fun v ↦ decide (v.1 = H.1 + 1) }
  else cara3EmptyEdgeFallback

/-- Definitional unfolding of `threeUniformToCara3HullSep`. -/
lemma threeUniformToCara3HullSep_def (H : Computability.ThreeUniformHypergraph) :
    threeUniformToCara3HullSep H =
      (if h : H.2.edges.Nonempty then
        { hypergraph := H
          edges_nonempty := h
          leftSet := fun v ↦ decide (v.1 = H.1)
          rightSet := fun v ↦ decide (v.1 = H.1 + 1) }
      else cara3EmptyEdgeFallback) := by rfl

private lemma lift_image_subset_insert_iff {n : ℕ} {e : Finset (Fin n)} {I : Set (Fin n)} :
    ((e.image (hypergraphLift n) : Finset (Fin (n + 2))) : Set (Fin (n + 2))) ⊆
        insert (cara3LeftVert n) (hypergraphLift n '' I) ↔
      (e : Set (Fin n)) ⊆ I := by
  constructor
  · intro hsub u hu
    have hmem := hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
    rcases hmem with heq | ⟨w, hwI, hweq⟩
    · exact (hypergraphLift_ne_cara3LeftVert n u heq).elim
    · exact ((hypergraphLift n).injective hweq) ▸ hwI
  · intro hsub w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact Set.mem_insert_of_mem _ ⟨u, hsub hu, rfl⟩

private lemma areHalfSpaceSeparable_hypergraphCara3Convexity_iff_bipartition
    (H : Computability.ThreeUniformHypergraph) (hne : H.2.edges.Nonempty) :
    Set.AreHalfSpaceSeparable (hypergraphCara3Convexity H)
        {cara3LeftVert H.1} {cara3RightVert H.1} ↔
      ∃ I J : Set (Fin H.1),
        I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = Set.univ ∧
          (∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ I) ∧
          (∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ J) := by
  rw [Set.areHalfSpaceSeparable_iff]
  constructor
  · rintro ⟨K, hK, hAK, hBK⟩
    have haK : cara3LeftVert H.1 ∈ K := hAK rfl
    have hbKc : cara3RightVert H.1 ∈ Kᶜ := hBK rfl
    let I : Set (Fin H.1) := {u | hypergraphLift H.1 u ∈ K}
    let J : Set (Fin H.1) := {u | hypergraphLift H.1 u ∈ Kᶜ}
    have hdisj : Disjoint I J := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
    have huniv : I ∪ J = Set.univ := Set.eq_univ_iff_forall.mpr fun u ↦ by
      by_cases hu : hypergraphLift H.1 u ∈ K
      · exact Or.inl hu
      · exact Or.inr hu
    have hnoI : ∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ I := by
      intro e he hsub
      have hsubK : ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
          Set (Fin (H.1 + 2))) ⊆ K := by
        intro w hw
        rw [Finset.mem_coe, Finset.mem_image] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        exact hsub hu
      exact hbKc ((mem_hypergraphCara3Convexity_iff.mp hK.mem) e he hsubK).2
    have hnoJ : ∀ e ∈ H.2.edges, ¬ (e : Set (Fin H.1)) ⊆ J := by
      intro e he hsub
      have hsubKc : ((e.image (hypergraphLift H.1) : Finset (Fin (H.1 + 2))) :
          Set (Fin (H.1 + 2))) ⊆ Kᶜ := by
        intro w hw
        rw [Finset.mem_coe, Finset.mem_image] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        exact hsub hu
      exact ((mem_hypergraphCara3Convexity_iff.mp hK.compl_mem) e he hsubKc).1 haK
    obtain ⟨e₀, he₀⟩ := hne
    have hIne : I.Nonempty := by
      by_contra hI
      rw [Set.not_nonempty_iff_eq_empty] at hI
      have hJ : J = Set.univ := by simpa [hI] using huniv
      exact hnoJ e₀ he₀ (hJ ▸ Set.subset_univ _)
    have hJne : J.Nonempty := by
      by_contra hJ
      rw [Set.not_nonempty_iff_eq_empty] at hJ
      have hI : I = Set.univ := by simpa [hJ] using huniv
      exact hnoI e₀ he₀ (hI ▸ Set.subset_univ _)
    exact ⟨I, J, hIne, hJne, hdisj, huniv, hnoI, hnoJ⟩
  · rintro ⟨I, J, _, _, hdisj, huniv, hnoI, hnoJ⟩
    let K : Set (Fin (H.1 + 2)) := insert (cara3LeftVert H.1) (hypergraphLift H.1 '' I)
    refine ⟨K, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mem_hypergraphCara3Convexity_iff]
      intro e he hsub
      exact (hnoI e he (lift_image_subset_insert_iff.mp hsub)).elim
    · rw [mem_hypergraphCara3Convexity_iff]
      intro e he hsub
      exfalso
      apply hnoJ e he
      intro u hu
      have huKc : hypergraphLift H.1 u ∈ Kᶜ :=
        hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
      have hu_notI : u ∉ I := fun huI ↦ huKc (Set.mem_insert_of_mem _ ⟨u, huI, rfl⟩)
      have huU : u ∈ I ∪ J := huniv ▸ Set.mem_univ u
      exact huU.resolve_left hu_notI
    · intro w hw
      rw [Set.mem_singleton_iff] at hw
      exact hw ▸ Set.mem_insert _ _
    · intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      rintro (heq | ⟨u, _, hueq⟩)
      · exact (cara3LeftVert_ne_right H.1 heq.symm).elim
      · exact (hypergraphLift_ne_cara3RightVert H.1 u hueq).elim

/-- Exact Karp-reduction correctness (`content.tex` lines 945–947): `threeUniformToCara3HullSep H`
is half-space separable iff `H` belongs to `Computability.threeUniformTwoColorableLanguage`. -/
theorem threeUniformToCara3HullSep_mem_iff (H : Computability.ThreeUniformHypergraph) :
    threeUniformToCara3HullSep H ∈ cara3HullSepLanguage ↔
      H ∈ Computability.threeUniformTwoColorableLanguage := by
  rw [threeUniformToCara3HullSep_def,
    Computability.mem_threeUniformTwoColorableLanguage_iff_bipartition]
  split_ifs with hne
  · rw [mem_cara3HullSepLanguage_iff]
    have hL : {v : Fin (H.1 + 2) | decide (v.1 = H.1) = true} = {cara3LeftVert H.1} := by
      ext v
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_singleton_iff, Fin.ext_iff,
        cara3LeftVert_val]
    have hR : {v : Fin (H.1 + 2) | decide (v.1 = H.1 + 1) = true} = {cara3RightVert H.1} := by
      ext v
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_singleton_iff, Fin.ext_iff,
        cara3RightVert_val]
    dsimp only
    rw [hL, hR, areHalfSpaceSeparable_hypergraphCara3Convexity_iff_bipartition H hne]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩
  · constructor
    · intro hmem
      exact (cara3EmptyEdgeFallback_not_mem hmem).elim
    · rintro ⟨hne', _⟩
      exact (hne hne').elim

private def threeUniformEdgesNonemptyBool (H : Computability.ThreeUniformHypergraph) : Bool :=
  (List.range H.1).any fun a ↦
    (List.range H.1).any fun b ↦
      (List.range H.1).any fun c ↦
        threeUniformEdgeBit H a b c

private lemma threeUniformEdgesNonemptyBool_eq_true_iff
    (H : Computability.ThreeUniformHypergraph) :
    threeUniformEdgesNonemptyBool H = true ↔ H.2.edges.Nonempty := by
  rw [threeUniformEdgesNonemptyBool]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hed⟩
    rw [threeUniformEdgeBit_eq_true_iff H ha hb hc] at hed
    exact ⟨_, hed.2.2⟩
  · rintro ⟨e, he⟩
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_triple_lt_of_card_three (H.2.edge_card e he)
    exact ⟨a.1, a.2, b.1, b.2, c.1, c.2,
      (threeUniformEdgeBit_eq_true_iff H a.2 b.2 c.2).mpr ⟨hab, hbc, he⟩⟩

private lemma computableInPolyTime_threeUniformEdgesNonemptyBool :
    Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      Computability.encodeBool threeUniformEdgesNonemptyBool := by
  let enc0 := Computability.encodeThreeUniformHypergraph
  let encA := Computability.encodeProdList enc0 Computability.unaryUnit
  let encB := Computability.encodeProdList encA Computability.unaryUnit
  let encC := Computability.encodeProdList encB Computability.unaryUnit
  have hB : Computability.ComputableInPolyTime encC encB Prod.fst := pfst
  have hA : Computability.ComputableInPolyTime encC encA (fun q ↦ q.1.1) := hB.comp pfst
  have hH_C : Computability.ComputableInPolyTime encC enc0 (fun q ↦ q.1.1.1) := hA.comp pfst
  have ha_C : Computability.ComputableInPolyTime encC Computability.unaryUnit
      (fun q ↦ q.1.1.2) := hA.comp psnd
  have hb_C : Computability.ComputableInPolyTime encC Computability.unaryUnit
      (fun q ↦ q.1.2) := hB.comp psnd
  have hc_C : Computability.ComputableInPolyTime encC Computability.unaryUnit Prod.snd := psnd
  have hN_0 := computableInPolyTime_numVerts_threeUniform
  have hN_A : Computability.ComputableInPolyTime encA Computability.unaryUnit (fun q ↦ q.1.1) :=
    pfst.comp hN_0
  have hN_B : Computability.ComputableInPolyTime encB Computability.unaryUnit (fun q ↦ q.1.1.1) :=
    pfst.comp hN_A
  exact (hN_0.exists_lt (hN_A.exists_lt
    (hN_B.exists_lt (pthreeUniformEdgeBit hH_C ha_C hb_C hc_C)))).of_eq fun _ ↦ rfl

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-- `threeUniformToCara3HullSep` is computable in polynomial time under
`(encodeThreeUniformHypergraph, encodeCara3HullSep)`. -/
theorem computableInPolyTime_threeUniformToCara3HullSep :
    Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      encodeCara3HullSep threeUniformToCara3HullSep := by
  let encPair := Computability.encodeProdList Computability.encodeThreeUniformHypergraph
    (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let leftBits : Computability.ThreeUniformHypergraph → List Bool :=
    fun H ↦ (List.range (H.1 + 2)).map fun v ↦ decide (v = H.1)
  let rightBits : Computability.ThreeUniformHypergraph → List Bool :=
    fun H ↦ (List.range (H.1 + 2)).map fun v ↦ decide (v = H.1 + 1)
  let yesOut : Computability.ThreeUniformHypergraph →
      Computability.ThreeUniformHypergraph × (List Bool × List Bool) :=
    fun H ↦ (H, (leftBits H, rightBits H))
  let noOut : Computability.ThreeUniformHypergraph × (List Bool × List Bool) :=
    (cara3EmptyEdgeFallback.hypergraph,
      ((List.finRange (cara3EmptyEdgeFallback.hypergraph.1 + 2)).map
          cara3EmptyEdgeFallback.leftSet,
       (List.finRange (cara3EmptyEdgeFallback.hypergraph.1 + 2)).map
          cara3EmptyEdgeFallback.rightSet))
  have hN := computableInPolyTime_numVerts_threeUniform
  have hBound : Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      Computability.unaryUnit (fun H ↦ H.1 + 2) := padd hN (pconst 2)
  have hLeft : Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      (id : List Bool → List Bool) leftBits :=
    hBound.build_bool_list (peq psnd (pfst.comp hN))
  have hRight : Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      (id : List Bool → List Bool) rightBits :=
    hBound.build_bool_list (peq psnd (padd (pfst.comp hN) (pconst 1)))
  have hYes : Computability.ComputableInPolyTime Computability.encodeThreeUniformHypergraph
      encPair yesOut :=
    (Computability.computableInPolyTime_id _).prodMk (hLeft.prodMk hRight)
  have hIte := Computability.ComputableInPolyTime.ite
    computableInPolyTime_threeUniformEdgesNonemptyBool hYes (pconst noOut)
  refine reencode_out hIte fun H ↦ ?_
  by_cases hne : H.2.edges.Nonempty
  · have hEq : threeUniformToCara3HullSep H =
        { hypergraph := H
          edges_nonempty := hne
          leftSet := fun v ↦ decide (v.1 = H.1)
          rightSet := fun v ↦ decide (v.1 = H.1 + 1) } := by
      rw [threeUniformToCara3HullSep_def]
      split_ifs
      rfl
    have hb : threeUniformEdgesNonemptyBool H = true :=
      (threeUniformEdgesNonemptyBool_eq_true_iff H).mpr hne
    rw [encodeCara3HullSep_def, hEq, ite_eq_left_iff.mpr fun h' ↦ (h' hb).elim]
    dsimp only [yesOut]
    have hL : (List.finRange (H.1 + 2)).map (fun v : Fin (H.1 + 2) ↦ decide (v.1 = H.1)) =
        leftBits H := map_finRange_eq_range (H.1 + 2) _ _ fun _ ↦ rfl
    have hR : (List.finRange (H.1 + 2)).map (fun v : Fin (H.1 + 2) ↦ decide (v.1 = H.1 + 1)) =
        rightBits H := map_finRange_eq_range (H.1 + 2) _ _ fun _ ↦ rfl
    rw [hL, hR]
  · have hEq : threeUniformToCara3HullSep H = cara3EmptyEdgeFallback := by
      rw [threeUniformToCara3HullSep_def]
      split_ifs
      rfl
    have hb : threeUniformEdgesNonemptyBool H = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hne ((threeUniformEdgesNonemptyBool_eq_true_iff H).mp ht)
    rw [encodeCara3HullSep_def, hEq, ite_eq_right_iff.mpr fun h' ↦ by simp [hb] at h']

/-- `Computability.threeUniformTwoColorableLanguage` is polynomial-time many-one reducible to
`cara3HullSepLanguage`. -/
theorem polyTimeManyOneReducible_threeUniform_cara3 :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeUniformHypergraph
      encodeCara3HullSep Computability.threeUniformTwoColorableLanguage cara3HullSepLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨threeUniformToCara3HullSep, computableInPolyTime_threeUniformToCara3HullSep,
      fun H ↦ (threeUniformToCara3HullSep_mem_iff H).symm⟩

/-- `cara3HullSepLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeCara3HullSep`
(`content.tex` §4). -/
theorem cara3HullSepLanguage_isNPHard :
    Computability.IsNPHard encodeCara3HullSep cara3HullSepLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_mnae3.trans
      (Computability.polyTimeManyOneReducible_mnae3_to_minDegTwo.trans
        (Computability.polyTimeManyOneReducible_minDegTwo_threeUniformTwoColorable.trans
          polyTimeManyOneReducible_threeUniform_cara3)))

/-- **Theorem**: Half-space separation is unconditionally
$\mathrm{NP}$-complete for convexity spaces given by a polynomial-time hull operator even when
every instance has exact Carathéodory number `3`. -/
theorem cara3HullSepLanguage_isNPComplete :
    Computability.IsNPComplete encodeCara3HullSep cara3HullSepLanguage :=
  Computability.isNPComplete_iff.mpr ⟨cara3HullSepLanguage_inNP, cara3HullSepLanguage_isNPHard⟩

/-- Combined packaging of Theorem `\label{thm:hardness-cara}`: $\mathrm{NP}$-completeness of
`cara3HullSepLanguage`, polynomial-time computability of the explicit hull tester `cara3HullBit`,
and exact Carathéodory number `3` across every `Cara3HullSepInstance`. -/
theorem cara3HullSep_npComplete_caratheodoryThree :
    Computability.IsNPComplete encodeCara3HullSep cara3HullSepLanguage ∧
      Computability.ComputableInPolyTime
        (Computability.encodeProdList
          (Computability.encodeProdList encodeCara3HullSep (id : List Bool → List Bool))
          Computability.unaryUnit)
        Computability.encodeBool cara3HullBit ∧
      (∀ I : Cara3HullSepInstance,
        Set.IsCaratheodoryNumber (hypergraphCara3Convexity I.hypergraph) 3 ∧
          Set.caratheodoryNumber (hypergraphCara3Convexity I.hypergraph) = 3) :=
  ⟨cara3HullSepLanguage_isNPComplete, computableInPolyTime_cara3HullBit,
    fun I ↦ ⟨I.isCaratheodoryNumber, I.caratheodoryNumber_eq_three⟩⟩

end HardnessReduction

/-! ### 5. Concrete Yes/No and Carathéodory-3 Witnesses -/

section Witnesses

/-- Concrete positive Carathéodory-3 half-space separation witness on `Fin 6`, obtained from the
2-colorable 3-uniform hypergraph $K_4^{(3)}$ (`Computability.k4ThreeUniformHypergraph`). -/
def k4Cara3Witness : Cara3HullSepInstance :=
  threeUniformToCara3HullSep Computability.k4ThreeUniformHypergraph

/-- Definitional unfolding of `k4Cara3Witness`. -/
lemma k4Cara3Witness_def :
    k4Cara3Witness = threeUniformToCara3HullSep Computability.k4ThreeUniformHypergraph := by rfl

/-- `k4Cara3Witness` belongs to `cara3HullSepLanguage`. -/
theorem k4Cara3Witness_mem : k4Cara3Witness ∈ cara3HullSepLanguage :=
  (threeUniformToCara3HullSep_mem_iff Computability.k4ThreeUniformHypergraph).mpr
    Computability.k4ThreeUniformHypergraph_mem_threeUniformTwoColorableLanguage

/-- `k4Cara3Witness` has exact Carathéodory number `3`. -/
theorem k4Cara3Witness_caratheodoryNumber :
    Set.IsCaratheodoryNumber (hypergraphCara3Convexity k4Cara3Witness.hypergraph) 3 ∧
      Set.caratheodoryNumber (hypergraphCara3Convexity k4Cara3Witness.hypergraph) = 3 :=
  ⟨k4Cara3Witness.isCaratheodoryNumber, k4Cara3Witness.caratheodoryNumber_eq_three⟩

/-- Concrete negative Carathéodory-3 half-space separation witness on `Fin 9`, obtained from the
non-2-colorable Fano plane $\mathrm{PG}(2, 2)$ (`Computability.fanoThreeUniformHypergraph`). -/
def fanoCara3Witness : Cara3HullSepInstance :=
  threeUniformToCara3HullSep Computability.fanoThreeUniformHypergraph

/-- Definitional unfolding of `fanoCara3Witness`. -/
lemma fanoCara3Witness_def :
    fanoCara3Witness =
      threeUniformToCara3HullSep Computability.fanoThreeUniformHypergraph := by rfl

/-- `fanoCara3Witness` does not belong to `cara3HullSepLanguage`. -/
theorem fanoCara3Witness_not_mem : fanoCara3Witness ∉ cara3HullSepLanguage :=
  mt (threeUniformToCara3HullSep_mem_iff Computability.fanoThreeUniformHypergraph).mp
    Computability.fanoThreeUniformHypergraph_not_mem_threeUniformTwoColorableLanguage

/-- `fanoCara3Witness` has exact Carathéodory number `3`. -/
theorem fanoCara3Witness_caratheodoryNumber :
    Set.IsCaratheodoryNumber (hypergraphCara3Convexity fanoCara3Witness.hypergraph) 3 ∧
      Set.caratheodoryNumber (hypergraphCara3Convexity fanoCara3Witness.hypergraph) = 3 :=
  ⟨fanoCara3Witness.isCaratheodoryNumber, fanoCara3Witness.caratheodoryNumber_eq_three⟩

/-- Non-vacuity witness: `cara3HullSepLanguage` contains both yes- and no-instances, each with
exact Carathéodory number `3`. -/
theorem exists_mem_and_not_mem_cara3HullSepLanguage :
    ∃ I₁ I₂ : Cara3HullSepInstance,
      I₁ ∈ cara3HullSepLanguage ∧ I₂ ∉ cara3HullSepLanguage ∧
        Set.caratheodoryNumber (hypergraphCara3Convexity I₁.hypergraph) = 3 ∧
        Set.caratheodoryNumber (hypergraphCara3Convexity I₂.hypergraph) = 3 :=
  ⟨k4Cara3Witness, fanoCara3Witness, k4Cara3Witness_mem, fanoCara3Witness_not_mem,
    k4Cara3Witness.caratheodoryNumber_eq_three, fanoCara3Witness.caratheodoryNumber_eq_three⟩

end Witnesses

end Papers.arxiv_2404_17564
