module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin,
   "Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital
   Images", arXiv:2401.04332 (v3), https://arxiv.org/abs/2401.04332v3. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04332.Defs
public import PaperLib.AlgebraicTopology.PersistentHomology.StarFiltration

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Digital Image Freudenthal Bifiltrations and Persistent Homology

Discrete rectangular pixel-grid simplicial complexes, vertex-star complexity bounds, one-critical
multiparameter sublevel filtrations, and the worked `3 × 3` digital image persistent homology
analysis from Jiaxing He, Bingzhe Hou, Tieru Wu, and Yue Xin, *Mix-GENEO: A Flexible Filtration
for Multiparameter Persistent Homology Detects Digital Images* (`arXiv:2401.04332v3`), formalized
under standard Lean axioms.

## Main declarations

- `PixelGrid`, `boundedFunOfPixelImage`, `freudenthalFacesFinset`, `freudenthalGridComplex`:
  pixel lattice `{0, …, M} × {0, …, N}` and Freudenthal triangulation with upper-left to
  lower-right diagonals `{(m, n + 1), (m + 1, n)}`.
- `incidentEdges`, `incidentTriangles`, `incidentSimplices`, `card_incident_edges_le_six`,
  `card_incident_triangles_le_six`, `card_incidentSimplices_le_thirteen`,
  `card_vertexStar_freudenthal_le_thirteen`, `card_incident_center_pixelGrid_two`,
  `sum_card_incidentSimplices_le`, `card_freudenthalFacesFinset_le`: tight `≤ 6` edge, `≤ 6`
  triangle, `≤ 13` vertex-star bounds, and global `13 |V|` simplex bounds.
- `digitalImageFiltration`, `mixGENEODigitalImageFiltration`, `simplexBirthCoord`,
  `isLeast_digitalImageFiltration_simplexBirthCoord`, `eq_simplexBirthCoord_of_isLeast`,
  `algo1SquareBirthWeight`, `isFaceMonotone_algo1SquareBirthWeight`, `algo1LiteralSublevel`:
  lower-star multifiltration, one-criticality, and literal four-vertex square-weight sublevels.
- `examplePhi1`, `examplePhi2`, `exampleBifiltrationFn`,
  `faces_exampleDigitalImageFiltration_four_six`, `simplices_born_at_four_six`,
  `finrank_h1_example_eight_six`, `finrank_h1_algo1LiteralSublevel_eight_six`,
  `algo1LiteralSublevel_h1_ne_digitalImageFiltration_eight_six`,
  `finrank_h1_example_nine_eight`, `finrank_h1_example_eq_zero_of_lt`,
  `finrank_h1_example_nine_nine`: worked `3 × 3` digital image analysis and `(8, 6)` disproof.

## Source correspondence

- `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 4.1
  ("Generating Bifiltrations on Digital Images", lines 500–676), Figure 3,
  Figure 4, Figure 5, Algorithm 1, and
  the `O(13n)` complexity bound on line 675.

## Formalization Notes

In Section 4.1 (`arXiv:2401.04332v3`, Algorithm 1 , lines 659–664), the pseudocode
assigns to both `2`-simplices `f_{ijk}` and `f_{isk}` of a unit square the four-vertex maximum
`(\max(\psi_1(v_i), \psi_1(v_j), \psi_1(v_k), \psi_1(v_s)),
\max(\psi_2(v_i), \psi_2(v_j), \psi_2(v_k), \psi_2(v_s)))` over the entire square rather than the
three-vertex maximum of each triangle required by lines 510 and 563–564 and consistent with
Figure 5 (, line 609). On the worked `3 × 3` example at `(8, 6)`, `{a, b, d}` has
three-vertex birth `(8, 6)` and `H₁ = 0` (`finrank_h1_example_eight_six`), whereas the four-vertex
square weight delays `{a, b, d}` to `(8, 9)` while retaining `{a, b}`, `{a, d}`, `{b, d}` at
`(8, 6)`, giving `\dim H_1 = 1 \neq 0`
(`algo1LiteralSublevel_h1_ne_digitalImageFiltration_eight_six`). (Figure 4, ,
only depicts the 9 vertex-birth cells plus `(9, 9)` and draws the reflected lower-left to
upper-right diagonal.)
-/

public section

namespace Papers.arxiv_2401_04332

open CategoryTheory PaperLib.CategoryTheory PreAbstractSimplicialComplex

universe u

/-! ### Rectangular pixel grid and Freudenthal simplicial complex -/

/-- Discrete rectangular pixel grid `{0, …, M} × {0, …, N}`. -/
abbrev PixelGrid (M N : ℕ) : Type := Fin (M + 1) × Fin (N + 1)

/-- Canonical bounded-function representative of a grayscale image on `PixelGrid M N`. -/
def boundedFunOfPixelImage {M N : ℕ} (φ : PixelGrid M N → ℝ) : BoundedFun (PixelGrid M N) :=
  boundedFunOfBounded φ
    ((Finset.univ : Finset (PixelGrid M N)).sup' ⟨(0, 0), Finset.mem_univ _⟩ (fun x ↦ |φ x|))
    fun x ↦ Finset.le_sup' (fun y : PixelGrid M N ↦ |φ y|) (Finset.mem_univ x)

@[simp, grind =]
lemma boundedFunOfPixelImage_apply {M N : ℕ} (φ : PixelGrid M N → ℝ) (x : PixelGrid M N) :
    boundedFunOfPixelImage φ x = φ x := by rw [boundedFunOfPixelImage, boundedFunOfBounded_apply]

/-- Lower-left `2`-simplex `{(m, n), (m + 1, n), (m, n + 1)}` of unit square `(i, j)`. -/
def lowerLeftTriangle {M N : ℕ} (i : Fin M) (j : Fin N) : Finset (PixelGrid M N) :=
  {(i.castSucc, j.castSucc), (i.succ, j.castSucc), (i.castSucc, j.succ)}

/-- Upper-right `2`-simplex `{(m + 1, n), (m, n + 1), (m + 1, n + 1)}` of unit square `(i, j)`. -/
def upperRightTriangle {M N : ℕ} (i : Fin M) (j : Fin N) : Finset (PixelGrid M N) :=
  {(i.succ, j.castSucc), (i.castSucc, j.succ), (i.succ, j.succ)}

private def freudenthalVerticesFinset (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (PixelGrid M N)).image fun v ↦ ({v} : Finset (PixelGrid M N))
private def freudenthalHorizEdges (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (Fin M × Fin (N + 1))).image
    fun p ↦ {(p.1.castSucc, p.2), (p.1.succ, p.2)}
private def freudenthalVertEdges (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (Fin (M + 1) × Fin N)).image
    fun p ↦ {(p.1, p.2.castSucc), (p.1, p.2.succ)}
private def freudenthalDiagEdges (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (Fin M × Fin N)).image
    fun p ↦ {(p.1.castSucc, p.2.succ), (p.1.succ, p.2.castSucc)}
private def freudenthalEdgesFinset (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  freudenthalHorizEdges M N ∪ freudenthalVertEdges M N ∪ freudenthalDiagEdges M N
private def freudenthalLowerTriangles (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (Fin M × Fin N)).image fun p ↦ lowerLeftTriangle p.1 p.2
private def freudenthalUpperTriangles (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  (Finset.univ : Finset (Fin M × Fin N)).image fun p ↦ upperRightTriangle p.1 p.2
private def freudenthalTrianglesFinset (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  freudenthalLowerTriangles M N ∪ freudenthalUpperTriangles M N

/-- Finite set of all `0`-, `1`-, and `2`-simplices of the Freudenthal triangulation on
`PixelGrid M N`, with upper-left to lower-right diagonals `{(m, n + 1), (m + 1, n)}`. -/
def freudenthalFacesFinset (M N : ℕ) : Finset (Finset (PixelGrid M N)) :=
  freudenthalVerticesFinset M N ∪ freudenthalEdgesFinset M N ∪ freudenthalTrianglesFinset M N

private lemma card_lowerLeftTriangle {M N : ℕ} (i : Fin M) (j : Fin N) :
    (lowerLeftTriangle i j).card = 3 := by
  rw [lowerLeftTriangle, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
private lemma card_upperRightTriangle {M N : ℕ} (i : Fin M) (j : Fin N) :
    (upperRightTriangle i j).card = 3 := by
  rw [upperRightTriangle, Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
private lemma card_eq_of_mem_vertices {M N : ℕ} {σ : Finset (PixelGrid M N)}
    (h : σ ∈ freudenthalVerticesFinset M N) : σ.card = 1 := by
  rcases Finset.mem_image.mp h with ⟨v, _, rfl⟩; exact Finset.card_singleton v
private lemma card_eq_of_mem_edges {M N : ℕ} {σ : Finset (PixelGrid M N)}
    (h : σ ∈ freudenthalEdgesFinset M N) : σ.card = 2 := by
  simp only [freudenthalEdgesFinset, Finset.mem_union] at h
  rcases h with (h1 | h2) | h3 <;> rcases Finset.mem_image.mp ‹_› with ⟨p, _, rfl⟩ <;>
    exact Finset.card_pair (by simp [Fin.ext_iff])
private lemma card_eq_of_mem_triangles {M N : ℕ} {σ : Finset (PixelGrid M N)}
    (h : σ ∈ freudenthalTrianglesFinset M N) : σ.card = 3 := by
  rcases Finset.mem_union.mp h with h1 | h2 <;> rcases Finset.mem_image.mp ‹_› with ⟨p, _, rfl⟩
  · exact card_lowerLeftTriangle p.1 p.2
  · exact card_upperRightTriangle p.1 p.2

/-- Every simplex of `freudenthalFacesFinset M N` has cardinality `1`, `2`, or `3`. -/
theorem card_mem_freudenthalFacesFinset {M N : ℕ} {σ : Finset (PixelGrid M N)}
    (hσ : σ ∈ freudenthalFacesFinset M N) : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by
  simp only [freudenthalFacesFinset, Finset.mem_union] at hσ
  rcases hσ with (h1 | h2) | h3
  · exact Or.inl (card_eq_of_mem_vertices h1)
  · exact Or.inr (Or.inl (card_eq_of_mem_edges h2))
  · exact Or.inr (Or.inr (card_eq_of_mem_triangles h3))

private lemma eq_triangle_of_card_eq_three {M N : ℕ} {σ : Finset (PixelGrid M N)}
    (hσ : σ ∈ freudenthalFacesFinset M N) (hc : σ.card = 3) :
    (∃ i j, σ = lowerLeftTriangle i j) ∨ ∃ i j, σ = upperRightTriangle i j := by
  simp only [freudenthalFacesFinset, freudenthalTrianglesFinset, Finset.mem_union] at hσ
  rcases hσ with (h1 | h2) | (hl | hu)
  · exact absurd (card_eq_of_mem_vertices h1) (by omega)
  · exact absurd (card_eq_of_mem_edges h2) (by omega)
  · rcases Finset.mem_image.mp hl with ⟨⟨i, j⟩, _, rfl⟩; exact Or.inl ⟨i, j, rfl⟩
  · rcases Finset.mem_image.mp hu with ⟨⟨i, j⟩, _, rfl⟩; exact Or.inr ⟨i, j, rfl⟩

private lemma subset_pair_nonempty {α : Type*} [DecidableEq α] {u w : α} {τ : Finset α}
    (hsub : τ ⊆ {u, w}) (hne : τ.Nonempty) : τ = {u} ∨ τ = {w} ∨ τ = {u, w} := by
  rcases Finset.subset_singleton_iff.mp (Finset.subset_insert_iff.mp hsub) with he | he <;>
    by_cases hu : u ∈ τ
  · exact Or.inl (by rw [← Finset.insert_erase hu, he]; rfl)
  · exact (Finset.not_nonempty_empty ((Finset.erase_eq_of_notMem hu ▸ he) ▸ hne)).elim
  · exact Or.inr (Or.inr (by rw [← Finset.insert_erase hu, he]))
  · exact Or.inr (Or.inl (by rwa [Finset.erase_eq_of_notMem hu] at he))

private lemma subset_triple_nonempty {α : Type*} [DecidableEq α] {a b c : α} {τ : Finset α}
    (hsub : τ ⊆ {a, b, c}) (hne : τ.Nonempty) :
    τ = {a} ∨ τ = {b} ∨ τ = {c} ∨ τ = {a, b} ∨ τ = {a, c} ∨ τ = {b, c} ∨ τ = {a, b, c} := by
  have he := Finset.subset_insert_iff.mp hsub
  by_cases ha : a ∈ τ
  · by_cases hne' : (τ.erase a).Nonempty
    · rcases subset_pair_nonempty he hne' with h | h | h <;>
        rw [← Finset.insert_erase ha, h] <;> simp
    · rw [← Finset.insert_erase ha, Finset.not_nonempty_iff_eq_empty.mp hne']; simp
  · rw [Finset.erase_eq_of_notMem ha] at he
    rcases subset_pair_nonempty he hne with rfl | rfl | rfl <;> simp

/-- The Freudenthal abstract simplicial precomplex on `PixelGrid M N`. -/
def freudenthalGridComplex (M N : ℕ) : PreAbstractSimplicialComplex (PixelGrid M N) where
  faces := (freudenthalFacesFinset M N : Set (Finset (PixelGrid M N)))
  isRelLowerSet_faces := by
    intro σ hσ; rw [Finset.mem_coe] at hσ
    have hne : σ.Nonempty := by
      rcases card_mem_freudenthalFacesFinset hσ with hc | hc | hc <;>
        exact Finset.card_pos.mp (by omega)
    refine ⟨hne, fun τ hτσ hτne ↦ Finset.mem_coe.mpr ?_⟩
    have hs : ∀ v, ({v} : Finset (PixelGrid M N)) ∈ freudenthalFacesFinset M N := fun v ↦
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, by simp, rfl⟩))
    have hh : ∀ i : Fin M, ∀ y, {(i.castSucc, y), (i.succ, y)} ∈ freudenthalFacesFinset M N :=
      fun i y ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, y), by simp, rfl⟩))))
    have hv : ∀ x, ∀ j : Fin N, {(x, j.castSucc), (x, j.succ)} ∈ freudenthalFacesFinset M N :=
      fun x j ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, j), by simp, rfl⟩))))
    have hd : ∀ i : Fin M, ∀ j : Fin N,
        {(i.castSucc, j.succ), (i.succ, j.castSucc)} ∈ freudenthalFacesFinset M N :=
      fun i j ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩)))
    have hσ' := hσ; simp only [freudenthalFacesFinset, freudenthalTrianglesFinset,
      Finset.mem_union] at hσ'
    rcases hσ' with (h1 | h2) | (hl | hu)
    · rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
      rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
      · exact (Finset.not_nonempty_empty hτne).elim
      · exact hs v
    · obtain ⟨u, w, _, rfl⟩ := Finset.card_eq_two.mp (card_eq_of_mem_edges h2)
      rcases subset_pair_nonempty hτσ hτne with rfl | rfl | rfl <;>
        [exact hs u; exact hs w; exact hσ]
    · rcases Finset.mem_image.mp hl with ⟨⟨i, j⟩, _, rfl⟩
      rcases subset_triple_nonempty hτσ hτne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs _
      · exact hs _
      · exact hs _
      · exact hh i j.castSucc
      · exact hv i.castSucc j
      · rw [Finset.pair_comm]; exact hd i j
      · exact hσ
    · rcases Finset.mem_image.mp hu with ⟨⟨i, j⟩, _, rfl⟩
      rcases subset_triple_nonempty hτσ hτne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hs _
      · exact hs _
      · exact hs _
      · rw [Finset.pair_comm]; exact hd i j
      · exact hv i.succ j
      · exact hh i j.succ
      · exact hσ

lemma freudenthalGridComplex_faces (M N : ℕ) :
    (freudenthalGridComplex M N).faces =
      (freudenthalFacesFinset M N : Set (Finset (PixelGrid M N))) := by rfl

@[simp, grind =]
lemma mem_freudenthalGridComplex_iff {M N : ℕ} {σ : Finset (PixelGrid M N)} :
    σ ∈ freudenthalGridComplex M N ↔ σ ∈ freudenthalFacesFinset M N := by rfl

/-- Decidable face membership in `freudenthalGridComplex M N`. -/
instance instDecidablePredMemFreudenthalGridComplex (M N : ℕ) :
    DecidablePred (· ∈ freudenthalGridComplex M N) :=
  fun σ ↦ decidable_of_iff (σ ∈ freudenthalFacesFinset M N) mem_freudenthalGridComplex_iff.symm

/-! ### Vertex-incidence and global simplex complexity bounds -/

/-- Finite set of `1`-simplices of `freudenthalFacesFinset M N` incident to `v`. -/
def incidentEdges (M N : ℕ) (v : PixelGrid M N) : Finset (Finset (PixelGrid M N)) :=
  (freudenthalFacesFinset M N).filter fun σ ↦ σ.card = 2 ∧ v ∈ σ
lemma incidentEdges_def (M N : ℕ) (v : PixelGrid M N) :
    incidentEdges M N v = (freudenthalFacesFinset M N).filter fun σ ↦ σ.card = 2 ∧ v ∈ σ := by rfl

/-- Finite set of `2`-simplices of `freudenthalFacesFinset M N` incident to `v`. -/
def incidentTriangles (M N : ℕ) (v : PixelGrid M N) : Finset (Finset (PixelGrid M N)) :=
  (freudenthalFacesFinset M N).filter fun σ ↦ σ.card = 3 ∧ v ∈ σ
lemma incidentTriangles_def (M N : ℕ) (v : PixelGrid M N) :
    incidentTriangles M N v =
      (freudenthalFacesFinset M N).filter fun σ ↦ σ.card = 3 ∧ v ∈ σ := by rfl

/-- Finite set of all simplices of `freudenthalFacesFinset M N` containing `v`. -/
def incidentSimplices (M N : ℕ) (v : PixelGrid M N) : Finset (Finset (PixelGrid M N)) :=
  (freudenthalFacesFinset M N).filter fun σ ↦ v ∈ σ
lemma incidentSimplices_def (M N : ℕ) (v : PixelGrid M N) :
    incidentSimplices M N v = (freudenthalFacesFinset M N).filter fun σ ↦ v ∈ σ := by rfl

/-- Coercion of `incidentSimplices M N v` recovers `(freudenthalGridComplex M N).vertexStar v`. -/
theorem coe_incidentSimplices_eq_vertexStar (M N : ℕ) (v : PixelGrid M N) :
    (incidentSimplices M N v : Set (Finset (PixelGrid M N))) =
      (freudenthalGridComplex M N).vertexStar v := by ext σ; simp [incidentSimplices_def]

private lemma card_image_eq_le_one {α β V : Type*} [Fintype α] [DecidableEq V] [DecidableEq β]
    {g : α → V} (hg : Function.Injective g) (f : α → β) (v : V) :
    ((Finset.univ.filter fun p ↦ g p = v).image f).card ≤ 1 :=
  Finset.card_image_le.trans (Finset.card_le_one.mpr fun _ ha _ hb ↦
    hg ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
private lemma prod_map_inj {α β γ δ : Type*} {f : α → γ} {g : β → δ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun p : α × β ↦ (f p.1, g p.2)) :=
  fun _ _ h ↦ Prod.ext (hf (Prod.mk.inj h).1) (hg (Prod.mk.inj h).2)

private lemma card_pair_family_le_two {α V : Type*} [Fintype α] [DecidableEq V]
    (g₁ g₂ : α → V) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) (v : V) :
    (((Finset.univ : Finset α).image fun p ↦ ({g₁ p, g₂ p} : Finset V)).filter (v ∈ ·)).card ≤
      2 := by
  let f : α → Finset V := fun p ↦ {g₁ p, g₂ p}
  have hsub : ((Finset.univ : Finset α).image f).filter (v ∈ ·) ⊆
      (Finset.univ.filter fun p ↦ g₁ p = v).image f ∪
        (Finset.univ.filter fun p ↦ g₂ p = v).image f := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨himg, hv⟩
    rcases Finset.mem_image.mp himg with ⟨p, _, rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, by simp, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_singleton.mp hv2).symm⟩, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_image_eq_le_one hg₁ f v) (card_image_eq_le_one hg₂ f v)))

private lemma card_triple_family_le_three {α V : Type*} [Fintype α] [DecidableEq V]
    (g₁ g₂ g₃ : α → V) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hg₃ : Function.Injective g₃) (v : V) :
    (((Finset.univ : Finset α).image
      fun p ↦ ({g₁ p, g₂ p, g₃ p} : Finset V)).filter (v ∈ ·)).card ≤ 3 := by
  let f : α → Finset V := fun p ↦ {g₁ p, g₂ p, g₃ p}
  have hsub : ((Finset.univ : Finset α).image f).filter (v ∈ ·) ⊆
      (Finset.univ.filter fun p ↦ g₁ p = v).image f ∪
        (Finset.univ.filter fun p ↦ g₂ p = v).image f ∪
        (Finset.univ.filter fun p ↦ g₃ p = v).image f := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨himg, hv⟩
    rcases Finset.mem_image.mp himg with ⟨p, _, rfl⟩
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, by simp, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, by simp, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, by simp, rfl⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_image_eq_le_one hg₁ f v) (card_image_eq_le_one hg₂ f v)))
      (card_image_eq_le_one hg₃ f v)))

/-- Every pixel `v : PixelGrid M N` belongs to at most `6` `1`-simplices of
`freudenthalFacesFinset M N`. -/
theorem card_incident_edges_le_six (M N : ℕ) (v : PixelGrid M N) :
    (incidentEdges M N v).card ≤ 6 := by
  have hsub : incidentEdges M N v ⊆ (freudenthalHorizEdges M N).filter (v ∈ ·) ∪
      (freudenthalVertEdges M N).filter (v ∈ ·) ∪
      (freudenthalDiagEdges M N).filter (v ∈ ·) := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨hmem, hcard, hv⟩
    simp only [freudenthalFacesFinset, freudenthalEdgesFinset, Finset.mem_union] at hmem
    rcases hmem with (h1 | ((hh | hve) | hd)) | h3
    · exact absurd (card_eq_of_mem_vertices h1) (by omega)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, hv⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hve, hv⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, hv⟩)
    · exact absurd (card_eq_of_mem_triangles h3) (by omega)
  have hh := card_pair_family_le_two _ _
    (prod_map_inj (Fin.castSucc_injective M) Function.injective_id)
    (prod_map_inj (Fin.succ_injective M) Function.injective_id) v
  have hve := card_pair_family_le_two _ _
    (prod_map_inj Function.injective_id (Fin.castSucc_injective N))
    (prod_map_inj Function.injective_id (Fin.succ_injective N)) v
  have hd := card_pair_family_le_two _ _
    (prod_map_inj (Fin.castSucc_injective M) (Fin.succ_injective N))
    (prod_map_inj (Fin.succ_injective M) (Fin.castSucc_injective N)) v
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hh hve)) hd))

/-- Every pixel `v : PixelGrid M N` belongs to at most `6` `2`-simplices of
`freudenthalFacesFinset M N`. -/
theorem card_incident_triangles_le_six (M N : ℕ) (v : PixelGrid M N) :
    (incidentTriangles M N v).card ≤ 6 := by
  have hsub : incidentTriangles M N v ⊆ (freudenthalLowerTriangles M N).filter (v ∈ ·) ∪
      (freudenthalUpperTriangles M N).filter (v ∈ ·) := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨hmem, hcard, hv⟩
    rcases eq_triangle_of_card_eq_three hmem hcard with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩, hv⟩)
  have hl := card_triple_family_le_three _ _ _
    (prod_map_inj (Fin.castSucc_injective M) (Fin.castSucc_injective N))
    (prod_map_inj (Fin.succ_injective M) (Fin.castSucc_injective N))
    (prod_map_inj (Fin.castSucc_injective M) (Fin.succ_injective N)) v
  have hu := card_triple_family_le_three _ _ _
    (prod_map_inj (Fin.succ_injective M) (Fin.castSucc_injective N))
    (prod_map_inj (Fin.castSucc_injective M) (Fin.succ_injective N))
    (prod_map_inj (Fin.succ_injective M) (Fin.succ_injective N)) v
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hl hu))

/-- Every pixel `v : PixelGrid M N` belongs to at most `13` simplices of
`freudenthalFacesFinset M N`. -/
theorem card_incidentSimplices_le_thirteen (M N : ℕ) (v : PixelGrid M N) :
    (incidentSimplices M N v).card ≤ 13 := by
  have hsub : incidentSimplices M N v ⊆ ({({v} : Finset (PixelGrid M N))} : Finset _) ∪
      incidentEdges M N v ∪ incidentTriangles M N v := fun σ hσ ↦ by
    rcases Finset.mem_filter.mp hσ with ⟨hmem, hv⟩
    rcases card_mem_freudenthalFacesFinset hmem with h1 | h2 | h3
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1; rw [Finset.mem_singleton.mp hv]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hmem, h2, hv⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, h3, hv⟩)
  have he := card_incident_edges_le_six M N v; have ht := card_incident_triangles_le_six M N v
  have h12 := Finset.card_union_le ({({v} : Finset (PixelGrid M N))} : Finset _)
    (incidentEdges M N v)
  rw [Finset.card_singleton] at h12
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- The open vertex star `(freudenthalGridComplex M N).vertexStar v` has size at most `13`. -/
theorem card_vertexStar_freudenthal_le_thirteen (M N : ℕ) (v : PixelGrid M N) :
    Nat.card ((freudenthalGridComplex M N).vertexStar v) ≤ 13 := by
  rw [← coe_incidentSimplices_eq_vertexStar, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact card_incidentSimplices_le_thirteen M N v

/-- Tightness of the incidence bounds at the interior pixel `(1, 1) : PixelGrid 2 2`. -/
theorem card_incident_center_pixelGrid_two :
    (incidentEdges 2 2 (1, 1)).card = 6 ∧ (incidentTriangles 2 2 (1, 1)).card = 6 ∧
      (incidentSimplices 2 2 (1, 1)).card = 13 := by decide

/-- Global vertex-incidence sum bound `∑ v, |St(v)| ≤ 13 |PixelGrid M N|`. -/
theorem sum_card_incidentSimplices_le (M N : ℕ) :
    (∑ v : PixelGrid M N, (incidentSimplices M N v).card) ≤
      13 * Fintype.card (PixelGrid M N) := by
  refine (Finset.sum_le_sum fun v _ ↦ card_incidentSimplices_le_thirteen M N v).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Global simplex-count bound `(freudenthalFacesFinset M N).card ≤ 13 * |PixelGrid M N|`. -/
theorem card_freudenthalFacesFinset_le (M N : ℕ) :
    (freudenthalFacesFinset M N).card ≤ 13 * Fintype.card (PixelGrid M N) := by
  refine le_trans ?_ (sum_card_incidentSimplices_le M N)
  calc
    (freudenthalFacesFinset M N).card = ∑ _σ ∈ freudenthalFacesFinset M N, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ σ ∈ freudenthalFacesFinset M N, σ.card := Finset.sum_le_sum fun σ hσ ↦ by
      rcases card_mem_freudenthalFacesFinset hσ with hc | hc | hc <;> omega
    _ = ∑ σ ∈ freudenthalFacesFinset M N, ∑ v : PixelGrid M N, if v ∈ σ then 1 else 0 :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v; simp
    _ = ∑ v : PixelGrid M N, (incidentSimplices M N v).card := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by
        rw [incidentSimplices_def, Finset.sum_boole, Nat.cast_id]

/-! ### Digital image multifiltration, one-criticality, and square-weight sublevels -/

/-- Lower-star sublevel simplicial multifiltration on `freudenthalGridComplex M N`. -/
def digitalImageFiltration (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ) :
    Preorder.Diagram (Fin k → ℝ) (PreAbstractSimplicialComplex (PixelGrid M N)) :=
  (freudenthalGridComplex M N).lowerStarFunctor ψ
lemma digitalImageFiltration_def (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ) :
    digitalImageFiltration M N ψ = (freudenthalGridComplex M N).lowerStarFunctor ψ := by rfl

attribute [-instance] CategoryTheory.pi in
@[simp, grind =]
lemma digitalImageFiltration_obj (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (a : Fin k → ℝ) :
    (digitalImageFiltration M N ψ).obj a =
      (freudenthalGridComplex M N).lowerStarSublevel ψ a := by
  rw [digitalImageFiltration_def, lowerStarFunctor_obj]

attribute [-instance] CategoryTheory.pi in
@[grind =]
lemma mem_digitalImageFiltration_obj_iff {M N k : ℕ} {ψ : PixelGrid M N → Fin k → ℝ}
    {a : Fin k → ℝ} {σ : Finset (PixelGrid M N)} :
    σ ∈ (digitalImageFiltration M N ψ).obj a ↔
      σ ∈ freudenthalGridComplex M N ∧ ∀ v ∈ σ, ψ v ≤ a := by
  rw [digitalImageFiltration_obj, mem_lowerStarSublevel_iff]

/-- Multiparameter digital image filtration generated by a `MixGENEO` operator `Mop`. -/
noncomputable def mixGENEODigitalImageFiltration (M N : ℕ) {k : ℕ}
    {X : Type u} [TopologicalSpace X] [TopologicalSpace (PixelGrid M N)]
    {P : PerceptionPair X} {Q : PerceptionPair (PixelGrid M N)} {T : P.group →* Q.group}
    (Mop : MixGENEO k P Q T) (φ : P) :
    Preorder.Diagram (Fin k → ℝ) (PreAbstractSimplicialComplex (PixelGrid M N)) :=
  digitalImageFiltration M N (Mop.eval φ)
lemma mixGENEODigitalImageFiltration_def (M N : ℕ) {k : ℕ}
    {X : Type u} [TopologicalSpace X] [TopologicalSpace (PixelGrid M N)]
    {P : PerceptionPair X} {Q : PerceptionPair (PixelGrid M N)} {T : P.group →* Q.group}
    (Mop : MixGENEO k P Q T) (φ : P) :
    mixGENEODigitalImageFiltration M N Mop φ = digitalImageFiltration M N (Mop.eval φ) := by rfl

/-- Critical birth coordinate `σ.sup' hσ ψ : Fin k → ℝ` of a nonempty simplex `σ`. -/
def simplexBirthCoord {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (σ : Finset (PixelGrid M N)) (hσ : σ.Nonempty) : Fin k → ℝ := σ.sup' hσ ψ
lemma simplexBirthCoord_def {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (σ : Finset (PixelGrid M N)) (hσ : σ.Nonempty) :
    simplexBirthCoord ψ σ hσ = σ.sup' hσ ψ := by rfl

@[simp]
lemma simplexBirthCoord_apply {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (σ : Finset (PixelGrid M N)) (hσ : σ.Nonempty) (r : Fin k) :
    simplexBirthCoord ψ σ hσ r = σ.sup' hσ (fun v ↦ ψ v r) := by
  induction hσ using Finset.Nonempty.cons_induction with
  | singleton v => simp [simplexBirthCoord_def]
  | cons v τ hv hτ ih =>
    rw [simplexBirthCoord_def, Finset.sup'_cons hτ, Pi.sup_apply, Finset.sup'_cons hτ,
      ← simplexBirthCoord_def, ih]

attribute [-instance] CategoryTheory.pi in
/-- One-criticality of `digitalImageFiltration`: `simplexBirthCoord ψ σ _` is least. -/
theorem isLeast_digitalImageFiltration_simplexBirthCoord {M N k : ℕ}
    (ψ : PixelGrid M N → Fin k → ℝ) {σ : Finset (PixelGrid M N)}
    (hσ : σ ∈ freudenthalGridComplex M N) :
    IsLeast {a : Fin k → ℝ | σ ∈ (digitalImageFiltration M N ψ).obj a}
      (simplexBirthCoord ψ σ ((freudenthalGridComplex M N).nonempty_of_mem hσ)) := by
  simp_rw [digitalImageFiltration_obj, simplexBirthCoord_def]
  exact (freudenthalGridComplex M N).isLeast_mem_lowerStarSublevel hσ

attribute [-instance] CategoryTheory.pi in
/-- Uniqueness of the critical birth coordinate of `σ ∈ freudenthalGridComplex M N`. -/
theorem eq_simplexBirthCoord_of_isLeast {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    {σ : Finset (PixelGrid M N)} (hσ : σ ∈ freudenthalGridComplex M N) {b : Fin k → ℝ}
    (hb : IsLeast {a : Fin k → ℝ | σ ∈ (digitalImageFiltration M N ψ).obj a} b) :
    b = simplexBirthCoord ψ σ ((freudenthalGridComplex M N).nonempty_of_mem hσ) :=
  hb.unique (isLeast_digitalImageFiltration_simplexBirthCoord ψ hσ)

/-- Explicit `0`-simplex birth coordinate formula `simplexBirthCoord ψ {v} _ = ψ v`. -/
@[simp]
theorem simplexBirthCoord_singleton {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (v : PixelGrid M N) :
    simplexBirthCoord ψ {v} (Finset.singleton_nonempty v) = ψ v := Finset.sup'_singleton ψ

/-- Explicit `1`-simplex birth coordinate formula `simplexBirthCoord ψ {u, v} _ = ψ u ⊔ ψ v`. -/
@[simp]
theorem simplexBirthCoord_pair {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (u v : PixelGrid M N) :
    simplexBirthCoord ψ {u, v} (Finset.insert_nonempty u {v}) = ψ u ⊔ ψ v := by
  rw [simplexBirthCoord_def, Finset.sup'_insert (Finset.singleton_nonempty v),
    Finset.sup'_singleton]

/-- Repaired `2`-simplex birth formula `simplexBirthCoord ψ {u, v, w} _ = ψ u ⊔ ψ v ⊔ ψ w`. -/
@[simp]
theorem simplexBirthCoord_triple {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (u v w : PixelGrid M N) :
    simplexBirthCoord ψ {u, v, w} (Finset.insert_nonempty u {v, w}) = ψ u ⊔ ψ v ⊔ ψ w := by
  rw [simplexBirthCoord_def, Finset.sup'_insert (Finset.insert_nonempty v {w}),
    Finset.sup'_insert (Finset.singleton_nonempty w), Finset.sup'_singleton, sup_assoc]

/-- Literal four-vertex unit-square birth weight over the bounding unit square of `σ`. -/
def algo1SquareBirthWeight (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (σ : Finset (PixelGrid M N)) : Fin k → ℝ :=
  if hσ : σ.Nonempty then
    if σ.card ≤ 2 then σ.sup' hσ ψ
    else ψ (σ.inf' hσ Prod.fst, σ.inf' hσ Prod.snd) ⊔ ψ (σ.sup' hσ Prod.fst, σ.inf' hσ Prod.snd) ⊔
      ψ (σ.inf' hσ Prod.fst, σ.sup' hσ Prod.snd) ⊔ ψ (σ.sup' hσ Prod.fst, σ.sup' hσ Prod.snd)
  else 0
lemma algo1SquareBirthWeight_def (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (σ : Finset (PixelGrid M N)) :
    algo1SquareBirthWeight M N ψ σ = if hσ : σ.Nonempty then
      if σ.card ≤ 2 then σ.sup' hσ ψ
      else ψ (σ.inf' hσ Prod.fst, σ.inf' hσ Prod.snd) ⊔
        ψ (σ.sup' hσ Prod.fst, σ.inf' hσ Prod.snd) ⊔
        ψ (σ.inf' hσ Prod.fst, σ.sup' hσ Prod.snd) ⊔
        ψ (σ.sup' hσ Prod.fst, σ.sup' hσ Prod.snd) else 0 := by rfl

/-- Evaluation of `algo1SquareBirthWeight` on a `0`-simplex `{v}`. -/
@[simp]
theorem algo1SquareBirthWeight_singleton (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (v : PixelGrid M N) : algo1SquareBirthWeight M N ψ {v} = ψ v := by
  simp [algo1SquareBirthWeight_def]

/-- Evaluation of `algo1SquareBirthWeight` on a `1`-simplex `{u, v}`. -/
@[simp]
theorem algo1SquareBirthWeight_pair (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (u v : PixelGrid M N) : algo1SquareBirthWeight M N ψ {u, v} = ψ u ⊔ ψ v := by
  have hle : ({u, v} : Finset (PixelGrid M N)).card ≤ 2 := Finset.card_insert_le u {v}
  simp [algo1SquareBirthWeight_def, hle, Finset.sup'_insert (Finset.singleton_nonempty v)]

private lemma algo1SquareBirthWeight_of_box {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    {σ : Finset (PixelGrid M N)} (hcard : σ.card = 3) (i : Fin M) (j : Fin N)
    (hsub : ∀ v ∈ σ, i.castSucc ≤ v.1 ∧ v.1 ≤ i.succ ∧ j.castSucc ≤ v.2 ∧ v.2 ≤ j.succ)
    (hx₀ : ∃ v ∈ σ, v.1 = i.castSucc) (hx₁ : ∃ v ∈ σ, v.1 = i.succ)
    (hy₀ : ∃ v ∈ σ, v.2 = j.castSucc) (hy₁ : ∃ v ∈ σ, v.2 = j.succ) :
    algo1SquareBirthWeight M N ψ σ = ψ (i.castSucc, j.castSucc) ⊔ ψ (i.succ, j.castSucc) ⊔
      ψ (i.castSucc, j.succ) ⊔ ψ (i.succ, j.succ) := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  rcases hx₀ with ⟨vx₀, hvx₀, eqx₀⟩; rcases hx₁ with ⟨vx₁, hvx₁, eqx₁⟩
  rcases hy₀ with ⟨vy₀, hvy₀, eqy₀⟩; rcases hy₁ with ⟨vy₁, hvy₁, eqy₁⟩
  have hix₀ : σ.inf' hne Prod.fst = i.castSucc :=
    le_antisymm (eqx₀ ▸ Finset.inf'_le Prod.fst hvx₀)
      (Finset.le_inf' hne _ fun v hv ↦ (hsub v hv).1)
  have hix₁ : σ.sup' hne Prod.fst = i.succ := le_antisymm
    (Finset.sup'_le hne _ fun v hv ↦ (hsub v hv).2.1) (eqx₁ ▸ Finset.le_sup' Prod.fst hvx₁)
  have hiy₀ : σ.inf' hne Prod.snd = j.castSucc :=
    le_antisymm (eqy₀ ▸ Finset.inf'_le Prod.snd hvy₀)
      (Finset.le_inf' hne _ fun v hv ↦ (hsub v hv).2.2.1)
  have hiy₁ : σ.sup' hne Prod.snd = j.succ := le_antisymm
    (Finset.sup'_le hne _ fun v hv ↦ (hsub v hv).2.2.2) (eqy₁ ▸ Finset.le_sup' Prod.snd hvy₁)
  rw [algo1SquareBirthWeight_def, dite_eq_left hne, ite_eq_right (by omega),
    hix₀, hix₁, hiy₀, hiy₁]

/-- Evaluation of `algo1SquareBirthWeight` on `lowerLeftTriangle i j`. -/
theorem algo1SquareBirthWeight_lowerLeftTriangle (M N : ℕ) {k : ℕ}
    (ψ : PixelGrid M N → Fin k → ℝ) (i : Fin M) (j : Fin N) :
    algo1SquareBirthWeight M N ψ (lowerLeftTriangle i j) =
      ψ (i.castSucc, j.castSucc) ⊔ ψ (i.succ, j.castSucc) ⊔
        ψ (i.castSucc, j.succ) ⊔ ψ (i.succ, j.succ) :=
  algo1SquareBirthWeight_of_box ψ (card_lowerLeftTriangle i j) i j
    (fun v hv ↦ by
      simp only [lowerLeftTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [Fin.le_def])
    ⟨(i.castSucc, j.castSucc), by simp [lowerLeftTriangle], rfl⟩
    ⟨(i.succ, j.castSucc), by simp [lowerLeftTriangle], rfl⟩
    ⟨(i.castSucc, j.castSucc), by simp [lowerLeftTriangle], rfl⟩
    ⟨(i.castSucc, j.succ), by simp [lowerLeftTriangle], rfl⟩

/-- Evaluation of `algo1SquareBirthWeight` on `upperRightTriangle i j`. -/
theorem algo1SquareBirthWeight_upperRightTriangle (M N : ℕ) {k : ℕ}
    (ψ : PixelGrid M N → Fin k → ℝ) (i : Fin M) (j : Fin N) :
    algo1SquareBirthWeight M N ψ (upperRightTriangle i j) =
      ψ (i.castSucc, j.castSucc) ⊔ ψ (i.succ, j.castSucc) ⊔
        ψ (i.castSucc, j.succ) ⊔ ψ (i.succ, j.succ) :=
  algo1SquareBirthWeight_of_box ψ (card_upperRightTriangle i j) i j
    (fun v hv ↦ by
      simp only [upperRightTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [Fin.le_def])
    ⟨(i.castSucc, j.succ), by simp [upperRightTriangle], rfl⟩
    ⟨(i.succ, j.castSucc), by simp [upperRightTriangle], rfl⟩
    ⟨(i.succ, j.castSucc), by simp [upperRightTriangle], rfl⟩
    ⟨(i.castSucc, j.succ), by simp [upperRightTriangle], rfl⟩

private lemma sup'_le_algo1SquareBirthWeight {M N k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    {σ : Finset (PixelGrid M N)} (hσK : σ ∈ freudenthalGridComplex M N) :
    σ.sup' ((freudenthalGridComplex M N).nonempty_of_mem hσK) ψ ≤
      algo1SquareBirthWeight M N ψ σ := by
  have hne := (freudenthalGridComplex M N).nonempty_of_mem hσK
  by_cases hcard : σ.card ≤ 2
  · simp [algo1SquareBirthWeight_def, hne, hcard]
  · have hc3 : σ.card = 3 := by
      rcases card_mem_freudenthalFacesFinset (mem_freudenthalGridComplex_iff.mp hσK) with
        hc | hc | hc <;> omega
    rcases eq_triangle_of_card_eq_three (mem_freudenthalGridComplex_iff.mp hσK) hc3 with
      ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [algo1SquareBirthWeight_lowerLeftTriangle]; refine Finset.sup'_le hne _ fun v hv ↦ ?_
      simp only [lowerLeftTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
    · rw [algo1SquareBirthWeight_upperRightTriangle]; refine Finset.sup'_le hne _ fun v hv ↦ ?_
      simp only [upperRightTriangle, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right

/-- Face monotonicity of `algo1SquareBirthWeight` on `freudenthalGridComplex M N`. -/
theorem isFaceMonotone_algo1SquareBirthWeight (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ) :
    (freudenthalGridComplex M N).IsFaceMonotone (algo1SquareBirthWeight M N ψ) := by
  intro σ τ hσ hτ hτσ
  by_cases hcard : τ.card ≤ 2
  · have hτ_eq : algo1SquareBirthWeight M N ψ τ = τ.sup' hτ ψ := by
      simp [algo1SquareBirthWeight_def, hτ, hcard]
    exact hτ_eq ▸ (Finset.sup'_mono ψ hτσ hτ).trans (sup'_le_algo1SquareBirthWeight ψ hσ)
  · have hσ3 : σ.card ≤ 3 := by
      rcases card_mem_freudenthalFacesFinset (mem_freudenthalGridComplex_iff.mp hσ) with
        hc | hc | hc <;> omega
    rw [Finset.eq_of_subset_of_card_le hτσ (by omega)]

/-- Weight-sublevel precomplex of `freudenthalGridComplex M N` under `algo1SquareBirthWeight`. -/
def algo1LiteralSublevel (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ) (a : Fin k → ℝ) :
    PreAbstractSimplicialComplex (PixelGrid M N) :=
  (freudenthalGridComplex M N).weightSublevel (isFaceMonotone_algo1SquareBirthWeight M N ψ) a
lemma algo1LiteralSublevel_def (M N : ℕ) {k : ℕ} (ψ : PixelGrid M N → Fin k → ℝ)
    (a : Fin k → ℝ) :
    algo1LiteralSublevel M N ψ a = (freudenthalGridComplex M N).weightSublevel
      (isFaceMonotone_algo1SquareBirthWeight M N ψ) a := by rfl

@[simp, grind =]
lemma mem_algo1LiteralSublevel_iff {M N k : ℕ} {ψ : PixelGrid M N → Fin k → ℝ} {a : Fin k → ℝ}
    {σ : Finset (PixelGrid M N)} :
    σ ∈ algo1LiteralSublevel M N ψ a ↔
      σ ∈ freudenthalGridComplex M N ∧ algo1SquareBirthWeight M N ψ σ ≤ a := by rfl

attribute [-instance] CategoryTheory.pi in
/-- Every `algo1LiteralSublevel` is a subcomplex of `(digitalImageFiltration M N ψ).obj a`. -/
theorem algo1LiteralSublevel_le_digitalImageFiltration (M N : ℕ) {k : ℕ}
    (ψ : PixelGrid M N → Fin k → ℝ) (a : Fin k → ℝ) :
    algo1LiteralSublevel M N ψ a ≤ (digitalImageFiltration M N ψ).obj a := by
  intro σ hσ; rcases mem_algo1LiteralSublevel_iff.mp hσ with ⟨hσK, hw⟩
  rw [digitalImageFiltration_obj]
  exact ((freudenthalGridComplex M N).mem_lowerStarSublevel_iff_sup'_le hσK).mpr
    ((sup'_le_algo1SquareBirthWeight ψ hσK).trans hw)

/-! ### Degree-1 `ZMod 2` simplicial homology and worked `3 × 3` digital image analysis -/

private theorem finrank_zmodTwoHomology_one_eq {V : Type u} [Finite V]
    (K : PreAbstractSimplicialComplex V) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 1).obj K) =
      Module.finrank (ZMod 2) (LinearMap.ker (K.zmodTwoBoundary 0)) -
        Module.finrank (ZMod 2) (LinearMap.range (K.zmodTwoBoundary 1)) := by
  have hfin : K.faces.Finite := K.isFinite_iff_faces_finite.mp K.isFinite_of_finite
  have hsimp : ∀ k, Finite (K.Simplex k) := fun k ↦ K.finite_simplex_of_finite hfin k
  let C := K.zmodTwoChainComplex; let S := C.sc' 2 1 0
  let eIso : (zmodTwoHomologyFunctor V 1).obj K ≅ S.moduleCatLeftHomologyData.H :=
    C.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  have : FiniteDimensional (ZMod 2) S.X₁ := by
    change FiniteDimensional (ZMod 2) (K.ZModTwoChain 2); infer_instance
  have : FiniteDimensional (ZMod 2) S.X₂ := by
    change FiniteDimensional (ZMod 2) (K.ZModTwoChain 1); infer_instance
  have hmap : Submodule.map (LinearMap.ker S.g.hom).subtype
      (LinearMap.range S.moduleCatToCycles) = LinearMap.range S.f.hom := by
    rw [← LinearMap.range_comp]; rfl
  have h3 : Module.finrank (ZMod 2) (LinearMap.range S.moduleCatToCycles) =
      Module.finrank (ZMod 2) (LinearMap.range S.f.hom) := by
    rw [← hmap]; exact (Submodule.equivMapOfInjective (LinearMap.ker S.g.hom).subtype
      (Submodule.injective_subtype _) _).finrank_eq
  have hq := Submodule.finrank_quotient (R := ZMod 2) (LinearMap.range S.moduleCatToCycles)
  rw [eIso.toLinearEquiv.finrank_eq]; exact hq.trans (by rw [h3]; rfl)

private theorem finrank_zmodTwoHomology_one_eq_zero_of_ker_le {V : Type u} [Finite V]
    {K : PreAbstractSimplicialComplex V}
    (h : ∀ z, K.zmodTwoBoundary 0 z = 0 → z ∈ LinearMap.range (K.zmodTwoBoundary 1)) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 1).obj K) = 0 := by
  have : Finite (K.Simplex 1) :=
    K.finite_simplex_of_finite (K.isFinite_iff_faces_finite.mp K.isFinite_of_finite) 1
  rw [finrank_zmodTwoHomology_one_eq]
  exact Nat.sub_eq_zero_of_le (Submodule.finrank_mono fun z hz ↦ h z hz)

private theorem finrank_zmodTwoHomology_one_eq_one_of_functional {V : Type u} [Finite V]
    {K : PreAbstractSimplicialComplex V} (φ : K.ZModTwoChain 1 →ₗ[ZMod 2] ZMod 2)
    (z₀ : K.ZModTwoChain 1) (hz₀ : K.zmodTwoBoundary 0 z₀ = 0) (hφ₀ : φ z₀ = 1)
    (hbdry : ∀ y, φ (K.zmodTwoBoundary 1 y) = 0)
    (hexact : ∀ z, K.zmodTwoBoundary 0 z = 0 → φ z = 0 →
      z ∈ LinearMap.range (K.zmodTwoBoundary 1)) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V 1).obj K) = 1 := by
  have : Finite (K.Simplex 1) :=
    K.finite_simplex_of_finite (K.isFinite_iff_faces_finite.mp K.isFinite_of_finite) 1
  let Z := LinearMap.ker (K.zmodTwoBoundary 0); let B := LinearMap.range (K.zmodTwoBoundary 1)
  let ψ : Z →ₗ[ZMod 2] ZMod 2 := φ.comp Z.subtype
  have hsurj : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff]; intro c _; exact ⟨c • ⟨z₀, hz₀⟩, by simp [ψ, hφ₀]⟩
  have hran : Module.finrank (ZMod 2) (LinearMap.range ψ) = 1 := by
    rw [(LinearEquiv.ofTop _ hsurj).finrank_eq, Module.finrank_self]
  have hmap : Submodule.map Z.subtype (LinearMap.ker ψ) = B := by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, ψ, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_subtype]
    refine ⟨fun ⟨⟨z, hz⟩, hφz, hzw⟩ ↦ hzw ▸ hexact z hz hφz, fun ⟨y, hy⟩ ↦ hy ▸ ?_⟩
    have hyZ : K.zmodTwoBoundary 1 y ∈ Z := by
      change (K.zmodTwoBoundary 0).comp (K.zmodTwoBoundary 1) y = 0
      rw [K.zmodTwoBoundary_comp_zmodTwoBoundary 0, LinearMap.zero_apply]
    exact ⟨⟨K.zmodTwoBoundary 1 y, hyZ⟩, hbdry y, rfl⟩
  have hker : Module.finrank (ZMod 2) (LinearMap.ker ψ) = Module.finrank (ZMod 2) B := by
    rw [← hmap]; exact (Submodule.equivMapOfInjective Z.subtype
      (Submodule.injective_subtype Z) _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [finrank_zmodTwoHomology_one_eq]
  change Module.finrank (ZMod 2) Z - Module.finrank (ZMod 2) B = 1; omega

private lemma apply_eq_zero_of_unique_incident {V : Type*} {K : PreAbstractSimplicialComplex V}
    {z : K.ZModTwoChain 1} (hz : K.zmodTwoBoundary 0 z = 0) (v : V) (σ₁ : Finset V) (hv : v ∈ σ₁)
    (huniq : ∀ e : K.Simplex 1, v ∈ e.1 → z e ≠ 0 → e.1 = σ₁)
    (e₁ : K.Simplex 1) (he₁ : e₁.1 = σ₁) : z e₁ = 0 := by
  classical
  by_contra hne; have hv_mem : v ∈ e₁.1 := he₁ ▸ hv
  let v₀ : K.Simplex 0 := ⟨{v}, (K.isRelLowerSet_faces e₁.2.1).2
    (Finset.singleton_subset_iff.mpr hv_mem) (Finset.singleton_nonempty v),
    Finset.card_singleton v⟩
  have h0 : K.zmodTwoBoundary 0 z v₀ = 0 := by rw [hz]; rfl
  rw [zmodTwoBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single e₁] at h0
  · rw [Finsupp.smul_apply, zmodTwoBoundaryCell_apply_of_subset
      (Finset.singleton_subset_iff.mpr hv_mem), smul_eq_mul, mul_one] at h0; exact hne h0
  · intro e he h_ne; rw [Finsupp.smul_apply]
    by_cases hsub : v₀.1 ⊆ e.1
    · exact (h_ne (Subtype.ext ((huniq e (Finset.singleton_subset_iff.mp hsub)
        (Finsupp.mem_support_iff.mp he)).trans he₁.symm))).elim
    · rw [zmodTwoBoundaryCell_apply_of_not_subset hsub, smul_zero]
  · exact fun habs ↦ (habs (Finsupp.mem_support_iff.mpr hne)).elim

/-- Bottom-left pixel `a = (0, 0)` of `PixelGrid 2 2`. -/
abbrev pixA : PixelGrid 2 2 := (0, 0)
/-- Bottom-center pixel `b = (1, 0)` of `PixelGrid 2 2`. -/
abbrev pixB : PixelGrid 2 2 := (1, 0)
/-- Bottom-right pixel `c = (2, 0)` of `PixelGrid 2 2`. -/
abbrev pixC : PixelGrid 2 2 := (2, 0)
/-- Middle-left pixel `d = (0, 1)` of `PixelGrid 2 2`. -/
abbrev pixD : PixelGrid 2 2 := (0, 1)
/-- Central pixel `e = (1, 1)` of `PixelGrid 2 2`. -/
abbrev pixE : PixelGrid 2 2 := (1, 1)
/-- Middle-right pixel `f = (2, 1)` of `PixelGrid 2 2`. -/
abbrev pixF : PixelGrid 2 2 := (2, 1)
/-- Top-left pixel `g = (0, 2)` of `PixelGrid 2 2`. -/
abbrev pixG : PixelGrid 2 2 := (0, 2)
/-- Top-center pixel `h = (1, 2)` of `PixelGrid 2 2`. -/
abbrev pixH : PixelGrid 2 2 := (1, 2)
/-- Top-right pixel `i = (2, 2)` of `PixelGrid 2 2`. -/
abbrev pixI : PixelGrid 2 2 := (2, 2)

private def toMask (σ : Finset (PixelGrid 2 2)) : ℕ :=
  (decide (pixA ∈ σ)).toNat + 2 * (decide (pixD ∈ σ)).toNat + 4 * (decide (pixG ∈ σ)).toNat +
  8 * (decide (pixB ∈ σ)).toNat + 16 * (decide (pixE ∈ σ)).toNat +
  32 * (decide (pixH ∈ σ)).toNat + 64 * (decide (pixC ∈ σ)).toNat +
  128 * (decide (pixF ∈ σ)).toNat + 256 * (decide (pixI ∈ σ)).toNat
private def maskHas (v : PixelGrid 2 2) (m : ℕ) : Bool := m.testBit (3 * v.1.1 + v.2.1)

private lemma maskHas_toMask_iff (v : PixelGrid 2 2) (σ : Finset (PixelGrid 2 2)) :
    maskHas v (toMask σ) = true ↔ v ∈ σ := by
  have h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, ∀ i j : Fin 3,
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat +
        32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat + 256 * b8.toNat).testBit
          (3 * i.1 + j.1) = ![![b0, b1, b2], ![b3, b4, b5], ![b6, b7, b8]] i j := by decide
  have hv := h (decide (pixA ∈ σ)) (decide (pixD ∈ σ)) (decide (pixG ∈ σ))
    (decide (pixB ∈ σ)) (decide (pixE ∈ σ)) (decide (pixH ∈ σ))
    (decide (pixC ∈ σ)) (decide (pixF ∈ σ)) (decide (pixI ∈ σ)) v.1 v.2
  have heq : maskHas v (toMask σ) = decide (v ∈ σ) := by
    rcases v with ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
      simpa [maskHas, toMask, pixA, pixB, pixC, pixD, pixE, pixF, pixG, pixH, pixI] using hv
  rw [heq, decide_eq_true_eq]

private lemma toMask_injective : Function.Injective toMask := fun σ τ h ↦ by
  ext v; rw [← maskHas_toMask_iff, h, maskHas_toMask_iff]

private def edgesMask22 : List ℕ :=
  [toMask {pixI, pixH}, toMask {pixI, pixF}, toMask {pixC, pixB}, toMask {pixC, pixE},
   toMask {pixF, pixC}, toMask {pixA, pixB}, toMask {pixA, pixD}, toMask {pixH, pixG},
   toMask {pixH, pixE}, toMask {pixH, pixF}, toMask {pixG, pixD}, toMask {pixG, pixE},
   toMask {pixD, pixB}, toMask {pixD, pixE}, toMask {pixB, pixE}, toMask {pixF, pixE}]

private lemma mem_edgesMask22 {σ : Finset (PixelGrid 2 2)}
    (hσ : σ ∈ freudenthalFacesFinset 2 2) (hc : σ.card = 2) : toMask σ ∈ edgesMask22 := by
  simp only [freudenthalFacesFinset, freudenthalEdgesFinset, Finset.mem_union] at hσ
  rcases hσ with (h1 | ((hh | hv) | hd)) | h3
  · exact absurd (card_eq_of_mem_vertices h1) (by omega)
  · rcases Finset.mem_image.mp hh with ⟨⟨i, y⟩, _, rfl⟩; fin_cases i <;> fin_cases y <;> decide
  · rcases Finset.mem_image.mp hv with ⟨⟨x, j⟩, _, rfl⟩; fin_cases x <;> fin_cases j <;> decide
  · rcases Finset.mem_image.mp hd with ⟨⟨i, j⟩, _, rfl⟩; fin_cases i <;> fin_cases j <;> decide
  · exact absurd (card_eq_of_mem_triangles h3) (by omega)

private def ZeroMask {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (z : K.ZModTwoChain 1) (L : List ℕ) : Prop := ∀ e : K.Simplex 1, toMask e.1 ∈ L → z e = 0

private lemma leaf_zero {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (hK : K ≤ freudenthalGridComplex 2 2) {z : K.ZModTwoChain 1}
    (hz : K.zmodTwoBoundary 0 z = 0) {L : List ℕ} (hL : ZeroMask z L)
    (v : PixelGrid 2 2) (σ₁ : Finset (PixelGrid 2 2))
    (hd : v ∈ σ₁ ∧ ∀ m ∈ edgesMask22, maskHas v m = true → m = toMask σ₁ ∨ m ∈ L) :
    ZeroMask z (toMask σ₁ :: L) := fun e he ↦ by
  rcases List.mem_cons.mp he with he₁ | heL
  · refine apply_eq_zero_of_unique_incident hz v σ₁ hd.1 (fun e' hv' hze' ↦ ?_)
      e (toMask_injective he₁)
    exact toMask_injective ((hd.2 (toMask e'.1) (mem_edgesMask22 (hK e'.2.1) e'.2.2)
      ((maskHas_toMask_iff v e'.1).mpr hv')).resolve_right fun hm ↦ hze' (hL e' hm))
  · exact hL e heL

private lemma peel_ear {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (hK : K ≤ freudenthalGridComplex 2 2)
    (hflag : ∀ v u w, {v, u, w} ∈ freudenthalGridComplex 2 2 →
      {v, u} ∈ K → {v, w} ∈ K → {v, u, w} ∈ K)
    {z : K.ZModTwoChain 1} (hz : K.zmodTwoBoundary 0 z = 0) {L : List ℕ} (hL : ZeroMask z L)
    (v u w : PixelGrid 2 2)
    (hd : v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ toMask {u, w} ∉ L ∧ {v, u, w} ∈ freudenthalFacesFinset 2 2 ∧
      ∀ m ∈ edgesMask22, maskHas v m = true → m = toMask {v, u} ∨ m = toMask {v, w} ∨ m ∈ L) :
    ∃ z', K.zmodTwoBoundary 0 z' = 0 ∧
      (z' ∈ LinearMap.range (K.zmodTwoBoundary 1) → z ∈ LinearMap.range (K.zmodTwoBoundary 1)) ∧
      ZeroMask z' (toMask {v, u} :: toMask {v, w} :: L) := by
  rcases hd with ⟨hvu, hvw, huw, huw_not, hvuwF, hinc⟩
  have hinc' : ∀ e : K.Simplex 1, v ∈ e.1 → z e ≠ 0 → e.1 = {v, u} ∨ e.1 = {v, w} :=
    fun e hve hze ↦ by
      rcases hinc (toMask e.1) (mem_edgesMask22 (hK e.2.1) e.2.2)
        ((maskHas_toMask_iff v e.1).mpr hve) with h1 | h2 | h3
      · exact Or.inl (toMask_injective h1)
      · exact Or.inr (toMask_injective h2)
      · exact (hze (hL e h3)).elim
  by_cases h1 : ∀ e : K.Simplex 1, e.1 = {v, u} → z e = 0
  · have h2 : ∀ e : K.Simplex 1, e.1 = {v, w} → z e = 0 :=
      apply_eq_zero_of_unique_incident hz v {v, w} (by simp) fun e hve hze ↦
        (hinc' e hve hze).resolve_left fun heu ↦ hze (h1 e heu)
    refine ⟨z, hz, id, fun e he ↦ ?_⟩
    rcases List.mem_cons.mp he with r1 | r2L
    · exact h1 e (toMask_injective r1)
    · rcases List.mem_cons.mp r2L with r2 | rL
      · exact h2 e (toMask_injective r2)
      · exact hL e rL
  · push Not at h1; rcases h1 with ⟨e₁, he₁, hze₁⟩
    have h2_ex : ∃ e₂ : K.Simplex 1, e₂.1 = {v, w} ∧ z e₂ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hze₁ (apply_eq_zero_of_unique_incident hz v {v, u} (by simp)
        (fun e hve hze ↦ (hinc' e hve hze).resolve_right fun hew ↦ hze (hno e hew)) e₁ he₁)
    rcases h2_ex with ⟨e₂, he₂, hze₂⟩
    have htCard : ({v, u, w} : Finset (PixelGrid 2 2)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huw]; simp [hvu, hvw]
    let t : K.Simplex 2 := ⟨{v, u, w}, hflag v u w hvuwF (he₁ ▸ e₁.2.1) (he₂ ▸ e₂.2.1), htCard⟩
    let b := K.zmodTwoBoundary 1 (Finsupp.single t 1)
    have hadd_one : ∀ {x : ZMod 2}, x ≠ 0 → x + 1 = 0 := fun {x} hx ↦ by
      fin_cases x <;> [exact (hx rfl).elim; decide]
    have hb_mem : b ∈ LinearMap.range (K.zmodTwoBoundary 1) := ⟨Finsupp.single t 1, rfl⟩
    refine ⟨z + b, ?_, fun hz' ↦ by
      simpa [add_sub_cancel_right] using Submodule.sub_mem _ hz' hb_mem, fun e he ↦ ?_⟩
    · rw [map_add, hz, zero_add]
      change (K.zmodTwoBoundary 0).comp (K.zmodTwoBoundary 1) (Finsupp.single t 1) = 0
      rw [K.zmodTwoBoundary_comp_zmodTwoBoundary 0, LinearMap.zero_apply]
    · rcases List.mem_cons.mp he with r1 | he'
      · have r1' := toMask_injective r1
        have he_eq : e = e₁ := Subtype.ext (r1'.trans he₁.symm)
        have hsub : e.1 ⊆ t.1 := fun x hx ↦ by
          rcases Finset.mem_insert.mp (r1' ▸ hx) with rfl | hxu
          · simp [t]
          · rw [Finset.mem_singleton.mp hxu]; simp [t]
        have heq : z e ≠ 0 := he_eq ▸ hze₁
        simp [b, zmodTwoBoundaryCell_apply_of_subset hsub, hadd_one heq]
      · rcases List.mem_cons.mp he' with r2 | rL
        · have r2' := toMask_injective r2
          have he_eq : e = e₂ := Subtype.ext (r2'.trans he₂.symm)
          have hsub : e.1 ⊆ t.1 := fun x hx ↦ by
            rcases Finset.mem_insert.mp (r2' ▸ hx) with rfl | hxw
            · simp [t]
            · rw [Finset.mem_singleton.mp hxw]; simp [t]
          have heq : z e ≠ 0 := he_eq ▸ hze₂
          simp [b, zmodTwoBoundaryCell_apply_of_subset hsub, hadd_one heq]
        · by_cases hne1 : e.1 = {v, u}
          · have he_eq : e₁ = e := Subtype.ext (he₁.trans hne1.symm)
            exact (hze₁ (he_eq ▸ hL e rL)).elim
          · by_cases hne2 : e.1 = {v, w}
            · have he_eq : e₂ = e := Subtype.ext (he₂.trans hne2.symm)
              exact (hze₂ (he_eq ▸ hL e rL)).elim
            · have hne3 : e.1 ≠ {u, w} := fun h3 ↦ huw_not (h3 ▸ rL)
              have hnotsub : ¬ e.1 ⊆ t.1 := fun hsub ↦ by
                have hc := e.2.2
                rcases subset_triple_nonempty hsub (Finset.card_pos.mp (by omega)) with
                  q | q | q | q | q | q | q
                · rw [q, Finset.card_singleton] at hc; omega
                · rw [q, Finset.card_singleton] at hc; omega
                · rw [q, Finset.card_singleton] at hc; omega
                · exact hne1 q
                · exact hne2 q
                · exact hne3 q
                · rw [q, htCard] at hc; omega
              simp [b, zmodTwoBoundaryCell_apply_of_not_subset hnotsub, hL e rL]

private noncomputable def chainOfSimplices {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (es : List (K.Simplex 1)) : K.ZModTwoChain 1 :=
  (es.map fun e ↦ Finsupp.single e (1 : ZMod 2)).sum

private lemma zmodTwoBoundary_chainOfSimplices_eq_zero
    {K : PreAbstractSimplicialComplex (PixelGrid 2 2)} (es : List (K.Simplex 1)) (ms : List ℕ)
    (hms : es.map (fun e ↦ toMask e.1) = ms)
    (hcyc : ∀ v : PixelGrid 2 2,
      (ms.map fun m ↦ if maskHas v m then (1 : ZMod 2) else 0).sum = 0) :
    K.zmodTwoBoundary 0 (chainOfSimplices es) = 0 := by
  ext v₀; obtain ⟨v, hv⟩ := Finset.card_eq_one.mp v₀.2.2
  have hsum : ∀ l : List (K.Simplex 1), K.zmodTwoBoundary 0 (chainOfSimplices l) v₀ =
      ((l.map fun e ↦ toMask e.1).map fun m ↦ if maskHas v m then (1 : ZMod 2) else 0).sum := by
    intro l; induction l with
    | nil => simp [chainOfSimplices]
    | cons e l ih =>
      simp only [chainOfSimplices, List.map_cons, List.sum_cons, map_add, zmodTwoBoundary_single,
        one_smul, Finsupp.add_apply] at ih ⊢
      rw [ih]; congr 1; by_cases hs : v₀.1 ⊆ e.1
      · rw [zmodTwoBoundaryCell_apply_of_subset hs,
          (maskHas_toMask_iff v e.1).mpr (Finset.singleton_subset_iff.mp (hv ▸ hs))]; rfl
      · rw [zmodTwoBoundaryCell_apply_of_not_subset hs, ite_eq_right fun hm ↦
          hs (hv ▸ Finset.singleton_subset_iff.mpr ((maskHas_toMask_iff v e.1).mp hm))]
  rw [hsum es, hms, hcyc v, Finsupp.coe_zero, Pi.zero_apply]

private lemma lapply_chainOfSimplices_cons {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (e₀ : K.Simplex 1) (es : List (K.Simplex 1)) (m₀ : ℕ) (ms : List ℕ)
    (hm₀ : toMask e₀.1 = m₀) (hms : es.map (fun e ↦ toMask e.1) = ms) (hnot : m₀ ∉ ms) :
    (Finsupp.lapply e₀ : K.ZModTwoChain 1 →ₗ[ZMod 2] ZMod 2)
      (chainOfSimplices (e₀ :: es)) = 1 := by
  have hzero : ∀ l : List (K.Simplex 1), toMask e₀.1 ∉ l.map (fun e ↦ toMask e.1) →
      (Finsupp.lapply e₀ : K.ZModTwoChain 1 →ₗ[ZMod 2] ZMod 2) (chainOfSimplices l) = 0 :=
    fun l ↦ by
      induction l with
      | nil => intro _; simp [chainOfSimplices]
      | cons e l ih =>
        intro hn; simp only [List.map_cons, List.mem_cons, not_or] at hn
        have he_ne : e₀ ≠ e := fun h ↦ hn.1 (congrArg (fun s : K.Simplex 1 ↦ toMask s.1) h)
        simp only [chainOfSimplices, List.map_cons, List.sum_cons, map_add, Finsupp.lapply_apply,
          Finsupp.single_eq_of_ne he_ne, zero_add]; exact ih hn.2
  have h0 := hzero es (by rwa [hm₀, hms])
  simp only [Finsupp.lapply_apply] at h0 ⊢
  simp only [chainOfSimplices, List.map_cons, List.sum_cons, Finsupp.add_apply,
    Finsupp.single_eq_same]; rw [← chainOfSimplices, h0, add_zero]

private def examplePhi1Nat : PixelGrid 2 2 → ℕ
  | (0, 0) => 1 | (1, 0) => 4 | (2, 0) => 2 | (0, 1) => 8 | (1, 1) => 6
  | (2, 1) => 9 | (0, 2) => 7 | (1, 2) => 5 | (2, 2) => 3
private def examplePhi2Nat : PixelGrid 2 2 → ℕ
  | (0, 0) => 5 | (1, 0) => 6 | (2, 0) => 1 | (0, 1) => 4 | (1, 1) => 9
  | (2, 1) => 8 | (0, 2) => 3 | (1, 2) => 2 | (2, 2) => 7

/-- First `3 × 3` grayscale digital image `φ₁ : PixelGrid 2 2 → ℝ`. -/
def examplePhi1 (v : PixelGrid 2 2) : ℝ := (examplePhi1Nat v : ℝ)
/-- Second `3 × 3` grayscale digital image `φ₂ : PixelGrid 2 2 → ℝ`. -/
def examplePhi2 (v : PixelGrid 2 2) : ℝ := (examplePhi2Nat v : ℝ)
/-- Worked `3 × 3` biparameter vertex function `v ↦ ![examplePhi1 v, examplePhi2 v]`. -/
def exampleBifiltrationFn (v : PixelGrid 2 2) : Fin 2 → ℝ := ![examplePhi1 v, examplePhi2 v]

@[simp]
lemma exampleBifiltrationFn_apply (v : PixelGrid 2 2) :
    exampleBifiltrationFn v = ![examplePhi1 v, examplePhi2 v] := by rfl

@[simp] lemma examplePhi1_pixA : examplePhi1 pixA = 1 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixB : examplePhi1 pixB = 4 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixC : examplePhi1 pixC = 2 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixD : examplePhi1 pixD = 8 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixE : examplePhi1 pixE = 6 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixF : examplePhi1 pixF = 9 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixG : examplePhi1 pixG = 7 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixH : examplePhi1 pixH = 5 := by simp [examplePhi1, examplePhi1Nat]
@[simp] lemma examplePhi1_pixI : examplePhi1 pixI = 3 := by simp [examplePhi1, examplePhi1Nat]

@[simp] lemma examplePhi2_pixA : examplePhi2 pixA = 5 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixB : examplePhi2 pixB = 6 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixC : examplePhi2 pixC = 1 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixD : examplePhi2 pixD = 4 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixE : examplePhi2 pixE = 9 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixF : examplePhi2 pixF = 8 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixG : examplePhi2 pixG = 3 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixH : examplePhi2 pixH = 2 := by simp [examplePhi2, examplePhi2Nat]
@[simp] lemma examplePhi2_pixI : examplePhi2 pixI = 7 := by simp [examplePhi2, examplePhi2Nat]

private lemma exampleBifiltrationFn_le_nat_iff {v : PixelGrid 2 2} {p q : ℕ} :
    exampleBifiltrationFn v ≤ ![(p : ℝ), (q : ℝ)] ↔
      examplePhi1Nat v ≤ p ∧ examplePhi2Nat v ≤ q := by
  rw [Pi.le_def, Fin.forall_fin_two]; simp [exampleBifiltrationFn, examplePhi1, examplePhi2]

private lemma simplexBirthCoord_example_eq_nat_iff {σ : Finset (PixelGrid 2 2)}
    (hσ : σ.Nonempty) {p q : ℕ} :
    simplexBirthCoord exampleBifiltrationFn σ hσ = ![(p : ℝ), (q : ℝ)] ↔
      σ.sup' hσ examplePhi1Nat = p ∧ σ.sup' hσ examplePhi2Nat = q := by
  have hcast : ∀ f : PixelGrid 2 2 → ℕ, σ.sup' hσ (fun x ↦ (f x : ℝ)) = ↑(σ.sup' hσ f) :=
    fun f ↦ (Finset.apply_sup'_eq_sup'_comp hσ (fun n : ℕ ↦ (n : ℝ))
      fun a b ↦ Nat.cast_max a b).symm
  rw [funext_iff, Fin.forall_fin_two, simplexBirthCoord_apply, simplexBirthCoord_apply]
  simp only [exampleBifiltrationFn, Matrix.cons_val_zero, Matrix.cons_val_one,
    examplePhi1, examplePhi2, hcast, Nat.cast_inj]

attribute [-instance] CategoryTheory.pi in
/-- At `(4, 6)`, `(digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![4, 6]` has exact face
set `{{pixA}, {pixB}, {pixC}, {pixA, pixB}, {pixB, pixC}}`. -/
theorem faces_exampleDigitalImageFiltration_four_six :
    ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![4, 6]).faces =
      ({{pixA}, {pixB}, {pixC}, {pixA, pixB}, {pixB, pixC}} :
        Set (Finset (PixelGrid 2 2))) := by
  have hfin : (freudenthalFacesFinset 2 2).filter
      (fun σ ↦ ∀ v ∈ σ, examplePhi1Nat v ≤ 4 ∧ examplePhi2Nat v ≤ 6) =
        {{pixA}, {pixB}, {pixC}, {pixA, pixB}, {pixB, pixC}} := by decide
  ext σ
  change σ ∈ (digitalImageFiltration 2 2 exampleBifiltrationFn).obj
    ![((4 : ℕ) : ℝ), ((6 : ℕ) : ℝ)] ↔ _
  rw [mem_digitalImageFiltration_obj_iff, mem_freudenthalGridComplex_iff]
  simp_rw [exampleBifiltrationFn_le_nat_iff]
  simpa only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using Finset.ext_iff.mp hfin σ

/-- The simplices of `freudenthalGridComplex 2 2` born at `![4, 6]` are precisely `{pixB}`,
`{pixA, pixB}`, and `{pixB, pixC}`. -/
theorem simplices_born_at_four_six (σ : Finset (PixelGrid 2 2))
    (hσ : σ ∈ freudenthalGridComplex 2 2) :
    simplexBirthCoord exampleBifiltrationFn σ
        ((freudenthalGridComplex 2 2).nonempty_of_mem hσ) = ![4, 6] ↔
      σ = {pixB} ∨ σ = {pixA, pixB} ∨ σ = {pixB, pixC} := by
  have hdec : ∀ τ ∈ (freudenthalFacesFinset 2 2).attach,
      (τ.1.sup' ((freudenthalGridComplex 2 2).nonempty_of_mem τ.2) examplePhi1Nat = 4 ∧
        τ.1.sup' ((freudenthalGridComplex 2 2).nonempty_of_mem τ.2) examplePhi2Nat = 6 ↔
          τ.1 = {pixB} ∨ τ.1 = {pixA, pixB} ∨ τ.1 = {pixB, pixC}) := by decide
  change simplexBirthCoord exampleBifiltrationFn σ _ = ![((4 : ℕ) : ℝ), ((6 : ℕ) : ℝ)] ↔ _
  rw [simplexBirthCoord_example_eq_nat_iff]; exact hdec ⟨σ, hσ⟩ (Finset.mem_attach _ _)

private lemma mem_range_of_no_pixF_support {K : PreAbstractSimplicialComplex (PixelGrid 2 2)}
    (hK : K ≤ freudenthalGridComplex 2 2)
    (hflag : ∀ v u w, {v, u, w} ∈ freudenthalGridComplex 2 2 →
      {v, u} ∈ K → {v, w} ∈ K → {v, u, w} ∈ K)
    {z : K.ZModTwoChain 1} (hz : K.zmodTwoBoundary 0 z = 0)
    (hL₀ : ZeroMask z [toMask {pixF, pixC}, toMask {pixF, pixE},
      toMask {pixH, pixF}, toMask {pixI, pixF}]) :
    z ∈ LinearMap.range (K.zmodTwoBoundary 1) := by
  have hL₁ := leaf_zero hK hz hL₀ pixI {pixI, pixH} (by decide)
  obtain ⟨z₁, hz₁, hr₁, hL₂⟩ := peel_ear hK hflag hz hL₁ pixC pixB pixE (by decide)
  obtain ⟨z₂, hz₂, hr₂, hL₃⟩ := peel_ear hK hflag hz₁ hL₂ pixA pixB pixD (by decide)
  obtain ⟨z₃, hz₃, hr₃, hL₄⟩ := peel_ear hK hflag hz₂ hL₃ pixH pixG pixE (by decide)
  obtain ⟨z₄, hz₄, hr₄, hL₅⟩ := peel_ear hK hflag hz₃ hL₄ pixG pixD pixE (by decide)
  obtain ⟨z₅, hz₅, hr₅, hL₆⟩ := peel_ear hK hflag hz₄ hL₅ pixD pixB pixE (by decide)
  have hL₇ := leaf_zero hK hz₅ hL₆ pixB {pixB, pixE} (by decide)
  have hz₅_zero : z₅ = 0 := by
    ext e; exact hL₇ e ((by decide : ∀ m ∈ edgesMask22, m ∈ _) (toMask e.1)
      (mem_edgesMask22 (hK e.2.1) e.2.2))
  exact hr₁ (hr₂ (hr₃ (hr₄ (hr₅ (hz₅_zero ▸ Submodule.zero_mem _)))))

private lemma lowerStar_flag {α : Type*} [Preorder α] {ψ : PixelGrid 2 2 → α} {a : α}
    (v u w : PixelGrid 2 2) (hvuw : {v, u, w} ∈ freudenthalGridComplex 2 2)
    (hvu : {v, u} ∈ (freudenthalGridComplex 2 2).lowerStarSublevel ψ a)
    (hvw : {v, w} ∈ (freudenthalGridComplex 2 2).lowerStarSublevel ψ a) :
    {v, u, w} ∈ (freudenthalGridComplex 2 2).lowerStarSublevel ψ a :=
  mem_lowerStarSublevel_iff.mpr ⟨hvuw, fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (mem_lowerStarSublevel_iff.mp hvu).2 x (by simp)
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact (mem_lowerStarSublevel_iff.mp hvu).2 x (by simp)
      · rw [Finset.mem_singleton.mp hx'']; exact (mem_lowerStarSublevel_iff.mp hvw).2 w (by simp)⟩

attribute [-instance] CategoryTheory.pi in
/-- For every `(p, q)` with `p < 9 ∨ q < 8`, `H₁(-; ℤ/2ℤ)` vanishes, making `(9, 8)` the unique
minimal birth coordinate of the `1`-cycle. -/
theorem finrank_h1_example_eq_zero_of_lt (p q : ℝ) (hlt : p < 9 ∨ q < 8) :
    Module.finrank (ZMod 2)
      ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
        ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![p, q])) = 0 := by
  rw [digitalImageFiltration_obj]
  refine finrank_zmodTwoHomology_one_eq_zero_of_ker_le fun z hz ↦
    mem_range_of_no_pixF_support ((freudenthalGridComplex 2 2).lowerStarSublevel_le_self _ _)
      lowerStar_flag hz fun e he ↦ ?_
  exfalso
  have hfe : pixF ∈ e.1 := (maskHas_toMask_iff pixF e.1).mp
    ((by decide : ∀ m ∈ [toMask {pixF, pixC}, toMask {pixF, pixE}, toMask {pixH, pixF},
      toMask {pixI, pixF}], maskHas pixF m = true) (toMask e.1) he)
  have hle := (mem_lowerStarSublevel_iff.mp e.2.1).2 pixF hfe
  have h9 := hle 0; have h8 := hle 1
  simp only [exampleBifiltrationFn, examplePhi1, examplePhi2, examplePhi1Nat, examplePhi2Nat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at h9 h8
  rcases hlt with hp | hq <;> linarith

attribute [-instance] CategoryTheory.pi in
/-- At `(8, 6)`, `{pixA, pixB, pixD}` has repaired birth `![8, 6]` and `H₁(-; ℤ/2ℤ)` vanishes. -/
theorem finrank_h1_example_eight_six :
    {pixA, pixB, pixD} ∈ (digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![8, 6] ∧
      simplexBirthCoord exampleBifiltrationFn {pixA, pixB, pixD}
        (Finset.insert_nonempty pixA {pixB, pixD}) = ![8, 6] ∧
      Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
          ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![8, 6])) = 0 := by
  refine ⟨?_, ?_, finrank_h1_example_eq_zero_of_lt 8 6 (Or.inl (by norm_num))⟩
  · change {pixA, pixB, pixD} ∈ (digitalImageFiltration 2 2 exampleBifiltrationFn).obj
      ![((8 : ℕ) : ℝ), ((6 : ℕ) : ℝ)]
    rw [mem_digitalImageFiltration_obj_iff]
    have hb : ∀ v ∈ ({pixA, pixB, pixD} : Finset (PixelGrid 2 2)),
        examplePhi1Nat v ≤ 8 ∧ examplePhi2Nat v ≤ 6 := by decide
    exact ⟨by decide, fun v hv ↦ exampleBifiltrationFn_le_nat_iff.mpr (hb v hv)⟩
  · change simplexBirthCoord exampleBifiltrationFn {pixA, pixB, pixD} _ =
      ![((8 : ℕ) : ℝ), ((6 : ℕ) : ℝ)]
    rw [simplexBirthCoord_example_eq_nat_iff]; decide

private lemma pair_mem_algo1_eight_six {u w : PixelGrid 2 2}
    (hd : ({u, w} : Finset (PixelGrid 2 2)) ∈ freudenthalFacesFinset 2 2 ∧
      (examplePhi1Nat u ≤ 8 ∧ examplePhi2Nat u ≤ 6) ∧
      (examplePhi1Nat w ≤ 8 ∧ examplePhi2Nat w ≤ 6)) :
    ({u, w} : Finset (PixelGrid 2 2)) ∈
      algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6] := by
  rw [mem_algo1LiteralSublevel_iff, algo1SquareBirthWeight_pair]
  exact ⟨hd.1, sup_le (exampleBifiltrationFn_le_nat_iff (p := 8) (q := 6) |>.mpr hd.2.1)
    (exampleBifiltrationFn_le_nat_iff (p := 8) (q := 6) |>.mpr hd.2.2)⟩

attribute [-instance] CategoryTheory.pi in
/-- At `(8, 6)`, `algo1LiteralSublevel` has `1`-dimensional first `ℤ/2ℤ`-homology. -/
theorem finrank_h1_algo1LiteralSublevel_eight_six :
    Module.finrank (ZMod 2)
      ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
        (algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6])) = 1 := by
  let L := algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6]
  let e_ab : L.Simplex 1 := ⟨{pixA, pixB}, pair_mem_algo1_eight_six (by decide), by decide⟩
  let e_ad : L.Simplex 1 := ⟨{pixA, pixD}, pair_mem_algo1_eight_six (by decide), by decide⟩
  let e_bd : L.Simplex 1 := ⟨{pixD, pixB}, pair_mem_algo1_eight_six (by decide), by decide⟩
  have hsq9 : ∀ i j : Fin 2, ¬ (exampleBifiltrationFn (i.castSucc, j.castSucc) ⊔
      exampleBifiltrationFn (i.succ, j.castSucc) ⊔ exampleBifiltrationFn (i.castSucc, j.succ) ⊔
      exampleBifiltrationFn (i.succ, j.succ) ≤ ![8, 6]) := fun i j hle ↦ by
    have hc : pixE = (i.castSucc, j.castSucc) ∨ pixE = (i.succ, j.castSucc) ∨
        pixE = (i.castSucc, j.succ) ∨ pixE = (i.succ, j.succ) := by
      fin_cases i <;> fin_cases j <;> decide
    have he9 : exampleBifiltrationFn pixE 1 ≤ 6 := by
      rcases hc with h | h | h | h <;> rw [h]
      · exact (le_sup_of_le_left (le_sup_of_le_left le_sup_left)).trans (hle 1)
      · exact (le_sup_of_le_left (le_sup_of_le_left le_sup_right)).trans (hle 1)
      · exact (le_sup_of_le_left le_sup_right).trans (hle 1)
      · exact le_sup_right.trans (hle 1)
    simp [exampleBifiltrationFn, examplePhi2, examplePhi2Nat] at he9; norm_num at he9
  have : IsEmpty (L.Simplex 2) := ⟨fun ⟨σ, hσ, hcard⟩ ↦ by
    rcases mem_algo1LiteralSublevel_iff.mp hσ with ⟨hσK, hw⟩
    rcases eq_triangle_of_card_eq_three (mem_freudenthalGridComplex_iff.mp hσK) hcard with
      ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [algo1SquareBirthWeight_lowerLeftTriangle] at hw; exact hsq9 i j hw
    · rw [algo1SquareBirthWeight_upperRightTriangle] at hw; exact hsq9 i j hw⟩
  refine finrank_zmodTwoHomology_one_eq_one_of_functional (Finsupp.lapply e_ab)
    (chainOfSimplices [e_ab, e_ad, e_bd])
    (zmodTwoBoundary_chainOfSimplices_eq_zero _
      [toMask {pixA, pixB}, toMask {pixA, pixD}, toMask {pixD, pixB}] rfl (by decide))
    (lapply_chainOfSimplices_cons _ _ (toMask {pixA, pixB})
      [toMask {pixA, pixD}, toMask {pixD, pixB}] rfl rfl (by decide))
    (fun y ↦ by rw [Subsingleton.elim y 0, map_zero, map_zero]) fun z hz hφz ↦ ?_
  have hLK : L ≤ freudenthalGridComplex 2 2 :=
    (freudenthalGridComplex 2 2).weightSublevel_le_self _ _
  have hL₀ : ZeroMask z [toMask {pixA, pixB}, toMask {pixC, pixE}, toMask {pixF, pixC},
      toMask {pixH, pixE}, toMask {pixH, pixF}, toMask {pixI, pixH}, toMask {pixI, pixF},
      toMask {pixG, pixE}, toMask {pixD, pixE}, toMask {pixB, pixE}, toMask {pixF, pixE}] :=
    fun e he ↦ by
      rcases List.mem_cons.mp he with hab | hrest
      · have he_eq : e = e_ab := Subtype.ext (toMask_injective hab)
        rw [he_eq]; exact hφz
      · exfalso
        have hbad := (by decide : ∀ m ∈ [toMask {pixC, pixE}, toMask {pixF, pixC},
            toMask {pixH, pixE}, toMask {pixH, pixF}, toMask {pixI, pixH}, toMask {pixI, pixF},
            toMask {pixG, pixE}, toMask {pixD, pixE}, toMask {pixB, pixE}, toMask {pixF, pixE}],
            maskHas pixE m = true ∨ maskHas pixF m = true ∨ maskHas pixI m = true)
          (toMask e.1) hrest
        have hle := (mem_digitalImageFiltration_obj_iff.mp
          (algo1LiteralSublevel_le_digitalImageFiltration 2 2 _ _ e.2.1)).2
        rcases hbad with h | h | h
        · have h9 := hle pixE ((maskHas_toMask_iff pixE e.1).mp h) 1
          simp [exampleBifiltrationFn, examplePhi2, examplePhi2Nat] at h9; norm_num at h9
        · have h9 := hle pixF ((maskHas_toMask_iff pixF e.1).mp h) 0
          simp [exampleBifiltrationFn, examplePhi1, examplePhi1Nat] at h9; norm_num at h9
        · have h7 := hle pixI ((maskHas_toMask_iff pixI e.1).mp h) 1
          simp [exampleBifiltrationFn, examplePhi2, examplePhi2Nat] at h7; norm_num at h7
  have hL₁ := leaf_zero hLK hz hL₀ pixC {pixC, pixB} (by decide)
  have hL₂ := leaf_zero hLK hz hL₁ pixH {pixH, pixG} (by decide)
  have hL₃ := leaf_zero hLK hz hL₂ pixG {pixG, pixD} (by decide)
  have hL₄ := leaf_zero hLK hz hL₃ pixA {pixA, pixD} (by decide)
  have hL₅ := leaf_zero hLK hz hL₄ pixD {pixD, pixB} (by decide)
  have hz0 : z = 0 := by
    ext e; exact hL₅ e ((by decide : ∀ m ∈ edgesMask22, m ∈ _) (toMask e.1)
      (mem_edgesMask22 (hLK e.2.1) e.2.2))
  exact hz0 ▸ Submodule.zero_mem _

attribute [-instance] CategoryTheory.pi in
/-- Complete `(8, 6)` counterexample comparing `digitalImageFiltration` (`H₁ = 0`) against
`algo1LiteralSublevel` (`dim H₁ = 1 ≠ 0`). -/
theorem algo1LiteralSublevel_h1_ne_digitalImageFiltration_eight_six :
    {pixA, pixB, pixD} ∈ (digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![8, 6] ∧
      {pixA, pixB, pixD} ∉ algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6] ∧
      {pixA, pixB} ∈ algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6] ∧
      {pixA, pixD} ∈ algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6] ∧
      {pixB, pixD} ∈ algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6] ∧
      Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
          ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![8, 6])) = 0 ∧
      Module.finrank (ZMod 2)
        ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
          (algo1LiteralSublevel 2 2 exampleBifiltrationFn ![8, 6])) = 1 := by
  refine ⟨finrank_h1_example_eight_six.1, ?_, pair_mem_algo1_eight_six (by decide),
    pair_mem_algo1_eight_six (by decide), pair_mem_algo1_eight_six (by decide),
    finrank_h1_example_eight_six.2.2, finrank_h1_algo1LiteralSublevel_eight_six⟩
  intro hmem
  have htri : ({pixA, pixB, pixD} : Finset (PixelGrid 2 2)) = lowerLeftTriangle 0 0 := by decide
  rw [mem_algo1LiteralSublevel_iff, htri, algo1SquareBirthWeight_lowerLeftTriangle] at hmem
  have h1 := le_sup_right.trans (hmem.2 1)
  simp [exampleBifiltrationFn, examplePhi2, examplePhi2Nat] at h1; norm_num at h1

attribute [-instance] CategoryTheory.pi in
/-- At `(9, 8)`, `(digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![9, 8]` has
`1`-dimensional first `ℤ/2ℤ`-homology, generated by the `1`-loop around central pixel `pixE`. -/
theorem finrank_h1_example_nine_eight :
    Module.finrank (ZMod 2)
      ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
        ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![9, 8])) = 1 := by
  rw [digitalImageFiltration_obj]
  let K := (freudenthalGridComplex 2 2).lowerStarSublevel exampleBifiltrationFn ![9, 8]
  have hp : ∀ {u w : PixelGrid 2 2},
      ({u, w} : Finset (PixelGrid 2 2)) ∈ freudenthalFacesFinset 2 2 ∧
      (examplePhi1Nat u ≤ 9 ∧ examplePhi2Nat u ≤ 8) ∧
      (examplePhi1Nat w ≤ 9 ∧ examplePhi2Nat w ≤ 8) → ({u, w} : Finset (PixelGrid 2 2)) ∈ K := by
    rintro u w ⟨hm, hu, hw⟩
    change {u, w} ∈ (freudenthalGridComplex 2 2).lowerStarSublevel
      exampleBifiltrationFn ![((9 : ℕ) : ℝ), ((8 : ℕ) : ℝ)]
    refine mem_lowerStarSublevel_iff.mpr ⟨hm, fun x hx ↦ exampleBifiltrationFn_le_nat_iff.mpr ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxw
    · exact hu
    · rw [Finset.mem_singleton.mp hxw]; exact hw
  let e_bc : K.Simplex 1 := ⟨{pixC, pixB}, hp (by decide), by decide⟩
  let e_cf : K.Simplex 1 := ⟨{pixF, pixC}, hp (by decide), by decide⟩
  let e_fh : K.Simplex 1 := ⟨{pixH, pixF}, hp (by decide), by decide⟩
  let e_gh : K.Simplex 1 := ⟨{pixH, pixG}, hp (by decide), by decide⟩
  let e_dg : K.Simplex 1 := ⟨{pixG, pixD}, hp (by decide), by decide⟩
  let e_bd : K.Simplex 1 := ⟨{pixD, pixB}, hp (by decide), by decide⟩
  have hnot_e : ∀ σ ∈ K, pixE ∉ σ := fun σ hσ he ↦ by
    have h9 := (mem_lowerStarSublevel_iff.mp hσ).2 pixE he 1
    simp [exampleBifiltrationFn, examplePhi2, examplePhi2Nat] at h9; norm_num at h9
  have hKK : K ≤ freudenthalGridComplex 2 2 :=
    (freudenthalGridComplex 2 2).lowerStarSublevel_le_self _ _
  refine finrank_zmodTwoHomology_one_eq_one_of_functional (Finsupp.lapply e_bc)
    (chainOfSimplices [e_bc, e_cf, e_fh, e_gh, e_dg, e_bd])
    (zmodTwoBoundary_chainOfSimplices_eq_zero _
      [toMask {pixC, pixB}, toMask {pixF, pixC}, toMask {pixH, pixF},
       toMask {pixH, pixG}, toMask {pixG, pixD}, toMask {pixD, pixB}] rfl (by decide))
    (lapply_chainOfSimplices_cons _ _ (toMask {pixC, pixB})
      [toMask {pixF, pixC}, toMask {pixH, pixF}, toMask {pixH, pixG},
       toMask {pixG, pixD}, toMask {pixD, pixB}] rfl rfl (by decide))
    (fun y ↦ by
      induction y using Finsupp.induction with
      | zero => simp
      | single_add t c y' _ _ ih =>
        rw [map_add, map_add, ih, add_zero, zmodTwoBoundary_single, map_smul,
          Finsupp.lapply_apply]
        have hnotsub : ¬ e_bc.1 ⊆ t.1 := by
          rcases eq_triangle_of_card_eq_three (mem_freudenthalGridComplex_iff.mp (hKK t.2.1))
            t.2.2 with ⟨i, j, hteq⟩ | ⟨i, j, hteq⟩
          · have htri : pixE ∈ lowerLeftTriangle i j ∨
                ¬ ({pixC, pixB} : Finset (PixelGrid 2 2)) ⊆ lowerLeftTriangle i j := by
              fin_cases i <;> fin_cases j <;> decide
            exact (hteq.symm ▸ htri).resolve_left (hnot_e t.1 t.2.1)
          · have htri : pixE ∈ upperRightTriangle i j ∨
                ¬ ({pixC, pixB} : Finset (PixelGrid 2 2)) ⊆ upperRightTriangle i j := by
              fin_cases i <;> fin_cases j <;> decide
            exact (hteq.symm ▸ htri).resolve_left (hnot_e t.1 t.2.1)
        rw [zmodTwoBoundaryCell_apply_of_not_subset hnotsub, smul_zero]) fun z hz hφz ↦ ?_
  have hL₀ : ZeroMask z [toMask {pixC, pixB}, toMask {pixC, pixE}, toMask {pixH, pixE},
      toMask {pixG, pixE}, toMask {pixD, pixE}, toMask {pixB, pixE}, toMask {pixF, pixE}] :=
    fun e he ↦ by
      rcases List.mem_cons.mp he with hbc | hrest
      · have he_eq : e = e_bc := Subtype.ext (toMask_injective hbc)
        rw [he_eq]; exact hφz
      · exact (hnot_e e.1 e.2.1 ((maskHas_toMask_iff pixE e.1).mp
          ((by decide : ∀ m ∈ [toMask {pixC, pixE}, toMask {pixH, pixE}, toMask {pixG, pixE},
            toMask {pixD, pixE}, toMask {pixB, pixE}, toMask {pixF, pixE}],
            maskHas pixE m = true) (toMask e.1) hrest))).elim
  obtain ⟨z₁, hz₁, hr₁, hL₁⟩ := peel_ear hKK lowerStar_flag hz hL₀ pixA pixB pixD (by decide)
  obtain ⟨z₂, hz₂, hr₂, hL₂⟩ := peel_ear hKK lowerStar_flag hz₁ hL₁ pixI pixH pixF (by decide)
  have hL₃ := leaf_zero hKK hz₂ hL₂ pixC {pixF, pixC} (by decide)
  have hL₄ := leaf_zero hKK hz₂ hL₃ pixF {pixH, pixF} (by decide)
  have hL₅ := leaf_zero hKK hz₂ hL₄ pixH {pixH, pixG} (by decide)
  have hL₆ := leaf_zero hKK hz₂ hL₅ pixG {pixG, pixD} (by decide)
  have hL₇ := leaf_zero hKK hz₂ hL₆ pixD {pixD, pixB} (by decide)
  have hz₂_zero : z₂ = 0 := by
    ext e; exact hL₇ e ((by decide : ∀ m ∈ edgesMask22, m ∈ _) (toMask e.1)
      (mem_edgesMask22 (hKK e.2.1) e.2.2))
  exact hr₁ (hr₂ (hz₂_zero ▸ Submodule.zero_mem _))

attribute [-instance] CategoryTheory.pi in
/-- At `(9, 9)`, the full complex `freudenthalGridComplex 2 2` is reached and `H₁(-; ℤ/2ℤ)`
vanishes, killing the `(9, 8)` `1`-cycle. -/
theorem finrank_h1_example_nine_nine :
    Module.finrank (ZMod 2)
      ((zmodTwoHomologyFunctor (PixelGrid 2 2) 1).obj
        ((digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![9, 9])) = 0 := by
  have heq : (digitalImageFiltration 2 2 exampleBifiltrationFn).obj ![9, 9] =
      freudenthalGridComplex 2 2 := by
    have hb : ∀ v : PixelGrid 2 2, examplePhi1Nat v ≤ 9 ∧ examplePhi2Nat v ≤ 9 := by decide
    ext σ
    change σ ∈ (digitalImageFiltration 2 2 exampleBifiltrationFn).obj
      ![((9 : ℕ) : ℝ), ((9 : ℕ) : ℝ)] ↔ σ ∈ freudenthalGridComplex 2 2
    rw [mem_digitalImageFiltration_obj_iff]
    exact ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, fun v _ ↦ exampleBifiltrationFn_le_nat_iff.mpr (hb v)⟩⟩
  rw [heq]; let K := freudenthalGridComplex 2 2
  refine finrank_zmodTwoHomology_one_eq_zero_of_ker_le (K := K) fun z hz ↦ ?_
  have hL₀ : ZeroMask z [] := fun _ h ↦ (List.not_mem_nil h).elim
  obtain ⟨z₁, hz₁, hr₁, hL₁⟩ :=
    peel_ear (K := K) le_rfl (fun _ _ _ h _ _ ↦ h) hz hL₀ pixI pixH pixF (by decide)
  let t_efh : K.Simplex 2 := ⟨{pixE, pixF, pixH}, by decide, by decide⟩
  let e_hf : K.Simplex 1 := ⟨{pixH, pixF}, by decide, by decide⟩
  let z₂ : K.ZModTwoChain 1 := z₁ + z₁ e_hf • K.zmodTwoBoundary 1 (Finsupp.single t_efh 1)
  have hz₂ : K.zmodTwoBoundary 0 z₂ = 0 := by
    rw [map_add, map_smul, hz₁, zero_add]
    have hcomp : K.zmodTwoBoundary 0 (K.zmodTwoBoundary 1 (Finsupp.single t_efh 1)) = 0 := by
      change (K.zmodTwoBoundary 0).comp (K.zmodTwoBoundary 1) (Finsupp.single t_efh 1) = 0
      rw [K.zmodTwoBoundary_comp_zmodTwoBoundary 0, LinearMap.zero_apply]
    rw [hcomp, smul_zero]
  have hr₂ : z₂ ∈ LinearMap.range (K.zmodTwoBoundary 1) →
      z₁ ∈ LinearMap.range (K.zmodTwoBoundary 1) := fun h ↦ by
    simpa [z₂, add_sub_cancel_right] using Submodule.sub_mem _ h
      ⟨z₁ e_hf • Finsupp.single t_efh 1, map_smul _ _ _⟩
  have hL₂ : ZeroMask z₂ [toMask {pixH, pixF}, toMask {pixI, pixF}] := fun e he ↦ by
    rcases List.mem_cons.mp he with hhf | hrest
    · have : e = e_hf := Subtype.ext (toMask_injective hhf); subst this
      have hsub : e_hf.1 ⊆ t_efh.1 := by decide
      simp only [z₂, Finsupp.add_apply, Finsupp.smul_apply, zmodTwoBoundary_single, one_smul,
        zmodTwoBoundaryCell_apply_of_subset hsub, smul_eq_mul, mul_one]
      exact (by decide : ∀ c : ZMod 2, c + c = 0) (z₁ e_hf)
    · have hif : e.1 = {pixI, pixF} := toMask_injective (by simpa using hrest)
      have hnotsub : ¬ e.1 ⊆ t_efh.1 := by rw [hif]; decide
      simp [z₂, hL₁ e (by simp [hif]), zmodTwoBoundaryCell_apply_of_not_subset hnotsub]
  obtain ⟨z₃, hz₃, hr₃, hL₃⟩ :=
    peel_ear (K := K) le_rfl (fun _ _ _ h _ _ ↦ h) hz₂ hL₂ pixF pixC pixE (by decide)
  exact hr₁ (hr₂ (hr₃ (mem_range_of_no_pixF_support le_rfl (fun _ _ _ h _ _ ↦ h) hz₃ hL₃)))

end Papers.arxiv_2401_04332
