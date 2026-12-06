module

/-
Source paper attribution (adapted work):
- Source: Karim Adiprasito and Zuzana Patáková, "A higher-dimensional version of Fáry's Theorem",
  arXiv:2404.12265v3, https://arxiv.org/abs/2404.12265v3; published in Bulletin of the London
  Mathematical Society (2025), https://doi.org/10.1112/blms.70036.
- Copyright: Copyright © 2024 Karim Adiprasito, Zuzana Patáková (retained under CC BY 4.0).
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  paper above. Nothing in this adaptation implies endorsement by the original authors, journal, or
  licensor.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.PLTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.PL.Boundary
public import TauCeti.Geometry.Manifold.Instances.HalfSpace

import Papers.arxiv_2404_12265.Subdivisions
import TauCeti.Geometry.Manifold.ModelWithCorners.Polyhedron

/-!
# Higher-Dimensional Fáry's Theorem, Zeeman's Lemma, and Bing's Lemma

This module formalizes the main theorems and PL-topological lemmas of Karim Adiprasito and Zuzana
Patáková, *"A higher-dimensional version of Fáry's Theorem"*, `arXiv:2404.12265v3`:

1. **Classical Fáry's Theorem** (`fary_planar_straight_line`, Theorem 1, `triangulations.tex`,
   lines 727--729): every finite simple planar graph (`IsTopologicallyPlanar`) admits a
   crossing-free straight-line drawing in the plane (`IsStraightLinePlanar`). Proved under standard
   Lean axioms via `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`.
2. **Kind-of Fáry's Theorem** (`fary_higher_dimensional`, `fary_higher_dimensional_boundaryless`,
   and `fary_higher_dimensional_halfSpace`, Theorem 2, `triangulations.tex`, lines 741--744 &
   proof on lines 846--860): given a finite simplicial complex `X` and a piecewise-linear embedding
   `φ : |X| → M` into a compact Hausdorff PL `d`-manifold `M` (covering boundaryless Euclidean
   models, half-space models with boundary, and arbitrary polyhedral-range models `I`), there
   exists a finite PL triangulation `M'` of `M` that contains `X` (on the left summand
   `X.map Sum.inl`) as a strongly induced subcomplex (and in particular as a subcomplex).
3. **Zeeman's Triangulation Extension Lemma** (`zeeman_subdivision_extension` and
   `zeeman_subdivision_extension_boundaryless`, Lemma 5, `triangulations.tex`, lines 766--768):
   every simplexwise linear embedding of a finite simplicial complex `X` into a compact Hausdorff
   PL `d`-manifold `M` extends to a finite PL triangulation of `M` containing a finite subcomplex
   `X'` that is PL-homeomorphic to `X` (`PLHomeomorphic X' X`, the abstract-complex counterpart of
   "some subdivision of `X`").
4. **Bing's Triangulation Lemma in Arbitrary Dimension** (`bing_triangulation_extension` and
   `bing_triangulation_extension_boundaryless`, Lemma 4, `triangulations.tex`, lines 759--761):
   deduced in every dimension `d` as an immediate corollary of `fary_higher_dimensional` since
   every simplexwise linear embedding is a piecewise-linear embedding
   (`IsSimplexwiseLinearEmbedding.isPLEmbedding`), inheriting the PaperLib megatheorem dependency
   of `fary_higher_dimensional`.
5. **Non-Degenerate Intended-Domain Witnesses** (`standardSimplexBoundary_isPLTriangulation` and
   `fary_higher_dimensional_sphere_witness`): verifies under standard Lean axioms that for every
   dimension `d ≥ 1`, the standard `(d + 1)`-simplex boundary `standardSuccSimplexBoundary d`
   equipped with `simplexBoundaryPLChartedSpace d` is a genuine compact Hausdorff PL `d`-manifold
   triangulated by `simplexBoundary univ`, and any non-degenerate subcomplex (such as a `d`-simplex
   facet) satisfies **all** hypotheses of Theorem 2 simultaneously.

## Imported external pillar (`PaperLib` megatheorem)

The proof of Theorem 2 (and hence Lemma 4 and Lemma 5) relies on the single published PL-topology
megatheorem registered in `PaperLib.AlgebraicTopology.SimplicialComplex.PLTriangulation`:

- `PaperLib.PreAbstractSimplicialComplex.zeeman_triangulation_extension_subdivision` (Zeeman 1963,
  Ch. 1, Lemma 4; Rourke--Sanderson 1972, Theorems 2.11 and 2.25 — using a PL boundary collar when
  `d ≥ 1` to place all subdivided vertices of `X` in the interior of the triangulation).

In accordance with Zeeman's standing PL-manifold hypotheses for finite triangulations, `M`
carries `[T2Space M] [CompactSpace M]`. All remaining ingredients — simplexwise-linear subdivision
of PL embeddings (`exists_simplexwiseLinearEmbedding_subdivision`), the Alexander--Newman edge-move
theorem (`alexander_newman_edgeMoveEquivalent`), PL invariance under stellar, biased derived,
barycentric, and interior valid edge-contraction moves
(`IsPLTriangulation.stellarSubdivision`, `IsPLTriangulation.biasedDerivedSubdivision`,
`IsPLTriangulation.barycentricSubdivision`,
`plTriangulation_invariant_stellar_and_validEdgeContract`), all combinatorial reductions in the
paper's proof (Section 1.1--1.2, Lemmata 6--8), classical 2D Fáry's theorem, and the compact PL
`d`-sphere intended-domain witnesses — are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_12265.fary_planar_straight_line`: classical 2D Fáry's theorem (Theorem 1).
- `Papers.arxiv_2404_12265.zeeman_subdivision_extension`,
  `Papers.arxiv_2404_12265.zeeman_subdivision_extension_boundaryless`: Lemma 5.
- `Papers.arxiv_2404_12265.fary_higher_dimensional`,
  `Papers.arxiv_2404_12265.fary_higher_dimensional_boundaryless`,
  `Papers.arxiv_2404_12265.fary_higher_dimensional_halfSpace`: Theorem 2.
- `Papers.arxiv_2404_12265.bing_triangulation_extension`,
  `Papers.arxiv_2404_12265.bing_triangulation_extension_boundaryless`: Lemma 4.
- `Papers.arxiv_2404_12265.standardSimplexBoundary_isPLTriangulation`,
  `Papers.arxiv_2404_12265.fary_higher_dimensional_sphere_witness`: intended-domain
  joint-inhabitation witnesses on compact PL `d`-spheres (`d ≥ 1`).

## Source correspondence

- Theorem 1 (`triangulations.tex`, lines 727--729): `fary_planar_straight_line`.
- Theorem 2 (`triangulations.tex`, lines 741--744 & proof on lines 846--860):
  `fary_higher_dimensional`, `fary_higher_dimensional_boundaryless`,
  `fary_higher_dimensional_halfSpace`.
- Lemma 4 (`triangulations.tex`, lines 759--761): `bing_triangulation_extension`,
  `bing_triangulation_extension_boundaryless`.
- Lemma 5 (`triangulations.tex`, lines 766--768): `zeeman_subdivision_extension`,
  `zeeman_subdivision_extension_boundaryless`.
-/

@[expose] public section

open Finset Set Topology TauCeti AbstractSimplicialComplex PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex SimpleGraph
open scoped Manifold

namespace Papers.arxiv_2404_12265

/-! ### 1. Classical Two-Dimensional Fáry's Theorem (Theorem 1) -/

/-- **Fáry's Theorem** (Fáry 1948; Theorem 1, `triangulations.tex`, lines 727--729):
any finite simple planar graph (`IsTopologicallyPlanar`) can be drawn without crossings in the
plane (`ℂ`) so that every edge is a straight line segment (`IsStraightLinePlanar`). -/
theorem fary_planar_straight_line {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsStraightLinePlanar :=
  (isTopologicallyPlanar_iff_isStraightLinePlanar G).mp hG

/-! ### 2. Amalgamation and Derived-Subcomplex Transport Helpers -/

section Helpers

/-- Exact equality between the intrinsic barycentric subdivision of `Γ` (mapped along the face
inclusion `Face Γ ↪ Face Δ`) and `derivedSubcomplex Γ Δ`. -/
private lemma map_barycentricSubdivision_eq_derivedSubcomplex {ι : Type*} [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} (h : Γ ≤ Δ) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Γ).toPreAbstractSimplicialComplex.map
        (fun σ : TauCeti.SetLike.Face Γ ↦ (⟨σ.1, h σ.2⟩ : TauCeti.SetLike.Face Δ)) =
      derivedSubcomplex Γ Δ := by
  let incl : TauCeti.SetLike.Face Γ → TauCeti.SetLike.Face Δ := fun σ ↦ ⟨σ.1, h σ.2⟩
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_map_iff, mem_derivedSubcomplex_iff]
  constructor
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨hηne, hchain⟩ :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hη
    refine ⟨TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
      ⟨hηne.image _, fun a ha b hb ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact hchain x hx y hy
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hσ
      exact x.2
  · rintro ⟨hρΔ, hρΓ⟩
    obtain ⟨hρne, hchain⟩ :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hρΔ
    let η : Finset (TauCeti.SetLike.Face Γ) :=
      ρ.attach.image fun σ ↦ ⟨σ.1.1, hρΓ σ.1 σ.2⟩
    refine ⟨η, ?_, ?_⟩
    · change η ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Γ
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨hρne.attach.image _, fun a ha b hb ↦ ?_⟩
      obtain ⟨sa, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨sb, _, rfl⟩ := Finset.mem_image.mp hb
      exact hchain sa.1 sa.2 sb.1 sb.2
    · rw [Finset.image_image]
      have hfn : (incl ∘ fun σ : {x // x ∈ ρ} ↦ (⟨σ.1.1, hρΓ σ.1 σ.2⟩ : TauCeti.SetLike.Face Γ)) =
          Subtype.val := funext fun σ ↦ Subtype.ext rfl
      rw [hfn, Finset.attach_image_val]

/-- Given two injective vertex embeddings `f : γ ↪ ω` and `j : γ ↪ α` of a common vertex type `γ`,
there is an injective pushout embedding `e : ω ↪ α ⊕ ω` satisfying `e (f x) = Sum.inl (j x)` for
every `x : γ`. -/
private lemma exists_amalgamated_embedding {γ ω α : Type*}
    (f : γ ↪ ω) (j : γ ↪ α) :
    ∃ e : ω ↪ α ⊕ ω, ∀ x : γ, e (f x) = Sum.inl (j x) := by
  classical
  let toFun : ω → α ⊕ ω := fun w ↦
    if h : ∃ x : γ, f x = w then Sum.inl (j h.choose) else Sum.inr w
  have hinj : Function.Injective toFun := fun w₁ w₂ heq ↦ by
    by_cases h₁ : ∃ x : γ, f x = w₁ <;> by_cases h₂ : ∃ x : γ, f x = w₂
    · simp only [toFun, h₁, h₂, ↓reduceDIte, Sum.inl.injEq] at heq
      have hx : h₁.choose = h₂.choose := j.injective heq
      rw [← h₁.choose_spec, ← h₂.choose_spec, hx]
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      exact absurd heq Sum.inl_ne_inr
    · simp only [toFun, h₁, h₂, ↓reduceDIte] at heq
      exact absurd heq Sum.inr_ne_inl
    · simp only [toFun, h₁, h₂, ↓reduceDIte, Sum.inr.injEq] at heq
      exact heq
  refine ⟨⟨toFun, hinj⟩, fun x ↦ ?_⟩
  have hx : ∃ y : γ, f y = f x := ⟨x, rfl⟩
  change toFun (f x) = Sum.inl (j x)
  simp only [toFun, hx, ↓reduceDIte, Sum.inl.injEq]
  exact congrArg j (f.injective hx.choose_spec)

end Helpers

/-! ### 3. Zeeman's Lemma (Lemma 5), Main Theorem (Theorem 2), and Bing's Lemma (Lemma 4) -/

section MainResults

universe u v

/-- **Zeeman's Triangulation Extension Lemma** (Zeeman 1963, Chapter 1, Lemma 4; Lemma 5,
`triangulations.tex`, lines 766--768):
given a finite simplicial complex `X` and a simplexwise linear embedding `φ : |X| → M` into a
compact Hausdorff PL `d`-manifold `M` (modelled on any polyhedral-range model `I`, covering
manifolds both without and with boundary), there exists a finite PL triangulation `M'` of `M` that
contains a subcomplex `X'` PL-homeomorphic to `X` (`PLHomeomorphic X' X`, the abstract-complex
counterpart of "some subdivision of `X`" provided by
`PaperLib.PreAbstractSimplicialComplex.zeeman_triangulation_extension_subdivision`). -/
theorem zeeman_subdivision_extension
    {ι : Type u} {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' X' : PreAbstractSimplicialComplex κ),
      M'.faces.Finite ∧ IsPLTriangulation M' I d M ∧ X' ≤ M' ∧ PLHomeomorphic X' X := by
  classical
  obtain ⟨κ, hdec, M', X', hfin, hPL, hle, hhomeo, _⟩ :=
    zeeman_triangulation_extension_subdivision hXfin hI hφ
  exact ⟨κ, hdec, M', X', hfin, hPL, hle, hhomeo⟩

/-- **Zeeman's Triangulation Extension Lemma (boundaryless PL `d`-manifolds)** (Lemma 5):
specialization of `zeeman_subdivision_extension` to any boundaryless model `[I.Boundaryless]`
(such as `𝓘(ℝ, Fin d → ℝ)` or `𝓘(ℝ, EuclideanSpace ℝ (Fin d))`), discharging polyhedrality of
`range I` automatically via `ModelWithCorners.isConvexPolyhedron_range`. -/
theorem zeeman_subdivision_extension_boundaryless
    {ι : Type u} {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' X' : PreAbstractSimplicialComplex κ),
      M'.faces.Finite ∧ IsPLTriangulation M' I d M ∧ X' ≤ M' ∧ PLHomeomorphic X' X :=
  zeeman_subdivision_extension hXfin (ModelWithCorners.isConvexPolyhedron_range I) hφ

/-- **Kind-of Fáry's Theorem — Higher-Dimensional Fáry's Theorem** (Adiprasito--Patáková 2024,
Theorem 2, `triangulations.tex`, lines 741--744 & proof on lines 846--860):

Let `X` be a finite simplicial complex on vertex type `ι`, let `M` be a compact Hausdorff PL
`d`-manifold modelled on a polyhedral-range model `I` (covering both boundaryless PL manifolds and
PL manifolds with boundary), and let `φ : |X| → M` be a piecewise-linear embedding
(`IsPLEmbedding X I d φ`). Then there exist an auxiliary vertex type `κ` and a finite PL
triangulation `M'` of `M` on `ι ⊕ κ` such that `X` (embedded on the left summand as
`X.map Sum.inl`) is a strongly induced subcomplex — and in particular a subcomplex — of `M'`. -/
theorem fary_higher_dimensional
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsPLEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' : PreAbstractSimplicialComplex (ι ⊕ κ)),
      M'.faces.Finite ∧
      IsPLTriangulation M' I d M ∧
      X.map (Sum.inl : ι → ι ⊕ κ) ≤ M' ∧
      IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ κ)) M' := by
  classical
  -- Step 1: Subdivide `(X, φ)` to obtain a finite complex `X₁` with `PLHomeomorphic X₁ X` and a
  -- simplexwise linear embedding `φ₁ : |X₁| → M`.
  obtain ⟨κ₁, hdec₁, X₁, φ₁, hX₁fin, hPL₁, hφ₁⟩ :=
    exists_simplexwiseLinearEmbedding_subdivision hXfin hφ
  -- Step 2: Apply Zeeman's Lemma (Lemma 5) with boundary-collar interior placement
  -- to extend `(X₁, φ₁)` to a finite PL triangulation `M̃` containing `X̃ ≤ M̃` of interior
  -- vertices with `PLHomeomorphic X̃ X₁`.
  obtain ⟨κ₂, hdec₂, Mtilde, Xtilde, hMtildefin, hMtildePL, hXtilde_le, hPL₂, hXtilde_int⟩ :=
    zeeman_triangulation_extension_subdivision hX₁fin hI hφ₁
  have hXtildefin : Xtilde.faces.Finite := hMtildefin.subset hXtilde_le
  -- Step 3: Form the derived (barycentric) subdivisions `D X̃ ⊆ D M̃` (`derivedSubcomplex`).
  -- By Section 1.1, `D X̃` is an induced subcomplex of `D M̃`, and `D M̃` is a finite PL
  -- triangulation of `M`.
  let DM := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    Mtilde).toPreAbstractSimplicialComplex
  let DX := derivedSubcomplex Xtilde Mtilde
  obtain ⟨hDMfin, hDMPL⟩ := hMtildePL.barycentricSubdivision hMtildefin
  have hDX_ind : IsInduced DX DM := (derived_subcomplex_isInduced Xtilde Mtilde).1
  -- Step 4: Form the biased derived subdivision `sd M̃ = biasedDerivedSubdivision (D X̃) (D M̃)`.
  -- By Lemma 6, `(D X̃).map Sum.inl` is strongly induced in `sd M̃`.
  let α := TauCeti.SetLike.Face Mtilde ⊕ Finset (TauCeti.SetLike.Face Mtilde)
  let sdM : PreAbstractSimplicialComplex α := biasedDerivedSubdivision DX DM
  obtain ⟨hsdMfin, hsdMPL⟩ := hDMPL.biasedDerivedSubdivision hDX_ind.1 hDMfin
  have hSI_DX : IsStronglyInduced (DX.map (Sum.inl : _ → α)) sdM :=
    biasedDerivedSubdivision_isStronglyInduced hDX_ind
  -- Identify `DX.map Sum.inl` with `(barycentricSubdivision X̃).map j` via the face injection.
  let BX := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    Xtilde).toPreAbstractSimplicialComplex
  let j : TauCeti.SetLike.Face Xtilde ↪ α :=
    ⟨fun σ ↦ Sum.inl ⟨σ.1, hXtilde_le σ.2⟩,
      fun a b hab ↦ Subtype.ext (Subtype.mk.inj (Sum.inl.inj hab))⟩
  have hBX_map_j : BX.map j = DX.map (Sum.inl : _ → α) := by
    have hcomp : (j : TauCeti.SetLike.Face Xtilde → α) =
        (Sum.inl : TauCeti.SetLike.Face Mtilde → α) ∘
          fun σ : TauCeti.SetLike.Face Xtilde ↦
            (⟨σ.1, hXtilde_le σ.2⟩ : TauCeti.SetLike.Face Mtilde) :=
      rfl
    rw [hcomp, ← PreAbstractSimplicialComplex.map_map,
      map_barycentricSubdivision_eq_derivedSubcomplex hXtilde_le]
  -- `BX` is finite and PL-homeomorphic to `X` (`BX ≃_PL X̃ ≃_PL X₁ ≃_PL X`).
  have hBXfin : BX.faces.Finite := by
    refine (finite_faces_map_iff_of_injective j j.injective).mp ?_
    rw [hBX_map_j]
    exact hsdMfin.subset hSI_DX.1
  have hBX_PL_X : PLHomeomorphic BX X :=
    ((plHomeomorphic_barycentricSubdivision hXtildefin).symm.trans hPL₂).trans hPL₁
  -- Step 5: By Alexander--Newman, `BX` and `X` are related by a finite sequence of elementary
  -- edge subdivisions and valid edge contractions on a common vertex type `ω`.
  obtain ⟨ω, hdecω, f, g, hreach⟩ :=
    alexander_newman_edgeMoveEquivalent hBXfin hXfin hBX_PL_X
  -- Amalgamate `ω` and `α` into `α ⊕ ω` so `(BX.map f).map f₀ = (BX.map j).map Sum.inl`.
  obtain ⟨f₀, hf₀_eq⟩ := exists_amalgamated_embedding f j
  let eα : α ↪ α ⊕ ω := ⟨Sum.inl, Sum.inl_injective⟩
  let Δ₀ : PreAbstractSimplicialComplex (α ⊕ ω) := sdM.map eα
  have hΔ₀fin : Δ₀.faces.Finite :=
    (finite_faces_map_iff_of_injective eα eα.injective).mpr hsdMfin
  have hΔ₀PL : IsPLTriangulation Δ₀ I d M := hsdMPL.map_embedding eα
  have hmap_BX_eq : (BX.map f).map f₀ = (BX.map j).map eα := by
    rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map]
    congr 1
    funext σ
    exact hf₀_eq σ
  have hSI₀ : IsStronglyInduced ((BX.map f).map f₀) Δ₀ := by
    rw [hmap_BX_eq, hBX_map_j]
    exact hSI_DX.map eα.injective
  have hInt₀ : ∀ {n : ℕ}, d = n + 1 → ∀ ⦃x : ω⦄, ({x} : Finset ω) ∈ BX.map f →
      IsCombinatorialSphere (link Δ₀ {f₀ x}) n := by
    intro n hd x hx
    obtain ⟨ρ, -, hρeq⟩ := mem_map_iff.mp hx
    obtain ⟨σ, -, hfx⟩ := Finset.mem_image.mp (hρeq.symm ▸ mem_singleton_self x)
    obtain ⟨u, huσ⟩ := (Xtilde.isRelLowerSet_faces σ.2).1
    have hu_sph : IsCombinatorialSphere (link Mtilde {u}) n :=
      hXtilde_int hd (singleton_mem_of_mem σ.2 huσ)
    let σM : TauCeti.SetLike.Face Mtilde := ⟨σ.1, hXtilde_le σ.2⟩
    have hDM_sph : IsCombinatorialSphere (link DM {σM}) n :=
      IsCombinatorialSphere.link_barycentricSubdivision hMtildefin σM huσ hu_sph
    have hσM_DX : ({σM} : Finset (TauCeti.SetLike.Face Mtilde)) ∈ DX :=
      ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision Mtilde).singleton_mem σM,
        fun τ hτ ↦ (mem_singleton.mp hτ) ▸ σ.2⟩
    have hsdM_sph : IsCombinatorialSphere (link sdM {j σ}) n :=
      hDM_sph.link_biasedDerivedSubdivision hDX_ind.1 hDMfin hσM_DX
    have hf₀_eq_ej : f₀ x = eα (j σ) := by
      rw [← hfx]
      exact hf₀_eq σ
    have hlink_eq : link Δ₀ {eα (j σ)} = (link sdM {j σ}).map eα := by
      simpa only [Finset.image_singleton] using
        (map_link (K := sdM) (σ := {j σ}) eα eα.injective).symm
    rw [hf₀_eq_ej, hlink_eq]
    exact hsdM_sph.map eα eα.injective
  -- Step 6: Extend all Alexander--Newman edge moves from `BX.map f ⇝ X.map g` to the ambient PL
  -- triangulation via Lemmata 7 and 8
  -- (`edgeMoveReachable_extends_stronglyInduced_plTriangulation`).
  obtain ⟨β, hdecβ, f₁, Δ₁, hΔ₁fin, hΔ₁PL, hSI₁, _⟩ :=
    edgeMoveReachable_extends_stronglyInduced_plTriangulation hreach f₀ hΔ₀fin hSI₀ hI hΔ₀PL hInt₀
  -- Step 7: Re-index `β` into `ι ⊕ β` so `X` sits literally on `Sum.inl : ι → ι ⊕ β`.
  let h_emb : ι ↪ β := g.trans f₁
  obtain ⟨e_final, he_final⟩ :=
    exists_amalgamated_embedding h_emb (Function.Embedding.refl ι)
  let M' : PreAbstractSimplicialComplex (ι ⊕ β) := Δ₁.map e_final
  have hM'fin : M'.faces.Finite :=
    (finite_faces_map_iff_of_injective e_final e_final.injective).mpr hΔ₁fin
  have hM'PL : IsPLTriangulation M' I d M := hΔ₁PL.map_embedding e_final
  have hX_map_eq : ((X.map g).map f₁).map e_final = X.map (Sum.inl : ι → ι ⊕ β) := by
    rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map]
    congr 1
    funext i
    exact he_final i
  have hSI_final : IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ β)) M' := by
    rw [← hX_map_eq]
    exact hSI₁.map e_final.injective
  exact ⟨β, inferInstance, M', hM'fin, hM'PL, hSI_final.1, hSI_final⟩

/-- **Kind-of Fáry's Theorem for boundaryless PL `d`-manifolds** (Theorem 2):
for any boundaryless model `[I.Boundaryless]` (in particular `𝓘(ℝ, Fin d → ℝ)` or
`𝓘(ℝ, EuclideanSpace ℝ (Fin d))`), every PL embedding of a finite simplicial complex `X` into a
compact Hausdorff PL `d`-manifold `M` yields a finite PL triangulation of `M` containing `X`
(`X.map Sum.inl`) as a strongly induced subcomplex, with zero auxiliary model hypotheses. -/
theorem fary_higher_dimensional_boundaryless
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsPLEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' : PreAbstractSimplicialComplex (ι ⊕ κ)),
      M'.faces.Finite ∧
      IsPLTriangulation M' I d M ∧
      X.map (Sum.inl : ι → ι ⊕ κ) ≤ M' ∧
      IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ κ)) M' :=
  fary_higher_dimensional hXfin (ModelWithCorners.isConvexPolyhedron_range I) hφ

/-- **Kind-of Fáry's Theorem for PL `d`-manifolds with boundary** (Theorem 2):
specialization to `modelWithCornersHalfSpace E₀`, discharging polyhedrality of the half-space model
automatically via `TauCeti.isConvexPolyhedron_range_modelWithCornersHalfSpace`. -/
theorem fary_higher_dimensional_halfSpace
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace {q : E₀ × ℝ | 0 ≤ q.2} M]
    [HasGroupoid M (PLGroupoid (modelWithCornersHalfSpace E₀))]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsPLEmbedding X (modelWithCornersHalfSpace E₀) d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' : PreAbstractSimplicialComplex (ι ⊕ κ)),
      M'.faces.Finite ∧
      IsPLTriangulation M' (modelWithCornersHalfSpace E₀) d M ∧
      X.map (Sum.inl : ι → ι ⊕ κ) ≤ M' ∧
      IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ κ)) M' :=
  fary_higher_dimensional hXfin (isConvexPolyhedron_range_modelWithCornersHalfSpace E₀) hφ

/-- **Bing's Triangulation Lemma in Arbitrary Dimension** (Bing 1983, Section I.2 in dimension 3;
Lemma 4, `triangulations.tex`, lines 759--761):
given a finite simplicial complex `X` and a simplexwise linear embedding `φ : |X| → M` into a
compact Hausdorff PL `d`-manifold `M` (modelled on a polyhedral-range model `I`), there exists a
finite PL triangulation `M'` of `M` that contains `X` (`X.map Sum.inl`) as a subcomplex (and in
fact as a strongly induced subcomplex). Deduced in all dimensions `d` from
`fary_higher_dimensional` and `IsSimplexwiseLinearEmbedding.isPLEmbedding`, inheriting the
`PaperLib` megatheorem dependency of `fary_higher_dimensional`. -/
theorem bing_triangulation_extension
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (hI : IsConvexPolyhedron (range I))
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' : PreAbstractSimplicialComplex (ι ⊕ κ)),
      M'.faces.Finite ∧
      IsPLTriangulation M' I d M ∧
      X.map (Sum.inl : ι → ι ⊕ κ) ≤ M' ∧
      IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ κ)) M' :=
  fary_higher_dimensional hXfin hI hφ.isPLEmbedding

/-- **Bing's Triangulation Lemma for boundaryless PL `d`-manifolds** (Lemma 4):
boundaryless specialization of `bing_triangulation_extension`. -/
theorem bing_triangulation_extension_boundaryless
    {ι : Type u} [DecidableEq ι] {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {d : ℕ} {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [HasGroupoid M (PLGroupoid I)]
    {φ : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → M}
    (hφ : IsSimplexwiseLinearEmbedding X I d φ) :
    ∃ (κ : Type (max u v)) (_ : DecidableEq κ) (M' : PreAbstractSimplicialComplex (ι ⊕ κ)),
      M'.faces.Finite ∧
      IsPLTriangulation M' I d M ∧
      X.map (Sum.inl : ι → ι ⊕ κ) ≤ M' ∧
      IsStronglyInduced (X.map (Sum.inl : ι → ι ⊕ κ)) M' :=
  bing_triangulation_extension hXfin (ModelWithCorners.isConvexPolyhedron_range I) hφ

end MainResults

/-! ### 4. Intended-Domain Non-Vacuity Witnesses on Compact PL `d`-Spheres (`d ≥ 0`) -/

section NonVacuityWitnesses

/-- In every dimension `d : ℕ`, the boundary `simplexBoundary (Finset.univ : Finset (Fin (d + 2)))`
of the standard `(d + 1)`-simplex is a finite PL triangulation of the compact Hausdorff boundaryless
PL `d`-sphere `Realization (standardSuccSimplexBoundary d)` equipped with
`simplexBoundaryPLChartedSpace d` (proved under standard Lean axioms). -/
theorem standardSimplexBoundary_isPLTriangulation (d : ℕ) :
    let M := Realization (standardSuccSimplexBoundary d)
    let _ : ChartedSpace (Fin d → ℝ) M := simplexBoundaryPLChartedSpace d
    (simplexBoundary (Finset.univ : Finset (Fin (d + 2)))).faces.Finite ∧
    T2Space M ∧
    CompactSpace M ∧
    HasGroupoid M (PLGroupoid 𝓘(ℝ, Fin d → ℝ)) ∧
    IsPLTriangulation (simplexBoundary (Finset.univ : Finset (Fin (d + 2))))
      𝓘(ℝ, Fin d → ℝ) d M := by
  dsimp only
  let K := standardSuccSimplexBoundary d
  let M := Realization K
  let _ : ChartedSpace (Fin d → ℝ) M := simplexBoundaryPLChartedSpace d
  have hgrp : HasGroupoid M (PLGroupoid 𝓘(ℝ, Fin d → ℝ)) :=
    realizationStandardSuccSimplexBoundary_hasGroupoid d
  have hfin : (simplexBoundary (Finset.univ : Finset (Fin (d + 2)))).faces.Finite :=
    finite_faces_simplexBoundary _
  have hcomb : (simplexBoundary (Finset.univ : Finset (Fin (d + 2)))).IsCombinatorialManifold d :=
    isCombinatorialManifold_simplexBoundary (by simp)
  -- Homeomorphism between the weak polyhedron of `∂Δ^{d+1}` and `M`.
  let hK_top : K ≤ (⊤ : AbstractSimplicialComplex (Fin (d + 2))) := OrderTop.le_top K
  have hrange : ∀ x : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))),
      x ∈ range (realizationMap hK_top) ↔
        x.1.support ∈ simplexBoundary (Finset.univ : Finset (Fin (d + 2))) := fun x ↦ by
    rw [mem_range_realizationMap, ← standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    rfl
  let e_range := (isClosedEmbedding_realizationMap hK_top).isEmbedding.toHomeomorph
  let e_sub : {x : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) //
      x.1.support ∈ simplexBoundary (Finset.univ : Finset (Fin (d + 2)))} ≃ₜ
      range (realizationMap hK_top) :=
    { toFun := fun x ↦ ⟨x.1, (hrange x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, (hrange y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e : {x : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) //
      x.1.support ∈ simplexBoundary (Finset.univ : Finset (Fin (d + 2)))} ≃ₜ M :=
    e_sub.trans e_range.symm
  have he_val : ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) //
      y.1.support ∈ simplexBoundary (Finset.univ : Finset (Fin (d + 2)))},
      ((e y).1 : Fin (d + 2) → ℝ) = (y.1.1 : Fin (d + 2) → ℝ) := fun y ↦ by
    have h1 : (realizationMap hK_top (e y)).1 = y.1.1 := by
      have := e_range.apply_symm_apply ⟨y.1, (hrange y.1).mpr y.2⟩
      exact congrArg (fun z ↦ z.1.1) this
    have h2 : (realizationMap hK_top (e y)).1 = (e y).1 := realizationMap_val hK_top (e y)
    exact congrArg DFunLike.coe (h2.symm.trans h1)
  refine ⟨hfin, inferInstance, inferInstance, hgrp,
    ⟨inferInstance, hgrp, Module.finrank_fin_fun ℝ, hcomb, e, fun x ↦ ?_⟩⟩
  -- For `x`, `chartAt` is one of the affine barycentric vertex charts `simplexBoundaryPLChart d v`.
  have hmem_atlas : chartAt (Fin d → ℝ) (e x) ∈ atlas (Fin d → ℝ) M := chart_mem_atlas _ (e x)
  rw [simplexBoundaryPLChartedSpace_atlas] at hmem_atlas
  obtain ⟨v, hv_eq⟩ := hmem_atlas
  -- Preimage of `(chartAt (e x)).source` under `e` is open in the weak polyhedron, hence comes from
  -- an open set `U ⊆ (Fin (d + 2) → ℝ)` because `y ↦ (y.1.1 : Fin (d + 2) → ℝ)` is a topological
  -- embedding on the finite complex `⊤`.
  have hemb_coords : Topology.IsEmbedding
      (fun y : {y : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) //
        y.1.support ∈ simplexBoundary (Finset.univ : Finset (Fin (d + 2)))} ↦
          (y.1.1 : Fin (d + 2) → ℝ)) := by
    have htop_emb := (realizationTopHomeomorphStdSimplex (ι := Fin (d + 2))).isEmbedding
    have hval_emb : Topology.IsEmbedding
        (fun z : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) ↦
          (z.1 : Fin (d + 2) → ℝ)) := by
      have hstd := Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 2))
      have hcomp : (fun z : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) ↦
          (z.1 : Fin (d + 2) → ℝ)) =
          ((⇑) ∘ Convexity.StdSimplex.weights) ∘
            realizationTopHomeomorphStdSimplex (ι := Fin (d + 2)) := by
        funext z i
        exact (realizationTopHomeomorphStdSimplex_apply z i).symm
      rw [hcomp]
      exact hstd.comp htop_emb
    exact hval_emb.comp Topology.IsEmbedding.subtypeVal
  have hopen_pre : IsOpen (e ⁻¹' (chartAt (Fin d → ℝ) (e x)).source) :=
    (chartAt (Fin d → ℝ) (e x)).open_source.preimage e.continuous
  rw [hemb_coords.isOpen_iff] at hopen_pre
  obtain ⟨U, hUopen, hUeq⟩ := hopen_pre
  have hxU : (x.1.1 : Fin (d + 2) → ℝ) ∈ U := by
    have hx_src : x ∈ e ⁻¹' (chartAt (Fin d → ℝ) (e x)).source := mem_chart_source _ (e x)
    rw [← hUeq] at hx_src
    exact hx_src
  let A : (Fin (d + 2) → ℝ) →ᴬ[ℝ] (Fin d → ℝ) :=
    (coordinateSimplexBoundaryChartProjection v).comp
      (simplexBoundaryCoordinateMap d).toContinuousAffineMap
  refine ⟨U, hUopen, hxU, A, isPLOn_continuousAffineMap A _, fun y hyU ↦ ?_⟩
  have hy_src : e y ∈ (chartAt (Fin d → ℝ) (e x)).source := by
    change y ∈ e ⁻¹' (chartAt (Fin d → ℝ) (e x)).source
    rw [← hUeq]
    exact hyU
  refine ⟨hy_src, ?_⟩
  change A (y.1.1 : Fin (d + 2) → ℝ) = chartAt (Fin d → ℝ) (e x) (e y)
  rw [← hv_eq, simplexBoundaryPLChart_apply]
  change coordinateSimplexBoundaryChartProjection v
      (simplexBoundaryCoordinateMap d (y.1.1 : Fin (d + 2) → ℝ)) =
    coordinateSimplexBoundaryChartProjection v
      (simplexBoundaryCoordinateMap d ((e y).1 : Fin (d + 2) → ℝ))
  rw [he_val y]

/-- **Joint intended-domain non-vacuity witness for Theorem 2**
(`fary_higher_dimensional_boundaryless`) in every positive dimension `d ≥ 1`: on the compact PL
`d`-sphere `M = Realization (standardSuccSimplexBoundary d)`, the `d`-simplex facet `X` obtained by
deleting the last vertex `Fin.last (d + 1)` is a non-degenerate finite `d`-dimensional simplicial
complex that admits a genuine PL embedding `φ : |X| → M` satisfying **all** hypotheses of
`fary_higher_dimensional_boundaryless` simultaneously (proved under standard Lean axioms). -/
theorem fary_higher_dimensional_sphere_witness (d : ℕ) (hd : 1 ≤ d) :
    let M := Realization (standardSuccSimplexBoundary d)
    let _ : ChartedSpace (Fin d → ℝ) M := simplexBoundaryPLChartedSpace d
    let X : PreAbstractSimplicialComplex (Fin (d + 2)) :=
      simplex (Finset.univ.erase (Fin.last (d + 1)))
    1 ≤ d ∧
    X ≠ ⊥ ∧
    X.faces.Finite ∧
    T2Space M ∧
    CompactSpace M ∧
    HasGroupoid M (PLGroupoid 𝓘(ℝ, Fin d → ℝ)) ∧
    ∃ φ : {x : Realization (⊤ : AbstractSimplicialComplex (Fin (d + 2))) //
        x.1.support ∈ X} → M,
      IsPLEmbedding X 𝓘(ℝ, Fin d → ℝ) d φ := by
  dsimp only
  let M := Realization (standardSuccSimplexBoundary d)
  let _ : ChartedSpace (Fin d → ℝ) M := simplexBoundaryPLChartedSpace d
  let V : Finset (Fin (d + 2)) := Finset.univ.erase (Fin.last (d + 1))
  let X : PreAbstractSimplicialComplex (Fin (d + 2)) := simplex V
  obtain ⟨_, hT2, hComp, hGrp, hPL⟩ := standardSimplexBoundary_isPLTriangulation d
  have h0_ne_last : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) :=
    Fin.ne_of_val_ne (by change 0 ≠ d + 1; omega)
  have hVne : V.Nonempty := ⟨0, mem_erase.mpr ⟨h0_ne_last, mem_univ 0⟩⟩
  have hXne_bot : X ≠ ⊥ := by
    intro hbot
    have hmem : V ∈ X := self_mem_simplex.mpr hVne
    rw [hbot] at hmem
    exact hmem
  have hX_le : X ≤ simplexBoundary (Finset.univ : Finset (Fin (d + 2))) := by
    intro σ hσ
    obtain ⟨hσne, hσV⟩ := mem_simplex.mp hσ
    refine mem_simplexBoundary.mpr ⟨hσne, Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ σ, ?_⟩⟩
    intro heq
    have hlast : Fin.last (d + 1) ∈ σ := heq.symm ▸ mem_univ _
    exact (mem_erase.mp (hσV hlast)).1 rfl
  exact ⟨hd, hXne_bot, finite_faces_simplex V, hT2, hComp, hGrp,
    hPL.isPLEmbedding_of_le hX_le⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_12265
