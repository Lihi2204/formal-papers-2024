module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import Papers.arxiv_2412_18595.BlockDecomposition

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Facial `2`-Bases and MacLane's Planarity Criterion

This module formalizes the planar face-boundary `2`-basis construction (`Fact 2`,
`\label{facial_cycles}`, `ml1p.tex` L387–402) and MacLane's planarity criterion (`\label{maclane}`,
`ml1p.tex` L197 & L205) for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*,
Sections 1–2) under standard Lean axioms:

* **Plane-graph faces, outer face, and facial `2`-basis (`Fact 2`)**:
  - `PlanarFace`, `outerFace`, `not_isBounded_faceSet_outerFace`,
    `isBounded_faceSet_iff_ne_outerFace`: the unique unbounded face of any finite planar drawing.
  - `faceBoundaryChain`, `edgeInterior_inter_frontier_faceSet_nonempty_iff_range_subset_closure`:
    facial boundary chain and its equivalence with edges lying on `closure (faceSet _ f)`.
  - `faceBoundaryCycle`, `facialBasis`, `isKBasis_two_facialBasis`: the bounded-face boundaries
    form a `2`-basis of `G.cycleSpace` of cardinality `Nat.card (PlanarFace G ν γ) - 1 =
    G.cyclomaticNumber`.
  - `edgeCharge_facialBasis_eq_one_of_outerFace`, `edgeCharge_facialBasis_eq_two_of_not_outerFace`,
    `facial_cycles_of_isVertexConnected_two`, `edgeCharge_facialBasis_of_isOuterCycleDrawing`:
    every non-bridge outer-face edge (and every outer-cycle edge in `IsOuterCycleDrawing` or a
    `2`-connected plane graph) has charge `1` in `facialBasis hD`.
* **MacLane's Planarity Criterion (`\label{maclane}`)**:
  - `girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two`,
    `not_basisNumber_le_two_completeGraph_fin5`,
    `not_basisNumber_le_two_completeBipartiteGraph_fin3`: spherical-completion girth obstruction
    ruling out `2`-bases for $K_5$ and $K_{3,3}$.
  - `isTopologicallyPlanar_iff_basisNumber_le_two`, `isTopologicallyPlanar_iff_exists_two_basis`:
    a finite simple graph is topologically planar iff `basisNumber G ≤ 2` (combining the facial
    `2`-basis with topological-minor permanence from `BlockDecomposition` and Kuratowski's
    theorem).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Sections 1–2,
Lemma `\label{maclane}` and Fact 2 `\label{facial_cycles}`).
-/

public section

open Complex Function Metric Set SimpleGraph Topology
open scoped Sym2 unitInterval

namespace Papers.arxiv_2412_18595

/-! ### 1. Plane-Graph Faces, Outer Face, and Facial `2`-Basis (`Fact 2`) -/

section PlanarFacialBasis

variable {V : Type*}

/-- The type of planar faces (connected components of the complement of the drawing trace) of a
planar drawing `(ν, γ)` of `G` in `ℂ`. -/
abbrev PlanarFace (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type :=
  ConnectedComponents ↥(G.planarDrawingSet ν γ)ᶜ

private lemma isConnected_compl_closedBall_complex (r : ℝ) (hr : 0 < r) :
    IsConnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hcont : Continuous φ := by fun_prop
  have hImg : φ '' (Ioi r ×ˢ (univ : Set ℝ)) = (Metric.closedBall (0 : ℂ) r)ᶜ := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, mem_compl_iff,
      Metric.mem_closedBall, dist_zero_right, not_le, φ]
    constructor
    · rintro ⟨⟨ρ, θ⟩, hρr, rfl⟩
      have hρ0 : 0 < ρ := hr.trans hρr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρr
    · intro hw
      exact ⟨(‖w‖, Complex.arg w), hw, Complex.norm_mul_exp_arg_mul_I w⟩
  rw [← hImg]
  have hne : (Ioi r ×ˢ (univ : Set ℝ)).Nonempty := ⟨(r + 1, 0), by simp, trivial⟩
  exact ⟨hne.image φ, (isPreconnected_Ioi.prod isPreconnected_univ).image φ hcont.continuousOn⟩

private lemma exists_unique_unbounded_face [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (_hD : G.IsPlanarDrawing ν γ) :
    ∃! f : PlanarFace G ν γ,
      ¬ Bornology.IsBounded (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f) := by
  let D := G.planarDrawingSet ν γ
  obtain ⟨R, hDR⟩ := (G.isCompact_planarDrawingSet (ν := ν) (γ := γ)).isBounded.subset_closedBall 0
  let r : ℝ := max R 1
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hDr : D ⊆ Metric.closedBall (0 : ℂ) r :=
    hDR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hcompl_sub : (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ Dᶜ := compl_subset_compl.mpr hDr
  have hconn_ext : IsConnected (Metric.closedBall (0 : ℂ) r)ᶜ :=
    isConnected_compl_closedBall_complex r hr_pos
  let z₀ : ℂ := ((r + 1 : ℝ) : ℂ)
  have hz₀_ext : z₀ ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, z₀,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r + 1)]
    linarith
  have hz₀_D : z₀ ∈ Dᶜ := hcompl_sub hz₀_ext
  let f₀ : PlanarFace G ν γ := ConnectedComponents.mk ⟨z₀, hz₀_D⟩
  have hext_sub : (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ SimpleGraph.faceSet D f₀ := by
    rw [SimpleGraph.faceSet_mk hz₀_D]
    exact hconn_ext.isPreconnected.subset_connectedComponentIn hz₀_ext hcompl_sub
  have hf₀_unb : ¬ Bornology.IsBounded (SimpleGraph.faceSet D f₀) := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    let w : ℂ := ((max r M + 1 : ℝ) : ℂ)
    have hw_norm : ‖w‖ = max r M + 1 := by
      have hpos : 0 < max r M + 1 := by linarith [le_max_left r M]
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hw_ext : w ∈ (Metric.closedBall (0 : ℂ) r)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, hw_norm]
      linarith [le_max_left r M]
    have hw_M : ‖w‖ ≤ M := by
      have := hM (hext_sub hw_ext)
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    linarith [le_max_right r M]
  refine ⟨f₀, hf₀_unb, fun f hf_unb ↦ ?_⟩
  by_contra hne
  have hdisj : Disjoint (SimpleGraph.faceSet D f) (SimpleGraph.faceSet D f₀) := by
    refine Set.disjoint_left.mpr fun z hzf hzf₀ ↦ hne ?_
    obtain ⟨x, _, _, hfeq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
    have hf₀eq : SimpleGraph.faceSet D f₀ = connectedComponentIn Dᶜ z₀ :=
      SimpleGraph.faceSet_mk hz₀_D
    rw [hfeq] at hzf
    rw [hf₀eq] at hzf₀
    exact SimpleGraph.faceSet_injective
      (by
        rw [hfeq, hf₀eq]
        exact (connectedComponentIn_eq hzf).trans (connectedComponentIn_eq hzf₀).symm)
  have hf_sub : SimpleGraph.faceSet D f ⊆ Metric.closedBall (0 : ℂ) r := fun z hzf ↦ by
    by_contra hz_ext
    exact Set.disjoint_left.mp hdisj hzf (hext_sub hz_ext)
  exact hf_unb (Metric.isBounded_closedBall.subset hf_sub)

/-- The unique unbounded face (**outer face**) of a finite planar drawing `(ν, γ)` of `G`. -/
noncomputable def outerFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    PlanarFace G ν γ :=
  (exists_unique_unbounded_face hD).choose

/-- The outer face of a finite planar drawing is unbounded. -/
theorem not_isBounded_faceSet_outerFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    ¬ Bornology.IsBounded (SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD)) :=
  (exists_unique_unbounded_face hD).choose_spec.1

/-- A face of a finite planar drawing is bounded if and only if it is not the outer face. -/
theorem isBounded_faceSet_iff_ne_outerFace [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    (f : PlanarFace G ν γ) :
    Bornology.IsBounded (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f) ↔ f ≠ outerFace hD := by
  constructor
  · rintro hb rfl
    exact not_isBounded_faceSet_outerFace hD hb
  · intro hne
    by_contra hunb
    exact hne ((exists_unique_unbounded_face hD).choose_spec.2 f hunb)

/-- The **face boundary chain** `faceBoundaryChain hD f : G.edgeFinset → ZMod 2`, taking value `1`
on non-bridge edges whose open interior meets `frontier (faceSet (G.planarDrawingSet ν γ) f)`. -/
noncomputable def faceBoundaryChain {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (_hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] (f : PlanarFace G ν γ) : G.edgeFinset → ZMod 2 := by
  classical
  exact fun e ↦
    if ¬ G.IsBridge e.1 ∧
        (G.edgeInterior γ e.1 ∩ frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty
    then 1 else 0

theorem faceBoundaryChain_apply_eq_one_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] (f : PlanarFace G ν γ) (e : G.edgeFinset) :
    faceBoundaryChain hD f e = 1 ↔
      ¬ G.IsBridge e.1 ∧
        (G.edgeInterior γ e.1 ∩
          frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty := by
  classical
  dsimp [faceBoundaryChain]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by simp at h0, fun h' ↦ (h h').elim⟩

theorem faceBoundaryChain_apply_ne_zero_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] (f : PlanarFace G ν γ) (e : G.edgeFinset) :
    faceBoundaryChain hD f e ≠ 0 ↔
      ¬ G.IsBridge e.1 ∧
        (G.edgeInterior γ e.1 ∩
          frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty := by
  classical
  dsimp [faceBoundaryChain]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by decide⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h').elim⟩

private lemma exists_isSimpleCycle_mem_of_not_isBridge {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v)) :
    ∃ C : List V, ChenYuPlanar.IsSimpleCycle G C ∧ s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C := by
  classical
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
    not_not.mp ((SimpleGraph.isBridge_iff (G := G)).not.mp hnb)
  obtain ⟨w⟩ := hreach
  let pH := w.toPath
  let P₁ : G.Walk u v := Walk.cons h Walk.nil
  let P₂ : G.Walk u v := pH.1.mapLe (SimpleGraph.deleteEdges_le _)
  have hP₁ : P₁.IsPath := by rw [Walk.isPath_def]; simp [P₁, h.ne]
  have hP₂ : P₂.IsPath := pH.2.mapLe _
  have hdisjV : ∀ x ∈ P₁.support, x ∈ P₂.support → x = u ∨ x = v := by
    intro x hx1 _
    simpa [P₁] using hx1
  have hdisjE : ∀ e ∈ P₁.edges, e ∉ P₂.edges := by
    intro e he1 he2
    have heq : e = s(u, v) := by simpa [P₁] using he1
    subst heq
    have heH : s(u, v) ∈ (G.deleteEdges {s(u, v)}).edgeSet := by
      have : s(u, v) ∈ pH.1.edges := by
        simpa [P₂, Walk.mapLe, Walk.edges_map] using he2
      exact pH.1.edges_subset_edgeSet this
    rw [SimpleGraph.edgeSet_deleteEdges] at heH
    exact heH.2 (mem_singleton _)
  obtain ⟨C, hC, -, hcovE⟩ := ChenYuPlanar.IsSimpleCycle.of_two_paths h.ne hP₁ hP₂ hdisjV hdisjE
  exact ⟨C, hC, (hcovE s(u, v)).mpr (Or.inl (by simp [P₁]))⟩

private lemma cycleCurve_subset_planarDrawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (C : List V) :
    ChenYuPlanar.cycleCurve ν γ C ⊆ G.planarDrawingSet ν γ := by
  intro z hz
  obtain ⟨u, v, huv, _, hz'⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
  exact SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz'⟩)

private lemma faceSet_subset_jordanInside_or_jordanOutside {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) (f : PlanarFace G ν γ) :
    SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C) ∨
      SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
        TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) := by
  obtain ⟨x, _, _, hfeq⟩ := SimpleGraph.exists_faceSet_eq_connectedComponentIn f
  have hdisj : Disjoint (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)
      (ChenYuPlanar.cycleCurve ν γ C) :=
    disjoint_compl_left.mono (SimpleGraph.faceSet_subset_compl f)
      (cycleCurve_subset_planarDrawingSet C)
  have hpre : IsPreconnected (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f) := by
    rw [hfeq]; exact isPreconnected_connectedComponentIn
  have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC
  exact hJC.subset_jordanInside_or_jordanOutside hpre hdisj

private lemma faceSet_outerFace_subset_jordanOutside [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) :
    SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD) ⊆
      TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) := by
  rcases faceSet_subset_jordanInside_or_jordanOutside hD hC (outerFace hD) with hin | hout
  · exact (not_isBounded_faceSet_outerFace hD
      ((ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC).isBounded_jordanInside.subset
        hin)).elim
  · exact hout

private lemma exists_face_inside_outside_of_mem_edgeInterior [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C)
    {u v : V} (h : G.Adj u v) (heC : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C)
    {w : ℂ} (hw : w ∈ G.edgeInterior γ s(u, v)) :
    (∃ f : PlanarFace G ν γ,
      SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C) ∧
      w ∈ frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)) ∧
    (∃ f : PlanarFace G ν γ,
      SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
        TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) ∧
      w ∈ frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)) := by
  classical
  let D := G.planarDrawingSet ν γ
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC
  have _ : Finite (PlanarFace G ν γ) := hD.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace G ν γ) := Fintype.ofFinite _
  have hw_ioo : w ∈ γ h '' Ioo (0 : unitInterval) 1 := (hD.edgeInterior_mk h) ▸ hw
  have hwJ : w ∈ J :=
    ChenYuPlanar.edge_range_subset_cycleCurve h heC (image_subset_range _ _ hw_ioo)
  have hD_closed : IsClosed D := G.isCompact_planarDrawingSet.isClosed
  let K : Set ℂ :=
    (G.deleteEdges {s(u, v)}).planarDrawingSet ν
      (fun _ _ h' ↦ γ (SimpleGraph.deleteEdges_le _ h'))
  have hK_closed : IsClosed K :=
    (G.deleteEdges {s(u, v)}).isCompact_planarDrawingSet.isClosed
  have hw_not_K : w ∉ K := by
    intro hwK
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hwK
    rcases hwK with ⟨x, rfl⟩ | ⟨a, b, hab, hz⟩
    · exact hD.vertex_notMem_image_Ioo h x hw_ioo
    · have hne : s(u, v) ≠ s(a, b) := Ne.symm (SimpleGraph.deleteEdges_adj.mp hab).2
      exact Set.disjoint_left.mp
        (hD.disjoint_image_Ioo_range_of_ne h (SimpleGraph.deleteEdges_le _ hab) hne) hw_ioo hz
  have hD_sub_KJ : D ⊆ K ∪ J := by
    intro z hz
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hz
    rcases hz with hv | ⟨a, b, hab, hzab⟩
    · exact Or.inl (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inl hv))
    · by_cases heq : s(a, b) = s(u, v)
      · exact Or.inr (ChenYuPlanar.edge_range_subset_cycleCurve hab (heq ▸ heC) hzab)
      · exact Or.inl (SimpleGraph.mem_planarDrawingSet_iff.mpr
          (Or.inr ⟨a, b, SimpleGraph.deleteEdges_adj.mpr ⟨hab, heq⟩, hzab⟩))
  have hgen : ∀ (S : Set ℂ),
      (∀ f : PlanarFace G ν γ,
        (SimpleGraph.faceSet D f ∩ S).Nonempty → SimpleGraph.faceSet D f ⊆ S) →
      S ⊆ Jᶜ → w ∈ closure S →
      ∃ f : PlanarFace G ν γ,
        SimpleGraph.faceSet D f ⊆ S ∧ w ∈ frontier (SimpleGraph.faceSet D f) := by
    intro S hS_comp hS_sub hw_clS
    have hw_clSD : w ∈ closure (S ∩ Dᶜ) := by
      rw [_root_.mem_closure_iff]
      intro U hU hwU
      obtain ⟨y, ⟨hyU, hyK⟩, hyS⟩ := _root_.mem_closure_iff.mp hw_clS (U ∩ Kᶜ)
        (hU.inter hK_closed.isOpen_compl) ⟨hwU, hw_not_K⟩
      refine ⟨y, hyU, hyS, fun hyD ↦ ?_⟩
      rcases hD_sub_KJ hyD with hyK' | hyJ
      · exact hyK hyK'
      · exact hS_sub hyS hyJ
    let Fs : Finset (PlanarFace G ν γ) :=
      Finset.univ.filter fun f ↦ SimpleGraph.faceSet D f ⊆ S
    have hcov : S ∩ Dᶜ ⊆ ⋃ f ∈ Fs, SimpleGraph.faceSet D f := by
      intro y ⟨hyS, hyD⟩
      let f : PlanarFace G ν γ := ConnectedComponents.mk ⟨y, hyD⟩
      have hyf : y ∈ SimpleGraph.faceSet D f := by
        rw [SimpleGraph.faceSet_mk hyD]; exact mem_connectedComponentIn hyD
      exact mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_comp f ⟨y, hyf, hyS⟩⟩,
        hyf⟩
    have hw_clU : w ∈ closure (⋃ f ∈ Fs, SimpleGraph.faceSet D f) := closure_mono hcov hw_clSD
    rw [Finset.closure_biUnion] at hw_clU
    obtain ⟨f, hfFs, hwf_cl⟩ := mem_iUnion₂.mp hw_clU
    refine ⟨f, (Finset.mem_filter.mp hfFs).2, hwf_cl, fun hw_int ↦ ?_⟩
    exact SimpleGraph.faceSet_subset_compl f (interior_subset hw_int)
      (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, image_subset_range _ _ hw_ioo⟩))
  refine ⟨hgen (TauCeti.jordanInside J) (fun f ⟨y, hyf, hyin⟩ ↦ ?_)
      (TauCeti.disjoint_jordanInside_self J).subset_compl_right
      (by rw [hJC.closure_jordanInside]; exact TauCeti.subset_filledHull hwJ),
    hgen (TauCeti.jordanOutside J) (fun f ⟨y, hyf, hyout⟩ ↦ ?_)
      (TauCeti.jordanOutside_subset_compl J)
      (by rw [hJC.closure_jordanOutside_eq_union]; exact Or.inl hwJ)⟩
  · rcases faceSet_subset_jordanInside_or_jordanOutside hD hC f with hin | hout
    · exact hin
    · exact (Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J) hyin
        (hout hyf)).elim
  · rcases faceSet_subset_jordanInside_or_jordanOutside hD hC f with hin | hout
    · exact (Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J) (hin hyf)
        hyout).elim
    · exact hout

/-- Closure characterization of non-bridge face-boundary incidence: for any non-bridge edge `e` of
a finite planar drawing `(ν, γ)` of `G`, the open edge interior meets `frontier (faceSet _ f)` iff
the entire closed edge trace `Set.range (γ h)` lies in `closure (faceSet _ f)`. -/
theorem edgeInterior_inter_frontier_faceSet_nonempty_iff_range_subset_closure [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {u v : V} (h : G.Adj u v) (hnb : ¬ G.IsBridge s(u, v))
    (f : PlanarFace G ν γ) :
    (G.edgeInterior γ s(u, v) ∩
        frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty ↔
      Set.range (γ h) ⊆ closure (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f) := by
  let D := G.planarDrawingSet ν γ
  have hD_closed : IsClosed D := G.isCompact_planarDrawingSet.isClosed
  obtain ⟨f₁, f₂, hf₁₂, -, hinc⟩ := hD.cycle_edge_faces h hnb
  constructor
  · intro hne
    obtain ⟨C, hC, heC⟩ := exists_isSimpleCycle_mem_of_not_isBridge h hnb
    -- Every `w ∈ edgeInterior γ s(u, v)` lies in `frontier (faceSet D f₁)` and `f₂`.
    have hall_ioo : γ h '' Ioo (0 : unitInterval) 1 ⊆ closure (SimpleGraph.faceSet D f) := by
      intro w hw
      have hw_int : w ∈ G.edgeInterior γ s(u, v) := (hD.edgeInterior_mk h).symm ▸ hw
      obtain ⟨⟨fin, hfin_in, hwf_in⟩, ⟨fout, hfout_out, hwf_out⟩⟩ :=
        exists_face_inside_outside_of_mem_edgeInterior hD hC h heC hw_int
      have hfin_or : fin = f₁ ∨ fin = f₂ := (hinc fin).mp ⟨w, hw_int, hwf_in⟩
      have hfout_or : fout = f₁ ∨ fout = f₂ := (hinc fout).mp ⟨w, hw_int, hwf_out⟩
      have hfin_ne_fout : fin ≠ fout := by
        intro heq
        subst heq
        obtain ⟨y, hy⟩ := SimpleGraph.nonempty_faceSet fin
        exact Set.disjoint_left.mp
          (TauCeti.disjoint_jordanInside_jordanOutside (ChenYuPlanar.cycleCurve ν γ C))
          (hfin_in hy) (hfout_out hy)
      rcases (hinc f).mp hne with rfl | rfl
      · rcases hfin_or with rfl | rfl
        · exact hwf_in.1
        · rcases hfout_or with rfl | rfl
          · exact hwf_out.1
          · exact (hfin_ne_fout rfl).elim
      · rcases hfin_or with rfl | rfl
        · rcases hfout_or with rfl | rfl
          · exact (hfin_ne_fout rfl).elim
          · exact hwf_out.1
        · exact hwf_in.1
    have hcl_ioo : closure (γ h '' Ioo (0 : unitInterval) 1) ⊆ closure (SimpleGraph.faceSet D f) :=
      closure_minimal hall_ioo isClosed_closure
    have hrange_sub : Set.range (γ h) ⊆ closure (γ h '' Ioo (0 : unitInterval) 1) := by
      have hcl_Ioo : closure (Ioo (0 : unitInterval) 1) = univ := by
        refine eq_univ_iff_forall.mpr fun t ↦ ?_
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · let s : unitInterval := ⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
          refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (by change (0 : ℝ) < (t : ℝ) + δ / 2; linarith [t.2.1]),
            Subtype.mk_lt_mk.mpr (by change (t : ℝ) + δ / 2 < 1; linarith)⟩, ?_⟩
          change dist (t : ℝ) ((t : ℝ) + δ / 2) < ε
          rw [Real.dist_eq, show (t : ℝ) - ((t : ℝ) + δ / 2) = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ0)]
          linarith
        · push Not at ht
          let s : unitInterval := ⟨(t : ℝ) - δ / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
          refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (by change (0 : ℝ) < (t : ℝ) - δ / 2; linarith),
            Subtype.mk_lt_mk.mpr (by change (t : ℝ) - δ / 2 < 1; linarith [t.2.2])⟩, ?_⟩
          change dist (t : ℝ) ((t : ℝ) - δ / 2) < ε
          rw [Real.dist_eq, show (t : ℝ) - ((t : ℝ) - δ / 2) = δ / 2 by ring,
            abs_of_pos (half_pos hδ0)]
          linarith
      have hsub :=
        image_closure_subset_closure_image (γ h).continuous (s := Ioo (0 : unitInterval) 1)
      rwa [hcl_Ioo, image_univ] at hsub
    exact hrange_sub.trans hcl_ioo
  · intro hsub
    let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
    refine ⟨γ h t₀, (hD.edgeInterior_mk h).symm ▸ ⟨t₀, ht₀, rfl⟩,
      hsub (mem_range_self t₀), fun hint ↦ ?_⟩
    exact SimpleGraph.faceSet_subset_compl f (interior_subset hint)
      (SimpleGraph.mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, mem_range_self t₀⟩))

private lemma jordanInside_faceBoundary_sum_eq_cycle [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] [Fintype (PlanarFace G ν γ)]
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C)
    [DecidablePred fun e : Sym2 V ↦ e ∈ ChenYuPlanar.cycleEdgeSet C]
    [DecidablePred fun f : PlanarFace G ν γ ↦
      SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
        TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C)] :
    (fun e : G.edgeFinset ↦ if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then (1 : ZMod 2) else 0) =
      ∑ f ∈ Finset.univ.filter (fun f : PlanarFace G ν γ ↦
          SimpleGraph.faceSet (G.planarDrawingSet ν γ) f ⊆
            TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C)),
        faceBoundaryChain hD f := by
  classical
  let D := G.planarDrawingSet ν γ
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC
  let Inside : Finset (PlanarFace G ν γ) :=
    Finset.univ.filter fun f ↦ SimpleGraph.faceSet D f ⊆ TauCeti.jordanInside J
  ext ⟨e, he⟩
  rw [Finset.sum_apply]
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := heG
  by_cases hbr : G.IsBridge s(u, v)
  · have hnotC : s(u, v) ∉ ChenYuPlanar.cycleEdgeSet C := by
      intro heC
      obtain ⟨P₁, P₂, -, -, -, -, hcovE, hdisjE⟩ := hC.split_at
        (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1
        (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2 huv.ne
      rcases (hcovE s(u, v)).mp heC with h1 | h2
      · have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
          ⟨P₂.toDeleteEdges {s(u, v)} (fun f hf hmem ↦ by
            rw [mem_singleton_iff] at hmem; subst hmem; exact hdisjE _ h1 hf)⟩
        exact (SimpleGraph.isBridge_iff (G := G)).mp hbr hreach
      · have hreach : (G.deleteEdges {s(u, v)}).Reachable u v :=
          ⟨P₁.toDeleteEdges {s(u, v)} (fun f hf hmem ↦ by
            rw [mem_singleton_iff] at hmem; subst hmem; exact hdisjE _ hf h2)⟩
        exact (SimpleGraph.isBridge_iff (G := G)).mp hbr hreach
    simp only [hnotC, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    dsimp [faceBoundaryChain]
    simp [hbr]
  · obtain ⟨f₁, f₂, hf₁₂, -, hinc⟩ := hD.cycle_edge_faces huv hbr
    have hval : ∀ f : PlanarFace G ν γ,
        faceBoundaryChain hD f ⟨s(u, v), he⟩ = if f = f₁ ∨ f = f₂ then (1 : ZMod 2) else 0 := by
      intro f
      dsimp [faceBoundaryChain]
      have hiff : (¬ G.IsBridge s(u, v) ∧
          (G.edgeInterior γ s(u, v) ∩ frontier (SimpleGraph.faceSet D f)).Nonempty) ↔
          f = f₁ ∨ f = f₂ := by
        simpa [D, hbr] using hinc f
      exact if_congr hiff rfl rfl
    simp_rw [hval]
    have hsum_pair :
        (∑ f ∈ Inside, if f = f₁ ∨ f = f₂ then (1 : ZMod 2) else 0) =
          (if f₁ ∈ Inside then (1 : ZMod 2) else 0) + (if f₂ ∈ Inside then 1 else 0) := by
      rw [← Finset.sum_filter]
      have hfilt : (Inside.filter fun f ↦ f = f₁ ∨ f = f₂) =
          ({f₁, f₂} : Finset (PlanarFace G ν γ)).filter (fun f ↦ f ∈ Inside) := by
        ext f; simp [and_comm]
      rw [hfilt, Finset.sum_filter, Finset.sum_pair hf₁₂]
    rw [hsum_pair]
    by_cases heC : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet C
    · simp only [heC, ↓reduceIte]
      let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 :=
        ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
      have hw : γ huv t₀ ∈ G.edgeInterior γ s(u, v) :=
        (hD.edgeInterior_mk huv).symm ▸ ⟨t₀, ht₀, rfl⟩
      obtain ⟨⟨fin, hfin_in, hwf_in⟩, ⟨fout, hfout_out, hwf_out⟩⟩ :=
        exists_face_inside_outside_of_mem_edgeInterior hD hC huv heC hw
      have hfin_or : fin = f₁ ∨ fin = f₂ := (hinc fin).mp ⟨_, hw, hwf_in⟩
      have hfout_or : fout = f₁ ∨ fout = f₂ := (hinc fout).mp ⟨_, hw, hwf_out⟩
      have hfin_mem : fin ∈ Inside := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin_in⟩
      have hfout_not : fout ∉ Inside := by
        intro hmem
        obtain ⟨y, hy⟩ := SimpleGraph.nonempty_faceSet fout
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J)
          ((Finset.mem_filter.mp hmem).2 hy) (hfout_out hy)
      rcases hfin_or with rfl | rfl
      · rcases hfout_or with heq | rfl
        · exact (hfout_not (heq ▸ hfin_mem)).elim
        · simp [hfin_mem, hfout_not]
      · rcases hfout_or with rfl | heq
        · simp [hfin_mem, hfout_not]
        · exact (hfout_not (heq ▸ hfin_mem)).elim
    · simp only [heC, ↓reduceIte]
      have hdisj : Disjoint (γ huv '' Ioo (0 : unitInterval) 1) J :=
        ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD huv heC
      have hconn : IsPreconnected (γ huv '' Ioo (0 : unitInterval) 1) :=
        isPreconnected_Ioo.image (γ huv) (γ huv).continuous.continuousOn
      rcases hJC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
      · have hmem_in : ∀ f : PlanarFace G ν γ, (f = f₁ ∨ f = f₂) → f ∈ Inside := by
          intro f hf
          obtain ⟨w, hwe, hwfr⟩ := (hinc f).mpr hf
          have hwin : w ∈ TauCeti.jordanInside J := hin ((hD.edgeInterior_mk huv) ▸ hwe)
          obtain ⟨y, hy_in, hy_f⟩ := _root_.mem_closure_iff.mp hwfr.1 _ hJC.isOpen_jordanInside hwin
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases faceSet_subset_jordanInside_or_jordanOutside hD hC f with h1 | h2
          · exact h1
          · exact (Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J)
              hy_in (h2 hy_f)).elim
        have hf1 : f₁ ∈ Inside := hmem_in f₁ (Or.inl rfl)
        have hf2 : f₂ ∈ Inside := hmem_in f₂ (Or.inr rfl)
        simp only [hf1, hf2, ↓reduceIte]
        decide
      · have hnot_in : ∀ f : PlanarFace G ν γ, (f = f₁ ∨ f = f₂) → f ∉ Inside := by
          intro f hf hmem
          obtain ⟨w, hwe, hwfr⟩ := (hinc f).mpr hf
          have hwout : w ∈ TauCeti.jordanOutside J := hout ((hD.edgeInterior_mk huv) ▸ hwe)
          obtain ⟨y, hy_out, hy_f⟩ := _root_.mem_closure_iff.mp hwfr.1 _
            hJC.isOpen_jordanOutside hwout
          exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J)
            ((Finset.mem_filter.mp hmem).2 hy_f) hy_out
        have hf1 : f₁ ∉ Inside := hnot_in f₁ (Or.inl rfl)
        have hf2 : f₂ ∉ Inside := hnot_in f₂ (Or.inr rfl)
        simp [hf1, hf2]

private lemma sum_faceBoundaryChain_eq_zero [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] [Fintype (PlanarFace G ν γ)] :
    (∑ f : PlanarFace G ν γ, faceBoundaryChain hD f) = 0 := by
  classical
  ext ⟨e, he⟩
  rw [Finset.sum_apply, Pi.zero_apply]
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := heG
  by_cases hbr : G.IsBridge s(u, v)
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    dsimp [faceBoundaryChain]; simp [hbr]
  · obtain ⟨f₁, f₂, hf₁₂, -, hinc⟩ := hD.cycle_edge_faces huv hbr
    have hval : ∀ f : PlanarFace G ν γ,
        faceBoundaryChain hD f ⟨s(u, v), he⟩ = if f = f₁ ∨ f = f₂ then (1 : ZMod 2) else 0 := by
      intro f
      dsimp [faceBoundaryChain]
      have hiff : (¬ G.IsBridge s(u, v) ∧
          (G.edgeInterior γ s(u, v) ∩
            frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty) ↔
          f = f₁ ∨ f = f₂ := by simp [hbr, hinc f]
      exact if_congr hiff rfl rfl
    simp_rw [hval]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun f : PlanarFace G ν γ ↦ f = f₁ ∨ f = f₂) = {f₁, f₂} := by
      ext f; simp
    rw [hfilt, Finset.sum_pair hf₁₂]
    decide

private lemma natCard_planarFace_eq_cyclomaticNumber_add_one [Fintype V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] :
    Nat.card (PlanarFace G ν γ) = G.cyclomaticNumber + 1 := by
  classical
  have hEuler := hD.euler_formula
  have hCyc := G.cyclomaticNumber_add_card_verts
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  dsimp only [PlanarFace]
  omega

private lemma faceBoundaryChain_mem_cycleSpace_and_span [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] :
    (∀ f : PlanarFace G ν γ, faceBoundaryChain hD f ∈ G.cycleSpace) ∧
      Submodule.span (ZMod 2)
        ((fun f ↦ faceBoundaryChain hD f) '' {f : PlanarFace G ν γ | f ≠ outerFace hD}) =
        G.cycleSpace := by
  classical
  cases nonempty_fintype V
  have _ : Finite (PlanarFace G ν γ) := hD.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace G ν γ) := Fintype.ofFinite _
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Set (G.edgeFinset → ZMod 2) :=
    (fun f ↦ faceBoundaryChain hD f) '' {f : PlanarFace G ν γ | f ≠ outerFace hD}
  let W : Submodule (ZMod 2) (G.edgeFinset → ZMod 2) := Submodule.span (ZMod 2) S
  have hC_le_W : G.cycleSpace ≤ W := by
    intro c hc
    obtain ⟨m, u, p, hp, -, hsum⟩ := exists_isCycle_sum_of_mem_cycleSpace ⟨c, hc⟩
    change c = _ at hsum
    rw [hsum]
    refine Submodule.sum_mem W fun r _ ↦ ?_
    let C := (p r).support.dropLast
    have hC : ChenYuPlanar.IsSimpleCycle G C := ChenYuPlanar.IsSimpleCycle.of_isCycle (hp r)
    have hedge_eq : ∀ e : Sym2 V, e ∈ (p r).edges ↔ e ∈ ChenYuPlanar.cycleEdgeSet C := by
      intro e
      have hlen := (hp r).three_le_length
      have hclen : C.length = (p r).length := by
        rw [List.length_dropLast, Walk.length_support]; omega
      have hrec : ∀ {a b : V} (q : G.Walk a b),
          e ∈ q.edges ↔ ∃ (i : ℕ) (hi : i + 1 < q.support.length),
            e = s(q.support[i]'(by omega), q.support[i + 1]'hi) := by
        intro a b q
        induction q with
        | nil => simp
        | cons hadj tail ih =>
          simp only [Walk.edges_cons, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · refine ⟨0, by simp [Walk.length_support], ?_⟩
              cases tail <;> simp
            · exact ⟨i + 1, by simp at hi ⊢; omega, by simp⟩
          · rintro ⟨i, hi, rfl⟩
            cases i with
            | zero => left; cases tail <;> simp
            | succ j => right; exact ⟨j, by simp at hi ⊢; omega, by simp⟩
      have hC_get : ∀ (k : ℕ) (hk : k < C.length),
          C[k]'hk = (p r).support[k]'(by rw [Walk.length_support]; omega) := fun k hk ↦ by
        dsimp only [C]
        exact List.getElem_dropLast hk
      have hC_next : ∀ (i : ℕ) (hi : i < C.length),
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            (p r).support[i + 1]'(by rw [Walk.length_support]; omega) := by
        intro i hi
        rw [hC_get]
        by_cases hlt : i + 1 < C.length
        · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
          congr 1
        · have hi_eq : i + 1 = C.length := by omega
          have hmod : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
          have h0 : (p r).support[(i + 1) % C.length]'(by rw [Walk.length_support]; omega) =
              u r := by
            simp [hmod]
          have hlast : (p r).support[i + 1]'(by rw [Walk.length_support]; omega) = u r := by
            have h1 := Walk.getLast_support (p r)
            rw [List.getLast_eq_getElem] at h1
            have hidx : i + 1 = (p r).support.length - 1 := by rw [Walk.length_support]; omega
            simpa only [hidx] using h1
          exact h0.trans hlast.symm
      rw [hrec (p r)]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [Walk.length_support] at hi
        have hiC : i < C.length := by omega
        exact ⟨i, hiC, by rw [hC_get i hiC, hC_next i hiC]⟩
      · rintro ⟨i, hiC, rfl⟩
        exact ⟨i, by rw [Walk.length_support]; omega, by rw [hC_get i hiC, hC_next i hiC]⟩
    have hfun : (fun e : G.edgeFinset ↦ if e.1 ∈ (p r).edges then (1 : ZMod 2) else 0) =
        fun e : G.edgeFinset ↦ if e.1 ∈ ChenYuPlanar.cycleEdgeSet C then 1 else 0 := by
      ext e; exact if_congr (hedge_eq e.1) rfl rfl
    rw [hfun, jordanInside_faceBoundary_sum_eq_cycle hD hC]
    refine Submodule.sum_mem W fun f hf ↦ Submodule.subset_span ?_
    refine ⟨f, ?_, rfl⟩
    intro heq
    subst heq
    exact not_isBounded_faceSet_outerFace hD
      ((ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC).isBounded_jordanInside.subset
        (Finset.mem_filter.mp hf).2)
  have hfinrank_W_le : Module.finrank (ZMod 2) W ≤ G.cyclomaticNumber := by
    let Ffin : Finset (PlanarFace G ν γ) := Finset.univ.erase (outerFace hD)
    have hS_eq : S = (Ffin.image (faceBoundaryChain hD) : Set (G.edgeFinset → ZMod 2)) := by
      ext x; simp [S, Ffin]
    have hcard_F : Ffin.card = G.cyclomaticNumber := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, natCard_planarFace_eq_cyclomaticNumber_add_one hD]
      omega
    have hle1 : Module.finrank (ZMod 2) W ≤ (Ffin.image (faceBoundaryChain hD)).card := by
      rw [show W = Submodule.span (ZMod 2) (Ffin.image (faceBoundaryChain hD) : Set _) by
        rw [← hS_eq]]
      exact finrank_span_finset_le_card _
    exact hle1.trans (Finset.card_image_le.trans hcard_F.le)
  have hW_eq : W = G.cycleSpace := by
    have hle_rank : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) G.cycleSpace := by
      rw [G.finrank_cycleSpace]; exact hfinrank_W_le
    exact (Submodule.eq_of_le_of_finrank_le hC_le_W hle_rank).symm
  refine ⟨fun f ↦ ?_, hW_eq⟩
  by_cases hf : f = outerFace hD
  · subst hf
    have hsum0 := sum_faceBoundaryChain_eq_zero hD
    have hsplit : faceBoundaryChain hD (outerFace hD) +
        ∑ g ∈ Finset.univ.erase (outerFace hD), faceBoundaryChain hD g = 0 := by
      rwa [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have heq : faceBoundaryChain hD (outerFace hD) =
        ∑ g ∈ Finset.univ.erase (outerFace hD), faceBoundaryChain hD g := by
      ext e
      have hsp := congrFun hsplit e
      rw [Pi.add_apply, Pi.zero_apply] at hsp
      exact CharTwo.add_eq_zero.mp hsp
    rw [heq, ← hW_eq]
    refine Submodule.sum_mem W fun g hg ↦ Submodule.subset_span ?_
    exact ⟨g, (Finset.mem_erase.mp hg).1, rfl⟩
  · rw [← hW_eq]
    exact Submodule.subset_span ⟨f, hf, rfl⟩

/-- The boundary cycle `faceBoundaryCycle hD f : G.cycleSpace` of a face `f` in a finite planar
drawing `(ν, γ)` of `G`. -/
noncomputable def faceBoundaryCycle [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] (f : PlanarFace G ν γ) : G.cycleSpace :=
  ⟨faceBoundaryChain hD f, (faceBoundaryChain_mem_cycleSpace_and_span hD).1 f⟩

@[simp]
theorem faceBoundaryCycle_val [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] (f : PlanarFace G ν γ) :
    (faceBoundaryCycle hD f).1 = faceBoundaryChain hD f := by
  unfold faceBoundaryCycle
  rfl

/-- The **facial basis** `facialBasis hD : Finset G.cycleSpace`: the set of boundary cycles of all
bounded faces (`f ≠ outerFace hD`) of a finite planar drawing `(ν, γ)` of `G`. -/
noncomputable def facialBasis [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] : Finset G.cycleSpace := by
  classical
  have _ : Finite (PlanarFace G ν γ) := hD.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace G ν γ) := Fintype.ofFinite _
  exact (Finset.univ.erase (outerFace hD)).image (faceBoundaryCycle hD)

/-- Membership characterization of `facialBasis hD`: the boundary cycles of all faces distinct
from `outerFace hD`. -/
theorem mem_facialBasis_iff [Finite V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] {c : G.cycleSpace} :
    c ∈ facialBasis hD ↔ ∃ f : PlanarFace G ν γ, f ≠ outerFace hD ∧ faceBoundaryCycle hD f = c := by
  classical
  dsimp [facialBasis]
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]

private lemma faceBoundaryCycle_injOn_ne_outerFace [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] :
    Set.InjOn (faceBoundaryCycle hD) {f : PlanarFace G ν γ | f ≠ outerFace hD} ∧
      (facialBasis hD).card = G.cyclomaticNumber ∧
      Submodule.span (ZMod 2) (facialBasis hD : Set G.cycleSpace) = ⊤ := by
  classical
  have _ : Finite (PlanarFace G ν γ) := hD.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace G ν γ) := Fintype.ofFinite _
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hspan : Submodule.span (ZMod 2) (facialBasis hD : Set G.cycleSpace) = ⊤ := by
    have hmap : (Submodule.span (ZMod 2) (facialBasis hD : Set G.cycleSpace)).map
        G.cycleSpace.subtype = G.cycleSpace := by
      rw [Submodule.map_span]
      have himg : G.cycleSpace.subtype '' (facialBasis hD : Set G.cycleSpace) =
          (fun f ↦ faceBoundaryChain hD f) '' {f : PlanarFace G ν γ | f ≠ outerFace hD} := by
        ext x
        simp only [mem_image, Finset.mem_coe, mem_facialBasis_iff, mem_ofPred_eq,
          Submodule.coe_subtype]
        constructor
        · rintro ⟨c, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
        · rintro ⟨f, hf, rfl⟩; exact ⟨faceBoundaryCycle hD f, ⟨f, hf, rfl⟩, rfl⟩
      rw [himg]
      exact (faceBoundaryChain_mem_cycleSpace_and_span hD).2
    rw [eq_top_iff]
    intro c _
    have hmem : c.1 ∈ (Submodule.span (ZMod 2) (facialBasis hD : Set G.cycleSpace)).map
        G.cycleSpace.subtype := hmap.symm ▸ c.2
    obtain ⟨c', hc', heq⟩ := Submodule.mem_map.mp hmem
    exact (Subtype.ext heq) ▸ hc'
  have hge : G.cyclomaticNumber ≤ (facialBasis hD).card := by
    rw [← G.finrank_cycleSpace]
    have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (facialBasis hD : Set G.cycleSpace)) ≤ (facialBasis hD).card :=
      finrank_span_finset_le_card (R := ZMod 2) (facialBasis hD)
    rw [hspan, finrank_top] at h1
    exact h1
  let Ffin : Finset (PlanarFace G ν γ) := Finset.univ.erase (outerFace hD)
  have hcard_F : Ffin.card = G.cyclomaticNumber := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, natCard_planarFace_eq_cyclomaticNumber_add_one hD]
    omega
  have hB_eq : facialBasis hD = Ffin.image (faceBoundaryCycle hD) := by
    ext c; simp [mem_facialBasis_iff, Ffin]
  have hle : (facialBasis hD).card ≤ G.cyclomaticNumber := by
    rw [hB_eq, ← hcard_F]; exact Finset.card_image_le
  have hcard_eq : (facialBasis hD).card = G.cyclomaticNumber := le_antisymm hle hge
  have hinj_fin : Set.InjOn (faceBoundaryCycle hD) (Ffin : Set (PlanarFace G ν γ)) := by
    have hceq : (Ffin.image (faceBoundaryCycle hD)).card = Ffin.card := by
      rw [← hB_eq, hcard_eq, hcard_F]
    exact Finset.injOn_of_card_image_eq hceq
  have hFcoe : (Ffin : Set (PlanarFace G ν γ)) = {f : PlanarFace G ν γ | f ≠ outerFace hD} := by
    ext f; simp [Ffin]
  exact ⟨hFcoe ▸ hinj_fin, hcard_eq, hspan⟩

/-- **Facial `2`-basis theorem**: for any finite planar drawing `hD : G.IsPlanarDrawing ν γ`,
`facialBasis hD` is a `2`-basis of `G.cycleSpace` of cardinality
`Nat.card (PlanarFace G ν γ) - 1 = G.cyclomaticNumber`. -/
theorem isKBasis_two_facialBasis [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    [Fintype G.edgeSet] :
    IsKBasis G 2 (facialBasis hD) ∧
      (facialBasis hD).card = Nat.card (PlanarFace G ν γ) - 1 ∧
      (facialBasis hD).card = G.cyclomaticNumber := by
  classical
  have _ : Finite (PlanarFace G ν γ) := hD.finite_connectedComponents_compl
  let _ : Fintype (PlanarFace G ν γ) := Fintype.ofFinite _
  obtain ⟨hinj, hcard, hspan⟩ := faceBoundaryCycle_injOn_ne_outerFace hD
  have hbasis : IsCycleBasis G (facialBasis hD) :=
    (isCycleBasis_iff_span_and_card G (facialBasis hD)).mpr ⟨hspan, hcard⟩
  have hch : ∀ e : G.edgeFinset, edgeCharge (facialBasis hD) e ≤ 2 := by
    intro ⟨e, he⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := heG
    rw [edgeCharge_def]
    by_cases hbr : G.IsBridge s(u, v)
    · have hemp : ((facialBasis hD).filter fun c ↦ c.1 ⟨s(u, v), he⟩ ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c hcB hne
        obtain ⟨f, _, rfl⟩ := (mem_facialBasis_iff hD).mp hcB
        exact ((faceBoundaryChain_apply_ne_zero_iff hD f ⟨s(u, v), he⟩).mp hne).1 hbr
      rw [hemp, Finset.card_empty]; exact Nat.zero_le 2
    · obtain ⟨f₁, f₂, -, -, hinc⟩ := hD.cycle_edge_faces huv hbr
      have hsub : ((facialBasis hD).filter fun c ↦ c.1 ⟨s(u, v), he⟩ ≠ 0) ⊆
          {faceBoundaryCycle hD f₁, faceBoundaryCycle hD f₂} := by
        intro c hc
        obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hc
        obtain ⟨f, _, rfl⟩ := (mem_facialBasis_iff hD).mp hcB
        have hfne := ((faceBoundaryChain_apply_ne_zero_iff hD f ⟨s(u, v), he⟩).mp hne).2
        rcases (hinc f).mp hfne with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hcard_face : (facialBasis hD).card = Nat.card (PlanarFace G ν γ) - 1 := by
    rw [hcard, natCard_planarFace_eq_cyclomaticNumber_add_one hD]; omega
  exact ⟨⟨hbasis, hch⟩, hcard_face, hcard⟩

/-- Every non-bridge edge bordering the outer face has exact charge `1` in `facialBasis hD`. -/
theorem edgeCharge_facialBasis_eq_one_of_outerFace [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] {e : G.edgeFinset}
    (hnb : ¬ G.IsBridge e.1)
    (hout : (G.edgeInterior γ e.1 ∩
      frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD))).Nonempty) :
    edgeCharge (facialBasis hD) e = 1 := by
  classical
  cases nonempty_fintype V
  rcases e with ⟨e, he⟩
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := heG
  obtain ⟨f₁, f₂, hf₁₂, -, hinc⟩ := hD.cycle_edge_faces huv hnb
  have hfilt : ∀ g : PlanarFace G ν γ, g ≠ outerFace hD →
      (∀ f, (G.edgeInterior γ s(u, v) ∩
        frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) f)).Nonempty ↔
          f = outerFace hD ∨ f = g) →
      ((facialBasis hD).filter fun c ↦ c.1 ⟨s(u, v), he⟩ ≠ 0) = {faceBoundaryCycle hD g} := by
    intro g hg hiff
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hcB, hne⟩
      obtain ⟨f, hf_ne, rfl⟩ := (mem_facialBasis_iff hD).mp hcB
      have hne' := ((faceBoundaryChain_apply_ne_zero_iff hD f ⟨s(u, v), he⟩).mp hne).2
      rcases (hiff f).mp hne' with rfl | rfl
      · exact (hf_ne rfl).elim
      · rfl
    · rintro rfl
      refine ⟨(mem_facialBasis_iff hD).mpr ⟨g, hg, rfl⟩,
        (faceBoundaryChain_apply_ne_zero_iff hD g ⟨s(u, v), he⟩).mpr
          ⟨hnb, (hiff g).mpr (Or.inr rfl)⟩⟩
  rw [edgeCharge_def]
  rcases (hinc (outerFace hD)).mp hout with h1 | h2
  · rw [hfilt f₂ (fun h ↦ hf₁₂ (h1.symm.trans h.symm)) (fun f ↦ by rw [h1]; exact hinc f),
      Finset.card_singleton]
  · rw [hfilt f₁ (fun h ↦ hf₁₂ (h.trans h2))
      (fun f ↦ by rw [h2, or_comm]; exact hinc f), Finset.card_singleton]

/-- Every non-bridge interior edge (not bordering `outerFace hD`) has exact charge `2` in
`facialBasis hD`. -/
theorem edgeCharge_facialBasis_eq_two_of_not_outerFace [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] {e : G.edgeFinset}
    (hnb : ¬ G.IsBridge e.1)
    (hnot : ¬ (G.edgeInterior γ e.1 ∩
      frontier (SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD))).Nonempty) :
    edgeCharge (facialBasis hD) e = 2 := by
  classical
  cases nonempty_fintype V
  rcases e with ⟨e, he⟩
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := heG
  obtain ⟨f₁, f₂, hf₁₂, -, hinc⟩ := hD.cycle_edge_faces huv hnb
  have hf₁_ne : f₁ ≠ outerFace hD := fun h ↦ hnot ((hinc (outerFace hD)).mpr (Or.inl h.symm))
  have hf₂_ne : f₂ ≠ outerFace hD := fun h ↦ hnot ((hinc (outerFace hD)).mpr (Or.inr h.symm))
  obtain ⟨hinj, -, -⟩ := faceBoundaryCycle_injOn_ne_outerFace hD
  have hcyc_ne : faceBoundaryCycle hD f₁ ≠ faceBoundaryCycle hD f₂ :=
    fun heq ↦ hf₁₂ (hinj hf₁_ne hf₂_ne heq)
  rw [edgeCharge_def]
  have hfilt : ((facialBasis hD).filter fun c ↦ c.1 ⟨s(u, v), he⟩ ≠ 0) =
      {faceBoundaryCycle hD f₁, faceBoundaryCycle hD f₂} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hcB, hne⟩
      obtain ⟨f, _, rfl⟩ := (mem_facialBasis_iff hD).mp hcB
      rcases (hinc f).mp ((faceBoundaryChain_apply_ne_zero_iff hD f ⟨s(u, v), he⟩).mp hne).2 with
        rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(mem_facialBasis_iff hD).mpr ⟨f₁, hf₁_ne, rfl⟩,
          (faceBoundaryChain_apply_ne_zero_iff hD f₁ ⟨s(u, v), he⟩).mpr
            ⟨hnb, (hinc f₁).mpr (Or.inl rfl)⟩⟩
      · exact ⟨(mem_facialBasis_iff hD).mpr ⟨f₂, hf₂_ne, rfl⟩,
          (faceBoundaryChain_apply_ne_zero_iff hD f₂ ⟨s(u, v), he⟩).mpr
            ⟨hnb, (hinc f₂).mpr (Or.inr rfl)⟩⟩
  rw [hfilt, Finset.card_pair hcyc_ne]

/-- Facial cycle `2`-basis for a `2`-vertex-connected plane graph `(ν, γ)`: `facialBasis hD` is
a `2`-basis of `G.cycleSpace` such that every outer-face edge (equivalently, every edge whose
trace lies on `closure (faceSet _ (outerFace hD))`) has charge `1` and every interior edge has
charge `2`. -/
theorem facial_cycles_of_isVertexConnected_two [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : G.IsVertexConnected 2) (hD : G.IsPlanarDrawing ν γ) [Fintype G.edgeSet] :
    IsKBasis G 2 (facialBasis hD) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        Set.range (γ h) ⊆ closure (SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD)) →
        edgeCharge (facialBasis hD) ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ = 1) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        ¬ Set.range (γ h) ⊆
          closure (SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hD)) →
        edgeCharge (facialBasis hD) ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ = 2) := by
  classical
  cases nonempty_fintype V
  have hnb : ∀ ⦃u v : V⦄, G.Adj u v → ¬ G.IsBridge s(u, v) := fun u v _ ↦
    SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp h2.isEdgeConnected s(u, v)
  refine ⟨(isKBasis_two_facialBasis hD).1, fun u v h hsub ↦ ?_, fun u v h hnot ↦ ?_⟩
  · exact edgeCharge_facialBasis_eq_one_of_outerFace hD (hnb h)
      ((edgeInterior_inter_frontier_faceSet_nonempty_iff_range_subset_closure hD h (hnb h)
        (outerFace hD)).mpr hsub)
  · exact edgeCharge_facialBasis_eq_two_of_not_outerFace hD (hnb h)
      (mt (edgeInterior_inter_frontier_faceSet_nonempty_iff_range_subset_closure hD h (hnb h)
        (outerFace hD)).mp hnot)

/-- In an outer-cycle drawing `hOut : ChenYuPlanar.IsOuterCycleDrawing G ν γ C`, the outer face
coincides with `TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C)`, and every edge on `C` has
charge `1` in `facialBasis hOut.drawing`. -/
theorem edgeCharge_facialBasis_of_isOuterCycleDrawing [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {C : List V} (hOut : ChenYuPlanar.IsOuterCycleDrawing G ν γ C) [Fintype G.edgeSet] :
    SimpleGraph.faceSet (G.planarDrawingSet ν γ) (outerFace hOut.drawing) =
        TauCeti.jordanOutside (ChenYuPlanar.cycleCurve ν γ C) ∧
      ∀ e : G.edgeFinset, e.1 ∈ ChenYuPlanar.cycleEdgeSet C →
        edgeCharge (facialBasis hOut.drawing) e = 1 := by
  let D := G.planarDrawingSet ν γ
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J := hOut.isJordanCurve
  have hD_sub : D ⊆ TauCeti.filledHull J := by
    intro z hz
    rw [SimpleGraph.mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨x, rfl⟩ | ⟨u, v, huv, hzab⟩
    · exact hOut.vertex_mem_filledHull x
    · exact hOut.edge_subset_filledHull huv hzab
  have hout_sub_compl : TauCeti.jordanOutside J ⊆ Dᶜ :=
    (TauCeti.jordanOutside_def J).symm ▸ compl_subset_compl.mpr hD_sub
  have hface_eq : SimpleGraph.faceSet D (outerFace hOut.drawing) = TauCeti.jordanOutside J := by
    have hsub1 : SimpleGraph.faceSet D (outerFace hOut.drawing) ⊆ TauCeti.jordanOutside J :=
      faceSet_outerFace_subset_jordanOutside hOut.drawing hOut.cycle
    obtain ⟨x, hx, _, hfeq⟩ :=
      SimpleGraph.exists_faceSet_eq_connectedComponentIn (outerFace hOut.drawing)
    have hx_out : x ∈ TauCeti.jordanOutside J := hsub1 (hfeq ▸ mem_connectedComponentIn hx)
    have hsub2 : TauCeti.jordanOutside J ⊆ SimpleGraph.faceSet D (outerFace hOut.drawing) := by
      rw [hfeq]
      exact hJC.isConnected_jordanOutside.isPreconnected.subset_connectedComponentIn
        hx_out hout_sub_compl
    exact Subset.antisymm hsub1 hsub2
  refine ⟨hface_eq, fun ⟨e, he⟩ heC ↦ ?_⟩
  have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := heG
  have hnb : ¬ G.IsBridge s(u, v) := by
    intro hbr
    obtain ⟨P₁, P₂, -, -, -, -, hcovE, hdisjE⟩ := hOut.cycle.split_at
      (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1
      (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2 huv.ne
    rcases (hcovE s(u, v)).mp heC with h1 | h2
    · exact (SimpleGraph.isBridge_iff (G := G)).mp hbr
        ⟨P₂.toDeleteEdges {s(u, v)} fun f hf hm ↦ by
          rw [mem_singleton_iff] at hm; subst hm; exact hdisjE _ h1 hf⟩
    · exact (SimpleGraph.isBridge_iff (G := G)).mp hbr
        ⟨P₁.toDeleteEdges {s(u, v)} fun f hf hm ↦ by
          rw [mem_singleton_iff] at hm; subst hm; exact hdisjE _ hf h2⟩
  refine edgeCharge_facialBasis_eq_one_of_outerFace hOut.drawing hnb ?_
  rw [hface_eq, hJC.frontier_jordanOutside]
  let t₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  exact ⟨γ huv t₀, (hOut.drawing.edgeInterior_mk huv).symm ▸ ⟨t₀, ht₀, rfl⟩,
    ChenYuPlanar.edge_range_subset_cycleCurve huv heC (mem_range_self t₀)⟩

end PlanarFacialBasis

/-! ### 2. MacLane's Planarity Criterion (`\label{maclane}`, `ml1p.tex` L197 & L205) -/

section MacLanePlanarity

variable {V : Type*}

/-! #### Spherical-Completion Girth Obstruction for $K_5$ and $K_{3,3}$ -/

/-- **Spherical-completion girth bound for `2`-bases**: if `IsKBasis G 2 B`,
`2 ≤ G.cyclomaticNumber`, and `(g : ℕ∞) ≤ G.egirth`, then
`g * (G.cyclomaticNumber + 1) ≤ 2 * G.edgeFinset.card`. -/
theorem girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    {B : Finset G.cycleSpace} (hB : IsKBasis G 2 B) (hcyc : 2 ≤ G.cyclomaticNumber) :
    g * (G.cyclomaticNumber + 1) ≤ 2 * G.edgeFinset.card := by
  classical
  let c_inf : G.cycleSpace := ∑ b ∈ B, b
  have hc_ne_zero : c_inf ≠ 0 := by
    intro h0
    have hli := hB.1.1
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : (∑ x : B, (1 : ZMod 2) • x.1) = 0 := by
      simp only [one_smul]
      rwa [Finset.sum_coe_sort B (fun x ↦ x)]
    have hcard_pos : 0 < B.card := by rw [hB.1.card_eq]; omega
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hcard_pos
    have h1 := hli (fun _ ↦ 1) hsum ⟨b₀, hb₀⟩
    exact one_ne_zero h1
  have hc_not_mem : c_inf ∉ B := by
    intro hmem
    have hli := hB.1.1
    rw [Fintype.linearIndependent_iff] at hli
    let f : B → ZMod 2 := fun x ↦ if x.1 = c_inf then 0 else 1
    have hsum : (∑ x : B, f x • x.1) = 0 := by
      have h1 : (∑ x : B, f x • x.1) = ∑ b ∈ B.erase c_inf, b := by
        change (∑ x : B, (if x.1 = c_inf then (0 : ZMod 2) else 1) • x.1) = _
        rw [Finset.sum_coe_sort B (fun b ↦ (if b = c_inf then (0 : ZMod 2) else 1) • b)]
        rw [← Finset.add_sum_erase _ _ hmem]
        simp only [↓reduceIte, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp [(Finset.mem_erase.mp hb).1]
      rw [h1]
      have hsplit : c_inf + ∑ b ∈ B.erase c_inf, b = c_inf := by
        simpa [c_inf] using Finset.add_sum_erase B (fun b ↦ b) hmem
      have hsum0 : c_inf + (c_inf + ∑ b ∈ B.erase c_inf, b) = c_inf + c_inf :=
        congrArg (c_inf + ·) hsplit
      ext e
      have he := congrFun (congrArg Subtype.val hsum0) e
      change c_inf.1 e + (c_inf.1 e + (∑ b ∈ B.erase c_inf, b).1 e) = c_inf.1 e + c_inf.1 e at he
      simpa [← add_assoc, CharTwo.add_self_eq_zero] using he
    have h2 : 2 ≤ B.card := by rw [hB.1.card_eq]; omega
    have hpos : 0 < (B.erase c_inf).card := by rw [Finset.card_erase_of_mem hmem]; omega
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hpos
    obtain ⟨hb₁_ne, hb₁_B⟩ := Finset.mem_erase.mp hb₁
    have h0 := hli f hsum ⟨b₁, hb₁_B⟩
    simp [f, hb₁_ne] at h0
  let B' : Finset G.cycleSpace := insert c_inf B
  have hB'_card : B'.card = G.cyclomaticNumber + 1 := by
    rw [Finset.card_insert_of_notMem hc_not_mem, hB.1.card_eq]
  have hB'_ch : ∀ e : G.edgeFinset, edgeCharge B' e ≤ 2 := by
    intro e
    have hchB : edgeCharge B e ≤ 2 := hB.2 e
    by_cases hce : c_inf.1 e = 0
    · have hfilt : B'.filter (fun c ↦ c.1 e ≠ 0) = B.filter (fun c ↦ c.1 e ≠ 0) := by
        ext c; simp only [B', Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (h ▸ hce)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [edgeCharge_def, hfilt]; exact hchB
    · have hodd : (edgeCharge B e : ZMod 2) ≠ 0 := by
        have hval : c_inf.1 e = (edgeCharge B e : ZMod 2) := by
          rw [edgeCharge_def, Finset.card_filter]
          have hcoe : c_inf.1 = G.cycleSpace.subtype (∑ b ∈ B, b) := rfl
          rw [hcoe, map_sum, Finset.sum_apply, Nat.cast_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          change b.1 e = _
          have hx01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hx01 (b.1 e) with h0 | h1
          · simp [h0]
          · simp [h1]
        rwa [← hval]
      have hch1 : edgeCharge B e = 1 := by
        have hcases : edgeCharge B e = 0 ∨ edgeCharge B e = 1 ∨ edgeCharge B e = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · simp [h0] at hodd
        · exact h1
        · rw [h2] at hodd; exact (hodd (by decide)).elim
      rw [edgeCharge_def]
      have hsub : B'.filter (fun c ↦ c.1 e ≠ 0) ⊆ insert c_inf (B.filter fun c ↦ c.1 e ≠ 0) := by
        intro c hc
        obtain ⟨hcB', hne⟩ := Finset.mem_filter.mp hc
        rcases Finset.mem_insert.mp hcB' with rfl | hcB
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcB, hne⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by
        rw [← edgeCharge_def, hch1]))
  have hsum_ge : ∑ _c ∈ B', g ≤
      ∑ c ∈ B', (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e ≠ 0).card :=
    Finset.sum_le_sum fun c hcB' ↦
      card_support_ge_of_le_egirth hg fun hc0 ↦ by
        rcases Finset.mem_insert.mp hcB' with rfl | hcB
        · exact hc_ne_zero hc0
        · exact hB.1.notMem_zero (hc0 ▸ hcB)
  have hsum_le : ∑ e : G.edgeFinset, edgeCharge B' e ≤ ∑ _e : G.edgeFinset, 2 :=
    Finset.sum_le_sum fun e _ ↦ hB'_ch e
  rw [Finset.sum_const, smul_eq_mul, hB'_card, mul_comm,
    sum_support_card_eq_sum_edgeCharge] at hsum_ge
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm] at hsum_le
  exact hsum_ge.trans hsum_le

/-- The complete graph $K_5$ has basis number strictly greater than `2`. -/
theorem not_basisNumber_le_two_completeGraph_fin5 :
    ¬ basisNumber (completeGraph (Fin 5)) ≤ 2 := by
  classical
  intro hb
  obtain ⟨B, hB⟩ := basisNumber_le_iff_exists_isKBasis.mp hb
  have hconn : (completeGraph (Fin 5)).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable h
  have hedge : (completeGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hcyc : (completeGraph (Fin 5)).cyclomaticNumber = 6 := by
    have h1 := hconn.cyclomaticNumber_add_card_verts
    rw [hedge, Fintype.card_fin] at h1; omega
  have hbound := girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two
    (g := 3) SimpleGraph.three_le_egirth hB (by omega)
  rw [hcyc, hedge] at hbound
  omega

/-- The complete bipartite graph $K_{3,3}$ has basis number strictly greater than `2`. -/
theorem not_basisNumber_le_two_completeBipartiteGraph_fin3 :
    ¬ basisNumber (completeBipartiteGraph (Fin 3) (Fin 3)) ≤ 2 := by
  classical
  intro hb
  obtain ⟨B, hB⟩ := basisNumber_le_iff_exists_isKBasis.mp hb
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have hedge : K33.edgeFinset.card = 9 := by
    have hbij : K33.edgeFinset =
        (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
      induction e using Sym2.ind with | _ x y =>
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          refine ⟨fun h ↦ by simp [K33] at h, ?_⟩
          rintro ⟨⟨p, q⟩, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (Sum.inl_ne_inr h2.symm).elim
          · exact (Sum.inl_ne_inr h2.symm).elim
        | inr b =>
          exact ⟨fun _ ↦ ⟨(a, b), rfl⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
      | inr a =>
        cases y with
        | inl b =>
          exact ⟨fun _ ↦ ⟨(b, a), Sym2.eq_swap⟩, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
        | inr b =>
          refine ⟨fun h ↦ by simp [K33] at h, ?_⟩
          rintro ⟨⟨p, q⟩, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (Sum.inl_ne_inr h1).elim
          · exact (Sum.inl_ne_inr h1).elim
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
  have hconn : K33.Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      have hadjLR : ∀ a b : Fin 3, K33.Adj (Sum.inl a) (Sum.inr b) :=
        fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
      cases u with
      | inl a =>
        cases v with
        | inl b => exact (hadjLR a 0).reachable.trans (hadjLR b 0).symm.reachable
        | inr b => exact (hadjLR a b).reachable
      | inr a =>
        cases v with
        | inl b => exact (hadjLR b a).symm.reachable
        | inr b => exact (hadjLR 0 a).symm.reachable.trans (hadjLR 0 b).reachable
  have hcyc : K33.cyclomaticNumber = 4 := by
    have h1 := hconn.cyclomaticNumber_add_card_verts
    rw [hedge, Fintype.card_sum, Fintype.card_fin] at h1; omega
  have hg4 : (4 : ℕ∞) ≤ K33.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have heven : Even w.length := by
      have hparity : ∀ {x y : Fin 3 ⊕ Fin 3} (q : K33.Walk x y),
          (x.isLeft ↔ y.isLeft) ↔ Even q.length := by
        intro x y q
        induction q with
        | nil => simp
        | @cons r s t hrs tail ih =>
          have hflip : r.isLeft ≠ s.isLeft := by
            rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩
            · simp [hr, hs]
            · simp [hr, hs]
          cases r <;> cases s
          · simp at hflip
          · simp [Walk.length_cons, Nat.even_add_one, ← ih]
          · simp [Walk.length_cons, Nat.even_add_one, ← ih]
          · simp at hflip
      exact (hparity w).mp Iff.rfl
    obtain ⟨k, hk⟩ := heven
    exact_mod_cast (show 4 ≤ w.length by omega)
  have hbound := girth_mul_cyclomaticNumber_add_one_le_of_isKBasis_two (g := 4) hg4 hB (by omega)
  rw [hcyc, hedge] at hbound
  omega

/-- **MacLane's Planarity Criterion**: a finite simple graph is topologically planar if and only if
`basisNumber G ≤ 2`. -/
theorem isTopologicallyPlanar_iff_basisNumber_le_two [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ basisNumber G ≤ 2 := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hP
    obtain ⟨ν, γ, hD⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp hP
    exact basisNumber_le_iff_exists_isKBasis.mpr ⟨facialBasis hD, (isKBasis_two_facialBasis hD).1⟩
  · intro hb
    rw [SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar,
      SimpleGraph.isKuratowskiPlanar_iff]
    exact ⟨fun h5 ↦ not_basisNumber_le_two_completeGraph_fin5
        (basisNumber_le_two_of_isTopologicalMinor h5 hb),
      fun h33 ↦ not_basisNumber_le_two_completeBipartiteGraph_fin3
        (basisNumber_le_two_of_isTopologicalMinor h33 hb)⟩

/-- **MacLane's Planarity Criterion** (`2`-basis form): a finite simple graph is topologically
planar if and only if its cycle space admits a `2`-basis. -/
theorem isTopologicallyPlanar_iff_exists_two_basis [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.IsTopologicallyPlanar ↔ ∃ B : Finset G.cycleSpace, IsKBasis G 2 B := by
  rw [isTopologicallyPlanar_iff_basisNumber_le_two, basisNumber_le_iff_exists_isKBasis]

end MacLanePlanarity

end Papers.arxiv_2412_18595
