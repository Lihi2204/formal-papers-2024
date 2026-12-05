module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.SparseGrid
public import Papers.arxiv_2406_05028.SpatialMeshUniform

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spatial Finite Element Spaces, Two-Level Hierarchical Splitting, and SC-FEM Solutions

This module formalizes the conforming `P_1` spatial finite element spaces, two-level uniform
refinement decomposition, samplewise Galerkin approximations, and stochastic collocation finite
element (SC-FEM) approximations of Sections 3.1–3.2 of Bespalov, Praetorius, Round, and Savinov
(`arXiv:2406.05028`, `goascfem_revised.tex`, lines 545–640):

* Continuous piecewise-affine nodal hat functions `hatLagrange` and their canonical `H^1_0(D)`
  embeddings `hatBasis` (`\varphi_{\bullet,\xi}` for `\xi \in \mathcal{N}_\bullet \setminus
  \partial D`), spanning the finite element space `feSpace` (`X_\bullet`) of dimension
  `#(\mathcal{N}_\bullet \setminus \partial D)`.
* Nestedness `feSpace_mono` (`X_\bullet \subseteq X_\circ`) along any conforming NVB refinement
  `IsNVBRefinement T_b T_c`, and the exact two-level direct-sum splitting
  `\widehat{X}_\bullet = X_\bullet \oplus Y_\bullet` (`feSpace_uniformRefine_eq_sup`,
  `disjoint_feSpace_detailSpace`) where `detailSpace` (`Y_\bullet`) is spanned by the new
  interior midpoint hat functions `\widehat{\varphi}_{\bullet,\xi}` (`\xi \in
  \mathcal{N}_\bullet^+`).
* Samplewise discrete Galerkin solutions `samplewiseGalerkin` (`u_{\bullet\bar{y}} \in X_\bullet`)
  and enhanced solutions `enhancedSamplewiseGalerkin` (`\widehat{u}_{\bullet\bar{y}} \in
  \widehat{X}_\bullet`), Galerkin orthogonality, the SC-FEM approximation `scSolutionCont` /
  `scSolution` (`u_\bullet^{SC}`), and the exact degree-of-freedom count
  `\dim(X_\bullet) \cdot \#\mathcal{Y}_\bullet` (`finrank_scFESpace_feSpace`).

## Main declarations

* `Papers.arxiv_2406_05028.hatLagrange`, `Papers.arxiv_2406_05028.lagrangeToDirichletH10`,
  `Papers.arxiv_2406_05028.hatBasis`, `Papers.arxiv_2406_05028.feSpace`,
  `Papers.arxiv_2406_05028.feBasis`, `Papers.arxiv_2406_05028.finrank_feSpace`,
  `Papers.arxiv_2406_05028.feEval`: discrete `P_1` space `X_\bullet` and nodal evaluation.
* `Papers.arxiv_2406_05028.feSpace_mono`, `Papers.arxiv_2406_05028.detailSpace`,
  `Papers.arxiv_2406_05028.feSpace_uniformRefine_eq_sup`,
  `Papers.arxiv_2406_05028.disjoint_feSpace_detailSpace`,
  `Papers.arxiv_2406_05028.exists_twoLevel_nodal_decomp`: nestedness and two-level hierarchical
  decomposition `\widehat{X}_\bullet = X_\bullet \oplus Y_\bullet`.
* `Papers.arxiv_2406_05028.samplewiseGalerkin`,
  `Papers.arxiv_2406_05028.enhancedSamplewiseGalerkin`,
  `Papers.arxiv_2406_05028.scSolutionCont`, `Papers.arxiv_2406_05028.scSolution`,
  `Papers.arxiv_2406_05028.finrank_scFESpace_feSpace`: samplewise Galerkin and SC-FEM solutions.

## Source correspondence

* `goascfem_revised.tex`, Sections 3.1–3.2 (`\label{sec:spatial:discrete}`, lines 545–640):
  * Spatial FE space `X_\bullet` and hat basis `\varphi_{\bullet,\xi}`: `hatLagrange`, `hatBasis`,
    `feSpace`, `feBasis`, `finrank_feSpace`, `feSpace_mono`.
  * Two-level decomposition `\widehat{X}_\bullet = X_\bullet \oplus Y_\bullet`: `detailSpace`,
    `feSpace_uniformRefine_eq_sup`, `disjoint_feSpace_detailSpace`,
    `exists_twoLevel_nodal_decomp`.
  * Samplewise Galerkin `u_{\bullet\bar{y}}`, enhanced `\widehat{u}_{\bullet\bar{y}}`, SC-FEM
    `u_\bullet^{SC}`, and DOF dimension `\dim(X_\bullet)\#\mathcal{Y}_\bullet`:
    `samplewiseGalerkin`, `enhancedSamplewiseGalerkin`, `scSolutionCont`, `scSolution`,
    `finrank_scFESpace_feSpace`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped InnerProductSpace

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Continuous Piecewise-Affine Hat Basis and `X_•` -/

section DiscreteFESpace

private lemma affineMap_mem_polyFunSubmodule_one (A : Euc2 →ᵃ[ℝ] ℝ) :
    (A : Euc2 → ℝ) ∈ Module.polyFunSubmodule Euc2 1 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let c₀ : ℝ := A 0
  let c₁ : ℝ := A.linear (EuclideanSpace.single 0 1)
  let c₂ : ℝ := A.linear (EuclideanSpace.single 1 1)
  let p : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * MvPolynomial.X 1
  have hp_deg : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  refine ⟨p, hp_deg, fun x ↦ ?_⟩
  have hx_decomp : x = x.ofLp 0 • EuclideanSpace.single 0 1 +
      x.ofLp 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hA : A x = A 0 + A.linear x := by
    simpa [vadd_eq_add, add_comm] using A.map_vadd 0 x
  rw [hA]
  conv_lhs => rw [hx_decomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [p, c₀, c₁, c₂]
  ring

private def localHatAffine (T : Affine.Triangle ℝ Euc2) (ξ : Euc2) : Euc2 →ᵃ[ℝ] ℝ :=
  by
    classical
    exact ∑ i : Fin 3, if T.points i = ξ then FiniteElement.barycentricCoord T i else 0

private lemma localHatAffine_apply (T : Affine.Triangle ℝ Euc2) (ξ x : Euc2) :
    localHatAffine T ξ x =
      by
        classical
        exact ∑ i : Fin 3, if T.points i = ξ then FiniteElement.barycentricCoord T i x else 0 := by
  classical
  dsimp only [localHatAffine]
  induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((if T.points a = ξ then FiniteElement.barycentricCoord T a else 0) +
        ∑ i ∈ s, if T.points i = ξ then FiniteElement.barycentricCoord T i else 0 :
          Euc2 →ᵃ[ℝ] ℝ) x = _
      rw [FunLike.coe_add, Pi.add_apply, ih]
      congr 1
      split_ifs <;> rfl

private lemma nodalP1Basis_eqOn_localHatAffine {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {T : Affine.Triangle ℝ Euc2} (hT : T ∈ T_b.mesh) (ξ : Euc2) :
    Set.EqOn (T_b.toSimplicialComplex.nodalP1Basis ξ) (localHatAffine T ξ) T.closedInterior := by
  classical
  intro x hx
  have hs_face : triVertices T ∈ T_b.toSimplicialComplex.faces := by
    rw [T_b.mem_toSimplicialComplex_faces_iff]
    exact ⟨⟨T.points 0, mem_triVertices_iff.mpr ⟨0, rfl⟩⟩, T, hT, Subset.rfl⟩
  have hx_hull : x ∈ convexHull ℝ (triVertices T : Set Euc2) := by
    rwa [convexHull_triVertices]
  let w : Euc2 → ℝ := fun z ↦ ∑ i : Fin 3, if T.points i = z then
    FiniteElement.barycentricCoord T i x else 0
  have hw0 : ∀ z ∉ triVertices T, w z = 0 := by
    intro z hz
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hiz ↦ ?_
    exact (hz (mem_triVertices_iff.mpr ⟨i, hiz⟩)).elim
  have hw1 : ∑ z ∈ triVertices T, w z = 1 := by
    dsimp only [w]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 3,
        (∑ z ∈ triVertices T, if T.points i = z then
          FiniteElement.barycentricCoord T i x else 0) =
          FiniteElement.barycentricCoord T i x := fun i ↦ by
      rw [Finset.sum_ite_eq]
      simp [mem_triVertices_iff.mpr ⟨i, rfl⟩]
    simp_rw [hinner]
    exact FiniteElement.sum_barycentricCoord T x
  have hwx : ∑ z ∈ triVertices T, w z • z = x := by
    dsimp only [w]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 3,
        (∑ z ∈ triVertices T, (if T.points i = z then
          FiniteElement.barycentricCoord T i x else 0) • z) =
          FiniteElement.barycentricCoord T i x • T.points i := fun i ↦ by
      have hterm : ∀ z ∈ triVertices T,
          (if T.points i = z then FiniteElement.barycentricCoord T i x else 0) • z =
            if T.points i = z then FiniteElement.barycentricCoord T i x • T.points i else 0 := by
        intro z _
        split_ifs with hiz
        · rw [hiz]
        · rw [zero_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      simp [mem_triVertices_iff.mpr ⟨i, rfl⟩]
    simp_rw [hinner]
    have hb_eq : (⇑(FiniteElement.simplexAffineBasis T) : Fin 3 → Euc2) = T.points :=
      funext fun j ↦ FiniteElement.simplexAffineBasis_apply T j
    have hlin := (FiniteElement.simplexAffineBasis T).linear_combination_coord_eq_self x
    simpa only [FiniteElement.barycentricCoord_def, hb_eq] using hlin
  rw [T_b.toSimplicialComplex.nodalP1Basis_eq_of_mem_convexHull hs_face hx_hull hw0 hw1 hwx,
    localHatAffine_apply]

private lemma continuousOn_nodalP1Basis {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : Euc2) :
    ContinuousOn (T_b.toSimplicialComplex.nodalP1Basis ξ) (closure (D : Set Euc2)) := by
  classical
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let S_in : Finset (Affine.Triangle ℝ Euc2) := T_b.mesh.filter fun T ↦ x₀ ∈ T.closedInterior
  let S_out : Finset (Affine.Triangle ℝ Euc2) := T_b.mesh.filter fun T ↦ x₀ ∉ T.closedInterior
  have hS_in_ne : S_in.Nonempty := by
    rw [← T_b.conforming.iUnion_closedInterior, Set.mem_iUnion] at hx₀
    obtain ⟨T, hx₀T⟩ := hx₀
    rw [Set.mem_iUnion] at hx₀T
    obtain ⟨hT, hx₀T'⟩ := hx₀T
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hx₀T'⟩⟩
  let F_out : Set Euc2 := ⋃ T ∈ S_out, T.closedInterior
  have hF_out_closed : IsClosed F_out :=
    isClosed_biUnion_finset fun T _ ↦ FiniteElement.isClosed_closedInterior T
  have hx₀_not_F_out : x₀ ∉ F_out := by
    simp only [F_out, Set.mem_iUnion, exists_prop, not_exists, not_and, S_out, Finset.mem_filter]
    intro T ⟨_, hnot⟩
    exact hnot
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.isOpen_iff.mp hF_out_closed.isOpen_compl x₀ hx₀_not_F_out
  have hcont_in : ∀ T ∈ S_in, ∃ δ > 0, ∀ x : Euc2,
      dist x x₀ < δ → dist (localHatAffine T ξ x) (localHatAffine T ξ x₀) < ε := by
    intro T _
    exact Metric.continuousAt_iff.mp
      (localHatAffine T ξ).continuous_of_finiteDimensional.continuousAt ε hε
  choose δT hδT_pos hδT_bd using hcont_in
  let δ_in : ℝ := S_in.inf' hS_in_ne fun T ↦ if hT : T ∈ S_in then δT T hT else 1
  have hδ_in_pos : 0 < δ_in := by
    rw [Finset.lt_inf'_iff]
    intro T hT
    have hval : (if h : T ∈ S_in then δT T h else 1) = δT T hT := by
      split_ifs
      rfl
    rw [hval]
    exact hδT_pos T hT
  refine ⟨min δ₀ δ_in, lt_min hδ₀_pos hδ_in_pos, fun x hx hdist ↦ ?_⟩
  rw [← T_b.conforming.iUnion_closedInterior, Set.mem_iUnion] at hx
  obtain ⟨T, hxT⟩ := hx
  rw [Set.mem_iUnion] at hxT
  obtain ⟨hT, hxT'⟩ := hxT
  have hx₀T' : x₀ ∈ T.closedInterior := by
    by_contra hnot
    have hx_F : x ∈ F_out :=
      Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hT, hnot⟩, hxT'⟩⟩
    exact hδ₀_ball (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))) hx_F
  have hTS_in : T ∈ S_in := Finset.mem_filter.mpr ⟨hT, hx₀T'⟩
  have hdist_T : dist x x₀ < δT T hTS_in := by
    have hle : δ_in ≤ δT T hTS_in := by
      have h1 := Finset.inf'_le (f := fun S ↦ if hS : S ∈ S_in then δT S hS else 1) hTS_in
      have hval : (if hS : T ∈ S_in then δT T hS else 1) = δT T hTS_in := by
        split_ifs
        rfl
      rwa [hval] at h1
    exact lt_of_lt_of_le hdist ((min_le_right _ _).trans hle)
  rw [nodalP1Basis_eqOn_localHatAffine T_b hT ξ hxT',
    nodalP1Basis_eqOn_localHatAffine T_b hT ξ hx₀T']
  exact hδT_bd T hTS_in x hdist_T

/-- Continuous piecewise-affine nodal hat function `\varphi_{\bullet,\xi}` associated with an
interior vertex `\xi \in \mathcal{N}_\bullet \setminus \partial D`, realized inside
`FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1`. -/
def hatLagrange {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : Euc2)
    (_hξ : ξ ∈ T_b.interiorVertices) :
    FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1 where
  val := T_b.toSimplicialComplex.nodalP1Basis ξ
  property := ⟨continuousOn_nodalP1Basis T_b ξ, fun T hT ↦
    ⟨localHatAffine T ξ, affineMap_mem_polyFunSubmodule_one _,
      nodalP1Basis_eqOn_localHatAffine T_b hT ξ⟩⟩

/-- Pointwise unfolding of `hatLagrange`. -/
@[simp]
theorem hatLagrange_apply {D : Opens Euc2} (T_b : SimplicialMesh2D D) {ξ : Euc2}
    (hξ : ξ ∈ T_b.interiorVertices) (x : Euc2) :
    (hatLagrange T_b ξ hξ : Euc2 → ℝ) x = T_b.toSimplicialComplex.nodalP1Basis ξ x := by
  rfl

/-- Every interior nodal hat function `hatLagrange T_b ξ hξ` vanishes identically on `frontier D`.
-/
theorem hatLagrange_frontier {D : Opens Euc2} (T_b : SimplicialMesh2D D) {ξ : Euc2}
    (hξ : ξ ∈ T_b.interiorVertices) :
    ∀ x ∈ frontier (D : Set Euc2), (hatLagrange T_b ξ hξ : Euc2 → ℝ) x = 0 := by
  classical
  intro x hx
  rw [T_b.conforming.frontier_eq] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨T, hT, i, hface_fr, hx_face⟩ := hx
  rw [hatLagrange_apply, nodalP1Basis_eqOn_localHatAffine T_b hT ξ hx_face.1, localHatAffine_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [hx_face.2, ite_self]
  · refine ite_eq_right_iff.mpr fun hjξ ↦ ?_
    have hj_face : T.points j ∈ FiniteElement.simplexFace T i := by
      refine ⟨?_, ?_⟩
      · rw [← convexHull_triVertices]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨j, rfl⟩))
      · simp [FiniteElement.barycentricCoord_apply_vertex, Ne.symm hji]
    exact (((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp hξ).2
      (hjξ ▸ hface_fr hj_face)).elim

/-- Canonical linear embedding sending a conforming continuous piecewise-affine function vanishing
on `frontier D` to `DirichletH10 D`. -/
def lagrangeToDirichletH10 {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq0 : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) : DirichletH10 D :=
  ⟨⟨FiniteElement.lagrangeToW1p T_b.conforming q,
    FiniteElement.lagrangeToW1p_mem_w1p0Submodule T_b.conforming hq0⟩⟩

theorem lagrangeToDirichletH10_zero {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    lagrangeToDirichletH10 T_b 0 (fun _ _ ↦ rfl) = 0 := by
  ext1
  exact Subtype.ext (map_zero _)

theorem lagrangeToDirichletH10_add {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (q₁ q₂ : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq₁ : ∀ x ∈ frontier (D : Set Euc2), q₁.1 x = 0)
    (hq₂ : ∀ x ∈ frontier (D : Set Euc2), q₂.1 x = 0) :
    lagrangeToDirichletH10 T_b (q₁ + q₂) (fun x hx ↦ by simp [hq₁ x hx, hq₂ x hx]) =
      lagrangeToDirichletH10 T_b q₁ hq₁ + lagrangeToDirichletH10 T_b q₂ hq₂ := by
  ext1
  exact Subtype.ext (map_add _ _ _)

theorem lagrangeToDirichletH10_smul {D : Opens Euc2} (T_b : SimplicialMesh2D D) (c : ℝ)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) :
    lagrangeToDirichletH10 T_b (c • q) (fun x hx ↦ by simp [hq x hx]) =
      c • lagrangeToDirichletH10 T_b q hq := by
  ext1
  exact Subtype.ext (map_smul _ _ _)

/-- The embedding `lagrangeToDirichletH10 T_b` is injective on `closure D`. -/
theorem lagrangeToDirichletH10_injective {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {q₁ q₂ : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1}
    {hq₁ : ∀ x ∈ frontier (D : Set Euc2), q₁.1 x = 0}
    {hq₂ : ∀ x ∈ frontier (D : Set Euc2), q₂.1 x = 0}
    (heq : lagrangeToDirichletH10 T_b q₁ hq₁ = lagrangeToDirichletH10 T_b q₂ hq₂) :
    Set.EqOn q₁.1 q₂.1 (closure (D : Set Euc2)) := by
  have hw : FiniteElement.lagrangeToW1p T_b.conforming q₁ =
      FiniteElement.lagrangeToW1p T_b.conforming q₂ :=
    congrArg Subtype.val (congrArg DirichletH10.toW1p0 heq)
  have hae₁ := FiniteElement.value_lagrangeToW1p_ae T_b.conforming q₁
  have hae₂ := FiniteElement.value_lagrangeToW1p_ae T_b.conforming q₂
  rw [hw] at hae₁
  have hae : q₁.1 =ᵐ[volume.restrict (D : Set Euc2)] q₂.1 := hae₁.symm.trans hae₂
  have hD_eq : Set.EqOn q₁.1 q₂.1 (D : Set Euc2) :=
    Measure.eqOn_open_of_ae_eq hae D.isOpen
      (q₁.2.1.mono subset_closure) (q₂.2.1.mono subset_closure)
  exact Set.EqOn.of_subset_closure hD_eq q₁.2.1 q₂.2.1 subset_closure Subset.rfl

private lemma toW1p0_val_sum {D : Opens Euc2} {ι : Type*} (s : Finset ι)
    (f : ι → DirichletH10 D) :
    ((∑ i ∈ s, f i).toW1p0 : TauCeti.W1p volume D 2) =
      ∑ i ∈ s, ((f i).toW1p0 : TauCeti.W1p volume D 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Energy norm squared of `lagrangeToDirichletH10 T_b q hq0` equals the `L^2(D)` norm squared of
its piecewise gradient. -/
theorem norm_lagrangeToDirichletH10_sq {D : Opens Euc2}
    [Fact (Bornology.IsBounded (D : Set Euc2))] (T_b : SimplicialMesh2D D)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq0 : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) :
    ‖lagrangeToDirichletH10 T_b q hq0‖ ^ 2 =
      ∫ x in D, ‖FiniteElement.piecewiseGrad q x‖ ^ 2 ∂volume := by
  rw [dirichletH10_norm_eq]
  exact FiniteElement.norm_gradient_lagrangeToW1p_sq T_b.conforming q

/-- Nodal hat basis element `\varphi_{\bullet,\xi} \in H^1_0(D)` associated with an interior
vertex `\xi \in \mathcal{N}_\bullet \setminus \partial D`. -/
def hatBasis {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : T_b.interiorVertices) :
    DirichletH10 D :=
  lagrangeToDirichletH10 T_b (hatLagrange T_b ξ.1 ξ.2) (hatLagrange_frontier T_b ξ.2)

/-- The conforming `P_1` finite element space `X_\bullet = \mathrm{span}\{\varphi_{\bullet,\xi} :
\xi \in \mathcal{N}_\bullet \setminus \partial D\} \subseteq H^1_0(D)`. -/
def feSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D) : Submodule ℝ (DirichletH10 D) :=
  Submodule.span ℝ (Set.range (hatBasis T_b))

theorem feSpace_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    feSpace T_b = Submodule.span ℝ (Set.range (hatBasis T_b)) := by rfl

/-- The interior nodal hat basis `hatBasis T_b` is linearly independent in `DirichletH10 D`. -/
theorem hatBasis_linearIndependent {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    LinearIndependent ℝ (hatBasis T_b) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc η
  have hsum_eq :
      lagrangeToDirichletH10 T_b
        (∑ ξ : T_b.interiorVertices, c ξ • hatLagrange T_b ξ.1 ξ.2)
        (fun x hx ↦ by
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hatLagrange_frontier T_b _ x hx, mul_zero, Finset.sum_const_zero]) =
      lagrangeToDirichletH10 T_b 0 (fun _ _ ↦ rfl) := by
    rw [lagrangeToDirichletH10_zero, ← hc]
    ext1
    apply Subtype.ext
    simp [lagrangeToDirichletH10, hatBasis, map_sum, map_smul, toW1p0_val_sum]
  have hq0 := lagrangeToDirichletH10_injective T_b hsum_eq
  have hη_cl : η.1 ∈ closure (D : Set Euc2) :=
    subset_closure (T_b.interiorVertices_subset_domain η.1 η.2)
  have hev := hq0 hη_cl
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hatLagrange_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hev
  have hkron : ∀ ξ : T_b.interiorVertices,
      c ξ * T_b.toSimplicialComplex.nodalP1Basis ξ.1 η.1 = if ξ = η then c η else 0 := by
    intro ξ
    have hη_v : η.1 ∈ T_b.toSimplicialComplex.vertices := by
      rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
      exact ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp η.2).1
    split_ifs with hξη
    · subst hξη
      rw [T_b.toSimplicialComplex.nodalP1Basis_self_of_mem_vertices hη_v, mul_one]
    · rw [T_b.toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hη_v
        (fun h ↦ hξη (Subtype.ext h.symm)), mul_zero]
  simp_rw [hkron] at hev
  simpa using hev

/-- Canonical `Module.Basis` of `feSpace T_b` indexed by `T_b.interiorVertices`. -/
def feBasis {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    Module.Basis T_b.interiorVertices ℝ (feSpace T_b) :=
  Module.Basis.span (hatBasis_linearIndependent T_b)

@[simp]
theorem feBasis_apply {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : T_b.interiorVertices) :
    ((feBasis T_b ξ : feSpace T_b) : DirichletH10 D) = hatBasis T_b ξ :=
  congrArg Subtype.val (Module.Basis.span_apply (hatBasis_linearIndependent T_b) ξ)

/-- Every interior nodal hat basis element `hatBasis T_b ξ` is nonzero in `DirichletH10 D`. -/
theorem hatBasis_ne_zero {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : T_b.interiorVertices) :
    hatBasis T_b ξ ≠ 0 := by
  rw [← feBasis_apply]
  exact fun h ↦ (feBasis T_b).ne_zero ξ (Subtype.ext h)

/-- Every interior nodal hat basis element `hatBasis T_b ξ` has strictly positive `H^1_0(D)` norm.
-/
theorem norm_hatBasis_pos {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
    (T_b : SimplicialMesh2D D) (ξ : T_b.interiorVertices) :
    0 < ‖hatBasis T_b ξ‖ :=
  norm_pos_iff.mpr (hatBasis_ne_zero T_b ξ)

/-- `feSpace T_b` is finite-dimensional over `ℝ`. -/
instance instFiniteFeSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    Module.Finite ℝ (feSpace T_b) :=
  Module.Finite.of_basis (feBasis T_b)

/-- Exact spatial dimension formula
`\dim(X_\bullet) = \#(\mathcal{N}_\bullet \setminus \partial D)`. -/
theorem finrank_feSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    Module.finrank ℝ (feSpace T_b) = T_b.interiorVertices.card := by
  rw [Module.finrank_eq_card_basis (feBasis T_b), Fintype.card_coe]

/-- Continuous piecewise-affine representative `feEval T_b v` of `v ∈ feSpace T_b`. -/
def feEval {D : Opens Euc2} (T_b : SimplicialMesh2D D) (v : feSpace T_b) :
    FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1 :=
  ∑ ξ : T_b.interiorVertices, ((feBasis T_b).repr v ξ) • hatLagrange T_b ξ.1 ξ.2

/-- Every `feEval T_b v` vanishes identically on `frontier D`. -/
theorem feEval_frontier {D : Opens Euc2} (T_b : SimplicialMesh2D D) (v : feSpace T_b) :
    ∀ x ∈ frontier (D : Set Euc2), (feEval T_b v : Euc2 → ℝ) x = 0 := by
  intro x hx
  simp only [feEval, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hatLagrange_frontier T_b _ x hx, mul_zero, Finset.sum_const_zero]

/-- Embedding `feEval T_b v` back into `DirichletH10 D` recovers `v.1`. -/
theorem lagrangeToDirichletH10_feEval {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (v : feSpace T_b) :
    lagrangeToDirichletH10 T_b (feEval T_b v) (feEval_frontier T_b v) = v.1 := by
  have hsum :
      lagrangeToDirichletH10 T_b (feEval T_b v) (feEval_frontier T_b v) =
        ∑ ξ : T_b.interiorVertices, ((feBasis T_b).repr v ξ) • hatBasis T_b ξ := by
    ext1
    apply Subtype.ext
    simp [feEval, lagrangeToDirichletH10, hatBasis, map_sum, map_smul, toW1p0_val_sum]
  rw [hsum]
  have hv := (feBasis T_b).sum_repr v
  have hv_val := congrArg Subtype.val hv
  simpa only [Submodule.coe_sum, SetLike.val_smul, feBasis_apply] using hv_val

/-- Pointwise nodal value of `feEval T_b v` at any interior vertex `η ∈ T_b.interiorVertices`. -/
theorem feEval_apply_interiorVertex {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (v : feSpace T_b) {η : Euc2} (hη : η ∈ T_b.interiorVertices) :
    (feEval T_b v : Euc2 → ℝ) η = (feBasis T_b).repr v ⟨η, hη⟩ := by
  classical
  simp only [feEval, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hatLagrange_apply]
  have hη_v : η ∈ T_b.toSimplicialComplex.vertices := by
    rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
    exact ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp hη).1
  have hkron : ∀ ξ : T_b.interiorVertices,
      ((feBasis T_b).repr v ξ) * T_b.toSimplicialComplex.nodalP1Basis ξ.1 η =
        if ξ = ⟨η, hη⟩ then (feBasis T_b).repr v ⟨η, hη⟩ else 0 := by
    intro ξ
    split_ifs with hξη
    · subst hξη
      rw [T_b.toSimplicialComplex.nodalP1Basis_self_of_mem_vertices hη_v, mul_one]
    · rw [T_b.toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hη_v
        (fun h ↦ hξη (Subtype.ext h.symm)), mul_zero]
  simp_rw [hkron]
  simp

/-- Pointwise evaluation of `feEval T_b (⟨hatBasis T_b ξ, ...⟩)` equals `hatLagrange T_b ξ.1 ξ.2`.
-/
@[simp]
theorem feEval_hatBasis {D : Opens Euc2} (T_b : SimplicialMesh2D D) (ξ : T_b.interiorVertices) :
    feEval T_b (feBasis T_b ξ) = hatLagrange T_b ξ.1 ξ.2 := by
  classical
  rw [feEval, Module.Basis.repr_self, Finset.sum_eq_single ξ]
  · simp
  · intro ζ _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact (hnot (Finset.mem_univ ξ)).elim

@[simp]
theorem feEval_zero {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    feEval T_b 0 = 0 := by
  simp only [feEval, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero]

@[simp]
theorem feEval_add {D : Opens Euc2} (T_b : SimplicialMesh2D D) (u v : feSpace T_b) :
    feEval T_b (u + v) = feEval T_b u + feEval T_b v := by
  simp only [feEval, LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, add_smul,
    Finset.sum_add_distrib]

@[simp]
theorem feEval_smul {D : Opens Euc2} (T_b : SimplicialMesh2D D) (c : ℝ) (u : feSpace T_b) :
    feEval T_b (c • u) = c • feEval T_b u := by
  simp only [feEval, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

@[simp]
theorem feEval_sub {D : Opens Euc2} (T_b : SimplicialMesh2D D) (u v : feSpace T_b) :
    feEval T_b (u - v) = feEval T_b u - feEval T_b v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, feEval_add, feEval_smul, neg_one_smul, ← sub_eq_add_neg]

@[simp]
theorem feEval_sum {D : Opens Euc2} (T_b : SimplicialMesh2D D) {ι : Type*}
    (s : Finset ι) (f : ι → feSpace T_b) :
    feEval T_b (∑ i ∈ s, f i) = ∑ i ∈ s, feEval T_b (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Every `v ∈ feSpace T_b` expands in the hat basis with coefficients `(feEval T_b v).1 ξ.1`. -/
theorem eq_sum_feEval_smul_hatBasis {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (v : feSpace T_b) :
    (v : DirichletH10 D) =
      ∑ ξ : T_b.interiorVertices, (feEval T_b v : Euc2 → ℝ) ξ.1 • hatBasis T_b ξ := by
  have hv := congrArg Subtype.val ((feBasis T_b).sum_repr v)
  simp only [Submodule.coe_sum, SetLike.val_smul, feBasis_apply] at hv
  rw [← hv]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [feEval_apply_interiorVertex T_b v ξ.2]

/-- Two elements `v₁, v₂ ∈ feSpace T_b` whose continuous representatives agree at every interior
vertex are equal. -/
theorem eq_of_feEval_eqOn_interiorVertices {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {v₁ v₂ : feSpace T_b}
    (h : ∀ ξ ∈ T_b.interiorVertices, (feEval T_b v₁ : Euc2 → ℝ) ξ = (feEval T_b v₂ : Euc2 → ℝ) ξ) :
    v₁ = v₂ := by
  apply Subtype.ext
  rw [eq_sum_feEval_smul_hatBasis T_b v₁, eq_sum_feEval_smul_hatBasis T_b v₂]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [h ξ.1 ξ.2]

end DiscreteFESpace

/-! ### 2. Nestedness and Two-Level Hierarchical Decomposition `\widehat{X}_• = X_• ⊕ Y_•` -/

section TwoLevelDecomposition

private lemma polyFunSubmodule_one_eqOn_simplex_nodal {T : Affine.Triangle ℝ Euc2}
    {q : Euc2 → ℝ} {p : Euc2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Euc2 1)
    (hqp : Set.EqOn q p T.closedInterior) {x : Euc2} (hx : x ∈ T.closedInterior) :
    ∑ i : Fin 3, FiniteElement.barycentricCoord T i x * q (T.points i) = q x := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff] at hp
  obtain ⟨P, hP_deg, hP_eq⟩ := hp
  let A : Euc2 →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ P.eval z.ofLp
      linear :=
        { toFun := fun v ↦
            (P.eval (EuclideanSpace.single 0 1).ofLp - P.eval 0) * v.ofLp 0 +
              (P.eval (EuclideanSpace.single 1 1).ofLp - P.eval 0) * v.ofLp 1
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c v ↦ by simp; ring }
      map_vadd' := fun z v ↦ by
        rw [vadd_eq_add]
        rw [MvPolynomial.mem_restrictTotalDegree] at hP_deg
        have hP_lin : ∀ w : Euc2, P.eval w.ofLp =
            P.eval 0 + (P.eval (EuclideanSpace.single 0 1).ofLp - P.eval 0) * w.ofLp 0 +
              (P.eval (EuclideanSpace.single 1 1).ofLp - P.eval 0) * w.ofLp 1 := by
          intro w
          rw [MvPolynomial.eval_eq']
          have hsupp : ∀ m ∈ P.support, m 0 + m 1 ≤ 1 := by
            intro m hm
            have hd := (MvPolynomial.le_totalDegree hm).trans hP_deg
            simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hd
          let S3 : Finset (Fin 2 →₀ ℕ) :=
            insert 0 (insert (Finsupp.single 0 1) {Finsupp.single 1 1})
          have hsub : P.support ⊆ S3 := by
            intro m hm
            have hm01 := hsupp m hm
            have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by
              omega
            rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
            · refine Finset.mem_insert.mpr (Or.inl ?_)
              ext j; fin_cases j <;> simp [h0, h1]
            · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ?_)))
              ext j; fin_cases j <;> simp [h0, h1]
            · refine Finset.mem_insert.mpr
                (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))))
              ext j; fin_cases j <;> simp [h0, h1]
          have hsum_S3 : ∀ u : Fin 2 → ℝ,
              (∑ m ∈ P.support, P.coeff m * ∏ i : Fin 2, u i ^ m i) =
                P.coeff 0 + P.coeff (Finsupp.single 0 1) * u 0 +
                  P.coeff (Finsupp.single 1 1) * u 1 := by
            intro u
            rw [Finset.sum_subset hsub (fun m _ hm_not ↦ by
              simp [MvPolynomial.notMem_support_iff.mp hm_not])]
            have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
              intro h; exact absurd (congrArg (fun f ↦ f 0) h) (by simp)
            have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
              intro h; exact absurd (congrArg (fun f ↦ f 1) h) (by simp)
            have h12 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := by
              intro h; exact absurd (congrArg (fun f ↦ f 0) h) (by simp)
            simp [S3, Finset.sum_insert, h01, h02, h12, Fin.prod_univ_two, add_assoc]
          have hew := hsum_S3 w.ofLp
          have he0 := hsum_S3 0
          have hee0 := hsum_S3 (EuclideanSpace.single (0 : Fin 2) 1).ofLp
          have hee1 := hsum_S3 (EuclideanSpace.single (1 : Fin 2) 1).ofLp
          simp only [MvPolynomial.eval_eq']
          rw [hew, he0, hee0, hee1]
          simp [EuclideanSpace.single]
        rw [add_comm v z, hP_lin (z + v), hP_lin z]
        simp
        ring }
  have hqA : Set.EqOn q A T.closedInterior := fun z hz ↦ (hqp hz).trans (hP_eq z)
  have hvert_in : ∀ i : Fin 3, T.points i ∈ T.closedInterior := fun i ↦ by
    rw [← convexHull_triVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_triVertices_iff.mpr ⟨i, rfl⟩))
  have hsum1 : ∑ i : Fin 3, FiniteElement.barycentricCoord T i x = 1 :=
    FiniteElement.sum_barycentricCoord T x
  have hcomb_x : Finset.univ.affineCombination ℝ T.points
      (fun i : Fin 3 ↦ FiniteElement.barycentricCoord T i x) = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    have hb_eq : (⇑(FiniteElement.simplexAffineBasis T) : Fin 3 → Euc2) = T.points :=
      funext fun j ↦ FiniteElement.simplexAffineBasis_apply T j
    have hlin := (FiniteElement.simplexAffineBasis T).linear_combination_coord_eq_self x
    simpa only [FiniteElement.barycentricCoord_def, hb_eq] using hlin
  have hmap := Finset.map_affineCombination Finset.univ T.points
    (fun i : Fin 3 ↦ FiniteElement.barycentricCoord T i x) hsum1 A
  rw [hcomb_x, Finset.affineCombination_eq_linear_combination _ _ _ hsum1] at hmap
  rw [hqA hx, hmap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, hqA (hvert_in i)]

/-- Every conforming continuous piecewise-affine function on `T_b` vanishing on `frontier D`
agrees on `closure D` with the nodal interpolant of its interior vertex values. -/
theorem lagrangeSimplexSubmodule_eqOn_nodalSum {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq0 : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) :
    Set.EqOn q.1
      (fun x ↦ ∑ ξ : T_b.interiorVertices,
        q.1 ξ.1 * (hatLagrange T_b ξ.1 ξ.2 : Euc2 → ℝ) x)
      (closure (D : Set Euc2)) := by
  classical
  intro x hx
  rw [← T_b.conforming.iUnion_closedInterior, Set.mem_iUnion] at hx
  obtain ⟨T, hxT⟩ := hx
  rw [Set.mem_iUnion] at hxT
  obtain ⟨hT, hxT'⟩ := hxT
  obtain ⟨p, hp, hqp⟩ := q.2.2 T hT
  have hsum_V :
      (∑ η ∈ T_b.vertices, q.1 η * T_b.toSimplicialComplex.nodalP1Basis η x) =
        ∑ ξ : T_b.interiorVertices, q.1 ξ.1 * (hatLagrange T_b ξ.1 ξ.2 : Euc2 → ℝ) x := by
    rw [← Finset.sum_subset
      (fun η hη ↦ ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp hη).1)]
    · rw [← Finset.sum_coe_sort]
      rfl
    · intro η hηV hη_not
      have hη_fr : η ∈ frontier (D : Set Euc2) := by
        by_contra hnot_fr
        exact hη_not ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr ⟨hηV, hnot_fr⟩)
      simp [hq0 η hη_fr]
  dsimp only
  rw [← hsum_V]
  have hbasis_T : ∀ η ∈ T_b.vertices,
      T_b.toSimplicialComplex.nodalP1Basis η x =
        ∑ i : Fin 3, if T.points i = η then FiniteElement.barycentricCoord T i x else 0 := by
    intro η _
    have h1 := nodalP1Basis_eqOn_localHatAffine T_b hT η hxT'
    rw [h1, localHatAffine_apply]
  calc
    q.1 x = ∑ i : Fin 3, FiniteElement.barycentricCoord T i x * q.1 (T.points i) :=
      (polyFunSubmodule_one_eqOn_simplex_nodal hp hqp hxT').symm
    _ = ∑ i : Fin 3, ∑ η ∈ T_b.vertices,
          q.1 η * (if T.points i = η then FiniteElement.barycentricCoord T i x else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiV : T.points i ∈ T_b.vertices :=
          T_b.mem_vertices_iff.mpr ⟨T, hT, mem_triVertices_iff.mpr ⟨i, rfl⟩⟩
        have hterm : ∀ η ∈ T_b.vertices,
            q.1 η * (if T.points i = η then FiniteElement.barycentricCoord T i x else 0) =
              if T.points i = η then
                FiniteElement.barycentricCoord T i x * q.1 (T.points i) else 0 := by
          intro η _
          split_ifs with hηi
          · rw [← hηi, mul_comm]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
        simp [hiV]
    _ = ∑ η ∈ T_b.vertices, q.1 η * T_b.toSimplicialComplex.nodalP1Basis η x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η hη ↦ ?_
        rw [hbasis_T η hη, Finset.mul_sum]

/-- Any conforming continuous piecewise-affine function on `T_b` vanishing on `frontier D`
belongs to `feSpace T_b` via `lagrangeToDirichletH10 T_b`. -/
theorem lagrangeToDirichletH10_mem_feSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq0 : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) :
    lagrangeToDirichletH10 T_b q hq0 ∈ feSpace T_b := by
  let v : feSpace T_b := ∑ ξ : T_b.interiorVertices, (q.1 ξ.1) • feBasis T_b ξ
  suffices h : lagrangeToDirichletH10 T_b q hq0 = v.1 from h ▸ v.2
  rw [← lagrangeToDirichletH10_feEval T_b v]
  have heq_cl := lagrangeSimplexSubmodule_eqOn_nodalSum T_b q hq0
  have heq_ae : (q.1 : Euc2 → ℝ) =ᵐ[volume.restrict (D : Set Euc2)]
      (feEval T_b v : Euc2 → ℝ) := by
    refine (ae_restrict_iff' D.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have h1 := heq_cl (subset_closure hx)
    have h2 : (feEval T_b v : Euc2 → ℝ) x =
        ∑ ξ : T_b.interiorVertices, q.1 ξ.1 * (hatLagrange T_b ξ.1 ξ.2 : Euc2 → ℝ) x := by
      simp only [v, feEval_sum, feEval_smul, feEval_hatBasis, Submodule.coe_sum,
        SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h1.trans h2.symm
  ext1
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  apply MeasureTheory.Lp.ext
  change TauCeti.W1p.value (FiniteElement.lagrangeToW1p T_b.conforming q) =ᵐ[
      volume.restrict (D : Set Euc2)]
    TauCeti.W1p.value (FiniteElement.lagrangeToW1p T_b.conforming (feEval T_b v))
  exact (FiniteElement.value_lagrangeToW1p_ae T_b.conforming q).trans
    (heq_ae.trans (FiniteElement.value_lagrangeToW1p_ae T_b.conforming (feEval T_b v)).symm)

private def liftLagrangeOfRefinement {D : Opens Euc2} {T_b T_c : SimplicialMesh2D D}
    (href : IsNVBRefinement T_b T_c)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1) :
    FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_c.mesh 1 where
  val := (q : Euc2 → ℝ)
  property := ⟨q.2.1, fun U hU ↦ by
    obtain ⟨T, hT, hUT⟩ := href.closedInterior_subset_parent hU
    obtain ⟨p, hp, hqp⟩ := q.2.2 T hT
    exact ⟨p, hp, hqp.mono hUT⟩⟩

private lemma lagrangeToDirichletH10_liftLagrangeOfRefinement {D : Opens Euc2}
    {T_b T_c : SimplicialMesh2D D} (href : IsNVBRefinement T_b T_c)
    (q : FiniteElement.lagrangeSimplexSubmodule (D : Set Euc2) T_b.mesh 1)
    (hq0 : ∀ x ∈ frontier (D : Set Euc2), q.1 x = 0) :
    lagrangeToDirichletH10 T_c (liftLagrangeOfRefinement href q) hq0 =
      lagrangeToDirichletH10 T_b q hq0 := by
  ext1
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  apply MeasureTheory.Lp.ext
  change TauCeti.W1p.value (FiniteElement.lagrangeToW1p T_c.conforming
    (liftLagrangeOfRefinement href q)) =ᵐ[volume.restrict (D : Set Euc2)]
    TauCeti.W1p.value (FiniteElement.lagrangeToW1p T_b.conforming q)
  exact (FiniteElement.value_lagrangeToW1p_ae T_c.conforming
    (liftLagrangeOfRefinement href q)).trans
    (FiniteElement.value_lagrangeToW1p_ae T_b.conforming q).symm

/-- **Nestedness of Finite Element Spaces (`X_• \subseteq X_∘`)**: If `T_c` is any conforming
NVB refinement of `T_b`, then `feSpace T_b ≤ feSpace T_c`. -/
theorem feSpace_mono {D : Opens Euc2} {T_b T_c : SimplicialMesh2D D}
    (href : IsNVBRefinement T_b T_c) :
    feSpace T_b ≤ feSpace T_c := by
  rw [feSpace_def, Submodule.span_le]
  rintro _ ⟨ξ, rfl⟩
  rw [hatBasis, ← lagrangeToDirichletH10_liftLagrangeOfRefinement href]
  exact lagrangeToDirichletH10_mem_feSpace T_c
    (liftLagrangeOfRefinement href (hatLagrange T_b ξ.1 ξ.2)) (hatLagrange_frontier T_b ξ.2)

/-- The hierarchical detail space `Y_\bullet = \mathrm{span}\{\widehat{\varphi}_{\bullet,\xi} :
\xi \in \mathcal{N}_\bullet^+\} \subseteq \widehat{X}_\bullet`. -/
def detailSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D) : Submodule ℝ (DirichletH10 D) :=
  Submodule.span ℝ (Set.range fun ξ : newInteriorVertices T_b ↦
    hatBasis (uniformRefine T_b)
      ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩)

theorem detailSpace_def {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    detailSpace T_b =
      Submodule.span ℝ (Set.range fun ξ : newInteriorVertices T_b ↦
        hatBasis (uniformRefine T_b)
          ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩) := by
  rfl

/-- `detailSpace T_b` is a subspace of the uniformly refined space `feSpace (uniformRefine T_b)`.
-/
theorem detailSpace_le_feSpace_uniformRefine {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    detailSpace T_b ≤ feSpace (uniformRefine T_b) := by
  rw [detailSpace_def, Submodule.span_le]
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.subset_span ⟨_, rfl⟩

private lemma sum_uniformRefine_interiorVertices {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    {M_mod : Type*} [AddCommMonoid M_mod]
    (f : (uniformRefine T_b).interiorVertices → M_mod) :
    (∑ ζ : (uniformRefine T_b).interiorVertices, f ζ) =
      (∑ η : T_b.interiorVertices,
        f ⟨η.1, interiorVertices_subset_uniformRefine T_b η.2⟩) +
      (∑ ξ : newInteriorVertices T_b,
        f ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩) := by
  classical
  let S_coarse : Finset (uniformRefine T_b).interiorVertices :=
    Finset.univ.filter fun ζ ↦ ζ.1 ∈ T_b.interiorVertices
  let S_new : Finset (uniformRefine T_b).interiorVertices :=
    Finset.univ.filter fun ζ ↦ ζ.1 ∉ T_b.interiorVertices
  have hpart : (Finset.univ : Finset (uniformRefine T_b).interiorVertices) =
      S_coarse ∪ S_new := by
    ext ζ
    simp only [S_coarse, S_new, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ Classical.em _, fun _ ↦ trivial⟩
  have hdisj : Disjoint S_coarse S_new := by
    refine Finset.disjoint_left.mpr fun ζ h1 h2 ↦ ?_
    simp only [S_coarse, S_new, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · symm
    refine Finset.sum_bij
      (fun (η : T_b.interiorVertices) (_ : η ∈ Finset.univ) ↦
        (⟨η.1, interiorVertices_subset_uniformRefine T_b η.2⟩ :
          (uniformRefine T_b).interiorVertices))
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun ζ hζ ↦ by
        simp only [S_coarse, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
        exact ⟨⟨ζ.1, hζ⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.sum_bij
      (fun (ξ : newInteriorVertices T_b) (_ : ξ ∈ Finset.univ) ↦
        (⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩ :
          (uniformRefine T_b).interiorVertices))
      (fun ξ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ ((mem_newInteriorVertices_iff T_b).mp ξ.2).1.2
          ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp h).1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun ζ hζ ↦ by
        simp only [S_new, Finset.mem_filter, Finset.mem_univ, true_and] at hζ
        have hξ_mem : ζ.1 ∈ newInteriorVertices T_b := by
          rw [newInteriorVertices_eq_interiorVertices_sdiff]
          exact Finset.mem_sdiff.mpr ⟨ζ.2, fun hV ↦ hζ
            ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr
              ⟨hV, ((SimplicialMesh2D.mem_interiorVertices_iff (uniformRefine T_b)).mp ζ.2).2⟩)⟩
        exact ⟨⟨ζ.1, hξ_mem⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Two-level expansion of a coarse hat basis element `\varphi_{\bullet,\eta}` in the uniformly
refined hat basis:
`\varphi_{\bullet,\eta} = \widehat{\varphi}_{\bullet,\eta} +
\sum_{\xi \in \mathcal{N}_\bullet^+} \varphi_{\bullet,\eta}(\xi)\,\widehat{\varphi}_{\bullet,\xi}`.
-/
theorem hatBasis_eq_fine_add_detail {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (η : T_b.interiorVertices) :
    hatBasis T_b η =
      hatBasis (uniformRefine T_b)
        ⟨η.1, interiorVertices_subset_uniformRefine T_b η.2⟩ +
      ∑ ξ : newInteriorVertices T_b,
        (hatLagrange T_b η.1 η.2 : Euc2 → ℝ) ξ.1 •
          hatBasis (uniformRefine T_b)
            ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩ := by
  classical
  have href := isNVBRefinement_uniformRefine T_b
  have hmem : hatBasis T_b η ∈ feSpace (uniformRefine T_b) :=
    feSpace_mono href (Submodule.subset_span ⟨η, rfl⟩)
  let w : feSpace (uniformRefine T_b) := ⟨hatBasis T_b η, hmem⟩
  have hev_eq : Set.EqOn (feEval (uniformRefine T_b) w : Euc2 → ℝ)
      (hatLagrange T_b η.1 η.2 : Euc2 → ℝ) (closure (D : Set Euc2)) := by
    refine lagrangeToDirichletH10_injective (uniformRefine T_b)
      (q₁ := feEval (uniformRefine T_b) w)
      (q₂ := liftLagrangeOfRefinement href (hatLagrange T_b η.1 η.2))
      (hq₁ := feEval_frontier (uniformRefine T_b) w)
      (hq₂ := hatLagrange_frontier T_b η.2) ?_
    rw [lagrangeToDirichletH10_feEval, lagrangeToDirichletH10_liftLagrangeOfRefinement]
    rfl
  have hexp := eq_sum_feEval_smul_hatBasis (uniformRefine T_b) w
  rw [← show (w : DirichletH10 D) = hatBasis T_b η from rfl, hexp,
    sum_uniformRefine_interiorVertices T_b]
  congr 1
  · rw [Finset.sum_eq_single η]
    · have hcl : η.1 ∈ closure (D : Set Euc2) :=
        subset_closure (T_b.interiorVertices_subset_domain η.1 η.2)
      have hη_v : η.1 ∈ T_b.toSimplicialComplex.vertices := by
        rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
        exact ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp η.2).1
      rw [hev_eq hcl, hatLagrange_apply,
        T_b.toSimplicialComplex.nodalP1Basis_self_of_mem_vertices hη_v, one_smul]
    · intro ζ _ hne
      have hcl : ζ.1 ∈ closure (D : Set Euc2) :=
        subset_closure (T_b.interiorVertices_subset_domain ζ.1 ζ.2)
      have hζ_v : ζ.1 ∈ T_b.toSimplicialComplex.vertices := by
        rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
        exact ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp ζ.2).1
      rw [hev_eq hcl, hatLagrange_apply,
        T_b.toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hζ_v
          (fun h ↦ hne (Subtype.ext h)), zero_smul]
    · intro hnot
      exact (hnot (Finset.mem_univ η)).elim
  · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hcl : ξ.1 ∈ closure (D : Set Euc2) :=
      subset_closure (newInteriorVertices_subset_domain T_b ξ.1 ξ.2)
    rw [hev_eq hcl]

/-- **Two-Level Span Identity (`\widehat{X}_\bullet = X_\bullet + Y_\bullet`)**. -/
theorem feSpace_uniformRefine_eq_sup {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    feSpace (uniformRefine T_b) = feSpace T_b ⊔ detailSpace T_b := by
  apply le_antisymm
  · rw [feSpace_def, Submodule.span_le]
    rintro _ ⟨ζ, rfl⟩
    by_cases hζ_coarse : ζ.1 ∈ T_b.interiorVertices
    · have hexp := hatBasis_eq_fine_add_detail T_b ⟨ζ.1, hζ_coarse⟩
      have hcoarse_mem : hatBasis T_b ⟨ζ.1, hζ_coarse⟩ ∈ feSpace T_b ⊔ detailSpace T_b :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨⟨ζ.1, hζ_coarse⟩, rfl⟩)
      have hdet_mem :
          (∑ ξ : newInteriorVertices T_b,
            (hatLagrange T_b ζ.1 hζ_coarse : Euc2 → ℝ) ξ.1 •
              hatBasis (uniformRefine T_b)
                ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩) ∈
            feSpace T_b ⊔ detailSpace T_b := by
        refine Submodule.sum_mem _ fun ξ _ ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨ξ, rfl⟩)
      have hdiff := Submodule.sub_mem _ hcoarse_mem hdet_mem
      have heq_sub : hatBasis (uniformRefine T_b) ζ =
          hatBasis T_b ⟨ζ.1, hζ_coarse⟩ -
            ∑ ξ : newInteriorVertices T_b,
              (hatLagrange T_b ζ.1 hζ_coarse : Euc2 → ℝ) ξ.1 •
                hatBasis (uniformRefine T_b)
                  ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩ := by
        rw [hexp, add_sub_cancel_right]
      rwa [heq_sub]
    · have hξ_mem : ζ.1 ∈ newInteriorVertices T_b := by
        rw [newInteriorVertices_eq_interiorVertices_sdiff]
        classical
        exact Finset.mem_sdiff.mpr ⟨ζ.2, fun hV ↦ hζ_coarse
          ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr
            ⟨hV, ((SimplicialMesh2D.mem_interiorVertices_iff (uniformRefine T_b)).mp ζ.2).2⟩)⟩
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨ζ.1, hξ_mem⟩, rfl⟩)
  · exact sup_le (feSpace_mono (isNVBRefinement_uniformRefine T_b))
      (detailSpace_le_feSpace_uniformRefine T_b)

/-- **Two-Level Direct Sum Disjointness (`X_\bullet \cap Y_\bullet = \{0\}`)**: Together with
`feSpace_uniformRefine_eq_sup`, this establishes `\widehat{X}_\bullet = X_\bullet \oplus Y_\bullet`.
-/
theorem disjoint_feSpace_detailSpace {D : Opens Euc2} (T_b : SimplicialMesh2D D) :
    Disjoint (feSpace T_b) (detailSpace T_b) := by
  classical
  rw [Submodule.disjoint_def]
  intro u huX huY
  have href := isNVBRefinement_uniformRefine T_b
  have hu_fine : u ∈ feSpace (uniformRefine T_b) :=
    feSpace_mono href huX
  have hY_vanish : ∀ (w : DirichletH10 D) (hw : w ∈ detailSpace T_b),
      ∀ η ∈ T_b.interiorVertices,
        (feEval (uniformRefine T_b)
          ⟨w, detailSpace_le_feSpace_uniformRefine T_b hw⟩ : Euc2 → ℝ) η = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨ξ, rfl⟩
        intro η hη
        let ξ_fine : (uniformRefine T_b).interiorVertices :=
          ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩
        have hbasis_eq :
            (⟨hatBasis (uniformRefine T_b) ξ_fine,
              detailSpace_le_feSpace_uniformRefine T_b
                (Submodule.subset_span ⟨ξ, rfl⟩)⟩ : feSpace (uniformRefine T_b)) =
              feBasis (uniformRefine T_b) ξ_fine :=
          Subtype.ext (feBasis_apply (uniformRefine T_b) ξ_fine).symm
        rw [hbasis_eq, feEval_hatBasis, hatLagrange_apply]
        have hη_v : η ∈ (uniformRefine T_b).toSimplicialComplex.vertices := by
          rw [(uniformRefine T_b).toSimplicialComplex_vertices, Finset.mem_coe]
          exact ((SimplicialMesh2D.mem_interiorVertices_iff (uniformRefine T_b)).mp
            (interiorVertices_subset_uniformRefine T_b hη)).1
        refine (uniformRefine T_b).toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hη_v ?_
        intro h_eq
        exact ((mem_newInteriorVertices_iff T_b).mp ξ.2).1.2
          (h_eq ▸ ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp hη).1)
    | zero =>
        intro η _
        have hz0 : (⟨0, detailSpace_le_feSpace_uniformRefine T_b (Submodule.zero_mem _)⟩ :
            feSpace (uniformRefine T_b)) = 0 := rfl
        rw [hz0, feEval_zero]
        rfl
    | add x y hx hy ihx ihy =>
        intro η hη
        have hadd :
            (⟨x + y, detailSpace_le_feSpace_uniformRefine T_b
              (Submodule.add_mem _ hx hy)⟩ : feSpace (uniformRefine T_b)) =
              ⟨x, detailSpace_le_feSpace_uniformRefine T_b hx⟩ +
                ⟨y, detailSpace_le_feSpace_uniformRefine T_b hy⟩ := rfl
        rw [hadd, feEval_add]
        simp [ihx η hη, ihy η hη]
    | smul c x hx ihx =>
        intro η hη
        have hsmul :
            (⟨c • x, detailSpace_le_feSpace_uniformRefine T_b
              (Submodule.smul_mem _ c hx)⟩ : feSpace (uniformRefine T_b)) =
              c • ⟨x, detailSpace_le_feSpace_uniformRefine T_b hx⟩ := rfl
        rw [hsmul, feEval_smul]
        simp [ihx η hη]
  have hu_eq_coarse :
      Set.EqOn (feEval (uniformRefine T_b) ⟨u, hu_fine⟩ : Euc2 → ℝ)
        (feEval T_b ⟨u, huX⟩ : Euc2 → ℝ) (closure (D : Set Euc2)) := by
    refine lagrangeToDirichletH10_injective (uniformRefine T_b)
      (q₁ := feEval (uniformRefine T_b) ⟨u, hu_fine⟩)
      (q₂ := liftLagrangeOfRefinement href (feEval T_b ⟨u, huX⟩))
      (hq₁ := feEval_frontier (uniformRefine T_b) ⟨u, hu_fine⟩)
      (hq₂ := feEval_frontier T_b ⟨u, huX⟩) ?_
    rw [lagrangeToDirichletH10_feEval, lagrangeToDirichletH10_liftLagrangeOfRefinement,
      lagrangeToDirichletH10_feEval]
  have huX_zero : (⟨u, huX⟩ : feSpace T_b) = 0 := by
    refine eq_of_feEval_eqOn_interiorVertices T_b fun η hη ↦ ?_
    have hcl : η ∈ closure (D : Set Euc2) :=
      subset_closure (T_b.interiorVertices_subset_domain η hη)
    rw [← hu_eq_coarse hcl, hY_vanish u huY η hη, feEval_zero]
    rfl
  exact congrArg Subtype.val huX_zero

/-- **Two-Level Nodal Decomposition**: Every `\widehat{w} \in \widehat{X}_\bullet` splits
uniquely as `\widehat{w} = I_\bullet \widehat{w} +
\sum_{\xi \in \mathcal{N}_\bullet^+} (\widehat{w}(\xi) - (I_\bullet \widehat{w})(\xi))\,
\widehat{\varphi}_{\bullet,\xi}`, where `I_\bullet \widehat{w} \in X_\bullet` is the coarse
nodal interpolant agreeing with `\widehat{w}` on `\mathcal{N}_\bullet`. -/
theorem exists_twoLevel_nodal_decomp {D : Opens Euc2} (T_b : SimplicialMesh2D D)
    (w : feSpace (uniformRefine T_b)) :
    ∃ v : feSpace T_b,
      (∀ η ∈ T_b.vertices,
        (feEval T_b v : Euc2 → ℝ) η = (feEval (uniformRefine T_b) w : Euc2 → ℝ) η) ∧
      (w : DirichletH10 D) =
        (v : DirichletH10 D) +
          ∑ ξ : newInteriorVertices T_b,
            ((feEval (uniformRefine T_b) w : Euc2 → ℝ) ξ.1 -
              (feEval T_b v : Euc2 → ℝ) ξ.1) •
              hatBasis (uniformRefine T_b)
                ⟨ξ.1, newInteriorVertices_subset_uniformRefine_interiorVertices T_b ξ.2⟩ := by
  classical
  have href := isNVBRefinement_uniformRefine T_b
  let v : feSpace T_b :=
    ∑ η : T_b.interiorVertices,
      ((feEval (uniformRefine T_b) w : Euc2 → ℝ) η.1) • feBasis T_b η
  have hv_vertices : ∀ η ∈ T_b.vertices,
      (feEval T_b v : Euc2 → ℝ) η = (feEval (uniformRefine T_b) w : Euc2 → ℝ) η := by
    intro η hηV
    by_cases hη_fr : η ∈ frontier (D : Set Euc2)
    · rw [feEval_frontier T_b v η hη_fr, feEval_frontier (uniformRefine T_b) w η hη_fr]
    · have hη_int : η ∈ T_b.interiorVertices :=
        (SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr ⟨hηV, hη_fr⟩
      have hev_v : (feEval T_b v : Euc2 → ℝ) η =
          ∑ ζ : T_b.interiorVertices,
            (feEval (uniformRefine T_b) w : Euc2 → ℝ) ζ.1 *
              (hatLagrange T_b ζ.1 ζ.2 : Euc2 → ℝ) η := by
        simp only [v, feEval_sum, feEval_smul, feEval_hatBasis, Submodule.coe_sum,
          SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hev_v, Finset.sum_eq_single ⟨η, hη_int⟩]
      · have hη_v : η ∈ T_b.toSimplicialComplex.vertices := by
          rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
          exact hηV
        rw [hatLagrange_apply, T_b.toSimplicialComplex.nodalP1Basis_self_of_mem_vertices hη_v,
          mul_one]
      · intro ζ _ hne
        have hη_v : η ∈ T_b.toSimplicialComplex.vertices := by
          rw [T_b.toSimplicialComplex_vertices, Finset.mem_coe]
          exact hηV
        rw [hatLagrange_apply, T_b.toSimplicialComplex.nodalP1Basis_ne_of_mem_vertices hη_v
          (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
  have hv_fine : (v : DirichletH10 D) ∈ feSpace (uniformRefine T_b) :=
    feSpace_mono href v.2
  let v_fine : feSpace (uniformRefine T_b) := ⟨v.1, hv_fine⟩
  have hv_fine_eval : Set.EqOn (feEval (uniformRefine T_b) v_fine : Euc2 → ℝ)
      (feEval T_b v : Euc2 → ℝ) (closure (D : Set Euc2)) := by
    refine lagrangeToDirichletH10_injective (uniformRefine T_b)
      (q₁ := feEval (uniformRefine T_b) v_fine)
      (q₂ := liftLagrangeOfRefinement href (feEval T_b v))
      (hq₁ := feEval_frontier (uniformRefine T_b) v_fine)
      (hq₂ := feEval_frontier T_b v) ?_
    rw [lagrangeToDirichletH10_feEval, lagrangeToDirichletH10_liftLagrangeOfRefinement,
      lagrangeToDirichletH10_feEval]
  let r : feSpace (uniformRefine T_b) := w - v_fine
  have hr_apply : ∀ z : Euc2, (feEval (uniformRefine T_b) r : Euc2 → ℝ) z =
      (feEval (uniformRefine T_b) w : Euc2 → ℝ) z -
        (feEval (uniformRefine T_b) v_fine : Euc2 → ℝ) z := by
    intro z
    simp only [r, feEval_sub, Submodule.coe_sub, Pi.sub_apply]
  refine ⟨v, hv_vertices, ?_⟩
  have hw_eq : (w : DirichletH10 D) = (v : DirichletH10 D) + (r : DirichletH10 D) := by
    simp [r, v_fine]
  rw [hw_eq]
  congr 1
  rw [eq_sum_feEval_smul_hatBasis (uniformRefine T_b) r, sum_uniformRefine_interiorVertices T_b]
  have hcoarse_zero :
      (∑ η : T_b.interiorVertices,
        (feEval (uniformRefine T_b) r : Euc2 → ℝ) η.1 •
          hatBasis (uniformRefine T_b) ⟨η.1, interiorVertices_subset_uniformRefine T_b η.2⟩) =
        0 := by
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    have hcl : η.1 ∈ closure (D : Set Euc2) :=
      subset_closure (T_b.interiorVertices_subset_domain η.1 η.2)
    rw [hr_apply η.1, hv_fine_eval hcl,
      hv_vertices η.1 ((SimplicialMesh2D.mem_interiorVertices_iff T_b).mp η.2).1,
      sub_self, zero_smul]
  rw [hcoarse_zero, zero_add]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hcl : ξ.1 ∈ closure (D : Set Euc2) :=
    subset_closure (newInteriorVertices_subset_domain T_b ξ.1 ξ.2)
  rw [hr_apply ξ.1, hv_fine_eval hcl]

end TwoLevelDecomposition

/-! ### 3. Samplewise Discrete Galerkin and SC-FEM Approximations -/

section SamplewiseAndSCFEM

namespace ParamEllipticProblem

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))]
  {M : ℕ} (P : ParamEllipticProblem D M)

/-- Samplewise discrete Galerkin solution `u_{\bullet\bar{y}} \in X_\bullet` solving
`B_{\bar{y}}(u_{\bullet\bar{y}}, v_\bullet) = F(v_\bullet)` for all `v_\bullet \in X_\bullet`. -/
def samplewiseGalerkin (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) : feSpace T_b :=
  have : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  (P.isCoercive_samplewiseBilin ybar hybar).galerkinSolution (feSpace T_b) P.F

/-- Discrete variational identity `B_{\bar{y}}(u_{\bullet\bar{y}}, v) = F(v)` for all
`v ∈ feSpace T_b`. -/
theorem samplewiseBilin_samplewiseGalerkin_eq (T_b : SimplicialMesh2D D)
    (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar)
    {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar (P.samplewiseGalerkin T_b ybar hybar) v = P.F v := by
  have : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  exact (P.isCoercive_samplewiseBilin ybar hybar).apply_galerkinSolution_eq (feSpace T_b) P.F hv

/-- Uniqueness of the samplewise discrete Galerkin solution `u_{\bullet\bar{y}} ∈ feSpace T_b`. -/
theorem eq_samplewiseGalerkin (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) {u : feSpace T_b}
    (hu : ∀ v ∈ feSpace T_b, P.samplewiseBilin ybar hybar u v = P.F v) :
    u = P.samplewiseGalerkin T_b ybar hybar := by
  have : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  exact (P.isCoercive_samplewiseBilin ybar hybar).eq_galerkinSolution (feSpace T_b) hu

/-- Samplewise Galerkin orthogonality `B_{\bar{y}}(u_{\bar{y}} - u_{\bullet\bar{y}}, v) = 0` for
all `v ∈ feSpace T_b`. -/
theorem galerkin_orthogonality_samplewise (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar
      (P.samplewiseSolution ybar hybar - P.samplewiseGalerkin T_b ybar hybar) v = 0 := by
  rw [map_sub, sub_apply, P.samplewiseBilin_samplewiseSolution_eq,
    P.samplewiseBilin_samplewiseGalerkin_eq T_b ybar hybar hv, sub_self]

/-- Enhanced samplewise discrete Galerkin solution `\widehat{u}_{\bullet\bar{y}} \in
\widehat{X}_\bullet = feSpace (uniformRefine T_b)`. -/
def enhancedSamplewiseGalerkin (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) : feSpace (uniformRefine T_b) :=
  P.samplewiseGalerkin (uniformRefine T_b) ybar hybar

/-- Two-level Galerkin orthogonality `B_{\bar{y}}(\widehat{u}_{\bullet\bar{y}} -
u_{\bullet\bar{y}}, v) = 0` for all `v ∈ feSpace T_b`. -/
theorem twoLevel_galerkin_orthogonality (T_b : SimplicialMesh2D D) (ybar : ParamDomain M)
    (hybar : P.IsSampleAdmissible ybar) {v : DirichletH10 D} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar
      ((P.enhancedSamplewiseGalerkin T_b ybar hybar : DirichletH10 D) -
        P.samplewiseGalerkin T_b ybar hybar) v = 0 := by
  have hv_fine : v ∈ feSpace (uniformRefine T_b) :=
    feSpace_mono (isNVBRefinement_uniformRefine T_b) hv
  dsimp only [enhancedSamplewiseGalerkin]
  rw [map_sub, sub_apply,
    P.samplewiseBilin_samplewiseGalerkin_eq (uniformRefine T_b) ybar hybar hv_fine,
    P.samplewiseBilin_samplewiseGalerkin_eq T_b ybar hybar hv, sub_self]

/-- Continuous stochastic collocation finite element (SC-FEM) approximation
`u_\bullet^{SC}(y) := \sum_{\bar{y} \in \mathcal{Y}_\bullet} u_{\bullet\bar{y}}\,
L_{\bullet\bar{y}}(y) \in C(\Gamma, H^1_0(D))`. -/
def scSolutionCont (T_b : SimplicialMesh2D D)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    C(ParamDomain M, DirichletH10 D) :=
  scInterpCont p hp_mem κ Λ fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D)
    else 0

/-- `L^2_\pi(\Gamma; H^1_0(D))` Bochner representative of the SC-FEM approximation `u_\bullet^{SC}`.
-/
def scSolution (T_b : SimplicialMesh2D D)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    CombinedSpace D (paramMeasure P.π_m) :=
  scInterpLp (paramMeasure P.π_m) 2 p hp_mem κ Λ fun y ↦
    if hy : y ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkin T_b y (hadm y hy) : DirichletH10 D)
    else 0

/-- Pointwise evaluation of `scSolutionCont` at a collocation node `\bar{y} \in \mathcal{Y}_\bullet`
equals `u_{\bullet\bar{y}}` when each 1D sequence `p m` is injective. -/
theorem scSolutionCont_eval_node (T_b : SimplicialMesh2D D)
    {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar)
    {ybar : ParamDomain M} (hybar : ybar ∈ sparseGridOnCube p hp_mem κ Λ) :
    P.scSolutionCont T_b p hp_mem κ Λ hadm ybar =
      (P.samplewiseGalerkin T_b ybar (hadm ybar hybar) : DirichletH10 D) := by
  dsimp only [scSolutionCont]
  rw [scInterpCont_eval_node hp_mem hp_inj κ Λ _ hybar]
  split_ifs
  rfl

/-- The continuous SC-FEM solution `scSolutionCont` belongs to the discrete SC-FEM space
`scFESpace p hp_mem κ Λ (feSpace T_b)`. -/
theorem scSolutionCont_mem_scFESpace (T_b : SimplicialMesh2D D)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ sparseGridOnCube p hp_mem κ Λ, P.IsSampleAdmissible ybar) :
    P.scSolutionCont T_b p hp_mem κ Λ hadm ∈
      scFESpace p hp_mem κ Λ (feSpace T_b) := by
  refine scInterpCont_mem_scFESpace p hp_mem κ Λ fun ybar hybar ↦ ?_
  have hval : (if hy : ybar ∈ sparseGridOnCube p hp_mem κ Λ then
      (P.samplewiseGalerkin T_b ybar (hadm ybar hy) : DirichletH10 D) else 0) =
      (P.samplewiseGalerkin T_b ybar (hadm ybar hybar) : DirichletH10 D) := by
    split_ifs
    rfl
  rw [hval]
  exact (P.samplewiseGalerkin T_b ybar (hadm ybar hybar)).2

end ParamEllipticProblem

/-- Exact total degree-of-freedom dimension of the SC-FEM space `V_\bullet = X_\bullet \otimes
\mathcal{P}_\bullet`:
`\dim(V_\bullet) = \#(\mathcal{N}_\bullet \setminus \partial D) \cdot \#\mathcal{Y}_\bullet`.
-/
theorem finrank_scFESpace_feSpace {D : Opens Euc2}
    [Fact (Bornology.IsBounded (D : Set Euc2))] (T_b : SimplicialMesh2D D)
    {M : ℕ} {p : Fin M → ℕ → ℝ} (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m))
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) :
    Module.finrank ℝ (scFESpace p hp_mem κ Λ (feSpace T_b)) =
      T_b.interiorVertices.card * (sparseGridOnCube p hp_mem κ Λ).card := by
  rw [finrank_scFESpace hp_mem hp_inj κ Λ (feSpace T_b), finrank_feSpace]

end SamplewiseAndSCFEM

end Papers.arxiv_2406_05028

end
