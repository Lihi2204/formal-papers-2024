module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Quiriny, Václav Kučera, Jonathan
   Lambrechts, Nicolas Moës, Jean-François Remacle, "The Tempered Finite Element Method",
   arXiv:2411.17564 (v1), https://arxiv.org/abs/2411.17564. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.MaximumAngle
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexCircumradius
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_17564.Basic
public import Papers.arxiv_2411_17564.LocalMapping

import Mathlib.Algebra.MvPolynomial.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Tempered Diffusion Formulation, Stiffness Assembly, and Planar Interpolation Lemmas

This module formalizes the tempered finite element formulation on a band submesh `\mathcal{B}`,
discrete well-posedness, and the planar interpolation estimates of `arXiv:2411.17564v1`
(Sections 2.2 and 3.1, Lemmas 1–3) under standard Lean axioms:

1. **Band submesh, tempered diffusion, and discrete well-posedness**: `bandSet`, `bulkMesh`,
   `bulkSet`, measure and integral splitting across `mesh \ bandMesh` and `bandMesh`,
   `temperedDiffusion`, `temperedBilinearForm`, elementwise equivalence with
   `temperedLocalStiffness` in 2D, `IsTemperedFEMSolution`, and `existsUnique_temperedFEMSolution`.
2. **Interpolation lemmas**: planar circumradius estimate `lem_circum`, Babuška–Aziz maximum-angle
   estimate `lem_Max_angle_cond`, and re-exported Young's inequality `lem_Young`.

## Main declarations

* `Papers.«arxiv-2411.17564».bandSet`, `bulkMesh`, `bulkSet`, `volume_real_bandSet`,
  `volume_real_bulkSet`, `temperedDiffusion`, `temperedBilinearForm`,
  `temperedBilinearForm_eq_sum_temperedLocalStiffness`, `IsTemperedFEMSolution`,
  `existsUnique_temperedFEMSolution`.
* `Papers.«arxiv-2411.17564».lem_circum`, `lem_Max_angle_cond`, `lem_Young`.

## Source correspondence

* `main.tex` (`arXiv:2411.17564v1`): Section 2.2
  (`\eqref{eq:Ktilde_K}`, `\eqref{eq:def_D}`, `\eqref{eq:FEM_mod}`) and Section 3.1
  (`\label{lem:circum}`, `\label{lem:Max_angle_cond}`, `\label{lem:Young}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17564

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Band Submesh, Tempered Diffusion `d(x)`, and Tempered FEM Problem -/

section BandAndTemperedFEM

variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}

/-- Closed union `\mathcal{B} = \bigcup_{T \in \mathrm{bandMesh}} T` of band simplices. -/
def bandSet (bandMesh : Finset MeshSimplex[d]) : Set Euc[d] :=
  ⋃ T ∈ bandMesh, T.closedInterior

theorem bandSet_def (bandMesh : Finset MeshSimplex[d]) :
    bandSet bandMesh = ⋃ T ∈ bandMesh, T.closedInterior := by rfl

@[simp, grind =]
theorem mem_bandSet_iff {bandMesh : Finset MeshSimplex[d]} {x : Euc[d]} :
    x ∈ bandSet bandMesh ↔ ∃ T ∈ bandMesh, x ∈ T.closedInterior := by
  simp [bandSet_def]

/-- Bulk submesh `mesh \ bandMesh` of non-band simplices. -/
def bulkMesh (mesh bandMesh : Finset MeshSimplex[d]) : Finset MeshSimplex[d] :=
  have _ : DecidableEq MeshSimplex[d] := Classical.decEq _
  mesh \ bandMesh

theorem bulkMesh_def (mesh bandMesh : Finset MeshSimplex[d]) :
    bulkMesh mesh bandMesh = @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _))
      mesh bandMesh := by rfl

@[simp, grind =]
theorem mem_bulkMesh_iff {mesh bandMesh : Finset MeshSimplex[d]} {T : MeshSimplex[d]} :
    T ∈ bulkMesh mesh bandMesh ↔ T ∈ mesh ∧ T ∉ bandMesh := by
  classical
  simp [bulkMesh]

/-- `bulkMesh mesh bandMesh` is a subset of `mesh`. -/
theorem bulkMesh_subset (mesh bandMesh : Finset MeshSimplex[d]) :
    bulkMesh mesh bandMesh ⊆ mesh := fun _ h ↦ (mem_bulkMesh_iff.mp h).1

/-- Closed union `\bigcup_{T \in \mathrm{mesh} \setminus \mathrm{bandMesh}} T` of bulk cells. -/
def bulkSet (mesh bandMesh : Finset MeshSimplex[d]) : Set Euc[d] :=
  ⋃ T ∈ bulkMesh mesh bandMesh, T.closedInterior

theorem bulkSet_def (mesh bandMesh : Finset MeshSimplex[d]) :
    bulkSet mesh bandMesh = ⋃ T ∈ bulkMesh mesh bandMesh, T.closedInterior := by rfl

@[simp, grind =]
theorem mem_bulkSet_iff {mesh bandMesh : Finset MeshSimplex[d]} {x : Euc[d]} :
    x ∈ bulkSet mesh bandMesh ↔ ∃ T ∈ bulkMesh mesh bandMesh, x ∈ T.closedInterior := by
  simp [bulkSet_def]

/-- `bandSet bandMesh` is closed (finite union of closed simplices). -/
theorem isClosed_bandSet (bandMesh : Finset MeshSimplex[d]) : IsClosed (bandSet bandMesh) :=
  bandMesh.finite_toSet.isClosed_biUnion fun T _ ↦ FiniteElement.isClosed_closedInterior T

/-- `bandSet bandMesh` is compact (finite union of compact simplices). -/
theorem isCompact_bandSet (bandMesh : Finset MeshSimplex[d]) : IsCompact (bandSet bandMesh) :=
  bandMesh.isCompact_biUnion fun T _ ↦ FiniteElement.isCompact_closedInterior T

/-- `bandSet bandMesh` is Lebesgue measurable. -/
theorem measurableSet_bandSet (bandMesh : Finset MeshSimplex[d]) :
    MeasurableSet (bandSet bandMesh) :=
  (isClosed_bandSet bandMesh).measurableSet

/-- `bulkSet mesh bandMesh` is closed and hence measurable. -/
theorem measurableSet_bulkSet (mesh bandMesh : Finset MeshSimplex[d]) :
    MeasurableSet (bulkSet mesh bandMesh) :=
  ((bulkMesh mesh bandMesh).finite_toSet.isClosed_biUnion
    fun T _ ↦ FiniteElement.isClosed_closedInterior T).measurableSet

private lemma pairwise_aeDisjoint_closedInterior [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) :
    Set.Pairwise (S : Set MeshSimplex[d]) (AEDisjoint volume on fun T ↦ T.closedInterior) := by
  intro T₁ h₁ T₂ h₂ hne
  refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_) (measure_union_null
    (FiniteElement.volume_frontier_closedInterior_eq_zero T₁)
    (FiniteElement.volume_frontier_closedInterior_eq_zero T₂))
  by_cases hi₁ : x ∈ interior T₁.closedInterior
  · exact Or.inr ((FiniteElement.isClosed_closedInterior T₂).frontier_eq ▸
      ⟨hx₂, Set.disjoint_left.mp (hmesh.disjoint_interior (hS h₁) (hS h₂) hne) hi₁⟩)
  · exact Or.inl ((FiniteElement.isClosed_closedInterior T₁).frontier_eq ▸ ⟨hx₁, hi₁⟩)

private lemma setIntegral_biUnion_submesh [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) {g : Euc[d] → F}
    (hg : ∀ T ∈ S, IntegrableOn g T.closedInterior volume) :
    ∫ x in ⋃ T ∈ S, T.closedInterior, g x = ∑ T ∈ S, ∫ x in T.closedInterior, g x := by
  classical
  have hd := pairwise_aeDisjoint_closedInterior hmesh hS
  induction S using Finset.induction_on with
  | empty => simp
  | insert T t hTt ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hd hg ⊢
    have ht_sub : t ⊆ mesh := Finset.Subset.trans (Finset.subset_insert T t) hS
    have hdisj : AEDisjoint volume T.closedInterior (⋃ S' ∈ t, S'.closedInterior) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun S' hS' ↦
        (hd.2 S' hS' fun h ↦ hTt (h ▸ hS')).1
    rw [setIntegral_union₀ hdisj
      (Finset.measurableSet_biUnion t fun S' _ ↦
        (FiniteElement.isClosed_closedInterior S').measurableSet).nullMeasurableSet
      hg.1 (integrableOn_finset_iUnion.mpr hg.2), Finset.sum_insert hTt, ih ht_sub hg.2 hd.1]

/-- For any submesh `S ⊆ mesh`, `volume (⋃ T ∈ S, T.closedInterior) = ∑ T ∈ S, volume T`. -/
theorem volume_biUnion_submesh [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {S : Finset MeshSimplex[d]} (hS : S ⊆ mesh) :
    volume (⋃ T ∈ S, T.closedInterior) = ∑ T ∈ S, volume T.closedInterior := by
  classical
  have hd := pairwise_aeDisjoint_closedInterior hmesh hS
  induction S using Finset.induction_on with
  | empty => simp
  | insert T t hTt ih =>
    simp only [Finset.coe_insert, Set.pairwise_insert, Finset.set_biUnion_insert] at hd ⊢
    have ht_sub : t ⊆ mesh := Finset.Subset.trans (Finset.subset_insert T t) hS
    have hdisj : AEDisjoint volume T.closedInterior (⋃ S' ∈ t, S'.closedInterior) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun S' hS' ↦
        (hd.2 S' hS' fun h ↦ hTt (h ▸ hS')).1
    rw [measure_union₀ (Finset.measurableSet_biUnion t fun S' _ ↦
      (FiniteElement.isClosed_closedInterior S').measurableSet).nullMeasurableSet hdisj,
      Finset.sum_insert hTt, ih ht_sub hd.1]

/-- Exact Lebesgue measure of the band set `bandSet bandMesh`. -/
theorem volume_bandSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) :
    volume (bandSet bandMesh) = ∑ T ∈ bandMesh, volume T.closedInterior :=
  volume_biUnion_submesh hmesh hband

/-- Exact real Lebesgue measure `|B| = ∑_{T ∈ bandMesh} |T|` of `bandSet bandMesh`. -/
theorem volume_real_bandSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) :
    volume.real (bandSet bandMesh) = ∑ T ∈ bandMesh, volume.real T.closedInterior := by
  rw [Measure.real, volume_bandSet hmesh hband,
    ENNReal.toReal_sum fun T _ ↦ (FiniteElement.isCompact_closedInterior T).measure_lt_top.ne]
  rfl

/-- Exact Lebesgue measure of `bulkSet mesh bandMesh`. -/
theorem volume_bulkSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) :
    volume (bulkSet mesh bandMesh) = ∑ T ∈ bulkMesh mesh bandMesh, volume T.closedInterior :=
  volume_biUnion_submesh hmesh (bulkMesh_subset mesh bandMesh)

/-- Exact real Lebesgue measure `|bulkSet| = ∑_{T ∈ mesh \ bandMesh} |T|`. -/
theorem volume_real_bulkSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) :
    volume.real (bulkSet mesh bandMesh) =
      ∑ T ∈ bulkMesh mesh bandMesh, volume.real T.closedInterior := by
  rw [Measure.real, volume_bulkSet hmesh bandMesh,
    ENNReal.toReal_sum fun T _ ↦ (FiniteElement.isCompact_closedInterior T).measure_lt_top.ne]
  rfl

/-- Almost-everywhere set equality `Ω \ bandSet bandMesh =ᵐ[volume] bulkSet mesh bandMesh`. -/
theorem sdiff_bandSet_ae_eq_bulkSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) :
    Ω \ bandSet bandMesh =ᵐ[volume] bulkSet mesh bandMesh := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (t := ∅) (fun x ⟨⟨hxΩ, hxnb⟩, hxnbulk⟩ ↦ ?_) measure_empty
    obtain ⟨T, hTm, hxT⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ subset_closure hxΩ)
    have hTnb : T ∉ bandMesh := fun hTb ↦ hxnb (mem_iUnion₂.mpr ⟨T, hTb, hxT⟩)
    exact hxnbulk (mem_iUnion₂.mpr ⟨T, mem_bulkMesh_iff.mpr ⟨hTm, hTnb⟩, hxT⟩)
  · refine measure_mono_null (t := ⋃ T ∈ mesh, frontier T.closedInterior)
      (fun x ⟨hxbulk, hxs⟩ ↦ ?_)
      ((measure_biUnion_null_iff mesh.countable_toSet).mpr
        fun T _ ↦ FiniteElement.volume_frontier_closedInterior_eq_zero T)
    obtain ⟨T, hTbulk, hxT⟩ := mem_iUnion₂.mp hxbulk
    obtain ⟨hTm, hTnb⟩ := mem_bulkMesh_iff.mp hTbulk
    by_cases hxi : x ∈ interior T.closedInterior
    · have hxΩ : x ∈ Ω := hmesh.interior_subset hTm hxi
      have hxb : x ∈ bandSet bandMesh := by
        by_contra hxnb; exact hxs ⟨hxΩ, hxnb⟩
      obtain ⟨S, hSb, hxS⟩ := mem_iUnion₂.mp hxb
      have hne : T ≠ S := fun h ↦ hTnb (h ▸ hSb)
      have hnotint : x ∉ interior S.closedInterior :=
        Set.disjoint_left.mp (hmesh.disjoint_interior hTm (hband hSb) hne) hxi
      exact mem_iUnion₂.mpr ⟨S, hband hSb,
        (FiniteElement.isClosed_closedInterior S).frontier_eq ▸ ⟨hxS, hnotint⟩⟩
    · exact mem_iUnion₂.mpr ⟨T, hTm,
        (FiniteElement.isClosed_closedInterior T).frontier_eq ▸ ⟨hxT, hxi⟩⟩

/-- Exact Lebesgue measure of the bulk region `Ω \ bandSet bandMesh`. -/
theorem volume_sdiff_bandSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) :
    volume (Ω \ bandSet bandMesh) = ∑ T ∈ bulkMesh mesh bandMesh, volume T.closedInterior := by
  rw [measure_congr (sdiff_bandSet_ae_eq_bulkSet hmesh hband)]
  exact volume_bulkSet hmesh bandMesh

/-- Exact real Lebesgue measure `|Ω \ B| = ∑_{T ∈ mesh \ bandMesh} |T|`. -/
theorem volume_real_sdiff_bandSet [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) :
    volume.real (Ω \ bandSet bandMesh) =
      ∑ T ∈ bulkMesh mesh bandMesh, volume.real T.closedInterior := by
  rw [Measure.real, volume_sdiff_bandSet hmesh hband,
    ENNReal.toReal_sum fun T _ ↦ (FiniteElement.isCompact_closedInterior T).measure_lt_top.ne]
  rfl

/-- Decomposition of a sum over `mesh` into `bulkMesh mesh bandMesh` and `bandMesh`. -/
theorem sum_mesh_eq_sum_bulk_add_sum_band {M : Type*} [AddCommMonoid M]
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) (f : MeshSimplex[d] → M) :
    ∑ T ∈ mesh, f T = (∑ T ∈ bulkMesh mesh bandMesh, f T) + ∑ T ∈ bandMesh, f T := by
  classical
  have hunion : bulkMesh mesh bandMesh ∪ bandMesh = mesh := by
    ext T; simp only [Finset.mem_union, mem_bulkMesh_iff]
    exact ⟨fun h ↦ h.elim And.left fun hb ↦ hband hb,
      fun hm ↦ if hb : T ∈ bandMesh then Or.inr hb else Or.inl ⟨hm, hb⟩⟩
  have hdisj : Disjoint (bulkMesh mesh bandMesh) bandMesh :=
    Finset.disjoint_left.mpr fun _ hbulk htb ↦ (mem_bulkMesh_iff.mp hbulk).2 htb
  rw [← Finset.sum_union hdisj, hunion]

/-- Integral splitting over `Ω` into bulk and band cell sums. -/
theorem setIntegral_eq_sum_bulk_add_sum_band [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) {g : Euc[d] → F}
    (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = (∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, g x) +
      ∑ T ∈ bandMesh, ∫ x in T.closedInterior, g x := by
  rw [hmesh.setIntegral_eq_sum_closedInterior hg, sum_mesh_eq_sum_bulk_add_sum_band hband]

/-- Integral over `bulkSet mesh bandMesh` equals the sum over bulk cells. -/
theorem setIntegral_bulkSet_eq_sum_bulk [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) {g : Euc[d] → F}
    (hg : ∀ T ∈ bulkMesh mesh bandMesh, IntegrableOn g T.closedInterior volume) :
    ∫ x in bulkSet mesh bandMesh, g x =
      ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, g x :=
  setIntegral_biUnion_submesh hmesh (bulkMesh_subset mesh bandMesh) hg

/-- Integral over `Ω \ bandSet bandMesh` equals the sum over bulk cells. -/
theorem setIntegral_sdiff_bandSet_eq_sum_bulk [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) {g : Euc[d] → F}
    (hg : ∀ T ∈ bulkMesh mesh bandMesh, IntegrableOn g T.closedInterior volume) :
    ∫ x in Ω \ bandSet bandMesh, g x =
      ∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, g x := by
  rw [setIntegral_congr_set (sdiff_bandSet_ae_eq_bulkSet hmesh hband)]
  exact setIntegral_bulkSet_eq_sum_bulk hmesh bandMesh hg

/-- Integral over `bandSet bandMesh` equals the sum over band cells. -/
theorem setIntegral_bandSet_eq_sum_band [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) {g : Euc[d] → F}
    (hg : ∀ T ∈ bandMesh, IntegrableOn g T.closedInterior volume) :
    ∫ x in bandSet bandMesh, g x = ∑ T ∈ bandMesh, ∫ x in T.closedInterior, g x :=
  setIntegral_biUnion_submesh hmesh hband hg

/-- Integral decomposition `∫_Ω g = ∫_{bulkSet} g + ∫_{bandSet} g` for `IntegrableOn g Ω`. -/
theorem setIntegral_eq_bulkSet_add_bandSet [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) {g : Euc[d] → F}
    (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = (∫ x in bulkSet mesh bandMesh, g x) + ∫ x in bandSet bandMesh, g x := by
  have hgT : ∀ T ∈ mesh, IntegrableOn g T.closedInterior volume := fun T hT ↦ by
    rw [IntegrableOn, ← Measure.restrict_congr_set
      (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    exact hg.mono_set (hmesh.interior_subset hT)
  rw [setIntegral_eq_sum_bulk_add_sum_band hmesh hband hg,
    setIntegral_bulkSet_eq_sum_bulk hmesh bandMesh
      (fun T hT ↦ hgT T (bulkMesh_subset mesh bandMesh hT)),
    setIntegral_bandSet_eq_sum_band hmesh hband (fun T hT ↦ hgT T (hband hT))]

/-- Piecewise-constant tempered diffusion coefficient `d(x)` taking value `D` on `bandSet bandMesh`
and `1` outside. -/
def temperedDiffusion (bandMesh : Finset MeshSimplex[d]) (D : ℝ) (x : Euc[d]) : ℝ :=
  have _ : Decidable (x ∈ bandSet bandMesh) := Classical.dec _
  if x ∈ bandSet bandMesh then D else 1

theorem temperedDiffusion_def (bandMesh : Finset MeshSimplex[d]) (D : ℝ) (x : Euc[d]) :
    temperedDiffusion bandMesh D x =
      @ite _ (x ∈ bandSet bandMesh) (Classical.dec _) D 1 := by rfl

/-- Pointwise evaluation of `temperedDiffusion` inside `bandSet bandMesh`. -/
theorem temperedDiffusion_of_mem {bandMesh : Finset MeshSimplex[d]} {D : ℝ} {x : Euc[d]}
    (hx : x ∈ bandSet bandMesh) : temperedDiffusion bandMesh D x = D := by
  let _ : Decidable (x ∈ bandSet bandMesh) := Classical.dec _
  rw [temperedDiffusion_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Pointwise evaluation of `temperedDiffusion` outside `bandSet bandMesh`. -/
theorem temperedDiffusion_of_notMem {bandMesh : Finset MeshSimplex[d]} {D : ℝ} {x : Euc[d]}
    (hx : x ∉ bandSet bandMesh) : temperedDiffusion bandMesh D x = 1 := by
  let _ : Decidable (x ∈ bandSet bandMesh) := Classical.dec _
  rw [temperedDiffusion_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Measurability of `temperedDiffusion bandMesh D`. -/
theorem measurable_temperedDiffusion (bandMesh : Finset MeshSimplex[d]) (D : ℝ) :
    Measurable (temperedDiffusion bandMesh D) := by
  classical
  have heq : temperedDiffusion bandMesh D =
      fun x ↦ if x ∈ bandSet bandMesh then D else 1 := funext fun x ↦ by
    by_cases hx : x ∈ bandSet bandMesh
    · simp [temperedDiffusion_of_mem hx, hx]
    · simp [temperedDiffusion_of_notMem hx, hx]
  rw [heq]
  exact Measurable.ite (measurableSet_bandSet bandMesh) measurable_const measurable_const

/-- Uniform pointwise bound `|temperedDiffusion bandMesh D x| ≤ max |D| 1`. -/
theorem abs_temperedDiffusion_le (bandMesh : Finset MeshSimplex[d]) (D : ℝ) (x : Euc[d]) :
    |temperedDiffusion bandMesh D x| ≤ max |D| 1 := by
  by_cases hx : x ∈ bandSet bandMesh
  · rw [temperedDiffusion_of_mem hx]; exact le_max_left _ _
  · rw [temperedDiffusion_of_notMem hx, abs_one]; exact le_max_right _ _

/-- On any band simplex `T ∈ bandMesh`, `temperedDiffusion bandMesh D = D` a.e. on `T`. -/
theorem temperedDiffusion_ae_eq_on_band {bandMesh : Finset MeshSimplex[d]} (D : ℝ)
    {T : MeshSimplex[d]} (hT : T ∈ bandMesh) :
    temperedDiffusion bandMesh D =ᵐ[volume.restrict T.closedInterior] fun _ ↦ D := by
  filter_upwards [ae_restrict_mem (FiniteElement.isClosed_closedInterior T).measurableSet]
    with x hx
  exact temperedDiffusion_of_mem (mem_iUnion₂.mpr ⟨T, hT, hx⟩)

/-- On any bulk simplex `T ∈ mesh \ bandMesh`, `temperedDiffusion bandMesh D = 1` a.e. on `T`. -/
theorem temperedDiffusion_ae_eq_on_bulk [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    {bandMesh : Finset MeshSimplex[d]} (hband : bandMesh ⊆ mesh) (D : ℝ)
    {T : MeshSimplex[d]} (hT : T ∈ bulkMesh mesh bandMesh) :
    temperedDiffusion bandMesh D =ᵐ[volume.restrict T.closedInterior] fun _ ↦ 1 := by
  obtain ⟨hTm, hTnb⟩ := mem_bulkMesh_iff.mp hT
  rw [← Measure.restrict_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
  have hnull : volume (⋃ S ∈ bandMesh, frontier S.closedInterior) = 0 :=
    (measure_biUnion_null_iff bandMesh.countable_toSet).mpr
      fun S _ ↦ FiniteElement.volume_frontier_closedInterior_eq_zero S
  have hae_nf : ∀ᵐ x ∂volume.restrict (interior T.closedInterior),
      x ∉ ⋃ S ∈ bandMesh, frontier S.closedInterior := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    have hset : {x | ¬x ∉ ⋃ S ∈ bandMesh, frontier S.closedInterior} =
        ⋃ S ∈ bandMesh, frontier S.closedInterior := by
      ext y
      simp
    rwa [hset]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet, hae_nf] with x hxint hxnf
  refine temperedDiffusion_of_notMem fun hxb ↦ ?_
  obtain ⟨S, hSb, hxS⟩ := mem_iUnion₂.mp hxb
  have hne : T ≠ S := fun h ↦ hTnb (h ▸ hSb)
  have hni : x ∉ interior S.closedInterior :=
    Set.disjoint_left.mp (hmesh.disjoint_interior hTm (hband hSb) hne) hxint
  exact hxnf (mem_iUnion₂.mpr ⟨S, hSb,
    (FiniteElement.isClosed_closedInterior S).frontier_eq ▸ ⟨hxS, hni⟩⟩)

private lemma integrableOn_inner_grad_conformingP1 [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (u_h v_h : ConformingP1Space hmesh) :
    IntegrableOn (fun x ↦ ⟪u_h.1.grad x, v_h.1.grad x⟫) Ω volume := by
  have hu : MemLp u_h.1.grad 2 (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh u_h).1)).ae_eq
      (gradient_conformingP1ToW1p0_ae hmesh u_h)
  have hv : MemLp v_h.1.grad 2 (volume.restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1)).ae_eq
      (gradient_conformingP1ToW1p0_ae hmesh v_h)
  exact hu.integrable_inner hv

private lemma integrableOn_tempered_inner_grad [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (u_h v_h : ConformingP1Space hmesh) :
    IntegrableOn (fun x ↦ temperedDiffusion bandMesh D x * ⟪u_h.1.grad x, v_h.1.grad x⟫)
      Ω volume := by
  have hint := integrableOn_inner_grad_conformingP1 hmesh u_h v_h
  have hmeas : AEStronglyMeasurable
      (fun x ↦ temperedDiffusion bandMesh D x * ⟪u_h.1.grad x, v_h.1.grad x⟫)
      (volume.restrict Ω) :=
    (measurable_temperedDiffusion bandMesh D).aestronglyMeasurable.mul hint.aestronglyMeasurable
  refine Integrable.mono' (hint.norm.const_mul (max |D| 1)) hmeas (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_temperedDiffusion_le bandMesh D x) (norm_nonneg _)

/-- Tempered FEM bilinear form `a_D(u_h, v_h) = ∫_Ω d(x) ⟪∇u_h, ∇v_h⟫ dx` on `V_h^0`. -/
def temperedBilinearForm [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (u_h v_h : ConformingP1Space hmesh) : ℝ :=
  ∫ x in Ω, temperedDiffusion bandMesh D x * ⟪u_h.1.grad x, v_h.1.grad x⟫

theorem temperedBilinearForm_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (u_h v_h : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D u_h v_h =
      ∫ x in Ω, temperedDiffusion bandMesh D x * ⟪u_h.1.grad x, v_h.1.grad x⟫ := by rfl

/-- Exact bulk-plus-band decomposition of `temperedBilinearForm`. -/
theorem temperedBilinearForm_eq_bulk_add_band [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[d]}
    (hband : bandMesh ⊆ mesh) (D : ℝ) (u_h v_h : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D u_h v_h =
      (∑ T ∈ bulkMesh mesh bandMesh, ∫ x in T.closedInterior, ⟪u_h.1.grad x, v_h.1.grad x⟫) +
      D * (∑ T ∈ bandMesh, ∫ x in T.closedInterior, ⟪u_h.1.grad x, v_h.1.grad x⟫) := by
  rw [temperedBilinearForm_def,
    setIntegral_eq_sum_bulk_add_sum_band hmesh hband
      (integrableOn_tempered_inner_grad hmesh bandMesh D u_h v_h), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun T hT ↦ setIntegral_congr_ae
      (FiniteElement.isClosed_closedInterior T).measurableSet ?_
    filter_upwards [ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet |>.mp
      (temperedDiffusion_ae_eq_on_bulk hmesh hband D hT)] with x hx hxT
    rw [hx hxT, one_mul]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_ae (FiniteElement.isClosed_closedInterior T).measurableSet ?_
    filter_upwards [ae_restrict_iff' (FiniteElement.isClosed_closedInterior T).measurableSet |>.mp
      (temperedDiffusion_ae_eq_on_band D hT)] with x hx hxT
    rw [hx hxT]

private lemma eq_simplexLinearInterp_of_mem_polyFunSubmodule_one
    (T : MeshSimplex[d]) {p : Euc[d] → ℝ} (hp : p ∈ Module.polyFunSubmodule Euc[d] 1) :
    p = FiniteElement.simplexLinearInterp T p := by
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  have haff : ∀ x : Euc[d], p x = p 0 + ∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) *
      x.ofLp c := by
    let coeff0 := r.coeff 0
    let coeff1 (c : Fin d) := r.coeff (Finsupp.single c 1)
    have hr_eval (x : Euc[d]) : p x = coeff0 + ∑ c : Fin d, coeff1 c * x.ofLp c := by
      rw [hpr x, MvPolynomial.eval_eq']
      have hsupp : r.support ⊆ insert (0 : Fin d →₀ ℕ)
          (Finset.univ.image fun c : Fin d ↦ Finsupp.single c 1) := by
        intro s hs
        have hdeg : s.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hs).trans hr
        by_cases hs0 : s = 0
        · subst hs0; exact Finset.mem_insert_self 0 _
        · obtain ⟨c, hc⟩ : ∃ c : Fin d, s c ≠ 0 := by
            by_contra hall; push Not at hall; exact hs0 (Finsupp.ext hall)
          have hsc : s c = 1 := by
            have hle : s c ≤ s.sum (fun _ e ↦ e) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hc)
            omega
          have hother : ∀ c' : Fin d, c' ≠ c → s c' = 0 := by
            intro c' hne
            by_contra hc'
            have h2 : s c + s c' ≤ s.sum (fun _ e ↦ e) := by
              have hpair : ({c, c'} : Finset (Fin d)) ⊆ s.support := by
                intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
              calc s c + s c' = ∑ a ∈ ({c, c'} : Finset (Fin d)), s a := by
                    rw [Finset.sum_pair hne.symm]
                _ ≤ ∑ a ∈ s.support, s a := Finset.sum_le_sum_of_subset hpair
            omega
          have hs_eq : s = Finsupp.single c 1 := by
            ext c'; by_cases hcc' : c' = c
            · subst hcc'; simp [hsc]
            · rw [hother c' hcc', Finsupp.single_eq_of_ne hcc']
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hs_eq.symm⟩)
      rw [Finset.sum_subset hsupp fun s _ hns ↦ by
        simp [MvPolynomial.notMem_support_iff.mp hns]]
      have h0not : (0 : Fin d →₀ ℕ) ∉ Finset.univ.image (fun c : Fin d ↦ Finsupp.single c 1) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro c hc
        have := DFunLike.congr_fun hc c
        simp at this
      rw [Finset.sum_insert h0not, Finset.sum_image (by
        intro a _ b _ hab
        by_contra hne
        have := DFunLike.congr_fun hab a
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
        exact one_ne_zero this)]
      congr 1
      · simp [coeff0]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hprod : (∏ i : Fin d, x.ofLp i ^ (Finsupp.single c 1) i) = x.ofLp c := by
          rw [Finset.prod_eq_single c]
          · simp
          · intro b _ hbc; rw [Finsupp.single_eq_of_ne hbc, pow_zero]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        rw [hprod]
    have hp0 : p 0 = coeff0 := by simp [hr_eval 0]
    have hpc (c : Fin d) : p (EuclideanSpace.single c 1) - p 0 = coeff1 c := by
      rw [hr_eval (EuclideanSpace.single c 1), hp0, add_sub_cancel_left]
      have hsum : ∑ c' : Fin d, coeff1 c' * (EuclideanSpace.single c (1 : ℝ)).ofLp c' =
          coeff1 c := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [hbc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      exact hsum
    intro x
    rw [hr_eval x, ← hp0]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hpc c]
  let A : Euc[d] →ᵃ[ℝ] ℝ :=
    { toFun := p
      linear := ∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) •
        (EuclideanSpace.proj c : Euc[d] →L[ℝ] ℝ).toLinearMap
      map_vadd' := fun x v ↦ by
        simp only [vadd_eq_add, haff (v + x), haff x, LinearMap.sum_apply, LinearMap.smul_apply,
          ContinuousLinearMap.coe_coe, EuclideanSpace.proj, smul_eq_mul, WithLp.ofLp_add,
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
        change p 0 + (∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) * v.ofLp c +
            ∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) * x.ofLp c) =
          (∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) * v.ofLp c) +
            (p 0 + ∑ c : Fin d, (p (EuclideanSpace.single c 1) - p 0) * x.ofLp c)
        ring }
  ext x
  exact (FiniteElement.simplexLinearInterp_affine_eq T A x).symm

/-- On every `T ∈ mesh`, any `v_h ∈ ConformingP1Space hmesh` has piecewise gradient equal a.e. to
`∑ i, v_h (T.points i) • affineGrad (barycentricCoord T i)`. -/
theorem grad_conformingP1_ae_eq_sum_vertex [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (v_h : ConformingP1Space hmesh)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) :
    v_h.1.grad =ᵐ[volume.restrict T.closedInterior]
      fun _ ↦ ∑ i : Fin (d + 1),
        v_h.1 (T.points i) • FiniteElement.affineGrad (FiniteElement.barycentricCoord T i) := by
  have heq : globalLagrangeP1FE hmesh (v_h.1 : Euc[d] → ℝ) = v_h.1 := by
    refine FiniteElement.ConformingFE.ext_iff_eqOn_closure.mpr fun x hx ↦ ?_
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedInterior.symm ▸ hx)
    rw [globalLagrangeP1FE_apply_of_mem_closedInterior hmesh _ hS hxS]
    obtain ⟨_, hcell⟩ := FiniteElement.mem_lagrangeSimplexSubmodule_iff.mp v_h.1.mem_submodule
    obtain ⟨p, hp, hp_eq⟩ := hcell S hS
    have hp_lin := congrFun (eq_simplexLinearInterp_of_mem_polyFunSubmodule_one S hp) x
    rw [FiniteElement.simplexLinearInterp_apply] at hp_lin
    rw [hp_eq hxS, hp_lin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_eq (S.point_mem_closedInterior i)]
  have hgrad := grad_globalLagrangeP1FE_ae_on_closedInterior hmesh (v_h.1 : Euc[d] → ℝ) hT
  rwa [heq] at hgrad

/-- Exact 2D elementwise assembly equivalence: when `0 < jacDet K` on every `K ∈ mesh`,
`Jmin ≤ jacDet K` on bulk cells, and `jacDet K ≤ Jmin` with `jacDet K / Jmin = D` on band cells,
`temperedBilinearForm` equals the assembled `temperedLocalStiffness` quadratic form. -/
theorem temperedBilinearForm_eq_sum_temperedLocalStiffness
    {Ω : Set Euc[2]} {mesh : Finset MeshSimplex[2]}
    (hmesh : IsConformingSimplicialMesh Ω mesh) {bandMesh : Finset MeshSimplex[2]}
    (hband : bandMesh ⊆ mesh) {D Jmin : ℝ}
    (hJ_pos : ∀ K ∈ mesh, 0 < jacDet K)
    (hbulk_J : ∀ K ∈ bulkMesh mesh bandMesh, Jmin ≤ jacDet K)
    (hband_J : ∀ K ∈ bandMesh, jacDet K ≤ Jmin ∧ effectiveDiffusion (jacDet K) Jmin = D)
    (u_h v_h : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D u_h v_h =
      ∑ K ∈ mesh, ∑ i : Fin 3, ∑ j : Fin 3,
        u_h.1 (K.points i) * temperedLocalStiffness K Jmin i j * v_h.1 (K.points j) := by
  have hcell (K : MeshSimplex[2]) (hK : K ∈ mesh) :
      ∫ x in K.closedInterior, ⟪u_h.1.grad x, v_h.1.grad x⟫ =
        ∑ i : Fin 3, ∑ j : Fin 3,
          u_h.1 (K.points i) * localLaplaceStiffness K i j * v_h.1 (K.points j) := by
    have hae : (fun x ↦ ⟪u_h.1.grad x, v_h.1.grad x⟫) =ᵐ[volume.restrict K.closedInterior]
        fun _ ↦ ⟪∑ i : Fin 3, u_h.1 (K.points i) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord K i),
          ∑ j : Fin 3, v_h.1 (K.points j) •
            FiniteElement.affineGrad (FiniteElement.barycentricCoord K j)⟫ := by
      filter_upwards [grad_conformingP1_ae_eq_sum_vertex hmesh u_h hK,
        grad_conformingP1_ae_eq_sum_vertex hmesh v_h hK] with x hxu hxv
      rw [hxu, hxv]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [localLaplaceStiffness_apply_eq_area_mul_inner, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [temperedBilinearForm_eq_bulk_add_band hmesh hband,
    sum_mesh_eq_sum_bulk_add_sum_band hband, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKm := (mem_bulkMesh_iff.mp hK).1
    have hst := (temperedLocalStiffness_eq_smul_localLaplaceStiffness (hJ_pos K hKm) Jmin).2.2.2.2
      (hbulk_J K hK)
    rw [hcell K hKm, hst]
  · refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKm := hband hK
    obtain ⟨hKle, hDeq⟩ := hband_J K hK
    have hst := (temperedLocalStiffness_eq_smul_localLaplaceStiffness (hJ_pos K hKm) Jmin).2.2.2.1
      hKle
    have hD : jacDet K / Jmin = D := by
      rw [← hDeq, effectiveDiffusion_def, max_eq_right hKle]
    rw [hcell K hKm, hst, hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Tempered FEM discrete variational problem `\eqref{eq:FEM_mod}` on `V_h^0`:
`∫_Ω d(x) ⟪∇u_h, ∇v_h⟫ dx = ∫_Ω f * v_h dx` for all `v_h ∈ ConformingP1Space hmesh`. -/
def IsTemperedFEMSolution [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (u_h : ConformingP1Space hmesh) : Prop :=
  ∀ v_h : ConformingP1Space hmesh,
    temperedBilinearForm hmesh bandMesh D u_h v_h = ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x

theorem isTemperedFEMSolution_def [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (u_h : ConformingP1Space hmesh) :
    IsTemperedFEMSolution hmesh bandMesh D f u_h =
      ∀ v_h : ConformingP1Space hmesh,
        temperedBilinearForm hmesh bandMesh D u_h v_h =
          ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x := by rfl

private lemma temperedBilinearForm_add_left [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d]) (D : ℝ)
    (u₁ u₂ v : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D (u₁ + u₂) v =
      temperedBilinearForm hmesh bandMesh D u₁ v +
        temperedBilinearForm hmesh bandMesh D u₂ v := by
  have hgrad : (u₁ + u₂).1.grad = fun x ↦ u₁.1.grad x + u₂.1.grad x := by
    funext x
    rw [← FiniteElement.ConformingFE.gradLM_apply, Submodule.coe_add, map_add]
    rfl
  simp only [temperedBilinearForm_def, hgrad, inner_add_left, mul_add]
  exact integral_add (integrableOn_tempered_inner_grad hmesh bandMesh D u₁ v)
    (integrableOn_tempered_inner_grad hmesh bandMesh D u₂ v)

private lemma temperedBilinearForm_smul_left [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d]) (D r : ℝ)
    (u v : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D (r • u) v =
      r * temperedBilinearForm hmesh bandMesh D u v := by
  have hgrad : (r • u).1.grad = fun x ↦ r • u.1.grad x := by
    funext x
    rw [← FiniteElement.ConformingFE.gradLM_apply, SetLike.val_smul, map_smul]
    rfl
  simp only [temperedBilinearForm_def, hgrad, real_inner_smul_left]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private lemma temperedBilinearForm_comm [NeZero d] (hmesh : IsConformingSimplicialMesh Ω mesh)
    (bandMesh : Finset MeshSimplex[d]) (D : ℝ) (u v : ConformingP1Space hmesh) :
    temperedBilinearForm hmesh bandMesh D u v = temperedBilinearForm hmesh bandMesh D v u := by
  simp only [temperedBilinearForm_def, real_inner_comm]

private lemma norm_value_w1p0_eq_zero_of_norm_gradient_eq_zero {m : ℕ} [hm : NeZero m]
    {U : Opens Euc[m]} (hbdd : Bornology.IsBounded (U : Set Euc[m]))
    (w : TauCeti.w1p0Submodule volume U 2) (hg : ‖TauCeti.W1p.gradient w.1‖ = 0) :
    ‖TauCeti.W1p.value w.1‖ = 0 := by
  cases m with
  | zero => exact absurd rfl hm.out
  | succ n =>
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : Euc[n + 1])
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR₀ w.2
    rw [hg, mul_zero] at hpoinc
    exact le_antisymm hpoinc (norm_nonneg _)

/-- Existence and uniqueness of the tempered FEM solution `u_h ∈ V_h^0` for every `0 < D` and
`f ∈ L^2(Ω)`. -/
theorem existsUnique_temperedFEMSolution [NeZero d]
    (hmesh : IsConformingSimplicialMesh Ω mesh) (bandMesh : Finset MeshSimplex[d])
    {D : ℝ} (hD : 0 < D) (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∃! u_h : ConformingP1Space hmesh, IsTemperedFEMSolution hmesh bandMesh D f u_h := by
  let B : ConformingP1Space hmesh →ₗ[ℝ] ConformingP1Space hmesh →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ temperedBilinearForm hmesh bandMesh D u v
          map_add' := fun v₁ v₂ ↦ by
            rw [temperedBilinearForm_comm, temperedBilinearForm_add_left,
              temperedBilinearForm_comm, temperedBilinearForm_comm hmesh bandMesh D v₂ u]
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [temperedBilinearForm_comm, temperedBilinearForm_smul_left,
              temperedBilinearForm_comm] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦
        temperedBilinearForm_add_left hmesh bandMesh D u₁ u₂ v
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        exact temperedBilinearForm_smul_left hmesh bandMesh D r u v }
  let ℓ : ConformingP1Space hmesh →ₗ[ℝ] ℝ :=
    { toFun := fun v_h ↦ ∫ x in Ω, (f : Euc[d] → ℝ) x * v_h.1 x
      map_add' := fun v₁ v₂ ↦ by
        have h1 : IntegrableOn (fun x ↦ (f : Euc[d] → ℝ) x * v₁.1 x) Ω volume :=
          FiniteElement.integrableOn_mul_of_memLp (Lp.memLp f)
            (FiniteElement.memLp_scalarFE_value hmesh.toConformingMesh v₁.1)
        have h2 : IntegrableOn (fun x ↦ (f : Euc[d] → ℝ) x * v₂.1 x) Ω volume :=
          FiniteElement.integrableOn_mul_of_memLp (Lp.memLp f)
            (FiniteElement.memLp_scalarFE_value hmesh.toConformingMesh v₂.1)
        simp only [Submodule.coe_add, FiniteElement.ConformingFE.coe_add, Pi.add_apply, mul_add]
        exact integral_add h1 h2
      map_smul' := fun r v ↦ by
        simp only [SetLike.val_smul, FiniteElement.ConformingFE.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring) }
  have hdef : ∀ v_h : ConformingP1Space hmesh, v_h ≠ 0 → B v_h v_h ≠ 0 := by
    intro v_h hv_ne hB0
    have hc : 0 < min D 1 := lt_min hD one_pos
    have hint_sq : IntegrableOn (fun x ↦ ‖v_h.1.grad x‖ ^ 2) Ω volume :=
      (integrableOn_inner_grad_conformingP1 hmesh v_h v_h).congr
        (.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    have hlow : min D 1 * ∫ x in Ω, ‖v_h.1.grad x‖ ^ 2 ≤ B v_h v_h := by
      change min D 1 * ∫ x in Ω, ‖v_h.1.grad x‖ ^ 2 ≤
        ∫ x in Ω, temperedDiffusion bandMesh D x * ⟪v_h.1.grad x, v_h.1.grad x⟫
      rw [← integral_const_mul]
      refine integral_mono_ae (hint_sq.const_mul (min D 1))
        (integrableOn_tempered_inner_grad hmesh bandMesh D v_h v_h) (.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hx : x ∈ bandSet bandMesh
      · rw [temperedDiffusion_of_mem hx]; exact min_le_left _ _
      · rw [temperedDiffusion_of_notMem hx]; exact min_le_right _ _
    have hgn_nn : 0 ≤ ∫ x in Ω, ‖v_h.1.grad x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hgn_zero : ∫ x in Ω, ‖v_h.1.grad x‖ ^ 2 = 0 := by nlinarith
    have hw1p_grad : ‖TauCeti.W1p.gradient (conformingP1ToW1p0 hmesh v_h).1‖ = 0 := by
      have hsq := FiniteElement.norm_gradient_scalarFEToW1p_sq hmesh.toConformingMesh v_h.1
      rw [hgn_zero] at hsq
      exact sq_eq_zero_iff.mp hsq
    have hv_zero : ‖TauCeti.W1p.value (FiniteElement.scalarFEToW1p hmesh.toConformingMesh v_h.1)‖ =
        0 :=
      norm_value_w1p0_eq_zero_of_norm_gradient_eq_zero hmesh.isBounded
        (conformingP1ToW1p0 hmesh v_h) hw1p_grad
    have hnorm0 : ‖v_h.1‖ = 0 := by
      have hsq := FiniteElement.norm_value_scalarFEToW1p_sq hmesh.toConformingMesh v_h.1
      rw [hv_zero, zero_pow two_ne_zero] at hsq
      exact sq_eq_zero_iff.mp hsq.symm
    exact hv_ne (Subtype.ext (norm_eq_zero.mp hnorm0))
  exact FiniteElement.existsUnique_bilinear_eq_of_definite B hdef ℓ

end BandAndTemperedFEM

/-! ### 2. Interpolation Lemmas and Young's Inequality -/

section InterpolationLemmas

/-- Planar circumradius `W^{1,∞}` interpolation estimate (`\label{lem:circum}`) with both the
Kučera constant `planarCircumradiusConst = 2√2 + 2` and the sharp `2 * (h^2 / hbar)` bound. -/
theorem lem_circum (K : Affine.Triangle ℝ Euc[2]) {h hbar : ℝ}
    (hdiam : Metric.diam K.closedInterior ≤ h) (hhbar_pos : 0 < hbar)
    (hhbar : hbar ≤ FiniteElement.simplexMinAltitude K)
    (u : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior K) ∞ 2) :
    let interpGrad := ∑ i : Fin 3,
      FiniteElement.w2InfRep K u (K.points i) •
        FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)
    let err := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
      MeasureTheory.Lp.const ∞ (volume.restrict (FiniteElement.simplexOpenInterior K : Set Euc[2]))
        interpGrad‖
    err ≤ FiniteElement.planarCircumradiusConst * K.circumradius *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ∧
    FiniteElement.planarCircumradiusConst * K.circumradius * ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤
      FiniteElement.planarCircumradiusConst * (h ^ 2 / hbar) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ ∧
    err ≤ 2 * (h ^ 2 / hbar) * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  intro interpGrad err
  have hd_pos : 0 < Metric.diam K.closedInterior := FiniteElement.diam_closedInterior_pos K
  have hratio : (Metric.diam K.closedInterior) ^ 2 / FiniteElement.simplexMinAltitude K ≤
      h ^ 2 / hbar :=
    div_le_div₀ (sq_nonneg h) (pow_le_pow_left₀ hd_pos.le hdiam 2) hhbar_pos hhbar
  refine ⟨FiniteElement.norm_gradient_sub_simplexLinearInterp_le_planarCircumradiusConst K u,
    (FiniteElement.planarCircumradiusConst_mul_circumradius_le_diam_sq_div K u).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio FiniteElement.planarCircumradiusConst_pos.le)
        (norm_nonneg _)),
    (FiniteElement.norm_gradient_sub_simplexLinearInterp_le_two_mul_diam_sq_div K u).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio zero_le_two) (norm_nonneg _))⟩

/-- Babuška–Aziz maximum-angle `H^1`–`H^2` interpolation estimate (`\label{lem:Max_angle_cond}`). -/
theorem lem_Max_angle_cond {K : Affine.Triangle ℝ Euc[2]} {α₀ h : ℝ}
    (hK : FiniteElement.maxTriangleAngle K ≤ α₀) (hα₀ : α₀ < Real.pi)
    (hdiam : Metric.diam K.closedInterior ≤ h)
    (u : TauCeti.Wkp volume (FiniteElement.simplexOpenInterior K) 2 2) :
    Real.sqrt (∫ x in K.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        ∑ i : Fin 3, FiniteElement.h2TriangleRep K u (K.points i) •
          FiniteElement.affineGrad (FiniteElement.barycentricCoord K i)‖ ^ 2) ≤
      FiniteElement.maxAngleInterpConst α₀ * h * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  refine (FiniteElement.sqrt_setIntegral_norm_gradient_sub_h2LagrangeP1_sq_le hK hα₀ u).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiam (FiniteElement.maxAngleInterpConst_pos hα₀).le)
    (norm_nonneg _)

/-- Re-export of weighted Young's inequality `\eqref{eq:Young}` (`\label{lem:Young}`). -/
theorem lem_Young {a b r : ℝ} (hr : 0 < r) : a * b ≤ a ^ 2 / (2 * r) + r * b ^ 2 / 2 :=
  young_ineq hr

end InterpolationLemmas

end Papers.arxiv_2411_17564

end
