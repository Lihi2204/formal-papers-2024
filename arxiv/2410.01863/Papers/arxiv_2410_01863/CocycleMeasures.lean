module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.UmbrellaDigraphs
public import Papers.arxiv_2410_01863.PathWeakConvergence

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Complete Cocycle Measures on Umbrella Digraphs (Theorem 3.8 & Corollary 3.9)

Formalizes Section 3.2 (`thr:6`, lines 480–483, and `cor:1`) and its appendix proofs
(lines 967–1028) from `2024-FCT-arxiv.tex`.

## Main declarations

* Positive-eigenvector to complete cocycle measure construction:
  `WeightedDigraph.eigenvectorCocycle`, `WeightedDigraph.isPositiveCocycle_eigenvectorCocycle`,
  `WeightedDigraph.sum_cocycleKernel_eigenvectorCocycle`,
  `WeightedDigraph.completeCocycleMeasureOfEigenvector`,
  `WeightedDigraph.completeCocycleMeasureOfEigenvector_upInfCylinder`,
  `WeightedDigraph.isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector`.
* Converse analysis and accessible-root characterization:
  `WeightedDigraph.isUmbrella_of_isCompleteCocycleMeasure`,
  `WeightedDigraph.isCompleteCocycleMeasure_witness_eq_of_forall_hasAccess`.
* Theorem 3.8 (`thr:6`), strongly connected uniqueness, and Corollary 3.9 (`cor:1`):
  `WeightedDigraph.isUmbrella_iff_exists_completeCocycleMeasure`,
  `WeightedDigraph.simplexEigenvector`,
  `WeightedDigraph.completeCocycleSimplexEquiv`,
  `WeightedDigraph.completeCocycleSimplexEquiv_apply_cylinder`,
  `WeightedDigraph.existsUnique_completeCocycleMeasure_of_isStronglyConnected`,
  `WeightedDigraph.isUmbrella_iff_exists_pos_eigenvector`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

namespace WeightedDigraph

/-! ### 1. From positive `ρ`-eigenvectors to complete cocycle measures -/

section ForwardConstruction

variable {V : Type*}

/-- Positive cocycle `Γ(x, y) = r(y) / r(x)` induced by a vector `r : V → ℝ` (eq. (31)). -/
noncomputable def eigenvectorCocycle (r : V → ℝ) (x y : V) : ℝ :=
  r y / r x

theorem eigenvectorCocycle_def (r : V → ℝ) (x y : V) :
    eigenvectorCocycle r x y = r y / r x := by rfl

@[simp]
theorem eigenvectorCocycle_apply (r : V → ℝ) (x y : V) :
    eigenvectorCocycle r x y = r y / r x := by rfl

@[simp]
theorem cocycleKernel_eigenvectorCocycle (W : WeightedDigraph V) (ρ : ℝ) (r : V → ℝ)
    (x y : V) :
    W.cocycleKernel ρ (eigenvectorCocycle r) x y = ρ⁻¹ * W.weight x y * (r y / r x) := by
  rw [W.cocycleKernel_def, eigenvectorCocycle_apply]

/-- Any strictly positive vector `r : V → ℝ` induces a positive cocycle `Γ(x, y) = r(y) / r(x)` on
every weighted digraph `W`. -/
theorem isPositiveCocycle_eigenvectorCocycle {W : WeightedDigraph V} {r : V → ℝ}
    (hr_pos : ∀ x : V, 0 < r x) :
    W.IsPositiveCocycle (eigenvectorCocycle r) := by
  refine (W.isPositiveCocycle_def _).mpr ⟨(W.isCocycle_def _).mpr ⟨fun x y _ ↦ ?_, ?_⟩, ?_⟩
  · exact div_nonneg (hr_pos y).le (hr_pos x).le
  · intro x y z _ _
    simp only [eigenvectorCocycle_apply]
    field_simp [(hr_pos x).ne', (hr_pos y).ne']
  · intro x y _
    exact div_pos (hr_pos y) (hr_pos x)

/-- Stochasticity `∑_y q(x, y) = 1` of the cocycle kernel `q(x, y) = ρ⁻¹ w(x, y) (r(y) / r(x))`
for a strictly positive right `ρ(W)`-eigenvector `r`. -/
theorem sum_cocycleKernel_eigenvectorCocycle [Fintype V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {r : V → ℝ} (hr_pos : ∀ x : V, 0 < r x)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (x : V) :
    ∑ y : V, W.cocycleKernel W.spectralRadius (eigenvectorCocycle r) x y = 1 := by
  have hterm : ∀ y : V, W.cocycleKernel W.spectralRadius (eigenvectorCocycle r) x y =
      (W.spectralRadius⁻¹ / r x) * (W.adjMatrix x y * r y) := fun y ↦ by
    rw [W.cocycleKernel_def, eigenvectorCocycle_apply, W.adjMatrix_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hrow : (∑ y : V, W.adjMatrix x y * r y) = W.spectralRadius * r x := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hr_eig x
  rw [hrow]
  field_simp [hρ.ne', (hr_pos x).ne']

/-- The complete cocycle measure induced by a strictly positive right `ρ(W)`-eigenvector `r` via
eq. (31). -/
noncomputable def completeCocycleMeasureOfEigenvector [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (W : WeightedDigraph V)
    (hρ : 0 < W.spectralRadius) (r : V → ℝ) (hr_pos : ∀ x : V, 0 < r x)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (x : V) :
    ProbabilityMeasure (InfPathFrom W x) :=
  cocycleMeasureOfKernel W W.spectralRadius (eigenvectorCocycle r) hρ
    (((W.isPositiveCocycle_def _).mp (isPositiveCocycle_eigenvectorCocycle hr_pos)).1)
    (sum_cocycleKernel_eigenvectorCocycle hρ hr_pos hr_eig) x

theorem completeCocycleMeasureOfEigenvector_def [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (W : WeightedDigraph V)
    (hρ : 0 < W.spectralRadius) (r : V → ℝ) (hr_pos : ∀ x : V, 0 < r x)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (x : V) :
    W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig x =
      cocycleMeasureOfKernel W W.spectralRadius (eigenvectorCocycle r) hρ
        (((W.isPositiveCocycle_def _).mp (isPositiveCocycle_eigenvectorCocycle hr_pos)).1)
        (sum_cocycleKernel_eigenvectorCocycle hρ hr_pos hr_eig) x := by rfl

/-- Exact cylinder probability formula for `completeCocycleMeasureOfEigenvector`:
`μ_x(↑ u) = ρ^{-ℓ(u)} w(u) (r(κ(u)) / r(x))`. -/
theorem completeCocycleMeasureOfEigenvector_upInfCylinder [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hρ : 0 < W.spectralRadius) {r : V → ℝ} (hr_pos : ∀ x : V, 0 < r x)
    (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) (x : V) (u : FinPathFrom W x) :
    (W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig x :
        Measure (InfPathFrom W x)).real (upInfCylinder u) =
      W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight * (r u.1.final / r x) := by
  rw [completeCocycleMeasureOfEigenvector_def, cocycleMeasureOfKernel_upInfCylinder,
    eigenvectorCocycle_apply]

/-- `completeCocycleMeasureOfEigenvector` is a complete cocycle measure on `W`. -/
theorem isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector [Fintype V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hρ : 0 < W.spectralRadius) {r : V → ℝ}
    (hr_pos : ∀ x : V, 0 < r x) (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r) :
    W.IsCompleteCocycleMeasure (W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig) :=
  (W.isCompleteCocycleMeasure_def _).mpr ⟨W.spectralRadius, eigenvectorCocycle r, hρ,
    isPositiveCocycle_eigenvectorCocycle hr_pos, fun x u ↦
      completeCocycleMeasureOfEigenvector_upInfCylinder hρ hr_pos hr_eig x u⟩

end ForwardConstruction

/-! ### 2. Converse: complete cocycle measures force `IsUmbrella` and eigenvectors -/

section ConverseAnalysis

variable {V : Type*}

private theorem sum_split_compl_cm [Fintype V] (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x : S, f x.1) + ∑ x : (Sᶜ : Set V), f x.1 := by
  classical
  rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S) _ f (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]

private theorem spectralRadius_subdigraph_congr {W : WeightedDigraph V}
    {S T : Set V} [Fintype S] [Fintype T] (hST : S = T) :
    (W.subdigraph S).spectralRadius = (W.subdigraph T).spectralRadius := by
  classical
  let e : S ≃ T :=
    ⟨fun x ↦ ⟨x.1, hST ▸ x.2⟩, fun y ↦ ⟨y.1, hST.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmat : (W.subdigraph S).adjMatrix.map Complex.ofReal =
      (Matrix.reindexAlgEquiv ℂ ℂ e.symm) ((W.subdigraph T).adjMatrix.map Complex.ofReal) := by
    ext a b
    simp [e, Matrix.submatrix_apply]
  have hspec : spectrum ℂ ((W.subdigraph S).adjMatrix.map Complex.ofReal) =
      spectrum ℂ ((W.subdigraph T).adjMatrix.map Complex.ofReal) := by
    rw [hmat, AlgEquiv.spectrum_eq]
  rw [spectralRadius_def, spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

private theorem gamma_eq_spectralRadius_subdigraph [Fintype V] (W : WeightedDigraph V) (y : V)
    [inst : Fintype (W.accessibleVertices y)] :
    W.gamma y = (W.subdigraph (W.accessibleVertices y)).spectralRadius := by
  rw [W.gamma_def y]
  convert @spectralRadius_subdigraph_congr V W
    (W.accessibleVertices y) (W.accessibleVertices y) inst inst rfl

private theorem exists_finPathBetween_of_hasAccess' {W : WeightedDigraph V} {x y : V}
    (h : W.HasAccess x y) : Nonempty (FinPathBetween W x y) := by
  rw [W.hasAccess_def] at h
  induction h with
  | refl => exact ⟨⟨FinPath.single W x, FinPath.single_initial W x, FinPath.single_final W x⟩⟩
  | @tail _ _ _ hbc ih =>
    rcases ih with ⟨⟨u, hu0, huf⟩⟩
    exact ⟨⟨u.append (FinPath.ofEdge hbc) (huf.trans (FinPath.ofEdge_initial hbc).symm),
      by simp [hu0], by simp⟩⟩

private theorem exists_edge_exit_of_hasAccess_not_mem {W : WeightedDigraph V} {D : Set V}
    {a b : V} (ha : a ∈ D) (hb : b ∉ D) (hab : W.HasAccess a b) :
    ∃ p ∈ D, ∃ q ∉ D, W.Edge p q := by
  rw [W.hasAccess_def] at hab
  induction hab with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ D
    · exact ⟨c, hc, d, hb, hcd⟩
    · exact ih hc

private theorem cocycle_diag_eq_one_of_cylinder [MeasurableSpace V] {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} {lam_inv : ℝ} {Γ : V → V → ℝ}
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final)
    (x : V) : Γ x x = 1 := by
  let u₀ : FinPathFrom W x := ⟨FinPath.single W x, FinPath.single_initial W x⟩
  have huniv : upInfCylinder u₀ = Set.univ := by
    ext ω
    simp only [mem_upInfCylinder_iff, Set.mem_univ, iff_true]
    intro i
    have hi0 : i.1 = 0 := by simpa [u₀, FinPath.single_length] using i.2
    rw [hi0, ω.2.1, show i = 0 from Fin.ext hi0, ← FinPath.initial_def, FinPath.single_initial]
  have h := hμ x u₀
  rw [huniv, probReal_univ] at h
  simpa [u₀] using h.symm

private theorem cocycle_accessible_mulVec [Finite V] [TopologicalSpace V] [DiscreteTopology V]
    [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} {lam_inv : ℝ} {Γ : V → V → ℝ}
    (hΓ : W.IsCocycle Γ)
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final)
    (y : V) [Fintype (W.accessibleVertices y)] :
    (W.subdigraph (W.accessibleVertices y)).adjMatrix *ᵥ
        (fun p : W.accessibleVertices y ↦ Γ y p.1) =
      lam_inv • (fun p : W.accessibleVertices y ↦ Γ y p.1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hΓ_mul := ((W.isCocycle_def Γ).mp hΓ).2
  have hstoch := cocycleKernel_stochastic_of_isCocycleMeasure hμ
  ext p
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, subdigraph_weight,
    Pi.smul_apply, smul_eq_mul]
  have hp_acc : W.HasAccess y p.1 := (W.mem_accessibleVertices_iff y p.1).mp p.2
  have hsum_eq :
      (∑ q : W.accessibleVertices y, W.weight p.1 q.1 * Γ y q.1) =
        ∑ q : V, W.weight p.1 q * Γ y q := by
    rw [sum_split_compl_cm (W.accessibleVertices y) (fun q ↦ W.weight p.1 q * Γ y q)]
    have hcompl0 : (∑ q : ((W.accessibleVertices y)ᶜ : Set V), W.weight p.1 q.1 * Γ y q.1) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        have hw0 : W.weight p.1 q.1 = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ q.2 ?_) (W.weight_nonneg p.1 q.1)
          exact (W.mem_accessibleVertices_iff y q.1).mpr
            (hp_acc.trans (W.hasAccess_of_edge ((W.edge_iff p.1 q.1).mpr hpos)))
        rw [hw0, zero_mul]
    rw [hcompl0, add_zero]
  rw [hsum_eq]
  have hterm : ∀ q : V, W.weight p.1 q * Γ y q =
      (Γ y p.1 * lam_inv) * W.cocycleKernel lam_inv Γ p.1 q := fun q ↦ by
    by_cases he : W.Edge p.1 q
    · rw [W.cocycleKernel_def, hΓ_mul y p.1 q hp_acc (W.hasAccess_of_edge he)]
      have hlam0 : lam_inv ≠ 0 := by
        by_contra h0
        have hs0 : (∑ z : V, W.cocycleKernel lam_inv Γ p.1 z) = 0 :=
          Finset.sum_eq_zero fun z _ ↦ by simp [W.cocycleKernel_def, h0]
        linarith [hstoch p.1]
      field_simp [hlam0]
    · have hw0 : W.weight p.1 q = 0 :=
        le_antisymm (not_lt.mp ((W.edge_iff p.1 q).not.mp he)) (W.weight_nonneg p.1 q)
      simp [W.cocycleKernel_def, hw0]
  simp_rw [hterm, ← Finset.mul_sum, hstoch p.1, mul_one, mul_comm]

private theorem gamma_eq_of_isCompleteCocycleMeasure [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} {lam_inv : ℝ} {Γ : V → V → ℝ}
    (hlam : 0 < lam_inv) (hΓ_pos : W.IsPositiveCocycle Γ)
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final)
    (y : V) : W.gamma y = lam_inv := by
  classical
  let _ : Fintype (W.accessibleVertices y) := Fintype.ofFinite _
  have hΓ := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).1
  have hΓ_gt := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).2
  have _ : Nonempty (W.accessibleVertices y) := ⟨⟨y, W.self_mem_accessibleVertices y⟩⟩
  have heig := cocycle_accessible_mulVec hΓ hμ y
  have hpos : ∀ p : W.accessibleVertices y, 0 < Γ y p.1 := fun p ↦
    hΓ_gt y p.1 ((W.mem_accessibleVertices_iff y p.1).mp p.2)
  have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
    (W.subdigraph (W.accessibleVertices y)).adjMatrix_nonneg hpos heig
  rw [gamma_eq_spectralRadius_subdigraph W y, WeightedDigraph.spectralRadius_def,
    Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hlam.le]

private theorem lam_eq_spectralRadius_of_isCompleteCocycleMeasure [Fintype V] [Nonempty V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)}
    {lam_inv : ℝ} {Γ : V → V → ℝ} (hlam : 0 < lam_inv) (hΓ_pos : W.IsPositiveCocycle Γ)
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final) :
    lam_inv = W.spectralRadius := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hle : lam_inv ≤ W.spectralRadius := by
    rw [← gamma_eq_of_isCompleteCocycleMeasure hlam hΓ_pos hμ x₀]
    exact W.gamma_le_spectralRadius x₀
  have hge : W.spectralRadius ≤ lam_inv := by
    rw [W.spectralRadius_eq_sup_accessClass]
    refine Finset.sup'_le _ _ fun y _ ↦ ?_
    let _ : Fintype (W.accessibleVertices y) := Fintype.ofFinite _
    have hsub_le :
        (W.subdigraph (W.accessClass y)).spectralRadius ≤
          (W.subdigraph (W.accessibleVertices y)).spectralRadius := by
      let S := W.accessibleVertices y
      let sub : Set S := {z : S | z.1 ∈ W.accessClass y}
      let e : W.accessClass y ≃ sub :=
        ⟨fun z ↦ ⟨⟨z.1, (W.mem_accessibleVertices_iff y z.1).mpr
            ((W.communicates_def y z.1).mp ((W.mem_accessClass_iff y z.1).mp z.2)).1⟩, z.2⟩,
         fun z ↦ ⟨z.1.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hmat : (W.subdigraph (W.accessClass y)).adjMatrix.map Complex.ofReal =
          (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
            ((Matrix.submatrixClass (W.subdigraph S).adjMatrix sub).map Complex.ofReal) := by
        ext a b; simp [e, Matrix.submatrix_apply]
      have hspec :
          spectrum ℂ ((W.subdigraph (W.accessClass y)).adjMatrix.map Complex.ofReal) =
            spectrum ℂ
              ((Matrix.submatrixClass (W.subdigraph S).adjMatrix sub).map Complex.ofReal) := by
        rw [hmat, AlgEquiv.spectrum_eq]
      have hper_eq : (W.subdigraph (W.accessClass y)).spectralRadius =
          Matrix.perronRoot (Matrix.submatrixClass (W.subdigraph S).adjMatrix sub) := by
        rw [spectralRadius_def, Matrix.perronRoot_def, Matrix.perronRoot_def,
          spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
      rw [hper_eq, spectralRadius_def]
      exact Matrix.perronRoot_submatrixClass_le (W.subdigraph S).adjMatrix_nonneg sub
    rw [← gamma_eq_spectralRadius_subdigraph W y,
      gamma_eq_of_isCompleteCocycleMeasure hlam hΓ_pos hμ y] at hsub_le
    exact hsub_le
  exact le_antisymm hle hge

/-- Every complete cocycle measure on a finite nonempty weighted digraph forces `W.IsUmbrella`
(Theorem 3.8, `thr:6`, converse direction). -/
theorem isUmbrella_of_isCompleteCocycleMeasure [Fintype V] [Nonempty V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)}
    (hμ : W.IsCompleteCocycleMeasure μ) : W.IsUmbrella := by
  classical
  obtain ⟨lam_inv, Γ, hlam, hΓ_pos, hμ_eq⟩ := (W.isCompleteCocycleMeasure_def μ).mp hμ
  have hΓ := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).1
  have hΓ_gt := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).2
  have hlam_eq : lam_inv = W.spectralRadius :=
    lam_eq_spectralRadius_of_isCompleteCocycleMeasure hlam hΓ_pos hμ_eq
  have hρ : 0 < W.spectralRadius := hlam_eq ▸ hlam
  refine (W.isUmbrella_def).mpr ⟨hρ, fun D ↦ ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩⟩
  · have hDacc : W.IsAccessClass D := ((W.isBasicClass_def D).mp hD).1
    obtain ⟨x, hxD⟩ := hDacc.nonempty
    have hD_eq : D = W.accessClass x := hDacc.eq_accessClass hxD
    have hD_sub : D ⊆ W.accessibleVertices x := fun y hy ↦ by
      rw [hD_eq, W.mem_accessClass_iff, W.communicates_def] at hy
      exact (W.mem_accessibleVertices_iff x y).mpr hy.1
    let _ : Fintype D := Fintype.ofFinite D
    let _ : Fintype (W.accessibleVertices x) := Fintype.ofFinite _
    let A := (W.subdigraph D).adjMatrix
    have hDρ : (W.subdigraph D).spectralRadius = W.spectralRadius :=
      ((W.isBasicClass_iff_of_fintype D).mp hD).2
    have hirr : A.IsIrreducible :=
      isIrreducible_subdigraph_of_pos_spectralRadius hDacc (hDρ.symm ▸ hρ)
    let _ : Nonempty D := ⟨⟨x, hxD⟩⟩
    obtain ⟨r₀, hr₀_pos, ℓ₀, hℓ₀, hAℓ₀⟩ := hirr.transpose.exists_mulVec_eq_smul
    have htrans : Aᵀ.perronRoot = A.perronRoot := by
      rw [Matrix.perronRoot_def, Matrix.perronRoot_def]
      have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
      rw [hmap, Matrix.spectralRadius_transpose]
    have hr₀_lam : r₀ = lam_inv := by
      have hper : r₀ = Aᵀ.perronRoot :=
        (Matrix.perronRoot_eq_of_isIrreducible_mulVec
          hirr.transpose hr₀_pos.le hℓ₀ hAℓ₀).symm
      rw [hper, htrans, ← WeightedDigraph.spectralRadius_def, hDρ, hlam_eq]
    rw [hr₀_lam] at hAℓ₀
    have hℓ₀A : ℓ₀ ᵥ* A = lam_inv • ℓ₀ := by rwa [← Matrix.mulVec_transpose]
    let β : D → ℝ := fun p ↦ Γ x p.1
    have heig_Sx := cocycle_accessible_mulVec hΓ hμ_eq x
    have hsub_le : A *ᵥ β ≤ lam_inv • β := fun p ↦ by
      have hp_sx : p.1 ∈ W.accessibleVertices x := hD_sub p.2
      have hp_acc : W.HasAccess x p.1 := (W.mem_accessibleVertices_iff x p.1).mp hp_sx
      have hp_eq := congrFun heig_Sx ⟨p.1, hp_sx⟩
      simp only [A, β, Matrix.mulVec, dotProduct, adjMatrix_apply, subdigraph_weight,
        Pi.smul_apply, smul_eq_mul] at hp_eq ⊢
      have hSx_full :
          (∑ q : W.accessibleVertices x, W.weight p.1 q.1 * Γ x q.1) =
            ∑ q : V, W.weight p.1 q * Γ x q := by
        rw [sum_split_compl_cm (W.accessibleVertices x) (fun q ↦ W.weight p.1 q * Γ x q)]
        have hcompl0 :
            (∑ q : ((W.accessibleVertices x)ᶜ : Set V), W.weight p.1 q.1 * Γ x q.1) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            have hw0 : W.weight p.1 q.1 = 0 := by
              refine le_antisymm (not_lt.mp fun hpos ↦ q.2 ?_) (W.weight_nonneg p.1 q.1)
              exact (W.mem_accessibleVertices_iff x q.1).mpr
                (hp_acc.trans (W.hasAccess_of_edge ((W.edge_iff p.1 q.1).mpr hpos)))
            rw [hw0, zero_mul]
        rw [hcompl0, add_zero]
      rw [hSx_full, sum_split_compl_cm D (fun q ↦ W.weight p.1 q * Γ x q)] at hp_eq
      have hcompl_nn : 0 ≤ ∑ q : (Dᶜ : Set V), W.weight p.1 q.1 * Γ x q.1 :=
        Finset.sum_nonneg fun q _ ↦ by
          by_cases he : W.Edge p.1 q.1
          · exact mul_nonneg (W.weight_nonneg p.1 q.1)
              (hΓ_gt x q.1 (hp_acc.trans (W.hasAccess_of_edge he))).le
          · have hw0 : W.weight p.1 q.1 = 0 :=
              le_antisymm (not_lt.mp ((W.edge_iff p.1 q.1).not.mp he)) (W.weight_nonneg p.1 q.1)
            rw [hw0, zero_mul]
      linarith
    have hdot0 : ℓ₀ ⬝ᵥ (lam_inv • β - A *ᵥ β) = 0 := by
      rw [dotProduct_sub, dotProduct_mulVec, hℓ₀A, dotProduct_smul, smul_dotProduct, sub_self]
    have hsub_eq : ∀ p : D, (A *ᵥ β) p = lam_inv * β p := fun p ↦ by
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
        mul_nonneg (hℓ₀ q).le (sub_nonneg.mpr (hsub_le q))).mp hdot0 p (Finset.mem_univ p)
      have hsub0 : (lam_inv • β - A *ᵥ β) p = 0 :=
        (mul_eq_zero.mp hp0).resolve_left (hℓ₀ p).ne'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hsub0
      exact hsub0.symm
    refine isFinalClass_iff_isFinalSet.mpr ⟨hDacc, (W.isFinalSet_def D).mpr fun a ha b hab ↦ ?_⟩
    by_contra hbD
    obtain ⟨p, hpD, q, hqD, hpq⟩ := exists_edge_exit_of_hasAccess_not_mem ha hbD hab
    have hp_sx : p ∈ W.accessibleVertices x := hD_sub hpD
    have hp_acc : W.HasAccess x p := (W.mem_accessibleVertices_iff x p).mp hp_sx
    have hp_eq := congrFun heig_Sx ⟨p, hp_sx⟩
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, subdigraph_weight,
      Pi.smul_apply, smul_eq_mul] at hp_eq
    have hSx_full :
        (∑ r : W.accessibleVertices x, W.weight p r.1 * Γ x r.1) =
          ∑ r : V, W.weight p r * Γ x r := by
      rw [sum_split_compl_cm (W.accessibleVertices x) (fun r ↦ W.weight p r * Γ x r)]
      have hcompl0 :
          (∑ r : ((W.accessibleVertices x)ᶜ : Set V), W.weight p r.1 * Γ x r.1) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hw0 : W.weight p r.1 = 0 := by
            refine le_antisymm (not_lt.mp fun hpos ↦ r.2 ?_) (W.weight_nonneg p r.1)
            exact (W.mem_accessibleVertices_iff x r.1).mpr
              (hp_acc.trans (W.hasAccess_of_edge ((W.edge_iff p r.1).mpr hpos)))
          rw [hw0, zero_mul]
      rw [hcompl0, add_zero]
    rw [hSx_full, sum_split_compl_cm D (fun r ↦ W.weight p r * Γ x r)] at hp_eq
    have hD_eq_p := hsub_eq ⟨p, hpD⟩
    simp only [A, Matrix.mulVec, dotProduct, adjMatrix_apply, subdigraph_weight, β] at hD_eq_p
    have hcompl_zero : (∑ r : (Dᶜ : Set V), W.weight p r.1 * Γ x r.1) = 0 := by linarith
    have hcompl_nn : ∀ r : (Dᶜ : Set V), 0 ≤ W.weight p r.1 * Γ x r.1 := fun r ↦ by
      by_cases he : W.Edge p r.1
      · exact mul_nonneg (W.weight_nonneg p r.1)
          (hΓ_gt x r.1 (hp_acc.trans (W.hasAccess_of_edge he))).le
      · have hw0 : W.weight p r.1 = 0 :=
          le_antisymm (not_lt.mp ((W.edge_iff p r.1).not.mp he)) (W.weight_nonneg p r.1)
        rw [hw0, zero_mul]
    have hq_zero := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hcompl_nn r).mp hcompl_zero
      ⟨q, hqD⟩ (Finset.mem_univ _)
    have hq_pos : 0 < W.weight p q * Γ x q :=
      mul_pos ((W.edge_iff p q).mp hpq)
        (hΓ_gt x q (hp_acc.trans (W.hasAccess_of_edge hpq)))
    exact hq_pos.ne' hq_zero
  · obtain ⟨hDacc, hDset⟩ := isFinalClass_iff_isFinalSet.mp hD
    obtain ⟨x, hxD⟩ := hDacc.nonempty
    have hD_eq : D = W.accessibleVertices x := by
      ext y
      constructor
      · intro hy
        rw [hDacc.eq_accessClass hxD, W.mem_accessClass_iff, W.communicates_def] at hy
        exact (W.mem_accessibleVertices_iff x y).mpr hy.1
      · intro hy
        exact (W.isFinalSet_def D).mp hDset x hxD y ((W.mem_accessibleVertices_iff x y).mp hy)
    refine (W.isBasicClass_iff_of_fintype D).mpr ⟨hDacc, ?_⟩
    rw [spectralRadius_subdigraph_congr hD_eq, ← gamma_eq_spectralRadius_subdigraph W x,
      gamma_eq_of_isCompleteCocycleMeasure hlam hΓ_pos hμ_eq x, hlam_eq]

/-- When every vertex is accessible from `x₀`, any complete cocycle measure witness `(lam_inv, Γ)`
satisfies `lam_inv = ρ(W)`, `r(y) = Γ(x₀, y)` is a positive `ρ(W)`-eigenvector normalized by
`r(x₀) = 1`, and `Γ(x, y) = r(y) / r(x)` for all `x ⇒ y`. -/
theorem isCompleteCocycleMeasure_witness_eq_of_forall_hasAccess [Fintype V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)} (x₀ : V)
    (hacc : ∀ y : V, W.HasAccess x₀ y) {lam_inv : ℝ} {Γ : V → V → ℝ} (hlam : 0 < lam_inv)
    (hΓ_pos : W.IsPositiveCocycle Γ)
    (hμ : ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final) :
    lam_inv = W.spectralRadius ∧
      (∀ y : V, 0 < Γ x₀ y) ∧
      Γ x₀ x₀ = 1 ∧
      W.adjMatrix *ᵥ (fun y ↦ Γ x₀ y) = W.spectralRadius • (fun y ↦ Γ x₀ y) ∧
      (∀ x y : V, W.HasAccess x y → Γ x y = Γ x₀ y / Γ x₀ x) := by
  classical
  have _ : Nonempty V := ⟨x₀⟩
  let _ : Fintype (W.accessibleVertices x₀) := Fintype.ofFinite _
  have hΓ := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).1
  have hΓ_mul := ((W.isCocycle_def Γ).mp hΓ).2
  have hΓ_gt := ((W.isPositiveCocycle_def Γ).mp hΓ_pos).2
  have hlam_eq : lam_inv = W.spectralRadius :=
    lam_eq_spectralRadius_of_isCompleteCocycleMeasure hlam hΓ_pos hμ
  have heig_sub := cocycle_accessible_mulVec hΓ hμ x₀
  have heig : W.adjMatrix *ᵥ (fun y ↦ Γ x₀ y) = W.spectralRadius • (fun y ↦ Γ x₀ y) := by
    ext y
    have hy := congrFun heig_sub ⟨y, (W.mem_accessibleVertices_iff x₀ y).mpr (hacc y)⟩
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, subdigraph_weight,
      Pi.smul_apply, smul_eq_mul] at hy ⊢
    have hsum :
        (∑ z : W.accessibleVertices x₀, W.weight y z.1 * Γ x₀ z.1) =
          ∑ z : V, W.weight y z * Γ x₀ z := by
      let e : W.accessibleVertices x₀ ≃ V :=
        ⟨Subtype.val, fun z ↦ ⟨z, (W.mem_accessibleVertices_iff x₀ z).mpr (hacc z)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [← hsum, hy, hlam_eq]
  refine ⟨hlam_eq, fun y ↦ hΓ_gt x₀ y (hacc y), cocycle_diag_eq_one_of_cylinder hμ x₀, heig,
    fun x y hxy ↦ ?_⟩
  have hmul := hΓ_mul x₀ x y (hacc x) hxy
  have hrx0 : Γ x₀ x ≠ 0 := (hΓ_gt x₀ x (hacc x)).ne'
  field_simp [hrx0]
  linarith

end ConverseAnalysis

/-! ### 3. Theorem 3.8 (`thr:6`), strongly connected uniqueness, and Corollary 3.9 (`cor:1`) -/

section MainTheorems

variable {V : Type*}

/-- **Theorem 3.8 (`thr:6`, part 1)**: a weighted digraph on a nonempty finite vertex set is an
umbrella digraph if and only if it admits a complete cocycle measure. -/
theorem isUmbrella_iff_exists_completeCocycleMeasure [Fintype V] [Nonempty V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] (W : WeightedDigraph V) :
    W.IsUmbrella ↔
      ∃ μ : (x : V) → ProbabilityMeasure (InfPathFrom W x), W.IsCompleteCocycleMeasure μ := by
  classical
  constructor
  · intro hW
    have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
    let r : V → ℝ := ∑ D : W.basicClassFinset, (1 : ℝ) • W.rightBasicEigenvector D.1
    have hr_pos : ∀ x : V, 0 < r x :=
      (W.umbrella_pos_eigenvector_iff hW (fun _ ↦ 1)).mpr fun _ ↦ one_pos
    have hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r := by
      simp only [r, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [adjMatrix_mulVec_rightBasicEigenvector hW.isAugmentedUmbrella
        ((W.mem_basicClassFinset_iff D.1).mp D.2), smul_comm]
    exact ⟨W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig,
      isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector hρ hr_pos hr_eig⟩
  · rintro ⟨μ, hμ⟩
    exact isUmbrella_of_isCompleteCocycleMeasure hμ

/-- Positivity of every canonical right basic-class eigenvector at a vertex `x₀` that accesses all
of `V`. -/
theorem rightBasicEigenvector_pos_of_forall_hasAccess [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) (x₀ : V)
    (hacc : ∀ y : V, W.HasAccess x₀ y) (D : W.basicClassFinset) :
    0 < W.rightBasicEigenvector D.1 x₀ := by
  have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
  obtain ⟨b, hbD⟩ := ((W.isBasicClass_def D.1).mp hD).1.nonempty
  exact (rightBasicEigenvector_pos_iff haug hD x₀).mpr ⟨b, hbD, hacc b⟩

/-- Positive `ρ(W)`-eigenvector `r_c = ∑_D (c_D / r_D(x₀)) r_D` normalized by `r_c(x₀) = 1`
associated to simplex coordinates `c : W.basicClassFinset → ℝ`. -/
noncomputable def simplexEigenvector [Fintype V] [DecidableEq V] (W : WeightedDigraph V)
    (x₀ : V) (c : W.basicClassFinset → ℝ) : V → ℝ :=
  ∑ D : W.basicClassFinset,
    (c D / W.rightBasicEigenvector D.1 x₀) • W.rightBasicEigenvector D.1

theorem simplexEigenvector_def [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (x₀ : V)
    (c : W.basicClassFinset → ℝ) :
    W.simplexEigenvector x₀ c =
      ∑ D : W.basicClassFinset,
        (c D / W.rightBasicEigenvector D.1 x₀) • W.rightBasicEigenvector D.1 := by rfl

@[simp]
theorem simplexEigenvector_apply [Fintype V] [DecidableEq V] (W : WeightedDigraph V) (x₀ : V)
    (c : W.basicClassFinset → ℝ) (x : V) :
    W.simplexEigenvector x₀ c x =
      ∑ D : W.basicClassFinset,
        (c D / W.rightBasicEigenvector D.1 x₀) * W.rightBasicEigenvector D.1 x := by
  simp [simplexEigenvector_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Entrywise positivity of `W.simplexEigenvector x₀ c` when `∀ D, 0 < c D` and `x₀` accesses
all of `V`. -/
theorem simplexEigenvector_pos [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y)
    {c : W.basicClassFinset → ℝ} (hc_pos : ∀ D, 0 < c D) (x : V) :
    0 < W.simplexEigenvector x₀ c x := by
  rw [simplexEigenvector_def]
  refine (W.umbrella_pos_eigenvector_iff hW
    (fun D ↦ c D / W.rightBasicEigenvector D.1 x₀)).mpr (fun D ↦ ?_) x
  exact div_pos (hc_pos D)
    (rightBasicEigenvector_pos_of_forall_hasAccess hW.isAugmentedUmbrella x₀ hacc D)

/-- `W.simplexEigenvector x₀ c` is a right `ρ(W)`-eigenvector of `W.adjMatrix`. -/
theorem adjMatrix_mulVec_simplexEigenvector [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) (x₀ : V) (c : W.basicClassFinset → ℝ) :
    W.adjMatrix *ᵥ W.simplexEigenvector x₀ c = W.spectralRadius • W.simplexEigenvector x₀ c := by
  rw [simplexEigenvector_def, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [adjMatrix_mulVec_rightBasicEigenvector haug ((W.mem_basicClassFinset_iff D.1).mp D.2),
    smul_comm]

/-- Normalization `r_c(x₀) = 1` when `∑ D, c D = 1` and `x₀` accesses all of `V`. -/
theorem simplexEigenvector_base_eq_one [Fintype V] [DecidableEq V] {W : WeightedDigraph V}
    (haug : W.IsAugmentedUmbrella) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y)
    {c : W.basicClassFinset → ℝ} (hc_sum : ∑ D, c D = 1) :
    W.simplexEigenvector x₀ c x₀ = 1 := by
  rw [simplexEigenvector_apply]
  have hterm : ∀ D : W.basicClassFinset,
      (c D / W.rightBasicEigenvector D.1 x₀) * W.rightBasicEigenvector D.1 x₀ = c D := fun D ↦
    div_mul_cancel₀ _
      (rightBasicEigenvector_pos_of_forall_hasAccess haug x₀ hacc D).ne'
  simp_rw [hterm, hc_sum]

private theorem dotProduct_rightBasicEigenvector_eq_of_mem_ker [Fintype V] [DecidableEq V]
    {W : WeightedDigraph V} (haug : W.IsAugmentedUmbrella) {r : V → ℝ}
    (hr : W.adjMatrix *ᵥ r = W.spectralRadius • r) :
    r = ∑ D : W.basicClassFinset,
      (W.leftBasicEigenvector D.1 ⬝ᵥ r) • W.rightBasicEigenvector D.1 := by
  have hr_ker : r ∈ LinearMap.ker
      (W.adjMatrix.toLin' - W.spectralRadius • (1 : Module.End ℝ (V → ℝ))) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, hr, sub_self]
  rw [← span_rightBasicEigenvector_eq_ker haug] at hr_ker
  refine (Submodule.span_induction
    (p := fun u _ ↦
      ∑ D : W.basicClassFinset, (W.leftBasicEigenvector D.1 ⬝ᵥ u) • W.rightBasicEigenvector D.1 =
        u) ?_ ?_ ?_ ?_ hr_ker).symm
  · rintro _ ⟨D₀, rfl⟩
    have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
    rw [Finset.sum_eq_single D₀]
    · rw [leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD₀ hD₀,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
    · intro D _ hne
      have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
      have hne' : D.1 ≠ D₀.1 := fun heq ↦ hne (Subtype.ext heq)
      rw [leftBasicEigenvector_dotProduct_rightBasicEigenvector haug hD hD₀,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
  · simp [dotProduct_zero]
  · intro x y _ _ hx hy
    simp_rw [dotProduct_add, add_smul, Finset.sum_add_distrib, hx, hy]
  · intro a x _ hx
    simp_rw [dotProduct_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]

/-- **Theorem 3.8 (`thr:6`, part 2)**: when `W` is an umbrella digraph accessible from `x₀`, the
complete cocycle measures on `W` are canonically parameterized by the open `(p - 1)`-simplex on
`W.basicClassFinset`. -/
noncomputable def completeCocycleSimplexEquiv [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y) :
    {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1} ≃
      {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x) // W.IsCompleteCocycleMeasure μ} where
  toFun c :=
    let hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
    ⟨W.completeCocycleMeasureOfEigenvector hρ (W.simplexEigenvector x₀ c.1)
        (simplexEigenvector_pos hW x₀ hacc c.2.1)
        (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1),
      isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector hρ
        (simplexEigenvector_pos hW x₀ hacc c.2.1)
        (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1)⟩
  invFun μ :=
    let hμ := (W.isCompleteCocycleMeasure_def μ.1).mp μ.2
    let Γ := hμ.choose_spec.choose
    let r : V → ℝ := fun y ↦ Γ x₀ y
    let hspec := isCompleteCocycleMeasure_witness_eq_of_forall_hasAccess x₀ hacc
      hμ.choose_spec.choose_spec.1 hμ.choose_spec.choose_spec.2.1
      hμ.choose_spec.choose_spec.2.2
    let α : W.basicClassFinset → ℝ := fun D ↦ W.leftBasicEigenvector D.1 ⬝ᵥ r
    have hr_decomp : r = ∑ D : W.basicClassFinset, α D • W.rightBasicEigenvector D.1 :=
      dotProduct_rightBasicEigenvector_eq_of_mem_ker hW.isAugmentedUmbrella hspec.2.2.2.1
    have hα_pos : ∀ D : W.basicClassFinset, 0 < α D :=
      (W.umbrella_pos_eigenvector_iff hW α).mp fun y ↦ by
        have hy : 0 < r y := hspec.2.1 y
        rwa [hr_decomp] at hy
    ⟨fun D ↦ α D * W.rightBasicEigenvector D.1 x₀,
      fun D ↦ mul_pos (hα_pos D)
        (rightBasicEigenvector_pos_of_forall_hasAccess hW.isAugmentedUmbrella x₀ hacc D),
      by
        have hx₀ : (∑ D : W.basicClassFinset, α D * W.rightBasicEigenvector D.1 x₀) = r x₀ := by
          have hx := congrFun hr_decomp x₀
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx.symm
        exact hx₀.trans hspec.2.2.1⟩
  left_inv c := by
    apply Subtype.ext
    ext D₀
    dsimp only
    set μ := W.completeCocycleMeasureOfEigenvector ((W.isUmbrella_def).mp hW).1
      (W.simplexEigenvector x₀ c.1) (simplexEigenvector_pos hW x₀ hacc c.2.1)
      (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1)
    have hμ_wit : W.IsCompleteCocycleMeasure μ :=
      isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector ((W.isUmbrella_def).mp hW).1
        (simplexEigenvector_pos hW x₀ hacc c.2.1)
        (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1)
    have hμ := (W.isCompleteCocycleMeasure_def μ).mp hμ_wit
    set lam_inv := hμ.choose
    set Γ := hμ.choose_spec.choose
    have hspec := isCompleteCocycleMeasure_witness_eq_of_forall_hasAccess x₀ hacc
      hμ.choose_spec.choose_spec.1 hμ.choose_spec.choose_spec.2.1
      hμ.choose_spec.choose_spec.2.2
    have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
    have hr_eq : (fun y ↦ Γ x₀ y) = W.simplexEigenvector x₀ c.1 := by
      ext y
      obtain ⟨u⟩ := exists_finPathBetween_of_hasAccess' (hacc y)
      have h1 : (μ x₀ : Measure (InfPathFrom W x₀)).real
            (upInfCylinder (⟨u.1, u.2.1⟩ : FinPathFrom W x₀)) =
          lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x₀ y := by
        have h := hμ.choose_spec.choose_spec.2.2 x₀ ⟨u.1, u.2.1⟩
        simpa only [u.2.2] using h
      have h2 : (μ x₀ : Measure (InfPathFrom W x₀)).real
            (upInfCylinder (⟨u.1, u.2.1⟩ : FinPathFrom W x₀)) =
          W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
            (W.simplexEigenvector x₀ c.1 y / W.simplexEigenvector x₀ c.1 x₀) := by
        have h := completeCocycleMeasureOfEigenvector_upInfCylinder hρ
          (simplexEigenvector_pos hW x₀ hacc c.2.1)
          (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1) x₀ ⟨u.1, u.2.1⟩
        simp only [u.2.2] at h
        exact h
      have hcyl :
          lam_inv ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x₀ y =
            W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
              (W.simplexEigenvector x₀ c.1 y / W.simplexEigenvector x₀ c.1 x₀) :=
        h1.symm.trans h2
      have hlam_eq : lam_inv = W.spectralRadius := hspec.1
      rw [hlam_eq, simplexEigenvector_base_eq_one hW.isAugmentedUmbrella x₀ hacc c.2.2, div_one]
        at hcyl
      have hfac : 0 < W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight :=
        mul_pos (zpow_pos hρ _) u.1.pathWeight_pos
      exact mul_left_cancel₀ hfac.ne' hcyl
    have hdot :
        (W.leftBasicEigenvector D₀.1 ⬝ᵥ fun y ↦ Γ x₀ y) =
          c.1 D₀ / W.rightBasicEigenvector D₀.1 x₀ := by
      rw [hr_eq, simplexEigenvector_def, dotProduct_sum, Finset.sum_eq_single D₀]
      · have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
        rw [dotProduct_smul, smul_eq_mul,
          leftBasicEigenvector_dotProduct_rightBasicEigenvector hW.isAugmentedUmbrella hD₀ hD₀,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro D _ hne
        have hD₀ : W.IsBasicClass D₀.1 := (W.mem_basicClassFinset_iff D₀.1).mp D₀.2
        have hD : W.IsBasicClass D.1 := (W.mem_basicClassFinset_iff D.1).mp D.2
        have hne' : D₀.1 ≠ D.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        rw [dotProduct_smul, smul_eq_mul,
          leftBasicEigenvector_dotProduct_rightBasicEigenvector hW.isAugmentedUmbrella hD₀ hD,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ D₀) hmem
    rw [hdot]
    exact div_mul_cancel₀ _
      (rightBasicEigenvector_pos_of_forall_hasAccess hW.isAugmentedUmbrella x₀ hacc D₀).ne'
  right_inv μ := by
    apply Subtype.ext
    funext x
    dsimp only
    have hμ := (W.isCompleteCocycleMeasure_def μ.1).mp μ.2
    set lam_inv := hμ.choose
    set Γ := hμ.choose_spec.choose
    have hspec := isCompleteCocycleMeasure_witness_eq_of_forall_hasAccess x₀ hacc
      hμ.choose_spec.choose_spec.1 hμ.choose_spec.choose_spec.2.1
      hμ.choose_spec.choose_spec.2.2
    set r : V → ℝ := fun y ↦ Γ x₀ y
    set α : W.basicClassFinset → ℝ := fun D ↦ W.leftBasicEigenvector D.1 ⬝ᵥ r
    have hr_decomp : r = ∑ D : W.basicClassFinset, α D • W.rightBasicEigenvector D.1 :=
      dotProduct_rightBasicEigenvector_eq_of_mem_ker hW.isAugmentedUmbrella hspec.2.2.2.1
    have hsimplex_eq :
        W.simplexEigenvector x₀ (fun D ↦ α D * W.rightBasicEigenvector D.1 x₀) = r := by
      rw [simplexEigenvector_def]
      refine Eq.trans ?_ hr_decomp.symm
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      have hpos := rightBasicEigenvector_pos_of_forall_hasAccess hW.isAugmentedUmbrella x₀ hacc D
      rw [mul_div_cancel_right₀ _ hpos.ne']
    have hα_pos : ∀ D : W.basicClassFinset, 0 < α D :=
      (W.umbrella_pos_eigenvector_iff hW α).mp fun y ↦ by
        have hy : 0 < r y := hspec.2.1 y
        rwa [hr_decomp] at hy
    have hc_pos : ∀ D : W.basicClassFinset, 0 < α D * W.rightBasicEigenvector D.1 x₀ := fun D ↦
      mul_pos (hα_pos D)
        (rightBasicEigenvector_pos_of_forall_hasAccess hW.isAugmentedUmbrella x₀ hacc D)
    have hρ : 0 < W.spectralRadius := ((W.isUmbrella_def).mp hW).1
    refine ext_probabilityMeasure_infPathFrom fun u ↦ ?_
    rw [completeCocycleMeasureOfEigenvector_upInfCylinder hρ
      (simplexEigenvector_pos hW x₀ hacc hc_pos)
      (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ _) x u, hsimplex_eq]
    have hμu := hμ.choose_spec.choose_spec.2.2 x u
    have hacc_xu : W.HasAccess x u.1.final := by
      have := u.1.hasAccess_initial_final
      rwa [u.2] at this
    rw [hμu, ← hspec.1, ← hspec.2.2.2.2 x u.1.final hacc_xu]

/-- Exact formula for `completeCocycleSimplexEquiv` applied to simplex coordinates `c`. -/
theorem completeCocycleSimplexEquiv_apply [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y)
    (c : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1}) :
    (W.completeCocycleSimplexEquiv hW x₀ hacc c).1 =
      W.completeCocycleMeasureOfEigenvector ((W.isUmbrella_def).mp hW).1
        (W.simplexEigenvector x₀ c.1) (simplexEigenvector_pos hW x₀ hacc c.2.1)
        (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1) := by rfl

/-- **Theorem 3.8 (`thr:6`, cylinder formula)**: the complete cocycle measure parameterized by
open-simplex coordinates `c` assigns cylinder mass
`(μ_c)_x(↑ u) = ρ^{-ℓ(u)} w(u) (r_c(κ(u)) / r_c(x))`. -/
theorem completeCocycleSimplexEquiv_apply_cylinder [Fintype V] [DecidableEq V] [TopologicalSpace V]
    [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] {W : WeightedDigraph V}
    (hW : W.IsUmbrella) (x₀ : V) (hacc : ∀ y : V, W.HasAccess x₀ y)
    (c : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1})
    (x : V) (u : FinPathFrom W x) :
    ((W.completeCocycleSimplexEquiv hW x₀ hacc c).1 x : Measure (InfPathFrom W x)).real
        (upInfCylinder u) =
      W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight *
        (W.simplexEigenvector x₀ c.1 u.1.final / W.simplexEigenvector x₀ c.1 x) := by
  rw [completeCocycleSimplexEquiv_apply]
  exact completeCocycleMeasureOfEigenvector_upInfCylinder ((W.isUmbrella_def).mp hW).1
    (simplexEigenvector_pos hW x₀ hacc c.2.1)
    (adjMatrix_mulVec_simplexEigenvector hW.isAugmentedUmbrella x₀ c.1) x u

/-- **Theorem 3.8 consequence (lines 480–483)**: a strongly connected digraph of positive spectral
radius admits a unique complete cocycle measure, whose cylinder masses (and cocycle kernel) are
given by `Γ(x, y) = r(y) / r(x)` for any positive right Perron eigenvector `r`. -/
theorem existsUnique_completeCocycleMeasure_of_isStronglyConnected [Fintype V]
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    {W : WeightedDigraph V} (hconn : W.IsStronglyConnected) (hρ : 0 < W.spectralRadius) :
    (∃! μ : (x : V) → ProbabilityMeasure (InfPathFrom W x), W.IsCompleteCocycleMeasure μ) ∧
      ∀ (μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)), W.IsCompleteCocycleMeasure μ →
        ∀ (r : V → ℝ) (hr_pos : ∀ x : V, 0 < r x)
          (hr_eig : W.adjMatrix *ᵥ r = W.spectralRadius • r),
          μ = W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig ∧
            ∀ (x : V) (u : FinPathFrom W x),
              (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
                W.spectralRadius ^ (-(u.1.length : ℤ)) * u.1.pathWeight * (r u.1.final / r x) := by
  classical
  obtain ⟨⟨x₀⟩, hF⟩ := adjMatrix_ne_zero_of_pos_spectralRadius hρ
  have _ : Nonempty V := ⟨x₀⟩
  have hW : W.IsUmbrella := IsStronglyConnected.isUmbrella hconn hF
  have hacc : ∀ y : V, W.HasAccess x₀ y := (W.isStronglyConnected_def).mp hconn x₀
  have hfin_eq : W.basicClassFinset = {Set.univ} := by
    ext D
    rw [Finset.mem_singleton, mem_basicClassFinset_iff]
    exact isBasicClass_iff_eq_univ_of_isStronglyConnected hconn D
  have hU : Set.univ ∈ W.basicClassFinset := by rw [hfin_eq]; exact Finset.mem_singleton_self _
  let D₀ : W.basicClassFinset := ⟨Set.univ, hU⟩
  have huniq_D : ∀ D : W.basicClassFinset, D = D₀ := fun D ↦ Subtype.ext <| by
    have hD : D.1 ∈ ({Set.univ} : Finset (Set V)) := hfin_eq ▸ D.2
    exact Finset.mem_singleton.mp hD
  let c₀ : {c : W.basicClassFinset → ℝ // (∀ D, 0 < c D) ∧ ∑ D, c D = 1} :=
    ⟨fun _ ↦ 1, fun _ ↦ one_pos, by
      rw [Finset.sum_eq_single D₀ (fun D _ hne ↦ absurd (huniq_D D) hne)
        (fun hmem ↦ absurd (Finset.mem_univ D₀) hmem)]⟩
  let e := W.completeCocycleSimplexEquiv hW x₀ hacc
  have huniq_μ : ∀ μ : (x : V) → ProbabilityMeasure (InfPathFrom W x),
      W.IsCompleteCocycleMeasure μ → μ = (e c₀).1 := fun μ hμ ↦ by
    have hc_eq : e.symm ⟨μ, hμ⟩ = c₀ := by
      apply Subtype.ext
      ext D
      rw [huniq_D D]
      have hsum := (e.symm ⟨μ, hμ⟩).2.2
      rw [Finset.sum_eq_single D₀ (fun D' _ hne ↦ absurd (huniq_D D') hne)
        (fun hmem ↦ absurd (Finset.mem_univ D₀) hmem)] at hsum
      exact hsum
    exact congrArg Subtype.val ((e.apply_symm_apply ⟨μ, hμ⟩).symm.trans (congrArg e hc_eq))
  refine ⟨⟨(e c₀).1, (e c₀).2, huniq_μ⟩, fun μ hμ r hr_pos hr_eig ↦ ?_⟩
  have hμ_r := isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector hρ hr_pos hr_eig
  have hμ_eq : μ = W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig :=
    (huniq_μ μ hμ).trans (huniq_μ _ hμ_r).symm
  refine ⟨hμ_eq, fun x u ↦ ?_⟩
  rw [hμ_eq]
  exact completeCocycleMeasureOfEigenvector_upInfCylinder hρ hr_pos hr_eig x u

/-- **Corollary 3.9 (`cor:1`)**: a weighted digraph of positive spectral radius `ρ > 0` is an
umbrella digraph if and only if its adjacency matrix has an entrywise strictly positive
`ρ`-eigenvector (derived via Theorem 3.8). -/
theorem isUmbrella_iff_exists_pos_eigenvector [Fintype V] (W : WeightedDigraph V)
    (hρ : 0 < W.spectralRadius) :
    W.IsUmbrella ↔
      ∃ r : V → ℝ, (∀ x : V, 0 < r x) ∧ W.adjMatrix *ᵥ r = W.spectralRadius • r := by
  classical
  have _ : Nonempty V := (adjMatrix_ne_zero_of_pos_spectralRadius hρ).1
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  constructor
  · intro hW
    let r : V → ℝ := ∑ D : W.basicClassFinset, (1 : ℝ) • W.rightBasicEigenvector D.1
    refine ⟨r, (W.umbrella_pos_eigenvector_iff hW (fun _ ↦ 1)).mpr fun _ ↦ one_pos, ?_⟩
    simp only [r, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [adjMatrix_mulVec_rightBasicEigenvector hW.isAugmentedUmbrella
      ((W.mem_basicClassFinset_iff D.1).mp D.2), smul_comm]
  · rintro ⟨r, hr_pos, hr_eig⟩
    exact (W.isUmbrella_iff_exists_completeCocycleMeasure).mpr
      ⟨W.completeCocycleMeasureOfEigenvector hρ r hr_pos hr_eig,
        isCompleteCocycleMeasure_completeCocycleMeasureOfEigenvector hρ hr_pos hr_eig⟩

end MainTheorems

end WeightedDigraph

end Papers.arxiv_2410_01863
