module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja,
"On the structure vector field in lightlike hypersurfaces",
arXiv:2404.00037 (v1), https://arxiv.org/abs/2404.00037v1.
Original paper copyright (c) 2024 Samuel Ssekajja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_00037.StructureVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Geometry of Proper Inascreen Lightlike Hypersurfaces

This module formalizes Section 4 of Samuel Ssekajja, *"On the structure vector
field in lightlike hypersurfaces"* (`arXiv:2404.00037v1`), concerning proper inascreen lightlike
hypersurfaces `L` of a semi-Riemannian almost contact metric manifold `(M', S)`:

1. Non-invariance of `D'`, linear independence of `{φ N, φ ξ}` (proved unconditionally from Jin's
   theorem even when `2 * reebAB = 1`), linear independence of `ζ` with every nonzero tangent
   vector, and the dimension lower bounds `4 ≤ dim M` and `5 ≤ dim M'`.
2. Construction of the smooth induced almost complex structure
   `inducedAlmostComplex : TauCeti.SmoothAlmostComplexStructure I M` (`φ`) and smooth transversal
   1-form `inducedTransversalForm` (`ω`) whenever `S.ξ` is nowhere tangent to `L`, together with
   `(\ref{bg34})`--`(\ref{bg38})`, non-existence of invariant proper inascreen hypersurfaces,
   and the metric identities `(\ref{bg40})`--`(\ref{bg41})`.
3. Non-existence of proper inascreen hypersurfaces for which `(g, φ)` is compatible or `φ` is
   `g`-skew-symmetric, together with construction of the smooth symmetric `φ`-invariant degenerate
   bilinear form `tildeMetric = g + ω ⊗ ω`, whose radical has dimension at least `2`
   and always contains `Rad(TM)` and `φ(Rad(TM))`.

## Main declarations

* **Properties and dimension bounds (`Papers.arxiv_2404_00037`)**:
  `IsInascreen.linearIndependent_φ_transversalVec_φ_rad`,
  `IsInascreen.disjoint_map_normalSubspace_φ_map_transversalSubspace_φ`,
  `IsProperInascreen.not_dPrimeSubspace_φ_invariant`,
  `IsProperInascreen.not_forall_dPrimeSubspace_φ_invariant`,
  `IsProperInascreen.linearIndependent_φ_transversalVec_φ_rad`,
  `IsProperInascreen.linearIndependent_tangent_reeb`,
  `IsProperInascreen.two_le_finrank_ambientScreenSubspace`,
  `IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank_of_point`,
  `IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank`.
* **Induced almost complex structure and 1-form (`Papers.arxiv_2404_00037`)**:
  `inducedAlmostComplex`, `inducedTransversalForm`, `inducedTransversalOneForm`,
  `inducedContactForm`, `inducedContactOneForm`,
  `mfderiv_inducedAlmostComplex_add_inducedTransversalForm`,
  `inducedAlmostComplex_rad`, `inducedTransversalForm_rad`,
  `inducedAlmostComplex_apply_apply`, `inducedTransversalForm_inducedAlmostComplex`,
  `IsInvariant`, `not_map_tangentSubspace_φ_le`, `inducedTransversalForm_ne_zero`,
  `IsProperInascreen.inducedTransversalForm_ne_zero`,
  `not_isInvariant_of_notMem_tangentSubspace`, `IsProperInascreen.not_isInvariant`.
* **Metric compatibility obstruction and `tildeMetric` (`Papers.arxiv_2404_00037`)**:
  `inducedMetric_inducedAlmostComplex`, `inducedMetric_inducedAlmostComplex_skew_defect`,
  `IsProperInascreen.not_inducedMetric_compatible_and_not_skew_at`,
  `IsProperInascreen.not_inducedMetric_compatible_and_not_skew`,
  `tildeMetric`, `tildeMetric_symm`, `tildeMetric_inducedAlmostComplex`,
  `tildeMetric_apply_rad_eq_zero`, `tildeMetric_apply_inducedAlmostComplex_rad_eq_zero`,
  `two_le_finrank_ker_tildeMetric`, `not_nondegenerate_tildeMetric`,
  `IsProperInascreen.exists_degenerateAlmostHermitian`.

## Source correspondence

* Section 4 of `arXiv:2404.00037v1`:
  - : `IsProperInascreen.not_dPrimeSubspace_φ_invariant`,
    `IsProperInascreen.not_forall_dPrimeSubspace_φ_invariant`,
    `IsProperInascreen.linearIndependent_φ_transversalVec_φ_rad`,
    `IsProperInascreen.linearIndependent_tangent_reeb`.
  - Dimension proposition:
    `IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank_of_point`,
    `IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank`.
  - --: `inducedAlmostComplex`, `inducedTransversalForm`,
    `mfderiv_inducedAlmostComplex_add_inducedTransversalForm`, `inducedAlmostComplex_rad`,
    `inducedTransversalForm_rad`, `inducedAlmostComplex_apply_apply`,
    `inducedTransversalForm_inducedAlmostComplex`.
  - : `IsInvariant`, `not_map_tangentSubspace_φ_le`, `inducedTransversalForm_ne_zero`,
    `IsProperInascreen.inducedTransversalForm_ne_zero`,
    `not_isInvariant_of_notMem_tangentSubspace`, `IsProperInascreen.not_isInvariant`.
  - ,  and incompatibility proposition:
    `inducedMetric_inducedAlmostComplex`, `inducedMetric_inducedAlmostComplex_skew_defect`,
    `IsProperInascreen.not_inducedMetric_compatible_and_not_skew_at`,
    `IsProperInascreen.not_inducedMetric_compatible_and_not_skew`.
  -  and : `tildeMetric`, `tildeMetric_symm`,
    `tildeMetric_inducedAlmostComplex`, `tildeMetric_apply_rad_eq_zero`,
    `tildeMetric_apply_inducedAlmostComplex_rad_eq_zero`, `not_nondegenerate_tildeMetric`,
    `IsProperInascreen.exists_degenerateAlmostHermitian`.

## Formalization Notes

* In `arXiv:2404.00037v1`, the proof of Proposition `(2)` invokes `2 a b ≠ 1` from
  Theorem , Case `(1)`. Even at `2 a b = 1`, `φ N` and `φ ξ` remain linearly
  independent unconditionally via Jin's characterization.
-/

public section

noncomputable section

open Bundle ContactGeometry FiberBundle Filter Function Manifold Module PseudoRiemannian
  Set TauCeti TauCeti.AlmostContactStructure TauCeti.Manifold Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2404_00037

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E H_M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℝ E' H_M'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I' ∞ M']
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]

/-! ### 1. Properties of Proper Inascreen Hypersurfaces and Dimension Bounds -/

/-- The `φ`-screen-adaptation witness of an inascreen lightlike hypersurface. -/
theorem IsInascreen.isScreenPhiAdapted {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hIna : IsInascreen S L) :
    IsScreenPhiAdapted S L :=
  ((isInascreen_iff S L).mp hIna).1

/-- Pointwise nonvanishing of `reebScreenVec` on an inascreen lightlike hypersurface. -/
theorem IsInascreen.reebScreenVec_ne_zero {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hIna : IsInascreen S L) (x : M) :
    reebScreenVec S L x ≠ 0 :=
  ((isInascreen_iff S L).mp hIna).2 x

/-- Every proper inascreen lightlike hypersurface is inascreen. -/
theorem IsProperInascreen.isInascreen {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    IsInascreen S L :=
  ((isProperInascreen_iff S L).mp hP).1

/-- Nowhere-tangency of `S.ξ` on a proper inascreen lightlike hypersurface. -/
theorem IsProperInascreen.notMem_tangentSubspace {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    S.ξ (L.immersion x) ∉ L.tangentSubspace x :=
  ((isProperInascreen_iff S L).mp hP).2 x

/-- Whenever `reebScreenVec S L x ≠ 0`, `φ(TM⊥)` and `φ(tr(TM))` meet trivially at `x : M`
(without assuming `2 * reebAB S L x ≠ 1`). -/
theorem disjoint_map_normalSubspace_φ_map_transversalSubspace_φ_of_reebScreenVec_ne_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (hW : reebScreenVec S L x ≠ 0) :
    Disjoint ((L.normalSubspace x).map (S.φ (L.immersion x)))
      ((L.transversalSubspace x).map (S.φ (L.immersion x))) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hspan_ξ : (L.normalSubspace x).map (S.φ (L.immersion x)) = ℝ ∙ S.φ (L.immersion x) ξ := by
    rw [L.normalSubspace_def, (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
      Submodule.map_span, Set.image_singleton]
  have hspan_N : (L.transversalSubspace x).map (S.φ (L.immersion x)) =
      ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ) := by
    rw [L.transversalSubspace_def,
      (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
      ← L.transversalVec_def x ξ, Submodule.map_span, Set.image_singleton]
  have hφξ0 : S.φ (L.immersion x) ξ ≠ 0 :=
    (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null hξ0
      ((L.isLightlikeHyperplane x).apply_self_eq_zero_of_mem_orthogonal hξ')
  rw [hspan_ξ, hspan_N, Submodule.disjoint_def]
  intro w hw₁ hw₂
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hw₂
  by_cases hc₁ : c₁ = 0
  · rw [hc₁, zero_smul]
  · exfalso
    have hφξ_in : S.φ (L.immersion x) ξ ∈
        ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ) := by
      have hsm : c₁⁻¹ • (c₂ • S.φ (L.immersion x) (L.transversalVec x ξ)) =
          S.φ (L.immersion x) ξ := by
        rw [hc₂, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
      rw [← hsm, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφξ_in
    have hφ2 := congrArg (S.φ (L.immersion x)) hc.symm
    simp only [map_smul, S.φ_apply_φ, smul_add, smul_neg, smul_smul] at hφ2
    let r₀ : ℝ := c * S.η (L.immersion x) (L.transversalVec x ξ) - S.η (L.immersion x) ξ
    have hcomb : r₀ • S.ξ (L.immersion x) =
        (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ := by
      dsimp only [r₀]
      calc
        (c * S.η (L.immersion x) (L.transversalVec x ξ) - S.η (L.immersion x) ξ) •
            S.ξ (L.immersion x) =
          (-(c • L.transversalVec x ξ) +
              (c * S.η (L.immersion x) (L.transversalVec x ξ)) • S.ξ (L.immersion x)) -
            (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) +
            ((-(1 : ℝ)) • ξ + c • L.transversalVec x ξ) := by module
        _ = (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) -
            (-ξ + S.η (L.immersion x) ξ • S.ξ (L.immersion x)) +
            ((-(1 : ℝ)) • ξ + c • L.transversalVec x ξ) := by rw [← hφ2]
        _ = (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ := by abel
    have hr_ne : r₀ ≠ 0 := by
      intro hr0
      have h0 : (-(1 : ℝ)) • ξ + c • L.transversalVec x ξ = 0 := by simpa [hr0] using hcomb.symm
      have heq_nt : (-(1 : ℝ)) • ξ = -(c • L.transversalVec x ξ) := eq_neg_of_add_eq_zero_left h0
      have ht_mem : -(c • L.transversalVec x ξ) ∈ L.transversalSubspace x := by
        rw [L.transversalSubspace_def,
          (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
          ← L.transversalVec_def x ξ]
        exact (ℝ ∙ L.transversalVec x ξ).neg_mem
          (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
      have hdisj := (L.isScreenSubspace x).disjoint_normal_transversal
      rw [← L.normalSubspace_def, ← L.transversalSubspace_def] at hdisj
      have hξ_zero : (-(1 : ℝ)) • ξ = 0 :=
        Submodule.disjoint_def.mp hdisj _ ((L.normalSubspace x).smul_mem _ hξ) (heq_nt ▸ ht_mem)
      exact hξ0 ((smul_eq_zero.mp hξ_zero).resolve_left (by norm_num))
    have hζ_mem : S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x := by
      have hsmul_mem : r₀ • S.ξ (L.immersion x) ∈ L.normalSubspace x ⊔ L.transversalSubspace x := by
        rw [hcomb]
        refine Submodule.add_mem_sup ((L.normalSubspace x).smul_mem _ hξ) ?_
        rw [L.transversalSubspace_def,
          (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
          ← L.transversalVec_def x ξ]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
      have hinv := (L.normalSubspace x ⊔ L.transversalSubspace x).smul_mem r₀⁻¹ hsmul_mem
      rwa [inv_smul_smul₀ hr_ne] at hinv
    exact hW ((reeb_mem_normal_sup_transversal_iff_reebScreenVec_eq_zero S L x).mp hζ_mem)

/-- Whenever `reebScreenVec S L x ≠ 0`, the vectors `φ(N)` and `φ(ξ)` are linearly independent at
`x : M` (valid unconditionally even when `2 * reebAB S L x = 1`). -/
theorem linearIndependent_φ_transversalVec_φ_rad_of_reebScreenVec_ne_zero
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) (hW : reebScreenVec S L x ≠ 0)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    LinearIndependent ℝ ![S.φ (L.immersion x) (L.transversalVec x ξ), S.φ (L.immersion x) ξ] := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hξ' : ξ ∈ (S.metric (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rwa [← L.normalSubspace_def]
  have hφξ0 : S.φ (L.immersion x) ξ ≠ 0 :=
    (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null hξ0
      ((L.isLightlikeHyperplane x).apply_self_eq_zero_of_mem_orthogonal hξ')
  have hN0 : L.transversalVec x ξ ≠ 0 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).lightlikeTransversalVec_ne_zero hξ' hξ0
  have hNN : S.metric (L.immersion x) (L.transversalVec x ξ) (L.transversalVec x ξ) = 0 := by
    rw [L.transversalVec_def]
    exact (L.isScreenSubspace x).apply_self_lightlikeTransversalVec hξ' hξ0
  have hφN0 : S.φ (L.immersion x) (L.transversalVec x ξ) ≠ 0 :=
    (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null hN0 hNN
  have hdisj := disjoint_map_normalSubspace_φ_map_transversalSubspace_φ_of_reebScreenVec_ne_zero
    S L x hW
  rw [L.normalSubspace_def, (L.isLightlikeHyperplane x).orthogonal_eq_span_singleton hξ' hξ0,
    L.transversalSubspace_def, (L.isScreenSubspace x).lightlikeTransversalSubspace_eq_span hξ' hξ0,
    ← L.transversalVec_def x ξ, Submodule.map_span, Submodule.map_span,
    Set.image_singleton, Set.image_singleton] at hdisj
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hc₀_mem : c 0 • S.φ (L.immersion x) (L.transversalVec x ξ) ∈
      (ℝ ∙ S.φ (L.immersion x) ξ) ⊓ (ℝ ∙ S.φ (L.immersion x) (L.transversalVec x ξ)) := by
    refine ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have hneg : c 0 • S.φ (L.immersion x) (L.transversalVec x ξ) =
        (-c 1) • S.φ (L.immersion x) ξ := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hc
    rw [hneg]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hdisj.eq_bot, Submodule.mem_bot] at hc₀_mem
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc₀_mem).resolve_right hφN0
  rw [hc0, zero_smul, zero_add] at hc
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hφξ0
  fin_cases i <;> [exact hc0; exact hc1]

/-- On any inascreen lightlike hypersurface, `φ(TM⊥)` and `φ(tr(TM))` meet trivially at every
point `x : M`. -/
theorem IsInascreen.disjoint_map_normalSubspace_φ_map_transversalSubspace_φ
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hIna : IsInascreen S L) (x : M) :
    Disjoint ((L.normalSubspace x).map (S.φ (L.immersion x)))
      ((L.transversalSubspace x).map (S.φ (L.immersion x))) :=
  disjoint_map_normalSubspace_φ_map_transversalSubspace_φ_of_reebScreenVec_ne_zero
    S L x (hIna.reebScreenVec_ne_zero x)

/-- On any inascreen lightlike hypersurface, `φ(N)` and `φ(ξ)` are linearly independent at every
point `x : M`. -/
theorem IsInascreen.linearIndependent_φ_transversalVec_φ_rad
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hIna : IsInascreen S L) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    LinearIndependent ℝ ![S.φ (L.immersion x) (L.transversalVec x ξ), S.φ (L.immersion x) ξ] :=
  linearIndependent_φ_transversalVec_φ_rad_of_reebScreenVec_ne_zero
    S L x (hIna.reebScreenVec_ne_zero x) hξ hξ0

/-- On a proper inascreen lightlike hypersurface, `D'` is never `φ`-invariant at any point
`x : M`. -/
theorem IsProperInascreen.not_dPrimeSubspace_φ_invariant
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    ¬ ((dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x) := by
  intro hInv
  rcases (dPrimeSubspace_φ_invariant_iff hP.isInascreen.isScreenPhiAdapted x).mp hInv with
      ⟨_, ht0⟩ | hW0
  · exact (reeb_notMem_tangentSubspace_iff_reebTransversalVec_ne_zero S L x).mp
      (hP.notMem_tangentSubspace x) ht0
  · exact hP.isInascreen.reebScreenVec_ne_zero x hW0

/-- On a nonempty proper inascreen lightlike hypersurface, `D'` is not everywhere `φ`-invariant. -/
theorem IsProperInascreen.not_forall_dPrimeSubspace_φ_invariant [Nonempty M]
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    ¬ (∀ x : M, (dPrimeSubspace S L x).map (S.φ (L.immersion x)) ≤ dPrimeSubspace S L x) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact fun h ↦ hP.not_dPrimeSubspace_φ_invariant x (h x)

/-- On a proper inascreen lightlike hypersurface, `φ(TM⊥)` and `φ(tr(TM))` meet trivially at every
point `x : M`. -/
theorem IsProperInascreen.disjoint_map_normalSubspace_φ_map_transversalSubspace_φ
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    Disjoint ((L.normalSubspace x).map (S.φ (L.immersion x)))
      ((L.transversalSubspace x).map (S.φ (L.immersion x))) :=
  hP.isInascreen.disjoint_map_normalSubspace_φ_map_transversalSubspace_φ x

/-- On a proper inascreen lightlike hypersurface, `φ(N)` and `φ(ξ)` are linearly independent at
every point `x : M`. -/
theorem IsProperInascreen.linearIndependent_φ_transversalVec_φ_rad
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M)
    {ξ : TangentSpace I' (L.immersion x)} (hξ : ξ ∈ L.normalSubspace x) (hξ0 : ξ ≠ 0) :
    LinearIndependent ℝ ![S.φ (L.immersion x) (L.transversalVec x ξ), S.φ (L.immersion x) ξ] :=
  hP.isInascreen.linearIndependent_φ_transversalVec_φ_rad x hξ hξ0

/-- Whenever `S.ξ (L.immersion x) ∉ L.tangentSubspace x`, `S.ξ (L.immersion x)` is linearly
independent with any nonzero vector `X ∈ L.tangentSubspace x`. -/
theorem linearIndependent_tangent_reeb_of_notMem
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M)
    (hnt : S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    {X : TangentSpace I' (L.immersion x)} (hX : X ∈ L.tangentSubspace x) (hX0 : X ≠ 0) :
    LinearIndependent ℝ ![X, S.ξ (L.immersion x)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hc1 : c 1 = 0 := by
    by_contra hc1_ne
    apply hnt
    have hsm : c 1 • S.ξ (L.immersion x) = (-c 0) • X := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc
    have hζ_eq : S.ξ (L.immersion x) = ((c 1)⁻¹ * (-c 0)) • X := by
      calc
        S.ξ (L.immersion x) = (c 1)⁻¹ • (c 1 • S.ξ (L.immersion x)) := by
          rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
        _ = ((c 1)⁻¹ * (-c 0)) • X := by rw [hsm, smul_smul]
    rw [hζ_eq]
    exact (L.tangentSubspace x).smul_mem _ hX
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hX0
  fin_cases i <;> [exact hc0; exact hc1]

/-- On a proper inascreen lightlike hypersurface, `ζ` is linearly independent with every nonzero
tangent vector `X ∈ L.tangentSubspace x`. -/
theorem IsProperInascreen.linearIndependent_tangent_reeb
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M)
    {X : TangentSpace I' (L.immersion x)} (hX : X ∈ L.tangentSubspace x) (hX0 : X ≠ 0) :
    LinearIndependent ℝ ![X, S.ξ (L.immersion x)] :=
  linearIndependent_tangent_reeb_of_notMem S L x (hP.notMem_tangentSubspace x) hX hX0

/-- On a proper inascreen lightlike hypersurface, for any nonzero `u : TangentSpace I x`,
`mfderiv I I' L.immersion x u` and `S.ξ (L.immersion x)` are linearly independent. -/
theorem IsProperInascreen.linearIndependent_mfderiv_reeb
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M)
    {u : TangentSpace I x} (hu0 : u ≠ 0) :
    LinearIndependent ℝ ![mfderiv I I' L.immersion x u, S.ξ (L.immersion x)] :=
  hP.linearIndependent_tangent_reeb x (by rw [L.tangentSubspace_def]; exact ⟨u, rfl⟩)
    fun h0 ↦ hu0 (L.injective_mfderiv x (h0.trans (map_zero _).symm))

/-- On a proper inascreen lightlike hypersurface, if `c₁ • X + c₂ • ζ = 0` with
`X ∈ L.tangentSubspace x`, then `c₂ = 0`, and if `X ≠ 0` then also `c₁ = 0`. -/
theorem IsProperInascreen.eq_zero_of_smul_add_smul_reeb_eq_zero
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M)
    {X : TangentSpace I' (L.immersion x)} (hX : X ∈ L.tangentSubspace x) {c₁ c₂ : ℝ}
    (hc : c₁ • X + c₂ • S.ξ (L.immersion x) = 0) : c₂ = 0 ∧ (X ≠ 0 → c₁ = 0) := by
  by_cases hX0 : X = 0
  · subst hX0
    rw [smul_zero, zero_add] at hc
    exact ⟨(smul_eq_zero.mp hc).resolve_right (S.toAlmostContact _).ξ_ne_zero, fun h ↦ absurd rfl h⟩
  · have hli := hP.linearIndependent_tangent_reeb x hX hX0
    have hfun := Fintype.linearIndependent_iff.mp hli ![c₁, c₂]
      (by simpa [Fin.sum_univ_two] using hc)
    exact ⟨hfun 1, fun _ ↦ hfun 0⟩

/-- On a proper inascreen lightlike hypersurface, `L.ambientScreenSubspace x` has dimension at
least `2` at every point `x : M`. -/
theorem IsProperInascreen.two_le_finrank_ambientScreenSubspace
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    2 ≤ Module.finrank ℝ (L.ambientScreenSubspace x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hle : phiRadTransSubspace S L x ≤ L.ambientScreenSubspace x :=
    phiRadTransSubspace_le_ambientScreenSubspace hP.isInascreen.isScreenPhiAdapted x
  have hdim_rad : Module.finrank ℝ (phiRadTransSubspace S L x) = 2 := by
    rw [phiRadTransSubspace_def]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      ((L.normalSubspace x).map (S.φ (L.immersion x)))
      ((L.transversalSubspace x).map (S.φ (L.immersion x)))
    rw [(hP.disjoint_map_normalSubspace_φ_map_transversalSubspace_φ x).eq_bot, finrank_bot,
      add_zero, finrank_map_normalSubspace_φ S L x, finrank_map_transversalSubspace_φ S L x] at hsup
    exact hsup
  rw [← hdim_rad]
  exact Submodule.finrank_mono hle

/-- Any proper inascreen lightlike hypersurface having a point `x : M` satisfies
`4 ≤ Module.finrank ℝ E` (`dim M ≥ 4`) and `5 ≤ Module.finrank ℝ E'` (`dim M' ≥ 5`). -/
theorem IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank_of_point
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    4 ≤ Module.finrank ℝ E ∧ 5 ≤ Module.finrank ℝ E' := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have h2 := hP.two_le_finrank_ambientScreenSubspace x
  have hcodim : Module.finrank ℝ (L.ambientScreenSubspace x) + 2 =
      Module.finrank ℝ (TangentSpace I' (L.immersion x)) :=
    (L.isScreenSubspace x).finrank_add_two
  have eM' := (trivializationAt E' (TangentSpace I') (L.immersion x)).continuousLinearEquivAt ℝ
    (L.immersion x) (mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x))
  have hdimE' : Module.finrank ℝ (TangentSpace I' (L.immersion x)) = Module.finrank ℝ E' :=
    eM'.toLinearEquiv.finrank_eq
  have h4E' : 4 ≤ Module.finrank ℝ E' := by omega
  have : Nonempty M' := ⟨L.immersion x⟩
  have hodd := S.odd_finrank
  have h5E' : 5 ≤ Module.finrank ℝ E' := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have h4E : 4 ≤ Module.finrank ℝ E := by
    have h1 := L.codim_one
    omega
  exact ⟨h4E, h5E'⟩

/-- Any nonempty proper inascreen lightlike hypersurface satisfies `4 ≤ Module.finrank ℝ E`
(`dim M ≥ 4`) and `5 ≤ Module.finrank ℝ E'` (`dim M' ≥ 5`). -/
theorem IsProperInascreen.four_le_finrank_and_five_le_ambient_finrank [Nonempty M]
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    4 ≤ Module.finrank ℝ E ∧ 5 ≤ Module.finrank ℝ E' := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact hP.four_le_finrank_and_five_le_ambient_finrank_of_point x

/-! ### 2. Induced Almost Complex Structure `φ`, Transversal `1`-Form `ω`, and  -/

private lemma finiteDimensional_of_point
    (S : PseudoAlmostContactMetricStructure I' M')
    (L : LightlikeHypersurface I I' S.metric M) (x : M) : FiniteDimensional ℝ E := by
  by_contra hinf
  have h0 : Module.finrank ℝ E = 0 := Module.finrank_of_not_finite hinf
  have hdimE' : 1 = Module.finrank ℝ E' := by rw [← L.codim_one, h0, zero_add]
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have eM' := (trivializationAt E' (TangentSpace I') (L.immersion x)).continuousLinearEquivAt ℝ
    (L.immersion x) (mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x))
  have h1 : Module.finrank ℝ (L.tangentSubspace x) + 1 = Module.finrank ℝ E' := by
    rw [← eM'.toLinearEquiv.finrank_eq]
    exact (L.isLightlikeHyperplane x).finrank_add_one
  have hge : 1 ≤ Module.finrank ℝ (L.tangentSubspace x) :=
    (L.isLightlikeHyperplane x).one_le_finrank
  omega

section InducedStructure

variable (S : PseudoAlmostContactMetricStructure I' M')
  (L : LightlikeHypersurface I I' S.metric M)

private def tangentAddReebLinearMap (x : M) :
    (TangentSpace I x × ℝ) →ₗ[ℝ] TangentSpace I' (L.immersion x) where
  toFun p := mfderiv I I' L.immersion x p.1 + p.2 • S.ξ (L.immersion x)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' r p := by
    change mfderiv I I' L.immersion x (r • p.1) + (r • p.2) • S.ξ (L.immersion x) =
      r • (mfderiv I I' L.immersion x p.1 + p.2 • S.ξ (L.immersion x))
    rw [map_smul, smul_add, smul_eq_mul, mul_smul]

private lemma tangentAddReebLinearMap_bijective (x : M)
    (hnt : S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    Function.Bijective (tangentAddReebLinearMap S L x) := by
  have := finiteDimensional_of_point S L x
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have hinj : Function.Injective (tangentAddReebLinearMap S L x) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hut
    change mfderiv I I' L.immersion x u + t • S.ξ (L.immersion x) = 0 at hut
    have ht0 : t = 0 := by
      by_contra htn
      apply hnt
      rw [L.tangentSubspace_def]
      refine ⟨(-t⁻¹) • u, ?_⟩
      have hts : t • S.ξ (L.immersion x) = -(mfderiv I I' L.immersion x u) :=
        eq_neg_of_add_eq_zero_right hut
      calc
        mfderiv I I' L.immersion x ((-t⁻¹) • u) = t⁻¹ • -(mfderiv I I' L.immersion x u) := by
          rw [map_smul, neg_smul, smul_neg]
        _ = t⁻¹ • (t • S.ξ (L.immersion x)) := by rw [← hts]
        _ = S.ξ (L.immersion x) := inv_smul_smul₀ htn _
    subst ht0
    rw [zero_smul, add_zero] at hut
    have hu0 : u = 0 := L.injective_mfderiv x (hut.trans (map_zero _).symm)
    simp [hu0]
  have hdim_eq : Module.finrank ℝ (TangentSpace I x × ℝ) =
      Module.finrank ℝ (TangentSpace I' (L.immersion x)) := by
    have eM := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
    have eM' := (trivializationAt E' (TangentSpace I') (L.immersion x)).continuousLinearEquivAt ℝ
      (L.immersion x) (mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x))
    rw [Module.finrank_prod, Module.finrank_self, eM.toLinearEquiv.finrank_eq,
      eM'.toLinearEquiv.finrank_eq, L.codim_one]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

/-- Fiberwise linear isomorphism `(T_x M × ℝ) ≃ₗ[ℝ] T_{ι(x)} M'`, sending `(u, t)` to
`dι_x(u) + t • ζ_{ι(x)}`, when `S.ξ (L.immersion x) ∉ L.tangentSubspace x`. -/
private def tangentAddReebLinearEquiv (x : M)
    (hnt : S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    (TangentSpace I x × ℝ) ≃ₗ[ℝ] TangentSpace I' (L.immersion x) :=
  LinearEquiv.ofBijective (tangentAddReebLinearMap S L x)
    (tangentAddReebLinearMap_bijective S L x hnt)

private lemma tangentAddReebLinearEquiv_apply (x : M)
    (hnt : S.ξ (L.immersion x) ∉ L.tangentSubspace x) (u : TangentSpace I x) (t : ℝ) :
    tangentAddReebLinearEquiv S L x hnt (u, t) =
      mfderiv I I' L.immersion x u + t • S.ξ (L.immersion x) :=
  LinearEquiv.ofBijective_apply _ _

private def inducedPhiCLM
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y :=
  let _ : FiniteDimensional ℝ E := finiteDimensional_of_point S L y
  let _ : FiniteDimensional ℝ (TangentSpace I y) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ((tangentAddReebLinearEquiv S L y (hnt y)).symm
        (S.φ (L.immersion y) (mfderiv I I' L.immersion y u))).1
      map_add' := fun u v ↦ by simp only [map_add, Prod.fst_add]
      map_smul' := fun r u ↦ by simp only [map_smul, RingHom.id_apply]; rfl }

private lemma inducedPhiCLM_apply
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (y : M) (u : TangentSpace I y) :
    inducedPhiCLM S L hnt y u =
      ((tangentAddReebLinearEquiv S L y (hnt y)).symm
        (S.φ (L.immersion y) (mfderiv I I' L.immersion y u))).1 :=
  rfl

private def inducedOmegaCLM
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  let _ : FiniteDimensional ℝ E := finiteDimensional_of_point S L y
  let _ : FiniteDimensional ℝ (TangentSpace I y) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ((tangentAddReebLinearEquiv S L y (hnt y)).symm
        (S.φ (L.immersion y) (mfderiv I I' L.immersion y u))).2
      map_add' := fun u v ↦ by simp only [map_add, Prod.snd_add]
      map_smul' := fun r u ↦ by simp only [map_smul, RingHom.id_apply]; rfl }

private lemma inducedOmegaCLM_apply
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (y : M) (u : TangentSpace I y) :
    inducedOmegaCLM S L hnt y u =
      ((tangentAddReebLinearEquiv S L y (hnt y)).symm
        (S.φ (L.immersion y) (mfderiv I I' L.immersion y u))).2 :=
  rfl

private lemma contMDiff_φ_and_ω_at
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x₀ : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
          (inducedPhiCLM S L hnt y)) x₀ ∧
      ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (inducedOmegaCLM S L hnt y)) x₀ := by
  have : FiniteDimensional ℝ E := finiteDimensional_of_point S L x₀
  have : CompleteSpace (E × ℝ) := FiniteDimensional.completeSpace ℝ (E × ℝ)
  let eM := trivializationAt E (TangentSpace I) x₀
  let eM' := trivializationAt E' (TangentSpace I') (L.immersion x₀)
  let a : M → E →L[ℝ] E' := inTangentCoordinates I I' id L.immersion (mfderiv I I' L.immersion) x₀
  let ζ_coord : M → E' := fun y ↦ (eM' ⟨L.immersion y, S.ξ (L.immersion y)⟩).2
  let Φ : M → (E × ℝ) →L[ℝ] E' := fun y ↦
    (a y).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ζ_coord y)).comp (ContinuousLinearMap.snd ℝ E ℝ)
  have ha_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ a x₀ :=
    (L.contMDiff_immersion x₀).mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hζ_sec : ContMDiff I I'.tangent ∞
      (fun y : M ↦ (⟨L.immersion y, S.ξ (L.immersion y)⟩ : TangentBundle I' M')) :=
    S.contMDiff_ξ.comp L.contMDiff_immersion
  have hζ_smooth : ContMDiffAt I 𝓘(ℝ, E') ∞ ζ_coord x₀ :=
    (contMDiffAt_totalSpace_iff.mp (hζ_sec x₀)).2
  have hsmul_smooth : ContMDiffAt I 𝓘(ℝ, ℝ →L[ℝ] E') ∞
      (fun y ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (ζ_coord y)) x₀ :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E'
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp_contMDiffAt hζ_smooth
  have hΦ_smooth : ContMDiffAt I 𝓘(ℝ, (E × ℝ) →L[ℝ] E') ∞ Φ x₀ :=
    (ha_smooth.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E ℝ))).add
      (hsmul_smooth.clm_comp (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E ℝ)))
  have hx₀M : x₀ ∈ eM.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hx₀M' : L.immersion x₀ ∈ eM'.baseSet :=
    mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x₀)
  have hΦ_eq : ∀ {y : M} (hyM : y ∈ eM.baseSet) (hyM' : L.immersion y ∈ eM'.baseSet)
      (p : E × ℝ),
      Φ y p = eM'.continuousLinearEquivAt ℝ (L.immersion y) hyM'
        (tangentAddReebLinearEquiv S L y (hnt y)
          ((eM.continuousLinearEquivAt ℝ y hyM).symm p.1, p.2)) := by
    intro y hyM hyM' ⟨u, t⟩
    dsimp only [Φ, a, ζ_coord, inTangentCoordinates, id_eq]
    rw [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inCoordinates_eq hyM hyM',
      tangentAddReebLinearEquiv_apply, map_add, map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    simp only [Trivialization.continuousLinearEquivAt_apply]
    rfl
  let E_x₀ : (E × ℝ) ≃L[ℝ] TangentSpace I x₀ × ℝ :=
    (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let eqv_x₀ := (tangentAddReebLinearEquiv S L x₀ (hnt x₀)).toContinuousLinearEquiv
  have hΦ_x₀ : Φ x₀ =
      (eM'.continuousLinearEquivAt ℝ (L.immersion x₀) hx₀M' :
        TangentSpace I' (L.immersion x₀) →L[ℝ] E').comp
        (eqv_x₀.toContinuousLinearMap.comp (E_x₀ : (E × ℝ) →L[ℝ] TangentSpace I x₀ × ℝ)) := by
    exact ContinuousLinearMap.ext fun p ↦ hΦ_eq hx₀M hx₀M' p
  have hinv_x₀ : (Φ x₀).IsInvertible := by
    rw [hΦ_x₀]
    exact ⟨E_x₀.trans
      (eqv_x₀.trans (eM'.continuousLinearEquivAt ℝ (L.immersion x₀) hx₀M')), rfl⟩
  have hΦ_inv_smooth : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] (E × ℝ)) ∞ (fun y ↦ (Φ y).inverse) x₀ :=
    (hinv_x₀.contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞)).comp_contMDiffAt hΦ_smooth
  let φ'_coord : M → E' →L[ℝ] E' := fun y ↦
    ContinuousLinearMap.inCoordinates E' (TangentSpace I') E' (TangentSpace I')
      (L.immersion x₀) (L.immersion y) (L.immersion x₀) (L.immersion y) (S.φCLM (L.immersion y))
  have hφ'_smooth : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E') ∞ φ'_coord x₀ :=
    ((contMDiffAt_hom_bundle _).mp (S.contMDiff_φ (L.immersion x₀))).2.comp x₀
      (L.contMDiff_immersion x₀)
  have hcomp_smooth : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (E × ℝ)) ∞
      (fun y ↦ (Φ y).inverse.comp ((φ'_coord y).comp (a y))) x₀ :=
    hΦ_inv_smooth.clm_comp (hφ'_smooth.clm_comp ha_smooth)
  have hΦ_inv_eq : ∀ {y : M} (hyM : y ∈ eM.baseSet) (hyM' : L.immersion y ∈ eM'.baseSet)
      (w : TangentSpace I' (L.immersion y)),
      (Φ y).inverse (eM'.continuousLinearEquivAt ℝ (L.immersion y) hyM' w) =
        (eM.continuousLinearEquivAt ℝ y hyM
          ((tangentAddReebLinearEquiv S L y (hnt y)).symm w).1,
          ((tangentAddReebLinearEquiv S L y (hnt y)).symm w).2) := by
    intro y hyM hyM' w
    let e_M := eM.continuousLinearEquivAt ℝ y hyM
    let e_M' := eM'.continuousLinearEquivAt ℝ (L.immersion y) hyM'
    let E_y : (E × ℝ) ≃L[ℝ] TangentSpace I y × ℝ :=
      e_M.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    let Ψ_equiv : (E × ℝ) ≃L[ℝ] E' :=
      E_y.trans ((tangentAddReebLinearEquiv S L y (hnt y)).toContinuousLinearEquiv.trans e_M')
    have hΦy : Φ y = (Ψ_equiv : (E × ℝ) →L[ℝ] E') :=
      ContinuousLinearMap.ext fun p ↦ hΦ_eq hyM hyM' p
    rw [hΦy, ContinuousLinearMap.inverse_equiv]
    change Ψ_equiv.symm (e_M' w) =
      (e_M ((tangentAddReebLinearEquiv S L y (hnt y)).symm w).1,
        ((tangentAddReebLinearEquiv S L y (hnt y)).symm w).2)
    rw [ContinuousLinearEquiv.symm_apply_eq]
    dsimp only [Ψ_equiv, E_y, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      LinearEquiv.coe_toContinuousLinearEquiv']
    rw [e_M.symm_apply_apply, Prod.mk.eta, LinearEquiv.apply_symm_apply]
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ eM.baseSet ∧ L.immersion y ∈ eM'.baseSet :=
    Filter.Eventually.and (eM.open_baseSet.mem_nhds hx₀M)
      (L.contMDiff_immersion.continuous.continuousAt.preimage_mem_nhds
        (eM'.open_baseSet.mem_nhds hx₀M'))
  refine ⟨?_, ?_⟩
  · rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hfst' : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun y ↦ (ContinuousLinearMap.fst ℝ E ℝ).comp
          ((Φ y).inverse.comp ((φ'_coord y).comp (a y)))) x₀ :=
      (contMDiffAt_const (c := ContinuousLinearMap.fst ℝ E ℝ)).clm_comp hcomp_smooth
    refine hfst'.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y ⟨hyM, hyM'⟩
    ext u
    rw [ContinuousLinearMap.inCoordinates_eq hyM hyM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    dsimp only [φ'_coord, a, inTangentCoordinates, id_eq]
    rw [ContinuousLinearMap.inCoordinates_eq hyM hyM',
      ContinuousLinearMap.inCoordinates_eq hyM' hyM']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      inducedPhiCLM_apply, S.φCLM_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have hs := hΦ_inv_eq hyM hyM' (S.φ (L.immersion y)
      (mfderiv I I' L.immersion y ((eM.continuousLinearEquivAt ℝ y hyM).symm u)))
    exact (congrArg Prod.fst hs).symm
  · rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hsnd' : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun y ↦ (ContinuousLinearMap.snd ℝ E ℝ).comp
          ((Φ y).inverse.comp ((φ'_coord y).comp (a y)))) x₀ :=
      (contMDiffAt_const (c := ContinuousLinearMap.snd ℝ E ℝ)).clm_comp hcomp_smooth
    refine hsnd'.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y ⟨hyM, hyM'⟩
    ext u
    have hyR : y ∈ (trivializationAt ℝ (fun _ : M ↦ ℝ) x₀).baseSet := by simp
    rw [ContinuousLinearMap.inCoordinates_eq hyM hyR,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd']
    dsimp only [φ'_coord, a, inTangentCoordinates, id_eq]
    rw [ContinuousLinearMap.inCoordinates_eq hyM hyM',
      ContinuousLinearMap.inCoordinates_eq hyM' hyM']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      inducedOmegaCLM_apply, S.φCLM_apply]
    rw [ContinuousLinearEquiv.symm_apply_apply, Trivialization.continuousLinearEquivAt_apply]
    have hs := hΦ_inv_eq hyM hyM' (S.φ (L.immersion y)
      (mfderiv I I' L.immersion y ((eM.continuousLinearEquivAt ℝ y hyM).symm u)))
    exact (congrArg Prod.snd hs).symm

/-- The smooth **induced almost complex structure** `φ` on a lightlike hypersurface `L` for which
`S.ξ` is nowhere tangent to `L`. -/
def inducedAlmostComplex
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    TauCeti.SmoothAlmostComplexStructure I M where
  toEndomorphism := ⟨inducedPhiCLM S L hnt, fun x₀ ↦ (contMDiff_φ_and_ω_at S L hnt x₀).1⟩
  square_neg x := by
    ext u
    let eqv := tangentAddReebLinearEquiv S L x (hnt x)
    let df := mfderiv I I' L.immersion x
    let p₁ := eqv.symm (S.φ (L.immersion x) (df u))
    have hbg34_1 : df p₁.1 + p₁.2 • S.ξ (L.immersion x) = S.φ (L.immersion x) (df u) := by
      rw [← tangentAddReebLinearEquiv_apply S L x (hnt x)]
      exact eqv.apply_symm_apply _
    let p₂ := eqv.symm (S.φ (L.immersion x) (df p₁.1))
    have hbg34_2 : df p₂.1 + p₂.2 • S.ξ (L.immersion x) = S.φ (L.immersion x) (df p₁.1) := by
      rw [← tangentAddReebLinearEquiv_apply S L x (hnt x)]
      exact eqv.apply_symm_apply _
    have hφ2 := congrArg (S.φ (L.immersion x)) hbg34_1
    rw [map_add, map_smul, S.φ_ξ, smul_zero, add_zero, ← hbg34_2, S.φ_apply_φ] at hφ2
    have hdiff : eqv (p₂.1 + u, p₂.2 - S.η (L.immersion x) (df u)) = 0 := by
      rw [tangentAddReebLinearEquiv_apply, map_add, sub_smul]
      have h1 : df p₂.1 + p₂.2 • S.ξ (L.immersion x) -
          (-df u + S.η (L.immersion x) (df u) • S.ξ (L.immersion x)) = 0 := sub_eq_zero.mpr hφ2
      calc
        df p₂.1 + df u + (p₂.2 • S.ξ (L.immersion x) -
            S.η (L.immersion x) (df u) • S.ξ (L.immersion x)) =
          df p₂.1 + p₂.2 • S.ξ (L.immersion x) -
            (-df u + S.η (L.immersion x) (df u) • S.ξ (L.immersion x)) := by abel
        _ = 0 := h1
    have hp0 := eqv.injective (hdiff.trans (map_zero eqv).symm)
    have hfst : p₂.1 + u = 0 := congrArg Prod.fst hp0
    change inducedPhiCLM S L hnt x (inducedPhiCLM S L hnt x u) = -u
    rw [inducedPhiCLM_apply, inducedPhiCLM_apply]
    exact eq_neg_of_add_eq_zero_left hfst

/-- The smooth **transversal 1-form** `ω` on `L` when `S.ξ` is nowhere tangent to `L`, packaged as
a smooth section of the cotangent bundle `T*M`. -/
def inducedTransversalForm
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    ContMDiffSection I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) :=
  ⟨inducedOmegaCLM S L hnt, fun x₀ ↦ (contMDiff_φ_and_ω_at S L hnt x₀).2⟩

/-- Smooth differential `1`-form view (`TauCeti.SmoothForm`) of `inducedTransversalForm`. -/
def inducedTransversalOneForm
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm (inducedTransversalForm S L hnt)

/-- Smooth pullback of the ambient contact `1`-form `η` to `L`, packaged as a smooth section of
`T*M`. -/
def inducedContactForm :
    ContMDiffSection I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) :=
  ⟨fun x ↦ (S.ηCLM (L.immersion x)).comp (mfderiv I I' L.immersion x), by
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let a : M → E →L[ℝ] E' := inTangentCoordinates I I' id L.immersion (mfderiv I I' L.immersion) x₀
    let η'_coord : M → E' →L[ℝ] ℝ := fun y ↦
      ContinuousLinearMap.inCoordinates E' (TangentSpace I') ℝ (Trivial M' ℝ)
        (L.immersion x₀) (L.immersion y) (L.immersion x₀) (L.immersion y)
        (S.ηCLM (L.immersion y))
    have ha : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ a x₀ :=
      (L.contMDiff_immersion x₀).mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
    have hη' : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] ℝ) ∞ η'_coord x₀ :=
      ((contMDiffAt_hom_bundle _).mp (S.contMDiff_ηCLM (L.immersion x₀))).2.comp x₀
        (L.contMDiff_immersion x₀)
    refine (hη'.clm_comp ha).congr_of_eventuallyEq ?_
    let eM := trivializationAt E (TangentSpace I) x₀
    let eM' := trivializationAt E' (TangentSpace I') (L.immersion x₀)
    have hx₀M : x₀ ∈ eM.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hx₀M' : L.immersion x₀ ∈ eM'.baseSet :=
      mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x₀)
    filter_upwards [eM.open_baseSet.mem_nhds hx₀M,
      L.contMDiff_immersion.continuous.continuousAt.preimage_mem_nhds
        (eM'.open_baseSet.mem_nhds hx₀M')] with y hyM hyM'
    ext u
    dsimp only [η'_coord, a, inTangentCoordinates, id_eq]
    have hyR : y ∈ (trivializationAt ℝ (fun _ : M ↦ ℝ) x₀).baseSet := by simp
    have hfyR : L.immersion y ∈ (trivializationAt ℝ (Trivial M' ℝ) (L.immersion x₀)).baseSet := by
      simp
    rw [ContinuousLinearMap.inCoordinates_eq hyM hyR,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inCoordinates_eq hyM' hfyR,
      ContinuousLinearMap.inCoordinates_eq hyM hyM']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_apply, Trivialization.continuousLinearEquivAt_apply,
      Trivialization.continuousLinearEquivAt_apply]
    rfl⟩

/-- Smooth differential `1`-form view (`TauCeti.SmoothForm`) of `inducedContactForm`. -/
def inducedContactOneForm : TauCeti.SmoothForm I M ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm (inducedContactForm S L)

@[simp, grind =]
theorem inducedContactForm_apply (x : M) (u : TangentSpace I x) :
    inducedContactForm S L x u = S.η (L.immersion x) (mfderiv I I' L.immersion x u) :=
  S.ηCLM_apply (L.immersion x) (mfderiv I I' L.immersion x u)

/-- Tangential-and-Reeb decomposition of the ambient endomorphism `φ̄` along `L`:
`dι_x(φ_x u) + ω_x(u) • ζ = φ̄(dι_x u)`. -/
theorem mfderiv_inducedAlmostComplex_add_inducedTransversalForm
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u : TangentSpace I x) :
    mfderiv I I' L.immersion x (inducedAlmostComplex S L hnt x u) +
        inducedTransversalForm S L hnt x u • S.ξ (L.immersion x) =
      S.φ (L.immersion x) (mfderiv I I' L.immersion x u) := by
  change mfderiv I I' L.immersion x (inducedPhiCLM S L hnt x u) +
      inducedOmegaCLM S L hnt x u • S.ξ (L.immersion x) =
    S.φ (L.immersion x) (mfderiv I I' L.immersion x u)
  rw [inducedPhiCLM_apply, inducedOmegaCLM_apply,
    ← tangentAddReebLinearEquiv_apply S L x (hnt x)]
  exact (tangentAddReebLinearEquiv S L x (hnt x)).apply_symm_apply _

/-- Uniqueness of the decomposition of `φ̄(dι_x u)` into tangential and `ζ` components. -/
theorem eq_inducedAlmostComplex_and_inducedTransversalForm_of_eq
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) {u v : TangentSpace I x} {r : ℝ}
    (hv : mfderiv I I' L.immersion x v + r • S.ξ (L.immersion x) =
      S.φ (L.immersion x) (mfderiv I I' L.immersion x u)) :
    v = inducedAlmostComplex S L hnt x u ∧ r = inducedTransversalForm S L hnt x u := by
  have heq : tangentAddReebLinearEquiv S L x (hnt x) (v, r) =
      tangentAddReebLinearEquiv S L x (hnt x)
        (inducedAlmostComplex S L hnt x u, inducedTransversalForm S L hnt x u) := by
    rw [tangentAddReebLinearEquiv_apply, tangentAddReebLinearEquiv_apply]
    exact hv.trans (mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x u).symm
  have hp := (tangentAddReebLinearEquiv S L x (hnt x)).injective heq
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- For any intrinsic radical vector `u ∈ L.radicalSubspace x`, `dι(φ u) = φ̄(dι u)` and
`ω(u) = 0`. -/
theorem inducedAlmostComplex_rad_and_inducedTransversalForm_rad
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) {u : TangentSpace I x} (hu : u ∈ L.radicalSubspace x) :
    mfderiv I I' L.immersion x (inducedAlmostComplex S L hnt x u) =
        S.φ (L.immersion x) (mfderiv I I' L.immersion x u) ∧
      inducedTransversalForm S L hnt x u = 0 := by
  have hrad_mem : mfderiv I I' L.immersion x u ∈ L.normalSubspace x := by
    rw [← L.map_radicalSubspace x]
    exact Submodule.mem_map_of_mem hu
  have hφu_mem : S.φ (L.immersion x) (mfderiv I I' L.immersion x u) ∈ L.tangentSubspace x :=
    map_normalSubspace_φ_le_tangentSubspace S L x (Submodule.mem_map_of_mem hrad_mem)
  rw [L.tangentSubspace_def] at hφu_mem
  obtain ⟨v, hv⟩ := hφu_mem
  have hv' : mfderiv I I' L.immersion x v = S.φ (L.immersion x) (mfderiv I I' L.immersion x u) :=
    hv
  have huniq := eq_inducedAlmostComplex_and_inducedTransversalForm_of_eq S L hnt x
    (v := v) (r := 0) (by rw [zero_smul, add_zero]; exact hv')
  refine ⟨?_, huniq.2.symm⟩
  rw [← huniq.1]
  exact hv'

/-- On any intrinsic radical vector `u ∈ L.radicalSubspace x`, `dι(φ u) = φ̄(dι u)`. -/
theorem inducedAlmostComplex_rad
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) {u : TangentSpace I x} (hu : u ∈ L.radicalSubspace x) :
    mfderiv I I' L.immersion x (inducedAlmostComplex S L hnt x u) =
      S.φ (L.immersion x) (mfderiv I I' L.immersion x u) :=
  (inducedAlmostComplex_rad_and_inducedTransversalForm_rad S L hnt x hu).1

/-- The transversal 1-form `ω` vanishes on every intrinsic radical vector
`u ∈ L.radicalSubspace x`. -/
theorem inducedTransversalForm_rad
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) {u : TangentSpace I x} (hu : u ∈ L.radicalSubspace x) :
    inducedTransversalForm S L hnt x u = 0 :=
  (inducedAlmostComplex_rad_and_inducedTransversalForm_rad S L hnt x hu).2

/-- Almost-complex square identity `φ² u = -u` for every tangent vector `u`. -/
theorem inducedAlmostComplex_apply_apply
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u : TangentSpace I x) :
    inducedAlmostComplex S L hnt x (inducedAlmostComplex S L hnt x u) = -u :=
  (inducedAlmostComplex S L hnt).apply_apply x u

/-- Pullback relation `ω(φ u) = η(dι u)` for every tangent vector `u`. -/
@[simp, grind =]
theorem inducedTransversalForm_inducedAlmostComplex
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u : TangentSpace I x) :
    inducedTransversalForm S L hnt x (inducedAlmostComplex S L hnt x u) =
      inducedContactForm S L x u := by
  have hφ2 := congrArg (S.φ (L.immersion x))
    (mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x u)
  rw [map_add, map_smul, S.φ_ξ, smul_zero, add_zero, S.φ_apply_φ] at hφ2
  have hdiff : mfderiv I I' L.immersion x (-u) +
      S.η (L.immersion x) (mfderiv I I' L.immersion x u) • S.ξ (L.immersion x) =
      S.φ (L.immersion x) (mfderiv I I' L.immersion x (inducedAlmostComplex S L hnt x u)) := by
    rw [map_neg, hφ2]
  have huniq := eq_inducedAlmostComplex_and_inducedTransversalForm_of_eq S L hnt x hdiff
  simpa using huniq.2.symm

/-- A lightlike hypersurface `L` with `S.ξ` nowhere tangent is **invariant** if the transversal
1-form `ω` vanishes identically on `M`. -/
def IsInvariant (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) : Prop :=
  ∀ x : M, inducedTransversalForm S L hnt x = 0

/-- Explicit unfolding of `IsInvariant`. -/
theorem isInvariant_def (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    IsInvariant S L hnt ↔ ∀ x : M, inducedTransversalForm S L hnt x = 0 := Iff.rfl

@[simp, grind =]
theorem isInvariant_iff (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    IsInvariant S L hnt ↔ ∀ x : M, inducedTransversalForm S L hnt x = 0 := Iff.rfl

/-- Unconditional geometric non-invariance: at every point `x : M` of any lightlike hypersurface
`L`, `(L.tangentSubspace x).map (S.φ (L.immersion x))` is never contained in
`L.tangentSubspace x`. -/
theorem not_map_tangentSubspace_φ_le (x : M) :
    ¬ ((L.tangentSubspace x).map (S.φ (L.immersion x)) ≤ L.tangentSubspace x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  intro hsub
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hφξ_rad : S.φ (L.immersion x) ξ ∈ L.normalSubspace x := by
    rw [L.normalSubspace_def, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    change S.metric (L.immersion x) y (S.φ (L.immersion x) ξ) = 0
    rw [S.metric_φ_right]
    exact neg_eq_zero.mpr (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ'
      (S.φ (L.immersion x) y) (hsub (Submodule.mem_map_of_mem hy)))
  have hφξ0 : S.φ (L.immersion x) ξ ≠ 0 :=
    (S.isPseudoMetric (L.immersion x)).φ_ne_zero_of_null hξ0
      ((L.isLightlikeHyperplane x).apply_self_eq_zero_of_mem_orthogonal hξ')
  have hξ : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  have hzero : S.φ (L.immersion x) ξ = 0 :=
    Submodule.disjoint_def.mp (disjoint_map_normalSubspace_φ_normalSubspace S L x) _
      (Submodule.mem_map_of_mem hξ) hφξ_rad
  exact hφξ0 hzero

/-- Whenever `S.ξ` is nowhere tangent to `L`, the transversal 1-form `ω` is nowhere vanishing
(`inducedTransversalForm S L hnt x ≠ 0` at every `x : M`). -/
theorem inducedTransversalForm_ne_zero
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x : M) :
    inducedTransversalForm S L hnt x ≠ 0 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  intro hωx
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ_mem : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  rw [← L.map_radicalSubspace x] at hξ_mem
  obtain ⟨u, _, rfl⟩ := Submodule.mem_map.mp hξ_mem
  have hω0 : inducedTransversalForm S L hnt x (inducedAlmostComplex S L hnt x u) = 0 := by
    rw [hωx]; rfl
  rw [inducedTransversalForm_inducedAlmostComplex, inducedContactForm_apply] at hω0
  exact hnt x ((reeb_mem_tangentSubspace_iff_η_eq_zero S L x
    (by rwa [L.normalSubspace_def]) hξ0).mpr hω0)

/-- On a proper inascreen lightlike hypersurface, the transversal 1-form `ω_x` is nonzero at every
point `x : M` without requiring `[Nonempty M]`. -/
theorem IsProperInascreen.inducedTransversalForm_ne_zero
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    inducedTransversalForm S L hP.notMem_tangentSubspace x ≠ 0 :=
  Papers.arxiv_2404_00037.inducedTransversalForm_ne_zero S L hP.notMem_tangentSubspace x

/-- Whenever `M` is nonempty and `S.ξ` is nowhere tangent to `L`, `L` cannot be invariant
(`ω ≠ 0`). -/
theorem not_isInvariant_of_notMem_tangentSubspace [Nonempty M]
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    ¬ IsInvariant S L hnt := fun hInv ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact inducedTransversalForm_ne_zero S L hnt x (hInv x)

/-- No nonempty proper inascreen lightlike hypersurface of a semi-Riemannian almost contact metric
manifold is invariant. -/
theorem IsProperInascreen.not_isInvariant [Nonempty M]
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    ¬ IsInvariant S L hP.notMem_tangentSubspace :=
  not_isInvariant_of_notMem_tangentSubspace S L hP.notMem_tangentSubspace

/-! ### 3. Metric Identities and `tildeMetric` -/

/-- Compatibility defect of the induced degenerate metric `g` with `φ`:
`g(φ u, φ v) = g(u, v) - η(dι u) η(dι v) + ω(u) ω(v)`. -/
theorem inducedMetric_inducedAlmostComplex
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u v : TangentSpace I x) :
    L.inducedMetric x (inducedAlmostComplex S L hnt x u)
        (inducedAlmostComplex S L hnt x v) =
      L.inducedMetric x u v -
        inducedContactForm S L x u * inducedContactForm S L x v +
        inducedTransversalForm S L hnt x u * inducedTransversalForm S L hnt x v := by
  let df := mfderiv I I' L.immersion x
  let φu := df (inducedAlmostComplex S L hnt x u)
  let φv := df (inducedAlmostComplex S L hnt x v)
  have hφu_eq : S.φ (L.immersion x) (df u) =
      φu + inducedTransversalForm S L hnt x u • S.ξ (L.immersion x) :=
    (mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x u).symm
  have hφv_eq : S.φ (L.immersion x) (df v) =
      φv + inducedTransversalForm S L hnt x v • S.ξ (L.immersion x) :=
    (mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x v).symm
  have hη_φu : S.η (L.immersion x) φu = -inducedTransversalForm S L hnt x u := by
    have h0 := congrArg (S.η (L.immersion x)) hφu_eq
    rw [S.η_φ, map_add, map_smul, smul_eq_mul, S.η_ξ, mul_one] at h0
    linarith
  have hη_φv : S.η (L.immersion x) φv = -inducedTransversalForm S L hnt x v := by
    have h0 := congrArg (S.η (L.immersion x)) hφv_eq
    rw [S.η_φ, map_add, map_smul, smul_eq_mul, S.η_ξ, mul_one] at h0
    linarith
  have hLHS := congrArg₂ (fun a b ↦ S.metric (L.immersion x) a b) hφu_eq hφv_eq
  rw [S.metric_φ_φ'] at hLHS
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    S.metric_apply_ξ, S.metric_ξ_apply, S.η_ξ, hη_φu, hη_φv] at hLHS
  simp only [LightlikeHypersurface.inducedMetric_apply, inducedContactForm_apply]
  change S.metric (L.immersion x) φu φv = _
  linarith

/-- Skew-symmetry defect of `φ` with respect to the induced degenerate metric `g`:
`g(φ u, v) + ω(u) η(dι v) = -g(u, φ v) - ω(v) η(dι u)`. -/
theorem inducedMetric_inducedAlmostComplex_skew_defect
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u v : TangentSpace I x) :
    L.inducedMetric x (inducedAlmostComplex S L hnt x u) v +
        inducedTransversalForm S L hnt x u * inducedContactForm S L x v =
      -L.inducedMetric x u (inducedAlmostComplex S L hnt x v) -
        inducedTransversalForm S L hnt x v * inducedContactForm S L x u := by
  let df := mfderiv I I' L.immersion x
  have hskew := S.metric_φ_left (L.immersion x) (df u) (df v)
  rw [← mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x u,
    ← mfderiv_inducedAlmostComplex_add_inducedTransversalForm S L hnt x v] at hskew
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.metric_apply_ξ] at hskew
  simp only [LightlikeHypersurface.inducedMetric_apply, inducedContactForm_apply]
  linarith

/-- On a proper inascreen lightlike hypersurface, at every point `x : M`, neither is `φ_x` an
isometry of `g_x` nor is `φ_x` skew-symmetric with respect to `g_x`. -/
theorem IsProperInascreen.not_inducedMetric_compatible_and_not_skew_at
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) (x : M) :
    (¬ ∀ u v, L.inducedMetric x (inducedAlmostComplex S L hP.notMem_tangentSubspace x u)
        (inducedAlmostComplex S L hP.notMem_tangentSubspace x v) = L.inducedMetric x u v) ∧
      (¬ ∀ u v, L.inducedMetric x (inducedAlmostComplex S L hP.notMem_tangentSubspace x u) v =
        -L.inducedMetric x u (inducedAlmostComplex S L hP.notMem_tangentSubspace x v)) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ_mem : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  rw [← L.map_radicalSubspace x] at hξ_mem
  obtain ⟨u, hu_rad, hu_eq⟩ := Submodule.mem_map.mp hξ_mem
  have hη_ne : S.η (L.immersion x) (mfderiv I I' L.immersion x u) ≠ 0 := by
    have hu_eq' : mfderiv I I' L.immersion x u = ξ := hu_eq
    rw [hu_eq']
    exact fun h0 ↦ hP.notMem_tangentSubspace x ((reeb_mem_tangentSubspace_iff_η_eq_zero S L x
      (by rwa [L.normalSubspace_def]) hξ0).mpr h0)
  have hω_u0 : inducedTransversalForm S L hP.notMem_tangentSubspace x u = 0 :=
    inducedTransversalForm_rad S L hP.notMem_tangentSubspace x hu_rad
  refine ⟨fun hcompat ↦ ?_, fun hskew ↦ ?_⟩
  · have h0 := inducedMetric_inducedAlmostComplex S L hP.notMem_tangentSubspace x u u
    rw [hcompat u u, hω_u0, mul_zero, add_zero] at h0
    have hmul : inducedContactForm S L x u * inducedContactForm S L x u = 0 := by linarith
    rw [mul_self_eq_zero, inducedContactForm_apply] at hmul
    exact hη_ne hmul
  · have h1 := inducedMetric_inducedAlmostComplex_skew_defect S L hP.notMem_tangentSubspace x
      (inducedAlmostComplex S L hP.notMem_tangentSubspace x u) u
    rw [hskew (inducedAlmostComplex S L hP.notMem_tangentSubspace x u) u] at h1
    have h2 : inducedTransversalForm S L hP.notMem_tangentSubspace x
          (inducedAlmostComplex S L hP.notMem_tangentSubspace x u) *
        inducedContactForm S L x u =
        -(inducedTransversalForm S L hP.notMem_tangentSubspace x u *
          inducedContactForm S L x
            (inducedAlmostComplex S L hP.notMem_tangentSubspace x u)) := by
      linarith
    rw [inducedTransversalForm_inducedAlmostComplex, hω_u0, zero_mul, neg_zero,
      inducedContactForm_apply, mul_self_eq_zero] at h2
    exact hη_ne h2

/-- On a nonempty proper inascreen lightlike hypersurface, neither does `(g, φ)` satisfy
`g(φ u, φ v) = g(u, v)` globally nor is `φ` skew-symmetric with respect to `g`. -/
theorem IsProperInascreen.not_inducedMetric_compatible_and_not_skew [Nonempty M]
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    (¬ ∀ x u v, L.inducedMetric x (inducedAlmostComplex S L hP.notMem_tangentSubspace x u)
        (inducedAlmostComplex S L hP.notMem_tangentSubspace x v) = L.inducedMetric x u v) ∧
      (¬ ∀ x u v, L.inducedMetric x (inducedAlmostComplex S L hP.notMem_tangentSubspace x u) v =
        -L.inducedMetric x u (inducedAlmostComplex S L hP.notMem_tangentSubspace x v)) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx := hP.not_inducedMetric_compatible_and_not_skew_at x
  exact ⟨fun h ↦ hx.1 (h x), fun h ↦ hx.2 (h x)⟩

private theorem contMDiff_tensorSquare
    (α : ContMDiffSection I (E →L[ℝ] ℝ) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ((α x).smulRight (α x))) := by
  intro x
  have hα : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α y))
      x := α.contMDiff x
  rw [contMDiffAt_section_iff] at hα ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have hp := ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contMDiffAt
    hα).clm_apply hα
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext u w
  have hyc : y ∈ (chartAt H_M x).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hyc]

/-- The smooth modified bilinear form `tildeMetric = g + ω ⊗ ω` on `L` when `S.ξ` is nowhere
tangent to `L`. -/
def tildeMetric
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) :
    ContMDiffSection I (E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  ⟨fun x ↦ L.inducedMetric x + (inducedTransversalForm S L hnt x).smulRight
      (inducedTransversalForm S L hnt x),
    L.inducedMetric.contMDiff.add_section (contMDiff_tensorSquare (inducedTransversalForm S L hnt))⟩

/-- Defining section formula for `tildeMetric`. -/
theorem tildeMetric_def
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x : M) :
    tildeMetric S L hnt x =
      L.inducedMetric x + (inducedTransversalForm S L hnt x).smulRight
        (inducedTransversalForm S L hnt x) := by
  rfl

@[simp, grind =]
theorem tildeMetric_apply
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u v : TangentSpace I x) :
    tildeMetric S L hnt x u v =
      L.inducedMetric x u v +
        inducedTransversalForm S L hnt x u * inducedTransversalForm S L hnt x v := by
  simp only [tildeMetric_def, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul]

/-- `tildeMetric` is symmetric on every tangent fibre. -/
theorem tildeMetric_symm
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x : M) :
    (tildeMetric S L hnt x).toBilinForm.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  change tildeMetric S L hnt x u v = tildeMetric S L hnt x v u
  have hsymm : L.inducedMetric x u v = L.inducedMetric x v u := (L.isSymm_inducedMetric x).eq u v
  rw [tildeMetric_apply, tildeMetric_apply, hsymm,
    mul_comm (inducedTransversalForm S L hnt x u)]

/-- Exact `φ`-invariance `tildeMetric(φ u, φ v) = tildeMetric(u, v)` on every tangent fibre. -/
theorem tildeMetric_inducedAlmostComplex
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u v : TangentSpace I x) :
    tildeMetric S L hnt x (inducedAlmostComplex S L hnt x u)
        (inducedAlmostComplex S L hnt x v) =
      tildeMetric S L hnt x u v := by
  rw [tildeMetric_apply, tildeMetric_apply, inducedMetric_inducedAlmostComplex S L hnt x u v,
    inducedTransversalForm_inducedAlmostComplex, inducedTransversalForm_inducedAlmostComplex]
  ring

/-- `tildeMetric` annihilates every vector in the radical `L.radicalSubspace x` (`g̃(u, ξ) = 0`). -/
theorem tildeMetric_apply_rad_eq_zero
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u : TangentSpace I x) {v : TangentSpace I x} (hv : v ∈ L.radicalSubspace x) :
    tildeMetric S L hnt x u v = 0 := by
  rw [tildeMetric_apply, inducedTransversalForm_rad S L hnt x hv, mul_zero, add_zero]
  rw [L.radicalSubspace_eq_ker_inducedMetric, LinearMap.mem_ker] at hv
  have huv : (L.inducedMetric x).toBilinForm u v = 0 := by
    rw [(L.isSymm_inducedMetric x).eq]
    exact congrArg (fun f ↦ f u) hv
  exact huv

/-- `tildeMetric` also annihilates `φ(v)` for every radical vector `v ∈ L.radicalSubspace x`
(`g̃(u, φ ξ) = 0`). -/
theorem tildeMetric_apply_inducedAlmostComplex_rad_eq_zero
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x)
    (x : M) (u : TangentSpace I x) {v : TangentSpace I x} (hv : v ∈ L.radicalSubspace x) :
    tildeMetric S L hnt x u (inducedAlmostComplex S L hnt x v) = 0 := by
  have hu_eq : u = inducedAlmostComplex S L hnt x (-(inducedAlmostComplex S L hnt x u)) := by
    change u =
      (inducedAlmostComplex S L hnt).toEndomorphism x (-(inducedAlmostComplex S L hnt x u))
    rw [map_neg]
    change u = -(inducedAlmostComplex S L hnt x (inducedAlmostComplex S L hnt x u))
    rw [inducedAlmostComplex_apply_apply, neg_neg]
  conv_lhs => rw [hu_eq]
  rw [tildeMetric_inducedAlmostComplex S L hnt x _ v,
    tildeMetric_apply_rad_eq_zero S L hnt x _ hv]

/-- At every point `x : M`, the radical of `tildeMetric S L hnt x` has dimension at least `2`
(containing the linearly independent vectors `ξ` and `φ ξ` inside `T_x M`). -/
theorem two_le_finrank_ker_tildeMetric
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x : M) :
    2 ≤ Module.finrank ℝ (LinearMap.ker (tildeMetric S L hnt x).toBilinForm) := by
  have := finiteDimensional_of_point S L x
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  obtain ⟨ξ, hξ', hξ0⟩ := (L.isLightlikeHyperplane x).exists_ne_zero_mem_orthogonal
  have hξ_mem : ξ ∈ L.normalSubspace x := by rwa [L.normalSubspace_def]
  rw [← L.map_radicalSubspace x] at hξ_mem
  obtain ⟨u, hu_rad, hu_eq⟩ := Submodule.mem_map.mp hξ_mem
  have hu0 : u ≠ 0 := fun h0 ↦ hξ0 (by rw [← hu_eq, h0, map_zero])
  have hu_ker : u ∈ LinearMap.ker (tildeMetric S L hnt x).toBilinForm := by
    ext w
    rw [(tildeMetric_symm S L hnt x).eq]
    exact tildeMetric_apply_rad_eq_zero S L hnt x w hu_rad
  have hφu_ker : inducedAlmostComplex S L hnt x u ∈
      LinearMap.ker (tildeMetric S L hnt x).toBilinForm := by
    ext w
    rw [(tildeMetric_symm S L hnt x).eq]
    exact tildeMetric_apply_inducedAlmostComplex_rad_eq_zero S L hnt x w hu_rad
  let φ_x := (inducedAlmostComplex S L hnt).toEndomorphism x
  have hφ2 : ∀ w, φ_x (φ_x w) = -w := inducedAlmostComplex_apply_apply S L hnt x
  let K := LinearMap.ker (tildeMetric S L hnt x).toBilinForm
  let v : Fin 2 → K := ![⟨u, hu_ker⟩, ⟨φ_x u, hφu_ker⟩]
  have hli : LinearIndependent ℝ ![u, φ_x u] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hcφ := congrArg φ_x hc
    simp only [map_add, map_smul, hφ2, map_zero] at hcφ
    have hlin : c 0 • (c 0 • u + c 1 • φ_x u) - c 1 • (c 0 • φ_x u + c 1 • (-u)) = 0 := by
      rw [hc, hcφ, smul_zero, smul_zero, sub_zero]
    have hzero : (c 0 ^ 2 + c 1 ^ 2) • u = 0 := by
      rw [← hlin]; module
    have hsum0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hzero).resolve_right hu0
    have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    fin_cases i <;> [exact hc0; exact hc1]
  have hliK : LinearIndependent ℝ v := by
    have hcomp : K.subtype ∘ v = ![u, φ_x u] := by ext i; fin_cases i <;> rfl
    exact LinearIndependent.of_comp K.subtype (hcomp ▸ hli)
  simpa using hliK.fintype_card_le_finrank

/-- At every point `x : M`, `tildeMetric S L hnt x` is degenerate (`¬ Nondegenerate`), since its
radical contains both `Rad(T_x M)` and `φ(Rad(T_x M))`. -/
theorem not_nondegenerate_tildeMetric
    (hnt : ∀ x : M, S.ξ (L.immersion x) ∉ L.tangentSubspace x) (x : M) :
    ¬ (tildeMetric S L hnt x).toBilinForm.Nondegenerate := by
  have := finiteDimensional_of_point S L x
  intro hnd
  have h0 : Module.finrank ℝ (LinearMap.ker (tildeMetric S L hnt x).toBilinForm) = 0 := by
    rw [(LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mp hnd, finrank_bot]
  have h2 := two_le_finrank_ker_tildeMetric S L hnt x
  omega

/-- Every proper inascreen lightlike hypersurface admits a smooth pair `(g̃, φ)` consisting of the
induced smooth almost complex structure `φ = inducedAlmostComplex` and the smooth symmetric
`φ`-invariant bilinear form `g̃ = tildeMetric = g + ω ⊗ ω`, which is degenerate along
`Rad(TM) ⊕ φ(Rad(TM))` (radical dimension `≥ 2` at every point). -/
theorem IsProperInascreen.exists_degenerateAlmostHermitian
    {S : PseudoAlmostContactMetricStructure I' M'}
    {L : LightlikeHypersurface I I' S.metric M} (hP : IsProperInascreen S L) :
    ∃ (J : TauCeti.SmoothAlmostComplexStructure I M)
      (gTilde : ContMDiffSection I (E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)),
      (∀ x : M, (gTilde x).toBilinForm.IsSymm) ∧
      (∀ (x : M) (u v : TangentSpace I x), gTilde x (J x u) (J x v) = gTilde x u v) ∧
      (∀ (x : M) (u : TangentSpace I x) {v : TangentSpace I x}, v ∈ L.radicalSubspace x →
        gTilde x u v = 0 ∧ gTilde x u (J x v) = 0) ∧
      (∀ x : M, 2 ≤ Module.finrank ℝ (LinearMap.ker (gTilde x).toBilinForm) ∧
        ¬ (gTilde x).toBilinForm.Nondegenerate) :=
  ⟨inducedAlmostComplex S L hP.notMem_tangentSubspace,
    tildeMetric S L hP.notMem_tangentSubspace,
    tildeMetric_symm S L hP.notMem_tangentSubspace,
    tildeMetric_inducedAlmostComplex S L hP.notMem_tangentSubspace,
    fun x u _ hv ↦
      ⟨tildeMetric_apply_rad_eq_zero S L hP.notMem_tangentSubspace x u hv,
       tildeMetric_apply_inducedAlmostComplex_rad_eq_zero S L hP.notMem_tangentSubspace x u hv⟩,
    fun x ↦
      ⟨two_le_finrank_ker_tildeMetric S L hP.notMem_tangentSubspace x,
       not_nondegenerate_tildeMetric S L hP.notMem_tangentSubspace x⟩⟩

end InducedStructure

end Papers.arxiv_2404_00037

end
