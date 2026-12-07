module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, "Berwald m-Kropina spaces of
   arbitrary signature: Metrizability and Ricci-flatness", arXiv:2407.00094,
   https://arxiv.org/abs/2407.00094, DOI: https://doi.org/10.1063/5.0227285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Geometry.Finsler.BerwaldRicci
public import PaperLib.Geometry.Finsler.MKropinaBerwald
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.ConformalFlatness
import PaperLib.Geometry.PseudoRiemannian.FlatCoordinates
import PaperLib.Geometry.PseudoRiemannian.ParallelRicciFlat
import PaperLib.Geometry.PseudoRiemannian.PpWaveRicci
import PaperLib.Geometry.RobertsonWalker.WarpedProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2407_00094.NullMetrization
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Ricci-Flatness Criteria for $m$-Kropina Spaces

This module provides reusable local geometric criteria for Section 5 of Sjors Heefer,
*Berwald $m$-Kropina spaces of arbitrary signature: Metrizability and Ricci-flatness*
(`arXiv:2407.00094v2`), under standard Lean axioms:

- Signature preservation under positive conformal rescaling (`isLorentzianMetric_rescale_of_pos`);
- Smoothness of `log √| |b|² |` (`contMDiff_log_sqrt_abs_covectorNormSq`);
- Canonical 4D Minkowski bilinear form (`minkowski4Bilin`);
- Smooth pullback of nondegenerate coordinate metric families along global charts
  (`pullbackMetricOfChart`);
- Local Finsler Ricci-flatness criterion for $m$-Kropina metrics built from a Ricci-flat
  pseudo-Riemannian metric and a parallel $1$-form
  (`finslerRicciTensor_eq_zero_of_local_parallel_ricciFlat`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00094

open Bundle CovariantDerivative FiberBundle Filter FinslerGeometry Manifold Module Set
open TopologicalSpace
open TauCeti.Manifold (ContMDiffNondegenerateMetric IsLorentzianMetric isLorentzianMetric_iff
  tangentSpaceOpenEquiv)
open scoped ContDiff Manifold Topology

/-! ### 1. Signature, Minkowski Model, Pullback Metrics, and Local Ricci-Flatness -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
lemma isLorentzianMetric_rescale_of_pos
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hlor : IsLorentzianMetric n g) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfpos : ∀ x, 0 < f x) :
    IsLorentzianMetric n (g.rescale f hf (fun x ↦ (hfpos x).ne')) := by
  refine (isLorentzianMetric_iff n _).mpr fun x ↦ ?_
  let g' := g.rescale f hf (fun y ↦ (hfpos y).ne')
  have heq : (g' x).toBilinForm.toQuadraticMap.Equivalent (g x).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (TangentSpace I x) (Real.sqrt (f x))
          (Real.sqrt_pos.mpr (hfpos x)).ne'
       map_app' v := by
         simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
           g', ContMDiffNondegenerateMetric.rescale_apply]
         change g x (Real.sqrt (f x) • v) (Real.sqrt (f x) • v) = f x * g x v v
         simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
           Real.mul_self_sqrt (hfpos x).le] }⟩
  have hsig : g'.signature x = g.signature x := by
    refine Prod.ext ?_ ?_
    · rw [g'.signature_fst, g.signature_fst]; exact heq.sigPos_eq
    · rw [g'.signature_snd, g.signature_snd]; exact heq.sigNeg_eq
  exact hsig.trans ((isLorentzianMetric_iff n g).mp hlor x)

lemma contMDiff_log_sqrt_abs_covectorNormSq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hν : ∀ x : M, covectorNormSqManifold g b x ≠ 0) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) := by
  have hfun : (fun y ↦ Real.log (Real.sqrt |covectorNormSqManifold g b y|)) =
      (fun t : ℝ ↦ Real.log t / 2) ∘ covectorNormSqManifold g b := by
    ext y; simp only [Function.comp_apply, Real.log_sqrt (abs_nonneg _), Real.log_abs]
  rw [hfun]
  intro x
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log t / 2) (covectorNormSqManifold g b x) :=
    (Real.contDiffAt_log.2 (hν x)).div_const 2
  exact hlog.contMDiffAt.comp x (contMDiff_covectorNormSqManifold g hb x)

/-- The canonical 4D Minkowski bilinear form `∑ i, (if i = 0 then -1 else 1) u_i v_i`. -/
def minkowski4Bilin : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Fin 4 → ℝ) (F' := ℝ)).toLinearMap.comp
      (LinearMap.mk₂ ℝ
        (fun u v : Fin 4 → ℝ ↦ ∑ i : Fin 4, (if i.val = 0 then (-1 : ℝ) else 1) * u i * v i)
        (fun u₁ u₂ v ↦ by
          simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
        (fun r u v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring)
        (fun u v₁ v₂ ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
        (fun r u v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring)))

lemma minkowski4Bilin_apply (u v : Fin 4 → ℝ) :
    minkowski4Bilin u v =
      ∑ i : Fin 4, (if i.val = 0 then (-1 : ℝ) else 1) * u i * v i := by
  rfl

lemma minkowski4Bilin_isSymm : minkowski4Bilin.toBilinForm.IsSymm := ⟨fun u v ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, minkowski4Bilin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring⟩

lemma minkowski4Bilin_nondegenerate : minkowski4Bilin.toBilinForm.Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · ext i
    have h1 := hu (Pi.single i 1)
    fin_cases i
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
  · ext i
    have h1 := hv (Pi.single i 1)
    fin_cases i
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1
    · simpa [minkowski4Bilin_apply, Fin.sum_univ_four] using h1

/-- Pull back a smooth symmetric nondegenerate coordinate metric family `K : F → F →L[ℝ] F →L[ℝ] ℝ`
along a global smooth chart `cU : OpenPartialHomeomorph U F` (`cU.source = Set.univ`) on an open
submanifold `U : Opens M`. -/
def pullbackMetricOfChart [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens M} {cU : OpenPartialHomeomorph U F} (hcU_univ : cU.source = Set.univ)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target)
    (K : F → F →L[ℝ] F →L[ℝ] ℝ) (hK_sm : ContDiffOn ℝ ∞ K cU.target)
    (hK_symm : ∀ z ∈ cU.target, (K z).toBilinForm.IsSymm)
    (hK_nd : ∀ z ∈ cU.target, (K z).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := I) (M := U) where
  toContMDiffSection :=
    ⟨fun x ↦ LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := TangentSpace I x)
        (F' := ℝ)).toLinearMap.comp
        (LinearMap.mk₂ ℝ
          (fun u v ↦ K (cU x) (mfderiv I 𝓘(ℝ, F) cU x u) (mfderiv I 𝓘(ℝ, F) cU x v))
          (fun u₁ u₂ v ↦ by
            rw [(mfderiv I 𝓘(ℝ, F) cU x).map_add]
            exact DFunLike.congr_fun ((K (cU x)).map_add _ _) _)
          (fun r u v ↦ by
            rw [(mfderiv I 𝓘(ℝ, F) cU x).map_smul]
            exact DFunLike.congr_fun ((K (cU x)).map_smul _ _) _)
          (fun u v₁ v₂ ↦ by
            rw [(mfderiv I 𝓘(ℝ, F) cU x).map_add]
            exact (K (cU x) (mfderiv I 𝓘(ℝ, F) cU x u : F)).map_add _ _)
          (fun r u v ↦ by
            rw [(mfderiv I 𝓘(ℝ, F) cU x).map_smul]
            exact (K (cU x) (mfderiv I 𝓘(ℝ, F) cU x u : F)).map_smul _ _))), by
      have hcU_md : ContMDiff I 𝓘(ℝ, F) ∞ cU := contMDiffOn_univ.1 (hcU_univ ▸ hcU_src)
      refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
        (TauCeti.Manifold.contMDiff_hom_iff _).2 fun t ht ↦ ?_
      have hts := (hcU_md.contMDiff_tangentMap (m := ∞) le_rfl).comp hs
      have htt := (hcU_md.contMDiff_tangentMap (m := ∞) le_rfl).comp ht
      have hK_md : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ K cU.target :=
        hK_sm.contMDiffOn
      have hKc : ContMDiff I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ (fun x : U ↦ K (cU x)) :=
        fun x ↦ (hK_md.contMDiffAt (cU.open_target.mem_nhds
          (cU.map_source (hcU_univ ▸ Set.mem_univ x)))).comp x (hcU_md x)
      have htr : ContMDiff 𝓘(ℝ, F).tangent (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)) :=
        contMDiff_tangentBundleModelSpaceHomeomorph
      have hts' : ContMDiff I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
          (fun x : U ↦ tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)
            (tangentMap I 𝓘(ℝ, F) cU ⟨x, s x⟩)) :=
        htr.comp hts
      have htt' : ContMDiff I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
          (fun x : U ↦ tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)
            (tangentMap I 𝓘(ℝ, F) cU ⟨x, t x⟩)) :=
        htr.comp htt
      have hs_val : ContMDiff I 𝓘(ℝ, F) ∞
          (fun x : U ↦ (mfderiv I 𝓘(ℝ, F) cU x (s x) : F)) :=
        ((ContinuousLinearMap.snd ℝ F F).contDiff.contMDiff.comp hts').congr fun _ ↦ rfl
      have ht_val : ContMDiff I 𝓘(ℝ, F) ∞
          (fun x : U ↦ (mfderiv I 𝓘(ℝ, F) cU x (t x) : F)) :=
        ((ContinuousLinearMap.snd ℝ F F).contDiff.contMDiff.comp htt').congr fun _ ↦ rfl
      have hval : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : U ↦
          K (cU x) (mfderiv I 𝓘(ℝ, F) cU x (s x)) (mfderiv I 𝓘(ℝ, F) cU x (t x))) :=
        (hKc.clm_apply hs_val).clm_apply ht_val
      intro x
      rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      exact hval x⟩
  symm := fun x ↦ ⟨fun u v ↦ by
    exact (hK_symm (cU x) (cU.map_source (hcU_univ ▸ Set.mem_univ x))).eq _ _⟩
  nondegenerate := fun x ↦ by
    have hinv := isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt
      (hcU_univ ▸ Set.mem_univ x)
    let e : TangentSpace I x ≃ₗ[ℝ] F :=
      LinearEquiv.ofLinearMap (mfderiv I 𝓘(ℝ, F) cU x).toLinearMap
        (mfderiv 𝓘(ℝ, F) I cU.symm (cU x)).toLinearMap
        (LinearMap.ext fun z ↦ DFunLike.congr_fun hinv.2 z)
        (LinearMap.ext fun u ↦ DFunLike.congr_fun hinv.1 u)
    have hnd := hK_nd (cU x) (cU.map_source (hcU_univ ▸ Set.mem_univ x))
    refine ⟨fun u hu ↦ e.injective ((map_zero e).symm ▸ hnd.1 (e u) fun w ↦ ?_),
      fun v hv ↦ e.injective ((map_zero e).symm ▸ hnd.2 (e v) fun u ↦ ?_)⟩
    · have hw := hu (e.symm w)
      change K (cU x) (e u) (e (e.symm w)) = 0 at hw
      rwa [e.apply_symm_apply] at hw
    · have hu' := hv (e.symm u)
      change K (cU x) (e (e.symm u)) (e v) = 0 at hu'
      rwa [e.apply_symm_apply] at hu'

lemma pullbackMetricOfChart_apply [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens M} {cU : OpenPartialHomeomorph U F} (hcU_univ : cU.source = Set.univ)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target)
    (K : F → F →L[ℝ] F →L[ℝ] ℝ) (hK_sm : ContDiffOn ℝ ∞ K cU.target)
    (hK_symm : ∀ z ∈ cU.target, (K z).toBilinForm.IsSymm)
    (hK_nd : ∀ z ∈ cU.target, (K z).toBilinForm.Nondegenerate)
    (x : U) (u v : TangentSpace I x) :
    pullbackMetricOfChart hcU_univ hcU_src hcU_tgt K hK_sm hK_symm hK_nd x u v =
      K (cU x) (mfderiv I 𝓘(ℝ, F) cU x u) (mfderiv I 𝓘(ℝ, F) cU x v) := by
  rfl

lemma pullbackMetricOfChart_coord [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens M} {cU : OpenPartialHomeomorph U F} (hcU_univ : cU.source = Set.univ)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, F) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, F) I ∞ cU.symm cU.target)
    (K : F → F →L[ℝ] F →L[ℝ] ℝ) (hK_sm : ContDiffOn ℝ ∞ K cU.target)
    (hK_symm : ∀ z ∈ cU.target, (K z).toBilinForm.IsSymm)
    (hK_nd : ∀ z ∈ cU.target, (K z).toBilinForm.Nondegenerate)
    {z : F} (hz : z ∈ cU.target) (u v : F) :
    pullbackMetricOfChart hcU_univ hcU_src hcU_tgt K hK_sm hK_symm hK_nd (cU.symm z)
        (mfderiv 𝓘(ℝ, F) I cU.symm z u) (mfderiv 𝓘(ℝ, F) I cU.symm z v) =
      K z u v := by
  have hinv := (isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt
    (hcU_univ ▸ Set.mem_univ (cU.symm z))).2
  have hu : mfderiv I 𝓘(ℝ, F) cU (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z u) = u := by
    have h1 := DFunLike.congr_fun hinv u
    rw [cU.right_inv hz] at h1
    exact h1
  have hv : mfderiv I 𝓘(ℝ, F) cU (cU.symm z) (mfderiv 𝓘(ℝ, F) I cU.symm z v) = v := by
    have h1 := DFunLike.congr_fun hinv v
    rw [cU.right_inv hz] at h1
    exact h1
  rw [pullbackMetricOfChart_apply, hu, hv, cU.right_inv hz]

omit [FiniteDimensional ℝ E] in
/-- Restrict `extChartAt I x₀` to an open neighborhood `U : Opens M` containing `x₀`, and
identify `tangentSpaceOpenEquiv (cU.symm z) (mfderiv ... cU.symm z u)` with the preferred
trivialization inverse
`(trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) u`. -/
private lemma exists_restrictedExtChart [I.Boundaryless]
    (U : Opens M) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ cU : OpenPartialHomeomorph U E,
      ⟨x₀, hx₀⟩ ∈ cU.source ∧
      cU.target = (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (U : Set M) ∧
      (∀ x : U, x ∈ cU.source → cU x = extChartAt I x₀ (x : M)) ∧
      (∀ z ∈ cU.target, (cU.symm z : M) = (extChartAt I x₀).symm z) ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ cU cU.source ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ cU.symm cU.target ∧
      (∀ z ∈ cU.target, ∀ u : E,
        tangentSpaceOpenEquiv (I := I) (cU.symm z) (mfderiv 𝓘(ℝ, E) I cU.symm z u) =
          (trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) u) := by
  classical
  let φ₀ := extChartAt I x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let tgt : Set E := φ₀.target ∩ φ₀.symm ⁻¹' (U : Set M)
  have htgt_open : IsOpen tgt :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) U.isOpen
  let invF : E → U := fun z ↦ if hz : z ∈ tgt then ⟨φ₀.symm z, hz.2⟩ else ⟨x₀, hx₀⟩
  let cU : OpenPartialHomeomorph U E :=
    { toFun := fun x ↦ φ₀ (x : M)
      invFun := invF
      source := {x : U | (x : M) ∈ φ₀.source}
      target := tgt
      map_source' := fun x hx ↦ ⟨φ₀.map_source hx,
        show φ₀.symm (φ₀ (x : M)) ∈ U by rw [φ₀.left_inv hx]; exact x.2⟩
      map_target' := fun z hz ↦ by
        simp only [invF, dite_eq_left hz, Set.mem_ofPred_eq]
        exact φ₀.map_target hz.1
      left_inv' := fun x hx ↦ Subtype.ext <| by
        have hmem : φ₀ (x : M) ∈ tgt :=
          ⟨φ₀.map_source hx, show φ₀.symm (φ₀ (x : M)) ∈ U by rw [φ₀.left_inv hx]; exact x.2⟩
        simp only [invF, dite_eq_left hmem, φ₀.left_inv hx]
      right_inv' := fun z hz ↦ by
        simp only [invF, dite_eq_left hz]
        exact φ₀.right_inv hz.1
      open_source := continuous_subtype_val.isOpen_preimage _ (isOpen_extChartAt_source x₀)
      open_target := htgt_open
      continuousOn_toFun := (continuousOn_extChartAt x₀).comp continuous_subtype_val.continuousOn
        fun _ hx ↦ hx
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hval : Continuous (fun z : tgt ↦ (invF z : M)) := by
          have h1 : Continuous (tgt.domRestrict φ₀.symm) :=
            continuousOn_iff_continuous_domRestrict.1
              ((continuousOn_extChartAt_symm x₀).mono Set.inter_subset_left)
          exact h1.congr fun z ↦ by
            change φ₀.symm z = (invF z : M)
            dsimp only [invF]; rw [dite_eq_left z.2]
        exact hval.subtype_mk (fun z ↦ (invF z).2) }
  have hcU_symm_val : ∀ z ∈ cU.target, (cU.symm z : M) = φ₀.symm z := fun z hz ↦ by
    change (invF z : M) = φ₀.symm z
    dsimp only [invF]; rw [dite_eq_left hz]
  have hcU_src : ContMDiffOn I 𝓘(ℝ, E) ∞ cU cU.source :=
    contMDiffOn_extChartAt.comp contMDiff_subtype_val.contMDiffOn
      fun _ hx ↦ by rw [← extChartAt_source I x₀]; exact hx
  have hcU_tgt : ContMDiffOn 𝓘(ℝ, E) I ∞ cU.symm cU.target := fun z hz ↦ by
    have hsub : ContMDiffAt 𝓘(ℝ, E) I ∞ ((Subtype.val : U → M) ∘ cU.symm) z :=
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (htgt_open.mem_nhds hz) fun w hw ↦ hcU_symm_val w hw)
    exact ((TauCeti.ContMDiffAt.subtypeVal_comp_iff U cU.symm z).1 hsub).contMDiffWithinAt
  refine ⟨cU, mem_extChartAt_source x₀, rfl, fun _ _ ↦ rfl, hcU_symm_val, hcU_src, hcU_tgt,
    fun z hz u ↦ ?_⟩
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I) (J := 𝓘(ℝ, E))
    (f := cU.symm) (x := z) u
  have hev : ((Subtype.val : U → M) ∘ cU.symm) =ᶠ[𝓝 z] φ₀.symm :=
    Filter.eventually_of_mem (htgt_open.mem_nhds hz) fun w hw ↦ hcU_symm_val w hw
  have h2 : (mfderiv 𝓘(ℝ, E) I ((Subtype.val : U → M) ∘ cU.symm) z u : E) =
      (mfderiv 𝓘(ℝ, E) I φ₀.symm z u : E) :=
    congrArg (fun L : E →L[ℝ] E ↦ L u) hev.mfderiv_eq
  have hx : φ₀.symm z ∈ φ₀.source := φ₀.map_target hz.1
  have hinv_inv : mfderiv 𝓘(ℝ, E) I φ₀.symm z = (mfderiv% φ₀ (φ₀.symm z)).inverse := by
    have hφd := (mdifferentiableAt_extChartAt (I := I) (x := x₀) (y := φ₀.symm z)
      (by simpa [φ₀] using hx)).hasMFDerivAt
    have hφsd := ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.hasMFDerivAt
    have hleft_eq : (id : M → M) =ᶠ[𝓝 (φ₀.symm z)] φ₀.symm ∘ φ₀ :=
      Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun y hy ↦
        (φ₀.left_inv hy).symm
    have hφsd' : HasMFDerivAt 𝓘(ℝ, E) I φ₀.symm (φ₀ (φ₀.symm z))
        (mfderiv 𝓘(ℝ, E) I φ₀.symm z) := by
      rw [φ₀.right_inv hz.1]; exact hφsd
    have hL : (mfderiv 𝓘(ℝ, E) I φ₀.symm z).comp (mfderiv% φ₀ (φ₀.symm z)) =
        ContinuousLinearMap.id ℝ (TangentSpace I (φ₀.symm z)) :=
      ((hφsd'.comp (φ₀.symm z) hφd).congr_of_eventuallyEq hleft_eq).mfderiv.symm.trans
        (hasMFDerivAt_id (φ₀.symm z)).mfderiv
    have hright_eq : (id : E → E) =ᶠ[𝓝 z] φ₀ ∘ φ₀.symm :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz.1) fun w hw ↦
        (φ₀.right_inv hw).symm
    have hR : (mfderiv% φ₀ (φ₀.symm z)).comp (mfderiv 𝓘(ℝ, E) I φ₀.symm z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) z) := by
      have hc := ((hφd.comp z hφsd).congr_of_eventuallyEq hright_eq).mfderiv.symm
      rw [φ₀.right_inv hz.1] at hc
      exact hc.trans (hasMFDerivAt_id z).mfderiv
    exact (ContinuousLinearMap.inverse_eq hR hL).symm
  have hx' : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := hx
  have hinv_e := TauCeti.Manifold.inverse_mfderiv_extChartAt (I := I) x₀ hx'
  have hbase : φ₀.symm z ∈ e.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz.1
  have h_eq : (mfderiv 𝓘(ℝ, E) I φ₀.symm z u : E) =
      ((trivializationAt E (TangentSpace I) x₀).symm ((extChartAt I x₀).symm z) u : E) := by
    have heqL : (mfderiv 𝓘(ℝ, E) I φ₀.symm z : E →L[ℝ] E) =
        (e.symmL ℝ (φ₀.symm z) : E →L[ℝ] E) :=
      hinv_inv.trans hinv_e
    have hv := congrArg (fun L : E →L[ℝ] E ↦ L u) heqL
    exact hv.trans (e.symmL_apply hbase u)
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact h1.symm.trans (h2.trans h_eq)

private def chartDcs {U : Opens M} (cU : OpenPartialHomeomorph U E) (z : E) :
    E →L[ℝ] TangentSpace I (cU.symm z) :=
  (mfderiv 𝓘(ℝ, E) I cU.symm z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

private def chartMetricG {U : Opens M} (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    (cU : OpenPartialHomeomorph U E) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap.comp
      (LinearMap.mk₂ ℝ
        (fun u v ↦ gU (cU.symm z) (chartDcs cU z u) (chartDcs cU z v))
        (fun _ _ _ ↦ by simp only [map_add, add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul])
        (fun _ _ _ ↦ by simp only [map_add])
        (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul])))

private lemma chartMetricG_apply {U : Opens M}
    (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    (cU : OpenPartialHomeomorph U E) (z u v : E) :
    chartMetricG gU cU z u v =
      gU (cU.symm z) (chartDcs cU z u) (chartDcs cU z v) :=
  rfl

private lemma chartMetricG_coord {U : Opens M}
    (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    (cU : OpenPartialHomeomorph U E) (z u v : E) :
    gU (cU.symm z) (mfderiv 𝓘(ℝ, E) I cU.symm z u) (mfderiv 𝓘(ℝ, E) I cU.symm z v) =
      chartMetricG gU cU z u v := by
  simp only [chartMetricG_apply, chartDcs, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_symm_apply]

private def chartOneFormB {U : Opens M} (bU : (x : U) → TangentSpace I x →L[ℝ] ℝ)
    (cU : OpenPartialHomeomorph U E) (z : E) : E →L[ℝ] ℝ :=
  (bU (cU.symm z)).comp (chartDcs cU z)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma chartOneFormB_apply {U : Opens M}
    (bU : (x : U) → TangentSpace I x →L[ℝ] ℝ)
    (cU : OpenPartialHomeomorph U E) (z u : E) :
    chartOneFormB bU cU z u = bU (cU.symm z) (chartDcs cU z u) :=
  rfl

/-- Smoothness, symmetry, and nondegeneracy of `chartMetricG gU cU` on `cU.target`. -/
private lemma chartMetricG_smooth_and_nondeg
    {U : Opens M} (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    (cU : OpenPartialHomeomorph U E)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, E) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, E) I ∞ cU.symm cU.target) :
    ContDiffOn ℝ ∞ (chartMetricG gU cU) cU.target ∧
    (∀ z ∈ cU.target,
      (chartMetricG gU cU z).toBilinForm.IsSymm ∧
      (chartMetricG gU cU z).toBilinForm.Nondegenerate) := by
  have hG_sm : ContDiffOn ℝ ∞ (chartMetricG gU cU) cU.target := by
    rw [← contMDiffOn_iff_contDiffOn]; intro z hz
    refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun ξ ↦
      TauCeti.contMDiffWithinAt_clm_apply.mpr fun η ↦ ?_
    have hg_at : ContMDiffWithinAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun w ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          (cU.symm w) (gU (cU.symm w))) cU.target z :=
      (gU.contMDiff (cU.symm z)).comp_contMDiffWithinAt z (hcU_tgt z hz)
    exact (contMDiffWithinAt_totalSpace_iff.mp (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := Bundle.Trivial U ℝ) (b := cU.symm) hg_at
      ((hcU_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl cU.open_target ξ) z hz)
      ((hcU_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl cU.open_target η) z hz))).2
  refine ⟨hG_sm, fun z hz ↦ ⟨⟨fun u v ↦ gU.apply_comm (cU.symm z) _ _⟩, ?_⟩⟩
  have hinv := isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt (cU.map_target hz)
  rw [cU.right_inv hz] at hinv
  let eqv : E ≃ₗ[ℝ] TangentSpace I (cU.symm z) :=
    LinearEquiv.ofLinearMap (chartDcs cU z).toLinearMap
      (mfderiv I 𝓘(ℝ, E) cU (cU.symm z)).toLinearMap
      (LinearMap.ext fun v ↦ DFunLike.congr_fun hinv.1 v)
      (LinearMap.ext fun u ↦ DFunLike.congr_fun hinv.2 u)
  have hcongr : (chartMetricG gU cU z).toBilinForm = (gU (cU.symm z)).toBilinForm.congr eqv.symm :=
    LinearMap.BilinForm.ext fun u v ↦ by
      simp only [LinearMap.BilinForm.congr_apply, ContinuousLinearMap.toBilinForm_apply,
        LinearEquiv.symm_symm]
      rfl
  rw [hcongr]
  exact (gU.nondegenerate (cU.symm z)).congr eqv.symm

/-- Levi-Civita covariant derivative of coordinate vector fields and diagonal metric derivative
identity in `cU`. -/
private lemma chartMetricG_christoffel_and_diag
    {U : Opens M} (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    (cU : OpenPartialHomeomorph U E)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, E) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, E) I ∞ cU.symm cU.target)
    (hG_sm : ContDiffOn ℝ ∞ (chartMetricG gU cU) cU.target)
    (hG_props : ∀ z ∈ cU.target,
      (chartMetricG gU cU z).toBilinForm.IsSymm ∧
      (chartMetricG gU cU z).toBilinForm.Nondegenerate) :
    let X : E → Π y : U, TangentSpace I y :=
      fun u ↦ VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u)
    (∀ u : E, ContMDiffOn I I.tangent ∞ (fun y ↦ (X u y : TangentBundle I U)) cU.source) ∧
    (∀ y ∈ cU.source, ∀ u : E, X u y = mfderiv 𝓘(ℝ, E) I cU.symm (cU y) u) ∧
    (∀ y ∈ cU.source, ∀ w : E, mfderiv I 𝓘(ℝ, E) cU y (X w y) = w) ∧
    (∀ y ∈ cU.source, ∀ u v : E,
      gU.leviCivitaConnection (X v) y (X u y) =
        X (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v) y) ∧
    (∀ z ∈ cU.target, ∀ y u : E,
      fderiv ℝ (fun z' ↦ chartMetricG gU cU z' y y) z u =
        2 * chartMetricG gU cU z y
          (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) z y u)) := by
  let X : E → Π y : U, TangentSpace I y :=
    fun u ↦ VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u)
  have hinv_chart (y : U) (hy : y ∈ cU.source) :
      (mfderiv I 𝓘(ℝ, E) cU y).IsInvertible ∧
        (mfderiv 𝓘(ℝ, E) I cU.symm (cU y)).IsInvertible ∧
        (mfderiv I 𝓘(ℝ, E) cU y).inverse = mfderiv 𝓘(ℝ, E) I cU.symm (cU y) := by
    have h := isInvertible_mfderiv_chart_and_symm hcU_src hcU_tgt hy
    exact ⟨ContinuousLinearMap.IsInvertible.of_inverse h.2 h.1,
      ContinuousLinearMap.IsInvertible.of_inverse h.1 h.2,
      ContinuousLinearMap.inverse_eq h.2 h.1⟩
  have hX_val : ∀ y ∈ cU.source, ∀ u : E, X u y = mfderiv 𝓘(ℝ, E) I cU.symm (cU y) u := fun y hy u ↦
    congrArg (fun L : TangentSpace 𝓘(ℝ, E) (cU y) →L[ℝ] TangentSpace I y ↦ L u)
      (hinv_chart y hy).2.2
  have hV_const (w : E) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun z ↦ (⟨z, w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E ↦ w)).2 contDiff_const
  have hX_smooth : ∀ u : E,
      ContMDiffOn I I.tangent ∞ (fun y ↦ (X u y : TangentBundle I U)) cU.source := fun u y hy ↦
    ((hV_const u (cU y)).mpullback_vectorField_preimage
      (hcU_src.contMDiffAt (cU.open_source.mem_nhds hy))
      (hinv_chart y hy).1 (by simp)).contMDiffWithinAt
  have hX_bracket : ∀ y ∈ cU.source, ∀ u v : E, VectorField.mlieBracket I (X u) (X v) y = 0 := by
    intro y hy u v
    let _ : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) E := IsManifold.of_le (n := ∞) (by simp)
    have hmp := VectorField.mpullback_mlieBracket
      (hV := (hV_const u (cU y)).mdifferentiableAt (by simp))
      (hW := (hV_const v (cU y)).mdifferentiableAt (by simp))
      (hf := hcU_src.contMDiffAt (cU.open_source.mem_nhds hy)) (by simp)
    have hzero : VectorField.mlieBracket 𝓘(ℝ, E) (fun _ : E ↦ u) (fun _ : E ↦ v) = 0 := by
      ext z; exact VectorField.mlieBracket_const_model_space u v z
    change VectorField.mlieBracket I (X u) (X v) y = 0
    rw [← hmp, hzero, VectorField.mpullback_zero]; rfl
  have hG_apply_X : ∀ y ∈ cU.source, ∀ u v : E,
      gU y (X u y) (X v y) = chartMetricG gU cU (cU y) u v := fun y hy u v ↦ by
    have h := chartMetricG_coord gU cU (cU y) u v
    have hpt : ∀ (y₁ y₂ : U), y₁ = y₂ → ∀ (a₁ b₁ : TangentSpace I y₁) (a₂ b₂ : TangentSpace I y₂),
        (a₁ : E) = (a₂ : E) → (b₁ : E) = (b₂ : E) → gU y₁ a₁ b₁ = gU y₂ a₂ b₂ := by
      rintro y₁ _ rfl a₁ b₁ a₂ b₂ rfl rfl; rfl
    exact (hpt y (cU.symm (cU y)) (cU.left_inv hy).symm (X u y) (X v y)
      (mfderiv 𝓘(ℝ, E) I cU.symm (cU y) u) (mfderiv 𝓘(ℝ, E) I cU.symm (cU y) v)
      (congrArg (fun ξ : TangentSpace I y ↦ (ξ : E)) (hX_val y hy u))
      (congrArg (fun ξ : TangentSpace I y ↦ (ξ : E)) (hX_val y hy v))).trans h
  have hmf_X (y : U) (hy : y ∈ cU.source) (w : E) :
      mfderiv I 𝓘(ℝ, E) cU y (X w y) = w := by
    rw [hX_val y hy w]
    have h1 := (hinv_chart y hy).1.self_comp_inverse
    rw [(hinv_chart y hy).2.2] at h1
    exact DFunLike.congr_fun h1 w
  have hderiv_G (y : U) (hy : y ∈ cU.source) (u v w : E) :
      mvfderiv I (fun z ↦ gU z (X u z) (X v z)) y (X w y) =
        fderiv ℝ (chartMetricG gU cU) (cU y) w u v := by
    have hev : (fun z ↦ gU z (X u z) (X v z)) =ᶠ[𝓝 y] fun z ↦ chartMetricG gU cU (cU z) u v :=
      Filter.eventually_of_mem (cU.open_source.mem_nhds hy) fun z hz ↦ hG_apply_X z hz u v
    have hc_d := (hcU_src.contMDiffAt (cU.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hG_d := ((hG_sm.contDiffAt (cU.open_target.mem_nhds (cU.map_source hy))).differentiableAt
      (by simp)).clm_apply (differentiableAt_const u) |>.clm_apply (differentiableAt_const v)
    have hcomp := (hG_d.hasFDerivAt.hasMFDerivAt.comp y hc_d.hasMFDerivAt).congr_of_eventuallyEq hev
    rw [mvfderiv, hcomp.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, tangentSpaceCast]
    change fderiv ℝ (fun z ↦ chartMetricG gU cU z u v) (cU y)
        (mfderiv I 𝓘(ℝ, E) cU y (X w y)) = _
    rw [hmf_X y hy w]
    have hG_d0 := (hG_sm.contDiffAt (cU.open_target.mem_nhds (cU.map_source hy))).differentiableAt
      (by simp)
    rw [TauCeti.fderiv_clm_apply_const_apply (hG_d0.clm_apply (differentiableAt_const u)),
      TauCeti.fderiv_clm_apply_const_apply hG_d0]
  have hcov_X : ∀ y ∈ cU.source, ∀ u v : E,
      gU.leviCivitaConnection (X v) y (X u y) =
        X (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v) y := by
    intro y hy u v
    rw [← sub_eq_zero]
    refine (gU.nondegenerate y).1 _ fun ξ ↦ ?_
    obtain ⟨w₀, rfl⟩ := (hinv_chart y hy).2.1.surjective ξ
    let w₁ : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (cU y) w₀
    have hw₁ : (w₀ : E) = w₁ := (NormedSpace.fromTangentSpace_apply (cU y) w₀).symm
    have hXw : X w₁ y = mfderiv 𝓘(ℝ, E) I cU.symm (cU y) w₀ := by rw [hX_val y hy w₁, ← hw₁]
    rw [← hXw]
    have hXu_d :=
      ((hX_smooth u).contMDiffAt (cU.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hXv_d :=
      ((hX_smooth v).contMDiffAt (cU.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hXw_d :=
      ((hX_smooth w₁).contMDiffAt (cU.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hkos := gU.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
      hXu_d hXv_d hXw_d
    rw [gU.koszul_apply, hderiv_G y hy v w₁ u, hderiv_G y hy w₁ u v, hderiv_G y hy u v w₁,
      hX_bracket y hy u v, hX_bracket y hy u w₁, hX_bracket y hy v w₁] at hkos
    simp only [map_zero, zero_apply, sub_zero, add_zero] at hkos
    have hlow := TauCeti.Manifold.apply_christoffelSecondKind
      (hG_props (cU y) (cU.map_source hy)).2 u v w₁
    rw [TauCeti.Manifold.christoffelFirstKind_apply] at hlow
    have hlin : gU y (gU.leviCivitaConnection (X v) y (X u y) -
          X (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v) y)
          (X w₁ y) =
        gU y (gU.leviCivitaConnection (X v) y (X u y)) (X w₁ y) -
          gU y (X (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v) y)
            (X w₁ y) := by
      simp [map_sub]
    change gU y (gU.leviCivitaConnection (X v) y (X u y) -
        X (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v) y)
        (X w₁ y) = 0
    rw [hlin, hG_apply_X y hy _ w₁, hlow]
    have hsymm_dG : fderiv ℝ (chartMetricG gU cU) (cU y) v w₁ u =
        fderiv ℝ (chartMetricG gU cU) (cU y) v u w₁ :=
      TauCeti.fderiv_apply_apply_comm (c := chartMetricG gU cU)
        (Filter.eventually_of_mem (cU.open_target.mem_nhds (cU.map_source hy))
          fun z hz p q ↦ (hG_props z hz).1.eq p q) v w₁ u
    rw [hsymm_dG] at hkos
    linarith
  refine ⟨hX_smooth, hX_val, hmf_X, hcov_X, fun z hz y u ↦ ?_⟩
  have hG_d := (hG_sm.contDiffAt (cU.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun z' ↦ chartMetricG gU cU z' y y) z u =
      fderiv ℝ (chartMetricG gU cU) z u y y := by
    rw [TauCeti.fderiv_clm_apply_const_apply (hG_d.clm_apply (differentiableAt_const y)),
      TauCeti.fderiv_clm_apply_const_apply hG_d]
  have hlow := TauCeti.Manifold.apply_christoffelSecondKind (hG_props z hz).2 y u y
  rw [TauCeti.Manifold.christoffelFirstKind_apply] at hlow
  have hsymm_dG : fderiv ℝ (chartMetricG gU cU) z y u y =
      fderiv ℝ (chartMetricG gU cU) z y y u :=
    TauCeti.fderiv_apply_apply_comm (c := chartMetricG gU cU)
      (Filter.eventually_of_mem (cU.open_target.mem_nhds hz) fun z' hz' p q ↦
        (hG_props z' hz').1.eq p q) y u y
  have hsymm_G : chartMetricG gU cU z
        (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) z y u) y =
      chartMetricG gU cU z y
        (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) z y u) :=
    (hG_props z hz).1.eq _ _
  rw [h1, ← hsymm_G]
  linarith [hlow, hsymm_dG]

/-- Smoothness and coordinate derivative of a `gU`-parallel `1`-form `bU` in `cU`. -/
private lemma chartOneFormB_parallel_coord_deriv
    {U : Opens M} (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    {bU : (x : U) → TangentSpace I x →L[ℝ] ℝ}
    (hbU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)))
    (hbU_par : ∀ x : U, gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bU x = 0)
    (cU : OpenPartialHomeomorph U E)
    (hcU_src : ContMDiffOn I 𝓘(ℝ, E) ∞ cU cU.source)
    (hcU_tgt : ContMDiffOn 𝓘(ℝ, E) I ∞ cU.symm cU.target)
    (hG_props : ∀ z ∈ cU.target,
      (chartMetricG gU cU z).toBilinForm.IsSymm ∧
      (chartMetricG gU cU z).toBilinForm.Nondegenerate)
    (hX_smooth : ∀ u : E,
      ContMDiffOn I I.tangent ∞
        (fun y ↦ (VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u) y : TangentBundle I U))
        cU.source)
    (hX_val : ∀ y ∈ cU.source, ∀ u : E,
      VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u) y =
        mfderiv 𝓘(ℝ, E) I cU.symm (cU y) u)
    (hmf_X : ∀ y ∈ cU.source, ∀ w : E,
      mfderiv I 𝓘(ℝ, E) cU y (VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ w) y) = w)
    (hcov_X : ∀ y ∈ cU.source, ∀ u v : E,
      gU.leviCivitaConnection (VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ v)) y
          (VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u) y) =
        VectorField.mpullback I 𝓘(ℝ, E) cU
          (fun _ : E ↦ TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) (cU y) u v)
          y) :
    ContDiffOn ℝ ∞ (chartOneFormB bU cU) cU.target ∧
    (∀ z ∈ cU.target, ∀ y u : E,
      fderiv ℝ (fun z' ↦ chartOneFormB bU cU z' y) z u =
        chartOneFormB bU cU z
          (TauCeti.Manifold.christoffelSecondKind (chartMetricG gU cU) z y u)) := by
  let X : E → Π y : U, TangentSpace I y :=
    fun u ↦ VectorField.mpullback I 𝓘(ℝ, E) cU (fun _ : E ↦ u)
  have hB_sm : ContDiffOn ℝ ∞ (chartOneFormB bU cU) cU.target := by
    rw [← contMDiffOn_iff_contDiffOn]; intro z hz
    refine TauCeti.contMDiffWithinAt_clm_apply.mpr fun ξ ↦ ?_
    have hb_at : ContMDiffWithinAt 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun w ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace I y →L[ℝ] ℝ)
          (cU.symm w) (bU (cU.symm w))) cU.target z :=
      (hbU (cU.symm z)).comp_contMDiffWithinAt z (hcU_tgt z hz)
    exact (contMDiffWithinAt_totalSpace_iff.mp (ContMDiffWithinAt.clm_bundle_apply (F₂ := ℝ)
      (E₂ := Bundle.Trivial U ℝ) (b := cU.symm) hb_at
      ((hcU_tgt.contMDiffOn_totalSpaceMk_mfderiv_apply le_rfl cU.open_target ξ) z hz))).2
  have hB_apply_X : ∀ y ∈ cU.source, ∀ u : E,
      bU y (X u y) = chartOneFormB bU cU (cU y) u := fun y hy u ↦ by
    have hpt : ∀ (y₁ y₂ : U), y₁ = y₂ → ∀ (a₁ : TangentSpace I y₁) (a₂ : TangentSpace I y₂),
        (a₁ : E) = (a₂ : E) → bU y₁ a₁ = bU y₂ a₂ := by
      rintro y₁ _ rfl a₁ a₂ rfl; rfl
    have h1 := hpt y (cU.symm (cU y)) (cU.left_inv hy).symm (X u y)
      (mfderiv 𝓘(ℝ, E) I cU.symm (cU y) u)
      (congrArg (fun ξ : TangentSpace I y ↦ (ξ : E)) (hX_val y hy u))
    simpa only [chartOneFormB_apply, chartDcs, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_symm_apply] using h1
  refine ⟨hB_sm, fun z hz y u ↦ ?_⟩
  let yM := cU.symm z
  have hyM : yM ∈ cU.source := cU.map_target hz
  have hcU_yM : cU yM = z := cU.right_inv hz
  have hev : (fun y' ↦ bU y' (X y y')) =ᶠ[𝓝 yM] fun y' ↦ chartOneFormB bU cU (cU y') y :=
    Filter.eventually_of_mem (cU.open_source.mem_nhds hyM) fun y' hy' ↦ hB_apply_X y' hy' y
  have hc_d := (hcU_src.contMDiffAt (cU.open_source.mem_nhds hyM)).mdifferentiableAt (by simp)
  have hB_d : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z' ↦ chartOneFormB bU cU z' y) (cU yM)
      (fderiv ℝ (fun z' ↦ chartOneFormB bU cU z' y) z) := by
    rw [hcU_yM]
    exact (((hB_sm.contDiffAt (cU.open_target.mem_nhds hz)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const y)).hasFDerivAt.hasMFDerivAt
  have hcomp := (hB_d.comp yM hc_d.hasMFDerivAt).congr_of_eventuallyEq hev
  have hmvf : mvfderiv I (fun y' ↦ bU y' (X y y')) yM (X u yM) =
      fderiv ℝ (fun z' ↦ chartOneFormB bU cU z' y) z u := by
    rw [mvfderiv, hcomp.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, tangentSpaceCast]
    change fderiv ℝ (fun z' ↦ chartOneFormB bU cU z' y) z
      (mfderiv I 𝓘(ℝ, E) cU yM (X u yM)) = _
    rw [hmf_X yM hyM u]
  have hXy_d :=
    ((hX_smooth y).contMDiffAt (cU.open_source.mem_nhds hyM)).mdifferentiableAt (by simp)
  have hhom := CovariantDerivative.hom_apply gU.leviCivitaConnection
    (CovariantDerivative.trivial ℝ) ((hbU.mdifferentiable (by simp)) yM) hXy_d (X u yM)
  rw [hbU_par yM, zero_apply, zero_apply, CovariantDerivative.trivial_apply, eq_comm,
    sub_eq_zero] at hhom
  dsimp only [X] at hmvf
  rw [← hmvf, hhom, hcov_X yM hyM u y, hB_apply_X yM hyM _, hcU_yM,
    TauCeti.Manifold.christoffelSecondKind_comm
      (Filter.eventually_of_mem (cU.open_target.mem_nhds hz) fun z' hz' ↦ (hG_props z' hz').1) u y]

/-- Local Ricci-flatness criterion: if around `x₀ ∈ U` a smooth Finsler metric `F` agrees on
`A ∩ π⁻¹(U)` with an `m`-Kropina metric `mKropinaMetric gU bU m` built from a Ricci-flat metric
`gU` and a `gU`-parallel `1`-form `bU` on `U`, then `finslerRicciTensor I F x₀ y₀ = 0` for every
`y₀` in `A_{x₀}`. -/
theorem finslerRicciTensor_eq_zero_of_local_parallel_ricciFlat [T2Space M] [I.Boundaryless]
    {A : Set (TangentBundle I M)} {F : TangentBundle I M → ℝ}
    (hA : IsManifoldFinslerMetric I A F)
    (U : Opens M) {x₀ : M} (hx₀ : x₀ ∈ U)
    (gU : ContMDiffNondegenerateMetric (I := I) (M := U))
    {bU : (x : U) → TangentSpace I x →L[ℝ] ℝ}
    (hbU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y (bU y)))
    (hbU_par : ∀ x : U, gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) bU x = 0)
    (hricU :
      let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
        gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
      ∀ x : U, gU.leviCivitaConnection.ricciTensor x = 0)
    (m : ℝ)
    (hlocal : ∀ p ∈ A, (hp : p.proj ∈ U) →
      gU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd)
          ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ≠ 0 ∧
        0 < bU ⟨p.proj, hp⟩ ((tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd) ∧
        F p = mKropinaMetric gU bU m
          ⟨⟨p.proj, hp⟩, (tangentSpaceOpenEquiv (I := I) ⟨p.proj, hp⟩).symm p.snd⟩) :
    ∀ y₀ : TangentSpace I x₀, (⟨x₀, y₀⟩ : TangentBundle I M) ∈ A →
      ∀ u v : TangentSpace I x₀, finslerRicciTensor I F x₀ y₀ u v = 0 := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let φ₀ := extChartAt I x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let z₀ : E := φ₀ x₀
  obtain ⟨cU, hx₀_cU, hcU_tgt_eq, -, hcU_symm_val, hcU_src, hcU_tgt, hmf_symm_eq⟩ :=
    exists_restrictedExtChart (I := I) U hx₀
  let G := chartMetricG gU cU
  let B := chartOneFormB bU cU
  obtain ⟨hG_sm, hG_props⟩ := chartMetricG_smooth_and_nondeg gU cU hcU_src hcU_tgt
  obtain ⟨hX_smooth, hX_val, hmf_X, hcov_X, hderiv_G_diag⟩ :=
    chartMetricG_christoffel_and_diag gU cU hcU_src hcU_tgt hG_sm hG_props
  obtain ⟨hB_sm, hderiv_B_par⟩ :=
    chartOneFormB_parallel_coord_deriv gU hbU hbU_par cU hcU_src hcU_tgt hG_props
      hX_smooth hX_val hmf_X hcov_X
  have hG_symm : ∀ z ∈ cU.target, (G z).toBilinForm.IsSymm := fun z hz ↦ (hG_props z hz).1
  have hG_nd : ∀ z ∈ cU.target, (G z).toBilinForm.Nondegenerate := fun z hz ↦ (hG_props z hz).2
  let _ : ContMDiffCovariantDerivative gU.leviCivitaConnection ∞ :=
    gU.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  dsimp only at hricU
  have hcoordRicci : ∀ z ∈ cU.target, PseudoRiemannian.coordRicci G z = 0 := fun z hz ↦ by
    have hy : cU.symm z ∈ cU.source := cU.map_target hz
    have h0 := (PseudoRiemannian.ricciTensor_eq_zero_iff_coordRicci_eq_zero_of_chart gU
      gU.isLeviCivitaConnection_leviCivitaConnection hcU_src hcU_tgt
      (G := G) (fun z' _ u v ↦ chartMetricG_coord gU cU z' u v) hy).mp (hricU (cU.symm z))
    rwa [cU.right_inv hz] at h0
  let Φ : E × E → TangentBundle I M := fun p ↦ TotalSpace.mk' E (E := TangentSpace I)
    (φ₀.symm p.1) (e.symm (φ₀.symm p.1) p.2)
  let Ω : Set (E × E) := (cU.target ×ˢ Set.univ) ∩ Φ ⁻¹' A
  have hcU_tgt_sub : cU.target ⊆ φ₀.target := by rw [hcU_tgt_eq]; exact Set.inter_subset_left
  have hΦ_smooth : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ Φ (cU.target ×ˢ Set.univ) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.fst (cU.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.fst ℝ E E).contDiff.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ Prod.snd (cU.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ E E).contDiff.contMDiff.contMDiffOn
    exact ((e.contMDiffOn_symm (n := ∞)).comp
      (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hfst fun _ hp ↦
        hcU_tgt_sub hp.1).prodMk hsnd)
      fun _ hp ↦ by rw [e.target_eq]; exact
        ⟨TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet (hcU_tgt_sub hp.1),
          trivial⟩).congr fun p hp ↦
      e.mk_symm (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
        (hcU_tgt_sub hp.1)) p.2
  have hΩ_open : IsOpen Ω :=
    hΦ_smooth.continuousOn.isOpen_inter_preimage
      (cU.open_target.prod isOpen_univ) hA.isConicSubbundle.isOpen
  have hE_smooth : ContDiffOn ℝ ∞ (fun p : E × E ↦ halfSq (inChartFinsler I F x₀ p.1) p.2) Ω :=
    (inChartFinsler_halfSq_contDiffOn hA x₀).mono fun p hp ↦
      ⟨by rw [(isOpen_extChartAt_target x₀).interior_eq]; exact hcU_tgt_sub hp.1.1, hp.2⟩
  have hnd_all : ∀ p ∈ Ω,
      (fundamentalTensor (inChartFinsler I F x₀ p.1) p.2).toBilinForm.Nondegenerate := fun p hp ↦
    inChartFinsler_fundamentalTensor_nondegenerate hA x₀ (hcU_tgt_sub hp.1.1) hp.2
  have heq_halfSq : ∀ p ∈ Ω,
      halfSq (inChartFinsler I F x₀ p.1) p.2 =
        (1 / 2 : ℝ) * (|G p.1 p.2 p.2| ^ (1 + m) * (B p.1 p.2) ^ (-2 * m)) ∧
      G p.1 p.2 p.2 ≠ 0 ∧ 0 < B p.1 p.2 := by
    intro p hp
    have hp_mem : p.1 ∈ φ₀.target ∧ φ₀.symm p.1 ∈ U := by
      have hp1 := hp.1.1; rwa [hcU_tgt_eq] at hp1
    have hloc := hlocal (Φ p) hp.2 hp_mem.2
    have hc_eq : cU.symm p.1 = ⟨φ₀.symm p.1, hp_mem.2⟩ := Subtype.ext (hcU_symm_val p.1 hp.1.1)
    have hg_eq : G p.1 p.2 p.2 = gU ⟨φ₀.symm p.1, hp_mem.2⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
          (e.symm (φ₀.symm p.1) p.2))
        ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
          (e.symm (φ₀.symm p.1) p.2)) := by
      rw [chartMetricG_apply]
      have hsub : ∀ q : U, q = ⟨φ₀.symm p.1, hp_mem.2⟩ →
          ∀ v : TangentSpace I q, tangentSpaceOpenEquiv (I := I) q v =
            e.symm (φ₀.symm p.1) p.2 →
          gU q v v = gU ⟨φ₀.symm p.1, hp_mem.2⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
              (e.symm (φ₀.symm p.1) p.2))
            ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
              (e.symm (φ₀.symm p.1) p.2)) := by
        rintro q rfl v hvv; rw [(tangentSpaceOpenEquiv (I := I) _).eq_symm_apply.2 hvv]
      have hdcs_eq : chartDcs cU p.1 p.2 = mfderiv 𝓘(ℝ, E) I cU.symm p.1 p.2 := by
        simp [chartDcs, NormedSpace.fromTangentSpace_symm_apply]
      rw [hdcs_eq]
      exact hsub (cU.symm p.1) hc_eq (mfderiv 𝓘(ℝ, E) I cU.symm p.1 p.2)
        (hmf_symm_eq p.1 hp.1.1 p.2)
    have hb_eq : B p.1 p.2 = bU ⟨φ₀.symm p.1, hp_mem.2⟩
        ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
          (e.symm (φ₀.symm p.1) p.2)) := by
      rw [chartOneFormB_apply]
      have hsub : ∀ q : U, q = ⟨φ₀.symm p.1, hp_mem.2⟩ →
          ∀ v : TangentSpace I q, tangentSpaceOpenEquiv (I := I) q v =
            e.symm (φ₀.symm p.1) p.2 →
          bU q v = bU ⟨φ₀.symm p.1, hp_mem.2⟩
            ((tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
              (e.symm (φ₀.symm p.1) p.2)) := by
        rintro q rfl v hvv; rw [(tangentSpaceOpenEquiv (I := I) _).eq_symm_apply.2 hvv]
      have hdcs_eq : chartDcs cU p.1 p.2 = mfderiv 𝓘(ℝ, E) I cU.symm p.1 p.2 := by
        simp [chartDcs, NormedSpace.fromTangentSpace_symm_apply]
      rw [hdcs_eq]
      exact hsub (cU.symm p.1) hc_eq (mfderiv 𝓘(ℝ, E) I cU.symm p.1 p.2)
        (hmf_symm_eq p.1 hp.1.1 p.2)
    rw [← hg_eq, ← hb_eq] at hloc
    refine ⟨?_, hloc.1, hloc.2.1⟩
    have hFp : F (Φ p) = mKropinaMetric gU bU m
        ⟨⟨φ₀.symm p.1, hp_mem.2⟩,
          (tangentSpaceOpenEquiv (I := I) ⟨φ₀.symm p.1, hp_mem.2⟩).symm
            (e.symm (φ₀.symm p.1) p.2)⟩ := hloc.2.2
    rw [halfSq_apply, inChartFinsler_apply,
      show F ⟨φ₀.symm p.1, e.symm (φ₀.symm p.1) p.2⟩ = F (Φ p) from rfl,
      hFp, mKropinaMetric_apply, manifoldAlpha_apply, manifoldBeta_apply,
      ← hg_eq, ← hb_eq, mul_pow,
      show (Real.sqrt |G p.1 p.2 p.2| ^ (1 + m)) ^ 2 = |G p.1 p.2 p.2| ^ (1 + m) by
        rw [← Real.rpow_two, ← Real.rpow_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring,
      show (B p.1 p.2 ^ (-m)) ^ 2 = B p.1 p.2 ^ (-2 * m) by
        rw [← Real.rpow_two, ← Real.rpow_mul hloc.2.1.le]; congr 1; ring, one_div]
  have hconn_eq : ∀ p ∈ Ω,
      modelNonlinearConn (inChartFinsler I F x₀) p.1 p.2 =
        TauCeti.Manifold.christoffelSecondKind G p.1 p.2 := by
    intro p hp
    ext u
    refine modelNonlinearConn_eq_of_symmetric_horiz_const hΩ_open hE_smooth hnd_all hp
      (TauCeti.Manifold.christoffelSecondKind_comm
        (Filter.eventually_of_mem (cU.open_target.mem_nhds hp.1.1) fun z' hz' ↦ hG_symm z' hz'))
      (fun y' hy' u' ↦ ?_) u
    rcases heq_halfSq (p.1, y') hy' with ⟨_, hg_ne, hb_pos⟩
    have habs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |t| ^ (1 + m)) (G p.1 y' y') := by
      rcases lt_or_gt_of_ne hg_ne with hneg | hpos
      · have hev : (fun t : ℝ ↦ |t| ^ (1 + m)) =ᶠ[𝓝 (G p.1 y' y')]
            fun t : ℝ ↦ (-t) ^ (1 + m) := by
          filter_upwards [isOpen_Iio.mem_nhds hneg] with t ht
          rw [abs_of_neg ht]
        have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (-t) ^ (1 + m)) (G p.1 y' y') :=
          (Real.hasDerivAt_rpow_const (x := -G p.1 y' y') (p := 1 + m)
            (Or.inl (neg_pos.mpr hneg).ne')).differentiableAt.comp (G p.1 y' y')
            differentiableAt_id.neg
        exact hd.congr_of_eventuallyEq hev
      · have hev : (fun t : ℝ ↦ |t| ^ (1 + m)) =ᶠ[𝓝 (G p.1 y' y')]
            fun t : ℝ ↦ t ^ (1 + m) := by
          filter_upwards [isOpen_Ioi.mem_nhds hpos] with t ht
          rw [abs_of_pos ht]
        have hd : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ (1 + m)) (G p.1 y' y') :=
          (Real.hasDerivAt_rpow_const (x := G p.1 y' y') (p := 1 + m)
            (Or.inl hpos.ne')).differentiableAt
        exact hd.congr_of_eventuallyEq hev
    have hL₀ : DifferentiableAt ℝ
        (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (|q.1| ^ (1 + m) * q.2 ^ (-2 * m)))
        (G p.1 y' y', B p.1 y') := by
      have h1' := habs_diff.comp (G p.1 y' y', B p.1 y') (differentiableAt_fst (𝕜 := ℝ))
      have h2' := (Real.hasDerivAt_rpow_const (x := B p.1 y') (p := -2 * m)
        (Or.inl hb_pos.ne')).differentiableAt.comp (G p.1 y' y', B p.1 y')
        (differentiableAt_snd (𝕜 := ℝ))
      exact (h1'.mul h2').const_mul (1 / 2 : ℝ)
    have hGz : DifferentiableAt ℝ (fun z' ↦ G z' y' y') p.1 :=
      (((hG_sm.contDiffAt (cU.open_target.mem_nhds hp.1.1)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const y') |>.clm_apply (differentiableAt_const y'))
    have hBz : DifferentiableAt ℝ (fun z' ↦ B z' y') p.1 :=
      (((hB_sm.contDiffAt (cU.open_target.mem_nhds hp.1.1)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const y'))
    have hGy_has : HasFDerivAt (fun w' ↦ G p.1 w' w') (2 • (G p.1 y')) y' := by
      have hdiag : HasFDerivAt (fun w' : E ↦ (w', w'))
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) y' :=
        (ContinuousLinearMap.id ℝ E |>.prod (ContinuousLinearMap.id ℝ E)).hasFDerivAt
      have hbilin : HasFDerivAt (fun q : E × E ↦ G p.1 q.1 q.2)
          ((G p.1).isBoundedBilinearMap.deriv (y', y')) (y', y') :=
        (G p.1).isBoundedBilinearMap.hasFDerivAt (y', y')
      have hd : HasFDerivAt (fun w' : E ↦ G p.1 w' w')
          (((G p.1).isBoundedBilinearMap.deriv (y', y')).comp
            ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) y' :=
        hbilin.comp (f := fun w' : E ↦ (w', w')) y' hdiag
      convert hd using 1
      ext v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, (G p.1).isBoundedBilinearMap.deriv_apply]
      simp only [two_smul, add_apply]
      have hsymm_v : G p.1 v y' = G p.1 y' v := (hG_symm p.1 hp.1.1).eq v y'
      linarith
    have hGy : DifferentiableAt ℝ (fun w' ↦ G p.1 w' w') y' := hGy_has.differentiableAt
    have hBy : DifferentiableAt ℝ (fun w' ↦ B p.1 w') y' := (B p.1).differentiableAt
    have hz_loc : (fun z' ↦ halfSq (inChartFinsler I F x₀ z') y') =ᶠ[𝓝 p.1]
        fun z' ↦ (1 / 2 : ℝ) * (|G z' y' y'| ^ (1 + m) * B z' y' ^ (-2 * m)) :=
      Filter.eventually_of_mem ((hΩ_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        hy') fun z' hz' ↦ (heq_halfSq (z', y') hz').1
    have hy_loc : halfSq (inChartFinsler I F x₀ p.1) =ᶠ[𝓝 y']
        fun w' ↦ (1 / 2 : ℝ) * (|G p.1 w' w'| ^ (1 + m) * B p.1 w' ^ (-2 * m)) :=
      Filter.eventually_of_mem ((hΩ_open.preimage (continuous_const.prodMk continuous_id)).mem_nhds
        hy') fun w' hw' ↦ (heq_halfSq (p.1, w') hw').1
    have hdz : fderiv ℝ
        (fun z' ↦ (1 / 2 : ℝ) * (|G z' y' y'| ^ (1 + m) * B z' y' ^ (-2 * m))) p.1 =
        (fderiv ℝ (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (|q.1| ^ (1 + m) * q.2 ^ (-2 * m)))
          (G p.1 y' y', B p.1 y')).comp
          (fderiv ℝ (fun z' ↦ G z' y' y') p.1 |>.prod (fderiv ℝ (fun z' ↦ B z' y') p.1)) := by
      simpa only [Function.comp_def] using
        (hL₀.hasFDerivAt.comp p.1 (hGz.hasFDerivAt.prodMk hBz.hasFDerivAt)).fderiv
    have hdy : fderiv ℝ
        (fun w' ↦ (1 / 2 : ℝ) * (|G p.1 w' w'| ^ (1 + m) * B p.1 w' ^ (-2 * m))) y' =
        (fderiv ℝ (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (|q.1| ^ (1 + m) * q.2 ^ (-2 * m)))
          (G p.1 y' y', B p.1 y')).comp
          (fderiv ℝ (fun w' ↦ G p.1 w' w') y' |>.prod (fderiv ℝ (fun w' ↦ B p.1 w') y')) := by
      simpa only [Function.comp_def] using
        (hL₀.hasFDerivAt.comp y' (hGy.hasFDerivAt.prodMk hBy.hasFDerivAt)).fderiv
    rw [hz_loc.fderiv_eq, hy_loc.fderiv_eq, DFunLike.congr_fun hdz u', DFunLike.congr_fun hdy _]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [hderiv_G_diag p.1 hp.1.1 y' u', hderiv_B_par p.1 hp.1.1 y' u',
      hGy_has.fderiv, (B p.1).fderiv]
    dsimp only [G, B]
    rw [two_mul, two_smul, add_apply]
  have hscalar_zero : ∀ y'E : E,
      (⟨x₀, e.symm x₀ y'E⟩ : TangentBundle I M) ∈ A →
      finslerRicciScalar I F x₀ (e.symm x₀ y'E) = 0 := by
    intro y'E hy'
    have hmem : (z₀, y'E) ∈ Ω := by
      refine ⟨⟨by
        rw [hcU_tgt_eq]
        refine ⟨φ₀.map_source (mem_extChartAt_source x₀), ?_⟩
        change (extChartAt I x₀).symm (extChartAt I x₀ x₀) ∈ U
        rw [extChartAt_to_inv]
        exact hx₀, trivial⟩, ?_⟩
      dsimp only [Φ, z₀, φ₀]
      change (⟨(extChartAt I x₀).symm (extChartAt I x₀ x₀),
          e.symm ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) y'E⟩ : TangentBundle I M) ∈ A
      rw [extChartAt_to_inv]
      exact hy'
    have hΓ_diff : DifferentiableAt ℝ (TauCeti.Manifold.christoffelSecondKind G) z₀ :=
      ((TauCeti.Manifold.contDiffAt_christoffelSecondKind
        (hG_sm.contDiffAt (cU.open_target.mem_nhds hmem.1.1)) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
        (hG_nd z₀ hmem.1.1))).differentiableAt (by simp)
    have hev_conn : (fun p : E × E ↦
          modelNonlinearConn (inChartFinsler I F x₀) p.1 p.2) =ᶠ[𝓝 (z₀, y'E)]
        fun p ↦ TauCeti.Manifold.christoffelSecondKind G p.1 p.2 :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hmem) hconn_eq
    have hcurv_eq : ∀ u v : E,
        modelNonlinearCurvature (inChartFinsler I F x₀) z₀ y'E u v =
          PseudoRiemannian.coordCurvature G z₀ u v y'E := fun u v ↦ by
      rw [modelNonlinearCurvature_eq_of_eventually_linear hΓ_diff hev_conn u v,
        PseudoRiemannian.coordCurvature_def]
    have hclm_y : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x₀
        (e.symm x₀ y'E) = y'E := by
      rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self,
        show e.symm x₀ y'E = y'E from TangentBundle.trivializationAt_symm_apply_self x₀ y'E]
    rw [finslerRicciScalar_def, hclm_y]
    change modelFinslerRicciScalar (inChartFinsler I F x₀) z₀ y'E = 0
    rw [modelFinslerRicciScalar_def]
    have hlin_eq : ((modelNonlinearCurvature (inChartFinsler I F x₀) z₀ y'E).flip y'E).toLinearMap =
        PseudoRiemannian.coordCurvatureEndo G z₀ y'E y'E := by
      ext u
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply,
        PseudoRiemannian.coordCurvatureEndo_apply]
      exact hcurv_eq u y'E
    rw [hlin_eq, ← PseudoRiemannian.coordRicci_def, hcoordRicci z₀ hmem.1.1]; rfl
  intro y₀ hy₀ u v
  let r : E → ℝ := fun w ↦ finslerRicciScalar I F x₀ (TotalSpace.mk' E x₀ w).snd
  let y₀E : E := y₀
  let uE : E := u
  let vE : E := v
  have hopen_fiber : IsOpen {w : E | (⟨x₀, w⟩ : TangentBundle I M) ∈ A} :=
    hA.isConicSubbundle.fiberOpen x₀
  have hdf_loc : fderiv ℝ r =ᶠ[𝓝 y₀E] fun _ ↦ (0 : E →L[ℝ] ℝ) := by
    filter_upwards [hopen_fiber.mem_nhds hy₀] with w hw
    have hw0 : r =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen_fiber.mem_nhds hw] with z hz
      have hsymm : (e.symm x₀ z : TangentSpace I x₀) = z :=
        TangentBundle.trivializationAt_symm_apply_self x₀ z
      have h0 := hscalar_zero z (by rw [hsymm]; exact hz)
      simpa [r, hsymm] using h0
    exact hw0.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (E := E) (0 : ℝ) w).fderiv
  refine (finslerRicciTensor_apply I F x₀ y₀ u v).trans ?_
  change (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ r) y₀E uE vE = 0
  rw [hdf_loc.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (E := E) (0 : E →L[ℝ] ℝ) y₀E).fderiv]
  simp

end Helpers

end Papers.arxiv_2407_00094

end
