module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2405_13392.ChartDSE
public import Papers.arxiv_2405_13392.Whitehead

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Manifold Retractions, Intrinsic Jacobian `DT*`, and the Manifold Ostrowski Theorem

Formalizes Section 3.1 (`subs:spJac`, `eq:intrinsicJac`, `thm:localcvg`) and Appendix G
(`app:proofoflocalcvg`, `eq:localattraction`, `eqs. (1980), (2007)–(2015)`) of `arXiv:2405.13392v1`:

* `IsManifoldRetraction`: smooth manifold retractions (`Absil–Mahony–Sepulchre Sec. 4.1`),
  concrete instantiations `isManifoldRetraction_add` and `isManifoldRetraction_riemannianExp`,
  continuity at the zero section, and local-chart Jacobian `fderiv ℝ (chartRetract I R x₀)`
  (`eq. (2015)`).
* `simultaneousUpdate`, `dtStarBlock`, `dtStar`, and `hasMFDerivAt_simultaneousUpdate`:
  retraction independence of the differential of a simultaneous update rule at a fixed point
  (`eqs. (509)–(515)`, `eqs. (2007)–(2015)`), together with the block-matrix and chart-conjugation
  characterization `dtStar_matrix_eq`.
* `opSpectralRadius`, `opSpectralRadius_conj`, `opSpectralRadius_eq_spectralRadius_toMatrix`, and
  `exists_adapted_norm_of_opSpectralRadius_lt`: Gelfand spectral radius and the Ortega–Rheinboldt
  adapted-norm contraction (`Ortega & Rheinboldt Sec. 10.1.3`).
* `IsLocallyConvergent`, `tendsto_of_isLocallyConvergent`, and `ostrowski_manifold`
  (`thm:localcvg`): local linear convergence of simultaneous updates on Riemannian manifolds when
  `opSpectralRadius (dtStar ...) < 1`.

## Source correspondence

* Section 3.1 (lines 469–557, `eq:intrinsicJac`, Definition `Locally convergent`, `thm:localcvg`).
* Appendix G (lines 1756–2042, `app:proofoflocalcvg`, `subs:spJac`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module
open Riemannian.Tensor Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Manifold Retractions -/

section Retractions

section General

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **manifold retraction** (`Absil–Mahony–Sepulchre Sec. 4.1`, `arXiv:2405.13392v1` line 472)
assigns to each `x : M` a map `R x : TangentSpace I x → M` satisfying:
1. `R x 0 = x` (`center`),
2. `(z : TangentBundle I M) ↦ R z.1 z.2` is `C¹` at `zeroSection E (TangentSpace I) x`,
3. the differential `D(R x)(0)` under the canonical tangent-to-model identification equals the
   identity on `T_x M`. -/
structure IsManifoldRetraction (R : (x : M) → TangentSpace I x → M) : Prop where
  center : ∀ x : M, R x 0 = x
  contMDiffAt_zero : ∀ x : M,
    ContMDiffAt I.tangent I 1 (fun z : TangentBundle I M ↦ R z.1 z.2)
      (zeroSection E (TangentSpace I) x)
  mfderiv_zero_cast : ∀ (x : M) (ξ : E),
    tangentSpaceCastModel I (R x 0)
      (mfderiv 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0
        ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)) = ξ

/-- Continuity of a manifold retraction on the total space `TangentBundle I M` at any point of the
zero section. -/
theorem IsManifoldRetraction.continuousAt_zeroSection
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x : M) :
    ContinuousAt (fun z : TangentBundle I M ↦ R z.1 z.2) (zeroSection E (TangentSpace I) x) :=
  (hR.contMDiffAt_zero x).continuousAt

/-- Standalone continuity lemma at the zero section for a manifold retraction. -/
theorem continuousAt_retract_zeroSection
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x : M) :
    ContinuousAt (fun z : TangentBundle I M ↦ R z.1 z.2) (zeroSection E (TangentSpace I) x) :=
  hR.continuousAt_zeroSection I x

/-- Along the canonical chart-to-tangent map `η ↦ R x ((tangentSpaceCastModel I x).symm η)`,
a retraction is manifold-differentiable at `0 : E`. -/
theorem IsManifoldRetraction.mdifferentiableAt_cast_zero
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0 := by
  let φ : E → TangentBundle I M :=
    fun η ↦ TotalSpace.mk' E x ((ContinuousLinearMap.id ℝ E) η)
  have hφ : ContMDiff 𝓘(ℝ, E) I.tangent 1 φ :=
    contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := 1)
      (ContinuousLinearMap.id ℝ E).contMDiff x
  have hR0 : ContMDiffAt I.tangent I 1 (fun z : TangentBundle I M ↦ R z.1 z.2) (φ 0) :=
    hR.contMDiffAt_zero x
  exact (hR0.comp 0 hφ.contMDiffAt).mdifferentiableAt one_ne_zero

/-- Under a Riemannian metric on `M`, a retraction has `mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0`
equal to the identity on every vector `v : TangentSpace I x`. -/
theorem IsManifoldRetraction.mfderiv_zero_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R)
    (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v = v := by
  have hcast_md : MDifferentiableAt 𝓘(ℝ, E) I
      (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0 :=
    hR.mdifferentiableAt_cast_zero I x
  let L : TangentSpace I x →L[ℝ] E := (tangentSpaceCastModel I x).toContinuousLinearMap
  have hL_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) L 0 := L.mdifferentiableAt
  have hfun : R x = (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) ∘ L := by
    ext w; simp [L]
  have hcomp : mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 =
      (mfderiv 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0).comp
        (mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) L 0) := by
    rw [hfun]
    have h := mfderiv_comp (0 : TangentSpace I x) hcast_md hL_md
    rw [show L 0 = (0 : E) from map_zero L] at h
    exact h
  have hLv : mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) L 0 v =
      (NormedSpace.fromTangentSpace (0 : E)).symm (tangentSpaceCastModel I x v) := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  have hcast := hR.mfderiv_zero_cast x (tangentSpaceCastModel I x v)
  have hval := congrArg (fun f : TangentSpace 𝓘(ℝ, TangentSpace I x) 0 →L[ℝ]
      TangentSpace I (R x 0) ↦ f v) hcomp
  change mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v =
      mfderiv 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0
        (mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) L 0 v) at hval
  rw [hLv] at hval
  have hcongr := congrArg (tangentSpaceCastModel I (R x 0)) hval
  rw [hcast] at hcongr
  change mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v = v at hcongr
  exact hcongr

/-- Under a Riemannian metric on `M`, a retraction has
`mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 = ContinuousLinearMap.id ℝ (TangentSpace I x)`. -/
theorem IsManifoldRetraction.mfderiv_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x : M) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  ext v; exact hR.mfderiv_zero_apply I x v

/-- Constructor for `IsManifoldRetraction` from the tangent-space derivative identity
`mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 = ContinuousLinearMap.id ℝ (TangentSpace I x)`
under `[RiemannianBundle]`. -/
theorem isManifoldRetraction_of_mfderiv_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {R : (x : M) → TangentSpace I x → M}
    (hcenter : ∀ x : M, R x 0 = x)
    (hcd : ∀ x : M, ContMDiffAt I.tangent I 1 (fun z : TangentBundle I M ↦ R z.1 z.2)
      (zeroSection E (TangentSpace I) x))
    (hmf : ∀ x : M, mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 =
      ContinuousLinearMap.id ℝ (TangentSpace I x)) :
    IsManifoldRetraction I R := by
  refine ⟨hcenter, hcd, fun x ξ ↦ ?_⟩
  let φ : E → TangentSpace I x := (tangentSpaceCastModel I x).symm
  have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) φ 0 :=
    (tangentSpaceCastModel I x).symm.toContinuousLinearMap.mdifferentiableAt
  have hR_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (R x) 0 := by
    let ψ : TangentSpace I x → TangentBundle I M := TotalSpace.mk' E x
    have hψ_cd : ContMDiff 𝓘(ℝ, TangentSpace I x) I.tangent 1 ψ :=
      contMDiff_tangentBundle_mk_constBase (I := I) (M := M) (n := 1)
        (tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff x
    exact ((hcd x).comp 0 hψ_cd.contMDiffAt).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp (0 : E) hR_md hφ_md
  rw [show φ 0 = 0 from map_zero _] at hcomp
  have h1 : mfderiv 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0
      ((NormedSpace.fromTangentSpace (0 : E)).symm ξ) =
      mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) φ 0
          ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)) :=
    DFunLike.congr_fun hcomp ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)
  have hφ_fd : fderiv ℝ φ 0 = (tangentSpaceCastModel I x).symm.toContinuousLinearMap :=
    (tangentSpaceCastModel I x).symm.toContinuousLinearMap.fderiv
  have hφv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) φ 0
      ((NormedSpace.fromTangentSpace (0 : E)).symm ξ) =
      (tangentSpaceCastModel I x).symm ξ := by
    have hstep : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) φ 0
        ((NormedSpace.fromTangentSpace (0 : E)).symm ξ) =
        (NormedSpace.fromTangentSpace (φ 0)).symm ((tangentSpaceCastModel I x).symm ξ) := by
      rw [mfderiv_eq_fderiv, hφ_fd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    exact hstep.trans (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) (φ 0) _)
  have heq := DFunLike.congr_fun (hmf x) ((tangentSpaceCastModel I x).symm ξ)
  change mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 ((tangentSpaceCastModel I x).symm ξ) =
    (tangentSpaceCastModel I x).symm ξ at heq
  have h2 : mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) φ 0
        ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)) =
      (tangentSpaceCastModel I x).symm ξ :=
    (congrArg (mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0) hφv).trans heq
  calc tangentSpaceCastModel I (R x 0)
        (mfderiv 𝓘(ℝ, E) I (fun η : E ↦ R x ((tangentSpaceCastModel I x).symm η)) 0
          ((NormedSpace.fromTangentSpace (0 : E)).symm ξ))
      = tangentSpaceCastModel I (R x 0) ((tangentSpaceCastModel I x).symm ξ) :=
          congrArg (tangentSpaceCastModel I (R x 0)) (h1.trans h2)
    _ = ξ := by rw [hcenter x]; exact (tangentSpaceCastModel I x).apply_symm_apply ξ

/-- Local coordinate representation of a retraction `R` around `x₀ : M`:
`chartRetract I R x₀ (u, ξ) = extChartAt I x₀ (R x (e.symmL ℝ x ξ))` where
`x = (extChartAt I x₀).symm u` and `e = trivializationAt E (TangentSpace I) x₀`. -/
def chartRetract (R : (x : M) → TangentSpace I x → M) (x₀ : M) (p : E × E) : E :=
  extChartAt I x₀
    (R ((extChartAt I x₀).symm p.1)
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm p.1) p.2))

theorem chartRetract_def (R : (x : M) → TangentSpace I x → M) (x₀ : M) (p : E × E) :
    chartRetract I R x₀ p =
      extChartAt I x₀
        (R ((extChartAt I x₀).symm p.1)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ
            ((extChartAt I x₀).symm p.1) p.2)) := rfl

theorem chartRetract_self (R : (x : M) → TangentSpace I x → M) (hR : IsManifoldRetraction I R)
    (x₀ : M) :
    chartRetract I R x₀ (extChartAt I x₀ x₀, 0) = extChartAt I x₀ x₀ := by
  dsimp only [chartRetract]
  rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀), map_zero, hR.center]

/-- On a boundaryless `C¹` manifold, `chartRetract I R x₀` is `C¹` at `(extChartAt I x₀ x₀, 0)`. -/
theorem contDiffAt_chartRetract_zero [I.Boundaryless]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x₀ : M) :
    ContDiffAt ℝ 1 (chartRetract I R x₀) (extChartAt I x₀ x₀, 0) := by
  let c := extChartAt I x₀
  let u₀ : E := c x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let z₀ : TangentBundle I M := zeroSection E (TangentSpace I) x₀
  let F : TangentBundle I M → M := fun z ↦ R z.1 z.2
  have hW_cd : ContDiffAt ℝ 1 (writtenInExtChartAt I.tangent I z₀ F)
      (extChartAt I.tangent z₀ z₀) :=
    (hR.contMDiffAt_zero x₀).contDiffAt_writtenInExtChartAt
  have hx₀_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hext := FiberBundle.extChartAt (IB := I) (F := E) (E := TangentSpace I) z₀
  change extChartAt I.tangent z₀ =
    e.toPartialEquiv ≫ (c.prod (PartialEquiv.refl E)) at hext
  have hz₀_eq : extChartAt I.tangent z₀ z₀ = (u₀, (0 : E)) := by
    rw [hext, PartialEquiv.trans_apply]
    change (c.prod (PartialEquiv.refl E)) (e z₀) = (u₀, (0 : E))
    rw [e.zeroSection ℝ hx₀_base]; rfl
  rw [hz₀_eq] at hW_cd
  have hFz₀ : F z₀ = x₀ := hR.center x₀
  have hmem : {p : E × E | c.symm p.1 ∈ c.source ∧ c.symm p.1 ∈ e.baseSet} ∈
      𝓝 (u₀, (0 : E)) := by
    have hcont : ContinuousAt (fun p : E × E ↦ c.symm p.1) (u₀, (0 : E)) :=
      (continuousAt_extChartAt_symm (I := I) x₀).comp_of_eq
        (continuousAt_fst : ContinuousAt Prod.fst (u₀, (0 : E))) rfl
    have hx₀_mem : c.symm u₀ ∈ c.source ∩ e.baseSet := by
      rw [c.left_inv (mem_extChartAt_source x₀)]
      exact ⟨mem_extChartAt_source x₀, hx₀_base⟩
    exact hcont.preimage_mem_nhds
      (((isOpen_extChartAt_source x₀).inter e.open_baseSet).mem_nhds hx₀_mem)
  refine hW_cd.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with p hp
  have hsymm : (extChartAt I.tangent z₀).symm p =
      ⟨c.symm p.1, e.symmL ℝ (c.symm p.1) p.2⟩ := by
    rw [hext, PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.trans_apply,
      PartialEquiv.prod_symm, PartialEquiv.prod_coe, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe]
    dsimp only
    change e.toOpenPartialHomeomorph.symm (c.symm p.1, p.2) = _
    rw [← e.mk_symm hp.2 p.2, e.symmL_apply hp.2]
  dsimp only [chartRetract, writtenInExtChartAt, Function.comp_apply]
  rw [hFz₀, hsymm]

/-- The local-coordinate representation `chartRetract I R x₀` is differentiable at
`(extChartAt I x₀ x₀, 0)`. -/
theorem differentiableAt_chartRetract_zero [I.Boundaryless]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x₀ : M) :
    DifferentiableAt ℝ (chartRetract I R x₀) (extChartAt I x₀ x₀, 0) :=
  (contDiffAt_chartRetract_zero I hR x₀).differentiableAt one_ne_zero

/-- Equation (2015) of `arXiv:2405.13392v1`: the Fréchet derivative of `chartRetract I R x₀` at
`(extChartAt I x₀ x₀, 0)` equals `ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E`,
i.e., `∂R̄/∂u = I` and `∂R̄/∂ξ = I`. -/
theorem hasFDerivAt_chartRetract_zero [I.Boundaryless]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x₀ : M) :
    HasFDerivAt (chartRetract I R x₀)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)
      (extChartAt I x₀ x₀, 0) := by
  let c := extChartAt I x₀
  let u₀ : E := c x₀
  have hdiff := differentiableAt_chartRetract_zero I hR x₀
  have hfst : fderiv ℝ (fun u : E ↦ chartRetract I R x₀ (u, 0)) u₀ =
      ContinuousLinearMap.id ℝ E := by
    have hev : (fun u : E ↦ chartRetract I R x₀ (u, 0)) =ᶠ[𝓝 u₀] id := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)]
        with u hu
      dsimp only [chartRetract, id_eq]
      rw [map_zero, hR.center, c.right_inv hu]
    rw [hev.fderiv_eq, fderiv_id]
  have hsnd : fderiv ℝ (fun ξ : E ↦ chartRetract I R x₀ (u₀, ξ)) 0 =
      ContinuousLinearMap.id ℝ E := by
    let f : E → M := fun ξ ↦ R x₀ ((tangentSpaceCastModel I x₀).symm ξ)
    have heq : (fun ξ : E ↦ chartRetract I R x₀ (u₀, ξ)) = c ∘ f := by
      ext ξ; dsimp only [chartRetract, f, Function.comp_apply]
      rw [c.left_inv (mem_extChartAt_source x₀), TauCeti.Manifold.symmL_trivializationAt_self]; rfl
    rw [heq]
    have hcast_md : MDifferentiableAt 𝓘(ℝ, E) I f 0 := hR.mdifferentiableAt_cast_zero I x₀
    have hcenter0 : f 0 = x₀ := by
      dsimp only [f]; simpa only [map_zero] using hR.center x₀
    have hc_md : MDifferentiableAt I 𝓘(ℝ, E) c (f 0) := by
      rw [hcenter0]; exact mdifferentiableAt_extChartAt (mem_chart_source H x₀)
    ext ξ
    have hcomp := mfderiv_comp_apply (0 : E) hc_md hcast_md
      ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)
    have hfd : fderiv ℝ (c ∘ f) 0 ξ = NormedSpace.fromTangentSpace _
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ f) 0 ((NormedSpace.fromTangentSpace (0 : E)).symm ξ)) := by
      rw [mfderiv_eq_fderiv]; rfl
    have hc_id : mfderiv I 𝓘(ℝ, E) c (f 0) =
        (NormedSpace.fromTangentSpace (c (f 0))).symm.toContinuousLinearMap ∘L
          (tangentSpaceCastModel I (f 0)).toContinuousLinearMap := by
      ext w; rw [hcenter0, TauCeti.mfderiv_extChartAt_eq_id x₀]; rfl
    change fderiv ℝ (c ∘ f) 0 ξ = ξ
    rw [hfd, hcomp, hc_id]
    exact hR.mfderiv_zero_cast x₀ ξ
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨du, dξ⟩
  have h1 : HasFDerivAt (fun u : E ↦ chartRetract I R x₀ (u, 0))
      (fderiv ℝ (chartRetract I R x₀) (u₀, 0) ∘L ContinuousLinearMap.inl ℝ E E) u₀ :=
    HasFDerivAt.comp (g := chartRetract I R x₀) (f := fun u : E ↦ (u, (0 : E))) u₀
      hdiff.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) u₀ (0 : E))
  have h2 : HasFDerivAt (fun ξ : E ↦ chartRetract I R x₀ (u₀, ξ))
      (fderiv ℝ (chartRetract I R x₀) (u₀, 0) ∘L ContinuousLinearMap.inr ℝ E E) 0 :=
    HasFDerivAt.comp (g := chartRetract I R x₀) (f := fun ξ : E ↦ (u₀, ξ)) 0
      hdiff.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) u₀ (0 : E))
  have hsplit : (du, dξ) =
      ContinuousLinearMap.inl ℝ E E du + ContinuousLinearMap.inr ℝ E E dξ :=
    Prod.ext (add_zero du).symm (zero_add dξ).symm
  calc fderiv ℝ (chartRetract I R x₀) (u₀, 0) (du, dξ)
      = fderiv ℝ (chartRetract I R x₀) (u₀, 0) (ContinuousLinearMap.inl ℝ E E du) +
          fderiv ℝ (chartRetract I R x₀) (u₀, 0) (ContinuousLinearMap.inr ℝ E E dξ) := by
          conv_lhs => rw [hsplit, map_add]
    _ = fderiv ℝ (fun u : E ↦ chartRetract I R x₀ (u, 0)) u₀ du +
          fderiv ℝ (fun ξ : E ↦ chartRetract I R x₀ (u₀, ξ)) 0 dξ := by
          rw [h1.fderiv, h2.fderiv]; rfl
    _ = du + dξ := by rw [hfst, hsnd]; rfl
    _ = (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (du, dξ) := rfl

/-- `fderiv` form of `hasFDerivAt_chartRetract_zero` (`eq. (2015)`). -/
theorem fderiv_chartRetract_zero [I.Boundaryless]
    {R : (x : M) → TangentSpace I x → M} (hR : IsManifoldRetraction I R) (x₀ : M) :
    fderiv ℝ (chartRetract I R x₀) (extChartAt I x₀ x₀, 0) =
      ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E :=
  (hasFDerivAt_chartRetract_zero I hR x₀).fderiv

end General

section ConcreteRetractions

/-- Addition on any normed vector space `E` is a manifold retraction (`lines 486–487`). -/
theorem isManifoldRetraction_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsManifoldRetraction 𝓘(ℝ, E) (fun (x : E) (v : TangentSpace 𝓘(ℝ, E) x) ↦
      x + NormedSpace.fromTangentSpace x v) := by
  refine ⟨fun x ↦ by simp, fun x ↦ ?_, fun x ξ ↦ ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) 1
        (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.1) :=
      Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))
    have h2 : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) 1
        (fun z : TangentBundle 𝓘(ℝ, E) E ↦ NormedSpace.fromTangentSpace z.1 z.2) :=
      contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)
    exact (h1.add h2).contMDiffAt
  · have hfun : (fun η : E ↦ x + NormedSpace.fromTangentSpace x
        ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm η)) = fun η : E ↦ x + η := rfl
    have h0 : x + NormedSpace.fromTangentSpace x
        ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (0 : E)) = x := by simp
    have hfd : fderiv ℝ (fun η : E ↦ x + η) 0 = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id (0 : E)).const_add x).fderiv
    rw [h0, hfun, mfderiv_eq_fderiv, hfd]; rfl

/-- The Riemannian exponential map `riemannianExp I M` is a manifold retraction on any smooth
boundaryless Hausdorff finite-dimensional Riemannian manifold. -/
theorem isManifoldRetraction_riemannianExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsManifoldRetraction I (riemannianExp I M) := by
  refine isManifoldRetraction_of_mfderiv_zero I (fun x ↦ riemannianExp_zero x) (fun x ↦ ?_)
    (fun x ↦ ?_)
  · have hz0 : zeroSection E (TangentSpace I) x ∈
        {z : TangentBundle I M | z.2 ∈ expDomain I M z.1} :=
      zero_mem_expDomain x
    have h := (contMDiffOn_prodMk_proj_riemannianExp (I := I) (M := M) _ hz0).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hz0)
    exact (contMDiff_snd.contMDiffAt.comp _ h).of_le (by simp)
  · ext v
    exact mfderiv_riemannianExp_apply_zero (I := I) x v

end ConcreteRetractions

end Retractions

/-! ### 2. Simultaneous Update Rule, Intrinsic Jacobian `DT*`, and Retraction Independence -/

section SimultaneousUpdate

open scoped TauCeti

section UpdateRule

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Simultaneous update rule `T(x, y) = (R₁_x(v₁(x, y)), R₂_y(v₂(x, y)))` on `M₁ × M₂`
(`arXiv:2405.13392v1` lines 476–478). -/
def simultaneousUpdate
    (R₁ : (x : M₁) → TangentSpace I₁ x → M₁)
    (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (z : M₁ × M₂) : M₁ × M₂ :=
  (R₁ z.1 (v₁ z.1 z.2), R₂ z.2 (v₂ z.1 z.2))

theorem simultaneousUpdate_def
    (R₁ : (x : M₁) → TangentSpace I₁ x → M₁)
    (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y) (z : M₁ × M₂) :
    simultaneousUpdate R₁ R₂ v₁ v₂ z = (R₁ z.1 (v₁ z.1 z.2), R₂ z.2 (v₂ z.1 z.2)) := rfl

/-- Any critical point `(xStar, yStar)` of `v₁` and `v₂` is a fixed point of
`simultaneousUpdate`. -/
theorem simultaneousUpdate_fixed
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁ : v₁ xStar yStar = 0) (hv₂ : v₂ xStar yStar = 0) :
    simultaneousUpdate R₁ R₂ v₁ v₂ (xStar, yStar) = (xStar, yStar) := by
  simp [simultaneousUpdate, hv₁, hv₂, hR₁.center, hR₂.center]

/-- Continuity of `simultaneousUpdate` at a critical point `(xStar, yStar)` when `v₁` and `v₂` are
continuous at `(xStar, yStar)`. -/
theorem continuousAt_simultaneousUpdate
    [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hv₁ : ContinuousAt (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₁ p.1 (v₁ p.1 p.2)) (xStar, yStar))
    (hv₂ : ContinuousAt (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₂ p.2 (v₂ p.1 p.2)) (xStar, yStar)) :
    ContinuousAt (simultaneousUpdate R₁ R₂ v₁ v₂) (xStar, yStar) := by
  have hc₁ : ContinuousAt (fun p : M₁ × M₂ ↦ R₁ p.1 (v₁ p.1 p.2)) (xStar, yStar) :=
    (hR₁.continuousAt_zeroSection I₁ xStar).comp_of_eq hv₁
      (by simp [TotalSpace.mk', zeroSection, hv₁0])
  have hc₂ : ContinuousAt (fun p : M₁ × M₂ ↦ R₂ p.2 (v₂ p.1 p.2)) (xStar, yStar) :=
    (hR₂.continuousAt_zeroSection I₂ yStar).comp_of_eq hv₂
      (by simp [TotalSpace.mk', zeroSection, hv₂0])
  exact hc₁.prodMk hc₂

private lemma tangentSpaceCastModel_prod_fst (x : M₁) (y : M₂)
    (v : TangentSpace (I₁.prod I₂) (x, y)) :
    (tangentSpaceCastModel (I₁.prod I₂) (x, y) v).1 =
      tangentSpaceCastModel I₁ x (tangentSpaceProdEquiv (x, y) v).1 := by
  rw [tangentSpaceProdEquiv_apply]; rfl

private lemma tangentSpaceCastModel_prod_snd (x : M₁) (y : M₂)
    (v : TangentSpace (I₁.prod I₂) (x, y)) :
    (tangentSpaceCastModel (I₁.prod I₂) (x, y) v).2 =
      tangentSpaceCastModel I₂ y (tangentSpaceProdEquiv (x, y) v).2 := by
  rw [tangentSpaceProdEquiv_apply]; rfl

private lemma tangentSpaceProdEquiv_cast_symm (x : M₁) (y : M₂) (u : E₁) (v : E₂) :
    tangentSpaceProdEquiv (x, y) ((tangentSpaceCastModel (I₁.prod I₂) (x, y)).symm (u, v)) =
      ((tangentSpaceCastModel I₁ x).symm u, (tangentSpaceCastModel I₂ y).symm v) := by
  rw [tangentSpaceProdEquiv_apply]; rfl

variable (I₁ I₂)

private def chartVec₁ [IsManifold I₁ 1 M₁] (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (x₀ : M₁) (y₀ : M₂) (p : E₁ × E₂) : E₁ :=
  (trivializationAt E₁ (TangentSpace I₁) x₀
    ⟨(extChartAt I₁ x₀).symm p.1,
      v₁ ((extChartAt I₁ x₀).symm p.1) ((extChartAt I₂ y₀).symm p.2)⟩).2

private def chartVec₂ [IsManifold I₂ 1 M₂] (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (x₀ : M₁) (y₀ : M₂) (p : E₁ × E₂) : E₂ :=
  (trivializationAt E₂ (TangentSpace I₂) y₀
    ⟨(extChartAt I₂ y₀).symm p.2,
      v₂ ((extChartAt I₁ x₀).symm p.1) ((extChartAt I₂ y₀).symm p.2)⟩).2

/-- Local-coordinate representation of `simultaneousUpdate` around `(x₀, y₀)`. -/
def chartSimultaneousUpdate
    (R₁ : (x : M₁) → TangentSpace I₁ x → M₁)
    (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (x₀ : M₁) (y₀ : M₂) (p : E₁ × E₂) : E₁ × E₂ :=
  (extChartAt (I₁.prod I₂) (x₀, y₀))
    (simultaneousUpdate R₁ R₂ v₁ v₂ ((extChartAt (I₁.prod I₂) (x₀, y₀)).symm p))

theorem chartSimultaneousUpdate_def
    (R₁ : (x : M₁) → TangentSpace I₁ x → M₁)
    (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (x₀ : M₁) (y₀ : M₂) (p : E₁ × E₂) :
    chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ x₀ y₀ p =
      (extChartAt (I₁.prod I₂) (x₀, y₀))
        (simultaneousUpdate R₁ R₂ v₁ v₂ ((extChartAt (I₁.prod I₂) (x₀, y₀)).symm p)) := rfl

end UpdateRule

section IntrinsicJacobian

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Intrinsic block Jacobian operator on `T_{xStar} M₁ × T_{yStar} M₂` (`eq:intrinsicJac`, lines
509–515):
```
  [ I + ∇_x v₁(xStar, yStar)    D_y v₁(xStar, yStar)     ]
  [ D_x v₂(xStar, yStar)        I + ∇_y v₂(xStar, yStar) ]
```
-/
def dtStarBlock
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (xStar : M₁) (yStar : M₂) :
    (TangentSpace I₁ xStar × TangentSpace I₂ yStar) →L[ℝ]
      (TangentSpace I₁ xStar × TangentSpace I₂ yStar) :=
  let D₁₁ : TangentSpace I₁ xStar →L[ℝ] TangentSpace I₁ xStar :=
    ContinuousLinearMap.id ℝ _ + leviCivitaConnection I₁ M₁ (fun x ↦ v₁ x yStar) xStar
  let D₁₂ : TangentSpace I₂ yStar →L[ℝ] TangentSpace I₁ xStar :=
    partialDerivY I₁ I₂ v₁ xStar yStar
  let D₂₁ : TangentSpace I₁ xStar →L[ℝ] TangentSpace I₂ yStar :=
    partialDerivX I₁ I₂ v₂ xStar yStar
  let D₂₂ : TangentSpace I₂ yStar →L[ℝ] TangentSpace I₂ yStar :=
    ContinuousLinearMap.id ℝ _ + leviCivitaConnection I₂ M₂ (v₂ xStar) yStar
  (D₁₁.comp (ContinuousLinearMap.fst ℝ _ _) +
    D₁₂.comp (ContinuousLinearMap.snd ℝ _ _)).prod
    (D₂₁.comp (ContinuousLinearMap.fst ℝ _ _) +
      D₂₂.comp (ContinuousLinearMap.snd ℝ _ _))

@[simp]
theorem dtStarBlock_apply
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (xStar : M₁) (yStar : M₂) (δ : TangentSpace I₁ xStar) (η : TangentSpace I₂ yStar) :
    dtStarBlock I₁ I₂ v₁ v₂ xStar yStar (δ, η) =
      (δ + leviCivitaConnection I₁ M₁ (fun x ↦ v₁ x yStar) xStar δ +
          partialDerivY I₁ I₂ v₁ xStar yStar η,
        partialDerivX I₁ I₂ v₂ xStar yStar δ +
          (η + leviCivitaConnection I₂ M₂ (v₂ xStar) yStar η)) := rfl

/-- The intrinsic Jacobian `DT*` (`eq:intrinsicJac`) as an endomorphism of the product tangent
space `TangentSpace (I₁.prod I₂) (xStar, yStar)`. -/
def dtStar
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (xStar : M₁) (yStar : M₂) :
    TangentSpace (I₁.prod I₂) (xStar, yStar) →L[ℝ]
      TangentSpace (I₁.prod I₂) (xStar, yStar) :=
  (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toContinuousLinearMap ∘L
    dtStarBlock I₁ I₂ v₁ v₂ xStar yStar ∘L
    (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).toContinuousLinearMap

theorem dtStar_apply
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (xStar : M₁) (yStar : M₂) (w : TangentSpace (I₁.prod I₂) (xStar, yStar)) :
    dtStar I₁ I₂ v₁ v₂ xStar yStar w =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm
        (dtStarBlock I₁ I₂ v₁ v₂ xStar yStar
          (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar) w)) := rfl

private lemma tangentSpaceCastModel_chartTangentBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    tangentSpaceCastModel I x (chartTangentBasis I x i) = Module.finBasis ℝ E i := by
  rw [chartTangentBasis_apply, chartLocalFrame_eq_symmL,
    TauCeti.Manifold.symmL_trivializationAt_self]; rfl

private lemma basis_repr_tangentSpaceCastModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x : M) (w : TangentSpace I x) (i : Fin (Module.finrank ℝ E)) :
    (Module.finBasis ℝ E).repr (tangentSpaceCastModel I x w) i =
      (chartTangentBasis I x).repr w i := by
  let b := chartTangentBasis I x
  have hsum : tangentSpaceCastModel I x w =
      Finsupp.linearCombination ℝ (Module.finBasis ℝ E) (b.repr w) := by
    conv_lhs => rw [← b.sum_repr w]
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℝ (Module.finBasis ℝ E i)), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, tangentSpaceCastModel_chartTangentBasis]
  rw [hsum, Basis.repr_linearCombination]

/-- Matrix of `dtStarBlock` in the product chart tangent basis `b₁.prod b₂` (`eq:intrinsicJac`). -/
theorem dtStarBlock_toMatrix_eq_fromBlocks
    (v₁ : (x : M₁) → M₂ → TangentSpace I₁ x)
    (v₂ : M₁ → (y : M₂) → TangentSpace I₂ y)
    (xStar : M₁) (yStar : M₂) :
    LinearMap.toMatrix
        ((chartTangentBasis I₁ xStar).prod (chartTangentBasis I₂ yStar))
        ((chartTangentBasis I₁ xStar).prod (chartTangentBasis I₂ yStar))
        (dtStarBlock I₁ I₂ v₁ v₂ xStar yStar).toLinearMap =
      Matrix.fromBlocks
        (1 + LinearMap.toMatrix (chartTangentBasis I₁ xStar) (chartTangentBasis I₁ xStar)
          (leviCivitaConnection I₁ M₁ (fun x ↦ v₁ x yStar) xStar).toLinearMap)
        (LinearMap.toMatrix (chartTangentBasis I₂ yStar) (chartTangentBasis I₁ xStar)
          (partialDerivY I₁ I₂ v₁ xStar yStar).toLinearMap)
        (LinearMap.toMatrix (chartTangentBasis I₁ xStar) (chartTangentBasis I₂ yStar)
          (partialDerivX I₁ I₂ v₂ xStar yStar).toLinearMap)
        (1 + LinearMap.toMatrix (chartTangentBasis I₂ yStar) (chartTangentBasis I₂ yStar)
          (leviCivitaConnection I₂ M₂ (v₂ xStar) yStar).toLinearMap) := by
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Basis.repr_self,
      Finsupp.single_apply, eq_comm]

section RetractionIndependence

variable [I₁.Boundaryless] [I₂.Boundaryless]

private lemma covariantDerivative_chart_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {s : (x : M) → TangentSpace I x} {x₀ : M}
    (hs0 : s x₀ = 0) (hs_md : MDiffAt (T% s) x₀)
    (hg_md : MDifferentiableAt I 𝓘(ℝ, E)
      (fun x ↦ (trivializationAt E (TangentSpace I) x₀ ⟨x, s x⟩).2) x₀)
    (du : E) :
    mvfderiv I (fun x ↦ (trivializationAt E (TangentSpace I) x₀ ⟨x, s x⟩).2) x₀
        ((tangentSpaceCastModel I x₀).symm du) =
      tangentSpaceCastModel I x₀
        (leviCivitaConnection I M s x₀ ((tangentSpaceCastModel I x₀).symm du)) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let g : M → E := fun x ↦ (e ⟨x, s x⟩).2
  have heq_sec : (fun x ↦ e.symm x (g x)) =ᶠ[𝓝 x₀] s := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    exact e.symm_apply_apply_mk hx (s x)
  have hsymm_md : MDiffAt (T% (fun x ↦ e.symm x (g x))) x₀ :=
    hs_md.congr_of_eventuallyEq (heq_sec.mono fun x hx ↦ by simp only [hx])
  have hcov : IsCovariantDerivativeOn E (leviCivitaConnection I M) e.baseSet :=
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.mono (Set.subset_univ _)
  have hcongr := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hsymm_md hs_md Filter.univ_mem heq_sec
  have hg0 : (e ⟨x₀, s x₀⟩).2 = 0 := by
    rw [hs0, e.apply_eq_prod_continuousLinearEquivAt ℝ x₀ hx₀ 0, map_zero]
  have hcov_du := covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E) hcov hx₀ hg_md du
  rw [hcongr, hg0, map_zero, zero_apply, add_zero] at hcov_du
  have hsymm_eq : e.symm x₀ du = (tangentSpaceCastModel I x₀).symm du := by
    rw [TangentBundle.trivializationAt_symm_apply_self x₀ du]; rfl
  have hmv_eq : e.symm x₀ (mvfderiv I g x₀ ((tangentSpaceCastModel I x₀).symm du)) =
      (tangentSpaceCastModel I x₀).symm
        (mvfderiv I g x₀ ((tangentSpaceCastModel I x₀).symm du)) := by
    rw [TangentBundle.trivializationAt_symm_apply_self x₀]; rfl
  rw [hsymm_eq, hmv_eq] at hcov_du
  have hcast := congrArg (tangentSpaceCastModel I x₀) hcov_du
  rw [(tangentSpaceCastModel I x₀).apply_symm_apply] at hcast
  exact hcast.symm

private lemma mvfderiv_trivialization_comp_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (x₀ : M) {g : N → TangentSpace I x₀} {y₀ : N}
    (hg_md : MDifferentiableAt J 𝓘(ℝ, E)
      (fun y ↦ (trivializationAt E (TangentSpace I) x₀ ⟨x₀, g y⟩).2) y₀)
    (w : TangentSpace J y₀) :
    mvfderiv J (fun y ↦ (trivializationAt E (TangentSpace I) x₀ ⟨x₀, g y⟩).2) y₀ w =
      tangentSpaceCastModel I x₀ (mvfderiv J g y₀ w) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let τ : TangentSpace I x₀ ≃L[ℝ] E := e.continuousLinearEquivAt ℝ x₀ hx₀
  have hg_eq : (fun y ↦ (e ⟨x₀, g y⟩).2) = fun y ↦ τ (g y) := funext fun y ↦
    congrArg Prod.snd (e.apply_eq_prod_continuousLinearEquivAt ℝ x₀ hx₀ (g y))
  have hg_diff : MDifferentiableAt J 𝓘(ℝ, TangentSpace I x₀) g y₀ := by
    rw [show g = fun y ↦ τ.symm (e ⟨x₀, g y⟩).2 by
      ext y; rw [congrFun hg_eq y, τ.symm_apply_apply]]
    exact τ.symm.toContinuousLinearMap.mdifferentiableAt.comp y₀ hg_md
  have hg_eq' : (fun y ↦ (e ⟨x₀, g y⟩).2) = τ.toContinuousLinearMap ∘ g := hg_eq
  have hmv := ContinuousLinearMap.mvfderiv_comp_apply τ.toContinuousLinearMap hg_diff w
  rw [← hg_eq'] at hmv
  have h1 : (τ : TangentSpace I x₀ →L[ℝ] E) = e.continuousLinearMapAt ℝ x₀ :=
    e.coe_continuousLinearEquivAt_eq' hx₀
  rw [hmv, h1, TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl

/-- Chart Fréchet derivative of `simultaneousUpdate` at `(uStar, wStar)` (`eqs. (2007)–(2015)`):
independent of the retractions `R₁`, `R₂` and conjugate to `dtStar`. -/
theorem hasFDerivAt_chartSimultaneousUpdate
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hv₁_md : MDifferentiableAt (I₁.prod I₂) I₁.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2)) (xStar, yStar))
    (hv₂_md : MDifferentiableAt (I₁.prod I₂) I₂.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2)) (xStar, yStar)) :
    HasFDerivAt (chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar)
      ((tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar)).toContinuousLinearMap ∘L
        dtStar I₁ I₂ v₁ v₂ xStar yStar ∘L
        (tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar)).symm.toContinuousLinearMap)
      (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar) := by
  let c₁ := extChartAt I₁ xStar
  let c₂ := extChartAt I₂ yStar
  let uStar : E₁ := c₁ xStar
  let wStar : E₂ := c₂ yStar
  let e₁ := trivializationAt E₁ (TangentSpace I₁) xStar
  let e₂ := trivializationAt E₂ (TangentSpace I₂) yStar
  have hx₁ : xStar ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' xStar
  have hy₂ : yStar ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' yStar
  let g₁ : M₁ × M₂ → E₁ := fun z ↦ (e₁ ⟨z.1, v₁ z.1 z.2⟩).2
  let g₂ : M₁ × M₂ → E₂ := fun z ↦ (e₂ ⟨z.2, v₂ z.1 z.2⟩).2
  have hg₁_md : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, E₁) g₁ (xStar, yStar) :=
    ((e₁.mdifferentiableAt_totalSpace_iff I₁
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2))
      (e₁.mem_source.mpr hx₁)).mp hv₁_md).2
  have hg₂_md : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, E₂) g₂ (xStar, yStar) :=
    ((e₂.mdifferentiableAt_totalSpace_iff I₂
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2))
      (e₂.mem_source.mpr hy₂)).mp hv₂_md).2
  have hcv₁_eq : chartVec₁ I₁ I₂ v₁ xStar yStar =
      g₁ ∘ (extChartAt (I₁.prod I₂) (xStar, yStar)).symm := by
    ext p; dsimp only [chartVec₁]; rw [extChartAt_prod]; rfl
  have hcv₂_eq : chartVec₂ I₁ I₂ v₂ xStar yStar =
      g₂ ∘ (extChartAt (I₁.prod I₂) (xStar, yStar)).symm := by
    ext p; dsimp only [chartVec₂]; rw [extChartAt_prod]; rfl
  have hcv₁_diff : DifferentiableAt ℝ (chartVec₁ I₁ I₂ v₁ xStar yStar) (uStar, wStar) := by
    rw [hcv₁_eq]; simpa only [extChartAt_prod, PartialEquiv.prod_coe] using
      hg₁_md.differentiableAt_comp_extChartAt_symm
  have hcv₂_diff : DifferentiableAt ℝ (chartVec₂ I₁ I₂ v₂ xStar yStar) (uStar, wStar) := by
    rw [hcv₂_eq]; simpa only [extChartAt_prod, PartialEquiv.prod_coe] using
      hg₂_md.differentiableAt_comp_extChartAt_symm
  have hev : chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar =ᶠ[𝓝 (uStar, wStar)]
      fun p : E₁ × E₂ ↦
        (chartRetract I₁ R₁ xStar (p.1, chartVec₁ I₁ I₂ v₁ xStar yStar p),
         chartRetract I₂ R₂ yStar (p.2, chartVec₂ I₁ I₂ v₂ xStar yStar p)) := by
    have hm₁ : {p : E₁ × E₂ | c₁.symm p.1 ∈ e₁.baseSet} ∈ 𝓝 (uStar, wStar) :=
      ((continuousAt_extChartAt_symm (I := I₁) xStar).comp_of_eq
        (continuousAt_fst : ContinuousAt Prod.fst (uStar, wStar)) rfl).preimage_mem_nhds
        (e₁.open_baseSet.mem_nhds (by
          dsimp only [Function.comp_def]
          rw [(extChartAt I₁ xStar).left_inv (mem_extChartAt_source xStar)]
          exact hx₁))
    have hm₂ : {p : E₁ × E₂ | c₂.symm p.2 ∈ e₂.baseSet} ∈ 𝓝 (uStar, wStar) :=
      ((continuousAt_extChartAt_symm (I := I₂) yStar).comp_of_eq
        (continuousAt_snd : ContinuousAt Prod.snd (uStar, wStar)) rfl).preimage_mem_nhds
        (e₂.open_baseSet.mem_nhds (by
          dsimp only [Function.comp_def]
          rw [(extChartAt I₂ yStar).left_inv (mem_extChartAt_source yStar)]
          exact hy₂))
    filter_upwards [hm₁, hm₂] with p hp₁ hp₂
    dsimp only [chartSimultaneousUpdate, simultaneousUpdate, chartRetract, chartVec₁, chartVec₂]
    rw [extChartAt_prod]
    simp only [PartialEquiv.prod_symm, PartialEquiv.prod_coe]
    congr 2
    · change R₁ (c₁.symm p.1) (v₁ (c₁.symm p.1) (c₂.symm p.2)) = _
      rw [e₁.symmL_apply hp₁, e₁.symm_apply_apply_mk hp₁]
    · change R₂ (c₂.symm p.2) (v₂ (c₁.symm p.1) (c₂.symm p.2)) = _
      rw [e₂.symmL_apply hp₂, e₂.symm_apply_apply_mk hp₂]
  have hcv₁0 : chartVec₁ I₁ I₂ v₁ xStar yStar (uStar, wStar) = 0 := by
    dsimp only [chartVec₁, uStar, wStar]
    rw [c₁.left_inv (mem_extChartAt_source xStar), c₂.left_inv (mem_extChartAt_source yStar),
      hv₁0, e₁.apply_eq_prod_continuousLinearEquivAt ℝ xStar hx₁ 0, map_zero]
  have hcv₂0 : chartVec₂ I₁ I₂ v₂ xStar yStar (uStar, wStar) = 0 := by
    dsimp only [chartVec₂, uStar, wStar]
    rw [c₁.left_inv (mem_extChartAt_source xStar), c₂.left_inv (mem_extChartAt_source yStar),
      hv₂0, e₂.apply_eq_prod_continuousLinearEquivAt ℝ yStar hy₂ 0, map_zero]
  have hr₁ : HasFDerivAt (chartRetract I₁ R₁ xStar)
      (ContinuousLinearMap.fst ℝ E₁ E₁ + ContinuousLinearMap.snd ℝ E₁ E₁)
      (uStar, chartVec₁ I₁ I₂ v₁ xStar yStar (uStar, wStar)) := by
    rw [hcv₁0]; exact hasFDerivAt_chartRetract_zero I₁ hR₁ xStar
  have hr₂ : HasFDerivAt (chartRetract I₂ R₂ yStar)
      (ContinuousLinearMap.fst ℝ E₂ E₂ + ContinuousLinearMap.snd ℝ E₂ E₂)
      (wStar, chartVec₂ I₁ I₂ v₂ xStar yStar (uStar, wStar)) := by
    rw [hcv₂0]; exact hasFDerivAt_chartRetract_zero I₂ hR₂ yStar
  have hcomp₁ := hr₁.comp (uStar, wStar) (hasFDerivAt_fst.prodMk hcv₁_diff.hasFDerivAt)
  have hcomp₂ := hr₂.comp (uStar, wStar) (hasFDerivAt_snd.prodMk hcv₂_diff.hasFDerivAt)
  refine (hcomp₁.prodMk hcomp₂).congr_of_eventuallyEq hev |>.congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  rcases p with ⟨du, dw⟩
  have hpt : (uStar, wStar) = extChartAt (I₁.prod I₂) (xStar, yStar) (xStar, yStar) := by
    rw [extChartAt_prod]; rfl
  have hmv₁ : fderiv ℝ (chartVec₁ I₁ I₂ v₁ xStar yStar) (uStar, wStar) (du, dw) =
      mvfderiv (I₁.prod I₂) g₁ (xStar, yStar)
        ((tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar)).symm (du, dw)) := by
    rw [hcv₁_eq, hpt, ← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
  have hmv₂ : fderiv ℝ (chartVec₂ I₁ I₂ v₂ xStar yStar) (uStar, wStar) (du, dw) =
      mvfderiv (I₁.prod I₂) g₂ (xStar, yStar)
        ((tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar)).symm (du, dw)) := by
    rw [hcv₂_eq, hpt, ← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
  have hx_map : MDifferentiableAt I₁ (I₁.prod I₂) (fun x ↦ (x, yStar)) xStar :=
    mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := yStar))
  have hy_map : MDifferentiableAt I₂ (I₁.prod I₂) (fun y ↦ (xStar, y)) yStar :=
    (mdifferentiableAt_const (c := xStar)).prodMk mdifferentiableAt_id
  have hv₁_x : MDiffAt (T% (fun x ↦ v₁ x yStar)) xStar := hv₁_md.comp xStar hx_map
  have hv₂_y : MDiffAt (T% (v₂ xStar)) yStar := hv₂_md.comp yStar hy_map
  have hg₁_x : MDifferentiableAt I₁ 𝓘(ℝ, E₁) (fun x ↦ g₁ (x, yStar)) xStar := by
    change MDifferentiableAt I₁ 𝓘(ℝ, E₁) (g₁ ∘ fun x ↦ (x, yStar)) xStar
    exact hg₁_md.comp xStar hx_map
  have hg₁_y : MDifferentiableAt I₂ 𝓘(ℝ, E₁) (fun y ↦ g₁ (xStar, y)) yStar := by
    change MDifferentiableAt I₂ 𝓘(ℝ, E₁) (g₁ ∘ fun y ↦ (xStar, y)) yStar
    exact hg₁_md.comp yStar hy_map
  have hg₂_x : MDifferentiableAt I₁ 𝓘(ℝ, E₂) (fun x ↦ g₂ (x, yStar)) xStar := by
    change MDifferentiableAt I₁ 𝓘(ℝ, E₂) (g₂ ∘ fun x ↦ (x, yStar)) xStar
    exact hg₂_md.comp xStar hx_map
  have hg₂_y : MDifferentiableAt I₂ 𝓘(ℝ, E₂) (fun y ↦ g₂ (xStar, y)) yStar := by
    change MDifferentiableAt I₂ 𝓘(ℝ, E₂) (g₂ ∘ fun y ↦ (xStar, y)) yStar
    exact hg₂_md.comp yStar hy_map
  have h11 := covariantDerivative_chart_zero I₁ (s := fun x ↦ v₁ x yStar) hv₁0 hv₁_x hg₁_x du
  have h12 := mvfderiv_trivialization_comp_eq I₁ I₂ xStar hg₁_y
    ((tangentSpaceCastModel I₂ yStar).symm dw)
  have h21 := mvfderiv_trivialization_comp_eq I₂ I₁ yStar hg₂_x
    ((tangentSpaceCastModel I₁ xStar).symm du)
  have h22 := covariantDerivative_chart_zero I₂ (s := v₂ xStar) hv₂0 hv₂_y hg₂_y dw
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe]
  rw [hmv₁, hmv₂, hg₁_md.mvfderiv_prod_eq_add_apply, hg₂_md.mvfderiv_prod_eq_add_apply]
  change (du + (mvfderiv I₁ (fun x ↦ g₁ (x, yStar)) xStar
          ((tangentSpaceCastModel I₁ xStar).symm du) +
        mvfderiv I₂ (fun y ↦ g₁ (xStar, y)) yStar ((tangentSpaceCastModel I₂ yStar).symm dw)),
      dw + (mvfderiv I₁ (fun x ↦ g₂ (x, yStar)) xStar
          ((tangentSpaceCastModel I₁ xStar).symm du) +
        mvfderiv I₂ (fun y ↦ g₂ (xStar, y)) yStar
          ((tangentSpaceCastModel I₂ yStar).symm dw))) = _
  rw [h11, h12, h21, h22]
  ext
  · rw [tangentSpaceCastModel_prod_fst, dtStar_apply, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply]
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, partialDerivY_def]; abel
  · rw [tangentSpaceCastModel_prod_snd, dtStar_apply, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply]
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply, partialDerivX_def]; abel

/-- **Retraction independence of `DT*` (`subs:spJac`, `eqs. (509)–(515)`, `eqs. (2007)–(2015)`)**:
for any manifold retractions `R₁`, `R₂` and vector fields `v₁`, `v₂` vanishing and bundle-
differentiable at `(xStar, yStar)`, the tangent map of `simultaneousUpdate R₁ R₂ v₁ v₂` at
`(xStar, yStar)` equals `dtStar I₁ I₂ v₁ v₂ xStar yStar`. -/
theorem hasMFDerivAt_simultaneousUpdate
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hv₁_md : MDifferentiableAt (I₁.prod I₂) I₁.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2)) (xStar, yStar))
    (hv₂_md : MDifferentiableAt (I₁.prod I₂) I₂.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2)) (xStar, yStar)) :
    HasMFDerivAt (I₁.prod I₂) (I₁.prod I₂) (simultaneousUpdate R₁ R₂ v₁ v₂) (xStar, yStar)
      (dtStar I₁ I₂ v₁ v₂ xStar yStar) := by
  have hcont := continuousAt_simultaneousUpdate hR₁ hR₂ hv₁0 hv₂0
    hv₁_md.continuousAt hv₂_md.continuousAt
  have hfixed : simultaneousUpdate R₁ R₂ v₁ v₂ (xStar, yStar) = (xStar, yStar) :=
    simultaneousUpdate_fixed hR₁ hR₂ hv₁0 hv₂0
  have hchart := hasFDerivAt_chartSimultaneousUpdate I₁ I₂ hR₁ hR₂ hv₁0 hv₂0 hv₁_md hv₂_md
  refine ⟨hcont, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ]
  have hwr : writtenInExtChartAt (I₁.prod I₂) (I₁.prod I₂) (xStar, yStar)
      (simultaneousUpdate R₁ R₂ v₁ v₂) =
      chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar := by
    funext p
    dsimp only [writtenInExtChartAt, chartSimultaneousUpdate, Function.comp_apply]
    rw [hfixed]
  rw [hwr]
  have hpt : extChartAt (I₁.prod I₂) (xStar, yStar) (xStar, yStar) =
      (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar) := by
    rw [extChartAt_prod]; rfl
  rw [hpt]
  refine hchart.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hfixed]; rfl

/-- The Fréchet derivative of `chartSimultaneousUpdate` at `(uStar, wStar)` in the product model
basis `(Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)` equals the block matrix of
`dtStarBlock`. -/
theorem toMatrix_fderiv_chartSimultaneousUpdate_eq
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hv₁_md : MDifferentiableAt (I₁.prod I₂) I₁.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2)) (xStar, yStar))
    (hv₂_md : MDifferentiableAt (I₁.prod I₂) I₂.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2)) (xStar, yStar)) :
    LinearMap.toMatrix
        ((Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂))
        ((Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂))
        (fderiv ℝ (chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar)
          (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar)).toLinearMap =
      LinearMap.toMatrix
        ((chartTangentBasis I₁ xStar).prod (chartTangentBasis I₂ yStar))
        ((chartTangentBasis I₁ xStar).prod (chartTangentBasis I₂ yStar))
        (dtStarBlock I₁ I₂ v₁ v₂ xStar yStar).toLinearMap := by
  rw [(hasFDerivAt_chartSimultaneousUpdate I₁ I₂ hR₁ hR₂ hv₁0 hv₂0 hv₁_md hv₂_md).fderiv]
  ext (i | i) (j | j) <;>
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Basis.prod_apply,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, Basis.prod_repr_inl, Basis.prod_repr_inr, dtStar_apply,
      dtStarBlock_apply]
  · rw [tangentSpaceCastModel_prod_fst, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply, basis_repr_tangentSpaceCastModel,
      ← tangentSpaceCastModel_chartTangentBasis I₁ xStar j,
      ContinuousLinearEquiv.symm_apply_apply, map_zero]
  · rw [tangentSpaceCastModel_prod_fst, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply, basis_repr_tangentSpaceCastModel,
      ← tangentSpaceCastModel_chartTangentBasis I₂ yStar j,
      ContinuousLinearEquiv.symm_apply_apply, map_zero]
  · rw [tangentSpaceCastModel_prod_snd, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply, basis_repr_tangentSpaceCastModel,
      ← tangentSpaceCastModel_chartTangentBasis I₁ xStar j,
      ContinuousLinearEquiv.symm_apply_apply, map_zero]
  · rw [tangentSpaceCastModel_prod_snd, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceProdEquiv_cast_symm, dtStarBlock_apply, basis_repr_tangentSpaceCastModel,
      ← tangentSpaceCastModel_chartTangentBasis I₂ yStar j,
      ContinuousLinearEquiv.symm_apply_apply, map_zero]

/-- Matrix similarity between the matrix of `dtStar` in any basis `B` of
`TangentSpace (I₁.prod I₂) (xStar, yStar)` and the block Jacobian matrix of
`chartSimultaneousUpdate` (`eqs. (2007)–(2015)`, lines 2017–2041). -/
theorem dtStar_matrix_eq
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hv₁_md : MDifferentiableAt (I₁.prod I₂) I₁.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2)) (xStar, yStar))
    (hv₂_md : MDifferentiableAt (I₁.prod I₂) I₂.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2)) (xStar, yStar))
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Basis κ ℝ (TangentSpace (I₁.prod I₂) (xStar, yStar))) :
    let B_prod := ((chartTangentBasis I₁ xStar).prod (chartTangentBasis I₂ yStar)).map
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toLinearEquiv
    let eB := (Module.finBasis ℝ E₁).prod (Module.finBasis ℝ E₂)
    LinearMap.toMatrix B B (dtStar I₁ I₂ v₁ v₂ xStar yStar).toLinearMap =
      B.toMatrix B_prod *
        LinearMap.toMatrix eB eB
          (fderiv ℝ (chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar)
            (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar)).toLinearMap *
        B_prod.toMatrix B ∧
      B.toMatrix B_prod * B_prod.toMatrix B = 1 ∧
      B_prod.toMatrix B * B.toMatrix B_prod = 1 := by
  intro B_prod eB
  have hmat_dt : LinearMap.toMatrix B_prod B_prod (dtStar I₁ I₂ v₁ v₂ xStar yStar).toLinearMap =
      LinearMap.toMatrix eB eB
        (fderiv ℝ (chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar)
          (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar)).toLinearMap := by
    rw [toMatrix_fderiv_chartSimultaneousUpdate_eq I₁ I₂ hR₁ hR₂ hv₁0 hv₂0 hv₁_md hv₂_md]
    ext (i | i) (j | j) <;> simp [B_prod, LinearMap.toMatrix_apply, dtStar_apply]
  refine ⟨?_, B.toMatrix_mul_toMatrix_flip B_prod, B_prod.toMatrix_mul_toMatrix_flip B⟩
  rw [← hmat_dt]
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix B B_prod B B_prod
    (dtStar I₁ I₂ v₁ v₂ xStar yStar).toLinearMap).symm

end RetractionIndependence

end IntrinsicJacobian

end SimultaneousUpdate

/-! ### 3. Operator Spectral Radius and Ortega–Rheinboldt Adapted Norm -/

section SpectralRadius

section General

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The spectral radius of a continuous linear endomorphism `T : V →L[ℝ] V`, defined via the
Gelfand formula `gelfandRadius T = lim_{k → ∞} ‖T ^ k‖^{1/k}`. -/
def opSpectralRadius (T : V →L[ℝ] V) : ℝ := gelfandRadius T

theorem opSpectralRadius_def (T : V →L[ℝ] V) : opSpectralRadius T = gelfandRadius T := rfl

theorem opSpectralRadius_nonneg (T : V →L[ℝ] V) : 0 ≤ opSpectralRadius T := gelfandRadius_nonneg T

private lemma clm_conj_pow (P : V ≃L[ℝ] W) (T : V →L[ℝ] V) (n : ℕ) :
    (P.toContinuousLinearMap ∘L T ∘L P.symm.toContinuousLinearMap) ^ n =
      P.toContinuousLinearMap ∘L (T ^ n) ∘L P.symm.toContinuousLinearMap := by
  induction n with
  | zero => ext w; simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; ext w; simp

/-- Similarity invariance of `opSpectralRadius` under conjugation by a continuous linear
equivalence `P : V ≃L[ℝ] W`. -/
theorem opSpectralRadius_conj (P : V ≃L[ℝ] W) (T : V →L[ℝ] V) :
    opSpectralRadius (P.toContinuousLinearMap ∘L T ∘L P.symm.toContinuousLinearMap) =
      opSpectralRadius T := by
  let S : W →L[ℝ] W := P.toContinuousLinearMap ∘L T ∘L P.symm.toContinuousLinearMap
  have hST : ∀ n : ℕ, ‖S ^ n‖ ≤
      (‖P.toContinuousLinearMap‖ * ‖P.symm.toContinuousLinearMap‖) * ‖T ^ n‖ := fun n ↦ by
    rw [clm_conj_pow]
    calc ‖P.toContinuousLinearMap ∘L (T ^ n) ∘L P.symm.toContinuousLinearMap‖
        ≤ ‖P.toContinuousLinearMap‖ * ‖(T ^ n) ∘L P.symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P.toContinuousLinearMap‖ * (‖T ^ n‖ * ‖P.symm.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖P.toContinuousLinearMap‖ * ‖P.symm.toContinuousLinearMap‖) * ‖T ^ n‖ := by ring
  have hTS : ∀ n : ℕ, ‖T ^ n‖ ≤
      (‖P.symm.toContinuousLinearMap‖ * ‖P.toContinuousLinearMap‖) * ‖S ^ n‖ := fun n ↦ by
    have hinv : T ^ n = P.symm.toContinuousLinearMap ∘L (S ^ n) ∘L P.toContinuousLinearMap := by
      rw [clm_conj_pow]; ext v; simp
    rw [hinv]
    calc ‖P.symm.toContinuousLinearMap ∘L (S ^ n) ∘L P.toContinuousLinearMap‖
        ≤ ‖P.symm.toContinuousLinearMap‖ * ‖(S ^ n) ∘L P.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P.symm.toContinuousLinearMap‖ * (‖S ^ n‖ * ‖P.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖P.symm.toContinuousLinearMap‖ * ‖P.toContinuousLinearMap‖) * ‖S ^ n‖ := by ring
  exact le_antisymm (gelfandRadius_le_of_norm_pow_le _ hST)
    (gelfandRadius_le_of_norm_pow_le _ hTS)

/-- **Ortega–Rheinboldt adapted norm (`Section 10.1.3`, `lines 1858–1864`)**: whenever
`opSpectralRadius T < r₀` with `0 < r₀`, there exists `N > 0` and an equivalent norm
`n u := ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖` on `V` satisfying `n (T u) ≤ r₀ * n u`
for all `u : V`. -/
theorem exists_adapted_norm_of_opSpectralRadius_lt (T : V →L[ℝ] V) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hρ : opSpectralRadius T < r₀) :
    ∃ (N : ℕ) (_ : 0 < N) (c₂ : ℝ), 1 ≤ c₂ ∧
      let n : V → ℝ := fun u ↦ ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖
      n 0 = 0 ∧
      (∀ u v : V, n (u + v) ≤ n u + n v) ∧
      (∀ (a : ℝ) (u : V), n (a • u) = |a| * n u) ∧
      (∀ u : V, ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖) ∧
      (∀ u : V, n (T u) ≤ r₀ * n u) := by
  have hev := (tendsto_gelfandRadius T).eventually_lt_const hρ
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let M : ℕ := N₀
  let N : ℕ := M + 1
  have hN_pos : 0 < N := Nat.succ_pos M
  have hN_lt : ‖T ^ N‖ ^ (N : ℝ)⁻¹ < r₀ := hN₀ N (Nat.le_succ M)
  have hpow_lt : ‖T ^ N‖ < r₀ ^ N := by
    have h1 := Real.rpow_lt_rpow (by positivity) hN_lt (by positivity : (0 : ℝ) < (N : ℝ))
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (by positivity), Real.rpow_one,
      Real.rpow_natCast] at h1
  let c₂ : ℝ := max 1 (∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖T ^ (k : ℕ)‖)
  refine ⟨N, hN_pos, c₂, le_max_left _ _, by simp, ?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only
    calc ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) (u + v)‖
        ≤ ∑ k : Fin N, (r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖ +
            r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) v‖) := Finset.sum_le_sum fun k _ ↦ by
          rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = _ := Finset.sum_add_distrib
  · intro a u; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs]; ring
  · intro u; refine ⟨?_, ?_⟩
    · have h0 : ‖u‖ = r₀⁻¹ ^ ((⟨0, hN_pos⟩ : Fin N) : ℕ) *
          ‖(T ^ ((⟨0, hN_pos⟩ : Fin N) : ℕ)) u‖ := by simp
      rw [h0]
      exact Finset.single_le_sum (f := fun k : Fin N ↦ r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖)
        (fun k _ ↦ by positivity) (Finset.mem_univ (⟨0, hN_pos⟩ : Fin N))
    · calc ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖
          ≤ ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * (‖T ^ (k : ℕ)‖ * ‖u‖) := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left ((T ^ (k : ℕ)).le_opNorm u) (by positivity)
        _ = (∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖T ^ (k : ℕ)‖) * ‖u‖ := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
        _ ≤ c₂ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
  · intro u
    let f : ℕ → ℝ := fun j ↦ r₀⁻¹ ^ j * ‖(T ^ j) u‖
    have hinv_mul : r₀⁻¹ * (∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) (T u)‖) =
        ∑ k : Fin N, f (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : (T ^ (k : ℕ)) (T u) = (T ^ ((k : ℕ) + 1)) u := by rw [pow_succ]; rfl
      rw [hpow]; dsimp only [f]; rw [pow_succ']; ring
    have htail : f N ≤ f 0 := by
      dsimp only [f]; rw [pow_zero, pow_zero, one_mul, one_apply_eq_self]
      calc r₀⁻¹ ^ N * ‖(T ^ N) u‖
          ≤ r₀⁻¹ ^ N * (‖T ^ N‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((T ^ N).le_opNorm u) (by positivity)
        _ ≤ r₀⁻¹ ^ N * (r₀ ^ N * ‖u‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_lt.le (norm_nonneg u)) (by positivity)
        _ = (r₀⁻¹ * r₀) ^ N * ‖u‖ := by rw [mul_pow]; ring
        _ = ‖u‖ := by rw [inv_mul_cancel₀ hr₀.ne', one_pow, one_mul]
    have hsplit1 : (∑ k : Fin (M + 1), f (k + 1)) = (∑ k : Fin M, f (k + 1)) + f N := by
      simpa [N] using Fin.sum_univ_castSucc (fun k : Fin (M + 1) ↦ f ((k : ℕ) + 1))
    have hsplit2 : (∑ k : Fin (M + 1), f k) = f 0 + ∑ k : Fin M, f (k + 1) := by
      simpa using Fin.sum_univ_succ (fun k : Fin (M + 1) ↦ f (k : ℕ))
    have hsum_le : r₀⁻¹ * (∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) (T u)‖) ≤
        ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(T ^ (k : ℕ)) u‖ := by
      rw [hinv_mul]; change ∑ k : Fin (M + 1), f (k + 1) ≤ ∑ k : Fin (M + 1), f k
      rw [hsplit1, hsplit2]; linarith
    simpa [mul_comm] using (inv_mul_le_iff₀ hr₀).mp hsum_le

end General

section MatrixSpectrum

open scoped Matrix.Norms.L2Operator

/-- On any finite-dimensional real normed space `V` with basis `b : Basis ι ℝ V`,
`opSpectralRadius T` equals the complex `spectralRadius` of the matrix representation of `T`
in `b`. -/
theorem opSpectralRadius_eq_spectralRadius_toMatrix
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (T : V →L[ℝ] V) :
    opSpectralRadius T =
      (spectralRadius ℂ ((LinearMap.toMatrix b b T.toLinearMap).map (algebraMap ℝ ℂ))).toReal := by
  let A : Matrix ι ι ℝ := LinearMap.toMatrix b b T.toLinearMap
  let Ac : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  rw [opSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius Ac,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg Ac)]
  let Ψ : (V →L[ℝ] V) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun S ↦ (LinearMap.toMatrix b b S.toLinearMap).map (algebraMap ℝ ℂ)
      map_add' := fun S₁ S₂ ↦ by simp [map_add, Matrix.map_add]
      map_smul' := fun c S ↦ by ext i j; simp [LinearMap.toMatrix_apply, map_smul] }
  let Θ : Matrix ι ι ℂ →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun M ↦ ((LinearMap.toMatrix b b).symm (M.map Complex.re)).toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by
        ext v; simp [show (M₁ + M₂).map Complex.re = M₁.map Complex.re + M₂.map Complex.re by
          ext i j; simp]
      map_smul' := fun c M ↦ by
        ext v; simp [show (c • M).map Complex.re = c • M.map Complex.re by ext i j; simp] }
  have hΨ_pow : ∀ n : ℕ, Ψ (T ^ n) = Ac ^ n := fun n ↦ by
    induction n with
    | zero => ext i j; simp [Ψ, Ac, A, LinearMap.toMatrix_one, Matrix.one_apply]; split_ifs <;> simp
    | succ n ih =>
      have hm : LinearMap.toMatrix b b (T ^ (n + 1)).toLinearMap =
          LinearMap.toMatrix b b (T ^ n).toLinearMap * A := by
        rw [pow_succ]; exact LinearMap.toMatrix_mul b (T ^ n).toLinearMap T.toLinearMap
      change (LinearMap.toMatrix b b (T ^ (n + 1)).toLinearMap).map (algebraMap ℝ ℂ) = Ac ^ (n + 1)
      rw [hm, pow_succ, ← ih]; ext i j; simp [Ψ, Ac, A, Matrix.mul_apply]
  have hΘΨ : ∀ S : V →L[ℝ] V, Θ (Ψ S) = S := fun S ↦ by
    have hre : (Ψ S).map Complex.re = LinearMap.toMatrix b b S.toLinearMap := by ext i j; simp [Ψ]
    ext v; simp [Θ, hre]
  let _ : NormedSpace ℝ (Matrix ι ι ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let _ : FiniteDimensional ℝ (Matrix ι ι ℂ) := Module.Finite.trans ℂ (Matrix ι ι ℂ)
  let ΨL : (V →L[ℝ] V) →L[ℝ] Matrix ι ι ℂ := ⟨Ψ, Ψ.continuous_of_finiteDimensional⟩
  let ΘL : Matrix ι ι ℂ →L[ℝ] (V →L[ℝ] V) := ⟨Θ, Θ.continuous_of_finiteDimensional⟩
  obtain ⟨C₁, _, hC₁⟩ := ΨL.bound
  obtain ⟨C₂, _, hC₂⟩ := ΘL.bound
  refine le_antisymm ?_ ?_
  · exact gelfandRadius_le_of_norm_pow_le C₂ fun n ↦ by rw [← hΘΨ (T ^ n), hΨ_pow n]; exact hC₂ _
  · exact gelfandRadius_le_of_norm_pow_le C₁ fun n ↦ by rw [← hΨ_pow n]; exact hC₁ _

end MatrixSpectrum

end SpectralRadius

/-! ### 4. Definition `IsLocallyConvergent` and Manifold Ostrowski Theorem -/

section LocalConvergence

open scoped TauCeti

section Definition

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Definition of **local linear convergence** (`arXiv:2405.13392v1`, Section 3.1, lines
498–506): an update map `T : M₁ × M₂ → M₁ × M₂` with fixed point `zStar` is locally convergent
with rate `ρ ∈ [0, 1)` if for every `ε ∈ (0, 1 - ρ)` there exist open sets `S'_δ ⊆ S_δ` around
`zStar` with `S'_δ` geodesically convex and homeomorphic to a ball, `T(S_δ) ⊆ S_δ`, finite
Riemannian distance to `zStar` on `S_δ`, and `d(T^t z₀, zStar) ≤ C (ρ + ε)^(t + 1) d(z₀, zStar)`
for all `z₀ ∈ S_δ` and `t : ℕ`. -/
def IsLocallyConvergent (T : M₁ × M₂ → M₁ × M₂) (zStar : M₁ × M₂) (ρ : ℝ) : Prop :=
  T zStar = zStar ∧ 0 ≤ ρ ∧ ρ < 1 ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 - ρ →
    ∃ S_δ S'_δ : Set (M₁ × M₂),
      IsOpen S_δ ∧ IsOpen S'_δ ∧ zStar ∈ S'_δ ∧ S'_δ ⊆ S_δ ∧
      IsGeodesicallyConvex (I₁.prod I₂) (M₁ × M₂) S'_δ ∧
      (∃ r > (0 : ℝ), Nonempty (S'_δ ≃ₜ Metric.ball (0 : E₁ × E₂) r)) ∧
      (∀ z ∈ S_δ, T z ∈ S_δ) ∧
      (∀ z ∈ S_δ, Manifold.riemannianEDist (I₁.prod I₂) z zStar < ⊤) ∧
      ∃ C > (0 : ℝ), ∀ z₀ ∈ S_δ, ∀ t : ℕ,
        riemannianDist (I₁.prod I₂) ((T^[t]) z₀) zStar ≤
          C * (ρ + ε) ^ (t + 1) * riemannianDist (I₁.prod I₂) z₀ zStar

theorem isLocallyConvergent_def (T : M₁ × M₂ → M₁ × M₂) (zStar : M₁ × M₂) (ρ : ℝ) :
    IsLocallyConvergent I₁ I₂ T zStar ρ ↔
      T zStar = zStar ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 - ρ →
        ∃ S_δ S'_δ : Set (M₁ × M₂),
          IsOpen S_δ ∧ IsOpen S'_δ ∧ zStar ∈ S'_δ ∧ S'_δ ⊆ S_δ ∧
          IsGeodesicallyConvex (I₁.prod I₂) (M₁ × M₂) S'_δ ∧
          (∃ r > (0 : ℝ), Nonempty (S'_δ ≃ₜ Metric.ball (0 : E₁ × E₂) r)) ∧
          (∀ z ∈ S_δ, T z ∈ S_δ) ∧
          (∀ z ∈ S_δ, Manifold.riemannianEDist (I₁.prod I₂) z zStar < ⊤) ∧
          ∃ C > (0 : ℝ), ∀ z₀ ∈ S_δ, ∀ t : ℕ,
            riemannianDist (I₁.prod I₂) ((T^[t]) z₀) zStar ≤
              C * (ρ + ε) ^ (t + 1) * riemannianDist (I₁.prod I₂) z₀ zStar :=
  Iff.rfl

/-- Local linear convergence implies convergence `(T^[t]) z₀ → zStar` on a forward-invariant open
neighborhood of `zStar` (`Ortega & Rheinboldt` point of attraction, line 496). -/
theorem tendsto_of_isLocallyConvergent
    [T3Space M₁] [T3Space M₂]
    {T : M₁ × M₂ → M₁ × M₂} {zStar : M₁ × M₂} {ρ : ℝ}
    (hconv : IsLocallyConvergent I₁ I₂ T zStar ρ) :
    ∃ S : Set (M₁ × M₂), IsOpen S ∧ zStar ∈ S ∧ (∀ z ∈ S, T z ∈ S) ∧
      ∀ z₀ ∈ S, Tendsto (fun t : ℕ ↦ (T^[t]) z₀) atTop (𝓝 zStar) := by
  let _ : IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₁) (n := 1)
  let _ : IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := 1)
  rcases hconv with ⟨_, hρ0, hρ1, hball⟩
  let ε : ℝ := (1 - ρ) / 2
  obtain ⟨S_δ, S'_δ, hS_open, _, hzS', hS'_sub, _, _, hinv, hfin, C, _, hrate⟩ :=
    hball ε (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
  refine ⟨S_δ, hS_open, hS'_sub hzS', hinv, fun z₀ hz₀ ↦ ?_⟩
  have horbit : ∀ t : ℕ, (T^[t]) z₀ ∈ S_δ := fun t ↦ by
    induction t with
    | zero => exact hz₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have htend0 : Tendsto (fun t : ℕ ↦ C * (ρ + ε) ^ (t + 1) *
      riemannianDist (I₁.prod I₂) z₀ zStar) atTop (𝓝 0) := by
    have hp : Tendsto (fun t : ℕ ↦ (ρ + ε) ^ (t + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp only [ε]; linarith)
        (by dsimp only [ε]; linarith)).comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  rw [_root_.tendsto_nhds]
  intro s hs hzs
  obtain ⟨c, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' (I₁.prod I₂)
    (hs.mem_nhds hzs)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ENNReal.ofReal δ₀ < c := by
    by_cases hc : c = ⊤
    · subst hc; exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hc_pos_real : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc
      refine ⟨c.toReal / 2, half_pos hc_pos_real, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hc]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos_real).mpr (half_lt_self hc_pos_real)
  filter_upwards [htend0.eventually_lt_const hδ₀_pos] with t ht
  apply hc_sub
  change Manifold.riemannianEDist (I₁.prod I₂) zStar ((T^[t]) z₀) < c
  rw [Manifold.riemannianEDist_comm, ← ENNReal.ofReal_toReal (hfin _ (horbit t)).ne]
  exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).mpr ((hrate z₀ hz₀ t).trans_lt ht)) hδ₀_lt

end Definition

section OstrowskiTheorem

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ ∞ E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- **Manifold Ostrowski Theorem (`thm:localcvg`, `arXiv:2405.13392v1` lines 524–532,
Appendix G)**: if `(xStar, yStar)` is a critical point of vector fields `v₁`, `v₂` that are
continuous on `M₁ × M₂` and differentiable at `(xStar, yStar)`, and the intrinsic Jacobian satisfies
`opSpectralRadius (dtStar I₁ I₂ v₁ v₂ xStar yStar) < 1`, then for any manifold retractions
`R₁`, `R₂`, `simultaneousUpdate R₁ R₂ v₁ v₂` is locally convergent to `(xStar, yStar)` with linear
rate `opSpectralRadius (dtStar I₁ I₂ v₁ v₂ xStar yStar)`. -/
theorem ostrowski_manifold
    {R₁ : (x : M₁) → TangentSpace I₁ x → M₁}
    {R₂ : (y : M₂) → TangentSpace I₂ y → M₂}
    {v₁ : (x : M₁) → M₂ → TangentSpace I₁ x}
    {v₂ : M₁ → (y : M₂) → TangentSpace I₂ y}
    {xStar : M₁} {yStar : M₂}
    (hR₁ : IsManifoldRetraction I₁ R₁) (hR₂ : IsManifoldRetraction I₂ R₂)
    (hv₁_cont : Continuous (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₁ p.1 (v₁ p.1 p.2)))
    (hv₂_cont : Continuous (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₂ p.2 (v₂ p.1 p.2)))
    (hv₁_md : MDifferentiableAt (I₁.prod I₂) I₁.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (v₁ z.1 z.2)) (xStar, yStar))
    (hv₂_md : MDifferentiableAt (I₁.prod I₂) I₂.tangent
      (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (v₂ z.1 z.2)) (xStar, yStar))
    (hv₁0 : v₁ xStar yStar = 0) (hv₂0 : v₂ xStar yStar = 0)
    (hρ : opSpectralRadius (dtStar I₁ I₂ v₁ v₂ xStar yStar) < 1) :
    IsLocallyConvergent I₁ I₂ (simultaneousUpdate R₁ R₂ v₁ v₂) (xStar, yStar)
      (opSpectralRadius (dtStar I₁ I₂ v₁ v₂ xStar yStar)) := by
  let T := simultaneousUpdate R₁ R₂ v₁ v₂
  let zStar : M₁ × M₂ := (xStar, yStar)
  let ρ : ℝ := opSpectralRadius (dtStar I₁ I₂ v₁ v₂ xStar yStar)
  have hzStar_fixed : T zStar = zStar := simultaneousUpdate_fixed hR₁ hR₂ hv₁0 hv₂0
  refine ⟨hzStar_fixed, opSpectralRadius_nonneg _, hρ, fun ε hε0 hε1 ↦ ?_⟩
  let c := extChartAt (I₁.prod I₂) zStar
  let uStar : E₁ × E₂ := c zStar
  let chartT : E₁ × E₂ → E₁ × E₂ := chartSimultaneousUpdate I₁ I₂ R₁ R₂ v₁ v₂ xStar yStar
  have hchartT_fixed : chartT uStar = uStar := by
    dsimp only [chartT, chartSimultaneousUpdate, uStar]
    rw [c.left_inv (mem_extChartAt_source zStar)]
    exact congrArg c hzStar_fixed
  have hchartT_fderiv :=
    hasFDerivAt_chartSimultaneousUpdate I₁ I₂ hR₁ hR₂ hv₁0 hv₂0 hv₁_md hv₂_md
  let L : (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
    (tangentSpaceCastModel (I₁.prod I₂) zStar).toContinuousLinearMap ∘L
      dtStar I₁ I₂ v₁ v₂ xStar yStar ∘L
      (tangentSpaceCastModel (I₁.prod I₂) zStar).symm.toContinuousLinearMap
  have hpt : uStar = (extChartAt I₁ xStar xStar, extChartAt I₂ yStar yStar) := by
    dsimp only [uStar, c, zStar]; rw [extChartAt_prod]; rfl
  have hchartT_at : HasFDerivAt chartT L uStar := by rw [hpt]; exact hchartT_fderiv
  have hρL : opSpectralRadius L = ρ :=
    opSpectralRadius_conj (tangentSpaceCastModel (I₁.prod I₂) zStar)
      (dtStar I₁ I₂ v₁ v₂ xStar yStar)
  let r₀ : ℝ := ρ + ε / 2
  have hρ0 : 0 ≤ ρ := opSpectralRadius_nonneg _
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hL_lt : opSpectralRadius L < r₀ := by rw [hρL]; dsimp only [r₀]; linarith
  obtain ⟨N, _, c₂, hc₂_ge, hn0, hn_add, _, hn_equiv, hn_contr⟩ :=
    exists_adapted_norm_of_opSpectralRadius_lt L hr₀_pos hL_lt
  let n : E₁ × E₂ → ℝ := fun u ↦ ∑ k : Fin N, r₀⁻¹ ^ (k : ℕ) * ‖(L ^ (k : ℕ)) u‖
  change n 0 = 0 at hn0; change ∀ u v, n (u + v) ≤ n u + n v at hn_add
  change ∀ u, ‖u‖ ≤ n u ∧ n u ≤ c₂ * ‖u‖ at hn_equiv; change ∀ u, n (L u) ≤ r₀ * n u at hn_contr
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le zero_lt_one hc₂_ge
  have hn_cont : Continuous n :=
    continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (L ^ (k : ℕ)).continuous.norm
  have hT_cont : ContinuousAt T zStar :=
    continuousAt_simultaneousUpdate hR₁ hR₂ hv₁0 hv₂0
      hv₁_cont.continuousAt hv₂_cont.continuousAt
  let U₀ : Set (M₁ × M₂) := T ⁻¹' c.source ∩ c.source
  have hU₀_mem : U₀ ∈ 𝓝 zStar := inter_mem
    (hT_cont.preimage_mem_nhds (by rw [hzStar_fixed]; exact extChartAt_source_mem_nhds zStar))
    (extChartAt_source_mem_nhds zStar)
  obtain ⟨W, hW_mem, A, B, hA_pos, hAB, _, hbilip⟩ :=
    exists_nhds_riemannianDist_bilipschitz_of_equiv_norm_prod_of_contMDiff I₁ ∞ I₂ ∞ zStar n
      zero_lt_one hc₂_pos fun u ↦ by simpa only [one_mul] using hn_equiv u
  let η : ℝ := ε / (2 * c₂)
  have hη_pos : 0 < η := by positivity
  have hbound_ev : ∀ᶠ u in 𝓝 uStar, ‖chartT u - uStar - L (u - uStar)‖ ≤ η * ‖u - uStar‖ := by
    simpa only [hchartT_fixed, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hchartT_at.isLittleO.bound hη_pos
  have hc_symm_mem : c.symm ⁻¹' (U₀ ∩ W) ∈ 𝓝 uStar := by
    have hinv : c.symm uStar = zStar := c.left_inv (mem_extChartAt_source zStar)
    exact (continuousAt_extChartAt_symm (I := I₁.prod I₂) zStar).preimage_mem_nhds
      (by rw [hinv]; exact inter_mem hU₀_mem hW_mem)
  have hV_mem : {u | ‖chartT u - uStar - L (u - uStar)‖ ≤ η * ‖u - uStar‖} ∩
      c.target ∩ c.symm ⁻¹' (U₀ ∩ W) ∈ 𝓝 uStar :=
    inter_mem (inter_mem hbound_ev
      ((isOpen_extChartAt_target zStar).mem_nhds (mem_extChartAt_target zStar))) hc_symm_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
  let Sbar_δ : Set (E₁ × E₂) := {u | n (u - uStar) < δ}
  have hSbar_open : IsOpen Sbar_δ := isOpen_lt (hn_cont.comp (continuous_id.sub continuous_const))
    continuous_const
  have huStar_Sbar : uStar ∈ Sbar_δ := by simp [Sbar_δ, hn0, hδ_pos]
  have hSbar_ball : Sbar_δ ⊆ Metric.ball uStar δ := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hn_equiv (u - uStar)).1.trans_lt hu
  have hSbar_contr : ∀ u ∈ Sbar_δ, n (chartT u - uStar) ≤ (ρ + ε) * n (u - uStar) := fun u hu ↦ by
    have hrem := (hδ_sub (hSbar_ball hu)).1.1
    have hsplit : chartT u - uStar = (chartT u - uStar - L (u - uStar)) + L (u - uStar) := by abel
    calc n (chartT u - uStar)
        = n ((chartT u - uStar - L (u - uStar)) + L (u - uStar)) := congrArg n hsplit
      _ ≤ n (chartT u - uStar - L (u - uStar)) + n (L (u - uStar)) := hn_add _ _
      _ ≤ c₂ * ‖chartT u - uStar - L (u - uStar)‖ + r₀ * n (u - uStar) :=
          add_le_add (hn_equiv _).2 (hn_contr _)
      _ ≤ c₂ * (η * ‖u - uStar‖) + r₀ * n (u - uStar) :=
          add_le_add (mul_le_mul_of_nonneg_left hrem hc₂_pos.le) le_rfl
      _ = (ε / 2) * ‖u - uStar‖ + r₀ * n (u - uStar) := by
          dsimp only [η]; have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'; field_simp
      _ ≤ (ε / 2) * n (u - uStar) + r₀ * n (u - uStar) :=
          add_le_add (mul_le_mul_of_nonneg_left (hn_equiv _).1 (half_pos hε0).le) le_rfl
      _ = (ρ + ε) * n (u - uStar) := by dsimp only [r₀]; ring
  let S_δ : Set (M₁ × M₂) := c.source ∩ c ⁻¹' Sbar_δ
  have hS_open : IsOpen S_δ :=
    (continuousOn_extChartAt zStar).isOpen_inter_preimage
      (isOpen_extChartAt_source zStar) hSbar_open
  have hzStar_S : zStar ∈ S_δ := ⟨mem_extChartAt_source zStar, huStar_Sbar⟩
  have hS_sub_W : S_δ ⊆ W := fun z hz ↦ by
    have hzW := (hδ_sub (hSbar_ball hz.2)).2.2; rwa [c.left_inv hz.1] at hzW
  have hS_inv : ∀ z ∈ S_δ, T z ∈ S_δ := fun z hz ↦ by
    have hsymm : c.symm (c z) = z := c.left_inv hz.1
    have hzU₀ : z ∈ U₀ := by have hm := (hδ_sub (hSbar_ball hz.2)).2.1; rwa [hsymm] at hm
    have hcz_contr : n (c (T z) - uStar) ≤ (ρ + ε) * n (c z - uStar) := by
      have hceq : c (T z) = chartT (c z) := by
        dsimp only [chartT, chartSimultaneousUpdate]
        rw [show c = extChartAt (I₁.prod I₂) (xStar, yStar) from rfl, hsymm]
      rw [hceq]; exact hSbar_contr (c z) hz.2
    have hnn : 0 ≤ n (c z - uStar) := (norm_nonneg _).trans (hn_equiv _).1
    have hmul_le : (ρ + ε) * n (c z - uStar) ≤ 1 * n (c z - uStar) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    exact ⟨hzU₀.1, hcz_contr.trans_lt (hmul_le.trans_lt (by rw [one_mul]; exact hz.2))⟩
  obtain ⟨r, hr_pos, S'_δ, hS'_open, hzS', hS'_sub, _, _, _, hconv, _, _, hHomeo⟩ :=
    exists_geodesicallyConvex_normalBall_prod I₁ I₂ zStar (hS_open.mem_nhds hzStar_S)
  refine ⟨S_δ, S'_δ, hS_open, hS'_open, hzS', hS'_sub, hconv, ⟨r, hr_pos, hHomeo⟩, hS_inv, ?_, ?_⟩
  · intro z hz; rw [Manifold.riemannianEDist_comm]; exact (hbilip z (hS_sub_W hz)).1
  · have hρε_pos : 0 < ρ + ε := by linarith
    let C : ℝ := (B / A) / (ρ + ε)
    refine ⟨C, div_pos (div_pos (hA_pos.trans_le hAB) hA_pos) hρε_pos, fun z₀ hz₀ t ↦ ?_⟩
    have hiter : ∀ k : ℕ, (T^[k]) z₀ ∈ S_δ ∧
        n (c ((T^[k]) z₀) - uStar) ≤ (ρ + ε) ^ k * n (c z₀ - uStar) := fun k ↦ by
      induction k with
      | zero => simp [hz₀]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hS_inv _ ih.1, ?_⟩
        have hceq : c (T ((T^[k]) z₀)) = chartT (c ((T^[k]) z₀)) := by
          dsimp only [chartT, chartSimultaneousUpdate]
          rw [show c = extChartAt (I₁.prod I₂) (xStar, yStar) from rfl, c.left_inv ih.1.1]
        calc n (c (T ((T^[k]) z₀)) - uStar)
            ≤ (ρ + ε) * n (c ((T^[k]) z₀) - uStar) := by rw [hceq]; exact hSbar_contr _ ih.1.2
          _ ≤ (ρ + ε) * ((ρ + ε) ^ k * n (c z₀ - uStar)) :=
              mul_le_mul_of_nonneg_left ih.2 hρε_pos.le
          _ = (ρ + ε) ^ (k + 1) * n (c z₀ - uStar) := by rw [pow_succ', mul_assoc]
    have hup := (hbilip ((T^[t]) z₀) (hS_sub_W (hiter t).1)).2.2.1
    have hlow := (hbilip z₀ (hS_sub_W hz₀)).2.1
    rw [riemannianDist_comm (I₁.prod I₂) zStar ((T^[t]) z₀)] at hup
    rw [riemannianDist_comm (I₁.prod I₂) zStar z₀] at hlow
    have hn_z₀ : n (c z₀ - uStar) ≤ riemannianDist (I₁.prod I₂) z₀ zStar / A :=
      (le_div_iff₀ hA_pos).mpr (by rw [mul_comm]; exact hlow)
    calc riemannianDist (I₁.prod I₂) ((T^[t]) z₀) zStar
        ≤ B * n (c ((T^[t]) z₀) - uStar) := hup
      _ ≤ B * ((ρ + ε) ^ t * n (c z₀ - uStar)) :=
          mul_le_mul_of_nonneg_left (hiter t).2 (hA_pos.le.trans hAB)
      _ ≤ B * ((ρ + ε) ^ t * (riemannianDist (I₁.prod I₂) z₀ zStar / A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hn_z₀ (pow_nonneg hρε_pos.le t)) (hA_pos.le.trans hAB)
      _ = C * (ρ + ε) ^ (t + 1) * riemannianDist (I₁.prod I₂) z₀ zStar := by
          dsimp only [C]; rw [pow_succ']; have hA_ne := hA_pos.ne'; have hρε_ne := hρε_pos.ne'
          field_simp

end OstrowskiTheorem

end LocalConvergence

end Papers.arxiv_2405_13392
