module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_11562.SurfaceVorticity.TangentialCurl

import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Surface Vorticity, Ambient Curl Compatibility, and Euclidean Counterexamples

Formalization (in Lean under standard Lean axioms) of Section 4 surface vorticity and ambient curl
compatibility from Jukka Tuomela, *"On the restriction of various Laplace operators on
submanifolds"* (`arXiv:2405.11562v1`), re-exporting `SurfaceVorticity.Basic` and
`SurfaceVorticity.TangentialCurl` together with the explicit Euclidean counterexamples on
`{y₂ = 0} ⊂ ℝ³`:

1. **Vorticity, pullback compatibility, normal curl, and Beltrami flows
   (`SurfaceVorticity.Basic`)**: `rot2D`, `curl3D`, Lemma 4.3 (`\label{rot-curl}`), closed and
   compactly-supported/compact harmonic vanishing, Corollary 4.4 (`\label{rot-curl-koro}`),
   Beltrami flow vanishing, and `2`-manifold harmonicity of irrotational divergence-free fields.
2. **Tangential curl components and `±γ₃`-adjusted PDE (`SurfaceVorticity.TangentialCurl`)**:
   `inner_curl3D_b0_eq`, `inner_curl3D_b1_eq`, `curl3D_eq_rot2D_smul_b2_iff`,
   `curl3D_and_divergence_eq_iff`, and `γ₃ = 0` specializations (`\label{laajennus}`).
3. **Euclidean counterexamples (this module)**:
   - `Papers.«arxiv-2405.11562».noncompact_R3_harmonic_divFree_rot2D_ne_zero`: cylindrical
     solid-body rotation `u(y) = (-y₁, y₀, 0)` on `ℝ³` and planar rotation `v(z) = (-z₁, z₀)` on
     `ℝ² ↪ ℝ³`, smooth, `f`-related, divergence-free, and Hodge-harmonic with
     `|\mathrm{rot}(v)| = 2`.
   - `Papers.«arxiv-2405.11562».twistedPlane_curl3D_counterexample`: twisted adapted frame
     `twistedPlaneFrame` on `{y₂ = 0} ⊂ ℝ³` with `t₁₁ = t₁₂ = t₂₂ = 0` and `γ₃ = 1` at `0`,
     satisfying the unadjusted normal-derivative equations while `\mathrm{curl}(u)(0) ≠
     \mathrm{rot}(v)(0) b^3(0)`.

## Source correspondence

- `laplace.tex`, Section 4 (lines 432–529): `\mathrm{rot}` and
  `\mathrm{curl}`, Lemma 4.3 (`\label{rot-curl}`), Corollary 4.4 (`\label{rot-curl-koro}`),
  Beltrami flow remark (line 466), and tangential curl PDE system (`\label{laajennus}`).

## Formalization notes

- Section 4, Lemma 4.3 (`laplace.tex`, line 443, `arXiv:2405.11562v1`): states without compactness
  or closedness assumptions that if `u` is harmonic and divergence-free on `M₀`, then
  `\mathrm{rot}(v) = 0`, refuted on `M₀ = ℝ³` by `noncompact_R3_harmonic_divFree_rot2D_ne_zero`.
- Section 4, proof of Theorem 4.5 (`laplace.tex`, lines 512–525, `\label{laajennus}`,
  `arXiv:2405.11562v1`): omits the `ω₁₂(b³) = γ₃` contributions in `g₀(\mathrm{curl}(u), b¹)` and
  `g₀(\mathrm{curl}(u), b²)`, refuted on `{y₂ = 0} ⊂ ℝ³` by `twistedPlane_curl3D_counterexample`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### Euclidean Counterexamples on `{y₂ = 0} ⊂ ℝ³` -/

section EuclideanCounterexamples

private theorem contMDiff_of_contDiff_model {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : F → F) (hu : ContDiff ℝ ∞ u) :
    CMDiff ∞ (T% (fun x : F ↦ ((NormedSpace.fromTangentSpace x).symm (u x) :
      TangentSpace 𝓘(ℝ, F) x))) := by
  have hpair : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (fun x : F ↦ (x, u x)) :=
    contMDiff_id.prodMk hu.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair).congr fun x ↦ by
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, TotalSpace.toProd]; rfl

/-- Standard orientation on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def euclideanStdOrientation2 :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  Manifold.Orientation.model (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)

/-- Standard orientation on `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
def euclideanStdOrientation3 :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
  Manifold.Orientation.model (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation (by simp)

/-- Coordinate plane inclusion `z ↦ (z₀, z₁, 0)` of `ℝ²` into `ℝ³`. -/
def euclideanPlaneIncl (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z 0, z 1, 0]

theorem euclideanPlaneIncl_def (z : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneIncl z = !₂[z 0, z 1, 0] := (rfl)

private lemma euclideanPlaneIncl_eq_incl : euclideanPlaneIncl = euclideanSpaceIncl 2 3 := by
  funext z; ext i; fin_cases i <;> simp [euclideanPlaneIncl, euclideanSpaceIncl_apply]

/-- `euclideanPlaneIncl` is a smooth isometric embedding of `ℝ²` into `ℝ³`. -/
theorem isIsometricEmbedding_euclideanPlaneIncl :
    IsIsometricEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      euclideanPlaneIncl := by
  rw [euclideanPlaneIncl_eq_incl]
  exact isIsometricEmbedding_euclideanSpaceIncl (by decide : 2 ≤ 3)

private def planeInclCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := euclideanPlaneIncl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [euclideanPlaneIncl]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [euclideanPlaneIncl] }

private lemma mfderiv_euclideanPlaneIncl (z : EuclideanSpace ℝ (Fin 2))
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      euclideanPlaneIncl z w =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (euclideanPlaneIncl z)).symm
        (euclideanPlaneIncl
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z w)) := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y ↦ planeInclCLM y) z w = planeInclCLM w
  rw [planeInclCLM.hasFDerivAt.fderiv]

/-- Planar solid-body rotation vector field `v(z) = (-z₁, z₀)` on `ℝ²`. -/
def euclideanRotField2D (z : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm !₂[-z 1, z 0]

theorem euclideanRotField2D_def (z : EuclideanSpace ℝ (Fin 2)) :
    euclideanRotField2D z =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm !₂[-z 1, z 0] := (rfl)

private def rot2DCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ !₂[-z 1, z 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Solid-body cylindrical rotation vector field `u(y) = (-y₁, y₀, 0)` on `ℝ³`. -/
def euclideanRotField3D (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm !₂[-y 1, y 0, 0]

theorem euclideanRotField3D_def (y : EuclideanSpace ℝ (Fin 3)) :
    euclideanRotField3D y =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm !₂[-y 1, y 0, 0] := (rfl)

private def rot3DCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[-x 1, x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private lemma leviCivitaConnection_euclideanRotField3D (y : EuclideanSpace ℝ (Fin 3))
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        euclideanRotField3D y w =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm
        (rot3DCLM (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w)) := by
  have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (F := EuclideanSpace ℝ (Fin 3)) (V := euclideanRotField3D) (x := y)
    rot3DCLM.differentiableAt (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w)
  have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm h
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [h']
  change (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm
    (fderiv ℝ (fun z ↦ rot3DCLM z) y
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w)) = _
  rw [rot3DCLM.hasFDerivAt.fderiv]

private lemma leviCivitaConnection_const_model {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      (fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm a) z w = 0 := by
  have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (F := EuclideanSpace ℝ (Fin n))
    (V := fun p ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p).symm a) (x := z)
    (differentiableAt_const a) (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z w)
  have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).symm h
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h'
  change _ = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) z).symm
    ((fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ a) z) _) at h'
  rw [(hasFDerivAt_const a z).fderiv] at h'
  simpa using h'

private lemma curvatureTensor_euclidean3 (y : EuclideanSpace ℝ (Fin 3)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).curvatureTensor y = 0 := by
  let cov := leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  let C (a : EuclideanSpace ℝ (Fin 3)) :
      (z : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z :=
    fun z ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z).symm a
  have hC_sm : ∀ a, CMDiff ∞ (T% (C a)) :=
    fun a ↦ contMDiff_of_contDiff_model _ contDiff_const
  ext u v w
  have ha : C (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y u) y = u :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm_apply_apply u
  have hb : C (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y v) y = v :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm_apply_apply v
  have hc : C (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w) y = w :=
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm_apply_apply w
  rw [← ha, ← hb, ← hc, cov.curvatureTensor_apply y (hC_sm _) (hC_sm _) (hC_sm _),
    curvatureOperator_apply]
  have hz1 : (fun z ↦ cov (C (tangentSpaceCastModel _ y w)) z
      (C (tangentSpaceCastModel _ y v) z)) = 0 :=
    funext fun z ↦ leviCivitaConnection_const_model _ z _
  have hz2 : (fun z ↦ cov (C (tangentSpaceCastModel _ y w)) z
      (C (tangentSpaceCastModel _ y u) z)) = 0 :=
    funext fun z ↦ leviCivitaConnection_const_model _ z _
  rw [hz1, hz2, cov.isCovariantDerivativeOnUniv.zero]
  simpa [C] using leviCivitaConnection_const_model _ y _

private def stdSurfFrame (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ i)

private def twistedAmbientVec : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0, y => !₂[Real.cos (y 2), -Real.sin (y 2), 0]
  | 1, y => !₂[Real.sin (y 2), Real.cos (y 2), 0]
  | 2, _ => !₂[0, 0, 1]

private def twistedAmbientFrame (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm (twistedAmbientVec i y)

private lemma contDiff_twistedAmbientVec (i : Fin 3) :
    ContDiff ℝ ∞ (twistedAmbientVec i) := by
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (2 : Fin 3)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hpi : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun k : Fin 3 ↦
      twistedAmbientVec i y k) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases i <;> fin_cases k <;> dsimp [twistedAmbientVec]
    · exact Real.contDiff_cos.comp p2.contDiff
    · exact (Real.contDiff_sin.comp p2.contDiff).neg
    · exact contDiff_const
    · exact Real.contDiff_sin.comp p2.contDiff
    · exact Real.contDiff_cos.comp p2.contDiff
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi

private lemma orthonormal_twistedAmbientVec (y : EuclideanSpace ℝ (Fin 3)) :
    Orthonormal ℝ (fun i ↦ twistedAmbientVec i y) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [twistedAmbientVec] <;>
    nlinarith [Real.cos_sq_add_sin_sq (y 2)]

private lemma orthonormal_twistedAmbientFrame (y : EuclideanSpace ℝ (Fin 3)) :
    Orthonormal ℝ (fun i ↦ twistedAmbientFrame i y) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  exact (orthonormal_iff_ite.mp (orthonormal_twistedAmbientVec y)) i j

private lemma orthonormal_stdSurfFrame (z : EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ (fun i ↦ stdSurfFrame i z) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal) i j

/-- Twisted adapted orthonormal frame along `{y₂ = 0} ⊂ ℝ³` with
`b^1(y) = (\cos y₂, -\sin y₂, 0)`, `b^2(y) = (\sin y₂, \cos y₂, 0)`, and `b^3(y) = (0, 0, 1)`,
satisfying `γ₃ = 1` identically while `t₁₁ = t₁₂ = t₂₂ = 0`. -/
def twistedPlaneFrame :
    AdaptedOrthonormalFrameOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      euclideanPlaneIncl Set.univ Set.univ where
  dim_eq := finrank_euclideanSpace_fin
  dim₀_eq := finrank_euclideanSpace_fin
  isOpen_dom := isOpen_univ
  isOpen_cod := isOpen_univ
  mapsTo := mapsTo_univ _ _
  b := twistedAmbientFrame
  isLocalFrameOn_b :=
    { linearIndependent := fun {y} _ ↦ (orthonormal_twistedAmbientFrame y).linearIndependent
      generating := fun {y} _ ↦ by
        have hcard : Fintype.card (Fin 3) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) := by
          rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
        have hspan :=
          (basisOfOrthonormalOfCardEqFinrank (orthonormal_twistedAmbientFrame y) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan; exact hspan.ge
      contMDiffOn := fun i ↦
        (contMDiff_of_contDiff_model _ (contDiff_twistedAmbientVec i)).contMDiffOn }
  orthonormal_b := fun y _ ↦ orthonormal_twistedAmbientFrame y
  bz := stdSurfFrame
  isLocalFrameOn_bz :=
    { linearIndependent := fun {z} _ ↦ (orthonormal_stdSurfFrame z).linearIndependent
      generating := fun {z} _ ↦ by
        have hcard : Fintype.card (Fin 2) =
            Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z) := by
          rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
        have hspan :=
          (basisOfOrthonormalOfCardEqFinrank (orthonormal_stdSurfFrame z) hcard).span_eq
        rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan; exact hspan.ge
      contMDiffOn := fun _ ↦ (contMDiff_of_contDiff_model _ contDiff_const).contMDiffOn }
  orthonormal_bz := fun z _ ↦ orthonormal_stdSurfFrame z
  tangent_adapted := fun z _ i ↦ by
    rw [mfderiv_euclideanPlaneIncl]; dsimp only [stdSurfFrame, twistedAmbientFrame]
    rw [ContinuousLinearEquiv.apply_symm_apply]; congr 1; ext k
    fin_cases i <;> fin_cases k <;>
      simp [euclideanPlaneIncl, twistedAmbientVec, EuclideanSpace.basisFun_apply]

private lemma twistedPlaneFrame_surfVol_eq (z : EuclideanSpace ℝ (Fin 2)) :
    riemannianVolumeForm euclideanStdOrientation2 z = twistedPlaneFrame.surfVol z := by
  refine twistedPlaneFrame.riemannianVolumeForm_eq_surfVol_of_orientation
    euclideanStdOrientation2 (mem_univ z) ?_
  rw [euclideanStdOrientation2, Manifold.Orientation.orientationAt_model]
  have hbasis : twistedPlaneFrame.isLocalFrameOn_bz.toBasisAt (mem_univ z) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i; rw [IsLocalFrameOn.toBasisAt, Module.Basis.mk_apply]; rfl
  rw [hbasis]; exact rfl

private lemma twistedPlaneFrame_ambientVol_eq (y : EuclideanSpace ℝ (Fin 3)) :
    riemannianVolumeForm euclideanStdOrientation3 y = twistedPlaneFrame.ambientVol y := by
  refine twistedPlaneFrame.riemannianVolumeForm_eq_ambientVol_of_orientation
    euclideanStdOrientation3 (mem_univ y) ?_
  rw [euclideanStdOrientation3, Manifold.Orientation.orientationAt_model]
  let b_euc : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfOrthonormalOfCardEqFinrank (orthonormal_twistedAmbientVec y) (by simp)
  let e : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hor_euc : e.orientation = b_euc.orientation := by
    rw [Module.Basis.orientation_eq_iff_det_pos]
    have hdet : e.det b_euc = 1 := by
      rw [e.det_apply]
      have hmat : e.toMatrix b_euc =
          Matrix.of ![![Real.cos (y 2), Real.sin (y 2), 0],
            ![-Real.sin (y 2), Real.cos (y 2), 0], ![0, 0, 1]] := by
        ext i j
        have hbj : b_euc j = twistedAmbientVec j y :=
          congrFun (coe_basisOfOrthonormalOfCardEqFinrank (orthonormal_twistedAmbientVec y) _) j
        rw [Module.Basis.toMatrix_apply, hbj]
        fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.basisFun_repr, twistedAmbientVec]
      rw [hmat, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      nlinarith [Real.cos_sq_add_sin_sq (y 2)]
    rw [hdet]; exact zero_lt_one
  have hbasis : twistedPlaneFrame.isLocalFrameOn_b.toBasisAt (mem_univ y) = b_euc := by
    ext j; rw [IsLocalFrameOn.toBasisAt, Module.Basis.mk_apply]
    exact (congrFun (coe_basisOfOrthonormalOfCardEqFinrank (orthonormal_twistedAmbientVec y) _)
      j).symm
  rw [hbasis]; exact hor_euc.symm

/-- Noncompact `ℝ³` counterexample: on `M = ℝ² ↪ ℝ³` (`z ↦ (z₀, z₁, 0)`), the cylindrical
rotation `u(y) = (-y₁, y₀, 0)` and planar rotation `v(z) = (-z₁, z₀)` are smooth, `f`-related
everywhere, divergence-free, and Hodge-harmonic (`Δ_H u = 0`), yet `\mathrm{rot}(v)(z) = 2 ≠ 0`
at every point `z ∈ ℝ²`. -/
theorem noncompact_R3_harmonic_divFree_rot2D_ne_zero :
    CMDiff ∞ (T% euclideanRotField3D) ∧
      CMDiff ∞ (T% euclideanRotField2D) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          euclideanPlaneIncl z (euclideanRotField2D z) =
          euclideanRotField3D (euclideanPlaneIncl z)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclideanRotField3D y = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        hodgeLaplacianVec euclideanStdOrientation3 (by decide : 1 + 2 = 3)
          euclideanRotField3D y = 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        rot2D euclideanStdOrientation2 euclideanRotField2D z = 2 ∧
          |rot2D euclideanStdOrientation2 euclideanRotField2D z| = 2 ∧
          rot2D euclideanStdOrientation2 euclideanRotField2D z ≠ 0) := by
  have hu_sm : CMDiff ∞ (T% euclideanRotField3D) :=
    contMDiff_of_contDiff_model (fun y ↦ rot3DCLM y) rot3DCLM.contDiff
  have hv_sm : CMDiff ∞ (T% euclideanRotField2D) :=
    contMDiff_of_contDiff_model (fun z ↦ rot2DCLM z) rot2DCLM.contDiff
  have hrel : ∀ z : EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        euclideanPlaneIncl z (euclideanRotField2D z) =
        euclideanRotField3D (euclideanPlaneIncl z) := fun z ↦ by
    rw [mfderiv_euclideanPlaneIncl, euclideanRotField2D_def, euclideanRotField3D_def,
      ContinuousLinearEquiv.apply_symm_apply]
    congr 1
  have hu_kill : TauCeti.Manifold.IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      euclideanRotField3D := by
    rw [isKillingField_iff_deformationTensor_eq_zero]
    refine ⟨hu_sm, fun y ↦ ?_⟩
    ext v w
    rw [deformationTensor_apply, zero_apply, zero_apply,
      leviCivitaConnection_euclideanRotField3D, leviCivitaConnection_euclideanRotField3D,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    let v' : EuclideanSpace ℝ (Fin 3) :=
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y v
    let w' : EuclideanSpace ℝ (Fin 3) :=
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y w
    change inner ℝ (rot3DCLM v') w' + inner ℝ v' (rot3DCLM w') = 0
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [rot3DCLM]
  have hu_div : ∀ y, divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclideanRotField3D y = 0 :=
    isKillingField_divergence_eq_zero hu_kill
  have hu_boch : ∀ y, bochnerLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclideanRotField3D y = 0 :=
    fun y ↦ by
      have hL := isKillingField_symmetricLaplacian_eq_zero hu_kill y
      have hA := unifiedDiffusion_one_eq_symmetricLaplacian_of_divergence_eq_zero hu_sm hu_div y
      have hric : ricciOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) euclideanRotField3D y = 0 := by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_ricciOp,
          (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))).ricciTensor_eq_sum_inner y
            (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)) _ w,
          curvatureTensor_euclidean3]
        simp
      rw [unifiedDiffusion_def, one_smul, hric, add_zero, hL] at hA; exact hA
  have hu_harm : ∀ y, hodgeLaplacianVec euclideanStdOrientation3 (by decide : 1 + 2 = 3)
      euclideanRotField3D y = 0 := fun y ↦ by
    rw [hodgeLaplacianVec_eq_bochnerLaplacian_of_curvatureTensor_eq_zero
      euclideanStdOrientation3 (by decide : 1 + 2 = 3) curvatureTensor_euclidean3 hu_sm y,
      hu_boch y]
  have hrot : ∀ z : EuclideanSpace ℝ (Fin 2),
      rot2D euclideanStdOrientation2 euclideanRotField2D z = 2 := fun z ↦ by
    rw [twistedPlaneFrame.rot2D_eq_mextDeriv_flatForm_bz euclideanStdOrientation2 (mem_univ z)
      (twistedPlaneFrame_surfVol_eq z) euclideanRotField2D]
    have hd := AdaptedOrthonormalFrameOn.mextDeriv_oneForm_apply
      ((contMDiffAt_flatForm (hv_sm z)).mdifferentiableAt (by simp))
      (twistedPlaneFrame.bz_mdifferentiableAt (mem_univ z) 0)
      (twistedPlaneFrame.bz_mdifferentiableAt (mem_univ z) 1)
    have hf1 : (fun p ↦ flatForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanRotField2D p
        ![twistedPlaneFrame.bz 1 p]) = fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 := by
      funext p
      rw [flatForm_apply, Matrix.cons_val_zero, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      change inner ℝ (!₂[-p 1, p 0] : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = p 0
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [EuclideanSpace.basisFun_apply]
    have hf0 : (fun p ↦ flatForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanRotField2D p
        ![twistedPlaneFrame.bz 0 p]) = fun p : EuclideanSpace ℝ (Fin 2) ↦ -p 1 := by
      funext p
      rw [flatForm_apply, Matrix.cons_val_zero, TauCeti.Manifold.inner_tangentSpace_vectorSpace]
      change inner ℝ (!₂[-p 1, p 0] : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = -p 1
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [EuclideanSpace.basisFun_apply]
    have hcov0 : ∀ p (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p),
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (twistedPlaneFrame.bz 0) p w = 0 :=
      fun p w ↦ leviCivitaConnection_const_model (EuclideanSpace.basisFun (Fin 2) ℝ 0) p w
    have hcov1 : ∀ p (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p),
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (twistedPlaneFrame.bz 1) p w = 0 :=
      fun p w ↦ leviCivitaConnection_const_model (EuclideanSpace.basisFun (Fin 2) ℝ 1) p w
    have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (twistedPlaneFrame.bz 0) (twistedPlaneFrame.bz 1) z = 0 := by
      have htor := ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).torsion_eq_zero_iff.mp
        (torsion_leviCivitaConnection_eq_zero _))
        (twistedPlaneFrame.bz_mdifferentiableAt (mem_univ z) 0)
        (twistedPlaneFrame.bz_mdifferentiableAt (mem_univ z) 1)
      rw [← htor, hcov1, hcov0, sub_zero]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 2)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (1 : Fin 2)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
    have hd0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) z
        (twistedPlaneFrame.bz 0 z) = 1 := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (fun p ↦ p0 p) z (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1
      rw [p0.hasFDerivAt.fderiv]; simp [p0, EuclideanSpace.basisFun_apply]
    have hd1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p 1) z
        (twistedPlaneFrame.bz 1 z) = -1 := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (fun p ↦ (-p1) p) z (EuclideanSpace.basisFun (Fin 2) ℝ 1) = -1
      rw [(-p1).hasFDerivAt.fderiv]; simp [p1, EuclideanSpace.basisFun_apply]
    rw [hd, hf1, hf0, hbr, hd0, hd1, flatForm_apply, Matrix.cons_val_zero, inner_zero_right]
    norm_num
  exact ⟨hu_sm, hv_sm, hrel, hu_div, hu_harm, fun z ↦
    ⟨hrot z, by rw [hrot z]; norm_num, by rw [hrot z]; norm_num⟩⟩

/-- Twisted-frame counterexample on `{y₂ = 0} ⊂ ℝ³`: for `F = twistedPlaneFrame`, `u = F.b 0`,
and `v = F.bz 0`, at the origin `0` one has `t₁₁ = t₁₂ = t₂₂ = 0` and `γ₃ = 1`, and `u` satisfies
the unadjusted equations `b^3(u^1)(0) = 0 = t₁₁ u^1 + t₁₂ u^2` and
`b^3(u^2)(0) = 0 = t₁₂ u^1 + t₂₂ u^2`, yet
`\mathrm{curl}(u)(0) ≠ \mathrm{rot}(v)(0) • b^3(0)`. -/
theorem twistedPlane_curl3D_counterexample :
    let F := twistedPlaneFrame
    let u := F.b 0
    let v := F.bz 0
    (∀ z : EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        euclideanPlaneIncl z (v z) = u (euclideanPlaneIncl z)) ∧
    F.t₁₁ 0 = 0 ∧
    F.t₁₂ 0 = 0 ∧
    F.t₂₂ 0 = 0 ∧
    F.gamma 2 0 = 1 ∧
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ inner ℝ (F.b 0 y) (u y)) 0 (F.b 2 0) =
      F.t₁₁ 0 * inner ℝ (F.b 0 0) (u 0) + F.t₁₂ 0 * inner ℝ (F.b 1 0) (u 0) ∧
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun y ↦ inner ℝ (F.b 1 y) (u y)) 0 (F.b 2 0) =
      F.t₁₂ 0 * inner ℝ (F.b 0 0) (u 0) + F.t₂₂ 0 * inner ℝ (F.b 1 0) (u 0) ∧
    curl3D euclideanStdOrientation3 u 0 ≠
      rot2D euclideanStdOrientation2 v 0 • F.b 2 0 := by
  dsimp only
  let F := twistedPlaneFrame
  have hrel : ∀ z : EuclideanSpace ℝ (Fin 2),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        euclideanPlaneIncl z (F.bz 0 z) = F.b 0 (euclideanPlaneIncl z) :=
    fun z ↦ F.tangent_adapted z (mem_univ z) 0
  have hb2_cov : ∀ y (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y),
      leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (F.b 2) y w = 0 :=
    fun y w ↦ leviCivitaConnection_const_model (!₂[0, 0, 1]) y w
  have ht11 : F.t₁₁ 0 = 0 := by
    rw [F.t₁₁_def, F.omega_apply (mem_univ 0), Matrix.cons_val_zero, hb2_cov, inner_zero_right,
      neg_zero]
  have ht12 : F.t₁₂ 0 = 0 := by
    rw [F.t₁₂_def, F.omega_apply (mem_univ 0), Matrix.cons_val_zero, hb2_cov, inner_zero_right,
      neg_zero]
  have ht22 : F.t₂₂ 0 = 0 := by
    rw [F.t₂₂_def, F.omega_apply (mem_univ 0), Matrix.cons_val_zero, hb2_cov, inner_zero_right,
      neg_zero]
  have hg2 : F.gamma 2 0 = 1 := by
    rw [F.gamma_def, F.omega_apply (mem_univ 0), Matrix.cons_val_zero,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    have hdiff1 : DifferentiableAt ℝ (twistedAmbientVec 1) 0 :=
      (contDiff_twistedAmbientVec 1).differentiable (by simp) 0
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
      (F := EuclideanSpace ℝ (Fin 3)) (V := twistedAmbientFrame 1) (x := 0) hdiff1
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))
        (F.b 2 0))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    change inner ℝ (twistedAmbientVec 0 0)
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3))
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (twistedAmbientFrame 1) 0 (F.b 2 0))) = 1
    rw [h]
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (2 : Fin 3)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    let cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hf1 : HasFDerivAt (twistedAmbientVec 1)
        (cle.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi
            ![(Real.cos (p2 0)) • p2, (-Real.sin (p2 0)) • p2, 0])) 0 := by
      have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun k : Fin 3 ↦
          twistedAmbientVec 1 y k)
          (ContinuousLinearMap.pi
            ![(Real.cos (p2 0)) • p2, (-Real.sin (p2 0)) • p2, 0]) 0 := by
        rw [hasFDerivAt_pi]; intro k; fin_cases k
        · exact (Real.hasDerivAt_sin (p2 0)).comp_hasFDerivAt 0 p2.hasFDerivAt
        · exact (Real.hasDerivAt_cos (p2 0)).comp_hasFDerivAt 0 p2.hasFDerivAt
        · exact hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))
      exact cle.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
    change inner ℝ (twistedAmbientVec 0 0)
      (fderiv ℝ (twistedAmbientVec 1) 0 (twistedAmbientVec 2 0)) = 1
    rw [hf1.fderiv, PiLp.inner_apply, Fin.sum_univ_three]
    simp [twistedAmbientVec, p2, cle]
  have hu0_const : (fun y ↦ inner ℝ (F.b 0 y) (F.b 0 y)) = fun _ ↦ (1 : ℝ) :=
    funext fun y ↦ by simpa using F.b_inner (mem_univ y) 0 0
  have hu1_const : (fun y ↦ inner ℝ (F.b 1 y) (F.b 0 y)) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by simpa using F.b_inner (mem_univ y) 1 0
  have hdu0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y ↦ inner ℝ (F.b 0 y) (F.b 0 y)) 0 (F.b 2 0) = 0 := by
    rw [hu0_const, mvfderiv_const, zero_apply]
  have hdu1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y ↦ inner ℝ (F.b 1 y) (F.b 0 y)) 0 (F.b 2 0) = 0 := by
    rw [hu1_const, mvfderiv_const, zero_apply]
  have hf0 : euclideanPlaneIncl 0 = 0 := by ext i; fin_cases i <;> simp [euclideanPlaneIncl]
  have hne : curl3D euclideanStdOrientation3 (F.b 0) 0 ≠
      rot2D euclideanStdOrientation2 (F.bz 0) 0 • F.b 2 0 := by
    intro heq
    have hc0 := F.inner_curl3D_b0_eq euclideanStdOrientation3 (x := 0) (mem_univ 0)
      isIsometricEmbedding_euclideanPlaneIncl.isIsometricImmersion
      (twistedPlaneFrame_ambientVol_eq _)
      (F.b_contMDiffAt (mem_univ _) 0) (fun z _ ↦ hrel z)
    rw [hf0, ht12, ht22, hg2, hdu1, show inner ℝ (F.b 0 0) (F.b 0 0) = 1 from
      by simpa using F.b_inner (mem_univ 0) 0 0] at hc0
    have hlhs : inner ℝ (curl3D euclideanStdOrientation3 (F.b 0) 0) (F.b 0 0) = 0 := by
      rw [heq, real_inner_smul_left, F.b_inner (mem_univ 0) 2 0]; simp
    rw [hlhs] at hc0; norm_num at hc0
  exact ⟨hrel, ht11, ht12, ht22, hg2, by rw [hdu0, ht11, ht12]; ring,
    by rw [hdu1, ht12, ht22]; ring, hne⟩

end EuclideanCounterexamples

end Papers.arxiv_2405_11562
