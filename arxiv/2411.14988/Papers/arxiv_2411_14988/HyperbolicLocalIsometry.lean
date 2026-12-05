module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. De, U. C. De, "$\eta$-Ricci Solitons on
   Kenmotsu 3-Manifolds", arXiv:2411.14988, https://arxiv.org/abs/2411.14988. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.SpaceForm
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric

/-!
# Local Isometry of Constant-Curvature `-1` 3-Manifolds with Hyperbolic 3-Space

This file proves Cartan's local space-form theorem in dimension `3` for constant sectional
curvature `-1` under standard Lean axioms: every boundaryless Hausdorff smooth 3-dimensional
Riemannian manifold `(M, g)` with constant sectional curvature `-1` is locally isometric to
hyperbolic 3-space `H³(-1)`, modeled canonically as
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `Papers.arxiv_2411_14988.HyperbolicThreeSpace`: hyperbolic 3-space `H³(-1)`, i.e.,
  `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`.
- `Papers.arxiv_2411_14988.hyperbolicThreeModel`: the canonical model with corners
  `𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))` for `HyperbolicThreeSpace`.
- `Papers.arxiv_2411_14988.IsLocallyIsometricToHyperbolicSpace`: the predicate asserting that
  every point of a Riemannian manifold admits an open neighborhood Riemannian-isometric to an open
  subset of `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`.
- `Papers.arxiv_2411_14988.isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature`:
  Cartan's local isometry theorem for boundaryless Hausdorff smooth 3-manifolds of constant
  sectional curvature `-1`.
- `Papers.arxiv_2411_14988.isLocallyIsometricToHyperbolicSpace_upperHalfSpace`: witness that
  `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` itself satisfies
  `IsLocallyIsometricToHyperbolicSpace`.

## Source correspondence

- `KK_eta_Ricci_soliton_sampleanmatuvt.tex` (`arXiv:2411.14988`):
  - Local isometry to hyperbolic 3-space `H(-1)` in Theorems 3.1 (line 188), 4.1 (line 209),
    and 5.1 (line 233): `IsLocallyIsometricToHyperbolicSpace`,
    `isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature`.
-/

public section

open Bundle CovariantDerivative Manifold Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2411_14988

/-- Hyperbolic 3-space of constant sectional curvature `-1`, modeled canonically as the upper
half-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
abbrev HyperbolicThreeSpace : Type :=
  TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))

/-- The canonical boundaryless model with corners for `HyperbolicThreeSpace`. -/
abbrev hyperbolicThreeModel :
    ModelWithCorners ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A Riemannian manifold `(M, g)` is **locally isometric to hyperbolic 3-space** if every point
`p : M` has an open neighborhood `U` admitting a smooth Riemannian isometry onto an open subset `W`
of `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`, each equipped with the restricted ambient
Riemannian metric. -/
def IsLocallyIsometricToHyperbolicSpace (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ p : M, ∃ (U : Opens M)
    (W : Opens (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))),
    p ∈ U ∧
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
      TauCeti.Manifold.instRiemannianBundleOpen U
    let _ : RiemannianBundle (fun y : W ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
      TauCeti.Manifold.instRiemannianBundleOpen W
    Nonempty (TauCeti.RiemannianIsometry I
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) U W)

/-- Unfolding lemma for `IsLocallyIsometricToHyperbolicSpace`. -/
theorem isLocallyIsometricToHyperbolicSpace_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsLocallyIsometricToHyperbolicSpace I M ↔
      ∀ p : M, ∃ (U : Opens M)
        (W : Opens (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))),
        p ∈ U ∧
        let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
          TauCeti.Manifold.instRiemannianBundleOpen U
        let _ : RiemannianBundle (fun y : W ↦
            TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
          TauCeti.Manifold.instRiemannianBundleOpen W
        Nonempty (TauCeti.RiemannianIsometry I
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) U W) :=
  Iff.rfl

/-- Characterization of `IsLocallyIsometricToHyperbolicSpace`. -/
@[simp, grind =]
theorem isLocallyIsometricToHyperbolicSpace_iff (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsLocallyIsometricToHyperbolicSpace I M ↔
      ∀ p : M, ∃ (U : Opens M)
        (W : Opens (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)))),
        p ∈ U ∧
        let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
          TauCeti.Manifold.instRiemannianBundleOpen U
        let _ : RiemannianBundle (fun y : W ↦
            TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) y) :=
          TauCeti.Manifold.instRiemannianBundleOpen W
        Nonempty (TauCeti.RiemannianIsometry I
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) U W) :=
  Iff.rfl

end Definitions

section LocalIsometry

/-- Orthogonal projection onto the real line spanned by `v` commutes with any linear isometry
equivalence `L`. -/
private theorem starProjection_span_linearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (v w : V) :
    (ℝ ∙ L v).starProjection (L w) = L ((ℝ ∙ v).starProjection w) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := ℝ ∙ L v) ?_ ?_
  · have hmem := Submodule.starProjection_apply_mem (ℝ ∙ v) w
    rw [Submodule.mem_span_singleton] at hmem ⊢
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, by rw [← map_smul, hc]⟩
  · intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [← map_sub, ← map_smul, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
      (Submodule.sub_starProjection_mem_orthogonal w)

/-- Two finite-dimensional real inner product spaces of equal `finrank` are linearly isometric. -/
private theorem exists_linearIsometryEquiv_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (h : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (V ≃ₗᵢ[ℝ] W) :=
  ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr.trans
    (stdOrthonormalBasis ℝ W).repr.symm⟩

/-- The model vector space `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` has real dimension `3`. -/
private theorem finrank_hyperbolicThreeModel :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- Every tangent space of `HyperbolicThreeSpace` has real dimension `3`. -/
private theorem finrank_tangentSpace_hyperbolicThree (q : HyperbolicThreeSpace) :
    Module.finrank ℝ (TangentSpace hyperbolicThreeModel q) = 3 := by
  rw [TauCeti.finrank_tangentSpace, finrank_hyperbolicThreeModel]

/-- Any linear isometry equivalence preserves centered open balls of equal radius. -/
private theorem linearIsometryEquiv_mem_ball {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) {r : ℝ} {v : V} (hv : v ∈ Metric.ball (0 : V) r) :
    L v ∈ Metric.ball (0 : W) r := by
  simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv

/-- Abstract `HasMFDerivAt` for a continuous linear map between normed spaces, avoiding unfolding
`TangentSpace` to the ambient model space. -/
private theorem hasMFDerivAt_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (v : V) :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) A v A :=
  A.hasFDerivAt.hasMFDerivAt

/-- Given a normal ball `Metric.ball 0 r` at `p : M` in a constant-sectional-curvature `-1`
manifold `M` and a linear isometry `L : T_p M ≃ₗᵢ[ℝ] T_{q₀} H³`, the normal-coordinate transfer
`exp_{q₀} ∘ L ∘ log_p` restricts to a smooth Riemannian isometry between the normal neighborhoods
`exp_p '' B(0, r)` and `exp_{q₀} '' B(0, r)`. -/
private def normalBallRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M} {r : ℝ} (hr : 0 < r) (hnorm : IsNormalDomain I M p (Metric.ball 0 r))
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1))
    (L : TangentSpace I p ≃ₗᵢ[ℝ]
      TangentSpace hyperbolicThreeModel (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 2)))) :
    let U : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hnorm.isOpen_image⟩
    let W : Opens HyperbolicThreeSpace :=
      ⟨riemannianExp hyperbolicThreeModel HyperbolicThreeSpace
          (upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 2))) '' Metric.ball 0 r,
        (isNormalDomain_ball_upperHalfSpace
          (E := EuclideanSpace ℝ (Fin 2)) hr).isOpen_image⟩
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := instRiemannianBundleOpen U
    let _ : RiemannianBundle (fun y : W ↦ TangentSpace hyperbolicThreeModel y) :=
      instRiemannianBundleOpen W
    RiemannianIsometry I hyperbolicThreeModel U W := by
  let J := hyperbolicThreeModel
  let q₀ : HyperbolicThreeSpace := upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 2))
  let hnormH : IsNormalDomain J HyperbolicThreeSpace q₀ (Metric.ball 0 r) :=
    isNormalDomain_ball_upperHalfSpace hr
  let U : Opens M := ⟨riemannianExp I M p '' Metric.ball 0 r, hnorm.isOpen_image⟩
  let W : Opens HyperbolicThreeSpace :=
    ⟨riemannianExp J HyperbolicThreeSpace q₀ '' Metric.ball 0 r, hnormH.isOpen_image⟩
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := instRiemannianBundleOpen U
  let _ : RiemannianBundle (fun y : W ↦ TangentSpace J y) := instRiemannianBundleOpen W
  let toFun : U → W := fun x ↦
    ⟨riemannianExp J HyperbolicThreeSpace q₀ (L (riemannianLog I M p (Metric.ball 0 r) x.1)),
      ⟨L (riemannianLog I M p (Metric.ball 0 r) x.1),
        linearIsometryEquiv_mem_ball L (riemannianLog_mem x.2), rfl⟩⟩
  let invFun : W → U := fun y ↦
    ⟨riemannianExp I M p (L.symm (riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1)),
      ⟨L.symm (riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1),
        linearIsometryEquiv_mem_ball L.symm (riemannianLog_mem y.2), rfl⟩⟩
  let Φ : U ≃ₘ^∞⟮I, J⟯ W :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext <| by
        have hv : riemannianLog I M p (Metric.ball 0 r) x.1 ∈ Metric.ball 0 r :=
          riemannianLog_mem x.2
        dsimp only [toFun, invFun]
        rw [hnormH.riemannianLog_riemannianExp (linearIsometryEquiv_mem_ball L hv),
          LinearIsometryEquiv.symm_apply_apply, riemannianExp_riemannianLog x.2]
      right_inv := fun y ↦ Subtype.ext <| by
        have hw : riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1 ∈
            Metric.ball 0 r := riemannianLog_mem y.2
        dsimp only [toFun, invFun]
        rw [hnorm.riemannianLog_riemannianExp (linearIsometryEquiv_mem_ball L.symm hw),
          LinearIsometryEquiv.apply_symm_apply, riemannianExp_riemannianLog y.2]
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff W toFun).mp fun x ↦ by
        have hv : riemannianLog I M p (Metric.ball 0 r) x.1 ∈ Metric.ball 0 r :=
          riemannianLog_mem x.2
        have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞
            (riemannianLog I M p (Metric.ball 0 r)) x.1 :=
          (hnorm.contMDiffOn_riemannianLog x.1 x.2).contMDiffAt (hnorm.isOpen_image.mem_nhds x.2)
        have hL : ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q₀) ∞
            (L : TangentSpace I p → TangentSpace J q₀)
            (riemannianLog I M p (Metric.ball 0 r) x.1) :=
          L.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
        have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace J q₀) J ∞
            (riemannianExp J HyperbolicThreeSpace q₀)
            (L (riemannianLog I M p (Metric.ball 0 r) x.1)) :=
          contMDiffAt_riemannianExp (hnormH.subset_expDomain (linearIsometryEquiv_mem_ball L hv))
        change ContMDiffAt I J ∞
          (riemannianExp J HyperbolicThreeSpace q₀ ∘
            (⇑L ∘ riemannianLog I M p (Metric.ball 0 r) ∘ Subtype.val)) x
        exact hexp.comp x (hL.comp x (hlog.comp x contMDiff_subtype_val.contMDiffAt))
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U invFun).mp fun y ↦ by
        have hw : riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1 ∈
            Metric.ball 0 r := riemannianLog_mem y.2
        have hlog : ContMDiffAt J 𝓘(ℝ, TangentSpace J q₀) ∞
            (riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r)) y.1 :=
          (hnormH.contMDiffOn_riemannianLog y.1 y.2).contMDiffAt (hnormH.isOpen_image.mem_nhds y.2)
        have hLs : ContMDiffAt 𝓘(ℝ, TangentSpace J q₀) 𝓘(ℝ, TangentSpace I p) ∞
            (L.symm : TangentSpace J q₀ → TangentSpace I p)
            (riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1) :=
          L.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
        have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
            (L.symm (riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) y.1)) :=
          contMDiffAt_riemannianExp
            (hnorm.subset_expDomain (linearIsometryEquiv_mem_ball L.symm hw))
        change ContMDiffAt J I ∞
          (riemannianExp I M p ∘
            (⇑L.symm ∘ riemannianLog J HyperbolicThreeSpace q₀ (Metric.ball 0 r) ∘ Subtype.val)) y
        exact hexp.comp y (hLs.comp y (hlog.comp y contMDiff_subtype_val.contMDiffAt)) }
  refine { toDiffeomorph := Φ, inner_mfderiv' := ?_ }
  intro x a b
  revert a b
  rcases x with ⟨_, ⟨v, hv, rfl⟩⟩
  intro a b
  let x : U := ⟨riemannianExp I M p v, ⟨v, hv, rfl⟩⟩
  change inner ℝ (mfderiv I J Φ x a) (mfderiv I J Φ x b) = inner ℝ a b
  rw [inner_tangentSpace_open W (Φ x), inner_tangentSpace_open U x]
  let f : M → HyperbolicThreeSpace := fun q ↦
    riemannianExp J HyperbolicThreeSpace q₀ (L (riemannianLog I M p (Metric.ball 0 r) q))
  have hcomp : (Subtype.val : W → HyperbolicThreeSpace) ∘ Φ = f ∘ (Subtype.val : U → M) := rfl
  have hΦ_diff : MDifferentiableAt I J Φ x := Φ.mdifferentiable (by simp) x
  set a' : TangentSpace I (riemannianExp I M p v) := tangentSpaceOpenEquiv (I := I) x a
  set b' : TangentSpace I (riemannianExp I M p v) := tangentSpaceOpenEquiv (I := I) x b
  set v₀ : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) (riemannianExp I M p v)
  have hv₀ : v₀ = v := hnorm.riemannianLog_riemannianExp hv
  have hv₀_mem : v₀ ∈ Metric.ball 0 r := hv₀.symm ▸ hv
  have h1 : HasMFDerivAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
      (riemannianExp I M p v)
      (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
        (riemannianExp I M p v)) :=
    (hnorm.mdifferentiableAt_riemannianLog ⟨v, hv, rfl⟩).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J q₀)
      (L : TangentSpace I p → TangentSpace J q₀) v₀ L.toContinuousLinearMap :=
    hasMFDerivAt_clm L.toContinuousLinearMap v₀
  have h3 : HasMFDerivAt 𝓘(ℝ, TangentSpace J q₀) J
      (riemannianExp J HyperbolicThreeSpace q₀) (L v₀)
      (mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀) (L v₀)) :=
    ((contMDiffAt_riemannianExp (hnormH.subset_expDomain
      (linearIsometryEquiv_mem_ball L hv₀_mem))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf_diff : MDifferentiableAt I J f (riemannianExp I M p v) :=
    (h3.comp (riemannianExp I M p v) (h2.comp (riemannianExp I M p v) h1)).mdifferentiableAt
  have hvalW : MDifferentiableAt J J (Subtype.val : W → HyperbolicThreeSpace) (Φ x) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hvalU : MDifferentiableAt I I (Subtype.val : U → M) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hderiv_comp :
      (mfderiv J J (Subtype.val : W → HyperbolicThreeSpace) (Φ x)).comp (mfderiv I J Φ x) =
        (mfderiv I J f (riemannianExp I M p v)).comp
          (mfderiv I I (Subtype.val : U → M) x) := by
    rw [← mfderiv_comp x hvalW hΦ_diff, ← mfderiv_comp x hf_diff hvalU, hcomp]
  have hmap (c : TangentSpace I x) :
      tangentSpaceOpenEquiv (I := J) (Φ x) (mfderiv I J Φ x c) =
        mfderiv I J f (riemannianExp I M p v) (tangentSpaceOpenEquiv (I := I) x c) := by
    have hL := DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := J) (Φ x))
      (mfderiv I J Φ x c)
    have hR := DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := I) x) c
    have hC := DFunLike.congr_fun hderiv_comp c
    exact hL.symm.trans (hC.trans (congrArg (mfderiv I J f (riemannianExp I M p v)) hR))
  erw [hmap a, hmap b]
  have hmf : mfderiv I J f (riemannianExp I M p v) =
      (mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀) (L v₀)).comp
        (L.toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
            (riemannianExp I M p v))) :=
    (h3.comp (riemannianExp I M p v) (h2.comp (riemannianExp I M p v) h1)).mfderiv
  set w₁ : TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
      (riemannianExp I M p v) a'
  set w₂ : TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
      (riemannianExp I M p v) b'
  have hfa' : mfderiv I J f (riemannianExp I M p v) a' =
      mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀)
        (L v₀) (L w₁) := by
    rw [hmf]; rfl
  have hfb' : mfderiv I J f (riemannianExp I M p v) b' =
      mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀)
        (L v₀) (L w₂) := by
    rw [hmf]; rfl
  erw [hfa', hfb']
  have hcurvM := (hasConstantSectionalCurvature_iff _ _ _).mp hK
  have hcurvH := (hasConstantSectionalCurvature_iff _ _ _).mp
    (UpperHalfSpace.hasConstantSectionalCurvature (E := EuclideanSpace ℝ (Fin 2)))
  have hH := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := J)
    (M := HyperbolicThreeSpace) (p := q₀) (v := L v₀) (κ := -1)
    (hnormH.subset_expDomain (linearIsometryEquiv_mem_ball L hv₀_mem))
    (fun _ _ ↦ hcurvH _) (L w₁) (L w₂)
  have hM := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I)
    (M := M) (p := p) (v := v) (κ := -1) (hnorm.subset_expDomain hv)
    (fun _ _ ↦ hcurvM _) w₁ w₂
  have hinv_a : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w₁ = a' :=
    DFunLike.congr_fun (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) a'
  have hinv_b : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w₂ = b' :=
    DFunLike.congr_fun (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) b'
  change inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀) (L v₀) (L w₁))
      (mfderiv 𝓘(ℝ, TangentSpace J q₀) J (riemannianExp J HyperbolicThreeSpace q₀)
        (L v₀) (L w₂)) =
    inner ℝ a' b'
  rw [hH, hv₀, starProjection_span_linearIsometryEquiv L v w₁,
    starProjection_span_linearIsometryEquiv L v w₂, ← map_sub, ← map_sub,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map, ← hM, hinv_a, hinv_b]

/-- **Cartan's local space-form theorem (hyperbolic 3-space)**: every boundaryless Hausdorff
smooth 3-dimensional Riemannian manifold with constant sectional curvature `-1` is locally
isometric to hyperbolic 3-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`. -/
theorem isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 3)
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-1)) :
    IsLocallyIsometricToHyperbolicSpace I M := by
  rw [isLocallyIsometricToHyperbolicSpace_iff]
  intro p
  obtain ⟨r, hr, hnorm⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  let q₀ : HyperbolicThreeSpace := upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 2))
  have hfin : Module.finrank ℝ (TangentSpace I p) =
      Module.finrank ℝ (TangentSpace hyperbolicThreeModel q₀) := by
    rw [TauCeti.finrank_tangentSpace, hdim, finrank_tangentSpace_hyperbolicThree]
  obtain ⟨L⟩ := exists_linearIsometryEquiv_of_finrank_eq hfin
  let hnormH : IsNormalDomain hyperbolicThreeModel HyperbolicThreeSpace q₀ (Metric.ball 0 r) :=
    isNormalDomain_ball_upperHalfSpace hr
  refine ⟨⟨riemannianExp I M p '' Metric.ball 0 r, hnorm.isOpen_image⟩,
    ⟨riemannianExp hyperbolicThreeModel HyperbolicThreeSpace q₀ '' Metric.ball 0 r,
      hnormH.isOpen_image⟩,
    hnorm.self_mem_image, ⟨normalBallRiemannianIsometry hr hnorm hK L⟩⟩

/-- Witness that hyperbolic 3-space `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))` itself is
locally isometric to hyperbolic 3-space. -/
theorem isLocallyIsometricToHyperbolicSpace_upperHalfSpace :
    IsLocallyIsometricToHyperbolicSpace
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
  isLocallyIsometricToHyperbolicSpace_of_hasConstantSectionalCurvature
    finrank_hyperbolicThreeModel
    (UpperHalfSpace.hasConstantSectionalCurvature (E := EuclideanSpace ℝ (Fin 2)))

end LocalIsometry

end Papers.arxiv_2411_14988
