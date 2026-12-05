module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso García-Parrado, "The
   $\mathcal{C}$-connection and the 4-dimensional Einstein spaces", arXiv:2409.17949,
   https://arxiv.org/abs/2409.17949, DOI: https://doi.org/10.1016/j.geomphys.2025.105419.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2409_17949.WeylConnection
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The Gover–Nurowski Concomitant and Local Conformal-Einstein Spaces

Formalization of the first half of Section 4 of Alfonso
García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*
(`arXiv:2409.17949v1`):

1. **Open-submanifold restriction naturality**: naturality of conformal rescaling, curvature,
   Ricci, scalar curvature, Schouten, Weyl, quadratic Weyl scalar, Cotton, and `lambdaForm` under
   `restrictOpenTangentSpace U` on an open submanifold `U : TopologicalSpace.Opens M`.
2. **Gover–Nurowski concomitant and conformal invariance**: `goverNurowskiRawBilin` ($L_{ab} +
\nabla_a \Lambda_b +
   \Lambda_a \Lambda_b$) and its trace-free projection `goverNurowskiTensor` ($E_{ab}$), vanishing
   on 4D Einstein manifolds, and conformal invariance $\tilde{E}_{ab} = E_{ab}$ at every point with
   nonvanishing Weyl scalar in dimension four.
3. **Local conformal-Einstein characterization**: open-submanifold
   definition `IsLocallyConformallyEinstein` and full proof under standard Lean axioms of
   `IsLocallyConformallyEinstein g ↔ ∀ x, goverNurowskiTensor g x = 0` on every 4-dimensional
   Weyl-nondegenerate smooth Hausdorff pseudo-Riemannian manifold via the manifold Poincaré lemma
   and Einstein's constancy theorem.

## Main declarations

- `curvatureTensor_restrictOpenTangentSpace`, `ricciTensor_restrictOpenTangentSpace`,
  `scalarCurvature_restrictOpenTangentSpace`, `schoutenTensor_restrictOpenTangentSpace`,
  `weylTensor_restrictOpenTangentSpace`, `weylScalar_restrictOpenTangentSpace`,
  `cottonTensor_restrictOpenTangentSpace`, `lambdaForm_restrictOpenTangentSpace`,
  `goverNurowskiTensor_restrictOpenTangentSpace`.
- `goverNurowskiRawBilin`, `goverNurowskiTensor`, `goverNurowskiTensor_eq_zero_of_isEinstein`,
  `goverNurowskiTensor_conformalScale`, `goverNurowskiTensor_conformalScale_eq`.
- `IsLocallyConformallyEinstein`, `isLocallyConformallyEinstein_iff_goverNurowskiTensor_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2409.17949v1`), Section 4:
- `\label{eq:ideal-einstein}`: `goverNurowskiRawBilin`, `goverNurowskiTensor`,
  `goverNurowskiTensor_eq_zero_of_isEinstein`.
- `\label{theo:ideal-einstein}`: `goverNurowskiTensor_conformalScale`,
  `goverNurowskiTensor_conformalScale_eq`, `IsLocallyConformallyEinstein`,
  `isLocallyConformallyEinstein_iff_goverNurowskiTensor_eq_zero`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Set TauCeti.Manifold ContMDiffNondegenerateMetric TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_17949

noncomputable section

/-! ### 1. Open-Submanifold Restriction Naturality -/

section OpenRestrictionConformal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restricting a conformally rescaled metric `Θ^2 g₀` to an open submanifold `U` agrees with
conformally rescaling `g₀.restrictOpenTangentSpace U` by `Θ ∘ Subtype.val`. -/
theorem conformalScale_restrictOpenTangentSpace
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (U : Opens M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).restrictOpenTangentSpace U =
      (g₀.restrictOpenTangentSpace U).conformalScale (Θ ∘ Subtype.val)
        (hΘ.comp contMDiff_subtype_val) (fun x ↦ hΘ_pos x.1) := by
  ext x u v; simp only [restrictOpenTangentSpace_apply, conformalScale_apply, Function.comp_apply]

/-- Conformal relatedness of metrics is preserved under restriction to any open submanifold `U`. -/
theorem restrictOpenTangentSpace_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (U : Opens M) :
    AreConformallyRelated (g.restrictOpenTangentSpace U) (g₀.restrictOpenTangentSpace U) := by
  rcases (areConformallyRelated_iff g g₀).1 h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact (areConformallyRelated_iff _ _).2 ⟨Θ ∘ Subtype.val, hΘ.comp contMDiff_subtype_val,
    fun x ↦ hΘ_pos x.1, (conformalScale_restrictOpenTangentSpace g₀) Θ hΘ hΘ_pos U⟩

private lemma dualBasis_map_tangentSpaceOpenEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    (g x.1).toBilinForm.dualBasis (g.nondegenerate x.1)
        (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv) i =
      tangentSpaceOpenEquiv (I := I) x
        (((g.restrictOpenTangentSpace U x).toBilinForm.dualBasis
          ((g.restrictOpenTangentSpace U).nondegenerate x) b) i) := by
  let gU := g.restrictOpenTangentSpace U
  have hd : ((g x.1).toBilinForm.dualBasis (g.nondegenerate x.1)
      (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv) : ι → TangentSpace I x.1) =
      fun k ↦ tangentSpaceOpenEquiv (I := I) x
        (((gU x).toBilinForm.dualBasis (gU.nondegenerate x) b) k) :=
    (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate x.1)
      (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv) _).2 fun p q ↦ by
      rw [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearMap.toBilinForm_apply, ← g.restrictOpenTangentSpace_apply U x]
      exact (gU x).toBilinForm.apply_dualBasis_left (gU.nondegenerate x) b p q
  exact congrFun hd i

omit [IsManifold I ∞ M] in
private lemma tangentSpaceOpenEquiv_mpullback_subtype {U : Opens M}
    (X : Π y : M, TangentSpace I y) (x : U) :
    tangentSpaceOpenEquiv (I := I) x (VectorField.mpullback I I (Subtype.val : U → M) X x) =
      X x.1 := by
  have hinv : (mfderiv I I (Subtype.val : U → M) x).IsInvertible :=
    ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩
  simpa only [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    using hinv.self_apply_inverse (X x.1)

omit [IsManifold I ∞ M] in
private lemma mvfderiv_comp_subtype_val_apply_open {U : Opens M} {f : M → ℝ} {x : U}
    (hf : MDiffAt f x.1) (w : TangentSpace I x) :
    mvfderiv I (f ∘ (Subtype.val : U → M)) x w =
      mvfderiv I f x.1 (tangentSpaceOpenEquiv (I := I) x w) := by
  rw [mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp x hf ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply]

private lemma mdifferentiableAt_restrictOpen_oneForm_iff {U : Opens M}
    (α : (y : M) → TangentSpace I y →L[ℝ] ℝ) (x : U) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : U ↦ TangentSpace I z →L[ℝ] ℝ) y
        ((α y.1).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) x ↔
      MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
          (α y)) x.1 := by
  have hev : (fun y : U ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I : U → Type _) ℝ
        (Bundle.Trivial U ℝ) x y x y
        ((α y.1).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap)) =ᶠ[𝓝 x]
      (fun z : M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) ℝ
        (Bundle.Trivial M ℝ) x.1 z x.1 z (α z)) ∘ Subtype.val := by
    filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x]
      with y hy
    ext w; simp only [Function.comp_apply, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.eq_trivialization, Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hy]
  rw [mdifferentiableAt_hom_bundle, mdifferentiableAt_hom_bundle]
  exact ⟨fun ⟨_, hU⟩ ↦ ⟨mdifferentiableAt_id,
      (mdifferentiableAt_comp_subtype_val_iff (x := x)).mp (hU.congr_of_eventuallyEq hev.symm)⟩,
    fun ⟨_, hM⟩ ↦ ⟨mdifferentiableAt_id,
      ((mdifferentiableAt_comp_subtype_val_iff (x := x)).mpr hM).congr_of_eventuallyEq hev⟩⟩

end OpenRestrictionConformal

section OpenRestrictionCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma exists_contMDiff_mpullback_subtype_eq {U : Opens M} {x : U}
    (u : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y,
      CMDiff ∞ (T% X) ∧ VectorField.mpullback I I (Subtype.val : U → M) X x = u ∧
        X x.1 = tangentSpaceOpenEquiv (I := I) x u := by
  obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq I E ∞ (tangentSpaceOpenEquiv (I := I) x u)
  exact ⟨X, hX, (tangentSpaceOpenEquiv (I := I) x).injective
    ((tangentSpaceOpenEquiv_mpullback_subtype X x).trans hXu), hXu⟩

/-- Open-submanifold naturality of the Levi-Civita `(1, 3)` curvature tensor under
`tangentSpaceOpenEquiv`. -/
theorem curvatureTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v w : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x
        ((g.restrictOpenTangentSpace U).leviCivitaConnection.curvatureTensor x u v w) =
      g.leviCivitaConnection.curvatureTensor x.1
        (tangentSpaceOpenEquiv (I := I) x u)
        (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  let gU := g.restrictOpenTangentSpace U; let hf := g.isLocalIsometry_subtype_val U
  have hLCU := gU.isLeviCivitaConnection_leviCivitaConnection
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, rfl, hXu⟩ := exists_contMDiff_mpullback_subtype_eq u
  obtain ⟨Y, hY, rfl, hYv⟩ := exists_contMDiff_mpullback_subtype_eq v
  obtain ⟨Z, hZ, rfl, hZw⟩ := exists_contMDiff_mpullback_subtype_eq w
  have hp {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      CMDiff ∞ (T% (VectorField.mpullback I I (Subtype.val : U → M) W)) :=
    hW.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp)
  rw [← hXu, ← hYv, ← hZw, g.leviCivitaConnection.curvatureTensor_apply x.1 hX hY hZ,
    gU.leviCivitaConnection.curvatureTensor_apply x (hp hX) (hp hY) (hp hZ),
    curvatureOperator_apply, curvatureOperator_apply, map_sub, map_sub]
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hpull {W : Π y : M, TangentSpace I y} :
      (fun y : U ↦ gU.leviCivitaConnection (VectorField.mpullback I I Subtype.val Z) y
        (VectorField.mpullback I I Subtype.val W y)) =
        VectorField.mpullback I I Subtype.val (fun y ↦ g.leviCivitaConnection Z y (W y)) :=
    funext fun y ↦ hf.mpullback_apply_mpullback_of_isLeviCivitaConnection hLCU hLC (hZd y.1)
  have hsm {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      MDiff (T% (fun y ↦ g.leviCivitaConnection Z y (W y))) :=
    (g.leviCivitaConnection.contMDiff_apply hW (by simpa using hZ)).mdifferentiable (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) U :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hbr : mlieBracket I (VectorField.mpullback I I (Subtype.val : U → M) X)
        (VectorField.mpullback I I (Subtype.val : U → M) Y) x =
      VectorField.mpullback I I Subtype.val (mlieBracket I X Y) x :=
    (mpullback_mlieBracket (hX.mdifferentiable (by simp) x.1) (hY.mdifferentiable (by simp) x.1)
      hf.contMDiff.contMDiffAt (by simp)).symm
  rw [hpull, hpull, hbr,
    IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC (hsm hY x.1),
    IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC (hsm hX x.1),
    IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC (hZd x.1),
    tangentSpaceOpenEquiv_mpullback_subtype X x,
    tangentSpaceOpenEquiv_mpullback_subtype Y x,
    tangentSpaceOpenEquiv_mpullback_subtype (mlieBracket I X Y) x]

/-- Open-submanifold naturality of the lowered `(0, 4)` Riemann curvature tensor. -/
theorem riemannTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v w z : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).riemannTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w z =
      g.riemannTensor g.leviCivitaConnection x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) (tangentSpaceOpenEquiv (I := I) x z) := by
  rw [riemannTensor_apply, riemannTensor_apply, restrictOpenTangentSpace_apply,
    curvatureTensor_restrictOpenTangentSpace]

/-- Open-submanifold naturality of the Levi-Civita Ricci tensor. -/
theorem ricciTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).leviCivitaConnection.ricciTensor x u v =
      g.leviCivitaConnection.ricciTensor x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(g.restrictOpenTangentSpace U).ricciTensor_eq_sum_riemannTensor_dualBasis _ x b u v,
    g.ricciTensor_eq_sum_riemannTensor_dualBasis _ x.1
      (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_map_tangentSpaceOpenEquiv g U x b i, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, riemannTensor_restrictOpenTangentSpace]

/-- Open-submanifold naturality of the Levi-Civita scalar curvature. -/
theorem scalarCurvature_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U) :
    (g.restrictOpenTangentSpace U).scalarCurvature
        (g.restrictOpenTangentSpace U).leviCivitaConnection x =
      g.scalarCurvature g.leviCivitaConnection x.1 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [scalarCurvature_def, scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _
      (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualBasis_map_tangentSpaceOpenEquiv g U x b i, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ricciTensor_restrictOpenTangentSpace]

/-- Open-submanifold naturality of the Levi-Civita Schouten tensor. -/
theorem schoutenTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).schoutenTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v =
      g.schoutenTensor g.leviCivitaConnection x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace,
    ricciTensor_restrictOpenTangentSpace, scalarCurvature_restrictOpenTangentSpace,
    restrictOpenTangentSpace_apply]

/-- Open-submanifold naturality of the lowered `(0, 4)` Weyl curvature tensor. -/
theorem weylTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v w z : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).weylTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w z =
      g.weylTensor g.leviCivitaConnection x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) (tangentSpaceOpenEquiv (I := I) x z) := by
  simp only [weylTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    riemannTensor_restrictOpenTangentSpace, schoutenTensor_restrictOpenTangentSpace,
    restrictOpenTangentSpace_apply]

/-- Open-submanifold naturality of the quadratic Weyl curvature scalar `weylScalar`. -/
theorem weylScalar_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U) :
    (g.restrictOpenTangentSpace U).weylScalar x = g.weylScalar x.1 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [weylScalar_eq_sum_dualBasis _ x b, weylScalar_eq_sum_dualBasis _ x.1
    (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← dualBasis_map_tangentSpaceOpenEquiv g U x b, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, weylTensor_restrictOpenTangentSpace]

/-- Restriction to an open submanifold `U` preserves `IsWeylNondegenerate`. -/
theorem restrictOpenTangentSpace_of_isWeylNondegenerate
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : (IsWeylNondegenerate g))
    (U : Opens M) : (IsWeylNondegenerate (g.restrictOpenTangentSpace U)) :=
  (isWeylNondegenerate_iff (g.restrictOpenTangentSpace U)).mpr fun x ↦ by
    rw [weylScalar_restrictOpenTangentSpace]; exact weylScalar_ne_zero_of_isWeylNondegenerate hg x.1

/-- Open-submanifold naturality of `derivSchoutenTensor` for the Levi-Civita connection. -/
theorem derivSchoutenTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).derivSchoutenTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w =
      g.derivSchoutenTensor g.leviCivitaConnection x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  let gU := g.restrictOpenTangentSpace U; let hf := g.isLocalIsometry_subtype_val U
  have hLCU := gU.isLeviCivitaConnection_leviCivitaConnection
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, rfl, hXu⟩ := exists_contMDiff_mpullback_subtype_eq u
  obtain ⟨Y, hY, rfl, hYv⟩ := exists_contMDiff_mpullback_subtype_eq v
  have hXd : MDiffAt (T% X) x.1 := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x.1 := hY.mdifferentiableAt (by simp)
  have hpair : (fun y : U ↦ gU.schoutenTensor gU.leviCivitaConnection y
      (VectorField.mpullback I I Subtype.val X y) (VectorField.mpullback I I Subtype.val Y y)) =
      (fun y : M ↦ g.schoutenTensor g.leviCivitaConnection y (X y) (Y y)) ∘ Subtype.val :=
    funext fun y ↦ by
      rw [Function.comp_apply, schoutenTensor_restrictOpenTangentSpace,
        tangentSpaceOpenEquiv_mpullback_subtype X y, tangentSpaceOpenEquiv_mpullback_subtype Y y]
  rw [← hXu, ← hYv, g.derivSchoutenTensor_apply g.leviCivitaConnection hXd hYd,
    gU.derivSchoutenTensor_apply gU.leviCivitaConnection
      (hf.mdifferentiableAt_mpullback hXd) (hf.mdifferentiableAt_mpullback hYd),
    hpair, mvfderiv_comp_subtype_val_apply_open
      (g.mdifferentiableAt_schoutenTensor_apply g.leviCivitaConnection hXd hYd),
    schoutenTensor_restrictOpenTangentSpace, schoutenTensor_restrictOpenTangentSpace,
    IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC hXd,
    IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC hYd, hXu, hYv]

/-- Open-submanifold naturality of the Levi-Civita Cotton tensor. -/
theorem cottonTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).cottonTensor
        (g.restrictOpenTangentSpace U).leviCivitaConnection x u v w =
      g.cottonTensor g.leviCivitaConnection x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  simp only [cottonTensor_apply, derivSchoutenTensor_restrictOpenTangentSpace]

/-- Open-submanifold naturality of `weylCottonForm`. -/
theorem weylCottonForm_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (v : TangentSpace I x) :
    (weylCottonForm (g.restrictOpenTangentSpace U)) x v =
      (weylCottonForm g) x.1 (tangentSpaceOpenEquiv (I := I) x v) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [weylCottonForm_eq_sum_dualBasis _ x b v, weylCottonForm_eq_sum_dualBasis _ x.1
    (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [← dualBasis_map_tangentSpaceOpenEquiv g U x b, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, weylTensor_restrictOpenTangentSpace,
    cottonTensor_restrictOpenTangentSpace]

/-- Open-submanifold naturality of the concomitant 1-form `lambdaForm`. -/
theorem lambdaForm_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (v : TangentSpace I x) :
    (lambdaForm (g.restrictOpenTangentSpace U)) x v =
      (lambdaForm g) x.1 (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [lambdaForm_apply, lambdaForm_apply, weylScalar_restrictOpenTangentSpace,
    weylCottonForm_restrictOpenTangentSpace]

private lemma hom_trivial_restrictOpenTangentSpace_lambdaForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
        (lambdaForm (g.restrictOpenTangentSpace U)) x u v =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  let gU := g.restrictOpenTangentSpace U; let hf := g.isLocalIsometry_subtype_val U
  have hLCU := gU.isLeviCivitaConnection_leviCivitaConnection
  have hLC := g.isLeviCivitaConnection_leviCivitaConnection
  have hΛeq : (lambdaForm gU) = fun y : U ↦
      ((lambdaForm g) y.1).comp (tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap := by
    funext y; ext w; exact (lambdaForm_restrictOpenTangentSpace g) U y w
  by_cases hdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((lambdaForm g) y)) x.1
  · have hdiffU : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((lambdaForm gU) y)) x := by
      rw [hΛeq]; exact (mdifferentiableAt_restrictOpen_oneForm_iff (lambdaForm g) x).mpr hdiff
    obtain ⟨V, hV, rfl, hVv⟩ := exists_contMDiff_mpullback_subtype_eq v
    have hVd : MDiffAt (T% V) x.1 := hV.mdifferentiableAt (by simp)
    have hpair_diff : MDiffAt (fun y : M ↦ (lambdaForm g) y (V y)) x.1 := by
      simpa [mdifferentiableAt_section] using hdiff.clm_bundle_apply hVd
    have hpair : (fun y : U ↦ (lambdaForm gU) y (VectorField.mpullback I I Subtype.val V y)) =
        (fun y : M ↦ (lambdaForm g) y (V y)) ∘ Subtype.val :=
      funext fun y ↦ by
        rw [Function.comp_apply, lambdaForm_restrictOpenTangentSpace,
          tangentSpaceOpenEquiv_mpullback_subtype V y]
    rw [← hVv, g.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hdiff hVd,
      gU.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hdiffU
        (hf.mdifferentiableAt_mpullback hVd),
      CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply, hpair,
      mvfderiv_comp_subtype_val_apply_open hpair_diff, lambdaForm_restrictOpenTangentSpace,
      IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback g hLCU hLC hVd]
  · have hdiffU : ¬ MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (fun y : U ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((lambdaForm gU) y)) x := by
      rw [hΛeq]; exact (mdifferentiableAt_restrictOpen_oneForm_iff (lambdaForm g) x).not.mpr hdiff
    rw [gU.leviCivitaConnection.hom_eq_zero_of_not_mdifferentiableAt
        (CovariantDerivative.trivial ℝ) hdiffU,
      g.leviCivitaConnection.hom_eq_zero_of_not_mdifferentiableAt
        (CovariantDerivative.trivial ℝ) hdiff]
    simp only [_root_.zero_apply]

end OpenRestrictionCurvature

/-! ### 2. Gover–Nurowski Concomitant $E_{ab}$ and Conformal Invariance -/

section GoverNurowskiConcomitant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The unprojected **Gover–Nurowski bilinear concomitant** $L_{ab} + \nabla_a \Lambda_b +
\Lambda_a \Lambda_b$ of a smooth nondegenerate metric `g` at `x ∈ M`. -/
def goverNurowskiRawBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  g.schoutenTensor g.leviCivitaConnection x +
    ContinuousLinearMap.toLinearMap₁₂
      (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x) +
    ((lambdaForm g) x).toLinearMap.smulRight ((lambdaForm g) x).toLinearMap
theorem goverNurowskiRawBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (goverNurowskiRawBilin g) x =
      g.schoutenTensor g.leviCivitaConnection x +
        ContinuousLinearMap.toLinearMap₁₂
          (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x) +
        ((lambdaForm g) x).toLinearMap.smulRight ((lambdaForm g) x).toLinearMap := by rfl
@[simp, grind =] theorem goverNurowskiRawBilin_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (a b : TangentSpace I x) :
    (goverNurowskiRawBilin g) x a b =
      g.schoutenTensor g.leviCivitaConnection x a b +
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b +
        (lambdaForm g) x a * (lambdaForm g) x b := by rfl

/-- The **Gover–Nurowski conformal-Einstein tensor**
$E_{ab}(g, \nabla) = \mathrm{TF}_g[L_{ab} + \nabla_a \Lambda_b + \Lambda_a \Lambda_b]$, defined as
the `g`-trace-free part of `(goverNurowskiRawBilin g) x`. -/
def goverNurowskiTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.traceFreePart (g.nondegenerate x) ((goverNurowskiRawBilin g) x)
theorem goverNurowskiTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (goverNurowskiTensor g) x =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x) ((goverNurowskiRawBilin g) x) := by rfl
@[simp, grind =] theorem goverNurowskiTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (a b : TangentSpace I x) :
    (goverNurowskiTensor g) x a b =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x) (goverNurowskiRawBilin g x) a b := by rfl

/-- Open-submanifold naturality of `goverNurowskiRawBilin`. -/
theorem goverNurowskiRawBilin_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v : TangentSpace I x) :
    (goverNurowskiRawBilin (g.restrictOpenTangentSpace U)) x u v =
      (goverNurowskiRawBilin g) x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  rw [goverNurowskiRawBilin_apply, goverNurowskiRawBilin_apply,
    schoutenTensor_restrictOpenTangentSpace, hom_trivial_restrictOpenTangentSpace_lambdaForm,
    lambdaForm_restrictOpenTangentSpace, lambdaForm_restrictOpenTangentSpace]

/-- Open-submanifold naturality of the Gover–Nurowski tensor `goverNurowskiTensor`. -/
theorem goverNurowskiTensor_restrictOpenTangentSpace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Opens M) (x : U)
    (u v : TangentSpace I x) :
    (goverNurowskiTensor (g.restrictOpenTangentSpace U)) x u v =
      (goverNurowskiTensor g) x.1
        (tangentSpaceOpenEquiv (I := I) x u) (tangentSpaceOpenEquiv (I := I) x v) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have htr : ((g.restrictOpenTangentSpace U) x).toBilinForm.metricTrace
        ((g.restrictOpenTangentSpace U).nondegenerate x)
        ((goverNurowskiRawBilin (g.restrictOpenTangentSpace U)) x) =
      (g x.1).toBilinForm.metricTrace (g.nondegenerate x.1) ((goverNurowskiRawBilin g) x.1) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _
        (b.map (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualBasis_map_tangentSpaceOpenEquiv g U x b i, Module.Basis.map_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, goverNurowskiRawBilin_restrictOpenTangentSpace]
  rw [goverNurowskiTensor_apply, goverNurowskiTensor_apply, traceFreePart_apply,
    traceFreePart_apply, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, htr,
    goverNurowskiRawBilin_restrictOpenTangentSpace, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpace_apply]

/-- On every 4-dimensional Einstein pseudo-Riemannian manifold `(M, g)`, `(goverNurowskiTensor g)`
vanishes everywhere. -/
theorem goverNurowskiTensor_eq_zero_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (hdim : Module.finrank ℝ E = 4) (x : M) :
    (goverNurowskiTensor g) x = 0 := by
  rcases isEinstein_iff _ |>.mp hg with ⟨c, hc⟩
  have hΛ : (lambdaForm g) = 0 := funext (lambdaForm_eq_zero_of_isEinstein hg)
  have hraw : (goverNurowskiRawBilin g) x =
      (c / (2 * ((Module.finrank ℝ E : ℝ) - 1))) • (g x).toBilinForm := by
    ext a b
    rw [goverNurowskiRawBilin_apply, schoutenTensor_eq_of_isEinsteinWith hc (by omega) x, hΛ,
      (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)).zero]
    simp
  have hn : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  rw [goverNurowskiTensor_def, hraw, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_self _ _ hn, smul_zero]

omit [T2Space M] in
private lemma hom_trivial_congr_of_eventually_eq
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    {α₁ α₂ : (y : M) → TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hα₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α₁ y)) x) (heq : ∀ᶠ y in 𝓝 x, α₁ y = α₂ y) :
    cov.hom (CovariantDerivative.trivial ℝ) α₁ x =
      cov.hom (CovariantDerivative.trivial ℝ) α₂ x := by
  have hα₂ := hα₁.congr_of_eventuallyEq
    (heq.mono fun y hy ↦ congrArg (TotalSpace.mk' (E →L[ℝ] ℝ) y) hy.symm)
  ext a b
  have hfun : (fun y ↦ α₁ y (extend E b y)) =ᶠ[𝓝 x] fun y ↦ α₂ y (extend E b y) :=
    heq.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα₁ a b,
    cov.hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα₂ a b,
    CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
    hfun.mvfderiv_eq, heq.self_of_nhds]

/-- **Conformal transformation of `goverNurowskiRawBilin` in dimension four**: at any point `x`
where `g₀.weylScalar x ≠ 0`, `goverNurowskiRawBilin` shifts under `g = Θ^2 g₀` purely by a scalar
multiple of `g_x`. -/
theorem goverNurowskiRawBilin_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {x : M} (hx : g₀.weylScalar x ≠ 0) :
    let g := g₀.conformalScale Θ hΘ hΘ_pos
    let Υ := logDerivForm (I := I) Θ
    (goverNurowskiRawBilin g) x =
      (goverNurowskiRawBilin g₀) x +
        ((1 / 2 : ℝ) * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) +
          (lambdaForm g₀) x (g.sharp x (Υ x))) • (g x).toBilinForm := by
  intro g Υ
  have hWg : g.weylScalar x ≠ 0 :=
    (weylScalar_conformalScale_ne_zero_iff g₀ Θ hΘ hΘ_pos (by omega) x).2 hx
  have hopen : IsOpen {y : M | g₀.weylScalar y ≠ 0} :=
    isOpen_ne_fun g₀.continuous_weylScalar continuous_const
  have hΥ_ev : ∀ᶠ y in 𝓝 x, Υ y = ((lambdaForm g) - (lambdaForm g₀)) y :=
    eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦
      (logDerivForm_eq_lambdaForm_sub_of_base g₀) Θ hΘ hΘ_pos hdim hy
  have hΥx := mdifferentiableAt_logDerivForm (I := I) hΘ (fun y ↦ (hΘ_pos y).ne') x
  have hΛ0 := (mdifferentiableAt_lambdaForm g₀) hx
  have hcov_sub : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g₀) x := by
    rw [hom_trivial_congr_of_eventually_eq g.leviCivitaConnection hΥx hΥ_ev]
    exact (g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ))
      |>.isCovariantDerivativeOnUniv.sub ((mdifferentiableAt_lambdaForm g) hWg) hΛ0
  ext a b
  have hsch := g₀.schoutenTensor_conformalScale Θ hΘ hΘ_pos (by omega) x a b; dsimp only at hsch
  have hsymΥ := hom_trivial_logDerivForm_comm g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hΘ (fun y ↦ (hΘ_pos y).ne') x b a
  have hhom0 := g₀.hom_trivial_of_conformalScale Θ hΘ hΘ_pos hΛ0 a b
  have hΥ_ab : g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x a b =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g₀) x a b := by
    simpa only [_root_.sub_apply] using congr($hcov_sub a b)
  have hΛ_pt : (lambdaForm g) x = Υ x + (lambdaForm g₀) x := by
    have hpt := (logDerivForm_eq_lambdaForm_sub_of_base g₀) Θ hΘ hΘ_pos hdim hx
    ext w; simpa [Υ, sub_eq_iff_eq_add] using congr($hpt w).symm
  rw [goverNurowskiRawBilin_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
    goverNurowskiRawBilin_apply, hsch, hsymΥ]
  dsimp only [g, Υ] at hΥ_ab hhom0 hΛ_pt ⊢
  rw [hΥ_ab, hΛ_pt]
  simp only [conformalTransitionTensor_apply, map_sub, map_add, map_smul, _root_.add_apply,
    smul_eq_mul] at hhom0 ⊢
  linarith

/-- **Pointwise conformal invariance of the Gover–Nurowski concomitant $E_{ab}$**: in dimension
four, at every point `x` where `g₀.weylScalar x ≠ 0`,
`(goverNurowskiTensor (g₀.conformalScale Θ hΘ hΘ_pos)) x = (goverNurowskiTensor g₀) x`. -/
theorem goverNurowskiTensor_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {x : M} (hx : g₀.weylScalar x ≠ 0) :
    (goverNurowskiTensor (g₀.conformalScale Θ hΘ hΘ_pos)) x = (goverNurowskiTensor g₀) x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_pos x).ne'
  have hgbilin : (g x).toBilinForm = (Θ x ^ 2) • (g₀ x).toBilinForm := by
    ext a b; exact g₀.conformalScale_apply Θ hΘ hΘ_pos x a b
  have hraw := (goverNurowskiRawBilin_conformalScale g₀) Θ hΘ hΘ_pos hdim hx; dsimp only at hraw
  have hn : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  change (g x).toBilinForm.traceFreePart (g.nondegenerate x) ((goverNurowskiRawBilin g) x) = _
  rw [hraw, LinearMap.BilinForm.traceFreePart_add, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_self _ _ hn, smul_zero, add_zero]
  have hsmul : (g x).toBilinForm.traceFreePart (g.nondegenerate x) ((goverNurowskiRawBilin g₀) x) =
      ((Θ x ^ 2) • (g₀ x).toBilinForm).traceFreePart
        (hgbilin ▸ g.nondegenerate x) ((goverNurowskiRawBilin g₀) x) := by congr 1
  rw [hsmul, LinearMap.BilinForm.traceFreePart_smul_metric (g₀ x).toBilinForm (g₀.nondegenerate x)
    hΘ2 ((goverNurowskiRawBilin g₀) x), ← goverNurowskiTensor_def]

/-- **Global conformal invariance of `goverNurowskiTensor`** on any 4-dimensional
Weyl-nondegenerate pseudo-Riemannian manifold `(M, g₀)`. -/
theorem goverNurowskiTensor_conformalScale_eq
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) (hg₀ : (IsWeylNondegenerate g₀)) :
    (goverNurowskiTensor (g₀.conformalScale Θ hΘ hΘ_pos)) = (goverNurowskiTensor g₀) :=
  funext fun x ↦ (goverNurowskiTensor_conformalScale g₀) Θ hΘ hΘ_pos hdim
    (weylScalar_ne_zero_of_isWeylNondegenerate hg₀ x)

/-- Pointwise conformal invariance of `goverNurowskiTensor` along `AreConformallyRelated` at any
point where `g₀.weylScalar x ≠ 0` (`dim E = 4`). -/
theorem goverNurowskiTensor_eq_of_weylScalar_ne_zero_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (hdim : Module.finrank ℝ E = 4) {x : M}
    (hx : g₀.weylScalar x ≠ 0) :
    (goverNurowskiTensor g) x = (goverNurowskiTensor g₀) x := by
  rcases (areConformallyRelated_iff g g₀).1 h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact (goverNurowskiTensor_conformalScale g₀) Θ hΘ hΘ_pos hdim hx

/-- Global conformal invariance of `goverNurowskiTensor` along `AreConformallyRelated` under
`IsWeylNondegenerate` (`dim E = 4`). -/
theorem goverNurowskiTensor_eq_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (hdim : Module.finrank ℝ E = 4)
    (hg₀ : (IsWeylNondegenerate g₀)) :
    (goverNurowskiTensor g) = (goverNurowskiTensor g₀) :=
  funext fun x ↦ goverNurowskiTensor_eq_of_weylScalar_ne_zero_of_areConformallyRelated h hdim
    (weylScalar_ne_zero_of_isWeylNondegenerate hg₀ x)

end GoverNurowskiConcomitant

/-! ### 3. Local Conformal-Einstein Spaces and Gover–Nurowski Characterization -/

section GoverNurowskiTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A pseudo-Riemannian manifold `(M, g)` is **locally conformally Einstein** if every point
`x ∈ M` admits an open neighborhood `U : Opens M` (`x ∈ U`) on which `g.restrictOpenTangentSpace U`
is conformally related to an Einstein metric `g₀` on `U`. -/
def IsLocallyConformallyEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U)),
    AreConformallyRelated (g.restrictOpenTangentSpace U) g₀ ∧ g₀.IsEinstein

theorem isLocallyConformallyEinstein_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsLocallyConformallyEinstein g) ↔
      ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U)),
        AreConformallyRelated (g.restrictOpenTangentSpace U) g₀ ∧ g₀.IsEinstein := Iff.rfl

@[simp, grind =] theorem isLocallyConformallyEinstein_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsLocallyConformallyEinstein g) ↔
      ∀ x : M, ∃ (U : Opens M) (_ : x ∈ U) (g₀ : ContMDiffNondegenerateMetric (I := I) (M := U)),
        AreConformallyRelated (g.restrictOpenTangentSpace U) g₀ ∧ g₀.IsEinstein := Iff.rfl

/-- Every globally Einstein pseudo-Riemannian metric is locally conformally Einstein. -/
theorem isLocallyConformallyEinstein_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : g.IsEinstein) :
    (IsLocallyConformallyEinstein g) := by
  intro x; rcases isEinstein_iff _ |>.mp hg with ⟨c, hc⟩
  refine ⟨⊤, trivial, g.restrictOpenTangentSpace ⊤, areConformallyRelated_refl _,
    (isEinstein_iff _).mpr ⟨c, (isEinsteinWith_iff _ _ _).mpr fun y ↦ ?_⟩⟩
  ext u v
  have hy := congr($((isEinsteinWith_iff _ _ _).mp hc y.1)
    (tangentSpaceOpenEquiv (I := I) y u) (tangentSpaceOpenEquiv (I := I) y v))
  rw [ricciTensor_restrictOpenTangentSpace, hy]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    restrictOpenTangentSpace_apply, smul_eq_mul]

/-- Conformal invariance of `IsLocallyConformallyEinstein` along `AreConformallyRelated`. -/
theorem isLocallyConformallyEinstein_iff_of_areConformallyRelated
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g₁ g₂) :
    (IsLocallyConformallyEinstein g₁) ↔ (IsLocallyConformallyEinstein g₂) := by
  have haux {p q : ContMDiffNondegenerateMetric (I := I) (M := M)}
      (hpq : AreConformallyRelated p q) (hq : (IsLocallyConformallyEinstein q)) :
      (IsLocallyConformallyEinstein p) := fun x ↦ by
    obtain ⟨U, hxU, g₀, hconf, heinst⟩ := hq x
    exact ⟨U, hxU, g₀,
      (restrictOpenTangentSpace_of_areConformallyRelated hpq U).trans hconf, heinst⟩
  exact ⟨haux h.symm, haux h⟩

private lemma hom_trivial_lambdaForm_comm_of_goverNurowskiTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    (hE : (goverNurowskiTensor g) x = 0) (u v : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x u v =
      g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x v u := by
  have hswap := LinearMap.BilinForm.traceFreePart_sub_swap (g.symm x) (g.nondegenerate x)
    ((goverNurowskiRawBilin g) x) u v
  rw [← goverNurowskiTensor_def, hE] at hswap
  simp only [LinearMap.zero_apply, sub_zero, goverNurowskiRawBilin_apply] at hswap
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hsch := hlc.isMetricCompatible.schoutenTensor_comm hlc.torsion x u v
  linarith

lemma mextDeriv_lambdaForm_eq_zero_of_goverNurowskiTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : (IsWeylNondegenerate g))
    (hE : ∀ y : M, (goverNurowskiTensor g) y = 0) (y : M) :
    TauCeti.mextDeriv (fun z ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I z) ℝ (0 : Fin 1)
        ((lambdaForm g) z)) y = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have ht : g.leviCivitaConnection.torsion y = 0 :=
    congrFun g.isLeviCivitaConnection_leviCivitaConnection.torsion y
  exact (g.leviCivitaConnection.mextDeriv_ofSubsingleton_eq_zero_iff ht
    ((mdifferentiableAt_lambdaForm g) (weylScalar_ne_zero_of_isWeylNondegenerate hg y))).mpr
    (hom_trivial_lambdaForm_comm_of_goverNurowskiTensor_eq_zero (hE y))

lemma ricciTensor_eq_smul_of_mvfderiv_eq_lambdaForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hdim : Module.finrank ℝ E = 4) (hg : (IsWeylNondegenerate g))
    (hE : ∀ z : M, (goverNurowskiTensor g) z = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {S : Set M} (hS_open : IsOpen S) (hprim : ∀ z ∈ S, mvfderiv I f z = (lambdaForm g) z) :
    let g₁ := g.conformalScale (fun z ↦ Real.exp (-f z))
      (Real.contDiff_exp.comp_contMDiff hf.neg) (fun _ ↦ Real.exp_pos _)
    AreConformallyRelated g g₁ ∧
      ∀ z ∈ S, g₁.leviCivitaConnection.ricciTensor z =
        (g₁.scalarCurvature g₁.leviCivitaConnection z / 4) • (g₁ z).toBilinForm := by
  intro g₁
  have hexp_f : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.exp (f z)) :=
    Real.contDiff_exp.comp_contMDiff hf
  have hexp_neg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ Real.exp (-f z)) :=
    Real.contDiff_exp.comp_contMDiff hf.neg
  have hg_eq : g = g₁.conformalScale (fun z ↦ Real.exp (f z)) hexp_f (fun _ ↦ Real.exp_pos _) := by
    ext z u v; simp only [g₁, conformalScale_apply]
    have hexp : Real.exp (f z) ^ 2 * Real.exp (-f z) ^ 2 = 1 := by
      rw [← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
    rw [← mul_assoc, hexp, one_mul]
  refine ⟨(areConformallyRelated_iff _ _).mpr
    ⟨fun z ↦ Real.exp (f z), hexp_f, fun _ ↦ Real.exp_pos _, hg_eq⟩, fun z hzS ↦ ?_⟩
  have hg₁ : (IsWeylNondegenerate g₁) :=
    (isWeylNondegenerate_conformalScale_iff g _ hexp_neg (fun _ ↦ Real.exp_pos _) (by omega)).mpr hg
  have hlog (w : M) : logDerivForm (I := I) (fun q ↦ Real.exp (f q)) w = mvfderiv I f w := by
    rw [logDerivForm_eq_mvfderiv_log (Θ := fun q ↦ Real.exp (f q))
      ((hexp_f w).mdifferentiableAt (by simp)) (Real.exp_ne_zero _)]
    simp only [Real.log_exp]
  have hΛ₁_zero (w : M) (hw : w ∈ S) : (lambdaForm g₁) w = 0 := by
    have hshift := (logDerivForm_eq_lambdaForm_sub_of_base g₁)
      (fun q ↦ Real.exp (f q)) hexp_f (fun _ ↦ Real.exp_pos _) hdim
      (weylScalar_ne_zero_of_isWeylNondegenerate hg₁ w)
    rw [← hg_eq, hlog w, hprim w hw] at hshift
    ext u; have hu := congr($hshift u); simp only [_root_.sub_apply, _root_.zero_apply] at hu ⊢
    linarith
  have hΛ₁_ev : ∀ᶠ w in 𝓝 z, (lambdaForm g₁) w = (0 : (q : M) → TangentSpace I q →L[ℝ] ℝ) w :=
    eventually_of_mem (hS_open.mem_nhds hzS) fun w hw ↦ hΛ₁_zero w hw
  have hhom0 :
      g₁.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g₁) z = 0 := by
    rw [hom_trivial_congr_of_eventually_eq g₁.leviCivitaConnection
      ((mdifferentiableAt_lambdaForm g₁) (weylScalar_ne_zero_of_isWeylNondegenerate hg₁ z)) hΛ₁_ev]
    exact congrFun (g₁.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)).zero z
  have hraw : (goverNurowskiRawBilin g₁) z = g₁.schoutenTensor g₁.leviCivitaConnection z := by
    ext u v; rw [goverNurowskiRawBilin_apply, hhom0, hΛ₁_zero z hzS]; simp
  have hEz : (goverNurowskiTensor g₁) z = 0 := by
    have hinv := (goverNurowskiTensor_conformalScale g₁) (fun q ↦ Real.exp (f q)) hexp_f
      (fun _ ↦ Real.exp_pos _) hdim (weylScalar_ne_zero_of_isWeylNondegenerate hg₁ z)
    rw [← hg_eq, hE z] at hinv; exact hinv.symm
  rw [goverNurowskiTensor_def, hraw] at hEz
  have hsch_eq : g₁.schoutenTensor g₁.leviCivitaConnection z =
      (1 / 2 : ℝ) • g₁.leviCivitaConnection.ricciTensor z -
        ((1 / 12 : ℝ) * g₁.scalarCurvature g₁.leviCivitaConnection z) • (g₁ z).toBilinForm := by
    ext u v; rw [schoutenTensor_four_apply g₁ g₁.leviCivitaConnection hdim z u v]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      smul_eq_mul]
    ring
  have hn : (Module.finrank ℝ (TangentSpace I z) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  rw [hsch_eq, LinearMap.BilinForm.traceFreePart_sub, LinearMap.BilinForm.traceFreePart_smul,
    LinearMap.BilinForm.traceFreePart_smul, LinearMap.BilinForm.traceFreePart_self _ _ hn,
    smul_zero, sub_zero] at hEz
  have htf_ric : (g₁ z).toBilinForm.traceFreePart (g₁.nondegenerate z)
      (g₁.leviCivitaConnection.ricciTensor z) = 0 :=
    (smul_eq_zero.mp hEz).resolve_left (by norm_num)
  rw [LinearMap.BilinForm.traceFreePart_def, sub_eq_zero, ← g₁.scalarCurvature_def,
    TauCeti.finrank_tangentSpace, hdim] at htf_ric
  exact htf_ric

/-- **Gover–Nurowski theorem**: a 4-dimensional Weyl-nondegenerate
smooth Hausdorff pseudo-Riemannian manifold `(M, g)` is locally conformally Einstein if and only if
its Gover–Nurowski tensor `(goverNurowskiTensor g)` vanishes everywhere on `M`. -/
theorem isLocallyConformallyEinstein_iff_goverNurowskiTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hg : (IsWeylNondegenerate g)) :
    (IsLocallyConformallyEinstein g) ↔ ∀ x : M, (goverNurowskiTensor g) x = 0 := by
  refine ⟨fun hloc x ↦ ?_, fun hE x ↦ ?_⟩
  · obtain ⟨U, hxU, g₀, hconf, heinst⟩ := hloc x
    let xU : U := ⟨x, hxU⟩; let e := tangentSpaceOpenEquiv (I := I) xU
    have hWU : (g.restrictOpenTangentSpace U).weylScalar xU ≠ 0 :=
      weylScalar_ne_zero_of_isWeylNondegenerate
        (restrictOpenTangentSpace_of_isWeylNondegenerate hg U) xU
    have hW₀ : g₀.weylScalar xU ≠ 0 := by
      rcases (areConformallyRelated_iff _ _).1 hconf with ⟨Θ, hΘ, hΘ_pos, heq⟩
      rw [heq] at hWU
      exact (weylScalar_conformalScale_ne_zero_iff g₀ Θ hΘ hΘ_pos (by omega) xU).mp hWU
    have hEU : (goverNurowskiTensor (g.restrictOpenTangentSpace U)) xU = 0 := by
      rw [goverNurowskiTensor_eq_of_weylScalar_ne_zero_of_areConformallyRelated hconf hdim hW₀]
      exact goverNurowskiTensor_eq_zero_of_isEinstein heinst hdim xU
    ext a b
    have hab := (goverNurowskiTensor_restrictOpenTangentSpace g) U xU (e.symm a) (e.symm b)
    rw [e.apply_symm_apply, e.apply_symm_apply, hEU] at hab
    exact hab.symm
  · let φ : TauCeti.RoughForm I M ℝ 1 := fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) ((lambdaForm g) y)
    have hφ : TauCeti.IsSmoothForm I (⊤ : ℕ∞) φ :=
      TauCeti.isSmoothForm_ofSubsingleton_iff.mpr (contMDiff_lambdaForm hg)
    have hclosed : ∀ᶠ y in 𝓝 x, TauCeti.mextDeriv φ y = 0 :=
      .of_forall (mextDeriv_lambdaForm_eq_zero_of_goverNurowskiTensor_eq_zero hg hE)
    obtain ⟨V, hV_nhds, ψ, hψ, hdψ⟩ := TauCeti.exists_mextDeriv_eq_nhds (r := ⊤) le_top hφ hclosed
    let f : M → ℝ := fun y ↦ ψ y 0
    have hψ_eq : ψ = TauCeti.RoughForm.ofFunction I f := TauCeti.RoughForm.eq_ofFunction ψ
    have hf : ContMDiff I 𝓘(ℝ) ∞ f := TauCeti.isSmoothForm_ofFunction_iff.mp (hψ_eq ▸ hψ)
    have hprimV (y : M) (hy : y ∈ V) : mvfderiv I f y = (lambdaForm g) y := by
      have hy_eq := hdψ y hy; rw [hψ_eq, TauCeti.mextDeriv_ofFunction] at hy_eq
      exact (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).injective
        hy_eq
    have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
    let W : Set M := connectedComponentIn (interior V) x
    have hxW : x ∈ W := mem_connectedComponentIn (mem_interior_iff_mem_nhds.mpr hV_nhds)
    have hW_open : IsOpen W := isOpen_interior.connectedComponentIn
    have hWV : W ⊆ V := (connectedComponentIn_subset (interior V) x).trans interior_subset
    let U : Opens M := ⟨W, hW_open⟩
    let _ : Nonempty U := ⟨⟨x, hxW⟩⟩
    let _ : PreconnectedSpace U :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    obtain ⟨hconf₁, hric₁⟩ := ricciTensor_eq_smul_of_mvfderiv_eq_lambdaForm hdim hg hE hf hW_open
      (fun y hy ↦ hprimV y (hWV hy))
    let g₁ := g.conformalScale (fun z ↦ Real.exp (-f z))
      (Real.contDiff_exp.comp_contMDiff hf.neg) (fun _ ↦ Real.exp_pos _)
    refine ⟨U, hxW, g₁.restrictOpenTangentSpace U,
      restrictOpenTangentSpace_of_areConformallyRelated hconf₁ U, ?_⟩
    refine (g₁.restrictOpenTangentSpace U).isEinstein_iff_exists_fun (by omega) |>.mpr
      ⟨fun z ↦ g₁.scalarCurvature g₁.leviCivitaConnection z.1 / 4, fun z ↦ ?_⟩
    ext u v
    have hz := congr($(hric₁ z.1 z.2)
      (tangentSpaceOpenEquiv (I := I) z u) (tangentSpaceOpenEquiv (I := I) z v))
    rw [ricciTensor_restrictOpenTangentSpace, hz]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
      restrictOpenTangentSpace_apply, smul_eq_mul]
    rfl

end GoverNurowskiTheorem


end

end Papers.arxiv_2409_17949
