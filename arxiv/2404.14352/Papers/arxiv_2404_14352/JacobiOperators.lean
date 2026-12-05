module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, J. A. Alvarez-Garcia,
   "Integration of first-order ODEs by Jacobi fields", arXiv:2404.14352,
   https://arxiv.org/abs/2404.14352. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14352.Surface
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Relative Jacobi Fields and Linear Operators $\mathfrak{S}$ and $\mathfrak{T}$

This module formalizes relative Jacobi fields, the linear differential operators $\mathfrak{S}$ and
$\mathfrak{T}$, Proposition 2.1, and the Lie point symmetry integrating factor corollary from
Sections 1–3 of A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of first-order ODEs by
Jacobi fields* (`arXiv:2404.14352`):

* Relative Jacobi fields $\nabla_X \nabla_X J + \mathcal{K}(g(X, X) J - g(J, X) X) = 0$
  (`IsRelativeJacobiField`), their restriction to classical Jacobi fields along integral curves
  of geodesic vector fields (`IsRelativeJacobiField.isJacobiFieldOn`), the specialized equation on
  the associated surface $\mathcal{S} = (U, g)$ (`isRelativeJacobiField_surfA_iff`), and trivial
  relative Jacobi fields $J = (ax + b)A$ (`IsTrivialJacobiField`).
* The linear operators $\mathfrak{S}(h) = A(h) - \phi_u h$ (`opS`) and
  $\mathfrak{T}(h) = A(h) + \phi_u h$ (`opT`), together with their linearity, smoothness, and
  reciprocal identity $\mathfrak{T}(h^{-1}) = -\mathfrak{S}(h) / h^2$ (`opT_inv_eq`).
* Exterior derivative identities for $h(-\phi\,dx + du)$ and Proposition 2.1:
  (a) $\mathfrak{T}(h) = 0 \implies h$ is a local (and on simply connected $U$, global) integrating
  factor; (b) $\mathfrak{S}(h) = 0 \implies h^{-1}$ is a local/global integrating factor; and
  (c) $(\mathfrak{T} \circ \mathfrak{S})(h) = (A^2 + \mathcal{K})(h)$ (`opT_opS_eq`,
  `opT_opS_eq_gaussianCurvature`).
* The classical Lie point symmetry integrating factor corollary: if $[X, A] = \rho A$ for
  $X = \xi \partial_x + \eta \partial_u$, then $\mathfrak{S}(\eta - \xi \phi) = 0$, so
  $(\eta - \xi \phi)^{-1}$ is a local/global integrating factor whenever $\eta - \xi \phi \neq 0$.

## Main declarations

* `Papers.arxiv_2404_14352.IsRelativeJacobiField`,
  `Papers.arxiv_2404_14352.IsRelativeJacobiField.isJacobiFieldOn`: relative Jacobi fields on
  Riemannian manifolds and their restriction to Jacobi fields along geodesic integral curves.
* `Papers.arxiv_2404_14352.isRelativeJacobiField_surfA_iff`,
  `Papers.arxiv_2404_14352.IsTrivialJacobiField`,
  `Papers.arxiv_2404_14352.isRelativeJacobiField_affine_surfA`: relative Jacobi fields on
  $\mathcal{S} = (U, g)$ and trivial Jacobi fields $(ax + b)A$.
* `Papers.arxiv_2404_14352.opS`, `Papers.arxiv_2404_14352.opT`,
  `Papers.arxiv_2404_14352.opT_inv_eq`: linear operators $\mathfrak{S}$ and $\mathfrak{T}$ and
  their reciprocal relation.
* `Papers.arxiv_2404_14352.mextDeriv_smul_pfaffianForm_apply`,
  `Papers.arxiv_2404_14352.isLocalIntegratingFactor_of_opT_eq_zero`,
  `Papers.arxiv_2404_14352.isIntegratingFactor_of_opT_eq_zero`,
  `Papers.arxiv_2404_14352.isLocalIntegratingFactor_inv_of_opS_eq_zero`,
  `Papers.arxiv_2404_14352.isIntegratingFactor_inv_of_opS_eq_zero`,
  `Papers.arxiv_2404_14352.opT_opS_eq`,
  `Papers.arxiv_2404_14352.opT_opS_eq_gaussianCurvature`: Proposition 2.1.
* `Papers.arxiv_2404_14352.opS_eq_zero_of_isLieSymmetry`,
  `Papers.arxiv_2404_14352.isLocalIntegratingFactor_of_isLieSymmetry`,
  `Papers.arxiv_2404_14352.isIntegratingFactor_of_isLieSymmetry`: Lie point symmetry corollary.

## Source correspondence

* `01_original.tex`, lines 140–145 (`\eqref{Liesyme}`): Lie point symmetry integrating factor
  $(\eta - \xi \phi)^{-1}$.
* `01_original.tex`, lines 209–214: Definition 2.2 (Jacobi vector field
  relative to a geodesic vector field $X$).
* `01_original.tex`, lines 217–223: linear operators $\mathfrak{S}$ and $\mathfrak{T}$.
* `01_original.tex`, lines 225–271: Proposition 2.1.
* `01_original.tex`, lines 277–281 (`\eqref{JacobiEqA}`): relative Jacobi field equation for $A$
  and trivial Jacobi fields $(ax + b)A$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

/-! ### Relative Jacobi fields on Riemannian manifolds and on $\mathcal{S} = (U, g)$ -/

/-- A smooth vector field $J$ on a smooth Riemannian manifold $(M, g)$ is a *Jacobi vector field
relative to $X$* if $\nabla_X \nabla_X J + \mathcal{K}(g(X, X) J - g(J, X) X) = 0$. -/
def IsRelativeJacobiField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X J : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x : M ↦ TotalSpace.mk' E x (J x)) ∧
    ∀ x : M,
      CovariantDerivative.leviCivitaConnection I M
          (fun y ↦ CovariantDerivative.leviCivitaConnection I M J y (X y)) x (X x) +
        TauCeti.Manifold.gaussianCurvature I M x •
          (⟪X x, X x⟫_ℝ • J x - ⟪J x, X x⟫_ℝ • X x) = 0

theorem isRelativeJacobiField_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X J : ∀ x : M, TangentSpace I x) :
    IsRelativeJacobiField I X J ↔
      ContMDiff I I.tangent ∞ (fun x : M ↦ TotalSpace.mk' E x (J x)) ∧
        ∀ x : M,
          CovariantDerivative.leviCivitaConnection I M
              (fun y ↦ CovariantDerivative.leviCivitaConnection I M J y (X y)) x (X x) +
            TauCeti.Manifold.gaussianCurvature I M x •
              (⟪X x, X x⟫_ℝ • J x - ⟪J x, X x⟫_ℝ • X x) = 0 := by
  rfl

/-- On a $2$-dimensional Riemannian manifold, the restriction $r \mapsto J(\gamma(r))$ of a
Jacobi vector field $J$ relative to a geodesic vector field $X$ along any $C^2$ integral curve
$\gamma$ of $X$ is a classical Jacobi field along the geodesic $\gamma$. -/
theorem IsRelativeJacobiField.isJacobiFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2)
    {X J : ∀ x : M, TangentSpace I x}
    (hX : IsGeodesicVecField I X) (hJ : IsRelativeJacobiField I X J)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hint : IsMIntegralCurveOn γ X s) :
    TauCeti.Manifold.IsJacobiFieldOn I γ (fun r ↦ J (γ r)) s := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let DJ : ∀ y : M, TangentSpace I y := fun y ↦ cov J y (X y)
  have hX' := ((isGeodesicVecField_def I X).mp hX).1
  have hJ' := (isRelativeJacobiField_def I X J).mp hJ
  have hcovJ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] TangentSpace I y)) y (cov J y)) :=
    contMDiffOn_univ.mp
      (CovariantDerivative.contMDiffOn_leviCivitaConnection (I := I) (M := M)
        (u := univ) (n := ∞) (m := ∞) (k := ∞) isOpen_univ le_rfl le_rfl hJ'.1.contMDiffOn)
  have hDJ : ContMDiff I I.tangent ∞ (fun y : M ↦ TotalSpace.mk' E y (DJ y)) :=
    hcovJ.clm_bundle_apply hX'
  have hvel : ∀ t ∈ s, TauCeti.Manifold.curveVelocityWithin I γ s t = X (γ t) := fun t ht ↦
    TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hint t ht) (hs.uniqueDiffWithinAt ht)
  have hfirst : ∀ t ∈ s,
      CovariantDerivative.alongCurveWithin cov γ (fun u ↦ J (γ u)) s t = DJ (γ t) := by
    intro t ht
    rw [CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin cov γ J
        (hs.uniqueDiffWithinAt ht) (hint t ht).mdifferentiableWithinAt
        (hJ'.1.mdifferentiableAt (by simp)), hvel t ht]
  refine ⟨hX.isGeodesicCurveOn hs hγ₂ hint,
    (hJ'.1.of_le (by simp)).comp_contMDiffOn hγ₂, fun r hr ↦ ?_⟩
  have hsecond :
      CovariantDerivative.alongCurveWithin cov γ
          (CovariantDerivative.alongCurveWithin cov γ (fun u ↦ J (γ u)) s) s r =
        cov DJ (γ r) (X (γ r)) := by
    rw [CovariantDerivative.alongCurveWithin_congr cov γ _
        (Filter.eventually_of_mem self_mem_nhdsWithin hfirst) (hfirst r hr),
      CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin cov γ DJ
        (hs.uniqueDiffWithinAt hr) (hint r hr).mdifferentiableWithinAt
        (hDJ.mdifferentiableAt (by simp)), hvel r hr]
  have hxdim : Module.finrank ℝ (TangentSpace I (γ r)) = 2 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hscal : cov.scalarCurvature (γ r) / 2 = TauCeti.Manifold.gaussianCurvature I M (γ r) := by
    rw [TauCeti.Manifold.gaussianCurvature_def]
    ring
  have hcurv : cov.curvatureTensor (γ r) (J (γ r))
      (TauCeti.Manifold.curveVelocityWithin I γ s r)
      (TauCeti.Manifold.curveVelocityWithin I γ s r) =
      TauCeti.Manifold.gaussianCurvature I M (γ r) •
        (⟪X (γ r), X (γ r)⟫_ℝ • J (γ r) - ⟪J (γ r), X (γ r)⟫_ℝ • X (γ r)) := by
    rw [hvel r hr,
      CovariantDerivative.curvatureTensor_eq_scalarCurvature_div_two_smul cov
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) hxdim, hscal]
  change CovariantDerivative.alongCurveWithin cov γ
      (CovariantDerivative.alongCurveWithin cov γ (fun u ↦ J (γ u)) s) s r +
    cov.curvatureTensor (γ r) (J (γ r))
      (TauCeti.Manifold.curveVelocityWithin I γ s r)
      (TauCeti.Manifold.curveVelocityWithin I γ s r) = 0
  rw [hsecond, hcurv]
  exact hJ'.2 (γ r)

/-- Characterization of Jacobi fields relative to the unit geodesic vector field $A$ on the
associated surface $\mathcal{S} = (U, g)$:
$\nabla_A \nabla_A J + \mathcal{K}(J - g(J, A)A) = 0$. -/
theorem isRelativeJacobiField_surfA_iff {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (J q)) ∧
      ∀ q : AssocSurface hφ,
        surfNabla hφ (surfA hφ) (surfNabla hφ (surfA hφ) J) q +
          TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q •
            (J q - ⟪J q, surfA hφ q⟫_ℝ • surfA hφ q) = 0 := by
  rw [isRelativeJacobiField_def]
  refine and_congr_right fun _ ↦ forall_congr' fun q ↦ ?_
  have hfun : (fun y : AssocSurface hφ ↦
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) J y (surfA hφ y)) =
      surfNabla hφ (surfA hφ) J :=
    funext fun y ↦ (surfNabla_def hφ (surfA hφ) J y).symm
  simp only [inner_surfA_self hφ q, one_smul, surfNabla_def, hfun]

/-- A vector field $J$ on $\mathcal{S} = (U, g)$ is a *trivial Jacobi field relative to $A$* if
$J = (ax + b)A$ for some constants $a, b \in \mathbb{R}$. -/
def IsTrivialJacobiField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) : Prop :=
  ∃ a b : ℝ, ∀ q : AssocSurface hφ, J q = (a * coordX U q.ofWithMetric + b) • surfA hφ q

theorem isTrivialJacobiField_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsTrivialJacobiField hφ J ↔
      ∃ a b : ℝ, ∀ q : AssocSurface hφ, J q = (a * coordX U q.ofWithMetric + b) • surfA hφ q := by
  rfl

/-- Every vector field of the form $(ax + b)A$ ($a, b \in \mathbb{R}$) is a Jacobi field relative
to $A$ on $\mathcal{S} = (U, g)$. -/
theorem isRelativeJacobiField_affine_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (a b : ℝ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q : AssocSurface hφ ↦ (a * coordX U q.ofWithMetric + b) • surfA hφ q) := by
  let f : U → ℝ := fun p ↦ a * coordX U p + b
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f :=
    (contMDiff_const.mul (contMDiff_coordX U)).add contMDiff_const
  have hof : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦
        TotalSpace.mk' (ℝ × ℝ) q ((a * coordX U q.ofWithMetric + b) • surfA hφ q)) :=
    (hf.comp hof).smul_section (contMDiff_surfA hφ)
  have hfirst : surfNabla hφ (surfA hφ)
      (fun z : AssocSurface hφ ↦ (a * coordX U z.ofWithMetric + b) • surfA hφ z) =
      fun z : AssocSurface hφ ↦ a • surfA hφ z := by
    funext z
    have hfr := surfNabla_frame (x₁ := fun _ ↦ 1) (x₂ := fun _ ↦ 0)
      (y₁ := f) (y₂ := fun _ ↦ 0) hφ hf contMDiff_const z
    have hX : (fun y : AssocSurface hφ ↦
        (1 : ℝ) • surfA hφ y + (0 : ℝ) • surfPartialU hφ y) = surfA hφ := by
      funext y; simp
    have hY : (fun y : AssocSurface hφ ↦
        f y.ofWithMetric • surfA hφ y + (0 : ℝ) • surfPartialU hφ y) =
        fun y : AssocSurface hφ ↦ (a * coordX U y.ofWithMetric + b) • surfA hφ y := by
      funext y; simp [f]
    have hXU : (fun p : U ↦ (1 : ℝ) • assocVecField U φ p + (0 : ℝ) • partialUVec U p) =
        assocVecField U φ := by
      funext p; simp
    have hdir : dirDeriv (assocVecField U φ) f z.ofWithMetric = a := by
      have hax : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ)
          (fun q : U ↦ a * coordX U q) z.ofWithMetric :=
        ((contMDiff_coordX U (n := ∞)).const_smul a).mdifferentiableAt (by simp)
      have hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun _ : U ↦ b) z.ofWithMetric :=
        mdifferentiableAt_const
      have hf' : f = (fun q : U ↦ a * coordX U q) + fun _ : U ↦ b := rfl
      rw [hf', dirDeriv_add _ hax hb,
        dirDeriv_const_mul _ a ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)),
        ← dirDerivA_def, dirDerivA_coordX, dirDeriv_const]
      ring
    dsimp only at hfr
    rw [hX, hY, hXU, hdir] at hfr
    simpa using hfr
  rw [isRelativeJacobiField_surfA_iff]
  refine ⟨hsmooth, fun q ↦ ?_⟩
  rw [hfirst]
  have hsecond : surfNabla hφ (surfA hφ) (fun z : AssocSurface hφ ↦ a • surfA hφ z) q = 0 := by
    have hfr := surfNabla_frame (x₁ := fun _ ↦ 1) (x₂ := fun _ ↦ 0)
      (y₁ := fun _ ↦ a) (y₂ := fun _ ↦ 0) hφ contMDiff_const contMDiff_const q
    have hX : (fun y : AssocSurface hφ ↦
        (1 : ℝ) • surfA hφ y + (0 : ℝ) • surfPartialU hφ y) = surfA hφ := by
      funext y; simp
    have hY : (fun y : AssocSurface hφ ↦
        a • surfA hφ y + (0 : ℝ) • surfPartialU hφ y) =
        fun y : AssocSurface hφ ↦ a • surfA hφ y := by
      funext y; simp
    rw [hX, hY] at hfr
    simpa [dirDeriv_const] using hfr
  rw [hsecond, inner_smul_left, inner_surfA_self hφ q, RCLike.conj_to_real]
  simp

theorem IsTrivialJacobiField.isRelativeJacobiField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ}
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsTrivialJacobiField hφ J) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J := by
  rcases hJ with ⟨a, b, hEq⟩
  have hfun : J = fun q : AssocSurface hφ ↦ (a * coordX U q.ofWithMetric + b) • surfA hφ q :=
    funext hEq
  rw [hfun]
  exact isRelativeJacobiField_affine_surfA hφ a b

/-! ### Linear operators $\mathfrak{S}$ and $\mathfrak{T}$ -/

/-- Linear differential operator $\mathfrak{S}(h) = A(h) - \phi_u h$ on $C^\infty(U)$. -/
def opS (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) : U → ℝ :=
  fun p ↦ dirDerivA φ h p - partialU φ p * h p

/-- Linear differential operator $\mathfrak{T}(h) = A(h) + \phi_u h$ on $C^\infty(U)$. -/
def opT (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) : U → ℝ :=
  fun p ↦ dirDerivA φ h p + partialU φ p * h p

theorem opS_def (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) :
    opS U φ h = fun p ↦ dirDerivA φ h p - partialU φ p * h p := by rfl

theorem opT_def (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) :
    opT U φ h = fun p ↦ dirDerivA φ h p + partialU φ p * h p := by rfl

@[simp]
theorem opS_apply (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) (p : U) :
    opS U φ h p = dirDerivA φ h p - partialU φ p * h p := by rfl

@[simp]
theorem opT_apply (U : Opens (ℝ × ℝ)) (φ h : U → ℝ) (p : U) :
    opT U φ h p = dirDerivA φ h p + partialU φ p * h p := by rfl

theorem opS_zero (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    opS U φ 0 p = 0 := by
  change dirDerivA φ (fun _ ↦ 0) p - partialU φ p * 0 = 0
  simp

theorem opT_zero (U : Opens (ℝ × ℝ)) (φ : U → ℝ) (p : U) :
    opT U φ 0 p = 0 := by
  change dirDerivA φ (fun _ ↦ 0) p + partialU φ p * 0 = 0
  simp

theorem opS_add {U : Opens (ℝ × ℝ)} (φ : U → ℝ) {h₁ h₂ : U → ℝ} {p : U}
    (hh₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h₁ p)
    (hh₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h₂ p) :
    opS U φ (h₁ + h₂) p = opS U φ h₁ p + opS U φ h₂ p := by
  simp only [opS_apply, dirDerivA_def, dirDeriv_add _ hh₁ hh₂, Pi.add_apply]
  ring

theorem opT_add {U : Opens (ℝ × ℝ)} (φ : U → ℝ) {h₁ h₂ : U → ℝ} {p : U}
    (hh₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h₁ p)
    (hh₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h₂ p) :
    opT U φ (h₁ + h₂) p = opT U φ h₁ p + opT U φ h₂ p := by
  simp only [opT_apply, dirDerivA_def, dirDeriv_add _ hh₁ hh₂, Pi.add_apply]
  ring

theorem opS_smul {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (c : ℝ) {h : U → ℝ} {p : U}
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h p) :
    opS U φ (c • h) p = c * opS U φ h p := by
  simp only [opS_apply, dirDerivA_def, Pi.smul_apply, smul_eq_mul]
  change dirDeriv (assocVecField U φ) (fun q ↦ c * h q) p - partialU φ p * (c * h p) = _
  rw [dirDeriv_const_mul _ c hh]
  ring

theorem opT_smul {U : Opens (ℝ × ℝ)} (φ : U → ℝ) (c : ℝ) {h : U → ℝ} {p : U}
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h p) :
    opT U φ (c • h) p = c * opT U φ h p := by
  simp only [opT_apply, dirDerivA_def, Pi.smul_apply, smul_eq_mul]
  change dirDeriv (assocVecField U φ) (fun q ↦ c * h q) p + partialU φ p * (c * h p) = _
  rw [dirDeriv_const_mul _ c hh]
  ring

theorem contMDiff_opS {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (opS U φ h) :=
  (contMDiff_dirDerivA hφ hh).sub ((contMDiff_partialU hφ).mul hh)

theorem contMDiff_opT {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (opT U φ h) :=
  (contMDiff_dirDerivA hφ hh).add ((contMDiff_partialU hφ).mul hh)

/-- Reciprocal identity $\mathfrak{T}(h^{-1}) = -\mathfrak{S}(h) / h^2$ at any point where
$h(p) \neq 0$. -/
theorem opT_inv_eq {U : Opens (ℝ × ℝ)} (φ : U → ℝ) {h : U → ℝ} {p : U}
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h p) (hp : h p ≠ 0) :
    opT U φ (fun q ↦ (h q)⁻¹) p = -opS U φ h p / h p ^ 2 := by
  have hcomp := congrArg
    (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ ↦ α ![assocVecField U φ p])
    (TauCeti.mextDeriv_ofFunction_comp_of_hasDerivAt hh (hasDerivAt_inv hp))
  simp only [TauCeti.mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hcomp
  rw [← dirDeriv_def, ← dirDerivA_def] at hcomp
  rw [← dirDeriv_def, ← dirDerivA_def] at hcomp
  rw [opT_apply, opS_apply, hcomp]
  field_simp
  ring

/-! ### Exterior derivative formulas and Proposition 2.1 -/

private theorem isSmoothForm_dxForm (U : Opens (ℝ × ℝ)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ∞ (dxForm U) := by
  rw [dxForm_def]
  have hx : TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ω
      (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordX U)) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr (contMDiff_coordX U)
  exact TauCeti.isSmoothForm_mextDeriv hx (by simp)

private theorem isSmoothForm_duForm (U : Opens (ℝ × ℝ)) :
    TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ∞ (duForm U) := by
  rw [duForm_def]
  have hu : TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ω
      (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (coordU U)) :=
    TauCeti.isSmoothForm_ofFunction_iff.mpr (contMDiff_coordU U)
  exact TauCeti.isSmoothForm_mextDeriv hu (by simp)

private theorem mextDeriv_dxForm (U : Opens (ℝ × ℝ)) :
    TauCeti.mextDeriv (dxForm U) = 0 := by
  rw [dxForm_def]
  exact TauCeti.mextDeriv_mextDeriv_ofFunction (contMDiff_coordX U (n := 2))

private theorem mextDeriv_duForm (U : Opens (ℝ × ℝ)) :
    TauCeti.mextDeriv (duForm U) = 0 := by
  rw [duForm_def]
  exact TauCeti.mextDeriv_mextDeriv_ofFunction (contMDiff_coordU U (n := 2))

private theorem mvfderiv_eq_coords {U : Opens (ℝ × ℝ)} (f : U → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) f p v =
      (tangentCoords p v).1 * partialX f p + (tangentCoords p v).2 * partialU f p := by
  let V : ∀ q : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    vecFieldOfCoords (fun _ ↦ (tangentCoords p v).1) (fun _ ↦ (tangentCoords p v).2)
  have hVp : V p = v := tangentSpace_ext (by simp [V]) (by simp [V])
  rw [← hVp, ← dirDeriv_def, dirDeriv_eq_coords]

/-- Exterior derivative of the Pfaffian $1$-form $-\phi\,dx + du$:
$d(-\phi\,dx + du)(v, w) = \phi_u (v_1 w_2 - v_2 w_1)$. -/
theorem mextDeriv_pfaffianForm_apply {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    TauCeti.mextDeriv (pfaffianForm U φ) p ![v, w] =
      partialU φ p *
        ((tangentCoords p v).1 * (tangentCoords p w).2 -
          (tangentCoords p v).2 * (tangentCoords p w).1) := by
  have hdx := isSmoothForm_dxForm U
  have hdu := isSmoothForm_duForm U
  have hnegφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : U ↦ -φ q) := hφ.neg
  have hterm1 : ContMDiff 𝓘(ℝ, ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun q : U ↦ TotalSpace.mk' ((ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) q ((-φ q) • dxForm U q)) :=
    hnegφ.smul_section hdx.contMDiff
  have hpf : pfaffianForm U φ = (fun q : U ↦ (-φ q) • dxForm U q) + duForm U :=
    funext fun q ↦ pfaffianForm_def U φ q
  rw [hpf, TauCeti.mextDeriv_add
      (TauCeti.RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
        (hterm1.mdifferentiableAt (by simp)))
      (TauCeti.RoughForm.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt _
        (hdu.contMDiff.mdifferentiableAt (by simp)))]
  simp only [ContinuousAlternatingMap.add_apply]
  rw [TauCeti.mextDeriv_fun_smul_apply (hnegφ.mdifferentiableAt (by simp))
      (hdx.contMDiff.mdifferentiableAt (by simp)) v w,
    mextDeriv_dxForm U, mextDeriv_duForm U]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero, add_zero, dxForm_apply]
  have hv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ -φ q) p v =
      -(tangentCoords p v).1 * partialX φ p - (tangentCoords p v).2 * partialU φ p := by
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (-φ) p v = _
    rw [mvfderiv_neg, neg_apply, mvfderiv_eq_coords]
    ring
  have hw : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ -φ q) p w =
      -(tangentCoords p w).1 * partialX φ p - (tangentCoords p w).2 * partialU φ p := by
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (-φ) p w = _
    rw [mvfderiv_neg, neg_apply, mvfderiv_eq_coords]
    ring
  rw [hv, hw]
  ring

/-- Exterior derivative of $h(-\phi\,dx + du)$:
$d(h(-\phi\,dx + du))(v, w) = \mathfrak{T}(h)(v_1 w_2 - v_2 w_1)$. -/
theorem mextDeriv_smul_pfaffianForm_apply {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h)
    (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    TauCeti.mextDeriv (fun q ↦ h q • pfaffianForm U φ q) p ![v, w] =
      opT U φ h p *
        ((tangentCoords p v).1 * (tangentCoords p w).2 -
          (tangentCoords p v).2 * (tangentCoords p w).1) := by
  rw [TauCeti.mextDeriv_fun_smul_apply (hh.mdifferentiableAt (by simp))
      ((isSmoothForm_pfaffianForm hφ).contMDiff.mdifferentiableAt (by simp)) v w,
    mextDeriv_pfaffianForm_apply hφ p v w,
    mvfderiv_eq_coords h p v, mvfderiv_eq_coords h p w,
    pfaffianForm_apply, pfaffianForm_apply, opT_apply, dirDerivA_eq]
  ring

/-- Closedness criterion: $d(h(-\phi\,dx + du)) = 0$ on $U$ if and only if $\mathfrak{T}(h) = 0$
everywhere on $U$. -/
theorem mextDeriv_smul_pfaffianForm_eq_zero_iff {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h) :
    TauCeti.mextDeriv (fun q ↦ h q • pfaffianForm U φ q) = 0 ↔ ∀ p, opT U φ h p = 0 := by
  constructor
  · intro hd p
    have hval := congrArg
      (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℝ ↦
        α ![partialXVec U p, partialUVec U p]) (congrFun hd p)
    rw [mextDeriv_smul_pfaffianForm_apply hφ hh p] at hval
    simpa using hval
  · intro hopT
    funext p
    ext v
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv, mextDeriv_smul_pfaffianForm_apply hφ hh p, hopT p, zero_mul]
    rfl

/-- Proposition 2.1(a) (local form): if $h \in C^\infty(U)$ is nowhere vanishing and satisfies
$\mathfrak{T}(h) = 0$, then $h$ is a local integrating factor for $-\phi\,dx + du \equiv 0$. -/
theorem isLocalIntegratingFactor_of_opT_eq_zero {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h)
    (hne : ∀ p : U, h p ≠ 0) (hopT : ∀ p : U, opT U φ h p = 0) :
    IsLocalIntegratingFactor U φ h := by
  have hform : TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) (fun q : U ↦ h q • pfaffianForm U φ q) :=
    isSmoothForm_smul_pfaffianForm hφ hh
  have hclosed : TauCeti.mextDeriv (fun q : U ↦ h q • pfaffianForm U φ q) = 0 :=
    (mextDeriv_smul_pfaffianForm_eq_zero_iff hφ hh).mpr hopT
  rw [isLocalIntegratingFactor_def]
  refine ⟨hh, hne, fun p ↦ ?_⟩
  obtain ⟨F, hF, W, hpW, hprim⟩ :=
    TauCeti.exists_contMDiff_isPrimitiveOn (r := ⊤) le_top hform hclosed p
  exact ⟨F, W, by simpa using hF, hpW, hprim⟩

/-- Proposition 2.1(a) (global form on simply connected $U$): if $U \subseteq \mathbb{R}^2$ is
simply connected and $h \in C^\infty(U)$ is nowhere vanishing with $\mathfrak{T}(h) = 0$, then
$h$ is a global integrating factor for $-\phi\,dx + du \equiv 0$. -/
theorem isIntegratingFactor_of_opT_eq_zero {U : Opens (ℝ × ℝ)} [SimplyConnectedSpace U]
    {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h)
    (hne : ∀ p : U, h p ≠ 0) (hopT : ∀ p : U, opT U φ h p = 0) :
    IsIntegratingFactor U φ h := by
  have hform : TauCeti.IsSmoothForm 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) (fun q : U ↦ h q • pfaffianForm U φ q) :=
    isSmoothForm_smul_pfaffianForm hφ hh
  have hclosed : TauCeti.mextDeriv (fun q : U ↦ h q • pfaffianForm U φ q) = 0 :=
    (mextDeriv_smul_pfaffianForm_eq_zero_iff hφ hh).mpr hopT
  obtain ⟨ψ, hψ, hdψ⟩ :=
    TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top hform hclosed
  let F : U → ℝ := fun q ↦ ψ q 0
  have hψF : ψ = TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) F :=
    TauCeti.RoughForm.eq_ofFunction ψ
  rw [hψF, TauCeti.isSmoothForm_ofFunction_iff] at hψ
  rw [hψF] at hdψ
  rw [isIntegratingFactor_def]
  exact ⟨hh, hne, F, by simpa using hψ, fun p ↦ congrFun hdψ p⟩

/-- Proposition 2.1(b) (local form): if $h \in C^\infty(U)$ is nowhere vanishing and satisfies
$\mathfrak{S}(h) = 0$, then $h^{-1}$ is a local integrating factor for $-\phi\,dx + du \equiv 0$. -/
theorem isLocalIntegratingFactor_inv_of_opS_eq_zero {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h)
    (hne : ∀ p : U, h p ≠ 0) (hopS : ∀ p : U, opS U φ h p = 0) :
    IsLocalIntegratingFactor U φ (fun q ↦ (h q)⁻¹) := by
  have hh_inv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q ↦ (h q)⁻¹) := hh.inv₀ hne
  have hne_inv : ∀ p : U, (h p)⁻¹ ≠ 0 := fun p ↦ inv_ne_zero (hne p)
  have hopT : ∀ p : U, opT U φ (fun q ↦ (h q)⁻¹) p = 0 := fun p ↦ by
    rw [opT_inv_eq φ (hh.mdifferentiableAt (by simp)) (hne p), hopS p, neg_zero, zero_div]
  exact isLocalIntegratingFactor_of_opT_eq_zero hφ hh_inv hne_inv hopT

/-- Proposition 2.1(b) (global form on simply connected $U$): if $U \subseteq \mathbb{R}^2$ is
simply connected and $h \in C^\infty(U)$ is nowhere vanishing with $\mathfrak{S}(h) = 0$, then
$h^{-1}$ is a global integrating factor for $-\phi\,dx + du \equiv 0$. -/
theorem isIntegratingFactor_inv_of_opS_eq_zero {U : Opens (ℝ × ℝ)} [SimplyConnectedSpace U]
    {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h)
    (hne : ∀ p : U, h p ≠ 0) (hopS : ∀ p : U, opS U φ h p = 0) :
    IsIntegratingFactor U φ (fun q ↦ (h q)⁻¹) := by
  have hh_inv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q ↦ (h q)⁻¹) := hh.inv₀ hne
  have hne_inv : ∀ p : U, (h p)⁻¹ ≠ 0 := fun p ↦ inv_ne_zero (hne p)
  have hopT : ∀ p : U, opT U φ (fun q ↦ (h q)⁻¹) p = 0 := fun p ↦ by
    rw [opT_inv_eq φ (hh.mdifferentiableAt (by simp)) (hne p), hopS p, neg_zero, zero_div]
  exact isIntegratingFactor_of_opT_eq_zero hφ hh_inv hne_inv hopT

/-- Proposition 2.1(c) (coordinate form):
$(\mathfrak{T} \circ \mathfrak{S})(h) = A^2(h) - \partial_u(A(\phi)) h$. -/
theorem opT_opS_eq {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h) (p : U) :
    opT U φ (opS U φ h) p =
      dirDerivA φ (dirDerivA φ h) p + (-partialU (dirDerivA φ φ) p) * h p := by
  have hAh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (dirDerivA φ h) := contMDiff_dirDerivA hφ hh
  have hφu : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialU φ) := contMDiff_partialU hφ
  have hS : opS U φ h = fun q ↦ dirDerivA φ h q - partialU φ q * h q :=
    funext fun q ↦ opS_apply U φ h q
  rw [opT_apply, hS, dirDerivA_def]
  change dirDeriv (assocVecField U φ) (dirDerivA φ h - partialU φ * h) p +
      partialU φ p * (dirDerivA φ h p - partialU φ p * h p) = _
  rw [dirDeriv_sub _ (hAh.mdifferentiableAt (by simp))
      ((hφu.mul hh).mdifferentiableAt (by simp)),
    dirDeriv_mul _ (hφu.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)),
    ← dirDerivA_def, ← dirDerivA_def, ← dirDerivA_def]
  have hcurv := dirDerivA_partialU_add_sq_eq_partialU_dirDerivA hφ p
  linear_combination -h p * hcurv

/-- Proposition 2.1(c) (curvature form):
$(\mathfrak{T} \circ \mathfrak{S})(h) = (A^2 + \mathcal{K})(h)$ where $\mathcal{K}$ is the
Gaussian curvature of the associated surface $\mathcal{S} = (U, g)$. -/
theorem opT_opS_eq_gaussianCurvature {U : Opens (ℝ × ℝ)} {φ h : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ h) (p : U) :
    opT U φ (opS U φ h) p =
      dirDerivA φ (dirDerivA φ h) p +
        TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p) * h p := by
  rw [opT_opS_eq hφ hh p, gaussianCurvature_assocSurface hφ]

/-! ### Lie point symmetry integrating factor corollary -/

/-- If $X = \xi \partial_x + \eta \partial_u$ is a Lie point symmetry of $u'(x) = \phi(x, u)$
($[X, A] = \rho A$), then $\mathfrak{S}(\eta - \xi \phi) = 0$. -/
theorem opS_eq_zero_of_isLieSymmetry {U : Opens (ℝ × ℝ)} {φ ξ η : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ξ)
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ η)
    (hSym : IsLieSymmetry U φ (vecFieldOfCoords ξ η)) :
    ∀ p : U, opS U φ (fun q ↦ η q - ξ q * φ q) p = 0 := by
  rcases (isLieSymmetry_def U φ (vecFieldOfCoords ξ η)).mp hSym with ⟨ρ, hρ⟩
  let δ : U → ℝ := fun q ↦ η q - ξ q * φ q
  have hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ := hη.sub (hξ.mul hφ)
  have hframe_vec : vecFieldOfCoords ξ η =
      fun q ↦ ξ q • assocVecField U φ q + δ q • partialUVec U q := by
    funext q
    apply tangentSpace_ext
    · simp
    · simp [δ]
  intro p
  have hbr := hρ p
  rw [hframe_vec, mlieBracket_frame_assocVecField hφ hξ hδ p] at hbr
  have h1 := congrArg (fun v ↦ (tangentCoords p v).1) hbr
  have h2 := congrArg (fun v ↦ (tangentCoords p v).2) hbr
  simp only [tangentCoords_sub, tangentCoords_smul, tangentCoords_assocVecField,
    tangentCoords_partialUVec, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one, mul_zero, sub_zero] at h1 h2
  rw [opS_apply]
  change dirDerivA φ δ p - partialU φ p * δ p = 0
  have h1' : -dirDerivA φ ξ p * φ p = ρ p * φ p := congrArg (· * φ p) h1
  linarith

/-- Classical Lie point symmetry integrating factor (local form): if
$X = \xi \partial_x + \eta \partial_u$ satisfies $[X, A] = \rho A$ and $\eta - \xi \phi$ is
nowhere vanishing on $U$, then $(\eta - \xi \phi)^{-1}$ is a local integrating factor for
$-\phi\,dx + du \equiv 0$. -/
theorem isLocalIntegratingFactor_of_isLieSymmetry {U : Opens (ℝ × ℝ)} {φ ξ η : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ξ)
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ η)
    (hSym : IsLieSymmetry U φ (vecFieldOfCoords ξ η))
    (hne : ∀ p : U, η p - ξ p * φ p ≠ 0) :
    IsLocalIntegratingFactor U φ (fun q ↦ (η q - ξ q * φ q)⁻¹) :=
  isLocalIntegratingFactor_inv_of_opS_eq_zero hφ (hη.sub (hξ.mul hφ)) hne
    (opS_eq_zero_of_isLieSymmetry hφ hξ hη hSym)

/-- Classical Lie point symmetry integrating factor (global form on simply connected $U$): if
$U \subseteq \mathbb{R}^2$ is simply connected, $X = \xi \partial_x + \eta \partial_u$ satisfies
$[X, A] = \rho A$, and $\eta - \xi \phi$ is nowhere vanishing on $U$, then
$(\eta - \xi \phi)^{-1}$ is a global integrating factor for $-\phi\,dx + du \equiv 0$. -/
theorem isIntegratingFactor_of_isLieSymmetry {U : Opens (ℝ × ℝ)} [SimplyConnectedSpace U]
    {φ ξ η : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hξ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ξ)
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ η)
    (hSym : IsLieSymmetry U φ (vecFieldOfCoords ξ η))
    (hne : ∀ p : U, η p - ξ p * φ p ≠ 0) :
    IsIntegratingFactor U φ (fun q ↦ (η q - ξ q * φ q)⁻¹) :=
  isIntegratingFactor_inv_of_opS_eq_zero hφ (hη.sub (hξ.mul hφ)) hne
    (opS_eq_zero_of_isLieSymmetry hφ hξ hη hSym)

end
end Papers.arxiv_2404_14352
