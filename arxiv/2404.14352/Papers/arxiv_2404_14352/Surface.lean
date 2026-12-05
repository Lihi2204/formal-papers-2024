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

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import Papers.arxiv_2404_14352.Pfaffian
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Associated Surface, Levi-Civita Connection, Geodesic Fields, and Gaussian Curvature

This module formalizes the Riemannian surface geometry of Section 2 of A. J. Pan-Collantes and
J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields* (`arXiv:2404.14352`):

* The smooth Riemannian metric
  $g = \begin{pmatrix} 1 + \phi^2 & -\phi \\ -\phi & 1 \end{pmatrix}$ (`assocMetric`) and the
  associated $2$-dimensional Riemannian manifold $\mathcal{S} = (U, g)$ (`AssocSurface`).
* The smooth orthonormal frame $(A, \partial_u)$ (`surfA`, `surfPartialU`,
  `assocOrthonormalBasis`) on $\mathcal{S}$.
* The explicit Levi-Civita connection formula in the frame $(A, \partial_u)$:
  $\nabla_X Y = (X(y_1) - \phi_u x_2 y_2) A + (X(y_2) + \phi_u x_2 y_1) \partial_u$
  (`surfNabla_frame`).
* Geodesic vector fields $\nabla_X X = 0$ (`IsGeodesicVecField`), verification that smooth integral
  curves of geodesic vector fields are Riemannian geodesics, and proof that $A$ is a geodesic
  vector field on $\mathcal{S}$ (`isGeodesicVecField_surfA`).
* The Gaussian curvature formula $\mathcal{K}(x, u) = -\partial_u(A(\phi(x, u)))$
  (`gaussianCurvature_assocSurface`, Equation `\eqref{curvatureK}`).

## Main declarations

* `Papers.arxiv_2404_14352.assocMetric`, `Papers.arxiv_2404_14352.AssocSurface`: the
  associated metric $g$ and $2$-dimensional Riemannian manifold $\mathcal{S} = (U, g)$.
* `Papers.arxiv_2404_14352.surfA`, `Papers.arxiv_2404_14352.surfPartialU`,
  `Papers.arxiv_2404_14352.assocOrthonormalBasis`: orthonormal frame $(A, \partial_u)$ on
  $\mathcal{S}$.
* `Papers.arxiv_2404_14352.surfNabla`, `Papers.arxiv_2404_14352.surfNabla_frame`: Levi-Civita
  covariant derivative $\nabla_X Y$ on $\mathcal{S}$ and its frame formula.
* `Papers.arxiv_2404_14352.IsGeodesicVecField`,
  `Papers.arxiv_2404_14352.isGeodesicVecField_surfA`: geodesic vector fields and proof that $A$
  is a geodesic vector field on $\mathcal{S}$.
* `Papers.arxiv_2404_14352.gaussianCurvature_assocSurface`: Gaussian curvature formula
  $\mathcal{K} = -\partial_u(A(\phi))$.

## Source correspondence

* `01_original.tex`, lines 166–188: associated surface $\mathcal{S} = (U, g)$, orthonormal frame
  $(A, \partial_u)$, and Levi-Civita connection formula.
* `01_original.tex`, lines 190–201: Definition 2.1 (geodesic vector field $\nabla_X X = 0$) and
  geodesic property of $A$.
* `01_original.tex`, lines 203–206: Gaussian curvature formula
  $\mathcal{K}(x, u) = -\partial_u(A(\phi(x, u)))$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

/-! ### Associated Riemannian metric and surface $\mathcal{S} = (U, g)$ -/

private theorem isNormableSpace_tangentSpace_open {U : Opens (ℝ × ℝ)} (p : U) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) := by
  let _ : IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ)) := by
    change IsNormableSpace ℝ (ℝ × ℝ)
    infer_instance
  exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p).isNormableSpace

private def rankOneCov {U : Opens (ℝ × ℝ)}
    (η : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  let _ := isNormableSpace_tangentSpace_open p
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (η p) (η p)

private theorem rankOneCov_apply {U : Opens (ℝ × ℝ)}
    (η : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ)
    (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    rankOneCov η p v w = η p v * η p w := by
  simp [rankOneCov]

private theorem contMDiff_rankOneCov {U : Opens (ℝ × ℝ)}
    (η : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ)
    (hη : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (η p))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) p (rankOneCov η p)) := by
  let _ (p : U) := isNormableSpace_tangentSpace_open p
  exact (TauCeti.contMDiff_const_bundlePairing
    (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) (n := ∞) (ContinuousLinearMap.mul ℝ ℝ)).bilinearComp_bundle hη

/-- The smooth Riemannian metric
$g = \begin{pmatrix} 1 + \phi^2 & -\phi \\ -\phi & 1 \end{pmatrix}$ on $U \subseteq \mathbb{R}^2$
associated to the first-order ODE $u'(x) = \phi(x, u)$. -/
def assocMetric {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun p : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  let dxSec : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
    fun p ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX U) p
  let duSec : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
    fun p ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU U) p
  let θ : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
    fun p ↦ (-φ p) • dxSec p + duSec p
  have hdx : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (dxSec p)) :=
    (contMDiff_coordX U (n := ω)).contMDiff_totalSpaceMk_mvfderiv.of_le le_top
  have hdu : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (duSec p)) :=
    (contMDiff_coordU U (n := ω)).contMDiff_totalSpaceMk_mvfderiv.of_le le_top
  have hθ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ →L[ℝ] ℝ) p (θ p)) :=
    (hφ.neg.smul_section hdx).add_section hdu
  let b : TauCeti.Manifold.BilinearSection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (fun p : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p) ℝ ∞ :=
    ⟨fun p ↦ rankOneCov dxSec p + rankOneCov θ p,
      (contMDiff_rankOneCov dxSec hdx).add_section (contMDiff_rankOneCov θ hθ)⟩
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection b <| by
    refine (TauCeti.Manifold.mem_positiveDefiniteBilinearSections b).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun p v w ↦ ?_, fun p v hv ↦ ?_⟩
    · change (rankOneCov dxSec p + rankOneCov θ p) v w =
        (rankOneCov dxSec p + rankOneCov θ p) w v
      simp only [add_apply, rankOneCov_apply]
      ring
    · have hval : b p v v =
          (tangentCoords p v).1 ^ 2 +
            (-φ p * (tangentCoords p v).1 + (tangentCoords p v).2) ^ 2 := by
        change (rankOneCov dxSec p + rankOneCov θ p) v v = _
        simp only [add_apply, rankOneCov_apply, dxSec, duSec, θ, smul_apply, smul_eq_mul,
          mvfderiv_coordX_apply, mvfderiv_coordU_apply]
        ring
      rw [hval]
      rcases eq_or_ne (tangentCoords p v).1 0 with h1 | h1
      · have h2 : (tangentCoords p v).2 ≠ 0 := fun h2 ↦
          hv (tangentSpace_ext (by simp [h1]) (by simp [h2]))
        simp [h1, h2, sq_pos_iff]
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h1) (sq_nonneg _)

/-- Explicit quadratic/matrix formula for the associated Riemannian metric:
$g_p(v, w) = (1 + \phi(p)^2) v_1 w_1 - \phi(p) (v_1 w_2 + v_2 w_1) + v_2 w_2$. -/
theorem assocMetric_inner {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (p : U)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (assocMetric hφ).inner p v w =
      (1 + φ p ^ 2) * (tangentCoords p v).1 * (tangentCoords p w).1 -
        φ p * ((tangentCoords p v).1 * (tangentCoords p w).2 +
          (tangentCoords p v).2 * (tangentCoords p w).1) +
        (tangentCoords p v).2 * (tangentCoords p w).2 := by
  simp only [assocMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  change (rankOneCov _ p + rankOneCov _ p) v w = _
  simp only [add_apply, rankOneCov_apply, smul_apply, smul_eq_mul,
    mvfderiv_coordX_apply, mvfderiv_coordU_apply]
  ring

/-- The $2$-dimensional smooth Riemannian manifold $\mathcal{S} = (U, g)$ associated to the
first-order ODE $u'(x) = \phi(x, u)$, realized as `TauCeti.WithMetric (assocMetric hφ)`. -/
abbrev AssocSurface {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    Type :=
  TauCeti.WithMetric (assocMetric hφ)

/-- Hausdorff topology on the associated surface $\mathcal{S} = (U, g)$. -/
scoped instance instT2SpaceAssocSurface {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) : T2Space (AssocSurface hφ) :=
  (TauCeti.WithMetric.homeomorph (assocMetric hφ)).symm.t2Space

/-- Transport a vector field $X$ on $U$ along the tautological diffeomorphism
`toWithMetric : U → AssocSurface hφ`. -/
def liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (TauCeti.WithMetric.toWithMetric (assocMetric hφ))
    q.ofWithMetric (X q.ofWithMetric)

@[simp]
theorem ofWithMetric_liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) TauCeti.WithMetric.ofWithMetric q (liftVecField hφ X q) =
      X q.ofWithMetric := by
  rw [liftVecField, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]

@[simp]
theorem liftVecField_zero {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    liftVecField hφ (fun _ ↦ 0) q = 0 :=
  map_zero _

@[simp]
theorem liftVecField_add {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X Y : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    liftVecField hφ (fun p ↦ X p + Y p) q = liftVecField hφ X q + liftVecField hφ Y q :=
  map_add _ _ _

@[simp]
theorem liftVecField_sub {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X Y : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    liftVecField hφ (fun p ↦ X p - Y p) q = liftVecField hφ X q - liftVecField hφ Y q :=
  map_sub _ _ _

@[simp]
theorem liftVecField_neg {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    liftVecField hφ (fun p ↦ -X p) q = -liftVecField hφ X q :=
  map_neg _ _

@[simp]
theorem liftVecField_smul {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (f : U → ℝ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    liftVecField hφ (fun p ↦ f p • X p) q = f q.ofWithMetric • liftVecField hφ X q :=
  map_smul _ _ _

theorem contMDiff_liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    (hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (liftVecField hφ X q)) := by
  have htm : ContMDiff 𝓘(ℝ, ℝ × ℝ).tangent 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (TauCeti.WithMetric.toWithMetric (assocMetric hφ))) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.contMDiff_tangentMap le_rfl
  have hof : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric
  have hX' : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q.ofWithMetric (X q.ofWithMetric)) :=
    hX.comp hof
  have hcomp := htm.comp hX'
  exact hcomp.congr fun q ↦ by
    ext <;> simp [tangentMap, liftVecField]

@[simp]
theorem inner_liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X Y : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    ⟪liftVecField hφ X q, liftVecField hφ Y q⟫_ℝ =
      (assocMetric hφ).inner q.ofWithMetric (X q.ofWithMetric) (Y q.ofWithMetric) := by
  rw [TauCeti.WithMetric.inner_def, ofWithMetric_liftVecField, ofWithMetric_liftVecField]

/-- Associated vector field $A = \partial_x + \phi \partial_u$ on the Riemannian surface
$\mathcal{S} = (U, g)$. -/
def surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
  liftVecField hφ (assocVecField U φ)

/-- Vertical coordinate vector field $\partial_u$ on the Riemannian surface
$\mathcal{S} = (U, g)$. -/
def surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
  liftVecField hφ (partialUVec U)

theorem surfA_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (q : AssocSurface hφ) :
    surfA hφ q = liftVecField hφ (assocVecField U φ) q := by rfl

theorem surfPartialU_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (q : AssocSurface hφ) :
    surfPartialU hφ q = liftVecField hφ (partialUVec U) q := by rfl

theorem contMDiff_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (surfA hφ q)) :=
  contMDiff_liftVecField hφ (contMDiff_assocVecField hφ)

theorem contMDiff_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (surfPartialU hφ q)) :=
  contMDiff_liftVecField hφ (contMDiff_partialUVec U)

theorem inner_surfA_self {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ⟪surfA hφ q, surfA hφ q⟫_ℝ = 1 := by
  simp only [surfA, inner_liftVecField, assocMetric_inner, tangentCoords_assocVecField]
  ring

theorem inner_surfPartialU_self {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ⟪surfPartialU hφ q, surfPartialU hφ q⟫_ℝ = 1 := by
  simp only [surfPartialU, inner_liftVecField, assocMetric_inner, tangentCoords_partialUVec]
  ring

@[simp]
theorem norm_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ‖surfA hφ q‖ = 1 := by
  nlinarith [real_inner_self_eq_norm_sq (surfA hφ q), inner_surfA_self hφ q,
    norm_nonneg (surfA hφ q)]

@[simp]
theorem norm_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ‖surfPartialU hφ q‖ = 1 := by
  nlinarith [real_inner_self_eq_norm_sq (surfPartialU hφ q), inner_surfPartialU_self hφ q,
    norm_nonneg (surfPartialU hφ q)]

@[simp]
theorem inner_surfA_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ⟪surfA hφ q, surfPartialU hφ q⟫_ℝ = 0 := by
  simp only [surfA, surfPartialU, inner_liftVecField, assocMetric_inner,
    tangentCoords_assocVecField, tangentCoords_partialUVec]
  ring

@[simp]
theorem inner_surfPartialU_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    ⟪surfPartialU hφ q, surfA hφ q⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_surfA_surfPartialU]

/-- Every tangent vector $w \in T_q \mathcal{S}$ decomposes orthogonally in $(A(q), \partial_u(q))$
as $w = \langle w, A(q)\rangle A(q) + \langle w, \partial_u(q)\rangle \partial_u(q)$. -/
theorem surf_tangent_decomp {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    w = ⟪w, surfA hφ q⟫_ℝ • surfA hφ q + ⟪w, surfPartialU hφ q⟫_ℝ • surfPartialU hφ q := by
  classical
  set v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) TauCeti.WithMetric.ofWithMetric q w
  have hw : w = liftVecField hφ (fun p ↦ if hp : p = q.ofWithMetric then hp ▸ v else 0) q := by
    simp only [liftVecField, dite_eq_ite, ite_true]
    rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]
    exact (TauCeti.WithMetric.mfderiv_ofWithMetric_apply q w).symm
  have h1 : ⟪w, surfA hφ q⟫_ℝ = (tangentCoords q.ofWithMetric v).1 := by
    rw [hw, surfA, inner_liftVecField, assocMetric_inner]
    simp only [dite_eq_ite, ite_true, tangentCoords_assocVecField]
    ring
  have h2 : ⟪w, surfPartialU hφ q⟫_ℝ =
      (tangentCoords q.ofWithMetric v).2 -
        φ q.ofWithMetric * (tangentCoords q.ofWithMetric v).1 := by
    rw [hw, surfPartialU, inner_liftVecField, assocMetric_inner]
    simp only [dite_eq_ite, ite_true, tangentCoords_partialUVec]
    ring
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) TauCeti.WithMetric.ofWithMetric q) := by
    intro a b hab
    rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at hab
  apply hinj
  rw [h1, h2, map_add, map_smul, map_smul, surfA, surfPartialU, ofWithMetric_liftVecField,
    ofWithMetric_liftVecField]
  exact tangent_eq_frame φ q.ofWithMetric v

theorem surf_tangent_ext {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {q : AssocSurface hφ}
    {v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hA : ⟪v, surfA hφ q⟫_ℝ = ⟪w, surfA hφ q⟫_ℝ)
    (hU : ⟪v, surfPartialU hφ q⟫_ℝ = ⟪w, surfPartialU hφ q⟫_ℝ) : v = w := by
  rw [surf_tangent_decomp hφ q v, surf_tangent_decomp hφ q w, hA, hU]

/-- The orthonormal basis $(A(q), \partial_u(q))$ of $T_q \mathcal{S}$ at every point $q$ of the
associated surface $\mathcal{S} = (U, g)$. -/
def assocOrthonormalBasis {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :=
  OrthonormalBasis.mk (v := ![surfA hφ q, surfPartialU hφ q])
    ⟨fun i ↦ by
      fin_cases i
      · change ‖surfA hφ q‖ = 1
        nlinarith [real_inner_self_eq_norm_sq (surfA hφ q), inner_surfA_self hφ q,
          norm_nonneg (surfA hφ q)]
      · change ‖surfPartialU hφ q‖ = 1
        nlinarith [real_inner_self_eq_norm_sq (surfPartialU hφ q), inner_surfPartialU_self hφ q,
          norm_nonneg (surfPartialU hφ q)],
     fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp
      · simp
      · exact absurd rfl hij⟩
    (by
      intro w _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![⟪w, surfA hφ q⟫_ℝ, ⟪w, surfPartialU hφ q⟫_ℝ], ?_⟩
      rw [Fin.sum_univ_two]
      simpa using (surf_tangent_decomp hφ q w).symm)

@[simp]
theorem assocOrthonormalBasis_zero {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    assocOrthonormalBasis hφ q 0 = surfA hφ q := by
  dsimp only [assocOrthonormalBasis]
  exact (congrFun (OrthonormalBasis.coe_mk _ _) 0).trans rfl

@[simp]
theorem assocOrthonormalBasis_one {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    assocOrthonormalBasis hφ q 1 = surfPartialU hφ q := by
  dsimp only [assocOrthonormalBasis]
  exact (congrFun (OrthonormalBasis.coe_mk _ _) 1).trans rfl

/-! ### Levi-Civita connection on $\mathcal{S} = (U, g)$ in the frame $(A, \partial_u)$ -/

/-- Directional derivative of a pulled-back function $f \circ \mathrm{ofWithMetric}$ along a
lifted vector field on $\mathcal{S}$. -/
theorem mvfderiv_comp_ofWithMetric_liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (f : U → ℝ)
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (q : AssocSurface hφ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ TauCeti.WithMetric.ofWithMetric) q (liftVecField hφ X q) =
      dirDeriv X f q.ofWithMetric := by
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, ofWithMetric_liftVecField, dirDeriv_def]

/-- Naturality of the manifold Lie bracket under `liftVecField`:
$[\mathrm{lift}(X), \mathrm{lift}(Y)] = \mathrm{lift}([X, Y])$ on $\mathcal{S}$. -/
theorem mlieBracket_liftVecField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {X Y : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    (hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (X p)))
    (hY : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (Y p)))
    (q : AssocSurface hφ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (liftVecField hφ X) (liftVecField hφ Y) q =
      liftVecField hφ (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X Y) q := by
  symm
  apply TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    ((contMDiff_liftVecField hφ hX).mdifferentiableAt (by simp))
    ((contMDiff_liftVecField hφ hY).mdifferentiableAt (by simp))
  have hext : (extChartAt 𝓘(ℝ, ℝ × ℝ) q : AssocSurface hφ → ℝ × ℝ) =
      (extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric) ∘ TauCeti.WithMetric.ofWithMetric := by
    funext z; exact TauCeti.WithMetric.extChartAt_apply q z
  have hval (Z : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (z : AssocSurface hφ) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q) z (liftVecField hφ Z z) =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric) z.ofWithMetric
          (Z z.ofWithMetric) := by
    rw [hext, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, ofWithMetric_liftVecField]
  rw [hval]
  have hbrU := mvfderiv_mlieBracket (I := 𝓘(ℝ, ℝ × ℝ)) (V := X) (W := Y) (x := q.ofWithMetric)
    (f := extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric)
    (by
      have hc : (extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric : U → ℝ × ℝ) = Subtype.val := by
        ext r <;> rfl
      rw [hc]
      exact (contMDiff_subtype_val (n := ω)).contMDiffAt)
    (by simp)
    (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp))
  rw [hbrU]
  have h1 : (fun z : AssocSurface hφ ↦
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q) z (liftVecField hφ Y z)) =
      (fun p : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric) p (Y p)) ∘
        TauCeti.WithMetric.ofWithMetric := by
    funext z; exact hval Y z
  have h2 : (fun z : AssocSurface hφ ↦
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q) z (liftVecField hφ X z)) =
      (fun p : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) (extChartAt 𝓘(ℝ, ℝ × ℝ) q.ofWithMetric) p (X p)) ∘
        TauCeti.WithMetric.ofWithMetric := by
    funext z; exact hval X z
  rw [h1, h2, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply, ofWithMetric_liftVecField,
    ofWithMetric_liftVecField]

/-- Lie bracket $[A, \partial_u] = -(\phi_u \circ \mathrm{ofWithMetric})\,\partial_u$ on the
associated surface $\mathcal{S} = (U, g)$. -/
theorem mlieBracket_surfA_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (surfA hφ) (surfPartialU hφ) q =
      (-partialU φ q.ofWithMetric) • surfPartialU hφ q := by
  rw [surfA, surfPartialU,
    mlieBracket_liftVecField hφ (contMDiff_assocVecField hφ) (contMDiff_partialUVec U) q]
  have hcongr : liftVecField hφ
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (assocVecField U φ) (partialUVec U)) q =
      liftVecField hφ (fun p ↦ (-partialU φ p) • partialUVec U p) q := by
    simp only [liftVecField, mlieBracket_assocVecField_partialUVec hφ]
  rw [hcongr, liftVecField_smul]

/-- Levi-Civita covariant derivative $(\nabla_X Y)(q)$ on the associated surface
$\mathcal{S} = (U, g)$. -/
def surfNabla {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X Y : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (q : AssocSurface hφ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
  CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) Y q (X q)

theorem surfNabla_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (X Y : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (q : AssocSurface hφ) :
    surfNabla hφ X Y q =
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) Y q (X q) := by
  rfl

private theorem mlieBracket_surfPartialU_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (surfPartialU hφ) (surfA hφ) q =
      partialU φ q.ofWithMetric • surfPartialU hφ q := by
  rw [VectorField.mlieBracket_swap_apply, mlieBracket_surfA_surfPartialU hφ q, neg_smul, neg_neg]

private theorem inner_fun_surfA_self {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    (fun x : AssocSurface hφ ↦ ⟪surfA hφ x, surfA hφ x⟫_ℝ) = fun _ ↦ 1 :=
  funext (inner_surfA_self hφ)

private theorem inner_fun_surfPartialU_self {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    (fun x : AssocSurface hφ ↦ ⟪surfPartialU hφ x, surfPartialU hφ x⟫_ℝ) = fun _ ↦ 1 :=
  funext (inner_surfPartialU_self hφ)

private theorem inner_fun_surfA_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    (fun x : AssocSurface hφ ↦ ⟪surfA hφ x, surfPartialU hφ x⟫_ℝ) = fun _ ↦ 0 :=
  funext (inner_surfA_surfPartialU hφ)

private theorem inner_fun_surfPartialU_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    (fun x : AssocSurface hφ ↦ ⟪surfPartialU hφ x, surfA hφ x⟫_ℝ) = fun _ ↦ 0 :=
  funext (inner_surfPartialU_surfA hφ)

@[simp]
theorem surfNabla_surfA_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    surfNabla hφ (surfA hφ) (surfA hφ) q = 0 := by
  have hA := (contMDiff_surfA hφ).mdifferentiableAt (x := q) (by simp)
  have hU := (contMDiff_surfPartialU hφ).mdifferentiableAt (x := q) (by simp)
  apply surf_tangent_ext hφ
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hA hA hA]
    simp only [inner_fun_surfA_self, mvfderiv_const, zero_apply, VectorField.mlieBracket_self,
      Pi.zero_apply, inner_zero_right, inner_zero_left]
    ring
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hA hA hU]
    simp only [inner_fun_surfA_self, inner_fun_surfPartialU_surfA, mvfderiv_const, zero_apply,
      VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right, inner_zero_left,
      mlieBracket_surfA_surfPartialU hφ q, mlieBracket_surfPartialU_surfA hφ q,
      inner_smul_right, inner_surfA_surfPartialU]
    ring

@[simp]
theorem surfNabla_surfA_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    surfNabla hφ (surfA hφ) (surfPartialU hφ) q = 0 := by
  have hA := (contMDiff_surfA hφ).mdifferentiableAt (x := q) (by simp)
  have hU := (contMDiff_surfPartialU hφ).mdifferentiableAt (x := q) (by simp)
  apply surf_tangent_ext hφ
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hA hU hA]
    simp only [inner_fun_surfA_self, inner_fun_surfPartialU_surfA, mvfderiv_const, zero_apply,
      VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right, inner_zero_left,
      mlieBracket_surfA_surfPartialU hφ q, mlieBracket_surfPartialU_surfA hφ q,
      inner_smul_right, inner_surfA_surfPartialU]
    ring
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hA hU hU]
    simp only [inner_fun_surfA_surfPartialU, inner_fun_surfPartialU_surfA, mvfderiv_const,
      zero_apply, VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right, inner_zero_left,
      mlieBracket_surfA_surfPartialU hφ q, mlieBracket_surfPartialU_surfA hφ q,
      inner_smul_right, inner_surfPartialU_self]
    ring

@[simp]
theorem surfNabla_surfPartialU_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    surfNabla hφ (surfPartialU hφ) (surfA hφ) q =
      partialU φ q.ofWithMetric • surfPartialU hφ q := by
  have hA := (contMDiff_surfA hφ).mdifferentiableAt (x := q) (by simp)
  have hU := (contMDiff_surfPartialU hφ).mdifferentiableAt (x := q) (by simp)
  apply surf_tangent_ext hφ
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hU hA hA]
    simp only [inner_fun_surfA_self, mvfderiv_const, zero_apply, VectorField.mlieBracket_self,
      Pi.zero_apply, inner_zero_right, mlieBracket_surfA_surfPartialU hφ q,
      mlieBracket_surfPartialU_surfA hφ q, inner_smul_left, inner_smul_right,
      inner_surfA_surfPartialU, inner_surfPartialU_surfA, RCLike.conj_to_real]
    ring
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hU hA hU]
    simp only [inner_fun_surfA_surfPartialU, inner_fun_surfPartialU_surfA, mvfderiv_const,
      zero_apply, VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right,
      mlieBracket_surfA_surfPartialU hφ q, mlieBracket_surfPartialU_surfA hφ q,
      inner_smul_left, inner_smul_right, inner_surfPartialU_self, RCLike.conj_to_real]
    ring

@[simp]
theorem surfNabla_surfPartialU_surfPartialU {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    surfNabla hφ (surfPartialU hφ) (surfPartialU hφ) q =
      (-partialU φ q.ofWithMetric) • surfA hφ q := by
  have hA := (contMDiff_surfA hφ).mdifferentiableAt (x := q) (by simp)
  have hU := (contMDiff_surfPartialU hφ).mdifferentiableAt (x := q) (by simp)
  apply surf_tangent_ext hφ
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hU hU hA]
    simp only [inner_fun_surfPartialU_surfA, inner_fun_surfA_surfPartialU, mvfderiv_const,
      zero_apply, VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right,
      mlieBracket_surfA_surfPartialU hφ q, mlieBracket_surfPartialU_surfA hφ q,
      inner_smul_left, inner_smul_right, inner_surfPartialU_self, inner_surfA_self,
      RCLike.conj_to_real]
    ring
  · rw [surfNabla_def, CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, ℝ × ℝ) hU hU hU]
    simp only [inner_fun_surfPartialU_self, mvfderiv_const, zero_apply,
      VectorField.mlieBracket_self, Pi.zero_apply, inner_zero_right, inner_smul_left,
      inner_surfA_surfPartialU, RCLike.conj_to_real]
    ring

/-- Explicit Levi-Civita connection formula in the orthonormal frame $(A, \partial_u)$
(`01_original.tex`, line 186): for $X = x_1 A + x_2 \partial_u$ and $Y = y_1 A + y_2 \partial_u$,
$\nabla_X Y = (X(y_1) - \phi_u x_2 y_2) A + (X(y_2) + \phi_u x_2 y_1) \partial_u$. -/
theorem surfNabla_frame {U : Opens (ℝ × ℝ)} {φ x₁ x₂ y₁ y₂ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hy₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ y₁)
    (hy₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ y₂) (q : AssocSurface hφ) :
    let XU : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
      fun p ↦ x₁ p • assocVecField U φ p + x₂ p • partialUVec U p
    surfNabla hφ
      (fun z ↦ x₁ z.ofWithMetric • surfA hφ z + x₂ z.ofWithMetric • surfPartialU hφ z)
      (fun z ↦ y₁ z.ofWithMetric • surfA hφ z + y₂ z.ofWithMetric • surfPartialU hφ z) q =
      (dirDeriv XU y₁ q.ofWithMetric -
        partialU φ q.ofWithMetric * x₂ q.ofWithMetric * y₂ q.ofWithMetric) • surfA hφ q +
      (dirDeriv XU y₂ q.ofWithMetric +
        partialU φ q.ofWithMetric * x₂ q.ofWithMetric * y₁ q.ofWithMetric) •
        surfPartialU hφ q := by
  intro XU
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
  let ofM : AssocSurface hφ → U := TauCeti.WithMetric.ofWithMetric
  have hof : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ofM :=
    TauCeti.WithMetric.contMDiff_ofWithMetric
  have hy₁C : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (y₁ ∘ ofM) := hy₁.comp hof
  have hy₂C : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (y₂ ∘ ofM) := hy₂.comp hof
  have hy₁S : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (y₁ ∘ ofM) q :=
    hy₁C.mdifferentiableAt (by simp)
  have hy₂S : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (y₂ ∘ ofM) q :=
    hy₂C.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z (surfA hφ z)) q :=
    (contMDiff_surfA hφ).mdifferentiableAt (by simp)
  have hU : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z (surfPartialU hφ z)) q :=
    (contMDiff_surfPartialU hφ).mdifferentiableAt (by simp)
  have hsmul₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z (((y₁ ∘ ofM) • surfA hφ) z)) :=
    hy₁C.smul_section (contMDiff_surfA hφ)
  have hsmul₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z (((y₂ ∘ ofM) • surfPartialU hφ) z)) :=
    hy₂C.smul_section (contMDiff_surfPartialU hφ)
  have hterm1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z (((y₁ ∘ ofM) • surfA hφ) z)) q :=
    hsmul₁.mdifferentiableAt (by simp)
  have hterm2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun z : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) z
        (((y₂ ∘ ofM) • surfPartialU hφ) z)) q :=
    hsmul₂.mdifferentiableAt (by simp)
  have hXS : x₁ q.ofWithMetric • surfA hφ q + x₂ q.ofWithMetric • surfPartialU hφ q =
      liftVecField hφ XU q := by
    simp [XU, surfA_def, surfPartialU_def]
  change cov (((y₁ ∘ ofM) • surfA hφ) + ((y₂ ∘ ofM) • surfPartialU hφ)) q
      (x₁ q.ofWithMetric • surfA hφ q + x₂ q.ofWithMetric • surfPartialU hφ q) = _
  rw [cov.isCovariantDerivativeOnUniv.add hterm1 hterm2, add_apply,
    cov.covariantDerivative_smul_section_apply hy₁S hA,
    cov.covariantDerivative_smul_section_apply hy₂S hU]
  have hd₁ : mvfderiv 𝓘(ℝ, ℝ × ℝ) (y₁ ∘ ofM) q
      (x₁ q.ofWithMetric • surfA hφ q + x₂ q.ofWithMetric • surfPartialU hφ q) =
      dirDeriv XU y₁ q.ofWithMetric := by
    rw [hXS, mvfderiv_comp_ofWithMetric_liftVecField]
  have hd₂ : mvfderiv 𝓘(ℝ, ℝ × ℝ) (y₂ ∘ ofM) q
      (x₁ q.ofWithMetric • surfA hφ q + x₂ q.ofWithMetric • surfPartialU hφ q) =
      dirDeriv XU y₂ q.ofWithMetric := by
    rw [hXS, mvfderiv_comp_ofWithMetric_liftVecField]
  rw [hd₁, hd₂, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  change (y₁ q.ofWithMetric • (x₁ q.ofWithMetric • surfNabla hφ (surfA hφ) (surfA hφ) q +
      x₂ q.ofWithMetric • surfNabla hφ (surfPartialU hφ) (surfA hφ) q) +
      dirDeriv XU y₁ q.ofWithMetric • surfA hφ q) +
    (y₂ q.ofWithMetric • (x₁ q.ofWithMetric • surfNabla hφ (surfA hφ) (surfPartialU hφ) q +
      x₂ q.ofWithMetric • surfNabla hφ (surfPartialU hφ) (surfPartialU hφ) q) +
      dirDeriv XU y₂ q.ofWithMetric • surfPartialU hφ q) = _
  rw [surfNabla_surfA_surfA, surfNabla_surfPartialU_surfA, surfNabla_surfA_surfPartialU,
    surfNabla_surfPartialU_surfPartialU]
  apply surf_tangent_ext hφ
  · simp only [inner_add_left, inner_smul_left, inner_zero_left, inner_surfA_self,
      inner_surfPartialU_surfA, RCLike.conj_to_real]
    ring
  · simp only [inner_add_left, inner_smul_left, inner_zero_left, inner_surfA_surfPartialU,
      inner_surfPartialU_self, RCLike.conj_to_real]
    ring

/-! ### Geodesic vector fields (Definition 2.1) and Gaussian curvature (`\eqref{curvatureK}`) -/

/-- Definition 2.1 (`01_original.tex`, lines 191–196): a smooth vector field $X$ on a smooth
Riemannian manifold $(M, g)$ is a *geodesic vector field* if $\nabla_X X = 0$ everywhere on $M$. -/
def IsGeodesicVecField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : ∀ x : M, TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x : M ↦ TotalSpace.mk' E x (X x)) ∧
    ∀ x : M, CovariantDerivative.leviCivitaConnection I M X x (X x) = 0

theorem isGeodesicVecField_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : ∀ x : M, TangentSpace I x) :
    IsGeodesicVecField I X ↔
      ContMDiff I I.tangent ∞ (fun x : M ↦ TotalSpace.mk' E x (X x)) ∧
        ∀ x : M, CovariantDerivative.leviCivitaConnection I M X x (X x) = 0 := by
  rfl

/-- Every $C^2$ integral curve $\gamma$ of a geodesic vector field $X$ on an open set
$s \subseteq \mathbb{R}$ is a Riemannian geodesic (`TauCeti.Manifold.IsGeodesicCurveOn`). -/
theorem IsGeodesicVecField.isGeodesicCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {X : ∀ x : M, TangentSpace I x} (hX : IsGeodesicVecField I X)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hint : IsMIntegralCurveOn γ X s) :
    TauCeti.Manifold.IsGeodesicCurveOn I γ s := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen hs]
  refine ⟨hγ₂, fun t ht ↦ ?_⟩
  rw [← CovariantDerivative.accelerationWithin_of_mem_nhds
      (CovariantDerivative.leviCivitaConnection I M) γ (hs.mem_nhds ht),
    CovariantDerivative.accelerationWithin_def]
  have hvel_eq : ∀ᶠ r in 𝓝[s] t,
      TauCeti.Manifold.curveVelocityWithin I γ s r = X (γ r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hint r hr) (hs.uniqueDiffWithinAt hr)
  have hvel_t : TauCeti.Manifold.curveVelocityWithin I γ s t = X (γ t) :=
    TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hint t ht) (hs.uniqueDiffWithinAt ht)
  rw [CovariantDerivative.alongCurveWithin_congr (CovariantDerivative.leviCivitaConnection I M)
      γ _ hvel_eq hvel_t,
    CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin
      (CovariantDerivative.leviCivitaConnection I M) γ X
      (hs.uniqueDiffWithinAt ht) (hint t ht).mdifferentiableWithinAt
      (hX.1.mdifferentiableAt (by simp)),
    hvel_t, hX.2 (γ t)]

/-- The associated vector field $A = \partial_x + \phi\partial_u$ is a geodesic vector field on
the associated surface $\mathcal{S} = (U, g)$ (`01_original.tex`, lines 198–201). -/
theorem isGeodesicVecField_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) :
    IsGeodesicVecField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) :=
  ⟨contMDiff_surfA hφ, surfNabla_surfA_surfA hφ⟩

/-- Algebraic curvature identity $A(\phi_u) + \phi_u^2 = \partial_u(A(\phi))$ for smooth
$\phi \in C^\infty(U)$ (`01_original.tex`, lines 264–267). -/
theorem dirDerivA_partialU_add_sq_eq_partialU_dirDerivA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (p : U) :
    dirDerivA φ (partialU φ) p + partialU φ p ^ 2 = partialU (dirDerivA φ φ) p := by
  have hφu : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialU φ) := contMDiff_partialU hφ
  have hφx : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialX φ) := contMDiff_partialX hφ
  have hAeq : dirDerivA φ φ = partialX φ + φ * partialU φ := funext fun r ↦ dirDerivA_eq φ φ r
  rw [hAeq]
  conv_rhs => rw [partialU_def]
  rw [dirDeriv_add (partialUVec U) (hφx.mdifferentiableAt (by simp))
      ((hφ.mul hφu).mdifferentiableAt (by simp)),
    dirDeriv_mul (partialUVec U) (hφ.mdifferentiableAt (by simp))
      (hφu.mdifferentiableAt (by simp)),
    ← partialU_def, ← partialU_def, ← partialU_def,
    ← partialX_partialU_eq_partialU_partialX hφ p, dirDerivA_eq]
  ring

/-- Action of the Riemann curvature tensor $R(\partial_u, A)A = -\partial_u(A(\phi))\,\partial_u$
on the associated surface $\mathcal{S} = (U, g)$. -/
theorem curvatureTensor_surfPartialU_surfA_surfA {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)).curvatureTensor q
      (surfPartialU hφ q) (surfA hφ q) (surfA hφ q) =
      (-partialU (dirDerivA φ φ) q.ofWithMetric) • surfPartialU hφ q := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
  change cov.curvatureTensor q (surfPartialU hφ q) (surfA hφ q) (surfA hφ q) = _
  rw [cov.curvatureTensor_apply q (contMDiff_surfPartialU hφ) (contMDiff_surfA hφ)
    (contMDiff_surfA hφ), CovariantDerivative.curvatureOperator_apply]
  have hterm1 : (fun y : AssocSurface hφ ↦ cov (surfA hφ) y (surfA hφ y)) =
      fun y : AssocSurface hφ ↦
        (0 : ℝ) • surfA hφ y + (0 : ℝ) • surfPartialU hφ y := by
    funext y
    change surfNabla hφ (surfA hφ) (surfA hφ) y = _
    rw [surfNabla_surfA_surfA]
    simp
  have hterm2 : (fun y : AssocSurface hφ ↦ cov (surfA hφ) y (surfPartialU hφ y)) =
      fun y : AssocSurface hφ ↦
        (0 : ℝ) • surfA hφ y + partialU φ y.ofWithMetric • surfPartialU hφ y := by
    funext y
    change surfNabla hφ (surfPartialU hφ) (surfA hφ) y = _
    rw [surfNabla_surfPartialU_surfA]
    simp
  have hn1 : cov (fun y : AssocSurface hφ ↦ cov (surfA hφ) y (surfA hφ y)) q
      (surfPartialU hφ q) = 0 := by
    rw [hterm1]
    have hf1 := surfNabla_frame (x₁ := fun _ ↦ 0) (x₂ := fun _ ↦ 1)
      (y₁ := fun _ ↦ 0) (y₂ := fun _ ↦ 0) hφ contMDiff_const contMDiff_const q
    dsimp only [surfNabla] at hf1
    simpa using hf1
  have hn2 : cov (fun y : AssocSurface hφ ↦ cov (surfA hφ) y (surfPartialU hφ y)) q
      (surfA hφ q) = dirDerivA φ (partialU φ) q.ofWithMetric • surfPartialU hφ q := by
    rw [hterm2]
    have hf2 := surfNabla_frame (x₁ := fun _ ↦ 1) (x₂ := fun _ ↦ 0)
      (y₁ := fun _ ↦ 0) (y₂ := partialU φ) hφ contMDiff_const (contMDiff_partialU hφ) q
    dsimp only [surfNabla] at hf2
    have hXU : (fun p : U ↦ (1 : ℝ) • assocVecField U φ p + (0 : ℝ) • partialUVec U p) =
        assocVecField U φ := by
      funext p; simp
    simpa [hXU, dirDerivA_def] using hf2
  have hn3 : cov (surfA hφ) q
      (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) (surfPartialU hφ) (surfA hφ) q) =
      (partialU φ q.ofWithMetric ^ 2) • surfPartialU hφ q := by
    rw [mlieBracket_surfPartialU_surfA hφ q, map_smul]
    change partialU φ q.ofWithMetric • surfNabla hφ (surfPartialU hφ) (surfA hφ) q = _
    rw [surfNabla_surfPartialU_surfA, smul_smul, sq]
  rw [hn1, hn2, hn3, zero_sub, ← dirDerivA_partialU_add_sq_eq_partialU_dirDerivA hφ q.ofWithMetric,
    neg_add, add_smul, neg_smul, neg_smul, sub_eq_add_neg]

/-- Gaussian curvature formula $\mathcal{K}(x, u) = -\partial_u(A(\phi(x, u)))$ on the associated
surface $\mathcal{S} = (U, g)$ (`01_original.tex`, line 205). -/
theorem gaussianCurvature_assocSurface {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (q : AssocSurface hφ) :
    TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q =
      -partialU (dirDerivA φ φ) q.ofWithMetric := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
  let e := assocOrthonormalBasis hφ q
  have hric1 := TauCeti.Manifold.ricciTensor_eq_gaussianCurvature_smul
    𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) (by simp) q (e 0) (e 0)
  have hric2 := cov.ricciTensor_eq_sum_inner q e (e 0) (e 0)
  rw [Fin.sum_univ_two, cov.curvatureTensor_self] at hric2
  simp only [e, assocOrthonormalBasis_zero, assocOrthonormalBasis_one,
    inner_surfA_self, mul_one, LinearMap.zero_apply, inner_zero_right, zero_add] at hric1 hric2
  rw [← hric1, hric2, curvatureTensor_surfPartialU_surfA_surfA hφ q,
    inner_smul_right, inner_surfPartialU_self, mul_one]

end
end Papers.arxiv_2404_14352
