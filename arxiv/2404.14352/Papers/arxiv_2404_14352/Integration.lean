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

public import Papers.arxiv_2404_14352.JacobiOperators
public import Papers.arxiv_2404_14352.SchrodingerODE
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Integration of First-Order ODEs by Relative Jacobi Fields

This module formalizes Section 3 of A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of
first-order ODEs by Jacobi fields* (`arXiv:2404.14352`), using only standard Lean axioms:

* Frame decomposition $J = \sigma A + \delta \partial_u$ (`frameSigma`, `frameDelta`), the coupled
  Jacobi system $A^2(\sigma) = 0$ and $A^2(\delta) + \mathcal{K}\delta = (\mathfrak{T} \circ
  \mathfrak{S})(\delta) = 0$ (`isRelativeJacobiField_frame_iff`,
  `isRelativeJacobiField_frame_iff_opT_opS`), and triviality characterization
  (`isTrivialJacobiField_frame_iff`).
* Restriction of smooth functions, derivatives, and operators to open subsets and simply connected
  open balls, together with local constancy of functions with $A(F) = 0$ and $\partial_u F = 0$
  (`isLocallyConstant_of_dirDerivA_eq_zero_of_partialU_eq_zero`).
* The four-step integration procedure (`integratingFactor_four_cases_of_nonTrivialJacobiField`,
  `exists_integratingFactor_of_nonTrivialJacobiField`): extracting a smooth global integrating
  factor on a nonempty simply connected open subset from any non-trivial relative Jacobi field.
* Constant-curvature surfaces (`constCurv_jacobiField_iff`, `constCurv_jacobiField_sol_iff`,
  `constCurv_exists_nonTrivialJacobiField`, `constCurv_exists_integratingFactor`).
* Reduction to Schrödinger-type ODEs $\ddot{\delta}(x) + k(x)\delta(x) = 0$
  (`schrodingerReduction_jacobiField_iff`, `schrodingerReduction_integratingFactor_of_opS_eq_zero`,
  `schrodingerReduction_integratingFactor_of_opS_ne_zero`), the
  generalized Schrödinger PDE $A^2(\delta) + \mathcal{K}\delta = 0$
  (`generalizedSchrodingerPDE_iff_opT_opS_eq_zero`), and counterexamples showing that
  $\mathfrak{T}(\delta)$ is not in general an integrating factor
  (`schrodinger_opT_not_integratingFactor_exp`, `schrodinger_opT_not_integratingFactor_sinh`).

## Source correspondence

* `01_original.tex`, lines 283–301: frame decomposition
  and coupled relative Jacobi equations.
* `01_original.tex`, lines 332–369: four-step integration procedure from a non-trivial relative
  Jacobi field.
* `01_original.tex`, lines 373–392: constant
  curvature surfaces and explicit non-trivial Jacobi fields.
* `01_original.tex`, lines 393–410: Schrödinger-type ODE reduction
  and generalized Schrödinger PDE.

## Formalization Notes

* `01_original.tex`, line 400: refers to the integrating factor provided by the method as
  $\mathfrak{T}(\delta)$ instead of $\mathfrak{S}(\delta)$ (Step 4(b), line 360). Counterexamples
  for $\phi(x, u) = u$ with $\delta(x) = e^x$ ($\mathfrak{S}(\delta) = 0$) and $\delta(x) = \sinh x$
  on $x > 0$ ($\mathfrak{S}(\delta) = e^{-x} \neq 0$) prove that $\mathfrak{T}(\delta)$ is not in
  general a local integrating factor.
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

/-! ### Frame decomposition and coupled Jacobi equations -/

/-- Tangential component $\sigma = g(J, A)$ of a vector field $J$ on $\mathcal{S} = (U, g)$ in the
orthonormal frame $(A, \partial_u)$. -/
def frameSigma {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (p : U) : ℝ :=
  ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
    surfA hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ

/-- Normal component $\delta = g(J, \partial_u)$ of a vector field $J$ on $\mathcal{S} = (U, g)$ in
the orthonormal frame $(A, \partial_u)$. -/
def frameDelta {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (p : U) : ℝ :=
  ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
    surfPartialU hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ

theorem frameSigma_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    frameSigma hφ J = fun p ↦
      ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
        surfA hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ := by
  rfl

theorem frameDelta_def {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    frameDelta hφ J = fun p ↦
      ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
        surfPartialU hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ := by
  rfl

@[simp]
theorem frameSigma_apply {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (p : U) :
    frameSigma hφ J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
        surfA hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ := by
  rfl

@[simp]
theorem frameDelta_apply {U : Opens (ℝ × ℝ)} {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (p : U) :
    frameDelta hφ J p =
      ⟪J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p),
        surfPartialU hφ (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)⟫_ℝ := by
  rfl

theorem frameSigma_frame {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (p : U) :
    frameSigma hφ
      (fun q ↦ σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) p =
      σ p := by
  simp only [frameSigma_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_surfA_self, inner_surfPartialU_surfA, mul_one, mul_zero, add_zero]

theorem frameDelta_frame {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (p : U) :
    frameDelta hφ
      (fun q ↦ σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) p =
      δ p := by
  simp only [frameDelta_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_surfA_surfPartialU, inner_surfPartialU_self, mul_one, mul_zero, zero_add]

/-- Orthogonal reconstruction $J = \sigma A + \delta \partial_u$ in the orthonormal frame
$(A, \partial_u)$. -/
theorem eq_frameSigma_add_frameDelta {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) (q : AssocSurface hφ) :
    J q = frameSigma hφ J q.ofWithMetric • surfA hφ q +
      frameDelta hφ J q.ofWithMetric • surfPartialU hφ q := by
  simpa only [frameSigma_apply, frameDelta_apply, TauCeti.WithMetric.toWithMetric_ofWithMetric]
    using surf_tangent_decomp hφ q (J q)

private theorem contMDiff_lowerTangentCoords {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (J q))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : U ↦ tangentCoords p
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
          (J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)))) := by
  let K : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p := fun p ↦
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)
      (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
      (J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p))
  have htm : ContMDiff 𝓘(ℝ, ℝ × ℝ).tangent 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiff_tangentMap le_rfl
  have hcomp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : U ↦ TotalSpace.mk' (ℝ × ℝ) p (K p)) := by
    refine (htm.comp (hJ.comp TauCeti.WithMetric.contMDiff_toWithMetric)).congr fun p ↦ ?_
    ext <;> simp [tangentMap, K]
  exact contMDiff_tangentSection_iff.mp hcomp

theorem contMDiff_frameSigma {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (J q))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (frameSigma hφ J) := by
  have hEq : frameSigma hφ J = fun p : U ↦
      (tangentCoords p
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
          (J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)))).1 := by
    funext p
    rw [frameSigma_apply, TauCeti.WithMetric.inner_def, surfA_def, ofWithMetric_liftVecField,
      assocMetric_inner, tangentCoords_assocVecField]
    ring
  rw [hEq]
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp (contMDiff_lowerTangentCoords hφ hJ)

theorem contMDiff_frameDelta {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦ TotalSpace.mk' (ℝ × ℝ) q (J q))) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (frameDelta hφ J) := by
  have hEq : frameDelta hφ J = fun p : U ↦
      (tangentCoords p
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
          (J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)))).2 -
      φ p * (tangentCoords p
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
          (J (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)))).1 := by
    funext p
    rw [frameDelta_apply, TauCeti.WithMetric.inner_def, surfPartialU_def, ofWithMetric_liftVecField,
      assocMetric_inner, tangentCoords_partialUVec]
    ring
  rw [hEq]
  have htc := contMDiff_lowerTangentCoords hφ hJ
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp htc).sub
    (hφ.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp htc))

/-- Covariant derivative along $A$ in the frame $(A, \partial_u)$:
$\nabla_A(\sigma A + \delta \partial_u) = A(\sigma) A + A(\delta) \partial_u$. -/
theorem surfNabla_surfA_frame {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ σ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) (q : AssocSurface hφ) :
    surfNabla hφ (surfA hφ)
      (fun z ↦ σ z.ofWithMetric • surfA hφ z + δ z.ofWithMetric • surfPartialU hφ z) q =
      dirDerivA φ σ q.ofWithMetric • surfA hφ q +
        dirDerivA φ δ q.ofWithMetric • surfPartialU hφ q := by
  have hfr := surfNabla_frame (x₁ := fun _ ↦ 1) (x₂ := fun _ ↦ 0) (y₁ := σ) (y₂ := δ)
    hφ hσ hδ q
  have hX : (fun z : AssocSurface hφ ↦
      (1 : ℝ) • surfA hφ z + (0 : ℝ) • surfPartialU hφ z) = surfA hφ := by
    funext z; simp
  have hXU : (fun p : U ↦ (1 : ℝ) • assocVecField U φ p + (0 : ℝ) • partialUVec U p) =
      assocVecField U φ := by
    funext p; simp
  dsimp only at hfr
  rw [hX, hXU] at hfr
  simpa only [mul_zero, zero_mul, sub_zero, add_zero, dirDerivA_def] using hfr

/-- Coupled Jacobi system in the frame $(A, \partial_u)$: for smooth $\sigma, \delta \in
C^\infty(U)$, $J = \sigma A + \delta \partial_u$ is a relative Jacobi field along $A$ if and only
if $A^2(\sigma) = 0$ and $A^2(\delta) + \mathcal{K}\delta = 0$. -/
theorem isRelativeJacobiField_frame_iff {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ σ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q ↦ σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) ↔
    (∀ p : U, dirDerivA φ (dirDerivA φ σ) p = 0) ∧
      (∀ p : U, dirDerivA φ (dirDerivA φ δ) p +
        TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
          (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p) * δ p = 0) := by
  have hof : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (TauCeti.WithMetric.ofWithMetric : AssocSurface hφ → U) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : AssocSurface hφ ↦
        TotalSpace.mk' (ℝ × ℝ) q
          (σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q)) :=
    ((hσ.comp hof).smul_section (contMDiff_surfA hφ)).add_section
      ((hδ.comp hof).smul_section (contMDiff_surfPartialU hφ))
  have hfirst : surfNabla hφ (surfA hφ)
      (fun z ↦ σ z.ofWithMetric • surfA hφ z + δ z.ofWithMetric • surfPartialU hφ z) =
      fun z ↦ dirDerivA φ σ z.ofWithMetric • surfA hφ z +
        dirDerivA φ δ z.ofWithMetric • surfPartialU hφ z :=
    funext fun z ↦ surfNabla_surfA_frame hφ hσ hδ z
  have hAσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (dirDerivA φ σ) := contMDiff_dirDerivA hφ hσ
  have hAδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (dirDerivA φ δ) := contMDiff_dirDerivA hφ hδ
  rw [isRelativeJacobiField_surfA_iff]
  simp only [hsmooth, true_and, hfirst]
  have hpt (q : AssocSurface hφ) :
      surfNabla hφ (surfA hφ)
        (fun z ↦ dirDerivA φ σ z.ofWithMetric • surfA hφ z +
          dirDerivA φ δ z.ofWithMetric • surfPartialU hφ z) q +
        TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q •
          ((σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) -
            ⟪σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q,
              surfA hφ q⟫_ℝ • surfA hφ q) =
      dirDerivA φ (dirDerivA φ σ) q.ofWithMetric • surfA hφ q +
        (dirDerivA φ (dirDerivA φ δ) q.ofWithMetric +
          TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q *
            δ q.ofWithMetric) • surfPartialU hφ q := by
    rw [surfNabla_surfA_frame hφ hAσ hAδ q]
    apply surf_tangent_ext hφ
    · simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        inner_surfA_self, inner_surfPartialU_surfA]
      ring
    · simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        inner_surfA_self, inner_surfPartialU_surfA, inner_surfA_surfPartialU,
        inner_surfPartialU_self]
      ring
  constructor
  · intro h
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hq := h (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
      rw [hpt] at hq
      have h1 := congrArg (fun v ↦ ⟪v, surfA hφ _⟫_ℝ) hq
      simpa only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real,
        inner_surfA_self, inner_surfPartialU_surfA, mul_one, mul_zero, add_zero,
        TauCeti.WithMetric.ofWithMetric_toWithMetric] using h1
    · have hq := h (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
      rw [hpt] at hq
      have h2 := congrArg (fun v ↦ ⟪v, surfPartialU hφ _⟫_ℝ) hq
      simpa only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real,
        inner_surfA_surfPartialU, inner_surfPartialU_self, mul_one, mul_zero, zero_add,
        TauCeti.WithMetric.ofWithMetric_toWithMetric] using h2
  · rintro ⟨h1, h2⟩ q
    rw [hpt, h1 q.ofWithMetric]
    have h2q := h2 q.ofWithMetric
    rw [TauCeti.WithMetric.toWithMetric_ofWithMetric] at h2q
    rw [h2q]
    simp

/-- Coordinate form of the coupled Jacobi system: $A^2(\sigma) = 0$ and
$A^2(\delta) - \partial_u(A(\phi))\delta = 0$. -/
theorem isRelativeJacobiField_frame_iff_coords {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ σ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q ↦ σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) ↔
    (∀ p : U, dirDerivA φ (dirDerivA φ σ) p = 0) ∧
      (∀ p : U, dirDerivA φ (dirDerivA φ δ) p + (-partialU (dirDerivA φ φ) p) * δ p = 0) := by
  rw [isRelativeJacobiField_frame_iff hφ hσ hδ]
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  rw [gaussianCurvature_assocSurface hφ, TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Operator form of the coupled Jacobi system: $A^2(\sigma) = 0$ and
$(\mathfrak{T} \circ \mathfrak{S})(\delta) = 0$. -/
theorem isRelativeJacobiField_frame_iff_opT_opS {U : Opens (ℝ × ℝ)} {φ σ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ σ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q ↦ σ q.ofWithMetric • surfA hφ q + δ q.ofWithMetric • surfPartialU hφ q) ↔
    (∀ p : U, dirDerivA φ (dirDerivA φ σ) p = 0) ∧
      (∀ p : U, opT U φ (opS U φ δ) p = 0) := by
  rw [isRelativeJacobiField_frame_iff hφ hσ hδ]
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  rw [opT_opS_eq_gaussianCurvature hφ hδ p]

/-- Extracting smooth frame components and the coupled equations $A^2(\sigma) = 0$ and
$(\mathfrak{T} \circ \mathfrak{S})(\delta) = 0$ from a relative Jacobi field $J$. -/
theorem IsRelativeJacobiField.frame_eqs {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ}
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (frameSigma hφ J) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (frameDelta hφ J) ∧
      (∀ p : U, dirDerivA φ (dirDerivA φ (frameSigma hφ J)) p = 0) ∧
      (∀ p : U, opT U φ (opS U φ (frameDelta hφ J)) p = 0) := by
  have hJsmooth := ((isRelativeJacobiField_surfA_iff hφ J).mp hJ).1
  have hσ := contMDiff_frameSigma hφ hJsmooth
  have hδ := contMDiff_frameDelta hφ hJsmooth
  have hJeq : J = fun q ↦
      frameSigma hφ J q.ofWithMetric • surfA hφ q +
        frameDelta hφ J q.ofWithMetric • surfPartialU hφ q :=
    funext fun q ↦ eq_frameSigma_add_frameDelta hφ J q
  rw [hJeq] at hJ
  obtain ⟨h1, h2⟩ := (isRelativeJacobiField_frame_iff_opT_opS hφ hσ hδ).mp hJ
  exact ⟨hσ, hδ, h1, h2⟩

/-- Frame characterization of trivial relative Jacobi fields: $J$ is trivial iff
$\sigma(x, u) = ax + b$ for some $a, b \in \mathbb{R}$ and $\delta = 0$. -/
theorem isTrivialJacobiField_frame_iff {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    (J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    IsTrivialJacobiField hφ J ↔
      (∃ a b : ℝ, ∀ p : U, frameSigma hφ J p = a * coordX U p + b) ∧
        (∀ p : U, frameDelta hφ J p = 0) := by
  rw [isTrivialJacobiField_def]
  constructor
  · rintro ⟨a, b, hEq⟩
    refine ⟨⟨a, b, fun p ↦ ?_⟩, fun p ↦ ?_⟩
    · rw [frameSigma_apply, hEq]
      simp only [inner_smul_left, RCLike.conj_to_real, inner_surfA_self, mul_one]
    · rw [frameDelta_apply, hEq]
      simp only [inner_smul_left, RCLike.conj_to_real, inner_surfA_surfPartialU, mul_zero]
  · rintro ⟨⟨a, b, hσ⟩, hδ⟩
    refine ⟨a, b, fun q ↦ ?_⟩
    rw [eq_frameSigma_add_frameDelta hφ J q, hσ q.ofWithMetric, hδ q.ofWithMetric]
    simp

/-! ### Restriction to open subsets and simply connected balls -/

private theorem contMDiff_opensIncl {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (Opens.inclusion hWU : W → U) :=
  contMDiff_inclusion hWU

private theorem tangentCoords_mfderiv_opensIncl {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) (p : W)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentCoords (Opens.inclusion hWU p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Opens.inclusion hWU : W → U) p v) = tangentCoords p v := by
  have hinc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Opens.inclusion hWU : W → U) p :=
    (contMDiff_opensIncl hWU (n := ∞)).mdifferentiableAt (by simp)
  apply Prod.ext
  · have hx : (coordX U ∘ (Opens.inclusion hWU : W → U)) = coordX W := by
      funext q; simp [coordX_apply]
    have hcomp : mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX U ∘ (Opens.inclusion hWU : W → U)) p v =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordX W) p v := congrArg (fun f ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) f p v) hx
    rw [← mvfderiv_coordX_apply, mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp p ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)) hinc,
      ← mvfderiv_apply_eq_mfderiv_apply, hcomp, mvfderiv_coordX_apply]
  · have hu : (coordU U ∘ (Opens.inclusion hWU : W → U)) = coordU W := by
      funext q; simp [coordU_apply]
    have hcomp : mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU U ∘ (Opens.inclusion hWU : W → U)) p v =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (coordU W) p v := congrArg (fun f ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) f p v) hu
    rw [← mvfderiv_coordU_apply, mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp p ((contMDiff_coordU U (n := ∞)).mdifferentiableAt (by simp)) hinc,
      ← mvfderiv_apply_eq_mfderiv_apply, hcomp, mvfderiv_coordU_apply]

private theorem partialX_comp_inclusion {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) {f : U → ℝ} {p : W}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f (Opens.inclusion hWU p)) :
    partialX (f ∘ Set.inclusion hWU) p = partialX f (Set.inclusion hWU p) := by
  have heq : (f ∘ Set.inclusion hWU : W → ℝ) = f ∘ (Opens.inclusion hWU : W → U) := rfl
  rw [heq, partialX_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p hf ((contMDiff_opensIncl hWU (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Opens.inclusion hWU : W → U) p (partialXVec W p) =
      partialXVec U (Opens.inclusion hWU p) := by
    apply tangentSpace_ext
    · rw [tangentCoords_mfderiv_opensIncl]; simp
    · rw [tangentCoords_mfderiv_opensIncl]; simp
  rw [hv, ← mvfderiv_apply_eq_mfderiv_apply, ← dirDeriv_def, ← partialX_def]

private theorem partialU_comp_inclusion {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) {f : U → ℝ} {p : W}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f (Opens.inclusion hWU p)) :
    partialU (f ∘ Set.inclusion hWU) p = partialU f (Set.inclusion hWU p) := by
  have heq : (f ∘ Set.inclusion hWU : W → ℝ) = f ∘ (Opens.inclusion hWU : W → U) := rfl
  rw [heq, partialU_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p hf ((contMDiff_opensIncl hWU (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Opens.inclusion hWU : W → U) p (partialUVec W p) =
      partialUVec U (Opens.inclusion hWU p) := by
    apply tangentSpace_ext
    · rw [tangentCoords_mfderiv_opensIncl]; simp
    · rw [tangentCoords_mfderiv_opensIncl]; simp
  rw [hv, ← mvfderiv_apply_eq_mfderiv_apply, ← dirDeriv_def, ← partialU_def]

private theorem dirDerivA_comp_inclusion {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) (φ : U → ℝ)
    {f : U → ℝ} {p : W} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f (Opens.inclusion hWU p)) :
    dirDerivA (φ ∘ Set.inclusion hWU) (f ∘ Set.inclusion hWU) p =
      dirDerivA φ f (Set.inclusion hWU p) := by
  rw [dirDerivA_eq, dirDerivA_eq, partialX_comp_inclusion hWU hf,
    partialU_comp_inclusion hWU hf]
  rfl

private theorem opS_comp_inclusion {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) {φ h : U → ℝ} {p : W}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) φ (Opens.inclusion hWU p))
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h (Opens.inclusion hWU p)) :
    opS W (φ ∘ Set.inclusion hWU) (h ∘ Set.inclusion hWU) p =
      opS U φ h (Set.inclusion hWU p) := by
  rw [opS_apply, opS_apply, dirDerivA_comp_inclusion hWU φ hh, partialU_comp_inclusion hWU hφ]
  rfl

private theorem opT_comp_inclusion {W U : Opens (ℝ × ℝ)} (hWU : W ≤ U) {φ h : U → ℝ} {p : W}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) φ (Opens.inclusion hWU p))
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) h (Opens.inclusion hWU p)) :
    opT W (φ ∘ Set.inclusion hWU) (h ∘ Set.inclusion hWU) p =
      opT U φ h (Set.inclusion hWU p) := by
  rw [opT_apply, opT_apply, dirDerivA_comp_inclusion hWU φ hh, partialU_comp_inclusion hWU hφ]
  rfl

/-- Every point $p_0 \in U$ at which a continuous function $f : U \to \mathbb{R}$ does not vanish
admits a nonempty simply connected open ball $W \subseteq U$ containing $p_0$ on which $f$ is
nowhere vanishing. -/
theorem exists_simplyConnected_ball_ne_zero {U : Opens (ℝ × ℝ)} {f : U → ℝ}
    (hf : Continuous f) {p₀ : U} (hp₀ : f p₀ ≠ 0) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      p₀.1 ∈ W ∧ SimplyConnectedSpace W ∧ ∀ q : W, f (Set.inclusion hWU q) ≠ 0 := by
  have hopenV : IsOpen {p : U | f p ≠ 0} := isOpen_ne_fun hf continuous_const
  have hopenS : IsOpen ((Subtype.val : U → ℝ × ℝ) '' {p : U | f p ≠ 0}) :=
    U.isOpen.isOpenMap_subtype_val _ hopenV
  have hmem : p₀.1 ∈ (Subtype.val : U → ℝ × ℝ) '' {p : U | f p ≠ 0} := ⟨p₀, hp₀, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopenS p₀.1 hmem
  let W : Opens (ℝ × ℝ) := ⟨Metric.ball p₀.1 r, Metric.isOpen_ball⟩
  have hWU : W ≤ U := fun x hx ↦ by
    obtain ⟨q, -, hq⟩ := hball hx
    exact hq ▸ q.2
  have hsc : SimplyConnectedSpace W :=
    ((convex_ball p₀.1 r).isSimplyConnected (Metric.nonempty_ball.mpr hr)).simplyConnectedSpace
  refine ⟨W, hWU, Metric.mem_ball_self hr, hsc, fun q ↦ ?_⟩
  obtain ⟨y, hy, hyq⟩ := hball q.2
  have hEq : Set.inclusion hWU q = y := Subtype.ext hyq.symm
  rwa [hEq]

/-- Every point $p_0 \in U$ admits a nonempty simply connected open ball $W \subseteq U$ containing
$p_0$. -/
theorem exists_simplyConnected_ball {U : Opens (ℝ × ℝ)} (p₀ : U) :
    ∃ (W : Opens (ℝ × ℝ)) (_ : W ≤ U), p₀.1 ∈ W ∧ SimplyConnectedSpace W := by
  obtain ⟨W, hWU, hmem, hsc, -⟩ :=
    exists_simplyConnected_ball_ne_zero (U := U) (f := fun _ ↦ (1 : ℝ)) continuous_const
      (p₀ := p₀) one_ne_zero
  exact ⟨W, hWU, hmem, hsc⟩

/-! ### Local constancy and the four-step integration procedure -/

/-- If a differentiable function $F : U \to \mathbb{R}$ satisfies $A(F) = 0$ and $\partial_u F = 0$
everywhere on $U$, then $dF = 0$ and $F$ is locally constant. -/
theorem isLocallyConstant_of_dirDerivA_eq_zero_of_partialU_eq_zero {U : Opens (ℝ × ℝ)}
    {φ F : U → ℝ} (hF : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) F)
    (hA : ∀ p : U, dirDerivA φ F p = 0) (hU : ∀ p : U, partialU F p = 0) :
    IsLocallyConstant F := by
  apply hF.isLocallyConstant_of_mfderiv_eq_zero
  intro p
  rw [← TauCeti.mextDeriv_ofFunction_apply_eq_zero_iff,
    mextDeriv_ofFunction_eq_dx_add_pfaffian φ F p, hA p, hU p]
  simp

/-- On a preconnected open set $U \subseteq \mathbb{R}^2$, any smooth first integral $F$ with
$\partial_u F = 0$ everywhere is constant. -/
theorem exists_eq_const_of_dirDerivA_eq_zero_of_partialU_eq_zero {U : Opens (ℝ × ℝ)}
    [PreconnectedSpace U] {φ F : U → ℝ} (hF : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) F)
    (hA : ∀ p : U, dirDerivA φ F p = 0) (hU : ∀ p : U, partialU F p = 0) :
    ∃ c : ℝ, ∀ p : U, F p = c := by
  have hloc := isLocallyConstant_of_dirDerivA_eq_zero_of_partialU_eq_zero hF hA hU
  rcases isEmpty_or_nonempty U with hE | hne
  · exact ⟨0, fun p ↦ IsEmpty.elim hE p⟩
  · obtain ⟨p₀⟩ := hne
    exact ⟨F p₀, fun p ↦ hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ p) (mem_univ p₀)⟩

/-- Any non-constant first integral $F$ on a preconnected open set $U$ yields a nonempty simply
connected open subset $W \subseteq U$ on which $\partial_u F$ is a global integrating factor with
primitive $F|_W$. -/
theorem exists_integratingFactor_of_isFirstIntegral_not_const {U : Opens (ℝ × ℝ)}
    [PreconnectedSpace U] {φ F : U → ℝ} (hF : IsFirstIntegral U φ F)
    (hnc : ¬ ∃ c : ℝ, ∀ p : U, F p = c) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      (W : Set (ℝ × ℝ)).Nonempty ∧ SimplyConnectedSpace W ∧
        IsIntegratingFactor W (φ ∘ Set.inclusion hWU) (partialU F ∘ Set.inclusion hWU) := by
  obtain ⟨hFs, hFA⟩ := (isFirstIntegral_iff U φ F).mp hF
  have hU_exists : ∃ p₀ : U, partialU F p₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hnc (exists_eq_const_of_dirDerivA_eq_zero_of_partialU_eq_zero
      (hFs.mdifferentiable (by simp)) hFA h)
  obtain ⟨p₀, hp₀⟩ := hU_exists
  obtain ⟨W, hWU, hmem, hsc, hne⟩ :=
    exists_simplyConnected_ball_ne_zero (contMDiff_partialU hFs).continuous hp₀
  refine ⟨W, hWU, ⟨p₀.1, hmem⟩, hsc, ?_⟩
  rw [isIntegratingFactor_def]
  have hincl : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Opens.inclusion hWU : W → U) :=
    contMDiff_opensIncl hWU
  refine ⟨(contMDiff_partialU hFs).comp hincl, hne, F ∘ Set.inclusion hWU, hFs.comp hincl,
    fun q ↦ ?_⟩
  rw [mextDeriv_ofFunction_eq_smul_pfaffian_iff,
    dirDerivA_comp_inclusion hWU φ (hFs.mdifferentiableAt (by simp)),
    partialU_comp_inclusion hWU (hFs.mdifferentiableAt (by simp))]
  exact ⟨hFA _, rfl⟩

/-- Step 2 (`FIF`): for any relative Jacobi field $J$, $F := A(\sigma)$ is a first integral of
$A$. -/
theorem isFirstIntegral_dirDerivA_frameSigma {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ}
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J) :
    IsFirstIntegral U φ (dirDerivA φ (frameSigma hφ J)) := by
  obtain ⟨hσ, -, hA2, -⟩ := hJ.frame_eqs
  exact (isFirstIntegral_iff _ _ _).mpr ⟨contMDiff_dirDerivA hφ hσ, hA2⟩

/-- Step 3 (`FIG`): if $A(\sigma) = a$ is constant, then $G := \sigma - a x$ is a first integral of
$A$. -/
theorem isFirstIntegral_frameSigma_sub_mul_coordX {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ}
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J) {a : ℝ}
    (ha : ∀ p : U, dirDerivA φ (frameSigma hφ J) p = a) :
    IsFirstIntegral U φ (fun p : U ↦ frameSigma hφ J p - a * coordX U p) := by
  obtain ⟨hσ, -, -, -⟩ := hJ.frame_eqs
  rw [isFirstIntegral_iff]
  refine ⟨hσ.sub (contMDiff_const.mul (contMDiff_coordX U)), fun p ↦ ?_⟩
  let g : U → ℝ := fun q ↦ a * coordX U q
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p :=
    (contMDiff_const.mul (contMDiff_coordX U (n := ∞))).mdifferentiableAt (by simp)
  rw [dirDerivA_def]
  change dirDeriv (assocVecField U φ) (frameSigma hφ J - g) p = 0
  rw [dirDeriv_sub _ (hσ.mdifferentiableAt (by simp)) hg]
  have hgval : dirDeriv (assocVecField U φ) g p = a := by
    change dirDeriv (assocVecField U φ) (fun q ↦ a * coordX U q) p = a
    rw [dirDeriv_const_mul _ a ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)),
      ← dirDerivA_def, dirDerivA_coordX, mul_one]
  rw [← dirDerivA_def, ha p, hgval, sub_self]

/-- Step 3 non-vanishing conclusion: if $J$ is non-trivial and $\sigma(x, u) = ax + b$, then
$\delta$ does not vanish identically on $U$. -/
theorem exists_frameDelta_ne_zero_of_sigma_affine {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    {hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ}
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hnt : ¬ IsTrivialJacobiField hφ J) {a b : ℝ}
    (hσ : ∀ p : U, frameSigma hφ J p = a * coordX U p + b) :
    ∃ p₀ : U, frameDelta hφ J p₀ ≠ 0 := by
  by_contra h
  push Not at h
  exact hnt ((isTrivialJacobiField_frame_iff hφ J).mpr ⟨⟨a, b, hσ⟩, h⟩)

/-- Step 4 (`deltanozero`): given smooth $\delta \in C^\infty(U)$ with $(\mathfrak{T} \circ
\mathfrak{S})(\delta) = 0$ and a point $p_0 \in U$ with $\delta(p_0) \neq 0$, there exists a
nonempty simply connected open subset $W \subseteq U$ on which either $\mathfrak{S}(\delta) = 0$
and $\delta^{-1}$ is a global integrating factor, or $\mathfrak{S}(\delta) \neq 0$ and
$\mathfrak{S}(\delta)$ is a global integrating factor. -/
theorem step4_integratingFactor_of_opT_opS_eq_zero {U : Opens (ℝ × ℝ)} {φ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ)
    (hTS : ∀ p : U, opT U φ (opS U φ δ) p = 0) {p₀ : U} (hp₀ : δ p₀ ≠ 0) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      (W : Set (ℝ × ℝ)).Nonempty ∧ SimplyConnectedSpace W ∧
        (((∀ q : W, δ (Set.inclusion hWU q) ≠ 0) ∧
            (∀ q : W, opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU) q = 0) ∧
            IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
              (fun q ↦ (δ (Set.inclusion hWU q))⁻¹)) ∨
          ((∀ q : W, opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU) q ≠ 0) ∧
            IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
              (opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU)))) := by
  obtain ⟨W₀, hW₀U, hp₀W₀, hsc₀, hδne₀⟩ := exists_simplyConnected_ball_ne_zero hδ.continuous hp₀
  have hincl₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Opens.inclusion hW₀U : W₀ → U) :=
    contMDiff_opensIncl hW₀U
  by_cases hSzero : ∀ q : W₀, opS W₀ (φ ∘ Set.inclusion hW₀U) (δ ∘ Set.inclusion hW₀U) q = 0
  · refine ⟨W₀, hW₀U, ⟨p₀.1, hp₀W₀⟩, hsc₀, Or.inl ⟨hδne₀, hSzero, ?_⟩⟩
    exact isIntegratingFactor_inv_of_opS_eq_zero (hφ.comp hincl₀) (hδ.comp hincl₀) hδne₀ hSzero
  · push Not at hSzero
    obtain ⟨q₁, hq₁⟩ := hSzero
    have hq₁U : opS U φ δ (Set.inclusion hW₀U q₁) ≠ 0 := by
      rwa [← opS_comp_inclusion hW₀U (hφ.mdifferentiableAt (by simp))
        (hδ.mdifferentiableAt (by simp))]
    obtain ⟨W, hWU, hmemW, hscW, hSne⟩ :=
      exists_simplyConnected_ball_ne_zero (contMDiff_opS hφ hδ).continuous hq₁U
    have hinclW : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Opens.inclusion hWU : W → U) :=
      contMDiff_opensIncl hWU
    have hSeq : opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU) =
        opS U φ δ ∘ Set.inclusion hWU :=
      funext fun q ↦ opS_comp_inclusion hWU (hφ.mdifferentiableAt (by simp))
        (hδ.mdifferentiableAt (by simp))
    have hSneW : ∀ q : W, opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU) q ≠ 0 := by
      intro q; rw [hSeq]; exact hSne q
    have hTSW : ∀ q : W,
        opT W (φ ∘ Set.inclusion hWU)
          (opS W (φ ∘ Set.inclusion hWU) (δ ∘ Set.inclusion hWU)) q = 0 := by
      intro q
      rw [hSeq, opT_comp_inclusion hWU (hφ.mdifferentiableAt (by simp))
        ((contMDiff_opS hφ hδ).mdifferentiableAt (by simp))]
      exact hTS _
    refine ⟨W, hWU, ⟨q₁.1, hmemW⟩, hscW, Or.inr ⟨hSneW, ?_⟩⟩
    exact isIntegratingFactor_of_opT_eq_zero (hφ.comp hinclW)
      (contMDiff_opS (hφ.comp hinclW) (hδ.comp hinclW)) hSneW hTSW

/-- Explicit four-branch integration theorem: any non-trivial relative Jacobi field
$J = \sigma A + \delta \partial_u$ on a preconnected open set $U \subseteq \mathbb{R}^2$ produces
a nonempty simply connected open subset $W \subseteq U$ on which one of the four explicit
integrating factors ($\partial_u(A(\sigma))$, $\partial_u(\sigma - ax)$, $\delta^{-1}$, or
$\mathfrak{S}(\delta)$) integrates $-\phi\,dx + du \equiv 0$. -/
theorem integratingFactor_four_cases_of_nonTrivialJacobiField {U : Opens (ℝ × ℝ)}
    [PreconnectedSpace U] {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J)
    (hnt : ¬ IsTrivialJacobiField hφ J) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      (W : Set (ℝ × ℝ)).Nonempty ∧ SimplyConnectedSpace W ∧
        (IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
            (partialU (dirDerivA φ (frameSigma hφ J)) ∘ Set.inclusion hWU) ∨
          (∃ a : ℝ, (∀ p : U, dirDerivA φ (frameSigma hφ J) p = a) ∧
            IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
              (partialU (fun p : U ↦ frameSigma hφ J p - a * coordX U p) ∘
                Set.inclusion hWU)) ∨
          ((∀ q : W, frameDelta hφ J (Set.inclusion hWU q) ≠ 0) ∧
            (∀ q : W, opS W (φ ∘ Set.inclusion hWU)
              (frameDelta hφ J ∘ Set.inclusion hWU) q = 0) ∧
            IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
              (fun q ↦ (frameDelta hφ J (Set.inclusion hWU q))⁻¹)) ∨
          ((∀ q : W, opS W (φ ∘ Set.inclusion hWU)
              (frameDelta hφ J ∘ Set.inclusion hWU) q ≠ 0) ∧
            IsIntegratingFactor W (φ ∘ Set.inclusion hWU)
              (opS W (φ ∘ Set.inclusion hWU) (frameDelta hφ J ∘ Set.inclusion hWU)))) := by
  by_cases hFconst : ∃ a : ℝ, ∀ p : U, dirDerivA φ (frameSigma hφ J) p = a
  · rcases hFconst with ⟨a, ha⟩
    by_cases hGconst : ∃ b : ℝ, ∀ p : U, frameSigma hφ J p - a * coordX U p = b
    · rcases hGconst with ⟨b, hb⟩
      have hσaff : ∀ p : U, frameSigma hφ J p = a * coordX U p + b := fun p ↦ by linarith [hb p]
      obtain ⟨p₀, hp₀⟩ := exists_frameDelta_ne_zero_of_sigma_affine hnt hσaff
      obtain ⟨-, hδ, -, hTS⟩ := hJ.frame_eqs
      obtain ⟨W, hWU, hneW, hscW, hstep4⟩ :=
        step4_integratingFactor_of_opT_opS_eq_zero hφ hδ hTS hp₀
      refine ⟨W, hWU, hneW, hscW, ?_⟩
      rcases hstep4 with h4a | h4b
      · exact Or.inr (Or.inr (Or.inl h4a))
      · exact Or.inr (Or.inr (Or.inr h4b))
    · obtain ⟨W, hWU, hneW, hscW, hif⟩ :=
        exists_integratingFactor_of_isFirstIntegral_not_const
          (isFirstIntegral_frameSigma_sub_mul_coordX hJ ha) hGconst
      exact ⟨W, hWU, hneW, hscW, Or.inr (Or.inl ⟨a, ha, hif⟩)⟩
  · obtain ⟨W, hWU, hneW, hscW, hif⟩ :=
      exists_integratingFactor_of_isFirstIntegral_not_const
        (isFirstIntegral_dirDerivA_frameSigma hJ) hFconst
    exact ⟨W, hWU, hneW, hscW, Or.inl hif⟩

/-- Main integration theorem: the knowledge of a non-trivial relative Jacobi field along $A$ on a
preconnected open set $U \subseteq \mathbb{R}^2$ yields a smooth global integrating factor on a
nonempty simply connected open subset $W \subseteq U$. -/
theorem exists_integratingFactor_of_nonTrivialJacobiField {U : Opens (ℝ × ℝ)}
    [PreconnectedSpace U] {φ : U → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ)
    {J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q}
    (hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J)
    (hnt : ¬ IsTrivialJacobiField hφ J) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      (W : Set (ℝ × ℝ)).Nonempty ∧ SimplyConnectedSpace W ∧
        ∃ μ : W → ℝ, IsIntegratingFactor W (φ ∘ Set.inclusion hWU) μ := by
  obtain ⟨W, hWU, hneW, hscW, hcases⟩ :=
    integratingFactor_four_cases_of_nonTrivialJacobiField hφ hJ hnt
  refine ⟨W, hWU, hneW, hscW, ?_⟩
  rcases hcases with h1 | ⟨a, -, h2⟩ | ⟨-, -, h3⟩ | ⟨-, h4⟩
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩

/-! ### Functions of $x$ alone and Schrödinger / constant-curvature reductions -/

/-- Directional derivative along $A$ of a function $\delta(x)$ depending only on $x$:
$A(\delta \circ x) = \delta' \circ x$. -/
theorem dirDerivA_comp_coordX {U : Opens (ℝ × ℝ)} (φ : U → ℝ) {δ : ℝ → ℝ} {p : U}
    (hδ : DifferentiableAt ℝ δ (coordX U p)) :
    dirDerivA φ (δ ∘ coordX U) p = deriv δ (coordX U p) := by
  rw [dirDerivA_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p hδ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have hcx : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordX U) p (assocVecField U φ p) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordX U p)).symm 1 := by
    rw [NormedSpace.fromTangentSpace_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_coordX_apply, tangentCoords_assocVecField]
  rw [hcx, mfderiv_eq_fderiv, hδ.hasDerivAt.hasFDerivAt.fderiv]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (δ (coordX U p))).symm
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv δ (coordX U p))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordX U p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (coordX U p)).symm 1))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    NormedSpace.fromTangentSpace_symm_apply]

/-- Second directional derivative along $A$ of a smooth function $\delta(x)$ depending only on $x$:
$A^2(\delta \circ x) = \ddot{\delta} \circ x$. -/
theorem dirDerivA_dirDerivA_comp_coordX {U : Opens (ℝ × ℝ)} (φ : U → ℝ) {δ : ℝ → ℝ}
    (hδ : ContDiff ℝ 2 δ) (p : U) :
    dirDerivA φ (dirDerivA φ (δ ∘ coordX U)) p = iteratedDeriv 2 δ (coordX U p) := by
  have h1 : dirDerivA φ (δ ∘ coordX U) = deriv δ ∘ coordX U :=
    funext fun q ↦ dirDerivA_comp_coordX φ (hδ.differentiable (by norm_num) (coordX U q))
  have hd1 : DifferentiableAt ℝ (deriv δ) (coordX U p) := by
    have h := hδ.differentiable_iteratedDeriv 1 (by norm_num) (coordX U p)
    simpa only [iteratedDeriv_one] using h
  rw [h1, dirDerivA_comp_coordX φ hd1, iteratedDeriv_succ, iteratedDeriv_one]

/-- Section 3.2 (Schrödinger-type reduction, curvature form): when $\mathcal{K}(x, u) = k(x)$
depends only on $x$, $J = \delta(x)\partial_u$ is a relative Jacobi field along $A$ if and only if
$\ddot{\delta}(x) + k(x)\delta(x) = 0$ on the $x$-projection of $U$. -/
theorem schrodingerReduction_jacobiField_iff {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k δ : ℝ → ℝ}
    (hK : ∀ p : U,
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
        (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p) = k (coordX U p))
    (hδ : ContDiff ℝ ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q : AssocSurface hφ ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q) ↔
    ∀ p : U, iteratedDeriv 2 δ (coordX U p) + k (coordX U p) * δ (coordX U p) = 0 := by
  have hδU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (δ ∘ coordX U) :=
    hδ.contMDiff.comp (contMDiff_coordX U)
  have hJeq : (fun q : AssocSurface hφ ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q) =
      fun q : AssocSurface hφ ↦
        (0 : ℝ) • surfA hφ q + (δ ∘ coordX U) q.ofWithMetric • surfPartialU hφ q := by
    funext q; simp
  rw [hJeq, isRelativeJacobiField_frame_iff hφ contMDiff_const hδU]
  have h0 : ∀ p : U, dirDerivA φ (dirDerivA φ (fun _ : U ↦ (0 : ℝ))) p = 0 := by
    intro p
    have h0' : dirDerivA φ (fun _ : U ↦ (0 : ℝ)) = fun _ : U ↦ (0 : ℝ) :=
      funext fun q ↦ dirDerivA_const φ 0 q
    rw [h0', dirDerivA_const]
  refine (and_iff_right h0).trans (forall_congr' fun p ↦ ?_)
  rw [dirDerivA_dirDerivA_comp_coordX φ (hδ.of_le (by simp)) p, hK p]
  rfl

/-- Section 3.2 (Schrödinger-type reduction, coordinate form): when
$-\partial_u(A(\phi))(x, u) = k(x)$, $J = \delta(x)\partial_u$ is a relative Jacobi field along
$A$ iff $\ddot{\delta}(x) + k(x)\delta(x) = 0$. -/
theorem schrodingerReduction_jacobiField_iff_coords {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k δ : ℝ → ℝ}
    (hK : ∀ p : U, -partialU (dirDerivA φ φ) p = k (coordX U p))
    (hδ : ContDiff ℝ ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q : AssocSurface hφ ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q) ↔
    ∀ p : U, iteratedDeriv 2 δ (coordX U p) + k (coordX U p) * δ (coordX U p) = 0 :=
  schrodingerReduction_jacobiField_iff hφ
    (fun p ↦ by rw [gaussianCurvature_assocSurface hφ,
      TauCeti.WithMetric.ofWithMetric_toWithMetric, hK p]) hδ

/-- Section 3.2: given a smooth solution $\delta$ of $\ddot{\delta}(x) + k(x)\delta(x) = 0$ where
$\mathcal{K}(x, u) = k(x)$, we have $(\mathfrak{T} \circ \mathfrak{S})(\delta \circ x) = 0$; hence
if $\delta \circ x \neq 0$ and $\mathfrak{S}(\delta \circ x) = 0$ then $(\delta \circ x)^{-1}$ is a
local (or on simply connected $U$, global) integrating factor, and if $\mathfrak{S}(\delta \circ x)
\neq 0$ everywhere then $\mathfrak{S}(\delta \circ x)$ is a local (or global) integrating factor. -/
theorem schrodingerReduction_opT_opS_eq_zero {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k δ : ℝ → ℝ}
    (hK : ∀ p : U, -partialU (dirDerivA φ φ) p = k (coordX U p))
    (hδ : ContDiff ℝ ∞ δ)
    (hode : ∀ p : U, iteratedDeriv 2 δ (coordX U p) + k (coordX U p) * δ (coordX U p) = 0) :
    ∀ p : U, opT U φ (opS U φ (δ ∘ coordX U)) p = 0 := by
  intro p
  have hδU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (δ ∘ coordX U) :=
    hδ.contMDiff.comp (contMDiff_coordX U)
  rw [opT_opS_eq hφ hδU p, hK p, dirDerivA_dirDerivA_comp_coordX φ (hδ.of_le (by simp)) p]
  exact hode p

theorem schrodingerReduction_integratingFactor_of_opS_eq_zero {U : Opens (ℝ × ℝ)}
    [SimplyConnectedSpace U] {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {δ : ℝ → ℝ}
    (hδ : ContDiff ℝ ∞ δ)
    (hne : ∀ p : U, δ (coordX U p) ≠ 0)
    (hS : ∀ p : U, opS U φ (δ ∘ coordX U) p = 0) :
    IsIntegratingFactor U φ (fun p ↦ (δ (coordX U p))⁻¹) :=
  isIntegratingFactor_inv_of_opS_eq_zero hφ (hδ.contMDiff.comp (contMDiff_coordX U)) hne hS

theorem schrodingerReduction_integratingFactor_of_opS_ne_zero {U : Opens (ℝ × ℝ)}
    [SimplyConnectedSpace U] {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k δ : ℝ → ℝ}
    (hK : ∀ p : U, -partialU (dirDerivA φ φ) p = k (coordX U p))
    (hδ : ContDiff ℝ ∞ δ)
    (hode : ∀ p : U, iteratedDeriv 2 δ (coordX U p) + k (coordX U p) * δ (coordX U p) = 0)
    (hSne : ∀ p : U, opS U φ (δ ∘ coordX U) p ≠ 0) :
    IsIntegratingFactor U φ (opS U φ (δ ∘ coordX U)) :=
  isIntegratingFactor_of_opT_eq_zero hφ
    (contMDiff_opS hφ (hδ.contMDiff.comp (contMDiff_coordX U))) hSne
    (schrodingerReduction_opT_opS_eq_zero hφ hK hδ hode)

/-- Generalized Schrödinger PDE (`01_original.tex`, lines 405–408):
$A^2(\delta) + \mathcal{K}\delta = 0$ holds at $p \in U$ iff
$(\mathfrak{T} \circ \mathfrak{S})(\delta)(p) = 0$. -/
theorem generalizedSchrodingerPDE_iff_opT_opS_eq_zero {U : Opens (ℝ × ℝ)} {φ δ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hδ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ δ) (p : U) :
    dirDerivA φ (dirDerivA φ δ) p +
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ)
        (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p) * δ p = 0 ↔
    opT U φ (opS U φ δ) p = 0 := by
  rw [opT_opS_eq_gaussianCurvature hφ hδ p]

/-! ### Section 3.1: Constant curvature surfaces -/

/-- Section 3.1: when the associated surface has constant Gaussian curvature $\mathcal{K} = k$,
$J = \delta(x)\partial_u$ is a relative Jacobi field along $A$ if and only if
$\ddot{\delta}(x) + k\,\delta(x) = 0$ on the $x$-projection of $U$. -/
theorem constCurv_jacobiField_iff {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k : ℝ}
    (hK : ∀ q : AssocSurface hφ,
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q = k)
    {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q : AssocSurface hφ ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q) ↔
    ∀ p : U, iteratedDeriv 2 δ (coordX U p) + k * δ (coordX U p) = 0 :=
  schrodingerReduction_jacobiField_iff hφ (k := fun _ ↦ k) (fun _ ↦ hK _) hδ

/-- Bridge between constant-curvature relative Jacobi fields $J = \delta(x)\partial_u$ on a
preconnected open set $U$ and the explicit general solution formula (`constCurvODE_eq_iff`). -/
theorem constCurv_jacobiField_sol_iff {U : Opens (ℝ × ℝ)} [PreconnectedSpace U] {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k : ℝ}
    (hK : ∀ q : AssocSurface hφ,
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q = k)
    {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ)
      (fun q : AssocSurface hφ ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q) ↔
    ∃ A B : ℝ, ∀ p : U,
      δ (coordX U p) =
        if 0 < k then
          A * Real.cos (Real.sqrt k * coordX U p) + B * Real.sin (Real.sqrt k * coordX U p)
        else if k = 0 then A + B * coordX U p
        else
          A * Real.cosh (Real.sqrt (-k) * coordX U p) +
            B * Real.sinh (Real.sqrt (-k) * coordX U p) := by
  let s : Set ℝ := Prod.fst '' (U : Set (ℝ × ℝ))
  have hs : IsOpen s := isOpenMap_fst _ U.isOpen
  have hUconn : IsPreconnected (U : Set (ℝ × ℝ)) := by
    have h := (isPreconnected_univ (α := U)).image Subtype.val continuous_subtype_val.continuousOn
    simpa [Set.image_univ, Subtype.range_coe] using h
  have hconn : IsPreconnected s := hUconn.image Prod.fst continuous_fst.continuousOn
  have hC2 : ContDiffOn ℝ 2 δ s := (hδ.of_le (by simp)).contDiffOn
  rw [constCurv_jacobiField_iff hφ hK hδ]
  have hfor : (∀ p : U, iteratedDeriv 2 δ (coordX U p) + k * δ (coordX U p) = 0) ↔
      (ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x + k * δ x = 0) := by
    simp only [hC2, true_and]
    constructor
    · rintro h x ⟨⟨a, b⟩, hab, rfl⟩
      simpa [coordX_apply] using h ⟨(a, b), hab⟩
    · intro h p
      exact h (coordX U p) ⟨p.1, p.2, (coordX_apply U p).symm⟩
  rw [hfor, constCurvODE_eq_iff hs hconn]
  refine exists₂_congr fun A B ↦ ?_
  constructor
  · intro h p
    exact h (coordX U p) ⟨p.1, p.2, (coordX_apply U p).symm⟩
  · rintro h x ⟨⟨a, b⟩, hab, rfl⟩
    simpa [coordX_apply] using h ⟨(a, b), hab⟩

private def constCurvDelta (k x₀ : ℝ) : ℝ → ℝ :=
  if 0 < k then fun x ↦ Real.cos (Real.sqrt k * (x - x₀))
  else if k = 0 then fun _ ↦ 1
  else fun x ↦ Real.cosh (Real.sqrt (-k) * x)

private theorem contDiff_constCurvDelta (k x₀ : ℝ) : ContDiff ℝ ∞ (constCurvDelta k x₀) := by
  unfold constCurvDelta
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  · exact contDiff_const
  · exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private theorem constCurvDelta_eval_ne_zero (k x₀ : ℝ) : constCurvDelta k x₀ x₀ ≠ 0 := by
  unfold constCurvDelta
  split_ifs
  · simp
  · exact one_ne_zero
  · exact (Real.cosh_pos _).ne'

private theorem constCurvDelta_solves (k x₀ x : ℝ) :
    iteratedDeriv 2 (constCurvDelta k x₀) x + k * constCurvDelta k x₀ x = 0 := by
  have hiff := (constCurvODE_eq_iff (k := k) isOpen_univ isPreconnected_univ
    (δ := constCurvDelta k x₀)).mpr
  have hmem : ∃ A B : ℝ, ∀ t ∈ (univ : Set ℝ),
      constCurvDelta k x₀ t =
        if 0 < k then A * Real.cos (Real.sqrt k * t) + B * Real.sin (Real.sqrt k * t)
        else if k = 0 then A + B * t
        else A * Real.cosh (Real.sqrt (-k) * t) + B * Real.sinh (Real.sqrt (-k) * t) := by
    unfold constCurvDelta
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · refine ⟨1, 0, fun t _ ↦ ?_⟩
      simp [not_lt.mpr hk.le, hk.ne]
    · refine ⟨1, 0, fun t _ ↦ ?_⟩
      simp
    · refine ⟨Real.cos (Real.sqrt k * x₀), Real.sin (Real.sqrt k * x₀), fun t _ ↦ ?_⟩
      simp only [hk, ↓reduceIte]
      have harg : Real.sqrt k * (t - x₀) = Real.sqrt k * t - Real.sqrt k * x₀ := by ring
      rw [harg, Real.cos_sub]
      ring
  exact (hiff hmem).2 x (mem_univ x)

/-- On any surface of constant Gaussian curvature $\mathcal{K} = k$ and around any point $p_0 \in
U$, there exists an explicit non-trivial relative Jacobi field $J = \delta(x)\partial_u$ with
$\delta(x_0) \neq 0$. -/
theorem constCurv_exists_nonTrivialJacobiField {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k : ℝ}
    (hK : ∀ q : AssocSurface hφ,
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q = k)
    (p₀ : U) :
    ∃ J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
      IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J ∧
        ¬ IsTrivialJacobiField hφ J ∧
        frameDelta hφ J p₀ ≠ 0 := by
  let δ := constCurvDelta k (coordX U p₀)
  let J : ∀ q : AssocSurface hφ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
    fun q ↦ δ (coordX U q.ofWithMetric) • surfPartialU hφ q
  have hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA hφ) J :=
    (constCurv_jacobiField_iff hφ hK (contDiff_constCurvDelta k (coordX U p₀))).mpr
      (fun p ↦ constCurvDelta_solves k (coordX U p₀) (coordX U p))
  have hδp₀ : frameDelta hφ J p₀ ≠ 0 := by
    have hval : frameDelta hφ J p₀ = δ (coordX U p₀) := by
      simp [J, frameDelta_apply, inner_smul_left]
    rw [hval]
    exact constCurvDelta_eval_ne_zero k (coordX U p₀)
  have hnt : ¬ IsTrivialJacobiField hφ J := fun htriv ↦
    hδp₀ (((isTrivialJacobiField_frame_iff hφ J).mp htriv).2 p₀)
  exact ⟨J, hJ, hnt, hδp₀⟩

/-- Section 3.1: every first-order ODE whose associated surface has constant Gaussian curvature
$\mathcal{K} = k$ admits a smooth global integrating factor on a nonempty simply connected open
subset $W \subseteq U$. -/
theorem constCurv_exists_integratingFactor {U : Opens (ℝ × ℝ)} {φ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) {k : ℝ}
    (hK : ∀ q : AssocSurface hφ,
      TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface hφ) q = k)
    (p₀ : U) :
    ∃ (W : Opens (ℝ × ℝ)) (hWU : W ≤ U),
      (W : Set (ℝ × ℝ)).Nonempty ∧ SimplyConnectedSpace W ∧
        ∃ μ : W → ℝ, IsIntegratingFactor W (φ ∘ Set.inclusion hWU) μ := by
  let δ := constCurvDelta k (coordX U p₀)
  have hδU : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (δ ∘ coordX U) :=
    (contDiff_constCurvDelta k (coordX U p₀)).contMDiff.comp (contMDiff_coordX U)
  have hKcoord : ∀ p : U, -partialU (dirDerivA φ φ) p = k := fun p ↦ by
    have h := hK (TauCeti.WithMetric.toWithMetric (assocMetric hφ) p)
    rwa [gaussianCurvature_assocSurface hφ, TauCeti.WithMetric.ofWithMetric_toWithMetric] at h
  have hTS : ∀ p : U, opT U φ (opS U φ (δ ∘ coordX U)) p = 0 :=
    schrodingerReduction_opT_opS_eq_zero hφ (k := fun _ ↦ k) hKcoord
      (contDiff_constCurvDelta k (coordX U p₀))
      (fun p ↦ constCurvDelta_solves k (coordX U p₀) (coordX U p))
  obtain ⟨W, hWU, hneW, hscW, h4⟩ :=
    step4_integratingFactor_of_opT_opS_eq_zero hφ hδU hTS
      (p₀ := p₀) (constCurvDelta_eval_ne_zero k (coordX U p₀))
  refine ⟨W, hWU, hneW, hscW, ?_⟩
  rcases h4 with ⟨-, -, hif⟩ | ⟨-, hif⟩
  · exact ⟨_, hif⟩
  · exact ⟨_, hif⟩

/-! ### Converse closedness criterion and Section 3.2 erratum counterexamples -/

private theorem partialX_congr_of_eventuallyEq {U : Opens (ℝ × ℝ)} {f g : U → ℝ} {p : U}
    (h : f =ᶠ[𝓝 p] g) : partialX f p = partialX g p := by
  simp only [partialX_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply, h.mfderiv_eq]
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) (partialXVec U p) = _
  rfl

private theorem partialU_congr_of_eventuallyEq {U : Opens (ℝ × ℝ)} {f g : U → ℝ} {p : U}
    (h : f =ᶠ[𝓝 p] g) : partialU f p = partialU g p := by
  simp only [partialU_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply, h.mfderiv_eq]
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) (partialUVec U p) = _
  rfl

/-- Necessary condition for a local integrating factor: if $\mu$ is a local integrating factor for
$-\phi\,dx + du \equiv 0$, then $\mathfrak{T}(\mu) = 0$ everywhere on $U$. -/
theorem opT_eq_zero_of_isLocalIntegratingFactor {U : Opens (ℝ × ℝ)} {φ μ : U → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ) (hμ : IsLocalIntegratingFactor U φ μ) :
    ∀ p : U, opT U φ μ p = 0 := by
  rcases (isLocalIntegratingFactor_def U φ μ).mp hμ with ⟨hμs, -, hloc⟩
  intro p
  obtain ⟨F, W, hF, hpW, hprim⟩ := hloc p
  have hWnhds : W ∈ 𝓝 p := hprim.isOpen.mem_nhds hpW
  have hFU : partialU F =ᶠ[𝓝 p] μ := by
    filter_upwards [hWnhds] with y hy
    exact (mextDeriv_ofFunction_eq_smul_pfaffian_iff.mp (hprim.mextDeriv_eq y hy)).2
  have hFX : partialX F =ᶠ[𝓝 p] fun y ↦ -(φ y * μ y) := by
    filter_upwards [hWnhds] with y hy
    obtain ⟨hA, hU⟩ := mextDeriv_ofFunction_eq_smul_pfaffian_iff.mp (hprim.mextDeriv_eq y hy)
    rw [dirDerivA_eq, hU] at hA
    linarith
  have h1 : partialX (partialU F) p = partialX μ p := partialX_congr_of_eventuallyEq hFU
  have h2 : partialU (partialX F) p = -(partialU φ p * μ p + φ p * partialU μ p) := by
    rw [partialU_congr_of_eventuallyEq hFX, partialU_def]
    change dirDeriv (partialUVec U) (-(φ * μ)) p = _
    rw [dirDeriv_neg, dirDeriv_mul _ (hφ.mdifferentiableAt (by simp))
      (hμs.mdifferentiableAt (by simp)), ← partialU_def, ← partialU_def]
    ring
  have hmix := partialX_partialU_eq_partialU_partialX hF p
  rw [h1, h2] at hmix
  rw [opT_apply, dirDerivA_eq]
  linarith

/-- Section 3.2 erratum (`01_original.tex`, line 400), Witness 1 ($\mathfrak{S}(\delta) = 0$):
for the ODE $u'(x) = u$ on $\mathbb{R}^2$ (constant curvature $k = -1$), $\delta(x) = e^x$ solves
$\ddot{\delta}(x) + k\delta(x) = 0$ and satisfies $\mathfrak{S}(\delta) = 0$ (so $e^{-x}$ is a
global integrating factor), whereas $\mathfrak{T}(\delta)(x, u) = 2e^x$ has
$d(\mathfrak{T}(\delta)(-u\,dx + du)) \neq 0$ and is not a local integrating factor. -/
theorem schrodinger_opT_not_integratingFactor_exp :
    let U : Opens (ℝ × ℝ) := ⊤
    let φ : U → ℝ := coordU U
    let δ : ℝ → ℝ := Real.exp
    (∀ p : U, -partialU (dirDerivA φ φ) p = -1) ∧
    (∀ p : U, iteratedDeriv 2 δ (coordX U p) + (-1) * δ (coordX U p) = 0) ∧
    (∀ p : U, opS U φ (δ ∘ coordX U) p = 0) ∧
    IsIntegratingFactor U φ (fun p ↦ (δ (coordX U p))⁻¹) ∧
    (∀ p : U, opT U φ (δ ∘ coordX U) p = 2 * Real.exp (coordX U p)) ∧
    TauCeti.mextDeriv
      (fun q ↦ opT U φ (δ ∘ coordX U) q • pfaffianForm U φ q) ≠ 0 ∧
    ¬ IsLocalIntegratingFactor U φ (opT U φ (δ ∘ coordX U)) := by
  intro U φ δ
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ := contMDiff_coordU U
  have hδ : ContDiff ℝ ∞ δ := Real.contDiff_exp
  have hAφ : dirDerivA φ φ = coordU U := funext fun p ↦ dirDerivA_coordU φ p
  have hK : ∀ p : U, -partialU (dirDerivA φ φ) p = -1 := fun p ↦ by
    rw [hAφ, partialU_coordU]
  have hode : ∀ p : U, iteratedDeriv 2 δ (coordX U p) + (-1) * δ (coordX U p) = 0 := fun p ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp [δ]
  have hS : ∀ p : U, opS U φ (δ ∘ coordX U) p = 0 := fun p ↦ by
    rw [opS_apply, dirDerivA_comp_coordX φ (Real.differentiableAt_exp (x := coordX U p)),
      partialU_coordU]
    simp [δ]
  have hT : ∀ p : U, opT U φ (δ ∘ coordX U) p = 2 * Real.exp (coordX U p) := fun p ↦ by
    rw [opT_apply, dirDerivA_comp_coordX φ (Real.differentiableAt_exp (x := coordX U p)),
      partialU_coordU]
    simp [δ]
    ring
  have hsc : SimplyConnectedSpace U :=
    (convex_univ.isSimplyConnected univ_nonempty).simplyConnectedSpace
  have hIF : IsIntegratingFactor U φ (fun p ↦ (δ (coordX U p))⁻¹) :=
    schrodingerReduction_integratingFactor_of_opS_eq_zero hφ hδ
      (fun p ↦ (Real.exp_pos _).ne') hS
  have hTT : ∀ p : U, opT U φ (opT U φ (δ ∘ coordX U)) p = 4 * Real.exp (coordX U p) := by
    intro p
    have hTeq : opT U φ (δ ∘ coordX U) = (fun x ↦ 2 * Real.exp x) ∘ coordX U := funext hT
    rw [opT_apply, hTeq, dirDerivA_comp_coordX φ
      ((Real.differentiableAt_exp (x := coordX U p)).const_mul 2), partialU_coordU]
    have hd : deriv (fun x ↦ 2 * Real.exp x) (coordX U p) = 2 * Real.exp (coordX U p) :=
      ((Real.hasDerivAt_exp (coordX U p)).const_mul 2).deriv
    rw [hd]
    simp
    ring
  let p₀ : U := ⟨(0, 0), trivial⟩
  have hTTne : opT U φ (opT U φ (δ ∘ coordX U)) p₀ ≠ 0 := by
    rw [hTT p₀]
    positivity
  have hnotloc : ¬ IsLocalIntegratingFactor U φ (opT U φ (δ ∘ coordX U)) := fun hloc ↦
    hTTne (opT_eq_zero_of_isLocalIntegratingFactor hφ hloc p₀)
  have hmext : TauCeti.mextDeriv
      (fun q ↦ opT U φ (δ ∘ coordX U) q • pfaffianForm U φ q) ≠ 0 := by
    intro hzero
    exact hTTne ((mextDeriv_smul_pfaffianForm_eq_zero_iff hφ
      (contMDiff_opT hφ (hδ.contMDiff.comp (contMDiff_coordX U)))).mp hzero p₀)
  exact ⟨hK, hode, hS, hIF, hT, hmext, hnotloc⟩

/-- Section 3.2 erratum (`01_original.tex`, line 400), Witness 2 ($\mathfrak{S}(\delta) \neq 0$):
for the ODE $u'(x) = u$ on the simply connected half-plane $U = \{(x, u) : x > 0\}$ ($k = -1$),
$\delta(x) = \sinh x$ is nowhere vanishing, solves $\ddot{\delta}(x) - \delta(x) = 0$, and has
$\mathfrak{S}(\delta)(x, u) = e^{-x} \neq 0$, which IS a global integrating factor; by contrast,
$\mathfrak{T}(\delta)(x, u) = e^x$ has $d(\mathfrak{T}(\delta)(-u\,dx + du)) \neq 0$ and is NOT a
local integrating factor. -/
theorem schrodinger_opT_not_integratingFactor_sinh :
    let U : Opens (ℝ × ℝ) := ⟨{p : ℝ × ℝ | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩
    let φ : U → ℝ := coordU U
    let δ : ℝ → ℝ := Real.sinh
    (∀ p : U, -partialU (dirDerivA φ φ) p = -1) ∧
    (∀ p : U, δ (coordX U p) ≠ 0) ∧
    (∀ p : U, iteratedDeriv 2 δ (coordX U p) + (-1) * δ (coordX U p) = 0) ∧
    (∀ p : U, opS U φ (δ ∘ coordX U) p = Real.exp (-coordX U p)) ∧
    IsIntegratingFactor U φ (opS U φ (δ ∘ coordX U)) ∧
    (∀ p : U, opT U φ (δ ∘ coordX U) p = Real.exp (coordX U p)) ∧
    TauCeti.mextDeriv
      (fun q ↦ opT U φ (δ ∘ coordX U) q • pfaffianForm U φ q) ≠ 0 ∧
    ¬ IsLocalIntegratingFactor U φ (opT U φ (δ ∘ coordX U)) := by
  intro U φ δ
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ := contMDiff_coordU U
  have hδ : ContDiff ℝ ∞ δ := Real.contDiff_sinh
  have hAφ : dirDerivA φ φ = coordU U := funext fun p ↦ dirDerivA_coordU φ p
  have hK : ∀ p : U, -partialU (dirDerivA φ φ) p = -1 := fun p ↦ by
    rw [hAφ, partialU_coordU]
  have hδne : ∀ p : U, δ (coordX U p) ≠ 0 := fun p ↦ by
    rw [coordX_apply]
    exact (Real.sinh_pos_iff.mpr p.2).ne'
  have hode : ∀ p : U, iteratedDeriv 2 δ (coordX U p) + (-1) * δ (coordX U p) = 0 := fun p ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv Real.sinh = Real.cosh := funext fun t ↦ (Real.hasDerivAt_sinh t).deriv
    have h2 : deriv Real.cosh (coordX U p) = Real.sinh (coordX U p) :=
      (Real.hasDerivAt_cosh (coordX U p)).deriv
    rw [h1, h2]
    ring
  have hS : ∀ p : U, opS U φ (δ ∘ coordX U) p = Real.exp (-coordX U p) := fun p ↦ by
    rw [opS_apply, dirDerivA_comp_coordX φ (Real.hasDerivAt_sinh (coordX U p)).differentiableAt,
      partialU_coordU, (Real.hasDerivAt_sinh (coordX U p)).deriv, one_mul, Function.comp_apply]
    dsimp only [δ]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hT : ∀ p : U, opT U φ (δ ∘ coordX U) p = Real.exp (coordX U p) := fun p ↦ by
    rw [opT_apply, dirDerivA_comp_coordX φ (Real.hasDerivAt_sinh (coordX U p)).differentiableAt,
      partialU_coordU, (Real.hasDerivAt_sinh (coordX U p)).deriv, one_mul, Function.comp_apply]
    dsimp only [δ]
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hconv : Convex ℝ (U : Set (ℝ × ℝ)) := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.1 := hx
    have hy' : 0 < y.1 := hy
    change 0 < a * x.1 + b * y.1
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb (le_of_lt hy'))
  have hsc : SimplyConnectedSpace U :=
    (hconv.isSimplyConnected ⟨(1, 0), by change 0 < (1 : ℝ); norm_num⟩).simplyConnectedSpace
  have hIF : IsIntegratingFactor U φ (opS U φ (δ ∘ coordX U)) :=
    schrodingerReduction_integratingFactor_of_opS_ne_zero hφ (k := fun _ ↦ -1) hK hδ hode
      (fun p ↦ by rw [hS p]; exact (Real.exp_pos _).ne')
  have hTT : ∀ p : U, opT U φ (opT U φ (δ ∘ coordX U)) p = 2 * Real.exp (coordX U p) := by
    intro p
    have hTeq : opT U φ (δ ∘ coordX U) = Real.exp ∘ coordX U := funext hT
    rw [opT_apply, hTeq, dirDerivA_comp_coordX φ (Real.differentiableAt_exp (x := coordX U p)),
      partialU_coordU]
    simp
    ring
  let p₀ : U := ⟨(1, 0), by change 0 < (1 : ℝ); norm_num⟩
  have hTTne : opT U φ (opT U φ (δ ∘ coordX U)) p₀ ≠ 0 := by
    rw [hTT p₀]
    positivity
  have hnotloc : ¬ IsLocalIntegratingFactor U φ (opT U φ (δ ∘ coordX U)) := fun hloc ↦
    hTTne (opT_eq_zero_of_isLocalIntegratingFactor hφ hloc p₀)
  have hmext : TauCeti.mextDeriv
      (fun q ↦ opT U φ (δ ∘ coordX U) q • pfaffianForm U φ q) ≠ 0 := by
    intro hzero
    exact hTTne ((mextDeriv_smul_pfaffianForm_eq_zero_iff hφ
      (contMDiff_opT hφ (hδ.contMDiff.comp (contMDiff_coordX U)))).mp hzero p₀)
  exact ⟨hK, hδne, hode, hS, hIF, hT, hmext, hnotloc⟩

end
end Papers.arxiv_2404_14352
