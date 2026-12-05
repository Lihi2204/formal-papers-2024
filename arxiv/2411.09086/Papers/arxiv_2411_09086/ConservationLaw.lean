module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strictly Hyperbolic Conservation Laws and Wave Curves

System-level foundations from Sections 1 and 3 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `ConservationLaw`, `ConservationLaw.linearIndependent_eigenvec`, `ConservationLaw.eigenvecBasis`.
* `ConservationLaw.charNonlinearity`, `ConservationLaw.IsGenuinelyNonlinear`,
  `ConservationLaw.IsLinearlyDegenerate`, `ConservationLaw.HasPureFieldTypes`,
  `ConservationLaw.HasDqOrthonormalEigenframe`, `ConservationLaw.orthonormal_cholesky_eigenvec`.
* `ConservationLaw.HasRankineHugoniot`, `ConservationLaw.avgJacobianFlux`,
  `ConservationLaw.avgJacobianConserved`, `ConservationLaw.hasRankineHugoniot_iff_avgJacobian`,
  `ConservationLaw.IsLaxShock`, `ConservationLaw.laxShockLocus`,
  `ConservationLaw.backwardLaxShockLocus`, `ConservationLaw.HasExtendedLax`.
* `WaveCurveFamily`, `WaveCurveFamily.simpleCurve_eq_add_integral`,
  `WaveCurveFamily.strictMonoOn_eigenval_simpleCurve`,
  `WaveCurveFamily.eigenval_simpleCurve_eq_of_isLinearlyDegenerate`,
  `WaveCurveFamily.hasRankineHugoniot_simpleCurve_of_isLinearlyDegenerate`,
  `WaveCurveFamily.simpleWave_conservation_eq_zero`, `linearConservationLaw`,
  `linearWaveCurveFamily`, `diagonalConservationLaw`.

## Source correspondence

* System (`\eqref{eqsys}`), generalized eigenproblem (`\eqref{ev}`), $Dq$-orthonormality
  (`\eqref{ortho}`), Rankine–Hugoniot (`\eqref{sc}`), Lax and extended Lax shocks (`\eqref{Laxent}`,
  `\eqref{Sk}`, `\eqref{sig}`), and simple / elementary wave curves (`\eqref{ODE}`, `\eqref{Wk}`,
  `\eqref{lgp}`, `\eqref{simple}`, `\eqref{Ek}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace

/-- An $N \times N$ strictly hyperbolic system of conservation laws $q(u)_t + f(u)_x = 0$ on an
open domain $\mathcal{U} \subseteq \mathbb{R}^N$, with $C^2$ conserved quantities and fluxes,
non-singular Jacobian $Dq(u)$, and $C^1$ generalized eigenvalues
$\lambda_1(u) < \dots < \lambda_N(u)$ and right eigenvectors $r_k(u) \ne 0$. -/
structure ConservationLaw (N : ℕ) where
  /-- Open state domain $\mathcal{U} \subseteq \mathbb{R}^N$. -/
  domain : Set (EuclideanSpace ℝ (Fin N))
  /-- Openness of $\mathcal{U}$. -/
  isOpen_domain : IsOpen domain
  /-- Vector of conserved quantities $q : \mathbb{R}^N \to \mathbb{R}^N$. -/
  conserved : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Flux vector field $f : \mathbb{R}^N \to \mathbb{R}^N$. -/
  flux : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- $C^2$ regularity of $q$ on $\mathcal{U}$. -/
  contDiffOn_conserved : ContDiffOn ℝ 2 conserved domain
  /-- $C^2$ regularity of $f$ on $\mathcal{U}$. -/
  contDiffOn_flux : ContDiffOn ℝ 2 flux domain
  /-- Non-vanishing determinant of the Jacobian $Dq(u)$ on $\mathcal{U}$. -/
  det_fderiv_conserved_ne_zero : ∀ u ∈ domain, (fderiv ℝ conserved u).det ≠ 0
  /-- Characteristic speeds $\lambda_k : \mathbb{R}^N \to \mathbb{R}$. -/
  eigenval : Fin N → EuclideanSpace ℝ (Fin N) → ℝ
  /-- Right generalized eigenvector fields $r_k : \mathbb{R}^N \to \mathbb{R}^N$. -/
  eigenvec : Fin N → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- $C^1$ regularity of each characteristic speed $\lambda_k$ on $\mathcal{U}$. -/
  contDiffOn_eigenval : ∀ k, ContDiffOn ℝ 1 (eigenval k) domain
  /-- $C^1$ regularity of each right eigenvector field $r_k$ on $\mathcal{U}$. -/
  contDiffOn_eigenvec : ∀ k, ContDiffOn ℝ 1 (eigenvec k) domain
  /-- Non-vanishing of each right eigenvector $r_k(u)$ on $\mathcal{U}$. -/
  eigenvec_ne_zero : ∀ k, ∀ u ∈ domain, eigenvec k u ≠ 0
  /-- Generalized eigenvalue equation $Df(u) r_k(u) = \lambda_k(u) Dq(u) r_k(u)$. -/
  generalized_eigenvalue :
    ∀ k, ∀ u ∈ domain,
      fderiv ℝ flux u (eigenvec k u) = eigenval k u • fderiv ℝ conserved u (eigenvec k u)
  /-- Strict hyperbolicity $\lambda_1(u) < \dots < \lambda_N(u)$ at each $u \in \mathcal{U}$. -/
  strictly_hyperbolic : ∀ u ∈ domain, StrictMono fun k : Fin N ↦ eigenval k u

namespace ConservationLaw

variable {N : ℕ} (L : ConservationLaw N)

/-- Differentiability of `L.conserved` at $u \in \mathcal{U}$. -/
theorem differentiableAt_conserved {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    DifferentiableAt ℝ L.conserved u :=
  (L.contDiffOn_conserved u hu).contDiffAt (L.isOpen_domain.mem_nhds hu) |>.differentiableAt
    (by norm_num)

/-- Differentiability of `L.flux` at $u \in \mathcal{U}$. -/
theorem differentiableAt_flux {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    DifferentiableAt ℝ L.flux u :=
  ((L.contDiffOn_flux u hu).contDiffAt (L.isOpen_domain.mem_nhds hu)).differentiableAt
    (by norm_num)

/-- Differentiability of `L.eigenval k` at $u \in \mathcal{U}$. -/
theorem differentiableAt_eigenval (k : Fin N) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    DifferentiableAt ℝ (L.eigenval k) u :=
  (L.contDiffOn_eigenval k u hu).contDiffAt (L.isOpen_domain.mem_nhds hu) |>.differentiableAt
    one_ne_zero

/-- Differentiability of `L.eigenvec k` at $u \in \mathcal{U}$. -/
theorem differentiableAt_eigenvec (k : Fin N) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    DifferentiableAt ℝ (L.eigenvec k) u :=
  (L.contDiffOn_eigenvec k u hu).contDiffAt (L.isOpen_domain.mem_nhds hu) |>.differentiableAt
    one_ne_zero

private noncomputable def fderivConservedEquiv {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((fderiv ℝ L.conserved u).toLinearMap.equivOfDetNeZero
    (L.det_fderiv_conserved_ne_zero u hu)).toContinuousLinearEquiv

private lemma fderivConservedEquiv_apply {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    (v : EuclideanSpace ℝ (Fin N)) :
    L.fderivConservedEquiv hu v = fderiv ℝ L.conserved u v := by simp [fderivConservedEquiv]

private lemma fderivConservedEquiv_symm_fderiv {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    (v : EuclideanSpace ℝ (Fin N)) :
    (L.fderivConservedEquiv hu).symm (fderiv ℝ L.conserved u v) = v := by
  rw [← L.fderivConservedEquiv_apply hu v]; exact (L.fderivConservedEquiv hu).symm_apply_apply v

/-- Bijectivity of the Jacobian $Dq(u)$ at every state $u \in \mathcal{U}$. -/
theorem bijective_fderiv_conserved {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    Function.Bijective (fderiv ℝ L.conserved u) := by
  have hcoe : (L.fderivConservedEquiv hu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ L.conserved u := funext (L.fderivConservedEquiv_apply hu)
  exact hcoe ▸ (L.fderivConservedEquiv hu).bijective

/-- Invertibility of $Dq(u)$ in the continuous endomorphism algebra at $u \in \mathcal{U}$. -/
theorem isUnit_fderiv_conserved {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    IsUnit (fderiv ℝ L.conserved u) := by
  refine ⟨⟨fderiv ℝ L.conserved u, (L.fderivConservedEquiv hu).symm.toContinuousLinearMap, ?_, ?_⟩,
    rfl⟩
  · ext1 v
    change fderiv ℝ L.conserved u ((L.fderivConservedEquiv hu).symm v) = v
    rw [← L.fderivConservedEquiv_apply hu]; exact (L.fderivConservedEquiv hu).apply_symm_apply v
  · ext1 v; exact L.fderivConservedEquiv_symm_fderiv hu v

/-- At every state $u \in \mathcal{U}$, the right generalized eigenvectors $r_1(u), \dots, r_N(u)$
are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_eigenvec {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    LinearIndependent ℝ (fun k : Fin N ↦ L.eigenvec k u) := by
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin N)) :=
    ((L.fderivConservedEquiv hu).symm.toContinuousLinearMap.comp (fderiv ℝ L.flux u)).toLinearMap
  refine Module.End.eigenvectors_linearIndependent' T (fun k ↦ L.eigenval k u)
    (L.strictly_hyperbolic u hu).injective (fun k ↦ L.eigenvec k u) fun k ↦ ?_
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, L.eigenvec_ne_zero k u hu⟩
  change (L.fderivConservedEquiv hu).symm (fderiv ℝ L.flux u (L.eigenvec k u)) =
    L.eigenval k u • L.eigenvec k u
  rw [L.generalized_eigenvalue k u hu, map_smul, L.fderivConservedEquiv_symm_fderiv hu]

/-- Basis of $\mathbb{R}^N$ formed by the right generalized eigenvectors at $u \in \mathcal{U}$. -/
noncomputable def eigenvecBasis {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    Module.Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun k ↦ L.eigenvec k u)
    (L.linearIndependent_eigenvec hu) (by simp)

@[simp] theorem coe_eigenvecBasis {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    ⇑(L.eigenvecBasis hu) = fun k : Fin N ↦ L.eigenvec k u := by simp [eigenvecBasis]

@[simp] theorem eigenvecBasis_apply {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) (k : Fin N) :
    L.eigenvecBasis hu k = L.eigenvec k u := by simp [eigenvecBasis]

/-- Directional derivative $r_k(u) \cdot \nabla \lambda_k(u) = D\lambda_k(u)(r_k(u))$. -/
noncomputable def charNonlinearity (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ (L.eigenval k) u (L.eigenvec k u)

theorem charNonlinearity_def (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) :
    L.charNonlinearity k u = fderiv ℝ (L.eigenval k) u (L.eigenvec k u) := by rfl

/-- Euclidean inner-product identity
$r_k(u) \cdot \nabla \lambda_k(u) = \langle \nabla \lambda_k(u), r_k(u) \rangle_{\mathbb{R}}$. -/
theorem charNonlinearity_eq_inner_gradient (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) :
    L.charNonlinearity k u = ⟪gradient (L.eigenval k) u, L.eigenvec k u⟫_ℝ := by
  rw [charNonlinearity, inner_gradient_left]

/-- Genuine nonlinearity $r_k(u) \cdot \nabla \lambda_k(u) > 0$ of the $k$-th family on
$\mathcal{U}$. -/
def IsGenuinelyNonlinear (k : Fin N) : Prop := ∀ u ∈ L.domain, 0 < L.charNonlinearity k u

/-- Linear degeneracy $r_k(u) \cdot \nabla \lambda_k(u) = 0$ of the $k$-th family on
$\mathcal{U}$. -/
def IsLinearlyDegenerate (k : Fin N) : Prop := ∀ u ∈ L.domain, L.charNonlinearity k u = 0

/-- Every characteristic family of `L` is either genuinely nonlinear or linearly degenerate. -/
def HasPureFieldTypes : Prop := ∀ k : Fin N, L.IsGenuinelyNonlinear k ∨ L.IsLinearlyDegenerate k

/-- On a nonempty domain $\mathcal{U}$, no characteristic family is both genuinely nonlinear and
linearly degenerate. -/
theorem not_isGenuinelyNonlinear_and_isLinearlyDegenerate (hne : L.domain.Nonempty) (k : Fin N) :
    ¬(L.IsGenuinelyNonlinear k ∧ L.IsLinearlyDegenerate k) := by
  rintro ⟨hgnl, hld⟩; rcases hne with ⟨u, hu⟩; exact (ne_of_gt (hgnl u hu)) (hld u hu)

/-- Symmetrizable $Dq$-orthonormal eigenframe condition on $\mathcal{U}$: $Dq(u)$ and $Df(u)$ are
symmetric and $\langle r_j(u), Dq(u) r_k(u) \rangle_{\mathbb{R}} = \delta_{jk}$. -/
def HasDqOrthonormalEigenframe : Prop :=
  ∀ u ∈ L.domain,
    (∀ v w, ⟪fderiv ℝ L.conserved u v, w⟫_ℝ = ⟪v, fderiv ℝ L.conserved u w⟫_ℝ) ∧
    (∀ v w, ⟪fderiv ℝ L.flux u v, w⟫_ℝ = ⟪v, fderiv ℝ L.flux u w⟫_ℝ) ∧
    (∀ j k : Fin N,
      ⟪L.eigenvec j u, fderiv ℝ L.conserved u (L.eigenvec k u)⟫_ℝ = if j = k then 1 else 0)

/-- Under a $Dq$-orthonormal eigenframe and any factorization $B^\dagger B = Dq(u)$, the vectors
$B r_1(u), \dots, B r_N(u)$ are Euclidean-orthonormal. -/
theorem orthonormal_cholesky_eigenvec {L : ConservationLaw N}
    (hortho : L.HasDqOrthonormalEigenframe) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hB : B.adjoint ∘L B = fderiv ℝ L.conserved u) :
    Orthonormal ℝ (fun k : Fin N ↦ B (L.eigenvec k u)) := by
  rw [orthonormal_iff_ite]; intro j k
  calc ⟪B (L.eigenvec j u), B (L.eigenvec k u)⟫_ℝ
      = ⟪L.eigenvec j u, (B.adjoint ∘L B) (L.eigenvec k u)⟫_ℝ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪L.eigenvec j u, fderiv ℝ L.conserved u (L.eigenvec k u)⟫_ℝ := by rw [hB]
    _ = if j = k then 1 else 0 := (hortho u hu).2.2 j k

/-- Rankine–Hugoniot jump condition $f(u_R) - f(u_L) = \sigma (q(u_R) - q(u_L))$. -/
def HasRankineHugoniot (uL uR : EuclideanSpace ℝ (Fin N)) (σ : ℝ) : Prop :=
  uL ∈ L.domain ∧ uR ∈ L.domain ∧ L.flux uR - L.flux uL = σ • (L.conserved uR - L.conserved uL)

/-- Symmetry of the Rankine–Hugoniot jump equation under swapping $u_L$ and $u_R$. -/
theorem HasRankineHugoniot.symm {L : ConservationLaw N} {uL uR : EuclideanSpace ℝ (Fin N)} {σ : ℝ}
    (h : L.HasRankineHugoniot uL uR σ) : L.HasRankineHugoniot uR uL σ :=
  ⟨h.2.1, h.1, by rw [← neg_sub (L.flux uR), h.2.2, ← smul_neg, neg_sub]⟩

/-- Averaged flux Jacobian $\langle Df \rangle$ along the segment $[u_L, u_R]$. -/
noncomputable def avgJacobianFlux (uL uR : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), fderiv ℝ L.flux ((2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL))

theorem avgJacobianFlux_def (uL uR : EuclideanSpace ℝ (Fin N)) :
    L.avgJacobianFlux uL uR = ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
      fderiv ℝ L.flux ((2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL)) := by rfl

/-- Averaged conserved-quantity Jacobian
$\langle Dq \rangle = \int_{-1/2}^{1/2} Dq(\bar{u} + \eta [u])\,d\eta$. -/
noncomputable def avgJacobianConserved (uL uR : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ), fderiv ℝ L.conserved ((2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL))

theorem avgJacobianConserved_def (uL uR : EuclideanSpace ℝ (Fin N)) :
    L.avgJacobianConserved uL uR = ∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
      fderiv ℝ L.conserved ((2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL)) := by rfl

private lemma midpoint_line_mem_segment {uL uR : EuclideanSpace ℝ (Fin N)} {η : ℝ}
    (hη : η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ)) :
    (2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL) ∈ segment ℝ uL uR := by
  rw [uIcc_of_le (by norm_num : (-2⁻¹ : ℝ) ≤ 2⁻¹)] at hη
  exact ⟨2⁻¹ - η, 2⁻¹ + η, by linarith [hη.2], by linarith [hη.1], by ring, by module⟩

private lemma hasDerivAt_affine_ray (u r : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u + s • r) r ζ := by
  have hd : HasDerivAt (fun s : ℝ ↦ s • r) ((1 : ℝ) • r) ζ := (hasDerivAt_id ζ).smul_const r
  rw [one_smul] at hd; exact hd.const_add u

private lemma sub_eq_intervalIntegral_fderiv_apply
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffOn ℝ 2 g L.domain) {uL uR : EuclideanSpace ℝ (Fin N)}
    (hseg : segment ℝ uL uR ⊆ L.domain) :
    g uR - g uL =
      (∫ η in (-2⁻¹ : ℝ)..(2⁻¹ : ℝ),
        fderiv ℝ g ((2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL))) (uR - uL) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun η ↦ (2⁻¹ : ℝ) • (uL + uR) + η • (uR - uL)
  have hγ_mem : ∀ η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ), γ η ∈ L.domain :=
    fun η hη ↦ hseg (midpoint_line_mem_segment hη)
  have hfderiv_cont : ContinuousOn (fun η ↦ fderiv ℝ g (γ η)) (uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ)) :=
    (hg.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hγ_mem
  have hderiv : ∀ η ∈ uIcc (-2⁻¹ : ℝ) (2⁻¹ : ℝ),
      HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ η) (uR - uL)) η := fun η hη ↦
    (((hg (γ η) (hγ_mem η hη)).contDiffAt
      (L.isOpen_domain.mem_nhds (hγ_mem η hη))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt η
      (hasDerivAt_affine_ray ((2⁻¹ : ℝ) • (uL + uR)) (uR - uL) η)
  rw [ContinuousLinearMap.intervalIntegral_apply hfderiv_cont.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hfderiv_cont.clm_apply continuousOn_const).intervalIntegrable]
  have hR : γ (2⁻¹ : ℝ) = uR := by dsimp [γ]; module
  have hL : γ (-2⁻¹ : ℝ) = uL := by dsimp [γ]; module
  rw [hR, hL]

/-- Fundamental theorem of calculus identity
$f(u_R) - f(u_L) = \langle Df \rangle (u_R - u_L)$ when $[u_L, u_R] \subseteq \mathcal{U}$. -/
theorem flux_sub_eq_avgJacobianFlux {uL uR : EuclideanSpace ℝ (Fin N)}
    (hseg : segment ℝ uL uR ⊆ L.domain) :
    L.flux uR - L.flux uL = L.avgJacobianFlux uL uR (uR - uL) :=
  L.sub_eq_intervalIntegral_fderiv_apply L.contDiffOn_flux hseg

/-- Fundamental theorem of calculus identity
$q(u_R) - q(u_L) = \langle Dq \rangle (u_R - u_L)$ when $[u_L, u_R] \subseteq \mathcal{U}$. -/
theorem conserved_sub_eq_avgJacobianConserved {uL uR : EuclideanSpace ℝ (Fin N)}
    (hseg : segment ℝ uL uR ⊆ L.domain) :
    L.conserved uR - L.conserved uL = L.avgJacobianConserved uL uR (uR - uL) :=
  L.sub_eq_intervalIntegral_fderiv_apply L.contDiffOn_conserved hseg

/-- Generalized eigenvalue characterization $\langle Df \rangle [u] = \sigma \langle Dq \rangle [u]$
of the Rankine–Hugoniot jump condition when $[u_L, u_R] \subseteq \mathcal{U}$. -/
theorem hasRankineHugoniot_iff_avgJacobian {uL uR : EuclideanSpace ℝ (Fin N)}
    (hseg : segment ℝ uL uR ⊆ L.domain) (σ : ℝ) :
    L.HasRankineHugoniot uL uR σ ↔
      L.avgJacobianFlux uL uR (uR - uL) = σ • L.avgJacobianConserved uL uR (uR - uL) := by
  rw [HasRankineHugoniot, L.flux_sub_eq_avgJacobianFlux hseg,
    L.conserved_sub_eq_avgJacobianConserved hseg]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨hseg (left_mem_segment ℝ uL uR), hseg (right_mem_segment ℝ uL uR), h⟩⟩

/-- Admissible Lax $k$-shock joining left state $u_L$ to right state $u_R$ with speed $\sigma$:
the jump satisfies Rankine–Hugoniot, $\lambda_k(u_R) < \sigma < \lambda_k(u_L)$,
$\lambda_j(u_L) < \sigma$ for $j < k$, and $\sigma < \lambda_j(u_R)$ for $k < j$. -/
def IsLaxShock (k : Fin N) (uL uR : EuclideanSpace ℝ (Fin N)) (σ : ℝ) : Prop :=
  L.HasRankineHugoniot uL uR σ ∧ L.eigenval k uR < σ ∧ σ < L.eigenval k uL ∧
    (∀ j : Fin N, j < k → L.eigenval j uL < σ) ∧ (∀ j : Fin N, k < j → σ < L.eigenval j uR)

/-- Every Lax $k$-shock connects distinct left and right states. -/
theorem IsLaxShock.ne {L : ConservationLaw N} {k : Fin N} {uL uR : EuclideanSpace ℝ (Fin N)}
    {σ : ℝ} (h : L.IsLaxShock k uL uR σ) : uL ≠ uR := by rintro rfl; exact lt_asymm h.2.1 h.2.2.1

/-- Forward Lax $k$-shock locus $\mathcal{S}_k(u_-)$ of admissible right shock states. -/
def laxShockLocus (k : Fin N) (uL : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {uR | ∃ σ : ℝ, L.IsLaxShock k uL uR σ}

@[simp] theorem mem_laxShockLocus_iff (k : Fin N) (uL uR : EuclideanSpace ℝ (Fin N)) :
    uR ∈ L.laxShockLocus k uL ↔ ∃ σ : ℝ, L.IsLaxShock k uL uR σ := Iff.rfl

/-- Backward Lax $k$-shock locus $\mathcal{S}_k^T(u_+)$ of admissible left shock states. -/
def backwardLaxShockLocus (k : Fin N) (uR : EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin N)) := {uL | uR ∈ L.laxShockLocus k uL}

@[simp] theorem mem_backwardLaxShockLocus_iff (k : Fin N) (uR uL : EuclideanSpace ℝ (Fin N)) :
    uL ∈ L.backwardLaxShockLocus k uR ↔ uR ∈ L.laxShockLocus k uL := Iff.rfl

/-- Extended Lax shock condition across distinct families $k < k'$ at $u_m \in \mathcal{U}$. -/
def HasExtendedLax : Prop :=
  ∀ (u_m : EuclideanSpace ℝ (Fin N)), u_m ∈ L.domain → ∀ (k k' : Fin N), k < k' →
    ∀ u_l u_r σ₁ σ₂, L.IsLaxShock k u_l u_m σ₁ → L.IsLaxShock k' u_m u_r σ₂ → σ₁ < σ₂

end ConservationLaw

/-- Family of parameterized simple wave curves $W_k(u_0, \zeta)$ and elementary centered wave
curves $E_k(u_-, \zeta)$ with propagation speed $\sigma_k(u_-, \zeta)$ associated to `L`. -/
structure WaveCurveFamily {N : ℕ} (L : ConservationLaw N) where
  /-- Parameter domain of the $k$-th simple wave curve starting at $u$. -/
  simpleDomain : Fin N → EuclideanSpace ℝ (Fin N) → Set ℝ
  /-- Openness of each simple-wave parameter interval. -/
  isOpen_simpleDomain : ∀ k, ∀ u ∈ L.domain, IsOpen (simpleDomain k u)
  /-- Order-connectedness of each simple-wave parameter domain. -/
  ordConnected_simpleDomain : ∀ k, ∀ u ∈ L.domain, (simpleDomain k u).OrdConnected
  /-- Inclusion of $0$ in each simple-wave parameter domain. -/
  zero_mem_simpleDomain : ∀ k, ∀ u ∈ L.domain, (0 : ℝ) ∈ simpleDomain k u
  /-- Simple wave curve $W_k(u_0, \zeta)$ integrating the $k$-th right eigenvector field. -/
  simpleCurve : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)
  /-- Invariance of $\mathcal{U}$ under each simple wave curve. -/
  simpleCurve_mem_domain : ∀ k, ∀ u ∈ L.domain, ∀ ζ ∈ simpleDomain k u, simpleCurve k u ζ ∈ L.domain
  /-- Initial condition $W_k(u, 0) = u$. -/
  simpleCurve_zero : ∀ k, ∀ u ∈ L.domain, simpleCurve k u 0 = u
  /-- Autonomous ODE $\frac{d}{d\zeta} W_k(u, \zeta) = r_k(W_k(u, \zeta))$. -/
  hasDerivAt_simpleCurve :
    ∀ k, ∀ u ∈ L.domain, ∀ ζ ∈ simpleDomain k u,
      HasDerivAt (simpleCurve k u) (L.eigenvec k (simpleCurve k u ζ)) ζ
  /-- Local flow group property $W_k(u, z_1 + z_2) = W_k(W_k(u, z_1), z_2)$. -/
  simpleCurve_add :
    ∀ k, ∀ u ∈ L.domain, ∀ z₁ ∈ simpleDomain k u, ∀ z₂ ∈ simpleDomain k (simpleCurve k u z₁),
      z₁ + z₂ ∈ simpleDomain k u → simpleCurve k u (z₁ + z₂) = simpleCurve k (simpleCurve k u z₁) z₂
  /-- Parameter domain of the $k$-th elementary centered wave curve starting at $u_-$. -/
  elemDomain : Fin N → EuclideanSpace ℝ (Fin N) → Set ℝ
  /-- Openness of each elementary-wave parameter domain. -/
  isOpen_elemDomain : ∀ k, ∀ u ∈ L.domain, IsOpen (elemDomain k u)
  /-- Order-connectedness of each elementary-wave parameter domain. -/
  ordConnected_elemDomain : ∀ k, ∀ u ∈ L.domain, (elemDomain k u).OrdConnected
  /-- Inclusion of $0$ in each elementary-wave parameter domain. -/
  zero_mem_elemDomain : ∀ k, ∀ u ∈ L.domain, (0 : ℝ) ∈ elemDomain k u
  /-- Inclusion of the non-negative simple-wave branch in the elementary-wave parameter domain. -/
  nonneg_simpleDomain_subset_elemDomain :
    ∀ k, ∀ u ∈ L.domain, simpleDomain k u ∩ Set.Ici 0 ⊆ elemDomain k u
  /-- Elementary centered wave curve $E_k(u_-, \zeta)$. -/
  elemCurve : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)
  /-- Shock or contact propagation speed $\sigma_k(u_-, \zeta)$ along $E_k(u_-, \zeta)$. -/
  shockSpeed : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ
  /-- Invariance of $\mathcal{U}$ under each elementary centered wave curve. -/
  elemCurve_mem_domain :
    ∀ k, ∀ u ∈ L.domain, ∀ ζ ∈ elemDomain k u, elemCurve k u ζ ∈ L.domain
  /-- Initial condition $E_k(u, 0) = u$. -/
  elemCurve_zero : ∀ k, ∀ u ∈ L.domain, elemCurve k u 0 = u
  /-- $C^2$ regularity of $E_k(u, \cdot)$ on its parameter domain. -/
  contDiffOn_elemCurve : ∀ k, ∀ u ∈ L.domain, ContDiffOn ℝ 2 (elemCurve k u) (elemDomain k u)
  /-- Unit tangency $\frac{d}{d\zeta} E_k(u, \zeta)\big|_{\zeta=0} = r_k(u)$ at the basepoint. -/
  hasDerivAt_elemCurve_zero : ∀ k, ∀ u ∈ L.domain, HasDerivAt (elemCurve k u) (L.eigenvec k u) 0
  /-- Coincidence $E_k(u, \zeta) = W_k(u, \zeta)$ for rarefactions $\zeta \ge 0$ on GNL fields. -/
  elemCurve_eq_simpleCurve_of_nonneg :
    ∀ k, L.IsGenuinelyNonlinear k → ∀ u ∈ L.domain, ∀ ζ ∈ simpleDomain k u,
      0 ≤ ζ → elemCurve k u ζ = simpleCurve k u ζ
  /-- Global coincidence of $E_k$ and $W_k$ with constant contact speed $\lambda_k(u)$ on LD
  fields. -/
  elemCurve_eq_simpleCurve_of_linearlyDegenerate :
    ∀ k, L.IsLinearlyDegenerate k → ∀ u ∈ L.domain,
      elemDomain k u = simpleDomain k u ∧
        ∀ ζ ∈ simpleDomain k u,
          elemCurve k u ζ = simpleCurve k u ζ ∧ shockSpeed k u ζ = L.eigenval k u
  /-- Admissible Lax $k$-shock along $\zeta < 0$ of $E_k$ on genuinely nonlinear fields. -/
  isLaxShock_elemCurve_of_neg :
    ∀ k, L.IsGenuinelyNonlinear k → ∀ u ∈ L.domain, ∀ ζ ∈ elemDomain k u,
      ζ < 0 → L.IsLaxShock k u (elemCurve k u ζ) (shockSpeed k u ζ)

namespace WaveCurveFamily

variable {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)

private lemma uIcc_zero_subset_simpleDomain {k : Fin N} {u : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) : uIcc 0 ζ ⊆ W.simpleDomain k u :=
  (W.ordConnected_simpleDomain k u hu).uIcc_subset (W.zero_mem_simpleDomain k u hu) hζ

/-- Integral representation $W_k(u, \zeta) = u + \int_0^\zeta r_k(W_k(u, s))\,ds$ of the $k$-th
simple wave curve. -/
theorem simpleCurve_eq_add_integral (k : Fin N) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    W.simpleCurve k u ζ = u + ∫ s in (0 : ℝ)..ζ, L.eigenvec k (W.simpleCurve k u s) := by
  have hsub : uIcc 0 ζ ⊆ W.simpleDomain k u := W.uIcc_zero_subset_simpleDomain hu hζ
  have hcontW : ContinuousOn (W.simpleCurve k u) (uIcc 0 ζ) :=
    fun s hs ↦ (W.hasDerivAt_simpleCurve k u hu s (hsub hs)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k u s)) (uIcc 0 ζ) :=
    (L.contDiffOn_eigenvec k).continuousOn.comp hcontW
      fun s hs ↦ W.simpleCurve_mem_domain k u hu s (hsub hs)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ W.hasDerivAt_simpleCurve k u hu s (hsub hs)) hcont.intervalIntegrable,
    W.simpleCurve_zero k u hu, add_sub_cancel]

/-- Derivative of the $k$-th characteristic speed along the $k$-th simple wave curve equals
$r_k \cdot \nabla \lambda_k$. -/
theorem hasDerivAt_eigenval_simpleCurve (k : Fin N) {u : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    HasDerivAt (fun s ↦ L.eigenval k (W.simpleCurve k u s))
      (L.charNonlinearity k (W.simpleCurve k u ζ)) ζ :=
  (L.differentiableAt_eigenval k
    (W.simpleCurve_mem_domain k u hu ζ hζ)).hasFDerivAt.comp_hasDerivAt
      ζ (W.hasDerivAt_simpleCurve k u hu ζ hζ)

/-- On a genuinely nonlinear field, $\lambda_k(W_k(u, \zeta))$ is strictly increasing on
`W.simpleDomain k u`. -/
theorem strictMonoOn_eigenval_simpleCurve {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) :
    StrictMonoOn (fun ζ ↦ L.eigenval k (W.simpleCurve k u ζ)) (W.simpleDomain k u) := by
  refine strictMonoOn_of_deriv_pos (W.ordConnected_simpleDomain k u hu).convex
    (fun ζ hζ ↦ (W.hasDerivAt_eigenval_simpleCurve k hu hζ).continuousAt.continuousWithinAt) ?_
  intro ζ hζ
  have hζ' : ζ ∈ W.simpleDomain k u := interior_subset hζ
  rw [(W.hasDerivAt_eigenval_simpleCurve k hu hζ').deriv]
  exact hgnl _ (W.simpleCurve_mem_domain k u hu ζ hζ')

/-- On a genuinely nonlinear field, rarefaction parameters $\zeta > 0$ correspond to
$\lambda_k(u) < \lambda_k(W_k(u, \zeta))$. -/
theorem pos_iff_eigenval_lt_eigenval_simpleCurve {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    0 < ζ ↔ L.eigenval k u < L.eigenval k (W.simpleCurve k u ζ) := by
  simpa [W.simpleCurve_zero k u hu] using
    ((W.strictMonoOn_eigenval_simpleCurve hgnl hu).lt_iff_lt
      (W.zero_mem_simpleDomain k u hu) hζ).symm

/-- On a genuinely nonlinear field, compression parameters $\zeta < 0$ correspond to
$\lambda_k(W_k(u, \zeta)) < \lambda_k(u)$. -/
theorem neg_iff_eigenval_simpleCurve_lt_eigenval {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    ζ < 0 ↔ L.eigenval k (W.simpleCurve k u ζ) < L.eigenval k u := by
  simpa [W.simpleCurve_zero k u hu] using
    ((W.strictMonoOn_eigenval_simpleCurve hgnl hu).lt_iff_lt
      hζ (W.zero_mem_simpleDomain k u hu)).symm

/-- On a genuinely nonlinear field, $\zeta = 0$ iff $\lambda_k(W_k(u, \zeta)) = \lambda_k(u)$. -/
theorem eq_zero_iff_eigenval_simpleCurve_eq_eigenval {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    ζ = 0 ↔ L.eigenval k (W.simpleCurve k u ζ) = L.eigenval k u := by
  simpa [W.simpleCurve_zero k u hu] using
    ((W.strictMonoOn_eigenval_simpleCurve hgnl hu).injOn.eq_iff
      hζ (W.zero_mem_simpleDomain k u hu)).symm

/-- On a linearly degenerate field, $\lambda_k$ is constant along every $k$-simple wave curve. -/
theorem eigenval_simpleCurve_eq_of_isLinearlyDegenerate {k : Fin N}
    (hld : L.IsLinearlyDegenerate k) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    L.eigenval k (W.simpleCurve k u ζ) = L.eigenval k u := by
  have hsub : uIcc 0 ζ ⊆ W.simpleDomain k u := W.uIcc_zero_subset_simpleDomain hu hζ
  have hderiv : ∀ s ∈ uIcc 0 ζ,
      HasDerivAt (fun τ ↦ L.eigenval k (W.simpleCurve k u τ)) 0 s := fun s hs ↦ by
    have hd := W.hasDerivAt_eigenval_simpleCurve k hu (hsub hs)
    rwa [hld _ (W.simpleCurve_mem_domain k u hu s (hsub hs))] at hd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero, W.simpleCurve_zero k u hu] at hint
  exact sub_eq_zero.mp hint.symm

/-- On a linearly degenerate field, every state along the $k$-simple wave curve satisfies the
Rankine–Hugoniot jump condition with contact speed $\lambda_k(u)$. -/
theorem hasRankineHugoniot_simpleCurve_of_isLinearlyDegenerate {k : Fin N}
    (hld : L.IsLinearlyDegenerate k) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {ζ : ℝ} (hζ : ζ ∈ W.simpleDomain k u) :
    L.HasRankineHugoniot u (W.simpleCurve k u ζ) (L.eigenval k u) := by
  refine ⟨hu, W.simpleCurve_mem_domain k u hu ζ hζ, ?_⟩
  have hsub : uIcc 0 ζ ⊆ W.simpleDomain k u := W.uIcc_zero_subset_simpleDomain hu hζ
  have hderiv : ∀ s ∈ uIcc 0 ζ,
      HasDerivAt (fun τ ↦ L.flux (W.simpleCurve k u τ) -
        L.eigenval k u • L.conserved (W.simpleCurve k u τ)) 0 s := by
    intro s hs
    have hs' : s ∈ W.simpleDomain k u := hsub hs
    have hv : W.simpleCurve k u s ∈ L.domain := W.simpleCurve_mem_domain k u hu s hs'
    have hdf := (L.differentiableAt_flux hv).hasFDerivAt.comp_hasDerivAt s
      (W.hasDerivAt_simpleCurve k u hu s hs')
    have hdq := (L.differentiableAt_conserved hv).hasFDerivAt.comp_hasDerivAt s
      (W.hasDerivAt_simpleCurve k u hu s hs')
    have hzero : fderiv ℝ L.flux (W.simpleCurve k u s) (L.eigenvec k (W.simpleCurve k u s)) -
        L.eigenval k u •
          fderiv ℝ L.conserved (W.simpleCurve k u s) (L.eigenvec k (W.simpleCurve k u s)) = 0 := by
      rw [L.generalized_eigenvalue k _ hv,
        W.eigenval_simpleCurve_eq_of_isLinearlyDegenerate hld hu hs', sub_self]
    exact hzero ▸ hdf.sub (hdq.const_smul (L.eigenval k u))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero, W.simpleCurve_zero k u hu] at hint
  rw [sub_eq_sub_iff_sub_eq_sub.mp (sub_eq_zero.mp hint.symm), ← smul_sub]

/-- Classical $C^1$ simple-wave PDE identity: if $\zeta(t, x)$ satisfies the scalar transport
equation $\zeta_t + \lambda_k(W_k(u_0, \zeta(t, x))) \zeta_x = 0$, then
$u(t, x) := W_k(u_0, \zeta(t, x))$ satisfies $q(u)_t + f(u)_x = 0$ pointwise. -/
theorem simpleWave_conservation_eq_zero (k : Fin N) {u₀ : EuclideanSpace ℝ (Fin N)}
    (hu₀ : u₀ ∈ L.domain) {ζ : ℝ → ℝ → ℝ} {t x ζ_t ζ_x : ℝ}
    (hζ : ζ t x ∈ W.simpleDomain k u₀)
    (hζt : HasDerivAt (fun τ ↦ ζ τ x) ζ_t t)
    (hζx : HasDerivAt (fun ξ ↦ ζ t ξ) ζ_x x)
    (htransport : ζ_t + L.eigenval k (W.simpleCurve k u₀ (ζ t x)) * ζ_x = 0) :
    ∃ q_t f_x : EuclideanSpace ℝ (Fin N),
      HasDerivAt (fun τ ↦ L.conserved (W.simpleCurve k u₀ (ζ τ x))) q_t t ∧
      HasDerivAt (fun ξ ↦ L.flux (W.simpleCurve k u₀ (ζ t ξ))) f_x x ∧
      q_t + f_x = 0 := by
  have hU : W.simpleCurve k u₀ (ζ t x) ∈ L.domain := W.simpleCurve_mem_domain k u₀ hu₀ (ζ t x) hζ
  have hc := (L.differentiableAt_conserved hU).hasFDerivAt.comp_hasDerivAt t
    ((W.hasDerivAt_simpleCurve k u₀ hu₀ (ζ t x) hζ).scomp t hζt)
  rw [map_smul] at hc
  have hdf := (L.differentiableAt_flux hU).hasFDerivAt.comp_hasDerivAt x
    ((W.hasDerivAt_simpleCurve k u₀ hu₀ (ζ t x) hζ).scomp x hζx)
  rw [map_smul, L.generalized_eigenvalue k _ hU, smul_smul, mul_comm] at hdf
  exact ⟨_, _, hc, hdf, by rw [← add_smul, htransport, zero_smul]⟩

end WaveCurveFamily

/-- Linear strictly hyperbolic conservation law $u_t + (M u)_x = 0$ on $\mathbb{R}^N$ associated to
a matrix $M$ with strictly increasing eigenvalues $\mu_1 < \dots < \mu_N$ and right eigenvectors
$r_1, \dots, r_N$. -/
noncomputable def linearConservationLaw {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N))
    (hμ : StrictMono μ) (hr_ne : ∀ k, r k ≠ 0)
    (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) : ConservationLaw N where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  conserved := id
  flux := M.toEuclideanLin.toContinuousLinearMap
  contDiffOn_conserved := contDiff_id.contDiffOn
  contDiffOn_flux := M.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffOn
  det_fderiv_conserved_ne_zero := fun _ _ ↦ by
    rw [fderiv_id]
    exact (LinearMap.det_id (A := ℝ) (M := EuclideanSpace ℝ (Fin N))).trans_ne one_ne_zero
  eigenval := fun k _ ↦ μ k
  eigenvec := fun k _ ↦ r k
  contDiffOn_eigenval := fun _ ↦ contDiff_const.contDiffOn
  contDiffOn_eigenvec := fun _ ↦ contDiff_const.contDiffOn
  eigenvec_ne_zero := fun k _ _ ↦ hr_ne k
  generalized_eigenvalue := fun k _ _ ↦ by rw [ContinuousLinearMap.fderiv, fderiv_id]; exact heig k
  strictly_hyperbolic := fun _ _ ↦ hμ

theorem linearConservationLaw_domain {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    (linearConservationLaw M μ r hμ hr_ne heig).domain = Set.univ := by
  rw [linearConservationLaw]

theorem linearConservationLaw_conserved {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    (linearConservationLaw M μ r hμ hr_ne heig).conserved = id := by
  rw [linearConservationLaw]

theorem linearConservationLaw_flux {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    (linearConservationLaw M μ r hμ hr_ne heig).flux =
      M.toEuclideanLin.toContinuousLinearMap := by
  rw [linearConservationLaw]

/-- Every characteristic field of `linearConservationLaw` is linearly degenerate. -/
theorem isLinearlyDegenerate_linearConservationLaw {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) (k : Fin N) :
    (linearConservationLaw M μ r hμ hr_ne heig).IsLinearlyDegenerate k :=
  fun _ _ ↦ by simp [ConservationLaw.charNonlinearity, linearConservationLaw]

/-- `linearConservationLaw` has pure (linearly degenerate) field types. -/
theorem hasPureFieldTypes_linearConservationLaw {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    (linearConservationLaw M μ r hμ hr_ne heig).HasPureFieldTypes :=
  fun k ↦ Or.inr (isLinearlyDegenerate_linearConservationLaw M μ r hμ hr_ne heig k)

/-- Global affine wave curve family $W_k(u, \zeta) = E_k(u, \zeta) = u + \zeta r_k$ with constant
contact speed $\mu_k$ for `linearConservationLaw`. -/
noncomputable def linearWaveCurveFamily {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) :
    WaveCurveFamily (linearConservationLaw M μ r hμ hr_ne heig) where
  simpleDomain := fun _ _ ↦ Set.univ
  isOpen_simpleDomain := fun _ _ _ ↦ isOpen_univ
  ordConnected_simpleDomain := fun _ _ _ ↦ ordConnected_univ
  zero_mem_simpleDomain := fun _ _ _ ↦ mem_univ 0
  simpleCurve := fun k u ζ ↦ u + ζ • r k
  simpleCurve_mem_domain := fun _ _ _ _ _ ↦ mem_univ _
  simpleCurve_zero := fun _ u _ ↦ by simp
  hasDerivAt_simpleCurve := fun k u _ ζ _ ↦ ConservationLaw.hasDerivAt_affine_ray u (r k) ζ
  simpleCurve_add := fun _ _ _ _ _ _ _ _ ↦ by rw [add_smul, add_assoc]
  elemDomain := fun _ _ ↦ Set.univ
  isOpen_elemDomain := fun _ _ _ ↦ isOpen_univ
  ordConnected_elemDomain := fun _ _ _ ↦ ordConnected_univ
  zero_mem_elemDomain := fun _ _ _ ↦ mem_univ 0
  nonneg_simpleDomain_subset_elemDomain := fun _ _ _ _ _ ↦ mem_univ _
  elemCurve := fun k u ζ ↦ u + ζ • r k
  shockSpeed := fun k _ _ ↦ μ k
  elemCurve_mem_domain := fun _ _ _ _ _ ↦ mem_univ _
  elemCurve_zero := fun _ u _ ↦ by simp
  contDiffOn_elemCurve := fun _ _ _ ↦
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  hasDerivAt_elemCurve_zero := fun k u _ ↦ ConservationLaw.hasDerivAt_affine_ray u (r k) 0
  elemCurve_eq_simpleCurve_of_nonneg := fun _ _ _ _ _ _ _ ↦ rfl
  elemCurve_eq_simpleCurve_of_linearlyDegenerate := fun _ _ _ _ ↦ ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  isLaxShock_elemCurve_of_neg := fun k hgnl ↦
    False.elim <|
      (linearConservationLaw M μ r hμ hr_ne heig).not_isGenuinelyNonlinear_and_isLinearlyDegenerate
        ⟨0, mem_univ 0⟩ k
        ⟨hgnl, isLinearlyDegenerate_linearConservationLaw M μ r hμ hr_ne heig k⟩

@[simp] theorem linearWaveCurveFamily_simpleDomain {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) :
    (linearWaveCurveFamily M μ r hμ hr_ne heig).simpleDomain k u = Set.univ := by
  rw [linearWaveCurveFamily]

@[simp] theorem linearWaveCurveFamily_simpleCurve {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    (linearWaveCurveFamily M μ r hμ hr_ne heig).simpleCurve k u ζ = u + ζ • r k := by
  rw [linearWaveCurveFamily]

@[simp] theorem linearWaveCurveFamily_elemDomain {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) :
    (linearWaveCurveFamily M μ r hμ hr_ne heig).elemDomain k u = Set.univ := by
  rw [linearWaveCurveFamily]

@[simp] theorem linearWaveCurveFamily_elemCurve {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (μ : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin N)) (hμ : StrictMono μ)
    (hr_ne : ∀ k, r k ≠ 0) (heig : ∀ k, M.toEuclideanLin (r k) = μ k • r k) (k : Fin N)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    (linearWaveCurveFamily M μ r hμ hr_ne heig).elemCurve k u ζ = u + ζ • r k := by
  rw [linearWaveCurveFamily]

/-- Diagonal strictly hyperbolic linear system $u_t + \mathrm{diag}(\mu) u_x = 0$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def diagonalConservationLaw {N : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ) :
    ConservationLaw N :=
  linearConservationLaw (Matrix.diagonal μ) μ (fun k ↦ EuclideanSpace.single k 1) hμ
    (fun k h ↦ by have hk := congr_fun (congr_arg WithLp.ofLp h) k; simp at hk)
    (fun k ↦ by
      ext i
      by_cases hik : i = k <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hik])

theorem diagonalConservationLaw_domain {N : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ) :
    (diagonalConservationLaw μ hμ).domain = Set.univ := by
  rw [diagonalConservationLaw, linearConservationLaw]

theorem diagonalConservationLaw_conserved {N : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ) :
    (diagonalConservationLaw μ hμ).conserved = id := by
  rw [diagonalConservationLaw, linearConservationLaw]

theorem diagonalConservationLaw_flux {N : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ) :
    (diagonalConservationLaw μ hμ).flux =
      (Matrix.diagonal μ).toEuclideanLin.toContinuousLinearMap := by
  rw [diagonalConservationLaw, linearConservationLaw]

/-- `diagonalConservationLaw` carries a symmetric $Dq$-orthonormal standard basis eigenframe. -/
theorem hasDqOrthonormalEigenframe_diagonalConservationLaw {N : ℕ} (μ : Fin N → ℝ)
    (hμ : StrictMono μ) :
    (diagonalConservationLaw μ hμ).HasDqOrthonormalEigenframe := by
  intro u _
  refine ⟨fun v w ↦ by simp [diagonalConservationLaw, linearConservationLaw, fderiv_id],
    fun v w ↦ ?_, fun j k ↦ ?_⟩
  · change ⟪fderiv ℝ (⇑((Matrix.diagonal μ).toEuclideanLin.toContinuousLinearMap)) u v, w⟫_ℝ =
      ⟪v, fderiv ℝ (⇑((Matrix.diagonal μ).toEuclideanLin.toContinuousLinearMap)) u w⟫_ℝ
    rw [ContinuousLinearMap.fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [diagonalConservationLaw, linearConservationLaw, fderiv_id,
      ContinuousLinearMap.id_apply]
    exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single j k

end Papers.arxiv_2411_09086
