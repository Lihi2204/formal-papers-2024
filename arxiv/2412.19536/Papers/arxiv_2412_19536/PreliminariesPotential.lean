module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19536.Preliminaries
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Potential Vector Fields, Poincaré Lemma, CR Systems, and Matrix Invariants

This module develops weighted potential vector field systems, the Poincaré scalar potential
theorem on simply connected, star-convex, and locally convex open domains, Riesz and $(R)$
monogenic systems, integer powers of reduced quaternions, cylindrically layered and
$\alpha$-axial-hyperbolic media, level functions, regular level surfaces, implicit level
parametrizations, symmetric characteristic equations, first integrals, critical and degenerate
Jacobian points, planar holomorphic invariants, harmonic Hessian spectral constraints, and
$3 \times 3$ principal scalar invariants (`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex`
Sections 2.1–2.2, lines 305–586), under standard Lean axioms.

## Main declarations

* `IsWeightedPotentialFieldOn`, `IsContinuityPotentialOn`, `IsExpandedContinuityPotentialOn`,
  `IsWeightedCRTripleOn`: weighted potential systems and generalized Cauchy–Riemann systems.
* `exists_potential_of_symm_jacobian`, `exists_potential_of_curl3_eq_zero`,
  `exists_local_potential_of_curl3_eq_zero`,
  `isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_simplyConnected`,
  `isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_starConvex`: Poincaré scalar
  potentials on simply connected, star-convex, and locally convex open domains.
* `IsRieszFieldOn`, `IsMonogenicTripleOn`, `laplacian_coord_eq_zero_of_isMonogenicTripleOn`,
  `reducedQuatPowTriple`, `reducedQuat_zpow_imK`, `not_isMonogenicTripleOn_reducedQuatSq`:
  monogenic triples and reduced quaternionic integer powers.
* `cylDensity`, `IsCylLayeredPotentialFieldOn`, `IsAxialHyperbolicPotentialOn`,
  `IsAxialCRTripleOn`, `IsAxialHyperbolicHarmonicPotential`, `IsMeridionalPotentialOn`,
  `IsTransversePotentialOn`: cylindrically layered media and axial-hyperbolic potentials.
* `equipotentialSurface`, `levelFunction`, `levelFunction_def`, `IsRegularLevelSurfaceOn`,
  `exists_levelSurface_x0_implicit`, `IsCharacteristicOrthogonalOn`,
  `characteristic_symmetricForm_of_hasDerivAt`, `characteristic_symmetricForm_iff_smul`,
  `IsFirstIntegralOn`, `orthogonal_along_equipotential_curve`, `IsCriticalPointOn`,
  `criticalSetOn`, `IsDegenerateCriticalPointOn`, `IsNondegenerateCriticalPointOn`,
  `IsNondegenerateJacobianPointOn`, `planarHolomorphicField`,
  `planarHolomorphicField_invariants`, `planarHolomorphicPotential_nondegenerate`,
  `planarHolomorphicPotential_degenerate_critical_witness`,
  `not_planarHolomorphicPotential_always_nonMorse`, `hessianMatrix_trace_eq_laplacian`,
  `harmonic_hessian_trace_zero_and_eigenvalues`, `invariantI`, `invariantII`, `invariantIII`,
  `charpoly_fin_three_eq_invariants`, `invariants_eq_vieta_eigenvalues`,
  `isTransversePotentialOn_witness`, `isNondegenerateCritical_and_jacobianPointOn_witness`.
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Gradient Manifold Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coordCLM {n : ℕ} (i : Fin n) : SpaceN n →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ### 1. Weighted Potential Systems, Continuity Equations, and Generalized CR Systems -/

/-- Weighted potential vector field system $\mathrm{div}(\phi \vec{V}) = 0$,
$\mathrm{curl}\,\vec{V} = 0$ on $\Omega$. -/
@[expose] def IsWeightedPotentialFieldOn (ϕ : Vec3 → ℝ) (V : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, div3 (fun y ↦ ϕ y • V y) x = 0 ∧ curl3 V x = 0

/-- Continuity equation $\mathrm{div}(\phi \nabla h) = 0$ on $\Omega \subset \mathbb{R}^3$. -/
@[expose] def IsContinuityPotentialOn (ϕ h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, div3 (fun y ↦ ϕ y • gradient h y) x = 0

/-- Expanded continuity equation $\phi \Delta h + \nabla \phi \cdot \nabla h = 0$ on $\Omega$. -/
@[expose] def IsExpandedContinuityPotentialOn (ϕ h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, ϕ x * (Laplacian.laplacian h) x + partialDeriv 0 ϕ x * partialDeriv 0 h x +
    partialDeriv 1 ϕ x * partialDeriv 1 h x + partialDeriv 2 ϕ x * partialDeriv 2 h x = 0

/-- Generalized non-Euclidean Cauchy–Riemann system for $u = (u_0, u_1, u_2)$ with weight $\phi$. -/
@[expose] def IsWeightedCRTripleOn (ϕ : Vec3 → ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    ϕ x * (partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
        partialDeriv 2 (fun y ↦ u y 2) x) +
      (partialDeriv 0 ϕ x * u x 0 - partialDeriv 1 ϕ x * u x 1 -
        partialDeriv 2 ϕ x * u x 2) = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x

/-- For a $C^2$ potential $h$ on open $\Omega$, $\nabla h$ solves the weighted potential system iff
$h$ solves the continuity equation. -/
theorem isWeightedPotentialFieldOn_gradient_iff {ϕ h : Vec3 → ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 2 h Ω) :
    IsWeightedPotentialFieldOn ϕ (gradient h) Ω ↔ IsContinuityPotentialOn ϕ h Ω :=
  ⟨fun H x hx ↦ (H x hx).1,
    fun H x hx ↦ ⟨H x hx, curl3_gradient_eq_zero (hh.contDiffAt (hΩ.mem_nhds hx))⟩⟩

/-- Equivalence of the divergence form and expanded form of the continuity equation. -/
theorem isContinuityPotentialOn_iff_expanded {ϕ h : Vec3 → ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hϕ : ContDiffOn ℝ 1 ϕ Ω) (hh : ContDiffOn ℝ 2 h Ω) :
    IsContinuityPotentialOn ϕ h Ω ↔ IsExpandedContinuityPotentialOn ϕ h Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hϕx := (hϕ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hhx := hh.contDiffAt (hΩ.mem_nhds hx)
  have hgrad_diff : DifferentiableAt ℝ (gradient h) x :=
    (InnerProductSpace.toDual ℝ Vec3).symm.differentiableAt.comp x
      ((hhx.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  rw [div3_smul hϕx hgrad_diff, div3_gradient_eq_laplacian hhx]; simp

/-- Equivalence between the weighted potential system for $\vec{V}$ and the generalized
Cauchy–Riemann system for $u = (V_0, -V_1, -V_2)$ on open $\Omega$. -/
theorem isWeightedPotentialFieldOn_iff_isWeightedCRTripleOn_conjField3
    {ϕ : Vec3 → ℝ} {V : Vec3 → Vec3} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hϕ : ContDiffOn ℝ 1 ϕ Ω) (hV : ContDiffOn ℝ 1 V Ω) :
    IsWeightedPotentialFieldOn ϕ V Ω ↔ IsWeightedCRTripleOn ϕ (conjField3 V) Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hϕx := (hϕ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hVx := (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  rw [div3_smul hϕx hVx, curl3_eq_zero_iff, div3_def]
  simp only [conjField3_apply_zero, conjField3_apply_one, conjField3_apply_two, partialDeriv_neg]
  constructor <;>
    (rintro ⟨hdiv, h01, h02, h12⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-! ### 2. Poincaré Scalar Potential Existence on Simply Connected and Local Domains -/

private def toOneFormCLM (n : ℕ) : (SpaceN n →L[ℝ] ℝ) →L[ℝ] (SpaceN n [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (SpaceN n) ℝ (0 : Fin 1) f
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun f ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa using f.le_opNorm (v 0))

private theorem spaceN_eq_sum_single {n : ℕ} (u : SpaceN n) :
    u = ∑ i : Fin n, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

private theorem fderiv_inner_vec_eq_sum {n : ℕ} {V : SpaceN n → SpaceN n} {x : SpaceN n}
    (hVx : DifferentiableAt ℝ V x) (w u : SpaceN n) :
    fderiv ℝ (fun y ↦ ⟪V y, w⟫) x u =
      ∑ i : Fin n, ∑ j : Fin n, u i * w j * partialDeriv i (fun y ↦ V y j) x := by
  have hVj : ∀ j : Fin n, DifferentiableAt ℝ (fun y ↦ V y j) x := fun j ↦
    (coordCLM j).differentiableAt.comp x hVx
  have hfun : (fun y ↦ ⟪V y, w⟫) = fun y ↦ ∑ j : Fin n, w j * V y j := by
    funext y; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hfun, fderiv_fun_sum (fun j _ ↦ (hVj j).const_mul (w j))]
  simp only [FunLike.coe_sum, Finset.sum_apply, fderiv_const_mul (hVj _), FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have hcoord : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ V y j) x u = ∑ i : Fin n, u i * partialDeriv i (fun y ↦ V y j) x := by
    intro j
    conv_lhs => rw [spaceN_eq_sum_single u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, partialDeriv_def]
  simp_rw [hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Poincaré lemma for potential vector fields on simply connected open domains in
$\mathbb{R}^n$: any $C^1$ field $\vec{V}$ with symmetric Jacobian matrix admits a $C^2$ scalar
potential $h$ satisfying $\nabla h = \vec{V}$ on $\Lambda$. -/
theorem exists_potential_of_symm_jacobian {n : ℕ} {V : SpaceN n → SpaceN n}
    {Λ : Set (SpaceN n)} (hΛ : IsOpen Λ) (hsc : IsSimplyConnected Λ)
    (hV : ContDiffOn ℝ 1 V Λ)
    (hsymm : ∀ x ∈ Λ, ∀ i j : Fin n,
      partialDeriv i (fun y ↦ V y j) x = partialDeriv j (fun y ↦ V y i) x) :
    ∃ h : SpaceN n → ℝ, ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, gradient h x = V x := by
  classical
  let L : SpaceN n →L[ℝ] (SpaceN n [⋀^Fin 1]→L[ℝ] ℝ) := (toOneFormCLM n).comp (innerSL ℝ)
  let ω : TauCeti.RoughForm 𝓘(ℝ, SpaceN n) (SpaceN n) ℝ 1 := fun x ↦ L (V x)
  have hω_cd : ContDiffOn ℝ 1 (fun x ↦ L (V x)) Λ := L.contDiff.comp_contDiffOn hV
  have hω_at : ∀ y ∈ Λ,
      ContMDiffAt 𝓘(ℝ, SpaceN n)
        (𝓘(ℝ, SpaceN n).prod 𝓘(ℝ, SpaceN n [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun z ↦ Bundle.TotalSpace.mk' (SpaceN n [⋀^Fin 1]→L[ℝ] ℝ) z (ω z)) y := by
    intro y hy
    refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
    rw [TauCeti.RoughForm.inChartAt_modelSpace]
    exact (hω_cd.contDiffAt (hΛ.mem_nhds hy)).contDiffWithinAt
  have hω_closed : ∀ x ∈ Λ, extDeriv ω x = 0 := by
    intro x hx
    have hVx : DifferentiableAt ℝ V x :=
      (hV.contDiffAt (hΛ.mem_nhds hx)).differentiableAt one_ne_zero
    have hωx : DifferentiableAt ℝ (fun y ↦ L (V y)) x := L.differentiableAt.comp x hVx
    ext v
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt hωx (v 0) (v 1)]
    have hform : ∀ (w y : SpaceN n), (L (V y)) (fun _ ↦ w) = ⟪V y, w⟫ := fun _ _ ↦ rfl
    simp only [hform, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    rw [fderiv_inner_vec_eq_sum hVx (v 1) (v 0), fderiv_inner_vec_eq_sum hVx (v 0) (v 1)]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        v 1 i * v 0 j * partialDeriv i (fun y ↦ V y j) x) =
        ∑ i : Fin n, ∑ j : Fin n, v 0 i * v 1 j * partialDeriv i (fun y ↦ V y j) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm x hx j i]; ring
    rw [hsum, sub_self]
  let U : TopologicalSpace.Opens (SpaceN n) := ⟨Λ, hΛ⟩
  have : SimplyConnectedSpace U := hsc.simplyConnectedSpace
  let φ : TauCeti.RoughForm 𝓘(ℝ, SpaceN n) U ℝ 1 :=
    TauCeti.mpullback 𝓘(ℝ, SpaceN n) 𝓘(ℝ, SpaceN n) (Subtype.val : U → SpaceN n) ω
  have hφ : TauCeti.IsSmoothForm 𝓘(ℝ, SpaceN n) (1 : ℕ∞) φ := by
    rw [TauCeti.isSmoothForm_def]
    intro x
    exact (hω_at x.1 x.2).mpullback_form
      (contMDiff_subtype_val (I := 𝓘(ℝ, SpaceN n)) (n := (2 : ℕ∞)) (U := U)).contMDiffAt
      (le_refl (2 : WithTop ℕ∞))
  have hclosed : TauCeti.mextDeriv φ = 0 := by
    funext x
    rw [← TauCeti.mpullback_mextDeriv_at
      (contMDiff_subtype_val (I := 𝓘(ℝ, SpaceN n)) (n := (2 : ℕ∞)) (U := U)).contMDiffAt
      (hω_at x.1 x.2)]
    refine TauCeti.mpullback_apply_eq_zero ?_
    rw [TauCeti.mextDeriv_eq_extDeriv]
    exact hω_closed x.1 x.2
  obtain ⟨ψ, hψ, hdψ⟩ := TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace
    (I := 𝓘(ℝ, SpaceN n)) (M := U) (F := ℝ) (r := 1) le_rfl hφ hclosed
  let g : U → ℝ := fun y ↦ ψ y 0
  have hψ_eq : ψ = TauCeti.RoughForm.ofFunction 𝓘(ℝ, SpaceN n) g :=
    TauCeti.RoughForm.eq_ofFunction ψ
  have hg_cd : ContMDiff 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) (1 : ℕ∞) g :=
    TauCeti.isSmoothForm_ofFunction_iff.mp (hψ_eq ▸ hψ)
  let h : SpaceN n → ℝ := fun y ↦ if hy : y ∈ Λ then g ⟨y, hy⟩ else 0
  have hhas : ∀ x ∈ Λ, HasFDerivAt h (innerSL ℝ (V x)) x := by
    intro x hx
    let xU : U := ⟨x, hx⟩
    have hsub_eq : (fun y : U ↦ h y) = g := by
      classical exact funext fun y ↦ dite_eq_left y.2
    have hh_md : ContMDiffAt 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) (1 : ℕ∞) h x := by
      rw [← contMDiffAt_subtype_iff (U := U) (x := xU), hsub_eq]
      exact hg_cd xU
    have hh_diff : DifferentiableAt ℝ h x :=
      (contMDiffAt_iff_contDiffAt.mp hh_md).differentiableAt one_ne_zero
    have heq : fderiv ℝ h x = innerSL ℝ (V x) := by
      ext v
      have hcomp : mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) (h ∘ (Subtype.val : U → SpaceN n)) xU =
          (mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) h x).comp
            (mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, SpaceN n) (Subtype.val : U → SpaceN n) xU) :=
        mfderiv_comp xU (hh_md.mdifferentiableAt one_ne_zero)
          ((contMDiff_subtype_val (I := 𝓘(ℝ, SpaceN n)) (n := (1 : ℕ∞))
            (U := U)).mdifferentiableAt one_ne_zero)
      let vT : TangentSpace 𝓘(ℝ, SpaceN n) (xU : SpaceN n) :=
        (NormedSpace.fromTangentSpace x).symm v
      let vU : TangentSpace 𝓘(ℝ, SpaceN n) xU :=
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, SpaceN n)) xU).symm vT
      have h1 : mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) g xU vU =
          (mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) h x) vT := by
        change mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) g xU vU =
          (mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) h (xU : SpaceN n)) vT
        rw [← hsub_eq]
        change mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) (h ∘ (Subtype.val : U → SpaceN n)) xU vU = _
        rw [hcomp, ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      have h2 : (mfderiv 𝓘(ℝ, SpaceN n) 𝓘(ℝ, ℝ) h x) vT = (fderiv ℝ h x) v := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← h2, ← h1, ← TauCeti.mextDeriv_ofFunction_apply, ← hψ_eq, hdψ]
      simp [φ, TauCeti.mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val, vU, vT]
      rfl
    exact hh_diff.hasFDerivAt.congr_fderiv heq
  have hgrad : ∀ x ∈ Λ, gradient h x = V x := by
    intro x hx
    have hdual : (InnerProductSpace.toDual ℝ (SpaceN n)) (V x) = innerSL ℝ (V x) := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rw [gradient, (hhas x hx).fderiv, ← hdual, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨h, (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : ℕ∞)) hΛ).mpr
    ⟨fun x hx ↦ (hhas x hx).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop, ?_⟩, hgrad⟩
  have hf'_cd : ContDiffOn ℝ 1 (fun y ↦ innerSL ℝ (V y)) Λ :=
    (innerSL ℝ).contDiff.comp_contDiffOn hV
  exact hf'_cd.congr fun x hx ↦ (hhas x hx).fderiv

/-- Poincaré lemma for potential vector fields on star-convex open domains in $\mathbb{R}^n$:
any $C^1$ field $\vec{V}$ with symmetric Jacobian matrix admits a $C^2$ scalar potential $h$
satisfying $\nabla h = \vec{V}$ on $\Lambda$. -/
theorem exists_potential_of_symm_jacobian_of_starConvex {n : ℕ} {V : SpaceN n → SpaceN n}
    {Λ : Set (SpaceN n)} {x₀ : SpaceN n} (hΛ : IsOpen Λ) (hstar : StarConvex ℝ x₀ Λ)
    (hV : ContDiffOn ℝ 1 V Λ)
    (hsymm : ∀ x ∈ Λ, ∀ i j : Fin n,
      partialDeriv i (fun y ↦ V y j) x = partialDeriv j (fun y ↦ V y i) x) :
    ∃ h : SpaceN n → ℝ, ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, gradient h x = V x := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  · exact exists_potential_of_symm_jacobian hΛ (hstar.isSimplyConnected hne) hV hsymm

/-- On any simply connected open domain $\Lambda \subset \mathbb{R}^3$, every irrotational $C^1$
vector field ($\mathrm{curl}\,\vec{V} = 0$) admits a $C^2$ scalar potential $h$ with
$\nabla h = \vec{V}$ on $\Lambda$. -/
theorem exists_potential_of_curl3_eq_zero {V : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hsc : IsSimplyConnected Λ) (hV : ContDiffOn ℝ 1 V Λ)
    (hcurl : ∀ x ∈ Λ, curl3 V x = 0) :
    ∃ h : Vec3 → ℝ, ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, gradient h x = V x := by
  refine exists_potential_of_symm_jacobian hΛ hsc hV fun x hx i j ↦ ?_
  exact ((jacobianMatrix_isSymm_iff_curl3_eq_zero V x).mpr (hcurl x hx) |>.apply j i).symm

/-- On any star-convex open domain $\Lambda \subset \mathbb{R}^3$, every irrotational $C^1$
vector field ($\mathrm{curl}\,\vec{V} = 0$) admits a $C^2$ scalar potential $h$ with
$\nabla h = \vec{V}$ on $\Lambda$. -/
theorem exists_potential_of_curl3_eq_zero_of_starConvex {V : Vec3 → Vec3} {Λ : Set Vec3}
    {x₀ : Vec3} (hΛ : IsOpen Λ) (hstar : StarConvex ℝ x₀ Λ) (hV : ContDiffOn ℝ 1 V Λ)
    (hcurl : ∀ x ∈ Λ, curl3 V x = 0) :
    ∃ h : Vec3 → ℝ, ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, gradient h x = V x := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  · exact exists_potential_of_curl3_eq_zero hΛ (hstar.isSimplyConnected hne) hV hcurl

/-- Local Poincaré lemma in $\mathbb{R}^3$: around any point $x$ of an open domain $\Lambda$, an
irrotational $C^1$ vector field admits a local $C^2$ scalar potential $h$ on an open ball
$U \subseteq \Lambda$ containing $x$. -/
theorem exists_local_potential_of_curl3_eq_zero {V : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hV : ContDiffOn ℝ 1 V Λ) (hcurl : ∀ x ∈ Λ, curl3 V x = 0)
    {x : Vec3} (hx : x ∈ Λ) :
    ∃ U : Set Vec3, IsOpen U ∧ x ∈ U ∧ U ⊆ Λ ∧
      ∃ h : Vec3 → ℝ, ContDiffOn ℝ 2 h U ∧ ∀ y ∈ U, gradient h y = V y := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΛ x hx
  have hx_ball : x ∈ Metric.ball x r := Metric.mem_ball_self hr_pos
  obtain ⟨h, hh, hgrad⟩ := exists_potential_of_curl3_eq_zero Metric.isOpen_ball
    ((convex_ball x r).isSimplyConnected ⟨x, hx_ball⟩) (hV.mono hr_sub)
    fun y hy ↦ hcurl y (hr_sub hy)
  exact ⟨Metric.ball x r, Metric.isOpen_ball, hx_ball, hr_sub, h, hh, hgrad⟩

private theorem div3_smul_eq_of_eqOn_gradient {ϕ h : Vec3 → ℝ} {V : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hgrad : ∀ x ∈ Λ, gradient h x = V x) :
    ∀ x ∈ Λ, div3 (fun y ↦ ϕ y • gradient h y) x = div3 (fun y ↦ ϕ y • V y) x := by
  intro x hx
  simp only [div3_def, PiLp.smul_apply, smul_eq_mul]
  have hp : ∀ i : Fin 3,
      partialDeriv i (fun y ↦ ϕ y * gradient h y i) x = partialDeriv i (fun y ↦ ϕ y * V y i) x :=
    fun i ↦ partialDeriv_congr_nhds i <|
      Filter.Eventually.mono (hΛ.mem_nhds hx) fun y hy ↦ by dsimp only; rw [hgrad y hy]
  rw [hp 0, hp 1, hp 2]

private theorem curl3_eq_zero_of_eqOn_gradient {h : Vec3 → ℝ} {V : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hh : ContDiffOn ℝ 2 h Λ) (hgrad : ∀ x ∈ Λ, gradient h x = V x) :
    ∀ x ∈ Λ, curl3 V x = 0 := by
  intro x hx
  have hp : ∀ i j : Fin 3,
      partialDeriv i (fun y ↦ V y j) x = partialDeriv i (fun y ↦ gradient h y j) x :=
    fun i j ↦ partialDeriv_congr_nhds i <|
      Filter.Eventually.mono (hΛ.mem_nhds hx) fun y hy ↦
        congr_arg (fun v : Vec3 ↦ v j) (hgrad y hy).symm
  rw [curl3_def, hp 1 2, hp 2 1, hp 2 0, hp 0 2, hp 0 1, hp 1 0, ← curl3_def,
    curl3_gradient_eq_zero (hh.contDiffAt (hΛ.mem_nhds hx))]

/-- On a simply connected open domain $\Lambda \subset \mathbb{R}^3$, a $C^1$ vector field
$\vec{V}$ solves the weighted potential system for $\phi$ iff $\vec{V} = \nabla h$ for a $C^2$
solution $h$ of the continuity equation $\mathrm{div}(\phi \nabla h) = 0$. -/
theorem isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_simplyConnected
    {ϕ : Vec3 → ℝ} {V : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hsc : IsSimplyConnected Λ) (hV : ContDiffOn ℝ 1 V Λ) :
    IsWeightedPotentialFieldOn ϕ V Λ ↔
      ∃ h : Vec3 → ℝ, ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, gradient h x = V x) ∧
        IsContinuityPotentialOn ϕ h Λ := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · obtain ⟨h, hh, hgrad⟩ := exists_potential_of_curl3_eq_zero hΛ hsc hV fun x hx ↦ (hW x hx).2
    exact ⟨h, hh, hgrad,
      fun x hx ↦ (div3_smul_eq_of_eqOn_gradient hΛ hgrad x hx).trans (hW x hx).1⟩
  · rintro ⟨h, hh, hgrad, hcont⟩
    exact fun x hx ↦ ⟨(div3_smul_eq_of_eqOn_gradient hΛ hgrad x hx).symm.trans (hcont x hx),
      curl3_eq_zero_of_eqOn_gradient hΛ hh hgrad x hx⟩

/-- On a star-convex open domain $\Lambda \subset \mathbb{R}^3$, a $C^1$ vector field $\vec{V}$
solves the weighted potential system for $\phi$ iff $\vec{V} = \nabla h$ for a $C^2$ solution $h$
of the continuity equation $\mathrm{div}(\phi \nabla h) = 0$. -/
theorem isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_starConvex
    {ϕ : Vec3 → ℝ} {V : Vec3 → Vec3} {Λ : Set Vec3} {x₀ : Vec3}
    (hΛ : IsOpen Λ) (hstar : StarConvex ℝ x₀ Λ) (hV : ContDiffOn ℝ 1 V Λ) :
    IsWeightedPotentialFieldOn ϕ V Λ ↔
      ∃ h : Vec3 → ℝ, ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, gradient h x = V x) ∧
        IsContinuityPotentialOn ϕ h Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ ⟨fun _ ↦ 0, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩,
      fun _ _ hx ↦ hx.elim⟩
  · exact isWeightedPotentialFieldOn_iff_exists_continuityPotential_of_simplyConnected
      hΛ (hstar.isSimplyConnected hne) hV

/-! ### 3. Riesz System, Monogenic System $(R)$, and Reduced Quaternionic Powers -/

/-- Three-dimensional Riesz system $\mathrm{div}\,\vec{V} = 0$, $\mathrm{curl}\,\vec{V} = 0$. -/
@[expose] def IsRieszFieldOn (V : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, div3 V x = 0 ∧ curl3 V x = 0

/-- Three-dimensional reduced quaternion-valued monogenic system $(R)$ on $\Omega$. -/
def IsMonogenicTripleOn (u : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
      partialDeriv 2 (fun y ↦ u y 2) x = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x

/-- Unfolding lemma for `IsMonogenicTripleOn`. -/
theorem isMonogenicTripleOn_def (u : Vec3 → Vec3) (Ω : Set Vec3) :
    IsMonogenicTripleOn u Ω ↔
      ∀ x ∈ Ω,
        partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
          partialDeriv 2 (fun y ↦ u y 2) x = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x := by
  exact Iff.rfl

/-- Exact equivalence of the Riesz system for $\vec{V}$ and $(R)$ for `conjField3 V`. -/
theorem isRieszFieldOn_iff_isMonogenicTripleOn_conjField3 (V : Vec3 → Vec3) (Ω : Set Vec3) :
    IsRieszFieldOn V Ω ↔ IsMonogenicTripleOn (conjField3 V) Ω := by
  refine forall₂_congr fun x _ ↦ ?_; rw [curl3_eq_zero_iff, div3_def]
  simp only [conjField3_apply_zero, conjField3_apply_one, conjField3_apply_two, partialDeriv_neg]
  constructor <;>
    (rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)

/-- Every component $u_l$ ($l = 0, 1, 2$) of a $C^2$ solution of $(R)$ on open $\Omega$ is
harmonic ($\Delta u_l = 0$). -/
theorem laplacian_coord_eq_zero_of_isMonogenicTripleOn {u : Vec3 → Vec3} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hR : IsMonogenicTripleOn u Ω)
    (l : Fin 3) {x : Vec3} (hx : x ∈ Ω) : (Laplacian.laplacian (fun y ↦ u y l)) x = 0 := by
  have hnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hul : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) x := fun k ↦
    ((coordCLM k).contDiff.contDiffAt.comp x (hu.contDiffAt hnhds)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd : ∀ (i k : Fin 3), DifferentiableAt ℝ (partialDeriv i (fun z ↦ u z k)) x := fun i k ↦
    (((hul k).fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdiv_eq : partialDeriv 0 (fun z ↦ u z 0) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv 1 (fun z ↦ u z 1) y + partialDeriv 2 (fun z ↦ u z 2) y := by
    filter_upwards [hnhds] with y hy; linarith [(hR y hy).1]
  have h10_eq : partialDeriv 1 (fun z ↦ u z 0) =ᶠ[𝓝 x] fun y ↦ -partialDeriv 0 (fun z ↦ u z 1) y :=
    by filter_upwards [hnhds] with y hy using (hR y hy).2.1
  have h20_eq : partialDeriv 2 (fun z ↦ u z 0) =ᶠ[𝓝 x] fun y ↦ -partialDeriv 0 (fun z ↦ u z 2) y :=
    by filter_upwards [hnhds] with y hy using (hR y hy).2.2.1
  have h21_eq : partialDeriv 2 (fun z ↦ u z 1) =ᶠ[𝓝 x] partialDeriv 1 (fun z ↦ u z 2) := by
    filter_upwards [hnhds] with y hy using (hR y hy).2.2.2
  fin_cases l
  · change (Laplacian.laplacian (fun y ↦ u y 0)) x = 0
    rw [laplacian_vec3_eq_add_second_partialDeriv (hul 0)]
    have p0 := partialDeriv_congr_nhds 0 hdiv_eq
    rw [partialDeriv_add 0 (hd 1 1) (hd 2 2), partialDeriv_comm (hul 1) 0 1,
      partialDeriv_comm (hul 2) 0 2] at p0
    linarith [(partialDeriv_congr_nhds 1 h10_eq).trans (partialDeriv_neg 1 _ x),
      (partialDeriv_congr_nhds 2 h20_eq).trans (partialDeriv_neg 2 _ x)]
  · change (Laplacian.laplacian (fun y ↦ u y 1)) x = 0
    rw [laplacian_vec3_eq_add_second_partialDeriv (hul 1)]
    have h01_eq : partialDeriv 0 (fun z ↦ u z 1) =ᶠ[𝓝 x]
        fun y ↦ -partialDeriv 1 (fun z ↦ u z 0) y := by
      filter_upwards [hnhds] with y hy; linarith [(hR y hy).2.1]
    have p0 := (partialDeriv_congr_nhds 0 h01_eq).trans (partialDeriv_neg 0 _ x)
    rw [partialDeriv_comm (hul 0) 0 1, partialDeriv_congr_nhds 1 hdiv_eq,
      partialDeriv_add 1 (hd 1 1) (hd 2 2)] at p0
    linarith [(partialDeriv_congr_nhds 2 h21_eq).trans (partialDeriv_comm (hul 2) 2 1)]
  · change (Laplacian.laplacian (fun y ↦ u y 2)) x = 0
    rw [laplacian_vec3_eq_add_second_partialDeriv (hul 2)]
    have h02_eq : partialDeriv 0 (fun z ↦ u z 2) =ᶠ[𝓝 x]
        fun y ↦ -partialDeriv 2 (fun z ↦ u z 0) y := by
      filter_upwards [hnhds] with y hy; linarith [(hR y hy).2.2.1]
    have p0 := (partialDeriv_congr_nhds 0 h02_eq).trans (partialDeriv_neg 0 _ x)
    rw [partialDeriv_comm (hul 0) 0 2, partialDeriv_congr_nhds 2 hdiv_eq,
      partialDeriv_add 2 (hd 1 1) (hd 2 2), partialDeriv_comm (hul 1) 2 1] at p0
    linarith [partialDeriv_congr_nhds 1 h21_eq.symm]

/-- Coordinate triple of the integer reduced quaternionic power $x \mapsto x^n$. -/
def reducedQuatPowTriple (n : ℤ) (x : Vec3) : Vec3 := vec3OfQuat (reducedQuat x ^ n)

/-- Unfolding lemma for `reducedQuatPowTriple`. -/
theorem reducedQuatPowTriple_def (n : ℤ) (x : Vec3) :
    reducedQuatPowTriple n x = vec3OfQuat (reducedQuat x ^ n) := by rfl

/-- Explicit formula $(x_0 + i x_1 + j x_2)^2 = (x_0^2 - x_1^2 - x_2^2) + 2 x_0 x_1 i +
2 x_0 x_2 j$. -/
theorem reducedQuat_sq_eq (x : Vec3) :
    reducedQuat x ^ 2 =
      reducedQuat (vec3 (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) (2 * x 0 * x 1) (2 * x 0 * x 2)) := by
  ext <;> simp [sq, reducedQuat_def] <;> ring

private theorem reducedQuat_pow_mem_span (x : Vec3) :
    ∀ k : ℕ, ∃ a b : ℝ, reducedQuat x ^ k = ⟨a, b * x 1, b * x 2, 0⟩
  | 0 => ⟨1, 0, by ext <;> simp⟩
  | k + 1 => by
    obtain ⟨a, b, hk⟩ := reducedQuat_pow_mem_span x k
    refine ⟨a * x 0 - b * (x 1 ^ 2 + x 2 ^ 2), a + b * x 0, ?_⟩
    rw [pow_succ, hk]; ext <;> simp [reducedQuat_def] <;> ring

/-- Every integer power $x^n$ ($n \in \mathbb{Z}$) of a reduced quaternion $x = x_0 + i x_1 + j x_2$
has zero $k$-component. -/
theorem reducedQuat_zpow_imK (n : ℤ) (x : Vec3) : (reducedQuat x ^ n).imK = 0 := by
  cases n with
  | ofNat k => obtain ⟨a, b, hk⟩ := reducedQuat_pow_mem_span x k; simp [hk]
  | negSucc k =>
    obtain ⟨a, b, hk⟩ := reducedQuat_pow_mem_span x (k + 1)
    rw [zpow_negSucc, hk, Quaternion.inv_def]; simp

/-- The reduced quaternionic square $x \mapsto x^2$ has zero $k$-part everywhere yet fails to
satisfy $(R)$ on $\mathbb{R}^3$. -/
theorem not_isMonogenicTripleOn_reducedQuatSq :
    (∀ x : Vec3, (reducedQuat x ^ 2).imK = 0) ∧
      ¬ IsMonogenicTripleOn (reducedQuatPowTriple 2) univ := by
  refine ⟨fun x ↦ by rw [reducedQuat_sq_eq]; simp, fun hR ↦ ?_⟩
  have hsq : ∀ y : Vec3, reducedQuatPowTriple 2 y =
      vec3 (y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2) (2 * y 0 * y 1) (2 * y 0 * y 2) := fun y ↦ by
    change vec3OfQuat (reducedQuat y ^ (2 : ℕ)) = _; rw [reducedQuat_sq_eq, vec3OfQuat_reducedQuat]
  let p : Vec3 := vec3 1 0 0
  have hp := (hR p (mem_univ p)).1
  simp only [hsq, vec3_apply_zero, vec3_apply_one, vec3_apply_two, sq] at hp
  have hf0 : HasFDerivAt (fun y : Vec3 ↦ y 0 * y 0 - y 1 * y 1 - y 2 * y 2) _ p :=
    (((coordCLM 0).hasFDerivAt.mul (coordCLM 0).hasFDerivAt).sub
      ((coordCLM 1).hasFDerivAt.mul (coordCLM 1).hasFDerivAt)).sub
      ((coordCLM 2).hasFDerivAt.mul (coordCLM 2).hasFDerivAt)
  have hf1 : HasFDerivAt (fun y : Vec3 ↦ 2 * y 0 * y 1) _ p :=
    ((coordCLM 0).hasFDerivAt.const_mul 2).mul (coordCLM 1).hasFDerivAt
  have hf2 : HasFDerivAt (fun y : Vec3 ↦ 2 * y 0 * y 2) _ p :=
    ((coordCLM 0).hasFDerivAt.const_mul 2).mul (coordCLM 2).hasFDerivAt
  rw [partialDeriv_def 0, hf0.fderiv, partialDeriv_def 1, hf1.fderiv,
    partialDeriv_def 2, hf2.fderiv] at hp
  simp [coordCLM, EuclideanSpace.proj, p] at hp; norm_num at hp

/-! ### 4. Cylindrically Layered Media and $\alpha$-Axial-Hyperbolic Potentials -/

/-- Cylindrical medium density $\phi(\rho) = \rho^{-\alpha}$ on $\mathbb{R}^3$. -/
def cylDensity (α : ℝ) (x : Vec3) : ℝ := cylRho x ^ (-α)

/-- Unfolding lemma for `cylDensity`. -/
theorem cylDensity_def (α : ℝ) (x : Vec3) : cylDensity α x = cylRho x ^ (-α) := by rfl

private theorem contDiffAt_cylRho_of_pos {x : Vec3} (hx : 0 < cylRho x) :
    ContDiffAt ℝ 2 cylRho x := by
  have hsq_ne : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact (sq_pos_of_pos hx).ne'
  have hc : ContDiffAt ℝ 2 (fun y : Vec3 ↦ coordCLM 1 y ^ 2 + coordCLM 2 y ^ 2) x :=
    (((coordCLM 1).contDiff.pow 2).add ((coordCLM 2).contDiff.pow 2)).contDiffAt
  exact (Real.contDiffAt_sqrt hsq_ne).comp x
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- Positivity, $C^1$ smoothness, and partial derivatives of `cylDensity α` off the $x_0$-axis. -/
theorem partialDeriv_cylDensity (α : ℝ) {x : Vec3} (hx : 0 < cylRho x) :
    0 < cylDensity α x ∧ ContDiffAt ℝ 1 (cylDensity α) x ∧
      partialDeriv 0 (cylDensity α) x = 0 ∧
      partialDeriv 1 (cylDensity α) x = -α * (x 1 / cylRho x ^ 2) * cylDensity α x ∧
      partialDeriv 2 (cylDensity α) x = -α * (x 2 / cylRho x ^ 2) * cylDensity α x := by
  have hpos : 0 < cylDensity α x := Real.rpow_pos_of_pos hx (-α)
  have hcd : ContDiffAt ℝ 1 (cylDensity α) x := (Real.contDiffAt_rpow_const_of_ne hx.ne').comp x
    ((contDiffAt_cylRho_of_pos hx).of_le (by norm_num))
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hpoly_fd : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2)
      ((coordCLM 1 x • coordCLM 1 + coordCLM 1 x • coordCLM 1) +
        (coordCLM 2 x • coordCLM 2 + coordCLM 2 x • coordCLM 2)) x := by
    simp only [sq]
    exact ((coordCLM 1).hasFDerivAt.mul (coordCLM 1).hasFDerivAt).add
      ((coordCLM 2).hasFDerivAt.mul (coordCLM 2).hasFDerivAt)
  have hrho_diff := (contDiffAt_cylRho_of_pos hx).differentiableAt two_ne_zero
  have hrpow_deriv := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')
  have hsqrt_deriv := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hp_rho : ∀ i : Fin 3, partialDeriv i cylRho x =
      partialDeriv i (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x / (2 * cylRho x) := fun i ↦ by
    change partialDeriv i (fun y : Vec3 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) x = _
    rw [partialDeriv_comp_real i hsqrt_deriv.differentiableAt hpoly_fd.differentiableAt,
      hsqrt_deriv.deriv, ← cylRho_def]; ring
  have hp0 : partialDeriv 0 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 0 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM, EuclideanSpace.proj]
  have hp1 : partialDeriv 1 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 1 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM, EuclideanSpace.proj]; ring
  have hp2 : partialDeriv 2 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 2 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM, EuclideanSpace.proj]; ring
  refine ⟨hpos, hcd, ?_, ?_, ?_⟩
  · change partialDeriv 0 (fun y ↦ cylRho y ^ (-α)) x = 0
    rw [partialDeriv_comp_real 0 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 0, hp0]; ring
  · change partialDeriv 1 (fun y ↦ cylRho y ^ (-α)) x = _
    rw [partialDeriv_comp_real 1 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 1, hp1, Real.rpow_sub hx, Real.rpow_one, ← cylDensity]
    field_simp [hx.ne']
  · change partialDeriv 2 (fun y ↦ cylRho y ^ (-α)) x = _
    rw [partialDeriv_comp_real 2 hrpow_deriv.differentiableAt hrho_diff,
      hrpow_deriv.deriv, hp_rho 2, hp2, Real.rpow_sub hx, Real.rpow_one, ← cylDensity]
    field_simp [hx.ne']

/-- Expanded potential vector field system in cylindrically layered media. -/
@[expose] def IsCylLayeredPotentialFieldOn (α : ℝ) (V : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, div3 V x - α * (x 1 / cylRho x ^ 2 * V x 1 + x 2 / cylRho x ^ 2 * V x 2) = 0 ∧
    curl3 V x = 0

/-- Continuity PDE $(x_1^2 + x_2^2) \Delta h - \alpha (x_1 \partial_1 h + x_2 \partial_2 h) = 0$. -/
@[expose] def IsAxialHyperbolicPotentialOn (α : ℝ) (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, (x 1 ^ 2 + x 2 ^ 2) * (Laplacian.laplacian h) x -
    α * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x) = 0

/-- Axially symmetric generalized Cauchy–Riemann system on $\mathbb{R}^3$. -/
def IsAxialCRTripleOn (α : ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω,
    (x 1 ^ 2 + x 2 ^ 2) * (partialDeriv 0 (fun y ↦ u y 0) x - partialDeriv 1 (fun y ↦ u y 1) x -
      partialDeriv 2 (fun y ↦ u y 2) x) + α * (x 1 * u x 1 + x 2 * u x 2) = 0 ∧
    partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
    partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
    partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x

/-- Unfolding lemma for `IsAxialCRTripleOn`. -/
theorem isAxialCRTripleOn_def (α : ℝ) (u : Vec3 → Vec3) (Ω : Set Vec3) :
    IsAxialCRTripleOn α u Ω ↔
      ∀ x ∈ Ω,
        (x 1 ^ 2 + x 2 ^ 2) * (partialDeriv 0 (fun y ↦ u y 0) x -
          partialDeriv 1 (fun y ↦ u y 1) x - partialDeriv 2 (fun y ↦ u y 2) x) +
          α * (x 1 * u x 1 + x 2 * u x 2) = 0 ∧
        partialDeriv 1 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 1) x ∧
        partialDeriv 2 (fun y ↦ u y 0) x = -partialDeriv 0 (fun y ↦ u y 2) x ∧
        partialDeriv 2 (fun y ↦ u y 1) x = partialDeriv 1 (fun y ↦ u y 2) x := by
  exact Iff.rfl

/-- Off the $x_0$-axis, `IsWeightedPotentialFieldOn (cylDensity α) V Ω` is equivalent to
`IsCylLayeredPotentialFieldOn α V Ω` for $C^1$ fields. -/
theorem isWeightedPotentialFieldOn_cylDensity_iff (α : ℝ) {V : Vec3 → Vec3} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hρ : ∀ x ∈ Ω, 0 < cylRho x) (hV : ContDiffOn ℝ 1 V Ω) :
    IsWeightedPotentialFieldOn (cylDensity α) V Ω ↔ IsCylLayeredPotentialFieldOn α V Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨hpos, hcd, hp0, hp1, hp2⟩ := partialDeriv_cylDensity α (hρ x hx)
  rw [div3_smul (hcd.differentiableAt one_ne_zero)
    ((hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero), hp0, hp1, hp2]
  refine and_congr_left fun _ ↦ ?_
  have hfactor : cylDensity α x * div3 V x + 0 * V x 0 +
      -α * (x 1 / cylRho x ^ 2) * cylDensity α x * V x 1 +
      -α * (x 2 / cylRho x ^ 2) * cylDensity α x * V x 2 =
      cylDensity α x *
        (div3 V x - α * (x 1 / cylRho x ^ 2 * V x 1 + x 2 / cylRho x ^ 2 * V x 2)) := by ring
  rw [hfactor, mul_eq_zero, or_iff_right hpos.ne']

/-- Off the $x_0$-axis, `IsCylLayeredPotentialFieldOn α V Ω` is equivalent to
`IsAxialCRTripleOn α (conjField3 V) Ω`. -/
theorem isCylLayeredPotentialFieldOn_iff_isAxialCRTripleOn_conjField3 (α : ℝ)
    {V : Vec3 → Vec3} {Ω : Set Vec3} (hρ : ∀ x ∈ Ω, 0 < cylRho x) :
    IsCylLayeredPotentialFieldOn α V Ω ↔ IsAxialCRTripleOn α (conjField3 V) Ω := by
  refine forall₂_congr fun x hx ↦ ?_
  have hxρ : cylRho x ≠ 0 := (hρ x hx).ne'
  rw [curl3_eq_zero_iff, div3_def, ← cylRho_sq]
  simp only [conjField3_apply_zero, conjField3_apply_one, conjField3_apply_two, partialDeriv_neg]
  have hmul : cylRho x ^ 2 * (partialDeriv 0 (fun y ↦ V y 0) x + partialDeriv 1 (fun y ↦ V y 1) x +
      partialDeriv 2 (fun y ↦ V y 2) x -
      α * (x 1 / cylRho x ^ 2 * V x 1 + x 2 / cylRho x ^ 2 * V x 2)) =
      cylRho x ^ 2 * (partialDeriv 0 (fun y ↦ V y 0) x - -partialDeriv 1 (fun y ↦ V y 1) x -
        -partialDeriv 2 (fun y ↦ V y 2) x) + α * (x 1 * -V x 1 + x 2 * -V x 2) := by
    field_simp [hxρ]; ring
  exact ⟨fun ⟨hdiv, h01, h02, h12⟩ ↦ ⟨by rw [← hmul, hdiv, mul_zero],
      by linarith, by linarith, by linarith⟩,
    fun ⟨hcr, h01, h02, h12⟩ ↦ ⟨(mul_eq_zero.mp (hmul.trans hcr)).resolve_left (pow_ne_zero 2 hxρ),
      by linarith, by linarith, by linarith⟩⟩

/-- Off the $x_0$-axis, `IsContinuityPotentialOn (cylDensity α) h Ω` is equivalent to
`IsAxialHyperbolicPotentialOn α h Ω` for $C^2$ potentials. -/
theorem isContinuityPotentialOn_cylDensity_iff (α : ℝ) {h : Vec3 → ℝ} {Ω : Set Vec3}
    (hΩ : IsOpen Ω) (hρ : ∀ x ∈ Ω, 0 < cylRho x) (hh : ContDiffOn ℝ 2 h Ω) :
    IsContinuityPotentialOn (cylDensity α) h Ω ↔ IsAxialHyperbolicPotentialOn α h Ω := by
  have hϕ : ContDiffOn ℝ 1 (cylDensity α) Ω := fun x hx ↦
    (partialDeriv_cylDensity α (hρ x hx)).2.1.contDiffWithinAt
  rw [isContinuityPotentialOn_iff_expanded hΩ hϕ hh]
  refine forall₂_congr fun x hx ↦ ?_
  have hxρ : cylRho x ≠ 0 := (hρ x hx).ne'
  obtain ⟨hpos, _, hp0, hp1, hp2⟩ := partialDeriv_cylDensity α (hρ x hx)
  rw [hp0, hp1, hp2, ← cylRho_sq]
  have hfactor : cylDensity α x * (Laplacian.laplacian h) x + 0 * partialDeriv 0 h x +
      -α * (x 1 / cylRho x ^ 2) * cylDensity α x * partialDeriv 1 h x +
      -α * (x 2 / cylRho x ^ 2) * cylDensity α x * partialDeriv 2 h x =
      (cylDensity α x / cylRho x ^ 2) * (cylRho x ^ 2 * (Laplacian.laplacian h) x -
        α * (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x)) := by field_simp [hxρ]; ring
  rw [hfactor, mul_eq_zero, or_iff_right (div_ne_zero hpos.ne' (pow_ne_zero 2 hxρ))]

/-- An $\alpha$-axial-hyperbolic harmonic potential on $\Lambda \subset \mathbb{R}^3$. -/
@[expose] def IsAxialHyperbolicHarmonicPotential (α : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  0 < α ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho x) ∧
    ContDiffOn ℝ 2 h Λ ∧ IsAxialHyperbolicPotentialOn α h Λ

/-- Meridional potential symmetry condition $x_2 \partial_1 h - x_1 \partial_2 h = 0$. -/
@[expose] def IsMeridionalPotentialOn (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, x 2 * partialDeriv 1 h x - x 1 * partialDeriv 2 h x = 0

/-- Transverse potential symmetry condition $\partial_0 h = 0$. -/
def IsTransversePotentialOn (h : Vec3 → ℝ) (Ω : Set Vec3) : Prop :=
  ∀ x ∈ Ω, partialDeriv 0 h x = 0

/-- Unfolding lemma for `IsTransversePotentialOn`. -/
theorem isTransversePotentialOn_def (h : Vec3 → ℝ) (Ω : Set Vec3) :
    IsTransversePotentialOn h Ω ↔ ∀ x ∈ Ω, partialDeriv 0 h x = 0 := by exact Iff.rfl

/-! ### 5. Equipotential Surfaces, Implicit Parametrization, Characteristics, and Critical Points -/

/-- Equipotential (level) surface $\{x \in \Lambda \mid h(x) = C\}$ of a scalar potential $h$. -/
def equipotentialSurface (h : Vec3 → ℝ) (Λ : Set Vec3) (C : ℝ) : Set Vec3 := {x ∈ Λ | h x = C}

/-- Shifted level function $h_C(x_0, x_1, x_2) = h(x_0, x_1, x_2) - C$
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 404–407). -/
def levelFunction (h : Vec3 → ℝ) (C : ℝ) (x : Vec3) : ℝ := h x - C

/-- Unfolding lemma for `levelFunction`. -/
theorem levelFunction_def (h : Vec3 → ℝ) (C : ℝ) (x : Vec3) :
    levelFunction h C x = h x - C := by rfl

/-- Equipotential surface as the zero locus of `levelFunction h C` in $\Lambda$. -/
theorem equipotentialSurface_eq_zeroSet_levelFunction (h : Vec3 → ℝ) (Λ : Set Vec3) (C : ℝ) :
    equipotentialSurface h Λ C = {x ∈ Λ | levelFunction h C x = 0} := by
  ext x; simp [equipotentialSurface, levelFunction, sub_eq_zero]

/-- Regular level surface condition for $h$ on open $\Lambda$ (Definition 5,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 417–419): $h$ is $C^1$ on open $\Lambda$ and
$\nabla h(x) \ne 0$ everywhere on $\Lambda$. -/
def IsRegularLevelSurfaceOn (h : Vec3 → ℝ) (Λ : Set Vec3) : Prop :=
  IsOpen Λ ∧ ContDiffOn ℝ 1 h Λ ∧ ∀ x ∈ Λ, gradient h x ≠ 0

/-- Unfolding lemma for `IsRegularLevelSurfaceOn`. -/
theorem isRegularLevelSurfaceOn_def (h : Vec3 → ℝ) (Λ : Set Vec3) :
    IsRegularLevelSurfaceOn h Λ ↔
      IsOpen Λ ∧ ContDiffOn ℝ 1 h Λ ∧ ∀ x ∈ Λ, gradient h x ≠ 0 := by exact Iff.rfl

/-- On a regular level surface domain $\Lambda$, at every $p \in \Lambda$ some coordinate partial
derivative $\partial_i h(p)$ is nonzero. -/
theorem IsRegularLevelSurfaceOn.exists_partialDeriv_ne_zero {h : Vec3 → ℝ} {Λ : Set Vec3}
    (hreg : IsRegularLevelSurfaceOn h Λ) {p : Vec3} (hp : p ∈ Λ) :
    ∃ i : Fin 3, partialDeriv i h p ≠ 0 := by
  by_contra! hzero
  exact hreg.2.2 p hp (by apply ext_vec3 <;> simp [hzero])

/-- Implicit Function Theorem for level sets $h(x_0, x_1, x_2) = C$ (`Bryukhov-arXiv-15Sep26-3D.tex`
lines 421–432): if $h$ is $C^1$ on an open set $\Omega \subseteq \mathbb{R}^3$, $p \in \Omega$,
$h(p) = C$, and $\partial_0 h(p) \ne 0$, then on an open neighborhood $U \subseteq \mathbb{R}^2$
of $(p_1, p_2)$ there exists a $C^1$ function $f : \mathbb{R}^2 \to \mathbb{R}$ with
$f(p_1, p_2) = p_0$, solving $h(f(y), y_0, y_1) = C$ and satisfying the implicit differentiation
formulas $\partial_0 f(y) = -\partial_1 h / \partial_0 h$ and
$\partial_1 f(y) = -\partial_2 h / \partial_0 h$. -/
theorem exists_levelSurface_x0_implicit {h : Vec3 → ℝ} {Ω : Set Vec3} {p : Vec3} {C : ℝ}
    (hΩ : IsOpen Ω) (hh : ContDiffOn ℝ 1 h Ω) (hp : p ∈ Ω) (hpC : h p = C)
    (hp0 : partialDeriv 0 h p ≠ 0) :
    ∃ U : Set Vec2, IsOpen U ∧ vec2 (p 1) (p 2) ∈ U ∧
      ∃ f : Vec2 → ℝ, ContDiffOn ℝ 1 f U ∧ f (vec2 (p 1) (p 2)) = p 0 ∧
        ∀ y ∈ U, vec3 (f y) (y 0) (y 1) ∈ Ω ∧ h (vec3 (f y) (y 0) (y 1)) = C ∧
          partialDeriv 0 h (vec3 (f y) (y 0) (y 1)) ≠ 0 ∧
          partialDeriv 0 f y =
            -partialDeriv 1 h (vec3 (f y) (y 0) (y 1)) /
              partialDeriv 0 h (vec3 (f y) (y 0) (y 1)) ∧
          partialDeriv 1 f y =
            -partialDeriv 2 h (vec3 (f y) (y 0) (y 1)) /
              partialDeriv 0 h (vec3 (f y) (y 0) (y 1)) := by
  let L : Vec2 × ℝ →L[ℝ] Vec3 := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ vec3 z.2 (z.1 0) (z.1 1)
      map_add' := fun a b ↦ by apply ext_vec3 <;> simp
      map_smul' := fun c a ↦ by apply ext_vec3 <;> simp }
  have hL_apply : ∀ (y : Vec2) (x₀ : ℝ), L (y, x₀) = vec3 x₀ (y 0) (y 1) := fun _ _ ↦ rfl
  let u : Vec2 × ℝ := (vec2 (p 1) (p 2), p 0)
  have hLu : L u = p := by rw [hL_apply]; simp
  let g : Vec2 × ℝ → ℝ := fun z ↦ h (L z)
  have hh_at : ContDiffAt ℝ (1 : WithTop ℕ∞) h p := hh.contDiffAt (hΩ.mem_nhds hp)
  have hg_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) g u :=
    (hLu.symm ▸ hh_at).comp u L.contDiff.contDiffAt
  have hg_fd : HasFDerivAt g ((fderiv ℝ h p).comp L) u := by
    have h1 := ((hLu.symm ▸ hh_at).differentiableAt one_ne_zero).hasFDerivAt.comp u L.hasFDerivAt
    rwa [hLu] at h1
  have hinr : ∀ t : ℝ, (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ Vec2 ℝ) t =
      t * partialDeriv 0 h p := by
    intro t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hg_fd.fderiv,
      ContinuousLinearMap.comp_apply]
    have hvec : L (0, t) = t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      apply ext_vec3 <;> simp [hL_apply]
    rw [hvec, map_smul, smul_eq_mul, partialDeriv_def]
  have if₂ : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ Vec2 ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (partialDeriv 0 h p)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · rw [ContinuousLinearMap.ext_iff]; intro t
      simp [hinr, mul_left_comm, inv_mul_cancel₀ hp0]
    · rw [ContinuousLinearMap.ext_iff]; intro t
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, hinr]
      calc (partialDeriv 0 h p)⁻¹ * (t * partialDeriv 0 h p)
          = t * ((partialDeriv 0 h p)⁻¹ * partialDeriv 0 h p) := by ring
        _ = t := by rw [inv_mul_cancel₀ hp0, mul_one]
  let f : Vec2 → ℝ := hg_cd.implicitFunction one_ne_zero if₂
  have hf0 : f (vec2 (p 1) (p 2)) = p 0 := hg_cd.implicitFunction_apply_self one_ne_zero if₂
  have hf_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) f (vec2 (p 1) (p 2)) :=
    hg_cd.contDiffAt_implicitFunction one_ne_zero if₂
  have hf_cont : ContinuousAt (fun y : Vec2 ↦ vec3 (f y) (y 0) (y 1)) (vec2 (p 1) (p 2)) := by
    have hfun : (fun y : Vec2 ↦ vec3 (f y) (y 0) (y 1)) = fun y ↦ L (y, f y) := rfl
    rw [hfun]
    exact L.continuous.continuousAt.comp (continuousAt_id.prodMk hf_cd.continuousAt)
  have hf_at0 : vec3 (f (vec2 (p 1) (p 2))) (vec2 (p 1) (p 2) 0) (vec2 (p 1) (p 2) 1) = p := by
    rw [hf0]; simp
  let eval0 : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hp0_cont : ContinuousAt (partialDeriv 0 h) p := by
    have hfd_cont : ContinuousAt (fderiv ℝ h) p := hh_at.continuousAt_fderiv one_ne_zero
    exact eval0.continuous.continuousAt.comp hfd_cont
  have hev_all : ∀ᶠ y in 𝓝 (vec2 (p 1) (p 2)),
      ContDiffAt ℝ (1 : WithTop ℕ∞) f y ∧ vec3 (f y) (y 0) (y 1) ∈ Ω ∧
        h (vec3 (f y) (y 0) (y 1)) = C ∧ partialDeriv 0 h (vec3 (f y) (y 0) (y 1)) ≠ 0 := by
    have hmem_nhds :
        Ω ∈ 𝓝 (vec3 (f (vec2 (p 1) (p 2))) (vec2 (p 1) (p 2) 0) (vec2 (p 1) (p 2) 1)) := by
      rw [hf_at0]; exact hΩ.mem_nhds hp
    have hne0_nhds :
        ∀ᶠ x in 𝓝 (vec3 (f (vec2 (p 1) (p 2))) (vec2 (p 1) (p 2) 0) (vec2 (p 1) (p 2) 1)),
          partialDeriv 0 h x ≠ 0 := by
      rw [hf_at0]; exact hp0_cont.eventually_ne hp0
    have heqC : ∀ᶠ y in 𝓝 (vec2 (p 1) (p 2)), h (vec3 (f y) (y 0) (y 1)) = C := by
      have hsub := hg_cd.eventually_apply_implicitFunction one_ne_zero if₂
      refine hsub.mono fun y hy ↦ ?_
      change g (y, f y) = g u at hy
      dsimp only [g] at hy
      rwa [hL_apply, hLu, hpC] at hy
    have hΩ_ev : ∀ᶠ y in 𝓝 (vec2 (p 1) (p 2)), vec3 (f y) (y 0) (y 1) ∈ Ω :=
      hf_cont.preimage_mem_nhds hmem_nhds
    have hne0_ev : ∀ᶠ y in 𝓝 (vec2 (p 1) (p 2)),
        partialDeriv 0 h (vec3 (f y) (y 0) (y 1)) ≠ 0 :=
      hf_cont.preimage_mem_nhds hne0_nhds
    exact (hf_cd.eventually (by simp)).and (hΩ_ev.and (heqC.and hne0_ev))
  obtain ⟨U, hU_sub, hU_open, hu_mem⟩ := mem_nhds_iff.mp hev_all
  refine ⟨U, hU_open, hu_mem, f, fun y hy ↦ (hU_sub hy).1.contDiffWithinAt, hf0, fun y hy ↦ ?_⟩
  obtain ⟨hf_y, hxΩ, hxC, hx0⟩ := hU_sub hy
  let x : Vec3 := vec3 (f y) (y 0) (y 1)
  have hconst : (fun z : Vec2 ↦ h (vec3 (f z) (z 0) (z 1))) =ᶠ[𝓝 y] fun _ ↦ C := by
    filter_upwards [hU_open.mem_nhds hy] with z hz using (hU_sub hz).2.2.1
  have hzero : HasFDerivAt (fun z : Vec2 ↦ h (vec3 (f z) (z 0) (z 1))) 0 y :=
    (hasFDerivAt_const (𝕜 := ℝ) C y).congr_of_eventuallyEq hconst
  have hpair : HasFDerivAt (fun z : Vec2 ↦ (z, f z))
      ((ContinuousLinearMap.id ℝ Vec2).prod (fderiv ℝ f y)) y :=
    (hasFDerivAt_id y).prodMk (hf_y.differentiableAt one_ne_zero).hasFDerivAt
  have hvec_fd : HasFDerivAt (fun z : Vec2 ↦ vec3 (f z) (z 0) (z 1))
      (L.comp ((ContinuousLinearMap.id ℝ Vec2).prod (fderiv ℝ f y))) y := by
    simpa only [Function.comp_def, hL_apply] using L.hasFDerivAt.comp y hpair
  have hx_diff : DifferentiableAt ℝ h x :=
    (hh.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt one_ne_zero
  have hcomp_fd : HasFDerivAt (fun z : Vec2 ↦ h (vec3 (f z) (z 0) (z 1)))
      ((fderiv ℝ h x).comp (L.comp ((ContinuousLinearMap.id ℝ Vec2).prod (fderiv ℝ f y)))) y :=
    hx_diff.hasFDerivAt.comp y hvec_fd
  have hf0_eq :
      ((fderiv ℝ h x).comp (L.comp ((ContinuousLinearMap.id ℝ Vec2).prod (fderiv ℝ f y)))) = 0 :=
    hcomp_fd.unique hzero
  refine ⟨hxΩ, hxC, hx0, ?_, ?_⟩
  · have he0 := DFunLike.congr_fun hf0_eq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hL_apply] at he0
    have hdecomp0 : vec3 (fderiv ℝ f y (EuclideanSpace.single 0 1))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 0)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) 1) =
        partialDeriv 0 f y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      apply ext_vec3 <;> simp [partialDeriv_def]
    rw [hdecomp0, map_add, map_smul, smul_eq_mul, ← partialDeriv_def 0 h x,
      ← partialDeriv_def 1 h x] at he0
    rw [eq_div_iff hx0]; linarith
  · have he1 := DFunLike.congr_fun hf0_eq (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hL_apply] at he1
    have hdecomp1 : vec3 (fderiv ℝ f y (EuclideanSpace.single 1 1))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 0)
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) 1) =
        partialDeriv 1 f y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      apply ext_vec3 <;> simp [partialDeriv_def]
    rw [hdecomp1, map_add, map_smul, smul_eq_mul, ← partialDeriv_def 0 h x,
      ← partialDeriv_def 2 h x] at he1
    rw [eq_div_iff hx0]; linarith

/-- Characteristic PDE $\partial_0 h \cdot W_0 + \partial_1 h \cdot W_1 + \partial_2 h \cdot W_2 =
0$ on $\Lambda$. -/
def IsCharacteristicOrthogonalOn (h : Vec3 → ℝ) (W : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  ∀ x ∈ Λ, partialDeriv 0 h x * W x 0 + partialDeriv 1 h x * W x 1 + partialDeriv 2 h x * W x 2 = 0

/-- Symmetric form of the characteristic equations (`Bryukhov-arXiv-15Sep26-3D.tex` lines 458–461):
along any integral curve $\gamma'(\varsigma) = \vec{W}(\gamma(\varsigma))$ where all components
$W_l(\gamma(\varsigma)) \ne 0$, the ratios $dx_0 / W_0 = dx_1 / W_1 = dx_2 / W_2$ all equal $1$. -/
theorem characteristic_symmetricForm_of_hasDerivAt {W : Vec3 → Vec3} {γ : ℝ → Vec3} {ς : ℝ}
    (hγ : HasDerivAt γ (W (γ ς)) ς) (hW0 : W (γ ς) 0 ≠ 0) (hW1 : W (γ ς) 1 ≠ 0)
    (hW2 : W (γ ς) 2 ≠ 0) :
    deriv (fun τ ↦ γ τ 0) ς / W (γ ς) 0 = 1 ∧
      deriv (fun τ ↦ γ τ 1) ς / W (γ ς) 1 = 1 ∧
      deriv (fun τ ↦ γ τ 2) ς / W (γ ς) 2 = 1 ∧
      deriv (fun τ ↦ γ τ 0) ς / W (γ ς) 0 = deriv (fun τ ↦ γ τ 1) ς / W (γ ς) 1 ∧
      deriv (fun τ ↦ γ τ 1) ς / W (γ ς) 1 = deriv (fun τ ↦ γ τ 2) ς / W (γ ς) 2 := by
  have hd : ∀ i : Fin 3, deriv (fun τ ↦ γ τ i) ς = W (γ ς) i := fun i ↦
    ((coordCLM i).hasFDerivAt.comp_hasDerivAt ς hγ).deriv
  rw [hd 0, hd 1, hd 2, div_self hW0, div_self hW1, div_self hW2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Characterization of the symmetric characteristic form
$\frac{dx_0}{W_0} = \frac{dx_1}{W_1} = \frac{dx_2}{W_2}$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines
458–461): a differentiable curve $\gamma$ satisfies the symmetric ratio equalities at $\varsigma$
iff $\gamma'(\varsigma) = c \cdot \vec{W}(\gamma(\varsigma))$ for some scalar $c \in \mathbb{R}$. -/
theorem characteristic_symmetricForm_iff_smul {W : Vec3 → Vec3} {γ : ℝ → Vec3} {ς : ℝ}
    (hγ : DifferentiableAt ℝ γ ς) (hW : ∀ i : Fin 3, W (γ ς) i ≠ 0) :
    (deriv (fun τ ↦ γ τ 0) ς / W (γ ς) 0 = deriv (fun τ ↦ γ τ 1) ς / W (γ ς) 1 ∧
        deriv (fun τ ↦ γ τ 1) ς / W (γ ς) 1 = deriv (fun τ ↦ γ τ 2) ς / W (γ ς) 2) ↔
      ∃ c : ℝ, HasDerivAt γ (c • W (γ ς)) ς := by
  have hcomp : ∀ i : Fin 3, deriv (fun τ ↦ γ τ i) ς = deriv γ ς i := fun i ↦
    ((coordCLM i).hasFDerivAt.comp_hasDerivAt ς hγ.hasDerivAt).deriv
  refine ⟨fun ⟨h01, h12⟩ ↦ ⟨deriv (fun τ ↦ γ τ 0) ς / W (γ ς) 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have heq : deriv γ ς = (deriv (fun τ ↦ γ τ 0) ς / W (γ ς) 0) • W (γ ς) := by
      apply ext_vec3
      · rw [PiLp.smul_apply, smul_eq_mul, ← hcomp 0, div_mul_cancel₀ _ (hW 0)]
      · rw [PiLp.smul_apply, smul_eq_mul, h01, ← hcomp 1, div_mul_cancel₀ _ (hW 1)]
      · rw [PiLp.smul_apply, smul_eq_mul, h01, h12, ← hcomp 2, div_mul_cancel₀ _ (hW 2)]
    rw [← heq]
    exact hγ.hasDerivAt
  · have hd : ∀ i : Fin 3, deriv (fun τ ↦ γ τ i) ς = c * W (γ ς) i := fun i ↦ by
      have hi := ((coordCLM i).hasFDerivAt.comp_hasDerivAt ς hc).deriv
      simpa [Function.comp_def, coordCLM, EuclideanSpace.proj] using hi
    rw [hd 0, hd 1, hd 2, mul_div_cancel_right₀ _ (hW 0), mul_div_cancel_right₀ _ (hW 1),
      mul_div_cancel_right₀ _ (hW 2)]
    exact ⟨rfl, rfl⟩

/-- First integral of the characteristic equations (Definition 7, `Bryukhov-arXiv-15Sep26-3D.tex`
lines 484–488): for nonvanishing fields $\vec{W}$ and $\nabla h$ on $\Lambda$, a $C^2$ scalar
potential $h$ is a first integral of the characteristic equations in $\Lambda$ if
$\vec{W}$ is orthogonal to $\nabla h$ everywhere in $\Lambda$. -/
def IsFirstIntegralOn (h : Vec3 → ℝ) (W : Vec3 → Vec3) (Λ : Set Vec3) : Prop :=
  ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, W x ≠ 0) ∧ (∀ x ∈ Λ, gradient h x ≠ 0) ∧
    ∀ x ∈ Λ, ⟪W x, gradient h x⟫ = 0

/-- Unfolding lemma for `IsFirstIntegralOn`. -/
theorem isFirstIntegralOn_def (h : Vec3 → ℝ) (W : Vec3 → Vec3) (Λ : Set Vec3) :
    IsFirstIntegralOn h W Λ ↔
      ContDiffOn ℝ 2 h Λ ∧ (∀ x ∈ Λ, W x ≠ 0) ∧ (∀ x ∈ Λ, gradient h x ≠ 0) ∧
        ∀ x ∈ Λ, ⟪W x, gradient h x⟫ = 0 := by
  exact Iff.rfl

/-- Every first integral satisfies the characteristic orthogonality PDE. -/
theorem IsFirstIntegralOn.isCharacteristicOrthogonalOn {h : Vec3 → ℝ} {W : Vec3 → Vec3}
    {Λ : Set Vec3} (hf : IsFirstIntegralOn h W Λ) : IsCharacteristicOrthogonalOn h W Λ := by
  intro x hx
  have hinner : ⟪gradient h x, W x⟫ = 0 := by rw [real_inner_comm]; exact hf.2.2.2 x hx
  rw [inner_vec3] at hinner
  simpa using hinner

/-- Every first integral on an open set $\Lambda$ defines a regular level surface on $\Lambda$. -/
theorem IsFirstIntegralOn.isRegularLevelSurfaceOn {h : Vec3 → ℝ} {W : Vec3 → Vec3} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hf : IsFirstIntegralOn h W Λ) : IsRegularLevelSurfaceOn h Λ :=
  ⟨hΛ, hf.1.of_le (by norm_num), hf.2.2.1⟩

/-- Non-vacuity witness for `IsRegularLevelSurfaceOn` and `IsFirstIntegralOn`: on $\mathbb{R}^3$,
$h(x) = x_0 + x_1$ is a first integral for $W(x) = (1, -1, 0)$. -/
theorem isFirstIntegralOn_witness :
    let h : Vec3 → ℝ := fun x ↦ x 0 + x 1
    let W : Vec3 → Vec3 := fun _ ↦ vec3 1 (-1) 0
    IsFirstIntegralOn h W univ ∧ IsRegularLevelSurfaceOn h univ := by
  intro h W
  have hh_cd : ContDiff ℝ 2 h := (coordCLM 0).contDiff.add (coordCLM 1).contDiff
  have hgrad : ∀ x : Vec3, gradient h x = vec3 1 1 0 := fun x ↦ by
    have hfd : HasFDerivAt h (coordCLM 0 + coordCLM 1) x :=
      (coordCLM 0).hasFDerivAt.add (coordCLM 1).hasFDerivAt
    apply ext_vec3 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hfd.fderiv]
      simp [coordCLM, EuclideanSpace.proj]
  have hW_ne : ∀ x ∈ (univ : Set Vec3), W x ≠ 0 := fun x _ h0 ↦ by
    have := congr_arg (fun v : Vec3 ↦ v 0) h0
    simp [W] at this
  have hgrad_ne : ∀ x ∈ (univ : Set Vec3), gradient h x ≠ 0 := fun x _ h0 ↦ by
    have := congr_arg (fun v : Vec3 ↦ v 0) (h0 ▸ hgrad x)
    simp at this
  have horth : ∀ x ∈ (univ : Set Vec3), ⟪W x, gradient h x⟫ = 0 := fun x _ ↦ by
    rw [hgrad x, inner_vec3]; simp [W]
  have hfi : IsFirstIntegralOn h W univ := ⟨hh_cd.contDiffOn, hW_ne, hgrad_ne, horth⟩
  exact ⟨hfi, hfi.isRegularLevelSurfaceOn isOpen_univ⟩

/-- Equivalence of the characteristic PDE and $\langle \nabla h, \vec{W}\rangle = 0$. -/
theorem isCharacteristicOrthogonalOn_iff_inner_eq_zero (h : Vec3 → ℝ) (W : Vec3 → Vec3)
    (Λ : Set Vec3) :
    IsCharacteristicOrthogonalOn h W Λ ↔ ∀ x ∈ Λ, ⟪gradient h x, W x⟫ = 0 := by
  refine forall₂_congr fun x _ ↦ ?_; rw [inner_vec3]; simp

/-- Derivative of $h \circ \gamma$ along $\gamma' = \vec{W} \circ \gamma$ equals
$\langle \nabla h(\gamma(\varsigma)), \vec{W}(\gamma(\varsigma))\rangle$. -/
theorem hasDerivAt_comp_integralCurve {h : Vec3 → ℝ} {W : Vec3 → Vec3} {γ : ℝ → Vec3} {ς : ℝ}
    (hh : DifferentiableAt ℝ h (γ ς)) (hγ : HasDerivAt γ (W (γ ς)) ς) :
    HasDerivAt (h ∘ γ) ⟪gradient h (γ ς), W (γ ς)⟫ ς := by
  have hf := hh.hasFDerivAt.comp_hasDerivAt ς hγ; rwa [← inner_gradient_left] at hf

/-- Along an integral curve $\gamma' = \vec{W} \circ \gamma$ on $(a, b)$, orthogonality
$\langle \nabla h(\gamma(\varsigma)), \vec{W}(\gamma(\varsigma))\rangle = 0$ holds iff
$h \circ \gamma$ is constant on $(a, b)$. -/
theorem orthogonal_along_integralCurve_iff_const {h : Vec3 → ℝ} {W : Vec3 → Vec3}
    {γ : ℝ → Vec3} {a b : ℝ} (hh : ∀ ς ∈ Ioo a b, DifferentiableAt ℝ h (γ ς))
    (hγ : ∀ ς ∈ Ioo a b, HasDerivAt γ (W (γ ς)) ς) :
    (∀ ς ∈ Ioo a b, ⟪gradient h (γ ς), W (γ ς)⟫ = 0) ↔
      ∀ ς₁ ∈ Ioo a b, ∀ ς₂ ∈ Ioo a b, h (γ ς₁) = h (γ ς₂) := by
  refine ⟨fun horth ς₁ h₁ ς₂ h₂ ↦ ?_, fun hconst ς hς ↦ ?_⟩
  · have hderiv : ∀ ς ∈ Ioo a b, HasDerivWithinAt (h ∘ γ) 0 (Ioo a b) ς := fun ς hς ↦ by
      have hd := hasDerivAt_comp_integralCurve (hh ς hς) (hγ ς hς)
      rw [horth ς hς] at hd; exact hd.hasDerivWithinAt
    exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun ς hς ↦ (hderiv ς hς).differentiableWithinAt)
      (fun ς hς ↦ by
        rw [(hderiv ς hς).hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hς)]
        ext; simp) h₁ h₂
  · have hev : (h ∘ γ) =ᶠ[𝓝 ς] fun _ ↦ h (γ ς) := by
      filter_upwards [isOpen_Ioo.mem_nhds hς] with τ hτ using hconst τ hτ ς hς
    exact (hasDerivAt_comp_integralCurve (hh ς hς) (hγ ς hς)).unique
      ((hasDerivAt_const ς (h (γ ς))).congr_of_eventuallyEq hev)

/-- Along an integral curve $\gamma' = \vec{W} \circ \gamma$ on $(a, b)$, remaining in an
equipotential surface $h(x) = C$ implies $\langle \nabla h, \vec{W}\rangle = 0$; conversely, under
characteristic orthogonality in $\Lambda$, any integral curve in $\Lambda$ meeting an equipotential
surface remains on it. -/
theorem orthogonal_along_equipotential_curve {h : Vec3 → ℝ} {W : Vec3 → Vec3} {Λ : Set Vec3}
    {γ : ℝ → Vec3} {a b C : ℝ} (hh : ∀ ς ∈ Ioo a b, DifferentiableAt ℝ h (γ ς))
    (hγ : ∀ ς ∈ Ioo a b, HasDerivAt γ (W (γ ς)) ς) :
    ((∀ ς ∈ Ioo a b, γ ς ∈ equipotentialSurface h Λ C) →
      ∀ ς ∈ Ioo a b, ⟪gradient h (γ ς), W (γ ς)⟫ = 0) ∧
    (IsCharacteristicOrthogonalOn h W Λ → (∀ ς ∈ Ioo a b, γ ς ∈ Λ) →
      (∃ ς₀ ∈ Ioo a b, γ ς₀ ∈ equipotentialSurface h Λ C) →
      ∀ ς ∈ Ioo a b, γ ς ∈ equipotentialSurface h Λ C) := by
  refine ⟨fun hmem ↦ (orthogonal_along_integralCurve_iff_const hh hγ).mpr fun ς₁ h₁ ς₂ h₂ ↦ ?_,
    fun horth hΛ ⟨ς₀, hς₀, hmem₀⟩ ς hς ↦ ?_⟩
  · rw [(hmem ς₁ h₁).2, (hmem ς₂ h₂).2]
  · have hinner : ∀ τ ∈ Ioo a b, ⟪gradient h (γ τ), W (γ τ)⟫ = 0 := fun τ hτ ↦
      (isCharacteristicOrthogonalOn_iff_inner_eq_zero h W Λ).mp horth (γ τ) (hΛ τ hτ)
    exact ⟨hΛ ς hς,
      ((orthogonal_along_integralCurve_iff_const hh hγ).mp hinner ς hς ς₀ hς₀).trans hmem₀.2⟩

/-- Orthogonality $\langle \nabla h(x), w\rangle = 0$ holds automatically when $\nabla h(x) = 0$. -/
theorem inner_gradient_eq_zero_of_eq_zero {h : Vec3 → ℝ} {x : Vec3} (hx : gradient h x = 0)
    (w : Vec3) : ⟪gradient h x, w⟫ = 0 := by simp [hx]

/-- A critical point of a scalar potential $h : \mathbb{R}^n \to \mathbb{R}$ in $\Lambda$:
$x \in \Lambda$, $h$ is differentiable at $x$, and $\nabla h(x) = 0$. -/
@[expose] def IsCriticalPointOn {n : ℕ} (h : SpaceN n → ℝ) (Λ : Set (SpaceN n)) (x : SpaceN n) :
    Prop :=
  x ∈ Λ ∧ DifferentiableAt ℝ h x ∧ gradient h x = 0

/-- The critical set $\{x \in \Lambda \mid \nabla h(x) = 0\}$ of differentiable points of $h$
in $\Lambda$. -/
@[expose] def criticalSetOn {n : ℕ} (h : SpaceN n → ℝ) (Λ : Set (SpaceN n)) : Set (SpaceN n) :=
  {x ∈ Λ | DifferentiableAt ℝ h x ∧ gradient h x = 0}

/-- Coordinate characterization of `IsCriticalPointOn`. -/
theorem isCriticalPointOn_iff_forall_partialDeriv {n : ℕ} (h : SpaceN n → ℝ)
    (Λ : Set (SpaceN n)) (x : SpaceN n) :
    IsCriticalPointOn h Λ x ↔
      x ∈ Λ ∧ DifferentiableAt ℝ h x ∧ ∀ i : Fin n, partialDeriv i h x = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; rw [PiLp.ext_iff]; simp

/-- At any critical point of a solution $h$ of the expanded continuity equation where
$\phi(x) \ne 0$, the Laplacian vanishes ($\Delta h(x) = 0$). -/
theorem laplacian_eq_zero_of_isCriticalPointOn {ϕ h : Vec3 → ℝ} {Λ : Set Vec3} {x : Vec3}
    (heq : IsExpandedContinuityPotentialOn ϕ h Λ) (hcrit : IsCriticalPointOn h Λ x)
    (hϕ : ϕ x ≠ 0) : (Laplacian.laplacian h) x = 0 := by
  obtain ⟨hx, _, hp⟩ := (isCriticalPointOn_iff_forall_partialDeriv h Λ x).mp hcrit
  have h0 := heq x hx; rw [hp 0, hp 1, hp 2] at h0; simp only [mul_zero, add_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left hϕ

/-! ### 6. Degenerate Critical/Jacobian Points and 2D Holomorphic Invariants -/

/-- Degenerate critical point of $h$ in $\Lambda$: $x$ is a critical point of $h$,
$\nabla h$ is differentiable at $x$, and $\det \mathbf{H}(h)(x) = 0$. -/
@[expose] def IsDegenerateCriticalPointOn {n : ℕ} (h : SpaceN n → ℝ) (Λ : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  IsCriticalPointOn h Λ x ∧ DifferentiableAt ℝ (gradient h) x ∧ (hessianMatrix h x).det = 0

/-- Nondegenerate critical point of $h$ in $\Lambda$: $x$ is a critical point of $h$,
$\nabla h$ is differentiable at $x$, and $\det \mathbf{H}(h)(x) \ne 0$. -/
@[expose] def IsNondegenerateCriticalPointOn {n : ℕ} (h : SpaceN n → ℝ) (Λ : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  IsCriticalPointOn h Λ x ∧ DifferentiableAt ℝ (gradient h) x ∧ (hessianMatrix h x).det ≠ 0

/-- Degenerate point of $\mathbf{J}(\vec{V})$ in $\Lambda$: $\vec{V}$ is differentiable at $x$
and $\det \mathbf{J}(\vec{V})(x) = 0$. -/
@[expose] def IsDegenerateJacobianPointOn {n : ℕ} (V : SpaceN n → SpaceN n) (Λ : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  x ∈ Λ ∧ DifferentiableAt ℝ V x ∧ (jacobianMatrix V x).det = 0

/-- Nondegenerate point of $\mathbf{J}(\vec{V})$ in $\Lambda$: $\vec{V}$ is differentiable at $x$
and $\det \mathbf{J}(\vec{V})(x) \ne 0$. -/
@[expose] def IsNondegenerateJacobianPointOn {n : ℕ} (V : SpaceN n → SpaceN n) (Λ : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  x ∈ Λ ∧ DifferentiableAt ℝ V x ∧ (jacobianMatrix V x).det ≠ 0

/-- Every degenerate critical point of $h$ in $\Lambda$ is a degenerate point of
$\mathbf{J}(\nabla h)$ in $\Lambda$. -/
theorem IsDegenerateCriticalPointOn.isDegenerateJacobianPointOn_gradient {n : ℕ}
    {h : SpaceN n → ℝ} {Λ : Set (SpaceN n)} {x : SpaceN n}
    (hx : IsDegenerateCriticalPointOn h Λ x) :
    IsDegenerateJacobianPointOn (gradient h) Λ x := ⟨hx.1.1, hx.2.1, hx.2.2⟩

private def complexEmbedCLM : Vec2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coordCLM 0) + Complex.I • (Complex.ofRealCLM.comp (coordCLM 1))

private theorem hasFDerivAt_complexEmbed (f : ℂ → ℂ) (q : Vec2)
    (hf : DifferentiableAt ℂ f (q 0 + q 1 * Complex.I)) :
    HasFDerivAt (fun r : Vec2 ↦ f (r 0 + r 1 * Complex.I))
      (((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv f (q 0 + q 1 * Complex.I))).restrictScalars ℝ).comp complexEmbedCLM) q := by
  have hembed : (fun r : Vec2 ↦ (r 0 : ℂ) + (r 1 : ℂ) * Complex.I) = complexEmbedCLM := by
    funext r; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj, mul_comm]
  have hf_real := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hzq : (q 0 : ℂ) + (q 1 : ℂ) * Complex.I = complexEmbedCLM q := congr_fun hembed q
  rw [hzq] at hf_real
  simpa only [Function.comp_def, ← hembed] using hf_real.comp q complexEmbedCLM.hasFDerivAt

/-- Planar potential velocity field $(\mathrm{Re}\,f(x + i y), -\mathrm{Im}\,f(x + i y))$. -/
def planarHolomorphicField (f : ℂ → ℂ) (p : Vec2) : Vec2 :=
  vec2 (f (p 0 + p 1 * Complex.I)).re (-(f (p 0 + p 1 * Complex.I)).im)

/-- Unfolding lemma for `planarHolomorphicField`. -/
theorem planarHolomorphicField_def (f : ℂ → ℂ) (p : Vec2) :
    planarHolomorphicField f p =
      vec2 (f (p 0 + p 1 * Complex.I)).re (-(f (p 0 + p 1 * Complex.I)).im) := by rfl

/-- For complex-differentiable $f : \mathbb{C} \to \mathbb{C}$ at $z = p_0 + i p_1$,
`planarHolomorphicField f` has $\mathrm{tr}\,\mathbf{J} = 0$ and
$\det \mathbf{J} = -|f'(z)|^2 \le 0$. -/
theorem planarHolomorphicField_invariants {f : ℂ → ℂ} {p : Vec2}
    (hf : DifferentiableAt ℂ f (p 0 + p 1 * Complex.I)) :
    (jacobianMatrix (planarHolomorphicField f) p).trace = 0 ∧
      (jacobianMatrix (planarHolomorphicField f) p).det =
        -‖deriv f (p 0 + p 1 * Complex.I)‖ ^ 2 ∧
      (jacobianMatrix (planarHolomorphicField f) p).det ≤ 0 := by
  let z : ℂ := p 0 + p 1 * Complex.I
  have hcomp := hasFDerivAt_complexEmbed f p hf
  have hre : HasFDerivAt (fun q : Vec2 ↦ (f (q 0 + q 1 * Complex.I)).re) _ p :=
    Complex.reCLM.hasFDerivAt.comp p hcomp
  have him : HasFDerivAt (fun q : Vec2 ↦ -(f (q 0 + q 1 * Complex.I)).im) _ p :=
    (-Complex.imCLM).hasFDerivAt.comp p hcomp
  have hj00 : jacobianMatrix (planarHolomorphicField f) p 0 0 = (deriv f z).re := by
    rw [jacobianMatrix_apply, partialDeriv_def]
    dsimp only [planarHolomorphicField, vec2_apply_zero]
    rw [hre.fderiv]; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj]; rfl
  have hj01 : jacobianMatrix (planarHolomorphicField f) p 0 1 = -(deriv f z).im := by
    rw [jacobianMatrix_apply, partialDeriv_def]
    dsimp only [planarHolomorphicField, vec2_apply_zero]
    rw [hre.fderiv]; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj]; rfl
  have hj10 : jacobianMatrix (planarHolomorphicField f) p 1 0 = -(deriv f z).im := by
    rw [jacobianMatrix_apply, partialDeriv_def]; dsimp only [planarHolomorphicField, vec2_apply_one]
    rw [him.fderiv]; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj]; rfl
  have hj11 : jacobianMatrix (planarHolomorphicField f) p 1 1 = -(deriv f z).re := by
    rw [jacobianMatrix_apply, partialDeriv_def]; dsimp only [planarHolomorphicField, vec2_apply_one]
    rw [him.fderiv]; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj]; rfl
  have htr : (jacobianMatrix (planarHolomorphicField f) p).trace = 0 := by
    rw [Matrix.trace_fin_two, hj00, hj11]; ring
  have hdet : (jacobianMatrix (planarHolomorphicField f) p).det = -‖deriv f z‖ ^ 2 := by
    rw [Matrix.det_fin_two, hj00, hj01, hj10, hj11, Complex.sq_norm, Complex.normSq_apply]; ring
  exact ⟨htr, hdet, by rw [hdet]; linarith [sq_nonneg ‖deriv f z‖]⟩

private theorem planarHolomorphicPotential_grad_differentiableAt {W : ℂ → ℂ} {p : Vec2}
    (hW : ∀ᶠ z in 𝓝 (p 0 + p 1 * Complex.I), DifferentiableAt ℂ W z) :
    DifferentiableAt ℝ (gradient fun q : Vec2 ↦ (W (q 0 + q 1 * Complex.I)).re) p := by
  let h : Vec2 → ℝ := fun q ↦ (W (q 0 + q 1 * Complex.I)).re
  have hW' : DifferentiableAt ℂ (deriv W) (p 0 + p 1 * Complex.I) :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr hW).deriv.differentiableAt
  have hcont : Continuous (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) := by
    have hembed : (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) = complexEmbedCLM := by
      funext q; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj, mul_comm]
    rw [hembed]; exact complexEmbedCLM.continuous
  have hgrad_ev : gradient h =ᶠ[𝓝 p] planarHolomorphicField (deriv W) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hW] with q hq
    have hre : HasFDerivAt h _ q :=
      Complex.reCLM.hasFDerivAt.comp q (hasFDerivAt_complexEmbed W q hq)
    apply ext_vec2 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hre.fderiv]
      simp [planarHolomorphicField, complexEmbedCLM, coordCLM, EuclideanSpace.proj]
  have hcomp' := hasFDerivAt_complexEmbed (deriv W) p hW'
  have hre' : DifferentiableAt ℝ (fun q : Vec2 ↦ (deriv W (q 0 + q 1 * Complex.I)).re) p :=
    (Complex.reCLM.hasFDerivAt.comp p hcomp').differentiableAt
  have him' : DifferentiableAt ℝ (fun q : Vec2 ↦ -(deriv W (q 0 + q 1 * Complex.I)).im) p :=
    ((-Complex.imCLM).hasFDerivAt.comp p hcomp').differentiableAt
  have hplan_eq : planarHolomorphicField (deriv W) = fun q : Vec2 ↦
      (deriv W (q 0 + q 1 * Complex.I)).re • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(deriv W (q 0 + q 1 * Complex.I)).im) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext q; apply ext_vec2 <;> simp [planarHolomorphicField, EuclideanSpace.single]
  have hplan_diff : DifferentiableAt ℝ (planarHolomorphicField (deriv W)) p := by
    rw [hplan_eq]; exact (hre'.smul_const _).add (him'.smul_const _)
  exact hplan_diff.congr_of_eventuallyEq hgrad_ev

/-- For a 2D holomorphic potential $W : \mathbb{C} \to \mathbb{C}$ near $z = p_0 + i p_1$, the real
potential $h(x, y) = \mathrm{Re}\,W(x + i y)$ has $\det \mathbf{H}(h)(p) = -|W''(z)|^2$, so a
critical point $p \in \Lambda$ is nondegenerate iff $W''(z) \ne 0$. -/
theorem planarHolomorphicPotential_nondegenerate {W : ℂ → ℂ} {Λ : Set Vec2} {p : Vec2}
    (hW : ∀ᶠ z in 𝓝 (p 0 + p 1 * Complex.I), DifferentiableAt ℂ W z) :
    let h : Vec2 → ℝ := fun q ↦ (W (q 0 + q 1 * Complex.I)).re
    (hessianMatrix h p).det = -‖deriv (deriv W) (p 0 + p 1 * Complex.I)‖ ^ 2 ∧
      (IsCriticalPointOn h Λ p →
        (IsNondegenerateCriticalPointOn h Λ p ↔ deriv (deriv W) (p 0 + p 1 * Complex.I) ≠ 0)) := by
  intro h
  have hW' : DifferentiableAt ℂ (deriv W) (p 0 + p 1 * Complex.I) :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr hW).deriv.differentiableAt
  have hcont : Continuous (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) := by
    have hembed : (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) = complexEmbedCLM := by
      funext q; simp [complexEmbedCLM, coordCLM, EuclideanSpace.proj, mul_comm]
    rw [hembed]; exact complexEmbedCLM.continuous
  have hgrad_ev : gradient h =ᶠ[𝓝 p] planarHolomorphicField (deriv W) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hW] with q hq
    have hre : HasFDerivAt h _ q :=
      Complex.reCLM.hasFDerivAt.comp q (hasFDerivAt_complexEmbed W q hq)
    apply ext_vec2 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hre.fderiv]
      simp [planarHolomorphicField, complexEmbedCLM, coordCLM, EuclideanSpace.proj]
  have hhess : hessianMatrix h p = jacobianMatrix (planarHolomorphicField (deriv W)) p := by
    ext l m
    change jacobianMatrix (gradient h) p l m =
      jacobianMatrix (planarHolomorphicField (deriv W)) p l m
    rw [jacobianMatrix_apply, jacobianMatrix_apply]
    exact partialDeriv_congr_nhds m (hgrad_ev.mono fun _ hq ↦ congr_arg (fun v : Vec2 ↦ v l) hq)
  have hdet : (hessianMatrix h p).det = -‖deriv (deriv W) (p 0 + p 1 * Complex.I)‖ ^ 2 := by
    rw [hhess]; exact (planarHolomorphicField_invariants hW').2.1
  have hgrad_diff : DifferentiableAt ℝ (gradient h) p :=
    planarHolomorphicPotential_grad_differentiableAt hW
  refine ⟨hdet, fun hcrit ↦ ?_⟩
  simp [IsNondegenerateCriticalPointOn, hcrit, hgrad_diff, hdet]

/-- Explicit non-Morse (degenerate) planar holomorphic critical point witness
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 502–512): for the entire holomorphic potential
$W(z) = z^3$, $p = (0, 0)$ is a degenerate critical point of $h(x, y) = \mathrm{Re}\,W(x + i y)$
since $W'(0) = 0$ and $W''(0) = 0$. -/
theorem planarHolomorphicPotential_degenerate_critical_witness :
    let W : ℂ → ℂ := fun z ↦ z ^ 3
    let h : Vec2 → ℝ := fun q ↦ (W (q 0 + q 1 * Complex.I)).re
    (∀ z : ℂ, DifferentiableAt ℂ W z) ∧
      IsCriticalPointOn h univ (vec2 0 0) ∧
      IsDegenerateCriticalPointOn h univ (vec2 0 0) := by
  intro W h
  have hW : ∀ z : ℂ, DifferentiableAt ℂ W z := fun z ↦ differentiableAt_id.pow 3
  have hderiv : deriv W = fun z : ℂ ↦ 3 * z ^ 2 := funext fun z ↦ by
    have hd : HasDerivAt (fun w : ℂ ↦ w ^ 3) (3 * z ^ 2) z := by simpa using (hasDerivAt_pow 3 z)
    exact hd.deriv
  have hderiv2 : deriv (deriv W) 0 = 0 := by
    rw [hderiv]
    have hd : HasDerivAt (fun z : ℂ ↦ 3 * z ^ 2) (3 * (2 * (0 : ℂ) ^ 1)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul 3
    rw [hd.deriv]; simp
  have hre : HasFDerivAt h _ (vec2 0 0) :=
    Complex.reCLM.hasFDerivAt.comp (vec2 0 0) (hasFDerivAt_complexEmbed W (vec2 0 0) (hW _))
  have hgrad0 : gradient h (vec2 0 0) = 0 := by
    have hz0 : (vec2 0 0 0 : ℂ) + (vec2 0 0 1 : ℂ) * Complex.I = (0 : ℂ) := by simp
    have hd0 : deriv W (0 : ℂ) = 0 := by rw [hderiv]; simp
    apply ext_vec2 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hre.fderiv, hz0, hd0]; simp
  have hcrit : IsCriticalPointOn h univ (vec2 0 0) := ⟨trivial, hre.differentiableAt, hgrad0⟩
  have hgrad_diff : DifferentiableAt ℝ (gradient h) (vec2 0 0) :=
    planarHolomorphicPotential_grad_differentiableAt (Filter.Eventually.of_forall hW)
  have hdet : (hessianMatrix h (vec2 0 0)).det = 0 := by
    have hnd := (planarHolomorphicPotential_nondegenerate (Λ := univ) (p := vec2 0 0)
      (Filter.Eventually.of_forall hW)).1
    have hz0 : (vec2 0 0 0 : ℂ) + (vec2 0 0 1 : ℂ) * Complex.I = (0 : ℂ) := by simp
    rw [hnd, hz0, hderiv2, norm_zero]; ring
  exact ⟨hW, hcrit, hcrit, hgrad_diff, hdet⟩

/-! ### 7. Principal Scalar Invariants of $3 \times 3$ Matrices -/

/-- First principal scalar invariant $I_{\mathbf{M}} = \mathrm{tr}\,\mathbf{M}$ of a $3 \times 3$
matrix. -/
@[expose] def invariantI (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := M.trace

/-- Unfolding lemma for `invariantI`. -/
theorem invariantI_def (M : Matrix (Fin 3) (Fin 3) ℝ) : invariantI M = M.trace := by rfl

/-- Second principal scalar invariant of a $3 \times 3$ matrix. -/
@[expose] def invariantII (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1

/-- Unfolding lemma for `invariantII`. -/
theorem invariantII_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    invariantII M =
      M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 0 1 * M 1 0 - M 0 2 * M 2 0 -
        M 1 2 * M 2 1 := by rfl

/-- Third principal scalar invariant $III_{\mathbf{M}} = \det \mathbf{M}$. -/
@[expose] def invariantIII (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := M.det

/-- Unfolding lemma for `invariantIII`. -/
theorem invariantIII_def (M : Matrix (Fin 3) (Fin 3) ℝ) : invariantIII M = M.det := by rfl

/-- Diagonal sum formula $I_{\mathbf{M}} = M_{00} + M_{11} + M_{22}$. -/
theorem invariantI_eq_add_diag (M : Matrix (Fin 3) (Fin 3) ℝ) :
    invariantI M = M 0 0 + M 1 1 + M 2 2 := by
  rw [invariantI, Matrix.trace, Fin.sum_univ_three]; rfl

/-- Symmetric formula for the second principal invariant $II_{\mathbf{M}}$. -/
theorem invariantII_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    invariantII M =
      M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2 := by
  rw [invariantII, hM.apply 0 1, hM.apply 0 2, hM.apply 1 2]; ring

/-- Symmetric formula for the third principal invariant $III_{\mathbf{M}}$. -/
theorem invariantIII_of_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    invariantIII M = M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 -
      M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 := by
  rw [invariantIII, Matrix.det_fin_three, hM.apply 0 1, hM.apply 0 2, hM.apply 1 2]; ring

/-- Characteristic polynomial identity $\chi_{\mathbf{M}}(\lambda) = \lambda^3 - I_{\mathbf{M}}
\lambda^2 + II_{\mathbf{M}} \lambda - III_{\mathbf{M}}$. -/
theorem charpoly_fin_three_eq_invariants (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = Polynomial.X ^ 3 - Polynomial.C (invariantI M) * Polynomial.X ^ 2 +
      Polynomial.C (invariantII M) * Polynomial.X - Polynomial.C (invariantIII M) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, invariantI_eq_add_diag, invariantII, invariantIII,
    Matrix.det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), map_add, map_sub, map_mul]
  ring

/-- Vieta's formulas for $I_{\mathbf{M}}, II_{\mathbf{M}}, III_{\mathbf{M}}$ in terms of the real
eigenvalues of a symmetric $3 \times 3$ matrix. -/
theorem invariants_eq_vieta_eigenvalues {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian) :
    invariantI M = hM.eigenvalues 0 + hM.eigenvalues 1 + hM.eigenvalues 2 ∧
      invariantII M = hM.eigenvalues 0 * hM.eigenvalues 1 + hM.eigenvalues 0 * hM.eigenvalues 2 +
        hM.eigenvalues 1 * hM.eigenvalues 2 ∧
      invariantIII M = hM.eigenvalues 0 * hM.eigenvalues 1 * hM.eigenvalues 2 := by
  have hcp := hM.charpoly_eq
  rw [charpoly_fin_three_eq_invariants, Fin.prod_univ_three] at hcp
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hcp
  have hexp : (Polynomial.X - Polynomial.C (hM.eigenvalues 0)) *
        (Polynomial.X - Polynomial.C (hM.eigenvalues 1)) *
        (Polynomial.X - Polynomial.C (hM.eigenvalues 2)) =
      Polynomial.X ^ 3 -
        Polynomial.C (hM.eigenvalues 0 + hM.eigenvalues 1 + hM.eigenvalues 2) * Polynomial.X ^ 2 +
        Polynomial.C (hM.eigenvalues 0 * hM.eigenvalues 1 + hM.eigenvalues 0 * hM.eigenvalues 2 +
          hM.eigenvalues 1 * hM.eigenvalues 2) * Polynomial.X -
        Polynomial.C (hM.eigenvalues 0 * hM.eigenvalues 1 * hM.eigenvalues 2) := by
    simp only [map_add, map_mul]; ring
  rw [hexp] at hcp
  have hc2 := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 2) hcp
  have hc1 := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 1) hcp
  have hc0 := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 0) hcp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0; exact ⟨by linarith, by linarith, by linarith⟩

/-- Non-vacuity witness for transverse potentials (`IsTransversePotentialOn`): on the open
off-axis domain $\Lambda = \{x \in \mathbb{R}^3 \mid 0 < x_1 \land 0 < x_2\}$, the non-constant
harmonic potential $h(x_0, x_1, x_2) = x_1^2 - x_2^2$ satisfies `IsTransversePotentialOn h Λ`,
while $h(0, 2, 1) \ne h(0, 3, 1)$. -/
theorem isTransversePotentialOn_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
    let h : Vec3 → ℝ := fun x ↦ x 1 ^ 2 - x 2 ^ 2
    IsOpen Λ ∧ Λ.Nonempty ∧ IsTransversePotentialOn h Λ ∧
      h (vec3 0 2 1) ≠ h (vec3 0 3 1) := by
  intro Λ h
  have hΛ_open : IsOpen Λ :=
    (isOpen_lt continuous_const (coordCLM 1).continuous).inter
      (isOpen_lt continuous_const (coordCLM 2).continuous)
  have hΛ_ne : Λ.Nonempty := ⟨vec3 0 1 1, by simp [Λ]⟩
  have htrans : IsTransversePotentialOn h Λ := fun x _ ↦ by
    have h1 : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2) (x 1 • coordCLM 1 + x 1 • coordCLM 1) x := by
      simp only [sq]; exact (coordCLM 1).hasFDerivAt.mul (coordCLM 1).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Vec3 ↦ y 2 ^ 2) (x 2 • coordCLM 2 + x 2 • coordCLM 2) x := by
      simp only [sq]; exact (coordCLM 2).hasFDerivAt.mul (coordCLM 2).hasFDerivAt
    have hp : HasFDerivAt h
        ((x 1 • coordCLM 1 + x 1 • coordCLM 1) - (x 2 • coordCLM 2 + x 2 • coordCLM 2)) x :=
      h1.sub h2
    rw [partialDeriv_def, hp.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hne : h (vec3 0 2 1) ≠ h (vec3 0 3 1) := by
    dsimp only [h]
    simp only [vec3_apply_one, vec3_apply_two]
    norm_num
  exact ⟨hΛ_open, hΛ_ne, htrans, hne⟩

/-- Non-vacuity witness for nondegenerate critical points (`IsNondegenerateCriticalPointOn`) and
nondegenerate Jacobian points (`IsNondegenerateJacobianPointOn`): on the open first quadrant
$\Lambda = \{q \in \mathbb{R}^2 \mid 0 < q_0 \land 0 < q_1\}$, for the holomorphic potential
$W(z) = (z - (1 + i))^2 / 2$, the scalar potential $h(x, y) = \mathrm{Re}\,W(x + i y)$ has a
nondegenerate critical point at $p = (1, 1) \in \Lambda$ with $W'(1 + i) = 0$ and
$W''(1 + i) = 1 \ne 0$, giving both `IsNondegenerateCriticalPointOn h Λ p` and
`IsNondegenerateJacobianPointOn (gradient h) Λ p`. -/
theorem isNondegenerateCritical_and_jacobianPointOn_witness :
    let z₀ : ℂ := 1 + Complex.I
    let W : ℂ → ℂ := fun z ↦ (z - z₀) ^ 2 / 2
    let h : Vec2 → ℝ := fun q ↦ (W (q 0 + q 1 * Complex.I)).re
    let Λ : Set Vec2 := {q : Vec2 | 0 < q 0 ∧ 0 < q 1}
    let p : Vec2 := vec2 1 1
    IsOpen Λ ∧ p ∈ Λ ∧ IsCriticalPointOn h Λ p ∧
      IsNondegenerateCriticalPointOn h Λ p ∧
      IsNondegenerateJacobianPointOn (gradient h) Λ p := by
  intro z₀ W h Λ p
  have hΛ_open : IsOpen Λ :=
    (isOpen_lt continuous_const (coordCLM 0).continuous).inter
      (isOpen_lt continuous_const (coordCLM 1).continuous)
  have hp_mem : p ∈ Λ := ⟨by simp [p], by simp [p]⟩
  have hW : ∀ z : ℂ, DifferentiableAt ℂ W z := fun z ↦
    ((differentiableAt_id.sub (differentiableAt_const z₀)).pow 2).div_const 2
  have hderiv1 : ∀ z : ℂ, deriv W z = z - z₀ := fun z ↦ by
    have hs : HasDerivAt (fun w : ℂ ↦ w - z₀) 1 z := (hasDerivAt_id' z).sub_const z₀
    have hd : HasDerivAt (fun w : ℂ ↦ (w - z₀) ^ 2 / 2) (z - z₀) z := by
      simpa using ((hs.pow 2).div_const 2).congr_deriv (by ring)
    exact hd.deriv
  have hderiv2 : deriv (deriv W) (p 0 + p 1 * Complex.I) = 1 := by
    rw [show deriv W = fun z : ℂ ↦ z - z₀ from funext hderiv1]
    exact ((hasDerivAt_id' _).sub_const z₀).deriv
  have hz_p : (p 0 : ℂ) + (p 1 : ℂ) * Complex.I = z₀ := by
    simp [p, z₀]
  have hre : HasFDerivAt h _ p :=
    Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_complexEmbed W p (hW _))
  have hgrad_p : gradient h p = 0 := by
    have hd_p : deriv W ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) = 0 := by
      rw [hderiv1, hz_p, sub_self]
    apply ext_vec2 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hre.fderiv, hd_p]; simp
  have hcrit : IsCriticalPointOn h Λ p := ⟨hp_mem, hre.differentiableAt, hgrad_p⟩
  have hnd := (planarHolomorphicPotential_nondegenerate (Λ := Λ) (p := p)
    (Filter.Eventually.of_forall hW)).2 hcrit
  have hnondeg : IsNondegenerateCriticalPointOn h Λ p :=
    hnd.mpr (by rw [hderiv2]; exact one_ne_zero)
  have hjac : IsNondegenerateJacobianPointOn (gradient h) Λ p :=
    ⟨hp_mem, hnondeg.2.1, hnondeg.2.2⟩
  exact ⟨hΛ_open, hp_mem, hcrit, hnondeg, hjac⟩

/-- Disproof of Remark 2 (`Bryukhov-arXiv-15Sep26-3D.tex:509-512`, `arXiv:2412.19536v2`):
Remark 2 claims that only non-Morse (degenerate) critical points exist for holomorphic potentials
in the complex plane. For the entire holomorphic potential $W(z) = (z - (1 + i))^2 / 2$ on the
simply connected open quadrant $\Lambda = \{q \in \mathbb{R}^2 \mid 0 < q_0 \land 0 < q_1\}$,
$h(x, y) = \mathrm{Re}\,W(x + i y)$ has a Morse (nondegenerate) critical point at $p = (1, 1)$
with $\det \mathbf{H}(h)(1, 1) = -1 \ne 0$. -/
theorem not_planarHolomorphicPotential_always_nonMorse :
    ¬ (∀ (W : ℂ → ℂ) (Λ : Set Vec2) (p : Vec2),
        (∀ z : ℂ, DifferentiableAt ℂ W z) → IsOpen Λ → IsSimplyConnected Λ →
        let h : Vec2 → ℝ := fun q ↦ (W (q 0 + q 1 * Complex.I)).re
        IsCriticalPointOn h Λ p → IsDegenerateCriticalPointOn h Λ p) := by
  intro hall
  let z₀ : ℂ := 1 + Complex.I
  let W : ℂ → ℂ := fun z ↦ (z - z₀) ^ 2 / 2
  let Λ : Set Vec2 := {q : Vec2 | 0 < q 0 ∧ 0 < q 1}
  let p : Vec2 := vec2 1 1
  have hW : ∀ z : ℂ, DifferentiableAt ℂ W z := fun z ↦
    ((differentiableAt_id.sub (differentiableAt_const z₀)).pow 2).div_const 2
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨?_, ?_⟩
    · change 0 < a * x 0 + b * y 0
      rcases ha.lt_or_eq with ha_pos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb hy.1.le)
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy.1
    · change 0 < a * x 1 + b * y 1
      rcases ha.lt_or_eq with ha_pos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.2) (mul_nonneg hb hy.2.le)
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy.2
  obtain ⟨hΛ_open, hp_mem, hcrit, hnondeg, _⟩ := isNondegenerateCritical_and_jacobianPointOn_witness
  have hsc : IsSimplyConnected Λ := hconv.isSimplyConnected ⟨p, hp_mem⟩
  have hdeg := hall W Λ p hW hΛ_open hsc hcrit
  exact hnondeg.2.2 hdeg.2.2

/-- For any $C^2$ scalar potential $h : \mathbb{R}^n \to \mathbb{R}$, the trace of the Hessian
matrix equals the Laplacian: $\mathrm{tr}\,\mathbf{H}(h)(x) = \Delta h(x)$. -/
theorem hessianMatrix_trace_eq_laplacian {n : ℕ} {h : SpaceN n → ℝ} {x : SpaceN n}
    (hh : ContDiffAt ℝ 2 h x) : (hessianMatrix h x).trace = (Laplacian.laplacian h) x := by
  rw [Matrix.trace, laplacian_eq_sum_second_partialDeriv hh]
  exact Finset.sum_congr rfl fun i _ ↦ hessianMatrix_apply h x i i

/-- Harmonic Hessian trace-zero and eigenvalue sign-opposition property
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 580–585): if $h$ is $C^2$ and harmonic at $x$
($\Delta h(x) = 0$), then $\mathrm{tr}\,\mathbf{H}(h)(x) = 0$ and the real eigenvalues of
$\mathbf{H}(h)(x)$ sum to zero; hence $\mathbf{H}(h)(x)$ cannot have all eigenvalues strictly of
one sign, and has a positive eigenvalue iff it has a negative eigenvalue. -/
theorem harmonic_hessian_trace_zero_and_eigenvalues {n : ℕ} {h : SpaceN n → ℝ} {x : SpaceN n}
    (hh : ContDiffAt ℝ 2 h x) (hlap : (Laplacian.laplacian h) x = 0) :
    let hH : (hessianMatrix h x).IsHermitian := hessianMatrix_isHermitian hh
    (hessianMatrix h x).trace = 0 ∧
      (∑ i : Fin n, hH.eigenvalues i = 0) ∧
      ((∀ i : Fin n, 0 ≤ hH.eigenvalues i) → ∀ i : Fin n, hH.eigenvalues i = 0) ∧
      ((∀ i : Fin n, hH.eigenvalues i ≤ 0) → ∀ i : Fin n, hH.eigenvalues i = 0) ∧
      ((∃ i : Fin n, 0 < hH.eigenvalues i) ↔ (∃ j : Fin n, hH.eigenvalues j < 0)) := by
  intro hH
  have htr : (hessianMatrix h x).trace = 0 := (hessianMatrix_trace_eq_laplacian hh).trans hlap
  have hsum : ∑ i : Fin n, hH.eigenvalues i = 0 := by
    have ht := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    exact ht.symm.trans htr
  have hnonneg : (∀ i : Fin n, 0 ≤ hH.eigenvalues i) → ∀ i : Fin n, hH.eigenvalues i = 0 := by
    intro hpos i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpos j).mp hsum i (Finset.mem_univ i)
  have hnonpos : (∀ i : Fin n, hH.eigenvalues i ≤ 0) → ∀ i : Fin n, hH.eigenvalues i = 0 := by
    intro hneg i
    have hsum_neg : ∑ j : Fin n, (-hH.eigenvalues j) = 0 := by
      simp [Finset.sum_neg_distrib, hsum]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      neg_nonneg.mpr (hneg j)).mp hsum_neg i (Finset.mem_univ i))
  refine ⟨htr, hsum, hnonneg, hnonpos, ?_⟩
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · by_contra! hge
    exact hi.ne' (hnonneg hge i)
  · by_contra! hle
    exact hj.ne (hnonpos hle j)

end Papers.arxiv_2412_19536
