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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_19536.Preliminaries
public import Papers.arxiv_2412_19536.PreliminariesPotential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Autonomous Systems, Gradient Systems, and Meridian Projections

This module formalizes autonomous ODE systems, equilibria, Jacobi multipliers, hyperbolicity,
smooth gradient systems, Chetayev multi-parameter bifurcation degeneracy, Kozlov's instability
degree, quaternionic monomial and polynomial fields, gradient ODE equivalences, and openness of
meridian projections (`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` Section 2.3,
lines 590–785; `instabilityDegree` at Section 4, lines 1313–1316), under standard Lean axioms.

## Main declarations

* `IsSmoothAutonomousOn`, `IsEquilibriumOn`, `IsRegularPointOn`, `equilibriaSetOn`,
  `IsJacobiMultiplierOn`, `linearizationMatrix`, `IsDegenerateEquilibriumOn`,
  `IsNondegenerateEquilibriumOn`, `IsAutonomousHyperbolicEquilibriumOn`,
  `IsAutonomousNonhyperbolicEquilibriumOn`, `IsHyperbolicEquilibriumOn`,
  `IsNonhyperbolicEquilibriumOn`, `IsMultiParamHyperbolicEquilibriumOn`,
  `IsMultiParamNonhyperbolicEquilibriumOn`, `IsSmoothGradientSystemOn`,
  `isAutonomousNonhyperbolicEquilibriumOn_iff_not_hyperbolic`,
  `isNonhyperbolicEquilibriumOn_iff_not_hyperbolic`: autonomous and gradient systems on
  $\mathbb{R}^n$, Jacobi multipliers, equilibria, linearization, and hyperbolicity.
* `quatMonomialField`, `quatComplexPolyField`: homogeneous quaternionic monomial and complex
  polynomial vector fields.
* `instabilityDegree`, `roots_complex_charpoly_real_of_isHermitian`,
  `instabilityDegree_eq_card_pos_eigenvalues`, `nonhyperbolic_iff_degenerate_of_gradient_auton`,
  `isSmoothGradientSystemOn_eigenvalues_real_and_nonhyperbolic_iff_degenerate`,
  `nonhyperbolic_iff_degenerate_of_gradient`, `multiParam_negGradient_nonhyperbolic_iff_degenerate`:
  Kozlov instability degree, spectral reality for symmetric Jacobians, gradient equilibrium
  equivalences, and Chetayev multi-parameter degeneracy.
* `quatConjGradient`, `star_quatConjGradient`, `hasDerivAt_reducedQuat_iff_gradient`,
  `isOpen_image_vec2_cylRho`, `isSmoothAutonomous_regular_nondegenerateEquilibrium_witness`,
  `isMultiParamHyperbolicEquilibriumOn_witness`, `isJacobiMultiplier_and_chetayev_witness`:
  conjugated reduced-quaternion gradient ODE equivalence, openness of meridian projections off
  the $x_0$-axis, and non-vacuity witnesses.
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def reducedQuatCLM : Vec3 →L[ℝ] Quaternion ℝ :=
  LinearMap.mkContinuous
    { toFun := reducedQuat
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }
    1 (fun x ↦ by change ‖reducedQuat x‖ ≤ 1 * ‖x‖; simp)

private def vec3OfQuatCLM : Quaternion ℝ →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := vec3OfQuat
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun c q ↦ by ext <;> simp }
    1 (fun q ↦ by
      change ‖vec3OfQuat q‖ ≤ 1 * ‖q‖
      have hle : ‖vec3OfQuat q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [norm_sq_vec3, sq (‖q‖), ← Quaternion.normSq_eq_norm_mul_self,
          ← Quaternion.inner_self, Quaternion.inner_def, re_mul_star_quat]
        simp only [vec3OfQuat_apply_zero, vec3OfQuat_apply_one, vec3OfQuat_apply_two]
        linarith [sq_nonneg q.imK]
      rw [one_mul]; nlinarith [norm_nonneg (vec3OfQuat q), norm_nonneg q])

/-! ### Autonomous Systems, Equilibria, Hyperbolicity, Index, and Instability Degree -/

/-- A smooth ($C^1$) autonomous vector field $\vec{Q}$ on $\Omega \subset \mathbb{R}^n$. -/
def IsSmoothAutonomousOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n)) : Prop :=
  ContDiffOn ℝ 1 Q Ω

/-- Unfolding lemma for `IsSmoothAutonomousOn`. -/
theorem isSmoothAutonomousOn_def {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n)) :
    IsSmoothAutonomousOn Q Ω ↔ ContDiffOn ℝ 1 Q Ω := by exact Iff.rfl

/-- Equilibrium point of $\dot{x} = \vec{Q}(x)$ in $\Omega$: $x \in \Omega$ and $\vec{Q}(x) = 0$. -/
@[expose] def IsEquilibriumOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  x ∈ Ω ∧ Q x = 0

/-- Regular point of $\dot{x} = \vec{Q}(x)$ in $\Omega$: $x \in \Omega$ and $\vec{Q}(x) \ne 0$. -/
def IsRegularPointOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  x ∈ Ω ∧ Q x ≠ 0

/-- Unfolding lemma for `IsRegularPointOn`. -/
theorem isRegularPointOn_def {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n))
    (x : SpaceN n) : IsRegularPointOn Q Ω x ↔ x ∈ Ω ∧ Q x ≠ 0 := by exact Iff.rfl

/-- Set of equilibria $\{x \in \Omega \mid \vec{Q}(x) = 0\}$ of $\vec{Q}$ in $\Omega$. -/
@[expose] def equilibriaSetOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n)) :
    Set (SpaceN n) :=
  {x ∈ Ω | Q x = 0}

/-- Unfolding lemma for `equilibriaSetOn`. -/
theorem equilibriaSetOn_def {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n)) :
    equilibriaSetOn Q Ω = {x ∈ Ω | Q x = 0} := by rfl

/-- Membership characterization for `equilibriaSetOn`. -/
@[simp, grind =] theorem mem_equilibriaSetOn_iff {n : ℕ} (Q : SpaceN n → SpaceN n)
    (Ω : Set (SpaceN n)) (x : SpaceN n) :
    x ∈ equilibriaSetOn Q Ω ↔ x ∈ Ω ∧ Q x = 0 := by exact Iff.rfl

/-- Jacobi multiplier for $\dot{x} = \vec{V}(x)$ on $\Omega \subset \mathbb{R}^n$
(Definition 14, `Bryukhov-arXiv-15Sep26-3D.tex` lines 630–637): a $C^1$ function $M > 0$ on
$\Omega$ solving $\sum_{i=1}^n \partial_i (M V_i) = 0$. -/
@[expose] def IsJacobiMultiplierOn {n : ℕ} (M : SpaceN n → ℝ) (V : SpaceN n → SpaceN n)
    (Ω : Set (SpaceN n)) : Prop :=
  ContDiffOn ℝ 1 M Ω ∧ (∀ x ∈ Ω, 0 < M x) ∧ ∀ x ∈ Ω, divN (fun y ↦ M y • V y) x = 0

/-- Three-dimensional specialization of `IsJacobiMultiplierOn` in terms of `div3`. -/
theorem isJacobiMultiplierOn_vec3_iff (M : Vec3 → ℝ) (V : Vec3 → Vec3) (Ω : Set Vec3) :
    IsJacobiMultiplierOn M V Ω ↔
      ContDiffOn ℝ 1 M Ω ∧ (∀ x ∈ Ω, 0 < M x) ∧ ∀ x ∈ Ω, div3 (fun y ↦ M y • V y) x = 0 :=
  by exact Iff.rfl

/-- Expanded product-rule characterization of a Jacobi multiplier on an open domain $\Omega$. -/
theorem isJacobiMultiplierOn_expanded_iff {n : ℕ} {M : SpaceN n → ℝ} {V : SpaceN n → SpaceN n}
    {Ω : Set (SpaceN n)} (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ 1 V Ω) :
    IsJacobiMultiplierOn M V Ω ↔
      ContDiffOn ℝ 1 M Ω ∧ (∀ x ∈ Ω, 0 < M x) ∧
        ∀ x ∈ Ω, M x * divN V x + ∑ i : Fin n, partialDeriv i M x * V x i = 0 := by
  refine and_congr_right fun hM ↦ and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have hMx := (hM.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hVx := (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  rw [divN_smul hMx hVx]

/-- Any positive $C^1$ weight $\phi$ of a 3D weighted potential field is a Jacobi multiplier. -/
theorem IsWeightedPotentialFieldOn.isJacobiMultiplierOn {M : Vec3 → ℝ} {V : Vec3 → Vec3}
    {Ω : Set Vec3} (hW : IsWeightedPotentialFieldOn M V Ω) (hM : ContDiffOn ℝ 1 M Ω)
    (hpos : ∀ x ∈ Ω, 0 < M x) : IsJacobiMultiplierOn M V Ω :=
  ⟨hM, hpos, fun x hx ↦ (hW x hx).1⟩

/-- Linearization matrix $\mathbf{A}(x^{**}) = \mathbf{J}(\vec{Q})(x^{**})$. -/
abbrev linearizationMatrix {n : ℕ} (Q : SpaceN n → SpaceN n) (x : SpaceN n) :
    Matrix (Fin n) (Fin n) ℝ := jacobianMatrix Q x

/-- Degenerate equilibrium point of $\dot{x} = \vec{Q}(x)$ in $\Omega$: $x$ is an equilibrium,
$\vec{Q}$ is differentiable at $x$, and $\det \mathbf{J}(\vec{Q})(x) = 0$. -/
@[expose] def IsDegenerateEquilibriumOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  IsEquilibriumOn Q Ω x ∧ DifferentiableAt ℝ Q x ∧ (jacobianMatrix Q x).det = 0

/-- Nondegenerate equilibrium point of $\dot{x} = \vec{Q}(x)$ in $\Omega$: $x$ is an equilibrium,
$\vec{Q}$ is differentiable at $x$, and $\det \mathbf{J}(\vec{Q})(x) \ne 0$. -/
@[expose] def IsNondegenerateEquilibriumOn {n : ℕ} (Q : SpaceN n → SpaceN n) (Ω : Set (SpaceN n))
    (x : SpaceN n) : Prop :=
  IsEquilibriumOn Q Ω x ∧ DifferentiableAt ℝ Q x ∧ (jacobianMatrix Q x).det ≠ 0

/-- Hyperbolic equilibrium point of an autonomous system $\dot{x} = \vec{Q}(x)$ in
$\Omega$ (Definition 16, `Bryukhov-arXiv-15Sep26-3D.tex` lines 657–662). -/
def IsAutonomousHyperbolicEquilibriumOn {n : ℕ} (Q : SpaceN n → SpaceN n)
    (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn Q Ω x ∧ DifferentiableAt ℝ Q x ∧
    ∀ z ∈ ((jacobianMatrix Q x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re ≠ 0

/-- Unfolding lemma for `IsAutonomousHyperbolicEquilibriumOn`. -/
theorem isAutonomousHyperbolicEquilibriumOn_def {n : ℕ} (Q : SpaceN n → SpaceN n)
    (Ω : Set (SpaceN n)) (x : SpaceN n) :
    IsAutonomousHyperbolicEquilibriumOn Q Ω x ↔
      IsEquilibriumOn Q Ω x ∧ DifferentiableAt ℝ Q x ∧
        ∀ z ∈ ((jacobianMatrix Q x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re ≠ 0 := by
  exact Iff.rfl

/-- Nonhyperbolic equilibrium point of an autonomous system $\dot{x} = \vec{Q}(x)$ in
$\Omega$ (Definition 16, `Bryukhov-arXiv-15Sep26-3D.tex` lines 657–662). -/
def IsAutonomousNonhyperbolicEquilibriumOn {n : ℕ} (Q : SpaceN n → SpaceN n)
    (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn Q Ω x ∧ DifferentiableAt ℝ Q x ∧
    ∃ z ∈ ((jacobianMatrix Q x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re = 0

/-- At a differentiable equilibrium point of an autonomous system, nonhyperbolicity is the exact
negation of hyperbolicity. -/
theorem isAutonomousNonhyperbolicEquilibriumOn_iff_not_hyperbolic {n : ℕ}
    {Q : SpaceN n → SpaceN n} {Ω : Set (SpaceN n)} {x : SpaceN n}
    (heq : IsEquilibriumOn Q Ω x) (hQ : DifferentiableAt ℝ Q x) :
    IsAutonomousNonhyperbolicEquilibriumOn Q Ω x ↔
      ¬ IsAutonomousHyperbolicEquilibriumOn Q Ω x := by
  unfold IsAutonomousNonhyperbolicEquilibriumOn IsAutonomousHyperbolicEquilibriumOn; push Not
  exact ⟨fun ⟨_, _, z, hz, hre⟩ _ _ ↦ ⟨z, hz, hre⟩, fun h ↦ ⟨heq, hQ, h heq hQ⟩⟩

/-- Hyperbolic equilibrium point of $\dot{x} = \vec{Q}(x; \mu)$ in $\Omega$. -/
def IsHyperbolicEquilibriumOn {n : ℕ} (Q : ℝ → SpaceN n → SpaceN n) (μ : ℝ)
    (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
    ∀ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re ≠ 0

/-- Nonhyperbolic equilibrium point of $\dot{x} = \vec{Q}(x; \mu)$ in $\Omega$. -/
def IsNonhyperbolicEquilibriumOn {n : ℕ} (Q : ℝ → SpaceN n → SpaceN n) (μ : ℝ)
    (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
    ∃ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re = 0

/-- Equivalence between parameterized and unparameterized hyperbolicity at a fixed $\mu$. -/
theorem isHyperbolicEquilibriumOn_iff_autonomous {n : ℕ} (Q : ℝ → SpaceN n → SpaceN n) (μ : ℝ)
    (Ω : Set (SpaceN n)) (x : SpaceN n) :
    IsHyperbolicEquilibriumOn Q μ Ω x ↔ IsAutonomousHyperbolicEquilibriumOn (Q μ) Ω x :=
  by exact Iff.rfl

/-- Equivalence between parameterized and unparameterized nonhyperbolicity at a fixed $\mu$. -/
theorem isNonhyperbolicEquilibriumOn_iff_autonomous {n : ℕ} (Q : ℝ → SpaceN n → SpaceN n)
    (μ : ℝ) (Ω : Set (SpaceN n)) (x : SpaceN n) :
    IsNonhyperbolicEquilibriumOn Q μ Ω x ↔ IsAutonomousNonhyperbolicEquilibriumOn (Q μ) Ω x :=
  by exact Iff.rfl

/-- Hyperbolic equilibrium point of a multi-parameter autonomous system with $\mu \in
\mathbb{R}^m$. -/
def IsMultiParamHyperbolicEquilibriumOn {m n : ℕ} (Q : SpaceN m → SpaceN n → SpaceN n)
    (μ : SpaceN m) (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
    ∀ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re ≠ 0

/-- Unfolding lemma for `IsMultiParamHyperbolicEquilibriumOn`. -/
theorem isMultiParamHyperbolicEquilibriumOn_def {m n : ℕ} (Q : SpaceN m → SpaceN n → SpaceN n)
    (μ : SpaceN m) (Ω : Set (SpaceN n)) (x : SpaceN n) :
    IsMultiParamHyperbolicEquilibriumOn Q μ Ω x ↔
      IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
        ∀ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re ≠ 0 :=
  by exact Iff.rfl

/-- Nonhyperbolic equilibrium point of a multi-parameter autonomous system with $\mu \in
\mathbb{R}^m$. -/
def IsMultiParamNonhyperbolicEquilibriumOn {m n : ℕ} (Q : SpaceN m → SpaceN n → SpaceN n)
    (μ : SpaceN m) (Ω : Set (SpaceN n)) (x : SpaceN n) : Prop :=
  IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
    ∃ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re = 0

/-- Unfolding lemma for `IsMultiParamNonhyperbolicEquilibriumOn`. -/
theorem isMultiParamNonhyperbolicEquilibriumOn_def {m n : ℕ}
    (Q : SpaceN m → SpaceN n → SpaceN n) (μ : SpaceN m) (Ω : Set (SpaceN n)) (x : SpaceN n) :
    IsMultiParamNonhyperbolicEquilibriumOn Q μ Ω x ↔
      IsEquilibriumOn (Q μ) Ω x ∧ DifferentiableAt ℝ (Q μ) x ∧
        ∃ z ∈ ((jacobianMatrix (Q μ) x).map (algebraMap ℝ ℂ)).charpoly.roots, z.re = 0 :=
  by exact Iff.rfl

/-- At a differentiable equilibrium point, nonhyperbolicity is the exact negation of
hyperbolicity. -/
theorem isNonhyperbolicEquilibriumOn_iff_not_hyperbolic {n : ℕ} {Q : ℝ → SpaceN n → SpaceN n}
    {μ : ℝ} {Ω : Set (SpaceN n)} {x : SpaceN n} (heq : IsEquilibriumOn (Q μ) Ω x)
    (hQ : DifferentiableAt ℝ (Q μ) x) :
    IsNonhyperbolicEquilibriumOn Q μ Ω x ↔ ¬ IsHyperbolicEquilibriumOn Q μ Ω x := by
  unfold IsNonhyperbolicEquilibriumOn IsHyperbolicEquilibriumOn; push Not
  exact ⟨fun ⟨_, _, z, hz, hre⟩ _ _ ↦ ⟨z, hz, hre⟩, fun h ↦ ⟨heq, hQ, h heq hQ⟩⟩

/-- Smooth gradient system $\dot{x} = \vec{V}(x) = \nabla h(x)$ on a simply connected open domain
$\Lambda \subset \mathbb{R}^n$ with $C^2$ scalar potential $h$ (Definition 18,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 677–687). -/
@[expose] def IsSmoothGradientSystemOn {n : ℕ} (V : SpaceN n → SpaceN n) (h : SpaceN n → ℝ)
    (Λ : Set (SpaceN n)) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ ContDiffOn ℝ 2 h Λ ∧ ∀ x ∈ Λ, V x = gradient h x

/-- Every smooth gradient system $\vec{V} = \nabla h$ defines a smooth ($C^1$) autonomous vector
field on $\Lambda$. -/
theorem IsSmoothGradientSystemOn.isSmoothAutonomousOn {n : ℕ} {V : SpaceN n → SpaceN n}
    {h : SpaceN n → ℝ} {Λ : Set (SpaceN n)} (hgrad : IsSmoothGradientSystemOn V h Λ) :
    IsSmoothAutonomousOn V Λ := by
  intro x hx
  have hh_at : ContDiffAt ℝ 2 h x := hgrad.2.2.1.contDiffAt (hgrad.1.mem_nhds hx)
  have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ h) x := hh_at.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞))
  have hgr_at : ContDiffAt ℝ 1 (gradient h) x :=
    (InnerProductSpace.toDual ℝ (SpaceN n)).symm.contDiff.contDiffAt.comp x hfd_at
  have hev : V =ᶠ[𝓝 x] gradient h :=
    Filter.Eventually.mono (hgrad.1.mem_nhds hx) fun y hy ↦ hgrad.2.2.2 y hy
  exact (hgr_at.congr_of_eventuallyEq hev).contDiffWithinAt

/-- At every point $x \in \Lambda$ of a smooth gradient system, the Jacobian matrix
$\mathbf{J}(\vec{V})(x)$ equals $\mathbf{H}(h)(x)$ and is Hermitian/symmetric. -/
theorem IsSmoothGradientSystemOn.isHermitian_jacobianMatrix {n : ℕ} {V : SpaceN n → SpaceN n}
    {h : SpaceN n → ℝ} {Λ : Set (SpaceN n)} (hgrad : IsSmoothGradientSystemOn V h Λ)
    {x : SpaceN n} (hx : x ∈ Λ) :
    jacobianMatrix V x = hessianMatrix h x ∧ (jacobianMatrix V x).IsHermitian := by
  have heq : jacobianMatrix V x = hessianMatrix h x := by
    ext i j
    rw [jacobianMatrix_apply, hessianMatrix_apply]
    exact partialDeriv_congr_nhds j <|
      Filter.Eventually.mono (hgrad.1.mem_nhds hx) fun y hy ↦ by
        change V y i = _
        rw [hgrad.2.2.2 y hy, gradient_apply_eq_partialDeriv]
  exact ⟨heq, heq ▸ hessianMatrix_isHermitian (hgrad.2.2.1.contDiffAt (hgrad.1.mem_nhds hx))⟩

/-- Homogeneous quaternionic monomial vector field $q \mapsto a q^k \overline{q}^m$. -/
def quatMonomialField (a : Quaternion ℝ) (k m : ℕ) (q : Quaternion ℝ) : Quaternion ℝ :=
  a * q ^ k * (star q) ^ m

/-- Unfolding lemma for `quatMonomialField`. -/
theorem quatMonomialField_def (a : Quaternion ℝ) (k m : ℕ) (q : Quaternion ℝ) :
    quatMonomialField a k m q = a * q ^ k * (star q) ^ m := by rfl

/-- Specialization $m = 0$: `quatMonomialField a k 0 q = a * q ^ k`. -/
@[simp, grind =] theorem quatMonomialField_zero_right (a : Quaternion ℝ) (k : ℕ)
    (q : Quaternion ℝ) : quatMonomialField a k 0 q = a * q ^ k := by simp [quatMonomialField]

/-- Specialization $k = 0$: `quatMonomialField a 0 m q = a * (star q) ^ m`. -/
@[simp, grind =] theorem quatMonomialField_zero_left (a : Quaternion ℝ) (m : ℕ)
    (q : Quaternion ℝ) : quatMonomialField a 0 m q = a * (star q) ^ m := by simp [quatMonomialField]

/-- Polynomial quaternionic vector field $q \mapsto P(q)$ with $P \in \mathbb{C}[X]$. -/
def quatComplexPolyField (P : ℂ[X]) (q : Quaternion ℝ) : Quaternion ℝ :=
  Polynomial.eval₂ Quaternion.ofComplex.toRingHom q P

/-- Unfolding lemma for `quatComplexPolyField`. -/
theorem quatComplexPolyField_def (P : ℂ[X]) (q : Quaternion ℝ) :
    quatComplexPolyField P q = Polynomial.eval₂ Quaternion.ofComplex.toRingHom q P := by rfl

/-- Kozlov degree of instability (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1313–1316): count of
positive real characteristic roots of $\mathbf{J}(\vec{V})(x)$. -/
def instabilityDegree {n : ℕ} (V : SpaceN n → SpaceN n) (x : SpaceN n) : ℕ :=
  Multiset.countP (fun r : ℝ ↦ 0 < r) (jacobianMatrix V x).charpoly.roots

/-- Unfolding lemma for `instabilityDegree`. -/
theorem instabilityDegree_def {n : ℕ} (V : SpaceN n → SpaceN n) (x : SpaceN n) :
    instabilityDegree V x =
      Multiset.countP (fun r : ℝ ↦ 0 < r) (jacobianMatrix V x).charpoly.roots := by rfl

private theorem real_charpoly_roots_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
  simpa [Function.comp_def] using hM.roots_charpoly_eq_eigenvalues

private theorem complex_charpoly_roots_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ((M.map (algebraMap ℝ ℂ)).charpoly).roots =
      Multiset.map (fun i : Fin n ↦ (hM.eigenvalues i : ℂ)) Finset.univ.val := by
  rw [Matrix.charpoly_map, hM.charpoly_eq, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem card_filter_univ_eq_card_subtype {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Multiset.filter p Finset.univ.val).card = Fintype.card {i : Fin n // p i} := by
  rw [Fintype.card_subtype]; rfl

/-- For symmetric/Hermitian $\mathbf{J}(\vec{V})(x)$, all complex eigenvalues are real. -/
theorem roots_complex_charpoly_real_of_isHermitian {n : ℕ} {V : SpaceN n → SpaceN n}
    {x : SpaceN n} (hSymm : (jacobianMatrix V x).IsHermitian) :
    ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots =
        (jacobianMatrix V x).charpoly.roots.map (algebraMap ℝ ℂ) ∧
      ∀ z ∈ ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots, z.im = 0 := by
  have hc := complex_charpoly_roots_of_isHermitian hSymm
  have hr := real_charpoly_roots_of_isHermitian hSymm
  refine ⟨by rw [hc, hr, Multiset.map_map]; rfl, fun z hz ↦ ?_⟩
  rw [hc, Multiset.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩; exact Complex.ofReal_im _

/-- For symmetric/Hermitian $\mathbf{J}(\vec{V})(x)$, `instabilityDegree` equals the cardinality of
$\{i \mid 0 < \lambda_i\}$. -/
theorem instabilityDegree_eq_card_pos_eigenvalues {n : ℕ} {V : SpaceN n → SpaceN n}
    {x : SpaceN n} (hSymm : (jacobianMatrix V x).IsHermitian) :
    instabilityDegree V x = Fintype.card {i : Fin n // 0 < hSymm.eigenvalues i} := by
  classical
  rw [instabilityDegree, real_charpoly_roots_of_isHermitian hSymm, Multiset.countP_map]
  exact card_filter_univ_eq_card_subtype (fun i : Fin n ↦ 0 < hSymm.eigenvalues i)

/-- At a differentiable point of $h$, equilibrium points of $\dot{x} = \nabla h(x)$ coincide
with critical points of $h$. -/
@[simp, grind =] theorem isEquilibriumOn_gradient_iff_isCriticalPointOn {n : ℕ}
    {h : SpaceN n → ℝ} {Λ : Set (SpaceN n)} {x : SpaceN n} (hh : DifferentiableAt ℝ h x) :
    IsEquilibriumOn (gradient h) Λ x ↔ IsCriticalPointOn h Λ x :=
  ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, hh, hg⟩, fun ⟨hx, _, hg⟩ ↦ ⟨hx, hg⟩⟩

/-- Remark 7 (`Bryukhov-arXiv-15Sep26-3D.tex` lines 689–693): for an autonomous $C^2$ gradient
system $\dot{x} = \nabla h(x)$ on open $\Lambda$, all eigenvalues of $\mathbf{J}(\nabla h)(x)$
have zero imaginary part, and an equilibrium $x \in \Lambda$ is nonhyperbolic iff $0$ is a
characteristic root, iff $x$ is a degenerate equilibrium, iff $x$ is a degenerate critical point
of $h$. -/
theorem nonhyperbolic_iff_degenerate_of_gradient_auton {n : ℕ} {h : SpaceN n → ℝ}
    {Λ : Set (SpaceN n)} (hΛ : IsOpen Λ) (hh : ContDiffOn ℝ 2 h Λ) (x : SpaceN n) :
    (x ∈ Λ → ∀ z ∈ ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly.roots,
        z.im = 0) ∧
      (IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x ↔
        IsEquilibriumOn (gradient h) Λ x ∧
          (0 : ℝ) ∈ (jacobianMatrix (gradient h) x).charpoly.roots) ∧
      (IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x ↔
        IsDegenerateEquilibriumOn (gradient h) Λ x) ∧
      (IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x ↔
        IsDegenerateCriticalPointOn h Λ x) := by
  by_cases hx : x ∈ Λ
  · have hh_at : ContDiffAt ℝ 2 h x := hh.contDiffAt (hΛ.mem_nhds hx)
    have hh_diff : DifferentiableAt ℝ h x := hh_at.differentiableAt (by norm_num)
    have hgrad_cd : ContDiffAt ℝ 1 (gradient h) x :=
      (InnerProductSpace.toDual ℝ (SpaceN n)).symm.contDiff.contDiffAt.comp x
        (hh_at.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞)))
    have hgrad_diff : DifferentiableAt ℝ (gradient h) x := hgrad_cd.differentiableAt one_ne_zero
    have hSymm : (jacobianMatrix (gradient h) x).IsHermitian := hessianMatrix_isHermitian hh_at
    have hreal : ∀ z ∈ ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly.roots,
        z.im = 0 :=
      (roots_complex_charpoly_real_of_isHermitian hSymm).2
    have hex_re : (∃ z ∈ ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly.roots,
        z.re = 0) ↔ ∃ i : Fin n, hSymm.eigenvalues i = 0 := by
      rw [complex_charpoly_roots_of_isHermitian hSymm]; simp
    have hmem_zero : (0 : ℝ) ∈ (jacobianMatrix (gradient h) x).charpoly.roots ↔
        ∃ i : Fin n, hSymm.eigenvalues i = 0 := by
      rw [real_charpoly_roots_of_isHermitian hSymm]; simp [eq_comm]
    have hdet_zero : (jacobianMatrix (gradient h) x).det = 0 ↔
        ∃ i : Fin n, hSymm.eigenvalues i = 0 := by
      rw [hSymm.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff]; simp
    have h12 : IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x ↔
        IsDegenerateEquilibriumOn (gradient h) Λ x := by
      simp only [IsAutonomousNonhyperbolicEquilibriumOn, IsDegenerateEquilibriumOn, hgrad_diff,
        hex_re, hdet_zero, true_and]
    have h13 : IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x ↔
        IsDegenerateCriticalPointOn h Λ x :=
      ⟨fun ⟨heq, _, hroot⟩ ↦
        ⟨⟨heq.1, hh_diff, heq.2⟩, hgrad_diff, hdet_zero.mpr (hex_re.mp hroot)⟩,
        fun ⟨hcrit, _, hdet⟩ ↦
        ⟨⟨hcrit.1, hcrit.2.2⟩, hgrad_diff, hex_re.mpr (hdet_zero.mp hdet)⟩⟩
    exact ⟨fun _ ↦ hreal,
      by simp only [IsAutonomousNonhyperbolicEquilibriumOn, hgrad_diff, hex_re, hmem_zero,
        true_and],
      h12, h13⟩
  · have hnot1 : ¬ IsEquilibriumOn (gradient h) Λ x := fun h ↦ hx h.1
    have hnot2 : ¬ IsDegenerateCriticalPointOn h Λ x := fun h ↦ hx h.1.1
    refine ⟨fun hmem ↦ False.elim (hx hmem),
      ⟨fun h ↦ False.elim (hnot1 h.1), fun h ↦ False.elim (hnot1 h.1)⟩,
      ⟨fun h ↦ False.elim (hnot1 h.1), fun h ↦ False.elim (hnot1 h.1)⟩,
      ⟨fun h ↦ False.elim (hnot1 h.1), fun h ↦ False.elim (hnot2 h)⟩⟩

/-- Spectral reality and nonhyperbolic-degenerate coincidence for a `IsSmoothGradientSystemOn`
$\vec{V} = \nabla h$ on $\Lambda$. -/
theorem isSmoothGradientSystemOn_eigenvalues_real_and_nonhyperbolic_iff_degenerate {n : ℕ}
    {V : SpaceN n → SpaceN n} {h : SpaceN n → ℝ} {Λ : Set (SpaceN n)}
    (hgrad : IsSmoothGradientSystemOn V h Λ) {x : SpaceN n} (hx : x ∈ Λ) :
    (∀ z ∈ ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots, z.im = 0) ∧
      (IsAutonomousNonhyperbolicEquilibriumOn V Λ x ↔ IsDegenerateEquilibriumOn V Λ x) ∧
      (IsAutonomousNonhyperbolicEquilibriumOn V Λ x ↔ IsDegenerateCriticalPointOn h Λ x) := by
  obtain ⟨hjac, hSymm⟩ := hgrad.isHermitian_jacobianMatrix hx
  have hV_diff : DifferentiableAt ℝ V x :=
    (hgrad.isSmoothAutonomousOn.contDiffAt (hgrad.1.mem_nhds hx)).differentiableAt one_ne_zero
  have hgrad_cd : ContDiffAt ℝ 1 (gradient h) x :=
    (InnerProductSpace.toDual ℝ (SpaceN n)).symm.contDiff.contDiffAt.comp x
      ((hgrad.2.2.1.contDiffAt (hgrad.1.mem_nhds hx)).fderiv_right
        (le_refl (1 + 1 : WithTop ℕ∞)))
  have hgrad_diff : DifferentiableAt ℝ (gradient h) x := hgrad_cd.differentiableAt one_ne_zero
  have hmain := nonhyperbolic_iff_degenerate_of_gradient_auton hgrad.1 hgrad.2.2.1 x
  have heq_eq : IsEquilibriumOn V Λ x ↔ IsEquilibriumOn (gradient h) Λ x := by
    simp only [IsEquilibriumOn, hgrad.2.2.2 x hx]
  have hnonhyp : IsAutonomousNonhyperbolicEquilibriumOn V Λ x ↔
      IsAutonomousNonhyperbolicEquilibriumOn (gradient h) Λ x := by
    simp only [IsAutonomousNonhyperbolicEquilibriumOn, heq_eq, hV_diff, hgrad_diff, hjac]
  have hdeg : IsDegenerateEquilibriumOn V Λ x ↔ IsDegenerateEquilibriumOn (gradient h) Λ x := by
    simp only [IsDegenerateEquilibriumOn, heq_eq, hV_diff, hgrad_diff, hjac]
  exact ⟨(roots_complex_charpoly_real_of_isHermitian hSymm).2,
    hnonhyp.trans (hmain.2.2.1.trans hdeg.symm), hnonhyp.trans hmain.2.2.2⟩

/-- For a parameterized $C^2$ gradient system $\dot{x} = \nabla h(x; \mu)$ on open $\Lambda$, an
equilibrium $x \in \Lambda$ is nonhyperbolic iff $0$ is a characteristic root of
$\mathbf{J}(\nabla h(\cdot; \mu))(x)$, iff $x$ is a degenerate equilibrium, iff $x$ is a degenerate
critical point of $h(\cdot; \mu)$. -/
theorem nonhyperbolic_iff_degenerate_of_gradient {n : ℕ} {h : ℝ → SpaceN n → ℝ} {μ : ℝ}
    {Λ : Set (SpaceN n)} (hΛ : IsOpen Λ) (hh : ContDiffOn ℝ 2 (h μ) Λ) (x : SpaceN n) :
    (IsNonhyperbolicEquilibriumOn (fun ν ↦ gradient (h ν)) μ Λ x ↔
        IsEquilibriumOn (gradient (h μ)) Λ x ∧
          (0 : ℝ) ∈ (jacobianMatrix (gradient (h μ)) x).charpoly.roots) ∧
      (IsNonhyperbolicEquilibriumOn (fun ν ↦ gradient (h ν)) μ Λ x ↔
        IsDegenerateEquilibriumOn (gradient (h μ)) Λ x) ∧
      (IsNonhyperbolicEquilibriumOn (fun ν ↦ gradient (h ν)) μ Λ x ↔
        IsDegenerateCriticalPointOn (h μ) Λ x) :=
  (nonhyperbolic_iff_degenerate_of_gradient_auton hΛ hh x).2

/-- Chetayev multi-parameter degeneracy condition (`Bryukhov-arXiv-15Sep26-3D.tex` lines 710–717):
for a multi-parameter negative-gradient system
$\dot{x} = \vec{V}(x; \mu) = -\nabla_x \hslash(x; \mu)$ with $C^2$ potential $\hslash(\cdot; \mu)$
on open $\Lambda$, equilibria coincide with critical points of $\hslash(\cdot; \mu)$, and
nonhyperbolic / degenerate equilibria coincide with points where
$\det \mathbf{H}(\hslash(\cdot; \mu))(x) = 0$. -/
theorem multiParam_negGradient_nonhyperbolic_iff_degenerate {l n : ℕ}
    {ℏ : SpaceN l → SpaceN n → ℝ} {μ : SpaceN l} {Λ : Set (SpaceN n)}
    (hΛ : IsOpen Λ) (hh : ContDiffOn ℝ 2 (ℏ μ) Λ) (x : SpaceN n) :
    let V : SpaceN l → SpaceN n → SpaceN n := fun ν y ↦ -gradient (ℏ ν) y
    (IsEquilibriumOn (V μ) Λ x ↔ IsCriticalPointOn (ℏ μ) Λ x) ∧
      (IsDegenerateEquilibriumOn (V μ) Λ x ↔ IsDegenerateCriticalPointOn (ℏ μ) Λ x) ∧
      (IsMultiParamNonhyperbolicEquilibriumOn V μ Λ x ↔ IsDegenerateCriticalPointOn (ℏ μ) Λ x) := by
  intro V
  have hV_eq : V μ = gradient (-(ℏ μ)) := by funext y; exact (gradient_neg (ℏ μ) y).symm
  have hh_neg : ContDiffOn ℝ 2 (-(ℏ μ)) Λ := hh.neg
  have hmain := nonhyperbolic_iff_degenerate_of_gradient_auton hΛ hh_neg x
  have hhess_neg : hessianMatrix (-(ℏ μ)) x = -hessianMatrix (ℏ μ) x := by
    ext i j
    rw [Matrix.neg_apply, hessianMatrix_apply, hessianMatrix_apply]
    have hneg_fn : partialDeriv i (-(ℏ μ)) = fun y ↦ -partialDeriv i (ℏ μ) y := by
      funext y; exact partialDeriv_neg i (ℏ μ) y
    rw [hneg_fn, partialDeriv_neg]
  have hgrad_neg_fn : gradient (-(ℏ μ)) = -(gradient (ℏ μ)) := by
    funext y; exact gradient_neg (ℏ μ) y
  have heq_crit : IsCriticalPointOn (-(ℏ μ)) Λ x ↔ IsCriticalPointOn (ℏ μ) Λ x :=
    and_congr_right fun _ ↦
      and_congr (differentiableAt_neg_iff (𝕜 := ℝ) (f := ℏ μ) (x := x))
        (by rw [gradient_neg, neg_eq_zero])
  have hdeg_crit : IsDegenerateCriticalPointOn (-(ℏ μ)) Λ x ↔
      IsDegenerateCriticalPointOn (ℏ μ) Λ x := by
    refine and_congr heq_crit (and_congr ?_ ?_)
    · rw [hgrad_neg_fn]; exact differentiableAt_neg_iff (𝕜 := ℝ) (f := gradient (ℏ μ)) (x := x)
    · have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [hhess_neg, Matrix.det_neg, Fintype.card_fin, mul_eq_zero, or_iff_right hpow]
  have heq_V : IsEquilibriumOn (V μ) Λ x ↔ IsCriticalPointOn (ℏ μ) Λ x := by
    by_cases hx : x ∈ Λ
    · have hh_diff : DifferentiableAt ℝ (ℏ μ) x :=
        (hh.contDiffAt (hΛ.mem_nhds hx)).differentiableAt (by norm_num)
      rw [hV_eq]
      exact (isEquilibriumOn_gradient_iff_isCriticalPointOn
        (hh_diff.neg)).trans heq_crit
    · exact ⟨fun h ↦ False.elim (hx h.1), fun h ↦ False.elim (hx h.1)⟩
  have hdeg_V : IsDegenerateEquilibriumOn (V μ) Λ x ↔ IsDegenerateCriticalPointOn (ℏ μ) Λ x := by
    rw [hV_eq]
    exact (hmain.2.2.1.symm.trans hmain.2.2.2).trans hdeg_crit
  have hnh_V : IsMultiParamNonhyperbolicEquilibriumOn V μ Λ x ↔
      IsDegenerateCriticalPointOn (ℏ μ) Λ x := by
    have h1 : IsMultiParamNonhyperbolicEquilibriumOn V μ Λ x ↔
        IsAutonomousNonhyperbolicEquilibriumOn (gradient (-(ℏ μ))) Λ x := by
      simp only [IsMultiParamNonhyperbolicEquilibriumOn, IsAutonomousNonhyperbolicEquilibriumOn,
        hV_eq]
    exact h1.trans (hmain.2.2.2.trans hdeg_crit)
  exact ⟨heq_V, hdeg_V, hnh_V⟩

/-- Conjugated reduced-quaternion gradient
$F(x) = \partial_0 h - i \partial_1 h - j \partial_2 h$. -/
def quatConjGradient (h : Vec3 → ℝ) (x : Vec3) : Quaternion ℝ :=
  reducedQuat (conjField3 (gradient h) x)

/-- Unfolding lemma for `quatConjGradient`. -/
theorem quatConjGradient_def (h : Vec3 → ℝ) (x : Vec3) :
    quatConjGradient h x = reducedQuat (conjField3 (gradient h) x) := by rfl

/-- The quaternion conjugate $\overline{F}(x)$ equals `reducedQuat (gradient h x)`. -/
@[simp, grind =] theorem star_quatConjGradient (h : Vec3 → ℝ) (x : Vec3) :
    star (quatConjGradient h x) = reducedQuat (gradient h x) := by
  rw [quatConjGradient, reducedQuat_conjField3, star_star]

/-- Reduced-quaternion ODE equivalence: $\frac{d}{dt}(\mathrm{reducedQuat}(\gamma(t))) =
\overline{F}(\gamma(t))$ iff $\dot{\gamma}(t) = \nabla h(\gamma(t))$. -/
theorem hasDerivAt_reducedQuat_iff_gradient {h : Vec3 → ℝ} {γ : ℝ → Vec3} {t : ℝ} :
    HasDerivAt (fun s ↦ reducedQuat (γ s)) (star (quatConjGradient h (γ t))) t ↔
      HasDerivAt γ (gradient h (γ t)) t := by
  rw [star_quatConjGradient]
  refine ⟨fun hq ↦ ?_, fun hv ↦ reducedQuatCLM.hasFDerivAt.comp_hasDerivAt t hv⟩
  have hv : HasDerivAt (fun s ↦ vec3OfQuat (reducedQuat (γ s)))
      (vec3OfQuat (reducedQuat (gradient h (γ t)))) t :=
    vec3OfQuatCLM.hasFDerivAt.comp_hasDerivAt t hq
  simpa only [vec3OfQuat_reducedQuat] using hv

/-- The meridian projection $(x_0, x_1, x_2) \mapsto (x_0, \rho(x))$ maps any open set
$\Lambda \subset \{\rho > 0\}$ onto an open set in $\mathbb{R}^2$. -/
theorem isOpen_image_vec2_cylRho {Λ : Set Vec3} (hΛ : IsOpen Λ)
    (hρ : ∀ x ∈ Λ, 0 < cylRho x) :
    IsOpen ((fun x : Vec3 ↦ vec2 (x 0) (cylRho x)) '' Λ) := by
  rw [Metric.isOpen_iff]
  rintro p ⟨x, hxΛ, rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΛ x hxΛ
  have hxρ : 0 < cylRho x := hρ x hxΛ
  refine ⟨min δ (cylRho x), lt_min hδ_pos hxρ, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have hnorm2 : ‖q - vec2 (x 0) (cylRho x)‖ ^ 2 = (q 0 - x 0) ^ 2 + (q 1 - cylRho x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, vec2_apply_zero, vec2_apply_one]
    ring
  have hlt_ρ : ‖q - vec2 (x 0) (cylRho x)‖ < cylRho x := lt_of_lt_of_le hq (min_le_right _ _)
  have hlt_δ : ‖q - vec2 (x 0) (cylRho x)‖ < δ := lt_of_lt_of_le hq (min_le_left _ _)
  have hsq_lt_ρ : (q 1 - cylRho x) ^ 2 < cylRho x ^ 2 := by
    have h1 : (q 1 - cylRho x) ^ 2 ≤ ‖q - vec2 (x 0) (cylRho x)‖ ^ 2 := by
      linarith [sq_nonneg (q 0 - x 0)]
    have h2 : ‖q - vec2 (x 0) (cylRho x)‖ ^ 2 < cylRho x ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (q - vec2 (x 0) (cylRho x))]) hlt_ρ
    linarith
  have hq1_pos : 0 < q 1 := by nlinarith [hxρ]
  let y : Vec3 := vec3 (q 0) (q 1 / cylRho x * x 1) (q 1 / cylRho x * x 2)
  have hy_mem : y ∈ Λ := hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdist_sq : ‖y - x‖ ^ 2 = ‖q - vec2 (x 0) (cylRho x)‖ ^ 2 := by
      rw [norm_sq_vec3, hnorm2]
      simp only [PiLp.sub_apply, y, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      have hmid : (q 1 / cylRho x * x 1 - x 1) ^ 2 + (q 1 / cylRho x * x 2 - x 2) ^ 2 =
          (q 1 - cylRho x) ^ 2 := by
        calc (q 1 / cylRho x * x 1 - x 1) ^ 2 + (q 1 / cylRho x * x 2 - x 2) ^ 2
            = (q 1 - cylRho x) ^ 2 / cylRho x ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
                field_simp [hxρ.ne']
          _ = (q 1 - cylRho x) ^ 2 / cylRho x ^ 2 * cylRho x ^ 2 := by rw [cylRho_sq]
          _ = (q 1 - cylRho x) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hxρ.ne')
      linarith
    have hnorm_eq : ‖y - x‖ = ‖q - vec2 (x 0) (cylRho x)‖ := by
      nlinarith [norm_nonneg (y - x), norm_nonneg (q - vec2 (x 0) (cylRho x))]
    linarith
  refine ⟨y, hy_mem, ?_⟩
  have hy_ρ : cylRho y = q 1 := by
    rw [cylRho_vec3]
    have hsq : (q 1 / cylRho x * x 1) ^ 2 + (q 1 / cylRho x * x 2) ^ 2 = q 1 ^ 2 := by
      calc (q 1 / cylRho x * x 1) ^ 2 + (q 1 / cylRho x * x 2) ^ 2
          = q 1 ^ 2 / cylRho x ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by ring
        _ = q 1 ^ 2 / cylRho x ^ 2 * cylRho x ^ 2 := by rw [cylRho_sq]
        _ = q 1 ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hxρ.ne')
    rw [hsq, Real.sqrt_sq hq1_pos.le]
  apply ext_vec2 <;> simp [y, hy_ρ]

private def coordCLM {n : ℕ} (i : Fin n) : SpaceN n →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Non-vacuity witness for smooth autonomous systems (`IsSmoothAutonomousOn`), regular points
(`IsRegularPointOn`), and nondegenerate equilibria (`IsNondegenerateEquilibriumOn`): on the open
set $\Omega = \{x \in \mathbb{R}^2 \mid 0 < x_0 \land 0 < x_1\}$ with the smooth autonomous vector
field $Q(x_0, x_1) = (x_0 - 1, -(x_1 - 2))$, $Q$ is $C^1$ on $\Omega$, $x_{\mathrm{reg}} = (2, 1)$
is a regular point, and $x^* = (1, 2)$ is a nondegenerate equilibrium with $\det \mathbf{J}(Q)(x^*)
= -1 \ne 0$. -/
theorem isSmoothAutonomous_regular_nondegenerateEquilibrium_witness :
    let Ω : Set Vec2 := {x : Vec2 | 0 < x 0 ∧ 0 < x 1}
    let Q : Vec2 → Vec2 := fun x ↦ vec2 (x 0 - 1) (-(x 1 - 2))
    let xReg : Vec2 := vec2 2 1
    let xEq : Vec2 := vec2 1 2
    IsOpen Ω ∧ IsSmoothAutonomousOn Q Ω ∧
      IsRegularPointOn Q Ω xReg ∧ IsNondegenerateEquilibriumOn Q Ω xEq := by
  intro Ω Q xReg xEq
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (coordCLM 0).continuous).inter
      (isOpen_lt continuous_const (coordCLM 1).continuous)
  have hQ_eq : Q = fun x : Vec2 ↦ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + vec2 (-1) 2 := by
    funext x
    apply ext_vec2 <;> simp [Q, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] <;> ring
  have hQ_cd : ContDiff ℝ 1 Q := by
    rw [hQ_eq]
    exact (((coordCLM 0).contDiff.smul contDiff_const).add
      ((coordCLM 1).contDiff.neg.smul contDiff_const)).add contDiff_const
  have hxReg_mem : xReg ∈ Ω := ⟨by simp [xReg], by simp [xReg]⟩
  have hxReg_ne : Q xReg ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun v : Vec2 ↦ v 0) h0
    simp [Q, xReg] at hc
    norm_num at hc
  have hxEq_mem : xEq ∈ Ω := ⟨by simp [xEq], by simp [xEq]⟩
  have hxEq_zero : Q xEq = 0 := by apply ext_vec2 <;> simp [Q, xEq]
  have hp00 : partialDeriv 0 (fun y ↦ Q y 0) xEq = 1 := by
    have hfun : (fun y : Vec2 ↦ Q y 0) = fun y : Vec2 ↦ y 0 - 1 := funext fun y ↦ rfl
    have hf : HasFDerivAt (fun y : Vec2 ↦ y 0 - 1) (coordCLM 0) xEq :=
      (coordCLM 0).hasFDerivAt.sub_const 1
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp01 : partialDeriv 1 (fun y ↦ Q y 0) xEq = 0 := by
    have hfun : (fun y : Vec2 ↦ Q y 0) = fun y : Vec2 ↦ y 0 - 1 := funext fun y ↦ rfl
    have hf : HasFDerivAt (fun y : Vec2 ↦ y 0 - 1) (coordCLM 0) xEq :=
      (coordCLM 0).hasFDerivAt.sub_const 1
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp10 : partialDeriv 0 (fun y ↦ Q y 1) xEq = 0 := by
    have hfun : (fun y : Vec2 ↦ Q y 1) = fun y : Vec2 ↦ -(y 1 - 2) := funext fun y ↦ rfl
    have hf : HasFDerivAt (fun y : Vec2 ↦ -(y 1 - 2)) (-(coordCLM 1)) xEq :=
      ((coordCLM 1).hasFDerivAt.sub_const 2).neg
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp11 : partialDeriv 1 (fun y ↦ Q y 1) xEq = -1 := by
    have hfun : (fun y : Vec2 ↦ Q y 1) = fun y : Vec2 ↦ -(y 1 - 2) := funext fun y ↦ rfl
    have hf : HasFDerivAt (fun y : Vec2 ↦ -(y 1 - 2)) (-(coordCLM 1)) xEq :=
      ((coordCLM 1).hasFDerivAt.sub_const 2).neg
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hdet : (jacobianMatrix Q xEq).det ≠ 0 := by
    rw [Matrix.det_fin_two, jacobianMatrix_apply, jacobianMatrix_apply, jacobianMatrix_apply,
      jacobianMatrix_apply, hp00, hp01, hp10, hp11]
    norm_num
  exact ⟨hΩ_open, hQ_cd.contDiffOn, ⟨hxReg_mem, hxReg_ne⟩,
    ⟨⟨hxEq_mem, hxEq_zero⟩, hQ_cd.differentiable one_ne_zero xEq, hdet⟩⟩

/-- Non-vacuity witness for multi-parameter hyperbolic equilibria
(`IsMultiParamHyperbolicEquilibriumOn`): for parameter $\mu = (1, 2) \in \mathbb{R}^2$,
domain $\Omega = \{x \in \mathbb{R}^2 \mid 0 < x_0 \land 0 < x_1\}$, and the two-parameter system
$Q(\nu, x) = (\nu_0 (x_0 - 1), -\nu_1 (x_1 - 1))$, $x^* = (1, 1)$ is a hyperbolic equilibrium with
characteristic roots $1$ and $-2$. -/
theorem isMultiParamHyperbolicEquilibriumOn_witness :
    let Ω : Set Vec2 := {x : Vec2 | 0 < x 0 ∧ 0 < x 1}
    let Q : Vec2 → Vec2 → Vec2 := fun ν x ↦ vec2 (ν 0 * (x 0 - 1)) (-(ν 1 * (x 1 - 1)))
    let μ : Vec2 := vec2 1 2
    let xEq : Vec2 := vec2 1 1
    IsOpen Ω ∧ IsSmoothAutonomousOn (Q μ) Ω ∧
      IsMultiParamHyperbolicEquilibriumOn Q μ Ω xEq ∧
      IsHyperbolicEquilibriumOn (fun r x ↦ Q (vec2 r 2) x) 1 Ω xEq := by
  intro Ω Q μ xEq
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (coordCLM 0).continuous).inter
      (isOpen_lt continuous_const (coordCLM 1).continuous)
  have hQ_eq : Q μ = fun x : Vec2 ↦ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (-2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) + vec2 (-1) 2 := by
    funext x
    apply ext_vec2 <;> simp [Q, μ, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single] <;> ring
  have hQ_cd : ContDiff ℝ 1 (Q μ) := by
    rw [hQ_eq]
    exact (((coordCLM 0).contDiff.smul contDiff_const).add
      ((contDiff_const.mul (coordCLM 1).contDiff).smul contDiff_const)).add contDiff_const
  have hxEq_mem : xEq ∈ Ω := ⟨by simp [xEq], by simp [xEq]⟩
  have hxEq_zero : Q μ xEq = 0 := by apply ext_vec2 <;> simp [Q, μ, xEq]
  have hp00 : partialDeriv 0 (fun y ↦ Q μ y 0) xEq = 1 := by
    have hfun : (fun y : Vec2 ↦ Q μ y 0) = fun y : Vec2 ↦ y 0 - 1 := funext fun y ↦ by
      simp [Q, μ]
    have hf : HasFDerivAt (fun y : Vec2 ↦ y 0 - 1) (coordCLM 0) xEq :=
      (coordCLM 0).hasFDerivAt.sub_const 1
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp01 : partialDeriv 1 (fun y ↦ Q μ y 0) xEq = 0 := by
    have hfun : (fun y : Vec2 ↦ Q μ y 0) = fun y : Vec2 ↦ y 0 - 1 := funext fun y ↦ by
      simp [Q, μ]
    have hf : HasFDerivAt (fun y : Vec2 ↦ y 0 - 1) (coordCLM 0) xEq :=
      (coordCLM 0).hasFDerivAt.sub_const 1
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp10 : partialDeriv 0 (fun y ↦ Q μ y 1) xEq = 0 := by
    have hfun : (fun y : Vec2 ↦ Q μ y 1) = fun y : Vec2 ↦ -(2 * (y 1 - 1)) := funext fun y ↦ by
      simp [Q, μ]
    have hf : HasFDerivAt (fun y : Vec2 ↦ -(2 * (y 1 - 1))) (-((2 : ℝ) • coordCLM 1)) xEq :=
      (((coordCLM 1).hasFDerivAt.sub_const 1).const_mul 2).neg
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp11 : partialDeriv 1 (fun y ↦ Q μ y 1) xEq = -2 := by
    have hfun : (fun y : Vec2 ↦ Q μ y 1) = fun y : Vec2 ↦ -(2 * (y 1 - 1)) := funext fun y ↦ by
      simp [Q, μ]
    have hf : HasFDerivAt (fun y : Vec2 ↦ -(2 * (y 1 - 1))) (-((2 : ℝ) • coordCLM 1)) xEq :=
      (((coordCLM 1).hasFDerivAt.sub_const 1).const_mul 2).neg
    rw [hfun, partialDeriv_def, hf.fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hmat : jacobianMatrix (Q μ) xEq = !![(1 : ℝ), 0; 0, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp00, hp01, hp10, hp11]
  have hcp : ((jacobianMatrix (Q μ) xEq).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (-2 : ℂ)) := by
    rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, map_neg, map_ofNat]
    ring
  have hmulti : IsMultiParamHyperbolicEquilibriumOn Q μ Ω xEq := by
    refine ⟨⟨hxEq_mem, hxEq_zero⟩, hQ_cd.differentiable one_ne_zero xEq, fun z hz ↦ ?_⟩
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  exact ⟨hΩ_open, hQ_cd.contDiffOn, hmulti, hmulti⟩

/-- Non-vacuity witness for `IsJacobiMultiplierOn`, `IsSmoothGradientSystemOn`,
`IsAutonomousNonhyperbolicEquilibriumOn`, and `IsMultiParamNonhyperbolicEquilibriumOn` (Chetayev
multi-parameter degeneracy condition): on $\Omega = \{x \in \mathbb{R}^3 \mid 0 < x_0\}$,
$M(x) = x_0$ is a non-constant positive Jacobi multiplier for $V(x) = (0, 1, 0)$; on
$\mathbb{R}^2$, $\hslash(\mu, x) = x_0^3 - \mu_0 x_0 + (x_1 - \mu_1)^2$ yields a smooth gradient
system with a degenerate/nonhyperbolic equilibrium at $\mu = (0, 0), x = (0, 0)$. -/
theorem isJacobiMultiplier_and_chetayev_witness :
    let Ω : Set Vec3 := {x : Vec3 | 0 < x 0}
    let M : Vec3 → ℝ := fun x ↦ x 0
    let V : Vec3 → Vec3 := fun _ ↦ vec3 0 1 0
    let ℏ : Vec2 → Vec2 → ℝ := fun μ x ↦ x 0 ^ 3 - μ 0 * x 0 + (x 1 - μ 1) ^ 2
    let μ₀ : Vec2 := vec2 0 0
    let x₀ : Vec2 := vec2 0 0
    IsOpen Ω ∧ IsJacobiMultiplierOn M V Ω ∧ M (vec3 1 0 0) ≠ M (vec3 2 0 0) ∧
      IsSmoothGradientSystemOn (gradient (ℏ μ₀)) (ℏ μ₀) univ ∧
      IsAutonomousNonhyperbolicEquilibriumOn (gradient (ℏ μ₀)) univ x₀ ∧
      IsMultiParamNonhyperbolicEquilibriumOn (fun ν y ↦ -gradient (ℏ ν) y) μ₀ univ x₀ := by
  intro Ω M V ℏ μ₀ x₀
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (coordCLM 0).continuous
  have hM_cd : ContDiffOn ℝ 1 M Ω := (coordCLM 0).contDiff.contDiffOn
  have hM_pos : ∀ x ∈ Ω, 0 < M x := fun _ hx ↦ hx
  have hdiv : ∀ x ∈ Ω, divN (fun y ↦ M y • V y) x = 0 := fun x _ ↦ by
    have h0 : (fun y : Vec3 ↦ (M y • V y) 0) = fun _ ↦ 0 := funext fun y ↦ by simp [M, V]
    have h1 : (fun y : Vec3 ↦ (M y • V y) 1) = fun y ↦ y 0 := funext fun y ↦ by simp [M, V]
    have h2 : (fun y : Vec3 ↦ (M y • V y) 2) = fun _ ↦ 0 := funext fun y ↦ by simp [M, V]
    rw [divN_def, Fin.sum_univ_three, h0, h1, h2, partialDeriv_const,
      partialDeriv_coord_ne (by decide : (0 : Fin 3) ≠ 1), partialDeriv_const]
    ring
  have hM_ne : M (vec3 1 0 0) ≠ M (vec3 2 0 0) := by dsimp only [M]; norm_num
  have hℏ_cd : ContDiff ℝ 2 (ℏ μ₀) :=
    (((coordCLM 0).contDiff.pow 3).sub (contDiff_const.mul (coordCLM 0).contDiff)).add
      (((coordCLM 1).contDiff.sub contDiff_const).pow 2)
  have hgrad_sys : IsSmoothGradientSystemOn (gradient (ℏ μ₀)) (ℏ μ₀) univ :=
    ⟨isOpen_univ, convex_univ.isSimplyConnected ⟨0, trivial⟩, hℏ_cd.contDiffOn, fun _ _ ↦ rfl⟩
  have hℏ_fn : ℏ μ₀ = fun x : Vec2 ↦ x 0 ^ 3 + x 1 ^ 2 := funext fun x ↦ by simp [ℏ, μ₀]
  have hp_cube : ∀ y : Vec2,
      HasFDerivAt (fun x : Vec2 ↦ x 0 ^ 3) ((3 * y 0 ^ 2) • coordCLM 0) y := fun y ↦ by
    refine ((hasDerivAt_pow 3 (y 0)).comp_hasFDerivAt y (coordCLM 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [coordCLM, EuclideanSpace.proj]
  have hp_sq : ∀ y : Vec2,
      HasFDerivAt (fun x : Vec2 ↦ x 1 ^ 2) ((2 * y 1) • coordCLM 1) y := fun y ↦ by
    refine ((hasDerivAt_pow 2 (y 1)).comp_hasFDerivAt y (coordCLM 1).hasFDerivAt).congr_fderiv ?_
    ext v; simp [coordCLM, EuclideanSpace.proj]
  have hgrad0 : gradient (ℏ μ₀) x₀ = 0 := by
    rw [hℏ_fn]
    have hfd := (hp_cube x₀).fun_add (hp_sq x₀)
    apply ext_vec2 <;>
    · rw [gradient_apply_eq_partialDeriv, partialDeriv_def, hfd.fderiv]; simp [x₀]
  have hp0 : ∀ y : Vec2, partialDeriv 0 (ℏ μ₀) y = 3 * y 0 ^ 2 := fun y ↦ by
    rw [hℏ_fn, partialDeriv_def, ((hp_cube y).fun_add (hp_sq y)).fderiv]
    simp [coordCLM, EuclideanSpace.proj]
  have hp_3sq : HasFDerivAt (fun y : Vec2 ↦ 3 * y 0 ^ 2) ((6 * x₀ 0) • coordCLM 0) x₀ := by
    refine (((hasDerivAt_pow 2 (x₀ 0)).const_mul 3).comp_hasFDerivAt x₀
      (coordCLM 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [x₀]
  have hp00 : partialDeriv 0 (partialDeriv 0 (ℏ μ₀)) x₀ = 0 := by
    rw [show partialDeriv 0 (ℏ μ₀) = fun y : Vec2 ↦ 3 * y 0 ^ 2 from funext hp0,
      partialDeriv_def, hp_3sq.fderiv]
    simp [x₀]
  have hp01 : partialDeriv 1 (partialDeriv 0 (ℏ μ₀)) x₀ = 0 := by
    rw [show partialDeriv 0 (ℏ μ₀) = fun y : Vec2 ↦ 3 * y 0 ^ 2 from funext hp0,
      partialDeriv_def, hp_3sq.fderiv]
    simp [x₀]
  have hdet0 : (hessianMatrix (ℏ μ₀) x₀).det = 0 := by
    simp only [Matrix.det_fin_two, hessianMatrix_apply, hp00, hp01, zero_mul, sub_zero]
  have hgrad_cd : ContDiff ℝ 1 (gradient (ℏ μ₀)) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp
      (hℏ_cd.fderiv_right (le_refl (1 + 1 : WithTop ℕ∞)))
  have hdeg_crit : IsDegenerateCriticalPointOn (ℏ μ₀) univ x₀ :=
    ⟨⟨trivial, hℏ_cd.differentiable (by norm_num) x₀, hgrad0⟩,
      hgrad_cd.differentiable one_ne_zero x₀, hdet0⟩
  have hnh1 : IsAutonomousNonhyperbolicEquilibriumOn (gradient (ℏ μ₀)) univ x₀ :=
    (nonhyperbolic_iff_degenerate_of_gradient_auton isOpen_univ hℏ_cd.contDiffOn x₀).2.2.2.mpr
      hdeg_crit
  have hnh2 : IsMultiParamNonhyperbolicEquilibriumOn (fun ν y ↦ -gradient (ℏ ν) y) μ₀ univ x₀ :=
    (multiParam_negGradient_nonhyperbolic_iff_degenerate isOpen_univ hℏ_cd.contDiffOn x₀).2.2.mpr
      hdeg_crit
  exact ⟨hΩ_open, ⟨hM_cd, hM_pos, hdiv⟩, hM_ne, hgrad_sys, hnh1, hnh2⟩

end Papers.arxiv_2412_19536
