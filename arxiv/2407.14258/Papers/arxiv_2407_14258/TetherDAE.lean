module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Heydarnia, Jolan Wauters, Tom Lefebvre,
   Guillaume Crevecoeur, "Optimal Path Planning of Airborne Wind Energy Systems with a Flexible
   Tether", arXiv:2407.14258, https://arxiv.org/abs/2407.14258. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2407_14258.Kinematics
public import Papers.arxiv_2407_14258.RigidTetherAblation
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tether Force Transformations, Collision Bounds, and Index-1 DAE Reduction (`arXiv:2407.14258`)

Formalization of the body-frame tether force transformation, the tether-aircraft collision
elevation bound, general semi-explicit index-1 DAE reduction via the implicit function theorem,
and exact Jacobian nonsingularity analysis for the quasi-static flexible and massless rigid tether
models from Omid Heydarnia, Jolan Wauters, Tom Lefebvre, and Guillaume Crevecoeur, *Optimal Path
Planning of Airborne Wind Energy Systems with a Flexible Tether* (`arXiv:2407.14258`,
<https://arxiv.org/abs/2407.14258>):

1. **Frame-transformed aircraft tether force** (Section 2.5):
   `Papers.arxiv_2407_14258.aircraftTetherForceB`, norm preservation
   `Papers.arxiv_2407_14258.norm_aircraftTetherForceB`, and
   composition form `Papers.arxiv_2407_14258.aircraftTetherForceB_eq_comp`.
2. **Tether-aircraft collision elevation angle and safety predicate** (Section 3.1):
   `Papers.arxiv_2407_14258.tetherBodyElevationAngle`,
   `Papers.arxiv_2407_14258.IsTetherCollisionSafe`, range inclusion
   `Papers.arxiv_2407_14258.tetherBodyElevationAngle_mem_Icc`, positive-scaling invariance
   `Papers.arxiv_2407_14258.tetherBodyElevationAngle_smul_pos`, and horizontal vanishing
   characterization
   `Papers.arxiv_2407_14258.tetherBodyElevationAngle_eq_zero_iff`.
3. **General semi-explicit index-1 DAE reduction** (Section 3.1, and
   Section 4):
   `Papers.arxiv_2407_14258.indexOneDAE_local_branch` and
   `Papers.arxiv_2407_14258.indexOneDAE_trajectory_ode_reduction` reducing a
   $C^1$ semi-explicit index-1 DAE with invertible algebraic Jacobian to a local $C^1$ ODE branch.
4. **Massless rigid-tether algebraic map and exact Jacobian**:
   `Papers.arxiv_2407_14258.masslessTetherAlgMap`,
   `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`, Fréchet derivative
   `Papers.arxiv_2407_14258.hasFDerivAt_masslessTetherAlgMap`, closed-form determinant
   `Papers.arxiv_2407_14258.det_masslessTetherAlgJacobian`, exact invertibility characterization
   `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_iff`, and local implicit branch
   `Papers.arxiv_2407_14258.masslessTetherAlgMap_has_local_implicit_branch`.
5. **Counterexample and repaired nonsingularity criterion** (`clean_main.tex:445`):
   `Papers.arxiv_2407_14258.erratum_fullTether_singular_under_literal_z2_pos` and
   `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_of_groundClearance`.

## Main declarations

- `Papers.arxiv_2407_14258.aircraftTetherForceB`,
  `Papers.arxiv_2407_14258.norm_aircraftTetherForceB`,
  `Papers.arxiv_2407_14258.aircraftTetherForceB_eq_comp`.
- `Papers.arxiv_2407_14258.tetherBodyElevationAngle`,
  `Papers.arxiv_2407_14258.IsTetherCollisionSafe`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_mem_Icc`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_smul_pos`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_eq_zero_iff`.
- `Papers.arxiv_2407_14258.indexOneDAE_local_branch`,
  `Papers.arxiv_2407_14258.indexOneDAE_trajectory_ode_reduction`.
- `Papers.arxiv_2407_14258.masslessTetherAlgMap`,
  `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`,
  `Papers.arxiv_2407_14258.hasFDerivAt_masslessTetherAlgMap`,
  `Papers.arxiv_2407_14258.det_masslessTetherAlgJacobian`,
  `Papers.arxiv_2407_14258.abs_det_masslessTetherAlgJacobian`,
  `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_iff`,
  `Papers.arxiv_2407_14258.masslessTetherAlgMap_has_local_implicit_branch`.
- `Papers.arxiv_2407_14258.erratum_fullTether_singular_under_literal_z2_pos`,
  `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_of_groundClearance`.

## Source correspondence

- `clean_main.tex` lines 262–266 (body-frame tether force, repaired with
  $(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1}$):
  `Papers.arxiv_2407_14258.aircraftTetherForceB`,
  `Papers.arxiv_2407_14258.norm_aircraftTetherForceB`,
  `Papers.arxiv_2407_14258.aircraftTetherForceB_eq_comp`.
- `clean_main.tex` lines 348–354:
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle`,
  `Papers.arxiv_2407_14258.IsTetherCollisionSafe`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_mem_Icc`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_smul_pos`,
  `Papers.arxiv_2407_14258.tetherBodyElevationAngle_eq_zero_iff`.
- `clean_main.tex` lines 330–338, lines 435–445:
  `Papers.arxiv_2407_14258.indexOneDAE_local_branch`,
  `Papers.arxiv_2407_14258.indexOneDAE_trajectory_ode_reduction`,
  `Papers.arxiv_2407_14258.masslessTetherAlgMap`,
  `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`,
  `Papers.arxiv_2407_14258.hasFDerivAt_masslessTetherAlgMap`,
  `Papers.arxiv_2407_14258.det_masslessTetherAlgJacobian`,
  `Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_iff`,
  `Papers.arxiv_2407_14258.masslessTetherAlgMap_has_local_implicit_branch`.

## Formalization Notes

- **Section 4 (`clean_main.tex:445`) algebraic Jacobian nonsingularity criterion**:
  The source states that nonsingularity of $\partial \mathbf{g}/\partial \mathbf{z}$ is achieved if
  $z_3 > 0$ (positive tension $T > 0$) and $z_2 > 0$ ("none of the tether lumped masses collide
  with the ground"). In the parameterization $\mathbf{z} = (\phi_N, \theta_N, T)^\top$, the
  literal second coordinate $z_2$ is the polar angle $\theta_N$, whereas the vertical height above
  ground of the winch node is $(\mathbf{p}_N)_z = L_s \cos\theta_N \cos\phi_N$. At $\phi_N = \pi/2$,
  both literal $z_2 > 0$ and $z_3 > 0$ can hold while $\cos\phi_N = 0$ makes the shooting chain
  independent of $\theta_N$
  (`Papers.arxiv_2407_14258.erratum_fullTether_singular_under_literal_z2_pos`). Requiring
  $T > 0$ and strict ground clearance $(\mathbf{p}_N)_z > 0$ (with standing $N \ge 1$) restores
  $\cos\phi_N \neq 0$ and invertibility
  (`Papers.arxiv_2407_14258.isUnit_masslessTetherAlgJacobian_of_groundClearance`).
-/

namespace Papers.arxiv_2407_14258

@[expose] public section

open Filter WithLp
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section AircraftTetherForceAndCollision

/-- Tether constraint force acting on the aircraft in the body reference frame $\mathcal{B}$:
$\mathbf{f}_{\mathrm{aircraft},\mathrm{tether}}^{\mathcal{B}} =
-(\mathrm{R}_{\mathcal{O}}^{\mathcal{B}})^{-1} \mathrm{R}_{\mathcal{O}}^{\mathcal{W}}
\mathbf{f}_0$ (transforming $\mathcal{W} \to \mathcal{O} \to \mathcal{B}$ consistently). -/
noncomputable def aircraftTetherForceB (φ θ ψ ζ : ℝ) (f0 : ℝ³) : ℝ³ :=
  -(so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ) f0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.aircraftTetherForceB`. -/
theorem aircraftTetherForceB_def (φ θ ψ ζ : ℝ) (f0 : ℝ³) :
    aircraftTetherForceB φ θ ψ ζ f0 =
      -(so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ) f0) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.aircraftTetherForceB`. -/
theorem aircraftTetherForceB_apply (φ θ ψ ζ : ℝ) (f0 : ℝ³) (i : Fin 3) :
    (aircraftTetherForceB φ θ ψ ζ f0).ofLp i =
      -(so3LinearIsometryEquiv ((attitudeOB φ θ ψ)⁻¹ * windFrameOW ζ) f0).ofLp i := rfl

/-- Zero wind-frame constraint force yields zero body-frame aircraft tether force. -/
@[simp]
theorem aircraftTetherForceB_zero (φ θ ψ ζ : ℝ) :
    aircraftTetherForceB φ θ ψ ζ 0 = 0 := by
  rw [aircraftTetherForceB_def, map_zero, neg_zero]

/-- Frame transformation preserves the Euclidean magnitude of the aircraft tether force:
$\|\mathbf{f}_{\mathrm{aircraft},\mathrm{tether}}^{\mathcal{B}}\| = \|\mathbf{f}_0\|$. -/
@[simp]
theorem norm_aircraftTetherForceB (φ θ ψ ζ : ℝ) (f0 : ℝ³) :
    ‖aircraftTetherForceB φ θ ψ ζ f0‖ = ‖f0‖ := by
  rw [aircraftTetherForceB_def, norm_neg, LinearIsometryEquiv.norm_map]

/-- Composition form of `Papers.arxiv_2407_14258.aircraftTetherForceB`, mapping from the wind
frame into the
inertial frame via `Papers.arxiv_2407_14258.windFrameOW` and then into the body frame via the
inverse of
`Papers.arxiv_2407_14258.attitudeOB`. -/
theorem aircraftTetherForceB_eq_comp (φ θ ψ ζ : ℝ) (f0 : ℝ³) :
    aircraftTetherForceB φ θ ψ ζ f0 =
      -((so3LinearIsometryEquiv (attitudeOB φ θ ψ)).symm
        (so3LinearIsometryEquiv (windFrameOW ζ) f0)) := by
  rw [aircraftTetherForceB_def, so3LinearIsometryEquiv_mul_apply, so3LinearIsometryEquiv_inv]
  rfl

/-- Elevation angle $\theta_T = \arcsin(f_{B,z} / \|\mathbf{f}_B\|)$ between a body-frame tether
force vector $\mathbf{f}_B$ and the body $xy$-plane. -/
noncomputable def tetherBodyElevationAngle (fB : ℝ³) : ℝ :=
  Real.arcsin (fB.ofLp 2 / ‖fB‖)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherBodyElevationAngle`. -/
theorem tetherBodyElevationAngle_def (fB : ℝ³) :
    tetherBodyElevationAngle fB = Real.arcsin (fB.ofLp 2 / ‖fB‖) := rfl

/-- Zero body-frame tether force yields zero elevation angle. -/
@[simp]
theorem tetherBodyElevationAngle_zero : tetherBodyElevationAngle 0 = 0 := by
  rw [tetherBodyElevationAngle_def, PiLp.zero_apply, zero_div, Real.arcsin_zero]

/-- Negating the body-frame tether force negates
`Papers.arxiv_2407_14258.tetherBodyElevationAngle`. -/
@[simp]
theorem tetherBodyElevationAngle_neg (fB : ℝ³) :
    tetherBodyElevationAngle (-fB) = -tetherBodyElevationAngle fB := by
  rw [tetherBodyElevationAngle_def, tetherBodyElevationAngle_def, PiLp.neg_apply, norm_neg,
    neg_div, Real.arcsin_neg]

/-- For any nonzero body-frame force vector $\mathbf{f}_B \neq 0$, the vertical direction cosine
lies in $[-1, 1]$ and $\sin(\theta_T) = f_{B,z} / \|\mathbf{f}_B\|$. -/
theorem sin_tetherBodyElevationAngle {fB : ℝ³} (hf : fB ≠ 0) :
    Real.sin (tetherBodyElevationAngle fB) = fB.ofLp 2 / ‖fB‖ := by
  have hnorm_pos : 0 < ‖fB‖ := norm_pos_iff.mpr hf
  have hle : |fB.ofLp 2| ≤ ‖fB‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le fB 2
  have habs : |fB.ofLp 2 / ‖fB‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos]
    exact (div_le_one hnorm_pos).mpr hle
  rw [tetherBodyElevationAngle_def]
  exact Real.sin_arcsin (abs_le.mp habs).1 (abs_le.mp habs).2

/-- The tether body elevation angle always lies in $[-\pi/2, \pi/2]$. -/
theorem tetherBodyElevationAngle_mem_Icc (fB : ℝ³) :
    tetherBodyElevationAngle fB ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  Real.arcsin_mem_Icc _

/-- Positive scalar rescaling of the body-frame tether force leaves
`Papers.arxiv_2407_14258.tetherBodyElevationAngle` invariant. -/
theorem tetherBodyElevationAngle_smul_pos {c : ℝ} (hc : 0 < c) (fB : ℝ³) :
    tetherBodyElevationAngle (c • fB) = tetherBodyElevationAngle fB := by
  rw [tetherBodyElevationAngle_def, tetherBodyElevationAngle_def, PiLp.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- For a nonzero body-frame tether force $\mathbf{f}_B \neq 0$, the elevation angle vanishes if
and only if the force lies in the body $xy$-plane ($f_{B,z} = 0$). -/
theorem tetherBodyElevationAngle_eq_zero_iff {fB : ℝ³} (hf : fB ≠ 0) :
    tetherBodyElevationAngle fB = 0 ↔ fB.ofLp 2 = 0 := by
  have hnorm : ‖fB‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  rw [tetherBodyElevationAngle_def, Real.arcsin_eq_zero_iff, div_eq_zero_iff, or_iff_left hnorm]

/-- Tether-aircraft collision safety constraint: the body-frame
tether force $\mathbf{f}_B$ is nonzero and its elevation angle lies within
$[\underline{\theta}_T, \overline{\theta}_T]$. -/
def IsTetherCollisionSafe (θ_low θ_high : ℝ) (fB : ℝ³) : Prop :=
  fB ≠ 0 ∧ θ_low ≤ tetherBodyElevationAngle fB ∧ tetherBodyElevationAngle fB ≤ θ_high

/-- Definitional unfolding of `Papers.arxiv_2407_14258.IsTetherCollisionSafe`. -/
theorem isTetherCollisionSafe_def (θ_low θ_high : ℝ) (fB : ℝ³) :
    IsTetherCollisionSafe θ_low θ_high fB ↔
      fB ≠ 0 ∧ θ_low ≤ tetherBodyElevationAngle fB ∧
        tetherBodyElevationAngle fB ≤ θ_high := Iff.rfl

/-- Characterization of `Papers.arxiv_2407_14258.IsTetherCollisionSafe`. -/
@[grind =]
theorem isTetherCollisionSafe_iff (θ_low θ_high : ℝ) (fB : ℝ³) :
    IsTetherCollisionSafe θ_low θ_high fB ↔
      fB ≠ 0 ∧ θ_low ≤ tetherBodyElevationAngle fB ∧
        tetherBodyElevationAngle fB ≤ θ_high := Iff.rfl

/-- Zero body-frame tether force is never collision-safe. -/
@[simp]
theorem isTetherCollisionSafe_zero_iff (θ_low θ_high : ℝ) :
    IsTetherCollisionSafe θ_low θ_high 0 ↔ False := by
  simp [isTetherCollisionSafe_iff]

/-- Positive scalar rescaling preserves `Papers.arxiv_2407_14258.IsTetherCollisionSafe`. -/
theorem isTetherCollisionSafe_smul_pos {c : ℝ} (hc : 0 < c) (θ_low θ_high : ℝ) (fB : ℝ³) :
    IsTetherCollisionSafe θ_low θ_high (c • fB) ↔
      IsTetherCollisionSafe θ_low θ_high fB := by
  simp only [isTetherCollisionSafe_iff, tetherBodyElevationAngle_smul_pos hc,
    smul_ne_zero_iff, ne_of_gt hc, ne_eq, not_false_eq_true, true_and]

/-- Collision safety of `Papers.arxiv_2407_14258.aircraftTetherForceB` transfers nonzero force
directly from
$\mathbf{f}_0 \neq 0$. -/
theorem isTetherCollisionSafe_aircraftTetherForceB (φ θ ψ ζ θ_low θ_high : ℝ) (f0 : ℝ³) :
    IsTetherCollisionSafe θ_low θ_high (aircraftTetherForceB φ θ ψ ζ f0) ↔
      f0 ≠ 0 ∧ θ_low ≤ tetherBodyElevationAngle (aircraftTetherForceB φ θ ψ ζ f0) ∧
        tetherBodyElevationAngle (aircraftTetherForceB φ θ ψ ζ f0) ≤ θ_high := by
  have hne : aircraftTetherForceB φ θ ψ ζ f0 ≠ 0 ↔ f0 ≠ 0 := by
    rw [ne_eq, ne_eq, ← norm_eq_zero, ← norm_eq_zero (a := f0), norm_aircraftTetherForceB]
  rw [isTetherCollisionSafe_iff, hne]

/-- Positive benchmark: the horizontal unit vector $e_0$ satisfies
`Papers.arxiv_2407_14258.IsTetherCollisionSafe`
for symmetric angle bounds $[-\pi/4, \pi/4]$. -/
theorem isTetherCollisionSafe_basis_zero :
    IsTetherCollisionSafe (-(Real.pi / 4)) (Real.pi / 4)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
  have hon := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have he0 : EuclideanSpace.basisFun (Fin 3) ℝ 0 ≠ 0 := hon.ne_zero 0
  have hang : tetherBodyElevationAngle (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 := by
    rw [tetherBodyElevationAngle_eq_zero_iff he0]
    simp [EuclideanSpace.basisFun_apply]
  rw [isTetherCollisionSafe_iff, hang]
  refine ⟨he0, ?_, ?_⟩ <;> linarith [Real.pi_pos]

/-- Negative benchmark: the zero force vector violates
`Papers.arxiv_2407_14258.IsTetherCollisionSafe`. -/
theorem not_isTetherCollisionSafe_zero (θ_low θ_high : ℝ) :
    ¬ IsTetherCollisionSafe θ_low θ_high 0 := by
  simp

end AircraftTetherForceAndCollision

section IndexOneDAEReduction

/-- **Semi-explicit Index-1 DAE local ODE reduction**: given a $C^1$ algebraic equation
$g : E_1 \times E_2 \to F$ on an open set $s$ vanishing at $u_0 = (x_0, z_0) \in s$ whose
partial derivative $\partial_z g(u_0)$ is invertible as a continuous linear map, there exist an
open neighborhood $U$ of $x_0$ and a $C^1$ map $\zeta : E_1 \to E_2$ on $U$ such that
$\zeta(x_0) = z_0$, $g(x, \zeta(x)) = 0$ on $U$, and $g(x, z) = 0 \iff z = \zeta(x)$ near
$u_0$. -/
theorem indexOneDAE_local_branch
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E₁ × E₂ → F} {s : Set (E₁ × E₂)} {u₀ : E₁ × E₂}
    (hg : ContDiffOn ℝ 1 g s) (hs : IsOpen s) (hu₀ : u₀ ∈ s) (hg₀ : g u₀ = 0)
    (hi : (fderiv ℝ g u₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∃ U : Set E₁, ∃ ζ : E₁ → E₂,
      IsOpen U ∧ u₀.1 ∈ U ∧ ContDiffOn ℝ 1 ζ U ∧ ζ u₀.1 = u₀.2 ∧
      (∀ x ∈ U, g (x, ζ x) = 0) ∧
      (∀ᶠ v in 𝓝 u₀, g v = 0 ↔ v.2 = ζ v.1) := by
  have hgu : ContDiffAt ℝ 1 g u₀ := hg.contDiffAt (hs.mem_nhds hu₀)
  have hstrict : HasStrictFDerivAt g (fderiv ℝ g u₀) u₀ :=
    hgu.hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨U₀, hU₀_open, huU₀, hζ_diff⟩ :=
    hg.exists_isOpen_contDiffOn_implicitFunction hs hu₀ one_ne_zero hi
  let ζ : E₁ → E₂ := hgu.implicitFunction one_ne_zero hi
  have hζ_def : ζ = hstrict.implicitFunctionOfProdDomain hi :=
    hgu.implicitFunction_def one_ne_zero hi
  have hζ_self : ζ u₀.1 = u₀.2 := hgu.implicitFunction_apply_self one_ne_zero hi
  have hζ_ev : ∀ᶠ x in 𝓝 u₀.1, g (x, ζ x) = 0 := by
    have h1 := hstrict.eventually_apply_implicitFunctionOfProdDomain hi
    rw [← hζ_def, hg₀] at h1
    exact h1
  have h_equiv : ∀ᶠ v in 𝓝 u₀, g v = 0 ↔ v.2 = ζ v.1 := by
    have h1 := hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
    rw [← hζ_def, hg₀] at h1
    filter_upwards [h1] with v hv
    exact hv.trans eq_comm
  let V : Set E₁ := interior {x : E₁ | g (x, ζ x) = 0}
  refine ⟨U₀ ∩ V, ζ, hU₀_open.inter isOpen_interior, ⟨huU₀, mem_interior_iff_mem_nhds.mpr hζ_ev⟩,
    hζ_diff.mono Set.inter_subset_left, hζ_self, fun x hx ↦ interior_subset hx.2, h_equiv⟩

/-- **DAE trajectory ODE reduction**: any continuous trajectory $(x(t), z(t))$ passing through
$u_0 = (x_0, z_0)$ at $t_0$ that solves the semi-explicit index-1 DAE
$\dot{x}(t) = f(x(t), u(t), z(t))$, $g(x(t), z(t)) = 0$ near $t_0$ satisfies
$z(t) = \zeta(x(t))$ and the pure reduced ODE $\dot{x}(t) = f(x(t), u(t), \zeta(x(t)))$ on a
neighborhood of $t_0$, where $\zeta$ is the $C^1$ local branch from
`Papers.arxiv_2407_14258.indexOneDAE_local_branch`. -/
theorem indexOneDAE_trajectory_ode_reduction
    {E₁ E₂ F U_ctrl : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E₁ × E₂ → F} {s : Set (E₁ × E₂)} {u₀ : E₁ × E₂}
    (hg : ContDiffOn ℝ 1 g s) (hs : IsOpen s) (hu₀ : u₀ ∈ s) (hg₀ : g u₀ = 0)
    (hi : (fderiv ℝ g u₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    {f : E₁ → U_ctrl → E₂ → E₁} {x : ℝ → E₁} {z : ℝ → E₂} {u : ℝ → U_ctrl} {t₀ : ℝ}
    (hx_cont : ContinuousAt x t₀) (hz_cont : ContinuousAt z t₀)
    (hxt₀ : x t₀ = u₀.1) (hzt₀ : z t₀ = u₀.2)
    (hg_traj : ∀ᶠ t in 𝓝 t₀, g (x t, z t) = 0)
    (hode : ∀ᶠ t in 𝓝 t₀, HasDerivAt x (f (x t) (u t) (z t)) t) :
    ∃ U : Set E₁, ∃ ζ : E₁ → E₂,
      IsOpen U ∧ u₀.1 ∈ U ∧ ContDiffOn ℝ 1 ζ U ∧ ζ u₀.1 = u₀.2 ∧
      (∀ᶠ t in 𝓝 t₀, z t = ζ (x t) ∧ HasDerivAt x (f (x t) (u t) (ζ (x t))) t) := by
  obtain ⟨U, ζ, hU_open, huU, hζ_diff, hζ_self, -, h_equiv⟩ :=
    indexOneDAE_local_branch hg hs hu₀ hg₀ hi
  have htend : Tendsto (fun t ↦ (x t, z t)) (𝓝 t₀) (𝓝 u₀) := by
    rw [show u₀ = (x t₀, z t₀) from Prod.ext hxt₀.symm hzt₀.symm]
    exact hx_cont.prodMk hz_cont
  refine ⟨U, ζ, hU_open, huU, hζ_diff, hζ_self, ?_⟩
  filter_upwards [htend.eventually h_equiv, hg_traj, hode] with t hteq hgt hdt
  have hzt : z t = ζ (x t) := hteq.mp hgt
  exact ⟨hzt, hzt ▸ hdt⟩

end IndexOneDAEReduction

section MasslessTetherDAEJacobian

/-- Algebraic consistency residual map
$\mathbf{g}(\mathbf{p}_a, \mathbf{z}) = \mathbf{p}_a - \mathbf{p}_0^{\mathrm{massless}}(\mathbf{z})$
for the massless rigid-tether boundary value problem. -/
noncomputable def masslessTetherAlgMap (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    (z : Fin 3 → ℝ) : ℝ³ :=
  p_a - masslessTetherNodeTipPos p lTether z

/-- Definitional unfolding of `Papers.arxiv_2407_14258.masslessTetherAlgMap`. -/
theorem masslessTetherAlgMap_def (p : TetherParams) (lTether : ℝ) (p_a : ℝ³) (z : Fin 3 → ℝ) :
    masslessTetherAlgMap p lTether p_a z = p_a - masslessTetherNodeTipPos p lTether z := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2407_14258.masslessTetherAlgMap`. -/
theorem masslessTetherAlgMap_apply (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    (z : Fin 3 → ℝ) (i : Fin 3) :
    (masslessTetherAlgMap p lTether p_a z).ofLp i =
      p_a.ofLp i - (masslessTetherNodeTipPos p lTether z).ofLp i := rfl

/-- Evaluating `Papers.arxiv_2407_14258.masslessTetherAlgMap` at the massless tip position gives
zero residual. -/
@[simp]
theorem masslessTetherAlgMap_self (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    masslessTetherAlgMap p lTether (masslessTetherNodeTipPos p lTether z) z = 0 := by
  rw [masslessTetherAlgMap_def, sub_self]

/-- Vanishing of `Papers.arxiv_2407_14258.masslessTetherAlgMap` is equivalent to matching the
aircraft position. -/
theorem masslessTetherAlgMap_eq_zero_iff (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgMap p lTether p_a z = 0 ↔
      masslessTetherNodeTipPos p lTether z = p_a := by
  rw [masslessTetherAlgMap_def, sub_eq_zero, eq_comm]

/-- Explicit $3 \times 3$ Jacobian matrix $\frac{\partial \mathbf{g}}{\partial \mathbf{z}}$
of `Papers.arxiv_2407_14258.masslessTetherAlgMap` with respect to $\mathbf{z} = (\phi_N, \theta_N,
T)^\top$ in
the positive-tension half-space $z_2 > 0$. -/
noncomputable def masslessTetherAlgJacobian (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ls := segmentNomLength p lTether
  let rad :=
    ls + (p.numInternalNodes : ℝ) * ls * (1 + z 2 / (p.youngModulus * p.area))
  let comp := (p.numInternalNodes : ℝ) * ls / (p.youngModulus * p.area)
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then rad * Real.sin (z 1) * Real.sin (z 0)
      else if j = 1 then -(rad * Real.cos (z 1) * Real.cos (z 0))
      else -(comp * Real.sin (z 1) * Real.cos (z 0))
    else if i = 1 then
      if j = 0 then -(rad * Real.cos (z 0))
      else if j = 1 then 0
      else -(comp * Real.sin (z 0))
    else
      if j = 0 then rad * Real.cos (z 1) * Real.sin (z 0)
      else if j = 1 then rad * Real.sin (z 1) * Real.cos (z 0)
      else -(comp * Real.cos (z 1) * Real.cos (z 0))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
theorem masslessTetherAlgJacobian_def (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z =
      let ls := segmentNomLength p lTether
      let rad :=
        ls + (p.numInternalNodes : ℝ) * ls * (1 + z 2 / (p.youngModulus * p.area))
      let comp := (p.numInternalNodes : ℝ) * ls / (p.youngModulus * p.area)
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then rad * Real.sin (z 1) * Real.sin (z 0)
          else if j = 1 then -(rad * Real.cos (z 1) * Real.cos (z 0))
          else -(comp * Real.sin (z 1) * Real.cos (z 0))
        else if i = 1 then
          if j = 0 then -(rad * Real.cos (z 0))
          else if j = 1 then 0
          else -(comp * Real.sin (z 0))
        else
          if j = 0 then rad * Real.cos (z 1) * Real.sin (z 0)
          else if j = 1 then rad * Real.sin (z 1) * Real.cos (z 0)
          else -(comp * Real.cos (z 1) * Real.cos (z 0)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
theorem masslessTetherAlgJacobian_apply (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ)
    (i j : Fin 3) :
    masslessTetherAlgJacobian p lTether z i j =
      let ls := segmentNomLength p lTether
      let rad :=
        ls + (p.numInternalNodes : ℝ) * ls * (1 + z 2 / (p.youngModulus * p.area))
      let comp := (p.numInternalNodes : ℝ) * ls / (p.youngModulus * p.area)
      if i = 0 then
        if j = 0 then rad * Real.sin (z 1) * Real.sin (z 0)
        else if j = 1 then -(rad * Real.cos (z 1) * Real.cos (z 0))
        else -(comp * Real.sin (z 1) * Real.cos (z 0))
      else if i = 1 then
        if j = 0 then -(rad * Real.cos (z 0))
        else if j = 1 then 0
        else -(comp * Real.sin (z 0))
      else
        if j = 0 then rad * Real.cos (z 1) * Real.sin (z 0)
        else if j = 1 then rad * Real.sin (z 1) * Real.cos (z 0)
        else -(comp * Real.cos (z 1) * Real.cos (z 0)) := rfl

/-- $(0, 0)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_zero_zero (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 0 0 =
      (segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) *
        Real.sin (z 1) * Real.sin (z 0) := rfl

/-- $(0, 1)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_zero_one (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 0 1 =
      -((segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) *
        Real.cos (z 1) * Real.cos (z 0)) := rfl

/-- $(0, 2)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_zero_two (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 0 2 =
      -((p.numInternalNodes : ℝ) * segmentNomLength p lTether / (p.youngModulus * p.area) *
        Real.sin (z 1) * Real.cos (z 0)) := rfl

/-- $(1, 0)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_one_zero (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 1 0 =
      -((segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) *
        Real.cos (z 0)) := rfl

/-- $(1, 1)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_one_one (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 1 1 = 0 := rfl

/-- $(1, 2)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_one_two (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 1 2 =
      -((p.numInternalNodes : ℝ) * segmentNomLength p lTether / (p.youngModulus * p.area) *
        Real.sin (z 0)) := rfl

/-- $(2, 0)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_two_zero (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 2 0 =
      (segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) *
        Real.cos (z 1) * Real.sin (z 0) := rfl

/-- $(2, 1)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_two_one (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 2 1 =
      (segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) *
        Real.sin (z 1) * Real.cos (z 0) := rfl

/-- $(2, 2)$ entry of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
@[simp]
theorem masslessTetherAlgJacobian_apply_two_two (p : TetherParams) (lTether : ℝ)
    (z : Fin 3 → ℝ) :
    masslessTetherAlgJacobian p lTether z 2 2 =
      -((p.numInternalNodes : ℝ) * segmentNomLength p lTether / (p.youngModulus * p.area) *
        Real.cos (z 1) * Real.cos (z 0)) := rfl

private noncomputable def masslessTetherAlgClosed (p : TetherParams) (lTether : ℝ)
    (p_a : ℝ³) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦
    let ls := segmentNomLength p lTether
    let rad := ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / (p.youngModulus * p.area))
    p_a.ofLp i - rad * (winchUnitDir (y 0) (y 1)).ofLp i

private lemma masslessTetherAlgMap_eventuallyEq_closed (p : TetherParams) (lTether : ℝ)
    (p_a : ℝ³) {z : Fin 3 → ℝ} (hz : 0 < z 2) :
    (fun y : Fin 3 → ℝ ↦ (masslessTetherAlgMap p lTether p_a y).ofLp) =ᶠ[𝓝 z]
      masslessTetherAlgClosed p lTether p_a := by
  have hopen : IsOpen {y : Fin 3 → ℝ | 0 < y 2} :=
    isOpen_Ioi.preimage (continuous_apply 2)
  filter_upwards [hopen.mem_nhds hz] with y hy
  ext i
  rw [masslessTetherAlgMap_apply, masslessTetherNodeTipPos_eq_closedForm p lTether hy,
    PiLp.smul_apply, smul_eq_mul]
  rfl

private lemma hasFDerivAt_masslessTetherAlgClosed (p : TetherParams) (lTether : ℝ)
    (p_a : ℝ³) (z : Fin 3 → ℝ) :
    HasFDerivAt (masslessTetherAlgClosed p lTether p_a)
      (Matrix.toLin' (masslessTetherAlgJacobian p lTether z)).toContinuousLinearMap z := by
  let proj0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let proj1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) proj0 z := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) proj1 z := proj1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) proj2 z := proj2.hasFDerivAt
  have hcos0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 0))
      ((-Real.sin (z 0)) • proj0) z := hp0.cos
  have hsin0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 0))
      ((Real.cos (z 0)) • proj0) z := hp0.sin
  have hcos1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.cos (y 1))
      ((-Real.sin (z 1)) • proj1) z := hp1.cos
  have hsin1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.sin (y 1))
      ((Real.cos (z 1)) • proj1) z := hp1.sin
  let ls := segmentNomLength p lTether
  let ea := p.youngModulus * p.area
  let rad := ls + (p.numInternalNodes : ℝ) * ls * (1 + z 2 / ea)
  let comp := (p.numInternalNodes : ℝ) * ls / ea
  have hrad : HasFDerivAt (fun y : Fin 3 → ℝ ↦
      ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / ea)) (comp • proj2) z := by
    have hdiv : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2 / ea) ((ea⁻¹) • proj2) z := by
      simpa [div_eq_inv_mul] using hp2.const_mul ea⁻¹
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦
        ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / ea))
        (((p.numInternalNodes : ℝ) * ls) • ((ea⁻¹) • proj2)) z :=
      ((hdiv.const_add 1).const_mul ((p.numInternalNodes : ℝ) * ls)).const_add ls
    refine h1.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, proj2, ContinuousLinearMap.proj_apply, smul_eq_mul, comp]
    ring
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 0) _ z
    have hcoord : (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 0) =
        fun y ↦ p_a.ofLp 0 -
          (ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / ea)) *
            (Real.sin (y 1) * Real.cos (y 0)) := by
      ext y
      simp [masslessTetherAlgClosed, winchUnitDir_apply_zero, ls, ea]
    rw [hcoord]
    refine ((hrad.fun_mul (hsin1.fun_mul hcos0)).const_sub (p_a.ofLp 0)).congr_fderiv ?_
    ext v
    simp only [Fin.zero_eta, Fin.isValue, ContinuousLinearMap.comp_apply, proj0, proj1, proj2,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, _root_.neg_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, masslessTetherAlgJacobian_apply, ↓reduceIte,
      Fin.reduceEq, ls, ea, comp, div_eq_mul_inv, mul_inv]
    ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 1) _ z
    have hcoord : (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 1) =
        fun y ↦ p_a.ofLp 1 -
          (ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / ea)) * Real.sin (y 0) := by
      ext y
      simp [masslessTetherAlgClosed, winchUnitDir_apply_one, ls, ea]
    rw [hcoord]
    refine ((hrad.fun_mul hsin0).const_sub (p_a.ofLp 1)).congr_fderiv ?_
    ext v
    simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.comp_apply, proj0, proj2,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, _root_.neg_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, masslessTetherAlgJacobian_apply, one_ne_zero, ↓reduceIte,
      Fin.reduceEq, zero_mul, add_zero, ls, ea, comp, div_eq_mul_inv, mul_inv]
    ring
  · change HasFDerivAt (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 2) _ z
    have hcoord : (fun y : Fin 3 → ℝ ↦ masslessTetherAlgClosed p lTether p_a y 2) =
        fun y ↦ p_a.ofLp 2 -
          (ls + (p.numInternalNodes : ℝ) * ls * (1 + y 2 / ea)) *
            (Real.cos (y 1) * Real.cos (y 0)) := by
      ext y
      simp [masslessTetherAlgClosed, winchUnitDir_apply_two, ls, ea]
    rw [hcoord]
    refine ((hrad.fun_mul (hcos1.fun_mul hcos0)).const_sub (p_a.ofLp 2)).congr_fderiv ?_
    ext v
    simp only [Fin.reduceFinMk, Fin.isValue, ContinuousLinearMap.comp_apply, proj0, proj1, proj2,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, _root_.neg_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, masslessTetherAlgJacobian_apply, Fin.reduceEq, ↓reduceIte,
      ls, ea, comp, div_eq_mul_inv, mul_inv]
    ring

/-- Fréchet derivative of the coordinate map `z ↦ (Papers.arxiv_2407_14258.masslessTetherAlgMap p
lTether p_a z).ofLp`
at any positive-tension point $z_2 > 0$, given by
`Papers.arxiv_2407_14258.masslessTetherAlgJacobian`. -/
theorem hasFDerivAt_masslessTetherAlgMap (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    {z : Fin 3 → ℝ} (hz : 0 < z 2) :
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ (masslessTetherAlgMap p lTether p_a y).ofLp)
      (Matrix.toLin' (masslessTetherAlgJacobian p lTether z)).toContinuousLinearMap z :=
  (hasFDerivAt_masslessTetherAlgClosed p lTether p_a z).congr_of_eventuallyEq
    (masslessTetherAlgMap_eventuallyEq_closed p lTether p_a hz)

/-- Fréchet derivative of `Papers.arxiv_2407_14258.masslessTetherAlgMap p lTether p_a` into
`EuclideanSpace ℝ (Fin 3)`
at any positive-tension point $z_2 > 0$. -/
theorem hasFDerivAt_masslessTetherAlgMap_euclid (p : TetherParams) (lTether : ℝ) (p_a : ℝ³)
    {z : Fin 3 → ℝ} (hz : 0 < z 2) :
    HasFDerivAt (masslessTetherAlgMap p lTether p_a)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        (Matrix.toLin' (masslessTetherAlgJacobian p lTether z)).toContinuousLinearMap) z := by
  have he := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (masslessTetherAlgMap p lTether p_a z).ofLp).comp z
    (hasFDerivAt_masslessTetherAlgMap p lTether p_a hz)
  simpa only [Function.comp_def, toLp_ofLp] using he

/-- Exact signed determinant of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`:
$\det J(\mathbf{z}) = R(z_2)^2 \frac{N L_s}{E A} \cos(z_0)$. -/
theorem det_masslessTetherAlgJacobian (p : TetherParams) (lTether : ℝ) (z : Fin 3 → ℝ) :
    (masslessTetherAlgJacobian p lTether z).det =
      (segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) ^ 2 *
        ((p.numInternalNodes : ℝ) * segmentNomLength p lTether /
          (p.youngModulus * p.area)) *
        Real.cos (z 0) := by
  rw [Matrix.det_fin_three]
  simp only [masslessTetherAlgJacobian_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, sub_zero]
  have hθ : Real.sin (z 1) ^ 2 + Real.cos (z 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (z 1)
  have hφ : Real.sin (z 0) ^ 2 + Real.cos (z 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (z 0)
  set ls := segmentNomLength p lTether
  set rad := ls + (p.numInternalNodes : ℝ) * ls * (1 + z 2 / (p.youngModulus * p.area))
  set comp := (p.numInternalNodes : ℝ) * ls / (p.youngModulus * p.area)
  linear_combination
    (rad ^ 2 * comp * Real.cos (z 0) * Real.sin (z 0) ^ 2) * hθ +
    (rad ^ 2 * comp * Real.cos (z 0) ^ 3) * hθ +
    (rad ^ 2 * comp * Real.cos (z 0)) * hφ

/-- Exact absolute determinant of `Papers.arxiv_2407_14258.masslessTetherAlgJacobian` for
nonnegative tether
length $l_{\mathrm{tether}} \ge 0$. -/
theorem abs_det_masslessTetherAlgJacobian (p : TetherParams) {lTether : ℝ} (hl : 0 ≤ lTether)
    (z : Fin 3 → ℝ) :
    |(masslessTetherAlgJacobian p lTether z).det| =
      (segmentNomLength p lTether +
          (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
            (1 + z 2 / (p.youngModulus * p.area))) ^ 2 *
        ((p.numInternalNodes : ℝ) * segmentNomLength p lTether /
          (p.youngModulus * p.area)) *
        |Real.cos (z 0)| := by
  have hls : 0 ≤ segmentNomLength p lTether := by
    rw [segmentNomLength_def]
    positivity
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hcoeff : 0 ≤ (segmentNomLength p lTether +
      (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
        (1 + z 2 / (p.youngModulus * p.area))) ^ 2 *
      ((p.numInternalNodes : ℝ) * segmentNomLength p lTether /
        (p.youngModulus * p.area)) := by
    positivity
  rw [det_masslessTetherAlgJacobian, abs_mul, abs_of_nonneg hcoeff]

/-- Exact invertibility criterion for `Papers.arxiv_2407_14258.masslessTetherAlgJacobian`: for
positive tether length
$l_{\mathrm{tether}} > 0$ and positive winch tension $z_2 > 0$, the Jacobian is invertible if and
only if $\cos(z_0) \neq 0$ (using standing $N \ge 1$ from `Papers.arxiv_2407_14258.TetherParams`).
-/
theorem isUnit_masslessTetherAlgJacobian_iff (p : TetherParams) {lTether : ℝ} (hl : 0 < lTether)
    {z : Fin 3 → ℝ} (hz : 0 < z 2) :
    IsUnit (masslessTetherAlgJacobian p lTether z) ↔ Real.cos (z 0) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_masslessTetherAlgJacobian, isUnit_iff_ne_zero]
  have hN : (0 : ℝ) < (p.numInternalNodes : ℝ) := by
    exact_mod_cast p.numInternalNodes_pos
  have hls : 0 < segmentNomLength p lTether := segmentNomLength_pos p hl
  have hea : 0 < p.youngModulus * p.area := mul_pos p.youngModulus_pos p.area_pos
  have hrad_pos : 0 < segmentNomLength p lTether +
      (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
        (1 + z 2 / (p.youngModulus * p.area)) := by
    positivity
  have hrad_sq_ne : (segmentNomLength p lTether +
      (p.numInternalNodes : ℝ) * segmentNomLength p lTether *
        (1 + z 2 / (p.youngModulus * p.area))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt hrad_pos)
  have hcomp_pos : 0 < (p.numInternalNodes : ℝ) * segmentNomLength p lTether /
      (p.youngModulus * p.area) := by positivity
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hrad_sq_ne,
    and_iff_right (ne_of_gt hcomp_pos)]

/-- **Local implicit branch for the massless tether algebraic constraint**: whenever
$l_{\mathrm{tether}} > 0$, $z_{0,2} > 0$, $\cos(z_{0,0}) \neq 0$, and
$\mathbf{g}(\mathbf{p}_{a,0}, \mathbf{z}_0) = 0$, there exist an open neighborhood $U$ of
$\mathbf{p}_{a,0}$ and a $C^1$ local solver $\zeta : \mathbb{R}^3 \to \mathbb{R}^3$ satisfying
$\zeta(\mathbf{p}_{a,0}) = \mathbf{z}_0$, solving the massless tether algebraic map on $U$, and
uniquely parametrizing its zero locus near $(\mathbf{p}_{a,0}, \mathbf{z}_0)$. -/
theorem masslessTetherAlgMap_has_local_implicit_branch (p : TetherParams)
    {lTether : ℝ} (hl : 0 < lTether)
    {p_a₀ : ℝ³} {z₀ : Fin 3 → ℝ} (hz₀ : 0 < z₀ 2) (hcos : Real.cos (z₀ 0) ≠ 0)
    (hroot : masslessTetherAlgMap p lTether p_a₀ z₀ = 0) :
    ∃ U : Set ℝ³, ∃ ζ : ℝ³ → Fin 3 → ℝ,
      IsOpen U ∧ p_a₀ ∈ U ∧ ContDiffOn ℝ 1 ζ U ∧ ζ p_a₀ = z₀ ∧
      (∀ p_a ∈ U, masslessTetherAlgMap p lTether p_a (ζ p_a) = 0) ∧
      (∀ᶠ v in 𝓝 (p_a₀, z₀),
        masslessTetherAlgMap p lTether v.1 v.2 = 0 ↔ v.2 = ζ v.1) := by
  let g : ℝ³ × (Fin 3 → ℝ) → ℝ³ := fun v ↦ masslessTetherAlgMap p lTether v.1 v.2
  let s : Set (ℝ³ × (Fin 3 → ℝ)) := {v | 0 < v.2 2}
  have hs : IsOpen s := isOpen_Ioi.preimage ((continuous_apply 2).comp continuous_snd)
  have hu₀ : (p_a₀, z₀) ∈ s := hz₀
  let ls := segmentNomLength p lTether
  let ea := p.youngModulus * p.area
  let gSmooth : ℝ³ × (Fin 3 → ℝ) → ℝ³ := fun v ↦
    v.1 - (ls + (p.numInternalNodes : ℝ) * ls * (1 + v.2 2 / ea)) •
      winchUnitDir (v.2 0) (v.2 1)
  have hgSmooth_diff : ContDiff ℝ 1 gSmooth := by
    have hrad : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦
        ls + (p.numInternalNodes : ℝ) * ls * (1 + v.2 2 / ea)) := by
      have h2 : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦ v.2 2) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.comp
          contDiff_snd
      exact contDiff_const.add (contDiff_const.mul (contDiff_const.add (h2.div_const ea)))
    have hdir : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦
        winchUnitDir (v.2 0) (v.2 1)) := by
      have h0 : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦ v.2 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.comp
          contDiff_snd
      have h1 : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦ v.2 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.comp
          contDiff_snd
      have hpi : ContDiff ℝ 1 (fun v : ℝ³ × (Fin 3 → ℝ) ↦
          (winchUnitDir (v.2 0) (v.2 1)).ofLp) := by
        refine contDiff_pi' fun i ↦ ?_
        fin_cases i
        · simpa [winchUnitDir_apply_zero] using (h1.sin).mul (h0.cos)
        · simpa [winchUnitDir_apply_one] using h0.sin
        · simpa [winchUnitDir_apply_two] using (h1.cos).mul (h0.cos)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hpi
    exact contDiff_fst.sub (hrad.fun_smul hdir)
  have hg_congr : ∀ v ∈ s, g v = gSmooth v := fun v hv ↦ by
    simp only [g, gSmooth, masslessTetherAlgMap_def,
      masslessTetherNodeTipPos_eq_closedForm p lTether hv, ls, ea]
  have hg_diff : ContDiffOn ℝ 1 g s := hgSmooth_diff.contDiffOn.congr hg_congr
  have hg_at : DifferentiableAt ℝ g (p_a₀, z₀) :=
    (hg_diff.contDiffAt (hs.mem_nhds hu₀)).differentiableAt one_ne_zero
  have hslice_deriv : HasFDerivAt (fun z : Fin 3 → ℝ ↦ g (p_a₀, z))
      (fderiv ℝ g (p_a₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ³ (Fin 3 → ℝ)) z₀ := by
    have hinr : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (p_a₀, z))
        (ContinuousLinearMap.inr ℝ ℝ³ (Fin 3 → ℝ)) z₀ :=
      (hasFDerivAt_const p_a₀ z₀).prodMk (hasFDerivAt_id z₀)
    exact hg_at.hasFDerivAt.comp z₀ hinr
  have hpart_eq : fderiv ℝ g (p_a₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ³ (Fin 3 → ℝ) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘L
        (Matrix.toLin' (masslessTetherAlgJacobian p lTether z₀)).toContinuousLinearMap :=
    hslice_deriv.unique (hasFDerivAt_masslessTetherAlgMap_euclid p lTether p_a₀ hz₀)
  have hJ_unit : IsUnit (masslessTetherAlgJacobian p lTether z₀) :=
    (isUnit_masslessTetherAlgJacobian_iff p hl hz₀).mpr hcos
  have hJ_det : IsUnit (masslessTetherAlgJacobian p lTether z₀).det :=
    (Matrix.isUnit_iff_isUnit_det (masslessTetherAlgJacobian p lTether z₀)).mp hJ_unit
  let J := masslessTetherAlgJacobian p lTether z₀
  have hlin_inv : ((Matrix.toLin' J).toContinuousLinearMap).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (Matrix.toLin' J⁻¹).toContinuousLinearMap) ?_ ?_
    · ext v i
      simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ_det]
    · ext v i
      simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ_det]
  have hi : (fderiv ℝ g (p_a₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ³ (Fin 3 → ℝ)).IsInvertible := by
    rw [hpart_eq]
    exact ((ContinuousLinearMap.isInvertible_equiv_comp
      (e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm)).mpr hlin_inv)
  exact indexOneDAE_local_branch hg_diff hs hu₀ hroot hi

/-- Non-vacuity benchmark: `Papers.arxiv_2407_14258.sampleTetherParams` at $l_{\mathrm{tether}} =
3$ and
$\mathbf{z}_0 = (0, 0, 1)^\top$ satisfies all hypotheses of
`Papers.arxiv_2407_14258.masslessTetherAlgMap_has_local_implicit_branch`. -/
theorem sample_masslessTetherAlgMap_has_local_implicit_branch :
    let z₀ : Fin 3 → ℝ := ![0, 0, 1]
    let p_a₀ := masslessTetherNodeTipPos sampleTetherParams 3 z₀
    ∃ U : Set ℝ³, ∃ ζ : ℝ³ → Fin 3 → ℝ,
      IsOpen U ∧ p_a₀ ∈ U ∧ ContDiffOn ℝ 1 ζ U ∧ ζ p_a₀ = z₀ ∧
      (∀ p_a ∈ U, masslessTetherAlgMap sampleTetherParams 3 p_a (ζ p_a) = 0) ∧
      (∀ᶠ v in 𝓝 (p_a₀, z₀),
        masslessTetherAlgMap sampleTetherParams 3 v.1 v.2 = 0 ↔ v.2 = ζ v.1) := by
  intro z₀ p_a₀
  refine masslessTetherAlgMap_has_local_implicit_branch sampleTetherParams
    (by norm_num) (by simp [z₀]) (by simp [z₀]) ?_
  rw [masslessTetherAlgMap_eq_zero_iff]

end MasslessTetherDAEJacobian

section ErratumFourCounterexamplesAndRepair

private lemma winchUnitDir_pi_div_two (θ : ℝ) :
    winchUnitDir (Real.pi / 2) θ = toLp 2 ![0, 1, 0] := by
  ext i
  fin_cases i <;>
    simp [winchUnitDir_apply_zero, winchUnitDir_apply_one, winchUnitDir_apply_two]

/-- **Counterexample 1 to the literal Jacobian condition (`clean_main.tex:445`)**:
at $\mathbf{z}_0 = (\pi/2, 1, 100)^\top$, both the literal second coordinate $z_{0,1} = 1 > 0$
and the tension $z_{0,2} = 100 > 0$ are strictly positive, yet the full flexible-tether
shooting residual `Papers.arxiv_2407_14258.tetherAlgebraicResidual` is constant in $\theta_N$
along
$\mathbf{z} = (\pi/2, \theta, 100)^\top$. Consequently its $\theta_N$-derivative vanishes
identically and its Fréchet derivative at $\mathbf{z}_0$ is singular for every `TetherParams`,
`lTether`, `p_a`, `v_a`, `airDensity`, and `windVel`. -/
theorem erratum_fullTether_singular_under_literal_z2_pos
    (p : TetherParams) (lTether : ℝ) (p_a v_a : ℝ³)
    (airDensity : ℝ → ℝ) (windVel : ℝ → ℝ³) :
    let z₀ : Fin 3 → ℝ := ![Real.pi / 2, 1, 100]
    0 < z₀ 1 ∧ 0 < z₀ 2 ∧
      HasDerivAt
        (fun θ ↦ tetherAlgebraicResidual p lTether p_a v_a airDensity windVel
          ![Real.pi / 2, θ, 100]) 0 1 ∧
      fderiv ℝ (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel) z₀
        (Pi.single 1 1) = 0 ∧
      ¬ (fderiv ℝ (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel)
          z₀).IsInvertible := by
  intro z₀
  have hz1 : 0 < z₀ 1 := by simp [z₀]
  have hz2 : 0 < z₀ 2 := by simp [z₀]
  have hconst : ∀ θ : ℝ,
      tetherAlgebraicResidual p lTether p_a v_a airDensity windVel ![Real.pi / 2, θ, 100] =
        tetherAlgebraicResidual p lTether p_a v_a airDensity windVel z₀ := by
    intro θ
    have hstate : ∀ k : ℕ,
        tetherShootState p lTether p_a v_a airDensity windVel ![Real.pi / 2, θ, 100] k =
          tetherShootState p lTether p_a v_a airDensity windVel z₀ k := by
      intro k
      induction k with
      | zero =>
          simp [tetherShootState_zero, winchForceN_def, winchNodePosN_def,
            winchUnitDir_pi_div_two, z₀]
      | succ k ih =>
          rw [tetherShootState_succ, tetherShootState_succ, ih]
    simp [tetherAlgebraicResidual_def, tetherShootChain_def, hstate]
  have hderiv : HasDerivAt
      (fun θ ↦ tetherAlgebraicResidual p lTether p_a v_a airDensity windVel
        ![Real.pi / 2, θ, 100]) 0 1 := by
    have heq : (fun θ ↦ tetherAlgebraicResidual p lTether p_a v_a airDensity windVel
        ![Real.pi / 2, θ, 100]) =
        fun _ ↦ tetherAlgebraicResidual p lTether p_a v_a airDensity windVel z₀ :=
      funext hconst
    rw [heq]
    exact hasDerivAt_const 1 _
  have hfderiv : fderiv ℝ (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel) z₀
      (Pi.single 1 1) = 0 := by
    by_cases hd : DifferentiableAt ℝ
        (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel) z₀
    · have hline : HasDerivAt (fun θ : ℝ ↦ (![Real.pi / 2, θ, 100] : Fin 3 → ℝ))
          (Pi.single 1 1) 1 := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        fin_cases i
        · simpa using hasDerivAt_const (1 : ℝ) (Real.pi / 2)
        · simpa using hasDerivAt_id' (1 : ℝ)
        · simpa using hasDerivAt_const (1 : ℝ) (100 : ℝ)
      have hcomp := hd.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline
      have hcomp_eq : (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel ∘
          fun θ ↦ ![Real.pi / 2, θ, 100]) =
          fun θ ↦ tetherAlgebraicResidual p lTether p_a v_a airDensity windVel
            ![Real.pi / 2, θ, 100] := rfl
      rw [hcomp_eq] at hcomp
      exact hcomp.unique hderiv
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  have hnot_inv :
      ¬ (fderiv ℝ (tetherAlgebraicResidual p lTether p_a v_a airDensity windVel)
          z₀).IsInvertible := by
    intro hinv
    have hinj := hinv.injective
    have hzero := hinj (hfderiv.trans (map_zero _).symm)
    have h1 := congrFun hzero 1
    simp at h1
  exact ⟨hz1, hz2, hderiv, hfderiv, hnot_inv⟩

/-- **Repaired nonsingularity theorem (`clean_main.tex:445`)**: if $l_{\mathrm{tether}} > 0$,
the winch tension is positive ($T = z_2 > 0$), and the first lumped mass near the winch has strict
ground clearance $(\mathbf{p}_N)_z > 0$ (replacing the literal angle inequality on $\theta_N$), then
$\cos(\phi_N) \neq 0$ and `Papers.arxiv_2407_14258.masslessTetherAlgJacobian` is invertible (using
standing $N \ge 1$
from `Papers.arxiv_2407_14258.TetherParams`). -/
theorem isUnit_masslessTetherAlgJacobian_of_groundClearance
    (p : TetherParams) {lTether : ℝ} (hl : 0 < lTether)
    {z : Fin 3 → ℝ} (hz : 0 < z 2)
    (hground : 0 < (winchNodePosN (segmentNomLength p lTether) z).ofLp 2) :
    Real.cos (z 0) ≠ 0 ∧ IsUnit (masslessTetherAlgJacobian p lTether z) := by
  have hcos : Real.cos (z 0) ≠ 0 := by
    intro h0
    rw [winchNodePosN_apply, winchUnitDir_apply_two, h0, mul_zero, mul_zero] at hground
    exact lt_irrefl (0 : ℝ) hground
  exact ⟨hcos, (isUnit_masslessTetherAlgJacobian_iff p hl hz).mpr hcos⟩

end ErratumFourCounterexamplesAndRepair

end

end Papers.arxiv_2407_14258
