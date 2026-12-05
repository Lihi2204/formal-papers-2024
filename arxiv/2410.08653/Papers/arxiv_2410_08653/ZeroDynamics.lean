module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08653.ConstrainedDynamics
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.RegularVNHC
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.VirtualConstraints

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Inertially Actuated Zero Dynamics and Acrobot Regularity

Formalizes inertially actuated mechanical systems (`assm:inertially-actuated`), graph-form
virtual nonholonomic constraints $q_a = f(q_u, p_u)$, the explicit zero dynamics theorem
(`thm:zero-dynamics`, `eqn:qpu-dynamics`, `eqn:g-qpu`), acrobot regularity for
$q_a = f(p_u)$ (`prop:acrobot-fpu-regular`), the lifted acrobot equations equivalence
`isMechHamiltonianCurve_acrobot_iff` (`eq:acrobot:model`), and specialization to the proposed
arctangent VNHC (`eqn:acrobot-constrained-dynamics`) from Sections 2, 3.2, and 4 of
Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`).

## Main declarations

* `unactInertiaGrad`, `IsInertiallyActuated`,
  `unactInvInertiaGrad_eq_zero_of_isInertiallyActuated`,
  `matM_eq_zero_of_isInertiallyActuated`, `isInertiallyActuated_acrobot`:
  inertially actuated assumption (`assm:inertially-actuated`), vanishing of $\mathcal{M}(q, p)$,
  and verification for the acrobot.
* `unactFlags`, `actFlags`, `unactConfig`, `actConfig`, `graphVNHC`,
  `dh_pa_graphVNHC_eq_zero`, `decouplingMatrix_graphVNHC_of_isInertiallyActuated`:
  graph VNHCs $h(q, p_u) = q_a - f(q_u, p_u)$ and their decoupling structure.
* `zeroDynamicsMomentum`, `actProjMatrix_mulVec_eq_zeroDynamicsMomentum`,
  `zero_dynamics_of_isInertiallyActuated`:
  explicit actuated momentum $g(q_u, p_u)$ (`eqn:g-qpu`) and constrained dynamics
  (`thm:zero-dynamics`, `eqn:qpu-dynamics`).
* `isMechHamiltonianCurve_acrobot_iff`: equivalence between `IsMechHamiltonianCurve` and
  `acrobotFullField` (`eq:acrobot:model`, `main.tex:320-327`).
* `acrobotCirclePuVNHC`, `acrobotPuVNHC`, `isRegularVNHC_acrobotCirclePuVNHC`,
  `isRegularVNHC_acrobotPuVNHC`, `isRegularVNHC_acrobotConstraint`,
  `zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue`,
  `zero_dynamics_acrobotConstraint_eq_field`:
  acrobot regularity (`prop:acrobot-fpu-regular`) and specialization to `acrobotConstraintF`
  (`eqn:acrobot-constrained-dynamics`).

## Source correspondence

* `main.tex`:
  - `\label{eq:acrobot:model}`: `isMechHamiltonianCurve_acrobot_iff`.
  - `\label{assm:inertially-actuated}`: `IsInertiallyActuated`,
    `matM_eq_zero_of_isInertiallyActuated`, `isInertiallyActuated_acrobot`.
  - `\label{thm:zero-dynamics}`, `\label{eqn:g-qpu}`:
    `zeroDynamicsMomentum`, `actProjMatrix_mulVec_eq_zeroDynamicsMomentum`,
    `zero_dynamics_of_isInertiallyActuated`.
  - `\label{prop:acrobot-fpu-regular}`: `acrobotCirclePuVNHC`, `acrobotPuVNHC`,
    `isRegularVNHC_acrobotCirclePuVNHC`, `isRegularVNHC_acrobotPuVNHC`.
  - `\label{eqn:acrobot-constrained-dynamics}`: `isRegularVNHC_acrobotConstraint`,
    `zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue`,
    `zero_dynamics_acrobotConstraint_eq_field`.

## Formalization Notes

In `main.tex:761-764`, the unnumbered display for $g(q_u, p_u)$ omits a factor of $m l^2$
relative to Theorem 3 (`eqn:g-qpu`), while `zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue`
and `eqn:acrobot-constrained-dynamics` match `acrobotGTrue`. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Manifold Matrix Topology

local instance instZDTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Inertially Actuated Mechanical Systems (Assumption 1) -/

/-- Unactuated block matrix gradient $\nabla_{q_u} D(q) \in \mathbb{R}^{((n-k) \times n) \times
n}$ in lifted coordinates. -/
noncomputable def unactInertiaGrad {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ) :
    Matrix (Fin (n - k) × Fin n) (Fin n) ℝ :=
  Matrix.of fun ir c ↦ fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') ir.2 c) qLift
    (Pi.single (unactIdx S.hk ir.1) 1)

/-- Definitional expansion of `unactInertiaGrad`. -/
theorem unactInertiaGrad_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ) :
    unactInertiaGrad S qLift =
      Matrix.of fun ir c ↦ fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') ir.2 c) qLift
        (Pi.single (unactIdx S.hk ir.1) 1) := by rfl

@[simp]
theorem unactInertiaGrad_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ)
    (i : Fin (n - k)) (r c : Fin n) :
    unactInertiaGrad S qLift (i, r) c =
      fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') r c) qLift
        (Pi.single (unactIdx S.hk i) 1) := by rfl

/-- **Assumption 1 (`assm:inertially-actuated`)**: The mechanical system is *inertially actuated*
if its inertia matrix $D(q)$ is independent of the unactuated coordinates $q_u$, i.e.,
$\nabla_{q_u} D(q) = 0$. -/
def IsInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) : Prop :=
  ∀ qLift : Fin n → ℝ, unactInertiaGrad S qLift = 0

/-- Definitional expansion of `IsInertiallyActuated`. -/
theorem isInertiallyActuated_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    IsInertiallyActuated S ↔ ∀ qLift : Fin n → ℝ, unactInertiaGrad S qLift = 0 := by rfl

/-- Entrywise characterization of `IsInertiallyActuated`. -/
theorem isInertiallyActuated_iff {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    IsInertiallyActuated S ↔
      ∀ qLift : Fin n → ℝ, ∀ (i : Fin (n - k)) (r c : Fin n),
        fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') r c) qLift
          (Pi.single (unactIdx S.hk i) 1) = 0 := by
  refine ⟨fun h qLift i r c ↦ ?_, fun h qLift ↦ ?_⟩
  · simpa [unactInertiaGrad_apply] using congrFun (congrFun (h qLift) (i, r)) c
  · ext ⟨i, r⟩ c
    simpa [unactInertiaGrad_apply] using h qLift i r c

/-- For an inertially actuated system, $\nabla_{q_u} D^{-1}(q) = 0$. -/
theorem unactInvInertiaGrad_eq_zero_of_isInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    {S : MechanicalLagrangian n k isAngle} (hIA : IsInertiallyActuated S) (qLift : Fin n → ℝ) :
    unactInvInertiaGrad S qLift = 0 := by
  have hD_diff : ∀ a b : Fin n,
      DifferentiableAt ℝ (fun q' ↦ S.D (configCover isAngle q') a b) qLift := fun a b ↦
    ((contDiff_matrix_iff_entries.mp S.hD_smooth) a b).differentiable (by simp) qLift
  have hDinv_diff : ∀ b c : Fin n,
      DifferentiableAt ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ b c) qLift := fun b c ↦
    ((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) b c).differentiable
      (by simp) qLift
  have hD_unit : ∀ q' : Fin n → ℝ, IsUnit (S.D (configCover isAngle q')).det := fun q' ↦
    isUnit_iff_ne_zero.mpr (S.hD_posDef (configCover isAngle q')).det_pos.ne'
  have hIA_ent := (isInertiallyActuated_iff S).mp hIA qLift
  ext ⟨i, b⟩ c
  rw [unactInvInertiaGrad_apply, Matrix.zero_apply]
  let v : Fin n → ℝ := Pi.single (unactIdx S.hk i) 1
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦
    fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r s) qLift v
  have hDG : S.D (configCover isAngle qLift) * G = 0 := by
    ext a c'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hprod_eq : (fun q' : Fin n → ℝ ↦
        ∑ r : Fin n, S.D (configCover isAngle q') a r *
          (S.D (configCover isAngle q'))⁻¹ r c') =
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) a c' := by
      funext q'
      change (S.D (configCover isAngle q') * (S.D (configCover isAngle q'))⁻¹) a c' = _
      rw [Matrix.mul_nonsing_inv _ (hD_unit q')]
    have hderiv : HasFDerivAt (fun q' : Fin n → ℝ ↦
        ∑ r : Fin n, S.D (configCover isAngle q') a r *
          (S.D (configCover isAngle q'))⁻¹ r c')
        (∑ r : Fin n,
          (S.D (configCover isAngle qLift) a r •
            fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c') qLift +
          (S.D (configCover isAngle qLift))⁻¹ r c' •
            fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') a r) qLift)) qLift :=
      HasFDerivAt.fun_sum fun r _ ↦ (hD_diff a r).hasFDerivAt.mul (hDinv_diff r c').hasFDerivAt
    have hconst_fd : HasFDerivAt
        (fun _ : Fin n → ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) a c')
        (0 : (Fin n → ℝ) →L[ℝ] ℝ) qLift :=
      hasFDerivAt_const ((1 : Matrix (Fin n) (Fin n) ℝ) a c') qLift
    rw [← hprod_eq] at hconst_fd
    have heval := DFunLike.congr_fun (hderiv.unique hconst_fd) v
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply] at heval
    have hzero : ∀ r : Fin n,
        (S.D (configCover isAngle qLift))⁻¹ r c' *
          fderiv ℝ (fun q' ↦ S.D (configCover isAngle q') a r) qLift v = 0 := fun r ↦ by
      rw [hIA_ent i a r, mul_zero]
    simp_rw [hzero, add_zero] at heval
    simpa [G] using heval
  have hG0 : G = 0 := by
    calc
      G = ((S.D (configCover isAngle qLift))⁻¹ * S.D (configCover isAngle qLift)) * G := by
        rw [Matrix.nonsing_inv_mul _ (hD_unit qLift), Matrix.one_mul]
      _ = (S.D (configCover isAngle qLift))⁻¹ * (S.D (configCover isAngle qLift) * G) := by
        rw [Matrix.mul_assoc]
      _ = 0 := by rw [hDG, Matrix.mul_zero]
  exact congrFun (congrFun hG0 b) c

/-- For an inertially actuated system, the coupling matrix $\mathcal{M}(q, p)$ vanishes
identically. -/
theorem matM_eq_zero_of_isInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    {S : MechanicalLagrangian n k isAngle} (hIA : IsInertiallyActuated S)
    (q : ConfigSpace isAngle) (p : Fin n → ℝ) : matM S q p = 0 := by
  obtain ⟨qLift, rfl⟩ := configCover_surjective isAngle q
  ext i c
  rw [matM_configCover_kronecker, unactInvInertiaGrad_eq_zero_of_isInertiallyActuated hIA qLift,
    Matrix.mul_zero, Matrix.zero_apply, Matrix.zero_apply]

/-- For an inertially actuated system, the unactuated mechanical force gradient reduces to the
unactuated potential gradient $\nabla_{q_u} V(q)$. -/
theorem unactProjMatrix_mulVec_mechForceGrad_of_isInertiallyActuated {n k : ℕ}
    {isAngle : Fin n → Bool} {S : MechanicalLagrangian n k isAngle}
    (hIA : IsInertiallyActuated S) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    unactProjMatrix S.hk *ᵥ mechForceGrad S q p = unactPotentialGrad S q := by
  rw [unactProjMatrix_mulVec_mechForceGrad, matM_eq_zero_of_isInertiallyActuated hIA,
    Matrix.zero_mulVec, smul_zero, zero_add]

/-- The two-link acrobot is inertially actuated (`assm:inertially-actuated`), since its inertia
matrix depends only on the hip angle $q_a$. -/
theorem isInertiallyActuated_acrobot (P : Acrobot) :
    IsInertiallyActuated P.toMechanicalLagrangian := by
  rw [isInertiallyActuated_iff]
  intro qLift i r c
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  have hi : unactIdx P.toMechanicalLagrangian.hk 0 = 0 := by
    rw [unactIdx_apply]; rfl
  let v : Fin 2 → ℝ := Pi.single (unactIdx P.toMechanicalLagrangian.hk 0) 1
  have hv1 : v 1 = 0 := by simp [v, hi]
  have hconst : ∀ t : ℝ,
      P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) (qLift + t • v)) r c =
        P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) qLift) r c := fun t ↦ by
    have hq1 : (configCover (fun _ ↦ true) (qLift + t • v)) 1 =
        (configCover (fun _ ↦ true) qLift) 1 := by
      rw [configCover_apply, configCover_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1,
        mul_zero, add_zero]
    simp only [Acrobot.toMechanicalLagrangian_D, acrobotInertia_apply, hq1]
  have hdiff : DifferentiableAt ℝ
      (fun q' ↦ P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) q') r c) qLift :=
    ((contDiff_matrix_iff_entries.mp P.toMechanicalLagrangian.hD_smooth) r c).differentiable
      (by simp) qLift
  have hline : HasDerivAt (fun t : ℝ ↦ qLift + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add qLift
  have hcomp : HasDerivAt (fun t : ℝ ↦
      P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) (qLift + t • v)) r c)
      (fderiv ℝ (fun q' ↦ P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) q') r c)
        qLift v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hconst_d : HasDerivAt (fun t : ℝ ↦
      P.toMechanicalLagrangian.D (configCover (fun _ ↦ true) (qLift + t • v)) r c) 0 0 :=
    (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
  exact hcomp.unique hconst_d

/-! ### 2. Graph Virtual Nonholonomic Constraints -/

/-- Angle-type flags for the unactuated coordinates `Fin (n - k)`. -/
abbrev unactFlags {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) : Fin (n - k) → Bool :=
  fun i ↦ isAngle (unactIdx hk i)

/-- Definitional expansion of `unactFlags`. -/
theorem unactFlags_def {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) :
    unactFlags hk isAngle = fun i ↦ isAngle (unactIdx hk i) := by rfl

theorem unactFlags_apply {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) (i : Fin (n - k)) :
    unactFlags hk isAngle i = isAngle (unactIdx hk i) := by rfl

/-- Angle-type flags for the actuated coordinates `Fin k`. -/
abbrev actFlags {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) : Fin k → Bool :=
  fun j ↦ isAngle (actIdx hk j)

/-- Definitional expansion of `actFlags`. -/
theorem actFlags_def {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) :
    actFlags hk isAngle = fun j ↦ isAngle (actIdx hk j) := by rfl

theorem actFlags_apply {n k : ℕ} (hk : k ≤ n) (isAngle : Fin n → Bool) (j : Fin k) :
    actFlags hk isAngle j = isAngle (actIdx hk j) := by rfl

/-- Projection of a configuration `q` onto its unactuated coordinates `q_u`. -/
def unactConfig {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool} (q : ConfigSpace isAngle) :
    ConfigSpace (unactFlags hk isAngle) :=
  fun i ↦ q (unactIdx hk i)

/-- Definitional expansion of `unactConfig`. -/
theorem unactConfig_def {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool}
    (q : ConfigSpace isAngle) :
    unactConfig hk q = fun i ↦ q (unactIdx hk i) := by rfl

@[simp]
theorem unactConfig_apply {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool}
    (q : ConfigSpace isAngle) (i : Fin (n - k)) :
    unactConfig hk q i = q (unactIdx hk i) := by rfl

/-- Projection of a configuration `q` onto its actuated coordinates `q_a`. -/
def actConfig {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool} (q : ConfigSpace isAngle) :
    ConfigSpace (actFlags hk isAngle) :=
  fun j ↦ q (actIdx hk j)

/-- Definitional expansion of `actConfig`. -/
theorem actConfig_def {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool}
    (q : ConfigSpace isAngle) :
    actConfig hk q = fun j ↦ q (actIdx hk j) := by rfl

@[simp]
theorem actConfig_apply {n k : ℕ} (hk : k ≤ n) {isAngle : Fin n → Bool}
    (q : ConfigSpace isAngle) (j : Fin k) :
    actConfig hk q j = q (actIdx hk j) := by rfl

/-- Graph-form virtual nonholonomic constraint $h(q, p) = q_a - f(q_u, p_u)$
(`thm:zero-dynamics`). -/
noncomputable def graphVNHC {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : ConfigSpace (actFlags S.hk isAngle) :=
  fun j ↦ z.1 (actIdx S.hk j) - f (unactConfig S.hk z.1, unactProjMatrix S.hk *ᵥ z.2) j

/-- Definitional expansion of `graphVNHC`. -/
theorem graphVNHC_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    graphVNHC S f z =
      fun j ↦ z.1 (actIdx S.hk j) - f (unactConfig S.hk z.1, unactProjMatrix S.hk *ᵥ z.2) j := by
  rfl

@[simp]
theorem graphVNHC_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (j : Fin k) :
    graphVNHC S f z j =
      z.1 (actIdx S.hk j) - f (unactConfig S.hk z.1, unactProjMatrix S.hk *ᵥ z.2) j := by
  rfl

/-- Every graph VNHC `h(q, p) = q_a - f(q_u, p_u)` has identically vanishing actuated momentum
Jacobian `dh_{p_a} = 0`. -/
theorem dh_pa_graphVNHC_eq_zero {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    dh_pa S.hk (graphVNHC S f) z = 0 := by
  ext i j
  rw [dh_pa_apply, dh_p_apply, Matrix.zero_apply]
  by_cases hmd : MDifferentiableAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
      (graphVNHC S f) z
  · let v : Fin n → ℝ := Pi.single (actIdx S.hk j) 1
    let γ : ℝ → ConfigSpace isAngle × (Fin n → ℝ) := fun t ↦ (z.1, z.2 + t • v)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ₁ : HasMFDerivAt 𝓘(ℝ) (configModel isAngle) (fun _ : ℝ ↦ z.1) (0 : ℝ) 0 :=
      hasMFDerivAt_const z.1 (0 : ℝ)
    have hγ₂ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin n → ℝ) (fun t : ℝ ↦ z.2 + t • v) (0 : ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) := by
      have hfd := (((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt
        (x := (0 : ℝ))).const_add z.2
      exact hfd.hasMFDerivAt
    have hγ : HasMFDerivAt 𝓘(ℝ) (phaseModel isAngle) γ (0 : ℝ)
        ((0 : ℝ →L[ℝ] TangentSpace (configModel isAngle) z.1).prod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) :=
      hγ₁.prodMk hγ₂
    have hmd0 : HasMFDerivAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (γ 0)
        (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
          (graphVNHC S f) (γ 0)) := by
      rw [hγ0]; exact hmd.hasMFDerivAt
    have hcomp := hmd0.comp (0 : ℝ) hγ
    have hconst : graphVNHC S f ∘ γ = fun _ ↦ graphVNHC S f z := by
      funext t
      have hunact : unactProjMatrix S.hk *ᵥ (z.2 + t • v) = unactProjMatrix S.hk *ᵥ z.2 := by
        ext r
        simp only [unactProjMatrix_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v,
          Pi.single_eq_of_ne (unactIdx_ne_actIdx S.hk r j), mul_zero, add_zero]
      ext a
      simp [γ, graphVNHC_apply, hunact]
    have hzero : HasMFDerivAt 𝓘(ℝ) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f ∘ γ) (0 : ℝ) 0 := by
      rw [hconst]
      exact hasMFDerivAt_const (graphVNHC S f z) (0 : ℝ)
    have heq := congrFun (DFunLike.congr_fun (hcomp.mfderiv.symm.trans hzero.mfderiv) (1 : ℝ)) i
    have heq1 : (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (γ 0) (0, (1 : ℝ) • v)) i = 0 := heq
    rw [hγ0, one_smul] at heq1
    exact heq1
  · rw [mfderiv_zero_of_not_mdifferentiableAt hmd]; rfl

/-- Under Assumption 1 (`IsInertiallyActuated S`), the decoupling matrix of any constraint `h`
simplifies to $\mathcal{A}(q, p_u) [0; I_k]$. -/
theorem decouplingMatrix_of_isInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} {S : MechanicalLagrangian n k isAngle}
    (hIA : IsInertiallyActuated S)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    decouplingMatrix S h z =
      matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk := by
  rw [decouplingMatrix_apply, matM_eq_zero_of_isInertiallyActuated hIA, Matrix.mul_zero, sub_zero]

/-- Under Assumption 1 (`IsInertiallyActuated S`), the decoupling matrix of a graph VNHC
simplifies to $\mathcal{A}(q, p_u) [0; I_k]$. -/
theorem decouplingMatrix_graphVNHC_of_isInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    {S : MechanicalLagrangian n k isAngle} (hIA : IsInertiallyActuated S)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    decouplingMatrix S (graphVNHC S f) z =
      matA S (dh_q (graphVNHC S f) z) z.1 * simplyActuatedInputMatrix S.hk :=
  decouplingMatrix_of_isInertiallyActuated hIA (graphVNHC S f) z

/-! ### 3. Zero Dynamics Theorem (`thm:zero-dynamics`, `eqn:qpu-dynamics`, `eqn:g-qpu`) -/

/-- Explicit actuated momentum $p_a = g(q_u, p_u)$ solved from $e = \dot{e} = 0$
(`eqn:g-qpu`). -/
noncomputable def zeroDynamicsMomentum {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Fin k → ℝ :=
  (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ *ᵥ
    (dh_pu S.hk h z *ᵥ unactPotentialGrad S z.1 -
      matA S (dh_q h z) z.1 *ᵥ (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2)))

/-- Definitional expansion of `zeroDynamicsMomentum`. -/
theorem zeroDynamicsMomentum_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    zeroDynamicsMomentum S h z =
      (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ *ᵥ
        (dh_pu S.hk h z *ᵥ unactPotentialGrad S z.1 -
          matA S (dh_q h z) z.1 *ᵥ
            (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2))) := by rfl

@[simp]
theorem zeroDynamicsMomentum_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    zeroDynamicsMomentum S h z =
      (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ *ᵥ
        (dh_pu S.hk h z *ᵥ unactPotentialGrad S z.1 -
          matA S (dh_q h z) z.1 *ᵥ
            (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2))) := by rfl

private lemma mfderiv_graphVNHC_eq_of_unactProj_eq {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (q : ConfigSpace isAngle) {p₁ p₂ : Fin n → ℝ}
    (hp : unactProjMatrix S.hk *ᵥ p₁ = unactProjMatrix S.hk *ᵥ p₂)
    (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
      (graphVNHC S f) (q, p₁) v : Fin k → ℝ) =
    (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
      (graphVNHC S f) (q, p₂) v : Fin k → ℝ) := by
  let Δ : Fin n → ℝ := p₂ - p₁
  let T : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace isAngle × (Fin n → ℝ) :=
    fun z ↦ (z.1, z.2 + Δ)
  let Tinv : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace isAngle × (Fin n → ℝ) :=
    fun z ↦ (z.1, z.2 - Δ)
  have hΔ : unactProjMatrix S.hk *ᵥ Δ = 0 := by
    rw [Matrix.mulVec_sub, hp, sub_self]
  have hcomp₁ : graphVNHC S f ∘ T = graphVNHC S f := by
    funext z
    ext j
    have hun : unactProjMatrix S.hk *ᵥ (z.2 + Δ) = unactProjMatrix S.hk *ᵥ z.2 := by
      rw [Matrix.mulVec_add, hΔ, add_zero]
    change graphVNHC S f (z.1, z.2 + Δ) j = graphVNHC S f z j
    simp [graphVNHC_apply, hun]
  have hcomp₂ : graphVNHC S f ∘ Tinv = graphVNHC S f := by
    funext z
    ext j
    have hun : unactProjMatrix S.hk *ᵥ (z.2 - Δ) = unactProjMatrix S.hk *ᵥ z.2 := by
      rw [Matrix.mulVec_sub, hΔ, sub_zero]
    change graphVNHC S f (z.1, z.2 - Δ) j = graphVNHC S f z j
    simp [graphVNHC_apply, hun]
  have hT_pt : T (q, p₁) = (q, p₂) := by ext <;> simp [T, Δ]
  have hTinv_pt : Tinv (q, p₂) = (q, p₁) := by ext <;> simp [Tinv, Δ]
  have hT_mf : ∀ z, HasMFDerivAt (phaseModel isAngle) (phaseModel isAngle) T z
      ((ContinuousLinearMap.fst ℝ (TangentSpace (configModel isAngle) z.1) (Fin n → ℝ)).prod
        (ContinuousLinearMap.snd ℝ (TangentSpace (configModel isAngle) z.1) (Fin n → ℝ))) :=
    fun z ↦ by
      have h1 := hasMFDerivAt_fst (I := configModel isAngle) (I' := 𝓘(ℝ, Fin n → ℝ)) (x := z)
      have h2 := ((hasFDerivAt_id z.2).add_const Δ).hasMFDerivAt.comp z
        (hasMFDerivAt_snd (I := configModel isAngle) (I' := 𝓘(ℝ, Fin n → ℝ)) (x := z))
      exact (h1.prodMk h2).congr_mfderiv (by ext ⟨dq, dp⟩ <;> rfl)
  have hTinv_mf : ∀ z, HasMFDerivAt (phaseModel isAngle) (phaseModel isAngle) Tinv z
      ((ContinuousLinearMap.fst ℝ (TangentSpace (configModel isAngle) z.1) (Fin n → ℝ)).prod
        (ContinuousLinearMap.snd ℝ (TangentSpace (configModel isAngle) z.1) (Fin n → ℝ))) :=
    fun z ↦ by
      have h1 := hasMFDerivAt_fst (I := configModel isAngle) (I' := 𝓘(ℝ, Fin n → ℝ)) (x := z)
      have h2 := ((hasFDerivAt_id z.2).sub_const Δ).hasMFDerivAt.comp z
        (hasMFDerivAt_snd (I := configModel isAngle) (I' := 𝓘(ℝ, Fin n → ℝ)) (x := z))
      exact (h1.prodMk h2).congr_mfderiv (by ext ⟨dq, dp⟩ <;> rfl)
  by_cases hmd₂ : MDifferentiableAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
      (graphVNHC S f) (q, p₂)
  · have hmdT : MDifferentiableAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (T (q, p₁)) := by rw [hT_pt]; exact hmd₂
    have hcomp := hmdT.hasMFDerivAt.comp (q, p₁) (hT_mf (q, p₁))
    rw [hcomp₁] at hcomp
    have hveq : ((ContinuousLinearMap.fst ℝ (TangentSpace (configModel isAngle) q)
        (Fin n → ℝ)).prod
        (ContinuousLinearMap.snd ℝ (TangentSpace (configModel isAngle) q) (Fin n → ℝ))) v =
        (v : (Fin n → ℝ) × (Fin n → ℝ)) := rfl
    have hev := DFunLike.congr_fun hcomp.mfderiv v
    change (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (q, p₁) v : Fin k → ℝ) =
      (mfderiv (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (T (q, p₁)) v : Fin k → ℝ) at hev
    rw [hT_pt] at hev
    exact hev
  · have hmd₁ : ¬ MDifferentiableAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
        (graphVNHC S f) (q, p₁) := fun h ↦ hmd₂ <| by
      have h' : MDifferentiableAt (phaseModel isAngle) (configModel (actFlags S.hk isAngle))
          (graphVNHC S f) (Tinv (q, p₂)) := by rw [hTinv_pt]; exact h
      have hcomp := h'.comp (q, p₂) (hTinv_mf (q, p₂)).mdifferentiableAt
      rwa [hcomp₂] at hcomp
    rw [mfderiv_zero_of_not_mdifferentiableAt hmd₁, mfderiv_zero_of_not_mdifferentiableAt hmd₂]
    rfl

/-- For a graph VNHC `graphVNHC S f`, `zeroDynamicsMomentum` is independent of $p_a$ (it depends
only on $q$ and $p_u$). -/
theorem zeroDynamicsMomentum_graphVNHC_eq_of_unactProj_eq {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle))
    (q : ConfigSpace isAngle) {p₁ p₂ : Fin n → ℝ}
    (hp : unactProjMatrix S.hk *ᵥ p₁ = unactProjMatrix S.hk *ᵥ p₂) :
    zeroDynamicsMomentum S (graphVNHC S f) (q, p₁) =
      zeroDynamicsMomentum S (graphVNHC S f) (q, p₂) := by
  have hdq : dh_q (graphVNHC S f) (q, p₁) = dh_q (graphVNHC S f) (q, p₂) := by
    ext i r
    rw [dh_q_apply, dh_q_apply]
    exact congrFun (mfderiv_graphVNHC_eq_of_unactProj_eq S f q hp (Pi.single r 1, 0)) i
  have hdpu : dh_pu S.hk (graphVNHC S f) (q, p₁) = dh_pu S.hk (graphVNHC S f) (q, p₂) := by
    ext i l
    rw [dh_pu_apply, dh_pu_apply, dh_p_apply, dh_p_apply]
    exact congrFun
      (mfderiv_graphVNHC_eq_of_unactProj_eq S f q hp (0, Pi.single (unactIdx S.hk l) 1)) i
  simp only [zeroDynamicsMomentum_apply, hdq, hdpu, hp]

/-- On the constraint manifold $\Gamma$ of a regular graph VNHC of an inertially actuated system,
the actuated momentum satisfies $p_a = g(q_u, p_u)$ (`thm:zero-dynamics`, `eqn:g-qpu`). -/
theorem actProjMatrix_mulVec_eq_zeroDynamicsMomentum {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (hIA : IsInertiallyActuated S)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle)}
    (hreg : IsRegularVNHC S (graphVNHC S f)) {z : ConfigSpace isAngle × (Fin n → ℝ)}
    (hz : z ∈ vnhcManifold S (graphVNHC S f)) :
    actProjMatrix S.hk *ᵥ z.2 = zeroDynamicsMomentum S (graphVNHC S f) z := by
  have hdrift : vnhcDriftDeriv S (graphVNHC S f) z = 0 := (mem_vnhcManifold_iff.mp hz).2
  rw [vnhcDriftDeriv_eq_of_dh_pa_zero S (graphVNHC S f) (dh_pa_graphVNHC_eq_zero S f z),
    matM_eq_zero_of_isInertiallyActuated hIA z.1 z.2, Matrix.zero_mulVec, smul_zero, zero_add]
    at hdrift
  have hbal : matA S (dh_q (graphVNHC S f) z) z.1 *ᵥ z.2 =
      dh_pu S.hk (graphVNHC S f) z *ᵥ unactPotentialGrad S z.1 :=
    sub_eq_zero.mp hdrift
  have hsplit := eq_unactEmbed_add_simplyActuatedInput S.hk z.2
  conv_lhs at hbal => rw [hsplit]
  rw [Matrix.mulVec_add] at hbal
  have hlin : (matA S (dh_q (graphVNHC S f) z) z.1 * simplyActuatedInputMatrix S.hk) *ᵥ
      (actProjMatrix S.hk *ᵥ z.2) =
      dh_pu S.hk (graphVNHC S f) z *ᵥ unactPotentialGrad S z.1 -
        matA S (dh_q (graphVNHC S f) z) z.1 *ᵥ
          (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2)) := by
    rw [eq_sub_iff_add_eq, add_comm, ← Matrix.mulVec_mulVec]
    exact hbal
  obtain ⟨⟨hh, hrank, -⟩, -⟩ :=
    ((isRegularVNHC_iff S (graphVNHC S f)).trans (and_congr_left fun _ ↦ isVNHC_iff S _)).mp hreg
  have hunit : IsUnit (matA S (dh_q (graphVNHC S f) z) z.1 * simplyActuatedInputMatrix S.hk) := by
    rw [← decouplingMatrix_graphVNHC_of_isInertiallyActuated hIA f z]
    exact (vnhc_regularity_iff_of_pa_indep S hB hh hrank
      (dh_pa_graphVNHC_eq_zero S f)).mp hreg z hz
  have hdet : IsUnit (matA S (dh_q (graphVNHC S f) z) z.1 * simplyActuatedInputMatrix S.hk).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [zeroDynamicsMomentum_apply, ← hlin, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Theorem 3 (`thm:zero-dynamics`, `eqn:qpu-dynamics`)**: Along any forced mechanical
trajectory `(q, p)` remaining in the constraint manifold $\Gamma$ of a regular graph VNHC
$h(q, p_u) = q_a - f(q_u, p_u)$ of an inertially actuated system, the actuated coordinates are
fixed by $q_a = f(q_u, p_u)$ and the local lifts satisfy the reduced zero dynamics
(`eqn:qpu-dynamics`). -/
theorem zero_dynamics_of_isInertiallyActuated {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (hIA : IsInertiallyActuated S)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {f : ConfigSpace (unactFlags S.hk isAngle) × (Fin (n - k) → ℝ) →
      ConfigSpace (actFlags S.hk isAngle)}
    (hreg : IsRegularVNHC S (graphVNHC S f))
    {q : ℝ → ConfigSpace isAngle} {p : ℝ → (Fin n → ℝ)} {τ : ℝ → (Fin k → ℝ)}
    (hcurve : IsMechHamiltonianCurve S q p τ)
    (hinv : ∀ t : ℝ, (q t, p t) ∈ vnhcManifold S (graphVNHC S f)) (t : ℝ) :
    let pu := unactProjMatrix S.hk *ᵥ p t
    let g := zeroDynamicsMomentum S (graphVNHC S f) (q t, unactEmbedMatrix S.hk *ᵥ pu)
    actConfig S.hk (q t) = f (unactConfig S.hk (q t), pu) ∧
    (∃ qLift : ℝ → Fin n → ℝ,
      (∀ᶠ s in 𝓝 t, configCover isAngle (qLift s) = q s) ∧
      HasDerivAt (fun s ↦ unactProjMatrix S.hk *ᵥ qLift s)
        (unactProjMatrix S.hk *ᵥ ((S.D (q t))⁻¹ *ᵥ
          (unactEmbedMatrix S.hk *ᵥ pu + simplyActuatedInputMatrix S.hk *ᵥ g))) t) ∧
    HasDerivAt (fun s ↦ unactProjMatrix S.hk *ᵥ p s) (-unactPotentialGrad S (q t)) t := by
  intro pu g
  have hmem := hinv t
  have hqa : actConfig S.hk (q t) = f (unactConfig S.hk (q t), pu) := by
    ext j
    have hj := congrFun (mem_vnhcManifold_iff.mp hmem).1 j
    rw [graphVNHC_apply] at hj
    exact sub_eq_zero.mp hj
  have hg_eq : actProjMatrix S.hk *ᵥ p t = g := by
    have h1 := actProjMatrix_mulVec_eq_zeroDynamicsMomentum S hIA hB hreg hmem
    have h2 := zeroDynamicsMomentum_graphVNHC_eq_of_unactProj_eq S f (q t) (p₁ := p t)
      (p₂ := unactEmbedMatrix S.hk *ᵥ pu) (by
        rw [Matrix.mulVec_mulVec, unactProjMatrix_mul_unactEmbedMatrix, Matrix.one_mulVec])
    exact h1.trans h2
  obtain ⟨qLift, hcov, hqd, hpd⟩ := (isMechHamiltonianCurve_iff S q p τ).mp hcurve t
  let Lu : (Fin n → ℝ) →L[ℝ] (Fin (n - k) → ℝ) :=
    LinearMap.toContinuousLinearMap (unactProjMatrix S.hk).mulVecLin
  have hqLift_d : HasDerivAt (fun s ↦ unactProjMatrix S.hk *ᵥ qLift s)
      (unactProjMatrix S.hk *ᵥ ((S.D (q t))⁻¹ *ᵥ
        (unactEmbedMatrix S.hk *ᵥ pu + simplyActuatedInputMatrix S.hk *ᵥ g))) t := by
    have hq_cov : configCover isAngle (qLift t) = q t := hcov.self_of_nhds
    have h1 := Lu.hasFDerivAt.comp_hasDerivAt t hqd
    dsimp only [Lu, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h1
    refine h1.congr_deriv ?_
    rw [vecGrad_mechHamiltonianLift_snd, hq_cov]
    conv_lhs => rw [eq_unactEmbed_add_simplyActuatedInput S.hk (p t), hg_eq]
  have hp_d : HasDerivAt (fun s ↦ unactProjMatrix S.hk *ᵥ p s) (-unactPotentialGrad S (q t)) t := by
    have hq_cov : configCover isAngle (qLift t) = q t := hcov.self_of_nhds
    have h1 := Lu.hasFDerivAt.comp_hasDerivAt t hpd
    dsimp only [Lu, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h1
    refine h1.congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hB,
      unactProjMatrix_mul_simplyActuatedInputMatrix, Matrix.zero_mulVec, add_zero,
      ← mechForceGrad_configCover, hq_cov,
      unactProjMatrix_mulVec_mechForceGrad_of_isInertiallyActuated hIA]
  exact ⟨hqa, ⟨qLift, hcov, hqLift_d⟩, hp_d⟩

/-! ### 4. Acrobot VNHC Regularity and Constrained Dynamics (Proposition 1) -/

/-- Acrobot constraint $h(q, p_u) = q_a - f(p_u)$ for a circle-valued function
$f : \mathbb{R} \to \mathbb{S}^1$ (`prop:acrobot-fpu-regular`). -/
noncomputable def acrobotCirclePuVNHC (f : ℝ → AddCircle (2 * Real.pi))
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) :
    ConfigSpace (fun _ : Fin 1 ↦ true) :=
  fun _ ↦ HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
    (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0))

/-- Definitional expansion of `acrobotCirclePuVNHC`. -/
theorem acrobotCirclePuVNHC_def (f : ℝ → AddCircle (2 * Real.pi))
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) :
    acrobotCirclePuVNHC f z =
      fun _ ↦ HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
        (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0)) := by rfl

@[simp]
theorem acrobotCirclePuVNHC_apply (f : ℝ → AddCircle (2 * Real.pi))
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) (i : Fin 1) :
    acrobotCirclePuVNHC f z i =
      HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
        (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0)) := by rfl

/-- Acrobot constraint $h(q, p_u) = q_a - (f(p_u) \bmod 2\pi)$ for a real-valued function
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def acrobotPuVNHC (f : ℝ → ℝ)
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) :
    ConfigSpace (fun _ : Fin 1 ↦ true) :=
  fun _ ↦ HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
    (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0) : AddCircle (2 * Real.pi))

/-- Definitional expansion of `acrobotPuVNHC`. -/
theorem acrobotPuVNHC_def (f : ℝ → ℝ)
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) :
    acrobotPuVNHC f z =
      fun _ ↦ HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
        (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0) : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem acrobotPuVNHC_apply (f : ℝ → ℝ)
    (z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)) (i : Fin 1) :
    acrobotPuVNHC f z i =
      HSub.hSub (α := AddCircle (2 * Real.pi)) (β := AddCircle (2 * Real.pi))
        (γ := AddCircle (2 * Real.pi)) (z.1 1) (f (z.2 0) : AddCircle (2 * Real.pi)) := by
  rfl

theorem acrobotPuVNHC_eq_acrobotCirclePuVNHC (f : ℝ → ℝ) :
    acrobotPuVNHC f = acrobotCirclePuVNHC (fun x ↦ (f x : AddCircle (2 * Real.pi))) := by rfl

theorem acrobotCirclePuVNHC_eq_graphVNHC (P : Acrobot) (f : ℝ → AddCircle (2 * Real.pi)) :
    acrobotCirclePuVNHC f =
      graphVNHC P.toMechanicalLagrangian
        (fun qp (_ : Fin 1) ↦ (f (qp.2 0) : ConfigCoord true)) := by
  funext z
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hact : actIdx P.toMechanicalLagrangian.hk 0 = 1 := by rw [actIdx_apply]; rfl
  have hun : unactIdx P.toMechanicalLagrangian.hk 0 = 0 := by rw [unactIdx_apply]; rfl
  have hp0 : (unactProjMatrix P.toMechanicalLagrangian.hk *ᵥ z.2) 0 = z.2 0 := by
    rw [unactProjMatrix_mulVec_apply, hun]
  exact congrArg₂ (fun (x y : AddCircle (2 * Real.pi)) ↦ x - y)
    (congrArg (fun k ↦ (z.1 k : AddCircle (2 * Real.pi))) hact.symm)
    (congrArg f hp0.symm)

theorem acrobotPuVNHC_eq_graphVNHC (P : Acrobot) (f : ℝ → ℝ) :
    acrobotPuVNHC f =
      graphVNHC P.toMechanicalLagrangian
        (fun qp (_ : Fin 1) ↦ ((f (qp.2 0) : AddCircle (2 * Real.pi)) : ConfigCoord true)) :=
  acrobotCirclePuVNHC_eq_graphVNHC P (fun x ↦ (f x : AddCircle (2 * Real.pi)))

/-- The acrobot input matrix is already in simply actuated form `[0; 1]`. -/
theorem acrobotB_eq_simplyActuatedInputMatrix (P : Acrobot) :
    P.toMechanicalLagrangian.B = simplyActuatedInputMatrix P.toMechanicalLagrangian.hk := by
  ext r j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [Acrobot.toMechanicalLagrangian_B, acrobotB_def, simplyActuatedInputMatrix_eq_ite]
  have hact : actIdx P.toMechanicalLagrangian.hk 0 = 1 := by rw [actIdx_apply]; rfl
  fin_cases r <;> simp [hact]

private lemma hasMFDerivAt_sub_addCircle (x y : AddCircle (2 * Real.pi)) :
    HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun w : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ w.1 - w.2) (x, y)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  let subAc : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    fun w ↦ w.1 - w.2
  have hmd : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) subAc (x, y) :=
    ((contMDiff_fst.sub contMDiff_snd :
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 subAc) (x, y)).mdifferentiableAt one_ne_zero
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hcov : subAc ∘ Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi))
      ((↑) : ℝ → AddCircle (2 * Real.pi)) =
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ fun uv : ℝ × ℝ ↦ uv.1 - uv.2 := by
    funext uv
    exact (QuotientAddGroup.mk_sub _ uv.1 uv.2).symm
  have h1 := hmd.hasMFDerivAt.comp (a, b) (AddCircle.hasMFDerivAt_prodMap_coe _ _ (a, b))
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ)
      (((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ fun uv : ℝ × ℝ ↦ uv.1 - uv.2) (a, b)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    have hsub := ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      (x := (a, b))).hasMFDerivAt
    exact ((AddCircle.hasMFDerivAt_coe (2 * Real.pi) (a - b)).comp (a, b) hsub).congr_mfderiv
      (ContinuousLinearMap.id_comp _)
  rw [hcov] at h1
  have heq : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) subAc ((a : AddCircle _), (b : AddCircle _)) =
      ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have hu := h1.mfderiv.symm.trans h2.mfderiv
    ext v; exact DFunLike.congr_fun hu v
  exact heq ▸ hmd.hasMFDerivAt

theorem contMDiff_acrobotCirclePuVNHC {f : ℝ → AddCircle (2 * Real.pi)} {m : ℕ∞ω}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) m f) :
    ContMDiff (phaseModel (fun _ : Fin 2 ↦ true)) (configModel (fun _ : Fin 1 ↦ true)) m
      (acrobotCirclePuVNHC f) := by
  refine contMDiff_pi_iff.mpr fun _ ↦ ?_
  let proj1 : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ) → AddCircle (2 * Real.pi) :=
    fun z ↦ z.1 1
  change ContMDiff (phaseModel (fun _ : Fin 2 ↦ true)) 𝓘(ℝ) m
    (fun z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ) ↦ proj1 z - f (z.2 0))
  have h1 : ContMDiff (phaseModel (fun _ : Fin 2 ↦ true)) 𝓘(ℝ) m proj1 :=
    (contMDiff_apply (Mi := fun _ : Fin 2 ↦ ConfigCoord true)
      (Ii := fun _ ↦ 𝓘(ℝ)) (i := (1 : Fin 2))).comp contMDiff_fst
  have h2 : ContMDiff (phaseModel (fun _ : Fin 2 ↦ true)) 𝓘(ℝ) m
      (fun z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ) ↦ f (z.2 0)) :=
    hf.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contMDiff.comp
      contMDiff_snd)
  exact h1.sub h2

private lemma hasMFDerivAt_acrobotCirclePuVNHC {f : ℝ → AddCircle (2 * Real.pi)}
    {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)}
    (hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) :
    let df : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0) (1 : ℝ)
    HasMFDerivAt (phaseModel (fun _ : Fin 2 ↦ true)) (configModel (fun _ : Fin 1 ↦ true))
      (acrobotCirclePuVNHC f) z
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) -
        ((ContinuousLinearMap.id ℝ ℝ).smulRight df).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))) := by
  intro df
  refine TauCeti.hasMFDerivAt_pi fun _ ↦ ?_
  have hfst := hasMFDerivAt_fst (I := configModel (fun _ : Fin 2 ↦ true))
    (I' := 𝓘(ℝ, Fin 2 → ℝ)) (x := z)
  have hsnd := hasMFDerivAt_snd (I := configModel (fun _ : Fin 2 ↦ true))
    (I' := 𝓘(ℝ, Fin 2 → ℝ)) (x := z)
  let proj1 : ConfigSpace (fun _ : Fin 2 ↦ true) → AddCircle (2 * Real.pi) := fun q ↦ q 1
  have h1 : HasMFDerivAt (phaseModel (fun _ : Fin 2 ↦ true)) 𝓘(ℝ) (fun w ↦ proj1 w.1) z _ :=
    (TauCeti.hasMFDerivAt_apply (M := fun _ : Fin 2 ↦ ConfigCoord true)
      (I := fun _ ↦ 𝓘(ℝ)) (1 : Fin 2) z.1).comp z hfst
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
    0).hasFDerivAt.hasMFDerivAt.comp z hsnd
  have h2 := hf.hasMFDerivAt.comp z hp0
  refine ((hasMFDerivAt_sub_addCircle (z.1 1) (f (z.2 0))).comp z (h1.prodMk h2)).congr_mfderiv ?_
  ext ⟨dq, dp⟩
  let l : ℝ := (mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) (dp 0)
  change dq 1 - l = dq 1 - dp 0 * df
  congr 1
  have hsm : (dp 0 : ℝ) = (dp 0 : ℝ) • (1 : ℝ) := by simp
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) (dp 0) = dp 0 * df
  conv_lhs => rw [hsm]
  exact ContinuousLinearMap.map_smul _ (dp 0) (1 : ℝ)

theorem dh_q_acrobotCirclePuVNHC {f : ℝ → AddCircle (2 * Real.pi)}
    {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)}
    (hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) :
    dh_q (acrobotCirclePuVNHC f) z = Matrix.of ![![0, 1]] := by
  ext i r
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [dh_q_apply]
  let df : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0) (1 : ℝ)
  revert r
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have hmf := DFunLike.congr_fun (hasMFDerivAt_acrobotCirclePuVNHC hf).mfderiv
      (Pi.single (0 : Fin 2) 1, 0)
    refine (congrFun hmf 0).trans ?_
    change Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1 1 - (0 : Fin 2 → ℝ) 0 * df = 0; simp
  · have hmf := DFunLike.congr_fun (hasMFDerivAt_acrobotCirclePuVNHC hf).mfderiv
      (Pi.single (1 : Fin 2) 1, 0)
    refine (congrFun hmf 0).trans ?_
    change Pi.single (M := fun _ : Fin 2 ↦ ℝ) 1 1 1 - (0 : Fin 2 → ℝ) 0 * df = 1; simp

theorem dh_pu_acrobotCirclePuVNHC {f : ℝ → AddCircle (2 * Real.pi)}
    {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)}
    (hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) :
    dh_pu (by decide : 1 ≤ 2) (acrobotCirclePuVNHC f) z =
      Matrix.of ![![-(mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0) (1 : ℝ))]] := by
  ext i l
  have hi : i = 0 := Subsingleton.elim i 0
  have hl : l = 0 := Fin.ext (by omega)
  subst hi; subst hl
  rw [dh_pu_apply, dh_p_apply]
  have hun : unactIdx (by decide : 1 ≤ 2) 0 = 0 := by rw [unactIdx_apply]; rfl
  have hmf := DFunLike.congr_fun (hasMFDerivAt_acrobotCirclePuVNHC hf).mfderiv
    (0, Pi.single (unactIdx (by decide : 1 ≤ 2) 0) 1)
  refine (congrFun hmf 0).trans ?_
  rw [hun]
  let df : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) f (z.2 0) (1 : ℝ)
  change (0 : Fin 2 → ℝ) 1 - Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 1 0 * df = -df
  simp

theorem dh_pu_acrobotPuVNHC {f : ℝ → ℝ}
    {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)} (hf : DifferentiableAt ℝ f (z.2 0)) :
    dh_pu (by decide : 1 ≤ 2) (acrobotPuVNHC f) z = Matrix.of ![![-deriv f (z.2 0)]] := by
  have hcoe : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun x ↦ (f x : AddCircle (2 * Real.pi))) (z.2 0)
      (fderiv ℝ f (z.2 0)) :=
    ((AddCircle.hasMFDerivAt_coe (2 * Real.pi) (f (z.2 0))).comp (z.2 0)
      hf.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  rw [acrobotPuVNHC_eq_acrobotCirclePuVNHC,
    dh_pu_acrobotCirclePuVNHC hcoe.mdifferentiableAt, hcoe.mfderiv]
  rfl

/-- Explicit positive decoupling entry for `acrobotCirclePuVNHC f` (`main.tex:701-705`). -/
theorem decouplingMatrix_acrobotCirclePuVNHC (P : Acrobot) {f : ℝ → AddCircle (2 * Real.pi)}
    {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)}
    (hf : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f (z.2 0)) :
    decouplingMatrix P.toMechanicalLagrangian (acrobotCirclePuVNHC f) z 0 0 =
      (3 + 2 * angleCos (z.1 1)) / (P.m * P.l ^ 2 * (2 - angleCos (z.1 1) ^ 2)) ∧
    0 < decouplingMatrix P.toMechanicalLagrangian (acrobotCirclePuVNHC f) z 0 0 := by
  have hval : decouplingMatrix P.toMechanicalLagrangian (acrobotCirclePuVNHC f) z 0 0 =
      (3 + 2 * angleCos (z.1 1)) / (P.m * P.l ^ 2 * (2 - angleCos (z.1 1) ^ 2)) := by
    rw [decouplingMatrix_of_isInertiallyActuated (isInertiallyActuated_acrobot P),
      matA_apply, dh_q_acrobotCirclePuVNHC hf,
      Acrobot.toMechanicalLagrangian_D, acrobotInertiaInv_eq_inv, acrobotInertiaInv_apply,
      ← acrobotB_eq_simplyActuatedInputMatrix P, Acrobot.toMechanicalLagrangian_B, acrobotB_def]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hm := P.hm; have hl := P.hl
  have hnum : 0 < 3 + 2 * angleCos (z.1 1) := by
    linarith [(abs_le.mp (abs_angleCos_le_one (z.1 1))).1]
  have hden : 0 < 2 - angleCos (z.1 1) ^ 2 := by linarith [one_le_two_sub_cos_sq (z.1 1)]
  positivity

/-- **Proposition 1 (`prop:acrobot-fpu-regular`)**: For any $C^2$ circle-valued function
$f : \mathbb{R} \to \mathbb{S}^1$, $q_a = f(p_u)$ defines a regular VNHC of order $1$ for the
acrobot. -/
theorem isRegularVNHC_acrobotCirclePuVNHC (P : Acrobot) {f : ℝ → AddCircle (2 * Real.pi)}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 f) :
    IsRegularVNHC P.toMechanicalLagrangian (acrobotCirclePuVNHC f) := by
  have hmd : ∀ x : ℝ, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f x := fun x ↦
    (hf x).mdifferentiableAt (by simp)
  have hrank : ∀ z, acrobotCirclePuVNHC f z = 0 →
      (Matrix.fromCols (dh_q (acrobotCirclePuVNHC f) z)
        (dh_p (acrobotCirclePuVNHC f) z)).rank = 1 := fun z _ ↦ by
    let M := Matrix.fromCols (dh_q (acrobotCirclePuVNHC f) z) (dh_p (acrobotCirclePuVNHC f) z)
    have hle : M.rank ≤ 1 := by simpa using M.rank_le_card_height
    let e : Fin 2 ⊕ Fin 2 := Sum.inl 1
    have hcol : M * Matrix.replicateCol (Fin 1) (Pi.single e (1 : ℝ)) = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.one_apply_eq, M, e,
        Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        dh_q_acrobotCirclePuVNHC (hmd (z.2 0))]
      simp [Pi.single_apply]
    have hge : 1 ≤ M.rank := by
      have h := Matrix.rank_mul_le_left M (Matrix.replicateCol (Fin 1) (Pi.single e (1 : ℝ)))
      simpa [hcol] using h
    exact le_antisymm hle hge
  have hpa : ∀ z, dh_pa P.toMechanicalLagrangian.hk (acrobotCirclePuVNHC f) z = 0 := by
    rw [acrobotCirclePuVNHC_eq_graphVNHC P f]
    exact dh_pa_graphVNHC_eq_zero P.toMechanicalLagrangian _
  refine (vnhc_regularity_iff_of_pa_indep P.toMechanicalLagrangian
    (acrobotB_eq_simplyActuatedInputMatrix P) (contMDiff_acrobotCirclePuVNHC hf) hrank hpa).mpr
    fun z _ ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  exact isUnit_iff_ne_zero.mpr (decouplingMatrix_acrobotCirclePuVNHC P (hmd (z.2 0))).2.ne'

/-- **Proposition 1 (`prop:acrobot-fpu-regular`)** for real-valued $f \in C^2(\mathbb{R},
\mathbb{R})$: `acrobotPuVNHC f` is a regular VNHC of order $1$ with positive decoupling entry
$(3 + 2 c_a) / (m l^2 (2 - c_a^2))$. -/
theorem isRegularVNHC_acrobotPuVNHC (P : Acrobot) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    IsRegularVNHC P.toMechanicalLagrangian (acrobotPuVNHC f) ∧
    ∀ z, decouplingMatrix P.toMechanicalLagrangian (acrobotPuVNHC f) z 0 0 =
      (3 + 2 * angleCos (z.1 1)) / (P.m * P.l ^ 2 * (2 - angleCos (z.1 1) ^ 2)) ∧
      0 < decouplingMatrix P.toMechanicalLagrangian (acrobotPuVNHC f) z 0 0 := by
  have hf_ac : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (fun x : ℝ ↦ (f x : AddCircle (2 * Real.pi))) :=
    (AddCircle.contMDiff_coe (2 * Real.pi) 2).comp hf.contMDiff
  rw [acrobotPuVNHC_eq_acrobotCirclePuVNHC]
  refine ⟨isRegularVNHC_acrobotCirclePuVNHC P hf_ac, fun z ↦ ?_⟩
  exact decouplingMatrix_acrobotCirclePuVNHC P ((hf_ac (z.2 0)).mdifferentiableAt (by simp))

/-- The proposed arctangent constraint $q_a = \bar{q}_a \arctan(I p_u)$ (`eqn:acrobot-constraint`)
is a regular VNHC of order $1$ for any $\bar{q}_a, I \in \mathbb{R}$. -/
theorem isRegularVNHC_acrobotConstraint (P : Acrobot) (qBar I : ℝ) :
    IsRegularVNHC P.toMechanicalLagrangian (acrobotPuVNHC (acrobotConstraintF qBar I)) :=
  (isRegularVNHC_acrobotPuVNHC P ((contDiff_acrobotConstraintF qBar I).of_le (by simp))).1

private lemma unactPotentialGrad_acrobot (P : Acrobot) (qLift : Fin 2 → ℝ) :
    unactPotentialGrad P.toMechanicalLagrangian (configCover (fun _ : Fin 2 ↦ true) qLift) 0 =
      P.m * P.g * P.l * (2 * Real.sin (qLift 0) + Real.sin (qLift 0 + qLift 1)) := by
  have hP : DifferentiableAt ℝ
      (P.toMechanicalLagrangian.P ∘ configCover (fun _ : Fin 2 ↦ true)) qLift :=
    P.toMechanicalLagrangian.hP_smooth.differentiable (by simp) qLift
  have hun : unactIdx P.toMechanicalLagrangian.hk 0 = 0 := by rw [unactIdx_apply]; rfl
  rw [unactPotentialGrad_configCover, unactProjMatrix_mulVec_apply, vecGrad_apply, hun]
  have hline : HasDerivAt (fun s : ℝ ↦ qLift + s • Pi.single (0 : Fin 2) 1)
      (Pi.single (0 : Fin 2) 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).const_add
      qLift
  have hfun : ∀ s : ℝ, (P.toMechanicalLagrangian.P ∘ configCover (fun _ : Fin 2 ↦ true))
      (qLift + s • Pi.single (0 : Fin 2) 1) =
      -P.m * P.g * P.l *
        (2 * Real.cos (qLift 0 + s) + Real.cos (qLift 0 + s + qLift 1)) := fun s ↦ by
    rw [Function.comp_apply, Acrobot.toMechanicalLagrangian_P, acrobotPotential_apply,
      configCover_apply, configCover_apply, coordProj_true, coordProj_true,
      ← AddCircle.coe_add (2 * Real.pi), angleCos_coe, angleCos_coe]
    simp
  have hderiv_1d : HasDerivAt (fun s : ℝ ↦ -P.m * P.g * P.l *
      (2 * Real.cos (qLift 0 + s) + Real.cos (qLift 0 + s + qLift 1)))
      (P.m * P.g * P.l * (2 * Real.sin (qLift 0) + Real.sin (qLift 0 + qLift 1))) 0 := by
    have hq0 : HasDerivAt (fun s : ℝ ↦ qLift 0 + s) 1 0 := (hasDerivAt_id 0).const_add (qLift 0)
    have hq01 : HasDerivAt (fun s : ℝ ↦ qLift 0 + s + qLift 1) 1 0 := hq0.add_const (qLift 1)
    have hc1 := hq0.cos.const_mul (2 : ℝ)
    have hc2 := hq01.cos
    convert (hc1.add hc2).const_mul (-P.m * P.g * P.l) using 1
    simp only [add_zero]
    ring
  have hcomp : HasDerivAt (fun s : ℝ ↦ (P.toMechanicalLagrangian.P ∘
      configCover (fun _ : Fin 2 ↦ true)) (qLift + s • Pi.single (0 : Fin 2) 1))
      (fderiv ℝ (P.toMechanicalLagrangian.P ∘ configCover (fun _ : Fin 2 ↦ true)) qLift
        (Pi.single (0 : Fin 2) 1)) 0 :=
    hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hderiv_eq := hderiv_1d.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
  exact hcomp.unique hderiv_eq

/-- On the proposed arctangent constraint $q_a = \bar{q}_a \arctan(I p_u)$, `zeroDynamicsMomentum`
equals `acrobotGTrue` (`eqn:g-qpu`, `main.tex:759-766`). -/
theorem zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue (P : Acrobot)
    (qBar I q_u : ℝ) {z : ConfigSpace (fun _ : Fin 2 ↦ true) × (Fin 2 → ℝ)}
    (hq0 : z.1 0 = (q_u : AddCircle (2 * Real.pi)))
    (hq1 : z.1 1 = (acrobotConstraintF qBar I (z.2 0) : AddCircle (2 * Real.pi))) :
    zeroDynamicsMomentum P.toMechanicalLagrangian
      (acrobotPuVNHC (acrobotConstraintF qBar I)) z 0 =
      acrobotGTrue P qBar I q_u (z.2 0) := by
  let S := P.toMechanicalLagrangian
  let h := acrobotPuVNHC (acrobotConstraintF qBar I)
  have hdiff_f : DifferentiableAt ℝ (acrobotConstraintF qBar I) (z.2 0) :=
    ((contDiff_acrobotConstraintF qBar I).differentiable (by simp)).differentiableAt
  have hderiv_f : deriv (acrobotConstraintF qBar I) (z.2 0) =
      qBar * I / (1 + I ^ 2 * z.2 0 ^ 2) := by
    have hmul : HasDerivAt (fun x : ℝ ↦ I * x) I (z.2 0) := by
      simpa using (hasDerivAt_id (z.2 0)).const_mul I
    have harctan : HasDerivAt (acrobotConstraintF qBar I)
        (qBar * (1 / (1 + (I * z.2 0) ^ 2) * I)) (z.2 0) := by
      rw [acrobotConstraintF_def]
      exact (hmul.arctan).const_mul qBar
    rw [harctan.deriv]
    ring
  have hf_ac : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ)
      (fun x : ℝ ↦ (acrobotConstraintF qBar I x : AddCircle (2 * Real.pi))) (z.2 0) :=
    ((AddCircle.hasMFDerivAt_coe (2 * Real.pi) _).mdifferentiableAt).comp (z.2 0)
      hdiff_f.mdifferentiableAt
  have hdq : dh_q h z = Matrix.of ![![0, 1]] := by
    rw [show h = acrobotCirclePuVNHC _ from acrobotPuVNHC_eq_acrobotCirclePuVNHC _]
    exact dh_q_acrobotCirclePuVNHC hf_ac
  have hdpu : dh_pu S.hk h z = Matrix.of ![![-(qBar * I / (1 + I ^ 2 * z.2 0 ^ 2))]] := by
    rw [dh_pu_acrobotPuVNHC hdiff_f, hderiv_f]
  have hcov_q : configCover (fun _ : Fin 2 ↦ true) ![q_u, acrobotConstraintF qBar I (z.2 0)] =
      z.1 := by
    ext r
    rw [configCover_apply]
    fin_cases r
    · simp only [coordProj_true]; exact hq0.symm
    · simp only [coordProj_true]; exact hq1.symm
  have hpot : unactPotentialGrad S z.1 0 =
      P.m * P.g * P.l *
        (2 * Real.sin q_u + Real.sin (q_u + acrobotConstraintF qBar I (z.2 0))) := by
    rw [← hcov_q]
    simpa using unactPotentialGrad_acrobot P ![q_u, acrobotConstraintF qBar I (z.2 0)]
  have hDinv : (S.D z.1)⁻¹ = acrobotInertiaInv P (z.1 0, z.1 1) := by
    rw [Acrobot.toMechanicalLagrangian_D, acrobotInertiaInv_eq_inv]
  have hca : angleCos (z.1 1) = Real.cos (acrobotConstraintF qBar I (z.2 0)) := by
    rw [hq1, angleCos_coe]
  let c_a := Real.cos (acrobotConstraintF qBar I (z.2 0))
  let d_den := P.m * P.l ^ 2 * (2 - c_a ^ 2)
  have hm := P.hm.ne'; have hl := P.hl.ne'
  have hc3 : 3 + 2 * Real.cos (acrobotConstraintF qBar I (z.2 0)) ≠ 0 := by
    linarith [Real.neg_one_le_cos (acrobotConstraintF qBar I (z.2 0))]
  have hi : 1 + I ^ 2 * z.2 0 ^ 2 ≠ 0 := by positivity
  have hd : 2 - Real.cos (acrobotConstraintF qBar I (z.2 0)) ^ 2 ≠ 0 := by
    linarith [Real.cos_sq_le_one (acrobotConstraintF qBar I (z.2 0))]
  have hdec_eq : matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk =
      Matrix.of ![![(3 + 2 * c_a) / d_den]] := by
    rw [matA_apply, hdq, hDinv, acrobotInertiaInv_apply, ← acrobotB_eq_simplyActuatedInputMatrix P,
      Acrobot.toMechanicalLagrangian_B, acrobotB_def, hca]
    ext i j
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0; subst hj0
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c_a, d_den]
    ring
  have hdec_inv : (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ 0 0 =
      d_den / (3 + 2 * c_a) := by
    have h00 : (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk) 0 0 =
        (3 + 2 * c_a) / d_den := by
      rw [hdec_eq]; rfl
    have hc3' : 3 + 2 * c_a ≠ 0 := hc3
    have hd' : 2 - c_a ^ 2 ≠ 0 := hd
    have hunit : IsUnit (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk).det := by
      rw [Matrix.det_fin_one, h00]
      exact isUnit_iff_ne_zero.mpr (div_ne_zero hc3' (by positivity))
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv _ hunit) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, h00] at hmul
    have hne : (3 + 2 * c_a) / d_den ≠ 0 := div_ne_zero hc3' (by positivity)
    calc
      (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ 0 0
          = ((3 + 2 * c_a) / d_den)⁻¹ := eq_inv_of_mul_eq_one_right hmul
      _ = d_den / (3 + 2 * c_a) := by field_simp [hne]
  rw [zeroDynamicsMomentum_apply]
  change ∑ j : Fin 1, (matA S (dh_q h z) z.1 * simplyActuatedInputMatrix S.hk)⁻¹ 0 j *
      (dh_pu S.hk h z *ᵥ unactPotentialGrad S z.1 -
        matA S (dh_q h z) z.1 *ᵥ (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2))) j =
      acrobotGTrue P qBar I q_u (z.2 0)
  rw [Fin.sum_univ_one, hdec_inv, Pi.sub_apply]
  have hterm1 : (dh_pu S.hk h z *ᵥ unactPotentialGrad S z.1) 0 =
      -(qBar * I / (1 + I ^ 2 * z.2 0 ^ 2)) *
        (P.m * P.g * P.l *
          (2 * Real.sin q_u + Real.sin (q_u + acrobotConstraintF qBar I (z.2 0)))) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hdpu, hpot]
    simp
  have hterm2 : (matA S (dh_q h z) z.1 *ᵥ
      (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2))) 0 =
      (-(1 + c_a) / d_den) * z.2 0 := by
    have hun0 : unactIdx S.hk 0 = 0 := by rw [unactIdx_apply]; rfl
    have hact0 : actIdx S.hk 0 = 1 := by rw [actIdx_apply]; rfl
    have hemb : unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ z.2) = ![z.2 0, 0] := by
      ext r
      revert r
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← hun0, unactEmbedMatrix_mulVec_unactIdx, unactProjMatrix_mulVec_apply,
          hun0]
        rfl
      · conv_lhs => rw [← hact0, unactEmbedMatrix_mulVec_actIdx]
        rfl
    rw [hemb, matA_apply, hdq, hDinv, acrobotInertiaInv_apply, hca]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c_a, d_den]
    ring
  rw [hterm1, hterm2, acrobotGTrue_apply]
  dsimp only [c_a, d_den]
  field_simp [hm, hl, hc3, hi, hd]
  ring

/-- Specialization of Theorem 3 (`thm:zero-dynamics`) to `acrobotConstraintF`: every trajectory of
the acrobot remaining on the constraint manifold satisfies `eqn:acrobot-constrained-dynamics` and
`p_a = acrobotGTrue`. -/
theorem zero_dynamics_acrobotConstraint_eq_field (P : Acrobot) (qBar I : ℝ)
    {q : ℝ → ConfigSpace (fun _ : Fin 2 ↦ true)} {p : ℝ → Fin 2 → ℝ} {τ : ℝ → Fin 1 → ℝ}
    (hcurve : IsMechHamiltonianCurve P.toMechanicalLagrangian q p τ)
    (hinv : ∀ t : ℝ, (q t, p t) ∈ vnhcManifold P.toMechanicalLagrangian
      (acrobotPuVNHC (acrobotConstraintF qBar I))) (t : ℝ) :
    q t 1 = (acrobotConstraintF qBar I (p t 0) : AddCircle (2 * Real.pi)) ∧
    p t 1 = acrobotGTrue P qBar I (angleToReal (q t 0)) (p t 0) ∧
    ∃ qLift : ℝ → Fin 2 → ℝ,
      (∀ᶠ s in 𝓝 t, configCover (fun _ : Fin 2 ↦ true) (qLift s) = q s) ∧
      HasDerivAt (fun s ↦ (qLift s 0, p s 0))
        (acrobotConstrainedFieldLift P qBar I (qLift t 0, p t 0)) t := by
  let S := P.toMechanicalLagrangian
  let fGraph : ConfigSpace (unactFlags S.hk (fun _ : Fin 2 ↦ true)) × (Fin 1 → ℝ) →
      ConfigSpace (actFlags S.hk (fun _ : Fin 2 ↦ true)) :=
    fun qp (_ : Fin 1) ↦ ((acrobotConstraintF qBar I (qp.2 0) : AddCircle (2 * Real.pi)) :
      ConfigCoord true)
  have hgraph : acrobotPuVNHC (acrobotConstraintF qBar I) = graphVNHC S fGraph :=
    acrobotPuVNHC_eq_graphVNHC P (acrobotConstraintF qBar I)
  have hreg : IsRegularVNHC S (graphVNHC S fGraph) :=
    hgraph ▸ isRegularVNHC_acrobotConstraint P qBar I
  have hinv' : ∀ s : ℝ, (q s, p s) ∈ vnhcManifold S (graphVNHC S fGraph) := fun s ↦
    hgraph ▸ hinv s
  obtain ⟨hqa, ⟨qLift, hcov, hqLift_d⟩, hp_d⟩ :=
    zero_dynamics_of_isInertiallyActuated S (isInertiallyActuated_acrobot P)
      (acrobotB_eq_simplyActuatedInputMatrix P) hreg hcurve hinv' t
  have hun0 : unactIdx S.hk 0 = 0 := by rw [unactIdx_apply]; rfl
  have hact0 : actIdx S.hk 0 = 1 := by rw [actIdx_apply]; rfl
  have hqt1 : q t 1 = (acrobotConstraintF qBar I (p t 0) : AddCircle (2 * Real.pi)) := by
    have h := congrFun hqa 0
    rw [actConfig_apply, hact0] at h
    dsimp only [fGraph] at h
    simp only [unactProjMatrix_mulVec_apply, hun0] at h
    exact h
  have hqu_eq : q t 0 = (angleToReal (q t 0) : AddCircle (2 * Real.pi)) :=
    (coe_angleToReal (q t 0)).symm
  have hpa_eq : p t 1 = acrobotGTrue P qBar I (angleToReal (q t 0)) (p t 0) := by
    have h1 : actProjMatrix S.hk *ᵥ p t =
        zeroDynamicsMomentum S (graphVNHC S fGraph) (q t, p t) :=
      actProjMatrix_mulVec_eq_zeroDynamicsMomentum S (isInertiallyActuated_acrobot P)
        (acrobotB_eq_simplyActuatedInputMatrix P) hreg (hinv' t)
    have h10 := congrFun h1 0
    rw [actProjMatrix_mulVec_apply, hact0, ← hgraph] at h10
    exact h10.trans (zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue P qBar I
      (angleToReal (q t 0)) hqu_eq hqt1)
  refine ⟨hqt1, hpa_eq, qLift, hcov, ?_⟩
  have hq0_cov : (qLift t 0 : AddCircle (2 * Real.pi)) = q t 0 := by
    have h0 := congrFun hcov.self_of_nhds 0
    rw [configCover_apply, coordProj_true] at h0
    exact h0
  have hq_d1 : HasDerivAt (fun s ↦ qLift s 0)
      (acrobotConstrainedFieldLift P qBar I (qLift t 0, p t 0)).1 t := by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hqLift_d
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply,
      unactProjMatrix_mulVec_apply, hun0] at h0
    refine h0.congr_deriv ?_
    have h_un : (unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t)) 0 = p t 0 := by
      conv_lhs => rw [← hun0, unactEmbedMatrix_mulVec_unactIdx, unactProjMatrix_mulVec_apply,
        hun0]
    have hg_eq : zeroDynamicsMomentum S (graphVNHC S fGraph)
        (q t, unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t)) 0 =
        acrobotGTrue P qBar I (qLift t 0) (p t 0) := by
      have hqt1' : q t 1 = (acrobotConstraintF qBar I
          ((unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t)) 0) :
          AddCircle (2 * Real.pi)) := by
        rw [h_un]; exact hqt1
      have hres := zeroDynamicsMomentum_acrobotConstraint_eq_acrobotGTrue P qBar I (qLift t 0)
        (z := (q t, unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t)))
        hq0_cov.symm hqt1'
      dsimp only at hres
      rw [h_un, hgraph] at hres
      exact hres
    have hf1 := (acrobotConstrainedFieldLift_eq_fullField P qBar I (qLift t 0, p t 0)).1
    rw [acrobotFullField_apply] at hf1
    dsimp only at hf1
    have hq_cfg : (((qLift t 0 : AddCircle (2 * Real.pi)),
        (acrobotConstraintF qBar I (p t 0) : AddCircle (2 * Real.pi))) : AcrobotAngles) =
        ((q t 0 : AddCircle (2 * Real.pi)), (q t 1 : AddCircle (2 * Real.pi))) := by
      ext <;> [exact hq0_cov; exact hqt1.symm]
    rw [hq_cfg] at hf1
    have hD_eq : (S.D (q t))⁻¹ = acrobotInertiaInv P ((q t 0 : AddCircle (2 * Real.pi)),
        (q t 1 : AddCircle (2 * Real.pi))) := by
      rw [Acrobot.toMechanicalLagrangian_D, acrobotInertiaInv_eq_inv]
    have hp_vec : unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t) +
        simplyActuatedInputMatrix S.hk *ᵥ zeroDynamicsMomentum S (graphVNHC S fGraph)
          (q t, unactEmbedMatrix S.hk *ᵥ (unactProjMatrix S.hk *ᵥ p t)) =
        ![p t 0, acrobotGTrue P qBar I (qLift t 0) (p t 0)] := by
      ext r
      revert r
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [Pi.add_apply, h_un]
        conv_lhs => rhs; rw [← hun0, simplyActuatedInputMatrix_mulVec_unactIdx]
        rw [add_zero]; rfl
      · conv_lhs =>
          rw [Pi.add_apply, ← hact0, unactEmbedMatrix_mulVec_actIdx,
            simplyActuatedInputMatrix_mulVec_actIdx, zero_add, hg_eq]
        rfl
    rw [hD_eq, hp_vec]
    exact hf1
  have hp_d1 : HasDerivAt (fun s ↦ p s 0)
      (acrobotConstrainedFieldLift P qBar I (qLift t 0, p t 0)).2 t := by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
      0).hasFDerivAt.comp_hasDerivAt t hp_d
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply,
      unactProjMatrix_mulVec_apply, Pi.neg_apply, hun0] at h0
    refine h0.congr_deriv ?_
    have hcov_q : configCover (fun _ : Fin 2 ↦ true)
        ![qLift t 0, acrobotConstraintF qBar I (p t 0)] = q t := by
      ext r
      rw [configCover_apply]
      fin_cases r
      · simp only [coordProj_true]; exact hq0_cov
      · simp only [coordProj_true]; exact hqt1.symm
    rw [← hcov_q]
    have hpot := unactPotentialGrad_acrobot P ![qLift t 0, acrobotConstraintF qBar I (p t 0)]
    change -(unactPotentialGrad P.toMechanicalLagrangian
        (configCover (fun _ ↦ true) ![qLift t 0, acrobotConstraintF qBar I (p t 0)]) 0) = _
    rw [hpot, acrobotConstrainedFieldLift_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  exact hq_d1.prodMk hp_d1

/-- Joint non-vacuity witness: the origin `((0, 0), 0)` lies on the constraint manifold
$\Gamma$ of the proposed acrobot arctangent VNHC for any `P`, `qBar`, `I`. -/
theorem zero_mem_vnhcManifold_acrobotConstraint (P : Acrobot) (qBar I : ℝ) :
    ((0 : ConfigSpace (fun _ : Fin 2 ↦ true)), (0 : Fin 2 → ℝ)) ∈
      vnhcManifold P.toMechanicalLagrangian (acrobotPuVNHC (acrobotConstraintF qBar I)) := by
  rw [mem_vnhcManifold_iff]
  refine ⟨?_, ?_⟩
  · ext i
    rw [acrobotPuVNHC_apply, acrobotConstraintF_apply]
    simp only [Pi.zero_apply, mul_zero, Real.arctan_zero]
    exact (congrArg (fun y : AddCircle (2 * Real.pi) ↦ (0 : AddCircle (2 * Real.pi)) - y)
      Real.Angle.coe_zero).trans (sub_zero (0 : AddCircle (2 * Real.pi)))
  · let fGraph : ConfigSpace (unactFlags P.toMechanicalLagrangian.hk (fun _ : Fin 2 ↦ true)) ×
        (Fin 1 → ℝ) → ConfigSpace (actFlags P.toMechanicalLagrangian.hk (fun _ : Fin 2 ↦ true)) :=
      fun qp (_ : Fin 1) ↦ ((acrobotConstraintF qBar I (qp.2 0) : AddCircle (2 * Real.pi)) :
        ConfigCoord true)
    have hgraph : acrobotPuVNHC (acrobotConstraintF qBar I) =
        graphVNHC P.toMechanicalLagrangian fGraph :=
      acrobotPuVNHC_eq_graphVNHC P (acrobotConstraintF qBar I)
    rw [hgraph, vnhcDriftDeriv_eq_of_dh_pa_zero _ _ (dh_pa_graphVNHC_eq_zero _ _ _),
      matM_eq_zero_of_isInertiallyActuated (isInertiallyActuated_acrobot P),
      Matrix.zero_mulVec, smul_zero, zero_add, Matrix.mulVec_zero, zero_sub]
    have hpot : unactPotentialGrad P.toMechanicalLagrangian 0 = 0 := by
      ext j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simpa using unactPotentialGrad_acrobot P 0
    rw [hpot, Matrix.mulVec_zero, neg_zero]

private lemma vecGrad_mechHamiltonianLift_acrobot_fst (P : Acrobot)
    (q₀ p₀ : Fin 2 → ℝ) (τ₀ : Fin 1 → ℝ) :
    -vecGrad (fun q' ↦ mechHamiltonianLift P.toMechanicalLagrangian (q', p₀)) q₀ +
        P.toMechanicalLagrangian.B *ᵥ τ₀ =
      (acrobotFullField P (τ₀ 0) (q₀ 0, q₀ 1) p₀).2 := by
  let S := P.toMechanicalLagrangian
  have hdiff : DifferentiableAt ℝ (fun q' ↦ mechHamiltonianLift S (q', p₀)) q₀ :=
    ((contDiff_mechHamiltonianLift S).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) q₀
  have hline : ∀ r : Fin 2, HasDerivAt (fun s : ℝ ↦ q₀ + s • Pi.single r 1) (Pi.single r 1) 0 :=
    fun r ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add q₀
  have hcomp : ∀ r : Fin 2,
      HasDerivAt (fun s : ℝ ↦ mechHamiltonianLift S (q₀ + s • Pi.single r 1, p₀))
        (vecGrad (fun q' ↦ mechHamiltonianLift S (q', p₀)) q₀ r) 0 := fun r ↦ by
    rw [vecGrad_apply]
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline r) (by simp)
  ext r
  rw [Pi.add_apply, Pi.neg_apply]
  fin_cases r
  · change -vecGrad (fun q' ↦ mechHamiltonianLift S (q', p₀)) q₀ 0 + (S.B *ᵥ τ₀) 0 =
      (acrobotFullField P (τ₀ 0) (q₀ 0, q₀ 1) p₀).2 0
    have hfun : (fun s : ℝ ↦ mechHamiltonianLift S (q₀ + s • Pi.single 0 1, p₀)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * dotProduct p₀
          ((acrobotInertiaInv P ((q₀ 0 : AddCircle (2 * Real.pi)),
            (q₀ 1 : AddCircle (2 * Real.pi)))).mulVec p₀) +
          (-P.m * P.g * P.l * (2 * Real.cos (q₀ 0 + s) + Real.cos (q₀ 0 + s + q₀ 1))) := by
      funext s
      rw [mechHamiltonianLift_apply, mechHamiltonian_apply, Acrobot.toMechanicalLagrangian_D,
        Acrobot.toMechanicalLagrangian_P, acrobotInertiaInv_eq_inv, acrobotPotential_apply,
        configCover_apply, configCover_apply, coordProj_true, coordProj_true]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
        add_zero, acrobotInertiaInv_apply]
      rw [← AddCircle.coe_add (2 * Real.pi)]
      simp only [angleCos_coe]
    have hq0 : HasDerivAt (fun s : ℝ ↦ q₀ 0 + s) 1 0 := (hasDerivAt_id 0).const_add (q₀ 0)
    have hq01 : HasDerivAt (fun s : ℝ ↦ q₀ 0 + s + q₀ 1) 1 0 := hq0.add_const (q₀ 1)
    have hpot : HasDerivAt
        (fun s : ℝ ↦ -P.m * P.g * P.l *
          (2 * Real.cos (q₀ 0 + s) + Real.cos (q₀ 0 + s + q₀ 1)))
        (P.m * P.g * P.l * (2 * Real.sin (q₀ 0) + Real.sin (q₀ 0 + q₀ 1))) 0 := by
      convert ((hq0.cos.const_mul (2 : ℝ)).add hq01.cos).const_mul (-P.m * P.g * P.l) using 1
      simp only [add_zero]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ mechHamiltonianLift S (q₀ + s • Pi.single 0 1, p₀))
        (P.m * P.g * P.l * (2 * Real.sin (q₀ 0) + Real.sin (q₀ 0 + q₀ 1))) 0 := by
      rw [hfun]
      exact ((hasDerivAt_const (0 : ℝ) _).add hpot).congr_deriv (zero_add _)
    rw [(hcomp 0).unique hd]
    have hB0 : (S.B *ᵥ τ₀) 0 = 0 := by
      simp [S, Acrobot.toMechanicalLagrangian_B, acrobotB_def, Matrix.mulVec, dotProduct]
    rw [hB0, acrobotFullField_apply]
    simp only [Matrix.cons_val_zero]
    ring
  · change -vecGrad (fun q' ↦ mechHamiltonianLift S (q', p₀)) q₀ 1 + (S.B *ᵥ τ₀) 1 =
      (acrobotFullField P (τ₀ 0) (q₀ 0, q₀ 1) p₀).2 1
    have hfun : (fun s : ℝ ↦ mechHamiltonianLift S (q₀ + s • Pi.single 1 1, p₀)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * dotProduct p₀
          ((acrobotInertiaInv P ((q₀ 0 : AddCircle (2 * Real.pi)),
            ((q₀ 1 + s : ℝ) : AddCircle (2 * Real.pi)))).mulVec p₀) +
          (-P.m * P.g * P.l * (2 * Real.cos (q₀ 0) + Real.cos (q₀ 0 + (q₀ 1 + s)))) := by
      funext s
      rw [mechHamiltonianLift_apply, mechHamiltonian_apply, Acrobot.toMechanicalLagrangian_D,
        Acrobot.toMechanicalLagrangian_P, acrobotInertiaInv_eq_inv, acrobotPotential_apply,
        configCover_apply, configCover_apply, coordProj_true, coordProj_true]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_one, mul_zero,
        add_zero]
      rw [← AddCircle.coe_add (2 * Real.pi), angleCos_coe, angleCos_coe]
    have hq1 : HasDerivAt (fun s : ℝ ↦ q₀ 1 + s) 1 0 := (hasDerivAt_id 0).const_add (q₀ 1)
    have hkin_inner := (hasDerivAt_dotProduct_acrobotInertiaInv P (q₀ 0 : AddCircle (2 * Real.pi))
      (q₀ 1) p₀).comp_of_eq (0 : ℝ) hq1 (by simp)
    have hkin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * dotProduct p₀
        ((acrobotInertiaInv P ((q₀ 0 : AddCircle (2 * Real.pi)),
          ((q₀ 1 + s : ℝ) : AddCircle (2 * Real.pi)))).mulVec p₀))
        ((1 / 2 : ℝ) * dotProduct p₀
          ((acrobotDqaInertiaInv P (q₀ 1 : AddCircle (2 * Real.pi))).mulVec p₀)) 0 :=
      (hkin_inner.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [mul_one])
    have hq01 : HasDerivAt (fun s : ℝ ↦ q₀ 0 + (q₀ 1 + s)) 1 0 := hq1.const_add (q₀ 0)
    have hpot : HasDerivAt
        (fun s : ℝ ↦ -P.m * P.g * P.l *
          (2 * Real.cos (q₀ 0) + Real.cos (q₀ 0 + (q₀ 1 + s))))
        (P.m * P.g * P.l * Real.sin (q₀ 0 + q₀ 1)) 0 := by
      convert ((hasDerivAt_const (0 : ℝ) _).add hq01.cos).const_mul (-P.m * P.g * P.l) using 1
      simp only [add_zero]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ mechHamiltonianLift S (q₀ + s • Pi.single 1 1, p₀))
        ((1 / 2 : ℝ) * dotProduct p₀
          ((acrobotDqaInertiaInv P (q₀ 1 : AddCircle (2 * Real.pi))).mulVec p₀) +
          P.m * P.g * P.l * Real.sin (q₀ 0 + q₀ 1)) 0 := by
      rw [hfun]; exact hkin.add hpot
    rw [(hcomp 1).unique hd]
    have hB1 : (S.B *ᵥ τ₀) 1 = τ₀ 0 := by
      simp [S, Acrobot.toMechanicalLagrangian_B, acrobotB_def, Matrix.mulVec, dotProduct]
    rw [hB1, acrobotFullField_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- Equivalence between `IsMechHamiltonianCurve P.toMechanicalLagrangian` and the explicit
lifted acrobot Hamiltonian equations `acrobotFullField` (`eq:acrobot:model`,
`main.tex:320-327`). -/
theorem isMechHamiltonianCurve_acrobot_iff (P : Acrobot)
    (q : ℝ → ConfigSpace (fun _ : Fin 2 ↦ true)) (p : ℝ → Fin 2 → ℝ) (τ : ℝ → Fin 1 → ℝ) :
    IsMechHamiltonianCurve P.toMechanicalLagrangian q p τ ↔
      ∀ t₀ : ℝ, ∃ qLift : ℝ → Fin 2 → ℝ,
        (∀ᶠ t in 𝓝 t₀, configCover (fun _ : Fin 2 ↦ true) (qLift t) = q t) ∧
        HasDerivAt (fun t ↦ ((qLift t 0, qLift t 1), p t))
          (acrobotFullField P (τ t₀ 0) (qLift t₀ 0, qLift t₀ 1) (p t₀)) t₀ := by
  rw [isMechHamiltonianCurve_iff]
  refine forall_congr' fun t₀ ↦ exists_congr fun qLift ↦ and_congr_right fun _ ↦ ?_
  have hfst_eq : vecGrad (fun p' ↦ mechHamiltonianLift P.toMechanicalLagrangian (qLift t₀, p'))
      (p t₀) =
      (acrobotInertiaInv P ((qLift t₀ 0 : AddCircle (2 * Real.pi)),
        (qLift t₀ 1 : AddCircle (2 * Real.pi)))).mulVec (p t₀) := by
    rw [vecGrad_mechHamiltonianLift_snd, Acrobot.toMechanicalLagrangian_D,
      acrobotInertiaInv_eq_inv, configCover_apply, configCover_apply, coordProj_true,
      coordProj_true]
  have hsnd_eq : -vecGrad (fun q' ↦ mechHamiltonianLift P.toMechanicalLagrangian (q', p t₀))
      (qLift t₀) + P.toMechanicalLagrangian.B *ᵥ τ t₀ =
      (acrobotFullField P (τ t₀ 0) (qLift t₀ 0, qLift t₀ 1) (p t₀)).2 :=
    vecGrad_mechHamiltonianLift_acrobot_fst P (qLift t₀) (p t₀) (τ t₀)
  have h1_eq : (acrobotFullField P (τ t₀ 0) (qLift t₀ 0, qLift t₀ 1) (p t₀)).1 =
      ((acrobotInertiaInv P ((qLift t₀ 0 : AddCircle (2 * Real.pi)),
          (qLift t₀ 1 : AddCircle (2 * Real.pi)))).mulVec (p t₀) 0,
        (acrobotInertiaInv P ((qLift t₀ 0 : AddCircle (2 * Real.pi)),
          (qLift t₀ 1 : AddCircle (2 * Real.pi)))).mulVec (p t₀) 1) := by
    rw [acrobotFullField_apply]
  rw [hfst_eq, hsnd_eq]
  constructor
  · rintro ⟨hq, hp⟩
    have hq0 := hasDerivAt_pi.mp hq 0
    have hq1 := hasDerivAt_pi.mp hq 1
    exact ((hq0.prodMk hq1).prodMk hp).congr_deriv (Prod.ext h1_eq.symm rfl)
  · intro hall
    have hqPair : HasDerivAt (fun t ↦ (qLift t 0, qLift t 1))
        (acrobotFullField P (τ t₀ 0) (qLift t₀ 0, qLift t₀ 1) (p t₀)).1 t₀ :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hall
    have hp : HasDerivAt p (acrobotFullField P (τ t₀ 0) (qLift t₀ 0, qLift t₀ 1) (p t₀)).2 t₀ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt t₀ hall
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hp⟩
    fin_cases i
    · change HasDerivAt (fun t ↦ qLift t 0)
        ((acrobotInertiaInv P ((qLift t₀ 0 : AddCircle (2 * Real.pi)),
          (qLift t₀ 1 : AddCircle (2 * Real.pi)))).mulVec (p t₀) 0) t₀
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hqPair).congr_deriv
        (congrArg Prod.fst h1_eq)
    · change HasDerivAt (fun t ↦ qLift t 1)
        ((acrobotInertiaInv P ((qLift t₀ 0 : AddCircle (2 * Real.pi)),
          (qLift t₀ 1 : AddCircle (2 * Real.pi)))).mulVec (p t₀) 1) t₀
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hqPair).congr_deriv
        (congrArg Prod.snd h1_eq)

end Papers.arxiv_2410_08653
