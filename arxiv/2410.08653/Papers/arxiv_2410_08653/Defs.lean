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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.MFDeriv.Pi

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Core Manifolds, Mechanical Lagrangians, Acrobot Model, and Supervisors

Core mathematical carriers and definitions for Moran-MacDonald, Maggiore, and Wang,
*From gymnastics to virtual nonholonomic constraints: energy injection, dissipation, and
regulation for the acrobot* (`arXiv:2410.08653v1`, Sections 1, 2, 3.1, and 4.2):

## Main declarations

* `ConfigCoord`, `coordProj`, `ConfigSpace`, `configCover`, `configSpaceRealEquiv`:
  product configuration manifolds $\mathcal{Q} = [\mathbb{R}]_{T_1} \times \cdots \times
  [\mathbb{R}]_{T_n}$ with universal covering projection $\mathbb{R}^n \to \mathcal{Q}$.
* `MechanicalLagrangian`, `mechLagrangian`, `mechHamiltonian`, `mechHamiltonianLift`:
  mechanical systems with smooth positive-definite inertia $D(q)$, smooth potential $P(q)$,
  and full-column-rank constant input matrix $B$.
* `Acrobot`, `unitAcrobot`, `AcrobotAngles`, `AcrobotPhase`, `TorsoPhase`, `liftToTorsoPhase`,
  `angleCos`, `angleSin`, `angleToReal`: two-link acrobot model on $\mathbb{S}^1 \times
  \mathbb{S}^1$ and torso phase space $\mathbb{S}^1 \times \mathbb{R}$.
* `acrobotInertia`, `acrobotInertiaInv`, `acrobotPotential`, `acrobotB`, `acrobotHamiltonian`,
  `acrobotDqaInertiaInv`, `acrobotFullField`, `Acrobot.toMechanicalLagrangian`:
  acrobot inertia, potential, Hamiltonian, lifted equations of motion, and canonical embedding
  into `MechanicalLagrangian 2 1 (fun _ ↦ true)`.
* `SupervisorMode`, `rotationSupervisor`, `oscillationSupervisor`, `oscillationSupervisor_at_pi`:
  hysteresis switching supervisors for energy regulation (Section 4.2).

## Source correspondence

* `main.tex`:
  - Section 1 (`\Rt{T}`): `ConfigCoord`, `ConfigSpace`, `configCover`.
  - `\label{eqn:acrobot-inertia}`, `\label{eq:acrobot:model}`:
    `acrobotInertia`, `acrobotPotential`, `acrobotB`, `acrobotHamiltonian`, `acrobotFullField`.
  - `\label{eqn:hamiltonian}`: `MechanicalLagrangian`, `mechLagrangian`, `mechHamiltonian`.
  - `\label{sec:energy-reg}`: `SupervisorMode`, `rotationSupervisor`, `oscillationSupervisor`,
    `oscillationSupervisor_at_pi`.

## Formalization Notes

In Section 4.2 (`main.tex:969, 977`), at the right hysteresis endpoint
$\delta = \pi / q_{\mathrm{des}} - 1$ we have $(1 + \delta) q_{\mathrm{des}} = \pi$, so
`oscillationSupervisor` selects `.extend` rather than `.dissipate` at $|q_u| = \pi$; strict
inequality $\delta < \pi / q_{\mathrm{des}} - 1$ yields `.dissipate`
(`oscillationSupervisor_at_pi`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Configuration Manifold and Covering Map -/

/-- Single coordinate space $[\mathbb{R}]_T$: `AddCircle (2 * Real.pi)` when `b = true` (an angle)
and `ℝ` when `b = false` (a displacement). -/
@[expose] def ConfigCoord (b : Bool) : Type :=
  if b then AddCircle (2 * Real.pi) else ℝ

/-- Definitional expansion of `ConfigCoord`. -/
theorem configCoord_def (b : Bool) :
    ConfigCoord b = if b then AddCircle (2 * Real.pi) else ℝ := by
  rfl

instance instTopologicalSpaceConfigCoord (b : Bool) : TopologicalSpace (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (TopologicalSpace ℝ)
  | true => inferInstanceAs (TopologicalSpace (AddCircle (2 * Real.pi)))

instance instT2SpaceConfigCoord (b : Bool) : T2Space (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (T2Space ℝ)
  | true => inferInstanceAs (T2Space (AddCircle (2 * Real.pi)))

/-- Charted-space structure on `ConfigCoord b` modeled on `ℝ`. -/
noncomputable instance instChartedSpaceConfigCoord (b : Bool) :
    ChartedSpace ℝ (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (ChartedSpace ℝ ℝ)
  | true => AddCircle.instChartedSpace (2 * Real.pi)

/-- Smooth manifold structure on `ConfigCoord b`. -/
noncomputable instance instIsManifoldConfigCoord (b : Bool) {m : ℕ∞ω} :
    IsManifold 𝓘(ℝ) m (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (IsManifold 𝓘(ℝ) m ℝ)
  | true => AddCircle.instIsManifold (2 * Real.pi)

/-- Additive group structure on `ConfigCoord b`. -/
noncomputable instance instAddCommGroupConfigCoord (b : Bool) : AddCommGroup (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (AddCommGroup ℝ)
  | true => inferInstanceAs (AddCommGroup (AddCircle (2 * Real.pi)))

/-- Topological additive group continuity on `ConfigCoord b`. -/
noncomputable instance instContinuousAddConfigCoord (b : Bool) :
    ContinuousAdd (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (ContinuousAdd ℝ)
  | true => inferInstanceAs (ContinuousAdd (AddCircle (2 * Real.pi)))

/-- Topological negation continuity on `ConfigCoord b`. -/
noncomputable instance instContinuousNegConfigCoord (b : Bool) :
    ContinuousNeg (ConfigCoord b) :=
  match b with
  | false => inferInstanceAs (ContinuousNeg ℝ)
  | true => inferInstanceAs (ContinuousNeg (AddCircle (2 * Real.pi)))

instance instModuleRealConfigCoordFalse : Module ℝ (ConfigCoord false) :=
  inferInstanceAs (Module ℝ ℝ)

instance instContinuousSMulRealConfigCoordFalse : ContinuousSMul ℝ (ConfigCoord false) :=
  inferInstanceAs (ContinuousSMul ℝ ℝ)

/-- Canonical covering projection `ℝ → ConfigCoord b` (identity for displacements, quotient map
modulo $2\pi$ for angles). -/
@[expose] noncomputable def coordProj (b : Bool) (t : ℝ) : ConfigCoord b :=
  match b with
  | false => (t : ℝ)
  | true => (t : AddCircle (2 * Real.pi))

theorem coordProj_def (b : Bool) :
    coordProj b = fun t ↦ match b with
      | false => (t : ℝ)
      | true => (t : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem coordProj_false (t : ℝ) : coordProj false t = t := by
  rfl

@[simp]
theorem coordProj_true (t : ℝ) : coordProj true t = (t : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem coordProj_zero (b : Bool) : coordProj b 0 = 0 := by
  cases b
  · rfl
  · exact Real.Angle.coe_zero

theorem coordProj_add (b : Bool) (x y : ℝ) :
    coordProj b (x + y) = coordProj b x + coordProj b y := by
  cases b
  · rfl
  · exact AddCircle.coe_add (2 * Real.pi) x y

theorem coordProj_neg (b : Bool) (x : ℝ) :
    coordProj b (-x) = -coordProj b x := by
  cases b
  · rfl
  · exact Real.Angle.coe_neg x

theorem coordProj_sub (b : Bool) (x y : ℝ) :
    coordProj b (x - y) = coordProj b x - coordProj b y := by
  rw [sub_eq_add_neg, coordProj_add, coordProj_neg, ← sub_eq_add_neg]

theorem coordProj_surjective (b : Bool) : Function.Surjective (coordProj b) := by
  cases b
  · exact Function.surjective_id
  · exact QuotientAddGroup.mk_surjective

theorem hasMFDerivAt_coordProj (b : Bool) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (coordProj b) t (ContinuousLinearMap.id ℝ ℝ) := by
  cases b
  · exact (hasFDerivAt_id t).hasMFDerivAt
  · exact AddCircle.hasMFDerivAt_coe (2 * Real.pi) t

theorem contMDiff_coordProj (b : Bool) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) m (coordProj b) := by
  cases b
  · exact contMDiff_id
  · exact AddCircle.contMDiff_coe (2 * Real.pi) m

theorem isLocalDiffeomorph_coordProj (b : Bool) {m : ℕ∞ω} :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) m (coordProj b) := by
  cases b
  · exact (Diffeomorph.refl 𝓘(ℝ) ℝ m).isLocalDiffeomorph
  · exact AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) m

/-- Configuration manifold $\mathcal{Q} = [\mathbb{R}]_{T_1} \times \cdots \times
[\mathbb{R}]_{T_n}$ specified by angle flags `isAngle : Fin n → Bool`. -/
abbrev ConfigSpace {n : ℕ} (isAngle : Fin n → Bool) : Type :=
  ∀ i : Fin n, ConfigCoord (isAngle i)

/-- Universal covering projection `(Fin n → ℝ) → ConfigSpace isAngle`. -/
@[expose] noncomputable def configCover {n : ℕ} (isAngle : Fin n → Bool) (q : Fin n → ℝ) :
    ConfigSpace isAngle :=
  fun i ↦ coordProj (isAngle i) (q i)

theorem configCover_def {n : ℕ} (isAngle : Fin n → Bool) :
    configCover isAngle = fun q i ↦ coordProj (isAngle i) (q i) := by
  rfl

@[simp]
theorem configCover_apply {n : ℕ} (isAngle : Fin n → Bool) (q : Fin n → ℝ) (i : Fin n) :
    configCover isAngle q i = coordProj (isAngle i) (q i) := by
  rfl

@[simp]
theorem configCover_zero {n : ℕ} (isAngle : Fin n → Bool) :
    configCover isAngle 0 = 0 := by
  funext i; simp

theorem configCover_add {n : ℕ} (isAngle : Fin n → Bool) (q₁ q₂ : Fin n → ℝ) :
    configCover isAngle (q₁ + q₂) = configCover isAngle q₁ + configCover isAngle q₂ := by
  funext i; exact coordProj_add (isAngle i) (q₁ i) (q₂ i)

theorem configCover_sub {n : ℕ} (isAngle : Fin n → Bool) (q₁ q₂ : Fin n → ℝ) :
    configCover isAngle (q₁ - q₂) = configCover isAngle q₁ - configCover isAngle q₂ := by
  funext i; exact coordProj_sub (isAngle i) (q₁ i) (q₂ i)

theorem configCover_surjective {n : ℕ} (isAngle : Fin n → Bool) :
    Function.Surjective (configCover isAngle) := by
  intro q
  choose lift hlift using fun i ↦ coordProj_surjective (isAngle i) (q i)
  exact ⟨lift, funext hlift⟩

theorem contMDiff_configCover {n : ℕ} (isAngle : Fin n → Bool) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) m
      (configCover isAngle) := by
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  exact (contMDiff_coordProj (isAngle i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contMDiff

theorem hasMFDerivAt_configCover {n : ℕ} (isAngle : Fin n → Bool) (q : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (configCover isAngle) q (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  refine (TauCeti.hasMFDerivAt_pi (M := fun i : Fin n ↦ ConfigCoord (isAngle i))
    (I := fun _ ↦ 𝓘(ℝ)) (f := configCover isAngle)
    (f' := fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    fun i ↦ ?_).congr_mfderiv ?_
  · exact (hasMFDerivAt_coordProj (isAngle i) (q i)).comp q
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasMFDerivAt
  · ext v i; rfl

theorem isLocalDiffeomorph_configCover {n : ℕ} (isAngle : Fin n → Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (configCover isAngle) := by
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_configCover isAngle)
    (by simp) fun q ↦ ⟨ContinuousLinearEquiv.refl ℝ (Fin n → ℝ), ?_⟩
  rw [(hasMFDerivAt_configCover isAngle q).mfderiv]
  rfl

/-- Canonical continuous linear equivalence `ConfigSpace (fun _ ↦ false) ≃L[ℝ] (Fin n → ℝ)`
when all coordinates are displacements. -/
@[expose] def configSpaceRealEquiv (n : ℕ) :
    ConfigSpace (fun _ : Fin n ↦ false) ≃L[ℝ] (Fin n → ℝ) where
  toFun q i := q i
  invFun q i := q i
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_apply i
  continuous_invFun := continuous_pi fun i ↦ continuous_apply i

theorem configSpaceRealEquiv_def (n : ℕ) :
    ⇑(configSpaceRealEquiv n) = fun q i ↦ (q i : ℝ) := by
  rfl

@[simp]
theorem configSpaceRealEquiv_apply (n : ℕ) (q : ConfigSpace (fun _ : Fin n ↦ false))
    (i : Fin n) : configSpaceRealEquiv n q i = q i := by
  rfl

@[simp]
theorem configSpaceRealEquiv_symm_apply (n : ℕ) (q : Fin n → ℝ) (i : Fin n) :
    (configSpaceRealEquiv n).symm q i = q i := by
  rfl

theorem configCover_real_eq_symm {n : ℕ} (q : Fin n → ℝ) :
    configCover (fun _ : Fin n ↦ false) q = (configSpaceRealEquiv n).symm q := by
  rfl

/-! ### 2. Matrix Smoothness and Mechanical Lagrangians -/

/-- Characterize `ContDiff` of a matrix-valued map entrywise under the elementwise norm. -/
theorem contDiff_matrix_iff_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {m : ℕ∞ω} {A : E → Matrix (Fin p) (Fin q) ℝ} :
    ContDiff ℝ m A ↔ ∀ i j, ContDiff ℝ m (fun x ↦ A x i j) := by
  change ContDiff ℝ m (fun x (i : Fin p) (j : Fin q) ↦ A x i j) ↔ _
  simp only [contDiff_pi]

theorem differentiableAt_matrix_iff_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} {x : E} {A : E → Matrix (Fin p) (Fin q) ℝ} :
    DifferentiableAt ℝ A x ↔ ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x := by
  change DifferentiableAt ℝ (fun y (i : Fin p) (j : Fin q) ↦ A y i j) x ↔ _
  simp only [differentiableAt_pi]

/-- Smoothness ($C^m$) of the matrix inverse `x ↦ (A x)⁻¹` for positive-definite matrices. -/
theorem contDiff_matrix_inv_of_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContDiff ℝ m A) (hPos : ∀ x, (A x).PosDef) :
    ContDiff ℝ m (fun x ↦ (A x)⁻¹) := by
  have hEnt : ∀ i j, ContDiff ℝ m (fun x ↦ A x i j) := contDiff_matrix_iff_entries.mp hA
  refine contDiff_matrix_iff_entries.mpr fun i j ↦ ?_
  have hdet : ∀ x, (A x).det ≠ 0 := fun x ↦ (hPos x).det_pos.ne'
  have hupd : ∀ k l, ContDiff ℝ m (fun x ↦ (A x).updateRow j (Pi.single i (1 : ℝ)) k l) :=
    fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hEnt k l
  have hadj : ContDiff ℝ m (fun x ↦ (A x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  have hinv_eq : (fun x ↦ (A x)⁻¹ i j) = fun x ↦ ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((ContDiff.matrix_det hEnt).inv hdet).mul hadj

/-- A forced mechanical Lagrangian on `ConfigSpace isAngle` with $n$ degrees of freedom,
$k \le n$ control inputs, smooth positive-definite inertia matrix $D(q)$, smooth potential
energy $P(q)$, and full-column-rank constant input matrix $B$. -/
structure MechanicalLagrangian (n k : ℕ) (isAngle : Fin n → Bool) where
  /-- Configuration-dependent inertia matrix $D(q) \in \mathbb{R}^{n \times n}$. -/
  D : ConfigSpace isAngle → Matrix (Fin n) (Fin n) ℝ
  /-- Configuration-dependent potential energy $P(q) \in \mathbb{R}$. -/
  P : ConfigSpace isAngle → ℝ
  /-- Constant input matrix $B \in \mathbb{R}^{n \times k}$. -/
  B : Matrix (Fin n) (Fin k) ℝ
  /-- Input dimension does not exceed configuration dimension. -/
  hk : k ≤ n
  /-- Smoothness of $D$ lifted along `configCover isAngle`. -/
  hD_smooth : ContDiff ℝ ∞ (D ∘ configCover isAngle)
  /-- Positive definiteness of $D(q)$ at every configuration $q$. -/
  hD_posDef : ∀ q, (D q).PosDef
  /-- Smoothness of $P$ lifted along `configCover isAngle`. -/
  hP_smooth : ContDiff ℝ ∞ (P ∘ configCover isAngle)
  /-- Full column rank of the constant input matrix $B$. -/
  hB_rank : B.rank = k

/-- Lagrangian $\mathcal{L}(q, \dot{q}) = \frac{1}{2} \dot{q}^{\mathsf{T}} D(q) \dot{q} - P(q)$. -/
noncomputable def mechLagrangian {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (qDot : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct qDot (S.D q *ᵥ qDot) - S.P q

theorem mechLagrangian_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    mechLagrangian S = fun q qDot ↦ (1 / 2 : ℝ) * dotProduct qDot (S.D q *ᵥ qDot) - S.P q := by
  rfl

@[simp]
theorem mechLagrangian_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (qDot : Fin n → ℝ) :
    mechLagrangian S q qDot = (1 / 2 : ℝ) * dotProduct qDot (S.D q *ᵥ qDot) - S.P q := by
  rfl

/-- Hamiltonian $\mathcal{H}(q, p) = \frac{1}{2} p^{\mathsf{T}} D(q)^{-1} p + P(q)$. -/
noncomputable def mechHamiltonian {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct p ((S.D q)⁻¹ *ᵥ p) + S.P q

theorem mechHamiltonian_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    mechHamiltonian S = fun q p ↦ (1 / 2 : ℝ) * dotProduct p ((S.D q)⁻¹ *ᵥ p) + S.P q := by
  rfl

@[simp]
theorem mechHamiltonian_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    mechHamiltonian S q p = (1 / 2 : ℝ) * dotProduct p ((S.D q)⁻¹ *ᵥ p) + S.P q := by
  rfl

/-- Lifted Hamiltonian $\mathcal{H}_{\mathrm{lift}} : \mathbb{R}^n \times \mathbb{R}^n \to
\mathbb{R}$ obtained by pulling back `mechHamiltonian S` along `configCover isAngle`. -/
noncomputable def mechHamiltonianLift {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  mechHamiltonian S (configCover isAngle z.1) z.2

theorem mechHamiltonianLift_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    mechHamiltonianLift S = fun z ↦ mechHamiltonian S (configCover isAngle z.1) z.2 := by
  rfl

@[simp]
theorem mechHamiltonianLift_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    mechHamiltonianLift S z = mechHamiltonian S (configCover isAngle z.1) z.2 := by
  rfl

theorem contDiff_mechSystem_D_inv {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    ContDiff ℝ ∞ (fun q ↦ (S.D (configCover isAngle q))⁻¹) :=
  contDiff_matrix_inv_of_posDef S.hD_smooth fun q ↦ S.hD_posDef (configCover isAngle q)

theorem contDiff_mechHamiltonianLift {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) :
    ContDiff ℝ ∞ (mechHamiltonianLift S) := by
  have hDinv_e : ∀ r c, ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (S.D (configCover isAngle z.1))⁻¹ r c) := fun r c ↦
    (contDiff_matrix_iff_entries.mp ((contDiff_mechSystem_D_inv S).comp contDiff_fst)) r c
  have hp_e : ∀ r, ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 r) := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).contDiff.comp contDiff_snd
  have hkin : ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (1 / 2 : ℝ) * dotProduct z.2 ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2)) := by
    have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (1 / 2 : ℝ) * dotProduct z.2 ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2)) =
        fun z ↦ (1 / 2 : ℝ) * ∑ r : Fin n, ∑ c : Fin n,
          z.2 r * (S.D (configCover isAngle z.1))⁻¹ r c * z.2 c := by
      funext z; congr 1; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    refine contDiff_const.mul (ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ ?_)
    exact ((hp_e r).mul (hDinv_e r c)).mul (hp_e c)
  have hfull : mechHamiltonianLift S = fun z ↦
      (1 / 2 : ℝ) * dotProduct z.2 ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2) +
        (S.P ∘ configCover isAngle) z.1 := by rfl
  rw [hfull]
  exact hkin.add (S.hP_smooth.comp contDiff_fst)

/-! ### 3. Two-Link Acrobot Model and Angle Trigonometry -/

/-- Simplified two-link acrobot with equal rod lengths $l > 0$, equal tip point masses $m > 0$,
and gravitational acceleration $g > 0$ (Section 2). -/
@[ext]
structure Acrobot where
  /-- Point mass at the tip of each link. -/
  m : ℝ
  /-- Length of the torso and leg rods. -/
  l : ℝ
  /-- Gravitational acceleration. -/
  g : ℝ
  /-- Positive link mass. -/
  hm : 0 < m
  /-- Positive link length. -/
  hl : 0 < l
  /-- Positive gravitational acceleration. -/
  hg : 0 < g

/-- Concrete physical benchmark acrobot ($m = 1$, $l = 1$, $g = 981 / 100$). -/
noncomputable def unitAcrobot : Acrobot where
  m := 1
  l := 1
  g := 981 / 100
  hm := by norm_num
  hl := by norm_num
  hg := by norm_num

/-- Definitional expansion of `unitAcrobot`. -/
theorem unitAcrobot_def :
    unitAcrobot =
      { m := 1, l := 1, g := 981 / 100,
        hm := by norm_num, hl := by norm_num, hg := by norm_num } := by
  rfl

@[simp]
theorem unitAcrobot_m : unitAcrobot.m = 1 := by rfl

@[simp]
theorem unitAcrobot_l : unitAcrobot.l = 1 := by rfl

@[simp]
theorem unitAcrobot_g : unitAcrobot.g = 981 / 100 := by rfl

/-- Acrobot configuration manifold $\mathbb{S}^1 \times \mathbb{S}^1$ of $(q_u, q_a)$. -/
abbrev AcrobotAngles : Type := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Full acrobot Hamiltonian phase space
$(\mathbb{S}^1 \times \mathbb{S}^1) \times \mathbb{R}^2$. -/
abbrev AcrobotPhase : Type := AcrobotAngles × (Fin 2 → ℝ)

/-- Reduced torso phase space $\mathbb{S}^1 \times \mathbb{R}$ parameterized by $(q_u, p_u)$. -/
abbrev TorsoPhase : Type := AddCircle (2 * Real.pi) × ℝ

/-- Covering projection $\mathbb{R} \times \mathbb{R} \to \mathbb{S}^1 \times \mathbb{R}$ onto
`TorsoPhase`. -/
noncomputable def liftToTorsoPhase (x : ℝ × ℝ) : TorsoPhase :=
  ((x.1 : AddCircle (2 * Real.pi)), x.2)

theorem liftToTorsoPhase_def :
    liftToTorsoPhase = fun x : ℝ × ℝ ↦ ((x.1 : AddCircle (2 * Real.pi)), x.2) := by
  rfl

@[simp]
theorem liftToTorsoPhase_apply (x : ℝ × ℝ) :
    liftToTorsoPhase x = ((x.1 : AddCircle (2 * Real.pi)), x.2) := by
  rfl

theorem liftToTorsoPhase_surjective : Function.Surjective liftToTorsoPhase := by
  rintro ⟨q, p⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨(r, p), rfl⟩

@[continuity, fun_prop]
theorem continuous_liftToTorsoPhase : Continuous liftToTorsoPhase :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd

/-- Cosine on `AddCircle (2 * Real.pi)`. -/
noncomputable def angleCos (θ : AddCircle (2 * Real.pi)) : ℝ := Real.Angle.cos θ

theorem angleCos_def : angleCos = fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.cos θ := by rfl
theorem angleCos_apply (θ : AddCircle (2 * Real.pi)) : angleCos θ = Real.Angle.cos θ := by rfl
@[simp] theorem angleCos_coe (r : ℝ) : angleCos (r : AddCircle (2 * Real.pi)) = Real.cos r :=
  Real.Angle.cos_coe r
@[simp] theorem angleCos_zero : angleCos 0 = 1 := Real.Angle.cos_zero
theorem angleCos_pi : angleCos (Real.pi : AddCircle (2 * Real.pi)) = -1 :=
  Real.Angle.cos_coe_pi
@[continuity, fun_prop] theorem continuous_angleCos : Continuous angleCos :=
  Real.Angle.continuous_cos

theorem abs_angleCos_le_one (θ : AddCircle (2 * Real.pi)) : |angleCos θ| ≤ 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact (angleCos_coe r).symm ▸ Real.abs_cos_le_one r

theorem angleCos_eq_one_iff {θ : AddCircle (2 * Real.pi)} : angleCos θ = 1 ↔ θ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ angleCos_zero⟩
  have hcos : Real.Angle.cos (θ : Real.Angle) = Real.cos 0 := by
    rw [Real.cos_zero]; exact h
  rcases Real.Angle.cos_eq_real_cos_iff_eq_or_eq_neg.mp hcos with h1 | h1
  · exact h1
  · rw [Real.Angle.coe_zero, neg_zero] at h1
    exact h1

theorem angleCos_eq_neg_one_iff {θ : AddCircle (2 * Real.pi)} :
    angleCos θ = -1 ↔ θ = (Real.pi : AddCircle (2 * Real.pi)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ angleCos_pi⟩
  have hcos : Real.Angle.cos (θ : Real.Angle) = Real.cos Real.pi := by
    rw [Real.cos_pi]; exact h
  rcases Real.Angle.cos_eq_real_cos_iff_eq_or_eq_neg.mp hcos with h1 | h1
  · exact h1
  · rw [Real.Angle.neg_coe_pi] at h1
    exact h1

/-- Sine on `AddCircle (2 * Real.pi)`. -/
noncomputable def angleSin (θ : AddCircle (2 * Real.pi)) : ℝ := Real.Angle.sin θ

theorem angleSin_def : angleSin = fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.sin θ := by rfl
theorem angleSin_apply (θ : AddCircle (2 * Real.pi)) : angleSin θ = Real.Angle.sin θ := by rfl
@[simp] theorem angleSin_coe (r : ℝ) : angleSin (r : AddCircle (2 * Real.pi)) = Real.sin r :=
  Real.Angle.sin_coe r
@[simp] theorem angleSin_zero : angleSin 0 = 0 := Real.Angle.sin_zero
theorem angleSin_pi : angleSin (Real.pi : AddCircle (2 * Real.pi)) = 0 :=
  Real.Angle.sin_coe_pi
@[continuity, fun_prop] theorem continuous_angleSin : Continuous angleSin :=
  Real.Angle.continuous_sin

/-- Canonical representative in $(-\pi, \pi]$ on `AddCircle (2 * Real.pi)`. -/
noncomputable def angleToReal (θ : AddCircle (2 * Real.pi)) : ℝ := Real.Angle.toReal θ

theorem angleToReal_def :
    angleToReal = fun θ : AddCircle (2 * Real.pi) ↦ Real.Angle.toReal θ := by rfl
theorem angleToReal_apply (θ : AddCircle (2 * Real.pi)) :
    angleToReal θ = Real.Angle.toReal θ := by rfl
theorem angleToReal_coe (r : ℝ) :
    angleToReal (r : AddCircle (2 * Real.pi)) = toIocMod Real.two_pi_pos (-Real.pi) r :=
  Real.Angle.toReal_coe r
theorem angleToReal_coe_eq_self_iff {r : ℝ} :
    angleToReal (r : AddCircle (2 * Real.pi)) = r ↔ -Real.pi < r ∧ r ≤ Real.pi :=
  Real.Angle.toReal_coe_eq_self_iff
@[simp] theorem coe_angleToReal (θ : AddCircle (2 * Real.pi)) :
    (angleToReal θ : AddCircle (2 * Real.pi)) = θ := Real.Angle.coe_toReal θ
@[simp] theorem angleToReal_inj {θ ψ : AddCircle (2 * Real.pi)} :
    angleToReal θ = angleToReal ψ ↔ θ = ψ := Real.Angle.toReal_inj
@[simp] theorem angleToReal_zero : angleToReal 0 = 0 := Real.Angle.toReal_zero
@[simp] theorem angleToReal_pi : angleToReal (Real.pi : AddCircle (2 * Real.pi)) = Real.pi :=
  Real.Angle.toReal_pi
theorem angleToReal_mem_Ioc (θ : AddCircle (2 * Real.pi)) :
    angleToReal θ ∈ Ioc (-Real.pi) Real.pi := Real.Angle.toReal_mem_Ioc θ
@[simp] theorem cos_angleToReal (θ : AddCircle (2 * Real.pi)) :
    Real.cos (angleToReal θ) = angleCos θ := Real.Angle.cos_toReal θ
@[simp] theorem sin_angleToReal (θ : AddCircle (2 * Real.pi)) :
    Real.sin (angleToReal θ) = angleSin θ := Real.Angle.sin_toReal θ

/-! ### 4. Acrobot Inertia, Potential, Hamiltonian, and Full Dynamics -/

/-- Acrobot inertia matrix $M(q)$ (`eqn:acrobot-inertia`). -/
noncomputable def acrobotInertia (P : Acrobot) (q : AcrobotAngles) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![P.m * P.l ^ 2 * (3 + 2 * angleCos q.2), P.m * P.l ^ 2 * (1 + angleCos q.2)],
              ![P.m * P.l ^ 2 * (1 + angleCos q.2), P.m * P.l ^ 2]]

theorem acrobotInertia_def :
    acrobotInertia = fun P q ↦
      Matrix.of ![![P.m * P.l ^ 2 * (3 + 2 * angleCos q.2), P.m * P.l ^ 2 * (1 + angleCos q.2)],
                  ![P.m * P.l ^ 2 * (1 + angleCos q.2), P.m * P.l ^ 2]] := by
  rfl

@[simp]
theorem acrobotInertia_apply (P : Acrobot) (q : AcrobotAngles) :
    acrobotInertia P q =
      Matrix.of ![![P.m * P.l ^ 2 * (3 + 2 * angleCos q.2), P.m * P.l ^ 2 * (1 + angleCos q.2)],
                  ![P.m * P.l ^ 2 * (1 + angleCos q.2), P.m * P.l ^ 2]] := by
  rfl

/-- Explicit inverse inertia matrix $M^{-1}(q)$ of the acrobot. -/
noncomputable def acrobotInertiaInv (P : Acrobot) (q : AcrobotAngles) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (P.m * P.l ^ 2 * (2 - angleCos q.2 ^ 2))) •
    Matrix.of ![![1, -(1 + angleCos q.2)], ![-(1 + angleCos q.2), 3 + 2 * angleCos q.2]]

theorem acrobotInertiaInv_def :
    acrobotInertiaInv = fun P q ↦
      (1 / (P.m * P.l ^ 2 * (2 - angleCos q.2 ^ 2))) •
        Matrix.of ![![1, -(1 + angleCos q.2)], ![-(1 + angleCos q.2), 3 + 2 * angleCos q.2]] := by
  rfl

@[simp]
theorem acrobotInertiaInv_apply (P : Acrobot) (q : AcrobotAngles) :
    acrobotInertiaInv P q =
      (1 / (P.m * P.l ^ 2 * (2 - angleCos q.2 ^ 2))) •
        Matrix.of ![![1, -(1 + angleCos q.2)], ![-(1 + angleCos q.2), 3 + 2 * angleCos q.2]] := by
  rfl

theorem one_le_two_sub_cos_sq (θ : AddCircle (2 * Real.pi)) : 1 ≤ 2 - angleCos θ ^ 2 := by
  have hsq : angleCos θ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (angleCos θ), abs_angleCos_le_one θ]
  linarith

theorem acrobotInertia_isSymm (P : Acrobot) (q : AcrobotAngles) :
    (acrobotInertia P q).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, acrobotInertia_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem acrobotInertia_det (P : Acrobot) (q : AcrobotAngles) :
    (acrobotInertia P q).det = P.m ^ 2 * P.l ^ 4 * (2 - angleCos q.2 ^ 2) := by
  rw [Matrix.det_fin_two, acrobotInertia_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem acrobotInertia_det_pos (P : Acrobot) (q : AcrobotAngles) :
    0 < (acrobotInertia P q).det := by
  rw [acrobotInertia_det]
  have hm := P.hm; have hl := P.hl
  have hd : 0 < 2 - angleCos q.2 ^ 2 := by linarith [one_le_two_sub_cos_sq q.2]
  positivity

theorem acrobotInertia_posDef (P : Acrobot) (q : AcrobotAngles) :
    (acrobotInertia P q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (acrobotInertia_isSymm P q) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (acrobotInertia P q).mulVec x =
      P.m * P.l ^ 2 * ((2 - angleCos q.2 ^ 2) * x 0 ^ 2 +
        ((1 + angleCos q.2) * x 0 + x 1) ^ 2) := by
    simp only [star_trivial, acrobotInertia_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hm := P.hm; have hl := P.hl
  have hd : 1 ≤ 2 - angleCos q.2 ^ 2 := one_le_two_sub_cos_sq q.2
  refine mul_pos (by positivity) ?_
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact sq_pos_of_ne_zero hx1
  · have hpos1 : 0 < (2 - angleCos q.2 ^ 2) * x 0 ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero hx0)
    linarith [sq_nonneg ((1 + angleCos q.2) * x 0 + x 1)]

theorem acrobotInertia_mul_inv (P : Acrobot) (q : AcrobotAngles) :
    acrobotInertia P q * acrobotInertiaInv P q = 1 := by
  have hm := P.hm.ne'; have hl := P.hl.ne'
  have hd : 2 - angleCos q.2 ^ 2 ≠ 0 := by linarith [one_le_two_sub_cos_sq q.2]
  rw [acrobotInertia_apply, acrobotInertiaInv_apply, Matrix.mul_smul]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  revert i j
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> · field_simp [hm, hl, hd]; ring

theorem acrobotInertia_inv_mul (P : Acrobot) (q : AcrobotAngles) :
    acrobotInertiaInv P q * acrobotInertia P q = 1 := by
  have hm := P.hm.ne'; have hl := P.hl.ne'
  have hd : 2 - angleCos q.2 ^ 2 ≠ 0 := by linarith [one_le_two_sub_cos_sq q.2]
  rw [acrobotInertia_apply, acrobotInertiaInv_apply, Matrix.smul_mul]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  revert i j
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> · field_simp [hm, hl, hd]; ring

theorem acrobotInertiaInv_eq_inv (P : Acrobot) (q : AcrobotAngles) :
    (acrobotInertia P q)⁻¹ = acrobotInertiaInv P q := by
  have hunit : IsUnit (acrobotInertia P q).det :=
    isUnit_iff_ne_zero.mpr (acrobotInertia_det_pos P q).ne'
  calc
    (acrobotInertia P q)⁻¹ =
        (acrobotInertia P q)⁻¹ * (acrobotInertia P q * acrobotInertiaInv P q) := by
      rw [acrobotInertia_mul_inv, mul_one]
    _ = ((acrobotInertia P q)⁻¹ * acrobotInertia P q) * acrobotInertiaInv P q := by
      rw [Matrix.mul_assoc]
    _ = acrobotInertiaInv P q := by rw [Matrix.nonsing_inv_mul _ hunit, one_mul]

/-- Acrobot potential energy $V(q) = -m g l (2 \cos q_u + \cos(q_u + q_a))$
(`eqn:acrobot-potential`). -/
noncomputable def acrobotPotential (P : Acrobot) (q : AcrobotAngles) : ℝ :=
  -P.m * P.g * P.l * (2 * angleCos q.1 + angleCos (q.1 + q.2))

theorem acrobotPotential_def :
    acrobotPotential = fun P q ↦
      -P.m * P.g * P.l * (2 * angleCos q.1 + angleCos (q.1 + q.2)) := by
  rfl

@[simp]
theorem acrobotPotential_apply (P : Acrobot) (q : AcrobotAngles) :
    acrobotPotential P q = -P.m * P.g * P.l * (2 * angleCos q.1 + angleCos (q.1 + q.2)) := by
  rfl

/-- Acrobot input matrix $B = [0; 1]$ (`eqn:acrobot-B`). -/
def acrobotB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

theorem acrobotB_def : acrobotB = Matrix.of ![![0], ![1]] := by rfl

theorem acrobotB_rank : acrobotB.rank = 1 := by
  have hle : acrobotB.rank ≤ 1 := by simpa using acrobotB.rank_le_card_width
  have hGram : acrobotBᵀ * acrobotB = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [acrobotB_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hge : 1 ≤ acrobotB.rank := by
    have h := Matrix.rank_mul_le_right acrobotBᵀ acrobotB
    simpa [hGram] using h
  exact le_antisymm hle hge

/-- Canonical embedding of an `Acrobot` as a simply actuated `MechanicalLagrangian` on
$\mathbb{S}^1 \times \mathbb{S}^1$. -/
noncomputable def Acrobot.toMechanicalLagrangian (P : Acrobot) :
    MechanicalLagrangian 2 1 (fun _ : Fin 2 ↦ true) where
  D q := acrobotInertia P (q 0, q 1)
  P q := acrobotPotential P (q 0, q 1)
  B := acrobotB
  hk := by decide
  hD_smooth := by
    refine contDiff_matrix_iff_entries.mpr fun i j ↦ ?_
    have hq1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    fin_cases i <;> fin_cases j
    · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ P.m * P.l ^ 2 * (3 + 2 * Real.cos (x 1)))
      exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul hq1.cos))
    · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ P.m * P.l ^ 2 * (1 + Real.cos (x 1)))
      exact contDiff_const.mul (contDiff_const.add hq1.cos)
    · change ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ P.m * P.l ^ 2 * (1 + Real.cos (x 1)))
      exact contDiff_const.mul (contDiff_const.add hq1.cos)
    · change ContDiff ℝ ∞ (fun _ : Fin 2 → ℝ ↦ P.m * P.l ^ 2)
      exact contDiff_const
  hD_posDef q := acrobotInertia_posDef P (q 0, q 1)
  hP_smooth := by
    have hq0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have hq1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    have hfun : ((fun q : ConfigSpace (fun _ : Fin 2 ↦ true) ↦ acrobotPotential P (q 0, q 1)) ∘
        configCover (fun _ : Fin 2 ↦ true)) =
        fun x : Fin 2 → ℝ ↦ -P.m * P.g * P.l * (2 * Real.cos (x 0) + Real.cos (x 0 + x 1)) := by
      funext x
      change acrobotPotential P ((x 0 : AddCircle (2 * Real.pi)),
        (x 1 : AddCircle (2 * Real.pi))) = _
      rw [acrobotPotential_apply, ← AddCircle.coe_add (2 * Real.pi) (x 0) (x 1),
        angleCos_coe, angleCos_coe]
    rw [hfun]
    exact contDiff_const.mul ((contDiff_const.mul hq0.cos).add (hq0.add hq1).cos)
  hB_rank := acrobotB_rank

@[simp]
theorem Acrobot.toMechanicalLagrangian_D (P : Acrobot)
    (q : ConfigSpace (fun _ : Fin 2 ↦ true)) :
    P.toMechanicalLagrangian.D q = acrobotInertia P (q 0, q 1) := by rfl

@[simp]
theorem Acrobot.toMechanicalLagrangian_P (P : Acrobot)
    (q : ConfigSpace (fun _ : Fin 2 ↦ true)) :
    P.toMechanicalLagrangian.P q = acrobotPotential P (q 0, q 1) := by rfl

@[simp]
theorem Acrobot.toMechanicalLagrangian_B (P : Acrobot) :
    P.toMechanicalLagrangian.B = acrobotB := by rfl

/-- Acrobot Hamiltonian $\mathcal{H}(q, p) = \frac{1}{2} p^{\mathsf{T}} M^{-1}(q) p + V(q)$
(`eqn:acrobot-hamiltonian`). -/
noncomputable def acrobotHamiltonian (P : Acrobot) (q : AcrobotAngles) (p : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct p ((acrobotInertiaInv P q).mulVec p) + acrobotPotential P q

theorem acrobotHamiltonian_def :
    acrobotHamiltonian = fun P q p ↦
      (1 / 2 : ℝ) * dotProduct p ((acrobotInertiaInv P q).mulVec p) +
        acrobotPotential P q := by
  rfl

@[simp]
theorem acrobotHamiltonian_apply (P : Acrobot) (q : AcrobotAngles) (p : Fin 2 → ℝ) :
    acrobotHamiltonian P q p =
      (1 / 2 : ℝ) * dotProduct p ((acrobotInertiaInv P q).mulVec p) +
        acrobotPotential P q := by
  rfl

theorem acrobotHamiltonian_eq_mechHamiltonian (P : Acrobot)
    (q : ConfigSpace (fun _ : Fin 2 ↦ true)) (p : Fin 2 → ℝ) :
    mechHamiltonian P.toMechanicalLagrangian q p = acrobotHamiltonian P (q 0, q 1) p := by
  rw [mechHamiltonian_apply, Acrobot.toMechanicalLagrangian_D, Acrobot.toMechanicalLagrangian_P,
    acrobotInertiaInv_eq_inv, acrobotHamiltonian_apply]

/-- Derivative $\partial M^{-1}(q) / \partial q_a$ of the inverse acrobot inertia matrix. -/
noncomputable def acrobotDqaInertiaInv (P : Acrobot) (q_a : AddCircle (2 * Real.pi)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (angleSin q_a / (P.m * P.l ^ 2 * (2 - angleCos q_a ^ 2) ^ 2)) •
    Matrix.of ![![-2 * angleCos q_a, angleCos q_a ^ 2 + 2 * angleCos q_a + 2],
                ![angleCos q_a ^ 2 + 2 * angleCos q_a + 2,
                  -2 * (angleCos q_a ^ 2 + 3 * angleCos q_a + 2)]]

theorem acrobotDqaInertiaInv_def :
    acrobotDqaInertiaInv = fun P q_a ↦
      (angleSin q_a / (P.m * P.l ^ 2 * (2 - angleCos q_a ^ 2) ^ 2)) •
        Matrix.of ![![-2 * angleCos q_a, angleCos q_a ^ 2 + 2 * angleCos q_a + 2],
                    ![angleCos q_a ^ 2 + 2 * angleCos q_a + 2,
                      -2 * (angleCos q_a ^ 2 + 3 * angleCos q_a + 2)]] := by
  rfl

@[simp]
theorem acrobotDqaInertiaInv_apply (P : Acrobot) (q_a : AddCircle (2 * Real.pi)) :
    acrobotDqaInertiaInv P q_a =
      (angleSin q_a / (P.m * P.l ^ 2 * (2 - angleCos q_a ^ 2) ^ 2)) •
        Matrix.of ![![-2 * angleCos q_a, angleCos q_a ^ 2 + 2 * angleCos q_a + 2],
                    ![angleCos q_a ^ 2 + 2 * angleCos q_a + 2,
                      -2 * (angleCos q_a ^ 2 + 3 * angleCos q_a + 2)]] := by
  rfl

/-- Exact $q_a$-derivative of the quadratic kinetic energy term $p^{\mathsf{T}} M^{-1}(q) p$. -/
theorem hasDerivAt_dotProduct_acrobotInertiaInv (P : Acrobot)
    (q_u : AddCircle (2 * Real.pi)) (q_a : ℝ) (p : Fin 2 → ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        dotProduct p ((acrobotInertiaInv P (q_u, (x : AddCircle (2 * Real.pi)))).mulVec p))
      (dotProduct p ((acrobotDqaInertiaInv P (q_a : AddCircle (2 * Real.pi))).mulVec p)) q_a := by
  have hfun :
      (fun x : ℝ ↦
        dotProduct p ((acrobotInertiaInv P (q_u, (x : AddCircle (2 * Real.pi)))).mulVec p)) =
      fun x : ℝ ↦
        (p 0 ^ 2 - 2 * (1 + Real.cos x) * p 0 * p 1 + (3 + 2 * Real.cos x) * p 1 ^ 2) /
          (P.m * P.l ^ 2 * (2 - Real.cos x ^ 2)) := by
    ext x
    rw [acrobotInertiaInv_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, angleCos_coe]
    ring
  rw [hfun]
  have hc : HasDerivAt Real.cos (-Real.sin q_a) q_a := Real.hasDerivAt_cos q_a
  have hnum : HasDerivAt
      (fun x : ℝ ↦ p 0 ^ 2 - 2 * (1 + Real.cos x) * p 0 * p 1 + (3 + 2 * Real.cos x) * p 1 ^ 2)
      (2 * Real.sin q_a * p 0 * p 1 - 2 * Real.sin q_a * p 1 ^ 2) q_a := by
    have h1 := (((hasDerivAt_const q_a (1 : ℝ)).add hc).const_mul (2 : ℝ)).mul_const
      (p 0) |>.mul_const (p 1)
    have h2 := ((hasDerivAt_const q_a (3 : ℝ)).add (hc.const_mul (2 : ℝ))).mul_const (p 1 ^ 2)
    convert ((hasDerivAt_const q_a (p 0 ^ 2)).sub h1).add h2 using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ P.m * P.l ^ 2 * (2 - Real.cos x ^ 2))
      (P.m * P.l ^ 2 * (2 * Real.cos q_a * Real.sin q_a)) q_a := by
    convert ((hasDerivAt_const q_a (2 : ℝ)).sub (hc.pow 2)).const_mul (P.m * P.l ^ 2) using 1
    ring
  have hm := P.hm; have hl := P.hl
  have hd_pos : 0 < 2 - Real.cos q_a ^ 2 := by linarith [Real.cos_sq_le_one q_a]
  have hd : 2 - Real.cos q_a ^ 2 ≠ 0 := hd_pos.ne'
  convert hnum.div hden (by positivity) using 1
  rw [acrobotDqaInertiaInv_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, angleCos_coe, angleSin_coe]
  field_simp [hm.ne', hl.ne', hd]
  ring

/-- Lifted full acrobot Hamiltonian vector field $(\dot{q}, \dot{p})$ (`eq:acrobot:model`). -/
noncomputable def acrobotFullField (P : Acrobot) (τ : ℝ) (q : ℝ × ℝ)
    (p : Fin 2 → ℝ) : (ℝ × ℝ) × (Fin 2 → ℝ) :=
  let q_cfg : AcrobotAngles := ((q.1 : AddCircle (2 * Real.pi)), (q.2 : AddCircle (2 * Real.pi)))
  let qdot := (acrobotInertiaInv P q_cfg).mulVec p
  ((qdot 0, qdot 1),
    ![-P.m * P.g * P.l * (2 * Real.sin q.1 + Real.sin (q.1 + q.2)),
      -(1 / 2 : ℝ) * dotProduct p ((acrobotDqaInertiaInv P q_cfg.2).mulVec p) -
        P.m * P.g * P.l * Real.sin (q.1 + q.2) + τ])

theorem acrobotFullField_def :
    acrobotFullField = fun P τ q p ↦
      let q_cfg : AcrobotAngles :=
        ((q.1 : AddCircle (2 * Real.pi)), (q.2 : AddCircle (2 * Real.pi)))
      let qdot := (acrobotInertiaInv P q_cfg).mulVec p
      ((qdot 0, qdot 1),
        ![-P.m * P.g * P.l * (2 * Real.sin q.1 + Real.sin (q.1 + q.2)),
          -(1 / 2 : ℝ) * dotProduct p ((acrobotDqaInertiaInv P q_cfg.2).mulVec p) -
            P.m * P.g * P.l * Real.sin (q.1 + q.2) + τ]) := by
  rfl

@[simp]
theorem acrobotFullField_apply (P : Acrobot) (τ : ℝ) (q : ℝ × ℝ) (p : Fin 2 → ℝ) :
    acrobotFullField P τ q p =
      (let q_cfg : AcrobotAngles :=
        ((q.1 : AddCircle (2 * Real.pi)), (q.2 : AddCircle (2 * Real.pi)))
      let qdot := (acrobotInertiaInv P q_cfg).mulVec p
      ((qdot 0, qdot 1),
        ![-P.m * P.g * P.l * (2 * Real.sin q.1 + Real.sin (q.1 + q.2)),
          -(1 / 2 : ℝ) * dotProduct p ((acrobotDqaInertiaInv P q_cfg.2).mulVec p) -
            P.m * P.g * P.l * Real.sin (q.1 + q.2) + τ])) := by
  rfl

/-! ### 5. Section 4.2 Switching Supervisors -/

/-- Control mode selected by the Section 4.2 energy-regulation supervisors. -/
inductive SupervisorMode where
  /-- Enable the energy-injection VNHC ($I > 0$). -/
  | inject
  /-- Enable the energy-dissipation VNHC ($-I < 0$). -/
  | dissipate
  /-- Fully extend the leg ($q_a = 0$). -/
  | extend
  deriving DecidableEq, Repr

/-- Rotation-regulation supervisor toggled on $q_u = 0$ (Section 4.2). -/
noncomputable def rotationSupervisor (pDes δ p_u : ℝ) : SupervisorMode :=
  if |p_u| < (1 - δ) * pDes then .inject
  else if (1 + δ) * pDes < |p_u| then .dissipate
  else .extend

theorem rotationSupervisor_def :
    rotationSupervisor = fun pDes δ p_u ↦
      if |p_u| < (1 - δ) * pDes then .inject
      else if (1 + δ) * pDes < |p_u| then .dissipate
      else .extend := by
  rfl

@[simp]
theorem rotationSupervisor_apply (pDes δ p_u : ℝ) :
    rotationSupervisor pDes δ p_u =
      if |p_u| < (1 - δ) * pDes then .inject
      else if (1 + δ) * pDes < |p_u| then .dissipate
      else .extend := by
  rfl

theorem rotationSupervisor_eq_extend_iff {pDes δ p_u : ℝ} :
    rotationSupervisor pDes δ p_u = .extend ↔
      (1 - δ) * pDes ≤ |p_u| ∧ |p_u| ≤ (1 + δ) * pDes := by
  rw [rotationSupervisor_apply]
  split_ifs with h1 h2
  · exact ⟨(fun h ↦ by cases h), fun ⟨hle, _⟩ ↦ (not_le_of_gt h1 hle).elim⟩
  · exact ⟨(fun h ↦ by cases h), fun ⟨_, hle⟩ ↦ (not_le_of_gt h2 hle).elim⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, not_lt.mp h2⟩, fun _ ↦ rfl⟩

/-- Oscillation-regulation supervisor toggled on $p_u = 0$ or $|q_u| = \pi$ (Section 4.2). -/
noncomputable def oscillationSupervisor (qDes δ q_u : ℝ) : SupervisorMode :=
  if |q_u| < (1 - δ) * qDes then .inject
  else if (1 + δ) * qDes < |q_u| then .dissipate
  else .extend

theorem oscillationSupervisor_def :
    oscillationSupervisor = fun qDes δ q_u ↦
      if |q_u| < (1 - δ) * qDes then .inject
      else if (1 + δ) * qDes < |q_u| then .dissipate
      else .extend := by
  rfl

@[simp]
theorem oscillationSupervisor_apply (qDes δ q_u : ℝ) :
    oscillationSupervisor qDes δ q_u =
      if |q_u| < (1 - δ) * qDes then .inject
      else if (1 + δ) * qDes < |q_u| then .dissipate
      else .extend := by
  rfl

theorem oscillationSupervisor_eq_extend_iff {qDes δ q_u : ℝ} :
    oscillationSupervisor qDes δ q_u = .extend ↔
      (1 - δ) * qDes ≤ |q_u| ∧ |q_u| ≤ (1 + δ) * qDes := by
  rw [oscillationSupervisor_apply]
  split_ifs with h1 h2
  · exact ⟨(fun h ↦ by cases h), fun ⟨hle, _⟩ ↦ (not_le_of_gt h1 hle).elim⟩
  · exact ⟨(fun h ↦ by cases h), fun ⟨_, hle⟩ ↦ (not_le_of_gt h2 hle).elim⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, not_lt.mp h2⟩, fun _ ↦ rfl⟩

/-- When $0 < q_{\mathrm{des}}$, $0 \le \delta$, and $\delta < \pi / q_{\mathrm{des}} - 1$,
triggering the oscillation supervisor at $|q_u| = \pi$ selects `.dissipate`. -/
theorem oscillationSupervisor_at_pi {qDes δ : ℝ} (hq_pos : 0 < qDes) (hδ_nonneg : 0 ≤ δ)
    (hδ_lt : δ < Real.pi / qDes - 1) : oscillationSupervisor qDes δ Real.pi = .dissipate := by
  have h1 : (1 + δ) * qDes < Real.pi := (lt_div_iff₀ hq_pos).mp (by linarith)
  have h2 : (1 - δ) * qDes ≤ (1 + δ) * qDes := by nlinarith
  rw [oscillationSupervisor_apply, abs_of_pos Real.pi_pos]
  rw [ite_eq_right_iff.mpr (fun hlt ↦ False.elim (by linarith)), ite_eq_left_iff.mpr]
  intro hnot
  exact absurd h1 hnot

end Papers.arxiv_2410_08653
