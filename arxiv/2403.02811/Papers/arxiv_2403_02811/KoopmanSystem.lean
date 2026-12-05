module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v1, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.HilbertStein
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Koopman Operator System Identification and Nyström Subspace Projection in RKHS

Formalizes Sections 2, 3.1–3.3, 5.1, and Appendix A (`document.tex`)
of Caldarelli, Chatalic, Colomé, Molinari, Ocampo-Martinez, Torras, and Rosasco, *Linear quadratic
control of nonlinear systems with Koopman operator learning and the Nyström method*
(`arXiv:2403.02811`), on arbitrary complete real Hilbert spaces `H₁` and `U`.

## Main declarations

- `controlledTrajectory`, `controlAffineStep`,
  `koopmanCtrlOp`: controlled nonlinear discrete-time dynamics,
  control-affine systems, and the Koopman operator with inputs and control.
- `featureMap`, `compoundFeatureMap`: canonical RKHS feature map
  `ψ x = RKHS.kerFun H₁ x 1` and compound lifting `ϕ (x, u) = (ψ x, u) ∈ WithLp 2 (H₁ × U)`.
- `stateInputSampleOp`, `ctrlInputSampleOp`,
  `compoundSampleOp`, `stateOutputSampleOp`, and their
  adjoint formulas.
- `empiricalRisk`, `empiricalRisk_eq_tsum_hilbertBasis`,
  `empiricalRisk_eq_sq_hilbertSchmidtNorm`: empirical risk and its Appendix A
  orthonormal-basis / Hilbert–Schmidt identity.
- `isUnit_comp_adjoint_add_smul`, `isUnit_adjoint_comp_add_smul`,
  `tikhonovObjective`, `koopmanTransitionOp`,
  `koopmanTransitionOp_eq_right`, `isMinOn_tikhonovObjective`,
  `eq_koopmanTransitionOp_of_tikhonovObjective_le`:
  Tikhonov regression closed form, Woodbury push-through identity, and unique global optimality
  over `ContinuousLinearMap.IsHilbertSchmidt`.
- `koopmanStateOp`, `koopmanCtrlOpB`,
  `koopmanTransitionOp_apply_pair`, `koopmanTrajectory`: affine decomposition and lifted
  trajectories.
- `inLandmarkSubmodule`, `outLandmarkSubmodule`, `inStateProj`, `outStateProj`, `inCompoundProj`,
  `nystromTransitionOp`, `nystromTransitionOp_eq_right`,
  `nystromStateOp`, `nystromCtrlOpB`, `nystromTrajectory`: Nyström landmark subspaces,
  orthogonal projections,
  regularized Nyström transition operator, and projected trajectories.
- `IsBoundedKernel`, `isBoundedKernel_iff`, `norm_featureMap_le`, `opNorm_stateInputSampleOp_le`,
  `opNorm_stateOutputSampleOp_le`: feature map and sampling operator
  bounds under bounded kernel.

## Source correspondence

* : `Papers.arxiv_2403_02811.KoopmanSystem.controlledTrajectory`.
* : `Papers.arxiv_2403_02811.KoopmanSystem.koopmanCtrlOp`.
* : `Papers.arxiv_2403_02811.KoopmanSystem.compoundFeatureMap`.
* , , , :
  `Papers.arxiv_2403_02811.KoopmanSystem.stateInputSampleOp`, `ctrlInputSampleOp`,
  `compoundSampleOp`, `stateOutputSampleOp`.
* , :
  `Papers.arxiv_2403_02811.KoopmanSystem.empiricalRisk`,
  `empiricalRisk_eq_tsum_hilbertBasis`, `empiricalRisk_eq_sq_hilbertSchmidtNorm`.
* , , :
  `Papers.arxiv_2403_02811.KoopmanSystem.tikhonovObjective`, `koopmanTransitionOp`,
  `koopmanTransitionOp_eq_right`, `isMinOn_tikhonovObjective`.
* , , ,
  , :
  `Papers.arxiv_2403_02811.KoopmanSystem.koopmanStateOp`, `koopmanCtrlOpB`,
  `koopmanTrajectory`, `koopmanTrajectory_succ_eq_affine`.
* , ,
  :
  `Papers.arxiv_2403_02811.KoopmanSystem.nystromTransitionOp`,
  `nystromTransitionOp_eq_right`, `nystromTrajectory`.
* : `Papers.arxiv_2403_02811.KoopmanSystem.norm_featureMap_le`,
  `opNorm_stateInputSampleOp_le`, `opNorm_stateOutputSampleOp_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_02811.KoopmanSystem

open ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Controlled Discrete-Time Dynamics and Koopman Operator -/

section Dynamics

/-- Discrete-time controlled nonlinear trajectory `x_{t+1} = f(x_t, u_t)` starting from `x₀`
under control sequence `u`. -/
def controlledTrajectory {X U : Type*} (f : X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | t + 1 => f (controlledTrajectory f x₀ u t) (u t)

theorem controlledTrajectory_def {X U : Type*} (f : X → U → X) (x₀ : X) (u : ℕ → U) :
    controlledTrajectory f x₀ u = fun
      | 0 => x₀
      | t + 1 => f (controlledTrajectory f x₀ u t) (u t) := by
  ext t
  cases t <;> rw [controlledTrajectory]

@[simp, grind =]
theorem controlledTrajectory_zero {X U : Type*} (f : X → U → X) (x₀ : X) (u : ℕ → U) :
    controlledTrajectory f x₀ u 0 = x₀ := by
  rw [controlledTrajectory]

@[simp, grind =]
theorem controlledTrajectory_succ {X U : Type*} (f : X → U → X) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    controlledTrajectory f x₀ u (t + 1) = f (controlledTrajectory f x₀ u t) (u t) := by
  rw [controlledTrajectory]

/-- Control-affine one-step transition map `f(x, u) = g(x) + B_ctrl u`. -/
def controlAffineStep {X U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (g : X → X) (B_ctrl : U →ₗ[ℝ] X) (x : X) (u : U) : X :=
  g x + B_ctrl u

theorem controlAffineStep_def {X U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (g : X → X) (B_ctrl : U →ₗ[ℝ] X) :
    controlAffineStep g B_ctrl = fun x u ↦ g x + B_ctrl u := by
  ext x u
  rw [controlAffineStep]

@[simp, grind =]
theorem controlAffineStep_apply {X U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (g : X → X) (B_ctrl : U →ₗ[ℝ] X) (x : X) (u : U) :
    controlAffineStep g B_ctrl x u = g x + B_ctrl u := by
  rw [controlAffineStep]

/-- Trajectory step for a control-affine system `x_{t+1} = g(x_t) + B_ctrl u_t`. -/
theorem controlledTrajectory_controlAffineStep_succ {X U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (g : X → X) (B_ctrl : U →ₗ[ℝ] X) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    controlledTrajectory (controlAffineStep g B_ctrl) x₀ u (t + 1) =
      g (controlledTrajectory (controlAffineStep g B_ctrl) x₀ u t) + B_ctrl (u t) := by
  rw [controlledTrajectory_succ, controlAffineStep_apply]

/-- Koopman operator with inputs and control `(𝒦 ξ)(w) = ξ(Φ(w))` acting linearly on scalar
observables `ξ : X × U → ℝ` along an augmented state-input transition `Φ : X × U → X × U`. -/
def koopmanCtrlOp {X U : Type*} (Φ : X × U → X × U) : (X × U → ℝ) →ₗ[ℝ] (X × U → ℝ) where
  toFun ξ w := ξ (Φ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem koopmanCtrlOp_def {X U : Type*} (Φ : X × U → X × U) :
    (koopmanCtrlOp Φ : (X × U → ℝ) → (X × U → ℝ)) = fun ξ w ↦ ξ (Φ w) := by
  ext ξ w
  rw [koopmanCtrlOp]
  rfl

@[simp, grind =]
theorem koopmanCtrlOp_apply {X U : Type*} (Φ : X × U → X × U) (ξ : X × U → ℝ) (w : X × U) :
    koopmanCtrlOp Φ ξ w = ξ (Φ w) := by
  rw [koopmanCtrlOp]
  rfl

/-- Along any augmented trajectory `w_{t+1} = Φ(w_t)`, `(𝒦 ξ)(w_t) = ξ(w_{t+1})`. -/
theorem koopmanCtrlOp_apply_trajectory {X U : Type*} (Φ : X × U → X × U) (ξ : X × U → ℝ)
    {w : ℕ → X × U} (hw : ∀ t : ℕ, w (t + 1) = Φ (w t)) (t : ℕ) :
    koopmanCtrlOp Φ ξ (w t) = ξ (w (t + 1)) := by
  rw [koopmanCtrlOp_apply, hw t]

/-- Restriction of `koopmanCtrlOp Φ` to a `𝒦`-invariant linear space `𝒜` of observables. -/
def koopmanCtrlOp_restrict {X U : Type*} (Φ : X × U → X × U)
    (𝒜 : Submodule ℝ (X × U → ℝ)) (h𝒜 : ∀ ξ ∈ 𝒜, koopmanCtrlOp Φ ξ ∈ 𝒜) : 𝒜 →ₗ[ℝ] 𝒜 :=
  (koopmanCtrlOp Φ).restrict h𝒜

@[simp, grind =]
theorem koopmanCtrlOp_restrict_apply {X U : Type*} (Φ : X × U → X × U)
    (𝒜 : Submodule ℝ (X × U → ℝ)) (h𝒜 : ∀ ξ ∈ 𝒜, koopmanCtrlOp Φ ξ ∈ 𝒜) (ξ : 𝒜) :
    (koopmanCtrlOp_restrict Φ 𝒜 h𝒜 ξ : X × U → ℝ) = koopmanCtrlOp Φ ξ := by
  rw [koopmanCtrlOp_restrict]
  rfl

end Dynamics

/-! ### Canonical RKHS Feature Map and Compound Lifting -/

section FeatureMap

variable (H₁ : Type*) {X U : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

/-- Canonical RKHS feature map `ψ(x) = k(x, ·) = RKHS.kerFun H₁ x 1`. -/
def featureMap (x : X) : H₁ :=
  RKHS.kerFun H₁ x (1 : ℝ)

theorem featureMap_def :
    featureMap H₁ = fun x : X ↦ RKHS.kerFun H₁ x (1 : ℝ) := by
  ext x
  rw [featureMap]

@[simp, grind =]
theorem featureMap_apply (x y : X) :
    featureMap H₁ y x = RKHS.kernel H₁ x y (1 : ℝ) := by
  rw [featureMap]
  exact RKHS.kerFun_apply H₁ y (1 : ℝ) x

variable {H₁} in
/-- Reproducing property `⟪f, ψ(x)⟫ = f(x)`. -/
@[simp, grind =]
theorem inner_featureMap (f : H₁) (x : X) :
    ⟪f, featureMap H₁ x⟫_ℝ = f x := by
  rw [featureMap]
  simp

variable {H₁} in
/-- Reproducing property `⟪ψ(x), f⟫ = f(x)`. -/
@[simp, grind =]
theorem featureMap_inner (x : X) (f : H₁) :
    ⟪featureMap H₁ x, f⟫_ℝ = f x := by
  rw [featureMap]
  simp

/-- Inner product of two feature vectors `⟪ψ(x), ψ(y)⟫ = k(y, x)`. -/
theorem inner_featureMap_featureMap (x y : X) :
    ⟪featureMap H₁ x, featureMap H₁ y⟫_ℝ = RKHS.kernel H₁ y x (1 : ℝ) := by
  rw [inner_featureMap, featureMap_apply]

/-- Squared Hilbert norm of a feature vector `‖ψ(x)‖² = k(x, x)`. -/
theorem norm_featureMap_sq (x : X) :
    ‖featureMap H₁ x‖ ^ 2 = RKHS.kernel H₁ x x (1 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_featureMap_featureMap]

/-- Compound state-input feature map `ϕ(x, u) = (ψ(x), u) ∈ WithLp 2 (H₁ × U)`. -/
def compoundFeatureMap (w : X × U) : WithLp 2 (H₁ × U) :=
  WithLp.toLp 2 (featureMap H₁ w.1, w.2)

theorem compoundFeatureMap_def :
    compoundFeatureMap H₁ (U := U) = fun w ↦ WithLp.toLp 2 (featureMap H₁ w.1, w.2) := by
  ext w : 1
  rw [compoundFeatureMap]

@[simp, grind =]
theorem compoundFeatureMap_apply (w : X × U) :
    compoundFeatureMap H₁ w = WithLp.toLp 2 (featureMap H₁ w.1, w.2) := by
  rw [compoundFeatureMap]

/-- Inner product in the compound space `WithLp 2 (H₁ × U)` against `ϕ(x, u)`. -/
theorem inner_compoundFeatureMap [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (v : WithLp 2 (H₁ × U)) (w : X × U) :
    ⟪v, compoundFeatureMap H₁ w⟫_ℝ = (WithLp.ofLp v).1 w.1 + ⟪(WithLp.ofLp v).2, w.2⟫_ℝ := by
  rw [compoundFeatureMap_apply, WithLp.prod_inner_apply]
  simp

end FeatureMap

/-! ### Sampling Operators and Explicit Adjoints -/

section SamplingOperators

variable (H₁ : Type*) {X U : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

omit [CompleteSpace H₁] in
/-- State input sampling operator `(S_x l)_i = n^{-1/2} l(x_i)`. -/
def stateInputSampleOp (xIn : Fin n → X) : H₁ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ •
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i : Fin n ↦ RKHS.eval H₁ (xIn i))

omit [CompleteSpace H₁] in
theorem stateInputSampleOp_def (xIn : Fin n → X) :
    stateInputSampleOp H₁ xIn =
      (Real.sqrt n)⁻¹ •
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun i : Fin n ↦ RKHS.eval H₁ (xIn i)) := by
  rw [stateInputSampleOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem stateInputSampleOp_apply (xIn : Fin n → X) (l : H₁) (i : Fin n) :
    stateInputSampleOp H₁ xIn l i = (Real.sqrt n)⁻¹ * l (xIn i) := by
  rw [stateInputSampleOp]
  simp

/-- Explicit adjoint formula `S_x^* v = ∑_i n^{-1/2} v_i ψ(x_i)`. -/
theorem stateInputSampleOp_adjoint_apply (xIn : Fin n → X) (v : EuclideanSpace ℝ (Fin n)) :
    (stateInputSampleOp H₁ xIn).adjoint v =
      ∑ i : Fin n, ((Real.sqrt n)⁻¹ * v i) • featureMap H₁ (xIn i) := by
  refine ext_inner_right ℝ fun l ↦ ?_
  rw [adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, stateInputSampleOp_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real, featureMap_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [CompleteSpace H₁] in
/-- Control input sampling operator `(S_u u)_i = n^{-1/2} ⟪u_i, u⟫`. -/
def ctrlInputSampleOp [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (uIn : Fin n → U) : U →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ •
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (uIn i))

omit [CompleteSpace H₁] in
theorem ctrlInputSampleOp_def [NormedAddCommGroup U] [InnerProductSpace ℝ U] (uIn : Fin n → U) :
    ctrlInputSampleOp uIn =
      (Real.sqrt n)⁻¹ •
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (uIn i)) := by
  rw [ctrlInputSampleOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem ctrlInputSampleOp_apply [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (uIn : Fin n → U) (u : U) (i : Fin n) :
    ctrlInputSampleOp uIn u i = (Real.sqrt n)⁻¹ * ⟪uIn i, u⟫_ℝ := by
  rw [ctrlInputSampleOp]
  simp

omit [CompleteSpace H₁] in
/-- Explicit adjoint formula `S_u^* v = ∑_i n^{-1/2} v_i u_i`. -/
theorem ctrlInputSampleOp_adjoint_apply [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (uIn : Fin n → U) (v : EuclideanSpace ℝ (Fin n)) :
    (ctrlInputSampleOp uIn).adjoint v =
      ∑ i : Fin n, ((Real.sqrt n)⁻¹ * v i) • uIn i := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, ctrlInputSampleOp_apply, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [CompleteSpace H₁] in
/-- Compound sampling operator `S (l, u) = S_x l + S_u u`. -/
def compoundSampleOp [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn : Fin n → X) (uIn : Fin n → U) : WithLp 2 (H₁ × U) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  stateInputSampleOp H₁ xIn ∘L WithLp.fstL 2 ℝ H₁ U +
    ctrlInputSampleOp uIn ∘L WithLp.sndL 2 ℝ H₁ U

omit [CompleteSpace H₁] in
theorem compoundSampleOp_def [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn : Fin n → X) (uIn : Fin n → U) :
    compoundSampleOp H₁ xIn uIn =
      stateInputSampleOp H₁ xIn ∘L WithLp.fstL 2 ℝ H₁ U +
        ctrlInputSampleOp uIn ∘L WithLp.sndL 2 ℝ H₁ U := by
  rw [compoundSampleOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem compoundSampleOp_apply [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn : Fin n → X) (uIn : Fin n → U) (w : WithLp 2 (H₁ × U)) :
    compoundSampleOp H₁ xIn uIn w =
      stateInputSampleOp H₁ xIn (WithLp.ofLp w).1 + ctrlInputSampleOp uIn (WithLp.ofLp w).2 := by
  rw [compoundSampleOp]
  rfl

/-- Componentwise evaluation `(S w)_i = n^{-1/2} ⟪ϕ(x_i, u_i), w⟫`. -/
theorem compoundSampleOp_apply_coord [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn : Fin n → X) (uIn : Fin n → U) (w : WithLp 2 (H₁ × U)) (i : Fin n) :
    compoundSampleOp H₁ xIn uIn w i =
      (Real.sqrt n)⁻¹ * ⟪compoundFeatureMap H₁ (xIn i, uIn i), w⟫_ℝ := by
  rw [compoundSampleOp_apply, PiLp.add_apply, stateInputSampleOp_apply, ctrlInputSampleOp_apply,
    real_inner_comm w _, inner_compoundFeatureMap H₁ w (xIn i, uIn i),
    real_inner_comm (WithLp.ofLp w).2 (uIn i)]
  ring

/-- Explicit adjoint formula `S^* v = (S_x^* v, S_u^* v)`. -/
theorem compoundSampleOp_adjoint_apply [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (xIn : Fin n → X) (uIn : Fin n → U) (v : EuclideanSpace ℝ (Fin n)) :
    (compoundSampleOp H₁ xIn uIn).adjoint v =
      WithLp.toLp 2 ((stateInputSampleOp H₁ xIn).adjoint v, (ctrlInputSampleOp uIn).adjoint v) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [adjoint_inner_left, compoundSampleOp_apply, inner_add_right,
    ← adjoint_inner_left, ← adjoint_inner_left, WithLp.prod_inner_apply]

/-- Sum representation `S^* v = ∑_i n^{-1/2} v_i ϕ(x_i, u_i)` of the compound sampling adjoint. -/
theorem compoundSampleOp_adjoint_apply_sum [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (xIn : Fin n → X) (uIn : Fin n → U) (v : EuclideanSpace ℝ (Fin n)) :
    (compoundSampleOp H₁ xIn uIn).adjoint v =
      ∑ i : Fin n, ((Real.sqrt n)⁻¹ * v i) • compoundFeatureMap H₁ (xIn i, uIn i) := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, compoundSampleOp_apply_coord, sum_inner, inner_smul_left,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

omit [CompleteSpace H₁] in
/-- State output sampling operator `(Z_x l)_i = n^{-1/2} l(x_{i+1})`. -/
def stateOutputSampleOp (xOut : Fin n → X) : H₁ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  stateInputSampleOp H₁ xOut

omit [CompleteSpace H₁] in
theorem stateOutputSampleOp_def (xOut : Fin n → X) :
    stateOutputSampleOp H₁ xOut = stateInputSampleOp H₁ xOut := by
  rw [stateOutputSampleOp]

omit [CompleteSpace H₁] in
@[simp, grind =]
theorem stateOutputSampleOp_apply (xOut : Fin n → X) (l : H₁) (i : Fin n) :
    stateOutputSampleOp H₁ xOut l i = (Real.sqrt n)⁻¹ * l (xOut i) := by
  rw [stateOutputSampleOp, stateInputSampleOp_apply]

/-- Explicit adjoint formula `Z_x^* v = ∑_i n^{-1/2} v_i ψ(x_{i+1})`. -/
theorem stateOutputSampleOp_adjoint_apply (xOut : Fin n → X) (v : EuclideanSpace ℝ (Fin n)) :
    (stateOutputSampleOp H₁ xOut).adjoint v =
      ∑ i : Fin n, ((Real.sqrt n)⁻¹ * v i) • featureMap H₁ (xOut i) := by
  rw [stateOutputSampleOp_def, stateInputSampleOp_adjoint_apply]

end SamplingOperators

/-! ### Empirical Risk and Appendix A Orthonormal-Basis Identity -/

section EmpiricalRisk

variable (H₁ : Type*) {X U : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

/-- Empirical least-squares risk `ℛ(W) = n^{-1} ∑_i ‖ψ(x_{i+1}) - W ϕ(x_i, u_i)‖²`. -/
def empiricalRisk [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn xOut : Fin n → X) (uIn : Fin n → U) (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))‖ ^ 2

theorem empiricalRisk_def [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (xIn xOut : Fin n → X) (uIn : Fin n → U) (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    empiricalRisk H₁ xIn xOut uIn W =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))‖ ^ 2 := by
  rw [empiricalRisk]

private lemma residual_inner_basis_sq_eq {ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    (b : HilbertBasis ι ℝ H₁) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) (i : Fin n) (j : ι) :
    (n : ℝ)⁻¹ *
      ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 =
      ((stateOutputSampleOp H₁ xOut -
        compoundSampleOp H₁ xIn uIn ∘L W.adjoint) (b j) i) ^ 2 := by
  have hinner :
      ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ =
        (b j) (xOut i) - ⟪compoundFeatureMap H₁ (xIn i, uIn i), W.adjoint (b j)⟫_ℝ := by
    rw [inner_sub_right, inner_featureMap, ← adjoint_inner_left, real_inner_comm]
  have hop :
      (stateOutputSampleOp H₁ xOut - compoundSampleOp H₁ xIn uIn ∘L W.adjoint) (b j) i =
        (Real.sqrt n)⁻¹ *
          ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ := by
    rw [sub_apply, PiLp.sub_apply, stateOutputSampleOp_apply, comp_apply,
      compoundSampleOp_apply_coord, hinner, mul_sub]
  rw [hop, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Appendix A orthonormal-basis expansion of the empirical risk:**
for any Hilbert basis `(b_j)` of `H₁`,
`ℛ(W) = ∑'_j ‖(Z_x - S W^*) b_j‖²`. -/
theorem empiricalRisk_eq_tsum_hilbertBasis {ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    (b : HilbertBasis ι ℝ H₁) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    empiricalRisk H₁ xIn xOut uIn W =
      ∑' j : ι, ‖(stateOutputSampleOp H₁ xOut -
        compoundSampleOp H₁ xIn uIn ∘L W.adjoint) (b j)‖ ^ 2 := by
  have hsum_i (i : Fin n) :
      Summable fun j : ι ↦
        (n : ℝ)⁻¹ *
          ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 := by
    set r := featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))
    refine Summable.mul_left (n : ℝ)⁻¹ ((b.summable_inner_mul_inner r r).congr fun j ↦ ?_)
    rw [real_inner_comm r (b j), sq]
  have hparseval (i : Fin n) :
      ‖featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))‖ ^ 2 =
        ∑' j : ι,
          ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 := by
    set r := featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))
    rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner]
    refine tsum_congr fun j ↦ ?_
    rw [real_inner_comm r (b j), sq]
  calc empiricalRisk H₁ xIn xOut uIn W
      = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑' j : ι,
          ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 := by
        simp_rw [empiricalRisk_def, hparseval]
    _ = ∑ i : Fin n, ∑' j : ι,
          (n : ℝ)⁻¹ *
            ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tsum_mul_left]
    _ = ∑' j : ι, ∑ i : Fin n,
          (n : ℝ)⁻¹ *
            ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 :=
        (Summable.tsum_finsetSum fun i _ ↦ hsum_i i).symm
    _ = ∑' j : ι, ‖(stateOutputSampleOp H₁ xOut -
          compoundSampleOp H₁ xIn uIn ∘L W.adjoint) (b j)‖ ^ 2 := by
        refine tsum_congr fun j ↦ ?_
        simp_rw [residual_inner_basis_sq_eq H₁ b xIn xOut uIn W _ j,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Hilbert–Schmidt energy of `Z_x - S W^*` is finite and equals `ENNReal.ofReal (ℛ(W))`. -/
theorem hilbertSchmidtEnergy_residual_eq_ofReal {ι : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    (b : HilbertBasis ι ℝ H₁) (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    (stateOutputSampleOp H₁ xOut -
      compoundSampleOp H₁ xIn uIn ∘L W.adjoint).hilbertSchmidtEnergy b =
      ENNReal.ofReal (empiricalRisk H₁ xIn xOut uIn W) := by
  have hsum_i (i : Fin n) :
      Summable fun j : ι ↦
        (n : ℝ)⁻¹ *
          ⟪b j, featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))⟫_ℝ ^ 2 := by
    set r := featureMap H₁ (xOut i) - W (compoundFeatureMap H₁ (xIn i, uIn i))
    refine Summable.mul_left (n : ℝ)⁻¹ ((b.summable_inner_mul_inner r r).congr fun j ↦ ?_)
    rw [real_inner_comm r (b j), sq]
  have hsum :
      Summable fun j : ι ↦
        ‖(stateOutputSampleOp H₁ xOut - compoundSampleOp H₁ xIn uIn ∘L W.adjoint) (b j)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (summable_sum (s := Finset.univ) fun i _ ↦ hsum_i i)
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, ← residual_inner_basis_sq_eq H₁ b xIn xOut uIn W _ j]
    exact le_rfl
  rw [hilbertSchmidtEnergy_def, empiricalRisk_eq_tsum_hilbertBasis H₁ b xIn xOut uIn W,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  refine tsum_congr fun j ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Appendix A Hilbert–Schmidt norm identity:**
`ℛ(W) = ‖Z_x - S W^*‖_{HS}^2`. -/
theorem empiricalRisk_eq_sq_hilbertSchmidtNorm [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U]
    (xIn xOut : Fin n → X) (uIn : Fin n → U) (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    empiricalRisk H₁ xIn xOut uIn W =
      (stateOutputSampleOp H₁ xOut -
        compoundSampleOp H₁ xIn uIn ∘L W.adjoint).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H₁
  rw [sq_hilbertSchmidtNorm _ b, hilbertSchmidtEnergy_residual_eq_ofReal H₁ b xIn xOut uIn W,
    ENNReal.toReal_ofReal (by
      rw [empiricalRisk_def]
      positivity)]

end EmpiricalRisk

/-! ### Tikhonov Regression, Closed Form, Woodbury Identity, and Global Optimality -/

section Regression

/-- Self-adjointness of `T ∘L T^*`. -/
private lemma isSelfAdjoint_comp_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) :
    IsSelfAdjoint (T ∘L T.adjoint) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

/-- Positivity `0 ≤ T ∘L T^*` for any bounded linear operator `T`. -/
theorem nonneg_comp_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) :
    0 ≤ T ∘L T.adjoint := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_comp_adjoint T, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real, comp_apply, ← adjoint_inner_right]
  exact real_inner_self_nonneg

/-- Positivity `0 ≤ T^* ∘L T` for any bounded linear operator `T`. -/
private lemma nonneg_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) :
    0 ≤ T.adjoint ∘L T := by
  simpa only [adjoint_adjoint] using nonneg_comp_adjoint T.adjoint

private lemma one_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (1 : F →L[ℝ] F) ∘L T = T := by
  ext x; rfl

private lemma comp_one_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    T ∘L (1 : E →L[ℝ] E) = T := by
  ext x; rfl

/-- Invertibility of `T ∘L T^* + γ • 1` for any bounded operator `T` and `γ > 0`. -/
theorem isUnit_comp_adjoint_add_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)) := by
  let s : ℝ := (Real.sqrt γ)⁻¹
  have h1 : IsUnit (1 + ((s • T) ∘L (s • T).adjoint)) := by
    have h1' := isUnit_one_add_comp_of_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
      (nonneg_comp_adjoint (s • T))
    simpa only [one_comp_clm] using h1'
  obtain ⟨u1, hu1⟩ := h1
  let uγ : ℝˣ := Units.mk0 γ hγ.ne'
  have heq :
      ((uγ • u1 : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) =
        T ∘L T.adjoint + γ • (1 : F →L[ℝ] F) := by
    rw [Units.val_smul, hu1]
    ext x
    have huγ : (uγ : ℝ) = γ := rfl
    simp only [Units.smul_def, huγ, smul_apply, add_apply, one_apply_eq_self,
      comp_apply, map_smul ContinuousLinearMap.adjoint, T.map_smul, smul_add, smul_smul]
    have hs : γ * (s * s) = 1 := by
      have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
      calc γ * (s * s) = (Real.sqrt γ * Real.sqrt γ) * ((Real.sqrt γ)⁻¹ * (Real.sqrt γ)⁻¹) := by
            rw [hsq]
        _ = (Real.sqrt γ * (Real.sqrt γ)⁻¹) * (Real.sqrt γ * (Real.sqrt γ)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ).ne', mul_one]
    rw [hs, one_smul, add_comm]
  rw [← heq]
  exact (uγ • u1).isUnit

/-- Invertibility of `T^* ∘L T + γ • 1` for any bounded operator `T` and `γ > 0`. -/
theorem isUnit_adjoint_comp_add_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (T.adjoint ∘L T + γ • (1 : E →L[ℝ] E)) := by
  simpa only [adjoint_adjoint] using isUnit_comp_adjoint_add_smul T.adjoint hγ

/-- General Woodbury push-through identity `(T T^* + γ I)^{-1} T = T (T^* T + γ I)^{-1}`. -/
theorem ringInverse_comp_adjoint_add_smul_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    Ring.inverse (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)) ∘L T =
      T ∘L Ring.inverse (T.adjoint ∘L T + γ • (1 : E →L[ℝ] E)) := by
  have huL := isUnit_comp_adjoint_add_smul T hγ
  have huR := isUnit_adjoint_comp_add_smul T hγ
  have hinter :
      (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)) ∘L T =
        T ∘L (T.adjoint ∘L T + γ • (1 : E →L[ℝ] E)) := by
    ext x
    simp [add_apply, comp_apply, smul_apply]
  calc Ring.inverse (T ∘L T.adjoint + γ • 1) ∘L T
      = Ring.inverse (T ∘L T.adjoint + γ • 1) ∘L
          (T ∘L ((T.adjoint ∘L T + γ • 1) ∘L Ring.inverse (T.adjoint ∘L T + γ • 1))) := by
        rw [← ContinuousLinearMap.mul_def (T.adjoint ∘L T + γ • 1),
          Ring.mul_inverse_cancel _ huR, comp_one_clm]
    _ = ((Ring.inverse (T ∘L T.adjoint + γ • 1) ∘L (T ∘L T.adjoint + γ • 1)) ∘L T) ∘L
          Ring.inverse (T.adjoint ∘L T + γ • 1) := by
        simp only [comp_assoc]
        rw [← comp_assoc (T ∘L T.adjoint + γ • 1), hinter]
        simp only [← comp_assoc]
    _ = T ∘L Ring.inverse (T.adjoint ∘L T + γ • 1) := by
        rw [← ContinuousLinearMap.mul_def (Ring.inverse _),
          Ring.inverse_mul_cancel _ huL, one_comp_clm]

/-- Self-adjointness of `Ring.inverse (T ∘L T^* + γ • 1)`. -/
theorem isSelfAdjoint_ringInverse_comp_adjoint_add_smul {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) {γ : ℝ} (hγ : 0 < γ) :
    IsSelfAdjoint (Ring.inverse (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F))) := by
  have hu := isUnit_comp_adjoint_add_smul T hγ
  have hsa : IsSelfAdjoint (T ∘L T.adjoint + γ • (1 : F →L[ℝ] F)) := by
    rw [IsSelfAdjoint, star_eq_adjoint, map_add ContinuousLinearMap.adjoint, adjoint_comp,
      adjoint_adjoint, map_smul ContinuousLinearMap.adjoint, adjoint_one]
  have hmul :
      (Ring.inverse (T ∘L T.adjoint + γ • 1)).adjoint ∘L (T ∘L T.adjoint + γ • 1) = 1 := by
    have h1 := congrArg ContinuousLinearMap.adjoint
      (show (T ∘L T.adjoint + γ • 1) ∘L Ring.inverse (T ∘L T.adjoint + γ • 1) = 1 from
        Ring.mul_inverse_cancel _ hu)
    rw [adjoint_comp, adjoint_one, ← star_eq_adjoint, ← star_eq_adjoint, hsa.star_eq] at h1
    rwa [← star_eq_adjoint]
  calc (Ring.inverse (T ∘L T.adjoint + γ • 1)).adjoint
      = ((Ring.inverse (T ∘L T.adjoint + γ • 1)).adjoint ∘L (T ∘L T.adjoint + γ • 1)) ∘L
          Ring.inverse (T ∘L T.adjoint + γ • 1) := by
        rw [comp_assoc, ← ContinuousLinearMap.mul_def (T ∘L T.adjoint + γ • 1),
          Ring.mul_inverse_cancel _ hu, comp_one_clm]
    _ = Ring.inverse (T ∘L T.adjoint + γ • 1) := by
        rw [hmul, one_comp_clm]

variable (H₁ : Type*) {X U : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Tikhonov-regularized regression objective `ℛ(W) + γ ‖W‖_{HS}^2`. -/
def tikhonovObjective (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) : ℝ :=
  empiricalRisk H₁ xIn xOut uIn W + γ * W.hilbertSchmidtNorm ^ 2

theorem tikhonovObjective_def (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (W : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
    tikhonovObjective H₁ xIn xOut uIn γ W =
      empiricalRisk H₁ xIn xOut uIn W + γ * W.hilbertSchmidtNorm ^ 2 := by
  rw [tikhonovObjective]

/-- Closed-form regularized Koopman transition operator
`G = Z_x^* (S S^* + γ I)^{-1} S`. -/
def koopmanTransitionOp (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    WithLp 2 (H₁ × U) →L[ℝ] H₁ :=
  (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
      γ • 1) ∘L
    compoundSampleOp H₁ xIn uIn

theorem koopmanTransitionOp_def (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    koopmanTransitionOp H₁ xIn xOut uIn γ =
      (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
          γ • 1) ∘L
        compoundSampleOp H₁ xIn uIn := by
  rw [koopmanTransitionOp]

/-- **Woodbury push-through identity:**
`G = Z_x^* S (S^* S + γ I)^{-1}`. -/
theorem koopmanTransitionOp_eq_right (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) :
    koopmanTransitionOp H₁ xIn xOut uIn γ =
      (stateOutputSampleOp H₁ xOut).adjoint ∘L compoundSampleOp H₁ xIn uIn ∘L
        Ring.inverse ((compoundSampleOp H₁ xIn uIn).adjoint ∘L
          compoundSampleOp H₁ xIn uIn + γ • 1) := by
  rw [koopmanTransitionOp_def,
    ringInverse_comp_adjoint_add_smul_comp (compoundSampleOp H₁ xIn uIn) hγ]

/-- The closed-form estimator `G` is Hilbert–Schmidt on arbitrary Hilbert spaces `H₁` and `U`. -/
theorem isHilbertSchmidt_koopmanTransitionOp (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    (koopmanTransitionOp H₁ xIn xOut uIn γ).IsHilbertSchmidt := by
  rw [← adjoint_adjoint (koopmanTransitionOp H₁ xIn xOut uIn γ)]
  refine IsHilbertSchmidt.adjoint ?_
  rw [koopmanTransitionOp_def, adjoint_comp, adjoint_comp]
  refine IsHilbertSchmidt.comp_left _ ?_
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H₁
  refine (isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).2 ?_
  have h0 := hilbertSchmidtEnergy_residual_eq_ofReal H₁ b xIn xOut uIn 0
  simp only [map_zero ContinuousLinearMap.adjoint, comp_zero, sub_zero] at h0
  rw [adjoint_adjoint, h0]
  exact ENNReal.ofReal_ne_top

private lemma koopmanTransitionOp_normal_eq {ι : Type*} (b : HilbertBasis ι ℝ H₁)
    (xIn xOut : Fin n → X) (uIn : Fin n → U) {γ : ℝ} (hγ : 0 < γ) (j : ι) :
    let S := compoundSampleOp H₁ xIn uIn
    let Z := stateOutputSampleOp H₁ xOut
    let G := koopmanTransitionOp H₁ xIn xOut uIn γ
    S.adjoint (Z (b j) - S (G.adjoint (b j))) = γ • G.adjoint (b j) := by
  intro S Z G
  have hu := isUnit_adjoint_comp_add_smul S hγ
  have hGadj : G.adjoint = Ring.inverse (S.adjoint ∘L S + γ • 1) ∘L S.adjoint ∘L Z := by
    have hr := koopmanTransitionOp_eq_right H₁ xIn xOut uIn hγ
    have hinv_sa : IsSelfAdjoint (Ring.inverse (S.adjoint ∘L S + γ • 1)) := by
      simpa only [adjoint_adjoint] using
        isSelfAdjoint_ringInverse_comp_adjoint_add_smul S.adjoint hγ
    dsimp only [G]
    calc (koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint
        = (Z.adjoint ∘L (S ∘L Ring.inverse (S.adjoint ∘L S + γ • 1))).adjoint := by rw [hr]
      _ = (Ring.inverse (S.adjoint ∘L S + γ • 1)).adjoint ∘L S.adjoint ∘L Z.adjoint.adjoint := by
        rw [adjoint_comp, adjoint_comp, comp_assoc]
      _ = Ring.inverse (S.adjoint ∘L S + γ • 1) ∘L S.adjoint ∘L Z := by
        rw [← star_eq_adjoint, hinv_sa.star_eq, adjoint_adjoint]
  have hmul : (S.adjoint ∘L S + γ • 1) (G.adjoint (b j)) = S.adjoint (Z (b j)) := by
    rw [hGadj, ← comp_apply (S.adjoint ∘L S + γ • 1), ← comp_assoc,
      ← ContinuousLinearMap.mul_def (S.adjoint ∘L S + γ • 1),
      Ring.mul_inverse_cancel _ hu, one_comp_clm, comp_apply]
  simp only [add_apply, comp_apply, smul_apply, one_apply_eq_self] at hmul
  rw [map_sub, sub_eq_iff_eq_add, add_comm]
  exact hmul.symm

/-- **Completing-the-square identity for the Tikhonov objective:**
for every Hilbert–Schmidt operator `W : WithLp 2 (H₁ × U) →L[ℝ] H₁`,
`𝒥_reg(W) = 𝒥_reg(G) + ‖S (W - G)^*‖_{HS}^2 + γ ‖W - G‖_{HS}^2`. -/
theorem tikhonovObjective_eq_add (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) {W : WithLp 2 (H₁ × U) →L[ℝ] H₁} (hW : W.IsHilbertSchmidt) :
    tikhonovObjective H₁ xIn xOut uIn γ W =
      tikhonovObjective H₁ xIn xOut uIn γ (koopmanTransitionOp H₁ xIn xOut uIn γ) +
        (compoundSampleOp H₁ xIn uIn ∘L
          (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint).hilbertSchmidtNorm ^ 2 +
        γ * (W - koopmanTransitionOp H₁ xIn xOut uIn γ).hilbertSchmidtNorm ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H₁
  set S := compoundSampleOp H₁ xIn uIn
  set Z := stateOutputSampleOp H₁ xOut
  set G := koopmanTransitionOp H₁ xIn xOut uIn γ
  have hG : G.IsHilbertSchmidt := isHilbertSchmidt_koopmanTransitionOp H₁ xIn xOut uIn γ
  have hWG : (W - G).IsHilbertSchmidt := hW.sub hG
  have hpoint (j : ι) :
      ‖(Z - S ∘L W.adjoint) (b j)‖ ^ 2 + γ * ‖W.adjoint (b j)‖ ^ 2 =
        (‖(Z - S ∘L G.adjoint) (b j)‖ ^ 2 + γ * ‖G.adjoint (b j)‖ ^ 2) +
          (‖(S ∘L (W - G).adjoint) (b j)‖ ^ 2 + γ * ‖(W - G).adjoint (b j)‖ ^ 2) := by
    set r := (Z - S ∘L G.adjoint) (b j)
    set g := G.adjoint (b j)
    set δ := (W - G).adjoint (b j)
    have hsplit1 : (Z - S ∘L W.adjoint) (b j) = r - S δ := by
      simp only [r, δ, sub_apply, comp_apply, map_sub ContinuousLinearMap.adjoint, map_sub]
      abel
    have hsplit2 : W.adjoint (b j) = g + δ := by
      simp only [g, δ, map_sub ContinuousLinearMap.adjoint, sub_apply, add_sub_cancel]
    have hnorm1 : ‖r - S δ‖ ^ 2 = ‖r‖ ^ 2 - 2 * ⟪r, S δ⟫_ℝ + ‖S δ‖ ^ 2 :=
      norm_sub_sq_real r (S δ)
    have hnorm2 : ‖g + δ‖ ^ 2 = ‖g‖ ^ 2 + 2 * ⟪g, δ⟫_ℝ + ‖δ‖ ^ 2 :=
      norm_add_sq_real g δ
    have hcross : ⟪r, S δ⟫_ℝ = γ * ⟪g, δ⟫_ℝ := by
      rw [← adjoint_inner_left]
      have hnorm_eq := koopmanTransitionOp_normal_eq H₁ b xIn xOut uIn hγ j
      dsimp only [S, Z, G, r, g] at hnorm_eq ⊢
      simp only [sub_apply, comp_apply] at hnorm_eq ⊢
      rw [hnorm_eq, inner_smul_left, RCLike.conj_to_real]
    have hSδ : (S ∘L (W - G).adjoint) (b j) = S δ := rfl
    rw [hsplit1, hsplit2, hnorm1, hnorm2, hcross, hSδ]
    ring
  have hsum_res (T : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
      Summable fun j : ι ↦ ‖(Z - S ∘L T.adjoint) (b j)‖ ^ 2 := by
    have he := hilbertSchmidtEnergy_residual_eq_ofReal H₁ b xIn xOut uIn T
    have hne : (Z - S ∘L T.adjoint).hilbertSchmidtEnergy b ≠ ⊤ := by
      rw [he]
      exact ENNReal.ofReal_ne_top
    rw [hilbertSchmidtEnergy_def] at hne
    have hs := ENNReal.summable_toReal hne
    refine hs.congr fun j ↦ ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  have hsum_adj (T : WithLp 2 (H₁ × U) →L[ℝ] H₁) (hT : T.IsHilbertSchmidt) :
      Summable fun j : ι ↦ ‖T.adjoint (b j)‖ ^ 2 :=
    hT.adjoint.summable_norm_sq_apply b
  have htsum_adj (T : WithLp 2 (H₁ × U) →L[ℝ] H₁) :
      T.hilbertSchmidtNorm ^ 2 = ∑' j : ι, ‖T.adjoint (b j)‖ ^ 2 := by
    rw [← hilbertSchmidtNorm_adjoint, sq_hilbertSchmidtNorm _ b, hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun j ↦ ENNReal.pow_ne_top eNorm_ne_top]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  have htsum_S :
      (S ∘L (W - G).adjoint).hilbertSchmidtNorm ^ 2 =
        ∑' j : ι, ‖(S ∘L (W - G).adjoint) (b j)‖ ^ 2 := by
    rw [sq_hilbertSchmidtNorm _ b, hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun j ↦ ENNReal.pow_ne_top eNorm_ne_top]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  have hsum_S : Summable fun j : ι ↦ ‖(S ∘L (W - G).adjoint) (b j)‖ ^ 2 :=
    (hWG.adjoint.comp_left S).summable_norm_sq_apply b
  simp only [tikhonovObjective_def, empiricalRisk_eq_tsum_hilbertBasis H₁ b xIn xOut uIn,
    htsum_adj, htsum_S, ← tsum_mul_left]
  rw [← (hsum_res W).tsum_add ((hsum_adj W hW).mul_left γ),
    ← (hsum_res G).tsum_add ((hsum_adj G hG).mul_left γ), add_assoc,
    ← hsum_S.tsum_add ((hsum_adj (W - G) hWG).mul_left γ),
    ← ((hsum_res G).add ((hsum_adj G hG).mul_left γ)).tsum_add
      (hsum_S.add ((hsum_adj (W - G) hWG).mul_left γ))]
  exact tsum_congr hpoint

/-- **Global optimality:** `G = koopmanTransitionOp`
minimizes the Tikhonov objective over all Hilbert–Schmidt operators `W : ℋ →L[ℝ] H₁`. -/
theorem isMinOn_tikhonovObjective (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (tikhonovObjective H₁ xIn xOut uIn γ)
      {W : WithLp 2 (H₁ × U) →L[ℝ] H₁ | W.IsHilbertSchmidt}
      (koopmanTransitionOp H₁ xIn xOut uIn γ) := by
  intro W hW
  rw [Set.mem_ofPred_eq] at hW
  change tikhonovObjective H₁ xIn xOut uIn γ (koopmanTransitionOp H₁ xIn xOut uIn γ) ≤
    tikhonovObjective H₁ xIn xOut uIn γ W
  rw [tikhonovObjective_eq_add H₁ xIn xOut uIn hγ hW]
  have h1 : 0 ≤ (compoundSampleOp H₁ xIn uIn ∘L
      (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint).hilbertSchmidtNorm ^ 2 := sq_nonneg _
  have h2 : 0 ≤ γ * (W - koopmanTransitionOp H₁ xIn xOut uIn γ).hilbertSchmidtNorm ^ 2 := by
    positivity
  linarith

/-- **Uniqueness of the global minimizer:** any
Hilbert–Schmidt operator `W` whose Tikhonov objective is `≤` that of `G` equals `G`. -/
theorem eq_koopmanTransitionOp_of_tikhonovObjective_le (xIn xOut : Fin n → X) (uIn : Fin n → U)
    {γ : ℝ} (hγ : 0 < γ) {W : WithLp 2 (H₁ × U) →L[ℝ] H₁} (hW : W.IsHilbertSchmidt)
    (hle : tikhonovObjective H₁ xIn xOut uIn γ W ≤
      tikhonovObjective H₁ xIn xOut uIn γ (koopmanTransitionOp H₁ xIn xOut uIn γ)) :
    W = koopmanTransitionOp H₁ xIn xOut uIn γ := by
  rw [tikhonovObjective_eq_add H₁ xIn xOut uIn hγ hW] at hle
  have h1 : 0 ≤ (compoundSampleOp H₁ xIn uIn ∘L
      (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint).hilbertSchmidtNorm ^ 2 := sq_nonneg _
  have h2 : 0 ≤ γ * (W - koopmanTransitionOp H₁ xIn xOut uIn γ).hilbertSchmidtNorm ^ 2 := by
    positivity
  have hzero : (W - koopmanTransitionOp H₁ xIn xOut uIn γ).hilbertSchmidtNorm = 0 := by
    have hmul0 : γ * (W - koopmanTransitionOp H₁ xIn xOut uIn γ).hilbertSchmidtNorm ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul0 with hγ0 | hsq0
    · exact absurd hγ0 hγ.ne'
    · exact sq_eq_zero_iff.mp hsq0
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H₁
  have hne : (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint.hilbertSchmidtEnergy b ≠ ⊤ :=
    (hW.sub (isHilbertSchmidt_koopmanTransitionOp H₁ xIn xOut uIn γ)
      ).adjoint.hilbertSchmidtEnergy_ne_top b
  have hzero2 :
      ((W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint.hilbertSchmidtEnergy b).toReal = 0 := by
    rw [← sq_hilbertSchmidtNorm, hilbertSchmidtNorm_adjoint, hzero, zero_pow two_ne_zero]
  have henergy0 : (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint.hilbertSchmidtEnergy b = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero2).resolve_right hne
  rw [hilbertSchmidtEnergy_def, tsum_eq_zero_iff] at henergy0
  have hall : ∀ j : ι, (W - koopmanTransitionOp H₁ xIn xOut uIn γ).adjoint (b j) = 0 := by
    intro j
    have hj := henergy0 j
    rwa [pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at hj
  have hsub0 : W - koopmanTransitionOp H₁ xIn xOut uIn γ = 0 := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [zero_apply]
    refine b.repr.injective ?_
    ext j
    rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply, ← adjoint_inner_left,
      hall j, inner_zero_left]
  exact sub_eq_zero.mp hsub0

end Regression

/-! ### Affine Decomposition and Lifted Trajectories -/

section AffineSystem

variable (H₁ : Type*) {X U : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- State transition operator `A = Z_x^* (S S^* + γ I)^{-1} S_x : H₁ →L[ℝ] H₁`. -/
def koopmanStateOp (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) : H₁ →L[ℝ] H₁ :=
  (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
      γ • 1) ∘L
    stateInputSampleOp H₁ xIn

theorem koopmanStateOp_def (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    koopmanStateOp H₁ xIn xOut uIn γ =
      (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
          γ • 1) ∘L
        stateInputSampleOp H₁ xIn := by
  rw [koopmanStateOp]

/-- Control input operator `B = Z_x^* (S S^* + γ I)^{-1} S_u : U →L[ℝ] H₁`. -/
def koopmanCtrlOpB (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) : U →L[ℝ] H₁ :=
  (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
      γ • 1) ∘L
    ctrlInputSampleOp uIn

theorem koopmanCtrlOpB_def (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    koopmanCtrlOpB H₁ xIn xOut uIn γ =
      (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint +
          γ • 1) ∘L
        ctrlInputSampleOp uIn := by
  rw [koopmanCtrlOpB]

/-- Action of `G` on a pair `WithLp.toLp 2 (z, u)`: `G (z, u) = A z + B u`. -/
@[simp, grind =]
theorem koopmanTransitionOp_apply_pair (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (z : H₁) (u : U) :
    koopmanTransitionOp H₁ xIn xOut uIn γ (WithLp.toLp 2 (z, u)) =
      koopmanStateOp H₁ xIn xOut uIn γ z + koopmanCtrlOpB H₁ xIn xOut uIn γ u := by
  rw [koopmanTransitionOp_def, koopmanStateOp_def, koopmanCtrlOpB_def, comp_apply, comp_apply,
    compoundSampleOp_apply, map_add, map_add]
  rfl

/-- Action of `G` on an arbitrary compound state-control vector `w : WithLp 2 (H₁ × U)`. -/
theorem koopmanTransitionOp_apply (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (w : WithLp 2 (H₁ × U)) :
    koopmanTransitionOp H₁ xIn xOut uIn γ w =
      koopmanStateOp H₁ xIn xOut uIn γ (WithLp.ofLp w).1 +
        koopmanCtrlOpB H₁ xIn xOut uIn γ (WithLp.ofLp w).2 :=
  koopmanTransitionOp_apply_pair H₁ xIn xOut uIn γ (WithLp.ofLp w).1 (WithLp.ofLp w).2

/-- Restriction of `G` to the state coordinate: `A = G ∘L inl`. -/
theorem koopmanStateOp_eq_comp_inl (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    koopmanStateOp H₁ xIn xOut uIn γ =
      koopmanTransitionOp H₁ xIn xOut uIn γ ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℝ H₁ U := by
  ext z
  simp [koopmanTransitionOp_apply_pair]

/-- Restriction of `G` to the control coordinate: `B = G ∘L inr`. -/
theorem koopmanCtrlOpB_eq_comp_inr (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ) :
    koopmanCtrlOpB H₁ xIn xOut uIn γ =
      koopmanTransitionOp H₁ xIn xOut uIn γ ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ H₁ U := by
  ext u
  simp [koopmanTransitionOp_apply_pair]

/-- Exact-kernel lifted linear trajectory `z_0 = ψ(x_0)`, `z_{t+1} = G (z_t, u_t)`. -/
def koopmanTrajectory (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (x₀ : X) (u : ℕ → U) : ℕ → H₁
  | 0 => featureMap H₁ x₀
  | t + 1 => koopmanTransitionOp H₁ xIn xOut uIn γ
      (WithLp.toLp 2 (koopmanTrajectory xIn xOut uIn γ x₀ u t, u t))

@[simp, grind =]
theorem koopmanTrajectory_zero (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (x₀ : X) (u : ℕ → U) :
    koopmanTrajectory H₁ xIn xOut uIn γ x₀ u 0 = featureMap H₁ x₀ := by
  rw [koopmanTrajectory]

@[simp, grind =]
theorem koopmanTrajectory_succ (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (x₀ : X) (u : ℕ → U) (t : ℕ) :
    koopmanTrajectory H₁ xIn xOut uIn γ x₀ u (t + 1) =
      koopmanTransitionOp H₁ xIn xOut uIn γ
        (WithLp.toLp 2 (koopmanTrajectory H₁ xIn xOut uIn γ x₀ u t, u t)) := by
  rw [koopmanTrajectory]

/-- Autoregressive affine form `z_{t+1} = A z_t + B u_t`. -/
theorem koopmanTrajectory_succ_eq_affine (xIn xOut : Fin n → X) (uIn : Fin n → U) (γ : ℝ)
    (x₀ : X) (u : ℕ → U) (t : ℕ) :
    koopmanTrajectory H₁ xIn xOut uIn γ x₀ u (t + 1) =
      koopmanStateOp H₁ xIn xOut uIn γ (koopmanTrajectory H₁ xIn xOut uIn γ x₀ u t) +
        koopmanCtrlOpB H₁ xIn xOut uIn γ (u t) := by
  rw [koopmanTrajectory_succ, koopmanTransitionOp_apply_pair]

end AffineSystem

/-! ### Nyström Landmark Subspaces, Projections, and Regularized Transition Operator -/

section Nystrom

variable (H₁ : Type*) {X U : Type*} {n m : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Input Nyström landmark subspace `ℋ_in = span{ψ(x̃_1^in), ..., ψ(x̃_m^in)}`. -/
def inLandmarkSubmodule (xLdmIn : Fin m → X) : Submodule ℝ H₁ :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ featureMap H₁ (xLdmIn i))

theorem inLandmarkSubmodule_def (xLdmIn : Fin m → X) :
    inLandmarkSubmodule H₁ xLdmIn =
      Submodule.span ℝ (Set.range fun i : Fin m ↦ featureMap H₁ (xLdmIn i)) := by
  rw [inLandmarkSubmodule]

/-- Output Nyström landmark subspace `ℋ_out = span{ψ(x̃_1^out), ..., ψ(x̃_m^out)}`. -/
def outLandmarkSubmodule (xLdmOut : Fin m → X) : Submodule ℝ H₁ :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ featureMap H₁ (xLdmOut i))

theorem outLandmarkSubmodule_def (xLdmOut : Fin m → X) :
    outLandmarkSubmodule H₁ xLdmOut =
      Submodule.span ℝ (Set.range fun i : Fin m ↦ featureMap H₁ (xLdmOut i)) := by
  rw [outLandmarkSubmodule]

instance instFiniteDimensionalInLandmarkSubmodule (xLdmIn : Fin m → X) :
    FiniteDimensional ℝ (inLandmarkSubmodule H₁ xLdmIn) := by
  rw [inLandmarkSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

instance instFiniteDimensionalOutLandmarkSubmodule (xLdmOut : Fin m → X) :
    FiniteDimensional ℝ (outLandmarkSubmodule H₁ xLdmOut) := by
  rw [outLandmarkSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

/-- Orthogonal projection `Π_{in,x} : H₁ →L[ℝ] H₁` onto `ℋ_in`. -/
def inStateProj (xLdmIn : Fin m → X) : H₁ →L[ℝ] H₁ :=
  (inLandmarkSubmodule H₁ xLdmIn).starProjection

theorem inStateProj_def (xLdmIn : Fin m → X) :
    inStateProj H₁ xLdmIn = (inLandmarkSubmodule H₁ xLdmIn).starProjection := by
  rw [inStateProj]

/-- Orthogonal projection `Π_{out,x} : H₁ →L[ℝ] H₁` onto `ℋ_out`. -/
def outStateProj (xLdmOut : Fin m → X) : H₁ →L[ℝ] H₁ :=
  (outLandmarkSubmodule H₁ xLdmOut).starProjection

theorem outStateProj_def (xLdmOut : Fin m → X) :
    outStateProj H₁ xLdmOut = (outLandmarkSubmodule H₁ xLdmOut).starProjection := by
  rw [outStateProj]

theorem inStateProj_apply_mem (xLdmIn : Fin m → X) (z : H₁) :
    inStateProj H₁ xLdmIn z ∈ inLandmarkSubmodule H₁ xLdmIn := by
  rw [inStateProj_def]
  exact Submodule.starProjection_apply_mem _ z

theorem outStateProj_apply_mem (xLdmOut : Fin m → X) (z : H₁) :
    outStateProj H₁ xLdmOut z ∈ outLandmarkSubmodule H₁ xLdmOut := by
  rw [outStateProj_def]
  exact Submodule.starProjection_apply_mem _ z

theorem inStateProj_featureMap_eq_self (xLdmIn : Fin m → X) (i : Fin m) :
    inStateProj H₁ xLdmIn (featureMap H₁ (xLdmIn i)) = featureMap H₁ (xLdmIn i) := by
  rw [inStateProj_def, Submodule.starProjection_eq_self_iff, inLandmarkSubmodule_def]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem outStateProj_featureMap_eq_self (xLdmOut : Fin m → X) (i : Fin m) :
    outStateProj H₁ xLdmOut (featureMap H₁ (xLdmOut i)) = featureMap H₁ (xLdmOut i) := by
  rw [outStateProj_def, Submodule.starProjection_eq_self_iff, outLandmarkSubmodule_def]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem isSelfAdjoint_inStateProj (xLdmIn : Fin m → X) :
    IsSelfAdjoint (inStateProj H₁ xLdmIn) := by
  rw [IsSelfAdjoint, star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [adjoint_inner_right, inStateProj_def]
  exact (inLandmarkSubmodule H₁ xLdmIn).inner_starProjection_left_eq_right y x

theorem isSelfAdjoint_outStateProj (xLdmOut : Fin m → X) :
    IsSelfAdjoint (outStateProj H₁ xLdmOut) := by
  rw [IsSelfAdjoint, star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [adjoint_inner_right, outStateProj_def]
  exact (outLandmarkSubmodule H₁ xLdmOut).inner_starProjection_left_eq_right y x

theorem inStateProj_comp_self (xLdmIn : Fin m → X) :
    inStateProj H₁ xLdmIn ∘L inStateProj H₁ xLdmIn = inStateProj H₁ xLdmIn := by
  rw [inStateProj_def]
  exact (inLandmarkSubmodule H₁ xLdmIn).isIdempotentElem_starProjection

theorem outStateProj_comp_self (xLdmOut : Fin m → X) :
    outStateProj H₁ xLdmOut ∘L outStateProj H₁ xLdmOut = outStateProj H₁ xLdmOut := by
  rw [outStateProj_def]
  exact (outLandmarkSubmodule H₁ xLdmOut).isIdempotentElem_starProjection

theorem norm_inStateProj_le_one (xLdmIn : Fin m → X) :
    ‖inStateProj H₁ xLdmIn‖ ≤ 1 := by
  rw [inStateProj_def]
  exact (inLandmarkSubmodule H₁ xLdmIn).starProjection_norm_le

theorem norm_outStateProj_le_one (xLdmOut : Fin m → X) :
    ‖outStateProj H₁ xLdmOut‖ ≤ 1 := by
  rw [outStateProj_def]
  exact (outLandmarkSubmodule H₁ xLdmOut).starProjection_norm_le

omit [CompleteSpace U] in
/-- Compound Nyström projector `Π_in (z, u) = (Π_{in,x} z, u)` on `WithLp 2 (H₁ × U)`. -/
def inCompoundProj (xLdmIn : Fin m → X) :
    WithLp 2 (H₁ × U) →L[ℝ] WithLp 2 (H₁ × U) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).symm.toContinuousLinearMap ∘L
    ((inStateProj H₁ xLdmIn).prodMap (1 : U →L[ℝ] U)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).toContinuousLinearMap

omit [CompleteSpace U] in
theorem inCompoundProj_def (xLdmIn : Fin m → X) :
    inCompoundProj H₁ (U := U) xLdmIn =
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).symm.toContinuousLinearMap ∘L
        ((inStateProj H₁ xLdmIn).prodMap (1 : U →L[ℝ] U)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ U).toContinuousLinearMap := by
  rw [inCompoundProj]

omit [CompleteSpace U] in
@[simp, grind =]
theorem inCompoundProj_apply_toLp (xLdmIn : Fin m → X) (z : H₁) (u : U) :
    inCompoundProj H₁ xLdmIn (WithLp.toLp 2 (z, u)) =
      WithLp.toLp 2 (inStateProj H₁ xLdmIn z, u) := by
  rw [inCompoundProj_def]
  rfl

omit [CompleteSpace U] in
theorem inCompoundProj_apply_compoundFeatureMap (xLdmIn : Fin m → X) (x : X) (u : U) :
    inCompoundProj H₁ xLdmIn (compoundFeatureMap H₁ (x, u)) =
      WithLp.toLp 2 (inStateProj H₁ xLdmIn (featureMap H₁ x), u) := by
  rw [compoundFeatureMap_apply, inCompoundProj_apply_toLp]

theorem isSelfAdjoint_inCompoundProj (xLdmIn : Fin m → X) :
    IsSelfAdjoint (inCompoundProj H₁ (U := U) xLdmIn) := by
  rw [IsSelfAdjoint, star_eq_adjoint]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [adjoint_inner_right]
  have h1 : ∀ z : WithLp 2 (H₁ × U),
      (WithLp.ofLp (inCompoundProj H₁ xLdmIn z)).1 = inStateProj H₁ xLdmIn (WithLp.ofLp z).1 := by
    intro z; rw [inCompoundProj_def]; rfl
  have h2 : ∀ z : WithLp 2 (H₁ × U),
      (WithLp.ofLp (inCompoundProj H₁ xLdmIn z)).2 = (WithLp.ofLp z).2 := by
    intro z; rw [inCompoundProj_def]; rfl
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, h1 v, h2 v, h1 w, h2 w]
  have hsa := (isSelfAdjoint_inStateProj H₁ xLdmIn).star_eq
  rw [star_eq_adjoint] at hsa
  rw [← adjoint_inner_right, hsa]

omit [CompleteSpace U] in
theorem inCompoundProj_comp_self (xLdmIn : Fin m → X) :
    inCompoundProj H₁ (U := U) xLdmIn ∘L inCompoundProj H₁ xLdmIn = inCompoundProj H₁ xLdmIn := by
  ext w
  have hw : w = WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp w).2) := rfl
  rw [comp_apply, hw, inCompoundProj_apply_toLp, inCompoundProj_apply_toLp,
    ← comp_apply, inStateProj_comp_self]

/-- Helper identity `S ∘L Π_in ∘L S^* = (S ∘L Π_in) ∘L (S ∘L Π_in)^*`. -/
theorem sampleOp_comp_inCompoundProj_comp_adjoint (xIn : Fin n → X) (uIn : Fin n → U)
    (xLdmIn : Fin m → X) :
    compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
      (compoundSampleOp H₁ xIn uIn).adjoint =
      (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn) ∘L
        (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn).adjoint := by
  have hsa := (isSelfAdjoint_inCompoundProj H₁ (U := U) xLdmIn).star_eq
  rw [star_eq_adjoint] at hsa
  rw [adjoint_comp, hsa, comp_assoc, ← comp_assoc (inCompoundProj H₁ xLdmIn),
    inCompoundProj_comp_self]

/-- Nyström transition operator
`G̃ = Π_{out,x} Z_x^* (S Π_in S^* + γ I)^{-1} S Π_in`. -/
def nystromTransitionOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) : WithLp 2 (H₁ × U) →L[ℝ] H₁ :=
  outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
      (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
    compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn

theorem nystromTransitionOp_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
          (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
        compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn := by
  rw [nystromTransitionOp]

/-- **Right-form Nyström transition operator:**
`G̃ = Π_{out,x} Z_x^* S Π_in (Π_in S^* S Π_in + γ I)^{-1}`. -/
theorem nystromTransitionOp_eq_right (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) {γ : ℝ} (hγ : 0 < γ) :
    nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
        Ring.inverse (inCompoundProj H₁ xLdmIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint ∘L
          compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn + γ • 1) := by
  set Sπ := compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn
  have hsa := (isSelfAdjoint_inCompoundProj H₁ (U := U) xLdmIn).star_eq
  rw [star_eq_adjoint] at hsa
  have hSπ_adj :
      Sπ.adjoint = inCompoundProj H₁ xLdmIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint := by
    rw [adjoint_comp, hsa]
  rw [nystromTransitionOp_def, sampleOp_comp_inCompoundProj_comp_adjoint,
    ringInverse_comp_adjoint_add_smul_comp Sπ hγ, hSπ_adj]
  ext w
  simp only [comp_apply]
  rfl

/-- Nyström state transition operator `Ã`. -/
def nystromStateOp (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) : H₁ →L[ℝ] H₁ :=
  outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
      (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
    stateInputSampleOp H₁ xIn ∘L inStateProj H₁ xLdmIn

theorem nystromStateOp_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
          (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
        stateInputSampleOp H₁ xIn ∘L inStateProj H₁ xLdmIn := by
  rw [nystromStateOp]

/-- Nyström control input operator `B̃`. -/
def nystromCtrlOpB (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) : U →L[ℝ] H₁ :=
  outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
    Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
      (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
    ctrlInputSampleOp uIn

theorem nystromCtrlOpB_def (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) :
    nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ =
      outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
        Ring.inverse (compoundSampleOp H₁ xIn uIn ∘L inCompoundProj H₁ xLdmIn ∘L
          (compoundSampleOp H₁ xIn uIn).adjoint + γ • 1) ∘L
        ctrlInputSampleOp uIn := by
  rw [nystromCtrlOpB]

/-- Action of `G̃` on a pair `WithLp.toLp 2 (z, u)`: `G̃ (z, u) = Ã z + B̃ u`. -/
@[simp, grind =]
theorem nystromTransitionOp_apply_pair (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (z : H₁) (u : U) :
    nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ (WithLp.toLp 2 (z, u)) =
      nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ z +
        nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ u := by
  rw [nystromTransitionOp_def, nystromStateOp_def, nystromCtrlOpB_def,
    comp_apply, comp_apply, comp_apply, comp_apply, inCompoundProj_apply_toLp,
    compoundSampleOp_apply, map_add, map_add, map_add]
  rfl

/-- Nyström projected trajectory `z̃_0 = Π_{out,x} ψ(x_0)`, `z̃_{t+1} = G̃ (z̃_t, u_t)`. -/
def nystromTrajectory (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) : ℕ → H₁
  | 0 => outStateProj H₁ xLdmOut (featureMap H₁ x₀)
  | t + 1 => nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
      (WithLp.toLp 2 (nystromTrajectory xIn xOut uIn xLdmIn xLdmOut γ x₀ u t, u t))

@[simp, grind =]
theorem nystromTrajectory_zero (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) :
    nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u 0 =
      outStateProj H₁ xLdmOut (featureMap H₁ x₀) := by
  rw [nystromTrajectory]

@[simp, grind =]
theorem nystromTrajectory_succ (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1) =
      nystromTransitionOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
        (WithLp.toLp 2 (nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t, u t)) := by
  rw [nystromTrajectory]

/-- Autoregressive affine form `z̃_{t+1} = Ã z̃_t + B̃ u_t`. -/
theorem nystromTrajectory_succ_eq_affine (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u (t + 1) =
      nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ
          (nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t) +
        nystromCtrlOpB H₁ xIn xOut uIn xLdmIn xLdmOut γ (u t) := by
  rw [nystromTrajectory_succ, nystromTransitionOp_apply_pair]

/-- Every iterate `z̃_t` of the Nyström trajectory lies in the finite-dimensional subspace
`ℋ_out = outLandmarkSubmodule H₁ xLdmOut` (`document.tex`, line 448). -/
theorem nystromTrajectory_mem_outLandmarkSubmodule (xIn xOut : Fin n → X) (uIn : Fin n → U)
    (xLdmIn xLdmOut : Fin m → X) (γ : ℝ) (x₀ : X) (u : ℕ → U) (t : ℕ) :
    nystromTrajectory H₁ xIn xOut uIn xLdmIn xLdmOut γ x₀ u t ∈
      outLandmarkSubmodule H₁ xLdmOut := by
  cases t with
  | zero =>
    rw [nystromTrajectory_zero]
    exact outStateProj_apply_mem H₁ xLdmOut _
  | succ t =>
    rw [nystromTrajectory_succ, nystromTransitionOp_def, comp_apply]
    exact outStateProj_apply_mem H₁ xLdmOut _

end Nystrom

/-! ### Bounded Kernel Bounds (Section 5.1, Assumption 1) -/

section BoundedKernel

variable (H₁ : Type*) {X : Type*} {n : ℕ}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]

/-- **Feature norm bound:** if `0 ≤ κ` and `k(x, x) ≤ κ²`, then
`‖ψ(x)‖ ≤ κ`. -/
theorem norm_featureMap_le {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : X, RKHS.kernel H₁ x x (1 : ℝ) ≤ κ ^ 2) (x : X) :
    ‖featureMap H₁ x‖ ≤ κ := by
  have hsq : ‖featureMap H₁ x‖ ^ 2 ≤ κ ^ 2 := by
    rw [norm_featureMap_sq]
    exact hκ x
  nlinarith [norm_nonneg (featureMap H₁ x)]

/-- **Bounded kernel predicate:** `|k(x, x')| ≤ κ²` for all `x, x'`. -/
def IsBoundedKernel (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ x x' : X, |RKHS.kernel H₁ x x' (1 : ℝ)| ≤ κ ^ 2

theorem isBoundedKernel_iff (κ : ℝ) :
    IsBoundedKernel H₁ κ ↔ 0 ≤ κ ∧ ∀ x : X, RKHS.kernel H₁ x x (1 : ℝ) ≤ κ ^ 2 := by
  refine ⟨fun ⟨hκ0, h⟩ ↦ ⟨hκ0, fun x ↦ (le_abs_self _).trans (h x x)⟩, fun ⟨hκ0, hdiag⟩ ↦ ⟨hκ0, ?_⟩⟩
  intro x x'
  rw [← inner_featureMap_featureMap H₁ x' x]
  have h1 : ‖featureMap H₁ x'‖ ≤ κ := norm_featureMap_le H₁ hκ0 hdiag x'
  have h2 : ‖featureMap H₁ x‖ ≤ κ := norm_featureMap_le H₁ hκ0 hdiag x
  calc |⟪featureMap H₁ x', featureMap H₁ x⟫_ℝ|
      ≤ ‖featureMap H₁ x'‖ * ‖featureMap H₁ x‖ := abs_real_inner_le_norm _ _
    _ ≤ κ * κ := mul_le_mul h1 h2 (norm_nonneg _) hκ0
    _ = κ ^ 2 := (sq κ).symm

/-- **State input sampling operator norm bound:** if `0 ≤ κ` and
`k(x, x) ≤ κ²` for all `x`, then `‖S_x‖ ≤ κ`. -/
theorem opNorm_stateInputSampleOp_le {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : X, RKHS.kernel H₁ x x (1 : ℝ) ≤ κ ^ 2) (xIn : Fin n → X) :
    ‖stateInputSampleOp H₁ xIn‖ ≤ κ := by
  refine opNorm_le_bound _ hκ0 fun g ↦ ?_
  have hsq : ‖stateInputSampleOp H₁ xIn g‖ ^ 2 ≤ (κ * ‖g‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, stateInputSampleOp_apply H₁]
    have hpull : ∑ i : Fin n, ((Real.sqrt n)⁻¹ * g (xIn i)) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (g (xIn i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hpull]
    have hterm (i : Fin n) : (g (xIn i)) ^ 2 ≤ (κ * ‖g‖) ^ 2 := by
      have habs : |g (xIn i)| ≤ κ * ‖g‖ := by
        rw [← inner_featureMap g (xIn i)]
        calc |⟪g, featureMap H₁ (xIn i)⟫_ℝ|
            ≤ ‖g‖ * ‖featureMap H₁ (xIn i)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖g‖ * κ := mul_le_mul_of_nonneg_left
              (norm_featureMap_le H₁ hκ0 hκ (xIn i)) (norm_nonneg g)
          _ = κ * ‖g‖ := mul_comm _ _
      rw [← sq_abs (g (xIn i))]
      nlinarith [abs_nonneg (g (xIn i)), mul_nonneg hκ0 (norm_nonneg g)]
    have hinv_le : (n : ℝ)⁻¹ * (n : ℝ) ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (g (xIn i)) ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (κ * ‖g‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = ((n : ℝ)⁻¹ * (n : ℝ)) * (κ * ‖g‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 1 * (κ * ‖g‖) ^ 2 := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (κ * ‖g‖) ^ 2 := by ring
  nlinarith [norm_nonneg (stateInputSampleOp H₁ xIn g), mul_nonneg hκ0 (norm_nonneg g)]

/-- **State output sampling operator norm bound:** if `0 ≤ κ` and
`k(x, x) ≤ κ²` for all `x`, then `‖Z_x‖ ≤ κ`. -/
theorem opNorm_stateOutputSampleOp_le {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ x : X, RKHS.kernel H₁ x x (1 : ℝ) ≤ κ ^ 2) (xOut : Fin n → X) :
    ‖stateOutputSampleOp H₁ xOut‖ ≤ κ := by
  rw [stateOutputSampleOp_def]
  exact opNorm_stateInputSampleOp_le H₁ hκ0 hκ xOut

end BoundedKernel

end Papers.arxiv_2403_02811.KoopmanSystem
