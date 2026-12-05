module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2406_00458.Defs
public import Papers.arxiv_2406_00458.HomogeneousODE
public import Papers.arxiv_2406_00458.SingularPerturbation
public import Papers.arxiv_2406_00458.SingularPerturbationSteadyState
public import Papers.arxiv_2406_00458.SteadyStateStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 3.3: Singular Perturbation Steady-State Existence and Convergence (Theorem 3.3)

Formalizes Theorem 3.3 (`\label{SSwithdiffusion}`, `\label{finaliteration}`--`\label{iteration3}`)
of Hu, Yang, Johnson, and Li (`arXiv:2406.00458v1`), establishing:

1. **Elliptic variation-of-constants operator `ellipticVarConstOp` (`T_ε`)**:
   fixed-point reformulation of `-ε u'' + u' = f(u)`, `u(L) = D u(0)`, `u'(L) = u'(0)` around
   `u⋆ = (G⋆, I⋆)` in `SpaceY p.L = C([0, L], ℝ)²`.
2. **Existence, uniqueness & classical `C²` regularity
   (`existsUnique_ellipticSteadyState_near_eq`)**:
   under `4 c_{0,ε} C_{quad,ε} < 1`, `T_ε` is a strict contraction on `closedBall u⋆ r_ε` whose
   unique fixed point `Ū_ε` solves the elliptic boundary value problem classically on `[0, L]`.
3. **Uniform `O(ε)` convergence to the inviscid steady state
   (`ellipticSteadyState_tendsto_inviscid`, `ellipticSteadyState_tendsto_nhds`)**:
   under the inviscid Theorem 3.1 smallness condition `4 c₀ C_quad < 1`, for all sufficiently
   small `ε > 0`, `‖Ū_ε - ū‖ ≤ C_conv * ε` in `SpaceY p.L`, whence `Ū_ε → ū` in `L∞` as `ε → 0⁺`.
4. **Erratum counterexample (`theorem33_radius_denominator_counterexample`)**:
   demonstrates the missing `C_{quad,ε}` denominator factor in the radius formula for `r_ε` in
   eq. `\label{SSwithdiffusion}`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Elliptic variation-of-constants operator `T_ε` and classical `C²` BVP -/

/-- Two-sided inverse specification for `D - Φ(L)` on `State →L[ℝ] State` (Section 3.3). -/
def IsEllipticBoundaryInvertible (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State) : Prop :=
  (matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) * invDEε = 1 ∧
  invDEε * (matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) = 1

lemma isEllipticBoundaryInvertible_def (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State) :
    IsEllipticBoundaryInvertible p ε invDEε =
      ((matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) * invDEε = 1 ∧
       invDEε * (matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) = 1) := rfl

@[simp, grind =]
lemma isEllipticBoundaryInvertible_iff {p : Params} {ε : ℝ} {invDEε : State →L[ℝ] State} :
    IsEllipticBoundaryInvertible p ε invDEε ↔
      (matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) * invDEε = 1 ∧
      invDEε * (matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L) = 1 := Iff.rfl

/-- Linearized elliptic boundary correction `ξ_ε⋆(x) = Φ(x) (D - Φ(L))⁻¹ (I - D) u⋆`
(eq. `\label{fixedPointWithEpsilon}`, Section 3.3). -/
noncomputable def xiEpsStar (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (x : Domain p.L) : State :=
  ellipticHomFundMat p ε x (invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p)))

lemma xiEpsStar_def (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State) (x : Domain p.L) :
    xiEpsStar p ε invDEε x =
      ellipticHomFundMat p ε x (invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) := rfl

lemma continuous_ellipticHomFundMat (p : Params) (ε : ℝ) :
    Continuous (ellipticHomFundMat p ε) := by
  rw [funext (ellipticHomFundMat_def p ε)]
  have hc11 : Continuous (blockFundD11 p ε) := by
    rw [funext (blockFundD11_def p ε)]
    exact continuous_const.mul ((continuous_const.mul
      (differentiable_exp_smul_const ℝ _).continuous).sub
      (continuous_const.mul (differentiable_exp_smul_const ℝ _).continuous))
  have hc12 : Continuous (blockFundD12 p ε) := by
    rw [funext (blockFundD12_def p ε)]
    exact continuous_const.mul ((differentiable_exp_smul_const ℝ _).continuous.sub
      (differentiable_exp_smul_const ℝ _).continuous)
  exact hc11.add ((hc12.mul continuous_const).mul continuous_const)

private lemma continuous_remIntegrand_elliptic (p : Params) (u : SpaceY p.L) :
    Continuous (remIntegrand p u) := by
  have hu : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y)) :=
    (continuous_spaceYToState p u).comp (continuous_clampDomain p)
  have hG : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hu
  have hI : Continuous (fun y : ℝ ↦ spaceYToState p u (clampDomain p y) 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hu
  have hpi : Continuous (fun y : ℝ ↦ ![
      -p.a * (spaceYToState p u (clampDomain p y) 1 - eqState p 1) *
        (spaceYToState p u (clampDomain p y) 0 - eqState p 0),
      p.σ * p.b ^ 2 * (spaceYToState p u (clampDomain p y) 0 - eqState p 0) ^ 2 /
        (p.b ^ 2 + eqState p 0 ^ 2) ^ 2 *
        (1 - (spaceYToState p u (clampDomain p y) 0 + eqState p 0) ^ 2 /
          (p.b ^ 2 + spaceYToState p u (clampDomain p y) 0 ^ 2))]) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact (continuous_const.mul (hI.sub continuous_const)).mul (hG.sub continuous_const)
    · refine ((continuous_const.mul ((hG.sub continuous_const).pow 2)).div_const _).mul
        (continuous_const.sub (((hG.add continuous_const).pow 2).div
          (continuous_const.add (hG.pow 2)) fun y ↦
            (denom_hill_pos p (spaceYToState p u (clampDomain p y) 0)).ne'))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- Linearized elliptic steady-state base profile `U_ε^0(x) = u⋆ + ξ_ε⋆(x)` in `SpaceY p.L`
(eq. `\label{finaliteration}`, Section 3.3). -/
noncomputable def ellipticBaseProfile (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State) :
    SpaceY p.L :=
  stateToSpaceY p (fun x ↦ eqState p + xiEpsStar p ε invDEε x)
    (continuous_const.add ((continuous_ellipticHomFundMat p ε).comp continuous_subtype_val
      |>.clm_apply continuous_const))

/-- Real-line extension of the elliptic variation-of-constants operator `T_ε[U](x)`
(eq. `\label{finaliteration}`, Section 3.3). -/
noncomputable def ellipticVarConstCurve (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (u : SpaceY p.L) (x : ℝ) : State :=
  eqState p +
    ellipticHomFundMat p ε x (invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) +
    ellipticInhomGreen p ε (remIntegrand p u) x +
    ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L))

lemma continuous_ellipticVarConstCurve (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (u : SpaceY p.L) :
    Continuous (ellipticVarConstCurve p ε invDEε u) :=
  ((continuous_const.add ((continuous_ellipticHomFundMat p ε).clm_apply continuous_const)).add
    (continuous_ellipticInhomGreen p ε (continuous_remIntegrand_elliptic p u))).add
    ((continuous_ellipticHomFundMat p ε).clm_apply continuous_const)

/-- Elliptic variation-of-constants integral operator `T_ε : SpaceY p.L → SpaceY p.L`
(eq. `\label{finaliteration}`, Section 3.3). -/
noncomputable def ellipticVarConstOp (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (u : SpaceY p.L) : SpaceY p.L :=
  stateToSpaceY p (fun x ↦ ellipticVarConstCurve p ε invDEε u x)
    ((continuous_ellipticVarConstCurve p ε invDEε u).comp continuous_subtype_val)

lemma ellipticVarConstOp_def (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (u : SpaceY p.L) :
    ellipticVarConstOp p ε invDEε u =
      stateToSpaceY p (fun x ↦ ellipticVarConstCurve p ε invDEε u x)
        ((continuous_ellipticVarConstCurve p ε invDEε u).comp continuous_subtype_val) := rfl

@[simp] lemma spaceYToState_ellipticVarConstOp (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    (u : SpaceY p.L) (x : Domain p.L) :
    spaceYToState p (ellipticVarConstOp p ε invDEε u) x = ellipticVarConstCurve p ε invDEε u x :=
  spaceYToState_stateToSpaceY p _ _ x

/-- Classical `C²` elliptic steady-state solution predicate on `[0, L]`:
`-ε u''(x) + u'(x) = reactionVec p (u(x))` for `x ∈ [0, L]`, `u(L) = D u(0)`, and `u'(L) = u'(0)`
(eq. `\label{Model_pancreas}`, Section 3.3). -/
def IsClassicalEllipticSteadyStateSol (p : Params) (ε : ℝ) (u : ℝ → State) : Prop :=
  (∀ x ∈ Icc 0 p.L,
    HasDerivAt u (deriv u x) x ∧
    HasDerivAt (deriv u) (deriv (deriv u) x) x ∧
    -(ε • deriv (deriv u) x) + deriv u x = reactionVec p (u x)) ∧
  u p.L = matrixToCLM (boundaryMatrix p) (u 0) ∧
  deriv u p.L = deriv u 0

lemma isClassicalEllipticSteadyStateSol_def (p : Params) (ε : ℝ) (u : ℝ → State) :
    IsClassicalEllipticSteadyStateSol p ε u =
      ((∀ x ∈ Icc 0 p.L,
        HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (deriv (deriv u) x) x ∧
        -(ε • deriv (deriv u) x) + deriv u x = reactionVec p (u x)) ∧
       u p.L = matrixToCLM (boundaryMatrix p) (u 0) ∧
       deriv u p.L = deriv u 0) := rfl

@[simp, grind =]
lemma isClassicalEllipticSteadyStateSol_iff {p : Params} {ε : ℝ} {u : ℝ → State} :
    IsClassicalEllipticSteadyStateSol p ε u ↔
      (∀ x ∈ Icc 0 p.L,
        HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (deriv (deriv u) x) x ∧
        -(ε • deriv (deriv u) x) + deriv u x = reactionVec p (u x)) ∧
      u p.L = matrixToCLM (boundaryMatrix p) (u 0) ∧
      deriv u p.L = deriv u 0 := Iff.rfl

private lemma ellipticVarConstCurve_isClassicalSol {p : Params} {ε : ℝ}
    (hric : IsRiccatiSmall p ε) (herr : ‖boundaryLayerError p ε‖ ≤ 1 / 2)
    {invDEε : State →L[ℝ] State} (hinv : IsEllipticBoundaryInvertible p ε invDEε)
    {u : SpaceY p.L} (hfix : Function.IsFixedPt (ellipticVarConstOp p ε invDEε) u) :
    IsClassicalEllipticSteadyStateSol p ε (ellipticVarConstCurve p ε invDEε u) := by
  set D : State →L[ℝ] State := matrixToCLM (boundaryMatrix p)
  set B : State →L[ℝ] State := eqJacobianCLM p
  set w₀ : State := invDEε ((1 - D) (eqState p) +
    ellipticInhomGreen p ε (remIntegrand p u) p.L)
  set u_h : ℝ → State := fun x ↦ ellipticHomFundMat p ε x w₀
  set u_g : ℝ → State := ellipticInhomGreen p ε (remIntegrand p u)
  obtain ⟨hh1, hh_ode, hh_0, hh_dL⟩ := ellipticHomFundMat_solves_ode hric herr w₀
  obtain ⟨hg1, hg_ode, hg_0, hg_dL⟩ :=
    ellipticInhomGreen_solves_ode hric herr (continuous_remIntegrand_elliptic p u)
  have hcurve : ellipticVarConstCurve p ε invDEε u = fun x ↦ eqState p + (u_h x + u_g x) := by
    funext x
    dsimp only [ellipticVarConstCurve, u_h, u_g, w₀, D]
    rw [map_add, map_add]; abel
  have hd1 : ∀ x : ℝ, HasDerivAt (ellipticVarConstCurve p ε invDEε u)
      (deriv u_h x + deriv u_g x) x := fun x ↦ by
    rw [hcurve]
    convert (hasDerivAt_const x (eqState p)).add ((hh1 x).1.add (hg1 x).1) using 1
    dsimp only [u_h, u_g]; simp
  have hderiv1 : deriv (ellipticVarConstCurve p ε invDEε u) = fun x ↦ deriv u_h x + deriv u_g x :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (ellipticVarConstCurve p ε invDEε u))
      (deriv (deriv u_h) x + deriv (deriv u_g) x) x := fun x ↦ by
    rw [hderiv1]; exact (hh1 x).2.add (hg1 x).2
  have hderiv2 : ∀ x : ℝ, deriv (deriv (ellipticVarConstCurve p ε invDEε u)) x =
      deriv (deriv u_h) x + deriv (deriv u_g) x := fun x ↦ (hd2 x).deriv
  refine ⟨fun x hx ↦ ⟨(hd1 x).deriv ▸ hd1 x, hderiv2 x ▸ hd2 x, ?_⟩, ?_, ?_⟩
  · rw [hderiv2 x, hderiv1]
    have heq : ellipticVarConstCurve p ε invDEε u x - eqState p = u_h x + u_g x := by
      rw [hcurve]; dsimp only; exact add_sub_cancel_left (eqState p) (u_h x + u_g x)
    have hclamp : spaceYToState p u (clampDomain p x) = ellipticVarConstCurve p ε invDEε u x := by
      rw [clampDomain_of_mem hx, ← spaceYToState_ellipticVarConstOp p ε invDEε u ⟨x, hx⟩,
        hfix.eq]
    have hdecomp := reactionVec_sub_eq_jacobian_add_remainder p (eqState p)
      (ellipticVarConstCurve p ε invDEε u x)
    rw [eqState_spec p, sub_zero] at hdecomp
    have hrem_eq : remIntegrand p u x =
        nonlinearRemainder p (eqState p) (ellipticVarConstCurve p ε invDEε u x) := by
      rw [remIntegrand_def, hclamp]
    change reactionVec p (ellipticVarConstCurve p ε invDEε u x) =
      eqJacobianCLM p (ellipticVarConstCurve p ε invDEε u x - eqState p) +
        nonlinearRemainder p (eqState p) (ellipticVarConstCurve p ε invDEε u x) at hdecomp
    rw [hdecomp, ← hrem_eq, heq, map_add]
    have hlin : -(ε • (deriv (deriv u_h) x + deriv (deriv u_g) x)) +
        (deriv u_h x + deriv u_g x) =
        (-(ε • deriv (deriv u_h) x) + deriv u_h x) +
        (-(ε • deriv (deriv u_g) x) + deriv u_g x) := by module
    rw [hlin]
    dsimp only [u_h, u_g]
    rw [hh_ode x, hg_ode x]; dsimp only; module
  · rw [hcurve]; dsimp only [u_h, u_g]
    have hh0' : ellipticHomFundMat p ε 0 w₀ = w₀ := hh_0
    rw [hh0', hg_0, add_zero]
    have hcancel : (D - ellipticHomFundMat p ε p.L) w₀ =
        (1 - D) (eqState p) + ellipticInhomGreen p ε (remIntegrand p u) p.L := by
      have hm := congrArg (fun T : State →L[ℝ] State ↦
        T ((1 - D) (eqState p) + ellipticInhomGreen p ε (remIntegrand p u) p.L)) hinv.1
      simpa [D, w₀] using hm
    change eqState p + (ellipticHomFundMat p ε p.L w₀ +
      ellipticInhomGreen p ε (remIntegrand p u) p.L) = D (eqState p + w₀)
    rw [map_add D, ← sub_eq_zero]
    have hsub : eqState p + (ellipticHomFundMat p ε p.L w₀ +
        ellipticInhomGreen p ε (remIntegrand p u) p.L) - (D (eqState p) + D w₀) =
        ((1 - D) (eqState p) + ellipticInhomGreen p ε (remIntegrand p u) p.L) -
          (D - ellipticHomFundMat p ε p.L) w₀ := by
      simp only [sub_apply, one_apply_eq_self]; abel
    rw [hsub, hcancel, sub_self]
  · rw [hderiv1]
    exact congrArg₂ (· + ·) hh_dL hg_dL

/-! ### Theorem 3.3 (Part 1): Elliptic Fixed-Point Contraction & Classical Solution -/

private lemma ellipticVarConstOp_ball_estimates (p : Params) (ε : ℝ) (invDEε : State →L[ℝ] State)
    {M_Φ M_S : ℝ} (hMΦ_one : 1 ≤ M_Φ) (hMS_nn : 0 ≤ M_S)
    (hMΦ_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖ellipticHomFundMat p ε x‖ ≤ M_Φ)
    (hMS_bound : ∀ {g : ℝ → State}, Continuous g → ∀ {M_g : ℝ}, 0 ≤ M_g →
      (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
      ∀ x ∈ Icc (0 : ℝ) p.L, ‖ellipticInhomGreen p ε g x‖ ≤ M_S * M_g) :
    (∀ (u : SpaceY p.L) (x : Domain p.L),
      ‖spaceYToState p (ellipticVarConstOp p ε invDEε u) x - eqState p‖ ≤
        M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
          M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1) *
            (supStateDist p u (eqState p)) ^ 2) ∧
    (∀ {r : ℝ}, 0 ≤ r → ∀ {u v : SpaceY p.L},
      u ∈ Metric.closedBall (eqStateSpaceY p) r →
      v ∈ Metric.closedBall (eqStateSpaceY p) r →
      ‖ellipticVarConstOp p ε invDEε u - ellipticVarConstOp p ε invDEε v‖ ≤
        (Real.sqrt 2 * (M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1)) * r) *
          ‖u - v‖) := by
  have hMΦ_nn : 0 ≤ M_Φ := zero_le_one.trans hMΦ_one
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem :=
    add_nonneg (mul_nonneg zero_le_two p.ha.le)
      (div_nonneg (mul_nonneg zero_le_two p.hσ.le) (sq_nonneg p.b))
  refine ⟨fun u x ↦ ?_, fun {r} hr {u v} hu hv ↦ ?_⟩
  · rw [spaceYToState_ellipticVarConstOp]
    have hrem_bd : ∀ y ∈ Icc (0 : ℝ) p.L,
        ‖remIntegrand p u y‖ ≤ k_rem * (supStateDist p u (eqState p)) ^ 2 := fun y _ ↦ by
      have habs : |‖spaceYToState p u (clampDomain p y) - eqState p‖| ≤
          |supStateDist p u (eqState p)| := by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (supStateDist_nonneg p u _)]
        exact norm_spaceYToState_sub_le_supStateDist p u (eqState p) (clampDomain p y)
      exact (norm_nonlinearRemainder_le p (eqState p) _).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) hk_nn)
    have hSg_x : ‖ellipticInhomGreen p ε (remIntegrand p u) x‖ ≤
        M_S * (k_rem * (supStateDist p u (eqState p)) ^ 2) :=
      hMS_bound (continuous_remIntegrand_elliptic p u)
        (mul_nonneg hk_nn (sq_nonneg _)) hrem_bd x x.2
    have hSg_L : ‖ellipticInhomGreen p ε (remIntegrand p u) p.L‖ ≤
        M_S * (k_rem * (supStateDist p u (eqState p)) ^ 2) :=
      hMS_bound (continuous_remIntegrand_elliptic p u)
        (mul_nonneg hk_nn (sq_nonneg _)) hrem_bd p.L (right_mem_Icc.mpr p.L_nonneg)
    have hsplit : ellipticVarConstCurve p ε invDEε u x - eqState p =
        ellipticHomFundMat p ε x (invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))) +
        (ellipticInhomGreen p ε (remIntegrand p u) x +
          ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L))) := by
      dsimp only [ellipticVarConstCurve]; abel
    rw [hsplit]
    have ht1 : ‖ellipticHomFundMat p ε x
        (invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p)))‖ ≤
        M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMΦ_bound x x.2.1 x.2.2) (norm_nonneg _))
    have ht2 : ‖ellipticHomFundMat p ε x
        (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L))‖ ≤
        M_Φ * (‖invDEε‖ * (M_S * (k_rem * (supStateDist p u (eqState p)) ^ 2))) :=
      (le_opNorm _ _).trans (mul_le_mul (hMΦ_bound x x.2.1 x.2.2)
        ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hSg_L (norm_nonneg _)))
        (norm_nonneg _) hMΦ_nn)
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ((norm_add_le _ _).trans
      (add_le_add hSg_x ht2)))
    calc _ ≤ M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
            (M_S * (k_rem * (supStateDist p u (eqState p)) ^ 2) +
              M_Φ * (‖invDEε‖ * (M_S * (k_rem * (supStateDist p u (eqState p)) ^ 2)))) := htri
      _ = M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
            M_S * k_rem * (M_Φ * ‖invDEε‖ + 1) * (supStateDist p u (eqState p)) ^ 2 := by ring
  · have hu_dist : ‖u - eqStateSpaceY p‖ ≤ r := by simpa [dist_eq_norm] using hu
    have hv_dist : ‖v - eqStateSpaceY p‖ ≤ r := by simpa [dist_eq_norm] using hv
    have hrem_sub : ∀ y ∈ Icc (0 : ℝ) p.L,
        ‖remIntegrand p u y - remIntegrand p v y‖ ≤ k_rem * r * ‖u - v‖ := fun y _ ↦ by
      have hpt_le : ∀ w : SpaceY p.L, ‖w - eqStateSpaceY p‖ ≤ r →
          ‖spaceYToState p w (clampDomain p y) - eqState p‖ ≤ r := fun w hw ↦ by
        rw [← spaceYToState_eqStateSpaceY p (clampDomain p y), ← spaceYToState_sub]
        exact (norm_spaceYToState_le p _ _).trans hw
      have huv_pt : ‖spaceYToState p u (clampDomain p y) -
          spaceYToState p v (clampDomain p y)‖ ≤ ‖u - v‖ := by
        rw [← spaceYToState_sub]; exact norm_spaceYToState_le p _ _
      exact (norm_nonlinearRemainder_sub_le p (eqState p) hr
        (hpt_le u hu_dist) (hpt_le v hv_dist)).trans
        (mul_le_mul_of_nonneg_left huv_pt (mul_nonneg hk_nn hr))
    have hSg_sub : ∀ z ∈ Icc (0 : ℝ) p.L,
        ‖ellipticInhomGreen p ε (remIntegrand p u) z -
          ellipticInhomGreen p ε (remIntegrand p v) z‖ ≤
          M_S * (k_rem * r * ‖u - v‖) := fun z hz ↦ by
      rw [← ellipticInhomGreen_sub p ε (continuous_remIntegrand_elliptic p u)
        (continuous_remIntegrand_elliptic p v) z]
      exact hMS_bound ((continuous_remIntegrand_elliptic p u).sub
        (continuous_remIntegrand_elliptic p v))
        (mul_nonneg (mul_nonneg hk_nn hr) (norm_nonneg _)) hrem_sub z hz
    let L₀ := M_S * k_rem * (M_Φ * ‖invDEε‖ + 1) * r
    have hL₀_nn : 0 ≤ L₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg hMS_nn hk_nn)
        (add_nonneg (mul_nonneg hMΦ_nn (norm_nonneg _)) zero_le_one)) hr
    refine (norm_spaceY_le_of_pointwise p _ (mul_nonneg hL₀_nn (norm_nonneg (u - v)))
      fun x ↦ ?_).trans (le_of_eq (by dsimp only [L₀, k_rem]; ring))
    rw [spaceYToState_sub, spaceYToState_ellipticVarConstOp, spaceYToState_ellipticVarConstOp]
    have hdiff : ellipticVarConstCurve p ε invDEε u x - ellipticVarConstCurve p ε invDEε v x =
        (ellipticInhomGreen p ε (remIntegrand p u) x -
          ellipticInhomGreen p ε (remIntegrand p v) x) +
        ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L -
          ellipticInhomGreen p ε (remIntegrand p v) p.L)) := by
      dsimp only [ellipticVarConstCurve]; rw [map_sub, map_sub]; abel
    rw [hdiff]
    have ht2 : ‖ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L -
        ellipticInhomGreen p ε (remIntegrand p v) p.L))‖ ≤
        M_Φ * (‖invDEε‖ * (M_S * (k_rem * r * ‖u - v‖))) :=
      (le_opNorm _ _).trans (mul_le_mul (hMΦ_bound x x.2.1 x.2.2)
        ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
          (hSg_sub p.L (right_mem_Icc.mpr p.L_nonneg)) (norm_nonneg _)))
        (norm_nonneg _) hMΦ_nn)
    calc _ ≤ ‖ellipticInhomGreen p ε (remIntegrand p u) x -
              ellipticInhomGreen p ε (remIntegrand p v) x‖ +
            ‖ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L -
              ellipticInhomGreen p ε (remIntegrand p v) p.L))‖ := norm_add_le _ _
      _ ≤ M_S * (k_rem * r * ‖u - v‖) +
            M_Φ * (‖invDEε‖ * (M_S * (k_rem * r * ‖u - v‖))) := add_le_add (hSg_sub x x.2) ht2
      _ = L₀ * ‖u - v‖ := by dsimp only [L₀]; ring

/-- **Theorem 3.3 (`\label{SSwithdiffusion}`, Part 1 — Existence, Uniqueness & Classical BVP)**:
under `4 c_{0,ε} C_{quad,ε} < 1`, the elliptic variation-of-constants operator
`ellipticVarConstOp p ε invDEε` maps `closedBall (eqStateSpaceY p) r_ε` into itself and is a
strict contraction (`K_ε < 1`), yielding a unique fixed point `UBar_ε` in
`closedBall (eqStateSpaceY p) r_ε` solving `-ε u'' + u' = f(u)`, `u(L) = D u(0)`, `u'(L) = u'(0)`.
-/
theorem existsUnique_ellipticSteadyState_near_eq (p : Params) {ε : ℝ}
    (hric : IsRiccatiSmall p ε) (herr : ‖boundaryLayerError p ε‖ ≤ 1 / 2)
    (invDEε : State →L[ℝ] State) (hinv : IsEllipticBoundaryInvertible p ε invDEε)
    {M_Φ M_S : ℝ} (hMΦ_one : 1 ≤ M_Φ) (hMS_pos : 0 < M_S)
    (hMΦ_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖ellipticHomFundMat p ε x‖ ≤ M_Φ)
    (hMS_bound : ∀ {g : ℝ → State}, Continuous g → ∀ {M_g : ℝ}, 0 ≤ M_g →
      (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
      ∀ x ∈ Icc (0 : ℝ) p.L, ‖ellipticInhomGreen p ε g x‖ ≤ M_S * M_g)
    (hΔ : 4 * (Real.sqrt 2 * (M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)) *
      (Real.sqrt 2 * (M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1))) < 1) :
    let c₀ := Real.sqrt 2 * (M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)
    let C_quad :=
      Real.sqrt 2 * (M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1))
    let r_ε := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
    ∃ (hsf : MapsTo (ellipticVarConstOp p ε invDEε)
        (Metric.closedBall (eqStateSpaceY p) r_ε) (Metric.closedBall (eqStateSpaceY p) r_ε))
      (K : ℝ≥0),
      (K : ℝ) < 1 ∧
      ContractingWith K (hsf.restrict (ellipticVarConstOp p ε invDEε) _ _) ∧
      ∃ UBar ∈ Metric.closedBall (eqStateSpaceY p) r_ε,
        Function.IsFixedPt (ellipticVarConstOp p ε invDEε) UBar ∧
        (∀ V ∈ Metric.closedBall (eqStateSpaceY p) r_ε,
          Function.IsFixedPt (ellipticVarConstOp p ε invDEε) V → V = UBar) ∧
        IsClassicalEllipticSteadyStateSol p ε (ellipticVarConstCurve p ε invDEε UBar) ∧
        (∀ x : Domain p.L, ellipticVarConstCurve p ε invDEε UBar x = spaceYToState p UBar x) := by
  intro c₀ C_quad r_ε
  have hMΦ_nn : 0 ≤ M_Φ := zero_le_one.trans hMΦ_one
  have hk_pos : 0 < 2 * p.a + 2 * p.σ / p.b ^ 2 :=
    add_pos (mul_pos zero_lt_two p.ha)
      (div_pos (mul_pos zero_lt_two p.hσ) (sq_pos_of_pos p.hb))
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hfac_pos : 0 < M_Φ * ‖invDEε‖ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hMΦ_nn (norm_nonneg _)) zero_lt_one
  have hC_pos : 0 < C_quad :=
    mul_pos hsq2 (mul_pos (mul_pos hMS_pos hk_pos) hfac_pos)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hMΦ_nn (norm_nonneg _))
  have hdisc_pos : 0 < 1 - 4 * c₀ * C_quad := sub_pos.mpr hΔ
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * c₀ * C_quad) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_le_one : Real.sqrt (1 - 4 * c₀ * C_quad) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans Real.sqrt_one.le
  have hr_nn : 0 ≤ r_ε := div_nonneg (sub_nonneg.mpr hsqrt_le_one) (by positivity)
  have hquad_eq : c₀ + C_quad * r_ε ^ 2 = r_ε := by
    have hsq : Real.sqrt (1 - 4 * c₀ * C_quad) ^ 2 = 1 - 4 * c₀ * C_quad :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [r_ε]
    field_simp [hC_pos.ne']
    ring_nf at hsq ⊢
    rw [hsq]; ring
  obtain ⟨hball_est, hlip_est⟩ := ellipticVarConstOp_ball_estimates p ε invDEε hMΦ_one hMS_pos.le
    hMΦ_bound hMS_bound
  have hsf : MapsTo (ellipticVarConstOp p ε invDEε)
      (Metric.closedBall (eqStateSpaceY p) r_ε) (Metric.closedBall (eqStateSpaceY p) r_ε) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have hsup_le : supStateDist p u (eqState p) ≤ r_ε :=
      (supStateDist_eqState_le_norm p u).trans hu
    have hpt : ∀ x : Domain p.L,
        ‖spaceYToState p (ellipticVarConstOp p ε invDEε u - eqStateSpaceY p) x‖ ≤
          M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
            M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1) * r_ε ^ 2 := fun x ↦ by
      rw [spaceYToState_sub, spaceYToState_eqStateSpaceY]
      have hsq : (supStateDist p u (eqState p)) ^ 2 ≤ r_ε ^ 2 := by
        nlinarith [supStateDist_nonneg p u (eqState p)]
      have hcoeff_nn : 0 ≤ M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1) :=
        mul_nonneg (mul_nonneg hMS_pos.le hk_pos.le) hfac_pos.le
      exact (hball_est u x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hcoeff_nn))
    have hnn_rhs : 0 ≤ M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
        M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1) * r_ε ^ 2 :=
      add_nonneg (mul_nonneg hMΦ_nn (norm_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg hMS_pos.le hk_pos.le) hfac_pos.le) (sq_nonneg r_ε))
    calc ‖ellipticVarConstOp p ε invDEε u - eqStateSpaceY p‖
        ≤ Real.sqrt 2 * (M_Φ * ‖invDEε ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖ +
            M_S * (2 * p.a + 2 * p.σ / p.b ^ 2) * (M_Φ * ‖invDEε‖ + 1) * r_ε ^ 2) :=
          norm_spaceY_le_of_pointwise p _ hnn_rhs hpt
      _ = c₀ + C_quad * r_ε ^ 2 := by dsimp only [c₀, C_quad]; ring
      _ = r_ε := hquad_eq
  let K : ℝ≥0 := ⟨C_quad * r_ε, mul_nonneg hC_pos.le hr_nn⟩
  have hK_lt_one : (K : ℝ) < 1 := by
    change C_quad * r_ε < 1; dsimp only [r_ε]
    have hne : 2 * C_quad ≠ 0 := by positivity
    calc C_quad * ((1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad))
        = (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / 2 := by field_simp [hne]
      _ < 1 := by linarith
  have hcontract : ContractingWith K (hsf.restrict (ellipticVarConstOp p ε invDEε) _ _) := by
    refine ⟨hK_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, K, C_quad]
    exact hlip_est hr_nn u.2 v.2
  obtain ⟨UBar, hUBar_mem, hUBar_fix, _, _⟩ :=
    hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
      (Metric.mem_closedBall_self hr_nn) (edist_ne_top _ _)
  refine ⟨hsf, K, hK_lt_one, hcontract, UBar, hUBar_mem, hUBar_fix, ?_,
    ellipticVarConstCurve_isClassicalSol hric herr hinv hUBar_fix, fun x ↦ ?_⟩
  · intro V hV_mem hV_fix
    exact congrArg Subtype.val (hcontract.fixedPoint_unique' (x := ⟨V, hV_mem⟩)
      (y := ⟨UBar, hUBar_mem⟩) (Subtype.ext hV_fix) (Subtype.ext hUBar_fix))
  · rw [← spaceYToState_ellipticVarConstOp p ε invDEε UBar x, hUBar_fix.eq]

/-! ### Theorem 3.3 (Part 2): Uniform `O(ε)` Convergence `Ū_ε → ū` as `ε → 0⁺` -/

private lemma exists_elliptic_invDE_asymptotics {p : Params} {invDE : State →L[ℝ] State}
    (hinv : IsBoundaryInvertible p invDE) {ε C₁ : ℝ} (hε : 0 < ε) (hC₁ : 0 < C₁)
    (hfundL : ‖ellipticHomFundMat p ε p.L - NormedSpace.exp (p.L • eqJacobianCLM p)‖ ≤ C₁ * ε)
    (hsmall : 2 * ‖invDE‖ * C₁ * ε ≤ 1) :
    ∃ invDEε : State →L[ℝ] State,
      IsEllipticBoundaryInvertible p ε invDEε ∧
      ‖invDEε - invDE‖ ≤ 2 * ‖invDE‖ ^ 2 * C₁ * ε ∧
      ‖invDEε‖ ≤ ‖invDE‖ + 2 * ‖invDE‖ ^ 2 * C₁ * ε ∧
      ‖invDEε‖ ≤ 2 * ‖invDE‖ := by
  let _ : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  set A₀ := matrixToCLM (boundaryMatrix p) - NormedSpace.exp (p.L • eqJacobianCLM p)
  set Aε := matrixToCLM (boundaryMatrix p) - ellipticHomFundMat p ε p.L
  have hdiff : A₀ - Aε = ellipticHomFundMat p ε p.L - NormedSpace.exp (p.L • eqJacobianCLM p) := by
    dsimp only [A₀, Aε]; abel
  set E := invDE * (A₀ - Aε)
  have hE_le : ‖E‖ ≤ 1 / 2 := by
    have h1 : ‖E‖ ≤ ‖invDE‖ * (C₁ * ε) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdiff ▸ hfundL) (norm_nonneg _))
    linarith
  have hU1 : (1 - E) * Ring.inverse (1 - E) = 1 :=
    Ring.mul_inverse_cancel _ (Units.oneSub _ (by linarith)).isUnit
  have hU2 : Ring.inverse (1 - E) * (1 - E) = 1 :=
    Ring.inverse_mul_cancel _ (Units.oneSub _ (by linarith)).isUnit
  set W := Ring.inverse (1 - E)
  have hW_le : ‖W‖ ≤ 2 := by
    have hm1 : W - E * W = 1 := by simpa [sub_mul, one_mul] using hU1
    have hm : W - 1 = E * W := sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq hm1)
    have h3 : ‖E * W‖ ≤ (1 / 2) * ‖W‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _))
    have h4 : ‖W‖ ≤ ‖W - 1‖ + 1 := by
      calc ‖W‖ = ‖(W - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖W - 1‖ + ‖(1 : State →L[ℝ] State)‖ := norm_add_le _ _
        _ = ‖W - 1‖ + 1 := by rw [norm_one]
    rw [hm] at h4; linarith
  have hW_sub : ‖W - 1‖ ≤ 2 * (‖invDE‖ * (C₁ * ε)) := by
    have hm1 : W - E * W = 1 := by simpa [sub_mul, one_mul] using hU1
    have hm : W - 1 = E * W := sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq hm1)
    rw [hm]
    have hE' : ‖E‖ ≤ ‖invDE‖ * (C₁ * ε) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hdiff ▸ hfundL) (norm_nonneg _))
    exact (norm_mul_le _ _).trans ((mul_le_mul hE' hW_le (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  have hAε_eq : Aε = A₀ * (1 - E) := by
    calc Aε = A₀ - (A₀ - Aε) := (sub_sub_cancel A₀ Aε).symm
      _ = A₀ - (A₀ * invDE) * (A₀ - Aε) := by rw [hinv.1, one_mul]
      _ = A₀ * (1 - E) := by dsimp only [E]; noncomm_ring
  have hinv_Aε : invDE * Aε = 1 - E := by
    calc invDE * Aε = invDE * A₀ - invDE * (A₀ - Aε) := by
          dsimp only [Aε, A₀]; noncomm_ring
      _ = 1 - E := by rw [hinv.2]
  refine ⟨W * invDE, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · calc Aε * (W * invDE) = A₀ * ((1 - E) * W) * invDE := by rw [hAε_eq]; simp only [mul_assoc]
      _ = A₀ * invDE := by rw [hU1, mul_one]
      _ = 1 := hinv.1
  · calc (W * invDE) * Aε = W * (invDE * Aε) := mul_assoc _ _ _
      _ = W * (1 - E) := by rw [hinv_Aε]
      _ = 1 := hU2
  · have hsub : W * invDE - invDE = (W - 1) * invDE := by rw [sub_mul, one_mul]
    rw [hsub]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hW_sub (norm_nonneg _)).trans_eq
      (by ring))
  · have hterm : ‖(W - 1) * invDE‖ ≤ 2 * ‖invDE‖ ^ 2 * C₁ * ε :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hW_sub (norm_nonneg _)).trans_eq
        (by ring))
    have htri : ‖W * invDE‖ ≤ ‖invDE‖ + ‖(W - 1) * invDE‖ := by
      calc ‖W * invDE‖ = ‖invDE + (W - 1) * invDE‖ := by
            congr 1; rw [sub_mul, one_mul, add_sub_cancel]
        _ ≤ ‖invDE‖ + ‖(W - 1) * invDE‖ := norm_add_le _ _
    linarith
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hW_le (norm_nonneg _))

private lemma norm_boundaryLayerError_le_half_of_bounds {p : Params} {ε M₀ : ℝ}
    (hric : IsRiccatiSmall p ε) (hM₀ : 1 ≤ M₀)
    (hslowL : ‖NormedSpace.exp (p.L • riccatiSlowOp p ε)‖ ≤ M₀)
    (hfastL : ‖NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ Real.exp (-p.L / (2 * ε)))
    (hfast1 : ‖NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ 1)
    (hsmall : (4 / p.L + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)) * ε ≤ 1 / 2) :
    ‖boundaryLayerError p ε‖ ≤ 1 / 2 := by
  have hε := hric.1
  set b := ‖eqJacobianCLM p‖
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀
  have hEneg_eps : ‖NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ (2 / p.L) * ε := by
    have hpos : 0 < p.L / (2 * ε) := div_pos p.hL (by positivity)
    have hexp1 : p.L / (2 * ε) ≤ Real.exp (p.L / (2 * ε)) := by
      linarith [Real.add_one_le_exp (p.L / (2 * ε))]
    refine hfastL.trans ?_
    rw [show -p.L / (2 * ε) = -(p.L / (2 * ε)) by ring, Real.exp_neg]
    calc (Real.exp (p.L / (2 * ε)))⁻¹ ≤ (p.L / (2 * ε))⁻¹ := inv_anti₀ hpos hexp1
      _ = (2 / p.L) * ε := by field_simp [p.hL.ne', hε.ne']
  have hK_norm : ‖riccatiInvDiff p ε * riccatiSlowOp p ε‖ ≤ 2 * (b + 1) * ε :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_riccatiInvDiff_le hric) (norm_riccatiSlowOp_le hric)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have ht3 : ‖riccatiInvDiff p ε * riccatiSlowOp p ε *
      NormedSpace.exp (p.L • riccatiSlowOp p ε) *
      NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ 2 * (b + 1) * M₀ * ε :=
    (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hK_norm hslowL
      (norm_nonneg _) (by positivity))) hfast1 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [boundaryLayerError_def]
  have h1 := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hEneg_eps hK_norm)) ht3)
  have h24 : (2 / p.L) * ε ≤ (4 / p.L) * ε :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) p.L_nonneg) hε.le
  have hsum : (4 / p.L) * ε + 2 * (b + 1) * ε + 2 * (b + 1) * M₀ * ε =
      (4 / p.L + 2 * (b + 1) * (1 + M₀)) * ε := by ring
  linarith

private lemma ellip_c0_bound {M_B C₁ K_inv inv_norm v0_norm c0_norm c0ε_norm ε : ℝ}
    (hMB : 0 ≤ M_B) (hC₁ : 0 ≤ C₁) (hKinv : 0 ≤ K_inv) (hv0 : 0 ≤ v0_norm)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc0 : c0_norm ≤ inv_norm * v0_norm)
    (hc0ε : c0ε_norm ≤ c0_norm + K_inv * ε * v0_norm) :
    Real.sqrt 2 * ((M_B + C₁ * ε) * c0ε_norm) ≤
      Real.sqrt 2 * (M_B * c0_norm) +
        Real.sqrt 2 * (C₁ * (inv_norm * v0_norm) + M_B * (K_inv * v0_norm) +
          C₁ * (K_inv * v0_norm)) * ε := by
  have hprod : (M_B + C₁ * ε) * c0ε_norm ≤
      (M_B + C₁ * ε) * (c0_norm + K_inv * ε * v0_norm) :=
    mul_le_mul_of_nonneg_left hc0ε (by positivity)
  have he2 : ε ^ 2 ≤ ε := by nlinarith
  have ht1 : C₁ * ε * c0_norm ≤ C₁ * (inv_norm * v0_norm) * ε := by
    calc C₁ * ε * c0_norm = C₁ * c0_norm * ε := by ring
      _ ≤ C₁ * (inv_norm * v0_norm) * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 hC₁) hε.le
  have ht2 : C₁ * K_inv * v0_norm * ε ^ 2 ≤ C₁ * (K_inv * v0_norm) * ε := by
    have := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ C₁ * K_inv * v0_norm)
    linarith
  have halg : (M_B + C₁ * ε) * (c0_norm + K_inv * ε * v0_norm) ≤
      M_B * c0_norm +
        (C₁ * (inv_norm * v0_norm) + M_B * (K_inv * v0_norm) + C₁ * (K_inv * v0_norm)) * ε := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left (hprod.trans halg) (Real.sqrt_nonneg 2)).trans_eq (by ring)

private lemma ellip_Cquad_bound {M_B L C₁ C_S K_inv k_rem inv_norm invε_norm ε : ℝ}
    (hMB : 0 ≤ M_B) (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hCS : 0 ≤ C_S) (hKinv : 0 ≤ K_inv)
    (hk : 0 ≤ k_rem) (hinv : 0 ≤ inv_norm)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hinvε : invε_norm ≤ inv_norm + K_inv * ε) :
    Real.sqrt 2 * ((M_B * L + C_S * ε) * k_rem * ((M_B + C₁ * ε) * invε_norm + 1)) ≤
      Real.sqrt 2 * (L * k_rem * M_B * (M_B * inv_norm + 1)) +
        Real.sqrt 2 * k_rem *
          ((C_S * (M_B * inv_norm + 1)) +
           (L * M_B * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv)) +
           (C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv))) * ε := by
  have he2 : ε ^ 2 ≤ ε := by nlinarith
  have hfac1 : (M_B + C₁ * ε) * invε_norm + 1 ≤
      (M_B * inv_norm + 1) + (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv) * ε := by
    have hp := mul_le_mul_of_nonneg_left hinvε (by positivity : 0 ≤ M_B + C₁ * ε)
    have hsq : C₁ * K_inv * ε ^ 2 ≤ C₁ * K_inv * ε :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    nlinarith
  have hfac2 : (M_B * L + C_S * ε) * ((M_B + C₁ * ε) * invε_norm + 1) ≤
      (M_B * L) * (M_B * inv_norm + 1) +
        ((C_S * (M_B * inv_norm + 1)) +
         (L * M_B * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv)) +
         (C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv))) * ε := by
    have hp := mul_le_mul_of_nonneg_left hfac1 (by positivity : 0 ≤ M_B * L + C_S * ε)
    have hsq : C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv) * ε ^ 2 ≤
        C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv) * ε :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hfac2 (mul_nonneg (Real.sqrt_nonneg 2) hk)
  calc Real.sqrt 2 * ((M_B * L + C_S * ε) * k_rem * ((M_B + C₁ * ε) * invε_norm + 1))
      = Real.sqrt 2 * k_rem * ((M_B * L + C_S * ε) * ((M_B + C₁ * ε) * invε_norm + 1)) := by ring
    _ ≤ Real.sqrt 2 * k_rem *
          ((M_B * L) * (M_B * inv_norm + 1) +
            ((C_S * (M_B * inv_norm + 1)) +
             (L * M_B * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv)) +
             (C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv))) * ε) := hmul
    _ = Real.sqrt 2 * (L * k_rem * M_B * (M_B * inv_norm + 1)) +
          Real.sqrt 2 * k_rem *
            ((C_S * (M_B * inv_norm + 1)) +
             (L * M_B * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv)) +
             (C_S * (C₁ * inv_norm + M_B * K_inv + C₁ * K_inv))) * ε := by ring

private lemma norm_ellipticVarConstOp_sub_steadyVarConstOp_le (p : Params)
    {ε M_B C₁ C_S K_inv r' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hMB : 1 ≤ M_B)
    (hC₁ : 0 < C₁) (hCS : 0 < C_S) (hKinv : 0 ≤ K_inv) (hr' : 0 ≤ r')
    {invDE invDEε : State →L[ℝ] State}
    (hinv_sub : ‖invDEε - invDE‖ ≤ K_inv * ε) (hinv_le : ‖invDEε‖ ≤ 2 * ‖invDE‖)
    (hfund_err : ∀ x ∈ Icc (0 : ℝ) p.L,
      ‖ellipticHomFundMat p ε x - NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ C₁ * ε)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (hgreen_err : ∀ {g : ℝ → State}, Continuous g → ∀ {M_g : ℝ}, 0 ≤ M_g →
      (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
      ∀ x ∈ Icc (0 : ℝ) p.L,
        ‖ellipticInhomGreen p ε g x -
          ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
          C_S * ε * M_g)
    {u : SpaceY p.L} (hu : u ∈ Metric.closedBall (eqStateSpaceY p) r') :
    let v₀ := (1 - matrixToCLM (boundaryMatrix p)) (eqState p)
    let M_g := (2 * p.a + 2 * p.σ / p.b ^ 2) * r' ^ 2
    ‖ellipticVarConstOp p ε invDEε u - steadyVarConstOp p invDE u‖ ≤
      Real.sqrt 2 *
        (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖) +
          C_S * M_g +
          (C₁ * (‖invDE‖ * (M_B * p.L * M_g)) +
            M_B * (K_inv * (M_B * p.L * M_g)) +
            C₁ * (K_inv * (M_B * p.L * M_g)) +
            (M_B + C₁) * (2 * ‖invDE‖ * (C_S * M_g)))) * ε := by
  intro v₀ M_g
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_nn : 0 ≤ k_rem :=
    add_nonneg (mul_nonneg zero_le_two p.ha.le)
      (div_nonneg (mul_nonneg zero_le_two p.hσ.le) (sq_nonneg p.b))
  have hMg_nn : 0 ≤ M_g := mul_nonneg hk_nn (sq_nonneg r')
  have hu_dist : ‖u - eqStateSpaceY p‖ ≤ r' := by simpa [dist_eq_norm] using hu
  have hrem_bd : ∀ y ∈ Icc (0 : ℝ) p.L, ‖remIntegrand p u y‖ ≤ M_g := fun y _ ↦ by
    have hpt : ‖spaceYToState p u (clampDomain p y) - eqState p‖ ≤ r' := by
      rw [← spaceYToState_eqStateSpaceY p (clampDomain p y), ← spaceYToState_sub]
      exact (norm_spaceYToState_le p _ _).trans hu_dist
    have habs : |‖spaceYToState p u (clampDomain p y) - eqState p‖| ≤ |r'| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr']; exact hpt
    exact (norm_nonlinearRemainder_le p (eqState p) _).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) hk_nn)
  set I_red : ℝ → State := fun x ↦
    ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)
  have hIred_bd : ∀ x ∈ Icc (0 : ℝ) p.L, ‖I_red x‖ ≤ M_B * p.L * M_g := fun x hx ↦ by
    have hbnd : ∀ y ∈ uIoc 0 x,
        ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (remIntegrand p u y)‖ ≤ M_B * M_g :=
      fun y hy ↦ by
        rw [uIoc_of_le hx.1] at hy
        exact (le_opNorm _ _).trans (mul_le_mul
          (hMB_bound (x - y) (sub_nonneg.mpr hy.2) (by linarith [hy.1, hx.2]))
          (hrem_bd y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) hMB_nn)
    calc ‖I_red x‖ ≤ (M_B * M_g) * |x - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      _ = (M_B * M_g) * x := by rw [sub_zero, abs_of_nonneg hx.1]
      _ ≤ (M_B * M_g) * p.L := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hMB_nn hMg_nn)
      _ = M_B * p.L * M_g := by ring
  have hbilin : ∀ {Aε A₀ Bε B₀ : State →L[ℝ] State} {wε w₀ : State}
      {CA MA CB MB Cw Mw : ℝ},
      0 ≤ CA → 0 ≤ MA → 0 ≤ CB → 0 ≤ MB → 0 ≤ Cw → 0 ≤ Mw →
      ‖Aε - A₀‖ ≤ CA * ε → ‖A₀‖ ≤ MA →
      ‖Bε - B₀‖ ≤ CB * ε → ‖B₀‖ ≤ MB → ‖Bε‖ ≤ 2 * MB →
      ‖wε - w₀‖ ≤ Cw * ε → ‖w₀‖ ≤ Mw →
      ‖Aε (Bε wε) - A₀ (B₀ w₀)‖ ≤
        (CA * (MB * Mw) + MA * (CB * Mw) + CA * (CB * Mw) +
          (MA + CA) * (2 * MB * Cw)) * ε := by
    intro Aε A₀ Bε B₀ wε w₀ CA MA CB MB Cw Mw
      hCA hMA hCB hMB' hCw hMw hA hA0 hB hB0 hBε hw hw0
    have hAε : ‖Aε‖ ≤ MA + CA := by
      have h1 : ‖Aε - A₀‖ ≤ CA := hA.trans (mul_le_of_le_one_right hCA hε1)
      calc ‖Aε‖ = ‖A₀ + (Aε - A₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖A₀‖ + ‖Aε - A₀‖ := norm_add_le _ _
        _ ≤ MA + CA := add_le_add hA0 h1
    have hsplit : Aε (Bε wε) - A₀ (B₀ w₀) =
        ((Aε - A₀) (B₀ w₀) + A₀ ((Bε - B₀) w₀) + (Aε - A₀) ((Bε - B₀) w₀)) +
          Aε (Bε (wε - w₀)) := by
      simp only [sub_apply, map_sub]; abel
    rw [hsplit]
    have ht1 : ‖(Aε - A₀) (B₀ w₀)‖ ≤ CA * (MB * Mw) * ε :=
      (le_opNorm _ _).trans ((mul_le_mul hA ((le_opNorm _ _).trans (mul_le_mul hB0 hw0
        (norm_nonneg _) hMB')) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht2 : ‖A₀ ((Bε - B₀) w₀)‖ ≤ MA * (CB * Mw) * ε :=
      (le_opNorm _ _).trans ((mul_le_mul hA0 ((le_opNorm _ _).trans (mul_le_mul hB hw0
        (norm_nonneg _) (by positivity))) (norm_nonneg _) hMA).trans_eq (by ring))
    have ht3 : ‖(Aε - A₀) ((Bε - B₀) w₀)‖ ≤ CA * (CB * Mw) * ε := by
      have hB1 : ‖Bε - B₀‖ ≤ CB := hB.trans (mul_le_of_le_one_right hCB hε1)
      exact (le_opNorm _ _).trans ((mul_le_mul hA ((le_opNorm _ _).trans (mul_le_mul hB1 hw0
        (norm_nonneg _) hCB)) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht4 : ‖Aε (Bε (wε - w₀))‖ ≤ (MA + CA) * (2 * MB * Cw) * ε :=
      (le_opNorm _ _).trans ((mul_le_mul hAε ((le_opNorm _ _).trans (mul_le_mul hBε hw
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
    linarith
  let C_tot := C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖) +
    C_S * M_g +
    (C₁ * (‖invDE‖ * (M_B * p.L * M_g)) +
      M_B * (K_inv * (M_B * p.L * M_g)) +
      C₁ * (K_inv * (M_B * p.L * M_g)) +
      (M_B + C₁) * (2 * ‖invDE‖ * (C_S * M_g)))
  have hCtot_nn : 0 ≤ C_tot := by
    have : 0 ≤ M_B * p.L * M_g := mul_nonneg (mul_nonneg hMB_nn p.L_nonneg) hMg_nn
    dsimp only [C_tot]; positivity
  refine (norm_spaceY_le_of_pointwise p _ (mul_nonneg hCtot_nn hε.le) fun x ↦ ?_).trans
    (le_of_eq (by dsimp only [C_tot]; ring))
  rw [spaceYToState_sub, spaceYToState_ellipticVarConstOp, spaceYToState_steadyVarConstOp]
  have hsplit_x : ellipticVarConstCurve p ε invDEε u x - varConstCurve p invDE u x =
      (ellipticHomFundMat p ε x (invDEε v₀) -
        NormedSpace.exp ((x : ℝ) • eqJacobianCLM p) (invDE v₀)) +
      (ellipticInhomGreen p ε (remIntegrand p u) x - I_red x) +
      (ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L)) -
        NormedSpace.exp ((x : ℝ) • eqJacobianCLM p) (invDE (I_red p.L))) := by
    dsimp only [ellipticVarConstCurve, v₀, I_red]; rw [varConstCurve_def]; abel
  rw [hsplit_x]
  have hterm1 : ‖ellipticHomFundMat p ε x (invDEε v₀) -
      NormedSpace.exp ((x : ℝ) • eqJacobianCLM p) (invDE v₀)‖ ≤
      (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖)) * ε := by
    have h0 : ‖(v₀ : State) - v₀‖ ≤ 0 * ε := by simp
    have hb1 := hbilin (Aε := ellipticHomFundMat p ε x)
      (A₀ := NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)) (Bε := invDEε) (B₀ := invDE)
      (wε := v₀) (w₀ := v₀) (CA := C₁) (MA := M_B) (CB := K_inv) (MB := ‖invDE‖)
      (Cw := 0) (Mw := ‖v₀‖) hC₁.le hMB_nn hKinv (norm_nonneg _) le_rfl (norm_nonneg _)
      (hfund_err x x.2) (hMB_bound x x.2.1 x.2.2) hinv_sub le_rfl hinv_le h0 le_rfl
    linarith
  have hterm2 : ‖ellipticInhomGreen p ε (remIntegrand p u) x - I_red x‖ ≤ C_S * M_g * ε := by
    have h1 := hgreen_err (continuous_remIntegrand_elliptic p u) hMg_nn hrem_bd x x.2
    linarith
  have hterm3 : ‖ellipticHomFundMat p ε x (invDEε (ellipticInhomGreen p ε (remIntegrand p u) p.L)) -
      NormedSpace.exp ((x : ℝ) • eqJacobianCLM p) (invDE (I_red p.L))‖ ≤
      (C₁ * (‖invDE‖ * (M_B * p.L * M_g)) + M_B * (K_inv * (M_B * p.L * M_g)) +
        C₁ * (K_inv * (M_B * p.L * M_g)) + (M_B + C₁) * (2 * ‖invDE‖ * (C_S * M_g))) * ε := by
    have hL_err : ‖ellipticInhomGreen p ε (remIntegrand p u) p.L - I_red p.L‖ ≤
        (C_S * M_g) * ε := by
      have h1 := hgreen_err (continuous_remIntegrand_elliptic p u) hMg_nn hrem_bd p.L
        (right_mem_Icc.mpr p.L_nonneg)
      linarith
    have hMw_nn : 0 ≤ M_B * p.L * M_g := mul_nonneg (mul_nonneg hMB_nn p.L_nonneg) hMg_nn
    exact hbilin (Aε := ellipticHomFundMat p ε x)
      (A₀ := NormedSpace.exp ((x : ℝ) • eqJacobianCLM p)) (Bε := invDEε) (B₀ := invDE)
      (wε := ellipticInhomGreen p ε (remIntegrand p u) p.L) (w₀ := I_red p.L)
      (CA := C₁) (MA := M_B) (CB := K_inv) (MB := ‖invDE‖)
      (Cw := C_S * M_g) (Mw := M_B * p.L * M_g)
      hC₁.le hMB_nn hKinv (norm_nonneg _) (mul_nonneg hCS.le hMg_nn) hMw_nn
      (hfund_err x x.2) (hMB_bound x x.2.1 x.2.2) hinv_sub le_rfl hinv_le hL_err
      (hIred_bd p.L (right_mem_Icc.mpr p.L_nonneg))
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hterm1 hterm2)) hterm3)
  linarith

private lemma ellip_margin_bounds {c₀ C_quad S_c S_C s r r' c₀ε C_quadε ε : ℝ}
    (hc₀ : 0 ≤ c₀) (hC : 0 < C_quad) (hSc : 0 ≤ S_c) (hSC : 0 < S_C)
    (hs : 0 < s) (hs_sq : s ^ 2 = 1 - 4 * c₀ * C_quad) (hr' : 0 < r')
    (hquad_r : c₀ + C_quad * r ^ 2 = r) (hr'_def : r' = r + s / (2 * C_quad))
    (h1_2Cr : 1 - 2 * C_quad * r = s)
    (hCε_pos : 0 < C_quadε)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc₀ε_le : c₀ε ≤ c₀ + S_c * ε) (hCε_le : C_quadε ≤ C_quad + S_C * ε)
    (hδ1 : ε ≤ (1 - 4 * c₀ * C_quad) / (8 * (c₀ * S_C + S_c * C_quad + S_c * S_C) + 1))
    (hδ2 : ε ≤ (1 / 4) / (S_C * r' + 1))
    (hδ3 : ε ≤ (s ^ 2 / (8 * C_quad)) / (S_c + S_C * r' ^ 2 + 1)) :
    4 * c₀ε * C_quadε < 1 ∧
    C_quadε * r' ≤ 3 / 4 ∧
    (1 - Real.sqrt (1 - 4 * c₀ε * C_quadε)) / (2 * C_quadε) ≤ r' := by
  have he2 : ε ^ 2 ≤ ε := by nlinarith
  have hΔε : 4 * c₀ε * C_quadε < 1 := by
    have hprod : c₀ε * C_quadε ≤ (c₀ + S_c * ε) * (C_quad + S_C * ε) :=
      mul_le_mul hc₀ε_le hCε_le hCε_pos.le (by positivity)
    have hlin : (c₀ * S_C + S_c * C_quad + S_c * S_C) * ε ≤ (1 - 4 * c₀ * C_quad) / 8 := by
      have hpos : 0 < 8 * (c₀ * S_C + S_c * C_quad + S_c * S_C) + 1 := by positivity
      have h1 := (le_div_iff₀ hpos).mp hδ1
      nlinarith
    have hsq_term : S_c * S_C * ε ^ 2 ≤ S_c * S_C * ε :=
      mul_le_mul_of_nonneg_left he2 (by positivity)
    nlinarith
  have hCε_r' : C_quadε * r' ≤ 3 / 4 := by
    have hpos : 0 < S_C * r' + 1 := by positivity
    have h1 := (le_div_iff₀ hpos).mp hδ2
    have h2 : C_quadε * r' ≤ (C_quad + S_C * ε) * r' :=
      mul_le_mul_of_nonneg_right hCε_le hr'.le
    have hCr'_eq : C_quad * r' = 1 / 2 := by
      rw [hr'_def]
      have hne : 2 * C_quad ≠ 0 := by positivity
      calc C_quad * (r + s / (2 * C_quad))
          = (2 * C_quad * r + s) / 2 := by field_simp [hne]
        _ = 1 / 2 := by linarith
    nlinarith
  have hrε_le_r' : (1 - Real.sqrt (1 - 4 * c₀ε * C_quadε)) / (2 * C_quadε) ≤ r' := by
    set r_ε := (1 - Real.sqrt (1 - 4 * c₀ε * C_quadε)) / (2 * C_quadε)
    have hdiscε : 0 < 1 - 4 * c₀ε * C_quadε := sub_pos.mpr hΔε
    have hquadε : c₀ε + C_quadε * r_ε ^ 2 = r_ε := by
      have hsq := Real.sq_sqrt hdiscε.le
      dsimp only [r_ε]; field_simp [hCε_pos.ne']; ring_nf at hsq ⊢; rw [hsq]; ring
    have hgap_r' : r' - (c₀ + C_quad * r' ^ 2) = s ^ 2 / (4 * C_quad) := by
      have h4C : 4 * C_quad ≠ 0 := by positivity
      have h2C : 2 * C_quad ≠ 0 := by positivity
      have h_alg : (r + s / (2 * C_quad)) - (c₀ + C_quad * (r + s / (2 * C_quad)) ^ 2) =
          (r - (c₀ + C_quad * r ^ 2)) + s / (2 * C_quad) * (1 - 2 * C_quad * r) -
            C_quad * (s / (2 * C_quad)) ^ 2 := by ring
      rw [hr'_def, h_alg, hquad_r, sub_self, zero_add, h1_2Cr]
      field_simp [h4C]; ring
    have hself_r' : c₀ε + C_quadε * r' ^ 2 ≤ r' := by
      have hpos : 0 < S_c + S_C * r' ^ 2 + 1 := by positivity
      have h1 := (le_div_iff₀ hpos).mp hδ3
      have h2 : c₀ε + C_quadε * r' ^ 2 ≤ (c₀ + S_c * ε) + (C_quad + S_C * ε) * r' ^ 2 :=
        add_le_add hc₀ε_le (mul_le_mul_of_nonneg_right hCε_le (sq_nonneg r'))
      have hs_half : s ^ 2 / (8 * C_quad) ≤ s ^ 2 / (4 * C_quad) :=
        div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
      nlinarith
    by_contra hgt; push Not at hgt
    have hCrε_lt : C_quadε * r_ε < 1 / 2 := by
      dsimp only [r_ε]
      have hne : 2 * C_quadε ≠ 0 := by positivity
      have hsq_pos : 0 < Real.sqrt (1 - 4 * c₀ε * C_quadε) := Real.sqrt_pos.mpr hdiscε
      calc C_quadε * ((1 - Real.sqrt (1 - 4 * c₀ε * C_quadε)) / (2 * C_quadε))
          = (1 - Real.sqrt (1 - 4 * c₀ε * C_quadε)) / 2 := by field_simp [hne]
        _ < 1 / 2 := by linarith
    have hCr'_lt : C_quadε * r' < 1 / 2 :=
      (mul_lt_mul_of_pos_left hgt hCε_pos).trans hCrε_lt
    have hsum_eq : C_quadε * (r_ε + r') = C_quadε * r_ε + C_quadε * r' := by ring
    have hsum_lt : C_quadε * (r_ε + r') < 1 := by linarith
    have hdiff_pos : 0 < r_ε - r' := sub_pos.mpr hgt
    have hsub_le : r_ε - r' ≤ (C_quadε * (r_ε + r')) * (r_ε - r') := by
      calc r_ε - r' ≤ (c₀ε + C_quadε * r_ε ^ 2) - (c₀ε + C_quadε * r' ^ 2) := by linarith
        _ = (C_quadε * (r_ε + r')) * (r_ε - r') := by ring
    have hstrict := mul_lt_mul_of_pos_right hsum_lt hdiff_pos
    linarith
  exact ⟨hΔε, hCε_r', hrε_le_r'⟩

private lemma ellipticSteadyState_eps_step (p : Params) (invDE : State →L[ℝ] State)
    (hinv : IsBoundaryInvertible p invDE)
    {M_B C₁ C_S s r r' ε : ℝ} (hMB_one : 1 ≤ M_B) (hC₁ : 0 < C₁) (hCS : 0 < C_S)
    (hs_pos : 0 < s)
    (hs_sq : s ^ 2 =
      1 - 4 * (Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)) *
        (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))))
    (hr'_pos : 0 < r') (hr_lt_r' : r < r')
    (hquad_r : Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖) +
      (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))) *
        r ^ 2 = r)
    (hr'_def : r' =
      r + s / (2 * (Real.sqrt 2 *
        (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1)))))
    (h1_2Cr :
      1 - 2 * (Real.sqrt 2 *
        (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))) * r = s)
    (hε : 0 < ε) (hε_unit : ε ≤ 1)
    (hric : IsRiccatiSmall p ε) (herr_half : ‖boundaryLayerError p ε‖ ≤ 1 / 2)
    (h2inv : 2 * ‖invDE‖ * C₁ * ε ≤ 1)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (hfund_err : ∀ x ∈ Icc (0 : ℝ) p.L,
      ‖ellipticHomFundMat p ε x - NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ C₁ * ε)
    (hgreen_err : ∀ {g : ℝ → State}, Continuous g → ∀ {M_g : ℝ}, 0 ≤ M_g →
      (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
      ∀ x ∈ Icc (0 : ℝ) p.L,
        ‖ellipticInhomGreen p ε g x -
          ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
          C_S * ε * M_g)
    {uBar : SpaceY p.L} (huBar_mem : uBar ∈ Metric.closedBall (eqStateSpaceY p) r)
    (huBar_fix : Function.IsFixedPt (steadyVarConstOp p invDE) uBar)
    (hδ1 :
      let c₀ := Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)
      let C_quad :=
        Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))
      let K_inv := 2 * ‖invDE‖ ^ 2 * C₁
      let v₀ := (1 - matrixToCLM (boundaryMatrix p)) (eqState p)
      let S_c :=
        Real.sqrt 2 * (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖))
      let S_C := Real.sqrt 2 * (2 * p.a + 2 * p.σ / p.b ^ 2) *
        ((C_S * (M_B * ‖invDE‖ + 1)) +
         (p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)) +
         (C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)))
      ε ≤ (1 - 4 * c₀ * C_quad) / (8 * (c₀ * S_C + S_c * C_quad + S_c * S_C) + 1))
    (hδ2 : let K_inv := 2 * ‖invDE‖ ^ 2 * C₁
      let S_C := Real.sqrt 2 * (2 * p.a + 2 * p.σ / p.b ^ 2) *
        ((C_S * (M_B * ‖invDE‖ + 1)) +
         (p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)) +
         (C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)))
      ε ≤ (1 / 4) / (S_C * r' + 1))
    (hδ3 :
      let C_quad :=
        Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))
      let K_inv := 2 * ‖invDE‖ ^ 2 * C₁
      let v₀ := (1 - matrixToCLM (boundaryMatrix p)) (eqState p)
      let S_c :=
        Real.sqrt 2 * (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖))
      let S_C := Real.sqrt 2 * (2 * p.a + 2 * p.σ / p.b ^ 2) *
        ((C_S * (M_B * ‖invDE‖ + 1)) +
         (p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)) +
         (C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)))
      ε ≤ (s ^ 2 / (8 * C_quad)) / (S_c + S_C * r' ^ 2 + 1)) :
    let v₀ := (1 - matrixToCLM (boundaryMatrix p)) (eqState p)
    let K_inv := 2 * ‖invDE‖ ^ 2 * C₁
    let M_g_bar := (2 * p.a + 2 * p.σ / p.b ^ 2) * r' ^ 2
    let C_op := Real.sqrt 2 *
      (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖) +
        C_S * M_g_bar +
        (C₁ * (‖invDE‖ * (M_B * p.L * M_g_bar)) +
          M_B * (K_inv * (M_B * p.L * M_g_bar)) +
          C₁ * (K_inv * (M_B * p.L * M_g_bar)) +
          (M_B + C₁) * (2 * ‖invDE‖ * (C_S * M_g_bar))))
    ∃ invDEε : State →L[ℝ] State,
      IsEllipticBoundaryInvertible p ε invDEε ∧
      ∃ UBarε : SpaceY p.L,
        Function.IsFixedPt (ellipticVarConstOp p ε invDEε) UBarε ∧
        IsClassicalEllipticSteadyStateSol p ε
          (ellipticVarConstCurve p ε invDEε UBarε) ∧
        ‖UBarε - uBar‖ ≤ (4 * C_op + 1) * ε := by
  intro v₀ K_inv M_g_bar C_op
  have := p.hL
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB_one
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_pos : 0 < k_rem :=
    add_pos (mul_pos zero_lt_two p.ha)
      (div_pos (mul_pos zero_lt_two p.hσ) (sq_pos_of_pos p.hb))
  let c₀ := Real.sqrt 2 * (M_B * ‖invDE v₀‖)
  let C_quad := Real.sqrt 2 * (p.L * k_rem * M_B * (M_B * ‖invDE‖ + 1))
  have hfac_B : 0 < M_B * ‖invDE‖ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hMB_nn (norm_nonneg _)) zero_lt_one
  have hC_pos : 0 < C_quad :=
    mul_pos hsq2 (mul_pos (mul_pos (mul_pos p.hL hk_pos) (zero_lt_one.trans_le hMB_one)) hfac_B)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hMB_nn (norm_nonneg _))
  have hKinv_pos : 0 ≤ K_inv := by dsimp only [K_inv]; positivity
  let S_c := Real.sqrt 2 * (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) +
    C₁ * (K_inv * ‖v₀‖))
  let S_C := Real.sqrt 2 * k_rem *
    ((C_S * (M_B * ‖invDE‖ + 1)) +
     (p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)) +
     (C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)))
  have hSc_nn : 0 ≤ S_c := by
    have : 0 ≤ C₁ * (‖invDE‖ * ‖v₀‖) := by positivity
    have : 0 ≤ M_B * (K_inv * ‖v₀‖) := by positivity
    have : 0 ≤ C₁ * (K_inv * ‖v₀‖) := by positivity
    dsimp only [S_c]; positivity
  have hSC_pos : 0 < S_C := by
    have ht1 : 0 < C_S * (M_B * ‖invDE‖ + 1) := mul_pos hCS hfac_B
    have ht2 : 0 ≤ p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv) := by positivity
    have ht3 : 0 ≤ C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv) := by positivity
    dsimp only [S_C]; positivity
  obtain ⟨invDEε, hinvε, hinvε_sub, hinvε_norm, hinvε_2⟩ :=
    exists_elliptic_invDE_asymptotics hinv hε hC₁
      (hfund_err p.L (right_mem_Icc.mpr p.L_nonneg)) h2inv
  let M_Φ := M_B + C₁ * ε
  let M_S := M_B * p.L + C_S * ε
  have hMΦ_one : 1 ≤ M_Φ := by dsimp only [M_Φ]; linarith [mul_nonneg hC₁.le hε.le]
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; positivity
  have hMΦ_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖ellipticHomFundMat p ε x‖ ≤ M_Φ :=
    fun x hx0 hxL ↦ by
      calc ‖ellipticHomFundMat p ε x‖
          = ‖NormedSpace.exp (x • eqJacobianCLM p) +
              (ellipticHomFundMat p ε x - NormedSpace.exp (x • eqJacobianCLM p))‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖NormedSpace.exp (x • eqJacobianCLM p)‖ +
              ‖ellipticHomFundMat p ε x - NormedSpace.exp (x • eqJacobianCLM p)‖ :=
            norm_add_le _ _
        _ ≤ M_Φ := add_le_add (hMB_bound x hx0 hxL) (hfund_err x ⟨hx0, hxL⟩)
  have hMS_bound : ∀ {g : ℝ → State}, Continuous g → ∀ {M_g : ℝ}, 0 ≤ M_g →
      (∀ y ∈ Icc (0 : ℝ) p.L, ‖g y‖ ≤ M_g) →
      ∀ x ∈ Icc (0 : ℝ) p.L, ‖ellipticInhomGreen p ε g x‖ ≤ M_S * M_g :=
    fun {g} hg {M_g} hMg hg_bd x hx ↦ by
      have hred : ‖∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤
          M_B * p.L * M_g := by
        have hbnd : ∀ y ∈ uIoc 0 x,
            ‖NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ ≤ M_B * M_g := fun y hy ↦ by
          rw [uIoc_of_le hx.1] at hy
          exact (le_opNorm _ _).trans (mul_le_mul
            (hMB_bound (x - y) (sub_nonneg.mpr hy.2) (by linarith [hy.1, hx.2]))
            (hg_bd y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) hMB_nn)
        calc ‖∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖
            ≤ (M_B * M_g) * |x - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbnd
          _ = (M_B * M_g) * x := by rw [sub_zero, abs_of_nonneg hx.1]
          _ ≤ (M_B * M_g) * p.L := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hMB_nn hMg)
          _ = M_B * p.L * M_g := by ring
      have herr_g := hgreen_err hg hMg hg_bd x hx
      calc ‖ellipticInhomGreen p ε g x‖
          = ‖(ellipticInhomGreen p ε g x -
              ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)) +
            ∫ y in (0 : ℝ)..x, NormedSpace.exp ((x - y) • eqJacobianCLM p) (g y)‖ := by
            rw [sub_add_cancel]
        _ ≤ C_S * ε * M_g + M_B * p.L * M_g :=
            (norm_add_le _ _).trans (add_le_add herr_g hred)
        _ = M_S * M_g := by dsimp only [M_S]; ring
  let c₀ε := Real.sqrt 2 * (M_Φ * ‖invDEε v₀‖)
  let C_quadε := Real.sqrt 2 * (M_S * k_rem * (M_Φ * ‖invDEε‖ + 1))
  have hCε_pos : 0 < C_quadε := by
    have : 0 < M_Φ * ‖invDEε‖ + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans hMΦ_one) (norm_nonneg _)) zero_lt_one
    dsimp only [C_quadε]; positivity
  have hc₀ε_le : c₀ε ≤ c₀ + S_c * ε := by
    have hv1 : ‖(invDEε - invDE) v₀‖ ≤ K_inv * ε * ‖v₀‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hinvε_sub (norm_nonneg _))
    have hv2 : ‖invDEε v₀‖ ≤ ‖invDE v₀‖ + ‖(invDEε - invDE) v₀‖ := by
      calc ‖invDEε v₀‖ = ‖invDE v₀ + (invDEε - invDE) v₀‖ := by
            congr 1; rw [sub_apply, add_sub_cancel]
        _ ≤ ‖invDE v₀‖ + ‖(invDEε - invDE) v₀‖ := norm_add_le _ _
    have hv : ‖invDEε v₀‖ ≤ ‖invDE v₀‖ + K_inv * ε * ‖v₀‖ := by linarith
    exact ellip_c0_bound hMB_nn hC₁.le hKinv_pos (norm_nonneg _) hε hε_unit
      (le_opNorm _ _) hv
  have hCε_le : C_quadε ≤ C_quad + S_C * ε :=
    ellip_Cquad_bound hMB_nn p.L_nonneg hC₁.le hCS.le hKinv_pos hk_pos.le
      (norm_nonneg _) hε hε_unit hinvε_norm
  obtain ⟨hΔε, hCε_r', hrε_le_r'⟩ :=
    ellip_margin_bounds hc₀_nn hC_pos hSc_nn hSC_pos hs_pos hs_sq hr'_pos hquad_r hr'_def h1_2Cr
      hCε_pos hε hε_unit hc₀ε_le hCε_le hδ1 hδ2 hδ3
  obtain ⟨_, _, _, _, UBarε, hUBarε_mem, hUBarε_fix, _, hUBarε_sol, _⟩ :=
    existsUnique_ellipticSteadyState_near_eq p hric herr_half invDEε hinvε
      hMΦ_one hMS_pos hMΦ_bound hMS_bound hΔε
  have hUBarε_r' : UBarε ∈ Metric.closedBall (eqStateSpaceY p) r' :=
    Metric.closedBall_subset_closedBall hrε_le_r' hUBarε_mem
  have huBar_r' : uBar ∈ Metric.closedBall (eqStateSpaceY p) r' :=
    Metric.closedBall_subset_closedBall hr_lt_r'.le huBar_mem
  have hlip_r' : ‖ellipticVarConstOp p ε invDEε UBarε - ellipticVarConstOp p ε invDEε uBar‖ ≤
      (3 / 4) * ‖UBarε - uBar‖ := by
    have h1 := (ellipticVarConstOp_ball_estimates p ε invDEε hMΦ_one hMS_pos.le
      hMΦ_bound hMS_bound).2 hr'_pos.le hUBarε_r' huBar_r'
    have hcoeff : Real.sqrt 2 * (M_S * k_rem * (M_Φ * ‖invDEε‖ + 1)) * r' ≤ 3 / 4 := by
      calc Real.sqrt 2 * (M_S * k_rem * (M_Φ * ‖invDEε‖ + 1)) * r'
          = C_quadε * r' := by dsimp only [C_quadε]
        _ ≤ 3 / 4 := hCε_r'
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have hop_err :=
    norm_ellipticVarConstOp_sub_steadyVarConstOp_le p hε hε_unit hMB_one hC₁ hCS
      hKinv_pos hr'_pos.le hinvε_sub hinvε_2 hfund_err hMB_bound hgreen_err huBar_r'
  have htri : ‖UBarε - uBar‖ ≤ (3 / 4) * ‖UBarε - uBar‖ + C_op * ε := by
    calc ‖UBarε - uBar‖
        = ‖ellipticVarConstOp p ε invDEε UBarε - steadyVarConstOp p invDE uBar‖ := by
          rw [hUBarε_fix.eq, huBar_fix.eq]
      _ = ‖(ellipticVarConstOp p ε invDEε UBarε - ellipticVarConstOp p ε invDEε uBar) +
            (ellipticVarConstOp p ε invDEε uBar - steadyVarConstOp p invDE uBar)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖ellipticVarConstOp p ε invDEε UBarε - ellipticVarConstOp p ε invDEε uBar‖ +
            ‖ellipticVarConstOp p ε invDEε uBar - steadyVarConstOp p invDE uBar‖ :=
          norm_add_le _ _
      _ ≤ (3 / 4) * ‖UBarε - uBar‖ + C_op * ε := add_le_add hlip_r' hop_err
  have hCconv_eq : (4 * C_op + 1) * ε = 4 * C_op * ε + ε := by ring
  refine ⟨invDEε, hinvε, UBarε, hUBarε_fix, hUBarε_sol, by linarith⟩

/-- **Theorem 3.3 (`\label{SSwithdiffusion}`, Part 2 — Uniform `O(ε)` Convergence `Ū_ε → ū`)**:
under the inviscid Theorem 3.1 smallness condition `4 c₀ C_quad < 1`, for all sufficiently small
`ε > 0` the boundary operator `D - Φ(L)` is invertible with
`‖(D - Φ(L))⁻¹ - (D - e^{B L})⁻¹‖ = O(ε)`, and the elliptic steady state `Ū_ε` exists near `u⋆`
with `‖Ū_ε - uBar‖ ≤ C_conv * ε`. -/
theorem ellipticSteadyState_tendsto_inviscid (p : Params) (invDE : State →L[ℝ] State)
    (hinv : IsBoundaryInvertible p invDE)
    {M_B : ℝ} (hMB_one : 1 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (hΔ : 4 * (Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)) *
      (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))) < 1) :
    ∃ uBar : SpaceY p.L,
      Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
      ∃ ε_star C_conv : ℝ, 0 < ε_star ∧ 0 < C_conv ∧
        ∀ ε, 0 < ε → ε ≤ ε_star →
          ∃ invDEε : State →L[ℝ] State,
            IsEllipticBoundaryInvertible p ε invDEε ∧
            ∃ UBarε : SpaceY p.L,
              Function.IsFixedPt (ellipticVarConstOp p ε invDEε) UBarε ∧
              IsClassicalEllipticSteadyStateSol p ε
                (ellipticVarConstCurve p ε invDEε UBarε) ∧
              ‖UBarε - uBar‖ ≤ C_conv * ε := by
  obtain ⟨_, _, _, _, uBar, huBar_mem, huBar_fix, _, _, _, _⟩ :=
    existsUnique_steadyState_near_eq p invDE hinv hMB_one hMB_bound hΔ
  obtain ⟨ε₁, M₀, _, hε₁, hM₀, _, hε₁_ric, hbounds⟩ := singularPerturbation_operator_bounds p
  obtain ⟨ε₂, C₁, _, hε₂, hC₁, _, hfund_asymp⟩ := ellipticHomFundMat_asymptotics p
  obtain ⟨ε₃, C_S, _, hε₃, hCS, _, hgreen_asymp⟩ := ellipticInhomGreen_asymptotics p
  have := p.hL
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hMB_nn : 0 ≤ M_B := zero_le_one.trans hMB_one
  let k_rem := 2 * p.a + 2 * p.σ / p.b ^ 2
  have hk_pos : 0 < k_rem :=
    add_pos (mul_pos zero_lt_two p.ha)
      (div_pos (mul_pos zero_lt_two p.hσ) (sq_pos_of_pos p.hb))
  let v₀ := (1 - matrixToCLM (boundaryMatrix p)) (eqState p)
  let c₀ := Real.sqrt 2 * (M_B * ‖invDE v₀‖)
  let C_quad := Real.sqrt 2 * (p.L * k_rem * M_B * (M_B * ‖invDE‖ + 1))
  have hfac_B : 0 < M_B * ‖invDE‖ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hMB_nn (norm_nonneg _)) zero_lt_one
  have hC_pos : 0 < C_quad :=
    mul_pos hsq2 (mul_pos (mul_pos (mul_pos p.hL hk_pos) (zero_lt_one.trans_le hMB_one)) hfac_B)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hMB_nn (norm_nonneg _))
  have hdisc_pos : 0 < 1 - 4 * c₀ * C_quad := sub_pos.mpr hΔ
  have hsqrt_le_one : Real.sqrt (1 - 4 * c₀ * C_quad) ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans Real.sqrt_one.le
  let r := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
  have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hsqrt_le_one) (by positivity)
  have hquad_r : c₀ + C_quad * r ^ 2 = r := by
    have hsq : Real.sqrt (1 - 4 * c₀ * C_quad) ^ 2 = 1 - 4 * c₀ * C_quad :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [r]; field_simp [hC_pos.ne']; ring_nf at hsq ⊢; rw [hsq]; ring
  let s := Real.sqrt (1 - 4 * c₀ * C_quad)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = 1 - 4 * c₀ * C_quad := Real.sq_sqrt hdisc_pos.le
  let r' := r + s / (2 * C_quad)
  have hr_lt_r' : r < r' := lt_add_of_pos_right r (by positivity)
  have hr'_pos : 0 < r' := hr_nn.trans_lt hr_lt_r'
  have h1_2Cr : 1 - 2 * C_quad * r = s := by
    have h2C : 2 * C_quad ≠ 0 := by positivity
    dsimp only [r, s]; field_simp [h2C]; ring
  have hinvDE_pos : 0 < ‖invDE‖ := by
    by_contra hle; push Not at hle
    have h0 : invDE = 0 := norm_le_zero_iff.mp hle
    have h1 : (1 : State →L[ℝ] State) = 0 := by simpa [h0] using hinv.1
    exact one_ne_zero h1
  let K_inv := 2 * ‖invDE‖ ^ 2 * C₁
  have hKinv_pos : 0 < K_inv := by positivity
  let S_c := Real.sqrt 2 * (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) +
    C₁ * (K_inv * ‖v₀‖))
  let S_C := Real.sqrt 2 * k_rem *
    ((C_S * (M_B * ‖invDE‖ + 1)) +
     (p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)) +
     (C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv)))
  have hSc_nn : 0 ≤ S_c := by
    have : 0 ≤ C₁ * (‖invDE‖ * ‖v₀‖) := by positivity
    have : 0 ≤ M_B * (K_inv * ‖v₀‖) := by positivity
    have : 0 ≤ C₁ * (K_inv * ‖v₀‖) := by positivity
    dsimp only [S_c]; positivity
  have hSC_pos : 0 < S_C := by
    have ht1 : 0 < C_S * (M_B * ‖invDE‖ + 1) := mul_pos hCS hfac_B
    have ht2 : 0 ≤ p.L * M_B * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv) := by positivity
    have ht3 : 0 ≤ C_S * (C₁ * ‖invDE‖ + M_B * K_inv + C₁ * K_inv) := by positivity
    dsimp only [S_C]; positivity
  let K_bl := 4 / p.L + 2 * (‖eqJacobianCLM p‖ + 1) * (1 + M₀)
  have hKbl_pos : 0 < K_bl := by dsimp only [K_bl]; positivity
  let δ_margin := min ((1 - 4 * c₀ * C_quad) / (8 * (c₀ * S_C + S_c * C_quad + S_c * S_C) + 1))
    (min ((1 / 4) / (S_C * r' + 1))
      ((s ^ 2 / (8 * C_quad)) / (S_c + S_C * r' ^ 2 + 1)))
  have hδ_pos : 0 < δ_margin := by
    have h1 : 0 < 1 - 4 * c₀ * C_quad := hdisc_pos
    have h2 : 0 < s ^ 2 / (8 * C_quad) := by positivity
    have h3 : 0 < 8 * (c₀ * S_C + S_c * C_quad + S_c * S_C) + 1 := by positivity
    have h4 : 0 < S_C * r' + 1 := by positivity
    have h5 : 0 < S_c + S_C * r' ^ 2 + 1 := by positivity
    dsimp only [δ_margin]; positivity
  let ε_star := min (min ε₁ (min ε₂ ε₃))
    (min 1 (min (1 / (2 * ‖invDE‖ * C₁)) (min (1 / (2 * K_bl)) δ_margin)))
  have hεstar_pos : 0 < ε_star := by
    have : 0 < 2 * ‖invDE‖ * C₁ := by positivity
    have : 0 < 2 * K_bl := by positivity
    dsimp only [ε_star]; positivity
  let M_g_bar := (2 * p.a + 2 * p.σ / p.b ^ 2) * r' ^ 2
  let C_op := Real.sqrt 2 *
    (C₁ * (‖invDE‖ * ‖v₀‖) + M_B * (K_inv * ‖v₀‖) + C₁ * (K_inv * ‖v₀‖) +
      C_S * M_g_bar +
      (C₁ * (‖invDE‖ * (M_B * p.L * M_g_bar)) +
        M_B * (K_inv * (M_B * p.L * M_g_bar)) +
        C₁ * (K_inv * (M_B * p.L * M_g_bar)) +
        (M_B + C₁) * (2 * ‖invDE‖ * (C_S * M_g_bar))))
  let C_conv := 4 * C_op + 1
  have hCconv_pos : 0 < C_conv := by
    have : 0 ≤ M_g_bar := by dsimp only [M_g_bar]; positivity
    have : 0 ≤ M_B * p.L * M_g_bar := by positivity
    have : 0 ≤ C_op := by dsimp only [C_op]; positivity
    dsimp only [C_conv]; positivity
  refine ⟨uBar, huBar_fix, ε_star, C_conv, hεstar_pos, hCconv_pos, fun ε hε hεle ↦ ?_⟩
  have hε_le1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le3 : ε ≤ ε₃ := hεle.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_unit : ε ≤ 1 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_inv : ε ≤ 1 / (2 * ‖invDE‖ * C₁) :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_bl : ε ≤ 1 / (2 * K_bl) :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_δ : ε ≤ δ_margin :=
    hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hric : IsRiccatiSmall p ε :=
    ⟨hε, (mul_le_mul_of_nonneg_right hε_le1 (sq_nonneg _)).trans hε₁_ric.2⟩
  obtain ⟨_, _, _, _, _, _, hfast_le, hfast_le1, hslow_all⟩ := hbounds ε hε hε_le1
  have herr_half : ‖boundaryLayerError p ε‖ ≤ 1 / 2 :=
    norm_boundaryLayerError_le_half_of_bounds hric hM₀
      (hslow_all p.L (right_mem_Icc.mpr p.L_nonneg)).1
      (hfast_le p.L p.L_nonneg) (hfast_le1 p.L p.L_nonneg)
      ((mul_le_mul_of_nonneg_left hε_bl hKbl_pos.le).trans_eq (by field_simp [hKbl_pos.ne']))
  have h2inv : 2 * ‖invDE‖ * C₁ * ε ≤ 1 := by
    have hpos : 0 < 2 * ‖invDE‖ * C₁ := by positivity
    calc 2 * ‖invDE‖ * C₁ * ε ≤ (2 * ‖invDE‖ * C₁) * (1 / (2 * ‖invDE‖ * C₁)) :=
          mul_le_mul_of_nonneg_left hε_inv hpos.le
      _ = 1 := by field_simp [hpos.ne']
  exact ellipticSteadyState_eps_step p invDE hinv hMB_one hC₁ hCS hs_pos hs_sq hr'_pos hr_lt_r'
    hquad_r rfl h1_2Cr hε hε_unit hric herr_half h2inv hMB_bound
    (fun x hx ↦ (hfund_asymp ε hε hε_le2 x hx).1)
    (fun {g} hg {M_g} hMg hg_bd x hx ↦ (hgreen_asymp ε hε hε_le3 hg hMg hg_bd x hx).1)
    huBar_mem huBar_fix (hε_δ.trans (min_le_left _ _))
    (hε_δ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hε_δ.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- **Theorem 3.3 (`\label{SSwithdiffusion}`, Filter Limit Corollary)**:
choosing `Ū_ε` for `0 < ε ≤ ε_star` from `ellipticSteadyState_tendsto_inviscid`, we have
`Tendsto UBarε (𝓝[>] 0) (𝓝 uBar)` in `SpaceY p.L` (and hence uniformly in `L∞`). -/
theorem ellipticSteadyState_tendsto_nhds (p : Params) (invDE : State →L[ℝ] State)
    (hinv : IsBoundaryInvertible p invDE)
    {M_B : ℝ} (hMB_one : 1 ≤ M_B)
    (hMB_bound : ∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B)
    (hΔ : 4 * (Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)) *
      (Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))) < 1) :
    ∃ (uBar : SpaceY p.L) (UBarε : ℝ → SpaceY p.L),
      Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ invDEε : State →L[ℝ] State,
        IsEllipticBoundaryInvertible p ε invDEε ∧
        Function.IsFixedPt (ellipticVarConstOp p ε invDEε) (UBarε ε) ∧
        IsClassicalEllipticSteadyStateSol p ε
          (ellipticVarConstCurve p ε invDEε (UBarε ε))) ∧
      Tendsto UBarε (𝓝[>] (0 : ℝ)) (𝓝 uBar) := by
  classical
  obtain ⟨uBar, huBar_fix, ε_star, C_conv, hεstar, hCconv, hfamily⟩ :=
    ellipticSteadyState_tendsto_inviscid p invDE hinv hMB_one hMB_bound hΔ
  let UBarε : ℝ → SpaceY p.L := fun ε ↦
    if h : 0 < ε ∧ ε ≤ ε_star then
      (hfamily ε h.1 h.2).choose_spec.2.choose
    else uBar
  refine ⟨uBar, UBarε, huBar_fix, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hεstar] with ε hε
    have hε' : 0 < ε ∧ ε ≤ ε_star := ⟨hε.1, hε.2.le⟩
    simp only [UBarε, dite_eq_left hε']
    exact ⟨(hfamily ε hε.1 hε.2.le).choose, (hfamily ε hε.1 hε.2.le).choose_spec.1,
      (hfamily ε hε.1 hε.2.le).choose_spec.2.choose_spec.1,
      (hfamily ε hε.1 hε.2.le).choose_spec.2.choose_spec.2.1⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨min ε_star (δ / (2 * C_conv)), lt_min hεstar (by positivity), fun ε hε_pos hdist ↦ ?_⟩
    rw [mem_Ioi] at hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hdist
    have hε_le : ε ≤ ε_star := hdist.le.trans (min_le_left _ _)
    have hε_δ : ε < δ / (2 * C_conv) := hdist.trans_le (min_le_right _ _)
    have hε' : 0 < ε ∧ ε ≤ ε_star := ⟨hε_pos, hε_le⟩
    simp only [UBarε, dite_eq_left hε', dist_eq_norm]
    have hbd := (hfamily ε hε_pos hε_le).choose_spec.2.choose_spec.2.2
    have h1 : C_conv * ε < δ / 2 := by
      have hpos : 0 < 2 * C_conv := by positivity
      have := (lt_div_iff₀ hpos).mp hε_δ
      linarith
    linarith

/-- **Erratum counterexample for the radius denominator in Theorem 3.3**:
for `c_{0,ε} = 1/8` and `C_{quad,ε} = 2` (satisfying `4 * c_{0,ε} * C_{quad,ε} = 1 ≤ 1`), the
source formula on lines 803--804 `r_source = (1 - √(1 - 4 c_{0,ε} C_{quad,ε})) / 2 = 1/2` omits
`C_{quad,ε}` from the denominator and fails `c_{0,ε} + C_{quad,ε} * r_source ^ 2 ≤ r_source`
(`5/8 > 1/2`), whereas `r_repaired = (1 - √(1 - 4 c_{0,ε} C_{quad,ε})) / (2 * C_{quad,ε}) = 1/4`
satisfies exact equality. -/
theorem theorem33_radius_denominator_counterexample :
    ∃ c₀ C_quad : ℝ,
      0 < c₀ ∧ 0 < C_quad ∧ 4 * c₀ * C_quad ≤ 1 ∧
      let r_source := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / 2
      let r_repaired := (1 - Real.sqrt (1 - 4 * c₀ * C_quad)) / (2 * C_quad)
      ¬ (c₀ + C_quad * r_source ^ 2 ≤ r_source) ∧
      c₀ + C_quad * r_repaired ^ 2 = r_repaired := by
  refine ⟨1 / 8, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hdisc : (1 : ℝ) - 4 * (1 / 8) * 2 = 0 := by norm_num
  rw [hdisc, Real.sqrt_zero]
  constructor <;> norm_num

/-- **Non-vacuity witness for Theorem 3.3 (`ellipticSteadyState_tendsto_inviscid`,
`ellipticSteadyState_tendsto_nhds`)**:
for concrete non-degenerate parameters (`α₁ = 3 > 1`, `α₂ = 3 > 1`, `L = 1/3000`, `c = 1`,
`G_in = 1`, `a = 1`, `b = 1`, `d_i = 1`, `σ = 2`), with `M_B = 2` and
`invDE = (1/3) • Ring.inverse (1 - (1/3) • exp(L B))`, all joint hypotheses of Theorem 3.3
(`IsBoundaryInvertible p invDE`, `1 ≤ M_B`, `‖exp(x B)‖ ≤ M_B` on `[0, L]`, and
`4 c₀ C_quad < 1`) hold unconditionally, instantiating both the uniform `O(ε)` convergence
`‖Ū_ε - uBar‖ ≤ C_conv * ε` and the filter limit `Tendsto UBarε (𝓝[>] 0) (𝓝 uBar)`. -/
theorem ellipticSteadyState_tendsto_nonvacuous_witness :
    let p : Params :=
      { L := 1 / 3000, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 2, α₁ := 3, α₂ := 3,
        hL := by norm_num, hc := by norm_num, hgIn := by norm_num, ha := by norm_num,
        hb := by norm_num, hdI := by norm_num, hσ := by norm_num,
        hα₁ := by norm_num, hα₂ := by norm_num }
    let invDE : State →L[ℝ] State :=
      (1 / 3 : ℝ) • Ring.inverse (1 - (1 / 3 : ℝ) • NormedSpace.exp (p.L • eqJacobianCLM p))
    let M_B : ℝ := 2
    let c₀ := Real.sqrt 2 * (M_B * ‖invDE ((1 - matrixToCLM (boundaryMatrix p)) (eqState p))‖)
    let C_quad :=
      Real.sqrt 2 * (p.L * (2 * p.a + 2 * p.σ / p.b ^ 2) * M_B * (M_B * ‖invDE‖ + 1))
    1 < p.α₁ ∧ 1 < p.α₂ ∧
      IsBoundaryInvertible p invDE ∧
      (1 : ℝ) ≤ M_B ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ p.L → ‖NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ M_B) ∧
      4 * c₀ * C_quad < 1 ∧
      (∃ uBar : SpaceY p.L,
        Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
        ∃ ε_star C_conv : ℝ, 0 < ε_star ∧ 0 < C_conv ∧
          ∀ ε, 0 < ε → ε ≤ ε_star →
            ∃ invDEε : State →L[ℝ] State,
              IsEllipticBoundaryInvertible p ε invDEε ∧
              ∃ UBarε : SpaceY p.L,
                Function.IsFixedPt (ellipticVarConstOp p ε invDEε) UBarε ∧
                IsClassicalEllipticSteadyStateSol p ε
                  (ellipticVarConstCurve p ε invDEε UBarε) ∧
                ‖UBarε - uBar‖ ≤ C_conv * ε) ∧
      (∃ (uBar : SpaceY p.L) (UBarε : ℝ → SpaceY p.L),
        Function.IsFixedPt (steadyVarConstOp p invDE) uBar ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ invDEε : State →L[ℝ] State,
          IsEllipticBoundaryInvertible p ε invDEε ∧
          Function.IsFixedPt (ellipticVarConstOp p ε invDEε) (UBarε ε) ∧
          IsClassicalEllipticSteadyStateSol p ε
            (ellipticVarConstCurve p ε invDEε (UBarε ε))) ∧
        Tendsto UBarε (𝓝[>] (0 : ℝ)) (𝓝 uBar)) := by
  intro p invDE M_B c₀ C_quad
  have hw := steadyState_near_eq_nonvacuous_witness
  dsimp only at hw
  obtain ⟨hα₁, hα₂, hinv, hMB_bound, hΔ, _⟩ := hw
  have hMB_one : (1 : ℝ) ≤ M_B := by dsimp only [M_B]; norm_num
  exact ⟨hα₁, hα₂, hinv, hMB_one, hMB_bound, hΔ,
    ellipticSteadyState_tendsto_inviscid p invDE hinv hMB_one hMB_bound hΔ,
    ellipticSteadyState_tendsto_nhds p invDE hinv hMB_one hMB_bound hΔ⟩

end Papers.arxiv_2406_00458
