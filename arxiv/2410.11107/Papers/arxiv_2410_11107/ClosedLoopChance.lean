module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob W. Knaup, Panagiotis Tsiotras,
   "Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems
   Subject to Unbounded Disturbances", arXiv:2410.11107, https://arxiv.org/abs/2410.11107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11107.Defs
public import Papers.arxiv_2410_11107.GaussianChance
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Closed-Loop Chance Constraint Satisfaction

Formalization of Section 3.1 (`Closed-loop Chance Constraint Satisfaction`: Theorem 3, Corollary 1,
and Corollary 2) of Knaup and Tsiotras (`arXiv:2410.11107`) under standard Lean axioms:

1. Exact Gaussian pushforward laws for affine state-feedback policies
   (`multivariateGaussian_control_pushforward`) and one-step closed-loop transitions
   (`multivariateGaussian_state_pushforward`).
2. Static-initialization closed-loop stochastic execution (`staticClosedLoopMoments`,
   `staticClosedLoopState`, `staticClosedLoopControl`) and expanded covariance dynamics
   (`nextCov_eq_expanded`).
3. **Theorem 3 (`closedLoop_chance_constraint_satisfaction`)**: Inductive Gaussian state/control
   laws, recursive feasibility along the deterministic moment trajectory, and closed-loop
   individual half-space chance-constraint satisfaction (`eq:chance_const_init_cond`).
4. **Corollary 1 (`closedLoop_joint_polytope_chance_satisfaction`)**: Joint polytopic state and
   control chance-constraint bounds via Boole's inequality (`eq:chance_const_bool`).
5. **Corollary 2 (`dynamicReinit_recursive_feasibility`,
   `dynamicReinit_chance_constraint_satisfaction`)**: Dynamic reinitialization recurrence
   (`dynamicReinitMoments`, `dynamicReinitState`, `dynamicReinitControl`), pathwise recursive
   feasibility, pathwise equivalence with the reconditioned static rollout between reinitializations
   (`dynamicReinit_eq_static_of_no_reinit`), and reconditioned closed-loop chance-constraint
   satisfaction (`eq:chance_const_recond`).

## Main declarations

- `multivariateGaussian_control_pushforward`, `multivariateGaussian_state_pushforward`:
  Gaussian pushforward laws for feedback control and one-step closed-loop state transitions.
- `staticClosedLoopMoments`, `staticClosedLoopState`, `staticClosedLoopControl`:
  Static-initialization closed-loop moment, state, and control processes.
- `closedLoop_chance_constraint_satisfaction`: Theorem 3 individual chance-constraint guarantee.
- `closedLoop_joint_polytope_chance_satisfaction`: Corollary 1 joint polytopic chance-constraint
  guarantee via Boole's inequality.
- `dynamicReinitMoments`, `dynamicReinitState`, `dynamicReinitControl`: Dynamic reinitialization
  closed-loop processes (`eq:dynamic_reinitialization`).
- `dynamicReinit_recursive_feasibility`: Pathwise recursive feasibility under dynamic
  reinitialization.
- `dynamicReinit_eq_static_of_no_reinit`, `dynamicReinit_chance_constraint_satisfaction`:
  Corollary 2 reconditioned closed-loop chance-constraint guarantee (`eq:chance_const_recond`).

## Source correspondence

- `main.tex` (Section 3.1):
  - `eq:initialization`, `eq:mpc_control_policy`, `eq:closed-loop_moment_dynamics`:
    `staticClosedLoopMoments`, `staticClosedLoopState`, `staticClosedLoopControl`,
    `nextCov_eq_expanded`.
  - `thm:closed-loop_constraint_satisfaction`, `eq:chance_const_init_cond`:
    `closedLoop_chance_constraint_satisfaction`.
  - `eq:chance_const_bool`: `closedLoop_joint_polytope_chance_satisfaction`.
  - `eq:dynamic_reinitialization`, `eq:chance_const_recond`:
    `dynamicReinitMoments`, `dynamicReinitState`, `dynamicReinitControl`,
    `dynamicReinit_recursive_feasibility`, `dynamicReinit_eq_static_of_no_reinit`,
    `dynamicReinit_chance_constraint_satisfaction`.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Gaussian Control and One-Step Closed-Loop Pushforwards -/

private theorem inner_eucl_eq_dot {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private theorem inner_toEucl_mulVec_eq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (t : EuclideanSpace ℝ (Fin m)) :
    ⟪toEucl (M *ᵥ z.ofLp), t⟫ = ⟪z, toEucl (Mᵀ *ᵥ t.ofLp)⟫ := by
  rw [inner_eucl_eq_dot, inner_eucl_eq_dot, ofLp_toEucl, ofLp_toEucl,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem quadForm_transpose_mulVec_eq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    (toEucl (Mᵀ *ᵥ t.ofLp)).ofLp ⬝ᵥ (Q *ᵥ (toEucl (Mᵀ *ᵥ t.ofLp)).ofLp) =
      t.ofLp ⬝ᵥ ((M * Q * Mᵀ) *ᵥ t.ofLp) := by
  rw [ofLp_toEucl, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    dotProduct_comm]

private theorem continuous_toEucl_space (n : ℕ) : Continuous (@toEucl n) := by
  have h : (@toEucl n) = WithLp.toLp 2 := by
    funext v
    ext i
    rw [ofLp_toEucl]
  rw [h]
  exact PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)

/-- Pushing forward `𝒩(μ, S)` along an affine feedback policy `ρ(x) = v + L (x - μ)` yields
`𝒩(v, L S Lᵀ)`. -/
theorem multivariateGaussian_map_affinePolicy {nx nu : ℕ}
    {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosSemidef)
    (μ : EuclideanSpace ℝ (Fin nx)) (π : AffinePolicy nx nu) :
    (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ (Fin nx) ↦ π.eval μ x) =
      multivariateGaussian π.v (controlCov S π.L) := by
  let f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) := fun x ↦ π.eval μ x
  change (multivariateGaussian μ S).map f = multivariateGaussian π.v (controlCov S π.L)
  have hto_nu : Continuous (@toEucl nu) := continuous_toEucl_space nu
  have hf_cont : Continuous f := by
    dsimp [f]
    simp only [AffinePolicy.eval_def]
    fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  refine MeasureTheory.Measure.ext_of_charFun ?_
  ext t
  let tx : EuclideanSpace ℝ (Fin nx) := toEucl (π.Lᵀ *ᵥ t.ofLp)
  let c₀ : ℝ := ⟪π.v, t⟫ - ⟪μ, tx⟫
  have h_inner : ∀ x : EuclideanSpace ℝ (Fin nx), ⟪f x, t⟫ = c₀ + ⟪x, tx⟫ := by
    intro x
    dsimp [f, c₀, tx]
    rw [AffinePolicy.eval_def, inner_add_left, inner_toEucl_mulVec_eq π.L (x - μ) t,
      inner_sub_left]
    ring
  rw [charFun_apply, integral_map hf_meas.aemeasurable
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin nu) ↦
      Complex.exp (⟪y, t⟫ * Complex.I)).aestronglyMeasurable]
  have h_int :
      (∫ x, Complex.exp (⟪f x, t⟫ * Complex.I) ∂multivariateGaussian μ S) =
        Complex.exp (↑c₀ * Complex.I) * charFun (multivariateGaussian μ S) tx := by
    rw [charFun_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : (↑⟪f x, t⟫ : ℂ) * Complex.I =
        (↑c₀ : ℂ) * Complex.I + (↑⟪x, tx⟫ : ℂ) * Complex.I := by
      have hc : (↑⟪f x, t⟫ : ℂ) = ↑c₀ + ↑⟪x, tx⟫ := by
        exact_mod_cast h_inner x
      rw [hc, add_mul]
    dsimp only
    rw [h1, Complex.exp_add]
  rw [h_int, charFun_multivariateGaussian hS tx,
    charFun_multivariateGaussian (controlCov_posSemidef hS π.L) t, ← Complex.exp_add]
  congr 1
  have hmean_real : c₀ + ⟪tx, μ⟫ = ⟪t, π.v⟫ := by
    dsimp [c₀]
    rw [real_inner_comm t π.v, real_inner_comm μ tx]
    ring
  have hcov_real :
      tx.ofLp ⬝ᵥ (S *ᵥ tx.ofLp) = t.ofLp ⬝ᵥ (controlCov S π.L *ᵥ t.ofLp) := by
    dsimp [tx]
    rw [quadForm_transpose_mulVec_eq π.L S t, controlCov_def]
  have hmean_C : (↑c₀ : ℂ) + ↑⟪tx, μ⟫ = ↑⟪t, π.v⟫ := by
    exact_mod_cast hmean_real
  have hcov_C :
      (↑(tx.ofLp ⬝ᵥ (S *ᵥ tx.ofLp)) : ℂ) = ↑(t.ofLp ⬝ᵥ (controlCov S π.L *ᵥ t.ofLp)) := by
    exact_mod_cast hcov_real
  linear_combination Complex.I * hmean_C - (1 / 2 : ℂ) * hcov_C

/-- If `X ~ 𝒩(μ, S)` under `P` with `S ⪰ 0` and `π` is an affine state-feedback policy, then
`u = π.eval μ X` has law `𝒩(π.v, controlCov S π.L)` under `P`. -/
theorem multivariateGaussian_control_pushforward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {nx nu : ℕ} {S : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : S.PosSemidef) {μ : EuclideanSpace ℝ (Fin nx)}
    {X : Ω → EuclideanSpace ℝ (Fin nx)} (hX : HasLaw X (multivariateGaussian μ S) P)
    (π : AffinePolicy nx nu) :
    HasLaw (fun ω ↦ π.eval μ (X ω)) (multivariateGaussian π.v (controlCov S π.L)) P := by
  have hto_nu : Continuous (@toEucl nu) := continuous_toEucl_space nu
  have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin nx) ↦ π.eval μ x) := by
    simp only [AffinePolicy.eval_def]
    fun_prop
  have hmap :
      HasLaw (fun x : EuclideanSpace ℝ (Fin nx) ↦ π.eval μ x)
        (multivariateGaussian π.v (controlCov S π.L)) (multivariateGaussian μ S) := by
    rw [← multivariateGaussian_map_affinePolicy hS μ π]
    exact hasLaw_map hf_meas.aemeasurable
  exact hmap.fun_comp hX

/-- If `X ~ 𝒩(μ, S)` and `W ~ 𝒩(0, I)` are independent under `P` with `S ⪰ 0`, then the closed-loop
next state `A X + B (π.eval μ X) + D W + r` has law `𝒩(nextMean S_tup μ π.v, nextCov S_tup S π.L)`
under `P`. -/
theorem multivariateGaussian_state_pushforward {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {nx nu nw : ℕ}
    {S : Matrix (Fin nx) (Fin nx) ℝ} (hS : S.PosSemidef)
    (S_tup : SystemTuple nx nu nw) (μ : EuclideanSpace ℝ (Fin nx))
    (π : AffinePolicy nx nu)
    {X : Ω → EuclideanSpace ℝ (Fin nx)} {W : Ω → EuclideanSpace ℝ (Fin nw)}
    (hX : HasLaw X (multivariateGaussian μ S) P)
    (hW : HasLaw W (multivariateGaussian 0 1) P)
    (hind : IndepFun X W P) :
    HasLaw
      (fun ω ↦ toEucl (S_tup.1 *ᵥ (X ω).ofLp + S_tup.2.1 *ᵥ (π.eval μ (X ω)).ofLp +
        S_tup.2.2.1 *ᵥ (W ω).ofLp) + S_tup.2.2.2)
      (multivariateGaussian (nextMean S_tup μ π.v) (nextCov S_tup S π.L)) P := by
  have hprod :
      HasLaw (fun ω ↦ (X ω, W ω))
        ((multivariateGaussian μ S).prod (multivariateGaussian 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hW).mp hind
  let g : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx) :=
    fun p ↦
      toEucl (S_tup.1 *ᵥ p.1.ofLp + S_tup.2.1 *ᵥ (π.eval μ p.1).ofLp +
        S_tup.2.2.1 *ᵥ p.2.ofLp) + S_tup.2.2.2
  have hto_nx : Continuous (@toEucl nx) := continuous_toEucl_space nx
  have hto_nu : Continuous (@toEucl nu) := continuous_toEucl_space nu
  have hg_meas : Measurable g := by
    dsimp [g]
    simp only [AffinePolicy.eval_def]
    fun_prop
  have hmap :
      HasLaw g (multivariateGaussian (nextMean S_tup μ π.v) (nextCov S_tup S π.L))
        ((multivariateGaussian μ S).prod (multivariateGaussian 0 1)) := by
    rw [← multivariateGaussian_affine_pushforward hS S_tup μ π]
    exact hasLaw_map hg_meas.aemeasurable
  exact hmap.fun_comp hprod

/-! ### 2. Static-Initialization Closed-Loop Execution and Moment Dynamics -/

/-- Algebraic expansion of `nextCov S Σ L = (A + B L) Σ (A + B L)ᵀ + D Dᵀ` matching the
cross-covariance form (`eq:closed-loop_moment_dynamics`). -/
theorem nextCov_eq_expanded {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (cov : Matrix (Fin nx) (Fin nx) ℝ) (L : Matrix (Fin nu) (Fin nx) ℝ) :
    nextCov S cov L =
      S.1 * cov * S.1ᵀ + S.1 * (cov * Lᵀ) * S.2.1ᵀ +
        S.2.1 * (L * cov) * S.1ᵀ + S.2.1 * controlCov cov L * S.2.1ᵀ +
        S.2.2.1 * S.2.2.1ᵀ := by
  rw [nextCov_def, controlCov_def, Matrix.transpose_add, Matrix.transpose_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Deterministic closed-loop moment sequence `(μ_k, Σ_k)` under static initialization
(`eq:initialization`, `eq:closed-loop_moment_dynamics`), starting at `(x₀, 0)` and applying the
first policy `selectPlan k μ_k Σ_k 0` at each step `k`. -/
def staticClosedLoopMoments {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) :
    ℕ → EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ
  | 0 => (x₀, 0)
  | k + 1 =>
    let prev := staticClosedLoopMoments setup seq selectPlan x₀ k
    let π := selectPlan k prev.1 prev.2 ⟨0, by have := setup.horizon_pos; omega⟩
    (nextMean (seq k) prev.1 π.v, nextCov (seq k) prev.2 π.L)

@[simp]
theorem staticClosedLoopMoments_zero {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) :
    staticClosedLoopMoments setup seq selectPlan x₀ 0 = (x₀, 0) := by rfl

@[simp]
theorem staticClosedLoopMoments_succ {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (k : ℕ) :
    staticClosedLoopMoments setup seq selectPlan x₀ (k + 1) =
      let prev := staticClosedLoopMoments setup seq selectPlan x₀ k
      let π := selectPlan k prev.1 prev.2 ⟨0, by have := setup.horizon_pos; omega⟩
      (nextMean (seq k) prev.1 π.v, nextCov (seq k) prev.2 π.L) := by rfl

/-- Closed-loop state trajectory `x_k(ω)` under static initialization (`eq:initialization`,
`eq:mpc_control_policy`). -/
def staticClosedLoopState {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin nx)
  | 0, _ => x₀
  | k + 1, ω =>
    let xk := staticClosedLoopState setup seq selectPlan x₀ w k ω
    let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
    let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
    let uk := π.eval mk.1 xk
    toEucl ((seq k).1 *ᵥ xk.ofLp + (seq k).2.1 *ᵥ uk.ofLp +
      (seq k).2.2.1 *ᵥ (w k ω).ofLp) + (seq k).2.2.2

@[simp]
theorem staticClosedLoopState_zero {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (ω : Ω) :
    staticClosedLoopState setup seq selectPlan x₀ w 0 ω = x₀ := by rfl

@[simp]
theorem staticClosedLoopState_succ {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    staticClosedLoopState setup seq selectPlan x₀ w (k + 1) ω =
      let xk := staticClosedLoopState setup seq selectPlan x₀ w k ω
      let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      let uk := π.eval mk.1 xk
      toEucl ((seq k).1 *ᵥ xk.ofLp + (seq k).2.1 *ᵥ uk.ofLp +
        (seq k).2.2.1 *ᵥ (w k ω).ofLp) + (seq k).2.2.2 := by rfl

/-- Closed-loop control action `u_k(ω) = ρ_{k|k}^*(x_k(ω))` under static initialization
(`eq:mpc_control_policy`). -/
def staticClosedLoopControl {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin nu) :=
  let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
  let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
  π.eval mk.1 (staticClosedLoopState setup seq selectPlan x₀ w k ω)

@[simp]
theorem staticClosedLoopControl_apply {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx)) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    staticClosedLoopControl setup seq selectPlan x₀ w k ω =
      let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      π.eval mk.1 (staticClosedLoopState setup seq selectPlan x₀ w k ω) := by rfl

/-! ### 3. Shift-and-Append Recursive Feasibility Step and Theorem 3 -/

private def shiftAppendPlan {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) :
    Fin H → AffinePolicy nx nu := fun s ↦
  if hs : (s : ℕ) + 1 < H then plan ⟨(s : ℕ) + 1, hs⟩ else π

private theorem shiftAppendPlan_lt {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu)
    (s : Fin H) (hs : (s : ℕ) + 1 < H) :
    shiftAppendPlan plan π s = plan ⟨(s : ℕ) + 1, hs⟩ := by
  simp [shiftAppendPlan, hs]

private theorem shiftAppendPlan_last {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu)
    (s : Fin H) (hs : ¬ (s : ℕ) + 1 < H) :
    shiftAppendPlan plan π s = π := by
  simp [shiftAppendPlan, hs]

private theorem predMean_shiftAppendPlan {nx nu nw H : ℕ}
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (μₖ : EuclideanSpace ℝ (Fin nx))
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) (s : Fin H) :
    predMean seq (k + 1) (nextMean (seq k) μₖ (plan ⟨0, by have := s.isLt; omega⟩).v)
        (shiftAppendPlan plan π) s.castSucc =
      predMean seq k μₖ plan s.succ := by
  rcases s with ⟨s, hs⟩
  induction s with
  | zero =>
    have h0 : (⟨0, hs⟩ : Fin H).castSucc = 0 := by
      ext
      simp
    rw [h0, predMean_zero]
    change nextMean (seq k) μₖ (plan ⟨0, hs⟩).v = predMean seq k μₖ plan (⟨0, hs⟩ : Fin H).succ
    rw [predMean_succ, h0, predMean_zero]
    simp
  | succ i ih =>
    have hi : i < H := by omega
    have hshift : shiftAppendPlan plan π ⟨i, hi⟩ = plan ⟨i + 1, hs⟩ :=
      shiftAppendPlan_lt plan π ⟨i, hi⟩ hs
    have hcast_eq : (⟨i, hi⟩ : Fin H).succ = (⟨i + 1, hs⟩ : Fin H).castSucc := by
      ext
      simp
    have hidx : (k + 1) + ((⟨i, hi⟩ : Fin H) : ℕ) = k + ((⟨i + 1, hs⟩ : Fin H) : ℕ) := by
      simp
      omega
    rw [← hcast_eq, predMean_succ]
    change nextMean (seq ((k + 1) + (⟨i, hi⟩ : Fin H)))
        (predMean seq (k + 1) (nextMean (seq k) μₖ (plan ⟨0, by omega⟩).v)
          (shiftAppendPlan plan π) (⟨i, hi⟩ : Fin H).castSucc)
        (shiftAppendPlan plan π ⟨i, hi⟩).v =
      predMean seq k μₖ plan (⟨i + 1, hs⟩ : Fin H).succ
    rw [ih hi, hshift, hidx]
    symm
    exact predMean_succ seq k μₖ plan ⟨i + 1, hs⟩

private theorem predCov_shiftAppendPlan {nx nu nw H : ℕ}
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) (s : Fin H) :
    predCov seq (k + 1) (nextCov (seq k) covₖ (plan ⟨0, by have := s.isLt; omega⟩).L)
        (shiftAppendPlan plan π) s.castSucc =
      predCov seq k covₖ plan s.succ := by
  rcases s with ⟨s, hs⟩
  induction s with
  | zero =>
    have h0 : (⟨0, hs⟩ : Fin H).castSucc = 0 := by
      ext
      simp
    rw [h0, predCov_zero]
    change nextCov (seq k) covₖ (plan ⟨0, hs⟩).L = predCov seq k covₖ plan (⟨0, hs⟩ : Fin H).succ
    rw [predCov_succ, h0, predCov_zero]
    simp
  | succ i ih =>
    have hi : i < H := by omega
    have hshift : shiftAppendPlan plan π ⟨i, hi⟩ = plan ⟨i + 1, hs⟩ :=
      shiftAppendPlan_lt plan π ⟨i, hi⟩ hs
    have hcast_eq : (⟨i, hi⟩ : Fin H).succ = (⟨i + 1, hs⟩ : Fin H).castSucc := by
      ext
      simp
    have hidx : (k + 1) + ((⟨i, hi⟩ : Fin H) : ℕ) = k + ((⟨i + 1, hs⟩ : Fin H) : ℕ) := by
      simp
      omega
    rw [← hcast_eq, predCov_succ]
    change nextCov (seq ((k + 1) + (⟨i, hi⟩ : Fin H)))
        (predCov seq (k + 1) (nextCov (seq k) covₖ (plan ⟨0, by omega⟩).L)
          (shiftAppendPlan plan π) (⟨i, hi⟩ : Fin H).castSucc)
        (shiftAppendPlan plan π ⟨i, hi⟩).L =
      predCov seq k covₖ plan (⟨i + 1, hs⟩ : Fin H).succ
    rw [ih hi, hshift, hidx]
    symm
    exact predCov_succ seq k covₖ plan ⟨i + 1, hs⟩

private theorem predCov_posSemidef_step {nx nu nw H : ℕ}
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    {cov₀ : Matrix (Fin nx) (Fin nx) ℝ} (hcov₀ : cov₀.PosSemidef)
    (plan : Fin H → AffinePolicy nx nu) (s : Fin (H + 1)) :
    (predCov seq k cov₀ plan s).PosSemidef := by
  induction s using Fin.induction with
  | zero =>
    rw [predCov_zero]
    exact hcov₀
  | succ i ih =>
    rw [predCov_succ]
    exact nextCov_posSemidef ih (seq (k + i)) (plan i).L

private theorem feasible_step_of_terminalInvariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} {k : ℕ}
    (hseq : seq (k + setup.horizon) ∈ setup.parameterHull)
    {μₖ : EuclideanSpace ℝ (Fin nx)} {covₖ : Matrix (Fin nx) (Fin nx) ℝ}
    (hcov : covₖ.PosSemidef)
    {plan : Fin setup.horizon → AffinePolicy nx nu}
    (hplan : IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan) :
    IsSMPCFeasible setup Xf covf seq (k + 1)
      (nextMean (seq k) μₖ (plan ⟨0, by have := setup.horizon_pos; omega⟩).v)
      (nextCov (seq k) covₖ (plan ⟨0, by have := setup.horizon_pos; omega⟩).L) := by
  rw [isFeasiblePlan_iff] at hplan
  rcases hplan with ⟨hstate, hctrl, hmean_last, hcov_last⟩
  have hcov_last_psd :
      (predCov seq k covₖ plan (Fin.last setup.horizon)).PosSemidef :=
    predCov_posSemidef_step seq k hcov plan (Fin.last setup.horizon)
  rw [terminalInvariance_iff] at hterm
  obtain ⟨π, hπ_state, hπ_ctrl, hπ_mean, hπ_cov⟩ :=
    hterm (predMean seq k μₖ plan (Fin.last setup.horizon)) hmean_last
      (predCov seq k covₖ plan (Fin.last setup.horizon)) hcov_last_psd hcov_last
      (seq (k + setup.horizon)) hseq
  let shifted := shiftAppendPlan plan π
  have hmean_eq := predMean_shiftAppendPlan seq k μₖ plan π
  have hcov_eq := predCov_shiftAppendPlan seq k covₖ plan π
  let sLast : Fin setup.horizon := ⟨setup.horizon - 1, by have := setup.horizon_pos; omega⟩
  have hsLast_not_lt : ¬ (sLast : ℕ) + 1 < setup.horizon := by
    simp [sLast]
    omega
  have hsLast_succ : sLast.succ = Fin.last setup.horizon := by
    ext
    simp [sLast]
    omega
  have hshifted_last : shifted sLast = π :=
    shiftAppendPlan_last plan π sLast hsLast_not_lt
  rw [isSMPCFeasible_iff]
  refine ⟨shifted, ?_⟩
  rw [isFeasiblePlan_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i
    rw [hmean_eq s, hcov_eq s]
    by_cases hs : (s : ℕ) + 1 < setup.horizon
    · let s' : Fin setup.horizon := ⟨(s : ℕ) + 1, hs⟩
      have hss : s.succ = s'.castSucc := by
        ext
        simp [s']
      rw [hss]
      exact hstate s' i
    · have hse : s = sLast := by
        ext
        simp [sLast]
        omega
      rw [hse, hsLast_succ]
      exact hπ_state i
  · intro s j
    rw [hcov_eq s]
    by_cases hs : (s : ℕ) + 1 < setup.horizon
    · let s' : Fin setup.horizon := ⟨(s : ℕ) + 1, hs⟩
      have hss : s.succ = s'.castSucc := by
        ext
        simp [s']
      have hsh : shifted s = plan s' := shiftAppendPlan_lt plan π s hs
      rw [hsh, hss]
      exact hctrl s' j
    · have hse : s = sLast := by
        ext
        simp [sLast]
        omega
      rw [hse, hshifted_last, hsLast_succ]
      exact hπ_ctrl j
  · have hlast_eq : Fin.last setup.horizon = sLast.succ := hsLast_succ.symm
    rw [hlast_eq, predMean_succ]
    have hmean_sLast := hmean_eq sLast
    rw [hsLast_succ] at hmean_sLast
    rw [hmean_sLast, hshifted_last]
    have hk_eq : (k + 1) + (sLast : ℕ) = k + setup.horizon := by
      simp [sLast]
      omega
    rw [hk_eq]
    exact hπ_mean
  · have hlast_eq : Fin.last setup.horizon = sLast.succ := hsLast_succ.symm
    rw [hlast_eq, predCov_succ]
    have hcov_sLast := hcov_eq sLast
    rw [hsLast_succ] at hcov_sLast
    rw [hcov_sLast, hshifted_last]
    have hk_eq : (k + 1) + (sLast : ℕ) = k + setup.horizon := by
      simp [sLast]
      omega
    rw [hk_eq]
    exact hπ_cov

/-- **Theorem 3 (`thm:closed-loop_constraint_satisfaction`, `eq:chance_const_init_cond`)**:
Under static initialization `(μ₀, Σ₀) = (x₀, 0)`, if `TerminalInvariance setup Xf covf` holds,
`seq k ∈ setup.parameterHull` for all `k`, Problem `(1)` is feasible at `k = 0`, `selectPlan`
selects a feasible plan whenever one exists, and `w k ~ 𝒩(0, I)` is independent of `x_k`, then for
every `k : ℕ`:
1. `x_k` and `u_k` have exact Gaussian laws `𝒩(μ_k, Σ_k)` and `𝒩(v_k, L_k Σ_k L_kᵀ)` and
   Problem `(1)` remains feasible at `(μ_k, Σ_k)`.
2. All individual state and control chance constraints `Pr(α_{x,i}ᵀ x_k ≤ β_{x,i}) ≥ 1 - p_{x,i}`
   and `Pr(α_{u,j}ᵀ u_k ≤ β_{u,j}) ≥ 1 - p_{u,j}` hold in closed loop. -/
theorem closedLoop_chance_constraint_satisfaction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ k, seq k ∈ setup.parameterHull)
    {selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu}
    (hselect : ∀ k μ cov,
      IsSMPCFeasible setup Xf covf seq k μ cov →
        IsFeasiblePlan setup Xf covf seq k μ cov (selectPlan k μ cov))
    {x₀ : EuclideanSpace ℝ (Fin nx)}
    (hinit : IsSMPCFeasible setup Xf covf seq 0 x₀ 0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)}
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 1) P)
    (hw_indep : ∀ k, IndepFun (staticClosedLoopState setup seq selectPlan x₀ w k) (w k) P) :
    (∀ k : ℕ,
      let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      mk.2.PosSemidef ∧
        IsSMPCFeasible setup Xf covf seq k mk.1 mk.2 ∧
        HasLaw (staticClosedLoopState setup seq selectPlan x₀ w k)
          (multivariateGaussian mk.1 mk.2) P ∧
        HasLaw (staticClosedLoopControl setup seq selectPlan x₀ w k)
          (multivariateGaussian π.v (controlCov mk.2 π.L)) P) ∧
    (∀ (k : ℕ) (i : Fin Nx),
      1 - setup.statePoly.p i ≤
        P.real {ω |
          (setup.statePoly.α i).ofLp ⬝ᵥ
            (staticClosedLoopState setup seq selectPlan x₀ w k ω).ofLp ≤
          setup.statePoly.β i}) ∧
    (∀ (k : ℕ) (j : Fin Nu),
      1 - setup.controlPoly.p j ≤
        P.real {ω |
          (setup.controlPoly.α j).ofLp ⬝ᵥ
            (staticClosedLoopControl setup seq selectPlan x₀ w k ω).ofLp ≤
          setup.controlPoly.β j}) := by
  let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
  have h_inv : ∀ k : ℕ,
      let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
      mk.2.PosSemidef ∧
        IsSMPCFeasible setup Xf covf seq k mk.1 mk.2 ∧
        HasLaw (staticClosedLoopState setup seq selectPlan x₀ w k)
          (multivariateGaussian mk.1 mk.2) P := by
    intro k
    induction k with
    | zero =>
      refine ⟨Matrix.PosSemidef.zero, hinit, ?_⟩
      change HasLaw (fun _ : Ω ↦ x₀) (multivariateGaussian x₀ 0) P
      rw [TauCeti.Probability.multivariateGaussian_zero_right x₀]
      exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl
    | succ k ih =>
      rcases ih with ⟨hcovk, hfeask, hXk⟩
      let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
      have hplank : IsFeasiblePlan setup Xf covf seq k mk.1 mk.2 (selectPlan k mk.1 mk.2) :=
        hselect k mk.1 mk.2 hfeask
      have h0_eq : (⟨0, by have := setup.horizon_pos; omega⟩ : Fin setup.horizon) = 0 := rfl
      refine ⟨nextCov_posSemidef hcovk (seq k) _, ?_, ?_⟩
      · have hstep := feasible_step_of_terminalInvariance setup hterm
          (hseq (k + setup.horizon)) hcovk hplank
        simpa only [staticClosedLoopMoments_succ, h0_eq] using hstep
      · have hpush := multivariateGaussian_state_pushforward hcovk (seq k) mk.1
          (selectPlan k mk.1 mk.2 0) hXk (hw_law k) (hw_indep k)
        have hstate_fun :
            staticClosedLoopState setup seq selectPlan x₀ w (k + 1) =
              fun ω ↦
                toEucl ((seq k).1 *ᵥ (staticClosedLoopState setup seq selectPlan x₀ w k ω).ofLp +
                  (seq k).2.1 *ᵥ
                    ((selectPlan k mk.1 mk.2 0).eval mk.1
                      (staticClosedLoopState setup seq selectPlan x₀ w k ω)).ofLp +
                  (seq k).2.2.1 *ᵥ (w k ω).ofLp) + (seq k).2.2.2 := by
          funext ω
          rw [staticClosedLoopState_succ]
          rfl
        rw [hstate_fun]
        simpa only [staticClosedLoopMoments_succ, h0_eq] using hpush
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rcases h_inv k with ⟨hcovk, hfeask, hXk⟩
    let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
    let π := selectPlan k mk.1 mk.2 0
    refine ⟨hcovk, hfeask, hXk, ?_⟩
    exact multivariateGaussian_control_pushforward hcovk hXk π
  · intro k i
    rcases h_inv k with ⟨_, hfeask, hXk⟩
    let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
    have hplank : IsFeasiblePlan setup Xf covf seq k mk.1 mk.2 (selectPlan k mk.1 mk.2) :=
      hselect k mk.1 mk.2 hfeask
    rw [isFeasiblePlan_iff] at hplank
    have hchance :
        SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i) (setup.statePoly.p i)
          mk.1 mk.2 := by
      simpa only [Fin.castSucc_zero, predMean_zero, predCov_zero] using hplank.1 0 i
    rw [satisfiesLinearChance_iff] at hchance
    have hmeas : MeasurableSet
        {x : EuclideanSpace ℝ (Fin nx) | (setup.statePoly.α i).ofLp ⬝ᵥ x.ofLp ≤
          setup.statePoly.β i} := by
      refine isClosed_le ?_ continuous_const |>.measurableSet
      dsimp [dotProduct]
      fun_prop
    rw [hXk.measureReal_eq hmeas]
    exact hchance
  · intro k j
    rcases h_inv k with ⟨hcovk, hfeask, hXk⟩
    let mk := staticClosedLoopMoments setup seq selectPlan x₀ k
    let π := selectPlan k mk.1 mk.2 0
    have hUk :
        HasLaw (staticClosedLoopControl setup seq selectPlan x₀ w k)
          (multivariateGaussian π.v (controlCov mk.2 π.L)) P :=
      multivariateGaussian_control_pushforward hcovk hXk π
    have hplank : IsFeasiblePlan setup Xf covf seq k mk.1 mk.2 (selectPlan k mk.1 mk.2) :=
      hselect k mk.1 mk.2 hfeask
    rw [isFeasiblePlan_iff] at hplank
    have hchance :
        SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
          (setup.controlPoly.p j) π.v (controlCov mk.2 π.L) := by
      simpa only [Fin.castSucc_zero, predCov_zero] using hplank.2.1 0 j
    rw [satisfiesLinearChance_iff] at hchance
    have hmeas : MeasurableSet
        {u : EuclideanSpace ℝ (Fin nu) | (setup.controlPoly.α j).ofLp ⬝ᵥ u.ofLp ≤
          setup.controlPoly.β j} := by
      refine isClosed_le ?_ continuous_const |>.measurableSet
      dsimp [dotProduct]
      fun_prop
    rw [hUk.measureReal_eq hmeas]
    exact hchance

/-! ### 4. Corollary 1: Joint Polytopic Chance Constraints via Boole's Inequality -/

private theorem joint_polytope_chance_of_marginal_chance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n N : ℕ}
    (C : PolytopeConstraints n N) {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : HasLaw Z (multivariateGaussian μ S) P)
    (hmarg : ∀ i : Fin N,
      1 - C.p i ≤ P.real {ω | (C.α i).ofLp ⬝ᵥ (Z ω).ofLp ≤ C.β i})
    {p : ℝ} (hp : ∑ i : Fin N, C.p i ≤ p) :
    1 - p ≤ P.real {ω | Z ω ∈ C.set} := by
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian μ S
  let A : Fin N → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ {x | (C.α i).ofLp ⬝ᵥ x.ofLp ≤ C.β i}
  have hA_meas : ∀ i : Fin N, MeasurableSet (A i) := by
    intro i
    refine isClosed_le ?_ continuous_const |>.measurableSet
    dsimp [A, dotProduct]
    fun_prop
  have hset_eq : C.set = ⋂ i : Fin N, A i := by
    ext x
    simp [A]
  have hset_meas : MeasurableSet C.set := by
    rw [hset_eq]
    exact MeasurableSet.iInter hA_meas
  have hcompl_eq : C.setᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin N)), (A i)ᶜ := by
    rw [hset_eq, Set.compl_iInter]
    simp
  have hboole : ν.real (C.setᶜ) ≤ ∑ i : Fin N, ν.real ((A i)ᶜ) := by
    rw [hcompl_eq]
    exact measureReal_biUnion_finset_le Finset.univ (fun i ↦ (A i)ᶜ)
  have hcompl_set : ν.real (C.setᶜ) = 1 - ν.real C.set := by
    have hadd := measureReal_add_measureReal_compl (μ := ν) hset_meas
    have huniv : ν.real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hcompl_face : ∀ i : Fin N, ν.real ((A i)ᶜ) ≤ C.p i := by
    intro i
    have hadd := measureReal_add_measureReal_compl (μ := ν) (hA_meas i)
    have huniv : ν.real Set.univ = 1 := by simp [Measure.real]
    have hmi := hmarg i
    rw [hZ.measureReal_eq (hA_meas i)] at hmi
    change 1 - C.p i ≤ ν.real (A i) at hmi
    linarith
  have hsum_le : ∑ i : Fin N, ν.real ((A i)ᶜ) ≤ ∑ i : Fin N, C.p i :=
    Finset.sum_le_sum fun i _ ↦ hcompl_face i
  rw [hZ.measureReal_eq (p := fun x ↦ x ∈ C.set) hset_meas]
  change 1 - p ≤ ν.real C.set
  linarith

/-- **Corollary 1 (`eq:chance_const_bool`)**: Under the hypotheses of Theorem 3, for any joint
violation tolerances `p_x ≥ ∑_i p_{x,i}` and `p_u ≥ ∑_j p_{u,j}`, Boole's inequality yields
`Pr(x_k ∈ 𝒳 | x_0) ≥ 1 - p_x` and `Pr(u_k ∈ 𝒰 | x_0) ≥ 1 - p_u` for all `k : ℕ`. -/
theorem closedLoop_joint_polytope_chance_satisfaction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ k, seq k ∈ setup.parameterHull)
    {selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu}
    (hselect : ∀ k μ cov,
      IsSMPCFeasible setup Xf covf seq k μ cov →
        IsFeasiblePlan setup Xf covf seq k μ cov (selectPlan k μ cov))
    {x₀ : EuclideanSpace ℝ (Fin nx)}
    (hinit : IsSMPCFeasible setup Xf covf seq 0 x₀ 0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)}
    (hw_law : ∀ k, HasLaw (w k) (multivariateGaussian 0 1) P)
    (hw_indep : ∀ k, IndepFun (staticClosedLoopState setup seq selectPlan x₀ w k) (w k) P)
    {px pu : ℝ} (hpx : ∑ i : Fin Nx, setup.statePoly.p i ≤ px)
    (hpu : ∑ j : Fin Nu, setup.controlPoly.p j ≤ pu) :
    (∀ k : ℕ,
      1 - px ≤
        P.real {ω | staticClosedLoopState setup seq selectPlan x₀ w k ω ∈ setup.statePoly.set}) ∧
    (∀ k : ℕ,
      1 - pu ≤
        P.real {ω |
          staticClosedLoopControl setup seq selectPlan x₀ w k ω ∈ setup.controlPoly.set}) := by
  have hthm := closedLoop_chance_constraint_satisfaction setup hterm hseq hselect hinit
    hw_law hw_indep
  rcases hthm with ⟨hlaws, hstate_marg, hctrl_marg⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases hlaws k with ⟨_, _, hXk, _⟩
    exact joint_polytope_chance_of_marginal_chance setup.statePoly hXk (hstate_marg k) hpx
  · rcases hlaws k with ⟨_, _, _, hUk⟩
    exact joint_polytope_chance_of_marginal_chance setup.controlPoly hUk (hctrl_marg k) hpu

/-! ### 5. Corollary 2: Dynamic Reinitialization and Reconditioned Chance Satisfaction -/

private noncomputable def dynamicReinitStep {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) :
    ℕ → Ω →
      EuclideanSpace ℝ (Fin nx) ×
        (EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ)
  | 0, _ => (x₀, (x₀, 0))
  | k + 1, ω =>
    let cur := dynamicReinitStep setup Xf covf seq selectPlan x₀ w k ω
    let π := selectPlan k cur.2.1 cur.2.2 ⟨0, by have := setup.horizon_pos; omega⟩
    let u := π.eval cur.2.1 cur.1
    let xNext :=
      toEucl ((seq k).1 *ᵥ cur.1.ofLp + (seq k).2.1 *ᵥ u.ofLp +
        (seq k).2.2.1 *ᵥ (w k ω).ofLp) + (seq k).2.2.2
    let momNext :=
      @ite _ (xNext ∈ feasibleStateSet setup Xf covf seq (k + 1)) (Classical.propDecidable _)
        (xNext, 0)
        (nextMean (seq k) cur.2.1 π.v, nextCov (seq k) cur.2.2 π.L)
    (xNext, momNext)

/-- Dynamic-reinitialization moment sequence `(μ_k(ω), Σ_k(ω))` (`eq:dynamic_reinitialization`),
resetting to `(x_k(ω), 0)` whenever `x_k(ω) ∈ 𝒳_feas` and propagating `(nextMean, nextCov)`
otherwise. -/
noncomputable def dynamicReinitMoments {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ :=
  (dynamicReinitStep setup Xf covf seq selectPlan x₀ w k ω).2

/-- Closed-loop state trajectory `x_k(ω)` under dynamic reinitialization
(`eq:dynamic_reinitialization`). -/
noncomputable def dynamicReinitState {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin nx) :=
  (dynamicReinitStep setup Xf covf seq selectPlan x₀ w k ω).1

/-- Closed-loop control action `u_k(ω)` under dynamic reinitialization
(`eq:dynamic_reinitialization`). -/
noncomputable def dynamicReinitControl {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin nu) :=
  let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
  let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
  π.eval mk.1 (dynamicReinitState setup Xf covf seq selectPlan x₀ w k ω)

@[simp]
theorem dynamicReinitMoments_zero {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (ω : Ω) :
    dynamicReinitMoments setup Xf covf seq selectPlan x₀ w 0 ω = (x₀, 0) := by rfl

@[simp]
theorem dynamicReinitState_zero {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (ω : Ω) :
    dynamicReinitState setup Xf covf seq selectPlan x₀ w 0 ω = x₀ := by rfl

@[simp]
theorem dynamicReinitState_succ {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    dynamicReinitState setup Xf covf seq selectPlan x₀ w (k + 1) ω =
      let xk := dynamicReinitState setup Xf covf seq selectPlan x₀ w k ω
      let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      let uk := π.eval mk.1 xk
      toEucl ((seq k).1 *ᵥ xk.ofLp + (seq k).2.1 *ᵥ uk.ofLp +
        (seq k).2.2.1 *ᵥ (w k ω).ofLp) + (seq k).2.2.2 := by rfl

@[simp]
theorem dynamicReinitMoments_succ {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    dynamicReinitMoments setup Xf covf seq selectPlan x₀ w (k + 1) ω =
      let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      let xNext := dynamicReinitState setup Xf covf seq selectPlan x₀ w (k + 1) ω
      @ite _ (xNext ∈ feasibleStateSet setup Xf covf seq (k + 1)) (Classical.propDecidable _)
        (xNext, 0)
        (nextMean (seq k) mk.1 π.v, nextCov (seq k) mk.2 π.L) := by rfl

@[simp]
theorem dynamicReinitControl_apply {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (k : ℕ) (ω : Ω) :
    dynamicReinitControl setup Xf covf seq selectPlan x₀ w k ω =
      let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
      let π := selectPlan k mk.1 mk.2 ⟨0, by have := setup.horizon_pos; omega⟩
      π.eval mk.1 (dynamicReinitState setup Xf covf seq selectPlan x₀ w k ω) := by rfl

/-- **Corollary 2 (Part 1, recursive feasibility under dynamic reinitialization)**: Whenever
`x₀ ∈ feasibleStateSet setup Xf covf seq 0`, `TerminalInvariance setup Xf covf` holds, and
`seq k ∈ setup.parameterHull` for all `k`, Problem `(1)` remains feasible pathwise along
`dynamicReinitMoments` for every `ω : Ω` and every `k : ℕ`. -/
theorem dynamicReinit_recursive_feasibility {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ k, seq k ∈ setup.parameterHull)
    {selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu}
    (hselect : ∀ k μ cov,
      IsSMPCFeasible setup Xf covf seq k μ cov →
        IsFeasiblePlan setup Xf covf seq k μ cov (selectPlan k μ cov))
    {x₀ : EuclideanSpace ℝ (Fin nx)}
    (hx₀ : x₀ ∈ feasibleStateSet setup Xf covf seq 0)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)) (ω : Ω) (k : ℕ) :
    let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
    mk.2.PosSemidef ∧ IsSMPCFeasible setup Xf covf seq k mk.1 mk.2 := by
  let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
  induction k with
  | zero =>
    rw [dynamicReinitMoments_zero]
    exact ⟨Matrix.PosSemidef.zero, ((mem_feasibleStateSet_iff setup Xf covf seq 0 x₀).mp hx₀).2⟩
  | succ k ih =>
    rcases ih with ⟨hcovk, hfeask⟩
    rw [dynamicReinitMoments_succ]
    dsimp only
    split_ifs with hreinit
    · exact ⟨Matrix.PosSemidef.zero,
        ((mem_feasibleStateSet_iff setup Xf covf seq (k + 1) _).mp hreinit).2⟩
    · let mk := dynamicReinitMoments setup Xf covf seq selectPlan x₀ w k ω
      have hplank : IsFeasiblePlan setup Xf covf seq k mk.1 mk.2 (selectPlan k mk.1 mk.2) :=
        hselect k mk.1 mk.2 hfeask
      have h0_eq : (⟨0, by have := setup.horizon_pos; omega⟩ : Fin setup.horizon) = 0 := rfl
      refine ⟨nextCov_posSemidef hcovk (seq k) _, ?_⟩
      have hstep := feasible_step_of_terminalInvariance setup hterm
        (hseq (k + setup.horizon)) hcovk hplank
      simpa only [h0_eq] using hstep

/-- Pathwise identity between the dynamic-reinitialization process and the static-initialization
process restarted from `(x_τ, 0)` at reconditioning time `τ` whenever `x_τ ∈ 𝒳_feas` and no
further reconditioning occurs in `(τ, τ + m]`. -/
theorem dynamicReinit_eq_static_of_no_reinit {Ω : Type*} {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw)
    (selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nw))
    {τ : ℕ} {x_τ : EuclideanSpace ℝ (Fin nx)}
    (hxτ : x_τ ∈ feasibleStateSet setup Xf covf seq τ)
    {ω : Ω}
    (hstate_τ : dynamicReinitState setup Xf covf seq selectPlan x₀ w τ ω = x_τ)
    {m : ℕ}
    (hno_reinit : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      dynamicReinitState setup Xf covf seq selectPlan x₀ w (τ + r) ω ∉
        feasibleStateSet setup Xf covf seq (τ + r)) :
    let seq' := fun s ↦ seq (τ + s)
    let select' := fun s μ cov ↦ selectPlan (τ + s) μ cov
    let w' := fun s ↦ w (τ + s)
    dynamicReinitMoments setup Xf covf seq selectPlan x₀ w (τ + m) ω =
        staticClosedLoopMoments setup seq' select' x_τ m ∧
      dynamicReinitState setup Xf covf seq selectPlan x₀ w (τ + m) ω =
        staticClosedLoopState setup seq' select' x_τ w' m ω ∧
      dynamicReinitControl setup Xf covf seq selectPlan x₀ w (τ + m) ω =
        staticClosedLoopControl setup seq' select' x_τ w' m ω := by
  classical
  let seq' := fun s ↦ seq (τ + s)
  let select' := fun s μ cov ↦ selectPlan (τ + s) μ cov
  let w' := fun s ↦ w (τ + s)
  have hmom_τ : dynamicReinitMoments setup Xf covf seq selectPlan x₀ w τ ω = (x_τ, 0) := by
    cases τ with
    | zero =>
      rw [dynamicReinitMoments_zero]
      rw [dynamicReinitState_zero] at hstate_τ
      rw [hstate_τ]
    | succ τ' =>
      rw [dynamicReinitMoments_succ]
      dsimp only
      rw [hstate_τ, ite_eq_left_iff.mpr fun h ↦ False.elim (h hxτ)]
  have h_pair : ∀ m' : ℕ, m' ≤ m →
      dynamicReinitMoments setup Xf covf seq selectPlan x₀ w (τ + m') ω =
          staticClosedLoopMoments setup seq' select' x_τ m' ∧
        dynamicReinitState setup Xf covf seq selectPlan x₀ w (τ + m') ω =
          staticClosedLoopState setup seq' select' x_τ w' m' ω := by
    intro m'
    induction m' with
    | zero =>
      intro _
      simpa only [Nat.add_zero, staticClosedLoopMoments_zero, staticClosedLoopState_zero] using
        ⟨hmom_τ, hstate_τ⟩
    | succ m' ih =>
      intro hm'_le
      rcases ih (by omega) with ⟨ih_mom, ih_state⟩
      have hadd : τ + (m' + 1) = (τ + m') + 1 := by omega
      have hnot :
          dynamicReinitState setup Xf covf seq selectPlan x₀ w ((τ + m') + 1) ω ∉
            feasibleStateSet setup Xf covf seq ((τ + m') + 1) := by
        rw [← hadd]
        exact hno_reinit (m' + 1) (by omega) hm'_le
      have hstate_succ :
          dynamicReinitState setup Xf covf seq selectPlan x₀ w (τ + (m' + 1)) ω =
            staticClosedLoopState setup seq' select' x_τ w' (m' + 1) ω := by
        rw [hadd, dynamicReinitState_succ, staticClosedLoopState_succ]
        dsimp only [seq', select', w']
        rw [ih_mom, ih_state]
      refine ⟨?_, hstate_succ⟩
      rw [hadd, dynamicReinitMoments_succ]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), staticClosedLoopMoments_succ]
      dsimp only [seq', select']
      rw [ih_mom]
  rcases h_pair m le_rfl with ⟨hmom_m, hstate_m⟩
  refine ⟨hmom_m, hstate_m, ?_⟩
  rw [dynamicReinitControl_apply, staticClosedLoopControl_apply]
  dsimp only [select']
  rw [hmom_m, hstate_m]

private theorem predMean_shift {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (τ s : ℕ) (μ : EuclideanSpace ℝ (Fin nx)) (plan : Fin H → AffinePolicy nx nu) :
    predMean (fun r ↦ seq (τ + r)) s μ plan = predMean seq (τ + s) μ plan := by
  funext r
  induction r using Fin.induction with
  | zero => rw [predMean_zero, predMean_zero]
  | succ r ih =>
    rw [predMean_succ, predMean_succ, ih]
    have hidx : (τ + s) + (r : ℕ) = τ + (s + (r : ℕ)) := by omega
    rw [hidx]

private theorem predCov_shift {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (τ s : ℕ) (cov : Matrix (Fin nx) (Fin nx) ℝ) (plan : Fin H → AffinePolicy nx nu) :
    predCov (fun r ↦ seq (τ + r)) s cov plan = predCov seq (τ + s) cov plan := by
  funext r
  induction r using Fin.induction with
  | zero => rw [predCov_zero, predCov_zero]
  | succ r ih =>
    rw [predCov_succ, predCov_succ, ih]
    have hidx : (τ + s) + (r : ℕ) = τ + (s + (r : ℕ)) := by omega
    rw [hidx]

/-- **Corollary 2 (Part 2, reconditioned closed-loop chance constraints,
`eq:chance_const_recond`)**: Starting from any reconditioning time `τ : ℕ` with
`x_τ ∈ feasibleStateSet setup Xf covf seq τ` (where the closed-loop trajectory agrees pathwise with
`dynamicReinitState` and `dynamicReinitControl` up to the next reconditioning time by
`dynamicReinit_eq_static_of_no_reinit`), every future step `k ≥ τ` satisfies the state and control
chance constraints `Pr(α_{x,i}ᵀ x_k ≤ β_{x,i} | x_τ) ≥ 1 - p_{x,i}` and
`Pr(α_{u,j}ᵀ u_k ≤ β_{u,j} | x_τ) ≥ 1 - p_{u,j}`. -/
theorem dynamicReinit_chance_constraint_satisfaction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ t, seq t ∈ setup.parameterHull)
    {selectPlan : ℕ → EuclideanSpace ℝ (Fin nx) → Matrix (Fin nx) (Fin nx) ℝ →
      Fin setup.horizon → AffinePolicy nx nu}
    (hselect : ∀ t μ cov,
      IsSMPCFeasible setup Xf covf seq t μ cov →
        IsFeasiblePlan setup Xf covf seq t μ cov (selectPlan t μ cov))
    {τ : ℕ} {x_τ : EuclideanSpace ℝ (Fin nx)}
    (hxτ : x_τ ∈ feasibleStateSet setup Xf covf seq τ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nw)}
    (hw_law : ∀ t, HasLaw (w t) (multivariateGaussian 0 1) P)
    (hw_indep : ∀ m,
      IndepFun
        (staticClosedLoopState setup (fun s ↦ seq (τ + s))
          (fun s μ cov ↦ selectPlan (τ + s) μ cov) x_τ (fun s ↦ w (τ + s)) m)
        (w (τ + m)) P) :
    let seq' := fun s ↦ seq (τ + s)
    let select' := fun s μ cov ↦ selectPlan (τ + s) μ cov
    let w' := fun s ↦ w (τ + s)
    (∀ (k : ℕ) (_hk : τ ≤ k) (i : Fin Nx),
      1 - setup.statePoly.p i ≤
        P.real {ω |
          (setup.statePoly.α i).ofLp ⬝ᵥ
            (staticClosedLoopState setup seq' select' x_τ w' (k - τ) ω).ofLp ≤
          setup.statePoly.β i}) ∧
    (∀ (k : ℕ) (_hk : τ ≤ k) (j : Fin Nu),
      1 - setup.controlPoly.p j ≤
        P.real {ω |
          (setup.controlPoly.α j).ofLp ⬝ᵥ
            (staticClosedLoopControl setup seq' select' x_τ w' (k - τ) ω).ofLp ≤
          setup.controlPoly.β j}) := by
  let seq' := fun s ↦ seq (τ + s)
  let select' := fun s μ cov ↦ selectPlan (τ + s) μ cov
  let w' := fun s ↦ w (τ + s)
  have hseq' : ∀ s, seq' s ∈ setup.parameterHull := fun s ↦ hseq (τ + s)
  have hselect' : ∀ s μ cov,
      IsSMPCFeasible setup Xf covf seq' s μ cov →
        IsFeasiblePlan setup Xf covf seq' s μ cov (select' s μ cov) := by
    intro s μ cov hfeas
    rcases (isSMPCFeasible_iff setup Xf covf seq' s μ cov).mp hfeas with ⟨plan, hplan⟩
    have hfeas_orig : IsSMPCFeasible setup Xf covf seq (τ + s) μ cov := by
      rw [isSMPCFeasible_iff]
      refine ⟨plan, ?_⟩
      rw [isFeasiblePlan_iff] at hplan ⊢
      rw [predMean_shift, predCov_shift] at hplan
      exact hplan
    have hplan_orig := hselect (τ + s) μ cov hfeas_orig
    rw [isFeasiblePlan_iff] at hplan_orig ⊢
    rw [predMean_shift, predCov_shift]
    exact hplan_orig
  have hinit' : IsSMPCFeasible setup Xf covf seq' 0 x_τ 0 := by
    have h0 := ((mem_feasibleStateSet_iff setup Xf covf seq τ x_τ).mp hxτ).2
    rcases (isSMPCFeasible_iff setup Xf covf seq τ x_τ 0).mp h0 with ⟨plan, hplan⟩
    rw [isSMPCFeasible_iff]
    refine ⟨plan, ?_⟩
    rw [isFeasiblePlan_iff] at hplan ⊢
    rw [predMean_shift, predCov_shift]
    simpa only [Nat.add_zero] using hplan
  have hthm := closedLoop_chance_constraint_satisfaction setup hterm hseq' hselect' hinit'
    (fun s ↦ hw_law (τ + s)) hw_indep
  rcases hthm with ⟨_, hstate_marg, hctrl_marg⟩
  exact ⟨fun k _ i ↦ hstate_marg (k - τ) i, fun k _ j ↦ hctrl_marg (k - τ) j⟩

end

end Papers.arxiv_2410_11107
