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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

/-!
# Definitions for Recursively Feasible Covariance Steering SMPC

Core definitions for discrete-time linear time-varying (LTV) stochastic systems subject to
unbounded Gaussian disturbances and polytopic state/input chance constraints, following
Knaup and Tsiotras (`arXiv:2410.11107`).

## Main declarations

- `SystemTuple`: Tuple `(A, B, D, r)` of LTV system matrices and affine drift.
- `AffinePolicy`: Affine state-feedback control policy `ρ(x) = v + L (x - μ)`.
- `PolytopeConstraints`: Polytopic half-space specification with chance-violation tolerances.
- `QuadraticCost`: Time-varying quadratic tracking stage cost `ℓ_t(x, u)`.
- `SMPCSetup`: Full problem specification including polytopic parameter vertices and horizon.
- `nextMean`, `nextCov`, `predMean`, `predCov`: One-step and multi-step Gaussian moment updates.
- `IsFeasiblePlan`, `IsSMPCFeasible`: Feasibility of the finite-horizon CS-SMPC problem.
- `TerminalCovSDPFeasible`: Vertex linear matrix inequalities for the terminal covariance SDP.
- `stateSafeSet`, `controlSafeSet`, `maxRobustControlInvariantSet`: Tightened polytopic safe
  sets and maximal robust controlled invariant terminal mean set.

## Source correspondence

- `main.tex`:
  - `eq:system_dynamics`, `eq:convex_hull`: `SystemTuple`, `SMPCSetup.parameterHull`.
  - `eq:chance_constraints`, `eq:constraint_sets`: `PolytopeConstraints`, `SatisfiesLinearChance`.
  - `prob:smpc`, `eq:mpc_control_policy`: `IsFeasiblePlan`, `IsSMPCFeasible`.
  - `eq:initialization`, `eq:moment_dynamics`: `nextMean`, `nextCov`, `staticInit`.
  - `eq:terminal_invariance`: `TerminalInvariance`, `UniformTerminalInvariance`.
  - `prob:terminal_covariance_SDP`, `const:LMI`: `TerminalCovSDPFeasible`.
  - `eq:terminal_set_comp`, `eq:safe_sets`: `stateSafeSet`, `controlSafeSet`,
    `maxRobustControlInvariantSet`, `uniformMaxRobustControlInvariantSet`.
  - `eq:dynamic_reinitialization`: `feasibleStateSet`, `dynamicReinit`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for quantifier-order and index notes
on `thm:terminal_constraints` and `thm:equivalant_control`.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory

public section

/-- Tuple `(A, B, D, r)` specifying a single discrete-time affine-Gaussian transition
`x_{k+1} = A x_k + B u_k + D w_k + r`. -/
abbrev SystemTuple (nx nu nw : ℕ) :=
  Matrix (Fin nx) (Fin nx) ℝ × Matrix (Fin nx) (Fin nu) ℝ ×
    Matrix (Fin nx) (Fin nw) ℝ × EuclideanSpace ℝ (Fin nx)

/-- Convert a coordinate vector `Fin n → ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
def toEucl {n : ℕ} (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 v

@[simp]
theorem toEucl_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : toEucl x.ofLp = x := by rfl

@[simp]
theorem ofLp_toEucl {n : ℕ} (v : Fin n → ℝ) : (toEucl v).ofLp = v := by rfl

@[simp]
theorem toEucl_zero {n : ℕ} : toEucl (0 : Fin n → ℝ) = 0 := by rfl

/-- Standard normal cumulative distribution function `Φ(z) = Pr(Z ≤ z)` for `Z ~ 𝒩(0, 1)`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

/-- Standard normal quantile function `Φ⁻¹(q)` for `q ∈ (0, 1)`. -/
noncomputable def stdNormalQuantile (q : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile q

theorem stdNormalCDF_def (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := by rfl

theorem stdNormalQuantile_def (q : ℝ) :
    stdNormalQuantile q = (gaussianReal 0 1).quantile q := by rfl

/-- Affine state-feedback control policy `ρ(x) = v + L (x - μ)` parameterized by feed-forward
mean control `v` and feedback gain matrix `L`. -/
@[ext]
structure AffinePolicy (nx nu : ℕ) where
  /-- Feed-forward nominal control action `v`. -/
  v : EuclideanSpace ℝ (Fin nu)
  /-- State-error feedback gain matrix `L`. -/
  L : Matrix (Fin nu) (Fin nx) ℝ

/-- Evaluate an affine state-feedback policy `ρ(x) = v + L (x - μ)` at state `x` around mean `μ`. -/
def AffinePolicy.eval {nx nu : ℕ} (π : AffinePolicy nx nu)
    (μ x : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nu) :=
  π.v + toEucl (π.L *ᵥ (x - μ).ofLp)

@[simp]
theorem AffinePolicy.eval_self {nx nu : ℕ} (π : AffinePolicy nx nu)
    (μ : EuclideanSpace ℝ (Fin nx)) : π.eval μ μ = π.v := by
  simp [AffinePolicy.eval]

/-- Polytopic half-space constraints `⋂_{i=1}^N {x : α_iᵀ x ≤ β_i}` together with per-face
chance-constraint violation tolerances `p_i`. -/
@[ext]
structure PolytopeConstraints (n N : ℕ) where
  /-- Outward normal vectors `α_i` of the polytopic faces. -/
  α : Fin N → EuclideanSpace ℝ (Fin n)
  /-- Upper bounds `β_i` of the polytopic faces. -/
  β : Fin N → ℝ
  /-- Maximum allowed single-face violation probabilities `p_i`. -/
  p : Fin N → ℝ

/-- The deterministic polytope `⋂_i {x : α_iᵀ x ≤ β_i}` defined by `C`. -/
def PolytopeConstraints.set {n N : ℕ} (C : PolytopeConstraints n N) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (C.α i).ofLp ⬝ᵥ x.ofLp ≤ C.β i}

@[simp]
theorem PolytopeConstraints.mem_set_iff {n N : ℕ} (C : PolytopeConstraints n N)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ C.set ↔ ∀ i, (C.α i).ofLp ⬝ᵥ x.ofLp ≤ C.β i := Iff.rfl

/-- Standard chance-constraint probability tolerance condition `0 < p_i ≤ 1 / 2` for every
polytopic face. -/
def PolytopeConstraints.IsWellPosed {n N : ℕ} (C : PolytopeConstraints n N) : Prop :=
  ∀ i, 0 < C.p i ∧ C.p i ≤ 1 / 2

/-- Time-varying quadratic stage cost `ℓ_t(x, u) = (x - x_{g_t})ᵀ Q_t (x - x_{g_t}) + uᵀ R_t u`. -/
@[ext]
structure QuadraticCost (nx nu : ℕ) where
  /-- State tracking weight matrices `Q_t ⪰ 0`. -/
  Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ
  /-- Control effort weight matrices `R_t ≻ 0`. -/
  R : ℕ → Matrix (Fin nu) (Fin nu) ℝ
  /-- Reference target trajectory `x_{g_t}`. -/
  xg : ℕ → EuclideanSpace ℝ (Fin nx)

/-- Quadratic stage cost `ℓ_t(x, u)` at time step `t`. -/
def QuadraticCost.stageCost {nx nu : ℕ} (cost : QuadraticCost nx nu) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) : ℝ :=
  (x - cost.xg t).ofLp ⬝ᵥ (cost.Q t *ᵥ (x - cost.xg t).ofLp) +
    u.ofLp ⬝ᵥ (cost.R t *ᵥ u.ofLp)

/-- Complete specification of the LTV Covariance Steering SMPC setup: polytopic parameter
vertices `{S^1, ..., S^{N_p}}`, state/input polytopic chance constraints, quadratic tracking cost,
and positive prediction horizon `N ≥ 1`. -/
structure SMPCSetup (nx nu nw Np Nx Nu : ℕ) where
  /-- Extreme vertices `S^ℓ = (A^ℓ, B^ℓ, D^ℓ, r^ℓ)` of the LTV parameter polytope. -/
  vertices : Fin Np → SystemTuple nx nu nw
  /-- State chance constraints `(α_{x,i}, β_{x,i}, p_{x,i})`. -/
  statePoly : PolytopeConstraints nx Nx
  /-- Input chance constraints `(α_{u,j}, β_{u,j}, p_{u,j})`. -/
  controlPoly : PolytopeConstraints nu Nu
  /-- Quadratic tracking cost specification. -/
  cost : QuadraticCost nx nu
  /-- Finite prediction horizon `N ≥ 1`. -/
  horizon : ℕ
  /-- Positivity of the prediction horizon. -/
  horizon_pos : 1 ≤ horizon

/-- Convex hull `𝒮 = co{S^1, ..., S^{N_p}}` of the LTV parameter vertices. -/
def SMPCSetup.parameterHull {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) : Set (SystemTuple nx nu nw) :=
  convexHull ℝ (Set.range setup.vertices)

/-- One-step propagated state mean `μ⁺ = A μ + B v + r` under affine policy
`ρ(x) = v + L (x - μ)`. -/
def nextMean {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (μ : EuclideanSpace ℝ (Fin nx)) (v : EuclideanSpace ℝ (Fin nu)) :
    EuclideanSpace ℝ (Fin nx) :=
  toEucl (S.1 *ᵥ μ.ofLp + S.2.1 *ᵥ v.ofLp) + S.2.2.2

/-- One-step propagated state covariance `Σ⁺ = (A + B L) Σ (A + B L)ᵀ + D Dᵀ` under
`ρ(x) = v + L (x - μ)`. -/
def nextCov {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (cov : Matrix (Fin nx) (Fin nx) ℝ) (L : Matrix (Fin nu) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  (S.1 + S.2.1 * L) * cov * (S.1 + S.2.1 * L)ᵀ + S.2.2.1 * S.2.2.1ᵀ

/-- Predicted control covariance `Σ_u = L Σ Lᵀ` under affine state feedback
`ρ(x) = v + L (x - μ)`. -/
def controlCov {nx nu : ℕ} (cov : Matrix (Fin nx) (Fin nx) ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) : Matrix (Fin nu) (Fin nu) ℝ :=
  L * cov * Lᵀ

/-- Multi-step predicted mean trajectory `μ_{k+s|k}` for `s = 0, ..., H` starting at step `k`. -/
def predMean {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (plan : Fin H → AffinePolicy nx nu) :
    Fin (H + 1) → EuclideanSpace ℝ (Fin nx) :=
  Fin.induction μ₀ (fun s μs ↦ nextMean (seq (k + s)) μs (plan s).v)

@[simp]
theorem predMean_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (plan : Fin H → AffinePolicy nx nu) :
    predMean seq k μ₀ plan 0 = μ₀ := by rfl

@[simp]
theorem predMean_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μ₀ : EuclideanSpace ℝ (Fin nx)) (plan : Fin H → AffinePolicy nx nu) (s : Fin H) :
    predMean seq k μ₀ plan s.succ =
      nextMean (seq (k + s)) (predMean seq k μ₀ plan s.castSucc) (plan s).v := by rfl

/-- Multi-step predicted covariance trajectory `Σ_{k+s|k}` for `s = 0, ..., H` starting at `k`. -/
def predCov {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) (plan : Fin H → AffinePolicy nx nu) :
    Fin (H + 1) → Matrix (Fin nx) (Fin nx) ℝ :=
  Fin.induction cov₀ (fun s covs ↦ nextCov (seq (k + s)) covs (plan s).L)

@[simp]
theorem predCov_zero {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) (plan : Fin H → AffinePolicy nx nu) :
    predCov seq k cov₀ plan 0 = cov₀ := by rfl

@[simp]
theorem predCov_succ {nx nu nw H : ℕ} (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) (plan : Fin H → AffinePolicy nx nu) (s : Fin H) :
    predCov seq k cov₀ plan s.succ =
      nextCov (seq (k + s)) (predCov seq k cov₀ plan s.castSucc) (plan s).L := by rfl

/-- Linear Gaussian half-space chance constraint `Pr_{X ~ 𝒩(μ, Σ)}(αᵀ X ≤ β) ≥ 1 - p`. -/
noncomputable def SatisfiesLinearChance {n : ℕ} (α : EuclideanSpace ℝ (Fin n))
    (β p : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (cov : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  1 - p ≤ (multivariateGaussian μ cov).real {x | α.ofLp ⬝ᵥ x.ofLp ≤ β}

/-- Feasibility of a horizon-`H` affine feedback plan `plan` for the CS-SMPC problem at step `k`
from initial distribution `𝒩(μₖ, Σₖ)` with terminal constraints `(Xf, Σf)`. -/
def IsFeasiblePlan {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin setup.horizon → AffinePolicy nx nu) : Prop :=
  (∀ (s : Fin setup.horizon) (i : Fin Nx),
    SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i) (setup.statePoly.p i)
      (predMean seq k μₖ plan s.castSucc) (predCov seq k covₖ plan s.castSucc)) ∧
  (∀ (s : Fin setup.horizon) (j : Fin Nu),
    SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j) (setup.controlPoly.p j)
      (plan s).v (controlCov (predCov seq k covₖ plan s.castSucc) (plan s).L)) ∧
  predMean seq k μₖ plan (Fin.last setup.horizon) ∈ Xf ∧
  (covf - predCov seq k covₖ plan (Fin.last setup.horizon)).PosSemidef

/-- Existence of a feasible affine feedback policy sequence for the CS-SMPC problem at step `k`. -/
def IsSMPCFeasible {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ∃ plan, IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan

/-- Expected stage cost `𝔼[ℓ_t(x, u)]` for `x ~ 𝒩(μ, Σ)` and `u = v + L (x - μ)`:
`(μ - x_{g_t})ᵀ Q_t (μ - x_{g_t}) + vᵀ R_t v + tr(Q_t Σ) + tr(R_t L Σ Lᵀ)`. -/
def expectedStageCost {nx nu : ℕ} (cost : QuadraticCost nx nu) (t : ℕ)
    (μ : EuclideanSpace ℝ (Fin nx)) (cov : Matrix (Fin nx) (Fin nx) ℝ)
    (π : AffinePolicy nx nu) : ℝ :=
  cost.stageCost t μ π.v + (cost.Q t * cov).trace + (cost.R t * controlCov cov π.L).trace

/-- Total finite-horizon expected cost `J_N(μ_k, Σ_k; plan)` of a policy plan. -/
def totalExpectedCost {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin setup.horizon → AffinePolicy nx nu) : ℝ :=
  ∑ s : Fin setup.horizon,
    expectedStageCost setup.cost (k + s)
      (predMean seq k μₖ plan s.castSucc) (predCov seq k covₖ plan s.castSucc) (plan s)

/-- Uniform terminal invariance condition (`eq:terminal_invariance` in `arXiv:2410.11107`):
for every `μ ∈ Xf` and `Σ ⪯ Σf` (`Σ.PosSemidef`), there is a single policy `ρ` working for all
`S ∈ 𝒮`. -/
def UniformTerminalInvariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ∀ μ ∈ Xf, ∀ cov : Matrix (Fin nx) (Fin nx) ℝ, cov.PosSemidef → (covf - cov).PosSemidef →
    ∃ π : AffinePolicy nx nu,
      (∀ i : Fin Nx,
        SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
          (setup.statePoly.p i) μ cov) ∧
      (∀ j : Fin Nu,
        SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
          (setup.controlPoly.p j) π.v (controlCov cov π.L)) ∧
      ∀ S ∈ setup.parameterHull,
        nextMean S μ π.v ∈ Xf ∧ (covf - nextCov S cov π.L).PosSemidef

/-- Parameter-adapted terminal invariance condition: for every `μ ∈ Xf`, `Σ ⪯ Σf` (`Σ.PosSemidef`),
and `S ∈ 𝒮`, there exists a policy `ρ` satisfying the chance constraints and terminal invariance
at `S`. -/
def TerminalInvariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ) : Prop :=
  ∀ μ ∈ Xf, ∀ cov : Matrix (Fin nx) (Fin nx) ℝ, cov.PosSemidef → (covf - cov).PosSemidef →
    ∀ S ∈ setup.parameterHull, ∃ π : AffinePolicy nx nu,
      (∀ i : Fin Nx,
        SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
          (setup.statePoly.p i) μ cov) ∧
      (∀ j : Fin Nu,
        SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
          (setup.controlPoly.p j) π.v (controlCov cov π.L)) ∧
      nextMean S μ π.v ∈ Xf ∧ (covf - nextCov S cov π.L).PosSemidef

/-- Vertex linear matrix inequality (`const:LMI`) for the terminal covariance SDP
(`prob:terminal_covariance_SDP`): `Σ̃ ≻ 0` and for every vertex `ℓ`, the `2×2` block matrix
`[[Σ̃ - D^ℓ D^{ℓ⊤}, A^ℓ Σ̃ + B^ℓ Z], [Σ̃ A^{ℓ⊤} + Zᵀ B^{ℓ⊤}, Σ̃]]` is positive semidefinite. -/
def TerminalCovSDPFeasible {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (covt : Matrix (Fin nx) (Fin nx) ℝ) (Z : Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  covt.PosDef ∧
    ∀ l : Fin Np,
      let S := vertices l
      (Matrix.fromBlocks
        (covt - S.2.2.1 * S.2.2.1ᵀ)
        (S.1 * covt + S.2.1 * Z)
        (covt * S.1ᵀ + Zᵀ * S.2.1ᵀ)
        covt).PosSemidef

/-- Tightened state safe set `𝒳_safe` (`eq:state_safe_set`, `eq:state_safe_tightening`). -/
noncomputable def stateSafeSet {nx Nx : ℕ} (statePoly : PolytopeConstraints nx Nx)
    (covf : Matrix (Fin nx) (Fin nx) ℝ) : Set (EuclideanSpace ℝ (Fin nx)) :=
  {μ | ∀ i : Fin Nx,
    (statePoly.α i).ofLp ⬝ᵥ μ.ofLp ≤
      statePoly.β i -
        Real.sqrt ((statePoly.α i).ofLp ⬝ᵥ (covf *ᵥ (statePoly.α i).ofLp)) *
          stdNormalQuantile (1 - statePoly.p i)}

@[simp]
theorem mem_stateSafeSet_iff {nx Nx : ℕ} (statePoly : PolytopeConstraints nx Nx)
    (covf : Matrix (Fin nx) (Fin nx) ℝ) (μ : EuclideanSpace ℝ (Fin nx)) :
    μ ∈ stateSafeSet statePoly covf ↔
      ∀ i : Fin Nx, (statePoly.α i).ofLp ⬝ᵥ μ.ofLp ≤
        statePoly.β i -
          Real.sqrt ((statePoly.α i).ofLp ⬝ᵥ (covf *ᵥ (statePoly.α i).ofLp)) *
            stdNormalQuantile (1 - statePoly.p i) := Iff.rfl

/-- Tightened control safe set `𝒰_safe` (`eq:control_safe_set`, `eq:control_safe_tightening`). -/
noncomputable def controlSafeSet {nu Nu : ℕ} (controlPoly : PolytopeConstraints nu Nu)
    (covu : Matrix (Fin nu) (Fin nu) ℝ) : Set (EuclideanSpace ℝ (Fin nu)) :=
  {v | ∀ j : Fin Nu,
    (controlPoly.α j).ofLp ⬝ᵥ v.ofLp ≤
      controlPoly.β j -
        Real.sqrt ((controlPoly.α j).ofLp ⬝ᵥ (covu *ᵥ (controlPoly.α j).ofLp)) *
          stdNormalQuantile (1 - controlPoly.p j)}

@[simp]
theorem mem_controlSafeSet_iff {nu Nu : ℕ} (controlPoly : PolytopeConstraints nu Nu)
    (covu : Matrix (Fin nu) (Fin nu) ℝ) (v : EuclideanSpace ℝ (Fin nu)) :
    v ∈ controlSafeSet controlPoly covu ↔
      ∀ j : Fin Nu, (controlPoly.α j).ofLp ⬝ᵥ v.ofLp ≤
        controlPoly.β j -
          Real.sqrt ((controlPoly.α j).ofLp ⬝ᵥ (covu *ᵥ (controlPoly.α j).ofLp)) *
            stdNormalQuantile (1 - controlPoly.p j) := Iff.rfl

/-- Vertex-wise robust control invariance property for a candidate mean terminal set `X ⊆ Xsafe`:
for every `μ ∈ X` and every vertex `ℓ`, there exists `v ∈ Usafe` with `A^ℓ μ + B^ℓ v + r^ℓ ∈ X`. -/
def IsRobustControlInvariant {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    (X : Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  X ⊆ Xsafe ∧ ∀ μ ∈ X, ∀ l : Fin Np, ∃ v ∈ Usafe, nextMean (vertices l) μ v ∈ X

/-- Maximal robust controlled invariant set `𝒳_f^μ` (`eq:terminal_set_comp`): the union of all
vertex-wise robust control invariant subsets of `Xsafe`. -/
def maxRobustControlInvariantSet {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) : Set (EuclideanSpace ℝ (Fin nx)) :=
  ⋃₀ {X | IsRobustControlInvariant vertices Xsafe Usafe X}

/-- Uniform-input robust control invariance property: for every `μ ∈ X`, there exists a single
`v ∈ Usafe` such that `A^ℓ μ + B^ℓ v + r^ℓ ∈ X` for all vertices `ℓ`. -/
def IsUniformRobustControlInvariant {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    (X : Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  X ⊆ Xsafe ∧ ∀ μ ∈ X, ∃ v ∈ Usafe, ∀ l : Fin Np, nextMean (vertices l) μ v ∈ X

/-- Maximal uniform-input robust controlled invariant subset of `Xsafe`. -/
def uniformMaxRobustControlInvariantSet {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) : Set (EuclideanSpace ℝ (Fin nx)) :=
  ⋃₀ {X | IsUniformRobustControlInvariant vertices Xsafe Usafe X}

/-- Set of deterministically feasible states `𝒳_feas = {x ∈ 𝒳 : IsSMPCFeasible ... (x, 0)}`
used in the dynamic reinitialization strategy (`eq:dynamic_reinitialization`). -/
def feasibleStateSet {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) : Set (EuclideanSpace ℝ (Fin nx)) :=
  {x ∈ setup.statePoly.set | IsSMPCFeasible setup Xf covf seq k x 0}

theorem AffinePolicy.eval_def {nx nu : ℕ} (π : AffinePolicy nx nu)
    (μ x : EuclideanSpace ℝ (Fin nx)) :
    π.eval μ x = π.v + toEucl (π.L *ᵥ (x - μ).ofLp) := by rfl

theorem PolytopeConstraints.set_def {n N : ℕ} (C : PolytopeConstraints n N) :
    C.set = {x | ∀ i, (C.α i).ofLp ⬝ᵥ x.ofLp ≤ C.β i} := by rfl

theorem PolytopeConstraints.isWellPosed_iff {n N : ℕ} (C : PolytopeConstraints n N) :
    C.IsWellPosed ↔ ∀ i, 0 < C.p i ∧ C.p i ≤ 1 / 2 := by rfl

theorem QuadraticCost.stageCost_def {nx nu : ℕ} (cost : QuadraticCost nx nu) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) :
    cost.stageCost t x u =
      (x - cost.xg t).ofLp ⬝ᵥ (cost.Q t *ᵥ (x - cost.xg t).ofLp) +
        u.ofLp ⬝ᵥ (cost.R t *ᵥ u.ofLp) := by rfl

theorem SMPCSetup.parameterHull_def {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu) :
    setup.parameterHull = convexHull ℝ (Set.range setup.vertices) := by rfl

theorem nextMean_def {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (μ : EuclideanSpace ℝ (Fin nx)) (v : EuclideanSpace ℝ (Fin nu)) :
    nextMean S μ v = toEucl (S.1 *ᵥ μ.ofLp + S.2.1 *ᵥ v.ofLp) + S.2.2.2 := by rfl

theorem nextCov_def {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (cov : Matrix (Fin nx) (Fin nx) ℝ) (L : Matrix (Fin nu) (Fin nx) ℝ) :
    nextCov S cov L = (S.1 + S.2.1 * L) * cov * (S.1 + S.2.1 * L)ᵀ + S.2.2.1 * S.2.2.1ᵀ := by rfl

theorem controlCov_def {nx nu : ℕ} (cov : Matrix (Fin nx) (Fin nx) ℝ)
    (L : Matrix (Fin nu) (Fin nx) ℝ) :
    controlCov cov L = L * cov * Lᵀ := by rfl

theorem satisfiesLinearChance_iff {n : ℕ} (α : EuclideanSpace ℝ (Fin n))
    (β p : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (cov : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesLinearChance α β p μ cov ↔
      1 - p ≤ (multivariateGaussian μ cov).real {x | α.ofLp ⬝ᵥ x.ofLp ≤ β} := by rfl

theorem isFeasiblePlan_iff {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin setup.horizon → AffinePolicy nx nu) :
    IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan ↔
      (∀ (s : Fin setup.horizon) (i : Fin Nx),
        SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i) (setup.statePoly.p i)
          (predMean seq k μₖ plan s.castSucc) (predCov seq k covₖ plan s.castSucc)) ∧
      (∀ (s : Fin setup.horizon) (j : Fin Nu),
        SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
          (setup.controlPoly.p j)
          (plan s).v (controlCov (predCov seq k covₖ plan s.castSucc) (plan s).L)) ∧
      predMean seq k μₖ plan (Fin.last setup.horizon) ∈ Xf ∧
      (covf - predCov seq k covₖ plan (Fin.last setup.horizon)).PosSemidef := by rfl

theorem isSMPCFeasible_iff {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ) :
    IsSMPCFeasible setup Xf covf seq k μₖ covₖ ↔
      ∃ plan, IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan := by rfl

theorem expectedStageCost_def {nx nu : ℕ} (cost : QuadraticCost nx nu) (t : ℕ)
    (μ : EuclideanSpace ℝ (Fin nx)) (cov : Matrix (Fin nx) (Fin nx) ℝ)
    (π : AffinePolicy nx nu) :
    expectedStageCost cost t μ cov π =
      cost.stageCost t μ π.v + (cost.Q t * cov).trace +
        (cost.R t * controlCov cov π.L).trace := by rfl

theorem totalExpectedCost_def {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    (μₖ : EuclideanSpace ℝ (Fin nx)) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin setup.horizon → AffinePolicy nx nu) :
    totalExpectedCost setup seq k μₖ covₖ plan =
      ∑ s : Fin setup.horizon,
        expectedStageCost setup.cost (k + s)
          (predMean seq k μₖ plan s.castSucc) (predCov seq k covₖ plan s.castSucc) (plan s) := by
  rfl

theorem uniformTerminalInvariance_iff {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ) :
    UniformTerminalInvariance setup Xf covf ↔
      ∀ μ ∈ Xf, ∀ cov : Matrix (Fin nx) (Fin nx) ℝ, cov.PosSemidef → (covf - cov).PosSemidef →
        ∃ π : AffinePolicy nx nu,
          (∀ i : Fin Nx,
            SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
              (setup.statePoly.p i) μ cov) ∧
          (∀ j : Fin Nu,
            SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
              (setup.controlPoly.p j) π.v (controlCov cov π.L)) ∧
          ∀ S ∈ setup.parameterHull,
            nextMean S μ π.v ∈ Xf ∧ (covf - nextCov S cov π.L).PosSemidef := by rfl

theorem terminalInvariance_iff {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ) :
    TerminalInvariance setup Xf covf ↔
      ∀ μ ∈ Xf, ∀ cov : Matrix (Fin nx) (Fin nx) ℝ, cov.PosSemidef → (covf - cov).PosSemidef →
        ∀ S ∈ setup.parameterHull, ∃ π : AffinePolicy nx nu,
          (∀ i : Fin Nx,
            SatisfiesLinearChance (setup.statePoly.α i) (setup.statePoly.β i)
              (setup.statePoly.p i) μ cov) ∧
          (∀ j : Fin Nu,
            SatisfiesLinearChance (setup.controlPoly.α j) (setup.controlPoly.β j)
              (setup.controlPoly.p j) π.v (controlCov cov π.L)) ∧
          nextMean S μ π.v ∈ Xf ∧ (covf - nextCov S cov π.L).PosSemidef := by rfl

theorem terminalCovSDPFeasible_iff {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (covt : Matrix (Fin nx) (Fin nx) ℝ) (Z : Matrix (Fin nu) (Fin nx) ℝ) :
    TerminalCovSDPFeasible vertices covt Z ↔
      covt.PosDef ∧
        ∀ l : Fin Np,
          let S := vertices l
          (Matrix.fromBlocks
            (covt - S.2.2.1 * S.2.2.1ᵀ)
            (S.1 * covt + S.2.1 * Z)
            (covt * S.1ᵀ + Zᵀ * S.2.1ᵀ)
            covt).PosSemidef := by rfl

theorem isRobustControlInvariant_iff {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    (X : Set (EuclideanSpace ℝ (Fin nx))) :
    IsRobustControlInvariant vertices Xsafe Usafe X ↔
      X ⊆ Xsafe ∧ ∀ μ ∈ X, ∀ l : Fin Np, ∃ v ∈ Usafe, nextMean (vertices l) μ v ∈ X := by rfl

theorem maxRobustControlInvariantSet_def {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) :
    maxRobustControlInvariantSet vertices Xsafe Usafe =
      ⋃₀ {X | IsRobustControlInvariant vertices Xsafe Usafe X} := by rfl

theorem isUniformRobustControlInvariant_iff {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    (X : Set (EuclideanSpace ℝ (Fin nx))) :
    IsUniformRobustControlInvariant vertices Xsafe Usafe X ↔
      X ⊆ Xsafe ∧ ∀ μ ∈ X, ∃ v ∈ Usafe, ∀ l : Fin Np, nextMean (vertices l) μ v ∈ X := by rfl

theorem uniformMaxRobustControlInvariantSet_def {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) :
    uniformMaxRobustControlInvariantSet vertices Xsafe Usafe =
      ⋃₀ {X | IsUniformRobustControlInvariant vertices Xsafe Usafe X} := by rfl

@[simp]
theorem mem_feasibleStateSet_iff {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    (Xf : Set (EuclideanSpace ℝ (Fin nx))) (covf : Matrix (Fin nx) (Fin nx) ℝ)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (x : EuclideanSpace ℝ (Fin nx)) :
    x ∈ feasibleStateSet setup Xf covf seq k ↔
      x ∈ setup.statePoly.set ∧ IsSMPCFeasible setup Xf covf seq k x 0 := by rfl

end

end Papers.arxiv_2410_11107
