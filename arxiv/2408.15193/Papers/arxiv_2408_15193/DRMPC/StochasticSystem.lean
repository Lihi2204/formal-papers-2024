module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import Mathlib.Probability.Independence.Integration

/-!
# Multiplicative-Noise Stochastic Control Dynamics, Mean/Covariance Recursions, and Baseline SOCP

Formalizes the discrete-time controlled stochastic dynamical system with state- and
control-multiplicative noise from Section 3.1–3.2 (`Main_Results.tex`) of Das, Ganguly, Aravind,
and Chatterjee (`arXiv:2408.15193`):

1. **System dynamics, affine-in-deviation feedback, and quadratic cost**:
   `MultiplicativeNoiseDynamics` (`\eqref{eq:mtns:system}`), `AffineDeviationPolicy`
   (`\eqref{eq:st_fbpar}`), `QuadraticControlObjective` (`\eqref{eq:tot_cost}`), and quadratic
   expectation constraints (`\eqref{eq:chance_constraints}`).
2. **Probability-space trajectory rollout and $L^2$ propagation**:
   `closedLoopStateTraj` and `closedLoopControlTraj` on `(Ω, P)` with `[IsProbabilityMeasure P]`,
   proving square-integrability `memLp_two_closedLoopStateTraj` inductively under independent
   square-integrable multiplicative noise.
3. **Exact mean and covariance recursions**:
   measure-theoretic proofs of `\eqref{eq:mean_dyn}` (`meanState_succ_eq`), `\eqref{eq:st_cov}` in
   both direct (`covState_succ_eq`) and congruence-variable (`covState_succ_eq_congruence`) forms,
   and the second-moment quadratic expectation trace identity
   (`integral_quadForm_eq_trace_mul_secondMoment`).
4. **Baseline stochastic optimal control problem (`\eqref{eq:baseline_SOCP}`)**:
   expected cost `expectedHorizonCost`, constraint satisfaction predicates, and `baselineSOCPValue`.

## Main declarations

- `Papers.«arxiv-2408.15193».MultiplicativeNoiseDynamics`,
  `Papers.«arxiv-2408.15193».AffineDeviationPolicy`,
  `Papers.«arxiv-2408.15193».QuadraticControlObjective`,
  `Papers.«arxiv-2408.15193».StateActionQuadConstraint`,
  `Papers.«arxiv-2408.15193».StateQuadConstraint`.
- `Papers.«arxiv-2408.15193».vecMean`, `Papers.«arxiv-2408.15193».vecCov`,
  `Papers.«arxiv-2408.15193».vecSecondMoment`,
  `Papers.«arxiv-2408.15193».posSemidef_vecCov`,
  `Papers.«arxiv-2408.15193».vecSecondMoment_eq_vecCov_add`,
  `Papers.«arxiv-2408.15193».integral_quadForm_eq_trace_mul_secondMoment`.
- `Papers.«arxiv-2408.15193».closedLoopControl`,
  `Papers.«arxiv-2408.15193».multiplicativeNoiseStep`,
  `Papers.«arxiv-2408.15193».closedLoopStateTraj`,
  `Papers.«arxiv-2408.15193».meanState_succ_eq`,
  `Papers.«arxiv-2408.15193».covState_succ_eq`,
  `Papers.«arxiv-2408.15193».covState_succ_eq_congruence`.
- `Papers.«arxiv-2408.15193».expectedHorizonCost`,
  `Papers.«arxiv-2408.15193».baselineSOCPFeasible`,
  `Papers.«arxiv-2408.15193».baselineSOCPValue`.

## Source correspondence

- `Main_Results.tex`, Section 3.1–3.2 (`\label{sec:main_results}`): equations
  `\eqref{eq:mtns:system}`, `\eqref{eq:chance_constraints}`, `\eqref{eq:st_fbpar}`,
  `\eqref{eq:tot_cost}`, `\eqref{eq:baseline_SOCP}`, `\eqref{eq:mean_dyn}`, and
  `\eqref{eq:st_cov}`.

## Formalization notes

- In `\eqref{eq:st_cov}`, the inline label writes `\Sigma_{t+1}^x := \mathsf{E}_{\bar{x}}[x_{t+1}]`
  as a typographical slip for the state covariance `\mathrm{Cov}(x_{t+1})`, and sums over `i=1..q`
  while indexing summands by `j`. Formalized with `vecCov P (x (t + 1))` and `j : Fin q`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### System, Policy, Cost, and Constraint Structures -/

/-- Discrete-time linear control dynamics with state- and control-multiplicative noise:
`x_{t+1} = A x_t + B u_t + ∑ j, (C_j x_t + D_j u_t) w_t^j` (`\eqref{eq:mtns:system}`). -/
@[ext]
structure MultiplicativeNoiseDynamics (d m q : ℕ) where
  /-- Nominal state transition matrix `A ∈ ℝ^{d × d}`. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Nominal control input matrix `B ∈ ℝ^{d × m}`. -/
  B : Matrix (Fin d) (Fin m) ℝ
  /-- State-multiplicative noise matrices `C_j ∈ ℝ^{d × d}` for `j : Fin q`. -/
  C : Fin q → Matrix (Fin d) (Fin d) ℝ
  /-- Control-multiplicative noise matrices `D_j ∈ ℝ^{d × m}` for `j : Fin q`. -/
  D : Fin q → Matrix (Fin d) (Fin m) ℝ

/-- Finite-horizon affine-in-deviation state-feedback policy
`u_t = \bar{u}_t + K_t (x_t - \mu_{x_t})` (`\eqref{eq:st_fbpar}`). -/
@[ext]
structure AffineDeviationPolicy (d m N : ℕ) where
  /-- Feedforward nominal control sequence `\bar{u}_t ∈ ℝ^m` for `t : Fin N`. -/
  uBar : Fin N → (Fin m → ℝ)
  /-- State-deviation feedback gain matrices `K_t ∈ ℝ^{m × d}` for `t : Fin N`. -/
  K : Fin N → Matrix (Fin m) (Fin d) ℝ

/-- Quadratic stage and terminal cost matrices `(Q, R, S)` (`\eqref{eq:tot_cost}`). -/
@[ext]
structure QuadraticControlObjective (d m : ℕ) where
  /-- Stage state weighting matrix `Q ∈ ℝ^{d × d}`. -/
  Q : Matrix (Fin d) (Fin d) ℝ
  /-- Stage control weighting matrix `R ∈ ℝ^{m × m}`. -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- Terminal state weighting matrix `S ∈ ℝ^{d × d}`. -/
  S : Matrix (Fin d) (Fin d) ℝ

/-- Joint state-action expected quadratic inequality constraint
`𝔼[h_tᵀ H h_t + fᵀ h_t] ≤ rhs` (`\eqref{eq:chance_constraints}`). -/
@[ext]
structure StateActionQuadConstraint (d m : ℕ) where
  /-- Quadratic weight matrix `H ∈ ℝ^{(d+m) × (d+m)}`. -/
  H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ
  /-- Linear weight vector `f ∈ ℝ^{d+m}`. -/
  f : Fin (d + m) → ℝ
  /-- Upper bound `β_c ∈ ℝ`. -/
  rhs : ℝ

/-- State-only expected quadratic inequality constraint
`𝔼[x_tᵀ H^x x_t + (f^x)ᵀ x_t] ≤ rhs` (`\eqref{eq:chance_constraints}`). -/
@[ext]
structure StateQuadConstraint (d : ℕ) where
  /-- Quadratic weight matrix `H^x ∈ ℝ^{d × d}`. -/
  Hx : Matrix (Fin d) (Fin d) ℝ
  /-- Linear weight vector `f^x ∈ ℝ^d`. -/
  fx : Fin d → ℝ
  /-- Upper bound `β_c^x ∈ ℝ`. -/
  rhs : ℝ

/-! ### Coordinatewise Vector Expectations, Covariances, and Second Moments -/

section Moments

variable {Ω : Type*} [MeasureSpace Ω] (P : Measure Ω)

/-- Coordinatewise expectation `𝔼[X] ∈ ℝ^d` of a random vector `X : Ω → (Fin d → ℝ)`. -/
noncomputable def vecMean {d : ℕ} (X : Ω → (Fin d → ℝ)) : Fin d → ℝ :=
  fun i ↦ ∫ ω, X ω i ∂P

/-- Definitional formula for `vecMean`. -/
lemma vecMean_def {d : ℕ} (X : Ω → (Fin d → ℝ)) :
    vecMean P X = fun i ↦ ∫ ω, X ω i ∂P := rfl

@[simp, grind =] lemma vecMean_apply {d : ℕ} (X : Ω → (Fin d → ℝ)) (i : Fin d) :
    vecMean P X i = ∫ ω, X ω i ∂P := rfl

/-- Coordinatewise expectation `𝔼[M] ∈ ℝ^{r × s}` of a random matrix
`M : Ω → Matrix (Fin r) (Fin s) ℝ`. -/
noncomputable def matMean {r s : ℕ} (M : Ω → Matrix (Fin r) (Fin s) ℝ) :
    Matrix (Fin r) (Fin s) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P

/-- Definitional formula for `matMean`. -/
lemma matMean_def {r s : ℕ} (M : Ω → Matrix (Fin r) (Fin s) ℝ) :
    matMean P M = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P := rfl

@[simp, grind =] lemma matMean_apply {r s : ℕ} (M : Ω → Matrix (Fin r) (Fin s) ℝ)
    (i : Fin r) (j : Fin s) :
    matMean P M i j = ∫ ω, M ω i j ∂P := rfl

/-- Covariance matrix `Cov(X) = 𝔼[(X - 𝔼[X])(X - 𝔼[X])ᵀ]` of `X : Ω → (Fin d → ℝ)`. -/
noncomputable def vecCov {d : ℕ} (X : Ω → (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  matMean P fun ω ↦ Matrix.vecMulVec (X ω - vecMean P X) (X ω - vecMean P X)

/-- Definitional formula for `vecCov`. -/
lemma vecCov_def {d : ℕ} (X : Ω → (Fin d → ℝ)) :
    vecCov P X = matMean P fun ω ↦ Matrix.vecMulVec (X ω - vecMean P X) (X ω - vecMean P X) :=
  rfl

@[simp, grind =] lemma vecCov_apply {d : ℕ} (X : Ω → (Fin d → ℝ)) (i j : Fin d) :
    vecCov P X i j = ∫ ω, (X ω i - vecMean P X i) * (X ω j - vecMean P X j) ∂P := rfl

/-- Uncentered second-moment matrix `𝔼[X Xᵀ]` of `X : Ω → (Fin d → ℝ)`. -/
noncomputable def vecSecondMoment {d : ℕ} (X : Ω → (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  matMean P fun ω ↦ Matrix.vecMulVec (X ω) (X ω)

/-- Definitional formula for `vecSecondMoment`. -/
lemma vecSecondMoment_def {d : ℕ} (X : Ω → (Fin d → ℝ)) :
    vecSecondMoment P X = matMean P fun ω ↦ Matrix.vecMulVec (X ω) (X ω) := rfl

@[simp, grind =] lemma vecSecondMoment_apply {d : ℕ} (X : Ω → (Fin d → ℝ)) (i j : Fin d) :
    vecSecondMoment P X i j = ∫ ω, X ω i * X ω j ∂P := rfl

/-- `vecCov P X` is always symmetric. -/
theorem isSymm_vecCov {d : ℕ} (X : Ω → (Fin d → ℝ)) : (vecCov P X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vecCov_apply, mul_comm]

/-- `vecSecondMoment P X` is always symmetric. -/
theorem isSymm_vecSecondMoment {d : ℕ} (X : Ω → (Fin d → ℝ)) : (vecSecondMoment P X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vecSecondMoment_apply, mul_comm]

/-- If every coordinate of `X` belongs to `L²(P)`, then `(X i - μ i) * (X j - μ j)` is
`P`-integrable. -/
theorem integrable_centered_mul_of_memLp {d : ℕ} {X : Ω → (Fin d → ℝ)}
    [IsProbabilityMeasure P] (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i j : Fin d) :
    Integrable (fun ω ↦ (X ω i - vecMean P X i) * (X ω j - vecMean P X j)) P := by
  have hi : MemLp (fun ω ↦ X ω i - vecMean P X i) 2 P :=
    (hX i).sub (memLp_const (vecMean P X i))
  have hj : MemLp (fun ω ↦ X ω j - vecMean P X j) 2 P :=
    (hX j).sub (memLp_const (vecMean P X j))
  exact hi.integrable_mul hj

/-- If every coordinate of `X` belongs to `L²(P)`, then `X i * X j` is `P`-integrable. -/
theorem integrable_mul_of_memLp {d : ℕ} {X : Ω → (Fin d → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (i j : Fin d) :
    Integrable (fun ω ↦ X ω i * X ω j) P :=
  (hX i).integrable_mul (hX j)

/-- `vecCov P X` is positive semidefinite whenever every coordinate of `X` is in `L²(P)`. -/
theorem posSemidef_vecCov {d : ℕ} {X : Ω → (Fin d → ℝ)} [IsProbabilityMeasure P]
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) : (vecCov P X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecCov P X)) fun v ↦ ?_
  have hint : ∀ i j, Integrable (fun ω ↦ (X ω i - vecMean P X i) * (X ω j - vecMean P X j)) P :=
    integrable_centered_mul_of_memLp P hX
  have hquad : star v ⬝ᵥ (vecCov P X *ᵥ v) =
      ∫ ω, (∑ i : Fin d, v i * (X ω i - vecMean P X i)) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, vecCov_apply, sq]
    have hsum1 : ∀ i : Fin d,
        ∑ j : Fin d, (∫ ω, (X ω i - vecMean P X i) * (X ω j - vecMean P X j) ∂P) * v j =
          ∫ ω, ∑ j : Fin d, (X ω i - vecMean P X i) * (X ω j - vecMean P X j) * v j ∂P := by
      intro i
      simp_rw [← integral_mul_const]
      exact (integral_finsetSum _ fun j _ ↦ (hint i j).mul_const (v j)).symm
    simp_rw [hsum1, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const (v j)).const_mul (v i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Identity `𝔼[X Xᵀ] = Cov(X) + 𝔼[X] 𝔼[X]ᵀ` for square-integrable random vectors on a
probability space. -/
theorem vecSecondMoment_eq_vecCov_add {d : ℕ} {X : Ω → (Fin d → ℝ)} [IsProbabilityMeasure P]
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    vecSecondMoment P X = vecCov P X + Matrix.vecMulVec (vecMean P X) (vecMean P X) := by
  ext i j
  simp only [vecSecondMoment_apply, Matrix.add_apply, vecCov_apply, Matrix.vecMulVec_apply,
    vecMean_apply]
  have hij : Integrable (fun ω ↦ X ω i * X ω j) P := integrable_mul_of_memLp P hX i j
  have hi : Integrable (fun ω ↦ X ω i) P := (hX i).integrable one_le_two
  have hj : Integrable (fun ω ↦ X ω j) P := (hX j).integrable one_le_two
  set μi : ℝ := ∫ ω, X ω i ∂P
  set μj : ℝ := ∫ ω, X ω j ∂P
  have hexp : ∀ ω, (X ω i - μi) * (X ω j - μj) =
      (X ω i * X ω j - μi * X ω j - X ω i * μj) + μi * μj := fun ω ↦ by ring
  have h1 : ∫ ω, (X ω i * X ω j - μi * X ω j - X ω i * μj) + μi * μj ∂P =
      ∫ ω, (X ω i * X ω j - μi * X ω j - X ω i * μj) ∂P + ∫ _ : Ω, μi * μj ∂P :=
    integral_add ((hij.sub (hj.const_mul μi)).sub (hi.mul_const μj)) (integrable_const _)
  have h2 : ∫ ω, (X ω i * X ω j - μi * X ω j) - X ω i * μj ∂P =
      ∫ ω, (X ω i * X ω j - μi * X ω j) ∂P - ∫ ω, X ω i * μj ∂P :=
    integral_sub (hij.sub (hj.const_mul μi)) (hi.mul_const μj)
  have h3 : ∫ ω, X ω i * X ω j - μi * X ω j ∂P =
      ∫ ω, X ω i * X ω j ∂P - ∫ ω, μi * X ω j ∂P :=
    integral_sub hij (hj.const_mul μi)
  have h4 : ∫ ω, μi * X ω j ∂P = μi * μj := integral_const_mul μi _
  have h5 : ∫ ω, X ω i * μj ∂P = μi * μj := integral_mul_const μj _
  have h6 : ∫ _ : Ω, μi * μj ∂P = μi * μj := by
    rw [integral_const, probReal_univ, one_smul]
  have hcov : ∫ ω, (X ω i - μi) * (X ω j - μj) ∂P =
      ((∫ ω, X ω i * X ω j ∂P - μi * μj) - μi * μj) + μi * μj := by
    calc ∫ ω, (X ω i - μi) * (X ω j - μj) ∂P
      _ = ∫ ω, (X ω i * X ω j - μi * X ω j - X ω i * μj) + μi * μj ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexp)
      _ = ((∫ ω, X ω i * X ω j ∂P - μi * μj) - μi * μj) + μi * μj := by
          rw [h1, h2, h3, h4, h5, h6]
  linarith

/-- Trace expectation identity: for any symmetric matrix `M` and `f : Fin k → ℝ`,
`𝔼[Zᵀ M Z + fᵀ Z] = tr(M * (Cov(Z) + 𝔼[Z] 𝔼[Z]ᵀ)) + fᵀ 𝔼[Z]`. -/
theorem integral_quadForm_eq_trace_mul_secondMoment {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (f : Fin k → ℝ) {Z : Ω → (Fin k → ℝ)} [IsProbabilityMeasure P]
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) :
    ∫ ω, (Z ω ⬝ᵥ (M *ᵥ Z ω) + f ⬝ᵥ Z ω) ∂P =
      (M * (vecCov P Z + Matrix.vecMulVec (vecMean P Z) (vecMean P Z))).trace +
        f ⬝ᵥ vecMean P Z := by
  have hint_ij : ∀ i j : Fin k, Integrable (fun ω ↦ Z ω i * (M i j * Z ω j)) P := by
    intro i j
    have hmul : (fun ω ↦ Z ω i * (M i j * Z ω j)) = fun ω ↦ M i j * (Z ω i * Z ω j) := by
      ext ω; ring
    rw [hmul]
    exact (integrable_mul_of_memLp P hZ i j).const_mul (M i j)
  have hint1 : Integrable (fun ω ↦ Z ω ⬝ᵥ (M *ᵥ Z ω)) P := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  have hint2 : Integrable (fun ω ↦ f ⬝ᵥ Z ω) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun i _ ↦ ((hZ i).integrable one_le_two).const_mul (f i)
  rw [integral_add hint1 hint2, ← vecSecondMoment_eq_vecCov_add P hZ]
  congr 1
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, vecSecondMoment_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (fun ω ↦ Z ω i * (M i j * Z ω j)) = fun ω ↦ M i j * (Z ω i * Z ω j) := by
      ext ω; ring
    rw [hmul, integral_const_mul, ← hM.apply j i]
  · simp only [dotProduct, vecMean_apply]
    rw [integral_finsetSum _ fun i _ ↦ ((hZ i).integrable one_le_two).const_mul (f i)]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul (f i) (fun ω ↦ Z ω i)

end Moments

/-! ### Closed-Loop Rollout, Mean Recursion, and Covariance Recursion -/

section ClosedLoop

/-- Affine-in-deviation state-feedback control law `u_t = \bar{u}_t + K_t (x_t - \mu_t)`
(`\eqref{eq:st_fbpar}`). -/
def closedLoopControl {d m : ℕ} (uBar_t : Fin m → ℝ) (K_t : Matrix (Fin m) (Fin d) ℝ)
    (μ_t x_t : Fin d → ℝ) : Fin m → ℝ :=
  uBar_t + K_t *ᵥ (x_t - μ_t)

/-- Definitional formula for `closedLoopControl`. -/
lemma closedLoopControl_def {d m : ℕ} (uBar_t : Fin m → ℝ) (K_t : Matrix (Fin m) (Fin d) ℝ)
    (μ_t x_t : Fin d → ℝ) :
    closedLoopControl uBar_t K_t μ_t x_t = uBar_t + K_t *ᵥ (x_t - μ_t) := rfl

@[simp, grind =] lemma closedLoopControl_self {d m : ℕ} (uBar_t : Fin m → ℝ)
    (K_t : Matrix (Fin m) (Fin d) ℝ) (x_t : Fin d → ℝ) :
    closedLoopControl uBar_t K_t x_t x_t = uBar_t := by
  simp [closedLoopControl_def]

/-- One-step multiplicative-noise state transition `\eqref{eq:mtns:system}`. -/
def multiplicativeNoiseStep {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (u_t : Fin m → ℝ) (w_t : Fin q → ℝ) (x_t : Fin d → ℝ) : Fin d → ℝ :=
  dyn.A *ᵥ x_t + dyn.B *ᵥ u_t + ∑ j : Fin q, (w_t j) • (dyn.C j *ᵥ x_t + dyn.D j *ᵥ u_t)

/-- Definitional formula for `multiplicativeNoiseStep`. -/
lemma multiplicativeNoiseStep_def {d m q : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (u_t : Fin m → ℝ) (w_t : Fin q → ℝ) (x_t : Fin d → ℝ) :
    multiplicativeNoiseStep dyn u_t w_t x_t =
      dyn.A *ᵥ x_t + dyn.B *ᵥ u_t +
        ∑ j : Fin q, (w_t j) • (dyn.C j *ᵥ x_t + dyn.D j *ᵥ u_t) :=
  rfl

/-- Closed-loop stochastic state trajectory `(x_t)_{t=0}^N` under `AffineDeviationPolicy`
on probability space `(Ω, P)`. -/
noncomputable def closedLoopStateTraj {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ)) :
    ℕ → Ω → (Fin d → ℝ)
  | 0 => fun _ ↦ x₀
  | t + 1 =>
      if h : t < N then
        fun ω ↦
          let x_t := closedLoopStateTraj dyn pol P x₀ w t ω
          let μ_t := vecMean P (closedLoopStateTraj dyn pol P x₀ w t)
          multiplicativeNoiseStep dyn
            (closedLoopControl (pol.uBar ⟨t, h⟩) (pol.K ⟨t, h⟩) μ_t x_t) (w t ω) x_t
      else
        fun _ ↦ 0

@[simp] lemma closedLoopStateTraj_zero {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ)) (ω : Ω) :
    closedLoopStateTraj dyn pol P x₀ w 0 ω = x₀ := rfl

lemma closedLoopStateTraj_succ_of_lt {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    {t : ℕ} (ht : t < N) (ω : Ω) :
    closedLoopStateTraj dyn pol P x₀ w (t + 1) ω =
      multiplicativeNoiseStep dyn
        (closedLoopControl (pol.uBar ⟨t, ht⟩) (pol.K ⟨t, ht⟩)
          (vecMean P (closedLoopStateTraj dyn pol P x₀ w t))
          (closedLoopStateTraj dyn pol P x₀ w t ω))
        (w t ω) (closedLoopStateTraj dyn pol P x₀ w t ω) := by
  simp [closedLoopStateTraj, ht]

/-- Closed-loop control trajectory `u_t(ω)` for `t < N`. -/
noncomputable def closedLoopControlTraj {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    (t : Fin N) (ω : Ω) : Fin m → ℝ :=
  closedLoopControl (pol.uBar t) (pol.K t)
    (vecMean P (closedLoopStateTraj dyn pol P x₀ w t.1))
    (closedLoopStateTraj dyn pol P x₀ w t.1 ω)

/-- Definitional formula for `closedLoopControlTraj`. -/
lemma closedLoopControlTraj_def {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    (t : Fin N) (ω : Ω) :
    closedLoopControlTraj dyn pol P x₀ w t ω =
      closedLoopControl (pol.uBar t) (pol.K t)
        (vecMean P (closedLoopStateTraj dyn pol P x₀ w t.1))
        (closedLoopStateTraj dyn pol P x₀ w t.1 ω) := rfl

@[simp] lemma closedLoopControlTraj_zero {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    (h0 : 0 < N) (ω : Ω) :
    closedLoopControlTraj dyn pol P x₀ w ⟨0, h0⟩ ω = pol.uBar ⟨0, h0⟩ := by
  have hmean0 : vecMean P (closedLoopStateTraj dyn pol P x₀ w 0) = x₀ := by
    ext i; simp [vecMean_apply]
  rw [closedLoopControlTraj_def, hmean0, closedLoopStateTraj_zero, closedLoopControl_self]

private lemma memLp_two_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : f ⟂ᵢ[P] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hsq : Integrable (fun ω ↦ (f ω * g ω) ^ 2) P := by
    have heq : (fun ω ↦ (f ω * g ω) ^ 2) = (fun ω ↦ f ω ^ 2) * (fun ω ↦ g ω ^ 2) := by
      ext ω; simp [mul_pow]
    rw [heq]
    have hindep2 : (fun ω ↦ f ω ^ 2) ⟂ᵢ[P] (fun ω ↦ g ω ^ 2) :=
      hfg.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    exact hindep2.integrable_mul hf.integrable_sq hg.integrable_sq
  have haesm : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq haesm).mpr hsq

private lemma memLp_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (∑ i ∈ s, f i) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_linear_combo {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → (Fin d → ℝ)} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (a : Fin d → ℝ) (c : ℝ) :
    MemLp (fun ω ↦ (∑ i : Fin d, a i * X ω i) + c) 2 P := by
  have hsum : MemLp (fun ω ↦ ∑ i : Fin d, a i * X ω i) 2 P := by
    have hsum' : (fun ω ↦ ∑ i : Fin d, a i * X ω i) =
        ∑ i : Fin d, fun ω ↦ a i * X ω i := by
      ext ω; simp
    rw [hsum']
    exact memLp_finset_sum Finset.univ fun i _ ↦ (hX i).const_mul (a i)
  exact hsum.add (memLp_const c)

/-- Square-integrability `L²(P)` propagates inductively along `closedLoopStateTraj` whenever
the noise vectors `w t` are independent of `x t` and have `L²(P)` coordinates. -/
theorem memLp_two_closedLoopStateTraj {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ))
    (hwMeas : ∀ t, Measurable (w t))
    (hwL2 : ∀ t j, MemLp (fun ω ↦ w t ω j) 2 P)
    (hindep : ∀ t, t < N →
      IndepFun (w t) (closedLoopStateTraj dyn pol P x₀ w t) P) :
    ∀ t i, MemLp (fun ω ↦ closedLoopStateTraj dyn pol P x₀ w t ω i) 2 P := by
  intro t
  induction t with
  | zero =>
      intro i
      simpa using memLp_const (x₀ i)
  | succ t ih =>
      intro i
      by_cases ht : t < N
      · set x_t := closedLoopStateTraj dyn pol P x₀ w t
        set μ_t := vecMean P x_t
        set K_t := pol.K ⟨t, ht⟩
        set u_t := pol.uBar ⟨t, ht⟩
        have hxMeas : AEMeasurable x_t P :=
          aemeasurable_pi_iff.mpr fun r ↦ (ih r).aemeasurable
        have hstep : ∀ ω, closedLoopStateTraj dyn pol P x₀ w (t + 1) ω i =
            ((∑ r : Fin d, (dyn.A + dyn.B * K_t) i r * x_t ω r) +
              (dyn.B *ᵥ (u_t - K_t *ᵥ μ_t)) i) +
              ∑ j : Fin q, w t ω j *
                ((∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x_t ω r) +
                  (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i) := by
          intro ω
          rw [closedLoopStateTraj_succ_of_lt dyn pol P x₀ w ht ω, multiplicativeNoiseStep_def,
            closedLoopControl_def]
          have hAB : dyn.A *ᵥ x_t ω + dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) =
              (dyn.A + dyn.B * K_t) *ᵥ x_t ω + dyn.B *ᵥ (u_t - K_t *ᵥ μ_t) := by
            simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub,
              Matrix.mulVec_mulVec]
            abel
          have hCD : ∀ j : Fin q,
              dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) =
                (dyn.C j + dyn.D j * K_t) *ᵥ x_t ω + dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t) := by
            intro j
            simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub,
              Matrix.mulVec_mulVec]
            abel
          have hsum_eq : ∑ j : Fin q, (w t ω j) •
              (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) =
              ∑ j : Fin q, (w t ω j) •
                ((dyn.C j + dyn.D j * K_t) *ᵥ x_t ω + dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) :=
            Finset.sum_congr rfl fun j _ ↦ congrArg (w t ω j • ·) (hCD j)
          rw [hsum_eq, hAB]
          simp [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
            dotProduct, mul_add]
        have heq_fn : (fun ω ↦ closedLoopStateTraj dyn pol P x₀ w (t + 1) ω i) =
            (fun ω ↦ ((∑ r : Fin d, (dyn.A + dyn.B * K_t) i r * x_t ω r) +
              (dyn.B *ᵥ (u_t - K_t *ᵥ μ_t)) i) +
              ∑ j : Fin q, w t ω j *
                ((∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x_t ω r) +
                  (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i)) :=
          funext hstep
        rw [heq_fn]
        refine (memLp_two_linear_combo ih _ _).add ?_
        have hsum_fn : (fun ω ↦ ∑ j : Fin q, w t ω j *
            ((∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x_t ω r) +
              (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i)) =
            ∑ j : Fin q, fun ω ↦ w t ω j *
              ((∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x_t ω r) +
                (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i) := by
          ext ω; simp
        rw [hsum_fn]
        refine memLp_finset_sum Finset.univ fun j _ ↦ ?_
        let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j
        let ψ : (Fin d → ℝ) → ℝ := fun x ↦
          (∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x r) +
            (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i
        have hφ : Measurable φ := measurable_pi_apply j
        have hψ : Measurable ψ :=
          (Finset.measurable_sum Finset.univ fun r _ ↦
            measurable_const.mul (measurable_pi_apply r)).add measurable_const
        have hind_j : (fun ω ↦ φ (w t ω)) ⟂ᵢ[P] (fun ω ↦ ψ (x_t ω)) :=
          (hindep t ht).comp₀ (hwMeas t).aemeasurable hxMeas hφ.aemeasurable hψ.aemeasurable
        exact memLp_two_mul_of_indepFun hind_j (hwL2 t j) (memLp_two_linear_combo ih _ _)
      · have hzero : (fun ω ↦ closedLoopStateTraj dyn pol P x₀ w (t + 1) ω i) = 0 := by
          ext ω; simp [closedLoopStateTraj, ht]
        rw [hzero]
        exact MemLp.zero

/-- **Mean state recursion** (`\eqref{eq:mean_dyn}`):
`\mu_{x_{t+1}} = A \mu_{x_t} + B \bar{u}_t`. -/
theorem meanState_succ_eq {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ))
    (hwMeas : ∀ t, Measurable (w t))
    (hwZeroMean : ∀ t j, ∫ ω, w t ω j ∂P = 0)
    (hwL2 : ∀ t j, MemLp (fun ω ↦ w t ω j) 2 P)
    (hindep : ∀ t, t < N →
      IndepFun (w t) (closedLoopStateTraj dyn pol P x₀ w t) P)
    {t : ℕ} (ht : t < N) :
    vecMean P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) =
      dyn.A *ᵥ vecMean P (closedLoopStateTraj dyn pol P x₀ w t) + dyn.B *ᵥ pol.uBar ⟨t, ht⟩ := by
  have hxL2 := memLp_two_closedLoopStateTraj dyn pol P x₀ w hwMeas hwL2 hindep
  set x_t := closedLoopStateTraj dyn pol P x₀ w t
  set μ_t := vecMean P x_t
  set K_t := pol.K ⟨t, ht⟩
  set u_t := pol.uBar ⟨t, ht⟩
  have hxMeas : AEMeasurable x_t P :=
    aemeasurable_pi_iff.mpr fun r ↦ (hxL2 t r).aemeasurable
  ext i
  rw [vecMean_apply]
  have hstep : (fun ω ↦ closedLoopStateTraj dyn pol P x₀ w (t + 1) ω i) =
      (fun ω ↦ ((dyn.A *ᵥ x_t ω) i + (dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) +
        ∑ j : Fin q, w t ω j * (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) := by
    ext ω
    rw [closedLoopStateTraj_succ_of_lt dyn pol P x₀ w ht ω, multiplicativeNoiseStep_def,
      closedLoopControl_def]
    dsimp only [x_t, μ_t, K_t, u_t]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hstep]
  have hxInt : ∀ r, Integrable (fun ω ↦ x_t ω r) P := fun r ↦ (hxL2 t r).integrable one_le_two
  have hint_det : Integrable
      (fun ω ↦ (dyn.A *ᵥ x_t ω) i + (dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) P := by
    have hrew : (fun ω ↦ (dyn.A *ᵥ x_t ω) i + (dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) =
        (fun ω ↦ (∑ r : Fin d, (dyn.A + dyn.B * K_t) i r * x_t ω r) +
          (dyn.B *ᵥ (u_t - K_t *ᵥ μ_t)) i) := by
      ext ω
      have hAB : dyn.A *ᵥ x_t ω + dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) =
          (dyn.A + dyn.B * K_t) *ᵥ x_t ω + dyn.B *ᵥ (u_t - K_t *ᵥ μ_t) := by
        simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        abel
      rw [← Pi.add_apply, hAB]
      simp [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [hrew]
    exact (memLp_two_linear_combo (hxL2 t) _ _).integrable one_le_two
  have hint_noise : ∀ j : Fin q, Integrable
      (fun ω ↦ w t ω j * (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) P := by
    intro j
    let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦
      (∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * x r) +
        (dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t)) i
    have hrew : (fun ω ↦ w t ω j *
        (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i) =
        fun ω ↦ φ (w t ω) * ψ (x_t ω) := by
      ext ω
      dsimp [φ, ψ]
      congr 1
      have hCD : dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) =
          (dyn.C j + dyn.D j * K_t) *ᵥ x_t ω + dyn.D j *ᵥ (u_t - K_t *ᵥ μ_t) := by
        simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        abel
      have hCDi := congrFun hCD i
      simp only [Pi.add_apply] at hCDi
      rw [hCDi]
      simp [Matrix.mulVec, dotProduct]
    rw [hrew]
    have hφ : Measurable φ := measurable_pi_apply j
    have hψ : Measurable ψ :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.mul (measurable_pi_apply r)).add measurable_const
    have hind_j : (fun ω ↦ φ (w t ω)) ⟂ᵢ[P] (fun ω ↦ ψ (x_t ω)) :=
      (hindep t ht).comp₀ (hwMeas t).aemeasurable hxMeas hφ.aemeasurable hψ.aemeasurable
    exact hind_j.integrable_mul ((hwL2 t j).integrable one_le_two)
      ((memLp_two_linear_combo (hxL2 t) _ _).integrable one_le_two)
  rw [integral_add hint_det (integrable_finsetSum _ fun j _ ↦ hint_noise j),
    integral_finsetSum _ fun j _ ↦ hint_noise j]
  have hnoise_zero : ∑ j : Fin q, ∫ ω,
      w t ω j * (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i ∂P = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦
      (dyn.C j *ᵥ x + dyn.D j *ᵥ (u_t + K_t *ᵥ (x - μ_t))) i
    have hφ : Measurable φ := measurable_pi_apply j
    have hψ : Measurable ψ := by
      dsimp [ψ]
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply]
      refine (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (measurable_pi_apply r)).add
        (Finset.measurable_sum _ fun s _ ↦ measurable_const.mul (measurable_const.add
          (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
            ((measurable_pi_apply r).sub measurable_const))))
    have hind_j := (hindep t ht).integral_fun_comp_mul_comp
      (hwMeas t).aemeasurable hxMeas hφ.aestronglyMeasurable hψ.aestronglyMeasurable
    change ∫ ω, φ (w t ω) * ψ (x_t ω) ∂P = 0
    rw [hind_j, show (∫ ω, φ (w t ω) ∂P) = 0 from hwZeroMean t j, zero_mul]
  rw [hnoise_zero, add_zero]
  have hdet_rew : ∀ ω, (dyn.A *ᵥ x_t ω) i + (dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) i =
      (∑ r : Fin d, dyn.A i r * x_t ω r) +
        (∑ s : Fin m, dyn.B i s * (u_t s + ∑ r : Fin d, K_t s r * (x_t ω r - μ_t r))) := by
    intro ω
    simp [Matrix.mulVec, dotProduct]
  have hint_sr : ∀ (s : Fin m) (r : Fin d), Integrable (fun ω ↦ K_t s r * (x_t ω r - μ_t r)) P :=
    fun s r ↦ ((hxInt r).sub (integrable_const (μ_t r))).const_mul (K_t s r)
  have hint_Bs : ∀ s : Fin m,
      Integrable (fun ω ↦ dyn.B i s * (u_t s + ∑ r : Fin d, K_t s r * (x_t ω r - μ_t r))) P :=
    fun s ↦ ((integrable_const (u_t s)).add (integrable_finsetSum _ fun r _ ↦
      hint_sr s r)).const_mul (dyn.B i s)
  have hint_A : Integrable (fun ω ↦ ∑ r : Fin d, dyn.A i r * x_t ω r) P :=
    integrable_finsetSum _ fun r _ ↦ (hxInt r).const_mul (dyn.A i r)
  have hint_B : Integrable
      (fun ω ↦ ∑ s : Fin m, dyn.B i s * (u_t s + ∑ r : Fin d, K_t s r * (x_t ω r - μ_t r))) P :=
    integrable_finsetSum _ fun s _ ↦ hint_Bs s
  simp_rw [hdet_rew]
  rw [integral_add hint_A hint_B]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  · rw [integral_finsetSum _ fun r _ ↦ (hxInt r).const_mul (dyn.A i r)]
    refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul (dyn.A i r) (fun ω ↦ x_t ω r)
  · rw [integral_finsetSum _ fun s _ ↦ hint_Bs s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, integral_add (integrable_const (u_t s))
      (integrable_finsetSum _ fun r _ ↦ hint_sr s r), integral_const, probReal_univ, one_smul]
    have hzero_dev : ∫ ω, ∑ r : Fin d, K_t s r * (x_t ω r - μ_t r) ∂P = 0 := by
      rw [integral_finsetSum _ fun r _ ↦ hint_sr s r]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [integral_const_mul, integral_sub (hxInt r) (integrable_const (μ_t r)),
        integral_const, probReal_univ, one_smul]
      change K_t s r * (vecMean P x_t r - μ_t r) = 0
      rw [sub_self, mul_zero]
    rw [hzero_dev, add_zero]

/-- **State covariance recursion** (`\eqref{eq:st_cov}`, primal form) for the closed-loop
multiplicative-noise trajectory. -/
theorem covState_succ_eq {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ))
    (hwMeas : ∀ t, Measurable (w t))
    (hwZeroMean : ∀ t j, ∫ ω, w t ω j ∂P = 0)
    (hwUncorr : ∀ t j l, j ≠ l → ∫ ω, w t ω j * w t ω l ∂P = 0)
    (hwL2 : ∀ t j, MemLp (fun ω ↦ w t ω j) 2 P)
    (hindep : ∀ t, t < N →
      IndepFun (w t) (closedLoopStateTraj dyn pol P x₀ w t) P)
    {t : ℕ} (ht : t < N) :
    let x_t := closedLoopStateTraj dyn pol P x₀ w t
    let μ_t := vecMean P x_t
    let CovX_t := vecCov P x_t
    let K_t := pol.K ⟨t, ht⟩
    let u_t := pol.uBar ⟨t, ht⟩
    let Abar_t := dyn.A + dyn.B * K_t
    let σ_w : Fin q → ℝ := fun j ↦ ∫ ω, (w t ω j) ^ 2 ∂P
    let Dbar : Fin q → (Fin d → ℝ) := fun j ↦ dyn.C j *ᵥ μ_t + dyn.D j *ᵥ u_t
    vecCov P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) =
      Abar_t * CovX_t * Abar_tᵀ +
        (∑ j : Fin q, σ_w j • ((dyn.C j + dyn.D j * K_t) * CovX_t * (dyn.C j + dyn.D j * K_t)ᵀ)) +
        ∑ j : Fin q, σ_w j • Matrix.vecMulVec (Dbar j) (Dbar j) := by
  intro x_t μ_t CovX_t K_t u_t Abar_t σ_w Dbar
  have hxL2 := memLp_two_closedLoopStateTraj dyn pol P x₀ w hwMeas hwL2 hindep
  have hmean := meanState_succ_eq dyn pol P x₀ w hwMeas hwZeroMean hwL2 hindep ht
  have hxMeas : AEMeasurable x_t P :=
    aemeasurable_pi_iff.mpr fun r ↦ (hxL2 t r).aemeasurable
  let dx : Ω → (Fin d → ℝ) := fun ω ↦ x_t ω - μ_t
  have hdxL2 : ∀ r, MemLp (fun ω ↦ dx ω r) 2 P := fun r ↦
    (hxL2 t r).sub (memLp_const (μ_t r))
  have hdxMean : ∀ r, ∫ ω, dx ω r ∂P = 0 := fun r ↦ by
    dsimp [dx]
    rw [integral_sub ((hxL2 t r).integrable one_le_two) (integrable_const (μ_t r)),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hdev : ∀ ω, closedLoopStateTraj dyn pol P x₀ w (t + 1) ω -
      vecMean P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) =
      Abar_t *ᵥ dx ω +
        ∑ j : Fin q, (w t ω j) • ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) := by
    intro ω
    rw [closedLoopStateTraj_succ_of_lt dyn pol P x₀ w ht ω, hmean, multiplicativeNoiseStep_def,
      closedLoopControl_def]
    have hdet : dyn.A *ᵥ x_t ω + dyn.B *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) -
        (dyn.A *ᵥ μ_t + dyn.B *ᵥ u_t) = Abar_t *ᵥ dx ω := by
      dsimp only [Abar_t, dx]
      simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    have hnoise : ∀ j : Fin q,
        dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t)) =
          (dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j := by
      intro j
      dsimp only [Dbar, dx]
      have hx : x_t ω = (x_t ω - μ_t) + μ_t := (sub_add_cancel (x_t ω) μ_t).symm
      rw [hx, add_sub_cancel_right]
      simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      abel
    have hsum_eq : ∑ j : Fin q, (w t ω j) •
        (dyn.C j *ᵥ x_t ω + dyn.D j *ᵥ (u_t + K_t *ᵥ (x_t ω - μ_t))) =
        ∑ j : Fin q, (w t ω j) • ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (w t ω j • ·) (hnoise j)
    rw [hsum_eq, ← hdet]
    abel
  ext i k
  rw [vecCov_apply]
  let f₀ : Ω → ℝ := fun ω ↦ (Abar_t *ᵥ dx ω) i
  let g₀ : Ω → ℝ := fun ω ↦ (Abar_t *ᵥ dx ω) k
  let f₁ : Ω → ℝ := fun ω ↦ ∑ j : Fin q, w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i
  let g₁ : Ω → ℝ := fun ω ↦ ∑ l : Fin q, w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k
  have hfg_eq : ∀ ω,
      (closedLoopStateTraj dyn pol P x₀ w (t + 1) ω i -
        vecMean P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) i) *
      (closedLoopStateTraj dyn pol P x₀ w (t + 1) ω k -
        vecMean P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) k) =
      ((f₀ ω * g₀ ω + f₀ ω * g₁ ω) + f₁ ω * g₀ ω) + f₁ ω * g₁ ω := by
    intro ω
    have hi := congrFun (hdev ω) i
    have hk := congrFun (hdev ω) k
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi hk
    rw [hi, hk]
    dsimp [f₀, g₀, f₁, g₁]
    ring
  have hf₀L2 : MemLp f₀ 2 P := by
    have hrew : f₀ = fun ω ↦ (∑ r : Fin d, Abar_t i r * dx ω r) + 0 := by
      ext ω; simp [f₀, Matrix.mulVec, dotProduct]
    rw [hrew]
    exact memLp_two_linear_combo hdxL2 _ 0
  have hg₀L2 : MemLp g₀ 2 P := by
    have hrew : g₀ = fun ω ↦ (∑ r : Fin d, Abar_t k r * dx ω r) + 0 := by
      ext ω; simp [g₀, Matrix.mulVec, dotProduct]
    rw [hrew]
    exact memLp_two_linear_combo hdxL2 _ 0
  have hterm_L2 : ∀ (j : Fin q) (row : Fin d), MemLp
      (fun ω ↦ w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) row) 2 P := by
    intro j row
    let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦
      (∑ r : Fin d, (dyn.C j + dyn.D j * K_t) row r * (x r - μ_t r)) + Dbar j row
    have hφ : Measurable φ := measurable_pi_apply j
    have hψ : Measurable ψ :=
      (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.mul ((measurable_pi_apply r).sub measurable_const)).add measurable_const
    have hind_j : (fun ω ↦ φ (w t ω)) ⟂ᵢ[P] (fun ω ↦ ψ (x_t ω)) :=
      (hindep t ht).comp₀ (hwMeas t).aemeasurable hxMeas hφ.aemeasurable hψ.aemeasurable
    have hψL2 : MemLp (fun ω ↦ ψ (x_t ω)) 2 P := memLp_two_linear_combo hdxL2 _ _
    exact memLp_two_mul_of_indepFun hind_j (hwL2 t j) hψL2
  have hf₁L2 : MemLp f₁ 2 P := by
    have hrew : f₁ = ∑ j : Fin q, fun ω ↦
        w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i := by
      ext ω; simp [f₁]
    rw [hrew]
    exact memLp_finset_sum Finset.univ fun j _ ↦ hterm_L2 j i
  have hg₁L2 : MemLp g₁ 2 P := by
    have hrew : g₁ = ∑ l : Fin q, fun ω ↦
        w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k := by
      ext ω; simp [g₁]
    rw [hrew]
    exact memLp_finset_sum Finset.univ fun l _ ↦ hterm_L2 l k
  have hsplit : ∫ ω, (((f₀ ω * g₀ ω + f₀ ω * g₁ ω) + f₁ ω * g₀ ω) + f₁ ω * g₁ ω) ∂P =
      ((∫ ω, f₀ ω * g₀ ω ∂P + ∫ ω, f₀ ω * g₁ ω ∂P) + ∫ ω, f₁ ω * g₀ ω ∂P) +
        ∫ ω, f₁ ω * g₁ ω ∂P := by
    have h1 : Integrable (fun ω ↦ f₀ ω * g₀ ω) P := hf₀L2.integrable_mul hg₀L2
    have h2 : Integrable (fun ω ↦ f₀ ω * g₁ ω) P := hf₀L2.integrable_mul hg₁L2
    have h3 : Integrable (fun ω ↦ f₁ ω * g₀ ω) P := hf₁L2.integrable_mul hg₀L2
    have h4 : Integrable (fun ω ↦ f₁ ω * g₁ ω) P := hf₁L2.integrable_mul hg₁L2
    have h12 : ∫ ω, f₀ ω * g₀ ω + f₀ ω * g₁ ω ∂P =
        ∫ ω, f₀ ω * g₀ ω ∂P + ∫ ω, f₀ ω * g₁ ω ∂P := integral_add h1 h2
    have h123 : ∫ ω, (f₀ ω * g₀ ω + f₀ ω * g₁ ω) + f₁ ω * g₀ ω ∂P =
        (∫ ω, f₀ ω * g₀ ω ∂P + ∫ ω, f₀ ω * g₁ ω ∂P) + ∫ ω, f₁ ω * g₀ ω ∂P :=
      (integral_add (h1.add h2) h3).trans (congrArg (· + _) h12)
    exact (integral_add ((h1.add h2).add h3) h4).trans (congrArg (· + _) h123)
  simp_rw [hfg_eq]
  rw [hsplit]
  -- Cross terms ∫ f₀ * g₁ = 0 and ∫ f₁ * g₀ = 0
  have hcross1 : ∫ ω, f₀ ω * g₁ ω ∂P = 0 := by
    have hrew : ∀ ω, f₀ ω * g₁ ω = ∑ l : Fin q,
        w t ω l * (f₀ ω * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k) := by
      intro ω
      simp only [g₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finsetSum _ fun l _ ↦ ?_]
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      let φ : (Fin q → ℝ) → ℝ := fun v ↦ v l
      let ψ : (Fin d → ℝ) → ℝ := fun x ↦
        (Abar_t *ᵥ (x - μ_t)) i * ((dyn.C l + dyn.D l * K_t) *ᵥ (x - μ_t) + Dbar l) k
      have hφ : Measurable φ := measurable_pi_apply l
      have hψ : Measurable ψ := by
        dsimp [ψ]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        have hm1 : Measurable fun x : Fin d → ℝ ↦
            ∑ r : Fin d, Abar_t i r * (x r - μ_t r) :=
          Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)
        have hm2 : Measurable fun x : Fin d → ℝ ↦
            (∑ r : Fin d, (dyn.C l + dyn.D l * K_t) k r * (x r - μ_t r)) + Dbar l k :=
          (Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)).add
            measurable_const
        exact hm1.mul hm2
      have hind_l := (hindep t ht).integral_fun_comp_mul_comp
        (hwMeas t).aemeasurable hxMeas hφ.aestronglyMeasurable hψ.aestronglyMeasurable
      change ∫ ω, φ (w t ω) * ψ (x_t ω) ∂P = 0
      rw [hind_l, show (∫ ω, φ (w t ω) ∂P) = 0 from hwZeroMean t l, zero_mul]
    · have hassoc : (fun ω ↦ w t ω l * (f₀ ω * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k)) =
          fun ω ↦ f₀ ω * (w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k) := by
        ext ω; ring
      rw [hassoc]
      exact hf₀L2.integrable_mul (hterm_L2 l k)
  have hcross2 : ∫ ω, f₁ ω * g₀ ω ∂P = 0 := by
    have hrew : ∀ ω, f₁ ω * g₀ ω = ∑ j : Fin q,
        w t ω j * (((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i * g₀ ω) := by
      intro ω
      simp only [f₁, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finsetSum _ fun j _ ↦ ?_]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j
      let ψ : (Fin d → ℝ) → ℝ := fun x ↦
        ((dyn.C j + dyn.D j * K_t) *ᵥ (x - μ_t) + Dbar j) i * (Abar_t *ᵥ (x - μ_t)) k
      have hφ : Measurable φ := measurable_pi_apply j
      have hψ : Measurable ψ := by
        dsimp [ψ]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        have hm1 : Measurable fun x : Fin d → ℝ ↦
            (∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * (x r - μ_t r)) + Dbar j i :=
          (Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)).add
            measurable_const
        have hm2 : Measurable fun x : Fin d → ℝ ↦
            ∑ r : Fin d, Abar_t k r * (x r - μ_t r) :=
          Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)
        exact hm1.mul hm2
      have hind_j := (hindep t ht).integral_fun_comp_mul_comp
        (hwMeas t).aemeasurable hxMeas hφ.aestronglyMeasurable hψ.aestronglyMeasurable
      change ∫ ω, φ (w t ω) * ψ (x_t ω) ∂P = 0
      rw [hind_j, show (∫ ω, φ (w t ω) ∂P) = 0 from hwZeroMean t j, zero_mul]
    · have hassoc : (fun ω ↦ w t ω j * (((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i * g₀ ω)) =
          fun ω ↦ (w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i) * g₀ ω := by
        ext ω; ring
      rw [hassoc]
      exact (hterm_L2 j i).integrable_mul hg₀L2
  rw [hcross1, hcross2, add_zero, add_zero]
  -- Helper for congruence expectation ∫ (M *ᵥ dx) i * (M *ᵥ dx) k = (M * CovX_t * Mᵀ) i k
  have hcongr_exp : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      ∫ ω, (M *ᵥ dx ω) i * (M *ᵥ dx ω) k ∂P = (M * CovX_t * Mᵀ) i k := by
    intro M
    have hint_rs : ∀ r s, Integrable (fun ω ↦ M i r * (M k s * (dx ω r * dx ω s))) P :=
      fun r s ↦ ((hdxL2 r).integrable_mul (hdxL2 s)).const_mul (M k s) |>.const_mul (M i r)
    have hrew : ∀ ω, (M *ᵥ dx ω) i * (M *ᵥ dx ω) k =
        ∑ r : Fin d, ∑ s : Fin d, M i r * (M k s * (dx ω r * dx ω s)) := by
      intro ω
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hrew]
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_rs r s]
    simp_rw [integral_finsetSum _ fun s _ ↦ hint_rs _ s]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      show ∫ ω, dx ω r * dx ω s ∂P = CovX_t r s from (vecCov_apply P x_t r s).symm]
    ring
  have hdet_cov : ∫ ω, f₀ ω * g₀ ω ∂P = (Abar_t * CovX_t * Abar_tᵀ) i k := hcongr_exp Abar_t
  -- Noise-noise expectation ∫ f₁ * g₁
  have hnoise_cov : ∫ ω, f₁ ω * g₁ ω ∂P =
      (∑ j : Fin q, σ_w j • ((dyn.C j + dyn.D j * K_t) * CovX_t * (dyn.C j + dyn.D j * K_t)ᵀ)) i k +
        (∑ j : Fin q, σ_w j • Matrix.vecMulVec (Dbar j) (Dbar j)) i k := by
    have hint_jl : ∀ j l : Fin q, Integrable
        (fun ω ↦ (w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i) *
          (w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k)) P :=
      fun j l ↦ (hterm_L2 j i).integrable_mul (hterm_L2 l k)
    have hrew : ∀ ω, f₁ ω * g₁ ω = ∑ j : Fin q, ∑ l : Fin q,
        (w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i) *
          (w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k) := by
      intro ω
      dsimp only [f₁, g₁]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hrew]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_jl j l]
    simp_rw [integral_finsetSum _ fun l _ ↦ hint_jl _ l]
    have hsplit_jl : ∀ j l : Fin q,
        ∫ ω, (w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i) *
          (w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k) ∂P =
        (∫ ω, w t ω j * w t ω l ∂P) *
          ∫ ω, ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i *
            ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k ∂P := by
      intro j l
      let φ : (Fin q → ℝ) → ℝ := fun v ↦ v j * v l
      let ψ : (Fin d → ℝ) → ℝ := fun x ↦
        ((dyn.C j + dyn.D j * K_t) *ᵥ (x - μ_t) + Dbar j) i *
          ((dyn.C l + dyn.D l * K_t) *ᵥ (x - μ_t) + Dbar l) k
      have hφ : Measurable φ := (measurable_pi_apply j).mul (measurable_pi_apply l)
      have hψ : Measurable ψ := by
        dsimp [ψ]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        have hm1 : Measurable fun x : Fin d → ℝ ↦
            (∑ r : Fin d, (dyn.C j + dyn.D j * K_t) i r * (x r - μ_t r)) + Dbar j i :=
          (Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)).add
            measurable_const
        have hm2 : Measurable fun x : Fin d → ℝ ↦
            (∑ r : Fin d, (dyn.C l + dyn.D l * K_t) k r * (x r - μ_t r)) + Dbar l k :=
          (Finset.measurable_sum _ fun r _ ↦
            measurable_const.mul ((measurable_pi_apply r).sub measurable_const)).add
            measurable_const
        exact hm1.mul hm2
      have hind_jl := (hindep t ht).integral_fun_comp_mul_comp
        (hwMeas t).aemeasurable hxMeas hφ.aestronglyMeasurable hψ.aestronglyMeasurable
      have hcomm : (fun ω ↦ (w t ω j * ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i) *
          (w t ω l * ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k)) =
          fun ω ↦ φ (w t ω) * ψ (x_t ω) := by
        ext ω; dsimp [φ, ψ, dx]; ring
      rw [hcomm, hind_jl]
    simp_rw [hsplit_jl]
    have hdiag : ∑ j : Fin q, ∑ l : Fin q,
        (∫ ω, w t ω j * w t ω l ∂P) *
          ∫ ω, ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i *
            ((dyn.C l + dyn.D l * K_t) *ᵥ dx ω + Dbar l) k ∂P =
        ∑ j : Fin q, σ_w j *
          ∫ ω, ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i *
            ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) k ∂P := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [σ_w, sq]
      · intro l _ hlj
        rw [hwUncorr t j l hlj.symm, zero_mul]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hdiag]
    have hdiag_j : ∀ j : Fin q,
        ∫ ω, ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) i *
          ((dyn.C j + dyn.D j * K_t) *ᵥ dx ω + Dbar j) k ∂P =
        ((dyn.C j + dyn.D j * K_t) * CovX_t * (dyn.C j + dyn.D j * K_t)ᵀ) i k +
          Dbar j i * Dbar j k := by
      intro j
      set M_j := dyn.C j + dyn.D j * K_t
      have hmL2i : MemLp (fun ω ↦ (M_j *ᵥ dx ω) i) 2 P := by
        have hrew : (fun ω ↦ (M_j *ᵥ dx ω) i) = fun ω ↦ (∑ r : Fin d, M_j i r * dx ω r) + 0 := by
          ext ω; simp [Matrix.mulVec, dotProduct]
        rw [hrew]
        exact memLp_two_linear_combo hdxL2 _ 0
      have hmL2k : MemLp (fun ω ↦ (M_j *ᵥ dx ω) k) 2 P := by
        have hrew : (fun ω ↦ (M_j *ᵥ dx ω) k) = fun ω ↦ (∑ r : Fin d, M_j k r * dx ω r) + 0 := by
          ext ω; simp [Matrix.mulVec, dotProduct]
        rw [hrew]
        exact memLp_two_linear_combo hdxL2 _ 0
      have hmZero : ∀ row, ∫ ω, (M_j *ᵥ dx ω) row ∂P = 0 := by
        intro row
        simp only [Matrix.mulVec, dotProduct]
        rw [integral_finsetSum _ fun r _ ↦ ((hdxL2 r).integrable one_le_two).const_mul (M_j row r)]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [integral_const_mul, hdxMean r, mul_zero]
      have hexp : ∀ ω, ((M_j *ᵥ dx ω) i + Dbar j i) * ((M_j *ᵥ dx ω) k + Dbar j k) =
          (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k +
            Dbar j k * (M_j *ᵥ dx ω) i + Dbar j i * (M_j *ᵥ dx ω) k +
            Dbar j i * Dbar j k := fun ω ↦ by ring
      simp only [Pi.add_apply]
      simp_rw [hexp]
      have ha1 : Integrable (fun ω ↦ (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k) P :=
        hmL2i.integrable_mul hmL2k
      have ha2 : Integrable (fun ω ↦ Dbar j k * (M_j *ᵥ dx ω) i) P :=
        (hmL2i.integrable one_le_two).const_mul _
      have ha3 : Integrable (fun ω ↦ Dbar j i * (M_j *ᵥ dx ω) k) P :=
        (hmL2k.integrable one_le_two).const_mul _
      have ha4 : Integrable (fun _ : Ω ↦ Dbar j i * Dbar j k) P := integrable_const _
      have h12 : ∫ ω, (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k + Dbar j k * (M_j *ᵥ dx ω) i ∂P =
          ∫ ω, (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k ∂P + ∫ ω, Dbar j k * (M_j *ᵥ dx ω) i ∂P :=
        integral_add ha1 ha2
      have h123 : ∫ ω, ((M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k + Dbar j k * (M_j *ᵥ dx ω) i) +
          Dbar j i * (M_j *ᵥ dx ω) k ∂P =
          (∫ ω, (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k ∂P + ∫ ω, Dbar j k * (M_j *ᵥ dx ω) i ∂P) +
            ∫ ω, Dbar j i * (M_j *ᵥ dx ω) k ∂P :=
        (integral_add (ha1.add ha2) ha3).trans (congrArg (· + _) h12)
      have h1234 : ∫ ω, (((M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k + Dbar j k * (M_j *ᵥ dx ω) i) +
          Dbar j i * (M_j *ᵥ dx ω) k) + Dbar j i * Dbar j k ∂P =
          ((∫ ω, (M_j *ᵥ dx ω) i * (M_j *ᵥ dx ω) k ∂P + ∫ ω, Dbar j k * (M_j *ᵥ dx ω) i ∂P) +
            ∫ ω, Dbar j i * (M_j *ᵥ dx ω) k ∂P) + ∫ _ : Ω, Dbar j i * Dbar j k ∂P :=
        (integral_add ((ha1.add ha2).add ha3) ha4).trans (congrArg (· + _) h123)
      rw [h1234, integral_const_mul, integral_const_mul, hmZero i, hmZero k, mul_zero, mul_zero,
        add_zero, add_zero, integral_const, probReal_univ, one_smul, hcongr_exp M_j]
    simp_rw [hdiag_j, mul_add, Finset.sum_add_distrib]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [hdet_cov, hnoise_cov]
  simp only [Matrix.add_apply]
  ring

/-- Congruence-variable form of the covariance recursion (`\eqref{eq:st_cov}`):
when `\Sigma_t^x \succ 0`, substituting `U_t = K_t * \Sigma_t^x` and
`\bar{C}_{j,t} = C_j \Sigma_t^x + D_j U_t` gives the congruence covariance update. -/
theorem covState_succ_eq_congruence {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) [IsProbabilityMeasure P] (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ))
    (hwMeas : ∀ t, Measurable (w t))
    (hwZeroMean : ∀ t j, ∫ ω, w t ω j ∂P = 0)
    (hwUncorr : ∀ t j l, j ≠ l → ∫ ω, w t ω j * w t ω l ∂P = 0)
    (hwL2 : ∀ t j, MemLp (fun ω ↦ w t ω j) 2 P)
    (hindep : ∀ t, t < N →
      IndepFun (w t) (closedLoopStateTraj dyn pol P x₀ w t) P)
    {t : ℕ} (ht : t < N)
    (hPD : (vecCov P (closedLoopStateTraj dyn pol P x₀ w t)).PosDef) :
    let x_t := closedLoopStateTraj dyn pol P x₀ w t
    let μ_t := vecMean P x_t
    let CovX_t := vecCov P x_t
    let K_t := pol.K ⟨t, ht⟩
    let u_t := pol.uBar ⟨t, ht⟩
    let U_t := K_t * CovX_t
    let Abar_t := dyn.A + dyn.B * K_t
    let Cbar : Fin q → Matrix (Fin d) (Fin d) ℝ := fun j ↦ dyn.C j * CovX_t + dyn.D j * U_t
    let Dbar : Fin q → (Fin d → ℝ) := fun j ↦ dyn.C j *ᵥ μ_t + dyn.D j *ᵥ u_t
    let σ_w : Fin q → ℝ := fun j ↦ ∫ ω, (w t ω j) ^ 2 ∂P
    vecCov P (closedLoopStateTraj dyn pol P x₀ w (t + 1)) =
      Abar_t * CovX_t * Abar_tᵀ +
        (∑ j : Fin q, σ_w j • (Cbar j * CovX_t⁻¹ * (Cbar j)ᵀ)) +
        ∑ j : Fin q, σ_w j • Matrix.vecMulVec (Dbar j) (Dbar j) := by
  intro x_t μ_t CovX_t K_t u_t U_t Abar_t Cbar Dbar σ_w
  have hcov := covState_succ_eq dyn pol P x₀ w hwMeas hwZeroMean hwUncorr hwL2 hindep ht
  dsimp only [CovX_t, Cbar, U_t, K_t, x_t] at hcov ⊢
  rw [hcov]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  set Sx := vecCov P (closedLoopStateTraj dyn pol P x₀ w t)
  set Kt := pol.K ⟨t, ht⟩
  have hCbar : dyn.C j * Sx + dyn.D j * (Kt * Sx) = (dyn.C j + dyn.D j * Kt) * Sx := by
    rw [Matrix.add_mul, Matrix.mul_assoc]
  have hSymm : Sxᵀ = Sx := isSymm_vecCov P _
  have hright : Sx⁻¹ * (Sx * (dyn.C j + dyn.D j * Kt)ᵀ) = (dyn.C j + dyn.D j * Kt)ᵀ := by
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Sx (isUnit_iff_ne_zero.mpr hPD.det_pos.ne'), Matrix.one_mul]
  rw [hCbar, Matrix.transpose_mul, hSymm,
    Matrix.mul_assoc ((dyn.C j + dyn.D j * Kt) * Sx), hright]

end ClosedLoop

/-! ### Finite-Horizon Objective and Baseline Stochastic Optimal Control Problem -/

section BaselineSOCP

/-- Realized finite-horizon quadratic cost `\mathbb{J}_N(\bar{x}, u, w)` (`\eqref{eq:tot_cost}`). -/
def realizedHorizonCost {d m N : ℕ} (obj : QuadraticControlObjective d m)
    (x : ℕ → (Fin d → ℝ)) (u : Fin N → (Fin m → ℝ)) : ℝ :=
  x N ⬝ᵥ (obj.S *ᵥ x N) +
    ∑ t : Fin N, (x t.1 ⬝ᵥ (obj.Q *ᵥ x t.1) + u t ⬝ᵥ (obj.R *ᵥ u t))

/-- Definitional formula for `realizedHorizonCost`. -/
lemma realizedHorizonCost_def {d m N : ℕ} (obj : QuadraticControlObjective d m)
    (x : ℕ → (Fin d → ℝ)) (u : Fin N → (Fin m → ℝ)) :
    realizedHorizonCost obj x u =
      x N ⬝ᵥ (obj.S *ᵥ x N) +
        ∑ t : Fin N, (x t.1 ⬝ᵥ (obj.Q *ᵥ x t.1) + u t ⬝ᵥ (obj.R *ᵥ u t)) :=
  rfl

/-- Expected finite-horizon cost `𝔼_{\bar{x}}[\mathbb{J}_N(\bar{x}, u, w)]`
(`\eqref{eq:baseline_SOCP}`). -/
noncomputable def expectedHorizonCost {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (pol : AffineDeviationPolicy d m N) (P : Measure Ω) (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ)) : ℝ :=
  ∫ ω, realizedHorizonCost obj
    (fun t ↦ closedLoopStateTraj dyn pol P x₀ w t ω)
    (fun t ↦ closedLoopControlTraj dyn pol P x₀ w t ω) ∂P

/-- Definitional formula for `expectedHorizonCost`. -/
lemma expectedHorizonCost_def {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (pol : AffineDeviationPolicy d m N) (P : Measure Ω) (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ)) :
    expectedHorizonCost dyn obj pol P x₀ w =
      ∫ ω, realizedHorizonCost obj
        (fun t ↦ closedLoopStateTraj dyn pol P x₀ w t ω)
        (fun t ↦ closedLoopControlTraj dyn pol P x₀ w t ω) ∂P :=
  rfl

/-- Concatenated state-action vector `h_t = (x_t, u_t) ∈ ℝ^{d + m}`
(`\eqref{eq:chance_constraints}`). -/
def concatStateAction {d m : ℕ} (x : Fin d → ℝ) (u : Fin m → ℝ) : Fin (d + m) → ℝ :=
  Fin.append x u

/-- Definitional formula for `concatStateAction`. -/
lemma concatStateAction_def {d m : ℕ} (x : Fin d → ℝ) (u : Fin m → ℝ) :
    concatStateAction x u = Fin.append x u := rfl

/-- Stage state-action expected quadratic constraint `\eqref{eq:chance_constraints}`. -/
def SatisfiesStateActionConstraint {d m : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : Measure Ω) (c : StateActionQuadConstraint d m)
    (x_t : Ω → (Fin d → ℝ)) (u_t : Ω → (Fin m → ℝ)) : Prop :=
  (∫ ω, (let h := concatStateAction (x_t ω) (u_t ω); h ⬝ᵥ (c.H *ᵥ h) + c.f ⬝ᵥ h) ∂P) ≤
    c.rhs

/-- Stage state-only expected quadratic constraint `\eqref{eq:chance_constraints}`. -/
def SatisfiesStateConstraint {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : Measure Ω) (c : StateQuadConstraint d) (x_t : Ω → (Fin d → ℝ)) : Prop :=
  (∫ ω, (x_t ω ⬝ᵥ (c.Hx *ᵥ x_t ω) + c.fx ⬝ᵥ x_t ω) ∂P) ≤ c.rhs

/-- Terminal expected quadratic constraint `𝔼[x_Nᵀ \mathbb{M}_F x_N] ≤ α`
(`\eqref{eq:baseline_SOCP}`). -/
def SatisfiesTerminalConstraint {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (P : Measure Ω) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (x_N : Ω → (Fin d → ℝ)) : Prop :=
  (∫ ω, x_N ω ⬝ᵥ (MF *ᵥ x_N ω) ∂P) ≤ α

/-- Policy feasibility for the baseline stochastic optimal control problem
(`\eqref{eq:baseline_SOCP}`). -/
def IsBaselineSOCPFeasible {d m q N L₁ L₂ : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (P : Measure Ω) (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ))
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (pol : AffineDeviationPolicy d m N) : Prop :=
  let x := closedLoopStateTraj dyn pol P x₀ w
  let u := closedLoopControlTraj dyn pol P x₀ w
  (∀ (t : Fin N) (l : Fin L₁), SatisfiesStateActionConstraint P (cSA l) (x t.1) (u t)) ∧
    (∀ (t : Fin N) (l : Fin L₂), SatisfiesStateConstraint P (cS l) (x t.1)) ∧
    SatisfiesTerminalConstraint P MF α (x N)

/-- Extended-real optimal value of the baseline stochastic optimal control problem
(`\eqref{eq:baseline_SOCP}`). -/
noncomputable def baselineSOCPValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : EReal :=
  sInf ((fun pol : AffineDeviationPolicy d m N ↦
    (expectedHorizonCost dyn obj pol P x₀ w : EReal)) ''
    {pol : AffineDeviationPolicy d m N | IsBaselineSOCPFeasible dyn P x₀ w cSA cS MF α pol})

/-- Definitional formula for `baselineSOCPValue`. -/
lemma baselineSOCPValue_def {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (P : Measure Ω) (x₀ : Fin d → ℝ) (w : ℕ → Ω → (Fin q → ℝ))
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    baselineSOCPValue N dyn obj P x₀ w cSA cS MF α =
      sInf ((fun pol : AffineDeviationPolicy d m N ↦
        (expectedHorizonCost dyn obj pol P x₀ w : EReal)) ''
        {pol : AffineDeviationPolicy d m N |
          IsBaselineSOCPFeasible dyn P x₀ w cSA cS MF α pol}) :=
  rfl

end BaselineSOCP

end Papers.arxiv_2408_15193
