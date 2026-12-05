module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Paolo Frasca, Elena
   Panteley, "SIS epidemics on open networks: A replacement-based approximation",
   arXiv:2403.16727 (v1), https://arxiv.org/abs/2403.16727. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SIS Epidemic Model on Closed Networks

Formalizes Section II of Vizuete, Frasca, and Panteley (`arXiv:2403.16727v1`), establishing the
continuous-time Susceptible-Infected-Susceptible (SIS) epidemic dynamics over a closed undirected
network of $n$ agents, the normalized quadratic aggregate Lyapunov function
$V(x) = \frac{1}{n} \|x\|^2$, its uniform bounds on $[0, 1]^n$, the Rayleigh dissipation
inequality $\dot{V}(x(t)) \le 2(\beta \lambda_1 - \delta) V(x(t))$, the integral and exponential
comparison bounds, and the global stability analysis of the disease-free equilibrium $x = 0$.

## Main declarations

* `Papers.«arxiv-2403.16727».sisVectorFieldCoord`: componentwise SIS ODE vector field
  $-\delta x_i + \sum_{j=1}^n a_{ij} \beta x_j (1 - x_i)$.
* `Papers.«arxiv-2403.16727».sisVectorField`: matrix-vector SIS ODE vector field
  $(\beta A - \delta I) x - \beta \mathrm{diag}(x) A x$ (`\label{eq:epidemics_network}`).
* `Papers.«arxiv-2403.16727».exists_unit_dotProduct_mulVec_eq_maxEigenvalue`: attains the largest
  eigenvalue `Matrix.IsHermitian.maxEigenvalue` of a real symmetric adjacency matrix $A$ on a unit
  vector.
* `Papers.«arxiv-2403.16727».aggregateV`: normalized aggregate Lyapunov function
  $V(x) = \frac{1}{n} \sum_{i=1}^n x_i^2$ (`\label{eq:aggregate_function_norm}`).
* `Papers.«arxiv-2403.16727».sisDriftV`: continuous-time drift
  $\omega(x) = \frac{2}{n} (x^T (\beta A - \delta I) x - \beta x^T X A x)$ of $V(x)$ along the SIS
  dynamics (`\label{eq:original_dynamics_V}`).
* `Papers.«arxiv-2403.16727».sisDriftV_le`: Rayleigh dissipation bound
  $\dot{V}(x(t)) \le 2(\beta \lambda_1 - \delta) V(x(t))$ (`\label{eq:mapping_f_norm}`).
* `Papers.«arxiv-2403.16727».aggregateV_le_integral_sis`: integral comparison inequality
  $V(x(t)) \le V(x(0)) + 2(\beta \lambda_1 - \delta) \int_0^t V(x(\tau))\, d\tau$
  (`\label{eq:SIS_continuous_dynamics}`).
* `Papers.arxiv_2403_16727.stability_condition_iff` (`stability_condition_iff`): equivalence
  between the dimensionless stability condition $\lambda_1 \frac{\beta}{\delta} < 1$
  (`\label{eq:stability_condition_graph}`) and the negative Lyapunov decay rate
  $\beta \lambda_1 - \delta < 0$ for $\delta > 0$.
* `Papers.«arxiv-2403.16727».prop_stability_epidemics`: exponential and asymptotic decay of
  $V(x(t))$ and $x(t)$ to $0$ under $\lambda_1 \frac{\beta}{\delta} < 1$
  (`\label{prop:stability_epidemics}`, `\label{eq:stability_condition_graph}`,
  `\label{eq:limit_V}`).
* `Papers.arxiv_2403_16727.twoNode_critical_threshold_not_lt_one`
  (`twoNode_critical_threshold_not_lt_one`): verifies $\lambda_1 \frac{\beta}{\delta} = 1 \not< 1$
  on `twoNodeAdj` at $\beta = \delta = 1$.
* `Papers.«arxiv-2403.16727».twoNode_critical_global_asymptotic_stability`: critical-threshold
  ($\lambda_1 \frac{\beta}{\delta} = 1$) global asymptotic stability on the connected 2-agent
  undirected network $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, showing that the strict
  inequality $\lambda_1 \frac{\beta}{\delta} < 1$ characterizes global exponential stability while
  global asymptotic stability persists at $\lambda_1 \frac{\beta}{\delta} = 1$.
* `Papers.«arxiv-2403.16727».twoNode_critical_forall_trajectories_converge`: proves Lyapunov
  stability, explicit algebraic decay $V(x(t)) \le V(x(0)) / (1 + V(x(0)) t)$, and global
  attraction $x(t) \to 0$ for every $[0, 1]^2$-valued SIS trajectory on `twoNodeAdj` at
  $\beta = \delta = 1$.
* `Papers.«arxiv-2403.16727».eq_original_dynamics_V_literal_counterexample`: finite counterexample
  showing that omitting the outer factor $\frac{2}{n}$ from the cubic term in
  `\label{eq:original_dynamics_V}` (`SIS.tex:165`) yields $-8 \neq -6 = \omega(x)$ on $K_3$ with
  $\beta = 1$, $\delta = 3$.

## Source correspondence

* `SIS.tex`, Section II (`lines 123–176`):
  `\label{eq:epidemics_network}`, `\label{prop:stability_epidemics}`,
  `\label{eq:stability_condition_graph}`, `\label{eq:aggregate_function_norm}`,
  `\label{eq:limit_V}`, `\label{eq:bounded_aggregate_function}`,
  `\label{eq:original_dynamics_V}`, `\label{eq:mapping_f_norm}`,
  `\label{eq:SIS_continuous_dynamics}`.

## Formalization Notes

* In `prop:stability_epidemics` (`SIS.tex:139–144`), the recalled characterization from
  Lajmanovich and Yorke (1976) is stated with the strict inequality
  $\lambda_1 \frac{\beta}{\delta} < 1$
  as an "if and only if" condition for global asymptotic stability of $x = 0$. In Lajmanovich and
  Yorke (1976), global asymptotic stability of $x = 0$ on $[0, 1]^n$ holds for
  $\lambda_1 \frac{\beta}{\delta} \le 1$, whereas $\lambda_1 \frac{\beta}{\delta} < 1$ is
  necessary and sufficient for global exponential stability (strict negativity of the quadratic
  Lyapunov decay rate $2(\beta \lambda_1 - \delta) < 0$). See `README.md` (`## Formalization
  Notes`), `stability_condition_iff`, `twoNode_critical_threshold_not_lt_one`,
  `twoNode_critical_global_asymptotic_stability`, and
  `twoNode_critical_forall_trajectories_converge`.
* In `\label{eq:original_dynamics_V}` (`SIS.tex:165`), the displayed formula omits the outer
  factor $\frac{2}{n}$ on the cubic term $-\beta x^T X A x$, whereas the subsequent Section V
  derivations (`SIS.tex:356, 360, 362, 381, 387`) include it. See
  `eq_original_dynamics_V_literal_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16727

open Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-! ### Section II: Closed-Network SIS Vector Field and Aggregate Function -/

section VectorField

variable {n : ℕ}

/-- Componentwise SIS epidemic vector field on a network of $n$ agents (`SIS.tex:129`):
$\dot{x}_i = -\delta x_i + \sum_{j=1}^n a_{ij} \beta x_j (1 - x_i)$. -/
def sisVectorFieldCoord (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  -δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)

theorem sisVectorFieldCoord_def (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) :
    sisVectorFieldCoord A β δ x =
      fun i ↦ -δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i) :=
  rfl

@[simp]
theorem sisVectorFieldCoord_apply (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    sisVectorFieldCoord A β δ x i = -δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i) :=
  rfl

/-- Matrix-vector SIS epidemic vector field on a network of $n$ agents
(`\label{eq:epidemics_network}`, `SIS.tex:134`):
$\dot{x} = (\beta A - \delta I) x - \beta \mathrm{diag}(x) A x$. -/
def sisVectorField (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x -
    β • ((Matrix.diagonal x * A) *ᵥ x)

theorem sisVectorField_def (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) (x : Fin n → ℝ) :
    sisVectorField A β δ x =
      (β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x -
        β • ((Matrix.diagonal x * A) *ᵥ x) :=
  rfl

/-- The matrix-vector SIS formulation (`\label{eq:epidemics_network}`) agrees coordinatewise with
the individual agent dynamics (`SIS.tex:129`). -/
theorem sisVectorField_apply (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    sisVectorField A β δ x i = sisVectorFieldCoord A β δ x i := by
  simp only [sisVectorField, sisVectorFieldCoord, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec, dotProduct, diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum :
      β * (∑ j : Fin n, A i j * x j) - β * x i * (∑ j : Fin n, A i j * x j) =
        ∑ j : Fin n, A i j * β * x j * (1 - x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- The state $x = 0$ is an equilibrium (the disease-free equilibrium) of the SIS network system
(`\label{eq:epidemics_network}`). -/
@[simp]
theorem sisVectorField_zero (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) :
    sisVectorField A β δ 0 = 0 := by
  ext i
  simp [sisVectorField_apply]

/-- Normalized quadratic aggregate Lyapunov function
$V(x) = \frac{1}{n} \|x\|^2 = \frac{1}{n} \sum_{i=1}^n x_i^2$
(`\label{eq:aggregate_function_norm}`, `SIS.tex:148`). -/
noncomputable def aggregateV (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2

theorem aggregateV_def (x : Fin n → ℝ) :
    aggregateV x = (1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2 :=
  rfl

/-- Expressing `aggregateV` via the inner dot product $x^T x$. -/
theorem aggregateV_eq_dotProduct (x : Fin n → ℝ) :
    aggregateV x = (1 / (n : ℝ)) * (x ⬝ᵥ x) := by
  simp only [aggregateV, dotProduct, sq]

/-- Expressing `aggregateV` via the Euclidean $L^2$ norm $\|x\|^2$ on `EuclideanSpace ℝ (Fin n)`
(`\label{eq:aggregate_function_norm}`). -/
theorem aggregateV_eq_euclideanNorm_sq (x : Fin n → ℝ) :
    aggregateV x = (1 / (n : ℝ)) * ‖(WithLp.equiv 2 (Fin n → ℝ)).symm x‖ ^ 2 := by
  rw [aggregateV, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs]

@[simp]
theorem aggregateV_zero : aggregateV (0 : Fin n → ℝ) = 0 := by
  simp [aggregateV]

/-- Non-negativity of the aggregate Lyapunov function: $0 \le V(x)$
(`\label{eq:bounded_aggregate_function}`, `SIS.tex:158`). -/
theorem aggregateV_nonneg (x : Fin n → ℝ) : 0 ≤ aggregateV x := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- Upper bound $V(x) \le 1$ for any state $x \in [0, 1]^n$ when $n > 0$
(`\label{eq:bounded_aggregate_function}`, `SIS.tex:158`). -/
theorem aggregateV_le_one (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1) :
    aggregateV x ≤ 1 := by
  rw [aggregateV]
  have hsum : ∑ i : Fin n, (x i) ^ 2 ≤ (n : ℝ) := by
    calc ∑ i : Fin n, (x i) ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 : 0 ≤ x i := (hx i).1
          have h1 : x i ≤ 1 := (hx i).2
          nlinarith
      _ = (n : ℝ) := by simp
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [one_div, inv_mul_le_iff₀ hn', mul_one]
  exact hsum

/-- Uniform bounds $0 \le V(x) \le 1$ on $[0, 1]^n$ for $n > 0$
(`\label{eq:bounded_aggregate_function}`, `SIS.tex:158`). -/
theorem aggregateV_mem_Icc (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1) :
    aggregateV x ∈ Icc (0 : ℝ) 1 :=
  ⟨aggregateV_nonneg x, aggregateV_le_one hn hx⟩

/-- When $n > 0$, the aggregate function $V(x)$ vanishes if and only if $x = 0$. -/
theorem aggregateV_eq_zero_iff (hn : 0 < n) {x : Fin n → ℝ} :
    aggregateV x = 0 ↔ x = 0 := by
  have hn' : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [aggregateV, mul_eq_zero, or_iff_right hn',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

end VectorField

/-! ### Largest Eigenvalue and Rayleigh Quotient Inequality -/

section Eigenvalue

variable {n : ℕ}

/-- The top eigenvalue $\lambda_1$ is attained as a Rayleigh quotient on a unit vector. -/
theorem exists_unit_dotProduct_mulVec_eq_maxEigenvalue [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (A *ᵥ v) = hA.maxEigenvalue := by
  let i₀ : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  let j₀ : Fin n := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) i₀
  let u : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis j₀
  refine ⟨WithLp.equiv 2 (Fin n → ℝ) u, ?_, ?_⟩
  · have hu : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j₀
    have hsq : ‖u‖ ^ 2 = (WithLp.equiv 2 (Fin n → ℝ) u) ⬝ᵥ (WithLp.equiv 2 (Fin n → ℝ) u) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hu, one_pow]
  · have heig := hA.eigenvalues_eq j₀
    have hrew : hA.eigenvalues j₀ = hA.maxEigenvalue := by
      rw [hA.maxEigenvalue_def]
      simp [Matrix.IsHermitian.eigenvalues, j₀, i₀]
    rw [← hrew, heig]
    simp [u]

end Eigenvalue

/-! ### Lyapunov Derivative and Dissipation Bounds along Closed-Network SIS Dynamics -/

section LyapunovDynamics

variable {n : ℕ}

/-- Continuous-time drift $\omega(x)$ of the aggregate Lyapunov function $V(x)$ along the SIS
dynamics (`\label{eq:original_dynamics_V}`, `SIS.tex:165` and `SIS.tex:362`):
$\omega(x) = \frac{2}{n} (x^T (\beta A - \delta I) x - \beta x^T \mathrm{diag}(x) A x)$. -/
noncomputable def sisDriftV (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (2 / (n : ℝ)) *
    (x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) -
      β * (x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x)))

theorem sisDriftV_def (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ) (x : Fin n → ℝ) :
    sisDriftV A β δ x =
      (2 / (n : ℝ)) *
        (x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) -
          β * (x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x))) :=
  rfl

/-- The drift $\omega(x)$ equals $\frac{2}{n} x^T \dot{x}$ where $\dot{x}$ is the SIS vector field
(`\label{eq:original_dynamics_V}`, `SIS.tex:164–165`). -/
theorem sisDriftV_eq_two_div_n_dotProduct (A : Matrix (Fin n) (Fin n) ℝ) (β δ : ℝ)
    (x : Fin n → ℝ) :
    sisDriftV A β δ x = (2 / (n : ℝ)) * (x ⬝ᵥ sisVectorField A β δ x) := by
  simp only [sisDriftV, sisVectorField, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Exact coordinate expansion of the cubic interaction term $x^T \mathrm{diag}(x) A x$:
$x^T X A x = \sum_{i, j} a_{ij} x_i^2 x_j$. -/
theorem dotProduct_diagonal_mul_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * (x i) ^ 2 * x j := by
  rw [← mulVec_mulVec]
  simp only [dotProduct, mulVec, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Non-negativity of the cubic SIS damping term $x^T X A x \ge 0$ when $a_{ij} \ge 0$ and
$x_i \ge 0$ (`SIS.tex:169`). -/
theorem dotProduct_diagonal_mul_mulVec_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {x : Fin n → ℝ}
    (hx_nonneg : ∀ i : Fin n, 0 ≤ x i) :
    0 ≤ x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) := by
  rw [dotProduct_diagonal_mul_mulVec]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hA_nonneg i j) (sq_nonneg (x i))) (hx_nonneg j)

/-- Dropping the non-negative cubic term gives the upper bound
$\omega(x) \le \frac{2}{n} x^T (\beta A - \delta I) x$ (`SIS.tex:166`). -/
theorem sisDriftV_le_quadratic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ)
    {x : Fin n → ℝ} (hx_nonneg : ∀ i : Fin n, 0 ≤ x i) :
    sisDriftV A β δ x ≤
      (2 / (n : ℝ)) * (x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)) := by
  rw [sisDriftV]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcub := mul_nonneg hβ (dotProduct_diagonal_mul_mulVec_nonneg hA_nonneg hx_nonneg)
  linarith

/-- Quadratic Rayleigh bound:
$\frac{2}{n} x^T (\beta A - \delta I) x \le 2 (\beta \lambda_1 - \delta) V(x)$
(`\label{eq:mapping_f_norm}`, `SIS.tex:167`). -/
theorem quadratic_le_two_mul_maxEigenvalue_sub [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) (x : Fin n → ℝ) :
    (2 / (n : ℝ)) * (x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)) ≤
      2 * (β * hA.maxEigenvalue - δ) * aggregateV x := by
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    aggregateV_eq_dotProduct]
  have hray := hA.dotProduct_le_maxEigenvalue_mul x
  have hβray : β * (x ⬝ᵥ (A *ᵥ x)) ≤ β * (hA.maxEigenvalue * (x ⬝ᵥ x)) :=
    mul_le_mul_of_nonneg_left hray hβ
  have hn : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  calc (2 / (n : ℝ)) * (β * (x ⬝ᵥ (A *ᵥ x)) - δ * (x ⬝ᵥ x))
      ≤ (2 / (n : ℝ)) * (β * (hA.maxEigenvalue * (x ⬝ᵥ x)) - δ * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn
    _ = 2 * (β * hA.maxEigenvalue - δ) * (1 / (n : ℝ) * (x ⬝ᵥ x)) := by ring

/-- **Dissipation inequality** (`\label{eq:mapping_f_norm}`, `SIS.tex:164–168`):
for any symmetric non-negative adjacency matrix $A$, $\beta \ge 0$, and $x \in [0, 1]^n$,
$$\omega(x) \le 2 (\beta \lambda_1 - \delta) V(x).$$ -/
theorem sisDriftV_le [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1) :
    sisDriftV A β δ x ≤ 2 * (β * hA.maxEigenvalue - δ) * aggregateV x :=
  (sisDriftV_le_quadratic hA_nonneg hβ δ (fun i ↦ (hx i).1)).trans
    (quadratic_le_two_mul_maxEigenvalue_sub hA hβ δ x)

/-- Along any differentiable trajectory $x : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$,
the time derivative of $V(x(t))$ is $\frac{2}{n} x(t)^T \dot{x}(t)$ (`SIS.tex:164`). -/
theorem hasDerivAt_aggregateV {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hx : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (v i) t) :
    HasDerivAt (fun s ↦ aggregateV (x s)) ((2 / (n : ℝ)) * (x t ⬝ᵥ v)) t := by
  unfold aggregateV
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, (x s i) ^ 2)
      (∑ i : Fin n, (v i * x t i + x t i * v i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    simp_rw [sq]
    exact (hx i).mul (hx i)
  convert hsum.const_mul (1 / (n : ℝ)) using 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Along a trajectory of the closed-network SIS system (`\label{eq:epidemics_network}`),
$\frac{d}{dt} V(x(t)) = \omega(x(t))$ (`\label{eq:original_dynamics_V}`, `SIS.tex:164–165`). -/
theorem hasDerivAt_aggregateV_along_sis {A : Matrix (Fin n) (Fin n) ℝ} {β δ : ℝ}
    {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) t) :
    HasDerivAt (fun s ↦ aggregateV (x s)) (sisDriftV A β δ (x t)) t := by
  rw [sisDriftV_eq_two_div_n_dotProduct]
  exact hasDerivAt_aggregateV hx

/-- Pointwise differential dissipation inequality along a closed-network SIS trajectory
(`\label{eq:mapping_f_norm}`, `SIS.tex:167`):
$\frac{d}{dt} V(x(t)) \le 2(\beta \lambda_1 - \delta) V(x(t))$. -/
theorem deriv_aggregateV_le_along_sis [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx_deriv : ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) t)
    (hx_Icc : ∀ i : Fin n, x t i ∈ Icc (0 : ℝ) 1) :
    deriv (fun s ↦ aggregateV (x s)) t ≤
      2 * (β * hA.maxEigenvalue - δ) * aggregateV (x t) := by
  rw [(hasDerivAt_aggregateV_along_sis hx_deriv).deriv]
  exact sisDriftV_le hA hA_nonneg hβ δ hx_Icc

/-- Along any curve $x : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R})$ differentiable within
a set $s_0$ at $t$, the derivative of $V(x(t))$ within $s_0$ is
$\frac{2}{n} x(t)^T \dot{x}(t)$. -/
theorem hasDerivWithinAt_aggregateV {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {s₀ : Set ℝ} {t : ℝ}
    (hx : ∀ i : Fin n, HasDerivWithinAt (fun s ↦ x s i) (v i) s₀ t) :
    HasDerivWithinAt (fun s ↦ aggregateV (x s)) ((2 / (n : ℝ)) * (x t ⬝ᵥ v)) s₀ t := by
  unfold aggregateV
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin n, (x s i) ^ 2)
      (∑ i : Fin n, (v i * x t i + x t i * v i)) s₀ t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    simp_rw [sq]
    exact (hx i).mul (hx i)
  convert hsum.const_mul (1 / (n : ℝ)) using 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Along a trajectory of the closed-network SIS system differentiable within a set $s_0$ at $t$,
the derivative of $V(x(t))$ within $s_0$ equals $\omega(x(t))$. -/
theorem hasDerivWithinAt_aggregateV_along_sis {A : Matrix (Fin n) (Fin n) ℝ} {β δ : ℝ}
    {x : ℝ → Fin n → ℝ} {s₀ : Set ℝ} {t : ℝ}
    (hx : ∀ i : Fin n, HasDerivWithinAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) s₀ t) :
    HasDerivWithinAt (fun s ↦ aggregateV (x s)) (sisDriftV A β δ (x t)) s₀ t := by
  rw [sisDriftV_eq_two_div_n_dotProduct]
  exact hasDerivWithinAt_aggregateV hx

/-- Lower bound on the SIS Lyapunov drift over $[0, 1]^n$: since infection terms are non-negative,
$-2 \delta V(x) \le \omega(x)$. -/
theorem neg_two_mul_delta_mul_aggregateV_le_sisDriftV {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1) :
    -2 * δ * aggregateV x ≤ sisDriftV A β δ x := by
  rw [sisDriftV_eq_two_div_n_dotProduct, aggregateV_def]
  have hdot : -δ * ∑ i : Fin n, (x i) ^ 2 ≤ x ⬝ᵥ sisVectorField A β δ x := by
    rw [Finset.mul_sum]
    simp only [dotProduct, sisVectorField_apply, sisVectorFieldCoord_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinf : 0 ≤ x i * ∑ j : Fin n, A i j * β * x j * (1 - x i) :=
      mul_nonneg (hx i).1 <| Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hA_nonneg i j) hβ) (hx j).1)
          (sub_nonneg.mpr (hx i).2)
    nlinarith
  have h2n : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
  calc -2 * δ * ((1 / (n : ℝ)) * ∑ i : Fin n, (x i) ^ 2)
      = (2 / (n : ℝ)) * (-δ * ∑ i : Fin n, (x i) ^ 2) := by ring
    _ ≤ (2 / (n : ℝ)) * (x ⬝ᵥ sisVectorField A β δ x) :=
        mul_le_mul_of_nonneg_left hdot h2n

/-- Uniform absolute bound on the SIS Lyapunov drift over $[0, 1]^n$:
$|\omega(x)| \le 2 (\delta + \beta \sum_{i, j} a_{ij})$. -/
theorem abs_sisDriftV_le_on_Icc [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1) :
    |sisDriftV A β δ x| ≤ 2 * (δ + β * ∑ i : Fin n, ∑ j : Fin n, A i j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, A a b
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b
  have hcoord : ∀ i : Fin n, |x i * sisVectorField A β δ x i| ≤ δ + β * S := by
    intro i
    rw [abs_mul, abs_of_nonneg (hx i).1, sisVectorField_apply, sisVectorFieldCoord_apply]
    have hvf : |-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)| ≤ δ + β * S := by
      have h1 : |-δ * x i| ≤ δ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hδ, abs_of_nonneg (hx i).1]
        nlinarith [(hx i).2]
      have h2 : |∑ j : Fin n, A i j * β * x j * (1 - x i)| ≤ β * S := by
        have hterm : ∀ j : Fin n, 0 ≤ A i j * β * x j * (1 - x i) := fun j ↦
          mul_nonneg (mul_nonneg (mul_nonneg (hA_nonneg i j) hβ) (hx j).1)
            (sub_nonneg.mpr (hx i).2)
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hterm j)]
        calc ∑ j : Fin n, A i j * β * x j * (1 - x i)
            ≤ ∑ j : Fin n, A i j * β := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hprod : x j * (1 - x i) ≤ 1 := by
                have h0 : 0 ≤ 1 - x i := sub_nonneg.mpr (hx i).2
                have h1' : 1 - x i ≤ 1 := by linarith [(hx i).1]
                nlinarith [(hx j).1, (hx j).2]
              calc A i j * β * x j * (1 - x i)
                  = A i j * β * (x j * (1 - x i)) := by ring
                _ ≤ A i j * β * 1 :=
                    mul_le_mul_of_nonneg_left hprod (mul_nonneg (hA_nonneg i j) hβ)
                _ = A i j * β := mul_one _
          _ = β * ∑ j : Fin n, A i j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          _ ≤ β * S := mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hA_nonneg a b)
                (Finset.mem_univ i)) hβ
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hM : 0 ≤ δ + β * S := by positivity
    calc x i * |-δ * x i + ∑ j : Fin n, A i j * β * x j * (1 - x i)|
        ≤ 1 * (δ + β * S) := mul_le_mul (hx i).2 hvf (abs_nonneg _) zero_le_one
      _ = δ + β * S := one_mul _
  rw [sisDriftV_eq_two_div_n_dotProduct, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / n)]
  calc (2 / (n : ℝ)) * |x ⬝ᵥ sisVectorField A β δ x|
      ≤ (2 / (n : ℝ)) * ∑ i : Fin n, |x i * sisVectorField A β δ x i| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [dotProduct] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2 / (n : ℝ)) * ∑ _i : Fin n, (δ + β * S) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) (by positivity)
    _ = 2 * (δ + β * S) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

end LyapunovDynamics

/-! ### Comparison Inequalities and Stability of the Closed-Network SIS Model -/

section ComparisonAndStability

variable {n : ℕ}

private lemma continuousOn_sum_fin {f : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, f i t) s := by
  classical
  have h : ∀ u : Finset (Fin n), ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- Scalar first-order linear differential comparison lemma: if $u : \mathbb{R} \to \mathbb{R}$
satisfies $u'(\tau) \le r u(\tau) + c$ for all $\tau \in [0, t]$ with $t \ge 0$, then
$u(t) e^{-r t} - u(0) \le \int_0^t c e^{-r \tau}\, d\tau$. -/
theorem linear_ode_comparison_exp {u u' : ℝ → ℝ} {r c t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Icc 0 t, u' τ ≤ r * u τ + c)
    (hint : IntervalIntegrable (fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)) volume 0 t) :
    u t * Real.exp (-r * t) - u 0 ≤
      ∫ τ in (0 : ℝ)..t, c * Real.exp (-r * τ) := by
  let g : ℝ → ℝ := fun τ ↦ u τ * Real.exp (-r * τ)
  let g' : ℝ → ℝ := fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)
  have hg : ∀ τ ∈ uIcc 0 t, HasDerivAt g (g' τ) τ := by
    rw [uIcc_of_le ht]
    intro τ hτ
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * τ) * (-r)) τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul (-r)).exp
    convert (hderiv τ hτ).mul hexp using 1
    ring
  have hftc : ∫ τ in (0 : ℝ)..t, g' τ = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
  have hg0 : g 0 = u 0 := by simp [g]
  rw [← hg0, ← hftc]
  have hint_rhs : IntervalIntegrable (fun τ ↦ c * Real.exp (-r * τ)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_id.const_mul (-r))).const_mul c).intervalIntegrable 0 t
  refine intervalIntegral.integral_mono_on ht hint hint_rhs fun τ hτ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith [hbound τ hτ]

/-- Homogeneous differential comparison lemma: if $u'(\tau) \le r u(\tau)$ on $[0, t]$ with
$t \ge 0$, then $u(t) \le u(0) e^{r t}$. -/
theorem homogeneous_ode_comparison {u u' : ℝ → ℝ} {r t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Icc 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Icc 0 t, u' τ ≤ r * u τ)
    (hint : IntervalIntegrable (fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)) volume 0 t) :
    u t ≤ u 0 * Real.exp (r * t) := by
  have hcomp := linear_ode_comparison_exp (c := 0) ht hderiv
    (fun τ hτ ↦ by simpa using hbound τ hτ) hint
  simp only [zero_mul, intervalIntegral.integral_zero] at hcomp
  have hle : u t * Real.exp (-r * t) ≤ u 0 := sub_nonpos.mp hcomp
  calc u t
      = (u t * Real.exp (-r * t)) * Real.exp (r * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ u 0 * Real.exp (r * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Scalar first-order linear differential comparison lemma on an open interval: if
$u : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, t]$ ($t \ge 0$) and satisfies
$u'(\tau) \le r u(\tau) + c$ for all $\tau \in (0, t)$, then
$u(t) e^{-r t} - u(0) \le \int_0^t c e^{-r \tau}\, d\tau$. -/
theorem linear_ode_comparison_exp_of_Ioo {u u' : ℝ → ℝ} {r c t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn u (Icc 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Ioo 0 t, u' τ ≤ r * u τ + c)
    (hint : IntervalIntegrable (fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)) volume 0 t) :
    u t * Real.exp (-r * t) - u 0 ≤
      ∫ τ in (0 : ℝ)..t, c * Real.exp (-r * τ) := by
  let g : ℝ → ℝ := fun τ ↦ u τ * Real.exp (-r * τ)
  let g' : ℝ → ℝ := fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hcont.mul (Real.continuous_exp.comp (continuous_id.const_mul (-r))).continuousOn
  have hg_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (Real.exp (-r * τ) * (-r)) τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul (-r)).exp
    convert (hderiv τ hτ).mul hexp using 1
    ring
  have hftc : ∫ τ in (0 : ℝ)..t, g' τ = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv hint
  have hg0 : g 0 = u 0 := by simp [g]
  rw [← hg0, ← hftc]
  have hint_rhs : IntervalIntegrable (fun τ ↦ c * Real.exp (-r * τ)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_id.const_mul (-r))).const_mul c).intervalIntegrable 0 t
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine MeasureTheory.setIntegral_mono_on
    (hint.1.mono_set Ioo_subset_Ioc_self)
    (hint_rhs.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun τ hτ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith [hbound τ hτ]

/-- Homogeneous differential comparison lemma on an open interval: if
$u : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, t]$ ($t \ge 0$) and satisfies
$u'(\tau) \le r u(\tau)$ on $(0, t)$, then $u(t) \le u(0) e^{r t}$. -/
theorem homogeneous_ode_comparison_of_Ioo {u u' : ℝ → ℝ} {r t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn u (Icc 0 t))
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt u (u' τ) τ)
    (hbound : ∀ τ ∈ Ioo 0 t, u' τ ≤ r * u τ)
    (hint : IntervalIntegrable (fun τ ↦ (u' τ - r * u τ) * Real.exp (-r * τ)) volume 0 t) :
    u t ≤ u 0 * Real.exp (r * t) := by
  have hcomp := linear_ode_comparison_exp_of_Ioo (c := 0) ht hcont hderiv
    (fun τ hτ ↦ by simpa using hbound τ hτ) hint
  simp only [zero_mul, intervalIntegral.integral_zero] at hcomp
  have hle : u t * Real.exp (-r * t) ≤ u 0 := sub_nonpos.mp hcomp
  calc u t
      = (u t * Real.exp (-r * t)) * Real.exp (r * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ u 0 * Real.exp (r * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Integral Comparison inequality for closed-network SIS dynamics**
(`\label{eq:SIS_continuous_dynamics}`, `SIS.tex:173`):
for $t \ge 0$,
$$V(x(t)) \le V(x(0)) + 2(\beta \lambda_1 - \delta) \int_0^t V(x(\tau))\, d\tau.$$ -/
theorem aggregateV_le_integral_sis [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) {x : ℝ → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx_deriv : ∀ τ ∈ Icc 0 t, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ x s i) (sisVectorField A β δ (x τ) i) (Ici 0) τ)
    (hx_Icc : ∀ τ ∈ Icc 0 t, ∀ i : Fin n, x τ i ∈ Icc (0 : ℝ) 1) :
    aggregateV (x t) ≤
      aggregateV (x 0) +
        2 * (β * hA.maxEigenvalue - δ) * ∫ τ in (0 : ℝ)..t, aggregateV (x τ) := by
  have hx_cont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc 0 t) := fun i τ hτ ↦
    (hx_deriv τ hτ i).continuousWithinAt.mono Icc_subset_Ici_self
  have hV_cont : ContinuousOn (fun τ ↦ aggregateV (x τ)) (Icc 0 t) := by
    unfold aggregateV
    exact continuousOn_const.mul (continuousOn_sum_fin fun i ↦ (hx_cont i).pow 2)
  have hDrift_cont : ContinuousOn (fun τ ↦ sisDriftV A β δ (x τ)) (Icc 0 t) := by
    simp only [sisDriftV_eq_two_div_n_dotProduct, dotProduct, sisVectorField_apply,
      sisVectorFieldCoord]
    refine continuousOn_const.mul (continuousOn_sum_fin fun i ↦ (hx_cont i).mul ?_)
    refine (continuousOn_const.mul (hx_cont i)).add (continuousOn_sum_fin fun j ↦ ?_)
    exact (continuousOn_const.mul (hx_cont j)).mul (continuousOn_const.sub (hx_cont i))
  have hint_drift : IntervalIntegrable (fun τ ↦ sisDriftV A β δ (x τ)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have hint_V : IntervalIntegrable (fun τ ↦ aggregateV (x τ)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have hV_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt (fun s ↦ aggregateV (x s)) (sisDriftV A β δ (x τ)) τ := fun τ hτ ↦
    (hasDerivWithinAt_aggregateV_along_sis (hx_deriv τ (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Ici_mem_nhds hτ.1)
  have hftc : ∫ τ in (0 : ℝ)..t, sisDriftV A β δ (x τ) =
      aggregateV (x t) - aggregateV (x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hV_cont hV_deriv hint_drift
  have hint_rhs :
      IntervalIntegrable (fun τ ↦ 2 * (β * hA.maxEigenvalue - δ) * aggregateV (x τ))
        volume 0 t :=
    hint_V.const_mul (2 * (β * hA.maxEigenvalue - δ))
  have hmono : ∫ τ in (0 : ℝ)..t, sisDriftV A β δ (x τ) ≤
      ∫ τ in (0 : ℝ)..t, 2 * (β * hA.maxEigenvalue - δ) * aggregateV (x τ) :=
    intervalIntegral.integral_mono_on ht hint_drift hint_rhs fun τ hτ ↦
      sisDriftV_le hA hA_nonneg hβ δ (hx_Icc τ hτ)
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- **Exponential Comparison bound for closed-network SIS dynamics**:
for all $t \ge 0$, $V(x(t)) \le V(x(0)) e^{2(\beta \lambda_1 - \delta) t}$. -/
theorem aggregateV_le_exp_sis [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) {x : ℝ → Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hx_deriv : ∀ τ ∈ Icc 0 t, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ x s i) (sisVectorField A β δ (x τ) i) (Ici 0) τ)
    (hx_Icc : ∀ τ ∈ Icc 0 t, ∀ i : Fin n, x τ i ∈ Icc (0 : ℝ) 1) :
    aggregateV (x t) ≤
      aggregateV (x 0) * Real.exp (2 * (β * hA.maxEigenvalue - δ) * t) := by
  have hx_cont : ∀ i : Fin n, ContinuousOn (fun s ↦ x s i) (Icc 0 t) := fun i τ hτ ↦
    (hx_deriv τ hτ i).continuousWithinAt.mono Icc_subset_Ici_self
  have hV_cont : ContinuousOn (fun τ ↦ aggregateV (x τ)) (Icc 0 t) := by
    unfold aggregateV
    exact continuousOn_const.mul (continuousOn_sum_fin fun i ↦ (hx_cont i).pow 2)
  have hVd : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun τ ↦ aggregateV (x τ)) (sisDriftV A β δ (x s)) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_aggregateV_along_sis
      (hx_deriv s (Ico_subset_Icc_self hs))).mono (Ici_subset_Ici.mpr hs.1)
  have hle : ∀ s ∈ Ico 0 t,
      sisDriftV A β δ (x s) ≤
        -(-(2 * (β * hA.maxEigenvalue - δ))) * aggregateV (x s) := fun s hs ↦ by
    simpa only [neg_neg] using sisDriftV_le hA hA_nonneg hβ δ (hx_Icc s (Ico_subset_Icc_self hs))
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hle ⟨ht, le_rfl⟩
  simpa only [sub_zero, neg_mul, neg_neg] using h

/-- Equivalence between the dimensionless threshold $\lambda_1 \frac{\beta}{\delta} < 1$
(`\label{eq:stability_condition_graph}`, `SIS.tex:142`) and the negative decay rate
$\beta \lambda_1 - \delta < 0$ (`SIS.tex:170`) for $\delta > 0$. -/
theorem stability_condition_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {β δ : ℝ} (hδ : 0 < δ) :
    hA.maxEigenvalue * (β / δ) < 1 ↔ β * hA.maxEigenvalue - δ < 0 := by
  rw [← mul_div_assoc, div_lt_one hδ, mul_comm, sub_neg]

/-- **Asymptotic convergence of the aggregate Lyapunov function**
(`\label{eq:limit_V}`, `SIS.tex:153`):
under the stability condition $\lambda_1 \frac{\beta}{\delta} < 1$, every closed-network SIS
trajectory in $[0, 1]^n$ satisfies $\lim_{t \to \infty} V(x(t)) = 0$. -/
theorem tendsto_aggregateV_zero_of_stability [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hstab : hA.maxEigenvalue * (β / δ) < 1)
    {x : ℝ → Fin n → ℝ}
    (hx_deriv : ∀ t ≥ 0, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) (Ici 0) t)
    (hx_Icc : ∀ t ≥ 0, ∀ i : Fin n, x t i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) := by
  have hr : 2 * (β * hA.maxEigenvalue - δ) < 0 := by
    have hlt := (stability_condition_iff hA hδ).mp hstab
    linarith
  have hexp_zero :
      Tendsto (fun t ↦ Real.exp (2 * (β * hA.maxEigenvalue - δ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr tendsto_id)
  have hexp_tendsto :
      Tendsto (fun t ↦ aggregateV (x 0) * Real.exp (2 * (β * hA.maxEigenvalue - δ) * t))
        atTop (𝓝 0) := by
    simpa using hexp_zero.const_mul (aggregateV (x 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto ?_ ?_
  · exact Eventually.of_forall fun t ↦ aggregateV_nonneg (x t)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact aggregateV_le_exp_sis hA hA_nonneg hβ δ ht
      (fun τ hτ ↦ hx_deriv τ hτ.1) (fun τ hτ ↦ hx_Icc τ hτ.1)

/-- **Proposition 1 (Stability of closed-network SIS epidemics)**
(`\label{prop:stability_epidemics}`, `SIS.tex:139–144`):
under the stability condition $\lambda_1 \frac{\beta}{\delta} < 1$
(`\label{eq:stability_condition_graph}`), the disease-free equilibrium $x = 0$ is globally
exponentially and asymptotically stable on $[0, 1]^n$: for every trajectory $x(t) \in [0, 1]^n$,
$V(x(t)) \le V(x(0)) e^{2(\beta \lambda_1 - \delta) t}$ for all $t \ge 0$,
$\lim_{t \to \infty} V(x(t)) = 0$, and $\lim_{t \to \infty} x_i(t) = 0$ for every agent $i$. -/
theorem prop_stability_epidemics [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hA_nonneg : ∀ i j : Fin n, 0 ≤ A i j)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hstab : hA.maxEigenvalue * (β / δ) < 1)
    {x : ℝ → Fin n → ℝ}
    (hx_deriv : ∀ t ≥ 0, ∀ i : Fin n,
      HasDerivWithinAt (fun s ↦ x s i) (sisVectorField A β δ (x t) i) (Ici 0) t)
    (hx_Icc : ∀ t ≥ 0, ∀ i : Fin n, x t i ∈ Icc (0 : ℝ) 1) :
    (∀ t ≥ 0,
      aggregateV (x t) ≤
        aggregateV (x 0) * Real.exp (2 * (β * hA.maxEigenvalue - δ) * t)) ∧
      Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun t ↦ x t i) atTop (𝓝 0) := by
  have hV_lim : Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) :=
    tendsto_aggregateV_zero_of_stability hA hA_nonneg hβ hδ hstab hx_deriv hx_Icc
  refine ⟨fun t ht ↦ aggregateV_le_exp_sis hA hA_nonneg hβ δ ht
    (fun τ hτ ↦ hx_deriv τ hτ.1) (fun τ hτ ↦ hx_Icc τ hτ.1), hV_lim, fun i ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_lim : Tendsto (fun t ↦ (x t i) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ (n : ℝ) * aggregateV (x t)) atTop (𝓝 0) := by
      simpa using hV_lim.const_mul (n : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun t ↦ sq_nonneg (x t i))
      (Eventually.of_forall fun t ↦ ?_)
    rw [aggregateV, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j)) (Finset.mem_univ i)
  have hsqrt : Tendsto (fun t ↦ Real.sqrt ((x t i) ^ 2)) atTop (𝓝 0) := by
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    exact h0 ▸ (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hx_Icc t ht i).1)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.sqrt_sq (hx_Icc t ht i).1])

/-- Necessary and sufficient characterization of the strict inequality
$\lambda_1 \frac{\beta}{\delta} < 1$ (`\label{eq:stability_condition_graph}`): the quadratic
Lyapunov / linearized comparison system $\dot{y} = (\beta A - \delta I) y$ has a strictly negative
worst-case exponential rate $2(\beta \lambda_1 - \delta) < 0$ if and only if
$\lambda_1 \frac{\beta}{\delta} < 1$. -/
theorem prop_stability_epidemics_iff_exponential [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    (∀ x : Fin n → ℝ, x ≠ 0 →
      (2 / (n : ℝ)) * (x ⬝ᵥ ((β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)) < 0) ↔
      hA.maxEigenvalue * (β / δ) < 1 := by
  rw [stability_condition_iff hA hδ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  constructor
  · intro hneg
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue hA
    have hv_ne : v ≠ 0 := by
      intro hv0
      simp [hv0] at hv_norm
    have hlt := hneg v hv_ne
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hv_eig, hv_norm, mul_one] at hlt
    have h2n : (0 : ℝ) < 2 / (n : ℝ) := div_pos two_pos hn_pos
    nlinarith
  · intro hlt x hx
    have hq := quadratic_le_two_mul_maxEigenvalue_sub hA hβ δ x
    have hV_pos : 0 < aggregateV x :=
      lt_of_le_of_ne (aggregateV_nonneg x)
        (Ne.symm ((aggregateV_eq_zero_iff (NeZero.pos n)).not.mpr hx))
    have hr_neg : 2 * (β * hA.maxEigenvalue - δ) * aggregateV x < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hV_pos
    exact lt_of_le_of_lt hq hr_neg

end ComparisonAndStability

/-! ### Critical Threshold Boundary ($\lambda_1 \beta / \delta = 1$) on the 2-Agent Network -/

section CriticalThresholdCounterexample

/-- Adjacency matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of the connected 2-agent
undirected graph. -/
def twoNodeAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem twoNodeAdj_def :
    twoNodeAdj = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 :=
  rfl

@[simp]
theorem twoNodeAdj_apply (i j : Fin 2) :
    twoNodeAdj i j = if i = j then 0 else 1 :=
  rfl

/-- The connected 2-agent adjacency matrix is symmetric (Hermitian). -/
theorem twoNodeAdj_isHermitian : twoNodeAdj.IsHermitian := by
  rw [isHermitian_iff_isSymm]; ext i j; simp [eq_comm]

/-- All entries of `twoNodeAdj` are non-negative. -/
theorem twoNodeAdj_nonneg (i j : Fin 2) : 0 ≤ twoNodeAdj i j := by
  rw [twoNodeAdj_apply]; split_ifs <;> norm_num

/-- Quadratic form of `twoNodeAdj`: $x^T A x = 2 x_0 x_1 \le x_0^2 + x_1^2 = x^T x$. -/
theorem twoNodeAdj_dotProduct_mulVec (x : Fin 2 → ℝ) :
    x ⬝ᵥ (twoNodeAdj *ᵥ x) = 2 * x 0 * x 1 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- The largest eigenvalue of the connected 2-agent adjacency matrix is $\lambda_1 = 1$. -/
theorem maxEigenvalue_twoNodeAdj : twoNodeAdj_isHermitian.maxEigenvalue = 1 := by
  apply le_antisymm
  · obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_dotProduct_mulVec_eq_maxEigenvalue twoNodeAdj_isHermitian
    rw [← hv_eig, ← hv_norm, twoNodeAdj_dotProduct_mulVec]
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0 - v 1)]
  · let w : Fin 2 → ℝ := fun _ ↦ 1
    have hw_ray := twoNodeAdj_isHermitian.dotProduct_le_maxEigenvalue_mul w
    have hw_dot : w ⬝ᵥ w = 2 := by simp [w, dotProduct]
    have hw_mul : w ⬝ᵥ (twoNodeAdj *ᵥ w) = 2 := by rw [twoNodeAdj_dotProduct_mulVec]; simp [w]
    rw [hw_dot, hw_mul] at hw_ray
    linarith

/-- On the connected 2-agent graph with $\beta = 1$ and $\delta = 1$, the reproduction ratio is
at the critical threshold $\lambda_1 \frac{\beta}{\delta} = 1$, so the strict inequality
$\lambda_1 \frac{\beta}{\delta} < 1$ of `\label{eq:stability_condition_graph}` does not hold. -/
theorem twoNode_critical_threshold_not_lt_one :
    ¬ (twoNodeAdj_isHermitian.maxEigenvalue * ((1 : ℝ) / 1) < 1) := by
  rw [maxEigenvalue_twoNodeAdj]; norm_num

/-- At the critical threshold $\beta = \delta = 1$ on the connected 2-agent graph, the nonlinear
SIS Lyapunov drift satisfies the cubic dissipation bound
$\omega(x) = -(x_0 - x_1)^2 - x_0 x_1 (x_0 + x_1) \le -V(x)^2$ for every $x \in [0, 1]^2$,
which is strictly negative for all $x \in [0, 1]^2 \setminus \{0\}$. -/
theorem twoNode_sisDriftV_le_neg_sq {x : Fin 2 → ℝ}
    (hx : ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1) :
    sisDriftV twoNodeAdj 1 1 x ≤ -(aggregateV x) ^ 2 := by
  have hx0_lo : 0 ≤ x 0 := (hx 0).1
  have hx0_hi : x 0 ≤ 1 := (hx 0).2
  have hx1_lo : 0 ≤ x 1 := (hx 1).1
  have hx1_hi : x 1 ≤ 1 := (hx 1).2
  have hdrift : sisDriftV twoNodeAdj 1 1 x = -((x 0 - x 1) ^ 2 + x 0 * x 1 * (x 0 + x 1)) := by
    simp only [sisDriftV_eq_two_div_n_dotProduct, dotProduct, sisVectorField_apply,
      sisVectorFieldCoord, twoNodeAdj, of_apply, Fin.sum_univ_two]
    norm_num; ring
  have hV : aggregateV x = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
    simp [aggregateV, Fin.sum_univ_two]; ring
  rw [hdrift, hV]
  have hdiff : ((x 0 ^ 2 - x 1 ^ 2) ^ 2) / 4 ≤ (x 0 - x 1) ^ 2 := by
    have hsum_le : (x 0 + x 1) ^ 2 ≤ 4 := by nlinarith
    have hfac : (x 0 ^ 2 - x 1 ^ 2) ^ 2 = (x 0 - x 1) ^ 2 * (x 0 + x 1) ^ 2 := by ring
    rw [hfac]; nlinarith [sq_nonneg (x 0 - x 1)]
  have hprod : x 0 ^ 2 * x 1 ^ 2 ≤ x 0 * x 1 * (x 0 + x 1) := by
    have h1 : x 0 * x 1 ≤ x 0 + x 1 := by
      nlinarith [mul_nonneg hx0_lo (sub_nonneg.mpr hx1_hi),
        mul_nonneg hx1_lo (sub_nonneg.mpr hx0_hi)]
    nlinarith [mul_nonneg hx0_lo hx1_lo]
  linarith

/-- **Global asymptotic stability at the critical threshold $\lambda_1 \beta / \delta = 1$**
(witness for the `README.md` (`## Formalization Notes`) discussion of
`\label{prop:stability_epidemics}`):
on the connected 2-agent undirected network with $\beta = \delta = 1$, although
$\lambda_1 \frac{\beta}{\delta} = 1 \not< 1$, every trajectory $x(t) \in [0, 1]^2$ of the SIS
system (`\label{eq:epidemics_network}`) has non-increasing $V(x(t))$ and satisfies
$\dot{V}(x(t)) < 0$ for all $x(t) \neq 0$. Moreover, along the symmetric diagonal trajectory
$x_0(t) = x_1(t) = \frac{u_0}{1 + u_0 t}$ ($u_0 \in [0, 1]$), $x(t)$ is an exact global
solution of
the SIS ODE on $[0, \infty)$ in $[0, 1]^2$ with $V(x(t)) = \frac{u_0^2}{(1 + u_0 t)^2} \to 0$ as
$t \to \infty$. -/
theorem twoNode_critical_global_asymptotic_stability {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    let x : ℝ → Fin 2 → ℝ := fun t _ ↦ u₀ / (1 + u₀ * t)
    (¬ (twoNodeAdj_isHermitian.maxEigenvalue * ((1 : ℝ) / 1) < 1)) ∧
      (∀ t ≥ 0, ∀ i : Fin 2, x t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≥ 0, ∀ i : Fin 2,
        HasDerivAt (fun s ↦ x s i) (sisVectorField twoNodeAdj 1 1 (x t) i) t) ∧
      Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) := by
  intro x
  have hu0_lo : 0 ≤ u₀ := hu₀.1
  have hu0_hi : u₀ ≤ 1 := hu₀.2
  refine ⟨twoNode_critical_threshold_not_lt_one, ?_, ?_, ?_⟩
  · intro t ht _
    have hden : 0 < 1 + u₀ * t := by positivity
    refine ⟨div_nonneg hu0_lo hden.le, (div_le_one hden).mpr ?_⟩
    nlinarith
  · intro t ht i
    have hden : 1 + u₀ * t ≠ 0 := by
      have : 0 < 1 + u₀ * t := by positivity
      exact this.ne'
    have hderiv_den : HasDerivAt (fun s ↦ 1 + u₀ * s) u₀ t := by
      simpa using (hasDerivAt_id t |>.const_mul u₀).const_add 1
    have hderiv_x : HasDerivAt (fun s ↦ u₀ / (1 + u₀ * s))
        (-((u₀ / (1 + u₀ * t)) ^ 2)) t := by
      convert (HasDerivAt.div (hasDerivAt_const t u₀) hderiv_den hden) using 1
      rw [div_pow]
      ring
    have hrhs : sisVectorField twoNodeAdj 1 1 (x t) i = -((u₀ / (1 + u₀ * t)) ^ 2) := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [sisVectorField_apply]
      fin_cases i <;>
        · simp only [sisVectorFieldCoord, twoNodeAdj, of_apply, Fin.sum_univ_two, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, ↓reduceIte, h01, h10, zero_mul, zero_add, add_zero]
          dsimp only [x]
          ring
    rw [hrhs]
    exact hderiv_x
  · have hV_eq : ∀ t : ℝ, aggregateV (x t) = (u₀ / (1 + u₀ * t)) ^ 2 := by
      intro t
      simp [aggregateV, x]
    simp_rw [hV_eq]
    by_cases hu0_zero : u₀ = 0
    · simp [hu0_zero]
    · have hu0_pos : 0 < u₀ := lt_of_le_of_ne hu0_lo (Ne.symm hu0_zero)
      have hden_top : Tendsto (fun t : ℝ ↦ 1 + u₀ * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hu0_pos tendsto_id)
      have hdiv_zero : Tendsto (fun t : ℝ ↦ u₀ / (1 + u₀ * t)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden_top
      simpa using hdiv_zero.pow 2

/-- **All-trajectory global asymptotic stability at the critical threshold**
($\lambda_1 \beta / \delta = 1$) on the connected 2-agent network `twoNodeAdj` with $\beta = 1$
and $\delta = 1$: every $[0, 1]^2$-valued solution $x : \mathbb{R} \to (\mathrm{Fin}\, 2 \to
\mathbb{R})$ of the SIS ODE satisfies Lyapunov stability $V(x(t)) \le V(x(0))$, the explicit
algebraic decay bound $V(x(t)) \le V(x(0)) / (1 + V(x(0)) t)$ for all $t \ge 0$, and global
attraction $\lim_{t \to \infty} V(x(t)) = 0$ and $\lim_{t \to \infty} x_i(t) = 0$ for each
$i \in \mathrm{Fin}\, 2$. -/
theorem twoNode_critical_forall_trajectories_converge
    {x : ℝ → Fin 2 → ℝ}
    (hx_deriv : ∀ t ≥ 0, ∀ i : Fin 2,
      HasDerivWithinAt (fun s ↦ x s i) (sisVectorField twoNodeAdj 1 1 (x t) i) (Ici 0) t)
    (hx_Icc : ∀ t ≥ 0, ∀ i : Fin 2, x t i ∈ Icc (0 : ℝ) 1) :
    (∀ t ≥ 0, aggregateV (x t) ≤ aggregateV (x 0)) ∧
      (∀ t ≥ 0, aggregateV (x t) ≤ aggregateV (x 0) / (1 + aggregateV (x 0) * t)) ∧
      Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) ∧
      ∀ i : Fin 2, Tendsto (fun t ↦ x t i) atTop (𝓝 0) := by
  let v₀ : ℝ := aggregateV (x 0)
  have hv0_nonneg : 0 ≤ v₀ := aggregateV_nonneg (x 0)
  let u : ℝ → ℝ := fun τ ↦ v₀ / (1 + v₀ * τ)
  have hbound : ∀ t ≥ 0, aggregateV (x t) ≤ u t := by
    intro t ht
    have hx_cont : ∀ i : Fin 2, ContinuousOn (fun s ↦ x s i) (Icc 0 t) := fun i τ hτ ↦
      (hx_deriv τ hτ.1 i).continuousWithinAt.mono Icc_subset_Ici_self
    have hV_cont : ContinuousOn (fun τ ↦ aggregateV (x τ)) (Icc 0 t) := by
      unfold aggregateV
      exact continuousOn_const.mul (continuousOn_sum_fin fun i ↦ (hx_cont i).pow 2)
    have hDrift_cont : ContinuousOn (fun τ ↦ sisDriftV twoNodeAdj 1 1 (x τ)) (Icc 0 t) := by
      simp only [sisDriftV_eq_two_div_n_dotProduct, dotProduct, sisVectorField_apply,
        sisVectorFieldCoord]
      refine continuousOn_const.mul (continuousOn_sum_fin fun i ↦ (hx_cont i).mul ?_)
      refine (continuousOn_const.mul (hx_cont i)).add (continuousOn_sum_fin fun j ↦ ?_)
      exact (continuousOn_const.mul (hx_cont j)).mul (continuousOn_const.sub (hx_cont i))
    have hu_den_pos : ∀ τ ∈ Icc (0 : ℝ) t, 0 < 1 + v₀ * τ := fun τ hτ ↦ by
      have : 0 ≤ v₀ * τ := mul_nonneg hv0_nonneg hτ.1
      linarith
    have hu_cont : ContinuousOn u (Icc 0 t) :=
      continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun τ hτ ↦ (hu_den_pos τ hτ).ne'
    have hu_deriv : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt u (-(u τ ^ 2)) τ := by
      intro τ hτ
      have hden_d : HasDerivAt (fun s ↦ 1 + v₀ * s) v₀ τ := by
        simpa using (hasDerivAt_id τ |>.const_mul v₀).const_add 1
      convert (HasDerivAt.div (hasDerivAt_const τ v₀) hden_d (hu_den_pos τ hτ).ne') using 1
      dsimp only [u]
      rw [div_pow]
      ring
    let w : ℝ → ℝ := fun τ ↦ aggregateV (x τ) - u τ
    let p : ℝ → ℝ := fun τ ↦ aggregateV (x τ) + u τ
    have hp_cont : ContinuousOn p (Icc 0 t) := hV_cont.add hu_cont
    have hp_int_uIcc : IntegrableOn p (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]
      exact hp_cont.integrableOn_Icc
    have hp_int : IntervalIntegrable p volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le ht]
    let P : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, p s
    let E : ℝ → ℝ := fun τ ↦ Real.exp (P τ)
    have hP_cont : ContinuousOn P (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval hp_int_uIcc
      rwa [uIcc_of_le ht] at h
    have hE_cont : ContinuousOn E (Icc 0 t) := Real.continuous_exp.comp_continuousOn hP_cont
    let g : ℝ → ℝ := fun τ ↦ w τ * E τ
    let g' : ℝ → ℝ := fun τ ↦
      (sisDriftV twoNodeAdj 1 1 (x τ) + aggregateV (x τ) ^ 2) * E τ
    have hg_cont : ContinuousOn g (Icc 0 t) := (hV_cont.sub hu_cont).mul hE_cont
    have hg_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt g (g' τ) τ := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hτ
      have hw_d : HasDerivAt w (sisDriftV twoNodeAdj 1 1 (x τ) + u τ ^ 2) τ := by
        simpa [w, sub_neg_eq_add] using
          ((hasDerivWithinAt_aggregateV_along_sis (hx_deriv τ hτ.1.le)).hasDerivAt
            (Ici_mem_nhds hτ.1)).fun_sub (hu_deriv τ hτ_Icc)
      have hp_int_τ : IntervalIntegrable p volume 0 τ :=
        hp_int.mono_set (by
          rw [uIcc_of_le hτ.1.le, uIcc_of_le ht]
          exact Icc_subset_Icc_right hτ.2.le)
      have hp_Ioo : ContinuousOn p (Ioo 0 t) := hp_cont.mono Ioo_subset_Icc_self
      have hP_d : HasDerivAt P (p τ) τ :=
        intervalIntegral.integral_hasDerivAt_right hp_int_τ
          (hp_Ioo.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
          (hp_Ioo.continuousAt (isOpen_Ioo.mem_nhds hτ))
      have hE_d : HasDerivAt E (E τ * p τ) τ := by
        simpa [E, mul_comm] using hP_d.exp
      convert HasDerivAt.fun_mul (c := w) (d := E) hw_d hE_d using 1
      dsimp only [g', w, p]
      ring
    have hg'_bound : ∀ τ ∈ Ioo (0 : ℝ) t, g' τ ≤ 0 * g τ + 0 := by
      intro τ hτ
      have hle := twoNode_sisDriftV_le_neg_sq (hx_Icc τ hτ.1.le)
      simp only [zero_mul, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hg'_int :
        IntervalIntegrable (fun τ ↦ (g' τ - 0 * g τ) * Real.exp (-0 * τ)) volume 0 t := by
      simp only [zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact (hDrift_cont.add (hV_cont.pow 2)).mul hE_cont
    have hcomp := linear_ode_comparison_exp_of_Ioo ht hg_cont hg_deriv hg'_bound hg'_int
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one,
      intervalIntegral.integral_zero] at hcomp
    have hg0 : g 0 = 0 := by
      simp [g, w, u, v₀]
    rw [hg0, sub_zero] at hcomp
    have hw_le : w t ≤ 0 := nonpos_of_mul_nonpos_left hcomp (Real.exp_pos (P t))
    linarith
  have hlyap : ∀ t ≥ 0, aggregateV (x t) ≤ aggregateV (x 0) := by
    intro t ht
    have h1 : 1 ≤ 1 + v₀ * t := by nlinarith
    have hdiv : u t ≤ v₀ := div_le_self hv0_nonneg h1
    exact (hbound t ht).trans hdiv
  have hV_lim : Tendsto (fun t ↦ aggregateV (x t)) atTop (𝓝 0) := by
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      by_cases hv0_zero : v₀ = 0
      · simp [u, hv0_zero]
      · have hv0_pos : 0 < v₀ := lt_of_le_of_ne hv0_nonneg (Ne.symm hv0_zero)
        have hden_top : Tendsto (fun t : ℝ ↦ 1 + v₀ * t) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hv0_pos tendsto_id)
        exact tendsto_const_nhds.div_atTop hden_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim
      (Eventually.of_forall fun t ↦ aggregateV_nonneg (x t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht
  refine ⟨hlyap, hbound, hV_lim, fun i ↦ ?_⟩
  have hsq_lim : Tendsto (fun t ↦ (x t i) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ (2 : ℝ) * aggregateV (x t)) atTop (𝓝 0) := by
      simpa using hV_lim.const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun t ↦ sq_nonneg (x t i))
      (Eventually.of_forall fun t ↦ ?_)
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [aggregateV, Nat.cast_ofNat, ← mul_assoc, mul_one_div_cancel h2, one_mul]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x t j)) (Finset.mem_univ i)
  have hsqrt : Tendsto (fun t ↦ Real.sqrt ((x t i) ^ 2)) atTop (𝓝 0) := by
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    exact h0 ▸ (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hx_Icc t ht i).1)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.sqrt_sq (hx_Icc t ht i).1])

/-- **Counterexample to the literal displayed formula in `\label{eq:original_dynamics_V}`**
(`SIS.tex:165`): omitting the outer factor $\frac{2}{n}$ from the cubic term $-\beta x^T X A x$
fails on the complete 3-agent graph $K_3$ with $\beta = 1$, $\delta = 3$ (which also satisfies
the stability condition $\lambda_1 \frac{\beta}{\delta} < 1$), and $x = (1, 1, 1)^T$, where the
true drift is $\omega(x) = -6$ while
$\frac{2}{3} x^T (\beta A - \delta I) x - \beta x^T X A x = -8 \neq -6$. -/
theorem eq_original_dynamics_V_literal_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let x : Fin 3 → ℝ := fun _ ↦ 1
    ∃ hsym : A.IsHermitian, (∀ i j, 0 ≤ A i j) ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      hsym.maxEigenvalue * ((1 : ℝ) / 3) < 1 ∧
      sisDriftV A 1 3 x = -6 ∧
      (2 / (3 : ℝ)) * (x ⬝ᵥ (((1 : ℝ) • A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x)) -
        (1 : ℝ) * (x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x)) = -8 ∧
      (2 / (3 : ℝ)) * (x ⬝ᵥ (((1 : ℝ) • A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x)) -
        (1 : ℝ) * (x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x)) ≠ -6 := by
  intro A x
  have hsym : A.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; simp [A, eq_comm]
  have hnonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    simp only [A, of_apply]; split_ifs <;> norm_num
  have hx : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, le_rfl⟩
  have hmax_le : hsym.maxEigenvalue ≤ 2 := by
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_dotProduct_mulVec_eq_maxEigenvalue hsym
    have hdot : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    have hmul : v ⬝ᵥ (A *ᵥ v) = 2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by
      simp [A, dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [← hv_eig, hmul]
    rw [hdot] at hv_norm
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
  have hstab : hsym.maxEigenvalue * ((1 : ℝ) / 3) < 1 := by linarith
  have hquad : x ⬝ᵥ (((1 : ℝ) • A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) = -3 := by
    simp [A, x, dotProduct, mulVec, Fin.sum_univ_three]
    norm_num
  have hcub : x ⬝ᵥ ((Matrix.diagonal x * A) *ᵥ x) = 6 := by
    rw [dotProduct_diagonal_mul_mulVec]
    simp [A, x, Fin.sum_univ_three]
    norm_num
  refine ⟨hsym, hnonneg, hx, hstab, ?_, ?_, ?_⟩
  · rw [sisDriftV, hquad, hcub]
    norm_num
  · rw [hquad, hcub]
    norm_num
  · rw [hquad, hcub]
    norm_num

end CriticalThresholdCounterexample

end Papers.arxiv_2403_16727
