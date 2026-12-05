module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Problem Formulation, T-S Fuzzy Markovian Jump System Model, and DPO-MPC Preliminaries

This module formalizes Section 2 of Bin Zhang (2024), `arXiv:2408.14759v1`: the discrete-time
Takagi–Sugeno (T–S) fuzzy Markovian jump system (FMJS) backed by Mathlib's canonical
row-stochastic matrices (`Matrix.rowStochastic`) and TauCeti's canonical discrete-time Markov
chain path law (`TauCeti.Probability.markovChainLaw`), hard input and state constraints, the
imperfect premise matching (IPM) dynamic prediction optimization (DPO) fuzzy controller,
mean-square stability (Definition 1), positive control invariance (Definition 2), optimization
problem **OP1**, automatic coercivity of positive-definite weighting matrices, and core
Section 3.1 shared carriers.

## Main declarations

* `IsMembershipWeight`, `firingStrength`, `normalizedMembership`,
  `isMembershipWeight_normalizedMembership`: T–S fuzzy membership weight simplex and
  product-inference normalization.
* `FMJS`: Discrete-time T–S fuzzy Markovian jump system with canonical transition matrix
  `P ∈ Matrix.rowStochastic ℝ (Fin N)`.
* `FMJS.modeKernel`, `FMJS.modeLaw`, `FMJS.integral_modeLaw_prefix`,
  `FMJS.integral_modeLaw_step`, `FMJS.modeLaw_step`, `FMJS.prob_modeLaw_step`,
  `FMJS.integral_modeLaw_zero`, `FMJS.lintegral_tsum_lt_top_iff_summable_integral`:
  Canonical Markov transition kernel, path measure on `ℕ → Fin N`, exact finite-prefix
  expectation formula, one-step Markov expectation tower identity, literal one-step transition
  probability identity, and Tonelli equivalence for infinite-horizon expected sums.
* `FMJS.ruleStepState`, `FMJS.blendedA`, `FMJS.blendedB`, `FMJS.stepState`,
  `FMJS.stepState_eq_sum_ruleStepState`: Local IF–THEN rule dynamics and overall T–S blended
  dynamics $x_{s+1} = A_{\imath\theta} x_s + B_{\imath\theta} u_s$.
* `satisfiesInputConstraint`, `satisfiesStateConstraint`: Hard elementwise input and linear state
  constraints $|[u_s]_e| \le [\breve{u}]_e$ and $|[\Phi]_f x_s| \le [\breve{x}]_f$.
* `DPOController`: Mode-dependent fuzzy predictive dynamic controller with feedback gains
  $K_{\imath, \upsilon}$, perturbation gains $\mathcal{C}_{\imath, \upsilon}$, and dynamic
  controller state matrices $\mathcal{A}_{\imath, \upsilon}$.
* `quadNormSq`, `posDef_exists_coercivity`, `posSemidef_trace_smul_one_sub`: Weighted quadratic
  form $\|x\|_S^2 = x^T S x$, automatic spectral coercivity for $S > 0$, and spectral trace
  upper bound for $P \ge 0$.
* `autonomousTrajectory`, `expectedStateNormSq`, `IsMeanSquareStable`,
  `tendsto_zero_of_isMeanSquareStable`, `FMJS.tsum_lintegral_normSq_lt_top_iff`,
  `isMeanSquareStable_iff_lintegral_tsum_lt_top`,
  `isMeanSquareStable_iff_lintegral_tsum_lt_top_of_prefix`: Genuine Markov-chain mean-square
  stability $\mathbb{E}_{x_0, \zeta_0}\{\sum_{s=0}^\infty x_s^T x_s\} < \infty$ (Definition 1,
  eq. (10)) and its Tonelli characterization.
* `IsPositiveControlInvariantSet`, `closedLoopTrajectory`,
  `mem_of_isPositiveControlInvariantSet_iterate`,
  `isPositiveControlInvariantSet_iff_forall_iterate`: Positive control invariance (Definition 2)
  and its multi-step trajectory characterization.
* `stageCost`, `SatisfiesLyapunovDecrease`, `sum_range_le_of_satisfiesLyapunovDecrease`,
  `summable_and_tsum_le_of_satisfiesLyapunovDecrease`: **OP1** quadratic stage cost and
  telescoping infinite-horizon cost bound.
* `blendedP`, `terminalConstraintSet`, `terminalControlInput`, `FMJS.tildePi`,
  `FMJS.blendedTildeA`, `matrixG`, `FMJS.matrixPi`, `recoveredGain`: Core Section 3.1/3.2
  carriers.

## Source correspondence

* Section 2.1, equations (1)–(5) (`\label{eq:2-1}`–`\label{eq:2-5}`): `FMJS`,
  `IsMembershipWeight`, `firingStrength`, `normalizedMembership`, `FMJS.modeKernel`,
  `FMJS.modeLaw`, `FMJS.modeLaw_step`, `FMJS.prob_modeLaw_step`, `FMJS.ruleStepState`,
  `FMJS.stepState`, `satisfiesInputConstraint`, `satisfiesStateConstraint`.
* Section 2.2, equations (6)–(9) (`\label{eq:2-6}`–`\label{eq:2-9}`): `DPOController`,
  `DPOController.rulePerturbation`, `DPOController.ruleControlInput`,
  `DPOController.ruleStepEta`, `DPOController.perturbation`, `DPOController.controlInput`,
  `DPOController.stepEta`.
* Section 2.3, Definition 1, Definition 2, and **OP1**
  equations (11a)–(11d) (`\label{eq:3-4-1}`–`\label{adeq:3-4-4}`): `autonomousTrajectory`,
  `expectedStateNormSq`, `IsMeanSquareStable`, `isMeanSquareStable_iff_lintegral_tsum_lt_top`,
  `IsPositiveControlInvariantSet`, `isPositiveControlInvariantSet_iff_forall_iterate`,
  `stageCost`, `SatisfiesLyapunovDecrease`, `summable_and_tsum_le_of_satisfiesLyapunovDecrease`.
* Section 3.1 & 3.2, equations (12)–(18) (`\label{eq:3-1}`–`\label{eq:3-7}`): `blendedP`,
  `terminalConstraintSet`, `terminalControlInput`, `FMJS.tildePi`, `FMJS.blendedTildeA`,
  `matrixG`, `FMJS.matrixPi`, `recoveredGain`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Fuzzy Membership Functions -/

/-- A weight vector $w \in \mathbb{R}^m$ is a standard T–S fuzzy membership weight distribution if
its components are nonnegative and sum to $1$. -/
def IsMembershipWeight {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

@[simp, grind =]
theorem isMembershipWeight_iff {m : ℕ} {w : Fin m → ℝ} :
    IsMembershipWeight w ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 :=
  Iff.rfl

theorem IsMembershipWeight.nonneg {m : ℕ} {w : Fin m → ℝ}
    (hw : IsMembershipWeight w) (i : Fin m) : 0 ≤ w i :=
  hw.1 i

theorem IsMembershipWeight.sum_eq_one {m : ℕ} {w : Fin m → ℝ}
    (hw : IsMembershipWeight w) : ∑ i, w i = 1 :=
  hw.2

theorem IsMembershipWeight.le_one {m : ℕ} {w : Fin m → ℝ}
    (hw : IsMembershipWeight w) (i : Fin m) : w i ≤ 1 := by
  rw [← hw.sum_eq_one]
  exact Finset.single_le_sum (fun k _ => hw.nonneg k) (Finset.mem_univ i)

theorem IsMembershipWeight.nonempty {m : ℕ} {w : Fin m → ℝ}
    (hw : IsMembershipWeight w) : Nonempty (Fin m) := by
  by_contra h_empty
  have : IsEmpty (Fin m) := not_nonempty_iff.mp h_empty
  have h0 : (∑ i : Fin m, w i) = 0 := Finset.sum_of_isEmpty _
  linarith [hw.sum_eq_one]

/-- Every standard fuzzy membership weight vector has at least one strictly positive entry. -/
theorem IsMembershipWeight.exists_pos {m : ℕ} {w : Fin m → ℝ}
    (hw : IsMembershipWeight w) : ∃ i : Fin m, 0 < w i := by
  by_contra h_all
  push Not at h_all
  have h_zero : ∀ i : Fin m, w i = 0 := fun i => le_antisymm (h_all i) (hw.nonneg i)
  have h_sum : ∑ i : Fin m, w i = 0 := Finset.sum_eq_zero (fun i _ => h_zero i)
  linarith [hw.sum_eq_one]

/-- Each row of a canonical row-stochastic Markov transition matrix forms a valid probability
weight vector. -/
theorem isMembershipWeight_row_of_mem_rowStochastic {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N)) (i : Fin N) : IsMembershipWeight (P i) :=
  ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP i⟩

/-- The double sum of product membership weights
$\sum_{\hbar=1}^t \sum_{\upsilon=1}^v \theta_\hbar \vartheta_\upsilon$ equals $1$. -/
theorem IsMembershipWeight.sum_mul_eq_one {t v : ℕ} {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) :
    ∑ ħ : Fin t, ∑ υ : Fin v, θ ħ * ϑ υ = 1 := by
  calc
    ∑ ħ : Fin t, ∑ υ : Fin v, θ ħ * ϑ υ
      = ∑ ħ : Fin t, θ ħ * (∑ υ : Fin v, ϑ υ) := by
          congr 1; ext ħ; rw [← Finset.mul_sum]
    _ = ∑ ħ : Fin t, θ ħ * 1 := by simp [hϑ.sum_eq_one]
    _ = 1 := by simp [hθ.sum_eq_one]

/-- The triple sum of product membership weights
$\sum_{\lambda=1}^t \sum_{\hbar=1}^t \sum_{\upsilon=1}^v
\theta_{\lambda+} \theta_\hbar \vartheta_\upsilon$ equals $1$. -/
theorem IsMembershipWeight.triple_sum_mul_eq_one {t v : ℕ}
    {θ_plus θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ_plus : IsMembershipWeight θ_plus) (hθ : IsMembershipWeight θ)
    (hϑ : IsMembershipWeight ϑ) :
    ∑ l : Fin t, ∑ ħ : Fin t, ∑ υ : Fin v, θ_plus l * θ ħ * ϑ υ = 1 := by
  have h2 := hθ.sum_mul_eq_one hϑ
  calc
    ∑ l : Fin t, ∑ ħ : Fin t, ∑ υ : Fin v, θ_plus l * θ ħ * ϑ υ
      = ∑ l : Fin t, θ_plus l * (∑ ħ : Fin t, ∑ υ : Fin v, θ ħ * ϑ υ) := by
          congr 1; ext l
          rw [Finset.mul_sum]
          congr 1; ext ħ
          rw [Finset.mul_sum]
          congr 1; ext υ
          ring
    _ = ∑ l : Fin t, θ_plus l * 1 := by rw [h2]
    _ = 1 := by simp [hθ_plus.sum_eq_one]

/-- Rule firing strength obtained as the product of premise membership grades across all premise
variables:
$\mathcal{F}_\hbar(f(x_s)) = \prod_{\alpha=1}^r \mathcal{F}_\hbar^{(\alpha)}(f^{(\alpha)}(x_s))$. -/
def firingStrength {t r : ℕ} (grade : Fin t → Fin r → ℝ) (ħ : Fin t) : ℝ :=
  ∏ α : Fin r, grade ħ α

theorem firingStrength_def {t r : ℕ} (grade : Fin t → Fin r → ℝ) (ħ : Fin t) :
    firingStrength grade ħ = ∏ α : Fin r, grade ħ α :=
  rfl

theorem firingStrength_nonneg {t r : ℕ} {grade : Fin t → Fin r → ℝ} {ħ : Fin t}
    (h : ∀ α : Fin r, 0 ≤ grade ħ α) : 0 ≤ firingStrength grade ħ :=
  Finset.prod_nonneg (fun α _ => h α)

theorem firingStrength_pos {t r : ℕ} {grade : Fin t → Fin r → ℝ} {ħ : Fin t}
    (h : ∀ α : Fin r, 0 < grade ħ α) : 0 < firingStrength grade ħ :=
  Finset.prod_pos (fun α _ => h α)

/-- Normalized T–S fuzzy membership function:
$\theta_\hbar = \mathcal{F}_\hbar / \sum_{l=1}^t \mathcal{F}_l$. -/
noncomputable def normalizedMembership {t r : ℕ} (grade : Fin t → Fin r → ℝ) (ħ : Fin t) : ℝ :=
  firingStrength grade ħ / ∑ l : Fin t, firingStrength grade l

theorem normalizedMembership_def {t r : ℕ} (grade : Fin t → Fin r → ℝ) (ħ : Fin t) :
    normalizedMembership grade ħ =
      firingStrength grade ħ / ∑ l : Fin t, firingStrength grade l :=
  rfl

/-- Whenever all premise membership grades are nonnegative and the total firing strength is
strictly positive, `normalizedMembership` defines a valid fuzzy membership weight distribution. -/
theorem isMembershipWeight_normalizedMembership {t r : ℕ} {grade : Fin t → Fin r → ℝ}
    (h_nonneg : ∀ ħ α, 0 ≤ grade ħ α)
    (h_pos : 0 < ∑ l : Fin t, firingStrength grade l) :
    IsMembershipWeight (normalizedMembership grade) := by
  refine ⟨fun ħ => ?_, ?_⟩
  · exact div_nonneg (firingStrength_nonneg (h_nonneg ħ)) (le_of_lt h_pos)
  · simp only [normalizedMembership, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt h_pos)

/-- If all premise grades are nonnegative and at least one fuzzy rule has strictly positive premise
grades, `normalizedMembership` forms a valid fuzzy membership weight distribution. -/
theorem isMembershipWeight_normalizedMembership_of_exists_pos {t r : ℕ}
    {grade : Fin t → Fin r → ℝ}
    (h_nonneg : ∀ ħ α, 0 ≤ grade ħ α)
    (h_ex : ∃ ħ : Fin t, ∀ α : Fin r, 0 < grade ħ α) :
    IsMembershipWeight (normalizedMembership grade) := by
  rcases h_ex with ⟨ħ₀, hħ₀⟩
  apply isMembershipWeight_normalizedMembership h_nonneg
  exact lt_of_lt_of_le (firingStrength_pos hħ₀)
    (Finset.single_le_sum (fun l _ => firingStrength_nonneg (h_nonneg l)) (Finset.mem_univ ħ₀))

/-! ### 2. Takagi–Sugeno Fuzzy Markovian Jump System Model and Canonical Markov Law -/

/-- A discrete-time Takagi–Sugeno fuzzy Markovian jump system (FMJS) with $N$ Markovian modes,
$t$ plant IF–THEN fuzzy rules, state dimension $n_x$, and control input dimension $n_u$, backed by
Mathlib's canonical row-stochastic transition matrix submonoid `Matrix.rowStochastic`. -/
@[ext]
structure FMJS (N t n_x n_u : ℕ) where
  /-- Mode- and rule-indexed state transition matrices
  $A_{\imath, \hbar} \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Mode- and rule-indexed control input matrices
  $B_{\imath, \hbar} \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Fin N → Fin t → Matrix (Fin n_x) (Fin n_u) ℝ
  /-- Markov chain transition probability matrix
  $\mathbb{P} = [p_{\imath\jmath}] \in \mathbb{R}^{N \times N}$. -/
  P : Matrix (Fin N) (Fin N) ℝ
  /-- Canonical Mathlib proof that $\mathbb{P}$ is a row-stochastic transition matrix. -/
  isTransition : P ∈ Matrix.rowStochastic ℝ (Fin N)

theorem FMJS.entry_nonneg {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i j : Fin N) :
    0 ≤ sys.P i j :=
  nonneg_of_mem_rowStochastic sys.isTransition

theorem FMJS.row_sum_eq_one {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i : Fin N) :
    ∑ j : Fin N, sys.P i j = 1 :=
  sum_row_of_mem_rowStochastic sys.isTransition i

theorem FMJS.entry_le_one {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i j : Fin N) :
    sys.P i j ≤ 1 :=
  le_one_of_mem_rowStochastic sys.isTransition

/-- Canonical discrete Markov transition kernel on `Fin N` constructed from the row-stochastic
transition probability matrix `sys.P` via `Matrix.rowStochastic.toKernel`. -/
noncomputable def FMJS.modeKernel {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) :
    Kernel (Fin N) (Fin N) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun i j => (⟨sys.P i j, sys.entry_nonneg i j⟩ : ℝ≥0),
      Matrix.mem_rowStochastic_iff_sum.2
        ⟨fun i j => NNReal.coe_le_coe.mp (sys.entry_nonneg i j),
         fun i => NNReal.coe_injective (by
           simp only [NNReal.coe_sum, NNReal.coe_one]
           exact sys.row_sum_eq_one i)⟩⟩

instance FMJS.modeKernel_isMarkovKernel {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) :
    IsMarkovKernel sys.modeKernel := by
  dsimp only [FMJS.modeKernel]
  infer_instance

@[simp]
theorem FMJS.modeKernel_apply_singleton {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i j : Fin N) :
    sys.modeKernel i {j} = ENNReal.ofReal (sys.P i j) := by
  rw [FMJS.modeKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (sys.entry_nonneg i j)]
  rfl

/-- Canonical path-space probability measure `TauCeti.Probability.markovChainLaw` on
`ℕ → Fin N` for the homogeneous Markov mode process $\{\zeta_s\}_{s \ge 0}$ starting at initial
mode $\zeta_0 = i_0$. -/
noncomputable def FMJS.modeLaw {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i₀ : Fin N) :
    Measure (ℕ → Fin N) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac i₀) sys.modeKernel

instance FMJS.modeLaw_isProbabilityMeasure {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) :
    IsProbabilityMeasure (sys.modeLaw i₀) := by
  dsimp only [FMJS.modeLaw]
  infer_instance

/-- Finite-prefix path weight $\mathbf{1}_{p_0 = i_0} \prod_{k=0}^{m-1} p_{p_k, p_{k+1}}$. -/
def FMJS.prefixWeight {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i₀ : Fin N) (m : ℕ)
    (p : Fin (m + 1) → Fin N) : ℝ :=
  (if p 0 = i₀ then (1 : ℝ) else 0) * ∏ k : Fin m, sys.P (p k.castSucc) (p k.succ)

theorem FMJS.prefixWeight_nonneg {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (i₀ : Fin N)
    (m : ℕ) (p : Fin (m + 1) → Fin N) :
    0 ≤ sys.prefixWeight i₀ m p := by
  unfold FMJS.prefixWeight
  refine mul_nonneg (by split_ifs <;> norm_num) ?_
  exact Finset.prod_nonneg (fun k _ => sys.entry_nonneg _ _)

/-- Exact finite-prefix Bochner integral formula under the canonical Markov chain path measure
`sys.modeLaw i₀`. -/
theorem FMJS.integral_modeLaw_prefix {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (m : ℕ) (G : (Fin (m + 1) → Fin N) → ℝ) :
    ∫ ζ, G (fun k : Fin (m + 1) => ζ k) ∂(sys.modeLaw i₀) =
      ∑ p : Fin (m + 1) → Fin N, sys.prefixWeight i₀ m p * G p := by
  have hproj : Measurable (fun (ζ : ℕ → Fin N) (k : Fin (m + 1)) => ζ k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply k.1
  rw [← integral_map hproj.aemeasurable (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, FMJS.modeLaw, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp only [FMJS.modeKernel_apply_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have h_dirac : (Set.indicator {p 0} 1 i₀ : ℝ≥0∞) =
      ENNReal.ofReal (if p 0 = i₀ then (1 : ℝ) else 0) := by
    by_cases h : p 0 = i₀
    · simp [h]
    · have h' : i₀ ≠ p 0 := Ne.symm h
      simp [h, h']
  rw [h_dirac, ← ENNReal.ofReal_prod_of_nonneg (fun k _ => sys.entry_nonneg _ _),
    ← ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
  exact ENNReal.toReal_ofReal (sys.prefixWeight_nonneg i₀ m p)

/-- Every finite-prefix observable on `ℕ → Fin N` is integrable under `sys.modeLaw i₀`. -/
theorem FMJS.integrable_modeLaw_prefix {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (m : ℕ) (G : (Fin (m + 1) → Fin N) → ℝ) :
    Integrable (fun ζ => G (fun k : Fin (m + 1) => ζ k)) (sys.modeLaw i₀) := by
  have hproj : Measurable (fun (ζ : ℕ → Fin N) (k : Fin (m + 1)) => ζ k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply k.1
  exact (Integrable.of_finite (μ := (sys.modeLaw i₀).map
      (fun (ζ : ℕ → Fin N) (k : Fin (m + 1)) => ζ k)) (f := G)).comp_measurable hproj

/-- Time-0 expectation under `sys.modeLaw i₀` evaluates deterministically at `i₀`. -/
theorem FMJS.integral_modeLaw_zero {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (f : Fin N → ℝ) :
    ∫ ζ, f (ζ 0) ∂(sys.modeLaw i₀) = f i₀ := by
  have h := sys.integral_modeLaw_prefix i₀ 0 (fun p => f (p 0))
  simp only [Fin.val_zero] at h
  rw [h]
  let e : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
  rw [← Equiv.sum_comp e.symm]
  simp only [FMJS.prefixWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Finset.sum_eq_single i₀]
  · simp [e]
  · intro b _ hb
    have h0 : (e.symm b) 0 = b := rfl
    simp [h0, hb]
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

/-- One-step Markov expectation tower identity: for any observable $H(\zeta_0, \dots, \zeta_s,
\zeta_{s+1})$ depending on the mode history through step $s$ and the next mode $\zeta_{s+1}$,
its expectation under `sys.modeLaw i₀` equals the expectation of the conditional transition sum
$\sum_{j=1}^N p_{\zeta_s, j} H(\zeta_0, \dots, \zeta_s, j)$. -/
theorem FMJS.integral_modeLaw_step {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (s : ℕ) (H : (Fin (s + 1) → Fin N) → Fin N → ℝ) :
    ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) =
      ∫ ζ, (∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
        ∂(sys.modeLaw i₀) := by
  have h_lhs :
      ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) =
        ∑ p : Fin (s + 2) → Fin N,
          sys.prefixWeight i₀ (s + 1) p * H (fun k => p k.castSucc) (p (Fin.last (s + 1))) := by
    have := sys.integral_modeLaw_prefix i₀ (s + 1)
      (fun p => H (fun k : Fin (s + 1) => p k.castSucc) (p (Fin.last (s + 1))))
    simpa [Fin.val_castSucc, Fin.val_last] using this
  have h_rhs :
      ∫ ζ, (∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j) ∂(sys.modeLaw i₀) =
        ∑ q : Fin (s + 1) → Fin N,
          sys.prefixWeight i₀ s q * ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j := by
    have := sys.integral_modeLaw_prefix i₀ s
      (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
    simpa [Fin.val_last] using this
  rw [h_lhs, h_rhs]
  let e : ((Fin (s + 1) → Fin N) × Fin N) ≃ (Fin (s + 2) → Fin N) :=
    { toFun := fun ⟨q, j⟩ => Fin.snoc q j
      invFun := fun p => (fun k => p k.castSucc, p (Fin.last (s + 1)))
      left_inv := fun ⟨q, j⟩ => by
        ext k
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun p => by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_init : (fun k : Fin (s + 1) => e (q, j) k.castSucc) = q := by
    ext k; simp [e, Fin.snoc_castSucc]
  have h_last : e (q, j) (Fin.last (s + 1)) = j := by
    simp [e, Fin.snoc_last]
  have h_w : sys.prefixWeight i₀ (s + 1) (e (q, j)) =
      sys.prefixWeight i₀ s q * sys.P (q (Fin.last s)) j := by
    unfold FMJS.prefixWeight
    have h0 : e (q, j) 0 = q 0 := by
      have : (0 : Fin (s + 2)) = (0 : Fin (s + 1)).castSucc := rfl
      rw [this]; simp [e]
    rw [h0, Fin.prod_univ_castSucc]
    have h_prod :
        ∏ k : Fin s, sys.P (e (q, j) k.castSucc.castSucc) (e (q, j) k.castSucc.succ) =
          ∏ k : Fin s, sys.P (q k.castSucc) (q k.succ) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have h_s : k.castSucc.succ = k.succ.castSucc := rfl
      simp only [e, Equiv.coe_fn_mk, h_s, Fin.snoc_castSucc]
    have h_last_step :
        sys.P (e (q, j) (Fin.last s).castSucc) (e (q, j) (Fin.last s).succ) =
          sys.P (q (Fin.last s)) j := by
      have hs : (Fin.last s).succ = Fin.last (s + 1) := by ext; simp
      rw [hs]; simp [e, Fin.snoc_castSucc, Fin.snoc_last]
    rw [h_prod, h_last_step]; ring
  rw [h_init, h_last, h_w]; ring

/-- One-step Markov transition measure identity (eq. (2) in $\mathbb{R}_{\ge 0}^\infty$):
for any initial mode $i_0$, time step $s$, and modes $\imath, \jmath \in \mathcal{I}_N$,
the joint path measure of $\{\zeta_s = \imath, \zeta_{s+1} = \jmath\}$ equals
$p_{\imath\jmath}$ times the marginal measure of $\{\zeta_s = \imath\}$. -/
theorem FMJS.modeLaw_step {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (s : ℕ) (i j : Fin N) :
    sys.modeLaw i₀ {ζ | ζ s = i ∧ ζ (s + 1) = j} =
      ENNReal.ofReal (sys.P i j) * sys.modeLaw i₀ {ζ | ζ s = i} := by
  have hpair : Measurable fun ζ : ℕ → Fin N => (ζ s, ζ (s + 1)) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply (s + 1))
  have hpre : ({ζ : ℕ → Fin N | ζ s = i ∧ ζ (s + 1) = j} : Set (ℕ → Fin N)) =
      (fun ζ : ℕ → Fin N => (ζ s, ζ (s + 1))) ⁻¹' {(i, j)} := by
    ext ζ
    simp
  rw [hpre, ← Measure.map_apply hpair (measurableSet_singleton (i, j)),
    FMJS.modeLaw, TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply (measurableSet_singleton (i, j))]
  have hint : ∀ x : Fin N,
      sys.modeKernel x (Prod.mk x ⁻¹' ({(i, j)} : Set (Fin N × Fin N))) =
        Set.indicator {i} (fun _ => ENNReal.ofReal (sys.P i j)) x := by
    intro x
    by_cases hx : x = i
    · subst hx
      have hfib : (Prod.mk x ⁻¹' ({(x, j)} : Set (Fin N × Fin N))) = {j} := by
        ext y
        simp
      rw [hfib, Set.indicator_of_mem (Set.mem_singleton x), FMJS.modeKernel,
        Matrix.rowStochastic.toKernel_apply_singleton,
        ENNReal.ofReal_eq_coe_nnreal (sys.entry_nonneg x j)]
      rfl
    · have hfib : (Prod.mk x ⁻¹' ({(i, j)} : Set (Fin N × Fin N))) = ∅ := by
        ext y
        simp [hx]
      rw [hfib, measure_empty, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]
  rw [lintegral_congr hint, lintegral_indicator (measurableSet_singleton i), setLIntegral_const,
    Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton i)]
  rfl

/-- Literal one-step Markov transition probability identity (eq. (2)):
$\mathbb{P}_{i_0}\{\zeta_s = \imath, \zeta_{s+1} = \jmath\} =
p_{\imath\jmath} \, \mathbb{P}_{i_0}\{\zeta_s = \imath\}$. -/
theorem FMJS.prob_modeLaw_step {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i₀ : Fin N) (s : ℕ) (i j : Fin N) :
    (sys.modeLaw i₀).real {ζ | ζ s = i ∧ ζ (s + 1) = j} =
      sys.P i j * (sys.modeLaw i₀).real {ζ | ζ s = i} := by
  rw [Measure.real, Measure.real, sys.modeLaw_step i₀ s i j, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sys.entry_nonneg i j)]

/-- Tonelli equivalence under `sys.modeLaw i₀`: for a sequence of nonnegative finite-prefix
observables $f_s(\zeta)$, finiteness of the expected infinite sum
$\mathbb{E}\{\sum_{s=0}^\infty f_s(\zeta)\} < \infty$ is equivalent to summability of the
expectations $\sum_{s=0}^\infty \mathbb{E}\{f_s(\zeta)\}$. -/
theorem FMJS.lintegral_tsum_lt_top_iff_summable_integral {N t n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) (i₀ : Fin N) (f : ℕ → (ℕ → Fin N) → ℝ)
    (h_meas : ∀ s, Measurable (f s)) (h_int : ∀ s, Integrable (f s) (sys.modeLaw i₀))
    (h_nonneg : ∀ s ζ, 0 ≤ f s ζ) :
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (f s ζ) ∂(sys.modeLaw i₀)) < ⊤ ↔
      Summable (fun s : ℕ => ∫ ζ, f s ζ ∂(sys.modeLaw i₀)) := by
  rw [lintegral_tsum (fun s => (h_meas s).ennreal_ofReal.aemeasurable)]
  have h_eq : ∀ s : ℕ,
      (∫⁻ ζ, ENNReal.ofReal (f s ζ) ∂(sys.modeLaw i₀)) =
        ENNReal.ofReal (∫ ζ, f s ζ ∂(sys.modeLaw i₀)) := fun s =>
    (ofReal_integral_eq_lintegral_ofReal (h_int s) (Filter.Eventually.of_forall (h_nonneg s))).symm
  simp_rw [h_eq]
  have h_int_nonneg : ∀ s : ℕ, 0 ≤ ∫ ζ, f s ζ ∂(sys.modeLaw i₀) :=
    fun s => integral_nonneg (h_nonneg s)
  let g : ℕ → ℝ≥0 := fun s => ⟨∫ ζ, f s ζ ∂(sys.modeLaw i₀), h_int_nonneg s⟩
  have h_coe : ∀ s : ℕ, ENNReal.ofReal (∫ ζ, f s ζ ∂(sys.modeLaw i₀)) = (g s : ℝ≥0∞) := fun s =>
    ENNReal.ofReal_eq_coe_nnreal (h_int_nonneg s)
  simp_rw [h_coe, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  exact (NNReal.summable_coe (f := g)).symm

/-! ### 3. Local IF–THEN Rule Dynamics, Blended Dynamics, and Hard Constraints -/

/-- Local state update of Plant Rule $\hbar$ in Markov mode $\imath$:
$x_{s+1} = A_{\imath, \hbar} x_s + B_{\imath, \hbar} u_s$. -/
def FMJS.ruleStepState {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (ħ : Fin t) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Fin n_x → ℝ :=
  sys.A i ħ *ᵥ x + sys.B i ħ *ᵥ u

@[simp, grind =]
theorem FMJS.ruleStepState_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (ħ : Fin t) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    sys.ruleStepState i ħ x u = sys.A i ħ *ᵥ x + sys.B i ħ *ᵥ u :=
  rfl

/-- Fuzzy-blended state matrix
$A_{\imath\theta} = \sum_{\hbar=1}^t \theta_\hbar A_{\imath, \hbar}$. -/
def FMJS.blendedA {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  ∑ ħ : Fin t, θ ħ • sys.A i ħ

theorem FMJS.blendedA_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) :
    sys.blendedA i θ = ∑ ħ : Fin t, θ ħ • sys.A i ħ :=
  rfl

/-- Fuzzy-blended input matrix
$B_{\imath\theta} = \sum_{\hbar=1}^t \theta_\hbar B_{\imath, \hbar}$. -/
def FMJS.blendedB {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) : Matrix (Fin n_x) (Fin n_u) ℝ :=
  ∑ ħ : Fin t, θ ħ • sys.B i ħ

theorem FMJS.blendedB_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) :
    sys.blendedB i θ = ∑ ħ : Fin t, θ ħ • sys.B i ħ :=
  rfl

/-- Overall T–S FMJS one-step state evolution in mode $\imath$ under membership weights $\theta$:
$x_{s+1} = A_{\imath\theta} x_s + B_{\imath\theta} u_s$. -/
def FMJS.stepState {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : Fin n_x → ℝ :=
  sys.blendedA i θ *ᵥ x + sys.blendedB i θ *ᵥ u

theorem FMJS.stepState_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    sys.stepState i θ x u = sys.blendedA i θ *ᵥ x + sys.blendedB i θ *ᵥ u :=
  rfl

@[simp]
theorem FMJS.stepState_zero {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) :
    sys.stepState i θ 0 0 = 0 := by
  simp [FMJS.stepState]

/-- Matrix-vector multiplication distributes over a finite linear combination of matrices. -/
theorem sum_smul_matrix_mulVec {ι m n : Type*} [Fintype ι] [Fintype n]
    (w : ι → ℝ) (M : ι → Matrix m n ℝ) (x : n → ℝ) :
    (∑ i : ι, w i • M i) *ᵥ x = ∑ i : ι, w i • (M i *ᵥ x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]
    congr 1
    ext r
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The overall T–S FMJS state update equals the $\theta$-weighted convex combination of the
individual rule state updates. -/
theorem FMJS.stepState_eq_sum_ruleStepState {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    sys.stepState i θ x u = ∑ ħ : Fin t, θ ħ • sys.ruleStepState i ħ x u := by
  simp only [FMJS.stepState, FMJS.blendedA, FMJS.blendedB, FMJS.ruleStepState,
    sum_smul_matrix_mulVec, ← Finset.sum_add_distrib, smul_add]

/-- Hard componentwise input amplitude constraint $|[u_s]_e| \le [\breve{u}]_e$ for all
$e \in \mathcal{I}_{n_u}$. -/
def satisfiesInputConstraint {n_u : ℕ} (u_max : Fin n_u → ℝ) (u : Fin n_u → ℝ) : Prop :=
  ∀ e : Fin n_u, |u e| ≤ u_max e

@[simp, grind =]
theorem satisfiesInputConstraint_iff {n_u : ℕ} {u_max u : Fin n_u → ℝ} :
    satisfiesInputConstraint u_max u ↔ ∀ e : Fin n_u, |u e| ≤ u_max e :=
  Iff.rfl

/-- Hard componentwise linear state constraint $|[\Phi]_f x_s| \le [\breve{x}]_f$ for all
$f \in \mathcal{I}_{n_x}$. -/
def satisfiesStateConstraint {n_x : ℕ} (Φ : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x_max : Fin n_x → ℝ) (x : Fin n_x → ℝ) : Prop :=
  ∀ f : Fin n_x, |(Φ *ᵥ x) f| ≤ x_max f

@[simp, grind =]
theorem satisfiesStateConstraint_iff {n_x : ℕ} {Φ : Matrix (Fin n_x) (Fin n_x) ℝ}
    {x_max x : Fin n_x → ℝ} :
    satisfiesStateConstraint Φ x_max x ↔ ∀ f : Fin n_x, |(Φ *ᵥ x) f| ≤ x_max f :=
  Iff.rfl

/-- Convexity of the hard input constraint under fuzzy membership blending. -/
theorem satisfiesInputConstraint_convex_sum {v n_u : ℕ} {ϑ : Fin v → ℝ}
    (hϑ : IsMembershipWeight ϑ) {u_max : Fin n_u → ℝ} {u_rule : Fin v → Fin n_u → ℝ}
    (h_rule : ∀ υ : Fin v, satisfiesInputConstraint u_max (u_rule υ)) :
    satisfiesInputConstraint u_max (∑ υ : Fin v, ϑ υ • u_rule υ) := by
  intro e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    |∑ υ : Fin v, ϑ υ * u_rule υ e|
      ≤ ∑ υ : Fin v, |ϑ υ * u_rule υ e| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ υ : Fin v, ϑ υ * |u_rule υ e| := by
        congr 1; ext υ; rw [abs_mul, abs_of_nonneg (hϑ.nonneg υ)]
    _ ≤ ∑ υ : Fin v, ϑ υ * u_max e :=
        Finset.sum_le_sum (fun υ _ => mul_le_mul_of_nonneg_left (h_rule υ e) (hϑ.nonneg υ))
    _ = (∑ υ : Fin v, ϑ υ) * u_max e := by rw [← Finset.sum_mul]
    _ = u_max e := by rw [hϑ.sum_eq_one, one_mul]

/-- Convexity of the hard state constraint under fuzzy membership blending. -/
theorem satisfiesStateConstraint_convex_sum {t n_x : ℕ} {θ : Fin t → ℝ}
    (hθ : IsMembershipWeight θ) {Φ : Matrix (Fin n_x) (Fin n_x) ℝ}
    {x_max : Fin n_x → ℝ} {x_rule : Fin t → Fin n_x → ℝ}
    (h_rule : ∀ ħ : Fin t, satisfiesStateConstraint Φ x_max (x_rule ħ)) :
    satisfiesStateConstraint Φ x_max (∑ ħ : Fin t, θ ħ • x_rule ħ) := by
  intro f
  have h_lin : (Φ *ᵥ ∑ ħ : Fin t, θ ħ • x_rule ħ) f =
      ∑ ħ : Fin t, θ ħ * (Φ *ᵥ x_rule ħ) f := by
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ħ _ => Finset.sum_congr rfl fun c _ => by ring
  rw [h_lin]
  calc
    |∑ ħ : Fin t, θ ħ * (Φ *ᵥ x_rule ħ) f|
      ≤ ∑ ħ : Fin t, |θ ħ * (Φ *ᵥ x_rule ħ) f| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ħ : Fin t, θ ħ * |(Φ *ᵥ x_rule ħ) f| := by
        congr 1; ext ħ; rw [abs_mul, abs_of_nonneg (hθ.nonneg ħ)]
    _ ≤ ∑ ħ : Fin t, θ ħ * x_max f :=
        Finset.sum_le_sum (fun ħ _ => mul_le_mul_of_nonneg_left (h_rule ħ f) (hθ.nonneg ħ))
    _ = (∑ ħ : Fin t, θ ħ) * x_max f := by rw [← Finset.sum_mul]
    _ = x_max f := by rw [hθ.sum_eq_one, one_mul]

/-! ### 4. DPO-Based Fuzzy Predictive Dynamic Controller -/

/-- A mode-dependent fuzzy predictive dynamic controller with $N$ Markovian modes, $v$ controller
inference rules, state dimension $n_x$, and control dimension $n_u$. -/
@[ext]
structure DPOController (N v n_x n_u : ℕ) where
  /-- Mode-dependent fuzzy state-feedback gains
  $K_{\imath, \upsilon} \in \mathbb{R}^{n_u \times n_x}$. -/
  K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ
  /-- Dynamic feedback perturbation gains
  $\mathcal{C}_{\imath, \upsilon} \in \mathbb{R}^{n_u \times n_x}$. -/
  C : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ
  /-- Dynamic controller state transition gains
  $\mathcal{A}_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  A_eta : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ

/-- Rule-level perturbation variable
$c_{s+\ell|s, \upsilon} = \mathcal{C}_{\imath, \upsilon} \eta_{s+\ell|s}$. -/
def DPOController.rulePerturbation {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (υ : Fin v) (η : Fin n_x → ℝ) : Fin n_u → ℝ :=
  ctrl.C i υ *ᵥ η

/-- Rule-level predictive control input
$u_{s+\ell|s} = K_{\imath, \upsilon} x_{s+\ell|s} + c_{s+\ell|s, \upsilon}$. -/
def DPOController.ruleControlInput {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (υ : Fin v) (x η : Fin n_x → ℝ) : Fin n_u → ℝ :=
  ctrl.K i υ *ᵥ x + ctrl.rulePerturbation i υ η

/-- Rule-level dynamic controller state transition
$\eta_{s+\ell+1|s} = \mathcal{A}_{\imath, \upsilon} \eta_{s+\ell|s}$. -/
def DPOController.ruleStepEta {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (υ : Fin v) (η : Fin n_x → ℝ) : Fin n_x → ℝ :=
  ctrl.A_eta i υ *ᵥ η

/-- Blended state-feedback gain
$K_{\imath\vartheta} = \sum_{\upsilon=1}^v \vartheta_\upsilon K_{\imath, \upsilon}$. -/
def DPOController.blendedK {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) : Matrix (Fin n_u) (Fin n_x) ℝ :=
  ∑ υ : Fin v, ϑ υ • ctrl.K i υ

/-- Blended dynamic perturbation gain
$\mathcal{C}_{\imath\vartheta} =
\sum_{\upsilon=1}^v \vartheta_\upsilon \mathcal{C}_{\imath, \upsilon}$. -/
def DPOController.blendedC {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) : Matrix (Fin n_u) (Fin n_x) ℝ :=
  ∑ υ : Fin v, ϑ υ • ctrl.C i υ

/-- Blended dynamic controller transition matrix
$\mathcal{A}_{\imath\vartheta} =
\sum_{\upsilon=1}^v \vartheta_\upsilon \mathcal{A}_{\imath, \upsilon}$. -/
def DPOController.blendedAEta {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  ∑ υ : Fin v, ϑ υ • ctrl.A_eta i υ

/-- Integrated fuzzy perturbation vector
$c_{s+\ell|s, \vartheta} = \mathcal{C}_{\imath\vartheta} \eta_{s+\ell|s}$. -/
def DPOController.perturbation {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) (η : Fin n_x → ℝ) : Fin n_u → ℝ :=
  ctrl.blendedC i ϑ *ᵥ η

/-- Integrated T–S fuzzy predictive control law
$u_{s+\ell|s} = K_{\imath\vartheta} x_{s+\ell|s} + c_{s+\ell|s, \vartheta}$. -/
def DPOController.controlInput {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) : Fin n_u → ℝ :=
  ctrl.blendedK i ϑ *ᵥ x + ctrl.perturbation i ϑ η

/-- Integrated dynamic controller state update
$\eta_{s+\ell+1|s} = \mathcal{A}_{\imath\vartheta} \eta_{s+\ell|s}$. -/
def DPOController.stepEta {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) (η : Fin n_x → ℝ) : Fin n_x → ℝ :=
  ctrl.blendedAEta i ϑ *ᵥ η

@[simp]
theorem DPOController.perturbation_zero {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) : ctrl.perturbation i ϑ 0 = 0 := by
  simp [DPOController.perturbation]

@[simp]
theorem DPOController.controlInput_zero_eta {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) :
    ctrl.controlInput i ϑ x 0 = ctrl.blendedK i ϑ *ᵥ x := by
  simp [DPOController.controlInput]

@[simp]
theorem DPOController.stepEta_zero {N v n_x n_u : ℕ} (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (ϑ : Fin v → ℝ) : ctrl.stepEta i ϑ 0 = 0 := by
  simp [DPOController.stepEta]

theorem DPOController.perturbation_eq_sum_rulePerturbation {N v n_x n_u : ℕ}
    (ctrl : DPOController N v n_x n_u) (i : Fin N) (ϑ : Fin v → ℝ) (η : Fin n_x → ℝ) :
    ctrl.perturbation i ϑ η = ∑ υ : Fin v, ϑ υ • ctrl.rulePerturbation i υ η := by
  simp only [DPOController.perturbation, DPOController.blendedC, DPOController.rulePerturbation,
    sum_smul_matrix_mulVec]

theorem DPOController.controlInput_eq_sum_ruleControlInput {N v n_x n_u : ℕ}
    (ctrl : DPOController N v n_x n_u) (i : Fin N) (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) :
    ctrl.controlInput i ϑ x η = ∑ υ : Fin v, ϑ υ • ctrl.ruleControlInput i υ x η := by
  simp only [DPOController.controlInput, DPOController.blendedK,
    DPOController.perturbation_eq_sum_rulePerturbation, DPOController.ruleControlInput,
    sum_smul_matrix_mulVec, ← Finset.sum_add_distrib, smul_add]

theorem DPOController.stepEta_eq_sum_ruleStepEta {N v n_x n_u : ℕ}
    (ctrl : DPOController N v n_x n_u) (i : Fin N) (ϑ : Fin v → ℝ) (η : Fin n_x → ℝ) :
    ctrl.stepEta i ϑ η = ∑ υ : Fin v, ϑ υ • ctrl.ruleStepEta i υ η := by
  simp only [DPOController.stepEta, DPOController.blendedAEta, DPOController.ruleStepEta,
    sum_smul_matrix_mulVec]

/-! ### 5. Quadratic Forms, Spectral Bounds, Mean-Square Stability, Invariance, and OP1 -/

/-- Weighted quadratic form $\|x\|_S^2 = x^T S x$. -/
def quadNormSq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (S *ᵥ x)

theorem quadNormSq_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq S x = x ⬝ᵥ (S *ᵥ x) :=
  rfl

@[simp]
theorem quadNormSq_zero {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : quadNormSq S 0 = 0 := by
  simp [quadNormSq]

@[simp]
theorem quadNormSq_zero_matrix {n : ℕ} (x : Fin n → ℝ) :
    quadNormSq (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quadNormSq]

@[simp]
theorem quadNormSq_one_eq_dotProduct_self {n : ℕ} (x : Fin n → ℝ) :
    quadNormSq (1 : Matrix (Fin n) (Fin n) ℝ) x = x ⬝ᵥ x := by
  simp [quadNormSq]

theorem quadNormSq_add_matrix {n : ℕ} (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq (S₁ + S₂) x = quadNormSq S₁ x + quadNormSq S₂ x := by
  simp [quadNormSq, add_mulVec, dotProduct_add]

theorem quadNormSq_sub_matrix {n : ℕ} (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq (S₁ - S₂) x = quadNormSq S₁ x - quadNormSq S₂ x := by
  simp [quadNormSq, sub_mulVec, dotProduct_sub]

theorem quadNormSq_smul_matrix {n : ℕ} (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq (c • S) x = c * quadNormSq S x := by
  simp only [quadNormSq, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadNormSq_sum_matrix {ι : Type*} [Fintype ι] {n : ℕ}
    (S : ι → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq (∑ i : ι, S i) x = ∑ i : ι, quadNormSq (S i) x := by
  classical
  unfold quadNormSq
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih]

theorem quadNormSq_mulVec {m n : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadNormSq S (M *ᵥ x) = quadNormSq (Mᵀ * S * M) x := by
  simp only [quadNormSq, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Mᵀ, vecMul_transpose]

theorem quadNormSq_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (x : Fin n → ℝ) : 0 ≤ quadNormSq S x := by
  simpa [quadNormSq] using (posSemidef_iff_dotProduct_mulVec.mp hS).2 x

theorem quadNormSq_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < quadNormSq S x := by
  simpa [quadNormSq] using (posDef_iff_dotProduct_mulVec.mp hS).2 hx

/-- Automatic spectral coercivity: every real positive-definite matrix
$S \in \mathbb{R}^{n \times n}$ admits a strictly positive scalar $\alpha > 0$ such that
$S - \alpha I_n \ge 0$, hence $\alpha (x^T x) \le x^T S x$ for all $x \in \mathbb{R}^n$. -/
theorem posDef_exists_coercivity {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ α : ℝ, 0 < α ∧ (S - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  by_cases hn : Nonempty (Fin n)
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    let vals : Finset ℝ := Finset.univ.image hS.1.eigenvalues
    have hvals_ne : vals.Nonempty := hne.image _
    refine ⟨vals.min' hvals_ne, ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.min'_mem vals hvals_ne) with ⟨i, _, hi⟩
      rw [← hi]
      exact hS.eigenvalues_pos i
    · let α := vals.min' hvals_ne
      let U : Matrix (Fin n) (Fin n) ℝ := (hS.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      have hU_mul : U * Uᵀ = 1 := by
        have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
        simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
      have h_spec : S = U * diagonal hS.1.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial] using hS.1.spectral_theorem
      have h_eq : S - α • (1 : Matrix (Fin n) (Fin n) ℝ) =
          (Uᵀ)ᴴ * diagonal (fun i => hS.1.eigenvalues i - α) * Uᵀ := by
        have h_diag : diagonal (fun i => hS.1.eigenvalues i - α) =
            diagonal hS.1.eigenvalues - α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, h_diag, mul_sub, sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, ← h_spec]
      rw [h_eq]
      have hD_psd : (diagonal (fun i => hS.1.eigenvalues i - α)).PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro i
        have hle : α ≤ hS.1.eigenvalues i :=
          Finset.min'_le vals (hS.1.eigenvalues i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        linarith
      exact hD_psd.conjTranspose_mul_mul_same Uᵀ
  · refine ⟨1, zero_lt_one, ?_⟩
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    rw [posSemidef_iff_dotProduct_mulVec]
    exact ⟨by ext i; exact isEmptyElim i, fun x => by simp⟩

/-- Automatic spectral upper bound: for any real positive-semidefinite matrix
$P \in \mathbb{R}^{n \times n}$, $\mathrm{tr}(P) I_n - P \ge 0$, hence
$x^T P x \le \mathrm{tr}(P) (x^T x)$ for all $x \in \mathbb{R}^n$. -/
theorem posSemidef_trace_smul_one_sub {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    (P.trace • (1 : Matrix (Fin n) (Fin n) ℝ) - P).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have h_spec : P = U * diagonal hP.1.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hP.1.spectral_theorem
  have h_eq : P.trace • (1 : Matrix (Fin n) (Fin n) ℝ) - P =
      (Uᵀ)ᴴ * diagonal (fun i => P.trace - hP.1.eigenvalues i) * Uᵀ := by
    have h_diag : diagonal (fun i => P.trace - hP.1.eigenvalues i) =
        P.trace • (1 : Matrix (Fin n) (Fin n) ℝ) - diagonal hP.1.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, h_diag, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, ← h_spec]
  rw [h_eq]
  have hD_psd : (diagonal (fun i => P.trace - hP.1.eigenvalues i)).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    have htr : P.trace = ∑ j : Fin n, hP.1.eigenvalues j := hP.1.trace_eq_sum_eigenvalues
    rw [htr]
    have hle : hP.1.eigenvalues i ≤ ∑ j : Fin n, hP.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hP.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  exact hD_psd.conjTranspose_mul_mul_same Uᵀ

/-- Autonomous FMJS state trajectory $x_{s+1} = A_{\zeta_s, \theta(x_s)} x_s$ along an infinite
Markov mode path $\zeta : \mathbb{N} \to \mathcal{I}_N$. -/
def autonomousTrajectory {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    ℕ → (Fin n_x → ℝ)
  | 0 => x₀
  | s + 1 =>
    let x_curr := autonomousTrajectory sys θ_fn x₀ ζ s
    sys.blendedA (ζ s) (θ_fn x_curr) *ᵥ x_curr

/-- Expected squared Euclidean state norm $\mathbb{E}_{x_0, \zeta_0}\{x_s^T x_s\}$ at step $s$
along a state trajectory `traj` under the canonical Markov chain path measure `sys.modeLaw i₀`. -/
noncomputable def expectedStateNormSq {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) (s : ℕ) : ℝ :=
  ∫ ζ, (traj x₀ ζ s) ⬝ᵥ (traj x₀ ζ s) ∂(sys.modeLaw i₀)

theorem expectedStateNormSq_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) (s : ℕ) :
    expectedStateNormSq sys traj x₀ i₀ s =
      ∫ ζ, (traj x₀ ζ s) ⬝ᵥ (traj x₀ ζ s) ∂(sys.modeLaw i₀) :=
  rfl

theorem expectedStateNormSq_nonneg {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) (s : ℕ) :
    0 ≤ expectedStateNormSq sys traj x₀ i₀ s := by
  refine integral_nonneg fun ζ => ?_
  simp only [dotProduct]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- Mean-square stability (Definition 1, eq. (10)): a closed-loop or autonomous FMJS trajectory
`traj` is mean-square stable on the initial region family `Sigma_init` if for every initial mode
$\zeta_0 \in \mathcal{I}_N$ and every initial state $x_0 \in \Sigma_{\mathrm{init}, \zeta_0}$,
the expected squared norm sequence $\mathbb{E}_{x_0, \zeta_0}\{x_s^T x_s\}$ under the canonical
Markov chain path measure `sys.modeLaw i₀` is summable:
$\mathbb{E}_{x_0, \zeta_0}\{\sum_{s=0}^\infty x_s^T x_s\} < \infty$. -/
def IsMeanSquareStable {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (Sigma_init : Fin N → Set (Fin n_x → ℝ))
    (traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ)) : Prop :=
  ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀, Summable (expectedStateNormSq sys traj x₀ i₀)

@[simp, grind =]
theorem isMeanSquareStable_iff {N t n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {Sigma_init : Fin N → Set (Fin n_x → ℝ)}
    {traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ)} :
    IsMeanSquareStable sys Sigma_init traj ↔
      ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀, Summable (expectedStateNormSq sys traj x₀ i₀) :=
  Iff.rfl

/-- Under mean-square stability, the expected squared Euclidean state norm
$\mathbb{E}_{x_0, \zeta_0}\{x_s^T x_s\}$ converges to zero as $s \to \infty$. -/
theorem tendsto_zero_of_isMeanSquareStable {N t n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {Sigma_init : Fin N → Set (Fin n_x → ℝ)}
    {traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ)}
    (h_mss : IsMeanSquareStable sys Sigma_init traj)
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ Sigma_init i₀) :
    Filter.Tendsto (expectedStateNormSq sys traj x₀ i₀) Filter.atTop (nhds 0) :=
  (h_mss i₀ x₀ hx₀).tendsto_atTop_zero

private theorem measurable_dotProduct_self {n : ℕ} :
    Measurable (fun x : Fin n → ℝ => x ⬝ᵥ x) :=
  Finset.measurable_sum Finset.univ fun k _ =>
    (measurable_pi_apply k).mul (measurable_pi_apply k)

private theorem dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)

/-- Tonelli interchange for squared norms along `sys.modeLaw i₀`: when each step
$\omega \mapsto x_s(\omega)$ is measurable, finiteness of the series of Lebesgue integrals
$\sum_{s=0}^\infty \int^- \|x_s(\omega)\|^2 \, d\mathbb{P}_{i_0}(\omega) < \infty$ is
equivalent to finiteness of the Lebesgue integral of the infinite series
$\int^- \sum_{s=0}^\infty \|x_s(\omega)\|^2 \, d\mathbb{P}_{i_0}(\omega) < \infty$. -/
theorem FMJS.tsum_lintegral_normSq_lt_top_iff {N t n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) (i₀ : Fin N) (x : ℕ → (ℕ → Fin N) → (Fin n_x → ℝ))
    (h_meas : ∀ s : ℕ, Measurable (x s)) :
    (∑' s : ℕ, ∫⁻ ω, ENNReal.ofReal (‖x s ω‖ ^ 2) ∂(sys.modeLaw i₀)) < ⊤ ↔
      (∫⁻ ω, ∑' s : ℕ, ENNReal.ofReal (‖x s ω‖ ^ 2) ∂(sys.modeLaw i₀)) < ⊤ := by
  rw [lintegral_tsum (fun s => ((h_meas s).norm.pow_const 2).ennreal_ofReal.aemeasurable)]

/-- Tonelli characterization of mean-square stability (Definition 1, eq. (10)):
when each trajectory step $\zeta \mapsto \mathrm{traj}(x_0, \zeta, s)$ is measurable and has
integrable squared Euclidean norm under `sys.modeLaw i₀`, `IsMeanSquareStable` is equivalent
to finiteness of the expected infinite sum
$\mathbb{E}_{x_0, \zeta_0}\{\sum_{s=0}^\infty x_s^T x_s\} < \infty$. -/
theorem isMeanSquareStable_iff_lintegral_tsum_lt_top {N t n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {Sigma_init : Fin N → Set (Fin n_x → ℝ)}
    {traj : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ)}
    (h_meas : ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀, ∀ s : ℕ,
      Measurable (fun ζ => traj x₀ ζ s))
    (h_int : ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀, ∀ s : ℕ,
      Integrable (fun ζ => (traj x₀ ζ s) ⬝ᵥ (traj x₀ ζ s)) (sys.modeLaw i₀)) :
    IsMeanSquareStable sys Sigma_init traj ↔
      ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀,
        (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal ((traj x₀ ζ s) ⬝ᵥ (traj x₀ ζ s))
          ∂(sys.modeLaw i₀)) < ⊤ := by
  refine forall₂_congr fun i₀ x₀ => forall_congr' fun hx₀ => ?_
  exact (sys.lintegral_tsum_lt_top_iff_summable_integral i₀
    (fun s ζ => (traj x₀ ζ s) ⬝ᵥ (traj x₀ ζ s))
    (fun s => measurable_dotProduct_self.comp (h_meas i₀ x₀ hx₀ s))
    (h_int i₀ x₀ hx₀)
    (fun s ζ => dotProduct_self_nonneg (traj x₀ ζ s))).symm

/-- Tonelli characterization of mean-square stability (Definition 1, eq. (10)) for any
finite-prefix trajectory family: `IsMeanSquareStable` holds unconditionally if and only if
the expected infinite sum $\mathbb{E}_{x_0, \zeta_0}\{\sum_{s=0}^\infty x_s^T x_s\}$ is
finite for every initial mode $i_0$ and initial state $x_0 \in \Sigma_{\mathrm{init}, i_0}$. -/
theorem isMeanSquareStable_iff_lintegral_tsum_lt_top_of_prefix {N t n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {Sigma_init : Fin N → Set (Fin n_x → ℝ)}
    (traj_pref : (Fin n_x → ℝ) → (s : ℕ) → (Fin (s + 1) → Fin N) → (Fin n_x → ℝ)) :
    IsMeanSquareStable sys Sigma_init
        (fun x₀ ζ s => traj_pref x₀ s (fun k : Fin (s + 1) => ζ k)) ↔
      ∀ i₀ : Fin N, ∀ x₀ ∈ Sigma_init i₀,
        (∫⁻ ζ, ∑' s : ℕ,
          ENNReal.ofReal ((traj_pref x₀ s (fun k : Fin (s + 1) => ζ k)) ⬝ᵥ
            (traj_pref x₀ s (fun k : Fin (s + 1) => ζ k))) ∂(sys.modeLaw i₀)) < ⊤ := by
  refine isMeanSquareStable_iff_lintegral_tsum_lt_top ?_ ?_
  · intro i₀ x₀ _ s
    exact (Measurable.of_discrete (f := traj_pref x₀ s)).comp
      (measurable_pi_iff.2 fun k => measurable_pi_apply k.1)
  · intro i₀ x₀ _ s
    exact sys.integrable_modeLaw_prefix i₀ s
      (fun q => (traj_pref x₀ s q) ⬝ᵥ (traj_pref x₀ s q))

/-- Positive control invariant set (Definition 2): a state subset
$\Sigma_s \subseteq \mathbb{R}^{n_x}$ is positively control invariant for the FMJS under an
admissible mode- and fuzzy-dependent control law `u_law` if every state in $\Sigma_s$ transitions
to a state in $\Sigma_s$ for all modes $\imath \in \mathcal{I}_N$ and all fuzzy membership weights
$\theta$. -/
def IsPositiveControlInvariantSet {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (Sigma_set : Set (Fin n_x → ℝ))
    (u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ)) : Prop :=
  ∀ x ∈ Sigma_set, ∀ i : Fin N, ∀ θ : Fin t → ℝ,
    IsMembershipWeight θ → sys.stepState i θ x (u_law i θ x) ∈ Sigma_set

@[simp, grind =]
theorem isPositiveControlInvariantSet_iff {N t n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {Sigma_set : Set (Fin n_x → ℝ)}
    {u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ)} :
    IsPositiveControlInvariantSet sys Sigma_set u_law ↔
      ∀ x ∈ Sigma_set, ∀ i : Fin N, ∀ θ : Fin t → ℝ,
        IsMembershipWeight θ → sys.stepState i θ x (u_law i θ x) ∈ Sigma_set :=
  Iff.rfl

/-- Multi-step closed-loop state trajectory $x_{s+\ell}$ starting from $x_s$ along a Markov mode
sequence $\zeta$ and fuzzy membership weight sequence $\theta_{\mathrm{seq}}$. -/
def closedLoopTrajectory {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (ζ : ℕ → Fin N) (θ_seq : ℕ → Fin t → ℝ) (x_s : Fin n_x → ℝ) : ℕ → (Fin n_x → ℝ)
  | 0 => x_s
  | ℓ + 1 =>
    let x_curr := closedLoopTrajectory sys u_law ζ θ_seq x_s ℓ
    sys.stepState (ζ ℓ) (θ_seq ℓ) x_curr (u_law (ζ ℓ) (θ_seq ℓ) x_curr)

/-- If $\Sigma_s$ is a positive control invariant set and $x_s \in \Sigma_s$, then all future
states $x_{s+\ell}$ ($\ell \in \mathbb{N}$) remain in $\Sigma_s$. -/
theorem mem_of_isPositiveControlInvariantSet_iterate {N t n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {Sigma_set : Set (Fin n_x → ℝ)}
    {u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (h_inv : IsPositiveControlInvariantSet sys Sigma_set u_law)
    {x_s : Fin n_x → ℝ} (hx_s : x_s ∈ Sigma_set)
    (ζ : ℕ → Fin N) {θ_seq : ℕ → Fin t → ℝ}
    (hθ : ∀ ℓ : ℕ, IsMembershipWeight (θ_seq ℓ)) (ℓ : ℕ) :
    closedLoopTrajectory sys u_law ζ θ_seq x_s ℓ ∈ Sigma_set := by
  induction ℓ with
  | zero => exact hx_s
  | succ ℓ ih => exact h_inv _ ih (ζ ℓ) (θ_seq ℓ) (hθ ℓ)

/-- Multi-step characterization of positive control invariance (Definition 2):
`Sigma_set` is positively control invariant for `sys` under `u_law` if and only if for every
initial state $x_0 \in \Sigma_{\mathrm{set}}$, every mode sequence
$\zeta : \mathbb{N} \to \mathcal{I}_N$, and every admissible fuzzy membership weight sequence
$\theta_{\mathrm{seq}}$, the closed-loop trajectory remains in $\Sigma_{\mathrm{set}}$ at all
steps $k \in \mathbb{N}$. -/
theorem isPositiveControlInvariantSet_iff_forall_iterate {N t n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {Sigma_set : Set (Fin n_x → ℝ)}
    {u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ)} :
    IsPositiveControlInvariantSet sys Sigma_set u_law ↔
      ∀ x₀ ∈ Sigma_set, ∀ (ζ : ℕ → Fin N) (θ_seq : ℕ → Fin t → ℝ),
        (∀ k : ℕ, IsMembershipWeight (θ_seq k)) →
          ∀ k : ℕ, closedLoopTrajectory sys u_law ζ θ_seq x₀ k ∈ Sigma_set := by
  refine ⟨fun h_inv x₀ hx₀ ζ θ_seq hθ k =>
    mem_of_isPositiveControlInvariantSet_iterate h_inv hx₀ ζ hθ k, fun h_iter => ?_⟩
  intro x hx i θ hθ
  exact h_iter x hx (fun _ => i) (fun _ => θ) (fun _ => hθ) 1

/-- Quadratic stage cost $\|x\|_S^2 + \|u\|_R^2$ in optimization problem **OP1**. -/
def stageCost {n_x n_u : ℕ} (S : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : ℝ :=
  quadNormSq S x + quadNormSq R u

theorem stageCost_def {n_x n_u : ℕ} (S : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    stageCost S R x u = quadNormSq S x + quadNormSq R u :=
  rfl

theorem stageCost_nonneg {n_x n_u : ℕ} {S : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    0 ≤ stageCost S R x u :=
  add_nonneg (quadNormSq_nonneg hS x) (quadNormSq_nonneg hR u)

/-- Terminal cost Lyapunov decrease condition in **OP1**:
$\mathbb{E}\{\Delta V_{s+\ell|s}\} \le -\mathbb{E}\{\|x_{s+\ell|s}\|_S^2 + \|u_{s+\ell|s}\|_R^2\}$
for all prediction steps $\ell \in \mathbb{N}$. -/
def SatisfiesLyapunovDecrease (V_exp : ℕ → ℝ) (cost_exp : ℕ → ℝ) : Prop :=
  ∀ ℓ : ℕ, V_exp (ℓ + 1) - V_exp ℓ ≤ -cost_exp ℓ

@[simp, grind =]
theorem satisfiesLyapunovDecrease_iff {V_exp cost_exp : ℕ → ℝ} :
    SatisfiesLyapunovDecrease V_exp cost_exp ↔
      ∀ ℓ : ℕ, V_exp (ℓ + 1) - V_exp ℓ ≤ -cost_exp ℓ :=
  Iff.rfl

/-- Telescoping finite-horizon cost bound from the Lyapunov decrease inequality:
$\sum_{\ell=0}^{M-1} \mathrm{cost}(\ell) \le V(0) - V(M)$. -/
theorem sum_range_le_sub_of_satisfiesLyapunovDecrease {V_exp cost_exp : ℕ → ℝ}
    (h_dec : SatisfiesLyapunovDecrease V_exp cost_exp) (M : ℕ) :
    ∑ ℓ ∈ Finset.range M, cost_exp ℓ ≤ V_exp 0 - V_exp M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM := h_dec M
    linarith

/-- If $V(\ell) \ge 0$ for all $\ell \in \mathbb{N}$, any finite partial sum of the expected stage
costs is bounded above by $V(0)$. -/
theorem sum_range_le_of_satisfiesLyapunovDecrease {V_exp cost_exp : ℕ → ℝ}
    (h_dec : SatisfiesLyapunovDecrease V_exp cost_exp)
    (hV_nonneg : ∀ ℓ : ℕ, 0 ≤ V_exp ℓ) (M : ℕ) :
    ∑ ℓ ∈ Finset.range M, cost_exp ℓ ≤ V_exp 0 := by
  have h1 := sum_range_le_sub_of_satisfiesLyapunovDecrease h_dec M
  have h2 := hV_nonneg M
  linarith

/-- Infinite-horizon cost summability and upper bound $J_s^\infty \le V(0)$ from the terminal cost
Lyapunov decrease condition in **OP1**. -/
theorem summable_and_tsum_le_of_satisfiesLyapunovDecrease {V_exp cost_exp : ℕ → ℝ}
    (h_dec : SatisfiesLyapunovDecrease V_exp cost_exp)
    (hV_nonneg : ∀ ℓ : ℕ, 0 ≤ V_exp ℓ)
    (hcost_nonneg : ∀ ℓ : ℕ, 0 ≤ cost_exp ℓ) :
    Summable cost_exp ∧ ∑' ℓ : ℕ, cost_exp ℓ ≤ V_exp 0 := by
  have h_bound := sum_range_le_of_satisfiesLyapunovDecrease h_dec hV_nonneg
  exact ⟨summable_of_sum_range_le hcost_nonneg h_bound,
    Real.tsum_le_of_sum_range_le hcost_nonneg h_bound⟩

/-- Under `SatisfiesLyapunovDecrease` with nonnegative $V$ and nonnegative stage costs, the
expected Lyapunov sequence is nonincreasing: $V(\ell) \le V(0)$ for all $\ell \in \mathbb{N}$. -/
theorem lyapunov_le_zero_of_satisfiesLyapunovDecrease {V_exp cost_exp : ℕ → ℝ}
    (h_dec : SatisfiesLyapunovDecrease V_exp cost_exp)
    (hcost_nonneg : ∀ ℓ : ℕ, 0 ≤ cost_exp ℓ) (M : ℕ) :
    V_exp M ≤ V_exp 0 := by
  have h1 := sum_range_le_sub_of_satisfiesLyapunovDecrease h_dec M
  have h2 : 0 ≤ ∑ ℓ ∈ Finset.range M, cost_exp ℓ :=
    Finset.sum_nonneg fun ℓ _ => hcost_nonneg ℓ
  linarith

/-! ### 6. Core Section 3.1 & 3.2 Shared Carriers -/

/-- Fuzzy-blended Lyapunov matrix
$P_{\imath\theta} = \sum_{\hbar=1}^t \theta_\hbar P_{\imath, \hbar}$. -/
def blendedP {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  ∑ ħ : Fin t, θ ħ • P i ħ

theorem blendedP_def {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) :
    blendedP P i θ = ∑ ħ : Fin t, θ ħ • P i ħ :=
  rfl

theorem quadNormSq_blendedP {N t n_x : ℕ} (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ) :
    quadNormSq (blendedP P i θ) x = ∑ ħ : Fin t, θ ħ * quadNormSq (P i ħ) x := by
  simp only [blendedP, quadNormSq_sum_matrix, quadNormSq_smul_matrix]

/-- If every rule matrix $P_{\imath, \hbar}$ is positive semidefinite and $\theta$ is a fuzzy
membership weight vector, then $P_{\imath\theta}$ is positive semidefinite. -/
theorem blendedP_posSemidef {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {i : Fin N} {θ : Fin t → ℝ} (hθ : IsMembershipWeight θ)
    (hP : ∀ ħ : Fin t, (P i ħ).PosSemidef) :
    (blendedP P i θ).PosSemidef := by
  have h_herm : (blendedP P i θ).IsHermitian := by
    unfold blendedP
    rw [IsHermitian, conjTranspose_sum]
    congr 1; ext ħ
    rw [conjTranspose_smul, star_trivial, (hP ħ).isHermitian.eq]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x => ?_⟩
  change 0 ≤ quadNormSq (blendedP P i θ) x
  rw [quadNormSq_blendedP]
  exact Finset.sum_nonneg (fun ħ _ => mul_nonneg (hθ.nonneg ħ) (quadNormSq_nonneg (hP ħ) x))

/-- If every rule matrix $P_{\imath, \hbar}$ is positive definite and $\theta$ is a fuzzy
membership weight vector, then $P_{\imath\theta}$ is positive definite. -/
theorem blendedP_posDef {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {i : Fin N} {θ : Fin t → ℝ} (hθ : IsMembershipWeight θ)
    (hP : ∀ ħ : Fin t, (P i ħ).PosDef) :
    (blendedP P i θ).PosDef := by
  have h_herm : (blendedP P i θ).IsHermitian :=
    (blendedP_posSemidef hθ (fun ħ => (hP ħ).posSemidef)).isHermitian
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x hx => ?_⟩
  change 0 < quadNormSq (blendedP P i θ) x
  rw [quadNormSq_blendedP]
  rcases hθ.exists_pos with ⟨ħ₀, hħ₀⟩
  have h_pos₀ : 0 < θ ħ₀ * quadNormSq (P i ħ₀) x :=
    mul_pos hħ₀ (quadNormSq_pos (hP ħ₀) hx)
  exact lt_of_lt_of_le h_pos₀
    (Finset.single_le_sum
      (fun ħ _ => mul_nonneg (hθ.nonneg ħ) (quadNormSq_nonneg (hP ħ).posSemidef x))
      (Finset.mem_univ ħ₀))

/-- Ellipsoidal terminal constraint set
$\Sigma_{x, \imath} = \{x \in \mathbb{R}^{n_x} \mid x^T P_{\imath\theta} x \le \sigma\}$. -/
def terminalConstraintSet {N t n_x : ℕ}
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (σ : ℝ) (i : Fin N) (θ : Fin t → ℝ) : Set (Fin n_x → ℝ) :=
  {x | quadNormSq (blendedP P i θ) x ≤ σ}

@[simp, grind =]
theorem mem_terminalConstraintSet_iff {N t n_x : ℕ}
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {σ : ℝ} {i : Fin N} {θ : Fin t → ℝ} {x : Fin n_x → ℝ} :
    x ∈ terminalConstraintSet P σ i θ ↔ quadNormSq (blendedP P i θ) x ≤ σ :=
  Iff.rfl

theorem zero_mem_terminalConstraintSet {N t n_x : ℕ}
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin N) (θ : Fin t → ℝ) :
    (0 : Fin n_x → ℝ) ∈ terminalConstraintSet P σ i θ := by
  simp [terminalConstraintSet, hσ]

/-- Perturbation-free mode-dependent state feedback control law in the terminal constraint set:
$u^*_{s+\ell|s} = K_{\imath\vartheta} x_{s+\ell|s}$. -/
def terminalControlInput {N v n_x n_u : ℕ}
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) : Fin n_u → ℝ :=
  (∑ υ : Fin v, ϑ υ • K i υ) *ᵥ x

theorem terminalControlInput_def {N v n_x n_u : ℕ}
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) :
    terminalControlInput K i ϑ x = (∑ υ : Fin v, ϑ υ • K i υ) *ᵥ x :=
  rfl

theorem DPOController.controlInput_zero_eta_eq_terminalControlInput {N v n_x n_u : ℕ}
    (ctrl : DPOController N v n_x n_u) (i : Fin N) (ϑ : Fin v → ℝ) (x : Fin n_x → ℝ) :
    ctrl.controlInput i ϑ x 0 = terminalControlInput ctrl.K i ϑ x := by
  simp [DPOController.controlInput, DPOController.blendedK, terminalControlInput]

/-- Rule-pair closed-loop state matrix
$\tilde{\Pi}_{\imath, \hbar\upsilon} =
A_{\imath, \hbar} + B_{\imath, \hbar} K_{\imath, \upsilon}$. -/
def FMJS.tildePi {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  sys.A i ħ + sys.B i ħ * K i υ

theorem FMJS.tildePi_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) :
    sys.tildePi K i ħ υ = sys.A i ħ + sys.B i ħ * K i υ :=
  rfl

export FMJS (tildePi)

/-- Blended closed-loop state matrix in the terminal constraint set:
$\tilde{A}_{\imath\theta\vartheta} =
\sum_{\hbar=1}^t \sum_{\upsilon=1}^v \theta_\hbar \vartheta_\upsilon
(A_{\imath, \hbar} + B_{\imath, \hbar} K_{\imath, \upsilon})$. -/
def FMJS.blendedTildeA {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • sys.tildePi K i ħ υ

theorem FMJS.blendedTildeA_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) :
    sys.blendedTildeA K i θ ϑ =
      ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • sys.tildePi K i ħ υ :=
  rfl

export FMJS (blendedTildeA)

/-- When $\vartheta$ is a fuzzy membership weight vector
($\sum_{\upsilon=1}^v \vartheta_\upsilon = 1$),
$\tilde{A}_{\imath\theta\vartheta} = A_{\imath\theta} + B_{\imath\theta} K_{\imath\vartheta}$. -/
theorem FMJS.blendedTildeA_eq {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hϑ : IsMembershipWeight ϑ) :
    sys.blendedTildeA K i θ ϑ =
      sys.blendedA i θ + sys.blendedB i θ * (∑ υ : Fin v, ϑ υ • K i υ) := by
  simp only [FMJS.blendedTildeA, FMJS.tildePi, smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [FMJS.blendedA]
    congr 1; ext ħ
    rw [← Finset.sum_smul]
    have h_sum : (∑ υ : Fin v, θ ħ * ϑ υ) = θ ħ := by
      rw [← Finset.mul_sum, hϑ.sum_eq_one, mul_one]
    rw [h_sum]
  · ext r c
    calc
      (∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) • (sys.B i ħ * K i υ)) r c
        = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ e : Fin n_u,
            (θ ħ * ϑ υ) * (sys.B i ħ r e * K i υ e c) := by
          simp [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ ħ : Fin t, ∑ e : Fin n_u, ∑ υ : Fin v,
            (θ ħ * sys.B i ħ r e) * (ϑ υ * K i υ e c) := by
          congr 1; ext ħ
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun υ _ => by ring
      _ = ∑ e : Fin n_u, ∑ ħ : Fin t, ∑ υ : Fin v,
            (θ ħ * sys.B i ħ r e) * (ϑ υ * K i υ e c) := by
          rw [Finset.sum_comm]
      _ = (sys.blendedB i θ * ∑ υ : Fin v, ϑ υ • K i υ) r c := by
          simp only [FMJS.blendedB, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1; ext e
          rw [Finset.sum_comm]

/-- Applying the terminal control law $u^*_{s+\ell|s} = K_{\imath\vartheta} x_{s+\ell|s}$ to the
overall FMJS yields the closed-loop transition
$x_{s+\ell+1|s} = \tilde{A}_{\imath\theta\vartheta} x_{s+\ell|s}$. -/
theorem FMJS.stepState_terminalControlInput {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hϑ : IsMembershipWeight ϑ) (x : Fin n_x → ℝ) :
    sys.stepState i θ x (terminalControlInput K i ϑ x) =
      sys.blendedTildeA K i θ ϑ *ᵥ x := by
  rw [sys.blendedTildeA_eq K i hϑ, add_mulVec, ← mulVec_mulVec]
  rfl

/-- Slack-variable matrix combination
$\mathbb{G}_{\imath, \hbar\upsilon} =
G_{\imath, \upsilon}^T + G_{\imath, \upsilon} - W_{\imath, \hbar}$. -/
def matrixG {n_x : ℕ} (G W : Matrix (Fin n_x) (Fin n_x) ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  Gᵀ + G - W

theorem matrixG_def {n_x : ℕ} (G W : Matrix (Fin n_x) (Fin n_x) ℝ) :
    matrixG G W = Gᵀ + G - W :=
  rfl

theorem matrixG_isHermitian {n_x : ℕ} (G : Matrix (Fin n_x) (Fin n_x) ℝ)
    {W : Matrix (Fin n_x) (Fin n_x) ℝ} (hW : W.IsHermitian) :
    (matrixG G W).IsHermitian := by
  rw [IsHermitian, matrixG, conjTranspose_sub, conjTranspose_add, hW.eq,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, add_comm G Gᵀ]

/-- Pre-multiplied closed-loop matrix block
$\Pi_{\imath, \hbar\upsilon} =
A_{\imath, \hbar} G_{\imath, \upsilon} + B_{\imath, \hbar} \tilde{K}_{\imath, \upsilon}$. -/
def FMJS.matrixPi {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  sys.A i ħ * G i υ + sys.B i ħ * K_tilde i υ

theorem FMJS.matrixPi_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v) :
    sys.matrixPi G K_tilde i ħ υ = sys.A i ħ * G i υ + sys.B i ħ * K_tilde i υ :=
  rfl

export FMJS (matrixPi)

/-- Mode-dependent controller gain recovery formula
$K_{\imath, \upsilon} = \tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$. -/
noncomputable def recoveredGain {N v n_x n_u : ℕ}
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (υ : Fin v) : Matrix (Fin n_u) (Fin n_x) ℝ :=
  K_tilde i υ * (G i υ)⁻¹

theorem recoveredGain_def {N v n_x n_u : ℕ}
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (i : Fin N) (υ : Fin v) :
    recoveredGain K_tilde G i υ = K_tilde i υ * (G i υ)⁻¹ :=
  rfl

/-- Right-multiplying $\Pi_{\imath, \hbar\upsilon}$ by $G_{\imath, \upsilon}^{-1}$ recovers the
closed-loop rule matrix $\tilde{\Pi}_{\imath, \hbar\upsilon}$ with gain
$K_{\imath, \upsilon} = \tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$. -/
theorem FMJS.matrixPi_mul_inv_eq_tildePi {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (i : Fin N) (ħ : Fin t) (υ : Fin v)
    (hG : IsUnit (G i υ).det) :
    sys.matrixPi G K_tilde i ħ υ * (G i υ)⁻¹ =
      sys.tildePi (recoveredGain K_tilde G) i ħ υ := by
  simp only [FMJS.matrixPi, FMJS.tildePi, recoveredGain, add_mul,
    mul_nonsing_inv_cancel_right _ _ hG, Matrix.mul_assoc]

end Papers.arxiv_2408_14759
