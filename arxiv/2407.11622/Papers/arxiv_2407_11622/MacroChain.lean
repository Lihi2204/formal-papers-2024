module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongni Zhang and Martina Favero, "Sideward contact tracing in an epidemic model with mixing
groups", arXiv:2407.11622 (v1), https://arxiv.org/abs/2407.11622v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Papers.arxiv_2407_11622.MixingGroup
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Sibling-Group Markov Jump Chain and Expected Absorption Steps

This module formalizes the sibling-group jump Markov chain $\{Y_k\}_{k \in \mathbb{N}}$ and its
expected absorption jump count $m_{i0} = \mathbb{E}[N \mid Y_0 = i]$ from Sections 4 and 5.1 of
`arXiv:2407.11622v1`:

1. **Continuous-time jump rates (`Papers.arxiv_2407_11622.siblingJumpRate`)**: transition rates
$q_{i,j}$ from
   sibling-group size $i \ge 1$ to $j \in \{0, \dots, i - 1\}$ under natural recovery rate $\gamma$,
   diagnosis rate $\delta$, and sideward contact-tracing probability $p \in [0, 1]$, together with
   the total exit rate $\sum_{j=0}^{i-1} q_{i,j} = i(\gamma + \delta)$.
2. **Discrete-time jump Markov kernel (`Papers.arxiv_2407_11622.siblingKernel`)**: transition
kernel $p_{i,j}$ on
   $\mathbb{N}$ absorbing at $0$ and equal on $i \ge 1$ to the convex combination
   $\frac{\gamma}{\gamma + \delta} \delta_{i - 1} + \frac{\delta}{\gamma + \delta}
   \mathrm{Bin}(i - 1, 1 - p)$, matching the explicit transition probabilities $p_{i,j} =
   q_{i,j} / (i(\gamma + \delta))$ and specializing to deterministic unit decrement at $p = 0$.
3. **Absorption hitting steps (`Papers.arxiv_2407_11622.expectedAbsorptionSteps`,
`Papers.arxiv_2407_11622.absorptionTimeLaw`)**:
   almost-sure finiteness of the absorption jump count $N = \inf\{k \in \mathbb{N} : Y_k = 0\}$,
   the linear bound $0 \le m_{i0} \le i$, the boundary value $m_{00} = 0$, the first-step
   recurrence $m_{i0} = 1 + \sum_{j=1}^{i-1} p_{i,j} m_{j0}$ and uniqueness of its solution, exact
   closed forms at $p = 0$ ($m_{i0} = i$) and $p = 1$, monotonicity in $i$, antitonicity in $p$ and
   $\delta$, and the pushed-forward absorption-step law
   `Papers.arxiv_2407_11622.absorptionTimeLaw` with
   $\mathbb{E}[N] = \sum_{i=0}^\infty m_{i0} \mathbb{P}(Y_0 = i)$.

## Main declarations

- `Papers.arxiv_2407_11622.siblingJumpRate`, `Papers.arxiv_2407_11622.sum_siblingJumpRate`:
  continuous-time sibling-group
  transition rates $q_{i,j}$ and exit-rate identity $\sum_{j=0}^{i-1} q_{i,j} = i(\gamma + \delta)$.
- `Papers.arxiv_2407_11622.recoveryJumpWeight`, `Papers.arxiv_2407_11622.siblingKernel`,
  `Papers.arxiv_2407_11622.instIsMarkovKernelSiblingKernel`: discrete-time jump Markov kernel on
  $\mathbb{N}$.
- `Papers.arxiv_2407_11622.siblingKernel_real_singleton_zero`,
  `Papers.arxiv_2407_11622.siblingKernel_real_singleton_pred`,
  `Papers.arxiv_2407_11622.siblingKernel_real_singleton_lt_pred`,
  `Papers.arxiv_2407_11622.siblingKernel_real_singleton_eq_div_jumpRate`,
  `Papers.arxiv_2407_11622.siblingKernel_zero_tracing`: exact transition probabilities $p_{i,j}$
  and $p = 0$
  specialization.
- `Papers.arxiv_2407_11622.expectedAbsorptionSteps`,
  `Papers.arxiv_2407_11622.expectedAbsorptionSteps_zero`,
  `Papers.arxiv_2407_11622.expectedAbsorptionSteps_le`,
  `Papers.arxiv_2407_11622.expectedAbsorptionSteps_recurrence`,
  `Papers.arxiv_2407_11622.eq_expectedAbsorptionSteps_of_recurrence`,
  `Papers.arxiv_2407_11622.expectedAbsorptionSteps_zero_tracing`,
  `Papers.arxiv_2407_11622.expectedAbsorptionSteps_one_tracing`:
  conditional expected absorption steps $m_{i0} = \mathbb{E}_i[N]$.
- `Papers.arxiv_2407_11622.monotone_expectedAbsorptionSteps`,
  `Papers.arxiv_2407_11622.antitone_expectedAbsorptionSteps_tracingProb`,
  `Papers.arxiv_2407_11622.antitoneOn_expectedAbsorptionSteps_diagRate`: monotonicity of $m_{i0}$
  in $i$ and
  antitonicity in $p$ and $\delta$.
- `Papers.arxiv_2407_11622.absorptionTimeLaw`,
  `Papers.arxiv_2407_11622.hasFiniteOffspringMean_absorptionTimeLaw`,
  `Papers.arxiv_2407_11622.offspringMean_absorptionTimeLaw_eq_tsum`: probability law of $N$ and
  series
  representation $\mathbb{E}[N] = \sum_{i=0}^\infty m_{i0} \mathbb{P}(Y_0 = i)$.

## Source correspondence

- `main.tex` (`arXiv:2407.11622v1`):
  - Section `\label{sec:macro_process}`: `Papers.arxiv_2407_11622.siblingJumpRate`,
    `Papers.arxiv_2407_11622.sum_siblingJumpRate` (`\eqref{eq:transition_rate}`).
  - Section `\label{sec:R_macro}`: `Papers.arxiv_2407_11622.siblingKernel`,
    `Papers.arxiv_2407_11622.siblingKernel_real_singleton_pred`,
    `Papers.arxiv_2407_11622.siblingKernel_real_singleton_lt_pred`,
    `Papers.arxiv_2407_11622.siblingKernel_real_singleton_eq_div_jumpRate`
    (`\eqref{eq:transition_prob}`),
    `Papers.arxiv_2407_11622.absorptionTimeLaw` (`\eqref{eq:def_N}`),
    `Papers.arxiv_2407_11622.offspringMean_absorptionTimeLaw_eq_tsum` (`\eqref{eq:N_sum}`),
    `Papers.arxiv_2407_11622.expectedAbsorptionSteps_recurrence` (`\eqref{eq:m_k0}`).
  - Section `\label{sec:R_ind}`: `Papers.arxiv_2407_11622.expectedAbsorptionSteps_zero_tracing`
    ($p = 0$ remark).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2407_11622

/-! ### 1. Continuous-time jump rates and discrete-time sibling-group Markov kernel -/

section SiblingKernel

/-- Continuous-time jump rate $q_{i, j}$ at which a sibling group of size $i$ transitions to size
$j$ under natural recovery rate $\gamma$, diagnosis rate $\delta$, and sideward tracing probability
$p \in [0, 1]$. -/
def siblingJumpRate (γ δ : ℝ) (p : unitInterval) (i j : ℕ) : ℝ :=
  if i = 0 then 0
  else if j = i - 1 then (i : ℝ) * γ + (i : ℝ) * δ * (1 - (p : ℝ)) ^ j
  else if j ≤ i - 2 then
    (i : ℝ) * δ * ((i - 1).choose (i - j - 1) : ℝ) *
      (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (i - j - 1)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2407_11622.siblingJumpRate`. -/
theorem siblingJumpRate_def (γ δ : ℝ) (p : unitInterval) (i j : ℕ) :
    siblingJumpRate γ δ p i j =
      if i = 0 then 0
      else if j = i - 1 then (i : ℝ) * γ + (i : ℝ) * δ * (1 - (p : ℝ)) ^ j
      else if j ≤ i - 2 then
        (i : ℝ) * δ * ((i - 1).choose (i - j - 1) : ℝ) *
          (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (i - j - 1)
      else 0 := rfl

/-- Evaluation of `Papers.arxiv_2407_11622.siblingJumpRate` at $i = 0$. -/
@[simp, grind =]
theorem siblingJumpRate_zero (γ δ : ℝ) (p : unitInterval) (j : ℕ) :
    siblingJumpRate γ δ p 0 j = 0 := by
  simp [siblingJumpRate_def]

/-- Evaluation of `Papers.arxiv_2407_11622.siblingJumpRate` at $j = i - 1$ for $i \ge 1$. -/
theorem siblingJumpRate_pred {i : ℕ} (hi : 1 ≤ i) (γ δ : ℝ) (p : unitInterval) :
    siblingJumpRate γ δ p i (i - 1) =
      (i : ℝ) * γ + (i : ℝ) * δ * (1 - (p : ℝ)) ^ (i - 1) := by
  have hi0 : i ≠ 0 := by omega
  simp [siblingJumpRate_def, hi0]

/-- Evaluation of `Papers.arxiv_2407_11622.siblingJumpRate` for $j \le i - 2$ (equivalently $j + 2
\le i$). -/
theorem siblingJumpRate_lt_pred {i j : ℕ} (hij : j + 2 ≤ i) (γ δ : ℝ) (p : unitInterval) :
    siblingJumpRate γ δ p i j =
      (i : ℝ) * δ * ((i - 1).choose (i - j - 1) : ℝ) *
        (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (i - j - 1) := by
  have hi0 : i ≠ 0 := by omega
  have hne : j ≠ i - 1 := by omega
  have hle : j ≤ i - 2 := by omega
  simp [siblingJumpRate_def, hi0, hne, hle]

/-- Evaluation of `Papers.arxiv_2407_11622.siblingJumpRate` for $i \le j$. -/
theorem siblingJumpRate_of_le {i j : ℕ} (hij : i ≤ j) (γ δ : ℝ) (p : unitInterval) :
    siblingJumpRate γ δ p i j = 0 := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have h1 : j ≠ i - 1 := by omega
    have h2 : ¬ j ≤ i - 2 := by omega
    simp [siblingJumpRate_def, hi0, h1, h2]

/-- Total continuous-time exit rate $\sum_{j=0}^{i-1} q_{i, j} = i(\gamma + \delta)$ out of any
positive sibling-group size $i \ge 1$. -/
theorem sum_siblingJumpRate {i : ℕ} (hi : 1 ≤ i) (γ δ : ℝ) (p : unitInterval) :
    ∑ j ∈ Finset.range i, siblingJumpRate γ δ p i j = (i : ℝ) * (γ + δ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Finset.sum_range_succ]
  have hpred : siblingJumpRate γ δ p (k + 1) k =
      ((k + 1 : ℕ) : ℝ) * γ + ((k + 1 : ℕ) : ℝ) * δ * (1 - (p : ℝ)) ^ k := by
    simpa using siblingJumpRate_pred (by omega : 1 ≤ k + 1) γ δ p
  rw [hpred]
  have hlt : ∑ j ∈ Finset.range k, siblingJumpRate γ δ p (k + 1) j =
      ∑ j ∈ Finset.range k,
        ((k + 1 : ℕ) : ℝ) * δ * (k.choose j : ℝ) *
          (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [siblingJumpRate_lt_pred (by omega)]
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - j - 1 = k - j := by omega
    rw [hsub1, hsub2, Nat.choose_symm hjk.le]
  rw [hlt]
  have hbin : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j) = 1 := by
    have hpow := (add_pow (1 - (p : ℝ)) (p : ℝ) k).symm
    have h1 : (1 - (p : ℝ)) + (p : ℝ) = 1 := by ring
    rw [h1, one_pow] at hpow
    simpa [nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hpow
  have hsplit : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j) =
      (∑ j ∈ Finset.range k, (k.choose j : ℝ) * (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j)) +
        (1 - (p : ℝ)) ^ k := by
    rw [Finset.sum_range_succ]
    simp
  have hsum_bin : ∑ j ∈ Finset.range k,
      ((k + 1 : ℕ) : ℝ) * δ * (k.choose j : ℝ) *
        (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j) =
      ((k + 1 : ℕ) : ℝ) * δ * (1 - (1 - (p : ℝ)) ^ k) := by
    have hfac : (∑ j ∈ Finset.range k,
        ((k + 1 : ℕ) : ℝ) * δ * (k.choose j : ℝ) *
          (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j)) =
        ((k + 1 : ℕ) : ℝ) * δ * ∑ j ∈ Finset.range k,
          (k.choose j : ℝ) * (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfac]
    congr 1
    linarith
  rw [hsum_bin]
  ring

/-- Unit-interval weight $\frac{\gamma}{\gamma + \delta} \in [0, 1]$ assigned to a unit decrement
from natural recovery at each jump of the sibling-group chain. -/
def recoveryJumpWeight (γ δ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (γ / (γ + δ))), le_max_left 0 _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional unfolding of `Papers.arxiv_2407_11622.recoveryJumpWeight`. -/
theorem recoveryJumpWeight_def (γ δ : ℝ) :
    (recoveryJumpWeight γ δ : ℝ) = max 0 (min 1 (γ / (γ + δ))) := rfl

/-- Exact real value $\frac{\gamma}{\gamma + \delta}$ of
`Papers.arxiv_2407_11622.recoveryJumpWeight` when $\gamma \ge 0$, $\delta \ge 0$, and $\gamma
+ \delta > 0$. -/
@[simp, grind =]
theorem coe_recoveryJumpWeight {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ) :
    (recoveryJumpWeight γ δ : ℝ) = γ / (γ + δ) := by
  have hnonneg : 0 ≤ γ / (γ + δ) := div_nonneg hγ hγδ.le
  have hle : γ / (γ + δ) ≤ 1 := by
    rw [div_le_one hγδ]
    linarith
  rw [recoveryJumpWeight_def, min_eq_right hle, max_eq_right hnonneg]

/-- Complement weight $1 - \frac{\gamma}{\gamma + \delta} = \frac{\delta}{\gamma + \delta}$ when
$\gamma \ge 0$, $\delta \ge 0$, and $\gamma + \delta > 0$. -/
theorem one_sub_coe_recoveryJumpWeight {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ) :
    1 - (recoveryJumpWeight γ δ : ℝ) = δ / (γ + δ) := by
  rw [coe_recoveryJumpWeight hγ hδ hγδ]
  field_simp [hγδ.ne']
  ring

/-- Discrete-time jump Markov kernel on $\mathbb{N}$ of the sibling-group size chain
$\{Y_k\}_{k \in \mathbb{N}}$, absorbing at $0$ and mapping $k + 1$ to the mixture
$\frac{\gamma}{\gamma + \delta} \delta_k + \frac{\delta}{\gamma + \delta}
\mathrm{Bin}(k, 1 - p)$. -/
def siblingKernel (γ δ : ℝ) (p : unitInterval) : Kernel ℕ ℕ where
  toFun
    | 0 => Measure.dirac 0
    | k + 1 =>
      ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) • Measure.dirac k +
        ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) •
          ProbabilityTheory.binomial k (unitInterval.symm p)
  measurable' := measurable_of_countable _

/-- Evaluation of `Papers.arxiv_2407_11622.siblingKernel` at the absorbing state $0$. -/
@[simp, grind =]
theorem siblingKernel_zero (γ δ : ℝ) (p : unitInterval) :
    siblingKernel γ δ p 0 = Measure.dirac 0 := rfl

/-- Evaluation of `Papers.arxiv_2407_11622.siblingKernel` at a positive state $k + 1$. -/
theorem siblingKernel_succ (γ δ : ℝ) (p : unitInterval) (k : ℕ) :
    siblingKernel γ δ p (k + 1) =
      ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) • Measure.dirac k +
        ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) •
          ProbabilityTheory.binomial k (unitInterval.symm p) := rfl

/-- `Papers.arxiv_2407_11622.siblingKernel` is a Markov kernel on $\mathbb{N}$ for all parameters
$\gamma, \delta \in \mathbb{R}$ and $p \in [0, 1]$. -/
instance instIsMarkovKernelSiblingKernel (γ δ : ℝ) (p : unitInterval) :
    IsMarkovKernel (siblingKernel γ δ p) where
  isProbabilityMeasure i := by
    cases i with
    | zero =>
      rw [siblingKernel_zero]
      infer_instance
    | succ k =>
      refine ⟨?_⟩
      rw [siblingKernel_succ, add_apply, smul_apply, smul_apply,
        measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
      have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
        sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
      rw [← ENNReal.ofReal_add hw0 hw1, add_sub_cancel, ENNReal.ofReal_one]

/-- Every real function on $\mathbb{N}$ is integrable against
`Papers.arxiv_2407_11622.siblingKernel γ δ p i`. -/
theorem integrable_siblingKernel (γ δ : ℝ) (p : unitInterval) (i : ℕ) (f : ℕ → ℝ) :
    Integrable f (siblingKernel γ δ p i) := by
  cases i with
  | zero =>
    rw [siblingKernel_zero]
    exact integrable_dirac (by simp)
  | succ k =>
    rw [siblingKernel_succ]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_binomial f).smul_measure ENNReal.ofReal_ne_top)

/-- Bochner integral against `Papers.arxiv_2407_11622.siblingKernel γ δ p (k + 1)`. -/
theorem integral_siblingKernel_succ (γ δ : ℝ) (p : unitInterval) (k : ℕ) (f : ℕ → ℝ) :
    ∫ j : ℕ, f j ∂siblingKernel γ δ p (k + 1) =
      (recoveryJumpWeight γ δ : ℝ) * f k +
        (1 - (recoveryJumpWeight γ δ : ℝ)) *
          ∫ j : ℕ, f j ∂ProbabilityTheory.binomial k (unitInterval.symm p) := by
  have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
  have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) := sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
  rw [siblingKernel_succ,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_binomial f).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal hw1, smul_eq_mul, smul_eq_mul]

/-- Lebesgue integral against `Papers.arxiv_2407_11622.siblingKernel γ δ p (k + 1)`. -/
theorem lintegral_siblingKernel_succ (γ δ : ℝ) (p : unitInterval) (k : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ j : ℕ, f j ∂siblingKernel γ δ p (k + 1) =
      ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) * f k +
        ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) *
          ∫⁻ j : ℕ, f j ∂ProbabilityTheory.binomial k (unitInterval.symm p) := by
  rw [siblingKernel_succ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul, smul_eq_mul]

/-- Real singleton transition probability $p_{0, j} = \mathbf{1}_{j = 0}$ from the absorbing state
$0$. -/
@[grind =]
theorem siblingKernel_real_singleton_zero (γ δ : ℝ) (p : unitInterval) (j : ℕ) :
    (siblingKernel γ δ p 0).real {j} = if j = 0 then 1 else 0 := by
  rw [siblingKernel_zero]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- Real singleton transition probability
$p_{i, i - 1} = \frac{\gamma + \delta (1 - p)^{i - 1}}{\gamma + \delta}$ for $i \ge 1$. -/
theorem siblingKernel_real_singleton_pred {i : ℕ} (hi : 1 ≤ i) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ) (p : unitInterval) :
    (siblingKernel γ δ p i).real {i - 1} =
      (γ + δ * (1 - (p : ℝ)) ^ (i - 1)) / (γ + δ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hind : (siblingKernel γ δ p (k + 1)).real {k} =
      ∫ j : ℕ, Set.indicator {k} 1 j ∂siblingKernel γ δ p (k + 1) :=
    (integral_indicator_one (measurableSet_singleton k)).symm
  rw [hind, integral_siblingKernel_succ]
  have hbin : ∫ j : ℕ, Set.indicator {k} 1 j ∂ProbabilityTheory.binomial k (unitInterval.symm p) =
      (ProbabilityTheory.binomial k (unitInterval.symm p)).real {k} :=
    integral_indicator_one (measurableSet_singleton k)
  rw [hbin, binomial_real_self, one_sub_coe_recoveryJumpWeight hγ hδ hγδ,
    coe_recoveryJumpWeight hγ hδ hγδ]
  simp only [indicator_singleton, Pi.single_apply, ↓reduceIte, Pi.one_apply, mul_one,
    unitInterval.coe_symm_eq]
  field_simp [hγδ.ne']

/-- Real singleton transition probability
$p_{i, j} = \frac{\delta \binom{i - 1}{i - j - 1} (1 - p)^j p^{i - j - 1}}{\gamma + \delta}$
for $j \le i - 2$. -/
theorem siblingKernel_real_singleton_lt_pred {i j : ℕ} (hij : j + 2 ≤ i) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ) (p : unitInterval) :
    (siblingKernel γ δ p i).real {j} =
      δ * ((i - 1).choose (i - j - 1) : ℝ) * (1 - (p : ℝ)) ^ j * (p : ℝ) ^ (i - j - 1) /
        (γ + δ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hind : (siblingKernel γ δ p (k + 1)).real {j} =
      ∫ m : ℕ, Set.indicator {j} 1 m ∂siblingKernel γ δ p (k + 1) :=
    (integral_indicator_one (measurableSet_singleton j)).symm
  rw [hind, integral_siblingKernel_succ]
  have hbin : ∫ m : ℕ, Set.indicator {j} 1 m ∂ProbabilityTheory.binomial k (unitInterval.symm p) =
      (ProbabilityTheory.binomial k (unitInterval.symm p)).real {j} :=
    integral_indicator_one (measurableSet_singleton j)
  have hkj : k ≠ j := by omega
  have hjk_le : j ≤ k := by omega
  rw [hbin, binomial_real_singleton, one_sub_coe_recoveryJumpWeight hγ hδ hγδ]
  simp only [indicator_singleton, Pi.single_apply, hkj, ↓reduceIte, mul_zero, zero_add]
  have hsub1 : k + 1 - 1 = k := by omega
  have hsub2 : k + 1 - j - 1 = k - j := by omega
  rw [hsub1, hsub2, Nat.choose_symm hjk_le, unitInterval.coe_symm_eq, sub_sub_cancel]
  field_simp [hγδ.ne']

/-- Real singleton transition probability $p_{i, j} = 0$ for $j \ge i \ge 1$. -/
theorem siblingKernel_real_singleton_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (γ δ : ℝ) (p : unitInterval) :
    (siblingKernel γ δ p i).real {j} = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hind : (siblingKernel γ δ p (k + 1)).real {j} =
      ∫ m : ℕ, Set.indicator {j} 1 m ∂siblingKernel γ δ p (k + 1) :=
    (integral_indicator_one (measurableSet_singleton j)).symm
  rw [hind, integral_siblingKernel_succ]
  have hbin : ∫ m : ℕ, Set.indicator {j} 1 m ∂ProbabilityTheory.binomial k (unitInterval.symm p) =
      (ProbabilityTheory.binomial k (unitInterval.symm p)).real {j} :=
    integral_indicator_one (measurableSet_singleton j)
  have hjk : j ≠ k := by omega
  have hlt : k < j := by omega
  rw [hbin, binomial_real_singleton, Nat.choose_eq_zero_of_lt hlt]
  simp [hjk]

/-- Exact bridge $p_{i, j} = \frac{q_{i, j}}{i(\gamma + \delta)}$ relating the discrete-time
transition probabilities `Papers.arxiv_2407_11622.siblingKernel` to the continuous-time rates
`Papers.arxiv_2407_11622.siblingJumpRate` for every $i \ge 1$. -/
theorem siblingKernel_real_singleton_eq_div_jumpRate {i : ℕ} (hi : 1 ≤ i) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ) (p : unitInterval) (j : ℕ) :
    (siblingKernel γ δ p i).real {j} =
      siblingJumpRate γ δ p i j / ((i : ℝ) * (γ + δ)) := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_trichotomy j (i - 1) with hlt | rfl | hgt
  · have hij : j + 2 ≤ i := by omega
    rw [siblingKernel_real_singleton_lt_pred hij hγ hδ hγδ, siblingJumpRate_lt_pred hij]
    field_simp [hi_ne, hγδ.ne']
  · rw [siblingKernel_real_singleton_pred hi hγ hδ hγδ, siblingJumpRate_pred hi]
    field_simp [hi_ne, hγδ.ne']
  · have hij : i ≤ j := by omega
    rw [siblingKernel_real_singleton_of_le hi hij, siblingJumpRate_of_le hij, zero_div]

/-- When sideward contact tracing is absent ($p = 0$), every jump from $i \ge 1$ deterministically
decrements the sibling-group size by $1$ ($p_{i, i - 1} = 1$). -/
@[simp, grind =]
theorem siblingKernel_zero_tracing (γ δ : ℝ) (i : ℕ) :
    siblingKernel γ δ 0 i = Measure.dirac (i - 1) := by
  cases i with
  | zero => simp
  | succ k =>
    rw [siblingKernel_succ]
    have hp1 : unitInterval.symm (0 : unitInterval) = 1 := by ext; simp
    have hbin : ProbabilityTheory.binomial k (unitInterval.symm (0 : unitInterval)) =
        Measure.dirac k := by
      refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
      rw [binomial_real_singleton, hp1]
      by_cases hjk : j = k
      · subst hjk; simp
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hsub : k - j ≠ 0 := by omega
          simp [hjk, zero_pow hsub]
        · simp [hjk, Nat.choose_eq_zero_of_lt hgt]
    rw [hbin, ← add_smul]
    have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
    have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
      sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
    rw [← ENNReal.ofReal_add hw0 hw1, add_sub_cancel, ENNReal.ofReal_one, one_smul,
      Nat.add_sub_cancel]

/-- When sideward contact tracing is certain ($p = 1$), a jump from $k + 1$ transitions to $k$
with probability $\frac{\gamma}{\gamma + \delta}$ and directly to $0$ with probability
$\frac{\delta}{\gamma + \delta}$. -/
@[simp, grind =]
theorem siblingKernel_one_tracing (γ δ : ℝ) (k : ℕ) :
    siblingKernel γ δ 1 (k + 1) =
      ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) • Measure.dirac k +
        ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) • Measure.dirac 0 := by
  rw [siblingKernel_succ]
  have hp0 : unitInterval.symm (1 : unitInterval) = 0 := by ext; simp
  have hbin : ProbabilityTheory.binomial k (unitInterval.symm (1 : unitInterval)) =
      Measure.dirac 0 := by
    refine Measure.ext_of_measureReal_singleton fun j ↦ ?_
    rw [binomial_real_singleton, hp0]
    cases j with
    | zero => simp
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  rw [hbin]

end SiblingKernel

/-! ### 2. Conditional expected absorption steps $m_{i0}$, recurrence, and monotonicity -/

section ExpectedAbsorptionSteps

/-- Conditional expected number of jumps $m_{i0} = \mathbb{E}[N \mid Y_0 = i]$ until the
sibling-group jump chain reaches the absorbing state $0$ starting from size $i \in \mathbb{N}$. -/
def expectedAbsorptionSteps (γ δ : ℝ) (p : unitInterval) (i : ℕ) : ℝ :=
  ((siblingKernel γ δ p).meanSetHittingTime {0} i).toReal

/-- Definitional unfolding of `Papers.arxiv_2407_11622.expectedAbsorptionSteps`. -/
theorem expectedAbsorptionSteps_def (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    expectedAbsorptionSteps γ δ p i =
      ((siblingKernel γ δ p).meanSetHittingTime {0} i).toReal := rfl

/-- Superharmonic linear bound: the extended mean hitting time of $\{0\}$ under
`Papers.arxiv_2407_11622.siblingKernel` started from state $i$ is at most $i$. -/
theorem meanSetHittingTime_siblingKernel_le (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    (siblingKernel γ δ p).meanSetHittingTime {0} i ≤ (i : ℝ≥0∞) := by
  refine (siblingKernel γ δ p).meanSetHittingTime_le_of_superharmonic
    (measurableSet_singleton 0) (measurable_of_countable fun j : ℕ ↦ (j : ℝ≥0∞))
    (fun x hx ↦ ?_) i
  have hx0 : x ≠ 0 := Set.mem_singleton_iff.not.mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
  rw [lintegral_siblingKernel_succ]
  have hcast : (fun j : ℕ ↦ (j : ℝ≥0∞)) = fun j : ℕ ↦ ENNReal.ofReal (j : ℝ) := by
    funext j; simp
  have hbin : ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ProbabilityTheory.binomial k (unitInterval.symm p) ≤
      (k : ℝ≥0∞) := by
    rw [hcast, ← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _)
      (ae_of_all _ fun j ↦ Nat.cast_nonneg j)]
    have hlaw : HasLaw (Nat.cast : ℕ → ℝ)
        ((ProbabilityTheory.binomial k (unitInterval.symm p)).map (Nat.cast : ℕ → ℝ))
        (ProbabilityTheory.binomial k (unitInterval.symm p)) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    have hint_bin : ∫ j : ℕ, (j : ℝ) ∂ProbabilityTheory.binomial k (unitInterval.symm p) =
        ((unitInterval.symm p : unitInterval) : ℝ) * (k : ℝ) :=
      ProbabilityTheory.integral_of_hasLaw_binomial hlaw
    rw [hint_bin]
    have hle : ((unitInterval.symm p : unitInterval) : ℝ) * (k : ℝ) ≤ (k : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg k) (unitInterval.symm p).2.2
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_natCast k)
  have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
  have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) := sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
  calc
    1 + (ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) * (k : ℝ≥0∞) +
        ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) *
          ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ProbabilityTheory.binomial k (unitInterval.symm p))
      ≤ 1 + (ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) * (k : ℝ≥0∞) +
          ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ)) * (k : ℝ≥0∞)) :=
        by gcongr
    _ = 1 + (ENNReal.ofReal (recoveryJumpWeight γ δ : ℝ) +
          ENNReal.ofReal (1 - (recoveryJumpWeight γ δ : ℝ))) * (k : ℝ≥0∞) := by
        rw [← add_mul]
    _ = 1 + (k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add hw0 hw1, add_sub_cancel, ENNReal.ofReal_one, one_mul]
    _ = ((k + 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- The extended mean hitting time of $\{0\}$ under `Papers.arxiv_2407_11622.siblingKernel` is
finite from every starting state $i \in \mathbb{N}$. -/
theorem meanSetHittingTime_siblingKernel_lt_top (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    (siblingKernel γ δ p).meanSetHittingTime {0} i < ⊤ :=
  (meanSetHittingTime_siblingKernel_le γ δ p i).trans_lt (ENNReal.natCast_lt_top (n := i))

/-- Under any initial measure $\nu$ on $\mathbb{N}$, the sibling-group Markov jump chain reaches
the absorbing state $0$ in finitely many steps almost surely. -/
theorem ae_hittingAfter_siblingKernel_ne_top (ν : Measure ℕ) (γ δ : ℝ) (p : unitInterval) :
    ∀ᵐ ω ∂markovChainLaw ν (siblingKernel γ δ p),
      hittingAfter (fun n u ↦ u n) {0} 0 ω ≠ ⊤ := by
  let κ := siblingKernel γ δ p
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun n u ↦ u n) {0} 0
  have hτ : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton 0)).measurable'
  have htoENN : Measurable fun ω : ℕ → ℕ ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ
  have hnull_dirac : ∀ i : ℕ,
      markovChainLaw (Measure.dirac i) κ (τ ⁻¹' {⊤}) = 0 := fun i ↦ by
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) κ, τ ω ≠ ⊤ := by
      have hlt : (∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw (Measure.dirac i) κ) < ⊤ := by
        rw [← κ.meanSetHittingTime_def {0} i]
        exact meanSetHittingTime_siblingKernel_lt_top γ δ p i
      filter_upwards [ae_lt_top htoENN hlt.ne] with ω hω htop
      exact hω.ne (htop ▸ ENat.toENNReal_top)
    rw [ae_iff] at hae
    simpa [Set.preimage] using hae
  rw [ae_iff]
  have hset_eq : {ω : ℕ → ℕ | ¬ τ ω ≠ ⊤} = τ ⁻¹' {⊤} := by
    ext ω; simp
  rw [hset_eq, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hτ (measurableSet_singleton ⊤)) κ.markovChainKernel.measurable.aemeasurable]
  simp_rw [κ.markovChainKernel_apply, hnull_dirac]
  simp

/-- Conditional expected absorption steps $m_{i0}$ are nonnegative. -/
theorem expectedAbsorptionSteps_nonneg (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    0 ≤ expectedAbsorptionSteps γ δ p i :=
  ENNReal.toReal_nonneg

/-- Conditional expected absorption steps satisfy $m_{i0} \le i$ for every $i \in \mathbb{N}$. -/
theorem expectedAbsorptionSteps_le (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    expectedAbsorptionSteps γ δ p i ≤ (i : ℝ) := by
  rw [expectedAbsorptionSteps_def]
  have hle := ENNReal.toReal_mono (ENNReal.natCast_lt_top (n := i)).ne
    (meanSetHittingTime_siblingKernel_le γ δ p i)
  simpa using hle

private lemma ofReal_expectedAbsorptionSteps (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    ENNReal.ofReal (expectedAbsorptionSteps γ δ p i) =
      (siblingKernel γ δ p).meanSetHittingTime {0} i := by
  rw [expectedAbsorptionSteps_def,
    ENNReal.ofReal_toReal (meanSetHittingTime_siblingKernel_lt_top γ δ p i).ne]

/-- Boundary condition $m_{00} = 0$ at the absorbing state $0$. -/
@[simp, grind =]
theorem expectedAbsorptionSteps_zero (γ δ : ℝ) (p : unitInterval) :
    expectedAbsorptionSteps γ δ p 0 = 0 := by
  rw [expectedAbsorptionSteps_def,
    (siblingKernel γ δ p).meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton 0) rfl,
    ENNReal.toReal_zero]

/-- One-step expectation equation $m_{i0} = 1 + \mathbb{E}[m_{J, 0}]$ for $i \ge 1$ under
`Papers.arxiv_2407_11622.siblingKernel γ δ p i`. -/
theorem expectedAbsorptionSteps_eq_one_add_integral (γ δ : ℝ) (p : unitInterval) {i : ℕ}
    (hi : 1 ≤ i) :
    expectedAbsorptionSteps γ δ p i =
      1 + ∫ j : ℕ, expectedAbsorptionSteps γ δ p j ∂siblingKernel γ δ p i := by
  have hx : i ∉ ({0} : Set ℕ) := by simp; omega
  have hpois := (siblingKernel γ δ p).meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton 0) hx
  simp_rw [← ofReal_expectedAbsorptionSteps γ δ p] at hpois
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_siblingKernel γ δ p i _)
    (ae_of_all _ fun j ↦ expectedAbsorptionSteps_nonneg γ δ p j)] at hpois
  have hint_nn : 0 ≤ ∫ j : ℕ, expectedAbsorptionSteps γ δ p j ∂siblingKernel γ δ p i :=
    integral_nonneg fun j ↦ expectedAbsorptionSteps_nonneg γ δ p j
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hint_nn] at hpois
  exact (ENNReal.ofReal_eq_ofReal_iff (expectedAbsorptionSteps_nonneg γ δ p i)
    (add_nonneg zero_le_one hint_nn)).mp hpois

/-- First-step recurrence $m_{i0} = 1 + \sum_{j=1}^{i-1} p_{i, j} m_{j0}$ for every $i \ge 1$. -/
theorem expectedAbsorptionSteps_recurrence (γ δ : ℝ) (p : unitInterval) {i : ℕ} (hi : 1 ≤ i) :
    expectedAbsorptionSteps γ δ p i =
      1 + ∑ j ∈ Finset.Ico 1 i,
        (siblingKernel γ δ p i).real {j} * expectedAbsorptionSteps γ δ p j := by
  rw [expectedAbsorptionSteps_eq_one_add_integral γ δ p hi]
  congr 1
  rw [integral_countable (integrable_siblingKernel γ δ p i _), tsum_eq_sum (s := Finset.range i)]
  · rw [Finset.sum_range_eq_add_Ico _ hi]
    simp only [expectedAbsorptionSteps_zero, smul_eq_mul, mul_zero, zero_add]
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [siblingKernel_real_singleton_of_le hi hj, smul_eq_mul, zero_mul]

/-- Uniqueness of the solution to the first-step recurrence $m_{00} = 0$ and
$m_{i0} = 1 + \sum_{j=1}^{i-1} p_{i, j} m_{j0}$ ($i \ge 1$). -/
theorem eq_expectedAbsorptionSteps_of_recurrence (γ δ : ℝ) (p : unitInterval) {u : ℕ → ℝ}
    (hu0 : u 0 = 0)
    (hrec : ∀ i : ℕ, 1 ≤ i →
      u i = 1 + ∑ j ∈ Finset.Ico 1 i, (siblingKernel γ δ p i).real {j} * u j)
    (i : ℕ) :
    u i = expectedAbsorptionSteps γ δ p i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [hu0]
    | succ k =>
      rw [hrec (k + 1) (by omega), expectedAbsorptionSteps_recurrence γ δ p (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_Ico.mp hj).2]

/-- Explicit closed form $m_{i0} = i$ when sideward contact tracing is absent ($p = 0$). -/
@[simp, grind =]
theorem expectedAbsorptionSteps_zero_tracing (γ δ : ℝ) (i : ℕ) :
    expectedAbsorptionSteps γ δ 0 i = (i : ℝ) := by
  refine (eq_expectedAbsorptionSteps_of_recurrence γ δ 0 (by simp) (fun k hk ↦ ?_) i).symm
  rw [siblingKernel_zero_tracing]
  have hsum : ∑ j ∈ Finset.Ico 1 k, (Measure.dirac (k - 1)).real {j} * (j : ℝ) =
      ((k - 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rw [Finset.sum_eq_single (k - 1)]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [hsum, Nat.cast_sub hk]
  ring

/-- Explicit geometric-series closed form
$m_{i0} = \sum_{k=0}^{i-1} \left(\frac{\gamma}{\gamma + \delta}\right)^k$ when sideward contact
tracing is certain ($p = 1$). -/
theorem expectedAbsorptionSteps_one_tracing {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hγδ : 0 < γ + δ)
    (i : ℕ) :
    expectedAbsorptionSteps γ δ 1 i = ∑ k ∈ Finset.range i, (γ / (γ + δ)) ^ k := by
  refine (eq_expectedAbsorptionSteps_of_recurrence γ δ 1
    (u := fun n : ℕ ↦ ∑ k ∈ Finset.range n, (γ / (γ + δ)) ^ k)
    (Finset.sum_range_zero _) (fun n hn ↦ ?_) i).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [siblingKernel_one_tracing, one_sub_coe_recoveryJumpWeight hγ hδ hγδ,
    coe_recoveryJumpWeight hγ hδ hγδ, Finset.sum_range_succ']
  simp only [pow_zero]
  have hsum : ∑ j ∈ Finset.Ico 1 (m + 1),
      (ENNReal.ofReal (γ / (γ + δ)) • Measure.dirac m +
        ENNReal.ofReal (δ / (γ + δ)) • Measure.dirac 0).real {j} *
        (∑ k ∈ Finset.range j, (γ / (γ + δ)) ^ k) =
      (γ / (γ + δ)) * ∑ k ∈ Finset.range m, (γ / (γ + δ)) ^ k := by
    cases m with
    | zero => simp
    | succ r =>
      have hfin : IsFiniteMeasure (ENNReal.ofReal (γ / (γ + δ)) • Measure.dirac (r + 1)) := by
        refine ⟨?_⟩
        simp [ENNReal.ofReal_lt_top]
      have hfin0 : IsFiniteMeasure (ENNReal.ofReal (δ / (γ + δ)) • Measure.dirac 0) := by
        refine ⟨?_⟩
        simp [ENNReal.ofReal_lt_top]
      have hpt : ∀ j : ℕ,
          (ENNReal.ofReal (γ / (γ + δ)) • Measure.dirac (r + 1) +
            ENNReal.ofReal (δ / (γ + δ)) • Measure.dirac 0).real {j} =
            (if j = r + 1 then γ / (γ + δ) else 0) + (if j = 0 then δ / (γ + δ) else 0) := by
        intro j
        rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (div_nonneg hγ hγδ.le),
          ENNReal.toReal_ofReal (div_nonneg hδ hγδ.le),
          Measure.dirac_apply' _ (measurableSet_singleton j),
          Measure.dirac_apply' _ (measurableSet_singleton j)]
        simp only [Set.indicator_singleton, Pi.single_apply, eq_comm]
        split_ifs <;> simp
      simp_rw [hpt]
      rw [Finset.sum_eq_single (r + 1)]
      · simp
      · intro j hj hjr
        have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
        simp [hjr, hj0]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [hsum, Finset.mul_sum]
  have hpow : ∑ x ∈ Finset.range m, (γ / (γ + δ)) * (γ / (γ + δ)) ^ x =
      ∑ x ∈ Finset.range m, (γ / (γ + δ)) ^ (x + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ']
  rw [hpow]
  ring

private lemma integral_binomial_succ {n : ℕ} (q : unitInterval) (f : ℕ → ℝ) :
    ∫ x : ℕ, f x ∂ProbabilityTheory.binomial (n + 1) q =
      ∫ x : ℕ, ((1 - (q : ℝ)) * f x + (q : ℝ) * f (x + 1)) ∂ProbabilityTheory.binomial n q := by
  have hconv : ProbabilityTheory.binomial (n + 1) q =
      ProbabilityTheory.binomial n q ∗ ProbabilityTheory.binomial 1 q :=
    (TauCeti.Probability.binomial_conv_binomial n 1 q).symm
  have hint_conv :
      Integrable f (ProbabilityTheory.binomial n q ∗ ProbabilityTheory.binomial 1 q) := by
    rw [← hconv]
    exact integrable_binomial f
  rw [hconv, integral_conv hint_conv]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_binomial]
  have hIic : (Finset.Iic 1 : Finset ℕ) = insert 0 {1} := by decide
  rw [hIic, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp

private lemma integral_binomial_mono_prob {n : ℕ} {q₁ q₂ : unitInterval} (hq : q₁ ≤ q₂)
    {f : ℕ → ℝ} (hf : Monotone f) :
    ∫ x : ℕ, f x ∂ProbabilityTheory.binomial n q₁ ≤
      ∫ x : ℕ, f x ∂ProbabilityTheory.binomial n q₂ := by
  induction n generalizing f with
  | zero =>
    simp [ProbabilityTheory.binomial_zero]
  | succ n ih =>
    rw [integral_binomial_succ, integral_binomial_succ]
    have hg_mono : Monotone (fun x : ℕ ↦ (1 - (q₂ : ℝ)) * f x + (q₂ : ℝ) * f (x + 1)) := by
      intro x y hxy
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hf hxy) (sub_nonneg.mpr q₂.2.2))
        (mul_le_mul_of_nonneg_left (hf (Nat.add_le_add_right hxy 1)) q₂.2.1)
    have hpt : ∀ x : ℕ,
        (1 - (q₁ : ℝ)) * f x + (q₁ : ℝ) * f (x + 1) ≤
          (1 - (q₂ : ℝ)) * f x + (q₂ : ℝ) * f (x + 1) := fun x ↦ by
      have hfx : f x ≤ f (x + 1) := hf (Nat.le_succ x)
      have hq' : (q₁ : ℝ) ≤ (q₂ : ℝ) := hq
      nlinarith
    exact (integral_mono (integrable_binomial _) (integrable_binomial _) hpt).trans (ih hg_mono)

private lemma integral_binomial_le_succ {n : ℕ} (q : unitInterval) {f : ℕ → ℝ} (hf : Monotone f) :
    ∫ x : ℕ, f x ∂ProbabilityTheory.binomial n q ≤
      ∫ x : ℕ, f x ∂ProbabilityTheory.binomial (n + 1) q := by
  rw [integral_binomial_succ]
  refine integral_mono (integrable_binomial _) (integrable_binomial _) fun x ↦ ?_
  have hfx : f x ≤ f (x + 1) := hf (Nat.le_succ x)
  nlinarith [q.2.1, q.2.2]

private lemma integral_binomial_le_self {n : ℕ} (q : unitInterval) {f : ℕ → ℝ} (hf : Monotone f) :
    ∫ x : ℕ, f x ∂ProbabilityTheory.binomial n q ≤ f n := by
  induction n generalizing f with
  | zero =>
    simp [ProbabilityTheory.binomial_zero]
  | succ n ih =>
    rw [integral_binomial_succ]
    have hg_mono : Monotone (fun x : ℕ ↦ (1 - (q : ℝ)) * f x + (q : ℝ) * f (x + 1)) := by
      intro x y hxy
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hf hxy) (sub_nonneg.mpr q.2.2))
        (mul_le_mul_of_nonneg_left (hf (Nat.add_le_add_right hxy 1)) q.2.1)
    have h1 := ih hg_mono
    have hfn : f n ≤ f (n + 1) := hf (Nat.le_succ n)
    nlinarith [q.2.1, q.2.2]

private lemma expectedAbsorptionSteps_le_succ (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    expectedAbsorptionSteps γ δ p i ≤ expectedAbsorptionSteps γ δ p (i + 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [expectedAbsorptionSteps_zero,
        expectedAbsorptionSteps_eq_one_add_integral γ δ p (by omega)]
      have hint_nn : 0 ≤ ∫ j : ℕ, expectedAbsorptionSteps γ δ p j ∂siblingKernel γ δ p 1 :=
        integral_nonneg fun j ↦ expectedAbsorptionSteps_nonneg γ δ p j
      linarith
    | succ k =>
      let g : ℕ → ℝ := fun j ↦ expectedAbsorptionSteps γ δ p (min j (k + 1))
      have hg_mono : Monotone g := by
        intro a b hab
        have hmin : min a (k + 1) ≤ min b (k + 1) := min_le_min hab le_rfl
        have hle_b : min b (k + 1) ≤ k + 1 := min_le_right b (k + 1)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmin
        change expectedAbsorptionSteps γ δ p (min a (k + 1)) ≤
          expectedAbsorptionSteps γ δ p (min b (k + 1))
        rw [hd] at hle_b ⊢
        clear hab hd hmin
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc]
          exact (ihd (by omega)).trans (ih (min a (k + 1) + d) (by omega))
      have hg_eq1 : ∫ j : ℕ, expectedAbsorptionSteps γ δ p j ∂siblingKernel γ δ p (k + 1) =
          ∫ j : ℕ, g j ∂siblingKernel γ δ p (k + 1) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        congr 1
        · simp [g]
        · congr 1
          rw [integral_binomial, integral_binomial]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k + 1 := (Finset.mem_Iic.mp hj).trans (Nat.le_succ k)
          simp [g, Nat.min_eq_left hjk]
      have hg_eq2 : ∫ j : ℕ, expectedAbsorptionSteps γ δ p j ∂siblingKernel γ δ p (k + 2) =
          ∫ j : ℕ, g j ∂siblingKernel γ δ p (k + 2) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        congr 1
        · simp [g]
        · congr 1
          rw [integral_binomial, integral_binomial]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k + 1 := Finset.mem_Iic.mp hj
          simp [g, Nat.min_eq_left hjk]
      rw [expectedAbsorptionSteps_eq_one_add_integral γ δ p (by omega : 1 ≤ k + 1),
        expectedAbsorptionSteps_eq_one_add_integral γ δ p (by omega : 1 ≤ k + 2),
        hg_eq1, hg_eq2, integral_siblingKernel_succ, integral_siblingKernel_succ]
      have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
      have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
        sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
      have hgk : g k ≤ g (k + 1) := hg_mono (Nat.le_succ k)
      have hbin : ∫ j : ℕ, g j ∂ProbabilityTheory.binomial k (unitInterval.symm p) ≤
          ∫ j : ℕ, g j ∂ProbabilityTheory.binomial (k + 1) (unitInterval.symm p) :=
        integral_binomial_le_succ (unitInterval.symm p) hg_mono
      linarith [mul_le_mul_of_nonneg_left hgk hw0, mul_le_mul_of_nonneg_left hbin hw1]

/-- Monotonicity of $m_{i0}$ in the initial sibling-group size $i$: larger sibling groups take at
least as many expected jumps to reach absorption ($i_1 \le i_2 \implies m_{i_1, 0} \le
m_{i_2, 0}$). -/
theorem monotone_expectedAbsorptionSteps (γ δ : ℝ) (p : unitInterval) :
    Monotone (expectedAbsorptionSteps γ δ p) :=
  monotone_nat_of_le_succ (expectedAbsorptionSteps_le_succ γ δ p)

/-- Antitonicity of $m_{i0}$ in the contact-tracing probability $p \in [0, 1]$: higher tracing
probability reduces the expected number of jumps to absorption
($p_1 \le p_2 \implies m_{i0}(p_2) \le m_{i0}(p_1)$). -/
theorem antitone_expectedAbsorptionSteps_tracingProb (γ δ : ℝ) (i : ℕ) :
    Antitone (fun p : unitInterval ↦ expectedAbsorptionSteps γ δ p i) := by
  intro p₁ p₂ hp
  dsimp only
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ k =>
      rw [expectedAbsorptionSteps_eq_one_add_integral γ δ p₂ (by omega : 1 ≤ k + 1),
        expectedAbsorptionSteps_eq_one_add_integral γ δ p₁ (by omega : 1 ≤ k + 1)]
      have hstep1 : ∫ j : ℕ, expectedAbsorptionSteps γ δ p₂ j ∂siblingKernel γ δ p₂ (k + 1) ≤
          ∫ j : ℕ, expectedAbsorptionSteps γ δ p₁ j ∂siblingKernel γ δ p₂ (k + 1) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        have hw0 : 0 ≤ (recoveryJumpWeight γ δ : ℝ) := (recoveryJumpWeight γ δ).2.1
        have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
          sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
        have hk_le : expectedAbsorptionSteps γ δ p₂ k ≤ expectedAbsorptionSteps γ δ p₁ k :=
          ih k (Nat.lt_succ_self k)
        have hbin_le : ∫ j : ℕ, expectedAbsorptionSteps γ δ p₂ j
              ∂ProbabilityTheory.binomial k (unitInterval.symm p₂) ≤
            ∫ j : ℕ, expectedAbsorptionSteps γ δ p₁ j
              ∂ProbabilityTheory.binomial k (unitInterval.symm p₂) := by
          rw [integral_binomial, integral_binomial]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Finset.mem_Iic.mp hj
          exact mul_le_mul_of_nonneg_left (ih j (Nat.lt_succ_of_le hjk)) binomial_nonneg
        linarith [mul_le_mul_of_nonneg_left hk_le hw0, mul_le_mul_of_nonneg_left hbin_le hw1]
      have hstep2 : ∫ j : ℕ, expectedAbsorptionSteps γ δ p₁ j ∂siblingKernel γ δ p₂ (k + 1) ≤
          ∫ j : ℕ, expectedAbsorptionSteps γ δ p₁ j ∂siblingKernel γ δ p₁ (k + 1) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ : ℝ) :=
          sub_nonneg.mpr (recoveryJumpWeight γ δ).2.2
        have hq : unitInterval.symm p₂ ≤ unitInterval.symm p₁ :=
          Subtype.mk_le_mk.mpr (sub_le_sub_left (Subtype.coe_le_coe.mpr hp) 1)
        have hbin_mono :=
          integral_binomial_mono_prob (n := k) hq (monotone_expectedAbsorptionSteps γ δ p₁)
        linarith [mul_le_mul_of_nonneg_left hbin_mono hw1]
      linarith

/-- Antitonicity of $m_{i0}$ in the diagnosis rate $\delta \ge 0$ when $\gamma > 0$: faster
diagnosis reduces the expected number of jumps to absorption
($0 \le \delta_1 \le \delta_2 \implies m_{i0}(\delta_2) \le m_{i0}(\delta_1)$). -/
theorem antitoneOn_expectedAbsorptionSteps_diagRate {γ : ℝ} (hγ : 0 < γ) (p : unitInterval)
    (i : ℕ) :
    AntitoneOn (fun δ : ℝ ↦ expectedAbsorptionSteps γ δ p i) (Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hδ
  dsimp only
  have hδ₁' : 0 ≤ δ₁ := hδ₁
  have hδ₂' : 0 ≤ δ₂ := hδ₂
  have hγδ₁ : 0 < γ + δ₁ := by linarith
  have hγδ₂ : 0 < γ + δ₂ := by linarith
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ k =>
      rw [expectedAbsorptionSteps_eq_one_add_integral γ δ₂ p (by omega : 1 ≤ k + 1),
        expectedAbsorptionSteps_eq_one_add_integral γ δ₁ p (by omega : 1 ≤ k + 1)]
      have hstep1 : ∫ j : ℕ, expectedAbsorptionSteps γ δ₂ p j ∂siblingKernel γ δ₂ p (k + 1) ≤
          ∫ j : ℕ, expectedAbsorptionSteps γ δ₁ p j ∂siblingKernel γ δ₂ p (k + 1) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        have hw0 : 0 ≤ (recoveryJumpWeight γ δ₂ : ℝ) := (recoveryJumpWeight γ δ₂).2.1
        have hw1 : 0 ≤ 1 - (recoveryJumpWeight γ δ₂ : ℝ) :=
          sub_nonneg.mpr (recoveryJumpWeight γ δ₂).2.2
        have hk_le : expectedAbsorptionSteps γ δ₂ p k ≤ expectedAbsorptionSteps γ δ₁ p k :=
          ih k (Nat.lt_succ_self k)
        have hbin_le : ∫ j : ℕ, expectedAbsorptionSteps γ δ₂ p j
              ∂ProbabilityTheory.binomial k (unitInterval.symm p) ≤
            ∫ j : ℕ, expectedAbsorptionSteps γ δ₁ p j
              ∂ProbabilityTheory.binomial k (unitInterval.symm p) := by
          rw [integral_binomial, integral_binomial]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Finset.mem_Iic.mp hj
          exact mul_le_mul_of_nonneg_left (ih j (Nat.lt_succ_of_le hjk)) binomial_nonneg
        linarith [mul_le_mul_of_nonneg_left hk_le hw0, mul_le_mul_of_nonneg_left hbin_le hw1]
      have hstep2 : ∫ j : ℕ, expectedAbsorptionSteps γ δ₁ p j ∂siblingKernel γ δ₂ p (k + 1) ≤
          ∫ j : ℕ, expectedAbsorptionSteps γ δ₁ p j ∂siblingKernel γ δ₁ p (k + 1) := by
        rw [integral_siblingKernel_succ, integral_siblingKernel_succ]
        have hw_le : (recoveryJumpWeight γ δ₂ : ℝ) ≤ (recoveryJumpWeight γ δ₁ : ℝ) := by
          rw [coe_recoveryJumpWeight hγ.le hδ₂' hγδ₂, coe_recoveryJumpWeight hγ.le hδ₁' hγδ₁]
          exact div_le_div_of_nonneg_left hγ.le hγδ₁ (by linarith)
        have hbin_le :
            ∫ j : ℕ, expectedAbsorptionSteps γ δ₁ p j
                ∂ProbabilityTheory.binomial k (unitInterval.symm p) ≤
              expectedAbsorptionSteps γ δ₁ p k :=
          integral_binomial_le_self (unitInterval.symm p) (monotone_expectedAbsorptionSteps γ δ₁ p)
        nlinarith
      linarith

end ExpectedAbsorptionSteps

/-! ### 3. Absorption-time probability law $N$ and expectation series -/

section AbsorptionTimeLaw

/-- Probability distribution on $\mathbb{N}$ of the number of jumps
$N = \inf\{k \in \mathbb{N} : Y_k = 0\}$ required for the sibling-group Markov chain started with
initial distribution $\nu$ to reach the absorbing state $0$. -/
def absorptionTimeLaw (ν : Measure ℕ) (γ δ : ℝ) (p : unitInterval) : Measure ℕ :=
  (markovChainLaw ν (siblingKernel γ δ p)).map
    (fun ω ↦ (hittingAfter (fun n u ↦ u n) {0} 0 ω).untopD 0)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.absorptionTimeLaw`. -/
theorem absorptionTimeLaw_def (ν : Measure ℕ) (γ δ : ℝ) (p : unitInterval) :
    absorptionTimeLaw ν γ δ p =
      (markovChainLaw ν (siblingKernel γ δ p)).map
        (fun ω ↦ (hittingAfter (fun n u ↦ u n) {0} 0 ω).untopD 0) := rfl

private lemma measurable_untopD_hittingAfter :
    Measurable fun ω : ℕ → ℕ ↦ (hittingAfter (fun n u ↦ u n) {0} 0 ω).untopD 0 :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ t.untopD 0)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (measurableSet_singleton 0)).measurable'

/-- `Papers.arxiv_2407_11622.absorptionTimeLaw ν γ δ p` is a probability measure whenever `ν` is a
probability
measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureAbsorptionTimeLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (γ δ : ℝ) (p : unitInterval) :
    IsProbabilityMeasure (absorptionTimeLaw ν γ δ p) := by
  refine ⟨?_⟩
  rw [absorptionTimeLaw_def, Measure.map_apply measurable_untopD_hittingAfter MeasurableSet.univ]
  simp

/-- Extended first moment $\int_{\mathbb{N}} k \,\mathrm{d}\mathcal{L}(N)(k)$ of
`Papers.arxiv_2407_11622.absorptionTimeLaw` expressed as $\int_{\mathbb{N}} \mathbb{E}_i[N]
\,\mathrm{d}\nu(i)$. -/
theorem lintegral_natCast_absorptionTimeLaw (ν : Measure ℕ) (γ δ : ℝ) (p : unitInterval) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂absorptionTimeLaw ν γ δ p =
      ∫⁻ i : ℕ, ENNReal.ofReal (expectedAbsorptionSteps γ δ p i) ∂ν := by
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun n u ↦ u n) {0} 0
  rw [absorptionTimeLaw_def,
    lintegral_map (measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0∞)) measurable_untopD_hittingAfter]
  have hae : ∀ᵐ ω ∂markovChainLaw ν (siblingKernel γ δ p),
      ((WithTop.untopD (0 : ℕ) (τ ω) : ℕ) : ℝ≥0∞) = ENat.toENNReal (τ ω) := by
    filter_upwards [ae_hittingAfter_siblingKernel_ne_top ν γ δ p] with ω hω
    cases h : τ ω with
    | top => exact absurd h hω
    | coe k => rfl
  rw [lintegral_congr_ae hae,
    (siblingKernel γ δ p).lintegral_hittingAfter_markovChainLaw_eq ν (measurableSet_singleton 0)]
  refine lintegral_congr fun i ↦ ?_
  exact (ofReal_expectedAbsorptionSteps γ δ p i).symm

/-- When $\nu$ has finite offspring mean (`ProbabilityTheory.HasFiniteOffspringMean ν`), the
absorption jump count `Papers.arxiv_2407_11622.absorptionTimeLaw ν γ δ p` also has finite
offspring mean. -/
instance hasFiniteOffspringMean_absorptionTimeLaw (ν : Measure ℕ) [hν : HasFiniteOffspringMean ν]
    (γ δ : ℝ) (p : unitInterval) :
    HasFiniteOffspringMean (absorptionTimeLaw ν γ δ p) where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun k : ℕ ↦ ‖(k : ℝ)‖ₑ) = fun k : ℕ ↦ (k : ℝ≥0∞) := by
      funext k
      simp
    rw [hnorm, lintegral_natCast_absorptionTimeLaw]
    have hle : ∀ i : ℕ, ENNReal.ofReal (expectedAbsorptionSteps γ δ p i) ≤ (i : ℝ≥0∞) :=
      fun i ↦ (ENNReal.ofReal_le_ofReal (expectedAbsorptionSteps_le γ δ p i)).trans_eq
        (ENNReal.ofReal_natCast i)
    have hcast : (fun i : ℕ ↦ (i : ℝ≥0∞)) = fun i : ℕ ↦ ENNReal.ofReal (i : ℝ) := by
      funext i; simp
    refine (lintegral_mono hle).trans_lt ?_
    rw [hcast, ← ofReal_integral_eq_lintegral_ofReal hν.integrable_natCast
      (ae_of_all _ fun i ↦ Nat.cast_nonneg i)]
    exact ENNReal.ofReal_lt_top

/-- Expectation $\mathbb{E}[N] = \int_{\mathbb{N}} m_{i0} \,\mathrm{d}\nu(i)$ of
`Papers.arxiv_2407_11622.absorptionTimeLaw ν γ δ p` for any finite-mean initial law $\nu$. -/
theorem offspringMean_absorptionTimeLaw_eq_integral (ν : Measure ℕ) [hν : HasFiniteOffspringMean ν]
    (γ δ : ℝ) (p : unitInterval) :
    ProbabilityTheory.offspringMean (absorptionTimeLaw ν γ δ p) =
      ∫ i : ℕ, expectedAbsorptionSteps γ δ p i ∂ν := by
  have hint_m : Integrable (expectedAbsorptionSteps γ δ p) ν := by
    refine hν.integrable_natCast.mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_of_nonneg (expectedAbsorptionSteps_nonneg γ δ p i)]
    exact expectedAbsorptionSteps_le γ δ p i
  have hint_N := (hasFiniteOffspringMean_absorptionTimeLaw ν γ δ p).integrable_natCast
  have hcast : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
    funext k; simp
  have hofReal : ENNReal.ofReal (ProbabilityTheory.offspringMean (absorptionTimeLaw ν γ δ p)) =
      ENNReal.ofReal (∫ i : ℕ, expectedAbsorptionSteps γ δ p i ∂ν) := by
    rw [ProbabilityTheory.offspringMean_def,
      ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ fun k ↦ Nat.cast_nonneg k),
      ← hcast, lintegral_natCast_absorptionTimeLaw,
      ofReal_integral_eq_lintegral_ofReal hint_m
        (ae_of_all _ fun i ↦ expectedAbsorptionSteps_nonneg γ δ p i)]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (ProbabilityTheory.offspringMean_nonneg _)
    (integral_nonneg fun i ↦ expectedAbsorptionSteps_nonneg γ δ p i)).mp hofReal

/-- Conditional expectation $\mathbb{E}_i[N] = m_{i0}$ under a deterministic initial sibling-group
size $\delta_i$. -/
@[simp, grind =]
theorem offspringMean_absorptionTimeLaw_dirac (γ δ : ℝ) (p : unitInterval) (i : ℕ) :
    ProbabilityTheory.offspringMean (absorptionTimeLaw (Measure.dirac i) γ δ p) =
      expectedAbsorptionSteps γ δ p i := by
  rw [offspringMean_absorptionTimeLaw_eq_integral, integral_dirac]

/-- Series representation $\mathbb{E}[N] = \sum_{i=0}^\infty m_{i0} \,\mathbb{P}(Y_0 = i)$ of the
expected absorption jump count. -/
theorem offspringMean_absorptionTimeLaw_eq_tsum (ν : Measure ℕ) [hν : HasFiniteOffspringMean ν]
    (γ δ : ℝ) (p : unitInterval) :
    ProbabilityTheory.offspringMean (absorptionTimeLaw ν γ δ p) =
      ∑' i : ℕ, expectedAbsorptionSteps γ δ p i * ν.real {i} := by
  have hint_m : Integrable (expectedAbsorptionSteps γ δ p) ν := by
    refine hν.integrable_natCast.mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun i ↦ ?_)
    rw [Real.norm_of_nonneg (expectedAbsorptionSteps_nonneg γ δ p i)]
    exact expectedAbsorptionSteps_le γ δ p i
  rw [offspringMean_absorptionTimeLaw_eq_integral, integral_countable hint_m]
  refine tsum_congr fun i ↦ ?_
  rw [smul_eq_mul, mul_comm]

end AbsorptionTimeLaw

end Papers.arxiv_2407_11622
