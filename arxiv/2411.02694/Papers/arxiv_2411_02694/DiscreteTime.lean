module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v1),
   https://arxiv.org/abs/2411.02694v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.ContinuousTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Discrete-Time Point Processes with Event Time Uncertainty

Formalization of the discrete-time models for point processes with event time uncertainty
(Sections 3.2 and 3.3 of Cheng, Gong, and Xie, `arXiv:2411.02694v1`):

1. **Discrete time grid and grid-aligned uncertainty windows**: uniform partition of `(0, T]` into
   `N` subintervals of step size `h = T / N`, together with non-overlapping grid-aligned event
   windows `Δ_k = ⋃_{j = t_k^l}^{t_k^r} I_j` and their embedding `toUncertainEventWindows` into
   `UncertainEventWindows`.
2. **Discrete-time average intensity, quantized kernel matrix, and log-likelihood**: reduction of
   `contTimeLogLikelihood` to discrete average intensities `Λ_j` and representation of `Λ_j[K]`
   from `contTimeKernelIntensity` via the quantized influence kernel matrix `K_{i,j}`.
3. **Unit-time uncertainty and Bernoulli process equivalence**: specialization to single-interval
   uncertainty windows `Δ_k = I_{j(k)}`, binary event indicators `y_j ∈ {0, 1}`, and exact
   equivalence of the point-process intensity and log-likelihood with an autoregressive Bernoulli
   process.
4. **Constructive Bernoulli process law and conditional expectation GLM**: finite-horizon
   constructive trajectory probability mass function and measure for causal nonnegative intensity
   processes, natural history filtration `σ(y_0, ..., y_{t-1})`, strict monotonicity of `glmLink`,
   and the generalized linear model identity `𝔼[y_t | y_0, ..., y_{t-1}] = 1 - exp(-h * Λ_t)`.
5. **Prediction on future intervals**: discrete-time survival and future-interval event
   probabilities and their exact agreement with `survivalFromHazard` and `windowEventProb`.
6. **Non-vacuity witness**: explicit instantiation on a concrete time grid (`N = 3`, `T = 3`,
   `h = 1`, `μ = 0.2`) with a nonzero influence kernel.

## Main declarations

- **Time grid & windows**: `TimeGrid`, `TimeGrid.step`, `TimeGrid.step_pos`, `TimeGrid.point`,
  `TimeGrid.point_zero`, `TimeGrid.point_N`, `GridAlignedWindows`,
  `GridAlignedWindows.toUncertainEventWindows`.
- **Discrete likelihood & kernel quantization**: `discreteAvgIntensity`,
  `discreteArbitraryLogLikelihood`, `contLogLikelihood_eq_discreteArbitrary`,
  `contTimeLogLikelihood_toUncertainEventWindows_eq`, `quantizedKernelMatrix`,
  `discreteAvgIntensity_kernel_eq`, `discreteAvgIntensity_contTimeKernelIntensity_eq`.
- **Unit-time uncertainty & Bernoulli equivalence**: `UnitTimeEvents`, `unitTimeIntensity`,
  `unitTimeLogLikelihood`, `yOfEvents`, `boolToReal`, `bernoulliIntensity`,
  `bernoulliLogLikelihood`, `bernoulliIntensity_yOfEvents_eq`,
  `bernoulliLogLikelihood_yOfEvents_eq`.
- **Bernoulli process law & conditional expectation**: `stepWeight`, `trajWeight`,
  `sum_trajWeight_eq_one`, `bernoulliProcessPMF`, `bernoulliProcessMeasure`, `historyFiltration`,
  `glmLink`, `strictMono_glmLink`, `condExp_timeOnlyBernoulli_eq_link`,
  `condExp_timeOnlyBernoulli_kernel_eq`.
- **Future-interval prediction**: `futureSurvivalProb`, `futureIntervalPredProb`,
  `futureSurvivalProb_eq_exp_integral`, `futureSurvivalProb_eq_survivalFromHazard`,
  `futureIntervalPredProb_eq_exp_sub_exp`, `futureIntervalPredProb_eq_windowEventProb`.
- **Witness**: `exists_discreteTimeBernoulli_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex` (Sections 3.2–3.3 and Appendix A):
- `\label{assump:grid}`: `TimeGrid`, `GridAlignedWindows`,
  `GridAlignedWindows.toUncertainEventWindows`.
- `\label{lemma:Lambdaj-Kij-lemma}`: `quantizedKernelMatrix`, `discreteAvgIntensity_kernel_eq`,
  `discreteAvgIntensity_contTimeKernelIntensity_eq`,
  `contTimeLogLikelihood_toUncertainEventWindows_eq`.
- `\label{assump:A3}`: `UnitTimeEvents`, `unitTimeIntensity`, `unitTimeLogLikelihood`,
  `bernoulliIntensity_yOfEvents_eq`, `bernoulliLogLikelihood_yOfEvents_eq`.
- `\label{lemma:time-only-bernoulli-glm}`: `bernoulliProcessPMF`, `bernoulliProcessMeasure`,
  `historyFiltration`, `glmLink`, `strictMono_glmLink`, `condExp_timeOnlyBernoulli_eq_link`,
  `condExp_timeOnlyBernoulli_kernel_eq`.
- Future-interval prediction: `futureSurvivalProb`, `futureIntervalPredProb`,
  `futureSurvivalProb_eq_exp_integral`, `futureSurvivalProb_eq_survivalFromHazard`,
  `futureIntervalPredProb_eq_exp_sub_exp`, `futureIntervalPredProb_eq_windowEventProb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02694

open MeasureTheory Filter
open scoped Topology

/-! ### 1. Discrete Time Grid and Grid-Aligned Windows -/

section TimeGridSection

/-- Uniform partition of the time horizon `(0, T]` into `N` subintervals of equal length. -/
@[ext]
structure TimeGrid where
  /-- Number of discrete grid subintervals. -/
  N : ℕ
  /-- Positivity of the number of subintervals. -/
  hN : 0 < N
  /-- Total time horizon length. -/
  T : ℝ
  /-- Positivity of the time horizon length. -/
  hT : 0 < T

namespace TimeGrid

/-- Grid step size `h = T / N`. -/
noncomputable def step (g : TimeGrid) : ℝ := g.T / g.N

/-- The grid step size is strictly positive. -/
lemma step_pos (g : TimeGrid) : 0 < g.step := by
  unfold step
  exact div_pos g.hT (Nat.cast_pos.mpr g.hN)

/-- The grid step size is nonzero. -/
lemma step_ne_zero (g : TimeGrid) : g.step ≠ 0 :=
  g.step_pos.ne'

/-- Left/right endpoint `j * h` of the grid at index `j`. -/
noncomputable def point (g : TimeGrid) (j : ℕ) : ℝ := (j : ℝ) * g.step

/-- The initial grid point at index `0` equals `0`. -/
@[simp]
lemma point_zero (g : TimeGrid) : g.point 0 = 0 := by
  simp [point]

/-- The terminal grid point at index `N` equals `T`. -/
@[simp]
lemma point_N (g : TimeGrid) : g.point g.N = g.T := by
  unfold point step
  have hN0 : (g.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.hN.ne'
  exact mul_div_cancel₀ g.T hN0

/-- Grid points are monotone in the grid index. -/
lemma point_mono (g : TimeGrid) {i j : ℕ} (hij : i ≤ j) : g.point i ≤ g.point j := by
  unfold point
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.step_pos.le

/-- Grid points are strictly monotone in the grid index. -/
lemma point_strictMono (g : TimeGrid) : StrictMono g.point := by
  intro i j hij
  unfold point
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) g.step_pos

/-- Distance between two grid points `point j - point i` for `i ≤ j`. -/
lemma point_sub (g : TimeGrid) {i j : ℕ} (hij : i ≤ j) :
    g.point j - g.point i = ((j - i : ℕ) : ℝ) * g.step := by
  unfold point
  rw [Nat.cast_sub hij, sub_mul]

/-- Length of a single grid subinterval `[point j, point (j + 1)]`. -/
@[simp]
lemma point_succ_sub (g : TimeGrid) (j : ℕ) :
    g.point (j + 1) - g.point j = g.step := by
  rw [g.point_sub (Nat.le_succ j)]
  simp

end TimeGrid

/-- Sequence of `n` non-overlapping event uncertainty windows aligned to a grid of size `N`. -/
@[ext]
structure GridAlignedWindows (n N : ℕ) where
  /-- Starting grid interval index of each event window. -/
  leftIdx : Fin n → Fin N
  /-- Ending grid interval index of each event window. -/
  rightIdx : Fin n → Fin N
  /-- Each window has left endpoint at most its right endpoint. -/
  left_le_right : ∀ k, leftIdx k ≤ rightIdx k
  /-- Consecutive windows do not overlap: `rightIdx k < leftIdx (k + 1)`. -/
  nonoverlapping : ∀ k : ℕ, ∀ hk : k + 1 < n,
    rightIdx ⟨k, Nat.lt_of_succ_lt hk⟩ < leftIdx ⟨k + 1, hk⟩

namespace GridAlignedWindows

/-- Earlier windows strictly precede later windows: `rightIdx k₁ < leftIdx k₂` for `k₁ < k₂`. -/
lemma rightIdx_lt_leftIdx {n N : ℕ} (w : GridAlignedWindows n N) {k₁ k₂ : Fin n}
    (hk : k₁ < k₂) : w.rightIdx k₁ < w.leftIdx k₂ := by
  obtain ⟨i₁, hi₁⟩ := k₁
  obtain ⟨i₂, hi₂⟩ := k₂
  change i₁ < i₂ at hk
  induction i₂ with
  | zero => exact absurd hk (Nat.not_lt_zero i₁)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hm | rfl
    · have h1 := ih (Nat.lt_of_succ_lt hi₂) hm
      have h2 := w.left_le_right ⟨m, Nat.lt_of_succ_lt hi₂⟩
      have h3 := w.nonoverlapping m hi₂
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
    · exact w.nonoverlapping i₁ hi₂

/-- Window left endpoints are strictly monotone in the event index. -/
lemma strictMono_leftIdx {n N : ℕ} (w : GridAlignedWindows n N) : StrictMono w.leftIdx := by
  intro k₁ k₂ hk
  exact lt_of_le_of_lt (w.left_le_right k₁) (w.rightIdx_lt_leftIdx hk)

/-- Window right endpoints are strictly monotone in the event index. -/
lemma strictMono_rightIdx {n N : ℕ} (w : GridAlignedWindows n N) : StrictMono w.rightIdx := by
  intro k₁ k₂ hk
  exact lt_of_lt_of_le (w.rightIdx_lt_leftIdx hk) (w.left_le_right k₂)

/-- Distinct windows occupy disjoint sets of grid intervals. -/
lemma disjoint_Icc {n N : ℕ} (w : GridAlignedWindows n N) {k₁ k₂ : Fin n} (hk : k₁ ≠ k₂) :
    Disjoint (Finset.Icc (w.leftIdx k₁) (w.rightIdx k₁))
      (Finset.Icc (w.leftIdx k₂) (w.rightIdx k₂)) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_Icc] at hj₁ hj₂
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact absurd (lt_of_le_of_lt hj₁.2 (lt_of_lt_of_le (w.rightIdx_lt_leftIdx hlt) hj₂.1))
      (lt_irrefl j)
  · exact absurd (lt_of_le_of_lt hj₂.2 (lt_of_lt_of_le (w.rightIdx_lt_leftIdx hgt) hj₁.1))
      (lt_irrefl j)

/-- Embed grid-aligned windows on `g : TimeGrid` into continuous-time `UncertainEventWindows n g.T`
via `Δ_k = (g.point (leftIdx k), g.point (rightIdx k + 1)]`. -/
noncomputable def toUncertainEventWindows {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) : UncertainEventWindows n g.T where
  left k := g.point (w.leftIdx k).1
  right k := g.point ((w.rightIdx k).1 + 1)
  left_lt_right k := g.point_strictMono (Nat.lt_succ_of_le (w.left_le_right k))
  first_nonneg h := by
    rw [← g.point_zero]
    exact g.point_mono (Nat.zero_le _)
  nonoverlapping k hk := by
    have hlt : (w.rightIdx ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (w.leftIdx ⟨k + 1, hk⟩).1 :=
      w.nonoverlapping k hk
    exact g.point_mono hlt
  last_le h := by
    rw [← g.point_N]
    exact g.point_mono (w.rightIdx ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩).2

@[simp]
lemma toUncertainEventWindows_left {n : ℕ} (g : TimeGrid) (w : GridAlignedWindows n g.N)
    (k : Fin n) : (w.toUncertainEventWindows g).left k = g.point (w.leftIdx k).1 := rfl

@[simp]
lemma toUncertainEventWindows_right {n : ℕ} (g : TimeGrid) (w : GridAlignedWindows n g.N)
    (k : Fin n) : (w.toUncertainEventWindows g).right k = g.point ((w.rightIdx k).1 + 1) := rfl

end GridAlignedWindows

end TimeGridSection

/-! ### 2. Discrete-Time Average Intensity, Kernel Matrix, and Log-Likelihood -/

section DiscreteLikelihoodAndKernel

/-- Discrete-time average intensity `Λ_j = (1 / h) ∫_{I_j} λ(s) ds` over grid interval `j`. -/
noncomputable def discreteAvgIntensity (g : TimeGrid) (lam : ℝ → ℝ) (j : Fin g.N) : ℝ :=
  (1 / g.step) * ∫ s in g.point j.1..g.point (j.1 + 1), lam s

/-- Average intensity of a constant function equals that constant. -/
@[simp]
lemma discreteAvgIntensity_const (g : TimeGrid) (μ : ℝ) (j : Fin g.N) :
    discreteAvgIntensity g (fun _ ↦ μ) j = μ := by
  unfold discreteAvgIntensity
  rw [intervalIntegral.integral_const, g.point_succ_sub, smul_eq_mul, ← mul_assoc,
    one_div_mul_cancel g.step_ne_zero, one_mul]

/-- Discrete-time log-likelihood for grid-aligned uncertainty windows. -/
noncomputable def discreteArbitraryLogLikelihood {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (Λ : Fin g.N → ℝ) : ℝ :=
  (∑ k : Fin n, Real.log (Real.exp (g.step *
    ∑ j ∈ Finset.Icc (w.leftIdx k) (w.rightIdx k), Λ j) - 1)) -
    g.step * ∑ j : Fin g.N, Λ j

private lemma intervalIntegrable_gridStep (g : TimeGrid) {lam : ℝ → ℝ}
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T) {m : ℕ} (hm : m < g.N) :
    IntervalIntegrable lam MeasureTheory.volume (g.point m) (g.point (m + 1)) := by
  refine hlam.mono_set ?_
  rw [Set.uIcc_of_le (g.point_mono (Nat.le_succ m)), Set.uIcc_of_le g.hT.le]
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [← g.point_zero]
    exact g.point_mono (Nat.zero_le m)
  · rw [← g.point_N]
    exact g.point_mono hm

private lemma step_mul_sum_Ico_discreteAvgIntensity (g : TimeGrid) {lam : ℝ → ℝ}
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ g.N) :
    g.step * (∑ m ∈ Finset.Ico a b,
      if hm : m < g.N then discreteAvgIntensity g lam ⟨m, hm⟩ else 0) =
      ∫ s in g.point a..g.point b, lam s := by
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.Ico a b,
      g.step * (if hm : m < g.N then discreteAvgIntensity g lam ⟨m, hm⟩ else 0) =
        ∫ s in g.point m..g.point (m + 1), lam s := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hmN : m < g.N := lt_of_lt_of_le hm.2 hb
    simp only [hmN, ↓reduceDIte, discreteAvgIntensity]
    rw [← mul_assoc, mul_one_div_cancel g.step_ne_zero, one_mul]
  rw [Finset.sum_congr rfl hterm]
  exact intervalIntegral.sum_integral_adjacent_intervals_Ico hab
    fun m hm ↦ intervalIntegrable_gridStep g hlam (lt_of_lt_of_le hm.2 hb)

private lemma sum_Icc_fin_eq_sum_Ico {N : ℕ} (f : Fin N → ℝ) (l r : Fin N) :
    ∑ j ∈ Finset.Icc l r, f j =
      ∑ m ∈ Finset.Ico l.1 (r.1 + 1), if hm : m < N then f ⟨m, hm⟩ else 0 := by
  refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_Ico.mpr ⟨hj.1, Nat.lt_succ_of_le hj.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Ico] at hm
    have hmN : m < N := lt_of_lt_of_le hm.2 r.2
    exact ⟨⟨m, hmN⟩, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.1, Nat.lt_succ_iff.mp hm.2⟩), rfl⟩
  · intro j _
    simp only [j.2, ↓reduceDIte]

private lemma sum_univ_fin_eq_sum_Ico {N : ℕ} (f : Fin N → ℝ) :
    ∑ j : Fin N, f j = ∑ m ∈ Finset.Ico 0 N, if hm : m < N then f ⟨m, hm⟩ else 0 := by
  refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le j.1, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Ico] at hm
    exact ⟨⟨m, hm.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro j _
    simp only [j.2, ↓reduceDIte]

/-- Equality between the continuous-time windowed log-likelihood and the discrete-time
log-likelihood evaluated at the grid-averaged intensities `discreteAvgIntensity g lam`. -/
theorem contLogLikelihood_eq_discreteArbitrary {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T) :
    (∑ k : Fin n, Real.log (Real.exp
      (∫ s in g.point (w.leftIdx k).1..g.point ((w.rightIdx k).1 + 1), lam s) - 1)) -
      ∫ s in (0 : ℝ)..g.T, lam s =
    discreteArbitraryLogLikelihood g w (discreteAvgIntensity g lam) := by
  unfold discreteArbitraryLogLikelihood
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro k _
    rw [sum_Icc_fin_eq_sum_Ico, step_mul_sum_Ico_discreteAvgIntensity g hlam
      (Nat.le_succ_of_le (w.left_le_right k)) (w.rightIdx k).2]
  · rw [sum_univ_fin_eq_sum_Ico,
      step_mul_sum_Ico_discreteAvgIntensity g hlam (Nat.zero_le g.N) le_rfl,
      g.point_zero, g.point_N]

/-- Direct bridge from `contTimeLogLikelihood` on `w.toUncertainEventWindows g` to
`discreteArbitraryLogLikelihood` evaluated at `discreteAvgIntensity g lam`. -/
theorem contTimeLogLikelihood_toUncertainEventWindows_eq {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    (hpos : ∀ k : Fin n,
      0 < ∫ s in g.point (w.leftIdx k).1..g.point ((w.rightIdx k).1 + 1), lam s) :
    contTimeLogLikelihood (w.toUncertainEventWindows g) lam =
      discreteArbitraryLogLikelihood g w (discreteAvgIntensity g lam) := by
  rw [contTimeLogLikelihood_eq (w.toUncertainEventWindows g) lam g.hT.le hlam hpos]
  exact contLogLikelihood_eq_discreteArbitrary g w lam hlam

/-- Quantized influence kernel matrix `K_{i,j} = (1 / h^2) ∫_{I_i} ∫_{I_j} k(t', t) dt' dt`. -/
noncomputable def quantizedKernelMatrix (g : TimeGrid) (k : ℝ → ℝ → ℝ)
    (i j : Fin g.N) : ℝ :=
  (1 / g.step ^ 2) *
    ∫ t' in g.point i.1..g.point (i.1 + 1),
      ∫ t in g.point j.1..g.point (j.1 + 1), k t' t

private lemma intervalIntegral_kernelTerm_eq {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (k : ℝ → ℝ → ℝ)
    (hk : ∀ i j : Fin g.N, MeasureTheory.IntegrableOn (Function.uncurry k)
      (Set.Icc (g.point i.1) (g.point (i.1 + 1)) ×ˢ
        Set.Icc (g.point j.1) (g.point (j.1 + 1))))
    (m : Fin n) (j : Fin g.N) :
    IntervalIntegrable
      (fun t ↦ if g.point ((w.rightIdx m).1 + 1) < t then
        (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
          ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
      else 0)
      MeasureTheory.volume (g.point j.1) (g.point (j.1 + 1)) ∧
    (1 / g.step) *
      (∫ t in g.point j.1..g.point (j.1 + 1),
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0) =
      if w.rightIdx m < j then
        (1 / (((w.rightIdx m).1 - (w.leftIdx m).1 + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m), quantizedKernelMatrix g k i j
      else 0 := by
  set a := g.point j.1
  set b := g.point (j.1 + 1)
  have hab : a ≤ b := g.point_mono (Nat.le_succ j.1)
  set l := (w.leftIdx m).1
  set r := (w.rightIdx m).1
  set c := 1 / (g.point (r + 1) - g.point l)
  let term : ℝ → ℝ := fun t ↦ if g.point (r + 1) < t then
    c * ∫ t' in g.point l..g.point (r + 1), k t' t else 0
  by_cases hm : w.rightIdx m < j
  · simp only [hm, ↓reduceIte]
    have hrj : r + 1 ≤ j.1 := hm
    have hpt_le : g.point (r + 1) ≤ a := g.point_mono hrj
    have h_ae_on : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc a b)),
        ∀ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m),
          IntervalIntegrable (fun t' ↦ k t' t) MeasureTheory.volume
            (g.point i.1) (g.point (i.1 + 1)) := by
      rw [Finset.eventually_all]
      intro i _
      have hprod : MeasureTheory.Integrable (Function.uncurry k)
          ((MeasureTheory.volume.restrict (Set.Ioc (g.point i.1) (g.point (i.1 + 1)))).prod
            (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
        rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.IntegrableOn]
        exact (hk i j).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      filter_upwards [hprod.prod_left_ae] with t ht
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (g.point_mono (Nat.le_succ i.1))).mpr ht
    let G : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m),
      ∫ t' in g.point i.1..g.point (i.1 + 1), k t' t
    have hG_int : IntervalIntegrable G MeasureTheory.volume a b := by
      have hfn : G = ∑ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m),
          fun t ↦ ∫ t' in g.point i.1..g.point (i.1 + 1), k t' t := by
        ext t; simp [G]
      rw [hfn]
      refine IntervalIntegrable.sum (Finset.Icc (w.leftIdx m) (w.rightIdx m)) fun i _ ↦ ?_
      have hprod : MeasureTheory.Integrable (Function.uncurry k)
          ((MeasureTheory.volume.restrict (Set.Ioc (g.point i.1) (g.point (i.1 + 1)))).prod
            (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
        rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.IntegrableOn]
        exact (hk i j).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine hprod.integral_prod_right.congr ?_
      filter_upwards with t
      exact (intervalIntegral.integral_of_le (g.point_mono (Nat.le_succ i.1))).symm
    have h_ae_eq : (fun t ↦ c * G t) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] term := by
      rw [Set.uIoc_of_le hab]
      have hmem : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), t ∈ Set.Ioc a b :=
        MeasureTheory.ae_restrict_mem measurableSet_Ioc
      filter_upwards [h_ae_on, hmem] with t ht_int ht_mem
      have hgt : g.point (r + 1) < t := lt_of_le_of_lt hpt_le ht_mem.1
      simp only [term, hgt, ↓reduceIte]
      congr 1
      dsimp only [G]
      rw [sum_Icc_fin_eq_sum_Ico (fun i ↦ ∫ t' in g.point i.1..g.point (i.1 + 1), k t' t)
        (w.leftIdx m) (w.rightIdx m)]
      have hcongr : (∑ p ∈ Finset.Ico l (r + 1),
          if hp : p < g.N then ∫ t' in g.point p..g.point (p + 1), k t' t else 0) =
          ∑ p ∈ Finset.Ico l (r + 1), ∫ t' in g.point p..g.point (p + 1), k t' t := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpN : p < g.N := lt_of_lt_of_le (Finset.mem_Ico.mp hp).2 (w.rightIdx m).2
        simp only [hpN, ↓reduceDIte]
      rw [hcongr]
      exact intervalIntegral.sum_integral_adjacent_intervals_Ico
        (Nat.le_succ_of_le (w.left_le_right m)) fun p hp ↦ by
          have hpN : p < g.N := lt_of_lt_of_le hp.2 (w.rightIdx m).2
          exact ht_int ⟨p, hpN⟩ (Finset.mem_Icc.mpr ⟨hp.1, Nat.lt_succ_iff.mp hp.2⟩)
    have hterm_int : IntervalIntegrable term MeasureTheory.volume a b :=
      (hG_int.const_mul c).congr_ae h_ae_eq
    refine ⟨hterm_int, ?_⟩
    have h_ae_imp : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b → c * G t = term t :=
      (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp h_ae_eq
    rw [← intervalIntegral.integral_congr_ae h_ae_imp, intervalIntegral.integral_const_mul]
    simp only [G]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ ?_]
    · have hswap : ∀ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m),
          (∫ t in a..b, ∫ t' in g.point i.1..g.point (i.1 + 1), k t' t) =
            ∫ t' in g.point i.1..g.point (i.1 + 1), ∫ t in a..b, k t' t := by
        intro i _
        refine (MeasureTheory.intervalIntegral_intervalIntegral_swap ?_).symm
        rw [Set.uIoc_of_le (g.point_mono (Nat.le_succ i.1)), Set.uIoc_of_le hab]
        exact (hk i j).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [Finset.sum_congr rfl hswap]
      have hlen : g.point (r + 1) - g.point l = (((r - l + 1 : ℕ) : ℝ)) * g.step := by
        rw [g.point_sub (Nat.le_succ_of_le (w.left_le_right m))]
        have hsub : r + 1 - l = r - l + 1 := Nat.sub_add_comm (w.left_le_right m)
        rw [hsub]
      simp only [c, hlen, quantizedKernelMatrix, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    · have hprod : MeasureTheory.Integrable (Function.uncurry k)
          ((MeasureTheory.volume.restrict (Set.Ioc (g.point i.1) (g.point (i.1 + 1)))).prod
            (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
        rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.IntegrableOn]
        exact (hk i j).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine hprod.integral_prod_right.congr ?_
      filter_upwards with t
      exact (intervalIntegral.integral_of_le (g.point_mono (Nat.le_succ i.1))).symm
  · simp only [hm, ↓reduceIte]
    have hjr : j.1 + 1 ≤ r + 1 := Nat.succ_le_succ (not_lt.mp hm)
    have hpt_le : b ≤ g.point (r + 1) := g.point_mono hjr
    have heq0_uIcc : Set.EqOn term 0 (Set.uIcc a b) := by
      intro t ht
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at ht
      have hnot : ¬ (g.point (r + 1) < t) := not_lt.mpr (le_trans ht.2 hpt_le)
      simp [term, hnot]
    have heq0_uIoc : Set.EqOn term 0 (Set.uIoc a b) :=
      heq0_uIcc.mono Set.uIoc_subset_uIcc
    have hterm_int : IntervalIntegrable term MeasureTheory.volume a b :=
      (IntervalIntegrable.zero).congr heq0_uIoc.symm
    refine ⟨hterm_int, ?_⟩
    rw [intervalIntegral.integral_congr heq0_uIcc, Pi.zero_def, intervalIntegral.integral_zero,
      mul_zero]

/-- Representation of the discrete average intensity `Λ_j[K]` in terms of the quantized
influence kernel matrix `K_{i,j}` over strictly preceding grid-aligned windows. -/
theorem discreteAvgIntensity_kernel_eq {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (μ : ℝ) (k : ℝ → ℝ → ℝ)
    (hk : ∀ i j : Fin g.N, MeasureTheory.IntegrableOn (Function.uncurry k)
      (Set.Icc (g.point i.1) (g.point (i.1 + 1)) ×ˢ
        Set.Icc (g.point j.1) (g.point (j.1 + 1))))
    (j : Fin g.N) :
    discreteAvgIntensity g
      (fun t ↦ μ + ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0)
      j =
    μ + ∑ m ∈ Finset.univ.filter (fun m ↦ w.rightIdx m < j),
      (1 / (((w.rightIdx m).1 - (w.leftIdx m).1 + 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m), quantizedKernelMatrix g k i j := by
  unfold discreteAvgIntensity
  have hterm_int : ∀ m : Fin n, IntervalIntegrable
      (fun t ↦ if g.point ((w.rightIdx m).1 + 1) < t then
        (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
          ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
      else 0)
      MeasureTheory.volume (g.point j.1) (g.point (j.1 + 1)) :=
    fun m ↦ (intervalIntegral_kernelTerm_eq g w k hk m j).1
  have hsum_int : IntervalIntegrable
      (fun t ↦ ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0)
      MeasureTheory.volume (g.point j.1) (g.point (j.1 + 1)) := by
    have hfn : (fun t ↦ ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0) =
      ∑ m : Fin n, fun t ↦
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0 := by ext t; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun m _ ↦ hterm_int m
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum_int]
  rw [intervalIntegral.integral_const, g.point_succ_sub, smul_eq_mul,
    intervalIntegral.integral_finsetSum fun m _ ↦ hterm_int m]
  rw [mul_add, ← mul_assoc, one_div_mul_cancel g.step_ne_zero, one_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro m _
  exact (intervalIntegral_kernelTerm_eq g w k hk m j).2

/-- Direct bridge from `contTimeKernelIntensity` on `w.toUncertainEventWindows g` to the quantized
kernel matrix representation `Λ_j[K]`. -/
theorem discreteAvgIntensity_contTimeKernelIntensity_eq {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (μ : ℝ) (k : ℝ → ℝ → ℝ)
    (hk : ∀ i j : Fin g.N, MeasureTheory.IntegrableOn (Function.uncurry k)
      (Set.Icc (g.point i.1) (g.point (i.1 + 1)) ×ˢ
        Set.Icc (g.point j.1) (g.point (j.1 + 1))))
    (j : Fin g.N) :
    discreteAvgIntensity g (contTimeKernelIntensity μ k (w.toUncertainEventWindows g)) j =
      μ + ∑ m ∈ Finset.univ.filter (fun m ↦ w.rightIdx m < j),
        (1 / (((w.rightIdx m).1 - (w.leftIdx m).1 + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.Icc (w.leftIdx m) (w.rightIdx m), quantizedKernelMatrix g k i j := by
  have hfun : contTimeKernelIntensity μ k (w.toUncertainEventWindows g) =
      fun t ↦ μ + ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0 := by
    ext t
    simp only [contTimeKernelIntensity_def, UncertainEventWindows.windowLength_def,
      GridAlignedWindows.toUncertainEventWindows_left,
      GridAlignedWindows.toUncertainEventWindows_right]
    rfl
  rw [hfun]
  exact discreteAvgIntensity_kernel_eq g w μ k hk j

/-- Interval integrability on `[0, T]` of the continuous-time kernel-superposition intensity
when `k` is integrable on every grid square. -/
theorem intervalIntegrable_kernelIntensity_of_gridSquares {n : ℕ} (g : TimeGrid)
    (w : GridAlignedWindows n g.N) (μ : ℝ) (k : ℝ → ℝ → ℝ)
    (hk : ∀ i j : Fin g.N, MeasureTheory.IntegrableOn (Function.uncurry k)
      (Set.Icc (g.point i.1) (g.point (i.1 + 1)) ×ˢ
        Set.Icc (g.point j.1) (g.point (j.1 + 1)))) :
    IntervalIntegrable
      (fun t ↦ μ + ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0)
      MeasureTheory.volume 0 g.T := by
  suffices h : IntervalIntegrable
      (fun t ↦ μ + ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0)
      MeasureTheory.volume (g.point 0) (g.point g.N) by
    simpa only [g.point_zero, g.point_N] using h
  refine IntervalIntegrable.trans_iterate fun j hj ↦ ?_
  have hsum : IntervalIntegrable
      (fun t ↦ ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0)
      MeasureTheory.volume (g.point j) (g.point (j + 1)) := by
    have hfn : (fun t ↦ ∑ m : Fin n,
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0) =
      ∑ m : Fin n, fun t ↦
        if g.point ((w.rightIdx m).1 + 1) < t then
          (1 / (g.point ((w.rightIdx m).1 + 1) - g.point (w.leftIdx m).1)) *
            ∫ t' in g.point (w.leftIdx m).1..g.point ((w.rightIdx m).1 + 1), k t' t
        else 0 := by ext t; simp
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun m _ ↦
      (intervalIntegral_kernelTerm_eq g w k hk m ⟨j, hj⟩).1
  exact intervalIntegrable_const.add hsum

end DiscreteLikelihoodAndKernel

/-! ### 3. Unit-Time Uncertainty and Bernoulli Process Equivalence -/

section UnitTimeAndBernoulliEquiv

/-- Event sequence under unit-time uncertainty: each event `k` lies in a single grid interval
`I_{eventIdx k}`, with strictly increasing interval indices `eventIdx 0 < ... < eventIdx (n-1)`. -/
@[ext]
structure UnitTimeEvents (n N : ℕ) where
  /-- Grid interval index containing each event. -/
  eventIdx : Fin n → Fin N
  /-- Strict monotonicity of the event interval indices. -/
  strictMono_eventIdx : StrictMono eventIdx

namespace UnitTimeEvents

/-- Embed unit-time events as degenerate grid-aligned windows with `leftIdx = rightIdx`. -/
def toGridAlignedWindows {n N : ℕ} (e : UnitTimeEvents n N) : GridAlignedWindows n N where
  leftIdx := e.eventIdx
  rightIdx := e.eventIdx
  left_le_right := fun _ ↦ le_rfl
  nonoverlapping := fun k _ ↦
    e.strictMono_eventIdx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))

end UnitTimeEvents

/-- Discrete intensity `Λ_j` under unit-time uncertainty. -/
def unitTimeIntensity {n N : ℕ} (μ : ℝ) (K : Fin N → Fin N → ℝ)
    (e : UnitTimeEvents n N) (j : Fin N) : ℝ :=
  μ + ∑ k ∈ Finset.univ.filter (fun k ↦ e.eventIdx k < j), K (e.eventIdx k) j

/-- Discrete log-likelihood under unit-time uncertainty. -/
noncomputable def unitTimeLogLikelihood {n N : ℕ} (h : ℝ) (e : UnitTimeEvents n N)
    (Λ : Fin N → ℝ) : ℝ :=
  (∑ k : Fin n, Real.log (Real.exp (h * Λ (e.eventIdx k)) - 1)) - h * ∑ j : Fin N, Λ j

/-- Unit-time log-likelihood agrees with `discreteArbitraryLogLikelihood` on singleton windows. -/
lemma unitTimeLogLikelihood_eq_discreteArbitrary {n : ℕ} (g : TimeGrid)
    (e : UnitTimeEvents n g.N) (Λ : Fin g.N → ℝ) :
    unitTimeLogLikelihood g.step e Λ =
      discreteArbitraryLogLikelihood g e.toGridAlignedWindows Λ := by
  simp [unitTimeLogLikelihood, discreteArbitraryLogLikelihood,
    UnitTimeEvents.toGridAlignedWindows]

/-- Binary trajectory indicator `y_j ∈ {false, true}` recording whether interval `j` contains an
event. -/
def yOfEvents {n N : ℕ} (e : UnitTimeEvents n N) (j : Fin N) : Bool :=
  decide (j ∈ Set.range e.eventIdx)

/-- Real-valued indicator `1` for `true` and `0` for `false`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp]
lemma boolToReal_true : boolToReal true = 1 := rfl

@[simp]
lemma boolToReal_false : boolToReal false = 0 := rfl

lemma boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num [boolToReal]

lemma boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num [boolToReal]

/-- Autoregressive Bernoulli process intensity `Λ_j(θ) = μ + ∑_{i < j} y_i K_{i,j}`. -/
def bernoulliIntensity {N : ℕ} (μ : ℝ) (K : Fin N → Fin N → ℝ)
    (y : Fin N → Bool) (j : Fin N) : ℝ :=
  μ + ∑ i : Fin N, if i < j then boolToReal (y i) * K i j else 0

/-- Bernoulli process log-likelihood across the `N` discrete intervals. -/
noncomputable def bernoulliLogLikelihood {N : ℕ} (h : ℝ) (y : Fin N → Bool)
    (Λ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N,
    (-(1 - boolToReal (y j)) * h * Λ j +
      boolToReal (y j) * Real.log (1 - Real.exp (-h * Λ j)))

/-- Exact equivalence between the Bernoulli process intensity evaluated at `yOfEvents e` and
the unit-time event intensity `unitTimeIntensity μ K e`. -/
theorem bernoulliIntensity_yOfEvents_eq {n N : ℕ} (μ : ℝ) (K : Fin N → Fin N → ℝ)
    (e : UnitTimeEvents n N) (j : Fin N) :
    bernoulliIntensity μ K (yOfEvents e) j = unitTimeIntensity μ K e j := by
  unfold bernoulliIntensity unitTimeIntensity yOfEvents
  congr 1
  have hL : (∑ i : Fin N,
      if i < j then boolToReal (decide (i ∈ Set.range e.eventIdx)) * K i j else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < j ∧ i ∈ Set.range e.eventIdx), K i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hij : i < j <;> by_cases hir : i ∈ Set.range e.eventIdx <;>
      simp [hij, hir, boolToReal]
  rw [hL]
  symm
  refine Finset.sum_nbij e.eventIdx ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2, Set.mem_range_self k⟩
  · intro k₁ _ k₂ _ h
    exact e.strictMono_eventIdx.injective h
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    obtain ⟨k, rfl⟩ := hi.2.2
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩), rfl⟩
  · intro k _
    rfl

/-- General log-likelihood equivalence between the Bernoulli formulation at `yOfEvents e` and
the unit-time formulation for any intensity sequence positive at event intervals. -/
theorem bernoulliLogLikelihood_yOfEvents_eq_of_pos {n N : ℕ} (h : ℝ) (hh : 0 < h)
    (e : UnitTimeEvents n N) (Λ : Fin N → ℝ) (hpos : ∀ k, 0 < Λ (e.eventIdx k)) :
    bernoulliLogLikelihood h (yOfEvents e) Λ = unitTimeLogLikelihood h e Λ := by
  unfold bernoulliLogLikelihood unitTimeLogLikelihood yOfEvents
  have hsplit : ∀ j : Fin N,
      (-(1 - boolToReal (decide (j ∈ Set.range e.eventIdx))) * h * Λ j +
        boolToReal (decide (j ∈ Set.range e.eventIdx)) * Real.log (1 - Real.exp (-h * Λ j))) =
      (-h * Λ j) +
        if j ∈ Set.range e.eventIdx then Real.log (Real.exp (h * Λ j) - 1) else 0 := by
    intro j
    by_cases hj : j ∈ Set.range e.eventIdx
    · simp only [hj, decide_true, boolToReal_true, ↓reduceIte, sub_self, neg_zero, zero_mul,
        zero_add, one_mul]
      obtain ⟨k, rfl⟩ := hj
      have hx : 0 < h * Λ (e.eventIdx k) := mul_pos hh (hpos k)
      have hexp : 0 < Real.exp (h * Λ (e.eventIdx k)) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
      have hfac : 1 - Real.exp (-h * Λ (e.eventIdx k)) =
          Real.exp (-h * Λ (e.eventIdx k)) * (Real.exp (h * Λ (e.eventIdx k)) - 1) := by
        rw [mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' hexp.ne', Real.log_exp]
    · simp [hj, boolToReal]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlin : (∑ x : Fin N, -h * Λ x) = -(h * ∑ j : Fin N, Λ j) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hlin, add_comm, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij e.eventIdx ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_range_self k⟩
  · intro k₁ _ k₂ _ h
    exact e.strictMono_eventIdx.injective h
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    obtain ⟨k, rfl⟩ := hj.2
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro k _
    rfl

/-- Exact equivalence between the Bernoulli process log-likelihood and the unit-time event
log-likelihood when the unit-time intensities at event intervals are strictly positive. -/
theorem bernoulliLogLikelihood_yOfEvents_eq {n N : ℕ} (h : ℝ) (hh : 0 < h)
    (μ : ℝ) (K : Fin N → Fin N → ℝ) (e : UnitTimeEvents n N)
    (hpos : ∀ k, 0 < unitTimeIntensity μ K e (e.eventIdx k)) :
    bernoulliLogLikelihood h (yOfEvents e) (unitTimeIntensity μ K e) =
      unitTimeLogLikelihood h e (unitTimeIntensity μ K e) :=
  bernoulliLogLikelihood_yOfEvents_eq_of_pos h hh e (unitTimeIntensity μ K e) hpos

end UnitTimeAndBernoulliEquiv

/-! ### 4. Constructive Bernoulli Process Law and Conditional Expectation GLM -/

section BernoulliProcessLaw

/-- One-step transition weight at time `t` for binary trajectory `y` under causal intensity `Λ`. -/
noncomputable def stepWeight {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (t : Fin M) (y : Fin M → Bool) : ℝ :=
  if y t then 1 - Real.exp (-h * Λ t y) else Real.exp (-h * Λ t y)

/-- Trajectory weight `∏_{t < M} stepWeight h Λ t y` over `Fin M → Bool`. -/
noncomputable def trajWeight {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (y : Fin M → Bool) : ℝ :=
  ∏ t : Fin M, stepWeight h Λ t y

/-- Each one-step transition weight is nonnegative whenever `0 ≤ h` and `0 ≤ Λ t y`. -/
lemma stepWeight_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Λ : (t : Fin M) → (Fin M → Bool) → ℝ} (hΛ : ∀ t y, 0 ≤ Λ t y)
    (t : Fin M) (y : Fin M → Bool) : 0 ≤ stepWeight h Λ t y := by
  unfold stepWeight
  split_ifs
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hΛ t y]))
  · exact (Real.exp_pos _).le

/-- Every trajectory weight is nonnegative whenever `0 ≤ h` and `0 ≤ Λ t y`. -/
lemma trajWeight_nonneg {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {Λ : (t : Fin M) → (Fin M → Bool) → ℝ} (hΛ : ∀ t y, 0 ≤ Λ t y)
    (y : Fin M → Bool) : 0 ≤ trajWeight h Λ y :=
  Finset.prod_nonneg fun t _ ↦ stepWeight_nonneg hh hΛ t y

private def extendFalse (M k : ℕ) (u : Fin k → Bool) : Fin M → Bool :=
  fun j ↦ if hj : j.1 < k then u ⟨j.1, hj⟩ else false

private lemma extendFalse_self (M : ℕ) (u : Fin M → Bool) : extendFalse M M u = u := by
  ext j
  simp only [extendFalse, j.2, ↓reduceDIte]

private lemma extendFalse_snoc_lt {M k : ℕ} (u : Fin k → Bool) (b : Bool)
    {j : Fin M} (hj : j.1 < k) :
    extendFalse M (k + 1) (Fin.snoc u b) j = extendFalse M k u j := by
  have hj1 : j.1 < k + 1 := Nat.lt_succ_of_lt hj
  simp only [extendFalse, hj1, hj, ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b u ⟨j.1, hj⟩

private lemma extendFalse_snoc_self {M k : ℕ} (hk : k < M) (u : Fin k → Bool) (b : Bool) :
    extendFalse M (k + 1) (Fin.snoc u b) ⟨k, hk⟩ = b := by
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  simp only [extendFalse, hk1, ↓reduceDIte]
  exact Fin.snoc_last (α := fun _ ↦ Bool) b u

private noncomputable def prefixWeight {M : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ) (k : ℕ) (y : Fin M → Bool) : ℝ :=
  ∏ j : Fin M, if j.1 < k then stepWeight h Λ j y else 1

private lemma prefixWeight_zero {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (y : Fin M → Bool) : prefixWeight h Λ 0 y = 1 := by
  simp [prefixWeight]

private lemma prefixWeight_self {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (y : Fin M → Bool) : prefixWeight h Λ M y = trajWeight h Λ y := by
  simp [prefixWeight, trajWeight]

private lemma prefixWeight_succ {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    {k : ℕ} (hk : k < M) (y : Fin M → Bool) :
    prefixWeight h Λ (k + 1) y = prefixWeight h Λ k y * stepWeight h Λ ⟨k, hk⟩ y := by
  unfold prefixWeight
  have hsplit : ∀ j : Fin M,
      (if j.1 < k + 1 then stepWeight h Λ j y else 1) =
        (if j.1 < k then stepWeight h Λ j y else 1) *
          (if j = ⟨k, hk⟩ then stepWeight h Λ j y else 1) := by
    intro j
    rcases Nat.lt_trichotomy j.1 k with hlt | heq | hgt
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hlt.ne (congrArg Fin.val h)
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · have hj : j = ⟨k, hk⟩ := Fin.ext heq
      subst hj
      simp
    · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hgt.ne' (congrArg Fin.val h)
      have hn1 : ¬ (j.1 < k + 1) := not_lt.mpr hgt
      have hn2 : ¬ (j.1 < k) := not_lt.mpr hgt.le
      simp [hn1, hn2, hne]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  simp

private lemma prefixWeight_snoc {M : ℕ} (h : ℝ) (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (k : ℕ) (u : Fin k → Bool) (b : Bool) :
    prefixWeight h Λ k (extendFalse M (k + 1) (Fin.snoc u b)) =
      prefixWeight h Λ k (extendFalse M k u) := by
  unfold prefixWeight
  refine Finset.prod_congr rfl ?_
  intro j _
  by_cases hj : j.1 < k
  · simp only [hj, ↓reduceIte]
    unfold stepWeight
    rw [extendFalse_snoc_lt u b hj]
    have hΛ : Λ j (extendFalse M (k + 1) (Fin.snoc u b)) = Λ j (extendFalse M k u) := by
      refine hcausal j _ _ ?_
      intro i hi
      exact extendFalse_snoc_lt u b (lt_trans hi hj)
    rw [hΛ]
  · simp [hj]

private def snocBoolEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last k))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ ↦ Bool) p.2 p.1)
    (Fin.snoc_last (α := fun _ ↦ Bool) p.2 p.1)
  right_inv u := Fin.snoc_init_self u

private lemma sum_prefixWeight_mul_succ {M : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    {k : ℕ} (hk : k < M) (Φ : (Fin M → Bool) → ℝ)
    (hΦ : ∀ y y', (∀ j : Fin M, j.1 < k → y j = y' j) → Φ y = Φ y') :
    ∑ u' : Fin (k + 1) → Bool,
      prefixWeight h Λ (k + 1) (extendFalse M (k + 1) u') * Φ (extendFalse M (k + 1) u') =
    ∑ u : Fin k → Bool,
      prefixWeight h Λ k (extendFalse M k u) * Φ (extendFalse M k u) := by
  rw [← Fintype.sum_equiv (snocBoolEquiv k)
    (fun p ↦ prefixWeight h Λ (k + 1) (extendFalse M (k + 1) (Fin.snoc p.1 p.2)) *
      Φ (extendFalse M (k + 1) (Fin.snoc p.1 p.2)))
    (fun u' ↦ prefixWeight h Λ (k + 1) (extendFalse M (k + 1) u') *
      Φ (extendFalse M (k + 1) u'))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro u _
  have hterm : ∀ b : Bool,
      prefixWeight h Λ (k + 1) (extendFalse M (k + 1) (Fin.snoc u b)) *
        Φ (extendFalse M (k + 1) (Fin.snoc u b)) =
      (prefixWeight h Λ k (extendFalse M k u) * Φ (extendFalse M k u)) *
        (if b then 1 - Real.exp (-h * Λ ⟨k, hk⟩ (extendFalse M k u))
        else Real.exp (-h * Λ ⟨k, hk⟩ (extendFalse M k u))) := by
    intro b
    rw [prefixWeight_succ h Λ hk, prefixWeight_snoc h Λ hcausal k u b]
    have hΦ_eq : Φ (extendFalse M (k + 1) (Fin.snoc u b)) = Φ (extendFalse M k u) :=
      hΦ _ _ fun j hj ↦ extendFalse_snoc_lt u b hj
    have hΛ_eq : Λ ⟨k, hk⟩ (extendFalse M (k + 1) (Fin.snoc u b)) =
        Λ ⟨k, hk⟩ (extendFalse M k u) :=
      hcausal ⟨k, hk⟩ _ _ fun i hi ↦ extendFalse_snoc_lt u b hi
    have hstep : stepWeight h Λ ⟨k, hk⟩ (extendFalse M (k + 1) (Fin.snoc u b)) =
        if b then 1 - Real.exp (-h * Λ ⟨k, hk⟩ (extendFalse M k u))
        else Real.exp (-h * Λ ⟨k, hk⟩ (extendFalse M k u)) := by
      unfold stepWeight
      rw [extendFalse_snoc_self hk u b, hΛ_eq]
    rw [hΦ_eq, hstep]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private lemma sum_prefixWeight_mul_add {M : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (k d : ℕ) (hkd : k + d ≤ M) (Φ : (Fin M → Bool) → ℝ)
    (hΦ : ∀ y y', (∀ j : Fin M, j.1 < k → y j = y' j) → Φ y = Φ y') :
    ∑ u : Fin (k + d) → Bool,
      prefixWeight h Λ (k + d) (extendFalse M (k + d) u) * Φ (extendFalse M (k + d) u) =
    ∑ u : Fin k → Bool,
      prefixWeight h Λ k (extendFalse M k u) * Φ (extendFalse M k u) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : k + d < M := Nat.lt_of_succ_le hkd
    have hstep := sum_prefixWeight_mul_succ h Λ hcausal hlt Φ
      (fun y y' hy ↦ hΦ y y' fun j hj ↦ hy j (Nat.lt_add_right d hj))
    exact hstep.trans (ih hlt.le)

private lemma sum_prefixWeight_mul_eq {M : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    {k : ℕ} (hk : k ≤ M) (Φ : (Fin M → Bool) → ℝ)
    (hΦ : ∀ y y', (∀ j : Fin M, j.1 < k → y j = y' j) → Φ y = Φ y') :
    ∑ y : Fin M → Bool, trajWeight h Λ y * Φ y =
      ∑ u : Fin k → Bool,
        prefixWeight h Λ k (extendFalse M k u) * Φ (extendFalse M k u) := by
  have hM : ∑ y : Fin M → Bool, trajWeight h Λ y * Φ y =
      ∑ u : Fin M → Bool,
        prefixWeight h Λ M (extendFalse M M u) * Φ (extendFalse M M u) := by
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [extendFalse_self, prefixWeight_self]
  rw [hM]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact sum_prefixWeight_mul_add h Λ hcausal k d le_rfl Φ hΦ

/-- Total mass of the constructive Bernoulli process trajectory weights equals `1` for any
causal intensity function. -/
theorem sum_trajWeight_eq_one {M : ℕ} (h : ℝ)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y') :
    ∑ y : Fin M → Bool, trajWeight h Λ y = 1 := by
  have h1 : ∑ y : Fin M → Bool, trajWeight h Λ y * (1 : ℝ) =
      ∑ u : Fin 0 → Bool,
        prefixWeight h Λ 0 (extendFalse M 0 u) * (1 : ℝ) :=
    sum_prefixWeight_mul_eq h Λ hcausal (Nat.zero_le M) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simpa [prefixWeight_zero] using h1

/-- Constructive probability mass function on binary trajectories `Fin M → Bool` induced by a
causal nonnegative intensity process `Λ`. -/
noncomputable def bernoulliProcessPMF {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) : PMF (Fin M → Bool) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (trajWeight h Λ y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ trajWeight_nonneg hh hΛ y),
      sum_trajWeight_eq_one h Λ hcausal, ENNReal.ofReal_one])

@[simp]
lemma bernoulliProcessPMF_apply {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (y : Fin M → Bool) :
    bernoulliProcessPMF h hh Λ hcausal hΛ y = ENNReal.ofReal (trajWeight h Λ y) := by
  simp [bernoulliProcessPMF]

/-- Constructive probability measure on binary trajectories `Fin M → Bool` induced by a causal
nonnegative intensity process `Λ`. -/
noncomputable def bernoulliProcessMeasure {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) : Measure (Fin M → Bool) :=
  (bernoulliProcessPMF h hh Λ hcausal hΛ).toMeasure

/-- The constructive Bernoulli process law is a probability measure. -/
instance isProbabilityMeasure_bernoulliProcessMeasure {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) :
    IsProbabilityMeasure (bernoulliProcessMeasure h hh Λ hcausal hΛ) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Natural history `σ`-algebra `σ(y_0, ..., y_{t-1})` generated by observations strictly before
time `t`. -/
@[instance_reducible]
def historyFiltration (M : ℕ) (t : Fin M) : MeasurableSpace (Fin M → Bool) :=
  MeasurableSpace.comap (fun (y : Fin M → Bool) (i : Fin t.1) ↦ y ⟨i.1, lt_trans i.2 t.2⟩)
    inferInstance

/-- `historyFiltration M t` is a sub-`σ`-algebra of the ambient product `σ`-algebra. -/
lemma historyFiltration_le (M : ℕ) (t : Fin M) :
    historyFiltration M t ≤ (inferInstance : MeasurableSpace (Fin M → Bool)) :=
  (Measurable.of_discrete).comap_le

/-- `historyFiltration M t` equals the supremum of coordinate `σ`-algebras `σ(y_i)` for `i < t`. -/
theorem historyFiltration_eq_iSup (M : ℕ) (t : Fin M) :
    historyFiltration M t =
      ⨆ (i : Fin M) (_ : i < t),
        MeasurableSpace.comap (fun y : Fin M → Bool ↦ y i) inferInstance := by
  refine le_antisymm ?_ ?_
  · unfold historyFiltration
    let m' : MeasurableSpace (Fin M → Bool) :=
      ⨆ (i : Fin M) (_ : i < t),
        MeasurableSpace.comap (fun y : Fin M → Bool ↦ y i) inferInstance
    refine (@Measurable.comap_le _ _ m' inferInstance
      (fun (y : Fin M → Bool) (i : Fin t.1) ↦ y ⟨i.1, lt_trans i.2 t.2⟩) ?_)
    refine (@measurable_pi_iff _ _ _ m' _).mpr fun k ↦ ?_
    have hk : (⟨k.1, lt_trans k.2 t.2⟩ : Fin M) < t := k.2
    exact measurable_iff_comap_le.mpr (le_iSup₂_of_le ⟨k.1, lt_trans k.2 t.2⟩ hk le_rfl)
  · refine iSup₂_le fun i hi ↦ ?_
    have hcomp : (fun y : Fin M → Bool ↦ y i) =
        (fun u : Fin t.1 → Bool ↦ u ⟨i.1, hi⟩) ∘
          (fun (y : Fin M → Bool) (k : Fin t.1) ↦ y ⟨k.1, lt_trans k.2 t.2⟩) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete.comap_le)

/-- Any function of `y : Fin M → Bool` depending only on coordinates `i < t` is strongly
measurable with respect to `historyFiltration M t`. -/
lemma stronglyMeasurable_historyFiltration {M : ℕ} {t : Fin M} {f : (Fin M → Bool) → ℝ}
    (hf : ∀ y y', (∀ i < t, y i = y' i) → f y = f y') :
    StronglyMeasurable[historyFiltration M t] f := by
  let g : (Fin t.1 → Bool) → ℝ := fun u ↦ f (extendFalse M t.1 u)
  have hcomp : f = g ∘ fun (y : Fin M → Bool) (i : Fin t.1) ↦ y ⟨i.1, lt_trans i.2 t.2⟩ := by
    ext y
    refine hf y (extendFalse M t.1 fun i ↦ y ⟨i.1, lt_trans i.2 t.2⟩) ?_
    intro i hi
    simp [extendFalse, hi]
  rw [hcomp]
  exact (Measurable.of_discrete (f := g)).stronglyMeasurable.comp_measurable
    (measurable_iff_comap_le.mpr le_rfl)

/-- Every causal intensity `y ↦ Λ t y` is strongly measurable with respect to
`historyFiltration M t`. -/
theorem stronglyMeasurable_causal_historyFiltration {M : ℕ}
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y') (t : Fin M) :
    StronglyMeasurable[historyFiltration M t] (fun y ↦ Λ t y) :=
  stronglyMeasurable_historyFiltration (hcausal t)

/-- Link function `φ(x) = 1 - exp(-x)` of the discrete-time Bernoulli generalized linear model. -/
noncomputable def glmLink (x : ℝ) : ℝ := 1 - Real.exp (-x)

@[simp]
lemma glmLink_apply (x : ℝ) : glmLink x = 1 - Real.exp (-x) := rfl

/-- The Bernoulli GLM link function `φ(x) = 1 - exp(-x)` is strictly increasing on `ℝ`. -/
theorem strictMono_glmLink : StrictMono glmLink := by
  intro x y hxy
  simp only [glmLink_apply]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]

private lemma setIntegral_bernoulliProcessMeasure {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (s : Set (Fin M → Bool)) (φ : (Fin M → Bool) → ℝ) :
    ∫ y in s, φ y ∂(bernoulliProcessMeasure h hh Λ hcausal hΛ) =
      ∑ y : Fin M → Bool, s.indicator (fun y ↦ trajWeight h Λ y * φ y) y := by
  unfold bernoulliProcessMeasure
  rw [← MeasureTheory.integral_indicator (MeasurableSet.of_discrete)]
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [bernoulliProcessPMF_apply, ENNReal.toReal_ofReal (trajWeight_nonneg hh hΛ y), smul_eq_mul]
  by_cases hy : y ∈ s <;> simp [hy]

/-- Generalized linear model identity for the constructive Bernoulli process: for every time
index `t`, `𝔼[y_t | y_0, ..., y_{t-1}] = 1 - exp(-h * Λ_t)` almost surely. -/
theorem condExp_timeOnlyBernoulli_eq_link {M : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (Λ : (t : Fin M) → (Fin M → Bool) → ℝ)
    (hcausal : ∀ t y y', (∀ i < t, y i = y' i) → Λ t y = Λ t y')
    (hΛ : ∀ t y, 0 ≤ Λ t y) (t : Fin M) :
    MeasureTheory.condExp (historyFiltration M t)
        (bernoulliProcessMeasure h hh Λ hcausal hΛ) (fun y ↦ boolToReal (y t)) =ᵐ[
      bernoulliProcessMeasure h hh Λ hcausal hΛ]
      fun y ↦ glmLink (h * Λ t y) := by
  have hm : historyFiltration M t ≤ (inferInstance : MeasurableSpace (Fin M → Bool)) :=
    historyFiltration_le M t
  have hg_sm : StronglyMeasurable[historyFiltration M t] (fun y ↦ glmLink (h * Λ t y)) := by
    refine stronglyMeasurable_historyFiltration ?_
    intro y y' hy
    rw [hcausal t y y' hy]
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm
    (Integrable.of_finite)
    (fun s _ _ ↦ (Integrable.of_finite).integrableOn)
    (fun s hs _ ↦ ?_)
    hg_sm.aestronglyMeasurable).symm
  rw [setIntegral_bernoulliProcessMeasure, setIntegral_bernoulliProcessMeasure]
  rcases hs with ⟨S, _, rfl⟩
  let pref : (Fin M → Bool) → Fin t.1 → Bool :=
    fun y i ↦ y ⟨i.1, lt_trans i.2 t.2⟩
  have hmem_prefix : ∀ y y', (∀ i < t, y i = y' i) →
      (y ∈ pref ⁻¹' S ↔ y' ∈ pref ⁻¹' S) := by
    intro y y' hy
    have hp : pref y = pref y' := by
      ext i
      exact hy ⟨i.1, lt_trans i.2 t.2⟩ i.2
    simp [Set.mem_preimage, hp]
  let Φ₁ : (Fin M → Bool) → ℝ :=
    fun y ↦ (pref ⁻¹' S).indicator (fun y ↦ boolToReal (y t)) y
  let Φ₂ : (Fin M → Bool) → ℝ :=
    fun y ↦ (pref ⁻¹' S).indicator (fun y ↦ glmLink (h * Λ t y)) y
  have hΦ₁_dep : ∀ y y', (∀ j : Fin M, j.1 < t.1 + 1 → y j = y' j) → Φ₁ y = Φ₁ y' := by
    intro y y' hy
    have hs_eq : y ∈ pref ⁻¹' S ↔ y' ∈ pref ⁻¹' S :=
      hmem_prefix y y' fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)
    have ht_eq : y t = y' t := hy t (Nat.lt_succ_self t.1)
    by_cases hmem : y ∈ pref ⁻¹' S
    · have hmem' : y' ∈ pref ⁻¹' S := hs_eq.mp hmem
      simp [Φ₁, hmem, hmem', ht_eq]
    · have hmem' : y' ∉ pref ⁻¹' S := fun h' ↦ hmem (hs_eq.mpr h')
      simp [Φ₁, hmem, hmem']
  have hΦ₂_dep : ∀ y y', (∀ j : Fin M, j.1 < t.1 + 1 → y j = y' j) → Φ₂ y = Φ₂ y' := by
    intro y y' hy
    have hs_eq : y ∈ pref ⁻¹' S ↔ y' ∈ pref ⁻¹' S :=
      hmem_prefix y y' fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)
    have hΛ_eq : Λ t y = Λ t y' := hcausal t y y' fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)
    by_cases hmem : y ∈ pref ⁻¹' S
    · have hmem' : y' ∈ pref ⁻¹' S := hs_eq.mp hmem
      simp [Φ₂, hmem, hmem', hΛ_eq]
    · have hmem' : y' ∉ pref ⁻¹' S := fun h' ↦ hmem (hs_eq.mpr h')
      simp [Φ₂, hmem, hmem']
  have hrew₁ : (∑ y : Fin M → Bool,
      (pref ⁻¹' S).indicator (fun y ↦ trajWeight h Λ y * boolToReal (y t)) y) =
      ∑ y : Fin M → Bool, trajWeight h Λ y * Φ₁ y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ pref ⁻¹' S <;> simp [Φ₁, hy]
  have hrew₂ : (∑ y : Fin M → Bool,
      (pref ⁻¹' S).indicator (fun y ↦ trajWeight h Λ y * glmLink (h * Λ t y)) y) =
      ∑ y : Fin M → Bool, trajWeight h Λ y * Φ₂ y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ pref ⁻¹' S <;> simp [Φ₂, hy]
  rw [hrew₁, hrew₂, sum_prefixWeight_mul_eq h Λ hcausal t.2 Φ₂ hΦ₂_dep,
    sum_prefixWeight_mul_eq h Λ hcausal t.2 Φ₁ hΦ₁_dep]
  rw [← Fintype.sum_equiv (snocBoolEquiv t.1)
    (fun p ↦ prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) (Fin.snoc p.1 p.2)) *
      Φ₂ (extendFalse M (t.1 + 1) (Fin.snoc p.1 p.2)))
    (fun u' ↦ prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) u') *
      Φ₂ (extendFalse M (t.1 + 1) u'))
    (fun _ ↦ rfl)]
  rw [← Fintype.sum_equiv (snocBoolEquiv t.1)
    (fun p ↦ prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) (Fin.snoc p.1 p.2)) *
      Φ₁ (extendFalse M (t.1 + 1) (Fin.snoc p.1 p.2)))
    (fun u' ↦ prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) u') *
      Φ₁ (extendFalse M (t.1 + 1) u'))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have ht_eta : (⟨t.1, t.2⟩ : Fin M) = t := Fin.ext rfl
  have hpref_true : prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) (Fin.snoc u true)) =
      prefixWeight h Λ t.1 (extendFalse M t.1 u) *
        (1 - Real.exp (-h * Λ t (extendFalse M t.1 u))) := by
    rw [prefixWeight_succ h Λ t.2, prefixWeight_snoc h Λ hcausal t.1 u true]
    unfold stepWeight
    rw [ht_eta]
    change prefixWeight h Λ t.1 (extendFalse M t.1 u) *
        (if extendFalse M (t.1 + 1) (Fin.snoc u true) ⟨t.1, t.2⟩ = true then
          1 - Real.exp (-h * Λ t (extendFalse M (t.1 + 1) (Fin.snoc u true)))
        else Real.exp (-h * Λ t (extendFalse M (t.1 + 1) (Fin.snoc u true)))) = _
    rw [extendFalse_snoc_self t.2 u true]
    have hΛ_eq : Λ t (extendFalse M (t.1 + 1) (Fin.snoc u true)) =
        Λ t (extendFalse M t.1 u) :=
      hcausal t _ _ fun i hi ↦ extendFalse_snoc_lt u true hi
    simp only [↓reduceIte, hΛ_eq]
  have hpref_false : prefixWeight h Λ (t.1 + 1) (extendFalse M (t.1 + 1) (Fin.snoc u false)) =
      prefixWeight h Λ t.1 (extendFalse M t.1 u) *
        Real.exp (-h * Λ t (extendFalse M t.1 u)) := by
    rw [prefixWeight_succ h Λ t.2, prefixWeight_snoc h Λ hcausal t.1 u false]
    unfold stepWeight
    rw [ht_eta]
    change prefixWeight h Λ t.1 (extendFalse M t.1 u) *
        (if extendFalse M (t.1 + 1) (Fin.snoc u false) ⟨t.1, t.2⟩ = true then
          1 - Real.exp (-h * Λ t (extendFalse M (t.1 + 1) (Fin.snoc u false)))
        else Real.exp (-h * Λ t (extendFalse M (t.1 + 1) (Fin.snoc u false)))) = _
    rw [extendFalse_snoc_self t.2 u false]
    have hΛ_eq : Λ t (extendFalse M (t.1 + 1) (Fin.snoc u false)) =
        Λ t (extendFalse M t.1 u) :=
      hcausal t _ _ fun i hi ↦ extendFalse_snoc_lt u false hi
    simp [hΛ_eq]
  have hs_true : (extendFalse M (t.1 + 1) (Fin.snoc u true) ∈ pref ⁻¹' S) ↔
      (extendFalse M t.1 u ∈ pref ⁻¹' S) :=
    hmem_prefix _ _ fun i hi ↦ extendFalse_snoc_lt u true hi
  have hs_false : (extendFalse M (t.1 + 1) (Fin.snoc u false) ∈ pref ⁻¹' S) ↔
      (extendFalse M t.1 u ∈ pref ⁻¹' S) :=
    hmem_prefix _ _ fun i hi ↦ extendFalse_snoc_lt u false hi
  have hΛ_true : Λ t (extendFalse M (t.1 + 1) (Fin.snoc u true)) = Λ t (extendFalse M t.1 u) :=
    hcausal t _ _ fun i hi ↦ extendFalse_snoc_lt u true hi
  have hΛ_false : Λ t (extendFalse M (t.1 + 1) (Fin.snoc u false)) = Λ t (extendFalse M t.1 u) :=
    hcausal t _ _ fun i hi ↦ extendFalse_snoc_lt u false hi
  have hy_true : extendFalse M (t.1 + 1) (Fin.snoc u true) t = true :=
    extendFalse_snoc_self t.2 u true
  have hy_false : extendFalse M (t.1 + 1) (Fin.snoc u false) t = false :=
    extendFalse_snoc_self t.2 u false
  by_cases hu : extendFalse M t.1 u ∈ pref ⁻¹' S
  · have hu_true : extendFalse M (t.1 + 1) (Fin.snoc u true) ∈ pref ⁻¹' S := hs_true.mpr hu
    have hu_false : extendFalse M (t.1 + 1) (Fin.snoc u false) ∈ pref ⁻¹' S := hs_false.mpr hu
    simp only [Φ₁, Φ₂, Set.indicator_of_mem hu_true, Set.indicator_of_mem hu_false,
      hpref_true, hpref_false, hΛ_true, hΛ_false, hy_true, hy_false,
      boolToReal_true, boolToReal_false, glmLink_apply]
    ring
  · have hu_true : extendFalse M (t.1 + 1) (Fin.snoc u true) ∉ pref ⁻¹' S :=
      fun h' ↦ hu (hs_true.mp h')
    have hu_false : extendFalse M (t.1 + 1) (Fin.snoc u false) ∉ pref ⁻¹' S :=
      fun h' ↦ hu (hs_false.mp h')
    simp only [Φ₁, Φ₂, Set.indicator_of_notMem hu_true, Set.indicator_of_notMem hu_false,
      mul_zero, add_zero]

/-- Causality of the autoregressive kernel intensity `bernoulliIntensity μ K`. -/
lemma bernoulliIntensity_causal {N : ℕ} (μ : ℝ) (K : Fin N → Fin N → ℝ) :
    ∀ t (y y' : Fin N → Bool), (∀ i < t, y i = y' i) →
      bernoulliIntensity μ K y t = bernoulliIntensity μ K y' t := by
  intro t y y' hy
  unfold bernoulliIntensity
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs with hi
  · rw [hy i hi]
  · rfl

/-- Nonnegativity of `bernoulliIntensity μ K` when `0 ≤ μ` and all causal kernel entries are
nonnegative. -/
lemma bernoulliIntensity_nonneg {N : ℕ} {μ : ℝ} (hμ : 0 ≤ μ)
    {K : Fin N → Fin N → ℝ} (hK : ∀ i j, i < j → 0 ≤ K i j)
    (y : Fin N → Bool) (t : Fin N) :
    0 ≤ bernoulliIntensity μ K y t := by
  unfold bernoulliIntensity
  refine add_nonneg hμ (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs with hi
  · exact mul_nonneg (boolToReal_nonneg _) (hK i t hi)
  · exact le_rfl

/-- Conditional expectation GLM identity specialized to the autoregressive kernel intensity
`bernoulliIntensity μ K`. -/
theorem condExp_timeOnlyBernoulli_kernel_eq {N : ℕ} (h : ℝ) (hh : 0 ≤ h)
    (μ : ℝ) (K : Fin N → Fin N → ℝ)
    (hnonneg : ∀ y t, 0 ≤ bernoulliIntensity μ K y t) (t : Fin N) :
    MeasureTheory.condExp (historyFiltration N t)
        (bernoulliProcessMeasure h hh (fun s y ↦ bernoulliIntensity μ K y s)
          (bernoulliIntensity_causal μ K) (fun s y ↦ hnonneg y s))
        (fun y ↦ boolToReal (y t)) =ᵐ[
      bernoulliProcessMeasure h hh (fun s y ↦ bernoulliIntensity μ K y s)
        (bernoulliIntensity_causal μ K) (fun s y ↦ hnonneg y s)]
      fun y ↦ glmLink (h * bernoulliIntensity μ K y t) :=
  condExp_timeOnlyBernoulli_eq_link h hh (fun s y ↦ bernoulliIntensity μ K y s)
    (bernoulliIntensity_causal μ K) (fun s y ↦ hnonneg y s) t

end BernoulliProcessLaw

/-! ### 5. Prediction on Future Intervals -/

section FutureIntervalPrediction

/-- Discrete-time survival probability `Pr[t_{n+1} > j_l * h | ℱ_n]` from grid point `lastIdx`
to `jl`. -/
noncomputable def futureSurvivalProb {N : ℕ} (h : ℝ) (Λ : Fin N → ℝ)
    (lastIdx jl : ℕ) : ℝ :=
  Real.exp (-h * ∑ j ∈ Finset.Ico lastIdx jl, if hj : j < N then Λ ⟨j, hj⟩ else 0)

/-- Discrete-time future-interval event probability `Pr[t_{n+1} ∈ (j_l * h, j_r * h] | ℱ_n]`
given historical events ending at grid point `lastIdx`. -/
noncomputable def futureIntervalPredProb {N : ℕ} (h : ℝ) (Λ : Fin N → ℝ)
    (lastIdx jl jr : ℕ) : ℝ :=
  futureSurvivalProb h Λ lastIdx jl *
    (1 - Real.exp (-h * ∑ j ∈ Finset.Ico jl jr, if hj : j < N then Λ ⟨j, hj⟩ else 0))

/-- Future-interval prediction probability equals the difference of survival probabilities
`S_{n+1}(j_l h) - S_{n+1}(j_r h)` for `lastIdx ≤ jl ≤ jr`. -/
theorem futureIntervalPredProb_eq_survival_sub {N : ℕ} (h : ℝ) (Λ : Fin N → ℝ)
    {lastIdx jl jr : ℕ} (h1 : lastIdx ≤ jl) (h2 : jl ≤ jr) :
    futureIntervalPredProb h Λ lastIdx jl jr =
      futureSurvivalProb h Λ lastIdx jl - futureSurvivalProb h Λ lastIdx jr := by
  unfold futureIntervalPredProb futureSurvivalProb
  have hsum : (∑ j ∈ Finset.Ico lastIdx jl, if hj : j < N then Λ ⟨j, hj⟩ else 0) +
      (∑ j ∈ Finset.Ico jl jr, if hj : j < N then Λ ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.Ico lastIdx jr, if hj : j < N then Λ ⟨j, hj⟩ else 0 :=
    Finset.sum_Ico_consecutive _ h1 h2
  rw [mul_one_sub, ← Real.exp_add, ← hsum]
  ring_nf

/-- Agreement of the discrete-time survival probability with `exp (-∫_{lastIdx * h}^{jl * h} λ)`
when `Λ` is the grid-averaged intensity of `lam`. -/
theorem futureSurvivalProb_eq_exp_integral (g : TimeGrid) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    {lastIdx jl : ℕ} (h1 : lastIdx ≤ jl) (h2 : jl ≤ g.N) :
    futureSurvivalProb g.step (discreteAvgIntensity g lam) lastIdx jl =
      Real.exp (-∫ s in g.point lastIdx..g.point jl, lam s) := by
  unfold futureSurvivalProb
  rw [neg_mul, step_mul_sum_Ico_discreteAvgIntensity g hlam h1 h2]

/-- Direct bridge between `futureSurvivalProb` and `survivalFromHazard` from `ContinuousTime`. -/
theorem futureSurvivalProb_eq_survivalFromHazard (g : TimeGrid) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    {lastIdx jl : ℕ} (h1 : lastIdx ≤ jl) (h2 : jl ≤ g.N) :
    futureSurvivalProb g.step (discreteAvgIntensity g lam) lastIdx jl =
      survivalFromHazard (g.point lastIdx) lam (g.point jl) :=
  futureSurvivalProb_eq_exp_integral g lam hlam h1 h2

/-- Agreement of the discrete-time future-interval prediction probability with
`exp (-∫_{lastIdx * h}^{jl * h} λ) - exp (-∫_{lastIdx * h}^{jr * h} λ)` when `Λ` is the
grid-averaged intensity of `lam`. -/
theorem futureIntervalPredProb_eq_exp_sub_exp (g : TimeGrid) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    {lastIdx jl jr : ℕ} (h1 : lastIdx ≤ jl) (h2 : jl < jr) (h3 : jr ≤ g.N) :
    futureIntervalPredProb g.step (discreteAvgIntensity g lam) lastIdx jl jr =
      Real.exp (-∫ s in g.point lastIdx..g.point jl, lam s) -
        Real.exp (-∫ s in g.point lastIdx..g.point jr, lam s) := by
  rw [futureIntervalPredProb_eq_survival_sub g.step (discreteAvgIntensity g lam) h1 h2.le,
    futureSurvivalProb_eq_exp_integral g lam hlam h1 (le_trans h2.le h3),
    futureSurvivalProb_eq_exp_integral g lam hlam (le_trans h1 h2.le) h3]

/-- Direct bridge between `futureIntervalPredProb` and `windowEventProb` from `ContinuousTime`. -/
theorem futureIntervalPredProb_eq_windowEventProb (g : TimeGrid) (lam : ℝ → ℝ)
    (hlam : IntervalIntegrable lam MeasureTheory.volume 0 g.T)
    {lastIdx jl jr : ℕ} (h1 : lastIdx ≤ jl) (h2 : jl < jr) (h3 : jr ≤ g.N) :
    futureIntervalPredProb g.step (discreteAvgIntensity g lam) lastIdx jl jr =
      windowEventProb (g.point lastIdx) (g.point jl) (g.point jr) lam :=
  futureIntervalPredProb_eq_exp_sub_exp g lam hlam h1 h2 h3

end FutureIntervalPrediction

/-! ### 6. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `N = 3`, `T = 3`, `h = 1`, `μ = 0.2`, and a nonzero upper
triangular kernel `K`, verifying both the log-likelihood equivalence and the Bernoulli GLM
conditional expectation identity. -/
theorem exists_discreteTimeBernoulli_witness :
    ∃ (g : TimeGrid) (μ : ℝ) (K : Fin 3 → Fin 3 → ℝ) (e : UnitTimeEvents 2 3)
      (hnonneg : ∀ y t, 0 ≤ bernoulliIntensity μ K y t),
      g.N = 3 ∧ g.T = 3 ∧ g.step = 1 ∧ μ = 0.2 ∧ K ≠ 0 ∧
      bernoulliLogLikelihood g.step (yOfEvents e) (unitTimeIntensity μ K e) =
        unitTimeLogLikelihood g.step e (unitTimeIntensity μ K e) ∧
      ∀ t : Fin 3,
        MeasureTheory.condExp (historyFiltration 3 t)
            (bernoulliProcessMeasure g.step g.step_pos.le
              (fun s y ↦ bernoulliIntensity μ K y s)
              (bernoulliIntensity_causal μ K) (fun s y ↦ hnonneg y s))
            (fun y ↦ boolToReal (y t)) =ᵐ[
          bernoulliProcessMeasure g.step g.step_pos.le
            (fun s y ↦ bernoulliIntensity μ K y s)
            (bernoulliIntensity_causal μ K) (fun s y ↦ hnonneg y s)]
          fun y ↦ glmLink (g.step * bernoulliIntensity μ K y t) := by
  let g : TimeGrid := ⟨3, by norm_num, 3, by norm_num⟩
  let μ : ℝ := 1 / 5
  let K : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i < j then 1 / 10 else 0
  let e : UnitTimeEvents 2 3 :=
    { eventIdx := fun k ↦ if k.1 = 0 then 0 else 2
      strictMono_eventIdx := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all }
  have hnonneg : ∀ y t, 0 ≤ bernoulliIntensity μ K y t := by
    refine bernoulliIntensity_nonneg (by norm_num [μ]) ?_
    intro i j hij
    simp [K, hij]
  refine ⟨g, μ, K, e, hnonneg, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [TimeGrid.step, g]
  · norm_num [μ]
  · intro hK
    have h01 : K 0 1 = 0 := congrFun (congrFun hK 0) 1
    norm_num [K] at h01
  · refine bernoulliLogLikelihood_yOfEvents_eq g.step g.step_pos μ K e ?_
    intro k
    fin_cases k
    · simp [unitTimeIntensity, e, μ]
    · simp only [unitTimeIntensity, e]
      have hμ_pos : (0 : ℝ) < μ := by norm_num [μ]
      have hsum_ge : (0 : ℝ) ≤ ∑ x ∈ Finset.univ.filter
          (fun x : Fin 2 ↦ (if x.1 = 0 then (0 : Fin 3) else 2) < 2),
          K (if x.1 = 0 then 0 else 2) 2 := by
        refine Finset.sum_nonneg fun x _ ↦ ?_
        fin_cases x <;> norm_num [K]
      have heq_if : (if (1 : ℕ) = 0 then (0 : Fin 3) else 2) = 2 := by norm_num
      rw [heq_if]
      linarith
  · intro t
    exact condExp_timeOnlyBernoulli_kernel_eq g.step g.step_pos.le μ K hnonneg t

end NonVacuityWitness

end Papers.arxiv_2411_02694
