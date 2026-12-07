module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import Papers.arxiv_2409_19546.LearningRates
public import Papers.arxiv_2409_19546.InexactKMRate
public import Papers.arxiv_2409_19546.BorkarExtension
public import Papers.arxiv_2409_19546.PoissonBounds
public import Papers.arxiv_2409_19546.MainConvergence
public import Papers.arxiv_2409_19546.ConvergenceRate
public import Papers.arxiv_2409_19546.AverageRewardMDP
public import Papers.arxiv_2409_19546.AverageRewardTD
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Joint-Domain Non-Vacuity Witnesses and Compiled Errata Counterexamples

Joint-domain instantiation of every main convergence, finite-sample rate, Borkar extension, and
tabular average-reward TD theorem on a genuine non-constant 2-state irreducible aperiodic Markov
chain/MDP, together with standard-Lean-axioms counterexamples for the three genuine errata in
Blaser–Zhang (`arXiv:2409.19546v5`).

## Main declarations

* `twoStateP`, `twoStateH`, `twoStateLaw`: canonical 2-state irreducible aperiodic Markov chain
  and non-constant 1-Lipschitz operator `H(x, y) = (1 / 2) x ± 1`.
* `main_convergence_and_rates_joint_nonvacuity`: simultaneous instantiation of
  `main_convergence_result`, `conv_rate_tauClock`, `conv_rate_rpow`, and `conv_rate_log` under
  non-zero initial state and non-zero additive noise.
* `borkar_extension_joint_nonvacuity`: simultaneous instantiation of `borkar_extension_thm1` and
  `borkar_extension_thm2` with non-zero MDS martingale noise, non-zero ARC noise, and non-zero
  initial state.
* `avgRewardTD_joint_nonvacuity`: simultaneous instantiation of `avgRewardTD_convergence` on a
  genuine 2-state irreducible aperiodic average-reward MDP with pointwise edge consistency.
* `erratum_bravo_2_1_missing_zero`, `erratum_avg_td_compact_sign`, `erratum_tau0_boundary`:
  disproof theorems under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) for the
  three compiled mathematical discrepancies logged in `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability Topology
open PaperLib
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2409_19546

/-! ### Canonical 2-State Irreducible Aperiodic Chain and Operator -/

section TwoStateChain

/-- Symmetric non-uniform 2-state transition matrix `[[3/4, 1/4], [1/4, 3/4]]`. -/
noncomputable def twoStateP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4

/-- `twoStateP` is row-stochastic. -/
theorem isStochasticMatrix_twoStateP : IsStochasticMatrix twoStateP := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [twoStateP], fun i ↦ ?_⟩
  fin_cases i <;> simp [twoStateP] <;> norm_num

/-- Every power `twoStateP ^ k` (`k ≥ 1`) is strictly positive entrywise. -/
theorem twoStateP_pow_pos : ∀ {k : ℕ}, 1 ≤ k → ∀ i j : Fin 2, 0 < (twoStateP ^ k) i j
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, i, j => by fin_cases i <;> fin_cases j <;> norm_num [twoStateP]
  | k + 2, _, i, j => by
    have ih := twoStateP_pow_pos (by omega : 1 ≤ k + 1)
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos (fun m _ ↦ mul_pos (ih i m) (by fin_cases m <;> fin_cases j <;>
      norm_num [twoStateP])) Finset.univ_nonempty

/-- `twoStateP` is irreducible. -/
theorem isIrreducible_twoStateP : twoStateP.IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_twoStateP.nonneg).mpr fun i j ↦
    ⟨1, Nat.one_pos, twoStateP_pow_pos le_rfl i j⟩

/-- `twoStateP` is aperiodic. -/
theorem isAperiodic_twoStateP : twoStateP.IsAperiodic :=
  fun i ↦ ⟨1, fun _ hk ↦ twoStateP_pow_pos hk i i⟩

/-- Non-constant 1-Lipschitz operator `H(x, 0) = (1/2)x + 1`, `H(x, 1) = (1/2)x - 1`. -/
noncomputable def twoStateH (x : ℝ) (y : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * x + if y = 0 then 1 else -1

/-- `twoStateH` is 1-Lipschitz in its first argument uniformly in `y`. -/
theorem lipschitz_twoStateH (x x' : ℝ) (y : Fin 2) :
    ‖twoStateH x y - twoStateH x' y‖ ≤ ‖x - x'‖ := by
  rw [twoStateH, twoStateH, Real.norm_eq_abs, Real.norm_eq_abs,
    show (1 / 2 * x + (if y = 0 then (1 : ℝ) else -1)) -
      (1 / 2 * x' + (if y = 0 then (1 : ℝ) else -1)) = (1 / 2 : ℝ) * (x - x') by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [abs_nonneg (x - x')]

/-- Stationary distribution of `twoStateP` is uniform `(1 / 2, 1 / 2)`. -/
theorem stationary_twoStateP :
    (isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP).stationary =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm
  refine (isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP).eq_stationary
    ⟨fun _ ↦ by norm_num, by simp⟩ ?_
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoStateP, Fin.sum_univ_two] <;> norm_num

/-- `0` is a fixed point of the stationary operator of `twoStateH`. -/
theorem zero_mem_fixedPoints_twoStateH :
    (0 : ℝ) ∈ Function.fixedPoints (stationaryOp twoStateH
      (isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP).stationary) := by
  rw [Function.mem_fixedPoints_iff, stationaryOp_apply, stationary_twoStateP, Fin.sum_univ_two]
  simp [twoStateH]

/-- Canonical Markov kernel of `twoStateP`. -/
noncomputable def twoStateKernel : Kernel (Fin 2) (Fin 2) :=
  Matrix.rowStochastic.toKernel isStochasticMatrix_twoStateP.toRowStochastic

/-- `twoStateKernel` is a Markov kernel. -/
instance : IsMarkovKernel twoStateKernel :=
  inferInstanceAs
    (IsMarkovKernel (Matrix.rowStochastic.toKernel isStochasticMatrix_twoStateP.toRowStochastic))

/-- Canonical path law of `twoStateP` started at state `0 : Fin 2`. -/
noncomputable def twoStateLaw : Measure (ℕ → Fin 2) :=
  markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel

instance : IsProbabilityMeasure twoStateLaw :=
  inferInstanceAs
    (IsProbabilityMeasure (markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel))

end TwoStateChain

/-! ### Joint-Domain Non-Vacuity Witnesses -/

section JointNonVacuity

private lemma measurable_piLE_eval {α : Type*} [MeasurableSpace α] {i n : ℕ} (hi : i ≤ n) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) n] (fun ω : ℕ → α ↦ ω i) :=
  ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ α)) i).mono (Filtration.piLE.mono hi) le_rfl

/-- Non-zero `O(1/n)` additive witness noise `e_n = (±1)/n` adapted to `Filtration.piLE`. -/
noncomputable def witnessE1 (n : ℕ) (ω : ℕ → Fin 2) : ℝ :=
  if n = 0 then 0 else (1 / (n : ℝ)) * (if ω (n - 1) = 0 then 1 else -1)

private lemma witnessE1_norm_le {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → Fin 2) :
    ‖witnessE1 n ω‖ ≤ 1 / (n : ℝ) := by
  rw [witnessE1, ite_eq_right_iff.mpr (by omega), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  have hpm : |if ω (n - 1) = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
  rw [hpm, mul_one]

/-- Shifted coordinate sequence matching `Y_{n+1} = ω n` for `markovChainLaw`. -/
def witnessY (k : ℕ) (ω : ℕ → Fin 2) : Fin 2 :=
  match k with
  | 0 => ω 0
  | n + 1 => ω n

/-- **Joint-domain non-vacuity for `main_convergence_result`, `conv_rate_tauClock`,
`conv_rate_rpow`, and `conv_rate_log`**: all standing hypotheses hold simultaneously on the
non-constant 2-state Markov chain `twoStateP` with non-constant operator `twoStateH`, non-zero
initial state `x₀ = 1`, and non-zero additive noise `witnessE1`. -/
theorem main_convergence_and_rates_joint_nonvacuity :
    (∀ᵐ ω ∂twoStateLaw, ∃ xStar ∈ Function.fixedPoints (stationaryOp twoStateH
        (isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP).stationary),
      Tendsto (fun n ↦ skmIterate twoStateH (skmStep (9 / 10)) witnessY witnessE1
        (fun _ ↦ (1 : ℝ)) n ω) atTop (𝓝 xStar)) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate twoStateH (skmStep (9 / 10)) witnessY witnessE1
          (fun _ ↦ (1 : ℝ)) n ω -
        stationaryOp twoStateH (isIrreducible_twoStateP.isUnichain
          isStochasticMatrix_twoStateP).stationary (skmIterate twoStateH (skmStep (9 / 10))
          witnessY witnessE1 (fun _ ↦ (1 : ℝ)) n ω)‖ ∂twoStateLaw)
      (fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) ^ (1 - (9 / 10 : ℝ)))) ∧
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ ∫ ω, ‖skmIterate twoStateH (skmStep 1) witnessY witnessE1
          (fun _ ↦ (1 : ℝ)) n ω -
        stationaryOp twoStateH (isIrreducible_twoStateP.isUnichain
          isStochasticMatrix_twoStateP).stationary (skmIterate twoStateH (skmStep 1)
          witnessY witnessE1 (fun _ ↦ (1 : ℝ)) n ω)‖ ∂twoStateLaw)
      (fun n : ℕ ↦ 1 / Real.sqrt (Real.log n)) := by
  have hfix : (Function.fixedPoints (stationaryOp twoStateH
      (isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP).stationary)).Nonempty :=
    ⟨0, zero_mem_fixedPoints_twoStateH⟩
  have hMC : IsMarkovChain (Filtration.piLE (X := fun _ : ℕ ↦ Fin 2))
      (fun n ω ↦ witnessY (n + 1) ω)
      (Matrix.rowStochastic.toKernel isStochasticMatrix_twoStateP.toRowStochastic)
      twoStateLaw :=
    isMarkovChain_markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel
  have he1_meas : ∀ n, StronglyMeasurable[Filtration.piLE n] (witnessE1 (n + 1)) := fun n ↦ by
    have heq : witnessE1 (n + 1) =
        fun ω ↦ (1 / ((n + 1 : ℕ) : ℝ)) * (if ω n = 0 then 1 else -1) := by
      ext ω; simp [witnessE1]
    rw [heq]
    have hf : Measurable (fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else -1) := measurable_of_finite _
    exact stronglyMeasurable_const.mul
      ((hf.comp (measurable_piLE_eval (α := Fin 2) le_rfl)).stronglyMeasurable)
  have he1_L2 : ∀ n ≥ 1, MemLp (witnessE1 n) 2 twoStateLaw := fun n hn ↦ by
    have hsm : StronglyMeasurable (witnessE1 n) := by
      rw [← Nat.sub_add_cancel hn]
      exact (he1_meas (n - 1)).mono (Filtration.piLE.le (n - 1))
    exact MemLp.of_bound hsm.aestronglyMeasurable (1 / (n : ℝ))
      (Eventually.of_forall fun ω ↦ witnessE1_norm_le hn ω)
  have he1_sq : ∃ C ≥ 0, ∀ n ≥ 1, ∫ ω, ‖witnessE1 n ω‖ ^ 2 ∂twoStateLaw ≤ C / (n : ℝ) := by
    refine ⟨1, zero_le_one, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hle : ∀ ω, ‖witnessE1 n ω‖ ^ 2 ≤ 1 / (n : ℝ) := fun ω ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (witnessE1_norm_le hn ω) 2
      have h2 : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_pow, one_pow, sq]
        exact div_le_div_of_nonneg_left zero_le_one hn_pos (le_mul_of_one_le_right hn_pos.le hn1)
      exact h1.trans h2
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const _) (Eventually.of_forall hle)).trans_eq (by simp)
  have he1_sum : ∀ {b : ℝ}, 0 < b → ∀ᵐ ω ∂twoStateLaw,
      Summable (fun k ↦ skmStep b k * ‖witnessE1 k ω‖) := fun {b} hb ↦
    Eventually.of_forall fun ω ↦ by
      rw [← summable_nat_add_iff 1]
      have hp : (1 : ℝ) < b + 1 := by linarith
      have hs := (Real.summable_one_div_nat_rpow.mpr hp).comp_injective Nat.succ_injective
      refine hs.of_nonneg_of_le
        (fun k ↦ mul_nonneg (skmStep_nonneg b _) (norm_nonneg _)) fun k ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
      have hstep : skmStep b (k + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-b) := by
        rw [skmStep_succ, Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos b)
          (Real.rpow_le_rpow hk_pos.le (by push_cast; linarith) hb.le)
      calc skmStep b (k + 1) * ‖witnessE1 (k + 1) ω‖
          ≤ ((k + 1 : ℕ) : ℝ) ^ (-b) * (1 / ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul hstep (witnessE1_norm_le hk1 ω) (norm_nonneg _) (by positivity)
        _ = 1 / ((k + 1 : ℕ) : ℝ) ^ (b + 1) := by
            rw [Real.rpow_neg hk_pos.le, one_div, one_div, ← mul_inv,
              Real.rpow_add hk_pos, Real.rpow_one]
  refine ⟨main_convergence_result isStochasticMatrix_twoStateP isIrreducible_twoStateP
      lipschitz_twoStateH hfix (by norm_num : (4 / 5 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1)
      witnessY witnessE1 (fun _ ↦ 1) stronglyMeasurable_const (memLp_const 1)
      he1_meas (he1_sum (by norm_num)) he1_L2 he1_sq hMC,
    (conv_rate_rpow isStochasticMatrix_twoStateP isIrreducible_twoStateP
      lipschitz_twoStateH hfix (by norm_num : (4 / 5 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)
      witnessY witnessE1 (fun _ ↦ 1) stronglyMeasurable_const (memLp_const 1)
      he1_meas he1_L2 he1_sq hMC).2,
    (conv_rate_log isStochasticMatrix_twoStateP isIrreducible_twoStateP
      lipschitz_twoStateH hfix witnessY witnessE1 (fun _ ↦ 1) stronglyMeasurable_const
      (memLp_const 1) he1_meas he1_L2 he1_sq hMC).2⟩

/-- Non-zero martingale difference sequence on `twoStateLaw` supported at step `1`. -/
noncomputable def borkarWitnessM (n : ℕ) (ω : ℕ → Fin 2) : ℝ :=
  if n = 1 then (if ω 1 = 0 then (1 / 4 : ℝ) else -(3 / 4)) else 0

/-- **Joint-domain non-vacuity for `borkar_extension_thm1` and `borkar_extension_thm2`**:
inhabit all hypotheses simultaneously on `(ℕ → Fin 2, twoStateLaw)` with non-zero martingale
difference noise `borkarWitnessM`, non-zero ARC noise `ξ(n + 1) = 1 / (n + 2)`, and non-zero
initial point `y₀ = 1`. -/
theorem borkar_extension_joint_nonvacuity :
    let h : ℝ → ℝ := fun u ↦ -u
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let ξ : ℕ → (ℕ → Fin 2) → ℝ := fun n _ ↦ if n = 0 then 0 else 1 / ((n : ℝ) + 1)
    let y₀ : (ℕ → Fin 2) → ℝ := fun _ ↦ 1
    let S : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t) * x
    (∀ᵐ ω ∂twoStateLaw, ∀ T > 0,
      let yBar := ProbabilityTheory.interpolatedPath a
        (fun n ↦ borkarIterate h a borkarWitnessM ξ y₀ n ω)
      Tendsto (fun s ↦ sSup ((fun t ↦ ‖yBar t - S (t - s) (yBar s)‖) ''
          Set.Icc s (s + T))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂twoStateLaw, ∃ L : Set ℝ, L.Nonempty ∧ IsCompact L ∧ IsConnected L ∧
      Dynamics.Semigroup.IsInternallyChainTransitive S L ∧
      Tendsto (fun n ↦ Metric.infDist (borkarIterate h a borkarWitnessM ξ y₀ n ω) L)
        atTop (𝓝 0)) := by
  intro h a ξ y₀ S
  have hh_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, ‖h x - h y‖ ≤ L * ‖x - y‖ :=
    ⟨1, zero_lt_one, fun x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show h x - h y = -(x - y) by dsimp [h]; ring,
        abs_neg]⟩
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_div : ¬ Summable a := by
    intro hs
    have hs' : Summable (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℝ)) :=
      hs.congr fun m ↦ by dsimp [a]; push_cast; rfl
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hs')
  have ha_sq : Summable (fun n ↦ a n ^ 2) := by
    have h2 : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ)) :=
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)
    exact h2.congr fun n ↦ by dsimp [a]; rw [Real.rpow_two, one_div_pow]; push_cast; rfl
  have hM_L2 : ∀ n, MemLp (borkarWitnessM (n + 1)) 2 twoStateLaw := fun n ↦ by
    have hsm : StronglyMeasurable (borkarWitnessM (n + 1)) := by
      rcases n with _ | n
      · have hf : Measurable (fun s : Fin 2 ↦ if s = 0 then (1 / 4 : ℝ) else -(3 / 4)) :=
          measurable_of_finite _
        have hcomp : borkarWitnessM 1 =
            (fun s : Fin 2 ↦ if s = 0 then (1 / 4 : ℝ) else -(3 / 4)) ∘ (fun ω ↦ ω 1) := by
          ext ω; rfl
        rw [Nat.zero_add, hcomp]
        exact (hf.comp ((measurable_piLE_eval (α := Fin 2) (i := 1) (n := 1) le_rfl).mono
          (Filtration.piLE.le 1) le_rfl)).stronglyMeasurable
      · have hz : borkarWitnessM (n + 2) = 0 := by ext ω; simp [borkarWitnessM]
        rw [hz]; exact stronglyMeasurable_zero
    exact MemLp.of_bound hsm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp [borkarWitnessM]; split_ifs <;> norm_num)
  have hM_mds : IsMartingaleDifference (fun n ω ↦ borkarWitnessM (n + 1) ω)
      (Filtration.piLE (X := fun _ : ℕ ↦ Fin 2)) twoStateLaw := by
    refine isMartingaleDifference_iff.mpr ⟨fun n ↦ ?_, fun n ↦ (hM_L2 n).integrable one_le_two,
        fun n ↦ ?_⟩
    · rcases n with _ | n
      · have hf : Measurable (fun s : Fin 2 ↦ if s = 0 then (1 / 4 : ℝ) else -(3 / 4)) :=
          measurable_of_finite _
        have hcomp : (fun ω ↦ borkarWitnessM 1 ω) =
            (fun s : Fin 2 ↦ if s = 0 then (1 / 4 : ℝ) else -(3 / 4)) ∘ (fun ω ↦ ω 1) := rfl
        rw [Nat.zero_add, hcomp]
        exact (hf.comp (measurable_piLE_eval (α := Fin 2) le_rfl)).stronglyMeasurable
      · have hz : (fun ω ↦ borkarWitnessM (n + 2) ω) = 0 := by ext ω; simp [borkarWitnessM]
        rw [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, hz]; exact stronglyMeasurable_zero
    · rcases n with _ | n
      · have hMC : IsMarkovChain (Filtration.piLE (X := fun _ : ℕ ↦ Fin 2))
            (fun k (x : ℕ → Fin 2) ↦ x k) twoStateKernel twoStateLaw :=
          isMarkovChain_markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel
        let f : Fin 2 → ℝ := fun s ↦ if s = 0 then (1 / 4 : ℝ) else -(3 / 4)
        have hce := hMC.condExp_add 0 1 (measurable_of_finite f)
          ⟨1, fun s ↦ by dsimp [f]; split_ifs <;> norm_num⟩
        have hz := markovChainLaw_dirac_ae_apply_zero (κ := twoStateKernel) (0 : Fin 2)
        filter_upwards [hce, hz] with ω hω h0
        change twoStateLaw[fun ω' ↦ f (ω' 1) | Filtration.piLE 0] ω = 0
        rw [hω, pow_one, h0, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
        have hP0 : (twoStateKernel 0).real {0} = 3 / 4 := by
          rw [Measure.real_def, twoStateKernel, Matrix.rowStochastic.toKernel_apply_singleton,
            ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]
          norm_num [twoStateP]
        have hP1 : (twoStateKernel 0).real {1} = 1 / 4 := by
          rw [Measure.real_def, twoStateKernel, Matrix.rowStochastic.toKernel_apply_singleton,
            ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply]
          norm_num [twoStateP]
        simp [f, hP0, hP1]; norm_num
      · have hz : (fun ω' ↦ borkarWitnessM (n + 2) ω') = 0 := by ext ω'; simp [borkarWitnessM]
        rw [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, hz, condExp_zero]
  have hM_var : ∃ K : ℝ, 0 < K ∧ ∀ n,
      twoStateLaw[fun ω' ↦ ‖borkarWitnessM (n + 1) ω'‖ ^ 2 | Filtration.piLE n] ≤ᵐ[twoStateLaw]
        fun ω ↦ K * (1 + ‖borkarIterate h a borkarWitnessM ξ y₀ n ω‖ ^ 2) := by
    refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hle1 : (fun ω' ↦ ‖borkarWitnessM (n + 1) ω'‖ ^ 2) ≤ᵐ[twoStateLaw] fun _ ↦ (1 : ℝ) :=
      Eventually.of_forall fun ω' ↦ by
        dsimp [borkarWitnessM]; split_ifs <;> norm_num
    have hmono := condExp_mono (m := Filtration.piLE n)
      ((hM_L2 n).norm.integrable_sq) (integrable_const (1 : ℝ)) hle1
    filter_upwards [hmono] with ω hω
    calc twoStateLaw[fun ω' ↦ ‖borkarWitnessM (n + 1) ω'‖ ^ 2 | Filtration.piLE n] ω
        ≤ twoStateLaw[fun _ ↦ (1 : ℝ) | Filtration.piLE n] ω := hω
      _ = 1 := by rw [condExp_const (Filtration.piLE.le n)]
      _ ≤ 1 * (1 + ‖borkarIterate h a borkarWitnessM ξ y₀ n ω‖ ^ 2) := by
          linarith [sq_nonneg ‖borkarIterate h a borkarWitnessM ξ y₀ n ω‖]
  have hy_bdd : ∀ᵐ ω ∂twoStateLaw,
      Bornology.IsBounded (Set.range fun n ↦ borkarIterate h a borkarWitnessM ξ y₀ n ω) :=
    Eventually.of_forall fun ω ↦ by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨2, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      induction n with
      | zero => norm_num [y₀]
      | succ n ih =>
        dsimp only
        rw [borkarIterate_succ]
        have ha_le : a n ≤ 1 / 2 := by
          dsimp [a]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
        have ha_nn : 0 ≤ a n := (ha_pos n).le
        have hstep : borkarIterate h a borkarWitnessM ξ y₀ n ω +
            a n • (h (borkarIterate h a borkarWitnessM ξ y₀ n ω) +
              borkarWitnessM (n + 1) ω + ξ (n + 1) ω) =
            (1 - a n) * borkarIterate h a borkarWitnessM ξ y₀ n ω +
              a n * (borkarWitnessM (n + 1) ω + ξ (n + 1) ω) := by
          dsimp [h, smul_eq_mul]; ring
        rw [hstep, Real.norm_eq_abs]
        have hMn : |borkarWitnessM (n + 1) ω| ≤ 1 := by
          dsimp [borkarWitnessM]; split_ifs <;> norm_num
        have hξn : |ξ (n + 1) ω| ≤ 1 := by
          dsimp [ξ]
          rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
          linarith
        have h1an : 0 ≤ 1 - a n := by linarith
        calc |(1 - a n) * borkarIterate h a borkarWitnessM ξ y₀ n ω +
                a n * (borkarWitnessM (n + 1) ω + ξ (n + 1) ω)|
            ≤ |(1 - a n) * borkarIterate h a borkarWitnessM ξ y₀ n ω| +
                |a n * (borkarWitnessM (n + 1) ω + ξ (n + 1) ω)| := abs_add_le _ _
          _ = (1 - a n) * |borkarIterate h a borkarWitnessM ξ y₀ n ω| +
                a n * |borkarWitnessM (n + 1) ω + ξ (n + 1) ω| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1an, abs_of_nonneg ha_nn]
          _ ≤ (1 - a n) * 2 + a n * (1 + 1) := by
              have hsum : |borkarWitnessM (n + 1) ω + ξ (n + 1) ω| ≤ 1 + 1 :=
                (abs_add_le _ _).trans (add_le_add hMn hξn)
              exact add_le_add (mul_le_mul_of_nonneg_left ih h1an)
                (mul_le_mul_of_nonneg_left hsum ha_nn)
          _ = 2 := by ring
  have hξ_arc : ∀ᵐ ω ∂twoStateLaw,
      HasAsymptoticRateOfChange a (fun n ↦ ξ (n + 1) ω) :=
    Eventually.of_forall fun ω ↦ hasAsymptoticRateOfChange_of_cauchySeq <| by
      have h_eq : (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ (k + 1) ω) =
          fun n ↦ ∑ k ∈ Finset.range n, a k ^ 2 := by
        ext n; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [a, ξ]; push_cast; rw [sq]; ring
      rw [h_eq]
      exact ha_sq.hasSum.tendsto_sum_nat.cauchySeq
  have hS_zero : ∀ x : ℝ, S 0 x = x := fun x ↦ by simp [S]
  have hS_deriv : ∀ x t : ℝ, HasDerivAt (fun u ↦ S u x) (h (S t x)) t := fun x t ↦ by
    simpa [S, h] using (hasDerivAt_id' t).neg.exp.mul_const x
  refine ⟨?_, borkar_extension_thm2 hh_lip ha_pos ha_div ha_sq hM_mds hM_L2 hM_var hy_bdd hξ_arc
      hS_zero hS_deriv⟩
  filter_upwards [borkar_extension_thm1 hh_lip ha_pos ha_div ha_sq hM_mds hM_L2 hM_var
    hy_bdd hξ_arc hS_zero hS_deriv] with ω hω T hT
  exact (hω T hT).1

/-- Uniform policy on a 1-action 2-state MDP. -/
def twoStatePi (_ : Fin 2) (_ : Unit) : ℝ := 1

/-- Transition probabilities induced by `twoStateP` on `Fin 2`. -/
noncomputable def twoStateTrans (s : Fin 2) (_ : Unit) (s' : Fin 2) : ℝ := twoStateP s s'

/-- Non-constant state-dependent reward `r(0, ()) = 0`, `r(1, ()) = 1`. -/
def twoStateRew (s : Fin 2) (_ : Unit) : ℝ := if s = 0 then 0 else 1

/-- `twoStatePi s` is a probability distribution for each state `s`. -/
theorem isProbDist_twoStatePi (s : Fin 2) : IsProbDist (twoStatePi s) :=
  ⟨fun _ ↦ zero_le_one, by simp [twoStatePi]⟩

/-- `twoStateTrans s a` is a probability distribution for each state-action pair. -/
theorem isProbDist_twoStateTrans (s : Fin 2) (_a : Unit) :
    IsProbDist (twoStateTrans s _a) :=
  ⟨fun s' ↦ isStochasticMatrix_twoStateP.nonneg s s', isStochasticMatrix_twoStateP.row_sum s⟩

/-- Constructor for augmented MDP edges `(s, (), s')`. -/
def mkTwoStateEdge (s s' : Fin 2) : AugEdge twoStatePi twoStateTrans :=
  ⟨(s, (), s'), by simp [twoStatePi],
    by dsimp [twoStateTrans]; fin_cases s <;> fin_cases s' <;> norm_num [twoStateP]⟩

/-- Augmented edge trajectory `Y_{t+1} = (ω t, (), ω (t + 1))`. -/
def twoStateEdgeSeq : ℕ → (ℕ → Fin 2) → AugEdge twoStatePi twoStateTrans
  | 0, ω => mkTwoStateEdge (ω 0) (ω 0)
  | t + 1, ω => mkTwoStateEdge (ω t) (ω (t + 1))

/-- Shifted coordinate filtration `ℱ_n = σ(ω_0, ..., ω_{n+1})`. -/
def shiftedPiLE : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 2)) where
  seq n := Filtration.piLE (X := fun _ : ℕ ↦ Fin 2) (n + 1)
  mono' _ _ hij := Filtration.piLE.mono (Nat.add_le_add_right hij 1)
  le' n := Filtration.piLE.le (n + 1)

/-- The policy-induced state transition matrix of `(twoStatePi, twoStateTrans)` is `twoStateP`. -/
theorem twoStatePolicyMatrix_eq :
    mdpPolicyTransitionMatrix twoStateTrans (Matrix.of twoStatePi) = twoStateP := by
  ext s s'; simp [mdpPolicyTransitionMatrix_apply, twoStatePi, twoStateTrans]

/-- The augmented edge sequence `twoStateEdgeSeq` is a `shiftedPiLE`-Markov chain under
`twoStateLaw`. -/
theorem isMarkovChain_twoStateEdgeSeq :
    IsMarkovChain shiftedPiLE (fun n ω ↦ twoStateEdgeSeq (n + 1) ω)
      (Matrix.rowStochastic.toKernel
        (isStochasticMatrix_augMatrix isProbDist_twoStatePi
          isProbDist_twoStateTrans).toRowStochastic)
      twoStateLaw := by
  have hadapt : Adapted shiftedPiLE (fun n ω ↦ twoStateEdgeSeq (n + 1) ω) := fun n ↦ by
    have h0 : Measurable[shiftedPiLE n] (fun ω : ℕ → Fin 2 ↦ ω n) :=
      measurable_piLE_eval (α := Fin 2) (Nat.le_succ n)
    have h1 : Measurable[shiftedPiLE n] (fun ω : ℕ → Fin 2 ↦ ω (n + 1)) :=
      measurable_piLE_eval (α := Fin 2) le_rfl
    have hmk : Measurable (fun p : Fin 2 × Fin 2 ↦ mkTwoStateEdge p.1 p.2) :=
      measurable_of_finite _
    exact hmk.comp (h0.prodMk h1)
  refine ⟨hadapt, fun n f _ _ ↦ ?_⟩
  let g : Fin 2 → Fin 2 → ℝ := fun s₁ s₂ ↦ f (mkTwoStateEdge s₁ s₂)
  let ind : Fin 2 → (ℕ → Fin 2) → ℝ := fun s₁ ω' ↦ if ω' (n + 1) = s₁ then 1 else 0
  have hind_sm : ∀ s₁, StronglyMeasurable[shiftedPiLE n] (ind s₁) := fun s₁ ↦
    ((measurable_of_finite (fun s : Fin 2 ↦ if s = s₁ then (1 : ℝ) else 0)).comp
      (measurable_piLE_eval (α := Fin 2) le_rfl)).stronglyMeasurable
  have hg_int : ∀ s₁, Integrable (fun ω' ↦ g s₁ (ω' (n + 2))) twoStateLaw := fun s₁ ↦
    (MemLp.of_bound
      ((measurable_of_finite (g s₁)).comp
        (measurable_pi_apply (n + 2))).stronglyMeasurable.aestronglyMeasurable
      (max |g s₁ 0| |g s₁ 1|)
      (Eventually.of_forall fun ω' ↦ by
        simp only [Real.norm_eq_abs]
        have hmax : ∀ s : Fin 2, |g s₁ s| ≤ max |g s₁ 0| |g s₁ 1| := fun s ↦ by
          fin_cases s <;> simp
        exact hmax (ω' (n + 2)))).integrable one_le_two
  have hterm_int : ∀ s₁, Integrable (fun ω' ↦ ind s₁ ω' * g s₁ (ω' (n + 2))) twoStateLaw :=
    fun s₁ ↦ (hg_int s₁).bdd_mul (c := 1)
      (hind_sm s₁ |>.mono (shiftedPiLE.le n) |>.aestronglyMeasurable)
      (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs]; dsimp [ind]; split_ifs <;> norm_num)
  have hsplit : (fun ω' ↦ f (twoStateEdgeSeq (n + 2) ω')) =
      ∑ s₁ : Fin 2, fun ω' ↦ ind s₁ ω' * g s₁ (ω' (n + 2)) := by
    ext ω'; simp only [Finset.sum_apply, twoStateEdgeSeq, g, ind]
    rcases (show ∀ s : Fin 2, s = 0 ∨ s = 1 from fun s ↦ by fin_cases s <;> simp)
      (ω' (n + 1)) with h | h <;> simp [h]
  have hce_sum := condExp_finsetSum (fun s₁ (_ : s₁ ∈ (Finset.univ : Finset (Fin 2))) ↦
    hterm_int s₁) (shiftedPiLE n)
  have hMC_S := isMarkovChain_markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel
  have hce_pull : ∀ s₁ : Fin 2,
      twoStateLaw[fun ω' ↦ ind s₁ ω' * g s₁ (ω' (n + 2)) | shiftedPiLE n] =ᵐ[twoStateLaw]
        fun ω ↦ ind s₁ ω * ∫ s₂, g s₁ s₂ ∂twoStateKernel (ω (n + 1)) := fun s₁ ↦ by
    have h1 := condExp_mul_of_stronglyMeasurable_left (hind_sm s₁) (hterm_int s₁) (hg_int s₁)
    have h2 := hMC_S.condExp_add (n + 1) 1 (measurable_of_finite (g s₁))
      ⟨max |g s₁ 0| |g s₁ 1|, fun s ↦ by fin_cases s <;> simp [Real.norm_eq_abs]⟩
    filter_upwards [h1, h2] with ω h1ω h2ω
    change twoStateLaw[ind s₁ * fun ω' ↦ g s₁ (ω' (n + 2)) | shiftedPiLE n] ω = _
    rw [h1ω, Pi.mul_apply]
    change ind s₁ ω * (markovChainLaw (Measure.dirac (0 : Fin 2)) twoStateKernel)[
      fun ω' ↦ g s₁ (ω' (n + 1 + 1)) | Filtration.piLE (n + 1)] ω = _
    rw [h2ω, pow_one]
  rw [hsplit]
  filter_upwards [hce_sum, hce_pull 0, hce_pull 1] with ω hsumω hp0 hp1
  rw [hsumω, Finset.sum_apply, Fin.sum_univ_two, hp0, hp1]
  have hker_eval : ∀ s₁ : Fin 2,
      ∫ s₂, g s₁ s₂ ∂twoStateKernel (ω (n + 1)) =
        ∑ s₂ : Fin 2, twoStateP (ω (n + 1)) s₂ * g s₁ s₂ := fun s₁ ↦ by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [smul_eq_mul, Measure.real_def, twoStateKernel,
      Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
      IsStochasticMatrix.coe_toRowStochastic_apply]
  rw [hker_eval 0, hker_eval 1]
  have haug_eval : ∫ y', f y' ∂Matrix.rowStochastic.toKernel
        (isStochasticMatrix_augMatrix isProbDist_twoStatePi
          isProbDist_twoStateTrans).toRowStochastic
        (twoStateEdgeSeq (n + 1) ω) =
      ∑ s₂ : Fin 2, twoStateP (ω (n + 1)) s₂ * g (ω (n + 1)) s₂ := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, Measure.real_def, Matrix.rowStochastic.toKernel_apply_singleton,
      ENNReal.coe_toReal, IsStochasticMatrix.coe_toRowStochastic_apply, augMatrix_apply]
    let e : (Fin 2 × Fin 2) ≃ AugEdge twoStatePi twoStateTrans :=
      { toFun := fun p ↦ mkTwoStateEdge p.1 p.2
        invFun := fun y ↦ (y.val.1, y.val.2.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨s, _, s'⟩, _, _⟩ ↦ AugEdge.ext rfl }
    have he (p : Fin 2 × Fin 2) : e p = mkTwoStateEdge p.1 p.2 := rfl
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, he, mkTwoStateEdge,
      twoStateEdgeSeq, twoStatePi, twoStateTrans, one_mul]
    rcases (show ∀ s : Fin 2, s = 0 ∨ s = 1 from fun s ↦ by fin_cases s <;> simp)
      (ω (n + 1)) with h | h <;> simp [h, g] <;> rfl
  rw [haug_eval]
  rcases (show ∀ s : Fin 2, s = 0 ∨ s = 1 from fun s ↦ by fin_cases s <;> simp)
    (ω (n + 1)) with h | h <;> simp [ind, h]

/-- **Joint-domain non-vacuity for `avgRewardTD_convergence`**: all hypotheses of
`thm:avg_rew_td` hold simultaneously on the 2-state irreducible aperiodic MDP `(twoStatePi,
twoStateTrans, twoStateRew)` with non-zero initial value function and pointwise edge consistency
`hY`. -/
theorem avgRewardTD_joint_nonvacuity :
    let hP := isUnichain_mdpPolicyTransitionMatrix isProbDist_twoStatePi isProbDist_twoStateTrans
      (by simpa [twoStatePolicyMatrix_eq] using isIrreducible_twoStateP)
    ∀ᵐ ω ∂twoStateLaw,
      ∃ c : ℝ, Tendsto (fun t ↦ avgTDV twoStateRew (skmStep 1) invStep
        (fun t ω ↦ ω t) (fun _ _ ↦ ()) (fun _ ↦ 0) (fun ω _ ↦ if ω 0 = 0 then 1 else 0)
        t ω) atTop (𝓝 (policyBias twoStateRew hP + c • 1)) := by
  have hv0_meas : StronglyMeasurable[shiftedPiLE 0]
      (fun (ω : ℕ → Fin 2) (_ : Fin 2) ↦ if ω 0 = 0 then (1 : ℝ) else 0) := by
    have h0 := measurable_piLE_eval (α := Fin 2) (i := 0) (n := 1) (Nat.zero_le 1)
    exact ((measurable_of_finite
      (fun (s : Fin 2) (_ : Fin 2) ↦ if s = 0 then (1 : ℝ) else 0)).comp h0).stronglyMeasurable
  have hv0_L2 : MemLp (fun (ω : ℕ → Fin 2) (_ : Fin 2) ↦ if ω 0 = 0 then (1 : ℝ) else 0)
      2 twoStateLaw :=
    MemLp.of_bound ((hv0_meas.mono (shiftedPiLE.le 0)).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
        split_ifs <;> norm_num)
  have hconv := avgRewardTD_convergence twoStateRew isProbDist_twoStatePi isProbDist_twoStateTrans
    (by simpa [twoStatePolicyMatrix_eq] using isIrreducible_twoStateP)
    (by norm_num : (4 / 5 : ℝ) < 1) le_rfl (fun t ω ↦ ω t) (fun _ _ ↦ ())
    (fun _ ↦ (0 : ℝ)) (fun ω _ ↦ if ω 0 = 0 then 1 else 0) twoStateEdgeSeq
    (fun t ω ↦ rfl) stronglyMeasurable_const (memLp_const 0) hv0_meas hv0_L2
    isMarkovChain_twoStateEdgeSeq
  filter_upwards [hconv] with ω hω
  exact hω.2

end JointNonVacuity

/-! ### Compiled Errata Disproofs (Standard Lean Axioms Only) -/

section ErrataDisproofs

/-- **Erratum 1 (`lem:bravo_2.1`, `icml2025.tex:826`)**: requiring `‖T(z_n) - z_0‖ ≤ ζ` only for
`n ≥ 1` (omitting `n = 0`) makes the quantitative bound false, even for a 1-Lipschitz contraction
`T z = -z` on `ℝ`, `e = 0`, and divergent square-summable step sizes `0 < α_k < 1`. -/
theorem erratum_bravo_2_1_missing_zero :
    ∃ (T : ℝ → ℝ) (α e z : ℕ → ℝ) (ζ : ℝ),
      (∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) ∧
      (Function.fixedPoints T).Nonempty ∧
      α 0 = 0 ∧ (∀ k ≥ 1, 0 < α k ∧ α k < 1) ∧ ¬ Summable α ∧ Summable (fun k ↦ α k ^ 2) ∧
      (∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1))) ∧
      e = 0 ∧ 0 ≤ ζ ∧
      (∀ n ≥ 1, ‖T (z n) - z 0‖ ≤ ζ) ∧
      ¬ (∀ n ≥ 1, ‖z n - T (z n)‖ ≤
          ζ * sigmaBound (tauClock α n) +
            ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) +
            2 * ‖e (n + 1)‖) := by
  let T : ℝ → ℝ := fun x ↦ -x
  let α : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | 1 => 99 / 100 | m + 2 => 1 / ((m : ℝ) + 3)
  let e : ℕ → ℝ := 0
  let z := Optimization.inexactKM T (fun k ↦ α (k + 1)) (fun k ↦ α (k + 1) • e (k + 1)) (1 : ℝ)
  refine ⟨T, α, e, z, 1,
    fun x y ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show T x - T y = -(x - y) by simp [T]; ring, abs_neg],
    ⟨0, by simp [T, Function.IsFixedPt]⟩, rfl, fun k hk ↦ ?_, ?_, ?_,
    fun k ↦ by simp [z, Optimization.inexactKM_succ]; ring, rfl, zero_le_one, ?_, ?_⟩
  · rcases k with _ | _ | m
    · omega
    · norm_num [α]
    · simp only [α]; constructor <;> [positivity; (rw [div_lt_one (by positivity)]; linarith)]
  · intro hs
    have hs' : Summable (fun m : ℕ ↦ 1 / ((m + 3 : ℕ) : ℝ)) :=
      ((summable_nat_add_iff 2).mpr hs).congr fun m ↦ by simp [α]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp hs')
  · rw [← summable_nat_add_iff 2]
    have h2 : Summable (fun m : ℕ ↦ 1 / ((m + 3 : ℕ) : ℝ) ^ (2 : ℝ)) :=
      (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)
    exact h2.congr fun m ↦ by simp [α]
  · have hz_range : ∀ n ≥ 1, -(49 / 50 : ℝ) ≤ z n ∧ z n ≤ 0 := by
      refine Nat.le_induction (by norm_num [z, Optimization.inexactKM_succ, T, α, e]) ?_
      intro n hn ⟨hlo, hhi⟩
      have hα_pos : 0 ≤ 1 - 2 * α (n + 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [α]
        have : (1 / ((m : ℝ) + 3)) ≤ 1 / 3 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
        linarith
      have hα_le1 : 1 - 2 * α (n + 1) ≤ 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [α]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 3) by positivity]
      have hz_eq : z (n + 1) = (1 - 2 * α (n + 1)) * z n := by
        simp [z, Optimization.inexactKM_succ, T, e]; ring
      rw [hz_eq]
      constructor
      · nlinarith
      · exact mul_nonpos_of_nonneg_of_nonpos hα_pos hhi
    intro n hn
    obtain ⟨hlo, hhi⟩ := hz_range n hn
    have hz0 : z 0 = 1 := rfl
    rw [Real.norm_eq_abs, hz0]
    dsimp only [T]
    rw [abs_of_nonpos (by linarith)]
    linarith
  · intro hforall
    have h1 := hforall 1 le_rfl
    have hz1 : z 1 = -(49 / 50 : ℝ) := by norm_num [z, Optimization.inexactKM_succ, T, α, e]
    simp only [hz1, T, e, Pi.zero_apply, norm_zero, mul_zero, zero_mul, sum_const_zero, add_zero,
      one_mul, Real.norm_eq_abs] at h1
    have hσ : sigmaBound (tauClock α 1) ≤ 1 := sigmaBound_le_one _
    have hτ1 : tauClock α 1 = 99 / 10000 := by
      simp [tauClock_succ, tauClock_zero, α]; norm_num
    rw [hτ1] at hσ
    norm_num at h1; linarith

/-- **Erratum 2 (`eq avg td update compact`, `icml2025.tex:666`)**: defining
`ε_{t+1}(s) ≐ 𝟙{s = S_t}(J_t - \bar{J}_π)` reverses the sign relative to `eq: avg td update`
(`icml2025.tex:647`) and contradicts `eq avg td update compact` even on the irreducible aperiodic
2-state MDP `(twoStatePi, twoStateTrans, twoStateRew)`. -/
theorem erratum_avg_td_compact_sign :
    let hP := isUnichain_mdpPolicyTransitionMatrix isProbDist_twoStatePi isProbDist_twoStateTrans
      (by simpa [twoStatePolicyMatrix_eq] using isIrreducible_twoStateP)
    let J_bar := policyAverageCost twoStateRew hP
    let S_seq : ℕ → (ℕ → Fin 2) → Fin 2 := fun t ω ↦ ω t
    let A_seq : ℕ → (ℕ → Fin 2) → Unit := fun _ _ ↦ ()
    let J₀ : (ℕ → Fin 2) → ℝ := fun _ ↦ 0
    let v₀ : (ℕ → Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 0
    let wrongErr : ℕ → (ℕ → Fin 2) → Fin 2 → ℝ := fun
      | 0 => 0
      | t + 1 => fun ω s ↦ if s = S_seq t ω then avgTDJ twoStateRew invStep S_seq A_seq J₀ t ω -
          J_bar else 0
    let ω₀ : ℕ → Fin 2 := fun _ ↦ 0
    (mdpPolicyTransitionMatrix twoStateTrans (Matrix.of twoStatePi)).IsIrreducible ∧
    (mdpPolicyTransitionMatrix twoStateTrans (Matrix.of twoStatePi)).IsAperiodic ∧
    IsMarkovChain shiftedPiLE (fun n ω ↦ twoStateEdgeSeq (n + 1) ω)
      (Matrix.rowStochastic.toKernel
        (isStochasticMatrix_augMatrix isProbDist_twoStatePi
          isProbDist_twoStateTrans).toRowStochastic)
      twoStateLaw ∧
    (∀ t ω, (twoStateEdgeSeq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω)) ∧
    avgTDV twoStateRew (skmStep 1) invStep S_seq A_seq J₀ v₀ 1 ω₀ 0 ≠
      skmIterate (tdUpdateOp twoStateRew J_bar twoStatePi twoStateTrans) (skmStep 1)
        twoStateEdgeSeq wrongErr v₀ 1 ω₀ 0 := by
  refine ⟨by simpa [twoStatePolicyMatrix_eq] using isIrreducible_twoStateP,
    by simpa [twoStatePolicyMatrix_eq] using isAperiodic_twoStateP,
    isMarkovChain_twoStateEdgeSeq, fun _ _ ↦ rfl, ?_⟩
  have hU := isUnichain_mdpPolicyTransitionMatrix isProbDist_twoStatePi isProbDist_twoStateTrans
    (by simpa [twoStatePolicyMatrix_eq] using isIrreducible_twoStateP)
  have hJbar : policyAverageCost twoStateRew hU = 1 / 2 := by
    rw [policyAverageCost_def, policyStationary_def]
    have hstat : hU.stationary = fun _ ↦ (1 / 2 : ℝ) := by
      symm
      refine hU.eq_stationary ⟨fun _ ↦ by norm_num, by simp⟩ ?_
      rw [twoStatePolicyMatrix_eq, isStationaryMeasure_iff]
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, twoStateP, Fin.sum_univ_two] <;> norm_num
    rw [hstat, Fin.sum_univ_two]
    simp [mdpPolicyCost_apply, twoStatePi, twoStateRew]
  simp [avgTDV_succ, skmIterate_succ, tdUpdateOp_apply, twoStateEdgeSeq, mkTwoStateEdge,
    twoStateRew, skmStep_succ, hJbar]
  norm_num

/-- **Erratum 3 (`τ_0 = 0` boundary, `icml2025.tex:1066, 1182, 1187, 1220, 1250, 1696`)**:
`eq:tau_n_def` yields `tauClock α 0 = 0`, falsifying the literal `n = 0` claims of `lem:xn_norm`,
`lem:v_norm`, `lem:M_norm_bound`, and `lem: M second moment` on the joint-domain witness
`(twoStateP, twoStateH, x₀ = 1, e₁ = 0, b = 1)`. -/
theorem erratum_tau0_boundary :
    let hU := isIrreducible_twoStateP.isUnichain isStochasticMatrix_twoStateP
    let α := skmStep 1
    let x := skmIterate twoStateH α witnessY (fun _ _ ↦ 0) (fun _ ↦ 1)
    let ν := poissonLift twoStateH hU.deviationMatrix
    let M := poissonMartingale twoStateP ν x witnessY
    (∀ ω : ℕ → Fin 2, ¬ ∃ C : ℝ, ∀ n : ℕ, ‖x n ω‖ ≤ C * tauClock α n) ∧
    (∀ ω : ℕ → Fin 2, ¬ ∃ ζ : ℝ, ∀ n : ℕ, ∀ y : Fin 2, ‖ν (x n ω) y‖ ≤ ζ * tauClock α n) ∧
    (¬ ∃ C : ℝ, ∀ n : ℕ, ∀ y : Fin 2, ∫ ω, ‖ν (x n ω) y‖ ∂twoStateLaw ≤ C * tauClock α n) ∧
    (¬ ∃ ζ : ℝ, ∀ᵐ ω ∂twoStateLaw, ∀ n : ℕ, ‖M (n + 1) ω‖ ≤ ζ * tauClock α n) ∧
    (¬ ∃ C : ℝ, ∀ n : ℕ, ∫ ω, ‖M (n + 1) ω‖ ^ 2 ∂twoStateLaw ≤ C ^ 2 * tauClock α n ^ 2) := by
  intro hU α x ν M
  have hν_nonzero : ∃ y : Fin 2, ν 1 y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpe := poissonLift_sub_markovLift hU twoStateH 1 0
    have hml : markovLift twoStateP (poissonLift twoStateH hU.deviationMatrix) 1 0 = 0 := by
      rw [markovLift_apply]
      exact Finset.sum_eq_zero fun y _ ↦ by
        rw [show poissonLift twoStateH hU.deviationMatrix 1 y = 0 from hall y, smul_zero]
    have hst : stationaryOp twoStateH hU.stationary 1 = 1 / 2 := by
      simp [stationaryOp_apply, stationary_twoStateP, Fin.sum_univ_two, twoStateH]; norm_num
    have h0 : poissonLift twoStateH hU.deviationMatrix 1 0 = 0 := hall 0
    rw [h0, hml, hst] at hpe
    norm_num [twoStateH] at hpe
  have hM1_not_ae_zero : ¬ (∀ᵐ ω ∂twoStateLaw, M 1 ω = 0) := by
    intro hM0
    have hpref : ∀ s₁ : Fin 2,
        0 < twoStateLaw {ω : ℕ → Fin 2 | ω 0 = 0 ∧ ω 1 = s₁} := fun s₁ ↦ by
      let w : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else s₁
      have heq : {ω : ℕ → Fin 2 | ω 0 = 0 ∧ ω 1 = s₁} =
          (fun (x : ℕ → Fin 2) (i : Fin 2) ↦ x i.1) ⁻¹' {w} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          Fin.forall_fin_two]; rfl
      have hmap : twoStateLaw ((fun (x : ℕ → Fin 2) (i : Fin 2) ↦ x i.1) ⁻¹' {w}) =
          (twoStateLaw.map fun (x : ℕ → Fin 2) (i : Fin 2) ↦ x i.1) {w} :=
        (Measure.map_apply (measurable_pi_iff.mpr fun (i : Fin 2) ↦ measurable_pi_apply i.1)
          (measurableSet_singleton w)).symm
      rw [heq, hmap, twoStateLaw,
        markovChainLaw_map_prefix_apply_singleton (Measure.dirac (0 : Fin 2)) twoStateKernel 1 w,
        Fin.prod_univ_one]
      have hP_pos : 0 < twoStateKernel 0 {s₁} := by
        rw [twoStateKernel, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_pos,
          ← NNReal.coe_pos, IsStochasticMatrix.coe_toRowStochastic_apply]
        fin_cases s₁ <;> norm_num [twoStateP]
      have hw0 : w 0 = 0 := rfl
      have hw1 : w 1 = s₁ := ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero
      simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hw0, hw1,
        MeasurableSpace.measurableSet_top, Measure.dirac_apply', Set.indicator_singleton,
        Pi.one_apply, Pi.single_eq_same, one_mul]
      exact hP_pos
    have hval : ∀ s₁ : Fin 2, ∃ ω : ℕ → Fin 2, ω 0 = 0 ∧ ω 1 = s₁ ∧ M 1 ω = 0 := fun s₁ ↦ by
      have hpos := hpref s₁
      by_contra hnone
      push Not at hnone
      have hsub : {ω : ℕ → Fin 2 | ω 0 = 0 ∧ ω 1 = s₁} ⊆ {ω | M 1 ω ≠ 0} :=
        fun ω ⟨h0, h1⟩ ↦ hnone ω h0 h1
      exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hM0))
    obtain ⟨ω₀, h00, h01, hMω0⟩ := hval 0
    obtain ⟨ω₁, h10, h11, hMω1⟩ := hval 1
    have he0 : ν 1 0 = markovLift twoStateP ν 1 0 := by
      have hm : M 1 ω₀ = ν 1 0 - markovLift twoStateP ν 1 0 := by
        simp [M, poissonMartingale_succ, witnessY, h00, h01, x]
      linarith [hm, hMω0]
    have he1 : ν 1 1 = markovLift twoStateP ν 1 0 := by
      have hm : M 1 ω₁ = ν 1 1 - markovLift twoStateP ν 1 0 := by
        simp [M, poissonMartingale_succ, witnessY, h10, h11, x]
      linarith [hm, hMω1]
    have hml : markovLift twoStateP ν 1 0 = ν 1 0 := by
      rw [markovLift_apply, Fin.sum_univ_two, show ν 1 1 = ν 1 0 by linarith]
      simp [twoStateP]; ring
    have hpe := poissonLift_sub_markovLift hU twoStateH 1 0
    have hst : stationaryOp twoStateH hU.stationary 1 = 1 / 2 := by
      simp [stationaryOp_apply, stationary_twoStateP, Fin.sum_univ_two, twoStateH]; norm_num
    change ν 1 0 - markovLift twoStateP ν 1 0 =
      twoStateH 1 0 - stationaryOp twoStateH hU.stationary 1 at hpe
    rw [hml, hst, sub_self] at hpe
    norm_num [twoStateH] at hpe
  refine ⟨fun ω ⟨C, hC⟩ ↦ by have h0 := hC 0; simp [x, tauClock_zero] at h0; linarith,
    fun ω ⟨ζ, hζ⟩ ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hν_nonzero
    have h0 := hζ 0 y
    simp only [x, skmIterate_zero, tauClock_zero, mul_zero, norm_le_zero_iff] at h0
    exact hy h0
  · rintro ⟨C, hC⟩
    obtain ⟨y, hy⟩ := hν_nonzero
    have h0 := hC 0 y
    simp only [x, skmIterate_zero, tauClock_zero, mul_zero, integral_const, probReal_univ,
      one_smul] at h0
    exact hy (norm_le_zero_iff.mp h0)
  · rintro ⟨ζ, hζ⟩
    exact hM1_not_ae_zero (hζ.mono fun ω hω ↦ by
      have h0 := hω 0
      simpa [tauClock_zero, norm_le_zero_iff] using h0)
  · rintro ⟨C, hC⟩
    have h0 := hC 0
    simp only [tauClock_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h0
    have hM_L2 : MemLp (M 1) 2 twoStateLaw :=
      memLp_poissonMartingale hU lipschitz_twoStateH α (memLp_const 1)
        (fun m ↦ (measurable_pi_apply m).aemeasurable) (fun _ _ ↦ MemLp.zero) 0
    have hM_int : Integrable (fun ω ↦ ‖M 1 ω‖ ^ 2) twoStateLaw := hM_L2.norm.integrable_sq
    have hM_ae0 : ∀ᵐ ω ∂twoStateLaw, ‖M 1 ω‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hM_int).mp (le_antisymm h0 (integral_nonneg fun _ ↦ sq_nonneg _))
    exact hM1_not_ae_zero (hM_ae0.mono fun ω hω ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end ErrataDisproofs

end Papers.arxiv_2409_19546
