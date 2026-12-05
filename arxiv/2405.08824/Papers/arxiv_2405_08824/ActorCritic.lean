module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2405_08824.BellmanOptimality
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Monte Carlo, Temporal Difference Learning, Policy Improvement, and Actor-Critic Algorithms

Formalizes Sections 2.3.1–2.3.3 (`MonteCarlo`, `TemporalDifference`, `PolicyImprovement`) and
Sections 2.4.1–2.4.2 (`CriticLosses`, `DeterministicPolicyGradient`, `PolyakModule`/`PolyakNormed`,
`ClippingAndOverestimation`) of `arXiv:2405.08824v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.FiniteHorizonMDP.monteCarloEstimate`,
  `Papers.arxiv_2405_08824.monteCarloEstimate_succ`,
  `Papers.arxiv_2405_08824.integral_monteCarloEstimate`,
  `Papers.arxiv_2405_08824.variance_monteCarloEstimate_le`,
  `Papers.arxiv_2405_08824.tendsto_monteCarloEstimate_prob`: Monte Carlo policy evaluation.
* `Papers.arxiv_2405_08824.td_policyValue_expectation`,
  `Papers.arxiv_2405_08824.td_policyValueReal_expectation`,
  `Papers.arxiv_2405_08824.FiniteHorizonMDP.tdBatchEstimate`,
  `Papers.arxiv_2405_08824.tdIncrementalStep`,
  `Papers.arxiv_2405_08824.tdBatchEstimate_succ_eq_tdIncrementalStep`: temporal difference.
* `Papers.arxiv_2405_08824.policy_improvement`,
  `Papers.arxiv_2405_08824.greedy_policy_improvement`,
  `Papers.arxiv_2405_08824.policyIteration_fixedPoint_isBellmanSolution`,
  `Papers.arxiv_2405_08824.policyIteration_fixedPoint_eq_valueFunction`,
  `Papers.arxiv_2405_08824.policyIteration_fixedPoint_isOptimalPolicy`: policy improvement.
* `Papers.arxiv_2405_08824.ddpgTarget`, `Papers.arxiv_2405_08824.ddpgBellmanLoss`,
  `Papers.arxiv_2405_08824.ddpgMinibatchLoss`, `Papers.arxiv_2405_08824.dpg_chain_rule`,
  `Papers.arxiv_2405_08824.sampledPolicyGradient`, `Papers.arxiv_2405_08824.polyakUpdate`,
  `Papers.arxiv_2405_08824.clipSymmetric`,
  `Papers.arxiv_2405_08824.thrun_schwartz_overestimation_bias`,
  `Papers.arxiv_2405_08824.exists_strict_overestimation_bias`,
  `Papers.arxiv_2405_08824.td3ClippedTwinTarget`,
  `Papers.arxiv_2405_08824.ddpgExplorationAction`,
  `Papers.arxiv_2405_08824.td3SmoothedTargetAction`,
  `Papers.arxiv_2405_08824.td3TwinMinibatchLoss`,
  `Papers.arxiv_2405_08824.ddpgStep`, `Papers.arxiv_2405_08824.ddpgRun`,
  `Papers.arxiv_2405_08824.td3Step`, `Papers.arxiv_2405_08824.td3Run`: DDPG and TD3
  actor-critic losses, target smoothing, delayed update recursions, and overestimation bias.

## Source correspondence

* Sections 2.3.1–2.3.3 (`main.tex` lines 555–645): Monte Carlo,
  TD, and policy improvement.
* Sections 2.4.1–2.4.2 (`main.tex` lines 646–797): DDPG and TD3 algorithms.

## Formalization Notes

* In Section 2.3.2 (`main.tex` lines 597, 602), defining `W_M^π(n, x)` in terms of
  `W_M^π(n + 1, ·)` (together with index mismatch `k` vs `n` and `m + 1` vs `M + 1`) disagrees
  algebraically with the incremental update `W_{M+1}^π(n, x) = W_M^π(n, x) + (1 / (M + 1)) * ...`
  whenever `W_{M+1}^π(n + 1, ·) ≠ W_M^π(n + 1, ·)` (`td_literal_update_counterexample`; repaired
  fixed-continuation identity `tdBatchEstimate_succ_eq_tdIncrementalStep` and difference identity
  `tdBatchEstimate_succ_diff_identity`).
* In Section 2.4.2 (`main.tex` line 779), the delayed-update guard
  `if t mod d` omits `= 0` (`t % d ≠ 0` under nonzero truthiness would invert the delay condition
  described on line 748 and skip every update when `d = 1`, `td3_delay_mod_one_counterexample`;
  also lines 746, 752, 776 misindex `s_t` or omit `(s_{i+1})` on `π^{θ^{π'}}`).
-/

public section

namespace Papers.arxiv_2405_08824

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private lemma fin_backwards_induction {N : ℕ} (P : Fin (N + 1) → Prop)
    (h_last : P (Fin.last N)) (h_step : ∀ n : Fin N, P n.succ → P n.castSucc)
    (m : Fin (N + 1)) : P m := by
  suffices ∀ k (m : Fin (N + 1)), N - (m : ℕ) = k → P m from this (N - (m : ℕ)) m rfl
  intro k; induction k with
  | zero => intro m hm; exact (Fin.ext (by simp; omega) : m = Fin.last N) ▸ h_last
  | succ k ih =>
    intro m hm; let n : Fin N := ⟨(m : ℕ), by omega⟩
    exact (Fin.ext rfl : m = n.castSucc) ▸ h_step n (ih n.succ (by simp [n]; omega))

private lemma empiricalMean_succ {K : ℕ} (hK : 0 < K) (g : ℕ → ℝ) :
    (1 / ((K + 1 : ℕ) : ℝ)) * (∑ m ∈ Finset.range (K + 1), g m) =
      (1 / (K : ℝ)) * (∑ m ∈ Finset.range K, g m) +
        (1 / ((K : ℝ) + 1)) * (g K - (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, g m) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  set avg := (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, g m
  have hsum : (∑ m ∈ Finset.range K, g m) = (K : ℝ) * avg := by
    dsimp [avg]; rw [← mul_assoc, mul_one_div_cancel hK_ne, one_mul]
  rw [hsum]; field_simp [hK1_ne]; ring

/-! ### Monte Carlo Policy Evaluation -/

section MonteCarlo
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Empirical Monte Carlo estimate `W_K^π(n, x) = (1 / K) ∑_{m=0}^{K-1} totalReturn π n (X^m)`. -/
noncomputable def FiniteHorizonMDP.monteCarloEstimate (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (K : ℕ) (samples : ℕ → Trajectory M.N E) : ℝ :=
  (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, M.totalReturn π n (samples m)
theorem monteCarloEstimate_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (K : ℕ) : M.monteCarloEstimate π n K = fun samples ↦
      (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, M.totalReturn π n (samples m) := by rfl
@[simp] theorem monteCarloEstimate_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (K : ℕ) (samples : ℕ → Trajectory M.N E) :
    M.monteCarloEstimate π n K samples =
      (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, M.totalReturn π n (samples m) := by rfl
/-- With `K = 1` sample trajectory, the Monte Carlo estimate equals its discounted return. -/
theorem monteCarloEstimate_one (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) (samples : ℕ → Trajectory M.N E) :
    M.monteCarloEstimate π n 1 samples = M.totalReturn π n (samples 0) := by simp
/-- Exact incremental update rule for the Monte Carlo estimator when `0 < K`. -/
theorem monteCarloEstimate_succ (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin (M.N + 1)) {K : ℕ} (hK : 0 < K) (samples : ℕ → Trajectory M.N E) :
    M.monteCarloEstimate π n (K + 1) samples = M.monteCarloEstimate π n K samples +
      (1 / ((K : ℝ) + 1)) * (M.totalReturn π n (samples K) - M.monteCarloEstimate π n K samples) :=
  empiricalMean_succ hK fun m ↦ M.totalReturn π n (samples m)

private def totalReturnBound (M : FiniteHorizonMDP E A) (C : ℝ) : ℝ :=
  (∑ k : Fin M.N, M.β ^ (k : ℕ) * max C 0) + M.β ^ M.N * max C 0

private lemma norm_totalReturn_le_bound (M : FiniteHorizonMDP E A) {C : ℝ}
    (hr : ∀ xa, |M.r xa| ≤ C) (hg : ∀ y, |M.g y| ≤ C)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (ω : Trajectory M.N E) :
    ‖M.totalReturn π n ω‖ ≤ totalReturnBound M C := by
  rw [Real.norm_eq_abs, totalReturn_apply]
  refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans
    (add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_))
  · split_ifs
    · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg (k : ℕ))]
      exact mul_le_mul_of_nonneg_left ((hr _).trans (le_max_left C 0)) (M.β_pow_nonneg _)
    · simp only [abs_zero]; exact mul_nonneg (M.β_pow_nonneg _) (le_max_right C 0)
  · rw [abs_mul, abs_of_nonneg (M.β_pow_nonneg M.N)]
    exact mul_le_mul_of_nonneg_left ((hg _).trans (le_max_left C 0)) (M.β_pow_nonneg _)

private lemma memLp_totalReturn_of_bounded (M : FiniteHorizonMDP E A) {C : ℝ}
    (hr : ∀ xa, |M.r xa| ≤ C) (hg : ∀ y, |M.g y| ≤ C)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) (p : ℝ≥0∞) :
    MemLp (M.totalReturn π n) p (M.condPathKernel π n x) :=
  MemLp.of_bound (measurable_totalReturn M π n).aestronglyMeasurable (totalReturnBound M C)
    (Eventually.of_forall fun ω ↦ norm_totalReturn_le_bound M hr hg π n ω)

/-- Unbiasedness of the Monte Carlo estimator: `𝔼[W_K^π(n, x)] = V_{n,π}(x)` for `K ≥ 1`. -/
theorem integral_monteCarloEstimate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : FiniteHorizonMDP E A)
    (hbnd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) {samples : ℕ → Ω → Trajectory M.N E}
    (hlaw : ∀ m : ℕ, HasLaw (samples m) (M.condPathKernel π n x) P) {K : ℕ} (hK : 1 ≤ K) :
    (∫ ω, M.monteCarloEstimate π n K (fun m ↦ samples m ω) ∂P) = M.policyValueReal π n x := by
  rcases hbnd with ⟨C, hr, hg⟩
  have hY_mem : ∀ m : ℕ, MemLp (fun ω ↦ M.totalReturn π n (samples m ω)) 1 P :=
    fun m ↦ (hlaw m).memLp_comp (memLp_totalReturn_of_bounded M hr hg π n x 1)
  have hexp : ∀ m : ℕ, (∫ ω, M.totalReturn π n (samples m ω) ∂P) = M.policyValueReal π n x :=
    fun m ↦ policyValueReal_apply M π n x ▸
      (hlaw m).integral_comp (measurable_totalReturn M π n).aestronglyMeasurable
  have hsum : ∀ m : ℕ, (∫ ω, ∑ i ∈ Finset.range m, M.totalReturn π n (samples i ω) ∂P) =
      (m : ℝ) * M.policyValueReal π n x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have hsi := (memLp_finsetSum' (Finset.range m)
        (f := fun i ω ↦ M.totalReturn π n (samples i ω)) fun i _ ↦ hY_mem i).integrable le_rfl
      have heq : (∑ i ∈ Finset.range m, fun ω ↦ M.totalReturn π n (samples i ω)) =
          fun ω ↦ ∑ i ∈ Finset.range m, M.totalReturn π n (samples i ω) := by ext ω; simp
      rw [integral_add (heq ▸ hsi) ((hY_mem m).integrable le_rfl), ih, hexp,
        Nat.cast_add, Nat.cast_one]; ring
  simp only [monteCarloEstimate_apply]; rw [integral_const_mul, hsum K, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- `L²` variance bound `Var[W_K^π(n, x)] ≤ B^2 / K` for pairwise independent trajectories. -/
theorem variance_monteCarloEstimate_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : FiniteHorizonMDP E A) {C : ℝ}
    (hr : ∀ xa, |M.r xa| ≤ C) (hg : ∀ y, |M.g y| ≤ C)
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) {samples : ℕ → Ω → Trajectory M.N E}
    (hlaw : ∀ m : ℕ, HasLaw (samples m) (M.condPathKernel π n x) P)
    (hindep : Pairwise fun i j ↦ IndepFun (samples i) (samples j) P) {K : ℕ} (hK : 1 ≤ K) :
    variance (fun ω ↦ M.monteCarloEstimate π n K (fun m ↦ samples m ω)) P ≤
      ((∑ k : Fin M.N, M.β ^ (k : ℕ) * max C 0) + M.β ^ M.N * max C 0) ^ 2 / (K : ℝ) := by
  let B : ℝ := totalReturnBound M C; let Y : ℕ → Ω → ℝ := fun m ω ↦ M.totalReturn π n (samples m ω)
  change variance (fun ω ↦ M.monteCarloEstimate π n K (fun m ↦ samples m ω)) P ≤ B ^ 2 / (K : ℝ)
  have hY_mem : ∀ m : ℕ, MemLp (Y m) 2 P :=
    fun m ↦ (hlaw m).memLp_comp (memLp_totalReturn_of_bounded M hr hg π n x 2)
  have hY_var : ∀ m : ℕ, variance (Y m) P ≤ B ^ 2 := fun m ↦
    (variance_le_expectation_sq (hY_mem m).aestronglyMeasurable).trans
      ((integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (Y m ω))
        (integrable_const (B ^ 2)) (Eventually.of_forall fun ω ↦ by
          have hb := norm_totalReturn_le_bound M hr hg π n (samples m ω)
          rw [Real.norm_eq_abs] at hb; exact sq_le_sq.mpr (hb.trans (le_abs_self B)))).trans
        (by simp))
  have hcov_off : ∀ {i j : ℕ}, i ≠ j → covariance (Y i) (Y j) P = 0 := fun {i j} hij ↦
    ((hindep hij).comp (measurable_totalReturn M π n)
      (measurable_totalReturn M π n)).covariance_eq_zero (hY_mem i) (hY_mem j)
  have heq : (fun ω ↦ M.monteCarloEstimate π n K (fun m ↦ samples m ω)) =
      fun ω ↦ (1 / (K : ℝ)) * ∑ m ∈ Finset.range K, Y m ω := by ext ω; simp [Y]
  rw [heq, variance_const_mul, variance_fun_sum' fun i _ ↦ hY_mem i]
  have hsum_cov : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, covariance (Y i) (Y j) P) =
      ∑ i ∈ Finset.range K, variance (Y i) P := Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hcov_off hji.symm) (fun h ↦ absurd hi h),
      covariance_self (hY_mem i).aemeasurable]
  have hsum_le : (∑ i ∈ Finset.range K, variance (Y i) P) ≤ (K : ℝ) * B ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hY_var i).trans_eq (by simp)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega); rw [hsum_cov]
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hK_pos.ne'])

/-- Weak-law-of-large-numbers convergence `W_K^π(n, x) → V_{n,π}(x)` in probability as `K → ∞`. -/
theorem tendsto_monteCarloEstimate_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : FiniteHorizonMDP E A)
    (hbnd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin (M.N + 1)) (x : E) {samples : ℕ → Ω → Trajectory M.N E}
    (hlaw : ∀ m : ℕ, HasLaw (samples m) (M.condPathKernel π n x) P)
    (hindep : Pairwise fun i j ↦ IndepFun (samples i) (samples j) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun K : ℕ ↦
      P {ω | ε ≤ |M.monteCarloEstimate π n K (fun m ↦ samples m ω) - M.policyValueReal π n x|})
      atTop (𝓝 0) := by
  rcases hbnd with ⟨C, hr, hg⟩; let B : ℝ := totalReturnBound M C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat (B ^ 2 / ε ^ 2)))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hW_mem : MemLp (fun ω ↦ M.monteCarloEstimate π n K (fun m ↦ samples m ω)) 2 P := by
    have hsum := memLp_finsetSum' (Finset.range K)
      (f := fun m ω ↦ M.totalReturn π n (samples m ω)) fun m _ ↦
        (hlaw m).memLp_comp (memLp_totalReturn_of_bounded M hr hg π n x 2)
    have heq : (fun ω ↦ M.monteCarloEstimate π n K (fun m ↦ samples m ω)) =
        fun ω ↦ (1 / (K : ℝ)) * (∑ m ∈ Finset.range K,
          fun ω' ↦ M.totalReturn π n (samples m ω')) ω := by ext ω; simp
    exact heq ▸ hsum.const_mul (1 / (K : ℝ))
  rw [← integral_monteCarloEstimate P M ⟨C, hr, hg⟩ π n x hlaw hK]
  refine (meas_ge_le_variance_div_sq hW_mem hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hvar := variance_monteCarloEstimate_le P M hr hg π n x hlaw hindep hK
  exact (show (B ^ 2 / (K : ℝ)) / ε ^ 2 = (B ^ 2 / ε ^ 2) / (K : ℝ) by ring) ▸
    div_le_div_of_nonneg_right hvar (sq_nonneg ε)
end MonteCarlo

/-! ### Temporal Difference Learning -/

section TemporalDifference
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

private lemma erealIntegral_const_add_of_lt_top {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) {V : α → EReal} (hV : Measurable V)
    (hV_lt : ∀ y, V y < ⊤) (hV_pos : (∫⁻ y, (V y).toENNReal ∂μ) < ⊤) :
    erealIntegral μ (fun y ↦ (c : EReal) + V y) = (c : EReal) + erealIntegral μ V := by
  let S : Set α := {y | V y = ⊥}; have hS : MeasurableSet S := hV (MeasurableSet.singleton ⊥)
  by_cases hμS : μ S = 0
  · have hae_coe : V =ᵐ[μ] fun y ↦ ((V y).toReal : EReal) :=
      (ae_iff.mpr (by simpa [S] using hμS)).mono fun y hy ↦ (EReal.coe_toReal (hV_lt y).ne hy).symm
    have hae_add : (fun y ↦ (c : EReal) + V y) =ᵐ[μ] fun y ↦ ((c + (V y).toReal : ℝ) : EReal) :=
      hae_coe.mono fun y hy ↦ by dsimp only at hy ⊢; (conv_lhs => rw [hy]); rw [← EReal.coe_add]
    have hfin_real : (∫⁻ y, ENNReal.ofReal (max (V y).toReal 0) ∂μ) < ⊤ :=
      (lintegral_mono fun y ↦ by
        cases hVy : V y with
        | bot => simp
        | top => exact absurd hVy (hV_lt y).ne
        | coe r =>
          simp only [EReal.toReal_coe, EReal.real_coe_toENNReal]
          rcases le_total 0 r with hr | hr <;> simp [hr, ENNReal.ofReal_of_nonpos]).trans_lt hV_pos
    rw [erealIntegral_congr_ae hae_add, erealIntegral_congr_ae hae_coe,
      erealIntegral_const_add μ c hV.ereal_toReal hfin_real]
  · have hbot_top : ∀ {W : α → EReal}, (∀ y ∈ S, W y = ⊥) →
        (∫⁻ y, (-W y).toENNReal ∂μ) = ⊤ := fun {W} hW ↦ top_le_iff.mp <|
      ((ENNReal.top_mul hμS).symm.trans (setLIntegral_const S ⊤).symm).trans_le
        ((setLIntegral_mono' hS fun y hy ↦ by simp [hW y hy]).trans
          (lintegral_mono' Measure.restrict_le_self le_rfl))
    rw [erealIntegral_def, hbot_top (W := fun y ↦ (c : EReal) + V y)
        (fun y hy ↦ by have hy' : V y = ⊥ := hy; simp [hy']),
      erealIntegral_def, hbot_top (W := V) (fun _ hy ↦ hy)]; simp [EReal.sub_top]

private lemma lintegral_policyValue_toENNReal_lt_top (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    (∫⁻ x', (M.policyValue π n.succ x').toENNReal ∂(M.p (x, π n x))) < ⊤ := by
  have hpoint : ∀ x' : E, (M.policyValue π n.succ x').toENNReal ≤
      ∫⁻ ω, ENNReal.ofReal (M.posTotalReturn π n.succ ω) ∂(M.condPathKernel π n.succ x') :=
    fun x' ↦ by
      rw [policyValue_apply, erealIntegral_def]
      let a := ∫⁻ ω, (M.totalReturn π n.succ ω : EReal).toENNReal ∂(M.condPathKernel π n.succ x')
      let b := ∫⁻ ω, (-(M.totalReturn π n.succ ω : EReal)).toENNReal
        ∂(M.condPathKernel π n.succ x')
      have hsub : (a : EReal) - (b : EReal) ≤ (a : EReal) := by
        rw [sub_eq_add_neg]; conv_rhs => rw [← add_zero (a : EReal)]
        exact add_le_add le_rfl (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg b))
      refine (EReal.toENNReal_le_toENNReal hsub).trans (EReal.toENNReal_coe.le.trans ?_)
      exact lintegral_mono fun ω ↦ by
        rw [EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_le_ofReal (totalReturn_le_posTotalReturn M π n.succ ω)
  have hsplice : ∀ ω : Trajectory M.N E, M.posTotalReturn π n.succ ω ≤
      M.posTotalReturn π n.castSucc (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i) := fun ω ↦ by
    rw [posTotalReturn_apply, posTotalReturn_apply]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (by simp [Nat.not_le.mpr n.isLt])
    by_cases hsk : (n.succ : ℕ) ≤ (k : ℕ)
    · have h1 : (n.castSucc : ℕ) ≤ (k : ℕ) := by simp [Fin.val_castSucc, Fin.val_succ] at *; omega
      have h2 : ¬ ((k.castSucc : ℕ) ≤ (n : ℕ)) := by
        simp [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp only [hsk, h1, h2, ↓reduceIte, le_rfl]
    · simp only [hsk, ↓reduceIte]; by_cases h1 : (n.castSucc : ℕ) ≤ (k : ℕ)
      · simp only [h1, ↓reduceIte]; exact mul_nonneg (M.β_pow_nonneg _) (posReward_nonneg M _)
      · simp only [h1, ↓reduceIte, le_rfl]
  refine ((lintegral_mono fun x' ↦ (hpoint x').trans
      (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hsplice ω))).trans_eq
    (lintegral_condPathKernel_castSucc M π n x
      (measurable_posTotalReturn M π n.castSucc).ennreal_ofReal).symm).trans_lt ?_
  exact (le_iSup (fun π' : Policy M.N E A ↦ ∫⁻ ω,
    ENNReal.ofReal (M.posTotalReturn π' n.castSucc ω) ∂(M.condPathKernel π' n.castSucc x))
    π).trans_lt ((isUpperRewardIntegrable_iff M).mp hA n.castSucc x)

/-- One-step temporal difference expectation identity in `EReal` under `(A_N)`. -/
theorem td_policyValue_expectation (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    M.policyValue π n.castSucc x =
      erealIntegral (M.condPathKernel π n.castSucc x) (fun ω ↦
        ((M.β ^ (n : ℕ) * M.r (ω n.castSucc, π n (ω n.castSucc)) : ℝ) : EReal) +
          M.policyValue π n.succ (ω n.succ)) := by
  let c : ℝ := M.β ^ (n : ℕ) * M.r (x, π n x); let V : E → EReal := M.policyValue π n.succ
  have hV_meas : Measurable V := measurable_policyValue M π n.succ
  let G : Trajectory M.N E → EReal := fun ω ↦
    ((M.β ^ (n : ℕ) * M.r (ω n.castSucc, π n (ω n.castSucc)) : ℝ) : EReal) + V (ω n.succ)
  have hG_meas : Measurable G := ((measurable_const.mul (M.measurable_r.comp
    ((measurable_pi_apply n.castSucc).prodMk ((π n).measurable.comp
      (measurable_pi_apply _))))).coe_real_ereal).add (hV_meas.comp (measurable_pi_apply _))
  have hpart : ∀ {ψ : EReal → ℝ≥0∞}, Measurable ψ →
      (∫⁻ ω, ψ (G ω) ∂(M.condPathKernel π n.castSucc x)) =
        ∫⁻ x', ψ ((c : EReal) + V x') ∂(M.p (x, π n x)) := fun {ψ} hψ ↦ by
    rw [lintegral_condPathKernel_castSucc M π n x (F := fun ω ↦ ψ (G ω)) (hψ.comp hG_meas)]
    refine lintegral_congr fun x' ↦ ?_
    have hsplice : ∀ ω : Trajectory M.N E,
        ψ (G (fun i ↦ if (i : ℕ) ≤ (n : ℕ) then x else ω i)) =
          ψ ((c : EReal) + V (stateProj n.succ ω)) := fun ω ↦ by simp [G, c]
    simp_rw [hsplice]; have hφ : Measurable (fun y : E ↦ ψ ((c : EReal) + V y)) :=
      hψ.comp (measurable_const.add hV_meas)
    rw [← lintegral_map hφ (measurable_stateProj n.succ),
      map_stateProj_condPathKernel M π n.succ x', lintegral_dirac' x' hφ]
  have hdisint : erealIntegral (M.condPathKernel π n.castSucc x) G =
      erealIntegral (M.p (x, π n x)) (fun x' ↦ (c : EReal) + V x') := by
    rw [erealIntegral_def, erealIntegral_def, hpart (ψ := EReal.toENNReal)
      measurable_id.ereal_toENNReal,
      hpart (ψ := fun z ↦ (-z).toENNReal) EReal.neg_strictAnti.antitone.measurable.ereal_toENNReal]
  rw [hdisint, erealIntegral_const_add_of_lt_top (M.p (x, π n x)) c hV_meas
      (policyValue_lt_top M hA π n.succ) (lintegral_policyValue_toENNReal_lt_top M hA π n x),
    reward_iteration M hA π n x]

/-- Real-valued one-step temporal difference expectation identity under bounded rewards. -/
theorem td_policyValueReal_expectation (M : FiniteHorizonMDP E A)
    (hbnd : ∃ C : ℝ, (∀ xa, |M.r xa| ≤ C) ∧ (∀ y, |M.g y| ≤ C))
    (π : Policy M.N E A) (n : Fin M.N) (x : E) :
    M.policyValueReal π n.castSucc x =
      ∫ ω, (M.β ^ (n : ℕ) * M.r (ω n.castSucc, π n (ω n.castSucc)) +
        M.policyValueReal π n.succ (ω n.succ)) ∂(M.condPathKernel π n.castSucc x) := by
  rcases hbnd with ⟨C, hr, hg⟩; let B : ℝ := totalReturnBound M C
  have hA : M.IsUpperRewardIntegrable := isUpperRewardIntegrable_of_boundedAbove M
    ⟨C, C, fun xa ↦ (le_abs_self _).trans (hr xa), fun y ↦ (le_abs_self _).trans (hg y)⟩
  have hV_meas : Measurable (M.policyValueReal π n.succ) :=
    (funext fun y ↦ by rw [← coe_policyValueReal_of_bounded M ⟨C, hr, hg⟩ π n.succ y,
      EReal.toReal_coe] : M.policyValueReal π n.succ = fun y ↦ (M.policyValue π n.succ y).toReal) ▸
      (measurable_policyValue M π n.succ).ereal_toReal
  have hV_bound : ∀ y : E, ‖M.policyValueReal π n.succ y‖ ≤ B := fun y ↦
    policyValueReal_apply M π n.succ y ▸ (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const B)
        (Eventually.of_forall fun ω ↦ norm_totalReturn_le_bound M hr hg π n.succ ω)).trans
        (by simp))
  let f : Trajectory M.N E → ℝ := fun ω ↦
    M.β ^ (n : ℕ) * M.r (ω n.castSucc, π n (ω n.castSucc)) + M.policyValueReal π n.succ (ω n.succ)
  have hf_meas : Measurable f := (measurable_const.mul (M.measurable_r.comp
    ((measurable_pi_apply n.castSucc).prodMk ((π n).measurable.comp
      (measurable_pi_apply n.castSucc))))).add (hV_meas.comp (measurable_pi_apply n.succ))
  have hf_int : Integrable f (M.condPathKernel π n.castSucc x) := by
    refine (MemLp.of_bound hf_meas.aestronglyMeasurable (M.β ^ (n : ℕ) * max C 0 + B)
      (Eventually.of_forall fun ω ↦
        (norm_add_le _ _).trans (add_le_add ?_ (hV_bound _)))).integrable le_rfl
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.β_pow_nonneg (n : ℕ))]
    exact mul_le_mul_of_nonneg_left ((hr _).trans (le_max_left C 0)) (M.β_pow_nonneg (n : ℕ))
  apply EReal.coe_injective
  rw [coe_policyValueReal_of_bounded M ⟨C, hr, hg⟩ π n.castSucc x,
    ← erealIntegral_coe_of_integrable hf_int, td_policyValue_expectation M hA π n x]
  congr with ω; rw [EReal.coe_add, coe_policyValueReal_of_bounded M ⟨C, hr, hg⟩ π n.succ (ω n.succ)]

/-- Empirical `K`-sample temporal difference batch estimate. -/
noncomputable def FiniteHorizonMDP.tdBatchEstimate (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin M.N) (WNext : E → ℝ) (K : ℕ)
    (samples : ℕ → Trajectory M.N E) : ℝ :=
  (1 / (K : ℝ)) * ∑ m ∈ Finset.range K,
    (M.β ^ (n : ℕ) * M.r (samples m n.castSucc, π n (samples m n.castSucc)) +
      WNext (samples m n.succ))
theorem tdBatchEstimate_def (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (WNext : E → ℝ) (K : ℕ) : M.tdBatchEstimate π n WNext K = fun samples ↦
      (1 / (K : ℝ)) * ∑ m ∈ Finset.range K,
        (M.β ^ (n : ℕ) * M.r (samples m n.castSucc, π n (samples m n.castSucc)) +
          WNext (samples m n.succ)) := by rfl
@[simp] theorem tdBatchEstimate_apply (M : FiniteHorizonMDP E A) (π : Policy M.N E A)
    (n : Fin M.N) (WNext : E → ℝ) (K : ℕ) (samples : ℕ → Trajectory M.N E) :
    M.tdBatchEstimate π n WNext K samples =
      (1 / (K : ℝ)) * ∑ m ∈ Finset.range K,
        (M.β ^ (n : ℕ) * M.r (samples m n.castSucc, π n (samples m n.castSucc)) +
          WNext (samples m n.succ)) := by rfl
/-- Single-step incremental TD(0) update `W + (1 / (K + 1)) * (rStep + WNext - W)`. -/
noncomputable def tdIncrementalStep (W : ℝ) (K : ℕ) (rStep WNext : ℝ) : ℝ :=
  W + (1 / ((K : ℝ) + 1)) * (rStep + WNext - W)
theorem tdIncrementalStep_def (W : ℝ) (K : ℕ) (rStep : ℝ) :
    tdIncrementalStep W K rStep = fun WNext ↦
      W + (1 / ((K : ℝ) + 1)) * (rStep + WNext - W) := by rfl
@[simp] theorem tdIncrementalStep_apply (W : ℝ) (K : ℕ) (rStep WNext : ℝ) :
    tdIncrementalStep W K rStep WNext = W + (1 / ((K : ℝ) + 1)) * (rStep + WNext - W) := by rfl
/-- Equivalence between the `(K + 1)`-sample TD average and `tdIncrementalStep` for `0 < K`. -/
theorem tdBatchEstimate_succ_eq_tdIncrementalStep (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin M.N) (WNext : E → ℝ) {K : ℕ} (hK : 0 < K)
    (samples : ℕ → Trajectory M.N E) :
    M.tdBatchEstimate π n WNext (K + 1) samples =
      tdIncrementalStep (M.tdBatchEstimate π n WNext K samples) K
        (M.β ^ (n : ℕ) * M.r (samples K n.castSucc, π n (samples K n.castSucc)))
        (WNext (samples K n.succ)) :=
  empiricalMean_succ hK fun m ↦ M.β ^ (n : ℕ) * M.r (samples m n.castSucc,
    π n (samples m n.castSucc)) + WNext (samples m n.succ)

/-- Exact `(K + 1)`-sample TD batch identity when the bootstrapped continuation estimator shifts
from `WNext` to `WNext'` across the update (`0 < K`). -/
theorem tdBatchEstimate_succ_diff_identity (M : FiniteHorizonMDP E A)
    (π : Policy M.N E A) (n : Fin M.N) (WNext WNext' : E → ℝ) {K : ℕ} (hK : 0 < K)
    (samples : ℕ → Trajectory M.N E) :
    M.tdBatchEstimate π n WNext' (K + 1) samples =
      tdIncrementalStep (M.tdBatchEstimate π n WNext K samples) K
        (M.β ^ (n : ℕ) * M.r (samples K n.castSucc, π n (samples K n.castSucc)))
        (WNext' (samples K n.succ)) +
      (1 / ((K : ℝ) + 1)) * ∑ m ∈ Finset.range K,
        (WNext' (samples m n.succ) - WNext (samples m n.succ)) := by
  rw [tdBatchEstimate_succ_eq_tdIncrementalStep M π n WNext' hK samples,
    tdIncrementalStep_apply, tdIncrementalStep_apply, tdBatchEstimate_apply, tdBatchEstimate_apply]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  field_simp [hK_ne, hK1_ne]
  ring

/-- Counterexample showing that when `W_2(n + 1, ·) ≠ W_1(n + 1, ·)` on a two-step MDP, the
literal `main.tex` line 602 update rule holding `W_1(n + 1, ·)` inside the step disagrees with the
definition of `W_2(n, x)` at line 597. -/
theorem td_literal_update_counterexample :
    ∃ (M : FiniteHorizonMDP (Fin 2) Unit) (_hN : M.N = 2) (π : Policy M.N (Fin 2) Unit)
      (samples : ℕ → Trajectory M.N (Fin 2)),
      let n0 : Fin M.N := ⟨0, by omega⟩
      let n1 : Fin M.N := ⟨1, by omega⟩
      let W₁ : Fin 2 → ℝ := fun _ ↦
        M.tdBatchEstimate π n1 (fun x' ↦ M.β ^ M.N * M.g x') 1 samples
      let W₂ : Fin 2 → ℝ := fun _ ↦
        M.tdBatchEstimate π n1 (fun x' ↦ M.β ^ M.N * M.g x') 2 samples
      M.tdBatchEstimate π n0 W₂ 2 samples ≠
        tdIncrementalStep (M.tdBatchEstimate π n0 W₁ 1 samples) 1
          (M.β ^ (0 : ℕ) * M.r (samples 1 n0.castSucc, π n0 (samples 1 n0.castSucc)))
          (W₁ (samples 1 n0.succ)) := by
  let M : FiniteHorizonMDP (Fin 2) Unit :=
    { N := 2
      p := Kernel.deterministic (fun q : Fin 2 × Unit ↦ q.1) measurable_fst
      isMarkov_p := inferInstance
      p₀ := Measure.dirac 0
      isProb_p₀ := inferInstance
      r := fun _ ↦ 0
      measurable_r := measurable_const
      β := 1
      β_pos := zero_lt_one
      β_le_one := le_rfl
      g := fun x ↦ if x = 0 then 0 else 2
      measurable_g := measurable_of_countable _ }
  let π : Policy M.N (Fin 2) Unit := Policy.const M.N ()
  let samples : ℕ → Trajectory M.N (Fin 2) := fun m i ↦
    if m = 0 then 0 else if i.val = 2 then 1 else 0
  refine ⟨M, rfl, π, samples, ?_⟩
  dsimp only
  simp [FiniteHorizonMDP.tdBatchEstimate, tdIncrementalStep, M, samples]
  norm_num [Finset.sum_range_succ]

end TemporalDifference

/-! ### Policy Improvement and Policy Iteration Optimality -/

section PolicyImprovement
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

/-- Policy Improvement Theorem: `V_{n,π} ≤ Q^π(·, f_n'(·))` implies `V_{n,π} ≤ V_{n,π'}`. -/
theorem policy_improvement (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    {π π' : Policy M.N E A}
    (himp : ∀ (n : Fin M.N) (x : E),
      M.policyValue π n.castSucc x ≤ M.policyQ π n.castSucc x (π' n x))
    (n : Fin (M.N + 1)) (x : E) : M.policyValue π n x ≤ M.policyValue π' n x := by
  refine fin_backwards_induction
    (fun m ↦ ∀ y : E, M.policyValue π m y ≤ M.policyValue π' m y) ?_ ?_ n x
  · intro y; rw [policyValue_last, policyValue_last]
  · intro m ih y
    exact (himp m y).trans (((policyQ_castSucc_eq_bellmanActionValue M hA π m y (π' m y)).trans_le
      (bellmanActionValue_mono M ih m y (π' m y))).trans_eq
      (reward_iteration_eq_bellmanActionValue M hA π' m y).symm)

/-- Greedy Policy Improvement: maximizing `Q^π(n, x, ·)` implies `V_{n,π} ≤ V_{n,π'}`. -/
theorem greedy_policy_improvement (M : FiniteHorizonMDP E A) (hA : M.IsUpperRewardIntegrable)
    {π π' : Policy M.N E A}
    (hgreedy : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyQ π n.castSucc x (π' n x))
    (n : Fin (M.N + 1)) (x : E) : M.policyValue π n x ≤ M.policyValue π' n x :=
  policy_improvement M hA
    (fun m y ↦ (policyQ_self_eq_policyValue M π m y).symm.trans_le (hgreedy m y (π m y))) n x

private lemma isBellmanMaximizer_of_policyQ_le_policyValue (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {π : Policy M.N E A}
    (hfix : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyValue π n.castSucc x) (n : Fin M.N) :
    M.IsBellmanMaximizer (M.policyValue π n.succ) n (π n) :=
  (isBellmanMaximizer_iff M (M.policyValue π n.succ) n (π n)).mpr fun x a ↦ by
    rw [← policyQ_castSucc_eq_bellmanActionValue M hA π n x a,
      ← reward_iteration_eq_bellmanActionValue M hA π n x]; exact hfix n x a

/-- Under `(A_N)`, `Q^π ≤ V_{·,π}` implies `M.policyValue π` solves the Bellman equation. -/
theorem policyIteration_fixedPoint_isBellmanSolution (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {π : Policy M.N E A}
    (hfix : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyValue π n.castSucc x) :
    M.IsBellmanSolution (M.policyValue π) :=
  (isBellmanSolution_iff M _).mpr ⟨measurable_policyValue M π, policyValue_last M π, fun n x ↦
    (reward_iteration_eq_bellmanActionValue M hA π n x).trans
      (bellmanActionValue_eq_bellmanOp_of_isBellmanMaximizer M
        (isBellmanMaximizer_of_policyQ_le_policyValue M hA hfix n) x)⟩

/-- Under `(A_N)`, `Q^π(n, x, a) ≤ V_{n,π}(x)` implies `V_{n,π}(x) = V_n(x)` for all `n` and `x`. -/
theorem policyIteration_fixedPoint_eq_valueFunction (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {π : Policy M.N E A}
    (hfix : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyValue π n.castSucc x)
    (n : Fin (M.N + 1)) (x : E) : M.policyValue π n x = M.valueFunction n x :=
  ((verification_eq_and_optimal M hA (policyIteration_fixedPoint_isBellmanSolution M hA hfix)
    (isBellmanMaximizer_of_policyQ_le_policyValue M hA hfix)).2.1 n x).symm

/-- Under `(A_N)`, any policy `π` with `Q^π(n, x, a) ≤ V_{n,π}(x)` for all `n, x, a` is optimal. -/
theorem policyIteration_fixedPoint_isOptimalPolicy (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {π : Policy M.N E A}
    (hfix : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyValue π n.castSucc x) : M.IsOptimalPolicy π :=
  (verification_eq_and_optimal M hA (policyIteration_fixedPoint_isBellmanSolution M hA hfix)
    (isBellmanMaximizer_of_policyQ_le_policyValue M hA hfix)).2.2

/-- When greedy policy improvement from `π` produces `π' = π`, `π` is optimal under `(A_N)`. -/
theorem greedy_fixedPoint_isOptimalPolicy (M : FiniteHorizonMDP E A)
    (hA : M.IsUpperRewardIntegrable) {π π' : Policy M.N E A}
    (hgreedy : ∀ (n : Fin M.N) (x : E) (a : A),
      M.policyQ π n.castSucc x a ≤ M.policyQ π n.castSucc x (π' n x)) (heq : π' = π) :
    M.IsOptimalPolicy π := by
  rw [heq] at hgreedy
  exact policyIteration_fixedPoint_isOptimalPolicy M hA fun n x a ↦
    (hgreedy n x a).trans_eq (policyQ_self_eq_policyValue M π n x)
end PolicyImprovement

/-! ### DDPG and TD3 Actor-Critic Foundations -/

section CriticLosses
variable {S Act : Type*}

/-- DDPG Bellman target `y = r + β * QTarget(sNext, πTarget(sNext))`. -/
def ddpgTarget (r β : ℝ) (QTarget : S → Act → ℝ) (πTarget : S → Act) (sNext : S) : ℝ :=
  r + β * QTarget sNext (πTarget sNext)
theorem ddpgTarget_def (r β : ℝ) (QTarget : S → Act → ℝ) (πTarget : S → Act) :
    ddpgTarget r β QTarget πTarget = fun sNext ↦ r + β * QTarget sNext (πTarget sNext) := by rfl
@[simp] theorem ddpgTarget_apply (r β : ℝ) (QTarget : S → Act → ℝ) (πTarget : S → Act)
    (sNext : S) :
    ddpgTarget r β QTarget πTarget sNext = r + β * QTarget sNext (πTarget sNext) := by rfl

/-- Expected squared Bellman critic loss over a transition measure `μ` on `S × S`. -/
noncomputable def ddpgBellmanLoss [MeasurableSpace S] (μ : Measure (S × S))
    (r : S × Act → ℝ) (β : ℝ) (Q QTarget : S → Act → ℝ) (π πTarget : S → Act) : ℝ :=
  ∫ p, (Q p.1 (π p.1) - ddpgTarget (r (p.1, π p.1)) β QTarget πTarget p.2) ^ 2 ∂μ
theorem ddpgBellmanLoss_def [MeasurableSpace S] (μ : Measure (S × S))
    (r : S × Act → ℝ) (β : ℝ) (Q QTarget : S → Act → ℝ) (π : S → Act) :
    ddpgBellmanLoss μ r β Q QTarget π = fun πTarget ↦
      ∫ p, (Q p.1 (π p.1) - ddpgTarget (r (p.1, π p.1)) β QTarget πTarget p.2) ^ 2 ∂μ := by rfl
@[simp] theorem ddpgBellmanLoss_apply [MeasurableSpace S] (μ : Measure (S × S))
    (r : S × Act → ℝ) (β : ℝ) (Q QTarget : S → Act → ℝ) (π πTarget : S → Act) :
    ddpgBellmanLoss μ r β Q QTarget π πTarget =
      ∫ p, (Q p.1 (π p.1) - ddpgTarget (r (p.1, π p.1)) β QTarget πTarget p.2) ^ 2 ∂μ := by rfl
/-- Nonnegativity of the population Bellman critic loss `ddpgBellmanLoss`. -/
theorem ddpgBellmanLoss_nonneg [MeasurableSpace S] (μ : Measure (S × S))
    (r : S × Act → ℝ) (β : ℝ) (Q QTarget : S → Act → ℝ) (π πTarget : S → Act) :
    0 ≤ ddpgBellmanLoss μ r β Q QTarget π πTarget :=
  ddpgBellmanLoss_apply μ r β Q QTarget π πTarget ▸ integral_nonneg fun _ ↦ sq_nonneg _

/-- Minibatch mean-squared critic loss `(1 / K) ∑_{i=0}^{K-1} (y_i - Q(s_i, a_i))^2`. -/
noncomputable def ddpgMinibatchLoss (Q : S → Act → ℝ) (K : ℕ)
    (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, (y i - Q (s i) (a i)) ^ 2
theorem ddpgMinibatchLoss_def (Q : S → Act → ℝ) (K : ℕ) : ddpgMinibatchLoss Q K = fun s a y ↦
    (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, (y i - Q (s i) (a i)) ^ 2 := by rfl
@[simp] theorem ddpgMinibatchLoss_apply (Q : S → Act → ℝ) (K : ℕ) (s : ℕ → S) (a : ℕ → Act)
    (y : ℕ → ℝ) : ddpgMinibatchLoss Q K s a y =
      (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, (y i - Q (s i) (a i)) ^ 2 := by rfl
/-- Nonnegativity of the minibatch critic loss `ddpgMinibatchLoss`. -/
theorem ddpgMinibatchLoss_nonneg (Q : S → Act → ℝ) (K : ℕ) (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) :
    0 ≤ ddpgMinibatchLoss Q K s a y :=
  ddpgMinibatchLoss_apply Q K s a y ▸
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- For `0 < K`, `ddpgMinibatchLoss Q K s a y = 0` iff `Q(s_i, a_i) = y_i` for all `i < K`. -/
theorem ddpgMinibatchLoss_eq_zero_iff (Q : S → Act → ℝ) {K : ℕ} (hK : 0 < K)
    (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) :
    ddpgMinibatchLoss Q K s a y = 0 ↔ ∀ i < K, Q (s i) (a i) = y i := by
  have hK_pos : (0 : ℝ) < 1 / (K : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hK)
  rw [ddpgMinibatchLoss_apply, mul_eq_zero, or_iff_right hK_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i hi ↦ by linarith [sq_eq_zero_iff.mp (h i (Finset.mem_range.mpr hi))],
    fun h i hi ↦ by rw [h i (Finset.mem_range.mp hi), sub_self]; ring⟩

/-- TD3 clipped twin critic target `y = r + β * min(Q₁(sNext, aTilde), Q₂(sNext, aTilde))`. -/
def td3ClippedTwinTarget (r β : ℝ) (Q₁ Q₂ : S → Act → ℝ) (sNext : S) (aTilde : Act) : ℝ :=
  r + β * min (Q₁ sNext aTilde) (Q₂ sNext aTilde)
theorem td3ClippedTwinTarget_def (r β : ℝ) (Q₁ Q₂ : S → Act → ℝ) :
    td3ClippedTwinTarget r β Q₁ Q₂ = fun sNext aTilde ↦
      r + β * min (Q₁ sNext aTilde) (Q₂ sNext aTilde) := by rfl
@[simp] theorem td3ClippedTwinTarget_apply (r β : ℝ) (Q₁ Q₂ : S → Act → ℝ) (sNext : S)
    (aTilde : Act) : td3ClippedTwinTarget r β Q₁ Q₂ sNext aTilde =
      r + β * min (Q₁ sNext aTilde) (Q₂ sNext aTilde) := by rfl
/-- For `0 ≤ β`, `td3ClippedTwinTarget` never exceeds the single-critic target formed from `Q₁`. -/
theorem td3ClippedTwinTarget_le_left (r : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (Q₁ Q₂ : S → Act → ℝ) (sNext : S) (aTilde : Act) :
    td3ClippedTwinTarget r β Q₁ Q₂ sNext aTilde ≤ r + β * Q₁ sNext aTilde :=
  td3ClippedTwinTarget_apply r β Q₁ Q₂ sNext aTilde ▸
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ)
/-- For `0 ≤ β`, `td3ClippedTwinTarget` never exceeds the single-critic target formed from `Q₂`. -/
theorem td3ClippedTwinTarget_le_right (r : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (Q₁ Q₂ : S → Act → ℝ) (sNext : S) (aTilde : Act) :
    td3ClippedTwinTarget r β Q₁ Q₂ sNext aTilde ≤ r + β * Q₂ sNext aTilde :=
  td3ClippedTwinTarget_apply r β Q₁ Q₂ sNext aTilde ▸
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ)
/-- Evaluating `td3ClippedTwinTarget` at `πTarget sNext` upper-bounds it by both `ddpgTarget`s. -/
theorem td3ClippedTwinTarget_le_ddpgTarget (r : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (Q₁ Q₂ : S → Act → ℝ) (πTarget : S → Act) (sNext : S) :
    td3ClippedTwinTarget r β Q₁ Q₂ sNext (πTarget sNext) ≤ ddpgTarget r β Q₁ πTarget sNext ∧
      td3ClippedTwinTarget r β Q₁ Q₂ sNext (πTarget sNext) ≤ ddpgTarget r β Q₂ πTarget sNext :=
  ⟨td3ClippedTwinTarget_le_left r hβ Q₁ Q₂ sNext (πTarget sNext),
   td3ClippedTwinTarget_le_right r hβ Q₁ Q₂ sNext (πTarget sNext)⟩
end CriticLosses

section DeterministicPolicyGradient
variable {Θ S Act : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup Act] [NormedSpace ℝ Act]

/-- Deterministic Policy Gradient Chain Rule: `D_θ Q(s, π_θ(s)) = D_a Q(s, π_θ(s)) ∘ D_θ π_θ(s)`. -/
theorem dpg_chain_rule {πParam : Θ → S → Act} {Q : S → Act → ℝ} {θ : Θ} {s : S}
    (hπ : DifferentiableAt ℝ (fun θ' ↦ πParam θ' s) θ)
    (hQ : DifferentiableAt ℝ (Q s) (πParam θ s)) :
    fderiv ℝ (fun θ' ↦ Q s (πParam θ' s)) θ =
      (fderiv ℝ (Q s) (πParam θ s)).comp (fderiv ℝ (fun θ' ↦ πParam θ' s) θ) := fderiv_comp θ hQ hπ

/-- Sampled deterministic policy gradient over a minibatch of `K` states. -/
noncomputable def sampledPolicyGradient (Q : S → Act → ℝ) (πParam : Θ → S → Act)
    (θ : Θ) (K : ℕ) (s : ℕ → S) : Θ →L[ℝ] ℝ :=
  (1 / (K : ℝ)) • ∑ i ∈ Finset.range K,
    (fderiv ℝ (Q (s i)) (πParam θ (s i))).comp (fderiv ℝ (fun θ' ↦ πParam θ' (s i)) θ)
theorem sampledPolicyGradient_def (Q : S → Act → ℝ) (πParam : Θ → S → Act) (θ : Θ) (K : ℕ) :
    sampledPolicyGradient Q πParam θ K = fun s ↦ (1 / (K : ℝ)) • ∑ i ∈ Finset.range K,
      (fderiv ℝ (Q (s i)) (πParam θ (s i))).comp (fderiv ℝ (fun θ' ↦ πParam θ' (s i)) θ) := by rfl
@[simp] theorem sampledPolicyGradient_apply (Q : S → Act → ℝ) (πParam : Θ → S → Act)
    (θ : Θ) (K : ℕ) (s : ℕ → S) : sampledPolicyGradient Q πParam θ K s =
      (1 / (K : ℝ)) • ∑ i ∈ Finset.range K,
        (fderiv ℝ (Q (s i)) (πParam θ (s i))).comp (fderiv ℝ (fun θ' ↦ πParam θ' (s i)) θ) := by rfl

/-- Minibatch DPG Identity: `sampledPolicyGradient` is `D_θ ((1 / K) ∑_{i<K} Q(s_i, π_θ(s_i)))`. -/
theorem fderiv_empiricalActorObjective_eq_sampledPolicyGradient
    {Q : S → Act → ℝ} {πParam : Θ → S → Act} {θ : Θ} {K : ℕ} {s : ℕ → S}
    (hπ : ∀ i < K, DifferentiableAt ℝ (fun θ' ↦ πParam θ' (s i)) θ)
    (hQ : ∀ i < K, DifferentiableAt ℝ (Q (s i)) (πParam θ (s i))) :
    fderiv ℝ (fun θ' ↦ (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, Q (s i) (πParam θ' (s i))) θ =
      sampledPolicyGradient Q πParam θ K s := by
  have hdiff : ∀ i ∈ Finset.range K, DifferentiableAt ℝ (fun θ' ↦ Q (s i) (πParam θ' (s i))) θ :=
    fun i hi ↦ (hQ i (Finset.mem_range.mp hi)).comp θ (hπ i (Finset.mem_range.mp hi))
  have hsmul : (fun θ' ↦ (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, Q (s i) (πParam θ' (s i))) =
      (1 / (K : ℝ)) • fun θ' ↦ ∑ i ∈ Finset.range K, Q (s i) (πParam θ' (s i)) := by
    ext θ'; simp [Pi.smul_apply, smul_eq_mul]
  rw [hsmul, fderiv_const_smul (DifferentiableAt.fun_sum hdiff), fderiv_fun_sum hdiff,
    sampledPolicyGradient_apply]
  exact congr_arg _ (Finset.sum_congr rfl fun i hi ↦
    dpg_chain_rule (hπ i (Finset.mem_range.mp hi)) (hQ i (Finset.mem_range.mp hi)))
end DeterministicPolicyGradient

section PolyakModule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Polyak target-network parameter update `θ' ← τ • θ + (1 - τ) • θTarget`. -/
def polyakUpdate (τ : ℝ) (θ θTarget : V) : V := τ • θ + (1 - τ) • θTarget
theorem polyakUpdate_def (τ : ℝ) (θ : V) :
    polyakUpdate τ θ = fun θTarget ↦ τ • θ + (1 - τ) • θTarget := by rfl
@[simp] theorem polyakUpdate_apply (τ : ℝ) (θ θTarget : V) :
    polyakUpdate τ θ θTarget = τ • θ + (1 - τ) • θTarget := by rfl
/-- The online parameter `θ` is a fixed point of `polyakUpdate τ θ` for every `τ : ℝ`. -/
theorem polyakUpdate_self (τ : ℝ) (θ : V) : polyakUpdate τ θ θ = θ := by
  rw [polyakUpdate_apply, ← add_smul]; simp
/-- One Polyak update shrinks the tracking residual `θTarget - θ` by `1 - τ`. -/
theorem polyakUpdate_sub (τ : ℝ) (θ θTarget : V) :
    polyakUpdate τ θ θTarget - θ = (1 - τ) • (θTarget - θ) := by
  rw [polyakUpdate_apply, smul_sub, sub_smul, sub_smul, one_smul]
  simp [sub_eq_add_neg]; abel
/-- Closed-form residual `(polyakUpdate τ θ)^[k] θTarget - θ = (1 - τ)^k • (θTarget - θ)`. -/
theorem polyakUpdate_iterate_sub (τ : ℝ) (θ θTarget : V) (k : ℕ) :
    (polyakUpdate τ θ)^[k] θTarget - θ = (1 - τ) ^ k • (θTarget - θ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', polyakUpdate_sub, ih, smul_smul, pow_succ']
end PolyakModule

section PolyakNormed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Norm contraction `‖polyakUpdate τ θ θTarget - θ‖ = (1 - τ) * ‖θTarget - θ‖` for `τ ∈ [0, 1]`. -/
theorem norm_polyakUpdate_sub {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (θ θTarget : V) :
    ‖polyakUpdate τ θ θTarget - θ‖ = (1 - τ) * ‖θTarget - θ‖ := by
  rw [polyakUpdate_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
/-- Iterated Polyak updates converge `(polyakUpdate τ θ)^[k] θTarget → θ` for `τ ∈ (0, 1]`. -/
theorem tendsto_polyakUpdate_iterate {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (θ θTarget : V) :
    Tendsto (fun k : ℕ ↦ (polyakUpdate τ θ)^[k] θTarget) atTop (𝓝 θ) := by
  have hrew : (fun k : ℕ ↦ (polyakUpdate τ θ)^[k] θTarget) =
      fun k : ℕ ↦ θ + (1 - τ) ^ k • (θTarget - θ) := by
    ext k; rw [← polyakUpdate_iterate_sub τ θ θTarget k, add_sub_cancel]
  rw [hrew]
  have hpow : Tendsto (fun k : ℕ ↦ (1 - τ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hτ.2) (sub_lt_self 1 hτ.1)
  simpa using tendsto_const_nhds.add (hpow.smul_const (θTarget - θ))
end PolyakNormed

section ClippingAndOverestimation
/-- Symmetric scalar clipping operator `clip(x, -c, c) = max(-c, min(c, x))`. -/
def clipSymmetric (c x : ℝ) : ℝ := max (-c) (min c x)
theorem clipSymmetric_def (c : ℝ) : clipSymmetric c = fun x ↦ max (-c) (min c x) := by rfl
@[simp] theorem clipSymmetric_apply (c x : ℝ) : clipSymmetric c x = max (-c) (min c x) := by rfl
/-- For `0 ≤ c`, `clipSymmetric c x` always lies in `[-c, c]`. -/
theorem clipSymmetric_mem_Icc {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    clipSymmetric c x ∈ Set.Icc (-c) c := by
  rw [clipSymmetric_apply]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left c x)⟩
/-- For `0 ≤ c`, `|clipSymmetric c x| ≤ c`. -/
theorem abs_clipSymmetric_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clipSymmetric c x| ≤ c :=
  abs_le.mpr (clipSymmetric_mem_Icc hc x)
/-- Points already in `[-c, c]` are fixed by `clipSymmetric c`. -/
theorem clipSymmetric_eq_self {c x : ℝ} (hx : x ∈ Set.Icc (-c) c) : clipSymmetric c x = x := by
  rw [clipSymmetric_apply, min_eq_right hx.2, max_eq_right hx.1]

private lemma integrable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ f i ω) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have heq : (fun ω ↦ (t.cons i hit).sup' (t.cons_nonempty hit) fun j ↦ f j ω) =
        (f i) ⊔ (fun ω ↦ t.sup' hne fun j ↦ f j ω) := by ext ω; rw [Finset.sup'_cons hne]; rfl
    exact heq ▸ (hf i (Finset.mem_cons_self i t)).sup
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Integrability of the pointwise noisy action maximum `ω ↦ sup'_{a ∈ A} (q(a) + ε(a, ω))`. -/
theorem integrable_sup'_add_noise {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype A] [Nonempty A] (q : A → ℝ) {ε : A → Ω → ℝ}
    (hε_int : ∀ a : A, Integrable (ε a) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ q a + ε a ω) P :=
  integrable_finset_sup' Finset.univ Finset.univ_nonempty fun a _ ↦
    (integrable_const (q a)).add (hε_int a)

/-- Thrun–Schwartz Overestimation Bias: `max_{a} q(a) ≤ ∫ (max_{a} (q(a) + ε(a, ω))) dP(ω)`. -/
theorem thrun_schwartz_overestimation_bias {Ω A : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype A] [Nonempty A] (q : A → ℝ) {ε : A → Ω → ℝ}
    (hε_int : ∀ a : A, Integrable (ε a) P) (hε_zero : ∀ a : A, (∫ ω, ε a ω ∂P) = 0) :
    Finset.univ.sup' Finset.univ_nonempty q ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun a ↦ q a + ε a ω) ∂P := by
  have hsup_int := integrable_sup'_add_noise P q hε_int
  refine Finset.sup'_le Finset.univ_nonempty q fun a ha ↦ ?_
  calc q a = (∫ _, q a ∂P) + ∫ ω, ε a ω ∂P := by simp [hε_zero a]
    _ = ∫ ω, (q a + ε a ω) ∂P := (integral_add (integrable_const (q a)) (hε_int a)).symm
    _ ≤ ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun a' ↦ q a' + ε a' ω) ∂P :=
        integral_mono ((integrable_const (q a)).add (hε_int a)) hsup_int fun ω ↦
          Finset.le_sup' (fun a' ↦ q a' + ε a' ω) ha

/-- Strict Overestimation Bias Witness on `A = Bool` with uniform probability and `q = 0`. -/
theorem exists_strict_overestimation_bias :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ε : Bool → Bool → ℝ),
      (∀ a : Bool, Integrable (ε a) P) ∧ (∀ a : Bool, (∫ ω, ε a ω ∂P) = 0) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun _ : Bool ↦ (0 : ℝ)) <
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun a : Bool ↦ (0 : ℝ) + ε a ω) ∂P := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hProb : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let _ : IsProbabilityMeasure P := hProb
  let ε : Bool → Bool → ℝ := fun a ω ↦ if a == ω then 1 else -1
  have hInt : ∀ g : Bool → ℝ, Integrable g P := fun g ↦
    (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max ‖g true‖ ‖g false‖)
      (Eventually.of_forall fun ω ↦ by cases ω <;> simp)).integrable le_rfl
  have hEval : ∀ g : Bool → ℝ, (∫ ω, g ω ∂P) = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false :=
    fun g ↦ by
      rw [show P = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false from rfl,
        integral_add_measure ((hInt g).mono_measure (Measure.le_add_right le_rfl))
          ((hInt g).mono_measure (Measure.le_add_left le_rfl)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv, smul_eq_mul, one_div]
  refine ⟨P, hProb, ε, fun a ↦ hInt (ε a), fun a ↦ by rw [hEval]; cases a <;> norm_num [ε], ?_⟩
  have hnoisy : ∀ ω : Bool,
      (Finset.univ.sup' Finset.univ_nonempty fun a : Bool ↦ (0 : ℝ) + ε a ω) = 1 := fun ω ↦
    le_antisymm (Finset.sup'_le _ _ fun a _ ↦ by cases a <;> cases ω <;> norm_num [ε])
      (le_trans (by cases ω <;> norm_num [ε])
        (Finset.le_sup' (fun a : Bool ↦ (0 : ℝ) + ε a ω) (Finset.mem_univ ω)))
  rw [show Finset.univ.sup' Finset.univ_nonempty (fun _ : Bool ↦ (0 : ℝ)) = 0 by simp, hEval]
  simp only [hnoisy]; norm_num
end ClippingAndOverestimation

section DDPGAndTD3Algorithms

/-- Exploration action `a_t = a + R_t` adding exploration noise `R_t` to the deterministic
actor output. -/
def ddpgExplorationAction {Act : Type*} [Add Act] (a rNoise : Act) : Act := a + rNoise

theorem ddpgExplorationAction_def {Act : Type*} [Add Act] (a : Act) :
    ddpgExplorationAction a = fun rNoise ↦ a + rNoise := by rfl

@[simp] theorem ddpgExplorationAction_apply {Act : Type*} [Add Act] (a rNoise : Act) :
    ddpgExplorationAction a rNoise = a + rNoise := by rfl

/-- TD3 real-valued smoothed target action `πTarget(sNext) + clip(ε, -c, c)`. -/
def td3SmoothedTargetAction {S : Type*} (πTarget : S → ℝ) (sNext : S) (c ε : ℝ) : ℝ :=
  πTarget sNext + clipSymmetric c ε

theorem td3SmoothedTargetAction_def {S : Type*} (πTarget : S → ℝ) (sNext : S) (c : ℝ) :
    td3SmoothedTargetAction πTarget sNext c = fun ε ↦ πTarget sNext + clipSymmetric c ε := by rfl

@[simp] theorem td3SmoothedTargetAction_apply {S : Type*} (πTarget : S → ℝ) (sNext : S)
    (c ε : ℝ) : td3SmoothedTargetAction πTarget sNext c ε = πTarget sNext + clipSymmetric c ε := by
  rfl

/-- For `0 ≤ c`, `td3SmoothedTargetAction` stays within `[πTarget sNext - c, πTarget sNext + c]`. -/
theorem td3SmoothedTargetAction_mem_Icc {S : Type*} (πTarget : S → ℝ) (sNext : S) {c : ℝ}
    (hc : 0 ≤ c) (ε : ℝ) :
    td3SmoothedTargetAction πTarget sNext c ε ∈
      Set.Icc (πTarget sNext - c) (πTarget sNext + c) := by
  rcases clipSymmetric_mem_Icc hc ε with ⟨hlo, hhi⟩
  rw [td3SmoothedTargetAction_apply, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- General TD3 target-policy noise smoothing `πTarget(sNext) + clipNoise(ε)` on action spaces. -/
def td3ClippedNoiseAction {S Act : Type*} [Add Act] (clipNoise : Act → Act) (πTarget : S → Act)
    (sNext : S) (ε : Act) : Act :=
  πTarget sNext + clipNoise ε

theorem td3ClippedNoiseAction_def {S Act : Type*} [Add Act] (clipNoise : Act → Act)
    (πTarget : S → Act) (sNext : S) :
    td3ClippedNoiseAction clipNoise πTarget sNext = fun ε ↦ πTarget sNext + clipNoise ε := by rfl

@[simp] theorem td3ClippedNoiseAction_apply {S Act : Type*} [Add Act] (clipNoise : Act → Act)
    (πTarget : S → Act) (sNext : S) (ε : Act) :
    td3ClippedNoiseAction clipNoise πTarget sNext ε = πTarget sNext + clipNoise ε := by rfl

/-- In `ℝ`, `td3ClippedNoiseAction (clipSymmetric c)` coincides with `td3SmoothedTargetAction`. -/
theorem td3ClippedNoiseAction_real_eq {S : Type*} (c : ℝ) (πTarget : S → ℝ) (sNext : S) (ε : ℝ) :
    td3ClippedNoiseAction (clipSymmetric c) πTarget sNext ε =
      td3SmoothedTargetAction πTarget sNext c ε := by rfl

/-- Sum of twin minibatch critic losses `L(θ₁) + L(θ₂)` used in `\label{alg:td3}`. -/
noncomputable def td3TwinMinibatchLoss {S Act : Type*} (Q₁ Q₂ : S → Act → ℝ) (K : ℕ)
    (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) : ℝ :=
  ddpgMinibatchLoss Q₁ K s a y + ddpgMinibatchLoss Q₂ K s a y

theorem td3TwinMinibatchLoss_def {S Act : Type*} (Q₁ Q₂ : S → Act → ℝ) (K : ℕ) :
    td3TwinMinibatchLoss Q₁ Q₂ K = fun s a y ↦
      ddpgMinibatchLoss Q₁ K s a y + ddpgMinibatchLoss Q₂ K s a y := by rfl

@[simp] theorem td3TwinMinibatchLoss_apply {S Act : Type*} (Q₁ Q₂ : S → Act → ℝ) (K : ℕ)
    (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) :
    td3TwinMinibatchLoss Q₁ Q₂ K s a y =
      ddpgMinibatchLoss Q₁ K s a y + ddpgMinibatchLoss Q₂ K s a y := by rfl

/-- Nonnegativity of the twin minibatch critic loss `td3TwinMinibatchLoss`. -/
theorem td3TwinMinibatchLoss_nonneg {S Act : Type*} (Q₁ Q₂ : S → Act → ℝ) (K : ℕ)
    (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) :
    0 ≤ td3TwinMinibatchLoss Q₁ Q₂ K s a y :=
  add_nonneg (ddpgMinibatchLoss_nonneg Q₁ K s a y) (ddpgMinibatchLoss_nonneg Q₂ K s a y)

/-- For `0 < K`, `td3TwinMinibatchLoss Q₁ Q₂ K s a y = 0` iff both critics match targets `y`. -/
theorem td3TwinMinibatchLoss_eq_zero_iff {S Act : Type*} (Q₁ Q₂ : S → Act → ℝ) {K : ℕ}
    (hK : 0 < K) (s : ℕ → S) (a : ℕ → Act) (y : ℕ → ℝ) :
    td3TwinMinibatchLoss Q₁ Q₂ K s a y = 0 ↔
      (∀ i < K, Q₁ (s i) (a i) = y i) ∧ (∀ i < K, Q₂ (s i) (a i) = y i) := by
  rw [td3TwinMinibatchLoss_apply, add_eq_zero_iff_of_nonneg (ddpgMinibatchLoss_nonneg Q₁ K s a y)
    (ddpgMinibatchLoss_nonneg Q₂ K s a y), ddpgMinibatchLoss_eq_zero_iff Q₁ hK,
    ddpgMinibatchLoss_eq_zero_iff Q₂ hK]

section LoopSteps
variable {S Act ΘQ Θπ : Type*} [NormedAddCommGroup Θπ] [NormedSpace ℝ Θπ]
  [NormedAddCommGroup Act] [NormedSpace ℝ Act] [AddCommGroup ΘQ] [Module ℝ ΘQ]

/-- One inner transition step of the DDPG algorithm (`\label{alg:ddpg}`, `main.tex` lines
714–728) on `(sCurr, R, θQ, θπ, θQ', θπ')`: selects exploration action `π(sCurr) + R_step`,
transitions via `envStep`, appends to replay `R`, samples a minibatch of size `K`, updates critic
`θQ` via `ddpgMinibatchLoss` against `ddpgTarget`, updates actor `θπ` via `sampledPolicyGradient`,
and applies `polyakUpdate τ` to both target networks. -/
noncomputable def ddpgStep (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K : ℕ)
    (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ)
    (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (step : ℕ)
    (st : S × List (S × Act × ℝ × S) × ΘQ × Θπ × ΘQ × Θπ) :
    S × List (S × Act × ℝ × S) × ΘQ × Θπ × ΘQ × Θπ :=
  let (sCurr, R, θQ, θπ, θQ', θπ') := st
  let a := ddpgExplorationAction (π θπ sCurr) (rNoise step)
  let (rReward, sNext) := envStep sCurr a
  let R' := R ++ [(sCurr, a, rReward, sNext)]
  let batch := sampleBatch R' step
  let y : ℕ → ℝ := fun i ↦ ddpgTarget (batch i).2.2.1 β (Q θQ') (π θπ') (batch i).2.2.2
  let θQNew := updateCritic θQ fun θ ↦
    ddpgMinibatchLoss (Q θ) K (fun i ↦ (batch i).1) (fun i ↦ (batch i).2.1) y
  let θπNew := updateActor θπ
    (sampledPolicyGradient (Q θQNew) π θπ K (fun i ↦ (batch i).1))
  (sNext, R', θQNew, θπNew, polyakUpdate τ θQNew θQ', polyakUpdate τ θπNew θπ')

/-- `T`-step rollout of the inner DDPG loop initialized at `(s₁, [], θQ₀, θπ₀, θQ₀, θπ₀)`. -/
noncomputable def ddpgRun (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K : ℕ)
    (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ)
    (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (s₁ : S) (θQ₀ : ΘQ) (θπ₀ : Θπ) :
    ℕ → S × List (S × Act × ℝ × S) × ΘQ × Θπ × ΘQ × Θπ
  | 0 => (s₁, [], θQ₀, θπ₀, θQ₀, θπ₀)
  | t + 1 => ddpgStep Q π β τ K envStep sampleBatch updateCritic updateActor rNoise t
      (ddpgRun Q π β τ K envStep sampleBatch updateCritic updateActor rNoise s₁ θQ₀ θπ₀ t)

@[simp] theorem ddpgRun_zero (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K : ℕ)
    (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (s₁ : S) (θQ₀ : ΘQ) (θπ₀ : Θπ) :
    ddpgRun Q π β τ K envStep sampleBatch updateCritic updateActor rNoise s₁ θQ₀ θπ₀ 0 =
      (s₁, [], θQ₀, θπ₀, θQ₀, θπ₀) := by rfl

@[simp] theorem ddpgRun_succ (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K : ℕ)
    (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (s₁ : S) (θQ₀ : ΘQ) (θπ₀ : Θπ) (t : ℕ) :
    ddpgRun Q π β τ K envStep sampleBatch updateCritic updateActor rNoise s₁ θQ₀ θπ₀ (t + 1) =
      ddpgStep Q π β τ K envStep sampleBatch updateCritic updateActor rNoise t
        (ddpgRun Q π β τ K envStep sampleBatch updateCritic updateActor rNoise s₁ θQ₀ θπ₀ t) := by
  rfl

/-- After `T` DDPG inner steps from an empty replay buffer, the buffer holds `T` transitions. -/
theorem ddpgRun_replay_length (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K : ℕ)
    (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (s₁ : S) (θQ₀ : ΘQ) (θπ₀ : Θπ) (T : ℕ) :
    (ddpgRun Q π β τ K envStep sampleBatch updateCritic updateActor rNoise s₁ θQ₀ θπ₀ T).2.1.length
      = T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [ddpgStep, ih]

/-- One inner transition step of the TD3 algorithm (`\label{alg:td3}`, `main.tex` lines 772–789)
on `(sCurr, R, θ₁, θ₂, θπ, θ₁', θ₂', θπ')`: forms clipped target-policy smoothed action
`π(θπ', s_{i+1}) + clipNoise(ε)`, computes `td3ClippedTwinTarget`, updates both critics `θ₁, θ₂`,
and updates actor `θπ` (via `Q₁`) plus all three target networks iff `d ∣ (step + 1)`. -/
noncomputable def td3Step (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K d : ℕ)
    (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ)
    (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act) (step : ℕ)
    (st : S × List (S × Act × ℝ × S) × ΘQ × ΘQ × Θπ × ΘQ × ΘQ × Θπ) :
    S × List (S × Act × ℝ × S) × ΘQ × ΘQ × Θπ × ΘQ × ΘQ × Θπ :=
  let (sCurr, R, θ₁, θ₂, θπ, θ₁', θ₂', θπ') := st
  let a := ddpgExplorationAction (π θπ sCurr) (rNoise step)
  let (rReward, sNext) := envStep sCurr a
  let R' := R ++ [(sCurr, a, rReward, sNext)]
  let batch := sampleBatch R' step
  let aTilde : ℕ → Act := fun i ↦
    td3ClippedNoiseAction clipNoise (π θπ') (batch i).2.2.2 (εBatch step i)
  let y : ℕ → ℝ := fun i ↦
    td3ClippedTwinTarget (batch i).2.2.1 β (Q θ₁') (Q θ₂') (batch i).2.2.2 (aTilde i)
  let criticObj := fun θ : ΘQ ↦
    ddpgMinibatchLoss (Q θ) K (fun i ↦ (batch i).1) (fun i ↦ (batch i).2.1) y
  let θ₁New := updateCritic θ₁ criticObj
  let θ₂New := updateCritic θ₂ criticObj
  if d ∣ (step + 1) then
    let θπNew := updateActor θπ
      (sampledPolicyGradient (Q θ₁New) π θπ K (fun i ↦ (batch i).1))
    (sNext, R', θ₁New, θ₂New, θπNew,
      polyakUpdate τ θ₁New θ₁', polyakUpdate τ θ₂New θ₂', polyakUpdate τ θπNew θπ')
  else
    (sNext, R', θ₁New, θ₂New, θπ, θ₁', θ₂', θπ')

/-- `T`-step rollout of the inner TD3 loop initialized with target copies
`(θ₁₀, θ₂₀, θπ₀)` and warm-start replay buffer `R₀`. -/
noncomputable def td3Run (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K d : ℕ)
    (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ)
    (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (s₁ : S) (R₀ : List (S × Act × ℝ × S)) (θ₁₀ θ₂₀ : ΘQ) (θπ₀ : Θπ) :
    ℕ → S × List (S × Act × ℝ × S) × ΘQ × ΘQ × Θπ × ΘQ × ΘQ × Θπ
  | 0 => (s₁, R₀, θ₁₀, θ₂₀, θπ₀, θ₁₀, θ₂₀, θπ₀)
  | t + 1 => td3Step Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise
      εBatch t (td3Run Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise
        εBatch s₁ R₀ θ₁₀ θ₂₀ θπ₀ t)

@[simp] theorem td3Run_zero (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K d : ℕ)
    (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (s₁ : S) (R₀ : List (S × Act × ℝ × S)) (θ₁₀ θ₂₀ : ΘQ) (θπ₀ : Θπ) :
    td3Run Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise εBatch
        s₁ R₀ θ₁₀ θ₂₀ θπ₀ 0 = (s₁, R₀, θ₁₀, θ₂₀, θπ₀, θ₁₀, θ₂₀, θπ₀) := by rfl

@[simp] theorem td3Run_succ (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K d : ℕ)
    (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (s₁ : S) (R₀ : List (S × Act × ℝ × S)) (θ₁₀ θ₂₀ : ΘQ) (θπ₀ : Θπ) (t : ℕ) :
    td3Run Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise εBatch
        s₁ R₀ θ₁₀ θ₂₀ θπ₀ (t + 1) =
      td3Step Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise εBatch t
        (td3Run Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise εBatch
          s₁ R₀ θ₁₀ θ₂₀ θπ₀ t) := by rfl

/-- After `T` TD3 steps from warm-start replay buffer `R₀`, the replay buffer has size
`R₀.length + T`. -/
theorem td3Run_replay_length (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ) (K d : ℕ)
    (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (s₁ : S) (R₀ : List (S × Act × ℝ × S)) (θ₁₀ θ₂₀ : ΘQ) (θπ₀ : Θπ) (T : ℕ) :
    (td3Run Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise εBatch
        s₁ R₀ θ₁₀ θ₂₀ θπ₀ T).2.1.length = R₀.length + T := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [td3Run_succ, td3Step]
    by_cases hdiv : d ∣ (t + 1) <;> simp [hdiv, ih, Nat.add_assoc]

/-- On delayed steps (`¬ d ∣ (step + 1)`), `td3Step` leaves actor `θπ` and all three target
networks `(θ₁', θ₂', θπ')` unchanged. -/
theorem td3Step_delayed_of_not_dvd (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ)
    {step K d : ℕ} (hd : ¬ d ∣ (step + 1)) (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (st : S × List (S × Act × ℝ × S) × ΘQ × ΘQ × Θπ × ΘQ × ΘQ × Θπ) :
    let out := td3Step Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise
      εBatch step st
    out.2.2.2.2 = st.2.2.2.2 := by
  rcases st with ⟨sCurr, R, θ₁, θ₂, θπ, θ₁', θ₂', θπ'⟩
  simp [td3Step, hd]

/-- On active steps (`d ∣ (step + 1)`), `td3Step` updates actor `θπ` using
`sampledPolicyGradient (Q θ₁New)` and updates all three targets via `polyakUpdate τ`. -/
theorem td3Step_active_of_dvd (Q : ΘQ → S → Act → ℝ) (π : Θπ → S → Act) (β τ : ℝ)
    {step K d : ℕ} (hd : d ∣ (step + 1)) (clipNoise : Act → Act) (envStep : S → Act → ℝ × S)
    (sampleBatch : List (S × Act × ℝ × S) → ℕ → ℕ → S × Act × ℝ × S)
    (updateCritic : ΘQ → (ΘQ → ℝ) → ΘQ) (updateActor : Θπ → (Θπ →L[ℝ] ℝ) → Θπ)
    (rNoise : ℕ → Act) (εBatch : ℕ → ℕ → Act)
    (st : S × List (S × Act × ℝ × S) × ΘQ × ΘQ × Θπ × ΘQ × ΘQ × Θπ) :
    let out := td3Step Q π β τ K d clipNoise envStep sampleBatch updateCritic updateActor rNoise
      εBatch step st
    let θ₁New := out.2.2.1
    let θ₂New := out.2.2.2.1
    let θπNew := out.2.2.2.2.1
    out.2.2.2.2.2 =
      (polyakUpdate τ θ₁New st.2.2.2.2.2.1,
       polyakUpdate τ θ₂New st.2.2.2.2.2.2.1,
       polyakUpdate τ θπNew st.2.2.2.2.2.2.2) := by
  rcases st with ⟨sCurr, R, θ₁, θ₂, θπ, θ₁', θ₂', θπ'⟩
  simp [td3Step, hd]

end LoopSteps

/-- Counterexample clarifying the omitted `= 0` in `\label{alg:td3}` (`main.tex` line 779,
`if t mod d`): for `d = 1`, `1 ∣ t` (`t % 1 = 0`) holds for every `t : ℕ`, whereas nonzero
truthiness `t % 1 ≠ 0` is false for every `t`. -/
theorem td3_delay_mod_one_counterexample (t : ℕ) : 1 ∣ t ∧ ¬ (t % 1 ≠ 0) :=
  ⟨one_dvd t, not_not.mpr (Nat.mod_one t)⟩

end DDPGAndTD3Algorithms

end Papers.arxiv_2405_08824
