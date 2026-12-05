module

public import PaperLib.Probability.Martingale.OptionalStopping.Basic
public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import PaperLib.Probability.Martingale.OptionalStopping.Submartingale
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppedValue

/-!
# Discrete-Time Martingales, Fair-Coin Games, Predictable Transforms, and Optional Stopping

This module formalizes the discrete-time martingale, stopping-time, predictable-transform, and
optional-stopping theory of Rohan Shah, *Martingales* (`arXiv:2407.11914v1`, Section 1
Definition 1.1 and Section 5 Part 1), covering one-step discrete
martingale/supermartingale/submartingale characterizations, the infinite-horizon fair-coin game on
`ℕ → Bool`, uniform conditional stopping tail and expectation bounds, bounded and `L²` predictable
martingale transforms, stopped-process preservation, and Doob's optional stopping theorem.

## Main declarations

* `MeasureTheory.martingale_iff_adapted_integrable_condExp_succ`,
  `MeasureTheory.supermartingale_iff_adapted_integrable_condExp_succ`,
  `MeasureTheory.submartingale_iff_adapted_integrable_condExp_succ`,
  `MeasureTheory.martingale_of_add_fair_increment`: one-step discrete characterizations and the
  additive fair-increment constructor.
* `ProbabilityTheory.fairCoinStepMeasure`, `ProbabilityTheory.fairCoinStepMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureFairCoinStepMeasure`,
  `ProbabilityTheory.fairCoinSeqMeasure`, `ProbabilityTheory.fairCoinSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureFairCoinSeqMeasure`,
  `ProbabilityTheory.coinTossOutcome`, `ProbabilityTheory.coinTossOutcome_def`,
  `ProbabilityTheory.coinTossOutcome_of_eq_true`, `ProbabilityTheory.coinTossOutcome_of_eq_false`,
  `ProbabilityTheory.coinTossOutcome_eq_one_iff`,
  `ProbabilityTheory.coinTossOutcome_eq_neg_one_iff`, `ProbabilityTheory.abs_coinTossOutcome`,
  `ProbabilityTheory.fairCoinSeqMeasure_coinTossOutcome_eq_one`,
  `ProbabilityTheory.fairCoinSeqMeasure_coinTossOutcome_eq_neg_one`,
  `ProbabilityTheory.integrable_coinTossOutcome`, `ProbabilityTheory.integral_coinTossOutcome`:
  fair-coin product probability space and `±1` toss outcomes.
* `ProbabilityTheory.coinTossFiltration`, `ProbabilityTheory.coinTossFiltration_def`,
  `ProbabilityTheory.coinTossFiltration_apply`, `ProbabilityTheory.coinTossWinnings`,
  `ProbabilityTheory.coinTossWinnings_def`, `ProbabilityTheory.coinTossWinnings_zero`,
  `ProbabilityTheory.coinTossWinnings_succ`, `ProbabilityTheory.stronglyAdapted_coinTossWinnings`,
  `ProbabilityTheory.adapted_coinTossWinnings`, `ProbabilityTheory.abs_coinTossWinnings_le`,
  `ProbabilityTheory.integrable_coinTossWinnings`,
  `ProbabilityTheory.condExp_coinTossOutcome_ae_eq_zero`,
  `ProbabilityTheory.martingale_coinTossWinnings`: prefix filtration, cumulative winnings,
  adaptation, linear growth, conditional fairness, and martingale theorem.
* `MeasureTheory.measureReal_gt_mul_le_pow_of_condProb_ge`,
  `MeasureTheory.lintegral_stoppingTime_le_of_condProb_ge`,
  `MeasureTheory.lintegral_stoppingTime_lt_top_of_condProb_gt`: geometric block tail decay and
  finite expectation bound under uniform conditional stopping probabilities.
* `MeasureTheory.Supermartingale.martingaleTransform_of_nonneg_bdd`,
  `MeasureTheory.Supermartingale.martingaleTransform_of_predictable_nonneg_bdd`,
  `MeasureTheory.Martingale.martingaleTransform_of_abs_le`,
  `MeasureTheory.Martingale.martingaleTransform_of_predictable_abs_le`,
  `MeasureTheory.Supermartingale.martingaleTransform_of_memLp_two`,
  `MeasureTheory.Martingale.martingaleTransform_of_memLp_two`: bounded and `L²` predictable
  martingale transform preservation.
* `MeasureTheory.stoppedProcess_sub_zero_eq_martingaleTransform`,
  `MeasureTheory.Supermartingale.stoppedProcess_of_isStoppingTime`,
  `MeasureTheory.Martingale.integral_eq_integral_zero`,
  `MeasureTheory.Martingale.integral_stoppedProcess_eq_zero`: stopped-process transform identity,
  supermartingale stopping preservation, and constant expectation of martingales.
* `MeasureTheory.Supermartingale.doob_optional_stopping_general`,
  `MeasureTheory.Supermartingale.doob_optional_stopping`,
  `MeasureTheory.Supermartingale.doob_optional_stopping_stoppedValue`,
  `MeasureTheory.Martingale.doob_optional_stopping_general`,
  `MeasureTheory.Martingale.doob_optional_stopping_stoppedValue`: Doob's optional stopping theorem.

## Source correspondence

* Section 1 Definition 1.1 and Section 5 Definitions 5.1–5.3 in
  `main.tex` (lines 184–189, 439–461):
  `MeasureTheory.Filtration`, `MeasureTheory.Adapted`,
  `MeasureTheory.martingale_iff_adapted_integrable_condExp_succ`,
  `MeasureTheory.supermartingale_iff_adapted_integrable_condExp_succ`,
  `MeasureTheory.submartingale_iff_adapted_integrable_condExp_succ`.
* Section 5 Example (fair-coin game martingale) in `main.tex`
  (lines 463–505): `MeasureTheory.martingale_of_add_fair_increment`,
  `ProbabilityTheory.fairCoinStepMeasure`, `ProbabilityTheory.fairCoinStepMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureFairCoinStepMeasure`,
  `ProbabilityTheory.fairCoinSeqMeasure`, `ProbabilityTheory.fairCoinSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureFairCoinSeqMeasure`,
  `ProbabilityTheory.coinTossOutcome`, `ProbabilityTheory.coinTossOutcome_def`,
  `ProbabilityTheory.coinTossOutcome_of_eq_true`, `ProbabilityTheory.coinTossOutcome_of_eq_false`,
  `ProbabilityTheory.coinTossOutcome_eq_one_iff`,
  `ProbabilityTheory.coinTossOutcome_eq_neg_one_iff`, `ProbabilityTheory.abs_coinTossOutcome`,
  `ProbabilityTheory.fairCoinSeqMeasure_coinTossOutcome_eq_one`,
  `ProbabilityTheory.fairCoinSeqMeasure_coinTossOutcome_eq_neg_one`,
  `ProbabilityTheory.integrable_coinTossOutcome`, `ProbabilityTheory.integral_coinTossOutcome`,
  `ProbabilityTheory.coinTossFiltration`, `ProbabilityTheory.coinTossFiltration_def`,
  `ProbabilityTheory.coinTossFiltration_apply`, `ProbabilityTheory.coinTossWinnings`,
  `ProbabilityTheory.coinTossWinnings_def`, `ProbabilityTheory.coinTossWinnings_zero`,
  `ProbabilityTheory.coinTossWinnings_succ`, `ProbabilityTheory.stronglyAdapted_coinTossWinnings`,
  `ProbabilityTheory.adapted_coinTossWinnings`, `ProbabilityTheory.abs_coinTossWinnings_le`,
  `ProbabilityTheory.integrable_coinTossWinnings`,
  `ProbabilityTheory.condExp_coinTossOutcome_ae_eq_zero`,
  `ProbabilityTheory.martingale_coinTossWinnings`.
* Section 5 Definition 5.4 and Lemma 5.5 in `main.tex`
  (lines 508–521): `MeasureTheory.IsStoppingTime`,
  `MeasureTheory.measureReal_gt_mul_le_pow_of_condProb_ge`,
  `MeasureTheory.lintegral_stoppingTime_le_of_condProb_ge`,
  `MeasureTheory.lintegral_stoppingTime_lt_top_of_condProb_gt`.
* Section 5 Definition 5.6, Theorem 5.7, and Remark 5.8 in
  `main.tex` (lines 524–535):
  `MeasureTheory.IsStronglyPredictable`, `MeasureTheory.martingaleTransform`,
  `MeasureTheory.Supermartingale.martingaleTransform_of_nonneg_bdd`,
  `MeasureTheory.Supermartingale.martingaleTransform_of_predictable_nonneg_bdd`,
  `MeasureTheory.Martingale.martingaleTransform_of_abs_le`,
  `MeasureTheory.Martingale.martingaleTransform_of_predictable_abs_le`,
  `MeasureTheory.Supermartingale.martingaleTransform_of_memLp_two`,
  `MeasureTheory.Martingale.martingaleTransform_of_memLp_two`.
* Section 5 Theorem 5.9, Remark 5.10, and Remark 5.11 in
  `main.tex` (lines 536–548):
  `MeasureTheory.stoppedProcess_sub_zero_eq_martingaleTransform`,
  `MeasureTheory.Supermartingale.stoppedProcess_of_isStoppingTime`,
  `MeasureTheory.Martingale.integral_eq_integral_zero`,
  `MeasureTheory.Martingale.integral_stoppedProcess_eq_zero`.
* Section 5 Theorem 5.12 in `main.tex` (lines 549–558):
  `MeasureTheory.Supermartingale.doob_optional_stopping_general`,
  `MeasureTheory.Supermartingale.doob_optional_stopping`,
  `MeasureTheory.Supermartingale.doob_optional_stopping_stoppedValue`,
  `MeasureTheory.Martingale.doob_optional_stopping_general`,
  `MeasureTheory.Martingale.doob_optional_stopping_stoppedValue`.
-/

@[expose] public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11914

/-! ### Discrete one-step characterizations of martingales, supermartingales, and submartingales -/

section OneStepCharacterizations

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [SigmaFiniteFiltration μ ℱ] {X Y : ℕ → Ω → ℝ}

/-- On a $\sigma$-finite discrete-time filtration, a real-valued process $X$ is a submartingale if
and only if $X$ is adapted to $\mathcal{F}$, each $X_n$ is $\mu$-integrable, and
$X_n \le \mathbb{E}_\mu[X_{n+1} \mid \mathcal{F}_n]$ $\mu$-almost everywhere for every $n \in
\mathbb{N}$. -/
theorem submartingale_iff_adapted_integrable_condExp_succ :
    Submartingale X ℱ μ ↔
      Adapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧ ∀ n, X n ≤ᵐ[μ] μ[X (n + 1) | ℱ n] := by
  refine ⟨fun h ↦ ⟨h.stronglyAdapted.adapted, h.integrable, fun n ↦ h.ae_le_condExp n.le_succ⟩,
    fun ⟨hadp, hint, hstep⟩ ↦ ⟨hadp.stronglyAdapted, fun i j hij ↦ ?_, hint⟩⟩
  induction j, hij using Nat.le_induction with
  | base =>
    exact ae_of_all _ fun _ ↦ by
      rw [condExp_of_stronglyMeasurable (ℱ.le i) (hadp.stronglyAdapted i) (hint i)]
  | succ k hik ih =>
    filter_upwards [ih, condExp_mono (hint k) integrable_condExp (hstep k),
      ℱ.condExp_condExp (X (k + 1)) hik] with ω h1 h2 h3
    exact h1.trans (h2.trans_eq h3)

/-- On a $\sigma$-finite discrete-time filtration, a real-valued process $X$ is a supermartingale
if and only if $X$ is adapted to $\mathcal{F}$, each $X_n$ is $\mu$-integrable, and
$\mathbb{E}_\mu[X_{n+1} \mid \mathcal{F}_n] \le X_n$ $\mu$-almost everywhere for every $n \in
\mathbb{N}$. -/
theorem supermartingale_iff_adapted_integrable_condExp_succ :
    Supermartingale X ℱ μ ↔
      Adapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧ ∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] X n := by
  refine ⟨fun h ↦ ⟨h.stronglyAdapted.adapted, h.integrable, fun n ↦ h.condExp_ae_le n.le_succ⟩,
    fun ⟨hadp, hint, hstep⟩ ↦ ?_⟩
  rw [← neg_neg X]
  refine (submartingale_iff_adapted_integrable_condExp_succ.mpr
    ⟨hadp.neg, fun n ↦ (hint n).neg, fun n ↦ ?_⟩).neg
  filter_upwards [hstep n, condExp_neg (X (n + 1)) (ℱ n)] with ω h1 h2
  simp only [Pi.neg_apply] at h2 ⊢
  linarith

/-- On a $\sigma$-finite discrete-time filtration, a real-valued process $X$ is a martingale if and
only if $X$ is adapted to $\mathcal{F}$, each $X_n$ is $\mu$-integrable, and
$X_n = \mathbb{E}_\mu[X_{n+1} \mid \mathcal{F}_n]$ $\mu$-almost everywhere for every $n \in
\mathbb{N}$. -/
theorem martingale_iff_adapted_integrable_condExp_succ :
    Martingale X ℱ μ ↔
      Adapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧ ∀ n, X n =ᵐ[μ] μ[X (n + 1) | ℱ n] := by
  refine ⟨fun h ↦ ⟨h.stronglyAdapted.adapted, h.integrable,
    fun n ↦ (h.condExp_ae_eq n.le_succ).symm⟩, fun ⟨hadp, hint, hstep⟩ ↦ ?_⟩
  exact martingale_iff.mpr
    ⟨supermartingale_iff_adapted_integrable_condExp_succ.mpr
      ⟨hadp, hint, fun n ↦ (hstep n).symm.le⟩,
     submartingale_iff_adapted_integrable_condExp_succ.mpr
      ⟨hadp, hint, fun n ↦ (hstep n).le⟩⟩

/-- **Additive fair-increment martingale criterion**: if a discrete-time process $X$ is adapted to
$\mathcal{F}$ with integrable levels $X_n$, satisfies $X_{n+1}(\omega) = X_n(\omega) +
Y_{n+1}(\omega)$ for integrable increments $Y_{n+1}$ whose conditional expectations given
$\mathcal{F}_n$ vanish $\mu$-almost everywhere, then $X$ is a martingale. -/
theorem martingale_of_add_fair_increment (hadp : Adapted ℱ X)
    (hintX : ∀ n, Integrable (X n) μ) (hintY : ∀ n, Integrable (Y (n + 1)) μ)
    (hstep : ∀ n ω, X (n + 1) ω = X n ω + Y (n + 1) ω)
    (hfair : ∀ n, μ[Y (n + 1) | ℱ n] =ᵐ[μ] 0) :
    Martingale X ℱ μ := by
  refine martingale_iff_adapted_integrable_condExp_succ.mpr ⟨hadp, hintX, fun n ↦ ?_⟩
  have hfn : X (n + 1) = X n + Y (n + 1) := by ext ω; exact hstep n ω
  rw [hfn]
  have hself : μ[X n | ℱ n] = X n :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hadp.stronglyAdapted n) (hintX n)
  filter_upwards [condExp_add (hintX n) (hintY n) (ℱ n), hfair n] with ω hadd hY0
  simp only [Pi.add_apply, Pi.zero_apply, hself] at hadd hY0 ⊢
  linarith

end OneStepCharacterizations

/-! ### Infinite-horizon fair-coin game martingale -/

/-- The fair-coin probability distribution on `Bool`, assigning mass `1 / 2` to `true` (heads) and
`1 / 2` to `false` (tails). -/
noncomputable def fairCoinStepMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `ProbabilityTheory.fairCoinStepMeasure`. -/
theorem fairCoinStepMeasure_def :
    fairCoinStepMeasure = bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := rfl

/-- `fairCoinStepMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinStepMeasure :
    IsProbabilityMeasure fairCoinStepMeasure := by rw [fairCoinStepMeasure_def]; infer_instance

/-- The infinite product probability measure on `ℕ → Bool` modeling an infinite sequence of
independent fair coin tosses. -/
noncomputable def fairCoinSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinStepMeasure)

/-- Definitional unfolding of `ProbabilityTheory.fairCoinSeqMeasure`. -/
theorem fairCoinSeqMeasure_def :
    fairCoinSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairCoinStepMeasure) := rfl

/-- `fairCoinSeqMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinSeqMeasure :
    IsProbabilityMeasure fairCoinSeqMeasure := by rw [fairCoinSeqMeasure_def]; infer_instance

/-- Outcome of toss `n` in the fair-coin betting game: `+1` when `ω n = true` (heads) and `-1` when
`ω n = false` (tails). -/
def coinTossOutcome (n : ℕ) (ω : ℕ → Bool) : ℝ := if ω n then 1 else -1

/-- Definitional equation for `ProbabilityTheory.coinTossOutcome`. -/
theorem coinTossOutcome_def (n : ℕ) (ω : ℕ → Bool) :
    coinTossOutcome n ω = if ω n then 1 else -1 := rfl

/-- When toss `n` lands heads (`ω n = true`), `coinTossOutcome n ω` evaluates to `1`. -/
theorem coinTossOutcome_of_eq_true {n : ℕ} {ω : ℕ → Bool} (h : ω n = true) :
    coinTossOutcome n ω = 1 := by simp [coinTossOutcome_def, h]

/-- When toss `n` lands tails (`ω n = false`), `coinTossOutcome n ω` evaluates to `-1`. -/
theorem coinTossOutcome_of_eq_false {n : ℕ} {ω : ℕ → Bool} (h : ω n = false) :
    coinTossOutcome n ω = -1 := by simp [coinTossOutcome_def, h]

/-- `coinTossOutcome n ω = 1` if and only if `ω n = true`. -/
@[simp, grind =]
theorem coinTossOutcome_eq_one_iff (n : ℕ) (ω : ℕ → Bool) :
    coinTossOutcome n ω = 1 ↔ ω n = true := by
  cases h : ω n <;> norm_num [coinTossOutcome_def, h]

/-- `coinTossOutcome n ω = -1` if and only if `ω n = false`. -/
@[simp, grind =]
theorem coinTossOutcome_eq_neg_one_iff (n : ℕ) (ω : ℕ → Bool) :
    coinTossOutcome n ω = -1 ↔ ω n = false := by
  cases h : ω n <;> norm_num [coinTossOutcome_def, h]

/-- Every single-toss outcome has unit absolute value `|coinTossOutcome n ω| = 1`. -/
@[simp, grind =]
theorem abs_coinTossOutcome (n : ℕ) (ω : ℕ → Bool) : |coinTossOutcome n ω| = 1 := by
  cases h : ω n <;> simp [coinTossOutcome_def, h]

/-- Under `fairCoinSeqMeasure`, toss `n` yields `+1` with probability `1 / 2`. -/
theorem fairCoinSeqMeasure_coinTossOutcome_eq_one (n : ℕ) :
    fairCoinSeqMeasure {ω | coinTossOutcome n ω = 1} = 1 / 2 := by
  have hpre : {ω : ℕ → Bool | coinTossOutcome n ω = 1} = (fun ω : ℕ → Bool ↦ ω n) ⁻¹' {true} := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
    fairCoinSeqMeasure_def, Measure.infinitePi_map_eval, fairCoinStepMeasure_def,
    bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  have hnn : (unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) = 1 / 2 := by
    ext; simp [unitInterval.coe_toNNReal]
  rw [hnn]; norm_num

/-- Under `fairCoinSeqMeasure`, toss `n` yields `-1` with probability `1 / 2`. -/
theorem fairCoinSeqMeasure_coinTossOutcome_eq_neg_one (n : ℕ) :
    fairCoinSeqMeasure {ω | coinTossOutcome n ω = -1} = 1 / 2 := by
  have hpre :
      {ω : ℕ → Bool | coinTossOutcome n ω = -1} = (fun ω : ℕ → Bool ↦ ω n) ⁻¹' {false} := by
    ext ω; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton false),
    fairCoinSeqMeasure_def, Measure.infinitePi_map_eval, fairCoinStepMeasure_def,
    bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  have hnn : (unitInterval.toNNReal (unitInterval.symm
      ⟨1 / 2, by constructor <;> norm_num⟩) : ℝ≥0) = 1 / 2 := by
    ext; rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num
  rw [hnn]; norm_num

/-- Each single-toss outcome `coinTossOutcome n` is integrable under `fairCoinSeqMeasure`. -/
theorem integrable_coinTossOutcome (n : ℕ) :
    Integrable (coinTossOutcome n) fairCoinSeqMeasure := by
  have hmeas : Measurable (coinTossOutcome n) :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply n)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_coinTossOutcome]

/-- Each fair coin toss has zero unconditional expectation under `fairCoinSeqMeasure`. -/
@[simp]
theorem integral_coinTossOutcome (n : ℕ) :
    ∫ ω, coinTossOutcome n ω ∂fairCoinSeqMeasure = 0 := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hcomp : coinTossOutcome n = fun ω : ℕ → Bool ↦ g (ω n) := rfl
  rw [hcomp, ← integral_map (measurable_pi_apply n).aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable,
    fairCoinSeqMeasure_def, Measure.infinitePi_map_eval, fairCoinStepMeasure_def,
    integral_bernoulliMeasure]
  simp only [g]; norm_num

/-- The natural prefix filtration on `ℕ → Bool` in which `coinTossFiltration n` is the
$\sigma$-algebra generated by the first $n$ coin tosses `ω 0, …, ω (n - 1)`. -/
def coinTossFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  { seq := fun n ↦ ⨆ k < n, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance
    mono' := fun _ _ hmn ↦ biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hmn
    le' := fun _ ↦ iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le }

/-- Definitional equation for `ProbabilityTheory.coinTossFiltration`. -/
theorem coinTossFiltration_def :
    coinTossFiltration =
      { seq := fun n ↦ ⨆ k < n, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance
        mono' := fun _ _ hmn ↦ biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hmn
        le' := fun _ ↦ iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le } :=
  rfl

/-- At horizon `n`, `coinTossFiltration n` is the supremum of coordinate pullbacks for `k < n`. -/
@[simp, grind =]
theorem coinTossFiltration_apply (n : ℕ) :
    coinTossFiltration n =
      ⨆ k < n, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance :=
  rfl

/-- Player's cumulative winnings after `n` fair-coin games:
`coinTossWinnings n ω = ∑ k ∈ Finset.range n, coinTossOutcome k ω`. -/
def coinTossWinnings (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, coinTossOutcome k ω

/-- Definitional equation for `ProbabilityTheory.coinTossWinnings`. -/
theorem coinTossWinnings_def (n : ℕ) (ω : ℕ → Bool) :
    coinTossWinnings n ω = ∑ k ∈ Finset.range n, coinTossOutcome k ω :=
  rfl

/-- Before any tosses take place (`n = 0`), cumulative winnings equal `0`. -/
@[simp, grind =]
theorem coinTossWinnings_zero (ω : ℕ → Bool) :
    coinTossWinnings 0 ω = 0 := by
  simp [coinTossWinnings_def]

/-- One-step recurrence for cumulative winnings:
`coinTossWinnings (n + 1) ω = coinTossWinnings n ω + coinTossOutcome n ω`. -/
@[simp, grind =]
theorem coinTossWinnings_succ (n : ℕ) (ω : ℕ → Bool) :
    coinTossWinnings (n + 1) ω = coinTossWinnings n ω + coinTossOutcome n ω := by
  rw [coinTossWinnings_def, Finset.sum_range_succ, ← coinTossWinnings_def]

/-- Cumulative winnings `coinTossWinnings` are strongly adapted to `coinTossFiltration`. -/
theorem stronglyAdapted_coinTossWinnings :
    StronglyAdapted coinTossFiltration coinTossWinnings := by
  intro n
  have hfn : coinTossWinnings n = ∑ k ∈ Finset.range n, coinTossOutcome k := by
    ext ω; simp [coinTossWinnings_def]
  rw [hfn]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hcoord : Measurable[coinTossFiltration n] (fun ω : ℕ → Bool ↦ ω k) :=
    (comap_measurable (fun ω : ℕ → Bool ↦ ω k)).mono
      (le_iSup₂_of_le k hk le_rfl) le_rfl
  exact (StronglyMeasurable.of_discrete
    (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp_measurable hcoord

/-- Cumulative winnings `coinTossWinnings` are adapted to `coinTossFiltration`. -/
theorem adapted_coinTossWinnings :
    Adapted coinTossFiltration coinTossWinnings :=
  stronglyAdapted_coinTossWinnings.adapted

/-- Linear growth bound on cumulative winnings after `n` tosses:
`|coinTossWinnings n ω| ≤ n`. -/
theorem abs_coinTossWinnings_le (n : ℕ) (ω : ℕ → Bool) :
    |coinTossWinnings n ω| ≤ n := by
  calc |coinTossWinnings n ω|
      = |∑ k ∈ Finset.range n, coinTossOutcome k ω| := rfl
    _ ≤ ∑ k ∈ Finset.range n, |coinTossOutcome k ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _ ∈ Finset.range n, (1 : ℝ) := by simp
    _ = n := by simp

/-- Cumulative winnings `coinTossWinnings n` are integrable at every horizon `n`. -/
theorem integrable_coinTossWinnings (n : ℕ) :
    Integrable (coinTossWinnings n) fairCoinSeqMeasure := by
  refine Integrable.of_bound
    ((stronglyAdapted_coinTossWinnings n).mono (coinTossFiltration.le n)).aestronglyMeasurable
    (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_coinTossWinnings_le n ω

/-- Conditional fairness of the `(n + 1)`-th toss given the first `n` tosses:
`fairCoinSeqMeasure[coinTossOutcome n | coinTossFiltration n] =ᵐ[fairCoinSeqMeasure] 0`. -/
theorem condExp_coinTossOutcome_ae_eq_zero (n : ℕ) :
    fairCoinSeqMeasure[coinTossOutcome n | coinTossFiltration n] =ᵐ[fairCoinSeqMeasure] 0 := by
  have hindep_seq : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) fairCoinSeqMeasure := by
    rw [fairCoinSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  have hindep :
      Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance)
        (coinTossFiltration n) fairCoinSeqMeasure := by
    suffices Indep
        (⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
        (⨆ k ∈ {k : ℕ | k < n}, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance)
        fairCoinSeqMeasure by
      simpa [coinTossFiltration_apply] using this
    exact indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hindep_seq (by simp)
  have hsm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance]
        (coinTossOutcome n) :=
    (StronglyMeasurable.of_discrete
      (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp_measurable
      (comap_measurable (fun ω : ℕ → Bool ↦ ω n))
  refine (condExp_indep_eq (measurable_pi_apply n).comap_le (coinTossFiltration.le n)
    hsm hindep).trans ?_
  rw [integral_coinTossOutcome n]; rfl

/-- **Fair-coin game martingale**: the cumulative winnings process `coinTossWinnings` is a
martingale with respect to `coinTossFiltration` and `fairCoinSeqMeasure`. -/
theorem martingale_coinTossWinnings :
    Martingale coinTossWinnings coinTossFiltration fairCoinSeqMeasure := by
  let Y : ℕ → (ℕ → Bool) → ℝ | 0 => 0 | k + 1 => coinTossOutcome k
  exact martingale_of_add_fair_increment (Y := Y) adapted_coinTossWinnings
    integrable_coinTossWinnings integrable_coinTossOutcome coinTossWinnings_succ
    condExp_coinTossOutcome_ae_eq_zero

/-! ### Uniform conditional stopping bounds -/

section ConditionalStoppingBound

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {T : Ω → ℕ∞}

private lemma eps_le_one_of_condProb_ge (hT : IsStoppingTime ℱ T) {N : ℕ} {ε : ℝ}
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ε ≤ μ[{ω' | T ω' ≤ ↑(n + N)}.indicator (1 : Ω → ℝ) | ℱ n] ω) :
    ε ≤ 1 := by
  let f : Ω → ℝ := {ω' | T ω' ≤ ↑(0 + N)}.indicator (1 : Ω → ℝ)
  have hf_meas : MeasurableSet {ω' | T ω' ≤ ↑(0 + N)} := ℱ.le (0 + N) _ (hT (0 + N))
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hf_meas
  have hf_le : f ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := ae_of_all _ fun ω ↦ by
    dsimp only [f]
    by_cases h : ω ∈ {ω' | T ω' ≤ ↑(0 + N)}
    · rw [Set.indicator_of_mem h, Pi.one_apply]
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have hce_le : μ[f | ℱ 0] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    (condExp_mono hf_int (integrable_const (1 : ℝ)) hf_le).trans_eq
      (by rw [condExp_const (ℱ.le 0) (1 : ℝ)])
  exact ((hcond 0).and hce_le |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2).exists.choose_spec

private lemma measureReal_gt_add_le_mul_of_condProb_ge (hT : IsStoppingTime ℱ T) {N : ℕ} {ε : ℝ}
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ε ≤ μ[{ω' | T ω' ≤ ↑(n + N)}.indicator (1 : Ω → ℝ) | ℱ n] ω) (n : ℕ) :
    μ.real {ω | (↑(n + N) : ℕ∞) < T ω} ≤ (1 - ε) * μ.real {ω | (n : ℕ∞) < T ω} := by
  let A : Set Ω := {ω | (n : ℕ∞) < T ω}
  let B : Set Ω := {ω | (↑(n + N) : ℕ∞) < T ω}
  let E : Set Ω := {ω | T ω ≤ ↑(n + N)}
  have hA_F : MeasurableSet[ℱ n] A := hT.measurableSet_gt n
  have hB_m0 : MeasurableSet B := ℱ.le (n + N) _ (hT.measurableSet_gt (n + N))
  have hE_m0 : MeasurableSet E := ℱ.le (n + N) _ (hT (n + N))
  have hB_sub_A : B ⊆ A := fun _ hω ↦ (WithTop.coe_le_coe.mpr (Nat.le_add_right n N)).trans_lt hω
  have hf_int : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hE_m0
  have hset_ge : ε * μ.real A ≤ ∫ ω in A, E.indicator (1 : Ω → ℝ) ω ∂μ :=
    calc ε * μ.real A = ∫ _ in A, ε ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, μ[E.indicator (1 : Ω → ℝ) | ℱ n] ω ∂μ :=
          setIntegral_mono_ae (integrable_const ε).integrableOn integrable_condExp.integrableOn
            (hcond n)
      _ = ∫ ω in A, E.indicator (1 : Ω → ℝ) ω ∂μ := setIntegral_condExp (ℱ.le n) hf_int hA_F
  have hind_eq : ∫ ω in A, E.indicator (1 : Ω → ℝ) ω ∂μ = μ.real (A ∩ E) := by
    simp only [setIntegral_indicator hE_m0, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hunion : A = (A ∩ E) ∪ B := by
    ext ω; simp only [A, B, E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    by_cases hle : T ω ≤ ↑(n + N)
    · simp only [hle, and_true, not_lt.mpr hle, or_false]
    · simp only [hle, and_false, false_or, not_le.mp hle, iff_true]; exact hB_sub_A (not_le.mp hle)
  have hdisj : Disjoint (A ∩ E) B := Set.disjoint_left.mpr fun ω h1 h2 ↦
    not_lt_of_ge (show T ω ≤ ↑(n + N) from h1.2) (show ↑(n + N) < T ω from h2)
  have hmeas_add : μ.real A = μ.real (A ∩ E) + μ.real B := by
    conv_lhs => rw [hunion]; exact measureReal_union hdisj hB_m0
  linarith

/-- **Geometric block tail decay under uniform conditional stopping probability**: if $T$ is a
stopping time and $\mathbb{P}(T \le n + N \mid \mathcal{F}_n) \ge \varepsilon$ almost surely for
all $n \in \mathbb{N}$, then $\mathbb{P}(T > k N) \le (1 - \varepsilon)^k$ for every $k \in
\mathbb{N}$. -/
theorem measureReal_gt_mul_le_pow_of_condProb_ge (hT : IsStoppingTime ℱ T) {N : ℕ} {ε : ℝ}
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ε ≤ μ[{ω' | T ω' ≤ ↑(n + N)}.indicator (1 : Ω → ℝ) | ℱ n] ω) (k : ℕ) :
    μ.real {ω | (↑(k * N) : ℕ∞) < T ω} ≤ (1 - ε) ^ k := by
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr (eps_le_one_of_condProb_ge hT hcond)
  induction k with
  | zero =>
    simpa only [zero_mul, Nat.cast_zero, pow_zero] using
      (measureReal_mono (Set.subset_univ {ω | (0 : ℕ∞) < T ω})).trans_eq probReal_univ
  | succ m ih =>
    calc μ.real {ω | (↑((m + 1) * N) : ℕ∞) < T ω}
        = μ.real {ω | (↑(m * N + N) : ℕ∞) < T ω} := by rw [Nat.succ_mul]
      _ ≤ (1 - ε) * μ.real {ω | (↑(m * N) : ℕ∞) < T ω} :=
          measureReal_gt_add_le_mul_of_condProb_ge hT hcond (m * N)
      _ ≤ (1 - ε) * (1 - ε) ^ m := mul_le_mul_of_nonneg_left ih h1mε
      _ = (1 - ε) ^ (m + 1) := by rw [pow_succ']

private lemma integral_minStoppingTime_eq_sum_tail (hT : IsStoppingTime ℱ T) (m : ℕ) :
    ∫ ω, (minStoppingTime T m ω : ℝ) ∂μ = ∑ l ∈ Finset.range m, μ.real {ω | (l : ℕ∞) < T ω} := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hset : MeasurableSet {ω | (k : ℕ∞) < T ω} := ℱ.le k _ (hT.measurableSet_gt k)
    have hpt : (fun ω ↦ (minStoppingTime T (k + 1) ω : ℝ)) =
        (fun ω ↦ (minStoppingTime T k ω : ℝ)) +
          {ω | (k : ℕ∞) < T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [Pi.add_apply]
      by_cases hgt : (k : ℕ∞) < T ω
      · have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ T ω := by
          cases hTω : T ω with
          | top => exact le_top
          | coe j =>
            rw [hTω] at hgt
            exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hgt))
        rw [minStoppingTime_of_ge hk1, minStoppingTime_of_ge hgt.le, Set.indicator_of_mem hgt]
        push_cast; ring
      · have hle : T ω ≤ (k : ℕ∞) := not_lt.mp hgt
        rw [minStoppingTime_of_le (hle.trans (WithTop.coe_le_coe.mpr (Nat.le_succ k))),
          minStoppingTime_of_le hle, Set.indicator_of_notMem hgt, add_zero]
    rw [Finset.sum_range_succ, ← ih, hpt,
      integral_add' (integrable_minStoppingTime hT k) ((integrable_const (1 : ℝ)).indicator hset),
      integral_indicator_const _ hset, smul_eq_mul, mul_one]

private lemma sum_pow_one_sub_le_inv {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 - ε) ^ k ≤ 1 / ε := by
  have h1m : 0 ≤ 1 - ε := sub_nonneg.mpr h1
  have hgeom : ε * ∑ k ∈ Finset.range M, (1 - ε) ^ k = 1 - (1 - ε) ^ M := by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  exact (le_div_iff₀' hε).mpr (by linarith [pow_nonneg h1m M])

/-- **Uniform conditional stopping expectation bound**: if $T$ is a stopping time and
$\mathbb{P}(T \le n + N \mid \mathcal{F}_n) \ge \varepsilon > 0$ almost surely for all $n \in
\mathbb{N}$, then $\mathbb{E}[T] \le N / \varepsilon < \infty$. -/
theorem lintegral_stoppingTime_le_of_condProb_ge (hT : IsStoppingTime ℱ T) {N : ℕ} {ε : ℝ}
    (hε : 0 < ε)
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ε ≤ μ[{ω' | T ω' ≤ ↑(n + N)}.indicator (1 : Ω → ℝ) | ℱ n] ω) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((N : ℝ) / ε) ∧ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ := by
  suffices hle : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((N : ℝ) / ε) from
    ⟨hle, hle.trans_lt ENNReal.ofReal_lt_top⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hstep0 := measureReal_gt_add_le_mul_of_condProb_ge hT hcond 0
    simp only [Nat.add_zero, Nat.cast_zero] at hstep0
    have hmul0 : ε * μ.real {ω | (0 : ℕ∞) < T ω} ≤ 0 := by linarith
    have hzero_real : μ.real {ω | (0 : ℕ∞) < T ω} = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hmul0 hε) measureReal_nonneg
    have hzero_meas : μ {ω | (0 : ℕ∞) < T ω} = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero_real
      exact hzero_real.resolve_right (measure_ne_top μ _)
    have hae0 : (fun ω ↦ (T ω : ℝ≥0∞)) =ᵐ[μ] 0 := by
      have hset_eq : {ω : Ω | (T ω : ℝ≥0∞) ≠ 0} = {ω | (0 : ℕ∞) < T ω} := by
        ext ω; cases T ω <;> simp
      rw [EventuallyEq, ae_iff]; simpa only [Pi.zero_apply, ne_eq, hset_eq] using hzero_meas
    rw [lintegral_congr_ae hae0, Pi.zero_def, lintegral_zero]; simp
  · have hε1 : ε ≤ 1 := eps_le_one_of_condProb_ge hT hcond
    have hblock : ∀ M : ℕ,
        ∑ l ∈ Finset.range (M * N), μ.real {ω | (l : ℕ∞) < T ω} ≤
          (N : ℝ) * ∑ k ∈ Finset.range M, (1 - ε) ^ k := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
        refine add_le_add ih ?_
        calc ∑ x ∈ Finset.range N, μ.real {ω | (↑(m * N + x) : ℕ∞) < T ω}
            ≤ ∑ _ ∈ Finset.range N, μ.real {ω | (↑(m * N) : ℕ∞) < T ω} := by
              refine Finset.sum_le_sum fun x _ ↦ measureReal_mono fun ω hω ↦ ?_
              exact (WithTop.coe_le_coe.mpr (Nat.le_add_right (m * N) x)).trans_lt hω
          _ = (N : ℝ) * μ.real {ω | (↑(m * N) : ℕ∞) < T ω} := by simp
          _ ≤ (N : ℝ) * (1 - ε) ^ m :=
              mul_le_mul_of_nonneg_left
                (measureReal_gt_mul_le_pow_of_condProb_ge hT hcond m) (Nat.cast_nonneg N)
    rw [lintegral_stoppingTime_eq_iSup hT]
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
    have hn_le : n ≤ n * N := Nat.le_mul_of_pos_right n hNpos
    calc ∫ ω, (minStoppingTime T n ω : ℝ) ∂μ
        ≤ ∫ ω, (minStoppingTime T (n * N) ω : ℝ) ∂μ :=
          integral_mono (integrable_minStoppingTime hT n)
            (integrable_minStoppingTime hT (n * N)) fun ω ↦
              Nat.cast_le.mpr (minStoppingTime_mono T ω hn_le)
      _ = ∑ l ∈ Finset.range (n * N), μ.real {ω | (l : ℕ∞) < T ω} :=
          integral_minStoppingTime_eq_sum_tail hT (n * N)
      _ ≤ (N : ℝ) * ∑ k ∈ Finset.range n, (1 - ε) ^ k := hblock n
      _ ≤ (N : ℝ) * (1 / ε) :=
          mul_le_mul_of_nonneg_left (sum_pow_one_sub_le_inv hε hε1 n) (Nat.cast_nonneg N)
      _ = (N : ℝ) / ε := mul_one_div (N : ℝ) ε

/-- **Finite stopping-time expectation under strict conditional stopping probability**: if $T$ is a
stopping time and $\mathbb{P}(T \le n + N \mid \mathcal{F}_n) > \varepsilon > 0$ almost surely for
all $n \in \mathbb{N}$, then $\mathbb{E}[T] < \infty$. -/
theorem lintegral_stoppingTime_lt_top_of_condProb_gt (hT : IsStoppingTime ℱ T) {N : ℕ} {ε : ℝ}
    (hε : 0 < ε)
    (hcond : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ε < μ[{ω' | T ω' ≤ ↑(n + N)}.indicator (1 : Ω → ℝ) | ℱ n] ω) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ :=
  (lintegral_stoppingTime_le_of_condProb_ge hT hε fun n ↦ (hcond n).mono fun _ ↦ le_of_lt).2

end ConditionalStoppingBound

/-! ### Predictable martingale transforms and stopped processes -/

section PredictableTransforms

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [SigmaFiniteFiltration μ ℱ]

/-- **Supermartingale preservation under nonnegative uniformly bounded predictable multipliers**:
if $X$ is a real-valued supermartingale, each multiplier $C_{k+1}$ is $\mathcal{F}_k$-measurable,
and $0 \le C_{k+1}(\omega) \le K$ for all $k$ and $\omega$, then the discrete martingale transform
$C \bullet X$ is a supermartingale. -/
theorem Supermartingale.martingaleTransform_of_nonneg_bdd {X C : ℕ → Ω → ℝ} {K : ℝ}
    (hX : Supermartingale X ℱ μ) (hC : ∀ k, Measurable[ℱ k] (C (k + 1)))
    (hbdd : ∀ k ω, 0 ≤ C (k + 1) ω ∧ C (k + 1) ω ≤ K) :
    Supermartingale (MeasureTheory.martingaleTransform C X) ℱ μ := by
  refine hX.martingaleTransform (fun k ↦ (hC k).stronglyMeasurable)
    (fun k ↦ ae_of_all _ fun ω ↦ (hbdd k ω).1) fun k ↦ ?_
  have hsmul : Integrable (fun ω ↦ C (k + 1) ω • (X (k + 1) ω - X k ω)) μ :=
    ((hX.integrable (k + 1)).sub (hX.integrable k)).bdd_smul K
      (((hC k).stronglyMeasurable.mono (ℱ.le k)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbdd k ω).1]
        exact (hbdd k ω).2)
  simpa only [smul_eq_mul] using hsmul

/-- Specialization of `MeasureTheory.Supermartingale.martingaleTransform_of_nonneg_bdd` to a
strongly predictable process `IsStronglyPredictable ℱ C`. -/
theorem Supermartingale.martingaleTransform_of_predictable_nonneg_bdd {X C : ℕ → Ω → ℝ} {K : ℝ}
    (hX : Supermartingale X ℱ μ) (hC : IsStronglyPredictable ℱ C)
    (hbdd : ∀ k ω, 0 ≤ C (k + 1) ω ∧ C (k + 1) ω ≤ K) :
    Supermartingale (MeasureTheory.martingaleTransform C X) ℱ μ :=
  Supermartingale.martingaleTransform_of_nonneg_bdd hX
    (fun k ↦ (hC.measurable_add_one k).measurable) hbdd

/-- **Martingale preservation under uniformly bounded predictable multipliers**: if $X$ is a
real-valued martingale, each multiplier $C_{k+1}$ is $\mathcal{F}_k$-measurable, and
$|C_{k+1}(\omega)| \le K$ for all $k$ and $\omega$, then the discrete martingale transform
$C \bullet X$ is a martingale. -/
theorem Martingale.martingaleTransform_of_abs_le {X C : ℕ → Ω → ℝ} {K : ℝ}
    (hX : Martingale X ℱ μ) (hC : ∀ k, Measurable[ℱ k] (C (k + 1)))
    (hbdd : ∀ k ω, |C (k + 1) ω| ≤ K) :
    Martingale (MeasureTheory.martingaleTransform C X) ℱ μ :=
  hX.martingaleTransform_of_bdd (R := fun _ ↦ K) (fun k ↦ (hC k).stronglyMeasurable)
    fun k ↦ ae_of_all _ (hbdd k)

/-- Specialization of `MeasureTheory.Martingale.martingaleTransform_of_abs_le` to a strongly
predictable process `IsStronglyPredictable ℱ C`. -/
theorem Martingale.martingaleTransform_of_predictable_abs_le {X C : ℕ → Ω → ℝ} {K : ℝ}
    (hX : Martingale X ℱ μ) (hC : IsStronglyPredictable ℱ C)
    (hbdd : ∀ k ω, |C (k + 1) ω| ≤ K) :
    Martingale (MeasureTheory.martingaleTransform C X) ℱ μ :=
  Martingale.martingaleTransform_of_abs_le hX
    (fun k ↦ (hC.measurable_add_one k).measurable) hbdd

/-- **`L²` predictable transform preservation for supermartingales**: if $X$ is a square-integrable
supermartingale and $C$ is a nonnegative predictable process with $C_{k+1} \in L^2(\mu)$ for every
$k \in \mathbb{N}$, then $C \bullet X$ is a supermartingale with no uniform pointwise bound on $C$.
-/
theorem Supermartingale.martingaleTransform_of_memLp_two {X C : ℕ → Ω → ℝ}
    (hX : Supermartingale X ℱ μ) (hC : ∀ k, Measurable[ℱ k] (C (k + 1)))
    (hnonneg : ∀ k ω, 0 ≤ C (k + 1) ω)
    (hC_L2 : ∀ k, MemLp (C (k + 1)) 2 μ) (hX_L2 : ∀ n, MemLp (X n) 2 μ) :
    Supermartingale (MeasureTheory.martingaleTransform C X) ℱ μ :=
  hX.martingaleTransform (fun k ↦ (hC k).stronglyMeasurable)
    (fun k ↦ ae_of_all _ (hnonneg k)) fun k ↦
      (hC_L2 k).integrable_mul ((hX_L2 (k + 1)).sub (hX_L2 k))

/-- **`L²` predictable transform preservation for martingales**: if $X$ is a square-integrable
martingale and each predictable multiplier $C_{k+1}$ lies in $L^2(\mu)$, then $C \bullet X$ is a
martingale with no uniform pointwise bound on $C$. -/
theorem Martingale.martingaleTransform_of_memLp_two {X C : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hC : ∀ k, Measurable[ℱ k] (C (k + 1)))
    (hC_L2 : ∀ k, MemLp (C (k + 1)) 2 μ) (hX_L2 : ∀ n, MemLp (X n) 2 μ) :
    Martingale (MeasureTheory.martingaleTransform C X) ℱ μ := by
  refine hX.martingaleTransform (fun k ↦ (hC k).stronglyMeasurable) fun k ↦ ?_
  have hpt : (fun ω ↦ C (k + 1) ω • (X (k + 1) ω - X k ω)) =
      C (k + 1) * (X (k + 1) - X k) := by
    ext ω; simp [smul_eq_mul]
  rw [hpt]
  exact (hC_L2 k).integrable_mul ((hX_L2 (k + 1)).sub (hX_L2 k))

end PredictableTransforms

section StoppedProcessAndExpectations

/-- Pathwise stopped-process increment identity:
$X^T_n(\omega) - X_0(\omega) = (H^T \bullet X)_n(\omega)$, where $H^T$ is the previsible stopping
indicator `stoppingIndicator T`. -/
theorem stoppedProcess_sub_zero_eq_martingaleTransform {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : ℕ → Ω → E) (T : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    stoppedProcess X T n ω - X 0 ω = martingaleTransform (stoppingIndicator T) X n ω := by
  rw [stoppedProcess_eq_add_martingaleTransform X T n ω, add_sub_cancel_left]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [SigmaFiniteFiltration μ ℱ]

/-- **Supermartingale stopping preservation**: if $T$ is a stopping time and $X$ is a
real-valued supermartingale on a $\sigma$-finite filtration, then the stopped process $X^T$ is a
supermartingale. -/
theorem Supermartingale.stoppedProcess_of_isStoppingTime {X : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hX : Supermartingale X ℱ μ) (hT : IsStoppingTime ℱ T) :
    Supermartingale (stoppedProcess X T) ℱ μ := by
  have hconst : Martingale (fun _ : ℕ ↦ X 0) ℱ μ :=
    martingale_const_fun ℱ μ (hX.stronglyMeasurable 0) (hX.integrable 0)
  have htf : Supermartingale (MeasureTheory.martingaleTransform (stoppingIndicator T) X) ℱ μ :=
    Supermartingale.martingaleTransform_of_nonneg_bdd hX (K := 1)
      (fun k ↦ (hT.stronglyMeasurable_stoppingIndicator_succ k).measurable)
      fun k ω ↦ ⟨stoppingIndicator_nonneg T (k + 1) ω, stoppingIndicator_le_one T (k + 1) ω⟩
  have heq : stoppedProcess X T =
      (fun _ : ℕ ↦ X 0) + MeasureTheory.martingaleTransform (stoppingIndicator T) X := by
    ext n ω; exact stoppedProcess_eq_add_martingaleTransform X T n ω
  exact heq ▸ hconst.supermartingale.add htf

/-- **Constant expectation of a discrete-time martingale**: for any martingale $M$ on a
$\sigma$-finite filtration and any horizon $n \in \mathbb{N}$,
$\mathbb{E}_\mu[M_n] = \mathbb{E}_\mu[M_0]$. -/
theorem Martingale.integral_eq_integral_zero {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (n : ℕ) :
    ∫ ω, M n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  rw [← integral_condExp (ℱ.le 0), integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le n))]

/-- **Constant expectation of a stopped martingale**: if $M$ is a martingale and $T$ is a stopping
time on a $\sigma$-finite filtration, then $\mathbb{E}_\mu[M_{T \wedge n}] = \mathbb{E}_\mu[M_0]$
for every $n \in \mathbb{N}$. -/
theorem Martingale.integral_stoppedProcess_eq_zero {M : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫ ω, stoppedProcess M T n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have hconst : Martingale (fun _ : ℕ ↦ M 0) ℱ μ :=
    martingale_const_fun ℱ μ (hM.stronglyMeasurable 0) (hM.integrable 0)
  have htf : Martingale (MeasureTheory.martingaleTransform (stoppingIndicator T) M) ℱ μ :=
    Martingale.martingaleTransform_of_abs_le hM (K := 1)
      (fun k ↦ (hT.stronglyMeasurable_stoppingIndicator_succ k).measurable) fun k ω ↦ by
        rw [← Real.norm_eq_abs]; exact norm_stoppingIndicator_le_one T (k + 1) ω
  have heq : stoppedProcess M T =
      (fun _ : ℕ ↦ M 0) + MeasureTheory.martingaleTransform (stoppingIndicator T) M := by
    ext k ω; exact stoppedProcess_eq_add_martingaleTransform M T k ω
  have hstop : Martingale (stoppedProcess M T) ℱ μ := heq ▸ hconst.add htf
  have h0 : stoppedProcess M T 0 = M 0 := by
    ext ω; exact stoppedProcess_eq_of_le (u := M) (i := 0) bot_le
  rw [Martingale.integral_eq_integral_zero hstop n, h0]

end StoppedProcessAndExpectations

/-! ### Doob's optional stopping theorem -/

section DoobOptionalStopping

private lemma abs_process_le_of_bdd_increment {Ω : Type*} {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc_step : ∀ n ω, |X (n + 1) ω - X n ω| ≤ c) (m : ℕ) (ω : Ω) :
    |X m ω| ≤ |X 0 ω| + c * (m : ℝ) := by
  have hdiff : |X m ω - X 0 ω| ≤ c * (m : ℝ) := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hsplit : X (k + 1) ω - X 0 ω = (X (k + 1) ω - X k ω) + (X k ω - X 0 ω) := by ring
      calc |X (k + 1) ω - X 0 ω| = |(X (k + 1) ω - X k ω) + (X k ω - X 0 ω)| := by rw [hsplit]
        _ ≤ |X (k + 1) ω - X k ω| + |X k ω - X 0 ω| := abs_add_le _ _
        _ ≤ c + c * (k : ℝ) := add_le_add (hc_step k ω) ih
        _ = c * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hadd : X m ω = X 0 ω + (X m ω - X 0 ω) := by ring
  calc |X m ω| = |X 0 ω + (X m ω - X 0 ω)| := congrArg abs hadd
    _ ≤ |X 0 ω| + |X m ω - X 0 ω| := abs_add_le _ _
    _ ≤ |X 0 ω| + c * (m : ℝ) := add_le_add le_rfl hdiff

private lemma stoppedValue_ae_eq_stoppedValueAtTop_of_ae_lt_top {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    (X : ℕ → Ω → ℝ) {T : Ω → ℕ∞} (hT_lt : ∀ᵐ ω ∂μ, T ω < ⊤) :
    stoppedValue X T =ᵐ[μ] stoppedValueAtTop X ℱ μ T := by
  filter_upwards [hT_lt] with ω hω
  lift T ω to ℕ using hω.ne with m hm
  exact (stoppedValue_of_eq hm.symm).trans (stoppedValueAtTop_of_eq_coe hm.symm).symm

private lemma stoppedValueAtTop_neg_ae_eq' {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} (M : ℕ → Ω → ℝ) (T : Ω → ℕ∞) :
    stoppedValueAtTop (-M) ℱ μ T =ᵐ[μ] -stoppedValueAtTop M ℱ μ T := by
  filter_upwards [ℱ.limitProcess_neg M] with ω hlim
  change stoppedValueAtTop (-M) ℱ μ T ω = -stoppedValueAtTop M ℱ μ T ω
  cases hTω : T ω with
  | top => rw [stoppedValueAtTop_of_eq_top hTω, stoppedValueAtTop_of_eq_top hTω]; exact hlim
  | coe n => rw [stoppedValueAtTop_of_eq_coe hTω, stoppedValueAtTop_of_eq_coe hTω]; rfl

private lemma doob_stoppedValue_hyps {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      ((∃ K : ℝ, ∀ n ω, |X n ω| ≤ K) ∧ ∀ᵐ ω ∂μ, T ω < ⊤) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |X (n + 1) ω - X n ω| ≤ k)) :
    ((∃ N : ℕ, ∀ ω, T ω ≤ N) ∨ (∃ K : ℝ, ∀ n ω, |X n ω| ≤ K) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |X (n + 1) ω - X n ω| ≤ k)) ∧
      (∀ᵐ ω ∂μ, T ω < ⊤) := by
  rcases h with ⟨N, hN⟩ | ⟨hK, hlt⟩ | ⟨hT_fin, hk⟩
  · exact ⟨Or.inl ⟨N, hN⟩, ae_of_all _ fun ω ↦ (hN ω).trans_lt (WithTop.coe_lt_top N)⟩
  · exact ⟨Or.inr (Or.inl hK), hlt⟩
  · refine ⟨Or.inr (Or.inr ⟨hT_fin, hk⟩), ?_⟩
    filter_upwards [ae_lt_top (measurable_toENNReal_stoppingTime hT) hT_fin.ne] with ω hω
    exact ENat.toENNReal_lt_top.mp hω

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- **Doob's optional stopping theorem (unified general form)**: let $X$ be a real-valued
supermartingale and $T$ a stopping time on a probability space. If
1. $T$ is uniformly bounded ($T(\omega) \le N$ for all $\omega$), or
2. $X$ is uniformly bounded ($|X_n(\omega)| \le K$ for all $n, \omega$, for an arbitrary stopping
   time $T : \Omega \to \mathbb{N} \cup \{\infty\}$), or
3. $\mathbb{E}[T] < \infty$ and $X$ has uniformly bounded increments
   ($|X_{n+1}(\omega) - X_n(\omega)| \le k$ for all $n, \omega$),
then the extended stopped value `stoppedValueAtTop X ℱ μ T` is integrable and
$\mathbb{E}[X_T] \le \mathbb{E}[X_0]$. -/
theorem Supermartingale.doob_optional_stopping_general {X : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hX : Supermartingale X ℱ μ) (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      (∃ K : ℝ, ∀ n ω, |X n ω| ≤ K) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |X (n + 1) ω - X n ω| ≤ k)) :
    Integrable (stoppedValueAtTop X ℱ μ T) μ ∧
      ∫ ω, stoppedValueAtTop X ℱ μ T ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
  rcases h with ⟨N, hN⟩ | ⟨K, hK⟩ | ⟨hT_fin, k, hk⟩
  · have hmin : (fun ω ↦ (minStoppingTime T N ω : ℕ∞)) = T := by
      ext ω; rw [coe_minStoppingTime, min_eq_left (hN ω)]
    rw [stoppedValueAtTop_eq_stoppedValue_of_le_const hN]
    exact ⟨hmin ▸ hX.integrable_stoppedValue_minStoppingTime hT N,
      hmin ▸ hX.integral_stoppedValue_min_le hT N⟩
  · let C : ℝ≥0 := ⟨max K 0 + 1, by positivity⟩
    have hui : UniformIntegrable X 1 μ := by
      refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
        (fun n ↦ (hX.integrable n).aestronglyMeasurable) fun _ _ ↦ ⟨C, fun n ↦ ?_⟩
      have hzero : {ω : Ω | C ≤ ‖X n ω‖₊}.indicator (X n) = 0 := by
        ext ω; refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
        have h1 : (C : ℝ) ≤ |X n ω| := by
          simpa only [coe_nnNorm, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hmem)
        have h2 : |X n ω| ≤ max K 0 := (hK n ω).trans (le_max_left K 0)
        have hC_val : (C : ℝ) = max K 0 + 1 := rfl
        linarith
      simp [hzero]
    refine ⟨hX.integrable_stoppedValueAtTop hui hT, ?_⟩
    have hanti := hX.integral_stoppedValueAtTop_antitone hui
      (isStoppingTime_const ℱ (0 : ℕ)) hT (fun _ ↦ bot_le)
    rwa [stoppedValueAtTop_const_coe X ℱ μ 0] at hanti
  · let c : ℝ := max k 0
    have hc_nn : 0 ≤ c := le_max_right k 0
    have hc_step : ∀ n ω, |X (n + 1) ω - X n ω| ≤ c :=
      fun n ω ↦ (hk n ω).trans (le_max_left k 0)
    have hmeas_T : Measurable (fun ω ↦ (T ω : ℝ≥0∞)) := measurable_toENNReal_stoppingTime hT
    have hae_lt : ∀ᵐ ω ∂μ, (T ω : ℝ≥0∞) < ⊤ := ae_lt_top hmeas_T hT_fin.ne
    let tReal : Ω → ℝ := fun ω ↦ (T ω : ℝ≥0∞).toReal
    have htReal_int : Integrable tReal μ := by
      refine ⟨hmeas_T.ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ ω, ‖tReal ω‖ₑ ∂μ) = ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_lt] with ω hω
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
      rwa [heq]
    let bound : Ω → ℝ := fun ω ↦ |X 0 ω| + c * tReal ω
    have hbound_int : Integrable bound μ := (hX.integrable 0).norm.add (htReal_int.const_mul c)
    let f : ℕ → Ω → ℝ := fun n ↦ stoppedValue X (fun ω ↦ (minStoppingTime T n ω : ℕ∞))
    have hf_bound : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ bound ω := fun n ↦ by
      filter_upwards [hae_lt] with ω hω
      rw [Real.norm_eq_abs]
      change |stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω| ≤ |X 0 ω| + c * tReal ω
      rw [stoppedValue_minStoppingTime]
      have h1 := abs_process_le_of_bdd_increment hc_step (minStoppingTime T n ω) ω
      have hmin_le : ((minStoppingTime T n ω : ℝ≥0∞)) ≤ (T ω : ℝ≥0∞) := by
        simpa only [ENat.toENNReal_coe] using
          ENat.toENNReal_mono ((coe_minStoppingTime T n ω).trans_le (min_le_left _ _))
      have hmin_real : (minStoppingTime T n ω : ℝ) ≤ tReal ω := by
        simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hω.ne hmin_le
      exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin_real hc_nn))
    have hf_tend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (stoppedValueAtTop X ℱ μ T ω)) := by
      filter_upwards [hae_lt] with ω hω
      lift T ω to ℕ using (ENat.toENNReal_lt_top.mp hω).ne with m hm
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun n hn ↦ ?_
      change stoppedValue X (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) ω =
        stoppedValueAtTop X ℱ μ T ω
      rw [stoppedValue_minStoppingTime, minStoppingTime_of_le (hm ▸ WithTop.coe_le_coe.mpr hn),
        ← hm, ENat.toNat_natCast, stoppedValueAtTop_of_eq_coe hm.symm]
    have hstop_meas : AEStronglyMeasurable (stoppedValueAtTop X ℱ μ T) μ :=
      ((hX.stronglyAdapted.stronglyMeasurable_stoppedValueAtTop hT).mono
        hT.measurableSpace_le).aestronglyMeasurable
    have hstop_bound : ∀ᵐ ω ∂μ, ‖stoppedValueAtTop X ℱ μ T ω‖ ≤ bound ω := by
      filter_upwards [hae_lt, ae_all_iff.mpr hf_bound] with ω hω hfb
      lift T ω to ℕ using (ENat.toENNReal_lt_top.mp hω).ne with m hm
      have heq_m : stoppedValueAtTop X ℱ μ T ω = f m ω := by
        change stoppedValueAtTop X ℱ μ T ω =
          stoppedValue X (fun ω' ↦ (minStoppingTime T m ω' : ℕ∞)) ω
        rw [stoppedValueAtTop_of_eq_coe hm.symm, stoppedValue_minStoppingTime,
          minStoppingTime_of_le (hm ▸ le_rfl), ← hm, ENat.toNat_natCast]
      exact heq_m ▸ hfb m
    have htend_int := tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hX.integrable_stoppedValue_minStoppingTime hT n).aestronglyMeasurable)
      hbound_int hf_bound hf_tend
    exact ⟨hbound_int.mono' hstop_meas hstop_bound,
      le_of_tendsto' htend_int fun n ↦ hX.integral_stoppedValue_min_le hT n⟩

/-- **Doob's optional stopping theorem (three-branch source form)**: if $T$ is a stopping time and
$X$ is a supermartingale on a probability space such that either $T$ is bounded, or $X$ is bounded
and $T = \infty$ almost surely, or $\mathbb{E}[T] < \infty$ with uniformly bounded increments
$|X_{n+1} - X_n| \le k$, then $\mathbb{E}[X_T] \le \mathbb{E}[X_0]$. -/
theorem Supermartingale.doob_optional_stopping {X : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hX : Supermartingale X ℱ μ) (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      ((∃ K : ℝ, ∀ n ω, |X n ω| ≤ K) ∧ ∀ᵐ ω ∂μ, T ω = ⊤) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |X (n + 1) ω - X n ω| ≤ k)) :
    ∫ ω, stoppedValueAtTop X ℱ μ T ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
  rcases h with h1 | h2 | h3
  · exact (Supermartingale.doob_optional_stopping_general hX hT (Or.inl h1)).2
  · exact (Supermartingale.doob_optional_stopping_general hX hT (Or.inr (Or.inl h2.1))).2
  · exact (Supermartingale.doob_optional_stopping_general hX hT (Or.inr (Or.inr h3))).2

/-- **Doob's optional stopping theorem for almost-surely finite stopping times (`stoppedValue`)**:
if $T$ is a stopping time and $X$ is a supermartingale on a probability space such that either $T$
is bounded, or $X$ is bounded and $T < \infty$ almost surely, or $\mathbb{E}[T] < \infty$ with
uniformly bounded increments $|X_{n+1} - X_n| \le k$, then
$\int \mathrm{stoppedValue}\,X\,T\,\mathrm{d}\mu \le \int X_0\,\mathrm{d}\mu$. -/
theorem Supermartingale.doob_optional_stopping_stoppedValue {X : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hX : Supermartingale X ℱ μ) (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      ((∃ K : ℝ, ∀ n ω, |X n ω| ≤ K) ∧ ∀ᵐ ω ∂μ, T ω < ⊤) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |X (n + 1) ω - X n ω| ≤ k)) :
    ∫ ω, stoppedValue X T ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
  obtain ⟨hgen_hyp, hae_lt⟩ := doob_stoppedValue_hyps hT h
  rw [integral_congr_ae (stoppedValue_ae_eq_stoppedValueAtTop_of_ae_lt_top X hae_lt)]
  exact (Supermartingale.doob_optional_stopping_general hX hT hgen_hyp).2

/-- **Doob's optional stopping theorem for martingales (unified general form)**: if $M$ is a
real-valued martingale and $T$ is a stopping time on a probability space satisfying any of the
three optional stopping conditions (bounded $T$, uniformly bounded $M$, or $\mathbb{E}[T] < \infty$
with uniformly bounded increments), then `stoppedValueAtTop M ℱ μ T` is integrable and
$\mathbb{E}[M_T] = \mathbb{E}[M_0]$. -/
theorem Martingale.doob_optional_stopping_general {M : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      (∃ K : ℝ, ∀ n ω, |M n ω| ≤ K) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |M (n + 1) ω - M n ω| ≤ k)) :
    Integrable (stoppedValueAtTop M ℱ μ T) μ ∧
      ∫ ω, stoppedValueAtTop M ℱ μ T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  obtain ⟨hint, hle⟩ := Supermartingale.doob_optional_stopping_general hM.supermartingale hT h
  have h_neg : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      (∃ K : ℝ, ∀ n ω, |(-M) n ω| ≤ K) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |(-M) (n + 1) ω - (-M) n ω| ≤ k) := by
    rcases h with h1 | ⟨K, hK⟩ | ⟨hT_fin, k, hk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨K, fun n ω ↦ by simpa only [Pi.neg_apply, abs_neg] using hK n ω⟩)
    · refine Or.inr (Or.inr ⟨hT_fin, k, fun n ω ↦ ?_⟩)
      have heq : (-M) (n + 1) ω - (-M) n ω = -(M (n + 1) ω - M n ω) := by
        simp only [Pi.neg_apply]; ring
      rw [heq, abs_neg]
      exact hk n ω
  have hle_neg := (Supermartingale.doob_optional_stopping_general hM.neg.supermartingale hT h_neg).2
  rw [integral_congr_ae (stoppedValueAtTop_neg_ae_eq' (ℱ := ℱ) (μ := μ) M T)] at hle_neg
  simp only [Pi.neg_apply, integral_neg] at hle_neg
  exact ⟨hint, le_antisymm hle (by linarith)⟩

/-- **Doob's optional stopping theorem for martingales at almost-surely finite stopping times**:
under bounded $T$, bounded $M$ with $T < \infty$ almost surely, or $\mathbb{E}[T] < \infty$ with
bounded increments, $\int \mathrm{stoppedValue}\,M\,T\,\mathrm{d}\mu = \int M_0\,\mathrm{d}\mu$. -/
theorem Martingale.doob_optional_stopping_stoppedValue {M : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T)
    (h : (∃ N : ℕ, ∀ ω, T ω ≤ N) ∨
      ((∃ K : ℝ, ∀ n ω, |M n ω| ≤ K) ∧ ∀ᵐ ω ∂μ, T ω < ⊤) ∨
      (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ < ⊤ ∧ ∃ k : ℝ, ∀ n ω, |M (n + 1) ω - M n ω| ≤ k)) :
    ∫ ω, stoppedValue M T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  obtain ⟨hgen_hyp, hae_lt⟩ := doob_stoppedValue_hyps hT h
  rw [integral_congr_ae (stoppedValue_ae_eq_stoppedValueAtTop_of_ae_lt_top M hae_lt)]
  exact (Martingale.doob_optional_stopping_general hM hT hgen_hyp).2

end DoobOptionalStopping

end Papers.arxiv_2407_11914
