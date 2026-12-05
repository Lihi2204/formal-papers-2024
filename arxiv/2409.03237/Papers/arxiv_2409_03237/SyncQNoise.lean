module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra, "Robust
   Q-Learning under Corrupted Rewards", arXiv:2409.03237 (v1), https://arxiv.org/abs/2409.03237.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03237.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Huber Sampling Verification and Synchronous Q-Learning Martingale Noise

Sufficient conditions for `IsHuberSyncSampling` together with measurability, $L^2$-integrability,
zero conditional expectation, and conditional second-moment bounds for the synchronous Q-learning
noise process (`arXiv:2409.03237v1`, Section 3, proof of `Theorem 1`).

## Main declarations

* `Papers.«arxiv-2409.03237».isHuberSyncSampling_of_indep`,
  `Papers.«arxiv-2409.03237».isHuberSyncSampling_of_indep_mixture`: sufficient conditions for
  `IsHuberSyncSampling` from step-wise independence and Huber mixture laws.
* `Papers.«arxiv-2409.03237».syncQProcess`, `Papers.«arxiv-2409.03237».measurable_syncQProcess`,
  `Papers.«arxiv-2409.03237».integrable_syncQProcess_sq`: adaptedness and square-integrability
  of the synchronous Q-learning iterate process.
* `Papers.«arxiv-2409.03237».noiseTerm`, `Papers.«arxiv-2409.03237».measurable_noiseTerm`,
  `Papers.«arxiv-2409.03237».integrable_noiseTerm_sq`,
  `Papers.«arxiv-2409.03237».condExp_noiseTerm_ae_zero`,
  `Papers.«arxiv-2409.03237».condExp_noiseTerm_sq_le`: martingale-difference and conditional
  variance properties of the empirical Bellman noise term.

## Source correspondence

* Section 3 (`\label{sec:Motivation}`), Eq. `(6)` (`\label{eqn:perturb_Bellman}`), and `Theorem 1`
  (`\label{thm:vulnerability}`): `isHuberSyncSampling_of_indep`,
  `isHuberSyncSampling_of_indep_mixture`, `syncQProcess`, `noiseTerm`,
  `condExp_noiseTerm_ae_zero`, `condExp_noiseTerm_sq_le`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology MeasureTheory
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2409_03237

/-! ### Huber Attack Model Verification Helpers -/

section HuberHelpers

/-- Construct `IsHuberSyncSampling` from step-wise independence with respect to `ℱ t`,
unconditional transition law `P`, unconditional mean `perturbedMeanReward ε R C`, and uniform
unconditional second-moment bound `M_bdd ^ 2`. -/
theorem isHuberSyncSampling_of_indep {S A Ω : Type*} [MeasurableSpace S]
    [DecidableEq S] [MeasurableSingletonClass S] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ε M_bdd : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M_bdd)
    {P : S → A → PMF S} {R C : S → A → ℝ}
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_indep : ∀ t s a,
      Indep (MeasurableSpace.comap (fun ω ↦ sNext t ω s a) ‹MeasurableSpace S›) (ℱ t) μ)
    (hy_indep : ∀ t s a,
      Indep (MeasurableSpace.comap (fun ω ↦ yObs t ω s a) inferInstance) (ℱ t) μ)
    (hy_sq_int : ∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ)
    (hy_sq_le : ∀ t s a, ∫ ω, (yObs t ω s a) ^ 2 ∂μ ≤ M_bdd ^ 2)
    (hy_mean : ∀ t s a, ∫ ω, yObs t ω s a ∂μ = perturbedMeanReward ε R C s a)
    (hs_law : ∀ t s a s', μ.real {ω | sNext t ω s a = s'} = (P s a s').toReal) :
    IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs := by
  refine ⟨hε₀, hε₁, hM, hs_meas, hy_meas, hy_sq_int, ?_, ?_, ?_⟩
  · intro t s a
    let mY := MeasurableSpace.comap (fun ω ↦ yObs t ω s a) inferInstance
    have hsm : StronglyMeasurable[mY] (fun ω ↦ (yObs t ω s a) ^ 2) :=
      ((Measurable.pow_const measurable_id 2).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq (m₁ := mY) (m₂ := ℱ t)
      (Measurable.comap_le ((hy_meas t s a).mono (ℱ.le (t + 1)) le_rfl))
      (ℱ.le t) hsm (hy_indep t s a)
    filter_upwards [hce] with ω hω
    rw [hω]
    exact hy_sq_le t s a
  · intro t s a
    let mY := MeasurableSpace.comap (fun ω ↦ yObs t ω s a) inferInstance
    have hsm : StronglyMeasurable[mY] (fun ω ↦ yObs t ω s a) :=
      (Measurable.of_comap_le le_rfl).stronglyMeasurable
    have hce := condExp_indep_eq (m₁ := mY) (m₂ := ℱ t)
      (Measurable.comap_le ((hy_meas t s a).mono (ℱ.le (t + 1)) le_rfl))
      (ℱ.le t) hsm (hy_indep t s a)
    filter_upwards [hce] with ω hω
    rw [hω, hy_mean t s a]
  · intro t s a s'
    let mS := MeasurableSpace.comap (fun ω ↦ sNext t ω s a) ‹MeasurableSpace S›
    have hmeas_ind : Measurable[mS] (fun ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0) := by
      convert ((measurable_const (a := (1 : ℝ))).indicator (measurableSet_singleton s')).comp
        (Measurable.of_comap_le le_rfl) using 1
      ext ω
      simp [Pi.single_apply, eq_comm]
    have hce := condExp_indep_eq (m₁ := mS) (m₂ := ℱ t)
      (Measurable.comap_le ((hs_meas t s a).mono (ℱ.le (t + 1)) le_rfl))
      (ℱ.le t) hmeas_ind.stronglyMeasurable (hs_indep t s a)
    filter_upwards [hce] with ω hω
    rw [hω]
    have hint : ∫ ω', (if sNext t ω' s a = s' then (1 : ℝ) else 0) ∂μ =
        μ.real {ω' | sNext t ω' s a = s'} := by
      have hset : MeasurableSet[mΩ] {ω' | sNext t ω' s a = s'} :=
        (hs_meas t s a).mono (ℱ.le (t + 1)) le_rfl (measurableSet_singleton s')
      have heq : (fun ω' ↦ if sNext t ω' s a = s' then (1 : ℝ) else 0) =
          {ω' | sNext t ω' s a = s'}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; simp [Set.indicator_apply]
      rw [heq, integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one]
    rw [hint, hs_law t s a s']

/-- Construct `IsHuberSyncSampling` when `yObs t · s a` has Huber mixture distribution
`(1 - ε) • R_dist s a + ε • C_dist s a` independent of `ℱ t`, and `sNext t · s a` has law
`(P s a).toMeasure` independent of `ℱ t` (`arXiv:2409.03237v1`, Section 3). -/
theorem isHuberSyncSampling_of_indep_mixture {S A Ω : Type*} [MeasurableSpace S]
    [DecidableEq S] [MeasurableSingletonClass S] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ε M_bdd : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M_bdd)
    {P : S → A → PMF S} {R C : S → A → ℝ}
    (R_dist C_dist : S → A → Measure ℝ)
    [∀ s a, IsProbabilityMeasure (R_dist s a)]
    [∀ s a, IsProbabilityMeasure (C_dist s a)]
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hs_indep : ∀ t s a,
      Indep (MeasurableSpace.comap (fun ω ↦ sNext t ω s a) ‹MeasurableSpace S›) (ℱ t) μ)
    (hy_indep : ∀ t s a,
      Indep (MeasurableSpace.comap (fun ω ↦ yObs t ω s a) inferInstance) (ℱ t) μ)
    (hR_sq_int : ∀ s a, Integrable (fun x : ℝ ↦ x ^ 2) (R_dist s a))
    (hC_sq_int : ∀ s a, Integrable (fun x : ℝ ↦ x ^ 2) (C_dist s a))
    (hR_sq_le : ∀ s a, ∫ x : ℝ, x ^ 2 ∂(R_dist s a) ≤ M_bdd ^ 2)
    (hC_sq_le : ∀ s a, ∫ x : ℝ, x ^ 2 ∂(C_dist s a) ≤ M_bdd ^ 2)
    (hR_mean : ∀ s a, ∫ x : ℝ, x ∂(R_dist s a) = R s a)
    (hC_mean : ∀ s a, ∫ x : ℝ, x ∂(C_dist s a) = C s a)
    (hy_law : ∀ t s a, Measure.map (fun ω ↦ yObs t ω s a) μ =
      ENNReal.ofReal (1 - ε) • R_dist s a + ENNReal.ofReal ε • C_dist s a)
    (hs_law : ∀ t s a, Measure.map (fun ω ↦ sNext t ω s a) μ = (P s a).toMeasure) :
    IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs := by
  have hy_aem : ∀ t s a, AEMeasurable (fun ω ↦ yObs t ω s a) μ := fun t s a ↦
    ((hy_meas t s a).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
  have hs_aem : ∀ t s a, AEMeasurable (fun ω ↦ sNext t ω s a) μ := fun t s a ↦
    ((hs_meas t s a).mono (ℱ.le (t + 1)) le_rfl).aemeasurable
  have hmix_sq_int : ∀ s a, Integrable (fun x : ℝ ↦ x ^ 2)
      (ENNReal.ofReal (1 - ε) • R_dist s a + ENNReal.ofReal ε • C_dist s a) := fun s a ↦
    ((hR_sq_int s a).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hC_sq_int s a).smul_measure ENNReal.ofReal_ne_top)
  have hR_int : ∀ s a, Integrable (fun x : ℝ ↦ x) (R_dist s a) := fun s a ↦
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (hR_sq_int s a)).integrable one_le_two
  have hC_int : ∀ s a, Integrable (fun x : ℝ ↦ x) (C_dist s a) := fun s a ↦
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (hC_sq_int s a)).integrable one_le_two
  have hmix_int : ∀ s a, Integrable (fun x : ℝ ↦ x)
      (ENNReal.ofReal (1 - ε) • R_dist s a + ENNReal.ofReal ε • C_dist s a) := fun s a ↦
    ((hR_int s a).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hC_int s a).smul_measure ENNReal.ofReal_ne_top)
  refine isHuberSyncSampling_of_indep hε₀ hε₁ hM hs_meas hy_meas hs_indep hy_indep ?_ ?_ ?_ ?_
  · intro t s a
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.map (fun ω ↦ yObs t ω s a) μ) := by
      rw [hy_law t s a]; exact hmix_sq_int s a
    exact (integrable_map_measure (Measurable.pow_const measurable_id 2).aestronglyMeasurable
      (hy_aem t s a)).mp h1
  · intro t s a
    have hmap := integral_map (hy_aem t s a)
      (Measurable.pow_const measurable_id 2).aestronglyMeasurable
    dsimp at hmap
    rw [← hmap, hy_law t s a, integral_add_measure
        ((hR_sq_int s a).smul_measure ENNReal.ofReal_ne_top)
        ((hC_sq_int s a).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁), ENNReal.toReal_ofReal hε₀,
      smul_eq_mul, smul_eq_mul]
    calc
      (1 - ε) * ∫ x : ℝ, x ^ 2 ∂R_dist s a + ε * ∫ x : ℝ, x ^ 2 ∂C_dist s a
        ≤ (1 - ε) * M_bdd ^ 2 + ε * M_bdd ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hR_sq_le s a) (sub_nonneg.mpr hε₁))
            (mul_le_mul_of_nonneg_left (hC_sq_le s a) hε₀)
      _ = M_bdd ^ 2 := by ring
  · intro t s a
    have hmap := integral_map (hy_aem t s a) aestronglyMeasurable_id
    dsimp at hmap
    rw [← hmap, hy_law t s a, integral_add_measure
        ((hR_int s a).smul_measure ENNReal.ofReal_ne_top)
        ((hC_int s a).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁), ENNReal.toReal_ofReal hε₀,
      smul_eq_mul, smul_eq_mul, hR_mean s a, hC_mean s a, perturbedMeanReward_apply]
  · intro t s a s'
    have hmap_apply : (Measure.map (fun ω ↦ sNext t ω s a) μ) {s'} =
        μ {ω | sNext t ω s a = s'} :=
      Measure.map_apply ((hs_meas t s a).mono (ℱ.le (t + 1)) le_rfl)
        (measurableSet_singleton s')
    rw [Measure.real, ← hmap_apply, hs_law t s a, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton s')]

end HuberHelpers

/-! ### Synchronous Q-Learning Process and Martingale-Difference Noise -/

section SyncQNoise

/-- Finite sum of Bochner-integrable real-valued functions is integrable. -/
lemma integrable_finset_sum' {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite nonempty supremum of measurable real-valued functions is measurable. -/
lemma measurable_finset_sup' {ι Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun ω ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i ω)) =
        fun ω ↦ max (f a ω) (s.sup' hs (fun i ↦ f i ω)) := by
      ext ω
      exact Finset.sup'_cons hs (fun i ↦ f i ω)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- Synchronous Q-learning iterate sequence $Q_t(\omega)$ viewed as a stochastic process on `Ω`. -/
@[expose] def syncQProcess {S A Ω : Type*} [Fintype A] [Nonempty A]
    (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) : S × A → ℝ :=
  syncQIter γ α (fun k s a ↦ sNext k ω s a) (fun k s a ↦ yObs k ω s a) (Q₀ ω) t

/-- Definitional unfolding of `syncQProcess`. -/
lemma syncQProcess_def {S A Ω : Type*} [Fintype A] [Nonempty A]
    (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) :
    syncQProcess γ α sNext yObs Q₀ t ω =
      syncQIter γ α (fun k s a ↦ sNext k ω s a) (fun k s a ↦ yObs k ω s a) (Q₀ ω) t := rfl

/-- Evaluation formula for `syncQProcess` at `(t, ω, sa)`. -/
@[simp] lemma syncQProcess_apply {S A Ω : Type*} [Fintype A] [Nonempty A]
    (γ : ℝ) (α : ℕ → ℝ) (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) (sa : S × A) :
    syncQProcess γ α sNext yObs Q₀ t ω sa =
      syncQIter γ α (fun k s a ↦ sNext k ω s a) (fun k s a ↦ yObs k ω s a) (Q₀ ω) t sa := rfl

/-- `syncQProcess · · (s, a)` at time `t` is `ℱ t`-measurable. -/
lemma measurable_syncQProcess {S A Ω : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (γ : ℝ) (α : ℕ → ℝ) {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (t : ℕ) (s : S) (a : A) :
    Measurable[ℱ t] (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (s, a)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  induction t generalizing s a with
  | zero => exact hQ₀_meas s a
  | succ t ih =>
    have hQt_succ : ∀ s' a',
        Measurable[ℱ (t + 1)] (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a')) :=
      fun s' a' ↦ (ih s' a').mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have hnext_val : ∀ a' ∈ (Finset.univ : Finset A),
        Measurable[ℱ (t + 1)]
          (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) := by
      intro a' _
      have heq : (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) =
          fun ω ↦ ∑ s' : S, if sNext t ω s a = s' then
            syncQProcess γ α sNext yObs Q₀ t ω (s', a') else 0 := by
        ext ω; simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun s' _ ↦ ?_
      exact Measurable.ite (hs_meas t s a (measurableSet_singleton s')) (hQt_succ s' a')
        measurable_const
    have hsup : Measurable[ℱ (t + 1)]
        (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) :=
      measurable_finset_sup' Finset.univ Finset.univ_nonempty _ hnext_val
    have heq_step : (fun ω ↦ syncQProcess γ α sNext yObs Q₀ (t + 1) ω (s, a)) =
        fun ω ↦ (1 - α t) * syncQProcess γ α sNext yObs Q₀ t ω (s, a) +
          α t * (yObs t ω s a + γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) := by
      ext ω; simp [syncQProcess]
    rw [heq_step]
    exact (measurable_const.mul (hQt_succ s a)).add
      (measurable_const.mul ((hy_meas t s a).add (measurable_const.mul hsup)))

private lemma sq_sup'_le_sum_sq {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s' : S) :
    (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))) ^ 2 ≤
      ∑ s : S, ∑ a : A, (Q (s, a)) ^ 2 := by
  obtain ⟨amax, _, hamax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' ↦ Q (s', a'))
  rw [hamax]
  have h1 : (Q (s', amax)) ^ 2 ≤ ∑ a : A, (Q (s', a)) ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ sq_nonneg (Q (s', a))) (Finset.mem_univ amax)
  have h2 : (∑ a : A, (Q (s', a)) ^ 2) ≤ ∑ s : S, ∑ a : A, (Q (s, a)) ^ 2 :=
    Finset.single_le_sum (f := fun s : S ↦ ∑ a : A, (Q (s, a)) ^ 2)
      (fun s _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _) (Finset.mem_univ s')
  exact h1.trans h2

/-- Square-integrability of `syncQProcess · · (s, a)` at every step `t`. -/
lemma integrable_syncQProcess_sq {S A Ω : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (γ : ℝ) (α : ℕ → ℝ) {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hy_sq_int : ∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ)
    (t : ℕ) (s : S) (a : A) :
    Integrable (fun ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) μ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  induction t generalizing s a with
  | zero => exact hQ₀_sq s a
  | succ t ih =>
    have hmeas : Measurable[mΩ] (fun ω ↦ (syncQProcess γ α sNext yObs Q₀ (t + 1) ω (s, a)) ^ 2) :=
      (Measurable.pow_const
        ((measurable_syncQProcess γ α hs_meas hy_meas hQ₀_meas (t + 1) s a).mono
          (ℱ.le (t + 1)) le_rfl) 2)
    have hdom_int : Integrable (fun ω ↦
        4 * ((1 - α t) ^ 2 * (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) +
        4 * ((α t) ^ 2 * (yObs t ω s a) ^ 2) +
        4 * ((α t * γ) ^ 2 * ∑ s' : S, ∑ a' : A,
          (syncQProcess γ α sNext yObs Q₀ t ω (s', a')) ^ 2)) μ := by
      have h1 := ((ih s a).const_mul ((1 - α t) ^ 2)).const_mul 4
      have h2 := ((hy_sq_int t s a).const_mul ((α t) ^ 2)).const_mul 4
      have h3 := ((integrable_finset_sum' Finset.univ (fun s' _ ↦
        ∑ a' : A, (syncQProcess γ α sNext yObs Q₀ t _ (s', a')) ^ 2)
        (fun s' _ ↦ integrable_finset_sum' Finset.univ
          (fun a' ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω (s', a')) ^ 2)
          (fun a' _ ↦ ih s' a'))).const_mul ((α t * γ) ^ 2)).const_mul 4
      exact (h1.add h2).add h3
    refine hdom_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hstep : syncQProcess γ α sNext yObs Q₀ (t + 1) ω (s, a) =
        (1 - α t) * syncQProcess γ α sNext yObs Q₀ t ω (s, a) +
        α t * yObs t ω s a +
        (α t * γ) * Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) := by
      simp only [syncQProcess, syncQIter_succ, syncQStep_apply, empQBellmanOp_apply]
      ring
    have h3 : ∀ u v w : ℝ, (u + v + w) ^ 2 ≤ 4 * u ^ 2 + 4 * v ^ 2 + 4 * w ^ 2 := fun u v w ↦ by
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w),
        sq_nonneg u, sq_nonneg v, sq_nonneg w]
    rw [hstep]
    calc
      ((1 - α t) * syncQProcess γ α sNext yObs Q₀ t ω (s, a) +
          α t * yObs t ω s a +
          (α t * γ) * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) ^ 2
        ≤ 4 * ((1 - α t) * syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 +
          4 * (α t * yObs t ω s a) ^ 2 +
          4 * ((α t * γ) * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) ^ 2 := h3 _ _ _
      _ ≤ 4 * ((1 - α t) ^ 2 * (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) +
          4 * ((α t) ^ 2 * (yObs t ω s a) ^ 2) +
          4 * ((α t * γ) ^ 2 * ∑ s' : S, ∑ a' : A,
            (syncQProcess γ α sNext yObs Q₀ t ω (s', a')) ^ 2) := by
        have hsup_sq := sq_sup'_le_sum_sq (syncQProcess γ α sNext yObs Q₀ t ω) (sNext t ω s a)
        have hmul : ((α t * γ) * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) ^ 2 ≤
            (α t * γ) ^ 2 * ∑ s' : S, ∑ a' : A,
              (syncQProcess γ α sNext yObs Q₀ t ω (s', a')) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hsup_sq (sq_nonneg _)
        linarith [show ((1 - α t) * syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 =
            (1 - α t) ^ 2 * (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 by ring,
          show (α t * yObs t ω s a) ^ 2 = (α t) ^ 2 * (yObs t ω s a) ^ 2 by ring]

/-- One-step martingale-difference noise $w_t(s, a) = (\mathcal{T}_t Q_t)(s, a) -
(\tilde{\mathcal{T}}^*_c Q_t)(s, a)$ of synchronous Q-learning under a Huber reward attack. -/
@[expose] def noiseTerm {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) (sa : S × A) : ℝ :=
  empQBellmanOp γ (sNext t ω) (yObs t ω) (syncQProcess γ α sNext yObs Q₀ t ω) sa -
    qBellmanOp P (perturbedMeanReward ε R C) γ (syncQProcess γ α sNext yObs Q₀ t ω) sa

/-- Definitional unfolding of `noiseTerm`. -/
lemma noiseTerm_def {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) :
    noiseTerm γ ε α P R C sNext yObs Q₀ t ω = fun sa ↦
      empQBellmanOp γ (sNext t ω) (yObs t ω) (syncQProcess γ α sNext yObs Q₀ t ω) sa -
        qBellmanOp P (perturbedMeanReward ε R C) γ (syncQProcess γ α sNext yObs Q₀ t ω) sa := rfl

/-- Evaluation formula for `noiseTerm` at `sa`. -/
@[simp] lemma noiseTerm_apply {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (t : ℕ) (ω : Ω) (sa : S × A) :
    noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa =
      empQBellmanOp γ (sNext t ω) (yObs t ω) (syncQProcess γ α sNext yObs Q₀ t ω) sa -
        qBellmanOp P (perturbedMeanReward ε R C) γ (syncQProcess γ α sNext yObs Q₀ t ω) sa := rfl

/-- `noiseTerm` at step `t` is `ℱ (t + 1)`-measurable. -/
lemma measurable_noiseTerm {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (t : ℕ) (sa : S × A) :
    Measurable[ℱ (t + 1)] (fun ω ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) := by
  classical
  rcases sa with ⟨s, a⟩
  have hQt_succ : ∀ s' a',
      Measurable[ℱ (t + 1)] (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a')) :=
    fun s' a' ↦
      (measurable_syncQProcess γ α hs_meas hy_meas hQ₀_meas t s' a').mono
        (ℱ.mono (Nat.le_succ t)) le_rfl
  have hnext_val : ∀ a' ∈ (Finset.univ : Finset A),
      Measurable[ℱ (t + 1)]
        (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) := by
    intro a' _
    have heq : (fun ω ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) =
        fun ω ↦ ∑ s' : S, if sNext t ω s a = s' then
          syncQProcess γ α sNext yObs Q₀ t ω (s', a') else 0 := by
      ext ω; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun s' _ ↦ ?_
    exact Measurable.ite (hs_meas t s a (measurableSet_singleton s')) (hQt_succ s' a')
      measurable_const
  have hsup1 : Measurable[ℱ (t + 1)]
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) :=
    measurable_finset_sup' Finset.univ Finset.univ_nonempty _ hnext_val
  have hsup2 : ∀ s', Measurable[ℱ (t + 1)]
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a'))) := fun s' ↦
    measurable_finset_sup' Finset.univ Finset.univ_nonempty _ (fun a' _ ↦ hQt_succ s' a')
  have heq : (fun ω ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω (s, a)) =
      fun ω ↦ (yObs t ω s a + γ * Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a'))) -
        (perturbedMeanReward ε R C s a + γ * ∑ s' : S, (P s a s').toReal *
          Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a'))) := by
    ext ω; simp [noiseTerm]
  rw [heq]
  exact ((hy_meas t s a).add (measurable_const.mul hsup1)).sub
    (measurable_const.add (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun s' _ ↦ measurable_const.mul (hsup2 s'))))

private lemma noiseTerm_sq_le {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    (sNext : ℕ → Ω → S → A → S) (yObs : ℕ → Ω → S → A → ℝ)
    (Q₀ : Ω → S × A → ℝ) (Qstar : S × A → ℝ) (t : ℕ) (ω : Ω) (sa : S × A) :
    (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2 ≤
      4 * (yObs t ω sa.1 sa.2) ^ 2 + 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
      16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
      16 * γ ^ 2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 := by
  let M : S → ℝ := fun s' ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a'))
  have hM_sq : ∀ s', (M s') ^ 2 ≤ ∑ s : S, ∑ a : A,
      (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := fun s' ↦
    sq_sup'_le_sum_sq (syncQProcess γ α sNext yObs Q₀ t ω) s'
  have hsum_sq : (∑ s' : S, (P sa.1 sa.2 s').toReal * M s') ^ 2 ≤
      ∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun s' ↦ Real.sqrt (P sa.1 sa.2 s').toReal)
      (fun s' ↦ Real.sqrt (P sa.1 sa.2 s').toReal * M s')
    have h1 : (∑ s' : S, Real.sqrt (P sa.1 sa.2 s').toReal *
        (Real.sqrt (P sa.1 sa.2 s').toReal * M s')) =
        ∑ s' : S, (P sa.1 sa.2 s').toReal * M s' :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have h2 : (∑ s' : S, Real.sqrt (P sa.1 sa.2 s').toReal ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one]
    have h3 : (∑ s' : S, (Real.sqrt (P sa.1 sa.2 s').toReal * M s') ^ 2) ≤
        ∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := by
      calc
        ∑ s' : S, (Real.sqrt (P sa.1 sa.2 s').toReal * M s') ^ 2
          = ∑ s' : S, (P sa.1 sa.2 s').toReal * (M s') ^ 2 :=
            Finset.sum_congr rfl fun s' _ ↦ by
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal *
              (∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hM_sq s') ENNReal.toReal_nonneg
        _ = ∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [h1, h2, one_mul] at hcs
    exact hcs.trans h3
  have hsum_pair : (∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) ≤
      2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
      2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 := by
    have hprod : (∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) =
        ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa') ^ 2 :=
      (Fintype.sum_prod_type' (fun s a ↦ (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2)).symm
    rw [hprod, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun sa' _ ↦ ?_
    nlinarith [sq_nonneg (syncQProcess γ α sNext yObs Q₀ t ω sa' - 2 * Qstar sa')]
  have hw_eq : noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa =
      (yObs t ω sa.1 sa.2 - perturbedMeanReward ε R C sa.1 sa.2) +
      (γ * M (sNext t ω sa.1 sa.2) - γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * M s') := by
    simp only [noiseTerm, empQBellmanOp_def, qBellmanOp_def, M]
    ring
  rw [hw_eq]
  have h4 : ∀ u v w z : ℝ, (u - v + (w - z)) ^ 2 ≤ 4 * u ^ 2 + 4 * v ^ 2 + 4 * w ^ 2 + 4 * z ^ 2 :=
    fun u v w z ↦ by
      nlinarith [sq_nonneg (u + v), sq_nonneg (w + z), sq_nonneg (u - v - (w - z))]
  have hstep1 := h4 (yObs t ω sa.1 sa.2) (perturbedMeanReward ε R C sa.1 sa.2)
    (γ * M (sNext t ω sa.1 sa.2)) (γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * M s')
  have ha : 4 * (γ * M (sNext t ω sa.1 sa.2)) ^ 2 ≤
      4 * γ ^ 2 * ∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left (hM_sq (sNext t ω sa.1 sa.2)) (sq_nonneg γ)
    linarith
  have hb : 4 * (γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * M s') ^ 2 ≤
      4 * γ ^ 2 * ∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2 := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg γ)
    linarith
  have hc : 8 * γ ^ 2 * (∑ s : S, ∑ a : A, (syncQProcess γ α sNext yObs Q₀ t ω (s, a)) ^ 2) ≤
      16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
      16 * γ ^ 2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsum_pair (by positivity : 0 ≤ 8 * γ ^ 2)
    linarith
  linarith

/-- Square-integrability of `noiseTerm` at every step `t`. -/
lemma integrable_noiseTerm_sq {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (γ ε : ℝ) (α : ℕ → ℝ) (P : S → A → PMF S) (R C : S → A → ℝ)
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hs_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ sNext t ω s a))
    (hy_meas : ∀ t s a, Measurable[ℱ (t + 1)] (fun ω ↦ yObs t ω s a))
    (hy_sq_int : ∀ t s a, Integrable (fun ω ↦ (yObs t ω s a) ^ 2) μ)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ)
    (t : ℕ) (sa : S × A) :
    Integrable (fun ω ↦ (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2) μ := by
  have hmeas : Measurable[mΩ] (fun ω ↦ (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2) :=
    Measurable.pow_const
      ((measurable_noiseTerm γ ε α P R C hs_meas hy_meas hQ₀_meas t sa).mono
        (ℱ.le (t + 1)) le_rfl) 2
  have hdom : Integrable (fun ω ↦
      4 * (yObs t ω sa.1 sa.2) ^ 2 + 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
      16 * γ ^ 2 * ∑ _sa' : S × A, (0 : ℝ) ^ 2 +
      16 * γ ^ 2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - 0) ^ 2) μ := by
    refine ((((hy_sq_int t sa.1 sa.2).const_mul 4).add (integrable_const _)).add
      (integrable_const _)).add ?_
    refine (integrable_finset_sum' Finset.univ
      (fun sa' ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω sa' - 0) ^ 2)
      fun sa' _ ↦ ?_).const_mul _
    simpa using
      integrable_syncQProcess_sq γ α hs_meas hy_meas hy_sq_int hQ₀_meas hQ₀_sq t sa'.1 sa'.2
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact noiseTerm_sq_le γ ε α P R C sNext yObs Q₀ (fun _ ↦ 0) t ω sa

/-- Martingale-difference property $\mathbb{E}[w_t(s, a) \mid \mathcal{F}_t] = 0$ a.s. -/
lemma condExp_noiseTerm_ae_zero {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [DecidableEq S] [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {γ ε M_bdd : ℝ} {α : ℕ → ℝ} {P : S → A → PMF S} {R C : S → A → ℝ}
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hhuber : IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ)
    (t : ℕ) (sa : S × A) :
    μ[fun ω ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa | ℱ t] =ᵐ[μ] 0 := by
  rcases hhuber with ⟨_, _, _, hs_meas, hy_meas, hy_sq_int, _, hy_mean, hs_law⟩
  rcases sa with ⟨s, a⟩
  let M : S → Ω → ℝ := fun s' ω ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a'))
  have hM_meas : ∀ s', Measurable[ℱ t] (M s') := fun s' ↦
    measurable_finset_sup' Finset.univ Finset.univ_nonempty _
      (fun a' _ ↦ measurable_syncQProcess γ α hs_meas hy_meas hQ₀_meas t s' a')
  have hM_int : ∀ s', Integrable (M s') μ := by
    intro s'
    have hm : Measurable[mΩ] (M s') := (hM_meas s').mono (ℱ.le t) le_rfl
    have hsq : Integrable (fun ω ↦ (M s' ω) ^ 2) μ := by
      refine (integrable_finset_sum' Finset.univ (fun s₁ ω ↦
        ∑ a₁ : A, (syncQProcess γ α sNext yObs Q₀ t ω (s₁, a₁)) ^ 2)
        (fun s₁ _ ↦ integrable_finset_sum' Finset.univ
          (fun a₁ ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω (s₁, a₁)) ^ 2)
          (fun a₁ _ ↦ integrable_syncQProcess_sq γ α hs_meas hy_meas hy_sq_int
            hQ₀_meas hQ₀_sq t s₁ a₁))).mono'
        (hm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_sup'_le_sum_sq _ s'
    exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq).integrable one_le_two
  let ind : S → Ω → ℝ := fun s' ω ↦ if sNext t ω s a = s' then (1 : ℝ) else 0
  have hind_meas : ∀ s', Measurable[mΩ] (ind s') := by
    intro s'
    have hset : MeasurableSet[mΩ] {ω | sNext t ω s a = s'} :=
      (hs_meas t s a).mono (ℱ.le (t + 1)) le_rfl (measurableSet_singleton s')
    convert (measurable_const (a := (1 : ℝ))).indicator hset using 1
    ext ω; simp [ind, Set.indicator_apply]
  have hind_int : ∀ s', Integrable (ind s') μ := by
    intro s'
    refine (integrable_const (1 : ℝ)).mono' (hind_meas s').aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [ind]; split_ifs <;> norm_num
  have hprod_int : ∀ s', Integrable (M s' * ind s') μ := by
    intro s'
    refine (hM_int s').norm.mono'
      (((hM_meas s').mono (ℱ.le t) le_rfl).mul (hind_meas s')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have hle : |ind s' ω| ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
    nlinarith [abs_nonneg (M s' ω)]
  have hy_int : Integrable (fun ω ↦ yObs t ω s a) μ :=
    ((memLp_two_iff_integrable_sq
      ((hy_meas t s a).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable).mpr
      (hy_sq_int t s a)).integrable one_le_two
  have hdecomp : (fun ω ↦ noiseTerm γ ε α P R C sNext yObs Q₀ t ω (s, a)) =
      (fun ω ↦ yObs t ω s a) - (fun _ ↦ perturbedMeanReward ε R C s a) +
      γ • ∑ s' : S, (M s' * ind s' - (P s a s').toReal • M s') := by
    ext ω
    simp only [noiseTerm, empQBellmanOp_apply, qBellmanOp_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, M, ind]
    have hpick : Finset.univ.sup' Finset.univ_nonempty
        (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (sNext t ω s a, a')) =
        ∑ s' : S, (Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ syncQProcess γ α sNext yObs Q₀ t ω (s', a'))) *
          (if sNext t ω s a = s' then (1 : ℝ) else 0) := by
      simp
    rw [hpick, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum_fn : (∑ s' : S, (M s' * ind s' - (P s a s').toReal • M s')) =
      fun ω ↦ ∑ s' : S, (M s' * ind s' - (P s a s').toReal • M s') ω := by
    ext ω; simp
  have hce1 := condExp_add (m := ℱ t)
    (hy_int.sub (integrable_const (perturbedMeanReward ε R C s a)))
    ((integrable_finset_sum' Finset.univ (fun s' ω ↦ (M s' * ind s' - (P s a s').toReal • M s') ω)
      fun s' _ ↦ (hprod_int s').sub ((hM_int s').const_mul _)).smul γ)
  have hce_sub := condExp_sub (m := ℱ t) hy_int (integrable_const (perturbedMeanReward ε R C s a))
  have hce_smul := condExp_smul (m₀ := mΩ) (μ := μ) γ
    (fun ω ↦ ∑ s' : S, (M s' * ind s' - (P s a s').toReal • M s') ω) (ℱ t)
  have hce_sum : μ[fun ω ↦ ∑ s' : S, (M s' * ind s' - (P s a s').toReal • M s') ω | ℱ t] =ᵐ[μ]
      ∑ s' : S, μ[M s' * ind s' - (P s a s').toReal • M s' | ℱ t] := by
    classical
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Filter.EventuallyEq.of_eq (condExp_const (ℱ.le t) (0 : ℝ))
    | @insert a₁ S₁ ha₁ ih =>
      simp only [Finset.sum_insert ha₁]
      have hadd := condExp_add (m := ℱ t)
        ((hprod_int a₁).sub ((hM_int a₁).smul (P s a a₁).toReal))
        (integrable_finset_sum' S₁ (fun s' ω ↦ (M s' * ind s' - (P s a s').toReal • M s') ω)
          fun s' _ ↦ (hprod_int s').sub ((hM_int s').smul (P s a s').toReal))
      filter_upwards [hadd, ih] with ω h1 h2
      simp only [Finset.sum_apply, Pi.add_apply] at h1 h2 ⊢
      exact h1.trans (congrArg _ h2)
  have hterm : ∀ s' ∈ Finset.univ,
      μ[M s' * ind s' - (P s a s').toReal • M s' | ℱ t] =ᵐ[μ] 0 := by
    intro s' _
    have hs1 := condExp_sub (m := ℱ t) (hprod_int s') ((hM_int s').smul (P s a s').toReal)
    have hs2 := condExp_mul_of_stronglyMeasurable_left (hM_meas s').stronglyMeasurable
      (hprod_int s') (hind_int s')
    have hs3 := condExp_smul (m₀ := mΩ) (μ := μ) ((P s a s').toReal) (M s') (ℱ t)
    filter_upwards [hs1, hs2, hs3, hs_law t s a s'] with ω h1 h2 h3 hω
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ind]
      at h1 h2 h3 ⊢
    rw [condExp_of_stronglyMeasurable (ℱ.le t) (hM_meas s').stronglyMeasurable (hM_int s')] at h3
    rw [h1, h2, h3, hω]
    ring
  have hsum_ae : ∀ᵐ ω ∂μ, ∀ s' ∈ Finset.univ,
      μ[M s' * ind s' - (P s a s').toReal • M s' | ℱ t] ω = 0 :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr hterm
  rw [hdecomp, hsum_fn]
  filter_upwards [hce1, hce_sub, hce_smul, hce_sum, hy_mean t s a, hsum_ae] with
    ω h1 h2 h3 h4 hωy hωs
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.zero_apply] at h1 h2 h3 h4 ⊢
  rw [condExp_const (ℱ.le t) (perturbedMeanReward ε R C s a)] at h2
  rw [h1, h2, h3, h4, hωy, Finset.sum_eq_zero (fun s' hs' ↦ hωs s' hs')]
  ring

/-- Conditional second-moment bound on `noiseTerm` given $\mathcal{F}_t$. -/
lemma condExp_noiseTerm_sq_le {S A Ω : Type*} [Fintype S] [MeasurableSpace S]
    [DecidableEq S] [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {γ ε M_bdd : ℝ} {α : ℕ → ℝ} {P : S → A → PMF S} {R C : S → A → ℝ}
    {sNext : ℕ → Ω → S → A → S} {yObs : ℕ → Ω → S → A → ℝ}
    {Q₀ : Ω → S × A → ℝ}
    (hhuber : IsHuberSyncSampling μ ℱ ε M_bdd P R C sNext yObs)
    (hQ₀_meas : ∀ s a, Measurable[ℱ 0] (fun ω ↦ Q₀ ω (s, a)))
    (hQ₀_sq : ∀ s a, Integrable (fun ω ↦ (Q₀ ω (s, a)) ^ 2) μ)
    (Qstar : S × A → ℝ) (t : ℕ) (sa : S × A) :
    μ[fun ω ↦ (noiseTerm γ ε α P R C sNext yObs Q₀ t ω sa) ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ 4 * M_bdd ^ 2 + 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
        16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
        16 * γ ^ 2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2 := by
  rcases hhuber with ⟨_, _, _, hs_meas, hy_meas, hy_sq_int, hy_sq_le, _, _⟩
  let tail : Ω → ℝ := fun ω ↦ 4 * (perturbedMeanReward ε R C sa.1 sa.2) ^ 2 +
    16 * γ ^ 2 * ∑ sa' : S × A, (Qstar sa') ^ 2 +
    16 * γ ^ 2 * ∑ sa' : S × A, (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2
  have hQ_int : ∀ sa' : S × A,
      Integrable (fun ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω sa') ^ 2) μ := fun sa' ↦
    integrable_syncQProcess_sq γ α hs_meas hy_meas hy_sq_int hQ₀_meas hQ₀_sq t sa'.1 sa'.2
  have hdiff_int : ∀ sa' : S × A,
      Integrable (fun ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2) μ := by
    intro sa'
    have hm : Measurable[mΩ] (fun ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2) :=
      (((measurable_syncQProcess γ α hs_meas hy_meas hQ₀_meas t sa'.1 sa'.2).mono
        (ℱ.le t) le_rfl).sub measurable_const).pow_const 2
    refine (((hQ_int sa').const_mul 2).add (integrable_const (2 * (Qstar sa') ^ 2))).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (syncQProcess γ α sNext yObs Q₀ t ω sa' + Qstar sa')]
  have htail_sm : StronglyMeasurable[ℱ t] tail := by
    refine ((stronglyMeasurable_const.add stronglyMeasurable_const).add ?_)
    refine StronglyMeasurable.const_mul ?_ _
    exact (Finset.measurable_sum Finset.univ fun sa' _ ↦
      (((measurable_syncQProcess γ α hs_meas hy_meas hQ₀_meas t sa'.1 sa'.2).sub
        measurable_const).pow_const 2)).stronglyMeasurable
  have htail_int : Integrable tail μ := by
    refine ((integrable_const _).add (integrable_const _)).add ?_
    exact (integrable_finset_sum' Finset.univ
      (fun sa' ω ↦ (syncQProcess γ α sNext yObs Q₀ t ω sa' - Qstar sa') ^ 2)
      fun sa' _ ↦ hdiff_int sa').const_mul _
  have hmono := condExp_mono (m := ℱ t)
    (integrable_noiseTerm_sq γ ε α P R C hs_meas hy_meas hy_sq_int hQ₀_meas hQ₀_sq t sa)
    (((hy_sq_int t sa.1 sa.2).smul (4 : ℝ)).add htail_int)
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tail, ← add_assoc]
      exact noiseTerm_sq_le γ ε α P R C sNext yObs Q₀ Qstar t ω sa)
  have hce2 := condExp_add (m := ℱ t) ((hy_sq_int t sa.1 sa.2).smul (4 : ℝ)) htail_int
  have hce_sm := condExp_smul (m₀ := mΩ) (μ := μ) (4 : ℝ) (fun ω ↦ (yObs t ω sa.1 sa.2) ^ 2) (ℱ t)
  rw [condExp_of_stronglyMeasurable (ℱ.le t) htail_sm htail_int] at hce2
  filter_upwards [hmono, hce2, hce_sm, hy_sq_le t sa.1 sa.2] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tail] at h1 h2 h3
  linarith

end SyncQNoise

end Papers.arxiv_2409_03237
