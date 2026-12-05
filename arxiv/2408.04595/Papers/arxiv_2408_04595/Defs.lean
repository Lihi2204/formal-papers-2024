module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Multi-Armed Bandit, UCB Algorithm, and Stability Definitions

This module defines the multi-armed bandit quantities, the Upper Confidence Bound (UCB) selection
rule, arm-pull stability, the characteristic equation for asymptotic pull counts, near-optimal arm
sets, and confidence intervals studied in Khamaru and Zhang (arXiv:2408.04595v1).

## Main declarations

* `Papers.«arxiv-2408.04595».pullCount`, `Papers.«arxiv-2408.04595».armSum`,
  `Papers.«arxiv-2408.04595».sampleMean`, `Papers.«arxiv-2408.04595».sampleVar`,
  `Papers.«arxiv-2408.04595».regret`: empirical arm pull counts, sample sums, sample means,
  sample variances, and expected regret over rounds `1, ..., T`.
* `Papers.«arxiv-2408.04595».ucbIndex`, `Papers.«arxiv-2408.04595».IsUCBAllocation`,
  `Papers.«arxiv-2408.04595».ucbPolicyArms`, `Papers.«arxiv-2408.04595».ucbPolicyRewards`:
  the UCB algorithm and a constructive deterministic UCB policy.
* `Papers.«arxiv-2408.04595».IsRewardTableRealization`,
  `Papers.«arxiv-2408.04595».IsSubgaussianBanditEnv`: sequential reward-table coupling and
  sub-Gaussian multi-armed bandit environment specification.
* `Papers.«arxiv-2408.04595».IsArmStable`, `Papers.«arxiv-2408.04595».charEq`,
  `Papers.«arxiv-2408.04595».nStarOpt`, `Papers.«arxiv-2408.04595».nearOptimalArms`,
  `Papers.«arxiv-2408.04595».lilScale`, `Papers.«arxiv-2408.04595».goodEvent`,
  `Papers.«arxiv-2408.04595».confInterval`: asymptotic stability, characteristic equation,
  near-optimal arms, high-probability concentration event, and confidence intervals.

## Source correspondence

Corresponds to `arXiv:2408.04595v1`:
* Section 2 (`Eq. (2.1)`, `Algorithm 1`, `Eq. (2.2)`, `Eq. (2.3)`): `pullCount`, `sampleMean`,
  `regret`, `ucbIndex`, `IsUCBAllocation`.
* Section 2.1 (`Eq. (2.5)`): `IsArmStable`.
* Section 3 (`Eq. (3.3)`, `Eq. (3.4)`, `Eq. (3.5)`): `charEq`, `nStarOpt`, `confInterval`,
  `sampleVar`.
* Section 4 (`Eq. (4.2)`): `nearOptimalArms`.
* Section 5.1: `lilScale`, `goodEvent`.

Note: In `Eq. (3.4)` (Theorem 3.2), the confidence interval half-width is printed as
`z_{1 - \alpha/2} \sum_{a=1}^K \hat{\sigma}_a u_a^2 / N_{a, T}` without taking the square root
or squaring `\hat{\sigma}_a`. Here `confInterval` uses the standard error
`\sqrt{\sum_{a=1}^K \hat{\sigma}_a^2 u_a^2 / n_{a, T}}`, while `litConfInterval` records the
literal printed formula for counterexample analysis in `Examples.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2408_04595

/-! ### 1. Empirical Pull Counts, Sample Means, Sample Variances, and Regret -/

section BanditStatistics

/-- Number of times arm `a : Fin K` is pulled during rounds `1, ..., t` along path `ω`. -/
def pullCount {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Icc 1 t).filter fun s ↦ A s ω = a).card

/-- Definitional formula for `pullCount`. -/
lemma pullCount_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount A a t ω = ((Finset.Icc 1 t).filter fun s ↦ A s ω = a).card :=
  rfl

@[simp]
lemma pullCount_zero {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) (ω : Ω) :
    pullCount A a 0 ω = 0 := by
  simp [pullCount]

lemma pullCount_succ {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount A a (t + 1) ω = pullCount A a t ω + if A (t + 1) ω = a then 1 else 0 := by
  unfold pullCount
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotMem]), add_comm]
  · simp

lemma pullCount_mono {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) (ω : Ω) :
    pullCount A a t₁ ω ≤ pullCount A a t₂ ω := by
  unfold pullCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

lemma pullCount_le {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount A a t ω ≤ t := by
  calc pullCount A a t ω
      ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
    _ = t := by simp [Nat.card_Icc]

lemma pullCount_pos_of_mem {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) {s t : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t) (ω : Ω) :
    1 ≤ pullCount A (A s ω) t ω := by
  unfold pullCount
  refine Finset.card_pos.mpr ⟨s, ?_⟩
  simp [hs1, hst]

lemma sum_pullCount_eq {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ∑ a : Fin K, pullCount A a t ω = t := by
  induction t with
  | zero => simp
  | succ k ih =>
    simp_rw [pullCount_succ, Finset.sum_add_distrib, ih]
    simp

/-- Cumulative reward obtained from arm `a : Fin K` during rounds `1, ..., t`. -/
def armSum {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ) (a : Fin K) (t : ℕ)
    (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, if A s ω = a then X s ω else 0

/-- Definitional formula for `armSum`. -/
lemma armSum_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ) (a : Fin K) (t : ℕ)
    (ω : Ω) :
    armSum A X a t ω = ∑ s ∈ Finset.Icc 1 t, if A s ω = a then X s ω else 0 :=
  rfl

@[simp]
lemma armSum_zero {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ) (a : Fin K) (ω : Ω) :
    armSum A X a 0 ω = 0 := by
  simp [armSum]

lemma armSum_succ {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ) (a : Fin K) (t : ℕ)
    (ω : Ω) :
    armSum A X a (t + 1) ω = armSum A X a t ω + if A (t + 1) ω = a then X (t + 1) ω else 0 := by
  unfold armSum
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : t + 1 ∉ Finset.Icc 1 t := by simp
  rw [hIcc, Finset.sum_insert hnotMem, add_comm]

/-- Empirical mean reward `\bar{X}_{a, t}` of arm `a` over rounds `1, ..., t` (totalized to `0`
when `pullCount A a t ω = 0`). -/
noncomputable def sampleMean {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  armSum A X a t ω / (pullCount A a t ω : ℝ)

/-- Definitional formula for `sampleMean`. -/
lemma sampleMean_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    sampleMean A X a t ω = armSum A X a t ω / (pullCount A a t ω : ℝ) :=
  rfl

/-- Empirical variance estimator `\hat{\sigma}_{a, T}^2` of arm `a` over rounds `1, ..., T`
(`Eq. (3.5)`). -/
noncomputable def sampleVar {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (T : ℕ) (ω : Ω) : ℝ :=
  (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω - sampleMean A X a T ω) ^ 2 else 0) /
    (pullCount A a T ω : ℝ)

/-- Definitional formula for `sampleVar`. -/
lemma sampleVar_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (T : ℕ) (ω : Ω) :
    sampleVar A X a T ω =
      (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω - sampleMean A X a T ω) ^ 2 else 0) /
        (pullCount A a T ω : ℝ) :=
  rfl

/-- Algebraic expansion of `sampleVar` into the difference between the empirical second moment and
the squared empirical mean whenever `1 ≤ pullCount A a T ω`. -/
lemma sampleVar_eq_secondMoment_sub_sq {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (T : ℕ) (ω : Ω) (hn : 1 ≤ pullCount A a T ω) :
    sampleVar A X a T ω =
      (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω) ^ 2 else 0) / (pullCount A a T ω : ℝ) -
        (sampleMean A X a T ω) ^ 2 := by
  have hn_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (pullCount A a T ω : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_one :
      (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (1 : ℝ) else 0) = (pullCount A a T ω : ℝ) := by
    simp [pullCount, Finset.sum_boole]
  have hsq :
      (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω - sampleMean A X a T ω) ^ 2 else 0) =
        (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω) ^ 2 else 0) -
          2 * sampleMean A X a T ω * armSum A X a T ω +
            (sampleMean A X a T ω) ^ 2 * (pullCount A a T ω : ℝ) := by
    calc (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω - sampleMean A X a T ω) ^ 2 else 0)
        = ∑ s ∈ Finset.Icc 1 T,
            ((if A s ω = a then (X s ω) ^ 2 else 0) -
              2 * sampleMean A X a T ω * (if A s ω = a then X s ω else 0) +
              (sampleMean A X a T ω) ^ 2 * (if A s ω = a then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> ring
      _ = (∑ s ∈ Finset.Icc 1 T, if A s ω = a then (X s ω) ^ 2 else 0) -
            2 * sampleMean A X a T ω * armSum A X a T ω +
              (sampleMean A X a T ω) ^ 2 * (pullCount A a T ω : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            armSum_def, hsum_one]
  rw [sampleVar_def, hsq, sampleMean_def]
  field_simp [hn_ne]
  ring

/-- Expected regret `\mathcal{R}_T = T \mu^\star - \mathbb{E}[\sum_{t=1}^T X_t]` over horizon `T`
(`Eq. (2.1)`), where `\mu^\star = \sup_{k \in [K]} \mu_k`. -/
noncomputable def regret {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (μ : Fin K → ℝ) (X : ℕ → Ω → ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) * (⨆ a : Fin K, μ a) - ∫ ω, (∑ t ∈ Finset.Icc 1 T, X t ω) ∂P

/-- Definitional formula for `regret`. -/
lemma regret_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (μ : Fin K → ℝ) (X : ℕ → Ω → ℝ) (T : ℕ) :
    regret P μ X T = (T : ℝ) * (⨆ a : Fin K, μ a) - ∫ ω, (∑ t ∈ Finset.Icc 1 T, X t ω) ∂P :=
  rfl

end BanditStatistics

/-! ### 2. The Upper Confidence Bound (UCB) Algorithm -/

section UCBAlgorithm

/-- Upper confidence bound index `\mathrm{UCB}(a, t) = \bar{X}_{a, t} + \sqrt{2 \log T / n_{a, t}}`
(`Eq. (2.2)`). -/
noncomputable def ucbIndex {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (t T : ℕ) (ω : Ω) : ℝ :=
  sampleMean A X a t ω + Real.sqrt (2 * Real.log T / (pullCount A a t ω : ℝ))

/-- Definitional formula for `ucbIndex`. -/
lemma ucbIndex_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (a : Fin K) (t T : ℕ) (ω : Ω) :
    ucbIndex A X a t T ω =
      sampleMean A X a t ω + Real.sqrt (2 * Real.log T / (pullCount A a t ω : ℝ)) :=
  rfl

/-- An arm-selection process `A` and reward process `X` follow the UCB algorithm (`Algorithm 1`)
with horizon `T` along path `ω` if each of the `K` arms is pulled once in the first `K` rounds
and at every round `t` with `K ≤ t < T`, `A (t + 1) ω` maximizes `ucbIndex A X · t T ω`. -/
def IsUCBAllocation {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) : Prop :=
  (∀ a : Fin K, pullCount A a K ω = 1) ∧
    ∀ t : ℕ, K ≤ t → t < T → ∀ a : Fin K,
      ucbIndex A X a t T ω ≤ ucbIndex A X (A (t + 1) ω) t T ω

/-- `IsUCBAllocation` depends only on the realized arm and reward sequences at `ω`. -/
lemma isUCBAllocation_congr {Ω₁ Ω₂ : Type*} {K : ℕ} {A₁ : ℕ → Ω₁ → Fin K} {X₁ : ℕ → Ω₁ → ℝ}
    {A₂ : ℕ → Ω₂ → Fin K} {X₂ : ℕ → Ω₂ → ℝ} {T : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hA : ∀ t, A₁ t ω₁ = A₂ t ω₂) (hX : ∀ t, X₁ t ω₁ = X₂ t ω₂)
    (h : IsUCBAllocation A₁ X₁ T ω₁) : IsUCBAllocation A₂ X₂ T ω₂ := by
  have hpull : ∀ a t, pullCount A₂ a t ω₂ = pullCount A₁ a t ω₁ := fun a t ↦ by
    simp only [pullCount_def, ← hA]
  have hmean : ∀ a t, sampleMean A₂ X₂ a t ω₂ = sampleMean A₁ X₁ a t ω₁ := fun a t ↦ by
    simp only [sampleMean_def, armSum_def, ← hA, ← hX, hpull]
  have hucb : ∀ a t, ucbIndex A₂ X₂ a t T ω₂ = ucbIndex A₁ X₁ a t T ω₁ := fun a t ↦ by
    simp only [ucbIndex_def, hmean, hpull]
  refine ⟨fun a ↦ (hpull a K).trans (h.1 a), fun t htK htT a ↦ ?_⟩
  rw [hucb a t, ← hA (t + 1), hucb (A₁ (t + 1) ω₁) t]
  exact h.2 t htK htT a

/-- Deterministically selects an arm maximizing `f : Fin K → ℝ` (breaking ties by smallest index)
when `0 < K`. -/
noncomputable def argmaxFin {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) : Fin K :=
  Finset.exists_max_image Finset.univ f ⟨⟨0, hK⟩, Finset.mem_univ _⟩ |>.choose

/-- Definitional formula for `argmaxFin`. -/
lemma argmaxFin_def {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    argmaxFin hK f =
      (Finset.exists_max_image Finset.univ f ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose :=
  rfl

lemma argmaxFin_spec {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) (a : Fin K) :
    f a ≤ f (argmaxFin hK f) :=
  (Finset.exists_max_image Finset.univ f ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose_spec.2
    a (Finset.mem_univ a)

/-- Prefix table of constructive deterministic UCB arm selections up to round `n`. -/
noncomputable def ucbPolicyPrefix {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) :
    (n : ℕ) → Fin (n + 1) → Fin K
  | 0 => fun _ ↦ ⟨0, hK⟩
  | n + 1 =>
    let prev := ucbPolicyPrefix hK T y n
    let nextArm : Fin K :=
      if h : n < K then
        ⟨n, h⟩
      else
        let Aprev : ℕ → Unit → Fin K := fun s _ ↦
          if hs : s ≤ n then prev ⟨s, Nat.lt_succ_of_le hs⟩ else ⟨0, hK⟩
        let Xprev : ℕ → Unit → ℝ := fun s _ ↦
          y (Aprev s ()) (pullCount Aprev (Aprev s ()) s ())
        argmaxFin hK fun a ↦ ucbIndex Aprev Xprev a n T ()
    Fin.snoc prev nextArm

/-- Recursive step formula for `ucbPolicyPrefix`. -/
lemma ucbPolicyPrefix_succ {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) (n : ℕ) :
    ucbPolicyPrefix hK T y (n + 1) =
      Fin.snoc (ucbPolicyPrefix hK T y n)
        (if h : n < K then
          ⟨n, h⟩
        else
          let Aprev : ℕ → Unit → Fin K := fun s _ ↦
            if hs : s ≤ n then ucbPolicyPrefix hK T y n ⟨s, Nat.lt_succ_of_le hs⟩ else ⟨0, hK⟩
          let Xprev : ℕ → Unit → ℝ := fun s _ ↦
            y (Aprev s ()) (pullCount Aprev (Aprev s ()) s ())
          argmaxFin hK fun a ↦ ucbIndex Aprev Xprev a n T ()) :=
  rfl

/-- Constructive deterministic UCB arm-selection sequence `A_t(y)` driven by an arm-wise reward
table `y : Fin K → ℕ → ℝ` over horizon `T` (with `0 < K`). -/
noncomputable def ucbPolicyArms {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) (t : ℕ) :
    Fin K :=
  ucbPolicyPrefix hK T y t (Fin.last t)

/-- Constructive deterministic UCB reward sequence `X_t(y)` coupled to `ucbPolicyArms`. -/
noncomputable def ucbPolicyRewards {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) (t : ℕ) : ℝ :=
  let A : ℕ → Unit → Fin K := fun s _ ↦ ucbPolicyArms hK T y s
  y (A t ()) (pullCount A (A t ()) t ())

lemma ucbPolicyPrefix_castSucc {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) (n : ℕ)
    (i : Fin (n + 1)) :
    ucbPolicyPrefix hK T y (n + 1) i.castSucc = ucbPolicyPrefix hK T y n i := by
  simp [ucbPolicyPrefix, Fin.snoc_castSucc]

lemma ucbPolicyPrefix_eq_ucbPolicyArms {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ)
    {s n : ℕ} (hsn : s ≤ n) :
    ucbPolicyPrefix hK T y n ⟨s, Nat.lt_succ_of_le hsn⟩ = ucbPolicyArms hK T y s := by
  induction n with
  | zero =>
    obtain rfl : s = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.of_le_succ hsn with hsk | rfl
    · have hcast : (⟨s, Nat.lt_succ_of_le (Nat.le_succ_of_le hsk)⟩ : Fin (k + 2)) =
          (⟨s, Nat.lt_succ_of_le hsk⟩ : Fin (k + 1)).castSucc := rfl
      rw [hcast, ucbPolicyPrefix_castSucc, ih hsk]
    · rfl

lemma ucbPolicyArms_succ_of_lt {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ)
    {k : ℕ} (hk : k < K) :
    ucbPolicyArms hK T y (k + 1) = ⟨k, hk⟩ := by
  simp [ucbPolicyArms, ucbPolicyPrefix, Fin.snoc_last, hk]

lemma pullCount_ucbPolicyArms_init {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ)
    (a : Fin K) :
    pullCount (fun s (_ : Unit) ↦ ucbPolicyArms hK T y s) a K () = 1 := by
  have hfilter :
      ((Finset.Icc 1 K).filter fun s ↦ ucbPolicyArms hK T y s = a) = {a.1 + 1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hs1, hsK⟩, hEq⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hk : k < K := by omega
      rw [ucbPolicyArms_succ_of_lt hK T y hk, Fin.ext_iff] at hEq
      dsimp only at hEq
      omega
    · rintro rfl
      refine ⟨⟨by omega, a.2⟩, ?_⟩
      exact ucbPolicyArms_succ_of_lt hK T y a.2
  simp [pullCount, hfilter]

private lemma pullCount_ucbPolicyPrefix_eq {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ)
    (a : Fin K) {s t : ℕ} (hst : s ≤ t) :
    pullCount (fun r (_ : Unit) ↦
      if hr : r ≤ t then ucbPolicyPrefix hK T y t ⟨r, Nat.lt_succ_of_le hr⟩ else ⟨0, hK⟩) a s () =
      pullCount (fun r (_ : Unit) ↦ ucbPolicyArms hK T y r) a s () := by
  simp only [pullCount_def]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun hr ↦ ?_
  have hrt : r ≤ t := hr.2.trans hst
  split_ifs
  rw [ucbPolicyPrefix_eq_ucbPolicyArms hK T y hrt]

/-- The constructive deterministic UCB policy `ucbPolicyArms` satisfies `IsUCBAllocation` for
every arm reward table `y : Fin K → ℕ → ℝ` and horizon `T`. -/
theorem isUCBAllocation_ucbPolicyArms {K : ℕ} (hK : 0 < K) (T : ℕ) (y : Fin K → ℕ → ℝ) :
    IsUCBAllocation (fun t (_ : Unit) ↦ ucbPolicyArms hK T y t)
      (fun t (_ : Unit) ↦ ucbPolicyRewards hK T y t) T () := by
  refine ⟨pullCount_ucbPolicyArms_init hK T y, fun t htK _ a ↦ ?_⟩
  have hnot : ¬ t < K := by omega
  let Aprev : ℕ → Unit → Fin K := fun r _ ↦
    if hr : r ≤ t then ucbPolicyPrefix hK T y t ⟨r, Nat.lt_succ_of_le hr⟩ else ⟨0, hK⟩
  let Xprev : ℕ → Unit → ℝ := fun r _ ↦
    y (Aprev r ()) (pullCount Aprev (Aprev r ()) r ())
  have hA : ucbPolicyArms hK T y (t + 1) =
      argmaxFin hK (fun b ↦ ucbIndex (fun s (_ : Unit) ↦ ucbPolicyArms hK T y s)
        (fun s (_ : Unit) ↦ ucbPolicyRewards hK T y s) b t T ()) := by
    have hstep : ucbPolicyArms hK T y (t + 1) =
        argmaxFin hK (fun b ↦ ucbIndex Aprev Xprev b t T ()) := by
      simp [ucbPolicyArms, ucbPolicyPrefix, Fin.snoc_last, hnot, Aprev, Xprev]
    rw [hstep]
    congr 1
    ext b
    simp only [ucbIndex_def, sampleMean_def, armSum_def]
    rw [pullCount_ucbPolicyPrefix_eq hK T y b le_rfl]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    have hAs : Aprev s () = ucbPolicyArms hK T y s := by
      dsimp only [Aprev]
      split_ifs
      exact ucbPolicyPrefix_eq_ucbPolicyArms hK T y hst
    have hXs : Xprev s () = ucbPolicyRewards hK T y s := by
      dsimp only [Xprev, ucbPolicyRewards]
      rw [hAs, pullCount_ucbPolicyPrefix_eq hK T y (ucbPolicyArms hK T y s) hst]
    rw [hAs, hXs]
  change ucbIndex (fun s (_ : Unit) ↦ ucbPolicyArms hK T y s)
    (fun s (_ : Unit) ↦ ucbPolicyRewards hK T y s) a t T () ≤
    ucbIndex (fun s (_ : Unit) ↦ ucbPolicyArms hK T y s)
      (fun s (_ : Unit) ↦ ucbPolicyRewards hK T y s) (ucbPolicyArms hK T y (t + 1)) t T ()
  rw [hA]
  exact argmaxFin_spec hK (fun b ↦ ucbIndex (fun s (_ : Unit) ↦ ucbPolicyArms hK T y s)
    (fun s (_ : Unit) ↦ ucbPolicyRewards hK T y s) b t T ()) a

end UCBAlgorithm

/-! ### 3. Reward-Table Coupling and Sub-Gaussian Multi-Armed Bandit Environments -/

section BanditEnvironment

/-- Sequential reward-table realization: at every round `t ∈ Finset.Icc 1 T`, the observed reward
`X t ω` equals the `n_{A_t, t}`-th entry `Y (A t ω) (pullCount A (A t ω) t ω) ω` of arm `A_t`'s
reward sequence. -/
def IsRewardTableRealization {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (Y : Fin K → ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, X t ω = Y (A t ω) (pullCount A (A t ω) t ω) ω

/-- Along a reward-table realization, for any arm `a : Fin K` and round `t ≤ T`, the cumulative
reward `armSum A X a t ω` equals the partial sum `∑ m ∈ Finset.Icc 1 (pullCount A a t ω), Y a m ω`
of the first `pullCount A a t ω` entries of arm `a`'s reward sequence. -/
theorem armSum_eq_sum_rewardTable {Ω : Type*} {K : ℕ} {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    {Y : Fin K → ℕ → Ω → ℝ} {T : ℕ} {ω : Ω}
    (hreal : IsRewardTableRealization A X Y T ω) (a : Fin K) {t : ℕ} (ht : t ≤ T) :
    armSum A X a t ω = ∑ m ∈ Finset.Icc 1 (pullCount A a t ω), Y a m ω := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [armSum_succ, pullCount_succ, ih (by omega)]
    split_ifs with hA
    · have hk_mem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      have hX : X (k + 1) ω = Y a (pullCount A a k ω + 1) ω := by
        have hr := hreal (k + 1) hk_mem
        simp only [hA, pullCount_succ, ite_true] at hr
        exact hr
      have hIcc : Finset.Icc 1 (pullCount A a k ω + 1) =
          insert (pullCount A a k ω + 1) (Finset.Icc 1 (pullCount A a k ω)) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : pullCount A a k ω + 1 ∉ Finset.Icc 1 (pullCount A a k ω) := by simp
      rw [hX, hIcc, Finset.sum_insert hnotMem, add_comm]
    · simp

/-- Along a reward-table realization, `sampleMean A X a t ω` equals the sample mean of the first
`pullCount A a t ω` rewards in arm `a`'s reward table. -/
theorem sampleMean_eq_sum_rewardTable {Ω : Type*} {K : ℕ} {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    {Y : Fin K → ℕ → Ω → ℝ} {T : ℕ} {ω : Ω}
    (hreal : IsRewardTableRealization A X Y T ω) (a : Fin K) {t : ℕ} (ht : t ≤ T) :
    sampleMean A X a t ω =
      (∑ m ∈ Finset.Icc 1 (pullCount A a t ω), Y a m ω) / (pullCount A a t ω : ℝ) := by
  rw [sampleMean_def, armSum_eq_sum_rewardTable hreal a ht]

/-- Along a reward-table realization, the sum of squared rewards observed on arm `a` equals
`∑ m ∈ Finset.Icc 1 (pullCount A a t ω), (Y a m ω) ^ 2`. -/
theorem armSumSq_eq_sum_rewardTable {Ω : Type*} {K : ℕ} {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ}
    {Y : Fin K → ℕ → Ω → ℝ} {T : ℕ} {ω : Ω}
    (hreal : IsRewardTableRealization A X Y T ω) (a : Fin K) {t : ℕ} (ht : t ≤ T) :
    (∑ s ∈ Finset.Icc 1 t, if A s ω = a then (X s ω) ^ 2 else 0) =
      ∑ m ∈ Finset.Icc 1 (pullCount A a t ω), (Y a m ω) ^ 2 := by
  have hrealSq : IsRewardTableRealization A (fun s ω' ↦ (X s ω') ^ 2)
      (fun b m ω' ↦ (Y b m ω') ^ 2) T ω := fun s hs ↦ by
    dsimp only
    rw [hreal s hs]
  exact armSum_eq_sum_rewardTable hrealSq a ht

/-- Stochastic multi-armed bandit reward environment on `(Ω, P)`: across arms `a : Fin K`, the
reward sequences `Y a` are mutually independent; within each arm `a`, `(Y a m)_{m ≥ 1}` are i.i.d.
measurable real random variables with mean `μ a`, variance `σSq a`, and `(lam a)`-sub-Gaussian
centered moment generating function (`HasSubgaussianMGF`). -/
structure IsSubgaussianBanditEnv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} (μ σSq lam : Fin K → ℝ) (Y : Fin K → ℕ → Ω → ℝ) : Prop where
  measurable_reward : ∀ a m, Measurable (Y a m)
  indep_arms : iIndepFun (fun a ω m ↦ Y a m ω) P
  indep_pulls : ∀ a, iIndepFun (fun m ↦ Y a m) P
  ident_pulls : ∀ a m, IdentDistrib (Y a m) (Y a 1) P P
  mean_eq : ∀ a, ∫ ω, Y a 1 ω ∂P = μ a
  var_eq : ∀ a, ∫ ω, (Y a 1 ω - μ a) ^ 2 ∂P = σSq a
  subgaussian : ∀ a, HasSubgaussianMGF (fun ω ↦ Y a 1 ω - μ a) (Real.toNNReal ((lam a) ^ 2)) P

end BanditEnvironment

/-! ### 4. Stability, Characteristic Equation, Near-Optimal Arms, and Confidence Intervals -/

section StabilityAndInferenceDefs

/-- Arm-pull stability (`Definition 2.1`, `Eq. (2.5)`): for a sequence of arm indices
`a : ℕ → Fin (K T)` and deterministic scaling `nStar : ℕ → ℝ`, `n_{a(T), T} / nStar T → 1` in
probability as `T → ∞` with `nStar T → ∞`. -/
def IsArmStable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ → ℕ} (A : (T : ℕ) → ℕ → Ω → Fin (K T)) (a : (T : ℕ) → Fin (K T))
    (nStar : ℕ → ℝ) : Prop :=
  TendstoInMeasure P (fun T ω ↦ (pullCount (A T) (a T) T ω : ℝ) / nStar T) atTop (fun _ ↦ 1) ∧
    Tendsto nStar atTop atTop

/-- Characteristic equation sum (`Theorem 3.1`, `Eq. (3.3)`):
`\sum_{a \in [K]} (\sqrt{T / y} + \sqrt{T \Delta_a^2 / (2 \log T)})^{-2}`. -/
noncomputable def charEq (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (y : ℝ) : ℝ :=
  ∑ a : Fin K,
    1 / (Real.sqrt ((T : ℝ) / y) + Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2

/-- Definitional formula for `charEq`. -/
lemma charEq_def (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (y : ℝ) :
    charEq K Δ T y =
      ∑ a : Fin K,
        1 / (Real.sqrt ((T : ℝ) / y) + Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2 :=
  rfl

/-- Asymptotic baseline pull count `n^\star(T, \{\Delta_a\})` solving `charEq K Δ T y = 1`
(`Eq. (3.3)`). -/
noncomputable def nStarOpt (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) : ℝ :=
  sSup {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1}

/-- Definitional formula for `nStarOpt`. -/
lemma nStarOpt_def (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) :
    nStarOpt K Δ T = sSup {y : ℝ | 0 < y ∧ charEq K Δ T y ≤ 1} :=
  rfl

/-- Asymptotic target pull count
`n^\star_a(T) = (1/\sqrt{n^\star} + \sqrt{\Delta_a^2 / (2 \log T)})^{-2}` for arm `a`
(`Eq. (3.2)` and `Eq. (4.4)`). -/
noncomputable def armTargetPulls (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (a : Fin K) : ℝ :=
  1 / (1 / Real.sqrt (nStarOpt K Δ T) + Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2

/-- Definitional formula for `armTargetPulls`. -/
lemma armTargetPulls_def (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (a : Fin K) :
    armTargetPulls K Δ T a =
      1 / (1 / Real.sqrt (nStarOpt K Δ T) + Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2 :=
  rfl

/-- Set of `B₀`-near-optimal arms
`\mathcal{S}_{B_0} = \{a \in [K] : \sqrt{n^\star \Delta_a^2 / (2 \log T)} \le B_0\}`
(Section 4, `Eq. (4.2)`). -/
noncomputable def nearOptimalArms (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (B₀ : ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun a ↦
    Real.sqrt (nStarOpt K Δ T * (Δ a) ^ 2 / (2 * Real.log T)) ≤ B₀

/-- Definitional formula for `nearOptimalArms`. -/
lemma nearOptimalArms_def (K : ℕ) (Δ : Fin K → ℝ) (T : ℕ) (B₀ : ℝ) :
    nearOptimalArms K Δ T B₀ =
      Finset.univ.filter fun a ↦
        Real.sqrt (nStarOpt K Δ T * (Δ a) ^ 2 / (2 * Real.log T)) ≤ B₀ :=
  rfl

/-- Finite-sample LIL scaling factor `g_T = \sqrt{7 \log \log T + 3 \log K}`
(Section 5.1.1). -/
noncomputable def lilScale (K T : ℕ) : ℝ :=
  Real.sqrt (7 * Real.log (Real.log T) + 3 * Real.log K)

/-- Definitional formula for `lilScale`. -/
lemma lilScale_def (K T : ℕ) :
    lilScale K T = Real.sqrt (7 * Real.log (Real.log T) + 3 * Real.log K) :=
  rfl

/-- High-probability concentration event `\mathcal{E}_T` (Section 5.1):
`|\bar{Y}_{a, t} - \mu_a| \le \lambda_a g_T / \sqrt{t}` for all `1 \le t \le T` and `a \in [K]`. -/
def goodEvent {Ω : Type*} {K : ℕ} (Y : Fin K → ℕ → Ω → ℝ) (μ lam : Fin K → ℝ) (T : ℕ) :
    Set Ω :=
  {ω | ∀ a : Fin K, ∀ t ∈ Finset.Icc 1 T,
    |(∑ m ∈ Finset.Icc 1 t, Y a m ω) / (t : ℝ) - μ a| ≤
      lam a * lilScale K T / Real.sqrt (t : ℝ)}

/-- Definitional formula for `goodEvent`. -/
lemma goodEvent_def {Ω : Type*} {K : ℕ} (Y : Fin K → ℕ → Ω → ℝ) (μ lam : Fin K → ℝ) (T : ℕ) :
    goodEvent Y μ lam T =
      {ω | ∀ a : Fin K, ∀ t ∈ Finset.Icc 1 T,
        |(∑ m ∈ Finset.Icc 1 t, Y a m ω) / (t : ℝ) - μ a| ≤
          lam a * lilScale K T / Real.sqrt (t : ℝ)} :=
  rfl

/-- Confidence interval `\mathcal{C}_{u, \alpha}` for `u^\top \mu` using standard error
`\sqrt{\sum_{a \in [K]} \hat{\sigma}_a^2 u_a^2 / n_{a, T}}` (repaired form of `Eq. (3.4)`). -/
noncomputable def confInterval {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (σSqHat : Fin K → ℕ → Ω → ℝ) (u : Fin K → ℝ) (z : ℝ) (T : ℕ) (ω : Ω) : Set ℝ :=
  let center := ∑ a : Fin K, u a * sampleMean A X a T ω
  let halfWidth := z * Real.sqrt
    (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ))
  Set.Icc (center - halfWidth) (center + halfWidth)

/-- Definitional formula for `confInterval`. -/
lemma confInterval_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (σSqHat : Fin K → ℕ → Ω → ℝ) (u : Fin K → ℝ) (z : ℝ) (T : ℕ) (ω : Ω) :
    confInterval A X σSqHat u z T ω =
      Set.Icc
        ((∑ a : Fin K, u a * sampleMean A X a T ω) -
          z * Real.sqrt
            (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ)))
        ((∑ a : Fin K, u a * sampleMean A X a T ω) +
          z * Real.sqrt
            (∑ a : Fin K, σSqHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ))) :=
  rfl

/-- Literal confidence interval formula as printed in `Eq. (3.4)`
(without square root and with `\hat{\sigma}_a` in place of `\hat{\sigma}_a^2`). -/
noncomputable def litConfInterval {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (σHat : Fin K → ℕ → Ω → ℝ) (u : Fin K → ℝ) (z : ℝ) (T : ℕ) (ω : Ω) : Set ℝ :=
  let center := ∑ a : Fin K, u a * sampleMean A X a T ω
  let halfWidth := z * ∑ a : Fin K, σHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ)
  Set.Icc (center - halfWidth) (center + halfWidth)

/-- Definitional formula for `litConfInterval`. -/
lemma litConfInterval_def {Ω : Type*} {K : ℕ} (A : ℕ → Ω → Fin K) (X : ℕ → Ω → ℝ)
    (σHat : Fin K → ℕ → Ω → ℝ) (u : Fin K → ℝ) (z : ℝ) (T : ℕ) (ω : Ω) :
    litConfInterval A X σHat u z T ω =
      Set.Icc
        ((∑ a : Fin K, u a * sampleMean A X a T ω) -
          z * ∑ a : Fin K, σHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ))
        ((∑ a : Fin K, u a * sampleMean A X a T ω) +
          z * ∑ a : Fin K, σHat a T ω * (u a) ^ 2 / (pullCount A a T ω : ℝ)) :=
  rfl

end StabilityAndInferenceDefs

end Papers.arxiv_2408_04595

end
