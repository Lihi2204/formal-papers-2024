module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs
public import Papers.arxiv_2406_12493.PoissonLdpAux
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.Renewal.Exponential.Poisson

import Mathlib.Probability.Distributions.Exponential

/-!
# Unit-Rate Poisson Process Space, Sample Paths, and Finite-Dimensional LDP

Canonical probability space, sample-path construction, finite-dimensional Cramér large deviation
principle for independent rescaled unit-rate Poisson
processes in Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`):

1. **Canonical unit-rate Poisson probability space and paths**:
   - `PoissonChannelOmega`, `poissonChannelMeasure`, `PoissonOmega`, `poissonProductMeasure`,
     `unitPoissonCount`, `isGoodPoissonChannel`, `ae_isGoodPoissonChannel`, `unitPoissonPath`,
     `scaledPoissonPathOne`, `scaledPoissonPath`, `scaledPoissonLawOne`, `scaledPoissonLaw`,
     path-space measurability, and probability-measure instances.
2. **Exact Poisson increment laws and finite-dimensional Cramér LDP**:
   - `isPoissonRandomMeasure_poissonChannel`, `hasLaw_unitPoissonCount_sub`,
     `hasLaw_unitPoissonPath_sub`, `iIndepFun_unitPoissonPath_increments`,
     `poissonMeasure_sub_law_eq_sum_iid`, and `hasLDP_scaledPoisson_increments`.

All results are proved under standard Lean axioms.

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 1 Eqs. (19)–(22) and Section 4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open TauCeti (nnvolume nnvolume_apply nnvolume_Ioc)
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Canonical Unit-Rate Poisson Probability Space and Sample Paths -/

/-- Sample space $\Omega_0 = \mathbb{R}_{\ge 0}^{\mathbb{N}}$ of unit-rate exponential
inter-arrival times for a single Poisson channel. -/
abbrev PoissonChannelOmega : Type := ℕ → ℝ≥0

/-- Canonical product law $\mathbb{P}_0 = \bigotimes_{n=0}^{\infty} \mathrm{Exp}(1)$ on
`PoissonChannelOmega`. -/
@[expose]
def poissonChannelMeasure : Measure PoissonChannelOmega :=
  Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.expMeasure 1).map Real.toNNReal

/-- Definitional expansion of `poissonChannelMeasure`. -/
theorem poissonChannelMeasure_def :
    poissonChannelMeasure =
      Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.expMeasure 1).map Real.toNNReal :=
  rfl

instance instIsProbabilityMeasurePoissonChannelMeasure :
    IsProbabilityMeasure poissonChannelMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [poissonChannelMeasure_def]
  infer_instance

/-- Product sample space $\Omega = \Omega_0^M$ for $M$ independent unit-rate Poisson channels. -/
abbrev PoissonOmega (M : ℕ) : Type := Fin M → PoissonChannelOmega

/-- Canonical product probability measure $\mathbb{P} = \bigotimes_{\alpha=1}^M \mathbb{P}_0$ on
`PoissonOmega M`. -/
@[expose]
def poissonProductMeasure (M : ℕ) : Measure (PoissonOmega M) :=
  Measure.pi fun _ : Fin M ↦ poissonChannelMeasure

/-- Definitional expansion of `poissonProductMeasure`. -/
theorem poissonProductMeasure_def (M : ℕ) :
    poissonProductMeasure M = Measure.pi fun _ : Fin M ↦ poissonChannelMeasure :=
  rfl

instance instIsProbabilityMeasurePoissonProductMeasure (M : ℕ) :
    IsProbabilityMeasure (poissonProductMeasure M) := by
  rw [poissonProductMeasure_def]
  infer_instance

/-- Cumulative arrival count $N_0(\omega, t) = \mu_\omega((0, t])$ of the unit-rate renewal
arrival measure built from inter-arrival times $\omega \in \Omega_0$. -/
@[expose]
def unitPoissonCount (ω : PoissonChannelOmega) (t : ℝ≥0) : ℕ :=
  ⌊((TauCeti.Probability.renewalArrivalMeasure
    (fun n (ω' : PoissonChannelOmega) ↦ ω' n) ω) (Set.Ioc 0 t)).toNNReal⌋₊

/-- Definitional expansion of `unitPoissonCount`. -/
theorem unitPoissonCount_def (ω : PoissonChannelOmega) (t : ℝ≥0) :
    unitPoissonCount ω t =
      ⌊((TauCeti.Probability.renewalArrivalMeasure
        (fun n (ω' : PoissonChannelOmega) ↦ ω' n) ω) (Set.Ioc 0 t)).toNNReal⌋₊ :=
  rfl

private abbrev poissonCoord : ℕ → PoissonChannelOmega → ℝ≥0 := fun n ω ↦ ω n

private lemma iIndepFun_poissonCoord :
    iIndepFun poissonCoord poissonChannelMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [poissonChannelMeasure_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma hasLaw_poissonCoord_coe (n : ℕ) :
    HasLaw (fun ω : PoissonChannelOmega ↦ (ω n : ℝ)) (expMeasure 1) poissonChannelMeasure := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have heval : poissonChannelMeasure.map (fun ω : PoissonChannelOmega ↦ ω n) =
      (expMeasure 1).map Real.toNNReal := by
    rw [poissonChannelMeasure_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (expMeasure 1).map Real.toNNReal) n).map_eq
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  rw [show (fun ω : PoissonChannelOmega ↦ (ω n : ℝ)) =
      NNReal.toReal ∘ (fun ω : PoissonChannelOmega ↦ ω n) from rfl,
    ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n), heval,
    Measure.map_map measurable_coe_nnreal_real continuous_real_toNNReal.measurable]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure 1] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- The renewal arrival measure on `PoissonChannelOmega` is a unit-intensity Poisson random measure
on $\mathbb{R}_{\ge 0}$. -/
theorem isPoissonRandomMeasure_poissonChannel :
    IsPoissonRandomMeasure poissonChannelMeasure
      (TauCeti.Probability.renewalArrivalMeasure (fun n (ω : PoissonChannelOmega) ↦ ω n))
      nnvolume := by
  have hmeas : ∀ n : ℕ, Measurable (poissonCoord n) := fun n ↦ measurable_pi_apply n
  have hindep : ProbabilityTheory.iIndepFun poissonCoord poissonChannelMeasure :=
    iIndepFun_poissonCoord
  have hlaw : ∀ n : ℕ, HasLaw (fun ω : PoissonChannelOmega ↦ (poissonCoord n ω : ℝ))
      (expMeasure (1 : ℝ≥0)) poissonChannelMeasure :=
    hasLaw_poissonCoord_coe
  have h := TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure
    (T := poissonCoord) (r := (1 : ℝ≥0)) hmeas hindep hlaw
  simpa using h

/-- Good-sample-path predicate on `PoissonChannelOmega`: every inter-arrival time is strictly
positive and the arrival times diverge to $\infty$. -/
@[expose]
def isGoodPoissonChannel (ω : PoissonChannelOmega) : Prop :=
  (∀ n : ℕ, 0 < ω n) ∧
    Tendsto (fun n : ℕ ↦ TauCeti.Probability.arrival (fun k (ω' : PoissonChannelOmega) ↦ ω' k) n ω)
      atTop atTop

/-- Definitional expansion of `isGoodPoissonChannel`. -/
theorem isGoodPoissonChannel_def (ω : PoissonChannelOmega) :
    isGoodPoissonChannel ω ↔
      (∀ n : ℕ, 0 < ω n) ∧
        Tendsto (fun n : ℕ ↦
          TauCeti.Probability.arrival (fun k (ω' : PoissonChannelOmega) ↦ ω' k) n ω)
          atTop atTop :=
  Iff.rfl

/-- Almost every sample in `PoissonChannelOmega` satisfies `isGoodPoissonChannel`. -/
theorem ae_isGoodPoissonChannel :
    ∀ᵐ ω ∂poissonChannelMeasure, isGoodPoissonChannel ω := by
  have hpos : ∀ᵐ ω ∂poissonChannelMeasure, ∀ n : ℕ, 0 < ω n :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [ae_pos_of_hasLaw_expMeasure (hasLaw_poissonCoord_coe n)] with ω hω
      exact_mod_cast hω
  have hdiv : ∀ᵐ ω ∂poissonChannelMeasure,
      Tendsto (fun n : ℕ ↦ arrival poissonCoord n ω) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0))
      iIndepFun_poissonCoord hasLaw_poissonCoord_coe
  filter_upwards [hpos, hdiv] with ω h1 h2
  exact ⟨h1, h2⟩

private lemma measurableSet_isGoodPoissonChannel :
    MeasurableSet {ω : PoissonChannelOmega | isGoodPoissonChannel ω} := by
  have h1 : MeasurableSet {ω : PoissonChannelOmega | ∀ n : ℕ, 0 < ω n} := by
    rw [show {ω : PoissonChannelOmega | ∀ n : ℕ, 0 < ω n} =
        ⋂ n : ℕ, {ω : PoissonChannelOmega | (0 : ℝ≥0) < ω n} by ext; simp]
    exact MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (measurable_pi_apply n)
  have h2 : MeasurableSet {ω : PoissonChannelOmega |
      Tendsto (fun n : ℕ ↦ arrival poissonCoord n ω) atTop atTop} := by
    have heq : {ω : PoissonChannelOmega |
        Tendsto (fun n : ℕ ↦ arrival poissonCoord n ω) atTop atTop} =
        ⋂ M : ℕ, ⋃ n : ℕ, {ω : PoissonChannelOmega | (M : ℝ≥0) ≤ arrival poissonCoord n ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · intro h M
        exact (h.eventually_ge_atTop (M : ℝ≥0)).exists
      · intro h
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨M, hM⟩ := exists_nat_ge b
        obtain ⟨n, hn⟩ := h M
        exact ⟨n, fun m hm ↦ hM.trans (hn.trans (monotone_arrival poissonCoord ω hm))⟩
    rw [heq]
    refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦ ?_
    exact measurableSet_le measurable_const
      (measurable_arrival (fun k ↦ measurable_pi_apply k) n)
  exact h1.inter h2

/-- On a good sample path, the arrival measure of `(0, t]` equals `unitPoissonCount ω t`. -/
theorem renewalArrivalMeasure_Ioc_eq_natCast_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) (t : ℝ≥0) :
    renewalArrivalMeasure (fun n (ω' : PoissonChannelOmega) ↦ ω' n) ω (Set.Ioc 0 t) =
      (unitPoissonCount ω t : ℝ≥0∞) := by
  rw [unitPoissonCount_def, renewalArrivalMeasure_Ioc poissonCoord (hω.1 0) t]
  have hlt : renewalCount poissonCoord t ω < ⊤ := tendsto_arrival_atTop_iff.mp hω.2 t
  obtain ⟨k, hk⟩ := exists_renewalCount_eq_natCast hlt.ne
  rw [hk]
  simp

/-- On a good sample path, `unitPoissonCount ω t = k` iff `t` lies between the `k`-th and
`(k + 1)`-st arrival times. -/
theorem unitPoissonCount_eq_iff_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) {t : ℝ≥0} {k : ℕ} :
    unitPoissonCount ω t = k ↔
      arrival (fun n (ω' : PoissonChannelOmega) ↦ ω' n) k ω ≤ t ∧
        t < arrival (fun n (ω' : PoissonChannelOmega) ↦ ω' n) (k + 1) ω := by
  rw [← renewalCount_eq_natCast_iff, ← renewalArrivalMeasure_Ioc poissonCoord (hω.1 0) t,
    renewalArrivalMeasure_Ioc_eq_natCast_of_good hω t, Nat.cast_inj]

/-- On a good sample path, `unitPoissonCount ω` is nondecreasing in time. -/
theorem monotone_unitPoissonCount_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) :
    Monotone (unitPoissonCount ω) := by
  intro s t hst
  have hle : (unitPoissonCount ω s : ℝ≥0∞) ≤ (unitPoissonCount ω t : ℝ≥0∞) := by
    rw [← renewalArrivalMeasure_Ioc_eq_natCast_of_good hω s,
      ← renewalArrivalMeasure_Ioc_eq_natCast_of_good hω t]
    exact measure_mono (Set.Ioc_subset_Ioc_right hst)
  exact_mod_cast hle

/-- At time $t = 0$, `unitPoissonCount ω 0 = 0`. -/
@[simp]
theorem unitPoissonCount_zero (ω : PoissonChannelOmega) : unitPoissonCount ω 0 = 0 := by
  simp [unitPoissonCount_def]

private lemma isCadlag_of_monotone_rightContinuous {f : ℝ≥0 → ℝ} (hmono : Monotone f)
    (hrc : IsRightContinuous f) : IsCadlag f where
  isRightContinuous := hrc
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · refine ⟨f 0, ?_⟩
      rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
      exact tendsto_bot
    · have hne : (f '' Set.Iio t).Nonempty := ⟨f 0, 0, ht, rfl⟩
      have hbdd : BddAbove (f '' Set.Iio t) := ⟨f t, by rintro _ ⟨s, hs, rfl⟩; exact hmono hs.le⟩
      refine ⟨sSup (f '' Set.Iio t), Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup hne (sub_lt_self (sSup (f '' Set.Iio t)) hε)
      refine ⟨(t : ℝ) - (s₀ : ℝ), sub_pos.mpr (NNReal.coe_lt_coe.mpr hs₀), fun s hs hdist ↦ ?_⟩
      have hs₀s : s₀ < s := by
        rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
        exact NNReal.coe_lt_coe.mp (by linarith)
      have hfs_le : f s ≤ sSup (f '' Set.Iio t) := le_csSup hbdd ⟨s, hs, rfl⟩
      have hfs_ge : f s₀ ≤ f s := hmono hs₀s.le
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

private lemma isCadlag_unitPoissonCount_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) :
    IsCadlag (fun t : ℝ≥0 ↦ (unitPoissonCount ω t : ℝ)) := by
  refine isCadlag_of_monotone_rightContinuous
    (fun s t hst ↦ Nat.cast_le.mpr (monotone_unitPoissonCount_of_good hω hst)) fun t ↦ ?_
  rw [ContinuousWithinAt]
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ s in 𝓝[≥] t, renewalCount poissonCoord s ω = renewalCount poissonCoord t ω :=
    eventually_renewalCount_eq_nhdsGE t ω
  filter_upwards [nhdsWithin_mono t Ioi_subset_Ici_self hev] with s hs
  have h1 : (unitPoissonCount ω s : ℝ≥0∞) = (unitPoissonCount ω t : ℝ≥0∞) := by
    rw [← renewalArrivalMeasure_Ioc_eq_natCast_of_good hω s,
      ← renewalArrivalMeasure_Ioc_eq_natCast_of_good hω t,
      renewalArrivalMeasure_Ioc poissonCoord (hω.1 0) s,
      renewalArrivalMeasure_Ioc poissonCoord (hω.1 0) t, hs]
  have h2 : unitPoissonCount ω s = unitPoissonCount ω t := by exact_mod_cast h1
  rw [h2]

/-- Canonical unit-rate Poisson sample path $Y_0(\omega) \in \tilde{\mathcal{D}}([0, \infty),
\mathbb{R}_+)$, equal to $t \mapsto N_0(\omega, t)$ on `isGoodPoissonChannel` and $0$ otherwise. -/
def unitPoissonPath (ω : PoissonChannelOmega) : MonotoneCadlagHalfLine := by
  classical
  exact if hω : isGoodPoissonChannel ω then
    { toSkorokhod := ⟨fun t ↦ (unitPoissonCount ω t : ℝ), isCadlag_unitPoissonCount_of_good hω⟩
      map_zero' := by simp [unitPoissonCount_zero]
      monotone' := fun _ _ hst ↦ Nat.cast_le.mpr (monotone_unitPoissonCount_of_good hω hst) }
  else 0

/-- Evaluation of `unitPoissonPath` on a good sample path. -/
theorem unitPoissonPath_apply_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) (t : ℝ≥0) :
    unitPoissonPath ω t = (unitPoissonCount ω t : ℝ) := by
  change (unitPoissonPath ω).toSkorokhod t = (unitPoissonCount ω t : ℝ)
  unfold unitPoissonPath
  simp [hω]

/-- Evaluation of `unitPoissonPath` off the good-path event. -/
theorem unitPoissonPath_apply_of_not_good {ω : PoissonChannelOmega}
    (hω : ¬ isGoodPoissonChannel ω) (t : ℝ≥0) :
    unitPoissonPath ω t = 0 := by
  unfold unitPoissonPath
  simp [hω]

/-- Almost surely, `unitPoissonPath ω t = (unitPoissonCount ω t : ℝ)` for every $t \ge 0$. -/
theorem ae_unitPoissonPath_apply :
    ∀ᵐ ω ∂poissonChannelMeasure, ∀ t : ℝ≥0, unitPoissonPath ω t = (unitPoissonCount ω t : ℝ) := by
  filter_upwards [ae_isGoodPoissonChannel] with ω hω t
  exact unitPoissonPath_apply_of_good hω t

/-- Rescaled single-channel Poisson path $Y^N(t) = N^{-1} Y_0(N t)$ for $N \ge 1$ (and $0$ for
$N = 0$). -/
def scaledPoissonPathOne (N : ℕ) (ω : PoissonChannelOmega) : MonotoneCadlagHalfLine :=
  if hN : N = 0 then 0
  else
    have hN_pos : (0 : ℝ≥0) < (N : ℝ≥0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    { toSkorokhod :=
        ⟨fun t ↦ (N : ℝ)⁻¹ * unitPoissonPath ω ((N : ℝ≥0) * t),
          (ProbabilityTheory.isCadlag_comp_continuous_strictMono
            (unitPoissonPath ω).toSkorokhod.isCadlag
            (continuous_const.mul continuous_id)
            (fun _ _ hst ↦ mul_lt_mul_of_pos_left hst hN_pos)).const_smul ((N : ℝ)⁻¹)⟩
      map_zero' := by simp
      monotone' := fun _ _ hst ↦
        mul_le_mul_of_nonneg_left
          ((unitPoissonPath ω).monotone (mul_le_mul_of_nonneg_left hst zero_le))
          (inv_nonneg.mpr (Nat.cast_nonneg N)) }

/-- At $N = 0$, `scaledPoissonPathOne 0 ω = 0`. -/
@[simp]
theorem scaledPoissonPathOne_zero (ω : PoissonChannelOmega) :
    scaledPoissonPathOne 0 ω = 0 := by
  unfold scaledPoissonPathOne
  simp

/-- Pointwise evaluation of `scaledPoissonPathOne N` for $N > 0$. -/
theorem scaledPoissonPathOne_apply_of_pos {N : ℕ} (hN : 0 < N)
    (ω : PoissonChannelOmega) (t : ℝ≥0) :
    scaledPoissonPathOne N ω t = (N : ℝ)⁻¹ * unitPoissonPath ω ((N : ℝ≥0) * t) := by
  change (scaledPoissonPathOne N ω).toSkorokhod t = _
  unfold scaledPoissonPathOne
  simp [hN.ne']

/-- $M$-channel rescaled Poisson path $Y^N(\omega)_\alpha = Y^N_1(\omega_\alpha)$. -/
@[expose]
def scaledPoissonPath (M N : ℕ) (ω : PoissonOmega M) (α : Fin M) : MonotoneCadlagHalfLine :=
  scaledPoissonPathOne N (ω α)

/-- Definitional expansion of `scaledPoissonPath`. -/
theorem scaledPoissonPath_def (M N : ℕ) :
    scaledPoissonPath M N = fun ω α ↦ scaledPoissonPathOne N (ω α) :=
  rfl

/-- Pointwise evaluation of `scaledPoissonPath`. -/
@[simp]
theorem scaledPoissonPath_apply (M N : ℕ) (ω : PoissonOmega M) (α : Fin M) :
    scaledPoissonPath M N ω α = scaledPoissonPathOne N (ω α) :=
  rfl

/-- Law of a single rescaled unit-rate Poisson process on `MonotoneCadlagHalfLine`. -/
@[expose]
def scaledPoissonLawOne (N : ℕ) : Measure MonotoneCadlagHalfLine :=
  poissonChannelMeasure.map (scaledPoissonPathOne N)

/-- Definitional expansion of `scaledPoissonLawOne`. -/
theorem scaledPoissonLawOne_def (N : ℕ) :
    scaledPoissonLawOne N = poissonChannelMeasure.map (scaledPoissonPathOne N) :=
  rfl

/-- Joint law of $M$ independent rescaled unit-rate Poisson processes on
`Fin M → MonotoneCadlagHalfLine`. -/
@[expose]
def scaledPoissonLaw (M N : ℕ) : Measure (Fin M → MonotoneCadlagHalfLine) :=
  (poissonProductMeasure M).map (scaledPoissonPath M N)

/-- Definitional expansion of `scaledPoissonLaw`. -/
theorem scaledPoissonLaw_def (M N : ℕ) :
    scaledPoissonLaw M N = (poissonProductMeasure M).map (scaledPoissonPath M N) :=
  rfl

/-- Measurability into `MonotoneCadlagHalfLine` is equivalent to measurability of every
coordinate evaluation $t \mapsto f(\omega)(t)$. -/
theorem measurable_monotoneCadlagHalfLine_iff {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → MonotoneCadlagHalfLine} :
    Measurable f ↔ ∀ t : ℝ≥0, Measurable fun ω ↦ f ω t := by
  have hm : MonotoneCadlagHalfLine.instMeasurableSpace =
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun y : MonotoneCadlagHalfLine ↦ y t) Real.measurableSpace := by
    change borel MonotoneCadlagHalfLine = _
    rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.eq_induced, borel_comap,
      ProbabilityTheory.SkorokhodSpace.borel_eq_cylindricalMeasurableSpace,
      ProbabilityTheory.SkorokhodSpace.cylindricalMeasurableSpace_def,
      MeasurableSpace.comap_iSup]
    refine iSup_congr fun t ↦ ?_
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [measurable_iff_comap_le, hm, MeasurableSpace.comap_iSup, iSup_le_iff]
  refine forall_congr' fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.symm

/-- Every coordinate evaluation on `MonotoneCadlagHalfLine` is Borel measurable. -/
@[fun_prop]
theorem measurable_monotoneCadlagHalfLine_eval (t : ℝ≥0) :
    Measurable (fun y : MonotoneCadlagHalfLine ↦ y t) :=
  measurable_monotoneCadlagHalfLine_iff.mp measurable_id t

/-- Measurability of the cumulative arrival count `unitPoissonCount · t`. -/
@[fun_prop]
theorem measurable_unitPoissonCount (t : ℝ≥0) :
    Measurable (fun ω : PoissonChannelOmega ↦ unitPoissonCount ω t) := by
  have hrm : Measurable (renewalArrivalMeasure poissonCoord) :=
    measurable_renewalArrivalMeasure fun n ↦ measurable_pi_apply n
  have hcoe : Measurable fun ω : PoissonChannelOmega ↦
      renewalArrivalMeasure poissonCoord ω (Set.Ioc 0 t) :=
    (Measure.measurable_coe measurableSet_Ioc).comp hrm
  exact Nat.measurable_floor.comp hcoe.ennreal_toNNReal

/-- Measurability of the canonical unit-rate Poisson sample path `unitPoissonPath`. -/
@[fun_prop]
theorem measurable_unitPoissonPath : Measurable unitPoissonPath := by
  classical
  rw [measurable_monotoneCadlagHalfLine_iff]
  intro t
  have heq : (fun ω : PoissonChannelOmega ↦ unitPoissonPath ω t) =
      fun ω ↦ if isGoodPoissonChannel ω then (unitPoissonCount ω t : ℝ) else 0 := by
    funext ω
    by_cases hω : isGoodPoissonChannel ω
    · simp [hω, unitPoissonPath_apply_of_good hω]
    · simp [hω, unitPoissonPath_apply_of_not_good hω]
  rw [heq]
  exact Measurable.ite measurableSet_isGoodPoissonChannel
    (measurable_from_top.comp (measurable_unitPoissonCount t)) measurable_const

/-- Measurability of the single-channel rescaled Poisson path `scaledPoissonPathOne N`. -/
@[fun_prop]
theorem measurable_scaledPoissonPathOne (N : ℕ) : Measurable (scaledPoissonPathOne N) := by
  rw [measurable_monotoneCadlagHalfLine_iff]
  intro t
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [scaledPoissonPathOne_zero, MonotoneCadlagHalfLine.zero_apply]
    exact measurable_const
  · simp_rw [scaledPoissonPathOne_apply_of_pos hN]
    exact measurable_const.mul
      ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)

/-- Measurability of the $M$-channel rescaled Poisson path `scaledPoissonPath M N`. -/
@[fun_prop]
theorem measurable_scaledPoissonPath (M N : ℕ) : Measurable (scaledPoissonPath M N) :=
  measurable_pi_iff.mpr fun α ↦
    (measurable_scaledPoissonPathOne N).comp (measurable_pi_apply α)

instance instIsProbabilityMeasureScaledPoissonLawOne (N : ℕ) :
    IsProbabilityMeasure (scaledPoissonLawOne N) := by
  rw [scaledPoissonLawOne_def]
  infer_instance

instance instIsProbabilityMeasureScaledPoissonLaw (M N : ℕ) :
    IsProbabilityMeasure (scaledPoissonLaw M N) := by
  rw [scaledPoissonLaw_def]
  infer_instance

/-! ### 2. Exact Poisson Increment Laws and Finite-Dimensional Cramér LDP -/

private lemma unitPoissonCount_sub_eq_Ioc_of_good {ω : PoissonChannelOmega}
    (hω : isGoodPoissonChannel ω) {s t : ℝ≥0} (hst : s ≤ t) :
    unitPoissonCount ω t - unitPoissonCount ω s =
      ⌊(renewalArrivalMeasure poissonCoord ω (Set.Ioc s t)).toNNReal⌋₊ := by
  have hunion : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 s ∪ Set.Ioc s t :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le hst).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hadd : renewalArrivalMeasure poissonCoord ω (Set.Ioc 0 t) =
      renewalArrivalMeasure poissonCoord ω (Set.Ioc 0 s) +
        renewalArrivalMeasure poissonCoord ω (Set.Ioc s t) := by
    rw [hunion, measure_union hdisj measurableSet_Ioc]
  rw [renewalArrivalMeasure_Ioc_eq_natCast_of_good hω t,
    renewalArrivalMeasure_Ioc_eq_natCast_of_good hω s] at hadd
  have hfin : renewalArrivalMeasure poissonCoord ω (Set.Ioc s t) < ⊤ := by
    have hlt : (unitPoissonCount ω t : ℝ≥0∞) < ⊤ := ENNReal.natCast_lt_top _
    rw [hadd] at hlt
    exact lt_of_le_of_lt le_add_self hlt
  have hsub : renewalArrivalMeasure poissonCoord ω (Set.Ioc s t) =
      ((unitPoissonCount ω t - unitPoissonCount ω s : ℕ) : ℝ≥0∞) := by
    have hle : unitPoissonCount ω s ≤ unitPoissonCount ω t :=
      monotone_unitPoissonCount_of_good hω hst
    have hnat : (unitPoissonCount ω t : ℝ≥0∞) =
        (unitPoissonCount ω s : ℝ≥0∞) +
          ((unitPoissonCount ω t - unitPoissonCount ω s : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hle]
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).mp (hadd.symm.trans hnat)
  rw [hsub]
  simp

/-- Each integer increment `unitPoissonCount ω t - unitPoissonCount ω s` ($s \le t$) has law
`Po(t - s)`. -/
theorem hasLaw_unitPoissonCount_sub {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω : PoissonChannelOmega ↦ unitPoissonCount ω t - unitPoissonCount ω s)
      (ProbabilityTheory.poissonMeasure (t - s)) poissonChannelMeasure := by
  have hfin : nnvolume (Set.Ioc s t) < ∞ := by
    rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have hraw := isPoissonRandomMeasure_poissonChannel.hasLaw_natFloor measurableSet_Ioc hfin
  rw [nnvolume_Ioc, ENNReal.toNNReal_coe] at hraw
  refine hraw.congr ?_
  filter_upwards [ae_isGoodPoissonChannel] with ω hω
  exact unitPoissonCount_sub_eq_Ioc_of_good hω hst

/-- Each real increment `unitPoissonPath ω t - unitPoissonPath ω s` ($s \le t$) has law
`(poissonMeasure (t - s)).map (Nat.cast : ℕ → ℝ)`. -/
theorem hasLaw_unitPoissonPath_sub {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω : PoissonChannelOmega ↦ unitPoissonPath ω t - unitPoissonPath ω s)
      ((ProbabilityTheory.poissonMeasure (t - s)).map (Nat.cast : ℕ → ℝ))
      poissonChannelMeasure := by
  have hcast : HasLaw (fun ω : PoissonChannelOmega ↦
      ((unitPoissonCount ω t - unitPoissonCount ω s : ℕ) : ℝ))
      ((ProbabilityTheory.poissonMeasure (t - s)).map (Nat.cast : ℕ → ℝ))
      poissonChannelMeasure :=
    (hasLaw_map (P := ProbabilityTheory.poissonMeasure (t - s))
      (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).aemeasurable).comp
      (hasLaw_unitPoissonCount_sub hst)
  refine hcast.congr ?_
  filter_upwards [ae_isGoodPoissonChannel] with ω hω
  rw [unitPoissonPath_apply_of_good hω t, unitPoissonPath_apply_of_good hω s,
    Nat.cast_sub (monotone_unitPoissonCount_of_good hω hst)]

/-- Disjoint increments of `unitPoissonPath` along any strictly increasing grid are mutually
independent. -/
theorem iIndepFun_unitPoissonPath_increments (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (ht : StrictMono t) :
    iIndepFun (fun (j : Fin n) (ω : PoissonChannelOmega) ↦
      unitPoissonPath ω (t j.succ) - unitPoissonPath ω (t j.castSucc))
      poissonChannelMeasure := by
  let A : Fin n → Set ℝ≥0 := fun j ↦ Set.Ioc (t j.castSucc) (t j.succ)
  have hA : ∀ j : Fin n, MeasurableSet (A j) := fun _ ↦ measurableSet_Ioc
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.Ioc_disjoint_Ioc_of_le (ht.monotone
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)))
    · exact (Set.Ioc_disjoint_Ioc_of_le (ht.monotone
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)))).symm
  have hind := (isPoissonRandomMeasure_poissonChannel.iIndepFun_eval hA hdisj).comp
    (fun _ (x : ℝ≥0∞) ↦ (⌊x.toNNReal⌋₊ : ℝ))
    (fun _ ↦ measurable_from_top.comp (Nat.measurable_floor.comp measurable_id.ennreal_toNNReal))
  refine hind.congr fun j ↦ ?_
  filter_upwards [ae_isGoodPoissonChannel] with ω hω
  have hle : t j.castSucc ≤ t j.succ := ht.monotone j.castSucc_le_succ
  simp only [Function.comp_apply, A]
  rw [← unitPoissonCount_sub_eq_Ioc_of_good hω hle,
    unitPoissonPath_apply_of_good hω (t j.succ),
    unitPoissonPath_apply_of_good hω (t j.castSucc),
    Nat.cast_sub (monotone_unitPoissonCount_of_good hω hle)]

/-- For $N \ge 1$ and $s \le t$, the rescaled increment $Y^N(t) - Y^N(s)$ has the same law as the
empirical average of $N$ i.i.d. increments of `unitPoissonPath` over intervals of length $t - s$. -/
theorem poissonMeasure_sub_law_eq_sum_iid {N : ℕ} (hN : 0 < N) {s t : ℝ≥0} (hst : s ≤ t) :
    (scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s) =
      poissonChannelMeasure.map (fun ω : PoissonChannelOmega ↦
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (unitPoissonPath ω (((k + 1 : ℕ) : ℝ≥0) * (t - s)) -
            unitPoissonPath ω ((k : ℝ≥0) * (t - s)))) := by
  have hmeas_sub : Measurable (fun y : MonotoneCadlagHalfLine ↦ y t - y s) :=
    (measurable_monotoneCadlagHalfLine_eval t).sub (measurable_monotoneCadlagHalfLine_eval s)
  rw [scaledPoissonLawOne_def, Measure.map_map hmeas_sub (measurable_scaledPoissonPathOne N)]
  have htel : ∀ ω : PoissonChannelOmega,
      (∑ k ∈ Finset.range N,
        (unitPoissonPath ω (((k + 1 : ℕ) : ℝ≥0) * (t - s)) -
          unitPoissonPath ω ((k : ℝ≥0) * (t - s)))) =
        unitPoissonPath ω ((N : ℝ≥0) * (t - s)) := fun ω ↦ by
    have hsum := Finset.sum_range_sub (fun k : ℕ ↦ unitPoissonPath ω ((k : ℝ≥0) * (t - s))) N
    simpa using hsum
  simp_rw [htel]
  have hcomp : ((fun y : MonotoneCadlagHalfLine ↦ y t - y s) ∘ scaledPoissonPathOne N) =
      (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘
        (fun ω : PoissonChannelOmega ↦
          unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) := by
    funext ω
    simp only [Function.comp_apply, scaledPoissonPathOne_apply_of_pos hN, mul_sub]
  have hrhs : (fun ω : PoissonChannelOmega ↦ (N : ℝ)⁻¹ * unitPoissonPath ω ((N : ℝ≥0) * (t - s))) =
      (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘
        (fun ω : PoissonChannelOmega ↦
          unitPoissonPath ω ((N : ℝ≥0) * (t - s)) - unitPoissonPath ω 0) := by
    funext ω
    simp
  have hm1 : Measurable (fun ω : PoissonChannelOmega ↦
      unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) :=
    ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
      ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)
  have hm2 : Measurable (fun ω : PoissonChannelOmega ↦
      unitPoissonPath ω ((N : ℝ≥0) * (t - s)) - unitPoissonPath ω 0) :=
    ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
      ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)
  rw [hcomp, hrhs,
    ← Measure.map_map (measurable_const_mul ((N : ℝ)⁻¹)) hm1,
    ← Measure.map_map (measurable_const_mul ((N : ℝ)⁻¹)) hm2]
  have hlaw1 := (hasLaw_unitPoissonPath_sub (mul_le_mul_of_nonneg_left hst (zero_le : (0 : ℝ≥0) ≤
    N))).map_eq
  have hlaw2 := (hasLaw_unitPoissonPath_sub (zero_le : 0 ≤ (N : ℝ≥0) * (t - s))).map_eq
  rw [hlaw1, hlaw2, ← mul_tsub, tsub_zero]

private lemma hasLDP_scaledPoisson_increment_one {s t : ℝ≥0} (hst : s < t) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (fun N ↦ (scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s))
      (poissonIncrementRate (t - s)) := by
  let Δ : ℝ≥0 := t - s
  have hΔ : 0 < Δ := tsub_pos_of_lt hst
  have hmeas_eq : (fun N : ℕ ↦
      (scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s)) =
      fun N : ℕ ↦ (ProbabilityTheory.poissonMeasure ((N : ℝ≥0) * Δ)).map
        (fun k : ℕ ↦ (N : ℝ)⁻¹ * (k : ℝ)) := by
    funext N
    have hmeas_sub : Measurable (fun y : MonotoneCadlagHalfLine ↦ y t - y s) :=
      (measurable_monotoneCadlagHalfLine_eval t).sub (measurable_monotoneCadlagHalfLine_eval s)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hconst1 : ((fun y : MonotoneCadlagHalfLine ↦ y t - y s) ∘ scaledPoissonPathOne 0) =
          fun _ ↦ (0 : ℝ) := by
        funext ω; simp
      have hconst2 : (fun k : ℕ ↦ ((0 : ℕ) : ℝ)⁻¹ * (k : ℝ)) = fun _ ↦ (0 : ℝ) := by
        funext k; simp
      rw [scaledPoissonLawOne_def, Measure.map_map hmeas_sub (measurable_scaledPoissonPathOne 0),
        hconst1, Measure.map_const, measure_univ, one_smul, hconst2, Measure.map_const,
        measure_univ, one_smul]
    · rw [scaledPoissonLawOne_def, Measure.map_map hmeas_sub (measurable_scaledPoissonPathOne N)]
      have hcomp : ((fun y : MonotoneCadlagHalfLine ↦ y t - y s) ∘ scaledPoissonPathOne N) =
          (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) ∘
            (fun ω : PoissonChannelOmega ↦
              unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) := by
        funext ω
        simp only [Function.comp_apply, scaledPoissonPathOne_apply_of_pos hN, mul_sub]
      have hm1 : Measurable (fun ω : PoissonChannelOmega ↦
          unitPoissonPath ω ((N : ℝ≥0) * t) - unitPoissonPath ω ((N : ℝ≥0) * s)) :=
        ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
          ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath)
      have hm_mul : Measurable (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) := measurable_const_mul ((N : ℝ)⁻¹)
      rw [hcomp, ← Measure.map_map hm_mul hm1,
        (hasLaw_unitPoissonPath_sub (mul_le_mul_of_nonneg_left hst.le zero_le)).map_eq,
        ← mul_tsub, Measure.map_map hm_mul (measurable_from_top (f := (Nat.cast : ℕ → ℝ)))]
      rfl
  rw [hmeas_eq]
  exact hasLDP_scaled_poissonMeasure hΔ

private lemma isExponentiallyTight_scaledPoisson_increment_one {s t : ℝ≥0} (hst : s < t) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (fun N ↦ (scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s)) := by
  have hldp := hasLDP_scaledPoisson_increment_one hst
  let Δ : ℝ≥0 := t - s
  have hΔ : 0 < Δ := tsub_pos_of_lt hst
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := NNReal.coe_pos.mpr hΔ
  rw [isExponentiallyTight_def]
  intro M
  let R : ℝ := (M : ℝ) + 1 + (Δ : ℝ) * Real.exp 1
  have hR_pos : 0 < R := by
    have hmul : 0 ≤ (Δ : ℝ) * Real.exp 1 := mul_nonneg Δ.coe_nonneg (Real.exp_pos 1).le
    dsimp only [R]; linarith [M.coe_nonneg]
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  have hsub : ∀ N : ℕ,
      ((scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s))
          (Set.Icc (-R) R)ᶜ ≤
        ((scaledPoissonLawOne N).map (fun y : MonotoneCadlagHalfLine ↦ y t - y s))
          (Set.Ici R) := fun N ↦ by
    have hm : Measurable (fun y : MonotoneCadlagHalfLine ↦ y t - y s) :=
      (measurable_monotoneCadlagHalfLine_eval t).sub (measurable_monotoneCadlagHalfLine_eval s)
    rw [Measure.map_apply hm isClosed_Icc.isOpen_compl.measurableSet,
      Measure.map_apply hm measurableSet_Ici]
    refine measure_mono fun y hy ↦ ?_
    have hnn : 0 ≤ y t - y s := sub_nonneg.mpr (y.monotone hst.le)
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
    rcases hy with hneg | hgt
    · linarith
    · exact hgt.le
  have hup := hldp.upper_bound (Set.Ici R) isClosed_Ici
  have hrate_ge : ENNReal.ofReal ((M : ℝ) + 1) ≤
      ⨅ x ∈ Set.Ici R, poissonIncrementRate Δ x := by
    refine le_iInf₂ fun x hx ↦ ?_
    rw [mem_Ici] at hx
    have hx_pos : 0 < x := hR_pos.trans_le hx
    rw [poissonIncrementRate_of_nonneg Δ hx_pos.le, poissonEntropy_of_pos (div_pos hx_pos hΔ_pos)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) (div_pos hx_pos hΔ_pos))
    rw [Real.log_div (Real.exp_pos 1).ne' (div_pos hx_pos hΔ_pos).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hcancel : x * (Real.exp 1 / (x / (Δ : ℝ)) - 1) = (Δ : ℝ) * Real.exp 1 - x := by
      field_simp [hx_pos.ne', hΔ_pos.ne']
    have hcancel2 : (Δ : ℝ) * (x / (Δ : ℝ) * Real.log (x / (Δ : ℝ)) - x / (Δ : ℝ) + 1) =
        x * Real.log (x / (Δ : ℝ)) - x + (Δ : ℝ) := by
      field_simp [hΔ_pos.ne']
    rw [hcancel] at hmul
    rw [hcancel2]
    dsimp only [R] at hx
    linarith [hΔ_pos]
  have hlim_le : limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
      ENNReal.log (((scaledPoissonLawOne N).map
        (fun y : MonotoneCadlagHalfLine ↦ y t - y s)) (Set.Icc (-R) R)ᶜ)) atTop ≤
      -((⨅ x ∈ Set.Ici R, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun N ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub N))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg))).trans hup
  have hneg_lt : -((⨅ x ∈ Set.Ici R, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) <
      -((M : ℝ) : EReal) := by
    have h1 : -((⨅ x ∈ Set.Ici R, poissonIncrementRate Δ x : ℝ≥0∞) : EReal) ≤
        -((ENNReal.ofReal ((M : ℝ) + 1) : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_ge)
    have h2 : -((ENNReal.ofReal ((M : ℝ) + 1) : ℝ≥0∞) : EReal) = -(((M : ℝ) + 1 : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [h2] at h1
    refine h1.trans_lt ?_
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith
  exact hlim_le.trans_lt hneg_lt

private lemma tendsto_invSpeedReal_nat_zero :
    Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
  tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop

private lemma eventually_invSpeedReal_nat_pos :
    ∀ᶠ N : ℕ in atTop, 0 < invSpeedReal (N : ℝ) :=
  (eventually_ge_atTop 1).mono fun _ hN ↦ invSpeedReal_pos (Nat.cast_pos.mpr hN)

private def finSnocHomeomorph (n : ℕ) : (Fin n → ℝ) × ℝ ≃ₜ (Fin (n + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init]
    · simp
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp [Fin.init]
  continuous_toFun := continuous_pi fun i ↦
    Fin.lastCases (by simp only [Fin.snoc_last]; exact continuous_snd)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst) i
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk (continuous_apply (Fin.last n))

private lemma hasLDP_and_tight_scaledPoisson_increments (n : ℕ) :
    ∀ (t : Fin (n + 1) → ℝ≥0), StrictMono t →
      HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
        (fun N ↦ (scaledPoissonLawOne N).map
          (fun y : MonotoneCadlagHalfLine ↦ fun j : Fin n ↦ y (t j.succ) - y (t j.castSucc)))
        (fun v : Fin n → ℝ ↦
          ∑ j : Fin n, poissonIncrementRate (t j.succ - t j.castSucc) (v j)) ∧
      IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
        (fun N ↦ (scaledPoissonLawOne N).map
          (fun y : MonotoneCadlagHalfLine ↦ fun j : Fin n ↦ y (t j.succ) - y (t j.castSucc))) := by
  induction n with
  | zero =>
    intro t _
    let μ : ℕ → Measure (Fin 0 → ℝ) := fun N ↦
      (scaledPoissonLawOne N).map
        (fun y : MonotoneCadlagHalfLine ↦ fun j : Fin 0 ↦ y (t j.succ) - y (t j.castSucc))
    have hprob : ∀ N : ℕ, IsProbabilityMeasure (μ N) := fun N ↦ by
      dsimp only [μ]
      infer_instance
    have hrate0 : (fun v : Fin 0 → ℝ ↦
        ∑ j : Fin 0, poissonIncrementRate (t j.succ - t j.castSucc) (v j)) = fun _ ↦ 0 := by
      funext v; simp
    refine ⟨?_, isExponentiallyTight_of_compactSpace eventually_invSpeedReal_nat_pos μ⟩
    rw [hrate0]
    refine ⟨lowerSemicontinuous_const, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hGuniv : G = Set.univ := Set.eq_univ_of_forall fun x ↦
          (Subsingleton.elim x x₀).symm ▸ hx₀
        subst hGuniv
        simp
    · rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · have hev : ∀ᶠ N : ℕ in atTop,
            ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (μ N ∅) = ⊥ :=
          eventually_invSpeedReal_nat_pos.mono fun N hN ↦ by
            rw [measure_empty, ENNReal.log_zero,
              EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hN))]
        rw [limsup_congr hev, limsup_const_bot]
        exact bot_le
      · have hFuniv : F = Set.univ := Set.eq_univ_of_forall fun x ↦
          (Subsingleton.elim x x₀).symm ▸ hx₀
        subst hFuniv
        simp
  | succ n ih =>
    intro t ht
    let t_init : Fin (n + 1) → ℝ≥0 := fun i ↦ t i.castSucc
    have ht_init : StrictMono t_init := fun i j hij ↦ ht (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨hldp₁, htight₁⟩ := ih t_init ht_init
    have hlt_last : t (Fin.last n).castSucc < t (Fin.last n).succ :=
      ht (Fin.last n).castSucc_lt_succ
    have hldp₂ := hasLDP_scaledPoisson_increment_one hlt_last
    have htight₂ := isExponentiallyTight_scaledPoisson_increment_one hlt_last
    let f_all : MonotoneCadlagHalfLine → (Fin (n + 1) → ℝ) :=
      fun y j ↦ y (t j.succ) - y (t j.castSucc)
    let f₁ : MonotoneCadlagHalfLine → (Fin n → ℝ) :=
      fun y j ↦ y (t_init j.succ) - y (t_init j.castSucc)
    let f₂ : MonotoneCadlagHalfLine → ℝ :=
      fun y ↦ y (t (Fin.last n).succ) - y (t (Fin.last n).castSucc)
    have hf₁_meas : Measurable f₁ := measurable_pi_iff.mpr fun j ↦
      (measurable_monotoneCadlagHalfLine_eval _).sub (measurable_monotoneCadlagHalfLine_eval _)
    have hf₂_meas : Measurable f₂ :=
      (measurable_monotoneCadlagHalfLine_eval _).sub (measurable_monotoneCadlagHalfLine_eval _)
    have hf_all_meas : Measurable f_all := measurable_pi_iff.mpr fun j ↦
      (measurable_monotoneCadlagHalfLine_eval _).sub (measurable_monotoneCadlagHalfLine_eval _)
    have hprob₁ : ∀ N : ℕ, IsProbabilityMeasure ((scaledPoissonLawOne N).map f₁) :=
      fun _ ↦ inferInstance
    have hprob₂ : ∀ N : ℕ, IsProbabilityMeasure ((scaledPoissonLawOne N).map f₂) :=
      fun _ ↦ inferInstance
    have hprod := product_ldp_sumRate tendsto_invSpeedReal_nat_zero
      hldp₁ hldp₂ htight₁ htight₂
    have htight_prod := isExponentiallyTight_prod
      tendsto_invSpeedReal_nat_zero htight₁ htight₂
    let e := finSnocHomeomorph n
    have hpush : ∀ N : ℕ,
        (scaledPoissonLawOne N).map f_all =
          (((scaledPoissonLawOne N).map f₁).prod ((scaledPoissonLawOne N).map f₂)).map e := by
      intro N
      have hpair : (scaledPoissonLawOne N).map (fun y ↦ (f₁ y, f₂ y)) =
          ((scaledPoissonLawOne N).map f₁).prod ((scaledPoissonLawOne N).map f₂) := by
        rw [scaledPoissonLawOne_def,
          Measure.map_map (hf₁_meas.prodMk hf₂_meas) (measurable_scaledPoissonPathOne N),
          Measure.map_map hf₁_meas (measurable_scaledPoissonPathOne N),
          Measure.map_map hf₂_meas (measurable_scaledPoissonPathOne N)]
        have hind_pair : IndepFun (f₁ ∘ scaledPoissonPathOne N) (f₂ ∘ scaledPoissonPathOne N)
            poissonChannelMeasure := by
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · have hc1 : f₁ ∘ scaledPoissonPathOne 0 = fun _ ↦ 0 := by
              funext ω j; simp [f₁]
            have hc2 : f₂ ∘ scaledPoissonPathOne 0 = fun _ ↦ 0 := by
              funext ω; simp [f₂]
            rw [hc1, hc2]
            exact indepFun_const_left 0 _
          · let tN : Fin (n + 2) → ℝ≥0 := fun i ↦ (N : ℝ≥0) * t i
            have htN : StrictMono tN := fun i j hij ↦
              mul_lt_mul_of_pos_left (ht hij) (Nat.cast_pos.mpr hN)
            have hind_all : iIndepFun (fun (j : Fin (n + 1)) (ω : PoissonChannelOmega) ↦
                (N : ℝ)⁻¹ * (unitPoissonPath ω (tN j.succ) - unitPoissonPath ω (tN j.castSucc)))
                poissonChannelMeasure :=
              (iIndepFun_unitPoissonPath_increments (n + 1) tN htN).comp
                (fun _ x ↦ (N : ℝ)⁻¹ * x) (fun _ ↦ measurable_const_mul ((N : ℝ)⁻¹))
            let S : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
            let T : Finset (Fin (n + 1)) := {Fin.last n}
            have hST : Disjoint S T := by
              rw [Finset.disjoint_singleton_right]
              simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro j
              exact Fin.castSucc_ne_last j
            have hmeas_inc : ∀ j : Fin (n + 1), Measurable (fun ω : PoissonChannelOmega ↦
                (N : ℝ)⁻¹ * (unitPoissonPath ω (tN j.succ) - unitPoissonPath ω (tN j.castSucc))) :=
              fun _ ↦ (measurable_const_mul ((N : ℝ)⁻¹)).comp
                (((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath).sub
                  ((measurable_monotoneCadlagHalfLine_eval _).comp measurable_unitPoissonPath))
            have hfin := hind_all.indepFun_finset S T hST hmeas_inc
            have hcomp_ind := hfin.comp
              (measurable_pi_iff.mpr fun j : Fin n ↦
                measurable_pi_apply (⟨j.castSucc,
                  Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : S))
              (measurable_pi_apply (⟨Fin.last n, Finset.mem_singleton_self _⟩ : T))
            refine hcomp_ind.congr ?_ ?_
            · refine Eventually.of_forall fun ω ↦ ?_
              funext j
              simp only [Function.comp_apply, f₁, t_init, tN, scaledPoissonPathOne_apply_of_pos hN,
                mul_sub, Fin.succ_castSucc]
            · refine Eventually.of_forall fun ω ↦ ?_
              simp only [Function.comp_apply, f₂, tN, scaledPoissonPathOne_apply_of_pos hN, mul_sub]
        exact (indepFun_iff_map_prod_eq_prod_map_map
          (hf₁_meas.comp (measurable_scaledPoissonPathOne N)).aemeasurable
          (hf₂_meas.comp (measurable_scaledPoissonPathOne N)).aemeasurable).mp hind_pair
      rw [← hpair, Measure.map_map e.continuous.measurable (hf₁_meas.prodMk hf₂_meas)]
      congr 1
      funext y
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [e, finSnocHomeomorph, f_all, f₂]
      · intro i
        simp [e, finSnocHomeomorph, f_all, f₁, t_init]
    have hrate_eq : TauCeti.Probability.contractedRate e
        (sumRate
          (fun v : Fin n → ℝ ↦
            ∑ j : Fin n, poissonIncrementRate (t_init j.succ - t_init j.castSucc) (v j))
          (poissonIncrementRate (t (Fin.last n).succ - t (Fin.last n).castSucc))) =
        (fun v : Fin (n + 1) → ℝ ↦
          ∑ j : Fin (n + 1), poissonIncrementRate (t j.succ - t j.castSucc) (v j)) := by
      funext v
      rw [TauCeti.Probability.contractedRate_apply]
      have hpre : e ⁻¹' {v} = {e.symm v} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
      rw [hpre, iInf_singleton, sumRate_apply, Fin.sum_univ_castSucc]
      simp [e, finSnocHomeomorph, t_init, Fin.init]
    have hldp_all := hprod.1.map hprod.2 e.continuous
    rw [hrate_eq] at hldp_all
    have htight_all := isExponentiallyTight_map_of_continuous e.continuous htight_prod
    have hfun : (fun N : ℕ ↦ (scaledPoissonLawOne N).map f_all) =
        fun N ↦ (((scaledPoissonLawOne N).map f₁).prod
          ((scaledPoissonLawOne N).map f₂)).map e := funext hpush
    rw [hfun]
    exact ⟨hldp_all, htight_all⟩

/-- **Finite-dimensional Cramér LDP for rescaled unit-rate Poisson increments**: for any strictly
increasing time grid $t_0 < t_1 < \dots < t_n$, the increment vector
$(Y^N(t_j) - Y^N(t_{j-1}))_{j=1}^n$ satisfies the full large deviation principle at speed $N^{-1}$
with the additive Poisson Cramér rate function. -/
theorem hasLDP_scaledPoisson_increments (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (ht : StrictMono t) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (fun N ↦ (scaledPoissonLawOne N).map
        (fun y : MonotoneCadlagHalfLine ↦ fun j : Fin n ↦ y (t j.succ) - y (t j.castSucc)))
      (fun v : Fin n → ℝ ↦
        ∑ j : Fin n, poissonIncrementRate (t j.succ - t j.castSucc) (v j)) :=
  (hasLDP_and_tight_scaledPoisson_increments n t ht).1

end Papers.arxiv_2406_12493
