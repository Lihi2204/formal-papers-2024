module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2403_11443.ExcursionDLP
public import Papers.arxiv_2403_11443.QueueComparison
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.MarkovChain.Equilibrium

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.Kernel.Invariance

/-!
# Stationary Distributions of the `M/D/1` Queues and Excursion Overshoot Density

Stationary distributions (`\bm{\psi}` and `\bm{\omega}`) of the standard (`𝒬`) and
partial-initial-job (`𝒬'`) `M/D/1` departure-time Markov chains, stochastic domination of their
stationary tails and first moments, exact low-state stationary formulas (`\psi_0, \psi_1, \omega_0,
\omega_1`), and the excursion overshoot probability density `g` in Banerjee, Erera, and Toriello
(`arXiv:2403.11443v2`, Section 2.2.2 and Appendix `\ref{queue_appendix}`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».existsUnique_md1StationaryDist`,
  `Papers.«arxiv-2403.11443».md1StationaryDist`,
  `Papers.«arxiv-2403.11443».md1StationaryDist_invariant`,
  `Papers.«arxiv-2403.11443».summable_mul_md1StationaryDist`,
  `Papers.«arxiv-2403.11443».md1StationaryDist_zero`,
  `Papers.«arxiv-2403.11443».md1StationaryDist_one`.
- `Papers.«arxiv-2403.11443».existsUnique_partialMD1StationaryDist`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist_invariant`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist_Ici_le`,
  `Papers.«arxiv-2403.11443».summable_mul_partialMD1StationaryDist`,
  `Papers.«arxiv-2403.11443».tsum_mul_partialMD1StationaryDist_le`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist_zero`,
  `Papers.«arxiv-2403.11443».partialMD1StationaryDist_one`.
- `Papers.«arxiv-2403.11443».excursionOvershootDensity`,
  `Papers.«arxiv-2403.11443».excursionOvershootDensity_nonneg`,
  `Papers.«arxiv-2403.11443».integrableOn_excursionOvershootDensity`,
  `Papers.«arxiv-2403.11443».exp_neg_excursionRate_unit`,
  `Papers.«arxiv-2403.11443».integral_excursionOvershootDensity_eq_one`,
  `Papers.«arxiv-2403.11443».integral_mul_excursionOvershootDensity_eq`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`):
  - Section 2.2.2 (`_main.tex` lines 307–316) and Appendix `\ref{queue_appendix}` (`_main.tex`
    lines 683–725).

## Formalization notes

See `Papers/arxiv-2403.11443/QueueErrata.lean` for the counterexample to the pointwise claim
`\omega_i \le \psi_i` at `_main.tex` line 312.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Poisson Moment, Discrete Measure, and Tail-Sum Helpers -/

private theorem hasSum_poisson_one (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k}) 1 := by
  refine (hasSum_one_poissonMeasure r).congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]

private theorem hasSum_poisson_id (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * (k : ℝ)) (r : ℝ) := by
  have h := hasSum_descFactorial_poissonMeasure r 1
  simp only [pow_one, Nat.descFactorial_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [poissonMeasure_real_singleton]

private theorem hasSum_poisson_sq (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * (k : ℝ) ^ 2) ((r : ℝ) + (r : ℝ) ^ 2) := by
  have h := (hasSum_descFactorial_poissonMeasure r 1).add (hasSum_descFactorial_poissonMeasure r 2)
  simp only [pow_one, Nat.descFactorial_one] at h
  refine h.congr_fun fun k ↦ ?_
  have hk2 : (k : ℝ) + (k.descFactorial 2 : ℝ) = (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, show m + 1 - 1 = m by omega]
      push_cast; ring
  rw [poissonMeasure_real_singleton, ← hk2]; ring

private theorem summable_and_tsum_map_poisson {S : Type*} [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (r : ℝ≥0) (f : ℕ → S) {V : S → ℝ}
    (hV : ∀ j, 0 ≤ V j) {S_val : ℝ}
    (hsum : HasSum (fun k : ℕ ↦ (poissonMeasure r).real {k} * V (f k)) S_val) :
    Summable (fun j : S ↦ ((poissonMeasure r).map f).real {j} * V j) ∧
      ∑' j : S, ((poissonMeasure r).map f).real {j} * V j = S_val := by
  let ν : Measure S := (poissonMeasure r).map f
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have henn : (∑' j : S, ENNReal.ofReal (ν.real {j} * V j)) = ENNReal.ofReal S_val := by
    have h1 : (∑' j : S, ENNReal.ofReal (ν.real {j} * V j)) =
        ∫⁻ j : S, ENNReal.ofReal (V j) ∂ν := by
      rw [lintegral_countable']
      exact tsum_congr fun j ↦ by
        rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top ν {j}), mul_comm]
    rw [h1]; dsimp only [ν]
    rw [MeasureTheory.lintegral_map (f := fun j : S ↦ ENNReal.ofReal (V j))
      (ENNReal.measurable_ofReal.comp Measurable.of_discrete) Measurable.of_discrete,
      lintegral_countable']
    have h2 : (∑' k : ℕ, ENNReal.ofReal (V (f k)) * poissonMeasure r {k}) =
        ∑' k : ℕ, ENNReal.ofReal ((poissonMeasure r).real {k} * V (f k)) :=
      tsum_congr fun k ↦ by
        rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
    rw [h2, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg measureReal_nonneg (hV (f k)))
      hsum.summable, hsum.tsum_eq]
  have hsumm : Summable (fun j : S ↦ ν.real {j} * V j) :=
    (ENNReal.summable_toReal (henn ▸ ENNReal.ofReal_ne_top)).congr fun j ↦
      ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (hV j))
  refine ⟨hsumm, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun j ↦ mul_nonneg measureReal_nonneg (hV j))
    (hsum.nonneg fun k ↦ mul_nonneg measureReal_nonneg (hV (f k)))).mp ?_⟩
  rwa [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg measureReal_nonneg (hV j)) hsumm]

private theorem summable_real_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] :
    Summable (fun y : S ↦ ν.real {y}) := by
  have ht := Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at ht
  exact ENNReal.summable_toReal (ht ▸ ENNReal.one_ne_top)

private theorem tsum_real_singleton_eq_one {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsProbabilityMeasure ν] :
    (∑' y : S, ν.real {y}) = 1 := by
  have ht := Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at ht
  refine ENNReal.ofReal_eq_one.mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) (summable_real_singleton ν)]
  exact (tsum_congr fun y ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]).trans ht

private theorem measureReal_singleton_le_one {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (x : S) : ν.real {x} ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem integral_discrete_eq_tsum {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν] (f : S → ℝ) :
    ∫ x, f x ∂ν = ∑' x : S, ν.real {x} * f x := by
  have hν_eq : ν = Measure.sum fun x : S ↦ ν {x} • Measure.dirac x := by
    ext s hs; rw [Measure.sum_apply _ hs, ← Measure.tsum_indicator_apply_singleton ν s hs]
    exact tsum_congr fun x ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hx : x ∈ s <;> simp [hx]
  conv_lhs => rw [hν_eq]
  simpa only [measureReal_def, smul_eq_mul, id_eq] using
    integral_sum_dirac (E := ℝ) (x := id) (f := f) (fun x ↦ measure_ne_top ν {x})

private theorem integrable_discrete_of_summable {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (ν : Measure S) [IsFiniteMeasure ν] {f : S → ℝ}
    (hs : Summable (fun x : S ↦ ν.real {x} * |f x|)) : Integrable f ν := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hc : (∑' x : S, ‖f x‖ₑ * ν {x}) = ∑' x : S, ENNReal.ofReal (ν.real {x} * |f x|) :=
    tsum_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν {x}), mul_comm]
  rw [hc, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

private theorem measurable_poisson_scale (lam₁ : ℝ≥0) (k : ℕ) :
    Measurable (fun u : ℝ ↦ (poissonMeasure (u.toNNReal * lam₁)).real {k}) := by
  have hr : Measurable (fun u : ℝ ↦ u.toNNReal * lam₁) :=
    continuous_real_toNNReal.measurable.mul measurable_const
  simp_rw [poissonMeasure_real_singleton]
  exact ((NNReal.continuous_coe.measurable.comp hr).neg.exp.mul
    ((NNReal.continuous_coe.measurable.comp hr).pow_const k)).div_const _

private theorem hasSum_integral_mul_poisson_weight {g : ℝ → ℝ} (lam₁ : ℝ≥0) (w : ℕ → ℝ) (W : ℝ → ℝ)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hw0 : ∀ k, 0 ≤ w k) (hW_int : IntegrableOn (fun u ↦ g u * W u) (Set.Ioc 0 1))
    (hlim : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ (poissonMeasure (u.toNNReal * lam₁)).real {k} * w k) (W u)) :
    HasSum (fun k : ℕ ↦
        (∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}) * w k)
      (∫ u in (0 : ℝ)..1, g u * W u) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {k} * w k
  have hae : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    (hg_int.1.mul (measurable_poisson_scale lam₁ k).aestronglyMeasurable).mul
      measurable_const.aestronglyMeasurable
  have h_bound (k : ℕ) : ∀ᵐ u ∂μ, ‖F k u‖ ≤ F k u := hae.mono fun u hu ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg0 u hu) measureReal_nonneg) (hw0 k))]
  have h_lim : ∀ᵐ u ∂μ, HasSum (fun k ↦ F k u) (g u * W u) := hae.mono fun u hu ↦
    ((hlim u hu).mul_left (g u)).congr_fun fun k ↦ by dsimp [F]; ring
  have hsum := hasSum_integral_of_dominated_convergence F hF_meas h_bound
    (h_lim.mono fun _ hu ↦ hu.summable)
    (hW_int.congr (h_lim.mono fun _ hu ↦ hu.tsum_eq.symm)) h_lim
  have hsum' : HasSum (fun k : ℕ ↦ ∫ u in (0 : ℝ)..1, F k u) (∫ u in (0 : ℝ)..1, g u * W u) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hsum
  exact hsum'.congr_fun fun k ↦ by dsimp [F]; rw [intervalIntegral.integral_mul_const]

private theorem tsum_mul_nat_eq_tsum_Ici (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hs : Summable (fun i : ℕ ↦ ν.real {i} * (i : ℝ))) :
    Summable (fun k : ℕ ↦ ν.real (Set.Ici (k + 1))) ∧
      (∑' i : ℕ, ν.real {i} * (i : ℝ)) = ∑' k : ℕ, ν.real (Set.Ici (k + 1)) := by
  have henn : (∑' i : ℕ, ENNReal.ofReal (ν.real {i} * (i : ℝ))) =
      ∑' k : ℕ, ν (Set.Ici (k + 1)) := by
    have hL : (∑' i : ℕ, ENNReal.ofReal (ν.real {i} * (i : ℝ))) =
        ∑' i : ℕ, ∑' k : ℕ, if k + 1 ≤ i then ν {i} else 0 := tsum_congr fun i ↦ by
      rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ν {i}), ENNReal.ofReal_natCast,
        tsum_eq_sum (s := Finset.range i) fun k hk ↦ by
          simp [show ¬(k + 1 ≤ i) by rw [Finset.mem_range] at hk; omega]]
      have hfin : (∑ k ∈ Finset.range i, if k + 1 ≤ i then ν {i} else 0) =
          ∑ _k ∈ Finset.range i, ν {i} :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp [show k + 1 ≤ i by rw [Finset.mem_range] at hk; omega]
      rw [hfin, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [hL, tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [← Measure.tsum_indicator_apply_singleton ν (Set.Ici (k + 1)) measurableSet_Ici]
    exact tsum_congr fun i ↦ by by_cases hi : k + 1 ≤ i <;> simp [hi]
  have hs_tail : Summable (fun k : ℕ ↦ ν.real (Set.Ici (k + 1))) := ENNReal.summable_toReal <| by
    rw [← henn, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg i)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨hs_tail, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun i ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg i))
    (tsum_nonneg fun _ ↦ measureReal_nonneg)).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg i)) hs,
    henn, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs_tail]
  exact tsum_congr fun k ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ### 2. `M/D/1` and Partial-Job `M/D/1` Stationary Distributions & Domination -/

private theorem isIrreducible_nat_of_step {κ : Kernel ℕ ℕ}
    (hup : ∀ i : ℕ, 0 < (κ i).real {i + 1}) (hdown : ∀ i : ℕ, 0 < (κ (i + 1)).real {i}) :
    κ.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hr (x y : ℕ) (h : 0 < (κ x).real {y}) : κ.Reaches x y :=
    Kernel.reaches_of_pos ((ENNReal.toReal_pos_iff.mp (by rwa [← measureReal_def])).1)
  intro a b
  rcases le_total a b with hab | hba
  · induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a | succ k _ ih => exact ih.trans (hr k (k + 1) (hup k))
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b | succ k _ ih => exact (hr (k + 1) k (hdown k)).trans ih

private theorem isAperiodic_of_zero_loop {κ : Kernel ℕ ℕ}
    [κ.IsIrreducible Measure.count] (h0 : 0 < (κ 0).real {0}) : κ.IsAperiodic := by
  rw [Kernel.isAperiodic_iff_period_eq_one 0]
  exact Kernel.period_eq_one_of_pos_apply
    ((ENNReal.toReal_pos_iff.mp (by rwa [← measureReal_def])).1)

private theorem isIrreducible_md1DepartureKernel {lam₁ : ℝ≥0} (hpos : 0 < lam₁) :
    (md1DepartureKernel lam₁).IsIrreducible Measure.count := by
  have hR : (0 : ℝ) < lam₁ := hpos
  refine isIrreducible_nat_of_step (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      poissonMeasure_real_singleton]; positivity
  · rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      poissonMeasure_real_singleton]; positivity

private theorem partialMD1ZeroMeasure_real_singleton_pos {lam₁ : ℝ≥0} (hpos : 0 < lam₁)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (k : ℕ) :
    0 < (partialMD1ZeroMeasure lam₁ g).real {k} := by
  rw [partialMD1ZeroMeasure_real_singleton lam₁ hg0 hg_int hg1 k,
    intervalIntegral.integral_of_le zero_le_one]
  let f : ℝ → ℝ := fun u ↦ g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}
  have hf_int : IntegrableOn f (Set.Ioc 0 1) := by
    refine Integrable.mono' hg_int
      (hg_int.1.mul (measurable_poisson_scale lam₁ k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 u hu), abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (hg0 u hu) (measureReal_singleton_le_one _ k)
  have hf_nn : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 1)), 0 ≤ f u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg (hg0 u hu) measureReal_nonneg
  by_contra! hle0
  have hae0 : f =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hf_nn))
  have hg_ae0 : g =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae0] with u hu hfu
    have hp_pos : 0 < (poissonMeasure (u.toNNReal * lam₁)).real {k} := by
      rw [poissonMeasure_real_singleton]
      have hr : (0 : ℝ) < ((u.toNNReal * lam₁ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]; exact mul_pos hu.1 hpos
      positivity
    exact (mul_eq_zero.mp hfu).resolve_right hp_pos.ne'
  have : ∫ u in (0 : ℝ)..1, g u = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hg_ae0]; simp
  linarith

private theorem isIrreducible_partialMD1DepartureKernel {lam₁ : ℝ≥0} (hpos : 0 < lam₁)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    (partialMD1DepartureKernel lam₁ g).IsIrreducible Measure.count := by
  have hR : (0 : ℝ) < lam₁ := hpos
  refine isIrreducible_nat_of_step (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [partialMD1DepartureKernel_apply]
    split_ifs with hi0
    · subst hi0; exact partialMD1ZeroMeasure_real_singleton_pos hpos hg0 hg_int hg1 1
    · rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        poissonMeasure_real_singleton]; positivity
  · rw [partialMD1DepartureKernel_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i)),
      md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      poissonMeasure_real_singleton]; positivity

private theorem md1DepartureKernel_quad_drift (lam₁ : ℝ≥0) (i : ℕ) :
    Summable (fun j : ℕ ↦ (md1DepartureKernel lam₁ i).real {j} * (j : ℝ) ^ 2) ∧
      2 * (1 - (lam₁ : ℝ)) * (i : ℝ) +
        ∑' j : ℕ, (md1DepartureKernel lam₁ i).real {j} * (j : ℝ) ^ 2 ≤
          (i : ℝ) ^ 2 + (1 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
  let a : ℝ := ((i - 1 : ℕ) : ℝ)
  have hsum_poly : HasSum (fun k : ℕ ↦ (poissonMeasure lam₁).real {k} * (((i - 1) + k : ℕ) : ℝ) ^ 2)
      (a ^ 2 + 2 * a * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
    have hcomb := (((hasSum_poisson_one lam₁).mul_left (a ^ 2)).add
      ((hasSum_poisson_id lam₁).mul_left (2 * a))).add (hasSum_poisson_sq lam₁)
    have hfun : (fun k : ℕ ↦ (poissonMeasure lam₁).real {k} * (((i - 1) + k : ℕ) : ℝ) ^ 2) =
        fun k ↦ a ^ 2 * (poissonMeasure lam₁).real {k} +
          2 * a * ((poissonMeasure lam₁).real {k} * (k : ℝ)) +
          (poissonMeasure lam₁).real {k} * (k : ℝ) ^ 2 := by ext k; push_cast [a]; ring
    rw [hfun]; simpa only [mul_one, add_assoc] using hcomb
  obtain ⟨hsumm, htsum⟩ := summable_and_tsum_map_poisson lam₁ (fun k : ℕ ↦ (i - 1) + k)
    (V := fun j : ℕ ↦ (j : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) hsum_poly
  refine ⟨hsumm, ?_⟩
  rw [md1DepartureKernel_apply, htsum]
  cases i with
  | zero => simp [a]
  | succ m =>
    have hm : a = (m : ℝ) := by simp [a]
    rw [hm]; push_cast
    have hlam0 : (0 : ℝ) ≤ (lam₁ : ℝ) := lam₁.coe_nonneg
    linarith [show ((m : ℝ) ^ 2 + 2 * (m : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) +
        2 * (1 - (lam₁ : ℝ)) * ((m : ℝ) + 1) =
        ((m : ℝ) + 1) ^ 2 + (1 - (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) by ring]

private theorem integrableOn_mul_poly {g : ℝ → ℝ} (lam₁ : ℝ≥0)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1)) :
    IntegrableOn (fun u ↦ g u * (u * (lam₁ : ℝ) + (u * (lam₁ : ℝ)) ^ 2)) (Set.Ioc 0 1) := by
  have hcont : Continuous (fun u : ℝ ↦ u * (lam₁ : ℝ) + (u * (lam₁ : ℝ)) ^ 2) := by fun_prop
  refine Integrable.mono' (hg_int.mul_const ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2))
    (hg_int.1.mul hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h1 : u * (lam₁ : ℝ) ≤ (lam₁ : ℝ) := mul_le_of_le_one_left lam₁.coe_nonneg hu.2
  have h2 : (u * (lam₁ : ℝ)) ^ 2 ≤ (lam₁ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu.1.le lam₁.coe_nonneg) h1 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 u hu),
    abs_of_nonneg (add_nonneg (mul_nonneg hu.1.le lam₁.coe_nonneg) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hg0 u hu)

private theorem hasSum_integral_mul_poisson_sq {g : ℝ → ℝ} (lam₁ : ℝ≥0)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1)) :
    HasSum (fun k : ℕ ↦
        (∫ u in (0 : ℝ)..1, g u * (poissonMeasure (u.toNNReal * lam₁)).real {k}) * (k : ℝ) ^ 2)
      (∫ u in (0 : ℝ)..1, g u * (u * (lam₁ : ℝ) + (u * (lam₁ : ℝ)) ^ 2)) :=
  hasSum_integral_mul_poisson_weight lam₁ (fun k ↦ (k : ℝ) ^ 2)
    (fun u ↦ u * (lam₁ : ℝ) + (u * (lam₁ : ℝ)) ^ 2) hg0 hg_int (fun _ ↦ sq_nonneg _)
    (integrableOn_mul_poly lam₁ hg0 hg_int) fun u hu ↦ by
      have hr : ((u.toNNReal * lam₁ : ℝ≥0) : ℝ) = u * (lam₁ : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]
      simpa only [hr] using hasSum_poisson_sq (u.toNNReal * lam₁)

private theorem integral_mul_poly_le {g : ℝ → ℝ} (lam₁ : ℝ≥0)
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1)) :
    (∫ u in (0 : ℝ)..1, g u * (u * (lam₁ : ℝ) + (u * (lam₁ : ℝ)) ^ 2)) ≤
      (∫ u in (0 : ℝ)..1, g u) * ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
  rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_ae (integrableOn_mul_poly lam₁ hg0 hg_int) (hg_int.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h1 : u * (lam₁ : ℝ) ≤ (lam₁ : ℝ) := mul_le_of_le_one_left lam₁.coe_nonneg hu.2
  have h2 : (u * (lam₁ : ℝ)) ^ 2 ≤ (lam₁ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu.1.le lam₁.coe_nonneg) h1 2
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hg0 u hu)

private theorem partialMD1DepartureKernel_quad_drift {lam₁ : ℝ≥0} {g : ℝ → ℝ}
    (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (i : ℕ) :
    Summable (fun j : ℕ ↦ (partialMD1DepartureKernel lam₁ g i).real {j} * (j : ℝ) ^ 2) ∧
      2 * (1 - (lam₁ : ℝ)) * (i : ℝ) +
        ∑' j : ℕ, (partialMD1DepartureKernel lam₁ g i).real {j} * (j : ℝ) ^ 2 ≤
          (i : ℝ) ^ 2 + (1 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
  cases i with
  | zero =>
    have h0_eq : (fun j : ℕ ↦ (partialMD1DepartureKernel lam₁ g 0).real {j} * (j : ℝ) ^ 2) =
        fun j : ℕ ↦ (∫ u in (0 : ℝ)..1,
          g u * (poissonMeasure (u.toNNReal * lam₁)).real {j}) * (j : ℝ) ^ 2 := by
      ext j
      rw [partialMD1DepartureKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        partialMD1ZeroMeasure_real_singleton lam₁ hg0 hg_int hg1 j]
    have hsum := hasSum_integral_mul_poisson_sq lam₁ hg0 hg_int
    rw [h0_eq]
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    have hle := integral_mul_poly_le lam₁ hg0 hg_int
    rw [hg1, one_mul] at hle
    simp only [Nat.cast_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    linarith
  | succ m =>
    simpa [partialMD1DepartureKernel_apply] using md1DepartureKernel_quad_drift lam₁ (m + 1)

private theorem existsUnique_nat_of_quad_drift (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {lam₁ : ℝ≥0} (hlt : (lam₁ : ℝ) < 1)
    (hdrift : ∀ i : ℕ, Summable (fun j : ℕ ↦ (κ i).real {j} * (j : ℝ) ^ 2) ∧
      2 * (1 - (lam₁ : ℝ)) * (i : ℝ) + ∑' j : ℕ, (κ i).real {j} * (j : ℝ) ^ 2 ≤
        (i : ℝ) ^ 2 + (1 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)) :
    ∃! π : Measure ℕ, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have hd : 0 < 2 * (1 - (lam₁ : ℝ)) := by linarith
  let M : ℕ := ⌈(2 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) / (2 * (1 - (lam₁ : ℝ)))⌉₊
  refine Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real κ (Set.Iic M)
    (Set.finite_Iic M) ⟨0, Set.mem_Iic.mpr (Nat.zero_le M)⟩ 1 zero_lt_one
    (fun i : ℕ ↦ (i : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) (fun i hiA ↦ ?_) (fun i _ ↦ (hdrift i).1)
  have hi_ge : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (not_le.mp (by simpa using hiA) : M < i)
  have hmul : 2 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2 ≤ 2 * (1 - (lam₁ : ℝ)) * (M : ℝ) :=
    (div_le_iff₀' hd).mp (Nat.le_ceil _)
  have h2 : 2 * (1 - (lam₁ : ℝ)) * (M : ℝ) ≤ 2 * (1 - (lam₁ : ℝ)) * (i : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  obtain ⟨hs, hle⟩ := hdrift i
  exact ⟨hs, by linarith⟩

/-- Existence and uniqueness of the stationary distribution `\bm{\psi}` of the standard `M/D/1`
departure-time chain `md1DepartureKernel lam₁` whenever `0 < lam₁` and `(lam₁ : ℝ) < 1`. -/
theorem existsUnique_md1StationaryDist {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) :
    ∃! ψ : Measure ℕ, IsProbabilityMeasure ψ ∧ (md1DepartureKernel lam₁).Invariant ψ := by
  have := isIrreducible_md1DepartureKernel hpos
  exact existsUnique_nat_of_quad_drift (md1DepartureKernel lam₁) hlt
    (md1DepartureKernel_quad_drift lam₁)

/-- Unique stationary distribution `\bm{\psi}` of the standard `M/D/1` departure-time Markov chain
`md1DepartureKernel lam₁` (falling back to `Measure.dirac 0` outside `0 < lam₁ < 1`). -/
noncomputable def md1StationaryDist (lam₁ : ℝ≥0) : Measure ℕ :=
  if h : 0 < lam₁ ∧ (lam₁ : ℝ) < 1 then
    (existsUnique_md1StationaryDist h.1 h.2).exists.choose
  else Measure.dirac 0

/-- Definitional unfolding of `md1StationaryDist`. -/
theorem md1StationaryDist_def (lam₁ : ℝ≥0) :
    md1StationaryDist lam₁ =
      if h : 0 < lam₁ ∧ (lam₁ : ℝ) < 1 then
        (existsUnique_md1StationaryDist h.1 h.2).exists.choose
      else Measure.dirac 0 := by rfl

/-- `md1StationaryDist lam₁` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureMd1StationaryDist (lam₁ : ℝ≥0) :
    IsProbabilityMeasure (md1StationaryDist lam₁) := by
  rw [md1StationaryDist_def]
  split_ifs with h
  · exact (existsUnique_md1StationaryDist h.1 h.2).exists.choose_spec.1
  · exact Measure.dirac.isProbabilityMeasure

/-- Invariance of `md1StationaryDist lam₁` under `md1DepartureKernel lam₁` for `0 < lam₁ < 1`. -/
theorem md1StationaryDist_invariant {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) :
    (md1DepartureKernel lam₁).Invariant (md1StationaryDist lam₁) := by
  rw [md1StationaryDist_def]
  split_ifs with h
  · exact (existsUnique_md1StationaryDist h.1 h.2).exists.choose_spec.2
  · exact absurd ⟨hpos, hlt⟩ h

/-- Finite stationary first moment `∑_{i=0}^∞ i ψ_i < ∞` of the `M/D/1` departure-time chain. -/
theorem summable_mul_md1StationaryDist {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) :
    Summable (fun i : ℕ ↦ (md1StationaryDist lam₁).real {i} * (i : ℝ)) := by
  have hd : 0 < 2 * (1 - (lam₁ : ℝ)) := by linarith
  have hres := Kernel.tsum_mul_le_of_foster_invariant (md1DepartureKernel lam₁)
    (md1StationaryDist_invariant hpos hlt) (f := fun i : ℕ ↦ 2 * (1 - (lam₁ : ℝ)) * (i : ℝ))
    (c := fun _ : ℕ ↦ 1 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) (V := fun i : ℕ ↦ (i : ℝ) ^ 2)
    (fun i ↦ mul_nonneg hd.le (Nat.cast_nonneg i)) (fun _ ↦ by positivity) (fun _ ↦ sq_nonneg _)
    (fun i ↦ (md1DepartureKernel_quad_drift lam₁ i).1)
    (fun i ↦ (md1DepartureKernel_quad_drift lam₁ i).2)
    ((summable_real_singleton (md1StationaryDist lam₁)).mul_right _)
  exact (hres.1.mul_right (2 * (1 - (lam₁ : ℝ)))⁻¹).congr fun i ↦ by field_simp [hd.ne']

/-- Existence and uniqueness of the stationary distribution `\bm{\omega}` of the modified
partial-initial-job `M/D/1` departure-time chain `partialMD1DepartureKernel lam₁ g`. -/
theorem existsUnique_partialMD1StationaryDist {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    ∃! ω : Measure ℕ, IsProbabilityMeasure ω ∧ (partialMD1DepartureKernel lam₁ g).Invariant ω := by
  have := isIrreducible_partialMD1DepartureKernel hpos hg0 hg_int hg1
  exact existsUnique_nat_of_quad_drift (partialMD1DepartureKernel lam₁ g) hlt
    (partialMD1DepartureKernel_quad_drift hg0 hg_int hg1)

/-- Unique stationary distribution `\bm{\omega}` of the partial-initial-job `M/D/1` departure-time
chain `partialMD1DepartureKernel lam₁ g` (falling back to `Measure.dirac 0` outside the valid
density and stability regime). -/
noncomputable def partialMD1StationaryDist (lam₁ : ℝ≥0) (g : ℝ → ℝ) : Measure ℕ :=
  @dite (Measure ℕ)
    (0 < lam₁ ∧ (lam₁ : ℝ) < 1 ∧ (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) ∧
      IntegrableOn g (Set.Ioc 0 1) ∧ ∫ u in (0 : ℝ)..1, g u = 1)
    (Classical.propDecidable _)
    (fun h ↦
      (existsUnique_partialMD1StationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists.choose)
    (fun _ ↦ Measure.dirac 0)

/-- Definitional unfolding of `partialMD1StationaryDist`. -/
theorem partialMD1StationaryDist_def (lam₁ : ℝ≥0) (g : ℝ → ℝ) :
    partialMD1StationaryDist lam₁ g =
      @dite (Measure ℕ)
        (0 < lam₁ ∧ (lam₁ : ℝ) < 1 ∧ (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) ∧
          IntegrableOn g (Set.Ioc 0 1) ∧ ∫ u in (0 : ℝ)..1, g u = 1)
        (Classical.propDecidable _)
        (fun h ↦
          (existsUnique_partialMD1StationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2).exists.choose)
        (fun _ ↦ Measure.dirac 0) := by rfl

/-- `partialMD1StationaryDist lam₁ g` is always a probability measure on `ℕ`. -/
instance instIsProbabilityMeasurePartialMD1StationaryDist (lam₁ : ℝ≥0) (g : ℝ → ℝ) :
    IsProbabilityMeasure (partialMD1StationaryDist lam₁ g) := by
  classical
  rw [partialMD1StationaryDist_def]
  split_ifs with h
  · exact (existsUnique_partialMD1StationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).exists.choose_spec.1
  · exact Measure.dirac.isProbabilityMeasure

/-- Invariance of `partialMD1StationaryDist lam₁ g` under `partialMD1DepartureKernel lam₁ g`. -/
theorem partialMD1StationaryDist_invariant {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    (partialMD1DepartureKernel lam₁ g).Invariant (partialMD1StationaryDist lam₁ g) := by
  classical
  rw [partialMD1StationaryDist_def]
  split_ifs with h
  · exact (existsUnique_partialMD1StationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).exists.choose_spec.2
  · exact absurd ⟨hpos, hlt, hg0, hg_int, hg1⟩ h

/-- Stationary tail stochastic domination: `\bm{\omega}([k, ∞)) ≤ \bm{\psi}([k, ∞))` for all
`k : ℕ`, obtained by passing the `n`-step stochastic domination to the total-variation ergodic
limit. -/
theorem partialMD1StationaryDist_Ici_le {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (k : ℕ) :
    (partialMD1StationaryDist lam₁ g).real (Set.Ici k) ≤
      (md1StationaryDist lam₁).real (Set.Ici k) := by
  have h_lim (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count] (π : Measure ℕ)
      [IsProbabilityMeasure π] (hπ : κ.Invariant π) (ha : κ.IsAperiodic) :
      Tendsto (fun n : ℕ ↦ ((κ ^ n) 0).real (Set.Ici k)) atTop (𝓝 (π.real (Set.Ici k))) := by
    have htv := hπ.tendsto_tvDist_pow_comp ha (Measure.dirac 0)
    have hcomp (n : ℕ) : ((κ ^ n : Kernel ℕ ℕ) ∘ₘ Measure.dirac 0) = (κ ^ n) 0 :=
      Measure.dirac_bind (κ ^ n).measurable 0
    simp_rw [hcomp] at htv
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htv)
    rw [Real.norm_eq_abs]
    exact MeasureTheory.abs_measureReal_sub_le_tvDist measurableSet_Ici
  have := isIrreducible_partialMD1DepartureKernel hpos hg0 hg_int hg1
  have := isIrreducible_md1DepartureKernel hpos
  have ha1 : (partialMD1DepartureKernel lam₁ g).IsAperiodic := isAperiodic_of_zero_loop <| by
    rw [partialMD1DepartureKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact partialMD1ZeroMeasure_real_singleton_pos hpos hg0 hg_int hg1 0
  have ha2 : (md1DepartureKernel lam₁).IsAperiodic := isAperiodic_of_zero_loop <| by
    rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      poissonMeasure_real_singleton]; positivity
  exact le_of_tendsto_of_tendsto
    (h_lim _ _ (partialMD1StationaryDist_invariant hpos hlt hg0 hg_int hg1) ha1)
    (h_lim _ _ (md1StationaryDist_invariant hpos hlt) ha2)
    (Filter.Eventually.of_forall fun n ↦
      pow_partialMD1DepartureKernel_Ici_le lam₁ hg0 hg_int hg1 n k)

/-- Finite stationary first moment `∑_{i=0}^∞ i ω_i < ∞` of the partial-job `M/D/1` chain. -/
theorem summable_mul_partialMD1StationaryDist {lam₁ : ℝ≥0} (hpos : 0 < lam₁)
    (hlt : (lam₁ : ℝ) < 1) {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc 0 1)) (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    Summable (fun i : ℕ ↦ (partialMD1StationaryDist lam₁ g).real {i} * (i : ℝ)) := by
  have hd : 0 < 2 * (1 - (lam₁ : ℝ)) := by linarith
  have hres := Kernel.tsum_mul_le_of_foster_invariant (partialMD1DepartureKernel lam₁ g)
    (partialMD1StationaryDist_invariant hpos hlt hg0 hg_int hg1)
    (f := fun i : ℕ ↦ 2 * (1 - (lam₁ : ℝ)) * (i : ℝ))
    (c := fun _ : ℕ ↦ 1 + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) (V := fun i : ℕ ↦ (i : ℝ) ^ 2)
    (fun i ↦ mul_nonneg hd.le (Nat.cast_nonneg i)) (fun _ ↦ by positivity) (fun _ ↦ sq_nonneg _)
    (fun i ↦ (partialMD1DepartureKernel_quad_drift hg0 hg_int hg1 i).1)
    (fun i ↦ (partialMD1DepartureKernel_quad_drift hg0 hg_int hg1 i).2)
    ((summable_real_singleton (partialMD1StationaryDist lam₁ g)).mul_right _)
  exact (hres.1.mul_right (2 * (1 - (lam₁ : ℝ)))⁻¹).congr fun i ↦ by field_simp [hd.ne']

/-- Stationary first-moment domination: `∑_{i=0}^∞ i ω_i ≤ ∑_{i=0}^∞ i ψ_i`. -/
theorem tsum_mul_partialMD1StationaryDist_le {lam₁ : ℝ≥0} (hpos : 0 < lam₁)
    (hlt : (lam₁ : ℝ) < 1) {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u)
    (hg_int : IntegrableOn g (Set.Ioc 0 1)) (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    (∑' i : ℕ, (partialMD1StationaryDist lam₁ g).real {i} * (i : ℝ)) ≤
      ∑' i : ℕ, (md1StationaryDist lam₁).real {i} * (i : ℝ) := by
  obtain ⟨hs1, heq1⟩ := tsum_mul_nat_eq_tsum_Ici (partialMD1StationaryDist lam₁ g)
    (summable_mul_partialMD1StationaryDist hpos hlt hg0 hg_int hg1)
  obtain ⟨hs2, heq2⟩ := tsum_mul_nat_eq_tsum_Ici (md1StationaryDist lam₁)
    (summable_mul_md1StationaryDist hpos hlt)
  rw [heq1, heq2]
  exact Summable.tsum_le_tsum
    (fun k ↦ partialMD1StationaryDist_Ici_le hpos hlt hg0 hg_int hg1 (k + 1)) hs1 hs2

private theorem md1DepartureKernel_integral_natCast (lam₁ : ℝ≥0) (i : ℕ) :
    (∫ j : ℕ, (j : ℝ) ∂md1DepartureKernel lam₁ i) = ((i - 1 : ℕ) : ℝ) + (lam₁ : ℝ) := by
  rw [integral_discrete_eq_tsum]
  have hsum : HasSum (fun k : ℕ ↦ (poissonMeasure lam₁).real {k} * (((i - 1) + k : ℕ) : ℝ))
      (((i - 1 : ℕ) : ℝ) + (lam₁ : ℝ)) := by
    have hcomb := ((hasSum_poisson_one lam₁).mul_left (((i - 1 : ℕ) : ℝ))).add
      (hasSum_poisson_id lam₁)
    have hfun : (fun k : ℕ ↦ (poissonMeasure lam₁).real {k} * (((i - 1) + k : ℕ) : ℝ)) =
        fun k ↦ ((i - 1 : ℕ) : ℝ) * (poissonMeasure lam₁).real {k} +
          (poissonMeasure lam₁).real {k} * (k : ℝ) := by ext k; push_cast; ring
    rw [hfun]; simpa only [mul_one] using hcomb
  exact (summable_and_tsum_map_poisson lam₁ (fun k : ℕ ↦ (i - 1) + k)
    (V := fun j : ℕ ↦ (j : ℝ)) (fun j ↦ Nat.cast_nonneg j) hsum).2

private theorem stationary_zero_from_linear_drift (κ : Kernel ℕ ℕ)
    (π : Measure ℕ) [IsProbabilityMeasure π] (hinv : κ.Invariant π) (lam₁ : ℝ≥0) (d₀ : ℝ)
    (hsumm : Summable (fun i : ℕ ↦ π.real {i} * (i : ℝ))) (hd₀ : 0 < d₀)
    (h0 : (∫ j : ℕ, (j : ℝ) ∂κ 0) = d₀ + ((lam₁ : ℝ) - 1))
    (hsucc : ∀ m : ℕ, (∫ j : ℕ, (j : ℝ) ∂κ (m + 1)) = (m : ℝ) + (lam₁ : ℝ)) :
    π.real {0} = (1 - (lam₁ : ℝ)) / d₀ := by
  have hint : Integrable (fun i : ℕ ↦ (i : ℝ)) π := integrable_discrete_of_summable π
    (hsumm.congr fun i ↦ by rw [abs_of_nonneg (Nat.cast_nonneg i)])
  have hzero := Kernel.integral_sub_eq_zero_of_invariant κ hinv hint
  rw [integral_discrete_eq_tsum] at hzero
  have hdrift (i : ℕ) : (∫ j : ℕ, (j : ℝ) ∂κ i) - (i : ℝ) =
      (if i = 0 then d₀ else 0) + ((lam₁ : ℝ) - 1) := by
    cases i with
    | zero => rw [h0]; simp
    | succ m =>
      rw [hsucc m]; push_cast; ring
  simp_rw [hdrift, mul_add] at hzero
  have hs0 : Summable (fun i : ℕ ↦ π.real {i} * (if i = 0 then d₀ else 0)) :=
    summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp [show i ≠ 0 by simpa using hi]
  have hs1 := (summable_real_singleton π).mul_right ((lam₁ : ℝ) - 1)
  rw [hs0.tsum_add hs1, tsum_eq_single 0 (fun i hi ↦ by simp [hi]),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_mul_right, tsum_real_singleton_eq_one,
    one_mul] at hzero
  exact eq_div_of_mul_eq hd₀.ne' (by linarith)

private theorem stationary_one_from_zero_balance (κ : Kernel ℕ ℕ) [IsMarkovKernel κ]
    (π : Measure ℕ) [IsProbabilityMeasure π] (hinv : κ.Invariant π) (lam₁ : ℝ≥0)
    (hvan : ∀ i : ℕ, 2 ≤ i → (κ i).real {0} = 0) (hk1 : (κ 1).real {0} = Real.exp (-(lam₁ : ℝ))) :
    π.real {1} = π.real {0} * (1 - (κ 0).real {0}) * Real.exp (lam₁ : ℝ) := by
  have hinv0 := (Kernel.invariant_iff_singleton.mp hinv) 0
  have h0_out (i : ℕ) (hi : i ∉ ({0, 1} : Finset ℕ)) : π {i} * κ i {0} = 0 := by
    have hz := hvan i (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; omega)
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
    rw [hz.resolve_right (measure_ne_top _ _), mul_zero]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) h0_out, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    at hinv0
  have hreal : π.real {0} * (κ 0).real {0} + π.real {1} * (κ 1).real {0} = π.real {0} := by
    have hto := congrArg ENNReal.toReal hinv0
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hto
    simpa only [measureReal_def] using hto
  rw [hk1] at hreal
  have hmul : π.real {1} * Real.exp (-(lam₁ : ℝ)) = π.real {0} * (1 - (κ 0).real {0}) := by linarith
  calc
    π.real {1} = (π.real {1} * Real.exp (-(lam₁ : ℝ))) * Real.exp (lam₁ : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = π.real {0} * (1 - (κ 0).real {0}) * Real.exp (lam₁ : ℝ) := by rw [hmul]

/-- Exact idle-state stationary probability `\psi_0 = 1 - \lambda_1` for the standard `M/D/1`
departure-time chain `md1DepartureKernel lam₁`. -/
theorem md1StationaryDist_zero {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) :
    (md1StationaryDist lam₁).real {0} = 1 - (lam₁ : ℝ) := by
  simpa only [div_one] using stationary_zero_from_linear_drift (md1DepartureKernel lam₁)
    (md1StationaryDist lam₁) (md1StationaryDist_invariant hpos hlt) lam₁ 1
    (summable_mul_md1StationaryDist hpos hlt) zero_lt_one
    (by rw [md1DepartureKernel_integral_natCast]; simp)
    (fun m ↦ by rw [md1DepartureKernel_integral_natCast]; simp)

/-- Exact state-`1` stationary probability `\psi_1 = (1 - \lambda_1)(e^{\lambda_1} - 1)` for the
standard `M/D/1` departure-time chain `md1DepartureKernel lam₁`. -/
theorem md1StationaryDist_one {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1) :
    (md1StationaryDist lam₁).real {1} = (1 - (lam₁ : ℝ)) * (Real.exp (lam₁ : ℝ) - 1) := by
  have hk0 : (md1DepartureKernel lam₁ 0).real {0} = Real.exp (-(lam₁ : ℝ)) := by
    rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      poissonMeasure_real_singleton]; simp
  have hk1 : (md1DepartureKernel lam₁ 1).real {0} = Real.exp (-(lam₁ : ℝ)) := by
    rw [md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      poissonMeasure_real_singleton]; simp
  have h1 := stationary_one_from_zero_balance (md1DepartureKernel lam₁) (md1StationaryDist lam₁)
    (md1StationaryDist_invariant hpos hlt) lam₁
    (fun i hi ↦ by rw [md1DepartureKernel_apply_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]) hk1
  rw [h1, hk0, md1StationaryDist_zero hpos hlt, mul_assoc]
  congr 1; rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Exact idle-state stationary probability `\omega_0` for the partial-job `M/D/1` departure-time
chain `partialMD1DepartureKernel lam₁ g`. -/
theorem partialMD1StationaryDist_zero {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    (partialMD1StationaryDist lam₁ g).real {0} =
      (1 - (lam₁ : ℝ)) / (1 - (lam₁ : ℝ) + (lam₁ : ℝ) * ∫ u in (0 : ℝ)..1, u * g u) := by
  have hμg_nn : 0 ≤ ∫ u in (0 : ℝ)..1, u * g u := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ mul_nonneg hu.1.le (hg0 u hu))
  have hint_ug : IntegrableOn (fun u ↦ g u * (u * (lam₁ : ℝ))) (Set.Ioc 0 1) := by
    refine Integrable.mono' (hg_int.mul_const (lam₁ : ℝ))
      (hg_int.1.mul (continuous_id.mul continuous_const).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 u hu),
      abs_of_nonneg (mul_nonneg hu.1.le lam₁.coe_nonneg)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left lam₁.coe_nonneg hu.2) (hg0 u hu)
  have h0_int : (∫ j : ℕ, (j : ℝ) ∂partialMD1DepartureKernel lam₁ g 0) =
      (lam₁ : ℝ) * ∫ u in (0 : ℝ)..1, u * g u := by
    rw [partialMD1DepartureKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      integral_discrete_eq_tsum]
    have hsum := hasSum_integral_mul_poisson_weight lam₁ (fun k ↦ (k : ℝ))
      (fun u ↦ u * (lam₁ : ℝ)) hg0 hg_int (fun k ↦ Nat.cast_nonneg k) hint_ug fun u hu ↦ by
        have hr : ((u.toNNReal * lam₁ : ℝ≥0) : ℝ) = u * (lam₁ : ℝ) := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ hu.1.le]
        simpa only [hr] using hasSum_poisson_id (u.toNNReal * lam₁)
    simp_rw [partialMD1ZeroMeasure_real_singleton lam₁ hg0 hg_int hg1]
    rw [hsum.tsum_eq, show (fun u ↦ g u * (u * (lam₁ : ℝ))) = fun u ↦ (lam₁ : ℝ) * (u * g u) by
      ext u; ring, intervalIntegral.integral_const_mul]
  refine stationary_zero_from_linear_drift (partialMD1DepartureKernel lam₁ g)
    (partialMD1StationaryDist lam₁ g) (partialMD1StationaryDist_invariant hpos hlt hg0 hg_int hg1)
    lam₁ (1 - (lam₁ : ℝ) + (lam₁ : ℝ) * ∫ u in (0 : ℝ)..1, u * g u)
    (summable_mul_partialMD1StationaryDist hpos hlt hg0 hg_int hg1)
    (by linarith [mul_nonneg lam₁.coe_nonneg hμg_nn]) (by rw [h0_int]; ring) fun m ↦ by
      rw [partialMD1DepartureKernel_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        md1DepartureKernel_integral_natCast]; simp

/-- Exact state-`1` stationary probability `\omega_1` for the partial-job `M/D/1` departure-time
chain `partialMD1DepartureKernel lam₁ g`. -/
theorem partialMD1StationaryDist_one {lam₁ : ℝ≥0} (hpos : 0 < lam₁) (hlt : (lam₁ : ℝ) < 1)
    {g : ℝ → ℝ} (hg0 : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g u) (hg_int : IntegrableOn g (Set.Ioc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) :
    (partialMD1StationaryDist lam₁ g).real {1} =
      (partialMD1StationaryDist lam₁ g).real {0} *
        (1 - (partialMD1ZeroMeasure lam₁ g).real {0}) * Real.exp (lam₁ : ℝ) := by
  have hk0 : (partialMD1DepartureKernel lam₁ g 0).real {0} =
      (partialMD1ZeroMeasure lam₁ g).real {0} := by
    rw [partialMD1DepartureKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hk1 : (partialMD1DepartureKernel lam₁ g 1).real {0} = Real.exp (-(lam₁ : ℝ)) := by
    rw [partialMD1DepartureKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      md1DepartureKernel_apply_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      poissonMeasure_real_singleton]; simp
  rw [← hk0]
  exact stationary_one_from_zero_balance (partialMD1DepartureKernel lam₁ g)
    (partialMD1StationaryDist lam₁ g) (partialMD1StationaryDist_invariant hpos hlt hg0 hg_int hg1)
    lam₁ (fun i hi ↦ by
      rw [partialMD1DepartureKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        md1DepartureKernel_apply_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])
    hk1

/-! ### 3. Excursion Overshoot Density `g(u)` -/

/-- Probability density `g(u) = (lam₁ + lam₂) * exp(-κ * (1 - u))` on `[0, 1]` of the fractional
overshoot `⌈A⌉ - A` when an excursion crosses below the `1`-line, where
`κ = excursionRate 0 r 1`. -/
noncomputable def excursionOvershootDensity (lam₁ lam₂ : ℝ≥0) (u : ℝ) : ℝ :=
  ((lam₁ + lam₂ : ℝ≥0) : ℝ) *
    Real.exp (-excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 * (1 - u))

/-- Definitional unfolding of `excursionOvershootDensity`. -/
theorem excursionOvershootDensity_def (lam₁ lam₂ : ℝ≥0) (u : ℝ) :
    excursionOvershootDensity lam₁ lam₂ u =
      ((lam₁ + lam₂ : ℝ≥0) : ℝ) *
        Real.exp (-excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 * (1 - u)) := by rfl

/-- Nonnegativity of `excursionOvershootDensity` everywhere. -/
theorem excursionOvershootDensity_nonneg (lam₁ lam₂ : ℝ≥0) (u : ℝ) :
    0 ≤ excursionOvershootDensity lam₁ lam₂ u := by
  rw [excursionOvershootDensity_def]
  exact mul_nonneg (lam₁ + lam₂).coe_nonneg (Real.exp_pos _).le

/-- Integrability of `excursionOvershootDensity` on `(0, 1]`. -/
theorem integrableOn_excursionOvershootDensity (lam₁ lam₂ : ℝ≥0) :
    IntegrableOn (excursionOvershootDensity lam₁ lam₂) (Set.Ioc 0 1) := by
  have hcont : Continuous (excursionOvershootDensity lam₁ lam₂) := by
    rw [show excursionOvershootDensity lam₁ lam₂ = fun u ↦ ((lam₁ + lam₂ : ℝ≥0) : ℝ) *
      Real.exp (-excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 * (1 - u)) from
        funext (excursionOvershootDensity_def lam₁ lam₂)]
    fun_prop
  exact hcont.integrableOn_Ioc

/-- Exact exponential identity `exp(-κ) = ν / r` for Hodge's excursion root
`ν = excursionRoot 0 r 1` and rate `κ = excursionRate 0 r 1 = r - ν` whenever `1 < r`. -/
theorem exp_neg_excursionRate_unit {r : ℝ} (hr : 1 < r) :
    Real.exp (-excursionRate 0 r 1) = excursionRoot 0 r 1 / r := by
  have hspec := excursionRoot_spec (lam₁ := 0) (lam₂ := r) (β := 1) le_rfl zero_lt_one
    (by simpa using hr)
  simp only [zero_add, div_one] at hspec
  rw [show excursionRate 0 r 1 = r - excursionRoot 0 r 1 by rw [excursionRate_def]; ring, neg_sub]
  refine eq_div_of_mul_eq (zero_lt_one.trans hr).ne' ?_
  calc
    Real.exp (excursionRoot 0 r 1 - r) * r
      = (r * Real.exp (-r)) * Real.exp (excursionRoot 0 r 1) := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (excursionRoot 0 r 1 * Real.exp (-excursionRoot 0 r 1)) *
          Real.exp (excursionRoot 0 r 1) := by
          rw [← hspec]
    _ = excursionRoot 0 r 1 := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem hasDerivAt_neg_mul_one_sub (κ u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -κ * (1 - t)) κ u := by
  have h0 : HasDerivAt (fun t : ℝ ↦ -κ * (1 - t)) (-κ * (0 - 1)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul (-κ)
  convert h0 using 1
  ring

/-- Normalization `∫ u in 0..1, excursionOvershootDensity lam₁ lam₂ u = 1` whenever
`1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)`. -/
theorem integral_excursionOvershootDensity_eq_one {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ u in (0 : ℝ)..1, excursionOvershootDensity lam₁ lam₂ u = 1 := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ); set ν : ℝ := excursionRoot 0 r 1
  set κ : ℝ := excursionRate 0 r 1
  have hκ_pos : 0 < κ := excursionRate_pos le_rfl zero_lt_one (by simpa using hgt)
  have hr_pos : 0 < r := zero_lt_one.trans hgt
  have hκ_eq : κ = r - ν := by simp only [κ, ν, excursionRate_def, zero_add, one_mul]
  let F : ℝ → ℝ := fun u ↦ (r / κ) * Real.exp (-κ * (1 - u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (excursionOvershootDensity lam₁ lam₂ u) u := fun u _ ↦ by
    have h2 := (hasDerivAt_neg_mul_one_sub κ u).exp.const_mul (r / κ)
    refine h2.congr_deriv ?_
    rw [excursionOvershootDensity_def]
    change (r / κ) * (Real.exp (-κ * (1 - u)) * κ) = r * Real.exp (-κ * (1 - u))
    field_simp [hκ_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_excursionOvershootDensity lam₁ lam₂))]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, mul_one,
    exp_neg_excursionRate_unit hgt]
  change r / κ - r / κ * (ν / r) = 1
  field_simp [hκ_pos.ne', hr_pos.ne']; linarith

/-- Exact first moment `∫ u in 0..1, u * g(u) du = (lam₁ + lam₂ - 1) / κ` of the excursion
overshoot density whenever `1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)`. -/
theorem integral_mul_excursionOvershootDensity_eq {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∫ u in (0 : ℝ)..1, u * excursionOvershootDensity lam₁ lam₂ u =
      (((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1) / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ); set ν : ℝ := excursionRoot 0 r 1
  set κ : ℝ := excursionRate 0 r 1
  have hκ_pos : 0 < κ := excursionRate_pos le_rfl zero_lt_one (by simpa using hgt)
  have hr_pos : 0 < r := zero_lt_one.trans hgt
  have hκ_eq : κ = r - ν := by simp only [κ, ν, excursionRate_def, zero_add, one_mul]
  let F : ℝ → ℝ := fun u ↦ (r / κ ^ 2) * (κ * u - 1) * Real.exp (-κ * (1 - u))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (u * excursionOvershootDensity lam₁ lam₂ u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (r / κ ^ 2) * (κ * t - 1)) (r / κ) u := by
      have h0 := (((hasDerivAt_id' u).const_mul κ).sub_const 1).const_mul (r / κ ^ 2)
      refine h0.congr_deriv ?_
      field_simp [hκ_pos.ne']
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * (1 - t))) (Real.exp (-κ * (1 - u)) * κ) u :=
      (hasDerivAt_neg_mul_one_sub κ u).exp
    refine (h1.mul h2).congr_deriv ?_
    rw [excursionOvershootDensity_def]
    change r / κ * Real.exp (-κ * (1 - u)) +
        r / κ ^ 2 * (κ * u - 1) * (Real.exp (-κ * (1 - u)) * κ) =
      u * (r * Real.exp (-κ * (1 - u)))
    field_simp [hκ_pos.ne']; ring
  have hcont : Continuous (fun u : ℝ ↦ u * excursionOvershootDensity lam₁ lam₂ u) := by
    rw [show (fun u : ℝ ↦ u * excursionOvershootDensity lam₁ lam₂ u) =
      fun u ↦ u * (r * Real.exp (-κ * (1 - u))) from
        funext fun u ↦ by rw [excursionOvershootDensity_def]]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one, mul_one, mul_zero, zero_sub, sub_zero, mul_one,
    exp_neg_excursionRate_unit hgt]
  change r / κ ^ 2 * (κ - 1) - r / κ ^ 2 * (-1) * (ν / r) = (r - 1) / κ
  field_simp [hκ_pos.ne', hr_pos.ne']; nlinarith

end Papers.arxiv_2403_11443
