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
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_2403_11443.ExcursionDLP
public import Papers.arxiv_2403_11443.MarkovChainTransition
public import Papers.arxiv_2403_11443.QueueComparison
public import Papers.arxiv_2403_11443.QueueStationary
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.MarkovChain.Equilibrium

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Positive Recurrence of `(X^T_t)`, Lower Restricted Chain `(Z^T_τ)`, and `β`-Line Bounds

Positive recurrence and total-variation ergodicity of `relChainKernel`, finite stationary first
absolute moment `∑_{x ∈ ℤ} |x| π_x < ∞`, exact geometric set-excursion occupation measure and
identification of `(Z^T_τ)` with the partial-initial-job `M/D/1` departure-time chain `𝒬'`, and
uniform expected absolute final inventory and regret bounds on and one unit below the `β`-line
in Banerjee, Erera, and Toriello (`arXiv:2403.11443v2`, Sections 2.2–2.3 and Appendices A.2–A.3),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».isPositiveRecurrent_relChainKernel`,
  `Papers.«arxiv-2403.11443».existsUnique_relChainStationaryDist`,
  `Papers.«arxiv-2403.11443».relChainStationaryDist`,
  `Papers.«arxiv-2403.11443».relChainStationaryDist_invariant`,
  `Papers.«arxiv-2403.11443».relChainStationaryDist_pos`,
  `Papers.«arxiv-2403.11443».relChainStationaryDist_eq_inv_meanReturnTime`,
  `Papers.«arxiv-2403.11443».tendsto_tvDist_relChainKernel_pow`,
  `Papers.«arxiv-2403.11443».summable_abs_relChainStationaryDist`.
- `Papers.«arxiv-2403.11443».relChainKernel_excursionSetMeasure_Iic_zero_of_neg`,
  `Papers.«arxiv-2403.11443».relChainKernel_excursionSetMeasure_Iic_zero`,
  `Papers.«arxiv-2403.11443».relChainKernel_meanSetReturnTime_Iic_zero`,
  `Papers.«arxiv-2403.11443».relChainKernel_firstReturnMeasure_Iic_zero`,
  `Papers.«arxiv-2403.11443».lowerRestrictedKernel`,
  `Papers.«arxiv-2403.11443».lowerRestrictedKernel_eq_partialMD1DepartureKernel`.
- `Papers.«arxiv-2403.11443».expectedFinalAbsPos_int_le_stationary`,
  `Papers.«arxiv-2403.11443».expectedFinalAbsPos_on_line_le_stationary`,
  `Papers.«arxiv-2403.11443».iSup_expectedFinalAbsPos_on_line_le_stationary`,
  `Papers.«arxiv-2403.11443».exists_bound_on_line_rescaled`,
  `Papers.«arxiv-2403.11443».exists_bound_on_line`,
  `Papers.«arxiv-2403.11443».exists_bound_one_below_rescaled`,
  `Papers.«arxiv-2403.11443».exists_bound_one_below`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`):
  - Section 2.2 & Appendix `\ref{queue_appendix}` (`_main.tex` lines 280–318, 705–725).
  - Proposition `\ref{MC_bound}` & Appendix `\ref{proof:MC_bound}` (`_main.tex` lines 321–329,
    728–760), Corollary `\ref{on_opt}` (lines 333–338), Lemma `\ref{unif_k_bound}` (lines 344–353).
  - See `Papers/arxiv-2403.11443/Errata.lean` for the compiled-text discrepancy in `\eqref{309}` and
    `Papers/arxiv-2403.11443/QueueErrata.lean` for the pointwise claim `\omega_i \le \psi_i`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Private Poisson Moment and Mixed-Integral Helpers -/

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

private theorem measureReal_singleton_le_one {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (x : S) : ν.real {x} ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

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

/-! ### 2. Positive Recurrence, Stationary Distribution `\bm{\pi}`, and Ergodicity -/

private theorem summable_int_split {f : ℤ → ℝ} (hf0 : ∀ j, 0 ≤ f j)
    (h1 : Summable fun m : ℕ ↦ f ((m + 1 : ℕ) : ℤ))
    (h2 : Summable fun k : ℕ ↦ f (-(k : ℤ))) :
    Summable f ∧ (∑' j : ℤ, f j) =
      (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f (-(k : ℤ)) := by
  let g1 : ℤ → ℝ≥0∞ := fun j ↦ if 0 < j then ENNReal.ofReal (f j) else 0
  let g2 : ℤ → ℝ≥0∞ := fun j ↦ if j ≤ 0 then ENNReal.ofReal (f j) else 0
  have hfg (j : ℤ) : ENNReal.ofReal (f j) = g1 j + g2 j := by
    dsimp [g1, g2]; by_cases hj : 0 < j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hj)), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp hj) h), zero_add]
  have ht1 : (∑' j : ℤ, g1 j) = ENNReal.ofReal (∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) := by
    have hinj : Function.Injective (fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ)) :=
      fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj h)
    have hsupp : Function.support g1 ⊆ Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ)) := fun j hj ↦ by
      dsimp [g1] at hj
      have hj0 : 0 < j := by by_contra hle; exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hle)
      exact ⟨(j - 1).toNat, by simp; omega⟩
    rw [← hinj.tsum_eq hsupp, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf0 _) h1]
    exact tsum_congr fun m ↦ by dsimp [g1]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have ht2 : (∑' j : ℤ, g2 j) = ENNReal.ofReal (∑' k : ℕ, f (-(k : ℤ))) := by
    have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) :=
      fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp h)
    have hsupp : Function.support g2 ⊆ Set.range (fun k : ℕ ↦ -(k : ℤ)) := fun j hj ↦ by
      dsimp [g2] at hj
      have hj0 : j ≤ 0 := by by_contra hgt; exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hgt)
      exact ⟨(-j).toNat, by simp; omega⟩
    rw [← hinj.tsum_eq hsupp, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf0 _) h2]
    exact tsum_congr fun k ↦ by dsimp [g2]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have henn : (∑' j : ℤ, ENNReal.ofReal (f j)) =
      ENNReal.ofReal ((∑' m : ℕ, f ((m + 1 : ℕ) : ℤ)) + ∑' k : ℕ, f (-(k : ℤ))) := by
    simp_rw [hfg]
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ht1, ht2,
      ENNReal.ofReal_add (tsum_nonneg fun _ ↦ hf0 _) (tsum_nonneg fun _ ↦ hf0 _)]
  have hs : Summable f := (ENNReal.summable_toReal (henn ▸ ENNReal.ofReal_ne_top)).congr
    fun j ↦ ENNReal.toReal_ofReal (hf0 j)
  refine ⟨hs, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j ↦ hf0 j)
    (add_nonneg (tsum_nonneg fun _ ↦ hf0 _) (tsum_nonneg fun _ ↦ hf0 _))).mp ?_⟩
  rwa [ENNReal.ofReal_tsum_of_nonneg hf0 hs]

private theorem relChainKernel_quad_drift_nonneg {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (i : ℕ) :
    Summable (fun j : ℤ ↦ (relChainKernel lam₁ lam₂ (i : ℤ)).real {j} * (j : ℝ) ^ 2) ∧
      ∑' j : ℤ, (relChainKernel lam₁ lam₂ (i : ℤ)).real {j} * (j : ℝ) ^ 2 ≤
        ((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) * ((lam₁ + lam₂ : ℝ≥0) : ℝ) +
          ((lam₁ + lam₂ : ℝ≥0) : ℝ) + ((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ 2 +
          ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
  let r : ℝ≥0 := lam₁ + lam₂
  have hr_pos : 0 < (r : ℝ) := add_pos hlam₁ hlam₂
  have hpos_part : Summable (fun m : ℕ ↦
        (relChainKernel lam₁ lam₂ (i : ℤ)).real {((m + 1 : ℕ) : ℤ)} * ((m + 1 : ℕ) : ℝ) ^ 2) ∧
      (∑' m : ℕ, (relChainKernel lam₁ lam₂ (i : ℤ)).real {((m + 1 : ℕ) : ℤ)} *
          ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        ((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) * (r : ℝ) + (r : ℝ) + (r : ℝ) ^ 2 := by
    have hfin : Summable (fun m : ℕ ↦
        (relChainKernel lam₁ lam₂ (i : ℤ)).real {((m + 1 : ℕ) : ℤ)} * ((m + 1 : ℕ) : ℝ) ^ 2) :=
      summable_of_ne_finset_zero (s := Finset.range (i + 1)) fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂ (by omega), zero_mul]
    refine ⟨hfin, ?_⟩
    rw [tsum_eq_sum (s := Finset.range (i + 1)) fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂ (by omega), zero_mul]]
    have hsum_poly : HasSum (fun k : ℕ ↦
        (poissonMeasure r).real {k} * (((i : ℝ) + 1) - (k : ℝ)) ^ 2)
        (((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) * (r : ℝ) + (r : ℝ) + (r : ℝ) ^ 2) := by
      have hcomb := (((hasSum_poisson_one r).mul_left (((i : ℝ) + 1) ^ 2)).sub
        ((hasSum_poisson_id r).mul_left (2 * ((i : ℝ) + 1)))).add (hasSum_poisson_sq r)
      have hfun : (fun k : ℕ ↦ (poissonMeasure r).real {k} * (((i : ℝ) + 1) - (k : ℝ)) ^ 2) =
          fun k ↦ ((i : ℝ) + 1) ^ 2 * (poissonMeasure r).real {k} -
            2 * ((i : ℝ) + 1) * ((poissonMeasure r).real {k} * (k : ℝ)) +
            (poissonMeasure r).real {k} * (k : ℝ) ^ 2 := by ext k; ring
      rw [hfun]; simpa only [mul_one, add_assoc] using hcomb
    have hrew : (∑ m ∈ Finset.range (i + 1),
          (relChainKernel lam₁ lam₂ (i : ℤ)).real {((m + 1 : ℕ) : ℤ)} * ((m + 1 : ℕ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.range (i + 1),
          (poissonMeasure r).real {k} * (((i : ℝ) + 1) - (k : ℝ)) ^ 2 := by
      refine Finset.sum_bij (fun m _ ↦ i - m)
        (fun m hm ↦ by rw [Finset.mem_range] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_range] at hm₁ hm₂; omega)
        (fun k hk ↦ ⟨i - k, by rw [Finset.mem_range] at hk ⊢; omega,
          by rw [Finset.mem_range] at hk; omega⟩)
        (fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      rw [relChainKernel_apply_singleton_nonneg_pos lam₁ lam₂ (Int.natCast_nonneg i) (by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        show ((i : ℤ) - ((m + 1 : ℕ) : ℤ) + 1).toNat = i - m by omega,
        show ((m + 1 : ℕ) : ℝ) = ((i : ℝ) + 1) - ((i - m : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : m ≤ i)]; push_cast; ring]
    rw [hrew, ← hsum_poly.tsum_eq]
    exact hsum_poly.summable.sum_le_tsum (Finset.range (i + 1)) fun _ _ ↦
      mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hneg_part : Summable (fun k : ℕ ↦
        (relChainKernel lam₁ lam₂ (i : ℤ)).real {-(k : ℤ)} * (k : ℝ) ^ 2) ∧
      (∑' k : ℕ, (relChainKernel lam₁ lam₂ (i : ℤ)).real {-(k : ℤ)} * (k : ℝ) ^ 2) ≤
        (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2 := by
    let h : ℝ → ℝ := fun u ↦ gammaPDFReal ((i : ℝ) + 1) (r : ℝ) u
    have hh_nn (u : ℝ) : 0 ≤ h u := gammaPDFReal_nonneg (by positivity) hr_pos u
    have hh_full : Integrable h := integrable_gammaPDFReal (by positivity) hr_pos
    have hh_le1 : ∫ u in (0 : ℝ)..1, h u ≤ 1 := by
      have : IsProbabilityMeasure (gammaMeasure ((i : ℝ) + 1) (r : ℝ)) :=
        isProbabilityMeasure_gammaMeasure (by positivity) hr_pos
      have htot : ∫ u, h u = 1 := by
        have h1 := integral_gammaMeasure_eq (a := (i : ℝ) + 1) (r := (r : ℝ)) (by positivity)
          hr_pos (fun _ ↦ (1 : ℝ))
        simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
        exact h1.symm
      rw [intervalIntegral.integral_of_le zero_le_one, ← htot]
      exact setIntegral_le_integral hh_full (ae_of_all _ hh_nn)
    have hcomp_eq (k : ℕ) : (relChainKernel lam₁ lam₂ (i : ℤ)).real {-(k : ℤ)} =
        ∫ v in (0 : ℝ)..1, h (1 - v) * (poissonMeasure (v.toNNReal * lam₁)).real {k} := by
      rw [relChainKernel_apply_singleton_nonneg_nonpos hlam₁ hlam₂ (Int.natCast_nonneg i)
          (by omega),
        show ((i : ℤ).toNat : ℝ) + 1 = (i : ℝ) + 1 by simp, show (-(-(k : ℤ))).toNat = k by simp]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := fun v ↦ h (1 - v) * (poissonMeasure (v.toNNReal * lam₁)).real {k})
        (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
      change ∫ u in (0 : ℝ)..1, h u * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {k} = _
      exact hsub
    have hh'_int : IntegrableOn (fun v ↦ h (1 - v)) (Set.Ioc 0 1) :=
      (hh_full.comp_sub_left 1).integrableOn
    have hsum := hasSum_integral_mul_poisson_sq lam₁ (fun v _ ↦ hh_nn (1 - v)) hh'_int
    simp_rw [hcomp_eq]
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    have hle := integral_mul_poly_le lam₁ (fun v _ ↦ hh_nn (1 - v)) hh'_int
    have hsub : (∫ v in (0 : ℝ)..1, h (1 - v)) = ∫ u in (0 : ℝ)..1, h u := by
      have hs := intervalIntegral.integral_comp_sub_left (f := h) (a := (0 : ℝ)) (b := 1) 1
      simpa only [sub_zero, sub_self] using hs
    rw [hsub] at hle
    exact hle.trans (mul_le_of_le_one_left (by positivity) hh_le1)
  have hneg_eq : (fun k : ℕ ↦
      (relChainKernel lam₁ lam₂ (i : ℤ)).real {-(k : ℤ)} * ((-(k : ℤ) : ℤ) : ℝ) ^ 2) =
      fun k : ℕ ↦ (relChainKernel lam₁ lam₂ (i : ℤ)).real {-(k : ℤ)} * (k : ℝ) ^ 2 := by
    ext k; simp
  obtain ⟨hsZ, htsZ⟩ := summable_int_split
    (f := fun j : ℤ ↦ (relChainKernel lam₁ lam₂ (i : ℤ)).real {j} * (j : ℝ) ^ 2)
    (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    hpos_part.1 (hneg_eq.symm ▸ hneg_part.1)
  refine ⟨hsZ, ?_⟩
  rw [htsZ, hneg_eq]
  exact add_le_add hpos_part.2 hneg_part.2

private theorem relChainKernel_quad_drift_neg (lam₁ lam₂ : ℝ≥0) (k : ℕ) :
    Summable (fun j : ℤ ↦ (relChainKernel lam₁ lam₂ (-((k + 1 : ℕ) : ℤ))).real {j} * (j : ℝ) ^ 2) ∧
      ∑' j : ℤ, (relChainKernel lam₁ lam₂ (-((k + 1 : ℕ) : ℤ))).real {j} * (j : ℝ) ^ 2 =
        (k : ℝ) ^ 2 + 2 * (k : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2 := by
  let x : ℤ := -((k + 1 : ℕ) : ℤ)
  have hmap : relChainKernel lam₁ lam₂ x =
      (poissonMeasure lam₁).map (fun m : ℕ ↦ x + 1 - (m : ℤ)) := by
    let ν := (poissonMeasure lam₁).map (fun m : ℕ ↦ x + 1 - (m : ℤ))
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    refine Measure.ext_of_singleton fun j ↦ ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top ν _)).mp ?_
    change (relChainKernel lam₁ lam₂ x).real {j} = ν.real {j}
    rw [relChainKernel_apply_singleton_of_neg lam₁ lam₂ (by omega) j,
      show ν.real {j} = (ν {j}).toReal from rfl]
    dsimp only [ν]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton j)]
    by_cases hle : j ≤ x + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← measureReal_def]
      congr 1; ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
        show (fun m : ℕ ↦ x + 1 - (m : ℤ)) ⁻¹' {j} = ∅ by
          ext m; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]; omega, measure_empty, ENNReal.toReal_zero]
  have hsum : HasSum (fun m : ℕ ↦ (poissonMeasure lam₁).real {m} * ((x + 1 - (m : ℤ) : ℤ) : ℝ) ^ 2)
      ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by
    have hcomb := (((hasSum_poisson_one lam₁).mul_left ((k : ℝ) ^ 2)).add
      ((hasSum_poisson_id lam₁).mul_left (2 * (k : ℝ)))).add (hasSum_poisson_sq lam₁)
    have hfun : (fun m : ℕ ↦ (poissonMeasure lam₁).real {m} * ((x + 1 - (m : ℤ) : ℤ) : ℝ) ^ 2) =
        fun m ↦ (k : ℝ) ^ 2 * (poissonMeasure lam₁).real {m} +
          2 * (k : ℝ) * ((poissonMeasure lam₁).real {m} * (m : ℝ)) +
          (poissonMeasure lam₁).real {m} * (m : ℝ) ^ 2 := by
      ext m
      rw [show ((x + 1 - (m : ℤ) : ℤ) : ℝ) = -((k : ℝ) + (m : ℝ)) by dsimp [x]; push_cast; ring]
      ring
    rw [hfun]; simpa only [mul_one, add_assoc] using hcomb
  rw [hmap]
  exact summable_and_tsum_map_poisson lam₁ (fun m : ℕ ↦ x + 1 - (m : ℤ))
    (V := fun j : ℤ ↦ (j : ℝ) ^ 2) (fun _ ↦ sq_nonneg _) hsum

private theorem relChainKernel_quad_drift {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    let δ : ℝ := min (2 * (1 - (lam₁ : ℝ))) (2 * (((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1))
    let C : ℝ := 1 + ((lam₁ + lam₂ : ℝ≥0) : ℝ) + ((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ 2 +
      ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)
    0 < δ ∧ 0 ≤ C ∧ ∀ x : ℤ,
      Summable (fun j : ℤ ↦ (relChainKernel lam₁ lam₂ x).real {j} * (j : ℝ) ^ 2) ∧
        δ * |(x : ℝ)| + ∑' j : ℤ, (relChainKernel lam₁ lam₂ x).real {j} * (j : ℝ) ^ 2 ≤
          (x : ℝ) ^ 2 + C := by
  intro δ C
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ)
  have hr0 : 0 ≤ r := (lam₁ + lam₂).coe_nonneg
  refine ⟨lt_min (by linarith) (by linarith), by dsimp [C]; positivity, fun x ↦ ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    obtain ⟨hs, hle⟩ := relChainKernel_quad_drift_nonneg hlam₁ hlam₂ i
    refine ⟨hs, ?_⟩
    rw [show |((i : ℤ) : ℝ)| = (i : ℝ) by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg i)],
      show ((i : ℤ) : ℝ) ^ 2 = (i : ℝ) ^ 2 by rw [Int.cast_natCast]]
    have hδ_le : δ ≤ 2 * (r - 1) := min_le_right _ _
    have hmul : δ * (i : ℝ) ≤ 2 * (r - 1) * (i : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg i)
    have halg : 2 * (r - 1) * (i : ℝ) +
        (((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) * r + r + r ^ 2 + ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)) =
        (i : ℝ) ^ 2 + (1 - r + r ^ 2 + ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)) := by ring
    calc
      δ * (i : ℝ) + ∑' j : ℤ, (relChainKernel lam₁ lam₂ (i : ℤ)).real {j} * (j : ℝ) ^ 2
        ≤ 2 * (r - 1) * (i : ℝ) + (((i : ℝ) + 1) ^ 2 - 2 * ((i : ℝ) + 1) * r + r + r ^ 2 +
            ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)) := add_le_add hmul hle
      _ = (i : ℝ) ^ 2 + (1 - r + r ^ 2 + ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)) := halg
      _ ≤ (i : ℝ) ^ 2 + C := by dsimp only [C]; change _ ≤ _ + (1 + r + r ^ 2 + _); linarith
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, x = -((k + 1 : ℕ) : ℤ) := ⟨(-x - 1).toNat, by omega⟩
    subst hk
    obtain ⟨hs, heq⟩ := relChainKernel_quad_drift_neg lam₁ lam₂ k
    refine ⟨hs, ?_⟩
    rw [heq, show |((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)| = (k : ℝ) + 1 by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)],
      show ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 by push_cast; ring]
    have hδ_le : δ ≤ 2 * (1 - (lam₁ : ℝ)) := min_le_left _ _
    have hmul : δ * ((k : ℝ) + 1) ≤ 2 * (1 - (lam₁ : ℝ)) * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hδ_le (by positivity)
    have hlam0 : (0 : ℝ) ≤ (lam₁ : ℝ) := lam₁.coe_nonneg
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have halg : 2 * (1 - (lam₁ : ℝ)) * ((k : ℝ) + 1) +
        ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) =
        ((k : ℝ) + 1) ^ 2 + (1 - (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := by ring
    calc
      δ * ((k : ℝ) + 1) +
          ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)
        ≤ 2 * (1 - (lam₁ : ℝ)) * ((k : ℝ) + 1) +
            ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (lam₁ : ℝ) + (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) :=
          add_le_add hmul le_rfl
      _ = ((k : ℝ) + 1) ^ 2 + (1 - (lam₁ : ℝ) + (lam₁ : ℝ) ^ 2) := halg
      _ ≤ ((k : ℝ) + 1) ^ 2 + C := by dsimp only [C]; change _ ≤ _ + (1 + r + r ^ 2 + _); linarith

/-- Positive recurrence of `relChainKernel lam₁ lam₂` at every integer state `x : ℤ` whenever
`0 < lam₁ < 1 < lam₁ + lam₂` and `0 < lam₂`. -/
theorem isPositiveRecurrent_relChainKernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (x : ℤ) :
    (relChainKernel lam₁ lam₂).IsPositiveRecurrent x := by
  have := isIrreducible_relChainKernel hlam₁ hlam₂
  obtain ⟨hδ, _, hdrift⟩ := relChainKernel_quad_drift hlam₁ hlam₂ hlt₁ hgt
  set δ : ℝ := min (2 * (1 - (lam₁ : ℝ))) (2 * (((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1))
  set C : ℝ := 1 + ((lam₁ + lam₂ : ℝ≥0) : ℝ) + ((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ 2 +
    ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)
  let M : ℕ := ⌈(C + 1) / δ⌉₊
  let A : Set ℤ := Set.Icc (-(M : ℤ)) (M : ℤ)
  refine Kernel.isPositiveRecurrent_of_foster_real (relChainKernel lam₁ lam₂) A
    (Set.finite_Icc _ _) ⟨0, by simp [A]⟩ 1 zero_lt_one (fun z : ℤ ↦ (z : ℝ) ^ 2)
    (fun _ ↦ sq_nonneg _) (fun z hz ↦ ?_) (fun z _ ↦ (hdrift z).1) x
  obtain ⟨hs, hle⟩ := hdrift z
  refine ⟨hs, ?_⟩
  have hgt_M : (M : ℝ) < |(z : ℝ)| := by
    have hnot : ¬(-(M : ℤ) ≤ z ∧ z ≤ (M : ℤ)) := by simpa [A] using hz
    have hlt_abs : (M : ℤ) < |z| := lt_abs.mpr (by omega)
    exact_mod_cast hlt_abs
  have hmul : C + 1 ≤ δ * (M : ℝ) := (div_le_iff₀' hδ).mp (Nat.le_ceil _)
  have h2 : δ * (M : ℝ) ≤ δ * |(z : ℝ)| := mul_le_mul_of_nonneg_left hgt_M.le hδ.le
  linarith

/-- Existence and uniqueness of the stationary probability distribution `\bm{\pi}` of
`relChainKernel lam₁ lam₂` whenever `0 < lam₁ < 1 < lam₁ + lam₂` and `0 < lam₂`. -/
theorem existsUnique_relChainStationaryDist {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃! π : Measure ℤ, IsProbabilityMeasure π ∧ (relChainKernel lam₁ lam₂).Invariant π := by
  have := isIrreducible_relChainKernel hlam₁ hlam₂
  have h0 := isPositiveRecurrent_relChainKernel hlam₁ hlam₂ hlt₁ hgt 0
  exact ⟨(relChainKernel lam₁ lam₂).excursionProbMeasure 0,
    ⟨h0.isProbabilityMeasure_excursionProbMeasure, h0.invariant_excursionProbMeasure⟩,
    fun _ ⟨hprob, hinv⟩ ↦ hinv.eq_excursionProbMeasure 0⟩

/-- Unique stationary probability distribution `\bm{\pi}` of `relChainKernel lam₁ lam₂` on `ℤ`
(defaulting to `Measure.dirac 0` outside the stability regime). -/
noncomputable def relChainStationaryDist (lam₁ lam₂ : ℝ≥0) : Measure ℤ :=
  if h : 0 < lam₁ ∧ 0 < lam₂ ∧ (lam₁ : ℝ) < 1 ∧ 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ) then
    (existsUnique_relChainStationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else Measure.dirac 0

/-- Definitional unfolding of `relChainStationaryDist`. -/
theorem relChainStationaryDist_def (lam₁ lam₂ : ℝ≥0) :
    relChainStationaryDist lam₁ lam₂ =
      if h : 0 < lam₁ ∧ 0 < lam₂ ∧ (lam₁ : ℝ) < 1 ∧ 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ) then
        (existsUnique_relChainStationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
      else Measure.dirac 0 := by rfl

/-- `relChainStationaryDist lam₁ lam₂` is always a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureRelChainStationaryDist (lam₁ lam₂ : ℝ≥0) :
    IsProbabilityMeasure (relChainStationaryDist lam₁ lam₂) := by
  rw [relChainStationaryDist_def]
  split_ifs with h
  · exact (existsUnique_relChainStationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose_spec.1
  · exact Measure.dirac.isProbabilityMeasure

/-- Invariance of `relChainStationaryDist lam₁ lam₂` under `relChainKernel lam₁ lam₂`. -/
theorem relChainStationaryDist_invariant {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (relChainKernel lam₁ lam₂).Invariant (relChainStationaryDist lam₁ lam₂) := by
  rw [relChainStationaryDist_def]
  split_ifs with h
  · exact (existsUnique_relChainStationaryDist h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose_spec.2
  · exact absurd ⟨hlam₁, hlam₂, hlt₁, hgt⟩ h

/-- Strict positivity `\pi_x > 0` for every state `x : ℤ`. -/
theorem relChainStationaryDist_pos {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (x : ℤ) :
    0 < (relChainStationaryDist lam₁ lam₂).real {x} := by
  have := isIrreducible_relChainKernel hlam₁ hlam₂
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨(relChainStationaryDist_invariant hlam₁ hlam₂ hlt₁
    hgt).apply_singleton_pos_of_isIrreducible x, measure_lt_top _ _⟩

/-- Exact reciprocal return-time identity `\pi_x = (\mathbb{E}[S_x])^{-1}` for every `x : ℤ`. -/
theorem relChainStationaryDist_eq_inv_meanReturnTime {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (x : ℤ) :
    relChainStationaryDist lam₁ lam₂ {x} = ((relChainKernel lam₁ lam₂).meanReturnTime x)⁻¹ := by
  have := isIrreducible_relChainKernel hlam₁ hlam₂
  exact (relChainStationaryDist_invariant hlam₁ hlam₂ hlt₁
    hgt).apply_singleton_eq_inv_meanReturnTime x

/-- Total-variation ergodicity of `relChainKernel lam₁ lam₂`: the `n`-step distribution from any
state `x : ℤ` converges to `relChainStationaryDist lam₁ lam₂` in total variation. -/
theorem tendsto_tvDist_relChainKernel_pow {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (x : ℤ) :
    Tendsto (fun n : ℕ ↦
        tvDist ((relChainKernel lam₁ lam₂ ^ n) x) (relChainStationaryDist lam₁ lam₂))
      atTop (𝓝 0) := by
  have := isIrreducible_relChainKernel hlam₁ hlam₂
  have htv := (relChainStationaryDist_invariant hlam₁ hlam₂ hlt₁ hgt).tendsto_tvDist_pow_comp
    (isAperiodic_relChainKernel hlam₁ hlam₂) (Measure.dirac x)
  have hcomp (n : ℕ) : ((relChainKernel lam₁ lam₂ ^ n : Kernel ℤ ℤ) ∘ₘ Measure.dirac x) =
      (relChainKernel lam₁ lam₂ ^ n) x :=
    Measure.dirac_bind (relChainKernel lam₁ lam₂ ^ n).measurable x
  simpa only [hcomp] using htv

/-- Finite stationary first absolute moment `∑_{x ∈ ℤ} |x| π_x < ∞`. -/
theorem summable_abs_relChainStationaryDist {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    Summable (fun x : ℤ ↦ (relChainStationaryDist lam₁ lam₂).real {x} * |(x : ℝ)|) := by
  obtain ⟨hδ, hC, hdrift⟩ := relChainKernel_quad_drift hlam₁ hlam₂ hlt₁ hgt
  set δ : ℝ := min (2 * (1 - (lam₁ : ℝ))) (2 * (((lam₁ + lam₂ : ℝ≥0) : ℝ) - 1))
  set C : ℝ := 1 + ((lam₁ + lam₂ : ℝ≥0) : ℝ) + ((lam₁ + lam₂ : ℝ≥0) : ℝ) ^ 2 +
    ((lam₁ : ℝ) + (lam₁ : ℝ) ^ 2)
  have hres := Kernel.tsum_mul_le_of_foster_invariant (relChainKernel lam₁ lam₂)
    (relChainStationaryDist_invariant hlam₁ hlam₂ hlt₁ hgt)
    (f := fun x : ℤ ↦ δ * |(x : ℝ)|) (c := fun _ : ℤ ↦ C) (V := fun x : ℤ ↦ (x : ℝ) ^ 2)
    (fun x ↦ mul_nonneg hδ.le (abs_nonneg _)) (fun _ ↦ hC) (fun _ ↦ sq_nonneg _)
    (fun x ↦ (hdrift x).1) (fun x ↦ (hdrift x).2)
    ((summable_real_singleton (relChainStationaryDist lam₁ lam₂)).mul_right C)
  exact (hres.1.mul_right δ⁻¹).congr fun x ↦ by field_simp [hδ.ne']

/-! ### 5. Exact Geometric Set Excursion Occupation Measure & Lower Restricted Chain `(Z^T_τ)` -/

private theorem ae_hittingAfter_Iic_zero_ne_top {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : ℤ)) (relChainKernel lam₁ lam₂),
      hittingAfter (fun k ω ↦ ω k) (Set.Iic (0 : ℤ)) 1 ω ≠ ⊤ := by
  have hpos := isPositiveRecurrent_relChainKernel hlam₁ hlam₂ hlt₁ hgt 0
  have hle : (relChainKernel lam₁ lam₂).meanSetReturnTime (Set.Iic (0 : ℤ)) 0 ≤
      (relChainKernel lam₁ lam₂).meanReturnTime 0 := by
    rw [Kernel.meanSetReturnTime_def, Kernel.meanReturnTime_def]
    exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (hittingAfter_anti (fun k ω ↦ ω k) 1
      (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)) ω)
  exact Kernel.ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top (relChainKernel lam₁ lam₂)
    measurableSet_Iic (ne_top_of_le_ne_top hpos.meanReturnTime_ne_top hle)

/-- The set excursion occupation measure of `relChainKernel` from `0` before returning to `(-∞, 0]`
assigns zero mass to every strictly negative integer. -/
theorem relChainKernel_excursionSetMeasure_Iic_zero_of_neg (lam₁ lam₂ : ℝ≥0)
    {x : ℤ} (hx : x < 0) :
    (relChainKernel lam₁ lam₂).excursionSetMeasure (Set.Iic (0 : ℤ)) 0 {x} = 0 := by
  rw [Kernel.excursionSetMeasure_apply _ _ _ (measurableSet_singleton x)]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  cases n with
  | zero =>
    have hle : markovChainLaw (Measure.dirac (0 : ℤ)) (relChainKernel lam₁ lam₂)
        {ω | ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) (Set.Iic 0) 1 ω ∧
          ω 0 ∈ ({x} : Set ℤ)} ≤
        markovChainLaw (Measure.dirac (0 : ℤ)) (relChainKernel lam₁ lam₂)
          ((fun ω : ℕ → ℤ ↦ ω 0) ⁻¹' {x}) := measure_mono fun _ hω ↦ hω.2
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
      markovChainLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simp [hx.ne'])] at hle
    exact le_antisymm hle bot_le
  | succ m =>
    have hempty : {ω : ℕ → ℤ | ((m + 1 : ℕ) : WithTop ℕ) <
        hittingAfter (fun k ω ↦ ω k) (Set.Iic 0) 1 ω ∧ ω (m + 1) ∈ ({x} : Set ℤ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨hlt, hmem⟩ ↦
        notMem_of_lt_hittingAfter hlt (Nat.succ_pos m)
          (Set.mem_Iic.mpr ((Set.mem_singleton_iff.mp hmem).symm ▸ hx.le))
    rw [hempty, measure_empty]

private theorem geom_balance_relChainKernel {lam₁ lam₂ : ℝ≥0}
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun i : ℕ ↦
        (excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 / ((lam₁ + lam₂ : ℝ≥0) : ℝ)) ^ i *
          (relChainKernel lam₁ lam₂ (i : ℤ)).real {(m : ℤ)})
      ((excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 / ((lam₁ + lam₂ : ℝ≥0) : ℝ)) ^ m) := by
  set r : ℝ≥0 := lam₁ + lam₂; set ν : ℝ := excursionRoot 0 (r : ℝ) 1; set q : ℝ := ν / (r : ℝ)
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans hgt
  have hq_exp : Real.exp ((q - 1) * (r : ℝ)) = q := by
    have hmul : (q - 1) * (r : ℝ) = -excursionRate 0 (r : ℝ) 1 := by
      rw [excursionRate_def]; dsimp [q]; field_simp [hr_pos.ne']; ring
    rw [hmul, exp_neg_excursionRate_unit hgt]
  have hsum_shifted : HasSum (fun k : ℕ ↦
      q ^ (k + (m - 1)) * (relChainKernel lam₁ lam₂ (((k + (m - 1) : ℕ) : ℤ))).real {(m : ℤ)})
      (q ^ m) := by
    rw [show q ^ m = q ^ (m - 1) * Real.exp ((q - 1) * (r : ℝ)) by
      rw [hq_exp, ← pow_succ, Nat.sub_add_cancel hm]]
    refine ((hasSum_pow_poissonMeasure r q).mul_left (q ^ (m - 1))).congr_fun fun k ↦ ?_
    rw [relChainKernel_apply_singleton_nonneg_pos lam₁ lam₂ (Int.natCast_nonneg _) (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      show (((k + (m - 1) : ℕ) : ℤ) - (m : ℤ) + 1).toNat = k by omega,
      poissonMeasure_real_singleton, pow_add]; ring
  have hvanish : ∑ i ∈ Finset.range (m - 1),
      q ^ i * (relChainKernel lam₁ lam₂ (i : ℤ)).real {(m : ℤ)} = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂ (by omega), mul_zero]
  exact (hasSum_nat_add_iff' (m - 1)).mp (by rwa [hvanish, sub_zero])

private theorem tsum_int_of_neg_zero {f : ℤ → ℝ≥0∞} (hf : ∀ z : ℤ, z < 0 → f z = 0) :
    (∑' z : ℤ, f z) = ∑' n : ℕ, f (n : ℤ) := by
  have hsupp : Function.support f ⊆ Set.range (Nat.cast : ℕ → ℤ) := fun z hz ↦ by
    by_contra hnot
    exact hz (hf z (by by_contra! hge; exact hnot ⟨z.toNat, Int.toNat_of_nonneg hge⟩))
  rw [← tsum_subtype_eq_of_support_subset hsupp,
    ← (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective).tsum_eq]
  rfl

private theorem pos_relChainKernel_nat_zero {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (n : ℕ) :
    0 < (relChainKernel lam₁ lam₂ ((n + 1 : ℕ) : ℤ)).real {(0 : ℤ)} := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ)
  have hr_pos : 0 < r := add_pos hlam₁ hlam₂
  rw [relChainKernel_apply_singleton_nonneg_nonpos hlam₁ hlam₂ (by positivity) le_rfl]
  let g : ℝ → ℝ := fun u ↦ (r ^ (n + 2) / ((n + 1)! : ℝ) * u ^ (n + 1) * Real.exp (-(r * u))) *
    Real.exp (-((1 - u) * (lam₁ : ℝ)))
  have hcongr : EqOn (fun u ↦ gammaPDFReal ((((n + 1 : ℕ) : ℤ).toNat : ℝ) + 1) r u *
      (poissonMeasure ((1 - u).toNNReal * lam₁)).real {(-0 : ℤ).toNat}) g (Set.uIcc 0 1) := by
    intro u hu; dsimp only [g]
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : gammaPDFReal ((((n + 1 : ℕ) : ℤ).toNat : ℝ) + 1) r u =
        r ^ (n + 2) / ((n + 1)! : ℝ) * u ^ (n + 1) * Real.exp (-(r * u)) := by
      have hcast : ((((n + 1 : ℕ) : ℤ).toNat : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by
        rw [Int.toNat_natCast]; push_cast; ring
      rw [hcast, gammaPDFReal_nat_eq (k := n + 2) (by omega) hu.1]; simp
    have h2 : (poissonMeasure ((1 - u).toNNReal * lam₁)).real {(-0 : ℤ).toNat} =
        Real.exp (-((1 - u) * (lam₁ : ℝ))) := by
      simp [poissonMeasure_real_singleton, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
    rw [h1, h2]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun u hu ↦ by have hu0 : 0 ≤ u := hu.1.le; dsimp [g]; positivity)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [g]; norm_num; positivity⟩

/-- Exact geometric set excursion occupation measure of `relChainKernel` on `ℕ`:
`excursionSetMeasure (Set.Iic 0) 0 {i} = (ν / (lam₁ + lam₂)) ^ i` for every `i : ℕ`. -/
theorem relChainKernel_excursionSetMeasure_Iic_zero {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (i : ℕ) :
    (relChainKernel lam₁ lam₂).excursionSetMeasure (Set.Iic (0 : ℤ)) 0 {(i : ℤ)} =
      ENNReal.ofReal
        ((excursionRoot 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1 / ((lam₁ + lam₂ : ℝ≥0) : ℝ)) ^ i) := by
  set κ := relChainKernel lam₁ lam₂; set A : Set ℤ := Set.Iic (0 : ℤ)
  set μ : Measure ℤ := κ.excursionSetMeasure A 0; set r : ℝ≥0 := lam₁ + lam₂
  set ν : ℝ := excursionRoot 0 (r : ℝ) 1; set q : ℝ := ν / (r : ℝ)
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans hgt
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    excursionRoot_mem_Ioo le_rfl zero_lt_one (by simpa using hgt)
  have hq_nn : 0 ≤ q := div_nonneg hν_mem.1.le hr_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hr_pos).mpr (hν_mem.2.trans hgt)
  have hret_ae := ae_hittingAfter_Iic_zero_ne_top hlam₁ hlam₂ hlt₁ hgt
  have hpos := isPositiveRecurrent_relChainKernel hlam₁ hlam₂ hlt₁ hgt 0
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Kernel.excursionSetMeasure_univ κ measurableSet_Iic 0]
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hpos.meanReturnTime_ne_top)
    rw [Kernel.meanSetReturnTime_def, Kernel.meanReturnTime_def]
    exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (hittingAfter_anti (fun k ω ↦ ω k) 1
      (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl)) ω)⟩
  let u : ℕ → ℝ := fun n ↦ (μ {(n : ℤ)}).toReal
  let w : ℕ → ℝ := fun n ↦ q ^ n
  have hu0 : u 0 = 1 := by
    have hA1 : μ A = 1 :=
      Kernel.excursionSetMeasure_apply_self κ measurableSet_Iic (Set.mem_Iic.mpr le_rfl)
    have hsub : A = {(0 : ℤ)} ∪ Set.Iio (0 : ℤ) := by
      ext z; simp only [A, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio]; omega
    have hneg0 : μ (Set.Iio (0 : ℤ)) = 0 := by
      rw [← Measure.tsum_indicator_apply_singleton μ (Set.Iio 0) measurableSet_Iio]
      exact tsum_eq_zero_iff.mpr fun z ↦ by
        by_cases hz : z ∈ Set.Iio (0 : ℤ)
        · rw [Set.indicator_of_mem hz]
          exact relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ hz
        · exact Set.indicator_of_notMem hz _
    rw [hsub, measure_union (by simp) measurableSet_Iio, hneg0, add_zero] at hA1
    simp [u, hA1]
  have hu_summ : Summable u := ENNReal.summable_toReal <| by
    have htot : (∑' n : ℕ, μ {(n : ℤ)}) = μ Set.univ := by
      rw [← Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ]
      simp only [Set.indicator_univ]
      exact (tsum_int_of_neg_zero
        (fun z hz ↦ relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ hz)).symm
    exact htot ▸ measure_ne_top μ Set.univ
  have hw_summ : Summable w := summable_geometric_of_lt_one hq_nn hq_lt1
  have hu_bal : ∀ m : ℕ, 1 ≤ m → u m = ∑' n : ℕ, u n * (κ (n : ℤ)).real {(m : ℤ)} := by
    intro m hm
    have htele := congrArg (fun ν' : Measure ℤ ↦ ν' {(m : ℤ)})
      (Kernel.dirac_add_comp_excursionSetMeasure_eq κ measurableSet_Iic hret_ae)
    simp only [add_apply] at htele
    have hdir0 : Measure.dirac (0 : ℤ) {(m : ℤ)} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp; omega)]
    have hret0 : κ.firstReturnMeasure A 0 {(m : ℤ)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (by simp; omega))
        (Kernel.firstReturnMeasure_compl κ measurableSet_Iic 0)
    rw [hdir0, zero_add, hret0, zero_add,
      Measure.bind_apply (measurableSet_singleton _) κ.aemeasurable, lintegral_countable',
      tsum_int_of_neg_zero (fun z hz ↦ by
        rw [relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ hz, mul_zero])] at htele
    have hsum_eq : (∑' n : ℕ, κ (n : ℤ) {(m : ℤ)} * μ {(n : ℤ)}) =
        ∑' n : ℕ, ENNReal.ofReal (u n * (κ (n : ℤ)).real {(m : ℤ)}) :=
      tsum_congr fun n ↦ by
        dsimp [u]; rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
          mul_comm]
    have hs_prod : Summable (fun n : ℕ ↦ u n * (κ (n : ℤ)).real {(m : ℤ)}) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (measureReal_singleton_le_one _ _))
        hu_summ
    rw [hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg) hs_prod] at htele
    have hto := congrArg ENNReal.toReal htele
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦
      mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)] at hto
    exact hto.symm
  let δ : ℕ → ℝ := fun n ↦ u n - w n
  have hδ0 : δ 0 = 0 := by change u 0 - w 0 = 0; rw [hu0]; simp [w]
  have hδ_summ : Summable (fun n : ℕ ↦ |δ n|) := (hu_summ.sub hw_summ).abs
  have hδ_bal (m : ℕ) (hm : 1 ≤ m) :
      |δ m| ≤ ∑' n : ℕ, |δ (n + 1)| * (κ ((n + 1 : ℕ) : ℤ)).real {(m : ℤ)} := by
    have hbal_eq : δ m = ∑' n : ℕ, δ n * (κ (n : ℤ)).real {(m : ℤ)} := by
      have hs_u : Summable (fun n : ℕ ↦ u n * (κ (n : ℤ)).real {(m : ℤ)}) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)
          (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (measureReal_singleton_le_one _ _))
          hu_summ
      have hgeom : HasSum (fun n : ℕ ↦ w n * (κ (n : ℤ)).real {(m : ℤ)}) (w m) :=
        geom_balance_relChainKernel hgt hm
      dsimp [δ]; rw [hu_bal m hm, ← hgeom.tsum_eq, ← hs_u.tsum_sub hgeom.summable]
      exact tsum_congr fun n ↦ by ring
    rw [hbal_eq]
    have hs_abs : Summable (fun n : ℕ ↦ |δ n| * (κ (n : ℤ)).real {(m : ℤ)}) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) measureReal_nonneg)
        (fun _ ↦ mul_le_of_le_one_right (abs_nonneg _) (measureReal_singleton_le_one _ _)) hδ_summ
    have hle1 : |∑' n : ℕ, δ n * (κ (n : ℤ)).real {(m : ℤ)}| ≤
        ∑' n : ℕ, |δ n| * (κ (n : ℤ)).real {(m : ℤ)} := by
      have h1 := norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ δ n * (κ (n : ℤ)).real {(m : ℤ)})
        (hs_abs.congr fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg])
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg] using h1
    refine hle1.trans_eq ?_
    rw [hs_abs.tsum_eq_zero_add, hδ0, abs_zero, zero_mul, zero_add]
  let p : ℕ → ℝ := fun n ↦ ∑' m : ℕ, (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)}
  have hp_lt1 (n : ℕ) : p n < 1 := by
    have hpos0 := pos_relChainKernel_nat_zero hlam₁ hlam₂ n
    have hp_eq : p n = (κ ((n + 1 : ℕ) : ℤ)).real (Set.Ici (1 : ℤ)) := by
      have h1 : (∑' m : ℕ, κ ((n + 1 : ℕ) : ℤ) {((m + 1 : ℕ) : ℤ)}) =
          κ ((n + 1 : ℕ) : ℤ) (Set.Ici (1 : ℤ)) := by
        rw [← Measure.tsum_indicator_apply_singleton _ (Set.Ici 1) measurableSet_Ici]
        let e : ℕ ≃ {z : ℤ // z ∈ Set.Ici (1 : ℤ)} :=
          { toFun := fun m ↦ ⟨((m + 1 : ℕ) : ℤ), by simp⟩
            invFun := fun z ↦ (z.1 - 1).toNat
            left_inv := fun m ↦ by simp
            right_inv := fun z ↦ by apply Subtype.ext; dsimp only; have hz : 1 ≤ z.1 := z.2; omega }
        rw [← tsum_subtype_eq_of_support_subset (s := Set.Ici (1 : ℤ)) fun z hz ↦ by
          by_contra hnot; exact hz (Set.indicator_of_notMem hnot _), ← e.tsum_eq]
        exact tsum_congr fun m ↦ by simp [e]
      have hs_p : Summable (fun m : ℕ ↦ (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)}) :=
        ENNReal.summable_toReal (h1 ▸ measure_ne_top _ _)
      refine (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ measureReal_nonneg)
        measureReal_nonneg).mp ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs_p, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _), ← h1]
      exact tsum_congr fun m ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hle1 : p n + (κ ((n + 1 : ℕ) : ℤ)).real {(0 : ℤ)} ≤ 1 := by
      rw [hp_eq, ← measureReal_union (by simp) (measurableSet_singleton _), measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    linarith
  have hs_shift : Summable (fun n : ℕ ↦ |δ (n + 1)|) := (summable_nat_add_iff 1).mpr hδ_summ
  have hs_rhs : Summable (fun n : ℕ ↦ |δ (n + 1)| * p n) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ measureReal_nonneg))
      (fun n ↦ mul_le_of_le_one_right (abs_nonneg _) (hp_lt1 n).le) hs_shift
  have hS_le : (∑' m : ℕ, |δ (m + 1)|) ≤ ∑' n : ℕ, |δ (n + 1)| * p n := by
    have hprod_nn (n m : ℕ) : 0 ≤ |δ (n + 1)| * (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)} :=
      mul_nonneg (abs_nonneg _) measureReal_nonneg
    have henn : (∑' m : ℕ, ENNReal.ofReal |δ (m + 1)|) ≤
        ∑' n : ℕ, ENNReal.ofReal (|δ (n + 1)| * p n) := by
      have h1 : (∑' m : ℕ, ENNReal.ofReal |δ (m + 1)|) ≤
          ∑' m : ℕ, ∑' n : ℕ,
            ENNReal.ofReal (|δ (n + 1)| * (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)}) := by
        refine tsum_le_tsum fun m ↦ ?_
        have hs_m : Summable (fun n : ℕ ↦
            |δ (n + 1)| * (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)}) :=
          Summable.of_nonneg_of_le (fun n ↦ hprod_nn n m)
            (fun _ ↦ mul_le_of_le_one_right (abs_nonneg _) (measureReal_singleton_le_one _ _))
            hs_shift
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hprod_nn n m) hs_m]
        exact ENNReal.ofReal_le_ofReal (hδ_bal (m + 1) (Nat.succ_pos m))
      refine h1.trans_eq ?_
      rw [tsum_comm]
      refine tsum_congr fun n ↦ ?_
      have hs_n : Summable (fun m : ℕ ↦ (κ ((n + 1 : ℕ) : ℤ)).real {((m + 1 : ℕ) : ℤ)}) :=
        summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun m hm ↦ by
          rw [Finset.mem_range] at hm
          exact relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂ (by omega)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hprod_nn n m) (hs_n.mul_left _), tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs_shift,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ measureReal_nonneg)) hs_rhs]
      at henn
    exact (ENNReal.ofReal_le_ofReal_iff
      (tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ measureReal_nonneg))).mp
      henn
  have hδ_all_zero : ∀ n : ℕ, δ n = 0 := by
    have hfun : (fun n : ℕ ↦ |δ (n + 1)| * (1 - p n)) =
        fun n ↦ |δ (n + 1)| - |δ (n + 1)| * p n := by ext n; ring
    have hdiff_summ : Summable (fun n : ℕ ↦ |δ (n + 1)| * (1 - p n)) := hfun ▸ hs_shift.sub hs_rhs
    have hdiff_le0 : (∑' n : ℕ, |δ (n + 1)| * (1 - p n)) ≤ 0 := by
      rw [hfun, hs_shift.tsum_sub hs_rhs]; linarith
    intro n
    cases n with
    | zero => exact hδ0
    | succ k =>
      have hk0 : |δ (k + 1)| * (1 - p k) = 0 := le_antisymm
        ((hdiff_summ.le_tsum k fun m _ ↦
          mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hp_lt1 m).le)).trans hdiff_le0)
        (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hp_lt1 k).le))
      exact abs_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right (sub_pos.mpr (hp_lt1 k)).ne')
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {(i : ℤ)})]
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp (hδ_all_zero i))

/-- Exact mean set return time `\mathbb{E}_0[T_{(-∞, 0]}^+] = (\lambda_1 + \lambda_2) / \kappa`. -/
theorem relChainKernel_meanSetReturnTime_Iic_zero {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (relChainKernel lam₁ lam₂).meanSetReturnTime (Set.Iic (0 : ℤ)) 0 =
      ENNReal.ofReal
        (((lam₁ + lam₂ : ℝ≥0) : ℝ) / excursionRate 0 ((lam₁ + lam₂ : ℝ≥0) : ℝ) 1) := by
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ); set ν : ℝ := excursionRoot 0 r 1
  set κ : ℝ := excursionRate 0 r 1; set q : ℝ := ν / r
  have hr_pos : 0 < r := zero_lt_one.trans hgt
  have hκ_pos : 0 < κ := excursionRate_pos le_rfl zero_lt_one (by simpa using hgt)
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    excursionRoot_mem_Ioo le_rfl zero_lt_one (by simpa using hgt)
  have hq_nn : 0 ≤ q := div_nonneg hν_mem.1.le hr_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hr_pos).mpr (hν_mem.2.trans hgt)
  rw [← Kernel.excursionSetMeasure_univ (relChainKernel lam₁ lam₂) measurableSet_Iic 0,
    ← Measure.tsum_indicator_apply_singleton _ Set.univ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  rw [tsum_int_of_neg_zero
    (fun z hz ↦ relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ hz)]
  simp_rw [relChainKernel_excursionSetMeasure_Iic_zero hlam₁ hlam₂ hlt₁ hgt]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ pow_nonneg hq_nn i)
    (summable_geometric_of_lt_one hq_nn hq_lt1), tsum_geometric_of_lt_one hq_nn hq_lt1]
  congr 1
  have hκ_eq : κ = r - ν := by simp only [κ, ν, excursionRate_def, zero_add, one_mul]
  rw [← one_div, div_eq_div_iff (sub_pos.mpr hq_lt1).ne' hκ_pos.ne', one_mul]
  dsimp [q]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_pos.ne', hκ_eq]

/-- Equation `\eqref{309}` (repaired sign): the exact first-return probability from `0` to `-j`
(`j : ℕ`) upon returning to `(-∞, 0]` equals `∫_0^1 g(u) Po(u * lam₁){j} du`. -/
theorem relChainKernel_firstReturnMeasure_Iic_zero {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (j : ℕ) :
    ((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) 0).real {-(j : ℤ)} =
      ∫ u in (0 : ℝ)..1,
        excursionOvershootDensity lam₁ lam₂ u * (poissonMeasure (u.toNNReal * lam₁)).real {j} := by
  set κ := relChainKernel lam₁ lam₂; set A : Set ℤ := Set.Iic (0 : ℤ)
  set r : ℝ := ((lam₁ + lam₂ : ℝ≥0) : ℝ); set ν : ℝ := excursionRoot 0 r 1
  set rate : ℝ := excursionRate 0 r 1; set q : ℝ := ν / r
  have hr_pos : 0 < r := zero_lt_one.trans hgt
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) 1 :=
    excursionRoot_mem_Ioo le_rfl zero_lt_one (by simpa using hgt)
  have hq_nn : 0 ≤ q := div_nonneg hν_mem.1.le hr_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hr_pos).mpr (hν_mem.2.trans hgt)
  have htele := congrArg (fun ν' : Measure ℤ ↦ ν' {-(j : ℤ)})
    (Kernel.dirac_add_comp_excursionSetMeasure_eq κ measurableSet_Iic
      (ae_hittingAfter_Iic_zero_ne_top hlam₁ hlam₂ hlt₁ hgt))
  simp only [add_apply] at htele
  have hdir_eq : Measure.dirac (0 : ℤ) {-(j : ℤ)} = κ.excursionSetMeasure A 0 {-(j : ℤ)} := by
    cases j with
    | zero =>
      have h0 := relChainKernel_excursionSetMeasure_Iic_zero hlam₁ hlam₂ hlt₁ hgt 0
      simp only [Nat.cast_zero, neg_zero, pow_zero, ENNReal.ofReal_one] at h0 ⊢
      rw [h0, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    | succ m =>
      rw [relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ (by omega),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp; omega)]
  have hret_eq : κ.firstReturnMeasure A 0 {-(j : ℤ)} =
      (κ ∘ₘ κ.excursionSetMeasure A 0) {-(j : ℤ)} := by
    rw [← hdir_eq, add_comm (κ.firstReturnMeasure A 0 {-(j : ℤ)})] at htele
    exact ((ENNReal.add_right_inj (measure_ne_top _ _)).mp htele).symm
  rw [measureReal_def, hret_eq, Measure.bind_apply (measurableSet_singleton _) κ.aemeasurable,
    lintegral_countable', tsum_int_of_neg_zero (fun z hz ↦ by
      rw [relChainKernel_excursionSetMeasure_Iic_zero_of_neg lam₁ lam₂ hz, mul_zero])]
  have hterm (i : ℕ) : κ (i : ℤ) {-(j : ℤ)} * κ.excursionSetMeasure A 0 {(i : ℤ)} =
      ENNReal.ofReal (q ^ i * (κ (i : ℤ)).real {-(j : ℤ)}) := by
    rw [relChainKernel_excursionSetMeasure_Iic_zero hlam₁ hlam₂ hlt₁ hgt i,
      measureReal_def, ENNReal.ofReal_mul (pow_nonneg hq_nn i),
      ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]
  simp_rw [hterm]
  have hs_terms : Summable (fun i : ℕ ↦ q ^ i * (κ (i : ℤ)).real {-(j : ℤ)}) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (pow_nonneg hq_nn i) measureReal_nonneg)
      (fun i ↦ mul_le_of_le_one_right (pow_nonneg hq_nn i) (measureReal_singleton_le_one _ _))
      (summable_geometric_of_lt_one hq_nn hq_lt1)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (pow_nonneg hq_nn i) measureReal_nonneg)
    hs_terms, ENNReal.toReal_ofReal
      (tsum_nonneg fun i ↦ mul_nonneg (pow_nonneg hq_nn i) measureReal_nonneg)]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun i u ↦
    q ^ i * gammaPDFReal ((i : ℝ) + 1) r u * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}
  have hmeas_pois : Measurable (fun u : ℝ ↦ (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}) :=
    (measurable_poisson_scale lam₁ j).comp (measurable_const.sub measurable_id)
  have hF_meas (i : ℕ) : AEStronglyMeasurable (F i) μ :=
    ((measurable_const.mul (measurable_gammaPDFReal ((i : ℝ) + 1) r)).mul
      hmeas_pois).aestronglyMeasurable
  have hae : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have h_bound (i : ℕ) : ∀ᵐ u ∂μ, ‖F i u‖ ≤ F i u := hae.mono fun u _ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq_nn i)
      (gammaPDFReal_nonneg (by positivity) hr_pos u)) measureReal_nonneg)]
  have h_lim : ∀ᵐ u ∂μ, HasSum (fun i ↦ F i u)
      (r * Real.exp (-rate * u) * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}) :=
    hae.mono fun u hu ↦ by
      have hexp : HasSum (fun i : ℕ ↦ (ν * u) ^ i / (i ! : ℝ)) (Real.exp (ν * u)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (ν * u)
      have hmul := (hexp.mul_left (r * Real.exp (-(r * u)))).mul_right
        ((poissonMeasure ((1 - u).toNNReal * lam₁)).real {j})
      have hval : r * Real.exp (-(r * u)) * Real.exp (ν * u) = r * Real.exp (-rate * u) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2
        have : rate = r - ν := by simp only [rate, ν, excursionRate_def, zero_add, one_mul]
        rw [this]; ring
      rw [hval] at hmul
      refine hmul.congr_fun fun i ↦ ?_
      dsimp [F]
      have hgam : gammaPDFReal ((i : ℝ) + 1) r u =
          r ^ (i + 1) / (i ! : ℝ) * u ^ i * Real.exp (-(r * u)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          gammaPDFReal_nat_eq (k := i + 1) (by omega) (r := r) hu.1.le
      rw [hgam]; dsimp [q]; rw [div_pow, mul_pow, pow_succ]; field_simp [hr_pos.ne']
  have h_int_lim : Integrable (fun u ↦
      r * Real.exp (-rate * u) * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}) μ := by
    have hcont : Continuous (fun u : ℝ ↦ r * Real.exp (-rate * u)) := by fun_prop
    refine Integrable.mono' hcont.integrableOn_Ioc
      (hcont.aestronglyMeasurable.mul hmeas_pois.aestronglyMeasurable) ?_
    filter_upwards [hae] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hr_pos.le (Real.exp_pos _).le),
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (mul_nonneg hr_pos.le (Real.exp_pos _).le)
      (measureReal_singleton_le_one _ _)
  have hsum := hasSum_integral_of_dominated_convergence F hF_meas h_bound
    (h_lim.mono fun _ hu ↦ hu.summable)
    (h_int_lim.congr (h_lim.mono fun _ hu ↦ hu.tsum_eq.symm)) h_lim
  have hsum_iv : HasSum (fun i : ℕ ↦ ∫ u in (0 : ℝ)..1, F i u)
      (∫ u in (0 : ℝ)..1,
        r * Real.exp (-rate * u) * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hsum
  have hsum' : HasSum (fun i : ℕ ↦ q ^ i * (κ (i : ℤ)).real {-(j : ℤ)})
      (∫ u in (0 : ℝ)..1,
        r * Real.exp (-rate * u) * (poissonMeasure ((1 - u).toNNReal * lam₁)).real {j}) :=
    hsum_iv.congr_fun fun i ↦ by
      rw [relChainKernel_apply_singleton_nonneg_nonpos hlam₁ hlam₂ (Int.natCast_nonneg i)
          (by omega),
        show ((i : ℤ).toNat : ℝ) + 1 = (i : ℝ) + 1 by simp, show (-(-(j : ℤ))).toNat = j by simp,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        dsimp only [F, r]; rw [NNReal.coe_add]; ring
  rw [hsum'.tsum_eq]
  dsimp only [r, rate]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun u ↦ excursionOvershootDensity lam₁ lam₂ u *
      (poissonMeasure (u.toNNReal * lam₁)).real {j}) (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_zero, sub_self, excursionOvershootDensity_def, sub_sub_cancel] at hsub
  simpa only [excursionOvershootDensity_def] using hsub

/-- Lower restricted Markov chain `(|Z^T_τ|)` on `ℕ`, obtained by pushing forward the first-return
measure of `relChainKernel lam₁ lam₂` to `(-∞, 0]` starting at `-k` along `Int.natAbs`. -/
noncomputable def lowerRestrictedKernel (lam₁ lam₂ : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun k : ℕ ↦
    ((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) (-(k : ℤ))).map Int.natAbs

/-- Evaluation of `lowerRestrictedKernel` at state `k : ℕ`. -/
@[simp]
theorem lowerRestrictedKernel_apply (lam₁ lam₂ : ℝ≥0) (k : ℕ) :
    lowerRestrictedKernel lam₁ lam₂ k =
      ((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) (-(k : ℤ))).map Int.natAbs :=
  by rfl

private theorem firstReturnMeasure_Iic_zero_of_neg (lam₁ lam₂ : ℝ≥0) {x : ℤ} (hx : x ≤ -1) :
    (relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) x =
      relChainKernel lam₁ lam₂ x := by
  set κ := relChainKernel lam₁ lam₂; set P := markovChainLaw (Measure.dirac x) κ
  have hmap1 : P.map (fun ω : ℕ → ℤ ↦ ω 1) = κ x := by
    rw [Measure.markovChainLaw_map_eval (ν := Measure.dirac x) (κ := κ) 1, pow_one,
      Measure.dirac_bind κ.measurable]
  have hae1 : ∀ᵐ ω ∂P, hittingAfter (fun k ω ↦ ω k) (Set.Iic (0 : ℤ)) 1 ω =
      ((1 : ℕ) : WithTop ℕ) := by
    have hcompl : P {ω : ℕ → ℤ | ω 1 ∈ Set.Iic (0 : ℤ)}ᶜ = 0 := by
      have heq : {ω : ℕ → ℤ | ω 1 ∈ Set.Iic (0 : ℤ)}ᶜ =
          (fun ω : ℕ → ℤ ↦ ω 1) ⁻¹' Set.Ioi (0 : ℤ) := by ext ω; simp
      rw [heq, ← Measure.map_apply (measurable_pi_apply 1) measurableSet_Ioi, hmap1,
        ← Measure.tsum_indicator_apply_singleton (κ x) (Set.Ioi 0) measurableSet_Ioi]
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      by_cases hj : j ∈ Set.Ioi (0 : ℤ)
      · rw [Set.indicator_of_mem hj]
        have hz := relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂
          (by have : 0 < j := hj; omega : x + 1 < j)
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
        exact hz.resolve_right (measure_ne_top _ _)
      · exact Set.indicator_of_notMem hj _
    have hae_mem : ∀ᵐ ω ∂P, ω 1 ∈ Set.Iic (0 : ℤ) := by
      rw [ae_iff]; simpa only [Set.compl_ofPred] using hcompl
    exact hae_mem.mono fun ω hω ↦ le_antisymm (hittingAfter_le_of_mem le_rfl hω) (le_hittingAfter ω)
  ext s hs
  rw [Kernel.firstReturnMeasure_apply κ (Set.Iic 0) x hs, tsum_eq_single 0]
  · have heq : P {ω : ℕ → ℤ | hittingAfter (fun k ω ↦ ω k) (Set.Iic 0) 1 ω =
        ((0 + 1 : ℕ) : WithTop ℕ) ∧ ω (0 + 1) ∈ s} = P ((fun ω : ℕ → ℤ ↦ ω 1) ⁻¹' s) :=
      measure_congr (hae1.mono fun ω hω ↦ by simp [hω])
    rw [heq, ← Measure.map_apply (measurable_pi_apply 1) hs, hmap1]
  · intro n hn
    have hsub : {ω : ℕ → ℤ | hittingAfter (fun k ω ↦ ω k) (Set.Iic 0) 1 ω =
        ((n + 1 : ℕ) : WithTop ℕ) ∧ ω (n + 1) ∈ s} ⊆
        {ω : ℕ → ℤ | ¬ hittingAfter (fun k ω ↦ ω k) (Set.Iic 0) 1 ω = ((1 : ℕ) : WithTop ℕ)} :=
      fun ω hω heq1 ↦ by have : n + 1 = 1 := WithTop.coe_injective (hω.1.symm.trans heq1); omega
    exact measure_mono_null hsub (ae_iff.mp hae1)

/-- Exact identification of the lower restricted chain `(|Z^T_τ|)` with the partial-initial-job
`M/D/1` departure-time chain `𝒬'` driven by `excursionOvershootDensity lam₁ lam₂`. -/
theorem lowerRestrictedKernel_eq_partialMD1DepartureKernel {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    lowerRestrictedKernel lam₁ lam₂ =
      partialMD1DepartureKernel lam₁ (excursionOvershootDensity lam₁ lam₂) := by
  ext k s hs
  refine congrArg (fun m : Measure ℕ ↦ m s) (Measure.ext_of_singleton fun j ↦ ?_)
  have hpre : Int.natAbs ⁻¹' {j} = {-(j : ℤ)} ∪ (if j = 0 then ∅ else {(j : ℤ)}) := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    split_ifs with hj0
    · subst hj0; simp
    · simp only [Set.mem_singleton_iff]; omega
  cases k with
  | zero =>
    rw [lowerRestrictedKernel_apply, partialMD1DepartureKernel_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_zero, neg_zero]
    have hret_prob : IsProbabilityMeasure
        ((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) 0) := ⟨by
      have h1 := Kernel.firstReturnMeasure_self_eq_one (relChainKernel lam₁ lam₂) measurableSet_Iic
        (ae_hittingAfter_Iic_zero_ne_top hlam₁ hlam₂ hlt₁ hgt)
      have hadd := measure_add_measure_compl
        (μ := (relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic 0) 0)
        (measurableSet_Iic (a := (0 : ℤ)))
      rw [h1, Kernel.firstReturnMeasure_compl _ measurableSet_Iic 0, add_zero] at hadd
      exact hadd.symm⟩
    have : IsProbabilityMeasure
        (((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) 0).map Int.natAbs) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hret_prob
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change (((relChainKernel lam₁ lam₂).firstReturnMeasure (Set.Iic (0 : ℤ)) 0).map Int.natAbs).real
        {j} = (partialMD1ZeroMeasure lam₁ (excursionOvershootDensity lam₁ lam₂)).real {j}
    rw [partialMD1ZeroMeasure_real_singleton lam₁ (fun u _ ↦ excursionOvershootDensity_nonneg _ _ u)
        (integrableOn_excursionOvershootDensity lam₁ lam₂)
        (integral_excursionOvershootDensity_eq_one hgt) j,
      ← relChainKernel_firstReturnMeasure_Iic_zero hlam₁ hlam₂ hlt₁ hgt j,
      measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
      measureReal_def, hpre]
    congr 1
    split_ifs with hj0
    · simp
    · have hdisj : Disjoint ({-(j : ℤ)} : Set ℤ) {(j : ℤ)} :=
        Set.disjoint_singleton.mpr (by omega)
      have hmem : (j : ℤ) ∈ (Set.Iic (0 : ℤ))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_Iic]; omega
      rw [measure_union hdisj (measurableSet_singleton _),
        measure_mono_null (Set.singleton_subset_iff.mpr hmem)
          (Kernel.firstReturnMeasure_compl (relChainKernel lam₁ lam₂) measurableSet_Iic 0),
        add_zero]
  | succ m =>
    rw [lowerRestrictedKernel_apply, partialMD1DepartureKernel_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      firstReturnMeasure_Iic_zero_of_neg lam₁ lam₂ (by omega : -((m + 1 : ℕ) : ℤ) ≤ -1)]
    have : IsProbabilityMeasure
        ((relChainKernel lam₁ lam₂ (-((m + 1 : ℕ) : ℤ))).map Int.natAbs) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change ((relChainKernel lam₁ lam₂ (-((m + 1 : ℕ) : ℤ))).map Int.natAbs).real {j} =
      (md1DepartureKernel lam₁ (m + 1)).real {j}
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
      md1DepartureKernel_apply_singleton, hpre]
    have hmass : relChainKernel lam₁ lam₂ (-((m + 1 : ℕ) : ℤ))
        ({-(j : ℤ)} ∪ (if j = 0 then ∅ else {(j : ℤ)})) =
        relChainKernel lam₁ lam₂ (-((m + 1 : ℕ) : ℤ)) {-(j : ℤ)} := by
      split_ifs with hj0
      · simp
      · have hdisj : Disjoint ({-(j : ℤ)} : Set ℤ) {(j : ℤ)} :=
          Set.disjoint_singleton.mpr (by omega)
        rw [measure_union hdisj (measurableSet_singleton _)]
        have hz := relChainKernel_apply_singleton_eq_zero_of_lt lam₁ lam₂
          (by omega : -((m + 1 : ℕ) : ℤ) + 1 < (j : ℤ))
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
        rw [hz.resolve_right (measure_ne_top _ _), add_zero]
    rw [hmass, ← measureReal_def,
      relChainKernel_apply_singleton_of_neg lam₁ lam₂ (by omega : -((m + 1 : ℕ) : ℤ) ≤ -1)]
    by_cases hle : m + 1 - 1 ≤ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      congr 2; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hle),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]

/-! ### 6. Proposition `\ref{MC_bound}`, Corollary `\ref{on_opt}`, and Lemma `\ref{unif_k_bound}` -/

/-- General stationary comparison bound for any integer initial relative state `z₀ : ℤ` and integer
horizon `n : ℕ` (rescaled `β = 1`):
`Δ_1(z₀ + n, n) ≤ (∑_{i ∈ ℤ} |i| π_i) / π_{z₀}`. -/
theorem expectedFinalAbsPos_int_le_stationary {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (z₀ : ℤ) (n : ℕ) :
    expectedFinalAbsPos lam₁ lam₂ 1 (z₀ + (n : ℤ)) (n : ℝ≥0) ≤
      (∑' i : ℤ, (relChainStationaryDist lam₁ lam₂).real {i} * |(i : ℝ)|) /
        (relChainStationaryDist lam₁ lam₂).real {z₀} := by
  set π := relChainStationaryDist lam₁ lam₂; set κ := relChainKernel lam₁ lam₂
  have hπ_inv : (κ ^ n).Invariant π := (relChainStationaryDist_invariant hlam₁ hlam₂ hlt₁ hgt).pow n
  have hπ_pos : 0 < π.real {z₀} := relChainStationaryDist_pos hlam₁ hlam₂ hlt₁ hgt z₀
  have hsumm_π := summable_abs_relChainStationaryDist hlam₁ hlam₂ hlt₁ hgt
  have hpt (j : ℤ) : π.real {z₀} * ((κ ^ n) z₀).real {j} ≤ π.real {j} := by
    have hle_enn : π {z₀} * (κ ^ n) z₀ {j} ≤ π {j} := by
      rw [← (Kernel.invariant_iff_singleton.mp hπ_inv) j]
      exact le_tsum (f := fun i : ℤ ↦ π {i} * (κ ^ n) i {j}) z₀
    simpa only [ENNReal.toReal_mul, ← measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top π {j}) hle_enn
  have hsumm_z : Summable (fun j : ℤ ↦ ((κ ^ n) z₀).real {j} * |(j : ℝ)|) := by
    have hs_mul : Summable (fun j : ℤ ↦ (π.real {z₀} * ((κ ^ n) z₀).real {j}) * |(j : ℝ)|) :=
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (abs_nonneg _))
        (fun j ↦ mul_le_mul_of_nonneg_right (hpt j) (abs_nonneg _)) hsumm_π
    exact (hs_mul.mul_left (π.real {z₀})⁻¹).congr fun j ↦ by field_simp [hπ_pos.ne']
  have hmul_le : π.real {z₀} * (∑' j : ℤ, ((κ ^ n) z₀).real {j} * |(j : ℝ)|) ≤
      ∑' j : ℤ, π.real {j} * |(j : ℝ)| := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hsumm_z.mul_left _) hsumm_π
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpt j) (abs_nonneg _)
  have heq := expectedFinalAbsPos_int_eq_tsum_pow lam₁ lam₂ (z₀ + (n : ℤ)) n
  rw [add_sub_cancel_right] at heq
  rw [heq]
  exact (le_div_iff₀' hπ_pos).mpr hmul_le

/-- Pointwise form of Proposition `\ref{MC_bound}` on the `1`-line: for every `T : ℕ`,
`Δ_1(T, T) ≤ (∑_{i ∈ ℤ} |i| π_i) / π_0`. -/
theorem expectedFinalAbsPos_on_line_le_stationary {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) (T : ℕ) :
    expectedFinalAbsPos lam₁ lam₂ 1 (T : ℤ) (T : ℝ≥0) ≤
      (∑' i : ℤ, (relChainStationaryDist lam₁ lam₂).real {i} * |(i : ℝ)|) /
        (relChainStationaryDist lam₁ lam₂).real {0} := by
  simpa only [zero_add] using expectedFinalAbsPos_int_le_stationary hlam₁ hlam₂ hlt₁ hgt 0 T

/-- Proposition `\ref{MC_bound}`: the supremum over all integer horizons `T : ℕ` on the `1`-line
satisfies `⨆ T : ℕ, Δ_1(T, T) ≤ (1 / π_0) * ∑_{i ∈ ℤ} |i| π_i`. -/
theorem iSup_expectedFinalAbsPos_on_line_le_stationary {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    (⨆ T : ℕ, expectedFinalAbsPos lam₁ lam₂ 1 (T : ℤ) (T : ℝ≥0)) ≤
      (1 / (relChainStationaryDist lam₁ lam₂).real {0}) *
        ∑' i : ℤ, (relChainStationaryDist lam₁ lam₂).real {i} * |(i : ℝ)| := by
  refine ciSup_le fun T ↦ ?_
  have h := expectedFinalAbsPos_on_line_le_stationary hlam₁ hlam₂ hlt₁ hgt T
  rwa [one_div_mul_eq_div]

/-- Corollary `\ref{on_opt}` (rescaled `β = 1` form): there exists `η₀ ≥ 0` such that
`Δ_1(n, n) ≤ η₀` and `ρ_1(n, n) ≤ p₁ * η₀` for all `n : ℕ`. -/
theorem exists_bound_on_line_rescaled {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧
      (∀ n : ℕ, expectedFinalAbsPos lam₁ lam₂ 1 (n : ℤ) (n : ℝ≥0) ≤ η₀) ∧
      (∀ n : ℕ, regret p₁ p₂ lam₁ lam₂ 1 n (n : ℝ≥0) ≤ p₁ * η₀) := by
  let η₀ : ℝ := (∑' i : ℤ, (relChainStationaryDist lam₁ lam₂).real {i} * |(i : ℝ)|) /
    (relChainStationaryDist lam₁ lam₂).real {0}
  refine ⟨η₀, div_nonneg (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
    (relChainStationaryDist_pos hlam₁ hlam₂ hlt₁ hgt 0).le,
    fun n ↦ expectedFinalAbsPos_on_line_le_stationary hlam₁ hlam₂ hlt₁ hgt n, fun n ↦
      (regret_le_mul_expectedFinalAbsPos hp₂ hp lam₁ lam₂ 1 n (n : ℝ≥0)).trans
        (mul_le_mul_of_nonneg_left
          (expectedFinalAbsPos_on_line_le_stationary hlam₁ hlam₂ hlt₁ hgt n) (hp₂.trans hp))⟩

/-- Corollary `\ref{on_opt}` (general `β ∈ (λ₁, λ₁ + λ₂)`): for every `β > 0` with
`(lam₁ : ℝ) < β < lam₁ + lam₂`, there exists `η₀ ≥ 0` such that `Δ_β(n, n / β) ≤ η₀` and
`ρ_β(n, n / β) ≤ p₁ * η₀` for all `n : ℕ`. -/
theorem exists_bound_on_line {p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂) (hp : p₂ ≤ p₁)
    {lam₁ lam₂ β : ℝ≥0} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧
      (∀ n : ℕ, expectedFinalAbsPos lam₁ lam₂ (β : ℝ) (n : ℤ) ((n : ℝ≥0) / β) ≤ η₀) ∧
      (∀ n : ℕ, regret p₁ p₂ lam₁ lam₂ (β : ℝ) n ((n : ℝ≥0) / β) ≤ p₁ * η₀) := by
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η₀, hη₀_nn, hΔ, hρ⟩ := exists_bound_on_line_rescaled hp₂ hp (div_pos hlam₁ hβ_pos)
    (div_pos hlam₂ hβ_pos) (by rw [NNReal.coe_div, div_lt_one hβ_posR]; exact hβ₁)
    (by rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_div, ← add_div, one_lt_div hβ_posR]
        simpa [NNReal.coe_add] using hβ₂)
  refine ⟨η₀, hη₀_nn, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [expectedFinalAbsPos_rescale lam₁ lam₂ β hβ_pos (n : ℤ) ((n : ℝ≥0) / β),
      mul_div_cancel₀ _ hβ_pos.ne']
    exact hΔ n
  · rw [regret_rescale p₁ p₂ lam₁ lam₂ β hβ_pos n ((n : ℝ≥0) / β), mul_div_cancel₀ _ hβ_pos.ne']
    exact hρ n

/-- Lemma `\ref{unif_k_bound}` (rescaled `β = 1` form): starting one unit below the `1`-line,
there exists `η₁ ≥ 0` such that `Δ_1(s - 1, s) ≤ η₁` for all `s : ℕ`. -/
theorem exists_bound_one_below_rescaled {lam₁ lam₂ : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlt₁ : (lam₁ : ℝ) < 1)
    (hgt : 1 < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η₁ : ℝ, 0 ≤ η₁ ∧
      ∀ s : ℕ, expectedFinalAbsPos lam₁ lam₂ 1 ((s : ℤ) - 1) (s : ℝ≥0) ≤ η₁ := by
  let η₁ : ℝ := (∑' i : ℤ, (relChainStationaryDist lam₁ lam₂).real {i} * |(i : ℝ)|) /
    (relChainStationaryDist lam₁ lam₂).real {-1}
  refine ⟨η₁, div_nonneg (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
    (relChainStationaryDist_pos hlam₁ hlam₂ hlt₁ hgt (-1)).le, fun s ↦ ?_⟩
  have h := expectedFinalAbsPos_int_le_stationary hlam₁ hlam₂ hlt₁ hgt (-1) s
  rwa [show (-1 : ℤ) + (s : ℤ) = (s : ℤ) - 1 by ring] at h

/-- Lemma `\ref{unif_k_bound}` (general `β ∈ (λ₁, λ₁ + λ₂)`): starting one unit below the
`β`-line, there exists `η₁ ≥ 0` such that `Δ_β(s - 1, s / β) ≤ η₁` for all `s : ℕ` (and in
particular for all `1 ≤ s`, where `((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1`). -/
theorem exists_bound_one_below {lam₁ lam₂ β : ℝ≥0}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hβ₁ : (lam₁ : ℝ) < (β : ℝ)) (hβ₂ : (β : ℝ) < ((lam₁ + lam₂ : ℝ≥0) : ℝ)) :
    ∃ η₁ : ℝ, 0 ≤ η₁ ∧
      ∀ s : ℕ, expectedFinalAbsPos lam₁ lam₂ (β : ℝ) ((s : ℤ) - 1) ((s : ℝ≥0) / β) ≤ η₁ := by
  have hβ_pos : 0 < β := NNReal.coe_pos.mp (lt_trans (NNReal.coe_pos.mpr hlam₁) hβ₁)
  have hβ_posR : (0 : ℝ) < (β : ℝ) := hβ_pos
  obtain ⟨η₁, hη₁_nn, hΔ⟩ := exists_bound_one_below_rescaled (div_pos hlam₁ hβ_pos)
    (div_pos hlam₂ hβ_pos) (by rw [NNReal.coe_div, div_lt_one hβ_posR]; exact hβ₁)
    (by rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_div, ← add_div, one_lt_div hβ_posR]
        simpa [NNReal.coe_add] using hβ₂)
  refine ⟨η₁, hη₁_nn, fun s ↦ ?_⟩
  rw [expectedFinalAbsPos_rescale lam₁ lam₂ β hβ_pos ((s : ℤ) - 1) ((s : ℝ≥0) / β),
    mul_div_cancel₀ _ hβ_pos.ne']
  exact hΔ s

end Papers.arxiv_2403_11443
