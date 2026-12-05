module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic

import TauCeti.Probability.Moments.Azuma
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli

/-!
# Conditional Azuma–Hoeffding Lower-Tail Almost-Sure Frequency Bound

This module formalizes the conditional Azuma–Hoeffding and first Borel–Cantelli indicator-sum
estimate used in Step 1 of Theorem 4 (`\eqref{eq:limconv}`) in Section 4 of
Bergamaschi–Cristofari–Kungurtsev–Rinaldi (`arXiv:2409.01413`) in
Lean with standard axioms.

## Main results

- `Papers.arxiv_2409_01413.ae_frequently_sum_ge_of_condExp_ge`: for any sequence of
  $\mathcal{F}_{m+1}$-measurable events $E_m$ satisfying
  $\mathbb{P}(E_m \mid \mathcal{F}_m) \ge p > 1/2$ almost surely, almost surely for all
  sufficiently large $T$, $\sum_{m < T} \mathbf{1}_{E_m} > T / 2$.

## Source correspondence

Supports `main_rev_coap.tex` (`arXiv:2409.01413`), Section 4,
Theorem 4 Step 1 (lines 1049–1057).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma measureReal_sum_range_le_mul_le_exp_of_condExp_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → ℝ} {p q : ℝ} (T : ℕ)
    (hq : q ≤ p)
    (hI_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (I k))
    (hI_int : ∀ k, Integrable (I k) μ)
    (hI_mem : ∀ k < T, ∀ᵐ ω ∂μ, I k ω ∈ Set.Icc 0 1)
    (hI_ge : ∀ k, (fun _ ↦ p) ≤ᵐ[μ] μ[I k | ℱ k]) :
    μ.real {ω | ∑ k ∈ Finset.range T, I k ω ≤ q * (T : ℝ)} ≤
      Real.exp (-((p - q) * (T : ℝ)) ^ 2 / (2 * (T : ℝ))) := by
  rcases T with _ | T'
  · have hexp :
        Real.exp (-((p - q) * ((0 : ℕ) : ℝ)) ^ 2 / (2 * ((0 : ℕ) : ℝ))) = 1 := by
      rw [Nat.cast_zero, mul_zero, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one.trans_eq hexp.symm
  · let Y : ℕ → Ω → ℝ := fun i ↦ Nat.casesOn i (fun _ ↦ 0) (fun m ω ↦ μ[I m | ℱ m] ω - I m ω)
    let b : ℕ → NNReal := fun i ↦ Nat.casesOn i 0 (fun _ ↦ 1)
    have hY_adp : StronglyAdapted ℱ Y := fun i ↦ by
      cases i with
      | zero => exact stronglyMeasurable_const
      | succ m =>
        have hce_sm : StronglyMeasurable[ℱ m] (μ[I m | ℱ m]) := stronglyMeasurable_condExp
        exact (hce_sm.mono (ℱ.mono (Nat.le_succ m))).sub (hI_meas m)
    have hY_mean0 : ∫ ω, Y 0 ω ∂μ = 0 := by
      change ∫ _ : Ω, (0 : ℝ) ∂μ = 0
      exact integral_zero Ω ℝ
    have hY_mean : ∀ i, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0 := fun i ↦ by
      have hsub : μ[Y (i + 1) | ℱ i] =ᵐ[μ] μ[μ[I i | ℱ i] | ℱ i] - μ[I i | ℱ i] :=
        condExp_sub (integrable_condExp (m := ℱ i) (f := I i)) (hI_int i) (ℱ i)
      have hidem : μ[μ[I i | ℱ i] | ℱ i] = μ[I i | ℱ i] :=
        condExp_of_stronglyMeasurable (ℱ.le i) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [hsub] with ω hω
      rw [hω, Pi.sub_apply, hidem, sub_self, Pi.zero_apply]
    have hY_bdd : ∀ i < T' + 1 + 1, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i).toReal := fun i hi ↦ by
      cases i with
      | zero =>
        exact Eventually.of_forall fun _ ↦ by
          change |(0 : ℝ)| ≤ (b 0 : ℝ)
          rw [abs_zero]
          exact (b 0).coe_nonneg
      | succ m =>
        have hm : m < T' + 1 := by omega
        have hI0 : (0 : Ω → ℝ) ≤ᵐ[μ] I m := (hI_mem m hm).mono fun _ hω ↦ hω.1
        have hI1 : I m ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := (hI_mem m hm).mono fun _ hω ↦ hω.2
        have hce0 : (0 : Ω → ℝ) ≤ᵐ[μ] μ[I m | ℱ m] := condExp_nonneg hI0
        have hce1 : μ[I m | ℱ m] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
          have hmono := condExp_mono (m := ℱ m) (hI_int m) (integrable_const (1 : ℝ)) hI1
          rw [condExp_const (ℱ.le m)] at hmono
          exact hmono
        filter_upwards [hI_mem m hm, hce0, hce1] with ω hω h0 h1
        have h0' : (0 : ℝ) ≤ μ[I m | ℱ m] ω := h0
        have h1' : μ[I m | ℱ m] ω ≤ 1 := h1
        change |μ[I m | ℱ m] ω - I m ω| ≤ ((1 : NNReal) : ℝ)
        rw [NNReal.coe_one, abs_le]
        constructor <;> linarith [hω.1, hω.2, h0', h1']
    have hε : 0 ≤ (p - q) * ((T' + 1 : ℕ) : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg _)
    have haz :=
      @TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences
        Ω mΩ μ _ ℱ Y b hY_adp (T' + 1 + 1) hY_bdd hY_mean0 (fun i _ ↦ hY_mean i)
        ((p - q) * ((T' + 1 : ℕ) : ℝ)) hε
    have hb_sum : ∑ i ∈ Finset.range (T' + 1 + 1), (b i).toReal ^ 2 = ((T' + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have htail :
          ∑ m ∈ Finset.range (T' + 1), (b (m + 1)).toReal ^ 2 = ((T' + 1 : ℕ) : ℝ) := by
        have h1 : ∀ m ∈ Finset.range (T' + 1), (b (m + 1)).toReal ^ 2 = 1 := fun _ _ ↦ by
          change ((1 : NNReal) : ℝ) ^ 2 = 1
          rw [NNReal.coe_one, one_pow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h0 : (b 0).toReal ^ 2 = 0 := by
        change ((0 : NNReal) : ℝ) ^ 2 = 0
        rw [NNReal.coe_zero, sq, mul_zero]
      rw [htail, h0, add_zero]
    rw [hb_sum] at haz
    have hae_ge : ∀ᵐ ω ∂μ, ∀ m ∈ Finset.range (T' + 1), p ≤ μ[I m | ℱ m] ω :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range (T' + 1)))).mpr fun m _ ↦ hI_ge m
    have hsub_ae :
        {ω | ∑ m ∈ Finset.range (T' + 1), I m ω ≤ q * ((T' + 1 : ℕ) : ℝ)} ≤ᵐ[μ]
          {ω | (p - q) * ((T' + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (T' + 1 + 1), Y i ω} := by
      filter_upwards [hae_ge] with ω hω_ge hω_le
      change ∑ m ∈ Finset.range (T' + 1), I m ω ≤ q * ((T' + 1 : ℕ) : ℝ) at hω_le
      have hsum_ge :
          ((T' + 1 : ℕ) : ℝ) * p ≤ ∑ m ∈ Finset.range (T' + 1), μ[I m | ℱ m] ω := by
        have hp_sum : ∑ _m ∈ Finset.range (T' + 1), p = ((T' + 1 : ℕ) : ℝ) * p := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hp_sum]
        exact Finset.sum_le_sum fun m hm ↦ hω_ge m hm
      have hY_sum :
          ∑ i ∈ Finset.range (T' + 1 + 1), Y i ω =
            ∑ m ∈ Finset.range (T' + 1), μ[I m | ℱ m] ω -
              ∑ m ∈ Finset.range (T' + 1), I m ω := by
        rw [Finset.sum_range_succ']
        have hY0 : Y 0 ω = 0 := rfl
        have hY_succ : ∑ m ∈ Finset.range (T' + 1), Y (m + 1) ω =
            ∑ m ∈ Finset.range (T' + 1), (μ[I m | ℱ m] ω - I m ω) := rfl
        rw [hY0, add_zero, hY_succ, Finset.sum_sub_distrib]
      have hmul : (p - q) * ((T' + 1 : ℕ) : ℝ) =
          ((T' + 1 : ℕ) : ℝ) * p - q * ((T' + 1 : ℕ) : ℝ) := by ring
      rw [hY_sum, hmul]
      linarith
    have hmeas_mono :
        μ.real {ω | ∑ m ∈ Finset.range (T' + 1), I m ω ≤ q * ((T' + 1 : ℕ) : ℝ)} ≤
          μ.real {ω | (p - q) * ((T' + 1 : ℕ) : ℝ) ≤
            ∑ i ∈ Finset.range (T' + 1 + 1), Y i ω} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
    exact hmeas_mono.trans haz

/-- Given a discrete filtration `ℱ` and `ℱ (m + 1)`-measurable events `E m` whose conditional
probabilities given `ℱ m` are almost surely at least `p > 1 / 2`, almost surely for all
sufficiently large `T` the indicator sum `∑ m ∈ Finset.range T, (E m).indicator 1 ω` strictly
exceeds `(1 / 2) * T`. -/
theorem ae_frequently_sum_ge_of_condExp_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {E : ℕ → Set Ω} {p : ℝ}
    (hp_half : 1 / 2 < p)
    (hE_meas : ∀ m : ℕ, MeasurableSet[ℱ (m + 1)] (E m))
    (hcond : ∀ m : ℕ, (fun _ ↦ p) ≤ᵐ[μ] μ[(E m).indicator (fun _ ↦ (1 : ℝ)) | ℱ m]) :
    ∀ᵐ ω ∂μ, ∀ᶠ T : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (T : ℝ) < ∑ m ∈ Finset.range T, (E m).indicator (fun _ ↦ (1 : ℝ)) ω := by
  let ind : ℕ → Ω → ℝ := fun m ω ↦ (E m).indicator (fun _ ↦ (1 : ℝ)) ω
  have hmeas : ∀ m : ℕ, StronglyMeasurable[ℱ (m + 1)] (ind m) := fun m ↦
    stronglyMeasurable_const.indicator (hE_meas m)
  have hint : ∀ m : ℕ, Integrable (ind m) μ := fun m ↦
    (integrable_const (1 : ℝ)).indicator (ℱ.le (m + 1) _ (hE_meas m))
  have hmem : ∀ m : ℕ, ∀ᵐ ω ∂μ, ind m ω ∈ Set.Icc (0 : ℝ) 1 := fun m ↦
    Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ E m <;> simp [ind, hω]
  let S : ℕ → Set Ω := fun T ↦ {ω | ∑ m ∈ Finset.range T, ind m ω ≤ (1 / 2 : ℝ) * (T : ℝ)}
  let c : ℝ := (p - 1 / 2) ^ 2 / 2
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos (sub_pos.mpr hp_half)) zero_lt_two
  have hexp_eq : ∀ T : ℕ,
      Real.exp (-((p - 1 / 2) * (T : ℝ)) ^ 2 / (2 * (T : ℝ))) = (Real.exp (-c)) ^ T :=
    fun T ↦ by
      rcases T with _ | T
      · simp
      · have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
        have harg : -((p - 1 / 2) * ((T + 1 : ℕ) : ℝ)) ^ 2 / (2 * ((T + 1 : ℕ) : ℝ)) =
            ((T + 1 : ℕ) : ℝ) * (-c) := by
          dsimp only [c]
          field_simp [hT_pos.ne']
        rw [harg, Real.exp_nat_mul]
  have hbound : ∀ T : ℕ, μ.real (S T) ≤ (Real.exp (-c)) ^ T := fun T ↦ by
    have haz := measureReal_sum_range_le_mul_le_exp_of_condExp_ge T hp_half.le hmeas hint
      (fun m _ ↦ hmem m) hcond
    exact haz.trans_eq (hexp_eq T)
  have hsum_geom : Summable (fun T : ℕ ↦ (Real.exp (-c)) ^ T) :=
    summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  have hsum_real : Summable (fun T : ℕ ↦ μ.real (S T)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hbound hsum_geom
  have htsum_ne : (∑' T : ℕ, μ (S T)) ≠ ∞ := by
    have hEq : (fun T : ℕ ↦ μ (S T)) = fun T : ℕ ↦ ENNReal.ofReal (μ.real (S T)) :=
      funext fun T ↦ (MeasureTheory.ofReal_measureReal (μ := μ) (s := S T)).symm
    rw [hEq]
    exact hsum_real.tsum_ofReal_ne_top
  have hlimsup_zero : μ (limsup S atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup S atTop :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hlimsup_zero)
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  exact hω.mono fun T hT ↦ not_le.mp hT

end Papers.arxiv_2409_01413
