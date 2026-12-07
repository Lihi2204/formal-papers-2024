module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v2),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01333.TailEstimates

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Sufficient Criteria, Counterexample, and Examples for `AssumptionOne`

This module formalizes Corollary 2.2(a), the sharp Corollary 2.2(b) together with its
squared-exponent form, a genuine-carrier counterexample to the un-squared inequality in
`arXiv:2402.01333v2` eq. `(2.25)`, and Examples 2.3(I) and 2.3(II) from Section 2.3 of
*The Moran model with random resampling rates* (`arXiv:2402.01333v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01333.assumptionRatio_le_card_sq_mul_maxRate`,
  `Papers.arxiv_2402_01333.ae_eventually_minRate_ge_of_conditionI`,
  `Papers.arxiv_2402_01333.ae_eventually_maxRate_le_of_conditionI`,
  `Papers.arxiv_2402_01333.ae_eventually_le_rpow_of_mono_lintegral`,
  `Papers.arxiv_2402_01333.ae_eventually_card_activeSupport_le_of_expectation_bound`:
  algebraic ratio bound and almost-sure Borel–Cantelli polynomial bounds.
* `Papers.arxiv_2402_01333.assumptionOne_of_conditionI_conditionII`,
  `Papers.arxiv_2402_01333.assumptionOne_of_conditionI_conditionIII`,
  `Papers.arxiv_2402_01333.assumptionOne_of_conditionI_conditionIII_squared`: Corollary 2.2(a)
  and the sharp expectation-based and squared-exponent forms of Corollary 2.2(b).
* `Papers.arxiv_2402_01333.exists_counterexample_corollary_2_2_b_unsquared`: explicit power-law
  counterexample satisfying `ConditionI`, `ConditionIII`, and `1 / (χ - 1) + 1 / β < 1 - 3 / α`
  for which `AssumptionOne` fails.
* `Papers.arxiv_2402_01333.geometricPMF`, `Papers.arxiv_2402_01333.conditionI_geometric`,
  `Papers.arxiv_2402_01333.conditionII_geometric`,
  `Papers.arxiv_2402_01333.assumptionOne_geometric`: Example 2.3(I) (geometric weights).
* `Papers.arxiv_2402_01333.zetaPMF`, `Papers.arxiv_2402_01333.conditionI_zeta`,
  `Papers.arxiv_2402_01333.conditionIII_zeta`,
  `Papers.arxiv_2402_01333.assumptionOne_zeta`: Example 2.3(II) (power-law weights, `χ > 3`).

## Source correspondence

`main.tex`, Section 2.3:
* `\label{momcond}`, `\label{201}`:
  `assumptionRatio_le_card_sq_mul_maxRate`, `assumptionOne_of_conditionI_conditionII`,
  `assumptionOne_of_conditionI_conditionIII`, `assumptionOne_of_conditionI_conditionIII_squared`,
  `exists_counterexample_corollary_2_2_b_unsquared`.
* Example 2.3(I)–(II) (lines 683–686): `geometricPMF`, `conditionI_geometric`,
  `conditionII_geometric`, `assumptionOne_geometric`, `zetaPMF`, `conditionI_zeta`,
  `conditionIII_zeta`, `assumptionOne_zeta`.

## Formalization notes

In `arXiv:2402.01333v2`, `\label{momcond}` part (b) (`\label{parass2}`, line 651) states
`1 / (χ - 1) + 1 / β < 1 - 3 / α`, omitting the factor of `2` from squaring `Z_N` in eq. `(2.26)`
and eq. `(2.29)` (line 675). Theorem `exists_counterexample_corollary_2_2_b_unsquared` constructs an
explicit `(μ, r)` (`χ = 9`, `α = 7 / 2`, `β = 100`) satisfying all standing hypotheses and
`1 / (χ - 1) + 1 / β < 1 - 3 / α` for which `assumptionRatio` diverges a.s. along `N = 2 ^ j`,
while `assumptionOne_of_conditionI_conditionIII` (`2 / χ + 1 / β < 1 - 3 / α`),
`assumptionOne_of_conditionI_conditionIII_squared` (`2 / (χ - 1) + 1 / β < 1 - 3 / α`), and
`assumptionOne_zeta` (`χ > 3`) give the sharp results. -/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Algebraic ratio bound, Borel–Cantelli bounds, and Corollary 2.2 -/

section CorollaryTwoTwo

private lemma hasSum_pmf_toReal' (μ : PMF ℕ) : HasSum (fun k ↦ (μ k).toReal) 1 := by
  have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h

private lemma pmf_toReal_le_one' (μ : PMF ℕ) (k : ℕ) : (μ k).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one k)

/-- Pointwise algebraic upper bound on `assumptionRatio r N R` in terms of `|activeSupport|`,
`maxRate`, and `minRate`. -/
theorem assumptionRatio_le_card_sq_mul_maxRate {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    {N : ℕ} (hN : 1 ≤ N) {R : ℕ → ℝ} (hR : ∀ i < N, R i ∈ Set.range r) :
    assumptionRatio r N R ≤
      ((activeSupport r N R).card : ℝ) ^ 2 * maxRate r N R / ((N : ℝ) * (minRate r N R) ^ 3) := by
  have hm_pos : 0 < minRate r N R := minRate_pos hr_pos hN hR
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_le : sumRate r N R ≤ ((activeSupport r N R).card : ℝ) * maxRate r N R := by
    rw [sumRate_def]; exact (Finset.sum_le_sum fun k hk ↦ le_maxRate hk).trans_eq (by simp)
  have hinv_le : sumInvSqRate r N R ≤
      ((activeSupport r N R).card : ℝ) * (minRate r N R)⁻¹ ^ 2 := by
    rw [sumInvSqRate_def]
    calc ∑ k ∈ activeSupport r N R, (r k)⁻¹ ^ 2
        ≤ ∑ _k ∈ activeSupport r N R, (minRate r N R)⁻¹ ^ 2 := Finset.sum_le_sum fun k hk ↦
          pow_le_pow_left₀ (inv_nonneg.mpr (hr_pos k).le) (inv_anti₀ hm_pos (minRate_le hk)) 2
      _ = ((activeSupport r N R).card : ℝ) * (minRate r N R)⁻¹ ^ 2 := by simp
  obtain ⟨k₀, hk₀⟩ := activeSupport_nonempty hN hR
  rw [assumptionRatio_def]
  exact (div_le_div_of_nonneg_right (mul_le_mul hsum_le hinv_le (sumInvSqRate_nonneg r N R)
    (mul_nonneg (Nat.cast_nonneg _) ((hr_pos k₀).le.trans (le_maxRate hk₀))))
    (mul_pos hN_pos hm_pos).le).trans_eq (by field_simp [hm_pos.ne', hN_pos.ne'])

private lemma ae_eventually_notMem_eval_of_summable {μ : PMF ℕ} {r : ℕ → ℝ}
    {S : ℕ → Set ℝ} (hS : ∀ i, MeasurableSet (S i)) {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : Summable fun k ↦ (μ k).toReal * f k)
    (himp : ∀ k i, r k ∈ S i → (i + 1 : ℝ) ≤ f k) :
    ∀ᵐ R ∂disorderLaw μ r, ∀ᶠ i : ℕ in atTop, R i ∉ S i := by
  refine ae_eventually_notMem (s := fun i ↦ {R : ℕ → ℝ | R i ∈ S i}) ?_
  have hterm (i : ℕ) : disorderLaw μ r {R | R i ∈ S i} =
      ∑' k : ℕ, (r ⁻¹' S i).indicator (fun j ↦ μ j) k := by
    have hmp : MeasurePreserving (fun R : ℕ → ℝ ↦ R i) (disorderLaw μ r) (rateLaw μ r) := by
      rw [disorderLaw_def]; exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rateLaw μ r) i
    change disorderLaw μ r ((fun R : ℕ → ℝ ↦ R i) ⁻¹' S i) = _
    rw [hmp.measure_preimage (hS i).nullMeasurableSet, rateLaw_def,
      Measure.map_apply (Measurable.of_discrete (f := r)) (hS i),
      PMF.toMeasure_apply μ MeasurableSet.of_discrete]
  simp_rw [hterm]
  rw [tsum_comm]
  have hbound : ∑' k : ℕ, ∑' i : ℕ, (r ⁻¹' S i).indicator (fun j ↦ μ j) k ≤
      ENNReal.ofReal (∑' k : ℕ, (μ k).toReal * f k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn k)) hsum]
    refine tsum_le_tsum fun k ↦ ?_
    have hcount : ∑' i : ℕ, (if (i + 1 : ℝ) ≤ f k then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (f k) := by
      rw [tsum_eq_sum (s := Finset.range ⌊f k⌋₊)]
      · calc ∑ i ∈ Finset.range ⌊f k⌋₊, (if (i + 1 : ℝ) ≤ f k then (1 : ℝ≥0∞) else 0)
            ≤ ∑ _i ∈ Finset.range ⌊f k⌋₊, (1 : ℝ≥0∞) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
          _ = ENNReal.ofReal (⌊f k⌋₊ : ℝ) := by simp
          _ ≤ ENNReal.ofReal (f k) := ENNReal.ofReal_le_ofReal (Nat.floor_le (hf_nn k))
      · intro i hi
        rw [Finset.mem_range, not_lt] at hi
        exact ite_eq_right_iff.mpr fun hle ↦ by
          linarith [Nat.lt_floor_add_one (f k),
            show (⌊f k⌋₊ + 1 : ℝ) ≤ (i + 1 : ℝ) by exact_mod_cast Nat.add_le_add_right hi 1]
    have hle_i (i : ℕ) : (r ⁻¹' S i).indicator (fun j ↦ μ j) k ≤
        μ k * (if (i + 1 : ℝ) ≤ f k then (1 : ℝ≥0∞) else 0) := by
      by_cases hk : r k ∈ S i
      · rw [Set.indicator_of_mem (show k ∈ r ⁻¹' S i from hk),
          ite_eq_left_iff.mpr fun h ↦ absurd (himp k i hk) h, mul_one]
      · rw [Set.indicator_of_notMem (show k ∉ r ⁻¹' S i from hk)]; exact zero_le
    calc ∑' i : ℕ, (r ⁻¹' S i).indicator (fun j ↦ μ j) k
        ≤ μ k * ∑' i : ℕ, (if (i + 1 : ℝ) ≤ f k then (1 : ℝ≥0∞) else 0) :=
          (tsum_le_tsum hle_i).trans_eq ENNReal.tsum_mul_left
      _ ≤ μ k * ENNReal.ofReal (f k) := mul_le_mul_right hcount _
      _ = ENNReal.ofReal ((μ k).toReal * f k) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top k)]
  exact (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne

/-- Almost-sure polynomial lower bound for `minRate` under `ConditionI` via Borel–Cantelli. -/
theorem ae_eventually_minRate_ge_of_conditionI {μ : PMF ℕ} {r : ℕ → ℝ} {α β : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hI : ConditionI μ r α β) :
    ∀ᵐ R ∂disorderLaw μ r, ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ (-(1 / α)) ≤ minRate r N R := by
  obtain ⟨hα, _, hsum_neg, _⟩ := conditionI_iff.mp hI
  have hbc := ae_eventually_notMem_eval_of_summable
    (S := fun i ↦ Iio ((i + 1 : ℝ) ^ (-(1 / α)))) (fun _ ↦ measurableSet_Iio)
    (fun k ↦ Real.rpow_nonneg (hr_pos k).le (-α)) hsum_neg fun k i (hlt : r k < _) ↦ by
      have h1 := Real.rpow_le_rpow_of_nonpos (hr_pos k) hlt.le (neg_nonpos.mpr hα.le)
      rwa [← Real.rpow_mul (by positivity), show -(1 / α) * (-α) = 1 by field_simp [hα.ne'],
        Real.rpow_one] at h1
  filter_upwards [hbc, ae_mem_range_disorderLaw μ r] with R hR hrange
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hR
  set M₀ : ℕ := max N₀ 1
  have hM₀_pos : 1 ≤ M₀ := le_max_right N₀ 1
  set c : ℝ := min (minRate r M₀ R) 1
  have hc_pos : 0 < c := lt_min (minRate_pos hr_pos hM₀_pos fun i _ ↦ hrange i) zero_lt_one
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [eventually_ge_atTop M₀] with N hN
  have hN1 : 1 ≤ N := hM₀_pos.trans hN
  rw [minRate_eq_inf_range hN1 (fun i _ ↦ hrange i), Finset.le_inf'_iff]
  intro i hi
  have hi_lt : i < N := Finset.mem_range.mp hi
  by_cases hiN₀ : N₀ ≤ i
  · have hge : (i + 1 : ℝ) ^ (-(1 / α)) ≤ R i := not_lt.mp (hN₀ i hiN₀)
    have hrpow : (N : ℝ) ^ (-(1 / α)) ≤ (i + 1 : ℝ) ^ (-(1 / α)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hi_lt)
        (neg_nonpos.mpr (by positivity))
    calc c * (N : ℝ) ^ (-(1 / α))
        ≤ 1 * (N : ℝ) ^ (-(1 / α)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ ≤ R i := by linarith
  · have hiM₀ : i < M₀ := lt_of_lt_of_le (lt_of_not_ge hiN₀) (le_max_left _ _)
    have hNpow : (N : ℝ) ^ (-(1 / α)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1)
        (neg_nonpos.mpr (by positivity))
    calc c * (N : ℝ) ^ (-(1 / α)) ≤ c * 1 := mul_le_mul_of_nonneg_left hNpow hc_pos.le
      _ ≤ R i := by linarith [min_le_left (minRate r M₀ R) 1, minRate_le_apply hiM₀ (hrange i)]

/-- Almost-sure polynomial upper bound for `maxRate` under `ConditionI` via Borel–Cantelli. -/
theorem ae_eventually_maxRate_le_of_conditionI {μ : PMF ℕ} {r : ℕ → ℝ} {α β : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hI : ConditionI μ r α β) :
    ∀ᵐ R ∂disorderLaw μ r, ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      maxRate r N R ≤ C * (N : ℝ) ^ (1 / β) := by
  obtain ⟨_, hβ, _, hsum_pos⟩ := conditionI_iff.mp hI
  have hbc := ae_eventually_notMem_eval_of_summable
    (S := fun i ↦ Ioi ((i + 1 : ℝ) ^ (1 / β))) (fun _ ↦ measurableSet_Ioi)
    (fun k ↦ Real.rpow_nonneg (hr_pos k).le β) hsum_pos fun k i (hlt : _ < r k) ↦ by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlt.le hβ.le
      rwa [← Real.rpow_mul (by positivity), show (1 / β) * β = 1 by field_simp [hβ.ne'],
        Real.rpow_one] at h1
  filter_upwards [hbc, ae_mem_range_disorderLaw μ r] with R hR hrange
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hR
  set M₀ : ℕ := max N₀ 1
  have hM₀_pos : 1 ≤ M₀ := le_max_right N₀ 1
  set C : ℝ := max (maxRate r M₀ R) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop M₀] with N hN
  have hN1 : 1 ≤ N := hM₀_pos.trans hN
  rw [maxRate_eq_sup_range hN1 (fun i _ ↦ hrange i), Finset.sup'_le_iff]
  intro i hi
  have hi_lt : i < N := Finset.mem_range.mp hi
  by_cases hiN₀ : N₀ ≤ i
  · have hle : R i ≤ (i + 1 : ℝ) ^ (1 / β) := not_lt.mp (hN₀ i hiN₀)
    have hrpow : (i + 1 : ℝ) ^ (1 / β) ≤ (N : ℝ) ^ (1 / β) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi_lt) (by positivity)
    calc R i ≤ 1 * (N : ℝ) ^ (1 / β) := by linarith
      _ ≤ C * (N : ℝ) ^ (1 / β) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · have hiM₀ : i < M₀ := lt_of_lt_of_le (lt_of_not_ge hiN₀) (le_max_left _ _)
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / β) :=
      Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
    have hRi_le : R i ≤ C * 1 := by
      linarith [apply_le_maxRate hiM₀ (hrange i), le_max_left (maxRate r M₀ R) 1]
    exact hRi_le.trans (mul_le_mul_of_nonneg_left hNpow hC_pos.le)

/-- Almost-sure polynomial growth bound via dyadic Borel–Cantelli for any monotone nonnegative
measurable functional with a polynomial Lebesgue-integral bound. -/
theorem ae_eventually_le_rpow_of_mono_lintegral {μ : PMF ℕ} {r : ℕ → ℝ}
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf_meas : ∀ N, Measurable (f N))
    (hf_mono : ∀ {N₁ N₂}, N₁ ≤ N₂ → ∀ R, f N₁ R ≤ f N₂ R)
    {θ C η : ℝ} (hθ : 0 ≤ θ) (hC : 0 < C) (hη : 0 < η)
    (hE : ∀ N : ℕ, 1 ≤ N →
      ∫⁻ R, ENNReal.ofReal (f N R) ∂disorderLaw μ r ≤ ENNReal.ofReal (C * (N : ℝ) ^ θ)) :
    ∀ᵐ R ∂disorderLaw μ r, ∀ᶠ N : ℕ in atTop, f N R ≤ (N : ℝ) ^ (θ + η) := by
  set s : ℕ → Set (ℕ → ℝ) := fun m ↦ {R | ((2 ^ m : ℕ) : ℝ) ^ (θ + η) < f (2 ^ (m + 1)) R}
  have hsum_meas : ∑' m : ℕ, disorderLaw μ r (s m) ≠ ⊤ := by
    have hgeom : Summable fun m : ℕ ↦ (C * (2 : ℝ) ^ θ) * ((2 : ℝ) ^ (-η)) ^ m :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη))).mul_left _
    have hle_m (m : ℕ) : disorderLaw μ r (s m) ≤
        ENNReal.ofReal ((C * (2 : ℝ) ^ θ) * ((2 : ℝ) ^ (-η)) ^ m) := by
      have hpos2m : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have ht_pos : 0 < ((2 ^ m : ℕ) : ℝ) ^ (θ + η) := Real.rpow_pos_of_pos hpos2m _
      have hsub : s m ⊆ {R | ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) ^ (θ + η)) ≤
          ENNReal.ofReal (f (2 ^ (m + 1)) R)} := fun _ hR ↦ ENNReal.ofReal_le_ofReal (le_of_lt hR)
      have h1 : ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) ^ (θ + η)) * disorderLaw μ r (s m) ≤
          ENNReal.ofReal (C * ((2 ^ (m + 1) : ℕ) : ℝ) ^ θ) :=
        (mul_le_mul_right (measure_mono hsub) _).trans
          ((mul_meas_ge_le_lintegral (hf_meas (2 ^ (m + 1))).ennreal_ofReal _).trans
            (hE (2 ^ (m + 1)) (Nat.one_le_pow _ _ (by omega))))
      have hdiv : disorderLaw μ r (s m) ≤
          ENNReal.ofReal (C * ((2 ^ (m + 1) : ℕ) : ℝ) ^ θ) /
            ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) ^ (θ + η)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact h1)
      refine hdiv.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos ht_pos]
      congr 1
      rw [show ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 ^ m : ℕ) : ℝ) by push_cast; ring,
        Real.mul_rpow two_pos.le hpos2m.le, Real.rpow_add hpos2m]
      have hpowη : (((2 ^ m : ℕ) : ℝ) ^ η)⁻¹ = ((2 : ℝ) ^ (-η)) ^ m := by
        rw [← Real.rpow_neg hpos2m.le, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
      rw [← hpowη]; field_simp [(Real.rpow_pos_of_pos hpos2m θ).ne']
    have hbound : ∑' m : ℕ, disorderLaw μ r (s m) ≤
        ENNReal.ofReal (∑' m : ℕ, (C * (2 : ℝ) ^ θ) * ((2 : ℝ) ^ (-η)) ^ m) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity)
        (pow_nonneg (Real.rpow_nonneg two_pos.le _) m)) hgeom]
      exact tsum_le_tsum hle_m
    exact (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hsum_meas] with R hR
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hR
  filter_upwards [eventually_ge_atTop (2 ^ m₀)] with N hN
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hN
  set m : ℕ := Nat.log 2 N
  have hstep : f (2 ^ (m + 1)) R ≤ ((2 ^ m : ℕ) : ℝ) ^ (θ + η) :=
    not_lt.mp (show ¬ _ < f (2 ^ (m + 1)) R from hm₀ m (Nat.le_log_of_pow_le one_lt_two hN))
  calc f N R ≤ f (2 ^ (m + 1)) R := hf_mono (Nat.lt_pow_succ_log_self one_lt_two N).le R
    _ ≤ ((2 ^ m : ℕ) : ℝ) ^ (θ + η) := hstep
    _ ≤ (N : ℝ) ^ (θ + η) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 hNpos.ne') (by linarith)

/-- Almost-sure polynomial growth bound for `|activeSupport r N R|` from an expectation bound
`E[Z_N] ≤ C * N ^ θ`. -/
theorem ae_eventually_card_activeSupport_le_of_expectation_bound {μ : PMF ℕ} {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) {θ C η : ℝ} (hθ : 0 ≤ θ) (hC : 0 < C) (hη : 0 < η)
    (hE : ∀ N : ℕ, 1 ≤ N →
      ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≤ C * (N : ℝ) ^ θ) :
    ∀ᵐ R ∂disorderLaw μ r, ∀ᶠ N : ℕ in atTop,
      ((activeSupport r N R).card : ℝ) ≤ (N : ℝ) ^ (θ + η) := by
  have hmeas (N : ℕ) : Measurable fun R : ℕ → ℝ ↦ ((activeSupport r N R).card : ℝ) := by
    simpa using measurable_sum_activeSupport hr_inj (fun _ : ℕ ↦ zero_le_one) N
  refine ae_eventually_le_rpow_of_mono_lintegral hmeas
    (fun hle R ↦ by exact_mod_cast Finset.card_le_card (activeSupport_mono r hle R)) hθ hC hη
    fun N hN ↦ ?_
  have hEN := hE N hN
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (hmeas N).aestronglyMeasurable] at hEN
  have hfin : ∫⁻ R, ENNReal.ofReal ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≠ ⊤ := by
    refine (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (N : ℝ)))).ne
    calc ∫⁻ R, ENNReal.ofReal ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r
        ≤ ∫⁻ _R, ENNReal.ofReal (N : ℝ) ∂disorderLaw μ r :=
          lintegral_mono fun R ↦ ENNReal.ofReal_le_ofReal
            (Nat.cast_le.mpr (card_activeSupport_le r N R))
      _ = ENNReal.ofReal (N : ℝ) := by rw [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hEN

private lemma assumptionOne_of_conditionI_and_card_bound {μ : PMF ℕ} {r : ℕ → ℝ}
    {α β θ C : ℝ} (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hθ : 0 ≤ θ) (hC : 0 < C)
    (hE : ∀ N : ℕ, 1 ≤ N →
      ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≤ C * (N : ℝ) ^ θ)
    (hpar : 2 * θ + 1 / β < 1 - 3 / α) : AssumptionOne μ r := by
  obtain ⟨hα, hβ, hsum_neg, _⟩ := conditionI_iff.mp hI
  have hα_gt1 : 1 < α := by
    have h3α_lt1 : 3 / α < 1 := by linarith [one_div_pos.mpr hβ]
    linarith [(div_lt_one hα).mp h3α_lt1]
  have hsum_inv : Summable fun k ↦ (μ k).toReal * (r k)⁻¹ := by
    refine (hsum_neg.add (hasSum_pmf_toReal' μ).summable).of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le)) fun k ↦ ?_
    by_cases hr1 : r k ≤ 1
    · have hle : (r k)⁻¹ ≤ (r k) ^ (-α) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hr1 (by linarith)
      linarith [mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := μ k)),
        ENNReal.toReal_nonneg (a := μ k)]
    · linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (lt_of_not_ge hr1).le)
        (ENNReal.toReal_nonneg (a := μ k)),
        mul_nonneg (ENNReal.toReal_nonneg (a := μ k)) (Real.rpow_nonneg (hr_pos k).le (-α))]
  rw [assumptionOne_iff]
  refine ⟨hr_pos, hr_inj, hsum_inv, ?_⟩
  set gap : ℝ := (1 - 3 / α) - (2 * θ + 1 / β)
  have hgap : 0 < gap := by simp only [gap]; linarith
  set η : ℝ := gap / 4
  filter_upwards [ae_mem_range_disorderLaw μ r,
    ae_eventually_minRate_ge_of_conditionI hr_pos hI,
    ae_eventually_maxRate_le_of_conditionI hr_pos hI,
    ae_eventually_card_activeSupport_le_of_expectation_bound hr_inj hθ hC (by positivity : 0 < η)
      hE] with R hrange ⟨c, hc, hmin⟩ ⟨K, hK, hmax⟩ hcard
  have hupper : ∀ᶠ N : ℕ in atTop,
      assumptionRatio r N R ≤ (K / c ^ 3) * (N : ℝ) ^ (-(gap / 2)) := by
    filter_upwards [eventually_ge_atTop 1, hmin, hmax, hcard] with N hN hminN hmaxN hcardN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    obtain ⟨k₀, hk₀⟩ := activeSupport_nonempty hN (fun i _ ↦ hrange i)
    have hnum : ((activeSupport r N R).card : ℝ) ^ 2 * maxRate r N R ≤
        ((N : ℝ) ^ (θ + η)) ^ 2 * (K * (N : ℝ) ^ (1 / β)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardN 2) hmaxN
        ((hr_pos k₀).le.trans (le_maxRate hk₀)) (sq_nonneg _)
    have hden_pos : 0 < (N : ℝ) * (c * (N : ℝ) ^ (-(1 / α))) ^ 3 :=
      mul_pos hNpos (pow_pos (mul_pos hc (Real.rpow_pos_of_pos hNpos _)) 3)
    have hden : (N : ℝ) * (c * (N : ℝ) ^ (-(1 / α))) ^ 3 ≤ (N : ℝ) * (minRate r N R) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hc.le (Real.rpow_nonneg hNpos.le _)) hminN 3) hNpos.le
    calc assumptionRatio r N R
        ≤ ((N : ℝ) ^ (θ + η)) ^ 2 * (K * (N : ℝ) ^ (1 / β)) /
            ((N : ℝ) * (c * (N : ℝ) ^ (-(1 / α))) ^ 3) :=
          (assumptionRatio_le_card_sq_mul_maxRate hr_pos hN (fun i _ ↦ hrange i)).trans
            (div_le_div₀ (by positivity) hnum hden_pos hden)
      _ = (K / c ^ 3) * (N : ℝ) ^ (-(gap / 2)) := by
        have hp2 : ((N : ℝ) ^ (θ + η)) ^ 2 = (N : ℝ) ^ (2 * (θ + η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; push_cast; ring_nf
        have hp3 : ((N : ℝ) ^ (-(1 / α))) ^ 3 = (N : ℝ) ^ (-(3 / α)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; push_cast; ring_nf
        have h1add : (N : ℝ) * (N : ℝ) ^ (-(3 / α)) = (N : ℝ) ^ (1 - 3 / α) := by
          rw [show (1 : ℝ) - 3 / α = 1 + -(3 / α) by ring, Real.rpow_add hNpos, Real.rpow_one]
        rw [hp2, mul_pow, hp3]
        have hcomb : (N : ℝ) ^ (2 * (θ + η)) * (N : ℝ) ^ (1 / β) /
            ((N : ℝ) * (N : ℝ) ^ (-(3 / α))) = (N : ℝ) ^ (-(gap / 2)) := by
          rw [← Real.rpow_add hNpos, h1add, ← Real.rpow_sub hNpos]
          congr 1; simp only [gap, η]; ring
        rw [show (N : ℝ) ^ (2 * (θ + η)) * (K * (N : ℝ) ^ (1 / β)) /
            ((N : ℝ) * (c ^ 3 * (N : ℝ) ^ (-(3 / α)))) =
          (K / c ^ 3) * ((N : ℝ) ^ (2 * (θ + η)) * (N : ℝ) ^ (1 / β) /
            ((N : ℝ) * (N : ℝ) ^ (-(3 / α)))) by ring, hcomb]
  have hlower : ∀ᶠ N : ℕ in atTop, 0 ≤ assumptionRatio r N R := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [assumptionRatio_def]
    exact div_nonneg
      (mul_nonneg (sumRate_nonneg (fun k ↦ (hr_pos k).le) N R) (sumInvSqRate_nonneg r N R))
      (mul_nonneg (Nat.cast_nonneg N) (minRate_pos hr_pos hN (fun i _ ↦ hrange i)).le)
  have htend_rhs : Tendsto (fun N : ℕ ↦ (K / c ^ 3) * (N : ℝ) ^ (-(gap / 2))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(gap / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (half_pos hgap)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hrpow.const_mul (K / c ^ 3)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs hlower hupper

/-- Sufficient criterion for `AssumptionOne` under Conditions (I) and (II) with
`2 * max γ δ + 1 / β < 1 - 3 / α`. -/
theorem assumptionOne_of_conditionI_conditionII {μ : PMF ℕ} {r : ℕ → ℝ} {α β γ δ : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hII : ConditionII μ γ δ)
    (hpar : 2 * max γ δ + 1 / β < 1 - 3 / α) : AssumptionOne μ r := by
  obtain ⟨C, hC, hE⟩ := integral_card_activeSupport_le_of_conditionII hr_inj hII
  exact assumptionOne_of_conditionI_and_card_bound hr_pos hr_inj hI
    ((conditionII_iff.mp hII).1.1.le.trans (le_max_left γ δ)) hC hE hpar

/-- Sharp sufficient criterion for `AssumptionOne` under Conditions (I) and (III) with
`2 / χ + 1 / β < 1 - 3 / α`. -/
theorem assumptionOne_of_conditionI_conditionIII {μ : PMF ℕ} {r : ℕ → ℝ} {α β χ : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hIII : ConditionIII μ χ)
    (hpar : 2 / χ + 1 / β < 1 - 3 / α) : AssumptionOne μ r := by
  obtain ⟨C, hC, hE⟩ := integral_card_activeSupport_le_of_conditionIII hr_inj hIII
  have hχ : 1 < χ := (conditionIII_iff.mp hIII).1
  exact assumptionOne_of_conditionI_and_card_bound hr_pos hr_inj hI (by positivity) hC hE
    (by linarith [show 2 * (1 / χ) = 2 / χ by ring])

/-- Squared-exponent sufficient criterion for `AssumptionOne` under Conditions (I) and (III) with
`2 / (χ - 1) + 1 / β < 1 - 3 / α`, repairing the missing factor of `2` from `Z_N ^ 2`. -/
theorem assumptionOne_of_conditionI_conditionIII_squared {μ : PMF ℕ} {r : ℕ → ℝ} {α β χ : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hIII : ConditionIII μ χ)
    (hpar : 2 / (χ - 1) + 1 / β < 1 - 3 / α) : AssumptionOne μ r := by
  have hχ : 1 < χ := (conditionIII_iff.mp hIII).1
  have hlt : 2 / χ < 2 / (χ - 1) := div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  exact assumptionOne_of_conditionI_conditionIII hr_pos hr_inj hI hIII (by linarith)

end CorollaryTwoTwo

/-! ### 2. Examples 2.3(I) (geometric) and 2.3(II) (power-law / zeta) -/

section Examples

private lemma summable_zeta_weights {χ : ℝ} (hχ : 1 < χ) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ (-χ) := by
  simpa only [Nat.cast_zero, add_zero] using summable_shifted_rpow_neg hχ 0

private lemma tsum_ennreal_zeta_ne_zero (χ : ℝ) :
    (∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) ^ (-χ))) ≠ 0 := by
  refine ne_of_gt (lt_of_lt_of_le ?_
    (le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ) ^ (-χ))) 0))
  simp

private lemma tsum_ennreal_zeta_ne_top {χ : ℝ} (hχ : 1 < χ) :
    (∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) ^ (-χ))) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (by positivity) _)
    (summable_zeta_weights hχ)]
  exact ENNReal.ofReal_ne_top

/-- Power-law (Hurwitz–Riemann zeta) probability mass function on `ℕ` with weights proportional
to `(k + 1) ^ (-χ)` for `χ > 1`. -/
def zetaPMF (χ : ℝ) (hχ : 1 < χ) : PMF ℕ :=
  PMF.normalize (fun k : ℕ ↦ ENNReal.ofReal ((k + 1 : ℝ) ^ (-χ)))
    (tsum_ennreal_zeta_ne_zero χ) (tsum_ennreal_zeta_ne_top hχ)

/-- Explicit formula for `(zetaPMF χ hχ k).toReal`. -/
theorem zetaPMF_toReal (χ : ℝ) (hχ : 1 < χ) (k : ℕ) :
    (zetaPMF χ hχ k).toReal =
      (∑' j : ℕ, (j + 1 : ℝ) ^ (-χ))⁻¹ * (k + 1 : ℝ) ^ (-χ) := by
  rw [zetaPMF, PMF.normalize_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _), ENNReal.toReal_inv,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (by positivity) _)
      (summable_zeta_weights hχ),
    ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ Real.rpow_nonneg (by positivity) _), mul_comm]

private lemma tsum_zeta_weights_pos {χ : ℝ} (hχ : 1 < χ) :
    0 < ∑' j : ℕ, (j + 1 : ℝ) ^ (-χ) :=
  lt_of_lt_of_le (by simp)
    ((summable_zeta_weights hχ).le_tsum 0 fun j _ ↦ Real.rpow_nonneg (by positivity) _)

/-- `zetaPMF χ hχ` satisfies `ConditionIII` with exponent `χ`. -/
theorem conditionIII_zeta {χ : ℝ} (hχ : 1 < χ) : ConditionIII (zetaPMF χ hχ) χ := by
  rw [conditionIII_iff]
  set Z : ℝ := (∑' j : ℕ, (j + 1 : ℝ) ^ (-χ))⁻¹
  have hZ : 0 < Z := inv_pos.mpr (tsum_zeta_weights_pos hχ)
  refine ⟨hχ, Z, hZ, Z, hZ, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [zetaPMF_toReal]; exact ⟨le_rfl, le_rfl⟩

/-- `zetaPMF χ hχ` with linear rates `r k = k + 1` satisfies `ConditionI` for all `α > 0` and
`0 < β < χ - 1`. -/
theorem conditionI_zeta {χ α β : ℝ} (hχ : 1 < χ) (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β < χ - 1) :
    ConditionI (zetaPMF χ hχ) (fun k : ℕ ↦ (k + 1 : ℝ)) α β := by
  rw [conditionI_iff]
  set Z : ℝ := (∑' j : ℕ, (j + 1 : ℝ) ^ (-χ))⁻¹
  have hcomb (p : ℝ) (hp : 1 < χ - p) :
      Summable fun k : ℕ ↦ (zetaPMF χ hχ k).toReal * (k + 1 : ℝ) ^ p := by
    refine ((summable_zeta_weights hp).mul_left Z).congr fun k ↦ ?_
    rw [zetaPMF_toReal, mul_assoc, ← Real.rpow_add (by positivity : 0 < (k + 1 : ℝ)),
      show -χ + p = -(χ - p) by ring]
  exact ⟨hα, hβ0, hcomb (-α) (by linarith), hcomb β (by linarith)⟩

/-- Example 2.3(II): for all `χ > 3`, `zetaPMF χ` with linear rates `r k = k + 1` satisfies
`AssumptionOne`. -/
theorem assumptionOne_zeta {χ : ℝ} (hχ : 3 < χ) :
    AssumptionOne (zetaPMF χ (by linarith)) (fun k : ℕ ↦ (k + 1 : ℝ)) := by
  set hχ1 : 1 < χ := by linarith
  set μ : PMF ℕ := zetaPMF χ hχ1
  set r : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by simp only [r]; positivity
  have hr_inj : Function.Injective r := fun j k hjk ↦ by
    have : (j : ℝ) + 1 = (k : ℝ) + 1 := hjk
    exact_mod_cast add_right_cancel this
  have hI : ConditionI μ r 1 1 := conditionI_zeta hχ1 zero_lt_one zero_lt_one (by linarith)
  have hsum_inv : Summable fun k ↦ (μ k).toReal * (r k)⁻¹ := by
    refine (conditionI_iff.mp hI).2.2.1.congr fun k ↦ ?_
    rw [Real.rpow_neg_one]
  rw [assumptionOne_iff]
  refine ⟨hr_pos, hr_inj, hsum_inv, ?_⟩
  set Z : ℝ := (∑' j : ℕ, (j + 1 : ℝ) ^ (-χ))⁻¹
  have hZ : 0 < Z := inv_pos.mpr (tsum_zeta_weights_pos hχ1)
  have hχ2 : 1 < χ - 1 := by linarith
  set C : ℝ := 4 + Z * (χ - 2)⁻¹
  have hC_pos : 0 < C := add_pos (by norm_num) (mul_pos hZ (inv_pos.mpr (by linarith)))
  have hsum_meas (N : ℕ) : Measurable (fun R : ℕ → ℝ ↦ sumRate r N R) := by
    simp_rw [sumRate_def]; exact measurable_sum_activeSupport hr_inj (fun k ↦ (hr_pos k).le) N
  have h1sub_le (m k : ℕ) : 1 - (1 - (μ k).toReal) ^ m ≤ (m : ℝ) * (μ k).toReal := by
    induction m with
    | zero => simp
    | succ n ih =>
      have hp : (1 - (μ k).toReal) ^ n ≤ 1 :=
        pow_le_one₀ (by linarith [pmf_toReal_le_one' μ k])
          (by linarith [ENNReal.toReal_nonneg (a := μ k)])
      rw [show 1 - (1 - (μ k).toReal) ^ (n + 1) =
        (1 - (1 - (μ k).toReal) ^ n) + (1 - (μ k).toReal) ^ n * (μ k).toReal by ring,
        Nat.cast_succ]
      nlinarith [ENNReal.toReal_nonneg (a := μ k)]
  have hE_sum (N : ℕ) (hN : 1 ≤ N) :
      ∫⁻ R, ENNReal.ofReal (sumRate r N R) ∂disorderLaw μ r ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (2 / χ)) := by
    simp_rw [sumRate_def]
    rw [lintegral_sum_activeSupport μ hr_inj (fun k ↦ (hr_pos k).le) N]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / χ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    set M : ℕ := Nat.ceil ((N : ℝ) ^ (1 / χ))
    have hM_ge : (N : ℝ) ^ (1 / χ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_ge1 : 1 ≤ M := by exact_mod_cast hNpow_ge1.trans hM_ge
    have hM_le : (M : ℝ) ≤ 2 * (N : ℝ) ^ (1 / χ) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ (1 / χ) by positivity)]
    have h1sub_nn (k : ℕ) : 0 ≤ 1 - (1 - (μ k).toReal) ^ N := by
      linarith [pow_le_one₀ (by linarith [pmf_toReal_le_one' μ k] : 0 ≤ 1 - (μ k).toReal)
        (by linarith [ENNReal.toReal_nonneg (a := μ k)] : 1 - (μ k).toReal ≤ 1) (n := N)]
    have hsum_term : Summable fun k : ℕ ↦ r k * (1 - (1 - (μ k).toReal) ^ N) := by
      refine (((conditionI_iff.mp hI).2.2.2).mul_left (N : ℝ)).of_nonneg_of_le
        (fun k ↦ mul_nonneg (hr_pos k).le (h1sub_nn k)) fun k ↦ ?_
      rw [Real.rpow_one]
      calc r k * (1 - (1 - (μ k).toReal) ^ N) ≤ r k * ((N : ℝ) * (μ k).toReal) :=
            mul_le_mul_of_nonneg_left (h1sub_le N k) (hr_pos k).le
        _ = (N : ℝ) * ((μ k).toReal * r k) := by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hr_pos k).le (h1sub_nn k)) hsum_term]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hsum_term.sum_add_tsum_nat_add M]
    have hhead : ∑ k ∈ Finset.range M, r k * (1 - (1 - (μ k).toReal) ^ N) ≤
        4 * (N : ℝ) ^ (2 / χ) := by
      calc ∑ k ∈ Finset.range M, r k * (1 - (1 - (μ k).toReal) ^ N)
          ≤ ∑ _k ∈ Finset.range M, (M : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            have hkM : r k ≤ (M : ℝ) := by
              simp only [r]; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
            have hle1 : 1 - (1 - (μ k).toReal) ^ N ≤ 1 := by
              have hbase : 0 ≤ 1 - (μ k).toReal := by linarith [pmf_toReal_le_one' μ k]
              linarith [pow_nonneg hbase N]
            nlinarith [hr_pos k, h1sub_nn k]
        _ = (M : ℝ) ^ 2 := by simp [sq]
        _ ≤ (2 * (N : ℝ) ^ (1 / χ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        _ = 4 * (N : ℝ) ^ (2 / χ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / χ)), ← Real.rpow_mul hNpos.le]
          norm_num; ring_nf
    have hpt (k : ℕ) : r (k + M) * (1 - (1 - (μ (k + M)).toReal) ^ N) ≤
        (N : ℝ) * Z * (k + M + 1 : ℝ) ^ (-(χ - 1)) := by
      have hpos : (0 : ℝ) < (k + M + 1 : ℝ) := by positivity
      calc r (k + M) * (1 - (1 - (μ (k + M)).toReal) ^ N)
          ≤ r (k + M) * ((N : ℝ) * (μ (k + M)).toReal) :=
            mul_le_mul_of_nonneg_left (h1sub_le N (k + M)) (hr_pos _).le
        _ = (N : ℝ) * Z * ((k + M + 1 : ℝ) ^ (1 : ℝ) * (k + M + 1 : ℝ) ^ (-χ)) := by
          simp only [r, μ, zetaPMF_toReal χ hχ1, Real.rpow_one]; push_cast; ring
        _ = (N : ℝ) * Z * (k + M + 1 : ℝ) ^ (-(χ - 1)) := by
          rw [← Real.rpow_add hpos, show (1 : ℝ) + -χ = -(χ - 1) by ring]
    have hM_rpow : (M : ℝ) ^ (1 - (χ - 1)) ≤ (N : ℝ) ^ (2 / χ - 1) := by
      calc (M : ℝ) ^ (1 - (χ - 1)) ≤ ((N : ℝ) ^ (1 / χ)) ^ (1 - (χ - 1)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge (by linarith)
        _ = (N : ℝ) ^ (2 / χ - 1) := by
          rw [← Real.rpow_mul hNpos.le]; congr 1; field_simp [show χ ≠ 0 by linarith]; ring
    have htail : ∑' k : ℕ, r (k + M) * (1 - (1 - (μ (k + M)).toReal) ^ N) ≤
        Z * (χ - 2)⁻¹ * (N : ℝ) ^ (2 / χ) := by
      calc ∑' k : ℕ, r (k + M) * (1 - (1 - (μ (k + M)).toReal) ^ N)
          ≤ (N : ℝ) * Z * ∑' k : ℕ, (k + M + 1 : ℝ) ^ (-(χ - 1)) :=
            ((hsum_term.comp_injective (add_left_injective M)).tsum_le_tsum hpt
              ((summable_shifted_rpow_neg hχ2 M).mul_left ((N : ℝ) * Z))).trans_eq tsum_mul_left
        _ ≤ (N : ℝ) * Z * ((χ - 1 - 1)⁻¹ * (N : ℝ) ^ (2 / χ - 1)) :=
          mul_le_mul_of_nonneg_left ((pseries_tail_le hχ2 hM_ge1).trans
            (mul_le_mul_of_nonneg_left hM_rpow (inv_nonneg.mpr (by linarith)))) (by positivity)
        _ = Z * (χ - 2)⁻¹ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 / χ - 1)) := by
          rw [Real.rpow_one, show χ - 1 - 1 = χ - 2 by ring]; ring
        _ = Z * (χ - 2)⁻¹ * (N : ℝ) ^ (2 / χ) := by rw [← Real.rpow_add hNpos, add_sub_cancel]
    simp only [C]; linarith
  have h2χ_lt1 : 2 / χ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set η : ℝ := (1 - 2 / χ) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hinv_sq_sum : Summable fun k : ℕ ↦ (r k)⁻¹ ^ 2 := by
    refine (summable_zeta_weights (χ := 2) one_lt_two).congr fun k ↦ ?_
    simp only [r, ← Real.rpow_natCast, ← Real.rpow_neg_one,
      ← Real.rpow_mul (by positivity : 0 ≤ (k + 1 : ℝ))]
    norm_num
  set S₂ : ℝ := ∑' k : ℕ, (r k)⁻¹ ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ sq_nonneg _
  filter_upwards [ae_mem_range_disorderLaw μ r,
    ae_eventually_le_rpow_of_mono_lintegral hsum_meas
      (fun hle R ↦ sumRate_mono (fun k ↦ (hr_pos k).le) hle R)
      (by positivity : 0 ≤ 2 / χ) hC_pos hη hE_sum] with R hrange hsum_ev
  have hupper : ∀ᶠ N : ℕ in atTop, assumptionRatio r N R ≤ S₂ * (N : ℝ) ^ (-η) := by
    filter_upwards [eventually_ge_atTop 1, hsum_ev] with N hN hsumN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmin_ge1 : 1 ≤ minRate r N R := by
      rw [minRate_eq_inf_range hN (fun i _ ↦ hrange i), Finset.le_inf'_iff]
      intro i _; obtain ⟨k, hk⟩ := hrange i
      rw [← hk]; simp only [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_le : sumInvSqRate r N R ≤ S₂ := by
      rw [sumInvSqRate_def]
      exact hinv_sq_sum.sum_le_tsum (activeSupport r N R) fun _ _ ↦ sq_nonneg _
    rw [assumptionRatio_def]
    calc (sumRate r N R * sumInvSqRate r N R) / ((N : ℝ) * minRate r N R)
        ≤ ((N : ℝ) ^ (2 / χ + η) * S₂) / ((N : ℝ) * 1) :=
          div_le_div₀ (mul_nonneg (Real.rpow_nonneg hNpos.le _) hS₂_nn)
            (mul_le_mul hsumN hinv_le (sumInvSqRate_nonneg r N R) (Real.rpow_nonneg hNpos.le _))
            (by positivity) (mul_le_mul_of_nonneg_left hmin_ge1 hNpos.le)
      _ = S₂ * ((N : ℝ) ^ (2 / χ + η) / (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = S₂ * (N : ℝ) ^ (-η) := by
        rw [← Real.rpow_sub hNpos]; congr 2; simp only [η]; ring
  have hlower : ∀ᶠ N : ℕ in atTop, 0 ≤ assumptionRatio r N R := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [assumptionRatio_def]
    exact div_nonneg
      (mul_nonneg (sumRate_nonneg (fun k ↦ (hr_pos k).le) N R) (sumInvSqRate_nonneg r N R))
      (mul_nonneg (Nat.cast_nonneg N) (minRate_pos hr_pos hN (fun i _ ↦ hrange i)).le)
  have htend : Tendsto (fun N : ℕ ↦ S₂ * (N : ℝ) ^ (-η)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-η)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hrpow.const_mul S₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend hlower hupper

/-- Geometric probability mass function on `ℕ` with parameter `p ∈ (0, 1)`, assigning mass
`p * (1 - p) ^ k` to `k : ℕ`. -/
def geometricPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (p * (1 - p) ^ k), by
    have hsum : HasSum (fun k : ℕ ↦ p * (1 - p) ^ k) 1 := by
      simpa only [mul_inv_cancel₀ hp0.ne', sub_sub_cancel] using
        (hasSum_geometric_of_lt_one (by linarith) (by linarith : 1 - p < 1)).mul_left p
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg hp0.le (pow_nonneg (by linarith) k)) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]⟩

/-- Explicit formula for `(geometricPMF p hp0 hp1 k).toReal`. -/
@[simp]
theorem geometricPMF_toReal (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    (geometricPMF p hp0 hp1 k).toReal = p * (1 - p) ^ k :=
  ENNReal.toReal_ofReal (mul_nonneg hp0.le (pow_nonneg (by linarith) k))

/-- `geometricPMF p hp0 hp1` with linear rates `r k = k + 1` satisfies `ConditionI` for all
`α, β > 0`. -/
theorem conditionI_geometric {p α β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) (hβ : 0 < β) :
    ConditionI (geometricPMF p hp0 hp1) (fun k : ℕ ↦ (k + 1 : ℝ)) α β := by
  rw [conditionI_iff]
  have hneg : Summable fun k : ℕ ↦
      (geometricPMF p hp0 hp1 k).toReal * (k + 1 : ℝ) ^ (-α) := by
    refine (hasSum_pmf_toReal' (geometricPMF p hp0 hp1)).summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _)) fun k ↦ ?_
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith))
  have hpos : Summable fun k : ℕ ↦
      (geometricPMF p hp0 hp1 k).toReal * (k + 1 : ℝ) ^ β := by
    set m : ℕ := Nat.ceil β
    have hgeom_pow : ∀ d : ℕ, Summable fun k : ℕ ↦ (k : ℝ) ^ d * (1 - p) ^ k := fun d ↦
      summable_pow_mul_geometric_of_norm_lt_one d
        (by rw [Real.norm_of_nonneg (by linarith)]; linarith)
    have hshift : Summable fun k : ℕ ↦ p * ((2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) * (1 - p) ^ k) := by
      have h1 : Summable fun k : ℕ ↦ ((k : ℝ) ^ m + 1) * (1 - p) ^ k :=
        ((hgeom_pow m).add
          (summable_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith))).congr
          fun k ↦ by ring
      exact ((h1.mul_left ((2 : ℝ) ^ m)).mul_left p).congr fun k ↦ by ring
    refine hshift.of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _)) fun k ↦ ?_
    rw [geometricPMF_toReal]
    have hrpow_le : (k + 1 : ℝ) ^ β ≤ (2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) := by
      calc (k + 1 : ℝ) ^ β ≤ (k + 1 : ℝ) ^ (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (Nat.le_ceil β)
        _ = (k + 1 : ℝ) ^ m := Real.rpow_natCast _ m
        _ ≤ (2 * max (k : ℝ) 1) ^ m := pow_le_pow_left₀ (by positivity)
            (by linarith [le_max_left (k : ℝ) 1, le_max_right (k : ℝ) 1]) m
        _ ≤ (2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hk1 : (k : ℝ) ≤ 1
          · rw [max_eq_right hk1, one_pow]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) m]
          · rw [max_eq_left (le_of_not_ge hk1)]; linarith
    calc p * (1 - p) ^ k * (k + 1 : ℝ) ^ β
        ≤ p * (1 - p) ^ k * ((2 : ℝ) ^ m * ((k : ℝ) ^ m + 1)) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hp0.le (pow_nonneg (by linarith) k))
      _ = p * ((2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) * (1 - p) ^ k) := by ring
  exact ⟨hα, hβ, hneg, hpos⟩

/-- `geometricPMF p hp0 hp1` satisfies `ConditionII` for all `γ, δ ∈ (0, 1]`. -/
theorem conditionII_geometric {p γ δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    ConditionII (geometricPMF p hp0 hp1) γ δ := by
  rw [conditionII_iff]
  have hsum_γ : Summable fun k : ℕ ↦ p ^ γ * ((1 - p) ^ γ) ^ k :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (by linarith) γ)
      (Real.rpow_lt_one (by linarith) (by linarith) hγ.1)).mul_left _
  have hsum_δ : Summable fun k : ℕ ↦ p ^ δ * ((1 - p) ^ δ) ^ k :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (by linarith) δ)
      (Real.rpow_lt_one (by linarith) (by linarith) hδ.1)).mul_left _
  refine ⟨hγ, hδ, ⟨∑' k : ℕ, p ^ γ * ((1 - p) ^ γ) ^ k, ?_⟩,
    ⟨∑' k : ℕ, p ^ δ * ((1 - p) ^ δ) ^ k, ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsum1 : Summable fun k : ℕ ↦
        if (geometricPMF p hp0 hp1 k).toReal ≤ ε then (geometricPMF p hp0 hp1 k).toReal else 0 :=
      (hasSum_pmf_toReal' (geometricPMF p hp0 hp1)).summable.of_nonneg_of_le
        (fun _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl])
        (fun _ ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
    rw [← tsum_mul_left]
    refine (hsum1.mul_left _).tsum_le_tsum (fun k ↦ ?_) hsum_γ
    by_cases hle : (geometricPMF p hp0 hp1 k).toReal ≤ ε
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, geometricPMF_toReal]
      set u : ℝ := p * (1 - p) ^ k
      have hu_pos : 0 < u := mul_pos hp0 (pow_pos (by linarith) k)
      have hu_le : u ≤ ε := by simpa [u] using hle
      have hsplit : u = u ^ (1 - γ) * u ^ γ := by
        rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
      have hu1 : u ^ (1 - γ) ≤ ε ^ (1 - γ) :=
        Real.rpow_le_rpow hu_pos.le hu_le (sub_nonneg.mpr hγ.2)
      have huγ : u ^ γ = p ^ γ * ((1 - p) ^ γ) ^ k := by
        simp only [u]
        rw [Real.mul_rpow hp0.le (pow_nonneg (by linarith) k), ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith), mul_comm (k : ℝ) γ, Real.rpow_mul (by linarith),
          Real.rpow_natCast]
      calc ε ^ (-(1 - γ)) * u
          = ε ^ (-(1 - γ)) * (u ^ (1 - γ) * u ^ γ) := by rw [← hsplit]
        _ ≤ ε ^ (-(1 - γ)) * (ε ^ (1 - γ) * u ^ γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu1 (Real.rpow_nonneg hu_pos.le _))
            (Real.rpow_nonneg hε.le _)
        _ = u ^ γ := by
          rw [← mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
        _ = p ^ γ * ((1 - p) ^ γ) ^ k := huγ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, mul_zero]; positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpt (k : ℕ) : ε ^ δ * (if ε < (geometricPMF p hp0 hp1 k).toReal then (1 : ℝ) else 0) ≤
        p ^ δ * ((1 - p) ^ δ) ^ k := by
      by_cases hgt : ε < (geometricPMF p hp0 hp1 k).toReal
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, mul_one]
        rw [geometricPMF_toReal] at hgt
        calc ε ^ δ ≤ (p * (1 - p) ^ k) ^ δ := Real.rpow_le_rpow hε.le hgt.le hδ.1.le
          _ = p ^ δ * ((1 - p) ^ δ) ^ k := by
            rw [Real.mul_rpow hp0.le (pow_nonneg (by linarith) k), ← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith), mul_comm (k : ℝ) δ, Real.rpow_mul (by linarith),
              Real.rpow_natCast]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, mul_zero]; positivity
    have hsum2 : Summable fun k : ℕ ↦
        ε ^ δ * (if ε < (geometricPMF p hp0 hp1 k).toReal then (1 : ℝ) else 0) :=
      hsum_δ.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.rpow_nonneg hε.le _)
        (by split_ifs; exacts [zero_le_one, le_rfl])) hpt
    rw [← tsum_mul_left]
    exact hsum2.tsum_le_tsum hpt hsum_δ

/-- Example 2.3(I): for all `p ∈ (0, 1)`, `geometricPMF p hp0 hp1` with linear rates `r k = k + 1`
satisfies `AssumptionOne`. -/
theorem assumptionOne_geometric {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    AssumptionOne (geometricPMF p hp0 hp1) (fun k : ℕ ↦ (k + 1 : ℝ)) := by
  have hr_pos : ∀ k : ℕ, 0 < (k + 1 : ℝ) := fun _ ↦ by positivity
  have hr_inj : Function.Injective (fun k : ℕ ↦ (k + 1 : ℝ)) := fun j k hjk ↦ by
    have : (j : ℝ) + 1 = (k : ℝ) + 1 := hjk
    exact_mod_cast add_right_cancel this
  exact assumptionOne_of_conditionI_conditionII hr_pos hr_inj
    (conditionI_geometric hp0 hp1 (α := 8) (β := 8) (by norm_num) (by norm_num))
    (conditionII_geometric hp0 hp1 (γ := 1 / 8) (δ := 1 / 8)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    (by norm_num)

end Examples

/-! ### 3. Counterexample to the un-squared exponent in `arXiv:2402.01333v2` eq. (2.25) -/

section Counterexample

private def ceRate (a : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 + (2 : ℝ) ^ (-((k / 2 : ℕ) + 1 : ℝ))
  else ((k / 2 : ℕ) + 2 : ℝ) ^ (-a)

private lemma ceRate_even (a : ℝ) (m : ℕ) :
    ceRate a (2 * m) = 1 + (2 : ℝ) ^ (-(m + 1 : ℝ)) := by
  simp [ceRate, Nat.mul_div_right _ two_pos]

private lemma ceRate_odd (a : ℝ) (m : ℕ) :
    ceRate a (2 * m + 1) = (m + 2 : ℝ) ^ (-a) := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [ceRate, hmod, hdiv]

private lemma ceRate_pos_and_bounds {a : ℝ} (ha : 0 < a) :
    (∀ k, 0 < ceRate a k) ∧ (∀ k, ceRate a k ≤ 2) ∧ Function.Injective (ceRate a) := by
  have heven_gt1 (m : ℕ) : 1 < ceRate a (2 * m) := by
    rw [ceRate_even]; linarith [Real.rpow_pos_of_pos two_pos (-(m + 1 : ℝ))]
  have hodd_lt1 (m : ℕ) : ceRate a (2 * m + 1) < 1 := by
    rw [ceRate_odd]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (neg_lt_zero.mpr ha)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · linarith [heven_gt1 m]
    · rw [ceRate_odd]; exact Real.rpow_pos_of_pos (by positivity) _
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [ceRate_even]
      have hle : (2 : ℝ) ^ (-(m + 1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    · linarith [hodd_lt1 m]
  · rcases Nat.even_or_odd' j with ⟨m₁, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' k with ⟨m₂, rfl | rfl⟩
    · rw [ceRate_even, ceRate_even] at hjk
      have heq : (2 : ℝ) ^ (-(m₁ + 1 : ℝ)) = (2 : ℝ) ^ (-(m₂ + 1 : ℝ)) := by linarith
      have hinj := StrictMono.injective (Real.strictMono_rpow_of_base_gt_one one_lt_two) heq
      have hm : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact congrArg (2 * ·) (Nat.cast_injective hm)
    · exfalso; linarith [heven_gt1 m₁, hodd_lt1 m₂]
    · exfalso; linarith [hodd_lt1 m₁, heven_gt1 m₂]
    · rw [ceRate_odd, ceRate_odd] at hjk
      have h1 := congrArg (fun x : ℝ ↦ x ^ (-a)⁻¹) hjk
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (neg_ne_zero.mpr ha.ne'), Real.rpow_one, Real.rpow_one] at h1
      have hm : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
      exact congrArg (fun m ↦ 2 * m + 1) (Nat.cast_injective hm)

private lemma tsum_ennreal_ne_top_of_eventually_le {a : ℕ → ℝ≥0∞} (ha : ∀ j, a j < ⊤)
    {b : ℕ → ℝ} (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : Summable b) {J : ℕ}
    (hle : ∀ j, J ≤ j → a j ≤ ENNReal.ofReal (b j)) : ∑' j, a j ≠ ⊤ := by
  have hbound : ∑' j : ℕ, a j ≤
      (∑ j ∈ Finset.range J, a j) + ENNReal.ofReal (∑' j : ℕ, b j) := by
    have hf : ∑ j ∈ Finset.range J, a j = ∑' j : ℕ, if j < J then a j else 0 :=
      (Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h).symm).trans
        (tsum_eq_sum (s := Finset.range J) fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hj).symm
    rw [hf, ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum, ← tsum_add]
    refine tsum_le_tsum fun j ↦ ?_
    by_cases hj : j < J
    · simp only [hj, ite_true]; exact self_le_add_right _ _
    · simp only [hj, ite_false, zero_add]; exact hle j (not_lt.mp hj)
  exact (lt_of_le_of_lt hbound
    (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun j _ ↦ ha j, ENNReal.ofReal_lt_top⟩)).ne

private lemma disorderLaw_notMem_activeSupport_pair (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    disorderLaw μ r {R | k₁ ∉ activeSupport r N R ∧ k₂ ∉ activeSupport r N R} ≤
      ENNReal.ofReal (((1 - (μ k₁).toReal) * (1 - (μ k₂).toReal)) ^ N) := by
  have hset : {R : ℕ → ℝ | k₁ ∉ activeSupport r N R ∧ k₂ ∉ activeSupport r N R} =
      Set.pi (Finset.range N : Set ℕ) fun _ ↦ ({r k₁, r k₂}ᶜ : Set ℝ) := by
    ext R
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_compl_iff,
      mem_insert_iff, mem_singleton_iff, not_or, mem_activeSupport_iff hr_inj, empCount_def,
      Nat.pos_iff_ne_zero, ne_eq, not_not, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 hi, h2 hi⟩,
      fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩
  have hpair_meas : MeasurableSet ({r k₁, r k₂} : Set ℝ) :=
    (measurableSet_singleton _).insert _
  have hpair_val : rateLaw μ r {r k₁, r k₂} = μ k₁ + μ k₂ := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.mpr fun h ↦ hne (hr_inj h))
      (measurableSet_singleton _), rateLaw_singleton μ hr_inj k₁, rateLaw_singleton μ hr_inj k₂]
  rw [hset, disorderLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ hpair_meas.compl,
    Finset.prod_const, Finset.card_range,
    measure_compl hpair_meas (measure_ne_top _ _), measure_univ, hpair_val]
  have hle1 : (μ k₁ + μ k₂).toReal ≤ 1 := by
    have hle : μ k₁ + μ k₂ ≤ 1 := by
      rw [← hpair_val]; exact prob_le_one (μ := rateLaw μ r)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hadd_toReal : (μ k₁ + μ k₂).toReal = (μ k₁).toReal + (μ k₂).toReal :=
    ENNReal.toReal_add (μ.apply_ne_top k₁) (μ.apply_ne_top k₂)
  have hsub : 1 - (μ k₁ + μ k₂) = ENNReal.ofReal (1 - (μ k₁).toReal - (μ k₂).toReal) := by
    rw [show 1 - (μ k₁).toReal - (μ k₂).toReal = 1 - (μ k₁ + μ k₂).toReal by linarith,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨μ.apply_ne_top k₁, μ.apply_ne_top k₂⟩)]
  rw [hsub, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) ?_ N)
  nlinarith [ENNReal.toReal_nonneg (a := μ k₁), ENNReal.toReal_nonneg (a := μ k₂)]

private lemma measure_activeSupport_inter_lt_half_le (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N : ℕ) (S : Finset ℕ) (hS_pos : 0 < S.card)
    (hq : ∀ k ∈ S, (1 - (μ k).toReal) ^ N ≤ 1 / 4) :
    disorderLaw μ r {R | (((S ∩ activeSupport r N R).card : ℝ)) < (S.card : ℝ) / 2} ≤
      ENNReal.ofReal (16 / (S.card : ℝ)) := by
  classical
  set J : ℕ → (ℕ → ℝ) → ℝ := fun k R ↦ if k ∈ activeSupport r N R then 0 else 1
  set q : ℕ → ℝ := fun k ↦ (1 - (μ k).toReal) ^ N
  have hJ_meas (k : ℕ) : Measurable (J k) :=
    Measurable.ite (measurableSet_mem_activeSupport hr_inj N k) measurable_const measurable_const
  have hJ_bdd (k : ℕ) (R : ℕ → ℝ) : 0 ≤ J k R ∧ J k R ≤ 1 := by
    simp only [J]; split_ifs <;> constructor <;> norm_num
  have hq_nn (k : ℕ) : 0 ≤ q k := pow_nonneg (by linarith [pmf_toReal_le_one' μ k]) N
  have hnot_prob (k : ℕ) :
      disorderLaw μ r {R | k ∈ activeSupport r N R}ᶜ = ENNReal.ofReal (q k) := by
    have hm := measurableSet_mem_activeSupport hr_inj N k
    have hq1 : q k ≤ 1 := pow_le_one₀ (by linarith [pmf_toReal_le_one' μ k])
      (by linarith [ENNReal.toReal_nonneg (a := μ k)])
    rw [measure_compl hm (measure_ne_top _ _), measure_univ,
      disorderLaw_mem_activeSupport μ hr_inj N k, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  have hint_J (k : ℕ) : Integrable (J k) (disorderLaw μ r) ∧
      ∫ R, J k R ∂disorderLaw μ r = q k := by
    have heq : J k = ({R : ℕ → ℝ | k ∈ activeSupport r N R}ᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
      funext R; simp only [J, Set.indicator_apply, mem_compl_iff, mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [heq]
    have hm := (measurableSet_mem_activeSupport hr_inj N k).compl
    refine ⟨(integrable_const (1 : ℝ)).indicator hm, ?_⟩
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, Measure.real, hnot_prob k,
      ENNReal.toReal_ofReal (hq_nn k)]
  have hint_pair (k₁ k₂ : ℕ) : Integrable (fun R ↦ J k₁ R * J k₂ R) (disorderLaw μ r) := by
    refine Integrable.of_bound ((hJ_meas k₁).mul (hJ_meas k₂)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun R ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hJ_bdd k₁ R).1 (hJ_bdd k₂ R).1)]
    nlinarith [hJ_bdd k₁ R, hJ_bdd k₂ R]
  have hint_pair_le {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
      ∫ R, J k₁ R * J k₂ R ∂disorderLaw μ r ≤ q k₁ * q k₂ := by
    set E₁₂ : Set (ℕ → ℝ) := {R | k₁ ∉ activeSupport r N R ∧ k₂ ∉ activeSupport r N R}
    have heq : (fun R ↦ J k₁ R * J k₂ R) = E₁₂.indicator (fun _ ↦ (1 : ℝ)) := by
      funext R; simp only [J, E₁₂, Set.indicator_apply, mem_ofPred_eq]
      by_cases h1 : k₁ ∈ activeSupport r N R <;> by_cases h2 : k₂ ∈ activeSupport r N R <;>
        simp [h1, h2]
    have hm : MeasurableSet E₁₂ := (measurableSet_mem_activeSupport hr_inj N k₁).compl.inter
      (measurableSet_mem_activeSupport hr_inj N k₂).compl
    rw [heq, integral_indicator_const _ hm, smul_eq_mul, mul_one, Measure.real]
    have hle := disorderLaw_notMem_activeSupport_pair μ hr_inj N hne
    rw [mul_pow] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (hq_nn k₁) (hq_nn k₂)))
  set D : (ℕ → ℝ) → ℝ := fun R ↦ ∑ k ∈ S, (J k R - q k)
  have hD_meas : Measurable D :=
    Finset.measurable_sum S fun k _ ↦ (hJ_meas k).sub measurable_const
  have hD_sq_le :
      ∫⁻ R, ENNReal.ofReal (D R ^ 2) ∂disorderLaw μ r ≤ ENNReal.ofReal (S.card : ℝ) := by
    have hterm_int (k₁ k₂ : ℕ) :
        Integrable (fun R ↦ (J k₁ R - q k₁) * (J k₂ R - q k₂)) (disorderLaw μ r) ∧
          ∫ R, (J k₁ R - q k₁) * (J k₂ R - q k₂) ∂disorderLaw μ r =
            ∫ R, J k₁ R * J k₂ R ∂disorderLaw μ r - q k₁ * q k₂ := by
      have hi12 : Integrable (fun R ↦ J k₁ R * J k₂ R - q k₂ * J k₁ R) (disorderLaw μ r) :=
        Integrable.sub (f := fun R ↦ J k₁ R * J k₂ R) (g := fun R ↦ q k₂ * J k₁ R)
          (hint_pair k₁ k₂) ((hint_J k₁).1.const_mul (q k₂))
      have hi123 : Integrable (fun R ↦ (J k₁ R * J k₂ R - q k₂ * J k₁ R) - q k₁ * J k₂ R)
          (disorderLaw μ r) :=
        Integrable.sub (f := fun R ↦ J k₁ R * J k₂ R - q k₂ * J k₁ R)
          (g := fun R ↦ q k₁ * J k₂ R) hi12 ((hint_J k₂).1.const_mul (q k₁))
      have hi_all : Integrable
          (fun R ↦ ((J k₁ R * J k₂ R - q k₂ * J k₁ R) - q k₁ * J k₂ R) + q k₁ * q k₂)
          (disorderLaw μ r) :=
        Integrable.add
          (f := fun R ↦ (J k₁ R * J k₂ R - q k₂ * J k₁ R) - q k₁ * J k₂ R)
          (g := fun _ ↦ q k₁ * q k₂) hi123 (integrable_const (q k₁ * q k₂))
      have hexp : (fun R ↦ (J k₁ R - q k₁) * (J k₂ R - q k₂)) =
          fun R ↦ ((J k₁ R * J k₂ R - q k₂ * J k₁ R) - q k₁ * J k₂ R) + q k₁ * q k₂ := by
        funext R; ring
      refine ⟨hexp ▸ hi_all, ?_⟩
      rw [hexp,
        integral_add (f := fun R ↦ (J k₁ R * J k₂ R - q k₂ * J k₁ R) - q k₁ * J k₂ R)
          (g := fun _ ↦ q k₁ * q k₂) hi123 (integrable_const _),
        integral_sub (f := fun R ↦ J k₁ R * J k₂ R - q k₂ * J k₁ R)
          (g := fun R ↦ q k₁ * J k₂ R) hi12 ((hint_J k₂).1.const_mul _),
        integral_sub (f := fun R ↦ J k₁ R * J k₂ R) (g := fun R ↦ q k₂ * J k₁ R)
          (hint_pair k₁ k₂) ((hint_J k₁).1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
        one_mul, (hint_J k₁).2, (hint_J k₂).2]
      ring
    have hD_sq_eq (R : ℕ → ℝ) : D R ^ 2 =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, (J k₁ R - q k₁) * (J k₂ R - q k₂) := by
      simp only [D, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.mul_sum _ _ _
    have hD_sq_int : Integrable (fun R ↦ D R ^ 2) (disorderLaw μ r) := by
      simp_rw [hD_sq_eq]
      exact integrable_finsetSum S fun k₁ _ ↦ integrable_finsetSum S fun k₂ _ ↦ (hterm_int k₁ k₂).1
    rw [← ofReal_integral_eq_lintegral_ofReal hD_sq_int
      (Filter.Eventually.of_forall fun R ↦ sq_nonneg (D R))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hD_sq_eq]
    rw [integral_finsetSum S fun k₁ _ ↦ integrable_finsetSum S fun k₂ _ ↦ (hterm_int k₁ k₂).1]
    calc ∑ k₁ ∈ S, ∫ R, (∑ k₂ ∈ S, (J k₁ R - q k₁) * (J k₂ R - q k₂)) ∂disorderLaw μ r
        ≤ ∑ _k₁ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k₁ _ ↦ by
          rw [integral_finsetSum S fun k₂ _ ↦ (hterm_int k₁ k₂).1]
          calc ∑ k₂ ∈ S, ∫ R, (J k₁ R - q k₁) * (J k₂ R - q k₂) ∂disorderLaw μ r
              ≤ ∑ k₂ ∈ S, if k₁ = k₂ then (1 : ℝ) else 0 := Finset.sum_le_sum fun k₂ _ ↦ by
                rw [(hterm_int k₁ k₂).2]
                by_cases h12 : k₁ = k₂
                · subst h12; simp only [ite_true]
                  have hJ_idem (R : ℕ → ℝ) : J k₁ R * J k₁ R = J k₁ R := by
                    simp only [J]; split_ifs <;> norm_num
                  simp_rw [hJ_idem]; rw [(hint_J k₁).2]; nlinarith [hq_nn k₁]
                · simp only [h12, ite_false]; linarith [hint_pair_le h12]
            _ ≤ 1 := by
              by_cases hk₁ : k₁ ∈ S
              · simp [hk₁]
              · simp [hk₁]
      _ = (S.card : ℝ) := by simp
  have hsub : {R : ℕ → ℝ | (((S ∩ activeSupport r N R).card : ℝ)) < (S.card : ℝ) / 2} ⊆
      {R | ENNReal.ofReal (((S.card : ℝ) / 4) ^ 2) ≤ ENNReal.ofReal (D R ^ 2)} := fun R hR ↦ by
    simp only [mem_ofPred_eq] at hR ⊢
    have hcard_eq : ((S ∩ activeSupport r N R).card : ℝ) + ∑ k ∈ S, J k R = (S.card : ℝ) := by
      have h1 : ((S ∩ activeSupport r N R).card : ℝ) =
          ∑ k ∈ S, if k ∈ activeSupport r N R then (1 : ℝ) else 0 := by
        rw [← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast; rfl
      rw [h1, ← Finset.sum_add_distrib]
      have hsum1 : (∑ k ∈ S, ((if k ∈ activeSupport r N R then (1 : ℝ) else 0) + J k R)) =
          ∑ _k ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by
        simp only [J]; split_ifs <;> norm_num
      rw [hsum1]; simp
    have hq_sum : ∑ k ∈ S, q k ≤ (S.card : ℝ) / 4 := by
      calc ∑ k ∈ S, q k ≤ ∑ _k ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum hq
        _ = (S.card : ℝ) / 4 := by simp [div_eq_mul_inv]
    have hD_ge : (S.card : ℝ) / 4 ≤ D R := by
      simp only [D, Finset.sum_sub_distrib]; linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hD_ge 2)
  have hpos_c : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
  have ht_pos : 0 < ((S.card : ℝ) / 4) ^ 2 := by positivity
  have h1 : ENNReal.ofReal (((S.card : ℝ) / 4) ^ 2) *
      disorderLaw μ r {R | (((S ∩ activeSupport r N R).card : ℝ)) < (S.card : ℝ) / 2} ≤
      ENNReal.ofReal (S.card : ℝ) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral (hD_meas.pow_const 2).ennreal_ofReal _).trans hD_sq_le)
  have hdiv : disorderLaw μ r {R | (((S ∩ activeSupport r N R).card : ℝ)) < (S.card : ℝ) / 2} ≤
      ENNReal.ofReal (S.card : ℝ) / ENNReal.ofReal (((S.card : ℝ) / 4) ^ 2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact h1)
  refine hdiv.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos ht_pos]; congr 1; field_simp [hpos_c.ne']; ring

/-- Genuine-carrier counterexample to the un-squared inequality `1 / (χ - 1) + 1 / β < 1 - 3 / α`
in `arXiv:2402.01333v2` Corollary 2.2(b): there exist `μ : PMF ℕ`, positive injective `r : ℕ → ℝ`,
and `α = 7 / 2`, `β = 100`, `χ = 9` satisfying all standing hypotheses of `AssumptionOne`,
`ConditionI`, `ConditionIII`, and `1 / (χ - 1) + 1 / β < 1 - 3 / α`, while `AssumptionOne μ r`
fails. -/
theorem exists_counterexample_corollary_2_2_b_unsquared :
    ∃ (μ : PMF ℕ) (r : ℕ → ℝ) (α β χ : ℝ),
      (∀ k, 0 < r k) ∧ Function.Injective r ∧
      Summable (fun k ↦ (μ k).toReal * (r k)⁻¹) ∧
      ConditionI μ r α β ∧ ConditionIII μ χ ∧
      1 / (χ - 1) + 1 / β < 1 - 3 / α ∧ ¬ AssumptionOne μ r := by
  have hχ : (1 : ℝ) < 9 := by norm_num
  set μ : PMF ℕ := zetaPMF 9 hχ
  set a : ℝ := 159 / 70
  have ha : 0 < a := by simp only [a]; norm_num
  set r : ℕ → ℝ := ceRate a
  obtain ⟨hr_pos, hr_le2, hr_inj⟩ := ceRate_pos_and_bounds ha
  set Z : ℝ := (∑' j : ℕ, (j + 1 : ℝ) ^ (-9 : ℝ))⁻¹
  have hZ : 0 < Z := inv_pos.mpr (tsum_zeta_weights_pos hχ)
  have hIII : ConditionIII μ 9 := conditionIII_zeta hχ
  have hI : ConditionI μ r (7 / 2) 100 := by
    rw [conditionI_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · have hdom : Summable fun k : ℕ ↦ (μ k).toReal * (1 + (k + 4 : ℝ) ^ (159 / 20 : ℝ)) := by
        have h1 : Summable fun k : ℕ ↦ Z * (k + 1 : ℝ) ^ (-(21 / 20 : ℝ)) :=
          (summable_zeta_weights (by norm_num : (1 : ℝ) < 21 / 20)).mul_left Z
        refine ((hasSum_pmf_toReal' μ).summable.add
          (h1.mul_left ((4 : ℝ) ^ (159 / 20 : ℝ)))).of_nonneg_of_le
          (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) fun k ↦ ?_
        have hk4 : (k + 4 : ℝ) ≤ 4 * (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hrp : (k + 4 : ℝ) ^ (159 / 20 : ℝ) ≤
            (4 : ℝ) ^ (159 / 20 : ℝ) * (k + 1 : ℝ) ^ (159 / 20 : ℝ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) hk4 (by norm_num)
        have hμk : (μ k).toReal * (k + 1 : ℝ) ^ (159 / 20 : ℝ) =
            Z * (k + 1 : ℝ) ^ (-(21 / 20 : ℝ)) := by
          rw [show μ = zetaPMF 9 hχ from rfl, zetaPMF_toReal]
          change Z * (k + 1 : ℝ) ^ (-9 : ℝ) * (k + 1 : ℝ) ^ (159 / 20 : ℝ) = _
          rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < (k + 1 : ℝ))]
          congr 2; norm_num
        calc (μ k).toReal * (1 + (k + 4 : ℝ) ^ (159 / 20 : ℝ))
            = (μ k).toReal + (μ k).toReal * (k + 4 : ℝ) ^ (159 / 20 : ℝ) := by ring
          _ ≤ (μ k).toReal + (μ k).toReal *
              ((4 : ℝ) ^ (159 / 20 : ℝ) * (k + 1 : ℝ) ^ (159 / 20 : ℝ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hrp ENNReal.toReal_nonneg) _
          _ = (μ k).toReal + (4 : ℝ) ^ (159 / 20 : ℝ) *
              (Z * (k + 1 : ℝ) ^ (-(21 / 20 : ℝ))) := by rw [← hμk]; ring
      refine hdom.of_nonneg_of_le
        (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)) fun k ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hgt1 : 1 ≤ r (2 * m) := by
          simp only [r, ceRate_even]; linarith [Real.rpow_pos_of_pos two_pos (-(m + 1 : ℝ))]
        have hle1 : (r (2 * m)) ^ (-(7 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hgt1 (by norm_num)
        linarith [Real.rpow_nonneg (by positivity : 0 ≤ ((2 * m : ℕ) + 4 : ℝ)) (159 / 20 : ℝ)]
      · simp only [r, ceRate_odd, ← Real.rpow_mul (by positivity : 0 ≤ (m + 2 : ℝ))]
        have hexp : (-a) * -(7 / 2 : ℝ) = 159 / 20 := by simp only [a]; norm_num
        rw [hexp]
        have hle : (m + 2 : ℝ) ^ (159 / 20 : ℝ) ≤ (((2 * m + 1 : ℕ) : ℝ) + 4) ^ (159 / 20 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
        linarith
    · refine ((hasSum_pmf_toReal' μ).summable.mul_right ((2 : ℝ) ^ (100 : ℝ))).of_nonneg_of_le
        (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)) fun k ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr_pos k).le (hr_le2 k) (by norm_num))
          ENNReal.toReal_nonneg
  have hsum_inv : Summable fun k ↦ (μ k).toReal * (r k)⁻¹ := by
    obtain ⟨_, _, hneg, _⟩ := conditionI_iff.mp hI
    refine (hneg.add (hasSum_pmf_toReal' μ).summable).of_nonneg_of_le
      (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (hr_pos k).le)) fun k ↦ ?_
    by_cases hr1 : r k ≤ 1
    · have hle : (r k)⁻¹ ≤ (r k) ^ (-(7 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge (hr_pos k) hr1 (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := μ k)),
        ENNReal.toReal_nonneg (a := μ k)]
    · linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (lt_of_not_ge hr1).le)
        (ENNReal.toReal_nonneg (a := μ k)),
        mul_nonneg (ENNReal.toReal_nonneg (a := μ k))
          (Real.rpow_nonneg (hr_pos k).le (-(7 / 2 : ℝ)))]
  refine ⟨μ, r, 7 / 2, 100, 9, hr_pos, hr_inj, hsum_inv, hI, hIII, by norm_num, ?_⟩
  -- Prove ¬ AssumptionOne μ r via Borel–Cantelli lower bounds along N_j = 2 ^ j
  set c : ℝ := (Z / 2) ^ (1 / 9 : ℝ) / 8
  have hc_pos : 0 < c := by positivity
  set L : ℕ → ℕ := fun j ↦ ⌊c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)⌋₊
  set Seven : ℕ → Finset ℕ := fun j ↦ (Finset.Ico (L j) (2 * L j)).image (fun m ↦ 2 * m)
  set Sodd : ℕ → Finset ℕ := fun j ↦ (Finset.Ico (L j) (2 * L j)).image (fun m ↦ 2 * m + 1)
  have hSeven_card (j : ℕ) : (Seven j).card = L j := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]; omega
  have hSodd_card (j : ℕ) : (Sodd j).card = L j := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]; omega
  have hq_bound (j : ℕ) {k : ℕ} (hk : k ≤ 4 * L j + 2) (hLj : 1 ≤ L j) :
      (1 - (μ k).toReal) ^ (2 ^ j) ≤ 1 / 4 := by
    have hk1_le : (k + 1 : ℝ) ≤ 8 * c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ) := by
      have hL_le : (L j : ℝ) ≤ c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le (by positivity)
      have h1_le : (1 : ℝ) ≤ (L j : ℝ) := by exact_mod_cast hLj
      have hk_cast : (k : ℝ) ≤ 4 * (L j : ℝ) + 2 := by exact_mod_cast hk
      linarith
    have h8c : (8 * c) ^ (9 : ℝ) = Z / 2 := by
      simp only [c]
      rw [show 8 * ((Z / 2) ^ (1 / 9 : ℝ) / 8) = (Z / 2) ^ (1 / 9 : ℝ) by ring,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hk_pow : (k + 1 : ℝ) ^ (-9 : ℝ) ≥ (Z / 2)⁻¹ * ((2 ^ j : ℕ) : ℝ)⁻¹ := by
      have hpos_rhs : 0 < 8 * c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ) := by positivity
      calc (Z / 2)⁻¹ * ((2 ^ j : ℕ) : ℝ)⁻¹
          = ((8 * c) ^ (9 : ℝ) * (((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) ^ (9 : ℝ))⁻¹ := by
            rw [h8c, ← Real.rpow_mul (by positivity), show (1 / 9 : ℝ) * 9 = 1 by norm_num,
              Real.rpow_one, mul_inv]
        _ = (8 * c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) ^ (-9 : ℝ) := by
            rw [← Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hpos_rhs.le]
        _ ≤ (k + 1 : ℝ) ^ (-9 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hk1_le (by norm_num)
    have hNμ : 2 ≤ ((2 ^ j : ℕ) : ℝ) * (μ k).toReal := by
      have hμ_ge : 2 * ((2 ^ j : ℕ) : ℝ)⁻¹ ≤ (μ k).toReal := by
        rw [show μ = zetaPMF 9 hχ from rfl, zetaPMF_toReal]
        calc 2 * ((2 ^ j : ℕ) : ℝ)⁻¹ = Z * ((Z / 2)⁻¹ * ((2 ^ j : ℕ) : ℝ)⁻¹) := by
              field_simp [hZ.ne']
          _ ≤ Z * (k + 1 : ℝ) ^ (-9 : ℝ) := mul_le_mul_of_nonneg_left hk_pow hZ.le
      have hpos2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      calc (2 : ℝ) = ((2 ^ j : ℕ) : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ)⁻¹) := by field_simp [hpos2j.ne']
        _ ≤ ((2 ^ j : ℕ) : ℝ) * (μ k).toReal := mul_le_mul_of_nonneg_left hμ_ge hpos2j.le
    calc (1 - (μ k).toReal) ^ (2 ^ j)
        ≤ Real.exp (-(μ k).toReal) ^ (2 ^ j) := pow_le_pow_left₀
          (by linarith [pmf_toReal_le_one' μ k])
          (by linarith [Real.add_one_le_exp (-(μ k).toReal)]) _
      _ = Real.exp (-(((2 ^ j : ℕ) : ℝ) * (μ k).toReal)) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
          norm_num
          have h1 := Real.add_one_le_exp 1
          have h2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
  have hL_ev : ∀ᶠ j : ℕ in atTop, c / 2 * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ) ≤ (L j : ℝ) ∧
      1 ≤ L j := by
    have htend : Tendsto (fun j : ℕ ↦ c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) atTop atTop := by
      have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 / 9 : ℝ) :=
        Real.one_lt_rpow one_lt_two (by norm_num)
      have hpow : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hbase
      refine (hpow.const_mul_atTop hc_pos).congr fun j ↦ ?_
      congr 1
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    filter_upwards [htend.eventually_ge_atTop 2] with j hj
    have hgt : c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ) - 1 < (L j : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ))]
    refine ⟨by linarith, ?_⟩
    have : (1 : ℝ) ≤ (L j : ℝ) := by linarith
    exact_mod_cast this
  have hbc_inter (S : ℕ → Finset ℕ) (hcard : ∀ j, (S j).card = L j)
      (hle : ∀ j, ∀ k ∈ S j, k ≤ 4 * L j + 2) :
      ∀ᵐ R ∂disorderLaw μ r, ∀ᶠ j : ℕ in atTop, ((L j : ℝ) / 2) ≤
        ((by classical exact (S j ∩ activeSupport r (2 ^ j) R).card : ℕ) : ℝ) := by
    classical
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hL_ev
    set E : ℕ → Set (ℕ → ℝ) := fun j ↦
      {R | (((S j ∩ activeSupport r (2 ^ j) R).card : ℝ)) < ((S j).card : ℝ) / 2}
    have hgeom : Summable fun j : ℕ ↦ (32 / c) * ((2 : ℝ) ^ (-(1 / 9 : ℝ))) ^ j :=
      (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))).mul_left _
    have hsum_ne : ∑' j : ℕ, disorderLaw μ r (E j) ≠ ⊤ := by
      refine tsum_ennreal_ne_top_of_eventually_le (fun _ ↦ measure_lt_top _ _)
        (fun j ↦ mul_nonneg (by positivity) (pow_nonneg (Real.rpow_nonneg two_pos.le _) j))
        hgeom (J := J₀) fun j hj ↦ ?_
      obtain ⟨hL_low, hL_ge1⟩ := hJ₀ j hj
      have hS_pos : 0 < (S j).card := by rw [hcard j]; omega
      refine (measure_activeSupport_inter_lt_half_le μ hr_inj (2 ^ j) (S j) hS_pos
        fun k hk ↦ hq_bound j (hle j k hk) hL_ge1).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcard j]
      have hpow_eq : (((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ))⁻¹ = ((2 : ℝ) ^ (-(1 / 9 : ℝ))) ^ j := by
        rw [← Real.rpow_neg (by positivity), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
      calc 16 / (L j : ℝ)
          ≤ 16 / (c / 2 * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_low
        _ = (32 / c) * (((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ))⁻¹ := by ring
        _ = (32 / c) * ((2 : ℝ) ^ (-(1 / 9 : ℝ))) ^ j := by rw [hpow_eq]
    filter_upwards [ae_eventually_notMem hsum_ne] with R hR
    filter_upwards [hR] with j hj
    have hge := not_lt.mp (show ¬ (((S j ∩ activeSupport r (2 ^ j) R).card : ℝ)) < _ from hj)
    rwa [hcard j] at hge
  have hSeven_le (j : ℕ) : ∀ k ∈ Seven j, k ≤ 4 * L j + 2 := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have := (Finset.mem_Ico.mp hm).2; omega
  have hSodd_le (j : ℕ) : ∀ k ∈ Sodd j, k ≤ 4 * L j + 2 := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have := (Finset.mem_Ico.mp hm).2; omega
  -- Borel–Cantelli for minRate along 2 ^ j using δ = 1 / 2000
  set δ : ℝ := 1 / 2000
  set M : ℕ → ℕ := fun j ↦ ⌊((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)⌋₊
  have hM_ev : ∀ᶠ j : ℕ in atTop,
      ((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ) / 2 ≤ (M j : ℝ) ∧ 2 ≤ M j := by
    have htend : Tendsto (fun j : ℕ ↦ ((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) atTop atTop := by
      have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 / 8 - δ) :=
        Real.one_lt_rpow one_lt_two (by simp only [δ]; norm_num)
      refine (tendsto_pow_atTop_atTop_of_one_lt hbase).congr fun j ↦ ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    filter_upwards [htend.eventually_ge_atTop 4] with j hj
    have hlt1 := Nat.lt_floor_add_one (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ))
    change _ < (M j : ℝ) + 1 at hlt1
    refine ⟨by linarith, ?_⟩
    have : (2 : ℝ) ≤ (M j : ℝ) := by linarith
    exact_mod_cast this
  have hmin_bc : ∀ᵐ R ∂disorderLaw μ r, ∀ᶠ j : ℕ in atTop,
      minRate r (2 ^ j) R ≤ (M j + 2 : ℝ) ^ (-a) := by
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp hM_ev
    set T : ℕ → Set ℝ := fun j ↦ (fun m : ℕ ↦ r (2 * m + 1)) '' Ici (M j)
    have hT_meas (j : ℕ) : MeasurableSet (T j) :=
      ((Set.to_countable (Ici (M j))).image _).measurableSet
    set F : ℕ → Set (ℕ → ℝ) := fun j ↦ Set.pi (Finset.range (2 ^ j) : Set ℕ) fun _ ↦ (T j)ᶜ
    set κ : ℝ := Z * (6 : ℝ) ^ (-9 : ℝ)
    have hκ_pos : 0 < κ := by positivity
    have hsum_F : ∑' j : ℕ, disorderLaw μ r (F j) ≠ ⊤ := by
      have hgeom_F : Summable fun j : ℕ ↦ κ⁻¹ * ((2 : ℝ) ^ (-(8 * δ))) ^ j :=
        (summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
            (by simp only [δ]; norm_num))).mul_left κ⁻¹
      refine tsum_ennreal_ne_top_of_eventually_le (fun _ ↦ measure_lt_top _ _)
        (fun j ↦ mul_nonneg (inv_nonneg.mpr hκ_pos.le)
          (pow_nonneg (Real.rpow_nonneg two_pos.le _) j)) hgeom_F (J := J₁) fun j hj ↦ ?_
      obtain ⟨_, hMj2⟩ := hJ₁ j hj
      set B : Finset ℕ := Finset.Ico (M j) (2 * M j)
      have hB_sub : (B.image fun m ↦ r (2 * m + 1) : Set ℝ) ⊆ T j := by
        intro x hx
        rw [Finset.coe_image, mem_image] at hx
        obtain ⟨m, hm, rfl⟩ := hx
        exact ⟨m, (Finset.mem_Ico.mp hm).1, rfl⟩
      have hp_ge : ENNReal.ofReal (κ * (M j : ℝ) ^ (-8 : ℝ)) ≤ rateLaw μ r (T j) := by
        calc ENNReal.ofReal (κ * (M j : ℝ) ^ (-8 : ℝ))
            ≤ ∑ m ∈ B, ENNReal.ofReal ((μ (2 * m + 1)).toReal) := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpt (m : ℕ) (hm : m ∈ B) :
                  κ * (M j : ℝ) ^ (-9 : ℝ) ≤ (μ (2 * m + 1)).toReal := by
                have hm_lt : m < 2 * M j := (Finset.mem_Ico.mp hm).2
                have hle6 : ((2 * m + 1 : ℕ) + 1 : ℝ) ≤ 6 * (M j : ℝ) := by
                  have hMj_cast : (2 : ℝ) ≤ (M j : ℝ) := by exact_mod_cast hMj2
                  have hm_cast : (m : ℝ) ≤ 2 * (M j : ℝ) := by exact_mod_cast hm_lt.le
                  push_cast; linarith
                rw [show μ = zetaPMF 9 hχ from rfl, zetaPMF_toReal]
                calc κ * (M j : ℝ) ^ (-9 : ℝ)
                    = Z * (6 * (M j : ℝ)) ^ (-9 : ℝ) := by
                      simp only [κ, mul_assoc]
                      rw [Real.mul_rpow (by positivity) (by positivity)]
                  _ ≤ Z * ((2 * m + 1 : ℕ) + 1 : ℝ) ^ (-9 : ℝ) :=
                      mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow_of_nonpos (by positivity) hle6 (by norm_num)) hZ.le
              have hcard_B : (B.card : ℝ) = (M j : ℝ) := by
                simp only [B, Nat.card_Ico]; exact_mod_cast (by omega : 2 * M j - M j = M j)
              have hMj_pos : (0 : ℝ) < (M j : ℝ) := by positivity
              calc κ * (M j : ℝ) ^ (-8 : ℝ)
                  = (M j : ℝ) * (κ * (M j : ℝ) ^ (-9 : ℝ)) := by
                    rw [show (-8 : ℝ) = 1 + -9 by norm_num, Real.rpow_add hMj_pos,
                      Real.rpow_one]; ring
                _ = ∑ _m ∈ B, κ * (M j : ℝ) ^ (-9 : ℝ) := by rw [← hcard_B]; simp
                _ ≤ ∑ m ∈ B, (μ (2 * m + 1)).toReal := Finset.sum_le_sum hpt
          _ = ∑ m ∈ B, rateLaw μ r {r (2 * m + 1)} := Finset.sum_congr rfl fun m _ ↦ by
              rw [ENNReal.ofReal_toReal (μ.apply_ne_top _), rateLaw_singleton μ hr_inj]
          _ = rateLaw μ r (B.image fun m ↦ r (2 * m + 1) : Set ℝ) := by
              have himg : (B.image fun m ↦ r (2 * m + 1) : Set ℝ) =
                  ⋃ m ∈ B, ({r (2 * m + 1)} : Set ℝ) := by
                ext x; simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_iUnion,
                  mem_singleton_iff]
                exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨m, hm, hx.symm⟩, fun ⟨m, hm, hx⟩ ↦ ⟨m, hm, hx.symm⟩⟩
              rw [himg, MeasureTheory.measure_biUnion_finset
                (fun m₁ _ m₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦
                  hne (by have := hr_inj h; omega))
                (fun _ _ ↦ measurableSet_singleton _)]
          _ ≤ rateLaw μ r (T j) := measure_mono hB_sub
      have hp_le1 : κ * (M j : ℝ) ^ (-8 : ℝ) ≤ 1 := by
        have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
          (hp_ge.trans (prob_le_one (μ := rateLaw μ r) (s := T j)))
        rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h1
      have hMj_le : (M j : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ) := Nat.floor_le (by positivity)
      have hNp_ge : κ * ((2 ^ j : ℕ) : ℝ) ^ (8 * δ) ≤
          ((2 ^ j : ℕ) : ℝ) * (κ * (M j : ℝ) ^ (-8 : ℝ)) := by
        have hpos2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have hrp : (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ (-8 : ℝ) ≤ (M j : ℝ) ^ (-8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMj_le (by norm_num)
        calc κ * ((2 ^ j : ℕ) : ℝ) ^ (8 * δ)
            = ((2 ^ j : ℕ) : ℝ) ^ (1 : ℝ) *
                (κ * (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ (-8 : ℝ)) := by
              rw [← Real.rpow_mul hpos2j.le]
              have hexp : (8 * δ : ℝ) = 1 + (1 / 8 - δ) * (-8) := by ring
              rw [hexp, Real.rpow_add hpos2j]; ring
          _ ≤ ((2 ^ j : ℕ) : ℝ) * (κ * (M j : ℝ) ^ (-8 : ℝ)) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrp hκ_pos.le) hpos2j.le
      have hexp_bound : (1 - κ * (M j : ℝ) ^ (-8 : ℝ)) ^ (2 ^ j) ≤
          κ⁻¹ * ((2 : ℝ) ^ (-(8 * δ))) ^ j := by
        set x : ℝ := κ * ((2 ^ j : ℕ) : ℝ) ^ (8 * δ)
        have hx_pos : 0 < x := by positivity
        have hexp_inv : Real.exp (-x) ≤ x⁻¹ := by
          rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos x) hx_pos]
          linarith [Real.add_one_le_exp x]
        have hpow_eq : (((2 ^ j : ℕ) : ℝ) ^ (8 * δ))⁻¹ = ((2 : ℝ) ^ (-(8 * δ))) ^ j := by
          rw [← Real.rpow_neg (by positivity), Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le, mul_comm]
        have h1le_exp := Real.add_one_le_exp (-(κ * (M j : ℝ) ^ (-8 : ℝ)))
        calc (1 - κ * (M j : ℝ) ^ (-8 : ℝ)) ^ (2 ^ j)
            ≤ Real.exp (-(κ * (M j : ℝ) ^ (-8 : ℝ))) ^ (2 ^ j) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = Real.exp (-(((2 ^ j : ℕ) : ℝ) * (κ * (M j : ℝ) ^ (-8 : ℝ)))) := by
              rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ x⁻¹ := hexp_inv
          _ = κ⁻¹ * ((2 : ℝ) ^ (-(8 * δ))) ^ j := by simp only [x, mul_inv, hpow_eq]
      rw [disorderLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ (hT_meas j).compl,
        Finset.prod_const, Finset.card_range,
        measure_compl (hT_meas j) (measure_ne_top _ _), measure_univ]
      calc (1 - rateLaw μ r (T j)) ^ (2 ^ j)
          ≤ (1 - ENNReal.ofReal (κ * (M j : ℝ) ^ (-8 : ℝ))) ^ (2 ^ j) :=
            pow_le_pow_left' (tsub_le_tsub_left hp_ge 1) _
        _ = ENNReal.ofReal ((1 - κ * (M j : ℝ) ^ (-8 : ℝ)) ^ (2 ^ j)) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
              ENNReal.ofReal_pow (by linarith)]
        _ ≤ ENNReal.ofReal (κ⁻¹ * ((2 : ℝ) ^ (-(8 * δ))) ^ j) :=
            ENNReal.ofReal_le_ofReal hexp_bound
    filter_upwards [ae_eventually_notMem hsum_F, ae_mem_range_disorderLaw μ r] with R hR hrange
    filter_upwards [hR] with j hj
    simp only [F, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_compl_iff, not_forall,
      not_not] at hj
    obtain ⟨i, hi, m, hm, hRi⟩ := hj
    have hle1 : minRate r (2 ^ j) R ≤ R i := minRate_le_apply hi (hrange i)
    have hle2 : R i ≤ (M j + 2 : ℝ) ^ (-a) := by
      rw [← hRi]; simp only [r, ceRate_odd]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 2) (neg_nonpos.mpr ha.le)
    exact hle1.trans hle2
  -- Combine the three Borel–Cantelli bounds to contradict AssumptionOne μ r
  intro hAss
  have htend0 := (assumptionOne_iff.mp hAss).2.2.2
  have hae : ∀ᵐ R ∂disorderLaw μ r, False := by
    filter_upwards [htend0, ae_mem_range_disorderLaw μ r,
      hbc_inter Seven hSeven_card hSeven_le,
      hbc_inter Sodd hSodd_card hSodd_le, hmin_bc] with R hR0 hrange heven hodd hmin
    have hsubseq : Tendsto (fun j : ℕ ↦ assumptionRatio r (2 ^ j) R) atTop (𝓝 0) :=
      hR0.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    set γ_exp : ℝ := 2 / 9 + 2 * a / 9 + a * (1 / 8 - δ) - 1
    have hγ_pos : 0 < γ_exp := by simp only [γ_exp, a, δ]; norm_num
    set K₀ : ℝ := (c / 2) ^ (2 + 2 * a) / 4 * (1 / 2) ^ a
    have hK₀_pos : 0 < K₀ := by positivity
    have hdiv_atTop : Tendsto (fun j : ℕ ↦ assumptionRatio r (2 ^ j) R) atTop atTop := by
      have hbase_tend : Tendsto (fun j : ℕ ↦ K₀ * ((2 ^ j : ℕ) : ℝ) ^ γ_exp) atTop atTop := by
        have hb : (1 : ℝ) < (2 : ℝ) ^ γ_exp := Real.one_lt_rpow one_lt_two hγ_pos
        refine ((tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop hK₀_pos).congr fun j ↦ ?_
        congr 1
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
          mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
      refine tendsto_atTop_mono' atTop ?_ hbase_tend
      filter_upwards [hL_ev, hM_ev, heven, hodd, hmin] with j ⟨hL_low, hL_ge1⟩ ⟨hM_low, _⟩
        heven_j hodd_j hmin_j
      classical
      have hsum_ge : (L j : ℝ) / 2 ≤ sumRate r (2 ^ j) R := by
        rw [sumRate_def]
        calc (L j : ℝ) / 2
            ≤ ((Seven j ∩ activeSupport r (2 ^ j) R).card : ℝ) := heven_j
          _ = ∑ _k ∈ Seven j ∩ activeSupport r (2 ^ j) R, (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Seven j ∩ activeSupport r (2 ^ j) R, r k := Finset.sum_le_sum fun k hk ↦ by
              obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
              simp only [r, ceRate_even]
              linarith [Real.rpow_pos_of_pos two_pos (-(m + 1 : ℝ))]
          _ ≤ ∑ k ∈ activeSupport r (2 ^ j) R, r k :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun k _ _ ↦ (hr_pos k).le
      have hinv_ge : ((L j : ℝ) / 2) * (L j : ℝ) ^ (2 * a) ≤ sumInvSqRate r (2 ^ j) R := by
        rw [sumInvSqRate_def]
        have hLj_pos : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr hL_ge1
        calc ((L j : ℝ) / 2) * (L j : ℝ) ^ (2 * a)
            ≤ ((Sodd j ∩ activeSupport r (2 ^ j) R).card : ℝ) * (L j : ℝ) ^ (2 * a) :=
              mul_le_mul_of_nonneg_right hodd_j (by positivity)
          _ = ∑ _k ∈ Sodd j ∩ activeSupport r (2 ^ j) R, (L j : ℝ) ^ (2 * a) := by simp
          _ ≤ ∑ k ∈ Sodd j ∩ activeSupport r (2 ^ j) R, (r k)⁻¹ ^ 2 :=
              Finset.sum_le_sum fun k hk ↦ by
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk).1
                have hm_ge : (L j : ℝ) ≤ (m + 2 : ℝ) := by
                  have := (Finset.mem_Ico.mp hm).1
                  exact_mod_cast (by omega : L j ≤ m + 2)
                simp only [r, ceRate_odd, ← Real.rpow_neg_one, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity : 0 ≤ (m + 2 : ℝ))]
                rw [show (-a) * -1 * (2 : ℕ) = 2 * a by push_cast; ring]
                exact Real.rpow_le_rpow hLj_pos.le hm_ge (by positivity)
          _ ≤ ∑ k ∈ activeSupport r (2 ^ j) R, (r k)⁻¹ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun _ _ _ ↦ sq_nonneg _
      have hmin_pos : 0 < minRate r (2 ^ j) R :=
        minRate_pos hr_pos (Nat.one_le_pow j 2 two_pos) (fun i _ ↦ hrange i)
      have hmin_inv : (1 / 2) ^ a * (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ a ≤
          (minRate r (2 ^ j) R)⁻¹ := by
        have h1 : (M j : ℝ) ≤ (M j + 2 : ℝ) := by linarith
        have hlow : 1 / 2 * ((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ) ≤ (M j + 2 : ℝ) := by linarith
        calc (1 / 2) ^ a * (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ a
            = (1 / 2 * ((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ a :=
              (Real.mul_rpow (by positivity) (by positivity)).symm
          _ ≤ (M j + 2 : ℝ) ^ a := Real.rpow_le_rpow (by positivity) hlow ha.le
          _ = ((M j + 2 : ℝ) ^ (-a))⁻¹ := by
              rw [Real.rpow_neg (by positivity), inv_inv]
          _ ≤ (minRate r (2 ^ j) R)⁻¹ := inv_anti₀ hmin_pos hmin_j
      have hpos2j : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hL_pow : (c / 2) ^ (2 + 2 * a) * (((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) ^ (2 + 2 * a) ≤
          (L j : ℝ) ^ 2 * (L j : ℝ) ^ (2 * a) := by
        have h1 : (c / 2 * ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) ^ (2 + 2 * a) ≤
            (L j : ℝ) ^ (2 + 2 * a) := Real.rpow_le_rpow (by positivity) hL_low (by positivity)
        have h2 : (L j : ℝ) ^ (2 + 2 * a) = (L j : ℝ) ^ 2 * (L j : ℝ) ^ (2 * a) := by
          rw [Real.rpow_add (Nat.cast_pos.mpr hL_ge1), ← Real.rpow_natCast]; norm_num
        rwa [Real.mul_rpow (by positivity) (by positivity), h2] at h1
      rw [assumptionRatio_def, div_eq_mul_inv, mul_inv]
      calc K₀ * ((2 ^ j : ℕ) : ℝ) ^ γ_exp
          = ((c / 2) ^ (2 + 2 * a) * (((2 ^ j : ℕ) : ℝ) ^ (1 / 9 : ℝ)) ^ (2 + 2 * a)) / 4 *
              ((1 / 2) ^ a * (((2 ^ j : ℕ) : ℝ) ^ (1 / 8 - δ)) ^ a) *
              ((2 ^ j : ℕ) : ℝ)⁻¹ := by
            simp only [K₀, γ_exp]
            rw [← Real.rpow_mul hpos2j.le, ← Real.rpow_mul hpos2j.le, ← Real.rpow_neg_one]
            have hexp_split : ((2 ^ j : ℕ) : ℝ) ^ (2 / 9 + 2 * a / 9 + a * (1 / 8 - δ) - 1) =
                ((2 ^ j : ℕ) : ℝ) ^ (1 / 9 * (2 + 2 * a)) *
                  ((2 ^ j : ℕ) : ℝ) ^ ((1 / 8 - δ) * a) * ((2 ^ j : ℕ) : ℝ) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hpos2j, ← Real.rpow_add hpos2j]; congr 1; ring
            rw [hexp_split]; ring
        _ ≤ ((L j : ℝ) ^ 2 * (L j : ℝ) ^ (2 * a)) / 4 * (minRate r (2 ^ j) R)⁻¹ *
              ((2 ^ j : ℕ) : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos2j.le)
            exact mul_le_mul (div_le_div_of_nonneg_right hL_pow (by norm_num)) hmin_inv
              (by positivity) (by positivity)
        _ = ((L j : ℝ) / 2) * (((L j : ℝ) / 2) * (L j : ℝ) ^ (2 * a)) *
              (((2 ^ j : ℕ) : ℝ)⁻¹ * (minRate r (2 ^ j) R)⁻¹) := by ring
        _ ≤ sumRate r (2 ^ j) R * sumInvSqRate r (2 ^ j) R *
              (((2 ^ j : ℕ) : ℝ)⁻¹ * (minRate r (2 ^ j) R)⁻¹) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsum_ge hinv_ge (by positivity)
                (sumRate_nonneg (fun k ↦ (hr_pos k).le) _ _))
              (by positivity)
    exact not_tendsto_nhds_of_tendsto_atTop hdiv_atTop 0 hsubseq
  obtain ⟨_, hfalse⟩ := hae.exists
  exact hfalse

end Counterexample

end Papers.arxiv_2402_01333
