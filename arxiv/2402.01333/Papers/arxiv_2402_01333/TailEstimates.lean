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

public import Papers.arxiv_2402_01333.Disorder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Tail Conditions, Extremal Rate Estimates, and Active-Support Expectations

This module formalizes Conditions (I), (II), and (III), the exact expectation identity for
`activeSupport`, polynomial expectation bounds, and Lemma 2.1(1)–(4) from Section 2.3 of
*The Moran model with random resampling rates* (`arXiv:2402.01333v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_01333.ConditionI`, `Papers.arxiv_2402_01333.ConditionII`,
  `Papers.arxiv_2402_01333.ConditionIII`: moment and tail conditions on `(μ, r)` together with
  `conditionII_iff_limsup_lt_top` and `conditionIII_iff_natCast`.
* `Papers.arxiv_2402_01333.disorderLaw_mem_activeSupport`,
  `Papers.arxiv_2402_01333.lintegral_sum_activeSupport`,
  `Papers.arxiv_2402_01333.measurable_sum_activeSupport`,
  `Papers.arxiv_2402_01333.integral_card_activeSupport`: exact active-support probabilities,
  measurability, and expectation identities.
* `Papers.arxiv_2402_01333.integral_card_activeSupport_le_of_conditionII`,
  `Papers.arxiv_2402_01333.integral_card_activeSupport_le_of_conditionIII`,
  `Papers.arxiv_2402_01333.pseries_tail_le`: polynomial upper bounds on `E[|N_R|]` and the
  `p`-series tail bound.
* `Papers.arxiv_2402_01333.lemma_2_1_minRate`, `Papers.arxiv_2402_01333.lemma_2_1_maxRate`,
  `Papers.arxiv_2402_01333.lemma_2_1_card_of_conditionII`,
  `Papers.arxiv_2402_01333.lemma_2_1_card_of_conditionIII`: probabilistic tail estimates for
  `minRate`, `maxRate`, and `|activeSupport|`.

## Source correspondence

`main.tex`, Section 2.3:
* `\label{cond1}`, `\label{cond3}`: `ConditionI`, `ConditionII`, `ConditionIII`,
  `conditionII_iff_limsup_lt_top`, `conditionIII_iff_natCast`.
* `\label{properties}`, `\label{eq:EZ}`: `integral_card_activeSupport`,
  `integral_card_activeSupport_le_of_conditionII`,
  `integral_card_activeSupport_le_of_conditionIII`, `lemma_2_1_minRate`, `lemma_2_1_maxRate`,
  `lemma_2_1_card_of_conditionII`, `lemma_2_1_card_of_conditionIII`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Tail and moment conditions (I), (II), and (III) -/

section Conditions

/-- Left and right moment condition on `(μ, r)`: finite `(-α)`-th and `β`-th moments (`α, β > 0`).
-/
def ConditionI (μ : PMF ℕ) (r : ℕ → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ Summable (fun k ↦ (μ k).toReal * (r k) ^ (-α)) ∧
    Summable (fun k ↦ (μ k).toReal * (r k) ^ β)

/-- Definitional expansion of `ConditionI`. -/
theorem conditionI_def (μ : PMF ℕ) (r : ℕ → ℝ) (α β : ℝ) :
    ConditionI μ r α β ↔ 0 < α ∧ 0 < β ∧ Summable (fun k ↦ (μ k).toReal * (r k) ^ (-α)) ∧
      Summable (fun k ↦ (μ k).toReal * (r k) ^ β) := by rfl

/-- Unfolding characterization of `ConditionI`. -/
@[simp, grind =]
theorem conditionI_iff {μ : PMF ℕ} {r : ℕ → ℝ} {α β : ℝ} :
    ConditionI μ r α β ↔ 0 < α ∧ 0 < β ∧ Summable (fun k ↦ (μ k).toReal * (r k) ^ (-α)) ∧
      Summable (fun k ↦ (μ k).toReal * (r k) ^ β) := by rfl

/-- Regularity tail condition on the weight distribution `μ` with exponents `γ, δ ∈ (0, 1]`. -/
def ConditionII (μ : PMF ℕ) (γ δ : ℝ) : Prop :=
  γ ∈ Set.Ioc (0 : ℝ) 1 ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
  (∃ C₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ε ^ (-(1 - γ)) * (∑' k : ℕ, if (μ k).toReal ≤ ε then (μ k).toReal else 0) ≤ C₁) ∧
  (∃ C₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ε ^ δ * (∑' k : ℕ, if ε < (μ k).toReal then (1 : ℝ) else 0) ≤ C₂)

/-- Definitional expansion of `ConditionII`. -/
theorem conditionII_def (μ : PMF ℕ) (γ δ : ℝ) :
    ConditionII μ γ δ ↔ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∃ C₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ^ (-(1 - γ)) * (∑' k : ℕ, if (μ k).toReal ≤ ε then (μ k).toReal else 0) ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ^ δ * (∑' k : ℕ, if ε < (μ k).toReal then (1 : ℝ) else 0) ≤ C₂) := by rfl

/-- Unfolding characterization of `ConditionII`. -/
@[simp, grind =]
theorem conditionII_iff {μ : PMF ℕ} {γ δ : ℝ} :
    ConditionII μ γ δ ↔ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∃ C₁ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ^ (-(1 - γ)) * (∑' k : ℕ, if (μ k).toReal ≤ ε then (μ k).toReal else 0) ≤ C₁) ∧
      (∃ C₂ : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ^ δ * (∑' k : ℕ, if ε < (μ k).toReal then (1 : ℝ) else 0) ≤ C₂) := by rfl

private lemma exists_eventually_le_iff_limsup_ofReal_lt_top {α : Type*} {l : Filter α}
    (f : α → ℝ) :
    (∃ C : ℝ, ∀ᶠ x in l, f x ≤ C) ↔ Filter.limsup (fun x ↦ ENNReal.ofReal (f x)) l < ⊤ := by
  refine ⟨fun ⟨C, hC⟩ ↦ lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
    (hC.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)) ENNReal.ofReal_lt_top, fun hlt ↦ ?_⟩
  rw [Filter.limsup_eq] at hlt
  obtain ⟨a, ha_ev, ha_lt⟩ := sInf_lt_iff.mp hlt
  refine ⟨a.toReal, ha_ev.mono fun x hx ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal ha_lt.ne] at hx
  exact if hfx : f x ≤ 0 then hfx.trans ENNReal.toReal_nonneg else
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx

/-- `ConditionII` is equivalent to finiteness of the two `ℝ≥0∞`-valued `limsup`s as `ε ↓ 0`. -/
theorem conditionII_iff_limsup_lt_top (μ : PMF ℕ) (γ δ : ℝ) :
    ConditionII μ γ δ ↔ γ ∈ Set.Ioc (0 : ℝ) 1 ∧ δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      Filter.limsup (fun ε : ℝ ↦ ENNReal.ofReal
        (ε ^ (-(1 - γ)) * ∑' k : ℕ, if (μ k).toReal ≤ ε then (μ k).toReal else 0))
        (𝓝[>] 0) < ⊤ ∧
      Filter.limsup (fun ε : ℝ ↦ ENNReal.ofReal
        (ε ^ δ * ∑' k : ℕ, if ε < (μ k).toReal then (1 : ℝ) else 0)) (𝓝[>] 0) < ⊤ := by
  rw [conditionII_iff, exists_eventually_le_iff_limsup_ofReal_lt_top,
    exists_eventually_le_iff_limsup_ofReal_lt_top]

/-- Power-law tail condition on the weights `μ`: `(μ k).toReal ≍ (k + 1) ^ (-χ)` with `χ > 1`. -/
def ConditionIII (μ : PMF ℕ) (χ : ℝ) : Prop :=
  1 < χ ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ k : ℕ in atTop,
    c₁ * ((k + 1 : ℝ) ^ (-χ)) ≤ (μ k).toReal ∧ (μ k).toReal ≤ c₂ * ((k + 1 : ℝ) ^ (-χ))

/-- Definitional expansion of `ConditionIII`. -/
theorem conditionIII_def (μ : PMF ℕ) (χ : ℝ) :
    ConditionIII μ χ ↔ 1 < χ ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ k : ℕ in atTop,
      c₁ * ((k + 1 : ℝ) ^ (-χ)) ≤ (μ k).toReal ∧
        (μ k).toReal ≤ c₂ * ((k + 1 : ℝ) ^ (-χ)) := by rfl

/-- Unfolding characterization of `ConditionIII`. -/
@[simp, grind =]
theorem conditionIII_iff {μ : PMF ℕ} {χ : ℝ} :
    ConditionIII μ χ ↔ 1 < χ ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ k : ℕ in atTop,
      c₁ * ((k + 1 : ℝ) ^ (-χ)) ≤ (μ k).toReal ∧
        (μ k).toReal ≤ c₂ * ((k + 1 : ℝ) ^ (-χ)) := by rfl

/-- `ConditionIII` is equivalent to the unshifted power-law condition `(μ k).toReal ≍ k ^ (-χ)`. -/
theorem conditionIII_iff_natCast (μ : PMF ℕ) (χ : ℝ) :
    ConditionIII μ χ ↔ 1 < χ ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ k : ℕ in atTop,
      c₁ * ((k : ℝ) ^ (-χ)) ≤ (μ k).toReal ∧ (μ k).toReal ≤ c₂ * ((k : ℝ) ^ (-χ)) := by
  rw [conditionIII_iff]
  have hrpow {k : ℕ} (hk : 1 ≤ k) (hχ : 1 < χ) :
      (k + 1 : ℝ) ^ (-χ) ≤ (k : ℝ) ^ (-χ) ∧
        (2 : ℝ) ^ (-χ) * (k : ℝ) ^ (-χ) ≤ (k + 1 : ℝ) ^ (-χ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    refine ⟨Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith), ?_⟩
    rw [← Real.mul_rpow two_pos.le hk_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]) (by linarith)
  refine and_congr_right fun hχ ↦ ⟨?_, ?_⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hev⟩
    refine ⟨c₁ * (2 : ℝ) ^ (-χ), mul_pos hc₁ (Real.rpow_pos_of_pos two_pos _), c₂, hc₂, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with k ⟨hl, hu⟩ hk
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (hrpow hk hχ).2 hc₁.le],
      hu.trans (mul_le_mul_of_nonneg_left (hrpow hk hχ).1 hc₂.le)⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hev⟩
    refine ⟨c₁, hc₁, c₂ * (2 : ℝ) ^ χ, mul_pos hc₂ (Real.rpow_pos_of_pos two_pos _), ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with k ⟨hl, hu⟩ hk
    have hr2 : (k : ℝ) ^ (-χ) ≤ (2 : ℝ) ^ χ * (k + 1 : ℝ) ^ (-χ) := by
      rw [show (k : ℝ) ^ (-χ) = (2 : ℝ) ^ χ * ((2 : ℝ) ^ (-χ) * (k : ℝ) ^ (-χ)) by
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]]
      exact mul_le_mul_of_nonneg_left (hrpow hk hχ).2 (Real.rpow_nonneg two_pos.le _)
    exact ⟨(mul_le_mul_of_nonneg_left (hrpow hk hχ).1 hc₁.le).trans hl,
      by nlinarith [mul_le_mul_of_nonneg_left hr2 hc₂.le]⟩

end Conditions

/-! ### 2. Active-support expectation identity and elementary tail bounds -/

section ActiveSupportExpectation

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    1 - (1 - x) ^ N ≤ (N : ℝ) * x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hpow : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [show 1 - (1 - x) ^ (n + 1) = (1 - (1 - x) ^ n) + (1 - x) ^ n * x by ring, Nat.cast_succ]
    nlinarith

private lemma one_sub_pow_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    0 ≤ 1 - (1 - x) ^ N := by
  linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1) (n := N)]

private lemma pmf_toReal_le_one (μ : PMF ℕ) (k : ℕ) : (μ k).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one k)

private lemma hasSum_pmf_toReal (μ : PMF ℕ) : HasSum (fun k ↦ (μ k).toReal) 1 := by
  have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h

private lemma summable_one_sub_pow_pmf (μ : PMF ℕ) (N : ℕ) :
    Summable fun k : ℕ ↦ 1 - (1 - (μ k).toReal) ^ N :=
  ((hasSum_pmf_toReal μ).summable.mul_left (N : ℝ)).of_nonneg_of_le
    (fun k ↦ one_sub_pow_nonneg ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N)
    (fun k ↦ one_sub_pow_le_mul ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N)

/-- Under injective `r`, `rateLaw μ r` assigns mass `μ k` to the singleton `{r k}`. -/
theorem rateLaw_singleton (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r) (k : ℕ) :
    rateLaw μ r {r k} = μ k := by
  rw [rateLaw_def,
    Measure.map_apply (Measurable.of_discrete (f := r)) (measurableSet_singleton _),
    show r ⁻¹' {r k} = {k} from Set.ext fun _ ↦ ⟨fun h ↦ hr_inj h, fun h ↦ h ▸ rfl⟩,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private lemma mem_activeSupport_set_eq {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N k : ℕ) :
    {R : ℕ → ℝ | k ∈ activeSupport r N R} =
      (Set.pi (Finset.range N : Set ℕ) fun _ ↦ ({r k}ᶜ : Set ℝ))ᶜ := by
  ext R
  simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
    mem_singleton_iff, not_forall, not_not, mem_activeSupport_iff hr_inj, empCount_def,
    Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
    (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi, hRi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hRi⟩⟩⟩

/-- Measurability of the event `{R | k ∈ activeSupport r N R}` for injective `r`. -/
theorem measurableSet_mem_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N k : ℕ) : MeasurableSet {R : ℕ → ℝ | k ∈ activeSupport r N R} := by
  rw [mem_activeSupport_set_eq hr_inj N k]
  exact (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    (measurableSet_singleton _).compl).compl

/-- Exact probability that index `k` belongs to `activeSupport r N R`: `1 - (1 - μ_k) ^ N`. -/
theorem disorderLaw_mem_activeSupport (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N k : ℕ) :
    disorderLaw μ r {R | k ∈ activeSupport r N R} =
      ENNReal.ofReal (1 - (1 - (μ k).toReal) ^ N) := by
  have hpi : MeasurableSet (Set.pi (Finset.range N : Set ℕ) fun _ ↦ ({r k}ᶜ : Set ℝ)) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ (measurableSet_singleton _).compl
  rw [mem_activeSupport_set_eq hr_inj N k, measure_compl hpi (measure_ne_top _ _), measure_univ,
    disorderLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ (measurableSet_singleton _).compl,
    Finset.prod_const, Finset.card_range,
    measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
    rateLaw_singleton μ hr_inj k]
  have hμ1 : (μ k).toReal ≤ 1 := pmf_toReal_le_one μ k
  rw [show 1 - μ k = ENNReal.ofReal (1 - (μ k).toReal) by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (μ.apply_ne_top k)],
    ← ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ (pow_nonneg (by linarith) N),
    ENNReal.ofReal_one]

private lemma ofReal_sum_activeSupport_eq_tsum {r : ℕ → ℝ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (N : ℕ) (R : ℕ → ℝ) :
    ENNReal.ofReal (∑ k ∈ activeSupport r N R, w k) =
      ∑' k : ℕ, ({R' : ℕ → ℝ | k ∈ activeSupport r N R'}).indicator
        (fun _ ↦ ENNReal.ofReal (w k)) R := by
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw k, tsum_eq_sum (s := activeSupport r N R)]
  · exact Finset.sum_congr rfl fun k hk ↦
      (Set.indicator_of_mem hk (fun _ ↦ ENNReal.ofReal (w k))).symm
  · exact fun k hk ↦ Set.indicator_of_notMem hk (fun _ ↦ ENNReal.ofReal (w k))

/-- Exact Lebesgue-integral identity for any nonnegative weighted sum over `activeSupport r N R`.
-/
theorem lintegral_sum_activeSupport (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (N : ℕ) :
    ∫⁻ R, ENNReal.ofReal (∑ k ∈ activeSupport r N R, w k) ∂disorderLaw μ r =
      ∑' k : ℕ, ENNReal.ofReal (w k * (1 - (1 - (μ k).toReal) ^ N)) := by
  simp_rw [ofReal_sum_activeSupport_eq_tsum hw N]
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator
    (measurableSet_mem_activeSupport hr_inj N k)).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator_const (measurableSet_mem_activeSupport hr_inj N k),
    disorderLaw_mem_activeSupport μ hr_inj N k, ENNReal.ofReal_mul (hw k)]

/-- Measurability of the weighted active-support sum `R ↦ ∑ k ∈ activeSupport r N R, w k` for
nonnegative `w`. -/
theorem measurable_sum_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (N : ℕ) :
    Measurable fun R : ℕ → ℝ ↦ ∑ k ∈ activeSupport r N R, w k := by
  have heq : (fun R : ℕ → ℝ ↦ ∑ k ∈ activeSupport r N R, w k) =
      fun R ↦ (∑' k : ℕ, ({R' : ℕ → ℝ | k ∈ activeSupport r N R'}).indicator
        (fun _ ↦ ENNReal.ofReal (w k)) R).toReal := by
    funext R; rw [← ofReal_sum_activeSupport_eq_tsum hw N R,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hw k)]
  rw [heq]
  exact (Measurable.tsum fun k ↦
    measurable_const.indicator (measurableSet_mem_activeSupport hr_inj N k)).ennreal_toReal

private lemma measurable_card_activeSupport {r : ℕ → ℝ} (hr_inj : Function.Injective r) (N : ℕ) :
    Measurable fun R : ℕ → ℝ ↦ ((activeSupport r N R).card : ℝ) := by
  simpa using measurable_sum_activeSupport hr_inj (fun _ : ℕ ↦ zero_le_one) N

private lemma lintegral_card_activeSupport_eq_ofReal_integral (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N : ℕ) :
    ∫⁻ R, ENNReal.ofReal ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r =
      ENNReal.ofReal (∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (measurable_card_activeSupport hr_inj N).aestronglyMeasurable, ENNReal.ofReal_toReal]
  refine (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (N : ℝ)))).ne
  exact (lintegral_mono fun R ↦ ENNReal.ofReal_le_ofReal
    (Nat.cast_le.mpr (card_activeSupport_le r N R))).trans_eq
    (by rw [lintegral_const, measure_univ, mul_one])

/-- Exact expectation identity for `|activeSupport r N R|`: `E[Z_N] = ∑' k, (1 - (1 - μ_k) ^ N)`.
-/
theorem integral_card_activeSupport (μ : PMF ℕ) {r : ℕ → ℝ} (hr_inj : Function.Injective r)
    (N : ℕ) :
    ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r =
      ∑' k : ℕ, (1 - (1 - (μ k).toReal) ^ N) := by
  have hlint : ∫⁻ R, ENNReal.ofReal ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r =
      ENNReal.ofReal (∑' k : ℕ, (1 - (1 - (μ k).toReal) ^ N)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] using
      (lintegral_sum_activeSupport μ hr_inj (fun _ : ℕ ↦ zero_le_one) N).trans
        (by simp_rw [one_mul]; exact (ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ one_sub_pow_nonneg ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N)
          (summable_one_sub_pow_pmf μ N)).symm)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (measurable_card_activeSupport hr_inj N).aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
      one_sub_pow_nonneg ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N)]

/-- Summability of the shifted power-law tail `k ↦ (k + M + 1) ^ (-χ)` for `χ > 1`. -/
theorem summable_shifted_rpow_neg {χ : ℝ} (hχ : 1 < χ) (M : ℕ) :
    Summable fun k : ℕ ↦ (k + M + 1 : ℝ) ^ (-χ) := by
  refine ((Real.summable_one_div_nat_add_rpow (M + 1 : ℝ) χ).mpr hχ).congr fun k ↦ ?_
  have hpos : (0 : ℝ) < (k : ℝ) + (M + 1 : ℝ) := by positivity
  rw [abs_of_pos hpos, one_div, ← Real.rpow_neg hpos.le, add_assoc]

/-- Integral-comparison upper bound on the shifted `p`-series tail for `χ > 1` and `M ≥ 1`. -/
theorem pseries_tail_le {χ : ℝ} (hχ : 1 < χ) {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, ((k + M + 1 : ℝ) ^ (-χ)) ≤ (χ - 1)⁻¹ * (M : ℝ) ^ (1 - χ) := by
  have hstep (x : ℝ) (hx : 0 < x) :
      (χ - 1) * (x + 1) ^ (-χ) ≤ x ^ (1 - χ) - (x + 1) ^ (1 - χ) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - χ)) (Icc x (x + 1)) := fun t ht ↦
      (Real.continuousAt_rpow_const t (1 - χ)
        (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ (1 - χ)) (Ioo x (x + 1)) := fun _ ht ↦
      (Real.hasDerivAt_rpow_const
        (Or.inl (lt_trans hx ht.1).ne')).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ (1 - χ)) (by linarith) hcont
      hdiff
    have hderiv : deriv (fun t : ℝ ↦ t ^ (1 - χ)) c = (1 - χ) * c ^ (-χ) := by
      simpa only [sub_sub_cancel_left] using (Real.hasDerivAt_rpow_const (x := c) (p := 1 - χ)
        (Or.inl (lt_trans hx hc.1).ne')).deriv
    rw [hderiv, show (x + 1) - x = 1 by ring, div_one] at hslope
    rw [show x ^ (1 - χ) - (x + 1) ^ (1 - χ) = (χ - 1) * c ^ (-χ) by linarith]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_trans hx hc.1) hc.2.le (by linarith)) (by linarith)
  refine le_of_tendsto (summable_shifted_rpow_neg hχ M).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have htele : (χ - 1) * ∑ k ∈ Finset.range n, (k + M + 1 : ℝ) ^ (-χ) ≤
      (M : ℝ) ^ (1 - χ) - (n + M : ℝ) ^ (1 - χ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ by
      simpa only [add_assoc, add_comm (1 : ℝ) (M : ℝ)] using
        hstep (k + M : ℝ) (by positivity)).trans_eq ?_
    induction n with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, ihm, Nat.cast_succ]; ring
  have hχpos : 0 < χ - 1 := by linarith
  have hlt : (χ - 1) * ∑ k ∈ Finset.range n, (k + M + 1 : ℝ) ^ (-χ) ≤ (M : ℝ) ^ (1 - χ) := by
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ (n + M : ℝ)) (1 - χ)]
  exact (by field_simp [hχpos.ne'] :
    ∑ k ∈ Finset.range n, (k + M + 1 : ℝ) ^ (-χ) =
      (χ - 1)⁻¹ * ((χ - 1) * ∑ k ∈ Finset.range n, (k + M + 1 : ℝ) ^ (-χ))).trans_le
    (mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hχpos.le))

end ActiveSupportExpectation

/-! ### 3. Expectation bounds and Lemma 2.1 -/

section LemmaTwoOne

/-- Under `ConditionII μ γ δ` and injective `r`, `E[|activeSupport r N R|] ≤ C * N ^ (max γ δ)`
for all `N ≥ 1`. -/
theorem integral_card_activeSupport_le_of_conditionII {μ : PMF ℕ} {r : ℕ → ℝ} {γ δ : ℝ}
    (hr_inj : Function.Injective r) (hII : ConditionII μ γ δ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≤ C * (N : ℝ) ^ (max γ δ) := by
  obtain ⟨⟨hγ0, _⟩, ⟨_, _⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := conditionII_iff.mp hII
  obtain ⟨ε₀, hε₀, hbound⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hC₁.and hC₂))
  set N₀ : ℕ := Nat.ceil ε₀⁻¹ + 1
  set C : ℝ := max C₁ 0 + max C₂ 0 + (N₀ : ℝ) + 1
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  rw [integral_card_activeSupport μ hr_inj N]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hNlarge : N₀ ≤ N
  · have hdist : dist ((N : ℝ)⁻¹) (0 : ℝ) < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hNpos)]
      exact (inv_lt_comm₀ hNpos hε₀).mpr (by
        linarith [Nat.le_ceil ε₀⁻¹, show (Nat.ceil ε₀⁻¹ + 1 : ℝ) ≤ N by exact_mod_cast hNlarge])
    obtain ⟨hb1, hb2⟩ := hbound hdist (inv_pos.mpr hNpos)
    have hsum_le : Summable fun k : ℕ ↦ if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0 :=
      (hasSum_pmf_toReal μ).summable.of_nonneg_of_le
        (fun _ ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl])
        (fun _ ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
    have hsum_gt : Summable fun k : ℕ ↦ if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0 :=
      ((hasSum_pmf_toReal μ).summable.mul_left (N : ℝ)).of_nonneg_of_le
        (fun _ ↦ by split_ifs; exacts [zero_le_one, le_rfl]) fun k ↦ by
          split_ifs with hlt
          · linarith [mul_inv_cancel₀ hNpos.ne', mul_le_mul_of_nonneg_left hlt.le hNpos.le]
          · exact mul_nonneg hNpos.le ENNReal.toReal_nonneg
    have hpt (k : ℕ) : 1 - (1 - (μ k).toReal) ^ N ≤
        (N : ℝ) * (if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0) +
          (if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0) := by
      by_cases hle : (μ k).toReal ≤ (N : ℝ)⁻¹
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle), add_zero]
        exact one_sub_pow_le_mul ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
          ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_not_ge hle) h, mul_zero, zero_add]
        linarith [pow_nonneg (by linarith [pmf_toReal_le_one μ k] : 0 ≤ 1 - (μ k).toReal) N]
    have h1 : ∑' k : ℕ, (1 - (1 - (μ k).toReal) ^ N) ≤
        (N : ℝ) * (∑' k : ℕ, if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0) +
          ∑' k : ℕ, if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0 :=
      ((summable_one_sub_pow_pmf μ N).tsum_le_tsum hpt
        ((hsum_le.mul_left (N : ℝ)).add hsum_gt)).trans_eq
        (by rw [Summable.tsum_add (hsum_le.mul_left _) hsum_gt, tsum_mul_left])
    rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le, neg_neg] at hb1
    have hγ_le : (N : ℝ) ^ γ ≤ (N : ℝ) ^ (max γ δ) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (le_max_left _ _)
    have hterm1 : (N : ℝ) * (∑' k : ℕ, if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0) ≤
        max C₁ 0 * (N : ℝ) ^ (max γ δ) := by
      have heq : (N : ℝ) * (∑' k : ℕ, if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0) =
          (N : ℝ) ^ γ * ((N : ℝ) ^ (1 - γ) *
            ∑' k : ℕ, if (μ k).toReal ≤ (N : ℝ)⁻¹ then (μ k).toReal else 0) := by
        rw [← mul_assoc, ← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
      rw [heq]
      exact (mul_le_mul_of_nonneg_left (hb1.trans (le_max_left _ _))
        (Real.rpow_nonneg hNpos.le _)).trans (by nlinarith [le_max_right C₁ 0])
    rw [Real.inv_rpow hNpos.le] at hb2
    have hposδ : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
    have hδ_le : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (max γ δ) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (le_max_right _ _)
    have hterm2 : (∑' k : ℕ, if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0) ≤
        max C₂ 0 * (N : ℝ) ^ (max γ δ) := by
      have heq : (∑' k : ℕ, if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0) =
          (N : ℝ) ^ δ * (((N : ℝ) ^ δ)⁻¹ *
            ∑' k : ℕ, if (N : ℝ)⁻¹ < (μ k).toReal then (1 : ℝ) else 0) := by
        field_simp [hposδ.ne']
      rw [heq]
      exact (mul_le_mul_of_nonneg_left (hb2.trans (le_max_left _ _)) hposδ.le).trans
        (by nlinarith [le_max_right C₂ 0])
    exact (by linarith [h1, hterm1, hterm2] :
      ∑' k : ℕ, (1 - (1 - (μ k).toReal) ^ N) ≤ (max C₁ 0 + max C₂ 0) * (N : ℝ) ^ (max γ δ)).trans
      (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [Nat.cast_nonneg (α := ℝ) N₀])
        (Real.rpow_nonneg hNpos.le _))
  · have hsum_leN : ∑' k : ℕ, (1 - (1 - (μ k).toReal) ^ N) ≤ (N : ℝ) :=
      ((summable_one_sub_pow_pmf μ N).tsum_le_tsum
        (fun k ↦ one_sub_pow_le_mul ENNReal.toReal_nonneg (pmf_toReal_le_one μ k) N)
        ((hasSum_pmf_toReal μ).summable.mul_left (N : ℝ))).trans_eq
        (by rw [tsum_mul_left, (hasSum_pmf_toReal μ).tsum_eq, mul_one])
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (max γ δ) :=
      Real.one_le_rpow hNge1 (lt_of_lt_of_le hγ0 (le_max_left γ δ)).le
    have hNlt : (N : ℝ) ≤ C := by
      have : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_not_ge hNlarge
      simp only [C]; linarith [le_max_right C₁ 0, le_max_right C₂ 0]
    nlinarith [show 0 < C by positivity]

/-- Sharp expectation bound under `ConditionIII μ χ`: `E[|activeSupport r N R|] ≤ C * N ^ (1 / χ)`
for all `N ≥ 1`. -/
theorem integral_card_activeSupport_le_of_conditionIII {μ : PMF ℕ} {r : ℕ → ℝ} {χ : ℝ}
    (hr_inj : Function.Injective r) (hIII : ConditionIII μ χ) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≤ C * (N : ℝ) ^ (1 / χ) := by
  obtain ⟨hχ, _, _, c₂, _, hev⟩ := conditionIII_iff.mp hIII
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  set S₀ : ℝ := ∑ k ∈ Finset.range K₀, (μ k).toReal * (k + 1 : ℝ) ^ χ
  set C₂ : ℝ := max c₂ S₀ + 1
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _)
  have hC₂_pos : 0 < C₂ := by simp only [C₂]; linarith [le_max_right c₂ S₀]
  have hμ_all (k : ℕ) : (μ k).toReal ≤ C₂ * (k + 1 : ℝ) ^ (-χ) := by
    by_cases hk : K₀ ≤ k
    · exact (hK₀ k hk).2.trans (mul_le_mul_of_nonneg_right
        (by simp only [C₂]; linarith [le_max_left c₂ S₀]) (Real.rpow_nonneg (by positivity) _))
    · have h1 : (μ k).toReal * (k + 1 : ℝ) ^ χ ≤ S₀ :=
        Finset.single_le_sum (f := fun j : ℕ ↦ (μ j).toReal * (j + 1 : ℝ) ^ χ)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by positivity) _))
          (Finset.mem_range.mpr (lt_of_not_ge hk))
      have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [show (μ k).toReal = ((μ k).toReal * (k + 1 : ℝ) ^ χ) * (k + 1 : ℝ) ^ (-χ) by
        rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]]
      exact mul_le_mul_of_nonneg_right (by simp only [C₂]; linarith [le_max_right c₂ S₀])
        (Real.rpow_nonneg hpos.le _)
  refine ⟨2 + C₂ * (χ - 1)⁻¹, add_pos two_pos (mul_pos hC₂_pos (inv_pos.mpr (by linarith))),
    fun N hN ↦ ?_⟩
  rw [integral_card_activeSupport μ hr_inj N]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / χ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  set M : ℕ := Nat.ceil ((N : ℝ) ^ (1 / χ))
  have hM_ge_rpow : (N : ℝ) ^ (1 / χ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_ge1 : 1 ≤ M := by exact_mod_cast hNpow_ge1.trans hM_ge_rpow
  rw [← (summable_one_sub_pow_pmf μ N).sum_add_tsum_nat_add M]
  have hhead : ∑ k ∈ Finset.range M, (1 - (1 - (μ k).toReal) ^ N) ≤ 2 * (N : ℝ) ^ (1 / χ) :=
    (Finset.sum_le_sum fun k _ ↦ (by
      linarith [pow_nonneg (by linarith [pmf_toReal_le_one μ k] : 0 ≤ 1 - (μ k).toReal) N] :
      1 - (1 - (μ k).toReal) ^ N ≤ (1 : ℝ))).trans
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one];
          linarith [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) ^ (1 / χ) by positivity)])
  have hpt (k : ℕ) : 1 - (1 - (μ (k + M)).toReal) ^ N ≤
      (N : ℝ) * C₂ * (k + M + 1 : ℝ) ^ (-χ) :=
    ((one_sub_pow_le_mul ENNReal.toReal_nonneg (pmf_toReal_le_one μ _) N).trans
      (mul_le_mul_of_nonneg_left (hμ_all (k + M)) hNpos.le)).trans_eq (by push_cast; ring)
  have hM_rpow : (M : ℝ) ^ (1 - χ) ≤ (N : ℝ) ^ (1 / χ - 1) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_rpow (by linarith)).trans_eq
      (by rw [← Real.rpow_mul hNpos.le]; congr 1; field_simp [show χ ≠ 0 by linarith])
  have htail : ∑' k : ℕ, (1 - (1 - (μ (k + M)).toReal) ^ N) ≤
      C₂ * (χ - 1)⁻¹ * (N : ℝ) ^ (1 / χ) :=
    (((summable_one_sub_pow_pmf μ N).comp_injective (add_left_injective M)).tsum_le_tsum hpt
      ((summable_shifted_rpow_neg hχ M).mul_left ((N : ℝ) * C₂))).trans
      (by rw [tsum_mul_left]
          refine (mul_le_mul_of_nonneg_left ((pseries_tail_le hχ hM_ge1).trans
            (mul_le_mul_of_nonneg_left hM_rpow (inv_nonneg.mpr (by linarith))))
            (by positivity)).trans_eq ?_
          rw [show (N : ℝ) * C₂ * ((χ - 1)⁻¹ * (N : ℝ) ^ (1 / χ - 1)) =
            C₂ * (χ - 1)⁻¹ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / χ - 1)) by
              rw [Real.rpow_one]; ring,
            ← Real.rpow_add hNpos, add_sub_cancel])
  linarith

private lemma tendsto_liminf_card_activeSupport_of_expectation_bound {μ : PMF ℕ} {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) {θ C : ℝ}
    (hE : ∀ N : ℕ, 1 ≤ N →
      ∫ R, ((activeSupport r N R).card : ℝ) ∂disorderLaw μ r ≤ C * (N : ℝ) ^ θ) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦
      disorderLaw μ r {R | ((activeSupport r N R).card : ℝ) * (N : ℝ) ^ (-θ) ≤ ε⁻¹}) atTop)
      (𝓝[>] 0) (𝓝 1) := by
  set E : ℝ → ℕ → Set (ℕ → ℝ) :=
    fun ε N ↦ {R | ((activeSupport r N R).card : ℝ) * (N : ℝ) ^ (-θ) ≤ ε⁻¹}
  have hlower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      1 - ENNReal.ofReal (ε * C) ≤
        Filter.liminf (fun N : ℕ ↦ disorderLaw μ r (E ε N)) atTop := by
    filter_upwards [self_mem_nhdsWithin] with ε hε_pos
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hcard_m := measurable_card_activeSupport hr_inj N
    have hS_meas : MeasurableSet (E ε N) :=
      measurableSet_le (hcard_m.mul measurable_const) measurable_const
    have hsub : (E ε N)ᶜ ⊆ {R | ENNReal.ofReal (ε⁻¹ * (N : ℝ) ^ θ) ≤
        ENNReal.ofReal ((activeSupport r N R).card : ℝ)} := fun R hR ↦ by
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hR ⊢
      have hmul := mul_lt_mul_of_pos_right hR (Real.rpow_pos_of_pos hNpos θ)
      rw [mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact ENNReal.ofReal_le_ofReal hmul.le
    have hpos_t : 0 < ε⁻¹ * (N : ℝ) ^ θ :=
      mul_pos (inv_pos.mpr hε_pos) (Real.rpow_pos_of_pos hNpos θ)
    have h1 : ENNReal.ofReal (ε⁻¹ * (N : ℝ) ^ θ) * disorderLaw μ r (E ε N)ᶜ ≤
        ENNReal.ofReal (C * (N : ℝ) ^ θ) :=
      (mul_le_mul_right (measure_mono hsub) _).trans
        ((mul_meas_ge_le_lintegral hcard_m.ennreal_ofReal _).trans
          ((lintegral_card_activeSupport_eq_ofReal_integral μ hr_inj N).trans_le
            (ENNReal.ofReal_le_ofReal (hE N hN))))
    have hcompl_le : disorderLaw μ r (E ε N)ᶜ ≤ ENNReal.ofReal (ε * C) := by
      have hdiv : disorderLaw μ r (E ε N)ᶜ ≤
          ENNReal.ofReal (C * (N : ℝ) ^ θ) / ENNReal.ofReal (ε⁻¹ * (N : ℝ) ^ θ) :=
        (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos_t).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact h1)
      refine hdiv.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos hpos_t]
      congr 1; field_simp [hε_pos.ne', (Real.rpow_pos_of_pos hNpos θ).ne']
    rw [← compl_compl (E ε N), measure_compl hS_meas.compl (measure_ne_top _ _), measure_univ]
    exact tsub_le_tsub_left hcompl_le 1
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Filter.liminf (fun N : ℕ ↦ disorderLaw μ r (E ε N)) atTop ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ Filter.liminf_le_of_frequently_le'
      (Filter.Eventually.of_forall fun _ ↦ prob_le_one (μ := disorderLaw μ r)).frequently
  have htend_low : Tendsto (fun ε : ℝ ↦ (1 : ℝ≥0∞) - ENNReal.ofReal (ε * C)) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul_const C
    have hof : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (ε * C)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (ε * C)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hmul
      rwa [ENNReal.ofReal_zero] at h1
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hof (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower hupper

private lemma tendsto_liminf_of_exp_lower {A : ℝ → ℕ → Set (ℕ → ℝ)} {μ : PMF ℕ} {r : ℕ → ℝ}
    {p : ℝ} (hp : 0 < p) (M : ℝ)
    (hstep : ∀ ε > 0, ∀ N : ℕ, 1 ≤ N → ε ^ p * M ≤ (N : ℝ) →
      ENNReal.ofReal ((1 + (-(ε ^ p * M)) / (N : ℝ)) ^ N) ≤ disorderLaw μ r (A ε N)) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦ disorderLaw μ r (A ε N)) atTop)
      (𝓝[>] 0) (𝓝 1) := by
  have hlower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(ε ^ p * M))) ≤
        Filter.liminf (fun N : ℕ ↦ disorderLaw μ r (A ε N)) atTop := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have htend_exp : Tendsto (fun N : ℕ ↦
        ENNReal.ofReal ((1 + (-(ε ^ p * M)) / (N : ℝ)) ^ N)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(ε ^ p * M))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (Real.tendsto_one_add_div_pow_exp (-(ε ^ p * M)))
    rw [← htend_exp.liminf_eq]
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (ε ^ p * M)))] with N hN
    exact hstep ε hε N ((le_max_left _ _).trans hN)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN))
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Filter.liminf (fun N : ℕ ↦ disorderLaw μ r (A ε N)) atTop ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ Filter.liminf_le_of_frequently_le'
      (Filter.Eventually.of_forall fun _ ↦ prob_le_one (μ := disorderLaw μ r)).frequently
  have htend_low : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (-(ε ^ p * M))))
      (𝓝[>] 0) (𝓝 1) := by
    have hrpow : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun ε : ℝ ↦ -(ε ^ p * M)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, neg_zero] using (hrpow.mul_const M).neg
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-(ε ^ p * M))) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ε : ℝ ↦ Real.exp (-(ε ^ p * M))) (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp harg
      rwa [Real.exp_zero] at h1
    have hcomp : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (-(ε ^ p * M))))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto 1).comp hexp
    rwa [ENNReal.ofReal_one] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower hupper

/-- Probabilistic lower tail bound for `minRate` under `ConditionI`. -/
theorem lemma_2_1_minRate {μ : PMF ℕ} {r : ℕ → ℝ} {α β : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hI : ConditionI μ r α β) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦
      disorderLaw μ r {R | ε ≤ minRate r N R * (N : ℝ) ^ (1 / α)}) atTop) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hα, _, hsum_neg, _⟩ := conditionI_iff.mp hI
  set M : ℝ := ∑' k : ℕ, (μ k).toReal * (r k) ^ (-α)
  have hM_nn : 0 ≤ M := tsum_nonneg fun k ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)
  have htail (t : ℝ) (ht : 0 < t) : rateLaw μ r (Iio t) ≤ ENNReal.ofReal (t ^ α * M) := by
    rw [rateLaw_def, Measure.map_apply (Measurable.of_discrete (f := r)) measurableSet_Iio,
      PMF.toMeasure_apply μ MeasurableSet.of_discrete]
    have hpt (k : ℕ) : (r ⁻¹' Iio t).indicator (fun j ↦ μ j) k ≤
        ENNReal.ofReal (t ^ α * ((μ k).toReal * (r k) ^ (-α))) := by
      by_cases hk : r k < t
      · rw [Set.indicator_of_mem (show k ∈ r ⁻¹' Iio t from hk)]
        have h1 : (1 : ℝ) ≤ t ^ α * (r k) ^ (-α) := by
          calc (1 : ℝ) = (r k) ^ α * (r k) ^ (-α) := by
                rw [← Real.rpow_add (hr_pos k), add_neg_cancel, Real.rpow_zero]
            _ ≤ t ^ α * (r k) ^ (-α) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (hr_pos k).le hk.le hα.le) (Real.rpow_nonneg (hr_pos k).le _)
        simpa only [ENNReal.ofReal_toReal (μ.apply_ne_top k)] using ENNReal.ofReal_le_ofReal
          (by nlinarith [ENNReal.toReal_nonneg (a := μ k)] :
            (μ k).toReal ≤ t ^ α * ((μ k).toReal * (r k) ^ (-α)))
      · rw [Set.indicator_of_notMem (show k ∉ r ⁻¹' Iio t from hk)]; exact zero_le
    exact (tsum_le_tsum hpt).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)))
        (hsum_neg.mul_left _), tsum_mul_left])
  refine tendsto_liminf_of_exp_lower hα M fun ε hε_pos N hN1 hge_M ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hnonneg_base : 0 ≤ 1 + (-(ε ^ α * M)) / (N : ℝ) := by
    rw [neg_div]; linarith [(div_le_one hNpos).mpr hge_M]
  set t : ℝ := ε * (N : ℝ) ^ (-(1 / α))
  have ht_pos : 0 < t := mul_pos hε_pos (Real.rpow_pos_of_pos hNpos _)
  have ht_pow : t ^ α * M = (ε ^ α * M) / (N : ℝ) := by
    rw [Real.mul_rpow hε_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
      show -(1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one]; ring
  have hpi_ae : (Set.pi (Finset.range N : Set ℕ) fun _ ↦ Ici t) ≤ᵐ[disorderLaw μ r]
      {R | ε ≤ minRate r N R * (N : ℝ) ^ (1 / α)} := by
    filter_upwards [ae_mem_range_disorderLaw μ r] with R hrange hpi
    have hmin_ge : t ≤ minRate r N R := by
      rw [minRate_eq_inf_range hN1 (fun i _ ↦ hrange i), Finset.le_inf'_iff]
      exact fun i hi ↦ hpi i (Finset.mem_coe.mpr hi)
    calc ε = t * (N : ℝ) ^ (1 / α) := by
          simp only [t, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ minRate r N R * (N : ℝ) ^ (1 / α) :=
        mul_le_mul_of_nonneg_right hmin_ge (Real.rpow_nonneg hNpos.le _)
  have hbase : ENNReal.ofReal (1 + (-(ε ^ α * M)) / (N : ℝ)) ≤ rateLaw μ r (Ici t) := by
    rw [Set.compl_Iio.symm, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
      show 1 + (-(ε ^ α * M)) / (N : ℝ) = 1 - (ε ^ α * M) / (N : ℝ) by ring, ← ht_pow,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left (htail t ht_pos) 1
  calc ENNReal.ofReal ((1 + (-(ε ^ α * M)) / (N : ℝ)) ^ N)
      ≤ (rateLaw μ r (Ici t)) ^ N := (ENNReal.ofReal_pow hnonneg_base N).trans_le
        (pow_le_pow_left' hbase N)
    _ = disorderLaw μ r (Set.pi (Finset.range N : Set ℕ) fun _ ↦ Ici t) := by
      rw [disorderLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Ici,
        Finset.prod_const, Finset.card_range]
    _ ≤ disorderLaw μ r {R | ε ≤ minRate r N R * (N : ℝ) ^ (1 / α)} := measure_mono_ae hpi_ae

/-- Probabilistic upper tail bound for `maxRate` under `ConditionI`. -/
theorem lemma_2_1_maxRate {μ : PMF ℕ} {r : ℕ → ℝ} {α β : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hI : ConditionI μ r α β) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦
      disorderLaw μ r {R | maxRate r N R * (N : ℝ) ^ (-(1 / β)) ≤ ε⁻¹}) atTop)
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨_, hβ, _, hsum_pos⟩ := conditionI_iff.mp hI
  set M : ℝ := ∑' k : ℕ, (μ k).toReal * (r k) ^ β
  have hM_nn : 0 ≤ M := tsum_nonneg fun k ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)
  have htail (t : ℝ) (ht : 0 < t) : rateLaw μ r (Ioi t) ≤ ENNReal.ofReal (t ^ (-β) * M) := by
    rw [rateLaw_def, Measure.map_apply (Measurable.of_discrete (f := r)) measurableSet_Ioi,
      PMF.toMeasure_apply μ MeasurableSet.of_discrete]
    have hpt (k : ℕ) : (r ⁻¹' Ioi t).indicator (fun j ↦ μ j) k ≤
        ENNReal.ofReal (t ^ (-β) * ((μ k).toReal * (r k) ^ β)) := by
      by_cases hk : t < r k
      · rw [Set.indicator_of_mem (show k ∈ r ⁻¹' Ioi t from hk)]
        have h1 : (1 : ℝ) ≤ t ^ (-β) * (r k) ^ β := by
          calc (1 : ℝ) = t ^ (-β) * t ^ β := by
                rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
            _ ≤ t ^ (-β) * (r k) ^ β :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hk.le hβ.le)
                (Real.rpow_nonneg ht.le _)
        simpa only [ENNReal.ofReal_toReal (μ.apply_ne_top k)] using ENNReal.ofReal_le_ofReal
          (by nlinarith [ENNReal.toReal_nonneg (a := μ k)] :
            (μ k).toReal ≤ t ^ (-β) * ((μ k).toReal * (r k) ^ β))
      · rw [Set.indicator_of_notMem (show k ∉ r ⁻¹' Ioi t from hk)]; exact zero_le
    exact (tsum_le_tsum hpt).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (hr_pos k).le _)))
        (hsum_pos.mul_left _), tsum_mul_left])
  refine tendsto_liminf_of_exp_lower hβ M fun ε hε_pos N hN1 hge_M ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hnonneg_base : 0 ≤ 1 + (-(ε ^ β * M)) / (N : ℝ) := by
    rw [neg_div]; linarith [(div_le_one hNpos).mpr hge_M]
  set t : ℝ := ε⁻¹ * (N : ℝ) ^ (1 / β)
  have ht_pos : 0 < t := mul_pos (inv_pos.mpr hε_pos) (Real.rpow_pos_of_pos hNpos _)
  have ht_pow : t ^ (-β) * M = (ε ^ β * M) / (N : ℝ) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hε_pos.le) (Real.rpow_nonneg hNpos.le _),
      Real.inv_rpow hε_pos.le, Real.rpow_neg hε_pos.le, inv_inv, ← Real.rpow_mul hNpos.le,
      show (1 / β) * (-β) = -1 by field_simp [hβ.ne'], Real.rpow_neg_one]; ring
  have hpi_ae : (Set.pi (Finset.range N : Set ℕ) fun _ ↦ Iic t) ≤ᵐ[disorderLaw μ r]
      {R | maxRate r N R * (N : ℝ) ^ (-(1 / β)) ≤ ε⁻¹} := by
    filter_upwards [ae_mem_range_disorderLaw μ r] with R hrange hpi
    have hmax_le : maxRate r N R ≤ t := by
      rw [maxRate_eq_sup_range hN1 (fun i _ ↦ hrange i), Finset.sup'_le_iff]
      exact fun i hi ↦ hpi i (Finset.mem_coe.mpr hi)
    calc maxRate r N R * (N : ℝ) ^ (-(1 / β))
        ≤ t * (N : ℝ) ^ (-(1 / β)) :=
          mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg hNpos.le _)
      _ = ε⁻¹ := by
        simp only [t, mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hbase : ENNReal.ofReal (1 + (-(ε ^ β * M)) / (N : ℝ)) ≤ rateLaw μ r (Iic t) := by
    rw [Set.compl_Ioi.symm, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      show 1 + (-(ε ^ β * M)) / (N : ℝ) = 1 - (ε ^ β * M) / (N : ℝ) by ring, ← ht_pow,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left (htail t ht_pos) 1
  calc ENNReal.ofReal ((1 + (-(ε ^ β * M)) / (N : ℝ)) ^ N)
      ≤ (rateLaw μ r (Iic t)) ^ N := (ENNReal.ofReal_pow hnonneg_base N).trans_le
        (pow_le_pow_left' hbase N)
    _ = disorderLaw μ r (Set.pi (Finset.range N : Set ℕ) fun _ ↦ Iic t) := by
      rw [disorderLaw_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic,
        Finset.prod_const, Finset.card_range]
    _ ≤ disorderLaw μ r {R | maxRate r N R * (N : ℝ) ^ (-(1 / β)) ≤ ε⁻¹} :=
      measure_mono_ae hpi_ae

/-- Probabilistic upper tail bound for `|activeSupport r N R|` under `ConditionII`. -/
theorem lemma_2_1_card_of_conditionII {μ : PMF ℕ} {r : ℕ → ℝ} {γ δ : ℝ}
    (hr_inj : Function.Injective r) (hII : ConditionII μ γ δ) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦
      disorderLaw μ r {R | ((activeSupport r N R).card : ℝ) * (N : ℝ) ^ (-max γ δ) ≤ ε⁻¹})
      atTop) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨_, _, hE⟩ := integral_card_activeSupport_le_of_conditionII hr_inj hII
  exact tendsto_liminf_card_activeSupport_of_expectation_bound hr_inj hE

/-- Probabilistic upper tail bound for `|activeSupport r N R|` under `ConditionIII` for any
exponent factor `υ > 1`. -/
theorem lemma_2_1_card_of_conditionIII {μ : PMF ℕ} {r : ℕ → ℝ} {χ υ : ℝ}
    (hr_inj : Function.Injective r) (hIII : ConditionIII μ χ) (hυ : 1 < υ) :
    Tendsto (fun ε : ℝ ↦ Filter.liminf (fun N : ℕ ↦
      disorderLaw μ r {R | ((activeSupport r N R).card : ℝ) * (N : ℝ) ^ (-(υ / (χ - 1))) ≤ ε⁻¹})
      atTop) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, hC, hE⟩ := integral_card_activeSupport_le_of_conditionIII hr_inj hIII
  have hχ : 1 < χ := (conditionIII_iff.mp hIII).1
  have hexp : 1 / χ ≤ υ / (χ - 1) := by
    linarith [one_div_lt_one_div_of_lt (by linarith : 0 < χ - 1) (by linarith : χ - 1 < χ),
      div_lt_div_of_pos_right hυ (by linarith : 0 < χ - 1)]
  exact tendsto_liminf_card_activeSupport_of_expectation_bound hr_inj fun N hN ↦
    (hE N hN).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp) hC.le)

end LemmaTwoOne

end Papers.arxiv_2402_01333
