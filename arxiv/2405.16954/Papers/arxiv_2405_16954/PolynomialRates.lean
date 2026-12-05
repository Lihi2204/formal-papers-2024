module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.ExpRateAnalysis

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial Step-Size Local Convergence Rates (`arXiv:2405.16954`)

This module formalizes Corollary `coro:local-rate`, optimal step-size exponent selection
`γ* = 2 * θ / (4 * θ - 1)`, and the nonconvex iterate-rate comparison from Section 5 of Junwen
Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex setting:
A time window-based analysis*, `arXiv:2405.16954` (2024):

1. **Subharmonic polynomial step sizes (`γ ∈ (2/3, 1)`)**: constructing a single `ε`-independent
   measurable event `R ⊆ boundedSubseqEvent x` with `P R = P (boundedSubseqEvent x)` (by a
   countable intersection of weighted `errorEvent` sets) on which for every `ε > 0`,
   `‖x^k - x^*‖ = o(1 / k^{Φ(γ,θ) - ε})`, `|f(x^k) - f(x^*)| = o(1 / k^{Ψ(γ,θ) - ε})`, and
   `‖∇f(x^k)‖^2 = o(1 / k^{Ψ(γ,θ) - ε})`.
2. **Harmonic step sizes (`γ = 1`, `θ = 1/2`, `α > 200 / C^2`)**: constructing a single
   `ε`-independent measurable event `R ⊆ boundedSubseqEvent x` with `P R = P (boundedSubseqEvent x)`
   on which for every `ε > 0`, `‖x^k - x^*‖ = o(log(k)^{1/2 + ε} / √k)`,
   `|f(x^k) - f(x^*)| = o(log(k)^{1 + ε} / k)`, and
   `‖∇f(x^k)‖^2 = o(log(k)^{1 + ε} / k)`.
3. **Optimal exponent choice and comparison**: `γ* = 2 * θ / (4 * θ - 1)` optimizes `polyRatePhi`
   and `polyRatePsi` for `θ ∈ (1/2, 1)`, and `polyRatePhi` dominates Tadić's exponent for
   `γ ∈ (2/3, 1)`.

## Main declarations

* `Papers.arxiv_2405_16954.local_rate_lt_one`: Part `(a)` of `coro:local-rate` (`2/3 < γ < 1`).
* `Papers.arxiv_2405_16954.local_rate_one`: Part `(b)` of `coro:local-rate` (`γ = 1`, `θ = 1/2`).
* `Papers.arxiv_2405_16954.local_rate`: unified statement of `coro:local-rate` (`2/3 < γ ≤ 1`).
* `Papers.arxiv_2405_16954.polyRate_optimal_gamma`,
  `Papers.arxiv_2405_16954.polyRatePhi_ge_tadic`: optimal `γ*` values and rate comparisons.

## Source correspondence

* `\label{coro:local-rate}` & `\label{proof:coro rate}` (`sgdm.tex`,
  lines 863–874, 1003–1028): `local_rate_lt_one`, `local_rate_one`, `local_rate`.
* Section 5.1 discussions (`sgdm.tex`, lines 880–885, 995): `polyRatePhi_ge_tadic`,
  `polyRate_optimal_gamma`.

## Formalization Notes

None. Defining `R` via a countable intersection over rational approximations `δ_n → 0` yields a
single event `R` independent of `ε > 0`, matching the quantifier order in `coro:local-rate`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2405_16954

section PolynomialScheduleHelpers

private lemma measure_iInter_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hmeas : ∀ n, MeasurableSet (A n)) (hprob : ∀ n, P (A n) = 1) :
    P (⋂ n : ℕ, A n) = 1 := by
  have hnull : ∀ n : ℕ, P (A n)ᶜ = 0 := fun n ↦ by
    rw [measure_compl (hmeas n) (measure_ne_top P _), measure_univ, hprob n, tsub_self]
  have hcompl : P (⋂ n : ℕ, A n)ᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null_iff.mpr hnull
  have hmeas_inter : MeasurableSet (⋂ n : ℕ, A n) := MeasurableSet.iInter hmeas
  have hsub := measure_compl hmeas_inter (measure_ne_top P _)
  rw [measure_univ, hcompl] at hsub
  have h1 : P (⋂ n : ℕ, A n) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact le_antisymm h1 (tsub_eq_zero_iff_le.mp hsub.symm)

private lemma isBigO_left_of_max {g b h : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (_hb : ∀ k, 0 ≤ b k)
    (hm : (fun k ↦ max (g k) (b k)) =O[atTop] h) :
    g =O[atTop] h := by
  refine Asymptotics.IsBigO.trans ?_ hm
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (hg k), Real.norm_of_nonneg (le_max_of_le_left (hg k))]
  exact le_max_left _ _

private lemma isBigO_right_of_max {a g h : ℕ → ℝ} (_ha : ∀ k, 0 ≤ a k) (hg : ∀ k, 0 ≤ g k)
    (hm : (fun k ↦ max (a k) (g k)) =O[atTop] h) :
    g =O[atTop] h := by
  refine Asymptotics.IsBigO.trans ?_ hm
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (hg k), Real.norm_of_nonneg (le_max_of_le_right (hg k))]
  exact le_max_right _ _

private lemma isLittleO_rpow_neg_of_lt {g : ℕ → ℝ} {a b : ℝ} (hba : b < a)
    (hg : g =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-a)) :
    g =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ b := by
  refine hg.trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(a - b))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hba)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc (k : ℝ) ^ (-(a - b))
        = (k : ℝ) ^ (-a + b) := by congr 1; ring
      _ = (k : ℝ) ^ (-a) * (k : ℝ) ^ b := Real.rpow_add hk_pos (-a) b
      _ = (k : ℝ) ^ (-a) / (1 / (k : ℝ) ^ b) := by rw [one_div, div_inv_eq_mul]
  · filter_upwards [eventually_ge_atTop 1] with k hk h0
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact False.elim ((one_div_pos.mpr (Real.rpow_pos_of_pos hk_pos b)).ne' h0)

private lemma isLittleO_rpow_of_timeClock_poly {g : ℕ → ℝ} {α β γ A B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (_hA : 0 < A) (hAB : B < (1 - γ) * A)
    (hg : g =O[atTop] fun k : ℕ ↦ timeClock (polyStepSchedule α β γ) k ^ (-A)) :
    g =o[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ B := by
  obtain ⟨c, hc, hc_ev⟩ := timeClock_polyStepSchedule_eventually_ge hα hβ hγ0 hγ1
  have hbigO : g =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-((1 - γ) * A)) := by
    refine hg.trans (Asymptotics.isBigO_iff.mpr ⟨c ^ (-A), ?_⟩)
    filter_upwards [eventually_ge_atTop 1, hc_ev] with k hk hclk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hclk_nn : 0 ≤ timeClock (polyStepSchedule α β γ) k :=
      timeClock_nonneg (fun i hi ↦ (polyStepSchedule_pos hα hβ hi).le) k
    have hck_pos : 0 < c * (k : ℝ) ^ (1 - γ) :=
      mul_pos hc (Real.rpow_pos_of_pos hk_pos (1 - γ))
    have hle : timeClock (polyStepSchedule α β γ) k ^ (-A) ≤
        (c * (k : ℝ) ^ (1 - γ)) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hck_pos hclk (by linarith)
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le] at hle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hclk_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    calc timeClock (polyStepSchedule α β γ) k ^ (-A)
        ≤ c ^ (-A) * (k : ℝ) ^ ((1 - γ) * (-A)) := hle
      _ = c ^ (-A) * (k : ℝ) ^ (-((1 - γ) * A)) := by congr 2; ring
  exact isLittleO_rpow_neg_of_lt hAB hbigO

private def polyRateDelta (γ : ℝ) (n : ℕ) : ℝ :=
  (3 * γ - 2) / ((n : ℝ) + 2)

private def polyRateR (γ : ℝ) (n : ℕ) : ℝ :=
  (2 * γ - 1) / (2 * (1 - γ)) - polyRateDelta γ n / (4 * (1 - γ))

private lemma polyRateR_props {γ : ℝ} (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1) (n : ℕ) :
    0 < polyRateDelta γ n ∧ polyRateDelta γ n < 3 * γ - 2 ∧
      1 / 2 < polyRateR γ n ∧ polyRateR γ n < (2 * γ - 1) / (2 * (1 - γ)) := by
  have h3γ : 0 < 3 * γ - 2 := by linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hδ_pos : 0 < polyRateDelta γ n := div_pos h3γ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lt : polyRateDelta γ n < 3 * γ - 2 := by
    dsimp only [polyRateDelta]
    rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_gt : 1 / 2 < polyRateR γ n := by
    dsimp only [polyRateR]
    have h4_pos : 0 < 4 * (1 - γ) := by positivity
    have h1 : (1 / 2 + polyRateDelta γ n / (4 * (1 - γ))) * (4 * (1 - γ)) =
        2 * (1 - γ) + polyRateDelta γ n := by
      rw [add_mul, div_mul_cancel₀ _ h4_pos.ne']
      ring
    have h2 : (2 * γ - 1) / (2 * (1 - γ)) * (4 * (1 - γ)) = 2 * (2 * γ - 1) := by
      calc (2 * γ - 1) / (2 * (1 - γ)) * (4 * (1 - γ))
          = (2 * γ - 1) / (2 * (1 - γ)) * (2 * (1 - γ)) * 2 := by ring
        _ = (2 * γ - 1) * 2 := by rw [div_mul_cancel₀ _ (by positivity)]
        _ = 2 * (2 * γ - 1) := by ring
    have hmul : (1 / 2 + polyRateDelta γ n / (4 * (1 - γ))) * (4 * (1 - γ)) <
        (2 * γ - 1) / (2 * (1 - γ)) * (4 * (1 - γ)) := by
      rw [h1, h2]
      linarith
    have hlt := lt_of_mul_lt_mul_right hmul h4_pos.le
    linarith
  have hr_lt : polyRateR γ n < (2 * γ - 1) / (2 * (1 - γ)) := by
    dsimp only [polyRateR]
    have hsub : 0 < polyRateDelta γ n / (4 * (1 - γ)) := by positivity
    linarith
  exact ⟨hδ_pos, hδ_lt, hr_gt, hr_lt⟩

private lemma polyRatePhi_lt_mul_ratePhi {γ θ ε : ℝ} (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1)
    (_hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hε : 0 < ε) {n : ℕ}
    (hn : polyRateDelta γ n < ε) :
    polyRatePhi γ θ - ε < (1 - γ) * ratePhi (polyRateR γ n) θ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr_half : (1 - γ) * (polyRateR γ n - 1 / 2) = 3 / 2 * γ - 1 - polyRateDelta γ n / 4 := by
    dsimp only [polyRateR]
    have e1 : (2 * γ - 1) / (2 * (1 - γ)) * (1 - γ) = (2 * γ - 1) / 2 := by
      rw [div_mul_eq_div_mul_one_div, mul_assoc, one_div_mul_cancel h1γ.ne', mul_one]
    have e2 : polyRateDelta γ n / (4 * (1 - γ)) * (1 - γ) = polyRateDelta γ n / 4 := by
      rw [div_mul_eq_div_mul_one_div, mul_assoc, one_div_mul_cancel h1γ.ne', mul_one]
    calc (1 - γ) * ((2 * γ - 1) / (2 * (1 - γ)) - polyRateDelta γ n / (4 * (1 - γ)) - 1 / 2)
        = (2 * γ - 1) / (2 * (1 - γ)) * (1 - γ) -
            polyRateDelta γ n / (4 * (1 - γ)) * (1 - γ) - (1 - γ) / 2 := by ring
      _ = (2 * γ - 1) / 2 - polyRateDelta γ n / 4 - (1 - γ) / 2 := by rw [e1, e2]
      _ = 3 / 2 * γ - 1 - polyRateDelta γ n / 4 := by ring
  have hδ_pos : 0 < polyRateDelta γ n := (polyRateR_props hγ0 hγ1 n).1
  have h1 : 3 / 2 * γ - 1 - ε < (1 - γ) * (polyRateR γ n - 1 / 2) := by linarith
  by_cases hhalf : θ = 1 / 2
  · rw [hhalf, polyRatePhi_half, ratePhi_half]
    exact h1
  · rw [polyRatePhi_of_ne hhalf, ratePhi_of_ne hhalf, mul_min_of_nonneg _ _ h1γ.le]
    have heq2 : (1 - γ) * ((1 - θ) / (2 * θ - 1)) = (1 - γ) * (1 - θ) / (2 * θ - 1) := by ring
    rw [heq2]
    refine lt_min ?_ ?_
    · exact lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) ε) h1
    · exact lt_of_lt_of_le (sub_lt_self _ hε) (min_le_right _ _)

private lemma polyRatePsi_lt_mul_ratePsi {γ θ ε : ℝ} (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1)
    (_hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hε : 0 < ε) {n : ℕ}
    (hn : polyRateDelta γ n < ε) :
    polyRatePsi γ θ - ε < (1 - γ) * ratePsi (polyRateR γ n) θ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr_two : (1 - γ) * (2 * polyRateR γ n) = 2 * γ - 1 - polyRateDelta γ n / 2 := by
    dsimp only [polyRateR]
    have e1 : (2 * γ - 1) / (2 * (1 - γ)) * (2 * (1 - γ)) = 2 * γ - 1 :=
      div_mul_cancel₀ _ (by positivity)
    have e2 : polyRateDelta γ n / (4 * (1 - γ)) * (2 * (1 - γ)) = polyRateDelta γ n / 2 := by
      rw [show (4 : ℝ) * (1 - γ) = 2 * (2 * (1 - γ)) by ring,
        ← div_div, div_mul_cancel₀ _ (by positivity)]
    calc (1 - γ) * (2 * ((2 * γ - 1) / (2 * (1 - γ)) - polyRateDelta γ n / (4 * (1 - γ))))
        = (2 * γ - 1) / (2 * (1 - γ)) * (2 * (1 - γ)) -
            polyRateDelta γ n / (4 * (1 - γ)) * (2 * (1 - γ)) := by ring
      _ = (2 * γ - 1) - polyRateDelta γ n / 2 := by rw [e1, e2]
  have hδ_pos : 0 < polyRateDelta γ n := (polyRateR_props hγ0 hγ1 n).1
  have h1 : 2 * γ - 1 - ε < (1 - γ) * (2 * polyRateR γ n) := by linarith
  by_cases hhalf : θ = 1 / 2
  · rw [hhalf, polyRatePsi_half, ratePsi_half]
    exact h1
  · rw [polyRatePsi_of_ne hhalf, ratePsi_of_ne hhalf, mul_min_of_nonneg _ _ h1γ.le]
    have heq2 : (1 - γ) * (1 / (2 * θ - 1)) = (1 - γ) / (2 * θ - 1) := by ring
    rw [heq2]
    refine lt_min ?_ ?_
    · exact lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) ε) h1
    · exact lt_of_lt_of_le (sub_lt_self _ hε) (min_le_right _ _)

private lemma isLittleO_log_rpow_div {denom : ℕ → ℝ} {p q : ℝ} (hpq : p < q)
    (hdenom : ∀ᶠ k : ℕ in atTop, denom k ≠ 0) :
    (fun k : ℕ ↦ Real.log (k : ℝ) ^ p / denom k) =o[atTop]
      fun k : ℕ ↦ Real.log (k : ℝ) ^ q / denom k := by
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · have hlim : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) ^ (-(q - p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hdenom] with k hk hdk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    calc Real.log (k : ℝ) ^ (-(q - p))
        = Real.log (k : ℝ) ^ (p - q) := by congr 1; ring
      _ = Real.log (k : ℝ) ^ p / Real.log (k : ℝ) ^ q := Real.rpow_sub hlog_pos p q
      _ = (Real.log (k : ℝ) ^ p / denom k) / (Real.log (k : ℝ) ^ q / denom k) :=
          (div_div_div_cancel_right₀ hdk _ _).symm
  · filter_upwards [eventually_ge_atTop 2, hdenom] with k hk hdk h0
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    exact False.elim (div_ne_zero (Real.rpow_pos_of_pos hlog_pos q).ne' hdk h0)

private lemma isBigO_harmonic_exp_inv {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 0 ≤ p) :
    (fun k : ℕ ↦ (timeClock (polyStepSchedule α β 1) k ^ (-p) *
        Real.exp ((1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k))⁻¹) =O[atTop]
      fun k : ℕ ↦ Real.log (k : ℝ) ^ p / Real.sqrt (k : ℝ) := by
  let C₁ : ℝ := α / ((1 + β) * Real.log 2) + α
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1β_pos : 0 < 1 + β := by linarith
  have hC₁_pos : 0 < C₁ := by positivity
  refine Asymptotics.isBigO_iff.mpr ⟨C₁ ^ p * Real.sqrt (1 + β), ?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ 2) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log zero_lt_two hk2
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog2_pos hlogk_ge
  have hbounds := timeClock_harmonic_bounds hα hβ hk1
  have hclk_pos : 0 < timeClock (polyStepSchedule α β 1) k :=
    timeClock_pos (fun j hj ↦ polyStepSchedule_pos hα hβ hj) hk1
  have hclk_upper : timeClock (polyStepSchedule α β 1) k ≤ C₁ * Real.log (k : ℝ) := by
    have hkβ_le : (k : ℝ) + β ≤ (1 + β) * (k : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hlog_kβ : Real.log ((k : ℝ) + β) ≤ Real.log (1 + β) + Real.log (k : ℝ) := by
      calc Real.log ((k : ℝ) + β) ≤ Real.log ((1 + β) * (k : ℝ)) :=
            Real.log_le_log (by positivity) hkβ_le
        _ = Real.log (1 + β) + Real.log (k : ℝ) := Real.log_mul h1β_pos.ne' hk_pos.ne'
    have h1_le_log : 1 ≤ Real.log (k : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlogk_ge
    have hconst_le : α / (1 + β) ≤ (α / ((1 + β) * Real.log 2)) * Real.log (k : ℝ) := by
      calc α / (1 + β) = (α / (1 + β)) * 1 := by ring
        _ ≤ (α / (1 + β)) * (Real.log (k : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1_le_log (by positivity)
        _ = (α / ((1 + β) * Real.log 2)) * Real.log (k : ℝ) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    calc timeClock (polyStepSchedule α β 1) k
        ≤ α / (1 + β) + α * Real.log ((k : ℝ) + β) - α * Real.log (1 + β) := hbounds.2
      _ ≤ α / (1 + β) + α * (Real.log (1 + β) + Real.log (k : ℝ)) - α * Real.log (1 + β) := by
          linarith [mul_le_mul_of_nonneg_left hlog_kβ hα.le]
      _ = α / (1 + β) + α * Real.log (k : ℝ) := by ring
      _ ≤ (α / ((1 + β) * Real.log 2)) * Real.log (k : ℝ) + α * Real.log (k : ℝ) := by
          linarith
      _ = C₁ * Real.log (k : ℝ) := by dsimp only [C₁]; ring
  have hclk_lower : α * Real.log (k : ℝ) - α * Real.log (1 + β) ≤
      timeClock (polyStepSchedule α β 1) k := by
    have hlog_k1β : Real.log (k : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) + β) := by
      apply Real.log_le_log hk_pos
      push_cast; linarith
    linarith [hbounds.1, mul_le_mul_of_nonneg_left hlog_k1β hα.le]
  have hpow_upper : timeClock (polyStepSchedule α β 1) k ^ p ≤
      C₁ ^ p * Real.log (k : ℝ) ^ p := by
    calc timeClock (polyStepSchedule α β 1) k ^ p
        ≤ (C₁ * Real.log (k : ℝ)) ^ p := Real.rpow_le_rpow hclk_pos.le hclk_upper hp
      _ = C₁ ^ p * Real.log (k : ℝ) ^ p := Real.mul_rpow hC₁_pos.le hlogk_pos.le
  have hexp_upper :
      Real.exp (-(1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k) ≤
        Real.sqrt (1 + β) * (Real.sqrt (k : ℝ))⁻¹ := by
    have harg : -(1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k ≤
        (1 / 2 : ℝ) * Real.log (1 + β) + (-(1 / 2 : ℝ)) * Real.log (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hclk_lower (by positivity : 0 ≤ 1 / (2 * α))
      have halg : (1 / (2 * α)) * (α * Real.log (k : ℝ) - α * Real.log (1 + β)) =
          (1 / 2 : ℝ) * Real.log (k : ℝ) - (1 / 2 : ℝ) * Real.log (1 + β) := by
        field_simp [hα.ne']
      linarith
    calc Real.exp (-(1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k)
        ≤ Real.exp ((1 / 2 : ℝ) * Real.log (1 + β) + (-(1 / 2 : ℝ)) * Real.log (k : ℝ)) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp (Real.log (1 + β) * (1 / 2 : ℝ)) *
            Real.exp (Real.log (k : ℝ) * (-(1 / 2 : ℝ))) := by
          rw [Real.exp_add]; congr 2 <;> ring
      _ = (1 + β) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_def_of_pos h1β_pos, ← Real.rpow_def_of_pos hk_pos]
      _ = Real.sqrt (1 + β) * (Real.sqrt (k : ℝ))⁻¹ := by
          rw [← Real.sqrt_eq_rpow, Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow]
  have hinv_eq : (timeClock (polyStepSchedule α β 1) k ^ (-p) *
      Real.exp ((1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k))⁻¹ =
      timeClock (polyStepSchedule α β 1) k ^ p *
        Real.exp (-(1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k) := by
    rw [mul_inv, Real.rpow_neg hclk_pos.le, inv_inv, ← Real.exp_neg, neg_mul]
  have hinv_nn : 0 ≤ (timeClock (polyStepSchedule α β 1) k ^ (-p) *
      Real.exp ((1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k))⁻¹ := by
    rw [hinv_eq]
    exact mul_nonneg (Real.rpow_nonneg hclk_pos.le p) (Real.exp_pos _).le
  have hrhs_nn : 0 ≤ Real.log (k : ℝ) ^ p / Real.sqrt (k : ℝ) :=
    div_nonneg (Real.rpow_nonneg hlogk_pos.le p) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hinv_nn, Real.norm_of_nonneg hrhs_nn, hinv_eq]
  calc timeClock (polyStepSchedule α β 1) k ^ p *
        Real.exp (-(1 / (2 * α)) * timeClock (polyStepSchedule α β 1) k)
      ≤ (C₁ ^ p * Real.log (k : ℝ) ^ p) * (Real.sqrt (1 + β) * (Real.sqrt (k : ℝ))⁻¹) :=
        mul_le_mul hpow_upper hexp_upper (Real.exp_pos _).le (by positivity)
    _ = C₁ ^ p * Real.sqrt (1 + β) * (Real.log (k : ℝ) ^ p / Real.sqrt (k : ℝ)) := by
        rw [div_eq_mul_inv]; ring

end PolynomialScheduleHelpers

section PolynomialLocalRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma local_rate_lt_one_step [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {L fLow lam nu σ α β γ : ℝ} {f : E → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1)
    (hx : IsSGDMProcess ℱ f lam nu (polyStepSchedule α β γ) x e)
    (he : IsSGDMNoise e ℱ P σ)
    {ω : Ω} (hbx : ω ∈ boundedSubseqEvent x)
    (hω_all : ∀ n, ω ∈ errorEvent (polyStepSchedule α β γ)
      (fun k ↦ timeClock (polyStepSchedule α β γ) k ^ polyRateR γ n) (canonicalWindow L lam nu) e)
    {θ : ℝ} (hθ : HasSmoothLojasiewiczAt f (limitIter x ω) θ) {ε : ℝ} (hε : 0 < ε) :
    (fun k : ℕ ↦ ‖x k ω - limitIter x ω‖) =o[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePhi γ θ - ε)) ∧
    (fun k : ℕ ↦ |f (x k ω) - f (limitIter x ω)|) =o[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε)) ∧
    (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε)) := by
  have hbasic := isBasicStepSize_polyStepSchedule hα hβ (by linarith) hγ1.le
  have hα_pos : ∀ k ≥ 1, 0 < polyStepSchedule α β γ k := fun k hk ↦ hbasic.pos hk
  have hα_anti : AntitoneOn (polyStepSchedule α β γ) (Set.Ici 1) := hbasic.antitoneOn
  have hα_ns : ¬ Summable (polyStepSchedule α β γ) := hbasic.not_summable
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := (hasSmoothLojasiewiczAt_iff.mp hθ).1
  have h3γ : 0 < 3 * γ - 2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε h3γ)
  have hδn : polyRateDelta γ n < ε := by
    dsimp only [polyRateDelta]
    have h1 : (3 * γ - 2) * (1 / ((n : ℝ) + 1)) < (3 * γ - 2) * (ε / (3 * γ - 2)) :=
      mul_lt_mul_of_pos_left hn h3γ
    have h2 : (3 * γ - 2) / ((n : ℝ) + 2) ≤ (3 * γ - 2) * (1 / ((n : ℝ) + 1)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
        h3γ.le
    rw [mul_div_cancel₀ _ h3γ.ne'] at h1
    exact h2.trans_lt h1
  have hrp := polyRateR_props hγ0 hγ1 n
  have hsum_n : Summable fun k : ℕ ↦
      polyStepSchedule α β γ k ^ 2 *
        timeClock (polyStepSchedule α β γ) k ^ (2 * polyRateR γ n) := by
    have hs := summable_polyStepSchedule_sq_mul_rpow hα hβ hγ0 hγ1
      (by linarith [hrp.2.2.1]) hrp.2.2.2
    refine hs.congr fun k ↦ ?_
    have hnn := timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) k
    rw [← Real.rpow_natCast (timeClock (polyStepSchedule α β γ) k ^ polyRateR γ n) 2,
      ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm (polyRateR γ n) 2]
  obtain ⟨zn, _, hzn_lim, hrate_n⟩ := convergence_rate_rpow_pathwise hf hkl hlam hnu hα_pos
    hα_anti hα_ns hrp.2.2.1 hsum_n hx he (hω_all n) hbx
  have heq_n : limitIter x ω = zn := (tendsto_limitIter_of_tendsto hzn_lim).2
  have hθ_zn : HasSmoothLojasiewiczAt f zn θ := heq_n ▸ hθ
  have hrate := hrate_n θ hθ_zn
  have hrate1 : (fun k ↦ ‖x k ω - limitIter x ω‖) =O[atTop]
      fun k ↦ timeClock (polyStepSchedule α β γ) k ^ (-ratePhi (polyRateR γ n) θ) := by
    simpa [heq_n] using hrate.1
  have hrate2 : (fun k ↦ max |f (x k ω) - f (limitIter x ω)| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
      fun k ↦ timeClock (polyStepSchedule α β γ) k ^ (-ratePsi (polyRateR γ n) θ) := by
    simpa [heq_n] using hrate.2
  have hphi_pos : 0 < ratePhi (polyRateR γ n) θ := ratePhi_pos hrp.2.2.1 hθ_mem
  have hpsi_pos : 0 < ratePsi (polyRateR γ n) θ := ratePsi_pos hrp.2.2.1 hθ_mem
  have hphi_lt := polyRatePhi_lt_mul_ratePhi hγ0 hγ1 hθ_mem hε hδn
  have hpsi_lt := polyRatePsi_lt_mul_ratePsi hγ0 hγ1 hθ_mem hε hδn
  refine ⟨?_, ?_, ?_⟩
  · exact isLittleO_rpow_of_timeClock_poly hα hβ (by linarith) hγ1 hphi_pos hphi_lt hrate1
  · have hf_O := isBigO_left_of_max (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) hrate2
    exact isLittleO_rpow_of_timeClock_poly hα hβ (by linarith) hγ1 hpsi_pos hpsi_lt hf_O
  · have hg_O := isBigO_right_of_max (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) hrate2
    exact isLittleO_rpow_of_timeClock_poly hα hβ (by linarith) hγ1 hpsi_pos hpsi_lt hg_O

/-- **Polynomial step-size local convergence rates (`coro:local-rate` `(a)`)**: for
`α_k = α / (k + β)^γ` with `α > 0`, `β ≥ 0`, and `γ ∈ (2/3, 1)`, there exists a strongly
measurable critical-point mapping `x^* : Ω → E` converging a.s. on `boundedSubseqEvent x` and a
measurable event `R ⊆ boundedSubseqEvent x` (independent of `ε`) with
`P R = P (boundedSubseqEvent x)` such that for all `ω ∈ R`, every Łojasiewicz exponent `θ` at
`x^*(ω)`, and every `ε > 0`, `‖x^k(ω) - x^*(ω)‖ = o(1 / k^{Φ(γ, θ) - ε})`,
`|f(x^k(ω)) - f(x^*(ω))| = o(1 / k^{Ψ(γ, θ) - ε})`, and
`‖∇f(x^k(ω))‖^2 = o(1 / k^{Ψ(γ, θ) - ε})`. -/
theorem local_rate_lt_one [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ α β γ : ℝ} {f : E → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ0 : 2 / 3 < γ) (hγ1 : γ < 1)
    (hx : IsSGDMProcess ℱ f lam nu (polyStepSchedule α β γ) x e)
    (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      (∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x →
        xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω))) ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = P (boundedSubseqEvent x) ∧
        ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
          ∀ θ : ℝ, HasSmoothLojasiewiczAt f (xStar ω) θ → ∀ ε : ℝ, 0 < ε →
            (fun k : ℕ ↦ ‖x k ω - xStar ω‖) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePhi γ θ - ε)) ∧
            (fun k : ℕ ↦ |f (x k ω) - f (xStar ω)|) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε)) ∧
            (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε)) := by
  have hbasic := isBasicStepSize_polyStepSchedule hα hβ (by linarith) hγ1.le
  have hα_pos : ∀ k ≥ 1, 0 < polyStepSchedule α β γ k := fun k hk ↦ hbasic.pos hk
  have hα_anti : AntitoneOn (polyStepSchedule α β γ) (Set.Ici 1) := hbasic.antitoneOn
  have hα_ns : ¬ Summable (polyStepSchedule α β γ) := hbasic.not_summable
  have hx_meas : ∀ k, StronglyMeasurable (x k) := fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k)
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  have hr_props : ∀ n, 1 / 2 < polyRateR γ n ∧ polyRateR γ n < (2 * γ - 1) / (2 * (1 - γ)) :=
    fun n ↦ ⟨(polyRateR_props hγ0 hγ1 n).2.2.1, (polyRateR_props hγ0 hγ1 n).2.2.2⟩
  have hsum_n : ∀ n, Summable fun k : ℕ ↦
      polyStepSchedule α β γ k ^ 2 * timeClock (polyStepSchedule α β γ) k ^ (2 * polyRateR γ n) :=
    fun n ↦ by
      have hs := summable_polyStepSchedule_sq_mul_rpow hα hβ hγ0 hγ1
        (by linarith [(hr_props n).1]) (hr_props n).2
      refine hs.congr fun k ↦ ?_
      have hnn := timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) k
      rw [← Real.rpow_natCast (timeClock (polyStepSchedule α β γ) k ^ polyRateR γ n) 2,
        ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm (polyRateR γ n) 2]
  let E_err : ℕ → Set Ω := fun n ↦
    errorEvent (polyStepSchedule α β γ)
      (fun k ↦ timeClock (polyStepSchedule α β γ) k ^ polyRateR γ n) (canonicalWindow L lam nu) e
  have hE_meas : ∀ n, MeasurableSet (E_err n) := fun n ↦ measurableSet_errorEvent he_meas
  have hE_prob : ∀ n, P (E_err n) = 1 := fun n ↦
    prob_errorEvent_eq_one he (isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns
      (hr_props n).1 (hsum_n n))
  let E_all : Set Ω := ⋂ n : ℕ, E_err n
  have hE_all_meas : MeasurableSet E_all := MeasurableSet.iInter hE_meas
  have hE_all_prob : P E_all = 1 := measure_iInter_eq_one hE_meas hE_prob
  let R : Set Ω := E_all ∩ boundedSubseqEvent x
  have hR_meas : MeasurableSet R := hE_all_meas.inter (measurableSet_boundedSubseqEvent hx_meas)
  have hR_prob : P R = P (boundedSubseqEvent x) :=
    measure_inter_eq_of_measure_eq_one (measurableSet_boundedSubseqEvent hx_meas) hE_all_prob
  have hE₀_ae : ∀ᵐ ω ∂P, ω ∈ E_err 0 := (mem_ae_iff_prob_eq_one (hE_meas 0)).mpr (hE_prob 0)
  refine ⟨limitIter x, stronglyMeasurable_limitIter hx_meas, ?_, R, hR_meas,
    Set.inter_subset_right, hR_prob, fun ω hω ↦ ?_⟩
  · filter_upwards [hE₀_ae] with ω hω₀ hbx
    obtain ⟨z, hz_crit, _, hz_lim⟩ := iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti
      hα_ns (hr_props 0).1 (hsum_n 0) hx he hω₀ hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
    exact ⟨heq ▸ hz_crit, hlim⟩
  · have hω_all : ∀ n, ω ∈ E_err n := Set.mem_iInter.mp hω.1
    have hbx : ω ∈ boundedSubseqEvent x := hω.2
    obtain ⟨z₀, hz₀_crit, _, hz₀_lim⟩ := iterate_convergence_pathwise hf hkl hlam hnu hα_pos
      hα_anti hα_ns (hr_props 0).1 (hsum_n 0) hx he (hω_all 0) hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz₀_lim
    exact ⟨heq ▸ hz₀_crit, hlim, fun θ hθ ε hε ↦
      local_rate_lt_one_step hf hkl hlam hnu hα hβ hγ0 hγ1 hx he hbx hω_all hθ hε⟩

/-- **Harmonic step-size local convergence rates (`coro:local-rate` `(b)`)**: for
`α_k = α / (k + β)` (`γ = 1`, `α > 0`, `β ≥ 0`), there exists a strongly measurable
critical-point mapping `x^* : Ω → E` converging a.s. on `boundedSubseqEvent x` and a measurable
event `R ⊆ boundedSubseqEvent x` (independent of `ε`) with `P R = P (boundedSubseqEvent x)` such
that for all `ω ∈ R`, if `x^*(ω)` satisfies `HasMeritLojasiewiczAt f L lam (x^*(ω)) (1 / 2) C`
with `200 / C ^ 2 < α`, then for every `ε > 0`,
`‖x^k(ω) - x^*(ω)‖ = o(log(k)^{1/2 + ε} / √k)`,
`|f(x^k(ω)) - f(x^*(ω))| = o(log(k)^{1 + ε} / k)`, and
`‖∇f(x^k(ω))‖^2 = o(log(k)^{1 + ε} / k)`. -/
theorem local_rate_one [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ α β : ℝ} {f : E → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hx : IsSGDMProcess ℱ f lam nu (polyStepSchedule α β 1) x e)
    (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      (∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x →
        xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω))) ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = P (boundedSubseqEvent x) ∧
        ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
          ∀ C : ℝ, HasMeritLojasiewiczAt f L lam (xStar ω) (1 / 2) C → 200 / C ^ 2 < α →
            ∀ ε : ℝ, 0 < ε →
              (fun k : ℕ ↦ ‖x k ω - xStar ω‖) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 / 2 + ε) / Real.sqrt (k : ℝ)) ∧
              (fun k : ℕ ↦ |f (x k ω) - f (xStar ω)|) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 + ε) / (k : ℝ)) ∧
              (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 + ε) / (k : ℝ)) := by
  let T := canonicalWindow L lam nu
  let a := polyStepSchedule α β 1
  have hbasic := isBasicStepSize_polyStepSchedule hα hβ (by norm_num) le_rfl
  have hα_pos : ∀ k ≥ 1, 0 < a k := fun k hk ↦ hbasic.pos hk
  have hα_anti : AntitoneOn a (Set.Ici 1) := hbasic.antitoneOn
  have hα_ns : ¬ Summable a := hbasic.not_summable
  have hx_meas : ∀ k, StronglyMeasurable (x k) := fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k)
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  let r : ℝ := 1 / (2 * α)
  have hr_pos : 0 < r := by positivity
  let pSeq : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 4)
  have hp_gt : ∀ n, 1 / 2 < pSeq n := fun n ↦ by
    dsimp only [pSeq]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    linarith
  have hsum_n : ∀ n, Summable fun k : ℕ ↦
      a k ^ 2 * (timeClock a k ^ (-pSeq n) * Real.exp (r * timeClock a k)) ^ 2 := fun n ↦ by
    have hs := summable_harmonic_exp_sq hα hβ (hp_gt n)
    refine hs.congr fun k ↦ ?_
    dsimp only [a, r]
    congr 2
    ring_nf
  let E_err : ℕ → Set Ω := fun n ↦
    errorEvent a (fun k ↦ timeClock a k ^ (-pSeq n) * Real.exp (r * timeClock a k)) T e
  have hE_meas : ∀ n, MeasurableSet (E_err n) := fun n ↦ measurableSet_errorEvent he_meas
  have hE_prob : ∀ n, P (E_err n) = 1 := fun n ↦ by
    let x₀ : ℝ := max 1 (-(-pSeq n) / r)
    dsimp only [E_err]
    rw [← errorEvent_clampedExp_eq hα_pos hα_ns (-pSeq n) r x₀ T e]
    exact prob_errorEvent_eq_one he
      (isAdmissibleStepSize_clampedExp hα_pos hα_anti hα_ns hr_pos (hsum_n n))
  let E_all : Set Ω := ⋂ n : ℕ, E_err n
  have hE_all_meas : MeasurableSet E_all := MeasurableSet.iInter hE_meas
  have hE_all_prob : P E_all = 1 := measure_iInter_eq_one hE_meas hE_prob
  let R : Set Ω := E_all ∩ boundedSubseqEvent x
  have hR_meas : MeasurableSet R := hE_all_meas.inter (measurableSet_boundedSubseqEvent hx_meas)
  have hR_prob : P R = P (boundedSubseqEvent x) :=
    measure_inter_eq_of_measure_eq_one (measurableSet_boundedSubseqEvent hx_meas) hE_all_prob
  have hsum_1 : Summable fun k : ℕ ↦ a k ^ 2 * timeClock a k ^ (2 * (1 : ℝ)) :=
    summable_sq_timeClock_one_of_exp hα_pos hα_ns hr_pos (hsum_n 0)
  have hE₀_ae : ∀ᵐ ω ∂P, ω ∈ E_err 0 := (mem_ae_iff_prob_eq_one (hE_meas 0)).mpr (hE_prob 0)
  refine ⟨limitIter x, stronglyMeasurable_limitIter hx_meas, ?_, R, hR_meas,
    Set.inter_subset_right, hR_prob, fun ω hω ↦ ?_⟩
  · filter_upwards [hE₀_ae] with ω hω₀ hbx
    have hω_r1 : ω ∈ errorEvent a (fun k ↦ timeClock a k ^ (1 : ℝ)) T e :=
      errorEvent_exp_subset_rpow_one hα_pos hα_ns hr_pos T e hω₀
    obtain ⟨z, hz_crit, _, hz_lim⟩ := iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti
      hα_ns (by norm_num : (1 / 2 : ℝ) < 1) hsum_1 hx he hω_r1 hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
    exact ⟨heq ▸ hz_crit, hlim⟩
  · have hω_all : ∀ n, ω ∈ E_err n := Set.mem_iInter.mp hω.1
    have hbx : ω ∈ boundedSubseqEvent x := hω.2
    obtain ⟨z₀, hz₀_crit, hz₀_lim, _⟩ := convergence_rate_exp_pathwise hf hkl hlam hnu hα_pos
      hα_anti hα_ns hr_pos (hsum_n 0) hx he (hω_all 0) hbx
    obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz₀_lim
    refine ⟨heq ▸ hz₀_crit, hlim, fun C hC hα_C ε hε ↦ ?_⟩
    have hC_pos : 0 < C := (hasMeritLojasiewiczAt_iff.mp hC).1
    have hr_lt : r < C ^ 2 / 400 := by
      have h1 : 200 < α * C ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hC_pos)).mp hα_C
      dsimp only [r]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    have hp_lt1 : pSeq n < 1 / 2 + ε := by
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp only [pSeq]
      linarith
    have hp_lt2 : 2 * pSeq n < 1 + ε := by
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp only [pSeq]
      linarith
    obtain ⟨zn, _, hzn_lim, hrate_n⟩ := convergence_rate_exp_pathwise hf hkl hlam hnu hα_pos
      hα_anti hα_ns hr_pos (hsum_n n) hx he (hω_all n) hbx
    have heq_n : limitIter x ω = zn := (tendsto_limitIter_of_tendsto hzn_lim).2
    have hrate := hrate_n C (heq_n ▸ hC) hr_lt
    rw [← heq_n] at hrate
    have h_inv_O := isBigO_harmonic_exp_inv (p := pSeq n) hα hβ (by linarith [hp_gt n])
    have h_inv2_O :
        (fun k : ℕ ↦ ((timeClock a k ^ (-pSeq n) * Real.exp (r * timeClock a k)) ^ 2)⁻¹) =O[atTop]
          fun k : ℕ ↦ Real.log (k : ℝ) ^ (2 * pSeq n) / (k : ℝ) := by
      have hsq_O := h_inv_O.pow 2
      refine (Asymptotics.IsBigO.trans ?_ hsq_O).trans ?_
      · refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩
        rw [one_mul, inv_pow]
      · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop 2] with k hk
        have hk1 : 1 ≤ k := le_trans (by omega : 1 ≤ 2) hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlog_nn : 0 ≤ Real.log (k : ℝ) := (Real.log_pos (by linarith)).le
        have hnn1 : 0 ≤ (Real.log (k : ℝ) ^ pSeq n / Real.sqrt (k : ℝ)) ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ Real.log (k : ℝ) ^ (2 * pSeq n) / (k : ℝ) :=
          div_nonneg (Real.rpow_nonneg hlog_nn _) hk_pos.le
        rw [one_mul, Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, div_pow,
          Real.sq_sqrt hk_pos.le, ← Real.rpow_natCast (Real.log (k : ℝ) ^ pSeq n) 2,
          ← Real.rpow_mul hlog_nn, Nat.cast_ofNat, mul_comm (pSeq n) 2]
    have hdenom_sqrt : ∀ᶠ k : ℕ in atTop, Real.sqrt (k : ℝ) ≠ 0 :=
      (eventually_ge_atTop 1).mono fun k hk ↦ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
    have hdenom_k : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≠ 0 :=
      (eventually_ge_atTop 1).mono fun k hk ↦ (Nat.cast_pos.mpr hk).ne'
    refine ⟨?_, ?_, ?_⟩
    · exact (hrate.1.trans h_inv_O).trans_isLittleO (isLittleO_log_rpow_div hp_lt1 hdenom_sqrt)
    · have hf_O := isBigO_left_of_max (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) hrate.2
      exact (hf_O.trans h_inv2_O).trans_isLittleO (isLittleO_log_rpow_div hp_lt2 hdenom_k)
    · have hg_O := isBigO_right_of_max (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) hrate.2
      exact (hg_O.trans h_inv2_O).trans_isLittleO (isLittleO_log_rpow_div hp_lt2 hdenom_k)

/-- **Unified polynomial step-size local convergence rates (`coro:local-rate`)**: combines Parts
`(a)` (`γ ∈ (2/3, 1)`) and `(b)` (`γ = 1`) for all `γ ∈ (2/3, 1]`. -/
theorem local_rate [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ α β γ : ℝ} {f : E → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (2 / 3 : ℝ) 1)
    (hx : IsSGDMProcess ℱ f lam nu (polyStepSchedule α β γ) x e)
    (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      (∀ᵐ ω ∂P, ω ∈ boundedSubseqEvent x →
        xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω))) ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = P (boundedSubseqEvent x) ∧
        ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
          (γ < 1 → ∀ θ : ℝ, HasSmoothLojasiewiczAt f (xStar ω) θ → ∀ ε : ℝ, 0 < ε →
            (fun k : ℕ ↦ ‖x k ω - xStar ω‖) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePhi γ θ - ε)) ∧
            (fun k : ℕ ↦ |f (x k ω) - f (xStar ω)|) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε)) ∧
            (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
              (fun k : ℕ ↦ 1 / (k : ℝ) ^ (polyRatePsi γ θ - ε))) ∧
          (γ = 1 → ∀ C : ℝ, HasMeritLojasiewiczAt f L lam (xStar ω) (1 / 2) C →
            200 / C ^ 2 < α → ∀ ε : ℝ, 0 < ε →
              (fun k : ℕ ↦ ‖x k ω - xStar ω‖) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 / 2 + ε) / Real.sqrt (k : ℝ)) ∧
              (fun k : ℕ ↦ |f (x k ω) - f (xStar ω)|) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 + ε) / (k : ℝ)) ∧
              (fun k : ℕ ↦ ‖gradient f (x k ω)‖ ^ 2) =o[atTop]
                (fun k : ℕ ↦ Real.log (k : ℝ) ^ (1 + ε) / (k : ℝ))) := by
  rcases lt_or_eq_of_le hγ.2 with hlt | rfl
  · obtain ⟨xStar, hxStar, hae, R, hRm, hRsub, hRp, hR⟩ :=
      local_rate_lt_one hf hkl hlam hnu hα hβ hγ.1 hlt hx he
    refine ⟨xStar, hxStar, hae, R, hRm, hRsub, hRp, fun ω hω ↦ ?_⟩
    obtain ⟨hc, hl, hr⟩ := hR ω hω
    exact ⟨hc, hl, fun _ ↦ hr, fun h ↦ absurd h hlt.ne⟩
  · obtain ⟨xStar, hxStar, hae, R, hRm, hRsub, hRp, hR⟩ :=
      local_rate_one hf hkl hlam hnu hα hβ hx he
    refine ⟨xStar, hxStar, hae, R, hRm, hRsub, hRp, fun ω hω ↦ ?_⟩
    obtain ⟨hc, hl, hr⟩ := hR ω hω
    exact ⟨hc, hl, fun h ↦ absurd h (lt_irrefl 1), fun _ ↦ hr⟩

end PolynomialLocalRates

section RateExponentOptimization

/-- Optimal choice `γ* = 2 * θ / (4 * θ - 1)` for `polyRatePhi` and `polyRatePsi`: evaluates to
`(1 - θ) / (4 * θ - 1)` and `1 / (4 * θ - 1)` for all `θ ∈ [1/2, 1)`, and maximizes both rate
exponents over `γ ∈ (2/3, 1)` whenever `θ ∈ (1/2, 1)` (Section 5.1). -/
theorem polyRate_optimal_gamma {θ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let γStar : ℝ := 2 * θ / (4 * θ - 1)
    polyRatePsi γStar θ = 1 / (4 * θ - 1) ∧
      polyRatePhi γStar θ = (1 - θ) / (4 * θ - 1) ∧
      (1 / 2 < θ →
        γStar ∈ Set.Ioo (2 / 3 : ℝ) 1 ∧
        ∀ γ ∈ Set.Ioo (2 / 3 : ℝ) 1,
          polyRatePsi γ θ ≤ polyRatePsi γStar θ ∧ polyRatePhi γ θ ≤ polyRatePhi γStar θ) := by
  intro γStar
  have h4_pos : 0 < 4 * θ - 1 := by linarith [hθ.1]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hpsi_left : 2 * γStar - 1 = 1 / (4 * θ - 1) := by
    rw [eq_div_iff h4_pos.ne']
    dsimp only [γStar]
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h4_pos.ne']
    ring
  have hphi_left : 3 / 2 * γStar - 1 = (1 - θ) / (4 * θ - 1) := by
    rw [eq_div_iff h4_pos.ne']
    dsimp only [γStar]
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h4_pos.ne']
    ring
  have hpsi_right : θ ≠ 1 / 2 → (1 - γStar) / (2 * θ - 1) = 1 / (4 * θ - 1) := fun hhalf ↦ by
    have h2_pos : 0 < 2 * θ - 1 := by linarith [lt_of_le_of_ne hθ.1 (Ne.symm hhalf)]
    rw [div_eq_div_iff h2_pos.ne' h4_pos.ne']
    dsimp only [γStar]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ h4_pos.ne']
    ring
  have hphi_right : θ ≠ 1 / 2 →
      (1 - γStar) * (1 - θ) / (2 * θ - 1) = (1 - θ) / (4 * θ - 1) := fun hhalf ↦ by
    have h2_pos : 0 < 2 * θ - 1 := by linarith [lt_of_le_of_ne hθ.1 (Ne.symm hhalf)]
    rw [div_eq_div_iff h2_pos.ne' h4_pos.ne']
    dsimp only [γStar]
    calc (1 - 2 * θ / (4 * θ - 1)) * (1 - θ) * (4 * θ - 1)
        = (1 - 2 * θ / (4 * θ - 1)) * (4 * θ - 1) * (1 - θ) := by ring
      _ = (1 * (4 * θ - 1) - 2 * θ / (4 * θ - 1) * (4 * θ - 1)) * (1 - θ) := by rw [sub_mul]
      _ = (4 * θ - 1 - 2 * θ) * (1 - θ) := by rw [one_mul, div_mul_cancel₀ _ h4_pos.ne']
      _ = (1 - θ) * (2 * θ - 1) := by ring
  have hpsi : polyRatePsi γStar θ = 1 / (4 * θ - 1) := by
    by_cases hhalf : θ = 1 / 2
    · subst hhalf
      have heq : 2 * (1 / 2 : ℝ) / (4 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
      dsimp only [γStar]
      rw [heq, polyRatePsi_half]
      norm_num
    · rw [polyRatePsi_of_ne hhalf, hpsi_left, hpsi_right hhalf, min_self]
  have hphi : polyRatePhi γStar θ = (1 - θ) / (4 * θ - 1) := by
    by_cases hhalf : θ = 1 / 2
    · subst hhalf
      have heq : 2 * (1 / 2 : ℝ) / (4 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
      dsimp only [γStar]
      rw [heq, polyRatePhi_half]
      norm_num
    · rw [polyRatePhi_of_ne hhalf, hphi_left, hphi_right hhalf, min_self]
  refine ⟨hpsi, hphi, fun hθ_gt ↦ ⟨⟨?_, ?_⟩, fun γ hγ ↦ ⟨?_, ?_⟩⟩⟩
  · dsimp only [γStar]
    rw [div_lt_div_iff₀ (by norm_num) h4_pos]
    linarith [hθ.2]
  · dsimp only [γStar]
    rw [div_lt_one h4_pos]
    linarith
  · have h2_pos : 0 < 2 * θ - 1 := by linarith
    rw [hpsi, polyRatePsi_of_ne hθ_gt.ne']
    rcases le_total γ γStar with hle | hle
    · refine (min_le_left _ _).trans ?_
      linarith [hpsi_left]
    · refine (min_le_right _ _).trans ?_
      have h1 : (1 - γ) / (2 * θ - 1) ≤ (1 - γStar) / (2 * θ - 1) :=
        div_le_div_of_nonneg_right (by linarith) h2_pos.le
      linarith [hpsi_right hθ_gt.ne']
  · have h2_pos : 0 < 2 * θ - 1 := by linarith
    rw [hphi, polyRatePhi_of_ne hθ_gt.ne']
    rcases le_total γ γStar with hle | hle
    · refine (min_le_left _ _).trans ?_
      linarith [hphi_left]
    · refine (min_le_right _ _).trans ?_
      have h1 : (1 - γ) * (1 - θ) / (2 * θ - 1) ≤ (1 - γStar) * (1 - θ) / (2 * θ - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1θ.le) h2_pos.le
      linarith [hphi_right hθ_gt.ne']

/-- Iterate-rate comparison with Tadić's SGD exponent (Section 5.1):
`min (2γ - 3/2) ((1-γ)(1-θ)/(2θ-1)) ≤ polyRatePhi γ θ` for all `γ ≤ 1` and `θ ∈ (1/2, 1)`. -/
lemma polyRatePhi_ge_tadic {γ θ : ℝ} (hγ : γ ≤ 1) (hθ : 1 / 2 < θ) :
    min (2 * γ - 3 / 2) ((1 - γ) * (1 - θ) / (2 * θ - 1)) ≤ polyRatePhi γ θ := by
  rw [polyRatePhi_of_ne hθ.ne']
  exact min_le_min (by linarith) le_rfl

end RateExponentOptimization

end Papers.arxiv_2405_16954
