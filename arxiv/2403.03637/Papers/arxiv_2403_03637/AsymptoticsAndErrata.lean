module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Exact objectives of
   random linear programs and mean widths of random polyhedrons", arXiv:2403.03637 (v1),
   https://arxiv.org/abs/2403.03637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03637.ScalarVariational

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Large-`α` Asymptotics and Genuine-Carrier Errata Witnesses

This module formalizes in Lean under standard Lean axioms the large-aspect-ratio asymptotic
scaling of the optimal random linear program objective and concrete, non-vacuous counterexamples
and repairs on the canonical paper carriers for `arXiv:2403.03637v1`:

1. **Large-`α` asymptotics**:
   `-rlpOptObjective α * √(2 * log α) → 1` and `|rlpOptObjective α| * √(2 * log α) → 1` as
   `α → +∞`.
2. **Sign and relative-concentration interval witnesses**:
   strict negativity `rlpPrimalEReal A c (fun _ ↦ 1) < 0` for every `0 < n`, `A`, and `c ≠ 0`,
   and emptiness of `{r | (1 - ε) * rlpOptObjective α ≤ r ∧ r ≤ (1 + ε) * rlpOptObjective α}`
   for all `α > 2` and `ε > 0`.
3. **Unrestricted random-dual minimax discrepancy**:
   definition of `rlpUnrestrictedRandomDual` in `EReal` and explicit `m = n = 1` witness
   `(c, a, g, h)` with `‖c‖ = √1` and `a = 1` separating `rlpUnrestrictedRandomDual c a g h = -1/4`
   from the scalar norm expressions (`0`).
4. **Subcritical `0 < α < 2` and underdetermined `m < n` unboundedness**:
   divergence `-√(x^2 - rlpUnitProfile α x ^ 2) → -∞` along strictly feasible `x → +∞` for all
   `α ∈ (0, 2)`, and deterministic rank-nullity unboundedness `rlpPrimalEReal A c a = ⊥` when
   `c.ofLp ∉ range Aᵀ.mulVec` (hence for some `‖c‖ = √n` whenever `m < n` and `a ≥ 0`).
5. **Literal asymptotic display limit**:
   `rlpOptObjective α / √(2 * log α) → 0` as `α → +∞` (rather than `1`).

## Main declarations

* `Papers.«arxiv-2403.03637».tendsto_neg_rlpOptObjective_mul_sqrt_two_log`
* `Papers.«arxiv-2403.03637».tendsto_abs_rlpOptObjective_mul_sqrt_two_log`
* `Papers.«arxiv-2403.03637».erratum_relative_interval_empty`
* `Papers.«arxiv-2403.03637».erratum_primal_allOnes_lt_zero`
* `Papers.«arxiv-2403.03637».rlpUnrestrictedRandomDual`
* `Papers.«arxiv-2403.03637».rlpUnrestrictedRandomDual_def`
* `Papers.«arxiv-2403.03637».erratum_pointwise_random_dual_step`
* `Papers.«arxiv-2403.03637».erratum_pointwise_random_dual_ta18a0`
* `Papers.«arxiv-2403.03637».erratum_subcritical_unbounded_below`
* `Papers.«arxiv-2403.03637».rlpPrimalEReal_eq_bot_of_not_mem_range_transpose`
* `Papers.«arxiv-2403.03637».exists_norm_eq_sqrt_rlpPrimalEReal_eq_bot_of_lt`
* `Papers.«arxiv-2403.03637».erratum_literal_display_eq_alpjainf_tendsto_zero`

## Source correspondence

* Section 3.1 (`eq:alpjainf`, L1371–1373) and Section 4 (L1405) of
  `randlppltwdth.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2403_03637

/-! ### 1. Large-`α` asymptotics of `rlpOptObjective` -/

section LargeAlphaAsymptotics

private lemma gaussianPosPartSqMean_le_exp_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    gaussianPosPartSqMean t ≤ Real.exp (-t ^ 2 / 2) := by
  have hmr := ProbabilityTheory.mul_millsRatio_lt_one t
  have hφ_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 t :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero
  have hqt : ProbabilityTheory.gaussianQ t =
      ProbabilityTheory.millsRatio t * ProbabilityTheory.gaussianPDFReal 0 1 t :=
    ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal t
  have hmul : t * gaussianPosPartSqMean t < ProbabilityTheory.gaussianPDFReal 0 1 t := by
    rw [gaussianPosPartSqMean_def, hqt]
    have hexpr : t * ((t ^ 2 + 1) * (ProbabilityTheory.millsRatio t *
        ProbabilityTheory.gaussianPDFReal 0 1 t) -
        t * ProbabilityTheory.gaussianPDFReal 0 1 t) =
        ProbabilityTheory.gaussianPDFReal 0 1 t *
          (t ^ 2 * (t * ProbabilityTheory.millsRatio t - 1) +
            t * ProbabilityTheory.millsRatio t) := by ring
    rw [hexpr]
    have hbr : t ^ 2 * (t * ProbabilityTheory.millsRatio t - 1) +
        t * ProbabilityTheory.millsRatio t < 1 := by
      nlinarith [sq_nonneg t]
    nlinarith
  have hg_le_t : gaussianPosPartSqMean t ≤ t * gaussianPosPartSqMean t :=
    le_mul_of_one_le_left (gaussianPosPartSqMean_nonneg t) ht
  have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
    linarith [Real.pi_gt_three]
  have hinv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hsqrt_ge_one
  have hφ_le : ProbabilityTheory.gaussianPDFReal 0 1 t ≤ Real.exp (-t ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hinv_le_one
  exact (hg_le_t.trans hmul.le).trans hφ_le

private lemma gaussianQ_add_one_le_gaussianPosPartSqMean (t : ℝ) :
    ProbabilityTheory.gaussianQ (t + 1) ≤ gaussianPosPartSqMean t := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hint : Integrable (fun z : ℝ ↦ max (z - t) 0 ^ 2) γ := by
    have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) γ :=
      (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
        ).integrable_sq
    have hdom : Integrable (fun z : ℝ ↦ 2 * (z ^ 2 + t ^ 2)) γ := by
      simpa [Pi.add_apply] using (hz2.add (integrable_const (t ^ 2))).const_mul 2
    refine hdom.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total (z - t) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h]; nlinarith [sq_nonneg (z + t)]
  rw [← integral_max_sub_sq_gaussianReal, ProbabilityTheory.gaussianQ_eq_measureReal_Ioi]
  have hconst : γ.real (Ioi (t + 1)) = ∫ _ in Ioi (t + 1), (1 : ℝ) ∂γ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [hconst]
  have h1 : ∫ _ in Ioi (t + 1), (1 : ℝ) ∂γ ≤ ∫ z in Ioi (t + 1), max (z - t) 0 ^ 2 ∂γ := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_lt_top γ _).ne)
      hint.integrableOn measurableSet_Ioi fun z hz ↦ ?_
    have hz_gt : t + 1 < z := hz
    have hge1 : 1 ≤ max (z - t) 0 := le_trans (by linarith) (le_max_left (z - t) 0)
    nlinarith
  exact h1.trans (MeasureTheory.setIntegral_le_integral hint (.of_forall fun _ ↦ sq_nonneg _))

private lemma exp_le_gaussianPosPartSqMean_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-6 * (t + 1) - (t + 1) ^ 2 / 2) ≤ gaussianPosPartSqMean t := by
  set u := t + 1
  have hu1 : 1 ≤ u := by simp only [u]; linarith
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hmr : 1 / (2 * u) ≤ ProbabilityTheory.millsRatio u := by
    have hden : u ^ 2 + 1 ≤ 2 * u ^ 2 := by nlinarith
    have hdiv : 1 / (2 * u) ≤ u / (u ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hdiv.trans (ProbabilityTheory.div_add_one_lt_millsRatio u).le
  have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hinv_ge : (1 : ℝ) / 3 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  have hexp_inv : Real.exp (-6 * u) ≤ 1 / (6 * u) := by
    have h6u : 6 * u ≤ Real.exp (6 * u) := by linarith [Real.add_one_le_exp (6 * u)]
    rw [show -6 * u = -(6 * u) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h6u
  have hprod : Real.exp (-6 * u) ≤
      ProbabilityTheory.millsRatio u * (Real.sqrt (2 * Real.pi))⁻¹ := by
    calc Real.exp (-6 * u)
        ≤ 1 / (6 * u) := hexp_inv
      _ = (1 / (2 * u)) * (1 / 3) := by
          rw [div_mul_div_comm, one_mul, show 2 * u * 3 = 6 * u by ring]
      _ ≤ ProbabilityTheory.millsRatio u * (Real.sqrt (2 * Real.pi))⁻¹ :=
          mul_le_mul hmr hinv_ge (by positivity) (ProbabilityTheory.millsRatio_nonneg u)
  have hq : Real.exp (-6 * u - u ^ 2 / 2) ≤ ProbabilityTheory.gaussianQ u := by
    rw [ProbabilityTheory.gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc,
      show -6 * u - u ^ 2 / 2 = -6 * u + -(u ^ 2 / 2) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  exact hq.trans (gaussianQ_add_one_le_gaussianPosPartSqMean t)

/-- Exact large-aspect-ratio asymptotic scaling `-rlpOptObjective α * √(2 * log α) → 1`
as `α → +∞`. -/
theorem tendsto_neg_rlpOptObjective_mul_sqrt_two_log :
    Filter.Tendsto (fun α : ℝ ↦ -rlpOptObjective α * Real.sqrt (2 * Real.log α))
      Filter.atTop (nhds 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set a' := max a (1 / 2)
    have ha'_lt : a' < 1 := max_lt ha (by norm_num)
    have ha'_ge : 1 / 2 ≤ a' := le_max_right _ _
    have ha_le : a ≤ a' := le_max_left _ _
    set m := (a' + 1) / 2
    have hm_gt : a' < m := by simp only [m]; linarith
    have hm_lt : m < 1 := by simp only [m]; linarith
    have hm_pos : 0 < m := by linarith
    set δ := (1 - m) / m
    have hδ_pos : 0 < δ := div_pos (by linarith) hm_pos
    have h1δ : 1 + δ = 1 / m := by simp only [δ]; field_simp [hm_pos.ne']; ring
    set η := (m - a') / 2
    have hη_pos : 0 < η := by simp only [η]; linarith
    have hη_lt : η < 1 / 2 := by simp only [η]; linarith
    set c := 2 * δ + δ ^ 2
    have hc_pos : 0 < c := by positivity
    let M := max 3 (Real.exp (max 1 (-Real.log η / c + 1)))
    filter_upwards [eventually_gt_atTop M] with α hαM
    have hα3 : 3 < α := (le_max_left _ _).trans_lt hαM
    have hα2 : 2 < α := by linarith
    have hα_pos : 0 < α := by linarith
    have hα_exp : Real.exp (max 1 (-Real.log η / c + 1)) < α := (le_max_right _ _).trans_lt hαM
    have hlog_gt : max 1 (-Real.log η / c + 1) < Real.log α := by
      rw [← Real.log_exp (max 1 (-Real.log η / c + 1))]
      exact Real.log_lt_log (Real.exp_pos _) hα_exp
    have hlog1 : 1 < Real.log α := (le_max_left _ _).trans_lt hlog_gt
    have hlog_c : -Real.log η / c + 1 < Real.log α := (le_max_right _ _).trans_lt hlog_gt
    set L := Real.sqrt (2 * Real.log α)
    have hL_gt1 : 1 < L := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
    have hL_sq : L ^ 2 = 2 * Real.log α := Real.sq_sqrt (by positivity)
    set t := (1 + δ) * L
    have ht_ge1 : 1 ≤ t := by
      have : 1 * 1 ≤ (1 + δ) * L := mul_le_mul (by linarith) hL_gt1.le zero_le_one (by positivity)
      linarith
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
    have hprod_le : α * gaussianPosPartSqMean t ≤ η := by
      have hg := gaussianPosPartSqMean_le_exp_of_one_le ht_ge1
      have htsq : -t ^ 2 / 2 = -(1 + δ) ^ 2 * Real.log α := by
        simp only [t, mul_pow, hL_sq]; ring
      calc α * gaussianPosPartSqMean t
          ≤ α * Real.exp (-t ^ 2 / 2) := mul_le_mul_of_nonneg_left hg hα_pos.le
        _ = Real.exp (Real.log α) * Real.exp (-(1 + δ) ^ 2 * Real.log α) := by
            rw [Real.exp_log hα_pos, htsq]
        _ = Real.exp (-c * Real.log α) := by
            rw [← Real.exp_add]; congr 1; simp only [c]; ring
        _ ≤ Real.exp (Real.log η) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_lt_mul_of_pos_left hlog_c hc_pos
            have hcancel : c * (-Real.log η / c + 1) = -Real.log η + c := by
              rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one]
            linarith
        _ = η := Real.exp_log hη_pos
    set x := 1 / t
    have hx_pos : 0 < x := one_div_pos.mpr ht_pos
    have hFx_le : rlpUnitProfile α x ≤ x := by
      rw [rlpUnitProfile_eq_of_pos α hx_pos, one_div_one_div]
      refine mul_le_of_le_one_right hx_pos.le ?_
      rw [Real.sqrt_le_one]
      linarith
    obtain ⟨_, _, _, hout⟩ := exists_out_rlpUnitProfile hα2
    have hbdd := bddBelow_rlpOptObjectiveOfProfile_of_out hout
    have hopt_le : rlpOptObjective α ≤ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) := by
      rw [rlpOptObjective_def, rlpOptObjectiveOfProfile_def]
      exact csInf_le hbdd ⟨x, ⟨hx_pos, hFx_le⟩, rfl⟩
    have hsqrt_ge : x * (1 - η) ≤ Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) := by
      rw [rlpUnitProfile_eq_of_pos α hx_pos, one_div_one_div, mul_pow,
        Real.sq_sqrt (mul_nonneg hα_pos.le (gaussianPosPartSqMean_nonneg t))]
      refine Real.le_sqrt_of_sq_le ?_
      have h1η : (1 - η) ^ 2 ≤ 1 - η := by nlinarith
      have h2 : 1 - η ≤ 1 - α * gaussianPosPartSqMean t := by linarith
      calc (x * (1 - η)) ^ 2 = x ^ 2 * (1 - η) ^ 2 := by ring
        _ ≤ x ^ 2 * (1 - α * gaussianPosPartSqMean t) :=
            mul_le_mul_of_nonneg_left (h1η.trans h2) (sq_nonneg x)
        _ = x ^ 2 - x ^ 2 * (α * gaussianPosPartSqMean t) := by ring
    have hneg_ge : x * (1 - η) ≤ -rlpOptObjective α := by linarith
    have hmul_L : x * (1 - η) * L ≤ -rlpOptObjective α * L :=
      mul_le_mul_of_nonneg_right hneg_ge hL_pos.le
    have hxL : x * (1 - η) * L = m * (1 - η) := by
      simp only [x, t, h1δ]
      field_simp [hL_pos.ne', hm_pos.ne']
    have htarget : a < m * (1 - η) := by
      have hmη : m * η < η := mul_lt_of_lt_one_left hη_pos hm_lt
      have : a' < m - η := by simp only [η]; linarith
      nlinarith
    linarith
  · set b' := min b 2
    have hb'_gt : 1 < b' := lt_min hb one_lt_two
    have hb'_le2 : b' ≤ 2 := min_le_right _ _
    have hb'_leb : b' ≤ b := min_le_left _ _
    set m := (1 + b') / 2
    have hm_gt1 : 1 < m := by simp only [m]; linarith
    have hm_ltb' : m < b' := by simp only [m]; linarith
    have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
    set δ := (m - 1) / m
    have hδ_pos : 0 < δ := div_pos (by linarith) hm_pos
    have hδ_lt : δ < 1 / 2 := by
      rw [div_lt_div_iff₀ hm_pos zero_lt_two]
      simp only [m]; linarith
    have h1δ : 1 - δ = 1 / m := by simp only [δ]; field_simp [hm_pos.ne']; ring
    set L₀ := 30 / δ
    let M := max 3 (Real.exp (L₀ ^ 2 / 2 + 1))
    filter_upwards [eventually_gt_atTop M] with α hαM
    have hα3 : 3 < α := (le_max_left _ _).trans_lt hαM
    have hα_pos : 0 < α := by linarith
    have hα_exp : Real.exp (L₀ ^ 2 / 2 + 1) < α := (le_max_right _ _).trans_lt hαM
    have hlog_gt : L₀ ^ 2 / 2 + 1 < Real.log α := by
      rw [← Real.log_exp (L₀ ^ 2 / 2 + 1)]
      exact Real.log_lt_log (Real.exp_pos _) hα_exp
    set L := Real.sqrt (2 * Real.log α)
    have hL_sq : L ^ 2 = 2 * Real.log α := Real.sq_sqrt (by linarith [sq_nonneg L₀])
    have hL_gt : L₀ < L := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hL_gt60 : 60 < L := by
      have : 60 < L₀ := by
        simp only [L₀]
        rw [lt_div_iff₀ hδ_pos]
        linarith
      exact this.trans hL_gt
    have hL_pos : 0 < L := by linarith
    set s := (1 - δ) * L
    have hs_pos : 0 < s := mul_pos (by linarith) hL_pos
    have hprod_gt1 : 1 < α * gaussianPosPartSqMean s := by
      have hg := exp_le_gaussianPosPartSqMean_of_nonneg hs_pos.le
      have hmul : Real.exp (Real.log α - 6 * (s + 1) - (s + 1) ^ 2 / 2) ≤
          α * gaussianPosPartSqMean s := by
        calc Real.exp (Real.log α - 6 * (s + 1) - (s + 1) ^ 2 / 2)
            = Real.exp (Real.log α) * Real.exp (-6 * (s + 1) - (s + 1) ^ 2 / 2) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ α * gaussianPosPartSqMean s := by
              rw [Real.exp_log hα_pos]
              exact mul_le_mul_of_nonneg_left hg hα_pos.le
      refine lt_of_lt_of_le (Real.one_lt_exp_iff.mpr ?_) hmul
      have hlog_eq : Real.log α = L ^ 2 / 2 := by linarith
      rw [hlog_eq]
      have hδL : 30 < δ * L := by
        have := mul_lt_mul_of_pos_left hL_gt hδ_pos
        simp only [L₀] at this
        rw [mul_div_cancel₀ _ hδ_pos.ne'] at this
        linarith
      have hquad : (δ / 2) * L ^ 2 ≤ ((1 - (1 - δ) ^ 2) / 2) * L ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
        nlinarith
      have hexpand : L ^ 2 / 2 - 6 * (s + 1) - (s + 1) ^ 2 / 2 =
          ((1 - (1 - δ) ^ 2) / 2) * L ^ 2 - 7 * (1 - δ) * L - 13 / 2 := by
        simp only [s]; ring
      rw [hexpand]
      nlinarith
    obtain ⟨x₀, hx₀_pos, hFx₀⟩ := exists_slater_rlpUnitProfile hα_pos
    have hopt_ge : -(1 / s) ≤ rlpOptObjective α := by
      rw [rlpOptObjective_def, rlpOptObjectiveOfProfile_def]
      refine le_csInf ⟨_, x₀, ⟨hx₀_pos, hFx₀.le⟩, rfl⟩ ?_
      rintro _ ⟨x, ⟨hx_pos, hFx_le⟩, rfl⟩
      rw [rlpUnitProfile_eq_of_pos α hx_pos] at hFx_le
      have hsqrt_le1 : Real.sqrt (α * gaussianPosPartSqMean (1 / x)) ≤ 1 :=
        le_of_mul_le_mul_left (hFx_le.trans_eq (mul_one x).symm) hx_pos
      have hprod_x : α * gaussianPosPartSqMean (1 / x) ≤ 1 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le1 2
        rwa [Real.sq_sqrt (mul_nonneg hα_pos.le (gaussianPosPartSqMean_nonneg _)), one_pow] at this
      have hg_lt : gaussianPosPartSqMean (1 / x) < gaussianPosPartSqMean s := by
        have : α * gaussianPosPartSqMean (1 / x) < α * gaussianPosPartSqMean s :=
          hprod_x.trans_lt hprod_gt1
        exact lt_of_mul_lt_mul_left this hα_pos.le
      have hs_lt_inv : s < 1 / x := by
        by_contra hnot
        exact hg_lt.not_ge (strictAnti_gaussianPosPartSqMean.antitone (not_lt.mp hnot))
      have hx_lt : x < 1 / s := (lt_one_div hs_pos hx_pos).mp hs_lt_inv
      have hsqrt_x : Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) ≤ x :=
        Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith [sq_nonneg (rlpUnitProfile α x)]⟩
      dsimp only
      linarith
    have hneg_le : -rlpOptObjective α ≤ 1 / s := by linarith
    have hmul_L : -rlpOptObjective α * L ≤ (1 / s) * L :=
      mul_le_mul_of_nonneg_right hneg_le hL_pos.le
    have hsL : (1 / s) * L = m := by
      simp only [s, h1δ]
      field_simp [hL_pos.ne', hm_pos.ne']
    linarith

/-- Magnitude form `|rlpOptObjective α| * √(2 * log α) → 1` as `α → +∞`. -/
theorem tendsto_abs_rlpOptObjective_mul_sqrt_two_log :
    Filter.Tendsto (fun α : ℝ ↦ |rlpOptObjective α| * Real.sqrt (2 * Real.log α))
      Filter.atTop (nhds 1) := by
  refine tendsto_neg_rlpOptObjective_mul_sqrt_two_log.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with α hα
  rw [abs_of_neg (rlpOptObjective_lt_zero hα)]

end LargeAlphaAsymptotics

/-! ### 2. Sign and relative-concentration interval witnesses -/

section SignAndIntervalErrata

/-- Because `rlpOptObjective α < 0` for `α > 2`, the two-sided relative interval
`{r | (1 - ε) * rlpOptObjective α ≤ r ∧ r ≤ (1 + ε) * rlpOptObjective α}` is empty for every
`ε > 0`. -/
theorem erratum_relative_interval_empty {α ε : ℝ} (hα : 2 < α) (hε : 0 < ε) :
    {r : ℝ | (1 - ε) * rlpOptObjective α ≤ r ∧ r ≤ (1 + ε) * rlpOptObjective α} = ∅ := by
  have hneg : rlpOptObjective α < 0 := rlpOptObjective_lt_zero hα
  ext r
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2⟩
  nlinarith

/-- For every ambient dimension `0 < n`, constraint matrix `A`, and nonzero cost vector `c ≠ 0`,
the primal LP objective over the all-ones polyhedron is strictly negative (`< 0` in `EReal`). -/
theorem erratum_primal_allOnes_lt_zero {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    rlpPrimalEReal A c (fun _ ↦ (1 : ℝ)) < 0 := by
  let B : ℝ := 1 + ∑ i : Fin m, |(A *ᵥ (-c).ofLp) i|
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : Fin m, |(A *ᵥ (-c).ofLp) i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  let δ : ℝ := 1 / B
  have hδ_pos : 0 < δ := one_div_pos.mpr hB_pos
  let x₀ : EuclideanSpace ℝ (Fin n) := δ • (-c)
  have hx₀_mem : x₀ ∈ rlpPolyhedron A (fun _ ↦ (1 : ℝ)) := by
    intro i
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hi_le : (A *ᵥ (-c).ofLp) i ≤ B := by
      have habs : |(A *ᵥ (-c).ofLp) i| ≤ ∑ k : Fin m, |(A *ᵥ (-c).ofLp) k| :=
        Finset.single_le_sum (f := fun k : Fin m ↦ |(A *ᵥ (-c).ofLp) k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      simp only [B]
      linarith [le_abs_self ((A *ᵥ (-c).ofLp) i)]
    calc δ * (A *ᵥ (-c).ofLp) i ≤ δ * B := mul_le_mul_of_nonneg_left hi_le hδ_pos.le
      _ = 1 := one_div_mul_cancel hB_pos.ne'
  have hobj_neg : rlpScaledLinearObj c x₀ < 0 := by
    rw [rlpScaledLinearObj_def, real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hsqrt_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    nlinarith [mul_pos (mul_pos hsqrt_pos hδ_pos) hc_pos]
  rw [rlpPrimalEReal_def]
  exact lt_of_le_of_lt (sInf_le ⟨x₀, hx₀_mem, rfl⟩) (EReal.coe_lt_coe_iff.mpr hobj_neg)

end SignAndIntervalErrata

/-! ### 3. Unrestricted random-dual minimax witness -/

section RandomDualStepErrata

/-- Extended-real unrestricted random-dual minimax value over `x ∈ ℝⁿ` and `l ≥ 0`. -/
def rlpUnrestrictedRandomDual {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (a g : Fin m → ℝ) (h : Fin n → ℝ) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin n),
    ⨆ l : {l : Fin m → ℝ // ∀ i, 0 ≤ l i},
      (((Real.sqrt (n : ℝ))⁻¹ *
        (⟪c, x⟫_ℝ + ‖x‖ * ∑ i, l.1 i * g i +
          ‖WithLp.toLp 2 l.1‖ * ⟪WithLp.toLp 2 h, x⟫_ℝ - ∑ i, l.1 i * a i) : ℝ) : EReal)

/-- Definitional unfolding of `rlpUnrestrictedRandomDual`. -/
theorem rlpUnrestrictedRandomDual_def {m n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (a g : Fin m → ℝ) (h : Fin n → ℝ) :
    rlpUnrestrictedRandomDual c a g h =
      ⨅ x : EuclideanSpace ℝ (Fin n),
        ⨆ l : {l : Fin m → ℝ // ∀ i, 0 ≤ l i},
          (((Real.sqrt (n : ℝ))⁻¹ *
            (⟪c, x⟫_ℝ + ‖x‖ * ∑ i, l.1 i * g i +
              ‖WithLp.toLp 2 l.1‖ * ⟪WithLp.toLp 2 h, x⟫_ℝ - ∑ i, l.1 i * a i) : ℝ) : EReal) := by
  rfl

private lemma iSup_Ici_coe_add_mul (x₀ b : ℝ) :
    (⨆ u : Ici (0 : ℝ), ((x₀ + u.1 * b : ℝ) : EReal)) =
      if b ≤ 0 then ((x₀ : ℝ) : EReal) else ⊤ := by
  split_ifs with hb
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr ?_
      have hu0 : 0 ≤ u.1 := u.2
      nlinarith
    · simpa using le_iSup (fun u : Ici (0 : ℝ) ↦ ((x₀ + u.1 * b : ℝ) : EReal)) ⟨0, le_rfl⟩
  · push Not at hb
    rcases eq_top_or_lt_top (⨆ u : Ici (0 : ℝ), ((x₀ + u.1 * b : ℝ) : EReal)) with htop | hlt
    · exact htop
    · exfalso
      have hnbot : (⨆ u : Ici (0 : ℝ), ((x₀ + u.1 * b : ℝ) : EReal)) ≠ ⊥ :=
        fun hbot ↦ (EReal.bot_lt_coe _).not_ge (hbot ▸ le_iSup
          (fun u : Ici (0 : ℝ) ↦ ((x₀ + u.1 * b : ℝ) : EReal)) ⟨0, le_rfl⟩)
      lift (⨆ u : Ici (0 : ℝ), ((x₀ + u.1 * b : ℝ) : EReal)) to ℝ
        using ⟨hlt.ne, hnbot⟩ with M hM
      let u₀ : ℝ := max 0 ((M + 1 - x₀) / b)
      have hleM := hM ▸ le_iSup
        (fun u : Ici (0 : ℝ) ↦ ((x₀ + u.1 * b : ℝ) : EReal)) ⟨u₀, le_max_left _ _⟩
      rw [EReal.coe_le_coe_iff] at hleM
      have hu_ge : (M + 1 - x₀) / b ≤ u₀ := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hu_ge hb.le
      rw [div_mul_cancel₀ _ hb.ne'] at hmul
      linarith

/-- Concrete `m = n = 1` witness with `‖c‖ = √1` and `a = 1` where `rlpUnrestrictedRandomDual`
equals `-1 / 4` whereas the scalar radial min-max expression equals `0`. -/
theorem erratum_pointwise_random_dual_step :
    let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let a : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let g : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let h : Fin 1 → ℝ := fun _ ↦ (-4 : ℝ)
    ‖c‖ = Real.sqrt (1 : ℝ) ∧
      rlpUnrestrictedRandomDual c a g h = ((-1 / 4 : ℝ) : EReal) ∧
      (⨅ r : Ici (0 : ℝ), ⨆ l : Ici (0 : ℝ),
        (((-r.1 * ‖c + l.1 • WithLp.toLp 2 h‖ +
          l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r.1 * g i - a i))‖) : ℝ) : EReal)) =
        (0 : EReal) ∧
      rlpUnrestrictedRandomDual c a g h ≠
        (⨅ r : Ici (0 : ℝ), ⨆ l : Ici (0 : ℝ),
          (((-r.1 * ‖c + l.1 • WithLp.toLp 2 h‖ +
            l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r.1 * g i - a i))‖) : ℝ) : EReal)) := by
  intro c a g h
  have hnorm_c : ‖c‖ = Real.sqrt (1 : ℝ) := by simp [c, PiLp.norm_single]
  have hrd : rlpUnrestrictedRandomDual c a g h = ((-1 / 4 : ℝ) : EReal) := by
    rw [rlpUnrestrictedRandomDual_def]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 1),
        (⨆ l : {l : Fin 1 → ℝ // ∀ i, 0 ≤ l i},
          (((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ *
            (⟪c, x⟫_ℝ + ‖x‖ * ∑ i, l.1 i * g i +
              ‖WithLp.toLp 2 l.1‖ * ⟪WithLp.toLp 2 h, x⟫_ℝ -
              ∑ i, l.1 i * a i) : ℝ) : EReal)) =
          if -1 / 4 ≤ x 0 then ((x 0 : ℝ) : EReal) else ⊤ := by
      intro x
      have hterm : ∀ l : {l : Fin 1 → ℝ // ∀ i, 0 ≤ l i},
          (Real.sqrt ((1 : ℕ) : ℝ))⁻¹ *
            (⟪c, x⟫_ℝ + ‖x‖ * ∑ i, l.1 i * g i +
              ‖WithLp.toLp 2 l.1‖ * ⟪WithLp.toLp 2 h, x⟫_ℝ - ∑ i, l.1 i * a i) =
            x 0 + l.1 0 * (-4 * x 0 - 1) := by
        intro l
        have hl_norm : ‖WithLp.toLp 2 l.1‖ = l.1 0 := by
          rw [PiLp.norm_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq (l.2 0)]
        simp only [Nat.cast_one, Real.sqrt_one, inv_one, one_mul, hl_norm,
          Fin.sum_univ_one, c, a, g, h, PiLp.inner_apply, RCLike.inner_apply,
          starRingEnd_apply, star_trivial, PiLp.single_apply, ↓reduceIte]
        ring
      simp_rw [hterm]
      have heq_sup : (⨆ l : {l : Fin 1 → ℝ // ∀ i, 0 ≤ l i},
          ((x 0 + l.1 0 * (-4 * x 0 - 1) : ℝ) : EReal)) =
          ⨆ u : Ici (0 : ℝ), ((x 0 + u.1 * (-4 * x 0 - 1) : ℝ) : EReal) := by
        refine le_antisymm
          (iSup_le fun l ↦ le_iSup
            (fun u : Ici (0 : ℝ) ↦ ((x 0 + u.1 * (-4 * x 0 - 1) : ℝ) : EReal)) ⟨l.1 0, l.2 0⟩)
          (iSup_le fun u ↦ le_iSup
            (fun l : {l : Fin 1 → ℝ // ∀ i, 0 ≤ l i} ↦
              ((x 0 + l.1 0 * (-4 * x 0 - 1) : ℝ) : EReal)) ⟨fun _ ↦ u.1, fun _ ↦ u.2⟩)
      rw [heq_sup, iSup_Ici_coe_add_mul]
      split_ifs <;> first | rfl | (exfalso; linarith)
    simp_rw [hinner]
    refine le_antisymm ?_ ?_
    · let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 / 4 : ℝ))
      have hx₀ : x₀ 0 = -1 / 4 := rfl
      refine (iInf_le (fun x : EuclideanSpace ℝ (Fin 1) ↦
        if -1 / 4 ≤ x 0 then ((x 0 : ℝ) : EReal) else ⊤) x₀).trans ?_
      simp only [hx₀, le_rfl, ↓reduceIte]
    · refine le_iInf fun x ↦ ?_
      split_ifs with hx0
      · exact EReal.coe_le_coe_iff.mpr hx0
      · exact le_top
  have hrhs : (⨅ r : Ici (0 : ℝ), ⨆ l : Ici (0 : ℝ),
      (((-r.1 * ‖c + l.1 • WithLp.toLp 2 h‖ +
        l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r.1 * g i - a i))‖) : ℝ) : EReal)) =
      (0 : EReal) := by
    have hpos_zero : ∀ r : ℝ, posPartVec (WithLp.toLp 2 (fun i ↦ r * g i - a i)) = 0 := by
      intro r; ext i; fin_cases i; simp [g, a]
    have hsup : ∀ r : Ici (0 : ℝ),
        (⨆ l : Ici (0 : ℝ),
          (((-r.1 * ‖c + l.1 • WithLp.toLp 2 h‖ +
            l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ r.1 * g i - a i))‖) : ℝ) : EReal)) =
          (0 : EReal) := by
      intro r
      simp_rw [hpos_zero r.1, norm_zero, mul_zero, add_zero]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun l ↦ EReal.coe_le_coe_iff.mpr ?_
        have : 0 ≤ r.1 * ‖c + l.1 • WithLp.toLp 2 h‖ := mul_nonneg r.2 (norm_nonneg _)
        linarith
      · let l₀ : Ici (0 : ℝ) := ⟨1 / 4, by norm_num⟩
        have hzero_vec : c + l₀.1 • WithLp.toLp 2 h = 0 := by
          ext i; fin_cases i; simp [c, h, l₀]
        have hzero_val : ((-r.1 * ‖c + l₀.1 • WithLp.toLp 2 h‖ : ℝ) : EReal) = 0 := by
          rw [hzero_vec, norm_zero, mul_zero, EReal.coe_zero]
        exact hzero_val ▸ le_iSup
          (fun l : Ici (0 : ℝ) ↦ (((-r.1 * ‖c + l.1 • WithLp.toLp 2 h‖) : ℝ) : EReal)) l₀
    simp_rw [hsup]
    have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    exact ciInf_const
  refine ⟨hnorm_c, hrd, hrhs, ?_⟩
  rw [hrd, hrhs]
  intro heq
  have : (-1 / 4 : ℝ) = 0 := EReal.coe_eq_coe_iff.mp heq
  norm_num at this

/-- On the same `m = n = 1` witness `(c, a, g, h)`, the intermediate sphere-norm expression
before minimizing over `x` also evaluates to `0` rather than `-1 / 4`. -/
theorem erratum_pointwise_random_dual_ta18a0 :
    let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let a : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let g : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let h : Fin 1 → ℝ := fun _ ↦ (-4 : ℝ)
    (⨅ x : EuclideanSpace ℝ (Fin 1), ⨆ l : Ici (0 : ℝ),
      (((Real.sqrt (1 : ℝ))⁻¹ *
        (⟪c, x⟫_ℝ + l.1 * ⟪WithLp.toLp 2 h, x⟫_ℝ +
          l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i))‖) : ℝ) : EReal)) =
      (0 : EReal) := by
  intro c a g h
  have hpos_zero : ∀ r : ℝ, posPartVec (WithLp.toLp 2 (fun i ↦ r * g i - a i)) = 0 := by
    intro r; ext i; fin_cases i; simp [g, a]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1),
      (⨆ l : Ici (0 : ℝ),
        (((Real.sqrt (1 : ℝ))⁻¹ *
          (⟪c, x⟫_ℝ + l.1 * ⟪WithLp.toLp 2 h, x⟫_ℝ +
            l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i))‖) : ℝ) : EReal)) =
        if 0 ≤ x 0 then ((x 0 : ℝ) : EReal) else ⊤ := by
    intro x
    have hterm : ∀ l : Ici (0 : ℝ),
        (Real.sqrt (1 : ℝ))⁻¹ *
          (⟪c, x⟫_ℝ + l.1 * ⟪WithLp.toLp 2 h, x⟫_ℝ +
            l.1 * ‖posPartVec (WithLp.toLp 2 (fun i ↦ ‖x‖ * g i - a i))‖) =
          x 0 + l.1 * (-4 * x 0) := by
      intro l
      rw [hpos_zero ‖x‖, norm_zero, mul_zero, add_zero]
      simp only [Real.sqrt_one, inv_one, one_mul, c, h,
        PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Fin.sum_univ_one, PiLp.single_apply, ↓reduceIte]
      ring
    simp_rw [hterm, iSup_Ici_coe_add_mul]
    split_ifs <;> first | rfl | (exfalso; linarith)
  simp_rw [hinner]
  refine le_antisymm ?_ ?_
  · refine (iInf_le (fun x : EuclideanSpace ℝ (Fin 1) ↦
      if 0 ≤ x 0 then ((x 0 : ℝ) : EReal) else ⊤) 0).trans ?_
    simp
  · refine le_iInf fun x ↦ ?_
    split_ifs with hx0
    · exact EReal.coe_le_coe_iff.mpr hx0
    · exact le_top

end RandomDualStepErrata

/-! ### 4. Subcritical `0 < α < 2` and underdetermined `m < n` unboundedness -/

section SubcriticalAndUnderdeterminedErrata

/-- In the subcritical regime `0 < α < 2`, every `x > 0` satisfies `rlpUnitProfile α x < x`,
`-√(x^2 - rlpUnitProfile α x ^ 2) → -∞` as `x → +∞`, and the variational objective set is
unbounded below. -/
theorem erratum_subcritical_unbounded_below {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) :
    (∀ᶠ x : ℝ in Filter.atTop, rlpUnitProfile α x < x) ∧
      Filter.Tendsto (fun x : ℝ ↦ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2))
        Filter.atTop Filter.atBot ∧
      ¬ BddBelow ((fun x ↦ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2)) ''
        {x : ℝ | 0 < x ∧ rlpUnitProfile α x ≤ x}) := by
  have hα_pos : 0 < α := hα.1
  have hα_lt2 : α < 2 := hα.2
  set κ := Real.sqrt (1 - α / 2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hpt : ∀ {x : ℝ}, 0 < x →
      rlpUnitProfile α x < x ∧ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) ≤ -κ * x := by
    intro x hx
    have hg_lt : gaussianPosPartSqMean (1 / x) < 1 / 2 := by
      rw [← gaussianPosPartSqMean_zero]
      exact strictAnti_gaussianPosPartSqMean (one_div_pos.mpr hx)
    have hprod_lt : α * gaussianPosPartSqMean (1 / x) < α / 2 := by nlinarith
    have hFx_lt : rlpUnitProfile α x < x := by
      rw [rlpUnitProfile_eq_of_pos α hx]
      refine mul_lt_of_lt_one_right hx ?_
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      linarith
    have hsqrt_ge : κ * x ≤ Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) := by
      rw [rlpUnitProfile_eq_of_pos α hx, mul_pow,
        Real.sq_sqrt (mul_nonneg hα_pos.le (gaussianPosPartSqMean_nonneg _))]
      refine Real.le_sqrt_of_sq_le ?_
      have hκ_sq : κ ^ 2 = 1 - α / 2 := Real.sq_sqrt (by linarith)
      calc (κ * x) ^ 2 = x ^ 2 * (1 - α / 2) := by rw [mul_pow, hκ_sq, mul_comm]
        _ ≤ x ^ 2 * (1 - α * gaussianPosPartSqMean (1 / x)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
        _ = x ^ 2 - x ^ 2 * (α * gaussianPosPartSqMean (1 / x)) := by ring
    exact ⟨hFx_lt, by linarith⟩
  have hev_lt : ∀ᶠ x : ℝ in Filter.atTop, rlpUnitProfile α x < x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hpt hx).1
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2))
      Filter.atTop Filter.atBot := by
    have hlin : Filter.Tendsto (fun x : ℝ ↦ -κ * x) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hκ_pos tendsto_id)
    refine tendsto_atBot_mono' Filter.atTop ?_ hlin
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hpt hx).2
  refine ⟨hev_lt, htend, ?_⟩
  rintro ⟨B, hB⟩
  let x := max 1 ((|B| + 1) / κ)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hFx_lt, hval_le⟩ := hpt hx_pos
  have hB_le : B ≤ -Real.sqrt (x ^ 2 - rlpUnitProfile α x ^ 2) :=
    hB ⟨x, ⟨hx_pos, hFx_lt.le⟩, rfl⟩
  have hx_ge : (|B| + 1) / κ ≤ x := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hx_ge hκ_pos.le
  rw [mul_div_cancel₀ _ hκ_pos.ne'] at hmul
  linarith [neg_abs_le B]

/-- Deterministic Farkas / LP-duality unboundedness criterion: whenever `0 < n`,
`rlpPolyhedron A a` is nonempty, and `c.ofLp ∉ range Aᵀ.mulVec`, the primal LP value is `⊥`. -/
theorem rlpPrimalEReal_eq_bot_of_not_mem_range_transpose {m n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)} {a : Fin m → ℝ}
    (hne : (rlpPolyhedron A a).Nonempty) (hc : c.ofLp ∉ Set.range Aᵀ.mulVec) :
    rlpPrimalEReal A c a = ⊥ := by
  by_contra hnbot
  obtain ⟨x₀, hx₀⟩ := hne
  have hntop : rlpPrimalEReal A c a ≠ ⊤ := by
    intro htop
    have hle : rlpPrimalEReal A c a ≤ (rlpScaledLinearObj c x₀ : EReal) := by
      rw [rlpPrimalEReal_def]
      exact sInf_le ⟨x₀, hx₀, rfl⟩
    rw [htop] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  lift rlpPrimalEReal A c a to ℝ using ⟨hntop, hnbot⟩ with M hM
  have hfeas_eq : ∀ x : Fin n → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x ↔
        WithLp.toLp 2 x ∈ rlpPolyhedron A a := fun x ↦ by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, mem_rlpPolyhedron_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
  have hP_ne : ∃ x : Fin n → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x :=
    ⟨x₀.ofLp, (hfeas_eq x₀.ofLp).mpr hx₀⟩
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hbound : ∀ x : Fin n → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-a) x →
        Real.sqrt (n : ℝ) * M ≤ c.ofLp ⬝ᵥ x := by
    intro x hx
    have hle : (M : EReal) ≤ (rlpScaledLinearObj c (WithLp.toLp 2 x) : EReal) := by
      rw [hM, rlpPrimalEReal_def]
      exact sInf_le ⟨WithLp.toLp 2 x, (hfeas_eq x).mp hx, rfl⟩
    rw [rlpScaledLinearObj_def] at hle
    have hreal : M ≤ (Real.sqrt (n : ℝ))⁻¹ * ⟪c, WithLp.toLp 2 x⟫_ℝ :=
      EReal.coe_le_coe_iff.mp hle
    have hdot : ⟪c, WithLp.toLp 2 x⟫_ℝ = c.ofLp ⬝ᵥ x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hmul := mul_le_mul_of_nonneg_left hreal hsqrt_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, hdot] at hmul
  obtain ⟨y, hy, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le hP_ne hbound
  have heq := hy.transpose_mulVec_eq
  rw [Matrix.transpose_neg, Matrix.neg_mulVec, ← Matrix.mulVec_neg] at heq
  exact hc ⟨-y, heq⟩

/-- In the underdetermined regime `m < n`, for every `A : Matrix (Fin m) (Fin n) ℝ` and `a ≥ 0`,
there exists a cost vector `c` with `‖c‖ = √n` such that `rlpPrimalEReal A c a = ⊥`. -/
theorem exists_norm_eq_sqrt_rlpPrimalEReal_eq_bot_of_lt {m n : ℕ} (hmn : m < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ c : EuclideanSpace ℝ (Fin n), ‖c‖ = Real.sqrt (n : ℝ) ∧ rlpPrimalEReal A c a = ⊥ := by
  have hn : 0 < n := Nat.zero_lt_of_lt hmn
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin Aᵀ
  have hlt_rank : Module.finrank ℝ (LinearMap.range L) < Module.finrank ℝ (Fin n → ℝ) := by
    calc Module.finrank ℝ (LinearMap.range L)
        ≤ Module.finrank ℝ (Fin m → ℝ) := LinearMap.finrank_range_le L
      _ = m := Module.finrank_fin_fun ℝ
      _ < n := hmn
      _ = Module.finrank ℝ (Fin n → ℝ) := (Module.finrank_fin_fun ℝ).symm
  have hne_top : LinearMap.range L ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt_rank
    exact hlt_rank.false
  have hex : ∃ v : Fin n → ℝ, v ∉ LinearMap.range L := by
    by_contra hall
    push Not at hall
    exact hne_top (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v, hv⟩ := hex
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv (hv0 ▸ Submodule.zero_mem _)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ hv_ne (congrArg WithLp.ofLp hu0)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let s : ℝ := Real.sqrt (n : ℝ) / ‖u‖
  have hs_pos : 0 < s := div_pos hsqrt_pos hu_pos
  let c : EuclideanSpace ℝ (Fin n) := s • u
  refine ⟨c, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact div_mul_cancel₀ _ hu_pos.ne'
  · refine rlpPrimalEReal_eq_bot_of_not_mem_range_transpose hn
      ⟨0, fun i ↦ by simpa using ha i⟩ ?_
    rintro ⟨y, hy⟩
    apply hv
    refine ⟨s⁻¹ • y, ?_⟩
    change Aᵀ *ᵥ (s⁻¹ • y) = v
    rw [Matrix.mulVec_smul, hy]
    change s⁻¹ • (s • v) = v
    rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]

end SubcriticalAndUnderdeterminedErrata

/-! ### 5. Literal display ratio `rlpOptObjective α / √(2 * log α)` -/

section LiteralDisplayRatioErratum

/-- The literal display ratio `rlpOptObjective α / √(2 * log α)` tends to `0` (not `1`) as
`α → +∞`. -/
theorem erratum_literal_display_eq_alpjainf_tendsto_zero :
    Filter.Tendsto (fun α : ℝ ↦ rlpOptObjective α / Real.sqrt (2 * Real.log α))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun α : ℝ ↦ (2 * Real.log α)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop zero_lt_two Real.tendsto_log_atTop)
  have hprod := (tendsto_neg_rlpOptObjective_mul_sqrt_two_log.mul hinv).neg
  simp only [mul_zero, neg_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with α hα
  have hlog_pos : 0 < Real.log α := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.log α) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * Real.log α) ^ 2 = 2 * Real.log α := Real.sq_sqrt (by positivity)
  have hinv_eq : (2 * Real.log α)⁻¹ = (Real.sqrt (2 * Real.log α) ^ 2)⁻¹ :=
    congrArg Inv.inv hsq.symm
  change -(-rlpOptObjective α * Real.sqrt (2 * Real.log α) * (2 * Real.log α)⁻¹) =
    rlpOptObjective α / Real.sqrt (2 * Real.log α)
  rw [hinv_eq]
  field_simp [hsqrt_pos.ne']

end LiteralDisplayRatioErratum

end Papers.arxiv_2403_03637
