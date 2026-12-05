module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Probability.Cdf.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Heavy-Tail Interarrivals, Log-Slow-Variation, and Renewal Quantile Scaling

Core heavy-tail distribution definitions, discrete-tail bridge, Karamata log-integral asymptotics
`ℓ*(x) = ∫_1^x (ℓ(t)/t) dt`, and regular-variation/Potter bounds for the renewal quantiles `b_n`
from Section 2 and the Appendix of Ould-Haye and Philippe (`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».renewalWalk`, `runningMax`, `logSlowVar`, `renewalQuantile`,
  `tailFactor`, `HasHeavyTail`, `HasHeavyTail.of_discrete_Ioi`.
- `Papers.«arxiv-2409.09498».HasHeavyTail.karamata_bounds`,
  `HasHeavyTail.tendsto_div_logSlowVar_zero`, `HasHeavyTail.isSlowlyVarying_logSlowVar`.
- `Papers.«arxiv-2409.09498».HasHeavyTail.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile`,
  `HasHeavyTail.exists_potter_bound_renewalQuantile`,
  `HasHeavyTail.tendsto_renewalQuantile_rpow_div_nat_zero`.
- `Papers.«arxiv-2409.09498».HasHeavyTail.exists_potter_lower_tailFactor`,
  `HasHeavyTail.tendsto_logSlowVar_mul_div_self`,
  `HasHeavyTail.exists_integral_tailFactor_le`,
  `HasHeavyTail.exists_potter_bound_logSlowVar_renewalQuantile`.

## Source correspondence

In `subsampling.tex`:
- `\label{heavy tail}`, `\label{karamata1}`, `\label{elstar}`, `\label{karamata00}`, `\label{bn}`:
  `HasHeavyTail`, `HasHeavyTail.karamata_bounds`, `logSlowVar`,
  `HasHeavyTail.tendsto_div_logSlowVar_zero`, `renewalQuantile`,
  `HasHeavyTail.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile`.

## Formalization notes

None in this core quantile layer (see `Papers/arxiv-2409.09498/RenewalTechnical.lean` and
`Papers/arxiv-2409.09498/RenewalInverseMoments.lean` for formalization notes concerning Lemma 1
and limiting constants).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09498
/-! ### 1. Core Definitions, Discrete-Tail Bridge, and Karamata Bounds -/

section CoreDefs

variable {Ω : Type*}

/-- Partial-sum renewal process `T_n = ∑_{j=0}^{n-1} Δ_j` (`T_0 = 0`). -/
def renewalWalk (Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, Δ j ω

@[simp, grind =] lemma renewalWalk_apply (Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    renewalWalk Δ n ω = ∑ j ∈ Finset.range n, Δ j ω := rfl

lemma renewalWalk_def (Δ : ℕ → Ω → ℝ) (n : ℕ) :
    renewalWalk Δ n = fun ω ↦ ∑ j ∈ Finset.range n, Δ j ω := rfl

@[simp] lemma renewalWalk_zero (Δ : ℕ → Ω → ℝ) (ω : Ω) : renewalWalk Δ 0 ω = 0 := by simp

lemma renewalWalk_sub_eq_sum_Ico (Δ : ℕ → Ω → ℝ) {a b : ℕ} (hab : a ≤ b) (ω : Ω) :
    renewalWalk Δ b ω - renewalWalk Δ a ω = ∑ j ∈ Finset.Ico a b, Δ j ω := by
  simp only [renewalWalk]
  rw [← Finset.sum_range_add_sum_Ico (fun j ↦ Δ j ω) hab, add_sub_cancel_left]

lemma measurable_renewalWalk [MeasurableSpace Ω] {Δ : ℕ → Ω → ℝ} (hΔ : ∀ n, Measurable (Δ n))
    (n : ℕ) : Measurable (renewalWalk Δ n) :=
  Finset.measurable_sum (Finset.range n) fun j _ ↦ hΔ j

/-- Running maximum `M_n = max(Δ_0, ..., Δ_{n-1})` (`M_0 = 0`). -/
def runningMax (Δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : n = 0 then 0
  else (Finset.range n).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h)⟩ (fun j ↦ Δ j ω)

@[simp] lemma runningMax_zero (Δ : ℕ → Ω → ℝ) (ω : Ω) : runningMax Δ 0 ω = 0 := by
  simp [runningMax]

lemma runningMax_of_pos (Δ : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    runningMax Δ n ω = (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ (fun j ↦ Δ j ω) := by
  simp [runningMax, hn.ne']

lemma le_runningMax {Δ : ℕ → Ω → ℝ} {n j : ℕ} (hj : j < n) (ω : Ω) :
    Δ j ω ≤ runningMax Δ n ω := by
  rw [runningMax_of_pos Δ (Nat.zero_lt_of_lt hj)]
  exact Finset.le_sup' (fun k ↦ Δ k ω) (Finset.mem_range.mpr hj)

lemma runningMax_lt_iff {Δ : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) {y : ℝ} (ω : Ω) :
    runningMax Δ n ω < y ↔ ∀ j ∈ Finset.range n, Δ j ω < y := by
  rw [runningMax_of_pos Δ hn]; exact Finset.sup'_lt_iff (H := ⟨0, Finset.mem_range.mpr hn⟩)

lemma runningMax_le_renewalWalk {Δ : ℕ → Ω → ℝ} (n : ℕ) {ω : Ω} (hnn : ∀ j, 0 ≤ Δ j ω) :
    runningMax Δ n ω ≤ renewalWalk Δ n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [runningMax_of_pos Δ hn]
    exact Finset.sup'_le _ _ fun j hj ↦ Finset.single_le_sum (fun k _ ↦ hnn k) hj

lemma measurable_runningMax [MeasurableSpace Ω] {Δ : ℕ → Ω → ℝ} (hΔ : ∀ n, Measurable (Δ n))
    (n : ℕ) : Measurable (runningMax Δ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show runningMax Δ 0 = 0 from funext (runningMax_zero Δ)]; exact measurable_const
  · have hfun : runningMax Δ n = (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ Δ := by
      ext ω
      rw [runningMax_of_pos Δ hn ω]
      exact (Finset.sup'_apply ⟨0, Finset.mem_range.mpr hn⟩ Δ ω).symm
    rw [hfun]
    exact Finset.measurable_sup' _ fun j _ ↦ hΔ j

/-- Integrated slowly varying factor `ℓ*(x) = ∫_1^x (ℓ(t) / t) dt`. -/
noncomputable def logSlowVar (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, ℓ t / t

lemma logSlowVar_def (ℓ : ℝ → ℝ) (x : ℝ) : logSlowVar ℓ x = ∫ t in (1 : ℝ)..x, ℓ t / t := rfl
@[simp] lemma logSlowVar_one (ℓ : ℝ → ℝ) : logSlowVar ℓ 1 = 0 := by simp [logSlowVar]

/-- Quantile normalizing sequence `b_n := genInvCdf (cdf μ) (1 - 1/n)`. -/
noncomputable def renewalQuantile (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μ) (1 - (n : ℝ)⁻¹)

lemma renewalQuantile_def (μ : Measure ℝ) (n : ℕ) :
    renewalQuantile μ n = ProbabilityTheory.genInvCdf (ProbabilityTheory.cdf μ) (1 - (n : ℝ)⁻¹) :=
  rfl

/-- Heavy-tail interarrival condition on `(0, ∞)` with index `0 < α ≤ 1` and `μ([x, ∞)) =
x^{-α} ℓ(x)` for `x ≥ 1`. -/
def HasHeavyTail (μ : Measure ℝ) (α : ℝ) (ℓ : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧ 0 < α ∧ α ≤ 1 ∧
    Asymptotics.IsSlowlyVarying ℓ ∧ ∀ x : ℝ, 1 ≤ x → μ.real (Set.Ici x) = x ^ (-α) * ℓ x

@[simp, grind =] lemma hasHeavyTail_iff {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} :
    HasHeavyTail μ α ℓ ↔
      IsProbabilityMeasure μ ∧ μ (Set.Iic 0) = 0 ∧ 0 < α ∧ α ≤ 1 ∧
        Asymptotics.IsSlowlyVarying ℓ ∧
        ∀ x : ℝ, 1 ≤ x → μ.real (Set.Ici x) = x ^ (-α) * ℓ x := Iff.rfl

lemma HasHeavyTail.isProbabilityMeasure {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : IsProbabilityMeasure μ := h.1
lemma HasHeavyTail.measure_Iic_zero {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : μ (Set.Iic 0) = 0 := h.2.1
lemma HasHeavyTail.alpha_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : 0 < α := h.2.2.1
lemma HasHeavyTail.alpha_le_one {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : α ≤ 1 := h.2.2.2.1
lemma HasHeavyTail.isSlowlyVarying {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : Asymptotics.IsSlowlyVarying ℓ := h.2.2.2.2.1
lemma HasHeavyTail.measureReal_Ici {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 ≤ x) :
    μ.real (Set.Ici x) = x ^ (-α) * ℓ x := h.2.2.2.2.2 x hx

/-- For every `x ≥ 1`, `ℓ x > 0`. -/
theorem HasHeavyTail.slowlyVarying_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 ≤ x) : 0 < ℓ x := by
  have := h.isProbabilityMeasure
  obtain ⟨y, hy_ge, hy_pos⟩ := ((eventually_ge_atTop x).and h.isSlowlyVarying.eventually_pos).exists
  have hmy : 0 < μ.real (Set.Ici y) := by
    rw [h.measureReal_Ici (hx.trans hy_ge)]
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hx.trans hy_ge)) _) hy_pos
  have hmx := hmy.trans_le (measureReal_mono (Set.Ici_subset_Ici.mpr hy_ge))
  rw [h.measureReal_Ici hx] at hmx
  exact pos_of_mul_pos_right hmx (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _)

theorem HasHeavyTail.measureReal_Ici_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 ≤ x) : 0 < μ.real (Set.Ici x) := by
  rw [h.measureReal_Ici hx]
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _) (h.slowlyVarying_pos hx)

theorem HasHeavyTail.measureReal_Ioi_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) (x : ℝ) : 0 < μ.real (Set.Ioi x) := by
  have := h.isProbabilityMeasure
  exact (h.measureReal_Ici_pos (le_max_right (x + 1) 1)).trans_le
    (measureReal_mono fun _ hz ↦ lt_of_lt_of_le (by linarith [le_max_left (x + 1) 1]) hz)

/-- Local Karamata upper and lower bounds on `[1, a]`. -/
theorem HasHeavyTail.karamata_bounds {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x a : ℝ} (hx : 1 ≤ x) (hxa : x ≤ a) :
    0 < μ.real (Set.Ici a) ∧ μ.real (Set.Ici a) ≤ ℓ x ∧ ℓ x ≤ a ^ α := by
  have := h.isProbabilityMeasure
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  refine ⟨h.measureReal_Ici_pos (hx.trans hxa), ?_, ?_⟩
  · have h1 : μ.real (Set.Ici a) ≤ μ.real (Set.Ici x) :=
      measureReal_mono (Set.Ici_subset_Ici.mpr hxa)
    rw [h.measureReal_Ici hx] at h1
    have hpow : x ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg hx_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx h.alpha_pos.le)
    exact h1.trans (mul_le_of_le_one_left (h.slowlyVarying_pos hx).le hpow)
  · have hmx : μ.real (Set.Ici x) ≤ 1 := measureReal_le_one
    rw [h.measureReal_Ici hx] at hmx
    have hmul := mul_le_mul_of_nonneg_left hmx (Real.rpow_pos_of_pos hx_pos α).le
    rw [← mul_assoc, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero,
      one_mul, mul_one] at hmul
    exact hmul.trans (Real.rpow_le_rpow hx_pos.le hxa h.alpha_pos.le)

/-- Canonical Borel measurable tail factor agreeing with `ℓ` on `[1, ∞)`. -/
def tailFactor (μ : Measure ℝ) (α : ℝ) (x : ℝ) : ℝ :=
  if 1 ≤ x then x ^ α * μ.real (Set.Ici x) else 1

lemma measurable_tailFactor (μ : Measure ℝ) [IsFiniteMeasure μ] (α : ℝ) :
    Measurable (tailFactor μ α) :=
  Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (1 : ℝ)))
    ((measurable_id.pow_const α).mul (Antitone.measurable fun _ _ hxy ↦
      measureReal_mono (Set.Ici_subset_Ici.mpr hxy))) measurable_const

lemma HasHeavyTail.eq_tailFactor_of_one_le {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 ≤ x) : ℓ x = tailFactor μ α x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  simp only [tailFactor, ite_eq_left hx, h.measureReal_Ici hx]
  rw [← mul_assoc, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, one_mul]

lemma HasHeavyTail.isSlowlyVarying_tailFactor {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : Asymptotics.IsSlowlyVarying (tailFactor μ α) :=
  h.isSlowlyVarying.congr ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦
    h.eq_tailFactor_of_one_le hx)

lemma HasHeavyTail.logSlowVar_eq_tailFactor {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 ≤ x) :
    logSlowVar ℓ x = logSlowVar (tailFactor μ α) x :=
  intervalIntegral.integral_congr fun _ ht ↦
    by rw [uIcc_of_le hx] at ht; rw [h.eq_tailFactor_of_one_le ht.1]

/-- Strict tail equivalence `μ((x, ∞)) ~ x^{-α} ℓ(x)` as `x → +∞`. -/
theorem HasHeavyTail.isEquivalent_measureReal_Ioi {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) :
    (fun x : ℝ ↦ μ.real (Set.Ioi x)) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x) := by
  have := h.isProbabilityMeasure
  have hpos_rhs : ∀ᶠ x in atTop, 0 < x ^ (-α) * ℓ x :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _) (h.slowlyVarying_pos hx)
  refine isEquivalent_of_tendsto_one (tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
  · rcases le_or_gt a 0 with ha0 | _
    · exact (eventually_ge_atTop (1 : ℝ)).and hpos_rhs |>.mono fun x ⟨_, hrx⟩ ↦
        ha0.trans_lt (div_pos (h.measureReal_Ioi_pos x) hrx)
    · have hc := (Real.continuousAt_rpow_const (1 : ℝ) (-α) (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hc
      have hadd : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + ε) (𝓝 0) (𝓝 1) := by
        simpa only [add_zero, id_eq] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0))
      have hcomp : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ (-α)) (𝓝[>] 0) (𝓝 1) :=
        hc.comp (tendsto_nhdsWithin_of_tendsto_nhds hadd)
      obtain ⟨ε, hε_lt, hε_mem⟩ :=
        ((hcomp.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
      have hε_pos : 0 < ε := hε_mem
      have hratio : Tendsto (fun x : ℝ ↦ (1 + ε) ^ (-α) * (ℓ ((1 + ε) * x) / ℓ x))
          atTop (𝓝 ((1 + ε) ^ (-α))) := by
        simpa using tendsto_const_nhds.mul (h.isSlowlyVarying.tendsto_div (by linarith))
      filter_upwards [eventually_ge_atTop (1 : ℝ), hpos_rhs,
        hratio.eventually (lt_mem_nhds hε_lt)] with x hx hrx hlt
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      have hlow : μ.real (Set.Ici ((1 + ε) * x)) ≤ μ.real (Set.Ioi x) :=
        measureReal_mono fun _ hz ↦ lt_of_lt_of_le (by nlinarith) hz
      rw [h.measureReal_Ici (by nlinarith), Real.mul_rpow (by linarith) hx_pos.le] at hlow
      have heq : (1 + ε) ^ (-α) * x ^ (-α) * ℓ ((1 + ε) * x) / (x ^ (-α) * ℓ x) =
          (1 + ε) ^ (-α) * (ℓ ((1 + ε) * x) / ℓ x) := by
        have h1 := (Real.rpow_pos_of_pos hx_pos (-α)).ne'; have h2 := (h.slowlyVarying_pos hx).ne'
        field_simp
      exact hlt.trans_le (heq ▸ div_le_div_of_nonneg_right hlow hrx.le)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hpos_rhs] with x hx hrx
    exact ((div_le_one hrx).mpr ((measureReal_mono Set.Ioi_subset_Ici_self).trans_eq
      (h.measureReal_Ici hx))).trans_lt hb

/-- Discrete-tail bridge: a positive-integer-valued random variable `Δ₀` satisfying
`ℙ(Δ₀ > k) = k^{-α} ℓ₀(k)` for `k ≥ 1` with Borel measurable slowly varying `ℓ₀` gives
`HasHeavyTail (P.map Δ₀) α (tailFactor (P.map Δ₀) α)` and `tailFactor (P.map Δ₀) α ~[atTop] ℓ₀`. -/
theorem HasHeavyTail.of_discrete_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ₀ : Ω → ℝ} (hΔ : Measurable Δ₀)
    (hint : ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ Δ₀ ω = (k : ℝ)) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {ℓ₀ : ℝ → ℝ} (hℓ₀ : Asymptotics.IsSlowlyVarying ℓ₀) (hmeas : Measurable ℓ₀)
    (htail : ∀ k : ℕ, 1 ≤ k → P.real {ω | (k : ℝ) < Δ₀ ω} = (k : ℝ) ^ (-α) * ℓ₀ k) :
    HasHeavyTail (P.map Δ₀) α (tailFactor (P.map Δ₀) α) ∧
      tailFactor (P.map Δ₀) α ~[atTop] ℓ₀ := by
  let μ : Measure ℝ := P.map Δ₀
  have hprob : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hΔ MeasurableSet.univ]; simp⟩
  have hIic0 : μ (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hΔ measurableSet_Iic, measure_eq_zero_iff_ae_notMem]
    exact hint.mono fun _ ⟨k, hk, hω⟩ ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic, hω, not_le]
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hceil2 : ∀ x : ℝ, 1 < x → 2 ≤ ⌈x⌉₊ := fun x hx ↦ by
    by_contra hlt
    have : (⌈x⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_not_lt (by omega : ¬ 1 < ⌈x⌉₊)
    linarith [Nat.le_ceil x]
  have heq_floor : ∀ x : ℝ, 1 < x →
      μ.real (Set.Ici x) = ((⌈x⌉₊ - 1 : ℕ) : ℝ) ^ (-α) * ℓ₀ (⌈x⌉₊ - 1 : ℕ) := fun x hx ↦ by
    have hc2 := hceil2 x hx
    rw [map_measureReal_apply hΔ measurableSet_Ici, ← htail (⌈x⌉₊ - 1) (by omega)]
    refine measureReal_congr (hint.mono fun ω ⟨m, _, hω⟩ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, hω]
    exact ⟨fun h ↦ by
        have h1 : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr h
        exact_mod_cast (by omega : ⌈x⌉₊ - 1 < m),
      fun h ↦ by
        have h1 : ⌈x⌉₊ - 1 < m := by exact_mod_cast h
        exact (Nat.le_ceil x).trans (by exact_mod_cast (by omega : ⌈x⌉₊ ≤ m))⟩
  have hlow_lim : Tendsto (fun x : ℝ ↦ 1 - 2 / x) atTop (𝓝 1) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))
  have hrat_lim : Tendsto (fun x : ℝ ↦ ((⌈x⌉₊ - 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
      (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦ by
        have hc2 := hceil2 x hx
        have hsub : x - 2 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [Nat.le_ceil x]
        rw [show (1 : ℝ) - 2 / x = (x - 2) / x by field_simp [(zero_lt_one.trans hx).ne']]
        exact div_le_div_of_nonneg_right hsub (zero_lt_one.trans hx).le)
      (eventually_gt_atTop (1 : ℝ) |>.mono fun x hx ↦ by
        have hc2 := hceil2 x hx
        refine (div_le_one (zero_lt_one.trans hx)).mpr ?_
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hx).le])
  have hunif := hℓ₀.tendstoUniformlyOn_div hmeas (a := (1 / 2 : ℝ)) (b := 2) (by norm_num)
  have hℓ_rat : Tendsto (fun x : ℝ ↦ ℓ₀ ((⌈x⌉₊ - 1 : ℕ) : ℝ) / ℓ₀ x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hrat_lim.eventually
      (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
    refine ⟨max 2 (max X₁ X₂), fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith [le_max_left (2 : ℝ) (max X₁ X₂)]
    have hstep := hX₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) _
      (hX₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
    rw [div_mul_cancel₀ _ hx0.ne'] at hstep
    exact dist_comm (1 : ℝ) _ ▸ hstep
  have hpow_rat : Tendsto (fun x : ℝ ↦ (((⌈x⌉₊ - 1 : ℕ) : ℝ) / x) ^ (-α)) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using hrat_lim.rpow_const (p := -α) (Or.inl one_ne_zero)
  have heqv : tailFactor μ α ~[atTop] ℓ₀ := by
    refine isEquivalent_of_tendsto_one (by
      simpa only [mul_one] using (hpow_rat.mul hℓ_rat).congr' (by
        filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ₀.eventually_ne_zero] with x hx hℓx
        have hx0 : 0 < x := zero_lt_one.trans hx; have hc2 := hceil2 x hx
        have hk0 : (0 : ℝ) < ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ⌈x⌉₊ - 1)
        change (((⌈x⌉₊ - 1 : ℕ) : ℝ) / x) ^ (-α) * (ℓ₀ (⌈x⌉₊ - 1 : ℕ) / ℓ₀ x) =
          (tailFactor μ α / ℓ₀) x
        dsimp only [Pi.div_apply]
        rw [tailFactor, ite_eq_left hx.le, heq_floor x hx, Real.div_rpow hk0.le hx0.le,
          Real.rpow_neg hx0.le]
        field_simp [(Real.rpow_pos_of_pos hx0 α).ne', (Real.rpow_pos_of_pos hk0 α).ne', hℓx]))
  refine ⟨⟨hprob, hIic0, hα0, hα1, hℓ₀.of_isEquivalent heqv, fun x hx ↦ ?_⟩, heqv⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [tailFactor, ite_eq_left hx, ← mul_assoc, ← Real.rpow_add hx0, neg_add_cancel,
    Real.rpow_zero, one_mul]

end CoreDefs

/-! ### 2. Karamata Log-Integral Asymptotics, Quantile Scaling, and Truncated Moments -/

section KaramataQuantile

private lemma hasHeavyTail_localIntegrableOn_div {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) :
    LocallyIntegrableOn (fun t ↦ tailFactor μ α t / t) (Set.Ici 1) volume := by
  have := h.isProbabilityMeasure
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K hKsub hK ↦ ?_
  obtain ⟨B, hB⟩ := hK.bddAbove; let a : ℝ := max B 1
  have hIcc : IntegrableOn (fun t ↦ tailFactor μ α t / t) (Set.Icc 1 a) volume := by
    refine (integrableOn_const (C := a ^ α) (hs := measure_Icc_lt_top.ne)).mono'
      ((measurable_tailFactor μ α).div measurable_id).aestronglyMeasurable
      (ae_restrict_mem measurableSet_Icc |>.mono fun t ht ↦ ?_)
    have hb := (h.karamata_bounds ht.1 ht.2).2; rw [h.eq_tailFactor_of_one_le ht.1] at hb
    have htf_pos : 0 < tailFactor μ α t :=
      h.eq_tailFactor_of_one_le ht.1 ▸ h.slowlyVarying_pos ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le ht.1), abs_of_pos htf_pos]
    exact (div_le_self htf_pos.le ht.1).trans hb.2
  exact hIcc.mono_set fun t ht ↦ ⟨hKsub ht, (hB ht).trans (le_max_left B 1)⟩

private lemma hasHeavyTail_logSlowVar_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {x : ℝ} (hx : 1 < x) : 0 < logSlowVar ℓ x := by
  rw [h.logSlowVar_eq_tailFactor hx.le]
  have hint : IntervalIntegrable (fun t ↦ tailFactor μ α t / t) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr
      ((hasHeavyTail_localIntegrableOn_div h).integrableOn_compact_subset
        Set.Icc_subset_Ici_self isCompact_Icc)
  obtain ⟨hm_pos, _⟩ := h.karamata_bounds le_rfl hx.le
  have hlog : μ.real (Set.Ici x) * Real.log x = ∫ t in (1 : ℝ)..x, μ.real (Set.Ici x) * t⁻¹ := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans hx),
      div_one]
  refine lt_of_lt_of_le (mul_pos hm_pos (Real.log_pos hx)) ?_
  rw [hlog, logSlowVar]
  refine intervalIntegral.integral_mono_on hx.le
    (((continuousOn_inv₀.mono fun _ (ht : _ ∈ Set.Icc 1 x) ↦
      (zero_lt_one.trans_le ht.1).ne').intervalIntegrable_of_Icc hx.le).const_mul _)
    hint fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc 1 x := ht
  have hb := (h.karamata_bounds ht'.1 ht'.2).2.1; rw [h.eq_tailFactor_of_one_le ht'.1] at hb
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (zero_lt_one.trans_le ht'.1).le)

private lemma hasHeavyTail_monotoneOn_logSlowVar {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : MonotoneOn (logSlowVar ℓ) (Set.Ici 1) := fun x hx y hy hxy ↦ by
  rw [h.logSlowVar_eq_tailFactor hx, h.logSlowVar_eq_tailFactor hy]
  have hloc := hasHeavyTail_localIntegrableOn_div h
  have h1x : IntervalIntegrable (fun t ↦ tailFactor μ α t / t) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (hloc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc)
  have hxy_int : IntervalIntegrable (fun t ↦ tailFactor μ α t / t) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hloc.integrableOn_compact_subset (fun _ (ht : _ ∈ Set.Icc x y) ↦ hx.trans ht.1)
        isCompact_Icc)
  dsimp only [logSlowVar]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1x hxy_int]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t ht ↦ by
    rw [← h.eq_tailFactor_of_one_le (hx.trans ht.1)]
    exact div_nonneg (h.slowlyVarying_pos (hx.trans ht.1)).le
      (zero_lt_one.trans_le (hx.trans ht.1)).le)

private lemma hasHeavyTail_integrableOn_div_of_not_tendsto_atTop
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (h : HasHeavyTail μ 1 ℓ)
    (hnot : ¬ Tendsto (logSlowVar (tailFactor μ 1)) atTop atTop) :
    IntegrableOn (fun t ↦ tailFactor μ 1 t / t) (Set.Ioi 1) volume := by
  have hloc := hasHeavyTail_localIntegrableOn_div h
  have hmono : MonotoneOn (logSlowVar (tailFactor μ 1)) (Set.Ici 1) := fun x hx y hy hxy ↦ by
    rw [← h.logSlowVar_eq_tailFactor hx, ← h.logSlowVar_eq_tailFactor hy]
    exact hasHeavyTail_monotoneOn_logSlowVar h hx hy hxy
  have hbdd : BddAbove (logSlowVar (tailFactor μ 1) '' Set.Ici 1) := by
    by_contra hnb; apply hnot; rw [tendsto_atTop_atTop]; intro B
    obtain ⟨_, ⟨x, hx, rfl⟩, hxB⟩ := not_bddAbove_iff.mp hnb B
    exact ⟨x, fun y hy ↦ hxB.le.trans (hmono hx (hx.trans hy) hy)⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun x : ℝ ↦ x)
    (sSup (logSlowVar (tailFactor μ 1) '' Set.Ici 1)) 1 (fun x ↦ ?_)
    (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop) ?_
  · by_cases hx : 1 ≤ x
    · exact (hloc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (not_lt.mpr (not_le.mp hx).le)]; exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpos_int : ∫ t in (1 : ℝ)..x, ‖tailFactor μ 1 t / t‖ = logSlowVar (tailFactor μ 1) x :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx] at ht
        rw [Real.norm_eq_abs, ← h.eq_tailFactor_of_one_le ht.1,
          abs_of_pos (div_pos (h.slowlyVarying_pos ht.1) (zero_lt_one.trans_le ht.1))]
    exact hpos_int ▸ le_csSup hbdd ⟨x, hx, rfl⟩

/-- When `α = 1` and `𝔼[Δ_0] = ∞` (`¬ Integrable id μ`), `ℓ*(x) → +∞` as `x → +∞`. -/
theorem HasHeavyTail.tendsto_logSlowVar_atTop_of_not_integrable
    {μ : Measure ℝ} {ℓ : ℝ → ℝ} (h : HasHeavyTail μ 1 ℓ) (hinf : ¬ Integrable id μ) :
    Tendsto (logSlowVar ℓ) atTop atTop := by
  have := h.isProbabilityMeasure
  have hnn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := by
    simpa [Filter.EventuallyLE, ae_iff, Set.Iio_def] using
      (measure_mono_null Set.Iio_subset_Iic_self h.measure_Iic_zero)
  have hnot1 : ¬ IntegrableOn (fun x : ℝ ↦ μ.real (Set.Ioi x)) (Set.Ioi 1) volume := by
    intro hint1
    have hint : IntegrableOn (fun x : ℝ ↦ μ.real (Set.Ioi x)) (Set.Ioi 0) volume := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact IntegrableOn.union ((integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
        (Antitone.measurable fun _ _ hxy ↦
          measureReal_mono (Set.Ioi_subset_Ioi hxy)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)) hint1
    have hlin : ∫⁻ x, ENNReal.ofReal (id x) ∂μ < ⊤ := by
      rw [lintegral_eq_lintegral_meas_lt μ hnn aemeasurable_id]
      have heq : ∫⁻ x in Set.Ioi (0 : ℝ), μ {a | x < id a} =
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (μ.real (Set.Ioi x)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      exact heq ▸ hint.lintegral_lt_top
    exact hinf ((lintegral_ofReal_ne_top_iff_integrable aemeasurable_id.aestronglyMeasurable
      hnn).mp hlin.ne)
  have hdiv_tf : Tendsto (logSlowVar (tailFactor μ 1)) atTop atTop := by
    by_contra hnot_top; apply hnot1
    refine (hasHeavyTail_integrableOn_div_of_not_tendsto_atTop h hnot_top).mono'
      (Antitone.measurable fun _ _ hxy ↦
        measureReal_mono (Set.Ioi_subset_Ioi hxy)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← h.eq_tailFactor_of_one_le ht.le,
      div_eq_mul_inv, ← Real.rpow_neg_one t, mul_comm]
    exact (measureReal_mono Set.Ioi_subset_Ici_self).trans_eq (h.measureReal_Ici ht.le)
  exact hdiv_tf.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦
    (h.logSlowVar_eq_tailFactor hx).symm)

private lemma hasHeavyTail_support_div_Ioi {μ : Measure ℝ} {ℓ : ℝ → ℝ} (h : HasHeavyTail μ 1 ℓ)
    {x : ℝ} (hx : 1 ≤ x) (hint : IntegrableOn (fun t ↦ tailFactor μ 1 t / t) (Set.Ioi 1) volume) :
    0 < ∫ t in Set.Ioi x, tailFactor μ 1 t / t := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hint.mono_set (Set.Ioi_subset_Ioi hx))).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    rw [← h.eq_tailFactor_of_one_le (hx.trans ht.le)]
    exact div_nonneg (h.slowlyVarying_pos (hx.trans ht.le)).le
      (zero_lt_one.trans_le (hx.trans ht.le)).le
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    have hsub : Set.Ioi x ⊆ Function.support (fun t ↦ tailFactor μ 1 t / t) := fun t ht ↦ by
      rw [Function.mem_support, ← h.eq_tailFactor_of_one_le (hx.trans ht.le)]
      exact (div_pos (h.slowlyVarying_pos (hx.trans ht.le))
        (zero_lt_one.trans_le (hx.trans ht.le))).ne'
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioi]; simp

/-- When `α = 1`, `ℓ(x) / ℓ*(x) → 0` as `x → +∞`. -/
theorem HasHeavyTail.tendsto_div_logSlowVar_zero {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ 1 ℓ) : Tendsto (fun x : ℝ ↦ ℓ x / logSlowVar ℓ x) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have hL := h.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  have hloc := hasHeavyTail_localIntegrableOn_div h
  refine (?_ : Tendsto (fun x ↦ tailFactor μ 1 x / logSlowVar (tailFactor μ 1) x)
      atTop (𝓝 0)).congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [h.eq_tailFactor_of_one_le hx, h.logSlowVar_eq_tailFactor hx])
  by_cases hdiv : Tendsto (logSlowVar (tailFactor μ 1)) atTop atTop
  · exact hL.tendsto_div_integral_div hmeas zero_lt_one hloc hdiv
  · have hint_tf := hasHeavyTail_integrableOn_div_of_not_tendsto_atTop h hdiv
    have htail := (hL.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying hmeas zero_lt_one
      hint_tf).1
    have hIoi_zero : Tendsto (fun x : ℝ ↦ ∫ t in Set.Ioi x, tailFactor μ 1 t / t) atTop (𝓝 0) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Set.Ioi 1))
        (F := fun x t ↦ (Set.Ioi x).indicator (fun t ↦ tailFactor μ 1 t / t) t)
        (f := fun _ ↦ 0) (fun t ↦ tailFactor μ 1 t / t)
        ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦
          ((hloc.aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self).indicator
            measurableSet_Ioi))
        ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦ ae_restrict_mem measurableSet_Ioi |>.mono
          fun t (ht : 1 < t) ↦ by
            rw [Set.indicator_apply]; split_ifs
            · exact le_of_eq (Real.norm_of_nonneg (div_nonneg
                ((h.eq_tailFactor_of_one_le ht.le) ▸ (h.slowlyVarying_pos ht.le).le)
                (zero_lt_one.trans ht).le))
            · rw [norm_zero]; exact div_nonneg
                ((h.eq_tailFactor_of_one_le ht.le) ▸ (h.slowlyVarying_pos ht.le).le)
                (zero_lt_one.trans ht).le)
        hint_tf
        (ae_restrict_mem measurableSet_Ioi |>.mono fun t _ ↦ tendsto_const_nhds.congr'
          ((eventually_gt_atTop t).mono fun _ hx ↦
            (Set.indicator_of_notMem (not_lt.mpr hx.le) _).symm))
      rw [integral_zero] at hdom
      refine hdom.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      change ∫ t in Set.Ioi 1, (Set.Ioi x).indicator (fun t ↦ tailFactor μ 1 t / t) t =
        ∫ t in Set.Ioi x, tailFactor μ 1 t / t
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hx)]
    have hL_zero : Tendsto (tailFactor μ 1) atTop (𝓝 0) := by
      simpa [mul_zero] using (htail.mul hIoi_zero).congr'
        ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
          div_mul_cancel₀ _ (hasHeavyTail_support_div_Ioi h hx hint_tf).ne')
    refine squeeze_zero_norm' ?_ (by simpa [zero_div] using hL_zero.div_const (logSlowVar ℓ 2))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h1x := one_le_two.trans hx
    have hpos2 := hasHeavyTail_logSlowVar_pos h one_lt_two
    have h2x := (h.logSlowVar_eq_tailFactor h1x) ▸
      hasHeavyTail_monotoneOn_logSlowVar h one_le_two h1x hx
    have htf_pos := (h.eq_tailFactor_of_one_le h1x) ▸ (h.slowlyVarying_pos h1x).le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg htf_pos (hpos2.trans_le h2x).le)]
    exact div_le_div_of_nonneg_left htf_pos hpos2 h2x

/-- When `α = 1`, `ℓ*` is slowly varying at `+∞`. -/
theorem HasHeavyTail.isSlowlyVarying_logSlowVar {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ 1 ℓ) : Asymptotics.IsSlowlyVarying (logSlowVar ℓ) := by
  have := h.isProbabilityMeasure
  have hL := h.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  have hloc := hasHeavyTail_localIntegrableOn_div h
  refine (?_ : Asymptotics.IsSlowlyVarying (logSlowVar (tailFactor μ 1))).congr
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ (h.logSlowVar_eq_tailFactor hx).symm)
  by_cases hdiv : Tendsto (logSlowVar (tailFactor μ 1)) atTop atTop
  · exact hL.isSlowlyVarying_integral_div hmeas zero_lt_one hloc hdiv
  · have hint_tf := hasHeavyTail_integrableOn_div_of_not_tendsto_atTop h hdiv
    have hC_pos := hasHeavyTail_support_div_Ioi h le_rfl hint_tf
    refine Asymptotics.IsSlowlyVarying.of_tendsto_nhds hC_pos ?_
    refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioi 1))
      (F := fun x t ↦ (Set.Ioc 1 x).indicator (fun t ↦ tailFactor μ 1 t / t) t)
      (f := fun t ↦ tailFactor μ 1 t / t) (fun t ↦ tailFactor μ 1 t / t)
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦
        ((hloc.aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self).indicator
          measurableSet_Ioc))
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ _ ↦ ae_restrict_mem measurableSet_Ioi |>.mono
        fun t (ht : 1 < t) ↦ by
          rw [Set.indicator_apply]; split_ifs
          · exact le_of_eq (Real.norm_of_nonneg (div_nonneg
              ((h.eq_tailFactor_of_one_le ht.le) ▸ (h.slowlyVarying_pos ht.le).le)
              (zero_lt_one.trans ht).le))
          · rw [norm_zero]; exact div_nonneg
              ((h.eq_tailFactor_of_one_le ht.le) ▸ (h.slowlyVarying_pos ht.le).le)
              (zero_lt_one.trans ht).le)
      hint_tf
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t (ht : 1 < t) ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop t).mono fun x hx ↦
          (Set.indicator_of_mem (show t ∈ Set.Ioc 1 x from ⟨ht, hx⟩) _).symm))).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        change ∫ t in Set.Ioi 1, (Set.Ioc 1 x).indicator (fun t ↦ tailFactor μ 1 t / t) t =
          logSlowVar (tailFactor μ 1) x
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
          ← intervalIntegral.integral_of_le hx]; rfl)

private lemma measureReal_Ioi_eq_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Set.Ioi x) = 1 - ProbabilityTheory.cdf μ x := by
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, ProbabilityTheory.cdf_eq_real]
  simp [measureReal_def]

/-- Quantile positivity for `n ≥ 2`. -/
theorem HasHeavyTail.renewalQuantile_pos {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {n : ℕ} (hn : 2 ≤ n) : 0 < renewalQuantile μ n := by
  have := h.isProbabilityMeasure; have hcdf := ProbabilityTheory.isCdf_cdf μ
  have h0 : ProbabilityTheory.cdf μ 0 = 0 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, h.measure_Iic_zero, ENNReal.toReal_zero]
  have hq : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hn)
  have hge := hcdf.le_apply_genInvCdf (u := 1 - (n : ℝ)⁻¹)
    (sub_lt_self 1 (inv_pos.mpr (by positivity)))
  by_contra hle; push Not at hle
  have := (hcdf.monotone hle).trans_eq h0
  change 1 - (n : ℝ)⁻¹ ≤ ProbabilityTheory.cdf μ (renewalQuantile μ n) at hge; linarith

theorem HasHeavyTail.monotoneOn_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : MonotoneOn (renewalQuantile μ) (Set.Ici 1) := by
  have := h.isProbabilityMeasure; have hcdf := ProbabilityTheory.isCdf_cdf μ
  intro m hm n hn hmn
  have hm1 : 1 ≤ m := Set.mem_Ici.mp hm
  rcases eq_or_lt_of_le hm1 with rfl | hm_ge
  · have hq0 : 1 - ((1 : ℕ) : ℝ)⁻¹ ≤ 0 := by simp
    rw [renewalQuantile, hcdf.genInvCdf_of_nonpos hq0]
    rcases eq_or_lt_of_le (hm1.trans hmn) with h1 | hn2
    · rw [← h1]; simp [renewalQuantile]
    · exact (h.renewalQuantile_pos hn2).le
  · have hm_pos : 0 < 1 - (m : ℝ)⁻¹ := by
      have : (m : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hm_ge); linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact hcdf.genInvCdf_mono hm_pos
      (sub_le_sub_left (inv_anti₀ (by positivity : (0 : ℝ) < m) (by exact_mod_cast hmn)) 1)
      (sub_lt_self 1 (inv_pos.mpr hn_pos))

theorem HasHeavyTail.measureReal_Ioi_renewalQuantile_le {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {n : ℕ} (hn : 1 ≤ n) :
    μ.real (Set.Ioi (renewalQuantile μ n)) ≤ (n : ℝ)⁻¹ := by
  have := h.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hge := (ProbabilityTheory.isCdf_cdf μ).le_apply_genInvCdf (u := 1 - (n : ℝ)⁻¹)
    (sub_lt_self 1 (inv_pos.mpr hn_pos))
  rw [measureReal_Ioi_eq_one_sub_cdf]
  change 1 - (n : ℝ)⁻¹ ≤ ProbabilityTheory.cdf μ (renewalQuantile μ n) at hge; linarith

theorem HasHeavyTail.le_measureReal_Ici_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)⁻¹ ≤ μ.real (Set.Ici (renewalQuantile μ n)) := by
  have := h.isProbabilityMeasure; have hcdf := ProbabilityTheory.isCdf_cdf μ
  let b := renewalQuantile μ n
  have hq0 : 0 < 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hn); linarith
  have hq1 : 1 - (n : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (by positivity))
  have hanti : Antitone (fun m : ℕ ↦ Set.Ioi (b - ((m + 1 : ℕ) : ℝ)⁻¹)) := fun m k hmk ↦
    Set.Ioi_subset_Ioi (by
      have : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)
      linarith)
  have hlim_sub : Tendsto (fun m : ℕ ↦ b - ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 b) := by
    simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
        Tendsto ((↑) : ℕ → ℝ) atTop atTop)).comp (tendsto_add_atTop_nat 1))
  have hinter : (⋂ m : ℕ, Set.Ioi (b - ((m + 1 : ℕ) : ℝ)⁻¹)) = Set.Ici b := by
    ext x; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici]
    exact ⟨fun hx ↦ le_of_tendsto_of_tendsto hlim_sub tendsto_const_nhds
        (Eventually.of_forall fun m ↦ (hx m).le),
      fun hx m ↦ lt_of_lt_of_le (sub_lt_self b (inv_pos.mpr (by positivity))) hx⟩
  have hlim := tendsto_measure_iInter_atTop
    (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at hlim
  exact ge_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim)
    (Eventually.of_forall fun m ↦ by
      have hcdf_lt := (hcdf.lt_genInvCdf_iff hq0 hq1).mp
        (sub_lt_self b (inv_pos.mpr (by positivity : (0 : ℝ) < (m + 1 : ℕ))))
      dsimp only [Function.comp_apply]
      rw [← measureReal_def, measureReal_Ioi_eq_one_sub_cdf]; linarith)

/-- Threshold `n₀ ≥ 2` above which `1 < b_n` and `0 < ℓ*(b_n)`. -/
theorem HasHeavyTail.exists_one_lt_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      1 < renewalQuantile μ n ∧ 0 < ℓ (renewalQuantile μ n) ∧
        0 < logSlowVar ℓ (renewalQuantile μ n) := by
  have hp := h.measureReal_Ioi_pos 1; obtain ⟨N, hN⟩ := exists_nat_gt (μ.real (Set.Ioi 1))⁻¹
  refine ⟨max 2 N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two ((le_max_left 2 N).trans hn)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 N).trans hn
  have hinv_lt : (n : ℝ)⁻¹ < μ.real (Set.Ioi 1) :=
    (inv_lt_comm₀ hn_pos hp).mpr (hN.trans_le hNn)
  have h1b : 1 < renewalQuantile μ n := by
    by_contra hle; push Not at hle; have := h.isProbabilityMeasure
    have hmono : μ.real (Set.Ioi 1) ≤ μ.real (Set.Ioi (renewalQuantile μ n)) :=
      measureReal_mono (Set.Ioi_subset_Ioi hle)
    linarith [h.measureReal_Ioi_renewalQuantile_le (by omega : 1 ≤ n)]
  exact ⟨h1b, h.slowlyVarying_pos h1b.le, hasHeavyTail_logSlowVar_pos h h1b⟩

/-- `b_n → +∞` as `n → ∞`. -/
theorem HasHeavyTail.tendsto_renewalQuantile_atTop {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : Tendsto (renewalQuantile μ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  have hp := h.measureReal_Ioi_pos B; obtain ⟨N, hN⟩ := exists_nat_gt (μ.real (Set.Ioi B))⁻¹
  refine ⟨max 2 N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast Nat.lt_of_lt_of_le zero_lt_two ((le_max_left 2 N).trans hn)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 N).trans hn
  have hinv_lt : (n : ℝ)⁻¹ < μ.real (Set.Ioi B) :=
    (inv_lt_comm₀ hn_pos hp).mpr (hN.trans_le hNn)
  by_contra hlt; push Not at hlt; have := h.isProbabilityMeasure
  have hmono : μ.real (Set.Ioi B) ≤ μ.real (Set.Ioi (renewalQuantile μ n)) :=
    measureReal_mono (Set.Ioi_subset_Ioi hlt.le)
  linarith [h.measureReal_Ioi_renewalQuantile_le (by omega : 1 ≤ n)]

/-- Asymptotic quantile equation: `n * b_n^{-α} * ℓ(b_n) → 1` as `n → ∞`. -/
theorem HasHeavyTail.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (h : HasHeavyTail μ α ℓ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n))
      atTop (𝓝 1) := by
  have := h.isProbabilityMeasure
  obtain ⟨n₀, hn₀2, hn₀⟩ := h.exists_one_lt_renewalQuantile
  have hratio : Tendsto (fun x : ℝ ↦ μ.real (Set.Ici x) / μ.real (Set.Ioi x)) atTop (𝓝 1) := by
    have h1 : (fun x : ℝ ↦ μ.real (Set.Ici x)) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * ℓ x) :=
      isEquivalent_of_tendsto_one (tendsto_const_nhds.congr'
        ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
          dsimp only [Pi.div_apply]; rw [h.measureReal_Ici hx]
          exact (div_self (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
            (h.slowlyVarying_pos hx)).ne').symm))
    exact (isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun x ↦ (h.measureReal_Ioi_pos x).ne')).mp
      (h1.trans h.isEquivalent_measureReal_Ioi.symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hratio.comp h.tendsto_renewalQuantile_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    have h1b := (hn₀ n hn).1
    have hle := h.le_measureReal_Ici_renewalQuantile (hn₀2.trans hn)
    rw [h.measureReal_Ici h1b.le] at hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
    rw [mul_inv_cancel₀ hn_pos.ne'] at hmul
    rwa [mul_assoc]
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    have h1b := (hn₀ n hn).1
    have hle := h.measureReal_Ioi_renewalQuantile_le (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp only [Function.comp_apply]; rw [mul_assoc]
    have hnn : 0 ≤ renewalQuantile μ n ^ (-α) * ℓ (renewalQuantile μ n) :=
      mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans h1b).le _) (h.slowlyVarying_pos h1b.le).le
    have hmul := mul_le_mul_of_nonneg_right
      ((le_inv_comm₀ hn_pos (h.measureReal_Ioi_pos _)).mpr hle) hnn
    rw [← div_eq_inv_mul] at hmul
    conv_rhs at hmul => rw [← h.measureReal_Ici h1b.le]
    exact hmul

/-- Real-argument asymptotic inverse matching `renewalQuantile μ n` for `n ≥ 2`. -/
def realTailInv (μ : Measure ℝ) (y : ℝ) : ℝ :=
  Asymptotics.generalizedInverse (fun x : ℝ ↦ (μ.real (Set.Ioi x))⁻¹) y

theorem HasHeavyTail.realTailInv_eq_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {n : ℕ} (hn : 2 ≤ n) :
    realTailInv μ (n : ℝ) = renewalQuantile μ n := by
  have := h.isProbabilityMeasure; have hcdf := ProbabilityTheory.isCdf_cdf μ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hset : {x : ℝ | 0 < x ∧ (n : ℝ) ≤ (μ.real (Set.Ioi x))⁻¹} =
      {x : ℝ | 1 - (n : ℝ)⁻¹ ≤ ProbabilityTheory.cdf μ x} := by
    ext x; simp only [Set.mem_ofPred_eq]
    rw [measureReal_Ioi_eq_one_sub_cdf (μ := μ) x]
    have hpos : 0 < 1 - ProbabilityTheory.cdf μ x := by
      rw [← measureReal_Ioi_eq_one_sub_cdf (μ := μ) x]; exact h.measureReal_Ioi_pos x
    refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have := (le_inv_comm₀ hn_pos hpos).mp hx; linarith
    · have hx0 : 0 < x := by
        by_contra hle; push Not at hle
        have hcdf0 : ProbabilityTheory.cdf μ 0 = 0 := by
          rw [ProbabilityTheory.cdf_eq_real, measureReal_def, h.measure_Iic_zero,
            ENNReal.toReal_zero]
        have := (hcdf.monotone hle).trans_eq hcdf0
        have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hn)
        linarith
      exact ⟨hx0, (le_inv_comm₀ hn_pos hpos).mpr (by linarith)⟩
  dsimp only [realTailInv, renewalQuantile]
  rw [Asymptotics.generalizedInverse_def, ProbabilityTheory.genInvCdf_apply, hset]

theorem HasHeavyTail.isRegularlyVarying_realTailInv {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) : Asymptotics.IsRegularlyVarying (realTailInv μ) (1 / α) := by
  have := h.isProbabilityMeasure
  let U : ℝ → ℝ := fun x ↦ (μ.real (Set.Ioi x))⁻¹
  have hU_rv : Asymptotics.IsRegularlyVarying U α := by
    have hrhs : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ x ^ (-α) * ℓ x) (-α) := by
      simpa only [add_zero] using
        (Asymptotics.isRegularlyVarying_rpow (-α)).mul h.isSlowlyVarying.isRegularlyVarying
    simpa only [neg_neg, U] using (hrhs.of_isEquivalent h.isEquivalent_measureReal_Ioi).inv
  have hU_meas : Measurable U :=
    (Antitone.measurable fun _ _ hxy ↦ measureReal_mono (Set.Ioi_subset_Ioi hxy)).inv
  have hU_mono : MonotoneOn U (Set.Ioi 0) := fun _ _ _ _ hxy ↦
    inv_anti₀ (h.measureReal_Ioi_pos _) (measureReal_mono (Set.Ioi_subset_Ioi hxy))
  exact hU_rv.isRegularlyVarying_of_comp_isEquivalent_id hU_meas h.alpha_pos
    (hU_rv.isAsymptoticInverseAtTop_generalizedInverse h.alpha_pos hU_mono)

private lemma exists_potter_ratio_of_isRegularlyVarying {g : ℝ → ℝ} {ρ : ℝ}
    (hg_rv : Asymptotics.IsRegularlyVarying g ρ) (hg_meas : Measurable g) (hρ : 0 < ρ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hg_pos : ∀ k ≥ k₀, 0 < g k)
    (hg_mono : ∀ ⦃k n : ℕ⦄, k₀ ≤ k → k ≤ n → g k ≤ g n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ k n : ℕ, k₀ ≤ k → k ≤ n → g n / g k ≤ C * ((n : ℝ) / k) ^ (ρ + δ) := by
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ := hg_rv.hasPotterBound hg_meas δ hδ
  let K : ℕ := max k₀ ⌈T⌉₊; have hK : k₀ ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < k₀) hK
  have hTK : T ≤ (K : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast le_max_right k₀ ⌈T⌉₊)
  let C₁ : ℝ := g K / g k₀; have hC₁ : 0 < C₁ := div_pos (hg_pos K hK) (hg_pos k₀ le_rfl)
  have hA1 : 1 ≤ A := by
    have hp := hpot T le_rfl T le_rfl
    simpa [div_self hT.ne', div_self (hpos T le_rfl).ne'] using hp
  refine ⟨max (A * C₁) A, lt_max_of_lt_right hA, fun k n hk hkn ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hge1 : 1 ≤ (n : ℝ) / k := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
  have hmax := Asymptotics.max_rpow_eq_of_one_le hge1 hδ
  have hρδ : 0 ≤ ρ + δ := add_nonneg hρ.le hδ.le
  rcases le_or_gt K k with hKk | hkK
  · have hstep := hpot (k : ℝ) (hTK.trans (by exact_mod_cast hKk))
      (n : ℝ) (hTK.trans (by exact_mod_cast hKk.trans hkn))
    rw [hmax, mul_assoc A, ← Real.rpow_add (div_pos hn_pos hk_pos)] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _))
  · rcases le_or_gt K n with hKn | hnK
    · have hstep := hpot (K : ℝ) hTK (n : ℝ) (hTK.trans (by exact_mod_cast hKn))
      have h1 : 1 ≤ (n : ℝ) / K := (one_le_div hK_pos).mpr (by exact_mod_cast hKn)
      rw [Asymptotics.max_rpow_eq_of_one_le h1 hδ, mul_assoc A,
        ← Real.rpow_add (div_pos hn_pos hK_pos)] at hstep
      have hb_ratio : g n / g k ≤ (g n / g K) * C₁ := by
        rw [div_mul_div_cancel₀ (hg_pos K hK).ne']
        exact div_le_div_of_nonneg_left (hg_pos n (hk.trans hkn)).le
          (hg_pos k₀ le_rfl) (hg_mono le_rfl hk)
      have hpow_mono : ((n : ℝ) / K) ^ (ρ + δ) ≤ ((n : ℝ) / k) ^ (ρ + δ) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hn_pos.le hk_pos (by exact_mod_cast hkK.le)) hρδ
      calc g n / g k ≤ (g n / g K) * C₁ := hb_ratio
        _ ≤ (A * ((n : ℝ) / K) ^ (ρ + δ)) * C₁ := mul_le_mul_of_nonneg_right hstep hC₁.le
        _ ≤ max (A * C₁) A * ((n : ℝ) / k) ^ (ρ + δ) := by
          rw [mul_right_comm]
          exact mul_le_mul (le_max_left _ _) hpow_mono
            (Real.rpow_nonneg (div_pos hn_pos hK_pos).le _) (by positivity)
    · have hle_C1 : g n / g k ≤ C₁ :=
        div_le_div₀ (hg_pos K hK).le (hg_mono (hk.trans hkn) hnK.le)
          (hg_pos k₀ le_rfl) (hg_mono le_rfl hk)
      exact (hle_C1.trans (by simpa using mul_le_mul_of_nonneg_right hA1 hC₁.le)).trans
        ((le_max_left _ A).trans (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hge1 hρδ)))

/-- Potter ratio bound for `b_n`: for every `δ > 0`, there is `C > 0` such that
`b_n / b_k ≤ C * (n / k)^{1/α + δ}` for all `2 ≤ k ≤ n`. -/
theorem HasHeavyTail.exists_potter_bound_renewalQuantile {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      renewalQuantile μ n / renewalQuantile μ k ≤ C * ((n : ℝ) / k) ^ (1 / α + δ) := by
  have := h.isProbabilityMeasure
  let g : ℝ → ℝ := fun y ↦ if 2 ≤ y then realTailInv μ y else 1
  have hmono : MonotoneOn (realTailInv μ) (Set.Ici 2) := fun _ _ z _ hyz ↦ by
    have hne : {x : ℝ | 0 < x ∧ z ≤ (μ.real (Set.Ioi x))⁻¹}.Nonempty := by
      obtain ⟨n, hn⟩ := exists_nat_ge z
      refine ⟨renewalQuantile μ (max 2 n), h.renewalQuantile_pos (le_max_left _ _), ?_⟩
      have hn' : z ≤ ((max 2 n : ℕ) : ℝ) := hn.trans (Nat.cast_le.mpr (le_max_right 2 n))
      exact hn'.trans ((le_inv_comm₀ (by positivity : (0 : ℝ) < (max 2 n : ℕ))
        (h.measureReal_Ioi_pos _)).mpr (h.measureReal_Ioi_renewalQuantile_le (by omega)))
    exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ hne fun x hx ↦ ⟨hx.1, hyz.trans hx.2⟩
  have hg_meas : Measurable g := by
    have hm : Monotone (fun y : ℝ ↦ if 2 ≤ y then realTailInv μ y else 0) := fun y z hyz ↦ by
      dsimp only; split_ifs with hy hz hz
      · exact hmono hy hz hyz
      · exact absurd (hy.trans hyz) hz
      · have hpos := h.renewalQuantile_pos le_rfl
        rw [← h.realTailInv_eq_renewalQuantile le_rfl] at hpos
        exact hpos.le.trans (hmono le_rfl hz hz)
      · rfl
    have heq : g = fun y ↦ if 2 ≤ y then (if 2 ≤ y then realTailInv μ y else 0) else 1 := by
      ext y; dsimp only [g]; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite (measurableSet_Ici : MeasurableSet (Set.Ici (2 : ℝ))) hm.measurable
      measurable_const
  obtain ⟨C, hC, hbd⟩ := exists_potter_ratio_of_isRegularlyVarying
    (h.isRegularlyVarying_realTailInv.congr ((eventually_ge_atTop (2 : ℝ)).mono fun y hy ↦ by
      simp [g, hy])) hg_meas (one_div_pos.mpr h.alpha_pos) (k₀ := 2) (by norm_num)
    (fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [g, ite_eq_left hk2, h.realTailInv_eq_renewalQuantile hk]
      exact h.renewalQuantile_pos hk)
    (fun k n hk hkn ↦ by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
      simp only [g, ite_eq_left hk2, ite_eq_left hn2,
        h.realTailInv_eq_renewalQuantile hk, h.realTailInv_eq_renewalQuantile (hk.trans hkn)]
      exact h.monotoneOn_renewalQuantile (by exact_mod_cast (by omega : 1 ≤ k))
        (by exact_mod_cast (by omega : 1 ≤ n)) hkn) hδ
  refine ⟨C, hC, fun k n hk hkn ↦ ?_⟩
  have h1 := hbd k n hk hkn
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  simp only [g, ite_eq_left hk2, ite_eq_left hn2,
    h.realTailInv_eq_renewalQuantile hk, h.realTailInv_eq_renewalQuantile (hk.trans hkn)] at h1
  exact h1

/-- Decay `b_n^r / n → 0` for `0 < r < α`. -/
theorem HasHeavyTail.tendsto_renewalQuantile_rpow_div_nat_zero {μ : Measure ℝ} {α : ℝ}
    {ℓ : ℝ → ℝ} (h : HasHeavyTail μ α ℓ) {r : ℝ} (hr0 : 0 < r) (hrα : r < α) :
    Tendsto (fun n : ℕ ↦ renewalQuantile μ n ^ r / (n : ℝ)) atTop (𝓝 0) := by
  let δ : ℝ := (α - r) / (2 * α * r)
  have hδ : 0 < δ := by positivity [sub_pos.mpr hrα, h.alpha_pos]
  obtain ⟨C, _, hbd⟩ := h.exists_potter_bound_renewalQuantile hδ
  have hprod : r * (1 / α + δ) = (r + α) / (2 * α) := by
    have h2ar : 2 * α * r ≠ 0 := by positivity [h.alpha_pos]
    dsimp only [δ]; field_simp [h.alpha_pos.ne', hr0.ne', h2ar]; ring
  have hpow : r * (1 / α + δ) - 1 < 0 := by
    rw [hprod, sub_lt_zero, div_lt_one (by positivity [h.alpha_pos])]; linarith
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r * (1 / α + δ) - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hpow)).comp tendsto_natCast_atTop_atTop).congr
      (fun n ↦ by simp only [Function.comp_apply, neg_neg])
  have hdom : Tendsto (fun n : ℕ ↦ (C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) ^ r *
      (n : ℝ) ^ (r * (1 / α + δ) - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul ((C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) ^ r)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hb2 := h.renewalQuantile_pos le_rfl; have hbn := h.renewalQuantile_pos hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hle : renewalQuantile μ n ≤
      (C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) * (n : ℝ) ^ (1 / α + δ) := by
    have h1 := (div_le_iff₀ hb2).mp (hbd 2 n le_rfl hn)
    rw [Real.div_rpow hn_pos.le (by norm_num)] at h1
    linarith [show C * ((n : ℝ) ^ (1 / α + δ) / (2 : ℝ) ^ (1 / α + δ)) * renewalQuantile μ 2 =
      (C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) * (n : ℝ) ^ (1 / α + δ) by ring]
  have hrpow := Real.rpow_le_rpow hbn.le hle hr0.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le] at hrpow
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hbn.le _) hn_pos.le),
    div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ)]
  calc renewalQuantile μ n ^ r * (n : ℝ) ^ (-1 : ℝ)
      ≤ ((C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) ^ r *
          (n : ℝ) ^ ((1 / α + δ) * r)) * (n : ℝ) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hn_pos.le _)
    _ = (C * renewalQuantile μ 2 / (2 : ℝ) ^ (1 / α + δ)) ^ r *
          (n : ℝ) ^ (r * (1 / α + δ) - 1) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos, mul_comm (1 / α + δ) r, sub_eq_add_neg]


/-- Lower Potter-type bound on `[1, b_n^r]` for the slowly varying tail factor. -/
theorem HasHeavyTail.exists_potter_lower_tailFactor {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ C > 0, ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ x ∈ Set.Icc (1 : ℝ) (renewalQuantile μ n ^ r),
      C * x ^ (-(δ / r)) ≤
        ℓ (renewalQuantile μ n * x ^ (-(1 / r))) / ℓ (renewalQuantile μ n) := by
  have := h.isProbabilityMeasure
  have hL := h.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ α
  obtain ⟨T₀, hT₀_pos, hpos_L, hpot_L⟩ :=
    hL.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) hδ
  have hT₀1 : 1 ≤ max 1 T₀ := le_max_left _ _
  let T₁ : ℝ := max 1 T₀
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₀1
  have hL_dec : Tendsto (fun y : ℝ ↦ tailFactor μ α y / y ^ δ) atTop (𝓝 0) :=
    (hL.tendsto_rpow_neg_mul_nhds_zero hmeas hδ).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
        dsimp only; rw [Real.rpow_neg hy.le, mul_comm, ← div_eq_mul_inv])
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hL_dec.eventually (gt_mem_nhds zero_lt_one))
  let M : ℝ := max T₁ T₂
  obtain ⟨n₁, hn₁2, hn₁⟩ := h.exists_one_lt_renewalQuantile
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.tendsto_renewalQuantile_atTop.eventually
    (eventually_ge_atTop M))
  let n₀ : ℕ := max n₁ N
  have hlow_T₁ : 0 < μ.real (Set.Ici T₁) := by
    have := h.measureReal_Ioi_pos T₁
    exact this.trans_le (measureReal_mono Set.Ioi_subset_Ici_self)
  have hC₂_pos : 0 < μ.real (Set.Ici T₁) / T₁ ^ δ :=
    div_pos hlow_T₁ (Real.rpow_pos_of_pos hT₁_pos δ)
  refine ⟨min (2⁻¹ : ℝ) (μ.real (Set.Ici T₁) / T₁ ^ δ), lt_min (by positivity) hC₂_pos, n₀,
    hn₁2.trans (le_max_left _ _), fun n hn x hx ↦ ?_⟩
  have hbn1 : 1 < renewalQuantile μ n := (hn₁ n ((le_max_left _ _).trans hn)).1
  have hbn_M : M ≤ renewalQuantile μ n := hN n ((le_max_right _ _).trans hn)
  have hbn_T₀ : T₀ ≤ renewalQuantile μ n :=
    (le_max_right 1 T₀).trans ((le_max_left T₁ T₂).trans hbn_M)
  have hbn_T₂ : T₂ ≤ renewalQuantile μ n := (le_max_right T₁ T₂).trans hbn_M
  have hx1 : 1 ≤ x := hx.1
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  let y : ℝ := renewalQuantile μ n * x ^ (-(1 / r))
  have hy1 : 1 ≤ y := by
    have hpow_le : x ^ (1 / r) ≤ renewalQuantile μ n := by
      calc x ^ (1 / r) ≤ (renewalQuantile μ n ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow hx_pos.le hx.2 (one_div_nonneg.mpr hr.le)
        _ = renewalQuantile μ n := by
            rw [← Real.rpow_mul (zero_lt_one.trans hbn1).le, mul_one_div_cancel hr.ne',
              Real.rpow_one]
    have hpow_pos : 0 < x ^ (1 / r) := Real.rpow_pos_of_pos hx_pos _
    dsimp only [y]; rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
    exact (one_le_div hpow_pos).mpr hpow_le
  have hyn : y ≤ renewalQuantile μ n := by
    have hx_ge1 : 1 ≤ x ^ (1 / r) := Real.one_le_rpow hx1 (one_div_nonneg.mpr hr.le)
    dsimp only [y]; rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
    exact div_le_self (zero_lt_one.trans hbn1).le hx_ge1
  have hℓy_pos : 0 < ℓ y := h.slowlyVarying_pos hy1
  have hℓb_pos : 0 < ℓ (renewalQuantile μ n) := h.slowlyVarying_pos hbn1.le
  change _ ≤ ℓ y / ℓ (renewalQuantile μ n)
  rw [h.eq_tailFactor_of_one_le hy1, h.eq_tailFactor_of_one_le hbn1.le]
  rcases le_or_gt T₀ y with hT₀y | hyT₀
  · have hpot := hpot_L y hT₀y (renewalQuantile μ n) hbn_T₀
    have hge1 : 1 ≤ renewalQuantile μ n / y :=
      (one_le_div (zero_lt_one.trans_le hy1)).mpr hyn
    rw [Asymptotics.max_rpow_eq_of_one_le hge1 hδ] at hpot
    have hratio : renewalQuantile μ n / y = x ^ (1 / r) := by
      dsimp only [y]; rw [Real.rpow_neg hx_pos.le]
      field_simp [(zero_lt_one.trans hbn1).ne', (Real.rpow_pos_of_pos hx_pos (1 / r)).ne']
    rw [hratio, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div] at hpot
    have hL_y_pos : 0 < tailFactor μ α y := h.eq_tailFactor_of_one_le hy1 ▸ hℓy_pos
    have hL_b_pos : 0 < tailFactor μ α (renewalQuantile μ n) :=
      h.eq_tailFactor_of_one_le hbn1.le ▸ hℓb_pos
    have hdiv := (div_le_iff₀ hL_y_pos).mp hpot
    have hinv :
        (2 : ℝ)⁻¹ * x ^ (-(δ / r)) ≤ tailFactor μ α y / tailFactor μ α (renewalQuantile μ n) := by
      rw [Real.rpow_neg hx_pos.le, le_div_iff₀ hL_b_pos]
      have hmul := mul_le_mul_of_nonneg_left hdiv
        (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ * (x ^ (δ / r))⁻¹)
      calc (2 : ℝ)⁻¹ * (x ^ (δ / r))⁻¹ * tailFactor μ α (renewalQuantile μ n)
          ≤ (2 : ℝ)⁻¹ * (x ^ (δ / r))⁻¹ * (2 * x ^ (δ / r) * tailFactor μ α y) := hmul
        _ = tailFactor μ α y := by
            field_simp [(Real.rpow_pos_of_pos hx_pos (δ / r)).ne']
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx_pos.le _)).trans hinv
  · have hLy_ge : μ.real (Set.Ici T₁) ≤ tailFactor μ α y := by
      have h1 := (h.karamata_bounds hy1 (hyT₀.le.trans (le_max_right 1 T₀))).2.1
      rw [h.eq_tailFactor_of_one_le hy1] at h1
      exact h1
    have hLb_lt : tailFactor μ α (renewalQuantile μ n) < (renewalQuantile μ n) ^ δ := by
      have h1 := hT₂ (renewalQuantile μ n) hbn_T₂
      exact (div_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans hbn1) δ)).mp h1
    have hbn_le : renewalQuantile μ n ≤ T₁ * x ^ (1 / r) := by
      have hy_lt : renewalQuantile μ n * x ^ (-(1 / r)) < T₁ := hyT₀.trans_le (le_max_right 1 T₀)
      rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv] at hy_lt
      exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos _)).mp hy_lt).le
    have hbnδ : (renewalQuantile μ n) ^ δ ≤ T₁ ^ δ * x ^ (δ / r) := by
      calc (renewalQuantile μ n) ^ δ ≤ (T₁ * x ^ (1 / r)) ^ δ :=
            Real.rpow_le_rpow (zero_lt_one.trans hbn1).le hbn_le hδ.le
        _ = T₁ ^ δ * x ^ (δ / r) := by
            rw [Real.mul_rpow hT₁_pos.le (Real.rpow_nonneg hx_pos.le _),
              ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
    have hL_b_pos : 0 < tailFactor μ α (renewalQuantile μ n) :=
      h.eq_tailFactor_of_one_le hbn1.le ▸ hℓb_pos
    have hdiv : μ.real (Set.Ici T₁) / T₁ ^ δ * x ^ (-(δ / r)) ≤
        tailFactor μ α y / tailFactor μ α (renewalQuantile μ n) := by
      rw [Real.rpow_neg hx_pos.le]
      calc μ.real (Set.Ici T₁) / T₁ ^ δ * (x ^ (δ / r))⁻¹
          = μ.real (Set.Ici T₁) / (T₁ ^ δ * x ^ (δ / r)) := by ring
        _ ≤ tailFactor μ α y / (renewalQuantile μ n) ^ δ :=
            div_le_div₀ (hlow_T₁.le.trans hLy_ge) hLy_ge
              (Real.rpow_pos_of_pos (zero_lt_one.trans hbn1) δ) hbnδ
        _ ≤ tailFactor μ α y / tailFactor μ α (renewalQuantile μ n) :=
            div_le_div_of_nonneg_left (hlow_T₁.le.trans hLy_ge) hL_b_pos hLb_lt.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx_pos.le _)).trans hdiv

/-- At `α = 1`, `∫_1^x ℓ(t) dt ≤ C * x * ℓ(x)` for large `x`. -/
theorem HasHeavyTail.exists_integral_tailFactor_le {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ 1 ℓ) :
    ∃ C > 0, ∃ T₁ ≥ (1 : ℝ), ∀ x ≥ T₁, ∫ t in (1 : ℝ)..x, ℓ t ≤ C * x * ℓ x := by
  have := h.isProbabilityMeasure
  have hL := h.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  obtain ⟨T₀, _, hpos_L, hpot_L⟩ :=
    hL.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let T₁ : ℝ := max 1 T₀
  have hT₁ : 1 ≤ T₁ := le_max_left _ _
  have hloc_L : LocallyIntegrableOn (tailFactor μ 1) (Set.Ici 1) volume := by
    refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K hKsub hK ↦ ?_
    obtain ⟨B, hB⟩ := hK.bddAbove; let a : ℝ := max B 1
    have hIcc : IntegrableOn (tailFactor μ 1) (Set.Icc 1 a) volume := by
      refine (integrableOn_const (C := a) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_tailFactor μ 1).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Icc |>.mono fun t ht ↦ ?_)
      have hb := (h.karamata_bounds ht.1 ht.2).2.2
      rw [h.eq_tailFactor_of_one_le ht.1, Real.rpow_one] at hb
      have htf_pos : 0 < tailFactor μ 1 t :=
        h.eq_tailFactor_of_one_le ht.1 ▸ h.slowlyVarying_pos ht.1
      rw [Real.norm_eq_abs, abs_of_pos htf_pos]; exact hb
    exact hIcc.mono_set fun t ht ↦ ⟨hKsub ht, (hB ht).trans (le_max_left B 1)⟩
  have hint1 : IntervalIntegrable (tailFactor μ 1) volume 1 T₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁).mpr
      (hloc_L.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc)
  let A : ℝ := ∫ t in (1 : ℝ)..T₁, tailFactor μ 1 t
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hT₁ fun t ht ↦
    h.eq_tailFactor_of_one_le ht.1 ▸ (h.slowlyVarying_pos ht.1).le
  have hL_inc : Tendsto (fun x : ℝ ↦ x * tailFactor μ 1 x) atTop atTop :=
    (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
        dsimp only; rw [Real.rpow_one, mul_comm])
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hL_inc.eventually (eventually_ge_atTop (max 1 A)))
  let T₃ : ℝ := max T₁ T₂
  refine ⟨5, by norm_num, T₃, hT₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hT₁.trans ((le_max_left _ _).trans hx)
  have hxT₁ : T₁ ≤ x := (le_max_left _ _).trans hx
  have hxT₀ : T₀ ≤ x := (le_max_right 1 T₀).trans hxT₁
  have hxT₂ : T₂ ≤ x := (le_max_right _ _).trans hx
  have h1x : IntervalIntegrable (tailFactor μ 1) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx1).mpr
      (hloc_L.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc)
  have hT₁x : IntervalIntegrable (tailFactor μ 1) volume T₁ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxT₁).mpr
      (hloc_L.integrableOn_compact_subset (fun _ ht ↦ hT₁.trans ht.1) isCompact_Icc)
  have heq : ∫ t in (1 : ℝ)..x, ℓ t = ∫ t in (1 : ℝ)..x, tailFactor μ 1 t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hx1] at ht; exact h.eq_tailFactor_of_one_le ht.1
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hint1 hT₁x,
    h.eq_tailFactor_of_one_le hx1]
  have htail : ∫ t in T₁..x, tailFactor μ 1 t ≤ 4 * (x * tailFactor μ 1 x) := by
    have hLx_pos : 0 < tailFactor μ 1 x := h.eq_tailFactor_of_one_le hx1 ▸ h.slowlyVarying_pos hx1
    have hbd : ∀ t ∈ Set.Icc T₁ x, tailFactor μ 1 t ≤
        2 * (x ^ (1 / 2 : ℝ) * tailFactor μ 1 x) * t ^ (-1 / 2 : ℝ) := fun t ht ↦ by
      have htT₀ : T₀ ≤ t := (le_max_right 1 T₀).trans ht.1
      have ht_pos : 0 < t := zero_lt_one.trans_le (hT₁.trans ht.1)
      have hx_pos : 0 < x := ht_pos.trans_le ht.2
      have hpot := hpot_L x hxT₀ t htT₀
      have hle1 : t / x ≤ 1 := (div_le_one hx_pos).mpr ht.2
      rw [Asymptotics.max_rpow_eq_of_le_one (div_pos ht_pos hx_pos) hle1
        (by norm_num : (0 : ℝ) < 1 / 2)] at hpot
      have hpot' := (div_le_iff₀ hLx_pos).mp hpot
      have hpow_eq : (t / x) ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
        rw [Real.div_rpow ht_pos.le hx_pos.le, Real.rpow_neg ht_pos.le, Real.rpow_neg hx_pos.le,
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le]
        field_simp [(Real.rpow_pos_of_pos ht_pos (1 / 2)).ne',
          (Real.rpow_pos_of_pos hx_pos (1 / 2)).ne']
      calc tailFactor μ 1 t
          ≤ 2 * (t / x) ^ (-(1 / 2 : ℝ)) * tailFactor μ 1 x := hpot'
        _ = 2 * (x ^ (1 / 2 : ℝ) * tailFactor μ 1 x) * t ^ (-1 / 2 : ℝ) := by
            rw [hpow_eq]; ring
    have hint_mono := intervalIntegral.integral_mono_on hxT₁ hT₁x
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2) |>.const_mul _)
      fun t ht ↦ hbd t ht
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))] at hint_mono
    have hpow_eval : (x ^ (-1 / 2 + 1 : ℝ) - T₁ ^ (-1 / 2 + 1 : ℝ)) / (-1 / 2 + 1 : ℝ) ≤
        2 * x ^ (1 / 2 : ℝ) := by
      have hT₁nn : 0 ≤ T₁ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hT₁) _
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
      linarith
    have hmul_eval : 2 * (x ^ (1 / 2 : ℝ) * tailFactor μ 1 x) * (2 * x ^ (1 / 2 : ℝ)) =
        4 * (x * tailFactor μ 1 x) := by
      calc 2 * (x ^ (1 / 2 : ℝ) * tailFactor μ 1 x) * (2 * x ^ (1 / 2 : ℝ))
          = 4 * ((x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * tailFactor μ 1 x) := by ring
        _ = 4 * (x * tailFactor μ 1 x) := by
            rw [← Real.rpow_add (zero_lt_one.trans_le hx1),
              show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hint_mono.trans ((mul_le_mul_of_nonneg_left hpow_eval
      (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hx1).le _)
        hLx_pos.le))).trans_eq hmul_eval)
  have hA_le : A ≤ x * tailFactor μ 1 x := (le_max_right 1 A).trans (hT₂ x hxT₂)
  linarith

/-- At `α = 1`, `ℓ*(x * ℓ*(x)/ℓ(x)) / ℓ*(x) → 1` as `x → +∞`. -/
theorem HasHeavyTail.tendsto_logSlowVar_mul_div_self {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ 1 ℓ) :
    Tendsto (fun x : ℝ ↦ logSlowVar ℓ (x * (logSlowVar ℓ x / ℓ x)) / logSlowVar ℓ x)
      atTop (𝓝 1) := by
  have := h.isProbabilityMeasure
  have hL := h.isSlowlyVarying_tailFactor; have hmeas := measurable_tailFactor μ 1
  obtain ⟨T₀, _, hpos_L, hpot_L⟩ :=
    hL.exists_potter_bound hmeas (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hloc := hasHeavyTail_localIntegrableOn_div h
  have hrat_zero : Tendsto (fun x : ℝ ↦ ℓ x / logSlowVar ℓ x) atTop (𝓝 0) :=
    h.tendsto_div_logSlowVar_zero
  have hrat_pos : Tendsto (fun x : ℝ ↦ ℓ x / logSlowVar ℓ x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrat_zero
      ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
        div_pos (h.slowlyVarying_pos hx.le) (hasHeavyTail_logSlowVar_pos h hx))
  have hu_top : Tendsto (fun x : ℝ ↦ logSlowVar ℓ x / ℓ x) atTop atTop := by
    refine Tendsto.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
      (hrat_pos.inv_tendsto_nhdsGT_zero)
    simp [div_eq_mul_inv, inv_inv]
  have hsqrt : Tendsto (fun x : ℝ ↦ 4 * Real.sqrt (ℓ x / logSlowVar ℓ x)) atTop (𝓝 0) := by
    simpa [mul_zero, Real.sqrt_zero] using
      tendsto_const_nhds.mul (hrat_zero.sqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [add_zero] using tendsto_const_nhds.add hsqrt) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hu_top.eventually (eventually_ge_atTop (1 : ℝ))]
      with x hx hu
    have hx_le : x ≤ x * (logSlowVar ℓ x / ℓ x) :=
      le_mul_of_one_le_right (zero_lt_one.trans hx).le hu
    have hpos := hasHeavyTail_logSlowVar_pos h hx
    exact (div_self hpos.ne').symm.trans_le (div_le_div_of_nonneg_right
      (hasHeavyTail_monotoneOn_logSlowVar h hx.le (hx.le.trans hx_le) hx_le) hpos.le)
  · filter_upwards [eventually_ge_atTop (max 2 T₀),
      hu_top.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hu
    have hx1 : 1 < x := by linarith [le_max_left (2 : ℝ) T₀]
    have hxT₀ : T₀ ≤ x := (le_max_right (2 : ℝ) T₀).trans hx
    let u : ℝ := logSlowVar ℓ x / ℓ x
    have hpos := hasHeavyTail_logSlowVar_pos h hx1
    have hℓx_pos : 0 < ℓ x := h.slowlyVarying_pos hx1.le
    have hxu : x ≤ x * u := le_mul_of_one_le_right (zero_lt_one.trans hx1).le hu
    change logSlowVar ℓ (x * u) / logSlowVar ℓ x ≤ 1 + 4 * Real.sqrt (ℓ x / logSlowVar ℓ x)
    rw [h.logSlowVar_eq_tailFactor hx1.le, h.logSlowVar_eq_tailFactor (hx1.le.trans hxu)]
    have h1x : IntervalIntegrable (fun t ↦ tailFactor μ 1 t / t) volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx1.le).mpr
        (hloc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc)
    have hxxu : IntervalIntegrable (fun t ↦ tailFactor μ 1 t / t) volume x (x * u) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxu).mpr
        (hloc.integrableOn_compact_subset (fun _ ht ↦ hx1.le.trans ht.1) isCompact_Icc)
    have hpos_tf : logSlowVar (tailFactor μ 1) x ≠ 0 := by
      rw [← h.logSlowVar_eq_tailFactor hx1.le]; exact hpos.ne'
    have hpos_tf_pos : 0 < ∫ t in (1 : ℝ)..x, tailFactor μ 1 t / t := by
      change 0 < logSlowVar (tailFactor μ 1) x
      rw [← h.logSlowVar_eq_tailFactor hx1.le]; exact hpos
    dsimp only [logSlowVar] at hpos_tf ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals h1x hxxu, add_div, div_self hpos_tf]
    gcongr
    rw [div_le_iff₀ hpos_tf_pos]
    have hbd_int : ∫ t in x..(x * u), tailFactor μ 1 t / t ≤
        4 * tailFactor μ 1 x * Real.sqrt u := by
      have hbd : ∀ t ∈ Set.Icc x (x * u), tailFactor μ 1 t / t ≤
          2 * tailFactor μ 1 x * x ^ (-(1 / 2 : ℝ)) * t ^ (-1 / 2 : ℝ) := fun t ht ↦ by
        have htT₀ : T₀ ≤ t := hxT₀.trans ht.1
        have ht_pos : 0 < t := (zero_lt_one.trans hx1).trans_le ht.1
        have hpot := hpot_L x hxT₀ t htT₀
        have hge1 : 1 ≤ t / x := (one_le_div (zero_lt_one.trans hx1)).mpr ht.1
        rw [Asymptotics.max_rpow_eq_of_one_le hge1 (by norm_num : (0 : ℝ) < 1 / 2)] at hpot
        have hLx_pos : 0 < tailFactor μ 1 x := h.eq_tailFactor_of_one_le hx1.le ▸ hℓx_pos
        have hLt_le := (div_le_iff₀ hLx_pos).mp hpot
        have hpow_eq : (t / x) ^ (1 / 2 : ℝ) / t = x ^ (-(1 / 2 : ℝ)) * t ^ (-1 / 2 : ℝ) := by
          rw [Real.div_rpow ht_pos.le (zero_lt_one.trans hx1).le,
            Real.rpow_neg (zero_lt_one.trans hx1).le,
            show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le]
          have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
            rw [← Real.rpow_add ht_pos, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos ht_pos (1 / 2)).ne',
            (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) (1 / 2)).ne']
          rw [sq, hsq]
        calc tailFactor μ 1 t / t
            ≤ (2 * (t / x) ^ (1 / 2 : ℝ) * tailFactor μ 1 x) / t :=
              div_le_div_of_nonneg_right hLt_le ht_pos.le
          _ = 2 * tailFactor μ 1 x * ((t / x) ^ (1 / 2 : ℝ) / t) := by ring
          _ = 2 * tailFactor μ 1 x * x ^ (-(1 / 2 : ℝ)) * t ^ (-1 / 2 : ℝ) := by
              rw [hpow_eq]; ring
      have hint_mono := intervalIntegral.integral_mono_on hxu hxxu
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _)
        fun t ht ↦ hbd t ht
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))] at hint_mono
      have hpow_eval : ((x * u) ^ (-1 / 2 + 1 : ℝ) - x ^ (-1 / 2 + 1 : ℝ)) / (-1 / 2 + 1 : ℝ) ≤
          2 * (x ^ (1 / 2 : ℝ) * Real.sqrt u) := by
        rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
          Real.mul_rpow (zero_lt_one.trans hx1).le (zero_le_one.trans hu), Real.sqrt_eq_rpow]
        have hxnn : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (zero_lt_one.trans hx1).le _
        linarith
      have hLx_pos : 0 < tailFactor μ 1 x := h.eq_tailFactor_of_one_le hx1.le ▸ hℓx_pos
      have hmul_eval : 2 * tailFactor μ 1 x * x ^ (-(1 / 2 : ℝ)) *
          (2 * (x ^ (1 / 2 : ℝ) * Real.sqrt u)) = 4 * tailFactor μ 1 x * Real.sqrt u := by
        rw [mul_assoc (2 * tailFactor μ 1 x) (x ^ (-(1 / 2 : ℝ))), mul_assoc]
        have hx_inv : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add (zero_lt_one.trans hx1), neg_add_cancel, Real.rpow_zero]
        rw [← mul_assoc]
        calc 2 * tailFactor μ 1 x * (x ^ (-(1 / 2 : ℝ)) * (2 * (x ^ (1 / 2 : ℝ) * Real.sqrt u)))
            = 4 * tailFactor μ 1 x * (x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ)) * Real.sqrt u := by ring
          _ = 4 * tailFactor μ 1 x * Real.sqrt u := by rw [hx_inv, mul_one]
      exact hint_mono.trans ((mul_le_mul_of_nonneg_left hpow_eval
        (mul_nonneg (mul_nonneg zero_le_two hLx_pos.le)
          (Real.rpow_nonneg (zero_lt_one.trans hx1).le _))).trans_eq hmul_eval)
    calc ∫ t in x..(x * u), tailFactor μ 1 t / t
        ≤ 4 * tailFactor μ 1 x * Real.sqrt u := hbd_int
      _ = 4 * ℓ x * Real.sqrt (logSlowVar ℓ x / ℓ x) := by
          dsimp only [u]; rw [h.eq_tailFactor_of_one_le hx1.le]
      _ = 4 * Real.sqrt (ℓ x / logSlowVar ℓ x) * logSlowVar ℓ x := by
          rw [Real.sqrt_div hℓx_pos.le, Real.sqrt_div hpos.le]
          have h1 := Real.mul_self_sqrt hℓx_pos.le; have h2 := Real.mul_self_sqrt hpos.le
          field_simp [Real.sqrt_pos.mpr hℓx_pos |>.ne', Real.sqrt_pos.mpr hpos |>.ne']
          nlinarith [h1, h2]
      _ = 4 * Real.sqrt (ℓ x / ∫ t in (1 : ℝ)..x, tailFactor μ 1 t / t) *
            ∫ t in (1 : ℝ)..x, tailFactor μ 1 t / t := by
          have hls : logSlowVar ℓ x = ∫ t in (1 : ℝ)..x, tailFactor μ 1 t / t :=
            h.logSlowVar_eq_tailFactor hx1.le
          rw [hls]

/-- Potter ratio bound for `ℓ*(b_n)` when `α = 1`. -/
theorem HasHeavyTail.exists_potter_bound_logSlowVar_renewalQuantile {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ 1 ℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k n : ℕ, k₀ ≤ k → k ≤ n →
      logSlowVar ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ k) ≤
        C * ((n : ℝ) / k) ^ δ := by
  have hsv := h.isSlowlyVarying_logSlowVar
  have hmono_all : Monotone (fun x : ℝ ↦ if 1 ≤ x then logSlowVar ℓ x else 0) := by
    intro x y hxy; dsimp only; split_ifs with hx hy hy
    · exact hasHeavyTail_monotoneOn_logSlowVar h hx hy hxy
    · exact absurd (hx.trans hxy) hy
    · rcases eq_or_lt_of_le hy with rfl | hy1
      · simp [logSlowVar]
      · exact (hasHeavyTail_logSlowVar_pos h hy1).le
    · rfl
  have hmeas : Measurable (fun x : ℝ ↦ if 1 ≤ x then logSlowVar ℓ x else 0) := hmono_all.measurable
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ :=
    (hsv.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by simp [hx])).hasPotterBound
      hmeas (δ / 2) (half_pos hδ)
  obtain ⟨n₀, hn₀2, hn₀⟩ := h.exists_one_lt_renewalQuantile
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.tendsto_renewalQuantile_atTop.eventually
    (eventually_ge_atTop (max 1 T)))
  obtain ⟨C₁, hC₁, hbd⟩ := h.exists_potter_bound_renewalQuantile (δ := 1) zero_lt_one
  let k₀ : ℕ := max n₀ N
  have hk₀2 : 2 ≤ k₀ := hn₀2.trans (le_max_left _ _)
  refine ⟨A * C₁ ^ (δ / 2), mul_pos hA (Real.rpow_pos_of_pos hC₁ _), k₀, hk₀2, fun k n hk hkn ↦ ?_⟩
  have hbk1 : 1 < renewalQuantile μ k := (hn₀ k ((le_max_left _ _).trans hk)).1
  have hbn1 : 1 < renewalQuantile μ n := (hn₀ n ((le_max_left _ _).trans (hk.trans hkn))).1
  have hbkT : T ≤ renewalQuantile μ k :=
    (le_max_right 1 T).trans (hN k ((le_max_right _ _).trans hk))
  have hbnT : T ≤ renewalQuantile μ n :=
    (le_max_right 1 T).trans (hN n ((le_max_right _ _).trans (hk.trans hkn)))
  have hpot_k := hpot (renewalQuantile μ k) hbkT (renewalQuantile μ n) hbnT
  simp only [ite_eq_left hbk1.le, ite_eq_left hbn1.le] at hpot_k
  have hbk_pos : 0 < renewalQuantile μ k := zero_lt_one.trans hbk1
  have hmono_b : renewalQuantile μ k ≤ renewalQuantile μ n :=
    h.monotoneOn_renewalQuantile (by exact_mod_cast (by omega : 1 ≤ k))
      (by exact_mod_cast (by omega : 1 ≤ n)) hkn
  have hge1 : 1 ≤ renewalQuantile μ n / renewalQuantile μ k := (one_le_div hbk_pos).mpr hmono_b
  rw [Asymptotics.max_rpow_eq_of_one_le hge1 (half_pos hδ), Real.rpow_zero, mul_one] at hpot_k
  have hk2 : 2 ≤ k := hk₀2.trans hk
  have hb_bd := hbd k n hk2 hkn
  have h1_div : (1 : ℝ) / 1 + 1 = (2 : ℝ) := by norm_num
  rw [h1_div] at hb_bd
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk1 : 1 ≤ (n : ℝ) / k := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
  have hrpow_b : (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2) ≤
      (C₁ * ((n : ℝ) / k) ^ (2 : ℝ)) ^ (δ / 2) :=
    Real.rpow_le_rpow (div_nonneg (zero_lt_one.trans hbn1).le hbk_pos.le) hb_bd (half_pos hδ).le
  rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (div_pos hn_pos hk_pos).le _),
    ← Real.rpow_mul (div_pos hn_pos hk_pos).le, show (2 : ℝ) * (δ / 2) = δ by ring] at hrpow_b
  calc logSlowVar ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ k)
      ≤ A * (renewalQuantile μ n / renewalQuantile μ k) ^ (δ / 2) := hpot_k
    _ ≤ A * (C₁ ^ (δ / 2) * ((n : ℝ) / k) ^ δ) := mul_le_mul_of_nonneg_left hrpow_b hA.le
    _ = (A * C₁ ^ (δ / 2)) * ((n : ℝ) / k) ^ δ := by ring

end KaramataQuantile

end Papers.arxiv_2409_09498

end
