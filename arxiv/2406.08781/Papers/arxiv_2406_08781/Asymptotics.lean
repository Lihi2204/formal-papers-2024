module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Benamira, Fatiha Merazka, Güneş
   Karabulut Kurt, "Outage Probability in Network Coding Based Cooperative Wireless Networks
   over Nakagami-m Fading Channels", arXiv:2406.08781 (v1), https://arxiv.org/abs/2406.08781.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_08781/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2406_08781.NakagamiLink

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# High-SNR Diversity Order, Incomplete Gamma Bounds, and Link-Sensitivity Analysis

This module formalizes the high-SNR diversity order definition and asymptotic calculus,
small-argument regularized incomplete Gamma bounds, single-link Nakagami-$m$ diversity order, and
link-sensitivity outage inequalities from Sections 3–4 of Benamira, Merazka, and Karabulut Kurt
(*Outage Probability in Network Coding Based Cooperative Wireless Networks over Nakagami-$m$ Fading
Channels*, `arXiv:2406.08781v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_08781.diversityOrder`,
  `Papers.arxiv_2406_08781.diversityOrder_def`,
  `Papers.arxiv_2406_08781.HasDiversityOrder`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_def`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.diversityOrder_eq`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_rpow_neg`: high-SNR diversity order definitions and
  power-law benchmark.
* `Papers.arxiv_2406_08781.HasDiversityOrder.congr`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.of_sandwich`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.const_mul`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.mul`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.pow`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.finset_prod`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.add`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.finset_sum`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.one_sub_prod_one_sub`,
  `Papers.arxiv_2406_08781.HasDiversityOrder.isBigO_of_le`: algebraic and asymptotic diversity
  order calculus.
* `Papers.arxiv_2406_08781.regularizedGamma_le_rpow_div`,
  `Papers.arxiv_2406_08781.exp_neg_mul_rpow_div_le_regularizedGamma`: small-argument sandwich
  bounds for the regularized lower incomplete Gamma function $P(m, x)$.
* `Papers.arxiv_2406_08781.linkOutageProb_le_const_mul_rpow`,
  `Papers.arxiv_2406_08781.const_mul_rpow_le_linkOutageProb`,
  `Papers.arxiv_2406_08781.tendsto_linkOutageProb_atTop`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_linkOutageProb`,
  `Papers.arxiv_2406_08781.hasDiversityOrder_linkOutageProb_rate`,
  `Papers.arxiv_2406_08781.diversityOrder_linkOutageProb`,
  `Papers.arxiv_2406_08781.diversityOrder_linkOutageProb_rate`,
  `Papers.arxiv_2406_08781.isBigO_linkOutageProb`: high-SNR bounds, vanishing limit, and
  diversity order $m$ of a single Nakagami-$m$ link.
* `Papers.arxiv_2406_08781.boostDirectApprox`,
  `Papers.arxiv_2406_08781.boostRelayApprox`,
  `Papers.arxiv_2406_08781.boostSourceRelayApprox`,
  `Papers.arxiv_2406_08781.boostDirectExact`,
  `Papers.arxiv_2406_08781.boostRelayExact`,
  `Papers.arxiv_2406_08781.boostSourceRelayExact`,
  `Papers.arxiv_2406_08781.boostDirectApprox_lt_boostRelayApprox`,
  `Papers.arxiv_2406_08781.boostRelayApprox_lt_boostSourceRelayApprox`,
  `Papers.arxiv_2406_08781.boostDirectExact_lt_boostRelayExact`,
  `Papers.arxiv_2406_08781.boostRelayExact_lt_boostSourceRelayExact`: link-sensitivity outage
  polynomials and strict ordering under unequal average link SNRs.

## Source correspondence

* Section 3, Eq. (28): `diversityOrder`, `diversityOrder_def`, `HasDiversityOrder`,
  `hasDiversityOrder_def`, `HasDiversityOrder.diversityOrder_eq`, and diversity calculus lemmas.
* Section 3, Eq. (17), (23), and (29): `regularizedGamma_le_rpow_div`,
  `exp_neg_mul_rpow_div_le_regularizedGamma`, `linkOutageProb_le_const_mul_rpow`,
  `const_mul_rpow_le_linkOutageProb`, `tendsto_linkOutageProb_atTop`,
  `hasDiversityOrder_linkOutageProb`, `hasDiversityOrder_linkOutageProb_rate`,
  `isBigO_linkOutageProb`.
* Section 4, Fig. 5: `boostDirectApprox`, `boostRelayApprox`, `boostSourceRelayApprox`,
  `boostDirectExact`, `boostRelayExact`, `boostSourceRelayExact`, and the four strict ordering
  theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_08781

/-! ### 1. High-SNR Diversity Order Definition and Calculus -/

/-- High-SNR diversity order `- liminf_{snr → ∞} (log (P_out snr) / log snr)` of an outage
probability curve `P_out : ℝ → ℝ`. -/
def diversityOrder (P_out : ℝ → ℝ) : ℝ :=
  - Filter.liminf (fun snr ↦ Real.log (P_out snr) / Real.log snr) Filter.atTop

/-- Unfolding lemma for `diversityOrder`. -/
theorem diversityOrder_def (P_out : ℝ → ℝ) :
    diversityOrder P_out =
      - Filter.liminf (fun snr ↦ Real.log (P_out snr) / Real.log snr) Filter.atTop := by rfl

/-- Predicate asserting that `- (log (P_out snr) / log snr)` converges to `d` as `snr → ∞`. -/
def HasDiversityOrder (P_out : ℝ → ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun snr ↦ -(Real.log (P_out snr) / Real.log snr)) Filter.atTop (𝓝 d)

/-- Unfolding lemma for `HasDiversityOrder`. -/
theorem hasDiversityOrder_def (P_out : ℝ → ℝ) (d : ℝ) :
    HasDiversityOrder P_out d ↔
      Filter.Tendsto (fun snr ↦ -(Real.log (P_out snr) / Real.log snr)) Filter.atTop (𝓝 d) := by
  rfl

/-- When `- (log (P_out snr) / log snr)` converges to `d`, `diversityOrder P_out` equals `d`. -/
theorem HasDiversityOrder.diversityOrder_eq {P_out : ℝ → ℝ} {d : ℝ}
    (h : HasDiversityOrder P_out d) : diversityOrder P_out = d := by
  have hneg : Filter.Tendsto (fun snr ↦ Real.log (P_out snr) / Real.log snr)
      Filter.atTop (𝓝 (-d)) := by
    simpa only [neg_neg] using h.neg
  rw [diversityOrder_def, hneg.liminf_eq, neg_neg]

/-- A pure power-law decay `snr ↦ snr ^ (-d)` has high-SNR diversity order `d`. -/
theorem hasDiversityOrder_rpow_neg (d : ℝ) :
    HasDiversityOrder (fun snr : ℝ ↦ snr ^ (-d)) d := by
  rw [hasDiversityOrder_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr
  have hsnr_pos : 0 < snr := zero_lt_one.trans hsnr
  have hlog : 0 < Real.log snr := Real.log_pos hsnr
  rw [Real.log_rpow hsnr_pos]
  field_simp [hlog.ne']

/-- `HasDiversityOrder` is invariant under eventual equality as `snr → ∞`. -/
theorem HasDiversityOrder.congr {P_out Q_out : ℝ → ℝ} {d : ℝ}
    (h_eq : P_out =ᶠ[Filter.atTop] Q_out) (h : HasDiversityOrder P_out d) :
    HasDiversityOrder Q_out d := by
  rw [hasDiversityOrder_def] at h ⊢
  refine h.congr' ?_
  filter_upwards [h_eq] with snr hsnr
  rw [hsnr]

private lemma tendsto_const_div_log_atTop (a : ℝ) :
    Filter.Tendsto (fun snr : ℝ ↦ a / Real.log snr) Filter.atTop (𝓝 0) := by
  have hinv : Filter.Tendsto (fun snr : ℝ ↦ (Real.log snr)⁻¹) Filter.atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := a)).mul hinv

/-- Asymptotic sandwich principle: if `P` is eventually bounded between positive constant multiples
`c₁ * Q` and `c₂ * Q` with `0 < c₁` and `Q` positive, then `P` has the same diversity order as
`Q`. -/
theorem HasDiversityOrder.of_sandwich {P Q : ℝ → ℝ} {c₁ c₂ d : ℝ}
    (hc₁ : 0 < c₁) (hQ_pos : ∀ᶠ snr in Filter.atTop, 0 < Q snr)
    (h_sand : ∀ᶠ snr in Filter.atTop, c₁ * Q snr ≤ P snr ∧ P snr ≤ c₂ * Q snr)
    (hQ : HasDiversityOrder Q d) :
    HasDiversityOrder P d := by
  rw [hasDiversityOrder_def] at hQ ⊢
  have hlo : Filter.Tendsto
      (fun snr : ℝ ↦ -(Real.log (Q snr) / Real.log snr) - Real.log c₂ / Real.log snr)
      Filter.atTop (𝓝 d) := by
    simpa only [sub_zero] using hQ.sub (tendsto_const_div_log_atTop (Real.log c₂))
  have hhi : Filter.Tendsto
      (fun snr : ℝ ↦ -(Real.log (Q snr) / Real.log snr) - Real.log c₁ / Real.log snr)
      Filter.atTop (𝓝 d) := by
    simpa only [sub_zero] using hQ.sub (tendsto_const_div_log_atTop (Real.log c₁))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hQ_pos, h_sand] with snr hsnr hq ⟨h1, h2⟩
    have hlog : 0 < Real.log snr := Real.log_pos hsnr
    have hc₁q : 0 < c₁ * Q snr := mul_pos hc₁ hq
    have hP_pos : 0 < P snr := lt_of_lt_of_le hc₁q h1
    have hc₂_pos : 0 < c₂ := pos_of_mul_pos_left (lt_of_lt_of_le hc₁q (h1.trans h2)) hq.le
    have hlog_le : Real.log (P snr) ≤ Real.log c₂ + Real.log (Q snr) := by
      calc
        Real.log (P snr) ≤ Real.log (c₂ * Q snr) := Real.log_le_log hP_pos h2
        _ = Real.log c₂ + Real.log (Q snr) := Real.log_mul hc₂_pos.ne' hq.ne'
    have hdiv : Real.log (P snr) / Real.log snr ≤
        Real.log (Q snr) / Real.log snr + Real.log c₂ / Real.log snr := by
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog_le hlog.le
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hQ_pos, h_sand] with snr hsnr hq ⟨h1, _⟩
    have hlog : 0 < Real.log snr := Real.log_pos hsnr
    have hc₁q : 0 < c₁ * Q snr := mul_pos hc₁ hq
    have hlog_le : Real.log c₁ + Real.log (Q snr) ≤ Real.log (P snr) := by
      calc
        Real.log c₁ + Real.log (Q snr) = Real.log (c₁ * Q snr) :=
          (Real.log_mul hc₁.ne' hq.ne').symm
        _ ≤ Real.log (P snr) := Real.log_le_log hc₁q h1
    have hdiv : Real.log (Q snr) / Real.log snr + Real.log c₁ / Real.log snr ≤
        Real.log (P snr) / Real.log snr := by
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog_le hlog.le
    linarith

/-- Multiplying an eventually positive outage curve by a positive constant preserves diversity
order. -/
theorem HasDiversityOrder.const_mul {P : ℝ → ℝ} {c d : ℝ}
    (hc : 0 < c) (hP_pos : ∀ᶠ snr in Filter.atTop, 0 < P snr) (hP : HasDiversityOrder P d) :
    HasDiversityOrder (fun snr ↦ c * P snr) d :=
  HasDiversityOrder.of_sandwich hc hP_pos (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) hP

/-- The product of two eventually positive outage curves has diversity order equal to the sum of
their diversity orders. -/
theorem HasDiversityOrder.mul {P₁ P₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hP₁_pos : ∀ᶠ snr in Filter.atTop, 0 < P₁ snr)
    (hP₂_pos : ∀ᶠ snr in Filter.atTop, 0 < P₂ snr)
    (h₁ : HasDiversityOrder P₁ d₁) (h₂ : HasDiversityOrder P₂ d₂) :
    HasDiversityOrder (fun snr ↦ P₁ snr * P₂ snr) (d₁ + d₂) := by
  rw [hasDiversityOrder_def] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr' ?_
  filter_upwards [hP₁_pos, hP₂_pos] with snr hp₁ hp₂
  rw [Real.log_mul hp₁.ne' hp₂.ne']
  ring

/-- Raising an eventually positive outage curve to a natural-number power `n` scales its diversity
order by `n`. -/
theorem HasDiversityOrder.pow {P : ℝ → ℝ} {d : ℝ} {n : ℕ}
    (hP_pos : ∀ᶠ snr in Filter.atTop, 0 < P snr) (hP : HasDiversityOrder P d) :
    HasDiversityOrder (fun snr ↦ (P snr) ^ n) ((n : ℝ) * d) := by
  rw [hasDiversityOrder_def] at hP ⊢
  refine ((tendsto_const_nhds (x := (n : ℝ))).mul hP).congr' ?_
  filter_upwards [hP_pos] with snr _
  rw [Real.log_pow]
  ring

private lemma hasDiversityOrder_finset_prod_aux {ι : Type*} (s : Finset ι) {P : ι → ℝ → ℝ}
    {d : ι → ℝ} (hP_pos : ∀ i ∈ s, ∀ᶠ snr in Filter.atTop, 0 < P i snr)
    (hP : ∀ i ∈ s, HasDiversityOrder (P i) (d i)) :
    HasDiversityOrder (fun snr ↦ ∏ i ∈ s, P i snr) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [hasDiversityOrder_def]
    simp only [Finset.prod_empty, Real.log_one, zero_div, neg_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    have ha_pos : ∀ᶠ snr in Filter.atTop, 0 < P a snr :=
      hP_pos a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, ∀ᶠ snr in Filter.atTop, 0 < P i snr :=
      fun i hi ↦ hP_pos i (Finset.mem_insert_of_mem hi)
    have hprod_pos : ∀ᶠ snr in Filter.atTop, 0 < ∏ i ∈ s, P i snr := by
      filter_upwards [(Filter.eventually_all_finset s).2 hs_pos] with snr hsnr
      exact Finset.prod_pos hsnr
    have ha_div : HasDiversityOrder (P a) (d a) := hP a (Finset.mem_insert_self a s)
    have hs_div : HasDiversityOrder (fun snr ↦ ∏ i ∈ s, P i snr) (∑ i ∈ s, d i) :=
      ih hs_pos (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
    have hmul := HasDiversityOrder.mul ha_pos hprod_pos ha_div hs_div
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using hmul

/-- A finite product of eventually positive outage curves has diversity order equal to the sum of
their diversity orders. -/
theorem HasDiversityOrder.finset_prod {ι : Type*} [Fintype ι] {P : ι → ℝ → ℝ} {d : ι → ℝ}
    (hP_pos : ∀ i, ∀ᶠ snr in Filter.atTop, 0 < P i snr)
    (hP : ∀ i, HasDiversityOrder (P i) (d i)) :
    HasDiversityOrder (fun snr ↦ ∏ i : ι, P i snr) (∑ i : ι, d i) :=
  hasDiversityOrder_finset_prod_aux Finset.univ (fun i _ ↦ hP_pos i) (fun i _ ↦ hP i)

/-- The sum of two eventually positive outage curves has diversity order equal to the minimum of
their diversity orders. -/
theorem HasDiversityOrder.add {P₁ P₂ : ℝ → ℝ} {d₁ d₂ : ℝ}
    (hP₁_pos : ∀ᶠ snr in Filter.atTop, 0 < P₁ snr)
    (hP₂_pos : ∀ᶠ snr in Filter.atTop, 0 < P₂ snr)
    (h₁ : HasDiversityOrder P₁ d₁) (h₂ : HasDiversityOrder P₂ d₂) :
    HasDiversityOrder (fun snr ↦ P₁ snr + P₂ snr) (min d₁ d₂) := by
  rw [hasDiversityOrder_def] at h₁ h₂ ⊢
  have hmin : Filter.Tendsto
      (fun snr : ℝ ↦ min (-(Real.log (P₁ snr) / Real.log snr))
        (-(Real.log (P₂ snr) / Real.log snr)))
      Filter.atTop (𝓝 (min d₁ d₂)) :=
    h₁.min h₂
  have hlo : Filter.Tendsto
      (fun snr : ℝ ↦ min (-(Real.log (P₁ snr) / Real.log snr))
        (-(Real.log (P₂ snr) / Real.log snr)) - Real.log 2 / Real.log snr)
      Filter.atTop (𝓝 (min d₁ d₂)) := by
    simpa only [sub_zero] using hmin.sub (tendsto_const_div_log_atTop (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmin ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hP₁_pos, hP₂_pos] with snr hsnr hp₁ hp₂
    have hlog : 0 < Real.log snr := Real.log_pos hsnr
    have hsum_pos : 0 < P₁ snr + P₂ snr := add_pos hp₁ hp₂
    have hmax_pos : 0 < max (P₁ snr) (P₂ snr) := lt_of_lt_of_le hp₁ (le_max_left _ _)
    have hsum_le : P₁ snr + P₂ snr ≤ 2 * max (P₁ snr) (P₂ snr) := by
      linarith [le_max_left (P₁ snr) (P₂ snr), le_max_right (P₁ snr) (P₂ snr)]
    have hlog_max : Real.log (max (P₁ snr) (P₂ snr)) ≤
        max (Real.log (P₁ snr)) (Real.log (P₂ snr)) := by
      rcases le_total (P₁ snr) (P₂ snr) with hle | hle
      · rw [max_eq_right hle]
        exact le_max_right _ _
      · rw [max_eq_left hle]
        exact le_max_left _ _
    have hlog_le : Real.log (P₁ snr + P₂ snr) ≤
        Real.log 2 + max (Real.log (P₁ snr)) (Real.log (P₂ snr)) := by
      calc
        Real.log (P₁ snr + P₂ snr) ≤ Real.log (2 * max (P₁ snr) (P₂ snr)) :=
          Real.log_le_log hsum_pos hsum_le
        _ = Real.log 2 + Real.log (max (P₁ snr) (P₂ snr)) :=
          Real.log_mul two_ne_zero hmax_pos.ne'
        _ ≤ Real.log 2 + max (Real.log (P₁ snr)) (Real.log (P₂ snr)) :=
          add_le_add_right hlog_max _
    have hmax_div : max (Real.log (P₁ snr)) (Real.log (P₂ snr)) / Real.log snr ≤
        max (Real.log (P₁ snr) / Real.log snr) (Real.log (P₂ snr) / Real.log snr) := by
      rcases le_total (Real.log (P₁ snr)) (Real.log (P₂ snr)) with hle | hle
      · rw [max_eq_right hle]
        exact le_max_right _ _
      · rw [max_eq_left hle]
        exact le_max_left _ _
    have hdiv : Real.log (P₁ snr + P₂ snr) / Real.log snr ≤
        Real.log 2 / Real.log snr +
          max (Real.log (P₁ snr) / Real.log snr) (Real.log (P₂ snr) / Real.log snr) := by
      calc
        Real.log (P₁ snr + P₂ snr) / Real.log snr
            ≤ (Real.log 2 + max (Real.log (P₁ snr)) (Real.log (P₂ snr))) / Real.log snr :=
          div_le_div_of_nonneg_right hlog_le hlog.le
        _ = Real.log 2 / Real.log snr +
              max (Real.log (P₁ snr)) (Real.log (P₂ snr)) / Real.log snr := add_div _ _ _
        _ ≤ Real.log 2 / Real.log snr +
              max (Real.log (P₁ snr) / Real.log snr) (Real.log (P₂ snr) / Real.log snr) :=
          add_le_add_right hmax_div _
    have hmin_eq : min (-(Real.log (P₁ snr) / Real.log snr))
        (-(Real.log (P₂ snr) / Real.log snr)) =
        -max (Real.log (P₁ snr) / Real.log snr) (Real.log (P₂ snr) / Real.log snr) := by
      rcases le_total (Real.log (P₁ snr) / Real.log snr)
        (Real.log (P₂ snr) / Real.log snr) with hle | hle
      · rw [max_eq_right hle, min_eq_right (neg_le_neg hle)]
      · rw [max_eq_left hle, min_eq_left (neg_le_neg hle)]
    rw [hmin_eq]
    have hneg_div : -(Real.log 2 / Real.log snr +
        max (Real.log (P₁ snr) / Real.log snr) (Real.log (P₂ snr) / Real.log snr)) ≤
        -(Real.log (P₁ snr + P₂ snr) / Real.log snr) := neg_le_neg hdiv
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hP₁_pos, hP₂_pos] with snr hsnr hp₁ hp₂
    have hlog : 0 < Real.log snr := Real.log_pos hsnr
    refine le_min ?_ ?_
    · have hle : Real.log (P₁ snr) ≤ Real.log (P₁ snr + P₂ snr) :=
        Real.log_le_log hp₁ (by linarith)
      exact neg_le_neg (div_le_div_of_nonneg_right hle hlog.le)
    · have hle : Real.log (P₂ snr) ≤ Real.log (P₁ snr + P₂ snr) :=
        Real.log_le_log hp₂ (by linarith)
      exact neg_le_neg (div_le_div_of_nonneg_right hle hlog.le)

private lemma hasDiversityOrder_finset_sum_aux {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {P : ι → ℝ → ℝ} {d : ι → ℝ} (hP_pos : ∀ i ∈ s, ∀ᶠ snr in Filter.atTop, 0 < P i snr)
    (hP : ∀ i ∈ s, HasDiversityOrder (P i) (d i)) :
    HasDiversityOrder (fun snr ↦ ∑ i ∈ s, P i snr) (s.inf' hs d) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sum_singleton, Finset.inf'_singleton] using
      hP a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have ha_pos : ∀ᶠ snr in Filter.atTop, 0 < P a snr :=
      hP_pos a (Finset.mem_cons_self a s)
    have hs_pos : ∀ i ∈ s, ∀ᶠ snr in Filter.atTop, 0 < P i snr :=
      fun i hi ↦ hP_pos i (Finset.mem_cons_of_mem hi)
    have hsum_pos : ∀ᶠ snr in Filter.atTop, 0 < ∑ i ∈ s, P i snr := by
      filter_upwards [(Filter.eventually_all_finset s).2 hs_pos] with snr hsnr
      exact Finset.sum_pos hsnr hs
    have ha_div : HasDiversityOrder (P a) (d a) := hP a (Finset.mem_cons_self a s)
    have hs_div : HasDiversityOrder (fun snr ↦ ∑ i ∈ s, P i snr) (s.inf' hs d) :=
      ih hs_pos (fun i hi ↦ hP i (Finset.mem_cons_of_mem hi))
    have hadd := HasDiversityOrder.add ha_pos hsum_pos ha_div hs_div
    rw [Finset.inf'_cons]
    simpa only [Finset.sum_cons] using hadd

/-- A nonempty finite sum of eventually positive outage curves has diversity order equal to the
minimum of their diversity orders. -/
theorem HasDiversityOrder.finset_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ → ℝ} {d : ι → ℝ}
    (hP_pos : ∀ i, ∀ᶠ snr in Filter.atTop, 0 < P i snr)
    (hP : ∀ i, HasDiversityOrder (P i) (d i)) :
    HasDiversityOrder (fun snr ↦ ∑ i : ι, P i snr) (Finset.univ.inf' Finset.univ_nonempty d) :=
  hasDiversityOrder_finset_sum_aux Finset.univ Finset.univ_nonempty
    (fun i _ ↦ hP_pos i) (fun i _ ↦ hP i)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, x i ≤ 1 := fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs0
    have hih := ih hs0 hs1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hstep : (1 - x a) * (1 - ∑ i ∈ s, x i) ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma prod_one_sub_le_one_sub_half_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i ≤ 1) :
    ∏ i ∈ s, (1 - x i) ≤ 1 - (1 / 2) * ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hs_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs0
    have hs_le : ∑ i ∈ s, x i ≤ 1 := by linarith
    have ha_le : x a ≤ 1 := by linarith
    have hih := ih hs0 hs_le
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hstep : (1 - x a) * ∏ i ∈ s, (1 - x i) ≤ (1 - x a) * (1 - (1 / 2) * ∑ i ∈ s, x i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun snr : ℝ ↦ ∑ i ∈ s, f i snr) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The parallel-link outage expression `1 - ∏ i, (1 - P i snr)` of independent vanishing outage
events has diversity order equal to the minimum of the individual diversity orders. -/
theorem HasDiversityOrder.one_sub_prod_one_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ → ℝ} {d : ι → ℝ}
    (hP_pos : ∀ i, ∀ᶠ snr in Filter.atTop, 0 < P i snr)
    (hP_zero : ∀ i, Filter.Tendsto (P i) Filter.atTop (𝓝 0))
    (hP : ∀ i, HasDiversityOrder (P i) (d i)) :
    HasDiversityOrder (fun snr ↦ 1 - ∏ i : ι, (1 - P i snr))
      (Finset.univ.inf' Finset.univ_nonempty d) := by
  have hsum_div : HasDiversityOrder (fun snr ↦ ∑ i : ι, P i snr)
      (Finset.univ.inf' Finset.univ_nonempty d) :=
    HasDiversityOrder.finset_sum hP_pos hP
  have hsum_zero : Filter.Tendsto (fun snr : ℝ ↦ ∑ i : ι, P i snr) Filter.atTop (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ (fun i _ ↦ hP_zero i)
  have hsum_small : ∀ᶠ snr in Filter.atTop, ∑ i : ι, P i snr ≤ 1 / 2 :=
    hsum_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hall_pos : ∀ᶠ snr in Filter.atTop, ∀ i : ι, 0 < P i snr :=
    Filter.eventually_all.2 hP_pos
  have hsum_pos : ∀ᶠ snr in Filter.atTop, 0 < ∑ i : ι, P i snr := by
    filter_upwards [hall_pos] with snr hsnr
    exact Finset.sum_pos (fun i _ ↦ hsnr i) Finset.univ_nonempty
  refine HasDiversityOrder.of_sandwich (c₁ := 1 / 2) (c₂ := 1) (by norm_num) hsum_pos ?_ hsum_div
  filter_upwards [hall_pos, hsum_small] with snr hsnr hsmall
  have hx0 : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ P i snr := fun i _ ↦ (hsnr i).le
  have hx1 : ∀ i ∈ (Finset.univ : Finset ι), P i snr ≤ 1 := by
    intro i _
    have hle : P i snr ≤ ∑ j : ι, P j snr :=
      Finset.single_le_sum (fun j _ ↦ (hsnr j).le) (Finset.mem_univ i)
    linarith
  have hlo : (1 / 2) * ∑ i : ι, P i snr ≤ 1 - ∏ i : ι, (1 - P i snr) := by
    have hsum_le_one : ∑ i : ι, P i snr ≤ 1 := by linarith
    linarith [prod_one_sub_le_one_sub_half_sum Finset.univ hx0 hsum_le_one]
  have hhi : 1 - ∏ i : ι, (1 - P i snr) ≤ 1 * ∑ i : ι, P i snr := by
    rw [one_mul]
    linarith [one_sub_sum_le_prod_one_sub Finset.univ hx0 hx1]
  exact ⟨hlo, hhi⟩

/-- An eventually positive outage curve bounded above by `C * snr ^ (-d)` is `O(snr ^ (-d))`. -/
theorem HasDiversityOrder.isBigO_of_le {P : ℝ → ℝ} {C d : ℝ}
    (h : ∀ᶠ snr in Filter.atTop, 0 < P snr ∧ P snr ≤ C * snr ^ (-d)) :
    P =O[Filter.atTop] (fun snr ↦ snr ^ (-d)) := by
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with snr hsnr ⟨hP_pos, hP_le⟩
  have hrpow_pos : 0 < snr ^ (-d) := Real.rpow_pos_of_pos hsnr (-d)
  rw [Real.norm_of_nonneg hP_pos.le, Real.norm_of_nonneg hrpow_pos.le]
  exact hP_le.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow_pos.le)

/-! ### 2. Small-Argument Incomplete Gamma Bounds and Single-Link Diversity -/

/-- Upper bound `P(m, x) ≤ x ^ m / (m * Γ(m))` on the regularized lower incomplete Gamma
function for `m > 0` and `x ≥ 0`. -/
theorem regularizedGamma_le_rpow_div {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma m x ≤ x ^ m / (m * Real.Gamma m) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx,
    ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hm).le
  have hrpow : ∫ t in (0 : ℝ)..x, t ^ (m - 1) = x ^ m / m := by
    rw [integral_rpow (Or.inl (by linarith : -1 < m - 1)), sub_add_cancel,
      Real.zero_rpow hm.ne', sub_zero]
  rw [← hrpow]
  refine intervalIntegral.integral_mono_on hx
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < m - 1) 0 x)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < m - 1)) ?_
  intro t ht
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  calc
    t ^ (m - 1) * Real.exp (-t) ≤ t ^ (m - 1) * 1 :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.1 (m - 1))
    _ = t ^ (m - 1) := mul_one _

/-- Lower bound `exp(-x) * (x ^ m / (m * Γ(m))) ≤ P(m, x)` on the regularized lower incomplete
Gamma function for `m > 0` and `x ≥ 0`. -/
theorem exp_neg_mul_rpow_div_le_regularizedGamma {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ m / (m * Real.Gamma m)) ≤ TauCeti.regularizedGamma m x := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hrew : Real.exp (-x) * (x ^ m / (m * Real.Gamma m)) =
      (Real.exp (-x) * (x ^ m / m)) / Real.Gamma m := by ring
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos hm).le
  have hrpow : ∫ t in (0 : ℝ)..x, t ^ (m - 1) = x ^ m / m := by
    rw [integral_rpow (Or.inl (by linarith : -1 < m - 1)), sub_add_cancel,
      Real.zero_rpow hm.ne', sub_zero]
  rw [← hrpow, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < m - 1)).const_mul
      (Real.exp (-x)))
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < m - 1) 0 x) ?_
  intro t ht
  have hexp : Real.exp (-x) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith [ht.2])
  calc
    Real.exp (-x) * t ^ (m - 1) = t ^ (m - 1) * Real.exp (-x) := mul_comm _ _
    _ ≤ t ^ (m - 1) * Real.exp (-t) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht.1 (m - 1))

/-- High-SNR power-law upper bound on the single-link Nakagami-$m$ outage probability for `m > 0`,
`γ_bar > 0`, and `γ_th ≥ 0`. -/
theorem linkOutageProb_le_const_mul_rpow {m γ_bar γ_th : ℝ}
    (hm : 0 < m) (hγ_bar : 0 < γ_bar) (hγ_th : 0 ≤ γ_th) :
    linkOutageProb m γ_bar γ_th ≤
      ((m * γ_th) ^ m / (m * Real.Gamma m)) * γ_bar ^ (-m) := by
  rw [linkOutageProb_eq_regularizedGamma hm]
  have hle := regularizedGamma_le_rpow_div hm (div_nonneg (mul_nonneg hm.le hγ_th) hγ_bar.le)
  have hpow : (m * γ_th / γ_bar) ^ m / (m * Real.Gamma m) =
      ((m * γ_th) ^ m / (m * Real.Gamma m)) * γ_bar ^ (-m) := by
    rw [Real.div_rpow (mul_nonneg hm.le hγ_th) hγ_bar.le, Real.rpow_neg hγ_bar.le]
    ring
  rwa [hpow] at hle

/-- High-SNR power-law lower bound on the single-link Nakagami-$m$ outage probability for `m > 0`,
`γ_bar > 0`, and `γ_th ≥ 0`. -/
theorem const_mul_rpow_le_linkOutageProb {m γ_bar γ_th : ℝ}
    (hm : 0 < m) (hγ_bar : 0 < γ_bar) (hγ_th : 0 ≤ γ_th) :
    Real.exp (-(m * γ_th / γ_bar)) * ((m * γ_th) ^ m / (m * Real.Gamma m)) * γ_bar ^ (-m) ≤
      linkOutageProb m γ_bar γ_th := by
  rw [linkOutageProb_eq_regularizedGamma hm]
  have hle := exp_neg_mul_rpow_div_le_regularizedGamma hm
    (div_nonneg (mul_nonneg hm.le hγ_th) hγ_bar.le)
  have hpow : Real.exp (-(m * γ_th / γ_bar)) * ((m * γ_th / γ_bar) ^ m / (m * Real.Gamma m)) =
      Real.exp (-(m * γ_th / γ_bar)) * ((m * γ_th) ^ m / (m * Real.Gamma m)) * γ_bar ^ (-m) := by
    rw [Real.div_rpow (mul_nonneg hm.le hγ_th) hγ_bar.le, Real.rpow_neg hγ_bar.le]
    ring
  rwa [hpow] at hle

/-- The single-link Nakagami-$m$ outage probability vanishes as the average SNR `snr → ∞` for
`m > 0` and `γ_th ≥ 0`. -/
theorem tendsto_linkOutageProb_atTop {m γ_th : ℝ} (hm : 0 < m) (hγ_th : 0 ≤ γ_th) :
    Filter.Tendsto (fun snr ↦ linkOutageProb m snr γ_th) Filter.atTop (𝓝 0) := by
  let c : ℝ := (m * γ_th) ^ m / (m * Real.Gamma m)
  have hhi : Filter.Tendsto (fun snr : ℝ ↦ c * snr ^ (-m)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul (tendsto_rpow_neg_atTop hm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun snr ↦ linkOutageProb_nonneg hm snr γ_th) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  exact linkOutageProb_le_const_mul_rpow hm hsnr hγ_th

/-- A single Nakagami-$m$ link with shape `m > 0` and positive threshold `γ_th > 0` achieves
high-SNR diversity order `m`. -/
theorem hasDiversityOrder_linkOutageProb {m γ_th : ℝ} (hm : 0 < m) (hγ_th : 0 < γ_th) :
    HasDiversityOrder (fun snr ↦ linkOutageProb m snr γ_th) m := by
  let c : ℝ := (m * γ_th) ^ m / (m * Real.Gamma m)
  have hc : 0 < c := by positivity
  have hrpow_pos : ∀ᶠ (snr : ℝ) in Filter.atTop, 0 < snr ^ (-m) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    exact Real.rpow_pos_of_pos hsnr (-m)
  refine HasDiversityOrder.of_sandwich (c₁ := Real.exp (-1) * c) (c₂ := c)
    (mul_pos (Real.exp_pos (-1)) hc) hrpow_pos ?_ (hasDiversityOrder_rpow_neg m)
  filter_upwards [eventually_ge_atTop (max 1 (m * γ_th))] with snr hsnr
  have h1 : 1 ≤ snr := (le_max_left 1 (m * γ_th)).trans hsnr
  have h2 : m * γ_th ≤ snr := (le_max_right 1 (m * γ_th)).trans hsnr
  have hsnr_pos : 0 < snr := lt_of_lt_of_le zero_lt_one h1
  have hdiv : m * γ_th / snr ≤ 1 := (div_le_one hsnr_pos).2 h2
  have hexp : Real.exp (-1) ≤ Real.exp (-(m * γ_th / snr)) :=
    Real.exp_le_exp.2 (by linarith)
  have hrpow_nonneg : 0 ≤ snr ^ (-m) := Real.rpow_nonneg hsnr_pos.le (-m)
  refine ⟨?_, linkOutageProb_le_const_mul_rpow hm hsnr_pos hγ_th.le⟩
  calc
    (Real.exp (-1) * c) * snr ^ (-m)
        = Real.exp (-1) * (c * snr ^ (-m)) := by ring
    _ ≤ Real.exp (-(m * γ_th / snr)) * (c * snr ^ (-m)) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg hc.le hrpow_nonneg)
    _ = Real.exp (-(m * γ_th / snr)) * c * snr ^ (-m) := by ring
    _ ≤ linkOutageProb m snr γ_th :=
        const_mul_rpow_le_linkOutageProb hm hsnr_pos hγ_th.le

/-- A single Nakagami-$m$ link with shape `m > 0` and target spectral efficiency `R_t > 0` achieves
high-SNR diversity order `m`. -/
theorem hasDiversityOrder_linkOutageProb_rate {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    HasDiversityOrder (fun snr ↦ linkOutageProb m snr (snrThreshold R_t)) m :=
  hasDiversityOrder_linkOutageProb hm (snrThreshold_pos hR)

/-- The diversity order `diversityOrder` of a single Nakagami-$m$ link equals `m` for `m > 0`
and `γ_th > 0`. -/
theorem diversityOrder_linkOutageProb {m γ_th : ℝ} (hm : 0 < m) (hγ_th : 0 < γ_th) :
    diversityOrder (fun snr ↦ linkOutageProb m snr γ_th) = m :=
  (hasDiversityOrder_linkOutageProb hm hγ_th).diversityOrder_eq

/-- The diversity order `diversityOrder` of a single Nakagami-$m$ link at target rate `R_t > 0`
equals `m` for `m > 0`. -/
theorem diversityOrder_linkOutageProb_rate {m R_t : ℝ} (hm : 0 < m) (hR : 0 < R_t) :
    diversityOrder (fun snr ↦ linkOutageProb m snr (snrThreshold R_t)) = m :=
  (hasDiversityOrder_linkOutageProb_rate hm hR).diversityOrder_eq

/-- Big-O decay `linkOutageProb m snr γ_th = O(snr ^ (-m))` as `snr → ∞` for `m > 0` and
`γ_th ≥ 0`. -/
theorem isBigO_linkOutageProb {m γ_th : ℝ} (hm : 0 < m) (hγ_th : 0 ≤ γ_th) :
    (fun snr ↦ linkOutageProb m snr γ_th) =O[Filter.atTop] (fun snr ↦ snr ^ (-m)) := by
  let c : ℝ := (m * γ_th) ^ m / (m * Real.Gamma m)
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  have hrpow_pos : 0 < snr ^ (-m) := Real.rpow_pos_of_pos hsnr (-m)
  rw [Real.norm_of_nonneg (linkOutageProb_nonneg hm snr γ_th), Real.norm_of_nonneg hrpow_pos.le]
  exact linkOutageProb_le_const_mul_rpow hm hsnr hγ_th

/-! ### 3. Link-Sensitivity Algebraic Inequalities -/

/-- Union-sum outage approximation when the partner direct link has outage `p₁` and the remaining
links have outage `p₀`. -/
def boostDirectApprox (p₀ p₁ : ℝ) : ℝ :=
  p₁ * (2 * p₀ + p₀ ^ 2)

/-- Unfolding lemma for `boostDirectApprox`. -/
theorem boostDirectApprox_def (p₀ p₁ : ℝ) :
    boostDirectApprox p₀ p₁ = p₁ * (2 * p₀ + p₀ ^ 2) := by rfl

/-- Union-sum outage approximation when a relay link has outage `p₁` and the remaining links have
outage `p₀`. -/
def boostRelayApprox (p₀ p₁ : ℝ) : ℝ :=
  p₀ * (p₀ + p₁ + p₀ ^ 2)

/-- Unfolding lemma for `boostRelayApprox`. -/
theorem boostRelayApprox_def (p₀ p₁ : ℝ) :
    boostRelayApprox p₀ p₁ = p₀ * (p₀ + p₁ + p₀ ^ 2) := by rfl

/-- Union-sum outage approximation when the source-relay pair has outage `p₁` and the remaining
links have outage `p₀`. -/
def boostSourceRelayApprox (p₀ p₁ : ℝ) : ℝ :=
  p₀ * (2 * p₀ + p₁ ^ 2)

/-- Unfolding lemma for `boostSourceRelayApprox`. -/
theorem boostSourceRelayApprox_def (p₀ p₁ : ℝ) :
    boostSourceRelayApprox p₀ p₁ = p₀ * (2 * p₀ + p₁ ^ 2) := by rfl

/-- Exact 2-pair 2-relay outage polynomial when the partner direct link has outage `p₁` and the
remaining links have outage `p₀`. -/
def boostDirectExact (p₀ p₁ : ℝ) : ℝ :=
  p₁ * (1 - (1 - p₀) ^ 2 * (1 - p₀ ^ 2))

/-- Unfolding lemma for `boostDirectExact`. -/
theorem boostDirectExact_def (p₀ p₁ : ℝ) :
    boostDirectExact p₀ p₁ = p₁ * (1 - (1 - p₀) ^ 2 * (1 - p₀ ^ 2)) := by rfl

/-- Exact 2-pair 2-relay outage polynomial when a relay link has outage `p₁` and the remaining
links have outage `p₀`. -/
def boostRelayExact (p₀ p₁ : ℝ) : ℝ :=
  p₀ * (1 - (1 - p₀) * (1 - p₁) * (1 - p₀ ^ 2))

/-- Unfolding lemma for `boostRelayExact`. -/
theorem boostRelayExact_def (p₀ p₁ : ℝ) :
    boostRelayExact p₀ p₁ = p₀ * (1 - (1 - p₀) * (1 - p₁) * (1 - p₀ ^ 2)) := by rfl

/-- Exact 2-pair 2-relay outage polynomial when the source-relay pair has outage `p₁` and the
remaining links have outage `p₀`. -/
def boostSourceRelayExact (p₀ p₁ : ℝ) : ℝ :=
  p₀ * (1 - (1 - p₀) ^ 2 * (1 - p₁ ^ 2))

/-- Unfolding lemma for `boostSourceRelayExact`. -/
theorem boostSourceRelayExact_def (p₀ p₁ : ℝ) :
    boostSourceRelayExact p₀ p₁ = p₀ * (1 - (1 - p₀) ^ 2 * (1 - p₁ ^ 2)) := by rfl

/-- Boosting the partner direct link (`p₁ < p₀`) yields strictly lower union-sum outage than
boosting a relay link. -/
theorem boostDirectApprox_lt_boostRelayApprox {p₀ p₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hlt : p₁ < p₀) :
    boostDirectApprox p₀ p₁ < boostRelayApprox p₀ p₁ := by
  have hdiff : boostRelayApprox p₀ p₁ - boostDirectApprox p₀ p₁ =
      p₀ * (1 + p₀) * (p₀ - p₁) := by
    rw [boostRelayApprox_def, boostDirectApprox_def]
    ring
  have hpos : 0 < p₀ * (1 + p₀) * (p₀ - p₁) :=
    mul_pos (mul_pos hp₀ (by linarith)) (sub_pos.2 hlt)
  linarith

/-- Boosting a relay link (`p₁ < p₀`) yields strictly lower union-sum outage than boosting the
source-relay pair when `p₀ + p₁ < 1`. -/
theorem boostRelayApprox_lt_boostSourceRelayApprox {p₀ p₁ : ℝ}
    (hlt : p₁ < p₀) (hp₀ : 0 < p₀) (hsum : p₀ + p₁ < 1) :
    boostRelayApprox p₀ p₁ < boostSourceRelayApprox p₀ p₁ := by
  have hdiff : boostSourceRelayApprox p₀ p₁ - boostRelayApprox p₀ p₁ =
      p₀ * (p₀ - p₁) * (1 - (p₀ + p₁)) := by
    rw [boostSourceRelayApprox_def, boostRelayApprox_def]
    ring
  have hpos : 0 < p₀ * (p₀ - p₁) * (1 - (p₀ + p₁)) :=
    mul_pos (mul_pos hp₀ (sub_pos.2 hlt)) (sub_pos.2 hsum)
  linarith

/-- Boosting the partner direct link (`0 < p₁ < p₀ < 1`) yields strictly lower exact outage than
boosting a relay link. -/
theorem boostDirectExact_lt_boostRelayExact {p₀ p₁ : ℝ}
    (hp₁ : 0 < p₁) (hlt : p₁ < p₀) (hp₀ : p₀ < 1) :
    boostDirectExact p₀ p₁ < boostRelayExact p₀ p₁ := by
  have hp₀_pos : 0 < p₀ := hp₁.trans hlt
  have hdiff : boostRelayExact p₀ p₁ - boostDirectExact p₀ p₁ =
      p₀ * (p₀ - p₁) * ((1 - p₀ ^ 2) + p₀) := by
    rw [boostRelayExact_def, boostDirectExact_def]
    ring
  have hquad : 0 < (1 - p₀ ^ 2) + p₀ := by nlinarith
  have hpos : 0 < p₀ * (p₀ - p₁) * ((1 - p₀ ^ 2) + p₀) :=
    mul_pos (mul_pos hp₀_pos (sub_pos.2 hlt)) hquad
  linarith

/-- Boosting a relay link (`0 < p₁ < p₀ < 1`, `p₀ + p₁ < 1`) yields strictly lower exact outage
than boosting the source-relay pair. -/
theorem boostRelayExact_lt_boostSourceRelayExact {p₀ p₁ : ℝ}
    (hp₁ : 0 < p₁) (hlt : p₁ < p₀) (hp₀ : p₀ < 1) (hsum : p₀ + p₁ < 1) :
    boostRelayExact p₀ p₁ < boostSourceRelayExact p₀ p₁ := by
  have hp₀_pos : 0 < p₀ := hp₁.trans hlt
  have hp₁_lt_one : p₁ < 1 := by linarith
  have hdiff : boostSourceRelayExact p₀ p₁ - boostRelayExact p₀ p₁ =
      p₀ * (1 - p₀) ^ 2 * (1 - p₁) * (p₀ - p₁) := by
    rw [boostSourceRelayExact_def, boostRelayExact_def]
    ring
  have hpos : 0 < p₀ * (1 - p₀) ^ 2 * (1 - p₁) * (p₀ - p₁) :=
    mul_pos (mul_pos (mul_pos hp₀_pos (sq_pos_of_pos (sub_pos.2 hp₀))) (sub_pos.2 hp₁_lt_one))
      (sub_pos.2 hlt)
  linarith

end Papers.arxiv_2406_08781

end
