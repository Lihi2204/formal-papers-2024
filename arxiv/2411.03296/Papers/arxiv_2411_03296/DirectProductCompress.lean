module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductInfo

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Clipping and Cumulative-KL Truncation for Direct Product Compression

This module develops the analytical and tree-simulation ingredients for compressing the low-info
simulated transcript from `brwy_extract_good_coord` in the communication direct product theorem
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) of
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.clipBit`: threshold-`ε` clipping of a binary PMF.
* `Papers.arxiv_2411_03296.simClip`, `Papers.arxiv_2411_03296.simTrunc`: step-clipped and
  cumulative-KL-truncated transcript simulators.
* `Papers.arxiv_2411_03296.pathKLClip`: pathwise clipped KL divergence along a transcript leaf.
* `Papers.arxiv_2411_03296.ProtocolNode`: finite type of internal and leaf nodes of a
  deterministic `Cslib.Communication.Protocol`, together with `subprotocol`, `nodeDist`,
  `stepChild`, `nodeKLA`, `nodeKLB`, and `simTruncFrom`.

## Main results

* `Papers.arxiv_2411_03296.klBits_bool_ge_half_of_four_mul`: binary KL lower bound
  `(1 / 2) * q(b) ≤ D(q ‖ r)` whenever `4 * r(b) ≤ q(b)`.
* `Papers.arxiv_2411_03296.klBits_event_ge_half_of_four_mul`: event-level data-processing KL
  lower bound `(1 / 2) * P(E) ≤ D(P ‖ Q)` whenever `4 * Q(E) ≤ P(E)`.
* `Papers.arxiv_2411_03296.dist_clipBit_le`, `Papers.arxiv_2411_03296.klBits_clipBit_le`:
  total variation and KL distortion bounds for `clipBit`.
* `Papers.arxiv_2411_03296.dist_simClip_simTranscript_le`,
  `Papers.arxiv_2411_03296.pathKLClip_le`,
  `Papers.arxiv_2411_03296.dist_simTrunc_simClip_le`: TV closeness of `simTrunc` to
  `simTranscript`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Binary KL inequalities, data processing, and `clipBit` -/

section BinaryKLAndClip

/-- Elementary entropy inequality: `-p ≤ (1 - p) * log (1 - p)` for `0 ≤ p ≤ 1`. -/
theorem one_sub_mul_log_one_sub_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -p ≤ (1 - p) * Real.log (1 - p) := by
  by_cases h1 : p = 1
  · subst h1; simp
  · have h1p : 0 < 1 - p := lt_of_le_of_ne (by linarith) (fun h => h1 (by linarith))
    have hlog : Real.log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h1p.le
    have hrhs : (1 - p) * ((1 - p)⁻¹ - 1) = p := by
      rw [mul_sub, mul_inv_cancel₀ h1p.ne', mul_one]; ring
    linarith

/-- Elementary inequality: `-(t * log t) ≤ 2 * √t` for `0 ≤ t`. -/
theorem neg_mul_log_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    -(t * Real.log t) ≤ 2 * Real.sqrt t := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have hlog : Real.log ((Real.sqrt t)⁻¹) ≤ (Real.sqrt t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have hlog_eq : Real.log ((Real.sqrt t)⁻¹) = -(Real.log t / 2) := by
      rw [Real.log_inv, Real.log_sqrt ht]
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * t by positivity)
    have hsimp : 2 * t * ((Real.sqrt t)⁻¹ - 1) ≤ 2 * Real.sqrt t := by
      have hsq : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
        calc t * (Real.sqrt t)⁻¹ = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
              rw [Real.mul_self_sqrt ht]
          _ = Real.sqrt t := by rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
      have h1 : 2 * t * ((Real.sqrt t)⁻¹ - 1) = 2 * Real.sqrt t - 2 * t := by
        calc 2 * t * ((Real.sqrt t)⁻¹ - 1)
            = 2 * (t * (Real.sqrt t)⁻¹) - 2 * t := by ring
          _ = 2 * Real.sqrt t - 2 * t := by rw [hsq]
      linarith
    linarith

/-- Elementary binary KL lower bound: if `0 ≤ p ≤ 1`, `0 < q ≤ 1`, and `4 * q ≤ p`, then
`(Real.log 2 / 2) * p ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`. -/
theorem binary_kl_lower_of_four_mul {p q : ℝ} (hp1 : p ≤ 1) (hq0 : 0 < q) (h4 : 4 * q ≤ p) :
    (Real.log 2 / 2) * p ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hp_pos : 0 < p := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hterm1 : 2 * Real.log 2 * p ≤ p * Real.log (p / q) := by
    have hratio : (4 : ℝ) ≤ p / q := (le_div_iff₀ hq0).mpr (by linarith)
    have hlog4 : 2 * Real.log 2 ≤ Real.log (p / q) := by
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      rw [← h4eq]
      exact Real.log_le_log (by norm_num) hratio
    nlinarith
  have hterm2 : -p ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp : p = 1
    · subst hp; simp
    · have h1p_pos : 0 < 1 - p := lt_of_le_of_ne (by linarith) (fun h => hp (by linarith))
      rw [Real.log_div h1p_pos.ne' h1q_pos.ne']
      have hlog1q : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1q_pos.le h1q_le1
      have hge := one_sub_mul_log_one_sub_ge hp_pos.le hp1
      nlinarith
  nlinarith

/-- Binary `klBits` lower bound for a steep bit (`4 * r b ≤ q b`):
`(q b).toReal / 2 ≤ klBits q r`. -/
theorem klBits_bool_ge_half_of_four_mul {q r : PMF Bool} (hsupp : q.support ⊆ r.support)
    {b : Bool} (h4 : 4 * (r b).toReal ≤ (q b).toReal) :
    (q b).toReal / 2 ≤ klBits q r := by
  by_cases hqb : (q b).toReal = 0
  · rw [hqb, zero_div]
    exact klBits_nonneg hsupp
  · have hq_pos : 0 < (q b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqb)
    have hqb_supp : b ∈ q.support := by
      rw [PMF.mem_support_iff]; intro h0; simp [h0] at hqb
    have hrb_supp : b ∈ r.support := hsupp hqb_supp
    have hr_pos : 0 < (r b).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hrb_supp) (PMF.apply_ne_top _ _)
    have hsum_q : (q b).toReal + (q (!b)).toReal = 1 := by
      have h := PMF.sum_toReal q
      rw [Fintype.sum_bool] at h
      cases b <;> simpa [add_comm] using h
    have hsum_r : (r b).toReal + (r (!b)).toReal = 1 := by
      have h := PMF.sum_toReal r
      rw [Fintype.sum_bool] at h
      cases b <;> simpa [add_comm] using h
    have hq_le1 : (q b).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := q (!b))]
    have hq_not : (q (!b)).toReal = 1 - (q b).toReal := by linarith
    have hr_not : (r (!b)).toReal = 1 - (r b).toReal := by linarith
    have hsum_eq :
        ∑ x : Bool, (q x).toReal * Real.log ((q x).toReal / (r x).toReal) =
          (q b).toReal * Real.log ((q b).toReal / (r b).toReal) +
          (1 - (q b).toReal) * Real.log ((1 - (q b).toReal) / (1 - (r b).toReal)) := by
      rw [Fintype.sum_bool]
      cases b
      · simp only [Bool.not_false] at hq_not hr_not
        rw [hq_not, hr_not]; ring
      · simp only [Bool.not_true] at hq_not hr_not
        rw [hq_not, hr_not]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [klBits_eq]
    rw [hsum_eq, le_div_iff₀ hlog2_pos]
    have hbin := binary_kl_lower_of_four_mul hq_le1 hr_pos h4
    linarith

/-- Data processing inequality for `klBits` on finite PMFs. -/
theorem klBits_map_le {α β : Type*} [Fintype α] [Fintype β] {P Q : PMF α}
    (hsupp : P.support ⊆ Q.support) (f : α → β) :
    klBits (P.map f) (Q.map f) ≤ klBits P Q := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  have hsupp_map : (P.map f).support ⊆ (Q.map f).support := by
    intro b hb
    rw [PMF.mem_support_map_iff] at hb ⊢
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, hsupp ha, rfl⟩
  have hdp := PMF.klDiv_toMeasure_map_le P Q f
  have hne : InformationTheory.klDiv P.toMeasure Q.toMeasure ≠ ⊤ :=
    (PMF.klDiv_toMeasure_ne_top_iff).mpr hsupp
  have hreal := ENNReal.toReal_mono hne hdp
  rw [PMF.toReal_klDiv_toMeasure hsupp_map, PMF.toReal_klDiv_toMeasure hsupp] at hreal
  rw [klBits_eq]
  exact div_le_div_of_nonneg_right hreal (Real.log_pos (by norm_num)).le

/-- Event-level data-processing KL lower bound: if `P.support ⊆ Q.support` and
`4 * Q(E) ≤ P(E)`, then `P(E) / 2 ≤ klBits P Q`. -/
theorem klBits_event_ge_half_of_four_mul {α : Type*} [Fintype α]
    {P Q : PMF α} (hsupp : P.support ⊆ Q.support) (E : Finset α)
    (h4 : 4 * (∑ a ∈ E, (Q a).toReal) ≤ ∑ a ∈ E, (P a).toReal) :
    (∑ a ∈ E, (P a).toReal) / 2 ≤ klBits P Q := by
  classical
  let ind : α → Bool := fun a => decide (a ∈ E)
  have hmap_eval : ∀ R : PMF α, ((R.map ind) true).toReal = ∑ a ∈ E, (R a).toReal := by
    intro R
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    trans ∑ x : α, if x ∈ E then (R x).toReal else 0
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ E <;> simp [ind, hx]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsupp_map : (P.map ind).support ⊆ (Q.map ind).support := by
    intro b hb
    rw [PMF.mem_support_map_iff] at hb ⊢
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, hsupp ha, rfl⟩
  have hbin := klBits_bool_ge_half_of_four_mul hsupp_map (b := true)
    (by rwa [hmap_eval P, hmap_eval Q])
  rw [hmap_eval P] at hbin
  exact hbin.trans (klBits_map_le hsupp ind)

/-- Threshold-`ε` clipping of a binary PMF `q`: snaps probabilities `≤ ε` to `0`. -/
@[expose] def clipBit (ε : ℝ) (q : PMF Bool) : PMF Bool :=
  if (q false).toReal ≤ ε then PMF.pure true
  else if (q true).toReal ≤ ε then PMF.pure false
  else q

theorem clipBit_support_subset {ε : ℝ} (hε : ε < 1 / 2) (q : PMF Bool) :
    (clipBit ε q).support ⊆ q.support := by
  have hsum : (q false).toReal + (q true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal q
  unfold clipBit
  split_ifs with hf ht
  · intro b hb
    rw [PMF.mem_support_pure_iff] at hb; subst hb
    rw [PMF.mem_support_iff]; intro h0
    simp only [h0, ENNReal.toReal_zero, add_zero] at hsum; linarith
  · intro b hb
    rw [PMF.mem_support_pure_iff] at hb; subst hb
    rw [PMF.mem_support_iff]; intro h0
    simp only [h0, ENNReal.toReal_zero, zero_add] at hsum; linarith
  · exact Set.Subset.refl _

theorem clipBit_zero_or_gt {ε : ℝ} (hε : ε < 1 / 2) (q : PMF Bool) (b : Bool) :
    (clipBit ε q b).toReal = 0 ∨ ε < (clipBit ε q b).toReal := by
  unfold clipBit
  split_ifs with hf ht
  · cases b
    · left; simp
    · right; simp; linarith
  · cases b
    · right; simp; linarith
    · left; simp
  · right
    cases b
    · exact lt_of_not_ge hf
    · exact lt_of_not_ge ht

theorem dist_clipBit_le {ε : ℝ} (hε0 : 0 ≤ ε) (q : PMF Bool) :
    dist (clipBit ε q) q ≤ ε := by
  have hsum : (q false).toReal + (q true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal q
  unfold clipBit
  split_ifs with hf ht
  · rw [PMF.dist_eq, Fintype.sum_bool]
    have hq0 : 0 ≤ (q false).toReal := ENNReal.toReal_nonneg
    have h1 : (1 : ℝ) - (q true).toReal = (q false).toReal := by linarith
    simp only [PMF.pure_apply, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_one,
      ENNReal.toReal_zero, zero_sub, abs_neg, h1, abs_of_nonneg hq0]
    linarith
  · rw [PMF.dist_eq, Fintype.sum_bool]
    have hq0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
    have h1 : (1 : ℝ) - (q false).toReal = (q true).toReal := by linarith
    simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, ENNReal.toReal_one,
      ENNReal.toReal_zero, zero_sub, abs_neg, h1, abs_of_nonneg hq0]
    linarith
  · rw [dist_self]; exact hε0

/-- KL distortion bound for `clipBit`: for `0 ≤ ε ≤ 1 / 4` and `q.support ⊆ r.support`,
`klBits (clipBit ε q) r ≤ 2 * klBits q r + 10 * √ε`. -/
theorem klBits_clipBit_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {q r : PMF Bool}
    (hsupp : q.support ⊆ r.support) :
    klBits (clipBit ε q) r ≤ 2 * klBits q r + 10 * Real.sqrt ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hsum_q : (q false).toReal + (q true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal q
  have hsum_r : (r false).toReal + (r true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal r
  have hclip_case : ∀ b : Bool, (q (!b)).toReal ≤ ε →
      klBits (PMF.pure b) r ≤ 2 * klBits q r + 10 * Real.sqrt ε := by
    intro b hsmall
    have hqb_ge : 1 / 2 ≤ (q b).toReal := by
      have : (q b).toReal + (q (!b)).toReal = 1 := by
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      linarith
    have hqb_pos : 0 < (q b).toReal := by linarith
    have hrb_pos : 0 < (r b).toReal := by
      have hmem : b ∈ q.support := by
        rw [PMF.mem_support_iff]; intro h0; simp [h0] at hqb_pos
      exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (hsupp hmem)) (PMF.apply_ne_top _ _)
    have hrb_le1 : (r b).toReal ≤ 1 := by
      have : (r b).toReal + (r (!b)).toReal = 1 := by
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      linarith [ENNReal.toReal_nonneg (a := r (!b))]
    have hpure_kl : klBits (PMF.pure b) r = -Real.log (r b).toReal / Real.log 2 := by
      rw [klBits_eq]
      rw [Fintype.sum_bool]
      cases b <;> simp [Real.log_inv, neg_div]
    have hterm_b : (q b).toReal * Real.log ((q b).toReal / (r b).toReal) ≥
        -((q (!b)).toReal) + (1 / 2) * (-Real.log (r b).toReal) := by
      rw [Real.log_div hqb_pos.ne' hrb_pos.ne', mul_sub]
      have h1 : (q b).toReal = 1 - (q (!b)).toReal := by
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      have hge1 : -((q (!b)).toReal) ≤ (q b).toReal * Real.log (q b).toReal := by
        rw [h1]
        exact one_sub_mul_log_one_sub_ge ENNReal.toReal_nonneg (by linarith)
      have hlogrb : Real.log (r b).toReal ≤ 0 := Real.log_nonpos hrb_pos.le hrb_le1
      nlinarith
    have hterm_nb : -2 * Real.sqrt ε ≤
        (q (!b)).toReal * Real.log ((q (!b)).toReal / (r (!b)).toReal) := by
      by_cases h0 : (q (!b)).toReal = 0
      · rw [h0, zero_mul]; linarith [Real.sqrt_nonneg ε]
      · have hqnb_pos : 0 < (q (!b)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
        have hmem : (!b) ∈ q.support := by
          rw [PMF.mem_support_iff]; intro hz; simp [hz] at h0
        have hrnb_pos : 0 < (r (!b)).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (hsupp hmem)) (PMF.apply_ne_top _ _)
        have hrnb_le1 : (r (!b)).toReal ≤ 1 := by
          have : (r b).toReal + (r (!b)).toReal = 1 := by
            cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
          linarith [ENNReal.toReal_nonneg (a := r b)]
        rw [Real.log_div hqnb_pos.ne' hrnb_pos.ne', mul_sub]
        have hlogr : Real.log (r (!b)).toReal ≤ 0 := Real.log_nonpos hrnb_pos.le hrnb_le1
        have hsq := neg_mul_log_le_two_sqrt hqnb_pos.le
        have hsq_mono : Real.sqrt (q (!b)).toReal ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsmall
        nlinarith
    have hsum_ge : (1 / 2) * (-Real.log (r b).toReal) - 3 * Real.sqrt ε ≤
        ∑ x : Bool, (q x).toReal * Real.log ((q x).toReal / (r x).toReal) := by
      have hsq_le : (q (!b)).toReal ≤ Real.sqrt ε := by
        have hle1 : ε ≤ 1 := by linarith
        have heq : ε ≤ Real.sqrt ε := by
          calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0).symm
            _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by nlinarith)
        linarith
      rw [Fintype.sum_bool]
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hterm_b hterm_nb hsq_le <;> linarith
    rw [hpure_kl]
    rw [klBits_eq]
    have h6 : 6 * Real.sqrt ε / Real.log 2 ≤ 10 * Real.sqrt ε := by
      rw [div_le_iff₀ hlog2_pos]
      have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
      nlinarith
    have h6' : 2 * (3 * Real.sqrt ε / Real.log 2) = 6 * Real.sqrt ε / Real.log 2 := by ring
    have hdiv := div_le_div_of_nonneg_right hsum_ge hlog2_pos.le
    rw [sub_div, mul_div_assoc] at hdiv
    linarith
  unfold clipBit
  split_ifs with hf ht
  · exact hclip_case true (by simpa using hf)
  · exact hclip_case false (by simpa using ht)
  · have hnn : 0 ≤ klBits q r := klBits_nonneg hsupp
    have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    linarith

/-- Triangle bound for `PMF.bind`:
`dist (p₁.bind f₁) (p₂.bind f₂) ≤ dist p₁ p₂ + ∑ a, (p₁ a).toReal * dist (f₁ a) (f₂ a)`. -/
theorem dist_bind_triangle {α β : Type*} [Fintype α] [Fintype β]
    (p₁ p₂ : PMF α) (f₁ f₂ : α → PMF β) :
    dist (p₁.bind f₁) (p₂.bind f₂) ≤
      dist p₁ p₂ + ∑ a : α, (p₁ a).toReal * dist (f₁ a) (f₂ a) := by
  have h1 : dist (p₁.bind f₁) (p₁.bind f₂) ≤ ∑ a : α, (p₁ a).toReal * dist (f₁ a) (f₂ a) := by
    have hpair := PMF.dist_bind_pair p₁ f₁ f₂
    have hmap := PMF.dist_map_le (p₁.bind fun a => (f₁ a).map (a, ·))
      (p₁.bind fun a => (f₂ a).map (a, ·)) Prod.snd
    have hL : (p₁.bind fun a => (f₁ a).map (a, ·)).map Prod.snd = p₁.bind f₁ := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext a; exact PMF.map_id (f₁ a)
    have hR : (p₁.bind fun a => (f₂ a).map (a, ·)).map Prod.snd = p₁.bind f₂ := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      congr 1; funext a; exact PMF.map_id (f₂ a)
    rw [hL, hR] at hmap
    linarith
  have h2 : dist (p₁.bind f₂) (p₂.bind f₂) ≤ dist p₁ p₂ := PMF.dist_bind_le p₁ p₂ f₂
  linarith [dist_triangle (p₁.bind f₁) (p₁.bind f₂) (p₂.bind f₂)]

/-- Support of `condDist D f a` is always contained in `D.support`. -/
theorem condDist_support_subset_all {Ω β : Type*} (D : PMF Ω) (f : Ω → β) (a : β) :
    (condDist D f a).support ⊆ D.support := by
  by_cases ha : a ∈ (D.map f).support
  · exact condDist_support_subset D f ha
  · rw [condDist_eq_conditionalSnd]
    have ha' : a ∉ ((D.map fun ω => (f ω, ω)).map Prod.fst).support := by
      rw [PMF.map_comp]; exact ha
    rw [conditionalSnd_of_notMem_support _ ha', PMF.map_comp]
    simp

/-- Pushing a `condDist` marginal forward preserves support inclusion into the full marginal. -/
theorem condDist_map_support_subset {Ω α β : Type*} (D : PMF Ω) (f : Ω → β) (g : Ω → α) (a : β) :
    ((condDist D f a).map g).support ⊆ (D.map g).support := by
  intro x hx
  rw [PMF.mem_support_map_iff] at hx ⊢
  obtain ⟨ω, hω, rfl⟩ := hx
  exact ⟨ω, condDist_support_subset_all D f a hω, rfl⟩

end BinaryKLAndClip

/-! ### 2. Step-clipped simulator `simClip` and KL-truncated simulator `simTrunc` -/

section SimClipAndTrunc

variable {X Y : Type*}

/-- Step-clipped simulated transcript: clips each Alice/Bob bit distribution with `clipBit ε`. -/
@[expose] def simClip {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → X → Y → PMF (ProtocolLeaf p)
  | .output _, _, _, _, _, _ => PMF.pure .here
  | .alice s p₀ p₁, D_u, j, ε, x, y =>
      (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)).bind fun b =>
        if b then
          (simClip p₁ (condDist D_u (fun ω => s ω.1) true) j ε x y).map .aliceTrue
        else
          (simClip p₀ (condDist D_u (fun ω => s ω.1) false) j ε x y).map .aliceFalse
  | .bob s p₀ p₁, D_u, j, ε, x, y =>
      (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)).bind fun b =>
        if b then
          (simClip p₁ (condDist D_u (fun ω => s ω.2) true) j ε x y).map .bobTrue
        else
          (simClip p₀ (condDist D_u (fun ω => s ω.2) false) j ε x y).map .bobFalse

theorem dist_simClip_simTranscript_le {n : ℕ} {O : Type*}
    (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (x : X) (y : Y) :
    dist (simClip p D_u j ε x y) (simTranscript p D_u j x y) ≤ (p.depth : ℝ) * ε := by
  induction p generalizing D_u with
  | output _ => simp [simClip, Protocol.depth]
  | alice s p₀ p₁ ih₀ ih₁ =>
    unfold simClip; rw [simTranscript_alice]
    let stepClip : Bool → PMF (ProtocolLeaf (Protocol.alice s p₀ p₁)) := fun b =>
      if b then
        (simClip p₁ (condDist D_u (fun ω => s ω.1) true) j ε x y).map
          (ProtocolLeaf.aliceTrue (s := s))
      else
        (simClip p₀ (condDist D_u (fun ω => s ω.1) false) j ε x y).map
          (ProtocolLeaf.aliceFalse (s := s))
    let stepSim : Bool → PMF (ProtocolLeaf (Protocol.alice s p₀ p₁)) := fun b =>
      if b then
        (simTranscript p₁ (condDist D_u (fun ω => s ω.1) true) j x y).map
          (ProtocolLeaf.aliceTrue (s := s))
      else
        (simTranscript p₀ (condDist D_u (fun ω => s ω.1) false) j x y).map
          (ProtocolLeaf.aliceFalse (s := s))
    have htri := dist_bind_triangle
      (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1))
      ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) stepClip stepSim
    have hstep := dist_clipBit_le hε0 ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)
    have hmax : ∀ b : Bool, dist (stepClip b) (stepSim b) ≤
        ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by
      intro b; cases b
      · simp only [stepClip, stepSim, Bool.false_eq_true, ↓reduceIte]
        have h1 := PMF.dist_map_le (simClip p₀ (condDist D_u (fun ω => s ω.1) false) j ε x y)
          (simTranscript p₀ (condDist D_u (fun ω => s ω.1) false) j x y)
          (ProtocolLeaf.aliceFalse (s := s) (p₁ := p₁))
        have h2 := ih₀ (condDist D_u (fun ω => s ω.1) false)
        have h3 : (p₀.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by exact_mod_cast le_max_left _ _
        nlinarith
      · simp only [stepClip, stepSim, ↓reduceIte]
        have h1 := PMF.dist_map_le (simClip p₁ (condDist D_u (fun ω => s ω.1) true) j ε x y)
          (simTranscript p₁ (condDist D_u (fun ω => s ω.1) true) j x y)
          (ProtocolLeaf.aliceTrue (s := s) (p₀ := p₀))
        have h2 := ih₁ (condDist D_u (fun ω => s ω.1) true)
        have h3 : (p₁.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by exact_mod_cast le_max_right _ _
        nlinarith
    have hsum_le :
        ∑ b : Bool,
          (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) b).toReal *
            dist (stepClip b) (stepSim b) ≤
          ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by
      calc _ ≤ ∑ b : Bool,
              (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) b).toReal *
                (((max p₀.depth p₁.depth : ℕ) : ℝ) * ε) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmax b) ENNReal.toReal_nonneg
        _ = (∑ b : Bool,
              (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1) b).toReal) *
              (((max p₀.depth p₁.depth : ℕ) : ℝ) * ε) := (Finset.sum_mul _ _ _).symm
        _ = ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by rw [PMF.sum_toReal, one_mul]
    have hdep : ((Protocol.alice s p₀ p₁).depth : ℝ) = ((max p₀.depth p₁.depth : ℕ) : ℝ) + 1 := by
      simp [Protocol.depth]
    change dist ((clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)).bind stepClip)
        (((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1).bind stepSim) ≤ _
    rw [hdep]
    linarith
  | bob s p₀ p₁ ih₀ ih₁ =>
    unfold simClip; rw [simTranscript_bob]
    let stepClip : Bool → PMF (ProtocolLeaf (Protocol.bob s p₀ p₁)) := fun b =>
      if b then
        (simClip p₁ (condDist D_u (fun ω => s ω.2) true) j ε x y).map
          (ProtocolLeaf.bobTrue (s := s))
      else
        (simClip p₀ (condDist D_u (fun ω => s ω.2) false) j ε x y).map
          (ProtocolLeaf.bobFalse (s := s))
    let stepSim : Bool → PMF (ProtocolLeaf (Protocol.bob s p₀ p₁)) := fun b =>
      if b then
        (simTranscript p₁ (condDist D_u (fun ω => s ω.2) true) j x y).map
          (ProtocolLeaf.bobTrue (s := s))
      else
        (simTranscript p₀ (condDist D_u (fun ω => s ω.2) false) j x y).map
          (ProtocolLeaf.bobFalse (s := s))
    have htri := dist_bind_triangle
      (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2))
      ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) stepClip stepSim
    have hstep := dist_clipBit_le hε0 ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)
    have hmax : ∀ b : Bool, dist (stepClip b) (stepSim b) ≤
        ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by
      intro b; cases b
      · simp only [stepClip, stepSim, Bool.false_eq_true, ↓reduceIte]
        have h1 := PMF.dist_map_le (simClip p₀ (condDist D_u (fun ω => s ω.2) false) j ε x y)
          (simTranscript p₀ (condDist D_u (fun ω => s ω.2) false) j x y)
          (ProtocolLeaf.bobFalse (s := s) (p₁ := p₁))
        have h2 := ih₀ (condDist D_u (fun ω => s ω.2) false)
        have h3 : (p₀.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by exact_mod_cast le_max_left _ _
        nlinarith
      · simp only [stepClip, stepSim, ↓reduceIte]
        have h1 := PMF.dist_map_le (simClip p₁ (condDist D_u (fun ω => s ω.2) true) j ε x y)
          (simTranscript p₁ (condDist D_u (fun ω => s ω.2) true) j x y)
          (ProtocolLeaf.bobTrue (s := s) (p₀ := p₀))
        have h2 := ih₁ (condDist D_u (fun ω => s ω.2) true)
        have h3 : (p₁.depth : ℝ) ≤ (max p₀.depth p₁.depth : ℕ) := by exact_mod_cast le_max_right _ _
        nlinarith
    have hsum_le :
        ∑ b : Bool,
          (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) b).toReal *
            dist (stepClip b) (stepSim b) ≤
          ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by
      calc _ ≤ ∑ b : Bool,
              (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) b).toReal *
                (((max p₀.depth p₁.depth : ℕ) : ℝ) * ε) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmax b) ENNReal.toReal_nonneg
        _ = (∑ b : Bool,
              (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2) b).toReal) *
              (((max p₀.depth p₁.depth : ℕ) : ℝ) * ε) := (Finset.sum_mul _ _ _).symm
        _ = ((max p₀.depth p₁.depth : ℕ) : ℝ) * ε := by rw [PMF.sum_toReal, one_mul]
    have hdep : ((Protocol.bob s p₀ p₁).depth : ℝ) = ((max p₀.depth p₁.depth : ℕ) : ℝ) + 1 := by
      simp [Protocol.depth]
    change dist ((clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)).bind stepClip)
        (((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2).bind stepSim) ≤ _
    rw [hdep]
    linarith

/-- Alice-only clipped pathwise KL along leaf `l`. -/
@[expose] def pathKLClipA {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → X → ProtocolLeaf p → ℝ
  | .output _, _, _, _, _, .here => 0
  | .alice s p₀ _, D_u, j, ε, x, .aliceFalse l =>
      klBits (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1))
          (D_u.map fun ω => s ω.1) +
        pathKLClipA p₀ (condDist D_u (fun ω => s ω.1) false) j ε x l
  | .alice s _ p₁, D_u, j, ε, x, .aliceTrue l =>
      klBits (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1))
          (D_u.map fun ω => s ω.1) +
        pathKLClipA p₁ (condDist D_u (fun ω => s ω.1) true) j ε x l
  | .bob s p₀ _, D_u, j, ε, x, .bobFalse l =>
      pathKLClipA p₀ (condDist D_u (fun ω => s ω.2) false) j ε x l
  | .bob s _ p₁, D_u, j, ε, x, .bobTrue l =>
      pathKLClipA p₁ (condDist D_u (fun ω => s ω.2) true) j ε x l

/-- Bob-only clipped pathwise KL along leaf `l`. -/
@[expose] def pathKLClipB {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → Y → ProtocolLeaf p → ℝ
  | .output _, _, _, _, _, .here => 0
  | .alice s p₀ _, D_u, j, ε, y, .aliceFalse l =>
      pathKLClipB p₀ (condDist D_u (fun ω => s ω.1) false) j ε y l
  | .alice s _ p₁, D_u, j, ε, y, .aliceTrue l =>
      pathKLClipB p₁ (condDist D_u (fun ω => s ω.1) true) j ε y l
  | .bob s p₀ _, D_u, j, ε, y, .bobFalse l =>
      klBits (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2))
          (D_u.map fun ω => s ω.2) +
        pathKLClipB p₀ (condDist D_u (fun ω => s ω.2) false) j ε y l
  | .bob s _ p₁, D_u, j, ε, y, .bobTrue l =>
      klBits (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2))
          (D_u.map fun ω => s ω.2) +
        pathKLClipB p₁ (condDist D_u (fun ω => s ω.2) true) j ε y l

theorem pathKLClipA_nonneg {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (x : X) (l : ProtocolLeaf p) :
    0 ≤ pathKLClipA p D_u j ε x l := by
  induction p generalizing D_u with
  | output _ => cases l; exact le_rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hstep : 0 ≤ klBits (clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1))
        (D_u.map fun ω => s ω.1) :=
      klBits_nonneg ((clipBit_support_subset hε _).trans (condDist_map_support_subset D_u _ _ _))
    cases l with
    | aliceFalse l₀ =>
      simp only [pathKLClipA]; linarith [ih₀ (condDist D_u (fun ω => s ω.1) false) l₀]
    | aliceTrue l₁ =>
      simp only [pathKLClipA]; linarith [ih₁ (condDist D_u (fun ω => s ω.1) true) l₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    cases l with
    | bobFalse l₀ => exact ih₀ (condDist D_u (fun ω => s ω.2) false) l₀
    | bobTrue l₁ => exact ih₁ (condDist D_u (fun ω => s ω.2) true) l₁

theorem pathKLClipB_nonneg {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (y : Y) (l : ProtocolLeaf p) :
    0 ≤ pathKLClipB p D_u j ε y l := by
  induction p generalizing D_u with
  | output _ => cases l; exact le_rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    cases l with
    | aliceFalse l₀ => exact ih₀ (condDist D_u (fun ω => s ω.1) false) l₀
    | aliceTrue l₁ => exact ih₁ (condDist D_u (fun ω => s ω.1) true) l₁
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hstep : 0 ≤ klBits (clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2))
        (D_u.map fun ω => s ω.2) :=
      klBits_nonneg ((clipBit_support_subset hε _).trans (condDist_map_support_subset D_u _ _ _))
    cases l with
    | bobFalse l₀ =>
      simp only [pathKLClipB]; linarith [ih₀ (condDist D_u (fun ω => s ω.2) false) l₀]
    | bobTrue l₁ =>
      simp only [pathKLClipB]; linarith [ih₁ (condDist D_u (fun ω => s ω.2) true) l₁]

/-- Pointwise clipped pathwise KL bound against `pathKL`. -/
theorem pathKLClip_le {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (x : X) (y : Y) (l : ProtocolLeaf p) :
    pathKLClipA p D_u j ε x l + pathKLClipB p D_u j ε y l ≤
      2 * pathKL p D_u j x y l + (p.depth : ℝ) * (10 * Real.sqrt ε) := by
  have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  induction p generalizing D_u with
  | output _ => cases l; simp [pathKLClipA, pathKLClipB, Protocol.depth]
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hstep := klBits_clipBit_le hε0 hε (condDist_map_support_subset D_u (fun ω => ω.1 j)
      (fun ω => s ω.1) x)
    cases l with
    | aliceFalse l₀ =>
      have hrec := ih₀ (condDist D_u (fun ω => s ω.1) false) l₀
      have hdep : (p₀.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_left _ _)
      simp only [pathKLClipA, pathKLClipB, pathKL_aliceFalse]
      nlinarith
    | aliceTrue l₁ =>
      have hrec := ih₁ (condDist D_u (fun ω => s ω.1) true) l₁
      have hdep : (p₁.depth : ℝ) + 1 ≤ ((Protocol.alice s p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_right _ _)
      simp only [pathKLClipA, pathKLClipB, pathKL_aliceTrue]
      nlinarith
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hstep := klBits_clipBit_le hε0 hε (condDist_map_support_subset D_u (fun ω => ω.2 j)
      (fun ω => s ω.2) y)
    cases l with
    | bobFalse l₀ =>
      have hrec := ih₀ (condDist D_u (fun ω => s ω.2) false) l₀
      have hdep : (p₀.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_left _ _)
      simp only [pathKLClipA, pathKLClipB, pathKL_bobFalse]
      nlinarith
    | bobTrue l₁ =>
      have hrec := ih₁ (condDist D_u (fun ω => s ω.2) true) l₁
      have hdep : (p₁.depth : ℝ) + 1 ≤ ((Protocol.bob s p₀ p₁).depth : ℝ) := by
        simp only [Protocol.depth]; exact_mod_cast Nat.succ_le_succ (le_max_right _ _)
      simp only [pathKLClipA, pathKLClipB, pathKL_bobTrue]
      nlinarith

/-- Step-clipped and cumulative-KL-truncated simulator: whenever Alice's (resp. Bob's) accumulated
clipped KL would exceed `K_max`, that player falls back to the public bit distribution `r_v`. -/
@[expose] def simTrunc {n : ℕ} {O : Type*} :
    (p : Protocol (Fin n → X) (Fin n → Y) O) →
    PMF ((Fin n → X) × (Fin n → Y)) → Fin n → ℝ → ℝ → X → Y → ℝ → ℝ → PMF (ProtocolLeaf p)
  | .output _, _, _, _, _, _, _, _, _ => PMF.pure .here
  | .alice s p₀ p₁, D_u, j, ε, K_max, x, y, kA, kB =>
      let r := D_u.map fun ω => s ω.1
      let q' := clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)
      let d := klBits q' r
      let q'' := if kA + d ≤ K_max then q' else r
      let kA' := if kA + d ≤ K_max then kA + d else kA
      q''.bind fun b =>
        if b then
          (simTrunc p₁ (condDist D_u (fun ω => s ω.1) true) j ε K_max x y kA' kB).map .aliceTrue
        else
          (simTrunc p₀ (condDist D_u (fun ω => s ω.1) false) j ε K_max x y kA' kB).map .aliceFalse
  | .bob s p₀ p₁, D_u, j, ε, K_max, x, y, kA, kB =>
      let r := D_u.map fun ω => s ω.2
      let q' := clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)
      let d := klBits q' r
      let q'' := if kB + d ≤ K_max then q' else r
      let kB' := if kB + d ≤ K_max then kB + d else kB
      q''.bind fun b =>
        if b then
          (simTrunc p₁ (condDist D_u (fun ω => s ω.2) true) j ε K_max x y kA kB').map .bobTrue
        else
          (simTrunc p₀ (condDist D_u (fun ω => s ω.2) false) j ε K_max x y kA kB').map .bobFalse

@[simp]
theorem simTrunc_output {n : ℕ} {O : Type*} (z : O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y)
    (kA kB : ℝ) :
    simTrunc (.output z) D_u j ε K_max x y kA kB = PMF.pure .here := rfl

theorem simTrunc_alice {n : ℕ} {O : Type*} (s : (Fin n → X) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (kA kB : ℝ) :
    simTrunc (.alice s p₀ p₁) D_u j ε K_max x y kA kB =
      let r := D_u.map fun ω => s ω.1
      let q' := clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)
      let d := klBits q' r
      let q'' := if kA + d ≤ K_max then q' else r
      let kA' := if kA + d ≤ K_max then kA + d else kA
      q''.bind fun b =>
        if b then
          (simTrunc p₁ (condDist D_u (fun ω => s ω.1) true) j ε K_max x y kA' kB).map .aliceTrue
        else
          (simTrunc p₀ (condDist D_u (fun ω => s ω.1) false) j ε K_max x y kA' kB).map
            .aliceFalse := rfl

theorem simTrunc_bob {n : ℕ} {O : Type*} (s : (Fin n → Y) → Bool)
    (p₀ p₁ : Protocol (Fin n → X) (Fin n → Y) O) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (ε K_max : ℝ) (x : X) (y : Y) (kA kB : ℝ) :
    simTrunc (.bob s p₀ p₁) D_u j ε K_max x y kA kB =
      let r := D_u.map fun ω => s ω.2
      let q' := clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)
      let d := klBits q' r
      let q'' := if kB + d ≤ K_max then q' else r
      let kB' := if kB + d ≤ K_max then kB + d else kB
      q''.bind fun b =>
        if b then
          (simTrunc p₁ (condDist D_u (fun ω => s ω.2) true) j ε K_max x y kA kB').map .bobTrue
        else
          (simTrunc p₀ (condDist D_u (fun ω => s ω.2) false) j ε K_max x y kA kB').map
            .bobFalse := rfl

theorem simTrunc_eq_simClip_of_le {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε K_max : ℝ} (hε : ε < 1 / 2)
    (x : X) (y : Y) {kA kB : ℝ} {l : ProtocolLeaf p}
    (hA : kA + pathKLClipA p D_u j ε x l ≤ K_max)
    (hB : kB + pathKLClipB p D_u j ε y l ≤ K_max) :
    simTrunc p D_u j ε K_max x y kA kB l = simClip p D_u j ε x y l := by
  induction p generalizing D_u kA kB with
  | output _ => cases l; rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    set r := D_u.map fun ω => s ω.1
    set q' := clipBit ε ((condDist D_u (fun ω => ω.1 j) x).map fun ω => s ω.1)
    set d := klBits q' r
    cases l with
    | aliceFalse l₀ =>
      have hrem_nn := pathKLClipA_nonneg p₀ (condDist D_u (fun ω => s ω.1) false) j hε x l₀
      simp only [pathKLClipA] at hA
      have hok : kA + d ≤ K_max := by linarith
      have hA' : (kA + d) + pathKLClipA p₀ (condDist D_u (fun ω => s ω.1) false) j ε x l₀ ≤
          K_max := by linarith
      have hB' : kB + pathKLClipB p₀ (condDist D_u (fun ω => s ω.1) false) j ε y l₀ ≤ K_max := hB
      dsimp only [d, q', r] at hok
      simp only [simTrunc, simClip, hok, ↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        Bool.false_eq_true, PMF.map_apply]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by simp only [reduceCtorEq, ↓reduceIte]
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = l₀
        · subst ha
          simp only [↓reduceIte]
          exact ih₀ (condDist D_u (fun ω => s ω.1) false) hA' hB'
        · simp only [ProtocolLeaf.aliceFalse.injEq, Ne.symm ha, ↓reduceIte]
    | aliceTrue l₁ =>
      have hrem_nn := pathKLClipA_nonneg p₁ (condDist D_u (fun ω => s ω.1) true) j hε x l₁
      simp only [pathKLClipA] at hA
      have hok : kA + d ≤ K_max := by linarith
      have hA' : (kA + d) + pathKLClipA p₁ (condDist D_u (fun ω => s ω.1) true) j ε x l₁ ≤
          K_max := by linarith
      have hB' : kB + pathKLClipB p₁ (condDist D_u (fun ω => s ω.1) true) j ε y l₁ ≤ K_max := hB
      dsimp only [d, q', r] at hok
      simp only [simTrunc, simClip, hok, ↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        Bool.false_eq_true, PMF.map_apply]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = l₁
        · subst ha
          simp only [↓reduceIte]
          exact ih₁ (condDist D_u (fun ω => s ω.1) true) hA' hB'
        · simp only [ProtocolLeaf.aliceTrue.injEq, Ne.symm ha, ↓reduceIte]
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by simp only [reduceCtorEq, ↓reduceIte]
  | bob s p₀ p₁ ih₀ ih₁ =>
    set r := D_u.map fun ω => s ω.2
    set q' := clipBit ε ((condDist D_u (fun ω => ω.2 j) y).map fun ω => s ω.2)
    set d := klBits q' r
    cases l with
    | bobFalse l₀ =>
      have hrem_nn := pathKLClipB_nonneg p₀ (condDist D_u (fun ω => s ω.2) false) j hε y l₀
      simp only [pathKLClipB] at hB
      have hok : kB + d ≤ K_max := by linarith
      have hB' : (kB + d) + pathKLClipB p₀ (condDist D_u (fun ω => s ω.2) false) j ε y l₀ ≤
          K_max := by linarith
      have hA' : kA + pathKLClipA p₀ (condDist D_u (fun ω => s ω.2) false) j ε x l₀ ≤ K_max := hA
      dsimp only [d, q', r] at hok
      simp only [simTrunc, simClip, hok, ↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        Bool.false_eq_true, PMF.map_apply]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by simp only [reduceCtorEq, ↓reduceIte]
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = l₀
        · subst ha
          simp only [↓reduceIte]
          exact ih₀ (condDist D_u (fun ω => s ω.2) false) hA' hB'
        · simp only [ProtocolLeaf.bobFalse.injEq, Ne.symm ha, ↓reduceIte]
    | bobTrue l₁ =>
      have hrem_nn := pathKLClipB_nonneg p₁ (condDist D_u (fun ω => s ω.2) true) j hε y l₁
      simp only [pathKLClipB] at hB
      have hok : kB + d ≤ K_max := by linarith
      have hB' : (kB + d) + pathKLClipB p₁ (condDist D_u (fun ω => s ω.2) true) j ε y l₁ ≤
          K_max := by linarith
      have hA' : kA + pathKLClipA p₁ (condDist D_u (fun ω => s ω.2) true) j ε x l₁ ≤ K_max := hA
      dsimp only [d, q', r] at hok
      simp only [simTrunc, simClip, hok, ↓reduceIte, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        Bool.false_eq_true, PMF.map_apply]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = l₁
        · subst ha
          simp only [↓reduceIte]
          exact ih₁ (condDist D_u (fun ω => s ω.2) true) hA' hB'
        · simp only [ProtocolLeaf.bobTrue.injEq, Ne.symm ha, ↓reduceIte]
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by simp only [reduceCtorEq, ↓reduceIte]

/-- Pointwise TV bound between `simTrunc` and `simClip` in terms of the tail of `pathKLClip`. -/
theorem dist_simTrunc_simClip_le {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D_u : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε K_max : ℝ} (hε : ε < 1 / 2)
    (x : X) (y : Y) :
    dist (simClip p D_u j ε x y) (simTrunc p D_u j ε K_max x y 0 0) ≤
      ∑ l : ProtocolLeaf p,
        if K_max < pathKLClipA p D_u j ε x l + pathKLClipB p D_u j ε y l then
          (simClip p D_u j ε x y l).toReal
        else 0 := by
  classical
  rw [PMF.dist_eq_sum_filter_lt, Finset.sum_filter]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with hlt hbad
  · linarith [ENNReal.toReal_nonneg (a := simTrunc p D_u j ε K_max x y 0 0 l)]
  · exfalso
    push Not at hbad
    have hAnn := pathKLClipA_nonneg p D_u j hε x l
    have hBnn := pathKLClipB_nonneg p D_u j hε y l
    have hEq := simTrunc_eq_simClip_of_le p D_u j hε x y (kA := 0) (kB := 0)
      (by linarith) (by linarith)
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end SimClipAndTrunc

end Papers.arxiv_2411_03296

end
