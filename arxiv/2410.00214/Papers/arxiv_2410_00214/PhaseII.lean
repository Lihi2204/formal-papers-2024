module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.FactorialAsymptotics
public import Papers.arxiv_2410_00214.LambertW

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase II Vanishing Limits, Stirling Expectation Asymptotics, and Phase I Divergence

Analytic threshold sequence asymptotics, Stirling expectation approximations `stirlingB`,
Phase II vanishing expectation limits, Phase I expectation divergence, and the factorial-ratio
divergence for Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`):

1. Threshold sequence asymptotics for `embedLowerSeq` and `embedUpperSeq`, gap dichotomy
   `embedUpperSeq C n - embedLowerSeq C n ∈ {1, 2}` eventually, Phase II embedding expectation
   limit `tendsto_descFactorial_mul_half_pow_embedUpperSeq`, and Phase I endpoint limit
   `tendsto_inv_pow_mul_two_pow_choose_embedLowerSeq`.
2. Stirling expectation approximation `stirlingB`, exact logarithmic identity `log_stirlingB_eq`
   and `neg_log_stirlingB_eq`, asymptotic equivalence `tendsto_partialIsoExpect_div_stirlingB`,
   Phase II limit `tendsto_partialIsoExpect_ceil_zero`, Phase I divergence
   `tendsto_partialIsoExpect_floor_atTop`, and factorial-ratio divergence
   `tendsto_factorial_div_pow_mul_rpow_floor_atTop`.

## Main declarations

- `tendsto_embedLowerSeq_div_logb`, `tendsto_embedLowerSeq_coe_atTop`,
  `tendsto_embedLowerSeq_atTop`, `isBigO_embedLowerSeq_log`, `tendsto_embedUpperSeq_div_logb`,
  `tendsto_embedUpperSeq_coe_atTop`, `tendsto_embedUpperSeq_atTop`, `isBigO_embedUpperSeq_log`
- `two_logb_sub_lt_embedLowerSeq`, `eventually_two_logb_sub_lt_embedLowerSeq`,
  `eventually_embedLowerSeq_le`, `eventually_two_logb_sub_one_lt_embedLowerSeq`,
  `eventually_embedLowerSeq_bounds`, `eventually_embedUpperSeq_sub_embedLowerSeq_mem`
- `tendsto_descFactorial_mul_half_pow_embedUpperSeq`,
  `tendsto_inv_pow_mul_two_pow_choose_embedLowerSeq`
- `stirlingB`, `stirlingB_def`, `stirlingB_pos`, `log_stirlingB_eq`, `neg_log_stirlingB_eq`,
  `tendsto_partialIsoExpect_div_stirlingB`
- `tendsto_stirlingB_ceil_zero`, `tendsto_partialIsoExpect_ceil_zero`,
  `tendsto_stirlingB_floor_atTop`, `tendsto_partialIsoExpect_floor_atTop`,
  `tendsto_factorial_div_pow_mul_rpow_floor_atTop`

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{Wrem}` (iii) (L474–476):
  `eventually_embedUpperSeq_sub_embedLowerSeq_mem`.
- `isomphasetr_arxivV2.tex` Sec. 3.1 (L742–758):
  `tendsto_descFactorial_mul_half_pow_embedUpperSeq`.
- `isomphasetr_arxivV2.tex` Sec. 3.2 (L1585–1643):
  `two_logb_sub_lt_embedLowerSeq`, `eventually_two_logb_sub_lt_embedLowerSeq`,
  `eventually_embedLowerSeq_le`, `tendsto_inv_pow_mul_two_pow_choose_embedLowerSeq`.
- `isomphasetr_arxivV2.tex` `\label{ENasymptlem}`, `\label{weealg}`
  (L1740–1794): `stirlingB`, `neg_log_stirlingB_eq`, `tendsto_partialIsoExpect_div_stirlingB`,
  `tendsto_stirlingB_ceil_zero`, `tendsto_partialIsoExpect_ceil_zero`.
- `isomphasetr_arxivV2.tex` `\label{Nb}` (L2678–2704):
  `tendsto_stirlingB_floor_atTop`, `tendsto_partialIsoExpect_floor_atTop`.
- `isomphasetr_arxivV2.tex` `\label{rlb}` (L3004–3034):
  `tendsto_factorial_div_pow_mul_rpow_floor_atTop`.

## Formalization Notes

In `arXiv:2410.00214v2` (`isomphasetr_arxivV2.tex`, lines 1585–1586 and 1608), the proof prose
writes `m = \lfloor 2 \log_2 n + 1 - C_n / \log n \rfloor \ge 2 \log_2 n` (and `m > 2 \log_2 n`).
For general `n` (such as `n = 2^k + 1` with `C_n = \sqrt{\log n}`, or `n = 2^k` for strict
inequality), the floor satisfies the exact lower bound `m > 2 \log_2 n - C_n / \log n`
(`two_logb_sub_lt_embedLowerSeq`), hence `m > 2 \log_2 n - 1` eventually
(`eventually_two_logb_sub_one_lt_embedLowerSeq`), which suffices for the geometric-tail bounds.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics
open scoped Nat Topology

/-! ### Elementary Helpers -/

private lemma cast_choose_two (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | k
  · simp
  · have hdesc : (k + 1).descFactorial 2 = 2 ! * (k + 1).choose 2 :=
      Nat.descFactorial_eq_factorial_mul_choose (k + 1) 2
    have htwo : (k + 1).descFactorial 2 = (k + 1) * k := by
      simp [Nat.descFactorial_succ, mul_comm]
    have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
      simpa [Nat.factorial] using hdesc.symm.trans htwo
    have hreal : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hsub]
    linarith

private lemma descFactorial_le_pow_nat (n m : ℕ) : n.descFactorial m ≤ n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n m) ih

private lemma tendsto_log_nat_atTop_aux :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_two_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have h := tendsto_log_nat_atTop_aux.const_mul_atTop hlog2
  refine h.congr fun n ↦ ?_
  rw [Real.logb, div_eq_inv_mul]

private lemma tendsto_exp_atTop_aux : Tendsto Real.exp atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_) tendsto_id
  dsimp [id]
  linarith [Real.add_one_le_exp x]

private lemma tendsto_exp_neg_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ Real.exp (-f n)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_exp_atTop_aux.comp hf)
  exact h.congr fun n ↦ (Real.exp_neg (f n)).symm

/-! ### 1. Embedding Threshold Sequence Asymptotics and Limits -/

section EmbedThresholds

private lemma tendsto_two_logb_add_one_sub_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 n + 1 - C n / Real.log n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) + 1) atTop atTop :=
    (tendsto_logb_two_nat_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  simpa [sub_eq_add_neg] using h1.atTop_add hC_div.neg

private lemma tendsto_two_logb_add_one_add_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 n + 1 + C n / Real.log n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ 2 * Real.logb 2 (n : ℝ) + 1) atTop atTop :=
    (tendsto_logb_two_nat_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  exact h1.atTop_add hC_div

/-- Pointwise strict lower bound `2 \log_2 n - C_n / \log n < m_-(n)`. -/
theorem two_logb_sub_lt_embedLowerSeq (C : ℕ → ℝ) (n : ℕ) :
    2 * Real.logb 2 n - C n / Real.log n < (embedLowerSeq C n : ℝ) := by
  have h := Nat.lt_floor_add_one (2 * Real.logb 2 n + 1 - C n / Real.log n)
  rw [embedLowerSeq]
  linarith

/-- Eventual strict lower bound `2 \log_2 n - C_n / \log n < m_-(n)`. -/
theorem eventually_two_logb_sub_lt_embedLowerSeq (C : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.logb 2 n - C n / Real.log n < (embedLowerSeq C n : ℝ) :=
  Eventually.of_forall (two_logb_sub_lt_embedLowerSeq C)

/-- Eventual upper bound `m_-(n) \le 2 \log_2 n + 1 - C_n / \log n` when `C_n / \log n \to 0`. -/
theorem eventually_embedLowerSeq_le {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, (embedLowerSeq C n : ℝ) ≤ 2 * Real.logb 2 n + 1 - C n / Real.log n := by
  filter_upwards [(tendsto_two_logb_add_one_sub_atTop hC_div).eventually_ge_atTop 0] with n hnn
  exact Nat.floor_le hnn

/-- Eventual lower bound `2 \log_2 n - 1 < m_-(n)` when `C_n / \log n \to 0`. -/
theorem eventually_two_logb_sub_one_lt_embedLowerSeq {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.logb 2 n - 1 < (embedLowerSeq C n : ℝ) := by
  filter_upwards [hC_div.eventually (gt_mem_nhds zero_lt_one)] with n hlt
  linarith [two_logb_sub_lt_embedLowerSeq C n]

/-- Combined eventual sandwich bounds on `embedLowerSeq C n` when `C_n / \log n \to 0`. -/
theorem eventually_embedLowerSeq_bounds {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.logb 2 n - C n / Real.log n < (embedLowerSeq C n : ℝ) ∧
        (embedLowerSeq C n : ℝ) ≤ 2 * Real.logb 2 n + 1 - C n / Real.log n :=
  (eventually_two_logb_sub_lt_embedLowerSeq C).and (eventually_embedLowerSeq_le hC_div)

/-- `m_-(n) / \log_2 n \to 2` as `n \to \infty` when `C_n / \log n \to 0`. -/
theorem tendsto_embedLowerSeq_div_logb {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (embedLowerSeq C n : ℝ) / Real.logb 2 n) atTop (𝓝 2) := by
  have hCD : Tendsto (fun n : ℕ ↦ (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 0) :=
    hC_div.div_atTop tendsto_logb_two_nat_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.logb 2 n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_logb_two_nat_atTop
  have hlo : Tendsto (fun n : ℕ ↦ 2 - (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hCD
  have hhi : Tendsto (fun n : ℕ ↦
      2 + (1 : ℝ) / Real.logb 2 n - (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add h1).sub hCD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hpos
    have hlt := two_logb_sub_lt_embedLowerSeq C n
    rw [show 2 - (C n / Real.log n) / Real.logb 2 n =
        (2 * Real.logb 2 n - C n / Real.log n) / Real.logb 2 n by
      field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right hlt.le hpos.le
  · filter_upwards [eventually_embedLowerSeq_le hC_div,
      tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hle hpos
    rw [show 2 + (1 : ℝ) / Real.logb 2 n - (C n / Real.log n) / Real.logb 2 n =
        (2 * Real.logb 2 n + 1 - C n / Real.log n) / Real.logb 2 n by
      field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right hle hpos.le

/-- `(m_-(n) : \mathbb{R}) \to \infty` when `C_n / \log n \to 0`. -/
theorem tendsto_embedLowerSeq_coe_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (embedLowerSeq C n : ℝ)) atTop atTop := by
  refine ((tendsto_embedLowerSeq_div_logb hC_div).pos_mul_atTop two_pos
    tendsto_logb_two_nat_atTop).congr' ?_
  filter_upwards [tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hpos
  exact div_mul_cancel₀ _ hpos.ne'

/-- `m_-(n) \to \infty` in `\mathbb{N}` when `C_n / \log n \to 0`. -/
theorem tendsto_embedLowerSeq_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (embedLowerSeq C) atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_embedLowerSeq_coe_atTop hC_div)

/-- `m_-(n) = O(\log n)` when `C_n / \log n \to 0`. -/
theorem isBigO_embedLowerSeq_log {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (embedLowerSeq C n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlim : Tendsto (fun n : ℕ ↦ (embedLowerSeq C n : ℝ) / Real.log n)
      atTop (𝓝 (2 / Real.log 2)) := by
    have h := (tendsto_embedLowerSeq_div_logb hC_div).div_const (Real.log 2)
    refine h.congr fun n ↦ ?_
    rw [Real.logb]
    field_simp [hlog2]
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (2 / Real.log 2) hlim
  filter_upwards [tendsto_log_nat_atTop_aux.eventually_gt_atTop 0] with n hn h0
  exact absurd h0 hn.ne'

/-- `m_+(n) / \log_2 n \to 2` as `n \to \infty` when `C_n / \log n \to 0`. -/
theorem tendsto_embedUpperSeq_div_logb {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (embedUpperSeq C n : ℝ) / Real.logb 2 n) atTop (𝓝 2) := by
  have hCD : Tendsto (fun n : ℕ ↦ (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 0) :=
    hC_div.div_atTop tendsto_logb_two_nat_atTop
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.logb 2 n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_logb_two_nat_atTop
  have hlo : Tendsto (fun n : ℕ ↦
      2 + (1 : ℝ) / Real.logb 2 n + (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add h1).add hCD
  have hhi : Tendsto (fun n : ℕ ↦
      2 + (2 : ℝ) / Real.logb 2 n + (C n / Real.log n) / Real.logb 2 n) atTop (𝓝 2) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.logb 2 n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_logb_two_nat_atTop
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add h2).add hCD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hpos
    rw [show 2 + (1 : ℝ) / Real.logb 2 n + (C n / Real.log n) / Real.logb 2 n =
        (2 * Real.logb 2 n + 1 + C n / Real.log n) / Real.logb 2 n by
      field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hpos.le
  · filter_upwards [(tendsto_two_logb_add_one_add_atTop hC_div).eventually_ge_atTop 0,
      tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hnn hpos
    have hlt := Nat.ceil_lt_add_one hnn
    rw [show 2 + (2 : ℝ) / Real.logb 2 n + (C n / Real.log n) / Real.logb 2 n =
        (2 * Real.logb 2 n + 1 + C n / Real.log n + 1) / Real.logb 2 n by
      field_simp [hpos.ne']; ring]
    exact div_le_div_of_nonneg_right hlt.le hpos.le

/-- `(m_+(n) : \mathbb{R}) \to \infty` when `C_n / \log n \to 0`. -/
theorem tendsto_embedUpperSeq_coe_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (embedUpperSeq C n : ℝ)) atTop atTop := by
  refine ((tendsto_embedUpperSeq_div_logb hC_div).pos_mul_atTop two_pos
    tendsto_logb_two_nat_atTop).congr' ?_
  filter_upwards [tendsto_logb_two_nat_atTop.eventually_gt_atTop 0] with n hpos
  exact div_mul_cancel₀ _ hpos.ne'

/-- `m_+(n) \to \infty` in `\mathbb{N}` when `C_n / \log n \to 0`. -/
theorem tendsto_embedUpperSeq_atTop {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (embedUpperSeq C) atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_embedUpperSeq_coe_atTop hC_div)

/-- `m_+(n) = O(\log n)` when `C_n / \log n \to 0`. -/
theorem isBigO_embedUpperSeq_log {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (embedUpperSeq C n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlim : Tendsto (fun n : ℕ ↦ (embedUpperSeq C n : ℝ) / Real.log n)
      atTop (𝓝 (2 / Real.log 2)) := by
    have h := (tendsto_embedUpperSeq_div_logb hC_div).div_const (Real.log 2)
    refine h.congr fun n ↦ ?_
    rw [Real.logb]
    field_simp [hlog2]
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ (2 / Real.log 2) hlim
  filter_upwards [tendsto_log_nat_atTop_aux.eventually_gt_atTop 0] with n hn h0
  exact absurd h0 hn.ne'

/-- Eventual gap dichotomy: if `C_n \to \infty` and `C_n / \log n \to 0`, then eventually
`m_+(n) - m_-(n)` equals `1` or `2`. -/
theorem eventually_embedUpperSeq_sub_embedLowerSeq_mem {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      embedUpperSeq C n - embedLowerSeq C n = 1 ∨
        embedUpperSeq C n - embedLowerSeq C n = 2 := by
  filter_upwards [tendsto_logb_two_nat_atTop.eventually_ge_atTop 1,
    tendsto_log_nat_atTop_aux.eventually_gt_atTop 0, hC_top.eventually_gt_atTop 0,
    hC_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hlogb1 hlog_pos hC_pos hCD_half
  set x : ℝ := 2 * Real.logb 2 n + 1
  set δ : ℝ := C n / Real.log n
  have hδ_pos : 0 < δ := div_pos hC_pos hlog_pos
  have hx_sub_nn : 0 ≤ x - δ := by dsimp [x]; linarith
  have hx_add_nn : 0 ≤ x + δ := by dsimp [x]; linarith
  have hL_le : (embedLowerSeq C n : ℝ) ≤ x - δ := Nat.floor_le hx_sub_nn
  have hL_lt : x - δ < (embedLowerSeq C n : ℝ) + 1 := Nat.lt_floor_add_one (x - δ)
  have hU_ge : x + δ ≤ (embedUpperSeq C n : ℝ) := Nat.le_ceil (x + δ)
  have hU_lt : (embedUpperSeq C n : ℝ) < x + δ + 1 := Nat.ceil_lt_add_one hx_add_nn
  have hlt_real : (embedLowerSeq C n : ℝ) < (embedUpperSeq C n : ℝ) := by linarith
  have hlt3_real : (embedUpperSeq C n : ℝ) < ((embedLowerSeq C n + 3 : ℕ) : ℝ) := by
    push_cast; linarith
  have hlt_nat : embedLowerSeq C n < embedUpperSeq C n := Nat.cast_lt.mp hlt_real
  have hlt3_nat : embedUpperSeq C n < embedLowerSeq C n + 3 := Nat.cast_lt.mp hlt3_real
  omega

/-- Vanishing expectation limit `(n)_{m_+(n)} (1/2)^{\binom{m_+(n)}{2}} \to 0` as `n \to \infty`
whenever `C_n \to \infty`. -/
theorem tendsto_descFactorial_mul_half_pow_embedUpperSeq {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop) :
    Tendsto
      (fun n : ℕ ↦
        (n.descFactorial (embedUpperSeq C n) : ℝ) * (1 / 2 : ℝ) ^ (embedUpperSeq C n).choose 2)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_of_tendsto_atTop hC_top)
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hC_top.eventually_gt_atTop 0] with n hn2 hC_pos
  set m : ℕ := embedUpperSeq C n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hCD_pos : 0 < C n / Real.log n := div_pos hC_pos hlogn_pos
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_pos hlogn_pos hlog2_pos
  have hm_ge : 2 * Real.logb 2 (n : ℝ) + 1 + C n / Real.log n ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge_two_logb : 2 * Real.logb 2 (n : ℝ) ≤ (m : ℝ) := by linarith
  have hm_sub_ge : C n / Real.log n ≤ (m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1 := by linarith
  have hdesc_le : (n.descFactorial m : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast descFactorial_le_pow_nat n m
  have hprod_le :
      (n.descFactorial m : ℝ) * (1 / 2 : ℝ) ^ m.choose 2 ≤
        (n : ℝ) ^ m * (1 / 2 : ℝ) ^ m.choose 2 :=
    mul_le_mul_of_nonneg_right hdesc_le (by positivity)
  have hexp_eq :
      (n : ℝ) ^ m * (1 / 2 : ℝ) ^ m.choose 2 =
        Real.exp (-((Real.log 2 / 2) * (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1))) := by
    have h1 : (n : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (n : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
    have h2 : (1 / 2 : ℝ) ^ m.choose 2 = Real.exp (-(m.choose 2 : ℝ) * Real.log 2) := by
      conv_lhs => rw [one_div, inv_pow, ← Real.exp_log two_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
      ring_nf
    rw [h1, h2, ← Real.exp_add, cast_choose_two, Real.logb]
    congr 1
    field_simp [hlog2_pos.ne']
    ring
  have hexp_bound :
      C n ≤ (Real.log 2 / 2) * (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1) := by
    have hmul :
        (2 * Real.logb 2 (n : ℝ)) * (C n / Real.log n) ≤
          (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1) :=
      mul_le_mul hm_ge_two_logb hm_sub_ge hCD_pos.le (by linarith)
    have hcancel :
        (Real.log 2 / 2) * ((2 * Real.logb 2 (n : ℝ)) * (C n / Real.log n)) = C n := by
      rw [Real.logb]
      field_simp [hlog2_pos.ne', hlogn_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ Real.log 2 / 2)]
  exact hprod_le.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr (by linarith)))

/-- Phase I endpoint limit `(1 / n^{m_-(n)}) 2^{\binom{m_-(n)}{2}} \to 0` when `C_n \to \infty`
and `C_n / \log n \to 0`. -/
theorem tendsto_inv_pow_mul_two_pow_choose_embedLowerSeq {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ) ^ (embedLowerSeq C n)) * (2 : ℝ) ^ (embedLowerSeq C n).choose 2)
      atTop (𝓝 0) := by
  have hC_half : Tendsto (fun n : ℕ ↦ C n / 2) atTop atTop := by
    have h := hC_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact h.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_of_tendsto_atTop hC_half)
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2, hC_top.eventually_gt_atTop 0,
    eventually_embedLowerSeq_le hC_div,
    (tendsto_embedLowerSeq_div_logb hC_div).eventually (lt_mem_nhds one_lt_two)]
    with n hn2 hC_pos hm_le hm_div_gt1
  set m : ℕ := embedLowerSeq C n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_pos hlogn_pos hlog2_pos
  have hm_gt_logb : Real.logb 2 (n : ℝ) < (m : ℝ) := by
    have hlt := (lt_div_iff₀ hlogb_pos).mp hm_div_gt1
    dsimp [m]
    linarith
  have hm_pos : 0 < (m : ℝ) := lt_trans hlogb_pos hm_gt_logb
  have hexp_eq :
      (1 / (n : ℝ) ^ m) * (2 : ℝ) ^ m.choose 2 =
        Real.exp ((Real.log 2 / 2) * (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1)) := by
    have h1 : 1 / (n : ℝ) ^ m = Real.exp (-(m : ℝ) * Real.log (n : ℝ)) := by
      conv_lhs => rw [one_div, ← Real.exp_log hn_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
      ring_nf
    have h2 : (2 : ℝ) ^ m.choose 2 = Real.exp ((m.choose 2 : ℝ) * Real.log 2) := by
      conv_lhs => rw [← Real.exp_log two_pos, ← Real.exp_nat_mul]
    rw [h1, h2, ← Real.exp_add, cast_choose_two, Real.logb]
    congr 1
    field_simp [hlog2_pos.ne']
    ring
  have hm_sub_le : (m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1 ≤ -(C n / Real.log n) := by
    linarith
  have hCD_pos : 0 < C n / Real.log n := div_pos hC_pos hlogn_pos
  have hstep1 :
      (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1) ≤
        (m : ℝ) * (-(C n / Real.log n)) :=
    mul_le_mul_of_nonneg_left hm_sub_le hm_pos.le
  have hstep2 :
      (m : ℝ) * (-(C n / Real.log n)) ≤ Real.logb 2 (n : ℝ) * (-(C n / Real.log n)) := by
    nlinarith
  have hcancel :
      (Real.log 2 / 2) * (Real.logb 2 (n : ℝ) * (-(C n / Real.log n))) = -(C n / 2) := by
    rw [Real.logb]
    field_simp [hlog2_pos.ne', hlogn_pos.ne']
  rw [hexp_eq]
  refine Real.exp_le_exp.mpr ?_
  have hcomb : (m : ℝ) * ((m : ℝ) - 2 * Real.logb 2 (n : ℝ) - 1) ≤
      Real.logb 2 (n : ℝ) * (-(C n / Real.log n)) := hstep1.trans hstep2
  nlinarith [mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.log 2 / 2)]

end EmbedThresholds

/-! ### 2. Stirling Approximation `stirlingB` and Isomorphism Expectation Limits -/

section StirlingExpectation

/-- Stirling approximation `b(n, m) = \frac{n^{2m}}{(m/e)^m \sqrt{2\pi m}} \tau^{\binom{m}{2}}`
for the expected number of partial isomorphisms of size `m`. -/
noncomputable def stirlingB (p q : ℝ) (n m : ℕ) : ℝ :=
  (n : ℝ) ^ (2 * m) / (((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (2 * Real.pi * m)) *
    tau p q ^ m.choose 2

/-- Unfolding identity for `stirlingB`. -/
theorem stirlingB_def (p q : ℝ) (n m : ℕ) :
    stirlingB p q n m =
      (n : ℝ) ^ (2 * m) / (((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (2 * Real.pi * m)) *
        tau p q ^ m.choose 2 := by
  unfold stirlingB; rfl

/-- Strict positivity of `stirlingB p q n m` for `p, q ∈ (0, 1)` and `n, m \ge 1`. -/
theorem stirlingB_pos {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < stirlingB p q n m := by
  rw [stirlingB_def]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htau : 0 < tau p q := tau_pos hp hq
  positivity

/-- Exact logarithmic identity `\log b(n, m) = \frac{m}{2\lambda} (W(m_*(n)) - W(m))` for
`p, q ∈ (0, 1)` and `n, m \ge 1`. -/
theorem log_stirlingB_eq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Real.log (stirlingB p q n m) =
      (m : ℝ) * (lamW p q (mStar p q n) - lamW p q m) / (2 * lam p q) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htau_pos : 0 < tau p q := tau_pos hp hq
  have hlam_pos : 0 < lam p q := lam_pos hp hq
  have h2pim_pos : 0 < 2 * Real.pi * (m : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (m : ℝ)) := Real.sqrt_pos.mpr h2pim_pos
  have hmexp_pos : 0 < (m : ℝ) / Real.exp 1 := div_pos hm_pos (Real.exp_pos 1)
  have hlog_tau : Real.log (tau p q) = -(1 / lam p q) := by
    have hlog_inv : Real.log (1 / tau p q) = -Real.log (tau p q) := by
      rw [one_div, Real.log_inv]
    have hne : Real.log (1 / tau p q) ≠ 0 :=
      (Real.log_pos (one_lt_one_div htau_pos (tau_lt_one hp hq))).ne'
    rw [lam_def, one_div_one_div, hlog_inv, neg_neg]
  rw [stirlingB_def,
    Real.log_mul (div_pos (pow_pos hn_pos _) (mul_pos (pow_pos hmexp_pos m) hsqrt_pos)).ne'
      (pow_pos htau_pos _).ne',
    Real.log_div (pow_pos hn_pos _).ne' (mul_pos (pow_pos hmexp_pos m) hsqrt_pos).ne',
    Real.log_mul (pow_pos hmexp_pos m).ne' hsqrt_pos.ne',
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt h2pim_pos.le, cast_choose_two, hlog_tau,
    mStar_eq hlam_pos hn, lamR_def, lamW_def]
  push_cast
  field_simp [hlam_pos.ne', hm_pos.ne']
  ring

/-- Negated logarithmic identity `-\log b(n, m) = \frac{m}{2\lambda} (W(m) - W(m_*(n)))` for
`p, q ∈ (0, 1)` and `n, m \ge 1`. -/
theorem neg_log_stirlingB_eq {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    -Real.log (stirlingB p q n m) =
      (m : ℝ) * (lamW p q m - lamW p q (mStar p q n)) / (2 * lam p q) := by
  rw [log_stirlingB_eq hp hq hn hm]
  ring

private lemma tendsto_factorial_div_stirling :
    Tendsto
      (fun k : ℕ ↦
        (k ! : ℝ) / (((k : ℝ) / Real.exp 1) ^ k * Real.sqrt (2 * Real.pi * k)))
      atTop (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  rw [div_self hpi] at ht
  refine ht.congr' ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
  dsimp [Stirling.stirlingSeq]
  rw [show 2 * Real.pi * (k : ℝ) = Real.pi * (2 * (k : ℝ)) by ring,
    Real.sqrt_mul Real.pi_pos.le]
  ring

/-- Asymptotic equivalence between the exact partial-isomorphism expectation
`\binom{n}{m(n)} (n)_{m(n)} \tau^{\binom{m(n)}{2}}` and `stirlingB p q n (m n)` when
`m(n) \to \infty` and `m(n) = O(\log n)`. -/
theorem tendsto_partialIsoExpect_div_stirlingB {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_log : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n)) :
    Tendsto
      (fun n : ℕ ↦
        ((n.choose (m n) : ℝ) * (n.descFactorial (m n) : ℝ) * tau p q ^ (m n).choose 2) /
          stirlingB p q n (m n))
      atTop (𝓝 1) := by
  have hdesc_sq :
      Tendsto (fun n : ℕ ↦ ((n.descFactorial (m n) : ℝ) / (n : ℝ) ^ (m n)) ^ 2)
        atTop (𝓝 1) := by
    simpa using (tendsto_descFactorial_div_pow hm_log).pow 2
  have hstir :
      Tendsto
        (fun n : ℕ ↦
          ((m n)! : ℝ) /
            (((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n))))
        atTop (𝓝 1) :=
    tendsto_factorial_div_stirling.comp hm_top
  have hquot :
      Tendsto
        (fun n : ℕ ↦
          ((n.descFactorial (m n) : ℝ) / (n : ℝ) ^ (m n)) ^ 2 /
            (((m n)! : ℝ) /
              (((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n)))))
        atTop (𝓝 1) := by
    simpa [Pi.div_def] using Filter.Tendsto.div hdesc_sq hstir one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n hn1 hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
  have htau_ne : tau p q ^ (m n).choose 2 ≠ 0 := pow_ne_zero _ (tau_pos hp hq).ne'
  have hm_fact_ne : ((m n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (n : ℝ) ^ (m n) ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have hpow2_eq : (n : ℝ) ^ (2 * m n) = ((n : ℝ) ^ (m n)) ^ 2 := by
    rw [← pow_mul, mul_comm]
  set S : ℝ := ((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n))
  have hstir_ne : S ≠ 0 := by dsimp [S]; positivity
  have hchoose_desc :
      (n.choose (m n) : ℝ) * (n.descFactorial (m n) : ℝ) =
        (n.descFactorial (m n) : ℝ) ^ 2 / ((m n)! : ℝ) := by
    have hnat : (n.descFactorial (m n) : ℝ) = ((m n)! : ℝ) * (n.choose (m n) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n (m n)
    rw [eq_div_iff hm_fact_ne, hnat]
    ring
  rw [stirlingB_def, show ((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n)) = S
    from rfl, hpow2_eq, hchoose_desc]
  field_simp [htau_ne, hm_fact_ne, hpow_ne, hstir_ne]

/-- Phase II limit `stirlingB p q n m_+(n) \to 0` for
`m_+(n) = \lceil m_*(n) + C_n / \log n \rceil` when `C_n \to \infty` and `C_n / \log n \to 0`. -/
theorem tendsto_stirlingB_ceil_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    Tendsto (fun n : ℕ ↦ stirlingB p q n (m n)) atTop (𝓝 0) := by
  intro m
  have hlam : 0 < lam p q := lam_pos hp hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_of_tendsto_atTop hC_top) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,
      lamW_ceil_sub_mStar_ge hlam (hC_top.eventually_gt_atTop 0)] with n hn1 ⟨hm1, _⟩
    exact (stirlingB_pos hp hq hn1 hm1).le
  · filter_upwards [eventually_ge_atTop 2, hC_top.eventually_gt_atTop 0,
      lamW_ceil_sub_mStar_ge hlam (hC_top.eventually_gt_atTop 0),
      (tendsto_ceil_mStar_div_log hlam hC_div).eventually
        (lt_mem_nhds (by linarith : 2 * lam p q < 4 * lam p q))]
      with n hn2 hC_pos ⟨hm1, hW_ge⟩ hm_div_gt
    have hn1 : 1 ≤ n := by omega
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hCD_pos : 0 < C n / Real.log n := div_pos hC_pos hlogn_pos
    have hb_pos : 0 < stirlingB p q n (m n) := stirlingB_pos hp hq hn1 hm1
    have hneg_log := neg_log_stirlingB_eq hp hq hn1 hm1
    have hm_pos : 0 < (m n : ℝ) := Nat.cast_pos.mpr hm1
    have hstep1 :
        (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) ≤
          (m n : ℝ) * (lamW p q (m n) - lamW p q (mStar p q n)) / (2 * lam p q) := by
      gcongr
    have hstep2 :
        C n ≤ (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) := by
      have hrewrite :
          (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) =
            ((m n : ℝ) / Real.log n) / (2 * lam p q) * C n := by
        field_simp [hlam.ne', hlogn_pos.ne']
      have h1 : 1 ≤ ((m n : ℝ) / Real.log n) / (2 * lam p q) :=
        (one_le_div (by positivity)).mpr hm_div_gt.le
      rw [hrewrite]
      exact le_mul_of_one_le_left hC_pos.le h1
    have hlog_le : Real.log (stirlingB p q n (m n)) ≤ -C n := by
      linarith [hneg_log, hstep1, hstep2]
    rw [← Real.exp_log hb_pos]
    exact Real.exp_le_exp.mpr hlog_le

/-- Phase II expectation limit `\E N \to 0` for `m_+(n) = \lceil m_*(n) + C_n / \log n \rceil`
when `C_n \to \infty` and `C_n / \log n \to 0`. -/
theorem tendsto_partialIsoExpect_ceil_zero {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.ceil (mStar p q n + C n / Real.log n)
    Tendsto
      (fun n : ℕ ↦
        (n.choose (m n) : ℝ) * (n.descFactorial (m n) : ℝ) * tau p q ^ (m n).choose 2)
      atTop (𝓝 0) := by
  intro m
  have hlam : 0 < lam p q := lam_pos hp hq
  have hrat := tendsto_partialIsoExpect_div_stirlingB hp hq
    (tendsto_ceil_mStar_atTop hlam hC_div) (isBigO_ceil_mStar_log hlam hC_div)
  have hb0 := tendsto_stirlingB_ceil_zero hp hq hC_top hC_div
  have hprod :
      Tendsto
        (fun n : ℕ ↦
          (((n.choose (m n) : ℝ) * (n.descFactorial (m n) : ℝ) * tau p q ^ (m n).choose 2) /
            stirlingB p q n (m n)) * stirlingB p q n (m n))
        atTop (𝓝 0) := by
    simpa using hrat.mul hb0
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    lamW_ceil_sub_mStar_ge hlam (hC_top.eventually_gt_atTop 0)] with n hn1 ⟨hm1, _⟩
  exact div_mul_cancel₀ _ (stirlingB_pos hp hq hn1 hm1).ne'

/-- Phase I divergence `stirlingB p q n m_-(n) \to \infty` for
`m_-(n) = \lfloor m_*(n) - C_n / \log n \rfloor` when `C_n \to \infty` and `C_n / \log n \to 0`. -/
theorem tendsto_stirlingB_floor_atTop {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto (fun n : ℕ ↦ stirlingB p q n (m n)) atTop atTop := by
  intro m
  have hlam : 0 < lam p q := lam_pos hp hq
  refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop_aux.comp hC_top)
  filter_upwards [eventually_ge_atTop 2, hC_top.eventually_gt_atTop 0,
    lamW_mStar_sub_floor_bounds hlam hC_top hC_div,
    (tendsto_floor_mStar_div_log hlam hC_div).eventually
      (lt_mem_nhds (by linarith : 2 * lam p q < 4 * lam p q))]
    with n hn2 hC_pos ⟨hm1, hW_gt, _⟩ hm_div_gt
  have hn1 : 1 ≤ n := by omega
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hb_pos : 0 < stirlingB p q n (m n) := stirlingB_pos hp hq hn1 hm1
  have hlog_eq := log_stirlingB_eq hp hq hn1 hm1
  have hstep1 :
      (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) ≤
        (m n : ℝ) * (lamW p q (mStar p q n) - lamW p q (m n)) / (2 * lam p q) := by
    gcongr
  have hstep2 :
      C n ≤ (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) := by
    have hrewrite :
        (m n : ℝ) * (C n / Real.log n) / (2 * lam p q) =
          ((m n : ℝ) / Real.log n) / (2 * lam p q) * C n := by
      field_simp [hlam.ne', hlogn_pos.ne']
    have h1 : 1 ≤ ((m n : ℝ) / Real.log n) / (2 * lam p q) :=
      (one_le_div (by positivity)).mpr hm_div_gt.le
    rw [hrewrite]
    exact le_mul_of_one_le_left hC_pos.le h1
  have hlog_ge : C n ≤ Real.log (stirlingB p q n (m n)) := by
    linarith [hlog_eq, hstep1, hstep2]
  dsimp only [Function.comp_def]
  rw [← Real.exp_log hb_pos]
  exact Real.exp_le_exp.mpr hlog_ge

/-- Phase I expectation divergence `\E N \to \infty` for
`m_-(n) = \lfloor m_*(n) - C_n / \log n \rfloor` when `C_n \to \infty` and `C_n / \log n \to 0`. -/
theorem tendsto_partialIsoExpect_floor_atTop {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto
      (fun n : ℕ ↦
        (n.choose (m n) : ℝ) * (n.descFactorial (m n) : ℝ) * tau p q ^ (m n).choose 2)
      atTop atTop := by
  intro m
  have hlam : 0 < lam p q := lam_pos hp hq
  have hrat := tendsto_partialIsoExpect_div_stirlingB hp hq
    (tendsto_floor_mStar_atTop hlam hC_div) (isBigO_floor_mStar_log hlam hC_div)
  have hb_top := tendsto_stirlingB_floor_atTop hp hq hC_top hC_div
  refine (hrat.pos_mul_atTop zero_lt_one hb_top).congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    lamW_mStar_sub_floor_bounds hlam hC_top hC_div] with n hn1 ⟨hm1, _, _⟩
  exact div_mul_cancel₀ _ (stirlingB_pos hp hq hn1 hm1).ne'

/-- Divergence `m(n)! / (n^{m(n)} \tau^{\binom{m(n)}{2} / 2}) \to \infty` for
`m(n) = \lfloor m_*(n) - C_n / \log n \rfloor` when `C_n \to \infty` and `C_n / \log n \to 0`. -/
theorem tendsto_factorial_div_pow_mul_rpow_floor_atTop {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    let m : ℕ → ℕ := fun n ↦ Nat.floor (mStar p q n - C n / Real.log n)
    Tendsto
      (fun n : ℕ ↦ ((m n)! : ℝ) / ((n : ℝ) ^ (m n) * tau p q ^ (((m n).choose 2 : ℝ) / 2)))
      atTop atTop := by
  intro m
  have hlam : 0 < lam p q := lam_pos hp hq
  have htau : 0 < tau p q := tau_pos hp hq
  have hm_coe_top := tendsto_floor_mStar_coe_atTop hlam hC_div
  have hlogm_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hm_coe_top
  set c₁ : ℝ := lamWDeriv p q 1 / lam p q
  let A : ℕ → ℝ :=
    fun n ↦ ((m n)! : ℝ) / ((n : ℝ) ^ (m n) * tau p q ^ (((m n).choose 2 : ℝ) / 2))
  have hsq_top : Tendsto (fun n : ℕ ↦ (A n) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop_aux.comp hm_coe_top)
    filter_upwards [eventually_ge_atTop 1, lamW_mStar_sub_floor_bounds hlam hC_top hC_div,
      hC_div.eventually (gt_mem_nhds zero_lt_one),
      hlogm_top.eventually_ge_atTop (c₁ + 2)]
      with n hn1 ⟨hm1, _, hW_lt⟩ hCD_lt1 hlogm_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
    have hb_pos : 0 < stirlingB p q n (m n) := stirlingB_pos hp hq hn1 hm1
    have hfact_pos : (0 : ℝ) < ((m n)! : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstir_le :
        ((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n)) ≤ ((m n)! : ℝ) := by
      simpa [mul_comm] using Stirling.le_factorial_stirling (m n)
    have hrpow_sq :
        (tau p q ^ (((m n).choose 2 : ℝ) / 2)) ^ 2 = tau p q ^ (m n).choose 2 := by
      rw [← Real.rpow_natCast (tau p q ^ _) 2, ← Real.rpow_mul htau.le,
        show (((m n).choose 2 : ℝ) / 2) * (2 : ℕ) = ((m n).choose 2 : ℝ) by norm_num,
        Real.rpow_natCast]
    have hpow2_eq : ((n : ℝ) ^ (m n)) ^ 2 = (n : ℝ) ^ (2 * m n) := by
      rw [← pow_mul, mul_comm]
    have hdiv_le_sq : ((m n)! : ℝ) / stirlingB p q n (m n) ≤ (A n) ^ 2 := by
      have hden_pos : 0 < (n : ℝ) ^ (2 * m n) * tau p q ^ (m n).choose 2 := by positivity
      have hlhs :
          ((m n)! : ℝ) / stirlingB p q n (m n) =
            ((m n)! : ℝ) *
              (((m n : ℝ) / Real.exp 1) ^ (m n) * Real.sqrt (2 * Real.pi * (m n))) /
              ((n : ℝ) ^ (2 * m n) * tau p q ^ (m n).choose 2) := by
        rw [stirlingB_def]
        field_simp [hden_pos.ne', (pow_pos htau _).ne', (pow_pos hn_pos _).ne']
      have hrhs :
          (A n) ^ 2 =
            ((m n)! : ℝ) * ((m n)! : ℝ) /
              ((n : ℝ) ^ (2 * m n) * tau p q ^ (m n).choose 2) := by
        dsimp [A]
        rw [div_pow, mul_pow, hpow2_eq, hrpow_sq, sq]
      rw [hlhs, hrhs]
      gcongr
    have hW1_pos : 0 < lamWDeriv p q 1 := by linarith [one_lt_lamWDeriv hlam one_pos]
    have hlog_b_le : Real.log (stirlingB p q n (m n)) ≤ c₁ * (m n : ℝ) := by
      rw [log_stirlingB_eq hp hq hn1 hm1]
      have hnum_le : lamW p q (mStar p q n) - lamW p q (m n) ≤ 2 * lamWDeriv p q 1 := by
        nlinarith [hW_lt, hCD_lt1]
      have hdiv_le :
          (m n : ℝ) * (lamW p q (mStar p q n) - lamW p q (m n)) / (2 * lam p q) ≤
            (m n : ℝ) * (2 * lamWDeriv p q 1) / (2 * lam p q) := by
        gcongr
      have hsimp : (m n : ℝ) * (2 * lamWDeriv p q 1) / (2 * lam p q) = c₁ * (m n : ℝ) := by
        dsimp [c₁]; field_simp [hlam.ne']
      linarith
    have hlog_fact_ge :
        (m n : ℝ) * Real.log (m n : ℝ) - (m n : ℝ) ≤ Real.log ((m n)! : ℝ) := by
      have hm_ne : m n ≠ 0 := Nat.one_le_iff_ne_zero.mp hm1
      have hst := Stirling.le_log_factorial_stirling hm_ne
      have hlogm_nn : 0 ≤ Real.log (m n : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.pi_gt_three])
      linarith
    have hlog_quot_ge : (m n : ℝ) ≤ Real.log (((m n)! : ℝ) / stirlingB p q n (m n)) := by
      rw [Real.log_div hfact_pos.ne' hb_pos.ne']
      nlinarith [hlog_fact_ge, hlog_b_le, hlogm_ge, hm_pos]
    have hexp_le_quot :
        Real.exp (m n : ℝ) ≤ ((m n)! : ℝ) / stirlingB p q n (m n) := by
      rw [← Real.exp_log (div_pos hfact_pos hb_pos)]
      exact Real.exp_le_exp.mpr hlog_quot_ge
    dsimp only [Function.comp_def]
    exact hexp_le_quot.trans hdiv_le_sq
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hsq_top) ((max M 0) ^ 2)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hAnn : 0 ≤ A n := by
    dsimp [A]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    positivity
  have hsq_ge : (max M 0) ^ 2 ≤ (A n) ^ 2 := hN n hnN
  have hmax_nn : 0 ≤ max M 0 := le_max_right M 0
  have hA_ge_max : max M 0 ≤ A n := by nlinarith
  exact le_trans (le_max_left M 0) hA_ge_max

end StirlingExpectation

end Papers.arxiv_2410_00214
