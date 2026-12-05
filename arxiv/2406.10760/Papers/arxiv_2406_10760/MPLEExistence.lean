module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs

import Papers.arxiv_2406_10760.CavityConcentration
import Papers.arxiv_2406_10760.Pseudolikelihood
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact

/-!
# Existence of the Maximum Pseudolikelihood Estimator (Section 2.2)

Formalization of Section 2.2 of `arXiv:2406.10760`, establishing deterministic and high-probability
existence of the joint maximum pseudolikelihood estimator $(\hat{\beta}(\sigma), \hat{h}(\sigma))$:

- **Lemma 2.3 (`fix:prop`)**: `exists_large_radius_normalizedPseudolikelihood_le_of_four_sites`,
  `tendsto_normalizedPseudolikelihood_atBot_of_four_sites`, and `exists_isMPLE_of_four_sites`.
- **Lemma 2.4 (`fix:lem1`)**: `exists_gap_intervals_of_detTildeTN_ge`.
- **Uniform finite-volume MPLE existence bound**: `prob_not_exists_isMPLE_le_of_norm_le`.
- **Theorem 1.1 existence part**: `tendsto_prob_exists_isMPLE_one`.

## Main declarations

- `Papers.arxiv_2406_10760.exists_large_radius_normalizedPseudolikelihood_le_of_four_sites`
- `Papers.arxiv_2406_10760.tendsto_normalizedPseudolikelihood_atBot_of_four_sites`
- `Papers.arxiv_2406_10760.exists_isMPLE_of_four_sites`
- `Papers.arxiv_2406_10760.exists_gap_intervals_of_detTildeTN_ge`
- `Papers.arxiv_2406_10760.prob_not_exists_isMPLE_le_of_norm_le`
- `Papers.arxiv_2406_10760.tendsto_prob_exists_isMPLE_one`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`, Section 2.2, lines 900–1095):
- Lemma 2.3 (`\label{fix:prop}`, lines 904–951):
  `exists_large_radius_normalizedPseudolikelihood_le_of_four_sites`,
  `tendsto_normalizedPseudolikelihood_atBot_of_four_sites`, `exists_isMPLE_of_four_sites`.
- Lemma 2.4 (`\label{fix:lem1}`, lines 1012–1059): `exists_gap_intervals_of_detTildeTN_ge`.
- Existence proof of Theorem 1.1 (`\label{sec2.2}`, lines 1063–1095):
  `prob_not_exists_isMPLE_le_of_norm_le`, `tendsto_prob_exists_isMPLE_one`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2406_10760

/-! ### 1. Lemma 2.3: Coercivity and Existence Under the Four-Site Condition -/

section Lemma23

variable {V : Type*} [Fintype V]

private lemma single_site_pseudolikelihood_nonpos (s u : ℝ) (hs : |s| = 1) :
    s * u - Real.log (Real.cosh u) - Real.log 2 ≤ 0 := by
  have h1 : s * u ≤ |u| := by
    calc s * u ≤ |s * u| := le_abs_self _
      _ = |s| * |u| := abs_mul s u
      _ = |u| := by rw [hs, one_mul]
  have hexp : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  have hlog : |u| ≤ Real.log (2 * Real.cosh u) := by
    rw [← Real.log_exp |u|]; exact Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_mul two_pos.ne' (Real.cosh_pos u).ne'] at hlog; linarith

/-- Quantitative coercivity form of **Lemma 2.3 (`fix:prop`)**: under the four-site sign and
local-field separation condition around $a \in \mathbb{R}$, for every $M \in \mathbb{R}$ there
exists $R > 0$ such that $|\beta| + |h| \ge R \implies \bar{L}(\beta, h \mid \sigma) \le M$. -/
theorem exists_large_radius_normalizedPseudolikelihood_le_of_four_sites
    (J : Matrix V V ℝ) (σ : V → Bool) {a : ℝ} {i j k l : V}
    (hi : σ i = true ∧ a < localField J σ i)
    (hj : σ j = false ∧ a < localField J σ j)
    (hk : σ k = true ∧ localField J σ k < a)
    (hl : σ l = false ∧ localField J σ l < a) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ β h : ℝ, R ≤ |β| + |h| →
      normalizedPseudolikelihood J σ β h ≤ M := by
  classical
  have : Nonempty V := ⟨i⟩
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set mi := localField J σ i; set mj := localField J σ j
  set mk := localField J σ k; set ml := localField J σ l
  have hjk : 0 < mj - mk := by linarith [hj.2, hk.2]
  have hil : 0 < mi - ml := by linarith [hi.2, hl.2]
  let K : ℝ := N * |M| + 1; have hK_pos : 0 < K := by dsimp only [K]; positivity
  let Bβ : ℝ := max (2 * K / (mj - mk)) (2 * K / (mi - ml))
  let Mf : ℝ := max (max |mi| |mj|) (max |mk| |ml|)
  let R : ℝ := Bβ + (Bβ * Mf + K) + 1
  have hBβ_pos : 0 < Bβ := lt_max_of_lt_left (div_pos (by positivity) hjk)
  have hMf_nn : 0 ≤ Mf := le_trans (abs_nonneg mi) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨R, by dsimp only [R]; positivity, fun β h hR ↦ ?_⟩
  have hexists_bad : ∃ s : V, isingSpin (σ s) * (β * localField J σ s + h) ≤ -K := by
    by_contra hall; push Not at hall
    have hbi : -K < β * mi + h := by
      have h1 := hall i; rw [hi.1, isingSpin_true, one_mul] at h1; exact h1
    have hbj : β * mj + h < K := by
      have h1 := hall j; rw [hj.1, isingSpin_false, neg_one_mul] at h1; linarith
    have hbk : -K < β * mk + h := by
      have h1 := hall k; rw [hk.1, isingSpin_true, one_mul] at h1; exact h1
    have hbl : β * ml + h < K := by
      have h1 := hall l; rw [hl.1, isingSpin_false, neg_one_mul] at h1; linarith
    have hβ_lt : |β| ≤ Bβ := by
      rcases le_or_gt 0 β with hβnn | hβneg
      · rw [abs_of_nonneg hβnn]
        exact le_trans ((lt_div_iff₀ hjk).mpr (by linarith)).le (le_max_left _ _)
      · rw [abs_of_neg hβneg]
        exact le_trans ((lt_div_iff₀ hil).mpr (by linarith)).le (le_max_right _ _)
    have hh_low : -(Bβ * Mf + K) ≤ h := by
      have h1 : β * mi ≤ |β| * |mi| := by have := le_abs_self (β * mi); rwa [abs_mul] at this
      have h2 := mul_le_mul hβ_lt (le_trans (le_max_left _ _) (le_max_left _ _) : |mi| ≤ Mf)
        (abs_nonneg _) hBβ_pos.le
      linarith
    have hh_hi : h ≤ Bβ * Mf + K := by
      have h1 : -(β * mj) ≤ |β| * |mj| := by
        have := le_abs_self (-(β * mj)); rwa [abs_neg, abs_mul] at this
      have h2 := mul_le_mul hβ_lt (le_trans (le_max_right _ _) (le_max_left _ _) : |mj| ≤ Mf)
        (abs_nonneg _) hBβ_pos.le
      linarith
    have hh_abs : |h| ≤ Bβ * Mf + K := abs_le.mpr ⟨hh_low, hh_hi⟩
    dsimp only [R] at hR; linarith
  obtain ⟨s₀, hs₀⟩ := hexists_bad
  rw [normalizedPseudolikelihood_eq_sum]
  have hsum_le : (∑ s : V, (isingSpin (σ s) * (β * localField J σ s + h) -
      Real.log (Real.cosh (β * localField J σ s + h)) - Real.log 2)) ≤ -K := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have h0 : isingSpin (σ s₀) * (β * localField J σ s₀ + h) -
        Real.log (Real.cosh (β * localField J σ s₀ + h)) - Real.log 2 ≤ -K := by
      linarith [Real.log_nonneg (Real.one_le_cosh (β * localField J σ s₀ + h)),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hrest : ∑ s ∈ Finset.univ.erase s₀,
        (isingSpin (σ s) * (β * localField J σ s + h) -
          Real.log (Real.cosh (β * localField J σ s + h)) - Real.log 2) ≤ 0 :=
      Finset.sum_nonpos fun s _ ↦ single_site_pseudolikelihood_nonpos _ _ (abs_isingSpin (σ s))
    linarith
  have hdiv : (1 / N) * (-K) ≤ M := by
    rw [one_div, inv_mul_le_iff₀ hN_pos]
    have hNM : -N * M ≤ N * |M| := by nlinarith [neg_abs_le M]
    dsimp only [K]; linarith
  exact le_trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hdiv

/-- **Lemma 2.3 (`fix:prop`)**: Under the four-site sign and local-field separation condition around
$a \in \mathbb{R}$, $\lim_{|\beta| + |h| \to \infty} \bar{L}(\beta, h \mid \sigma) = -\infty$. -/
theorem tendsto_normalizedPseudolikelihood_atBot_of_four_sites
    (J : Matrix V V ℝ) (σ : V → Bool) {a : ℝ} {i j k l : V}
    (hi : σ i = true ∧ a < localField J σ i)
    (hj : σ j = false ∧ a < localField J σ j)
    (hk : σ k = true ∧ localField J σ k < a)
    (hl : σ l = false ∧ localField J σ l < a) :
    Tendsto (fun p : ℝ × ℝ ↦ normalizedPseudolikelihood J σ p.1 p.2)
      (Filter.comap (fun p : ℝ × ℝ ↦ |p.1| + |p.2|) atTop) atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  obtain ⟨R, _, hR⟩ :=
    exists_large_radius_normalizedPseudolikelihood_le_of_four_sites J σ hi hj hk hl M
  rw [Filter.Eventually, Filter.mem_comap]
  exact ⟨Set.Ici R, Filter.mem_atTop R, fun p hp ↦ hR p.1 p.2 hp⟩

/-- Deterministic MPLE existence from the four-site condition (`fix:prop`): whenever $\sigma$
satisfies the four-site condition around $a \in \mathbb{R}$, a unique MPLE exists. -/
theorem exists_isMPLE_of_four_sites (J : Matrix V V ℝ) (σ : V → Bool) {a : ℝ} {i j k l : V}
    (hi : σ i = true ∧ a < localField J σ i)
    (hj : σ j = false ∧ a < localField J σ j)
    (hk : σ k = true ∧ localField J σ k < a)
    (hl : σ l = false ∧ localField J σ l < a) :
    ∃ p : ℝ × ℝ, IsMPLE J σ p := by
  have : Nonempty V := ⟨i⟩
  have hN_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : 0 < tildeTN J σ 1 0 :=
    (tildeTN_pos_iff_exists_localField_ne J σ 1 0).mpr ⟨i, k, by linarith [hi.2, hk.2]⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦ pseudolikelihood J σ p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ pseudolikelihood J σ p.1 p.2) = fun p ↦
        ∑ s : V, (isingSpin (σ s) * (p.1 * localField J σ s + p.2) -
          Real.log (Real.cosh (p.1 * localField J σ s + p.2)) - Real.log 2) from
      funext fun p ↦ pseudolikelihood_def J σ p.1 p.2]
    fun_prop (disch := intro _; exact (Real.cosh_pos _).ne')
  obtain ⟨R, hR_pos, hR⟩ := exists_large_radius_normalizedPseudolikelihood_le_of_four_sites
    J σ hi hj hk hl (normalizedPseudolikelihood J σ 0 0 - 1)
  let B : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ B := ⟨⟨by linarith, hR_pos.le⟩, ⟨by linarith, hR_pos.le⟩⟩
  obtain ⟨p, _, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(0, 0), h0_mem⟩
    hcont.continuousOn
  refine ⟨p, (isMPLE_iff_isMaxOn_of_tildeTN_pos hT_pos p).mpr fun q _ ↦ ?_⟩
  by_cases hqB : q ∈ B
  · exact hp_max hqB
  · have hrad : R ≤ |q.1| + |q.2| := by
      by_contra hlt; apply hqB
      exact ⟨abs_le.mp (by linarith [abs_nonneg q.2]), abs_le.mp (by linarith [abs_nonneg q.1])⟩
    have hq_norm := hR q.1 q.2 hrad
    rw [normalizedPseudolikelihood_def, normalizedPseudolikelihood_def] at hq_norm
    have hmul := mul_le_mul_of_nonneg_left hq_norm hN_pos.le
    have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
    have hc1 : (Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ)) *
        pseudolikelihood J σ q.1 q.2) = pseudolikelihood J σ q.1 q.2 := by field_simp [hN_ne]
    have hc0 : (Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ)) *
        pseudolikelihood J σ 0 0 - 1) = pseudolikelihood J σ 0 0 - (Fintype.card V : ℝ) := by
      field_simp [hN_ne]
    rw [hc1, hc0] at hmul
    have h0p : pseudolikelihood J σ 0 0 ≤ pseudolikelihood J σ p.1 p.2 := hp_max h0_mem
    exact le_trans hmul (by linarith)

end Lemma23

/-! ### 2. Lemma 2.4: Deterministic Two-Interval Dispersion Separation -/

section Lemma24

private lemma inv_cosh_sq_le_exp {β₀ : ℝ} (hβ₀ : 0 < β₀) (h₀ x : ℝ) :
    (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 ≤ 4 * Real.exp (2 * |h₀|) * Real.exp (-2 * β₀ * |x|) := by
  have h1 : Real.exp (|β₀ * x + h₀|) ≤ 2 * Real.cosh (β₀ * x + h₀) := by
    rw [Real.cosh_eq]
    rcases le_total 0 (β₀ * x + h₀) with hnn | hnp
    · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(β₀ * x + h₀))]
    · rw [abs_of_nonpos hnp]; linarith [Real.exp_pos (β₀ * x + h₀)]
  have htri : β₀ * |x| - |h₀| ≤ |β₀ * x + h₀| := by
    have := abs_sub_abs_le_abs_sub (β₀ * x) (-h₀)
    rwa [abs_mul, abs_of_pos hβ₀, abs_neg, sub_neg_eq_add] at this
  have hinv : (Real.cosh (β₀ * x + h₀))⁻¹ ≤ 2 * Real.exp (-(β₀ * |x| - |h₀|)) := by
    rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _)]
    calc (1 : ℝ) = Real.exp (β₀ * |x| - |h₀|) * Real.exp (-(β₀ * |x| - |h₀|)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ (2 * Real.cosh (β₀ * x + h₀)) * Real.exp (-(β₀ * |x| - |h₀|)) :=
          mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr htri) h1) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(β₀ * |x| - |h₀|)) * Real.cosh (β₀ * x + h₀) := by ring
  refine le_trans (pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hinv 2) (le_of_eq ?_)
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; norm_num; ring_nf

private lemma inv_cosh_sq_le_one (u : ℝ) : (Real.cosh u)⁻¹ ^ 2 ≤ 1 := by
  have hinv : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  nlinarith [inv_nonneg.mpr (Real.cosh_pos u).le]

private lemma tail_term_le_exp {β₀ : ℝ} (hβ₀ : 0 < β₀) (h₀ x y K : ℝ) (hx : K < |x|) :
    (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 * (x - y) ^ 2 ≤
      (32 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) := by
  have hquad : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 ≤ Real.exp u := fun u hu ↦ by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hA : (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * x ^ 2 ≤
      (8 / β₀ ^ 2) * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K) := by
    have h1 : x ^ 2 * Real.exp (-β₀ * |x|) ≤ 2 / β₀ ^ 2 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have heq : x ^ 2 = (2 / β₀ ^ 2) * ((β₀ * |x|) ^ 2 / 2) := by
        rw [mul_pow, sq_abs]; field_simp [hβ₀.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left (hquad (β₀ * |x|) (by positivity)) (by positivity)
    have h2 : Real.exp (-β₀ * |x|) ≤ Real.exp (-β₀ * K) := Real.exp_le_exp.mpr (by nlinarith)
    have h3 : Real.exp (-2 * β₀ * |x|) = Real.exp (-β₀ * |x|) * Real.exp (-β₀ * |x|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * x ^ 2
        ≤ (4 * Real.exp (2 * |h₀|) * Real.exp (-2 * β₀ * |x|)) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_cosh_sq_le_exp hβ₀ h₀ x) (sq_nonneg x)
      _ = 4 * Real.exp (2 * |h₀|) * (x ^ 2 * Real.exp (-β₀ * |x|)) * Real.exp (-β₀ * |x|) := by
          rw [h3]; ring
      _ ≤ 4 * Real.exp (2 * |h₀|) * (2 / β₀ ^ 2) * Real.exp (-β₀ * K) := by gcongr
      _ = (8 / β₀ ^ 2) * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K) := by ring
  have hB : (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 * y ^ 2 ≤ (2 / β₀ ^ 2) * Real.exp (2 * |h₀|) := by
    have h1 : y ^ 2 * Real.exp (-2 * β₀ * |y|) ≤ 1 / (2 * β₀ ^ 2) := by
      rw [show -2 * β₀ * |y| = -(2 * β₀ * |y|) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have heq : y ^ 2 = (1 / (2 * β₀ ^ 2)) * ((2 * β₀ * |y|) ^ 2 / 2) := by
        rw [mul_pow, mul_pow, sq_abs]; field_simp [hβ₀.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hquad (2 * β₀ * |y|) (by positivity)) (by positivity)
    calc (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 * y ^ 2
        ≤ (4 * Real.exp (2 * |h₀|) * Real.exp (-2 * β₀ * |y|)) * y ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_cosh_sq_le_exp hβ₀ h₀ y) (sq_nonneg y)
      _ = 4 * Real.exp (2 * |h₀|) * (y ^ 2 * Real.exp (-2 * β₀ * |y|)) := by ring
      _ ≤ 4 * Real.exp (2 * |h₀|) * (1 / (2 * β₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / β₀ ^ 2) * Real.exp (2 * |h₀|) := by ring
  have hC : (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 ≤ 4 * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K) :=
    le_trans (inv_cosh_sq_le_exp hβ₀ h₀ x) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])) (by positivity))
  have h1le : Real.exp (2 * |h₀|) ≤ Real.exp (4 * |h₀|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg h₀])
  have h4 : Real.exp (2 * |h₀|) ^ 2 = Real.exp (4 * |h₀|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 * (x - y) ^ 2
      ≤ (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 *
          (2 * x ^ 2 + 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x + y)]) (by positivity)
    _ = 2 * ((Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * x ^ 2) * (Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 +
          2 * (Real.cosh (β₀ * x + h₀))⁻¹ ^ 2 * ((Real.cosh (β₀ * y + h₀))⁻¹ ^ 2 * y ^ 2) := by ring
    _ ≤ 2 * ((8 / β₀ ^ 2) * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K)) * 1 +
          2 * (4 * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K)) *
            ((2 / β₀ ^ 2) * Real.exp (2 * |h₀|)) := by gcongr; exact inv_cosh_sq_le_one _
    _ = (16 / β₀ ^ 2) * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K) +
          (16 / β₀ ^ 2) * Real.exp (2 * |h₀|) ^ 2 * Real.exp (-β₀ * K) := by ring
    _ = (16 / β₀ ^ 2) * Real.exp (2 * |h₀|) * Real.exp (-β₀ * K) +
          (16 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) := by rw [h4]
    _ ≤ (16 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) +
          (16 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) := by gcongr
    _ = (32 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) := by ring

/-- **Lemma 2.4 (`fix:lem1`)**: Deterministic two-interval separation from weighted dispersion.
For any $\beta_0 > 0$, $h_0 \in \mathbb{R}$, and $c > 0$, there exist constants
$\delta, \varepsilon, K > 0$ depending only on $\beta_0, h_0, c$ such that for every finite vertex
type $V$ and every real vector $m : V \to \mathbb{R}$ with $\widetilde{T}_V(\beta_0, h_0; m) \ge c$,
there exists $r \in \mathbb{Z}$ with $|r| \le K / \delta$,
$-K \le (r - 1)\delta < r\delta \le K$, and
$|\{i \in V : m_i \in [-K, (r-1)\delta]\}| \ge \varepsilon |V|$ and
$|\{i \in V : m_i \in [r\delta, K]\}| \ge \varepsilon |V|$. -/
theorem exists_gap_intervals_of_detTildeTN_ge {β₀ h₀ c : ℝ} (hβ₀ : 0 < β₀) (hc : 0 < c) :
    ∃ δ ε K : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < K ∧
      ∀ {V : Type*} [Fintype V] (m : V → ℝ), c ≤ detTildeTN β₀ h₀ m →
        ∃ r : ℤ, (|r| : ℝ) ≤ K / δ ∧
          -K ≤ ((r - 1 : ℤ) : ℝ) * δ ∧
          ((r - 1 : ℤ) : ℝ) * δ < (r : ℝ) * δ ∧
          (r : ℝ) * δ ≤ K ∧
          ε * (Fintype.card V : ℝ) ≤
            ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc (-K) (((r - 1 : ℤ) : ℝ) * δ)).card : ℝ) ∧
          ε * (Fintype.card V : ℝ) ≤
            ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc ((r : ℝ) * δ) K).card : ℝ) := by
  let A : ℝ := (64 / β₀ ^ 2) * Real.exp (4 * |h₀|)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let K : ℝ := max 1 ((Real.log (2 * A / c) + 1) / β₀)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_tail : A * Real.exp (-β₀ * K) ≤ c / 2 := by
    have hβK : Real.log (2 * A / c) ≤ β₀ * K := by
      linarith [(div_le_iff₀ hβ₀).mp (le_max_right 1 ((Real.log (2 * A / c) + 1) / β₀))]
    have hexp : 2 * A / c ≤ Real.exp (β₀ * K) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * A / c)]; exact Real.exp_le_exp.mpr hβK
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ hc).mp hexp]
  let η : ℝ := Real.sqrt (c / 2) / (2 * K)
  let ε : ℝ := min (η / 4) (c / (80 * K ^ 2))
  let δ : ℝ := min (Real.sqrt c / 5) (K / 2)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, ε, K, hδ_pos, hε_pos, hK_pos, fun {V} _ m hT ↦ ?_⟩
  classical
  have hNE : Nonempty V := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have h0 : detTildeTN β₀ h₀ m = 0 := by rw [detTildeTN_def]; simp [Fintype.card_eq_zero]
    linarith
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set B : Finset V := Finset.univ.filter fun i ↦ |m i| ≤ K
  have hrest_var : (c / 2) * N ^ 2 ≤ ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2 := by
    have hT_mul : c * N ^ 2 ≤ ∑ i : V, ∑ j : V,
        (Real.cosh (β₀ * m i + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * m j + h₀))⁻¹ ^ 2 *
          (m i - m j) ^ 2 := by
      rw [detTildeTN_def] at hT
      have h1 := mul_le_mul_of_nonneg_left hT (sq_nonneg N)
      have hcN : N ^ 2 * (1 / N ^ 2) = 1 := by field_simp [hN_pos.ne']
      rwa [← mul_assoc, hcN, one_mul, mul_comm] at h1
    let w : V → V → ℝ := fun i j ↦
      (Real.cosh (β₀ * m i + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * m j + h₀))⁻¹ ^ 2 * (m i - m j) ^ 2
    have hA_half : (A / 2) * Real.exp (-β₀ * K) =
        (32 / β₀ ^ 2) * Real.exp (4 * |h₀|) * Real.exp (-β₀ * K) := by dsimp only [A]; ring
    have hpt : ∀ i j : V, w i j ≤ (if i ∈ B ∧ j ∈ B then (m i - m j) ^ 2 else 0) +
        (A / 2) * Real.exp (-β₀ * K) := fun i j ↦ by
      by_cases hij : i ∈ B ∧ j ∈ B
      · simp only [hij, and_self, ↓reduceIte]
        have hprod : (Real.cosh (β₀ * m i + h₀))⁻¹ ^ 2 * (Real.cosh (β₀ * m j + h₀))⁻¹ ^ 2 ≤ 1 := by
          nlinarith [inv_cosh_sq_le_one (β₀ * m i + h₀), inv_cosh_sq_le_one (β₀ * m j + h₀),
            sq_nonneg ((Real.cosh (β₀ * m i + h₀))⁻¹), sq_nonneg ((Real.cosh (β₀ * m j + h₀))⁻¹)]
        have h1 : w i j ≤ (m i - m j) ^ 2 := by dsimp only [w]; nlinarith [sq_nonneg (m i - m j)]
        linarith [show 0 ≤ (A / 2) * Real.exp (-β₀ * K) by positivity]
      · simp only [hij, ↓reduceIte, zero_add, hA_half]
        have hout : K < |m i| ∨ K < |m j| := by
          by_contra hall; push Not at hall
          exact hij ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.2⟩⟩
        rcases hout with hi | hj
        · exact tail_term_le_exp hβ₀ h₀ (m i) (m j) K hi
        · rw [show w i j = (Real.cosh (β₀ * m j + h₀))⁻¹ ^ 2 *
              (Real.cosh (β₀ * m i + h₀))⁻¹ ^ 2 * (m j - m i) ^ 2 by dsimp only [w]; ring]
          exact tail_term_le_exp hβ₀ h₀ (m j) (m i) K hj
    have hsum_bd : (∑ i : V, ∑ j : V, w i j) ≤ (∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2) +
        N ^ 2 * ((A / 2) * Real.exp (-β₀ * K)) := by
      have h1 : (∑ i : V, ∑ j : V, w i j) ≤
          ∑ i : V, ∑ j : V, ((if i ∈ B ∧ j ∈ B then (m i - m j) ^ 2 else 0) +
            (A / 2) * Real.exp (-β₀ * K)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      have h2 : (∑ i : V, ∑ j : V, if i ∈ B ∧ j ∈ B then (m i - m j) ^ 2 else 0) =
          ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2 := by
        calc (∑ i : V, ∑ j : V, if i ∈ B ∧ j ∈ B then (m i - m j) ^ 2 else 0)
            = ∑ i : V, if i ∈ B then ∑ j ∈ B, (m i - m j) ^ 2 else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by
                by_cases hi : i ∈ B <;> simp [hi, Finset.sum_ite_mem]
          _ = ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2 := by simp [Finset.sum_ite_mem]
      have h3 : (∑ i : V, ∑ j : V, ((A / 2) * Real.exp (-β₀ * K))) =
          N ^ 2 * ((A / 2) * Real.exp (-β₀ * K)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
      simpa only [Finset.sum_add_distrib, h2, h3] using h1
    nlinarith [sq_nonneg N]
  have hB_card : η * N ≤ (B.card : ℝ) := by
    have hle : ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2 ≤ (B.card : ℝ) ^ 2 * (2 * K) ^ 2 := by
      calc ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2
          ≤ ∑ _ ∈ B, ∑ _ ∈ B, (2 * K) ^ 2 := Finset.sum_le_sum fun i hi ↦
            Finset.sum_le_sum fun j hj ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (le_trans (abs_sub _ _) (by linarith [(Finset.mem_filter.mp hi).2,
                  (Finset.mem_filter.mp hj).2])) 2
        _ = (B.card : ℝ) ^ 2 * (2 * K) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hsq : (η * N) ^ 2 ≤ (B.card : ℝ) ^ 2 := by
      have heq : (η * N) ^ 2 * (2 * K) ^ 2 = (c / 2) * N ^ 2 := by
        dsimp only [η]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ c / 2)]
        field_simp [hK_pos.ne']
      exact le_of_mul_le_mul_right (by linarith : (η * N) ^ 2 * (2 * K) ^ 2 ≤
        (B.card : ℝ) ^ 2 * (2 * K) ^ 2) (by positivity)
    have habs := abs_le_of_sq_le_sq hsq (Nat.cast_nonneg B.card)
    rwa [abs_of_nonneg (by positivity)] at habs
  let lo : ℤ := ⌊-K / δ⌋; let hi : ℤ := ⌈K / δ⌉
  let S : Finset ℤ := (Finset.Icc lo hi).filter fun s ↦
    ε * N ≤ ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc ((s : ℝ) * δ) K).card : ℝ)
  have hlo_mem : lo ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
    · have hdiv : -K / δ ≤ K / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
      exact_mod_cast le_trans (Int.floor_le (-K / δ)) (le_trans hdiv (Int.le_ceil (K / δ)))
    · have hsub : B ⊆ Finset.univ.filter (fun i ↦ m i ∈ Set.Icc ((lo : ℝ) * δ) K) := fun i hi_B ↦ by
        have hm := abs_le.mp (Finset.mem_filter.mp hi_B).2
        have hlo_le : (lo : ℝ) * δ ≤ -K := (le_div_iff₀ hδ_pos).mp (Int.floor_le (-K / δ))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hm.2⟩
      have hcard_le : (B.card : ℝ) ≤
          ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc ((lo : ℝ) * δ) K).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      nlinarith [min_le_left (η / 4) (c / (80 * K ^ 2))]
  have hS_ne : S.Nonempty := ⟨lo, hlo_mem⟩
  let r : ℤ := S.max' hS_ne
  have hr_mem : r ∈ S := Finset.max'_mem S hS_ne
  have hr_right : ε * N ≤
      ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc ((r : ℝ) * δ) K).card : ℝ) :=
    (Finset.mem_filter.mp hr_mem).2
  have hr_succ_lt : ((Finset.univ.filter fun i ↦
      m i ∈ Set.Icc (((r + 1 : ℤ) : ℝ) * δ) K).card : ℝ) < ε * N := by
    by_contra hge; push Not at hge
    have hne_succ : (Finset.univ.filter fun i ↦
        m i ∈ Set.Icc (((r + 1 : ℤ) : ℝ) * δ) K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hge; linarith [mul_pos hε_pos hN_pos]
    obtain ⟨i₀, hi₀⟩ := hne_succ
    have hr1_le_hi : r + 1 ≤ hi := by
      have hi₀m := (Finset.mem_filter.mp hi₀).2
      have hdiv : ((r + 1 : ℤ) : ℝ) ≤ K / δ := (le_div_iff₀ hδ_pos).mpr (le_trans hi₀m.1 hi₀m.2)
      exact_mod_cast le_trans hdiv (Int.le_ceil _)
    have hr1_ge_lo : lo ≤ r + 1 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).1; omega
    have hle := Finset.le_max' S (r + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1_ge_lo, hr1_le_hi⟩, hge⟩)
    change r + 1 ≤ r at hle; omega
  have hr_left : ε * N ≤
      ((Finset.univ.filter fun i ↦ m i ∈ Set.Icc (-K) (((r - 1 : ℤ) : ℝ) * δ)).card : ℝ) := by
    by_contra hlt; push Not at hlt
    set L : Finset V := Finset.univ.filter fun i ↦ m i ∈ Set.Icc (-K) (((r - 1 : ℤ) : ℝ) * δ)
    set U : Finset V := Finset.univ.filter fun i ↦ m i ∈ Set.Icc (((r + 1 : ℤ) : ℝ) * δ) K
    set Mid : Finset V := Finset.univ.filter fun i ↦
      m i ∈ Set.Icc (((r - 1 : ℤ) : ℝ) * δ) (((r + 1 : ℤ) : ℝ) * δ)
    set Out : Finset V := L ∪ U
    have hOut_card : (Out.card : ℝ) < 2 * ε * N := by
      have h1 : (Out.card : ℝ) ≤ (L.card : ℝ) + (U.card : ℝ) := by
        exact_mod_cast Finset.card_union_le L U
      linarith
    have hB_sub : ∀ i ∈ B, i ∈ Out ∨ i ∈ Mid := fun i hi_B ↦ by
      have hm := abs_le.mp (Finset.mem_filter.mp hi_B).2
      by_cases h1 : m i ≤ ((r - 1 : ℤ) : ℝ) * δ
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1, h1⟩))
      · by_cases h2 : ((r + 1 : ℤ) : ℝ) * δ ≤ m i
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hm.2⟩))
        · push Not at h1 h2; exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le, h2.le⟩)
    have hpair_bd : ∀ i ∈ B, ∀ j ∈ B, (m i - m j) ^ 2 ≤
        (if i ∈ Out then (2 * K) ^ 2 else 0) + (if j ∈ Out then (2 * K) ^ 2 else 0) +
          (2 * δ) ^ 2 := fun i hi_B j hj_B ↦ by
      have h2K : (m i - m j) ^ 2 ≤ (2 * K) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sub _ _)
          (by linarith [(Finset.mem_filter.mp hi_B).2, (Finset.mem_filter.mp hj_B).2])) 2
      by_cases hiO : i ∈ Out
      · simp only [hiO, ↓reduceIte]
        have : 0 ≤ if j ∈ Out then (2 * K) ^ 2 else 0 := by split_ifs <;> positivity
        linarith [sq_nonneg (2 * δ)]
      · simp only [hiO, ↓reduceIte, zero_add]
        by_cases hjO : j ∈ Out
        · simp only [hjO, ↓reduceIte]; linarith [sq_nonneg (2 * δ)]
        · simp only [hjO, ↓reduceIte, zero_add]
          have hmiM := (Finset.mem_filter.mp ((hB_sub i hi_B).resolve_left hiO)).2
          have hmjM := (Finset.mem_filter.mp ((hB_sub j hj_B).resolve_left hjO)).2
          have hspan : ((r + 1 : ℤ) : ℝ) * δ - ((r - 1 : ℤ) : ℝ) * δ = 2 * δ := by push_cast; ring
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hmiM.1, hmjM.2], by linarith [hmiM.2, hmjM.1]⟩) 2
    have hsum_le : ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2 ≤
        2 * N * (Out.card : ℝ) * (2 * K) ^ 2 + N ^ 2 * (2 * δ) ^ 2 := by
      have hnn : ∀ i j : V, 0 ≤ (if i ∈ Out then (2 * K) ^ 2 else 0) +
          (if j ∈ Out then (2 * K) ^ 2 else 0) + (2 * δ) ^ 2 := fun _ _ ↦ by
        split_ifs <;> positivity
      calc ∑ i ∈ B, ∑ j ∈ B, (m i - m j) ^ 2
          ≤ ∑ i ∈ B, ∑ j ∈ B, ((if i ∈ Out then (2 * K) ^ 2 else 0) +
              (if j ∈ Out then (2 * K) ^ 2 else 0) + (2 * δ) ^ 2) :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair_bd i hi j hj
        _ ≤ ∑ i : V, ∑ j : V, ((if i ∈ Out then (2 * K) ^ 2 else 0) +
              (if j ∈ Out then (2 * K) ^ 2 else 0) + (2 * δ) ^ 2) :=
            le_trans (Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ ↦ hnn i j)
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun i _ _ ↦
                Finset.sum_nonneg fun j _ ↦ hnn i j)
        _ = 2 * N * (Out.card : ℝ) * (2 * K) ^ 2 + N ^ 2 * (2 * δ) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, N]; ring
    have hI : 2 * N * (Out.card : ℝ) * (2 * K) ^ 2 ≤ (c / 5) * N ^ 2 := by
      have hOut_le : (Out.card : ℝ) ≤ 2 * (c / (80 * K ^ 2)) * N := by
        have hεK : ε ≤ c / (80 * K ^ 2) := min_le_right _ _
        nlinarith
      have h1 : 2 * N * (Out.card : ℝ) * (2 * K) ^ 2 ≤
          2 * N * (2 * (c / (80 * K ^ 2)) * N) * (2 * K) ^ 2 := by gcongr
      have h2 : 2 * N * (2 * (c / (80 * K ^ 2)) * N) * (2 * K) ^ 2 = (c / 5) * N ^ 2 := by
        field_simp [hK_pos.ne']; ring
      linarith
    have hII : N ^ 2 * (2 * δ) ^ 2 ≤ (c / 5) * N ^ 2 := by
      have hδ2 : (2 * δ) ^ 2 ≤ c / 5 := by
        have h1 : (2 * δ) ^ 2 ≤ (2 * (Real.sqrt c / 5)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [min_le_left (Real.sqrt c / 5) (K / 2)]) 2
        have h2 : (2 * (Real.sqrt c / 5)) ^ 2 = 4 * c / 25 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hc.le]; ring
        linarith
      nlinarith [sq_nonneg N]
    nlinarith [sq_pos_of_pos hN_pos]
  have hnonempty : ∀ s : Finset V, ε * N ≤ (s.card : ℝ) → s.Nonempty := fun s hs ↦ by
    rw [Finset.nonempty_iff_ne_empty]; intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hs; linarith [mul_pos hε_pos hN_pos]
  obtain ⟨iL, hiL⟩ := hnonempty _ hr_left
  obtain ⟨iR, hiR⟩ := hnonempty _ hr_right
  have hL_bd : -K ≤ ((r - 1 : ℤ) : ℝ) * δ :=
    le_trans (Finset.mem_filter.mp hiL).2.1 (Finset.mem_filter.mp hiL).2.2
  have hR_bd : (r : ℝ) * δ ≤ K :=
    le_trans (Finset.mem_filter.mp hiR).2.1 (Finset.mem_filter.mp hiR).2.2
  have hstep : ((r - 1 : ℤ) : ℝ) * δ < (r : ℝ) * δ := by push_cast; nlinarith
  have hr_abs : (|r| : ℝ) ≤ K / δ := by
    rw [le_div_iff₀ hδ_pos]
    have habs_mul : |(r : ℝ) * δ| ≤ K := abs_le.mpr ⟨by linarith, hR_bd⟩
    rw [abs_mul, abs_of_pos hδ_pos] at habs_mul
    simpa [Int.cast_abs] using habs_mul
  exact ⟨r, hr_abs, hL_bd, hstep, hR_bd, hr_left, hr_right⟩

end Lemma24

/-! ### 3. Smooth $C^2$ Quintic Hermite Step Bump Functions -/

section SmoothStep

private noncomputable def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

private noncomputable def hermiteStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4

private noncomputable def hermiteStepDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t - 180 * t ^ 2 + 120 * t ^ 3

private lemma hermiteStep_poly_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteStep t = 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 := by
  dsimp only [hermiteStep]; split_ifs with ht0 ht1
  · have := le_antisymm ht0 h0; subst this; norm_num
  · have := le_antisymm h1 ht1; subst this; norm_num
  · rfl

private lemma hermiteStepDeriv_poly_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteStepDeriv t = 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 := by
  dsimp only [hermiteStepDeriv]; split_ifs with ht0 ht1
  · have := le_antisymm ht0 h0; subst this; norm_num
  · have := le_antisymm h1 ht1; subst this; norm_num
  · rfl

private lemma hermiteStepDeriv2_poly_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    hermiteStepDeriv2 t = 60 * t - 180 * t ^ 2 + 120 * t ^ 3 := by
  dsimp only [hermiteStepDeriv2]; split_ifs with ht0 ht1
  · have := le_antisymm ht0 h0; subst this; norm_num
  · have := le_antisymm h1 ht1; subst this; norm_num
  · rfl

private lemma hermiteStep_bounds (t : ℝ) : 0 ≤ hermiteStep t ∧ hermiteStep t ≤ 1 := by
  dsimp only [hermiteStep]; split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    have hlow : 0 ≤ t ^ 3 * (10 - 15 * t + 6 * t ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith [sq_nonneg (2 * t - 5 / 2)])
    have hhi : 0 ≤ (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) :=
      mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    exact ⟨by linarith, by linarith⟩

private lemma hermiteStepDeriv_abs_le (t : ℝ) : |hermiteStepDeriv t| ≤ 30 := by
  dsimp only [hermiteStepDeriv]; split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    rw [show 30 * t ^ 2 - 60 * t ^ 3 + 30 * t ^ 4 = 30 * t ^ 2 * (1 - t) ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t, sq_nonneg (1 - t)]

private lemma hermiteStepDeriv2_abs_le (t : ℝ) : |hermiteStepDeriv2 t| ≤ 60 := by
  dsimp only [hermiteStepDeriv2]; split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    rw [show 60 * t - 180 * t ^ 2 + 120 * t ^ 3 = 60 * (t * (1 - t)) * (1 - 2 * t) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 60)]
    have ht : 0 ≤ t * (1 - t) := by nlinarith
    have ht_le : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg t]
    have h2t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg ht]; nlinarith [abs_nonneg (1 - 2 * t)]

private lemma hasDerivAt_piecewise_01 {f f' p p' : ℝ → ℝ} {cL cR : ℝ}
    (hL : ∀ x ≤ 0, f x = cL) (hR : ∀ x ≥ 1, f x = cR) (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = p x)
    (hf'L : ∀ x ≤ 0, f' x = 0) (hf'R : ∀ x ≥ 1, f' x = 0)
    (hf'M : ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x = p' x)
    (hp : ∀ x, HasDerivAt p (p' x) x) (hp0 : p' 0 = 0) (hp1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt f (f' t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [hf'L t ht0.le]
    exact (hasDerivAt_const t cL).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds ht0) fun x hx ↦ hL x (le_of_lt hx))
  · rw [hf'L 0 le_rfl]
    have h1 : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) cL).hasDerivWithinAt.congr (fun x hx ↦ hL x hx) (hL 0 le_rfl)
    have h2 : HasDerivWithinAt f 0 (Set.Icc 0 1) 0 :=
      ((hp 0).congr_deriv hp0).hasDerivWithinAt.congr (fun x hx ↦ hM x hx)
        (hM 0 ⟨le_rfl, zero_le_one⟩)
    have h2' : HasDerivWithinAt f 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_inter' (Icc_mem_nhdsGE zero_lt_one)).mp
        (by rwa [show Set.Ici (0 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 1 from
          Set.inter_eq_right.mpr fun _ hx ↦ hx.1])
    have hu := h1.union h2'; rw [Set.Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [hf'M t ⟨ht0.le, ht1.le⟩]
      exact (hp t).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds ht0 ht1) fun x hx ↦ hM x ⟨hx.1.le, hx.2.le⟩)
    · rw [hf'R 1 le_rfl]
      have h1 : HasDerivWithinAt f 0 (Set.Icc 0 1) 1 :=
        ((hp 1).congr_deriv hp1).hasDerivWithinAt.congr (fun x hx ↦ hM x hx)
          (hM 1 ⟨zero_le_one, le_rfl⟩)
      have h1' : HasDerivWithinAt f 0 (Set.Iic 1) 1 :=
        (hasDerivWithinAt_inter' (Icc_mem_nhdsLE zero_lt_one)).mp
          (by rwa [show Set.Iic (1 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 1 from
            Set.inter_eq_right.mpr fun _ hx ↦ hx.2])
      have h2 : HasDerivWithinAt f 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) cR).hasDerivWithinAt.congr (fun x hx ↦ hR x hx) (hR 1 le_rfl)
      have hu := h1'.union h2; rw [Set.Iic_union_Ici] at hu; exact hu.hasDerivAt Filter.univ_mem
    · rw [hf'R t ht1.le]
      exact (hasDerivAt_const t cR).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds ht1) fun x hx ↦ hR x (le_of_lt hx))

private lemma hasDerivAt_hermiteStep (t : ℝ) : HasDerivAt hermiteStep (hermiteStepDeriv t) t :=
  hasDerivAt_piecewise_01
    (p := fun x ↦ 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5)
    (p' := fun x ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4) (cL := 0) (cR := 1)
    (fun x hx ↦ by simp [hermiteStep, hx])
    (fun x hx ↦ by
      have h0 : ¬ x ≤ 0 := by linarith
      have h1 : 1 ≤ x := hx
      simp [hermiteStep, h0, h1])
    (fun _ hx ↦ hermiteStep_poly_eq hx.1 hx.2)
    (fun x hx ↦ by simp [hermiteStepDeriv, hx])
    (fun x hx ↦ by
      have h0 : ¬ x ≤ 0 := by linarith
      have h1 : 1 ≤ x := hx
      simp [hermiteStepDeriv, h0, h1])
    (fun _ hx ↦ hermiteStepDeriv_poly_eq hx.1 hx.2)
    (fun x ↦ (((((hasDerivAt_pow 3 x).const_mul 10).sub ((hasDerivAt_pow 4 x).const_mul 15)).add
      ((hasDerivAt_pow 5 x).const_mul 6)).congr_deriv (by ring)))
    (by norm_num) (by norm_num) t

private lemma hasDerivAt_hermiteStepDeriv (t : ℝ) :
    HasDerivAt hermiteStepDeriv (hermiteStepDeriv2 t) t :=
  hasDerivAt_piecewise_01
    (p := fun x ↦ 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4)
    (p' := fun x ↦ 60 * x - 180 * x ^ 2 + 120 * x ^ 3) (cL := 0) (cR := 0)
    (fun x hx ↦ by simp [hermiteStepDeriv, hx])
    (fun x hx ↦ by
      have h0 : ¬ x ≤ 0 := by linarith
      have h1 : 1 ≤ x := hx
      simp [hermiteStepDeriv, h0, h1])
    (fun _ hx ↦ hermiteStepDeriv_poly_eq hx.1 hx.2)
    (fun x hx ↦ by simp [hermiteStepDeriv2, hx])
    (fun x hx ↦ by
      have h0 : ¬ x ≤ 0 := by linarith
      have h1 : 1 ≤ x := hx
      simp [hermiteStepDeriv2, h0, h1])
    (fun _ hx ↦ hermiteStepDeriv2_poly_eq hx.1 hx.2)
    (fun x ↦ (((((hasDerivAt_pow 2 x).const_mul 30).sub ((hasDerivAt_pow 3 x).const_mul 60)).add
      ((hasDerivAt_pow 4 x).const_mul 30)).congr_deriv (by ring)))
    (by norm_num) (by norm_num) t

private lemma continuous_hermiteStepDeriv2 : Continuous hermiteStepDeriv2 := by
  have h1 : ContinuousOn hermiteStepDeriv2 (Set.Iic 0) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      simp [hermiteStepDeriv2, Set.mem_Iic.mp hx]
  have h2 : ContinuousOn hermiteStepDeriv2 (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 60 * x - 180 * x ^ 2 + 120 * x ^ 3).continuousOn.congr
      fun _ hx ↦ hermiteStepDeriv2_poly_eq hx.1 hx.2
  have h3 : ContinuousOn hermiteStepDeriv2 (Set.Ici 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      have h0 : ¬ x ≤ 0 := by linarith [Set.mem_Ici.mp hx]
      simp [hermiteStepDeriv2, h0, Set.mem_Ici.mp hx]
  have h123 := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    by_cases h0 : x ≤ 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1' : x ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h1'⟩)
      · exact Or.inr (by linarith)
  rwa [huniv, continuousOn_univ] at h123

private lemma contDiff_two_hermiteStep : ContDiff ℝ 2 hermiteStep := by
  change ContDiff ℝ (1 + 1) hermiteStep
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteStep t).differentiableAt, by simp, ?_⟩
  have hd1 : deriv hermiteStep = hermiteStepDeriv :=
    funext fun t ↦ (hasDerivAt_hermiteStep t).deriv
  rw [hd1, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteStepDeriv t).differentiableAt, by simp, ?_⟩
  have hd2 : deriv hermiteStepDeriv = hermiteStepDeriv2 :=
    funext fun t ↦ (hasDerivAt_hermiteStepDeriv t).deriv
  rw [hd2]
  exact (contDiff_zero (𝕜 := ℝ)).mpr continuous_hermiteStepDeriv2

private lemma affine_hermiteStep_props (c₁ c₂ : ℝ) :
    let ρ : ℝ → ℝ := fun y ↦ hermiteStep (c₁ * y + c₂)
    ContDiff ℝ 2 ρ ∧ (∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1) ∧
      (∀ y, |deriv ρ y| ≤ 30 * |c₁|) ∧ (∀ y, |deriv (deriv ρ) y| ≤ 60 * c₁ ^ 2) := by
  intro ρ
  have hlin : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ c₁ * z + c₂) c₁ y := fun y ↦ by
    simpa using ((hasDerivAt_id y).const_mul c₁).add_const c₂
  have hd1 : ∀ y : ℝ, HasDerivAt ρ (c₁ * hermiteStepDeriv (c₁ * y + c₂)) y := fun y ↦ by
    have h1 := (hasDerivAt_hermiteStep (c₁ * y + c₂)).comp y (hlin y)
    exact h1.congr_deriv (by ring)
  have hd2 : ∀ y : ℝ, HasDerivAt (deriv ρ) (c₁ ^ 2 * hermiteStepDeriv2 (c₁ * y + c₂)) y :=
    fun y ↦ by
      rw [show deriv ρ = fun z ↦ c₁ * hermiteStepDeriv (c₁ * z + c₂) from
        funext fun z ↦ (hd1 z).deriv]
      have h1 := ((hasDerivAt_hermiteStepDeriv (c₁ * y + c₂)).comp y (hlin y)).const_mul c₁
      exact h1.congr_deriv (by ring)
  refine ⟨contDiff_two_hermiteStep.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
    fun y ↦ hermiteStep_bounds _, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [(hd1 y).deriv, abs_mul]
    nlinarith [hermiteStepDeriv_abs_le (c₁ * y + c₂), abs_nonneg c₁]
  · rw [(hd2 y).deriv, abs_mul, abs_of_nonneg (sq_nonneg c₁)]
    nlinarith [hermiteStepDeriv2_abs_le (c₁ * y + c₂), sq_nonneg c₁]

end SmoothStep

/-! ### 4. Uniform Finite-$N$ and Asymptotic MPLE Existence (Theorem 1.1) -/

section MPLEExistenceProof

private lemma one_sub_abs_tanh_pos (x : ℝ) : 0 < 1 - |Real.tanh x| := by
  have h1 : |Real.tanh x| < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
      div_lt_one (Real.cosh_pos x)]
    exact abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq x]) (Real.cosh_pos x).le
  linarith

private lemma tanh_abs_le_of_abs_le {β₀ h₀ K x : ℝ} (hβ₀ : 0 < β₀) (hx : |x| ≤ K) :
    |Real.tanh (β₀ * x + h₀)| ≤ Real.tanh (β₀ * K + |h₀|) := by
  have hu : |β₀ * x + h₀| ≤ β₀ * K + |h₀| := by
    calc |β₀ * x + h₀| ≤ |β₀ * x| + |h₀| := abs_add_le _ _
      _ = β₀ * |x| + |h₀| := by rw [abs_mul, abs_of_pos hβ₀]
      _ ≤ β₀ * K + |h₀| := by nlinarith
  have habs_tanh : |Real.tanh (β₀ * x + h₀)| = Real.tanh |β₀ * x + h₀| := by
    rcases le_total 0 (β₀ * x + h₀) with hnn | hnp
    · rw [abs_of_nonneg hnn, abs_of_nonneg (by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hnn) (Real.cosh_pos _).le)]
    · rw [abs_of_nonpos hnp, Real.tanh_neg, abs_of_nonpos (by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hnp) (Real.cosh_pos _).le)]
  rw [habs_tanh]
  have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
    (by
      rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
        funext Real.tanh_eq_sinh_div_cosh]
      exact Real.differentiable_sinh.div Real.differentiable_cosh fun y ↦ (Real.cosh_pos y).ne')
    fun z ↦ by
      have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
      have hd1 : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y) ((Real.cosh z)⁻¹ ^ 2) z := by
        refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc).congr_deriv ?_
        have hcs := Real.cosh_sq_sub_sinh_sq z; rw [inv_pow]; field_simp [hc]; linarith
      have hd : HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z := by
        simpa only [← Real.tanh_eq_sinh_div_cosh] using hd1
      rw [hd.deriv]; positivity
  exact hmono hu

private lemma prob_all_same_sign_on_bump_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {β₀ h₀ M_J K ε κ D₁ D₂ C₀ : ℝ}
    (hβ₀ : 0 < β₀) (hε : 0 < ε) (hκ : 0 < κ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hC₀ : 0 < C₀)
    {J : Matrix V V ℝ} (hJnorm : ‖J‖ ≤ M_J)
    (hlem : ∀ (f : V → Bool → ℝ → ℝ) (df d2f : V → ℝ),
      (∀ i, 0 ≤ df i) → (∀ i, 0 ≤ d2f i) →
      (∀ i b y, |f i b y| ≤ 1 * (1 + |y|)) → (∀ i b, ContDiff ℝ 2 (f i b)) →
      (∀ i b y, |deriv (f i b) y| ≤ df i) → (∀ i b y, |deriv (deriv (f i b)) y| ≤ d2f i) →
      spinGlassExpect J β₀ h₀ (fun τ ↦
          (∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β₀ h₀ f τ i)) ^ 2) ≤
        C₀ * (1 + ‖J‖ + ‖J‖ ^ 2) *
          ((Fintype.card V : ℝ) + (Fintype.card V : ℝ) * ‖J‖ ^ 2 +
            (∑ i : V, df i ^ 2) + ∑ i : V, d2f i ^ 2))
    {ρ : ℝ → ℝ} (hρ_sm : ContDiff ℝ 2 ρ) (hρ_bd : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1)
    (hρ_d1 : ∀ y, |deriv ρ y| ≤ D₁) (hρ_d2 : ∀ y, |deriv (deriv ρ) y| ≤ D₂)
    {S_in S_supp : Set ℝ} [DecidablePred (· ∈ S_in)]
    (hsupp : ∀ y, y ∉ S_supp → ρ y = 0)
    (hcore : ∀ y ∈ S_in, ρ y = 1 ∧ |y| ≤ K) (hκ_le : κ = 1 - Real.tanh (β₀ * K + |h₀|))
    (b₀ : Bool) :
    (spinGlassGibbsMeasure J β₀ h₀).real
      {σ : V → Bool |
        ε * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter fun i ↦ localField J σ i ∈ S_in).card : ℝ)
        ∧ ∀ i : V, localField J σ i ∈ S_supp → σ i = b₀} ≤
      (C₀ * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) / (κ * ε) ^ 2) /
        (Fintype.card V : ℝ) := by
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let f : V → Bool → ℝ → ℝ := fun _ b y ↦ isingSpin b * ρ y
  have hf_diff : ∀ σ i, f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i =
      ρ (localField J σ i) * (isingSpin (σ i) - Real.tanh (β₀ * localField J σ i + h₀)) :=
    fun σ i ↦ by
      rw [condLocalExpect_eq_sigmoid_combo]; simp only [f, isingSpin_true, isingSpin_false]; ring
  set E : Set (V → Bool) := {σ : V → Bool |
    ε * N ≤ ((Finset.univ.filter fun i ↦ localField J σ i ∈ S_in).card : ℝ) ∧
    ∀ i : V, localField J σ i ∈ S_supp → σ i = b₀}
  have hE_lb : ∀ σ ∈ E, (κ * ε * N) ^ 2 ≤
      (∑ i : V, (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i)) ^ 2 := by
    intro σ ⟨hcard, hsame⟩
    set s₀ : ℝ := isingSpin b₀; have hs₀_sq : s₀ ^ 2 = 1 := isingSpin_sq b₀
    have hterm_nn : ∀ i : V,
        0 ≤ s₀ * (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i) := fun i ↦ by
      rw [hf_diff]
      by_cases hmem : localField J σ i ∈ S_supp
      · rw [hsame i hmem]
        have h1 : s₀ * (ρ (localField J σ i) * (s₀ - Real.tanh (β₀ * localField J σ i + h₀))) =
            ρ (localField J σ i) * (1 - s₀ * Real.tanh (β₀ * localField J σ i + h₀)) := by
          linear_combination ρ (localField J σ i) * (by rwa [← sq] : s₀ * s₀ = 1)
        rw [h1]
        have ht : s₀ * Real.tanh (β₀ * localField J σ i + h₀) ≤ 1 := by
          have h2 : |s₀ * Real.tanh (β₀ * localField J σ i + h₀)| ≤ 1 := by
            rw [abs_mul, show |s₀| = 1 from abs_isingSpin b₀, one_mul]
            exact le_of_lt (by linarith [one_sub_abs_tanh_pos (β₀ * localField J σ i + h₀)])
          exact (abs_le.mp h2).2
        exact mul_nonneg (hρ_bd _).1 (by linarith)
      · rw [hsupp _ hmem]; simp
    have hcore_lb : ∀ i ∈ Finset.univ.filter (fun i ↦ localField J σ i ∈ S_in),
        κ ≤ s₀ * (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i) := fun i hi ↦ by
      have hin := (Finset.mem_filter.mp hi).2
      have hρ1 : ρ (localField J σ i) = 1 := (hcore _ hin).1
      have hmem : localField J σ i ∈ S_supp := by by_contra hnot; have := hsupp _ hnot; linarith
      rw [hf_diff, hρ1, one_mul, hsame i hmem]
      have h1 : s₀ * (s₀ - Real.tanh (β₀ * localField J σ i + h₀)) =
          1 - s₀ * Real.tanh (β₀ * localField J σ i + h₀) := by
        have : s₀ * s₀ = 1 := by rwa [← sq]
        linarith
      rw [h1, hκ_le]
      have h2 : s₀ * Real.tanh (β₀ * localField J σ i + h₀) ≤ Real.tanh (β₀ * K + |h₀|) :=
        le_trans (le_abs_self _) (by
          rw [abs_mul, show |s₀| = 1 from abs_isingSpin b₀, one_mul]
          exact tanh_abs_le_of_abs_le hβ₀ (hcore _ hin).2)
      linarith
    have hsum_ge : κ * ε * N ≤
        s₀ * ∑ i : V, (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i) := by
      rw [Finset.mul_sum]
      calc κ * ε * N
          ≤ κ * ((Finset.univ.filter fun i ↦ localField J σ i ∈ S_in).card : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hcard hκ.le]
        _ = ∑ _ ∈ Finset.univ.filter (fun i ↦ localField J σ i ∈ S_in), κ := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ localField J σ i ∈ S_in),
              s₀ * (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i) :=
            Finset.sum_le_sum hcore_lb
        _ ≤ ∑ i : V, s₀ * (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hterm_nn i
    have hsq := pow_le_pow_left₀ (by positivity) hsum_ge 2
    calc (κ * ε * N) ^ 2
        ≤ (s₀ * ∑ i : V, (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i)) ^ 2 := hsq
      _ = (∑ i : V, (f i (σ i) (localField J σ i) - condLocalExpect J β₀ h₀ f σ i)) ^ 2 := by
          rw [mul_pow, hs₀_sq, one_mul]
  have hd1_f : ∀ (i : V) (b : Bool), deriv (f i b) = fun y ↦ isingSpin b * deriv ρ y :=
    fun _ b ↦ funext fun y ↦ ((hρ_sm.differentiable (by norm_num) y).hasDerivAt.const_mul _).deriv
  have hd2_f : ∀ (i : V) (b : Bool),
      deriv (deriv (f i b)) = fun y ↦ isingSpin b * deriv (deriv ρ) y := fun i b ↦ by
    rw [hd1_f i b]
    exact funext fun y ↦ by
      have h2 : ContDiff ℝ (1 + 1) ρ := hρ_sm
      exact (((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
        y).hasDerivAt.const_mul _).deriv
  have hmom := hlem f (fun _ ↦ D₁) (fun _ ↦ D₂) (fun _ ↦ hD₁) (fun _ ↦ hD₂)
    (fun _ b y ↦ by
      simp only [f, abs_mul, abs_isingSpin, one_mul, abs_of_nonneg (hρ_bd y).1]
      linarith [(hρ_bd y).2, abs_nonneg y])
    (fun _ _ ↦ contDiff_const.mul hρ_sm)
    (fun i b y ↦ by rw [hd1_f i b, abs_mul, abs_isingSpin, one_mul]; exact hρ_d1 y)
    (fun i b y ↦ by rw [hd2_f i b, abs_mul, abs_isingSpin, one_mul]; exact hρ_d2 y)
  have hJsq : ‖J‖ ^ 2 ≤ M_J ^ 2 := pow_le_pow_left₀ (norm_nonneg J) hJnorm 2
  have hM_nn : 0 ≤ M_J := le_trans (norm_nonneg J) hJnorm
  have hmom_bd : spinGlassExpect J β₀ h₀ (fun τ ↦
      (∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β₀ h₀ f τ i)) ^ 2) ≤
      C₀ * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) * N := by
    have hfac2 : N + N * ‖J‖ ^ 2 + (∑ _ : V, D₁ ^ 2) + (∑ _ : V, D₂ ^ 2) ≤
        (1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) * N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith
    calc spinGlassExpect J β₀ h₀ _
        ≤ C₀ * (1 + ‖J‖ + ‖J‖ ^ 2) *
            (N + N * ‖J‖ ^ 2 + (∑ _ : V, D₁ ^ 2) + ∑ _ : V, D₂ ^ 2) := hmom
      _ ≤ C₀ * (1 + M_J + M_J ^ 2) * ((1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) * N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₀.le) hfac2
            (by positivity) (by positivity)
      _ = C₀ * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) * N := by ring
  have hmarkov : (κ * ε * N) ^ 2 * (spinGlassGibbsMeasure J β₀ h₀).real E ≤
      spinGlassExpect J β₀ h₀ (fun τ ↦
        (∑ i : V, (f i (τ i) (localField J τ i) - condLocalExpect J β₀ h₀ f τ i)) ^ 2) := by
    rw [spinGlassExpect_eq_integral]
    calc (κ * ε * N) ^ 2 * (spinGlassGibbsMeasure J β₀ h₀).real E
        = ∫ _ in E, (κ * ε * N) ^ 2 ∂spinGlassGibbsMeasure J β₀ h₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ σ in E, (∑ i : V, (f i (σ i) (localField J σ i) -
            condLocalExpect J β₀ h₀ f σ i)) ^ 2 ∂spinGlassGibbsMeasure J β₀ h₀ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            Integrable.of_finite.integrableOn MeasurableSet.of_discrete hE_lb
      _ ≤ ∫ σ, (∑ i : V, (f i (σ i) (localField J σ i) -
            condLocalExpect J β₀ h₀ f σ i)) ^ 2 ∂spinGlassGibbsMeasure J β₀ h₀ :=
          setIntegral_le_integral Integrable.of_finite
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hle_tot := le_trans hmarkov hmom_bd
  rw [div_div, le_div_iff₀ (by positivity : 0 < (κ * ε) ^ 2 * N)]
  rw [show (κ * ε * N) ^ 2 * (spinGlassGibbsMeasure J β₀ h₀).real E =
    ((spinGlassGibbsMeasure J β₀ h₀).real E * ((κ * ε) ^ 2 * N)) * N by ring] at hle_tot
  exact le_of_mul_le_mul_right hle_tot hN_pos

/-- **Uniform finite-volume MPLE existence bound** (Section 2.2, lines 1063–1095):
for any $\beta_0 > 0$, $h_0 \in \mathbb{R}$, $M_J \ge 0$, and $c > 0$, there exists a constant
$C_{\mathrm{ex}} > 0$ depending only on $\beta_0, h_0, M_J, c$ such that for every nonempty finite
vertex type $V$ and every symmetric zero-diagonal coupling $J : \mathrm{Matrix}\,V\,V\,\mathbb{R}$
with $\|J\| \le M_J$,
$$P_{\beta_0, h_0}\bigl(\neg \exists p,\ \mathrm{IsMPLE}(J, \sigma, p)\bigr) \le
P_{\beta_0, h_0}\bigl(\widetilde{T}_V(\beta_0, h_0 \mid \sigma) < c\bigr) +
\frac{C_{\mathrm{ex}}}{|V|}.$$ -/
theorem prob_not_exists_isMPLE_le_of_norm_le {β₀ h₀ M_J c : ℝ}
    (hβ₀ : 0 < β₀) (hM : 0 ≤ M_J) (hc : 0 < c) :
    ∃ C_ex : ℝ, 0 < C_ex ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {J : Matrix V V ℝ}
        (_hJsymm : J.IsSymm) (_hJdiag : ∀ k, J k k = 0) (_hJnorm : ‖J‖ ≤ M_J),
        (spinGlassGibbsMeasure J β₀ h₀).real {σ | ¬ ∃ p : ℝ × ℝ, IsMPLE J σ p} ≤
          (spinGlassGibbsMeasure J β₀ h₀).real {σ | tildeTN J σ β₀ h₀ < c} +
            C_ex / (Fintype.card V : ℝ) := by
  obtain ⟨δ, ε, K, hδ, hε, hK, hgap⟩ := exists_gap_intervals_of_detTildeTN_ge (h₀ := h₀) hβ₀ hc
  obtain ⟨C₀, hC₀, hlem⟩ := spinGlassExpect_sq_sum_sub_condLocalExpect_le hβ₀ zero_lt_one
  let κ : ℝ := 1 - Real.tanh (β₀ * K + |h₀|)
  have hκ_pos : 0 < κ := by
    have h1 := one_sub_abs_tanh_pos (β₀ * K + |h₀|)
    have ht_nn : 0 ≤ Real.tanh (β₀ * K + |h₀|) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
    rwa [abs_of_nonneg ht_nn] at h1
  let D₁ : ℝ := 90 / δ; let D₂ : ℝ := 540 / δ ^ 2
  have hD₁_nn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hD₂_nn : 0 ≤ D₂ := by dsimp only [D₂]; positivity
  let Rset : Finset ℤ := Finset.Icc (-⌊K / δ⌋) ⌊K / δ⌋
  let C_single : ℝ :=
    C₀ * (1 + M_J + M_J ^ 2) * (1 + M_J ^ 2 + D₁ ^ 2 + D₂ ^ 2) / (κ * ε) ^ 2
  let C_ex : ℝ := (4 * (Rset.card : ℝ) + 1) * C_single
  have hC_single_pos : 0 < C_single := by dsimp only [C_single]; positivity
  refine ⟨C_ex, by dsimp only [C_ex]; positivity, fun {V} _ _ _ {J} hJsymm hJdiag hJnorm ↦ ?_⟩
  set μ := spinGlassGibbsMeasure J β₀ h₀
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let aOf : ℤ → ℝ := fun r ↦ ((r - 1 : ℤ) : ℝ) * δ
  let badL : ℤ → Bool → Set (V → Bool) := fun r b₀ ↦
    {σ | ε * N ≤ ((Finset.univ.filter fun i ↦ localField J σ i ∈ Set.Icc (-K) (aOf r)).card : ℝ)
      ∧ ∀ i : V, localField J σ i ∈ Set.Iic (aOf r + δ / 3) → σ i = b₀}
  let badR : ℤ → Bool → Set (V → Bool) := fun r b₀ ↦
    {σ | ε * N ≤ ((Finset.univ.filter fun i ↦ localField J σ i ∈ Set.Icc (aOf r + δ) K).card : ℝ)
      ∧ ∀ i : V, localField J σ i ∈ Set.Ici (aOf r + 2 * δ / 3) → σ i = b₀}
  let badAll : ℤ → Set (V → Bool) := fun r ↦
    badL r true ∪ badL r false ∪ badR r true ∪ badR r false
  have hsub : {σ : V → Bool | ¬ ∃ p : ℝ × ℝ, IsMPLE J σ p} ⊆
      {σ : V → Bool | tildeTN J σ β₀ h₀ < c} ∪ ⋃ r ∈ Rset, badAll r := by
    intro σ hnoMPLE
    by_cases hT : tildeTN J σ β₀ h₀ < c
    · exact Set.mem_union_left _ hT
    · right; push Not at hT
      rw [tildeTN_eq_detTildeTN] at hT
      obtain ⟨r, hr_abs, _, _, _, hL_card, hR_card⟩ := hgap (localField J σ) hT
      have hr_mem : r ∈ Rset := by
        have habs_int : |r| ≤ ⌊K / δ⌋ := Int.le_floor.mpr (by simpa [Int.cast_abs] using hr_abs)
        exact Finset.mem_Icc.mpr (abs_le.mp habs_int)
      refine Set.mem_biUnion hr_mem ?_
      have ha_succ : aOf r + δ = (r : ℝ) * δ := by dsimp only [aOf]; push_cast; ring
      by_contra hnotbad
      have hLt : σ ∉ badL r true := fun h ↦ hnotbad (Or.inl (Or.inl (Or.inl h)))
      have hLf : σ ∉ badL r false := fun h ↦ hnotbad (Or.inl (Or.inl (Or.inr h)))
      have hRt : σ ∉ badR r true := fun h ↦ hnotbad (Or.inl (Or.inr h))
      have hRf : σ ∉ badR r false := fun h ↦ hnotbad (Or.inr h)
      have hR_card' : ε * N ≤
          ((Finset.univ.filter fun i ↦ localField J σ i ∈ Set.Icc (aOf r + δ) K).card : ℝ) := by
        rwa [ha_succ]
      have hExL : ∀ b₀ : Bool, σ ∉ badL r b₀ →
          ∃ i : V, σ i = !b₀ ∧ localField J σ i ≤ aOf r + δ / 3 := fun b₀ hnb ↦ by
        have hnotall : ¬ ∀ i : V, localField J σ i ∈ Set.Iic (aOf r + δ / 3) → σ i = b₀ :=
          fun hall ↦ hnb ⟨hL_card, hall⟩
        push Not at hnotall; obtain ⟨i, hi_s, hi_ne⟩ := hnotall
        refine ⟨i, ?_, hi_s⟩
        cases b₀ <;> cases hσ : σ i <;> first | rfl | exact (hi_ne hσ).elim
      have hExR : ∀ b₀ : Bool, σ ∉ badR r b₀ →
          ∃ i : V, σ i = !b₀ ∧ aOf r + 2 * δ / 3 ≤ localField J σ i := fun b₀ hnb ↦ by
        have hnotall : ¬ ∀ i : V, localField J σ i ∈ Set.Ici (aOf r + 2 * δ / 3) → σ i = b₀ :=
          fun hall ↦ hnb ⟨hR_card', hall⟩
        push Not at hnotall; obtain ⟨i, hi_s, hi_ne⟩ := hnotall
        refine ⟨i, ?_, hi_s⟩
        cases b₀ <;> cases hσ : σ i <;> first | rfl | exact (hi_ne hσ).elim
      obtain ⟨k, hk_spin, hk_field⟩ := hExL false hLf
      obtain ⟨l, hl_spin, hl_field⟩ := hExL true hLt
      obtain ⟨i, hi_spin, hi_field⟩ := hExR false hRf
      obtain ⟨j, hj_spin, hj_field⟩ := hExR true hRt
      simp only [Bool.not_false, Bool.not_true] at hk_spin hl_spin hi_spin hj_spin
      have hmid : aOf r + δ / 3 < aOf r + δ / 2 ∧ aOf r + δ / 2 < aOf r + 2 * δ / 3 := by
        constructor <;> linarith
      exact hnoMPLE (exists_isMPLE_of_four_sites J σ (a := aOf r + δ / 2)
        ⟨hi_spin, lt_of_lt_of_le hmid.2 hi_field⟩ ⟨hj_spin, lt_of_lt_of_le hmid.2 hj_field⟩
        ⟨hk_spin, lt_of_le_of_lt hk_field hmid.1⟩ ⟨hl_spin, lt_of_le_of_lt hl_field hmid.1⟩)
  have hfloor_mul : (⌊K / δ⌋ : ℝ) * δ ≤ K := (le_div_iff₀ hδ).mp (Int.floor_le (K / δ))
  have hbadL_le : ∀ r ∈ Rset, ∀ b₀ : Bool, μ.real (badL r b₀) ≤ C_single / N := fun r hr b₀ ↦ by
    let c₁ : ℝ := -3 / δ; let c₂ : ℝ := (3 * aOf r + δ) / δ
    let ρ : ℝ → ℝ := fun y ↦ hermiteStep (c₁ * y + c₂)
    obtain ⟨hsm, hbd, hd1, hd2⟩ := affine_hermiteStep_props c₁ c₂
    have hD1_eq : 30 * |c₁| = D₁ := by
      dsimp only [c₁, D₁]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos hδ]; ring
    rw [hD1_eq] at hd1; rw [show 60 * c₁ ^ 2 = D₂ by dsimp only [c₁, D₂]; ring] at hd2
    have hsupp : ∀ y, y ∉ Set.Iic (aOf r + δ / 3) → ρ y = 0 := fun y hy ↦ by
      simp only [Set.mem_Iic, not_le] at hy
      have hle0 : c₁ * y + c₂ ≤ 0 := by
        calc c₁ * y + c₂ = (-3 * y + (3 * aOf r + δ)) / δ := by dsimp only [c₁, c₂]; ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [ρ, hermiteStep, hle0]
    have hcore : ∀ y ∈ Set.Icc (-K) (aOf r), ρ y = 1 ∧ |y| ≤ K := fun y hy ↦ by
      have hge1 : 1 ≤ c₁ * y + c₂ := by
        calc (1 : ℝ) = δ / δ := (div_self hδ.ne').symm
          _ ≤ (-3 * y + (3 * aOf r + δ)) / δ :=
              div_le_div_of_nonneg_right (by linarith [hy.2]) hδ.le
          _ = c₁ * y + c₂ := by dsimp only [c₁, c₂]; ring
      have hnot0 : ¬ c₁ * y + c₂ ≤ 0 := by linarith
      have hr_le : (r : ℝ) ≤ (⌊K / δ⌋ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
      have ha_le : aOf r ≤ K := by dsimp only [aOf]; push_cast; nlinarith
      exact ⟨by simp [ρ, hermiteStep, hnot0, hge1], abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩⟩
    exact prob_all_same_sign_on_bump_le hβ₀ hε hκ_pos hD₁_nn hD₂_nn hC₀ hJnorm
      (fun f df d2f hdf hd2f hb hs hd1' hd2' ↦
        hlem hJsymm hJdiag h₀ f df d2f hdf hd2f hb hs hd1' hd2')
      hsm hbd hd1 hd2 hsupp hcore rfl b₀
  have hbadR_le : ∀ r ∈ Rset, ∀ b₀ : Bool, μ.real (badR r b₀) ≤ C_single / N := fun r hr b₀ ↦ by
    let c₁ : ℝ := 3 / δ; let c₂ : ℝ := -(3 * aOf r + 2 * δ) / δ
    let ρ : ℝ → ℝ := fun y ↦ hermiteStep (c₁ * y + c₂)
    obtain ⟨hsm, hbd, hd1, hd2⟩ := affine_hermiteStep_props c₁ c₂
    have hD1_eq : 30 * |c₁| = D₁ := by
      dsimp only [c₁, D₁]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hδ]; ring
    rw [hD1_eq] at hd1; rw [show 60 * c₁ ^ 2 = D₂ by dsimp only [c₁, D₂]; ring] at hd2
    have hsupp : ∀ y, y ∉ Set.Ici (aOf r + 2 * δ / 3) → ρ y = 0 := fun y hy ↦ by
      simp only [Set.mem_Ici, not_le] at hy
      have hle0 : c₁ * y + c₂ ≤ 0 := by
        calc c₁ * y + c₂ = (3 * y - (3 * aOf r + 2 * δ)) / δ := by dsimp only [c₁, c₂]; ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [ρ, hermiteStep, hle0]
    have hcore : ∀ y ∈ Set.Icc (aOf r + δ) K, ρ y = 1 ∧ |y| ≤ K := fun y hy ↦ by
      have hge1 : 1 ≤ c₁ * y + c₂ := by
        calc (1 : ℝ) = δ / δ := (div_self hδ.ne').symm
          _ ≤ (3 * y - (3 * aOf r + 2 * δ)) / δ :=
              div_le_div_of_nonneg_right (by linarith [hy.1]) hδ.le
          _ = c₁ * y + c₂ := by dsimp only [c₁, c₂]; ring
      have hnot0 : ¬ c₁ * y + c₂ ≤ 0 := by linarith
      have hr_ge : -(⌊K / δ⌋ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have ha_ge : -K ≤ aOf r + δ := by dsimp only [aOf]; push_cast; nlinarith
      exact ⟨by simp [ρ, hermiteStep, hnot0, hge1], abs_le.mpr ⟨by linarith [hy.1], hy.2⟩⟩
    exact prob_all_same_sign_on_bump_le hβ₀ hε hκ_pos hD₁_nn hD₂_nn hC₀ hJnorm
      (fun f df d2f hdf hd2f hb hs hd1' hd2' ↦
        hlem hJsymm hJdiag h₀ f df d2f hdf hd2f hb hs hd1' hd2')
      hsm hbd hd1 hd2 hsupp hcore rfl b₀
  have hunion : μ.real (⋃ r ∈ Rset, badAll r) ≤ C_ex / N := by
    calc μ.real (⋃ r ∈ Rset, badAll r)
        ≤ ∑ r ∈ Rset, μ.real (badAll r) := measureReal_biUnion_finset_le Rset badAll
      _ ≤ ∑ _ ∈ Rset, (4 * (C_single / N)) := Finset.sum_le_sum fun r hr ↦ by
          linarith [measureReal_union_le (μ := μ)
              (badL r true ∪ badL r false ∪ badR r true) (badR r false),
            measureReal_union_le (μ := μ) (badL r true ∪ badL r false) (badR r true),
            measureReal_union_le (μ := μ) (badL r true) (badL r false),
            hbadL_le r hr true, hbadL_le r hr false, hbadR_le r hr true, hbadR_le r hr false]
      _ = (4 * (Rset.card : ℝ)) * (C_single / N) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ C_ex / N := by
          dsimp only [C_ex]; rw [mul_div_assoc]; nlinarith [show 0 ≤ C_single / N by positivity]
  exact le_trans (measureReal_mono hsub) (le_trans (measureReal_union_le _ _) (by linarith))

/-- **Theorem 1.1 (`thm:exs-cons`, existence part)**: under bounded operator norms $\|J_n\| = O(1)$,
growing system size $|V_n| \to \infty$, and $\widetilde{T}_{V_n}(\beta_0, h_0 \mid \sigma) =
\Omega_p(1)$, the Gibbs probability that a unique MPLE exists tends to $1$. -/
theorem tendsto_prob_exists_isMPLE_one {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {J : ∀ n, Matrix (V n) (V n) ℝ} {β₀ h₀ : ℝ} (hβ₀ : 0 < β₀)
    (hJsymm : ∀ᶠ n in l, (J n).IsSymm) (hJdiag : ∀ᶠ n in l, ∀ k, J n k k = 0)
    (hJnorm : ∃ M : ℝ, ∀ᶠ n in l, ‖J n‖ ≤ M)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) l atTop)
    (htilde : IsBoundedAwayInProb (fun n ↦ spinGlassGibbsMeasure (J n) β₀ h₀) l
      (fun n σ ↦ tildeTN (J n) σ β₀ h₀) (fun _ _ ↦ 1)) :
    Tendsto (fun n ↦ (spinGlassGibbsMeasure (J n) β₀ h₀).real {σ | ∃ p : ℝ × ℝ, IsMPLE (J n) σ p})
      l (𝓝 1) := by
  obtain ⟨M, hM_ev⟩ := hJnorm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc_pos, hc_ev⟩ := (isBoundedAwayInProb_iff _ _ _ _).mp htilde (ε / 2) (half_pos hε)
  obtain ⟨C_ex, hC_pos, hbound⟩ :=
    prob_not_exists_isMPLE_le_of_norm_le (h₀ := h₀) hβ₀ (le_max_right M 0) hc_pos
  have hN_large : ∀ᶠ n in l, max 1 (2 * C_ex / ε + 1) ≤ (Fintype.card (V n) : ℝ) :=
    hcard.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hJsymm, hJdiag, hM_ev, hc_ev, hN_large] with n hsymm hdiag hnorm htc hN
  have hN_pos : 0 < (Fintype.card (V n) : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hN)
  have : Nonempty (V n) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hN_pos)
  set μ := spinGlassGibbsMeasure (J n) β₀ h₀
  have hcompl_ex : μ.real {σ | ¬ ∃ p : ℝ × ℝ, IsMPLE (J n) σ p} =
      1 - μ.real {σ | ∃ p : ℝ × ℝ, IsMPLE (J n) σ p} := by
    simpa only [Set.compl_ofPred] using
      probReal_compl_eq_one_sub₀ (μ := μ) (s := {σ | ∃ p : ℝ × ℝ, IsMPLE (J n) σ p})
        MeasurableSet.of_discrete.nullMeasurableSet
  have hcompl_T : μ.real {σ | tildeTN (J n) σ β₀ h₀ < c} ≤ ε / 2 := by
    have hset : {σ : V n → Bool | (0 : ℝ) ≤ 1 ∧ c * 1 ≤ tildeTN (J n) σ β₀ h₀} =
        {σ : V n → Bool | c ≤ tildeTN (J n) σ β₀ h₀} := by ext σ; simp
    rw [hset] at htc
    have hc1 := probReal_compl_eq_one_sub₀ (μ := μ) (s := {σ | c ≤ tildeTN (J n) σ β₀ h₀})
      MeasurableSet.of_discrete.nullMeasurableSet
    have hceq : ({σ : V n → Bool | c ≤ tildeTN (J n) σ β₀ h₀})ᶜ =
        {σ : V n → Bool | tildeTN (J n) σ β₀ h₀ < c} := by ext σ; simp [not_le]
    rw [hceq] at hc1; linarith
  have hC_div : C_ex / (Fintype.card (V n) : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have hN2 : 2 * C_ex / ε + 1 ≤ (Fintype.card (V n) : ℝ) := le_trans (le_max_right _ _) hN
    have hmul : 2 * C_ex < ε * (Fintype.card (V n) : ℝ) := by
      have h1 := (div_le_iff₀ hε).mp (by linarith : 2 * C_ex / ε ≤ (Fintype.card (V n) : ℝ) - 1)
      nlinarith
    linarith
  have hnot_le := hbound hsymm hdiag (le_trans hnorm (le_max_left M 0))
  have hprob_le_one : μ.real {σ | ∃ p : ℝ × ℝ, IsMPLE (J n) σ p} ≤ 1 := by
    have hnn : 0 ≤ μ.real {σ | ¬ ∃ p : ℝ × ℝ, IsMPLE (J n) σ p} := measureReal_nonneg
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MPLEExistenceProof

end Papers.arxiv_2406_10760
