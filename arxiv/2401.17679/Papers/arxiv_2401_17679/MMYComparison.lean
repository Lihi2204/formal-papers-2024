module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.AlphaConvergents
public import Papers.arxiv_2401_17679.ContinuedFractionBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# MMY (1997) Lemma 1.8 and Section 5.1 Comparison for $\alpha \in [1/2, 1]$

Formalization of Marmi--Moussa--Yoccoz (1997) Lemma 1.8 relating $\alpha$-convergents to
regular continued fraction convergents for $\alpha \in [1/2, 1]$, together with Section 5.1
Lemma 5.1 (`\label{Bing1}`, `BCM.tex:1011-1065`) establishing $B_1(x) \le B_\alpha(x)$ and the
reverse $O(1)$ comparison $B_\alpha(x) \le B_1(x) + 4$.

## Main declarations

- `mmyIndex`, `mmyIndex_def`, `mmyIndex_zero`, `mmyIndex_succ`, `mmyIndex_strictMono`,
  `mmyIndex_succ_eq_add`: index map $n(k)$ with steps in $\{1, 2\}$.
- `mmyIndex_invariant_of_sign_one`, `mmyIndex_invariant_of_sign_neg_one`,
  `exists_indexMap_alpha_convergents`: MMY (1997) Lemma 1.8 for $\alpha \in [1/2, 1]$.
- `brjunoFun_one_le_brjunoFun`, `brjunoFun_le_brjunoFun_one_add`,
  `brjunoFun_le_classicalBrjunoSeries_add`, `classicalBrjunoSeries_le_brjunoFun_add`,
  `brjunoFun_ne_top_iff_brjunoFun_one_ne_top`,
  `brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top`: Lemma 5.1 and finiteness
  equivalence across $\alpha \in [1/2, 1]$.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 5.1, Lemma 5.1 (`\label{Bing1}`, `BCM.tex:1011-1065`, citing Marmi--Moussa--Yoccoz
  1997 Lemma 1.8): `mmyIndex`, `exists_indexMap_alpha_convergents`, `brjunoFun_one_le_brjunoFun`.
-/

public section

open Finset Set
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### MMY (1997) Lemma 1.8 and Section 5.1 Lemma 5.1 -/

section MMYBridgeAndLemma51

/-- Index map $n(k)$ from Marmi--Moussa--Yoccoz (1997) Lemma 1.8, matching the $k$-th
$\alpha$-convergent $(p_k, q_k)$ to the regular convergent $(P_{n(k)}, Q_{n(k)})$. -/
noncomputable def mmyIndex (α x : ℝ) : ℕ → ℕ
  | 0 => if alphaSign α x 0 = 1 then 0 else 1
  | k + 1 => mmyIndex α x k + if alphaSign α x (k + 1) = 1 then 1 else 2

theorem mmyIndex_def (α x : ℝ) (k : ℕ) :
    mmyIndex α x k = match k with
      | 0 => if alphaSign α x 0 = 1 then 0 else 1
      | r + 1 => mmyIndex α x r + if alphaSign α x (r + 1) = 1 then 1 else 2 := by
  cases k <;> rfl

@[simp]
theorem mmyIndex_zero (α x : ℝ) :
    mmyIndex α x 0 = if alphaSign α x 0 = 1 then 0 else 1 := by rfl

@[simp]
theorem mmyIndex_succ (α x : ℝ) (k : ℕ) :
    mmyIndex α x (k + 1) = mmyIndex α x k + if alphaSign α x (k + 1) = 1 then 1 else 2 := by rfl

/-- `mmyIndex α x` is strictly monotone for all parameters `α` and `x`. -/
theorem mmyIndex_strictMono (α x : ℝ) : StrictMono (mmyIndex α x) :=
  strictMono_nat_of_lt_succ fun k ↦ by simp only [mmyIndex_succ]; split_ifs <;> omega

/-- Each step of `mmyIndex α x` advances by either `1` or `2`. -/
theorem mmyIndex_succ_eq_add (α x : ℝ) (k : ℕ) :
    mmyIndex α x (k + 1) = mmyIndex α x k + 1 ∨ mmyIndex α x (k + 1) = mmyIndex α x k + 2 := by
  simp only [mmyIndex_succ]; split_ifs <;> simp

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma alphaDigit_one_succ_eq_one_of_gt_half {x : ℝ} (hx : Irrational x) {m : ℕ}
    (hm_gt : 1 / 2 < alphaOrbit 1 x m) : alphaDigit 1 x (m + 1) = 1 := by
  have hm_pos := alphaOrbit_pos_of_irrational (α := 1) hx m
  have hm_lt := alphaOrbit_one_lt_one x m
  have h1 : (1 : ℝ) < (alphaOrbit 1 x m)⁻¹ := (one_lt_inv₀ hm_pos).mpr hm_lt
  have h2 : (alphaOrbit 1 x m)⁻¹ < 2 := by rw [inv_lt_comm₀ hm_pos (by norm_num)]; linarith
  simp only [alphaDigit_succ, hm_pos.ne', ↓reduceIte, sub_add_cancel]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma one_sub_alphaOrbit_one_eq_mul {x : ℝ} (hx : Irrational x) {m : ℕ}
    (hm_gt : 1 / 2 < alphaOrbit 1 x m) :
    1 - alphaOrbit 1 x m = alphaOrbit 1 x m * alphaOrbit 1 x (m + 1) ∧
      (1 - alphaOrbit 1 x m)⁻¹ = 1 + (alphaOrbit 1 x (m + 1))⁻¹ := by
  have hd := alphaDigit_one_succ_eq_one_of_gt_half hx hm_gt
  have hm_pos := alphaOrbit_pos_of_irrational (α := 1) hx m
  have hm1_pos := alphaOrbit_pos_of_irrational (α := 1) hx (m + 1)
  have hinv := inv_alphaOrbit_eq_digit_add_sign_mul (α := 1) hm_pos.ne'
  rw [hd, alphaSign_one, Int.cast_one, one_mul] at hinv
  have hmul : alphaOrbit 1 x m * (1 + alphaOrbit 1 x (m + 1)) = 1 := by
    rw [← hinv, mul_inv_cancel₀ hm_pos.ne']
  have hsub : 1 - alphaOrbit 1 x m = alphaOrbit 1 x m * alphaOrbit 1 x (m + 1) := by linarith
  refine ⟨hsub, inv_eq_of_mul_eq_one_right ?_⟩
  rw [hsub]; field_simp [hm1_pos.ne']; linarith

private lemma mmyIndex_invariant_aux {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) :
    (alphaSign α x k = 1 →
      alphaOrbit α x k = alphaOrbit 1 x (mmyIndex α x k) ∧
      alphaNumSeq α x k = alphaNumSeq 1 x (mmyIndex α x k) ∧
      alphaDenSeq α x k = alphaDenSeq 1 x (mmyIndex α x k) ∧
      alphaNumPrev α x k = alphaNumPrev 1 x (mmyIndex α x k) ∧
      alphaDenPrev α x k = alphaDenPrev 1 x (mmyIndex α x k) ∧
      alphaBeta α x (k + 1) = alphaBeta 1 x (mmyIndex α x k + 1)) ∧
    (alphaSign α x k = -1 →
      1 ≤ mmyIndex α x k ∧
      1 / 2 < alphaOrbit 1 x (mmyIndex α x k - 1) ∧
      alphaDigit 1 x (mmyIndex α x k) = 1 ∧
      alphaOrbit α x k = 1 - alphaOrbit 1 x (mmyIndex α x k - 1) ∧
      alphaNumSeq α x k = alphaNumSeq 1 x (mmyIndex α x k) ∧
      alphaDenSeq α x k = alphaDenSeq 1 x (mmyIndex α x k) ∧
      alphaNumPrev α x k = alphaNumSeq 1 x (mmyIndex α x k) -
        alphaNumPrev 1 x (mmyIndex α x k) ∧
      alphaDenPrev α x k = alphaDenSeq 1 x (mmyIndex α x k) -
        alphaDenPrev 1 x (mmyIndex α x k) ∧
      alphaBeta α x (k + 1) = alphaBeta 1 x (mmyIndex α x k + 1)) := by
  induction k with
  | zero =>
    have hy0_lt := alphaOrbit_one_lt_one x 0
    have hy0_eq : alphaOrbit 1 x 0 = x - ⌊x⌋ := by
      rw [alphaOrbit_one_eq_iterate_gaussMap, Function.iterate_zero_apply, Int.fract]
    by_cases hy0 : alphaOrbit 1 x 0 < α
    · have hfl : ⌊x - α + 1⌋ = ⌊x⌋ :=
        Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le x], by linarith⟩
      have hd0 : alphaDigit α x 0 = ⌊x⌋ := by
        simpa [alphaDigit_zero_of_ge_half hα0] using hfl
      have hs0 : alphaSign α x 0 = 1 := by
        rw [alphaSign_zero, hd0]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.floor_le x) h
      refine ⟨fun _ ↦ ?_, fun hneg ↦ by omega⟩
      have hn0 : mmyIndex α x 0 = 0 := by rw [mmyIndex_zero, hs0]; rfl
      have hx0 : alphaOrbit α x 0 = alphaOrbit 1 x 0 := by
        rw [alphaOrbit_zero, alphaMod_of_ge_half hα0, hfl,
          abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x)), ← hy0_eq]
      rw [hn0]; refine ⟨hx0, by simp [hd0], by simp, by simp, by simp,
        by simp [alphaBeta_succ, alphaBeta_zero, hx0]⟩
    · push Not at hy0
      have hy0_ne_half : alphaOrbit 1 x 0 ≠ 1 / 2 := fun h ↦
        absurd (h ▸ irrational_alphaOrbit (α := 1) hx 0) (by simp)
      have hy0_gt : 1 / 2 < alphaOrbit 1 x 0 :=
        lt_of_le_of_ne (hα0.trans hy0) hy0_ne_half.symm
      have hfl : ⌊x - α + 1⌋ = ⌊x⌋ + 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hd0 : alphaDigit α x 0 = ⌊x⌋ + 1 := by
        simpa [alphaDigit_zero_of_ge_half hα0] using hfl
      have hs0 : alphaSign α x 0 = -1 := by
        rw [alphaSign_zero, hd0]; exact ite_eq_right_iff.mpr fun h ↦ by push_cast at h; linarith
      refine ⟨fun hpos ↦ by omega, fun _ ↦ ?_⟩
      have hn0 : mmyIndex α x 0 = 1 := by rw [mmyIndex_zero, hs0]; norm_num
      have hd1 := alphaDigit_one_succ_eq_one_of_gt_half hx hy0_gt
      have hsub := (one_sub_alphaOrbit_one_eq_mul hx hy0_gt).1
      have hx0 : alphaOrbit α x 0 = 1 - alphaOrbit 1 x 0 := by
        rw [alphaOrbit_zero, alphaMod_of_ge_half hα0, hfl, abs_of_neg (by push_cast; linarith),
          hy0_eq]
        push_cast; ring
      have hp1 : alphaNumSeq 1 x 1 = ⌊x⌋ + 1 := by
        rw [alphaNumSeq_succ, hd1, alphaSign_one, alphaNumSeq_zero, alphaNumPrev_zero,
          alphaDigit_one_zero]; ring
      have hq1 : alphaDenSeq 1 x 1 = 1 := by
        rw [alphaDenSeq_succ, hd1, alphaSign_one, alphaDenSeq_zero, alphaDenPrev_zero]; ring
      rw [hn0]
      refine ⟨le_rfl, by simpa using hy0_gt, hd1, hx0, by simp [hd0, hp1], by simp [hq1],
        by simp [hp1], by simp [hq1], ?_⟩
      rw [alphaBeta_succ, alphaBeta_zero, one_mul, hx0, hsub, alphaBeta_succ, alphaBeta_succ,
        alphaBeta_zero, one_mul]
  | succ k ih =>
    set m := mmyIndex α x k
    have hxk_ne : alphaOrbit α x k ≠ 0 := (irrational_alphaOrbit hx k).ne_zero
    let c : ℤ :=
      if alphaSign α x k = 1 then alphaDigit 1 x (m + 1) else 1 + alphaDigit 1 x (m + 1)
    have hunif :
        (alphaOrbit α x k)⁻¹ = (c : ℝ) + alphaOrbit 1 x (m + 1) ∧
        c * alphaNumSeq α x k + alphaSign α x k * alphaNumPrev α x k =
          alphaNumSeq 1 x (m + 1) ∧
        c * alphaDenSeq α x k + alphaSign α x k * alphaDenPrev α x k =
          alphaDenSeq 1 x (m + 1) ∧
        alphaNumSeq α x k = alphaNumSeq 1 x m ∧
        alphaDenSeq α x k = alphaDenSeq 1 x m ∧
        alphaBeta α x (k + 1) = alphaBeta 1 x (m + 1) := by
      have hy_ne : alphaOrbit 1 x m ≠ 0 := (irrational_alphaOrbit hx m).ne_zero
      have hstep := inv_alphaOrbit_eq_digit_add_sign_mul (α := 1) hy_ne
      rw [alphaSign_one, Int.cast_one, one_mul] at hstep
      rcases alphaSign_eq_one_or_neg_one α x k with hs | hs
      · obtain ⟨horb, hp, hq, hpp, hqp, hb⟩ := ih.1 hs
        have hc : c = alphaDigit 1 x (m + 1) := by dsimp [c]; split_ifs; rfl
        refine ⟨by rw [horb, hstep, hc], ?_, ?_, hp, hq, hb⟩
        · rw [alphaNumSeq_succ 1 x m, alphaSign_one, hp, hpp, hc, hs]
        · rw [alphaDenSeq_succ 1 x m, alphaSign_one, hq, hqp, hc, hs]
      · obtain ⟨_, hm_gt, _, horb, hp, hq, hpp, hqp, hb⟩ := ih.2 hs
        have hinv_sub := (one_sub_alphaOrbit_one_eq_mul hx hm_gt).2
        rw [show m - 1 + 1 = m by omega] at hinv_sub
        have hc : c = 1 + alphaDigit 1 x (m + 1) := by
          dsimp [c]; split_ifs <;> first | exfalso; omega | rfl
        refine ⟨?_, ?_, ?_, hp, hq, hb⟩
        · rw [horb, hinv_sub, hstep, hc]; push_cast; ring
        · rw [alphaNumSeq_succ 1 x m, alphaSign_one, hp, hpp, hc, hs]; ring
        · rw [alphaDenSeq_succ 1 x m, alphaSign_one, hq, hqp, hc, hs]; ring
    obtain ⟨hinv_k, hp_step, hq_step, hpk_eq, hqk_eq, hbeta_eq⟩ := hunif
    have hy'_pos := alphaOrbit_pos_of_irrational (α := 1) hx (m + 1)
    have hy'_lt := alphaOrbit_one_lt_one x (m + 1)
    have hstep_k := inv_alphaOrbit_eq_digit_add_sign_mul (α := α) hxk_ne
    by_cases hy' : alphaOrbit 1 x (m + 1) < α
    · have hfl : ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋ = c := by
        rw [hinv_k, show (c : ℝ) + alphaOrbit 1 x (m + 1) - α + 1 =
          (c : ℝ) + (alphaOrbit 1 x (m + 1) - α + 1) by ring, Int.floor_intCast_add]
        have h0 : ⌊alphaOrbit 1 x (m + 1) - α + 1⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
      have hd_succ : alphaDigit α x (k + 1) = c := by simpa [alphaDigit_succ, hxk_ne] using hfl
      have hs_succ : alphaSign α x (k + 1) = 1 := by
        rw [alphaSign_succ]; split_ifs with h0 hle
        · rfl
        · rfl
        · exfalso; apply hle; rw [hd_succ, hinv_k]; linarith [hy'_pos]
      refine ⟨fun _ ↦ ?_, fun hneg ↦ by omega⟩
      have hn_succ : mmyIndex α x (k + 1) = m + 1 := by rw [mmyIndex_succ, hs_succ]; rfl
      have horb_succ : alphaOrbit α x (k + 1) = alphaOrbit 1 x (m + 1) := by
        rw [hinv_k, hd_succ, hs_succ, Int.cast_one, one_mul] at hstep_k; linarith
      rw [hn_succ]
      exact ⟨horb_succ, by rw [alphaNumSeq_succ, hd_succ, hp_step],
        by rw [alphaDenSeq_succ, hd_succ, hq_step],
        by rw [alphaNumPrev_succ, hpk_eq, alphaNumPrev_succ],
        by rw [alphaDenPrev_succ, hqk_eq, alphaDenPrev_succ],
        by rw [alphaBeta_succ, hbeta_eq, horb_succ, ← alphaBeta_succ]⟩
    · push Not at hy'
      have hy'_ne_half : alphaOrbit 1 x (m + 1) ≠ 1 / 2 := fun h ↦
        absurd (h ▸ irrational_alphaOrbit (α := 1) hx (m + 1)) (by simp)
      have hy'_gt : 1 / 2 < alphaOrbit 1 x (m + 1) :=
        lt_of_le_of_ne (hα0.trans hy') hy'_ne_half.symm
      have hfl : ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋ = c + 1 := by
        rw [hinv_k, show (c : ℝ) + alphaOrbit 1 x (m + 1) - α + 1 =
          (c : ℝ) + (alphaOrbit 1 x (m + 1) - α + 1) by ring, Int.floor_intCast_add]
        have h1 : ⌊alphaOrbit 1 x (m + 1) - α + 1⌋ = 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
      have hd_succ : alphaDigit α x (k + 1) = c + 1 := by
        simpa [alphaDigit_succ, hxk_ne] using hfl
      have hs_succ : alphaSign α x (k + 1) = -1 := by
        rw [alphaSign_succ]; split_ifs with h0 hle
        · exact absurd h0 hxk_ne
        · exfalso; rw [hd_succ, hinv_k] at hle; push_cast at hle; linarith [hy'_lt]
        · rfl
      refine ⟨fun hpos ↦ by omega, fun _ ↦ ?_⟩
      have hn_succ : mmyIndex α x (k + 1) = m + 2 := by
        rw [mmyIndex_succ, hs_succ]
        change m + (if (-1 : ℤ) = 1 then 1 else 2) = m + 2; norm_num
      have hd_one := alphaDigit_one_succ_eq_one_of_gt_half hx hy'_gt
      have hsub := (one_sub_alphaOrbit_one_eq_mul hx hy'_gt).1
      have horb_succ : alphaOrbit α x (k + 1) = 1 - alphaOrbit 1 x (m + 1) := by
        rw [hinv_k, hd_succ, hs_succ] at hstep_k; push_cast at hstep_k; linarith
      have hp_next : alphaNumSeq 1 x (m + 2) = alphaNumSeq 1 x (m + 1) + alphaNumSeq 1 x m := by
        rw [alphaNumSeq_succ, hd_one, alphaSign_one, alphaNumPrev_succ]; ring
      have hq_next : alphaDenSeq 1 x (m + 2) = alphaDenSeq 1 x (m + 1) + alphaDenSeq 1 x m := by
        rw [alphaDenSeq_succ, hd_one, alphaSign_one, alphaDenPrev_succ]; ring
      rw [hn_succ]
      refine ⟨by omega, by simpa using hy'_gt, hd_one, horb_succ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [alphaNumSeq_succ, hd_succ, hp_next, ← hp_step, ← hpk_eq]; ring
      · rw [alphaDenSeq_succ, hd_succ, hq_next, ← hq_step, ← hqk_eq]; ring
      · rw [alphaNumPrev_succ, hpk_eq, alphaNumPrev_succ, hp_next]; ring
      · rw [alphaDenPrev_succ, hqk_eq, alphaDenPrev_succ, hq_next]; ring
      · rw [alphaBeta_succ, hbeta_eq, horb_succ, hsub, alphaBeta_succ 1 x (m + 2),
          alphaBeta_succ 1 x (m + 1), mul_assoc]

/-- Positive-sign branch (`alphaSign α x k = 1`) of MMY (1997) Lemma 1.8. -/
theorem mmyIndex_invariant_of_sign_one {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) (hs : alphaSign α x k = 1) :
    alphaOrbit α x k = alphaOrbit 1 x (mmyIndex α x k) ∧
    alphaNumSeq α x k = alphaNumSeq 1 x (mmyIndex α x k) ∧
    alphaDenSeq α x k = alphaDenSeq 1 x (mmyIndex α x k) ∧
    alphaNumPrev α x k = alphaNumPrev 1 x (mmyIndex α x k) ∧
    alphaDenPrev α x k = alphaDenPrev 1 x (mmyIndex α x k) ∧
    alphaBeta α x (k + 1) = alphaBeta 1 x (mmyIndex α x k + 1) :=
  (mmyIndex_invariant_aux hα0 hα1 hx k).1 hs

/-- Negative-sign branch (`alphaSign α x k = -1`) of MMY (1997) Lemma 1.8. -/
theorem mmyIndex_invariant_of_sign_neg_one {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) (hs : alphaSign α x k = -1) :
    1 ≤ mmyIndex α x k ∧
    1 / 2 < alphaOrbit 1 x (mmyIndex α x k - 1) ∧
    alphaDigit 1 x (mmyIndex α x k) = 1 ∧
    alphaOrbit α x k = 1 - alphaOrbit 1 x (mmyIndex α x k - 1) ∧
    alphaNumSeq α x k = alphaNumSeq 1 x (mmyIndex α x k) ∧
    alphaDenSeq α x k = alphaDenSeq 1 x (mmyIndex α x k) ∧
    alphaNumPrev α x k = alphaNumSeq 1 x (mmyIndex α x k) - alphaNumPrev 1 x (mmyIndex α x k) ∧
    alphaDenPrev α x k = alphaDenSeq 1 x (mmyIndex α x k) - alphaDenPrev 1 x (mmyIndex α x k) ∧
    alphaBeta α x (k + 1) = alphaBeta 1 x (mmyIndex α x k + 1) :=
  (mmyIndex_invariant_aux hα0 hα1 hx k).2 hs

/-- **MMY (1997) Lemma 1.8**: for all $\alpha \in [1/2, 1]$ and $x \in \mathbb{R} \setminus
\mathbb{Q}$, there exists a strictly increasing index map $n : \mathbb{N} \to \mathbb{N}$
with steps in $\{1, 2\}$ matching $\alpha$-convergents and orbit products to $\alpha = 1$. -/
theorem exists_indexMap_alpha_convergents {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) :
    ∃ n : ℕ → ℕ,
      StrictMono n ∧
      (∀ k : ℕ, n (k + 1) = n k + 1 ∨ n (k + 1) = n k + 2) ∧
      ∀ k : ℕ,
        alphaNumSeq α x k = alphaNumSeq 1 x (n k) ∧
        alphaDenSeq α x k = alphaDenSeq 1 x (n k) ∧
        alphaBeta α x (k + 1) = alphaBeta 1 x (n k + 1) := by
  refine ⟨mmyIndex α x, mmyIndex_strictMono α x, mmyIndex_succ_eq_add α x, fun k ↦ ?_⟩
  rcases alphaSign_eq_one_or_neg_one α x k with hs | hs
  · obtain ⟨_, hp, hq, _, _, hb⟩ := mmyIndex_invariant_of_sign_one hα0 hα1 hx k hs
    exact ⟨hp, hq, hb⟩
  · obtain ⟨_, _, _, _, hp, hq, _, _, hb⟩ := mmyIndex_invariant_of_sign_neg_one hα0 hα1 hx k hs
    exact ⟨hp, hq, hb⟩

private noncomputable def mmyPrevIndex (α x : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mmyIndex α x k + 1

private lemma mmyPrevIndex_strictMono (α x : ℝ) : StrictMono (mmyPrevIndex α x) :=
  strictMono_nat_of_lt_succ fun k ↦ match k with
    | 0 => by simp only [mmyPrevIndex, mmyIndex_zero]; split_ifs <;> omega
    | r + 1 => Nat.succ_lt_succ ((mmyIndex_strictMono α x) (Nat.lt_succ_self r))

private lemma mmyIndex_eq_mmyPrevIndex_of_sign_one {α x : ℝ} {k : ℕ} (hs : alphaSign α x k = 1) :
    mmyIndex α x k = mmyPrevIndex α x k := by
  cases k with
  | zero => rw [mmyIndex_zero, mmyPrevIndex, hs]; rfl
  | succ r => rw [mmyIndex_succ, mmyPrevIndex, hs]; rfl

private lemma mmyIndex_eq_mmyPrevIndex_add_one_of_sign_neg_one {α x : ℝ} {k : ℕ}
    (hs : alphaSign α x k = -1) : mmyIndex α x k = mmyPrevIndex α x k + 1 := by
  cases k with
  | zero => rw [mmyIndex_zero, mmyPrevIndex, hs]; norm_num
  | succ r => rw [mmyIndex_succ, mmyPrevIndex, hs]; norm_num

private lemma alphaBeta_eq_one_mmyPrevIndex {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) :
    alphaBeta α x k = alphaBeta 1 x (mmyPrevIndex α x k) := by
  cases k with
  | zero => simp [mmyPrevIndex]
  | succ r =>
    rcases alphaSign_eq_one_or_neg_one α x r with hs | hs
    · exact (mmyIndex_invariant_of_sign_one hα0 hα1 hx r hs).2.2.2.2.2
    · exact (mmyIndex_invariant_of_sign_neg_one hα0 hα1 hx r hs).2.2.2.2.2.2.2.2

private noncomputable def mmyBlockTerm (α x : ℝ) (k : ℕ) : ℝ≥0∞ :=
  let b1 : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (alphaBeta 1 x m * Real.log (1 / alphaOrbit 1 x m))
  if alphaSign α x k = 1 then b1 (mmyIndex α x k)
  else b1 (mmyPrevIndex α x k) + b1 (mmyPrevIndex α x k + 1)

private lemma tsum_mmyBlock_eq_brjunoFun_one {α x : ℝ} (hx : Irrational x) :
    ∑' k : ℕ, mmyBlockTerm α x k = brjunoFun 1 x := by
  let b1 : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (alphaBeta 1 x m * Real.log (1 / alphaOrbit 1 x m))
  have hpart : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ Finset.range N, mmyBlockTerm α x k =
        ∑ j ∈ Finset.range (mmyIndex α x (N - 1) + 1), b1 j := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self]
      rcases alphaSign_eq_one_or_neg_one α x 0 with hs | hs
      · have h0 : mmyIndex α x 0 = 0 := by rw [mmyIndex_zero, hs]; rfl
        have hblk : mmyBlockTerm α x 0 = b1 0 := by dsimp [mmyBlockTerm, b1]; split_ifs; rw [h0]
        rw [h0, hblk, Finset.range_one, Finset.sum_singleton]
      · have h0 : mmyIndex α x 0 = 1 := by rw [mmyIndex_zero, hs]; norm_num
        have hblk : mmyBlockTerm α x 0 = b1 0 + b1 1 := by
          dsimp [mmyBlockTerm, b1]; split_ifs <;> first | exfalso; omega | rfl
        rw [h0, hblk, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    | succ N hN ih =>
      rw [Finset.sum_range_succ, ih, show N + 1 - 1 = N by omega]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hN
      simp only [Nat.add_sub_cancel]
      have hp : mmyPrevIndex α x (r + 1) = mmyIndex α x r + 1 := rfl
      rcases alphaSign_eq_one_or_neg_one α x (r + 1) with hs | hs
      · have hblk : mmyBlockTerm α x (r + 1) = b1 (mmyIndex α x (r + 1)) := by
          dsimp [mmyBlockTerm, b1]; split_ifs; rfl
        rw [hblk, mmyIndex_eq_mmyPrevIndex_of_sign_one hs, hp, ← Finset.sum_range_succ]
      · have hblk : mmyBlockTerm α x (r + 1) =
            b1 (mmyPrevIndex α x (r + 1)) + b1 (mmyPrevIndex α x (r + 1) + 1) := by
          dsimp [mmyBlockTerm, b1]; split_ifs <;> first | exfalso; omega | rfl
        rw [hblk, mmyIndex_eq_mmyPrevIndex_add_one_of_sign_neg_one hs, hp, ← add_assoc,
          ← Finset.sum_range_succ, ← Finset.sum_range_succ]
  rw [brjunoFun_of_irrational hx]
  change ∑' k, mmyBlockTerm α x k = ∑' j, b1 j
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun M ↦ ?_)
  · cases N with
    | zero => simp
    | succ r =>
      rw [hpart (r + 1) (by omega)]
      exact le_iSup (fun i ↦ ∑ j ∈ Finset.range i, b1 j) (mmyIndex α x r + 1)
  · have hM_le : M ≤ mmyIndex α x M := (mmyIndex_strictMono α x).id_le M
    have hp := hpart (M + 1) (by omega)
    rw [Nat.add_sub_cancel] at hp
    have hsub := Finset.sum_le_sum_of_subset (f := b1)
      (Finset.range_mono (by omega : M ≤ mmyIndex α x M + 1))
    rw [← hp] at hsub
    exact hsub.trans (le_iSup (fun N ↦ ∑ k ∈ Finset.range N, mmyBlockTerm α x k) (M + 1))

private lemma mmyBlock_term_bounds {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) :
    mmyBlockTerm α x k ≤ ENNReal.ofReal (alphaBeta α x k * Real.log (1 / alphaOrbit α x k)) ∧
    ENNReal.ofReal (alphaBeta α x k * Real.log (1 / alphaOrbit α x k)) ≤
      mmyBlockTerm α x k + ENNReal.ofReal (alphaBeta 1 x (mmyPrevIndex α x k) * (1 / 2)) := by
  have hbeta := alphaBeta_eq_one_mmyPrevIndex hα0 hα1 hx k
  rcases alphaSign_eq_one_or_neg_one α x k with hs | hs
  · have horb := (mmyIndex_invariant_of_sign_one hα0 hα1 hx k hs).1
    have hidx := mmyIndex_eq_mmyPrevIndex_of_sign_one hs
    have hblk : mmyBlockTerm α x k =
        ENNReal.ofReal (alphaBeta α x k * Real.log (1 / alphaOrbit α x k)) := by
      dsimp [mmyBlockTerm]; split_ifs; rw [hbeta, horb, hidx]
    rw [hblk]; exact ⟨le_rfl, le_self_add⟩
  · obtain ⟨_, hm_gt, _, horb, _, _, _, _, _⟩ :=
      mmyIndex_invariant_of_sign_neg_one hα0 hα1 hx k hs
    have hidx := mmyIndex_eq_mmyPrevIndex_add_one_of_sign_neg_one hs
    set p := mmyPrevIndex α x k
    have hm_gt' : 1 / 2 < alphaOrbit 1 x p := by simpa [p, hidx] using hm_gt
    have horb' : alphaOrbit α x k = 1 - alphaOrbit 1 x p := by simpa [p, hidx] using horb
    have hsub := (one_sub_alphaOrbit_one_eq_mul hx hm_gt').1
    have hp_pos := alphaOrbit_pos_of_irrational (α := 1) hx p
    have hp1_pos := alphaOrbit_pos_of_irrational (α := 1) hx (p + 1)
    have hp_lt := alphaOrbit_one_lt_one x p
    have hp1_lt := alphaOrbit_one_lt_one x (p + 1)
    have hlog_eq : Real.log (1 / alphaOrbit α x k) =
        Real.log (1 / alphaOrbit 1 x p) + Real.log (1 / alphaOrbit 1 x (p + 1)) := by
      rw [horb', hsub, mul_comm (alphaOrbit 1 x p), ← one_div_mul_one_div_rev,
        Real.log_mul (one_div_pos.mpr hp_pos).ne' (one_div_pos.mpr hp1_pos).ne']
    have hbp_nn := alphaBeta_nonneg 1 x p
    have hl0_nn := Real.log_nonneg ((one_le_div hp_pos).mpr hp_lt.le)
    have hl1_nn := Real.log_nonneg ((one_le_div hp1_pos).mpr hp1_lt.le)
    have hlo_real : alphaBeta 1 x p * Real.log (1 / alphaOrbit 1 x p) +
        alphaBeta 1 x (p + 1) * Real.log (1 / alphaOrbit 1 x (p + 1)) ≤
        alphaBeta α x k * Real.log (1 / alphaOrbit α x k) := by
      rw [hbeta, hlog_eq, mul_add, alphaBeta_succ]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hbp_nn hp_lt.le) hl1_nn)
    have hhi_real : alphaBeta α x k * Real.log (1 / alphaOrbit α x k) ≤
        (alphaBeta 1 x p * Real.log (1 / alphaOrbit 1 x p) +
          alphaBeta 1 x (p + 1) * Real.log (1 / alphaOrbit 1 x (p + 1))) +
        alphaBeta 1 x p * (1 / 2) := by
      have h1sub_le : 1 - alphaOrbit 1 x p ≤ alphaOrbit 1 x (p + 1) := by
        rw [hsub]; exact mul_le_of_le_one_left hp1_pos.le hp_lt.le
      have hrem := (mul_le_mul_of_nonneg_right h1sub_le hl1_nn).trans
        (mul_log_one_div_le_half hp1_pos)
      have hrem2 := mul_le_mul_of_nonneg_left hrem hbp_nn
      rw [hbeta, hlog_eq, alphaBeta_succ]; linarith
    have hblk : mmyBlockTerm α x k =
        ENNReal.ofReal (alphaBeta 1 x p * Real.log (1 / alphaOrbit 1 x p) +
          alphaBeta 1 x (p + 1) * Real.log (1 / alphaOrbit 1 x (p + 1))) := by
      dsimp [mmyBlockTerm]; split_ifs
      · exfalso; omega
      · exact (ENNReal.ofReal_add (mul_nonneg hbp_nn hl0_nn)
          (mul_nonneg (alphaBeta_nonneg 1 x (p + 1)) hl1_nn)).symm
    rw [hblk]
    refine ⟨ENNReal.ofReal_le_ofReal hlo_real, ?_⟩
    rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg hbp_nn hl0_nn)
        (mul_nonneg (alphaBeta_nonneg 1 x (p + 1)) hl1_nn))
        (mul_nonneg hbp_nn (by norm_num))]
    exact ENNReal.ofReal_le_ofReal hhi_real

/-- **Section 5.1, Lemma 5.1**: for all $\alpha \in [1/2, 1]$ and all
$x \in \mathbb{R}$, $B_1(x) \le B_\alpha(x)$. -/
theorem brjunoFun_one_le_brjunoFun {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun 1 x ≤ brjunoFun α x := by
  by_cases hx : Irrational x
  · rw [← tsum_mmyBlock_eq_brjunoFun_one (α := α) hx, brjunoFun_of_irrational hx]
    exact tsum_le_tsum fun k ↦ (mmyBlock_term_bounds hα0 hα1 hx k).1
  · simp [hx]

/-- Reverse $O(1)$ comparison: $B_\alpha(x) \le B_1(x) + 4$ for all $\alpha \in [1/2, 1]$
and $x \in \mathbb{R}$. -/
theorem brjunoFun_le_brjunoFun_one_add {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α x ≤ brjunoFun 1 x + 4 := by
  by_cases hx : Irrational x
  · rw [brjunoFun_of_irrational hx, ← tsum_mmyBlock_eq_brjunoFun_one (α := α) hx]
    have hrem :
        ∑' k : ℕ, ENNReal.ofReal (alphaBeta 1 x (mmyPrevIndex α x k) * (1 / 2)) ≤ 4 :=
      (tsum_comp_le_tsum_of_injective (mmyPrevIndex_strictMono α x).injective
        (fun m ↦ ENNReal.ofReal (alphaBeta 1 x m * (1 / 2)))).trans
        ((tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (alphaBeta_nonneg 1 x m) (by norm_num))).trans
          (tsum_alphaBeta_one_le_four hx))
    exact ((tsum_le_tsum fun k ↦ (mmyBlock_term_bounds hα0 hα1 hx k).2).trans_eq tsum_add).trans
      (add_le_add le_rfl hrem)
  · simp [hx]

/-- Two-sided upper bound $B_\alpha(x) \le \tilde{B}(x) + 8$ for $\alpha \in [1/2, 1]$. -/
theorem brjunoFun_le_classicalBrjunoSeries_add {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    brjunoFun α x ≤ classicalBrjunoSeries x + 8 :=
  (brjunoFun_le_brjunoFun_one_add hα0 hα1 x).trans
    ((add_le_add (brjunoFun_one_le_classicalBrjunoSeries_add x) le_rfl).trans_eq
      (by rw [add_assoc]; norm_num))

/-- Two-sided lower bound $\tilde{B}(x) \le B_\alpha(x) + 8$ for $\alpha \in [1/2, 1]$. -/
theorem classicalBrjunoSeries_le_brjunoFun_add {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) (x : ℝ) :
    classicalBrjunoSeries x ≤ brjunoFun α x + 8 :=
  (classicalBrjunoSeries_le_brjunoFun_one_add x).trans
    ((add_le_add (brjunoFun_one_le_brjunoFun hα0 hα1 x) le_rfl).trans
      (add_le_add le_rfl (by norm_num)))

/-- Finiteness equivalence $B_\alpha(x) < \infty \iff B_1(x) < \infty$ for
$\alpha \in [1/2, 1]$. -/
theorem brjunoFun_ne_top_iff_brjunoFun_one_ne_top {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (x : ℝ) : brjunoFun α x ≠ ⊤ ↔ brjunoFun 1 x ≠ ⊤ := by
  constructor <;> intro h htop
  · exact ((brjunoFun_one_le_brjunoFun hα0 hα1 x).trans_lt (lt_top_iff_ne_top.mpr h)).ne htop
  · exact ((brjunoFun_le_brjunoFun_one_add hα0 hα1 x).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h, by norm_num⟩)).ne htop

/-- Finiteness equivalence $B_\alpha(x) < \infty \iff \tilde{B}(x) < \infty$ for
$\alpha \in [1/2, 1]$. -/
theorem brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top {α : ℝ} (hα0 : 1 / 2 ≤ α)
    (hα1 : α ≤ 1) (x : ℝ) : brjunoFun α x ≠ ⊤ ↔ classicalBrjunoSeries x ≠ ⊤ :=
  (brjunoFun_ne_top_iff_brjunoFun_one_ne_top hα0 hα1 x).trans
    (brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top x)

end MMYBridgeAndLemma51

end Papers.arxiv_2401_17679
