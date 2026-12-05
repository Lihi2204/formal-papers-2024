module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Allouche, Yining Hu, Claude
   Morin, "Ellipsephic harmonic series revisited", arXiv:2403.05678,
   https://arxiv.org/abs/2403.05678. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_05678.HarmonicSeries

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic Identity, Proposition 1, and Lemma 2 (Reduction Step)

This file formalizes the base-$B$ logarithmic kernel $L(n) = \log_B(n / (n + 1))$ (with
$L(0) = 0$), its telescoping identity `\label{eq:n0}`, Proposition 1, and Lemma 2 of Allouche,
Hu, and
Morin (`arXiv:2403.05678`).

## Main declarations

- `Papers.arxiv_2403_05678.logRatio`: base-$B$ logarithmic kernel $L_B(n)$ with API
  (`logRatio_zero`, `logRatio_of_pos`, `logRatio_neg_of_pos`, `abs_logRatio_le`,
  `log_mul_logRatio_of_pos`, `isBigO_log_mul_logRatio_linear`).
- `Papers.arxiv_2403_05678.summable_logRatio_affine_of_blockCount_eq`: summability of
  $L_B(c n + d)$ over fibers $a_{w,B}(a n + b) = k$.
- `Papers.arxiv_2403_05678.logRatio_sub_sum_range`: telescoping identity `\label{eq:n0}`.
- `Papers.arxiv_2403_05678.dSum`, `Papers.arxiv_2403_05678.eSum`,
  `Papers.arxiv_2403_05678.eSum_sub_dSum`,
  `Papers.arxiv_2403_05678.dSum_sub_eSum_of_not_isAllZero`,
  `Papers.arxiv_2403_05678.dSum_sub_eSum_of_isAllZero`: intermediate sums and Equation
  `\label{eq:sum2}`.
- `Papers.arxiv_2403_05678.prop_minus1`, `Papers.arxiv_2403_05678.prop_minus1_nat`:
  Proposition 1.
- `Papers.arxiv_2403_05678.lemma_reduce_not_suffix`,
  `Papers.arxiv_2403_05678.lemma_reduce_suffix_nat`,
  `Papers.arxiv_2403_05678.lemma_reduce_suffix_of_isAllZero_exact`,
  `Papers.arxiv_2403_05678.lemma_reduce_suffix_of_isAllZero_pos`: Lemma 2.

## Source correspondence

- Definition of $L(n)$ (`main.tex`, lines 166–167): `logRatio`.
- Equation `\label{eq:n0}` (`main.tex`, lines 219–223): `logRatio_sub_sum_range`.
- Proposition 1, `\label{eq:sum2}` (`main.tex`,
  lines 171–246): `dSum`, `eSum`, `eSum_sub_dSum`, `dSum_sub_eSum_of_not_isAllZero`,
  `dSum_sub_eSum_of_isAllZero`, `prop_minus1`, `prop_minus1_nat`.
- Lemma 2, `\label{lem:reduce}` (`main.tex`, lines 249–270): `lemma_reduce_not_suffix`,
  `lemma_reduce_suffix_nat`, `lemma_reduce_suffix_of_isAllZero_exact`,
  `lemma_reduce_suffix_of_isAllZero_pos`.
- First-order asymptotic of $\log B \cdot L(a n + b)$ (`main.tex`, lines 305–307):
  `isBigO_log_mul_logRatio_linear`.

## Formalization Notes

- Lemma 2: Case 1 requires the implicit length bound $r \le |w|$ (always
  satisfied in the reduction tree of Theorem 3), and Case 2 summed over $n \ge 1$ when $w = 0^j$
  requires $k \ge 1$ (at $k = 0$ an extra boundary term $-\sum_{j=1}^{B-1} L_B(t_j)$ appears,
  while the $n \ge 0$ version `lemma_reduce_suffix_nat` holds for all $k \ge 0$). Counterexamples
  are proved in `Papers/arxiv_2403_05678/Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_05678

section LogRatioKernel

open Asymptotics Finset Filter
open scoped Topology

/-- The base-$B$ logarithmic kernel $L_B(n)$ defined by $L_B(0) := 0$ and
$L_B(n) := \log_B\left(\frac{n}{n + 1}\right)$ for $n \ge 1$. -/
noncomputable def logRatio (B n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.logb (B : ℝ) ((n : ℝ) / ((n : ℝ) + 1))

lemma logRatio_def (B n : ℕ) :
    logRatio B n = if n = 0 then 0 else Real.logb (B : ℝ) ((n : ℝ) / ((n : ℝ) + 1)) := by rfl

@[simp] lemma logRatio_zero (B : ℕ) : logRatio B 0 = 0 := by
  simp [logRatio_def]

lemma logRatio_of_pos (B : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    logRatio B n = Real.logb (B : ℝ) ((n : ℝ) / ((n : ℝ) + 1)) := by
  have hn0 : n ≠ 0 := by omega
  simp [logRatio_def, hn0]

lemma logRatio_eq_div_log {B n : ℕ} (hn : 1 ≤ n) :
    logRatio B n = Real.log ((n : ℝ) / ((n : ℝ) + 1)) / Real.log (B : ℝ) := by
  rw [logRatio_of_pos B hn, Real.logb]

lemma log_mul_logRatio_of_pos {B n : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) :
    Real.log (B : ℝ) * logRatio B n = Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
  have hlogB : Real.log (B : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  rw [logRatio_eq_div_log hn, mul_div_cancel₀ _ hlogB]

lemma logRatio_neg_of_pos {B n : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) :
    logRatio B n < 0 := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hpos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [logRatio_eq_div_log hn]
  exact div_neg_of_neg_of_pos (Real.log_neg hpos hlt1) hlogB

lemma logRatio_nonpos {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : logRatio B n ≤ 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (logRatio_neg_of_pos hB hn).le

lemma abs_logRatio_le {B n : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) :
    |logRatio B n| ≤ (Real.log (B : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [abs_of_nonpos (logRatio_nonpos hB n), logRatio_eq_div_log hn, ← neg_div, ← Real.log_inv,
    inv_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlogB.le)
  have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) by positivity)
  have halg : ((n : ℝ) + 1) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
    rw [add_div, div_self hn_pos.ne', add_sub_cancel_left, one_div]
  linarith

private lemma log_one_add_sub_bounds {x : ℝ} (hx : 0 < 1 + x) :
    -(x ^ 2 / (1 + x)) ≤ Real.log (1 + x) - x ∧ Real.log (1 + x) - x ≤ 0 := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hx]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx); rw [Real.log_inv] at hinv
  have halg : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by field_simp [hx.ne']; ring
  linarith

/-- First-order asymptotic (`main.tex` lines 305–307): for $B \ge 2$, $a \ge 1$,
and $b \in \mathbb{N}$, $\log B \cdot L_B(a n + b) = -\frac{1}{a n} + \mathcal{O}(1/n^2)$
as $n \to \infty$. -/
theorem isBigO_log_mul_logRatio_linear {B a : ℕ} (hB : 2 ≤ B) (ha : 1 ≤ a) (b : ℕ) :
    (fun n : ℕ ↦ Real.log (B : ℝ) * logRatio B (a * n + b) - (-1 / ((a : ℝ) * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  refine IsBigO.of_bound ((b : ℝ) + 2) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hm1 : 1 ≤ a * n + b := by
    have : 1 ≤ a * n := Nat.mul_pos ha hn
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set m : ℝ := ((a * n + b : ℕ) : ℝ)
  have hm_eq : m = (a : ℝ) * (n : ℝ) + (b : ℝ) := by dsimp [m]; push_cast; ring
  have hm_ge : (n : ℝ) ≤ m := by rw [hm_eq]; nlinarith
  have hm_pos : 0 < m := hn_pos.trans_le hm_ge
  have hm1_pos : 0 < m + 1 := by linarith
  have h1x : 1 + (-(m + 1)⁻¹) = m / (m + 1) := by field_simp [hm1_pos.ne']; ring
  obtain ⟨hlo, hhi⟩ := log_one_add_sub_bounds (show 0 < 1 + (-(m + 1)⁻¹) by rw [h1x]; positivity)
  have hsq : (-(m + 1)⁻¹) ^ 2 / (1 + (-(m + 1)⁻¹)) ≤ 1 / ((n : ℝ) ^ 2) := by
    rw [h1x, show (-(m + 1)⁻¹) ^ 2 / (m / (m + 1)) = 1 / (m * (m + 1)) by
      field_simp [hm_pos.ne', hm1_pos.ne']]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hn_pos) (by nlinarith)
  have hshift_nonneg : 0 ≤ (-(m + 1)⁻¹) - (-1 / ((a : ℝ) * (n : ℝ))) := by
    rw [show (-(m + 1)⁻¹) - (-1 / ((a : ℝ) * (n : ℝ))) =
        ((b : ℝ) + 1) / ((a : ℝ) * (n : ℝ) * (m + 1)) by
      rw [hm_eq]; field_simp [ha_pos.ne', hn_pos.ne', hm1_pos.ne']; ring]
    positivity
  have hshift_le : (-(m + 1)⁻¹) - (-1 / ((a : ℝ) * (n : ℝ))) ≤ ((b : ℝ) + 1) / ((n : ℝ) ^ 2) := by
    rw [show (-(m + 1)⁻¹) - (-1 / ((a : ℝ) * (n : ℝ))) =
        ((b : ℝ) + 1) / ((a : ℝ) * (n : ℝ) * (m + 1)) by
      rw [hm_eq]; field_simp [ha_pos.ne', hn_pos.ne', hm1_pos.ne']; ring]
    have hle_den : (n : ℝ) ^ 2 ≤ (a : ℝ) * (n : ℝ) * (m + 1) := by
      have han : (n : ℝ) ≤ (a : ℝ) * (n : ℝ) := by nlinarith
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn_pos) hle_den
  rw [log_mul_logRatio_of_pos hB hm1, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) ^ 2)), mul_one_div]
  have hdecomp : Real.log (m / (m + 1)) - (-1 / ((a : ℝ) * (n : ℝ))) =
      (Real.log (1 + (-(m + 1)⁻¹)) - (-(m + 1)⁻¹)) +
        ((-(m + 1)⁻¹) - (-1 / ((a : ℝ) * (n : ℝ)))) := by
    rw [h1x]; ring
  rw [show ((a * n + b : ℕ) : ℝ) = m from rfl, hdecomp, abs_le]
  have hadd : 1 / ((n : ℝ) ^ 2) + ((b : ℝ) + 1) / ((n : ℝ) ^ 2) =
      ((b : ℝ) + 2) / ((n : ℝ) ^ 2) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Summability of $L_B(c n + d)$ over any affine fiber $a_{w,B}(a n + b) = k$. -/
theorem summable_logRatio_affine_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (b d k : ℕ) :
    Summable (fun n : ℕ ↦
      if blockCount B w (a * n + b) = k then logRatio B (c * n + d) else 0) := by
  refine Summable.of_norm_bounded
    ((summable_inv_affine_of_blockCount_eq hB hw ha hc b d k).mul_left (Real.log (B : ℝ))⁻¹)
    fun n ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs with h
  · rcases eq_zero_or_pos (c * n + d) with h0 | hpos
    · rw [h0]; simp
    · exact abs_logRatio_le hB hpos
  · rw [abs_zero, mul_zero]

/-- Summability of $L_B(c n + d)$ over any predicate-restricted affine fiber
$P(n) \land a_{w,B}(a n + b) = k$. -/
theorem summable_logRatio_affine_of_pred_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (b d k : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ ↦
      if P n ∧ blockCount B w (a * n + b) = k then logRatio B (c * n + d) else 0) := by
  refine Summable.of_norm_bounded
    (summable_logRatio_affine_of_blockCount_eq hB hw ha hc b d k).abs fun n ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · exact le_rfl

/-- Equation `\label{eq:n0}` (`main.tex` lines 219–223): for $B \ge 2$ and $n \in \mathbb{N}$,
$L_B(n) - \sum_{j = 0}^{B - 1} L_B(B n + j) = \mathbf{1}_{n = 0}$. -/
theorem logRatio_sub_sum_range {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    logRatio B n - ∑ j ∈ range B, logRatio B (B * n + j) = if n = 0 then 1 else 0 := by
  have hlogB : Real.log (B : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  have htelesc : ∀ m a b : ℕ, 1 ≤ m → a ≤ b →
      (∑ j ∈ Ico a b, Real.log ((m + j : ℕ) / ((m + j : ℕ) + 1 : ℝ))) =
        Real.log ((m + a : ℕ) : ℝ) - Real.log ((m + b : ℕ) : ℝ) := by
    intro m a b hm hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [sum_Ico_succ_top hab, ih]
      have h1 : (0 : ℝ) < ((m + b : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m + b : ℕ) : ℝ) + 1 := by positivity
      rw [Real.log_div h1.ne' h2.ne', show ((m + (b + 1) : ℕ) : ℝ) = ((m + b : ℕ) : ℝ) + 1 by
        push_cast; ring]
      ring
  rcases eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, zero_add, logRatio_zero, zero_sub, ↓reduceIte]
    have hrange : range B = insert 0 (Ico 1 B) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, sum_insert (by simp), logRatio_zero, zero_add]
    have hcongr : (∑ j ∈ Ico 1 B, logRatio B j) =
        (∑ j ∈ Ico 1 B, Real.log ((j : ℝ) / ((j : ℝ) + 1))) / Real.log (B : ℝ) := by
      rw [sum_div]
      exact sum_congr rfl fun j hj ↦ logRatio_eq_div_log (mem_Ico.mp hj).1
    have hsum1 : (∑ j ∈ Ico 1 B, Real.log ((j : ℝ) / ((j : ℝ) + 1))) = -Real.log (B : ℝ) := by
      have h := htelesc 1 0 (B - 1) le_rfl (Nat.zero_le _)
      have hshift : (∑ j ∈ Ico 1 B, Real.log ((j : ℝ) / ((j : ℝ) + 1))) =
          ∑ j ∈ Ico 0 (B - 1), Real.log (((1 + j : ℕ) : ℝ) / (((1 + j : ℕ) : ℝ) + 1)) := by
        refine sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Ico] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
        · intro j hj; simp only [mem_Ico] at hj
          exact ⟨j + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [mem_Ico] at hj
          congr 2 <;> norm_cast <;> omega
      rw [hshift, h, Nat.add_zero, show 1 + (B - 1) = B by omega, Nat.cast_one, Real.log_one,
        zero_sub]
    rw [hcongr, hsum1, neg_div, div_self hlogB, neg_neg]
  · simp only [hn.ne', ↓reduceIte]
    have hbn1 : 1 ≤ B * n := Nat.mul_pos (by omega) hn
    have hcongr : (∑ j ∈ range B, logRatio B (B * n + j)) =
        (∑ j ∈ Ico 0 B, Real.log (((B * n + j : ℕ) : ℝ) / (((B * n + j : ℕ) : ℝ) + 1))) /
          Real.log (B : ℝ) := by
      rw [Nat.Ico_zero_eq_range, sum_div]
      exact sum_congr rfl fun j _ ↦ logRatio_eq_div_log (by omega)
    rw [hcongr, htelesc (B * n) 0 B hbn1 (Nat.zero_le B), Nat.add_zero, logRatio_eq_div_log hn]
    have hB0 : (B : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hnum : Real.log ((B * n : ℕ) : ℝ) - Real.log ((B * n + B : ℕ) : ℝ) =
        Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        show (B : ℝ) * (n : ℝ) + (B : ℝ) = (B : ℝ) * ((n : ℝ) + 1) by ring,
        Real.log_mul hB0 hn0, Real.log_mul hB0 (by positivity),
        Real.log_div hn0 (by positivity)]
      ring
    rw [hnum, sub_self]

end LogRatioKernel

section PropositionOne

open Finset Filter

private lemma hasSum_mod_split {B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℝ} {s : ℕ → ℝ}
    (hf : ∀ j ∈ range B, HasSum (fun m : ℕ ↦ f (B * m + j)) (s j)) :
    HasSum f (∑ j ∈ range B, s j) := by
  have hpart : ∀ j ∈ range B, HasSum (fun n : ℕ ↦ if n % B = j then f n else 0) (s j) := by
    intro j hj
    have hj_lt : j < B := mem_range.mp hj
    have hinj : Function.Injective (fun m : ℕ ↦ B * m + j) :=
      (add_left_injective j).comp (mul_right_injective₀ (by omega : B ≠ 0))
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ((hf j hj).congr_fun fun m ↦ by
      simp [Function.comp_apply, Nat.mod_eq_of_lt hj_lt])
    by_cases hmod : n % B = j
    · exact absurd ⟨n / B, by dsimp; rw [← hmod, Nat.div_add_mod]⟩ hn
    · simp [hmod]
  exact (hasSum_sum hpart).congr_fun fun n ↦ by
    have hlt : n % B < B := Nat.mod_lt n (by omega); simp [sum_ite_eq, hlt]

private lemma tsum_eq_sum_range_tsum_mul_add {B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑ j ∈ range B, ∑' m : ℕ, f (B * m + j) :=
  (hasSum_mod_split hB (s := fun j ↦ ∑' m : ℕ, f (B * m + j)) fun j _ ↦
    (hf.comp_injective ((add_left_injective j).comp
      (mul_right_injective₀ (by omega : B ≠ 0)))).hasSum).tsum_eq

/-- Intermediate sum $d_w(k) = \sum_{n \ge 0,\, a_{w,B}(n) = k} L_B(B n + c)$ from Proposition 1
(`main.tex` line 183), where $c$ is the last digit of $w$. -/
noncomputable def dSum (B : ℕ) (w : List ℕ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, if blockCount B w n = k then logRatio B (B * n + w.getLastD 0) else 0

lemma dSum_def (B : ℕ) (w : List ℕ) (k : ℕ) :
    dSum B w k =
      ∑' n : ℕ, if blockCount B w n = k then logRatio B (B * n + w.getLastD 0) else 0 := by rfl

/-- Intermediate sum $e_w(k) = \sum_{n \ge 0,\, a_{w,B}(B n + c) = k} L_B(B n + c)$ from
Proposition 1 (`main.tex` line 189), where $c$ is the last digit of $w$. -/
noncomputable def eSum (B : ℕ) (w : List ℕ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, if blockCount B w (B * n + w.getLastD 0) = k
    then logRatio B (B * n + w.getLastD 0) else 0

lemma eSum_def (B : ℕ) (w : List ℕ) (k : ℕ) :
    eSum B w k =
      ∑' n : ℕ, if blockCount B w (B * n + w.getLastD 0) = k
        then logRatio B (B * n + w.getLastD 0) else 0 := by rfl

private lemma getLastD_eq_getLast {w : List ℕ} (hw : w ≠ []) :
    w.getLastD 0 = w.getLast hw := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simpa using ih (List.cons_ne_nil b t')

/-- Identity $e_w(k) - d_w(k) = \mathbf{1}_{k = 0}$ (`main.tex` lines 227–245). -/
theorem eSum_sub_dSum {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) (k : ℕ) :
    eSum B w k - dSum B w k = if k = 0 then 1 else 0 := by
  have h1B : 1 ≤ B := by omega
  set c := w.getLast hw.ne_nil
  have hc_lt : c < B := hw.getLast_lt
  have hlastD : w.getLastD 0 = c := getLastD_eq_getLast hw.ne_nil
  have hsum_L : Summable (fun n : ℕ ↦ if blockCount B w n = k then logRatio B n else 0) := by
    simpa using summable_logRatio_affine_of_blockCount_eq hB hw (a := 1) (c := 1) le_rfl le_rfl
      0 0 k
  have hsum_d : ∀ j : ℕ,
      Summable (fun n : ℕ ↦ if blockCount B w n = k then logRatio B (B * n + j) else 0) := by
    intro j
    simpa using summable_logRatio_affine_of_blockCount_eq hB hw (a := 1) (c := B) le_rfl h1B
      0 j k
  have hsplit : (∑' n : ℕ, if blockCount B w n = k then logRatio B n else 0) =
      eSum B w k + ∑ j ∈ (range B).erase c,
        ∑' n : ℕ, if blockCount B w n = k then logRatio B (B * n + j) else 0 := by
    rw [tsum_eq_sum_range_tsum_mul_add h1B hsum_L, ← add_sum_erase _ _ (mem_range.mpr hc_lt),
      eSum_def, hlastD]
    congr 1
    refine sum_congr rfl fun j hj ↦ tsum_congr fun n ↦ ?_
    have hj_ne : j ≠ c := (mem_erase.mp hj).1
    have hj_lt : j < B := mem_range.mp (mem_erase.mp hj).2
    rw [blockCount_mul_add_of_ne_last hB hw n hj_lt hj_ne]
  have htel : (∑' n : ℕ, if blockCount B w n = k then
        (logRatio B n - ∑ j ∈ range B, logRatio B (B * n + j)) else 0) =
      if k = 0 then 1 else 0 := by
    have hcongr : (fun n : ℕ ↦ if blockCount B w n = k then
        (logRatio B n - ∑ j ∈ range B, logRatio B (B * n + j)) else 0) =
        fun n : ℕ ↦ if n = 0 then (if k = 0 then 1 else 0) else 0 := by
      ext n
      rw [logRatio_sub_sum_range hB n]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [eq_comm]
      · simp [hn0]
    rw [hcongr, tsum_ite_eq]
  have hdiff : (∑' n : ℕ, if blockCount B w n = k then
        (logRatio B n - ∑ j ∈ range B, logRatio B (B * n + j)) else 0) =
      (∑' n : ℕ, if blockCount B w n = k then logRatio B n else 0) -
        ∑ j ∈ range B, ∑' n : ℕ, if blockCount B w n = k then logRatio B (B * n + j) else 0 := by
    rw [← Summable.tsum_finsetSum (fun j _ ↦ hsum_d j)]
    have hcongr : (fun n : ℕ ↦ if blockCount B w n = k then
        (logRatio B n - ∑ j ∈ range B, logRatio B (B * n + j)) else 0) =
        fun n : ℕ ↦ (if blockCount B w n = k then logRatio B n else 0) -
          ∑ j ∈ range B, if blockCount B w n = k then logRatio B (B * n + j) else 0 := by
      ext n; split_ifs <;> simp
    rw [hcongr]
    exact hsum_L.tsum_sub (summable_sum fun j _ ↦ hsum_d j)
  rw [hdiff, hsplit, ← add_sum_erase _ _ (mem_range.mpr hc_lt)] at htel
  rw [dSum_def, hlastD]
  linarith

/-- Equation `\label{eq:sum2}` (`main.tex` lines 206–212) for $w \neq 0^j$:
$d_w(k) - e_w(k) = S_w(k) - \mathbf{1}_{k \ge 1} S_w(k - 1)$. -/
theorem dSum_sub_eSum_of_not_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hnz : ¬ isAllZero w) (k : ℕ) :
    dSum B w k - eSum B w k =
      (∑' r : ℕ, if blockCount B w (B ^ (w.length - 1) * r + wordVal B w.dropLast) = k
        then logRatio B (B * B ^ (w.length - 1) * r + wordVal B w) else 0) -
      if k = 0 then 0 else
        ∑' r : ℕ, if blockCount B w (B ^ (w.length - 1) * r + wordVal B w.dropLast) = k - 1
          then logRatio B (B * B ^ (w.length - 1) * r + wordVal B w) else 0 := by
  set g := B ^ (w.length - 1)
  set h := wordVal B w.dropLast
  set c := w.getLast hw.ne_nil
  have hg1 : 1 ≤ g := Nat.pow_pos (by omega)
  have h1B : 1 ≤ B := by omega
  have hlastD : w.getLastD 0 = c := getLastD_eq_getLast hw.ne_nil
  have hh_lt : h < g := by
    have hlt := wordVal_lt_pow (B := B) (w := w.dropLast)
      (fun d hd ↦ hw.lt_base (List.mem_of_mem_dropLast hd))
    simpa [g, h] using hlt
  have hsum_d : Summable (fun n : ℕ ↦
      if blockCount B w n = k then logRatio B (B * n + c) else 0) := by
    simpa using summable_logRatio_affine_of_blockCount_eq hB hw (a := 1) (c := B) le_rfl h1B
      0 c k
  have hsum_e : Summable (fun n : ℕ ↦
      if blockCount B w (B * n + c) = k then logRatio B (B * n + c) else 0) :=
    summable_logRatio_affine_of_blockCount_eq hB hw h1B h1B c c k
  rw [dSum_def, eSum_def, hlastD, tsum_eq_sum_range_tsum_mul_add hg1 hsum_d,
    tsum_eq_sum_range_tsum_mul_add hg1 hsum_e, ← sum_sub_distrib]
  rw [sum_eq_single h]
  · have harg : ∀ r : ℕ, B * (g * r + h) + c = B * g * r + wordVal B w := fun r ↦ by
      rw [← wordVal_dropLast_mul_add_getLast B hw.ne_nil]; dsimp [h, c]; ring
    simp_rw [harg]
    have hshift : ∀ r : ℕ,
        blockCount B w (B * g * r + wordVal B w) =
          blockCount B w (g * r + h) + 1 := fun r ↦ by
      rw [← harg r, blockCount_shift_last_of_not_isAllZero hB hw hnz r hh_lt]
      simp [g, h]
    simp_rw [hshift]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
  · intro m hm hm_ne
    have hm_lt : m < g := mem_range.mp hm
    have hshift : ∀ r : ℕ,
        blockCount B w (B * (g * r + m) + c) = blockCount B w (g * r + m) := fun r ↦ by
      rw [blockCount_shift_last_of_not_isAllZero hB hw hnz r hm_lt]
      simp [g, h, hm_ne]
    simp_rw [hshift]; ring
  · intro hmem; exact absurd (mem_range.mpr hh_lt) hmem

/-- Equation `\label{eq:sum2}` (`main.tex` lines 206–212) for $w = 0^j$:
$d_w(k) - e_w(k) = S_w(k) - \mathbf{1}_{k \ge 1} S_w(k - 1)$ with sums over $r \ge 1$. -/
theorem dSum_sub_eSum_of_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (k : ℕ) :
    dSum B w k - eSum B w k =
      (∑' r : ℕ, if 1 ≤ r ∧ blockCount B w (B ^ (w.length - 1) * r + wordVal B w.dropLast) = k
        then logRatio B (B * B ^ (w.length - 1) * r + wordVal B w) else 0) -
      if k = 0 then 0 else
        ∑' r : ℕ,
          if 1 ≤ r ∧ blockCount B w (B ^ (w.length - 1) * r + wordVal B w.dropLast) = k - 1
          then logRatio B (B * B ^ (w.length - 1) * r + wordVal B w) else 0 := by
  set g := B ^ (w.length - 1)
  set c := w.getLast hw.ne_nil
  have hg1 : 1 ≤ g := Nat.pow_pos (by omega)
  have h1B : 1 ≤ B := by omega
  have hlastD : w.getLastD 0 = c := getLastD_eq_getLast hw.ne_nil
  have hc0 : c = 0 := isAllZero_iff.mp hz _ (List.getLast_mem hw.ne_nil)
  have hvw0 : wordVal B w = 0 := (wordVal_eq_zero_iff h1B).mpr hz
  have hdrop0 : wordVal B w.dropLast = 0 :=
    (wordVal_eq_zero_iff h1B).mpr (isAllZero_iff.mpr fun d hd ↦
      isAllZero_iff.mp hz d (List.mem_of_mem_dropLast hd))
  have hsum_d : Summable (fun n : ℕ ↦
      if blockCount B w n = k then logRatio B (B * n + c) else 0) := by
    simpa using summable_logRatio_affine_of_blockCount_eq hB hw (a := 1) (c := B) le_rfl h1B
      0 c k
  have hsum_e : Summable (fun n : ℕ ↦
      if blockCount B w (B * n + c) = k then logRatio B (B * n + c) else 0) :=
    summable_logRatio_affine_of_blockCount_eq hB hw h1B h1B c c k
  rw [dSum_def, eSum_def, hlastD, tsum_eq_sum_range_tsum_mul_add hg1 hsum_d,
    tsum_eq_sum_range_tsum_mul_add hg1 hsum_e, ← sum_sub_distrib, hvw0, hdrop0]
  rw [sum_eq_single 0]
  · simp only [add_zero, hc0]
    have harg : ∀ r : ℕ, B * (g * r) = B * g * r := fun r ↦ by ring
    simp_rw [harg]
    have hshift : ∀ r : ℕ,
        blockCount B w (B * g * r) =
          blockCount B w (g * r) + if 1 ≤ r then 1 else 0 := fun r ↦ by
      have h := blockCount_shift_last_of_isAllZero hB hw hz r (m := 0) (by omega)
      have hlast0 : w.getLast hw.ne_nil = 0 := hc0
      rw [hlast0, add_zero, add_zero] at h
      simpa [g, harg r] using h
    have h0_d : (∑' r : ℕ, if blockCount B w (g * r) = k then logRatio B (B * g * r) else 0) =
        ∑' r : ℕ, if 1 ≤ r ∧ blockCount B w (g * r) = k then logRatio B (B * g * r) else 0 :=
      tsum_congr fun r ↦ by
        rcases eq_zero_or_pos r with rfl | hr
        · simp
        · have hr1 : 1 ≤ r := hr; simp [hr1]
    have h0_e : (∑' r : ℕ, if blockCount B w (B * g * r) = k then logRatio B (B * g * r) else 0) =
        if k = 0 then 0 else
          ∑' r : ℕ, if 1 ≤ r ∧ blockCount B w (g * r) = k - 1
            then logRatio B (B * g * r) else 0 := by
      cases k with
      | zero =>
        simp only [↓reduceIte]
        have hzero : ∀ r : ℕ,
            (if blockCount B w (B * g * r) = 0 then logRatio B (B * g * r) else 0) = 0 := by
          intro r
          rcases eq_zero_or_pos r with rfl | hr
          · simp
          · have hr1 : 1 ≤ r := hr; rw [hshift r]; simp [hr1]
        simp [hzero]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        refine tsum_congr fun r ↦ ?_
        rcases eq_zero_or_pos r with rfl | hr
        · simp
        · have hr1 : 1 ≤ r := hr; rw [hshift r]; simp [hr1]
    rw [h0_d, h0_e]
  · intro m hm hm_ne
    have hm_lt : m < g := mem_range.mp hm
    have hshift : ∀ r : ℕ,
        blockCount B w (B * (g * r + m) + c) = blockCount B w (g * r + m) := fun r ↦ by
      rw [blockCount_shift_last_of_isAllZero hB hw hz r hm_lt]
      simp [g, hm_ne]
    simp_rw [hshift]; ring
  · intro hmem; exact absurd (mem_range.mpr (by omega : 0 < g)) hmem

/-- Proposition 1 (`\label{prop:minus1}`, `main.tex` lines 171–179) in the
case $w \neq 0^j$: for all $k \ge 0$,
$\sum_{n \ge 0,\, a_{w,B}(g n + h) = k} L_B(B g n + v(w)) = -1$. -/
theorem prop_minus1_of_not_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hnz : ¬ isAllZero w) (k : ℕ) :
    (∑' n : ℕ, if blockCount B w (B ^ (w.length - 1) * n + wordVal B w.dropLast) = k
      then logRatio B (B * B ^ (w.length - 1) * n + wordVal B w) else 0) = -1 := by
  induction k with
  | zero =>
    have h1 := dSum_sub_eSum_of_not_isAllZero hB hw hnz 0
    have h2 := eSum_sub_dSum hB hw 0
    simp only [↓reduceIte, sub_zero] at h1 h2
    linarith
  | succ k ih =>
    have h1 := dSum_sub_eSum_of_not_isAllZero hB hw hnz (k + 1)
    have h2 := eSum_sub_dSum hB hw (k + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
    linarith

/-- Proposition 1 (`\label{prop:minus1}`, `main.tex` lines 171–179) in the
case $w = 0^j$: for all $k \ge 0$,
$\sum_{n \ge 1,\, a_{w,B}(g n + h) = k} L_B(B g n + v(w)) = -1$. -/
theorem prop_minus1_of_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (k : ℕ) :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w (B ^ (w.length - 1) * n + wordVal B w.dropLast) = k
      then logRatio B (B * B ^ (w.length - 1) * n + wordVal B w) else 0) = -1 := by
  induction k with
  | zero =>
    have h1 := dSum_sub_eSum_of_isAllZero hB hw hz 0
    have h2 := eSum_sub_dSum hB hw 0
    simp only [↓reduceIte, sub_zero] at h1 h2
    linarith
  | succ k ih =>
    have h1 := dSum_sub_eSum_of_isAllZero hB hw hz (k + 1)
    have h2 := eSum_sub_dSum hB hw (k + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
    linarith

/-- Proposition 1 (`\label{prop:minus1}`, `main.tex` lines 171–179):
for every $B \ge 2$, every nonempty word $w$ over $\{0, \dots, B - 1\}$, $g = B^{|w|-1}$,
$h = \lfloor v(w)/B \rfloor$, and all $k \ge 0$,
$\sum_{n,\, a_{w,B}(g n + h) = k} L_B(B g n + v(w)) = -1$
(summing over $n \ge 1$ if $w = 0^j$ and $n \ge 0$ otherwise). -/
theorem prop_minus1 {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) (k : ℕ) :
    (∑' n : ℕ,
      if (if isAllZero w then 1 ≤ n else True) ∧
         blockCount B w (B ^ (w.length - 1) * n + wordVal B w / B) = k
      then logRatio B (B * B ^ (w.length - 1) * n + wordVal B w) else 0) = -1 := by
  rw [wordVal_div_base hw]
  by_cases hz : isAllZero w
  · simp only [hz, ↓reduceIte]; exact prop_minus1_of_isAllZero hB hw hz k
  · simp only [hz, ↓reduceIte, true_and]; exact prop_minus1_of_not_isAllZero hB hw hz k

/-- Unified $n \ge 0$ form of Proposition 1 (using $L_B(0) = 0$ at $n = 0$ when $w = 0^j$):
for all $B \ge 2$, valid $w$, and $k \ge 0$,
$\sum_{n \ge 0,\, a_{w,B}(B^{|w|-1} n + v(w.\mathrm{dropLast})) = k} L_B(B^{|w|} n + v(w)) = -1$. -/
theorem prop_minus1_nat {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) (k : ℕ) :
    (∑' n : ℕ, if blockCount B w (B ^ (w.length - 1) * n + wordVal B w.dropLast) = k
      then logRatio B (B ^ w.length * n + wordVal B w) else 0) = -1 := by
  have hpow : B ^ w.length = B * B ^ (w.length - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw.length_pos]
  rw [hpow]
  by_cases hz : isAllZero w
  · have hvw0 : wordVal B w = 0 := (wordVal_eq_zero_iff (by omega)).mpr hz
    rw [← prop_minus1_of_isAllZero hB hw hz k]
    refine tsum_congr fun n ↦ ?_
    rcases eq_zero_or_pos n with rfl | hn
    · simp [hvw0]
    · have hn1 : 1 ≤ n := hn; simp [hn1]
  · exact prop_minus1_of_not_isAllZero hB hw hz k

end PropositionOne

section LemmaTwo

open Finset Filter

/-- Lemma 2, Case 1 (`\label{lem:reduce}`, `main.tex` lines 254–258): for $1 \le r \le |b|$
with $r \le |w|$, if $b_1 \dots b_r$ is not a suffix of $w$, then for any domain predicate $P$
(in particular $n \ge 0$ or $n \ge 1$),
$\sum_{P(n),\, a_{w,B}(B^r n + v(b_1 \dots b_r)) = k} L_B(B^s n + v(b))
= \sum_{P(n),\, a_{w,B}(B^{r-1} n + v(b_1 \dots b_{r-1})) = k} L_B(B^s n + v(b))$. -/
theorem lemma_reduce_not_suffix {B : ℕ} (hB : 2 ≤ B) {w b : List ℕ} (hw : IsBaseWord B w)
    (hb : ∀ d ∈ b, d < B) {r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ b.length) (hrw : r ≤ w.length)
    (hnsuf : ¬ (b.take r <:+ w)) (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (∑' n : ℕ, if P n ∧ blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
      then logRatio B (B ^ b.length * n + wordVal B b) else 0) =
    ∑' n : ℕ, if P n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B (b.take (r - 1))) = k
      then logRatio B (B ^ b.length * n + wordVal B b) else 0 := by
  have hu_len : (b.take r).length = r := by simp [hrs]
  have hu : IsBaseWord B (b.take r) := by
    rw [isBaseWord_iff]
    refine ⟨by intro h; rw [h, List.length_nil] at hu_len; omega,
      fun d hd ↦ hb d (List.mem_of_mem_take hd)⟩
  have hdrop : (b.take r).dropLast = b.take (r - 1) := by
    rw [List.dropLast_eq_take, List.take_take, hu_len, min_eq_left (by omega)]
  refine tsum_congr fun n ↦ ?_
  have hbc := blockCount_pow_mul_add_of_not_suffix hB hw hu (by rw [hu_len]; exact hrw) hnsuf n
  rw [hu_len, hdrop] at hbc
  rw [hbc]

/-- Lemma 2, Case 2 (`\label{lem:reduce}`, `main.tex` lines 260–269) summed over $n \ge 0$:
for $1 \le r \le |b|$, if $b_1 \dots b_r$ is a suffix of $w$, then for every $k \ge 0$,
the sum over $a_{w,B}(B^r n + v(b_1 \dots b_r)) = k$ of $L_B(B^s n + v(b))$ equals
the sum over $a_{w,B}(B^{r-1} n + v(b_2 \dots b_r)) = k$ of $L_B(B^{s-1} n + v(b_2 \dots b_s))$
minus $\sum_{j \neq b_1}$ of the corresponding sums for $j b_2 \dots b_s$. -/
theorem lemma_reduce_suffix_nat {B : ℕ} (hB : 2 ≤ B) {w b : List ℕ} (hw : IsBaseWord B w)
    (hb : ∀ d ∈ b, d < B) {r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ b.length)
    (hsuf : b.take r <:+ w) (k : ℕ) :
    (∑' n : ℕ, if blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
      then logRatio B (B ^ b.length * n + wordVal B b) else 0) =
    (∑' n : ℕ, if blockCount B w (B ^ (r - 1) * n + wordVal B (b.tail.take (r - 1))) = k
      then logRatio B (B ^ (b.length - 1) * n + wordVal B b.tail) else 0) -
    ∑ j ∈ (range B).erase (b.headD 0),
      ∑' n : ℕ, if blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
        then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0 := by
  have h1B : 1 ≤ B := by omega
  have hb_ne : b ≠ [] := fun h ↦ by subst h; simp at hrs; omega
  have hb_cons : b.headD 0 :: b.tail = b := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons a t => rfl
  have hb1_lt : b.headD 0 < B := by
    have : b.headD 0 ∈ b := by rw [← hb_cons]; exact List.mem_cons_self
    exact hb _ this
  have hlen_tail : b.tail.length = b.length - 1 := by simp
  have hsum_top : Summable (fun m : ℕ ↦
      if blockCount B w (B ^ (r - 1) * m + wordVal B (b.tail.take (r - 1))) = k
      then logRatio B (B ^ (b.length - 1) * m + wordVal B b.tail) else 0) :=
    summable_logRatio_affine_of_blockCount_eq hB hw (Nat.pow_pos h1B) (Nat.pow_pos h1B) _ _ k
  have hsplit := tsum_eq_sum_range_tsum_mul_add h1B hsum_top
  rw [← add_sum_erase _ _ (mem_range.mpr hb1_lt)] at hsplit
  have hpow_r : B ^ (r - 1) * B = B ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr1]
  have hpow_s : B ^ (b.length - 1) * B = B ^ b.length := by
    rw [← pow_succ, Nat.sub_add_cancel (hr1.trans hrs)]
  have htake_len : (b.tail.take (r - 1)).length = r - 1 := by
    rw [List.length_take, hlen_tail]; omega
  have hshift_L : ∀ j n : ℕ,
      B ^ (b.length - 1) * (B * n + j) + wordVal B b.tail =
        B ^ b.length * n + wordVal B (j :: b.tail) := fun j n ↦ by
    rw [wordVal_cons, hlen_tail]; nlinarith [hpow_s]
  have hshift_a : ∀ j n : ℕ,
      B ^ (r - 1) * (B * n + j) + wordVal B (b.tail.take (r - 1)) =
        B ^ r * n + wordVal B ((j :: b.tail).take r) := fun j n ↦ by
    have htake : (j :: b.tail).take r = j :: b.tail.take (r - 1) := by
      cases r with
      | zero => omega
      | succ r' => simp
    rw [htake, wordVal_cons, htake_len]; nlinarith [hpow_r]
  have hhead_term : (∑' n : ℕ,
      if blockCount B w (B ^ (r - 1) * (B * n + b.headD 0) + wordVal B (b.tail.take (r - 1))) = k
      then logRatio B (B ^ (b.length - 1) * (B * n + b.headD 0) + wordVal B b.tail) else 0) =
      ∑' n : ℕ, if blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
        then logRatio B (B ^ b.length * n + wordVal B b) else 0 := by
    refine tsum_congr fun n ↦ ?_
    rw [hshift_L, hshift_a, hb_cons]
  have herase_term : ∀ j ∈ (range B).erase (b.headD 0),
      (∑' n : ℕ,
        if blockCount B w (B ^ (r - 1) * (B * n + j) + wordVal B (b.tail.take (r - 1))) = k
        then logRatio B (B ^ (b.length - 1) * (B * n + j) + wordVal B b.tail) else 0) =
      ∑' n : ℕ,
        if blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
        then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0 := by
    intro j hj
    have hj_ne : j ≠ b.headD 0 := (mem_erase.mp hj).1
    have hj_lt : j < B := mem_range.mp (mem_erase.mp hj).2
    have hjb_digits : ∀ d ∈ j :: b.tail, d < B := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hj_lt
      · exact hb d (List.mem_of_mem_tail hd')
    have hjb_len : (j :: b.tail).length = b.length := by simp [hlen_tail]; omega
    have hnsuf : ¬ ((j :: b.tail).take r <:+ w) := by
      intro hj_suf
      have hlen1 : (b.take r).length = r := by simp [hrs]
      have hlen2 : ((j :: b.tail).take r).length = r := by simp [hjb_len, hrs]
      have heq_w : b.take r = (j :: b.tail).take r := by
        have h1 : b.take r = w.drop (w.length - r) := by
          rcases hsuf with ⟨p, hp⟩
          rw [← hp, List.length_append, hlen1, Nat.add_sub_cancel, List.drop_left]
        have h2 : (j :: b.tail).take r = w.drop (w.length - r) := by
          rcases hj_suf with ⟨p, hp⟩
          rw [← hp, List.length_append, hlen2, Nat.add_sub_cancel, List.drop_left]
        exact h1.trans h2.symm
      cases r with
      | zero => omega
      | succ r' =>
        cases b with
        | nil => exact absurd rfl hb_ne
        | cons a t =>
          simp only [List.take_succ_cons, List.headD_cons, List.tail_cons,
            List.cons.injEq] at heq_w hj_ne
          exact hj_ne heq_w.1.symm
    have hrw : r ≤ w.length := by
      have := hsuf.length_le; rw [List.length_take] at this; omega
    have hcongr := lemma_reduce_not_suffix hB hw hjb_digits hr1 (by rw [hjb_len]; exact hrs) hrw
      hnsuf (fun _ ↦ True) k
    simp only [true_and, hjb_len] at hcongr
    rw [← hcongr]
    refine tsum_congr fun n ↦ ?_
    rw [hshift_L, hshift_a]
  rw [hhead_term, sum_congr rfl herase_term] at hsplit
  linarith

/-- Exact Lemma 2, Case 2 over $n \ge 1$ when $w = 0^j$ (`main.tex` lines 260–269):
for all $k \ge 0$, the $n \ge 1$ identity carries the boundary term
$-\mathbf{1}_{k = 0} \sum_{j = 1}^{B - 1} L_B(v(j b_2 \dots b_s))$. -/
theorem lemma_reduce_suffix_of_isAllZero_exact {B : ℕ} (hB : 2 ≤ B) {w b : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (hb : ∀ d ∈ b, d < B) {r : ℕ}
    (hr1 : 1 ≤ r) (hrs : r ≤ b.length) (hsuf : b.take r <:+ w) (k : ℕ) :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
      then logRatio B (B ^ b.length * n + wordVal B b) else 0) =
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B (b.tail.take (r - 1))) = k
      then logRatio B (B ^ (b.length - 1) * n + wordVal B b.tail) else 0) -
    (∑ j ∈ (range B).erase 0,
      ∑' n : ℕ,
        if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
        then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0) -
    if k = 0 then ∑ j ∈ (range B).erase 0, logRatio B (wordVal B (j :: b.tail)) else 0 := by
  have h1B : 1 ≤ B := by omega
  have hb_ne : b ≠ [] := fun h ↦ by subst h; simp at hrs; omega
  have htake_zero : isAllZero (b.take r) :=
    isAllZero_iff.mpr fun d hd ↦ isAllZero_iff.mp hz d (hsuf.subset hd)
  have hb_head0 : b.headD 0 = 0 := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons a t =>
      cases r with
      | zero => omega
      | succ r' => exact isAllZero_iff.mp htake_zero a (by simp)
  have htail_take_zero : isAllZero (b.tail.take (r - 1)) := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons a t =>
      cases r with
      | zero => omega
      | succ r' =>
        exact isAllZero_iff.mpr fun d hd ↦ isAllZero_iff.mp htake_zero d (by simpa using Or.inr hd)
  have hb_cons0 : 0 :: b.tail = b := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons a t => simp only [List.headD_cons] at hb_head0; simp [hb_head0]
  have hvb_eq : wordVal B b = wordVal B b.tail := by
    rw [← hb_cons0, wordVal_cons]; simp
  have hpeel : ∀ (f : ℕ → ℝ), Summable f →
      (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, if 1 ≤ n then f n else 0 := by
    intro f hf
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then f n else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    have h1 : Summable (fun n : ℕ ↦ if 1 ≤ n then f n else 0) :=
      Summable.of_norm_bounded hf.abs fun n ↦ by split_ifs <;> simp [Real.norm_eq_abs]
    have heq : f = fun n ↦ (if n = 0 then f n else 0) + (if 1 ≤ n then f n else 0) := by
      ext n
      rcases eq_zero_or_pos n with rfl | hn1
      · simp
      · have hle : 1 ≤ n := hn1; simp [hle, hn1.ne']
    conv_lhs => rw [heq]
    rw [h0.tsum_add h1, tsum_ite_eq]
  have hnat := lemma_reduce_suffix_nat hB hw hb hr1 hrs hsuf k
  rw [hb_head0] at hnat
  have hsum_L := summable_logRatio_affine_of_blockCount_eq hB hw
    (a := B ^ r) (c := B ^ b.length) (Nat.pow_pos h1B) (Nat.pow_pos h1B)
    (wordVal B (b.take r)) (wordVal B b) k
  have hsum_R1 := summable_logRatio_affine_of_blockCount_eq hB hw
    (a := B ^ (r - 1)) (c := B ^ (b.length - 1)) (Nat.pow_pos h1B) (Nat.pow_pos h1B)
    (wordVal B (b.tail.take (r - 1))) (wordVal B b.tail) k
  have hL_peel := hpeel _ hsum_L
  have hR1_peel := hpeel _ hsum_R1
  have hpeel_congr : ∀ (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ),
      (∑' n : ℕ, if 1 ≤ n then (if P n then g n else 0) else 0) =
        ∑' n : ℕ, if 1 ≤ n ∧ P n then g n else 0 := fun P _ g ↦
    tsum_congr fun n ↦ by split_ifs <;> tauto
  rw [hpeel_congr] at hL_peel hR1_peel
  have h0_eq : (if blockCount B w (B ^ r * 0 + wordVal B (b.take r)) = k
        then logRatio B (B ^ b.length * 0 + wordVal B b) else 0) =
      (if blockCount B w (B ^ (r - 1) * 0 + wordVal B (b.tail.take (r - 1))) = k
        then logRatio B (B ^ (b.length - 1) * 0 + wordVal B b.tail) else 0) := by
    simp [(wordVal_eq_zero_iff h1B).mpr htake_zero,
      (wordVal_eq_zero_iff h1B).mpr htail_take_zero, hvb_eq]
  have hR2_peel : (∑ j ∈ (range B).erase 0,
      ∑' n : ℕ, if blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
        then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0) =
      (if k = 0 then ∑ j ∈ (range B).erase 0, logRatio B (wordVal B (j :: b.tail)) else 0) +
      ∑ j ∈ (range B).erase 0,
        ∑' n : ℕ,
          if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
          then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0 := by
    have hterm : ∀ j ∈ (range B).erase 0,
        (∑' n : ℕ, if blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
          then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0) =
        (if k = 0 then logRatio B (wordVal B (j :: b.tail)) else 0) +
        ∑' n : ℕ,
          if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
          then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0 := by
      intro j hj
      have hj_lt : j < B := mem_range.mp (mem_erase.mp hj).2
      have hsum_j := summable_logRatio_affine_of_blockCount_eq hB hw
        (a := B ^ (r - 1)) (c := B ^ b.length) (Nat.pow_pos h1B) (Nat.pow_pos h1B)
        (wordVal B ((j :: b.tail).take (r - 1))) (wordVal B (j :: b.tail)) k
      rw [hpeel _ hsum_j, hpeel_congr]
      congr 1
      have hbc0 : blockCount B w (wordVal B ((j :: b.tail).take (r - 1))) = 0 := by
        have hlen_lt :
            (msbDigits B (wordVal B ((j :: b.tail).take (r - 1)))).length < w.length := by
          have hrw : r ≤ w.length := by
            have := hsuf.length_le; rw [List.length_take] at this; omega
          have hv_lt : wordVal B ((j :: b.tail).take (r - 1)) < B ^ (r - 1) := by
            have h1 := wordVal_lt_pow (B := B) (w := (j :: b.tail).take (r - 1)) fun d hd ↦ by
              have hmem := List.mem_of_mem_take hd
              rcases List.mem_cons.mp hmem with rfl | ht
              · exact hj_lt
              · exact hb d (List.mem_of_mem_tail ht)
            have hlen : ((j :: b.tail).take (r - 1)).length ≤ r - 1 := List.length_take_le _ _
            exact h1.trans_le (Nat.pow_le_pow_right h1B hlen)
          by_contra hge
          have hge' : r ≤ (msbDigits B (wordVal B ((j :: b.tail).take (r - 1)))).length := by omega
          have hpow := (length_msbDigits_ge_iff hB hr1).mp hge'
          omega
        rw [blockCount_of_isAllZero hz, subwordCount_eq_zero_of_lt_length hlen_lt]
      simp [hbc0, eq_comm]
    rw [sum_congr rfl hterm, sum_add_distrib]
    congr 1
    by_cases hk : k = 0 <;> simp [hk]
  rw [hL_peel, hR1_peel, hR2_peel, h0_eq] at hnat
  linarith

/-- Lemma 2, Case 2 over $n \ge 1$ when $w = 0^j$ and $k \ge 1$ (`main.tex` lines 260–269). -/
theorem lemma_reduce_suffix_of_isAllZero_pos {B : ℕ} (hB : 2 ≤ B) {w b : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (hb : ∀ d ∈ b, d < B) {r : ℕ}
    (hr1 : 1 ≤ r) (hrs : r ≤ b.length) (hsuf : b.take r <:+ w) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
      then logRatio B (B ^ b.length * n + wordVal B b) else 0) =
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B (b.tail.take (r - 1))) = k
      then logRatio B (B ^ (b.length - 1) * n + wordVal B b.tail) else 0) -
    ∑ j ∈ (range B).erase 0,
      ∑' n : ℕ,
        if 1 ≤ n ∧ blockCount B w (B ^ (r - 1) * n + wordVal B ((j :: b.tail).take (r - 1))) = k
        then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0 := by
  have h := lemma_reduce_suffix_of_isAllZero_exact hB hw hz hb hr1 hrs hsuf k
  have hk0 : k ≠ 0 := by omega
  simpa [hk0] using h

end LemmaTwo

end Papers.arxiv_2403_05678
