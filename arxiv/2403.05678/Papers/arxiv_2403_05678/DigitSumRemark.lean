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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digit-Sum Harmonic Series via Logarithmic Reduction

This file formalizes the base-$B$ digit-sum harmonic series limit
$\lim_{k \to \infty} \sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n} = \frac{2 \log B}{B - 1}$ for every
integer $B \ge 2$, via the logarithmic-reduction proof in Remark 2 of Allouche, Hu, and Morin
(`arXiv:2403.05678`), including an unconditional proof under standard Lean axioms of the
Allouche–Cohen–Mendès France–Shallit logarithmic identity
$\sum_{s_B(n) = k} \log\left(\frac{n + 1}{B \lfloor n / B \rfloor + B}\right) = -\log B$.

## Main declarations

- `Papers.arxiv_2403_05678.digitSum`: base-$B$ digit sum $s_B(n)$ and its arithmetic API
  (`digitSum_def`, `digitSum_zero`, `digitSum_of_lt`, `digitSum_one`, `digitSum_mul_add`,
  `digitSum_mul`, `digitSum_pow`, `digitSum_div_add_mod`, `digitSum_eq_zero_iff`,
  `digitSum_pos_iff`, `digitSum_le_self`, `digitSum_eq_one_iff`).
- `Papers.arxiv_2403_05678.digitSumHarmonicSum`: guarded fiber sum
  $\sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n}$, with `summable_inv_of_digitSum_eq`,
  `summable_subtype_inv_of_digitSum_eq`, and `digitSumHarmonicSum_one`.
- `Papers.arxiv_2403_05678.digitSumLogTerm`: logarithmic summand, with
  `summable_digitSumLogTerm_of_digitSum_eq`, `summable_subtype_digitSumLogTerm_of_digitSum_eq`,
  `tsum_digitSumLogTerm_eq_neg_log`, and `tsum_log_div_floor_eq_neg_log`.
- `Papers.arxiv_2403_05678.fractDiv`: fractional part $\{n / B\}$, with
  `div_mul_div_add_eq_one_add_fractDiv`, `digitSumLogTerm_eq_log_one_add`,
  `abs_digitSumLogTerm_sub_le`, `isBigO_digitSumLogTerm_sub`, `summable_digitSumLogTerm_sub`,
  `tendsto_tsum_digitSumLogTerm_sub_of_digitSum_eq`,
  `tendsto_tsum_div_mul_add_sub_div_mul_of_digitSum_eq`, and
  `tendsto_one_sub_mul_digitSumHarmonicSum_add_sum`.
- `Papers.arxiv_2403_05678.tendsto_digitSumHarmonicSum`,
  `Papers.arxiv_2403_05678.tendsto_tsum_inv_of_digitSum_eq`,
  `Papers.arxiv_2403_05678.tendsto_digitSumHarmonicSum_two`: main limit $\frac{2 \log B}{B - 1}$
  and base-$2$ limit $2 \log 2$.

## Source correspondence

- Equation `\label{sB}` and base-$2$ case (`main.tex`, lines
  130–139): `tendsto_digitSumHarmonicSum`, `tendsto_tsum_inv_of_digitSum_eq`,
  `tendsto_digitSumHarmonicSum_two`.
- Equation `\label{log}` (`main.tex`, lines 334–337):
  `summable_digitSumLogTerm_of_digitSum_eq`, `tsum_digitSumLogTerm_eq_neg_log`,
  `tsum_log_div_floor_eq_neg_log`.
- Remark 2 derivation (`main.tex`, lines 338–366): `fractDiv`,
  `div_mul_div_add_eq_one_add_fractDiv`, `digitSumLogTerm_eq_log_one_add`,
  `abs_digitSumLogTerm_sub_le`, `isBigO_digitSumLogTerm_sub`,
  `tendsto_tsum_digitSumLogTerm_sub_of_digitSum_eq`,
  `tendsto_tsum_div_mul_add_sub_div_mul_of_digitSum_eq`,
  `tendsto_one_sub_mul_digitSumHarmonicSum_add_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05678

section DigitSumBasic

/-- The sum $s_B(n)$ of the base-$B$ digits of a natural number $n$. -/
def digitSum (B n : ℕ) : ℕ := (Nat.digits B n).sum

lemma digitSum_def (B n : ℕ) : digitSum B n = (Nat.digits B n).sum := by rfl

@[simp] lemma digitSum_zero (B : ℕ) : digitSum B 0 = 0 := by simp [digitSum]

@[simp] lemma digitSum_of_lt {B n : ℕ} (hn : n < B) : digitSum B n = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [digitSum, Nat.digits_of_lt B n hn0 hn]

@[simp] lemma digitSum_one {B : ℕ} (hB : 2 ≤ B) : digitSum B 1 = 1 := digitSum_of_lt hB

/-- For $B \ge 2$, $n \in \mathbb{N}$, and $j < B$, $s_B(B n + j) = s_B(n) + j$. -/
lemma digitSum_mul_add {B : ℕ} (hB : 2 ≤ B) (n j : ℕ) (hj : j < B) :
    digitSum B (B * n + j) = digitSum B n + j := by
  rcases eq_zero_or_pos n with rfl | hn
  · simpa using digitSum_of_lt hj
  · rw [digitSum, add_comm, Nat.digits_add B hB j n hj (Or.inr hn.ne'),
      List.sum_cons, add_comm, ← digitSum]

/-- For $B \ge 2$ and $n \in \mathbb{N}$, $s_B(B n) = s_B(n)$. -/
lemma digitSum_mul {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : digitSum B (B * n) = digitSum B n := by
  simpa using digitSum_mul_add hB n 0 (by omega)

/-- For $B \ge 2$ and $j \in \mathbb{N}$, $s_B(B^j) = 1$. -/
lemma digitSum_pow {B : ℕ} (hB : 2 ≤ B) (j : ℕ) : digitSum B (B ^ j) = 1 := by
  induction j with
  | zero => exact digitSum_one hB
  | succ j ih => rw [pow_succ', digitSum_mul hB, ih]

/-- For $B \ge 2$ and $n \in \mathbb{N}$, $s_B(n / B) + (n \bmod B) = s_B(n)$. -/
lemma digitSum_div_add_mod {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    digitSum B (n / B) + n % B = digitSum B n := by
  have h := digitSum_mul_add hB (n / B) (n % B) (Nat.mod_lt n (by omega))
  rwa [Nat.div_add_mod, eq_comm] at h

@[simp] lemma digitSum_eq_zero_iff {B n : ℕ} : digitSum B n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hn
  have hne : Nat.digits B n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : (Nat.digits B n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero B hn
  have hle := List.le_sum_of_mem (List.getLast_mem hne)
  rw [← digitSum_def] at hle; omega

@[simp] lemma digitSum_pos_iff {B n : ℕ} : 0 < digitSum B n ↔ 0 < n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, digitSum_eq_zero_iff]

/-- For $B \ge 2$ and $n \in \mathbb{N}$, $s_B(n) \le n$. -/
lemma digitSum_le_self {B : ℕ} (hB : 2 ≤ B) (n : ℕ) : digitSum B n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n B with hlt | hge
    · rw [digitSum_of_lt hlt]
    · have hdiv_le := ih (n / B) (Nat.div_lt_self (by omega) hB)
      have hmul := Nat.le_mul_of_pos_left (n / B) (by omega : 0 < B)
      have hdm := Nat.div_add_mod n B
      rw [← digitSum_div_add_mod hB n]; omega

/-- For $B \ge 2$ and $n \in \mathbb{N}$, $s_B(n) = 1$ iff $n = B^j$ for some $j \in \mathbb{N}$. -/
lemma digitSum_eq_one_iff {B n : ℕ} (hB : 2 ≤ B) :
    digitSum B n = 1 ↔ ∃ j : ℕ, n = B ^ j := by
  refine ⟨?_, fun ⟨j, hj⟩ ↦ hj ▸ digitSum_pow hB j⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; rcases lt_or_ge n B with hlt | hge
    · rw [digitSum_of_lt hlt] at hn; exact ⟨0, by simp [hn]⟩
    · have hsum_pos : 0 < digitSum B (n / B) := digitSum_pos_iff.mpr (Nat.div_pos hge (by omega))
      have hdiv_mod := digitSum_div_add_mod hB n
      obtain ⟨j, hj⟩ := ih (n / B) (Nat.div_lt_self (by omega) hB) (by omega)
      exact ⟨j + 1, by rw [pow_succ', ← hj]; have := Nat.div_add_mod n B; omega⟩

end DigitSumBasic

section HarmonicSummability

open Finset Filter
open scoped Topology

/-- The explicitly $n \ge 1$-guarded reciprocal sum $\sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n}$. -/
noncomputable def digitSumHarmonicSum (B k : ℕ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0

lemma digitSumHarmonicSum_def (B k : ℕ) :
    digitSumHarmonicSum B k =
      ∑' n : ℕ, if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0 := by rfl

@[simp] lemma digitSumHarmonicSum_zero (B : ℕ) : digitSumHarmonicSum B 0 = 0 := by
  have hzero : ∀ n : ℕ, ¬ (1 ≤ n ∧ n = 0) := by omega
  simp [digitSumHarmonicSum_def, hzero]

/-- For every base $B$ and $k \in \mathbb{N}$, `digitSumHarmonicSum B k` is nonnegative. -/
lemma digitSumHarmonicSum_nonneg (B k : ℕ) : 0 ≤ digitSumHarmonicSum B k :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- For $k \ge 1$, the guard $1 \le n$ in `digitSumHarmonicSum B k` is redundant. -/
lemma digitSumHarmonicSum_eq_tsum_of_pos (B : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    digitSumHarmonicSum B k = ∑' n : ℕ, if digitSum B n = k then (n : ℝ)⁻¹ else 0 := by
  rw [digitSumHarmonicSum_def]; refine tsum_congr fun n ↦ ?_
  by_cases h : digitSum B n = k
  · simp [h, (digitSum_pos_iff.mp (hk.trans_eq h.symm)).ne']
  · simp [h]

private lemma card_filter_range_pow_succ_digitSum_le {B : ℕ} (hB : 2 ≤ B) (j k : ℕ) :
    ({n ∈ range (B ^ (j + 1)) | digitSum B n = k}).card ≤ (j + k).choose k := by
  induction j generalizing k with
  | zero =>
    simp only [zero_add, pow_one, Nat.choose_self]; refine card_le_one.mpr fun x hx y hy ↦ ?_
    simp only [mem_filter, mem_range] at hx hy
    rw [digitSum_of_lt hx.1] at hx; rw [digitSum_of_lt hy.1] at hy; omega
  | succ j ih =>
    let s := {n ∈ range (B ^ (j + 1 + 1)) | digitSum B n = k}
    have hsub : image (· / B) s ⊆
        (range (k + 1)).biUnion (fun r ↦ {m ∈ range (B ^ (j + 1)) | digitSum B m = r}) := by
      intro m hm; simp only [s, mem_image, mem_filter, mem_range, mem_biUnion] at hm ⊢
      rcases hm with ⟨n, ⟨hn_lt, rfl⟩, rfl⟩
      refine ⟨digitSum B (n / B), by have := digitSum_div_add_mod hB n; omega, ?_, rfl⟩
      rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']; exact hn_lt
    have hinj : Set.InjOn (· / B) (s : Set ℕ) := fun n₁ hn₁ n₂ hn₂ hdiv ↦ by
      dsimp at hdiv; have h₁ := digitSum_div_add_mod hB n₁; have h₂ := digitSum_div_add_mod hB n₂
      have hk₁ := (mem_filter.mp hn₁).2; have hk₂ := (mem_filter.mp hn₂).2; rw [hdiv] at h₁
      rw [← Nat.div_add_mod n₁ B, ← Nat.div_add_mod n₂ B, hdiv, show n₁ % B = n₂ % B by omega]
    have hchoose : ∑ r ∈ range (k + 1), (j + r).choose r = (j + 1 + k).choose k := by
      have h : ∑ r ∈ range (k + 1), (j + r).choose r = ∑ r ∈ range (k + 1), (r + j).choose j :=
        sum_congr rfl fun r _ ↦ by rw [add_comm, Nat.choose_symm_add]
      rw [h, Nat.sum_range_add_choose, add_comm k j, add_assoc, ← Nat.choose_symm_add]; ac_rfl
    calc s.card = (image (· / B) s).card := (card_image_of_injOn hinj).symm
      _ ≤ ∑ r ∈ range (k + 1), ({m ∈ range (B ^ (j + 1)) | digitSum B m = r}).card :=
        (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ r ∈ range (k + 1), (j + r).choose r := sum_le_sum fun r _ ↦ ih r
      _ = (j + 1 + k).choose k := hchoose

/-- For $B \ge 2$ and $k \in \mathbb{N}$, $\sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n}$ is summable. -/
theorem summable_inv_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0) := by
  have hr : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
  have hgeom := summable_choose_mul_geometric_of_norm_lt_one k hr
  have hstep : ∀ j : ℕ,
      (∑ n ∈ Ico (B ^ j) (B ^ (j + 1)), if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0) ≤
        ((j + k).choose k : ℝ) * ((B : ℝ)⁻¹) ^ j := fun j ↦ by
      have hcard : ({n ∈ Ico (B ^ j) (B ^ (j + 1)) | 1 ≤ n ∧ digitSum B n = k}).card ≤
          (j + k).choose k := (card_le_card fun n hn ↦ by
        simp only [mem_filter, mem_Ico, mem_range] at hn ⊢
        exact ⟨hn.1.2, hn.2.2⟩).trans (card_filter_range_pow_succ_digitSum_le hB j k)
      rw [← sum_filter]
      refine (sum_le_sum (g := fun _ ↦ ((B : ℝ)⁻¹) ^ j) fun n hn ↦ ?_).trans ?_
      · rw [inv_pow, ← Nat.cast_pow]
        exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hn).1).1)
      · simp only [inv_pow, sum_const, nsmul_eq_mul]; gcongr
  have hIco : ∀ J : ℕ, (∑ n ∈ range (B ^ J), if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0) =
      ∑ j ∈ range J, ∑ n ∈ Ico (B ^ j) (B ^ (j + 1)),
        if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0 :=
    Nat.rec (by simp) fun J ih ↦ by
      rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ J)),
        ih, sum_range_succ]
  refine summable_of_sum_le (c := ∑' j : ℕ, ((j + k).choose k : ℝ) * ((B : ℝ)⁻¹) ^ j)
    (fun _ ↦ by split_ifs <;> positivity) fun s ↦ ?_
  let J := s.sup id + 1
  have hs : s ⊆ range (B ^ J) := fun n hn ↦ mem_range.mpr <|
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (Nat.lt_pow_self (by omega)).le
  exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by split_ifs <;> positivity).trans <|
    (hIco J).trans_le <| (sum_le_sum fun j _ ↦ hstep j).trans
      (hgeom.sum_le_tsum (range J) fun _ _ ↦ by positivity)

/-- Subtype summability of $\sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n}$ for $B \ge 2$. -/
theorem summable_subtype_inv_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun n : {n : ℕ // 1 ≤ n ∧ digitSum B n = k} ↦ (n.1 : ℝ)⁻¹) :=
  ((summable_inv_of_digitSum_eq hB k).comp_injective Subtype.val_injective).congr fun n ↦ by
    simp [n.2]

/-- Benchmark at $k = 1$: for $B \ge 2$, `digitSumHarmonicSum B 1 = B / (B - 1)`. -/
theorem digitSumHarmonicSum_one {B : ℕ} (hB : 2 ≤ B) :
    digitSumHarmonicSum B 1 = (B : ℝ) / ((B : ℝ) - 1) := by
  rw [digitSumHarmonicSum_eq_tsum_of_pos B le_rfl,
    ← (Nat.pow_right_injective hB).tsum_eq fun n hn ↦ by
      rw [Function.mem_support] at hn
      by_cases h1 : digitSum B n = 1
      · obtain ⟨j, hj⟩ := (digitSum_eq_one_iff hB).mp h1; exact ⟨j, hj.symm⟩
      · simp [h1] at hn,
    show (∑' j : ℕ, if digitSum B (B ^ j) = 1 then ((B ^ j : ℕ) : ℝ)⁻¹ else 0) =
      ∑' j : ℕ, ((B : ℝ)⁻¹) ^ j from tsum_congr fun j ↦ by simp [digitSum_pow hB j, inv_pow]]
  have hr : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show B ≠ 1 by omega))
  rw [tsum_geometric_of_norm_lt_one hr]; field_simp

end HarmonicSummability

section LogarithmicIdentity

open Finset Filter
open scoped Topology

/-- The logarithmic summand $\log\left(\frac{n + 1}{B \lfloor n / B \rfloor + B}\right)$. -/
noncomputable def digitSumLogTerm (B n : ℕ) : ℝ :=
  Real.log (((n : ℝ) + 1) / ((B : ℝ) * ((n / B : ℕ) : ℝ) + (B : ℝ)))

lemma digitSumLogTerm_def (B n : ℕ) :
    digitSumLogTerm B n =
      Real.log (((n : ℝ) + 1) / ((B : ℝ) * ((n / B : ℕ) : ℝ) + (B : ℝ))) := by rfl

@[simp] lemma digitSumLogTerm_zero (B : ℕ) : digitSumLogTerm B 0 = -Real.log B := by
  simp [digitSumLogTerm_def]

/-- For $B \ge 1$ and $n \in \mathbb{N}$, `n / B` equals $\lfloor (n : \mathbb{R}) / B \rfloor$. -/
lemma natCast_div_eq_floor {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    ((n / B : ℕ) : ℤ) = ⌊(n : ℝ) / (B : ℝ)⌋ := by
  symm; rw [Int.floor_eq_iff, Int.cast_natCast]
  have hB_pos : (0 : ℝ) < B := by positivity
  have hdm : (B : ℝ) * ((n / B : ℕ) : ℝ) + ((n % B : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n B
  have hmod : ((n % B : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast Nat.mod_lt n (by omega)
  have hnn : (0 : ℝ) ≤ ((n % B : ℕ) : ℝ) := by positivity
  exact ⟨(le_div_iff₀ hB_pos).mpr (by linarith), (div_lt_iff₀ hB_pos).mpr (by linarith)⟩

/-- For $B \ge 1$, `digitSumLogTerm B n` coincides with the `Int.floor` expression. -/
lemma digitSumLogTerm_eq_log_floor {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    digitSumLogTerm B n =
      Real.log (((n : ℝ) + 1) / ((B : ℝ) * (⌊(n : ℝ) / (B : ℝ)⌋ : ℝ) + (B : ℝ))) := by
  rw [digitSumLogTerm_def, ← natCast_div_eq_floor hB n, Int.cast_natCast]

/-- For $B \ge 1$, $m \in \mathbb{N}$, and $j < B$,
$\mathrm{digitSumLogTerm}\,B\,(B m + j) = \log\left(\frac{B m + j + 1}{B m + B}\right)$. -/
lemma digitSumLogTerm_mul_add {B : ℕ} (hB : 1 ≤ B) (m : ℕ) {j : ℕ} (hj : j < B) :
    digitSumLogTerm B (B * m + j) =
      Real.log ((((B * m + j : ℕ) : ℝ) + 1) / ((B : ℝ) * (m : ℝ) + (B : ℝ))) := by
  rw [digitSumLogTerm_def, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]

private noncomputable def logStep (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.log ((n : ℝ) / ((n : ℝ) + 1))

private lemma logStep_of_pos {n : ℕ} (hn : 1 ≤ n) :
    logStep n = Real.log (n : ℝ) - Real.log ((n : ℝ) + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < n := by positivity
  simp only [logStep, hn0, ↓reduceIte]; exact Real.log_div hpos.ne' (by positivity)

private lemma abs_logStep_le_inv {n : ℕ} (hn : 1 ≤ n) : |logStep n| ≤ (n : ℝ)⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < n := by positivity
  have hnonpos : logStep n ≤ 0 := by
    simp only [logStep, hn0, ↓reduceIte]
    exact Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  rw [abs_of_nonpos hnonpos]; simp only [logStep, hn0, ↓reduceIte, ← Real.log_inv, inv_div]
  have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) by positivity)
  have hdiv : ((n : ℝ) + 1) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
    rw [add_div, div_self hpos.ne', add_sub_cancel_left, one_div]
  linarith

private lemma sum_Ico_logStep_eq_digitSumLogTerm {B : ℕ} (hB : 1 ≤ B) (m : ℕ) {j : ℕ}
    (hj : j < B) :
    (∑ r ∈ Ico (j + 1) B, logStep (B * m + r)) = digitSumLogTerm B (B * m + j) := by
  have hcongr : (∑ r ∈ Ico (j + 1) B, logStep (B * m + r)) =
      ∑ r ∈ Ico (j + 1) B,
        (Real.log ((B * m + r : ℕ) : ℝ) - Real.log ((B * m + (r + 1) : ℕ) : ℝ)) :=
    sum_congr rfl fun r hr ↦ by
      rw [logStep_of_pos (by have := (mem_Ico.mp hr).1; omega)]; congr 2; push_cast; ring
  have htelesc : ∀ b : ℕ, j + 1 ≤ b →
      (∑ r ∈ Ico (j + 1) b,
        (Real.log ((B * m + r : ℕ) : ℝ) - Real.log ((B * m + (r + 1) : ℕ) : ℝ))) =
        Real.log ((B * m + (j + 1) : ℕ) : ℝ) - Real.log ((B * m + b : ℕ) : ℝ) :=
    Nat.le_induction (by simp) fun b hab ih ↦ by rw [sum_Ico_succ_top hab, ih]; ring
  rw [hcongr, htelesc B hj, digitSumLogTerm_mul_add hB m hj,
    show ((B * m + (j + 1) : ℕ) : ℝ) = ((B * m + j : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((B * m + B : ℕ) : ℝ) = (B : ℝ) * (m : ℝ) + (B : ℝ) by push_cast; ring,
    ← Real.log_div (by positivity) (by positivity)]

private lemma sum_range_logStep_eq {B : ℕ} (hB : 2 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    (∑ r ∈ range B, logStep (B * m + r)) = logStep m := by
  have h1B : 1 ≤ B := by omega
  have hrange : range B = insert 0 (Ico 1 B) := by
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, sum_insert (by simp), Nat.add_zero,
    sum_Ico_logStep_eq_digitSumLogTerm h1B m (by omega : 0 < B),
    digitSumLogTerm_mul_add h1B m (by omega : 0 < B), Nat.add_zero,
    logStep_of_pos hm, logStep_of_pos (Nat.mul_pos (by omega) hm),
    Real.log_div (by positivity) (by positivity)]
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hm0 : (0 : ℝ) < m := by positivity
  have h1 : Real.log ((B * m : ℕ) : ℝ) = Real.log (B : ℝ) + Real.log (m : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hB0 hm0.ne']
  have h2 : Real.log ((B : ℝ) * (m : ℝ) + (B : ℝ)) =
      Real.log (B : ℝ) + Real.log ((m : ℝ) + 1) := by
    rw [show (B : ℝ) * (m : ℝ) + (B : ℝ) = (B : ℝ) * ((m : ℝ) + 1) by ring,
      Real.log_mul hB0 (by positivity)]
  linarith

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

private lemma summable_of_summable_mul_add {B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ j ∈ range B, Summable (fun m : ℕ ↦ f (B * m + j))) : Summable f :=
  (hasSum_mod_split hB (s := fun j ↦ ∑' m : ℕ, f (B * m + j)) fun j hj ↦ (hf j hj).hasSum).summable

private lemma tsum_eq_sum_range_tsum_mul_add {B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑ j ∈ range B, ∑' m : ℕ, f (B * m + j) :=
  (hasSum_mod_split hB (s := fun j ↦ ∑' m : ℕ, f (B * m + j)) fun j _ ↦
    (hf.comp_injective ((add_left_injective j).comp
      (mul_right_injective₀ (by omega : B ≠ 0)))).hasSum).tsum_eq

private lemma sum_range_ite_add_eq (s k r : ℕ) (x : ℝ) :
    (∑ j ∈ range r, if s + j = k then x else 0) = if s ≤ k ∧ k < s + r then x else 0 := by
  by_cases h : s ≤ k ∧ k < s + r
  · rw [sum_eq_single (k - s)]
    · have heq : s + (k - s) = k := by omega
      simp [h, heq]
    · intro j _ hj; have hne : s + j ≠ k := by omega
      simp [hne]
    · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem
  · simp only [h, ↓reduceIte]; refine sum_eq_zero fun j hj ↦ ?_
    have hne : s + j ≠ k := by rw [mem_range] at hj; omega
    simp [hne]

private lemma summable_logStep_add_eq {B : ℕ} (hB : 2 ≤ B) (k j r : ℕ) :
    Summable (fun m : ℕ ↦ if digitSum B m + j = k then logStep (B * m + r) else 0) := by
  have h0 : Summable (fun m : ℕ ↦ if m = 0 then |logStep r| else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]
  refine Summable.of_norm_bounded (h0.add (summable_inv_of_digitSum_eq hB (k - j))) fun m ↦ ?_
  rw [Real.norm_eq_abs]; rcases eq_zero_or_pos m with rfl | hm
  · have h10 : ¬ (1 ≤ 0) := by decide
    simp only [digitSum_zero, mul_zero, zero_add, ↓reduceIte, h10, false_and, add_zero]
    split_ifs <;> simp
  · have hm1 : 1 ≤ m := hm
    have hbm1 : 1 ≤ B * m + r := Nat.le_trans (Nat.mul_pos (by omega) hm) (Nat.le_add_right _ _)
    simp only [hm.ne', ↓reduceIte, zero_add, hm1, true_and]
    by_cases hk : digitSum B m + j = k
    · have hsub : digitSum B m = k - j := by omega
      have hkj : k - j + j = k := by omega
      simp only [hsub, hkj, ↓reduceIte]
      refine (abs_logStep_le_inv hbm1).trans (inv_anti₀ (Nat.cast_pos.mpr hm1) ?_)
      exact_mod_cast (Nat.le_mul_of_pos_left m (by omega)).trans (Nat.le_add_right _ _)
    · simp only [hk, ↓reduceIte, abs_zero]; split_ifs <;> positivity

private lemma summable_logStep_eq {B : ℕ} (hB : 2 ≤ B) (k r : ℕ) :
    Summable (fun m : ℕ ↦ if digitSum B m = k then logStep (B * m + r) else 0) := by
  simpa using summable_logStep_add_eq hB k 0 r

private lemma summable_logStep_mem {B : ℕ} (hB : 2 ≤ B) (k r : ℕ) :
    Summable (fun m : ℕ ↦
      if digitSum B m ≤ k ∧ k < digitSum B m + r then logStep (B * m + r) else 0) :=
  (summable_sum fun j (_ : j ∈ range r) ↦ summable_logStep_add_eq hB k j r).congr fun m ↦
    sum_range_ite_add_eq (digitSum B m) k r (logStep (B * m + r))

/-- For $B \ge 2$ and $k \in \mathbb{N}$,
$\sum_{s_B(n) = k} \log\left(\frac{n + 1}{B \lfloor n / B \rfloor + B}\right)$ is summable. -/
theorem summable_digitSumLogTerm_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun n : ℕ ↦ if digitSum B n = k then digitSumLogTerm B n else 0) := by
  have h1B : 1 ≤ B := by omega
  refine summable_of_summable_mul_add h1B fun j hj ↦ ?_
  have hj_lt : j < B := mem_range.mp hj
  refine (summable_sum fun r (_ : r ∈ Ico (j + 1) B) ↦
    summable_logStep_add_eq hB k j r).congr fun m ↦ ?_
  rw [digitSum_mul_add hB m j hj_lt, ← sum_Ico_logStep_eq_digitSumLogTerm h1B m hj_lt]
  split_ifs <;> simp

/-- Subtype summability of `digitSumLogTerm B` over $s_B(n) = k$ ($B \ge 2$). -/
theorem summable_subtype_digitSumLogTerm_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun n : {n : ℕ // digitSum B n = k} ↦ digitSumLogTerm B n.1) :=
  ((summable_digitSumLogTerm_of_digitSum_eq hB k).comp_injective
    Subtype.val_injective).congr fun n ↦ by simp [n.2]

private lemma tsum_digitSumLogTerm_eq_sum_range {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0) =
      ∑ r ∈ range B, ∑' m : ℕ,
        if digitSum B m ≤ k ∧ k < digitSum B m + r then logStep (B * m + r) else 0 := by
  have h1B : 1 ≤ B := by omega
  have hswap : ∀ f : ℕ → ℕ → ℝ,
      (∑ j ∈ range B, ∑ r ∈ Ico (j + 1) B, f j r) = ∑ r ∈ range B, ∑ j ∈ range r, f j r :=
    fun f ↦ by
      have h1 : (∑ j ∈ range B, ∑ r ∈ Ico (j + 1) B, f j r) =
          ∑ j ∈ range B, ∑ r ∈ range B, if j < r then f j r else 0 := sum_congr rfl fun j _ ↦ by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [mem_Ico, mem_range, mem_filter]; omega
      rw [h1, sum_comm]; exact sum_congr rfl fun r hr ↦ by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [mem_range, mem_filter] at hr ⊢; omega
  calc (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0)
    _ = ∑ j ∈ range B, ∑ r ∈ Ico (j + 1) B, ∑' m : ℕ,
          if digitSum B m + j = k then logStep (B * m + r) else 0 := by
      rw [tsum_eq_sum_range_tsum_mul_add h1B (summable_digitSumLogTerm_of_digitSum_eq hB k)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < B := mem_range.mp hj
      rw [← Summable.tsum_finsetSum (fun r _ ↦ summable_logStep_add_eq hB k j r)]
      refine tsum_congr fun m ↦ ?_
      rw [digitSum_mul_add hB m j hj_lt, ← sum_Ico_logStep_eq_digitSumLogTerm h1B m hj_lt]
      split_ifs <;> simp
    _ = ∑ r ∈ range B, ∑' m : ℕ,
          if digitSum B m ≤ k ∧ k < digitSum B m + r then logStep (B * m + r) else 0 := by
      rw [hswap]; refine sum_congr rfl fun r _ ↦ ?_
      rw [← Summable.tsum_finsetSum (fun j _ ↦ summable_logStep_add_eq hB k j r)]
      exact tsum_congr fun m ↦ sum_range_ite_add_eq (digitSum B m) k r (logStep (B * m + r))

private lemma tsum_digitSumLogTerm_succ_sub {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' n : ℕ, if digitSum B n = k + 1 then digitSumLogTerm B n else 0) -
      (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0) = 0 := by
  have h1B : 1 ≤ B := by omega
  have hlog_sum : Summable (fun n : ℕ ↦ if digitSum B n = k + 1 then logStep n else 0) :=
    Summable.of_norm_bounded (summable_inv_of_digitSum_eq hB (k + 1)) fun n ↦ by
      rw [Real.norm_eq_abs]; rcases eq_zero_or_pos n with rfl | hn
      · simp
      · simp only [show 1 ≤ n from hn, true_and]; split_ifs
        · exact abs_logStep_le_inv hn
        · simp
  calc (∑' n : ℕ, if digitSum B n = k + 1 then digitSumLogTerm B n else 0) -
        (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0)
    _ = ∑ r ∈ range B, ((∑' m : ℕ, if digitSum B m = k + 1 then logStep (B * m + r) else 0) -
          (∑' m : ℕ, if digitSum B m + r = k + 1 then logStep (B * m + r) else 0)) := by
      rw [tsum_digitSumLogTerm_eq_sum_range hB (k + 1), tsum_digitSumLogTerm_eq_sum_range hB k,
        ← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← (summable_logStep_mem hB (k + 1) r).tsum_sub (summable_logStep_mem hB k r),
        ← (summable_logStep_eq hB (k + 1) r).tsum_sub (summable_logStep_add_eq hB (k + 1) r r)]
      exact tsum_congr fun m ↦ by split_ifs <;> first | omega | ring
    _ = (∑' m : ℕ, if digitSum B m = k + 1 then logStep m else 0) -
          (∑' n : ℕ, if digitSum B n = k + 1 then logStep n else 0) := by
      rw [sum_sub_distrib]; congr 1
      · rw [← Summable.tsum_finsetSum (fun r _ ↦ summable_logStep_eq hB (k + 1) r)]
        refine tsum_congr fun m ↦ ?_
        by_cases hm : digitSum B m = k + 1
        · simp only [hm, ↓reduceIte]
          exact sum_range_logStep_eq hB (digitSum_pos_iff.mp (show 0 < digitSum B m by omega))
        · simp [hm]
      · rw [tsum_eq_sum_range_tsum_mul_add h1B hlog_sum]
        exact sum_congr rfl fun r hr ↦ tsum_congr fun m ↦ by
          rw [digitSum_mul_add hB m r (mem_range.mp hr)]
    _ = 0 := sub_self _

/-- The Allouche–Cohen–Mendès France–Shallit logarithmic identity ($B \ge 2$):
$\sum_{s_B(n) = k} \log\left(\frac{n + 1}{B \lfloor n / B \rfloor + B}\right) = -\log B$. -/
theorem tsum_digitSumLogTerm_eq_neg_log {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0) = -Real.log B := by
  induction k with
  | zero => simp_rw [digitSum_eq_zero_iff]; rw [tsum_ite_eq, digitSumLogTerm_zero]
  | succ k ih => linarith [tsum_digitSumLogTerm_succ_sub hB k]

/-- Floor form of the Allouche–Cohen–Mendès France–Shallit logarithmic identity ($B \ge 2$). -/
theorem tsum_log_div_floor_eq_neg_log {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    (∑' n : ℕ, if digitSum B n = k then
        Real.log (((n : ℝ) + 1) / ((B : ℝ) * (⌊(n : ℝ) / (B : ℝ)⌋ : ℝ) + (B : ℝ))) else 0) =
      -Real.log B := by
  simp_rw [← digitSumLogTerm_eq_log_floor (show 1 ≤ B by omega)]
  exact tsum_digitSumLogTerm_eq_neg_log hB k

end LogarithmicIdentity

section FractionalPartAsymptotic

open Asymptotics Finset Filter
open scoped Topology

/-- The fractional part $\{n / B\} := n / B - \lfloor n / B \rfloor$ via natural division. -/
noncomputable def fractDiv (B n : ℕ) : ℝ := (n : ℝ) / (B : ℝ) - ((n / B : ℕ) : ℝ)

lemma fractDiv_def (B n : ℕ) :
    fractDiv B n = (n : ℝ) / (B : ℝ) - ((n / B : ℕ) : ℝ) := by rw [fractDiv]

@[simp] lemma fractDiv_zero (B : ℕ) : fractDiv B 0 = 0 := by simp [fractDiv_def]

/-- For $B \ge 1$, `fractDiv B n` equals $n / B - \lfloor (n : \mathbb{R}) / B \rfloor$. -/
lemma fractDiv_eq_sub_floor {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    fractDiv B n = (n : ℝ) / (B : ℝ) - (⌊(n : ℝ) / (B : ℝ)⌋ : ℝ) := by
  rw [fractDiv_def, ← natCast_div_eq_floor hB n, Int.cast_natCast]

/-- For $B \ge 1$ and $n \in \mathbb{N}$, $B \{n / B\} = n \bmod B$. -/
lemma mul_fractDiv {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    (B : ℝ) * fractDiv B n = ((n % B : ℕ) : ℝ) := by
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hdm : (B : ℝ) * ((n / B : ℕ) : ℝ) + ((n % B : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n B
  rw [fractDiv_def, mul_sub, mul_div_cancel₀ _ hB0]; linarith

/-- For $B \ge 1$ and $n \in \mathbb{N}$, $0 \le \{n / B\}$. -/
lemma fractDiv_nonneg {B : ℕ} (hB : 1 ≤ B) (n : ℕ) : 0 ≤ fractDiv B n := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hmod : (0 : ℝ) ≤ ((n % B : ℕ) : ℝ) := by positivity
  nlinarith [mul_fractDiv hB n]

/-- For $B \ge 1$ and $n \in \mathbb{N}$, $\{n / B\} < 1$. -/
lemma fractDiv_lt_one {B : ℕ} (hB : 1 ≤ B) (n : ℕ) : fractDiv B n < 1 := by
  have hB_pos : (0 : ℝ) < B := by positivity
  have hmod : ((n % B : ℕ) : ℝ) < (B : ℝ) := by exact_mod_cast Nat.mod_lt n (by omega)
  nlinarith [mul_fractDiv hB n]

private lemma add_mul_one_sub_fractDiv {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    (n : ℝ) + (B : ℝ) * (1 - fractDiv B n) = (B : ℝ) * ((n / B : ℕ) : ℝ) + (B : ℝ) := by
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hmul : (B : ℝ) * fractDiv B n = (n : ℝ) - (B : ℝ) * ((n / B : ℕ) : ℝ) := by
    rw [fractDiv_def, mul_sub, mul_div_cancel₀ _ hB0]
  linarith

/-- Exact fractional-part decomposition ($B \ge 1$):
$\frac{n + 1}{B \lfloor n / B \rfloor + B} = 1 + \frac{1 - B + B \{n/B\}}{n + B(1 - \{n/B\})}$. -/
theorem div_mul_div_add_eq_one_add_fractDiv {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    ((n : ℝ) + 1) / ((B : ℝ) * ((n / B : ℕ) : ℝ) + (B : ℝ)) =
      1 + (1 - (B : ℝ) + (B : ℝ) * fractDiv B n) /
        ((n : ℝ) + (B : ℝ) * (1 - fractDiv B n)) := by
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hden_pos : (0 : ℝ) < (B : ℝ) * ((n / B : ℕ) : ℝ) + (B : ℝ) := by positivity
  rw [add_mul_one_sub_fractDiv hB n, one_add_div hden_pos.ne', fractDiv_def, mul_sub,
    mul_div_cancel₀ _ hB0]
  congr 1; ring

/-- Logarithmic fractional-part identity ($B \ge 1$):
`digitSumLogTerm B n = log (1 + (1 - B + B * fractDiv B n) / (n + B * (1 - fractDiv B n)))`. -/
theorem digitSumLogTerm_eq_log_one_add {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    digitSumLogTerm B n =
      Real.log (1 + (1 - (B : ℝ) + (B : ℝ) * fractDiv B n) /
        ((n : ℝ) + (B : ℝ) * (1 - fractDiv B n))) := by
  rw [digitSumLogTerm_def, div_mul_div_add_eq_one_add_fractDiv hB n]

private lemma log_one_add_sub_bounds {x : ℝ} (hx : 0 < 1 + x) :
    -(x ^ 2 / (1 + x)) ≤ Real.log (1 + x) - x ∧ Real.log (1 + x) - x ≤ 0 := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hx]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx); rw [Real.log_inv] at hinv
  have halg : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by field_simp [hx.ne']; ring
  linarith

/-- Explicit $\mathcal{O}(1 / n^2)$ bound ($B \ge 1$, $n \ge 1$):
$\left|\mathrm{digitSumLogTerm}\,B\,n - \left(\frac{1 - B}{n} + \frac{B \{n/B\}}{n}\right)\right|
\le \frac{B^2}{n^2}$. -/
theorem abs_digitSumLogTerm_sub_le {B : ℕ} (hB : 1 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    |digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ))| ≤
      (B : ℝ) ^ 2 / ((n : ℝ) ^ 2) := by
  let A : ℝ := 1 - (B : ℝ) + (B : ℝ) * fractDiv B n
  let D : ℝ := (n : ℝ) + (B : ℝ) * (1 - fractDiv B n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB_pos : (0 : ℝ) < B := by positivity
  have hfr_nonneg := fractDiv_nonneg hB n; have hfr_lt := fractDiv_lt_one hB n
  have hmul_nonneg : 0 ≤ (B : ℝ) * fractDiv B n := mul_nonneg hB_pos.le hfr_nonneg
  have hmod_le : (B : ℝ) * fractDiv B n ≤ (B : ℝ) - 1 := by
    rw [mul_fractDiv hB n]
    have : ((n % B : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Nat.mod_lt n (by omega))
    rwa [Nat.cast_sub hB, Nat.cast_one] at this
  have hA_nonpos : A ≤ 0 := by dsimp [A]; linarith
  have hA_ge : -(B : ℝ) ≤ A := by dsimp [A]; linarith
  have hD_gt : (n : ℝ) < D := by
    have : 0 < (B : ℝ) * (1 - fractDiv B n) := mul_pos hB_pos (by linarith)
    dsimp [D]; linarith
  have hD_pos : 0 < D := hn_pos.trans hD_gt
  have h1u : 1 + A / D = ((n : ℝ) + 1) / D := by
    have h := div_mul_div_add_eq_one_add_fractDiv hB n
    rw [← add_mul_one_sub_fractDiv hB n] at h; exact h.symm
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_add_sub_bounds (show 0 < 1 + A / D by rw [h1u]; positivity)
  have hsq : (A / D) ^ 2 / (1 + A / D) ≤ (B : ℝ) ^ 2 / ((n : ℝ) ^ 2) := by
    rw [h1u, show (A / D) ^ 2 / (((n : ℝ) + 1) / D) = A ^ 2 / (D * ((n : ℝ) + 1)) by
      field_simp [hD_pos.ne']]
    exact div_le_div₀ (sq_nonneg _) (by nlinarith) (sq_pos_of_pos hn_pos) (by nlinarith)
  have hdiff_nonneg : 0 ≤ A / D - A / (n : ℝ) := by
    rw [show A / D - A / (n : ℝ) = (-A) * (D - (n : ℝ)) / (D * (n : ℝ)) by
      field_simp [hD_pos.ne', hn_pos.ne']; ring]
    have : 0 ≤ -A := by linarith
    have : 0 ≤ D - (n : ℝ) := by linarith
    positivity
  have hdiff_le : A / D - A / (n : ℝ) ≤ (B : ℝ) ^ 2 / ((n : ℝ) ^ 2) := by
    rw [show A / D - A / (n : ℝ) = (-A) * ((B : ℝ) * (1 - fractDiv B n)) / (D * (n : ℝ)) by
      dsimp [D]; field_simp [hD_pos.ne', hn_pos.ne']; ring]
    have hB1 : (B : ℝ) * (1 - fractDiv B n) ≤ B := by nlinarith
    exact div_le_div₀ (sq_nonneg _) (by nlinarith) (sq_pos_of_pos hn_pos) (by nlinarith)
  rw [show digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ)) =
      (Real.log (1 + A / D) - A / D) + (A / D - A / (n : ℝ)) by
    rw [digitSumLogTerm_eq_log_one_add hB n]; dsimp [A, D]; rw [← add_div]; ring, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- First-order $\mathcal{O}(1 / n^2)$ asymptotic of `digitSumLogTerm` ($B \ge 1$). -/
theorem isBigO_digitSumLogTerm_sub {B : ℕ} (hB : 1 ≤ B) :
    (fun n : ℕ ↦ digitSumLogTerm B n -
      ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  refine IsBigO.of_bound ((B : ℝ) ^ 2) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) ^ 2)),
    mul_one_div]
  exact abs_digitSumLogTerm_sub_le hB hn

/-- Unconditional summability of the $\mathcal{O}(1 / n^2)$ logarithmic remainder ($B \ge 1$). -/
theorem summable_digitSumLogTerm_sub {B : ℕ} (hB : 1 ≤ B) :
    Summable (fun n : ℕ ↦ digitSumLogTerm B n -
      ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ))) :=
  summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr one_lt_two)
    (isBigO_digitSumLogTerm_sub hB)

private lemma tendsto_tsum_of_summable_of_le {g : ℕ → ℝ} (hg : Summable g)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] (hP : ∀ k n, P k n → k ≤ n) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if P k n then g n else 0) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (_root_.tendsto_sum_nat_add fun n ↦ |g n|) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hPk_abs : Summable (fun n : ℕ ↦ ‖if P k n then g n else 0‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by split_ifs <;> simp) hg.abs
  have hsupp : Function.support (fun n : ℕ ↦ ‖if P k n then g n else 0‖) ⊆
      Set.range (fun m : ℕ ↦ m + k) := fun n hn ↦ by
    rw [Function.mem_support] at hn; by_cases h1 : P k n
    · exact ⟨n - k, Nat.sub_add_cancel (hP k n h1)⟩
    · simp [h1] at hn
  refine (norm_tsum_le_tsum_norm hPk_abs).trans ?_
  rw [← (add_left_injective k).tsum_eq hsupp]
  exact (hPk_abs.comp_injective (add_left_injective k)).tsum_le_tsum
    (fun m ↦ by split_ifs <;> simp [Real.norm_eq_abs])
    (hg.abs.comp_injective (add_left_injective k))

/-- Fiberwise vanishing of the $\mathcal{O}(1 / n^2)$ logarithmic expansion error ($B \ge 2$). -/
theorem tendsto_tsum_digitSumLogTerm_sub_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if digitSum B n = k then
        digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ)) else 0)
      atTop (𝓝 0) :=
  tendsto_tsum_of_summable_of_le (summable_digitSumLogTerm_sub (B := B) (by omega))
    (fun k n ↦ digitSum B n = k) fun _ n hn ↦ hn ▸ digitSum_le_self hB n

/-- Vanishing of the denominator-shift error $\frac{j}{B m + j} - \frac{j}{B m}$ over $s_B(m) = k$
as $k \to \infty$ ($B \ge 2$). -/
theorem tendsto_tsum_div_mul_add_sub_div_mul_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    Tendsto (fun k : ℕ ↦ ∑' m : ℕ, if 1 ≤ m ∧ digitSum B m = k then
        ((j : ℝ) / ((B * m + j : ℕ) : ℝ) - (j : ℝ) / ((B * m : ℕ) : ℝ)) else 0) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun m ↦
    if 1 ≤ m then (j : ℝ) / ((B * m + j : ℕ) : ℝ) - (j : ℝ) / ((B * m : ℕ) : ℝ) else 0
  have hg_bigO : g =O[atTop] (fun m : ℕ ↦ 1 / ((m : ℝ) ^ 2)) := by
    refine IsBigO.of_bound ((j : ℝ) ^ 2) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hB_pos : (0 : ℝ) < B := by positivity
    have hbm_pos : (0 : ℝ) < ((B * m : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
    have hbmj_pos : (0 : ℝ) < ((B * m + j : ℕ) : ℝ) := by positivity
    have hg_eq : g m = -((j : ℝ) ^ 2 / (((B * m + j : ℕ) : ℝ) * ((B * m : ℕ) : ℝ))) := by
      dsimp [g]; simp only [hm, ↓reduceIte]; push_cast
      field_simp [hbmj_pos.ne', hbm_pos.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ((m : ℝ) ^ 2)),
      hg_eq, abs_neg, abs_of_nonneg (by positivity), mul_one_div]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos) ?_
    have h1 : (m : ℝ) ≤ ((B * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m (by omega)
    have h2 : (m : ℝ) ≤ ((B * m + j : ℕ) : ℝ) := h1.trans (by exact_mod_cast Nat.le_add_right _ j)
    nlinarith
  have hg_sum := summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr one_lt_two) hg_bigO
  refine (tendsto_tsum_of_summable_of_le hg_sum (fun k m ↦ 1 ≤ m ∧ digitSum B m = k)
    fun _ m hm ↦ hm.2 ▸ digitSum_le_self hB m).congr fun k ↦ tsum_congr fun m ↦ ?_
  dsimp [g]; split_ifs with h1 h2
  · rfl
  · exact absurd h1.1 h2
  · rfl

private lemma summable_fractDiv_div_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    Summable (fun n : ℕ ↦
      if 1 ≤ n ∧ digitSum B n = k then (B : ℝ) * fractDiv B n / (n : ℝ) else 0) := by
  have h1B : 1 ≤ B := by omega
  refine Summable.of_nonneg_of_le (fun n ↦ by
      split_ifs
      · have := fractDiv_nonneg h1B n; positivity
      · exact le_rfl)
    (fun n ↦ ?_) ((summable_inv_of_digitSum_eq hB k).mul_left (B : ℝ))
  split_ifs with h
  · have hfr := fractDiv_lt_one h1B n; have hn1 := h.1
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · simp

private lemma tsum_fractDiv_div_eq_sum_range_add {B : ℕ} (hB : 2 ≤ B) {k : ℕ} (hk : B ≤ k) :
    (∑' n : ℕ, if 1 ≤ n ∧ digitSum B n = k then (B : ℝ) * fractDiv B n / (n : ℝ) else 0) =
      (∑ j ∈ range B, ((j : ℝ) / (B : ℝ)) * digitSumHarmonicSum B (k - j)) +
        ∑ j ∈ range B, ∑' m : ℕ, if 1 ≤ m ∧ digitSum B m = k - j then
          ((j : ℝ) / ((B * m + j : ℕ) : ℝ) - (j : ℝ) / ((B * m : ℕ) : ℝ)) else 0 := by
  have h1B : 1 ≤ B := by omega
  rw [tsum_eq_sum_range_tsum_mul_add h1B (summable_fractDiv_div_of_digitSum_eq hB k),
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < B := mem_range.mp hj
  have hsum1 : Summable (fun m : ℕ ↦
      if 1 ≤ m ∧ digitSum B m = k - j then (j : ℝ) / ((B * m + j : ℕ) : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun m ↦ by
      split_ifs with hm
      · rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (Nat.cast_pos.mpr hm.1) ?_) (by positivity)
        exact_mod_cast (Nat.le_mul_of_pos_left m (by omega)).trans (Nat.le_add_right _ _)
      · simp) ((summable_inv_of_digitSum_eq hB (k - j)).mul_left (j : ℝ))
  have hsum_bm : Summable (fun m : ℕ ↦
      if 1 ≤ m ∧ digitSum B m = k - j then ((j : ℝ) / (B : ℝ)) * (m : ℝ)⁻¹ else 0) :=
    ((summable_inv_of_digitSum_eq hB (k - j)).mul_left ((j : ℝ) / (B : ℝ))).congr fun m ↦ by
      split_ifs <;> ring
  have hbm_eq : ((j : ℝ) / (B : ℝ)) * digitSumHarmonicSum B (k - j) =
      ∑' m : ℕ, if 1 ≤ m ∧ digitSum B m = k - j then ((j : ℝ) / (B : ℝ)) * (m : ℝ)⁻¹ else 0 := by
    rw [digitSumHarmonicSum_def, ← tsum_mul_left]; exact tsum_congr fun m ↦ by split_ifs <;> ring
  rw [hbm_eq, ← hsum_bm.tsum_add ((hsum1.sub hsum_bm).congr fun m ↦ by
    split_ifs <;> push_cast <;> ring)]
  refine tsum_congr fun m ↦ ?_
  have hmod : (B * m + j) % B = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
  rw [mul_fractDiv h1B (B * m + j), hmod, digitSum_mul_add hB m j hj_lt]
  rcases eq_zero_or_pos j with rfl | hj_pos
  · simp
  · have hbm1 : 1 ≤ B * m + j := by omega
    have hkj1 : 1 ≤ k - j := by omega
    by_cases hm : digitSum B m = k - j
    · have hm1 : 1 ≤ m := digitSum_pos_iff.mp (hkj1.trans_eq hm.symm)
      have hkj : k - j + j = k := by omega
      simp only [hbm1, hm, hm1, hkj, and_self, ↓reduceIte, Nat.cast_mul]; ring
    · have hsum : digitSum B m + j ≠ k := by omega
      simp [hbm1, hsum, hm]

/-- Asymptotic linear relation for `digitSumHarmonicSum B` as $k \to \infty$ ($B \ge 2$):
$\lim_{k \to \infty} \left((1 - B) u(k) + \sum_{j = 0}^{B - 1} \frac{j}{B} u(k - j)\right)
= -\log B$. -/
theorem tendsto_one_sub_mul_digitSumHarmonicSum_add_sum {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun k : ℕ ↦ (1 - (B : ℝ)) * digitSumHarmonicSum B k +
      ∑ j ∈ range B, ((j : ℝ) / (B : ℝ)) * digitSumHarmonicSum B (k - j))
      atTop (𝓝 (-Real.log B)) := by
  have h1B : 1 ≤ B := by omega
  have h0 : Tendsto (fun k : ℕ ↦ ∑ j ∈ range B, ∑' m : ℕ, if 1 ≤ m ∧ digitSum B m = k - j then
        ((j : ℝ) / ((B * m + j : ℕ) : ℝ) - (j : ℝ) / ((B * m : ℕ) : ℝ)) else 0)
      atTop (𝓝 (∑ _j ∈ range B, (0 : ℝ))) :=
    tendsto_finsetSum (range B) fun j _ ↦ by
      rw [← tendsto_add_atTop_iff_nat j]
      simpa using tendsto_tsum_div_mul_add_sub_div_mul_of_digitSum_eq hB j
  simp only [sum_const_zero] at h0
  have hlim : Tendsto (fun k : ℕ ↦ (-Real.log B) -
      (∑' n : ℕ, if digitSum B n = k then
        digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ)) else 0) -
      ∑ j ∈ range B, ∑' m : ℕ, if 1 ≤ m ∧ digitSum B m = k - j then
        ((j : ℝ) / ((B * m + j : ℕ) : ℝ) - (j : ℝ) / ((B * m : ℕ) : ℝ)) else 0)
      atTop (𝓝 (-Real.log B)) := by
    simpa using ((tendsto_const_nhds (x := -Real.log B)).sub
      (tendsto_tsum_digitSumLogTerm_sub_of_digitSum_eq hB)).sub h0
  refine hlim.congr' ((eventually_ge_atTop B).mono fun k hk ↦ ?_)
  dsimp; have hk1 : 1 ≤ k := by omega
  have herr_sum : Summable (fun n : ℕ ↦ if digitSum B n = k then
      digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ)) else 0) :=
    Summable.of_norm_bounded (summable_digitSumLogTerm_sub h1B).abs fun n ↦ by
      split_ifs <;> simp [Real.norm_eq_abs]
  have hmain : (∑' n : ℕ, if digitSum B n = k then digitSumLogTerm B n else 0) -
      (∑' n : ℕ, if digitSum B n = k then
        digitSumLogTerm B n - ((1 - (B : ℝ)) / (n : ℝ) + (B : ℝ) * fractDiv B n / (n : ℝ)) else 0) =
      (1 - (B : ℝ)) * digitSumHarmonicSum B k +
        ∑' n : ℕ, if 1 ≤ n ∧ digitSum B n = k then (B : ℝ) * fractDiv B n / (n : ℝ) else 0 := by
    rw [← (summable_digitSumLogTerm_of_digitSum_eq hB k).tsum_sub herr_sum,
      digitSumHarmonicSum_def, ← tsum_mul_left,
      ← ((summable_inv_of_digitSum_eq hB k).mul_left (1 - (B : ℝ))).tsum_add
        (summable_fractDiv_div_of_digitSum_eq hB k)]
    refine tsum_congr fun n ↦ ?_
    by_cases h : digitSum B n = k
    · have hn1 : 1 ≤ n := digitSum_pos_iff.mp (hk1.trans_eq h.symm)
      simp only [h, hn1, and_self, ↓reduceIte, div_eq_mul_inv]; ring
    · simp [h]
  linarith [tsum_digitSumLogTerm_eq_neg_log hB k, hmain, tsum_fractDiv_div_eq_sum_range_add hB hk]

end FractionalPartAsymptotic

section MainLimit

open Finset Filter
open scoped Topology

private lemma tendsto_zero_of_sub_sum_Icc_tendsto_zero {d : ℕ} {c : ℕ → ℝ}
    (hc_nonneg : ∀ j ∈ Icc 1 d, 0 ≤ c j) (hc_sum : ∑ j ∈ Icc 1 d, c j < 1) {v : ℕ → ℝ}
    (hv : Tendsto (fun k : ℕ ↦ v k - ∑ j ∈ Icc 1 d, c j * v (k - j)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  let θ : ℝ := ∑ j ∈ Icc 1 d, c j
  have hθ_nonneg : 0 ≤ θ := sum_nonneg hc_nonneg
  have h1θ : 0 < 1 - θ := sub_pos.mpr hc_sum
  let w : ℕ → ℝ := fun k ↦ v k - ∑ j ∈ Icc 1 d, c j * v (k - j)
  have hv_step : ∀ k (K : ℝ), (∀ j ∈ Icc 1 d, |v (k - j)| ≤ K) → |v k| ≤ |w k| + θ * K := by
    intro k K hK
    have heq : v k = w k + ∑ j ∈ Icc 1 d, c j * v (k - j) := by dsimp [w]; ring
    have hsum_le : |∑ j ∈ Icc 1 d, c j * v (k - j)| ≤ θ * K := by
      rw [show θ * K = ∑ j ∈ Icc 1 d, c j * K from sum_mul _ _ _]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hc_nonneg j hj)]
      exact mul_le_mul_of_nonneg_left (hK j hj) (hc_nonneg j hj)
    linarith [heq ▸ abs_add_le (w k) (∑ j ∈ Icc 1 d, c j * v (k - j))]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| show ∀ᶠ k in atTop, |w k| < 1 - θ by
    simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually
      (gt_mem_nhds h1θ)
  let M : ℝ := 1 + ∑ n ∈ range (N₀ + 1), |v n|
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ n ∈ range (N₀ + 1), |v n| := sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]; linarith
  have hv_bdd : ∀ k : ℕ, |v k| ≤ M := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k N₀ with hk | hk
      · have hle := single_le_sum (f := fun n ↦ |v n|) (fun _ _ ↦ abs_nonneg _)
          (mem_range.mpr (by omega : k < N₀ + 1))
        dsimp [M]; linarith
      · have hw_le : |w k| ≤ 1 - θ := (hN₀ k (by omega)).le
        have hstep := hv_step k M fun j hj ↦ ih (k - j) (by have := (mem_Icc.mp hj).1; omega)
        nlinarith
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := (1 - θ) * ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| show ∀ᶠ k in atTop, |w k| < δ by
    simpa [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.mp hv).eventually
      (gt_mem_nhds hδ)
  have hiter : ∀ r k : ℕ, N₁ + r * d ≤ k → |v k| ≤ θ ^ r * M + δ / (1 - θ) := fun r ↦ by
    induction r with
    | zero =>
      intro k _; simp only [pow_zero, one_mul]
      have : 0 ≤ δ / (1 - θ) := by positivity
      linarith [hv_bdd k]
    | succ r ih =>
      intro k hk; rw [Nat.succ_mul] at hk
      have hw_le : |w k| ≤ δ := (hN₁ k (by omega)).le
      have hstep := hv_step k (θ ^ r * M + δ / (1 - θ)) fun j hj ↦
        ih (k - j) (by have := (mem_Icc.mp hj).2; omega)
      have halg : δ + θ * (θ ^ r * M + δ / (1 - θ)) = θ ^ (r + 1) * M + δ / (1 - θ) := by
        field_simp [h1θ.ne']; ring
      linarith
  have hpow : Tendsto (fun r : ℕ ↦ θ ^ r * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hc_sum).mul_const M
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith)))
  have hr_lt : θ ^ r * M < ε / 3 := hr r le_rfl
  have hδ_val : δ / (1 - θ) = ε / 3 := by dsimp [δ]; field_simp [h1θ.ne']
  refine eventually_atTop.mpr ⟨N₁ + r * d, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]; linarith [hiter r k hk]

private lemma two_mul_sum_Icc_natCast (m : ℕ) :
    2 * (∑ j ∈ Icc 1 m, (j : ℝ)) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

/-- For every integer $B \ge 2$, the base-$B$ digit-sum harmonic sum converges to
$\frac{2 \log B}{B - 1}$ as $k \to \infty$:
$\lim_{k \to \infty} \sum_{n \ge 1,\, s_B(n) = k} \frac{1}{n} = \frac{2 \log B}{B - 1}$. -/
theorem tendsto_digitSumHarmonicSum {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (digitSumHarmonicSum B) atTop (𝓝 (2 * Real.log B / ((B : ℝ) - 1))) := by
  let ℓ : ℝ := 2 * Real.log B / ((B : ℝ) - 1)
  let c : ℕ → ℝ := fun j ↦ (j : ℝ) / ((B : ℝ) * ((B : ℝ) - 1))
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < B by omega))
  have hB1_ne : (B : ℝ) - 1 ≠ 0 := hB1_pos.ne'
  have hrange : range B = insert 0 (Icc 1 (B - 1)) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  have hc_sum_eq : ∑ j ∈ Icc 1 (B - 1), c j = 1 / 2 := by
    have hdiv : ∑ j ∈ Icc 1 (B - 1), c j =
        (∑ j ∈ Icc 1 (B - 1), (j : ℝ)) * ((B : ℝ) * ((B : ℝ) - 1))⁻¹ := by
      dsimp [c]; simp_rw [div_eq_mul_inv, ← sum_mul]
    have hsum := two_mul_sum_Icc_natCast (B - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_one, show B - 1 + 1 = B by omega] at hsum
    rw [hdiv]; field_simp [hB0, hB1_ne]; linarith
  have hscaled : Tendsto (fun k : ℕ ↦ (-1 / ((B : ℝ) - 1)) *
      ((1 - (B : ℝ)) * digitSumHarmonicSum B k +
        ∑ j ∈ range B, ((j : ℝ) / (B : ℝ)) * digitSumHarmonicSum B (k - j)) -
      Real.log B / ((B : ℝ) - 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_sub_mul_digitSumHarmonicSum_add_sum hB).const_mul (-1 / ((B : ℝ) - 1))
    rw [show (-1 / ((B : ℝ) - 1)) * (-Real.log B) = Real.log B / ((B : ℝ) - 1) by ring] at h
    simpa [sub_self] using h.sub (tendsto_const_nhds (x := Real.log B / ((B : ℝ) - 1)))
  have hv_lim : Tendsto (fun k : ℕ ↦ (digitSumHarmonicSum B k - ℓ) -
      ∑ j ∈ Icc 1 (B - 1), c j * (digitSumHarmonicSum B (k - j) - ℓ)) atTop (𝓝 0) :=
    hscaled.congr fun k ↦ by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hc_sum_eq]
      dsimp [c, ℓ]; rw [hrange, sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_div, zero_mul, zero_add]
      have hsum_eq : (∑ x ∈ Icc 1 (B - 1),
          -1 / ((B : ℝ) - 1) * ((x : ℝ) / (B : ℝ) * digitSumHarmonicSum B (k - x))) =
          -(∑ x ∈ Icc 1 (B - 1),
            (x : ℝ) / ((B : ℝ) * ((B : ℝ) - 1)) * digitSumHarmonicSum B (k - x)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by field_simp [hB0, hB1_ne]
      rw [mul_add, mul_sum, hsum_eq]; field_simp [hB1_ne]; ring
  have hv0 := tendsto_zero_of_sub_sum_Icc_tendsto_zero
    (fun j _ ↦ by dsimp [c]; positivity) (by linarith [hc_sum_eq]) hv_lim
  simpa using hv0.add (tendsto_const_nhds (x := ℓ))

/-- Unfolded `tsum` form of the base-$B$ digit-sum reciprocal limit ($B \ge 2$). -/
theorem tendsto_tsum_inv_of_digitSum_eq {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ digitSum B n = k then (n : ℝ)⁻¹ else 0)
      atTop (𝓝 (2 * Real.log B / ((B : ℝ) - 1))) := by
  simpa only [← digitSumHarmonicSum_def] using tendsto_digitSumHarmonicSum hB

/-- Specialization of `tendsto_digitSumHarmonicSum` to base $B = 2$:
$\lim_{k \to \infty} \sum_{n \ge 1,\, s_2(n) = k} \frac{1}{n} = 2 \log 2$. -/
theorem tendsto_digitSumHarmonicSum_two :
    Tendsto (digitSumHarmonicSum 2) atTop (𝓝 (2 * Real.log 2)) := by
  have h := tendsto_digitSumHarmonicSum (B := 2) (by decide)
  have hval : 2 * Real.log (2 : ℕ) / ((2 : ℕ) - 1 : ℝ) = 2 * Real.log 2 := by norm_num
  rwa [hval] at h

end MainLimit

end Papers.arxiv_2403_05678
