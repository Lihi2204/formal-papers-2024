module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.UpperSeqCount

/-!
# Sequence Overlap Extension Bounds

Formalizes the sequence-overlap extension bounds in Section 5 and Appendix B of Kang, Missethan,
and Schmid (*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

- `D_seq`, `seqSpanConst_le_D_seq`, `three_mul_D_seq_le`, and `Psi` (`eq:def:auxfunc`,
  `eq:ratio_constinlemma`)
- `lem_bound_auxfunc_literal_false`, `lem_bound_auxfunc_a`, `Psi_antitone`, and
  `lem_bound_auxfunc_b` (`\label{lem:bound:auxfunc}`, Appendix B)

## Formalization Notes
- `lem_bound_auxfunc_literal_false` records the Case-1 counterexample `n = 6, k = 2, (m, i, s) =
  (1, 3, 1)` where unrestricted `m ↦ Psi n k m i s` increases from `m = 1` to `m = 2`; the
  repaired `lem_bound_auxfunc_a` assumes `i ≤ m + 1` (i.e., `m ≥ i - 1`), matching part (b).
-/

public section

namespace Papers.arxiv_2406_13341

open Finset Function
open scoped BigOperators

section DSeqAndPsi

/-- Auxiliary non-decreasing sequence `D_j` (`D_seq n k j`) dominating `seqSpanConst n k j` with
growth ratio `D_{j+1} ≥ 3 * D_j`. -/
noncomputable def D_seq (n k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => (seqSpanConst n k 1 : ℝ)
  | j + 2 => max (if j + 2 ≤ lCrit n then (seqSpanConst n k (j + 2) : ℝ) else 0)
      (3 * D_seq n k (j + 1))

@[simp]
theorem D_seq_zero (n k : ℕ) : D_seq n k 0 = 1 := by rw [D_seq]

theorem D_seq_one (n k : ℕ) : D_seq n k 1 = (seqSpanConst n k 1 : ℝ) := by rw [D_seq]

theorem D_seq_add_two (n k j : ℕ) :
    D_seq n k (j + 2) =
      max (if j + 2 ≤ lCrit n then (seqSpanConst n k (j + 2) : ℝ) else 0)
        (3 * D_seq n k (j + 1)) := by
  rw [D_seq]

theorem D_seq_nonneg (n k j : ℕ) : 0 ≤ D_seq n k j := by
  match j with
  | 0 => rw [D_seq_zero]; norm_num
  | 1 => rw [D_seq_one]; positivity
  | r + 2 =>
    rw [D_seq_add_two]
    refine le_trans ?_ (le_max_left _ _)
    split_ifs <;> positivity

theorem D_seq_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (j : ℕ) : 0 < D_seq n k j := by
  match j with
  | 0 => rw [D_seq_zero]; norm_num
  | 1 =>
    rw [D_seq_one]
    exact_mod_cast seqSpanConst_pos hk (show 1 ≤ lCrit n by rw [lCrit_def]; omega)
  | r + 2 =>
    rw [D_seq_add_two]
    have hprev := D_seq_pos hn hk (r + 1)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Part (a) of `\label{lem:bound:seqoverlap:extensions}`: `C_j ≤ D_j` for `1 ≤ j ≤ ℓ*`. -/
theorem seqSpanConst_le_D_seq {n k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ lCrit n) :
    (seqSpanConst n k j : ℝ) ≤ D_seq n k j := by
  match j with
  | 0 => omega
  | 1 => rw [D_seq_one]
  | r + 2 =>
    rw [D_seq_add_two, ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h)]
    exact le_max_left _ _

/-- Growth ratio `3 * D_j ≤ D_{j+1}` for all `1 ≤ j` (`eq:ratio_constinlemma`). -/
theorem three_mul_D_seq_le (n k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    3 * D_seq n k j ≤ D_seq n k (j + 1) := by
  cases j with
  | zero => omega
  | succ r => rw [D_seq_add_two]; exact le_max_right _ _

theorem D_seq_mono (n k : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    D_seq n k a ≤ D_seq n k b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : D_seq n k (a + t) ≤ 3 * D_seq n k (a + t) := by
      linarith [D_seq_nonneg n k (a + t)]
    exact ih.trans (h2.trans (three_mul_D_seq_le n k (by omega)))

theorem three_pow_mul_D_seq_le (n k : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (3 : ℝ) ^ (b - a) * D_seq n k a ≤ D_seq n k b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show a + t - a = t by omega]
  clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := three_mul_D_seq_le n k (show 1 ≤ a + t by omega)
    rw [← add_assoc]
    calc (3 : ℝ) ^ (t + 1) * D_seq n k a = 3 * ((3 : ℝ) ^ t * D_seq n k a) := by ring
      _ ≤ 3 * D_seq n k (a + t) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ D_seq n k (a + t + 1) := hstep

/-- Auxiliary function `\Psi(m, i, s)` bounding restricted overlap extensions
(`eq:def:auxfunc`). -/
noncomputable def Psi (n k m i s : ℕ) : ℝ :=
  if s = 0 then 1
  else if 2 * (m + 1 - i) < s then
    (∏ j ∈ Finset.Icc (m + 1) (2 * m + 1 - i),
      (((2 * m + 2 - i - j : ℕ) : ℝ) / D_seq n k j) ^ 2) *
      (∏ j ∈ Finset.Icc (2 * m + 2 - i) (s + i - 1), (D_seq n k j)⁻¹)
  else
    (∏ j ∈ Finset.Icc (m + 1) (m + s / 2),
      (((2 * m + 2 - i - j : ℕ) : ℝ) / D_seq n k j) ^ 2) *
      (if Even s then 1
        else ((2 * (m + 1 - s / 2 - i) + 1 : ℕ) : ℝ) / D_seq n k (m + s / 2 + 1))

theorem Psi_def (n k m i s : ℕ) :
    Psi n k m i s =
      if s = 0 then 1
      else if 2 * (m + 1 - i) < s then
        (∏ j ∈ Finset.Icc (m + 1) (2 * m + 1 - i),
          (((2 * m + 2 - i - j : ℕ) : ℝ) / D_seq n k j) ^ 2) *
          (∏ j ∈ Finset.Icc (2 * m + 2 - i) (s + i - 1), (D_seq n k j)⁻¹)
      else
        (∏ j ∈ Finset.Icc (m + 1) (m + s / 2),
          (((2 * m + 2 - i - j : ℕ) : ℝ) / D_seq n k j) ^ 2) *
          (if Even s then 1
            else ((2 * (m + 1 - s / 2 - i) + 1 : ℕ) : ℝ) / D_seq n k (m + s / 2 + 1)) := by
  unfold Psi; rfl

@[simp]
theorem Psi_zero (n k m i : ℕ) : Psi n k m i 0 = 1 := by rw [Psi_def]; simp

theorem Psi_nonneg (n k m i s : ℕ) : 0 ≤ Psi n k m i s := by
  rw [Psi_def]
  split_ifs
  · norm_num
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j))
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (D_seq_nonneg n k _))

theorem Psi_pos {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hi : i ≤ m + 1) :
    0 < Psi n k m i s := by
  rw [Psi_def]
  split_ifs
  · norm_num
  · refine mul_pos (Finset.prod_pos fun j hj ↦ ?_)
      (Finset.prod_pos fun j _ ↦ inv_pos.mpr (D_seq_pos hn hk j))
    rw [Finset.mem_Icc] at hj
    exact sq_pos_of_pos (div_pos (by exact_mod_cast (show 0 < 2 * m + 2 - i - j by omega))
      (D_seq_pos hn hk j))
  · refine mul_pos (Finset.prod_pos fun j hj ↦ ?_) (by norm_num)
    rw [Finset.mem_Icc] at hj
    exact sq_pos_of_pos (div_pos (by exact_mod_cast (show 0 < 2 * m + 2 - i - j by omega))
      (D_seq_pos hn hk j))
  · refine mul_pos (Finset.prod_pos fun j hj ↦ ?_) (div_pos (by positivity) (D_seq_pos hn hk _))
    rw [Finset.mem_Icc] at hj
    exact sq_pos_of_pos (div_pos (by exact_mod_cast (show 0 < 2 * m + 2 - i - j by omega))
      (D_seq_pos hn hk j))

end DSeqAndPsi

section AuxFuncLemmas

private theorem prod_Icc_split {M : Type*} [CommMonoid M] {a b c : ℕ} (hab : a ≤ b + 1)
    (hbc : b ≤ c) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc a c, f j =
      (∏ j ∈ Finset.Icc a b, f j) * (∏ j ∈ Finset.Icc (b + 1) c, f j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbc; clear hbc
  induction t with
  | zero => rw [add_zero, Finset.Icc_eq_empty (by omega : ¬ b + 1 ≤ b), Finset.prod_empty, mul_one]
  | succ t ih =>
    rw [← add_assoc, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ih, mul_assoc]

private theorem sum_Icc_split {M : Type*} [AddCommMonoid M] {a b c : ℕ} (hab : a ≤ b + 1)
    (hbc : b ≤ c) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc a c, f j =
      (∑ j ∈ Finset.Icc a b, f j) + (∑ j ∈ Finset.Icc (b + 1) c, f j) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbc; clear hbc
  induction t with
  | zero => rw [add_zero, Finset.Icc_eq_empty (by omega : ¬ b + 1 ≤ b), Finset.sum_empty, add_zero]
  | succ t ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, add_assoc]

private theorem prod_Icc_succ_bot {M : Type*} [CommMonoid M] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → M) : ∏ j ∈ Finset.Icc a b, f j = f a * ∏ j ∈ Finset.Icc (a + 1) b, f j := by
  rw [prod_Icc_split (Nat.le_succ a) h, Finset.Icc_self, Finset.prod_singleton]

private theorem sum_Icc_succ_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → M) : ∑ j ∈ Finset.Icc a b, f j = f a + ∑ j ∈ Finset.Icc (a + 1) b, f j := by
  rw [sum_Icc_split (Nat.le_succ a) h, Finset.Icc_self, Finset.sum_singleton]

private theorem sq_succ_le_three_pow (d : ℕ) : ((d + 1 : ℝ) ^ 2) ≤ (3 : ℝ) ^ (2 * d) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : (3 : ℝ) ^ (2 * (d + 1)) = 9 * (3 : ℝ) ^ (2 * d) := by
      rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]; ring
    have hsq : ((d + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * ((d + 1 : ℝ) ^ 2) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc (((d + 1 : ℕ) : ℝ) + 1) ^ 2 = ((d + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 9 * ((d + 1 : ℝ) ^ 2) := hsq
      _ ≤ 9 * (3 : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 : ℝ) ^ (2 * (d + 1)) := hpow.symm

private theorem sq_succ_le_three_pow_succ (d : ℕ) :
    ((d + 1 : ℝ) ^ 2) ≤ (3 : ℝ) ^ (2 * d + 1) := by
  have h1 := sq_succ_le_three_pow d
  rw [pow_add, pow_one]
  linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (2 * d) by positivity]

private theorem succ_le_three_pow (d : ℕ) : (d + 1 : ℝ) ≤ (3 : ℝ) ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih => rw [pow_succ']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem three_succ_le_three_pow {r : ℕ} (hr : 2 ≤ r) :
    3 * (r + 1 : ℝ) ≤ (3 : ℝ) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih => rw [pow_succ']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]

private theorem prod_num_shift_sub (a d r : ℕ) (hrd : r ≤ d) :
    ∏ j ∈ Finset.Icc (a + 1) (a + r), ((a + d + 1 - j : ℕ) : ℝ) ^ 2 =
      ∏ t ∈ Finset.Icc (d + 1 - r) d, (t : ℝ) ^ 2 := by
  refine Finset.prod_bij (fun j _ ↦ a + d + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact ⟨a + d + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private theorem prod_div_sq_eq {a b : ℕ} (f g : ℕ → ℝ) :
    ∏ j ∈ Finset.Icc a b, (f j / g j) ^ 2 =
      (∏ j ∈ Finset.Icc a b, f j ^ 2) * (∏ j ∈ Finset.Icc a b, (g j)⁻¹ ^ 2) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, mul_pow]

private theorem prod_inv_D_split {n k a b c : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hab : a ≤ b + 1)
    (hbc : b ≤ c) :
    (∏ j ∈ Finset.Icc a b, (D_seq n k j)⁻¹ ^ 2) *
      (∏ j ∈ Finset.Icc (b + 1) c, (D_seq n k j)⁻¹) =
      (∏ j ∈ Finset.Icc a c, (D_seq n k j)⁻¹ ^ 2) *
        (∏ j ∈ Finset.Icc (b + 1) c, D_seq n k j) := by
  have hmul : (∏ j ∈ Finset.Icc (b + 1) c, (D_seq n k j)⁻¹ ^ 2) *
      (∏ j ∈ Finset.Icc (b + 1) c, D_seq n k j) =
      ∏ j ∈ Finset.Icc (b + 1) c, (D_seq n k j)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [(D_seq_pos hn hk j).ne']
  rw [prod_Icc_split hab hbc, mul_assoc, hmul]

private theorem prod_D_inv_sq_split_pair (n k m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (∏ j ∈ Finset.Icc (m + 1) (m + d), (D_seq n k j)⁻¹ ^ 2) =
      (D_seq n k (m + 1))⁻¹ ^ 2 * ∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2 ∧
    (∏ j ∈ Finset.Icc (m + 2) (m + 1 + d), (D_seq n k j)⁻¹ ^ 2) =
      (∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2) *
        (D_seq n k (m + 1 + d))⁻¹ ^ 2 := by
  constructor
  · rw [prod_Icc_succ_bot (by omega), show m + 1 + 1 = m + 2 by omega]
  · rw [show m + 1 + d = (m + d) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]

private theorem psi_branch1_eq {n k m i s : ℕ} (hs : s ≠ 0) (hi : i ≤ m + 1)
    (hlt : 2 * (m + 1 - i) < s) :
    Psi n k m i s =
      (∏ t ∈ Finset.Icc 1 (m + 1 - i), (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1) (m + (m + 1 - i)), (D_seq n k j)⁻¹ ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1 + (m + 1 - i)) (s + i - 1), (D_seq n k j)⁻¹) := by
  rw [Psi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
    ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
    show 2 * m + 1 - i = m + (m + 1 - i) by omega, prod_div_sq_eq]
  have hnum : ∏ j ∈ Finset.Icc (m + 1) (m + (m + 1 - i)), ((2 * m + 2 - i - j : ℕ) : ℝ) ^ 2 =
      ∏ t ∈ Finset.Icc 1 (m + 1 - i), (t : ℝ) ^ 2 := by
    have hsh := prod_num_shift_sub m (m + 1 - i) (m + 1 - i) (le_refl _)
    rw [show m + 1 - i + 1 - (m + 1 - i) = 1 by omega] at hsh
    exact (Finset.prod_congr rfl fun j _ ↦ by
      rw [show 2 * m + 2 - i - j = m + (m + 1 - i) + 1 - j by omega]).trans hsh
  rw [hnum, show 2 * m + 2 - i = m + 1 + (m + 1 - i) by omega]

private theorem psi_branch2_eq {n k m i s : ℕ} (hs : s ≠ 0) (hi : i ≤ m + 1)
    (hle : s ≤ 2 * (m + 1 - i)) :
    Psi n k m i s =
      (∏ t ∈ Finset.Icc (m + 1 - i + 1 - s / 2) (m + 1 - i), (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1) (m + s / 2), (D_seq n k j)⁻¹ ^ 2) *
        (if Even s then 1
          else ((2 * (m + 1 - s / 2 - i) + 1 : ℕ) : ℝ) / D_seq n k (m + s / 2 + 1)) := by
  rw [Psi_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), prod_div_sq_eq]
  have hnum : ∏ j ∈ Finset.Icc (m + 1) (m + s / 2), ((2 * m + 2 - i - j : ℕ) : ℝ) ^ 2 =
      ∏ t ∈ Finset.Icc (m + 1 - i + 1 - s / 2) (m + 1 - i), (t : ℝ) ^ 2 := by
    have hsh := prod_num_shift_sub m (m + 1 - i) (s / 2) (by omega)
    exact (Finset.prod_congr rfl fun j _ ↦ by
      rw [show 2 * m + 2 - i - j = m + (m + 1 - i) + 1 - j by omega]).trans hsh
  rw [hnum]

/-- **Case-1 counterexample to unrestricted `\label{lem:bound:auxfunc}` (a)**: for `n = 6`, `k = 2`,
`i = 3`, `s = 1`, `Psi 6 2 1 3 1 < Psi 6 2 2 3 1`. -/
theorem lem_bound_auxfunc_literal_false : Psi 6 2 1 3 1 < Psi 6 2 2 3 1 := by
  have hc1 : seqSpanConst 6 2 1 = 15 := by rw [seqSpanConst_def]; decide
  have hc2 : seqSpanConst 6 2 2 = 24 := by rw [seqSpanConst_def]; decide
  have hc3 : seqSpanConst 6 2 3 = 16 := by rw [seqSpanConst_def]; decide
  have hl : lCrit 6 = 3 := by rw [lCrit_def]
  have hd1 : D_seq 6 2 1 = 15 := by rw [D_seq_one, hc1]; norm_num
  have hd2 : D_seq 6 2 2 = 45 := by
    rw [D_seq_add_two, hl, ite_eq_left_iff.mpr (by omega), hc2, hd1]; norm_num
  have hd3 : D_seq 6 2 3 = 135 := by
    rw [D_seq_add_two, hl, ite_eq_left_iff.mpr (by omega), hc3, hd2]; norm_num
  have hp1 : Psi 6 2 1 3 1 = (15 * 45 * 135 : ℝ)⁻¹ := by
    rw [Psi_def]; simp [Finset.prod_Icc_succ_top, hd1, hd2, hd3]
  have hp2 : Psi 6 2 2 3 1 = (135 : ℝ)⁻¹ := by rw [Psi_def]; simp [hd3]
  rw [hp1, hp2]; norm_num

private theorem D_prod_3pow_bound {n k m d : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (3 : ℝ) ^ (2 * d + 1) * D_seq n k (m + 1) ^ 2 ≤
      D_seq n k (m + 1 + d) * D_seq n k (m + 2 + d) := by
  have ha := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
    (show m + 1 ≤ m + 1 + d by omega)
  have hb := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
    (show m + 1 ≤ m + 2 + d by omega)
  rw [show m + 1 + d - (m + 1) = d by omega] at ha
  rw [show m + 2 + d - (m + 1) = d + 1 by omega] at hb
  have hpow : (3 : ℝ) ^ (2 * d + 1) * D_seq n k (m + 1) ^ 2 =
      ((3 : ℝ) ^ d * D_seq n k (m + 1)) * ((3 : ℝ) ^ (d + 1) * D_seq n k (m + 1)) := by
    rw [show 2 * d + 1 = d + (d + 1) by omega, pow_add]; ring
  rw [hpow]
  exact mul_le_mul ha hb (mul_nonneg (by positivity) (D_seq_nonneg n k _))
    (D_seq_pos hn hk _).le

private theorem auxfunc_a_case12 {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hlt : 2 * (m + 1 - i) + 2 ≤ s) :
    Psi n k (m + 1) i s ≤ Psi n k m i s := by
  let d := m + 1 - i
  have hs0 : s ≠ 0 := by omega
  have hD1 := D_seq_pos hn hk (m + 1)
  have hRHS : Psi n k m i s =
      (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 2) (m + 2 + d), (D_seq n k j)⁻¹ ^ 2) *
        ((D_seq n k (m + 1))⁻¹ ^ 2 * (D_seq n k (m + 1 + d) * D_seq n k (m + 2 + d))) *
        (∏ j ∈ Finset.Icc (m + 3 + d) (s + i - 1), (D_seq n k j)⁻¹) := by
    rw [psi_branch1_eq hs0 hm (by omega)]
    change (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1) (m + d), (D_seq n k j)⁻¹ ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1 + d) (s + i - 1), (D_seq n k j)⁻¹) = _
    rw [prod_Icc_split (show m + 1 + d ≤ m + 2 + d + 1 by omega) (by omega)
      (fun j ↦ (D_seq n k j)⁻¹), ← mul_assoc _ (∏ j ∈ Finset.Icc (m + 1 + d) (m + 2 + d), _)]
    have hsp := prod_inv_D_split (n := n) (k := k) (a := m + 1) (b := m + d) (c := m + 2 + d)
      hn hk (by omega) (by omega)
    rw [show m + d + 1 = m + 1 + d by omega] at hsp
    have hbot := prod_Icc_succ_bot (show m + 1 ≤ m + 2 + d by omega) (fun j ↦ (D_seq n k j)⁻¹ ^ 2)
    have hpair : ∏ j ∈ Finset.Icc (m + 1 + d) (m + 2 + d), D_seq n k j =
        D_seq n k (m + 1 + d) * D_seq n k (m + 2 + d) := by
      rw [prod_Icc_succ_bot (by omega), show m + 1 + d + 1 = m + 2 + d by omega,
        Finset.Icc_self, Finset.prod_singleton]
    rw [mul_assoc (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2), hsp, hbot, hpair,
      show m + 1 + 1 = m + 2 by omega, show m + 2 + d + 1 = m + 3 + d by omega]
    ring
  have hLHS : Psi n k (m + 1) i s =
      (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 2) (m + 2 + d), (D_seq n k j)⁻¹ ^ 2) *
        ((d + 1 : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 3 + d) (s + i - 1), (D_seq n k j)⁻¹) := by
    rcases Nat.lt_or_eq_of_le hlt with hstrict | heq
    · rw [psi_branch1_eq hs0 (by omega) (by omega), show m + 1 + 1 - i = d + 1 by omega,
        Finset.prod_Icc_succ_top (by omega), show m + 1 + 1 = m + 2 by omega,
        show m + 1 + (d + 1) = m + 2 + d by omega, show m + 1 + 1 + (d + 1) = m + 3 + d by omega]
      push_cast; ring
    · have hev : Even s := ⟨d + 1, by omega⟩
      rw [psi_branch2_eq hs0 (by omega) (by omega), show m + 1 + 1 - i = d + 1 by omega,
        show s / 2 = d + 1 by omega, show d + 1 + 1 - (d + 1) = 1 by omega,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h), Finset.prod_Icc_succ_top (by omega),
        show m + 1 + 1 = m + 2 by omega, show m + 1 + (d + 1) = m + 2 + d by omega,
        Finset.Icc_eq_empty (by omega : ¬ m + 3 + d ≤ s + i - 1), Finset.prod_empty]
      push_cast; ring
  have hstep : (d + 1 : ℝ) ^ 2 ≤
      (D_seq n k (m + 1))⁻¹ ^ 2 * (D_seq n k (m + 1 + d) * D_seq n k (m + 2 + d)) := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hD1)]
    exact (mul_le_mul_of_nonneg_right (sq_succ_le_three_pow_succ d) (sq_nonneg _)).trans
      (D_prod_3pow_bound hn hk)
  rw [hLHS, hRHS]
  have hN0 : 0 ≤ ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 2) (m + 2 + d), (D_seq n k j)⁻¹ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hT0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 3 + d) (s + i - 1), (D_seq n k j)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j)
  gcongr

private theorem auxfunc_a_case3 {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (heq : s = 2 * (m + 1 - i) + 1) :
    Psi n k (m + 1) i s ≤ Psi n k m i s := by
  let d := m + 1 - i
  have hs0 : s ≠ 0 := by omega
  have hne_ev : ¬ Even s := by rw [Nat.even_iff]; omega
  have hD1 := D_seq_pos hn hk (m + 1)
  have hD3 := D_seq_pos hn hk (m + 2 + d)
  have hRHS : Psi n k m i s =
      (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 2) (m + 1 + d), (D_seq n k j)⁻¹ ^ 2) *
        ((D_seq n k (m + 1))⁻¹ ^ 2 * D_seq n k (m + 1 + d)) := by
    rw [psi_branch1_eq hs0 hm (by omega)]
    change (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1) (m + d), (D_seq n k j)⁻¹ ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1 + d) (s + i - 1), (D_seq n k j)⁻¹) = _
    rw [show s + i - 1 = m + 1 + d by omega, Finset.Icc_self, Finset.prod_singleton]
    have hsp := prod_inv_D_split (n := n) (k := k) (a := m + 1) (b := m + d) (c := m + 1 + d)
      hn hk (by omega) (by omega)
    rw [show m + d + 1 = m + 1 + d by omega, Finset.Icc_self, Finset.prod_singleton] at hsp
    have hbot := prod_Icc_succ_bot (show m + 1 ≤ m + 1 + d by omega) (fun j ↦ (D_seq n k j)⁻¹ ^ 2)
    rw [mul_assoc (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2), hsp, hbot, Finset.prod_singleton,
      show m + 1 + 1 = m + 2 by omega]
    ring
  have hLHS : Psi n k (m + 1) i s =
      (∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 2) (m + 1 + d), (D_seq n k j)⁻¹ ^ 2) *
        (3 * (d + 1 : ℝ) ^ 2 * (D_seq n k (m + 2 + d))⁻¹) := by
    rw [psi_branch2_eq hs0 (by omega) (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ev),
      show m + 1 + 1 - i = d + 1 by omega, show s / 2 = d by omega,
      show d + 1 + 1 - d = 2 by omega, show m + 1 + 1 - d - i = 1 by omega,
      show m + 1 + d + 1 = m + 2 + d by omega, show m + 1 + 1 = m + 2 by omega]
    have hnum_split : ∏ t ∈ Finset.Icc 2 (d + 1), (t : ℝ) ^ 2 =
        ((d + 1 : ℝ) ^ 2) * ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 := by
      have hb : ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 = ∏ t ∈ Finset.Icc 2 d, (t : ℝ) ^ 2 := by
        by_cases hd0 : d = 0
        · simp [hd0]
        · rw [prod_Icc_succ_bot (by omega)]; norm_num
      rw [hb]
      by_cases hd0 : d = 0
      · simp [hd0]
      · rw [Finset.prod_Icc_succ_top (by omega), mul_comm]; push_cast; rfl
    rw [hnum_split, show ((2 * 1 + 1 : ℕ) : ℝ) = 3 by norm_num, div_eq_mul_inv]; ring
  have hstep : 3 * (d + 1 : ℝ) ^ 2 * (D_seq n k (m + 2 + d))⁻¹ ≤
      (D_seq n k (m + 1))⁻¹ ^ 2 * D_seq n k (m + 1 + d) := by
    have h3 : 3 * (d + 1 : ℝ) ^ 2 ≤ (3 : ℝ) ^ (2 * d + 1) := by
      rw [pow_add, pow_one, mul_comm _ (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sq_succ_le_three_pow d) (by norm_num)
    rw [inv_pow, ← div_eq_mul_inv, inv_mul_eq_div, div_le_div_iff₀ hD3 (sq_pos_of_pos hD1)]
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans (D_prod_3pow_bound hn hk)
  rw [hLHS, hRHS]
  have hN0 : 0 ≤ ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hP0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 2) (m + 1 + d), (D_seq n k j)⁻¹ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  gcongr

private theorem auxfunc_a_case4 {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs0 : s ≠ 0) (hle : s ≤ 2 * (m + 1 - i)) :
    Psi n k (m + 1) i s ≤ Psi n k m i s := by
  let d := m + 1 - i
  let r := s / 2
  have hD1 := D_seq_pos hn hk (m + 1)
  have hDr := D_seq_pos hn hk (m + 1 + r)
  have hDr2 := D_seq_pos hn hk (m + 2 + r)
  rw [psi_branch2_eq hs0 (by omega) (by omega), psi_branch2_eq hs0 hm hle]
  change (∏ t ∈ Finset.Icc (m + 1 + 1 - i + 1 - r) (m + 1 + 1 - i), (t : ℝ) ^ 2) *
      (∏ j ∈ Finset.Icc (m + 1 + 1) (m + 1 + r), (D_seq n k j)⁻¹ ^ 2) * _ ≤
      (∏ t ∈ Finset.Icc (d + 1 - r) d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 1) (m + r), (D_seq n k j)⁻¹ ^ 2) * _
  rw [show m + 1 + 1 - i = d + 1 by omega]
  by_cases hr0 : r = 0
  · have hne_ev : ¬ Even s := by rw [Nat.even_iff]; omega
    have hs_div : s / 2 = 0 := hr0
    rw [hr0] at hDr hDr2
    rw [hr0, hs_div]
    rw [add_zero] at hDr hDr2
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ev)]
    rw [Finset.Icc_eq_empty (by omega : ¬ d + 1 + 1 - 0 ≤ d + 1),
      Finset.Icc_eq_empty (by omega : ¬ m + 1 + 1 ≤ m + 1 + 0),
      Finset.Icc_eq_empty (by omega : ¬ d + 1 - 0 ≤ d),
      Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m + 0)]
    simp only [Finset.prod_empty, one_mul]
    rw [show m + 1 + 1 - 0 - i = d + 1 by omega, show m + 1 - 0 - i = d by omega,
      show m + 1 + 0 + 1 = m + 2 by omega, show m + 0 + 1 = m + 1 by omega,
      div_le_div_iff₀ hDr2 hD1]
    have h3D := three_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
    rw [show m + 1 + 1 = m + 2 by omega] at h3D
    have hnum_le : ((2 * (d + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((2 * d + 1 : ℕ) : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d)]
    calc ((2 * (d + 1) + 1 : ℕ) : ℝ) * D_seq n k (m + 1)
        ≤ (3 * ((2 * d + 1 : ℕ) : ℝ)) * D_seq n k (m + 1) :=
          mul_le_mul_of_nonneg_right hnum_le hD1.le
      _ = ((2 * d + 1 : ℕ) : ℝ) * (3 * D_seq n k (m + 1)) := by ring
      _ ≤ ((2 * d + 1 : ℕ) : ℝ) * D_seq n k (m + 2) := by gcongr
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hrd : r ≤ d := by omega
    rw [Finset.prod_Icc_succ_top (by omega : m + 1 - i + 1 + 1 - r ≤ d + 1),
      show d + 1 + 1 - r = d + 2 - r by omega,
      prod_Icc_succ_bot (by omega : d + 1 - r ≤ d) (fun t ↦ (t : ℝ) ^ 2),
      show d + 1 - r + 1 = d + 2 - r by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 + r = m + r + 1 by omega,
      Finset.prod_Icc_succ_top (by omega : m + 2 ≤ m + r + 1),
      prod_Icc_succ_bot (by omega : m + 1 ≤ m + r) (fun j ↦ (D_seq n k j)⁻¹ ^ 2)]
    have hratio_sq : ((d + 1 : ℕ) : ℝ) ^ 2 * (D_seq n k (m + r + 1))⁻¹ ^ 2 ≤
        ((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2 := by
      have hD_pow := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
        (show m + 1 ≤ m + r + 1 by omega)
      rw [show m + r + 1 - (m + 1) = r by omega] at hD_pow
      have hsq_num : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (r + 1 : ℝ) ^ 2 * ((d + 1 - r : ℕ) : ℝ) ^ 2 := by
        have hnat : (d + 1 : ℝ) ≤ (r + 1 : ℝ) * ((d + 1 - r : ℕ) : ℝ) := by
          exact_mod_cast (show d + 1 ≤ (r + 1) * (d + 1 - r) by
            zify [show r ≤ d + 1 by omega]; nlinarith)
        calc ((d + 1 : ℕ) : ℝ) ^ 2 ≤ ((r + 1 : ℝ) * ((d + 1 - r : ℕ) : ℝ)) ^ 2 := by
              push_cast; exact pow_le_pow_left₀ (by positivity) hnat 2
          _ = (r + 1 : ℝ) ^ 2 * ((d + 1 - r : ℕ) : ℝ) ^ 2 := by ring
      have hbound : (r + 1 : ℝ) ^ 2 * D_seq n k (m + 1) ^ 2 ≤ D_seq n k (m + r + 1) ^ 2 := by
        have hsq_den : (3 : ℝ) ^ (2 * r) * D_seq n k (m + 1) ^ 2 ≤ D_seq n k (m + r + 1) ^ 2 := by
          calc (3 : ℝ) ^ (2 * r) * D_seq n k (m + 1) ^ 2
              = ((3 : ℝ) ^ r * D_seq n k (m + 1)) ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm r 2]
            _ ≤ D_seq n k (m + r + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hD_pow 2
        exact (mul_le_mul_of_nonneg_right (sq_succ_le_three_pow r) (sq_nonneg _)).trans hsq_den
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (sq_pos_of_pos (by rwa [show m + 1 + r = m + r + 1 by omega] at hDr))
          (sq_pos_of_pos hD1)]
      calc ((d + 1 : ℕ) : ℝ) ^ 2 * D_seq n k (m + 1) ^ 2
          ≤ ((r + 1 : ℝ) ^ 2 * ((d + 1 - r : ℕ) : ℝ) ^ 2) * D_seq n k (m + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_num (sq_nonneg _)
        _ = ((d + 1 - r : ℕ) : ℝ) ^ 2 * ((r + 1 : ℝ) ^ 2 * D_seq n k (m + 1) ^ 2) := by ring
        _ ≤ ((d + 1 - r : ℕ) : ℝ) ^ 2 * D_seq n k (m + r + 1) ^ 2 := by gcongr
    have hC0 : 0 ≤ (∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
        (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hev : Even s
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      calc _ = (((d + 1 : ℕ) : ℝ) ^ 2 * (D_seq n k (m + r + 1))⁻¹ ^ 2) *
              ((∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
                (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by ring
        _ ≤ (((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2) *
              ((∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
                (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by gcongr
        _ = _ := by ring
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      rw [show s / 2 = r from rfl, show m + 1 + 1 - r - i = d - r + 1 by omega,
        show m + 1 - r - i = d - r by omega, show m + r + 1 + 1 = m + 2 + r by omega]
      have hodd_d : r + 1 ≤ d := by rw [Nat.even_iff] at hev; omega
      have hDr' : 0 < D_seq n k (m + r + 1) := by
        simpa only [show m + 1 + r = m + r + 1 by omega] using hDr
      have hodd_le : ((2 * (d - r + 1) + 1 : ℕ) : ℝ) / D_seq n k (m + 2 + r) ≤
          ((2 * (d - r) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1) := by
        rw [div_le_div_iff₀ hDr2 hDr']
        have h3D := three_mul_D_seq_le n k (show 1 ≤ m + r + 1 by omega)
        rw [show m + r + 1 + 1 = m + 2 + r by omega] at h3D
        have hnum_le : ((2 * (d - r + 1) + 1 : ℕ) : ℝ) ≤
            3 * ((2 * (d - r) + 1 : ℕ) : ℝ) := by
          push_cast; linarith [show (1 : ℝ) ≤ (d - r : ℕ) by exact_mod_cast (by omega : 1 ≤ d - r)]
        calc ((2 * (d - r + 1) + 1 : ℕ) : ℝ) * D_seq n k (m + r + 1)
            ≤ (3 * ((2 * (d - r) + 1 : ℕ) : ℝ)) * D_seq n k (m + r + 1) :=
              mul_le_mul_of_nonneg_right hnum_le hDr'.le
          _ = ((2 * (d - r) + 1 : ℕ) : ℝ) * (3 * D_seq n k (m + r + 1)) := by ring
          _ ≤ ((2 * (d - r) + 1 : ℕ) : ℝ) * D_seq n k (m + 2 + r) := by gcongr
      calc _ = (((d + 1 : ℕ) : ℝ) ^ 2 * (D_seq n k (m + r + 1))⁻¹ ^ 2) *
              (((2 * (d - r + 1) + 1 : ℕ) : ℝ) / D_seq n k (m + 2 + r)) *
              ((∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
                (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by ring
        _ ≤ (((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2) *
              (((2 * (d - r) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1)) *
              ((∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
                (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by gcongr
        _ = _ := by ring

/-- **Lemma `\label{lem:bound:auxfunc}` (a)** (repaired domain `i ≤ m + 1`):
`m ↦ Psi n k m i s` is decreasing on `m ≥ i - 1`. -/
theorem lem_bound_auxfunc_a {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) : Psi n k (m + 1) i s ≤ Psi n k m i s := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hlt1 : 2 * (m + 1 - i) + 2 ≤ s
    · exact auxfunc_a_case12 hn hk hm hlt1
    · by_cases heq : s = 2 * (m + 1 - i) + 1
      · exact auxfunc_a_case3 hn hk hm heq
      · exact auxfunc_a_case4 hn hk hm hs0 (by omega)

theorem Psi_antitone {n k m₁ m₂ i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm1 : i ≤ m₁ + 1) (h12 : m₁ ≤ m₂) : Psi n k m₂ i s ≤ Psi n k m₁ i s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h12; clear h12
  induction t with
  | zero => simp
  | succ t ih => rw [← add_assoc]; exact (lem_bound_auxfunc_a hn hk (by omega)).trans ih

private theorem geom_sum_range_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {f : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hstep : ∀ n, f (n + 1) ≤ c * f n) (N : ℕ) :
    ∑ t ∈ Finset.range N, f t ≤ f 0 / (1 - c) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hbound : ∀ t, f t ≤ c ^ t * f 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => exact (hstep t).trans (by
        calc c * f t ≤ c * (c ^ t * f 0) := mul_le_mul_of_nonneg_left ih hc0
          _ = c ^ (t + 1) * f 0 := by ring)
  have hgeom : (∑ t ∈ Finset.range N, c ^ t) * (1 - c) = 1 - c ^ N := by
    have hg := geom_sum_mul c N; linarith
  have hdiv : ∑ t ∈ Finset.range N, c ^ t ≤ 1 / (1 - c) := by
    rw [le_div_iff₀ h1c, hgeom]; linarith [pow_nonneg hc0 N]
  exact (Finset.sum_le_sum fun t _ ↦ hbound t).trans (by
    rw [← Finset.sum_mul]
    calc (∑ t ∈ Finset.range N, c ^ t) * f 0 ≤ (1 / (1 - c)) * f 0 :=
          mul_le_mul_of_nonneg_right hdiv (hf0 0)
      _ = f 0 / (1 - c) := by ring)

private theorem auxfunc_b_first_ratio_d0 {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 2 ≤ s) (hd0 : m + 1 - i = 0) :
    ((m + 1 - i + 1 : ℕ) : ℝ) * Psi n k (m + 1) (i + 1) (s - 1) ≤
      D_seq n k (m + 1) * Psi n k m i s := by
  have hD1 := D_seq_pos hn hk (m + 1)
  rw [psi_branch1_eq (by omega) (by omega : i + 1 ≤ m + 1 + 1) (by omega),
    psi_branch1_eq (by omega) hm (by omega),
    show m + 1 + 1 - (i + 1) = 0 by omega, hd0,
    Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
    Finset.Icc_eq_empty (by omega : ¬ m + 1 + 1 ≤ m + 1 + 0),
    Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m + 0)]
  simp only [Finset.prod_empty, one_mul]
  rw [Nat.cast_one, one_mul, show m + 1 + 1 + 0 = m + 2 by omega,
    show m + 1 + 0 = m + 1 by omega, show s - 1 + (i + 1) - 1 = s + i - 1 by omega,
    prod_Icc_succ_bot (show m + 1 ≤ s + i - 1 by omega) (fun j ↦ (D_seq n k j)⁻¹),
    show m + 1 + 1 = m + 2 by omega, ← mul_assoc, mul_inv_cancel₀ hD1.ne', one_mul]

private theorem auxfunc_b_first_ratio {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 1 ≤ s) (hnot_s2 : ¬ (s = 2 ∧ 1 ≤ m + 1 - i)) :
    ((m + 1 - i + 1 : ℕ) : ℝ) * Psi n k (m + 1) (i + 1) (s - 1) ≤
      D_seq n k (m + 1) * Psi n k m i s := by
  let d := m + 1 - i
  have hD1 := D_seq_pos hn hk (m + 1)
  have h3pow := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
    (show m + 1 ≤ m + 1 + d by omega)
  rw [show m + 1 + d - (m + 1) = d by omega] at h3pow
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [Nat.sub_self, Psi_zero, mul_one]
    by_cases hd0 : d = 0
    · rw [psi_branch1_eq (by omega) hm (by omega), show m + 1 - i = 0 by omega,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m + 0)]
      simp only [Finset.prod_empty, one_mul]
      rw [show m + 1 + 0 = m + 1 by omega,
        show 1 + i - 1 = m + 1 by omega, Finset.Icc_self, Finset.prod_singleton,
        mul_inv_cancel₀ hD1.ne']; norm_num
    · rw [psi_branch2_eq (by omega) hm (by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        show (1 : ℕ) / 2 = 0 by decide, Finset.Icc_eq_empty (by omega : ¬ m + 1 - i + 1 - 0 ≤ _),
        Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m + 0)]
      simp only [Finset.prod_empty, one_mul]
      rw [show m + 1 - 0 - i = d by omega, show m + 0 + 1 = m + 1 by omega,
        mul_div_cancel₀ _ hD1.ne']
      push_cast; linarith [show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d)]
  · by_cases hd0 : d = 0
    · exact auxfunc_b_first_ratio_d0 hn hk hm (by omega) hd0
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hs1_ne : s - 1 ≠ 0 := by omega
    have hD_mid := D_seq_pos hn hk (m + 1 + d)
    have hcore1 : ((d + 1 : ℕ) : ℝ) * (D_seq n k (m + 1 + d))⁻¹ ^ 2 ≤
        D_seq n k (m + 1) * ((D_seq n k (m + 1))⁻¹ ^ 2 * (D_seq n k (m + 1 + d))⁻¹) := by
      have h1 : ((d + 1 : ℕ) : ℝ) * D_seq n k (m + 1) ≤ D_seq n k (m + 1 + d) := by
        push_cast; exact (mul_le_mul_of_nonneg_right (succ_le_three_pow d) hD1.le).trans h3pow
      rw [inv_pow, inv_pow]
      have hsimp : D_seq n k (m + 1) * ((D_seq n k (m + 1) ^ 2)⁻¹ * (D_seq n k (m + 1 + d))⁻¹) =
          1 / (D_seq n k (m + 1) * D_seq n k (m + 1 + d)) := by
        field_simp [hD1.ne', hD_mid.ne']
      rw [hsimp, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hD_mid) (mul_pos hD1 hD_mid)]
      nlinarith [mul_le_mul_of_nonneg_right h1 hD_mid.le]
    by_cases hbr : 2 * d < s - 1
    · rw [psi_branch1_eq hs1_ne (by omega : i + 1 ≤ m + 1 + 1) (by omega),
        psi_branch1_eq (by omega) hm (by omega), show m + 1 + 1 - (i + 1) = d by omega,
        show m + 1 - i = d by rfl, show m + 1 + 1 = m + 2 by omega,
        show s - 1 + (i + 1) - 1 = s + i - 1 by omega,
        (prod_D_inv_sq_split_pair n k m hd1).1, (prod_D_inv_sq_split_pair n k m hd1).2,
        prod_Icc_succ_bot (show m + 1 + d ≤ s + i - 1 by omega) (fun j ↦ (D_seq n k j)⁻¹),
        show m + 1 + d + 1 = m + 2 + d by omega]
      have hN0 : 0 ≤ ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hP0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2 :=
        Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hT0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 2 + d) (s + i - 1), (D_seq n k j)⁻¹ :=
        Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j)
      calc _ = (((d + 1 : ℕ) : ℝ) * (D_seq n k (m + 1 + d))⁻¹ ^ 2) *
              ((∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
                (∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2) *
                ∏ j ∈ Finset.Icc (m + 2 + d) (s + i - 1), (D_seq n k j)⁻¹) := by ring
        _ ≤ (D_seq n k (m + 1) * ((D_seq n k (m + 1))⁻¹ ^ 2 * (D_seq n k (m + 1 + d))⁻¹)) * _ := by
            gcongr
        _ = _ := by ring
    · by_cases heq2 : s = 2 * d + 1
      · have hev1 : Even (s - 1) := ⟨d, by omega⟩
        rw [psi_branch2_eq hs1_ne (by omega : i + 1 ≤ m + 1 + 1) (by omega),
          psi_branch1_eq (by omega) hm (by omega), show m + 1 + 1 - (i + 1) = d by omega,
          show m + 1 - i = d by rfl, show (s - 1) / 2 = d by omega,
          ite_eq_left_iff.mpr (fun h ↦ absurd hev1 h), show d + 1 - d = 1 by omega,
          show m + 1 + 1 = m + 2 by omega, show s + i - 1 = m + 1 + d by omega,
          Finset.Icc_self, Finset.prod_singleton, (prod_D_inv_sq_split_pair n k m hd1).1,
          (prod_D_inv_sq_split_pair n k m hd1).2]
        have hN0 : 0 ≤ ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        have hP0 : 0 ≤ ∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2 :=
          Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        calc _ = (((d + 1 : ℕ) : ℝ) * (D_seq n k (m + 1 + d))⁻¹ ^ 2) *
                ((∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2) *
                  (∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2)) := by ring
          _ ≤ (D_seq n k (m + 1) * ((D_seq n k (m + 1))⁻¹ ^ 2 *
                  (D_seq n k (m + 1 + d))⁻¹)) * _ := by gcongr
          _ = _ := by ring
      · rw [psi_branch2_eq hs1_ne (by omega : i + 1 ≤ m + 1 + 1) (by omega),
          psi_branch2_eq (by omega) hm (by omega), show m + 1 + 1 - (i + 1) = d by omega,
          show m + 1 - i = d by rfl]
        by_cases hev : Even s
        · obtain ⟨r, hr2⟩ := hev
          have hr2_ge : 2 ≤ r := by by_contra; exact hnot_s2 ⟨by omega, by omega⟩
          have hrd : r ≤ d := by omega
          have hne_ev1 : ¬ Even (s - 1) := by rw [Nat.even_iff]; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ev1),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r, hr2⟩ h),
            show s / 2 = r by omega, show (s - 1) / 2 = r - 1 by omega,
            show d + 1 - (r - 1) = d + 2 - r by omega, show m + 1 + 1 = m + 2 by omega,
            show m + 1 + (r - 1) = m + r by omega,
            show m + 1 + 1 - (r - 1) - (i + 1) = d - r + 1 by omega,
            prod_Icc_succ_bot (by omega : d + 1 - r ≤ d) (fun t ↦ (t : ℝ) ^ 2),
            show d + 1 - r + 1 = d + 2 - r by omega,
            prod_Icc_succ_bot (by omega : m + 1 ≤ m + r) (fun j ↦ (D_seq n k j)⁻¹ ^ 2)]
          have hDr_pos := D_seq_pos hn hk (m + r + 1)
          have h3r : (3 : ℝ) ^ r * D_seq n k (m + 1) ≤ D_seq n k (m + r + 1) := by
            have h := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
              (show m + 1 ≤ m + r + 1 by omega)
            rwa [show m + r + 1 - (m + 1) = r by omega] at h
          have hpoly : ((d + 1 : ℕ) : ℝ) * ((2 * (d - r + 1) + 1 : ℕ) : ℝ) ≤
              3 * (r + 1 : ℝ) * ((d + 1 - r : ℕ) : ℝ) ^ 2 := by
            rw [show d + 1 - r = d - r + 1 by omega]
            have h1 : d + 1 ≤ (r + 1) * (d - r + 1) := by
              zify [hrd]; nlinarith
            have h2 : 2 * (d - r + 1) + 1 ≤ 3 * (d - r + 1) := by omega
            have hnat : (d + 1) * (2 * (d - r + 1) + 1) ≤ 3 * (r + 1) * (d - r + 1) ^ 2 := by
              calc (d + 1) * (2 * (d - r + 1) + 1)
                  ≤ (r + 1) * (d - r + 1) * (3 * (d - r + 1)) := Nat.mul_le_mul h1 h2
                _ = 3 * (r + 1) * (d - r + 1) ^ 2 := by ring
            exact_mod_cast hnat
          have hcore : ((d + 1 : ℕ) : ℝ) *
              (((2 * (d - r + 1) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1)) ≤
              D_seq n k (m + 1) * (((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2) := by
            have hsimp : D_seq n k (m + 1) *
                (((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2) =
                ((d + 1 - r : ℕ) : ℝ) ^ 2 / D_seq n k (m + 1) := by field_simp [hD1.ne']
            rw [hsimp, mul_div_assoc', div_le_div_iff₀ hDr_pos hD1]
            calc ((d + 1 : ℕ) : ℝ) * ((2 * (d - r + 1) + 1 : ℕ) : ℝ) * D_seq n k (m + 1)
                ≤ (3 * (r + 1 : ℝ) * ((d + 1 - r : ℕ) : ℝ) ^ 2) * D_seq n k (m + 1) :=
                  mul_le_mul_of_nonneg_right hpoly hD1.le
              _ = ((d + 1 - r : ℕ) : ℝ) ^ 2 * ((3 * (r + 1 : ℝ)) * D_seq n k (m + 1)) := by ring
              _ ≤ ((d + 1 - r : ℕ) : ℝ) ^ 2 * ((3 : ℝ) ^ r * D_seq n k (m + 1)) := by
                  have := three_succ_le_three_pow hr2_ge; gcongr
              _ ≤ ((d + 1 - r : ℕ) : ℝ) ^ 2 * D_seq n k (m + r + 1) := by gcongr
          have hC0 : 0 ≤ (∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
              (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2) :=
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          calc _ = (((d + 1 : ℕ) : ℝ) *
                    (((2 * (d - r + 1) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1))) *
                  ((∏ t ∈ Finset.Icc (d + 2 - r) d, (t : ℝ) ^ 2) *
                    (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by ring
            _ ≤ (D_seq n k (m + 1) *
                    (((d + 1 - r : ℕ) : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2)) * _ := by gcongr
            _ = _ := by ring
        · have hev1 : Even (s - 1) := by rw [Nat.even_iff] at hev ⊢; omega
          obtain ⟨r, hr2⟩ := hev1
          have hr1 : 1 ≤ r := by omega
          have hrd : r + 1 ≤ d := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨r, hr2⟩ h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hev),
            show (s - 1) / 2 = r by omega, show s / 2 = r by omega,
            show m + 1 + 1 = m + 2 by omega, show m + 1 + r = m + r + 1 by omega,
            show m + 1 - r - i = d - r by omega,
            Finset.prod_Icc_succ_top (show m + 2 ≤ m + r + 1 by omega),
            prod_Icc_succ_bot (show m + 1 ≤ m + r by omega) (fun j ↦ (D_seq n k j)⁻¹ ^ 2)]
          have hDr_pos := D_seq_pos hn hk (m + r + 1)
          have h3r : (3 : ℝ) ^ r * D_seq n k (m + 1) ≤ D_seq n k (m + r + 1) := by
            have h := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
              (show m + 1 ≤ m + r + 1 by omega)
            rwa [show m + r + 1 - (m + 1) = r by omega] at h
          have hcore : ((d + 1 : ℕ) : ℝ) * (D_seq n k (m + r + 1))⁻¹ ^ 2 ≤
              D_seq n k (m + 1) * ((D_seq n k (m + 1))⁻¹ ^ 2 *
                (((2 * (d - r) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1))) := by
            rw [inv_pow, inv_pow]
            have hsimp : D_seq n k (m + 1) * ((D_seq n k (m + 1) ^ 2)⁻¹ *
                (((2 * (d - r) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1))) =
                ((2 * (d - r) + 1 : ℕ) : ℝ) / (D_seq n k (m + 1) * D_seq n k (m + r + 1)) := by
              field_simp [hD1.ne', hDr_pos.ne']
            rw [hsimp, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hDr_pos)
              (mul_pos hD1 hDr_pos)]
            have hpoly : ((d + 1 : ℕ) : ℝ) ≤ ((2 * (d - r) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ r := by
              have h1 : ((d - r : ℕ) : ℝ) + 1 ≤ ((2 * (d - r) + 1 : ℕ) : ℝ) := by
                push_cast; linarith [show (0 : ℝ) ≤ ((d - r : ℕ) : ℝ) by positivity]
              have h3 : ((d + 1 : ℕ) : ℝ) ≤ (((d - r : ℕ) : ℝ) + 1) * ((r : ℝ) + 1) := by
                exact_mod_cast (show d + 1 ≤ (d - r + 1) * (r + 1) by
                  zify [show r ≤ d by omega]; nlinarith)
              exact h3.trans (mul_le_mul h1 (succ_le_three_pow r) (by positivity) (by positivity))
            calc ((d + 1 : ℕ) : ℝ) * (D_seq n k (m + 1) * D_seq n k (m + r + 1))
                ≤ (((2 * (d - r) + 1 : ℕ) : ℝ) * (3 : ℝ) ^ r) *
                    (D_seq n k (m + 1) * D_seq n k (m + r + 1)) :=
                  mul_le_mul_of_nonneg_right hpoly (by positivity)
              _ = ((2 * (d - r) + 1 : ℕ) : ℝ) *
                    ((3 : ℝ) ^ r * D_seq n k (m + 1)) * D_seq n k (m + r + 1) := by ring
              _ ≤ ((2 * (d - r) + 1 : ℕ) : ℝ) * D_seq n k (m + r + 1) ^ 2 := by
                  nlinarith [mul_le_mul_of_nonneg_right h3r hDr_pos.le]
          have hC0 : 0 ≤ (∏ t ∈ Finset.Icc (d + 1 - r) d, (t : ℝ) ^ 2) *
              (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2) :=
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
          calc _ = (((d + 1 : ℕ) : ℝ) * (D_seq n k (m + r + 1))⁻¹ ^ 2) *
                  ((∏ t ∈ Finset.Icc (d + 1 - r) d, (t : ℝ) ^ 2) *
                    (∏ j ∈ Finset.Icc (m + 2) (m + r), (D_seq n k j)⁻¹ ^ 2)) := by ring
            _ ≤ (D_seq n k (m + 1) * ((D_seq n k (m + 1))⁻¹ ^ 2 *
                    (((2 * (d - r) + 1 : ℕ) : ℝ) / D_seq n k (m + r + 1)))) * _ := by gcongr
            _ = _ := by ring

private theorem auxfunc_b_first_sum_s2 {n k m i l : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hd1 : 1 ≤ m + 1 - i) :
    ∑ j ∈ Finset.Icc (m + 1) l,
        ((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) 1 / D_seq n k j ≤
      6 * Psi n k m i 2 := by
  let d := m + 1 - i
  have hD1 := D_seq_pos hn hk (m + 1)
  have hpsi_m : Psi n k m i 2 = (d : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2 := by
    rw [psi_branch2_eq (by omega) hm (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨1, rfl⟩ h)]
    simp only [Nat.reduceDiv, show m + 1 - i = d by rfl, show d + 1 - 1 = d by omega,
      Finset.Icc_self, Finset.prod_singleton, mul_one]
  by_cases hml : m + 1 ≤ l
  · have hshift : ∑ j ∈ Finset.Icc (m + 1) l,
          ((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) 1 / D_seq n k j =
        ∑ a ∈ Finset.range (l - m),
          ((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) * Psi n k (m + 1 + a) (i + 1) 1 /
            D_seq n k (m + 1 + a) :=
      Finset.sum_bij (fun j _ ↦ j - (m + 1))
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun a ha ↦ by rw [Finset.mem_range] at ha; exact ⟨m + 1 + a, Finset.mem_Icc.mpr
          ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show m + 1 + (j - (m + 1)) = j by omega])
    rw [hshift]
    let g : ℕ → ℝ := fun a ↦
      ((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) / (3 : ℝ) ^ (2 * a + 1) * Psi n k m i 2
    have hterm_le : ∀ a : ℕ, ((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) *
        Psi n k (m + 1 + a) (i + 1) 1 / D_seq n k (m + 1 + a) ≤ g a := fun a ↦ by
      have hpsi_j : Psi n k (m + 1 + a) (i + 1) 1 =
          ((2 * (d + a) + 1 : ℕ) : ℝ) / D_seq n k (m + 2 + a) := by
        rw [psi_branch2_eq (by omega) (by omega : i + 1 ≤ m + 1 + a + 1) (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), show (1 : ℕ) / 2 = 0 by decide,
          Finset.Icc_eq_empty (by omega : ¬ m + 1 + a + 1 - (i + 1) + 1 - 0 ≤ _),
          Finset.Icc_eq_empty (by omega : ¬ m + 1 + a + 1 ≤ m + 1 + a + 0)]
        simp only [Finset.prod_empty, one_mul]
        rw [show m + 1 + a + 1 - 0 - (i + 1) = d + a by omega,
          show m + 1 + a + 0 + 1 = m + 2 + a by omega]
      have hDa := D_seq_pos hn hk (m + 1 + a)
      have hDb := D_seq_pos hn hk (m + 2 + a)
      have hD_prod : (3 : ℝ) ^ (2 * a + 1) * D_seq n k (m + 1) ^ 2 ≤
          D_seq n k (m + 1 + a) * D_seq n k (m + 2 + a) := by
        have hD_a := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
          (show m + 1 ≤ m + 1 + a by omega)
        have hD_b := three_pow_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
          (show m + 1 ≤ m + 2 + a by omega)
        rw [show m + 1 + a - (m + 1) = a by omega] at hD_a
        rw [show m + 2 + a - (m + 1) = a + 1 by omega] at hD_b
        rw [show 2 * a + 1 = a + (a + 1) by omega, pow_add]
        have heq : (3 : ℝ) ^ a * (3 : ℝ) ^ (a + 1) * D_seq n k (m + 1) ^ 2 =
            ((3 : ℝ) ^ a * D_seq n k (m + 1)) * ((3 : ℝ) ^ (a + 1) * D_seq n k (m + 1)) := by ring
        rw [heq]; exact mul_le_mul hD_a hD_b (by positivity) hDa.le
      have h1 : d + a + 1 ≤ d * (a + 2) := by
        zify; nlinarith [show (1 : ℤ) ≤ d by exact_mod_cast hd1, Int.natCast_nonneg a]
      have h2 : 2 * (d + a) + 1 ≤ d * (2 * a + 3) := by
        zify; nlinarith [show (1 : ℤ) ≤ d by exact_mod_cast hd1, Int.natCast_nonneg a]
      have hnum_r : ((2 * (d + a + 1) : ℕ) : ℝ) * ((2 * (d + a) + 1 : ℕ) : ℝ) ≤
          ((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) * (d : ℝ) ^ 2 := by
        exact_mod_cast (show 2 * (d + a + 1) * (2 * (d + a) + 1) ≤
          2 * (a + 2) * (2 * a + 3) * d ^ 2 by
          calc _ ≤ 2 * (d * (a + 2)) * (d * (2 * a + 3)) := by gcongr
            _ = _ := by ring)
      rw [hpsi_j, show m + 1 + a + 1 - i = d + a + 1 by omega]
      dsimp only [g]
      rw [hpsi_m]
      have hL : ((2 * (d + a + 1) : ℕ) : ℝ) * (((2 * (d + a) + 1 : ℕ) : ℝ) /
          D_seq n k (m + 2 + a)) / D_seq n k (m + 1 + a) =
          (((2 * (d + a + 1) : ℕ) : ℝ) * ((2 * (d + a) + 1 : ℕ) : ℝ)) /
            (D_seq n k (m + 1 + a) * D_seq n k (m + 2 + a)) := by ring
      have hR : ((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) / (3 : ℝ) ^ (2 * a + 1) *
          ((d : ℝ) ^ 2 * (D_seq n k (m + 1))⁻¹ ^ 2) =
          (((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) * (d : ℝ) ^ 2) /
            ((3 : ℝ) ^ (2 * a + 1) * D_seq n k (m + 1) ^ 2) := by ring
      rw [hL, hR, div_le_div_iff₀ (mul_pos hDa hDb) (mul_pos (by positivity) (sq_pos_of_pos hD1))]
      calc _ ≤ (((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) * (d : ℝ) ^ 2) *
              ((3 : ℝ) ^ (2 * a + 1) * D_seq n k (m + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hnum_r (by positivity)
        _ ≤ (((2 * (a + 2) * (2 * a + 3) : ℕ) : ℝ) * (d : ℝ) ^ 2) *
              (D_seq n k (m + 1 + a) * D_seq n k (m + 2 + a)) :=
            mul_le_mul_of_nonneg_left hD_prod (by positivity)
        _ = _ := by ring
    have hsum_le : ∑ a ∈ Finset.range (l - m), g a ≤ 6 * Psi n k m i 2 := by
      have hpsi0 := Psi_nonneg n k m i 2
      rcases lt_or_ge (l - m) 3 with hN3 | hN3
      · interval_cases (l - m)
        · simp [hpsi0]
        · norm_num [Finset.sum_range_one, g]; linarith
        · norm_num [Finset.sum_range_succ, g]; linarith
      · have hsplit : ∑ a ∈ Finset.range (l - m), g a =
            g 0 + g 1 + ∑ t ∈ Finset.range (l - m - 2), g (t + 2) := by
          obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hN3
          rw [hK, show 3 + K - 2 = K + 1 by omega, show 3 + K = (K + 1) + 2 by omega]
          clear hK
          induction (K + 1) with
          | zero => simp [Finset.sum_range_succ]
          | succ M ih => rw [show M + 1 + 2 = (M + 2) + 1 by omega, Finset.sum_range_succ, ih,
              Finset.sum_range_succ, add_assoc]
        let h : ℕ → ℝ := fun t ↦ g (t + 2)
        have hstep : ∀ t, h (t + 1) ≤ (2 / 9 : ℝ) * h t := fun t ↦ by
          dsimp only [h, g]
          have hpow : (3 : ℝ) ^ (2 * (t + 1 + 2) + 1) = 9 * (3 : ℝ) ^ (2 * (t + 2) + 1) := by
            rw [show 2 * (t + 1 + 2) + 1 = (2 * (t + 2) + 1) + 2 by omega, pow_add]; ring
          have hpoly_r : ((2 * (t + 1 + 2 + 2) * (2 * (t + 1 + 2) + 3) : ℕ) : ℝ) ≤
              2 * ((2 * (t + 2 + 2) * (2 * (t + 2) + 3) : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * (t + 1 + 2 + 2) * (2 * (t + 1 + 2) + 3) ≤
              2 * (2 * (t + 2 + 2) * (2 * (t + 2) + 3)) by nlinarith)
          rw [hpow]
          calc _ ≤ (2 * ((2 * (t + 2 + 2) * (2 * (t + 2) + 3) : ℕ) : ℝ)) /
                  (9 * (3 : ℝ) ^ (2 * (t + 2) + 1)) * Psi n k m i 2 := by gcongr
            _ = _ := by ring
        have hgeom := geom_sum_range_le (by norm_num : (0 : ℝ) ≤ 2 / 9) (by norm_num)
          (fun t ↦ by dsimp only [h, g]; positivity) hstep (l - m - 2)
        have hg0 : g 0 = 4 * Psi n k m i 2 := by norm_num [g]
        have hg1 : g 1 = (10 / 9 : ℝ) * Psi n k m i 2 := by norm_num [g]
        have hg2 : h 0 / (1 - (2 / 9 : ℝ)) = (8 / 27 : ℝ) * Psi n k m i 2 := by
          dsimp only [h, g]; norm_num; ring
        rw [hsplit]
        change g 0 + g 1 + ∑ t ∈ Finset.range (l - m - 2), h t ≤ _
        linarith
    exact (Finset.sum_le_sum fun a _ ↦ hterm_le a).trans hsum_le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Psi_nonneg n k m i 2)

private theorem auxfunc_b_first_sum {n k m i s l : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.Icc (m + 1) l,
        ((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) (s - 1) / D_seq n k j ≤
      6 * Psi n k m i s := by
  by_cases hs2 : s = 2 ∧ 1 ≤ m + 1 - i
  · rw [hs2.1]; exact auxfunc_b_first_sum_s2 hn hk hm hs2.2
  · by_cases hml : m + 1 ≤ l
    · let f : ℕ → ℝ := fun a ↦
        ((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) * Psi n k (m + 1 + a) (i + 1) (s - 1) /
          D_seq n k (m + 1 + a)
      have hstep : ∀ a, f (a + 1) ≤ (2 / 3 : ℝ) * f a := fun a ↦ by
        dsimp only [f]
        have hDa := D_seq_pos hn hk (m + 1 + a)
        have hDb := D_seq_pos hn hk (m + 1 + (a + 1))
        have hpsi : Psi n k (m + 1 + (a + 1)) (i + 1) (s - 1) ≤
            Psi n k (m + 1 + a) (i + 1) (s - 1) := by
          rw [show m + 1 + (a + 1) = (m + 1 + a) + 1 by omega]
          exact lem_bound_auxfunc_a hn hk (by omega)
        have hD3 : 3 * D_seq n k (m + 1 + a) ≤ D_seq n k (m + 1 + (a + 1)) := by
          rw [show m + 1 + (a + 1) = (m + 1 + a) + 1 by omega]
          exact three_mul_D_seq_le n k (by omega)
        have hnum_le : ((2 * (m + 1 + (a + 1) + 1 - i) : ℕ) : ℝ) ≤
            2 * ((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * (m + 1 + (a + 1) + 1 - i) ≤
            2 * (2 * (m + 1 + a + 1 - i)) by omega)
        have hpsi0 := Psi_nonneg n k (m + 1 + a) (i + 1) (s - 1)
        have hpsi1 := Psi_nonneg n k (m + 1 + (a + 1)) (i + 1) (s - 1)
        rw [mul_div_assoc', div_le_div_iff₀ hDb hDa]
        calc _ ≤ (2 * ((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ)) *
                Psi n k (m + 1 + a) (i + 1) (s - 1) * D_seq n k (m + 1 + a) := by gcongr
          _ = 2 / 3 * (((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) *
                Psi n k (m + 1 + a) (i + 1) (s - 1)) * (3 * D_seq n k (m + 1 + a)) := by ring
          _ ≤ _ := by
              have h0 : 0 ≤ 2 / 3 * (((2 * (m + 1 + a + 1 - i) : ℕ) : ℝ) *
                  Psi n k (m + 1 + a) (i + 1) (s - 1)) := by positivity
              gcongr
      have hshift : ∑ j ∈ Finset.Icc (m + 1) l,
            ((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) (s - 1) / D_seq n k j =
          ∑ a ∈ Finset.range (l - m), f a := by
        refine Finset.sum_bij (fun j _ ↦ j - (m + 1)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro a ha
          rw [Finset.mem_range] at ha
          exact ⟨m + 1 + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          dsimp only [f]
          rw [show m + 1 + (j - (m + 1)) = j by omega]
      have hgeom := geom_sum_range_le (f := f) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        (fun a ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Psi_nonneg n k (m + 1 + a) (i + 1) (s - 1))) (D_seq_nonneg n k (m + 1 + a)))
        hstep (l - m)
      have hf0_eq : f 0 / (1 - (2 / 3 : ℝ)) =
          6 * (((m + 1 - i + 1 : ℕ) : ℝ) * Psi n k (m + 1) (i + 1) (s - 1) /
            D_seq n k (m + 1)) := by
        dsimp only [f]; rw [add_zero, show m + 1 + 1 - i = m + 1 - i + 1 by omega]; push_cast; ring
      have hratio := auxfunc_b_first_ratio hn hk hm hs hs2
      have hD1 := D_seq_pos hn hk (m + 1)
      rw [hshift]
      calc ∑ a ∈ Finset.range (l - m), f a ≤ f 0 / (1 - (2 / 3 : ℝ)) := hgeom
        _ = _ := hf0_eq
        _ ≤ 6 * Psi n k m i s := by
            rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 6), div_le_iff₀ hD1]; linarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Psi_nonneg n k m i s)

private theorem auxfunc_b_second_base {n k m i s : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 2 ≤ s) :
    (if i = m + 1 then
      Psi n k (m + 2) (i + 2) (s - 2) / (4 * D_seq n k (m + 2) ^ 2)
    else
      ((m + 1 - i : ℕ) : ℝ) ^ 2 * Psi n k (m + 1) (i + 2) (s - 2) / (4 * D_seq n k (m + 1) ^ 2)) ≤
      2 * Psi n k m i s := by
  have hD1 := D_seq_pos hn hk (m + 1)
  have hD2 := D_seq_pos hn hk (m + 2)
  by_cases him : i = m + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h),
      psi_branch1_eq (by omega) hm (by omega), show m + 1 - i = 0 by omega,
      Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m + 0)]
    simp only [Finset.prod_empty, one_mul]
    rw [show m + 1 + 0 = m + 1 by omega]
    by_cases hs2 : s = 2
    · rw [hs2, Nat.sub_self, Psi_zero, show 2 + i - 1 = m + 2 by omega,
        prod_Icc_succ_bot (by omega), Finset.Icc_self, Finset.prod_singleton,
        div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hD2))]
      have h3D := three_mul_D_seq_le n k (show 1 ≤ m + 1 by omega)
      have h1 : 1 ≤ 8 * (D_seq n k (m + 2) / D_seq n k (m + 1)) := by
        linarith [(le_div_iff₀ hD1).mpr (by linarith : 3 * D_seq n k (m + 1) ≤ D_seq n k (m + 2))]
      calc 1 ≤ 8 * (D_seq n k (m + 2) / D_seq n k (m + 1)) := h1
        _ = 2 * ((D_seq n k (m + 1))⁻¹ * (D_seq n k (m + 2))⁻¹) *
              (4 * D_seq n k (m + 2) ^ 2) := by field_simp [hD1.ne', hD2.ne']; norm_num
    · rw [psi_branch1_eq (by omega) (by omega : i + 2 ≤ m + 2 + 1) (by omega),
        show m + 2 + 1 - (i + 2) = 0 by omega,
        Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.Icc_eq_empty (by omega : ¬ m + 3 ≤ m + 2)]
      simp only [Finset.prod_empty, one_mul]
      rw [show m + 2 + 1 + 0 = m + 3 by omega,
        show s - 2 + (i + 2) - 1 = s + i - 1 by omega,
        prod_Icc_succ_bot (show m + 1 ≤ s + i - 1 by omega) (fun j ↦ (D_seq n k j)⁻¹),
        prod_Icc_succ_bot (show m + 2 ≤ s + i - 1 by omega) (fun j ↦ (D_seq n k j)⁻¹),
        show m + 2 + 1 = m + 3 by omega,
        ← mul_assoc ((D_seq n k (m + 1))⁻¹) ((D_seq n k (m + 2))⁻¹),
        div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hD2))]
      have h1 : 1 ≤ 8 * D_seq n k (m + 2) ^ 2 *
          ((D_seq n k (m + 1))⁻¹ * (D_seq n k (m + 2))⁻¹) := by
        have hge1 : 1 ≤ D_seq n k (m + 2) / D_seq n k (m + 1) :=
          (one_le_div hD1).mpr (D_seq_mono n k (by omega) (by omega))
        calc 1 ≤ 8 * (D_seq n k (m + 2) / D_seq n k (m + 1)) := by linarith
          _ = _ := by field_simp [hD1.ne', hD2.ne']
      calc ∏ j ∈ Finset.Icc (m + 3) (s + i - 1), (D_seq n k j)⁻¹
          = 1 * ∏ j ∈ Finset.Icc (m + 3) (s + i - 1), (D_seq n k j)⁻¹ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1
            (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (D_seq_nonneg n k j))
        _ = 2 * ((D_seq n k (m + 1))⁻¹ * (D_seq n k (m + 2))⁻¹ *
              ∏ j ∈ Finset.Icc (m + 3) (s + i - 1), (D_seq n k j)⁻¹) *
              (4 * D_seq n k (m + 2) ^ 2) := by ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
    let d := m + 1 - i
    have hd1 : 1 ≤ d := by omega
    have hpsi_eq : (d : ℝ) ^ 2 * Psi n k (m + 1) (i + 2) (s - 2) =
        D_seq n k (m + 1) ^ 2 * Psi n k m i s := by
      rcases eq_or_ne s 2 with rfl | hs2
      · simp only [Nat.sub_self, Psi_zero, mul_one]
        rw [psi_branch2_eq (by omega) hm (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨1, rfl⟩ h)]
        simp only [Nat.reduceDiv, show m + 1 - i = d by rfl, show d + 1 - 1 = d by omega,
          Finset.Icc_self, Finset.prod_singleton, mul_one]
        field_simp [hD1.ne']
      · have hd2 : m + 1 + 1 - (i + 2) = d - 1 := by omega
        by_cases hbr : 2 * d < s
        · rw [psi_branch1_eq (by omega) (by omega : i + 2 ≤ m + 1 + 1) (by omega),
            psi_branch1_eq (by omega) hm (by omega), hd2, show m + 1 - i = d by rfl]
          have hnum_top : ∏ t ∈ Finset.Icc 1 d, (t : ℝ) ^ 2 =
              (d : ℝ) ^ 2 * ∏ t ∈ Finset.Icc 1 (d - 1), (t : ℝ) ^ 2 := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
            rw [mul_comm, Nat.cast_add, Nat.cast_sub hd1]; push_cast; ring
          have hD_bot : ∏ j ∈ Finset.Icc (m + 1) (m + d), (D_seq n k j)⁻¹ ^ 2 =
              (D_seq n k (m + 1))⁻¹ ^ 2 * ∏ j ∈ Finset.Icc (m + 2) (m + d), (D_seq n k j)⁻¹ ^ 2 :=
            prod_Icc_succ_bot (by omega) _
          rw [hnum_top, hD_bot, show m + 1 + 1 = m + 2 by omega,
            show m + 1 + (d - 1) = m + d by omega, show m + 2 + (d - 1) = m + 1 + d by omega,
            show s - 2 + (i + 2) - 1 = s + i - 1 by omega]
          field_simp [hD1.ne']
        · rw [psi_branch2_eq (by omega) (by omega : i + 2 ≤ m + 1 + 1) (by omega),
            psi_branch2_eq (by omega) hm (by omega), hd2, show m + 1 - i = d by rfl]
          have hev_iff : Even (s - 2) ↔ Even s := by rw [Nat.even_iff, Nat.even_iff]; omega
          have hnum : ∏ t ∈ Finset.Icc (d + 1 - s / 2) d, (t : ℝ) ^ 2 =
              (d : ℝ) ^ 2 * ∏ t ∈ Finset.Icc (d - 1 + 1 - (s - 2) / 2) (d - 1), (t : ℝ) ^ 2 := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
            rw [show d - 1 + 1 + 1 - s / 2 = d - 1 + 1 - (s - 2) / 2 by omega, mul_comm,
              Nat.cast_add, Nat.cast_sub hd1]
            push_cast; ring
          have hD : ∏ j ∈ Finset.Icc (m + 1) (m + s / 2), (D_seq n k j)⁻¹ ^ 2 =
              (D_seq n k (m + 1))⁻¹ ^ 2 *
                ∏ j ∈ Finset.Icc (m + 1 + 1) (m + 1 + (s - 2) / 2), (D_seq n k j)⁻¹ ^ 2 := by
            rw [prod_Icc_succ_bot (by omega), show m + 1 + (s - 2) / 2 = m + s / 2 by omega]
          have hodd_eq :
              (if Even (s - 2) then (1 : ℝ)
                else ((2 * (m + 1 + 1 - (s - 2) / 2 - (i + 2)) + 1 : ℕ) : ℝ) /
                  D_seq n k (m + 1 + (s - 2) / 2 + 1)) =
              (if Even s then (1 : ℝ)
                else ((2 * (m + 1 - s / 2 - i) + 1 : ℕ) : ℝ) / D_seq n k (m + s / 2 + 1)) := by
            simp only [hev_iff, show m + 1 + 1 - (s - 2) / 2 - (i + 2) = m + 1 - s / 2 - i by omega,
              show m + 1 + (s - 2) / 2 + 1 = m + s / 2 + 1 by omega]
          rw [hnum, hD, hodd_eq]
          field_simp [hD1.ne']
    change ((d : ℝ) ^ 2 * Psi n k (m + 1) (i + 2) (s - 2)) / (4 * D_seq n k (m + 1) ^ 2) ≤ _
    rw [hpsi_eq, div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hD1))]
    nlinarith [Psi_nonneg n k m i s, sq_nonneg (D_seq n k (m + 1))]

private theorem auxfunc_b_second_sum {n k m i s l : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 2 ≤ s) :
    ∑ j ∈ Finset.Icc (m + 1) l,
        ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) ≤
      2 * Psi n k m i s := by
  let start := if i = m + 1 then m + 2 else m + 1
  have hstart_ge : i + 1 ≤ start := by dsimp only [start]; split_ifs <;> omega
  have hterm_zero : i = m + 1 →
      (((m + 1 : ℕ) : ℝ) - (i : ℝ)) ^ 2 * Psi n k (m + 1) (i + 2) (s - 2) /
        (8 * D_seq n k (m + 1) ^ 2) = 0 := fun him ↦ by subst him; push_cast; simp
  by_cases hstart_le : start ≤ l
  · let f : ℕ → ℝ := fun a ↦
      (((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 * Psi n k (start + a) (i + 2) (s - 2) /
        (8 * D_seq n k (start + a) ^ 2)
    have hstep : ∀ a, f (a + 1) ≤ (1 / 2 : ℝ) * f a := fun a ↦ by
      dsimp only [f]
      have hDa := D_seq_pos hn hk (start + a)
      have hDb := D_seq_pos hn hk (start + (a + 1))
      have hpsi : Psi n k (start + (a + 1)) (i + 2) (s - 2) ≤
          Psi n k (start + a) (i + 2) (s - 2) := by
        rw [show start + (a + 1) = (start + a) + 1 by omega]
        exact lem_bound_auxfunc_a hn hk (by omega)
      have hD3 : 3 * D_seq n k (start + a) ≤ D_seq n k (start + (a + 1)) := by
        rw [show start + (a + 1) = (start + a) + 1 by omega]
        exact three_mul_D_seq_le n k (by omega)
      have hD9 : 9 * D_seq n k (start + a) ^ 2 ≤ D_seq n k (start + (a + 1)) ^ 2 := by
        calc 9 * D_seq n k (start + a) ^ 2 = (3 * D_seq n k (start + a)) ^ 2 := by ring
          _ ≤ D_seq n k (start + (a + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hD3 2
      have hnum_le : (((start + (a + 1) : ℕ) : ℝ) - (i : ℝ)) ^ 2 ≤
          4 * (((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 := by
        have h1 : ((start + (a + 1) - i : ℕ) : ℝ) ≤ 2 * ((start + a - i : ℕ) : ℝ) := by
          exact_mod_cast (show start + (a + 1) - i ≤ 2 * (start + a - i) by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h1
        have hpos : (0 : ℝ) ≤ ((start + (a + 1) : ℕ) : ℝ) - (i : ℝ) := by
          have : (i : ℝ) ≤ ((start + (a + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          linarith
        calc (((start + (a + 1) : ℕ) : ℝ) - (i : ℝ)) ^ 2
            ≤ (2 * (((start + a : ℕ) : ℝ) - (i : ℝ))) ^ 2 := pow_le_pow_left₀ hpos h1 2
          _ = 4 * (((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 := by ring
      have hpsi1 := Psi_nonneg n k (start + (a + 1)) (i + 2) (s - 2)
      have hpsi0 := Psi_nonneg n k (start + a) (i + 2) (s - 2)
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hDb))
        (mul_pos (by norm_num) (sq_pos_of_pos hDa))]
      have h0 : 0 ≤ (((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
          Psi n k (start + a) (i + 2) (s - 2) := mul_nonneg (sq_nonneg _) hpsi0
      have h02 : 0 ≤ (1 / 2 : ℝ) * ((((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
          Psi n k (start + a) (i + 2) (s - 2)) := by positivity
      calc (((start + (a + 1) : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
            Psi n k (start + (a + 1)) (i + 2) (s - 2) * (8 * D_seq n k (start + a) ^ 2)
          ≤ (4 * (((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2) *
              Psi n k (start + a) (i + 2) (s - 2) * (8 * D_seq n k (start + a) ^ 2) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((((start + a : ℕ) : ℝ) - (i : ℝ)) ^ 2 *
              Psi n k (start + a) (i + 2) (s - 2)) * (8 * (9 * D_seq n k (start + a) ^ 2)) := by
            nlinarith [sq_nonneg (D_seq n k (start + a))]
        _ ≤ _ := by gcongr
    have hsum_start : ∑ j ∈ Finset.Icc (m + 1) l,
          ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) =
        ∑ a ∈ Finset.range (l + 1 - start), f a := by
      have htrim : ∑ j ∈ Finset.Icc (m + 1) l,
            ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) =
          ∑ j ∈ Finset.Icc start l,
            ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) := by
        by_cases him : i = m + 1
        · rw [show start = m + 2 from ite_eq_left_iff.mpr (fun h ↦ absurd him h),
            sum_Icc_succ_bot (by omega), hterm_zero him, zero_add]
        · rw [show start = m + 1 from ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
      rw [htrim]
      refine Finset.sum_bij (fun j _ ↦ j - start) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro a ha
        rw [Finset.mem_range] at ha
        exact ⟨start + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        dsimp only [f]
        rw [show start + (j - start) = j by omega]
    have hgeom := geom_sum_range_le (f := f) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (fun a ↦ div_nonneg (mul_nonneg (sq_nonneg _)
        (Psi_nonneg n k (start + a) (i + 2) (s - 2)))
        (mul_nonneg (by norm_num) (sq_nonneg (D_seq n k (start + a)))))
      hstep (l + 1 - start)
    have hbase := auxfunc_b_second_base hn hk hm hs
    have hf0_eq : f 0 / (1 - (1 / 2 : ℝ)) =
        if i = m + 1 then Psi n k (m + 2) (i + 2) (s - 2) / (4 * D_seq n k (m + 2) ^ 2)
        else ((m + 1 - i : ℕ) : ℝ) ^ 2 * Psi n k (m + 1) (i + 2) (s - 2) /
          (4 * D_seq n k (m + 1) ^ 2) := by
      dsimp only [f]; rw [add_zero]
      by_cases him : i = m + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h),
          show start = m + 2 from ite_eq_left_iff.mpr (fun h ↦ absurd him h), him,
          show ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 by push_cast; ring]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him),
          show start = m + 1 from ite_eq_right_iff.mpr (fun h ↦ absurd h him),
          ← Nat.cast_sub (by omega : i ≤ m + 1)]
        ring
    rw [hsum_start]
    exact hgeom.trans (hf0_eq ▸ hbase)
  · by_cases him : i = m + 1
    · by_cases hml : m + 1 ≤ l
      · have hst : start = m + 2 := ite_eq_left_iff.mpr (fun h ↦ absurd him h)
        have heq : l = m + 1 := by omega
        subst heq
        rw [Finset.Icc_self, Finset.sum_singleton, hterm_zero him]
        exact mul_nonneg (by norm_num) (Psi_nonneg n k m i s)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact mul_nonneg (by norm_num) (Psi_nonneg n k m i s)
    · have hst : start = m + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h him)
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Psi_nonneg n k m i s)

/-- **Lemma `\label{lem:bound:auxfunc}` (b)** (Appendix B): geometric bound on the transition sum
for `m ≥ i - 1` and `s ≥ 1`. -/
theorem lem_bound_auxfunc_b {n k m i s l : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hm : i ≤ m + 1) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.Icc (m + 1) l,
        (((2 * (j + 1 - i) : ℕ) : ℝ) * Psi n k j (i + 1) (s - 1) / D_seq n k j +
          if 2 ≤ s then ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2))
          else 0) ≤
      8 * Psi n k m i s := by
  rw [Finset.sum_add_distrib]
  have h1 := auxfunc_b_first_sum hn hk hm hs (l := l)
  by_cases hs2 : 2 ≤ s
  · have hite : ∑ j ∈ Finset.Icc (m + 1) l, (if 2 ≤ s then
        ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) else 0) =
        ∑ j ∈ Finset.Icc (m + 1) l,
          ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) :=
      Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs2 h)
    rw [hite]
    linarith [auxfunc_b_second_sum hn hk hm hs2 (l := l)]
  · have hite : ∑ j ∈ Finset.Icc (m + 1) l, (if 2 ≤ s then
        ((j - i : ℝ) ^ 2 * Psi n k j (i + 2) (s - 2) / (8 * D_seq n k j ^ 2)) else 0) = 0 :=
      (Finset.sum_congr rfl fun _ _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hs2)).trans
        Finset.sum_const_zero
    rw [hite, add_zero]
    linarith [Psi_nonneg n k m i s]

end AuxFuncLemmas

end Papers.arxiv_2406_13341
