module

/- Source paper attribution (adapted work):
   Adapted from: Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek,
   "Explicit inverse of symmetric, tridiagonal near Toeplitz matrices with
   strictly diagonally dominant Toeplitz part", arXiv:2406.01035 (v1),
   https://arxiv.org/abs/2406.01035. Copyright (c) 2024 Bakytzhan Kurmanbek,
   Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2406_01035.Gamma
public import Papers.arxiv_2406_01035.NearToeplitz

/-!
# Explicit Inverse, Critical Thresholds, Compact Form, and Row Sums of Near-Toeplitz Matrices

For a symmetric tridiagonal Toeplitz matrix `T_n = tridiag(-1, b, -1)` with `|b| > 2` and its
corner-perturbed near-Toeplitz counterpart `T̃_n` with corner diagonal entries `bt`, this module
establishes:

1. The closed-form `(i, j)`-entry formula for `T_n⁻¹` in terms of `Matrix.tridiagGamma`, boundary
   row/column specializations, and alternating-sign diagonal parity relations for `b < -2`.
2. The critical corner thresholds `Matrix.nearToeplitzCritOne` and `Matrix.nearToeplitzCritTwo`,
   the exact capacitance determinant formula in terms of `γ`-sequences, the sharp nonsingularity
   criterion `bt ≠ bt₁ ∧ bt ≠ bt₂`, and the ordering `0 ≤ bt₂ < r₂ < bt₁ ≤ 2 / b < 1` for
   `3 ≤ n` and `2 < b` (together with the reflected `(-1, 0]` bounds for `b < -2`).
3. The Sherman–Morrison difference-of-products expansion and compact rank-one-like factored entry
   formula for `T̃_n⁻¹` on the lower triangle `j ≤ i`.
4. Exact closed-form row-sum formulas for `T_n⁻¹` and `T̃_n⁻¹` across both strictly diagonally
   dominant regimes `b > 2` and `b < -2`.

## Main declarations

* **Toeplitz inverse**: `Matrix.isUnit_toeplitzTridiag_of_abs`,
  `Matrix.toeplitzTridiag_inv_apply_of_le`, `Matrix.toeplitzTridiag_inv_apply`,
  `Matrix.toeplitzTridiag_inv_first_col`, `Matrix.toeplitzTridiag_inv_last_row`,
  `Matrix.toeplitzTridiag_inv_last_last`, `Matrix.toeplitzTridiag_inv_last_first`,
  `Matrix.toeplitzTridiag_inv_apply_neg_of_le`.
* **Critical corner thresholds and nonsingularity**:
  `Matrix.nearToeplitzCritOne`, `Matrix.nearToeplitzCritTwo`,
  `Matrix.nearToeplitzDelta_eq_gamma_div`,
  `Matrix.isUnit_nearToeplitzTridiag_iff_ne_crit`,
  `Matrix.isUnit_nearToeplitzTridiag_of_ne_crit_pos`,
  `Matrix.nearToeplitzCrit_bounds`, `Matrix.nearToeplitzCrit_lt_one_bounds`,
  `Matrix.nearToeplitzCritTwo_three`,
  `Matrix.isUnit_nearToeplitzTridiag_iff_ne_crit_neg`,
  `Matrix.not_isUnit_nearToeplitzTridiag_three_three_zero`,
  `Matrix.not_isUnit_nearToeplitzTridiag_of_eq_crit_neg`,
  `Matrix.not_isUnit_nearToeplitzTridiag_three_neg_three_zero`.
* **Compact inverse formulas**: `Matrix.nearToeplitzCompactConst`, `Matrix.nearToeplitzNormK`,
  `Matrix.nearToeplitzTridiag_inv_apply_eq_sub_sum`,
  `Matrix.nearToeplitzTridiag_inv_apply_compact_of_abs`,
  `Matrix.nearToeplitzTridiag_inv_apply_compact`.
* **Exact row sums**: `Matrix.sum_toeplitzTridiag_inv_row`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_of_abs`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_pos`,
  `Matrix.sum_nearToeplitzTridiag_inv_row_neg`.

## Source correspondence

* `arXiv:2406.01035v1`:
  - Section 2, Eq. `\label{eq:invTij}`: `Matrix.toeplitzTridiag_inv_apply_of_le`,
    `Matrix.toeplitzTridiag_inv_apply`
  - Section 3, Lemma `\label{lem:invertTt}`: `Matrix.nearToeplitzCritOne`,
    `Matrix.nearToeplitzCritTwo`, `Matrix.isUnit_nearToeplitzTridiag_iff_ne_crit_pos`,
    `Matrix.nearToeplitzCrit_lt_one_bounds`
  - Section 3, Lemma `\label{lem:compact_t}` and Appendix B (`\label{F}`, `\label{eq2_wtt_init}`,
    `\label{eq2_wtt}`): `Matrix.nearToeplitzTridiag_inv_apply_eq_sub_sum`,
    `Matrix.nearToeplitzTridiag_inv_apply_compact`
  - Section 3.2, Eqs. `\label{12}` and `\label{eq:rowsum1}`:
    `Matrix.sum_toeplitzTridiag_inv_row`, `Matrix.sum_nearToeplitzTridiag_inv_row_pos`
  - Section 4 (`\label{sec:b<-2}`), `T_n⁻¹` parity, Nonsingularity lemma, and Row Sums theorem:
    `Matrix.toeplitzTridiag_inv_apply_neg_of_le`,
    `Matrix.isUnit_nearToeplitzTridiag_iff_ne_crit_neg`,
    `Matrix.sum_nearToeplitzTridiag_inv_row_neg`
-/

@[expose] public section

namespace Papers.arxiv_2406_01035

open Matrix
open scoped Matrix

/-! ### 1. Exact Inverse of the Toeplitz Part `T_n` (`|b| > 2`) -/

private lemma sqrt_sq_sub_four_ne_zero {b : ℝ} (hb : 2 < |b|) : √(b ^ 2 - 4) ≠ 0 := by
  rw [← tridiagGamma_one]
  exact tridiagGamma_ne_zero hb le_rfl

private lemma b_sub_two_ne_zero_of_abs {b : ℝ} (hb : 2 < |b|) : b - 2 ≠ 0 := by
  intro h
  have hb2 : b = 2 := sub_eq_zero.1 h
  subst hb2
  norm_num at hb

/-- For any `n : ℕ` and `2 < |b|`, the symmetric Toeplitz tridiagonal matrix
`Matrix.toeplitzTridiag n b` is invertible. -/
theorem isUnit_toeplitzTridiag_of_abs (n : ℕ) {b : ℝ} (hb : 2 < |b|) :
    IsUnit (toeplitzTridiag n b) := by
  rcases lt_abs.1 hb with hb_pos | hb_neg
  · exact isUnit_toeplitzTridiag_of_two_lt n hb_pos
  · exact isUnit_toeplitzTridiag_of_lt_neg_two n (by linarith)

private noncomputable def toeplitzInvCand (n : ℕ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j ≤ i then
      tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
        (√(b ^ 2 - 4) * tridiagGamma b (n + 1))
    else
      tridiagGamma b (i.1 + 1) * tridiagGamma b (n - j.1) /
        (√(b ^ 2 - 4) * tridiagGamma b (n + 1))

private noncomputable def toeplitzGreenSeq (n : ℕ) (b : ℝ) (j : Fin n) (r : ℕ) : ℝ :=
  if r ≤ j.1 + 1 then
    tridiagGamma b r * tridiagGamma b (n - j.1)
  else
    tridiagGamma b (j.1 + 1) * tridiagGamma b (n + 1 - r)

private lemma toeplitzGreenSeq_of_ge {n : ℕ} (b : ℝ) (j : Fin n) {r : ℕ} (hr : j.1 + 1 ≤ r) :
    toeplitzGreenSeq n b j r = tridiagGamma b (j.1 + 1) * tridiagGamma b (n + 1 - r) := by
  rw [toeplitzGreenSeq]
  split_ifs with hle
  · have heq : r = j.1 + 1 := le_antisymm hle hr
    subst heq
    have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
    rw [hsub]
  · rfl

private lemma toeplitzInvCand_eq_greenSeq (n : ℕ) (b : ℝ) (k j : Fin n) :
    toeplitzInvCand n b k j =
      toeplitzGreenSeq n b j (k.1 + 1) / (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) := by
  rw [toeplitzInvCand, Matrix.of_apply]
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk, toeplitzGreenSeq_of_ge b j (Nat.add_le_add_right hjk 1)]
    have hsub : n + 1 - (k.1 + 1) = n - k.1 := by omega
    rw [hsub]
  · have hkj : k.1 + 1 ≤ j.1 + 1 := by
      have hlt : k < j := lt_of_not_ge hjk
      exact Nat.add_le_add_right hlt.le 1
    rw [ite_eq_right hjk, toeplitzGreenSeq, ite_eq_left hkj]

private lemma mul_toeplitzTridiag_seq {n : ℕ} (b : ℝ) {φ : ℕ → ℝ} (h0 : φ 0 = 0)
    (hn1 : φ (n + 1) = 0) (i : Fin n) :
    (∑ k : Fin n, toeplitzTridiag n b i k * φ (k.1 + 1)) =
      b * φ (i.1 + 1) - φ i.1 - φ (i.1 + 2) := by
  have hdecomp : ∀ k : Fin n,
      toeplitzTridiag n b i k =
        (if i = k then b else 0) - (if k.1 + 1 = i.1 then 1 else 0) -
          (if i.1 + 1 = k.1 then 1 else 0) := by
    intro k
    rw [toeplitzTridiag_apply]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [ite_eq_right hik, ite_eq_right hik]
      by_cases h1 : i.1 + 1 = k.1
      · have h2 : ¬(k.1 + 1 = i.1) := by omega
        simp [h1, h2]
      · by_cases h2 : k.1 + 1 = i.1
        · simp [h1, h2]
        · simp [h1, h2]
  simp only [hdecomp, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hs1 : (∑ k : Fin n, if k.1 + 1 = i.1 then φ (k.1 + 1) else 0) = φ i.1 := by
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · rw [hi0, h0]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      · intro k _ hk
        exact ite_eq_right fun h ↦ hk (Fin.ext (by dsimp; omega))
      · simp
  have hs2 : (∑ k : Fin n, if i.1 + 1 = k.1 then φ (k.1 + 1) else 0) = φ (i.1 + 2) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hin | hin
    · have hi2 : i.1 + 2 = n + 1 := by omega
      rw [hi2, hn1]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hin⟩]
      · simp
      · intro k _ hk
        exact ite_eq_right fun h ↦ hk (Fin.ext h.symm)
      · simp
  rw [hs1, hs2]

private lemma toeplitzTridiag_mul_invCand {n : ℕ} {b : ℝ} (hb : 2 < |b|) :
    toeplitzTridiag n b * toeplitzInvCand n b = 1 := by
  have habs : 2 ≤ |b| := hb.le
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := sqrt_sq_sub_four_ne_zero hb
  have hgn_ne : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (Nat.le_add_left 1 n)
  have hden_ne : √(b ^ 2 - 4) * tridiagGamma b (n + 1) ≠ 0 := mul_ne_zero hs_ne hgn_ne
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [toeplitzInvCand_eq_greenSeq, ← mul_div_assoc, ← Finset.sum_div]
  have hg0 : toeplitzGreenSeq n b j 0 = 0 := by
    rw [toeplitzGreenSeq, ite_eq_left (Nat.zero_le _), tridiagGamma_zero, zero_mul]
  have hgn1 : toeplitzGreenSeq n b j (n + 1) = 0 := by
    rw [toeplitzGreenSeq_of_ge b j (by omega : j.1 + 1 ≤ n + 1), Nat.sub_self, tridiagGamma_zero,
      mul_zero]
  rw [mul_toeplitzTridiag_seq b hg0 hgn1 i]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_ne : i ≠ j := hij.ne
    rw [ite_eq_right hij_ne]
    have h0 : i.1 ≤ j.1 + 1 := by omega
    have h1 : i.1 + 1 ≤ j.1 + 1 := by omega
    have h2 : i.1 + 2 ≤ j.1 + 1 := by omega
    rw [toeplitzGreenSeq, ite_eq_left h1, toeplitzGreenSeq, ite_eq_left h0, toeplitzGreenSeq,
      ite_eq_left h2]
    have hrec := tridiagGamma_add_two habs i.1
    have hnum : b * (tridiagGamma b (i.1 + 1) * tridiagGamma b (n - j.1)) -
        tridiagGamma b i.1 * tridiagGamma b (n - j.1) -
        tridiagGamma b (i.1 + 2) * tridiagGamma b (n - j.1) = 0 := by
      linear_combination -tridiagGamma b (n - j.1) * hrec
    rw [hnum, zero_div]
  · rw [ite_eq_left rfl]
    have h0 : i.1 ≤ i.1 + 1 := by omega
    have h1 : i.1 + 1 ≤ i.1 + 1 := le_rfl
    have h2 : i.1 + 1 ≤ i.1 + 2 := by omega
    rw [toeplitzGreenSeq, ite_eq_left h1, toeplitzGreenSeq, ite_eq_left h0,
      toeplitzGreenSeq_of_ge b i h2]
    have hsub2 : n + 1 - (i.1 + 2) = n - 1 - i.1 := by omega
    rw [hsub2]
    have hrec := tridiagGamma_add_two habs (n - 1 - i.1)
    have hr1 : n - 1 - i.1 + 2 = n + 1 - i.1 := by omega
    have hr2 : n - 1 - i.1 + 1 = n - i.1 := by omega
    rw [hr1, hr2] at hrec
    have hcat := tridiagGamma_mul_sub_mul_of_abs habs i.isLt.le
    have hnum : b * (tridiagGamma b (i.1 + 1) * tridiagGamma b (n - i.1)) -
        tridiagGamma b i.1 * tridiagGamma b (n - i.1) -
        tridiagGamma b (i.1 + 1) * tridiagGamma b (n - 1 - i.1) =
        √(b ^ 2 - 4) * tridiagGamma b (n + 1) := by
      rw [← tridiagGamma_one]
      linear_combination -tridiagGamma b (i.1 + 1) * hrec + hcat
    rw [hnum, div_self hden_ne]
  · have hij_ne : i ≠ j := hji.ne'
    rw [ite_eq_right hij_ne]
    have h0 : j.1 + 1 ≤ i.1 := by exact hji
    have h1 : j.1 + 1 ≤ i.1 + 1 := by omega
    have h2 : j.1 + 1 ≤ i.1 + 2 := by omega
    rw [toeplitzGreenSeq_of_ge b j h1, toeplitzGreenSeq_of_ge b j h0,
      toeplitzGreenSeq_of_ge b j h2]
    have hs1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
    have hs2 : n + 1 - (i.1 + 2) = n - 1 - i.1 := by omega
    rw [hs1, hs2]
    have hrec := tridiagGamma_add_two habs (n - 1 - i.1)
    have hr1 : n - 1 - i.1 + 2 = n + 1 - i.1 := by omega
    have hr2 : n - 1 - i.1 + 1 = n - i.1 := by omega
    rw [hr1, hr2] at hrec
    have hnum : b * (tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1)) -
        tridiagGamma b (j.1 + 1) * tridiagGamma b (n + 1 - i.1) -
        tridiagGamma b (j.1 + 1) * tridiagGamma b (n - 1 - i.1) = 0 := by
      linear_combination -tridiagGamma b (j.1 + 1) * hrec
    rw [hnum, zero_div]

/-- Exact `(i, j)`-entry formula for `(Matrix.toeplitzTridiag n b)⁻¹` when `2 < |b|`. -/
theorem toeplitzTridiag_inv_apply {n : ℕ} {b : ℝ} (hb : 2 < |b|) (i j : Fin n) :
    (toeplitzTridiag n b)⁻¹ i j =
      if j ≤ i then
        tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
          (√(b ^ 2 - 4) * tridiagGamma b (n + 1))
      else
        tridiagGamma b (i.1 + 1) * tridiagGamma b (n - j.1) /
          (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) := by
  have hinv : (toeplitzTridiag n b)⁻¹ = toeplitzInvCand n b :=
    inv_eq_right_inv (toeplitzTridiag_mul_invCand hb)
  rw [hinv, toeplitzInvCand, Matrix.of_apply]

/-- Lower-triangular (`j ≤ i`) `(i, j)`-entry formula for `(Matrix.toeplitzTridiag n b)⁻¹` when
`2 < |b|`. -/
theorem toeplitzTridiag_inv_apply_of_le {n : ℕ} {b : ℝ} (hb : 2 < |b|) {i j : Fin n}
    (hji : j ≤ i) :
    (toeplitzTridiag n b)⁻¹ i j =
      tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
        (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) := by
  rw [toeplitzTridiag_inv_apply hb i j, ite_eq_left hji]

/-- Lower-triangular (`j ≤ i`) `(i, j)`-entry formula for `(Matrix.toeplitzTridiag n b)⁻¹`
specialized to `2 < b`. -/
theorem toeplitzTridiag_inv_apply_of_le_pos {n : ℕ} {b : ℝ} (hb : 2 < b) {i j : Fin n}
    (hji : j ≤ i) :
    (toeplitzTridiag n b)⁻¹ i j =
      tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
        (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) :=
  toeplitzTridiag_inv_apply_of_le (by linarith [le_abs_self b]) hji

/-- Exact `(i, j)`-entry formula for `(Matrix.toeplitzTridiag n b)⁻¹` specialized to `2 < b`. -/
theorem toeplitzTridiag_inv_apply_pos {n : ℕ} {b : ℝ} (hb : 2 < b) (i j : Fin n) :
    (toeplitzTridiag n b)⁻¹ i j =
      if j ≤ i then
        tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
          (√(b ^ 2 - 4) * tridiagGamma b (n + 1))
      else
        tridiagGamma b (i.1 + 1) * tridiagGamma b (n - j.1) /
          (√(b ^ 2 - 4) * tridiagGamma b (n + 1)) :=
  toeplitzTridiag_inv_apply (by linarith [le_abs_self b]) i j

/-- First-column entry `(T_n⁻¹)_{i, 0} = γ_{n - i} / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_first_col {n : ℕ} {b : ℝ} (hb : 2 < |b|) (i : Fin n) {h0 : 0 < n} :
    (toeplitzTridiag n b)⁻¹ i ⟨0, h0⟩ = tridiagGamma b (n - i.1) / tridiagGamma b (n + 1) := by
  have hle : (⟨0, h0⟩ : Fin n) ≤ i := Nat.zero_le i.1
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := sqrt_sq_sub_four_ne_zero hb
  rw [toeplitzTridiag_inv_apply_of_le hb hle]
  simp only [zero_add, tridiagGamma_one]
  rw [mul_div_mul_left _ _ hs_ne]

/-- First-row entry `(T_n⁻¹)_{0, j} = γ_{n - j} / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_first_row {n : ℕ} {b : ℝ} (hb : 2 < |b|) (j : Fin n) {h0 : 0 < n} :
    (toeplitzTridiag n b)⁻¹ ⟨0, h0⟩ j = tridiagGamma b (n - j.1) / tridiagGamma b (n + 1) := by
  rw [IsSymm.inv_apply (isSymm_toeplitzTridiag n b) ⟨0, h0⟩ j, toeplitzTridiag_inv_first_col hb j]

/-- Last-row entry `(T_n⁻¹)_{n - 1, j} = γ_{j + 1} / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_last_row {n : ℕ} {b : ℝ} (hb : 2 < |b|) (j : Fin n)
    {hlast : n - 1 < n} :
    (toeplitzTridiag n b)⁻¹ ⟨n - 1, hlast⟩ j =
      tridiagGamma b (j.1 + 1) / tridiagGamma b (n + 1) := by
  have hle : j ≤ (⟨n - 1, hlast⟩ : Fin n) := Nat.le_sub_one_of_lt j.isLt
  have hs_ne : √(b ^ 2 - 4) ≠ 0 := sqrt_sq_sub_four_ne_zero hb
  have hsub : n - (n - 1) = 1 := by have := j.isLt; omega
  rw [toeplitzTridiag_inv_apply_of_le hb hle]
  dsimp only
  rw [hsub, tridiagGamma_one, mul_comm, mul_div_mul_left _ _ hs_ne]

/-- Last-column entry `(T_n⁻¹)_{i, n - 1} = γ_{i + 1} / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_last_col {n : ℕ} {b : ℝ} (hb : 2 < |b|) (i : Fin n)
    {hlast : n - 1 < n} :
    (toeplitzTridiag n b)⁻¹ i ⟨n - 1, hlast⟩ =
      tridiagGamma b (i.1 + 1) / tridiagGamma b (n + 1) := by
  rw [IsSymm.inv_apply (isSymm_toeplitzTridiag n b) i ⟨n - 1, hlast⟩,
    toeplitzTridiag_inv_last_row hb i]

/-- Bottom-right corner `(T_n⁻¹)_{n - 1, n - 1} = γ_n / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_last_last {n : ℕ} {b : ℝ} (hb : 2 < |b|) {hlast₁ hlast₂ : n - 1 < n} :
    (toeplitzTridiag n b)⁻¹ ⟨n - 1, hlast₁⟩ ⟨n - 1, hlast₂⟩ =
      tridiagGamma b n / tridiagGamma b (n + 1) := by
  rw [toeplitzTridiag_inv_last_row hb ⟨n - 1, hlast₂⟩]
  have hn1 : n - 1 + 1 = n := by omega
  dsimp only
  rw [hn1]

/-- Bottom-left corner `(T_n⁻¹)_{n - 1, 0} = γ_1 / γ_{n + 1}` for `2 < |b|`. -/
theorem toeplitzTridiag_inv_last_first {n : ℕ} {b : ℝ} (hb : 2 < |b|) {hlast : n - 1 < n}
    {h0 : 0 < n} :
    (toeplitzTridiag n b)⁻¹ ⟨n - 1, hlast⟩ ⟨0, h0⟩ =
      tridiagGamma b 1 / tridiagGamma b (n + 1) := by
  simpa only [zero_add] using toeplitzTridiag_inv_last_row hb ⟨0, h0⟩ (hlast := hlast)

/-- Diagonal-parity relation `(T_n(b)⁻¹)_{i, j} = (-1)^(i - j + 1) (T_n(-b)⁻¹)_{i, j}` for
`b < -2` and `j ≤ i`. -/
theorem toeplitzTridiag_inv_apply_neg_of_le {n : ℕ} {b : ℝ} (hb : b < -2) {i j : Fin n}
    (hji : j ≤ i) :
    (toeplitzTridiag n b)⁻¹ i j =
      (-1 : ℝ) ^ (i.1 - j.1 + 1) * (toeplitzTridiag n (-b))⁻¹ i j := by
  have hb_abs : 2 < |b| := lt_abs.2 (Or.inr (by linarith))
  have hnb_abs : 2 < |-b| := by simpa only [abs_neg] using hb_abs
  rw [toeplitzTridiag_inv_apply_of_le hb_abs hji, toeplitzTridiag_inv_apply_of_le hnb_abs hji,
    tridiagGamma_eq_neg_one_pow_mul_neg b (j.1 + 1),
    tridiagGamma_eq_neg_one_pow_mul_neg b (n - i.1),
    tridiagGamma_eq_neg_one_pow_mul_neg b (n + 1), neg_sq]
  have hjle : j.1 ≤ i.1 := hji
  have hi_lt : i.1 < n := i.isLt
  have hpow : (-1 : ℝ) ^ (j.1 + 1 + 1) * (-1 : ℝ) ^ (n - i.1 + 1) =
      (-1 : ℝ) ^ (i.1 - j.1 + 1) * (-1 : ℝ) ^ (n + 1 + 1) := by
    have heq : (j.1 + 1 + 1) + (n - i.1 + 1) + 2 * (i.1 - j.1) =
        (i.1 - j.1 + 1) + (n + 1 + 1) := by omega
    have h1 : (-1 : ℝ) ^ ((j.1 + 1 + 1) + (n - i.1 + 1) + 2 * (i.1 - j.1)) =
        (-1 : ℝ) ^ (j.1 + 1 + 1) * (-1 : ℝ) ^ (n - i.1 + 1) := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    rw [← h1, heq, pow_add]
  have hsign_ne : (-1 : ℝ) ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (-1 : ℝ) ^ (j.1 + 1 + 1) * tridiagGamma (-b) (j.1 + 1) *
        ((-1 : ℝ) ^ (n - i.1 + 1) * tridiagGamma (-b) (n - i.1)) /
        (√(b ^ 2 - 4) * ((-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma (-b) (n + 1))) =
      ((-1 : ℝ) ^ (j.1 + 1 + 1) * (-1 : ℝ) ^ (n - i.1 + 1)) *
        (tridiagGamma (-b) (j.1 + 1) * tridiagGamma (-b) (n - i.1)) /
        ((-1 : ℝ) ^ (n + 1 + 1) * (√(b ^ 2 - 4) * tridiagGamma (-b) (n + 1))) := by ring
    _ = (-1 : ℝ) ^ (i.1 - j.1 + 1) * (-1 : ℝ) ^ (n + 1 + 1) *
        (tridiagGamma (-b) (j.1 + 1) * tridiagGamma (-b) (n - i.1)) /
        ((-1 : ℝ) ^ (n + 1 + 1) * (√(b ^ 2 - 4) * tridiagGamma (-b) (n + 1))) := by rw [hpow]
    _ = (-1 : ℝ) ^ (i.1 - j.1 + 1) *
        (tridiagGamma (-b) (j.1 + 1) * tridiagGamma (-b) (n - i.1) /
          (√(b ^ 2 - 4) * tridiagGamma (-b) (n + 1))) := by
      rw [mul_assoc ((-1 : ℝ) ^ (i.1 - j.1 + 1)), mul_div_assoc,
        mul_div_mul_left _ _ hsign_ne]

/-- On even subdiagonals (`Even (i.1 - j.1)`, `j ≤ i`) with `b < -2`,
`(T_n(b)⁻¹)_{i, j} = -(T_n(-b)⁻¹)_{i, j}`. -/
theorem toeplitzTridiag_inv_apply_neg_of_le_of_even {n : ℕ} {b : ℝ} (hb : b < -2) {i j : Fin n}
    (hji : j ≤ i) (heven : Even (i.1 - j.1)) :
    (toeplitzTridiag n b)⁻¹ i j = -(toeplitzTridiag n (-b))⁻¹ i j := by
  rw [toeplitzTridiag_inv_apply_neg_of_le hb hji, (heven.add_one).neg_one_pow, neg_one_mul]

/-- On odd subdiagonals (`Odd (i.1 - j.1)`, `j ≤ i`) with `b < -2`,
`(T_n(b)⁻¹)_{i, j} = (T_n(-b)⁻¹)_{i, j}`. -/
theorem toeplitzTridiag_inv_apply_neg_of_le_of_odd {n : ℕ} {b : ℝ} (hb : b < -2) {i j : Fin n}
    (hji : j ≤ i) (hodd : Odd (i.1 - j.1)) :
    (toeplitzTridiag n b)⁻¹ i j = (toeplitzTridiag n (-b))⁻¹ i j := by
  rw [toeplitzTridiag_inv_apply_neg_of_le hb hji, (hodd.add_odd odd_one).neg_one_pow, one_mul]

/-! ### 2. Critical Corner Thresholds, Nonsingularity, and Errata Counterexamples -/

/-- First critical corner parameter `bt₁ = b - γ_{n+1} / (γ_n + γ_1)`. -/
noncomputable def nearToeplitzCritOne (n : ℕ) (b : ℝ) : ℝ :=
  b - tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1)

/-- Definitional expansion of `Matrix.nearToeplitzCritOne`. -/
theorem nearToeplitzCritOne_def (n : ℕ) (b : ℝ) :
    nearToeplitzCritOne n b =
      b - tridiagGamma b (n + 1) / (tridiagGamma b n + tridiagGamma b 1) := rfl

/-- Second critical corner parameter `bt₂ = b - γ_{n+1} / (γ_n - γ_1)`. -/
noncomputable def nearToeplitzCritTwo (n : ℕ) (b : ℝ) : ℝ :=
  b - tridiagGamma b (n + 1) / (tridiagGamma b n - tridiagGamma b 1)

/-- Definitional expansion of `Matrix.nearToeplitzCritTwo`. -/
theorem nearToeplitzCritTwo_def (n : ℕ) (b : ℝ) :
    nearToeplitzCritTwo n b =
      b - tridiagGamma b (n + 1) / (tridiagGamma b n - tridiagGamma b 1) := rfl

/-- Capacitance entry `m_{0, 0} = (γ_{n+1} + (bt - b) γ_n) / γ_{n+1}` for `2 ≤ n` and `2 < |b|`. -/
theorem nearToeplitzCapacitance_zero_zero_eq_gamma {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|)
    (bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 0 =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) / tridiagGamma b (n + 1) := by
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  rw [nearToeplitzCapacitance_zero_zero hn, toeplitzTridiag_inv_last_last hb]
  field_simp [hgn1]

/-- Capacitance entry `m_{0, 1} = (bt - b) γ_1 / γ_{n+1}` for `2 ≤ n` and `2 < |b|`. -/
theorem nearToeplitzCapacitance_zero_one_eq_gamma {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|)
    (bt : ℝ) :
    nearToeplitzCapacitance n b bt 0 1 =
      (bt - b) * tridiagGamma b 1 / tridiagGamma b (n + 1) := by
  rw [nearToeplitzCapacitance_zero_one hn, toeplitzTridiag_inv_last_first hb, mul_div_assoc]

/-- Exact formula `Δ = ((γ_{n+1} + (bt - b) γ_n)^2 - ((bt - b) γ_1)^2) / γ_{n+1}^2` for the
capacitance determinant when `2 ≤ n` and `2 < |b|`. -/
theorem nearToeplitzDelta_eq_gamma_div {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|) (bt : ℝ) :
    nearToeplitzDelta n b bt =
      ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          ((bt - b) * tridiagGamma b 1) ^ 2) /
        tridiagGamma b (n + 1) ^ 2 := by
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  rw [nearToeplitzDelta_eq_sq_sub_sq hn, toeplitzTridiag_inv_last_last hb,
    toeplitzTridiag_inv_last_first hb]
  field_simp [hgn1]

private lemma tridiagGamma_add_one_ne_zero {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|) :
    tridiagGamma b n + tridiagGamma b 1 ≠ 0 := by
  rcases lt_abs.1 hb with hb_pos | hb_neg
  · exact (add_pos (tridiagGamma_pos hb_pos (by omega)) (tridiagGamma_pos hb_pos le_rfl)).ne'
  · rw [tridiagGamma_eq_neg_one_pow_mul_neg b n, tridiagGamma_eq_neg_one_pow_mul_neg b 1]
    have hlt : tridiagGamma (-b) 1 < tridiagGamma (-b) n :=
      strictMono_tridiagGamma hb_neg (by omega)
    have h1_pos : 0 < tridiagGamma (-b) 1 := tridiagGamma_pos hb_neg le_rfl
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [he.neg_one_pow]; norm_num; linarith
    · rw [ho.neg_one_pow]; norm_num; linarith

private lemma tridiagGamma_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|) :
    tridiagGamma b n - tridiagGamma b 1 ≠ 0 := by
  rcases lt_abs.1 hb with hb_pos | hb_neg
  · have hlt : tridiagGamma b 1 < tridiagGamma b n := strictMono_tridiagGamma hb_pos (by omega)
    linarith
  · rw [tridiagGamma_eq_neg_one_pow_mul_neg b n, tridiagGamma_eq_neg_one_pow_mul_neg b 1]
    have hlt : tridiagGamma (-b) 1 < tridiagGamma (-b) n :=
      strictMono_tridiagGamma hb_neg (by omega)
    have h1_pos : 0 < tridiagGamma (-b) 1 := tridiagGamma_pos hb_neg le_rfl
    rcases Nat.even_or_odd (n + 1) with he | ho
    · rw [he.neg_one_pow]; norm_num; linarith
    · rw [ho.neg_one_pow]; norm_num; linarith

private lemma nearToeplitz_denom_factor {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 2 < |b|) (bt : ℝ) :
    (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        ((bt - b) * tridiagGamma b 1) ^ 2 =
      (tridiagGamma b n + tridiagGamma b 1) * (bt - nearToeplitzCritOne n b) *
        ((tridiagGamma b n - tridiagGamma b 1) * (bt - nearToeplitzCritTwo n b)) := by
  have hadd_ne : tridiagGamma b n + tridiagGamma b 1 ≠ 0 := tridiagGamma_add_one_ne_zero hn hb
  have hsub_ne : tridiagGamma b n - tridiagGamma b 1 ≠ 0 := tridiagGamma_sub_one_ne_zero hn hb
  have hf1 : (tridiagGamma b n + tridiagGamma b 1) * (bt - nearToeplitzCritOne n b) =
      tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) := by
    rw [nearToeplitzCritOne_def]
    field_simp [hadd_ne]
    ring
  have hf2 : (tridiagGamma b n - tridiagGamma b 1) * (bt - nearToeplitzCritTwo n b) =
      tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n - tridiagGamma b 1) := by
    rw [nearToeplitzCritTwo_def]
    field_simp [hsub_ne]
    ring
  rw [hf1, hf2]
  ring

/-- Sharp nonsingularity characterization for `2 ≤ n` and `2 < |b|`:
`Matrix.nearToeplitzTridiag n b bt` is invertible if and only if `bt` avoids both critical
corner thresholds `Matrix.nearToeplitzCritOne n b` and `Matrix.nearToeplitzCritTwo n b`. -/
theorem isUnit_nearToeplitzTridiag_iff_ne_crit_of_two_le {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : 2 < |b|) (bt : ℝ) :
    IsUnit (nearToeplitzTridiag n b bt) ↔
      bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b := by
  have hT : IsUnit (toeplitzTridiag n b) := isUnit_toeplitzTridiag_of_abs n hb
  have hgn1_sq : tridiagGamma b (n + 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (tridiagGamma_ne_zero hb (by omega))
  have hadd_ne : tridiagGamma b n + tridiagGamma b 1 ≠ 0 := tridiagGamma_add_one_ne_zero hn hb
  have hsub_ne : tridiagGamma b n - tridiagGamma b 1 ≠ 0 := tridiagGamma_sub_one_ne_zero hn hb
  rw [isUnit_nearToeplitzTridiag_iff_delta_ne_zero hn hT, nearToeplitzDelta_eq_gamma_div hn hb,
    div_ne_zero_iff, and_iff_left hgn1_sq, nearToeplitz_denom_factor hn hb, mul_ne_zero_iff,
    mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hadd_ne, and_iff_right hsub_ne, sub_ne_zero,
    sub_ne_zero]

/-- Sharp nonsingularity characterization for `3 ≤ n` and `2 < |b|`:
`Matrix.nearToeplitzTridiag n b bt` is invertible if and only if
`bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b`. -/
theorem isUnit_nearToeplitzTridiag_iff_ne_crit {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < |b|)
    (bt : ℝ) :
    IsUnit (nearToeplitzTridiag n b bt) ↔
      bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b :=
  isUnit_nearToeplitzTridiag_iff_ne_crit_of_two_le (by omega) hb bt

/-- When `Matrix.nearToeplitzTridiag n b bt` is invertible (`2 ≤ n`, `2 < |b|`), the quadratic
capacitance numerator `(γ_{n+1} + (bt - b) γ_n)^2 - ((bt - b) γ_1)^2` is nonzero. -/
theorem nearToeplitz_denom_sq_sub_sq_ne_zero {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2 ≠ 0 := by
  have hDelta : nearToeplitzDelta n b bt ≠ 0 :=
    (isUnit_nearToeplitzTridiag_iff_delta_ne_zero hn (isUnit_toeplitzTridiag_of_abs n hb)).mp hTt
  rw [nearToeplitzDelta_eq_gamma_div hn hb] at hDelta
  exact (div_ne_zero_iff.mp hDelta).1

/-- When `Matrix.nearToeplitzTridiag n b bt` is invertible (`2 ≤ n`, `2 < |b|`), the row-sum
denominator `γ_{n+1} + (bt - b) (γ_n + γ_1)` is nonzero. -/
theorem nearToeplitz_rowsum_denom_ne_zero {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) :
    tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) ≠ 0 := by
  have hsq := nearToeplitz_denom_sq_sub_sq_ne_zero hn hb hTt
  have hfac : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        ((bt - b) * tridiagGamma b 1) ^ 2 =
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) *
        (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n - tridiagGamma b 1)) := by ring
  exact left_ne_zero_of_mul (hfac ▸ hsq)

/-- Sharp nonsingularity equivalence for `3 ≤ n` and `2 < b`. -/
theorem isUnit_nearToeplitzTridiag_iff_ne_crit_pos {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < b)
    (bt : ℝ) :
    IsUnit (nearToeplitzTridiag n b bt) ↔
      bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b :=
  isUnit_nearToeplitzTridiag_iff_ne_crit hn (by linarith [le_abs_self b]) bt

/-- Sufficient nonsingularity condition `bt ≠ bt₁` and `bt ≠ bt₂` for `3 ≤ n` and `2 < b`. -/
theorem isUnit_nearToeplitzTridiag_of_ne_crit_pos {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (h1 : bt ≠ nearToeplitzCritOne n b) (h2 : bt ≠ nearToeplitzCritTwo n b) :
    IsUnit (nearToeplitzTridiag n b bt) :=
  (isUnit_nearToeplitzTridiag_iff_ne_crit_pos hn hb bt).mpr ⟨h1, h2⟩

/-- At `n = 3` and `2 < b`, the lower critical threshold `bt₂` equals `0`. -/
theorem nearToeplitzCritTwo_three {b : ℝ} (hb : 2 < b) : nearToeplitzCritTwo 3 b = 0 := by
  have habs : 2 ≤ |b| := by linarith [le_abs_self b]
  have hden : 0 < tridiagGamma b 3 - tridiagGamma b 1 :=
    sub_pos.2 (strictMono_tridiagGamma hb (by omega))
  have hrec := tridiagGamma_add_two habs 2
  have hg2 := tridiagGamma_two_eq_mul_one b
  rw [nearToeplitzCritTwo_def, sub_eq_zero, eq_div_iff hden.ne']
  linarith

/-- Sharp chain `0 ≤ bt₂ < r₂ < bt₁ ≤ 2 / b < 1` for the critical corner thresholds when `3 ≤ n`
and `2 < b`. -/
theorem nearToeplitzCrit_bounds {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < b) :
    0 ≤ nearToeplitzCritTwo n b ∧
      nearToeplitzCritTwo n b < tridiagRootTwo b ∧
      tridiagRootTwo b < nearToeplitzCritOne n b ∧
      nearToeplitzCritOne n b ≤ 2 / b ∧
      2 / b < 1 := by
  have habs : 2 ≤ |b| := by linarith [le_abs_self b]
  have hsum := tridiagRootOne_add_tridiagRootTwo b
  have h1 : 0 ≤ nearToeplitzCritTwo n b := by
    have hden : 0 < tridiagGamma b n - tridiagGamma b 1 :=
      sub_pos.2 (strictMono_tridiagGamma hb (by omega))
    have hrec := tridiagGamma_add_two habs (n - 1)
    have hn1 : n - 1 + 2 = n + 1 := by omega
    have hn0 : n - 1 + 1 = n := by omega
    rw [hn1, hn0] at hrec
    have hg2 := tridiagGamma_two_eq_mul_one b
    have hmono : tridiagGamma b 2 ≤ tridiagGamma b (n - 1) :=
      (strictMono_tridiagGamma hb).monotone (by omega)
    have hrew : nearToeplitzCritTwo n b =
        (tridiagGamma b (n - 1) - tridiagGamma b 2) / (tridiagGamma b n - tridiagGamma b 1) := by
      rw [nearToeplitzCritTwo_def]
      field_simp [hden.ne']
      linarith
    rw [hrew]
    exact div_nonneg (by linarith) hden.le
  have h2 : nearToeplitzCritTwo n b < tridiagRootTwo b := by
    rw [nearToeplitzCritTwo_def]
    linarith [tridiagRootOne_lt_tridiagGamma_succ_div_sub hb (by omega : 2 ≤ n)]
  have h3 : tridiagRootTwo b < nearToeplitzCritOne n b := by
    rw [nearToeplitzCritOne_def]
    linarith [tridiagGamma_succ_div_add_lt_tridiagRootOne hb n]
  have h4 : nearToeplitzCritOne n b ≤ 2 / b := by
    rw [nearToeplitzCritOne_def]
    linarith [(tridiagGamma_succ_div_add_bounds hb hn).2.1]
  have h5 : 2 / b < 1 := (div_lt_one (by linarith)).2 hb
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Ordering `0 ≤ bt₂ < bt₁ < 1` of the critical corner thresholds for `3 ≤ n` and `2 < b`. -/
theorem nearToeplitzCrit_lt_one_bounds {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 2 < b) :
    0 ≤ nearToeplitzCritTwo n b ∧
      nearToeplitzCritTwo n b < nearToeplitzCritOne n b ∧
      nearToeplitzCritOne n b < 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := nearToeplitzCrit_bounds hn hb
  exact ⟨h1, h2.trans h3, h4.trans_lt h5⟩

/-- Counterexample to the literal disjunction (`bt ≠ bt₁` or `bt ≠ bt₂`) in the positive-`b`
nonsingularity statement: at `n = 3`, `b = 3`, and `bt = 0`, one has `0 ≠ nearToeplitzCritOne 3 3`,
yet `nearToeplitzTridiag 3 3 0` is singular. -/
theorem not_isUnit_nearToeplitzTridiag_three_three_zero :
    (0 : ℝ) ≠ nearToeplitzCritOne 3 3 ∧ ¬IsUnit (nearToeplitzTridiag 3 3 0) := by
  have hb3 : (2 : ℝ) < 3 := by norm_num
  have hbounds := nearToeplitzCrit_lt_one_bounds (le_refl 3) hb3
  have hc2 := nearToeplitzCritTwo_three hb3
  refine ⟨by linarith, ?_⟩
  rw [isUnit_nearToeplitzTridiag_iff_ne_crit_pos (le_refl 3) hb3 0]
  intro h
  exact h.2 hc2.symm

/-- Sharp nonsingularity equivalence for `3 ≤ n` and `b < -2`:
`Matrix.nearToeplitzTridiag n b bt` is invertible if and only if
`bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b`. -/
theorem isUnit_nearToeplitzTridiag_iff_ne_crit_neg {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : b < -2)
    (bt : ℝ) :
    IsUnit (nearToeplitzTridiag n b bt) ↔
      bt ≠ nearToeplitzCritOne n b ∧ bt ≠ nearToeplitzCritTwo n b :=
  isUnit_nearToeplitzTridiag_iff_ne_crit hn (lt_abs.2 (Or.inr (by linarith))) bt

/-- Reflection formula `bt₁(b) = -bt₁(-b)` when `Odd n`. -/
theorem nearToeplitzCritOne_of_odd {n : ℕ} (hn : Odd n) (b : ℝ) :
    nearToeplitzCritOne n b = -nearToeplitzCritOne n (-b) := by
  rw [nearToeplitzCritOne_def, nearToeplitzCritOne_def,
    tridiagGamma_eq_neg_one_pow_mul_neg b (n + 1), tridiagGamma_eq_neg_one_pow_mul_neg b n,
    tridiagGamma_eq_neg_one_pow_mul_neg b 1, (hn.add_odd odd_one).neg_one_pow,
    ((hn.add_odd odd_one).add_one).neg_one_pow]
  norm_num
  ring

/-- Reflection formula `bt₂(b) = -bt₂(-b)` when `Odd n`. -/
theorem nearToeplitzCritTwo_of_odd {n : ℕ} (hn : Odd n) (b : ℝ) :
    nearToeplitzCritTwo n b = -nearToeplitzCritTwo n (-b) := by
  rw [nearToeplitzCritTwo_def, nearToeplitzCritTwo_def,
    tridiagGamma_eq_neg_one_pow_mul_neg b (n + 1), tridiagGamma_eq_neg_one_pow_mul_neg b n,
    tridiagGamma_eq_neg_one_pow_mul_neg b 1, (hn.add_odd odd_one).neg_one_pow,
    ((hn.add_odd odd_one).add_one).neg_one_pow]
  norm_num
  ring

/-- Reflection swap formula `bt₁(b) = -bt₂(-b)` when `Even n`. -/
theorem nearToeplitzCritOne_of_even {n : ℕ} (hn : Even n) (b : ℝ) :
    nearToeplitzCritOne n b = -nearToeplitzCritTwo n (-b) := by
  rw [nearToeplitzCritOne_def, nearToeplitzCritTwo_def,
    tridiagGamma_eq_neg_one_pow_mul_neg b (n + 1), tridiagGamma_eq_neg_one_pow_mul_neg b n,
    tridiagGamma_eq_neg_one_pow_mul_neg b 1, (hn.add_one).neg_one_pow,
    ((hn.add_one).add_odd odd_one).neg_one_pow]
  norm_num
  have hneg : -tridiagGamma (-b) n + tridiagGamma (-b) 1 =
      -(tridiagGamma (-b) n - tridiagGamma (-b) 1) := by ring
  rw [hneg, div_neg]
  ring

/-- Reflection swap formula `bt₂(b) = -bt₁(-b)` when `Even n`. -/
theorem nearToeplitzCritTwo_of_even {n : ℕ} (hn : Even n) (b : ℝ) :
    nearToeplitzCritTwo n b = -nearToeplitzCritOne n (-b) := by
  rw [nearToeplitzCritTwo_def, nearToeplitzCritOne_def,
    tridiagGamma_eq_neg_one_pow_mul_neg b (n + 1), tridiagGamma_eq_neg_one_pow_mul_neg b n,
    tridiagGamma_eq_neg_one_pow_mul_neg b 1, (hn.add_one).neg_one_pow,
    ((hn.add_one).add_odd odd_one).neg_one_pow]
  norm_num
  have hneg : -tridiagGamma (-b) n - tridiagGamma (-b) 1 =
      -(tridiagGamma (-b) n + tridiagGamma (-b) 1) := by ring
  rw [hneg, div_neg]
  ring

/-- For `3 ≤ n` and `b < -2`, both critical corner thresholds lie in `(-1, 0]`. -/
theorem nearToeplitzCrit_bounds_neg {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : b < -2) :
    (-1 < nearToeplitzCritOne n b ∧ nearToeplitzCritOne n b ≤ 0) ∧
      (-1 < nearToeplitzCritTwo n b ∧ nearToeplitzCritTwo n b ≤ 0) := by
  have hnb : 2 < -b := by linarith
  obtain ⟨h0, hlt, h1⟩ := nearToeplitzCrit_lt_one_bounds hn hnb
  rcases Nat.even_or_odd n with he | ho
  · rw [nearToeplitzCritOne_of_even he b, nearToeplitzCritTwo_of_even he b]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [nearToeplitzCritOne_of_odd ho b, nearToeplitzCritTwo_of_odd ho b]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- General refutation of the literal `=` condition in the `b < -2` nonsingularity statement:
for `3 ≤ n` and `b < -2`, setting `bt` equal to either `nearToeplitzCritOne n b` or
`nearToeplitzCritTwo n b` makes `Matrix.nearToeplitzTridiag n b bt` singular. -/
theorem not_isUnit_nearToeplitzTridiag_of_eq_crit_neg {n : ℕ} (hn : 3 ≤ n) {b bt : ℝ}
    (hb : b < -2) (h : bt = nearToeplitzCritOne n b ∨ bt = nearToeplitzCritTwo n b) :
    ¬IsUnit (nearToeplitzTridiag n b bt) := by
  rw [isUnit_nearToeplitzTridiag_iff_ne_crit_neg hn hb bt]
  rcases h with rfl | rfl
  · exact fun ⟨h1, _⟩ ↦ h1 rfl
  · exact fun ⟨_, h2⟩ ↦ h2 rfl

/-- Concrete `n = 3`, `b = -3`, `bt = 0` witness for `b < -2`: `nearToeplitzCritTwo 3 (-3) = 0`
and `nearToeplitzTridiag 3 (-3) 0` is singular. -/
theorem not_isUnit_nearToeplitzTridiag_three_neg_three_zero :
    nearToeplitzCritTwo 3 (-3) = 0 ∧ ¬IsUnit (nearToeplitzTridiag 3 (-3) 0) := by
  have ho : Odd 3 := by decide
  have hc : nearToeplitzCritTwo 3 (-3) = 0 := by
    rw [nearToeplitzCritTwo_of_odd ho (-3), neg_neg, nearToeplitzCritTwo_three (by norm_num),
      neg_zero]
  exact ⟨hc,
    not_isUnit_nearToeplitzTridiag_of_eq_crit_neg (le_refl 3) (by norm_num) (Or.inr hc.symm)⟩

/-! ### 3. Compact Inverse Entry Formula for `T̃_n⁻¹` -/

/-- Scalar prefactor `C = γ_{n+1} / (γ_1 ((γ_{n+1} + (bt - b) γ_n)^2 - ((bt - b) γ_1)^2))` in the
compact entry formula for `(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
noncomputable def nearToeplitzCompactConst (n : ℕ) (b bt : ℝ) : ℝ :=
  tridiagGamma b (n + 1) /
    (tridiagGamma b 1 *
      ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
        ((bt - b) * tridiagGamma b 1) ^ 2))

/-- Definitional expansion of `Matrix.nearToeplitzCompactConst`. -/
theorem nearToeplitzCompactConst_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzCompactConst n b bt =
      tridiagGamma b (n + 1) /
        (tridiagGamma b 1 *
          ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
            ((bt - b) * tridiagGamma b 1) ^ 2)) := rfl

/-- Perturbation multiplier `K = (bt - b) / ((γ_{n+1} + (bt - b) γ_n)^2 - ((bt - b) γ_1)^2)` in
the Sherman–Morrison expansion of `(Matrix.nearToeplitzTridiag n b bt)⁻¹`. -/
noncomputable def nearToeplitzNormK (n : ℕ) (b bt : ℝ) : ℝ :=
  (bt - b) /
    ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2)

/-- Definitional expansion of `Matrix.nearToeplitzNormK`. -/
theorem nearToeplitzNormK_def (n : ℕ) (b bt : ℝ) :
    nearToeplitzNormK n b bt =
      (bt - b) /
        ((tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
          ((bt - b) * tridiagGamma b 1) ^ 2) := rfl

/-- Negation antisymmetry `nearToeplitzNormK n (-b) (-bt) = -nearToeplitzNormK n b bt`. -/
theorem nearToeplitzNormK_neg (n : ℕ) (b bt : ℝ) :
    nearToeplitzNormK n (-b) (-bt) = -nearToeplitzNormK n b bt := by
  rw [nearToeplitzNormK_def, nearToeplitzNormK_def, tridiagGamma_neg b (n + 1),
    tridiagGamma_neg b n, tridiagGamma_neg b 1]
  have hsq1 : ((-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma b (n + 1) +
        (-bt - -b) * ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n)) ^ 2 =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 := by
    have hfac : (-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma b (n + 1) +
        (-bt - -b) * ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n) =
        (-1 : ℝ) ^ (n + 1 + 1) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) := by
      rw [pow_succ (-1 : ℝ) (n + 1)]; ring
    rw [hfac, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  have hsq2 : ((-bt - -b) * ((-1 : ℝ) ^ (1 + 1) * tridiagGamma b 1)) ^ 2 =
      ((bt - b) * tridiagGamma b 1) ^ 2 := by norm_num; ring
  rw [hsq1, hsq2]
  ring

/-- Negation parity
`nearToeplitzCompactConst n (-b) (-bt) = (-1)^n nearToeplitzCompactConst n b bt`. -/
theorem nearToeplitzCompactConst_neg (n : ℕ) (b bt : ℝ) :
    nearToeplitzCompactConst n (-b) (-bt) = (-1 : ℝ) ^ n * nearToeplitzCompactConst n b bt := by
  rw [nearToeplitzCompactConst_def, nearToeplitzCompactConst_def, tridiagGamma_neg b (n + 1),
    tridiagGamma_neg b n, tridiagGamma_neg b 1]
  have hsq1 : ((-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma b (n + 1) +
        (-bt - -b) * ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n)) ^ 2 =
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 := by
    have hfac : (-1 : ℝ) ^ (n + 1 + 1) * tridiagGamma b (n + 1) +
        (-bt - -b) * ((-1 : ℝ) ^ (n + 1) * tridiagGamma b n) =
        (-1 : ℝ) ^ (n + 1 + 1) * (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) := by
      rw [pow_succ (-1 : ℝ) (n + 1)]; ring
    rw [hfac, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  have hsq2 : ((-bt - -b) * ((-1 : ℝ) ^ (1 + 1) * tridiagGamma b 1)) ^ 2 =
      ((bt - b) * tridiagGamma b 1) ^ 2 := by norm_num; ring
  have hp : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
  have hp1 : (-1 : ℝ) ^ (1 + 1) = 1 := by norm_num
  rw [hsq1, hsq2, hp, hp1, one_mul, mul_div_assoc]

/-- Sherman–Morrison sum expansion of `(Matrix.nearToeplitzTridiag n b bt)⁻¹ i j` for `2 ≤ n`,
`2 < |b|`, invertible `nearToeplitzTridiag n b bt`, and `j ≤ i`. -/
theorem nearToeplitzTridiag_inv_apply_eq_sub_sum {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) {i j : Fin n} (hji : j ≤ i) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) /
          (tridiagGamma b 1 * tridiagGamma b (n + 1)) -
        nearToeplitzNormK n b bt *
          (tridiagGamma b (n - i.1) *
              (tridiagGamma b (n - j.1) + (bt - b) * tridiagGamma b (n - 1 - j.1)) +
            tridiagGamma b (i.1 + 1) *
              (tridiagGamma b (j.1 + 1) + (bt - b) * tridiagGamma b j.1)) := by
  have habs : 2 ≤ |b| := hb.le
  have hT : IsUnit (toeplitzTridiag n b) := isUnit_toeplitzTridiag_of_abs n hb
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  have hD : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2 ≠ 0 :=
    nearToeplitz_denom_sq_sub_sq_ne_zero hn hb hTt
  rw [nearToeplitzTridiag_inv_apply_eq hn hT hTt i j, toeplitzTridiag_inv_apply_of_le hb hji,
    ← tridiagGamma_one, toeplitzTridiag_inv_first_col hb i, toeplitzTridiag_inv_first_row hb j,
    toeplitzTridiag_inv_last_col hb i, toeplitzTridiag_inv_last_row hb j,
    nearToeplitzCapacitance_zero_zero_eq_gamma hn hb bt,
    nearToeplitzCapacitance_zero_one_eq_gamma hn hb bt,
    nearToeplitzDelta_eq_gamma_div hn hb bt, nearToeplitzNormK_def]
  have hm1 := tridiagGamma_mul_sub_one_mul habs (by omega : 1 ≤ j.1 + 1)
    (Nat.succ_le_of_lt j.isLt)
  have hm2 := tridiagGamma_mul_sub_one_mul_rev habs (by omega : 1 ≤ j.1 + 1)
    (Nat.succ_le_of_lt j.isLt)
  have hs1 : n + 1 - (j.1 + 1) = n - j.1 := by omega
  have hs2 : n - (j.1 + 1) = n - 1 - j.1 := by omega
  rw [hs1, hs2] at hm1
  rw [hs1, Nat.add_sub_cancel] at hm2
  have hp1 : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) / tridiagGamma b (n + 1) *
        (tridiagGamma b (n - j.1) / tridiagGamma b (n + 1)) -
      (bt - b) * tridiagGamma b 1 / tridiagGamma b (n + 1) *
        (tridiagGamma b (j.1 + 1) / tridiagGamma b (n + 1)) =
      (tridiagGamma b (n - j.1) + (bt - b) * tridiagGamma b (n - 1 - j.1)) /
        tridiagGamma b (n + 1) := by
    field_simp [hgn1]
    linear_combination (bt - b) * hm1
  have hp2 : -((bt - b) * tridiagGamma b 1 / tridiagGamma b (n + 1)) *
        (tridiagGamma b (n - j.1) / tridiagGamma b (n + 1)) +
      (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) / tridiagGamma b (n + 1) *
        (tridiagGamma b (j.1 + 1) / tridiagGamma b (n + 1)) =
      (tridiagGamma b (j.1 + 1) + (bt - b) * tridiagGamma b j.1) /
        tridiagGamma b (n + 1) := by
    field_simp [hgn1]
    linear_combination (bt - b) * hm2
  rw [hp1, hp2]
  field_simp [hgn1, hD]

/-- Compact factored `(i, j)`-entry formula for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` when
`2 ≤ n`, `2 < |b|`, `nearToeplitzTridiag n b bt` is invertible, and `j ≤ i`. -/
theorem nearToeplitzTridiag_inv_apply_compact_of_abs {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ}
    (hb : 2 < |b|) (hTt : IsUnit (nearToeplitzTridiag n b bt)) {i j : Fin n} (hji : j ≤ i) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      nearToeplitzCompactConst n b bt *
        (tridiagGamma b (n - i.1) + (bt - b) * tridiagGamma b (n - 1 - i.1)) *
        (tridiagGamma b (j.1 + 1) + (bt - b) * tridiagGamma b j.1) := by
  have habs : 2 ≤ |b| := hb.le
  have hg1 : tridiagGamma b 1 ≠ 0 := tridiagGamma_ne_zero hb le_rfl
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  have hD : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
      ((bt - b) * tridiagGamma b 1) ^ 2 ≠ 0 :=
    nearToeplitz_denom_sq_sub_sq_ne_zero hn hb hTt
  rw [nearToeplitzTridiag_inv_apply_eq_sub_sum hn hb hTt hji, nearToeplitzNormK_def,
    nearToeplitzCompactConst_def]
  set D : ℝ := (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) ^ 2 -
    ((bt - b) * tridiagGamma b 1) ^ 2
  have hcas := tridiagGamma_sq_sub_one_sq habs (by omega : 1 ≤ n)
  have hj_rev := tridiagGamma_mul_sub_one_mul_rev habs (by omega : 1 ≤ j.1 + 1)
    (Nat.succ_le_of_lt j.isLt)
  have hsj1 : n + 1 - (j.1 + 1) = n - j.1 := by omega
  rw [hsj1, Nat.add_sub_cancel] at hj_rev
  have hj_prev : tridiagGamma b (j.1 + 1) * tridiagGamma b (n - 1) -
      tridiagGamma b 1 * tridiagGamma b (n - 1 - j.1) =
      tridiagGamma b n * tridiagGamma b j.1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hjn | hjn
    · have hjn1 : j.1 + 1 = n := hjn
      have hj_eq : j.1 = n - 1 := by omega
      have hsub0 : n - 1 - j.1 = 0 := by omega
      rw [hsub0, hjn1, hj_eq, tridiagGamma_zero, mul_zero, sub_zero]
    · have hm' := tridiagGamma_mul_sub_one_mul_rev (n := n - 1) habs
        (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ n - 1)
      have hs1 : n - 1 + 1 = n := by omega
      have ha : n - 1 + 1 - (j.1 + 1) = n - 1 - j.1 := by omega
      rw [ha, hs1, Nat.add_sub_cancel] at hm'
      exact hm'
  have hi_id := tridiagGamma_mul_sub_one_mul habs (by omega : 1 ≤ i.1 + 1)
    (Nat.succ_le_of_lt i.isLt)
  have hsi1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
  have hsi2 : n - (i.1 + 1) = n - 1 - i.1 := by omega
  rw [hsi1, hsi2] at hi_id
  field_simp [hg1, hgn1, hD]
  simp only [D]
  linear_combination
    (bt - b) ^ 2 * tridiagGamma b (j.1 + 1) * tridiagGamma b (n - i.1) * hcas +
      (bt - b) * tridiagGamma b (n + 1) * tridiagGamma b (n - i.1) * hj_rev +
      (bt - b) ^ 2 * tridiagGamma b (n + 1) * tridiagGamma b (n - i.1) * hj_prev +
      (bt - b) * tridiagGamma b (n + 1) *
        (tridiagGamma b (j.1 + 1) + (bt - b) * tridiagGamma b j.1) * hi_id

/-- Compact factored `(i, j)`-entry formula for `(Matrix.nearToeplitzTridiag n b bt)⁻¹` when
`2 ≤ n`, `2 < b`, `nearToeplitzTridiag n b bt` is invertible, and `j ≤ i`. -/
theorem nearToeplitzTridiag_inv_apply_compact {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) {i j : Fin n} (hji : j ≤ i) :
    (nearToeplitzTridiag n b bt)⁻¹ i j =
      nearToeplitzCompactConst n b bt *
        (tridiagGamma b (n - i.1) + (bt - b) * tridiagGamma b (n - 1 - i.1)) *
        (tridiagGamma b (j.1 + 1) + (bt - b) * tridiagGamma b j.1) :=
  nearToeplitzTridiag_inv_apply_compact_of_abs hn (by linarith [le_abs_self b]) hTt hji

/-! ### 4. Exact Row-Sum Formulas for `T_n⁻¹` and `T̃_n⁻¹` -/

private lemma sum_fin_eq_sum_Icc_succ {n : ℕ} (f : ℕ → ℝ) :
    (∑ j : Fin n, f (j.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    simp only [Finset.mem_Icc]
    exact ⟨by omega, Nat.succ_le_of_lt j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

private lemma sum_Icc_split_at {f : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Icc 1 m, f k) + (∑ k ∈ Finset.Icc (m + 1) n, f k) =
      ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ p hmp ih =>
    rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ p + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), ← add_assoc, ih]

private lemma sum_Icc_rev_tail (f : ℕ → ℝ) (m n : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) n, f (n + 1 - k) = ∑ r ∈ Finset.Icc 1 (n - m), f r := by
  refine Finset.sum_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro r hr; refine ⟨n + 1 - r, ?_, ?_⟩ <;> simp only [Finset.mem_Icc] at hr ⊢ <;> omega

/-- Exact `i`-th row sum `(γ_{n+1} - γ_{n - i} - γ_{i + 1}) / ((b - 2) γ_{n+1})` of
`(Matrix.toeplitzTridiag n b)⁻¹` when `2 < |b|`. -/
theorem sum_toeplitzTridiag_inv_row {n : ℕ} {b : ℝ} (hb : 2 < |b|) (i : Fin n) :
    ∑ j : Fin n, (toeplitzTridiag n b)⁻¹ i j =
      (tridiagGamma b (n + 1) - tridiagGamma b (n - i.1) - tridiagGamma b (i.1 + 1)) /
        ((b - 2) * tridiagGamma b (n + 1)) := by
  have habs : 2 ≤ |b| := hb.le
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero_of_abs hb
  have hg1 : tridiagGamma b 1 ≠ 0 := tridiagGamma_ne_zero hb le_rfl
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (Nat.le_add_left 1 n)
  let g : ℕ → ℝ := fun k ↦
    if k ≤ i.1 + 1 then
      tridiagGamma b k * tridiagGamma b (n - i.1) /
        (tridiagGamma b 1 * tridiagGamma b (n + 1))
    else
      tridiagGamma b (i.1 + 1) * tridiagGamma b (n + 1 - k) /
        (tridiagGamma b 1 * tridiagGamma b (n + 1))
  have hterm : ∀ j : Fin n, (toeplitzTridiag n b)⁻¹ i j = g (j.1 + 1) := by
    intro j
    rw [toeplitzTridiag_inv_apply hb i j, ← tridiagGamma_one]
    simp only [g]
    by_cases hji : j ≤ i
    · have hk : j.1 + 1 ≤ i.1 + 1 := Nat.add_le_add_right hji 1
      rw [ite_eq_left hji, ite_eq_left hk]
    · have hk : ¬(j.1 + 1 ≤ i.1 + 1) := fun h ↦ hji (Nat.le_of_lt_succ h)
      have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
      rw [ite_eq_right hji, ite_eq_right hk, hsub]
  simp_rw [hterm]
  rw [sum_fin_eq_sum_Icc_succ g, ← sum_Icc_split_at (Nat.succ_le_of_lt i.isLt)]
  have hs1 : ∑ k ∈ Finset.Icc 1 (i.1 + 1), g k =
      tridiagGamma b (n - i.1) / (tridiagGamma b 1 * tridiagGamma b (n + 1)) *
        ∑ k ∈ Finset.Icc 1 (i.1 + 1), tridiagGamma b k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    simp only [g, ite_eq_left hk.2]
    ring
  have hs2 : ∑ k ∈ Finset.Icc (i.1 + 1 + 1) n, g k =
      tridiagGamma b (i.1 + 1) / (tridiagGamma b 1 * tridiagGamma b (n + 1)) *
        ∑ r ∈ Finset.Icc 1 (n - (i.1 + 1)), tridiagGamma b r := by
    rw [← sum_Icc_rev_tail (tridiagGamma b) (i.1 + 1) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hnot : ¬(k ≤ i.1 + 1) := by omega
    simp only [g, ite_eq_right hnot]
    ring
  rw [hs1, hs2, sum_Icc_tridiagGamma hb (i.1 + 1), sum_Icc_tridiagGamma hb (n - (i.1 + 1))]
  have hidx : n - (i.1 + 1) + 1 = n - i.1 := by have := i.isLt; omega
  rw [hidx]
  have hcat := tridiagGamma_mul_sub_mul_of_abs habs (Nat.succ_le_of_lt i.isLt)
  have hc1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
  rw [hc1] at hcat
  field_simp [hb2, hg1, hgn1]
  linear_combination hcat

/-- Exact `i`-th row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `2 ≤ n`, `2 < |b|`, and
invertible `nearToeplitzTridiag n b bt`. -/
theorem sum_nearToeplitzTridiag_inv_row_of_abs {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < |b|)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j =
      1 / (b - 2) +
        (b - bt - 1) / (b - 2) *
          ((tridiagGamma b (i.1 + 1) + tridiagGamma b (n - i.1)) /
            (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1))) := by
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero_of_abs hb
  have hgn1 : tridiagGamma b (n + 1) ≠ 0 := tridiagGamma_ne_zero hb (by omega)
  have hden : tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) ≠ 0 :=
    nearToeplitz_rowsum_denom_ne_zero hn hb hTt
  have hT : IsUnit (toeplitzTridiag n b) := isUnit_toeplitzTridiag_of_abs n hb
  rw [sum_nearToeplitzTridiag_inv_row_eq hn hT hTt i, sum_toeplitzTridiag_inv_row hb i,
    sum_toeplitzTridiag_inv_row hb ⟨n - 1, by omega⟩,
    nearToeplitzCapacitance_zero_zero_eq_gamma hn hb bt,
    nearToeplitzCapacitance_zero_one_eq_gamma hn hb bt,
    toeplitzTridiag_inv_first_col hb i, toeplitzTridiag_inv_last_col hb i]
  have hs1 : n - (n - 1) = 1 := by omega
  have hs2 : n - 1 + 1 = n := by omega
  dsimp only
  rw [hs1, hs2]
  have hcap_sum : (tridiagGamma b (n + 1) + (bt - b) * tridiagGamma b n) / tridiagGamma b (n + 1) +
      (bt - b) * tridiagGamma b 1 / tridiagGamma b (n + 1) =
      (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1)) /
        tridiagGamma b (n + 1) := by
    field_simp [hgn1]
    ring
  rw [hcap_sum]
  field_simp [hb2, hgn1, hden]
  ring

/-- Exact `i`-th row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `2 ≤ n`, `2 < b`, and
invertible `nearToeplitzTridiag n b bt`. -/
theorem sum_nearToeplitzTridiag_inv_row_pos {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : 2 < b)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j =
      1 / (b - 2) +
        (b - bt - 1) / (b - 2) *
          ((tridiagGamma b (i.1 + 1) + tridiagGamma b (n - i.1)) /
            (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1))) :=
  sum_nearToeplitzTridiag_inv_row_of_abs hn (by linarith [le_abs_self b]) hTt i

/-- Exact `i`-th row sum of `(Matrix.nearToeplitzTridiag n b bt)⁻¹` for `2 ≤ n`, `b < -2`, and
invertible `nearToeplitzTridiag n b bt`. -/
theorem sum_nearToeplitzTridiag_inv_row_neg {n : ℕ} (hn : 2 ≤ n) {b bt : ℝ} (hb : b < -2)
    (hTt : IsUnit (nearToeplitzTridiag n b bt)) (i : Fin n) :
    ∑ j : Fin n, (nearToeplitzTridiag n b bt)⁻¹ i j =
      1 / (b - 2) -
        (bt - b + 1) / (b - 2) *
          ((tridiagGamma b (n - i.1) + tridiagGamma b (i.1 + 1)) /
            (tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b 1 + tridiagGamma b n))) := by
  have habs : 2 < |b| := lt_abs.2 (Or.inr (by linarith))
  have hb2 : b - 2 ≠ 0 := b_sub_two_ne_zero_of_abs habs
  have hden : tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b n + tridiagGamma b 1) ≠ 0 :=
    nearToeplitz_rowsum_denom_ne_zero hn habs hTt
  have hden' : tridiagGamma b (n + 1) + (bt - b) * (tridiagGamma b 1 + tridiagGamma b n) ≠ 0 := by
    rwa [add_comm (tridiagGamma b 1)]
  rw [sum_nearToeplitzTridiag_inv_row_of_abs hn habs hTt i]
  field_simp [hb2, hden, hden']
  ring

end Papers.arxiv_2406_01035
