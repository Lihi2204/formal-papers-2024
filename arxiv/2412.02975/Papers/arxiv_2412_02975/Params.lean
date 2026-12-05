module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter Identities and Exact Integer Inequalities (`arXiv:2412.02975`)

This module establishes the exact divisibilities, exponent identities, and natural-number
inequalities governing the paper parameters `K`, `m`, `n_ℓ`, `N_ℓ`, `x_ℓ`, `Δ_ℓ`, `Θ_ℓ`
(Eqs. `eq:parameter1`–`eq:def-delta`) used throughout the communication lower bound (§4) and
the prompt-length bound in Theorem 1.1 (`thm:main`).
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Geometric Sum Helpers -/

/-- Exact geometric sum identity `7 * ∑_{i=0}^{k-1} 8^i + 1 = 8^k`. -/
theorem seven_mul_sum_pow_eight (k : ℕ) :
    7 * (∑ i ∈ Finset.range k, 8 ^ i) + 1 = 8 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

/-- Upper bound `∑_{i=0}^{k-1} 8^i + 1 ≤ 8^k` for all `k ≥ 1`. -/
theorem sum_pow_eight_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, 8 ^ i) + 1 ≤ 8 ^ k := by
  have h := seven_mul_sum_pow_eight k
  have h8 : 8 ≤ 8 ^ k := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- Reindexing helper for `range`:
`∑ j ∈ Finset.range a, 8 ^ (b - j - 1) = ∑ u ∈ Finset.Ico (b - a) b, 8 ^ u`. -/
theorem sum_pow_eight_rev {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.range a, 8 ^ (b - j - 1) = ∑ u ∈ Finset.Ico (b - a) b, 8 ^ u := by
  refine Finset.sum_bij (fun j _ ↦ b - j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro u hu
    rw [Finset.mem_Ico] at hu
    refine ⟨b - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Reindexing helper for `Icc`:
`∑ j ∈ Finset.Icc a c, 8 ^ (b - j - 1) = ∑ u ∈ Finset.Ico (b - c - 1) (b - a), 8 ^ u`. -/
theorem sum_pow_eight_Icc_rev {a c b : ℕ} (hac : a ≤ c + 1) (hcb : c < b) :
    ∑ j ∈ Finset.Icc a c, 8 ^ (b - j - 1) = ∑ u ∈ Finset.Ico (b - c - 1) (b - a), 8 ^ u := by
  refine Finset.sum_bij (fun j _ ↦ b - j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro u hu
    rw [Finset.mem_Ico] at hu
    refine ⟨b - 1 - u, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- Splitting `Finset.range b` at `c ≤ b`. -/
theorem sum_range_eq_add_Ico (f : ℕ → ℕ) {c b : ℕ} (hcb : c ≤ b) :
    ∑ u ∈ Finset.range b, f u = (∑ u ∈ Finset.range c, f u) + ∑ u ∈ Finset.Ico c b, f u := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_Ico_consecutive f (Nat.zero_le c) hcb]

/-! ## Product-as-Power Identities -/

theorem prod_paramX_eq_pow {L B a : ℕ} (ha : a ≤ L) :
    ∏ j ∈ Finset.range a, paramX L B j =
      (paramK L B) ^ (∑ u ∈ Finset.Ico (L - a) L, 8 ^ u) := by
  simp only [paramX_eq]
  rw [Finset.prod_pow_eq_pow_sum, sum_pow_eight_rev ha]

theorem prod_paramNStep_eq_pow {L B a c : ℕ} (hac : a ≤ c + 1) (hcb : c < L) :
    ∏ j ∈ Finset.Icc a c, paramNStep L B j =
      (paramK L B) ^ (4 * ∑ u ∈ Finset.Ico (L - c - 1) (L - a), 8 ^ u) := by
  simp only [paramNStep_eq]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_pow_eight_Icc_rev hac hcb]

theorem prod_paramNStep_all_eq_pow {L B : ℕ} (hL : 1 ≤ L) :
    ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j =
      (paramK L B) ^ (4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u) := by
  have h := prod_paramNStep_eq_pow (L := L) (B := B) (a := 1) (c := L - 1)
    (by omega) (by omega)
  have h0 : L - (L - 1) - 1 = 0 := by omega
  rw [h0, Nat.Ico_zero_eq_range] at h
  exact h

theorem paramN_eq_pow {L B ℓ : ℕ} (hL : 1 ≤ L) (hℓ : ℓ ≤ L - 1) :
    paramN L B ℓ =
      (paramK L B) ^ (((∑ u ∈ Finset.range L, 8 ^ u) + 1) +
        4 * ∑ u ∈ Finset.Ico (L - ℓ - 1) (L - 1), 8 ^ u) := by
  rw [paramN_eq, paramM_eq, prod_paramNStep_eq_pow (by omega) (by omega), ← pow_add]

theorem prod_paramX_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (a : ℕ) :
    0 < ∏ j ∈ Finset.range a, paramX L B j :=
  Finset.prod_pos fun j _ ↦ paramX_pos hL hB j

theorem prod_paramNStep_pos {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (a c : ℕ) :
    0 < ∏ j ∈ Finset.Icc a c, paramNStep L B j :=
  Finset.prod_pos fun j _ ↦ paramNStep_pos hL hB j

/-! ## Divisibility & Basic Size Bounds -/

theorem eight_pow_dvd_sqrtK (L B : ℕ) : 8 ^ (L ^ 2) ∣ sqrtK L B := by
  rw [sqrtK_eq]; exact dvd_mul_left _ _

theorem eight_pow_dvd_paramK (L B : ℕ) : 8 ^ (2 * L ^ 2) ∣ paramK L B := by
  rw [paramK_eq]
  exact dvd_mul_left _ _

theorem eight_pow_dvd_paramX (L B ℓ : ℕ) :
    8 ^ (2 * L ^ 2) ∣ paramX L B ℓ := by
  rw [paramX_eq]
  have hpos : 1 ≤ 8 ^ (L - ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
  exact dvd_trans (eight_pow_dvd_paramK L B) (dvd_pow_self _ (by omega))

theorem eight_pow_dvd_paramNStep (L B ℓ : ℕ) :
    8 ^ (2 * L ^ 2) ∣ paramNStep L B ℓ := by
  rw [paramNStep_eq]
  have hpos : 1 ≤ 4 * 8 ^ (L - ℓ - 1) := by
    have := Nat.one_le_pow (L - ℓ - 1) 8 (by norm_num)
    omega
  exact dvd_trans (eight_pow_dvd_paramK L B) (dvd_pow_self _ (by omega))

theorem eight_pow_L_dvd_paramX {L B ℓ : ℕ} (hL : 1 ≤ L) (_hℓ : ℓ < L) :
    8 ^ L ∣ paramX L B ℓ := by
  have hle : L ≤ 2 * L ^ 2 := by nlinarith
  exact dvd_trans (Nat.pow_dvd_pow 8 hle) (eight_pow_dvd_paramX L B ℓ)

theorem eight_pow_L_dvd_paramNStep {L B ℓ : ℕ} (hL : 1 ≤ L) (_hℓ : ℓ < L) :
    8 ^ L ∣ paramNStep L B ℓ := by
  have hle : L ≤ 2 * L ^ 2 := by nlinarith
  exact dvd_trans (Nat.pow_dvd_pow 8 hle) (eight_pow_dvd_paramNStep L B ℓ)

theorem eight_pow_L_mul_dvd_thetaNum {L B ℓ : ℕ} (hℓ : ℓ < L) :
    8 ^ (L * ℓ) ∣
      (∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) := by
  have hle : L * ℓ ≤ 2 * L ^ 2 := by nlinarith
  have hd1 : 8 ^ (L * ℓ) ∣ paramX L B ℓ :=
    dvd_trans (Nat.pow_dvd_pow 8 hle) (eight_pow_dvd_paramX L B ℓ)
  have hd2 : paramX L B ℓ ∣ ∏ j ∈ Finset.range (ℓ + 1), paramX L B j :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  exact dvd_mul_of_dvd_left (dvd_trans hd1 hd2) _

theorem paramTheta_mul_eight_pow {L B ℓ : ℕ} (hℓ : ℓ < L) :
    paramTheta L B ℓ * 8 ^ (L * ℓ) =
      (∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) := by
  rw [paramTheta_eq]
  exact Nat.div_mul_cancel (eight_pow_L_mul_dvd_thetaNum hℓ)

theorem paramTheta_pos {L B ℓ : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (hℓ : ℓ < L) :
    0 < paramTheta L B ℓ := by
  have hmul := paramTheta_mul_eight_pow (L := L) (B := B) hℓ
  have hpos : 0 < (∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) :=
    Nat.mul_pos (prod_paramX_pos hL hB _) (prod_paramNStep_pos hL hB _ _)
  rcases Nat.eq_zero_or_pos (paramTheta L B ℓ) with h0 | hpos'
  · rw [h0, zero_mul] at hmul; omega
  · exact hpos'

theorem paramTheta_one {L B : ℕ} (hL : 2 ≤ L) :
    paramTheta L B 1 * 8 ^ L = paramX L B 0 * paramX L B 1 := by
  have h := paramTheta_mul_eight_pow (L := L) (B := B) (ℓ := 1) (by omega)
  simp only [mul_one, Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.prod_empty, mul_one] at h
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  exact h

theorem paramTheta_succ {L B ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ + 1 < L) :
    paramTheta L B (ℓ + 1) * 8 ^ L =
      paramTheta L B ℓ * paramX L B (ℓ + 1) * paramNStep L B ℓ := by
  have hpos : 0 < 8 ^ (L * ℓ) := pow_pos (by norm_num) _
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc paramTheta L B (ℓ + 1) * 8 ^ L * 8 ^ (L * ℓ)
      = paramTheta L B (ℓ + 1) * 8 ^ (L * (ℓ + 1)) := by
        rw [mul_assoc, ← pow_add, show L + L * ℓ = L * (ℓ + 1) by ring]
    _ = (∏ j ∈ Finset.range (ℓ + 2), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 ℓ, paramNStep L B j) := by
        simpa [Nat.add_sub_cancel] using paramTheta_mul_eight_pow (L := L) (B := B) hℓL
    _ = ((∏ j ∈ Finset.range (ℓ + 1), paramX L B j) * paramX L B (ℓ + 1)) *
          ((∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) * paramNStep L B ℓ) := by
        rw [Finset.prod_range_succ]
        have hIcc : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm (paramNStep L B ℓ)]
    _ = (paramTheta L B ℓ * 8 ^ (L * ℓ)) * paramX L B (ℓ + 1) * paramNStep L B ℓ := by
        rw [paramTheta_mul_eight_pow (by omega)]; ring
    _ = paramTheta L B ℓ * paramX L B (ℓ + 1) * paramNStep L B ℓ * 8 ^ (L * ℓ) := by ring

theorem sqrtK_ge_eight_pow {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    8 ^ (L ^ 2) ≤ sqrtK L B := by
  rw [sqrtK_eq]
  have h1 : 1 ≤ (B * L) ^ 4 := Nat.one_le_pow _ _ (Nat.mul_pos hB hL)
  exact Nat.le_mul_of_pos_left _ h1

theorem paramK_ge_64 {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) : 64 ≤ paramK L B := by
  have h1 : 8 ≤ sqrtK L B := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ sqrtK L B := sqrtK_ge_eight_pow hL hB
  rw [paramK_eq_sq]
  nlinarith

theorem two_mul_B_mul_L_sq_le_sqrtK {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    2 * B * L ^ 2 ≤ sqrtK L B := by
  rw [sqrtK_eq]
  have hBL : 1 ≤ B * L := Nat.mul_pos hB hL
  have h8 : 8 ≤ 8 ^ (L ^ 2) := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h1 : B * L ^ 2 ≤ (B * L) ^ 4 := by
    have hL2 : L ^ 2 ≤ (B * L) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left L hB) 2
    have hB1 : B ≤ B * L := Nat.le_mul_of_pos_right B hL
    calc B * L ^ 2 ≤ (B * L) * (B * L) ^ 2 := Nat.mul_le_mul hB1 hL2
      _ = (B * L) ^ 3 := by ring
      _ ≤ (B * L) ^ 4 := Nat.pow_le_pow_right hBL (by omega)
  calc 2 * B * L ^ 2 = (B * L ^ 2) * 2 := by ring
    _ ≤ (B * L) ^ 4 * 8 ^ (L ^ 2) := Nat.mul_le_mul h1 (by omega)

theorem two_mul_B_lt_paramK {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    2 * B < paramK L B := by
  have h1 : 2 * B ≤ sqrtK L B := by
    have := two_mul_B_mul_L_sq_le_sqrtK hL hB
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    nlinarith
  have h2 : 8 ≤ sqrtK L B := by
    calc 8 = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ sqrtK L B := sqrtK_ge_eight_pow hL hB
  rw [paramK_eq_sq]
  nlinarith

/-! ## Inequalities for Lemma 4.3 (`lemma:id-suffices`) -/

/-- `deltaExp L B L < paramNStep L B (L - 1) * paramTheta L B (L - 1)` for `L ≥ 2, B ≥ 1`.
This implies `Δ_L < 2^(n_{L-1} Θ_{L-1})` in the proof of Lemma 4.3 (`lemma:id-suffices`). -/
theorem deltaExp_L_lt_nStep_mul_theta {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    deltaExp L B L < paramNStep L B (L - 1) * paramTheta L B (L - 1) := by
  have hpos8 : 0 < 8 ^ (L * (L - 1)) := pow_pos (by norm_num) _
  suffices h : deltaExp L B L * 8 ^ (L * (L - 1)) <
      paramNStep L B (L - 1) * (paramTheta L B (L - 1) * 8 ^ (L * (L - 1))) by
    nlinarith
  rw [paramTheta_mul_eight_pow (by omega)]
  have hL1 : L - 1 + 1 = L := by omega
  have hL2 : L - 1 - 1 = L - 2 := by omega
  rw [hL1, hL2]
  -- Factor out common products on both sides
  have hX : ∏ j ∈ Finset.range L, paramX L B j =
      (∏ j ∈ Finset.range (L - 1), paramX L B j) * paramX L B (L - 1) := by
    rw [← Finset.prod_range_succ, hL1]
  have hN : paramNStep L B (L - 1) * (∏ j ∈ Finset.Icc 1 (L - 2), paramNStep L B j) =
      ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j := by
    have hIcc : Finset.Icc 1 (L - 1) = insert (L - 1) (Finset.Icc 1 (L - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp; omega)]
  have hXlast : paramX L B (L - 1) = paramK L B := by
    rw [paramX_eq, show L - (L - 1) - 1 = 0 by omega]; simp
  rw [hX, hXlast]
  have hrhs : paramNStep L B (L - 1) *
      ((∏ j ∈ Finset.range (L - 1), paramX L B j) * paramK L B *
        (∏ j ∈ Finset.Icc 1 (L - 2), paramNStep L B j)) =
      paramK L B * (∏ j ∈ Finset.range (L - 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
    rw [← hN]; ring
  rw [hrhs, deltaExp_eq]
  have hPpos : 0 < (∏ j ∈ Finset.range (L - 1), paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) :=
    Nat.mul_pos (prod_paramX_pos (by omega) hB _) (prod_paramNStep_pos (by omega) hB _ _)
  -- Reduce to `4 * sqrtK * 8^(L*(L-1)) < paramK = sqrtK * sqrtK`
  have hcore : 4 * 8 ^ (L * (L - 1)) < sqrtK L B := by
    have h8L : 4 < 8 ^ L := by
      calc 4 < 8 ^ 1 := by norm_num
        _ ≤ 8 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hexp : L * (L - 1) + L = L ^ 2 := by
      have : L - 1 + 1 = L := by omega
      nlinarith
    calc 4 * 8 ^ (L * (L - 1)) < 8 ^ L * 8 ^ (L * (L - 1)) :=
          Nat.mul_lt_mul_of_pos_right h8L hpos8
      _ = 8 ^ (L ^ 2) := by rw [← pow_add, show L + L * (L - 1) = L ^ 2 by omega]
      _ ≤ sqrtK L B := sqrtK_ge_eight_pow (by omega) hB
  have hK : 4 * sqrtK L B * 8 ^ (L * (L - 1)) < paramK L B := by
    rw [paramK_eq_sq, sq]
    calc 4 * sqrtK L B * 8 ^ (L * (L - 1))
        = sqrtK L B * (4 * 8 ^ (L * (L - 1))) := by ring
      _ < sqrtK L B * sqrtK L B :=
          Nat.mul_lt_mul_of_pos_left hcore (sqrtK_pos (by omega) hB)
  calc 4 * sqrtK L B * (∏ j ∈ Finset.range (L - 1), paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) * 8 ^ (L * (L - 1))
      = (4 * sqrtK L B * 8 ^ (L * (L - 1))) *
          ((∏ j ∈ Finset.range (L - 1), paramX L B j) *
            (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) := by ring
    _ < paramK L B * ((∏ j ∈ Finset.range (L - 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) :=
        Nat.mul_lt_mul_of_pos_right hK hPpos
    _ = paramK L B * (∏ j ∈ Finset.range (L - 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by ring

/-! ## Inequalities for the Base Case `ℓ = 2` (§4.2.1 & Lemma 4.6) -/

theorem paramX_zero_lt_paramM {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    paramX L B 0 < paramM L B := by
  rw [paramX_eq, paramM_eq]
  have hK : 1 < paramK L B := by
    have := paramK_ge_64 (L := L) (B := B) (by omega) hB; omega
  refine Nat.pow_lt_pow_right hK ?_
  have hmem : L - 1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun i ↦ 8 ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
  simpa using Nat.lt_succ_of_le hle

theorem paramK_mul_x0_x1_le_paramM {L B : ℕ} (hL : 2 ≤ L) :
    paramK L B * paramX L B 0 * paramX L B 1 ≤ paramM L B := by
  rw [paramX_eq, paramX_eq, paramM_eq]
  rw [mul_assoc, ← pow_add, ← pow_succ']
  rcases Nat.eq_zero_or_pos (paramK L B) with h0 | hpos
  · simp [h0]
  · refine Nat.pow_le_pow_right hpos ?_
    have hsplit : ∑ i ∈ Finset.range L, 8 ^ i =
        (∑ i ∈ Finset.range (L - 2), 8 ^ i) + 8 ^ (L - 2) + 8 ^ (L - 1) := by
      have h1 : L = (L - 2) + 1 + 1 := by omega
      conv_lhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
      simp [show L - 2 + 1 = L - 1 by omega]
    have hL0 : L - 0 - 1 = L - 1 := by omega
    have hL1 : L - 1 - 1 = L - 2 := by omega
    rw [hL0, hL1, hsplit]
    omega

/-- Pure-integer form of `m^(8^(-L)) * (4 * 8^(-L) * x_0 * x_1) ≤ m` for Lemma 4.6
(`lem:initial`). -/
theorem base_counting_ineq {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    paramM L B * (4 * (paramX L B 0 / 8 ^ L) * paramX L B 1) ^ (8 ^ L) ≤
      (paramM L B) ^ (8 ^ L) := by
  have h8 : 4 ≤ 8 ^ L := by
    calc 4 ≤ 8 ^ 2 := by norm_num
      _ ≤ 8 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have hfac : 4 * (paramX L B 0 / 8 ^ L) ≤ paramX L B 0 := by
    have hd : 8 ^ L ∣ paramX L B 0 := eight_pow_L_dvd_paramX (by omega) (by omega)
    calc 4 * (paramX L B 0 / 8 ^ L)
        ≤ 8 ^ L * (paramX L B 0 / 8 ^ L) := Nat.mul_le_mul_right _ h8
      _ = paramX L B 0 := Nat.mul_div_cancel' hd
  have hmK : paramM L B ≤ (paramK L B) ^ (8 ^ L) := by
    rw [paramM_eq]
    exact Nat.pow_le_pow_right (paramK_pos (by omega) hB) (sum_pow_eight_add_one_le (by omega))
  calc paramM L B * (4 * (paramX L B 0 / 8 ^ L) * paramX L B 1) ^ (8 ^ L)
      ≤ (paramK L B) ^ (8 ^ L) * (paramX L B 0 * paramX L B 1) ^ (8 ^ L) :=
        Nat.mul_le_mul hmK (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hfac) _)
    _ = (paramK L B * (paramX L B 0 * paramX L B 1)) ^ (8 ^ L) := by rw [← mul_pow]
    _ ≤ (paramM L B) ^ (8 ^ L) := by
        refine Nat.pow_le_pow_left ?_ _
        rw [← mul_assoc]
        exact paramK_mul_x0_x1_le_paramM hL

/-- `2 * B * (n_1 ⋯ n_{L-1}) < x_0` for Lemma 4.6 (`lem:initial`). -/
theorem two_B_prod_nStep_lt_x0 {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    2 * B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) < paramX L B 0 := by
  have hprod := prod_paramNStep_all_eq_pow (L := L) (B := B) (by omega)
  have hexp : 4 * (∑ u ∈ Finset.range (L - 1), 8 ^ u) + 1 ≤ 8 ^ (L - 1) := by
    have h7 := seven_mul_sum_pow_eight (L - 1)
    have h1 : 1 ≤ ∑ u ∈ Finset.range (L - 1), 8 ^ u := by
      have := Finset.single_le_sum (f := fun i ↦ 8 ^ i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 0 < L - 1))
      simpa using this
    omega
  have hKmul : paramK L B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) ≤ paramX L B 0 := by
    rw [hprod, paramX_eq, show L - 0 - 1 = L - 1 by omega, ← pow_succ']
    exact Nat.pow_le_pow_right (paramK_pos (by omega) hB) (by omega)
  calc 2 * B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)
      < paramK L B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) :=
        Nat.mul_lt_mul_of_pos_right (two_mul_B_lt_paramK (by omega) hB)
          (prod_paramNStep_pos (by omega) hB _ _)
    _ ≤ paramX L B 0 := hKmul

/-- `2 * x_1 ≤ n_1 ⋯ n_{L-1}` for Base Case Step 2.2. -/
theorem two_mul_x1_le_prod_nStep {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    2 * paramX L B 1 ≤ ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j := by
  have hprod := prod_paramNStep_all_eq_pow (L := L) (B := B) (by omega)
  have hK2 : 2 ≤ paramK L B := by
    have := paramK_ge_64 (L := L) (B := B) (by omega) hB; omega
  have hmem : L - 2 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun i ↦ 8 ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
  have hexp : 8 ^ (L - 2) + 1 ≤ 4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u := by
    have h8 : 1 ≤ 8 ^ (L - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  calc 2 * paramX L B 1
      ≤ paramK L B * paramX L B 1 := Nat.mul_le_mul_right _ hK2
    _ = (paramK L B) ^ (8 ^ (L - 2) + 1) := by
        rw [paramX_eq, show L - 1 - 1 = L - 2 by omega, pow_succ']
    _ ≤ (paramK L B) ^ (4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u) :=
        Nat.pow_le_pow_right (paramK_pos (by omega) hB) hexp
    _ = ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j := hprod.symm

/-- `2 * m * x_1 ≤ x_0 * (n_1 ⋯ n_{L-1})` for Base Case Step 2.3. -/
theorem two_mul_m_x1_le_x0_prod_nStep {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    2 * paramM L B * paramX L B 1 ≤
      paramX L B 0 * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
  have hprod := prod_paramNStep_all_eq_pow (L := L) (B := B) (by omega)
  have hK2 : 2 ≤ paramK L B := by
    have := paramK_ge_64 (L := L) (B := B) (by omega) hB; omega
  have hsplit : ∑ u ∈ Finset.range L, 8 ^ u =
      (∑ u ∈ Finset.range (L - 1), 8 ^ u) + 8 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ]
  have hmem : L - 2 ∈ Finset.range (L - 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun i ↦ 8 ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
  have h8 : 1 ≤ 8 ^ (L - 2) := Nat.one_le_pow _ _ (by norm_num)
  have hexp : ((∑ u ∈ Finset.range L, 8 ^ u) + 1) + 8 ^ (L - 2) + 1 ≤
      8 ^ (L - 1) + 4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u := by
    rw [hsplit]; omega
  calc 2 * paramM L B * paramX L B 1
      ≤ paramK L B * paramM L B * paramX L B 1 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK2)
    _ = (paramK L B) ^ (((∑ u ∈ Finset.range L, 8 ^ u) + 1) + 8 ^ (L - 2) + 1) := by
        rw [paramM_eq, paramX_eq, show L - 1 - 1 = L - 2 by omega, ← pow_succ', ← pow_add]
        congr 1; omega
    _ ≤ (paramK L B) ^ (8 ^ (L - 1) + 4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u) :=
        Nat.pow_le_pow_right (paramK_pos (by omega) hB) hexp
    _ = paramX L B 0 * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
        rw [pow_add, ← hprod, paramX_eq, show L - 0 - 1 = L - 1 by omega]

/-- `8 * B * L ≤ 4 * sqrtK L B` for Base Case Step 2.3. -/
theorem eight_B_L_le_four_sqrtK {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    8 * B * L ≤ 4 * sqrtK L B := by
  have h := two_mul_B_mul_L_sq_le_sqrtK hL hB
  have hL1 : L ≤ L ^ 2 := by nlinarith
  nlinarith

/-! ## Inequalities for the Inductive Step `ℓ ∈ [2 : L - 1]` (§4.2.2 & §4.4) -/

/-- `N_{ℓ-1} * (2 * x_ℓ * n_{ℓ-1} * U)^(8^L) ≤ N_{ℓ-1}^(8^L)` where
`U = (x_0 ⋯ x_{ℓ-1})(n_1 ⋯ n_{ℓ-2})`, used in Lemma 4.15 (`lem:size-c`). -/
theorem inductive_counting_ineq {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B)
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L) :
    paramN L B (ℓ - 1) *
        (2 * paramX L B ℓ * paramNStep L B (ℓ - 1) *
          ((∏ j ∈ Finset.range ℓ, paramX L B j) *
            (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))) ^ (8 ^ L) ≤
      (paramN L B (ℓ - 1)) ^ (8 ^ L) := by
  -- Step 1: `paramK * x_ℓ * (x_0..x_{ℓ-1}) * (n_1..n_{ℓ-1}) ≤ N_{ℓ-1}`
  have hXprod : paramX L B ℓ * ∏ j ∈ Finset.range ℓ, paramX L B j =
      ∏ j ∈ Finset.range (ℓ + 1), paramX L B j := by
    rw [Finset.prod_range_succ, mul_comm]
  have hNprod : paramNStep L B (ℓ - 1) * ∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j =
      ∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j := by
    have hIcc : Finset.Icc 1 (ℓ - 1) = insert (ℓ - 1) (Finset.Icc 1 (ℓ - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp; omega)]
  have hKstep : paramK L B *
      (paramX L B ℓ * paramNStep L B (ℓ - 1) *
        ((∏ j ∈ Finset.range ℓ, paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))) ≤
      paramN L B (ℓ - 1) := by
    have hrw : paramX L B ℓ * paramNStep L B (ℓ - 1) *
        ((∏ j ∈ Finset.range ℓ, paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j)) =
        (∏ j ∈ Finset.range (ℓ + 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) := by
      rw [← hXprod, ← hNprod]; ring
    rw [hrw, prod_paramX_eq_pow (by omega), prod_paramNStep_eq_pow (by omega) (by omega),
      paramN_eq_pow (by omega) (by omega), ← mul_assoc, ← pow_succ', ← pow_add]
    refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
    have hsub := sum_range_eq_add_Ico (fun u ↦ 8 ^ u) (c := L - (ℓ + 1)) (b := L) (by omega)
    have hIco : L - (ℓ - 1) - 1 = L - (ℓ - 1) - 1 := rfl
    omega
  -- Step 2: `paramN L B (ℓ - 1) * 2^(8^L) ≤ (paramK L B)^(8^L)`
  have hNbound : paramN L B (ℓ - 1) ≤ (sqrtK L B) ^ (8 ^ L) := by
    rw [paramN_eq_pow (by omega) (by omega), paramK_eq_sq, ← pow_mul]
    refine Nat.pow_le_pow_right (sqrtK_pos (by omega) hB) ?_
    have h1 := seven_mul_sum_pow_eight L
    have h2 : ∑ u ∈ Finset.Ico (L - (ℓ - 1) - 1) (L - 1), 8 ^ u ≤
        ∑ u ∈ Finset.range (L - 1), 8 ^ u :=
      Finset.sum_le_sum_of_subset (fun u hu ↦ by
        rw [Finset.mem_Ico] at hu; exact Finset.mem_range.mpr hu.2)
    have h3 := seven_mul_sum_pow_eight (L - 1)
    have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h8ge : 8 ≤ 8 ^ (L - 1) := by
      calc 8 = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2le : 2 ≤ sqrtK L B := by
    have := sqrtK_ge_eight_pow (L := L) (B := B) (by omega) hB
    have h8 : 2 ≤ 8 ^ (L ^ 2) := by
      calc 2 ≤ 8 ^ 1 := by norm_num
        _ ≤ 8 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hN2 : paramN L B (ℓ - 1) * 2 ^ (8 ^ L) ≤ (paramK L B) ^ (8 ^ L) := by
    calc paramN L B (ℓ - 1) * 2 ^ (8 ^ L)
        ≤ (sqrtK L B) ^ (8 ^ L) * (sqrtK L B) ^ (8 ^ L) :=
          Nat.mul_le_mul hNbound (Nat.pow_le_pow_left h2le _)
      _ = ((sqrtK L B) ^ 2) ^ (8 ^ L) := by rw [← mul_pow, sq]
      _ = (paramK L B) ^ (8 ^ L) := by rw [paramK_eq_sq]
  -- Step 3: combine
  set U := paramX L B ℓ * paramNStep L B (ℓ - 1) *
    ((∏ j ∈ Finset.range ℓ, paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))
  have hbase : 2 * paramX L B ℓ * paramNStep L B (ℓ - 1) *
      ((∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j)) = 2 * U := by
    simp only [U]; ring
  rw [hbase]
  calc paramN L B (ℓ - 1) * (2 * U) ^ (8 ^ L)
      = (paramN L B (ℓ - 1) * 2 ^ (8 ^ L)) * U ^ (8 ^ L) := by rw [mul_pow]; ring
    _ ≤ (paramK L B) ^ (8 ^ L) * U ^ (8 ^ L) := Nat.mul_le_mul_right _ hN2
    _ = (paramK L B * U) ^ (8 ^ L) := by rw [← mul_pow]
    _ ≤ (paramN L B (ℓ - 1)) ^ (8 ^ L) := Nat.pow_le_pow_left hKstep _

/-- `2 * deltaExp L B ℓ ≤ paramNStep L B (ℓ - 1) * paramTheta L B (ℓ - 1)` for `2 ≤ ℓ < L`,
implying `Δ_ℓ^2 ≤ 2^(n_{ℓ-1} Θ_{ℓ-1})` in Lemma 4.15 (`lem:size-c`). -/
theorem two_deltaExp_le_nStep_mul_theta {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B)
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L) :
    2 * deltaExp L B ℓ ≤ paramNStep L B (ℓ - 1) * paramTheta L B (ℓ - 1) := by
  have hpos8 : 0 < 8 ^ (L * (ℓ - 1)) := pow_pos (by norm_num) _
  suffices h : 2 * deltaExp L B ℓ * 8 ^ (L * (ℓ - 1)) ≤
      paramNStep L B (ℓ - 1) * (paramTheta L B (ℓ - 1) * 8 ^ (L * (ℓ - 1))) by
    nlinarith
  rw [paramTheta_mul_eight_pow (by omega)]
  have hX : ∏ j ∈ Finset.range (ℓ - 1 + 1), paramX L B j =
      (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) * paramX L B (ℓ - 1) := by
    rw [Finset.prod_range_succ]
  have hN1 : paramNStep L B (ℓ - 1) * ∏ j ∈ Finset.Icc 1 (ℓ - 1 - 1), paramNStep L B j =
      ∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j := by
    have hIcc : Finset.Icc 1 (ℓ - 1) = insert (ℓ - 1) (Finset.Icc 1 (ℓ - 1 - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp; omega)]
  have hNall : ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j =
      (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) *
        (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j) := by
    have hdisj : Disjoint (Finset.Icc 1 (ℓ - 1)) (Finset.Icc ℓ (L - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    have hunion : Finset.Icc 1 (L - 1) = Finset.Icc 1 (ℓ - 1) ∪ Finset.Icc ℓ (L - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.prod_union hdisj]
  -- Core inequality: `8 * sqrtK * 8^(L*(ℓ-1)) * (n_ℓ..n_{L-1}) ≤ x_{ℓ-1}`
  have hcore : 8 * sqrtK L B * 8 ^ (L * (ℓ - 1)) *
      (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j) ≤ paramX L B (ℓ - 1) := by
    have h8le : 8 * 8 ^ (L * (ℓ - 1)) ≤ sqrtK L B := by
      have hℓm : ℓ - 1 + 1 ≤ L := by omega
      have hexp : 1 + L * (ℓ - 1) ≤ L ^ 2 := by nlinarith
      calc 8 * 8 ^ (L * (ℓ - 1)) = 8 ^ (1 + L * (ℓ - 1)) := by rw [pow_add, pow_one]
        _ ≤ 8 ^ (L ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ sqrtK L B := sqrtK_ge_eight_pow (by omega) hB
    have hcoeff : 8 * sqrtK L B * 8 ^ (L * (ℓ - 1)) ≤ paramK L B := by
      rw [paramK_eq_sq, sq]
      calc 8 * sqrtK L B * 8 ^ (L * (ℓ - 1))
          = sqrtK L B * (8 * 8 ^ (L * (ℓ - 1))) := by ring
        _ ≤ sqrtK L B * sqrtK L B := Nat.mul_le_mul_left _ h8le
    have hprod := prod_paramNStep_eq_pow (L := L) (B := B) (a := ℓ) (c := L - 1)
      (by omega) (by omega)
    have h0 : L - (L - 1) - 1 = 0 := by omega
    rw [h0, Nat.Ico_zero_eq_range] at hprod
    calc 8 * sqrtK L B * 8 ^ (L * (ℓ - 1)) * (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j)
        ≤ paramK L B * (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = (paramK L B) ^ (4 * (∑ u ∈ Finset.range (L - ℓ), 8 ^ u) + 1) := by
          rw [hprod, ← pow_succ']
      _ ≤ paramX L B (ℓ - 1) := by
          rw [paramX_eq, show L - (ℓ - 1) - 1 = L - ℓ by omega]
          refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
          have h7 := seven_mul_sum_pow_eight (L - ℓ)
          have h1 : 1 ≤ ∑ u ∈ Finset.range (L - ℓ), 8 ^ u := by
            have := Finset.single_le_sum (f := fun i ↦ 8 ^ i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (by omega : 0 < L - ℓ))
            simpa using this
          omega
  rw [deltaExp_eq, hNall, hX]
  calc 2 * (4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
        ((∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j) *
          (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j))) * 8 ^ (L * (ℓ - 1))
      = (8 * sqrtK L B * 8 ^ (L * (ℓ - 1)) * (∏ j ∈ Finset.Icc ℓ (L - 1), paramNStep L B j)) *
          ((∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
            (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j)) := by ring
    _ ≤ paramX L B (ℓ - 1) *
          ((∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
            (∏ j ∈ Finset.Icc 1 (ℓ - 1), paramNStep L B j)) :=
        Nat.mul_le_mul_right _ hcore
    _ = paramNStep L B (ℓ - 1) *
          ((∏ j ∈ Finset.range (ℓ - 1), paramX L B j) * paramX L B (ℓ - 1) *
            (∏ j ∈ Finset.Icc 1 (ℓ - 1 - 1), paramNStep L B j)) := by
        rw [← hN1]; ring

/-- `8 * x_ℓ ≤ Δ_ℓ` for `2 ≤ ℓ ≤ L`, used in Lemma 4.14 (`lem:sequence`) for
`(1 - 1/x)^t - 2/Δ ≥ (1 - 1/x)^(t+1)`. -/
theorem eight_mul_x_le_delta {L B ℓ : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    8 * paramX L B ℓ ≤ paramDelta L B ℓ := by
  have hx_le_n : paramX L B ℓ ≤ ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j := by
    have hmem : ℓ - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr (by omega)
    have hdvd : paramNStep L B (ℓ - 1) ∣ ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j :=
      Finset.dvd_prod_of_mem _ hmem
    have hle1 : paramNStep L B (ℓ - 1) ≤ ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j :=
      Nat.le_of_dvd (prod_paramNStep_pos (by omega) hB _ _) hdvd
    have hle2 : paramX L B ℓ ≤ paramNStep L B (ℓ - 1) := by
      rw [paramX_eq, paramNStep_eq]
      refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
      have hsub : L - ℓ - 1 ≤ L - (ℓ - 1) - 1 := by omega
      have hpow : 8 ^ (L - ℓ - 1) ≤ 8 ^ (L - (ℓ - 1) - 1) :=
        Nat.pow_le_pow_right (by norm_num) hsub
      omega
    exact le_trans hle2 hle1
  have h1 : 4 * paramX L B ℓ ≤ deltaExp L B ℓ := by
    rw [deltaExp_eq]
    have hsq : 1 ≤ sqrtK L B := sqrtK_pos (by omega) hB
    have hxp : 1 ≤ ∏ j ∈ Finset.range (ℓ - 1), paramX L B j :=
      prod_paramX_pos (by omega) hB _
    have hmul : 4 ≤ 4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) := by
      calc 4 = 4 * 1 * 1 := by ring
        _ ≤ 4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsq) hxp
    exact Nat.mul_le_mul hmul hx_le_n
  have hxpos : 1 ≤ paramX L B ℓ := paramX_pos (by omega) hB ℓ
  -- `8 * x ≤ 2^(4 * x)` for all `x ≥ 1`
  have h8x : 8 * paramX L B ℓ ≤ 2 ^ (4 * paramX L B ℓ) := by
    have hstep : ∀ n : ℕ, 1 ≤ n → 8 * n ≤ 2 ^ (4 * n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => norm_num
        | succ m =>
          have hih := ih (by omega)
          rw [show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by ring, pow_add]
          omega
    exact hstep _ hxpos
  rw [paramDelta_eq]
  exact le_trans h8x (Nat.pow_le_pow_right (by norm_num) h1)

/-- `N_{i-1} * (x_i ⋯ x_{ℓ-1}) ≤ (x_0 ⋯ x_{ℓ-1}) * (n_1 ⋯ n_{L-1})` for `1 ≤ i ≤ ℓ - 1 < L`,
used in Lemma 4.16 (`lem:count1`). -/
theorem count1_term_le {L B ℓ i : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B)
    (hℓL : ℓ < L) (hi1 : 1 ≤ i) (hiℓ : i < ℓ) :
    paramN L B (i - 1) * (∏ j ∈ Finset.Ico i ℓ, paramX L B j) ≤
      (∏ j ∈ Finset.range ℓ, paramX L B j) * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
  have hXsplit : ∏ j ∈ Finset.range ℓ, paramX L B j =
      (∏ j ∈ Finset.range i, paramX L B j) * (∏ j ∈ Finset.Ico i ℓ, paramX L B j) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.prod_Ico_consecutive _ (Nat.zero_le i) (le_of_lt hiℓ)]
  have hNsplit : ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j =
      (∏ j ∈ Finset.Icc 1 (i - 1), paramNStep L B j) *
        (∏ j ∈ Finset.Icc i (L - 1), paramNStep L B j) := by
    have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i (L - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    have hunion : Finset.Icc 1 (L - 1) = Finset.Icc 1 (i - 1) ∪ Finset.Icc i (L - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.prod_union hdisj]
  -- Reduce to `paramM L B ≤ (x_0..x_{i-1}) * (n_i..n_{L-1})`
  have hm_le : paramM L B ≤
      (∏ j ∈ Finset.range i, paramX L B j) * (∏ j ∈ Finset.Icc i (L - 1), paramNStep L B j) := by
    rw [paramM_eq, prod_paramX_eq_pow (by omega),
      prod_paramNStep_eq_pow (by omega) (by omega), ← pow_add]
    have h0 : L - (L - 1) - 1 = 0 := by omega
    rw [h0, Nat.Ico_zero_eq_range]
    refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
    have hsplit := sum_range_eq_add_Ico (fun u ↦ 8 ^ u) (c := L - i) (b := L) (by omega)
    have h1 : 1 ≤ ∑ u ∈ Finset.range (L - i), 8 ^ u := by
      have := Finset.single_le_sum (f := fun u ↦ 8 ^ u) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : 0 < L - i))
      simpa using this
    rw [hsplit]
    omega
  rw [paramN_eq, hXsplit, hNsplit]
  calc paramM L B * (∏ j ∈ Finset.Icc 1 (i - 1), paramNStep L B j) *
        (∏ j ∈ Finset.Ico i ℓ, paramX L B j)
      ≤ ((∏ j ∈ Finset.range i, paramX L B j) * (∏ j ∈ Finset.Icc i (L - 1), paramNStep L B j)) *
          (∏ j ∈ Finset.Icc 1 (i - 1), paramNStep L B j) *
          (∏ j ∈ Finset.Ico i ℓ, paramX L B j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_le)
    _ = (∏ j ∈ Finset.range i, paramX L B j) * (∏ j ∈ Finset.Ico i ℓ, paramX L B j) *
          ((∏ j ∈ Finset.Icc 1 (i - 1), paramNStep L B j) *
            (∏ j ∈ Finset.Icc i (L - 1), paramNStep L B j)) := by ring

/-- `8 * x_ℓ ≤ x_{ℓ-1}` for `1 ≤ ℓ < L`, implying `2 * x_ℓ * deltaExp L B ℓ ≤ sqrtK * ...`
in Lemma 4.10 (`lem:size1`). -/
theorem eight_mul_x_le_x_pred {L B ℓ : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ < L) :
    8 * paramX L B ℓ ≤ paramX L B (ℓ - 1) := by
  have hK8 : 8 ≤ paramK L B := by
    have := paramK_ge_64 (L := L) (B := B) (by omega) hB; omega
  calc 8 * paramX L B ℓ
      ≤ paramK L B * paramX L B ℓ := Nat.mul_le_mul_right _ hK8
    _ = (paramK L B) ^ (8 ^ (L - ℓ - 1) + 1) := by rw [paramX_eq, pow_succ']
    _ ≤ paramX L B (ℓ - 1) := by
        rw [paramX_eq, show L - (ℓ - 1) - 1 = (L - ℓ - 1) + 1 by omega]
        refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
        rw [pow_succ]
        have h1 : 1 ≤ 8 ^ (L - ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega

/-- `2 * x_ℓ * deltaExp L B ℓ ≤ sqrtK * (x_0 ⋯ x_{ℓ-1}) * (n_1 ⋯ n_{L-1})` for Lemma 4.10
(`lem:size1`). -/
theorem two_x_mul_deltaExp_le {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B)
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L) :
    2 * paramX L B ℓ * deltaExp L B ℓ ≤
      sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
  have hX : ∏ j ∈ Finset.range ℓ, paramX L B j =
      (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) * paramX L B (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.prod_range_succ]
  rw [deltaExp_eq, hX]
  have h8 := eight_mul_x_le_x_pred (L := L) (B := B) (by omega) hB (by omega) hℓL
  calc 2 * paramX L B ℓ *
        (4 * sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j))
      = (8 * paramX L B ℓ) * (sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) := by ring
    _ ≤ paramX L B (ℓ - 1) * (sqrtK L B * (∏ j ∈ Finset.range (ℓ - 1), paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) := Nat.mul_le_mul_right _ h8
    _ = sqrtK L B * ((∏ j ∈ Finset.range (ℓ - 1), paramX L B j) * paramX L B (ℓ - 1)) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by ring

/-- `2 * B * L^2 * N_{ℓ-1} * x_ℓ ≤ sqrtK * (x_0 ⋯ x_{ℓ-1}) * (n_1 ⋯ n_{L-1})` for Lemma 4.12
(`lem:size2`). -/
theorem size2_exp_le {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L) :
    2 * B * L ^ 2 * paramN L B (ℓ - 1) * paramX L B ℓ ≤
      sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
  have hN : paramN L B (ℓ - 1) * paramX L B ℓ ≤
      (∏ j ∈ Finset.range ℓ, paramX L B j) * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by
    rw [paramN_eq_pow (by omega) (by omega), paramX_eq,
      prod_paramX_eq_pow (by omega), prod_paramNStep_all_eq_pow (by omega), ← pow_add, ← pow_add]
    refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
    have hsplit1 := sum_range_eq_add_Ico (fun u ↦ 8 ^ u) (c := L - ℓ) (b := L) (by omega)
    have hsplit2 := sum_range_eq_add_Ico (fun u ↦ 8 ^ u) (c := L - ℓ) (b := L - 1) (by omega)
    have hsplit3 := sum_range_eq_add_Ico (fun u ↦ 8 ^ u) (c := L - ℓ - 1) (b := L - ℓ) (by omega)
    have hIco_eq : L - (ℓ - 1) - 1 = L - ℓ := by omega
    have hsingle : ∑ u ∈ Finset.Ico (L - ℓ - 1) (L - ℓ), 8 ^ u = 8 ^ (L - ℓ - 1) := by
      have : Finset.Ico (L - ℓ - 1) (L - ℓ) = {L - ℓ - 1} := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton]
    have h8ge : 1 ≤ 8 ^ (L - ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [hIco_eq, hsplit1, hsplit2, hsplit3, hsingle]
    omega
  have hcoeff := two_mul_B_mul_L_sq_le_sqrtK (L := L) (B := B) (by omega) hB
  calc 2 * B * L ^ 2 * paramN L B (ℓ - 1) * paramX L B ℓ
      = (2 * B * L ^ 2) * (paramN L B (ℓ - 1) * paramX L B ℓ) := by ring
    _ ≤ sqrtK L B * ((∏ j ∈ Finset.range ℓ, paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) :=
        Nat.mul_le_mul hcoeff hN
    _ = sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) := by ring

/-! ## Prompt-Length Upper Bound for Theorem 1.1 (`thm:main`) -/

/-- For `L ≥ 2, B ≥ 1`, the total prompt length `P.promptLen` of `SeqCompParams.canonical L B`
is at most `2 * paramN L B (L - 1)`. -/
theorem canonical_promptLen_le_two_mul_N {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) :
    (SeqCompParams.canonical L B (by omega) hB).promptLen ≤ 2 * paramN L B (L - 1) := by
  rw [SeqCompParams.promptLen_eq]
  -- Bound each `N k` for `k < L - 1` by `N (L - 1) / K`
  have hN_le : ∀ k : Fin L, k.val < L - 1 →
      paramK L B * (SeqCompParams.canonical L B (by omega) hB).N k.val ≤
        paramN L B (L - 1) := by
    intro k hk
    rw [SeqCompParams.canonical_N (by omega) hB (by omega),
      paramN_eq_pow (by omega) (by omega), paramN_eq_pow (by omega) (by omega), ← pow_succ']
    refine Nat.pow_le_pow_right (paramK_pos (by omega) hB) ?_
    have hsub : Finset.Ico (L - k.val - 1) (L - 1) ⊆ Finset.Ico (L - (L - 1) - 1) (L - 1) := by
      intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
    have h0mem : 0 ∈ Finset.Ico (L - (L - 1) - 1) (L - 1) := by
      rw [Finset.mem_Ico]; omega
    have h0not : 0 ∉ Finset.Ico (L - k.val - 1) (L - 1) := by
      rw [Finset.mem_Ico]; omega
    have hsum := Finset.sum_le_sum_of_subset (f := fun u ↦ 8 ^ u)
      (Finset.insert_subset h0mem hsub)
    rw [Finset.sum_insert h0not] at hsum
    simp only [pow_zero] at hsum
    omega
  have hLleK : L + 2 ≤ paramK L B := by
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h8 : L + 2 ≤ 8 ^ (L ^ 2) := by
      have : ∀ t : ℕ, 1 ≤ t → t + 2 ≤ 8 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ r =>
            have hih := ih (by omega)
            rw [pow_succ]; omega
      exact le_trans (by omega : L + 2 ≤ L ^ 2 + 2) (this (L ^ 2) (by nlinarith))
    have hsq := sqrtK_ge_eight_pow (L := L) (B := B) (by omega) hB
    have hK : sqrtK L B ≤ paramK L B := by
      rw [paramK_eq_sq]; exact Nat.le_self_pow (by omega) _
    omega
  -- Split `∑ k : Fin L` into `k = L - 1` and `k < L - 1`
  have hsplit : ∑ k : Fin L, (SeqCompParams.canonical L B (by omega) hB).N k.val =
      (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
        (SeqCompParams.canonical L B (by omega) hB).N k.val) +
        paramN L B (L - 1) := by
    have hlast : (⟨L - 1, by omega⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hlast]
    rw [SeqCompParams.canonical_N (by omega) hB le_rfl, add_comm]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq,
      Fin.ext_iff]
    omega
  rw [hsplit]
  have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
      (SeqCompParams.canonical L B (by omega) hB).N k.val) + 2 ≤ paramN L B (L - 1) := by
    have hKpos := paramK_pos (L := L) (B := B) (by omega) hB
    suffices hmul : paramK L B *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
          (SeqCompParams.canonical L B (by omega) hB).N k.val) + 2) ≤
        paramK L B * paramN L B (L - 1) by
      exact Nat.le_of_mul_le_mul_left hmul hKpos
    rw [mul_add, Finset.mul_sum]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
        paramK L B * (SeqCompParams.canonical L B (by omega) hB).N k.val ≤
        L * paramN L B (L - 1) := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
            paramK L B * (SeqCompParams.canonical L B (by omega) hB).N k.val
          ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
            paramN L B (L - 1) :=
            Finset.sum_le_sum fun k hk ↦ hN_le k (Finset.mem_filter.mp hk).2
        _ = (Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1)).card * paramN L B (L - 1) := by
            simp
        _ ≤ L * paramN L B (L - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1)).card
                ≤ (Finset.univ : Finset (Fin L)).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ = L := by simp
    have h2K : paramK L B * 2 ≤ 2 * paramN L B (L - 1) := by
      have hKN : paramK L B ≤ paramN L B (L - 1) := by
        rw [paramN_eq_pow (by omega) le_rfl]
        exact le_trans (by simp) (Nat.pow_le_pow_right hKpos (by omega : 1 ≤ _))
      omega
    calc (∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ k.val < L - 1),
            paramK L B * (SeqCompParams.canonical L B (by omega) hB).N k.val) + paramK L B * 2
        ≤ L * paramN L B (L - 1) + 2 * paramN L B (L - 1) := Nat.add_le_add hsum1 h2K
      _ = (L + 2) * paramN L B (L - 1) := by ring
      _ ≤ paramK L B * paramN L B (L - 1) := Nat.mul_le_mul_right _ hLleK
  omega

/-- Explicit prompt-length bound for Theorem 1.1 (`thm:main`): for `L ≥ 2`, `B ≥ 1`, whenever
`B^(2^(4*L)) ≤ n` and `2^(32 * L^2 * 8^L) ≤ n`, the canonical `L-FuncComp` instance fits in a
prompt of length `n`. -/
theorem canonical_promptLen_le_of_bound {L B n : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (hBn : B ^ (2 ^ (4 * L)) ≤ n) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n) :
    (SeqCompParams.canonical L B (by omega) hB).promptLen ≤ n := by
  have h1 := canonical_promptLen_le_two_mul_N hL hB
  -- Bound `2 * paramN L B (L - 1)` by `B^(2^(4L)/2) * 2^(16 * L^2 * 8^L)`
  set E := ((∑ u ∈ Finset.range L, 8 ^ u) + 1) + 4 * ∑ u ∈ Finset.range (L - 1), 8 ^ u
  have hN_eq : paramN L B (L - 1) = (paramK L B) ^ E := by
    have h := paramN_eq_pow (L := L) (B := B) (ℓ := L - 1) (by omega) le_rfl
    have h0 : L - (L - 1) - 1 = 0 := by omega
    rw [h0, Nat.Ico_zero_eq_range] at h
    exact h
  -- Prove `E ≤ 2 * 8^(L-1)` and `16 * E ≤ 2^(4 * L)`
  have hE_le : E ≤ 2 * 8 ^ (L - 1) := by
    have h7L := seven_mul_sum_pow_eight L
    have h7Lm1 := seven_mul_sum_pow_eight (L - 1)
    have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h8ge : 8 ≤ 8 ^ (L - 1) := by
      calc 8 = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h16E : 16 * E ≤ 2 ^ (4 * L) := by
    have h2_4L : 2 ^ (4 * L) = 16 ^ L := by rw [show 4 * L = 4 * L from rfl, pow_mul]; norm_num
    have h8_le : 4 * 8 ^ L ≤ 16 ^ L := by
      have : ∀ k : ℕ, 2 ≤ k → 4 * 8 ^ k ≤ 16 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => omega
          | succ r =>
            cases r with
            | zero => norm_num
            | succ q =>
              have := ih (by omega)
              rw [pow_succ, pow_succ]; omega
      exact this L hL
    have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h16E' : 16 * E ≤ 4 * 8 ^ L := by
      have hmul : 16 * E ≤ 16 * (2 * 8 ^ (L - 1)) := Nat.mul_le_mul_left 16 hE_le
      calc 16 * E ≤ 16 * (2 * 8 ^ (L - 1)) := hmul
        _ = 4 * (8 * 8 ^ (L - 1)) := by ring
        _ = 4 * 8 ^ L := by rw [← h8L]
    rw [h2_4L]
    exact le_trans h16E' h8_le
  -- Split `paramK L B = B^8 * (L^8 * 8^(2 * L^2))`
  have hKsplit : paramK L B = B ^ 8 * (L ^ 8 * 8 ^ (2 * L ^ 2)) := by
    rw [paramK_eq, mul_pow]; ring
  have hBpart : (B ^ (8 * E)) ^ 2 ≤ n := by
    rw [← pow_mul, show 8 * E * 2 = 16 * E by ring]
    exact le_trans (Nat.pow_le_pow_right hB h16E) hBn
  have hLpart : (2 * (L ^ 8 * 8 ^ (2 * L ^ 2)) ^ E) ^ 2 ≤ n := by
    have hL2 : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
    have hfac : L ^ 8 * 8 ^ (2 * L ^ 2) ≤ 2 ^ (14 * L ^ 2) := by
      calc L ^ 8 * 8 ^ (2 * L ^ 2)
          ≤ (2 ^ L) ^ 8 * (2 ^ 3) ^ (2 * L ^ 2) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_left hL2 8) ?_
            norm_num
        _ = 2 ^ (8 * L + 6 * L ^ 2) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ (14 * L ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hexp_all : 2 + 2 * (14 * L ^ 2 * E) ≤ 32 * L ^ 2 * 8 ^ L := by
      have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      have hE_mul : 14 * L ^ 2 * E ≤ 14 * L ^ 2 * (2 * 8 ^ (L - 1)) :=
        Nat.mul_le_mul_left _ hE_le
      have h8ge : 8 ≤ 8 ^ (L - 1) := by
        calc 8 = 8 ^ 1 := by norm_num
          _ ≤ 8 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    calc (2 * (L ^ 8 * 8 ^ (2 * L ^ 2)) ^ E) ^ 2
        ≤ (2 * (2 ^ (14 * L ^ 2)) ^ E) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hfac E)) 2
      _ = 2 ^ (2 + 2 * (14 * L ^ 2 * E)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (32 * L ^ 2 * 8 ^ L) := Nat.pow_le_pow_right (by norm_num) hexp_all
      _ ≤ n := hnL
  have hsq : (2 * paramN L B (L - 1)) ^ 2 ≤ n ^ 2 := by
    calc (2 * paramN L B (L - 1)) ^ 2
        = (B ^ (8 * E)) ^ 2 * (2 * (L ^ 8 * 8 ^ (2 * L ^ 2)) ^ E) ^ 2 := by
            rw [hN_eq, hKsplit, mul_pow, ← pow_mul]; ring
      _ ≤ n * n := Nat.mul_le_mul hBpart hLpart
      _ = n ^ 2 := (sq n).symm
  have h2N : 2 * paramN L B (L - 1) ≤ n := by
    by_contra hlt
    push Not at hlt
    have : n ^ 2 < (2 * paramN L B (L - 1)) ^ 2 := by nlinarith
    omega
  exact le_trans h1 h2N

end Papers.arxiv_2412_02975
end
