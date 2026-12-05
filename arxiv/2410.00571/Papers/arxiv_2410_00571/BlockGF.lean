module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00571.BlockAlgebra
public import Papers.arxiv_2410_00571.Runs

/-!
# Block Generating Series, Kong Connections, and Upper-Optional Polynomials

This module develops the single-state block generating series `blockGF1`, `blockGF2`, `blockGF3`,
their algebraic evaluations on Kong's block-interaction matrices, and the general upper-optional
numerator and denominator polynomials `generalBlockPoly`, `generalRunProdPoly`,
`generalDoubleGFDenPoly`, and `generalWaitingDenPoly` (Section 2 of `arXiv:2410.00571v1`).

## Main declarations

* `Papers.«arxiv-2410.00571».blockGF1`, `Papers.«arxiv-2410.00571».blockGF2`,
  `Papers.«arxiv-2410.00571».blockGF3`,
  `Papers.«arxiv-2410.00571».blockGF1_add_blockGF2_add_blockGF3`: single-state block generating
  series in `PowerSeries ℝ`, their coefficient formulas, and their rational sum identity.
* `Papers.«arxiv-2410.00571».kongGF_twoState_blockGF_eq`,
  `Papers.«arxiv-2410.00571».kongRightEnd_twoState_blockGF_eq`,
  `Papers.«arxiv-2410.00571».kongRightEnd_step_blockGF_eq`,
  `Papers.«arxiv-2410.00571».kongGF_multiState_step_blockGF_eq`: algebraic evaluations of Kong's
  block-interaction generating series on `blockGF1`, `blockGF2`, and `blockGF3`.
* `Papers.«arxiv-2410.00571».generalBlockPoly`, `Papers.«arxiv-2410.00571».generalRunProdPoly`,
  `Papers.«arxiv-2410.00571».generalDoubleGFDenPoly`,
  `Papers.«arxiv-2410.00571».generalWaitingDenPoly`: denominator and numerator polynomials for
  arbitrary upper-bound profiles `Fin m → Option ℕ`.

## Source correspondence

* Section 2 (`\label{11:sec2}`, `\label{11:th1}` of `arXiv:2410.00571v1`).
-/

public section

namespace Papers.arxiv_2410_00571


private lemma constantCoeff_one_sub_C_mul_X (p : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C p * PowerSeries.X) = 1 := by
  simp

private lemma constantCoeff_one_sub_C_mul_X_ne_zero (p : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C p * PowerSeries.X) ≠ 0 := by
  rw [constantCoeff_one_sub_C_mul_X]; exact one_ne_zero

private lemma one_sub_C_mul_X_inv_eq (p : ℝ) :
    (1 - PowerSeries.C p * PowerSeries.X)⁻¹ = PowerSeries.mk (fun n ↦ p ^ n) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_one_sub_C_mul_X_ne_zero p)]
  ext n
  have h1 : (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  nth_rw 1 [h1]
  rw [mul_comm (PowerSeries.mk _ * PowerSeries.C p), PowerSeries.coeff_X_pow_mul']
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_mul_C, pow_succ]

private lemma coeff_pow_mul_one_sub_inv (p : ℝ) (d n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.C p * PowerSeries.X) ^ d * (1 - PowerSeries.C p * PowerSeries.X)⁻¹) =
      if d ≤ n then p ^ n else 0 := by
  rw [one_sub_C_mul_X_inv_eq, mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hdn
  · simp only [PowerSeries.coeff_mk, ← pow_add, Nat.add_sub_of_le hdn]
  · simp

private lemma inv_mul_inv_eq {A B : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    A⁻¹ * B⁻¹ = (A * B)⁻¹ := by
  have hAB : PowerSeries.constantCoeff (A * B) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA hB
  rw [PowerSeries.eq_inv_iff_mul_eq_one hAB]
  calc
    (A⁻¹ * B⁻¹) * (A * B) = (A⁻¹ * A) * (B⁻¹ * B) := by ring
    _ = 1 := by rw [PowerSeries.inv_mul_cancel A hA, PowerSeries.inv_mul_cancel B hB, mul_one]

private lemma mul_inv_eq_mul_inv_iff {A B C D : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B ≠ 0) (hD : PowerSeries.constantCoeff D ≠ 0) :
    A * B⁻¹ = C * D⁻¹ ↔ A * D = C * B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      A * D = A * (B⁻¹ * B) * D := by rw [PowerSeries.inv_mul_cancel B hB, mul_one]
      _ = (A * B⁻¹) * D * B := by ring
      _ = C * (D⁻¹ * D) * B := by rw [h]; ring
      _ = C * B := by rw [PowerSeries.inv_mul_cancel D hD, mul_one]
  · calc
      A * B⁻¹ = A * (D * D⁻¹) * B⁻¹ := by rw [PowerSeries.mul_inv_cancel D hD, mul_one]
      _ = (A * D) * B⁻¹ * D⁻¹ := by ring
      _ = C * (B * B⁻¹) * D⁻¹ := by rw [h]; ring
      _ = C * D⁻¹ := by rw [PowerSeries.mul_inv_cancel B hB, mul_one]

/-- Single-state block generating series $g_i^{(1)} = \frac{p z - (p z)^\ell}{1 - p z}$ for blocks
of length $1 \le j \le \ell - 1$. -/
noncomputable def blockGF1 (p : ℝ) (ℓ : ℕ) : PowerSeries ℝ :=
  (PowerSeries.C p * PowerSeries.X - (PowerSeries.C p * PowerSeries.X) ^ ℓ) *
    (1 - PowerSeries.C p * PowerSeries.X)⁻¹

/-- Unfolding identity for `blockGF1`. -/
theorem blockGF1_def (p : ℝ) (ℓ : ℕ) :
    blockGF1 p ℓ =
      (PowerSeries.C p * PowerSeries.X - (PowerSeries.C p * PowerSeries.X) ^ ℓ) *
        (1 - PowerSeries.C p * PowerSeries.X)⁻¹ := by rfl

/-- Single-state block generating series $g_i^{(2)} = \frac{(p z)^{k + 1}}{1 - p z}$ for blocks of
length $j \ge k + 1$. -/
noncomputable def blockGF2 (p : ℝ) (k : ℕ) : PowerSeries ℝ :=
  (PowerSeries.C p * PowerSeries.X) ^ (k + 1) * (1 - PowerSeries.C p * PowerSeries.X)⁻¹

/-- Unfolding identity for `blockGF2`. -/
theorem blockGF2_def (p : ℝ) (k : ℕ) :
    blockGF2 p k =
      (PowerSeries.C p * PowerSeries.X) ^ (k + 1) *
        (1 - PowerSeries.C p * PowerSeries.X)⁻¹ := by rfl

/-- Single-state block generating series $g_i^{(3)} = \frac{(p z)^\ell - (p z)^{k + 1}}{1 - p z}$
for blocks of length $\ell \le j \le k$. -/
noncomputable def blockGF3 (p : ℝ) (ℓ k : ℕ) : PowerSeries ℝ :=
  (blockDiffPoly p ℓ k).toPowerSeries * (1 - PowerSeries.C p * PowerSeries.X)⁻¹

/-- Unfolding identity for `blockGF3`. -/
theorem blockGF3_def (p : ℝ) (ℓ k : ℕ) :
    blockGF3 p ℓ k =
      (blockDiffPoly p ℓ k).toPowerSeries * (1 - PowerSeries.C p * PowerSeries.X)⁻¹ := by rfl

/-- For `1 ≤ ℓ`, `blockGF1 p ℓ` has zero constant coefficient. -/
theorem constantCoeff_blockGF1 (p : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PowerSeries.constantCoeff (blockGF1 p ℓ) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  simp [blockGF1, pow_add]

@[simp, grind =]
theorem constantCoeff_blockGF2 (p : ℝ) (k : ℕ) :
    PowerSeries.constantCoeff (blockGF2 p k) = 0 := by
  simp [blockGF2, pow_succ]

/-- For `1 ≤ ℓ`, `blockGF3 p ℓ k` has zero constant coefficient. -/
theorem constantCoeff_blockGF3 (p : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    PowerSeries.constantCoeff (blockGF3 p ℓ k) = 0 := by
  rw [blockGF3, map_mul, Polynomial.constantCoeff_coe, coeff_zero_blockDiffPoly p hℓ, zero_mul]

/-- Coefficient expansion of `blockGF1 p ℓ` when `1 ≤ ℓ`. -/
theorem coeff_blockGF1 (p : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    PowerSeries.coeff n (blockGF1 p ℓ) = if 1 ≤ n ∧ n < ℓ then p ^ n else 0 := by
  have h1 : PowerSeries.C p * PowerSeries.X = (PowerSeries.C p * PowerSeries.X) ^ 1 :=
    (pow_one _).symm
  rw [blockGF1, sub_mul, map_sub]
  nth_rw 1 [h1]
  rw [coeff_pow_mul_one_sub_inv, coeff_pow_mul_one_sub_inv]
  by_cases hn1 : 1 ≤ n
  · by_cases hnℓ : n < ℓ
    · simp [hn1, hnℓ, Nat.not_le.mpr hnℓ]
    · simp [hn1, hnℓ, Nat.not_lt.mp hnℓ]
  · have hnℓ : ¬ ℓ ≤ n := by omega
    simp [hn1, hnℓ]

@[simp, grind =]
theorem coeff_blockGF2 (p : ℝ) (k n : ℕ) :
    PowerSeries.coeff n (blockGF2 p k) = if k + 1 ≤ n then p ^ n else 0 :=
  coeff_pow_mul_one_sub_inv p (k + 1) n

/-- Coefficient expansion of `blockGF3 p ℓ k` when `ℓ ≤ k`. -/
theorem coeff_blockGF3 (p : ℝ) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (n : ℕ) :
    PowerSeries.coeff n (blockGF3 p ℓ k) = if ℓ ≤ n ∧ n ≤ k then p ^ n else 0 := by
  rw [blockGF3, toPowerSeries_blockDiffPoly, sub_mul, map_sub,
    coeff_pow_mul_one_sub_inv, coeff_pow_mul_one_sub_inv]
  by_cases hℓn : ℓ ≤ n
  · by_cases hnk : n ≤ k
    · simp [hℓn, hnk, show ¬ k + 1 ≤ n by omega]
    · simp [hℓn, hnk, show k + 1 ≤ n by omega]
  · simp [hℓn, show ¬ k + 1 ≤ n by omega]

/-- Sum identity $g_i^{(1)} + g_i^{(2)} + g_i^{(3)} = \frac{p z}{1 - p z}$ in `PowerSeries ℝ`. -/
theorem blockGF1_add_blockGF2_add_blockGF3 (p : ℝ) (ℓ k : ℕ) :
    blockGF1 p ℓ + blockGF2 p k + blockGF3 p ℓ k =
      (PowerSeries.C p * PowerSeries.X) * (1 - PowerSeries.C p * PowerSeries.X)⁻¹ := by
  rw [blockGF1, blockGF2, blockGF3, toPowerSeries_blockDiffPoly]
  ring

private lemma one_add_C_mul_X_mul_inv (p : ℝ) :
    1 + (PowerSeries.C p * PowerSeries.X) * (1 - PowerSeries.C p * PowerSeries.X)⁻¹ =
      (1 - PowerSeries.C p * PowerSeries.X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_one_sub_C_mul_X_ne_zero p), add_mul, one_mul,
    mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_one_sub_C_mul_X_ne_zero p), mul_one]
  ring

private lemma toPowerSeries_doubleGFDenPoly_two (p : Fin 2 → ℝ) (ℓ k : Fin 2 → ℕ) (w : ℝ) :
    (doubleGFDenPoly 2 p ℓ k w).toPowerSeries =
      1 - PowerSeries.X -
        PowerSeries.C (w - 1) *
          (blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries *
          (blockDiffPoly (p 1) (ℓ 1) (k 1)).toPowerSeries := by
  have hint : internalFactorPoly 2 p = 1 := by
    rw [internalFactorPoly_def]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  rw [doubleGFDenPoly_def, hint, mul_one, runProdPoly_def, Fin.prod_univ_two]
  push_cast
  ring

/-- Evaluating Kong's $6 \times 6$ two-state block-interaction generating series on
`blockGF1`, `blockGF2`, and `blockGF3` when `p 0 + p 1 = 1` yields
`(doubleGFDenPoly 2 p ℓ k w).toPowerSeries⁻¹`. -/
theorem kongGF_twoState_blockGF_eq {p : Fin 2 → ℝ} (hp : p 0 + p 1 = 1)
    {ℓ k : Fin 2 → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (w : ℝ) :
    kongGF
        ![blockGF1 (p 0) (ℓ 0), blockGF2 (p 0) (k 0), blockGF3 (p 0) (ℓ 0) (k 0),
          blockGF1 (p 1) (ℓ 1), blockGF2 (p 1) (k 1), blockGF3 (p 1) (ℓ 1) (k 1)]
        (twoStateInteraction w) =
      (doubleGFDenPoly 2 p ℓ k w).toPowerSeries⁻¹ := by
  rw [kongGF_twoState w
    (constantCoeff_blockGF1 (p 0) (hℓ 0)) (constantCoeff_blockGF2 (p 0) (k 0))
    (constantCoeff_blockGF3 (p 0) (hℓ 0) (k 0))
    (constantCoeff_blockGF1 (p 1) (hℓ 1)) (constantCoeff_blockGF2 (p 1) (k 1))
    (constantCoeff_blockGF3 (p 1) (hℓ 1) (k 1))]
  simp only [blockGF1_add_blockGF2_add_blockGF3, one_add_C_mul_X_mul_inv]
  set U0 : PowerSeries ℝ := 1 - PowerSeries.C (p 0) * PowerSeries.X
  set U1 : PowerSeries ℝ := 1 - PowerSeries.C (p 1) * PowerSeries.X
  have hU0 : PowerSeries.constantCoeff U0 ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero (p 0)
  have hU1 : PowerSeries.constantCoeff U1 ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero (p 1)
  have hU01 : PowerSeries.constantCoeff (U0 * U1) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hU0 hU1
  set D : PowerSeries ℝ :=
    1 - PowerSeries.C (p 0) * PowerSeries.X * U0⁻¹ * (PowerSeries.C (p 1) * PowerSeries.X * U1⁻¹) -
      PowerSeries.C (w - 1) * blockGF3 (p 0) (ℓ 0) (k 0) * blockGF3 (p 1) (ℓ 1) (k 1)
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D, constantCoeff_blockGF3 (p 0) (hℓ 0) (k 0)]
  rw [inv_mul_inv_eq hU0 hU1, inv_mul_inv_eq hU01 hD0]
  congr 1
  rw [toPowerSeries_doubleGFDenPoly_two p ℓ k w]
  have hU0_inv : U0 * U0⁻¹ = 1 := PowerSeries.mul_inv_cancel U0 hU0
  have hU1_inv : U1 * U1⁻¹ = 1 := PowerSeries.mul_inv_cancel U1 hU1
  have hpX : 1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X =
      1 - PowerSeries.X := by rw [← map_add, hp, map_one, one_mul]
  calc
    U0 * U1 * D
        = U0 * U1 - (PowerSeries.C (p 0) * PowerSeries.X * (U0 * U0⁻¹)) *
            (PowerSeries.C (p 1) * PowerSeries.X * (U1 * U1⁻¹)) -
          PowerSeries.C (w - 1) *
            ((blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries * (U0 * U0⁻¹)) *
            ((blockDiffPoly (p 1) (ℓ 1) (k 1)).toPowerSeries * (U1 * U1⁻¹)) := by
          simp only [D, blockGF3]; ring
    _ = (1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X) -
          PowerSeries.C (w - 1) *
            (blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries *
            (blockDiffPoly (p 1) (ℓ 1) (k 1)).toPowerSeries := by
          rw [hU0_inv, hU1_inv]; simp only [U0, U1]; ring
    _ = _ := by rw [hpX]

/-- Evaluating Kong's $7 \times 7$ two-state right-end block-interaction system on
`blockGF1`, `blockGF2`, and `blockGF3` yields `u`-coefficient
`(runProdPoly 2 p ℓ k).toPowerSeries * (rightEndDenPoly 2 p).toPowerSeries⁻¹`. -/
theorem kongRightEnd_twoState_blockGF_eq (p : Fin 2 → ℝ) {ℓ k : Fin 2 → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (u : ℝ) :
    kongGF
        ![blockGF1 (p 0) (ℓ 0), blockGF2 (p 0) (k 0), blockGF3 (p 0) (ℓ 0) (k 0),
          blockGF1 (p 1) (ℓ 1), blockGF2 (p 1) (k 1), blockGF3 (p 1) (ℓ 1) (k 1),
          blockGF3 (p 1) (ℓ 1) (k 1)]
        (twoStateRightEndInteraction u) =
      kongGF
          ![blockGF1 (p 0) (ℓ 0), blockGF2 (p 0) (k 0), blockGF3 (p 0) (ℓ 0) (k 0),
            blockGF1 (p 1) (ℓ 1), blockGF2 (p 1) (k 1), blockGF3 (p 1) (ℓ 1) (k 1),
            blockGF3 (p 1) (ℓ 1) (k 1)]
          (twoStateRightEndInteraction 0) +
        PowerSeries.C u *
          ((runProdPoly 2 p ℓ k).toPowerSeries * (rightEndDenPoly 2 p).toPowerSeries⁻¹) := by
  rw [kongRightEnd_twoState u
    (constantCoeff_blockGF1 (p 0) (hℓ 0)) (constantCoeff_blockGF2 (p 0) (k 0))
    (constantCoeff_blockGF3 (p 0) (hℓ 0) (k 0))
    (constantCoeff_blockGF1 (p 1) (hℓ 1)) (constantCoeff_blockGF2 (p 1) (k 1))
    (constantCoeff_blockGF3 (p 1) (hℓ 1) (k 1))]
  congr 2
  simp only [blockGF1_add_blockGF2_add_blockGF3, one_add_C_mul_X_mul_inv]
  set U0 : PowerSeries ℝ := 1 - PowerSeries.C (p 0) * PowerSeries.X
  set U1 : PowerSeries ℝ := 1 - PowerSeries.C (p 1) * PowerSeries.X
  have hU0 : PowerSeries.constantCoeff U0 ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero (p 0)
  have hU1 : PowerSeries.constantCoeff U1 ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero (p 1)
  set D : PowerSeries ℝ :=
    1 - PowerSeries.C (p 0) * PowerSeries.X * U0⁻¹ * (PowerSeries.C (p 1) * PowerSeries.X * U1⁻¹)
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hDen0 : PowerSeries.constantCoeff (rightEndDenPoly 2 p).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero 2 p
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hDen0]
  have hDen_eq : (rightEndDenPoly 2 p).toPowerSeries =
      (1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X) * U1 := by
    have hfilt : (Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1)) = {1} := by
      ext i; fin_cases i <;> simp
    rw [rightEndDenPoly_def, hfilt, Finset.prod_singleton, Fin.sum_univ_two]
    push_cast; simp only [map_add, U1]
  have hUD : U0 * U1 * D = 1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X := by
    calc
      U0 * U1 * D = U0 * U1 -
          (PowerSeries.C (p 0) * PowerSeries.X * (U0 * U0⁻¹)) *
            (PowerSeries.C (p 1) * PowerSeries.X * (U1 * U1⁻¹)) := by simp only [D]; ring
      _ = 1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X := by
        rw [PowerSeries.mul_inv_cancel U0 hU0, PowerSeries.mul_inv_cancel U1 hU1]
        simp only [U0, U1]; ring
  have hDinv_cancel : D⁻¹ * (1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X) =
      U0 * U1 := by
    rw [← hUD, mul_comm (U0 * U1) D, ← mul_assoc, PowerSeries.inv_mul_cancel D hD0, one_mul]
  calc
    blockGF3 (p 0) (ℓ 0) (k 0) * blockGF3 (p 1) (ℓ 1) (k 1) * U1⁻¹ * D⁻¹ *
        (rightEndDenPoly 2 p).toPowerSeries
        = (blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries *
            (blockDiffPoly (p 1) (ℓ 1) (k 1)).toPowerSeries *
            U0⁻¹ * U1⁻¹ * U1⁻¹ * U1 *
            (D⁻¹ * (1 - (PowerSeries.C (p 0) + PowerSeries.C (p 1)) * PowerSeries.X)) := by
          rw [hDen_eq]; simp only [blockGF3]; ring
    _ = (blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries *
          (blockDiffPoly (p 1) (ℓ 1) (k 1)).toPowerSeries *
          (U0⁻¹ * U0) * (U1⁻¹ * U1) * (U1⁻¹ * U1) := by
          rw [hDinv_cancel]; ring
    _ = (runProdPoly 2 p ℓ k).toPowerSeries := by
          rw [PowerSeries.inv_mul_cancel U0 hU0, PowerSeries.inv_mul_cancel U1 hU1,
            runProdPoly_def, Fin.prod_univ_two, Polynomial.coe_mul]
          ring

/-- Evaluating Kong's $6 \times 6$ inductive right-end block-interaction step on `Y`, `N`, and
`blockGF1`, `blockGF2`, `blockGF3` for state `Fin.last m` (`1 ≤ m`) yields `u`-coefficient
`(runProdPoly (m + 1) p ℓ k).toPowerSeries * (rightEndDenPoly (m + 1) p).toPowerSeries⁻¹`. -/
theorem kongRightEnd_step_blockGF_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℝ)
    {ℓ k : Fin (m + 1) → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (u : ℝ) :
    let p' := p ∘ Fin.castSucc
    let ℓ' := ℓ ∘ Fin.castSucc
    let k' := k ∘ Fin.castSucc
    let Y := (runProdPoly m p' ℓ' k').toPowerSeries * (rightEndDenPoly m p').toPowerSeries⁻¹
    let N := (PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X) *
        (1 - PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X)⁻¹ - Y
    let pm := p (Fin.last m)
    let ℓm := ℓ (Fin.last m)
    let km := k (Fin.last m)
    kongGF ![N, Y, blockGF1 pm ℓm, blockGF2 pm km, blockGF3 pm ℓm km, blockGF3 pm ℓm km]
        (stepRightEndInteraction u) =
      kongGF ![N, Y, blockGF1 pm ℓm, blockGF2 pm km, blockGF3 pm ℓm km, blockGF3 pm ℓm km]
          (stepRightEndInteraction 0) +
        PowerSeries.C u *
          ((runProdPoly (m + 1) p ℓ k).toPowerSeries *
            (rightEndDenPoly (m + 1) p).toPowerSeries⁻¹) := by
  intro p' ℓ' k' Y N pm ℓm km
  have hℓ' : ∀ i : Fin m, 1 ≤ ℓ' i := fun i ↦ hℓ (Fin.castSucc i)
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    rw [map_mul, Polynomial.constantCoeff_coe, coeff_zero_runProdPoly p' hm hℓ', zero_mul]
  have hN0 : PowerSeries.constantCoeff N = 0 := by simp [N, hY0]
  rw [kongRightEnd_step u hN0 hY0
    (constantCoeff_blockGF1 pm (hℓ (Fin.last m)))
    (constantCoeff_blockGF2 pm km)
    (constantCoeff_blockGF3 pm (hℓ (Fin.last m)) km)]
  congr 2
  have hYN : Y + N = (PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X) *
      (1 - PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X)⁻¹ := by simp only [N]; ring
  rw [hYN, blockGF1_add_blockGF2_add_blockGF3, one_add_C_mul_X_mul_inv]
  set s' : ℝ := ∑ i : Fin m, p' i
  set Us : PowerSeries ℝ := 1 - PowerSeries.C s' * PowerSeries.X
  set Um : PowerSeries ℝ := 1 - PowerSeries.C pm * PowerSeries.X
  have hUs : PowerSeries.constantCoeff Us ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero s'
  have hUm : PowerSeries.constantCoeff Um ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero pm
  set D : PowerSeries ℝ :=
    1 - PowerSeries.C pm * PowerSeries.X * Um⁻¹ * (PowerSeries.C s' * PowerSeries.X * Us⁻¹)
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hI : PowerSeries.constantCoeff (internalFactorPoly (m + 1) p).toPowerSeries ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_internalFactorPoly]; exact one_ne_zero
  have hDen_succ : PowerSeries.constantCoeff (rightEndDenPoly (m + 1) p).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero (m + 1) p
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hDen_succ]
  have hDen_m_eq : (rightEndDenPoly m p').toPowerSeries =
      Us * (internalFactorPoly (m + 1) p).toPowerSeries := by
    rw [rightEndDenPoly_castSucc_eq]
    push_cast; rfl
  have hDen_succ_eq : (rightEndDenPoly (m + 1) p).toPowerSeries =
      (1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X) *
        (internalFactorPoly (m + 1) p).toPowerSeries * Um := by
    rw [rightEndDenPoly_succ p hm, Fin.sum_univ_castSucc]
    push_cast; simp only [map_add, s', p', Function.comp_apply, pm, Um]
  have hUD : Um * Us * D = 1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X := by
    calc
      Um * Us * D = Um * Us -
          (PowerSeries.C pm * PowerSeries.X * (Um * Um⁻¹)) *
            (PowerSeries.C s' * PowerSeries.X * (Us * Us⁻¹)) := by simp only [D]; ring
      _ = 1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X := by
        rw [PowerSeries.mul_inv_cancel Um hUm, PowerSeries.mul_inv_cancel Us hUs]
        simp only [Um, Us]; ring
  have hDinv_cancel : D⁻¹ * (1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X) =
      Um * Us := by
    rw [← hUD, mul_comm (Um * Us) D, ← mul_assoc, PowerSeries.inv_mul_cancel D hD0, one_mul]
  have hY_inv : (rightEndDenPoly m p').toPowerSeries⁻¹ =
      Us⁻¹ * (internalFactorPoly (m + 1) p).toPowerSeries⁻¹ := by
    rw [hDen_m_eq, inv_mul_inv_eq hUs hI]
  calc
    blockGF3 pm ℓm km * Y * Um⁻¹ * D⁻¹ * (rightEndDenPoly (m + 1) p).toPowerSeries
        = (runProdPoly m p' ℓ' k').toPowerSeries * (blockDiffPoly pm ℓm km).toPowerSeries *
            Um⁻¹ * Us⁻¹ * Um⁻¹ * Um *
            ((internalFactorPoly (m + 1) p).toPowerSeries⁻¹ *
              (internalFactorPoly (m + 1) p).toPowerSeries) *
            (D⁻¹ * (1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X)) := by
          simp only [Y, blockGF3, hY_inv, hDen_succ_eq]; ring
    _ = (runProdPoly m p' ℓ' k').toPowerSeries * (blockDiffPoly pm ℓm km).toPowerSeries *
          (Um⁻¹ * Um) * (Um⁻¹ * Um) * (Us⁻¹ * Us) := by
          rw [PowerSeries.inv_mul_cancel _ hI, hDinv_cancel]
          ring
    _ = (runProdPoly (m + 1) p ℓ k).toPowerSeries := by
          rw [PowerSeries.inv_mul_cancel Um hUm, PowerSeries.inv_mul_cancel Us hUs,
            runProdPoly_succ, Polynomial.coe_mul]
          ring

/-- Evaluating Kong's $5 \times 5$ multi-state inductive step matrix on `Y`, `N`, and
`blockGF1`, `blockGF2`, `blockGF3` when `1 ≤ m` and `∑ i, p i = 1` yields
`(internalFactorPoly (m + 1) p).toPowerSeries * (doubleGFDenPoly (m + 1) p ℓ k w).toPowerSeries⁻¹`.
-/
theorem kongGF_multiState_step_blockGF_eq {m : ℕ} (hm : 1 ≤ m) {p : Fin (m + 1) → ℝ}
    (hp_sum : ∑ i : Fin (m + 1), p i = 1) {ℓ k : Fin (m + 1) → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (w : ℝ) :
    let p' := p ∘ Fin.castSucc
    let ℓ' := ℓ ∘ Fin.castSucc
    let k' := k ∘ Fin.castSucc
    let Y := (runProdPoly m p' ℓ' k').toPowerSeries * (rightEndDenPoly m p').toPowerSeries⁻¹
    let N := (PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X) *
        (1 - PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X)⁻¹ - Y
    let pm := p (Fin.last m)
    let ℓm := ℓ (Fin.last m)
    let km := k (Fin.last m)
    kongGF ![N, Y, blockGF1 pm ℓm, blockGF2 pm km, blockGF3 pm ℓm km]
        (multiStateStepInteraction w) =
      (internalFactorPoly (m + 1) p).toPowerSeries *
        (doubleGFDenPoly (m + 1) p ℓ k w).toPowerSeries⁻¹ := by
  intro p' ℓ' k' Y N pm ℓm km
  have hℓ' : ∀ i : Fin m, 1 ≤ ℓ' i := fun i ↦ hℓ (Fin.castSucc i)
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    rw [map_mul, Polynomial.constantCoeff_coe, coeff_zero_runProdPoly p' hm hℓ', zero_mul]
  have hN0 : PowerSeries.constantCoeff N = 0 := by simp [N, hY0]
  rw [kongGF_multiState_step w hN0 hY0
    (constantCoeff_blockGF1 pm (hℓ (Fin.last m)))
    (constantCoeff_blockGF2 pm km)
    (constantCoeff_blockGF3 pm (hℓ (Fin.last m)) km)]
  have hYN_add : 1 + Y + N =
      1 + (PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X) *
        (1 - PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X)⁻¹ := by simp only [N]; ring
  have hYN : Y + N = (PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X) *
      (1 - PowerSeries.C (∑ i : Fin m, p' i) * PowerSeries.X)⁻¹ := by simp only [N]; ring
  rw [hYN_add, hYN, blockGF1_add_blockGF2_add_blockGF3, one_add_C_mul_X_mul_inv,
    one_add_C_mul_X_mul_inv]
  set s' : ℝ := ∑ i : Fin m, p' i
  set Us : PowerSeries ℝ := 1 - PowerSeries.C s' * PowerSeries.X
  set Um : PowerSeries ℝ := 1 - PowerSeries.C pm * PowerSeries.X
  set I : PowerSeries ℝ := (internalFactorPoly (m + 1) p).toPowerSeries
  have hUs : PowerSeries.constantCoeff Us ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero s'
  have hUm : PowerSeries.constantCoeff Um ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero pm
  have hI : PowerSeries.constantCoeff I ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_internalFactorPoly]; exact one_ne_zero
  have hUsUm : PowerSeries.constantCoeff (Us * Um) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hUs hUm
  set D : PowerSeries ℝ :=
    1 - PowerSeries.C s' * PowerSeries.X * Us⁻¹ * (PowerSeries.C pm * PowerSeries.X * Um⁻¹) -
      PowerSeries.C (w - 1) * Y * blockGF3 pm ℓm km
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D, hY0]
  have hUUD : PowerSeries.constantCoeff (Us * Um * D) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hUsUm hD0
  have hDen0 : PowerSeries.constantCoeff (doubleGFDenPoly (m + 1) p ℓ k w).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_doubleGFDenPoly_ne_zero p w (by omega) hℓ
  rw [inv_mul_inv_eq hUs hUm, inv_mul_inv_eq hUsUm hD0, ← one_mul (Us * Um * D)⁻¹,
    mul_inv_eq_mul_inv_iff hUUD hDen0, one_mul]
  have hDen_m_eq : (rightEndDenPoly m p').toPowerSeries = Us * I := by
    rw [rightEndDenPoly_castSucc_eq]
    push_cast; rfl
  have hY_inv : (rightEndDenPoly m p').toPowerSeries⁻¹ = Us⁻¹ * I⁻¹ := by
    rw [hDen_m_eq, inv_mul_inv_eq hUs hI]
  have hs_pm : s' + pm = 1 := by
    have hsum := hp_sum; rw [Fin.sum_univ_castSucc] at hsum; exact hsum
  have hpX : 1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X =
      1 - PowerSeries.X := by rw [← map_add, hs_pm, map_one, one_mul]
  have hDen_eq : (doubleGFDenPoly (m + 1) p ℓ k w).toPowerSeries =
      (1 - PowerSeries.X) * I -
        PowerSeries.C (w - 1) *
          (runProdPoly m p' ℓ' k').toPowerSeries * (blockDiffPoly pm ℓm km).toPowerSeries := by
    rw [doubleGFDenPoly_def, runProdPoly_succ]
    push_cast; ring
  calc
    (doubleGFDenPoly (m + 1) p ℓ k w).toPowerSeries
        = (1 - (PowerSeries.C s' + PowerSeries.C pm) * PowerSeries.X) * I -
            PowerSeries.C (w - 1) *
              (runProdPoly m p' ℓ' k').toPowerSeries * (blockDiffPoly pm ℓm km).toPowerSeries := by
          rw [hpX, hDen_eq]
    _ = (Us * Um - (PowerSeries.C s' * PowerSeries.X * (Us * Us⁻¹)) *
            (PowerSeries.C pm * PowerSeries.X * (Um * Um⁻¹))) * I -
          PowerSeries.C (w - 1) * (runProdPoly m p' ℓ' k').toPowerSeries *
            (blockDiffPoly pm ℓm km).toPowerSeries *
            (Us * Us⁻¹) * (Um * Um⁻¹) * (I * I⁻¹) := by
          rw [PowerSeries.mul_inv_cancel Us hUs, PowerSeries.mul_inv_cancel Um hUm,
            PowerSeries.mul_inv_cancel I hI]
          simp only [Us, Um]; ring
    _ = I * (Us * Um * D) := by
          simp only [D, Y, blockGF3, hY_inv]; ring

/-! ### Part 2: General Upper-Optional Run Polynomials -/

/-- Single-state block polynomial for an optional upper bound `kOpt : Option ℕ`:
`(p z)^ℓ` when `kOpt = none` and `(p z)^ℓ - (p z)^(k + 1)` when `kOpt = some k`. -/
noncomputable def generalBlockPoly (p : ℝ) (ℓ : ℕ) (kOpt : Option ℕ) : Polynomial ℝ :=
  match kOpt with
  | none => Polynomial.monomial ℓ (p ^ ℓ)
  | some k => blockDiffPoly p ℓ k

/-- Unfolding identity for `generalBlockPoly`. -/
theorem generalBlockPoly_def (p : ℝ) (ℓ : ℕ) (kOpt : Option ℕ) :
    generalBlockPoly p ℓ kOpt =
      match kOpt with
      | none => Polynomial.monomial ℓ (p ^ ℓ)
      | some k => blockDiffPoly p ℓ k := by rfl

@[simp, grind =]
theorem generalBlockPoly_none (p : ℝ) (ℓ : ℕ) :
    generalBlockPoly p ℓ none = Polynomial.monomial ℓ (p ^ ℓ) := by rfl

@[simp, grind =]
theorem generalBlockPoly_some (p : ℝ) (ℓ k : ℕ) :
    generalBlockPoly p ℓ (some k) = blockDiffPoly p ℓ k := by rfl

@[simp, grind =]
theorem eval_generalBlockPoly (p : ℝ) (ℓ : ℕ) (kOpt : Option ℕ) (z : ℝ) :
    (generalBlockPoly p ℓ kOpt).eval z =
      match kOpt with
      | none => (p * z) ^ ℓ
      | some k => (p * z) ^ ℓ - (p * z) ^ (k + 1) := by
  cases kOpt <;> simp [generalBlockPoly, mul_pow]

/-- When `1 ≤ ℓ`, `generalBlockPoly p ℓ kOpt` has zero constant term. -/
theorem coeff_zero_generalBlockPoly (p : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (kOpt : Option ℕ) :
    (generalBlockPoly p ℓ kOpt).coeff 0 = 0 := by
  cases kOpt with
  | none => simp [Polynomial.coeff_monomial, show ℓ ≠ 0 by omega]
  | some k => exact coeff_zero_blockDiffPoly p hℓ

/-- Product polynomial `∏ i : Fin m, generalBlockPoly (p i) (ℓ i) (kOpt i)` for a general
multi-state `(ℓ, kOpt)`-run. -/
noncomputable def generalRunProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : Polynomial ℝ :=
  ∏ i : Fin m, generalBlockPoly (p i) (ℓ i) (kOpt i)

/-- Unfolding identity for `generalRunProdPoly`. -/
theorem generalRunProdPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) :
    generalRunProdPoly m p ℓ kOpt = ∏ i : Fin m, generalBlockPoly (p i) (ℓ i) (kOpt i) := by rfl

@[simp]
theorem generalRunProdPoly_some (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    generalRunProdPoly m p ℓ (fun i ↦ some (k i)) = runProdPoly m p ℓ k := by
  simp [generalRunProdPoly, runProdPoly_def]

@[simp, grind =]
theorem eval_generalRunProdPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (z : ℝ) :
    (generalRunProdPoly m p ℓ kOpt).eval z =
      ∏ i : Fin m,
        match kOpt i with
        | none => (p i * z) ^ ℓ i
        | some k => (p i * z) ^ ℓ i - (p i * z) ^ (k + 1) := by
  simp [generalRunProdPoly, Polynomial.eval_prod]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `generalRunProdPoly m p ℓ kOpt` has zero constant term. -/
theorem coeff_zero_generalRunProdPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (generalRunProdPoly m p ℓ kOpt).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_generalRunProdPoly]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) ?_
  have h0 : ℓ ⟨0, hm⟩ ≠ 0 := by have := hℓ ⟨0, hm⟩; omega
  cases kOpt ⟨0, hm⟩ <;> simp [zero_pow h0]

/-- Denominator polynomial `(1 - z) ∏_{i=2}^{m-1} (1 - p_i z) - (w - 1) generalRunProdPoly`
of the double generating function for a general `(ℓ, kOpt)`-run. -/
noncomputable def generalDoubleGFDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : ℝ) : Polynomial ℝ :=
  (1 - Polynomial.X) * internalFactorPoly m p -
    Polynomial.C (w - 1) * generalRunProdPoly m p ℓ kOpt

/-- Unfolding identity for `generalDoubleGFDenPoly`. -/
theorem generalDoubleGFDenPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w : ℝ) :
    generalDoubleGFDenPoly m p ℓ kOpt w =
      (1 - Polynomial.X) * internalFactorPoly m p -
        Polynomial.C (w - 1) * generalRunProdPoly m p ℓ kOpt := by rfl

@[simp]
theorem generalDoubleGFDenPoly_some (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) (w : ℝ) :
    generalDoubleGFDenPoly m p ℓ (fun i ↦ some (k i)) w = doubleGFDenPoly m p ℓ k w := by
  simp [generalDoubleGFDenPoly, doubleGFDenPoly_def]

@[simp, grind =]
theorem eval_generalDoubleGFDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (w z : ℝ) :
    (generalDoubleGFDenPoly m p ℓ kOpt w).eval z =
      (1 - z) * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
        (1 - p i * z)) -
        (w - 1) * ∏ i : Fin m,
          match kOpt i with
          | none => (p i * z) ^ ℓ i
          | some k => (p i * z) ^ ℓ i - (p i * z) ^ (k + 1) := by
  simp [generalDoubleGFDenPoly]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `generalDoubleGFDenPoly m p ℓ kOpt w` has constant term `1`. -/
theorem coeff_zero_generalDoubleGFDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (generalDoubleGFDenPoly m p ℓ kOpt w).coeff 0 = 1 := by
  rw [generalDoubleGFDenPoly, Polynomial.coeff_sub, coeff_one_sub_X_mul_internalFactorPoly_zero,
    Polynomial.coeff_C_mul, coeff_zero_generalRunProdPoly p kOpt hm hℓ, mul_zero, sub_zero]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries` has
constant coefficient `1`. -/
theorem constantCoeff_toPowerSeries_generalDoubleGFDenPoly {m : ℕ} (p : Fin m → ℝ)
    {ℓ : Fin m → ℕ} (kOpt : Fin m → Option ℕ) (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_generalDoubleGFDenPoly p kOpt w hm hℓ]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries` has
nonzero constant coefficient. -/
theorem constantCoeff_toPowerSeries_generalDoubleGFDenPoly_ne_zero {m : ℕ} (p : Fin m → ℝ)
    {ℓ : Fin m → ℕ} (kOpt : Fin m → Option ℕ) (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries ≠ 0 := by
  rw [constantCoeff_toPowerSeries_generalDoubleGFDenPoly p kOpt w hm hℓ]; exact one_ne_zero

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries` is a
unit in `PowerSeries ℝ`. -/
theorem isUnit_toPowerSeries_generalDoubleGFDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (w : ℝ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsUnit (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_toPowerSeries_generalDoubleGFDenPoly p kOpt w hm hℓ]; exact isUnit_one

/-- Denominator polynomial `(1 - z) ∏_{i=2}^{m-1} (1 - p_i z) + generalRunProdPoly m p ℓ kOpt`
of the waiting-time probability generating function for a general `(ℓ, kOpt)`-run. -/
noncomputable def generalWaitingDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) : Polynomial ℝ :=
  (1 - Polynomial.X) * internalFactorPoly m p + generalRunProdPoly m p ℓ kOpt

/-- Unfolding identity for `generalWaitingDenPoly`. -/
theorem generalWaitingDenPoly_def (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) :
    generalWaitingDenPoly m p ℓ kOpt =
      (1 - Polynomial.X) * internalFactorPoly m p + generalRunProdPoly m p ℓ kOpt := by rfl

/-- `generalWaitingDenPoly m p ℓ kOpt` coincides with `generalDoubleGFDenPoly m p ℓ kOpt 0`. -/
theorem generalWaitingDenPoly_eq_generalDoubleGFDenPoly_zero (m : ℕ) (p : Fin m → ℝ)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) :
    generalWaitingDenPoly m p ℓ kOpt = generalDoubleGFDenPoly m p ℓ kOpt 0 := by
  simp [generalWaitingDenPoly, generalDoubleGFDenPoly, sub_eq_add_neg]

@[simp]
theorem generalWaitingDenPoly_some (m : ℕ) (p : Fin m → ℝ) (ℓ k : Fin m → ℕ) :
    generalWaitingDenPoly m p ℓ (fun i ↦ some (k i)) = waitingDenPoly m p ℓ k := by
  simp [generalWaitingDenPoly, waitingDenPoly_def]

@[simp, grind =]
theorem eval_generalWaitingDenPoly (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (z : ℝ) :
    (generalWaitingDenPoly m p ℓ kOpt).eval z =
      (1 - z) * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1 ∧ i.1 + 1 < m),
        (1 - p i * z)) +
        ∏ i : Fin m,
          match kOpt i with
          | none => (p i * z) ^ ℓ i
          | some k => (p i * z) ^ ℓ i - (p i * z) ^ (k + 1) := by
  simp [generalWaitingDenPoly]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `generalWaitingDenPoly m p ℓ kOpt` has constant term `1`. -/
theorem coeff_zero_generalWaitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    (generalWaitingDenPoly m p ℓ kOpt).coeff 0 = 1 := by
  rw [generalWaitingDenPoly_eq_generalDoubleGFDenPoly_zero]
  exact coeff_zero_generalDoubleGFDenPoly p kOpt 0 hm hℓ

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalWaitingDenPoly m p ℓ kOpt).toPowerSeries` has
constant coefficient `1`. -/
theorem constantCoeff_toPowerSeries_generalWaitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries = 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_generalWaitingDenPoly p kOpt hm hℓ]

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalWaitingDenPoly m p ℓ kOpt).toPowerSeries` has
nonzero constant coefficient. -/
theorem constantCoeff_toPowerSeries_generalWaitingDenPoly_ne_zero {m : ℕ} (p : Fin m → ℝ)
    {ℓ : Fin m → ℕ} (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    PowerSeries.constantCoeff (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries ≠ 0 := by
  rw [constantCoeff_toPowerSeries_generalWaitingDenPoly p kOpt hm hℓ]; exact one_ne_zero

/-- When `1 ≤ m` and `∀ i, 1 ≤ ℓ i`, `(generalWaitingDenPoly m p ℓ kOpt).toPowerSeries` is a unit
in `PowerSeries ℝ`. -/
theorem isUnit_toPowerSeries_generalWaitingDenPoly {m : ℕ} (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    (kOpt : Fin m → Option ℕ) (hm : 1 ≤ m) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsUnit (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_toPowerSeries_generalWaitingDenPoly p kOpt hm hℓ]; exact isUnit_one

end Papers.arxiv_2410_00571
