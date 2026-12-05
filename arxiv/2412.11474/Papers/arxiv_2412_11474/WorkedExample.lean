module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shuriya, S. Vimal Kumar, K.
   Bagyalakshmi, "Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing
   in Health care Domain", arXiv:2412.11474, https://arxiv.org/abs/2412.11474. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_11474/README.md.
-/

public import Papers.arxiv_2412_11474.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked 2×2 Matrix Example and Standing-Hypothesis Verification

This module verifies every numerical calculation in the worked `2 × 2` matrix example of
Section 3 (`main.tex`, lines 182–346, `arXiv:2412.11474`),
proves unconditional non-vacuity of the standing HIM hypotheses on non-degenerate parameters,
and documents the concrete arithmetic discrepancies in Step 2 (`main.tex:191-209`), Step 4
(`main.tex:244-254`), and Step 5 (`main.tex:272-287`).

## Main results

* `Papers.arxiv_2412_11474.workedKey_valid` and
  `Papers.arxiv_2412_11474.him_standing_hypotheses_nonvacuous`: unconditional inhabitation of
  `HIMKey.Valid` on both the worked key and a non-degenerate key with `q₀ > 1` and nonzero noise.
* `Papers.arxiv_2412_11474.worked_encrypt_matrix`,
  `Papers.arxiv_2412_11474.worked_eval_add_raw`,
  `Papers.arxiv_2412_11474.worked_eval_scalar_mul`,
  `Papers.arxiv_2412_11474.worked_decrypt_unreduced`, and
  `Papers.arxiv_2412_11474.worked_bootstrap_matrix`: exact verification of Steps 3–5 and
  Bootstrapping Steps 2–4 (`main.tex:215-346`).
* `Papers.arxiv_2412_11474.step2_literal_range_no_prime`,
  `Papers.arxiv_2412_11474.step2_a0_prime_iff`,
  `Papers.arxiv_2412_11474.step2_upper_limit_bounds`,
  `Papers.arxiv_2412_11474.worked_eval_add_mod_ne_raw`, and
  `Papers.arxiv_2412_11474.worked_decrypt_step5_ne_plaintext`: exact formalization of the
  discrepancies in Section 3.
-/

public section

namespace Papers.arxiv_2412_11474

/-- The worked key `workedKey` (`r = 19, q₀ = 1, γ = 10, β = 2, y = 3/2`) from Step 2
(`main.tex:192-214`) satisfies all standing validity conditions `HIMKey.Valid`. -/
theorem workedKey_valid : workedKey.Valid where
  r_prime := by simp only [workedKey_r]; norm_num
  q₀_pos := by simp only [workedKey_q₀]; norm_num
  q₀_mul_r_le := by simp only [workedKey_q₀, workedKey_r, workedKey_gamma]; norm_num
  beta_pos := by simp only [workedKey_beta]; norm_num
  one_lt_yParam := by simp only [workedKey_yParam]; norm_num
  yParam_lt_two := by simp only [workedKey_yParam]; norm_num

/-- Unconditional non-vacuity of the standing HIM hypotheses on a non-degenerate key with
composite `a₀ = q₀ * r` (`q₀ = 5 > 1`, `r = 19` prime) and nonzero noise table (`noiseSum = 24`). -/
theorem him_standing_hypotheses_nonvacuous :
    ∃ (k : HIMKey) (nc : HIMNoiseTable k.beta),
      k.Valid ∧ 1 < k.q₀ ∧ nc.noiseSum ≠ 0 := by
  refine ⟨⟨5, 10, 2, 19, 5, 42, 3 / 2⟩, HIMNoiseTable.const 2 3, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num
  · simp only [HIMNoiseTable.noiseSum_const]
    norm_num

/-- Step 2 (`main.tex:191`) specifies choosing a prime `r ∈ [2^(δ-1), 2^(δ-1)]`; for `δ = 4`
this singleton interval `{8}` contains no prime. -/
theorem step2_literal_range_no_prime :
    ∀ p : ℕ, 2 ^ (workedKey.delta - 1) ≤ p → p ≤ 2 ^ (workedKey.delta - 1) → ¬ p.Prime := by
  intro p hlo hhi
  simp only [workedKey_delta] at hlo hhi
  have hp : p = 8 := by omega
  rw [hp]
  norm_num

/-- Even the standard `δ`-bit interval `[2^(δ-1), 2^δ - 1] = [8, 15]` for `δ = 4` does not
contain the worked prime `r = 19` (`main.tex:192, 195`). -/
theorem step2_bitlen_range_excludes_worked_prime :
    ¬ (2 ^ (workedKey.delta - 1) ≤ workedKey.r ∧ workedKey.r ≤ 2 ^ workedKey.delta - 1) := by
  simp only [workedKey_delta, workedKey_r]
  omega

/-- Step 2 (`main.tex:200`) computes `2^10 / 19 ≈ 53.68`; the exact rational value `1024 / 19`
lies strictly in `(53.89, 53.90)`. -/
theorem step2_upper_limit_bounds :
    (5389 : ℚ) / 100 < (2 ^ workedKey.gamma : ℚ) / (workedKey.r : ℚ) ∧
      (2 ^ workedKey.gamma : ℚ) / (workedKey.r : ℚ) < (5390 : ℚ) / 100 := by
  simp only [workedKey_gamma, workedKey_r]
  norm_num

/-- With `a₀ = q₀ * r` (`main.tex:203`) and `r` prime (`main.tex:191`), `a₀` is prime if and
only if `q₀ = 1` — contradicting `main.tex:157` ("`a₀` is the pseudo-random prime number")
whenever `q₀ > 1`, while setting `a₀ = r = pr_k` when `q₀ = 1`. -/
theorem step2_a0_prime_iff {k : HIMKey} (hr : k.r.Prime) :
    k.a₀.Prime ↔ k.q₀ = 1 := by
  rw [HIMKey.a₀_eq]
  constructor
  · intro hmul
    rcases (Nat.prime_mul_iff.mp hmul) with ⟨_, hr1⟩ | ⟨_, hq1⟩
    · exact absurd hr1 hr.ne_one
    · exact hq1
  · intro hq1
    rw [hq1, one_mul]
    exact hr

/-- Step 2 (`main.tex:209`) quantifies `1 < i < β` with `β = 2`, which has no natural-number
solution `i`. -/
theorem step2_index_range_empty :
    ¬ ∃ i : ℕ, 1 < i ∧ i < workedKey.beta := by
  simp only [workedKey_beta]
  rintro ⟨i, h1, h2⟩
  omega

/-- Step 3 (`main.tex:224-234`): encrypting `workedPlaintext = [[5, 10], [15, 20]]` with
`r = 19` and zero noise sum yields `workedCiphertext = [[43, 48], [53, 58]]`. -/
theorem worked_encrypt_matrix :
    encryptMatrix workedKey.r (HIMNoiseTable.zero 2) workedPlaintext = workedCiphertext := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [encryptScalar_zero_noise]

/-- Expected matrix from Step 4 raw addition (`main.tex:251-254`): `[[44, 50], [56, 62]]`. -/
def workedAddRawResult : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 44
    | 0, 1 => 50
    | 1, 0 => 56
    | _, _ => 62

/-- Step 4 (`main.tex:244-254`): element-wise addition `CT + CT'` without modulo `a₀` yields
`[[44, 50], [56, 62]]`. -/
theorem worked_eval_add_raw :
    workedCiphertext + workedExtraCiphertext = workedAddRawResult := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [workedAddRawResult]

/-- Expected matrix from Step 4 scalar multiplication by `2` (`main.tex:265-268`):
`[[86, 96], [106, 116]]`. -/
def workedScalarMulResult : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 86
    | 0, 1 => 96
    | 1, 0 => 106
    | _, _ => 116

/-- Step 4 (`main.tex:258-268`): scalar multiplication `2 • CT` yields `[[86, 96], [106, 116]]`. -/
theorem worked_eval_scalar_mul :
    (2 : ℤ) • workedCiphertext = workedScalarMulResult := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [workedScalarMulResult]

/-- Expected matrix from applying Equation (3) (`mod a₀` with `a₀ = 19`) to Step 4's worked
addition: `[[6, 12], [18, 5]]`. -/
def workedAddModResult : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 6
    | 0, 1 => 12
    | 1, 0 => 18
    | _, _ => 5

/-- Applying Equation (3) (`mod a₀` with `a₀ = 19`) to `workedCiphertext` and
`workedExtraCiphertext` gives `[[6, 12], [18, 5]]`. -/
theorem worked_eval_add_mod :
    evalAddModMatrix workedKey.a₀ workedCiphertext workedExtraCiphertext = workedAddModResult := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalAddMod_eq, workedAddModResult]

/-- Step 4's worked addition matrix `[[44, 50], [56, 62]]` (`main.tex:251-254`) omits the
`mod a₀` reduction of Equation (3) (`main.tex:165`). -/
theorem worked_eval_add_mod_ne_raw :
    evalAddModMatrix workedKey.a₀ workedCiphertext workedExtraCiphertext ≠
      workedCiphertext + workedExtraCiphertext := by
  rw [worked_eval_add_mod, worked_eval_add_raw]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [workedAddModResult, workedAddRawResult] at h00

/-- Step 5 arithmetic (`main.tex:276-287`): omitting `mod 2` in `CT - 2 * r` recovers
`workedPlaintext = [[5, 10], [15, 20]]`. -/
theorem worked_decrypt_unreduced :
    decryptMatrixUnreduced workedKey.r (HIMNoiseTable.zero 2) workedCiphertext =
      workedPlaintext := by
  rw [← worked_encrypt_matrix]
  exact decryptMatrixUnreduced_encryptMatrix workedKey.r (HIMNoiseTable.zero 2) workedPlaintext

/-- Literal Step 5 decryption matrix `[[1, 0], [1, 0]]` produced by `(CT - 2 * r) mod 2`
(`main.tex:273`). -/
def workedDecryptStep5Result : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun _ j ↦
    match j.val with
    | 0 => 1
    | _ => 0

/-- Evaluating the literal Step 5 formula `d = (CT - 2 * r) mod 2` (`main.tex:273`) on
`workedCiphertext` yields `[[1, 0], [1, 0]]`. -/
theorem worked_decrypt_step5_literal :
    workedCiphertext.map (decryptStep5 workedKey.r) = workedDecryptStep5Result := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [decryptStep5_eq, workedDecryptStep5Result]

/-- The literal Step 5 decryption formula (`main.tex:273`) does NOT recover `workedPlaintext`
(`main.tex:283-287`). -/
theorem worked_decrypt_step5_ne_plaintext :
    workedCiphertext.map (decryptStep5 workedKey.r) ≠ workedPlaintext := by
  rw [worked_decrypt_step5_literal]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [workedDecryptStep5Result] at h00

/-- Bootstrapping Step 2 (`main.tex:307, 316`): `v₀ + v₁ + v₂ = 0.1 + 0.2 + 0.3 = 0.6`. -/
theorem worked_boot_weights_sum :
    ∑ t : Fin 3, workedBootWeights t = 3 / 5 := by
  rw [Fin.sum_univ_three]
  simp only [workedBootWeights_0, workedBootWeights_1, workedBootWeights_2]
  norm_num

/-- Bootstrapping Steps 3–4 (`main.tex:318-346`): applying Equation (4) to `workedCiphertext`
with `workedBootWeights` yields `workedBootstrapped = [[0.4, 1.4], [0.4, 1.4]]`. -/
theorem worked_bootstrap_matrix :
    bootstrapMatrix workedBootWeights workedCiphertext = workedBootstrapped := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, bootstrapMatrix_apply, bootstrapScalar_eq]
  · rw [workedCiphertext_00, workedBootstrapped_00, worked_boot_weights_sum]
    exact ratModTwo_eq_of_bounds (k := 21) (by norm_num) (by norm_num) (by norm_num)
  · rw [workedCiphertext_01, workedBootstrapped_01, worked_boot_weights_sum]
    exact ratModTwo_eq_of_bounds (k := 23) (by norm_num) (by norm_num) (by norm_num)
  · rw [workedCiphertext_10, workedBootstrapped_10, worked_boot_weights_sum]
    exact ratModTwo_eq_of_bounds (k := 26) (by norm_num) (by norm_num) (by norm_num)
  · rw [workedCiphertext_11, workedBootstrapped_11, worked_boot_weights_sum]
    exact ratModTwo_eq_of_bounds (k := 28) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2412_11474
