module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Kumar, Kunal Dey, Vikas Srivastava,
   Sumit Kumar Debnath, Ashok Kumar Das, Shehzad Ashraf Chaudhry, "Isogeny-based Post-Quantum
   Proxy Signature for Internet of Things", arXiv:2407.13318, https://arxiv.org/abs/2407.13318.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13318.Security
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Efficiency Analysis, Concrete IoT Parameters, and Concrete Forgery Bounds (`arXiv:2407.13318`)

This module formalizes Section "Efficiency" (`main.tex:639-755`) — including parameter relations
(`main.tex:648-649`), Table 1 bit-size formulas (`main.tex:652-676`), Table 2 parameter sets
(`main.tex:678-698`), Section "Concrete Instantiation in IoT" (`main.tex:700-735`), and Table 3
field multiplication counts (`main.tex:742-754`) — together with concrete numerical evaluations of
the zero-key forgery probabilities from `Security.lean` on every Table 2 parameter row:

- **Parameter identities**: `clog_L0_add_one`, `clog_L1_add_one`, `param_relations`.
- **Table 1 size formulas**: `pkSizeBits`, `skSizeBits`, `proxyShareSizeBits`, `proxySigSizeBits`,
  and exact evaluations for CSIDH-512 (`n = 74`, `I₀ = 5`).
- **CSIDH-512 prime**: `csidh512Prime_mod_four`, `csidh512Prime_clog` (`⌈log₂ p₅₁₂⌉ = 511`,
  documenting the `510` vs `511` bit rounding in Table 2).
- **Table 2 & Concrete IoT Instantiation**: exact `I₁` values (`table2Row4.I₁ = 754800`), exact
  secret-key sizes (`32 B`, `32 B`, `8160 B`, `2097120 B`), exact ceiling signature-size formulas
  (documenting the 2–16 byte floor-vs-ceiling rounding discrepancies vs Table 2), and Table 3 field
  multiplication counts (`18,508,656,840` and `4,518,784`).
- **Concrete forgery probabilities on Table 2**:
  - `table2Row4_forgery_prob_gt` & `table2Row2_forgery_prob_gt`: `((255 : ℝ≥0) / 256) ^ 16 > 93/100`
    (> 93.9% in 1 hash query for the flagship IoT parameter set `(16, 8, 8, 2, 65535, 255)`).
  - `table2Row3_forgery_prob_gt`: `((65535 : ℝ≥0) / 65536) ^ 16 > 999/1000` (> 99.97% in 1 query).
  - `table2Row4_full_impersonation_prob_gt`: `((255 : ℝ≥0) / 256) ^ 32 > 88/100` (> 88.2% for full
    2-query impersonation without `SK_A` or `SK_B`).
  - `table2Row1_uniform_H1_forgery_prob_gt`: `((3 : ℝ≥0) / 4) ^ 128 > (2 : ℝ≥0)⁻¹ ^ 54` (even Row 1
    under uniform `H₁` with `Ê₀ = E₀` breaks 128-bit security by more than `2 ^ 74`).
-/

public section

namespace Papers.arxiv_2407_13318

open scoped NNReal

/-! ### Parameter Relations and Table 1 Bit-Size Formulas (`main.tex:648-676`) -/

/-- Exact bit length of `L₀ + 1 = 2 ^ γ₀`: `⌈log₂(L₀ + 1)⌉ = γ₀` (`main.tex:648`). -/
theorem clog_L0_add_one (P : CSIPSParams) : Nat.clog 2 (P.L₀ + 1) = P.γ₀ := by
  rw [P.L₀_add_one, Nat.clog_pow 2 P.γ₀ (by norm_num)]

/-- Exact bit length of `L₁ + 1 = 2 ^ γ₁`: `⌈log₂(L₁ + 1)⌉ = γ₁` (`main.tex:648`). -/
theorem clog_L1_add_one (P : CSIPSParams) : Nat.clog 2 (P.L₁ + 1) = P.γ₁ := by
  rw [P.L₁_add_one, Nat.clog_pow 2 P.γ₁ (by norm_num)]

/-- Parameter relations at `main.tex:648-649`: if `M₁ * γ₀ = λ` and `M₁ * M₂ * γ₁ = λ` with
`γ₀, γ₁ > 0`, then `M₁ = λ / γ₀`, `M₁ * M₂ = λ / γ₁`, and `M₂ * γ₁ = γ₀` (so `M₂ = γ₀ / γ₁` when
`M₁ > 0`). -/
theorem param_relations {M₁ M₂ γ₀ γ₁ lam : ℕ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (h1 : M₁ * γ₀ = lam) (h2 : M₁ * M₂ * γ₁ = lam) :
    M₁ = lam / γ₀ ∧ M₁ * M₂ = lam / γ₁ ∧ (0 < M₁ → M₂ = γ₀ / γ₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, Nat.mul_div_cancel M₁ hγ₀]
  · rw [← h2, Nat.mul_div_cancel (M₁ * M₂) hγ₁]
  · intro hM₁
    have hmul : M₂ * γ₁ = γ₀ := by
      have : M₁ * (M₂ * γ₁) = M₁ * γ₀ := by linarith
      exact Nat.eq_of_mul_eq_mul_left hM₁ this
    rw [← hmul, Nat.mul_div_cancel M₂ hγ₁]

/-- Public key size in bits (Table 1, `main.tex:662, 666`): `L₀ * ⌈log₂ p⌉`. -/
def pkSizeBits (P : CSIPSParams) (p : ℕ) : ℕ :=
  P.L₀ * Nat.clog 2 p

/-- Secret key size in bits (Table 1, `main.tex:664, 668`): `L₀ * ⌈log₂((2 I₀ + 1)^n)⌉`, matching
`L₀ * ⌈n log₂(2 I₀ + 1)⌉`. -/
def skSizeBits (P : CSIPSParams) : ℕ :=
  P.L₀ * Nat.clog 2 ((2 * P.I₀ + 1) ^ P.n)

/-- Proxy share size in bits (Table 1, `main.tex:670`):
`M₁ * M₂ * ⌈log₂(L₁ + 1)⌉ + M₁ * M₂ * ⌈log₂((2 I₁ + 1)^n)⌉`. -/
def proxyShareSizeBits (P : CSIPSParams) : ℕ :=
  P.M₁ * P.M₂ * Nat.clog 2 (P.L₁ + 1) + P.M₁ * P.M₂ * Nat.clog 2 ((2 * P.I₁ + 1) ^ P.n)

/-- Proxy signature size in bits (Table 1, `main.tex:672`): identical formula to
`proxyShareSizeBits`. -/
def proxySigSizeBits (P : CSIPSParams) : ℕ :=
  proxyShareSizeBits P

/-- Simplification of `proxyShareSizeBits` using `⌈log₂(L₁ + 1)⌉ = γ₁`. -/
theorem proxyShareSizeBits_eq (P : CSIPSParams) :
    proxyShareSizeBits P =
      P.M₁ * P.M₂ * P.γ₁ + P.M₁ * P.M₂ * Nat.clog 2 ((2 * P.I₁ + 1) ^ P.n) := by
  unfold proxyShareSizeBits
  rw [clog_L1_add_one]

/-- Helper characterizing `Nat.clog 2 m = k` from `2 ^ (k - 1) < m ≤ 2 ^ k`. -/
theorem nat_clog_two_eq {m k : ℕ} (hk : 1 ≤ k) (hlo : 2 ^ (k - 1) < m) (hhi : m ≤ 2 ^ k) :
    Nat.clog 2 m = k := by
  have hle : Nat.clog 2 m ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhi
  have hgt : k - 1 < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlo
  omega

/-! ### CSIDH-512 Prime and Table 2 Parameter Sets (`main.tex:649, 678-754`) -/

/-- The 74 odd prime factors `l₁, …, l₇₄` of the CSIDH-512 prime (`main.tex:649`): the first 73
odd primes `3, 5, …, 373` together with `l₇₄ = 587`. -/
def csidh512Primes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 587]

/-- The CSIDH-512 prime `p₅₁₂ = 4 * l₁ ⋯ l₇₄ - 1` (`main.tex:649`). -/
def csidh512Prime : ℕ :=
  4 * csidh512Primes.prod - 1

/-- `csidh512Primes` has length `n = 74`. -/
theorem csidh512Primes_length : csidh512Primes.length = 74 := by
  decide

/-- `csidh512Prime ≡ 3 (mod 4)`. -/
theorem csidh512Prime_mod_four : csidh512Prime % 4 = 3 := by
  have hpos : 0 < csidh512Primes.prod := by decide
  unfold csidh512Prime
  omega

/-- Exact bit length of the CSIDH-512 prime: `2 ^ 510 < csidh512Prime < 2 ^ 511`, so
`⌈log₂(p₅₁₂)⌉ = 511` bits (`63.875 B` per curve, whereas Table 2 uses `510` bits = `63.75 B`, i.e.,
`⌊log₂(p₅₁₂)⌋`). -/
theorem csidh512Prime_clog : Nat.clog 2 csidh512Prime = 511 := by
  refine nat_clog_two_eq (by norm_num) ?_ ?_
  · have h510 : (2 : ℕ) ^ 510 = (2 ^ 255) ^ 2 := by rw [← pow_mul]
    rw [show 511 - 1 = 510 by norm_num, h510]
    unfold csidh512Prime csidh512Primes
    norm_num
  · have h511 : (2 : ℕ) ^ 511 = (2 ^ 255) ^ 2 * 2 := by rw [← pow_mul, ← pow_succ]
    rw [h511]
    unfold csidh512Prime csidh512Primes
    norm_num

/-- Exact secret-key bits per curve for CSIDH-512 (`n = 74, I₀ = 5`):
`⌈log₂(11 ^ 74)⌉ = 256` bits (`32` bytes), matching all 4 rows of Table 2 (`main.tex:688-694`). -/
theorem csidh512_sk_bits_per_curve : Nat.clog 2 ((2 * 5 + 1) ^ 74) = 256 := by
  refine nat_clog_two_eq (by norm_num) ?_ ?_ <;> norm_num

/-- Table 2, Row 1 (`main.tex:688`): `(γ₀, γ₁, M₁, M₂, L₀, L₁) = (1, 1, 128, 1, 1, 1)` with
`n = 74, I₀ = 5, α₀ = n * M₁ * L₁ = 9472`. -/
def table2Row1 : CSIPSParams where
  n := 74
  I₀ := 5
  α₀ := 74 * 128 * 1
  γ₀ := 1
  γ₁ := 1
  M₁ := 128
  M₂ := 1

/-- Table 2, Row 2 (`main.tex:690`): `(γ₀, γ₁, M₁, M₂, L₀, L₁) = (1, 8, 16, 1, 1, 255)` with
`n = 74, I₀ = 5, α₀ = n * M₁ * L₁ = 301920`. -/
def table2Row2 : CSIPSParams where
  n := 74
  I₀ := 5
  α₀ := 74 * 16 * 255
  γ₀ := 1
  γ₁ := 8
  M₁ := 16
  M₂ := 1

/-- Table 2, Row 3 (`main.tex:692`): `(γ₀, γ₁, M₁, M₂, L₀, L₁) = (8, 16, 16, 1, 255, 65535)` with
`n = 74, I₀ = 5, α₀ = n * M₁ * L₁ = 77593440`. -/
def table2Row3 : CSIPSParams where
  n := 74
  I₀ := 5
  α₀ := 74 * 16 * 65535
  γ₀ := 8
  γ₁ := 16
  M₁ := 16
  M₂ := 1

/-- Table 2, Row 4 and Section "Concrete Instantiation in IoT" (`main.tex:694, 705`):
`(γ₀, γ₁, M₁, M₂, L₀, L₁) = (16, 8, 8, 2, 65535, 255)` with `n = 74, I₀ = 5, α₀ = 150960`,
`I₁ = 754800`. -/
def table2Row4 : CSIPSParams where
  n := 74
  I₀ := 5
  α₀ := 74 * 8 * 255
  γ₀ := 16
  γ₁ := 8
  M₁ := 8
  M₂ := 2

/-- Base CSIDH-512 parameters of `table2Row4`: `n = 74` and `I₀ = 5` (`main.tex:705`). -/
theorem table2Row4_base_params : table2Row4.n = 74 ∧ table2Row4.I₀ = 5 := by
  exact ⟨rfl, rfl⟩

/-- Derived parameters of the flagship IoT parameter set (`table2Row4`, `main.tex:705`):
`L₀ = 65535`, `L₁ = 255`, `I₁ = 754800`, `M₁ * γ₀ = 128`, `M₁ * M₂ * γ₁ = 128`. -/
theorem table2Row4_params :
    table2Row4.L₀ = 65535 ∧ table2Row4.L₁ = 255 ∧ table2Row4.I₁ = 754800 ∧
      table2Row4.M₁ * table2Row4.γ₀ = 128 ∧
      table2Row4.M₁ * table2Row4.M₂ * table2Row4.γ₁ = 128 := by
  simp only [CSIPSParams.L₀_eq, CSIPSParams.L₁_eq, CSIPSParams.I₁_eq, table2Row4]
  norm_num

/-- Exact secret-key sizes in bytes for all four rows of Table 2 (`main.tex:688-694`):
`32 B`, `32 B`, `8160 B`, and `2097120 B` (exact matches). -/
theorem table2_sk_sizes_bytes :
    skSizeBits table2Row1 = 32 * 8 ∧
    skSizeBits table2Row2 = 32 * 8 ∧
    skSizeBits table2Row3 = 8160 * 8 ∧
    skSizeBits table2Row4 = 2097120 * 8 := by
  unfold skSizeBits
  have hL1 : table2Row1.L₀ = 1 := by simp [CSIPSParams.L₀_eq, table2Row1]
  have hL2 : table2Row2.L₀ = 1 := by simp [CSIPSParams.L₀_eq, table2Row2]
  have hL3 : table2Row3.L₀ = 255 := by simp [CSIPSParams.L₀_eq, table2Row3]
  have hL4 : table2Row4.L₀ = 65535 := by simp [CSIPSParams.L₀_eq, table2Row4]
  change table2Row1.L₀ * Nat.clog 2 ((2 * 5 + 1) ^ 74) = 32 * 8 ∧
    table2Row2.L₀ * Nat.clog 2 ((2 * 5 + 1) ^ 74) = 32 * 8 ∧
    table2Row3.L₀ * Nat.clog 2 ((2 * 5 + 1) ^ 74) = 8160 * 8 ∧
    table2Row4.L₀ * Nat.clog 2 ((2 * 5 + 1) ^ 74) = 2097120 * 8
  rw [csidh512_sk_bits_per_curve, hL1, hL2, hL3, hL4]
  norm_num

/-- Parameter-relation discrepancies in Table 2 Rows 2 and 3 (`main.tex:649, 690-692`):
Row 2 has `M₁ * γ₀ = 16 ≠ 128`, and Row 3 has `M₁ * M₂ * γ₁ = 256 ≠ 128`. -/
theorem table2_row2_row3_param_discrepancies :
    table2Row2.M₁ * table2Row2.γ₀ = 16 ∧ table2Row3.M₁ * table2Row3.M₂ * table2Row3.γ₁ = 256 := by
  simp only [table2Row2, table2Row3]
  norm_num

/-- Exact ceiling signature-size evaluation for the flagship IoT row (`table2Row4`):
`⌈log₂((2 * 754800 + 1) ^ 74)⌉ = 1519`, giving `proxySigSizeBits table2Row4 = 24432` bits =
`3054` bytes (Table 2 lists `3052 B`, matching `⌊74 log₂(1509601)⌋ = 1518` instead of `⌈·⌉ = 1519`).
-/
theorem table2Row4_sigSizeBits :
    Nat.clog 2 ((2 * table2Row4.I₁ + 1) ^ table2Row4.n) = 1519 ∧
      proxySigSizeBits table2Row4 = 3054 * 8 := by
  have hI1 : 2 * table2Row4.I₁ + 1 = 1509601 := by simp [CSIPSParams.I₁_eq, table2Row4]
  have hn : table2Row4.n = 74 := rfl
  have hclog : Nat.clog 2 (1509601 ^ 74) = 1519 := by
    refine nat_clog_two_eq (by norm_num) ?_ ?_
    · have h1518 : (2 : ℕ) ^ 1518 = (2 ^ 253) ^ 6 := by rw [← pow_mul]
      rw [show 1519 - 1 = 1518 by norm_num, h1518]
      norm_num
    · have h1519 : (2 : ℕ) ^ 1519 = (2 ^ 253) ^ 6 * 2 := by rw [← pow_mul, ← pow_succ]
      rw [h1519]
      norm_num
  refine ⟨by rw [hI1, hn]; exact hclog, ?_⟩
  unfold proxySigSizeBits
  rw [proxyShareSizeBits_eq, hI1, hn, hclog]
  simp only [table2Row4]

/-- Exact field multiplication counts in Table 3 (`main.tex:748-751`):
one CSIDH-512 action takes `282,424` field multiplications; Public Key (`L₀ = 65535` actions) takes
`18,508,656,840`, and Proxy Share / Proxy Signature (`M₁ * M₂ = 16` actions) take `4,518,784`. -/
theorem table3_field_multiplications :
    table2Row4.L₀ * 282424 = 18508656840 ∧
      (table2Row4.M₁ * table2Row4.M₂) * 282424 = 4518784 := by
  simp only [CSIPSParams.L₀_eq, table2Row4]
  norm_num

/-! ### Concrete Numerical Forgery Probabilities on All Four Table 2 Rows -/

/-- **Flagship IoT parameter set (`table2Row4`) & Table 2 Row 2 (`table2Row2`)**:
the 1-query zero-key forgery probability `(255 / 256) ^ 16` strictly exceeds `93 / 100`
(`≈ 93.93%`, refuting the claimed 128-bit security level `2 ^ (-128)`). -/
theorem table2Row4_forgery_prob_gt :
    (93 : ℝ≥0) / 100 < ((table2Row4.L₁ : ℝ≥0) / (table2Row4.L₁ + 1)) ^
      (table2Row4.M₁ * table2Row4.M₂) := by
  have hL : table2Row4.L₁ = 255 := by simp [CSIPSParams.L₁_eq, table2Row4]
  have hM : table2Row4.M₁ * table2Row4.M₂ = 16 := by simp [table2Row4]
  rw [hL, hM]
  norm_num

/-- **Table 2 Row 2 (`(1, 8, 16, 1, 1, 255)`)**: identical 1-query forgery bound `> 93 / 100`. -/
theorem table2Row2_forgery_prob_gt :
    (93 : ℝ≥0) / 100 < ((table2Row2.L₁ : ℝ≥0) / (table2Row2.L₁ + 1)) ^
      (table2Row2.M₁ * table2Row2.M₂) := by
  have hL : table2Row2.L₁ = 255 := by simp [CSIPSParams.L₁_eq, table2Row2]
  have hM : table2Row2.M₁ * table2Row2.M₂ = 16 := by simp [table2Row2]
  rw [hL, hM]
  norm_num

/-- **Table 2 Row 3 (`(8, 16, 16, 1, 255, 65535)`)**: the 1-query zero-key forgery probability
`(65535 / 65536) ^ 16` strictly exceeds `999 / 1000` (`≈ 99.976%`). -/
theorem table2Row3_forgery_prob_gt :
    (999 : ℝ≥0) / 1000 < ((table2Row3.L₁ : ℝ≥0) / (table2Row3.L₁ + 1)) ^
      (table2Row3.M₁ * table2Row3.M₂) := by
  have hL : table2Row3.L₁ = 65535 := by simp [CSIPSParams.L₁_eq, table2Row3]
  have hM : table2Row3.M₁ * table2Row3.M₂ = 16 := by simp [table2Row3]
  rw [hL, hM]
  norm_num

/-- **Flagship IoT full 2-query impersonation (`table2Row4`)**: without knowing `SK_A` or `SK_B`
and without any bulletin-board token, the 2-query adversary forges both a valid delegation token
and a valid proxy signature with probability `(255 / 256) ^ 32 > 88 / 100` (`≈ 88.23%`). -/
theorem table2Row4_full_impersonation_prob_gt :
    (88 : ℝ≥0) / 100 < ((table2Row4.L₁ : ℝ≥0) / (table2Row4.L₁ + 1)) ^
      (2 * (table2Row4.M₁ * table2Row4.M₂)) := by
  have hL : table2Row4.L₁ = 255 := by simp [CSIPSParams.L₁_eq, table2Row4]
  have hM : table2Row4.M₁ * table2Row4.M₂ = 16 := by simp [table2Row4]
  rw [hL, hM]
  norm_num

private lemma table2Row1_uniform_H1_arith :
    ((2 : ℝ≥0)⁻¹) ^ 54 <
      ((1 : ℝ≥0) / (table2Row1.L₀ + 1) +
        (table2Row1.L₀ : ℝ≥0) / (table2Row1.L₀ + 1) *
          ((table2Row1.L₁ : ℝ≥0) / (table2Row1.L₁ + 1)) ^ table2Row1.M₂) ^ table2Row1.M₁ := by
  have hL0 : table2Row1.L₀ = 1 := by simp [CSIPSParams.L₀_eq, table2Row1]
  have hL1 : table2Row1.L₁ = 1 := by simp [CSIPSParams.L₁_eq, table2Row1]
  have hM1 : table2Row1.M₁ = 128 := rfl
  have hM2 : table2Row1.M₂ = 1 := rfl
  rw [hL0, hL1, hM1, hM2]
  norm_num

/-- **Table 2 Row 1 (`(1, 1, 128, 1, 1, 1)`) under uniform `H₁` with `Ê₀ = E₀`**:
even for the binary-challenge row (`L₁ = 1`), the `h' i = 0` collapse raises the 1-query zero-key
UF-CMA forgery probability to at least `(3 / 4) ^ 128 > 2 ^ (-54)`, exceeding `2 ^ (-128)` by more
than `2 ^ 74`. -/
theorem table2Row1_uniform_H1_forgery_prob_gt
    {G E Attr M : Type} [AddCommGroup G] [DecidableEq Attr] [DecidableEq E] [DecidableEq M]
    (A : CSIDHAction G E table2Row1.n)
    (zB : ProxyShare table2Row1) (m : M) :
    ((2 : ℝ≥0)⁻¹) ^ 54 <
      Cslib.Crypto.Game.succProbability
        ((Cslib.Probability.PMF.uniformOfFintype (H1Digest table2Row1)).bind fun h' ↦
          Cslib.Crypto.Protocols.ROMSignature.eufCmaGame
            (csipsROMScheme (Attr := Attr) A (fun _ ↦ h') zB)
            (zeroKeyForger (Attr := Attr) A zB m)) :=
  table2Row1_uniform_H1_arith.trans_le
    (csips_two_oracle_uf_cma_forgery_prob (Attr := Attr) A zB m)

end Papers.arxiv_2407_13318
