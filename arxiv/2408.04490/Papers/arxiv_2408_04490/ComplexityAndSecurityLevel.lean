module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Enumeration
public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2408_04490.SebqScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity and Security-Level Analysis of the SEBQ Scheme

Formalization of Section `\ref{sec:analysisof scheme}` of Kumar, Singh, Gupta, and Gupta,
*"Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation"*
(`arXiv:2408.04490v1`), in Lean with standard Lean axioms:

1. **Exact Instrumented Operation Counts (`sebqQuasigroupOps`, `sebqBlockXorOps`, `sebqBitXorOps`,
   `sebqExactBlockOps`, `sebqExactBitOps`, `sebqEncTableWithOps`, `sebqDecTableWithOps`)**:
   recursive cost-instrumented evaluators executing the 2D table encryption and decryption
   algorithms (`sebqEncTable` and `sebqDecTable`), proofs that their output pairs match
   `sebqEncTable` and `sebqDecTable` for all parameters, and inductive proofs
   (`sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`) that both algorithms perform `l * n`
   quasigroup operations and `l * (n - 1)` block XOR additions for `n ≥ 1`.
2. **Stated Complexity Formulas and Linear Bounds (`paperEncOps`, `paperDecOps`, `paperTotalOps`,
   `paperEncOps_linear_bound`, `paperTotalOps_linear_bound`)**: formalization of the operation
   count `n + (l - 1) * (n + k)` and total operation count `2 * (n + (l - 1) * (n + k))`, their
   $\mathcal{O}(nl)$ linear upper bounds for fixed `k` and `l ≥ 1`, and the 128-bit ciphertext
   evaluation `paperEncOps 8 32 4 = 380`.
3. **128-Bit and 256-Bit Security Thresholds (`pow128_le_latinSquare_count_mul_380`,
   `latinSquare_count_mul_380_lt_pow128_of_le_nine`, `pow256_le_latinSquare_count_mul_380`,
   `latinSquare_count_mul_380_lt_pow256_of_le_twelve`)**: Dénes–Keedwell lower bounds and
   Brégman–Minc upper bounds establishing `L(m) * 380 ≥ 2^128` for all `m ≥ 11`,
   `L(m) * 380 < 2^128` for all `m ≤ 9`, `L(m) * 380 ≥ 2^256` (and `L(m) ≥ 2^256`) for all
   `m > 13`, and `L(m) * 380 < 2^256` for all `m ≤ 12`.

## Main declarations

- `sebqQuasigroupOps`, `sebqBlockXorOps`, `sebqBitXorOps`, `sebqExactBlockOps`, `sebqExactBitOps`,
  `paperEncOps`, `paperDecOps`, `paperTotalOps`.
- `sumWithOps`, `xorTailWithOps`, `sebqEncRawPrefixWithOps`, `sebqEncColumnWithOps`,
  `sebqEncTableWithOps`, `sebqEncTableWithOps_fst`, `sebqEnc_exact_ops_match`,
  `sebqDecRawSuffixWithOps`, `sebqDecColumnWithOps`, `sebqDecTableWithOps`,
  `sebqDecTableWithOps_fst`, `sebqDec_exact_ops_match`,
  `sebqDecTableWithOps_sebqEncTableWithOps`, `sebqSampleQuasigroup2_ops_example`,
  `table1Quasigroup_ops_example`.
- `paperEncOps_linear_bound`, `paperTotalOps_linear_bound`, `paperEncOps_128bit_params`,
  `paperEncOps_256bit_params`, `paperEncOps_one_block_lt_exact`, `paperEncOps_64bit_discrepancy`,
  `sebqExact_64bit_discrepancy`.
- `pow128_le_denesKeedwellLower_mul_380`, `pow128_le_latinSquare_count_mul_380`,
  `latinSquare_count_mul_380_lt_pow128_of_le_nine`, `prop_securitylevel_counterexample_eleven`,
  `prop_securitylevel_128_sharpness_and_counterexample`.
- `latinSquare_count_mul_380_lt_pow256_of_le_twelve`, `pow256_le_denesKeedwellLower_mul_380`,
  `pow256_le_latinSquare_count_mul_380`, `pow256_le_latinSquare_count_mul_256bit_ops`,
  `prop_256security_sharpness`.

## Source correspondence

Section `\label{sec:analysisof scheme}` (`interactnlmsample.tex`):
- Proposition `\label{prop:number of operation for enc scheme}`: `paperEncOps`,
  `sebqEnc_exact_ops_match`, `paperEncOps_linear_bound`.
- Proposition `\label{prop:operationfor decryption}`: `paperDecOps`, `sebqDec_exact_ops_match`,
  `paperTotalOps`, `paperTotalOps_linear_bound`.
- 64-bit plaintext / 16-bit IV comparison (line 1425): `paperEncOps_64bit_discrepancy`,
  `sebqExact_64bit_discrepancy`.
- Proposition `\label{prop:securitylevel}` (128-bit security): `paperEncOps_128bit_params`,
  `pow128_le_denesKeedwellLower_mul_380`, `pow128_le_latinSquare_count_mul_380`,
  `latinSquare_count_mul_380_lt_pow128_of_le_nine`, `prop_securitylevel_counterexample_eleven`,
  `prop_securitylevel_128_sharpness_and_counterexample`.
- Proposition `\label{prop:256security}` (256-bit security):
  `latinSquare_count_mul_380_lt_pow256_of_le_twelve`, `pow256_le_denesKeedwellLower_mul_380`,
  `pow256_le_latinSquare_count_mul_380`, `pow256_le_latinSquare_count_mul_256bit_ops`,
  `prop_256security_sharpness`.

## Formalization Notes

- **Erratum 3 (Section `\ref{sec:analysisof scheme}`, Propositions
  `\ref{prop:number of operation for enc scheme}` and `\ref{prop:operationfor decryption}`, and
  64-bit operation count, lines 1409–1425 of `arXiv:2408.04490v1`)**:
  (a) The proof of Proposition `\ref{prop:number of operation for enc scheme}` counts `(n + k)`
  operations for `(l - 1)` message blocks plus `n` XOR operations for the vector update,
  yielding `paperEncOps n l k = n + (l - 1) * (n + k)`. For `l = 1` with `n ≥ 2` and `k ≥ 1`,
  this evaluates to `n`, omitting the `n - 1` block XORs (`(n - 1) * k` bit XORs) required by
  `xorTail` (`paperEncOps_one_block_lt_exact`); across `l` blocks with `n ≥ 1`, the actual
  table algorithms perform `l * n` quasigroup operations and `l * (n - 1)` block XORs
  (`sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`).
  (b) Line 1425 states that encrypting a 64-bit message with a 16-bit initial vector requires `70`
  operations. Under `paperEncOps n l k` with `l * k = 64` and `n * k = 16`, one obtains `124` for
  `k = 4` (`n = 4, l = 16`), `72` for `k = 8` (`n = 2, l = 8`), and `paperEncOps n l k ≠ 70` for
  every valid factorization `l * k = 64, n * k = 16` (`paperEncOps_64bit_discrepancy`,
  `sebqExact_64bit_discrepancy`).
- **Erratum 4 (Section `\ref{sec:analysisof scheme}`, Proposition `\ref{prop:securitylevel}`, lines
  1431–1438 of `arXiv:2408.04490v1`)**: Proposition `\ref{prop:securitylevel}` claims that
  attaining `L(m) * 380 ≥ 2^128` requires the Latin square order `m` to be strictly greater than
  `11` (`m > 11`). However, the Dénes–Keedwell lower bound at `m = 11` already satisfies
  `((11!)^22 / 11^121) * 380 ≥ 2^128` (`pow128_le_denesKeedwellLower_mul_380`), so
  `L(11) * 380 ≥ 2^128` (`prop_securitylevel_counterexample_eleven`), refuting the strict
  inequality `m > 11` (`prop_securitylevel_128_sharpness_and_counterexample`).
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

/-! ### Operation Count Definitions -/

section OperationCounts

/-- Exact number of quasigroup `*` (for encryption) or `\` (for decryption) table lookups across
`l` message blocks with chaining state length `n`. -/
def sebqQuasigroupOps (n l : ℕ) : ℕ :=
  l * n

/-- Definitional unfolding of `sebqQuasigroupOps`. -/
lemma sebqQuasigroupOps_def (n l : ℕ) :
    sebqQuasigroupOps n l = l * n :=
  rfl

@[simp]
lemma sebqQuasigroupOps_zero_left (l : ℕ) :
    sebqQuasigroupOps 0 l = 0 := by
  simp [sebqQuasigroupOps_def]

@[simp]
lemma sebqQuasigroupOps_zero_right (n : ℕ) :
    sebqQuasigroupOps n 0 = 0 := by
  simp [sebqQuasigroupOps_def]

@[simp]
lemma sebqQuasigroupOps_succ_right (n l : ℕ) :
    sebqQuasigroupOps n (l + 1) = sebqQuasigroupOps n l + n := by
  simp [sebqQuasigroupOps_def, add_mul]

/-- Exact number of binary block XOR additions in `xorTail` across `l` message blocks of state
length `n` (summing `n` blocks takes `n - 1` binary XORs per block). -/
def sebqBlockXorOps (n l : ℕ) : ℕ :=
  l * (n - 1)

/-- Definitional unfolding of `sebqBlockXorOps`. -/
lemma sebqBlockXorOps_def (n l : ℕ) :
    sebqBlockXorOps n l = l * (n - 1) :=
  rfl

@[simp]
lemma sebqBlockXorOps_zero_left (l : ℕ) :
    sebqBlockXorOps 0 l = 0 := by
  simp [sebqBlockXorOps_def]

@[simp]
lemma sebqBlockXorOps_one_left (l : ℕ) :
    sebqBlockXorOps 1 l = 0 := by
  simp [sebqBlockXorOps_def]

@[simp]
lemma sebqBlockXorOps_zero_right (n : ℕ) :
    sebqBlockXorOps n 0 = 0 := by
  simp [sebqBlockXorOps_def]

@[simp]
lemma sebqBlockXorOps_succ_right (n l : ℕ) :
    sebqBlockXorOps n (l + 1) = sebqBlockXorOps n l + (n - 1) := by
  simp [sebqBlockXorOps_def, add_mul]

/-- Exact number of bit-level XOR operations across `l` message blocks of `k`-bit elements with
chaining state length `n`. -/
def sebqBitXorOps (n l k : ℕ) : ℕ :=
  l * (n - 1) * k

/-- Definitional unfolding of `sebqBitXorOps`. -/
lemma sebqBitXorOps_def (n l k : ℕ) :
    sebqBitXorOps n l k = l * (n - 1) * k :=
  rfl

@[simp]
lemma sebqBitXorOps_zero_left (l k : ℕ) :
    sebqBitXorOps 0 l k = 0 := by
  simp [sebqBitXorOps_def]

@[simp]
lemma sebqBitXorOps_one_left (l k : ℕ) :
    sebqBitXorOps 1 l k = 0 := by
  simp [sebqBitXorOps_def]

@[simp]
lemma sebqBitXorOps_zero_mid (n k : ℕ) :
    sebqBitXorOps n 0 k = 0 := by
  simp [sebqBitXorOps_def]

@[simp]
lemma sebqBitXorOps_zero_right (n l : ℕ) :
    sebqBitXorOps n l 0 = 0 := by
  simp [sebqBitXorOps_def]

@[simp]
lemma sebqBitXorOps_succ_mid (n l k : ℕ) :
    sebqBitXorOps n (l + 1) k = sebqBitXorOps n l k + (n - 1) * k := by
  simp [sebqBitXorOps_def, add_mul]

/-- Exact total block-level operations (quasigroup lookups plus block XOR additions) for `l`
message blocks and state length `n`. -/
def sebqExactBlockOps (n l : ℕ) : ℕ :=
  sebqQuasigroupOps n l + sebqBlockXorOps n l

/-- Definitional unfolding of `sebqExactBlockOps`. -/
lemma sebqExactBlockOps_def (n l : ℕ) :
    sebqExactBlockOps n l = sebqQuasigroupOps n l + sebqBlockXorOps n l :=
  rfl

@[simp]
lemma sebqExactBlockOps_zero_left (l : ℕ) :
    sebqExactBlockOps 0 l = 0 := by
  simp [sebqExactBlockOps_def]

@[simp]
lemma sebqExactBlockOps_zero_right (n : ℕ) :
    sebqExactBlockOps n 0 = 0 := by
  simp [sebqExactBlockOps_def]

@[simp]
lemma sebqExactBlockOps_succ_right (n l : ℕ) :
    sebqExactBlockOps n (l + 1) = sebqExactBlockOps n l + (n + (n - 1)) := by
  simp only [sebqExactBlockOps_def, sebqQuasigroupOps_succ_right, sebqBlockXorOps_succ_right]
  ring

/-- Closed-form expression `l * (2 * n - 1)` for `sebqExactBlockOps n l` when `1 ≤ n`. -/
theorem sebqExactBlockOps_eq (n l : ℕ) (hn : 1 ≤ n) :
    sebqExactBlockOps n l = l * (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sebqExactBlockOps_def, sebqQuasigroupOps_def, sebqBlockXorOps_def]
  have h1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have h2 : 2 * (m + 1) - 1 = (m + 1) + m := by omega
  rw [h1, h2, mul_add]

/-- Exact total mixed operations (quasigroup lookups plus bit-level XORs) for `l` message blocks
of `k`-bit elements with chaining state length `n`. -/
def sebqExactBitOps (n l k : ℕ) : ℕ :=
  sebqQuasigroupOps n l + sebqBitXorOps n l k

/-- Definitional unfolding of `sebqExactBitOps`. -/
lemma sebqExactBitOps_def (n l k : ℕ) :
    sebqExactBitOps n l k = sebqQuasigroupOps n l + sebqBitXorOps n l k :=
  rfl

@[simp]
lemma sebqExactBitOps_zero_left (l k : ℕ) :
    sebqExactBitOps 0 l k = 0 := by
  simp [sebqExactBitOps_def]

@[simp]
lemma sebqExactBitOps_zero_mid (n k : ℕ) :
    sebqExactBitOps n 0 k = 0 := by
  simp [sebqExactBitOps_def]

@[simp]
lemma sebqExactBitOps_succ_mid (n l k : ℕ) :
    sebqExactBitOps n (l + 1) k = sebqExactBitOps n l k + (n + (n - 1) * k) := by
  simp only [sebqExactBitOps_def, sebqQuasigroupOps_succ_right, sebqBitXorOps_succ_mid]
  ring

/-- Closed-form expression `l * (n + (n - 1) * k)` for `sebqExactBitOps n l k`. -/
theorem sebqExactBitOps_eq (n l k : ℕ) :
    sebqExactBitOps n l k = l * (n + (n - 1) * k) := by
  rw [sebqExactBitOps_def, sebqQuasigroupOps_def, sebqBitXorOps_def, mul_add, mul_assoc]

/-- Operation count `n + (l - 1) * (n + k)` stated in the paper's encryption operation-count
proposition for `l` message blocks of `k` bits and initial vector length `n`. -/
def paperEncOps (n l k : ℕ) : ℕ :=
  n + (l - 1) * (n + k)

/-- Definitional unfolding of `paperEncOps`. -/
lemma paperEncOps_def (n l k : ℕ) :
    paperEncOps n l k = n + (l - 1) * (n + k) :=
  rfl

@[simp]
lemma paperEncOps_zero_mid (n k : ℕ) :
    paperEncOps n 0 k = n := by
  simp [paperEncOps_def]

@[simp]
lemma paperEncOps_one_mid (n k : ℕ) :
    paperEncOps n 1 k = n := by
  simp [paperEncOps_def]

@[simp]
lemma paperEncOps_succ_succ_mid (n l k : ℕ) :
    paperEncOps n (l + 2) k = paperEncOps n (l + 1) k + (n + k) := by
  have h1 : l + 2 - 1 = (l + 1 - 1) + 1 := by omega
  rw [paperEncOps_def, paperEncOps_def, h1, add_mul, one_mul]
  ring

/-- Operation count `n + (l - 1) * (n + k)` stated in the paper's decryption operation-count
proposition for `l` ciphertext blocks of `k` bits and initial vector length `n`. -/
def paperDecOps (n l k : ℕ) : ℕ :=
  n + (l - 1) * (n + k)

/-- Definitional unfolding of `paperDecOps`. -/
lemma paperDecOps_def (n l k : ℕ) :
    paperDecOps n l k = n + (l - 1) * (n + k) :=
  rfl

@[simp]
lemma paperDecOps_eq_paperEncOps (n l k : ℕ) :
    paperDecOps n l k = paperEncOps n l k :=
  rfl

/-- Combined encryption-plus-decryption operation count `2 * (n + (l - 1) * (n + k))`. -/
def paperTotalOps (n l k : ℕ) : ℕ :=
  2 * paperEncOps n l k

/-- Definitional unfolding of `paperTotalOps`. -/
lemma paperTotalOps_def (n l k : ℕ) :
    paperTotalOps n l k = 2 * paperEncOps n l k :=
  rfl

@[simp]
lemma paperTotalOps_zero_mid (n k : ℕ) :
    paperTotalOps n 0 k = 2 * n := by
  simp [paperTotalOps_def]

@[simp]
lemma paperTotalOps_one_mid (n k : ℕ) :
    paperTotalOps n 1 k = 2 * n := by
  simp [paperTotalOps_def]

@[simp]
lemma paperTotalOps_succ_succ_mid (n l k : ℕ) :
    paperTotalOps n (l + 2) k = paperTotalOps n (l + 1) k + 2 * (n + k) := by
  simp only [paperTotalOps_def, paperEncOps_succ_succ_mid, mul_add]

/-- `paperTotalOps n l k` equals the sum of `paperEncOps n l k` and `paperDecOps n l k`. -/
theorem paperTotalOps_eq_enc_add_dec (n l k : ℕ) :
    paperTotalOps n l k = paperEncOps n l k + paperDecOps n l k := by
  rw [paperTotalOps_def, paperDecOps_eq_paperEncOps, two_mul]

end OperationCounts

/-! ### Instrumented Table Evaluators and Exact Operation Counts -/

section InstrumentedEvaluators

/-- Recursive left-fold sum of `v : Fin (m + 1) → Q` instrumented with its exact count of binary
group additions (charging `1` addition per binary `+` step). -/
def sumWithOps {Q : Type*} [AddCommGroup Q] :
    {m : ℕ} → (Fin (m + 1) → Q) → Q × ℕ
  | 0, v => (v 0, 0)
  | m + 1, v =>
    let prev := sumWithOps (Fin.init v)
    (prev.1 + v (Fin.last (m + 1)), prev.2 + 1)

@[simp]
lemma sumWithOps_zero {Q : Type*} [AddCommGroup Q] (v : Fin 1 → Q) :
    sumWithOps v = (v 0, 0) :=
  rfl

lemma sumWithOps_succ {Q : Type*} [AddCommGroup Q] {m : ℕ} (v : Fin (m + 2) → Q) :
    sumWithOps v =
      let prev := sumWithOps (Fin.init v)
      (prev.1 + v (Fin.last (m + 1)), prev.2 + 1) :=
  rfl

/-- The value returned by `sumWithOps v` equals `∑ i : Fin (m + 1), v i`. -/
theorem sumWithOps_fst {Q : Type*} [AddCommGroup Q] :
    ∀ {m : ℕ} (v : Fin (m + 1) → Q), (sumWithOps v).1 = ∑ i : Fin (m + 1), v i
  | 0, v => by simp
  | m + 1, v => by
    rw [sumWithOps_succ, Fin.sum_univ_castSucc]
    dsimp only
    rw [sumWithOps_fst (Fin.init v)]
    rfl

/-- Summing `m + 1` elements via `sumWithOps` performs `m` binary additions. -/
@[simp]
theorem sumWithOps_snd {Q : Type*} [AddCommGroup Q] :
    ∀ {m : ℕ} (v : Fin (m + 1) → Q), (sumWithOps v).2 = m
  | 0, _ => rfl
  | m + 1, v => by
    rw [sumWithOps_succ]
    dsimp only
    rw [sumWithOps_snd (Fin.init v)]

/-- Cost-instrumented tail-sum mixing map computing `xorTail v` together with the number of
binary group additions performed. -/
def xorTailWithOps {Q : Type*} [AddCommGroup Q] :
    {n : ℕ} → (Fin n → Q) → (Fin n → Q) × ℕ
  | 0, _ => (Fin.elim0, 0)
  | m + 1, v =>
    let s := sumWithOps v
    (fun i ↦ if i.val + 1 < m + 1 then v i else s.1, s.2)

@[simp]
lemma xorTailWithOps_zero {Q : Type*} [AddCommGroup Q] (v : Fin 0 → Q) :
    xorTailWithOps v = (Fin.elim0, 0) :=
  rfl

lemma xorTailWithOps_succ {Q : Type*} [AddCommGroup Q] {m : ℕ} (v : Fin (m + 1) → Q) :
    xorTailWithOps v =
      let s := sumWithOps v
      (fun i ↦ if i.val + 1 < m + 1 then v i else s.1, s.2) :=
  rfl

/-- The vector returned by `xorTailWithOps v` coincides with `xorTail v`. -/
theorem xorTailWithOps_fst {Q : Type*} [AddCommGroup Q] :
    ∀ {n : ℕ} (v : Fin n → Q), (xorTailWithOps v).1 = xorTail v
  | 0, v => funext fun i ↦ i.elim0
  | m + 1, v => by
    rw [xorTailWithOps_succ, xorTail_def]
    dsimp only
    rw [sumWithOps_fst v]

/-- Applying `xorTailWithOps` on a vector of length `n` performs `n - 1` binary additions. -/
@[simp]
theorem xorTailWithOps_snd {Q : Type*} [AddCommGroup Q] :
    ∀ {n : ℕ} (v : Fin n → Q), (xorTailWithOps v).2 = n - 1
  | 0, _ => rfl
  | m + 1, v => by
    rw [xorTailWithOps_succ]
    dsimp only
    rw [sumWithOps_snd v, Nat.add_sub_cancel]

/-- Cost-instrumented forward prefix computation of rows `0, ..., r` (`r ≤ n`) of an encryption
column, charging `1` quasigroup `*` operation per row step. -/
def sebqEncRawPrefixWithOps {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) : (r : ℕ) → r ≤ n → (Fin (r + 1) → Q) × ℕ
  | 0, _ => (fun _ ↦ m, 0)
  | r + 1, hr =>
    let prev := sebqEncRawPrefixWithOps L prevCol m r (Nat.le_of_succ_le hr)
    let nextVal := L (prevCol ⟨r, hr⟩) (prev.1 (Fin.last r))
    (Fin.snoc prev.1 nextVal, prev.2 + 1)

@[simp]
lemma sebqEncRawPrefixWithOps_zero {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (hr : 0 ≤ n) :
    sebqEncRawPrefixWithOps L prevCol m 0 hr = (fun _ ↦ m, 0) :=
  rfl

lemma sebqEncRawPrefixWithOps_succ {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (r : ℕ) (hr : r + 1 ≤ n) :
    sebqEncRawPrefixWithOps L prevCol m (r + 1) hr =
      let prev := sebqEncRawPrefixWithOps L prevCol m r (Nat.le_of_succ_le hr)
      let nextVal := L (prevCol ⟨r, hr⟩) (prev.1 (Fin.last r))
      (Fin.snoc prev.1 nextVal, prev.2 + 1) :=
  rfl

private lemma sebqEncRawPrefixWithOps_fst_aux {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    ∀ (r : ℕ) (hr : r ≤ n) (t : Fin (r + 1)),
      (sebqEncRawPrefixWithOps L prevCol m r hr).1 t =
        sebqEncRawColumn L prevCol m ⟨t.val, by omega⟩
  | 0, hr, t => by
    fin_cases t
    rw [sebqEncRawPrefixWithOps_zero]
    exact (sebqEncRawColumn_zero L prevCol m).symm
  | r + 1, hr, t => by
    rw [sebqEncRawPrefixWithOps_succ]
    dsimp only
    induction t using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have ih := sebqEncRawPrefixWithOps_fst_aux L prevCol m r (Nat.le_of_succ_le hr) (Fin.last r)
      have hidx1 : (⟨(Fin.last r : Fin (r + 1)).val, by omega⟩ : Fin (n + 1)) =
          (⟨r, hr⟩ : Fin n).castSucc :=
        Fin.ext rfl
      have hidx2 : (⟨(Fin.last (r + 1) : Fin (r + 2)).val, by omega⟩ : Fin (n + 1)) =
          (⟨r, hr⟩ : Fin n).succ :=
        Fin.ext rfl
      rw [ih, hidx1, hidx2, sebqEncRawColumn_succ]
    | cast s =>
      rw [Fin.snoc_castSucc]
      exact sebqEncRawPrefixWithOps_fst_aux L prevCol m r (Nat.le_of_succ_le hr) s

/-- At `r = n`, `sebqEncRawPrefixWithOps` produces `sebqEncRawColumn L prevCol m`. -/
theorem sebqEncRawPrefixWithOps_fst {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    (sebqEncRawPrefixWithOps L prevCol m n le_rfl).1 = sebqEncRawColumn L prevCol m := by
  ext i
  exact sebqEncRawPrefixWithOps_fst_aux L prevCol m n le_rfl i

/-- Computing `r` rows of an encryption column via `sebqEncRawPrefixWithOps` performs `r`
quasigroup `*` operations. -/
@[simp]
theorem sebqEncRawPrefixWithOps_snd {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    ∀ (r : ℕ) (hr : r ≤ n), (sebqEncRawPrefixWithOps L prevCol m r hr).2 = r
  | 0, _ => rfl
  | r + 1, hr => by
    rw [sebqEncRawPrefixWithOps_succ]
    dsimp only
    rw [sebqEncRawPrefixWithOps_snd L prevCol m r (Nat.le_of_succ_le hr)]

/-- Cost-instrumented single-column encryption step computing `sebqEncColumn L prevCol m`
together with `(quasigroupOps, blockXorOps)`. -/
def sebqEncColumnWithOps {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) : (Q × (Fin n → Q)) × (ℕ × ℕ) :=
  let raw := sebqEncRawPrefixWithOps L prevCol m n le_rfl
  let updated := xorTailWithOps (fun i : Fin n ↦ raw.1 i.succ)
  ((raw.1 (Fin.last n), updated.1), (raw.2, updated.2))

/-- Definitional unfolding of `sebqEncColumnWithOps`. -/
lemma sebqEncColumnWithOps_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    sebqEncColumnWithOps L prevCol m =
      let raw := sebqEncRawPrefixWithOps L prevCol m n le_rfl
      let updated := xorTailWithOps (fun i : Fin n ↦ raw.1 i.succ)
      ((raw.1 (Fin.last n), updated.1), (raw.2, updated.2)) :=
  rfl

/-- The output pair of `sebqEncColumnWithOps L prevCol m` coincides with
`sebqEncColumn L prevCol m`. -/
theorem sebqEncColumnWithOps_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    (sebqEncColumnWithOps L prevCol m).1 = sebqEncColumn L prevCol m := by
  rw [sebqEncColumnWithOps_def, sebqEncColumn_def]
  dsimp only
  rw [sebqEncRawPrefixWithOps_fst, xorTailWithOps_fst]
  rfl

/-- A single column of encryption performs `n` quasigroup operations and `n - 1` block XORs. -/
@[simp]
theorem sebqEncColumnWithOps_snd {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    (sebqEncColumnWithOps L prevCol m).2 = (n, n - 1) := by
  rw [sebqEncColumnWithOps_def]
  dsimp only
  rw [sebqEncRawPrefixWithOps_snd, xorTailWithOps_snd]

/-- Cost-instrumented recursive execution of the 2D table encryption algorithm across `l` message
blocks and state length `n`, returning `((ciphertextBlocks, finalState), (quasigroupOps,
blockXorOps))`. -/
def sebqEncTableWithOps {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {l n : ℕ} → (Fin l → Q) → (Fin n → Q) → ((Fin l → Q) × (Fin n → Q)) × (ℕ × ℕ)
  | 0, _, _, R => ((Fin.elim0, R), (0, 0))
  | _ + 1, _, M, R =>
    let step := sebqEncColumnWithOps L R (M 0)
    let rest := sebqEncTableWithOps L (Fin.tail M) step.1.2
    ((Fin.cons step.1.1 rest.1.1, rest.1.2),
      (step.2.1 + rest.2.1, step.2.2 + rest.2.2))

@[simp]
lemma sebqEncTableWithOps_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (M : Fin 0 → Q) (R : Fin n → Q) :
    sebqEncTableWithOps L M R = ((Fin.elim0, R), (0, 0)) :=
  rfl

lemma sebqEncTableWithOps_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin (l + 1) → Q) (R : Fin n → Q) :
    sebqEncTableWithOps L M R =
      let step := sebqEncColumnWithOps L R (M 0)
      let rest := sebqEncTableWithOps L (Fin.tail M) step.1.2
      ((Fin.cons step.1.1 rest.1.1, rest.1.2),
        (step.2.1 + rest.2.1, step.2.2 + rest.2.2)) :=
  rfl

private lemma sebqEncStateTable_tail {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (M : Fin (l + 1) → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqEncStateTable L M R j.succ =
      sebqEncStateTable L (Fin.tail M) (sebqEncColumn L R (M 0)).2 j := by
  induction j using Fin.induction with
  | zero =>
    rw [sebqEncStateTable_succ, Fin.castSucc_zero, sebqEncStateTable_zero, sebqEncStateTable_zero]
  | succ k ih =>
    rw [sebqEncStateTable_succ, Fin.castSucc_succ, ih, sebqEncStateTable_succ]
    rfl

/-- The encrypted output pair returned by `sebqEncTableWithOps L M R` equals
`sebqEncTable L M R` for all `l, n : ℕ`. -/
theorem sebqEncTableWithOps_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ {l n : ℕ} (M : Fin l → Q) (R : Fin n → Q),
      (sebqEncTableWithOps L M R).1 = sebqEncTable L M R
  | 0, _, M, R => by
    rw [sebqEncTableWithOps_zero, sebqEncTable_def]
    refine Prod.ext (funext fun i ↦ i.elim0) ?_
    exact (sebqEncStateTable_zero L M R).symm
  | l + 1, _, M, R => by
    rw [sebqEncTableWithOps_succ]
    dsimp only
    have hcol : (sebqEncColumnWithOps L R (M 0)).1 = sebqEncColumn L R (M 0) :=
      sebqEncColumnWithOps_fst L R (M 0)
    have ih := sebqEncTableWithOps_fst L (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2
    rw [hcol] at ih ⊢
    have ih1 : (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumn L R (M 0)).2).1.1 =
        (sebqEncTable L (Fin.tail M) (sebqEncColumn L R (M 0)).2).1 :=
      congrArg Prod.fst ih
    have ih2 : (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumn L R (M 0)).2).1.2 =
        (sebqEncTable L (Fin.tail M) (sebqEncColumn L R (M 0)).2).2 :=
      congrArg Prod.snd ih
    rw [ih1, ih2, sebqEncTable_def, sebqEncTable_def]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · induction i using Fin.induction with
      | zero =>
        change (sebqEncColumn L R (M 0)).1 =
          (sebqEncColumn L (sebqEncStateTable L M R 0) (M 0)).1
        rw [sebqEncStateTable_zero]
      | succ j _ =>
        change (sebqEncColumn L
            (sebqEncStateTable L (Fin.tail M) (sebqEncColumn L R (M 0)).2 j.castSucc)
            (Fin.tail M j)).1 =
          (sebqEncColumn L (sebqEncStateTable L M R j.succ.castSucc) (M j.succ)).1
        rw [Fin.castSucc_succ, sebqEncStateTable_tail]
        rfl
    · exact (sebqEncStateTable_tail L M R (Fin.last l)).symm

/-- **Exact Operation Count for SEBQ Encryption**: for every `n ≥ 1` and `l : ℕ`, running the
table encryption algorithm performs `sebqQuasigroupOps n l = l * n` quasigroup `*` lookups and
`sebqBlockXorOps n l = l * (n - 1)` binary block XOR additions. -/
theorem sebqEnc_exact_ops_match {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 1 ≤ n) (M : Fin l → Q) (R : Fin n → Q) :
    (sebqEncTableWithOps L M R).2 = (sebqQuasigroupOps n l, sebqBlockXorOps n l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction l generalizing R with
  | zero => simp
  | succ k ih =>
    rw [sebqEncTableWithOps_succ]
    dsimp only
    have hstep := sebqEncColumnWithOps_snd L R (M 0)
    have hstep1 : (sebqEncColumnWithOps L R (M 0)).2.1 = m + 1 := congrArg Prod.fst hstep
    have hstep2 : (sebqEncColumnWithOps L R (M 0)).2.2 = (m + 1) - 1 := congrArg Prod.snd hstep
    have ihk := ih (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2
    have hrest1 :
        (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2).2.1 =
          sebqQuasigroupOps (m + 1) k :=
      congrArg Prod.fst ihk
    have hrest2 :
        (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2).2.2 =
          sebqBlockXorOps (m + 1) k :=
      congrArg Prod.snd ihk
    refine Prod.ext ?_ ?_
    · change (sebqEncColumnWithOps L R (M 0)).2.1 +
          (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2).2.1 =
        sebqQuasigroupOps (m + 1) (k + 1)
      rw [hstep1, hrest1, sebqQuasigroupOps_succ_right, add_comm]
    · change (sebqEncColumnWithOps L R (M 0)).2.2 +
          (sebqEncTableWithOps L (Fin.tail M) (sebqEncColumnWithOps L R (M 0)).1.2).2.2 =
        sebqBlockXorOps (m + 1) (k + 1)
      rw [hstep2, hrest2, sebqBlockXorOps_succ_right, add_comm]

/-- Total block-level and bit-level operation counts of `sebqEncTableWithOps` match
`sebqExactBlockOps n l` and `sebqExactBitOps n l k` for all `n ≥ 1`. -/
theorem sebqEnc_exact_total_ops_match {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 1 ≤ n) (k : ℕ) (M : Fin l → Q) (R : Fin n → Q) :
    (sebqEncTableWithOps L M R).2.1 + (sebqEncTableWithOps L M R).2.2 =
        sebqExactBlockOps n l ∧
      (sebqEncTableWithOps L M R).2.1 + (sebqEncTableWithOps L M R).2.2 * k =
        sebqExactBitOps n l k := by
  have h := sebqEnc_exact_ops_match L hn M R
  have h1 : (sebqEncTableWithOps L M R).2.1 = sebqQuasigroupOps n l := congrArg Prod.fst h
  have h2 : (sebqEncTableWithOps L M R).2.2 = sebqBlockXorOps n l := congrArg Prod.snd h
  rw [h1, h2, sebqExactBlockOps_def, sebqExactBitOps_def, sebqBlockXorOps_def, sebqBitXorOps_def]
  exact ⟨rfl, rfl⟩

/-- Cost-instrumented downward suffix computation of rows `m - d, ..., m` (`d ≤ m`) of a
decryption column for state length `n = m + 1`, charging `1` quasigroup `\` lookup per step. -/
noncomputable def sebqDecRawSuffixWithOps {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) : (d : ℕ) → d ≤ m → (Fin (d + 1) → Q) × ℕ
  | 0, _ => (fun _ ↦ c, 0)
  | d + 1, hd =>
    let prev := sebqDecRawSuffixWithOps L prevCol c d (Nat.le_of_succ_le hd)
    let newTop := L.ldiv (prevCol ⟨m - d, by omega⟩) (prev.1 0)
    (Fin.cons newTop prev.1, prev.2 + 1)

@[simp]
lemma sebqDecRawSuffixWithOps_zero {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (hd : 0 ≤ m) :
    sebqDecRawSuffixWithOps L prevCol c 0 hd = (fun _ ↦ c, 0) :=
  rfl

lemma sebqDecRawSuffixWithOps_succ {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (d : ℕ) (hd : d + 1 ≤ m) :
    sebqDecRawSuffixWithOps L prevCol c (d + 1) hd =
      let prev := sebqDecRawSuffixWithOps L prevCol c d (Nat.le_of_succ_le hd)
      let newTop := L.ldiv (prevCol ⟨m - d, by omega⟩) (prev.1 0)
      (Fin.cons newTop prev.1, prev.2 + 1) :=
  rfl

private lemma sebqDecRawSuffixWithOps_fst_aux {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    ∀ (d : ℕ) (hd : d ≤ m) (t : Fin (d + 1)),
      (sebqDecRawSuffixWithOps L prevCol c d hd).1 t =
        sebqDecRawColumn L prevCol c ⟨m - d + t.val, by omega⟩
  | 0, hd, t => by
    fin_cases t
    rw [sebqDecRawSuffixWithOps_zero]
    change c = sebqDecRawColumn L prevCol c ⟨m - 0 + 0, by omega⟩
    have hlast : (⟨m - 0 + 0, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp)
    rw [hlast, sebqDecRawColumn_last]
  | d + 1, hd, t => by
    rw [sebqDecRawSuffixWithOps_succ]
    dsimp only
    induction t using Fin.induction with
    | zero =>
      rw [Fin.cons_zero]
      have ih := sebqDecRawSuffixWithOps_fst_aux L prevCol c d (Nat.le_of_succ_le hd) 0
      let i : Fin m := ⟨m - (d + 1), by omega⟩
      have hidx0 : (⟨m - (d + 1) + (0 : Fin (d + 2)).val, by omega⟩ : Fin (m + 1)) =
          i.castSucc :=
        Fin.ext rfl
      have hidx1 : (⟨m - d + (0 : Fin (d + 1)).val, by omega⟩ : Fin (m + 1)) = i.succ :=
        Fin.ext (by simp [i]; omega)
      have hcol : (⟨m - d, by omega⟩ : Fin (m + 1)) = i.succ :=
        Fin.ext (by simp [i]; omega)
      rw [ih, hidx0, hidx1, hcol, sebqDecRawColumn_castSucc]
    | succ s _ =>
      rw [Fin.cons_succ]
      have ih := sebqDecRawSuffixWithOps_fst_aux L prevCol c d (Nat.le_of_succ_le hd) s
      have hidx : (⟨m - (d + 1) + s.succ.val, by omega⟩ : Fin (m + 1)) =
          ⟨m - d + s.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [ih, hidx]

/-- At `d = m`, `sebqDecRawSuffixWithOps` produces `sebqDecRawColumn L prevCol c`. -/
theorem sebqDecRawSuffixWithOps_fst {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    (sebqDecRawSuffixWithOps L prevCol c m le_rfl).1 = sebqDecRawColumn L prevCol c := by
  ext i
  have h := sebqDecRawSuffixWithOps_fst_aux L prevCol c m le_rfl i
  have hidx : (⟨m - m + i.val, by omega⟩ : Fin (m + 1)) = i :=
    Fin.ext (by simp)
  exact h.trans (congrArg (sebqDecRawColumn L prevCol c) hidx)

/-- Computing `d` downward steps of a decryption column via `sebqDecRawSuffixWithOps` performs `d`
quasigroup `\` operations. -/
@[simp]
theorem sebqDecRawSuffixWithOps_snd {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    ∀ (d : ℕ) (hd : d ≤ m), (sebqDecRawSuffixWithOps L prevCol c d hd).2 = d
  | 0, _ => rfl
  | d + 1, hd => by
    rw [sebqDecRawSuffixWithOps_succ]
    dsimp only
    rw [sebqDecRawSuffixWithOps_snd L prevCol c d (Nat.le_of_succ_le hd)]

/-- Cost-instrumented single-column decryption step computing `sebqDecColumn L prevCol c`
together with `(quasigroupOps, blockXorOps)`. -/
noncomputable def sebqDecColumnWithOps {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {n : ℕ} → (Fin n → Q) → Q → (Q × (Fin n → Q)) × (ℕ × ℕ)
  | 0, _, c => ((c, Fin.elim0), (0, 0))
  | m + 1, prevCol, c =>
    let raw := sebqDecRawSuffixWithOps L prevCol c m le_rfl
    let mBlock := L.ldiv (prevCol 0) (raw.1 0)
    let updated := xorTailWithOps raw.1
    ((mBlock, updated.1), (raw.2 + 1, updated.2))

@[simp]
lemma sebqDecColumnWithOps_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    (prevCol : Fin 0 → Q) (c : Q) :
    sebqDecColumnWithOps L prevCol c = ((c, Fin.elim0), (0, 0)) :=
  rfl

lemma sebqDecColumnWithOps_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    sebqDecColumnWithOps L prevCol c =
      let raw := sebqDecRawSuffixWithOps L prevCol c m le_rfl
      let mBlock := L.ldiv (prevCol 0) (raw.1 0)
      let updated := xorTailWithOps raw.1
      ((mBlock, updated.1), (raw.2 + 1, updated.2)) :=
  rfl

/-- The decrypted output pair of `sebqDecColumnWithOps L prevCol c` coincides with
`sebqDecColumn L prevCol c` for all `n ≥ 1`. -/
theorem sebqDecColumnWithOps_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    (sebqDecColumnWithOps L prevCol c).1 = sebqDecColumn L prevCol c := by
  rw [sebqDecColumnWithOps_succ, sebqDecColumn_def]
  dsimp only
  rw [sebqDecRawSuffixWithOps_fst, xorTailWithOps_fst]

/-- A single column of decryption performs `n` quasigroup `\` operations and `n - 1` block
XORs. -/
@[simp]
theorem sebqDecColumnWithOps_snd {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ {n : ℕ} (prevCol : Fin n → Q) (c : Q),
      (sebqDecColumnWithOps L prevCol c).2 = (n, n - 1)
  | 0, _, _ => rfl
  | m + 1, prevCol, c => by
    rw [sebqDecColumnWithOps_succ]
    dsimp only
    rw [sebqDecRawSuffixWithOps_snd, xorTailWithOps_snd]

/-- Cost-instrumented recursive execution of the 2D table decryption algorithm across `l`
ciphertext blocks and state length `n`, returning `((plaintextBlocks, finalState), (quasigroupOps,
blockXorOps))`. -/
noncomputable def sebqDecTableWithOps {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {l n : ℕ} → (Fin l → Q) → (Fin n → Q) → ((Fin l → Q) × (Fin n → Q)) × (ℕ × ℕ)
  | 0, _, _, R => ((Fin.elim0, R), (0, 0))
  | _ + 1, _, C, R =>
    let step := sebqDecColumnWithOps L R (C 0)
    let rest := sebqDecTableWithOps L (Fin.tail C) step.1.2
    ((Fin.cons step.1.1 rest.1.1, rest.1.2),
      (step.2.1 + rest.2.1, step.2.2 + rest.2.2))

@[simp]
lemma sebqDecTableWithOps_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (C : Fin 0 → Q) (R : Fin n → Q) :
    sebqDecTableWithOps L C R = ((Fin.elim0, R), (0, 0)) :=
  rfl

lemma sebqDecTableWithOps_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin (l + 1) → Q) (R : Fin n → Q) :
    sebqDecTableWithOps L C R =
      let step := sebqDecColumnWithOps L R (C 0)
      let rest := sebqDecTableWithOps L (Fin.tail C) step.1.2
      ((Fin.cons step.1.1 rest.1.1, rest.1.2),
        (step.2.1 + rest.2.1, step.2.2 + rest.2.2)) :=
  rfl

private lemma sebqDecStateTable_tail {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (C : Fin (l + 1) → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqDecStateTable L C R j.succ =
      sebqDecStateTable L (Fin.tail C) (sebqDecColumn L R (C 0)).2 j := by
  induction j using Fin.induction with
  | zero =>
    rw [sebqDecStateTable_succ, Fin.castSucc_zero, sebqDecStateTable_zero, sebqDecStateTable_zero]
  | succ k ih =>
    rw [sebqDecStateTable_succ, Fin.castSucc_succ, ih, sebqDecStateTable_succ]
    rfl

/-- The decrypted output pair returned by `sebqDecTableWithOps L C R` equals
`sebqDecTable L C R` for all `l : ℕ` and `n = m + 1`. -/
theorem sebqDecTableWithOps_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ {l m : ℕ} (C : Fin l → Q) (R : Fin (m + 1) → Q),
      (sebqDecTableWithOps L C R).1 = sebqDecTable L C R
  | 0, _, C, R => by
    rw [sebqDecTableWithOps_zero, sebqDecTable_def]
    refine Prod.ext (funext fun i ↦ i.elim0) ?_
    exact (sebqDecStateTable_zero L C R).symm
  | l + 1, _, C, R => by
    rw [sebqDecTableWithOps_succ]
    dsimp only
    have hcol : (sebqDecColumnWithOps L R (C 0)).1 = sebqDecColumn L R (C 0) :=
      sebqDecColumnWithOps_fst L R (C 0)
    have ih := sebqDecTableWithOps_fst L (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2
    rw [hcol] at ih ⊢
    have ih1 : (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumn L R (C 0)).2).1.1 =
        (sebqDecTable L (Fin.tail C) (sebqDecColumn L R (C 0)).2).1 :=
      congrArg Prod.fst ih
    have ih2 : (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumn L R (C 0)).2).1.2 =
        (sebqDecTable L (Fin.tail C) (sebqDecColumn L R (C 0)).2).2 :=
      congrArg Prod.snd ih
    rw [ih1, ih2, sebqDecTable_def, sebqDecTable_def]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · induction i using Fin.induction with
      | zero =>
        change (sebqDecColumn L R (C 0)).1 =
          (sebqDecColumn L (sebqDecStateTable L C R 0) (C 0)).1
        rw [sebqDecStateTable_zero]
      | succ j _ =>
        change (sebqDecColumn L
            (sebqDecStateTable L (Fin.tail C) (sebqDecColumn L R (C 0)).2 j.castSucc)
            (Fin.tail C j)).1 =
          (sebqDecColumn L (sebqDecStateTable L C R j.succ.castSucc) (C j.succ)).1
        rw [Fin.castSucc_succ, sebqDecStateTable_tail]
        rfl
    · exact (sebqDecStateTable_tail L C R (Fin.last l)).symm

/-- **Exact Operation Count for SEBQ Decryption**: for every `n ≥ 1` and `l : ℕ`, running the
table decryption algorithm performs `sebqQuasigroupOps n l = l * n` quasigroup `\` lookups and
`sebqBlockXorOps n l = l * (n - 1)` binary block XOR additions. -/
theorem sebqDec_exact_ops_match {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 1 ≤ n) (C : Fin l → Q) (R : Fin n → Q) :
    (sebqDecTableWithOps L C R).2 = (sebqQuasigroupOps n l, sebqBlockXorOps n l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction l generalizing R with
  | zero => simp
  | succ k ih =>
    rw [sebqDecTableWithOps_succ]
    dsimp only
    have hstep := sebqDecColumnWithOps_snd L R (C 0)
    have hstep1 : (sebqDecColumnWithOps L R (C 0)).2.1 = m + 1 := congrArg Prod.fst hstep
    have hstep2 : (sebqDecColumnWithOps L R (C 0)).2.2 = (m + 1) - 1 := congrArg Prod.snd hstep
    have ihk := ih (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2
    have hrest1 :
        (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2).2.1 =
          sebqQuasigroupOps (m + 1) k :=
      congrArg Prod.fst ihk
    have hrest2 :
        (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2).2.2 =
          sebqBlockXorOps (m + 1) k :=
      congrArg Prod.snd ihk
    refine Prod.ext ?_ ?_
    · change (sebqDecColumnWithOps L R (C 0)).2.1 +
          (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2).2.1 =
        sebqQuasigroupOps (m + 1) (k + 1)
      rw [hstep1, hrest1, sebqQuasigroupOps_succ_right, add_comm]
    · change (sebqDecColumnWithOps L R (C 0)).2.2 +
          (sebqDecTableWithOps L (Fin.tail C) (sebqDecColumnWithOps L R (C 0)).1.2).2.2 =
        sebqBlockXorOps (m + 1) (k + 1)
      rw [hstep2, hrest2, sebqBlockXorOps_succ_right, add_comm]

/-- Total block-level and bit-level operation counts of `sebqDecTableWithOps` match
`sebqExactBlockOps n l` and `sebqExactBitOps n l k` for all `n ≥ 1`. -/
theorem sebqDec_exact_total_ops_match {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 1 ≤ n) (k : ℕ) (C : Fin l → Q) (R : Fin n → Q) :
    (sebqDecTableWithOps L C R).2.1 + (sebqDecTableWithOps L C R).2.2 =
        sebqExactBlockOps n l ∧
      (sebqDecTableWithOps L C R).2.1 + (sebqDecTableWithOps L C R).2.2 * k =
        sebqExactBitOps n l k := by
  have h := sebqDec_exact_ops_match L hn C R
  have h1 : (sebqDecTableWithOps L C R).2.1 = sebqQuasigroupOps n l := congrArg Prod.fst h
  have h2 : (sebqDecTableWithOps L C R).2.2 = sebqBlockXorOps n l := congrArg Prod.snd h
  rw [h1, h2, sebqExactBlockOps_def, sebqExactBitOps_def, sebqBlockXorOps_def, sebqBitXorOps_def]
  exact ⟨rfl, rfl⟩

/-- End-to-end round-trip correctness and exact combined operation count of running
`sebqEncTableWithOps` followed by `sebqDecTableWithOps` for `n = m + 1`: recovers
`(M, (sebqEncTable L M R).2)` while performing `2 * sebqExactBlockOps (m + 1) l` block
operations (`2 * sebqExactBitOps (m + 1) l k` mixed bit operations). -/
theorem sebqDecTableWithOps_sebqEncTableWithOps {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    (l m k : ℕ) (M : Fin l → Q) (R : Fin (m + 1) → Q) :
    let enc := sebqEncTableWithOps L M R
    let dec := sebqDecTableWithOps L enc.1.1 R
    dec.1 = (M, (sebqEncTable L M R).2) ∧
      enc.2.1 + enc.2.2 + (dec.2.1 + dec.2.2) = 2 * sebqExactBlockOps (m + 1) l ∧
      enc.2.1 + enc.2.2 * k + (dec.2.1 + dec.2.2 * k) = 2 * sebqExactBitOps (m + 1) l k := by
  have hn : 1 ≤ m + 1 := Nat.succ_pos m
  have henc_fst : (sebqEncTableWithOps L M R).1 = sebqEncTable L M R :=
    sebqEncTableWithOps_fst L M R
  have hdec_fst :
      (sebqDecTableWithOps L (sebqEncTableWithOps L M R).1.1 R).1 =
        sebqDecTable L (sebqEncTable L M R).1 R := by
    rw [sebqDecTableWithOps_fst, henc_fst]
  have hrt : sebqDecTable L (sebqEncTable L M R).1 R = (M, (sebqEncTable L M R).2) :=
    sebqDecTable_sebqEncTable L hn M R
  have henc_ops := sebqEnc_exact_total_ops_match L hn k M R
  have hdec_ops :=
    sebqDec_exact_total_ops_match L hn k (sebqEncTableWithOps L M R).1.1 R
  refine ⟨hdec_fst.trans hrt, ?_, ?_⟩
  · rw [henc_ops.1, hdec_ops.1, two_mul]
  · rw [henc_ops.2, hdec_ops.2, two_mul]

/-- Benchmark instantiation of `sebqEnc_exact_ops_match` and `sebqDec_exact_ops_match` on
`sebqSampleQuasigroup2` over `Fin 2 → ZMod 2` (`k = 2`, `l = 2`, `n = 2`), yielding `4` quasigroup
lookups, `2` block XORs, `4` bit XORs, and `8` total mixed operations. -/
theorem sebqSampleQuasigroup2_ops_example
    (M : Fin 2 → (Fin 2 → ZMod 2)) (R : Fin 2 → (Fin 2 → ZMod 2)) :
    (sebqEncTableWithOps sebqSampleQuasigroup2 M R).2 = (4, 2) ∧
      (sebqDecTableWithOps sebqSampleQuasigroup2
        (sebqEncTableWithOps sebqSampleQuasigroup2 M R).1.1 R).2 = (4, 2) ∧
      sebqExactBlockOps 2 2 = 6 ∧
      sebqExactBitOps 2 2 2 = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sebqEnc_exact_ops_match sebqSampleQuasigroup2 (by omega : 1 ≤ 2) M R]
    norm_num [sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · rw [sebqDec_exact_ops_match sebqSampleQuasigroup2 (by omega : 1 ≤ 2)]
    norm_num [sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · norm_num [sebqExactBlockOps_def, sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · norm_num [sebqExactBitOps_def, sebqQuasigroupOps_def, sebqBitXorOps_def]

/-- Benchmark instantiation of `sebqEnc_exact_ops_match` and `sebqDec_exact_ops_match` on the
non-associative order-`5` quasigroup `table1Quasigroup` over `Fin 5` (`l = 3`, `n = 2`), yielding
`6` quasigroup lookups and `3` block additions (`9` total block operations) per pass. -/
theorem table1Quasigroup_ops_example (M : Fin 3 → Fin 5) (R : Fin 2 → Fin 5) :
    (sebqEncTableWithOps table1Quasigroup M R).2 = (6, 3) ∧
      (sebqDecTableWithOps table1Quasigroup
        (sebqEncTableWithOps table1Quasigroup M R).1.1 R).2 = (6, 3) ∧
      sebqExactBlockOps 2 3 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sebqEnc_exact_ops_match table1Quasigroup (by omega : 1 ≤ 2) M R]
    norm_num [sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · rw [sebqDec_exact_ops_match table1Quasigroup (by omega : 1 ≤ 2)]
    norm_num [sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · norm_num [sebqExactBlockOps_def, sebqQuasigroupOps_def, sebqBlockXorOps_def]

end InstrumentedEvaluators

/-! ### Complexity Bounds, Concrete Parameters & Erratum 3 -/

section ComplexityAndErratum3

/-- Linear complexity bound `paperEncOps n l k ≤ (n + k) * l` for all `n, k : ℕ` and `1 ≤ l`,
establishing $\mathcal{O}(nl)$ encryption complexity for fixed `k`. -/
theorem paperEncOps_linear_bound (n k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    paperEncOps n l k ≤ (n + k) * l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [paperEncOps_def, Nat.succ_sub_one]
  calc n + m * (n + k)
      ≤ (n + k) + m * (n + k) := by omega
    _ = (n + k) * (m + 1) := by ring

/-- Linear complexity bound `paperTotalOps n l k ≤ 2 * (n + k) * l` for all `n, k : ℕ` and
`1 ≤ l`, establishing $\mathcal{O}(nl)$ combined encryption-and-decryption complexity for fixed
`k`. -/
theorem paperTotalOps_linear_bound (n k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    paperTotalOps n l k ≤ 2 * (n + k) * l := by
  rw [paperTotalOps_def, mul_assoc]
  exact Nat.mul_le_mul_left 2 (paperEncOps_linear_bound n k hl)

/-- Linear complexity bound `sebqExactBitOps n l k ≤ (n + (n - 1) * k) * l` for all
`n, l, k : ℕ`. -/
theorem sebqExactBitOps_linear_bound (n l k : ℕ) :
    sebqExactBitOps n l k ≤ (n + (n - 1) * k) * l := by
  rw [sebqExactBitOps_eq, mul_comm]

/-- Verification of the 128-bit ciphertext operation count `380` for `Q = \mathbb{F}_2^4`
(`k = 4`), `32`-bit initial vector (`n = 8`), and `128`-bit message (`l = 32`). -/
theorem paperEncOps_128bit_params :
    paperEncOps 8 32 4 = 380 := by
  norm_num [paperEncOps_def]

/-- Verification of the 256-bit ciphertext operation count `764` for `Q = \mathbb{F}_2^4`
(`k = 4`), `32`-bit initial vector (`n = 8`), and `256`-bit message (`l = 64`). -/
theorem paperEncOps_256bit_params :
    paperEncOps 8 64 4 = 764 := by
  norm_num [paperEncOps_def]

/-- **Erratum 3a (Single-Block Vector Update Omission)**: for `l = 1`, `n ≥ 2`, and `k ≥ 1`,
`paperEncOps n 1 k = n` is strictly smaller than both the exact block operation count
`sebqExactBlockOps n 1 = n + (n - 1)` and the exact bit-level operation count
`sebqExactBitOps n 1 k = n + (n - 1) * k`, because `paperEncOps` drops the `n - 1` block XORs
(`(n - 1) * k` bit XORs) of the vector update when `l = 1`. -/
theorem paperEncOps_one_block_lt_exact (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    paperEncOps n 1 k < sebqExactBlockOps n 1 ∧
      paperEncOps n 1 k < sebqExactBitOps n 1 k := by
  rw [paperEncOps_one_mid, sebqExactBlockOps_def, sebqExactBitOps_def,
    sebqQuasigroupOps_def, sebqBlockXorOps_def, sebqBitXorOps_def, one_mul, one_mul]
  have hsub : 0 < n - 1 := by omega
  have hmul : 0 < (n - 1) * k := Nat.mul_pos hsub hk
  omega

private lemma factor_64_16 {n l k : ℕ} (hl : l * k = 64) (hn : n * k = 16) :
    (n = 16 ∧ l = 64 ∧ k = 1) ∨
      (n = 8 ∧ l = 32 ∧ k = 2) ∨
      (n = 4 ∧ l = 16 ∧ k = 4) ∨
      (n = 2 ∧ l = 8 ∧ k = 8) ∨
      (n = 1 ∧ l = 4 ∧ k = 16) := by
  have hk_le : k ≤ 16 := by
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp at hn
    · exact Nat.le_of_dvd (by omega) ⟨n, by rw [mul_comm]; exact hn.symm⟩
  interval_cases k
  · simp at hn
  · simp only [mul_one] at hl hn; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- **Erratum 3b (64-Bit Plaintext / 16-Bit IV Operation Count Discrepancy)**: for a 64-bit
plaintext (`l * k = 64`) and 16-bit initial vector (`n * k = 16`), `paperEncOps 4 16 4 = 124`
(when `Q = \mathbb{F}_2^4`), `paperEncOps 2 8 8 = 72` (when `Q = \mathbb{F}_2^8`),
`paperEncOps 4 16 0 = 64`, and `paperEncOps n l k ≠ 70` for every factorization `l * k = 64`,
`n * k = 16`. -/
theorem paperEncOps_64bit_discrepancy :
    paperEncOps 4 16 4 = 124 ∧
      paperEncOps 2 8 8 = 72 ∧
      paperEncOps 4 16 0 = 64 ∧
      (∀ n l k : ℕ, l * k = 64 → n * k = 16 → paperEncOps n l k ≠ 70) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [paperEncOps_def]
  · norm_num [paperEncOps_def]
  · norm_num [paperEncOps_def]
  · intro n l k hl hn
    rcases factor_64_16 hl hn with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num [paperEncOps_def]

/-- Exact block-level and bit-level operation counts for a 64-bit plaintext (`l * k = 64`) and
16-bit initial vector (`n * k = 16`), showing that neither `sebqExactBlockOps n l` nor
`sebqExactBitOps n l k` equals `70` for any valid parameter choice. -/
theorem sebqExact_64bit_discrepancy :
    sebqExactBlockOps 4 16 = 112 ∧
      sebqExactBitOps 4 16 4 = 256 ∧
      sebqExactBlockOps 2 8 = 24 ∧
      sebqExactBitOps 2 8 8 = 80 ∧
      (∀ n l k : ℕ, l * k = 64 → n * k = 16 →
        sebqExactBlockOps n l ≠ 70 ∧ sebqExactBitOps n l k ≠ 70) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [sebqExactBlockOps_def, sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · norm_num [sebqExactBitOps_def, sebqQuasigroupOps_def, sebqBitXorOps_def]
  · norm_num [sebqExactBlockOps_def, sebqQuasigroupOps_def, sebqBlockXorOps_def]
  · norm_num [sebqExactBitOps_def, sebqQuasigroupOps_def, sebqBitXorOps_def]
  · intro n l k hl hn
    rcases factor_64_16 hl hn with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (constructor <;> norm_num [sebqExactBlockOps_def, sebqExactBitOps_def,
        sebqQuasigroupOps_def, sebqBlockXorOps_def, sebqBitXorOps_def])

end ComplexityAndErratum3

/-! ### 128-Bit & 256-Bit Security Thresholds and Erratum 4 -/

section SecurityLevelThresholds

/-- Rational Dénes–Keedwell lower bound at `m ≥ 11`:
`2^128 ≤ LatinSquare.denesKeedwellLower m * 380`. -/
theorem pow128_le_denesKeedwellLower_mul_380 {m : ℕ} (hm : 11 ≤ m) :
    (2 ^ 128 : ℚ) ≤ LatinSquare.denesKeedwellLower m * 380 := by
  have h11 : (2 ^ 128 : ℚ) ≤ LatinSquare.denesKeedwellLower 11 * 380 := by
    rw [LatinSquare.denesKeedwellLower_def]
    norm_num
  have hmono : LatinSquare.denesKeedwellLower 11 ≤ LatinSquare.denesKeedwellLower m :=
    LatinSquare.denesKeedwellLower_mono hm
  linarith

/-- For every Latin square order `m ≥ 11`, the known-ciphertext work factor satisfies
`2^128 ≤ LatinSquare.squareCount (Fin m) * 380`. -/
theorem pow128_le_latinSquare_count_mul_380 {m : ℕ} (hm : 11 ≤ m) :
    2 ^ 128 ≤ LatinSquare.squareCount (Fin m) * 380 := by
  have hm_pos : 0 < m := by omega
  have hreal : (2 ^ 128 : ℝ) ≤ (LatinSquare.squareCount (Fin m) : ℝ) * 380 := by
    have hq : ((2 ^ 128 : ℚ) : ℝ) ≤ ((LatinSquare.denesKeedwellLower m * 380 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (pow128_le_denesKeedwellLower_mul_380 hm)
    have hcast : ((LatinSquare.denesKeedwellLower m : ℚ) : ℝ) =
        ((m.factorial : ℝ) ^ (2 * m)) / (m : ℝ) ^ (m ^ 2) := by
      rw [LatinSquare.denesKeedwellLower_def]
      push_cast
      rfl
    push_cast at hq
    rw [hcast] at hq
    exact hq.trans
      (mul_le_mul_of_nonneg_right (LatinSquare.denesKeedwell_lower_bound hm_pos) (by norm_num))
  exact_mod_cast hreal

/-- By the Brégman–Minc upper bound `L(m) * 2^{m^2} ≤ ((m + 1)!)^m`, every Latin square order
`m ≤ 9` satisfies `LatinSquare.squareCount (Fin m) * 380 < 2^128` and therefore cannot reach
128-bit security. -/
theorem latinSquare_count_mul_380_lt_pow128_of_le_nine {m : ℕ} (hm : m ≤ 9) :
    LatinSquare.squareCount (Fin m) * 380 < 2 ^ 128 := by
  have h1 : (LatinSquare.squareCount (Fin m) * 380) * 2 ^ (m ^ 2) ≤
      ((m + 1).factorial) ^ m * 380 := by
    calc (LatinSquare.squareCount (Fin m) * 380) * 2 ^ (m ^ 2)
        = (LatinSquare.squareCount (Fin m) * 2 ^ (m ^ 2)) * 380 := by ring
      _ ≤ ((m + 1).factorial) ^ m * 380 :=
          Nat.mul_le_mul_right 380 (LatinSquare.squareCount_mul_two_pow_le_factorial_succ_pow m)
  have h2 : ((m + 1).factorial) ^ m * 380 < 2 ^ 128 * 2 ^ (m ^ 2) := by
    interval_cases m <;> norm_num
  exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)

/-- **Erratum 4 Counterexample at `m = 11`**: `11 ≤ 11` (so `¬ (11 > 11)`), yet
`2^128 ≤ LatinSquare.squareCount (Fin 11) * 380`, refuting the strict `m > 11` requirement
claimed for 128-bit security. -/
theorem prop_securitylevel_counterexample_eleven :
    11 ≤ 11 ∧ 2 ^ 128 ≤ LatinSquare.squareCount (Fin 11) * 380 :=
  ⟨le_rfl, pow128_le_latinSquare_count_mul_380 le_rfl⟩

/-- Combined sharpness and counterexample statement for the 128-bit security threshold:
`L(m) * 380 < 2^128` for all `m ≤ 9`, `2^128 ≤ L(m) * 380` for all `m ≥ 11`, and the strict
inequality `2^128 ≤ L(m) * 380 → 11 < m` is false (refuted at `m = 11`). -/
theorem prop_securitylevel_128_sharpness_and_counterexample :
    (∀ m : ℕ, m ≤ 9 → LatinSquare.squareCount (Fin m) * 380 < 2 ^ 128) ∧
      (∀ m : ℕ, 11 ≤ m → 2 ^ 128 ≤ LatinSquare.squareCount (Fin m) * 380) ∧
      ¬ (∀ m : ℕ, 2 ^ 128 ≤ LatinSquare.squareCount (Fin m) * 380 → 11 < m) := by
  refine ⟨fun _ hm ↦ latinSquare_count_mul_380_lt_pow128_of_le_nine hm,
    fun _ hm ↦ pow128_le_latinSquare_count_mul_380 hm, fun h ↦ ?_⟩
  have h11 := h 11 (pow128_le_latinSquare_count_mul_380 le_rfl)
  omega

/-- By the Brégman–Minc upper bound `L(m) * 2^{m^2} ≤ ((m + 1)!)^m`, every Latin square order
`m ≤ 12` satisfies `LatinSquare.squareCount (Fin m) * 380 < 2^256` and therefore cannot reach
256-bit security. -/
theorem latinSquare_count_mul_380_lt_pow256_of_le_twelve {m : ℕ} (hm : m ≤ 12) :
    LatinSquare.squareCount (Fin m) * 380 < 2 ^ 256 := by
  have h1 : (LatinSquare.squareCount (Fin m) * 380) * 2 ^ (m ^ 2) ≤
      ((m + 1).factorial) ^ m * 380 := by
    calc (LatinSquare.squareCount (Fin m) * 380) * 2 ^ (m ^ 2)
        = (LatinSquare.squareCount (Fin m) * 2 ^ (m ^ 2)) * 380 := by ring
      _ ≤ ((m + 1).factorial) ^ m * 380 :=
          Nat.mul_le_mul_right 380 (LatinSquare.squareCount_mul_two_pow_le_factorial_succ_pow m)
  have h2 : ((m + 1).factorial) ^ m * 380 < 2 ^ 256 * 2 ^ (m ^ 2) := by
    interval_cases m <;> norm_num
  exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)

/-- Rational Dénes–Keedwell lower bound at `m ≥ 14`:
`2^256 ≤ LatinSquare.denesKeedwellLower m` and `2^256 ≤ LatinSquare.denesKeedwellLower m * 380`. -/
theorem pow256_le_denesKeedwellLower_mul_380 {m : ℕ} (hm : 14 ≤ m) :
    (2 ^ 256 : ℚ) ≤ LatinSquare.denesKeedwellLower m * 380 := by
  have h14 : (2 ^ 256 : ℚ) ≤ LatinSquare.denesKeedwellLower 14 * 380 := by
    rw [LatinSquare.denesKeedwellLower_def]
    norm_num
  have hmono : LatinSquare.denesKeedwellLower 14 ≤ LatinSquare.denesKeedwellLower m :=
    LatinSquare.denesKeedwellLower_mono hm
  linarith

private lemma pow256_le_denesKeedwellLower {m : ℕ} (hm : 14 ≤ m) :
    (2 ^ 256 : ℚ) ≤ LatinSquare.denesKeedwellLower m := by
  have h14 : (2 ^ 256 : ℚ) ≤ LatinSquare.denesKeedwellLower 14 := by
    rw [LatinSquare.denesKeedwellLower_def]
    norm_num
  exact h14.trans (LatinSquare.denesKeedwellLower_mono hm)

/-- For every Latin square order `m > 13` (i.e. `14 ≤ m`), both
`2^256 ≤ LatinSquare.squareCount (Fin m)` and `2^256 ≤ LatinSquare.squareCount (Fin m) * 380` hold,
confirming the 256-bit security sufficiency of `m > 13`. -/
theorem pow256_le_latinSquare_count_mul_380 {m : ℕ} (hm : 13 < m) :
    2 ^ 256 ≤ LatinSquare.squareCount (Fin m) ∧
      2 ^ 256 ≤ LatinSquare.squareCount (Fin m) * 380 := by
  have hm14 : 14 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hcnt : 2 ^ 256 ≤ LatinSquare.squareCount (Fin m) := by
    have hreal : (2 ^ 256 : ℝ) ≤ (LatinSquare.squareCount (Fin m) : ℝ) := by
      have hq : ((2 ^ 256 : ℚ) : ℝ) ≤ ((LatinSquare.denesKeedwellLower m : ℚ) : ℝ) :=
        Rat.cast_le.mpr (pow256_le_denesKeedwellLower hm14)
      have hcast : ((LatinSquare.denesKeedwellLower m : ℚ) : ℝ) =
          ((m.factorial : ℝ) ^ (2 * m)) / (m : ℝ) ^ (m ^ 2) := by
        rw [LatinSquare.denesKeedwellLower_def]
        push_cast
        rfl
      push_cast at hq
      rw [hcast] at hq
      exact hq.trans (LatinSquare.denesKeedwell_lower_bound hm_pos)
    exact_mod_cast hreal
  refine ⟨hcnt, ?_⟩
  calc 2 ^ 256 = 2 ^ 256 * 1 := (mul_one _).symm
    _ ≤ LatinSquare.squareCount (Fin m) * 380 := Nat.mul_le_mul hcnt (by decide)

/-- For every Latin square order `m > 13`,
`2^256 ≤ LatinSquare.squareCount (Fin m) * paperEncOps 8 64 4` also holds for the 256-bit
ciphertext operation count `paperEncOps 8 64 4 = 764`. -/
theorem pow256_le_latinSquare_count_mul_256bit_ops {m : ℕ} (hm : 13 < m) :
    2 ^ 256 ≤ LatinSquare.squareCount (Fin m) * paperEncOps 8 64 4 := by
  rw [paperEncOps_256bit_params]
  have hcnt := (pow256_le_latinSquare_count_mul_380 hm).1
  calc 2 ^ 256 = 2 ^ 256 * 1 := (mul_one _).symm
    _ ≤ LatinSquare.squareCount (Fin m) * 764 := Nat.mul_le_mul hcnt (by decide)

/-- Combined 256-bit security threshold summary: `L(m) * 380 < 2^256` for all `m ≤ 12`, while
both `2^256 ≤ L(m) * 380` and `2^256 ≤ L(m) * paperEncOps 8 64 4` hold for all `m > 13`. -/
theorem prop_256security_sharpness :
    (∀ m : ℕ, m ≤ 12 → LatinSquare.squareCount (Fin m) * 380 < 2 ^ 256) ∧
      (∀ m : ℕ, 13 < m →
        2 ^ 256 ≤ LatinSquare.squareCount (Fin m) * 380 ∧
          2 ^ 256 ≤ LatinSquare.squareCount (Fin m) * paperEncOps 8 64 4) :=
  ⟨fun _ hm ↦ latinSquare_count_mul_380_lt_pow256_of_le_twelve hm,
    fun _ hm ↦ ⟨(pow256_le_latinSquare_count_mul_380 hm).2,
      pow256_le_latinSquare_count_mul_256bit_ops hm⟩⟩

end SecurityLevelThresholds

end

end Papers.arxiv_2408_04490
