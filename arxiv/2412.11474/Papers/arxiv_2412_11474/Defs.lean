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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Homomorphic Integrity Model (HIM)

This module formalizes the algebraic equations of the Homomorphic Integrity Model (HIM)
proposed in Section 3 of B. Shuriya, S. Vimal Kumar, and K. Bagyalakshmi,
*Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing in Health care
Domain* (`arXiv:2412.11474`, `main.tex`).

## Main definitions

* `Papers.arxiv_2412_11474.HIMPublicKey` and `Papers.arxiv_2412_11474.HIMKey`: key
  generation parameters from Equation (1) (`main.tex:154-156`) and Step 2 (`main.tex:189-214`).
* `Papers.arxiv_2412_11474.HIMNoiseTable`: summation coefficients and noise sum for
  Equation (2) (`main.tex:159-162`).
* `Papers.arxiv_2412_11474.encryptScalar` and `Papers.arxiv_2412_11474.encryptMatrix`:
  scalar and entrywise matrix encryption from Equation (2) (`main.tex:159-162`, `219-234`).
* `Papers.arxiv_2412_11474.evalAddMod` and `Papers.arxiv_2412_11474.evalAddModMatrix`:
  modular homomorphic evaluation from Equation (3) (`main.tex:164-168`).
* `Papers.arxiv_2412_11474.ratModTwo`, `Papers.arxiv_2412_11474.bootstrapScalar`, and
  `Papers.arxiv_2412_11474.bootstrapMatrix`: rational-shift modulo-2 bootstrapping from
  Equation (4) (`main.tex:170-173`, `288-346`).
* `Papers.arxiv_2412_11474.roundingTerm`, `Papers.arxiv_2412_11474.decryptEq5`,
  `Papers.arxiv_2412_11474.decryptStep5`, and `Papers.arxiv_2412_11474.decryptUnreduced`:
  literal modulo-2 decryption from Equation (5) (`main.tex:175-178`) and Step 5
  (`main.tex:272-273`), alongside the unreduced subtraction used in Step 5's arithmetic
  (`main.tex:276-282`).

## Main results

* `Papers.arxiv_2412_11474.encryptScalar_mod_two`: Equation (2) encryption always preserves
  plaintext parity modulo 2 regardless of secret key or noise table.
* `Papers.arxiv_2412_11474.ratModTwo_add_two_mul_int` and
  `Papers.arxiv_2412_11474.ratModTwo_eq_of_int_mod_two_eq`: rational modulo-2 reduction is
  2-periodic and depends on an integer ciphertext only through its parity modulo 2.
-/

public section

namespace Papers.arxiv_2412_11474

/-- Structural public key `pb_k = (a₀, rs₁, δ)` from Equation (1) (`main.tex:154-156`) and Step 2
(`main.tex:203-212`). The structural map `δ(i, y) = (i, y)` is determined by `beta` and `yParam`. -/
@[ext]
structure HIMPublicKey where
  /-- Public modulus `a₀ = q₀ * r` (`main.tex:155, 203`). -/
  a₀ : ℕ
  /-- Random seed `rs₁` (`main.tex:155, 205`). -/
  rs₁ : ℕ
  /-- Matrix / index dimension `β` (`main.tex:155, 207`). -/
  beta : ℕ
  /-- Rational structural parameter `y ∈ (1, 2)` (`main.tex:155, 208`). -/
  yParam : ℚ
  deriving DecidableEq

/-- Structural map `δ(i, y) = (i, y)` associated to a public key (`main.tex:209`). -/
def HIMPublicKey.deltaFn (pk : HIMPublicKey) (i : ℕ) : ℕ × ℚ :=
  (i, pk.yParam)

/-- Full key-generation parameters for HIM from Section 3.A (`main.tex:152-157`) and Step 2
(`main.tex:189-214`). The private key is `r` (`main.tex:214`). -/
@[ext]
structure HIMKey where
  /-- Security parameter `δ` (`main.tex:194-195`). -/
  delta : ℕ
  /-- Parameter `γ` bounding `q₀ ≤ 2^γ / r` (`main.tex:196-200`). -/
  gamma : ℕ
  /-- Matrix / summation index bound `β` (`main.tex:155, 207`). -/
  beta : ℕ
  /-- Private random prime key `r` (`main.tex:191-192, 214`). -/
  r : ℕ
  /-- Multiplier `q₀` used to form `a₀ = q₀ * r` (`main.tex:199-203`). -/
  q₀ : ℕ
  /-- Random seed `rs₁` (`main.tex:205`). -/
  rs₁ : ℕ
  /-- Structural parameter `y ∈ (1, 2)` (`main.tex:208`). -/
  yParam : ℚ
  deriving DecidableEq

/-- Public modulus `a₀ = q₀ * r` (`main.tex:203`). -/
def HIMKey.a₀ (k : HIMKey) : ℕ :=
  k.q₀ * k.r

/-- Derived public key `pb_k = (a₀, rs₁, δ)` (`main.tex:211-212`). -/
def HIMKey.publicKey (k : HIMKey) : HIMPublicKey where
  a₀ := k.a₀
  rs₁ := k.rs₁
  beta := k.beta
  yParam := k.yParam

/-- Private key `pr_k = r` (`main.tex:214`). -/
def HIMKey.privateKey (k : HIMKey) : ℕ :=
  k.r

/-- Standing validity hypotheses for HIM key generation from Step 2 (`main.tex:191-209`):
`r` is prime, `0 < q₀` with `q₀ * r ≤ 2^γ` (equivalently `q₀ ≤ 2^γ / r`), `0 < β`,
and `1 < y < 2`. We omit the inconsistent literal interval `[2^(δ-1), 2^(δ-1)]` from
`main.tex:191` so that the paper's own worked key (`r = 19, δ = 4`) is valid; see
`step2_literal_range_no_prime` in `WorkedExample.lean`. -/
structure HIMKey.Valid (k : HIMKey) : Prop where
  /-- The private key `r` is prime (`main.tex:191-192`). -/
  r_prime : k.r.Prime
  /-- The multiplier `q₀` is positive so that `a₀ = q₀ * r > 0` (`main.tex:199-203`). -/
  q₀_pos : 0 < k.q₀
  /-- `q₀ ≤ 2^γ / r`, expressed without division as `q₀ * r ≤ 2^γ` (`main.tex:199-200`). -/
  q₀_mul_r_le : k.q₀ * k.r ≤ 2 ^ k.gamma
  /-- The matrix / index dimension `β` is positive (`main.tex:207`). -/
  beta_pos : 0 < k.beta
  /-- `1 < y` (`main.tex:155, 208`). -/
  one_lt_yParam : 1 < k.yParam
  /-- `y < 2` (`main.tex:155, 208`). -/
  yParam_lt_two : k.yParam < 2

/-- Formula for the public modulus `a₀ = q₀ * r`. -/
@[simp]
theorem HIMKey.a₀_eq (k : HIMKey) : k.a₀ = k.q₀ * k.r := by
  rfl

/-- Public modulus field of the derived public key. -/
@[simp]
theorem HIMKey.publicKey_a₀ (k : HIMKey) : k.publicKey.a₀ = k.q₀ * k.r := by
  rfl

/-- The private key equals `r`. -/
@[simp]
theorem HIMKey.privateKey_eq (k : HIMKey) : k.privateKey = k.r := by
  rfl

/-- A valid HIM key has positive public modulus `a₀ > 0`. -/
theorem HIMKey.Valid.a₀_pos {k : HIMKey} (hk : k.Valid) : 0 < k.a₀ :=
  Nat.mul_pos hk.q₀_pos hk.r_prime.pos

/-- A valid HIM key has positive private key `r > 0`. -/
theorem HIMKey.Valid.r_pos {k : HIMKey} (hk : k.Valid) : 0 < k.r :=
  hk.r_prime.pos

/-- Integer noise coefficients for the triple sum in Equation (2) (`main.tex:160`):
`∑_{1 ≤ i, j, k ≤ β} y_{(i,j,k)} * a_{(i,0)} * a_{(j,1)} * a_{(k,2)}`.
Indices `1, ..., β` are represented canonically by `Fin β`. -/
@[ext]
structure HIMNoiseTable (β : ℕ) where
  /-- Noise-less elements `y_{(i,j,k)}` (`main.tex:160, 162`). -/
  y : Fin β → Fin β → Fin β → ℤ
  /-- First coefficient vector `a_{(i,0)}` (`main.tex:160`). -/
  a₀ : Fin β → ℤ
  /-- Second coefficient vector `a_{(j,1)}` (`main.tex:160`). -/
  a₁ : Fin β → ℤ
  /-- Third coefficient vector `a_{(k,2)}` (`main.tex:160`). -/
  a₂ : Fin β → ℤ

/-- All-zero noise table, corresponding to Step 3 (`main.tex:222`: "assume the sum term is 0"). -/
def HIMNoiseTable.zero (β : ℕ) : HIMNoiseTable β where
  y _ _ _ := 0
  a₀ _ := 0
  a₁ _ := 0
  a₂ _ := 0

/-- Constant-entry noise table with `y i j k = c` and `a₀ = a₁ = a₂ = 1`, yielding a concrete
non-degenerate noise sum `c * β ^ 3`. -/
def HIMNoiseTable.const (β : ℕ) (c : ℤ) : HIMNoiseTable β where
  y _ _ _ := c
  a₀ _ := 1
  a₁ _ := 1
  a₂ _ := 1

/-- Triple summation term `∑ i j k, y i j k * a₀ i * a₁ j * a₂ k` in Equation (2)
(`main.tex:160`). -/
def HIMNoiseTable.noiseSum {β : ℕ} (nc : HIMNoiseTable β) : ℤ :=
  ∑ i : Fin β, ∑ j : Fin β, ∑ k : Fin β, nc.y i j k * nc.a₀ i * nc.a₁ j * nc.a₂ k

/-- Noise sum of the all-zero noise table is `0`. -/
@[simp]
theorem HIMNoiseTable.noiseSum_zero (β : ℕ) : (HIMNoiseTable.zero β).noiseSum = 0 := by
  simp [HIMNoiseTable.noiseSum, HIMNoiseTable.zero]

/-- Noise sum of the constant noise table `HIMNoiseTable.const β c` is `β ^ 3 * c`. -/
@[simp]
theorem HIMNoiseTable.noiseSum_const (β : ℕ) (c : ℤ) :
    (HIMNoiseTable.const β c).noiseSum = (β : ℤ) ^ 3 * c := by
  simp only [HIMNoiseTable.noiseSum, HIMNoiseTable.const, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Scalar encryption from Equation (2) (`main.tex:160, 220`):
`CT = d + 2 * r + 2 * ∑_{i,j,k} y_{(i,j,k)} * a_{(i,0)} * a_{(j,1)} * a_{(k,2)}`. -/
def encryptScalar {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (d : ℤ) : ℤ :=
  d + 2 * (r : ℤ) + 2 * nc.noiseSum

/-- Semantic formula for `encryptScalar` matching Equation (2) (`main.tex:160`). -/
theorem encryptScalar_eq {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (d : ℤ) :
    encryptScalar r nc d = d + 2 * (r : ℤ) + 2 * nc.noiseSum := by
  rfl

/-- Entrywise matrix encryption from Step 3 (`main.tex:215-234`). -/
def encryptMatrix {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  M.map (encryptScalar r nc)

/-- Entrywise characterization of `encryptMatrix`. -/
@[simp]
theorem encryptMatrix_apply {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (M : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    encryptMatrix r nc M i j = encryptScalar r nc (M i j) := by
  rfl

/-- Scalar encryption under the zero noise table reduces to `d + 2 * r` (`main.tex:222-230`). -/
theorem encryptScalar_zero_noise (r β : ℕ) (d : ℤ) :
    encryptScalar r (HIMNoiseTable.zero β) d = d + 2 * (r : ℤ) := by
  simp [encryptScalar]

/-- Raw sum of two Equation (2) ciphertexts accumulates twice the `2 * r` key shift. -/
theorem encryptScalar_add_eq {β : ℕ} (r : ℕ) (nc₁ nc₂ : HIMNoiseTable β) (d₁ d₂ : ℤ) :
    encryptScalar r nc₁ d₁ + encryptScalar r nc₂ d₂ =
      (d₁ + d₂) + 4 * (r : ℤ) + 2 * (nc₁.noiseSum + nc₂.noiseSum) := by
  unfold encryptScalar
  ring

/-- Scalar multiplication of an Equation (2) ciphertext scales the `2 * r` shift by `c`. -/
theorem encryptScalar_mul_eq {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (c d : ℤ) :
    c * encryptScalar r nc d =
      c * d + 2 * c * (r : ℤ) + 2 * c * nc.noiseSum := by
  unfold encryptScalar
  ring

/-- Equation (2) encryption preserves plaintext parity modulo 2 for every private key `r` and
every integer noise table `nc`, exposing `d % 2` in the ciphertext without the private key. -/
theorem encryptScalar_mod_two {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (d : ℤ) :
    encryptScalar r nc d % 2 = d % 2 := by
  unfold encryptScalar
  have h : d + 2 * (r : ℤ) + 2 * nc.noiseSum = d + 2 * ((r : ℤ) + nc.noiseSum) := by ring
  rw [h, Int.add_mul_emod_self_left]

/-- Entrywise matrix encryption preserves the parity modulo 2 of every matrix entry. -/
theorem encryptMatrix_mod_two {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (M : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    encryptMatrix r nc M i j % 2 = M i j % 2 :=
  encryptScalar_mod_two r nc (M i j)

/-- For fixed `r` and `nc`, Equation (2) encryption is injective on `ℤ`. -/
theorem encryptScalar_injective {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) :
    Function.Injective (encryptScalar r nc) := by
  intro d₁ d₂ h
  unfold encryptScalar at h
  linarith

/-- For fixed `r` and `nc`, entrywise matrix encryption is injective. -/
theorem encryptMatrix_injective {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) :
    Function.Injective (encryptMatrix (m := m) (n := n) r nc) := by
  intro M₁ M₂ h
  ext i j
  exact encryptScalar_injective r nc (congrFun (congrFun h i) j)

/-- Homomorphic addition modulo `a₀` from Equation (3) (`main.tex:165`):
`CT_result = (CT₁ + CT₂) mod a₀`. -/
def evalAddMod (a₀ : ℕ) (ct₁ ct₂ : ℤ) : ℤ :=
  (ct₁ + ct₂) % (a₀ : ℤ)

/-- Semantic formula for `evalAddMod` matching Equation (3) (`main.tex:165`). -/
theorem evalAddMod_eq (a₀ : ℕ) (ct₁ ct₂ : ℤ) :
    evalAddMod a₀ ct₁ ct₂ = (ct₁ + ct₂) % (a₀ : ℤ) := by
  rfl

/-- For positive modulus `a₀`, `evalAddMod` produces a value in `[0, a₀)`. -/
theorem evalAddMod_nonneg {a₀ : ℕ} (ha₀ : 0 < a₀) (ct₁ ct₂ : ℤ) :
    0 ≤ evalAddMod a₀ ct₁ ct₂ :=
  Int.emod_nonneg (ct₁ + ct₂) (Nat.cast_ne_zero.mpr ha₀.ne')

/-- For positive modulus `a₀`, `evalAddMod` produces a value strictly below `a₀`. -/
theorem evalAddMod_lt {a₀ : ℕ} (ha₀ : 0 < a₀) (ct₁ ct₂ : ℤ) :
    evalAddMod a₀ ct₁ ct₂ < (a₀ : ℤ) :=
  Int.emod_lt_of_pos (ct₁ + ct₂) (Nat.cast_pos.mpr ha₀)

/-- Entrywise Equation (3) modular matrix addition. -/
def evalAddModMatrix {m n : ℕ} (a₀ : ℕ) (CT₁ CT₂ : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ evalAddMod a₀ (CT₁ i j) (CT₂ i j)

/-- Entrywise characterization of `evalAddModMatrix`. -/
@[simp]
theorem evalAddModMatrix_apply {m n : ℕ} (a₀ : ℕ) (CT₁ CT₂ : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin m) (j : Fin n) :
    evalAddModMatrix a₀ CT₁ CT₂ i j = evalAddMod a₀ (CT₁ i j) (CT₂ i j) := by
  rfl

/-- Canonical rational remainder modulo 2 in `[0, 2)`: `ratModTwo x = x - 2 * ⌊x / 2⌋`.
Matches the rational `mod 2` calculations in Bootstrapping Step 3 (`main.tex:320-337`),
e.g. `ratModTwo (424 / 10) = 4 / 10` and `ratModTwo (474 / 10) = 14 / 10`. -/
def ratModTwo (x : ℚ) : ℚ :=
  x - 2 * (⌊x / 2⌋ : ℚ)

/-- Semantic characterization of `ratModTwo` via `Int.floor`. -/
theorem ratModTwo_eq_sub_floor (x : ℚ) : ratModTwo x = x - 2 * (⌊x / 2⌋ : ℚ) := by
  rfl

/-- If `x = y + 2 * k` with `0 ≤ y < 2` and `k : ℤ`, then `ratModTwo x = y`. -/
theorem ratModTwo_eq_of_bounds {x y : ℚ} {k : ℤ} (hxy : x = y + 2 * (k : ℚ))
    (hy0 : 0 ≤ y) (hy2 : y < 2) : ratModTwo x = y := by
  have hfl : ⌊y / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  have hdiv : x / 2 = y / 2 + (k : ℚ) := by rw [hxy]; ring
  unfold ratModTwo
  rw [hdiv, Int.floor_add_intCast, hfl, zero_add, hxy]
  ring

/-- `ratModTwo` is always nonnegative. -/
theorem ratModTwo_nonneg (x : ℚ) : 0 ≤ ratModTwo x := by
  unfold ratModTwo
  have h : (⌊x / 2⌋ : ℚ) ≤ x / 2 := Int.floor_le (x / 2)
  linarith

/-- `ratModTwo` is always strictly less than `2`. -/
theorem ratModTwo_lt_two (x : ℚ) : ratModTwo x < 2 := by
  unfold ratModTwo
  have h : x / 2 < (⌊x / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one (x / 2)
  linarith

/-- Adding any even integer `2 * k` leaves `ratModTwo` invariant. -/
theorem ratModTwo_add_two_mul_int (x : ℚ) (k : ℤ) :
    ratModTwo (x + 2 * (k : ℚ)) = ratModTwo x := by
  unfold ratModTwo
  have hdiv : (x + 2 * (k : ℚ)) / 2 = x / 2 + (k : ℚ) := by ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

/-- Subtracting any even integer `2 * k` leaves `ratModTwo` invariant. -/
theorem ratModTwo_sub_two_mul_int (x : ℚ) (k : ℤ) :
    ratModTwo (x - 2 * (k : ℚ)) = ratModTwo x := by
  have h : x - 2 * (k : ℚ) = x + 2 * ((-k : ℤ) : ℚ) := by push_cast; ring
  rw [h, ratModTwo_add_two_mul_int]

/-- Two integers with equal parity modulo 2 produce the same rational modulo-2 remainder after
subtracting any rational shift `V`. -/
theorem ratModTwo_eq_of_int_mod_two_eq {a b : ℤ} (h : a % 2 = b % 2) (V : ℚ) :
    ratModTwo ((a : ℚ) - V) = ratModTwo ((b : ℚ) - V) := by
  have hdiv : (2 : ℤ) ∣ a - b := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hcast : (a : ℚ) - V = ((b : ℚ) - V) + 2 * (k : ℚ) := by
    have ha : a = b + 2 * k := by omega
    rw [ha]
    push_cast
    ring
  rw [hcast, ratModTwo_add_two_mul_int]

/-- On integer inputs, `ratModTwo` agrees with integer remainder modulo 2. -/
theorem ratModTwo_int (n : ℤ) : ratModTwo (n : ℚ) = ((n % 2 : ℤ) : ℚ) := by
  have hdecomp : n = n % 2 + 2 * (n / 2) := by omega
  have hcast : (n : ℚ) = ((n % 2 : ℤ) : ℚ) + 2 * ((n / 2 : ℤ) : ℚ) := by
    conv_lhs => rw [hdecomp]
    push_cast
    ring
  rw [hcast, ratModTwo_add_two_mul_int]
  unfold ratModTwo
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Equation (4) bootstrapping on a rational ciphertext (`main.tex:171, 311`):
`Output = (CT - ∑_{t=0}^S v_t) mod 2`. -/
def bootstrapRat {S : ℕ} (v : Fin (S + 1) → ℚ) (ct : ℚ) : ℚ :=
  ratModTwo (ct - ∑ t : Fin (S + 1), v t)

/-- Equation (4) bootstrapping applied to an integer ciphertext (`main.tex:171, 311`). -/
def bootstrapScalar {S : ℕ} (v : Fin (S + 1) → ℚ) (ct : ℤ) : ℚ :=
  bootstrapRat v (ct : ℚ)

/-- Semantic formula for `bootstrapScalar` matching Equation (4) (`main.tex:171, 311`). -/
theorem bootstrapScalar_eq {S : ℕ} (v : Fin (S + 1) → ℚ) (ct : ℤ) :
    bootstrapScalar v ct = ratModTwo ((ct : ℚ) - ∑ t : Fin (S + 1), v t) := by
  rfl

/-- Equation (4) bootstrapping always outputs a nonnegative rational. -/
theorem bootstrapScalar_nonneg {S : ℕ} (v : Fin (S + 1) → ℚ) (ct : ℤ) :
    0 ≤ bootstrapScalar v ct :=
  ratModTwo_nonneg _

/-- Equation (4) bootstrapping always outputs a rational strictly less than `2`. -/
theorem bootstrapScalar_lt_two {S : ℕ} (v : Fin (S + 1) → ℚ) (ct : ℤ) :
    bootstrapScalar v ct < 2 :=
  ratModTwo_lt_two _

/-- Entrywise Equation (4) bootstrapping applied to an integer ciphertext matrix
(`main.tex:318-346`). -/
def bootstrapMatrix {m n S : ℕ} (v : Fin (S + 1) → ℚ)
    (CT : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=
  CT.map (bootstrapScalar v)

/-- Entrywise characterization of `bootstrapMatrix`. -/
@[simp]
theorem bootstrapMatrix_apply {m n S : ℕ} (v : Fin (S + 1) → ℚ)
    (CT : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    bootstrapMatrix v CT i j = bootstrapScalar v (CT i j) := by
  rfl

/-- Rounding summation term `∑_{i,j,k} m_i^{(0)} * m_j^{(1)} * m_k^{(2)} * x_{(i,j,k)}` from
Equation (5) (`main.tex:176`) and Bootstrapping Step 1 (`main.tex:297`). -/
def roundingTerm {β : ℕ} (m₀ m₁ m₂ : Fin β → ℤ) (x : Fin β → Fin β → Fin β → ℤ) : ℤ :=
  ∑ i : Fin β, ∑ j : Fin β, ∑ k : Fin β, m₀ i * m₁ j * m₂ k * x i j k

/-- Literal decryption formula from Equation (5) (`main.tex:176`):
`d = (CT - roundSum) mod 2`. -/
def decryptEq5 (ct roundSum : ℤ) : ℤ :=
  (ct - roundSum) % 2

/-- Semantic formula for Equation (5) decryption (`main.tex:176`). -/
theorem decryptEq5_eq (ct roundSum : ℤ) :
    decryptEq5 ct roundSum = (ct - roundSum) % 2 := by
  rfl

/-- Literal Equation (5) decryption always outputs `0` or `1`. -/
theorem decryptEq5_mem_zero_one (ct roundSum : ℤ) :
    decryptEq5 ct roundSum = 0 ∨ decryptEq5 ct roundSum = 1 := by
  unfold decryptEq5
  omega

/-- Literal decryption formula from Step 5 (`main.tex:273`): `d = (CT - 2 * r) mod 2`. -/
def decryptStep5 (r : ℕ) (ct : ℤ) : ℤ :=
  (ct - 2 * (r : ℤ)) % 2

/-- Semantic formula for Step 5 decryption (`main.tex:273`). -/
theorem decryptStep5_eq (r : ℕ) (ct : ℤ) :
    decryptStep5 r ct = (ct - 2 * (r : ℤ)) % 2 := by
  rfl

/-- Literal Step 5 decryption always outputs `0` or `1`. -/
theorem decryptStep5_mem_zero_one (r : ℕ) (ct : ℤ) :
    decryptStep5 r ct = 0 ∨ decryptStep5 r ct = 1 := by
  unfold decryptStep5
  omega

/-- Unreduced decryption `CT - 2 * r - 2 * noiseSum` matching the actual arithmetic performed in
Step 5 (`main.tex:276-282`) when the `mod 2` in `main.tex:273` is omitted. -/
def decryptUnreduced {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (ct : ℤ) : ℤ :=
  ct - 2 * (r : ℤ) - 2 * nc.noiseSum

/-- Semantic formula for unreduced decryption. -/
theorem decryptUnreduced_eq {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (ct : ℤ) :
    decryptUnreduced r nc ct = ct - 2 * (r : ℤ) - 2 * nc.noiseSum := by
  rfl

/-- Unreduced entrywise matrix decryption. -/
def decryptMatrixUnreduced {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (CT : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  CT.map (decryptUnreduced r nc)

/-- Entrywise characterization of `decryptMatrixUnreduced`. -/
@[simp]
theorem decryptMatrixUnreduced_apply {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (CT : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    decryptMatrixUnreduced r nc CT i j = decryptUnreduced r nc (CT i j) := by
  rfl

/-- Unreduced decryption is a left inverse to Equation (2) scalar encryption. -/
@[simp]
theorem decryptUnreduced_encryptScalar {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) (d : ℤ) :
    decryptUnreduced r nc (encryptScalar r nc d) = d := by
  unfold decryptUnreduced encryptScalar
  ring

/-- Unreduced matrix decryption is a left inverse to Equation (2) matrix encryption. -/
@[simp]
theorem decryptMatrixUnreduced_encryptMatrix {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (M : Matrix (Fin m) (Fin n) ℤ) :
    decryptMatrixUnreduced r nc (encryptMatrix r nc M) = M := by
  ext i j
  simp [decryptMatrixUnreduced]

/-- Worked key parameters from Section 3 Step 2 (`main.tex:192-214`):
`δ = 4`, `γ = 10`, `β = 2`, `r = 19`, `q₀ = 1`, `rs₁ = 42`, `y = 3/2`. -/
def workedKey : HIMKey where
  delta := 4
  gamma := 10
  beta := 2
  r := 19
  q₀ := 1
  rs₁ := 42
  yParam := 3 / 2

/-- Security parameter `δ = 4` of `workedKey`. -/
@[simp] theorem workedKey_delta : workedKey.delta = 4 := by rfl

/-- Bound parameter `γ = 10` of `workedKey`. -/
@[simp] theorem workedKey_gamma : workedKey.gamma = 10 := by rfl

/-- Matrix dimension `β = 2` of `workedKey`. -/
@[simp] theorem workedKey_beta : workedKey.beta = 2 := by rfl

/-- Private prime `r = 19` of `workedKey`. -/
@[simp] theorem workedKey_r : workedKey.r = 19 := by rfl

/-- Multiplier `q₀ = 1` of `workedKey`. -/
@[simp] theorem workedKey_q₀ : workedKey.q₀ = 1 := by rfl

/-- Random seed `rs₁ = 42` of `workedKey`. -/
@[simp] theorem workedKey_rs₁ : workedKey.rs₁ = 42 := by rfl

/-- Structural parameter `y = 3/2` of `workedKey`. -/
@[simp] theorem workedKey_yParam : workedKey.yParam = 3 / 2 := by rfl

/-- Worked `2 × 2` plaintext matrix from Step 1 (`main.tex:185-188`). -/
def workedPlaintext : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 10
    | 1, 0 => 15
    | _, _ => 20

/-- `(0, 0)` entry of `workedPlaintext`. -/
@[simp] theorem workedPlaintext_00 : workedPlaintext 0 0 = 5 := by rfl

/-- `(0, 1)` entry of `workedPlaintext`. -/
@[simp] theorem workedPlaintext_01 : workedPlaintext 0 1 = 10 := by rfl

/-- `(1, 0)` entry of `workedPlaintext`. -/
@[simp] theorem workedPlaintext_10 : workedPlaintext 1 0 = 15 := by rfl

/-- `(1, 1)` entry of `workedPlaintext`. -/
@[simp] theorem workedPlaintext_11 : workedPlaintext 1 1 = 20 := by rfl

/-- Worked encrypted matrix from Step 3 (`main.tex:231-234`). -/
def workedCiphertext : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 43
    | 0, 1 => 48
    | 1, 0 => 53
    | _, _ => 58

/-- `(0, 0)` entry of `workedCiphertext`. -/
@[simp] theorem workedCiphertext_00 : workedCiphertext 0 0 = 43 := by rfl

/-- `(0, 1)` entry of `workedCiphertext`. -/
@[simp] theorem workedCiphertext_01 : workedCiphertext 0 1 = 48 := by rfl

/-- `(1, 0)` entry of `workedCiphertext`. -/
@[simp] theorem workedCiphertext_10 : workedCiphertext 1 0 = 53 := by rfl

/-- `(1, 1)` entry of `workedCiphertext`. -/
@[simp] theorem workedCiphertext_11 : workedCiphertext 1 1 = 58 := by rfl

/-- Second ciphertext matrix `CT'` used in Step 4 addition (`main.tex:238-241`). -/
def workedExtraCiphertext : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | _, _ => 4

/-- `(0, 0)` entry of `workedExtraCiphertext`. -/
@[simp] theorem workedExtraCiphertext_00 : workedExtraCiphertext 0 0 = 1 := by rfl

/-- `(0, 1)` entry of `workedExtraCiphertext`. -/
@[simp] theorem workedExtraCiphertext_01 : workedExtraCiphertext 0 1 = 2 := by rfl

/-- `(1, 0)` entry of `workedExtraCiphertext`. -/
@[simp] theorem workedExtraCiphertext_10 : workedExtraCiphertext 1 0 = 3 := by rfl

/-- `(1, 1)` entry of `workedExtraCiphertext`. -/
@[simp] theorem workedExtraCiphertext_11 : workedExtraCiphertext 1 1 = 4 := by rfl

/-- Worked rational bootstrapping weights `v₀ = 0.1, v₁ = 0.2, v₂ = 0.3` from Bootstrapping Step 2
(`main.tex:301-302`). -/
def workedBootWeights : Fin 3 → ℚ
  | ⟨0, _⟩ => 1 / 10
  | ⟨1, _⟩ => 2 / 10
  | ⟨2, _⟩ => 3 / 10

/-- `v₀ = 1/10` of `workedBootWeights`. -/
@[simp] theorem workedBootWeights_0 : workedBootWeights 0 = 1 / 10 := by rfl

/-- `v₁ = 2/10` of `workedBootWeights`. -/
@[simp] theorem workedBootWeights_1 : workedBootWeights 1 = 2 / 10 := by rfl

/-- `v₂ = 3/10` of `workedBootWeights`. -/
@[simp] theorem workedBootWeights_2 : workedBootWeights 2 = 3 / 10 := by rfl

/-- Resulting bootstrapped ciphertext matrix `[[0.4, 1.4], [0.4, 1.4]]` from Bootstrapping Step 4
(`main.tex:342-345`). -/
def workedBootstrapped : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun _ j ↦
    match j.val with
    | 0 => 2 / 5
    | _ => 7 / 5

/-- `(0, 0)` entry of `workedBootstrapped`. -/
@[simp] theorem workedBootstrapped_00 : workedBootstrapped 0 0 = 2 / 5 := by rfl

/-- `(0, 1)` entry of `workedBootstrapped`. -/
@[simp] theorem workedBootstrapped_01 : workedBootstrapped 0 1 = 7 / 5 := by rfl

/-- `(1, 0)` entry of `workedBootstrapped`. -/
@[simp] theorem workedBootstrapped_10 : workedBootstrapped 1 0 = 2 / 5 := by rfl

/-- `(1, 1)` entry of `workedBootstrapped`. -/
@[simp] theorem workedBootstrapped_11 : workedBootstrapped 1 1 = 7 / 5 := by rfl

/-- Elementary tracked ciphertext operations from Step 4 (`main.tex:235-268`) and Theorem 1's proof
skeleton (`main.tex:375-392`): matrix addition `+ CT'` and nonzero rational scalar scaling `c • CT`.
-/
inductive TrackedAffineOp (m n : ℕ) where
  /-- Add a tracked ciphertext matrix `CT'` (`main.tex:244, 378`). -/
  | add (CT' : Matrix (Fin m) (Fin n) ℚ)
  /-- Multiply by a nonzero scalar `c` (`main.tex:256-268`). -/
  | smul (c : ℚ) (hc : c ≠ 0)

/-- Apply a single tracked affine operation to a rational ciphertext matrix. -/
def TrackedAffineOp.apply {m n : ℕ} :
    TrackedAffineOp m n → Matrix (Fin m) (Fin n) ℚ → Matrix (Fin m) (Fin n) ℚ
  | .add CT', X => X + CT'
  | .smul c _, X => c • X

/-- Exact inverse of a single tracked affine operation. -/
def TrackedAffineOp.undo {m n : ℕ} :
    TrackedAffineOp m n → Matrix (Fin m) (Fin n) ℚ → Matrix (Fin m) (Fin n) ℚ
  | .add CT', X => X - CT'
  | .smul c _, X => c⁻¹ • X

/-- `TrackedAffineOp.undo` is a left inverse to `TrackedAffineOp.apply`. -/
@[simp]
theorem TrackedAffineOp.undo_apply {m n : ℕ} (op : TrackedAffineOp m n)
    (X : Matrix (Fin m) (Fin n) ℚ) :
    op.undo (op.apply X) = X := by
  cases op with
  | add CT' =>
    simp [TrackedAffineOp.apply, TrackedAffineOp.undo]
  | smul c hc =>
    simp [TrackedAffineOp.apply, TrackedAffineOp.undo, smul_smul, inv_mul_cancel₀ hc]

/-- Apply a sequence of tracked affine operations in order. -/
def applyTrackedOps {m n : ℕ} (ops : List (TrackedAffineOp m n))
    (X : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  ops.foldl (fun acc op ↦ op.apply acc) X

/-- Reverse a sequence of tracked affine operations in last-in, first-out order. -/
def reverseTrackedOps {m n : ℕ} (ops : List (TrackedAffineOp m n))
    (Y : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ :=
  ops.foldr (fun op acc ↦ op.undo acc) Y

/-- Reversing a tracked sequence of affine operations recovers the pre-evaluation matrix. -/
theorem reverseTrackedOps_applyTrackedOps {m n : ℕ} (ops : List (TrackedAffineOp m n))
    (X : Matrix (Fin m) (Fin n) ℚ) :
    reverseTrackedOps ops (applyTrackedOps ops X) = X := by
  induction ops generalizing X with
  | nil =>
    simp [applyTrackedOps, reverseTrackedOps]
  | cons op rest ih =>
    have ih' := ih (op.apply X)
    simp only [applyTrackedOps, reverseTrackedOps] at ih' ⊢
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih', op.undo_apply]

/-- Full unreduced tracked recovery pipeline: reverse `ops` on the evaluated ciphertext and
subtract the Equation (2) shift `2 * r + 2 * nc.noiseSum`. -/
def recoverUnreducedTracked {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (ops : List (TrackedAffineOp m n)) (CT_eval : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  (reverseTrackedOps ops CT_eval).map (fun x ↦ x - 2 * (r : ℚ) - 2 * (nc.noiseSum : ℚ))

/-- Semantic formula for `recoverUnreducedTracked`. -/
theorem recoverUnreducedTracked_eq {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (ops : List (TrackedAffineOp m n)) (CT_eval : Matrix (Fin m) (Fin n) ℚ) :
    recoverUnreducedTracked r nc ops CT_eval =
      (reverseTrackedOps ops CT_eval).map (fun x ↦ x - 2 * (r : ℚ) - 2 * (nc.noiseSum : ℚ)) := by
  rfl

end Papers.arxiv_2412_11474
