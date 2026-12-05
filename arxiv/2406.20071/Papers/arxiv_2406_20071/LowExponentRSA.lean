module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yameen Ajani, Curtis Bright, "SAT and
   Lattice Reduction for Integer Factorization", arXiv:2406.20071,
   https://arxiv.org/abs/2406.20071, DOI: https://doi.org/10.1145/3666000.3669712. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RAM.Cost
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Low Public Exponent RSA and High-Bit Recovery (`arXiv:2406.20071`, §§2.1 & 4.3)

Formalizes the RSA cryptosystem preliminaries (§2.1) and the low public exponent (`e = 3`)
decryption-exponent analysis (§4.3) from Yameen Ajani and Curtis Bright,
*SAT and Lattice Reduction for Integer Factorization* (`arXiv:2406.20071`).

## Main definitions

* `Papers.arxiv_2406_20071.dTilde`: the public approximation `⌊2N/3 + 1⌋ = (2 * N + 3) / 3`
  to the `e = 3` RSA decryption exponent `d`.
* `Papers.arxiv_2406_20071.msbMatch`: agreement on the upper `l` bits of the `n`-bit binary
  representations (`BitVec.ofNat n`) of two natural numbers.
* `Papers.arxiv_2406_20071.counterexampleRSADesc`: the explicit 20-bit RSA modulus
  `N = 827 * 953` with `e = 3` and `d = 2^19 - 53` from §4.3.

## Main results

* `Papers.arxiv_2406_20071.low_exp_rsa_equation`: Equation (2),
  `3 * d + 2 * (p + q) = 2 * N + 3` for equal-bitlength odd `e = 3` RSA keys.
* `Papers.arxiv_2406_20071.dTilde_sub_d_lt_three_sqrt`: Equation (3),
  `0 ≤ d̃ - d < 3 * √N`.
* `Papers.arxiv_2406_20071.lem_msb_d_part_a`, `Papers.arxiv_2406_20071.lem_msb_d_part_b`,
  `Papers.arxiv_2406_20071.lem_msb_d`: Lemma 1, sharpening the error
  bound to `0 ≤ d̃ - d < √(2N)` and showing that whenever the upper `l` bits of the `n`-bit
  representations of `d̃` and `d̃ - ⌊√(2N)⌋` match, the upper `l` bits of `d` match `d̃`.
* `Papers.arxiv_2406_20071.counterexample_no_high_bit_match`: formal verification that
  `N = 827 * 953` gives `d = 2^19 - 53` and `d̃ = 2^19 + 1133`, refuting the claims of
  Boneh–Durfee–Frankel (1998) and Heninger–Shacham (2009) that `d̃` always matches `d` on
  `n/2` or `⌊n/2⌋ - 2` most significant bits.
* `Papers.arxiv_2406_20071.nonvacuity_lem_msb_d`: joint non-vacuity witness (`N = 839 * 971`,
  `n = 20`, `l = 8`) inhabiting all hypotheses of Lemma 1 with nontrivial upper-bit agreement.
-/

public section

namespace Papers.arxiv_2406_20071

open Cslib.Crypto Cslib.RAM

/-! ### Section 2.1: RSA Cryptosystem Recalls -/

/-- RSA decryption `y ↦ y ^ d % N` inverts encryption `x ↦ x ^ e % N` on residues `x < N`
(§2.1, `main.tex:234-235`; recalled from `Cslib.Crypto.rsaInvert_rsaEval`). -/
theorem rsa_invert_eval (desc : RSADesc) {x : ℕ} (hx : x < desc.modulus) :
    rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e x) = x :=
  rsaInvert_rsaEval desc hx

/-- RSA encryption `x ↦ x ^ e % N` inverts decryption `y ↦ y ^ d % N` on residues `y < N`
(§2.1, `main.tex:234-235`; recalled from `Cslib.Crypto.rsaEval_rsaInvert`). -/
theorem rsa_eval_invert (desc : RSADesc) {y : ℕ} (hy : y < desc.modulus) :
    rsaEval desc.modulus desc.e (rsaInvert desc.modulus desc.d y) = y :=
  rsaEval_rsaInvert desc hy

/-- RSA encryption is a bijection on `Fin desc.modulus` (§2.1, `main.tex:234-235`; recalled from
`Cslib.Crypto.rsaEval_bijective_fin`). -/
theorem rsa_eval_bijective (desc : RSADesc) : Function.Bijective desc.publicKey.eval :=
  rsaEval_bijective_fin desc

/-! ### Bitlength Bounds -/

/-- A nonzero natural number `m` has `bitLength m = k` iff `2 ^ (k - 1) ≤ m < 2 ^ k` (for `1 ≤ k`).
Matches the paper's bitlength convention (§4.1 `main.tex:530-539`, §4.3 `main.tex:665-678`). -/
theorem bitLength_eq_iff {m k : ℕ} (hm : m ≠ 0) (hk : 1 ≤ k) :
    bitLength m = k ↔ 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k := by
  rw [bitLength]
  constructor
  · intro h
    have hlog : Nat.log 2 m = k - 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [← hlog]
      exact Nat.pow_log_le_self 2 hm
    · simpa [Nat.succ_eq_add_one, h] using Nat.lt_pow_succ_log_self Nat.one_lt_two m
  · rintro ⟨hlo, hhi⟩
    have h1 : k - 1 ≤ Nat.log 2 m := (Nat.le_log_iff_pow_le Nat.one_lt_two hm).2 hlo
    have h2 : Nat.log 2 m < k := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hm).2 hhi
    omega

/-- The top bit (index `bitLength m - 1`) of any nonzero natural number is `true`
(§4.1, `main.tex:538-539`). -/
theorem testBit_bitLength_sub_one {m : ℕ} (hm : m ≠ 0) :
    m.testBit (bitLength m - 1) = true := by
  have hk : 1 ≤ bitLength m := one_le_bitLength m
  obtain ⟨hlo, hhi⟩ := (bitLength_eq_iff hm hk).1 rfl
  have hpow_pos : 0 < 2 ^ (bitLength m - 1) := Nat.two_pow_pos _
  have hdiv_ge : 1 ≤ m / 2 ^ (bitLength m - 1) := (Nat.le_div_iff_mul_le hpow_pos).2 (by simpa)
  have hdiv_lt : m / 2 ^ (bitLength m - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpow_pos]
    calc
      m < 2 ^ bitLength m := hhi
      _ = 2 ^ (bitLength m - 1 + 1) := by congr 1
      _ = 2 * 2 ^ (bitLength m - 1) := by rw [pow_succ']
  have hdiv_eq : m / 2 ^ (bitLength m - 1) = 1 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
  rfl

/-- The product of two `k`-bit positive integers has bitlength `2k - 1` or `2k`
(§4.1, `main.tex:530-531`). -/
theorem bitLength_mul_eq {p q k : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hk : 1 ≤ k)
    (hpk : bitLength p = k) (hqk : bitLength q = k) :
    bitLength (p * q) = 2 * k - 1 ∨ bitLength (p * q) = 2 * k := by
  obtain ⟨hplo, hphi⟩ := (bitLength_eq_iff hp hk).1 hpk
  obtain ⟨hqlo, hqhi⟩ := (bitLength_eq_iff hq hk).1 hqk
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have hlo : 2 ^ (2 * k - 2) ≤ p * q := by
    calc
      2 ^ (2 * k - 2) = 2 ^ (k - 1) * 2 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ p * q := Nat.mul_le_mul hplo hqlo
  have hhi : p * q < 2 ^ (2 * k) := by
    calc
      p * q < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hphi hqhi
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hge : 2 * k - 1 ≤ bitLength (p * q) := by
    rw [bitLength]
    have := (Nat.le_log_iff_pow_le Nat.one_lt_two hpq).2 hlo
    omega
  have hle : bitLength (p * q) ≤ 2 * k := (bitLength_le_iff (by omega)).2 hhi
  omega

/-- Positive integers of the same bitlength satisfy `p < 2 * q` and `q < 2 * p`
(§4.3, `main.tex:693`). -/
theorem same_bitLength_ratio_lt_two {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hbit : bitLength p = bitLength q) : p < 2 * q ∧ q < 2 * p := by
  set k := bitLength p
  have hk : 1 ≤ k := one_le_bitLength p
  obtain ⟨hplo, hphi⟩ := (bitLength_eq_iff hp hk).1 rfl
  obtain ⟨hqlo, hqhi⟩ := (bitLength_eq_iff hq hk).1 hbit.symm
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  omega

/-- If `q ≤ p` have the same bitlength, then `q ≤ √(pq)`, `p < 2√(pq)`, and `p + q < 3√(pq)`
(§4.3, `main.tex:642-643`). -/
theorem same_bitLength_sum_lt_three_sqrt {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hqp : q ≤ p) (hbit : bitLength p = bitLength q) :
    (q : ℝ) ≤ Real.sqrt ((p * q : ℕ) : ℝ) ∧
      (p : ℝ) < 2 * Real.sqrt ((p * q : ℕ) : ℝ) ∧
      (p : ℝ) + q < 3 * Real.sqrt ((p * q : ℕ) : ℝ) := by
  obtain ⟨hp2q, _⟩ := same_bitLength_ratio_lt_two hp hq hbit
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)
  have hqpR : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hp2qR : (p : ℝ) < 2 * q := by exact_mod_cast hp2q
  have h1 : (q : ℝ) ≤ Real.sqrt ((p * q : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), Nat.cast_mul]
    nlinarith
  have h2 : (p : ℝ) < 2 * Real.sqrt ((p * q : ℕ) : ℝ) := by
    have hsq : (p : ℝ) ^ 2 < (2 * Real.sqrt ((p * q : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact ⟨h1, h2, by linarith⟩

/-- Sharp sum bound for equal-bitlength positive integers: `2 * (p + q) < 3 * √(2 * p * q)`,
matching `p + q < F(√(N/2)) = 3√(2N)/2` in the proof of Lemma 1 (§4.3, `main.tex:697-698`). -/
theorem two_mul_add_lt_three_sqrt_two_mul {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hbit : bitLength p = bitLength q) :
    (2 : ℝ) * ((p : ℝ) + q) < 3 * Real.sqrt (2 * ((p * q : ℕ) : ℝ)) := by
  obtain ⟨hp2q, hq2p⟩ := same_bitLength_ratio_lt_two hp hq hbit
  have hp2qR : (p : ℝ) < 2 * q := by exact_mod_cast hp2q
  have hq2pR : (q : ℝ) < 2 * p := by exact_mod_cast hq2p
  have hsq : ((2 : ℝ) * ((p : ℝ) + q)) ^ 2 < (3 * Real.sqrt (2 * ((p * q : ℕ) : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_mul]
    have hprod : (0 : ℝ) < (2 * (q : ℝ) - p) * (2 * (p : ℝ) - q) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-! ### Approximation `d̃` and Upper-Bit Matching -/

/-- The public approximation `d̃ = ⌊2N/3 + 1⌋ = (2N + 3) / 3` to the `e = 3` RSA decryption
exponent (§4.3, `main.tex:640,680`). -/
@[expose] def dTilde (N : ℕ) : ℕ := (2 * N + 3) / 3

/-- `dTilde N` equals the real floor `⌊2N/3 + 1⌋₊` as stated in §4.3 (`main.tex:640,680`). -/
theorem dTilde_eq_floor_real (N : ℕ) : dTilde N = ⌊(2 : ℝ) * N / 3 + 1⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity), dTilde]
  have hdiv : 2 * N + 3 = 3 * ((2 * N + 3) / 3) + (2 * N + 3) % 3 := (Nat.div_add_mod _ _).symm
  have hmod : (2 * N + 3) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hdivR : (2 : ℝ) * N + 3 = 3 * (((2 * N + 3) / 3 : ℕ) : ℝ) + (((2 * N + 3) % 3 : ℕ) : ℝ) :=
    by exact_mod_cast hdiv
  have hmodR : (((2 * N + 3) % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hmod
  constructor <;> linarith

/-- `⌊√(2N)⌋₊` equals the integer square root `Nat.sqrt (2 * N)`. -/
theorem floor_sqrt_two_mul_eq_natSqrt (N : ℕ) :
    ⌊Real.sqrt (2 * (N : ℝ))⌋₊ = Nat.sqrt (2 * N) := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  constructor
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hle : (Nat.sqrt (2 * N)) ^ 2 ≤ 2 * N := by simpa [sq] using Nat.sqrt_le (2 * N)
    exact_mod_cast hle
  · rw [Real.sqrt_lt' (by positivity)]
    have hlt : 2 * N < (Nat.sqrt (2 * N) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (2 * N)
    exact_mod_cast hlt

/-- For every natural number `N`, `⌊√(2N)⌋₊ ≤ d̃`, so `d̃ - ⌊√(2N)⌋₊` never underflows in `ℕ`
(§4.3, Lemma 1(b), `main.tex:684`). -/
theorem floor_sqrt_two_mul_le_dTilde (N : ℕ) :
    ⌊Real.sqrt (2 * (N : ℝ))⌋₊ ≤ dTilde N := by
  rw [dTilde_eq_floor_real]
  apply Nat.floor_mono
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg ((2 : ℝ) * (N : ℝ) - 3 / 2)]

/-- For every natural number `N`, `d̃ < 2 ^ bitLength N`, so `d̃` fits in a length-`n` bitstring
(§4.3, Lemma 1(b), `main.tex:684-685`). -/
theorem dTilde_lt_two_pow_bitLength (N : ℕ) :
    dTilde N < 2 ^ bitLength N := by
  have hlt : N < 2 ^ bitLength N := lt_two_pow_bitLength N
  have hge : 2 ≤ 2 ^ bitLength N := by
    have := one_le_bitLength N
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ bitLength N := Nat.pow_le_pow_right Nat.two_pos this
  rw [dTilde]
  omega

/-- Agreement on the upper `l` bits of the `n`-bit binary strings (`BitVec.ofNat n`) of `x` and `y`
(§4.3, Lemma 1(b), `main.tex:684-688`). Bits are indexed from `0` (LSB) to `n - 1` (MSB), so the
upper `l` bits are indices `i` with `n - l ≤ i < n`. -/
def msbMatch (n l x y : ℕ) : Prop :=
  ∀ i : ℕ, n - l ≤ i → i < n → (BitVec.ofNat n x).getLsbD i = (BitVec.ofNat n y).getLsbD i

/-- Characterization of `msbMatch` in terms of `Nat.testBit`. -/
theorem msbMatch_iff_testBit (n l x y : ℕ) :
    msbMatch n l x y ↔ ∀ i : ℕ, n - l ≤ i → i < n → x.testBit i = y.testBit i := by
  constructor
  · intro h i hlo hhi
    have hi := h i hlo hhi
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat] at hi
    simpa [hhi] using hi
  · intro h i hlo hhi
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simpa [hhi] using h i hlo hhi

/-- For `n`-bit numbers `x, y < 2 ^ n`, agreement on the upper `l` bits is equivalent
to equality of the top `l`-bit prefixes `x / 2 ^ (n - l) = y / 2 ^ (n - l)`. -/
theorem msbMatch_iff_div_eq {n l x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    msbMatch n l x y ↔ x / 2 ^ (n - l) = y / 2 ^ (n - l) := by
  rw [msbMatch_iff_testBit]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hlt : j + (n - l) < n
    · exact h (j + (n - l)) (Nat.le_add_left _ _) hlt
    · have hx0 : x.testBit (j + (n - l)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      have hy0 : y.testBit (j + (n - l)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      rw [hx0, hy0]
  · intro h i hlo hhi
    have htest := congrArg (fun z => z.testBit (i - (n - l))) h
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel hlo] at htest
    exact htest

/-- Monotonicity of upper-bit agreement: if `a ≤ d ≤ b < 2 ^ n` and the upper `l` bits of `a` and
`b` match, then the upper `l` bits of `d` match those of `b` (§4.3, `main.tex:707-715`). -/
theorem msbMatch_of_le_of_le {n l a d b : ℕ} (had : a ≤ d) (hdb : d ≤ b) (hb : b < 2 ^ n)
    (hmatch : msbMatch n l a b) : msbMatch n l d b := by
  have ha : a < 2 ^ n := lt_of_le_of_lt (had.trans hdb) hb
  have hd : d < 2 ^ n := lt_of_le_of_lt hdb hb
  rw [msbMatch_iff_div_eq hd hb]
  have hab : a / 2 ^ (n - l) = b / 2 ^ (n - l) := (msbMatch_iff_div_eq ha hb).1 hmatch
  have h1 : a / 2 ^ (n - l) ≤ d / 2 ^ (n - l) := Nat.div_le_div_right had
  have h2 : d / 2 ^ (n - l) ≤ b / 2 ^ (n - l) := Nat.div_le_div_right hdb
  omega

/-! ### Section 4.3: Equation (2), Equation (3), and Lemma 1 -/

private theorem prime_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hcop : Nat.Coprime 3 (p - 1)) : p % 3 = 2 := by
  have hne0 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · exact hp3 h3.symm
  have hne1 : p % 3 ≠ 1 := by
    intro h1
    have hdvd : 3 ∣ p - 1 := by omega
    have hg : 3 ∣ Nat.gcd 3 (p - 1) := Nat.dvd_gcd (dvd_refl 3) hdvd
    rw [hcop.gcd_eq_one] at hg
    omega
  omega

private theorem ne_three_of_same_bitLength_odd {p q : ℕ} (hpq : p ≠ q)
    (hp_odd : Odd p) (hq_odd : Odd q) (hbit : bitLength p = bitLength q) :
    p ≠ 3 ∧ q ≠ 3 := by
  have aux : ∀ a b : ℕ, a ≠ b → Odd a → Odd b → bitLength a = bitLength b → a ≠ 3 := by
    intro a b hab _ hb_odd hba ha3
    subst ha3
    have hb0 : b ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hb_odd
    have hb2 : bitLength b = 2 := hba.symm
    obtain ⟨hlo, hhi⟩ := (bitLength_eq_iff hb0 (by omega)).1 hb2
    rcases hb_odd with ⟨t, ht⟩
    omega
  exact ⟨aux p q hpq hp_odd hq_odd hbit, aux q p hpq.symm hq_odd hp_odd hbit.symm⟩

/-- **Equation (2)** (`\label{eq:enc_d}`, `main.tex:638`) in its exact modular generality:
for an `e = 3` RSA key with canonical decryption exponent `d < (p - 1) * (q - 1)` and `p, q ≠ 3`,
we have `3 * d + 2 * (p + q) = 2 * N + 3`. -/
theorem low_exp_rsa_equation_of_ne_three (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hp3 : desc.p ≠ 3) (hq3 : desc.q ≠ 3) :
    3 * desc.d + 2 * (desc.p + desc.q) = 2 * desc.modulus + 3 := by
  have hcop_p : Nat.Coprime 3 (desc.p - 1) := by
    rw [← he]
    exact (Nat.coprime_mul_iff_right.1 desc.he).1
  have hcop_q : Nat.Coprime 3 (desc.q - 1) := by
    rw [← he]
    exact (Nat.coprime_mul_iff_right.1 desc.he).2
  have hp_mod : desc.p % 3 = 2 := prime_mod_three_eq_two desc.hp hp3 hcop_p
  have hq_mod : desc.q % 3 = 2 := prime_mod_three_eq_two desc.hq hq3 hcop_q
  have hp1 : 1 ≤ desc.p := desc.hp.one_le
  have hq1 : 1 ≤ desc.q := desc.hq.one_le
  have htot_mod : desc.totient % 3 = 1 := by
    rw [RSADesc.totient, Nat.mul_mod]
    have h1 : (desc.p - 1) % 3 = 1 := by omega
    have h2 : (desc.q - 1) % 3 = 1 := by omega
    rw [h1, h2]
  have hd_eq : desc.d = (2 * desc.totient + 1) / 3 := by
    set d0 := (2 * desc.totient + 1) / 3
    have hd0_mul : 3 * d0 = 2 * desc.totient + 1 := by omega
    have hd0_lt : d0 < desc.totient := by
      have htot_gt : 1 < desc.totient := desc.totient_gt_one
      omega
    have hed0 : 3 * d0 ≡ 1 [MOD desc.totient] := by
      rw [hd0_mul, Nat.ModEq]
      simp [Nat.add_mod, Nat.mul_mod_left]
    have hed : 3 * desc.d ≡ 1 [MOD desc.totient] := he ▸ desc.hed
    have hcong : 3 * desc.d ≡ 3 * d0 [MOD desc.totient] := hed.trans hed0.symm
    have hcop3 : Nat.Coprime 3 desc.totient := he ▸ desc.he
    have hd_mod : desc.d ≡ d0 [MOD desc.totient] := hcong.cancel_left_of_coprime hcop3.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd0_lt] at hd_mod
    exact hd_mod
  have h3d : 3 * desc.d = 2 * desc.totient + 1 := by omega
  have htot_expand : desc.totient + desc.p + desc.q = desc.modulus + 1 := by
    rw [RSADesc.totient, RSADesc.modulus]
    zify [hp1, hq1]
    ring
  omega

/-- **Equation (2)** (`\label{eq:enc_d}`, `main.tex:638`): for an odd RSA modulus `N = p * q`
whose prime factors have the same bitlength, with `e = 3` and canonical `d < (p - 1)(q - 1)`,
we have `3 * d + 2 * (p + q) = 2 * N + 3`. -/
theorem low_exp_rsa_equation (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) :
    3 * desc.d + 2 * (desc.p + desc.q) = 2 * desc.modulus + 3 := by
  have hp_odd : Odd desc.p := (Nat.odd_mul.1 hodd).1
  have hq_odd : Odd desc.q := (Nat.odd_mul.1 hodd).2
  obtain ⟨hp3, hq3⟩ := ne_three_of_same_bitLength_odd desc.hpq hp_odd hq_odd hbit
  exact low_exp_rsa_equation_of_ne_three desc he hd hp3 hq3

/-- Exact natural-number difference between `d̃` and `d`: `d ≤ d̃` and
`d̃ - d = 2 * (p + q) / 3` (used in §4.3, `main.tex:701`). -/
theorem dTilde_sub_d_eq (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) :
    desc.d ≤ dTilde desc.modulus ∧ dTilde desc.modulus - desc.d = 2 * (desc.p + desc.q) / 3 := by
  have heq := low_exp_rsa_equation desc he hd hodd hbit
  rw [dTilde]
  omega

/-- **Equation (3)** (`\label{eq:bounds}`, `main.tex:647`, Boneh–Durfee–Frankel 1998):
`0 ≤ d̃ - d < 3 * √N`. -/
theorem dTilde_sub_d_lt_three_sqrt (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) :
    (0 : ℝ) ≤ (dTilde desc.modulus : ℝ) - desc.d ∧
      (dTilde desc.modulus : ℝ) - desc.d < 3 * Real.sqrt desc.modulus := by
  obtain ⟨hle, hsub⟩ := dTilde_sub_d_eq desc he hd hodd hbit
  have h0 : (0 : ℝ) ≤ (dTilde desc.modulus : ℝ) - desc.d :=
    sub_nonneg.2 (Nat.cast_le.2 hle)
  have hsubR : (dTilde desc.modulus : ℝ) - desc.d ≤ 2 * ((desc.p : ℝ) + desc.q) / 3 := by
    rw [← Nat.cast_sub hle, hsub]
    have hdiv : 3 * (2 * (desc.p + desc.q) / 3) ≤ 2 * (desc.p + desc.q) := Nat.mul_div_le _ _
    have hdivR : (3 : ℝ) * ((2 * (desc.p + desc.q) / 3 : ℕ) : ℝ) ≤ 2 * ((desc.p : ℝ) + desc.q) :=
      by exact_mod_cast hdiv
    linarith
  have hsharp := two_mul_add_lt_three_sqrt_two_mul desc.hp.ne_zero desc.hq.ne_zero hbit
  have hsqrt : Real.sqrt (2 * (desc.modulus : ℝ)) < 3 * Real.sqrt desc.modulus := by
    have hpos : (0 : ℝ) < desc.modulus := Nat.cast_pos.2 desc.modulus_pos
    have hsq : Real.sqrt (2 * (desc.modulus : ℝ)) ^ 2 < (3 * Real.sqrt desc.modulus) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  refine ⟨h0, ?_⟩
  calc
    (dTilde desc.modulus : ℝ) - desc.d ≤ 2 * ((desc.p : ℝ) + desc.q) / 3 := hsubR
    _ < Real.sqrt (2 * (desc.modulus : ℝ)) := by
      rw [RSADesc.modulus]; linarith
    _ < 3 * Real.sqrt desc.modulus := hsqrt

/-- **Lemma 1(a)** (`\label{lem:msb_d}`, `main.tex:677-683`):
for an odd RSA modulus `N = pq` whose prime factors have the same bitlength, with `e = 3`,
canonical decryption exponent `d < (p - 1)(q - 1)`, and `d̃ = ⌊2N/3 + 1⌋`, we have
`0 ≤ d̃ - d < √(2N)`. -/
theorem lem_msb_d_part_a (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) :
    (0 : ℝ) ≤ (dTilde desc.modulus : ℝ) - desc.d ∧
      (dTilde desc.modulus : ℝ) - desc.d < Real.sqrt (2 * desc.modulus) := by
  obtain ⟨hle, hsub⟩ := dTilde_sub_d_eq desc he hd hodd hbit
  have h0 : (0 : ℝ) ≤ (dTilde desc.modulus : ℝ) - desc.d :=
    sub_nonneg.2 (Nat.cast_le.2 hle)
  have hsubR : (dTilde desc.modulus : ℝ) - desc.d ≤ 2 * ((desc.p : ℝ) + desc.q) / 3 := by
    rw [← Nat.cast_sub hle, hsub]
    have hdiv : 3 * (2 * (desc.p + desc.q) / 3) ≤ 2 * (desc.p + desc.q) := Nat.mul_div_le _ _
    have hdivR : (3 : ℝ) * ((2 * (desc.p + desc.q) / 3 : ℕ) : ℝ) ≤ 2 * ((desc.p : ℝ) + desc.q) :=
      by exact_mod_cast hdiv
    linarith
  have hsharp := two_mul_add_lt_three_sqrt_two_mul desc.hp.ne_zero desc.hq.ne_zero hbit
  exact ⟨h0, by rw [RSADesc.modulus]; linarith⟩

/-- **Lemma 1(b)** (`\label{lem:msb_d}`, `main.tex:677-688`):
if the length-`n` bitstrings (where `n = bitLength N`) of `d̃` and `d̃ - ⌊√(2N)⌋` agree on their
upper `l` bits, then the length-`n` bitstring of `d` agrees with `d̃` on its upper `l` bits. -/
theorem lem_msb_d_part_b (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) {l : ℕ}
    (hmatch : msbMatch (bitLength desc.modulus) l (dTilde desc.modulus)
      (dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊)) :
    msbMatch (bitLength desc.modulus) l desc.d (dTilde desc.modulus) := by
  obtain ⟨hle, _⟩ := dTilde_sub_d_eq desc he hd hodd hbit
  obtain ⟨_, hlt⟩ := lem_msb_d_part_a desc he hd hodd hbit
  have hdiff_le : dTilde desc.modulus - desc.d ≤ ⌊Real.sqrt (2 * desc.modulus)⌋₊ := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Nat.cast_sub hle]
    exact hlt.le
  have hlow_le : dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊ ≤ desc.d := by omega
  have hsymm : msbMatch (bitLength desc.modulus) l
      (dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊) (dTilde desc.modulus) := by
    intro i hlo hhi
    exact (hmatch i hlo hhi).symm
  exact msbMatch_of_le_of_le hlow_le hle (dTilde_lt_two_pow_bitLength desc.modulus) hsymm

/-- **Lemma 1** (`\label{lem:msb_d}`, `main.tex:677-689`), combining parts (a) and (b) in one
statement matching the source lemma verbatim. -/
theorem lem_msb_d (desc : RSADesc) (he : desc.e = 3)
    (hd : desc.d < desc.totient) (hodd : Odd desc.modulus)
    (hbit : bitLength desc.p = bitLength desc.q) :
    ((0 : ℝ) ≤ (dTilde desc.modulus : ℝ) - desc.d ∧
      (dTilde desc.modulus : ℝ) - desc.d < Real.sqrt (2 * desc.modulus)) ∧
    ∀ l : ℕ,
      msbMatch (bitLength desc.modulus) l (dTilde desc.modulus)
        (dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊) →
      msbMatch (bitLength desc.modulus) l desc.d (dTilde desc.modulus) :=
  ⟨lem_msb_d_part_a desc he hd hodd hbit,
    fun _ hmatch => lem_msb_d_part_b desc he hd hodd hbit hmatch⟩

/-! ### Counterexample to Boneh–Durfee–Frankel (1998) & Heninger–Shacham (2009) -/

/-- The explicit 20-bit RSA key `N = 827 * 953`, `e = 3`, `d = 2^19 - 53` from §4.3
(`main.tex:665-668`). -/
def counterexampleRSADesc : RSADesc where
  p := 827
  q := 953
  e := 3
  d := 2 ^ 19 - 53
  hp := by norm_num
  hq := by norm_num
  hpq := by norm_num
  he := by decide
  hed := by decide

/-- First prime factor of `counterexampleRSADesc` is `827`. -/
theorem counterexampleRSADesc_p : counterexampleRSADesc.p = 827 := by
  dsimp [counterexampleRSADesc]

/-- Second prime factor of `counterexampleRSADesc` is `953`. -/
theorem counterexampleRSADesc_q : counterexampleRSADesc.q = 953 := by
  dsimp [counterexampleRSADesc]

/-- Public exponent of `counterexampleRSADesc` is `3`. -/
theorem counterexampleRSADesc_e : counterexampleRSADesc.e = 3 := by
  dsimp [counterexampleRSADesc]

/-- Decryption exponent of `counterexampleRSADesc` is `2 ^ 19 - 53`. -/
theorem counterexampleRSADesc_d : counterexampleRSADesc.d = 2 ^ 19 - 53 := by
  dsimp [counterexampleRSADesc]

/-- Verification of the concrete parameters of `counterexampleRSADesc` (`main.tex:665-668`):
`N = 788131`, `bitLength p = bitLength q = 10`, `bitLength N = 20`, `d = 2^19 - 53`, and
`d̃ = 2^19 + 1133`. -/
theorem counterexample_values :
    counterexampleRSADesc.modulus = 788131 ∧
      bitLength counterexampleRSADesc.p = 10 ∧
      bitLength counterexampleRSADesc.q = 10 ∧
      bitLength counterexampleRSADesc.modulus = 20 ∧
      Odd counterexampleRSADesc.modulus ∧
      counterexampleRSADesc.d < counterexampleRSADesc.totient ∧
      counterexampleRSADesc.d = 2 ^ 19 - 53 ∧
      dTilde counterexampleRSADesc.modulus = 2 ^ 19 + 1133 := by
  have hN : counterexampleRSADesc.modulus = 788131 := by
    rw [RSADesc.modulus, counterexampleRSADesc_p, counterexampleRSADesc_q]
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, counterexampleRSADesc_d, ?_⟩
  · rw [counterexampleRSADesc_p]
    exact (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [counterexampleRSADesc_q]
    exact (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [hN]
    exact (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [hN]; exact ⟨394065, by norm_num⟩
  · rw [RSADesc.totient, counterexampleRSADesc_p, counterexampleRSADesc_q, counterexampleRSADesc_d]
    norm_num
  · rw [hN, dTilde]; norm_num

/-- Refutation of the high-bit matching claims of Boneh–Durfee–Frankel (1998) (`n / 2` MSBs) and
Heninger–Shacham (2009) (`⌊n / 2⌋ - 2` MSBs) (§4.3, `main.tex:649-668`): for `N = 827 * 953`
(`n = 20`), `d` and `d̃` disagree already on the most significant bit (index 19), hence fail
`msbMatch 20 l` for every `1 ≤ l ≤ 20` (and in particular for `l = 10` and `l = 8`). -/
theorem counterexample_no_high_bit_match {l : ℕ} (hl : 1 ≤ l) :
    ¬ msbMatch 20 l counterexampleRSADesc.d (dTilde counterexampleRSADesc.modulus) := by
  obtain ⟨hN, _, _, _, _, _, hd, hdt⟩ := counterexample_values
  rw [hd, hdt, msbMatch_iff_testBit]
  intro h
  have h19 := h 19 (by omega) (by omega)
  have hfalse : (2 ^ 19 - 53 : ℕ).testBit 19 = false := by decide
  have htrue : (2 ^ 19 + 1133 : ℕ).testBit 19 = true := by decide
  rw [hfalse, htrue] at h19
  cases h19

/-- Explicit refutation of the universal claim that `d̃` matches `d` on the upper `n / 2` bits
(Boneh–Durfee–Frankel 1998) or `n / 2 - 2` bits (Heninger–Shacham 2009) for all equal-bitlength
odd `e = 3` RSA keys (`main.tex:649-668`). -/
theorem exists_counterexample_high_bits :
    ∃ desc : RSADesc,
      desc.e = 3 ∧
      desc.d < desc.totient ∧
      Odd desc.modulus ∧
      bitLength desc.p = bitLength desc.q ∧
      ¬ msbMatch (bitLength desc.modulus) (bitLength desc.modulus / 2)
          desc.d (dTilde desc.modulus) ∧
      ¬ msbMatch (bitLength desc.modulus) (bitLength desc.modulus / 2 - 2)
          desc.d (dTilde desc.modulus) := by
  obtain ⟨_, hp10, hq10, hn20, hodd, hdlt, _, _⟩ := counterexample_values
  refine ⟨counterexampleRSADesc, counterexampleRSADesc_e, hdlt, hodd, hp10.trans hq10.symm, ?_, ?_⟩
  · rw [hn20]; exact counterexample_no_high_bit_match (by omega)
  · rw [hn20]; exact counterexample_no_high_bit_match (by omega)

/-! ### Joint Non-Vacuity Witness for Lemma 1 -/

/-- Joint non-vacuity witness for Lemma 1 (`lem_msb_d_part_a`, `lem_msb_d_part_b`):
the 20-bit odd equal-bitlength `e = 3` RSA key `N = 839 * 971` satisfies all hypotheses of
Lemma 1 together with a nontrivial `l = 8` upper-bit match between `d̃` and `d̃ - ⌊√(2N)⌋`. -/
theorem nonvacuity_lem_msb_d :
    ∃ (desc : RSADesc) (l : ℕ),
      desc.e = 3 ∧
      desc.d < desc.totient ∧
      Odd desc.modulus ∧
      bitLength desc.p = bitLength desc.q ∧
      1 ≤ l ∧
      l ≤ bitLength desc.modulus ∧
      msbMatch (bitLength desc.modulus) l (dTilde desc.modulus)
        (dTilde desc.modulus - ⌊Real.sqrt (2 * desc.modulus)⌋₊) := by
  let desc : RSADesc :=
    { p := 839
      q := 971
      e := 3
      d := 541907
      hp := by norm_num
      hq := by norm_num
      hpq := by norm_num
      he := by decide
      hed := by decide }
  have hp10 : bitLength desc.p = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hq10 : bitLength desc.q = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hN : desc.modulus = 814669 := by norm_num [desc, RSADesc.modulus]
  have hn20 : bitLength desc.modulus = 20 := by
    rw [hN]
    exact (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hsqrt : Nat.sqrt (2 * 814669) = 1276 :=
    (Nat.eq_sqrt'.2 ⟨by norm_num, by norm_num⟩).symm
  have hdt : dTilde 814669 = 543113 := by norm_num [dTilde]
  refine ⟨desc, 8, rfl, by norm_num [desc, RSADesc.totient],
    ⟨407334, by rw [hN]; norm_num⟩, hp10.trans hq10.symm, by omega, by omega, ?_⟩
  rw [hn20, floor_sqrt_two_mul_eq_natSqrt, hN, hsqrt, hdt]
  rw [msbMatch_iff_div_eq (by norm_num) (by norm_num)]
  norm_num

end Papers.arxiv_2406_20071
