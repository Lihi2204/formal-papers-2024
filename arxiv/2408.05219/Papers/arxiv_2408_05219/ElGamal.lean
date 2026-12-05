module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Ilkin Serengil, Alper Ozpinar,
   "LightPHE: Integrating Partially Homomorphic Encryption into Python with Extensive Cloud
   Environment Evaluations", arXiv:2408.05219, https://arxiv.org/abs/2408.05219, DOI:
   https://doi.org/10.3390/sym18050832. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Multiplicative and Exponential ElGamal (`arXiv:2408.05219`, Sections 2.2–2.3)

Formalizes multiplicative ElGamal (Section 2.2, `sec:elgamal`, `eq:elgamal_generic`–
`eq:elgamal_summary`) and additive Exponential ElGamal (Section 2.3, `sec:exponential_elgamal`,
`eq:exponential_elgamal_generic`–`eq:exponential_elgamal_scalar_3`) over `ZMod p`.

## Main definitions

* `Papers.arxiv_2408_05219.ElGamalKey`: prime modulus `p`, nonzero generator `g : ZMod p`, and
  secret exponent `x : ℕ`, with public key `h = g ^ x`.
* `Papers.arxiv_2408_05219.elGamalEncrypt`, `Papers.arxiv_2408_05219.elGamalDecrypt`:
  multiplicative ElGamal encryption `(g ^ r, m * h ^ r)` and decryption `c₂ * (c₁ ^ x)⁻¹`.
* `Papers.arxiv_2408_05219.expElGamalEncrypt`, `Papers.arxiv_2408_05219.expElGamalDecryptRaw`,
  `Papers.arxiv_2408_05219.expElGamalDecrypt`: exponential ElGamal encryption
  `(g ^ r, g ^ m * h ^ r)`, raw decryption returning `g ^ m`, and bounded discrete-log decryption.

## Main results

* `Papers.arxiv_2408_05219.elGamal_mul_homomorphic` and
  `Papers.arxiv_2408_05219.elGamal_decrypt_mul_homomorphic`: multiplicative homomorphism
  (`eq:elgamal_summary`).
* `Papers.arxiv_2408_05219.expElGamal_add_homomorphic` and
  `Papers.arxiv_2408_05219.expElGamal_decrypt_add_homomorphic`: additive homomorphism
  (`eq:exponential_elgamal_summary`).
* `Papers.arxiv_2408_05219.expElGamal_regen_decryptRaw`,
  `Papers.arxiv_2408_05219.expElGamal_regen_ne_iff`, and
  `Papers.arxiv_2408_05219.expElGamal_regen_counterexample`: ciphertext regeneration
  (`eq:exponential_elgamal_neutral_1`–`eq:exponential_elgamal_neutral_2`), including the exact
  non-triviality condition `g ^ r₂ ≠ 1` (`¬ orderOf g ∣ r₂`) and counterexample when `g ^ r₂ = 1`.
* `Papers.arxiv_2408_05219.expElGamal_scalar_mul` and
  `Papers.arxiv_2408_05219.expElGamal_decrypt_scalar_mul`: scalar multiplication
  (`eq:exponential_elgamal_scalar_1`–`eq:exponential_elgamal_scalar_3`).
-/

public section

namespace Papers.arxiv_2408_05219

/-- Key parameters for ElGamal and Exponential ElGamal over the prime field `ZMod p`. -/
@[ext] structure ElGamalKey where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Nonzero generator `g ∈ ZMod p`. -/
  g : ZMod p
  /-- Secret exponent `x`. -/
  x : ℕ
  /-- `g` is nonzero in `ZMod p`. -/
  hg : g ≠ 0

namespace ElGamalKey

instance (key : ElGamalKey) : Fact key.p.Prime := ⟨key.hp⟩

/-- Public key `h = g ^ x` in `ZMod p`. -/
def publicKey (key : ElGamalKey) : ZMod key.p := key.g ^ key.x

/-- `key.publicKey` is nonzero because `key.g ≠ 0` in the field `ZMod key.p`. -/
theorem publicKey_ne_zero (key : ElGamalKey) : key.publicKey ≠ 0 :=
  pow_ne_zero key.x key.hg

end ElGamalKey

/-! ### Section 2.2: Multiplicative ElGamal -/

/-- Multiplicative ElGamal encryption `ε(m, r) = (g ^ r, m * h ^ r) mod p`
(`main.tex`, `eq:elgamal_generic`). -/
def elGamalEncrypt {p : ℕ} (g h m : ZMod p) (r : ℕ) : ZMod p × ZMod p :=
  (g ^ r, m * h ^ r)

/-- Multiplicative ElGamal decryption `D((c₁, c₂)) = c₂ * (c₁ ^ x)⁻¹` in `ZMod p`. -/
def elGamalDecrypt {p : ℕ} [Fact p.Prime] (x : ℕ) (c : ZMod p × ZMod p) : ZMod p :=
  c.2 * (c.1 ^ x)⁻¹

/-- **ElGamal multiplicative homomorphism** (`main.tex`, `eq:elgamal_c1_times_c2`–
`eq:elgamal_summary`): componentwise ciphertext multiplication in `ZMod p × ZMod p` encrypts
`m₁ * m₂` with combined randomness `r₁ + r₂`. -/
theorem elGamal_mul_homomorphic {p : ℕ} (g h m₁ m₂ : ZMod p) (r₁ r₂ : ℕ) :
    elGamalEncrypt g h m₁ r₁ * elGamalEncrypt g h m₂ r₂ =
      elGamalEncrypt g h (m₁ * m₂) (r₁ + r₂) := by
  ext
  · simp only [elGamalEncrypt, Prod.fst_mul, pow_add]
  · simp only [elGamalEncrypt, Prod.snd_mul, pow_add]
    ring

/-- **ElGamal decryption correctness**: decrypting `elGamalEncrypt key.g key.publicKey m r` with
`key.x` recovers `m`. -/
theorem elGamal_decrypt_encrypt (key : ElGamalKey) (m : ZMod key.p) (r : ℕ) :
    elGamalDecrypt key.x (elGamalEncrypt key.g key.publicKey m r) = m := by
  have hgx : (key.g ^ r) ^ key.x ≠ 0 := pow_ne_zero _ (pow_ne_zero _ key.hg)
  simp only [elGamalDecrypt, elGamalEncrypt, ElGamalKey.publicKey]
  rw [← pow_mul, mul_comm key.x r, pow_mul, mul_inv_cancel_right₀ hgx]

/-- **ElGamal homomorphic multiplication under decryption**: multiplying ciphertexts of `m₁` and
`m₂` decrypts to `m₁ * m₂`. -/
theorem elGamal_decrypt_mul_homomorphic (key : ElGamalKey) (m₁ m₂ : ZMod key.p) (r₁ r₂ : ℕ) :
    elGamalDecrypt key.x
        (elGamalEncrypt key.g key.publicKey m₁ r₁ * elGamalEncrypt key.g key.publicKey m₂ r₂) =
      m₁ * m₂ := by
  rw [elGamal_mul_homomorphic, elGamal_decrypt_encrypt]

/-! ### Section 2.3: Exponential ElGamal -/

/-- Exponential ElGamal encryption `ε(m, r) = (g ^ r, g ^ m * h ^ r) mod p`
(`main.tex`, `eq:exponential_elgamal_generic`). -/
def expElGamalEncrypt {p : ℕ} (g h : ZMod p) (m r : ℕ) : ZMod p × ZMod p :=
  (g ^ r, g ^ m * h ^ r)

/-- Raw Exponential ElGamal decryption returning `g ^ m` (`main.tex`, Section 2.3, L343). -/
def expElGamalDecryptRaw {p : ℕ} [Fact p.Prime] (x : ℕ) (c : ZMod p × ZMod p) : ZMod p :=
  c.2 * (c.1 ^ x)⁻¹

/-- Bounded discrete-logarithm decryption for Exponential ElGamal: searches `m < bound` for the
smallest `m` satisfying `g ^ m = expElGamalDecryptRaw x c` (`main.tex`, L343). -/
def expElGamalDecrypt {p : ℕ} [Fact p.Prime] (g : ZMod p) (bound x : ℕ)
    (c : ZMod p × ZMod p) : Option ℕ :=
  (List.range bound).find? (fun m ↦ decide (g ^ m = expElGamalDecryptRaw x c))

/-- **Exponential ElGamal additive homomorphism** (`main.tex`,
`eq:exponential_elgamal_c1_times_c2`–`eq:exponential_elgamal_summary`): multiplying ciphertexts
componentwise encrypts `m₁ + m₂` with randomness `r₁ + r₂`. -/
theorem expElGamal_add_homomorphic {p : ℕ} (g h : ZMod p) (m₁ m₂ r₁ r₂ : ℕ) :
    expElGamalEncrypt g h m₁ r₁ * expElGamalEncrypt g h m₂ r₂ =
      expElGamalEncrypt g h (m₁ + m₂) (r₁ + r₂) := by
  ext
  · simp only [expElGamalEncrypt, Prod.fst_mul, pow_add]
  · simp only [expElGamalEncrypt, Prod.snd_mul, pow_add]
    ring

/-- **Raw Exponential ElGamal decryption correctness** (`main.tex`, L343): raw decryption of
`expElGamalEncrypt key.g key.publicKey m r` yields `key.g ^ m`. -/
theorem expElGamal_decryptRaw_encrypt (key : ElGamalKey) (m r : ℕ) :
    expElGamalDecryptRaw key.x (expElGamalEncrypt key.g key.publicKey m r) = key.g ^ m := by
  have hgx : (key.g ^ r) ^ key.x ≠ 0 := pow_ne_zero _ (pow_ne_zero _ key.hg)
  simp only [expElGamalDecryptRaw, expElGamalEncrypt, ElGamalKey.publicKey]
  rw [← pow_mul, mul_comm key.x r, pow_mul, mul_inv_cancel_right₀ hgx]

private theorem pow_eq_pow_of_lt_orderOf {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

/-- **Bounded Exponential ElGamal decryption correctness** (`main.tex`, L343): whenever
`m < bound` and `m < orderOf key.g`, bounded discrete-log search recovers `some m`. -/
theorem expElGamal_decrypt_encrypt (key : ElGamalKey) {bound m : ℕ} (r : ℕ)
    (hmb : m < bound) (hmo : m < orderOf key.g) :
    expElGamalDecrypt key.g bound key.x (expElGamalEncrypt key.g key.publicKey m r) = some m := by
  rw [expElGamalDecrypt, expElGamal_decryptRaw_encrypt]
  have hfind : ∀ k ≤ bound, m < k →
      (List.range k).find? (fun j ↦ decide (key.g ^ j = key.g ^ m)) = some m := by
    intro k hk hmk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.find?_append]
      by_cases hlt : m < k
      · rw [ih (by omega) hlt]
        rfl
      · have hmk_eq : m = k := by omega
        subst hmk_eq
        have hnone :
            (List.range m).find? (fun j ↦ decide (key.g ^ j = key.g ^ m)) = none := by
          rw [List.find?_eq_none]
          intro j hj
          rw [List.mem_range] at hj
          simp only [decide_eq_true_eq]
          intro heq
          have hj_lt : j < orderOf key.g := lt_trans hj hmo
          have hu : (Units.mk0 key.g key.hg) ^ j = (Units.mk0 key.g key.hg) ^ m := by
            ext
            simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using heq
          have hord : orderOf (Units.mk0 key.g key.hg) = orderOf key.g := by
            simpa only [Units.val_mk0] using (orderOf_units (y := Units.mk0 key.g key.hg)).symm
          have hjm := pow_eq_pow_of_lt_orderOf (hord ▸ hj_lt) (hord ▸ hmo) hu
          omega
        simp [hnone]
  exact hfind bound (le_refl bound) hmb

/-- **Exponential ElGamal homomorphic addition under raw decryption**: multiplying ciphertexts
decrypts to `key.g ^ (m₁ + m₂)`. -/
theorem expElGamal_decryptRaw_add_homomorphic (key : ElGamalKey) (m₁ m₂ r₁ r₂ : ℕ) :
    expElGamalDecryptRaw key.x
        (expElGamalEncrypt key.g key.publicKey m₁ r₁ *
          expElGamalEncrypt key.g key.publicKey m₂ r₂) =
      key.g ^ (m₁ + m₂) := by
  rw [expElGamal_add_homomorphic, expElGamal_decryptRaw_encrypt]

/-- **Exponential ElGamal homomorphic addition under full decryption**: multiplying ciphertexts
decrypts to `some (m₁ + m₂)` when `m₁ + m₂ < bound` and `m₁ + m₂ < orderOf key.g`. -/
theorem expElGamal_decrypt_add_homomorphic (key : ElGamalKey) {bound m₁ m₂ : ℕ} (r₁ r₂ : ℕ)
    (hmb : m₁ + m₂ < bound) (hmo : m₁ + m₂ < orderOf key.g) :
    expElGamalDecrypt key.g bound key.x
        (expElGamalEncrypt key.g key.publicKey m₁ r₁ *
          expElGamalEncrypt key.g key.publicKey m₂ r₂) =
      some (m₁ + m₂) := by
  rw [expElGamal_add_homomorphic]
  exact expElGamal_decrypt_encrypt key (r₁ + r₂) hmb hmo

/-! ### Section 2.3.1: Exponential ElGamal Ciphertext Regeneration -/

/-- **Exponential ElGamal ciphertext regeneration preserves raw decryption** (`main.tex`,
`eq:exponential_elgamal_neutral_2`): multiplying by an encryption of `0` leaves the decrypted value
unchanged. -/
theorem expElGamal_regen_decryptRaw (key : ElGamalKey) (m₁ r₁ r₂ : ℕ) :
    expElGamalDecryptRaw key.x
        (expElGamalEncrypt key.g key.publicKey m₁ r₁ *
          expElGamalEncrypt key.g key.publicKey 0 r₂) =
      expElGamalDecryptRaw key.x (expElGamalEncrypt key.g key.publicKey m₁ r₁) := by
  rw [expElGamal_add_homomorphic, Nat.add_zero, expElGamal_decryptRaw_encrypt,
    expElGamal_decryptRaw_encrypt]

/-- **Exponential ElGamal ciphertext regeneration preserves bounded decryption** (`main.tex`,
`eq:exponential_elgamal_neutral_2`). -/
theorem expElGamal_regen_decrypt (key : ElGamalKey) (bound m₁ r₁ r₂ : ℕ) :
    expElGamalDecrypt key.g bound key.x
        (expElGamalEncrypt key.g key.publicKey m₁ r₁ *
          expElGamalEncrypt key.g key.publicKey 0 r₂) =
      expElGamalDecrypt key.g bound key.x (expElGamalEncrypt key.g key.publicKey m₁ r₁) := by
  simp only [expElGamalDecrypt, expElGamal_regen_decryptRaw]

/-- **Sharp characterization of Exponential ElGamal ciphertext regeneration** (clarifying
`main.tex`, `eq:exponential_elgamal_neutral_1`): multiplying by `ε(0, r₂)` changes the ciphertext
if and only if `key.g ^ r₂ ≠ 1` (equivalently `¬ orderOf key.g ∣ r₂`). -/
theorem expElGamal_regen_ne_iff (key : ElGamalKey) (m₁ r₁ r₂ : ℕ) :
    expElGamalEncrypt key.g key.publicKey m₁ r₁ * expElGamalEncrypt key.g key.publicKey 0 r₂ ≠
      expElGamalEncrypt key.g key.publicKey m₁ r₁ ↔ key.g ^ r₂ ≠ 1 := by
  rw [expElGamal_add_homomorphic, Nat.add_zero]
  constructor
  · intro hne hgr2
    apply hne
    have hhr2 : key.publicKey ^ r₂ = 1 := by
      rw [ElGamalKey.publicKey, ← pow_mul, mul_comm, pow_mul, hgr2, one_pow]
    ext
    · simp only [expElGamalEncrypt, pow_add, hgr2, mul_one]
    · simp only [expElGamalEncrypt, pow_add, hhr2, mul_one]
  · intro hne heq
    have hfst : key.g ^ (r₁ + r₂) = key.g ^ r₁ := congrArg Prod.fst heq
    rw [pow_add] at hfst
    have hgr1 : key.g ^ r₁ ≠ 0 := pow_ne_zero r₁ key.hg
    exact hne (mul_left_cancel₀ hgr1 (by simpa only [mul_one] using hfst))

/-- Equivalent divisibility criterion for Exponential ElGamal ciphertext regeneration. -/
theorem expElGamal_regen_ne_iff_not_dvd (key : ElGamalKey) (m₁ r₁ r₂ : ℕ) :
    expElGamalEncrypt key.g key.publicKey m₁ r₁ * expElGamalEncrypt key.g key.publicKey 0 r₂ ≠
      expElGamalEncrypt key.g key.publicKey m₁ r₁ ↔ ¬ orderOf key.g ∣ r₂ := by
  rw [expElGamal_regen_ne_iff, not_iff_not, orderOf_dvd_iff_pow_eq_one]

/-! ### Section 2.3.2: Exponential ElGamal Scalar Multiplication -/

/-- **Exponential ElGamal scalar multiplication** (`main.tex`,
`eq:exponential_elgamal_scalar_1`–`eq:exponential_elgamal_scalar_3`): raising a ciphertext to the
`k`-th power encrypts `m₁ * k` with randomness `r₁ * k`. -/
theorem expElGamal_scalar_mul {p : ℕ} (g h : ZMod p) (m₁ r₁ k : ℕ) :
    (expElGamalEncrypt g h m₁ r₁) ^ k = expElGamalEncrypt g h (m₁ * k) (r₁ * k) := by
  induction k with
  | zero =>
    ext <;> simp only [pow_zero, expElGamalEncrypt, Prod.fst_one, Prod.snd_one, mul_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, ih, expElGamal_add_homomorphic, Nat.mul_succ, Nat.mul_succ]

/-- **Exponential ElGamal scalar multiplication under raw decryption** (`main.tex`, L384). -/
theorem expElGamal_decryptRaw_scalar_mul (key : ElGamalKey) (m₁ r₁ k : ℕ) :
    expElGamalDecryptRaw key.x ((expElGamalEncrypt key.g key.publicKey m₁ r₁) ^ k) =
      key.g ^ (m₁ * k) := by
  rw [expElGamal_scalar_mul, expElGamal_decryptRaw_encrypt]

/-- **Exponential ElGamal scalar multiplication under bounded decryption** (`main.tex`, L384). -/
theorem expElGamal_decrypt_scalar_mul (key : ElGamalKey) {bound m₁ k : ℕ} (r₁ : ℕ)
    (hmb : m₁ * k < bound) (hmo : m₁ * k < orderOf key.g) :
    expElGamalDecrypt key.g bound key.x ((expElGamalEncrypt key.g key.publicKey m₁ r₁) ^ k) =
      some (m₁ * k) := by
  rw [expElGamal_scalar_mul]
  exact expElGamal_decrypt_encrypt key (r₁ * k) hmb hmo

/-! ### Non-vacuity, Counterexamples, and Negative Homomorphism Claims -/

/-- Concrete non-degenerate ElGamal key (`p = 23`, primitive root `g = 5` of order `22`,
secret exponent `x = 6`). -/
def elGamalSampleKey : ElGamalKey where
  p := 23
  hp := by decide
  g := 5
  x := 6
  hg := by decide

/-- Non-vacuity witness for both multiplicative and exponential ElGamal on `elGamalSampleKey`. -/
theorem elGamal_nonvacuity :
    ∃ key : ElGamalKey, 5 < key.p ∧
      elGamalDecrypt key.x
        (elGamalEncrypt key.g key.publicKey 3 4 * elGamalEncrypt key.g key.publicKey 7 5) = 21 ∧
      expElGamalDecryptRaw key.x
        (expElGamalEncrypt key.g key.publicKey 3 4 * expElGamalEncrypt key.g key.publicKey 7 5) =
        key.g ^ 10 ∧
      expElGamalEncrypt key.g key.publicKey 3 4 * expElGamalEncrypt key.g key.publicKey 0 5 ≠
        expElGamalEncrypt key.g key.publicKey 3 4 := by
  refine ⟨elGamalSampleKey, by decide, ?_, ?_, ?_⟩
  · rw [elGamal_decrypt_mul_homomorphic]
    decide
  · exact expElGamal_decryptRaw_add_homomorphic elGamalSampleKey 3 7 4 5
  · rw [expElGamal_regen_ne_iff]
    decide

/-- **Counterexample to unconditional `eq:exponential_elgamal_neutral_1`** (`main.tex:351`):
when `r₂ = 0` (or `r₂ = 22 = p - 1`), `ε(m₁, r₁) * ε(0, r₂) = ε(m₁, r₁)`. -/
theorem expElGamal_regen_counterexample :
    ∃ (key : ElGamalKey) (m₁ r₁ r₂ : ℕ), 0 < r₂ ∧
      expElGamalEncrypt key.g key.publicKey m₁ r₁ * expElGamalEncrypt key.g key.publicKey 0 r₂ =
        expElGamalEncrypt key.g key.publicKey m₁ r₁ := by
  refine ⟨elGamalSampleKey, 3, 4, 22, by decide, ?_⟩
  have hne := (expElGamal_regen_ne_iff elGamalSampleKey 3 4 22).not
  push Not at hne
  exact hne.mpr (by decide)

/-- **Multiplicative ElGamal is not additively homomorphic** (Table 1, `tab:algorithms`,
`main.tex:144`): decrypting the ciphertext product yields `m₁ * m₂ ≠ m₁ + m₂` in general. -/
theorem elGamal_not_additively_homomorphic :
    ∃ (key : ElGamalKey) (m₁ m₂ : ZMod key.p) (r₁ r₂ : ℕ),
      elGamalDecrypt key.x
        (elGamalEncrypt key.g key.publicKey m₁ r₁ * elGamalEncrypt key.g key.publicKey m₂ r₂) ≠
        m₁ + m₂ := by
  refine ⟨elGamalSampleKey, 2, 3, 4, 5, ?_⟩
  rw [elGamal_decrypt_mul_homomorphic]
  decide

/-- **Exponential ElGamal is not multiplicatively homomorphic** (`main.tex:334`, Table 1,
`tab:algorithms`, `main.tex:145`): decrypting the ciphertext product yields `g ^ (m₁ + m₂)`,
which differs from `g ^ (m₁ * m₂)` in general. -/
theorem expElGamal_not_multiplicatively_homomorphic :
    ∃ (key : ElGamalKey) (m₁ m₂ r₁ r₂ : ℕ),
      expElGamalDecryptRaw key.x
        (expElGamalEncrypt key.g key.publicKey m₁ r₁ *
          expElGamalEncrypt key.g key.publicKey m₂ r₂) ≠
        key.g ^ (m₁ * m₂) := by
  refine ⟨elGamalSampleKey, 2, 3, 4, 5, ?_⟩
  rw [expElGamal_decryptRaw_add_homomorphic]
  decide

end Papers.arxiv_2408_05219
