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

public import CslibFrontier.Crypto.Computational.RSATrapdoor
import CslibFrontier.Crypto.Computational.RSAAttacks

/-!
# RSA Multiplicative Homomorphism (`arXiv:2408.05219`, Section 2.1)

Formalizes the RSA encryption formula, decryption correctness, multiplicative homomorphic
property, and non-additivity from Section 2.1 (`sec:rsa`, `eq:rsa_generic`–`eq:rsa_summary`) and
Table 1 (`tab:algorithms`) of Serengil and Ozpinar (`arXiv:2408.05219`), directly reusing
`Cslib.Crypto.RSADesc`, `Cslib.Crypto.rsaEval`, `Cslib.Crypto.rsaInvert`,
`Cslib.Crypto.rsaEval_mul`, and `Cslib.Crypto.rsaInvert_rsaEval_mul`.

## Main definitions

* `Papers.arxiv_2408_05219.rsaEncrypt`: textbook RSA encryption `m ↦ m ^ e mod n`
  (`eq:rsa_generic`), defined via `Cslib.Crypto.rsaEval`.
* `Papers.arxiv_2408_05219.rsaDecrypt`: textbook RSA decryption `c ↦ c ^ d mod n`, defined via
  `Cslib.Crypto.rsaInvert`.
* `Papers.arxiv_2408_05219.rsaMulCiphertext`: homomorphic ciphertext multiplication modulo `n`.

## Main results

* `Papers.arxiv_2408_05219.rsa_mul_homomorphic`: `ε(m₁ * m₂) = ε(m₁) * ε(m₂) mod n`
  (`eq:rsa_c1_times_c2`–`eq:rsa_summary`).
* `Papers.arxiv_2408_05219.rsa_decrypt_encrypt`: correctness of RSA decryption for `m < n`.
* `Papers.arxiv_2408_05219.rsa_decrypt_mul_homomorphic`: multiplying two RSA ciphertexts
  decrypts to `(m₁ * m₂) mod n`.
* `Papers.arxiv_2408_05219.rsa_not_additively_homomorphic`: RSA is not additively homomorphic
  (Table 1, `tab:algorithms`), witnessed on a concrete non-degenerate `Cslib.Crypto.RSADesc`.
-/

public section

namespace Papers.arxiv_2408_05219

open Cslib.Crypto

/-- Textbook RSA encryption `ε(m) = m ^ e mod n` (`main.tex`, `eq:rsa_generic`). -/
abbrev rsaEncrypt (n e m : ℕ) : ℕ := rsaEval n e m

/-- Textbook RSA decryption `D(c) = c ^ d mod n`. -/
abbrev rsaDecrypt (n d c : ℕ) : ℕ := rsaInvert n d c

/-- Homomorphic multiplication of two RSA ciphertexts modulo `n`. -/
@[expose] def rsaMulCiphertext (n c₁ c₂ : ℕ) : ℕ := c₁ * c₂ % n

/-- **RSA multiplicative homomorphism** (`main.tex`, `eq:rsa_c1_times_c2`–`eq:rsa_summary`):
encrypting `m₁ * m₂` equals the product of the encryptions modulo `n`. -/
theorem rsa_mul_homomorphic (n e m₁ m₂ : ℕ) :
    rsaEncrypt n e (m₁ * m₂) = rsaMulCiphertext n (rsaEncrypt n e m₁) (rsaEncrypt n e m₂) :=
  rsaEval_mul n e m₁ m₂

/-- **RSA decryption correctness**: for any valid `Cslib.Crypto.RSADesc` and `m < desc.modulus`,
decrypting `rsaEncrypt desc.modulus desc.e m` recovers `m`. -/
theorem rsa_decrypt_encrypt (desc : RSADesc) {m : ℕ} (hm : m < desc.modulus) :
    rsaDecrypt desc.modulus desc.d (rsaEncrypt desc.modulus desc.e m) = m :=
  rsaInvert_rsaEval desc hm

/-- **RSA homomorphic multiplication under decryption** (`main.tex`, `eq:rsa_summary`):
multiplying RSA encryptions of `m₁` and `m₂` modulo `n` decrypts to `(m₁ * m₂) mod n`. -/
theorem rsa_decrypt_mul_homomorphic (desc : RSADesc) (m₁ m₂ : ℕ) :
    rsaDecrypt desc.modulus desc.d
        (rsaMulCiphertext desc.modulus
          (rsaEncrypt desc.modulus desc.e m₁) (rsaEncrypt desc.modulus desc.e m₂)) =
      m₁ * m₂ % desc.modulus :=
  rsaInvert_rsaEval_mul desc m₁ m₂

/-- Concrete non-degenerate RSA key pair (`p = 5`, `q = 11`, `n = 55`, `e = 3`, `d = 27`). -/
def rsaSampleDesc : RSADesc where
  p := 5
  q := 11
  e := 3
  d := 27
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Non-vacuity witness for RSA encryption, decryption, and multiplicative homomorphism on
`rsaSampleDesc` (`n = 55`, `e = 3`, `d = 27`). -/
theorem rsa_nonvacuity :
    ∃ desc : RSADesc, 1 < desc.modulus ∧ 1 < desc.e ∧
      rsaDecrypt desc.modulus desc.d (rsaEncrypt desc.modulus desc.e 7) = 7 ∧
      rsaDecrypt desc.modulus desc.d
        (rsaMulCiphertext desc.modulus
          (rsaEncrypt desc.modulus desc.e 3) (rsaEncrypt desc.modulus desc.e 4)) = 12 := by
  refine ⟨rsaSampleDesc, by decide, by decide, ?_, ?_⟩
  · exact rsa_decrypt_encrypt rsaSampleDesc (by decide)
  · rw [rsa_decrypt_mul_homomorphic]
    decide

/-- **RSA is not additively homomorphic** (Table 1, `tab:algorithms`, `main.tex:142`): on the
non-degenerate key `rsaSampleDesc`, neither modular multiplication nor modular addition of
ciphertexts equals the encryption of `m₁ + m₂`. -/
theorem rsa_not_additively_homomorphic :
    ∃ (desc : RSADesc) (m₁ m₂ : ℕ), m₁ + m₂ < desc.modulus ∧
      rsaMulCiphertext desc.modulus
        (rsaEncrypt desc.modulus desc.e m₁) (rsaEncrypt desc.modulus desc.e m₂) ≠
        rsaEncrypt desc.modulus desc.e (m₁ + m₂) ∧
      (rsaEncrypt desc.modulus desc.e m₁ + rsaEncrypt desc.modulus desc.e m₂) % desc.modulus ≠
        rsaEncrypt desc.modulus desc.e (m₁ + m₂) :=
  ⟨rsaSampleDesc, 2, 3, by decide, by decide, by decide⟩

end Papers.arxiv_2408_05219
