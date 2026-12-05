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

public import CslibFrontier.Crypto.Computational.GoldwasserMicali

/-!
# Goldwasser–Micali XOR Homomorphism (`arXiv:2408.05219`, Section 2.8)

Formalizes the Goldwasser–Micali cryptosystem from Section 2.8 (`sec:goldwasser`,
`eq:goldwasser_generic`–`eq:goldwasser_summary`) and Table 1 (`tab:algorithms`) of Serengil and
Ozpinar (`arXiv:2408.05219`), reusing `Cslib.Crypto.GoldwasserMicali` (`KeyDesc`, `ciphertext`,
`decryptNat`, `mulCiphertextsNat`, `KeyDesc.decryptNat_ciphertext`,
`mulCiphertextsNat_ciphertext`).

## Formalization Note (Section 2.8, `eq:golwasser_m1_plus_m2_encrypted` and `eq:goldwasser_summary`)

In `main.tex:814-823`, Equations `eq:golwasser_m1_plus_m2_encrypted` and `eq:goldwasser_summary`
write `ε(b₁, r₁) * ε(b₂, r₂) = ε(b₁ ⊕ b₂, r₁ * r₂)`. When `b₁ = b₂ = 1`, the left-hand side is
`(r₁ * r₂) ^ 2 * x ^ 2 = (r₁ * r₂ * x) ^ 2 (mod n)`, whereas the right-hand side is
`(r₁ * r₂) ^ 2 (mod n)`. These are unequal whenever `x ^ 2 ≢ 1 (mod n)` (witnessed on the genuine
Goldwasser–Micali key `p = 3, q = 5, n = 15, x = 2`, where `4 ≠ 1`). The sharp ciphertext-level
identity multiplies the randomness by `x` when `b₁ = b₂ = true`
(`Cslib.Crypto.GoldwasserMicali.mulCiphertextsNat_ciphertext`), and under decryption the XOR
homomorphism `D(ε(b₁, r₁) * ε(b₂, r₂) mod n) = b₁ ⊕ b₂` holds unconditionally for all coprime
randomness `r₁, r₂`.

## Main definitions

* `Papers.arxiv_2408_05219.gmEncrypt`, `Papers.arxiv_2408_05219.gmDecrypt`,
  `Papers.arxiv_2408_05219.gmMulCiphertext`: thin `abbrev`s wrapping
  `Cslib.Crypto.GoldwasserMicali.{ciphertext, decryptNat, mulCiphertextsNat}`.

## Main results

* `Papers.arxiv_2408_05219.gm_encrypt_eq_sq_mul_pow`: equivalence with `eq:goldwasser_generic`
  `r ^ 2 * x ^ b mod n`.
* `Papers.arxiv_2408_05219.gm_mul_intermediate`: `eq:golwasser_c1_times_c2_reorganized_2`.
* `Papers.arxiv_2408_05219.gm_summary_counterexample` and
  `Papers.arxiv_2408_05219.gm_summary_true_true_eq_iff`: disproof of literal
  `eq:goldwasser_summary` on a valid `Cslib.Crypto.GoldwasserMicali.KeyDesc` (`n = 15, x = 2`).
* `Papers.arxiv_2408_05219.gm_mul_homomorphic_repaired` and
  `Papers.arxiv_2408_05219.gm_decrypt_xor_homomorphic`: repaired ciphertext identity and exact
  XOR homomorphism under decryption.
-/

public section

namespace Papers.arxiv_2408_05219

open Cslib.Crypto Cslib.Crypto.GoldwasserMicali

/-- Goldwasser–Micali encryption `ε(b, r) = r ^ 2 * x ^ b mod n` (`main.tex`,
`eq:goldwasser_generic`), directly reusing `Cslib.Crypto.GoldwasserMicali.ciphertext`. -/
abbrev gmEncrypt (n x : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  GoldwasserMicali.ciphertext n x b r

/-- Goldwasser–Micali decryption returning `false` on quadratic residues and `true` on
nonresidues, directly reusing `Cslib.Crypto.GoldwasserMicali.decryptNat`. -/
abbrev gmDecrypt (p q c : ℕ) : Bool :=
  GoldwasserMicali.decryptNat p q c

/-- Homomorphic ciphertext multiplication modulo `n`, directly reusing
`Cslib.Crypto.GoldwasserMicali.mulCiphertextsNat`. -/
abbrev gmMulCiphertext (n c₁ c₂ : ℕ) : ℕ :=
  GoldwasserMicali.mulCiphertextsNat n c₁ c₂

/-- Equivalence between `gmEncrypt` and the paper's formula `(r ^ 2 * x ^ b) mod n`
(`main.tex`, `eq:goldwasser_generic`). -/
theorem gm_encrypt_eq_sq_mul_pow {n : ℕ} (hn : n ≠ 0) (x : ℕ) (b : Bool) (r : ℕ) :
    (gmEncrypt n x b r : ZMod n) = (r : ZMod n) ^ 2 * (x : ZMod n) ^ b.toNat := by
  rw [gmEncrypt, natCast_ciphertext hn]
  cases b <;> simp [mul_comm]

/-- **Intermediate product identity** (`main.tex`, `eq:golwasser_c1_times_c2_reorganized_2`,
L808): `ε(b₁, r₁) * ε(b₂, r₂) = (r₁ * r₂) ^ 2 * x ^ (b₁ + b₂) (mod n)`. -/
theorem gm_mul_intermediate {n : ℕ} (hn : n ≠ 0) (x : ℕ) (b₁ b₂ : Bool) (r₁ r₂ : ℕ) :
    (gmMulCiphertext n (gmEncrypt n x b₁ r₁) (gmEncrypt n x b₂ r₂) : ZMod n) =
      ((r₁ * r₂ : ℕ) : ZMod n) ^ 2 * (x : ZMod n) ^ (b₁.toNat + b₂.toNat) := by
  rw [gmMulCiphertext, mulCiphertextsNat, ZMod.natCast_mod, Nat.cast_mul,
    gm_encrypt_eq_sq_mul_pow hn, gm_encrypt_eq_sq_mul_pow hn, Nat.cast_mul, mul_pow, pow_add]
  ring

/-- **Repaired Goldwasser–Micali ciphertext-level XOR homomorphism** (sharpening `main.tex`,
`eq:goldwasser_summary`): multiplying encryptions of `b₁` and `b₂` equals the encryption of
`xor b₁ b₂` with combined randomness `(if b₁ && b₂ then x else 1) * r₁ * r₂`. -/
theorem gm_mul_homomorphic_repaired {n : ℕ} (hn : n ≠ 0) (x : ℕ) (b₁ b₂ : Bool) (r₁ r₂ : ℕ) :
    gmMulCiphertext n (gmEncrypt n x b₁ r₁) (gmEncrypt n x b₂ r₂) =
      gmEncrypt n x (xor b₁ b₂) ((if b₁ && b₂ then x else 1) * r₁ * r₂) :=
  mulCiphertextsNat_ciphertext hn x b₁ b₂ r₁ r₂

/-- **Goldwasser–Micali decryption correctness**: for any valid `KeyDesc` and `r` coprime to
`k.modulus`, decryption recovers `b`. -/
theorem gm_decrypt_encrypt (k : KeyDesc) {r : ℕ} (hr : r.Coprime k.modulus) (b : Bool) :
    gmDecrypt k.p k.q (gmEncrypt k.modulus k.z b r) = b :=
  k.decryptNat_ciphertext hr b

/-- **Goldwasser–Micali XOR homomorphism under decryption** (`main.tex`, Section 2.8): for any
valid `KeyDesc` and coprime `r₁, r₂`, multiplying ciphertexts decrypts to `xor b₁ b₂`. -/
theorem gm_decrypt_xor_homomorphic (k : KeyDesc) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime k.modulus) (hr₂ : r₂.Coprime k.modulus) (b₁ b₂ : Bool) :
    gmDecrypt k.p k.q (gmMulCiphertext k.modulus
        (gmEncrypt k.modulus k.z b₁ r₁) (gmEncrypt k.modulus k.z b₂ r₂)) =
      xor b₁ b₂ := by
  have hn : k.modulus ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one k.one_lt_modulus)
  rw [gm_mul_homomorphic_repaired hn]
  have hcond : (if b₁ && b₂ then k.z else 1).Coprime k.modulus := by
    cases b₁ <;> cases b₂
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _
    · exact k.coprime_z
  exact gm_decrypt_encrypt k (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcond hr₁) hr₂) _

/-- Exact characterization of when the literal ciphertext equality in `eq:goldwasser_summary`
(`main.tex:822`) holds at `b₁ = b₂ = true` for coprime randomness `r₁, r₂`: if and only if
`x ^ 2 = 1` in `ZMod n`. -/
theorem gm_summary_true_true_eq_iff {n : ℕ} (hn : n ≠ 0) (x : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime n) (hr₂ : r₂.Coprime n) :
    gmMulCiphertext n (gmEncrypt n x true r₁) (gmEncrypt n x true r₂) =
        gmEncrypt n x (xor true true) (r₁ * r₂) ↔
      (x : ZMod n) ^ 2 = 1 := by
  have hne : NeZero n := ⟨hn⟩
  have hlt1 : gmMulCiphertext n (gmEncrypt n x true r₁) (gmEncrypt n x true r₂) < n :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
  have hlt2 : gmEncrypt n x (xor true true) (r₁ * r₂) < n :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
  have hiff : gmMulCiphertext n (gmEncrypt n x true r₁) (gmEncrypt n x true r₂) =
        gmEncrypt n x (xor true true) (r₁ * r₂) ↔
      (gmMulCiphertext n (gmEncrypt n x true r₁) (gmEncrypt n x true r₂) : ZMod n) =
        (gmEncrypt n x (xor true true) (r₁ * r₂) : ZMod n) := by
    constructor
    · intro h
      rw [h]
    · intro h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ n).mp h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  rw [hiff, gm_mul_intermediate hn, gm_encrypt_eq_sq_mul_pow hn]
  simp only [Bool.toNat_true, Bool.xor_self, Bool.toNat_false, pow_zero, mul_one]
  have hr_unit : IsUnit (((r₁ * r₂ : ℕ) : ZMod n) ^ 2) :=
    ((ZMod.isUnit_iff_coprime (r₁ * r₂) n).mpr (Nat.Coprime.mul_left hr₁ hr₂)).pow 2
  constructor
  · intro h
    exact hr_unit.mul_left_cancel (by simpa only [mul_one] using h)
  · intro h
    rw [h, mul_one]

/-- Concrete non-degenerate Goldwasser–Micali key (`p = 3`, `q = 5`, `n = 15`, `z = 2`), where
`2` is a quadratic nonresidue modulo both `3` and `5` so `2 ∈ positiveNonresidues 3 5`. -/
def gmSampleKey : KeyDesc where
  p := 3
  q := 5
  prime_p := by decide
  prime_q := by decide
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide
  z := 2
  exists_posNonresidue := by
    have hno3 : ∀ x : ZMod 3, (2 : ZMod 3) ≠ x * x := by decide
    have hno5 : ∀ x : ZMod 5, (2 : ZMod 5) ≠ x * x := by decide
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨ZMod.unitOfCoprime 2 (by decide), ?_, by decide⟩
    rw [mem_positiveNonresidues_iff_unitsChineseRemainder 3 5 (by decide) (by decide) (by decide)]
    constructor
    · intro ⟨a, ha⟩
      have hval := congrArg Units.val ha
      have hcast : ((ZMod.unitsChineseRemainder (by decide : Nat.Coprime 3 5)
          (ZMod.unitOfCoprime 2 (by decide))).1 : ZMod 3) = (2 : ZMod 3) := by
        rw [ZMod.coe_unitsChineseRemainder_fst, ZMod.coe_unitOfCoprime]
        rfl
      rw [hcast] at hval
      exact hno3 a.val hval
    · intro ⟨a, ha⟩
      have hval := congrArg Units.val ha
      have hcast : ((ZMod.unitsChineseRemainder (by decide : Nat.Coprime 3 5)
          (ZMod.unitOfCoprime 2 (by decide))).2 : ZMod 5) = (2 : ZMod 5) := by
        rw [ZMod.coe_unitsChineseRemainder_snd, ZMod.coe_unitOfCoprime]
        rfl
      rw [hcast] at hval
      exact hno5 a.val hval

/-- **Counterexample to literal `eq:golwasser_m1_plus_m2_encrypted` and `eq:goldwasser_summary`**
(`main.tex:815,822`): on the valid Goldwasser–Micali key `gmSampleKey` (`n = 15, x = 2`),
encrypting `b₁ = b₂ = true` with `r₁ = r₂ = 1` gives `ε(1, 1) * ε(1, 1) mod 15 = 4 ≠ 1 = ε(0, 1)`.
-/
theorem gm_summary_counterexample :
    ∃ (k : KeyDesc) (b₁ b₂ : Bool) (r₁ r₂ : ℕ),
      r₁.Coprime k.modulus ∧ r₂.Coprime k.modulus ∧
      gmMulCiphertext k.modulus (gmEncrypt k.modulus k.z b₁ r₁) (gmEncrypt k.modulus k.z b₂ r₂) ≠
        gmEncrypt k.modulus k.z (xor b₁ b₂) (r₁ * r₂) := by
  refine ⟨gmSampleKey, true, true, 1, 1, by decide, by decide, ?_⟩
  exact (gm_summary_true_true_eq_iff (n := gmSampleKey.modulus) (by decide) gmSampleKey.z
    (r₁ := 1) (r₂ := 1) (by decide) (by decide)).not.mpr (by decide)

/-- Non-vacuity witness for Goldwasser–Micali encryption, decryption, and XOR homomorphism on
`gmSampleKey` (`n = 15, x = 2`). -/
theorem gm_nonvacuity :
    ∃ k : KeyDesc, 1 < k.modulus ∧
      gmDecrypt k.p k.q (gmMulCiphertext k.modulus
        (gmEncrypt k.modulus k.z true 2) (gmEncrypt k.modulus k.z true 4)) = false ∧
      gmDecrypt k.p k.q (gmMulCiphertext k.modulus
        (gmEncrypt k.modulus k.z true 2) (gmEncrypt k.modulus k.z false 4)) = true := by
  refine ⟨gmSampleKey, by decide, ?_, ?_⟩
  · simpa using gm_decrypt_xor_homomorphic gmSampleKey (r₁ := 2) (r₂ := 4)
      (by decide) (by decide) true true
  · simpa using gm_decrypt_xor_homomorphic gmSampleKey (r₁ := 2) (r₂ := 4)
      (by decide) (by decide) true false

/-- **Goldwasser–Micali is neither additively nor multiplicatively homomorphic** on bits
(Table 1, `tab:algorithms`, `main.tex:143`): on `gmSampleKey`, multiplying encryptions of `true`
and `true` decrypts to `false = xor true true ≠ true = (true && true)`. -/
theorem gm_not_and_homomorphic :
    ∃ (k : KeyDesc) (b₁ b₂ : Bool) (r₁ r₂ : ℕ),
      r₁.Coprime k.modulus ∧ r₂.Coprime k.modulus ∧
      gmDecrypt k.p k.q (gmMulCiphertext k.modulus
        (gmEncrypt k.modulus k.z b₁ r₁) (gmEncrypt k.modulus k.z b₂ r₂)) ≠ (b₁ && b₂) := by
  refine ⟨gmSampleKey, true, true, 1, 1, by decide, by decide, ?_⟩
  rw [gm_decrypt_xor_homomorphic gmSampleKey (by decide) (by decide)]
  decide

end Papers.arxiv_2408_05219
