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

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.Data.ZMod.SquareModulus

/-!
# Okamoto–Uchiyama (`arXiv:2408.05219`, Section 2.7)

Formalizes the Okamoto–Uchiyama additively homomorphic cryptosystem from Section 2.7
(`sec:okamoto`, `eq:okamoto_generic`–`eq:okamoto_scalar_3`) and Table 1 (`tab:algorithms`) of
Serengil and Ozpinar (`arXiv:2408.05219`), reusing `Cslib.Crypto.Paillier.logOneAdd` and
`ZMod.one_add_natCast_pow`.

## Main definitions

* `Papers.arxiv_2408_05219.OkamotoUchiyamaKey`: distinct primes `p, q` with modulus
  `n = p ^ 2 * q`, unit generator `g ∈ (ZMod n)ˣ` satisfying `g ^ (p - 1) ≠ 1 (mod p ^ 2)`, and
  public parameter `h = g ^ n (mod n)`.
* `Papers.arxiv_2408_05219.okamotoUchiyamaEncrypt`: `ε(m, r) = (g ^ m * h ^ r) mod n`
  (`eq:okamoto_generic`).
* `Papers.arxiv_2408_05219.okamotoUchiyamaDecrypt`: Okamoto–Uchiyama decryption
  `L_p(c ^ (p - 1) mod p ^ 2) * L_p(g ^ (p - 1) mod p ^ 2)⁻¹` in `ZMod p`.

## Main results

* `Papers.arxiv_2408_05219.okamotoUchiyama_add_homomorphic`,
  `Papers.arxiv_2408_05219.okamotoUchiyama_decrypt_encrypt`,
  `Papers.arxiv_2408_05219.okamotoUchiyama_decrypt_add_homomorphic`: additive homomorphism and
  decryption correctness (`eq:okamoto_summary`).
* `Papers.arxiv_2408_05219.okamotoUchiyama_regen_decrypt`,
  `Papers.arxiv_2408_05219.okamotoUchiyama_regen_ne_iff`,
  `Papers.arxiv_2408_05219.okamotoUchiyama_regen_counterexample`: ciphertext regeneration
  (`eq:okamoto_neutral_1`–`eq:okamoto_neutral_2`) with sharp condition `h ^ r₂ ≠ 1` and
  counterexample at `r₂ = 0`.
* `Papers.arxiv_2408_05219.okamotoUchiyama_scalar_mul` and
  `Papers.arxiv_2408_05219.okamotoUchiyama_decrypt_scalar_mul`: scalar multiplication
  (`eq:okamoto_scalar_1`–`eq:okamoto_scalar_3`).
-/

public section

namespace Papers.arxiv_2408_05219

open Cslib.Crypto.Paillier

/-- Key parameters for the Okamoto–Uchiyama cryptosystem with modulus `n = p ^ 2 * q`. -/
@[ext] structure OkamotoUchiyamaKey where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hpq : p ≠ q
  /-- Unit generator `g ∈ (ZMod (p ^ 2 * q))ˣ`. -/
  g : (ZMod (p ^ 2 * q))ˣ
  /-- Non-degeneracy: `g ^ (p - 1) ≢ 1 (mod p ^ 2)`, so `g ^ (p - 1)` has order `p` mod `p ^ 2`. -/
  hg : (ZMod.castHom (dvd_mul_right (p ^ 2) q) (ZMod (p ^ 2)) g.val) ^ (p - 1) ≠ 1

namespace OkamotoUchiyamaKey

/-- Modulus `n = p ^ 2 * q`. -/
abbrev modulus (key : OkamotoUchiyamaKey) : ℕ := key.p ^ 2 * key.q

instance (key : OkamotoUchiyamaKey) : Fact key.p.Prime := ⟨key.hp⟩

instance (key : OkamotoUchiyamaKey) : NeZero key.p := ⟨key.hp.ne_zero⟩

instance (key : OkamotoUchiyamaKey) : NeZero (key.p ^ 2) := ⟨pow_ne_zero 2 key.hp.ne_zero⟩

/-- Public parameter `h = g ^ n` in `(ZMod n)ˣ`. -/
def publicH (key : OkamotoUchiyamaKey) : (ZMod key.modulus)ˣ :=
  key.g ^ key.modulus

/-- Reduction of `g ^ (p - 1)` modulo `p ^ 2`. -/
def gp (key : OkamotoUchiyamaKey) : ZMod (key.p ^ 2) :=
  (ZMod.castHom (dvd_mul_right (key.p ^ 2) key.q) (ZMod (key.p ^ 2)) key.g.val) ^ (key.p - 1)

end OkamotoUchiyamaKey

/-- Okamoto–Uchiyama encryption `ε(m, r) = (g ^ m * h ^ r) mod n`
(`main.tex`, `eq:okamoto_generic`). -/
def okamotoUchiyamaEncrypt (n : ℕ) (g h : ZMod n) (m r : ℕ) : ZMod n :=
  g ^ m * h ^ r

/-- Okamoto–Uchiyama decryption `L_p(c ^ (p - 1) mod p ^ 2) * L_p(g ^ (p - 1) mod p ^ 2)⁻¹` in
`ZMod p`. -/
def okamotoUchiyamaDecrypt (key : OkamotoUchiyamaKey) (c : ZMod key.modulus) : ZMod key.p :=
  let c2 : ZMod (key.p ^ 2) :=
    ZMod.castHom (dvd_mul_right (key.p ^ 2) key.q) (ZMod (key.p ^ 2)) c
  logOneAdd key.p (c2 ^ (key.p - 1)) * (logOneAdd key.p key.gp)⁻¹

/-- **Okamoto–Uchiyama additive homomorphism** (`main.tex`, `eq:okamoto_c1_times_c2`–
`eq:okamoto_summary`). -/
theorem okamotoUchiyama_add_homomorphic (n : ℕ) (g h : ZMod n) (m₁ m₂ r₁ r₂ : ℕ) :
    okamotoUchiyamaEncrypt n g h m₁ r₁ * okamotoUchiyamaEncrypt n g h m₂ r₂ =
      okamotoUchiyamaEncrypt n g h (m₁ + m₂) (r₁ + r₂) := by
  simp only [okamotoUchiyamaEncrypt, pow_add]
  ring

/-- **Okamoto–Uchiyama scalar multiplication** (`main.tex`, `eq:okamoto_scalar_1`–
`eq:okamoto_scalar_3`). -/
theorem okamotoUchiyama_scalar_mul (n : ℕ) (g h : ZMod n) (m₁ r₁ k : ℕ) :
    (okamotoUchiyamaEncrypt n g h m₁ r₁) ^ k =
      okamotoUchiyamaEncrypt n g h (m₁ * k) (r₁ * k) := by
  simp only [okamotoUchiyamaEncrypt, mul_pow, ← pow_mul]

/-- **Okamoto–Uchiyama decryption correctness**: for any plaintext `m : ℕ` and randomness `r : ℕ`,
`okamotoUchiyamaDecrypt` recovers `(m : ZMod key.p)`. -/
theorem okamotoUchiyama_decrypt_encrypt (key : OkamotoUchiyamaKey) (m r : ℕ) :
    okamotoUchiyamaDecrypt key (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m r) =
      (m : ZMod key.p) := by
  let castP2 : ZMod key.modulus →+* ZMod (key.p ^ 2) :=
    ZMod.castHom (dvd_mul_right (key.p ^ 2) key.q) (ZMod (key.p ^ 2))
  let castP : ZMod (key.p ^ 2) →+* ZMod key.p :=
    ZMod.castHom (dvd_pow_self key.p two_ne_zero) (ZMod key.p)
  let g2u : (ZMod (key.p ^ 2))ˣ :=
    ZMod.unitsMap (dvd_mul_right (key.p ^ 2) key.q) key.g
  have hg2u_val : (g2u : ZMod (key.p ^ 2)) = castP2 key.g.val := rfl
  -- Step 1: `(castP2 h) ^ (p - 1) = 1` in `ZMod (p ^ 2)` by Euler's theorem mod `p ^ 2`.
  have hh_pow : (castP2 key.publicH.val) ^ (key.p - 1) = 1 := by
    have htot : (key.p ^ 2).totient = key.p * (key.p - 1) := by
      simpa using Nat.totient_prime_pow key.hp (by decide : 0 < 2)
    have heuler : (g2u : ZMod (key.p ^ 2)) ^ (key.p * (key.p - 1)) = 1 := by
      have h := congrArg Units.val (ZMod.pow_totient g2u)
      simpa only [htot, Units.val_pow_eq_pow_val, Units.val_one] using h
    have hcast_h : castP2 key.publicH.val = (g2u : ZMod (key.p ^ 2)) ^ key.modulus := by
      rw [OkamotoUchiyamaKey.publicH, Units.val_pow_eq_pow_val, map_pow, hg2u_val]
    rw [hcast_h, ← pow_mul,
      show key.modulus * (key.p - 1) = key.p * (key.p - 1) * (key.p * key.q) by
        simp only [OkamotoUchiyamaKey.modulus]; ring,
      pow_mul, heuler, one_pow]
  -- Step 2: `key.gp = 1 + k * p` in `ZMod (p ^ 2)` with `(k : ZMod p) ≠ 0`.
  have hgp_mod_p : castP key.gp = 1 := by
    have hgu_p : IsUnit (castP (castP2 key.g.val)) :=
      (g2u.isUnit).map castP
    have hne0 : castP (castP2 key.g.val) ≠ 0 := hgu_p.ne_zero
    rw [OkamotoUchiyamaKey.gp, map_pow]
    exact ZMod.pow_card_sub_one_eq_one hne0
  have hgp_val_mod : key.gp.val % key.p = 1 := by
    have h1 : ((key.gp.val : ℕ) : ZMod key.p) = 1 := by
      simpa only [map_natCast, ZMod.natCast_zmod_val] using
        (by rw [← map_natCast castP, ZMod.natCast_zmod_val]; exact hgp_mod_p :
          (key.gp.val : ZMod key.p) = 1)
    have h2 : key.gp.val % key.p = 1 % key.p := by
      rw [← ZMod.val_natCast, h1, ZMod.val_one_eq_one_mod]
    simpa only [Nat.mod_eq_of_lt key.hp.one_lt] using h2
  set k := (key.gp.val - 1) / key.p
  have hgp_val_eq : key.gp.val = 1 + k * key.p := by
    have hdiv := Nat.mod_add_div key.gp.val key.p
    have hge1 : 1 ≤ key.gp.val := by
      have : 0 < key.gp.val % key.p := by omega
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at this
    have hsub : key.gp.val - 1 = key.p * (key.gp.val / key.p) := by omega
    have hk_eq : k = key.gp.val / key.p := by
      simp only [k, hsub, Nat.mul_div_cancel_left _ key.hp.pos]
    rw [hk_eq, mul_comm]
    omega
  have hgp_eq : key.gp = 1 + (k : ZMod (key.p ^ 2)) * key.p := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod (key.p ^ 2)) hgp_val_eq
    simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hcast
  have hk_ne_zero : (k : ZMod key.p) ≠ 0 := by
    intro hk0
    have hdvd : key.p ∣ k := (ZMod.natCast_eq_zero_iff k key.p).mp hk0
    obtain ⟨t, ht⟩ := hdvd
    have hgp1 : key.gp = 1 := by
      rw [hgp_eq, ht, Nat.cast_mul]
      calc 1 + (key.p : ZMod (key.p ^ 2)) * t * key.p
          = 1 + (key.p : ZMod (key.p ^ 2)) * key.p * t := by ring
        _ = 1 := by rw [ZMod.natCast_mul_self_eq_zero, zero_mul, add_zero]
    exact key.hg hgp1
  -- Step 3: `castP2(c) ^ (p - 1) = 1 + (m * k) * p` in `ZMod (p ^ 2)`.
  have hcpow : (castP2 (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m r)) ^ (key.p - 1) =
      1 + ((m * k : ℕ) : ZMod (key.p ^ 2)) * key.p := by
    rw [okamotoUchiyamaEncrypt, map_mul, map_pow, map_pow, mul_pow,
      ← pow_mul (castP2 key.g.val), mul_comm m (key.p - 1), pow_mul,
      ← pow_mul (castP2 key.publicH.val), mul_comm r (key.p - 1), pow_mul,
      hh_pow, one_pow, mul_one]
    change key.gp ^ m = 1 + ((m * k : ℕ) : ZMod (key.p ^ 2)) * key.p
    rw [hgp_eq, ← ZMod.one_add_natCast_pow, ← pow_mul, mul_comm k m, ZMod.one_add_natCast_pow]
  -- Step 4: apply `logOneAdd key.p` and cancel `(k : ZMod key.p)`.
  change logOneAdd key.p
      ((castP2 (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m r)) ^ (key.p - 1)) *
      (logOneAdd key.p key.gp)⁻¹ = (m : ZMod key.p)
  rw [hcpow, hgp_eq, logOneAdd_one_add_natCast_mul key.hp.one_lt,
    logOneAdd_one_add_natCast_mul key.hp.one_lt, Nat.cast_mul, mul_assoc,
    mul_inv_cancel₀ hk_ne_zero, mul_one]

/-- **Okamoto–Uchiyama homomorphic addition under decryption** (`main.tex`, `eq:okamoto_summary`).
-/
theorem okamotoUchiyama_decrypt_add_homomorphic (key : OkamotoUchiyamaKey) (m₁ m₂ r₁ r₂ : ℕ) :
    okamotoUchiyamaDecrypt key
        (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁ *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₂ r₂) =
      ((m₁ + m₂ : ℕ) : ZMod key.p) := by
  rw [okamotoUchiyama_add_homomorphic, okamotoUchiyama_decrypt_encrypt]

/-- **Okamoto–Uchiyama scalar multiplication under decryption** (`main.tex`,
`eq:okamoto_scalar_3`, L766). -/
theorem okamotoUchiyama_decrypt_scalar_mul (key : OkamotoUchiyamaKey) (m₁ r₁ k : ℕ) :
    okamotoUchiyamaDecrypt key
        ((okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁) ^ k) =
      ((m₁ * k : ℕ) : ZMod key.p) := by
  rw [okamotoUchiyama_scalar_mul, okamotoUchiyama_decrypt_encrypt]

/-- **Okamoto–Uchiyama ciphertext regeneration preserves decryption** (`main.tex`,
`eq:okamoto_neutral_2`). -/
theorem okamotoUchiyama_regen_decrypt (key : OkamotoUchiyamaKey) (m₁ r₁ r₂ : ℕ) :
    okamotoUchiyamaDecrypt key
        (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁ *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH 0 r₂) =
      okamotoUchiyamaDecrypt key
        (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁) := by
  rw [okamotoUchiyama_decrypt_add_homomorphic, Nat.add_zero, okamotoUchiyama_decrypt_encrypt]

/-- **Sharp characterization of Okamoto–Uchiyama ciphertext regeneration** (clarifying `main.tex`,
`eq:okamoto_neutral_1`): for units `g, h`, multiplying by `ε(0, r₂)` changes the ciphertext if
and only if `h ^ r₂ ≠ 1` modulo `n`. -/
theorem okamotoUchiyama_regen_ne_iff (n : ℕ) (g h : (ZMod n)ˣ) (m₁ r₁ r₂ : ℕ) :
    okamotoUchiyamaEncrypt n g h m₁ r₁ * okamotoUchiyamaEncrypt n g h 0 r₂ ≠
        okamotoUchiyamaEncrypt n g h m₁ r₁ ↔
      (h : ZMod n) ^ r₂ ≠ 1 := by
  have hc_unit : IsUnit (okamotoUchiyamaEncrypt n g h m₁ r₁) :=
    (g.isUnit.pow m₁).mul (h.isUnit.pow r₁)
  have hzero : okamotoUchiyamaEncrypt n g h 0 r₂ = (h : ZMod n) ^ r₂ := by
    simp only [okamotoUchiyamaEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-! ### Non-vacuity, Counterexample, and Non-multiplicativity -/

/-- Concrete non-degenerate Okamoto–Uchiyama key (`p = 5`, `q = 7`, `n = 175`, `g = 2`,
where `2 ^ 4 = 16 ≠ 1 (mod 25)`). -/
def okamotoSampleKey : OkamotoUchiyamaKey where
  p := 5
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  g := ZMod.unitOfCoprime 2 (by decide)
  hg := by decide

/-- Non-vacuity witness for Okamoto–Uchiyama encryption, decryption, additive homomorphism,
ciphertext regeneration, and scalar multiplication on `okamotoSampleKey`. -/
theorem okamotoUchiyama_nonvacuity :
    ∃ key : OkamotoUchiyamaKey, 3 < key.p ∧
      okamotoUchiyamaDecrypt key
        (okamotoUchiyamaEncrypt key.modulus key.g key.publicH 1 3 *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH 2 4) = 3 ∧
      okamotoUchiyamaEncrypt key.modulus key.g key.publicH 1 3 *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH 0 1 ≠
        okamotoUchiyamaEncrypt key.modulus key.g key.publicH 1 3 := by
  refine ⟨okamotoSampleKey, by decide, ?_, ?_⟩
  · rw [okamotoUchiyama_decrypt_add_homomorphic]
    decide
  · rw [okamotoUchiyama_regen_ne_iff]
    decide

/-- **Counterexample to unconditional `eq:okamoto_neutral_1`** (`main.tex:733`): when `r₂ = 0`,
`ε(m₁, r₁) * ε(0, 0) = ε(m₁, r₁)`. -/
theorem okamotoUchiyama_regen_counterexample :
    ∃ (key : OkamotoUchiyamaKey) (m₁ r₁ r₂ : ℕ),
      okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁ *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH 0 r₂ =
        okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁ := by
  refine ⟨okamotoSampleKey, 1, 3, 0, ?_⟩
  have h := (okamotoUchiyama_regen_ne_iff okamotoSampleKey.modulus okamotoSampleKey.g
    okamotoSampleKey.publicH 1 3 0).not
  push Not at h
  exact h.mpr (by simp)

/-- **Okamoto–Uchiyama is not multiplicatively homomorphic** (Table 1, `tab:algorithms`,
`main.tex:149`): decrypting the product of encryptions of `2` and `3` gives `0 = 2 + 3 (mod 5)`,
not `1 = 2 * 3 (mod 5)`. -/
theorem okamotoUchiyama_not_multiplicatively_homomorphic :
    ∃ (key : OkamotoUchiyamaKey) (m₁ m₂ r₁ r₂ : ℕ),
      okamotoUchiyamaDecrypt key
        (okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₁ r₁ *
          okamotoUchiyamaEncrypt key.modulus key.g key.publicH m₂ r₂) ≠
        ((m₁ * m₂ : ℕ) : ZMod key.p) := by
  refine ⟨okamotoSampleKey, 2, 3, 1, 2, ?_⟩
  rw [okamotoUchiyama_decrypt_add_homomorphic]
  decide

end Papers.arxiv_2408_05219
