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

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Foundations.Data.ZMod.SquareModulus
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Paillier and Damgård–Jurik (`arXiv:2408.05219`, Sections 2.5–2.6)

Formalizes the Paillier (Section 2.5, `sec:paillier`, `eq:paillier_generic`–`eq:paillier_scalar_3`)
and Damgård–Jurik (Section 2.6, `sec:damgard`, `eq:damgard_generic`–`eq:damgard_scalar_3`)
additively homomorphic cryptosystems from Serengil and Ozpinar (`arXiv:2408.05219`), reusing
`Cslib.Crypto.Paillier` (`ciphertext`, `decryptNat`, `decryptNat_eq`, `logOneAdd`, `unitsEquiv`,
`one_add_pow_mul_pow_pow_totient`).

## Main definitions

* `Papers.arxiv_2408_05219.PaillierKey`: RSA modulus `n = p * q` with `gcd(n, φ(n)) = 1`.
* `Papers.arxiv_2408_05219.paillierEncrypt`, `Papers.arxiv_2408_05219.paillierDecryptGeneral`:
  general-base Paillier encryption `g ^ m * r ^ n mod n ^ 2` (`eq:paillier_generic`) and decryption.
* `Papers.arxiv_2408_05219.DamgardJurikKey`: odd RSA modulus `n = p * q` with `gcd(n, φ(n)) = 1`
  and length parameter `s ≥ 1`.
* `Papers.arxiv_2408_05219.damgardJurikEncrypt`, `Papers.arxiv_2408_05219.damgardJurikLog`,
  `Papers.arxiv_2408_05219.damgardJurikDecrypt`: Damgård–Jurik encryption
  `g ^ m * r ^ (n ^ s) mod n ^ (s + 1)` (`eq:damgard_generic`) and full iterative decryption for
  arbitrary `s ≥ 1`.

## Main results

* `Papers.arxiv_2408_05219.paillier_add_homomorphic`,
  `Papers.arxiv_2408_05219.paillier_scalar_mul`,
  `Papers.arxiv_2408_05219.paillier_decrypt_cslib_add_homomorphic`,
  `Papers.arxiv_2408_05219.paillier_decrypt_general_encrypt`: Paillier additive homomorphism,
  scalar multiplication, and decryption correctness (`eq:paillier_summary`, `eq:paillier_scalar_3`).
* `Papers.arxiv_2408_05219.paillier_regen_ne_iff` and
  `Papers.arxiv_2408_05219.paillier_regen_counterexample`: sharp characterization and
  counterexample (`r₂ = 1`) for `eq:paillier_neutral_1`.
* `Papers.arxiv_2408_05219.damgardJurikEncrypt_one_eq_paillier`: Paillier is the `s = 1`
  specialization of Damgård–Jurik (`main.tex:571`).
* `Papers.arxiv_2408_05219.damgardJurik_add_homomorphic`,
  `Papers.arxiv_2408_05219.damgardJurik_scalar_mul`,
  `Papers.arxiv_2408_05219.damgardJurik_decrypt_encrypt`,
  `Papers.arxiv_2408_05219.damgardJurik_decrypt_add_homomorphic`,
  `Papers.arxiv_2408_05219.damgardJurik_decrypt_scalar_mul`: Damgård–Jurik additive
  homomorphism, scalar multiplication, and full decryption correctness for arbitrary `s ≥ 1`.
* `Papers.arxiv_2408_05219.damgardJurik_regen_ne_iff` and
  `Papers.arxiv_2408_05219.damgardJurik_regen_counterexample`: sharp characterization and
  counterexample (`r₂ = 1`) for `eq:damgard_neutral_1`.
-/

public section

namespace Papers.arxiv_2408_05219

open Cslib.Crypto.Paillier

/-! ### Section 2.5: Paillier Cryptosystem -/

/-- Key parameters for the Paillier cryptosystem: distinct primes `p, q` with
`gcd(p * q, φ(p * q)) = 1`. -/
@[ext] structure PaillierKey where
  /-- First prime factor. -/
  p : ℕ
  /-- Second prime factor. -/
  q : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hpq : p ≠ q
  /-- Coprimality `gcd(n, φ(n)) = 1` enabling Paillier decryption. -/
  hcop : (p * q).Coprime (p * q).totient

namespace PaillierKey

/-- The RSA modulus `n = p * q`. -/
abbrev modulus (key : PaillierKey) : ℕ := key.p * key.q

/-- `1 < key.modulus`. -/
theorem one_lt_modulus (key : PaillierKey) : 1 < key.modulus := by
  have hp2 : 2 ≤ key.p := key.hp.two_le
  have hq2 : 2 ≤ key.q := key.hq.two_le
  nlinarith

/-- `0 < key.modulus`. -/
theorem modulus_pos (key : PaillierKey) : 0 < key.modulus :=
  lt_trans Nat.zero_lt_one key.one_lt_modulus

instance (key : PaillierKey) : NeZero key.modulus := ⟨key.modulus_pos.ne'⟩

end PaillierKey

/-- General Paillier encryption `ε(m, r) = (g ^ m * r ^ n) mod n ^ 2`
(`main.tex`, `eq:paillier_generic`). -/
def paillierEncrypt (n : ℕ) (g : ZMod (n ^ 2)) (m : ℕ) (r : ZMod (n ^ 2)) : ZMod (n ^ 2) :=
  g ^ m * r ^ n

/-- For the standard generator `g = 1 + n`, `paillierEncrypt` matches
`Cslib.Crypto.Paillier.ciphertext`. -/
theorem paillierEncrypt_one_add_eq_cslib {n : ℕ} (hn : n ≠ 0) (m r : ℕ) :
    (Cslib.Crypto.Paillier.ciphertext n m r : ZMod (n ^ 2)) =
      paillierEncrypt n (1 + n) m r :=
  Cslib.Crypto.Paillier.natCast_ciphertext hn m r

/-- **Paillier additive homomorphism** (`main.tex`, `eq:paillier_c1_times_c2`–
`eq:paillier_summary`): multiplying ciphertexts modulo `n ^ 2` encrypts `m₁ + m₂` with randomness
`r₁ * r₂`. -/
theorem paillier_add_homomorphic (n : ℕ) (g : ZMod (n ^ 2)) (m₁ m₂ : ℕ) (r₁ r₂ : ZMod (n ^ 2)) :
    paillierEncrypt n g m₁ r₁ * paillierEncrypt n g m₂ r₂ =
      paillierEncrypt n g (m₁ + m₂) (r₁ * r₂) := by
  simp only [paillierEncrypt, pow_add, mul_pow]
  ring

/-- **Paillier scalar multiplication** (`main.tex`, `eq:paillier_scalar_1`–`eq:paillier_scalar_3`):
raising a ciphertext to the `k`-th power modulo `n ^ 2` encrypts `m₁ * k` with randomness
`r₁ ^ k`. -/
theorem paillier_scalar_mul (n : ℕ) (g : ZMod (n ^ 2)) (m₁ k : ℕ) (r₁ : ZMod (n ^ 2)) :
    (paillierEncrypt n g m₁ r₁) ^ k = paillierEncrypt n g (m₁ * k) (r₁ ^ k) := by
  simp only [paillierEncrypt, mul_pow, ← pow_mul, mul_comm n k]

/-- **Paillier decryption correctness (canonical generator `g = 1 + n`)**, directly via
`Cslib.Crypto.Paillier.decryptNat_eq`. -/
theorem paillier_decrypt_cslib_encrypt (key : PaillierKey) (m : ℕ) {r : ℕ}
    (hr : r.Coprime key.modulus) :
    Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext key.modulus m r) =
      m % key.modulus :=
  Cslib.Crypto.Paillier.decryptNat_eq key.one_lt_modulus key.hcop hr
    (Cslib.Crypto.Paillier.natCast_ciphertext key.modulus_pos.ne' m r)

/-- **Paillier homomorphic addition under decryption** (`main.tex`, `eq:paillier_summary`,
Algorithm 3). -/
theorem paillier_decrypt_cslib_add_homomorphic (key : PaillierKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) (hr₂ : r₂.Coprime key.modulus) :
    Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext key.modulus m₁ r₁ *
          Cslib.Crypto.Paillier.ciphertext key.modulus m₂ r₂ % key.modulus ^ 2) =
      (m₁ + m₂) % key.modulus := by
  apply Cslib.Crypto.Paillier.decryptNat_eq (m := m₁ + m₂) key.one_lt_modulus key.hcop
    (Nat.Coprime.mul_left hr₁ hr₂)
  rw [ZMod.natCast_mod, Nat.cast_mul, paillierEncrypt_one_add_eq_cslib key.modulus_pos.ne',
    paillierEncrypt_one_add_eq_cslib key.modulus_pos.ne', paillier_add_homomorphic]
  simp only [paillierEncrypt, Nat.cast_mul]

/-- **Paillier scalar multiplication under decryption** (`main.tex`, `eq:paillier_scalar_3`,
L564). -/
theorem paillier_decrypt_cslib_scalar_mul (key : PaillierKey) (m₁ k : ℕ) {r₁ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) :
    Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        ((Cslib.Crypto.Paillier.ciphertext key.modulus m₁ r₁) ^ k % key.modulus ^ 2) =
      (m₁ * k) % key.modulus := by
  apply Cslib.Crypto.Paillier.decryptNat_eq (m := m₁ * k) key.one_lt_modulus key.hcop
    (Nat.Coprime.pow_left k hr₁)
  rw [ZMod.natCast_mod, Nat.cast_pow, paillierEncrypt_one_add_eq_cslib key.modulus_pos.ne',
    paillier_scalar_mul]
  simp only [paillierEncrypt, Nat.cast_pow]

/-- General-base Paillier decryption `L(c ^ φ(n)) * L(g ^ φ(n))⁻¹` in `ZMod n`, where
`L = Cslib.Crypto.Paillier.logOneAdd n`. -/
def paillierDecryptGeneral (n : ℕ) (g c : ZMod (n ^ 2)) : ZMod n :=
  logOneAdd n (c ^ n.totient) * (logOneAdd n (g ^ n.totient))⁻¹

/-- **General-base Paillier decryption correctness**: for any unit generator `g` whose
`L(g ^ φ(n))` is invertible in `ZMod n` and any unit randomness `r`, `paillierDecryptGeneral`
recovers `m` in `ZMod n`. -/
theorem paillier_decrypt_general_encrypt (key : PaillierKey) (g r : (ZMod (key.modulus ^ 2))ˣ)
    (hg : IsUnit (logOneAdd key.modulus ((g : ZMod (key.modulus ^ 2)) ^ key.modulus.totient)))
    (m : ℕ) :
    paillierDecryptGeneral key.modulus g (paillierEncrypt key.modulus g m r) = m := by
  obtain ⟨⟨a, b⟩, hab⟩ := (unitsEquiv key.modulus key.hcop).surjective g
  have hgn : (g : ZMod (key.modulus ^ 2)) =
      (1 + key.modulus) ^ (Multiplicative.toAdd a).val *
        ((b : ZMod key.modulus).val : ZMod (key.modulus ^ 2)) ^ key.modulus := by
    have h := coe_unitsEquiv_ofAdd key.modulus key.hcop (Multiplicative.toAdd a) b
    simpa only [ofAdd_toAdd, hab] using h
  have hb_cop : (b : ZMod key.modulus).val.Coprime key.modulus := ZMod.val_coe_unit_coprime b
  have hgpow : (g : ZMod (key.modulus ^ 2)) ^ key.modulus.totient =
      1 + (((Multiplicative.toAdd a).val * key.modulus.totient : ℕ) : ZMod (key.modulus ^ 2)) *
        key.modulus := by
    rw [hgn]
    exact one_add_pow_mul_pow_pow_totient (Multiplicative.toAdd a).val hb_cop
  have hr_cop : (r : ZMod (key.modulus ^ 2)).val.Coprime key.modulus :=
    Nat.Coprime.coprime_dvd_right (dvd_pow_self key.modulus two_ne_zero)
      (ZMod.val_coe_unit_coprime r)
  have hrpow : ((r : ZMod (key.modulus ^ 2)) ^ key.modulus) ^ key.modulus.totient = 1 := by
    rw [← pow_mul, ← ZMod.natCast_zmod_val (r : ZMod (key.modulus ^ 2))]
    exact ZMod.natCast_pow_mul_totient hr_cop
  have hcpow : (paillierEncrypt key.modulus g m r) ^ key.modulus.totient =
      1 + ((m * ((Multiplicative.toAdd a).val * key.modulus.totient) : ℕ) :
        ZMod (key.modulus ^ 2)) * key.modulus := by
    rw [paillierEncrypt,
      mul_pow ((g : ZMod (key.modulus ^ 2)) ^ m) ((r : ZMod (key.modulus ^ 2)) ^ key.modulus),
      hrpow, mul_one, ← pow_mul (g : ZMod (key.modulus ^ 2)), mul_comm m, pow_mul, hgpow]
    have h1 : (1 + (((Multiplicative.toAdd a).val * key.modulus.totient : ℕ) :
          ZMod (key.modulus ^ 2)) * key.modulus) =
        (1 + (key.modulus : ZMod (key.modulus ^ 2))) ^
          ((Multiplicative.toAdd a).val * key.modulus.totient) := by
      rw [ZMod.one_add_natCast_pow]
    rw [h1, ← pow_mul, mul_comm _ m, ZMod.one_add_natCast_pow]
  rw [paillierDecryptGeneral, hcpow, hgpow,
    logOneAdd_one_add_natCast_mul key.one_lt_modulus,
    logOneAdd_one_add_natCast_mul key.one_lt_modulus]
  have hunit : IsUnit (((Multiplicative.toAdd a).val * key.modulus.totient : ℕ) :
      ZMod key.modulus) := by
    rwa [hgpow, logOneAdd_one_add_natCast_mul key.one_lt_modulus] at hg
  rw [Nat.cast_mul, mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- **Paillier ciphertext regeneration preserves decryption** (`main.tex`, `eq:paillier_neutral_2`).
-/
theorem paillier_regen_decrypt (key : PaillierKey) (m₁ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) (hr₂ : r₂.Coprime key.modulus) :
    Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext key.modulus m₁ r₁ *
          Cslib.Crypto.Paillier.ciphertext key.modulus 0 r₂ % key.modulus ^ 2) =
      Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext key.modulus m₁ r₁) := by
  rw [paillier_decrypt_cslib_add_homomorphic key m₁ 0 hr₁ hr₂, Nat.add_zero,
    paillier_decrypt_cslib_encrypt key m₁ hr₁]

/-- **Sharp characterization of Paillier ciphertext regeneration** (clarifying `main.tex`,
`eq:paillier_neutral_1`): for units `g, r₁, r₂`, multiplying by `ε(0, r₂)` changes the ciphertext
if and only if `r₂ ^ n ≠ 1` modulo `n ^ 2`. -/
theorem paillier_regen_ne_iff (n : ℕ) (g r₁ r₂ : (ZMod (n ^ 2))ˣ) (m₁ : ℕ) :
    paillierEncrypt n g m₁ r₁ * paillierEncrypt n g 0 r₂ ≠ paillierEncrypt n g m₁ r₁ ↔
      (r₂ : ZMod (n ^ 2)) ^ n ≠ 1 := by
  have hc_unit : IsUnit (paillierEncrypt n g m₁ r₁) :=
    (g.isUnit.pow m₁).mul (r₁.isUnit.pow n)
  have hzero : paillierEncrypt n g 0 r₂ = (r₂ : ZMod (n ^ 2)) ^ n := by
    simp only [paillierEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-- When `gcd(n, φ(n)) = 1`, `r₂ ^ n ≠ 1` in `ZMod (n ^ 2)` is equivalent to `r₂ ≠ 1` in
`ZMod n`. -/
theorem paillier_regen_ne_iff_mod_modulus (key : PaillierKey)
    (g r₁ r₂ : (ZMod (key.modulus ^ 2))ˣ) (m₁ : ℕ) :
    paillierEncrypt key.modulus g m₁ r₁ * paillierEncrypt key.modulus g 0 r₂ ≠
        paillierEncrypt key.modulus g m₁ r₁ ↔
      ZMod.unitsMap (dvd_pow_self key.modulus two_ne_zero) r₂ ≠ 1 := by
  rw [paillier_regen_ne_iff, not_iff_not]
  have hpow : powSelfHom key.modulus (ZMod.unitsMap (dvd_pow_self key.modulus two_ne_zero) r₂) =
      r₂ ^ key.modulus :=
    powSelfHom_unitsMap key.modulus r₂
  constructor
  · intro h1
    have hu1 : r₂ ^ key.modulus = 1 := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h1)
    rw [← hpow] at hu1
    have hinj := (bijective_coprod key.modulus key.hcop).injective
    have heq : ((oneAddPowHom key.modulus).coprod (powSelfHom key.modulus)) (1,
        ZMod.unitsMap (dvd_pow_self key.modulus two_ne_zero) r₂) =
        ((oneAddPowHom key.modulus).coprod (powSelfHom key.modulus)) (1, 1) := by
      simp only [MonoidHom.coprod_apply, map_one, one_mul, hu1]
    exact congrArg Prod.snd (hinj heq)
  · intro h1
    have hu1 : r₂ ^ key.modulus = 1 := by
      rw [← hpow, h1, map_one]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu1

/-! ### Section 2.6: Damgård–Jurik Cryptosystem -/

/-- Key parameters for Damgård–Jurik: an odd RSA modulus `n = p * q` with `gcd(n, φ(n)) = 1`
and a positive length parameter `s ≥ 1`. -/
@[ext] structure DamgardJurikKey extends PaillierKey where
  /-- `p` is an odd prime (`2 < p`). -/
  hp2 : 2 < p
  /-- `q` is an odd prime (`2 < q`). -/
  hq2 : 2 < q
  /-- Length parameter `s ≥ 1` (ciphertext modulus is `n ^ (s + 1)`). -/
  s : ℕ
  /-- `s` is positive. -/
  hs : 0 < s

namespace DamgardJurikKey

/-- The modulus `n = p * q` is odd. -/
theorem odd_modulus (key : DamgardJurikKey) : Odd key.modulus := by
  have hp2 : 2 < key.p := key.hp2
  have hq2 : 2 < key.q := key.hq2
  exact (key.hp.odd_of_ne_two (by omega)).mul (key.hq.odd_of_ne_two (by omega))

instance (key : DamgardJurikKey) : NeZero (key.modulus ^ (key.s + 1)) :=
  ⟨pow_ne_zero _ key.modulus_pos.ne'⟩

instance (key : DamgardJurikKey) : NeZero (key.modulus ^ key.s) :=
  ⟨pow_ne_zero _ key.modulus_pos.ne'⟩

end DamgardJurikKey

/-- Damgård–Jurik encryption `ε(m, r) = (g ^ m * r ^ (n ^ s)) mod n ^ (s + 1)`
(`main.tex`, `eq:damgard_generic`). -/
def damgardJurikEncrypt (n s : ℕ) (g : ZMod (n ^ (s + 1))) (m : ℕ)
    (r : ZMod (n ^ (s + 1))) : ZMod (n ^ (s + 1)) :=
  g ^ m * r ^ (n ^ s)

/-- **Paillier is the `s = 1` specialization of Damgård–Jurik** (`main.tex:571`). -/
theorem damgardJurikEncrypt_one_eq_paillier (n : ℕ) (g : ZMod (n ^ 2)) (m : ℕ)
    (r : ZMod (n ^ 2)) :
    damgardJurikEncrypt n 1 g m r = paillierEncrypt n g m r := by
  simp only [damgardJurikEncrypt, paillierEncrypt, pow_one]

/-- **Damgård–Jurik additive homomorphism** (`main.tex`, `eq:damgard_c1_times_c2`–
`eq:damgard_summary`). -/
theorem damgardJurik_add_homomorphic (n s : ℕ) (g : ZMod (n ^ (s + 1))) (m₁ m₂ : ℕ)
    (r₁ r₂ : ZMod (n ^ (s + 1))) :
    damgardJurikEncrypt n s g m₁ r₁ * damgardJurikEncrypt n s g m₂ r₂ =
      damgardJurikEncrypt n s g (m₁ + m₂) (r₁ * r₂) := by
  simp only [damgardJurikEncrypt, pow_add, mul_pow]
  ring

/-- **Damgård–Jurik scalar multiplication** (`main.tex`, `eq:damgard_scalar_1`–
`eq:damgard_scalar_3`). -/
theorem damgardJurik_scalar_mul (n s : ℕ) (g : ZMod (n ^ (s + 1))) (m₁ k : ℕ)
    (r₁ : ZMod (n ^ (s + 1))) :
    (damgardJurikEncrypt n s g m₁ r₁) ^ k = damgardJurikEncrypt n s g (m₁ * k) (r₁ ^ k) := by
  simp only [damgardJurikEncrypt, mul_pow, ← pow_mul, mul_comm (n ^ s) k]

/-! #### Damgård–Jurik Iterative Decryption for Arbitrary `s ≥ 1` -/

private theorem totient_pow_succ (n s : ℕ) : (n ^ (s + 1)).totient = n ^ s * n.totient := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hkey := Nat.totient_gcd_mul_totient_mul (n ^ (s + 1)) n
    have hgcd : Nat.gcd (n ^ (s + 1)) n = n :=
      Nat.gcd_eq_right (dvd_pow_self n (Nat.succ_ne_zero s))
    rw [hgcd, ← pow_succ, ih] at hkey
    have hpos : 0 < n.totient := Nat.totient_pos.mpr hn
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hkey]; ring)

private theorem zmod_pow_mul_totient_eq_one {n s r : ℕ} (hr : r.Coprime n) :
    (r : ZMod (n ^ (s + 1))) ^ (n ^ s * n.totient) = 1 := by
  have hcop : r.Coprime (n ^ (s + 1)) := hr.pow_right (s + 1)
  have hunit := ZMod.pow_totient (ZMod.unitOfCoprime r hcop)
  rw [totient_pow_succ] at hunit
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
    congrArg Units.val hunit

private theorem one_add_pow_pow_odd {n : ℕ} (hn : Odd n) :
    ∀ j : ℕ, (1 + (n : ZMod (n ^ (j + 2)))) ^ (n ^ j) = 1 + (n : ZMod (n ^ (j + 2))) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := one_add_pow_pow_odd hn j
    have hdvd : ((n ^ (j + 2) : ℕ) : ℤ) ∣ ((1 + (n : ℤ)) ^ (n ^ j) - (1 + (n : ℤ) ^ (j + 1))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ih, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hbase : (1 + (n : ℤ)) ^ (n ^ j) = (n : ℤ) ^ (j + 1) * (1 + q * n) + 1 := by
      have hpow : ((n ^ (j + 2) : ℕ) : ℤ) = (n : ℤ) ^ (j + 1) * n := by
        rw [Nat.cast_pow, pow_succ]
      rw [hpow] at hq
      linear_combination hq
    have hpow_z : (((1 + (n : ℤ)) ^ (n ^ (j + 1)) : ℤ) : ZMod (n ^ (j + 3))) =
        (1 + (n : ZMod (n ^ (j + 3))) ^ (j + 2)) := by
      rw [pow_succ n j, pow_mul (1 + (n : ℤ)), hbase, add_pow]
      obtain ⟨t, rfl⟩ := hn
      rcases eq_or_ne t 0 with rfl | ht
      · have : Subsingleton (ZMod ((2 * 0 + 1) ^ (j + 3))) := by
          simpa using (inferInstance : Subsingleton (ZMod 1))
        exact Subsingleton.elim _ _
      · set N := 2 * t + 1
        set d : ZMod (N ^ (j + 3)) := (N : ZMod (N ^ (j + 3))) ^ (j + 1)
        set m : ZMod (N ^ (j + 3)) := 1 + (q : ZMod (N ^ (j + 3))) * N
        have hN_zero : (N : ZMod (N ^ (j + 3))) ^ (j + 3) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        have hge3 : 3 ≤ N := by omega
        have hsplit : ∀ k, (∑ r ∈ Finset.range (k + 3),
            ((m * d) ^ r * 1 ^ (N - r) * (N.choose r : ZMod (N ^ (j + 3))))) =
            1 + m * d * (N : ZMod (N ^ (j + 3))) +
              (m * d) ^ 2 * (N.choose 2 : ZMod (N ^ (j + 3))) +
              ∑ r ∈ Finset.range k,
                ((m * d) ^ (r + 3) * 1 ^ (N - (r + 3)) *
                  (N.choose (r + 3) : ZMod (N ^ (j + 3)))) := by
          intro k
          rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.zero_add, pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
            Nat.choose_one_right, pow_one]
          ring
        have hN3 : N + 1 = (N - 2) + 3 := by omega
        push_cast
        rw [hN3]
        change (∑ r ∈ Finset.range ((N - 2) + 3),
          ((d * m) ^ r * 1 ^ (N - r) * (N.choose r : ZMod (N ^ (j + 3))))) = _
        have hcomm : (fun r ↦ (d * m) ^ r * 1 ^ (N - r) * (N.choose r : ZMod (N ^ (j + 3)))) =
            (fun r ↦ (m * d) ^ r * 1 ^ (N - r) * (N.choose r : ZMod (N ^ (j + 3)))) := by
          funext r
          rw [mul_comm d m]
        rw [hcomm, hsplit (N - 2)]
        have hterm1 : m * d * (N : ZMod (N ^ (j + 3))) = (N : ZMod (N ^ (j + 3))) ^ (j + 2) := by
          have hdN : d * (N : ZMod (N ^ (j + 3))) = (N : ZMod (N ^ (j + 3))) ^ (j + 2) := by
            simp only [d, ← pow_succ]
          have hN3' : (N : ZMod (N ^ (j + 3))) * (N : ZMod (N ^ (j + 3))) ^ (j + 2) = 0 := by
            rw [← pow_succ', hN_zero]
          simp only [m, add_mul, one_mul, mul_assoc, hdN, hN3', mul_zero, add_zero]
        have hterm2 : (m * d) ^ 2 * (N.choose 2 : ZMod (N ^ (j + 3))) = 0 := by
          have hch : N.choose 2 = N * t := by
            rw [Nat.choose_two_right]
            have hNsub : N - 1 = 2 * t := by omega
            rw [hNsub, show N * (2 * t) = 2 * (N * t) by ring, Nat.mul_div_cancel_left _ two_pos]
          rw [hch, mul_pow, Nat.cast_mul]
          have hd2N : d ^ 2 * (N : ZMod (N ^ (j + 3))) = 0 := by
            simp only [d, ← pow_mul, ← pow_succ]
            have hge : j + 3 ≤ (j + 1) * 2 + 1 := by omega
            rw [← Nat.add_sub_of_le hge, pow_add (N : ZMod (N ^ (j + 3))), hN_zero, zero_mul]
          calc m ^ 2 * d ^ 2 * ((N : ZMod (N ^ (j + 3))) * t)
              = m ^ 2 * (d ^ 2 * N) * t := by ring
            _ = 0 := by rw [hd2N, mul_zero, zero_mul]
        have htail : ∑ r ∈ Finset.range (N - 2),
            ((m * d) ^ (r + 3) * 1 ^ (N - (r + 3)) *
              (N.choose (r + 3) : ZMod (N ^ (j + 3)))) = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          have hdr : d ^ (r + 3) = 0 := by
            simp only [d, ← pow_mul]
            have hge : j + 3 ≤ (j + 1) * (r + 3) := by nlinarith
            rw [← Nat.add_sub_of_le hge, pow_add (N : ZMod (N ^ (j + 3))), hN_zero, zero_mul]
          rw [mul_pow, hdr, mul_zero, zero_mul, zero_mul]
        rw [hterm1, hterm2, htail, add_zero, add_zero]
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_natCast] using hpow_z

private theorem one_add_pow_pow_eq_one {n : ℕ} (hn : Odd n) (s : ℕ) :
    (1 + (n : ZMod (n ^ (s + 2)))) ^ (n ^ (s + 1)) = 1 := by
  have h := one_add_pow_pow_odd hn (s + 1)
  have hcast := congrArg (ZMod.castHom (pow_dvd_pow n (Nat.le_succ (s + 2)))
    (ZMod (n ^ (s + 2)))) h
  simp only [map_pow, map_add, map_one, map_natCast] at hcast
  have hzero : (n : ZMod (n ^ (s + 2))) ^ (s + 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa only [hzero, add_zero] using hcast

private theorem one_add_pow_step {n : ℕ} (s k : ℕ) :
    (1 + (n : ZMod (n ^ (s + 2))) ^ (s + 1)) ^ k =
      1 + (k : ZMod (n ^ (s + 2))) * (n : ZMod (n ^ (s + 2))) ^ (s + 1) := by
  have hsq : ((n : ZMod (n ^ (s + 2))) ^ (s + 1)) * (n : ZMod (n ^ (s + 2))) ^ (s + 1) = 0 := by
    rw [← pow_add, show s + 1 + (s + 1) = (s + 2) + s by omega, pow_add (n : ZMod (n ^ (s + 2))),
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + (n : ZMod (n ^ (s + 2))) ^ (s + 1)) k, ih]
    push_cast
    linear_combination (k : ZMod (n ^ (s + 2))) * hsq

private theorem val_one_add_mul_pow_succ {n s : ℕ} (hn : 1 < n) (q : ℕ) :
    (1 + (q : ZMod (n ^ (s + 2))) * (n : ZMod (n ^ (s + 2))) ^ (s + 1)).val =
      1 + (q % n) * n ^ (s + 1) := by
  have hnpos : 0 < n := lt_trans Nat.zero_lt_one hn
  have hqmod : q % n + 1 ≤ n := Nat.mod_lt q hnpos
  have hlt : 1 + (q % n) * n ^ (s + 1) < n ^ (s + 2) := by
    have h1 : 1 < n ^ (s + 1) := by
      have : n ≤ n ^ (s + 1) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hnpos (Nat.succ_le_succ (Nat.zero_le s))
      omega
    have h2 : n ^ (s + 2) = n * n ^ (s + 1) := by rw [pow_succ']
    nlinarith
  rw [← ZMod.val_cast_of_lt hlt]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div q n]
  push_cast
  have hzero : (n : ZMod (n ^ (s + 2))) * (n : ZMod (n ^ (s + 2))) ^ (s + 1) = 0 := by
    rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
  linear_combination ((q / n : ℕ) : ZMod (n ^ (s + 2))) * hzero

/-- Iterative Damgård–Jurik discrete logarithm to the base `1 + n` in `ZMod (n ^ (s + 1))`,
recovering `a % n ^ s` from `(1 + n) ^ a`. -/
def damgardJurikLog (n : ℕ) : (s : ℕ) → ZMod (n ^ (s + 1)) → ℕ
  | 0, _ => 0
  | s + 1, c =>
    let cPrev : ZMod (n ^ (s + 1)) :=
      ZMod.castHom (pow_dvd_pow n (Nat.le_succ (s + 1))) (ZMod (n ^ (s + 1))) c
    let i := damgardJurikLog n s cPrev
    let inv := (1 + (n : ZMod (n ^ (s + 2)))) ^ (n ^ (s + 1) - i % n ^ (s + 1))
    let u := c * inv
    let d := ((u.val - 1) / n ^ (s + 1)) % n
    i + d * n ^ s

/-- **Correctness of `damgardJurikLog`**: for odd `n > 1` and any `s, a : ℕ`,
`damgardJurikLog n s ((1 + n) ^ a) = a % n ^ s`. -/
theorem damgardJurikLog_one_add_pow {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    ∀ (s a : ℕ), damgardJurikLog n s ((1 + (n : ZMod (n ^ (s + 1)))) ^ a) = a % n ^ s
  | 0, a => by simp [damgardJurikLog, Nat.mod_one]
  | s + 1, a => by
    have hnpos : 0 < n := lt_trans Nat.zero_lt_one hn1
    have hns_pos : 0 < n ^ s := pow_pos hnpos s
    have hns1_pos : 0 < n ^ (s + 1) := pow_pos hnpos (s + 1)
    have hprev :
        ZMod.castHom (pow_dvd_pow n (Nat.le_succ (s + 1))) (ZMod (n ^ (s + 1)))
            ((1 + (n : ZMod (n ^ (s + 2)))) ^ a) =
          (1 + (n : ZMod (n ^ (s + 1)))) ^ a := by
      simp only [map_pow, map_add, map_one, map_natCast]
    have hi : damgardJurikLog n s
        (ZMod.castHom (pow_dvd_pow n (Nat.le_succ (s + 1))) (ZMod (n ^ (s + 1)))
          ((1 + (n : ZMod (n ^ (s + 2)))) ^ a)) = a % n ^ s := by
      rw [hprev]
      exact damgardJurikLog_one_add_pow hn hn1 s a
    set i := a % n ^ s
    set q := a / n ^ s
    have hi_lt : i < n ^ (s + 1) := lt_of_lt_of_le (Nat.mod_lt a hns_pos)
      (Nat.pow_le_pow_right hnpos (Nat.le_succ s))
    have hi_mod : i % n ^ (s + 1) = i := Nat.mod_eq_of_lt hi_lt
    have ha_eq : a = i + n ^ s * q := by
      simpa only [i, q] using (Nat.mod_add_div a (n ^ s)).symm
    have hexp : i + n ^ s * q + (n ^ (s + 1) - i) = n ^ (s + 1) + n ^ s * q := by
      have : i ≤ n ^ (s + 1) := le_of_lt hi_lt
      omega
    have hu : (1 + (n : ZMod (n ^ (s + 2)))) ^ a *
        (1 + (n : ZMod (n ^ (s + 2)))) ^ (n ^ (s + 1) - i) =
        1 + (q : ZMod (n ^ (s + 2))) * (n : ZMod (n ^ (s + 2))) ^ (s + 1) := by
      rw [ha_eq, ← pow_add, hexp, pow_add (1 + (n : ZMod (n ^ (s + 2)))),
        one_add_pow_pow_eq_one hn s, one_mul, pow_mul,
        one_add_pow_pow_odd hn s, one_add_pow_step]
    have hu_val : ((1 + (n : ZMod (n ^ (s + 2)))) ^ a *
        (1 + (n : ZMod (n ^ (s + 2)))) ^ (n ^ (s + 1) - i)).val =
        1 + (q % n) * n ^ (s + 1) := by
      rw [hu, val_one_add_mul_pow_succ hn1]
    have hd : (((1 + (n : ZMod (n ^ (s + 2)))) ^ a *
        (1 + (n : ZMod (n ^ (s + 2)))) ^ (n ^ (s + 1) - i)).val - 1) / n ^ (s + 1) % n =
        q % n := by
      rw [hu_val, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hns1_pos, Nat.mod_mod]
    simp only [damgardJurikLog, hi, hi_mod]
    rw [hd]
    have hmod_mul : a % (n ^ s * n) = i + q % n * n ^ s := by
      have hdecomp : a = i + q % n * n ^ s + n ^ s * n * (q / n) := by
        have hq' := Nat.mod_add_div q n
        calc a = i + n ^ s * q := ha_eq
          _ = i + n ^ s * (q % n + n * (q / n)) := by rw [hq']
          _ = i + q % n * n ^ s + n ^ s * n * (q / n) := by ring
      have hlt : i + q % n * n ^ s < n ^ s * n := by
        have hi' : i < n ^ s := Nat.mod_lt a hns_pos
        have hqm : q % n + 1 ≤ n := Nat.mod_lt q hnpos
        nlinarith
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    simpa only [pow_succ, i, q] using hmod_mul.symm

/-- Full Damgård–Jurik decryption recovering `m` in `ZMod (n ^ s)` from a ciphertext in
`ZMod (n ^ (s + 1))` (using generator `g = 1 + n`). -/
def damgardJurikDecrypt (key : DamgardJurikKey) (c : ZMod (key.modulus ^ (key.s + 1))) :
    ZMod (key.modulus ^ key.s) :=
  (damgardJurikLog key.modulus key.s (c ^ key.modulus.totient) : ZMod (key.modulus ^ key.s)) *
    (key.modulus.totient : ZMod (key.modulus ^ key.s))⁻¹

/-- **Damgård–Jurik decryption correctness for arbitrary `s ≥ 1`**: for any `m : ℕ` and
`r` coprime to `n`, `damgardJurikDecrypt` recovers `(m : ZMod (n ^ s))`. -/
theorem damgardJurik_decrypt_encrypt (key : DamgardJurikKey) (m : ℕ) {r : ℕ}
    (hr : r.Coprime key.modulus) :
    damgardJurikDecrypt key
        (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m r) =
      (m : ZMod (key.modulus ^ key.s)) := by
  have hpow : (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m r) ^ key.modulus.totient =
      (1 + (key.modulus : ZMod (key.modulus ^ (key.s + 1)))) ^ (m * key.modulus.totient) := by
    rw [damgardJurikEncrypt,
      mul_pow ((1 + (key.modulus : ZMod (key.modulus ^ (key.s + 1)))) ^ m),
      ← pow_mul, ← pow_mul, zmod_pow_mul_totient_eq_one hr, mul_one]
  rw [damgardJurikDecrypt, hpow,
    damgardJurikLog_one_add_pow key.odd_modulus key.one_lt_modulus key.s (m * key.modulus.totient),
    ZMod.natCast_mod, Nat.cast_mul, mul_assoc]
  have hcop : key.modulus.totient.Coprime (key.modulus ^ key.s) := key.hcop.symm.pow_right key.s
  have hunit : IsUnit (key.modulus.totient : ZMod (key.modulus ^ key.s)) :=
    (ZMod.isUnit_iff_coprime key.modulus.totient (key.modulus ^ key.s)).mpr hcop
  rw [ZMod.mul_inv_of_unit _ hunit, mul_one]

/-- **Damgård–Jurik homomorphic addition under decryption** (`main.tex`, `eq:damgard_summary`). -/
theorem damgardJurik_decrypt_add_homomorphic (key : DamgardJurikKey) (m₁ m₂ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) (hr₂ : r₂.Coprime key.modulus) :
    damgardJurikDecrypt key
        (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₁ r₁ *
          damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₂ r₂) =
      ((m₁ + m₂ : ℕ) : ZMod (key.modulus ^ key.s)) := by
  rw [damgardJurik_add_homomorphic, ← Nat.cast_mul]
  exact damgardJurik_decrypt_encrypt key (m₁ + m₂) (Nat.Coprime.mul_left hr₁ hr₂)

/-- **Damgård–Jurik scalar multiplication under decryption** (`main.tex`, `eq:damgard_scalar_3`,
L658). -/
theorem damgardJurik_decrypt_scalar_mul (key : DamgardJurikKey) (m₁ k : ℕ) {r₁ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) :
    damgardJurikDecrypt key
        ((damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₁ r₁) ^ k) =
      ((m₁ * k : ℕ) : ZMod (key.modulus ^ key.s)) := by
  rw [damgardJurik_scalar_mul, ← Nat.cast_pow]
  exact damgardJurik_decrypt_encrypt key (m₁ * k) (Nat.Coprime.pow_left k hr₁)

/-- **Damgård–Jurik ciphertext regeneration preserves decryption** (`main.tex`,
`eq:damgard_neutral_2`). -/
theorem damgardJurik_regen_decrypt (key : DamgardJurikKey) (m₁ : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : r₁.Coprime key.modulus) (hr₂ : r₂.Coprime key.modulus) :
    damgardJurikDecrypt key
        (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₁ r₁ *
          damgardJurikEncrypt key.modulus key.s (1 + key.modulus) 0 r₂) =
      damgardJurikDecrypt key
        (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₁ r₁) := by
  rw [damgardJurik_decrypt_add_homomorphic key m₁ 0 hr₁ hr₂, Nat.add_zero,
    damgardJurik_decrypt_encrypt key m₁ hr₁]

/-- **Sharp characterization of Damgård–Jurik ciphertext regeneration** (clarifying `main.tex`,
`eq:damgard_neutral_1`): for units `g, r₁, r₂`, multiplying by `ε(0, r₂)` changes the ciphertext
if and only if `r₂ ^ (n ^ s) ≠ 1` modulo `n ^ (s + 1)`. -/
theorem damgardJurik_regen_ne_iff (n s : ℕ) (g r₁ r₂ : (ZMod (n ^ (s + 1)))ˣ) (m₁ : ℕ) :
    damgardJurikEncrypt n s g m₁ r₁ * damgardJurikEncrypt n s g 0 r₂ ≠
        damgardJurikEncrypt n s g m₁ r₁ ↔
      (r₂ : ZMod (n ^ (s + 1))) ^ (n ^ s) ≠ 1 := by
  have hc_unit : IsUnit (damgardJurikEncrypt n s g m₁ r₁) :=
    (g.isUnit.pow m₁).mul (r₁.isUnit.pow (n ^ s))
  have hzero : damgardJurikEncrypt n s g 0 r₂ = (r₂ : ZMod (n ^ (s + 1))) ^ (n ^ s) := by
    simp only [damgardJurikEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-! ### Non-vacuity, Counterexamples, and Negative Homomorphism Claims -/

/-- Concrete non-degenerate Paillier key (`p = 5`, `q = 7`, `n = 35`, `φ(n) = 24`,
`gcd(35, 24) = 1`). -/
def paillierSampleKey : PaillierKey where
  p := 5
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hcop := by decide

/-- Concrete non-degenerate Damgård–Jurik key (`p = 5`, `q = 7`, `n = 35`, `s = 2`,
plaintext modulus `35 ^ 2 = 1225`, ciphertext modulus `35 ^ 3 = 42875`). -/
def damgardJurikSampleKey : DamgardJurikKey where
  toPaillierKey := paillierSampleKey
  hp2 := by decide
  hq2 := by decide
  s := 2
  hs := by decide

/-- Non-vacuity witness for Paillier and Damgård–Jurik encryption, decryption, additive
homomorphism, and scalar multiplication on `paillierSampleKey` and `damgardJurikSampleKey`. -/
theorem paillier_damgardJurik_nonvacuity :
    ∃ (pk : PaillierKey) (dj : DamgardJurikKey),
      1 < pk.modulus ∧ 1 < dj.s ∧
      Cslib.Crypto.Paillier.decryptNat pk.modulus pk.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext pk.modulus 4 3 *
          Cslib.Crypto.Paillier.ciphertext pk.modulus 9 2 % pk.modulus ^ 2) = 13 ∧
      damgardJurikDecrypt dj
        (damgardJurikEncrypt dj.modulus dj.s (1 + dj.modulus) 40 3 *
          damgardJurikEncrypt dj.modulus dj.s (1 + dj.modulus) 90 2) = 130 := by
  refine ⟨paillierSampleKey, damgardJurikSampleKey, by decide, by decide, ?_, ?_⟩
  · rw [paillier_decrypt_cslib_add_homomorphic paillierSampleKey 4 9 (by decide) (by decide)]
    decide
  · rw [show (130 : ZMod (damgardJurikSampleKey.modulus ^ damgardJurikSampleKey.s)) =
      ((40 + 90 : ℕ) : ZMod (damgardJurikSampleKey.modulus ^ damgardJurikSampleKey.s)) by rfl]
    exact damgardJurik_decrypt_add_homomorphic damgardJurikSampleKey 40 90 (r₁ := 3) (r₂ := 2)
      (by decide) (by decide)

/-- **Counterexample to unconditional `eq:paillier_neutral_1`** (`main.tex:535`): when `r₂ = 1`,
`ε(m₁, r₁) * ε(0, 1) = ε(m₁, r₁)`. -/
theorem paillier_regen_counterexample :
    ∃ (key : PaillierKey) (g r₁ : (ZMod (key.modulus ^ 2))ˣ) (m₁ : ℕ),
      paillierEncrypt key.modulus g m₁ r₁ * paillierEncrypt key.modulus g 0 1 =
        paillierEncrypt key.modulus g m₁ r₁ := by
  refine ⟨paillierSampleKey, oneAddUnit paillierSampleKey.modulus,
    ZMod.unitOfCoprime 2 (by decide), 4, ?_⟩
  have h := (paillier_regen_ne_iff paillierSampleKey.modulus
    (oneAddUnit paillierSampleKey.modulus) (ZMod.unitOfCoprime 2 (by decide)) 1 4).not
  push Not at h
  exact h.mpr (by simp)

/-- **Counterexample to unconditional `eq:damgard_neutral_1`** (`main.tex:629`): when `r₂ = 1`,
`ε(m₁, r₁) * ε(0, 1) = ε(m₁, r₁)`. -/
theorem damgardJurik_regen_counterexample :
    ∃ (key : DamgardJurikKey) (g r₁ : (ZMod (key.modulus ^ (key.s + 1)))ˣ) (m₁ : ℕ),
      damgardJurikEncrypt key.modulus key.s g m₁ r₁ *
          damgardJurikEncrypt key.modulus key.s g 0 1 =
        damgardJurikEncrypt key.modulus key.s g m₁ r₁ := by
  refine ⟨damgardJurikSampleKey, ZMod.unitOfCoprime 36 (by decide),
    ZMod.unitOfCoprime 2 (by decide), 40, ?_⟩
  have h := (damgardJurik_regen_ne_iff damgardJurikSampleKey.modulus damgardJurikSampleKey.s
    (ZMod.unitOfCoprime 36 (by decide)) (ZMod.unitOfCoprime 2 (by decide)) 1 40).not
  push Not at h
  exact h.mpr (by simp)

/-- **Paillier is not multiplicatively homomorphic** (`main.tex:545`, Table 1, `tab:algorithms`,
`main.tex:150`). -/
theorem paillier_not_multiplicatively_homomorphic :
    ∃ (key : PaillierKey) (m₁ m₂ r₁ r₂ : ℕ),
      r₁.Coprime key.modulus ∧ r₂.Coprime key.modulus ∧
      Cslib.Crypto.Paillier.decryptNat key.modulus key.modulus.totient
        (Cslib.Crypto.Paillier.ciphertext key.modulus m₁ r₁ *
          Cslib.Crypto.Paillier.ciphertext key.modulus m₂ r₂ % key.modulus ^ 2) ≠
        (m₁ * m₂) % key.modulus := by
  refine ⟨paillierSampleKey, 2, 3, 2, 3, by decide, by decide, ?_⟩
  rw [paillier_decrypt_cslib_add_homomorphic paillierSampleKey 2 3 (by decide) (by decide)]
  decide

/-- **Damgård–Jurik is not multiplicatively homomorphic** (`main.tex:639`, Table 1,
`tab:algorithms`, `main.tex:151`). -/
theorem damgardJurik_not_multiplicatively_homomorphic :
    ∃ (key : DamgardJurikKey) (m₁ m₂ r₁ r₂ : ℕ),
      r₁.Coprime key.modulus ∧ r₂.Coprime key.modulus ∧
      damgardJurikDecrypt key
        (damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₁ r₁ *
          damgardJurikEncrypt key.modulus key.s (1 + key.modulus) m₂ r₂) ≠
        ((m₁ * m₂ : ℕ) : ZMod (key.modulus ^ key.s)) := by
  refine ⟨damgardJurikSampleKey, 2, 3, 2, 3, by decide, by decide, ?_⟩
  rw [damgardJurik_decrypt_add_homomorphic damgardJurikSampleKey 2 3 (by decide) (by decide)]
  decide

end Papers.arxiv_2408_05219
