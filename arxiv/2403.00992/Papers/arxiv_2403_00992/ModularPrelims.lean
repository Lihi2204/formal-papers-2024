module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Adrián Lizama-Pérez, "Introducing a
   Novel Quantum-Resistant Secret Key Establishment Method", arXiv:2403.00992 (v2),
   https://arxiv.org/abs/2403.00992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain

/-!
# Modular Exponentiation, Discrete Logarithms, Diffie–Hellman, and ElGamal

This module develops modular exponentiation in prime fields `ZMod p` with exponents in
`ZMod (p - 1)`, primitive roots and discrete logarithms modulo a prime `p`, and the algebraic
correctness of the Diffie–Hellman key exchange and ElGamal public-key cryptosystem.

## Main declarations

* `modPow`, `modPow_def`, `modPow_zero`, `modPow_natCast`, `modPow_one`, `modPow_add`,
  `modPow_ne_zero`, `modPow_mul`, `modPow_neg`, `modPow_sub`, `modPow_intCast`:
  modular exponentiation `g ^ a.val` in `ZMod p` for `a : ZMod (p - 1)` and its arithmetic laws
  when `p` is prime and `g ≠ 0`.
* `isPrimitiveRoot_ne_zero`, `exists_primitiveRoot_zmod`, `modPow_injective`, `modPow_eq_iff`,
  `existsUnique_modPow_eq`, `dlogEquiv`, `dlogEquiv_apply`, `coe_dlogEquiv_symm_apply`,
  `dlogEquiv_symm_mk0`:
  existence of primitive roots in `ZMod p`, bijectivity of modular exponentiation onto `(ZMod p)ˣ`,
  and the discrete logarithm equivalence `ZMod (p - 1) ≃ (ZMod p)ˣ`.
* `dhPublicKey`, `dhPublicKey_def`, `dhSharedKey`, `dhSharedKey_def`,
  `diffieHellman_sharedKey_eq`, `diffieHellman_key_agreement`:
  Diffie–Hellman public key generation, shared secret computation, and key agreement.
* `elgamalEncrypt`, `elgamalEncrypt_def`, `elgamalDecrypt`, `elgamalDecrypt_def`,
  `elgamal_sharedKey_eq`, `elgamal_decrypt_encrypt`:
  ElGamal encryption, decryption, shared key equality, and decryption correctness.

## Source correspondence

Formalizes the modular arithmetic, Diffie–Hellman key exchange, and ElGamal cryptosystem
preliminaries in `SECRET.tex` (`arXiv:2403.00992v2`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00992

section ModularExponentiation

/-- Modular exponentiation `g ^ a.val` in `ZMod p` for an exponent `a : ZMod (p - 1)`. -/
def modPow {p : ℕ} (g : ZMod p) (a : ZMod (p - 1)) : ZMod p :=
  g ^ a.val

/-- Definitional unfolding of `modPow` in terms of `ZMod.val`. -/
theorem modPow_def {p : ℕ} (g : ZMod p) (a : ZMod (p - 1)) :
    modPow g a = g ^ a.val := rfl

/-- Raising any element of `ZMod p` to the `0 : ZMod (p - 1)` power yields `1`. -/
@[simp]
theorem modPow_zero {p : ℕ} (g : ZMod p) : modPow g 0 = 1 := by
  simp [modPow]

/-- For a prime `p` and nonzero `g : ZMod p`, modular exponentiation at a natural cast
`(n : ZMod (p - 1))` agrees with `g ^ n` by Fermat's Little Theorem. -/
theorem modPow_natCast {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) (n : ℕ) :
    modPow g (n : ZMod (p - 1)) = g ^ n := by
  rw [modPow_def, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n (p - 1)]
  rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hg, one_pow, mul_one]

/-- For a prime `p` and nonzero `g : ZMod p`, raising `g` to `1 : ZMod (p - 1)` returns `g`. -/
@[simp]
theorem modPow_one {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) :
    modPow g 1 = g := by
  simpa using modPow_natCast hg 1

/-- Multiplicative law for `modPow` under addition of exponents in `ZMod (p - 1)`. -/
theorem modPow_add {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (a b : ZMod (p - 1)) :
    modPow g (a + b) = modPow g a * modPow g b := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add,
    modPow_natCast hg, modPow_natCast hg, modPow_natCast hg, pow_add]

/-- Modular powers of a nonzero element in the prime field `ZMod p` are nonzero. -/
theorem modPow_ne_zero {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (a : ZMod (p - 1)) : modPow g a ≠ 0 := by
  rw [modPow_def]
  exact pow_ne_zero a.val hg

/-- Iterated modular exponentiation law `modPow g (a * b) = modPow (modPow g a) b`. -/
theorem modPow_mul {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (a b : ZMod (p - 1)) :
    modPow g (a * b) = modPow (modPow g a) b := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_mul,
    modPow_natCast hg, modPow_natCast hg, modPow_natCast (pow_ne_zero a.val hg), ← pow_mul]

/-- Negating the exponent in `ZMod (p - 1)` corresponds to taking the multiplicative inverse
in `ZMod p`. -/
theorem modPow_neg {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (a : ZMod (p - 1)) :
    modPow g (-a) = (modPow g a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← modPow_add hg, neg_add_cancel, modPow_zero]

/-- Subtraction of exponents in `ZMod (p - 1)` corresponds to division in `ZMod p`. -/
theorem modPow_sub {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (a b : ZMod (p - 1)) :
    modPow g (a - b) = modPow g a * (modPow g b)⁻¹ := by
  rw [sub_eq_add_neg, modPow_add hg, modPow_neg hg]

/-- For a prime `p` and nonzero `g : ZMod p`, modular exponentiation at an integer cast
`(k : ZMod (p - 1))` agrees with integer power `g ^ k`. -/
theorem modPow_intCast {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) (k : ℤ) :
    modPow g (k : ZMod (p - 1)) = g ^ k := by
  cases k with
  | ofNat n =>
    simpa using modPow_natCast hg n
  | negSucc n =>
    rw [Int.cast_negSucc, modPow_neg hg, modPow_natCast hg (n + 1), zpow_negSucc]

end ModularExponentiation

section DiscreteLogarithm

/-- A primitive root modulo a prime `p` is nonzero in `ZMod p`. -/
theorem isPrimitiveRoot_ne_zero {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) : g ≠ 0 :=
  hg.ne_zero (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)

/-- Every prime field `ZMod p` admits a primitive `(p - 1)`-th root of unity. -/
theorem exists_primitiveRoot_zmod (p : ℕ) [Fact p.Prime] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p - 1) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨(u : ZMod p), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu,
    Nat.card_eq_fintype_card, ZMod.card_units]

/-- Modular exponentiation with a primitive root base modulo a prime `p` is injective on
`ZMod (p - 1)`. -/
theorem modPow_injective {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) : Function.Injective (modPow g) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  intro a b hab
  rw [modPow_def, modPow_def] at hab
  have hval : a.val = b.val := hg.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hval]

/-- Modular powers of a primitive root modulo a prime `p` agree iff their exponents in
`ZMod (p - 1)` are equal. -/
theorem modPow_eq_iff {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) {a b : ZMod (p - 1)} :
    modPow g a = modPow g b ↔ a = b :=
  (modPow_injective hg).eq_iff

/-- Every nonzero element of `ZMod p` has a unique discrete logarithm in `ZMod (p - 1)` with
respect to a primitive root `g`. -/
theorem existsUnique_modPow_eq {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) {x : ZMod p} (hx : x ≠ 0) :
    ∃! a : ZMod (p - 1), modPow g a = x := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, hi, rfl⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  refine ⟨(i : ZMod (p - 1)), ?_, fun b hb => (modPow_injective hg) ?_⟩
  · dsimp only
    rw [modPow_def, ZMod.val_natCast_of_lt hi]
  · dsimp only at hb ⊢
    rw [hb, modPow_def, ZMod.val_natCast_of_lt hi]

/-- Discrete logarithm equivalence between `ZMod (p - 1)` and `(ZMod p)ˣ` induced by a
primitive root `g` modulo a prime `p`. -/
noncomputable def dlogEquiv {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) : ZMod (p - 1) ≃ (ZMod p)ˣ where
  toFun a := Units.mk0 (modPow g a) (modPow_ne_zero (isPrimitiveRoot_ne_zero hg) a)
  invFun u := (existsUnique_modPow_eq hg u.ne_zero).choose
  left_inv a := by
    apply modPow_injective hg
    have ha : modPow g a ≠ 0 := modPow_ne_zero (isPrimitiveRoot_ne_zero hg) a
    exact (existsUnique_modPow_eq hg (Units.mk0 (modPow g a) ha).ne_zero).choose_spec.1
  right_inv u := by
    ext
    exact (existsUnique_modPow_eq hg u.ne_zero).choose_spec.1

/-- Evaluation of `dlogEquiv hg` at an exponent `a : ZMod (p - 1)`. -/
@[simp]
theorem dlogEquiv_apply {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (a : ZMod (p - 1)) :
    dlogEquiv hg a = Units.mk0 (modPow g a) (modPow_ne_zero (isPrimitiveRoot_ne_zero hg) a) :=
  rfl

/-- Applying `modPow g` to the discrete logarithm `(dlogEquiv hg).symm u` recovers the
underlying residue `(u : ZMod p)`. -/
@[simp]
theorem coe_dlogEquiv_symm_apply {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (u : (ZMod p)ˣ) :
    modPow g ((dlogEquiv hg).symm u) = (u : ZMod p) :=
  (existsUnique_modPow_eq hg u.ne_zero).choose_spec.1

/-- Applying `(dlogEquiv hg).symm` to the unit associated with `modPow g a` recovers `a`. -/
@[simp]
theorem dlogEquiv_symm_mk0 {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (a : ZMod (p - 1)) (ha : modPow g a ≠ 0) :
    (dlogEquiv hg).symm (Units.mk0 (modPow g a) ha) = a := by
  have hunit : Units.mk0 (modPow g a) ha = dlogEquiv hg a := Units.ext rfl
  rw [hunit, Equiv.symm_apply_apply]

end DiscreteLogarithm

section DiffieHellman

/-- Diffie–Hellman public key `g ^ x mod p` generated from base `g` and private exponent `x`. -/
def dhPublicKey {p : ℕ} (g : ZMod p) (x : ZMod (p - 1)) : ZMod p :=
  modPow g x

/-- Definitional unfolding of `dhPublicKey` in terms of `modPow`. -/
theorem dhPublicKey_def {p : ℕ} (g : ZMod p) (x : ZMod (p - 1)) :
    dhPublicKey g x = modPow g x := rfl

/-- Diffie–Hellman shared secret `pk ^ x mod p` computed from a peer public key `pk` and a
private exponent `x`. -/
def dhSharedKey {p : ℕ} (pk : ZMod p) (x : ZMod (p - 1)) : ZMod p :=
  modPow pk x

/-- Definitional unfolding of `dhSharedKey` in terms of `modPow`. -/
theorem dhSharedKey_def {p : ℕ} (pk : ZMod p) (x : ZMod (p - 1)) :
    dhSharedKey pk x = modPow pk x := rfl

/-- In Diffie–Hellman key exchange over `ZMod p` with primitive root `g`, combining Bob's
public key with Alice's private exponent `xa` yields `modPow g (xa * xb)`. -/
theorem diffieHellman_sharedKey_eq {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (xa xb : ZMod (p - 1)) :
    dhSharedKey (dhPublicKey g xb) xa = modPow g (xa * xb) := by
  rw [dhSharedKey, dhPublicKey, ← modPow_mul (isPrimitiveRoot_ne_zero hg) xb xa, mul_comm]

/-- Diffie–Hellman key agreement: Alice and Bob compute identical shared keys in `ZMod p`. -/
theorem diffieHellman_key_agreement {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (xa xb : ZMod (p - 1)) :
    dhSharedKey (dhPublicKey g xb) xa = dhSharedKey (dhPublicKey g xa) xb := by
  rw [diffieHellman_sharedKey_eq hg xa xb, diffieHellman_sharedKey_eq hg xb xa, mul_comm]

end DiffieHellman

section ElGamal

/-- ElGamal encryption of a message `m : ZMod p` under recipient public key `pb` and ephemeral
exponent `ya : ZMod (p - 1)`. -/
def elgamalEncrypt {p : ℕ} (pb : ZMod p) (ya : ZMod (p - 1)) (m : ZMod p) : ZMod p :=
  m * modPow pb ya

/-- Definitional unfolding of `elgamalEncrypt`. -/
theorem elgamalEncrypt_def {p : ℕ} (pb : ZMod p) (ya : ZMod (p - 1)) (m : ZMod p) :
    elgamalEncrypt pb ya m = m * modPow pb ya := rfl

/-- ElGamal decryption of a ciphertext `c : ZMod p` using private key `xb : ZMod (p - 1)` and
ephemeral public key `ephem : ZMod p`. -/
def elgamalDecrypt {p : ℕ} (xb : ZMod (p - 1)) (ephem c : ZMod p) : ZMod p :=
  c * (modPow ephem xb)⁻¹

/-- Definitional unfolding of `elgamalDecrypt`. -/
theorem elgamalDecrypt_def {p : ℕ} (xb : ZMod (p - 1)) (ephem c : ZMod p) :
    elgamalDecrypt xb ephem c = c * (modPow ephem xb)⁻¹ := rfl

/-- Shared key identity in the ElGamal protocol over `ZMod p`. -/
theorem elgamal_sharedKey_eq {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (xb ya : ZMod (p - 1)) :
    modPow (dhPublicKey g ya) xb = modPow (dhPublicKey g xb) ya := by
  rw [dhPublicKey, dhPublicKey, ← modPow_mul (isPrimitiveRoot_ne_zero hg) ya xb,
    ← modPow_mul (isPrimitiveRoot_ne_zero hg) xb ya, mul_comm]

/-- Correctness of ElGamal decryption for any message `m : ZMod p` when `p` is prime and `g`
is a primitive root modulo `p`. -/
theorem elgamal_decrypt_encrypt {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p - 1)) (xb ya : ZMod (p - 1)) (m : ZMod p) :
    elgamalDecrypt xb (dhPublicKey g ya) (elgamalEncrypt (dhPublicKey g xb) ya m) = m := by
  have hpb : dhPublicKey g xb ≠ 0 := modPow_ne_zero (isPrimitiveRoot_ne_zero hg) xb
  rw [elgamalDecrypt, elgamalEncrypt, elgamal_sharedKey_eq hg xb ya, mul_assoc,
    mul_inv_cancel₀ (modPow_ne_zero hpb ya), mul_one]

end ElGamal

end Papers.arxiv_2403_00992
