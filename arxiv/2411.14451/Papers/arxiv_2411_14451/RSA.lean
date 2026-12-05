module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Peralta Castro, "The Evolution of
   Cryptography through Number Theory", arXiv:2411.14451, https://arxiv.org/abs/2411.14451.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.RSAAttacks
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Papers.arxiv_2411_14451.NumberTheory

/-!
# The RSA Cryptosystem: Key Generation, Correctness, Security Reductions, and Example

Formalization of the RSA cryptosystem from Fernando Peralta Castro, *"The Evolution of
Cryptography through Number Theory"* (`arXiv:2411.14451`, `paper.md:67–80, 110–145`, Equations
(9)–(11)), built directly on `CslibFrontier.Crypto.Computational.RSATrapdoor` and
`CslibFrontier.Crypto.Computational.RSAAttacks`:

* Five-step RSA key generation (`paper.md:70–80`): given distinct primes `p ≠ q` and a public
  exponent `e` coprime to `φ(p * q) = (p - 1) * (q - 1)`, the extended Euclidean algorithm
  (`BinaryGcd.modInv`) constructs a valid `Cslib.Crypto.RSADesc`.
* Encryption (Equation (9), `C = M ^ e mod n`) and decryption (Equation (11),
  `M = C ^ d mod n`): full invertibility on all `M < n` (including non-units such as `M = 2`
  modulo `n = 14`), bijectivity on `Fin n` and `(ZMod n)ˣ`, and polynomial-time computability.
* Security reductions (`paper.md:68, 111`): factoring `N = p * q` from `φ(N)`, polynomial-time
  equivalence `TotientHard ↔ ModulusFactoringHard`, and the hierarchy
  `RSAOneWay → RSAKeyRecoveryHard → TotientHard ↔ ModulusFactoringHard`.
* Worked RSA example (`paper.md:120–144`, Equation (10)): `p = 2`, `q = 7`, `n = 14`,
  `φ(14) = 6`, unique `e = 5` in `(1, 6)`, valid private exponents `d ∈ {5, 11, 17}`,
  encryption `'B' = 2 ↦ 4 = 'D'`, and decryption `'D' = 4 ↦ 2 = 'B'`, plus an odd-prime
  intended-domain witness `(p = 11, q = 13, e = 7, d = 103)`.

## Main definitions

* `Papers.arxiv_2411_14451.RSAPublicKey`, `Papers.arxiv_2411_14451.RSADesc`:
  canonical upstream RSA parameter structures (`Cslib.Crypto`).
* `Papers.arxiv_2411_14451.rsaEncrypt`, `Papers.arxiv_2411_14451.rsaDecrypt`:
  RSA encryption `M ^ e % n` and decryption `C ^ d % n` (Equations (9) and (11)).
* `Papers.arxiv_2411_14451.rsaKeyGen`: five-step RSA key generation constructing `RSADesc`.
* `Papers.arxiv_2411_14451.rsaExampleDesc`: the paper's `(p = 2, q = 7, e = 5, d = 11)` key.

## Main results

* `Papers.arxiv_2411_14451.rsa_decrypt_encrypt`,
  `Papers.arxiv_2411_14451.rsa_encrypt_decrypt`,
  `Papers.arxiv_2411_14451.rsa_encrypt_bijective_fin`: RSA correctness and bijectivity.
* `Papers.arxiv_2411_14451.rsa_totientHard_iff_factoringHard`,
  `Papers.arxiv_2411_14451.rsa_oneWay_implies_keyRecoveryHard`,
  `Papers.arxiv_2411_14451.rsa_oneWay_implies_factoringHard`: RSA security reductions.
* `Papers.arxiv_2411_14451.rsaExample_encrypt_B`,
  `Papers.arxiv_2411_14451.rsaExample_decrypt_D`: worked RSA example verification.
-/

public section

namespace Papers.arxiv_2411_14451

open Cslib.Crypto
open Turing.MultiTapeTM

/-! ### Canonical RSA carriers and encryption/decryption (Equations (9) and (11)) -/

/-- Public RSA key `(N, e)`, referencing `Cslib.Crypto.RSAPublicKey`. -/
abbrev RSAPublicKey := Cslib.Crypto.RSAPublicKey

/-- Full RSA trapdoor key parameters `(p, q, e, d)`, referencing `Cslib.Crypto.RSADesc`. -/
abbrev RSADesc := Cslib.Crypto.RSADesc

/-- RSA encryption `C = M ^ e mod n` (`paper.md:116`, Equation (9)),
referencing `Cslib.Crypto.rsaEval`. -/
abbrev rsaEncrypt (n e m : ℕ) : ℕ :=
  Cslib.Crypto.rsaEval n e m

/-- RSA decryption `M = C ^ d mod n` (`paper.md:139`, Equation (11)),
referencing `Cslib.Crypto.rsaInvert`. -/
abbrev rsaDecrypt (n d c : ℕ) : ℕ :=
  Cslib.Crypto.rsaInvert n d c

/-! ### Five-step RSA key generation (`paper.md:70–80`) -/

/-- Five-step RSA key generation (`paper.md:70–80`): given distinct primes `p ≠ q` and a
public exponent `e` coprime to `(p - 1) * (q - 1)`, computes the minimal modular inverse
`d = BinaryGcd.modInv e ((p - 1) * (q - 1))` and returns a valid `RSADesc`. -/
@[expose] def rsaKeyGen (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : Nat.Coprime e ((p - 1) * (q - 1))) : RSADesc where
  p := p
  q := q
  e := e
  d := BinaryGcd.modInv e ((p - 1) * (q - 1))
  hp := hp
  hq := hq
  hpq := hpq
  he := he
  hed := BinaryGcd.mul_modInv_modEq_one
    (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)) he

/-- For every `RSADesc`, the field `desc.totient = (p - 1) * (q - 1)` agrees with Mathlib's
Euler totient `Nat.totient desc.modulus`. -/
theorem rsaDesc_totient_eq_natTotient (desc : RSADesc) :
    desc.totient = Nat.totient desc.modulus :=
  (totient_mul_primes_eq desc.hp desc.hq desc.hpq).2.symm

/-- Specification of five-step RSA key generation (`paper.md:70–80`): modulus `p * q`,
totient `φ(p * q) = (p - 1) * (q - 1)`, inverse congruence `e * d ≡ 1 [MOD φ(p * q)]`,
and canonical bound `d < (p - 1) * (q - 1)`. -/
theorem rsaKeyGen_spec (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : Nat.Coprime e ((p - 1) * (q - 1))) :
    let desc := rsaKeyGen p q e hp hq hpq he
    desc.modulus = p * q ∧
      desc.totient = Nat.totient (p * q) ∧
      e * desc.d ≡ 1 [MOD Nat.totient (p * q)] ∧
      desc.d < (p - 1) * (q - 1) := by
  dsimp only
  have hphi : Nat.totient (p * q) = (p - 1) * (q - 1) :=
    (totient_mul_primes_eq hp hq hpq).2
  have hpos : 0 < (p - 1) * (q - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  refine ⟨rfl, hphi.symm, ?_, BinaryGcd.modInv_lt hpos⟩
  rw [hphi]
  exact BinaryGcd.mul_modInv_modEq_one hpos he

/-! ### Correctness, bijectivity, and polynomial-time computability -/

/-- Core RSA modular exponentiation identity (`paper.md:111`): `m ^ (e * d) ≡ m [MOD p * q]`
for every `m : ℕ` (including messages not coprime to `p * q`, such as `m = 2, n = 14`),
recalling `Cslib.Crypto.rsa_pow_mul_modEq`. -/
theorem rsa_pow_mul_modEq (desc : RSADesc) (m : ℕ) :
    m ^ (desc.e * desc.d) ≡ m [MOD desc.modulus] :=
  Cslib.Crypto.rsa_pow_mul_modEq desc m

/-- RSA decryption inverts RSA encryption on every message `m < n`
(`paper.md:116, 139`, Equations (9) and (11)), recalling `Cslib.Crypto.rsaInvert_rsaEval`. -/
theorem rsa_decrypt_encrypt (desc : RSADesc) {m : ℕ} (hm : m < desc.modulus) :
    rsaDecrypt desc.modulus desc.d (rsaEncrypt desc.modulus desc.e m) = m :=
  Cslib.Crypto.rsaInvert_rsaEval desc hm

/-- RSA encryption inverts RSA decryption on every ciphertext `c < n`,
recalling `Cslib.Crypto.rsaEval_rsaInvert`. -/
theorem rsa_encrypt_decrypt (desc : RSADesc) {c : ℕ} (hc : c < desc.modulus) :
    rsaEncrypt desc.modulus desc.e (rsaDecrypt desc.modulus desc.d c) = c :=
  Cslib.Crypto.rsaEval_rsaInvert desc hc

/-- RSA encryption is a bijection on `Fin desc.modulus`,
recalling `Cslib.Crypto.rsaEval_bijective_fin`. -/
theorem rsa_encrypt_bijective_fin (desc : RSADesc) :
    Function.Bijective desc.publicKey.eval :=
  Cslib.Crypto.rsaEval_bijective_fin desc

/-- RSA encryption `x ↦ x ^ e` is a bijection on the multiplicative unit group
`(ZMod desc.modulus)ˣ`, recalling `Cslib.Crypto.rsaEval_bijective_units`. -/
theorem rsa_encrypt_bijective_units (desc : RSADesc) :
    Function.Bijective (fun x : (ZMod desc.modulus)ˣ ↦ x ^ desc.e) :=
  Cslib.Crypto.rsaEval_bijective_units desc

/-- RSA encryption `M ^ e % N` is computable in polynomial time,
recalling `Cslib.Crypto.computableInPolyTime_rsaEval`. -/
theorem rsa_encrypt_polyTime {α : Type} {enc : α ↪ List Bool} {N e m : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (he : ComputableInPolyTime e enc encNat)
    (hm : ComputableInPolyTime m enc encNat) (hpos : ∀ a, 0 < N a) :
    ComputableInPolyTime (fun a ↦ rsaEncrypt (N a) (e a) (m a)) enc encNat :=
  Cslib.Crypto.computableInPolyTime_rsaEval hN he hm hpos

/-- RSA decryption `C ^ d % N` is computable in polynomial time,
recalling `Cslib.Crypto.computableInPolyTime_rsaInvert`. -/
theorem rsa_decrypt_polyTime {α : Type} {enc : α ↪ List Bool} {N d c : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hd : ComputableInPolyTime d enc encNat)
    (hc : ComputableInPolyTime c enc encNat) (hpos : ∀ a, 0 < N a) :
    ComputableInPolyTime (fun a ↦ rsaDecrypt (N a) (d a) (c a)) enc encNat :=
  Cslib.Crypto.computableInPolyTime_rsaInvert hN hd hc hpos

/-! ### Security reductions connecting RSA, private-key recovery, totient, and factoring -/

/-- Knowing `N = p * q` and `φ(N) = (p - 1) * (q - 1)` deterministically recovers the prime
factors `(max p q, min p q)` (`paper.md:68`),
recalling `Cslib.Crypto.RSADesc.factorOfTotient_eq`. -/
theorem rsa_factor_from_totient (desc : RSADesc) :
    factorOfTotient desc.modulus desc.totient = (max desc.p desc.q, min desc.p desc.q) :=
  desc.factorOfTotient_eq

/-- Computing Euler's totient `φ(N)` from `N = p * q` is polynomial-time equivalent to
factoring `N`, recalling `Cslib.Crypto.totientHard_iff_modulusFactoringHard`. -/
theorem rsa_totientHard_iff_factoringHard (gen : RSAGen) :
    TotientHard gen ↔ ModulusFactoringHard (fun n ↦ (gen n).map RSADesc.modulus) :=
  Cslib.Crypto.totientHard_iff_modulusFactoringHard gen

/-- One-wayness of RSA implies hardness of recovering the private key `d` from `(N, e)`
(`paper.md:111`), recalling `Cslib.Crypto.RSAOneWay.rsaKeyRecoveryHard`. -/
theorem rsa_oneWay_implies_keyRecoveryHard {gen : RSAGen} (h : RSAOneWay gen) :
    RSAKeyRecoveryHard gen :=
  h.rsaKeyRecoveryHard

/-- One-wayness of RSA implies hardness of computing Euler's totient `φ(N)`,
recalling `Cslib.Crypto.RSAOneWay.totientHard`. -/
theorem rsa_oneWay_implies_totientHard {gen : RSAGen} (h : RSAOneWay gen) :
    TotientHard gen :=
  h.totientHard

/-- One-wayness of RSA implies hardness of factoring the modulus `N = p * q`
(`paper.md:68`), recalling `Cslib.Crypto.RSAOneWay.modulusFactoringHard`. -/
theorem rsa_oneWay_implies_factoringHard {gen : RSAGen} (h : RSAOneWay gen) :
    ModulusFactoringHard (fun n ↦ (gen n).map RSADesc.modulus) :=
  h.modulusFactoringHard

/-! ### Worked RSA example (`paper.md:120–144`, Equation (10)) and non-degenerate witness -/

/-- The paper's worked RSA key (`paper.md:120–144`): `p = 2`, `q = 7`, `n = 14`,
`φ(14) = 6`, public key `(5, 14)`, and private key `(11, 14)`. -/
@[expose] def rsaExampleDesc : RSADesc where
  p := 2
  q := 7
  e := 5
  d := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

private lemma modInv_eq_of_modEq {e d m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime e m)
    (hdlt : d < m) (hmod : e * d ≡ 1 [MOD m]) :
    BinaryGcd.modInv e m = d := by
  have hcongr := (modInv_solution_iff hm hcop).mp hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt (BinaryGcd.modInv_lt hm)] at hcongr
  exact hcongr.symm

/-- Equation (10) and parameter values for the worked RSA example (`paper.md:120–126`):
`n = 2 * 7 = 14`, `φ(14) = (2 - 1) * (7 - 1) = 6`, and public key `(N, e) = (14, 5)`. -/
theorem rsaExample_params :
    rsaExampleDesc.modulus = 14 ∧
      rsaExampleDesc.totient = 6 ∧
      Nat.totient 14 = 6 ∧
      rsaExampleDesc.publicKey = ⟨14, 5⟩ :=
  ⟨rfl, rfl, by decide, rfl⟩

/-- Uniqueness of the public exponent `e = 5` in the paper's worked RSA example
(`paper.md:126`): `5` is the unique integer with `1 < e < 6` and `gcd(e, 6) = 1`. -/
theorem rsaExample_unique_e :
    ∀ e : ℕ, 1 < e → e < 6 → Nat.Coprime e 6 → e = 5 := by
  intro e h1 h6 hcop
  interval_cases e <;> simp_all [Nat.Coprime]

/-- The three candidate private exponents `d ∈ {5, 11, 17}` listed on `paper.md:126` all
satisfy `5 * d ≡ 1 [MOD 6]`, with minimal inverse `BinaryGcd.modInv 5 6 = 5`. -/
theorem rsaExample_private_exponents :
    5 * 5 ≡ 1 [MOD 6] ∧
      5 * 11 ≡ 1 [MOD 6] ∧
      5 * 17 ≡ 1 [MOD 6] ∧
      BinaryGcd.modInv 5 6 = 5 :=
  ⟨by decide, by decide, by decide,
    modInv_eq_of_modEq (by decide) (by decide) (by decide) (by decide)⟩

/-- Encryption step of the worked RSA example (`paper.md:126–136`, Equation (9)):
message `'B' = 2` encrypts via `C = 2 ^ 5 mod 14 = 32 mod 14 = 4` (`'D'`). -/
theorem rsaExample_encrypt_B :
    2 ^ 5 = 32 ∧ 32 % 14 = 4 ∧ rsaEncrypt 14 5 2 = 4 := by
  decide

/-- Decryption step of the worked RSA example (`paper.md:136–144`, Equation (11)):
ciphertext `4` (`'D'`) decrypts via `M = 4 ^ 11 mod 14 = 4,194,304 mod 14 = 2` (`'B'`). -/
theorem rsaExample_decrypt_D :
    4 ^ 11 = 4194304 ∧ 4194304 % 14 = 2 ∧ rsaDecrypt 14 11 4 = 2 := by
  decide

/-- Round-trip verification across all residues `m < 14` for `rsaExampleDesc`, including the
non-unit message `m = 2` (`gcd(2, 14) = 2 ≠ 1`). -/
theorem rsaExample_roundtrip_all (m : ℕ) (hm : m < 14) :
    rsaDecrypt 14 11 (rsaEncrypt 14 5 m) = m :=
  rsa_decrypt_encrypt rsaExampleDesc hm

/-- Non-degenerate odd-prime RSA witness (`p = 11`, `q = 13`, `n = 143`, `φ(143) = 120`,
`e = 7`, `d = 103`), constructed via `rsaKeyGen` and demonstrating `factorOfTotient` recovery. -/
@[expose] def rsaOddPrimeWitness : RSADesc :=
  rsaKeyGen 11 13 7 (by decide) (by decide) (by decide) (by decide)

/-- Verification of `rsaOddPrimeWitness`: `n = 143`, `φ(143) = 120`, `d = 103`,
round-trip on message `42`, and deterministic factor recovery `(13, 11)`. -/
theorem rsaOddPrimeWitness_spec :
    rsaOddPrimeWitness.modulus = 143 ∧
      rsaOddPrimeWitness.totient = 120 ∧
      rsaOddPrimeWitness.d = 103 ∧
      rsaDecrypt 143 103 (rsaEncrypt 143 7 42) = 42 ∧
      factorOfTotient 143 120 = (13, 11) := by
  have hd : rsaOddPrimeWitness.d = 103 :=
    modInv_eq_of_modEq (by decide) (by decide) (by decide) (by decide)
  have hrt : rsaDecrypt 143 103 (rsaEncrypt 143 7 42) = 42 := by
    have h := rsa_decrypt_encrypt rsaOddPrimeWitness (m := 42) (by decide)
    rw [hd] at h
    exact h
  have hfac : factorOfTotient 143 120 = (13, 11) :=
    (rsa_factor_from_totient rsaOddPrimeWitness).trans (by decide)
  exact ⟨rfl, rfl, hd, hrt, hfac⟩

end Papers.arxiv_2411_14451
