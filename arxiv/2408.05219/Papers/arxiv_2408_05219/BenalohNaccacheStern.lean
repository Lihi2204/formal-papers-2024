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

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

/-!
# Benaloh and Naccache–Stern (`arXiv:2408.05219`, Sections 2.9–2.10)

Formalizes the Benaloh (Section 2.9, `sec:benaloh`, `eq:benaloh_generic`–`eq:benaloh_scalar_3`)
and Naccache–Stern (Section 2.10, `sec:naccache`, `eq:naccache_generic`–`eq:naccache_scalar_3`)
additively homomorphic cryptosystems from Serengil and Ozpinar (`arXiv:2408.05219`).

## Formalization Note (Sections 2.9–2.10: parameter-role swap)

In classic Benaloh (`y ^ m * u ^ r mod n`) and Naccache–Stern (`g ^ m * r ^ σ mod n`), the
block-size exponent (`r`, resp. smooth `σ = ∏ pᵢ`) is a fixed public parameter and the base
(`u`, resp. `r`) is the per-encryption random unit, so ciphertext multiplication multiplies the
random bases (`u₁ * u₂`, resp. `r₁ * r₂`). In `main.tex:832–1014`, the equations instead keep the
base fixed and vary the exponent (`r₁, r₂` in Benaloh; `σ₁, σ₂` in Naccache–Stern, despite L939
referring in prose to "random keys `r₁` and `r₂`"). We formalize both:
1. the paper's literal fixed-base / varying-exponent equations (including decryption whenever the
   fixed base lies in the `r`-th, resp. `σ`-th, power subgroup, plus counterexamples showing why
   decryption fails if the base is not an `r`-th / `σ`-th power); and
2. the canonical fixed-exponent / varying-random-base Benaloh and Naccache–Stern schemes with full
   decryption correctness (including Chinese Remainder recovery modulo `σ = ∏ pᵢ`).

## Main definitions

* `Papers.arxiv_2408_05219.BenalohKey`, `Papers.arxiv_2408_05219.benalohPaperEncrypt`,
  `Papers.arxiv_2408_05219.benalohEncrypt`, `Papers.arxiv_2408_05219.benalohDecrypt`.
* `Papers.arxiv_2408_05219.NaccacheSternKey`,
  `Papers.arxiv_2408_05219.naccacheSternPaperEncrypt`,
  `Papers.arxiv_2408_05219.naccacheSternEncrypt`,
  `Papers.arxiv_2408_05219.naccacheSternDecryptFactor`,
  `Papers.arxiv_2408_05219.naccacheSternDecrypt`.

## Main results

* `Papers.arxiv_2408_05219.benalohPaper_add_homomorphic`,
  `Papers.arxiv_2408_05219.benalohPaper_scalar_mul`,
  `Papers.arxiv_2408_05219.benalohPaper_regen_ne_iff`,
  `Papers.arxiv_2408_05219.benaloh_decrypt_encrypt`,
  `Papers.arxiv_2408_05219.benaloh_decrypt_add_homomorphic`,
  `Papers.arxiv_2408_05219.benaloh_decrypt_scalar_mul`.
* `Papers.arxiv_2408_05219.naccacheSternPaper_add_homomorphic`,
  `Papers.arxiv_2408_05219.naccacheSternPaper_scalar_mul`,
  `Papers.arxiv_2408_05219.naccacheSternPaper_regen_ne_iff`,
  `Papers.arxiv_2408_05219.naccacheStern_decryptFactor_encrypt`,
  `Papers.arxiv_2408_05219.naccacheStern_decrypt_encrypt`,
  `Papers.arxiv_2408_05219.naccacheStern_decrypt_add_homomorphic`,
  `Papers.arxiv_2408_05219.naccacheStern_decrypt_scalar_mul`.
-/

public section

namespace Papers.arxiv_2408_05219

private theorem pow_eq_pow_of_lt_orderOf' {G : Type*} [Group G] {g : G} {a b : ℕ}
    (ha : a < orderOf g) (hb : b < orderOf g) (h : g ^ a = g ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

private theorem find_range_unique {N a : ℕ} (ha : a < N) (P : ℕ → Bool)
    (hP : ∀ j < N, P j = true ↔ j = a) :
    (List.range N).find? P = some a := by
  have hfind : ∀ k ≤ N, a < k → (List.range k).find? P = some a := by
    intro k hk hak
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.find?_append]
      by_cases hlt : a < k
      · rw [ih (by omega) hlt]
        rfl
      · have hak_eq : a = k := by omega
        subst hak_eq
        have hnone : (List.range a).find? P = none := by
          rw [List.find?_eq_none]
          intro j hj hPj
          rw [List.mem_range] at hj
          have := (hP j (lt_trans hj ha)).mp hPj
          omega
        have hPa : P a = true := (hP a ha).mpr rfl
        simp [hnone, hPa]
  exact hfind N (le_refl N) ha

/-! ### Section 2.9: Benaloh Cryptosystem -/

/-- Key parameters for the Benaloh cryptosystem (`p, q` distinct primes, block size `r > 1`
dividing `p - 1` with `gcd(r, (p - 1) / r) = gcd(r, q - 1) = 1`, and `y ∈ (ZMod (p * q))ˣ`
whose `φ(n) / r`-th power has exact order `r`). -/
@[ext] structure BenalohKey where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- Block size `r > 1`. -/
  r : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Primality of `q`. -/
  hq : q.Prime
  /-- Distinctness of `p` and `q`. -/
  hpq : p ≠ q
  /-- `1 < r`. -/
  hr : 1 < r
  /-- `r ∣ p - 1`. -/
  hrp : r ∣ p - 1
  /-- `gcd(r, (p - 1) / r) = 1`. -/
  hcop_p : r.Coprime ((p - 1) / r)
  /-- `gcd(r, q - 1) = 1`. -/
  hcop_q : r.Coprime (q - 1)
  /-- Public base `y ∈ (ZMod (p * q))ˣ`. -/
  y : (ZMod (p * q))ˣ
  /-- `y ^ (φ(n) / r)` has exact order `r` in `(ZMod (p * q))ˣ`. -/
  hy : orderOf (y ^ ((p - 1) * (q - 1) / r)) = r

namespace BenalohKey

/-- Modulus `n = p * q`. -/
abbrev modulus (key : BenalohKey) : ℕ := key.p * key.q

/-- Euler totient `(p - 1) * (q - 1)`. -/
abbrev totient (key : BenalohKey) : ℕ := (key.p - 1) * (key.q - 1)

/-- `key.modulus.totient = key.totient`. -/
theorem totient_eq (key : BenalohKey) : key.modulus.totient = key.totient := by
  rw [modulus, Nat.totient_mul ((Nat.coprime_primes key.hp key.hq).mpr key.hpq),
    Nat.totient_prime key.hp, Nat.totient_prime key.hq]

/-- `key.r ∣ key.totient`. -/
theorem r_dvd_totient (key : BenalohKey) : key.r ∣ key.totient :=
  dvd_mul_of_dvd_left key.hrp (key.q - 1)

/-- Decryption base `x = y ^ (φ(n) / r)` of order `r` in `(ZMod n)ˣ`. -/
def decBase (key : BenalohKey) : (ZMod key.modulus)ˣ :=
  key.y ^ (key.totient / key.r)

/-- `key.decBase ^ key.r = 1`. -/
theorem decBase_pow_r (key : BenalohKey) : key.decBase ^ key.r = 1 := by
  rw [← key.hy]
  exact pow_orderOf_eq_one key.decBase

end BenalohKey

/-- Paper's literal Benaloh encryption formula `ε(m, r) = (y ^ m * u ^ r) mod n` with fixed `y, u`
and varying exponent `r` (`main.tex`, `eq:benaloh_generic`, L834). -/
def benalohPaperEncrypt (n : ℕ) (y u : ZMod n) (m r : ℕ) : ZMod n :=
  y ^ m * u ^ r

/-- **Paper's literal Benaloh additive homomorphism** (`main.tex`, `eq:benaloh_c1_times_c2`–
`eq:benaloh_summary`). -/
theorem benalohPaper_add_homomorphic (n : ℕ) (y u : ZMod n) (m₁ m₂ r₁ r₂ : ℕ) :
    benalohPaperEncrypt n y u m₁ r₁ * benalohPaperEncrypt n y u m₂ r₂ =
      benalohPaperEncrypt n y u (m₁ + m₂) (r₁ + r₂) := by
  simp only [benalohPaperEncrypt, pow_add]
  ring

/-- **Paper's literal Benaloh scalar multiplication** (`main.tex`, `eq:benaloh_scalar_1`–
`eq:benaloh_scalar_3`). -/
theorem benalohPaper_scalar_mul (n : ℕ) (y u : ZMod n) (m₁ r₁ k : ℕ) :
    (benalohPaperEncrypt n y u m₁ r₁) ^ k = benalohPaperEncrypt n y u (m₁ * k) (r₁ * k) := by
  simp only [benalohPaperEncrypt, mul_pow, ← pow_mul]

/-- **Sharp characterization of paper's Benaloh ciphertext regeneration** (clarifying `main.tex`,
`eq:benaloh_neutral_1`): for units `y, u`, multiplying by `ε(0, r₂)` changes the ciphertext iff
`u ^ r₂ ≠ 1`. -/
theorem benalohPaper_regen_ne_iff (n : ℕ) (y u : (ZMod n)ˣ) (m₁ r₁ r₂ : ℕ) :
    benalohPaperEncrypt n y u m₁ r₁ * benalohPaperEncrypt n y u 0 r₂ ≠
        benalohPaperEncrypt n y u m₁ r₁ ↔
      (u : ZMod n) ^ r₂ ≠ 1 := by
  have hc_unit : IsUnit (benalohPaperEncrypt n y u m₁ r₁) :=
    (y.isUnit.pow m₁).mul (u.isUnit.pow r₁)
  have hzero : benalohPaperEncrypt n y u 0 r₂ = (u : ZMod n) ^ r₂ := by
    simp only [benalohPaperEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-- Canonical Benaloh encryption `ε(m, u) = (y ^ m * u ^ r) mod n` with fixed public block size `r`
and per-encryption random factor `u`. -/
def benalohEncrypt (n r : ℕ) (y u : ZMod n) (m : ℕ) : ZMod n :=
  y ^ m * u ^ r

/-- Raw Benaloh decryption `c ^ (φ(n) / r)` in `ZMod n`, eliminating the `r`-th power randomness
and yielding `x ^ m` where `x = y ^ (φ(n) / r)`. -/
def benalohDecryptRaw (key : BenalohKey) (c : ZMod key.modulus) : ZMod key.modulus :=
  c ^ (key.totient / key.r)

/-- Full Benaloh decryption recovering `m ∈ {0, ..., r - 1}` by discrete logarithm in the
order-`r` subgroup generated by `key.decBase` (`main.tex`, L884). -/
def benalohDecrypt (key : BenalohKey) (c : ZMod key.modulus) : Option ℕ :=
  (List.range key.r).find? (fun m ↦ decide ((key.decBase : ZMod key.modulus) ^ m =
    benalohDecryptRaw key c))

/-- **Canonical Benaloh additive homomorphism**: multiplying ciphertexts encrypts `m₁ + m₂` with
randomness `u₁ * u₂`. -/
theorem benaloh_add_homomorphic (n r : ℕ) (y u₁ u₂ : ZMod n) (m₁ m₂ : ℕ) :
    benalohEncrypt n r y u₁ m₁ * benalohEncrypt n r y u₂ m₂ =
      benalohEncrypt n r y (u₁ * u₂) (m₁ + m₂) := by
  simp only [benalohEncrypt, pow_add, mul_pow]
  ring

/-- **Canonical Benaloh scalar multiplication**: raising a ciphertext to the `k`-th power encrypts
`m₁ * k` with randomness `u₁ ^ k`. -/
theorem benaloh_scalar_mul (n r : ℕ) (y u₁ : ZMod n) (m₁ k : ℕ) :
    (benalohEncrypt n r y u₁ m₁) ^ k = benalohEncrypt n r y (u₁ ^ k) (m₁ * k) := by
  simp only [benalohEncrypt, mul_pow, ← pow_mul, mul_comm r k]

/-- **Raw Benaloh decryption correctness**: for any unit randomness `u`, `benalohDecryptRaw`
recovers `key.decBase ^ m`. -/
theorem benaloh_decryptRaw_encrypt (key : BenalohKey) (u : (ZMod key.modulus)ˣ) (m : ℕ) :
    benalohDecryptRaw key (benalohEncrypt key.modulus key.r key.y u m) =
      (key.decBase : ZMod key.modulus) ^ m := by
  have heuler : (u : ZMod key.modulus) ^ key.totient = 1 := by
    have h := congrArg Units.val (ZMod.pow_totient u)
    simpa only [key.totient_eq, Units.val_pow_eq_pow_val, Units.val_one] using h
  rw [benalohDecryptRaw, benalohEncrypt, mul_pow, ← pow_mul (key.y : ZMod key.modulus),
    mul_comm m, pow_mul, ← pow_mul (u : ZMod key.modulus),
    Nat.mul_div_cancel' key.r_dvd_totient, heuler, mul_one]
  rfl

/-- **Full Benaloh decryption correctness**: for any plaintext `m : ℕ` and unit randomness `u`,
`benalohDecrypt` returns `some (m % key.r)`. -/
theorem benaloh_decrypt_encrypt (key : BenalohKey) (u : (ZMod key.modulus)ˣ) (m : ℕ) :
    benalohDecrypt key (benalohEncrypt key.modulus key.r key.y u m) = some (m % key.r) := by
  rw [benalohDecrypt, benaloh_decryptRaw_encrypt]
  have hrpos : 0 < key.r := lt_trans Nat.zero_lt_one key.hr
  apply find_range_unique (Nat.mod_lt m hrpos)
  intro j hj
  simp only [decide_eq_true_eq]
  have hpow_mod : (key.decBase : ZMod key.modulus) ^ m =
      (key.decBase : ZMod key.modulus) ^ (m % key.r) := by
    have hu : key.decBase ^ m = key.decBase ^ (m % key.r) := by
      rw [← key.hy]
      exact pow_eq_pow_mod m (pow_orderOf_eq_one key.decBase)
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hu
  rw [hpow_mod]
  constructor
  · intro heq
    have hu : key.decBase ^ j = key.decBase ^ (m % key.r) :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using heq)
    exact pow_eq_pow_of_lt_orderOf' (key.hy.symm ▸ hj) (key.hy.symm ▸ Nat.mod_lt m hrpos) hu
  · rintro rfl
    rfl

/-- **Benaloh homomorphic addition under decryption**. -/
theorem benaloh_decrypt_add_homomorphic (key : BenalohKey) (u₁ u₂ : (ZMod key.modulus)ˣ)
    (m₁ m₂ : ℕ) :
    benalohDecrypt key
        (benalohEncrypt key.modulus key.r key.y u₁ m₁ *
          benalohEncrypt key.modulus key.r key.y u₂ m₂) =
      some ((m₁ + m₂) % key.r) := by
  rw [benaloh_add_homomorphic]
  exact benaloh_decrypt_encrypt key (u₁ * u₂) (m₁ + m₂)

/-- **Benaloh scalar multiplication under decryption** (`main.tex`, L925). -/
theorem benaloh_decrypt_scalar_mul (key : BenalohKey) (u₁ : (ZMod key.modulus)ˣ) (m₁ k : ℕ) :
    benalohDecrypt key ((benalohEncrypt key.modulus key.r key.y u₁ m₁) ^ k) =
      some ((m₁ * k) % key.r) := by
  rw [benaloh_scalar_mul]
  exact benaloh_decrypt_encrypt key (u₁ ^ k) (m₁ * k)

/-- **Benaloh ciphertext regeneration preserves decryption** (`main.tex`, `eq:benaloh_neutral_2`).
-/
theorem benaloh_regen_decrypt (key : BenalohKey) (u₁ u₂ : (ZMod key.modulus)ˣ) (m₁ : ℕ) :
    benalohDecrypt key
        (benalohEncrypt key.modulus key.r key.y u₁ m₁ *
          benalohEncrypt key.modulus key.r key.y u₂ 0) =
      benalohDecrypt key (benalohEncrypt key.modulus key.r key.y u₁ m₁) := by
  rw [benaloh_decrypt_add_homomorphic, Nat.add_zero, benaloh_decrypt_encrypt]

/-- **Sharp characterization of canonical Benaloh ciphertext regeneration**: multiplying by
`ε(0, u₂)` changes the ciphertext iff `u₂ ^ r ≠ 1`. -/
theorem benaloh_regen_ne_iff (n r : ℕ) (y u₁ u₂ : (ZMod n)ˣ) (m₁ : ℕ) :
    benalohEncrypt n r y u₁ m₁ * benalohEncrypt n r y u₂ 0 ≠ benalohEncrypt n r y u₁ m₁ ↔
      (u₂ : ZMod n) ^ r ≠ 1 := by
  have hc_unit : IsUnit (benalohEncrypt n r y u₁ m₁) :=
    (y.isUnit.pow m₁).mul (u₁.isUnit.pow r)
  have hzero : benalohEncrypt n r y u₂ 0 = (u₂ : ZMod n) ^ r := by
    simp only [benalohEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-- When the fixed base `u` in the paper's Benaloh formula is an `r`-th power `v ^ key.r`,
Benaloh decryption recovers `m % key.r` for every exponent `r₁` (`eq:benaloh_neutral_2`). -/
theorem benalohPaper_decrypt_of_pow (key : BenalohKey) (v : (ZMod key.modulus)ˣ) (m r₁ : ℕ) :
    benalohDecrypt key (benalohPaperEncrypt key.modulus key.y ((v : ZMod key.modulus) ^ key.r)
        m r₁) =
      some (m % key.r) := by
  have heq : benalohPaperEncrypt key.modulus key.y ((v : ZMod key.modulus) ^ key.r) m r₁ =
      benalohEncrypt key.modulus key.r key.y (v ^ r₁) m := by
    simp only [benalohPaperEncrypt, benalohEncrypt, ← pow_mul, mul_comm key.r r₁]
  rw [heq]
  exact benaloh_decrypt_encrypt key (v ^ r₁) m

/-! ### Section 2.10: Naccache–Stern Cryptosystem -/

/-- Key parameters for the Naccache–Stern cryptosystem: distinct primes `p, q`, a finset `factors`
of distinct primes whose product `σ = ∏ s ∈ factors, s` divides `φ(p * q)` with
`gcd(σ, φ(p * q) / σ) = 1`, and `g ∈ (ZMod (p * q))ˣ` whose `φ(n) / s`-th power has exact order
`s` for every `s ∈ factors`. -/
@[ext] structure NaccacheSternKey where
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
  /-- Finset of distinct small primes `p₁, ..., p_k` defining the smooth plaintext modulus `σ`. -/
  factors : Finset ℕ
  /-- Every element of `factors` is prime. -/
  hfactors_prime : ∀ s ∈ factors, s.Prime
  /-- `σ = ∏ s ∈ factors, s` divides `(p - 1) * (q - 1)`. -/
  hfactors_dvd : (∏ s ∈ factors, s) ∣ (p - 1) * (q - 1)
  /-- `gcd(σ, φ(n) / σ) = 1`. -/
  hcop : (∏ s ∈ factors, s).Coprime ((p - 1) * (q - 1) / ∏ s ∈ factors, s)
  /-- Public generator `g ∈ (ZMod (p * q))ˣ`. -/
  g : (ZMod (p * q))ˣ
  /-- For every prime factor `s ∈ factors`, `g ^ (φ(n) / s)` has exact order `s`. -/
  hg : ∀ s ∈ factors, orderOf (g ^ ((p - 1) * (q - 1) / s)) = s

namespace NaccacheSternKey

/-- Modulus `n = p * q`. -/
abbrev modulus (key : NaccacheSternKey) : ℕ := key.p * key.q

/-- Euler totient `(p - 1) * (q - 1)`. -/
abbrev totient (key : NaccacheSternKey) : ℕ := (key.p - 1) * (key.q - 1)

/-- Smooth plaintext modulus `σ = ∏ s ∈ factors, s`. -/
abbrev sigma (key : NaccacheSternKey) : ℕ := ∏ s ∈ key.factors, s

/-- `key.modulus.totient = key.totient`. -/
theorem totient_eq (key : NaccacheSternKey) : key.modulus.totient = key.totient := by
  rw [modulus, Nat.totient_mul ((Nat.coprime_primes key.hp key.hq).mpr key.hpq),
    Nat.totient_prime key.hp, Nat.totient_prime key.hq]

/-- `0 < key.sigma`. -/
theorem sigma_pos (key : NaccacheSternKey) : 0 < key.sigma :=
  Finset.prod_pos fun s hs ↦ (key.hfactors_prime s hs).pos

/-- Every `s ∈ key.factors` divides `key.sigma`. -/
theorem factor_dvd_sigma (key : NaccacheSternKey) {s : ℕ} (hs : s ∈ key.factors) :
    s ∣ key.sigma :=
  Finset.dvd_prod_of_mem _ hs

/-- Every `s ∈ key.factors` divides `key.totient`. -/
theorem factor_dvd_totient (key : NaccacheSternKey) {s : ℕ} (hs : s ∈ key.factors) :
    s ∣ key.totient :=
  dvd_trans (key.factor_dvd_sigma hs) key.hfactors_dvd

/-- Per-factor decryption base `g ^ (φ(n) / s)` in `(ZMod n)ˣ`. -/
def factorBase (key : NaccacheSternKey) (s : ℕ) : (ZMod key.modulus)ˣ :=
  key.g ^ (key.totient / s)

end NaccacheSternKey

/-- Paper's literal Naccache–Stern encryption formula `ε(m, σ) = (g ^ m * r ^ σ) mod n` with fixed
`g, r` and varying exponent `σ` (`main.tex`, `eq:naccache_generic`, L936). -/
def naccacheSternPaperEncrypt (n : ℕ) (g r : ZMod n) (m σ : ℕ) : ZMod n :=
  g ^ m * r ^ σ

/-- **Paper's literal Naccache–Stern additive homomorphism** (`main.tex`,
`eq:naccache_c1_times_c2`–`eq:naccache_summary`). -/
theorem naccacheSternPaper_add_homomorphic (n : ℕ) (g r : ZMod n) (m₁ m₂ σ₁ σ₂ : ℕ) :
    naccacheSternPaperEncrypt n g r m₁ σ₁ * naccacheSternPaperEncrypt n g r m₂ σ₂ =
      naccacheSternPaperEncrypt n g r (m₁ + m₂) (σ₁ + σ₂) := by
  simp only [naccacheSternPaperEncrypt, pow_add]
  ring

/-- **Paper's literal Naccache–Stern scalar multiplication** (`main.tex`,
`eq:naccache_scalar_1`–`eq:naccache_scalar_3`). -/
theorem naccacheSternPaper_scalar_mul (n : ℕ) (g r : ZMod n) (m₁ σ k : ℕ) :
    (naccacheSternPaperEncrypt n g r m₁ σ) ^ k =
      naccacheSternPaperEncrypt n g r (m₁ * k) (σ * k) := by
  simp only [naccacheSternPaperEncrypt, mul_pow, ← pow_mul]

/-- **Sharp characterization of paper's Naccache–Stern ciphertext regeneration** (clarifying
`main.tex`, `eq:naccache_neutral_1`): for units `g, r`, multiplying by `ε(0, σ₂)` changes the
ciphertext iff `r ^ σ₂ ≠ 1`. -/
theorem naccacheSternPaper_regen_ne_iff (n : ℕ) (g r : (ZMod n)ˣ) (m₁ σ₁ σ₂ : ℕ) :
    naccacheSternPaperEncrypt n g r m₁ σ₁ * naccacheSternPaperEncrypt n g r 0 σ₂ ≠
        naccacheSternPaperEncrypt n g r m₁ σ₁ ↔
      (r : ZMod n) ^ σ₂ ≠ 1 := by
  have hc_unit : IsUnit (naccacheSternPaperEncrypt n g r m₁ σ₁) :=
    (g.isUnit.pow m₁).mul (r.isUnit.pow σ₁)
  have hzero : naccacheSternPaperEncrypt n g r 0 σ₂ = (r : ZMod n) ^ σ₂ := by
    simp only [naccacheSternPaperEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-- Canonical Naccache–Stern encryption `ε(m, r) = (g ^ m * r ^ σ) mod n` with fixed smooth
exponent `σ` and per-encryption random unit `r`. -/
def naccacheSternEncrypt (n σ : ℕ) (g r : ZMod n) (m : ℕ) : ZMod n :=
  g ^ m * r ^ σ

/-- Per-factor Naccache–Stern decryption for a prime factor `s ∈ key.factors`, recovering
`m % s` via discrete logarithm in the order-`s` subgroup generated by `g ^ (φ(n) / s)`. -/
def naccacheSternDecryptFactor (key : NaccacheSternKey) (s : ℕ) (c : ZMod key.modulus) :
    Option ℕ :=
  (List.range s).find? (fun j ↦ decide ((key.factorBase s : ZMod key.modulus) ^ j =
    c ^ (key.totient / s)))

/-- Full Naccache–Stern decryption recovering the unique `m ∈ {0, ..., σ - 1}` consistent with
all per-factor residues `m % s` (`s ∈ key.factors`) by the Chinese Remainder Theorem. -/
noncomputable def naccacheSternDecrypt (key : NaccacheSternKey) (c : ZMod key.modulus) :
    Option ℕ :=
  (List.range key.sigma).find? (fun m ↦
    key.factors.toList.all (fun s ↦ naccacheSternDecryptFactor key s c == some (m % s)))

/-- **Canonical Naccache–Stern additive homomorphism**: multiplying ciphertexts encrypts
`m₁ + m₂` with randomness `r₁ * r₂`. -/
theorem naccacheStern_add_homomorphic (n σ : ℕ) (g r₁ r₂ : ZMod n) (m₁ m₂ : ℕ) :
    naccacheSternEncrypt n σ g r₁ m₁ * naccacheSternEncrypt n σ g r₂ m₂ =
      naccacheSternEncrypt n σ g (r₁ * r₂) (m₁ + m₂) := by
  simp only [naccacheSternEncrypt, pow_add, mul_pow]
  ring

/-- **Canonical Naccache–Stern scalar multiplication**: raising a ciphertext to the `k`-th power
encrypts `m₁ * k` with randomness `r₁ ^ k`. -/
theorem naccacheStern_scalar_mul (n σ : ℕ) (g r₁ : ZMod n) (m₁ k : ℕ) :
    (naccacheSternEncrypt n σ g r₁ m₁) ^ k = naccacheSternEncrypt n σ g (r₁ ^ k) (m₁ * k) := by
  simp only [naccacheSternEncrypt, mul_pow, ← pow_mul, mul_comm σ k]

/-- **Per-factor Naccache–Stern decryption correctness**: for every prime factor `s ∈ key.factors`
and any unit randomness `r`, `naccacheSternDecryptFactor` recovers `some (m % s)`. -/
theorem naccacheStern_decryptFactor_encrypt (key : NaccacheSternKey) {s : ℕ}
    (hs : s ∈ key.factors) (r : (ZMod key.modulus)ˣ) (m : ℕ) :
    naccacheSternDecryptFactor key s
        (naccacheSternEncrypt key.modulus key.sigma key.g r m) =
      some (m % s) := by
  have hs_pos : 0 < s := (key.hfactors_prime s hs).pos
  have hord : orderOf (key.factorBase s) = s := key.hg s hs
  have heuler : (r : ZMod key.modulus) ^ key.totient = 1 := by
    have h := congrArg Units.val (ZMod.pow_totient r)
    simpa only [key.totient_eq, Units.val_pow_eq_pow_val, Units.val_one] using h
  have hr_kill : ((r : ZMod key.modulus) ^ key.sigma) ^ (key.totient / s) = 1 := by
    obtain ⟨t, ht⟩ := key.factor_dvd_sigma hs
    rw [← pow_mul, ht, show s * t * (key.totient / s) = key.totient * t by
      have hdiv := Nat.mul_div_cancel' (key.factor_dvd_totient hs)
      calc s * t * (key.totient / s) = s * (key.totient / s) * t := by ring
        _ = key.totient * t := by rw [hdiv],
      pow_mul, heuler, one_pow]
  have hc_pow : (naccacheSternEncrypt key.modulus key.sigma key.g r m) ^ (key.totient / s) =
      (key.factorBase s : ZMod key.modulus) ^ (m % s) := by
    rw [naccacheSternEncrypt, mul_pow, hr_kill, mul_one, ← pow_mul (key.g : ZMod key.modulus),
      mul_comm m, pow_mul]
    have hu : key.factorBase s ^ m = key.factorBase s ^ (m % s) := by
      have h1 : key.factorBase s ^ m = key.factorBase s ^ (m % orderOf (key.factorBase s)) :=
        pow_eq_pow_mod m (pow_orderOf_eq_one (key.factorBase s))
      rwa [hord] at h1
    simpa only [NaccacheSternKey.factorBase, Units.val_pow_eq_pow_val] using congrArg Units.val hu
  rw [naccacheSternDecryptFactor, hc_pow]
  apply find_range_unique (Nat.mod_lt m hs_pos)
  intro j hj
  simp only [decide_eq_true_eq]
  constructor
  · intro heq
    have hu : key.factorBase s ^ j = key.factorBase s ^ (m % s) :=
      Units.ext (by simpa only [Units.val_pow_eq_pow_val] using heq)
    exact pow_eq_pow_of_lt_orderOf' (hord.symm ▸ hj) (hord.symm ▸ Nat.mod_lt m hs_pos) hu
  · rintro rfl
    rfl

private theorem prod_dvd_of_prime_dvd {S : Finset ℕ} (hprime : ∀ s ∈ S, s.Prime) {d : ℕ}
    (hd : ∀ s ∈ S, s ∣ d) : (∏ s ∈ S, s) ∣ d := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a S)
    have hS_prime : ∀ s ∈ S, s.Prime := fun s hs ↦ hprime s (Finset.mem_insert_of_mem hs)
    have hcop : a.Coprime (∏ s ∈ S, s) :=
      Nat.Coprime.prod_right fun s hs ↦
        (Nat.coprime_primes ha_prime (hS_prime s hs)).mpr (fun heq ↦ ha (heq ▸ hs))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a S))
      (ih hS_prime fun s hs ↦ hd s (Finset.mem_insert_of_mem hs))

/-- **Full Naccache–Stern decryption correctness (CRT reconstruction modulo `σ`)**: for any
plaintext `m : ℕ` and unit randomness `r`, `naccacheSternDecrypt` recovers `some (m % key.sigma)`.
-/
theorem naccacheStern_decrypt_encrypt (key : NaccacheSternKey) (r : (ZMod key.modulus)ˣ)
    (m : ℕ) :
    naccacheSternDecrypt key (naccacheSternEncrypt key.modulus key.sigma key.g r m) =
      some (m % key.sigma) := by
  rw [naccacheSternDecrypt]
  apply find_range_unique (Nat.mod_lt m key.sigma_pos)
  intro j hj
  rw [List.all_eq_true]
  constructor
  · intro hall
    have hmod_all : ∀ s ∈ key.factors, j ≡ m % key.sigma [MOD s] := by
      intro s hs
      have hspec := hall s (Finset.mem_toList.mpr hs)
      rw [naccacheStern_decryptFactor_encrypt key hs r m] at hspec
      simp only [beq_iff_eq, Option.some.injEq] at hspec
      have hms : m % key.sigma % s = m % s := Nat.mod_mod_of_dvd m (key.factor_dvd_sigma hs)
      rw [Nat.ModEq, hms, hspec]
    have hdvd_diff : ∀ s ∈ key.factors, s ∣ (j + m % key.sigma - 2 * min j (m % key.sigma)) := by
      intro s hs
      have hms := hmod_all s hs
      rcases le_total j (m % key.sigma) with hle | hle
      · rw [min_eq_left hle, show j + m % key.sigma - 2 * j = m % key.sigma - j by omega]
        exact (Nat.modEq_iff_dvd' hle).mp hms
      · rw [min_eq_right hle, show j + m % key.sigma - 2 * (m % key.sigma) = j - m % key.sigma
          by omega]
        exact (Nat.modEq_iff_dvd' hle).mp hms.symm
    have hsig_dvd : key.sigma ∣ (j + m % key.sigma - 2 * min j (m % key.sigma)) :=
      prod_dvd_of_prime_dvd key.hfactors_prime hdvd_diff
    have hlt_diff : j + m % key.sigma - 2 * min j (m % key.sigma) < key.sigma := by
      have hm_lt : m % key.sigma < key.sigma := Nat.mod_lt m key.sigma_pos
      rcases le_total j (m % key.sigma) with hle | hle
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right hle]; omega
    have hzero : j + m % key.sigma - 2 * min j (m % key.sigma) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hsig_dvd hlt_diff
    rcases le_total j (m % key.sigma) with hle | hle
    · rw [min_eq_left hle] at hzero; omega
    · rw [min_eq_right hle] at hzero; omega
  · rintro rfl s hs
    have hs' : s ∈ key.factors := Finset.mem_toList.mp hs
    rw [naccacheStern_decryptFactor_encrypt key hs' r m,
      Nat.mod_mod_of_dvd m (key.factor_dvd_sigma hs')]
    simp

/-- **Naccache–Stern homomorphic addition under decryption**. -/
theorem naccacheStern_decrypt_add_homomorphic (key : NaccacheSternKey)
    (r₁ r₂ : (ZMod key.modulus)ˣ) (m₁ m₂ : ℕ) :
    naccacheSternDecrypt key
        (naccacheSternEncrypt key.modulus key.sigma key.g r₁ m₁ *
          naccacheSternEncrypt key.modulus key.sigma key.g r₂ m₂) =
      some ((m₁ + m₂) % key.sigma) := by
  rw [naccacheStern_add_homomorphic]
  exact naccacheStern_decrypt_encrypt key (r₁ * r₂) (m₁ + m₂)

/-- **Naccache–Stern scalar multiplication under decryption** (`main.tex`, L1014). -/
theorem naccacheStern_decrypt_scalar_mul (key : NaccacheSternKey) (r₁ : (ZMod key.modulus)ˣ)
    (m₁ k : ℕ) :
    naccacheSternDecrypt key ((naccacheSternEncrypt key.modulus key.sigma key.g r₁ m₁) ^ k) =
      some ((m₁ * k) % key.sigma) := by
  rw [naccacheStern_scalar_mul]
  exact naccacheStern_decrypt_encrypt key (r₁ ^ k) (m₁ * k)

/-- **Naccache–Stern ciphertext regeneration preserves decryption** (`main.tex`,
`eq:naccache_neutral_2`). -/
theorem naccacheStern_regen_decrypt (key : NaccacheSternKey) (r₁ r₂ : (ZMod key.modulus)ˣ)
    (m₁ : ℕ) :
    naccacheSternDecrypt key
        (naccacheSternEncrypt key.modulus key.sigma key.g r₁ m₁ *
          naccacheSternEncrypt key.modulus key.sigma key.g r₂ 0) =
      naccacheSternDecrypt key (naccacheSternEncrypt key.modulus key.sigma key.g r₁ m₁) := by
  rw [naccacheStern_decrypt_add_homomorphic, Nat.add_zero, naccacheStern_decrypt_encrypt]

/-- **Sharp characterization of canonical Naccache–Stern ciphertext regeneration**: multiplying by
`ε(0, r₂)` changes the ciphertext iff `r₂ ^ σ ≠ 1`. -/
theorem naccacheStern_regen_ne_iff (n σ : ℕ) (g r₁ r₂ : (ZMod n)ˣ) (m₁ : ℕ) :
    naccacheSternEncrypt n σ g r₁ m₁ * naccacheSternEncrypt n σ g r₂ 0 ≠
        naccacheSternEncrypt n σ g r₁ m₁ ↔
      (r₂ : ZMod n) ^ σ ≠ 1 := by
  have hc_unit : IsUnit (naccacheSternEncrypt n σ g r₁ m₁) :=
    (g.isUnit.pow m₁).mul (r₁.isUnit.pow σ)
  have hzero : naccacheSternEncrypt n σ g r₂ 0 = (r₂ : ZMod n) ^ σ := by
    simp only [naccacheSternEncrypt, pow_zero, one_mul]
  rw [hzero, not_iff_not]
  constructor
  · intro heq
    exact hc_unit.mul_left_cancel (by simpa only [mul_one] using heq)
  · intro h1
    rw [h1, mul_one]

/-- When the fixed base `r` in the paper's Naccache–Stern formula is a `σ`-th power
`v ^ key.sigma`, Naccache–Stern decryption recovers `m % key.sigma` for every exponent `σ₁`
(`eq:naccache_neutral_2`). -/
theorem naccacheSternPaper_decrypt_of_pow (key : NaccacheSternKey) (v : (ZMod key.modulus)ˣ)
    (m σ₁ : ℕ) :
    naccacheSternDecrypt key
        (naccacheSternPaperEncrypt key.modulus key.g ((v : ZMod key.modulus) ^ key.sigma) m σ₁) =
      some (m % key.sigma) := by
  have heq : naccacheSternPaperEncrypt key.modulus key.g ((v : ZMod key.modulus) ^ key.sigma) m σ₁ =
      naccacheSternEncrypt key.modulus key.sigma key.g (v ^ σ₁) m := by
    simp only [naccacheSternPaperEncrypt, naccacheSternEncrypt, ← pow_mul, mul_comm key.sigma σ₁]
  rw [heq]
  exact naccacheStern_decrypt_encrypt key (v ^ σ₁) m

/-! ### Non-vacuity, Counterexamples, and Negative Homomorphism Claims -/

private theorem orderOf_two_pow_20_mod_77 :
    orderOf ((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 (7 * 11))) ^
      ((7 - 1) * (11 - 1) / 3)) = 3 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl <;> decide

private theorem orderOf_two_pow_12_mod_77 :
    orderOf ((ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 (7 * 11))) ^
      ((7 - 1) * (11 - 1) / 5)) = 5 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl <;> decide

/-- Concrete non-degenerate Benaloh key (`p = 7`, `q = 11`, `n = 77`, `r = 3`, `y = 2`). -/
def benalohSampleKey : BenalohKey where
  p := 7
  q := 11
  r := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  hr := by decide
  hrp := by decide
  hcop_p := by decide
  hcop_q := by decide
  y := ZMod.unitOfCoprime 2 (by decide)
  hy := orderOf_two_pow_20_mod_77

/-- Concrete non-degenerate multi-prime Naccache–Stern key (`p = 7`, `q = 11`, `n = 77`,
`factors = {3, 5}`, `σ = 15`, `g = 2`). -/
def naccacheSternSampleKey : NaccacheSternKey where
  p := 7
  q := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  factors := {3, 5}
  hfactors_prime := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  hfactors_dvd := by decide
  hcop := by decide
  g := ZMod.unitOfCoprime 2 (by decide)
  hg := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact orderOf_two_pow_20_mod_77
    · exact orderOf_two_pow_12_mod_77

/-- Non-vacuity witness for Benaloh and multi-prime Naccache–Stern encryption, decryption, and
additive homomorphism on `benalohSampleKey` (`r = 3`) and `naccacheSternSampleKey` (`σ = 15`). -/
theorem benaloh_naccacheStern_nonvacuity :
    ∃ (bk : BenalohKey) (nk : NaccacheSternKey)
      (u₁ u₂ : (ZMod bk.modulus)ˣ) (r₁ r₂ : (ZMod nk.modulus)ˣ),
      2 < bk.r ∧ 1 < nk.factors.card ∧
      benalohDecrypt bk
        (benalohEncrypt bk.modulus bk.r bk.y u₁ 1 *
          benalohEncrypt bk.modulus bk.r bk.y u₂ 1) = some 2 ∧
      naccacheSternDecrypt nk
        (naccacheSternEncrypt nk.modulus nk.sigma nk.g r₁ 4 *
          naccacheSternEncrypt nk.modulus nk.sigma nk.g r₂ 7) =
        some 11 := by
  refine ⟨benalohSampleKey, naccacheSternSampleKey,
    ZMod.unitOfCoprime 3 (by decide), ZMod.unitOfCoprime 5 (by decide),
    ZMod.unitOfCoprime 3 (by decide), ZMod.unitOfCoprime 5 (by decide),
    by decide, by decide, ?_, ?_⟩
  · rw [benaloh_decrypt_add_homomorphic]
    rfl
  · rw [naccacheStern_decrypt_add_homomorphic]
    rfl

/-- **Counterexample to unconditional `eq:benaloh_neutral_1`** (`main.tex:892`): when `r₂ = 0`,
`ε(m₁, r₁) * ε(0, 0) = ε(m₁, r₁)`. -/
theorem benalohPaper_regen_counterexample :
    ∃ (key : BenalohKey) (u : (ZMod key.modulus)ˣ) (m₁ r₁ r₂ : ℕ),
      benalohPaperEncrypt key.modulus key.y u m₁ r₁ *
          benalohPaperEncrypt key.modulus key.y u 0 r₂ =
        benalohPaperEncrypt key.modulus key.y u m₁ r₁ := by
  refine ⟨benalohSampleKey, ZMod.unitOfCoprime 3 (by decide), 1, 2, 0, ?_⟩
  have h := (benalohPaper_regen_ne_iff benalohSampleKey.modulus benalohSampleKey.y
    (ZMod.unitOfCoprime 3 (by decide)) 1 2 0).not
  push Not at h
  exact h.mpr (by simp)

/-- **Counterexample to unconditional `eq:naccache_neutral_1`** (`main.tex:987`): when `σ₂ = 0`,
`ε(m₁, σ₁) * ε(0, 0) = ε(m₁, σ₁)`. -/
theorem naccacheSternPaper_regen_counterexample :
    ∃ (key : NaccacheSternKey) (r : (ZMod key.modulus)ˣ) (m₁ σ₁ σ₂ : ℕ),
      naccacheSternPaperEncrypt key.modulus key.g r m₁ σ₁ *
          naccacheSternPaperEncrypt key.modulus key.g r 0 σ₂ =
        naccacheSternPaperEncrypt key.modulus key.g r m₁ σ₁ := by
  refine ⟨naccacheSternSampleKey, ZMod.unitOfCoprime 3 (by decide), 4, 2, 0, ?_⟩
  have h := (naccacheSternPaper_regen_ne_iff naccacheSternSampleKey.modulus naccacheSternSampleKey.g
    (ZMod.unitOfCoprime 3 (by decide)) 4 2 0).not
  push Not at h
  exact h.mpr (by simp)

/-- **Role-swap counterexample for Section 2.9**: if the fixed base `u` in `benalohPaperEncrypt`
is not an `r`-th power (here `u = key.y` and `r₁ = 1`), standard Benaloh decryption does not
recover `m % key.r` (it shifts `m` by `r₁`). -/
theorem benalohPaper_role_swap_counterexample :
    ∃ (key : BenalohKey) (u : (ZMod key.modulus)ˣ) (m r₁ : ℕ),
      m < key.r ∧
      benalohDecrypt key (benalohPaperEncrypt key.modulus key.y u m r₁) ≠ some m := by
  refine ⟨benalohSampleKey, benalohSampleKey.y, 0, 1, by decide, ?_⟩
  have heq : benalohPaperEncrypt benalohSampleKey.modulus benalohSampleKey.y
      benalohSampleKey.y 0 1 =
      benalohEncrypt benalohSampleKey.modulus benalohSampleKey.r benalohSampleKey.y
        ((1 : (ZMod benalohSampleKey.modulus)ˣ) : ZMod benalohSampleKey.modulus) 1 := by
    simp [benalohPaperEncrypt, benalohEncrypt]
  rw [heq, benaloh_decrypt_encrypt]
  decide

/-- **Role-swap counterexample for Section 2.10**: if the fixed base `r` in
`naccacheSternPaperEncrypt` is not a `σ`-th power (here `r = key.g` and `σ₁ = 1`), standard
Naccache–Stern decryption does not recover `m % key.sigma`. -/
theorem naccacheSternPaper_role_swap_counterexample :
    ∃ (key : NaccacheSternKey) (r : (ZMod key.modulus)ˣ) (m σ₁ : ℕ),
      m < key.sigma ∧
      naccacheSternDecrypt key (naccacheSternPaperEncrypt key.modulus key.g r m σ₁) ≠ some m := by
  refine ⟨naccacheSternSampleKey, naccacheSternSampleKey.g, 0, 1, by decide, ?_⟩
  have heq : naccacheSternPaperEncrypt naccacheSternSampleKey.modulus naccacheSternSampleKey.g
      naccacheSternSampleKey.g 0 1 =
      naccacheSternEncrypt naccacheSternSampleKey.modulus naccacheSternSampleKey.sigma
        naccacheSternSampleKey.g
        ((1 : (ZMod naccacheSternSampleKey.modulus)ˣ) : ZMod naccacheSternSampleKey.modulus) 1 := by
    simp [naccacheSternPaperEncrypt, naccacheSternEncrypt]
  rw [heq, naccacheStern_decrypt_encrypt]
  decide

/-- **Benaloh is not multiplicatively homomorphic** (Table 1, `tab:algorithms`, `main.tex:146`). -/
theorem benaloh_not_multiplicatively_homomorphic :
    ∃ (key : BenalohKey) (u₁ u₂ : (ZMod key.modulus)ˣ) (m₁ m₂ : ℕ),
      benalohDecrypt key
        (benalohEncrypt key.modulus key.r key.y u₁ m₁ *
          benalohEncrypt key.modulus key.r key.y u₂ m₂) ≠
        some ((m₁ * m₂) % key.r) := by
  refine ⟨benalohSampleKey, 1, 1, 1, 1, ?_⟩
  rw [benaloh_decrypt_add_homomorphic]
  decide

/-- **Naccache–Stern is not multiplicatively homomorphic** (Table 1, `tab:algorithms`,
`main.tex:148`). -/
theorem naccacheStern_not_multiplicatively_homomorphic :
    ∃ (key : NaccacheSternKey) (r₁ r₂ : (ZMod key.modulus)ˣ) (m₁ m₂ : ℕ),
      naccacheSternDecrypt key
        (naccacheSternEncrypt key.modulus key.sigma key.g r₁ m₁ *
          naccacheSternEncrypt key.modulus key.sigma key.g r₂ m₂) ≠
        some ((m₁ * m₂) % key.sigma) := by
  refine ⟨naccacheSternSampleKey, 1, 1, 2, 3, ?_⟩
  rw [naccacheStern_decrypt_add_homomorphic]
  decide

end Papers.arxiv_2408_05219
