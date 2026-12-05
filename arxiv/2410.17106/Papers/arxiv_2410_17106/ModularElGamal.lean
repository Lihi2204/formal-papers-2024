module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huang Neng, "Feature Homomorphism -- A
   Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions",
   arXiv:2410.17106, https://arxiv.org/abs/2410.17106. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2410_17106.CentralProjection

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Section 5: Modular Arithmetic, ElGamal Transformation, and Random-Array Schemes

This module formalizes Section 5 (Equations (20)–(33), Sections 5.2, 5.3, and 5.4) of Huang Neng,
*Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only
Conditions* (`arXiv:2410.17106`).

## Main definitions

* `Papers.arxiv_2410_17106.elGamalEnc` and `elGamalDec`: multiplicative ElGamal encryption and
  decryption over `ZMod p` (Section 5.3.1, Equation (24)).
* `Papers.arxiv_2410_17106.projElGamalEnc`, `projElGamalDecMethod1`, `projElGamalDecMethod2`,
  and `projElGamalScheme`: central-projection + ElGamal Feature Homomorphic Algorithm Group
  (Sections 5.3.2–5.3.4, Equations (25)–(26)).
* `Papers.arxiv_2410_17106.randomArrayEnc`, `randomArrayDec`, `weightedPlainCrossRatio`, and
  `randomArrayListEnc`: random-array transformed Feature Homomorphic Algorithm Group
  (Section 5.4, Equations (28)–(33)).

## Main results

* `Papers.arxiv_2410_17106.mod_div_eq_of_mul_eq`, `mod_div_val_eq_of_lt`, and
  `mod_div_eq_mul_pow_sub_two`: modular division (Equation (20)), integer recovery for `x < p`,
  and Fermat's Little Theorem inverse formula (Equation (27)).
* `Papers.arxiv_2410_17106.zmod_sq_add_sq_ne_zero_of_mod_four_eq_three` and
  `mod_isotropic_line_breaks_crossRatioSq`: non-isotropy criterion `a² + b² ≠ 0` in `ZMod p`
  (automatic for primes `p ≡ 3 (mod 4)`) and counterexample when `p = 5` and `5 ∣ a² + b²`.
* `Papers.arxiv_2410_17106.rat_to_zmod_centralProj_compat`: reduction compatibility from `ℚ` to
  `ZMod p` (Equations (21)–(22)).
* `Papers.arxiv_2410_17106.elGamalDec_elGamalEnc` and `elGamalEnc_mul_homomorphic`: ElGamal
  decryption correctness (Equation (24)) and multiplicative homomorphism.
* `Papers.arxiv_2410_17106.projElGamalDecMethod1_enc`, `projElGamalDecMethod2_enc`,
  `projElGamal_crossRatioSq_eq`, and `mod_crossRatioSq_key_independent`: reversibility, Feature
  Homomorphism, and key-independence of the Section 5.3 scheme (Equations (25)–(27)).
* `Papers.arxiv_2410_17106.randomArrayDec_enc` and `randomArray_crossRatioSq_eq`: reversibility
  and Feature Homomorphism of the Section 5.4 random-array scheme (Equations (28)–(33)).
* `Papers.arxiv_2410_17106.sec5_3_5_verification`,
  `sec5_3_6_key_independence_verification`, `sec5_4_4_verification`, and
  `bruteForce_table_size_256`: exact verification of all Section 5 numerical examples.
-/

public section

namespace Papers.arxiv_2410_17106

/-- Primality of `5` (used for the isotropic-line counterexample). -/
theorem prime_5 : Nat.Prime 5 := by norm_num

/-- Primality of `167` (Section 5.3.5, 5.3.6, 5.4.4 modulus). -/
theorem prime_167 : Nat.Prime 167 := by norm_num

/-- Primality of `100043` (Section 5.3.6, 5.4.4, 6.1.2, 6.3.2, 6.4 modulus). -/
theorem prime_100043 : Nat.Prime 100043 := by norm_num

/-! ### Section 5.2: Modular Division, Non-Isotropy, and Modular Central Projection -/

section ModularArithmetic

/-- **Equation (20) modular division identity**: if `p` is prime, `(num : ZMod p) = x * den`,
and `(den : ZMod p) ≠ 0`, then `x = num * den⁻¹` in `ZMod p`. -/
theorem mod_div_eq_of_mul_eq {p : ℕ} [Fact p.Prime] {x num den : ZMod p}
    (h : num = x * den) (hden : den ≠ 0) :
    x = num * den⁻¹ := by
  rw [h, mul_inv_cancel_right₀ hden]

/-- For a natural plaintext `x < p` satisfying `num = x * den` in `ZMod p` with `den ≠ 0`,
taking `ZMod.val` of `num * den⁻¹` recovers the exact integer `x` (Section 5.2, p. 373). -/
theorem mod_div_val_eq_of_lt {p : ℕ} [Fact p.Prime] {x : ℕ} (hx : x < p)
    {num den : ZMod p} (h : num = (x : ZMod p) * den) (hden : den ≠ 0) :
    (num * den⁻¹).val = x := by
  rw [← mod_div_eq_of_mul_eq h hden, ZMod.val_natCast_of_lt hx]

/-- **Equation (27) Fermat inverse identity**: in `ZMod p` (`p` prime), division by `C ≠ 0`
equals multiplication by `C ^ (p - 2)`. -/
theorem mod_div_eq_mul_pow_sub_two {p : ℕ} [Fact p.Prime] (B : ZMod p) {C : ZMod p}
    (hC : C ≠ 0) :
    B / C = B * C ^ (p - 2) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : C * C ^ (p - 2) = 1 := by
    calc
      C * C ^ (p - 2) = C ^ (1 + (p - 2)) := by rw [pow_add, pow_one]
      _ = C ^ (p - 1) := by congr 1; omega
      _ = 1 := ZMod.pow_card_sub_one_eq_one hC
  have hinv : C⁻¹ = C ^ (p - 2) := inv_eq_of_mul_eq_one_right hpow
  rw [div_eq_mul_inv, hinv]

/-- **Non-isotropy for primes `p ≡ 3 (mod 4)`**: when `p` is prime with `p % 4 = 3`, every
nonzero pair `(a, b) ≠ (0, 0)` in `ZMod p` satisfies `a² + b² ≠ 0`. In particular, primes such
as `p = 167` and `p = 100043` used in the paper never produce isotropic lines. -/
theorem zmod_sq_add_sq_ne_zero_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {a b : ZMod p} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 := by
  intro hzero
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
    have ha2 : a ^ 2 = 0 := by simpa using hzero
    exact ha (sq_eq_zero_iff.mp ha2)
  · have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨a / b, ?_⟩
      have h1 : a ^ 2 = -(b ^ 2) := eq_neg_of_add_eq_zero_left hzero
      have hdiv : (a / b) ^ 2 = -1 := by
        rw [div_pow, h1, neg_div, div_self (pow_ne_zero 2 hb)]
      rw [← sq]
      exact hdiv.symm
    exact ZMod.exists_sq_eq_neg_one_iff.mp hsq hp

/-- **Section 5.2 Modular Central Projection Reversibility**: for a valid key over `ZMod p` and
any integer plaintext `x < p`, modular decryption recovers the exact integer `x`. -/
theorem modCentralProjDec_enc_val {p : ℕ} [Fact p.Prime] {k : CentralProjKey (ZMod p)}
    (hk : k.IsValidKey) {x : ℕ} (hx : x < p) :
    (centralProjDec k.x₀ k.y₀ (centralProjEnc k (x : ZMod p))).val = x := by
  rw [centralProjDec_centralProjEnc hk (x : ZMod p), ZMod.val_natCast_of_lt hx]

/-- **Section 5.2 Modular Central Projection Feature Homomorphism (primes `p ≡ 3 (mod 4)`)**:
over `ZMod p` with `p % 4 = 3`, `k.IsValidKey` alone suffices for squared Euclidean cross-ratio
invariance on non-parallel 4-tuples. -/
theorem modCentralProj_crossRatioSq_eq_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {k : CentralProjKey (ZMod p)} (hk : k.IsValidKey)
    {x₁ x₂ x₃ x₄ : ZMod p}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioSq (centralProjEnc k x₁) (centralProjEnc k x₂)
      (centralProjEnc k x₃) (centralProjEnc k x₄) =
      plainCrossRatioSq x₁ x₂ x₃ x₄ := by
  have hvalid := (CentralProjKey.isValidKey_iff k).mp hk
  exact centralProj_pointCrossRatioSq_eq hk
    (zmod_sq_add_sq_ne_zero_of_mod_four_eq_three hp hvalid.2.2.1) h₁ h₂ h₃ h₄

/-- Cast a `CentralProjKey ℤ` to `CentralProjKey R` for any ring `R`. -/
def CentralProjKey.mapInt {R : Type*} [Ring R] (k : CentralProjKey ℤ) : CentralProjKey R :=
  ⟨k.x₀, k.y₀, k.a, k.b, k.c⟩

/-- **Equations (21)–(22) Reduction Compatibility**: for an integer key `k : CentralProjKey ℤ`
and integer plaintext `x : ℤ` whose projection denominator `k.denom x` is nonzero modulo prime
`p`, reducing the rational encryption `centralProjEnc (k.mapInt : CentralProjKey ℚ) x` modulo
`p` via `num * den⁻¹` equals `centralProjEnc (k.mapInt : CentralProjKey (ZMod p)) (x : ZMod p)`. -/
theorem rat_to_zmod_centralProj_compat {p : ℕ} [Fact p.Prime] (k : CentralProjKey ℤ) (x : ℤ)
    (hden_p : ((k.denom x : ℤ) : ZMod p) ≠ 0) :
    let q := centralProjEnc (k.mapInt (R := ℚ)) (x : ℚ)
    let m := centralProjEnc (k.mapInt (R := ZMod p)) (x : ZMod p)
    (((q.1.num : ℤ) : ZMod p) * ((q.1.den : ℕ) : ZMod p)⁻¹ = m.1) ∧
    (((q.2.num : ℤ) : ZMod p) * ((q.2.den : ℕ) : ZMod p)⁻¹ = m.2) := by
  have hden_z : k.denom x ≠ 0 := by
    intro h0
    apply hden_p
    rw [h0]
    simp
  have hden_q : (k.mapInt (R := ℚ)).IsNonParallel (x : ℚ) := by
    rw [CentralProjKey.isNonParallel_iff, CentralProjKey.denom_eq]
    have hcast : ((k.denom x : ℤ) : ℚ) = (k.a : ℚ) * k.x₀ - k.a * x + k.b * k.y₀ := by
      simp [CentralProjKey.denom_eq]
    simp only [CentralProjKey.mapInt]
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hden_z
  have hden_zp : (k.mapInt (R := ZMod p)).IsNonParallel (x : ZMod p) := by
    rw [CentralProjKey.isNonParallel_iff, CentralProjKey.denom_eq]
    have hcast : ((k.denom x : ℤ) : ZMod p) =
        (k.a : ZMod p) * k.x₀ - k.a * x + k.b * k.y₀ := by
      simp [CentralProjKey.denom_eq]
    simpa [CentralProjKey.mapInt, ← hcast] using hden_p
  have hhelper : ∀ (num den : ℤ), ((den : ℤ) : ZMod p) ≠ 0 →
      let r : ℚ := (num : ℚ) / (den : ℚ)
      ((r.num : ℤ) : ZMod p) * ((r.den : ℕ) : ZMod p)⁻¹ =
        ((num : ℤ) : ZMod p) / ((den : ℤ) : ZMod p) := by
    intro num den hdp r
    have hdq : (den : ℚ) ≠ 0 := by
      intro h0
      apply hdp
      have hd0 : den = 0 := Int.cast_eq_zero.mp h0
      simp [hd0]
    have hrat : (r.num : ℚ) * (den : ℚ) = (num : ℚ) * (r.den : ℚ) := by
      have h1 : (r.num : ℚ) / (r.den : ℚ) = (num : ℚ) / (den : ℚ) := Rat.num_div_den r
      have hrden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      exact (div_eq_div_iff hrden hdq).mp h1
    have hint : r.num * den = num * (r.den : ℤ) := by
      exact_mod_cast hrat
    have hzmod : ((r.num : ℤ) : ZMod p) * ((den : ℤ) : ZMod p) =
        ((num : ℤ) : ZMod p) * ((r.den : ℕ) : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) hint
      simpa using this
    have hrden_p : ((r.den : ℕ) : ZMod p) ≠ 0 := by
      intro hr0
      have hdvd_rden : p ∣ r.den := (ZMod.natCast_eq_zero_iff r.den p).mp hr0
      have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
      have hndvd_num : ¬ (p ∣ r.num.natAbs) := by
        intro hpn
        have hp1 : p ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hpn hdvd_rden
        rw [hcop] at hp1
        exact (Fact.out : p.Prime).not_dvd_one hp1
      have hnum_p : ((r.num : ℤ) : ZMod p) ≠ 0 := by
        intro hn0
        have : (p : ℤ) ∣ r.num := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp hn0
        exact hndvd_num (Int.natCast_dvd.mp this)
      rw [hr0, mul_zero] at hzmod
      exact (mul_ne_zero hnum_p hdp) hzmod
    rw [← div_eq_mul_inv, div_eq_div_iff hrden_p hdp]
    exact hzmod
  dsimp only
  rw [centralProjEnc_of_nonParallel hden_q, centralProjEnc_of_nonParallel hden_zp]
  constructor
  · have hx := hhelper (-k.c * k.x₀ + k.c * x + k.b * x * k.y₀) (k.denom x) hden_p
    simpa [CentralProjKey.mapInt, CentralProjKey.denom_eq] using hx
  · have hy := hhelper (-k.a * x * k.y₀ - k.c * k.y₀) (k.denom x) hden_p
    simpa [CentralProjKey.mapInt, CentralProjKey.denom_eq] using hy

end ModularArithmetic

/-! ### Section 5.3.1: ElGamal Encryption over `ZMod p` (Equation (24)) -/

section ElGamal

/-- **ElGamal Encryption** over `ZMod p` (Section 5.3.1, p. 422): given generator `g`, public
key `pk = g ^ sk`, plaintext `m`, and ephemeral exponent `r`, outputs `(c₁, c₂) = (g^r, m * pk^r)`.
(Note: line 422 of `paper.md` prints `c1 = m × y^r` for the second component `c2`.) -/
def elGamalEnc {p : ℕ} (g pk m : ZMod p) (r : ℕ) : ZMod p × ZMod p :=
  (g ^ r, m * pk ^ r)

/-- Defining formula for `elGamalEnc`. -/
theorem elGamalEnc_eq {p : ℕ} (g pk m : ZMod p) (r : ℕ) :
    elGamalEnc g pk m r = (g ^ r, m * pk ^ r) := by
  rfl

/-- **ElGamal Decryption** over `ZMod p` (Section 5.3.1, Equation (24)): given secret key `sk`
and ciphertext `(c₁, c₂)`, computes `c₂ * (c₁ ^ sk)⁻¹`. -/
def elGamalDec {p : ℕ} [Fact p.Prime] (sk : ℕ) (ct : ZMod p × ZMod p) : ZMod p :=
  ct.2 * (ct.1 ^ sk)⁻¹

/-- Defining formula for `elGamalDec`. -/
theorem elGamalDec_eq {p : ℕ} [Fact p.Prime] (sk : ℕ) (ct : ZMod p × ZMod p) :
    elGamalDec sk ct = ct.2 * (ct.1 ^ sk)⁻¹ := by
  rfl

/-- **Equation (24) ElGamal Decryption Correctness**:
`c₂ * c₁ ^ (-sk) = m * (g ^ sk) ^ r * (g ^ r) ^ (-sk) = m` for any `g ≠ 0` in `ZMod p`. -/
theorem elGamalDec_elGamalEnc {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0)
    (sk r : ℕ) (m : ZMod p) :
    elGamalDec sk (elGamalEnc g (g ^ sk) m r) = m := by
  rw [elGamalDec_eq, elGamalEnc_eq]
  have hpow : (g ^ sk) ^ r = (g ^ r) ^ sk := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hne : (g ^ r) ^ sk ≠ 0 := pow_ne_zero sk (pow_ne_zero r hg)
  rw [hpow, mul_inv_cancel_right₀ hne]

/-- **Multiplicative Homomorphism of ElGamal** (Section 6.4, p. 842): componentwise multiplication
of two ElGamal ciphertexts for `(m₁, r₁)` and `(m₂, r₂)` equals the ElGamal encryption of
`m₁ * m₂` with exponent `r₁ + r₂`. -/
theorem elGamalEnc_mul_homomorphic {p : ℕ} (g pk m₁ m₂ : ZMod p) (r₁ r₂ : ℕ) :
    let c₁ := elGamalEnc g pk m₁ r₁
    let c₂ := elGamalEnc g pk m₂ r₂
    (c₁.1 * c₂.1, c₁.2 * c₂.2) = elGamalEnc g pk (m₁ * m₂) (r₁ + r₂) := by
  simp only [elGamalEnc_eq, pow_add]
  ext <;> ring

end ElGamal

/-! ### Sections 5.3.2–5.3.4: Central Projection + ElGamal Scheme (Equations (25)–(26)) -/

section ProjElGamal

variable {K : Type*} [Field K]

/-- **Equation (25) ElGamal-Masked Central Projection Encryption**:
applies central projection `centralProjEnc k x` and multiplies both coordinates by `mask`
(where `mask = pk ^ r` in `ZMod p`). -/
def projElGamalEnc [DecidableEq K] (k : CentralProjKey K) (mask : K) (x : K) : K × K :=
  let p := centralProjEnc k x
  (p.1 * mask, p.2 * mask)

/-- Defining formula for `projElGamalEnc`. -/
theorem projElGamalEnc_eq [DecidableEq K] (k : CentralProjKey K) (mask : K) (x : K) :
    projElGamalEnc k mask x = ((centralProjEnc k x).1 * mask, (centralProjEnc k x).2 * mask) := by
  rfl

/-- **Section 5.3.3 Decryption Method 1** (p. 448): unmasks `(ct.1, ct.2)` by multiplying by
`mask⁻¹` (computed from `c₁ ^ (-sk)`) and applies central-projection decryption. -/
def projElGamalDecMethod1 [DecidableEq K] (x₀ y₀ mask : K) (ct : K × K) : K :=
  centralProjDec x₀ y₀ (ct.1 * mask⁻¹, ct.2 * mask⁻¹)

/-- **Section 5.3.3 Decryption Method 2** (Equation (26), p. 453):
eliminates `mask` directly inside Equation (21) as `(ct.1 * y₀ - x₀ * ct.2) / (y₀ * mask - ct.2)`
(handling the boundary branch `ct.1 = x₀ * mask ∨ ct.2 = 0` via `ct.1 * mask⁻¹`). -/
def projElGamalDecMethod2 [DecidableEq K] (x₀ y₀ mask : K) (ct : K × K) : K :=
  if ct.1 = x₀ * mask ∨ ct.2 = 0 then ct.1 * mask⁻¹
  else (ct.1 * y₀ - x₀ * ct.2) / (y₀ * mask - ct.2)

/-- **Reversibility of Decryption Method 1** (Section 5.3.3): recovers every plaintext `x` when
`k` is valid and `mask ≠ 0`. -/
theorem projElGamalDecMethod1_enc [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey)
    {mask : K} (hmask : mask ≠ 0) (x : K) :
    projElGamalDecMethod1 k.x₀ k.y₀ mask (projElGamalEnc k mask x) = x := by
  simp only [projElGamalDecMethod1, projElGamalEnc_eq, mul_inv_cancel_right₀ hmask]
  exact centralProjDec_centralProjEnc hk x

/-- **Equivalence of Decryption Method 2 (Equation (26)) and Method 1** whenever `mask ≠ 0`. -/
theorem projElGamalDecMethod2_eq_method1 [DecidableEq K] (x₀ y₀ : K) {mask : K}
    (hmask : mask ≠ 0) (ct : K × K) :
    projElGamalDecMethod2 x₀ y₀ mask ct = projElGamalDecMethod1 x₀ y₀ mask ct := by
  unfold projElGamalDecMethod2 projElGamalDecMethod1
  have hiff : (ct.1 = x₀ * mask ∨ ct.2 = 0) ↔ (ct.1 * mask⁻¹ = x₀ ∨ ct.2 * mask⁻¹ = 0) := by
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (by rw [h1, mul_inv_cancel_right₀ hmask])
      · exact Or.inr (by rw [h2, zero_mul])
    · rintro (h1 | h2)
      · exact Or.inl (by rw [← h1, inv_mul_cancel_right₀ hmask])
      · exact Or.inr ((mul_eq_zero.mp h2).resolve_right (inv_ne_zero hmask))
  by_cases h : ct.1 = x₀ * mask ∨ ct.2 = 0
  · simp only [h, ↓reduceIte]
    rw [centralProjDec_of_eq_or_zero (hiff.mp h)]
  · have h' : ¬((ct.1 * mask⁻¹, ct.2 * mask⁻¹).1 = x₀ ∨ (ct.1 * mask⁻¹, ct.2 * mask⁻¹).2 = 0) :=
      fun hc ↦ h (hiff.mpr hc)
    simp only [h, ↓reduceIte]
    rw [centralProjDec_of_ne h']
    have hnum : ct.1 * mask⁻¹ * y₀ - x₀ * (ct.2 * mask⁻¹) = (ct.1 * y₀ - x₀ * ct.2) * mask⁻¹ := by
      ring
    have hden : y₀ - ct.2 * mask⁻¹ = (y₀ * mask - ct.2) * mask⁻¹ := by
      field_simp
    rw [hnum, hden, mul_div_mul_right _ _ (inv_ne_zero hmask)]

/-- **Reversibility of Decryption Method 2 (Equation (26))**: recovers every plaintext `x` when
`k` is valid and `mask ≠ 0`. -/
theorem projElGamalDecMethod2_enc [DecidableEq K] {k : CentralProjKey K} (hk : k.IsValidKey)
    {mask : K} (hmask : mask ≠ 0) (x : K) :
    projElGamalDecMethod2 k.x₀ k.y₀ mask (projElGamalEnc k mask x) = x := by
  rw [projElGamalDecMethod2_eq_method1 k.x₀ k.y₀ hmask]
  exact projElGamalDecMethod1_enc hk hmask x

/-- **Section 5.3.4 Feature Homomorphism**:
when all four points in a block are masked by the same nonzero ElGamal factor `mask` (`pk ^ r`),
the squared 2D Euclidean cross-ratio of the ciphertexts equals the squared plaintext cross-ratio. -/
theorem projElGamal_crossRatioSq_eq [DecidableEq K] {k : CentralProjKey K}
    (hk : k.IsValidKey) (hiso : k.a ^ 2 + k.b ^ 2 ≠ 0) {mask : K} (hmask : mask ≠ 0)
    {x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel x₁) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioSq (projElGamalEnc k mask x₁) (projElGamalEnc k mask x₂)
      (projElGamalEnc k mask x₃) (projElGamalEnc k mask x₄) =
      plainCrossRatioSq x₁ x₂ x₃ x₄ := by
  simp only [projElGamalEnc_eq]
  have hcomm : ∀ p : K × K, (p.1 * mask, p.2 * mask) = (mask * p.1, mask * p.2) := by
    intro p; ext <;> ring
  rw [hcomm, hcomm, hcomm, hcomm, pointCrossRatioSq_scale_invariant hmask]
  exact centralProj_pointCrossRatioSq_eq hk hiso h₁ h₂ h₃ h₄

/-- **Section 5.3.6 Key-Independence of Modular Cross-Ratio** (pp. 500–517):
for any two valid keys `k₁, k₂` with `aᵢ² + bᵢ² ≠ 0` and any two nonzero masks `m₁, m₂` over
`ZMod p`, encrypting the same non-parallel 4-tuple yields the **identical** squared cross-ratio
(determined solely by `(x₁, x₂, x₃, x₄)` and `p`). -/
theorem mod_crossRatioSq_key_independent {p : ℕ} [Fact p.Prime]
    {k₁ k₂ : CentralProjKey (ZMod p)}
    (hk₁ : k₁.IsValidKey) (hiso₁ : k₁.a ^ 2 + k₁.b ^ 2 ≠ 0)
    (hk₂ : k₂.IsValidKey) (hiso₂ : k₂.a ^ 2 + k₂.b ^ 2 ≠ 0)
    {m₁ m₂ : ZMod p} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    {x₁ x₂ x₃ x₄ : ZMod p}
    (h11 : k₁.IsNonParallel x₁) (h12 : k₁.IsNonParallel x₂)
    (h13 : k₁.IsNonParallel x₃) (h14 : k₁.IsNonParallel x₄)
    (h21 : k₂.IsNonParallel x₁) (h22 : k₂.IsNonParallel x₂)
    (h23 : k₂.IsNonParallel x₃) (h24 : k₂.IsNonParallel x₄) :
    pointCrossRatioSq (projElGamalEnc k₁ m₁ x₁) (projElGamalEnc k₁ m₁ x₂)
      (projElGamalEnc k₁ m₁ x₃) (projElGamalEnc k₁ m₁ x₄) =
      pointCrossRatioSq (projElGamalEnc k₂ m₂ x₁) (projElGamalEnc k₂ m₂ x₂)
        (projElGamalEnc k₂ m₂ x₃) (projElGamalEnc k₂ m₂ x₄) := by
  rw [projElGamal_crossRatioSq_eq hk₁ hiso₁ hm₁ h11 h12 h13 h14,
    projElGamal_crossRatioSq_eq hk₂ hiso₂ hm₂ h21 h22 h23 h24]

/-- **Section 5.3.6 Brute-Force Table Size** (p. 521):
`P(256, 4) = 256! / 252! = 4195023360`. -/
theorem bruteForce_table_size_256 :
    Nat.descFactorial 256 4 = 4195023360 := by
  decide

/-- Full **Section 5.3 Feature Homomorphic Algorithm Group** over `ZMod p` for a message list
encrypted with shared ephemeral exponent `r`: ciphertext stores `(c₁, encryptedPoints)`, decryption
recovers the mask via `c₁ ^ sk`, and `fhaCipher` computes `blockMap4 pointCrossRatioSq` directly on
`encryptedPoints` without knowing `sk` or `r`. -/
def projElGamalScheme (p : ℕ) [Fact p.Prime] :
    FeatureHomomorphicGroup (List (ZMod p)) (ZMod p × List (ZMod p × ZMod p))
      (CentralProjKey (ZMod p) × ZMod p × ZMod p × ℕ)
      (ZMod p × ZMod p × ℕ) (List (ZMod p)) where
  enc kE xs :=
    let (k, g, pk, r) := kE
    (g ^ r, xs.map (projElGamalEnc k (pk ^ r)))
  dec kD ct :=
    let (x₀, y₀, sk) := kD
    let mask := ct.1 ^ sk
    ct.2.map (projElGamalDecMethod1 x₀ y₀ mask)
  fhaPlain xs := blockMap4 plainCrossRatioSq xs
  fhaCipher ct := blockMap4 pointCrossRatioSq ct.2

/-- Key-pair validity for `projElGamalScheme p`. -/
def ProjElGamalValidKeyPair {p : ℕ}
    (kE : CentralProjKey (ZMod p) × ZMod p × ZMod p × ℕ)
    (kD : ZMod p × ZMod p × ℕ) : Prop :=
  let (k, g, pk, _) := kE
  let (x₀, y₀, sk) := kD
  k.IsValidKey ∧ k.a ^ 2 + k.b ^ 2 ≠ 0 ∧ g ≠ 0 ∧ pk = g ^ sk ∧ x₀ = k.x₀ ∧ y₀ = k.y₀

/-- **Reversibility of `projElGamalScheme`** (Section 5.3.3, Equation (2)). -/
theorem projElGamalScheme_isReversible (p : ℕ) [Fact p.Prime] :
    (projElGamalScheme p).IsReversible ProjElGamalValidKeyPair (fun _ _ ↦ True) := by
  rw [FeatureHomomorphicGroup.isReversible_iff]
  rintro ⟨k, g, pk, r⟩ ⟨x₀, y₀, sk⟩ xs ⟨hk, _, hg, hpk, hx₀, hy₀⟩ _
  subst hpk; subst hx₀; subst hy₀
  simp only [projElGamalScheme, List.map_map]
  have hpow : (g ^ r) ^ sk = (g ^ sk) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hmask : (g ^ sk) ^ r ≠ 0 := pow_ne_zero r (pow_ne_zero sk hg)
  have hfun : projElGamalDecMethod1 k.x₀ k.y₀ ((g ^ r) ^ sk) ∘
      projElGamalEnc k ((g ^ sk) ^ r) = id := by
    funext x
    simp only [Function.comp_apply, id_eq, hpow]
    exact projElGamalDecMethod1_enc hk hmask x
  rw [hfun, List.map_id]

/-- **Feature Homomorphism of `projElGamalScheme`** (Section 5.3.4, Equation (3)). -/
theorem projElGamalScheme_isFeatureHomomorphic (p : ℕ) [Fact p.Prime] :
    (projElGamalScheme p).IsFeatureHomomorphic ProjElGamalValidKeyPair
      (fun kE xs ↦ ∀ x ∈ xs, kE.1.IsNonParallel x) := by
  rw [FeatureHomomorphicGroup.isFeatureHomomorphic_iff]
  rintro ⟨k, g, pk, r⟩ ⟨x₀, y₀, sk⟩ xs ⟨hk, hiso, hg, hpk, _, _⟩ hxs
  subst hpk
  have hmask : (g ^ sk) ^ r ≠ 0 := pow_ne_zero r (pow_ne_zero sk hg)
  exact blockMap4_map_eq (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
    projElGamal_crossRatioSq_eq hk hiso hmask h₁ h₂ h₃ h₄) xs hxs

end ProjElGamal

/-! ### Section 5.4: Feature Homomorphic Algorithm Group With Random Array (Equations (28)–(33)) -/

section RandomArray

/-- **Equations (28)–(30) Random-Array Encryption of a Single Element**:
multiplies plaintext `x` by random factor `rv` before modular central projection and ElGamal
masking by `mask`. -/
def randomArrayEnc {K : Type*} [Field K] [DecidableEq K]
    (k : CentralProjKey K) (mask rv x : K) : K × K :=
  projElGamalEnc k mask (rv * x)

/-- Defining formula for `randomArrayEnc`. -/
theorem randomArrayEnc_eq {K : Type*} [Field K] [DecidableEq K]
    (k : CentralProjKey K) (mask rv x : K) :
    randomArrayEnc k mask rv x = projElGamalEnc k mask (rv * x) := by
  rfl

/-- **Section 5.4.2 Random-Array Decryption** over `ZMod p` (p. 568):
decrypts central projection + ElGamal and multiplies by `rv ^ (p - 2)` (mod-`p` inverse of `rv`). -/
def randomArrayDec {p : ℕ} [Fact p.Prime] (x₀ y₀ mask rv : ZMod p) (ct : ZMod p × ZMod p) :
    ZMod p :=
  projElGamalDecMethod1 x₀ y₀ mask ct * rv ^ (p - 2)

/-- **Reversibility of Random-Array Decryption** (Section 5.4.2, Equation (2)):
for any valid key `k`, nonzero `mask`, and nonzero random factor `rv` in `ZMod p`,
`randomArrayDec` recovers `x`. -/
theorem randomArrayDec_enc {p : ℕ} [Fact p.Prime] {k : CentralProjKey (ZMod p)}
    (hk : k.IsValidKey) {mask rv : ZMod p} (hmask : mask ≠ 0) (hrv : rv ≠ 0) (x : ZMod p) :
    randomArrayDec k.x₀ k.y₀ mask rv (randomArrayEnc k mask rv x) = x := by
  rw [randomArrayDec, randomArrayEnc_eq, projElGamalDecMethod1_enc hk hmask (rv * x),
    ← mod_div_eq_mul_pow_sub_two _ hrv, mul_div_cancel_left₀ x hrv]

/-- **Equation (32) Weighted Plaintext Cross-Ratio** with random factor `rv` on the first
plaintext coordinate `x₁` (Section 5.4.3, p. 577):
`(rv x₁ x₂ - rv x₁ x₄ - x₂ x₃ + x₃ x₄) / (rv x₁ x₂ - rv x₁ x₃ - x₂ x₄ + x₃ x₄)`. -/
def weightedPlainCrossRatio {K : Type*} [Field K] (rv x₁ x₂ x₃ x₄ : K) : K :=
  (rv * x₁ * x₂ - rv * x₁ * x₄ - x₂ * x₃ + x₃ * x₄) /
    (rv * x₁ * x₂ - rv * x₁ * x₃ - x₂ * x₄ + x₃ * x₄)

/-- Defining formula for `weightedPlainCrossRatio`. -/
theorem weightedPlainCrossRatio_eq {K : Type*} [Field K] (rv x₁ x₂ x₃ x₄ : K) :
    weightedPlainCrossRatio rv x₁ x₂ x₃ x₄ =
      (rv * x₁ * x₂ - rv * x₁ * x₄ - x₂ * x₃ + x₃ * x₄) /
        (rv * x₁ * x₂ - rv * x₁ * x₃ - x₂ * x₄ + x₃ * x₄) := by
  rfl

/-- Equation (32) equals `plainCrossRatio (rv * x₁) x₂ x₃ x₄`. -/
theorem weightedPlainCrossRatio_eq_plainCrossRatio {K : Type*} [Field K] (rv x₁ x₂ x₃ x₄ : K) :
    weightedPlainCrossRatio rv x₁ x₂ x₃ x₄ = plainCrossRatio (rv * x₁) x₂ x₃ x₄ := by
  rw [weightedPlainCrossRatio, plainCrossRatio_eq_expanded]

/-- **Equations (32)–(33) Feature Homomorphism (First-Element Random Factor)**:
encrypting `(rv * x₁, x₂, x₃, x₄)` via `projElGamalEnc` yields ciphertext squared cross-ratio
Equation (33) equal to `(weightedPlainCrossRatio rv x₁ x₂ x₃ x₄)²` (Equation (32) squared). -/
theorem randomArray_crossRatioSq_eq {K : Type*} [Field K] [DecidableEq K]
    {k : CentralProjKey K} (hk : k.IsValidKey) (hiso : k.a ^ 2 + k.b ^ 2 ≠ 0)
    {mask : K} (hmask : mask ≠ 0) {rv x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel (rv * x₁)) (h₂ : k.IsNonParallel x₂)
    (h₃ : k.IsNonParallel x₃) (h₄ : k.IsNonParallel x₄) :
    pointCrossRatioSq (randomArrayEnc k mask rv x₁) (projElGamalEnc k mask x₂)
      (projElGamalEnc k mask x₃) (projElGamalEnc k mask x₄) =
      (weightedPlainCrossRatio rv x₁ x₂ x₃ x₄) ^ 2 := by
  rw [randomArrayEnc_eq, projElGamal_crossRatioSq_eq hk hiso hmask h₁ h₂ h₃ h₄,
    plainCrossRatioSq_eq_sq, weightedPlainCrossRatio_eq_plainCrossRatio]

/-- **General 4-Factor Random-Array Feature Homomorphism** (Section 5.4.1, p. 536: "select one
(or more) from a set of four data points and multiply it (or them) with elements from `r_v`"). -/
theorem randomArray4_crossRatioSq_eq {K : Type*} [Field K] [DecidableEq K]
    {k : CentralProjKey K} (hk : k.IsValidKey) (hiso : k.a ^ 2 + k.b ^ 2 ≠ 0)
    {mask : K} (hmask : mask ≠ 0) {r₁ r₂ r₃ r₄ x₁ x₂ x₃ x₄ : K}
    (h₁ : k.IsNonParallel (r₁ * x₁)) (h₂ : k.IsNonParallel (r₂ * x₂))
    (h₃ : k.IsNonParallel (r₃ * x₃)) (h₄ : k.IsNonParallel (r₄ * x₄)) :
    pointCrossRatioSq (randomArrayEnc k mask r₁ x₁) (randomArrayEnc k mask r₂ x₂)
      (randomArrayEnc k mask r₃ x₃) (randomArrayEnc k mask r₄ x₄) =
      plainCrossRatioSq (r₁ * x₁) (r₂ * x₂) (r₃ * x₃) (r₄ * x₄) := by
  simp only [randomArrayEnc_eq]
  exact projElGamal_crossRatioSq_eq hk hiso hmask h₁ h₂ h₃ h₄

/-- Apply `randomArrayEnc` with factor `rv` to the first element of each 4-element block (Equation
(31): `(c₁^r, c₂, c₃, c₄, c₅^r, c₆, c₇, c₈, ...)`). -/
def randomArrayListEnc {K : Type*} [Field K] [DecidableEq K]
    (k : CentralProjKey K) (mask rv : K) : List K → List (K × K)
  | [] => []
  | a :: b :: c :: d :: rest =>
      randomArrayEnc k mask rv a :: projElGamalEnc k mask b ::
        projElGamalEnc k mask c :: projElGamalEnc k mask d ::
        randomArrayListEnc k mask rv rest
  | a :: rest => randomArrayEnc k mask rv a :: rest.map (projElGamalEnc k mask)

/-- Apply `randomArrayDec` to the first element of each 4-element block and `projElGamalDecMethod1`
to the remaining elements (Section 5.4.2). -/
def randomArrayListDec {p : ℕ} [Fact p.Prime] (x₀ y₀ mask rv : ZMod p) :
    List (ZMod p × ZMod p) → List (ZMod p)
  | [] => []
  | a :: b :: c :: d :: rest =>
      randomArrayDec x₀ y₀ mask rv a :: projElGamalDecMethod1 x₀ y₀ mask b ::
        projElGamalDecMethod1 x₀ y₀ mask c :: projElGamalDecMethod1 x₀ y₀ mask d ::
        randomArrayListDec x₀ y₀ mask rv rest
  | a :: rest => randomArrayDec x₀ y₀ mask rv a :: rest.map (projElGamalDecMethod1 x₀ y₀ mask)

end RandomArray

/-! ### Concrete Verifications & Isotropic-Line Counterexample (Sections 5.2–5.4) -/

section ConcreteVerifications

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨prime_5⟩
local instance instFactPrime167 : Fact (Nat.Prime 167) := ⟨prime_167⟩
local instance instFactPrime100043 : Fact (Nat.Prime 100043) := ⟨prime_100043⟩

private lemma centralProjEnc_zmod_eq {p : ℕ} [Fact p.Prime] {k : CentralProjKey (ZMod p)}
    {x u v : ZMod p} (hden : k.denom x ≠ 0)
    (hu : -k.c * k.x₀ + k.c * x + k.b * x * k.y₀ = u * k.denom x)
    (hv : -k.a * x * k.y₀ - k.c * k.y₀ = v * k.denom x) :
    centralProjEnc k x = (u, v) := by
  rw [centralProjEnc_of_nonParallel ((CentralProjKey.isNonParallel_iff k x).mpr hden)]
  ext
  · exact (div_eq_iff hden).mpr hu
  · exact (div_eq_iff hden).mpr hv

private lemma projElGamalEnc_zmod_eq {p : ℕ} [Fact p.Prime] {k : CentralProjKey (ZMod p)}
    {mask x u v : ZMod p} (hden : k.denom x ≠ 0)
    (hu : (-k.c * k.x₀ + k.c * x + k.b * x * k.y₀) * mask = u * k.denom x)
    (hv : (-k.a * x * k.y₀ - k.c * k.y₀) * mask = v * k.denom x) :
    projElGamalEnc k mask x = (u, v) := by
  rw [projElGamalEnc_eq,
    centralProjEnc_of_nonParallel ((CentralProjKey.isNonParallel_iff k x).mpr hden)]
  ext
  · dsimp only
    rw [div_mul_eq_mul_div, div_eq_iff hden]; exact hu
  · dsimp only
    rw [div_mul_eq_mul_div, div_eq_iff hden]; exact hv

private lemma zmod_sq_div_eq {p : ℕ} [Fact p.Prime] {a b c : ZMod p}
    (hb : b ≠ 0) (h : a ^ 2 = c * b ^ 2) :
    (a / b) ^ 2 = c := by
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
  exact h

/-- **Formalization Note (Section 5.2–5.4 isotropic-line condition `a² + b² ≠ 0` in `ZMod p`)**:
for `p = 5` (`5 ≡ 1 (mod 4)`) and valid key `k = (0, 1, 1, 2, 1)` over `ZMod 5`, the line
satisfies `a² + b² = 1 + 4 = 0 (mod 5)`, so every ciphertext squared Euclidean distance vanishes
and `pointCrossRatioSq` collapses to `0 ≠ 4 = plainCrossRatioSq 0 1 3 4` despite `k.IsValidKey`
and all four plaintexts being non-parallel. -/
theorem mod_isotropic_line_breaks_crossRatioSq :
    let k : CentralProjKey (ZMod 5) := ⟨0, 1, 1, 2, 1⟩
    k.IsValidKey ∧
    k.a ^ 2 + k.b ^ 2 = 0 ∧
    k.IsNonParallel 0 ∧ k.IsNonParallel 1 ∧ k.IsNonParallel 3 ∧ k.IsNonParallel 4 ∧
    pointCrossRatioSq (centralProjEnc k 0) (centralProjEnc k 1)
      (centralProjEnc k 3) (centralProjEnc k 4) = 0 ∧
    plainCrossRatioSq (0 : ZMod 5) 1 3 4 = 4 ∧
    pointCrossRatioSq (centralProjEnc k 0) (centralProjEnc k 1)
      (centralProjEnc k 3) (centralProjEnc k 4) ≠ plainCrossRatioSq (0 : ZMod 5) 1 3 4 := by
  intro k
  have hk : k.IsValidKey := (CentralProjKey.isValidKey_iff k).mpr
    ⟨by rw [CentralProjKey.delta_eq]; decide, by decide, Or.inl (by decide), Or.inl (by decide)⟩
  have hiso : k.a ^ 2 + k.b ^ 2 = 0 := by decide
  have h0 : k.IsNonParallel 0 :=
    (CentralProjKey.isNonParallel_iff k 0).mpr (by rw [CentralProjKey.denom_eq]; decide)
  have h1 : k.IsNonParallel 1 :=
    (CentralProjKey.isNonParallel_iff k 1).mpr (by rw [CentralProjKey.denom_eq]; decide)
  have h3 : k.IsNonParallel 3 :=
    (CentralProjKey.isNonParallel_iff k 3).mpr (by rw [CentralProjKey.denom_eq]; decide)
  have h4 : k.IsNonParallel 4 :=
    (CentralProjKey.isNonParallel_iff k 4).mpr (by rw [CentralProjKey.denom_eq]; decide)
  have hct0 : pointCrossRatioSq (centralProjEnc k 0) (centralProjEnc k 1)
      (centralProjEnc k 3) (centralProjEnc k 4) = 0 := by
    rw [pointCrossRatioSq_eq, sqDist2D_centralProjEnc h3 h0, hiso]
    simp
  have hpl4 : plainCrossRatioSq (0 : ZMod 5) 1 3 4 = 4 := by
    rw [plainCrossRatioSq_eq_sq, plainCrossRatio_eq]
    exact zmod_sq_div_eq (by decide) (by decide)
  refine ⟨hk, hiso, h0, h1, h3, h4, hct0, hpl4, ?_⟩
  rw [hct0, hpl4]
  decide

/-- ASCII values of `"#Hello world!"` embedded in `ZMod p`. -/
def helloWorldZMod (p : ℕ) : List (ZMod p) :=
  [35, 72, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 33]

/-- Defining list of `helloWorldZMod p`. -/
theorem helloWorldZMod_eq (p : ℕ) :
    helloWorldZMod p = [35, 72, 101, 108, 108, 111, 32, 119, 111, 114, 108, 100, 33] := by
  rfl

/-- Section 5.3.5 modular key `(5, 6, 2, -3, 4)` over `ZMod 167`. -/
def sec5Key167 : CentralProjKey (ZMod 167) :=
  ⟨5, 6, 2, -3, 4⟩

/-- Non-vacuity witness for `projElGamalScheme 167` on the Section 5.3.5 parameters. -/
theorem sec5_nonvacuity :
    ProjElGamalValidKeyPair (sec5Key167, (83 : ZMod 167), (58 : ZMod 167), 13) (5, 6, 16) ∧
    (∀ x ∈ helloWorldZMod 167, sec5Key167.IsNonParallel x) := by
  have hk : sec5Key167.IsValidKey := (CentralProjKey.isValidKey_iff sec5Key167).mpr
    ⟨by rw [CentralProjKey.delta_eq]; decide, by decide, Or.inl (by decide), Or.inl (by decide)⟩
  refine ⟨⟨hk, by decide, by decide, by decide, rfl, rfl⟩, ?_⟩
  intro x hx
  rw [CentralProjKey.isNonParallel_iff, CentralProjKey.denom_eq]
  simp only [helloWorldZMod, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- **Section 5.3.5 Concrete Verification** (`p = 167, g = 83, x = 16, r = 13`):
confirms `y = 58`, `y^r = 77`, the exact 13 ciphertext pairs of pp. 474–475, exact decryption back
to `"#Hello world!"`, and equal plaintext and ciphertext cross-ratios `[99, 147, 126, 1]`. -/
theorem sec5_3_5_verification :
    ((83 : ZMod 167) ^ 16 = 58) ∧
    ((58 : ZMod 167) ^ 13 = 77) ∧
    ((projElGamalScheme 167).enc (sec5Key167, 83, 58, 13) (helloWorldZMod 167)).2 =
      [(41, 130), (156, 151), (125, 19), (130, 78), (130, 78), (161, 43), (83, 158),
        (153, 149), (161, 43), (114, 123), (130, 78), (60, 87), (154, 94)] ∧
    (projElGamalScheme 167).dec (5, 6, 16)
      ((projElGamalScheme 167).enc (sec5Key167, 83, 58, 13) (helloWorldZMod 167)) =
      helloWorldZMod 167 ∧
    (projElGamalScheme 167).fhaPlain (helloWorldZMod 167) = [99, 147, 126, 1] ∧
    (projElGamalScheme 167).fhaCipher
      ((projElGamalScheme 167).enc (sec5Key167, 83, 58, 13) (helloWorldZMod 167)) =
      [99, 147, 126, 1] := by
  have hnv := sec5_nonvacuity
  have hdec := (projElGamalScheme_isReversible 167).dec_enc (m := helloWorldZMod 167) hnv.1 trivial
  have hfh := (projElGamalScheme_isFeatureHomomorphic 167).fhaCipher_enc hnv.1 hnv.2
  have hplain : (projElGamalScheme 167).fhaPlain (helloWorldZMod 167) = [99, 147, 126, 1] := by
    simp only [projElGamalScheme, helloWorldZMod, blockMap4_cons_four, blockMap4_singleton,
      plainCrossRatioSq_eq_sq, plainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 99) (by decide) (by decide),
      zmod_sq_div_eq (c := 147) (by decide) (by decide),
      zmod_sq_div_eq (c := 126) (by decide) (by decide)]
  have hmask : (58 : ZMod 167) ^ 13 = 77 := by decide
  have henc : ((projElGamalScheme 167).enc (sec5Key167, 83, 58, 13) (helloWorldZMod 167)).2 =
      [(41, 130), (156, 151), (125, 19), (130, 78), (130, 78), (161, 43), (83, 158),
        (153, 149), (161, 43), (114, 123), (130, 78), (60, 87), (154, 94)] := by
    simp only [projElGamalScheme, helloWorldZMod, List.map_cons, List.map_nil, hmask]
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    exact congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) rfl
  exact ⟨by decide, hmask, henc, hdec, hplain, hfh.trans hplain⟩

/-- **Section 5.3.6 Key-Independence Concrete Verification** (pp. 508–514):
with a completely different Section 5.2 key `(8, 12, 25, 78, 34)` over `ZMod 167`, the ciphertext
changes to the exact 13 pairs of p. 511 while the squared cross-ratio remains
`[99, 147, 126, 1]`. -/
theorem sec5_3_6_key_independence_verification :
    let k₂ : CentralProjKey (ZMod 167) := ⟨8, 12, 25, 78, 34⟩
    (helloWorldZMod 167).map (centralProjEnc k₂) =
      [(106, 154), (24, 9), (22, 91), (31, 56), (31, 56), (146, 17), (20, 6), (36, 18),
        (146, 17), (165, 73), (31, 56), (124, 84), (65, 165)] ∧
    blockMap4 pointCrossRatioSq ((helloWorldZMod 167).map (centralProjEnc k₂)) =
      [99, 147, 126, 1] := by
  intro k₂
  have hk₂ : k₂.IsValidKey := (CentralProjKey.isValidKey_iff k₂).mpr
    ⟨by rw [CentralProjKey.delta_eq]; decide, by decide, Or.inl (by decide), Or.inl (by decide)⟩
  have hnp : ∀ x ∈ helloWorldZMod 167, k₂.IsNonParallel x := by
    intro x hx
    rw [CentralProjKey.isNonParallel_iff, CentralProjKey.denom_eq]
    simp only [helloWorldZMod, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have hcr : blockMap4 pointCrossRatioSq ((helloWorldZMod 167).map (centralProjEnc k₂)) =
      blockMap4 plainCrossRatioSq (helloWorldZMod 167) :=
    blockMap4_map_eq (fun _ _ _ _ h₁ h₂ h₃ h₄ ↦
      modCentralProj_crossRatioSq_eq_of_mod_four_eq_three (by decide) hk₂ h₁ h₂ h₃ h₄) _ hnp
  have hplain : blockMap4 plainCrossRatioSq (helloWorldZMod 167) = [99, 147, 126, 1] := by
    simp only [helloWorldZMod, blockMap4_cons_four, blockMap4_singleton,
      plainCrossRatioSq_eq_sq, plainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 99) (by decide) (by decide),
      zmod_sq_div_eq (c := 147) (by decide) (by decide),
      zmod_sq_div_eq (c := 126) (by decide) (by decide)]
  refine ⟨?_, hcr.trans hplain⟩
  simp only [helloWorldZMod, List.map_cons, List.map_nil]
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  refine congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
  exact congrArg₂ List.cons
    (centralProjEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
      (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) rfl

/-- **Section 5.4.4 Concrete Verification** (`p = 167, r_v = 39`, and `p = 100043` collision
resolution, pp. 592–619): confirms `39 ^ 165 = 30 (mod 167)`, the exact 13 ciphertext pairs of
p. 597, exact decryption with `r_v⁻¹ = 30`, the corrupted output of p. 604 when `r_v` is omitted,
matching cross-ratios `[19, 124, 126, 1]` (with block-3 collision `126 = 126` mod `167`), and
collision resolution mod `100043` (`[34459, 3457, 97563, 1]` vs `[34552, 97801, 56962, 1]`). -/
theorem sec5_4_4_verification :
    let ct := randomArrayListEnc sec5Key167 77 39 (helloWorldZMod 167)
    ((39 : ZMod 167) ^ 165 = 30) ∧
    ct = [(163, 100), (156, 151), (125, 19), (130, 78), (49, 24), (161, 43), (83, 158),
      (153, 149), (25, 8), (114, 123), (130, 78), (60, 87), (2, 104)] ∧
    randomArrayListDec 5 6 77 39 ct = helloWorldZMod 167 ∧
    ct.map (projElGamalDecMethod1 5 6 77) =
      [29, 72, 101, 108, 37, 111, 32, 119, 154, 114, 108, 100, 118] ∧
    blockMap4 (fun a b c d ↦ (weightedPlainCrossRatio (39 : ZMod 167) a b c d) ^ 2)
      (helloWorldZMod 167) = [19, 124, 126, 1] ∧
    blockMap4 pointCrossRatioSq ct = [19, 124, 126, 1] ∧
    blockMap4 plainCrossRatioSq (helloWorldZMod 100043) = [34459, 3457, 97563, 1] ∧
    blockMap4 (fun a b c d ↦ (weightedPlainCrossRatio (39 : ZMod 100043) a b c d) ^ 2)
      (helloWorldZMod 100043) = [34552, 97801, 56962, 1] := by
  intro ct
  have hk : sec5Key167.IsValidKey := sec5_nonvacuity.1.1
  have hiso : sec5Key167.a ^ 2 + sec5Key167.b ^ 2 ≠ 0 := sec5_nonvacuity.1.2.1
  have hmask : (77 : ZMod 167) ≠ 0 := by decide
  have hrv : (39 : ZMod 167) ≠ 0 := by decide
  have hct_eq : ct = [(163, 100), (156, 151), (125, 19), (130, 78), (49, 24), (161, 43),
      (83, 158), (153, 149), (25, 8), (114, 123), (130, 78), (60, 87), (2, 104)] := by
    simp only [ct, randomArrayListEnc, helloWorldZMod, List.map_nil, randomArrayEnc_eq]
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    refine congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) ?_
    exact congrArg₂ List.cons
      (projElGamalEnc_zmod_eq (by rw [CentralProjKey.denom_eq]; decide)
        (by rw [CentralProjKey.denom_eq]; decide) (by rw [CentralProjKey.denom_eq]; decide)) rfl
  have hdec : randomArrayListDec 5 6 77 39 ct = helloWorldZMod 167 := by
    have h1 : ∀ x : ZMod 167,
        randomArrayDec 5 6 77 39 (randomArrayEnc sec5Key167 77 39 x) = x :=
      fun x ↦ randomArrayDec_enc hk hmask hrv x
    have h2 : ∀ x : ZMod 167,
        projElGamalDecMethod1 5 6 77 (projElGamalEnc sec5Key167 77 x) = x :=
      fun x ↦ projElGamalDecMethod1_enc hk hmask x
    simp only [ct, randomArrayListEnc, randomArrayListDec, helloWorldZMod, List.map_nil, h1, h2]
  have hwrong : ct.map (projElGamalDecMethod1 5 6 77) =
      [29, 72, 101, 108, 37, 111, 32, 119, 154, 114, 108, 100, 118] := by
    have h2 : ∀ x : ZMod 167,
        projElGamalDecMethod1 5 6 77 (projElGamalEnc sec5Key167 77 x) = x :=
      fun x ↦ projElGamalDecMethod1_enc hk hmask x
    simp only [ct, randomArrayListEnc, helloWorldZMod, List.map_cons, List.map_nil,
      randomArrayEnc_eq, h2]
    decide
  have hplain167 :
      blockMap4 (fun a b c d ↦ (weightedPlainCrossRatio (39 : ZMod 167) a b c d) ^ 2)
        (helloWorldZMod 167) = [19, 124, 126, 1] := by
    simp only [helloWorldZMod, blockMap4_cons_four, blockMap4_singleton,
      weightedPlainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 19) (by decide) (by decide),
      zmod_sq_div_eq (c := 124) (by decide) (by decide),
      zmod_sq_div_eq (c := 126) (by decide) (by decide)]
  have hnp : ∀ x : ZMod 167,
      x ∈ [39 * 35, 72, 101, 108, 39 * 108, 111, 32, 119, 39 * 111, 114, 100] →
        sec5Key167.IsNonParallel x := by
    intro x hx
    rw [CentralProjKey.isNonParallel_iff, CentralProjKey.denom_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hctcr : blockMap4 pointCrossRatioSq ct = [19, 124, 126, 1] := by
    simp only [ct, randomArrayListEnc, helloWorldZMod, List.map_nil, blockMap4_cons_four,
      blockMap4_singleton]
    rw [randomArray_crossRatioSq_eq hk hiso hmask
        (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp)),
      randomArray_crossRatioSq_eq hk hiso hmask
        (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp)),
      randomArray_crossRatioSq_eq hk hiso hmask
        (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp)) (hnp _ (by simp))]
    simp only [weightedPlainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 19) (by decide) (by decide),
      zmod_sq_div_eq (c := 124) (by decide) (by decide),
      zmod_sq_div_eq (c := 126) (by decide) (by decide)]
  have hbig1 : blockMap4 plainCrossRatioSq (helloWorldZMod 100043) = [34459, 3457, 97563, 1] := by
    simp only [helloWorldZMod, blockMap4_cons_four, blockMap4_singleton,
      plainCrossRatioSq_eq_sq, plainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 34459) (by decide) (by decide),
      zmod_sq_div_eq (c := 3457) (by decide) (by decide),
      zmod_sq_div_eq (c := 97563) (by decide) (by decide)]
  have hbig2 :
      blockMap4 (fun a b c d ↦ (weightedPlainCrossRatio (39 : ZMod 100043) a b c d) ^ 2)
        (helloWorldZMod 100043) = [34552, 97801, 56962, 1] := by
    simp only [helloWorldZMod, blockMap4_cons_four, blockMap4_singleton,
      weightedPlainCrossRatio_eq]
    rw [zmod_sq_div_eq (c := 34552) (by decide) (by decide),
      zmod_sq_div_eq (c := 97801) (by decide) (by decide),
      zmod_sq_div_eq (c := 56962) (by decide) (by decide)]
  exact ⟨by decide, hct_eq, hdec, hwrong, hplain167, hctcr, hbig1, hbig2⟩

end ConcreteVerifications

end Papers.arxiv_2410_17106
