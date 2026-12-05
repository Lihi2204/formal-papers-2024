module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "An RSA Cryptosystem over a
   Halidon Group Ring of a Dihedral Group", arXiv:2410.20912, https://arxiv.org/abs/2410.20912.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20912.HalidonInverse
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Proposition 4 (`rd8`), Halidon Structure of `ZMod (p₁ * p₂)`, Two-Stage Cryptosystem & Example 1

Formalizes Proposition 4, Section 3, and Example 1 of A. Telveenus,
*An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group* (`arXiv:2410.20912`, lines
286–461) under standard Lean axioms.

## Main results

- **Proposition 4 (, lines 286–289) — Counterexample, sharpness, and sharp repairs**:
  - `Papers.arxiv_2410_20912.proposition4_counterexample`: concrete disproof of the unguarded
    literal statement for non-squarefree `n = 4 = 2 ^ 2`, `e = 3`, `d = 3`, `x = 2`.
  - `Papers.arxiv_2410_20912.proposition4_not_all_of_not_squarefree`: general sharpness theorem
    showing that for any positive non-squarefree `n` and `2 ≤ e * d`, `x ^ (e * d) ≡ x [ZMOD n]`
    fails for some integer `x`.
  - `Papers.arxiv_2410_20912.proposition4_rd8_squarefree`: sharp repair for all `x : ℤ` when
    `Squarefree n` and `0 < e * d`.
  - `Papers.arxiv_2410_20912.proposition4_rd8_coprime`: sharp repair for arbitrary `n` when
    `IsCoprime x (n : ℤ)` and `0 < e * d`.
  - `Papers.arxiv_2410_20912.proposition4_rd8_prime_mul`: specialization to `n = p₁ * p₂` with
    distinct primes `p₁ ≠ p₂`.
- **Halidon ring structure of `ZMod (p₁ * p₂)` (Section 3, line 291 & Example 1, line 365)**:
  - `Papers.arxiv_2410_20912.isHalidonPrimitiveRoot_zmod_mul_iff`: CRT characterization of
    halidon primitive `m`-th roots of unity in `ZMod (p₁ * p₂)`.
  - `Papers.arxiv_2410_20912.isHalidonRing_zmod_mul_iff`: `ZMod (p₁ * p₂)` is a halidon ring
    with index `m` iff `0 < m` and `m ∣ Nat.gcd (p₁ - 1) (p₂ - 1)`.
  - `Papers.arxiv_2410_20912.isHalidonRing_zmod_mul_max_index`: `Nat.gcd (p₁ - 1) (p₂ - 1)` is
    the maximum halidon index of `ZMod (p₁ * p₂)`.
  - `Papers.arxiv_2410_20912.card_halidonPrimitiveRoots_zmod_mul`: there are exactly
    `(Nat.totient m) ^ 2` halidon primitive `m`-th roots of unity in `ZMod (p₁ * p₂)`.
- **Two-Stage RSA-Dihedral Cryptosystem (Section 3, lines 317–356)**:
  - `Papers.arxiv_2410_20912.rsaEncrypt`, `Papers.arxiv_2410_20912.rsaDecrypt`,
    `Papers.arxiv_2410_20912.stage1_decrypt_encrypt`,
    `Papers.arxiv_2410_20912.twoStageCryptosystem_roundtrip`.
- **Concrete verifications (Example 1 & joint non-vacuity)**:
  - `Papers.arxiv_2410_20912.example1_stage1`: full verification of Example 1 Stage 1
    (`p₁ = 151`, `p₂ = 701`, `n = 105851`, `φ(n) = 105000`, `e = 65537`, `d = 48473`, `m = 50`,
    `ω = 37199`, `400` primitive roots, `c = 104726`, decryption recovering `37199`).
  - `Papers.arxiv_2410_20912.example1_stage2`: full verification of Example 1 Stage 2 on the
    exact 100-component plaintext `example1Plaintext` and ciphertext `example1Ciphertext` in
    `(ZMod (151 * 701)) D_50`, confirming `u * y = 1`, `y * u = 1`,
    `halidonDihedralInv 37199 u = y`, and `halidonDihedralInv 37199 y = u`.
  - `Papers.arxiv_2410_20912.nonabelian_cryptosystem_witness`: non-degenerate joint non-vacuity
    witness of the full two-stage cryptosystem over `ZMod (7 * 13)` and non-abelian `D_3`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_20912

/-! ### Proposition 4: Counterexample, sharpness, and sharp repairs -/

section PropositionFour

/-- Concrete counterexample to the unguarded literal statement of Proposition 4 (,
`arXiv:2410.20912`, lines 286–289): for non-squarefree `n = 4 = 2 ^ 2`, `e = 3`, `d = 3`,
we have `Nat.Coprime e (Nat.totient n)` and `e * d ≡ 1 [MOD Nat.totient n]`, yet
`(2 : ℤ) ^ (3 * 3) ≢ 2 [ZMOD 4]`. -/
theorem proposition4_counterexample :
    Nat.Coprime 3 (Nat.totient 4) ∧
    3 * 3 ≡ 1 [MOD Nat.totient 4] ∧
    ¬ ((2 : ℤ) ^ (3 * 3) ≡ (2 : ℤ) [ZMOD (4 : ℕ)]) := by
  decide

/-- General sharpness theorem for Proposition 4: for every positive non-squarefree
modulus `n` and every `e, d` with `2 ≤ e * d`, there exists an integer `x` with
`x ^ (e * d) ≢ x [ZMOD n]`. -/
theorem proposition4_not_all_of_not_squarefree {n e d : ℕ} (hn : 0 < n) (hnsq : ¬ Squarefree n)
    (hed : 2 ≤ e * d) :
    ∃ x : ℤ, ¬ (x ^ (e * d) ≡ x [ZMOD (n : ℤ)]) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  rcases hnsq with ⟨p, hp, hpp⟩
  rcases hpp with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  refine ⟨((p * k : ℕ) : ℤ), fun hmod ↦ ?_⟩
  have hdvd_sq : n ∣ (p * k) ^ 2 := by
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  have hdvd_pow : n ∣ (p * k) ^ (e * d) := by
    have hpow : (p * k) ^ 2 ∣ (p * k) ^ (e * d) := pow_dvd_pow (p * k) hed
    exact hdvd_sq.trans hpow
  have hpow_zero : ((p * k : ℕ) : ℤ) ^ (e * d) ≡ 0 [ZMOD (n : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    exact_mod_cast hdvd_pow
  have hx_zero : ((p * k : ℕ) : ℤ) ≡ 0 [ZMOD (n : ℤ)] := hmod.symm.trans hpow_zero
  rw [Int.modEq_zero_iff_dvd] at hx_zero
  have hdvd_nat : n ∣ p * k := Int.ofNat_dvd.mp hx_zero
  have hle : n ≤ p * k := Nat.le_of_dvd (Nat.mul_pos hp.pos hk_pos) hdvd_nat
  have hlt : p * k < n := by
    rw [hk]
    have hp1 : 1 < p := hp.one_lt
    nlinarith
  omega

/-- Sharp Repair A of Proposition 4 (, `arXiv:2410.20912`, lines 286–289):
when `n` is squarefree, `0 < e * d`, and `e * d ≡ 1 [MOD n.totient]`, every integer `x`
satisfies `x ^ (e * d) ≡ x [ZMOD n]`, and consequently `c ≡ x ^ e [ZMOD n]` implies
`c ^ d ≡ x [ZMOD n]`. -/
theorem proposition4_rd8_squarefree {n e d : ℕ} (hsq : Squarefree n) (hed_pos : 0 < e * d)
    (hed : e * d ≡ 1 [MOD n.totient]) (x : ℤ) :
    x ^ (e * d) ≡ x [ZMOD (n : ℤ)] ∧
      ∀ c : ℤ, c ≡ x ^ e [ZMOD (n : ℤ)] → c ^ d ≡ x [ZMOD (n : ℤ)] := by
  have hdvd_tot : n.totient ∣ e * d - 1 := by
    have h1 : 1 ≤ e * d := hed_pos
    exact (Nat.modEq_iff_dvd' h1).mp hed.symm
  rcases hdvd_tot with ⟨q, hq⟩
  have hed_eq : e * d = 1 + n.totient * q := by omega
  have hmain : x ^ (e * d) ≡ x [ZMOD (n : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hprod_eq : (∏ p ∈ n.primeFactors, (p : ℤ)) = (n : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [← hprod_eq]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp r hr hpr
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hr' : r.Prime := Nat.prime_of_mem_primeFactors hr
      exact (Nat.coprime_primes hp' hr').mpr hpr |>.isCoprime.intCast
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp_prime⟩
      have htot_dvd : p - 1 ∣ n.totient := by
        rw [← Nat.totient_prime hp_prime]
        exact Nat.totient_dvd_of_dvd hp_dvd_n
      rcases htot_dvd with ⟨t, ht⟩
      have hzmod : ((x - x ^ (e * d) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_pow, sub_eq_zero]
        by_cases hx0 : (x : ZMod p) = 0
        · rw [hx0, zero_pow (Nat.ne_of_gt hed_pos)]
        · rw [hed_eq, ht, pow_add, pow_one, mul_assoc, pow_mul,
            ZMod.pow_card_sub_one_eq_one hx0, one_pow, mul_one]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzmod
  refine ⟨hmain, fun c hc ↦ ?_⟩
  calc
    c ^ d ≡ (x ^ e) ^ d [ZMOD (n : ℤ)] := hc.pow d
    _ = x ^ (e * d) := (pow_mul x e d).symm
    _ ≡ x [ZMOD (n : ℤ)] := hmain

/-- Sharp Repair B of Proposition 4 (, `arXiv:2410.20912`, lines 286–289):
for an arbitrary modulus `n`, if `0 < e * d`, `e * d ≡ 1 [MOD n.totient]`, and
`IsCoprime x (n : ℤ)`, then `x ^ (e * d) ≡ x [ZMOD n]`, and `c ≡ x ^ e [ZMOD n]` implies
`c ^ d ≡ x [ZMOD n]`. -/
theorem proposition4_rd8_coprime {n e d : ℕ} (hed_pos : 0 < e * d)
    (hed : e * d ≡ 1 [MOD n.totient]) {x : ℤ} (hcop : IsCoprime x (n : ℤ)) :
    x ^ (e * d) ≡ x [ZMOD (n : ℤ)] ∧
      ∀ c : ℤ, c ≡ x ^ e [ZMOD (n : ℤ)] → c ^ d ≡ x [ZMOD (n : ℤ)] := by
  have hdvd_tot : n.totient ∣ e * d - 1 := (Nat.modEq_iff_dvd' hed_pos).mp hed.symm
  rcases hdvd_tot with ⟨q, hq⟩
  have hed_eq : e * d = 1 + n.totient * q := by omega
  have hunit : IsUnit (x : ZMod n) := by
    rcases hcop with ⟨a, b, hab⟩
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod n)) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self,
      mul_zero, add_zero] at hcast
    exact ⟨⟨(x : ZMod n), (a : ZMod n), by rw [mul_comm]; exact hcast, hcast⟩, rfl⟩
  rcases hunit with ⟨u, hu⟩
  have hmain : x ^ (e * d) ≡ x [ZMOD (n : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ← hu, hed_eq, pow_add, pow_one, pow_mul,
      ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one, one_pow, mul_one]
  refine ⟨hmain, fun c hc ↦ ?_⟩
  calc
    c ^ d ≡ (x ^ e) ^ d [ZMOD (n : ℤ)] := hc.pow d
    _ = x ^ (e * d) := (pow_mul x e d).symm
    _ ≡ x [ZMOD (n : ℤ)] := hmain

/-- Specialization of Proposition 4 to a product `n = p₁ * p₂` of two distinct
primes (`arXiv:2410.20912`, Section 3, Stage 1). -/
theorem proposition4_rd8_prime_mul {p₁ p₂ e d : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hed : e * d ≡ 1 [MOD (p₁ - 1) * (p₂ - 1)]) (x : ZMod (p₁ * p₂)) :
    x ^ (e * d) = x ∧ (x ^ e) ^ d = x := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have htot : (p₁ * p₂).totient = (p₁ - 1) * (p₂ - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  have hsq : Squarefree (p₁ * p₂) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have htot_gt : 1 < (p₁ - 1) * (p₂ - 1) := by
    have h1 : 2 ≤ p₁ := hp₁.two_le
    have h2 : 2 ≤ p₂ := hp₂.two_le
    have hcases : (p₁ - 1 ≥ 1 ∧ p₂ - 1 ≥ 2) ∨ (p₁ - 1 ≥ 2 ∧ p₂ - 1 ≥ 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hed_pos : 0 < e * d := by
    by_contra h0
    have he0 : e * d = 0 := by omega
    rw [he0] at hed
    have hmod : 0 % ((p₁ - 1) * (p₂ - 1)) = 1 % ((p₁ - 1) * (p₂ - 1)) := hed
    rw [Nat.zero_mod, Nat.mod_eq_of_lt htot_gt] at hmod
    omega
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  have hmod := (proposition4_rd8_squarefree hsq hed_pos (htot ▸ hed) (x.val : ℤ)).1
  have hpow : x ^ (e * d) = x := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow] at hmod
    simpa [ZMod.natCast_zmod_val] using hmod
  exact ⟨hpow, by rw [← pow_mul, hpow]⟩

end PropositionFour

/-! ### Section 3: Halidon ring structure and root count of `ZMod (p₁ * p₂)` -/

section ZModHalidon

private lemma chineseRemainder_apply_eq {a b : ℕ} [NeZero (a * b)] (h : Nat.Coprime a b)
    (x : ZMod (a * b)) :
    ZMod.chineseRemainder h x =
      (ZMod.castHom (dvd_mul_right a b) (ZMod a) x,
       ZMod.castHom (dvd_mul_left b a) (ZMod b) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
  rfl

/-- CRT characterization of halidon primitive `m`-th roots of unity in `ZMod (p₁ * p₂)` for
distinct primes `p₁ ≠ p₂`: when `0 < m` and `m` is invertible in `ZMod (p₁ * p₂)`, `ω` is a
halidon primitive `m`-th root iff its reductions modulo `p₁` and `p₂` are both primitive `m`-th
roots of unity. -/
theorem isHalidonPrimitiveRoot_zmod_mul_iff {p₁ p₂ m : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hm_pos : 0 < m) (hm_unit : IsUnit (m : ZMod (p₁ * p₂)))
    (ω : ZMod (p₁ * p₂)) :
    IsHalidonPrimitiveRoot ω m ↔
      IsPrimitiveRoot (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) ω) m ∧
      IsPrimitiveRoot (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) ω) m := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  let φ := ZMod.chineseRemainder hcop
  let π₁ := ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁)
  let π₂ := ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂)
  constructor
  · intro hω
    have hunit₁ : IsUnit (m : ZMod p₁) := by
      have := hm_unit.map π₁
      simpa using this
    have hunit₂ : IsUnit (m : ZMod p₂) := by
      have := hm_unit.map π₂
      simpa using this
    have hmk : ∀ {p : ℕ} [Fact p.Prime] (π : ZMod (p₁ * p₂) →+* ZMod p),
        IsUnit (m : ZMod p) → IsPrimitiveRoot (π ω) m := by
      intro p _ π hu
      refine ⟨by rw [← map_pow, hω.pow_eq_one, map_one], fun l hl ↦ ?_⟩
      by_contra hndvd
      have hr0 : 0 < l % m := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
      have hrm : l % m < m := Nat.mod_lt l hm_pos
      have hpow_r : π ω ^ (l % m) = 1 := by
        have hdiv : l = m * (l / m) + l % m := (Nat.div_add_mod l m).symm
        have hpow_m : π ω ^ m = 1 := by rw [← map_pow, hω.pow_eq_one, map_one]
        rw [hdiv, pow_add, pow_mul, hpow_m, one_pow, one_mul] at hl
        exact hl
      have hsum := congrArg π (hω.sum_pow_eq_zero (l % m) hr0 hrm)
      simp only [map_sum, map_pow, map_zero, hpow_r, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one] at hsum
      exact hu.ne_zero hsum
    exact ⟨hmk π₁ hunit₁, hmk π₂ hunit₂⟩
  · rintro ⟨h₁, h₂⟩
    have hh₁ : IsHalidonPrimitiveRoot (π₁ ω) m :=
      isHalidonPrimitiveRoot_iff_isPrimitiveRoot_of_isDomain.mpr ⟨hm_pos, h₁⟩
    have hh₂ : IsHalidonPrimitiveRoot (π₂ ω) m :=
      isHalidonPrimitiveRoot_iff_isPrimitiveRoot_of_isDomain.mpr ⟨hm_pos, h₂⟩
    have hφ : ∀ x : ZMod (p₁ * p₂), φ x = (π₁ x, π₂ x) := chineseRemainder_apply_eq hcop
    refine ⟨hm_pos, ?_, ?_, ?_⟩
    · apply φ.injective
      rw [map_pow, map_one, hφ, Prod.pow_def, hh₁.pow_eq_one, hh₂.pow_eq_one]
      rfl
    · intro k hk0 hkm hk1
      have hk1' := congrArg π₁ hk1
      rw [map_pow, map_one] at hk1'
      exact hh₁.pow_ne_one k hk0 hkm hk1'
    · intro r hr0 hrm
      apply φ.injective
      rw [map_sum, map_zero]
      have hpair : ∑ k ∈ Finset.range m, φ ((ω ^ r) ^ k) =
          (∑ k ∈ Finset.range m, (π₁ ω ^ r) ^ k, ∑ k ∈ Finset.range m, (π₂ ω ^ r) ^ k) := by
        rw [Prod.ext_iff]
        constructor
        · change (AddMonoidHom.fst (ZMod p₁) (ZMod p₂)) (∑ k ∈ Finset.range m, φ ((ω ^ r) ^ k)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hφ, map_pow]
          rfl
        · change (AddMonoidHom.snd (ZMod p₁) (ZMod p₂)) (∑ k ∈ Finset.range m, φ ((ω ^ r) ^ k)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hφ, map_pow]
          rfl
      rw [hpair, hh₁.sum_pow_eq_zero r hr0 hrm, hh₂.sum_pow_eq_zero r hr0 hrm]
      rfl

/-- Exact characterization of halidon indices of `ZMod (p₁ * p₂)` (`arXiv:2410.20912`, Section 3,
line 291): for distinct primes `p₁ ≠ p₂`, `ZMod (p₁ * p₂)` is a halidon ring with index `m` if
and only if `0 < m` and `m ∣ Nat.gcd (p₁ - 1) (p₂ - 1)`. -/
theorem isHalidonRing_zmod_mul_iff {p₁ p₂ m : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) :
    IsHalidonRing (ZMod (p₁ * p₂)) m ↔ 0 < m ∧ m ∣ Nat.gcd (p₁ - 1) (p₂ - 1) := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  constructor
  · rintro ⟨hm_unit, ω, hω⟩
    have hm_pos : 0 < m := hω.pos
    rcases (isHalidonPrimitiveRoot_zmod_mul_iff hp₁ hp₂ hne hm_pos hm_unit ω).mp hω with ⟨h₁, h₂⟩
    have hdvd : ∀ {p : ℕ} [Fact p.Prime] {a : ZMod p}, IsPrimitiveRoot a m → m ∣ p - 1 := by
      intro p _ a ha
      have ha0 : a ≠ 0 := ha.ne_zero (Nat.ne_of_gt hm_pos)
      exact ha.dvd_of_pow_eq_one (p - 1) (ZMod.pow_card_sub_one_eq_one ha0)
    exact ⟨hm_pos, Nat.dvd_gcd (hdvd h₁) (hdvd h₂)⟩
  · rintro ⟨hm_pos, hdvd⟩
    have hdvd₁ : m ∣ p₁ - 1 := hdvd.trans (Nat.gcd_dvd_left _ _)
    have hdvd₂ : m ∣ p₂ - 1 := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hcop_m : Nat.Coprime m (p₁ * p₂) := by
      have hp1_gt := hp₁.one_lt
      have hp2_gt := hp₂.one_lt
      refine Nat.Coprime.mul_right ?_ ?_
      · exact (hp₁.coprime_iff_not_dvd.mpr fun h ↦ by
          have hle : p₁ ≤ p₁ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1_gt) (h.trans hdvd₁)
          omega).symm
      · exact (hp₂.coprime_iff_not_dvd.mpr fun h ↦ by
          have hle : p₂ ≤ p₂ - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp2_gt) (h.trans hdvd₂)
          omega).symm
    have hm_unit : IsUnit (m : ZMod (p₁ * p₂)) := (ZMod.isUnit_iff_coprime m (p₁ * p₂)).mpr hcop_m
    have hex_prim : ∀ {p : ℕ} [Fact p.Prime], m ∣ p - 1 → ∃ a : ZMod p, IsPrimitiveRoot a m := by
      intro p hp_fact hmp
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hord_g : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp_fact.out]
      have hdiv_pos : 0 < (p - 1) / m :=
        Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp_fact.out.one_lt) hmp) hm_pos
      let u : (ZMod p)ˣ := g ^ ((p - 1) / m)
      have hord_u : orderOf u = m := by
        rw [orderOf_pow' g (Nat.ne_of_gt hdiv_pos), hord_g]
        have hmul : (p - 1) / m * m = p - 1 := Nat.div_mul_cancel hmp
        have hgcd : Nat.gcd (p - 1) ((p - 1) / m) = (p - 1) / m :=
          Nat.gcd_eq_right ⟨m, hmul.symm⟩
        rw [hgcd]
        exact Nat.div_eq_of_eq_mul_right hdiv_pos hmul.symm
      have hord_val : orderOf (u : ZMod p) = m :=
        (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).trans hord_u
      refine ⟨(u : ZMod p), ?_, fun l hl ↦ ?_⟩
      · rw [← hord_val, pow_orderOf_eq_one]
      · rw [← hord_val]
        exact orderOf_dvd_of_pow_eq_one hl
    obtain ⟨a₁, ha₁⟩ := hex_prim hdvd₁
    obtain ⟨a₂, ha₂⟩ := hex_prim hdvd₂
    let φ := ZMod.chineseRemainder hcop
    let ω := φ.symm (a₁, a₂)
    have hω_eq : φ ω = (a₁, a₂) := φ.apply_symm_apply (a₁, a₂)
    have hω_pair := chineseRemainder_apply_eq hcop ω
    have hω : IsHalidonPrimitiveRoot ω m := by
      rw [isHalidonPrimitiveRoot_zmod_mul_iff hp₁ hp₂ hne hm_pos hm_unit ω]
      rcases Prod.mk.inj (hω_pair.symm.trans hω_eq) with ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨ha₁, ha₂⟩
    exact ⟨hm_unit, ω, hω⟩

/-- Maximum halidon index of `ZMod (p₁ * p₂)` (`arXiv:2410.20912`, Section 3, line 291):
`Nat.gcd (p₁ - 1) (p₂ - 1)` is the greatest index making `ZMod (p₁ * p₂)` a halidon ring. -/
theorem isHalidonRing_zmod_mul_max_index {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) :
    IsHalidonRing (ZMod (p₁ * p₂)) (Nat.gcd (p₁ - 1) (p₂ - 1)) ∧
      ∀ m : ℕ, IsHalidonRing (ZMod (p₁ * p₂)) m → m ≤ Nat.gcd (p₁ - 1) (p₂ - 1) := by
  have hgcd_pos : 0 < Nat.gcd (p₁ - 1) (p₂ - 1) :=
    Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp₁.one_lt)
  refine ⟨(isHalidonRing_zmod_mul_iff hp₁ hp₂ hne).mpr ⟨hgcd_pos, dvd_rfl⟩, fun m hm ↦ ?_⟩
  rcases (isHalidonRing_zmod_mul_iff hp₁ hp₂ hne).mp hm with ⟨_, hdvd⟩
  exact Nat.le_of_dvd hgcd_pos hdvd

/-- Exact root-counting theorem (`arXiv:2410.20912`, Example 1, line 365): for distinct primes
`p₁ ≠ p₂` and any `0 < m` dividing `Nat.gcd (p₁ - 1) (p₂ - 1)`, the number of halidon primitive
`m`-th roots of unity in `ZMod (p₁ * p₂)` is `(Nat.totient m) ^ 2`. -/
theorem card_halidonPrimitiveRoots_zmod_mul {p₁ p₂ m : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hm_pos : 0 < m) (hdvd : m ∣ Nat.gcd (p₁ - 1) (p₂ - 1)) :
    Nat.card { ω : ZMod (p₁ * p₂) // IsHalidonPrimitiveRoot ω m } = (Nat.totient m) ^ 2 := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero (p₁ * p₂) := ⟨Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  have hhal : IsHalidonRing (ZMod (p₁ * p₂)) m :=
    (isHalidonRing_zmod_mul_iff hp₁ hp₂ hne).mpr ⟨hm_pos, hdvd⟩
  have hm_unit : IsUnit (m : ZMod (p₁ * p₂)) := hhal.isUnit_index
  rcases hhal.exists_primitiveRoot with ⟨ω₀, hω₀⟩
  rcases (isHalidonPrimitiveRoot_zmod_mul_iff hp₁ hp₂ hne hm_pos hm_unit ω₀).mp hω₀ with
    ⟨hprim₁, hprim₂⟩
  let φ := ZMod.chineseRemainder hcop
  let e : { ω : ZMod (p₁ * p₂) // IsHalidonPrimitiveRoot ω m } ≃
      { a : ZMod p₁ // IsPrimitiveRoot a m } × { b : ZMod p₂ // IsPrimitiveRoot b m } :=
    { toFun := fun ⟨ω, hω⟩ ↦
        let h := (isHalidonPrimitiveRoot_zmod_mul_iff hp₁ hp₂ hne hm_pos hm_unit ω).mp hω
        (⟨ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) ω, h.1⟩,
         ⟨ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) ω, h.2⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
        ⟨φ.symm (a, b), by
          rw [isHalidonPrimitiveRoot_zmod_mul_iff hp₁ hp₂ hne hm_pos hm_unit]
          rcases Prod.mk.inj ((chineseRemainder_apply_eq hcop (φ.symm (a, b))).symm.trans
            (φ.apply_symm_apply (a, b))) with ⟨h1, h2⟩
          rw [h1, h2]
          exact ⟨ha, hb⟩⟩
      left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (by
        have hpair := chineseRemainder_apply_eq hcop ω
        change φ.symm (ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) ω,
          ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) ω) = ω
        rw [← hpair]
        exact φ.symm_apply_apply ω)
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ by
        have hpair := (chineseRemainder_apply_eq hcop (φ.symm (a, b))).symm.trans
          (φ.apply_symm_apply (a, b))
        ext
        · exact congrArg Prod.fst hpair
        · exact congrArg Prod.snd hpair }
  have hcard_prime : ∀ {p : ℕ} [Fact p.Prime] {ζ : ZMod p}, IsPrimitiveRoot ζ m →
      Nat.card { a : ZMod p // IsPrimitiveRoot a m } = Nat.totient m := by
    intro p _ ζ hζ
    classical
    have heq : { a : ZMod p // IsPrimitiveRoot a m } ≃ primitiveRoots m (ZMod p) :=
      Equiv.subtypeEquivRight fun a ↦ (mem_primitiveRoots hm_pos).symm
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hζ.card_primitiveRoots]
  rw [Nat.card_congr e, Nat.card_prod, hcard_prime hprim₁, hcard_prime hprim₂, sq]

end ZModHalidon

/-! ### Section 3: Two-Stage RSA-Dihedral Cryptosystem -/

section TwoStageCryptosystem

/-- Stage 1 RSA encryption `ω ↦ ω ^ e` in `ZMod n` (`arXiv:2410.20912`, Section 3, line 330). -/
def rsaEncrypt (n e : ℕ) (ω : ZMod n) : ZMod n := ω ^ e

/-- Stage 1 RSA decryption `c ↦ c ^ d` in `ZMod n` (`arXiv:2410.20912`, Section 3, line 335). -/
def rsaDecrypt (n d : ℕ) (c : ZMod n) : ZMod n := c ^ d

/-- Equation lemma for `rsaEncrypt`. -/
theorem rsaEncrypt_eq (n e : ℕ) (ω : ZMod n) : rsaEncrypt n e ω = ω ^ e := by rfl

/-- Equation lemma for `rsaDecrypt`. -/
theorem rsaDecrypt_eq (n d : ℕ) (c : ZMod n) : rsaDecrypt n d c = c ^ d := by rfl

/-- Stage 1 RSA round-trip correctness (`arXiv:2410.20912`, Section 3, lines 318–336):
for distinct primes `p₁ ≠ p₂` and exponents `e * d ≡ 1 [MOD (p₁ - 1) * (p₂ - 1)]`, Alice recovers
Bob's secret `ω` via `rsaDecrypt (p₁ * p₂) d (rsaEncrypt (p₁ * p₂) e ω) = ω`. -/
theorem stage1_decrypt_encrypt {p₁ p₂ e d : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hed : e * d ≡ 1 [MOD (p₁ - 1) * (p₂ - 1)]) (ω : ZMod (p₁ * p₂)) :
    rsaDecrypt (p₁ * p₂) d (rsaEncrypt (p₁ * p₂) e ω) = ω :=
  (proposition4_rd8_prime_mul hp₁ hp₂ hne hed ω).2

/-- Full end-to-end correctness of the two-stage RSA-Dihedral Halidon cryptosystem
(`arXiv:2410.20912`, Section 3, lines 317–356):
1. In Stage 1, Bob sends `c = rsaEncrypt (p₁ * p₂) e ω` and Alice recovers
   `ω' = rsaDecrypt (p₁ * p₂) d c = ω`.
2. In Stage 2, Bob encrypts an invertible plaintext `u ∈ (ZMod (p₁ * p₂)) D_m` (satisfying the
   Remark 1 invertibility condition `∀ k, IsUnit (blockDet ω u k)`) as `y = halidonDihedralInv ω u`,
   and Alice decrypts `y` with `ω'` via `halidonDihedralInv ω' y = u`. -/
theorem twoStageCryptosystem_roundtrip {p₁ p₂ m e d : ℕ} [NeZero m]
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hdvd : m ∣ Nat.gcd (p₁ - 1) (p₂ - 1))
    (hed : e * d ≡ 1 [MOD (p₁ - 1) * (p₂ - 1)])
    {ω : ZMod (p₁ * p₂)} (hω : IsHalidonPrimitiveRoot ω m)
    (u : MonoidAlgebra (ZMod (p₁ * p₂)) (DihedralGroup m))
    (hdet : ∀ k : Fin m, IsUnit (blockDet ω u k)) :
    let c := rsaEncrypt (p₁ * p₂) e ω
    let y := halidonDihedralInv ω u
    let ω' := rsaDecrypt (p₁ * p₂) d c
    ω' = ω ∧ halidonDihedralInv ω' y = u := by
  intro c y ω'
  have hω_rec : ω' = ω := stage1_decrypt_encrypt hp₁ hp₂ hne hed ω
  have hm_unit : IsUnit (m : ZMod (p₁ * p₂)) :=
    ((isHalidonRing_zmod_mul_iff hp₁ hp₂ hne).mpr ⟨hω.pos, hdvd⟩).isUnit_index
  refine ⟨hω_rec, ?_⟩
  rw [hω_rec]
  exact halidonDihedralInv_involutive hω hm_unit u hdet

end TwoStageCryptosystem

/-! ### Example 1 and Joint Non-Vacuity Witnesses -/

section ConcreteVerifications

private lemma isPrimitiveRoot_50_of_checks {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (h50 : a ^ 50 = 1) (h25 : a ^ 25 ≠ 1) (h10 : a ^ 10 ≠ 1) :
    IsPrimitiveRoot a 50 := by
  refine ⟨h50, fun l hl ↦ ?_⟩
  have hord_dvd : orderOf a ∣ 50 := orderOf_dvd_of_pow_eq_one h50
  have hord_eq : orderOf a = 50 := by
    have hne25 : ¬ orderOf a ∣ 25 := fun h ↦ h25 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hne10 : ¬ orderOf a ∣ 10 := fun h ↦ h10 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hmem : orderOf a ∈ Nat.divisors 50 := Nat.mem_divisors.mpr ⟨hord_dvd, by decide⟩
    have hdiv50 : Nat.divisors 50 = {1, 2, 5, 10, 25, 50} := by decide
    rw [hdiv50] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact absurd (by rw [h]; decide) hne25
    · exact absurd (by rw [h]; decide) hne10
    · exact absurd (by rw [h]; decide) hne25
    · exact absurd (by rw [h]) hne10
    · exact absurd (by rw [h]) hne25
    · exact h
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one hl

private lemma isPrimitiveRoot_3_of_checks {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (h3 : a ^ 3 = 1) (h1 : a ≠ 1) : IsPrimitiveRoot a 3 := by
  refine ⟨h3, fun l hl ↦ ?_⟩
  have hord_dvd : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one h3
  have hne1 : orderOf a ≠ 1 := fun h ↦ h1 (orderOf_eq_one_iff.mp h)
  have h3p : Nat.Prime 3 := by norm_num
  have hord_eq : orderOf a = 3 := by
    rcases (Nat.dvd_prime h3p).mp hord_dvd with h | h
    · exact absurd h hne1
    · exact h
  rw [← hord_eq]
  exact orderOf_dvd_of_pow_eq_one hl

private lemma example1_pow_65537 : (37199 : ZMod 105851) ^ 65537 = 104726 := by
  have h1 : (37199 : ZMod 105851) ^ 2 = 81329 := by decide
  have h2 : (81329 : ZMod 105851) ^ 2 = 94804 := by decide
  have h3 : (94804 : ZMod 105851) ^ 2 = 95857 := by decide
  have h4 : (95857 : ZMod 105851) ^ 2 = 62543 := by decide
  have h5 : (62543 : ZMod 105851) ^ 2 = 8995 := by decide
  have h6 : (8995 : ZMod 105851) ^ 2 = 39861 := by decide
  have h7 : (39861 : ZMod 105851) ^ 2 = 75811 := by decide
  have h8 : (75811 : ZMod 105851) ^ 2 = 21825 := by decide
  have h9 : (21825 : ZMod 105851) ^ 2 = 1125 := by decide
  have h10 : (1125 : ZMod 105851) ^ 2 = 101264 := by decide
  have h11 : (101264 : ZMod 105851) ^ 2 = 82071 := by decide
  have h12 : (82071 : ZMod 105851) ^ 2 = 32358 := by decide
  have h13 : (32358 : ZMod 105851) ^ 2 = 67923 := by decide
  have h14 : (67923 : ZMod 105851) ^ 2 = 18094 := by decide
  have h15 : (18094 : ZMod 105851) ^ 2 = 101544 := by decide
  have h16 : (101544 : ZMod 105851) ^ 2 = 26324 := by decide
  have hfin : (26324 : ZMod 105851) * 37199 = 104726 := by decide
  have hexp : (65537 : ℕ) = 2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 *
      (2 * (2 * (2 * (2 * (2 * (2 * (2 * 2)))))))))))))) + 1 := by norm_num
  rw [hexp, pow_succ]
  simp only [pow_mul, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfin]

/-- Complete verification of **Example 1, Stage 1** (`arXiv:2410.20912`, lines 357–368):
- `p₁ = 151` and `p₂ = 701` are distinct primes with `n = 151 * 701 = 105851`,
  `φ(n) = 105000`, and maximum halidon index `gcd(150, 700) = 50`;
- `e = 65537`, `d = 48473` satisfy `gcd(e, φ(n)) = 1` and `e * d ≡ 1 [MOD φ(n)]`;
- `ω = 37199` is a halidon primitive `50`-th root of unity in `ZMod 105851`, and there are
  exactly `φ(50)^2 = 400` such roots;
- `rsaEncrypt 105851 65537 37199 = 104726` and `rsaDecrypt 105851 48473 104726 = 37199`. -/
theorem example1_stage1 :
    Nat.Prime 151 ∧ Nat.Prime 701 ∧ (151 : ℕ) ≠ 701 ∧
    151 * 701 = 105851 ∧
    Nat.totient 105851 = 105000 ∧
    Nat.gcd (151 - 1) (701 - 1) = 50 ∧
    Nat.Coprime 65537 105000 ∧
    65537 * 48473 ≡ 1 [MOD 105000] ∧
    IsHalidonPrimitiveRoot (37199 : ZMod (151 * 701)) 50 ∧
    Nat.card { ω : ZMod (151 * 701) // IsHalidonPrimitiveRoot ω 50 } = 400 ∧
    rsaEncrypt (151 * 701) 65537 37199 = 104726 ∧
    rsaDecrypt (151 * 701) 48473 104726 = 37199 := by
  have hp1 : Nat.Prime 151 := by norm_num
  have hp2 : Nat.Prime 701 := by norm_num
  have hne : (151 : ℕ) ≠ 701 := by norm_num
  have hn : 151 * 701 = 105851 := by norm_num
  have hcop : Nat.Coprime 151 701 := (Nat.coprime_primes hp1 hp2).mpr hne
  have htot : Nat.totient 105851 = 105000 := by
    rw [← hn, Nat.totient_mul hcop, Nat.totient_prime hp1, Nat.totient_prime hp2]
  have hgcd : Nat.gcd (151 - 1) (701 - 1) = 50 := by norm_num
  have hcop_e : Nat.Coprime 65537 105000 := by norm_num
  have hed : 65537 * 48473 ≡ 1 [MOD 105000] := by decide
  have hval1 : ZMod.castHom (dvd_mul_right 151 701) (ZMod 151) (37199 : ZMod (151 * 701)) =
      (53 : ZMod 151) := by decide
  have h53_50 : (53 : ZMod 151) ^ 50 = 1 := by decide
  have h53_25 : (53 : ZMod 151) ^ 25 ≠ 1 := by decide
  have h53_10 : (53 : ZMod 151) ^ 10 ≠ 1 := by decide
  have hval2 : ZMod.castHom (dvd_mul_left 701 151) (ZMod 701) (37199 : ZMod (151 * 701)) =
      (46 : ZMod 701) := by decide
  have h46_50 : (46 : ZMod 701) ^ 50 = 1 := by decide
  have h46_25 : (46 : ZMod 701) ^ 25 ≠ 1 := by decide
  have h46_10 : (46 : ZMod 701) ^ 10 ≠ 1 := by decide
  have hm_unit : IsUnit ((50 : ℕ) : ZMod (151 * 701)) :=
    ((isHalidonRing_zmod_mul_iff hp1 hp2 hne).mpr ⟨by norm_num, by rw [hgcd]⟩).isUnit_index
  have : Fact (Nat.Prime 151) := ⟨hp1⟩
  have : Fact (Nat.Prime 701) := ⟨hp2⟩
  have hprim1 : IsPrimitiveRoot
      (ZMod.castHom (dvd_mul_right 151 701) (ZMod 151) (37199 : ZMod (151 * 701))) 50 := by
    rw [hval1]
    exact isPrimitiveRoot_50_of_checks h53_50 h53_25 h53_10
  have hprim2 : IsPrimitiveRoot
      (ZMod.castHom (dvd_mul_left 701 151) (ZMod 701) (37199 : ZMod (151 * 701))) 50 := by
    rw [hval2]
    exact isPrimitiveRoot_50_of_checks h46_50 h46_25 h46_10
  have hω : IsHalidonPrimitiveRoot (37199 : ZMod (151 * 701)) 50 :=
    (isHalidonPrimitiveRoot_zmod_mul_iff hp1 hp2 hne (by norm_num) hm_unit _).mpr ⟨hprim1, hprim2⟩
  have hcard : Nat.card { ω : ZMod (151 * 701) // IsHalidonPrimitiveRoot ω 50 } = 400 := by
    rw [card_halidonPrimitiveRoots_zmod_mul hp1 hp2 hne (by norm_num) (by rw [hgcd])]
    decide
  have henc : rsaEncrypt (151 * 701) 65537 37199 = 104726 := by
    rw [rsaEncrypt_eq]
    simpa [hn] using example1_pow_65537
  have hdec : rsaDecrypt (151 * 701) 48473 104726 = 37199 := by
    rw [← henc]
    exact stage1_decrypt_encrypt hp1 hp2 hne (by simpa using hed) 37199
  exact ⟨hp1, hp2, hne, hn, htot, hgcd, hcop_e, hed, hω, hcard, henc, hdec⟩

/-- Non-degenerate joint non-vacuity witness for the full two-stage cryptosystem, Theorem 1,
Theorem 2 (`rd5`), Theorem 3 (`rd6`), and Remark 1 over the non-domain halidon ring
`ZMod (7 * 13)` (`n = 91`) and the non-abelian dihedral group `D_3` (`m = 3`, order `6`):
`ω = 9` is a halidon primitive `3`-rd root of unity in `ZMod 91`, `u = 2 + a + b ∈ (ZMod 91) D_3`
has nonzero rotation and reflection parts with all block determinants invertible, and the full
two-stage RSA + dihedral encryption/decryption round-trip recovers `ω` and `u`. -/
theorem nonabelian_cryptosystem_witness :
    ∃ (ω : ZMod (7 * 13)) (u : MonoidAlgebra (ZMod (7 * 13)) (DihedralGroup 3)),
      IsHalidonPrimitiveRoot ω 3 ∧
      (∀ k : Fin 3, IsUnit (blockDet ω u k)) ∧
      u ≠ 1 ∧
      rsaDecrypt (7 * 13) 29 (rsaEncrypt (7 * 13) 5 ω) = ω ∧
      halidonDihedralInv (rsaDecrypt (7 * 13) 29 (rsaEncrypt (7 * 13) 5 ω))
        (halidonDihedralInv ω u) = u := by
  have hp1 : Nat.Prime 7 := by norm_num
  have hp2 : Nat.Prime 13 := by norm_num
  have hne : (7 : ℕ) ≠ 13 := by norm_num
  have hdvd : 3 ∣ Nat.gcd (7 - 1) (13 - 1) := by norm_num
  have hed : 5 * 29 ≡ 1 [MOD (7 - 1) * (13 - 1)] := by decide
  have hcast1 : ZMod.castHom (dvd_mul_right 7 13) (ZMod 7) (9 : ZMod (7 * 13)) =
      (2 : ZMod 7) := by decide
  have h2_3 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h2_1 : (2 : ZMod 7) ≠ 1 := by decide
  have hcast2 : ZMod.castHom (dvd_mul_left 13 7) (ZMod 13) (9 : ZMod (7 * 13)) =
      (9 : ZMod 13) := by decide
  have h9_3 : (9 : ZMod 13) ^ 3 = 1 := by decide
  have h9_1 : (9 : ZMod 13) ≠ 1 := by decide
  have hu8 : IsUnit (8 : ZMod (7 * 13)) := ⟨⟨8, 57, by decide, by decide⟩, rfl⟩
  have hu2 : IsUnit (2 : ZMod (7 * 13)) := ⟨⟨2, 46, by decide, by decide⟩, rfl⟩
  have h10 : (1 : ZMod (7 * 13)) ≠ 0 := by decide
  have hm_unit : IsUnit ((3 : ℕ) : ZMod (7 * 13)) :=
    ((isHalidonRing_zmod_mul_iff hp1 hp2 hne).mpr ⟨by norm_num, hdvd⟩).isUnit_index
  have : Fact (Nat.Prime 7) := ⟨hp1⟩
  have : Fact (Nat.Prime 13) := ⟨hp2⟩
  have hω : IsHalidonPrimitiveRoot (9 : ZMod (7 * 13)) 3 := by
    rw [isHalidonPrimitiveRoot_zmod_mul_iff hp1 hp2 hne (by norm_num) hm_unit]
    exact ⟨by rw [hcast1]; exact isPrimitiveRoot_3_of_checks h2_3 h2_1,
      by rw [hcast2]; exact isPrimitiveRoot_3_of_checks h9_3 h9_1⟩
  let α : Fin 3 → ZMod (7 * 13) := ![2, 1, 0]
  let β : Fin 3 → ZMod (7 * 13) := ![1, 0, 0]
  let u : MonoidAlgebra (ZMod (7 * 13)) (DihedralGroup 3) := ofDihedralCoeffs α β
  have hdet0 : (∑ r : Fin 3, α (-r) * ((9 : ZMod (7 * 13)) ^ (0 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, α r * ((9 : ZMod (7 * 13)) ^ (0 : ℕ)) ^ (r : ℕ)) -
      (∑ r : Fin 3, β r * ((9 : ZMod (7 * 13)) ^ (0 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, β (-r) * ((9 : ZMod (7 * 13)) ^ (0 : ℕ)) ^ (r : ℕ)) =
      (8 : ZMod (7 * 13)) := by
    simp only [α, β, Fin.sum_univ_three]
    decide
  have hdet1 : (∑ r : Fin 3, α (-r) * ((9 : ZMod (7 * 13)) ^ (1 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, α r * ((9 : ZMod (7 * 13)) ^ (1 : ℕ)) ^ (r : ℕ)) -
      (∑ r : Fin 3, β r * ((9 : ZMod (7 * 13)) ^ (1 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, β (-r) * ((9 : ZMod (7 * 13)) ^ (1 : ℕ)) ^ (r : ℕ)) =
      (2 : ZMod (7 * 13)) := by
    simp only [α, β, Fin.sum_univ_three]
    decide
  have hdet2 : (∑ r : Fin 3, α (-r) * ((9 : ZMod (7 * 13)) ^ (2 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, α r * ((9 : ZMod (7 * 13)) ^ (2 : ℕ)) ^ (r : ℕ)) -
      (∑ r : Fin 3, β r * ((9 : ZMod (7 * 13)) ^ (2 : ℕ)) ^ (r : ℕ)) *
      (∑ r : Fin 3, β (-r) * ((9 : ZMod (7 * 13)) ^ (2 : ℕ)) ^ (r : ℕ)) =
      (2 : ZMod (7 * 13)) := by
    simp only [α, β, Fin.sum_univ_three]
    decide
  have hdet : ∀ k : Fin 3, IsUnit (blockDet (9 : ZMod (7 * 13)) u k) := by
    intro k
    have hval : blockDet (9 : ZMod (7 * 13)) u k =
        (∑ r : Fin 3, α (-r) * ((9 : ZMod (7 * 13)) ^ (k : ℕ)) ^ (r : ℕ)) *
        (∑ r : Fin 3, α r * ((9 : ZMod (7 * 13)) ^ (k : ℕ)) ^ (r : ℕ)) -
        (∑ r : Fin 3, β r * ((9 : ZMod (7 * 13)) ^ (k : ℕ)) ^ (r : ℕ)) *
        (∑ r : Fin 3, β (-r) * ((9 : ZMod (7 * 13)) ^ (k : ℕ)) ^ (r : ℕ)) := by
      simp [blockDet_eq, lambdaCoeff_eq, etaCoeff_eq, gammaCoeff_eq, deltaCoeff_eq, u]
    rw [hval]
    fin_cases k
    · exact hdet0 ▸ hu8
    · exact hdet1 ▸ hu2
    · exact hdet2 ▸ hu2
  have hu_ne : u ≠ 1 := by
    intro h
    have hc := congrArg (fun v ↦ refCoeff v (0 : Fin 3)) h
    simp only [u, refCoeff_ofDihedralCoeffs, refCoeff_one, β, Matrix.cons_val_zero] at hc
    exact h10 hc
  have hrt := twoStageCryptosystem_roundtrip hp1 hp2 hne hdvd hed hω u hdet
  exact ⟨9, u, hω, hdet, hu_ne, hrt.1, hrt.2⟩

private def example1PlainRot : List ℕ := [
  23, 10, 22, 14, 37, 36, 33, 34, 10, 12,
  13, 33, 36, 10, 16, 14, 37, 36, 6, 7,
  36, 11, 21, 24, 4, 13, 36, 16, 27, 24,
  30, 25, 37, 36, 16, 40, 36, 14, 34, 14,
  36, 28, 18, 16, 17, 29, 37, 36, 11, 21
]

private def example1PlainRef : List ℕ := [
  18, 23, 13, 36, 10, 13, 13, 27, 14, 28,
  28, 37, 36, 33, 21, 4, 41, 42, 36, 27,
  24, 22, 10, 36, 12, 10, 23, 12, 14, 27,
  36, 25, 10, 29, 18, 14, 23, 29, 38, 36,
  36, 36, 36, 36, 36, 36, 36, 36, 36, 36
]

private def example1CipherRot : List ℕ := [
  30250, 3997, 9918, 100174, 4967, 60850, 69603, 65833, 69970, 86837,
  56329, 84304, 87528, 105689, 50220, 37821, 95006, 88206, 50634, 56876,
  96029, 12250, 5412, 92277, 81732, 97464, 88405, 83966, 90468, 47910,
  96334, 58983, 53641, 28780, 81547, 86900, 39702, 55100, 86014, 58257,
  86271, 84815, 94860, 52442, 70408, 52434, 66586, 4211, 51571, 56249
]

private def example1CipherRef : List ℕ := [
  26550, 22598, 45775, 88780, 53508, 4039, 20356, 54096, 97408, 31956,
  74800, 74474, 100196, 69161, 70858, 80036, 95190, 7660, 58416, 42076,
  10798, 10907, 24694, 2436, 50661, 80202, 19348, 97383, 31692, 67941,
  8843, 97849, 63925, 67146, 28787, 31773, 83630, 100041, 13855, 5141,
  99471, 55282, 2137, 56462, 24205, 99031, 94986, 44166, 101479, 35249
]

/-- The 100-component plaintext element `u ∈ (ZMod (151 * 701)) D_50` of Example 1
(`arXiv:2410.20912`, lines 376–391). -/
noncomputable def example1Plaintext : MonoidAlgebra (ZMod (151 * 701)) (DihedralGroup 50) :=
  ofDihedralCoeffs
    (fun i : Fin 50 ↦ (example1PlainRot.getD i.val 0 : ZMod (151 * 701)))
    (fun i : Fin 50 ↦ (example1PlainRef.getD i.val 0 : ZMod (151 * 701)))

/-- The 100-component ciphertext element `y ∈ (ZMod (151 * 701)) D_50` of Example 1
(`arXiv:2410.20912`, lines 397–410 and 434–452). -/
noncomputable def example1Ciphertext : MonoidAlgebra (ZMod (151 * 701)) (DihedralGroup 50) :=
  ofDihedralCoeffs
    (fun i : Fin 50 ↦ (example1CipherRot.getD i.val 0 : ZMod (151 * 701)))
    (fun i : Fin 50 ↦ (example1CipherRef.getD i.val 0 : ZMod (151 * 701)))

private lemma foldl_range_add_mod_cast (n m : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (((List.range m).foldl (fun acc x ↦ (acc + f x) % n) init : ℕ) : ZMod n) =
      (init : ZMod n) + ((List.range m).map fun x ↦ (f x : ZMod n)).sum := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (fun a x ↦ (a + f x) % n) acc : ℕ) : ZMod n) =
        (acc : ZMod n) + (l.map fun x ↦ (f x : ZMod n)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, ZMod.natCast_mod, Nat.cast_add, add_assoc]
  exact hgen (List.range m) init

private lemma sum_fin_cast_eq_range_foldl (n m : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin m, (f i.val : ZMod n)) =
      (((List.range m).foldl (fun acc i ↦ (acc + f i) % n) 0 : ℕ) : ZMod n) := by
  rw [foldl_range_add_mod_cast, Nat.cast_zero, zero_add,
    Fin.sum_univ_eq_sum_range (fun x ↦ (f x : ZMod n)) m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private lemma fin50_sub_val (k i : Fin 50) :
    (k - i).val = (k.val + (50 - i.val)) % 50 := by
  have h : (((k - i : Fin 50).val : ℕ) : ZMod 50) =
      (((k.val + (50 - i.val)) % 50 : ℕ) : ZMod 50) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt i.isLt),
      ZMod.natCast_self, zero_sub, sub_eq_add_neg, finVal_add_zmod, finVal_neg_zmod]
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (k - i).isLt, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))] at hv
  exact hv

private def example1MulRotCheck (k : ℕ) : ℕ :=
  (List.range 50).foldl
    (fun acc i ↦
      (acc + (example1PlainRot.getD i 0 * example1CipherRot.getD ((k + (50 - i)) % 50) 0 +
        example1PlainRef.getD i 0 * example1CipherRef.getD ((i + (50 - k)) % 50) 0)) % 105851)
    0

private def example1MulRefCheck (k : ℕ) : ℕ :=
  (List.range 50).foldl
    (fun acc i ↦
      (acc + (example1PlainRot.getD i 0 * example1CipherRef.getD ((k + (50 - i)) % 50) 0 +
        example1PlainRef.getD i 0 * example1CipherRot.getD ((i + (50 - k)) % 50) 0)) % 105851)
    0

private def example1CheckAt (k : ℕ) : Bool :=
  example1MulRotCheck k == (if k = 0 then 1 else 0) && example1MulRefCheck k == 0

private def example1CheckRange (start len : ℕ) : Bool :=
  (List.range' start len).all example1CheckAt

private lemma example1Check_0_10 : example1CheckRange 0 10 = true := by decide
private lemma example1Check_10_10 : example1CheckRange 10 10 = true := by decide
private lemma example1Check_20_10 : example1CheckRange 20 10 = true := by decide
private lemma example1Check_30_10 : example1CheckRange 30 10 = true := by decide
private lemma example1Check_40_10 : example1CheckRange 40 10 = true := by decide

private lemma example1Check_all (k : Fin 50) : example1CheckAt k.val = true := by
  have hmem : ∀ s, s ≤ k.val → k.val < s + 10 → k.val ∈ List.range' s 10 := by
    intro s hs1 hs2
    rw [List.mem_range']
    exact ⟨k.val - s, by omega, by omega⟩
  have hlt := k.isLt
  by_cases h1 : k.val < 10
  · exact List.all_eq_true.mp example1Check_0_10 k.val (hmem 0 (by omega) h1)
  · by_cases h2 : k.val < 20
    · exact List.all_eq_true.mp example1Check_10_10 k.val (hmem 10 (by omega) h2)
    · by_cases h3 : k.val < 30
      · exact List.all_eq_true.mp example1Check_20_10 k.val (hmem 20 (by omega) h3)
      · by_cases h4 : k.val < 40
        · exact List.all_eq_true.mp example1Check_30_10 k.val (hmem 30 (by omega) h4)
        · exact List.all_eq_true.mp example1Check_40_10 k.val (hmem 40 (by omega) (by omega))

/-- Complete verification of **Example 1, Stage 2** (`arXiv:2410.20912`, lines 371–461):
for the exact 100-component plaintext `example1Plaintext` and ciphertext `example1Ciphertext` in
`(ZMod (151 * 701)) D_50` and `ω = 37199`:
1. `example1Plaintext * example1Ciphertext = 1` and `example1Ciphertext * example1Plaintext = 1`;
2. every `2 × 2` block determinant `blockDet 37199 example1Plaintext k` is invertible (Remark 1);
3. Stage 2 encryption reproduces the exact 100-component ciphertext of lines 397–452:
   `halidonDihedralInv 37199 example1Plaintext = example1Ciphertext`;
4. Stage 2 decryption with the Stage 1 recovered root recovers the original plaintext:
   `halidonDihedralInv (rsaDecrypt (151 * 701) 48473 104726) example1Ciphertext =`
   `example1Plaintext`. -/
theorem example1_stage2 :
    example1Plaintext * example1Ciphertext = 1 ∧
    example1Ciphertext * example1Plaintext = 1 ∧
    (∀ k : Fin 50, IsUnit (blockDet (37199 : ZMod (151 * 701)) example1Plaintext k)) ∧
    halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext = example1Ciphertext ∧
    halidonDihedralInv (rsaDecrypt (151 * 701) 48473 104726) example1Ciphertext =
      example1Plaintext := by
  have hprod : example1Plaintext * example1Ciphertext = 1 := by
    refine dihedral_ext (fun k ↦ ?_) (fun k ↦ ?_)
    · have hk := example1Check_all k
      simp only [example1CheckAt, Bool.and_eq_true, beq_iff_eq] at hk
      rw [rotCoeff_mul, rotCoeff_one]
      have hsum :
          ∑ i : Fin 50,
            rotCoeff example1Plaintext i * rotCoeff example1Ciphertext (k - i) +
          ∑ i : Fin 50,
            refCoeff example1Plaintext i * refCoeff example1Ciphertext (i - k) =
          ∑ i : Fin 50,
            (((example1PlainRot.getD i.val 0 *
                example1CipherRot.getD ((k.val + (50 - i.val)) % 50) 0 +
              example1PlainRef.getD i.val 0 *
                example1CipherRef.getD ((i.val + (50 - k.val)) % 50) 0 : ℕ) :
                  ZMod (151 * 701))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [example1Plaintext, example1Ciphertext, rotCoeff_ofDihedralCoeffs,
          refCoeff_ofDihedralCoeffs, fin50_sub_val, Nat.cast_add, Nat.cast_mul]
      rw [hsum, sum_fin_cast_eq_range_foldl (151 * 701) 50 (fun i ↦
        example1PlainRot.getD i 0 * example1CipherRot.getD ((k.val + (50 - i)) % 50) 0 +
          example1PlainRef.getD i 0 * example1CipherRef.getD ((i + (50 - k.val)) % 50) 0)]
      change ((example1MulRotCheck k.val : ℕ) : ZMod (151 * 701)) = if k = 0 then 1 else 0
      rw [hk.1]
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hval0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        simp [hk0, hval0]
    · have hk := example1Check_all k
      simp only [example1CheckAt, Bool.and_eq_true, beq_iff_eq] at hk
      rw [refCoeff_mul, refCoeff_one]
      have hsum :
          ∑ i : Fin 50,
            rotCoeff example1Plaintext i * refCoeff example1Ciphertext (k - i) +
          ∑ i : Fin 50,
            refCoeff example1Plaintext i * rotCoeff example1Ciphertext (i - k) =
          ∑ i : Fin 50,
            (((example1PlainRot.getD i.val 0 *
                example1CipherRef.getD ((k.val + (50 - i.val)) % 50) 0 +
              example1PlainRef.getD i.val 0 *
                example1CipherRot.getD ((i.val + (50 - k.val)) % 50) 0 : ℕ) :
                  ZMod (151 * 701))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [example1Plaintext, example1Ciphertext, rotCoeff_ofDihedralCoeffs,
          refCoeff_ofDihedralCoeffs, fin50_sub_val, Nat.cast_add, Nat.cast_mul]
      rw [hsum, sum_fin_cast_eq_range_foldl (151 * 701) 50 (fun i ↦
        example1PlainRot.getD i 0 * example1CipherRef.getD ((k.val + (50 - i)) % 50) 0 +
          example1PlainRef.getD i 0 * example1CipherRot.getD ((i + (50 - k.val)) % 50) 0)]
      change ((example1MulRefCheck k.val : ℕ) : ZMod (151 * 701)) = 0
      rw [hk.2, Nat.cast_zero]
  have hs1 := example1_stage1
  have hω : IsHalidonPrimitiveRoot (37199 : ZMod (151 * 701)) 50 := hs1.2.2.2.2.2.2.2.2.1
  have hdec_ω : rsaDecrypt (151 * 701) 48473 104726 = 37199 := hs1.2.2.2.2.2.2.2.2.2.2.2
  have hm_unit : IsUnit ((50 : ℕ) : ZMod (151 * 701)) :=
    ((isHalidonRing_zmod_mul_iff hs1.1 hs1.2.1 hs1.2.2.1).mpr
      ⟨by norm_num, by rw [hs1.2.2.2.2.2.1]⟩).isUnit_index
  have hdet : ∀ k : Fin 50, IsUnit (blockDet (37199 : ZMod (151 * 701)) example1Plaintext k) := by
    intro k
    have hmul : blockDet (37199 : ZMod (151 * 701)) example1Plaintext k *
        blockDet (37199 : ZMod (151 * 701)) example1Ciphertext k = 1 := by
      rw [← blockDet_mul hω, hprod, blockDet_one hω]
    exact ⟨⟨blockDet (37199 : ZMod (151 * 701)) example1Plaintext k,
      blockDet (37199 : ZMod (151 * 701)) example1Ciphertext k, hmul,
      (mul_comm _ _).trans hmul⟩, rfl⟩
  have henc_eq : halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext =
      example1Ciphertext := by
    have hleft := halidonDihedralInv_mul hω hm_unit example1Plaintext hdet
    calc
      halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext
          = halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext * 1 :=
        (mul_one _).symm
      _ = halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext *
            (example1Plaintext * example1Ciphertext) := by rw [hprod]
      _ = (halidonDihedralInv (37199 : ZMod (151 * 701)) example1Plaintext *
            example1Plaintext) * example1Ciphertext := (mul_assoc _ _ _).symm
      _ = example1Ciphertext := by rw [hleft, one_mul]
  have hprod_rev : example1Ciphertext * example1Plaintext = 1 := by
    rw [← henc_eq]
    exact halidonDihedralInv_mul hω hm_unit example1Plaintext hdet
  have hdec_eq : halidonDihedralInv (rsaDecrypt (151 * 701) 48473 104726) example1Ciphertext =
      example1Plaintext := by
    rw [hdec_ω, ← henc_eq]
    exact halidonDihedralInv_involutive hω hm_unit example1Plaintext hdet
  exact ⟨hprod, hprod_rev, hdet, henc_eq, hdec_eq⟩

end ConcreteVerifications

end Papers.arxiv_2410_20912
