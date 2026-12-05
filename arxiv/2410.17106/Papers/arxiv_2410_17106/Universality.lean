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

public import Papers.arxiv_2410_17106.ModularElGamal

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Universality of Feature Homomorphism Algorithms

This module formalizes Section 6 (Equations (34)–(46), Sections 6.1–6.4) of Huang Neng,
*Feature Homomorphism -- A Cryptographic Scheme For Data Verification Under Ciphertext-Only
Conditions* (`arXiv:2410.17106`).

## Main definitions

* `Papers.arxiv_2410_17106.CommonFactorExponents`, `CommonFactorHFVKey`,
  `commonFactorExponents`, and `commonFactorHFVKey`: common-factor subtraction exponents and HFV
  verification keys (Section 6.1.1, Equation (35)).
* `Papers.arxiv_2410_17106.commonFactorCipherCR` and `commonFactorCipherCRLiteral`: repaired
  (`+k_{fi}`) and literal (`-k_{fi}`) ciphertext cross-ratio formulas for Equation (36).
* `Papers.arxiv_2410_17106.eq37PlainCR`, `eq38CipherCR`, and `verifierRandomCipherCR`: random
  factor extensions of Sections 6.1.2 and 6.2 (Equations (37)–(38), (41)–(42)).
* `Papers.arxiv_2410_17106.listElGamalC2Prod` and `equalizeSumsScheme`: equalize-sums ElGamal
  Feature Homomorphic Algorithm Group (Section 6.3, Equations (43)–(46)).
* `Papers.arxiv_2410_17106.ArithmeticHomomorphicScheme`: abstract arithmetic / fully homomorphic
  encryption over a field `K` (Section 6.4, p. 860).

## Main results

* `Papers.arxiv_2410_17106.commonFactorCipherCR_eq_plainCrossRatio`: Feature Homomorphism of
  common-factor subtraction (repaired Equation (36)).
* `Papers.arxiv_2410_17106.eq36_literal_sign_counterexample` and
  `eq41_eq42_mismatch_counterexample`: compiling witnesses for the `-k_{fi}` sign discrepancy in
  Equations (36), (38), (42) and the `r_v` vs `r_v⁻¹` mismatch between Equations (41) and (42).
* `Papers.arxiv_2410_17106.eq38CipherCR_eq_eq37PlainCR` and
  `verifierRandomCipherCR_eq_eq41`: Feature Homomorphism for Sections 6.1.2 and 6.2.
* `Papers.arxiv_2410_17106.equalizeSums_crossRatio_eq`,
  `equalizeSums_finset_crossRatio_eq`, `equalizeSumsScheme_isReversible`, and
  `equalizeSumsScheme_isFeatureHomomorphic`: Feature Homomorphism for arbitrary group sizes with
  equal exponent sums (Section 6.3, Equations (43)–(46)).
* `Papers.arxiv_2410_17106.elGamal_simultaneous_mul_and_feature_homomorphic`,
  `equalizeSums_simultaneous_mul_and_feature_homomorphic`, and
  `ArithmeticHomomorphicScheme.dec_evalCrossRatio`: simultaneous multiplicative/computational
  homomorphism and Feature Homomorphism (Section 6.4).
* `Papers.arxiv_2410_17106.sec6_1_2_verification`, `sec6_3_2_verification`, and
  `sec6_4_verification`: exact verification of all Section 6 numerical examples.
-/

public section

namespace Papers.arxiv_2410_17106

/-! ### Section 6.1: Common Factor Subtraction (Equations (34)–(38)) -/

section CommonFactor

/-- The four subtraction exponents `(k_f1, k_f2, k_f3, k_f4)` of **Equation (35)**
(Section 6.1.1, pp. 639–642; note line 641 prints `k_{f2}` for the third component `k_{f3}`). -/
@[ext]
structure CommonFactorExponents where
  /-- `k_f1 = k_f - r_1 - r_2`. -/
  kf₁ : ℤ
  /-- `k_f2 = k_f - r_3 - r_4`. -/
  kf₂ : ℤ
  /-- `k_f3 = k_f - r_1 - r_4`. -/
  kf₃ : ℤ
  /-- `k_f4 = k_f - r_1 - r_3`. -/
  kf₄ : ℤ

/-- Compute the Equation (35) exponents from common factor `kf` and encryption exponents
`(r₁, r₂, r₃, r₄)`. -/
def commonFactorExponents (kf r₁ r₂ r₃ r₄ : ℤ) : CommonFactorExponents :=
  ⟨kf - r₁ - r₂, kf - r₃ - r₄, kf - r₁ - r₄, kf - r₁ - r₃⟩

/-- The four-element HFV verification key `(K₁, K₂, K₃, K₄) = (y^kf₁, y^kf₂, y^kf₃, y^kf₄)`
transmitted to the verifier alongside an ElGamal ciphertext block (Section 6.1.1, p. 646). -/
@[ext]
structure CommonFactorHFVKey (K : Type*) where
  /-- `K₁ = y ^ kf₁`. -/
  K₁ : K
  /-- `K₂ = y ^ kf₂`. -/
  K₂ : K
  /-- `K₃ = y ^ kf₃`. -/
  K₃ : K
  /-- `K₄ = y ^ kf₄`. -/
  K₄ : K

/-- Componentwise multiplication of two HFV keys (used in Section 6.4, p. 850). -/
def CommonFactorHFVKey.mul {K : Type*} [Mul K] (a b : CommonFactorHFVKey K) :
    CommonFactorHFVKey K :=
  ⟨a.K₁ * b.K₁, a.K₂ * b.K₂, a.K₃ * b.K₃, a.K₄ * b.K₄⟩

/-- Construct the Equation (35) HFV key `(y^kf₁, y^kf₂, y^kf₃, y^kf₄)` in any field `K`. -/
def commonFactorHFVKey {K : Type*} [Field K] (y : K) (kf r₁ r₂ r₃ r₄ : ℤ) :
    CommonFactorHFVKey K :=
  let e := commonFactorExponents kf r₁ r₂ r₃ r₄
  ⟨y ^ e.kf₁, y ^ e.kf₂, y ^ e.kf₃, y ^ e.kf₄⟩

/-- **Repaired Equation (36) Ciphertext Cross-Ratio**: multiplies ciphertext products by the
transmitted HFV key `(K₁, K₂, K₃, K₄)` with positive exponents `+k_{fi}` (matching Equation (35)
and the Section 6.1.2 and 6.4 numerical computations). -/
def commonFactorCipherCR {K : Type*} [Field K] (key : CommonFactorHFVKey K)
    (x₁' x₂' x₃' x₄' : K) : K :=
  (x₁' * x₂' * key.K₁ - x₁' * x₄' * key.K₃ -
      x₂' * x₃' * (key.K₁ * key.K₂ * key.K₃⁻¹) + x₃' * x₄' * key.K₂) /
    (x₁' * x₂' * key.K₁ - x₁' * x₃' * key.K₄ -
      x₂' * x₄' * (key.K₁ * key.K₂ * key.K₄⁻¹) + x₃' * x₄' * key.K₂)

/-- **Literal Equation (36) Ciphertext Cross-Ratio** as printed on line 649 of `paper.md`
(inverting every `Kᵢ`, corresponding to negative exponents `-k_{fi}`). -/
def commonFactorCipherCRLiteral {K : Type*} [Field K] (key : CommonFactorHFVKey K)
    (x₁' x₂' x₃' x₄' : K) : K :=
  commonFactorCipherCR ⟨key.K₁⁻¹, key.K₂⁻¹, key.K₃⁻¹, key.K₄⁻¹⟩ x₁' x₂' x₃' x₄'

private lemma zpow_common_factor_terms {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (kf r₁ r₂ r₃ r₄ : ℤ) :
    let key := commonFactorHFVKey y kf r₁ r₂ r₃ r₄
    y ^ r₁ * y ^ r₂ * key.K₁ = y ^ kf ∧
    y ^ r₁ * y ^ r₄ * key.K₃ = y ^ kf ∧
    y ^ r₂ * y ^ r₃ * (key.K₁ * key.K₂ * key.K₃⁻¹) = y ^ kf ∧
    y ^ r₃ * y ^ r₄ * key.K₂ = y ^ kf ∧
    y ^ r₁ * y ^ r₃ * key.K₄ = y ^ kf ∧
    y ^ r₂ * y ^ r₄ * (key.K₁ * key.K₂ * key.K₄⁻¹) = y ^ kf := by
  intro key
  have h1 : y ^ r₁ * y ^ r₂ * key.K₁ = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  have h2 : y ^ r₁ * y ^ r₄ * key.K₃ = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  have h3 : y ^ r₂ * y ^ r₃ * (key.K₁ * key.K₂ * key.K₃⁻¹) = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_neg, ← zpow_add₀ hy, ← zpow_add₀ hy, ← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  have h4 : y ^ r₃ * y ^ r₄ * key.K₂ = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  have h5 : y ^ r₁ * y ^ r₃ * key.K₄ = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  have h6 : y ^ r₂ * y ^ r₄ * (key.K₁ * key.K₂ * key.K₄⁻¹) = y ^ kf := by
    simp only [key, commonFactorHFVKey, commonFactorExponents]
    rw [← zpow_neg, ← zpow_add₀ hy, ← zpow_add₀ hy, ← zpow_add₀ hy, ← zpow_add₀ hy]
    congr 1; omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Repaired Equation (36) Feature Homomorphism Theorem** (Section 6.1.1):
over any field `K` with `y ≠ 0`, encrypting four plaintexts `(x₁, x₂, x₃, x₄)` via ElGamal
masking `xᵢ' = xᵢ * y ^ rᵢ` and evaluating `commonFactorCipherCR` with
`commonFactorHFVKey y kf r₁ r₂ r₃ r₄` recovers `plainCrossRatio x₁ x₂ x₃ x₄`. -/
theorem commonFactorCipherCR_eq_plainCrossRatio {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (kf r₁ r₂ r₃ r₄ : ℤ) (x₁ x₂ x₃ x₄ : K) :
    commonFactorCipherCR (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
      (x₁ * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zpow_common_factor_terms hy kf r₁ r₂ r₃ r₄
  set key := commonFactorHFVKey y kf r₁ r₂ r₃ r₄
  rw [commonFactorCipherCR, plainCrossRatio_eq_expanded]
  have hnum :
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * key.K₁ -
        (x₁ * y ^ r₁) * (x₄ * y ^ r₄) * key.K₃ -
        (x₂ * y ^ r₂) * (x₃ * y ^ r₃) * (key.K₁ * key.K₂ * key.K₃⁻¹) +
        (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂ =
      y ^ kf * (x₁ * x₂ - x₁ * x₄ - x₂ * x₃ + x₃ * x₄) := by
    calc
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * key.K₁ -
          (x₁ * y ^ r₁) * (x₄ * y ^ r₄) * key.K₃ -
          (x₂ * y ^ r₂) * (x₃ * y ^ r₃) * (key.K₁ * key.K₂ * key.K₃⁻¹) +
          (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂
        = (y ^ r₁ * y ^ r₂ * key.K₁) * (x₁ * x₂) -
            (y ^ r₁ * y ^ r₄ * key.K₃) * (x₁ * x₄) -
            (y ^ r₂ * y ^ r₃ * (key.K₁ * key.K₂ * key.K₃⁻¹)) * (x₂ * x₃) +
            (y ^ r₃ * y ^ r₄ * key.K₂) * (x₃ * x₄) := by ring
      _ = y ^ kf * (x₁ * x₂) - y ^ kf * (x₁ * x₄) -
            y ^ kf * (x₂ * x₃) + y ^ kf * (x₃ * x₄) := by rw [h1, h2, h3, h4]
      _ = y ^ kf * (x₁ * x₂ - x₁ * x₄ - x₂ * x₃ + x₃ * x₄) := by ring
  have hden :
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * key.K₁ -
        (x₁ * y ^ r₁) * (x₃ * y ^ r₃) * key.K₄ -
        (x₂ * y ^ r₂) * (x₄ * y ^ r₄) * (key.K₁ * key.K₂ * key.K₄⁻¹) +
        (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂ =
      y ^ kf * (x₁ * x₂ - x₁ * x₃ - x₂ * x₄ + x₃ * x₄) := by
    calc
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * key.K₁ -
          (x₁ * y ^ r₁) * (x₃ * y ^ r₃) * key.K₄ -
          (x₂ * y ^ r₂) * (x₄ * y ^ r₄) * (key.K₁ * key.K₂ * key.K₄⁻¹) +
          (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂
        = (y ^ r₁ * y ^ r₂ * key.K₁) * (x₁ * x₂) -
            (y ^ r₁ * y ^ r₃ * key.K₄) * (x₁ * x₃) -
            (y ^ r₂ * y ^ r₄ * (key.K₁ * key.K₂ * key.K₄⁻¹)) * (x₂ * x₄) +
            (y ^ r₃ * y ^ r₄ * key.K₂) * (x₃ * x₄) := by ring
      _ = y ^ kf * (x₁ * x₂) - y ^ kf * (x₁ * x₃) -
            y ^ kf * (x₂ * x₄) + y ^ kf * (x₃ * x₄) := by rw [h1, h5, h6, h4]
      _ = y ^ kf * (x₁ * x₂ - x₁ * x₃ - x₂ * x₄ + x₃ * x₄) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (zpow_ne_zero kf hy)]

/-- Specialization of `commonFactorCipherCR_eq_plainCrossRatio` to natural-number ElGamal
exponents `r₁, r₂, r₃, r₄ : ℕ`. -/
theorem commonFactorCipherCR_eq_plainCrossRatio_nat {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (kf : ℤ) (r₁ r₂ r₃ r₄ : ℕ) (x₁ x₂ x₃ x₄ : K) :
    commonFactorCipherCR (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
      (x₁ * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  simpa only [zpow_natCast] using
    commonFactorCipherCR_eq_plainCrossRatio hy kf (r₁ : ℤ) (r₂ : ℤ) (r₃ : ℤ) (r₄ : ℤ) x₁ x₂ x₃ x₄

/-- **Section 6.1.2 Equation (37)**: plaintext cross-ratio modified by random factor `r_v⁻¹`
on the `x₁ x₂` and `x₂ x₃` terms (p. 684). -/
def eq37PlainCR {K : Type*} [Field K] (rv x₁ x₂ x₃ x₄ : K) : K :=
  (rv⁻¹ * x₁ * x₂ - x₁ * x₄ - rv⁻¹ * x₂ * x₃ + x₃ * x₄) /
    (rv⁻¹ * x₁ * x₂ - x₁ * x₃ - rv⁻¹ * x₂ * x₄ + x₃ * x₄)

/-- **Section 6.1.2 Repaired Equation (38)**: ciphertext cross-ratio with `r_v⁻¹` on `K₁` and
positive exponents `+k_{fi}` (equivalently `commonFactorCipherCR` with key
`⟨rv⁻¹ * key.K₁, key.K₂, key.K₃, key.K₄⟩`). -/
def eq38CipherCR {K : Type*} [Field K] (rv : K) (key : CommonFactorHFVKey K)
    (x₁' x₂' x₃' x₄' : K) : K :=
  commonFactorCipherCR ⟨rv⁻¹ * key.K₁, key.K₂, key.K₃, key.K₄⟩ x₁' x₂' x₃' x₄'

/-- **Equations (37)–(38) Feature Homomorphism**: with repaired `+k_{fi}` exponents, Equation (38)
identically matches Equation (37) for every `y ≠ 0`. -/
theorem eq38CipherCR_eq_eq37PlainCR {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (rv : K) (kf r₁ r₂ r₃ r₄ : ℤ) (x₁ x₂ x₃ x₄ : K) :
    eq38CipherCR rv (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
      (x₁ * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) =
      eq37PlainCR rv x₁ x₂ x₃ x₄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := zpow_common_factor_terms hy kf r₁ r₂ r₃ r₄
  set key := commonFactorHFVKey y kf r₁ r₂ r₃ r₄
  rw [eq38CipherCR, commonFactorCipherCR, eq37PlainCR]
  have hnum :
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * (rv⁻¹ * key.K₁) -
        (x₁ * y ^ r₁) * (x₄ * y ^ r₄) * key.K₃ -
        (x₂ * y ^ r₂) * (x₃ * y ^ r₃) * (rv⁻¹ * key.K₁ * key.K₂ * key.K₃⁻¹) +
        (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂ =
      y ^ kf * (rv⁻¹ * x₁ * x₂ - x₁ * x₄ - rv⁻¹ * x₂ * x₃ + x₃ * x₄) := by
    calc
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * (rv⁻¹ * key.K₁) -
          (x₁ * y ^ r₁) * (x₄ * y ^ r₄) * key.K₃ -
          (x₂ * y ^ r₂) * (x₃ * y ^ r₃) * (rv⁻¹ * key.K₁ * key.K₂ * key.K₃⁻¹) +
          (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂
        = (y ^ r₁ * y ^ r₂ * key.K₁) * (rv⁻¹ * x₁ * x₂) -
            (y ^ r₁ * y ^ r₄ * key.K₃) * (x₁ * x₄) -
            (y ^ r₂ * y ^ r₃ * (key.K₁ * key.K₂ * key.K₃⁻¹)) * (rv⁻¹ * x₂ * x₃) +
            (y ^ r₃ * y ^ r₄ * key.K₂) * (x₃ * x₄) := by ring
      _ = y ^ kf * (rv⁻¹ * x₁ * x₂) - y ^ kf * (x₁ * x₄) -
            y ^ kf * (rv⁻¹ * x₂ * x₃) + y ^ kf * (x₃ * x₄) := by rw [h1, h2, h3, h4]
      _ = y ^ kf * (rv⁻¹ * x₁ * x₂ - x₁ * x₄ - rv⁻¹ * x₂ * x₃ + x₃ * x₄) := by ring
  have hden :
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * (rv⁻¹ * key.K₁) -
        (x₁ * y ^ r₁) * (x₃ * y ^ r₃) * key.K₄ -
        (x₂ * y ^ r₂) * (x₄ * y ^ r₄) * (rv⁻¹ * key.K₁ * key.K₂ * key.K₄⁻¹) +
        (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂ =
      y ^ kf * (rv⁻¹ * x₁ * x₂ - x₁ * x₃ - rv⁻¹ * x₂ * x₄ + x₃ * x₄) := by
    calc
      (x₁ * y ^ r₁) * (x₂ * y ^ r₂) * (rv⁻¹ * key.K₁) -
          (x₁ * y ^ r₁) * (x₃ * y ^ r₃) * key.K₄ -
          (x₂ * y ^ r₂) * (x₄ * y ^ r₄) * (rv⁻¹ * key.K₁ * key.K₂ * key.K₄⁻¹) +
          (x₃ * y ^ r₃) * (x₄ * y ^ r₄) * key.K₂
        = (y ^ r₁ * y ^ r₂ * key.K₁) * (rv⁻¹ * x₁ * x₂) -
            (y ^ r₁ * y ^ r₃ * key.K₄) * (x₁ * x₃) -
            (y ^ r₂ * y ^ r₄ * (key.K₁ * key.K₂ * key.K₄⁻¹)) * (rv⁻¹ * x₂ * x₄) +
            (y ^ r₃ * y ^ r₄ * key.K₂) * (x₃ * x₄) := by ring
      _ = y ^ kf * (rv⁻¹ * x₁ * x₂) - y ^ kf * (x₁ * x₃) -
            y ^ kf * (rv⁻¹ * x₂ * x₄) + y ^ kf * (x₃ * x₄) := by rw [h1, h5, h6, h4]
      _ = y ^ kf * (rv⁻¹ * x₁ * x₂ - x₁ * x₃ - rv⁻¹ * x₂ * x₄ + x₃ * x₄) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (zpow_ne_zero kf hy)]

end CommonFactor

/-! ### Section 6.2: Verifier's Random Array (Equations (39)–(42)) -/

section VerifierRandomArray

/-- **Repaired Equation (42) Ciphertext Cross-Ratio** (Section 6.2.1): uses the same verifier
random factor `rv` as Equation (41) and positive exponents `+k_{fi}`. -/
def verifierRandomCipherCR {K : Type*} [Field K] (rv : K) (key : CommonFactorHFVKey K)
    (x₁' x₂' x₃' x₄' : K) : K :=
  (rv * x₁' * x₂' * key.K₁ - rv * x₁' * x₄' * key.K₃ -
      x₂' * x₃' * (key.K₁ * key.K₂ * key.K₃⁻¹) + x₃' * x₄' * key.K₂) /
    (rv * x₁' * x₂' * key.K₁ - rv * x₁' * x₃' * key.K₄ -
      x₂' * x₄' * (key.K₁ * key.K₂ * key.K₄⁻¹) + x₃' * x₄' * key.K₂)

/-- **Equations (41)–(42) Feature Homomorphism**: with matching factor `rv` and repaired `+k_{fi}`
exponents, `verifierRandomCipherCR` on ElGamal ciphertexts equals Equation (41)
(`weightedPlainCrossRatio rv x₁ x₂ x₃ x₄`). -/
theorem verifierRandomCipherCR_eq_eq41 {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (rv : K) (kf r₁ r₂ r₃ r₄ : ℤ) (x₁ x₂ x₃ x₄ : K) :
    verifierRandomCipherCR rv (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
      (x₁ * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) =
      weightedPlainCrossRatio rv x₁ x₂ x₃ x₄ := by
  have hrew : verifierRandomCipherCR rv (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
      (x₁ * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) =
      commonFactorCipherCR (commonFactorHFVKey y kf r₁ r₂ r₃ r₄)
        ((rv * x₁) * y ^ r₁) (x₂ * y ^ r₂) (x₃ * y ^ r₃) (x₄ * y ^ r₄) := by
    simp only [verifierRandomCipherCR, commonFactorCipherCR]
    congr 1 <;> ring
  rw [hrew, commonFactorCipherCR_eq_plainCrossRatio hy, weightedPlainCrossRatio_eq_plainCrossRatio]

end VerifierRandomArray

/-! ### Section 6.3: Constructing FHA Using Equalize Sums (Equations (43)–(46)) -/

section EqualizeSums

/-- Product of ElGamal ciphertext `c₂` components `∏ᵢ (xᵢ * y ^ rᵢ)` for a list group
(Section 6.3.1, pp. 791–795). -/
def listElGamalC2Prod {K : Type*} [CommRing K] (y : K) (xs : List K) (rs : List ℕ) : K :=
  (xs.zipWith (fun x r ↦ x * y ^ r) rs).prod

/-- **Group-product factorization** (pp. 791–795): for matching-length plaintext list `xs` and
exponent list `rs`, `∏ᵢ (xᵢ * y ^ rᵢ) = (∏ᵢ xᵢ) * y ^ (∑ᵢ rᵢ)`. -/
theorem listElGamalC2Prod_eq {K : Type*} [CommRing K] (y : K) :
    ∀ (xs : List K) (rs : List ℕ), xs.length = rs.length →
      listElGamalC2Prod y xs rs = xs.prod * y ^ rs.sum
  | [], [], _ => by simp [listElGamalC2Prod]
  | x :: xs, r :: rs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [listElGamalC2Prod, List.zipWith_cons_cons, List.prod_cons, List.sum_cons, pow_add]
    have ih := listElGamalC2Prod_eq y xs rs hlen
    simp only [listElGamalC2Prod] at ih
    rw [ih]
    ring

/-- **Section 6.3 Equalize-Sums Feature Homomorphism (Equations (43)–(46), List Form)**:
for four groups of arbitrary (possibly unequal) lengths whose ElGamal exponents have the same
sum `rS` (Equation (43)), the cross-ratio of the four ciphertext group products (Equation (46))
equals the cross-ratio of the four plaintext group products (Equation (45)), with zero auxiliary
HFV key required. -/
theorem equalizeSums_crossRatio_eq {K : Type*} [Field K] {y : K} (hy : y ≠ 0) {rS : ℕ}
    {xsA xsB xsC xsD : List K} {rsA rsB rsC rsD : List ℕ}
    (hA : xsA.length = rsA.length) (hB : xsB.length = rsB.length)
    (hC : xsC.length = rsC.length) (hD : xsD.length = rsD.length)
    (hsA : rsA.sum = rS) (hsB : rsB.sum = rS) (hsC : rsC.sum = rS) (hsD : rsD.sum = rS) :
    plainCrossRatio (listElGamalC2Prod y xsA rsA) (listElGamalC2Prod y xsB rsB)
      (listElGamalC2Prod y xsC rsC) (listElGamalC2Prod y xsD rsD) =
      plainCrossRatio xsA.prod xsB.prod xsC.prod xsD.prod := by
  rw [listElGamalC2Prod_eq y xsA rsA hA, listElGamalC2Prod_eq y xsB rsB hB,
    listElGamalC2Prod_eq y xsC rsC hC, listElGamalC2Prod_eq y xsD rsD hD,
    hsA, hsB, hsC, hsD]
  have hcomm : ∀ a : K, a * y ^ rS = y ^ rS * a := fun a ↦ mul_comm a _
  rw [hcomm, hcomm, hcomm, hcomm]
  exact plainCrossRatio_scale_invariant (pow_ne_zero rS hy) _ _ _ _

/-- **Section 6.3 Equalize-Sums Feature Homomorphism (Finset Form)** for arbitrary finite index
sets `ιA, ιB, ιC, ιD`. -/
theorem equalizeSums_finset_crossRatio_eq {K : Type*} [Field K] {y : K} (hy : y ≠ 0) {rS : ℕ}
    {ιA ιB ιC ιD : Type*} {sA : Finset ιA} {sB : Finset ιB} {sC : Finset ιC} {sD : Finset ιD}
    (xA : ιA → K) (xB : ιB → K) (xC : ιC → K) (xD : ιD → K)
    (rA : ιA → ℕ) (rB : ιB → ℕ) (rC : ιC → ℕ) (rD : ιD → ℕ)
    (hsA : ∑ i ∈ sA, rA i = rS) (hsB : ∑ i ∈ sB, rB i = rS)
    (hsC : ∑ i ∈ sC, rC i = rS) (hsD : ∑ i ∈ sD, rD i = rS) :
    plainCrossRatio (∏ i ∈ sA, (xA i * y ^ rA i)) (∏ i ∈ sB, (xB i * y ^ rB i))
      (∏ i ∈ sC, (xC i * y ^ rC i)) (∏ i ∈ sD, (xD i * y ^ rD i)) =
      plainCrossRatio (∏ i ∈ sA, xA i) (∏ i ∈ sB, xB i)
        (∏ i ∈ sC, xC i) (∏ i ∈ sD, xD i) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsA, hsB, hsC, hsD]
  have hcomm : ∀ a : K, a * y ^ rS = y ^ rS * a := fun a ↦ mul_comm a _
  rw [hcomm, hcomm, hcomm, hcomm]
  exact plainCrossRatio_scale_invariant (pow_ne_zero rS hy) _ _ _ _

/-- A four-group plaintext partition `(A, B, C, D)` for Section 6.3 Equalize Sums. -/
@[ext]
structure FourGroup (α : Type*) where
  /-- First group `A`. -/
  gA : List α
  /-- Second group `B`. -/
  gB : List α
  /-- Third group `C`. -/
  gC : List α
  /-- Fourth group `D`. -/
  gD : List α

/-- Full **Section 6.3 Equalize-Sums ElGamal Feature Homomorphic Algorithm Group** over `ZMod p`. -/
def equalizeSumsScheme (p : ℕ) [Fact p.Prime] :
    FeatureHomomorphicGroup (FourGroup (ZMod p)) (FourGroup (ZMod p × ZMod p))
      (ZMod p × ZMod p × FourGroup ℕ) ℕ (ZMod p) where
  enc kE m :=
    let (g, pk, rs) := kE
    ⟨m.gA.zipWith (elGamalEnc g pk) rs.gA,
      m.gB.zipWith (elGamalEnc g pk) rs.gB,
      m.gC.zipWith (elGamalEnc g pk) rs.gC,
      m.gD.zipWith (elGamalEnc g pk) rs.gD⟩
  dec sk c :=
    ⟨c.gA.map (elGamalDec sk),
      c.gB.map (elGamalDec sk),
      c.gC.map (elGamalDec sk),
      c.gD.map (elGamalDec sk)⟩
  fhaPlain m := plainCrossRatio m.gA.prod m.gB.prod m.gC.prod m.gD.prod
  fhaCipher c :=
    plainCrossRatio (c.gA.map Prod.snd).prod (c.gB.map Prod.snd).prod
      (c.gC.map Prod.snd).prod (c.gD.map Prod.snd).prod

/-- Key-pair validity for `equalizeSumsScheme p`: `g ≠ 0`, `pk = g ^ sk`, and all four exponent
groups have equal sum `rS` (Equation (43)). -/
def EqualizeSumsValidKeyPair {p : ℕ}
    (kE : ZMod p × ZMod p × FourGroup ℕ) (sk : ℕ) : Prop :=
  let (g, pk, rs) := kE
  g ≠ 0 ∧ pk = g ^ sk ∧
    ∃ rS : ℕ, rs.gA.sum = rS ∧ rs.gB.sum = rS ∧ rs.gC.sum = rS ∧ rs.gD.sum = rS

/-- Message validity for `equalizeSumsScheme p`: each group matches its exponent list length. -/
def EqualizeSumsValidMsg {p : ℕ}
    (kE : ZMod p × ZMod p × FourGroup ℕ) (m : FourGroup (ZMod p)) : Prop :=
  let (_, _, rs) := kE
  m.gA.length = rs.gA.length ∧ m.gB.length = rs.gB.length ∧
    m.gC.length = rs.gC.length ∧ m.gD.length = rs.gD.length

private lemma map_elGamalDec_zipWith {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g ≠ 0) (sk : ℕ) :
    ∀ (xs : List (ZMod p)) (rs : List ℕ), xs.length = rs.length →
      (xs.zipWith (elGamalEnc g (g ^ sk)) rs).map (elGamalDec sk) = xs
  | [], [], _ => rfl
  | x :: xs, r :: rs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, List.map_cons, elGamalDec_elGamalEnc hg]
    rw [map_elGamalDec_zipWith hg sk xs rs hlen]

private lemma map_snd_zipWith_elGamalEnc {p : ℕ} (g pk : ZMod p) :
    ∀ (xs : List (ZMod p)) (rs : List ℕ),
      (xs.zipWith (elGamalEnc g pk) rs).map Prod.snd =
        xs.zipWith (fun x r ↦ x * pk ^ r) rs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, r :: rs => by
    simp only [List.zipWith_cons_cons, List.map_cons, elGamalEnc_eq]
    rw [map_snd_zipWith_elGamalEnc g pk xs rs]

/-- **Reversibility of `equalizeSumsScheme`** (Section 6.3.1, Equation (2)). -/
theorem equalizeSumsScheme_isReversible (p : ℕ) [Fact p.Prime] :
    (equalizeSumsScheme p).IsReversible EqualizeSumsValidKeyPair EqualizeSumsValidMsg := by
  rw [FeatureHomomorphicGroup.isReversible_iff]
  rintro ⟨g, pk, rs⟩ sk m ⟨hg, hpk, _⟩ ⟨hA, hB, hC, hD⟩
  subst hpk
  simp only [equalizeSumsScheme]
  ext : 1
  · exact map_elGamalDec_zipWith hg sk m.gA rs.gA hA
  · exact map_elGamalDec_zipWith hg sk m.gB rs.gB hB
  · exact map_elGamalDec_zipWith hg sk m.gC rs.gC hC
  · exact map_elGamalDec_zipWith hg sk m.gD rs.gD hD

/-- **Feature Homomorphism of `equalizeSumsScheme`** (Section 6.3.1, Equations (43)–(46)). -/
theorem equalizeSumsScheme_isFeatureHomomorphic (p : ℕ) [Fact p.Prime] :
    (equalizeSumsScheme p).IsFeatureHomomorphic EqualizeSumsValidKeyPair EqualizeSumsValidMsg := by
  rw [FeatureHomomorphicGroup.isFeatureHomomorphic_iff]
  rintro ⟨g, pk, rs⟩ sk m ⟨hg, hpk, rS, hsA, hsB, hsC, hsD⟩ ⟨hA, hB, hC, hD⟩
  subst hpk
  simp only [equalizeSumsScheme, map_snd_zipWith_elGamalEnc]
  exact equalizeSums_crossRatio_eq (pow_ne_zero sk hg) hA hB hC hD hsA hsB hsC hsD

end EqualizeSums

/-! ### Section 6.4: Simultaneous Multiplicative Homomorphism & Feature Homomorphism -/

section SimultaneousHomomorphism

/-- Componentwise multiplication of two `CommonFactorHFVKey`s adds their common factors and
exponents (Section 6.4, p. 850: `y ^ (k_f(0~3) + k_f(4~7))`). -/
theorem commonFactorHFVKey_mul {K : Type*} [Field K] {y : K} (hy : y ≠ 0)
    (kf₁ kf₂ r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄ : ℤ) :
    (commonFactorHFVKey y kf₁ r₁ r₂ r₃ r₄).mul (commonFactorHFVKey y kf₂ s₁ s₂ s₃ s₄) =
      commonFactorHFVKey y (kf₁ + kf₂) (r₁ + s₁) (r₂ + s₂) (r₃ + s₃) (r₄ + s₄) := by
  ext <;> simp only [CommonFactorHFVKey.mul, commonFactorHFVKey, commonFactorExponents] <;>
    rw [← zpow_add₀ hy] <;> congr 1 <;> omega

/-- **Section 6.4 Main Theorem (Simultaneous Multiplicative Homomorphism & Feature Homomorphism)**:
given two 4-tuples of plaintexts `(x₁, x₂, x₃, x₄)` and `(u₁, u₂, u₃, u₄)` encrypted under
ElGamal with exponents `(r₁, r₂, r₃, r₄)` and `(s₁, s₂, s₃, s₄)` and common-factor HFV keys `Ka`
and `Kb`:
1. Componentwise multiplication of the ciphertexts decrypts to `(x₁ u₁, x₂ u₂, x₃ u₃, x₄ u₄)`.
2. Evaluating `commonFactorCipherCR` on the componentwise ciphertext products using the multiplied
   HFV key `Ka.mul Kb` equals `plainCrossRatio (x₁ u₁) (x₂ u₂) (x₃ u₃) (x₄ u₄)`. -/
theorem elGamal_simultaneous_mul_and_feature_homomorphic {p : ℕ} [Fact p.Prime]
    {g : ZMod p} (hg : g ≠ 0) (sk : ℕ) (kf₁ kf₂ : ℤ)
    (r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄ : ℕ) (x₁ x₂ x₃ x₄ u₁ u₂ u₃ u₄ : ZMod p) :
    let pk := g ^ sk
    let ca₁ := elGamalEnc g pk x₁ r₁
    let ca₂ := elGamalEnc g pk x₂ r₂
    let ca₃ := elGamalEnc g pk x₃ r₃
    let ca₄ := elGamalEnc g pk x₄ r₄
    let cb₁ := elGamalEnc g pk u₁ s₁
    let cb₂ := elGamalEnc g pk u₂ s₂
    let cb₃ := elGamalEnc g pk u₃ s₃
    let cb₄ := elGamalEnc g pk u₄ s₄
    let prod₁ := (ca₁.1 * cb₁.1, ca₁.2 * cb₁.2)
    let prod₂ := (ca₂.1 * cb₂.1, ca₂.2 * cb₂.2)
    let prod₃ := (ca₃.1 * cb₃.1, ca₃.2 * cb₃.2)
    let prod₄ := (ca₄.1 * cb₄.1, ca₄.2 * cb₄.2)
    let Ka := commonFactorHFVKey pk kf₁ r₁ r₂ r₃ r₄
    let Kb := commonFactorHFVKey pk kf₂ s₁ s₂ s₃ s₄
    (elGamalDec sk prod₁ = x₁ * u₁ ∧ elGamalDec sk prod₂ = x₂ * u₂ ∧
      elGamalDec sk prod₃ = x₃ * u₃ ∧ elGamalDec sk prod₄ = x₄ * u₄) ∧
    commonFactorCipherCR (Ka.mul Kb) prod₁.2 prod₂.2 prod₃.2 prod₄.2 =
      plainCrossRatio (x₁ * u₁) (x₂ * u₂) (x₃ * u₃) (x₄ * u₄) := by
  intro pk ca₁ ca₂ ca₃ ca₄ cb₁ cb₂ cb₃ cb₄ prod₁ prod₂ prod₃ prod₄ Ka Kb
  have hpk : pk ≠ 0 := pow_ne_zero sk hg
  have hp1 : prod₁ = elGamalEnc g pk (x₁ * u₁) (r₁ + s₁) :=
    elGamalEnc_mul_homomorphic g pk x₁ u₁ r₁ s₁
  have hp2 : prod₂ = elGamalEnc g pk (x₂ * u₂) (r₂ + s₂) :=
    elGamalEnc_mul_homomorphic g pk x₂ u₂ r₂ s₂
  have hp3 : prod₃ = elGamalEnc g pk (x₃ * u₃) (r₃ + s₃) :=
    elGamalEnc_mul_homomorphic g pk x₃ u₃ r₃ s₃
  have hp4 : prod₄ = elGamalEnc g pk (x₄ * u₄) (r₄ + s₄) :=
    elGamalEnc_mul_homomorphic g pk x₄ u₄ r₄ s₄
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hp1]; exact elGamalDec_elGamalEnc hg sk (r₁ + s₁) (x₁ * u₁)
  · rw [hp2]; exact elGamalDec_elGamalEnc hg sk (r₂ + s₂) (x₂ * u₂)
  · rw [hp3]; exact elGamalDec_elGamalEnc hg sk (r₃ + s₃) (x₃ * u₃)
  · rw [hp4]; exact elGamalDec_elGamalEnc hg sk (r₄ + s₄) (x₄ * u₄)
  · have hK : Ka.mul Kb =
        commonFactorHFVKey pk (kf₁ + kf₂) ((r₁ + s₁ : ℕ) : ℤ) ((r₂ + s₂ : ℕ) : ℤ)
          ((r₃ + s₃ : ℕ) : ℤ) ((r₄ + s₄ : ℕ) : ℤ) := by
      simp only [Nat.cast_add]
      exact commonFactorHFVKey_mul hpk kf₁ kf₂ r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄
    rw [hK, hp1, hp2, hp3, hp4]
    simp only [elGamalEnc_eq]
    exact commonFactorCipherCR_eq_plainCrossRatio_nat hpk (kf₁ + kf₂)
      (r₁ + s₁) (r₂ + s₂) (r₃ + s₃) (r₄ + s₄) (x₁ * u₁) (x₂ * u₂) (x₃ * u₃) (x₄ * u₄)

/-- **Simultaneous Multiplicative Homomorphism & Equalize-Sums Feature Homomorphism**:
componentwise product of two Equalize-Sums ElGamal ciphertexts with equal sums `rS₁` and `rS₂`
automatically has equal sums `rS₁ + rS₂`, decrypts to componentwise plaintext products, and
preserves `plainCrossRatio` with zero HFV key updates. -/
theorem equalizeSums_simultaneous_mul_and_feature_homomorphic {p : ℕ} [Fact p.Prime]
    {g : ZMod p} (hg : g ≠ 0) (sk rS₁ rS₂ : ℕ)
    {ιA ιB ιC ιD : Type*} {sA : Finset ιA} {sB : Finset ιB} {sC : Finset ιC} {sD : Finset ιD}
    (xA uA : ιA → ZMod p) (xB uB : ιB → ZMod p) (xC uC : ιC → ZMod p) (xD uD : ιD → ZMod p)
    (rA tA : ιA → ℕ) (rB tB : ιB → ℕ) (rC tC : ιC → ℕ) (rD tD : ιD → ℕ)
    (hrA : ∑ i ∈ sA, rA i = rS₁) (hrB : ∑ i ∈ sB, rB i = rS₁)
    (hrC : ∑ i ∈ sC, rC i = rS₁) (hrD : ∑ i ∈ sD, rD i = rS₁)
    (htA : ∑ i ∈ sA, tA i = rS₂) (htB : ∑ i ∈ sB, tB i = rS₂)
    (htC : ∑ i ∈ sC, tC i = rS₂) (htD : ∑ i ∈ sD, tD i = rS₂) :
    let pk := g ^ sk
    plainCrossRatio
      (∏ i ∈ sA, ((elGamalEnc g pk (xA i) (rA i)).2 * (elGamalEnc g pk (uA i) (tA i)).2))
      (∏ i ∈ sB, ((elGamalEnc g pk (xB i) (rB i)).2 * (elGamalEnc g pk (uB i) (tB i)).2))
      (∏ i ∈ sC, ((elGamalEnc g pk (xC i) (rC i)).2 * (elGamalEnc g pk (uC i) (tC i)).2))
      (∏ i ∈ sD, ((elGamalEnc g pk (xD i) (rD i)).2 * (elGamalEnc g pk (uD i) (tD i)).2)) =
    plainCrossRatio
      (∏ i ∈ sA, (xA i * uA i)) (∏ i ∈ sB, (xB i * uB i))
      (∏ i ∈ sC, (xC i * uC i)) (∏ i ∈ sD, (xD i * uD i)) := by
  intro pk
  have hmul : ∀ (x u : ZMod p) (r t : ℕ),
      (elGamalEnc g pk x r).2 * (elGamalEnc g pk u t).2 = (x * u) * pk ^ (r + t) := by
    intro x u r t
    simp only [elGamalEnc_eq, pow_add]
    ring
  simp only [hmul]
  exact equalizeSums_finset_crossRatio_eq (pow_ne_zero sk hg) (rS := rS₁ + rS₂)
    (fun i ↦ xA i * uA i) (fun i ↦ xB i * uB i) (fun i ↦ xC i * uC i) (fun i ↦ xD i * uD i)
    (fun i ↦ rA i + tA i) (fun i ↦ rB i + tB i) (fun i ↦ rC i + tC i) (fun i ↦ rD i + tD i)
    (by rw [Finset.sum_add_distrib, hrA, htA]) (by rw [Finset.sum_add_distrib, hrB, htB])
    (by rw [Finset.sum_add_distrib, hrC, htC]) (by rw [Finset.sum_add_distrib, hrD, htD])

/-- An **arithmetic / fully homomorphic encryption scheme** over a field `K` (Section 6.4, p. 860):
supports homomorphic subtraction, multiplication, and division on ciphertexts commuting with
decryption. -/
structure ArithmeticHomomorphicScheme (K Cipher : Type*) [Field K] where
  /-- Encryption map. -/
  enc : K → Cipher
  /-- Decryption map. -/
  dec : Cipher → K
  /-- Homomorphic subtraction on ciphertexts. -/
  evalSub : Cipher → Cipher → Cipher
  /-- Homomorphic multiplication on ciphertexts. -/
  evalMul : Cipher → Cipher → Cipher
  /-- Homomorphic division on ciphertexts. -/
  evalDiv : Cipher → Cipher → Cipher
  /-- Reversibility `dec (enc x) = x`. -/
  dec_enc : ∀ x, dec (enc x) = x
  /-- Subtraction homomorphism. -/
  dec_evalSub : ∀ c₁ c₂, dec (evalSub c₁ c₂) = dec c₁ - dec c₂
  /-- Multiplication homomorphism. -/
  dec_evalMul : ∀ c₁ c₂, dec (evalMul c₁ c₂) = dec c₁ * dec c₂
  /-- Division homomorphism. -/
  dec_evalDiv : ∀ c₁ c₂, dec (evalDiv c₁ c₂) = dec c₁ / dec c₂

/-- Homomorphic evaluation of the cross-ratio formula on four ciphertexts of an
`ArithmeticHomomorphicScheme` (Section 6.4, p. 860). -/
def ArithmeticHomomorphicScheme.evalCrossRatio {K Cipher : Type*} [Field K]
    (S : ArithmeticHomomorphicScheme K Cipher) (c₁ c₂ c₃ c₄ : Cipher) : Cipher :=
  S.evalDiv (S.evalMul (S.evalSub c₃ c₁) (S.evalSub c₄ c₂))
    (S.evalMul (S.evalSub c₃ c₂) (S.evalSub c₄ c₁))

/-- **Section 6.4 FHE Universality Theorem** (p. 860): for any arithmetic / fully homomorphic
encryption scheme over a field `K`, homomorphically evaluating the cross-ratio on encrypted points
decrypts to `plainCrossRatio x₁ x₂ x₃ x₄`. -/
theorem ArithmeticHomomorphicScheme.dec_evalCrossRatio {K Cipher : Type*} [Field K]
    (S : ArithmeticHomomorphicScheme K Cipher) (x₁ x₂ x₃ x₄ : K) :
    S.dec (S.evalCrossRatio (S.enc x₁) (S.enc x₂) (S.enc x₃) (S.enc x₄)) =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  simp only [evalCrossRatio, S.dec_evalDiv, S.dec_evalMul, S.dec_evalSub, S.dec_enc,
    plainCrossRatio_eq]

/-- Non-degenerate instantiation of `ArithmeticHomomorphicScheme` from any field equivalence
`e : K ≃+* L` (e.g., a nontrivial Galois automorphism or field isomorphism). -/
def ArithmeticHomomorphicScheme.ofRingEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) : ArithmeticHomomorphicScheme K L where
  enc := e
  dec := e.symm
  evalSub := (· - ·)
  evalMul := (· * ·)
  evalDiv := (· / ·)
  dec_enc x := e.symm_apply_apply x
  dec_evalSub c₁ c₂ := map_sub e.symm c₁ c₂
  dec_evalMul c₁ c₂ := map_mul e.symm c₁ c₂
  dec_evalDiv c₁ c₂ := map_div₀ e.symm c₁ c₂

end SimultaneousHomomorphism

/-! ### Concrete Verifications & Formalization-Note Witnesses (Sections 6.1–6.4) -/

section ConcreteVerifications

local instance instFactPrime100043Univ : Fact (Nat.Prime 100043) := ⟨prime_100043⟩

private lemma zpow_11046_eq_of_nat {k : ℤ} {n : ℕ} {v : ZMod 100043}
    (hk : k = (n : ℤ)) (hv : (11046 : ZMod 100043) ^ n = v) :
    (11046 : ZMod 100043) ^ k = v := by
  rw [hk, zpow_natCast, hv]

private lemma pow_11046_128 : (11046 : ZMod 100043) ^ 128 = 2068 := by
  have h16 : (11046 : ZMod 100043) ^ 16 = 52956 := by decide
  have h32 : (11046 : ZMod 100043) ^ 32 = 52956 ^ 2 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]
  have h64 : (11046 : ZMod 100043) ^ 64 = (52956 ^ 2) ^ 2 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]
  have h128 : (11046 : ZMod 100043) ^ 128 = ((52956 ^ 2) ^ 2) ^ 2 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]
  rw [h128]
  decide

private lemma pow_11046_256 : (11046 : ZMod 100043) ^ 256 = 74818 := by
  rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, pow_11046_128]
  decide

private lemma pow_11046_512 : (11046 : ZMod 100043) ^ 512 = 27145 := by
  rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul, pow_11046_256]
  decide

private lemma sec6_hfvKey1 :
    commonFactorHFVKey (11046 : ZMod 100043) 157 11 31 23 53 = ⟨18128, 97714, 64995, 41197⟩ := by
  ext <;> simp only [commonFactorHFVKey, commonFactorExponents]
  · exact zpow_11046_eq_of_nat (n := 115) (by decide) (by decide)
  · exact zpow_11046_eq_of_nat (n := 81) (by decide) (by decide)
  · exact zpow_11046_eq_of_nat (n := 93) (by decide) (by decide)
  · exact zpow_11046_eq_of_nat (n := 123) (by decide) (by decide)

private lemma sec6_hfvKey2 :
    commonFactorHFVKey (11046 : ZMod 100043) 593 42 18 26 34 = ⟨60780, 60780, 14578, 60160⟩ := by
  ext <;> simp only [commonFactorHFVKey, commonFactorExponents]
  · exact zpow_11046_eq_of_nat (n := 512 + 21) (by decide)
      (by rw [pow_add, pow_11046_512]; decide)
  · exact zpow_11046_eq_of_nat (n := 512 + 21) (by decide)
      (by rw [pow_add, pow_11046_512]; decide)
  · exact zpow_11046_eq_of_nat (n := 512 + 5) (by decide)
      (by rw [pow_add, pow_11046_512]; decide)
  · exact zpow_11046_eq_of_nat (n := 512 + 13) (by decide)
      (by rw [pow_add, pow_11046_512]; decide)

private lemma sec6_hfvKey3 :
    commonFactorHFVKey (11046 : ZMod 100043) 348 9 57 73 82 = ⟨74958, 29962, 84448, 55033⟩ := by
  ext <;> simp only [commonFactorHFVKey, commonFactorExponents]
  · exact zpow_11046_eq_of_nat (n := 256 + 26) (by decide)
      (by rw [pow_add, pow_11046_256]; decide)
  · exact zpow_11046_eq_of_nat (n := 128 + 65) (by decide)
      (by rw [pow_add, pow_11046_128]; decide)
  · exact zpow_11046_eq_of_nat (n := 256 + 1) (by decide)
      (by rw [pow_add, pow_11046_256]; decide)
  · exact zpow_11046_eq_of_nat (n := 256 + 10) (by decide)
      (by rw [pow_add, pow_11046_256]; decide)

/-- **Formalization Note (Equation (34) naive ElGamal ciphertext cross-ratio)**:
directly substituting ElGamal ciphertexts `(xᵢ * y^rᵢ)` into `plainCrossRatio` fails to match the
plaintext cross-ratio (shown on Section 6.1.2 block 0: `43041 ≠ 48345` in `ZMod 100043`). -/
theorem eq34_naive_ciphertext_crossRatio_ne :
    plainCrossRatio (5308 : ZMod 100043) 53413 65797 65065 ≠
      plainCrossRatio (35 : ZMod 100043) 72 101 108 := by
  simp only [plainCrossRatio_eq]
  have h1 : ((65797 - 5308) * (65065 - 53413) /
      ((65797 - 53413) * (65065 - 5308)) : ZMod 100043) = 43041 := by
    have hden : ((65797 - 53413) * (65065 - 5308) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have h2 : ((101 - 35) * (108 - 72) / ((101 - 72) * (108 - 35)) : ZMod 100043) = 48345 := by
    have hden : ((101 - 72) * (108 - 35) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  rw [h1, h2]
  decide

/-- **Formalization Note (Equation (36) literal `-k_{fi}` sign counterexample)**:
on the paper's own Section 6.1.2 block 0 (`p = 100043, y = 11046, r = [11, 31, 23, 53],
k_f = 157, x = [35, 72, 101, 108]`), the literal Equation (36) formula with negative exponents
`-k_{fi}` evaluates to `5434 ≠ 48345`, whereas the repaired `+k_{fi}` formula
`commonFactorCipherCR` matches the plaintext cross-ratio `48345`. -/
theorem eq36_literal_sign_counterexample :
    let key : CommonFactorHFVKey (ZMod 100043) := ⟨18128, 97714, 64995, 41197⟩
    key = commonFactorHFVKey (11046 : ZMod 100043) 157 11 31 23 53 ∧
    commonFactorCipherCRLiteral key 5308 53413 65797 65065 = 5434 ∧
    commonFactorCipherCR key 5308 53413 65797 65065 = 48345 ∧
    plainCrossRatio (35 : ZMod 100043) 72 101 108 = 48345 ∧
    commonFactorCipherCRLiteral key 5308 53413 65797 65065 ≠
      plainCrossRatio (35 : ZMod 100043) 72 101 108 := by
  intro key
  have hkey : key = commonFactorHFVKey (11046 : ZMod 100043) 157 11 31 23 53 :=
    sec6_hfvKey1.symm
  have hplain : plainCrossRatio (35 : ZMod 100043) 72 101 108 = 48345 := by
    rw [plainCrossRatio_eq]
    have hden : ((101 - 72) * (108 - 35) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have hrep : commonFactorCipherCR key 5308 53413 65797 65065 = 48345 := by
    have hcr := commonFactorCipherCR_eq_plainCrossRatio_nat (y := (11046 : ZMod 100043))
      (by decide) 157 11 31 23 53 35 72 101 108
    have hc1 : (35 : ZMod 100043) * 11046 ^ 11 = 5308 := by decide
    have hc2 : (72 : ZMod 100043) * 11046 ^ 31 = 53413 := by decide
    have hc3 : (101 : ZMod 100043) * 11046 ^ 23 = 65797 := by decide
    have hc4 : (108 : ZMod 100043) * 11046 ^ 53 = 65065 := by decide
    have hk_cast : commonFactorHFVKey (11046 : ZMod 100043) 157 ((11 : ℕ) : ℤ) ((31 : ℕ) : ℤ)
        ((23 : ℕ) : ℤ) ((53 : ℕ) : ℤ) = key := sec6_hfvKey1
    rw [hc1, hc2, hc3, hc4, hplain, hk_cast] at hcr
    exact hcr
  have hlit : commonFactorCipherCRLiteral key 5308 53413 65797 65065 = 5434 := by
    simp only [commonFactorCipherCRLiteral, commonFactorCipherCR, key]
    have hi1 : (18128 : ZMod 100043)⁻¹ = 38217 :=
      inv_eq_of_mul_eq_one_right (by decide)
    have hi2 : (97714 : ZMod 100043)⁻¹ = 31744 :=
      inv_eq_of_mul_eq_one_right (by decide)
    have hi3 : (64995 : ZMod 100043)⁻¹ = 23986 :=
      inv_eq_of_mul_eq_one_right (by decide)
    have hi4 : (41197 : ZMod 100043)⁻¹ = 60443 :=
      inv_eq_of_mul_eq_one_right (by decide)
    rw [inv_inv, inv_inv, hi1, hi2, hi3, hi4]
    have hden : (5308 * 53413 * 38217 - 5308 * 65797 * 60443 -
        53413 * 65065 * (38217 * 31744 * 41197) + 65797 * 65065 * 31744 : ZMod 100043) ≠ 0 := by
      decide
    rw [div_eq_iff hden]
    decide
  refine ⟨hkey, hlit, hrep, hplain, ?_⟩
  rw [hlit, hplain]
  decide

/-- **Formalization Note (Equations (41) vs (42) `r_v` vs `r_v⁻¹` mismatch)**:
Equation (41) weights `x₁` by `r_v`, while Equation (42) weights `x₁` by `r_v⁻¹`. Over
`ZMod 100043` with `r_v = 39` and `(35, 72, 101, 108)`, Equation (41) evaluates to `6415` while
Equation (42)'s right-hand side evaluates to `70791 ≠ 6415`. -/
theorem eq41_eq42_mismatch_counterexample :
    weightedPlainCrossRatio (39 : ZMod 100043) 35 72 101 108 = 6415 ∧
    weightedPlainCrossRatio ((39 : ZMod 100043)⁻¹) 35 72 101 108 = 70791 ∧
    weightedPlainCrossRatio (39 : ZMod 100043) 35 72 101 108 ≠
      weightedPlainCrossRatio ((39 : ZMod 100043)⁻¹) 35 72 101 108 := by
  have hinv : (39 : ZMod 100043)⁻¹ = 87217 := inv_eq_of_mul_eq_one_right (by decide)
  have h1 : weightedPlainCrossRatio (39 : ZMod 100043) 35 72 101 108 = 6415 := by
    rw [weightedPlainCrossRatio_eq]
    have hden : (39 * 35 * 72 - 39 * 35 * 101 - 72 * 108 + 101 * 108 : ZMod 100043) ≠ 0 := by
      decide
    rw [div_eq_iff hden]; decide
  have h2 : weightedPlainCrossRatio ((39 : ZMod 100043)⁻¹) 35 72 101 108 = 70791 := by
    rw [weightedPlainCrossRatio_eq, hinv]
    have hden :
        (87217 * 35 * 72 - 87217 * 35 * 101 - 72 * 108 + 101 * 108 : ZMod 100043) ≠ 0 := by
      decide
    rw [div_eq_iff hden]; decide
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- **Section 6.1.2 Concrete Verification** (`p = 100043, g = 83, x = 16`, pp. 660–680):
confirms `y = 11046`, all 13 ElGamal `(c₁, c₂)` ciphertext values (pp. 665, 668), exact
decryption back to `"#Hello world!"`, all three HFV keys (p. 672), and equal plaintext and
repaired-Equation (36) ciphertext cross-ratios `[48345, 91985, 81854, 1]`. -/
theorem sec6_1_2_verification :
    let r6 : List ℕ := [11, 31, 23, 53, 42, 18, 26, 34, 9, 57, 73, 82, 45]
    let ct := (helloWorldZMod 100043).zipWith (elGamalEnc (83 : ZMod 100043) 11046) r6
    ((83 : ZMod 100043) ^ 16 = 11046) ∧
    ct.map Prod.fst =
      [43944, 92349, 45859, 65239, 40204, 63214, 9604, 61747, 71920, 38601, 3380, 85153, 43922] ∧
    ct.map Prod.snd =
      [5308, 53413, 65797, 65065, 11191, 96387, 41219, 39237, 54656, 48716, 74865, 92388, 20022] ∧
    ct.map (elGamalDec 16) = helloWorldZMod 100043 ∧
    commonFactorHFVKey (11046 : ZMod 100043) 157 11 31 23 53 = ⟨18128, 97714, 64995, 41197⟩ ∧
    commonFactorHFVKey (11046 : ZMod 100043) 593 42 18 26 34 = ⟨60780, 60780, 14578, 60160⟩ ∧
    commonFactorHFVKey (11046 : ZMod 100043) 348 9 57 73 82 = ⟨74958, 29962, 84448, 55033⟩ ∧
    blockMap4 plainCrossRatio (helloWorldZMod 100043) = [48345, 91985, 81854, 1] ∧
    ([commonFactorCipherCR (⟨18128, 97714, 64995, 41197⟩ : CommonFactorHFVKey (ZMod 100043))
        5308 53413 65797 65065,
      commonFactorCipherCR (⟨60780, 60780, 14578, 60160⟩ : CommonFactorHFVKey (ZMod 100043))
        11191 96387 41219 39237,
      commonFactorCipherCR (⟨74958, 29962, 84448, 55033⟩ : CommonFactorHFVKey (ZMod 100043))
        54656 48716 74865 92388, 1] : List (ZMod 100043)) =
      [48345, 91985, 81854, 1] := by
  intro r6 ct
  have hy : (83 : ZMod 100043) ^ 16 = 11046 := by decide
  have hcr1 : plainCrossRatio (35 : ZMod 100043) 72 101 108 = 48345 := by
    rw [plainCrossRatio_eq]
    have hden : ((101 - 72) * (108 - 35) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have hcr2 : plainCrossRatio (108 : ZMod 100043) 111 32 119 = 91985 := by
    rw [plainCrossRatio_eq]
    have hden : ((32 - 111) * (119 - 108) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have hcr3 : plainCrossRatio (111 : ZMod 100043) 114 108 100 = 81854 := by
    rw [plainCrossRatio_eq]
    have hden : ((108 - 114) * (100 - 111) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have hlen : (helloWorldZMod 100043).length = r6.length := by
    rw [helloWorldZMod_eq]; rfl
  have hdec : ct.map (elGamalDec 16) = helloWorldZMod 100043 := by
    dsimp only [ct]
    rw [← hy]
    exact map_elGamalDec_zipWith (by decide) 16 (helloWorldZMod 100043) r6 hlen
  have hplain : blockMap4 plainCrossRatio (helloWorldZMod 100043) = [48345, 91985, 81854, 1] := by
    rw [helloWorldZMod_eq]
    simp only [blockMap4_cons_four, blockMap4_singleton, hcr1, hcr2, hcr3]
  have hb1 : commonFactorCipherCR (⟨18128, 97714, 64995, 41197⟩ : CommonFactorHFVKey (ZMod 100043))
      5308 53413 65797 65065 = 48345 := by
    have h := commonFactorCipherCR_eq_plainCrossRatio_nat (y := (11046 : ZMod 100043))
      (by decide) 157 11 31 23 53 35 72 101 108
    have e1 : (35 : ZMod 100043) * 11046 ^ 11 = 5308 := by decide
    have e2 : (72 : ZMod 100043) * 11046 ^ 31 = 53413 := by decide
    have e3 : (101 : ZMod 100043) * 11046 ^ 23 = 65797 := by decide
    have e4 : (108 : ZMod 100043) * 11046 ^ 53 = 65065 := by decide
    have hk : commonFactorHFVKey (11046 : ZMod 100043) 157 ((11 : ℕ) : ℤ) ((31 : ℕ) : ℤ)
        ((23 : ℕ) : ℤ) ((53 : ℕ) : ℤ) = ⟨18128, 97714, 64995, 41197⟩ := sec6_hfvKey1
    rw [e1, e2, e3, e4, hcr1, hk] at h
    exact h
  have hb2 : commonFactorCipherCR (⟨60780, 60780, 14578, 60160⟩ : CommonFactorHFVKey (ZMod 100043))
      11191 96387 41219 39237 = 91985 := by
    have h := commonFactorCipherCR_eq_plainCrossRatio_nat (y := (11046 : ZMod 100043))
      (by decide) 593 42 18 26 34 108 111 32 119
    have e5 : (108 : ZMod 100043) * 11046 ^ 42 = 11191 := by decide
    have e6 : (111 : ZMod 100043) * 11046 ^ 18 = 96387 := by decide
    have e7 : (32 : ZMod 100043) * 11046 ^ 26 = 41219 := by decide
    have e8 : (119 : ZMod 100043) * 11046 ^ 34 = 39237 := by decide
    have hk : commonFactorHFVKey (11046 : ZMod 100043) 593 ((42 : ℕ) : ℤ) ((18 : ℕ) : ℤ)
        ((26 : ℕ) : ℤ) ((34 : ℕ) : ℤ) = ⟨60780, 60780, 14578, 60160⟩ := sec6_hfvKey2
    rw [e5, e6, e7, e8, hcr2, hk] at h
    exact h
  have hb3 : commonFactorCipherCR (⟨74958, 29962, 84448, 55033⟩ : CommonFactorHFVKey (ZMod 100043))
      54656 48716 74865 92388 = 81854 := by
    have h := commonFactorCipherCR_eq_plainCrossRatio_nat (y := (11046 : ZMod 100043))
      (by decide) 348 9 57 73 82 111 114 108 100
    have e9 : (111 : ZMod 100043) * 11046 ^ 9 = 54656 := by decide
    have e10 : (114 : ZMod 100043) * 11046 ^ 57 = 48716 := by decide
    have e11 : (108 : ZMod 100043) * 11046 ^ 73 = 74865 := by decide
    have e12 : (100 : ZMod 100043) * 11046 ^ 82 = 92388 := by decide
    have hk : commonFactorHFVKey (11046 : ZMod 100043) 348 ((9 : ℕ) : ℤ) ((57 : ℕ) : ℤ)
        ((73 : ℕ) : ℤ) ((82 : ℕ) : ℤ) = ⟨74958, 29962, 84448, 55033⟩ := sec6_hfvKey3
    rw [e9, e10, e11, e12, hcr3, hk] at h
    exact h
  have hct_cr :
      ([commonFactorCipherCR (⟨18128, 97714, 64995, 41197⟩ : CommonFactorHFVKey (ZMod 100043))
          5308 53413 65797 65065,
        commonFactorCipherCR (⟨60780, 60780, 14578, 60160⟩ : CommonFactorHFVKey (ZMod 100043))
          11191 96387 41219 39237,
        commonFactorCipherCR (⟨74958, 29962, 84448, 55033⟩ : CommonFactorHFVKey (ZMod 100043))
          54656 48716 74865 92388, 1] : List (ZMod 100043)) =
      [48345, 91985, 81854, 1] := by
    rw [hb1, hb2, hb3]
  refine ⟨hy, ?_, ?_, hdec, sec6_hfvKey1, sec6_hfvKey2, sec6_hfvKey3, hplain, hct_cr⟩
  · simp only [ct, helloWorldZMod_eq, r6, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.map_cons, List.map_nil, elGamalEnc_eq]
    decide
  · simp only [ct, helloWorldZMod_eq, r6, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.map_cons, List.map_nil, elGamalEnc_eq]
    decide

/-- **Section 6.3.2 Concrete Verification** (`"#Hello world!{|}"`, `p = 100043`, `r_S = 100`,
pp. 816–836): verifies the stride-4 partition with all four exponent column sums equal to `100`,
reversibility via `equalizeSumsScheme`, and equal plaintext and ciphertext cross-ratios `39055`. -/
theorem sec6_3_2_verification :
    let m : FourGroup (ZMod 100043) :=
      ⟨[35, 108, 111, 33], [72, 111, 114, 123], [101, 32, 108, 124], [108, 119, 100, 125]⟩
    let rs : FourGroup ℕ :=
      ⟨[11, 23, 36, 30], [31, 15, 21, 33], [23, 17, 25, 35], [53, 10, 9, 28]⟩
    let kE : ZMod 100043 × ZMod 100043 × FourGroup ℕ := (83, 11046, rs)
    EqualizeSumsValidKeyPair kE 16 ∧
    EqualizeSumsValidMsg kE m ∧
    (equalizeSumsScheme 100043).dec 16 ((equalizeSumsScheme 100043).enc kE m) = m ∧
    (equalizeSumsScheme 100043).fhaPlain m = 39055 ∧
    (equalizeSumsScheme 100043).fhaCipher ((equalizeSumsScheme 100043).enc kE m) = 39055 := by
  intro m rs kE
  have hk : EqualizeSumsValidKeyPair kE 16 :=
    ⟨by decide, by decide, 100, by decide, by decide, by decide, by decide⟩
  have hm : EqualizeSumsValidMsg kE m := ⟨rfl, rfl, rfl, rfl⟩
  have hdec := (equalizeSumsScheme_isReversible 100043).dec_enc hk hm
  have hfh := (equalizeSumsScheme_isFeatureHomomorphic 100043).fhaCipher_enc hk hm
  have hplain : (equalizeSumsScheme 100043).fhaPlain m = 39055 := by
    simp only [equalizeSumsScheme, m, List.prod_cons, List.prod_nil, mul_one, plainCrossRatio_eq]
    have hden : ((101 * (32 * (108 * 124)) - 72 * (111 * (114 * 123))) *
        (108 * (119 * (100 * 125)) - 35 * (108 * (111 * 33))) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]
    decide
  exact ⟨hk, hm, hdec, hplain, hfh.trans hplain⟩

/-- **Section 6.4 Concrete Verification** (pp. 842–858):
componentwise multiplication of blocks 0 and 1 from Section 6.1.2 produces `c2_prod = [76329,
6008, 20856, 58131]`, `c1_prod = [65239, 40550, 40550, 81138]`, decrypts to `[3780, 7992, 3232,
12852]`, has combined HFV key `⟨46281, 4225, 89900, 46281⟩`, and yields equal plaintext and
ciphertext cross-ratios `83094`. -/
theorem sec6_4_verification :
    let Ka : CommonFactorHFVKey (ZMod 100043) := ⟨18128, 97714, 64995, 41197⟩
    let Kb : CommonFactorHFVKey (ZMod 100043) := ⟨60780, 60780, 14578, 60160⟩
    ([5308 * 11191, 53413 * 96387, 65797 * 41219, 65065 * 39237] : List (ZMod 100043)) =
      [76329, 6008, 20856, 58131] ∧
    ([43944 * 40204, 92349 * 63214, 45859 * 9604, 65239 * 61747] : List (ZMod 100043)) =
      [65239, 40550, 40550, 81138] ∧
    ([35 * 108, 72 * 111, 101 * 32, 108 * 119] : List (ZMod 100043)) =
      [3780, 7992, 3232, 12852] ∧
    Ka.mul Kb = ⟨46281, 4225, 89900, 46281⟩ ∧
    plainCrossRatio (3780 : ZMod 100043) 7992 3232 12852 = 83094 ∧
    commonFactorCipherCR (⟨46281, 4225, 89900, 46281⟩ : CommonFactorHFVKey (ZMod 100043))
      76329 6008 20856 58131 = 83094 := by
  intro Ka Kb
  have hK : Ka.mul Kb = ⟨46281, 4225, 89900, 46281⟩ := by
    ext <;> simp only [CommonFactorHFVKey.mul, Ka, Kb] <;> decide
  have hplain : plainCrossRatio (3780 : ZMod 100043) 7992 3232 12852 = 83094 := by
    rw [plainCrossRatio_eq]
    have hden : ((3232 - 7992) * (12852 - 3780) : ZMod 100043) ≠ 0 := by decide
    rw [div_eq_iff hden]; decide
  have hct : commonFactorCipherCR (⟨46281, 4225, 89900, 46281⟩ : CommonFactorHFVKey (ZMod 100043))
      76329 6008 20856 58131 = 83094 := by
    have hsim := elGamal_simultaneous_mul_and_feature_homomorphic (p := 100043) (g := 83)
      (by decide) 16 157 593 11 31 23 53 42 18 26 34 35 72 101 108 108 111 32 119
    have hcr := hsim.2
    have hpk : (83 : ZMod 100043) ^ 16 = 11046 := by decide
    have hm1 : (35 : ZMod 100043) * 108 = 3780 := by decide
    have hm2 : (72 : ZMod 100043) * 111 = 7992 := by decide
    have hm3 : (101 : ZMod 100043) * 32 = 3232 := by decide
    have hm4 : (108 : ZMod 100043) * 119 = 12852 := by decide
    have hc1 : (elGamalEnc (83 : ZMod 100043) 11046 35 11).2 *
        (elGamalEnc (83 : ZMod 100043) 11046 108 42).2 = 76329 := by
      simp only [elGamalEnc_eq]; decide
    have hc2 : (elGamalEnc (83 : ZMod 100043) 11046 72 31).2 *
        (elGamalEnc (83 : ZMod 100043) 11046 111 18).2 = 6008 := by
      simp only [elGamalEnc_eq]; decide
    have hc3 : (elGamalEnc (83 : ZMod 100043) 11046 101 23).2 *
        (elGamalEnc (83 : ZMod 100043) 11046 32 26).2 = 20856 := by
      simp only [elGamalEnc_eq]; decide
    have hc4 : (elGamalEnc (83 : ZMod 100043) 11046 108 53).2 *
        (elGamalEnc (83 : ZMod 100043) 11046 119 34).2 = 58131 := by
      simp only [elGamalEnc_eq]; decide
    have hk1' : commonFactorHFVKey (11046 : ZMod 100043) 157 ((11 : ℕ) : ℤ) ((31 : ℕ) : ℤ)
        ((23 : ℕ) : ℤ) ((53 : ℕ) : ℤ) = Ka := sec6_hfvKey1
    have hk2' : commonFactorHFVKey (11046 : ZMod 100043) 593 ((42 : ℕ) : ℤ) ((18 : ℕ) : ℤ)
        ((26 : ℕ) : ℤ) ((34 : ℕ) : ℤ) = Kb := sec6_hfvKey2
    dsimp only at hcr
    rw [hpk, hk1', hk2', hK, hc1, hc2, hc3, hc4, hm1, hm2, hm3, hm4, hplain] at hcr
    exact hcr
  exact ⟨by decide, by decide, by decide, hK, hplain, hct⟩

end ConcreteVerifications

end Papers.arxiv_2410_17106
