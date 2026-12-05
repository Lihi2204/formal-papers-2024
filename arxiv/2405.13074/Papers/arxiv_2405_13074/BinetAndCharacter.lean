module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Introduction to
   generalized Leonardo-Alwyn hybrid numbers", arXiv:2405.13074 (v1),
   https://arxiv.org/abs/2405.13074v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13074.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hybrid Binet Formulas and Character Proposition

This module formalizes the hybrid Binet formulas and character proposition from Section 2 of
Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers*
(`arXiv:2405.13074v1`), building on `Papers.arxiv_2405_13074.Defs`:

1. **Hybrid Binet formulas (`HybridBinet`)**: division-free identity `sub_mul_one_sub_mul_laH_eq`,
   general field formula `laH_binet_field`, real (`Δ > 0`) and complex (`Δ ≠ 0`) specializations
   (`laH_binet_real`, `laH_binet_complex`), and the hybrid Leonardo specialization
   (`laH_leonardo_binet`).
2. **Hybrid character proposition (`CharacterProp`)**: the shifted Horadam sequence `hScalarSeq`,
   division-free commutative-ring character identity `sq_mul_char_laH_eq`, and the sharp real
   Binet character formula `char_laH_eq` expressed in terms of `HybridNumber.normSq`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Hybrid Binet formulas -/

section HybridBinet

/-- Division-free hybrid Binet identity over any commutative ring `R`. -/
theorem sub_mul_one_sub_mul_laH_eq {R : Type*} [CommRing R]
    (a b p q r φ ψ : R) (hadd : φ + ψ = p) (hmul : φ * ψ = -q) (m : ℕ) :
    (φ - ψ) • ((1 - p - q) • laH a b p q r m - r • (hybridPsi : HybridNumber R)) =
      (phiVal a b p q r φ * φ ^ m) • hybridPsiRoot φ -
        (phiVal a b p q r ψ * ψ ^ m) • hybridPsiRoot ψ := by
  ext <;> simp only [HybridNumber.smul_re, HybridNumber.smul_imI, HybridNumber.smul_imEps,
    HybridNumber.smul_imH, HybridNumber.sub_re, HybridNumber.sub_imI, HybridNumber.sub_imEps,
    HybridNumber.sub_imH, re_laH, imI_laH, imEps_laH, imH_laH, re_hybridPsi, imI_hybridPsi,
    imEps_hybridPsi, imH_hybridPsi, re_hybridPsiRoot, imI_hybridPsiRoot, imEps_hybridPsiRoot,
    imH_hybridPsiRoot, smul_eq_mul, mul_one]
  · simpa [mul_assoc] using sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul m
  · have h := sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul (m + 1)
    simpa [pow_succ, mul_assoc] using h
  · have h := sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul (m + 2)
    simpa [pow_add, mul_assoc] using h
  · have h := sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul (m + 3)
    simpa [pow_add, mul_assoc] using h

/-- General hybrid Binet formula over an arbitrary field `K`. -/
theorem laH_binet_field {K : Type*} [Field K] (a b p q r φ ψ : K)
    (hadd : φ + ψ = p) (hmul : φ * ψ = -q) (hne : φ ≠ ψ) (hρ : 1 - p - q ≠ 0) (m : ℕ) :
    laH a b p q r m =
      (1 - p - q)⁻¹ •
        (r • (hybridPsi : HybridNumber K) +
          (φ - ψ)⁻¹ •
            ((phiVal a b p q r φ * φ ^ m) • hybridPsiRoot φ -
              (phiVal a b p q r ψ * ψ ^ m) • hybridPsiRoot ψ)) := by
  have hdiv :
      (1 - p - q) • laH a b p q r m - r • (hybridPsi : HybridNumber K) =
        (φ - ψ)⁻¹ •
          ((phiVal a b p q r φ * φ ^ m) • hybridPsiRoot φ -
            (phiVal a b p q r ψ * ψ ^ m) • hybridPsiRoot ψ) := by
    rw [← sub_mul_one_sub_mul_laH_eq a b p q r φ ψ hadd hmul m, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  have hmul_eq :
      (1 - p - q) • laH a b p q r m =
        r • (hybridPsi : HybridNumber K) +
          (φ - ψ)⁻¹ •
            ((phiVal a b p q r φ * φ ^ m) • hybridPsiRoot φ -
              (phiVal a b p q r ψ * ψ ^ m) • hybridPsiRoot ψ) :=
    (sub_eq_iff_eq_add.mp hdiv).trans (add_comm _ _)
  rw [← hmul_eq, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Real hybrid Binet formula for `Laℋ_m^{(r)}` under `p^2 + 4 q > 0` and `1 - p - q ≠ 0`. -/
theorem laH_binet_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) (m : ℕ) :
    laH a b (p : ℝ) (q : ℝ) (r : ℝ) m =
      (1 - (p : ℝ) - (q : ℝ))⁻¹ •
        ((r : ℝ) • (hybridPsi : HybridNumber ℝ) +
          (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))⁻¹ •
            ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
                psiOne (p : ℝ) (q : ℝ) ^ m) •
                hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) -
              (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
                psiTwo (p : ℝ) (q : ℝ) ^ m) •
                hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)))) :=
  laH_binet_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ m

/-- Complex hybrid Binet formula for `Laℋ_m^{(r)}` via `HybridNumber.map Complex.ofRealHom` under
`p^2 + 4 q ≠ 0` and `1 - p - q ≠ 0`. -/
theorem laH_binet_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0) (m : ℕ) :
    HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
      (1 - (p : ℂ) - (q : ℂ))⁻¹ •
        ((r : ℂ) • (hybridPsi : HybridNumber ℂ) +
          (ψ₁ - ψ₂)⁻¹ •
            ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ * ψ₁ ^ m) •
                hybridPsiRoot ψ₁ -
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ * ψ₂ ^ m) •
                hybridPsiRoot ψ₂)) := by
  have hne : ψ₁ ≠ ψ₂ := by
    intro heq
    apply hΔ
    have hsq : (ψ₁ - ψ₂) ^ 2 = (p : ℂ) ^ 2 + 4 * (q : ℂ) := by
      rw [← hadd, ← neg_eq_iff_eq_neg.mpr hmul]
      ring
    rw [← hsq, heq, sub_self, zero_pow two_ne_zero]
  have hmap :
      HybridNumber.map Complex.ofRealHom (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
        laH (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) m := by
    simpa [Complex.ofReal_intCast] using
      map_laH Complex.ofRealHom a b (p : ℝ) (q : ℝ) (r : ℝ) m
  rw [hmap]
  exact laH_binet_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul hne hρ m

/-- Hybrid Leonardo Binet formula (`a = b = p = q = r = 1`). -/
theorem laH_leonardo_binet (m : ℕ) :
    laH (1 : ℝ) 1 1 1 1 m =
      (2 / (psiOne 1 1 - psiTwo 1 1)) •
          ((psiOne 1 1 ^ (m + 1)) • hybridPsiRoot (psiOne 1 1) -
            (psiTwo 1 1 ^ (m + 1)) • hybridPsiRoot (psiTwo 1 1)) -
        hybridPsi := by
  have hbin := laH_binet_real (1 : ℝ) 1 1 1 1 (by norm_num) (by norm_num) m
  simp only [Int.cast_one, phiVal_leonardo_one, phiVal_leonardo_two, one_smul] at hbin
  rw [hbin]
  have h1 : (1 - (1 : ℝ) - 1)⁻¹ = -1 := by norm_num
  rw [h1]
  ext <;> simp only [HybridNumber.sub_re, HybridNumber.sub_imI, HybridNumber.sub_imEps,
    HybridNumber.sub_imH, HybridNumber.add_re, HybridNumber.add_imI, HybridNumber.add_imEps,
    HybridNumber.add_imH, HybridNumber.smul_re, HybridNumber.smul_imI, HybridNumber.smul_imEps,
    HybridNumber.smul_imH, re_hybridPsi, imI_hybridPsi, imEps_hybridPsi, imH_hybridPsi,
    re_hybridPsiRoot, imI_hybridPsiRoot, imEps_hybridPsiRoot, imH_hybridPsiRoot,
    smul_eq_mul, pow_succ', div_eq_mul_inv] <;> ring

end HybridBinet

/-! ### 2. Shifted Horadam sequence and hybrid character proposition -/

section CharacterProp

/-- Auxiliary shifted sequence `H_m = (1 - p - q) * L𝒜_m^{(r)} - r`, reducing `leonardoAlwyn` to
a homogeneous Horadam sequence over any commutative ring `R`. -/
def hScalarSeq {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) : R :=
  (1 - p - q) * leonardoAlwyn a b p q r m - r

/-- Definitional expansion of `hScalarSeq`. -/
theorem hScalarSeq_def {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    hScalarSeq a b p q r m = (1 - p - q) * leonardoAlwyn a b p q r m - r := by rfl

/-- Initial term `H_0 = (1 - p - q) * a - r` of `hScalarSeq`. -/
@[simp]
theorem hScalarSeq_zero {R : Type*} [CommRing R] (a b p q r : R) :
    hScalarSeq a b p q r 0 = (1 - p - q) * a - r := by
  simp [hScalarSeq_def]

/-- Initial term `H_1 = (1 - p - q) * b - r` of `hScalarSeq`. -/
@[simp]
theorem hScalarSeq_one {R : Type*} [CommRing R] (a b p q r : R) :
    hScalarSeq a b p q r 1 = (1 - p - q) * b - r := by
  simp [hScalarSeq_def]

/-- Homogeneous second-order recurrence `H_{m + 2} = p * H_{m + 1} + q * H_m`. -/
@[simp]
theorem hScalarSeq_add_two {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    hScalarSeq a b p q r (m + 2) =
      p * hScalarSeq a b p q r (m + 1) + q * hScalarSeq a b p q r m := by
  rw [hScalarSeq_def, hScalarSeq_def, hScalarSeq_def,
    one_sub_mul_leonardoAlwyn_sub_eq_horadam, one_sub_mul_leonardoAlwyn_sub_eq_horadam,
    one_sub_mul_leonardoAlwyn_sub_eq_horadam, LinearRecurrence.horadam_add_two]

/-- Binet formula `H_m = (Φ₁ φ^m - Φ₂ ψ^m) / (φ - ψ)` over any field `K` with distinct roots
`φ + ψ = p`, `φ * ψ = -q`, `φ ≠ ψ`. -/
theorem hScalarSeq_eq_binet {K : Type*} [Field K] (a b p q r φ ψ : K)
    (hadd : φ + ψ = p) (hmul : φ * ψ = -q) (hne : φ ≠ ψ) (m : ℕ) :
    hScalarSeq a b p q r m =
      (phiVal a b p q r φ * φ ^ m - phiVal a b p q r ψ * ψ ^ m) / (φ - ψ) := by
  rw [hScalarSeq_def, eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul m

/-- Division-free character identity over any commutative ring `R`:
`(1 - p - q)^2 * normSq (Laℋ_m^{(r)})` expressed as a quadratic polynomial in `H_m` and
`H_{m + 1}`. -/
theorem sq_mul_char_laH_eq {R : Type*} [CommRing R] (a b p q r : R) (m : ℕ) :
    (1 - p - q) ^ 2 * HybridNumber.normSq (laH a b p q r m) =
      2 * r * (1 - q - p * q) * hScalarSeq a b p q r m -
        2 * r * (p ^ 2 + p + q) * hScalarSeq a b p q r (m + 1) +
        (1 - p ^ 2 * q ^ 2) * hScalarSeq a b p q r m ^ 2 +
        (1 - 2 * p - (p ^ 2 + q) ^ 2) * hScalarSeq a b p q r (m + 1) ^ 2 -
        2 * q * (1 + p * q + p ^ 3) *
          hScalarSeq a b p q r (m + 1) * hScalarSeq a b p q r m -
        r ^ 2 := by
  set ρ : R := 1 - p - q
  set H₀ : R := hScalarSeq a b p q r m
  set H₁ : R := hScalarSeq a b p q r (m + 1)
  have hA0 : ρ * leonardoAlwyn a b p q r m = r + H₀ := by
    simp [ρ, H₀, hScalarSeq_def]
  have hA1 : ρ * leonardoAlwyn a b p q r (m + 1) = r + H₁ := by
    simp [ρ, H₁, hScalarSeq_def]
  have hA2 : ρ * leonardoAlwyn a b p q r (m + 2) = r + (p * H₁ + q * H₀) := by
    have h2 : hScalarSeq a b p q r (m + 2) = p * H₁ + q * H₀ := hScalarSeq_add_two a b p q r m
    rw [hScalarSeq_def] at h2
    linear_combination h2
  have hA3 : ρ * leonardoAlwyn a b p q r (m + 3) =
      r + ((p ^ 2 + q) * H₁ + p * q * H₀) := by
    have h2 : hScalarSeq a b p q r (m + 2) = p * H₁ + q * H₀ := hScalarSeq_add_two a b p q r m
    have h3 : hScalarSeq a b p q r (m + 3) =
        p * hScalarSeq a b p q r (m + 2) + q * H₁ := hScalarSeq_add_two a b p q r (m + 1)
    rw [h2] at h3
    rw [hScalarSeq_def] at h3
    linear_combination h3
  rw [HybridNumber.normSq_def]
  simp only [re_laH, imI_laH, imEps_laH, imH_laH]
  calc
    ρ ^ 2 *
        (leonardoAlwyn a b p q r m ^ 2 +
          leonardoAlwyn a b p q r (m + 1) ^ 2 -
          2 * leonardoAlwyn a b p q r (m + 1) * leonardoAlwyn a b p q r (m + 2) -
          leonardoAlwyn a b p q r (m + 3) ^ 2)
        = (ρ * leonardoAlwyn a b p q r m) ^ 2 +
            (ρ * leonardoAlwyn a b p q r (m + 1)) ^ 2 -
            2 * (ρ * leonardoAlwyn a b p q r (m + 1)) * (ρ * leonardoAlwyn a b p q r (m + 2)) -
            (ρ * leonardoAlwyn a b p q r (m + 3)) ^ 2 := by ring
    _ = (r + H₀) ^ 2 + (r + H₁) ^ 2 -
          2 * (r + H₁) * (r + (p * H₁ + q * H₀)) -
          (r + ((p ^ 2 + q) * H₁ + p * q * H₀)) ^ 2 := by
        rw [hA0, hA1, hA2, hA3]
    _ = 2 * r * (1 - q - p * q) * H₀ - 2 * r * (p ^ 2 + p + q) * H₁ +
          (1 - p ^ 2 * q ^ 2) * H₀ ^ 2 +
          (1 - 2 * p - (p ^ 2 + q) ^ 2) * H₁ ^ 2 -
          2 * q * (1 + p * q + p ^ 3) * H₁ * H₀ - r ^ 2 := by ring

/-- Hybrid character proposition over `ℝ` with `ρ = 1 - p - q` and
`H_m = (Φ₁ ψ₁^m - Φ₂ ψ₂^m) / (ψ₁ - ψ₂)`. -/
theorem char_laH_eq (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) (m : ℕ) :
    let ρ : ℝ := 1 - (p : ℝ) - (q : ℝ)
    let H : ℕ → ℝ := fun k ↦
      (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
          psiOne (p : ℝ) (q : ℝ) ^ k -
        phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
          psiTwo (p : ℝ) (q : ℝ) ^ k) /
        (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))
    HybridNumber.normSq (laH a b (p : ℝ) (q : ℝ) (r : ℝ) m) =
      (1 / ρ ^ 2) *
        (2 * (r : ℝ) * (1 - (q : ℝ) - (p : ℝ) * (q : ℝ)) * H m -
          2 * (r : ℝ) * ((p : ℝ) ^ 2 + (p : ℝ) + (q : ℝ)) * H (m + 1) +
          (1 - (p : ℝ) ^ 2 * (q : ℝ) ^ 2) * H m ^ 2 +
          (1 - 2 * (p : ℝ) - ((p : ℝ) ^ 2 + (q : ℝ)) ^ 2) * H (m + 1) ^ 2 -
          2 * (q : ℝ) * (1 + (p : ℝ) * (q : ℝ) + (p : ℝ) ^ 3) * H (m + 1) * H m -
          (r : ℝ) ^ 2) := by
  intro ρ H
  have hHm : hScalarSeq a b (p : ℝ) (q : ℝ) (r : ℝ) m = H m :=
    hScalarSeq_eq_binet a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
      (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
      (psiOne_ne_psiTwo hΔ) m
  have hHm1 : hScalarSeq a b (p : ℝ) (q : ℝ) (r : ℝ) (m + 1) = H (m + 1) :=
    hScalarSeq_eq_binet a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
      (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
      (psiOne_ne_psiTwo hΔ) (m + 1)
  have hsq := sq_mul_char_laH_eq a b (p : ℝ) (q : ℝ) (r : ℝ) m
  rw [hHm, hHm1] at hsq
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hρ2]
  exact hsq.symm

end CharacterProp

end Papers.arxiv_2405_13074
