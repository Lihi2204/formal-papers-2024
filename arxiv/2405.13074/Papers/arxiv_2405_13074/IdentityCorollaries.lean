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

public import Papers.arxiv_2405_13074.Identities

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Leonardo-Alwyn Hybrid Numbers: Catalan, Cassini, d'Ocagne, and Errata

This module formalizes the Catalan, Cassini, and d'Ocagne corollaries and Section 2 errata
disproofs from Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid
numbers* (`arXiv:2405.13074v1`), building on `Papers.arxiv_2405_13074.Identities`:

1. **Catalan, Cassini, and d'Ocagne corollaries**: homogeneous Catalan identity
   `hHybrid_catalan_field` and sharp repaired field, real (`p^2 + 4q > 0`), and complex
   (`p^2 + 4q ≠ 0`) identities `laH_catalan_*`, `laH_cassini_*`, and `laH_docagne_*`.
2. **Section 2 errata disproofs**: counterexamples on the Leonardo specialization
   `a = b = p = q = r = 1` disproving the printed Vajda formula `erratum_vajda_t2_printed_ne`
   (together with `erratum_vajda_t2_missing_delta_ne` and `erratum_vajda_t2_reversed_comm_ne`)
   and the printed swapped-commutator Catalan, Cassini, and d'Ocagne identities
   (`erratum_catalan_c1_printed_ne`, `erratum_cassini_c2_printed_ne`, and
   `erratum_docagne_c3_printed_ne`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Catalan, Cassini, and d'Ocagne corollaries -/

section Corollaries

private lemma sub_smul_hHybridSeq {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ : K)
    (Ψ₁ Ψ₂ : HybridNumber K) (hne : ψ₁ ≠ ψ₂) (n : ℕ) :
    (ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n =
      (Φ₁ * ψ₁ ^ n) • Ψ₁ - (Φ₂ * ψ₂ ^ n) • Ψ₂ := by
  rw [hHybridSeq_def, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private lemma ne_of_add_mul_disc {K : Type*} [Field K] {ψ₁ ψ₂ p q : K}
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hΔ : p ^ 2 + 4 * q ≠ 0) :
    ψ₁ ≠ ψ₂ := by
  intro heq
  apply hΔ
  have hsq : (ψ₁ - ψ₂) ^ 2 = p ^ 2 + 4 * q := by
    rw [← hadd, ← neg_eq_iff_eq_neg.mpr hmul]
    ring
  rw [← hsq, heq, sub_self, zero_pow two_ne_zero]

private lemma scaled_vajda_diff {K : Type*} [Field K] (ρ r : K)
    (Ψ H₁ H₂ H₃ H₄ : HybridNumber K) :
    (ρ⁻¹ • (r • Ψ + H₁)) * (ρ⁻¹ • (r • Ψ + H₂)) -
        (ρ⁻¹ • (r • Ψ + H₃)) * (ρ⁻¹ • (r • Ψ + H₄)) =
      (ρ ^ 2)⁻¹ • ((H₁ * H₂ - H₃ * H₄) + r • (Ψ * (H₂ - H₄) - (H₃ - H₁) * Ψ)) := by
  ext <;> simp <;> ring

/-- **Homogeneous Catalan identity for `\mathcal{H}_n`** over an arbitrary field `K` (`u ≤ n`). -/
theorem hHybrid_catalan_field {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ q : K)
    (Ψ₁ Ψ₂ : HybridNumber K) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    {n u : ℕ} (hu : u ≤ n) :
    hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u) * hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n - u) -
        hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n ^ 2 =
      ((ψ₁ - ψ₂) ^ 2)⁻¹ •
        ((Φ₁ * Φ₂ * (-q) ^ (n - u) * (ψ₁ ^ u - ψ₂ ^ u)) •
          (ψ₂ ^ u • (Ψ₂ * Ψ₁) - ψ₁ ^ u • (Ψ₁ * Ψ₂))) := by
  have hΔ2 : (ψ₁ - ψ₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  apply smul_right_injective (HybridNumber K) hΔ2
  dsimp only
  have hL :
      (ψ₁ - ψ₂) ^ 2 •
          (hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u) *
              hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n - u) -
            hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n ^ 2) =
        ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u)) *
            ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n - u)) -
          ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n) ^ 2 := by
    rw [sq, sq, sq]
    ext <;> simp <;> ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  have hm : m + u - u = m := Nat.add_sub_cancel m u
  rw [hL, hm, sub_smul_hHybridSeq _ _ _ _ _ _ hne (m + u + u),
    sub_smul_hHybridSeq _ _ _ _ _ _ hne m,
    sub_smul_hHybridSeq _ _ _ _ _ _ hne (m + u),
    smul_smul, mul_inv_cancel₀ hΔ2, one_smul, ← hmul, mul_pow, sq]
  ext <;> simp [pow_add] <;> ring

/-- **Sharp repaired Catalan identity for `Laℋ_n^{(r)}` (Eq. `c1`) over an arbitrary field `K`**
(`u ≤ n`). -/
theorem laH_catalan_field {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    (hρ : 1 - p - q ≠ 0) {n u : ℕ} (hu : u ≤ n) :
    laH a b p q r (n + u) * laH a b p q r (n - u) - laH a b p q r n ^ 2 =
      ((1 - p - q) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal a b p q r ψ₁ * phiVal a b p q r ψ₂ * (-q) ^ (n - u) *
              (ψ₁ ^ u - ψ₂ ^ u)) •
            (ψ₂ ^ u • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₁ ^ u • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          r • ((hybridPsi : HybridNumber K) *
              hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n - u) u -
            hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n u *
              (hybridPsi : HybridNumber K))) := by
  rw [sq, laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ (n + u),
    laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ (n - u),
    laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ n,
    scaled_vajda_diff, ← sq,
    hHybrid_catalan_field _ _ _ _ q _ _ hmul hne hu,
    hHybridDiff_def, hHybridDiff_def, Nat.sub_add_cancel hu]

/-- **Sharp repaired real Catalan identity for `Laℋ_n^{(r)}` (Eq. `c1`)** (`u ≤ n`). -/
theorem laH_catalan_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0)
    {n u : ℕ} (hu : u ≤ n) :
    laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u) * laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n - u) -
        laH a b (p : ℝ) (q : ℝ) (r : ℝ) n ^ 2 =
      ((1 - (p : ℝ) - (q : ℝ)) ^ 2)⁻¹ •
        (((psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ)) ^ 2)⁻¹ •
          ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
              phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
              (-(q : ℝ)) ^ (n - u) *
              (psiOne (p : ℝ) (q : ℝ) ^ u - psiTwo (p : ℝ) (q : ℝ) ^ u)) •
            (psiTwo (p : ℝ) (q : ℝ) ^ u •
                (hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) -
              psiOne (p : ℝ) (q : ℝ) ^ u •
                (hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) +
          (r : ℝ) • ((hybridPsi : HybridNumber ℝ) *
              hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) (n - u) u -
            hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) n u *
              (hybridPsi : HybridNumber ℝ))) := by
  rw [funext (hHybridReal_def a b (p : ℝ) (q : ℝ) (r : ℝ))]
  exact laH_catalan_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ hu

/-- **Sharp repaired complex Catalan identity for `Laℋ_n^{(r)}` (Eq. `c1`)** (`u ≤ n`). -/
theorem laH_catalan_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0)
    {n u : ℕ} (hu : u ≤ n) :
    HybridNumber.map Complex.ofRealHom
        (laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u) *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n - u) -
          laH a b (p : ℝ) (q : ℝ) (r : ℝ) n ^ 2) =
      ((1 - (p : ℂ) - (q : ℂ)) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ *
              phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ *
              (-(q : ℂ)) ^ (n - u) * (ψ₁ ^ u - ψ₂ ^ u)) •
            (ψ₂ ^ u • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₁ ^ u • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          (r : ℂ) • ((hybridPsi : HybridNumber ℂ) *
              hHybridDiff (hHybridSeq
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n - u) u -
            hHybridDiff (hHybridSeq
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n u *
              (hybridPsi : HybridNumber ℂ))) := by
  simp only [map_sub, map_mul, map_pow, map_laH]
  exact laH_catalan_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul
    (ne_of_add_mul_disc hadd hmul hΔ) hρ hu

/-- **Sharp repaired Cassini identity for `Laℋ_n^{(r)}` (Eq. `c2`) over an arbitrary field `K`**
(`1 ≤ n`). -/
theorem laH_cassini_field {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    (hρ : 1 - p - q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    laH a b p q r (n + 1) * laH a b p q r (n - 1) - laH a b p q r n ^ 2 =
      ((1 - p - q) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal a b p q r ψ₁ * phiVal a b p q r ψ₂ * (-q) ^ (n - 1) * (ψ₁ - ψ₂)) •
            (ψ₂ • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₁ • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          r • ((hybridPsi : HybridNumber K) *
              hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n - 1) 1 -
            hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n 1 *
              (hybridPsi : HybridNumber K))) := by
  simpa only [pow_one] using laH_catalan_field a b p q r ψ₁ ψ₂ hadd hmul hne hρ hn

/-- **Sharp repaired real Cassini identity for `Laℋ_n^{(r)}` (Eq. `c2`)** (`1 ≤ n`). -/
theorem laH_cassini_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + 1) * laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n - 1) -
        laH a b (p : ℝ) (q : ℝ) (r : ℝ) n ^ 2 =
      ((1 - (p : ℝ) - (q : ℝ)) ^ 2)⁻¹ •
        (((psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ)) ^ 2)⁻¹ •
          ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
              phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
              (-(q : ℝ)) ^ (n - 1) *
              (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))) •
            (psiTwo (p : ℝ) (q : ℝ) •
                (hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) -
              psiOne (p : ℝ) (q : ℝ) •
                (hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) +
          (r : ℝ) • ((hybridPsi : HybridNumber ℝ) *
              hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) (n - 1) 1 -
            hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) n 1 *
              (hybridPsi : HybridNumber ℝ))) := by
  rw [funext (hHybridReal_def a b (p : ℝ) (q : ℝ) (r : ℝ))]
  exact laH_cassini_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ hn

/-- **Sharp repaired complex Cassini identity for `Laℋ_n^{(r)}` (Eq. `c2`)** (`1 ≤ n`). -/
theorem laH_cassini_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    HybridNumber.map Complex.ofRealHom
        (laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + 1) *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n - 1) -
          laH a b (p : ℝ) (q : ℝ) (r : ℝ) n ^ 2) =
      ((1 - (p : ℂ) - (q : ℂ)) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ *
              phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ *
              (-(q : ℂ)) ^ (n - 1) * (ψ₁ - ψ₂)) •
            (ψ₂ • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₁ • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          (r : ℂ) • ((hybridPsi : HybridNumber ℂ) *
              hHybridDiff (hHybridSeq
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n - 1) 1 -
            hHybridDiff (hHybridSeq
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n 1 *
              (hybridPsi : HybridNumber ℂ))) := by
  simp only [map_sub, map_mul, map_pow, map_laH]
  exact laH_cassini_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul
    (ne_of_add_mul_disc hadd hmul hΔ) hρ hn

/-- **Sharp repaired d'Ocagne identity for `Laℋ_n^{(r)}` (Eq. `c3`) over an arbitrary field `K`**
(`n ≤ m`). -/
theorem laH_docagne_field {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    (hρ : 1 - p - q ≠ 0) {n m : ℕ} (hnm : n ≤ m) :
    laH a b p q r (n + 1) * laH a b p q r m - laH a b p q r n * laH a b p q r (m + 1) =
      ((1 - p - q) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal a b p q r ψ₁ * phiVal a b p q r ψ₂ * (-q) ^ n * (ψ₁ - ψ₂)) •
            (ψ₁ ^ (m - n) • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₂ ^ (m - n) • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          r • ((hybridPsi : HybridNumber K) *
              hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) m 1 -
            hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n 1 *
              (hybridPsi : HybridNumber K))) := by
  have h := laH_vajda_field a b p q r ψ₁ ψ₂ hadd hmul hne hρ n 1 (m - n)
  have hm1 : n + (m - n) = m := Nat.add_sub_cancel' hnm
  have hm2 : n + 1 + (m - n) = m + 1 := by omega
  simpa only [hm1, hm2, pow_one] using h

/-- **Sharp repaired real d'Ocagne identity for `Laℋ_n^{(r)}` (Eq. `c3`)** (`n ≤ m`). -/
theorem laH_docagne_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0)
    {n m : ℕ} (hnm : n ≤ m) :
    laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + 1) * laH a b (p : ℝ) (q : ℝ) (r : ℝ) m -
        laH a b (p : ℝ) (q : ℝ) (r : ℝ) n * laH a b (p : ℝ) (q : ℝ) (r : ℝ) (m + 1) =
      ((1 - (p : ℝ) - (q : ℝ)) ^ 2)⁻¹ •
        (((psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ)) ^ 2)⁻¹ •
          ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
              phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
              (-(q : ℝ)) ^ n *
              (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))) •
            (psiOne (p : ℝ) (q : ℝ) ^ (m - n) •
                (hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) -
              psiTwo (p : ℝ) (q : ℝ) ^ (m - n) •
                (hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) +
          (r : ℝ) • ((hybridPsi : HybridNumber ℝ) *
              hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) m 1 -
            hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) n 1 *
              (hybridPsi : HybridNumber ℝ))) := by
  rw [funext (hHybridReal_def a b (p : ℝ) (q : ℝ) (r : ℝ))]
  exact laH_docagne_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ hnm

/-- **Sharp repaired complex d'Ocagne identity for `Laℋ_n^{(r)}` (Eq. `c3`)** (`n ≤ m`). -/
theorem laH_docagne_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0)
    {n m : ℕ} (hnm : n ≤ m) :
    HybridNumber.map Complex.ofRealHom
        (laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + 1) *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) m -
          laH a b (p : ℝ) (q : ℝ) (r : ℝ) n *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) (m + 1)) =
      ((1 - (p : ℂ) - (q : ℂ)) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ *
              phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ *
              (-(q : ℂ)) ^ n * (ψ₁ - ψ₂)) •
            (ψ₁ ^ (m - n) • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₂ ^ (m - n) • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          (r : ℂ) • ((hybridPsi : HybridNumber ℂ) *
              hHybridDiff (hHybridSeq
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) m 1 -
            hHybridDiff (hHybridSeq
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n 1 *
              (hybridPsi : HybridNumber ℂ))) := by
  simp only [map_sub, map_mul, map_laH]
  exact laH_docagne_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul
    (ne_of_add_mul_disc hadd hmul hΔ) hρ hnm

end Corollaries

/-! ### 2. Section 2 errata disproofs on the Leonardo specialization (`a = b = p = q = r = 1`) -/

section ErrataDisproofs

private lemma hHybridReal_leonardo_eq (m : ℕ) :
    hHybridReal 1 1 1 1 1 m = -(laH (1 : ℝ) 1 1 1 1 m) - hybridPsi := by
  have hm := laH_eq_add_hHybridReal 1 1 1 1 1 (by norm_num) m
  have h1 : (1 - (1 : ℝ) - 1) = -1 := by norm_num
  rw [h1, neg_one_smul, one_smul] at hm
  rw [eq_sub_iff_add_eq, add_comm, ← hm]

private lemma laH_leonardo_diff_eq (m u : ℕ) :
    hHybridDiff (hHybridReal 1 1 1 1 1) m u =
      laH (1 : ℝ) 1 1 1 1 (m + u) - laH (1 : ℝ) 1 1 1 1 m := by
  rw [hHybridDiff_def, hHybridReal_leonardo_eq m, hHybridReal_leonardo_eq (m + u)]
  abel

private lemma leonardo_laH_zero : laH (1 : ℝ) 1 1 1 1 0 = ⟨1, 1, 3, 5⟩ := by
  rw [laH_zero_eq]; ext <;> simp <;> norm_num

private lemma leonardo_laH_one : laH (1 : ℝ) 1 1 1 1 1 = ⟨1, 3, 5, 9⟩ := by
  rw [laH_one_eq]; ext <;> simp <;> norm_num

private lemma leonardo_laH_two : laH (1 : ℝ) 1 1 1 1 2 = ⟨3, 5, 9, 15⟩ := by
  change laH (1 : ℝ) 1 1 1 1 (0 + 2) = ⟨3, 5, 9, 15⟩
  rw [laH_add_two, leonardo_laH_one, leonardo_laH_zero]
  ext <;> simp <;> norm_num

private lemma leonardo_laH_three : laH (1 : ℝ) 1 1 1 1 3 = ⟨5, 9, 15, 25⟩ := by
  change laH (1 : ℝ) 1 1 1 1 (1 + 2) = ⟨5, 9, 15, 25⟩
  rw [laH_add_two, leonardo_laH_two, leonardo_laH_one]
  ext <;> simp <;> norm_num

private lemma hHybridReal_leonardo_one : hHybridReal 1 1 1 1 1 1 = ⟨-2, -4, -6, -10⟩ := by
  rw [hHybridReal_leonardo_eq, leonardo_laH_one]; ext <;> simp <;> norm_num

private lemma hHybridReal_leonardo_two : hHybridReal 1 1 1 1 1 2 = ⟨-4, -6, -10, -16⟩ := by
  rw [hHybridReal_leonardo_eq, leonardo_laH_two]; ext <;> simp <;> norm_num

private lemma hHybridReal_leonardo_three : hHybridReal 1 1 1 1 1 3 = ⟨-6, -10, -16, -26⟩ := by
  rw [hHybridReal_leonardo_eq, leonardo_laH_three]; ext <;> simp <;> norm_num

private lemma vajda_leonardo_homog_term :
    (phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
        (-(1 : ℝ)) ^ 1 * (psiOne 1 1 ^ 1 - psiTwo 1 1 ^ 1)) •
      (psiOne 1 1 ^ 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
        psiTwo 1 1 ^ 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1))) =
      (5 : ℝ) •
        (hHybridReal 1 1 1 1 1 2 * hHybridReal 1 1 1 1 1 2 -
          hHybridReal 1 1 1 1 1 1 * hHybridReal 1 1 1 1 1 3) := by
  have hvajda := hHybrid_vajda_real 1 1 1 1 1 (by norm_num) 1 1 1
  have hΔsq : (psiOne 1 1 - psiTwo 1 1) ^ 2 = 5 := by
    rw [psiOne_sub_psiTwo]; norm_num
  simp only [Int.cast_one, hΔsq, show (1 + 1 : ℕ) = 2 by rfl,
    show (1 + 1 + 1 : ℕ) = 3 by rfl] at hvajda
  have hv := congrArg ((5 : ℝ) • ·) hvajda
  rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at hv
  exact hv.symm

/-- Disproof of the printed Eq. (`t2`) (`Alwyn.tex:308–314`) on the Leonardo specialization
`a = b = p = q = r = 1`, `n = u = v = 1`: omitting `1 / Δ^2` and swapping the commutator indices
yields a real part of `-6` (vs `6`) and an `h`-component of `92` (vs `20`). -/
theorem erratum_vajda_t2_printed_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 (1 + 1) -
        laH (1 : ℝ) 1 1 1 1 1 * laH (1 : ℝ) 1 1 1 1 (1 + 1 + 1) ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
            (-(1 : ℝ)) ^ 1 * (psiOne 1 1 ^ 1 - psiTwo 1 1 ^ 1)) •
          (psiOne 1 1 ^ 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
            psiTwo 1 1 ^ 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) * hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) (1 + 1) 1 * (hybridPsi : HybridNumber ℝ))) := by
  intro heq
  have hK1 : hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 = ⟨2, 2, 4, 6⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_two, leonardo_laH_one]; ext <;> simp <;> norm_num
  have hK2 : hHybridDiff (hHybridReal 1 1 1 1 1) 2 1 = ⟨2, 4, 6, 10⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_three, leonardo_laH_two]; ext <;> simp <;> norm_num
  rw [vajda_leonardo_homog_term, show (1 + 1 : ℕ) = 2 by rfl,
    show (1 + 1 + 1 : ℕ) = 3 by rfl, leonardo_laH_two, leonardo_laH_one, leonardo_laH_three,
    hHybridReal_leonardo_two, hHybridReal_leonardo_one, hHybridReal_leonardo_three,
    hK1, hK2] at heq
  have hre := congrArg HybridNumber.re heq
  simp only [HybridNumber.smul_re, HybridNumber.add_re, HybridNumber.sub_re,
    HybridNumber.mul_re, re_hybridPsi, imI_hybridPsi, imEps_hybridPsi, imH_hybridPsi,
    smul_eq_mul] at hre
  norm_num at hre

/-- Even with the commutator order fixed (`Ψ * \mathcal{K}_{n + v}(u) - \mathcal{K}_n(u) * Ψ`),
omitting the `1 / Δ^2` factor in Eq. (`t2`) (`Alwyn.tex:310`) still fails at `n = u = v = 1`
(giving `h`-component `100` vs `20`). -/
theorem erratum_vajda_t2_missing_delta_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 (1 + 1) -
        laH (1 : ℝ) 1 1 1 1 1 * laH (1 : ℝ) 1 1 1 1 (1 + 1 + 1) ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
            (-(1 : ℝ)) ^ 1 * (psiOne 1 1 ^ 1 - psiTwo 1 1 ^ 1)) •
          (psiOne 1 1 ^ 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
            psiTwo 1 1 ^ 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) *
              hHybridDiff (hHybridReal 1 1 1 1 1) (1 + 1) 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 * (hybridPsi : HybridNumber ℝ))) := by
  intro heq
  have hK1 : hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 = ⟨2, 2, 4, 6⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_two, leonardo_laH_one]; ext <;> simp <;> norm_num
  have hK2 : hHybridDiff (hHybridReal 1 1 1 1 1) 2 1 = ⟨2, 4, 6, 10⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_three, leonardo_laH_two]; ext <;> simp <;> norm_num
  rw [vajda_leonardo_homog_term, show (1 + 1 : ℕ) = 2 by rfl,
    show (1 + 1 + 1 : ℕ) = 3 by rfl, leonardo_laH_two, leonardo_laH_one, leonardo_laH_three,
    hHybridReal_leonardo_two, hHybridReal_leonardo_one, hHybridReal_leonardo_three,
    hK1, hK2] at heq
  have himH := congrArg HybridNumber.imH heq
  simp only [HybridNumber.smul_imH, HybridNumber.add_imH, HybridNumber.sub_imH,
    HybridNumber.mul_imH, re_hybridPsi, imI_hybridPsi, imEps_hybridPsi, imH_hybridPsi,
    smul_eq_mul] at himH
  norm_num at himH

/-- Even with `1 / Δ^2` restored (`Alwyn.tex:332`), the swapped commutator
`Ψ * \mathcal{K}_n(u) - \mathcal{K}_{n + v}(u) * Ψ` in Eq. (`t2`) (`Alwyn.tex:311`) still
fails at `n = u = v = 1` (giving real part `-6` vs `6`). -/
theorem erratum_vajda_t2_reversed_comm_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 (1 + 1) -
        laH (1 : ℝ) 1 1 1 1 1 * laH (1 : ℝ) 1 1 1 1 (1 + 1 + 1) ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        (((psiOne 1 1 - psiTwo 1 1) ^ 2)⁻¹ •
          ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
              (-(1 : ℝ)) ^ 1 * (psiOne 1 1 ^ 1 - psiTwo 1 1 ^ 1)) •
            (psiOne 1 1 ^ 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
              psiTwo 1 1 ^ 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1)))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) * hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) (1 + 1) 1 * (hybridPsi : HybridNumber ℝ))) := by
  have htrue := laH_vajda_real 1 1 1 1 1 (by norm_num) (by norm_num) 1 1 1
  simp only [Int.cast_one] at htrue
  intro heq
  rw [htrue] at heq
  have hK1 : hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 = ⟨2, 2, 4, 6⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_two, leonardo_laH_one]; ext <;> simp <;> norm_num
  have hK2 : hHybridDiff (hHybridReal 1 1 1 1 1) 2 1 = ⟨2, 4, 6, 10⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_three, leonardo_laH_two]; ext <;> simp <;> norm_num
  have hre := congrArg HybridNumber.re heq
  simp only [show (1 + 1 : ℕ) = 2 by rfl, hK1, hK2, HybridNumber.smul_re,
    HybridNumber.add_re, HybridNumber.sub_re, HybridNumber.mul_re, re_hybridPsi,
    imI_hybridPsi, imEps_hybridPsi, imH_hybridPsi, smul_eq_mul] at hre
  norm_num at hre

/-- Disproof of the printed Catalan identity Eq. (`c1`) (`Alwyn.tex:351`) on the Leonardo
specialization `a = b = p = q = r = 1`, `n = u = 1`. -/
theorem erratum_catalan_c1_printed_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 (1 - 1) -
        laH (1 : ℝ) 1 1 1 1 1 ^ 2 ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        (((psiOne 1 1 - psiTwo 1 1) ^ 2)⁻¹ •
          ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
              (-(1 : ℝ)) ^ (1 - 1) * (psiOne 1 1 ^ 1 - psiTwo 1 1 ^ 1)) •
            (psiTwo 1 1 ^ 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
              psiOne 1 1 ^ 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1)))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) * hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) (1 - 1) 1 * (hybridPsi : HybridNumber ℝ))) := by
  have htrue := laH_catalan_real 1 1 1 1 1 (by norm_num) (by norm_num) (le_refl 1)
  simp only [Int.cast_one] at htrue
  intro heq
  rw [htrue] at heq
  have hK0 : hHybridDiff (hHybridReal 1 1 1 1 1) 0 1 = ⟨0, 2, 2, 4⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_one, leonardo_laH_zero]; ext <;> simp <;> norm_num
  have hK1 : hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 = ⟨2, 2, 4, 6⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_two, leonardo_laH_one]; ext <;> simp <;> norm_num
  have hre := congrArg HybridNumber.re heq
  simp only [Nat.sub_self, hK0, hK1, HybridNumber.smul_re, HybridNumber.add_re,
    HybridNumber.sub_re, HybridNumber.mul_re, re_hybridPsi, imI_hybridPsi, imEps_hybridPsi,
    imH_hybridPsi, smul_eq_mul] at hre
  norm_num at hre

/-- Disproof of the printed Cassini identity Eq. (`c2`) (`Alwyn.tex:364`) on the Leonardo
specialization `a = b = p = q = r = 1`, `n = 1`. -/
theorem erratum_cassini_c2_printed_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 (1 - 1) -
        laH (1 : ℝ) 1 1 1 1 1 ^ 2 ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        (((psiOne 1 1 - psiTwo 1 1) ^ 2)⁻¹ •
          ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
              (-(1 : ℝ)) ^ (1 - 1) * (psiOne 1 1 - psiTwo 1 1)) •
            (psiTwo 1 1 • (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
              psiOne 1 1 • (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1)))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) * hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) (1 - 1) 1 * (hybridPsi : HybridNumber ℝ))) := by
  simpa only [pow_one] using erratum_catalan_c1_printed_ne

/-- Disproof of the printed d'Ocagne identity Eq. (`c3`) (`Alwyn.tex:377`) on the Leonardo
specialization `a = b = p = q = r = 1`, `n = 1`, `m = 2`. -/
theorem erratum_docagne_c3_printed_ne :
    laH (1 : ℝ) 1 1 1 1 (1 + 1) * laH (1 : ℝ) 1 1 1 1 2 -
        laH (1 : ℝ) 1 1 1 1 1 * laH (1 : ℝ) 1 1 1 1 (2 + 1) ≠
      ((1 - (1 : ℝ) - 1) ^ 2)⁻¹ •
        (((psiOne 1 1 - psiTwo 1 1) ^ 2)⁻¹ •
          ((phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) * phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) *
              (-(1 : ℝ)) ^ 1 * (psiOne 1 1 - psiTwo 1 1)) •
            (psiOne 1 1 ^ (2 - 1) •
                (hybridPsiRoot (psiTwo 1 1) * hybridPsiRoot (psiOne 1 1)) -
              psiTwo 1 1 ^ (2 - 1) •
                (hybridPsiRoot (psiOne 1 1) * hybridPsiRoot (psiTwo 1 1)))) +
          (1 : ℝ) • ((hybridPsi : HybridNumber ℝ) * hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 -
            hHybridDiff (hHybridReal 1 1 1 1 1) 2 1 * (hybridPsi : HybridNumber ℝ))) := by
  have htrue := laH_docagne_real 1 1 1 1 1 (by norm_num) (by norm_num) (by decide : 1 ≤ 2)
  simp only [Int.cast_one] at htrue
  intro heq
  rw [htrue] at heq
  have hK1 : hHybridDiff (hHybridReal 1 1 1 1 1) 1 1 = ⟨2, 2, 4, 6⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_two, leonardo_laH_one]; ext <;> simp <;> norm_num
  have hK2 : hHybridDiff (hHybridReal 1 1 1 1 1) 2 1 = ⟨2, 4, 6, 10⟩ := by
    rw [laH_leonardo_diff_eq, leonardo_laH_three, leonardo_laH_two]; ext <;> simp <;> norm_num
  have hre := congrArg HybridNumber.re heq
  simp only [hK1, hK2, pow_one, HybridNumber.smul_re, HybridNumber.add_re,
    HybridNumber.sub_re, HybridNumber.mul_re, re_hybridPsi, imI_hybridPsi, imEps_hybridPsi,
    imH_hybridPsi, smul_eq_mul] at hre
  norm_num at hre

end ErrataDisproofs

end Papers.arxiv_2405_13074
