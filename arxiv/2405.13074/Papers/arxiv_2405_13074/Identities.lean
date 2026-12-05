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

import Mathlib.Tactic.Ring

/-!
# Generalized Leonardo-Alwyn Hybrid Numbers: Binet Sequence, Difference Operator, and Vajda

This module formalizes the homogeneous hybrid Binet sequence `\mathcal{H}_n`, the difference
operator `\mathcal{K}_n(u)`, and Vajda's identities from Section 2 of Gamaliel Cerda-Morales,
*Introduction to generalized Leonardo-Alwyn hybrid numbers* (`arXiv:2405.13074v1`):

1. **Homogeneous hybrid Binet sequence and difference operator (`hHybridSeq`, `hHybridReal`,
   `hHybridDiff`)**: second-order recurrence `hHybridSeq_add_two` and `hHybridReal_add_two`,
   affine Binet bridges `laH_eq_add_hHybridField`, `laH_eq_inv_smul_add_hHybridField`, and
   `laH_eq_add_hHybridReal`, and exact characterization of noncommutativity
   `hybridPsiRoot_mul_comm_ne_iff` (`hybridPsiRoot_mul_comm_ne`).
2. **Vajda's identities (`hHybrid_vajda_field`, `laH_vajda_field`)**: homogeneous identity over
   arbitrary fields, `ℝ` (`p^2 + 4q > 0`), and `ℂ` (`p^2 + 4q ≠ 0`), together with the sharp
   repaired Vajda identity for `Laℋ_n^{(r)}` over fields, `ℝ`, and `ℂ` (`laH_vajda_field`,
   `laH_vajda_real`, `laH_vajda_complex`).

Catalan, Cassini, and d'Ocagne corollaries and Section 2 errata disproofs appear in
`Papers.arxiv_2405_13074.IdentityCorollaries`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Homogeneous hybrid Binet sequence and difference operator -/

section HomogeneousHybrid

/-- The homogeneous hybrid Binet sequence
`\mathcal{H}_n = (ψ₁ - ψ₂)⁻¹ • ((Φ₁ * ψ₁ ^ n) • Ψ₁ - (Φ₂ * ψ₂ ^ n) • Ψ₂)` over a field `K`. -/
def hHybridSeq {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ : K) (Ψ₁ Ψ₂ : HybridNumber K)
    (n : ℕ) : HybridNumber K :=
  (ψ₁ - ψ₂)⁻¹ • ((Φ₁ * ψ₁ ^ n) • Ψ₁ - (Φ₂ * ψ₂ ^ n) • Ψ₂)

/-- Definitional unfolding of `hHybridSeq`. -/
theorem hHybridSeq_def {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ : K) (Ψ₁ Ψ₂ : HybridNumber K)
    (n : ℕ) :
    hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n =
      (ψ₁ - ψ₂)⁻¹ • ((Φ₁ * ψ₁ ^ n) • Ψ₁ - (Φ₂ * ψ₂ ^ n) • Ψ₂) := by rfl

private lemma sub_smul_hHybridSeq {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ : K)
    (Ψ₁ Ψ₂ : HybridNumber K) (hne : ψ₁ ≠ ψ₂) (n : ℕ) :
    (ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n =
      (Φ₁ * ψ₁ ^ n) • Ψ₁ - (Φ₂ * ψ₂ ^ n) • Ψ₂ := by
  rw [hHybridSeq_def, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_smul]

private lemma quad_root_left {K : Type*} [CommRing K] {ψ₁ ψ₂ p q : K}
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) : ψ₁ ^ 2 = p * ψ₁ + q := by
  rw [← hadd]
  linear_combination -hmul

private lemma quad_root_right {K : Type*} [CommRing K] {ψ₁ ψ₂ p q : K}
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) : ψ₂ ^ 2 = p * ψ₂ + q := by
  rw [← hadd]
  linear_combination -hmul

private lemma ne_of_add_mul_disc {K : Type*} [Field K] {ψ₁ ψ₂ p q : K}
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hΔ : p ^ 2 + 4 * q ≠ 0) :
    ψ₁ ≠ ψ₂ := by
  intro heq
  apply hΔ
  have hsq : (ψ₁ - ψ₂) ^ 2 = p ^ 2 + 4 * q := by
    rw [← hadd, ← neg_eq_iff_eq_neg.mpr hmul]
    ring
  rw [← hsq, heq, sub_self, zero_pow two_ne_zero]

/-- Second-order homogeneous recurrence `\mathcal{H}_{n + 2} = p • \mathcal{H}_{n + 1} +
q • \mathcal{H}_n` satisfied by `hHybridSeq` under Vieta's relations. -/
theorem hHybridSeq_add_two {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ p q : K)
    (Ψ₁ Ψ₂ : HybridNumber K) (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q)
    (hne : ψ₁ ≠ ψ₂) (n : ℕ) :
    hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + 2) =
      p • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + 1) +
        q • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n := by
  have hne0 : ψ₁ - ψ₂ ≠ 0 := sub_ne_zero.mpr hne
  apply smul_right_injective (HybridNumber K) hne0
  dsimp only
  rw [smul_add, smul_comm (ψ₁ - ψ₂) p, smul_comm (ψ₁ - ψ₂) q,
    sub_smul_hHybridSeq _ _ _ _ _ _ hne (n + 2),
    sub_smul_hHybridSeq _ _ _ _ _ _ hne (n + 1),
    sub_smul_hHybridSeq _ _ _ _ _ _ hne n]
  have hq1 : ψ₁ ^ 2 = p * ψ₁ + q := quad_root_left hadd hmul
  have hq2 : ψ₂ ^ 2 = p * ψ₂ + q := quad_root_right hadd hmul
  ext <;> simp [pow_add, hq1, hq2] <;> ring

/-- Real specialization of `hHybridSeq` to the Leonardo-Alwyn characteristic roots `ψ₁, ψ₂` and
Binet coefficients `Φ₁, Φ₂`. -/
noncomputable def hHybridReal (a b p q r : ℝ) (n : ℕ) : HybridNumber ℝ :=
  hHybridSeq (phiVal a b p q r (psiOne p q)) (phiVal a b p q r (psiTwo p q))
    (psiOne p q) (psiTwo p q) (hybridPsiRoot (psiOne p q)) (hybridPsiRoot (psiTwo p q)) n

/-- Definitional unfolding of `hHybridReal`. -/
theorem hHybridReal_def (a b p q r : ℝ) (n : ℕ) :
    hHybridReal a b p q r n =
      hHybridSeq (phiVal a b p q r (psiOne p q)) (phiVal a b p q r (psiTwo p q))
        (psiOne p q) (psiTwo p q)
        (hybridPsiRoot (psiOne p q)) (hybridPsiRoot (psiTwo p q)) n := by rfl

/-- Second-order homogeneous recurrence for `hHybridReal` under positive discriminant. -/
theorem hHybridReal_add_two (a b p q r : ℝ) (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    hHybridReal a b p q r (n + 2) =
      p • hHybridReal a b p q r (n + 1) + q • hHybridReal a b p q r n :=
  hHybridSeq_add_two _ _ _ _ p q _ _ (psiOne_add_psiTwo p q) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) n

/-- Difference operator `\mathcal{K}_n(u) = \mathcal{H}_n - \mathcal{H}_{n + u}` on any
additive group-valued sequence. -/
def hHybridDiff {R : Type*} [AddGroup R] (H : ℕ → R) (n u : ℕ) : R :=
  H n - H (n + u)

/-- Definitional unfolding of `hHybridDiff`. -/
theorem hHybridDiff_def {R : Type*} [AddGroup R] (H : ℕ → R) (n u : ℕ) :
    hHybridDiff H n u = H n - H (n + u) := by rfl

/-- Affine Binet relation `(1 - p - q) • Laℋ_n^{(r)} = r • Ψ + \mathcal{H}_n` over an
arbitrary field `K`. -/
theorem laH_eq_add_hHybridField {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂) (n : ℕ) :
    (1 - p - q) • laH a b p q r n =
      r • (hybridPsi : HybridNumber K) +
        hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂) ψ₁ ψ₂
          (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) n := by
  have hne0 : ψ₁ - ψ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hscal : ∀ m : ℕ,
      (1 - p - q) * leonardoAlwyn a b p q r m =
        r + (ψ₁ - ψ₂)⁻¹ *
          (phiVal a b p q r ψ₁ * ψ₁ ^ m - phiVal a b p q r ψ₂ * ψ₂ ^ m) := by
    intro m
    have hbin := sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r ψ₁ ψ₂ hadd hmul m
    have hdiv : (1 - p - q) * leonardoAlwyn a b p q r m - r =
        (ψ₁ - ψ₂)⁻¹ * (phiVal a b p q r ψ₁ * ψ₁ ^ m - phiVal a b p q r ψ₂ * ψ₂ ^ m) := by
      rw [← inv_mul_cancel_left₀ hne0 ((1 - p - q) * leonardoAlwyn a b p q r m - r), hbin]
    linear_combination hdiv
  ext
  · simp only [HybridNumber.smul_re, re_laH, HybridNumber.add_re, re_hybridPsi, hHybridSeq_def,
      HybridNumber.sub_re, re_hybridPsiRoot, smul_eq_mul, mul_one, hscal n]
  · simp only [HybridNumber.smul_imI, imI_laH, HybridNumber.add_imI, imI_hybridPsi,
      hHybridSeq_def, HybridNumber.sub_imI, imI_hybridPsiRoot, smul_eq_mul, mul_one,
      hscal (n + 1), pow_succ]
    ring
  · simp only [HybridNumber.smul_imEps, imEps_laH, HybridNumber.add_imEps, imEps_hybridPsi,
      hHybridSeq_def, HybridNumber.sub_imEps, imEps_hybridPsiRoot, smul_eq_mul, mul_one,
      hscal (n + 2), pow_add]
    ring
  · simp only [HybridNumber.smul_imH, imH_laH, HybridNumber.add_imH, imH_hybridPsi,
      hHybridSeq_def, HybridNumber.sub_imH, imH_hybridPsiRoot, smul_eq_mul, mul_one,
      hscal (n + 3), pow_add]
    ring

/-- Divided Binet relation `Laℋ_n^{(r)} = (1 - p - q)⁻¹ • (r • Ψ + \mathcal{H}_n)` over a
field `K` when `1 - p - q ≠ 0`. -/
theorem laH_eq_inv_smul_add_hHybridField {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    (hρ : 1 - p - q ≠ 0) (n : ℕ) :
    laH a b p q r n =
      (1 - p - q)⁻¹ •
        (r • (hybridPsi : HybridNumber K) +
          hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂) ψ₁ ψ₂
            (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) n) := by
  rw [← laH_eq_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne n, smul_smul, inv_mul_cancel₀ hρ,
    one_smul]

/-- Real affine Binet relation `(1 - p - q) • Laℋ_n^{(r)} = r • Ψ + \mathcal{H}_n` under
positive discriminant `p ^ 2 + 4 * q > 0`. -/
theorem laH_eq_add_hHybridReal (a b p q r : ℝ) (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    (1 - p - q) • laH a b p q r n =
      r • (hybridPsi : HybridNumber ℝ) + hHybridReal a b p q r n :=
  laH_eq_add_hHybridField a b p q r (psiOne p q) (psiTwo p q)
    (psiOne_add_psiTwo p q) (psiOne_mul_psiTwo hΔ.le) (psiOne_ne_psiTwo hΔ) n

/-- Exact characterization of noncommutativity for characteristic hybrid units over an integral
domain: `Ψ(ψ₁) * Ψ(ψ₂) ≠ Ψ(ψ₂) * Ψ(ψ₁)` iff `2 ≠ 0`, `ψ₁ ≠ 0`, `ψ₂ ≠ 0`, and `ψ₁ ≠ ψ₂`. -/
theorem hybridPsiRoot_mul_comm_ne_iff {R : Type*} [CommRing R] [IsDomain R] (ψ₁ ψ₂ : R) :
    hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂ ≠ hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁ ↔
      (2 : R) ≠ 0 ∧ ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ ψ₁ ≠ ψ₂ := by
  constructor
  · intro hne
    by_cases h0 : (2 : R) = 0 ∨ ψ₁ = 0 ∨ ψ₂ = 0 ∨ ψ₁ = ψ₂
    · exfalso
      apply hne
      rcases h0 with h2 | h1 | h2' | heq
      · ext
        · simp only [HybridNumber.mul_re, re_hybridPsiRoot, imI_hybridPsiRoot,
            imEps_hybridPsiRoot, imH_hybridPsiRoot, mul_one]
          ring
        · refine sub_eq_zero.mp ?_
          simp only [HybridNumber.mul_imI, re_hybridPsiRoot, imI_hybridPsiRoot,
            one_mul, mul_one, imH_hybridPsiRoot]
          linear_combination (ψ₁ * ψ₂ ^ 3 - ψ₁ ^ 3 * ψ₂) * h2
        · refine sub_eq_zero.mp ?_
          simp only [HybridNumber.mul_imEps, re_hybridPsiRoot, imEps_hybridPsiRoot,
            one_mul, mul_one, imI_hybridPsiRoot, imH_hybridPsiRoot]
          linear_combination
            (ψ₁ * ψ₂ ^ 3 - ψ₁ ^ 3 * ψ₂ - ψ₁ ^ 2 * ψ₂ ^ 3 + ψ₁ ^ 3 * ψ₂ ^ 2) * h2
        · refine sub_eq_zero.mp ?_
          simp only [HybridNumber.mul_imH, re_hybridPsiRoot, imH_hybridPsiRoot,
            one_mul, mul_one, imI_hybridPsiRoot, imEps_hybridPsiRoot]
          linear_combination (ψ₁ ^ 2 * ψ₂ - ψ₁ * ψ₂ ^ 2) * h2
      · rw [h1]; ext <;> simp [hybridPsiRoot_def]
      · rw [h2']; ext <;> simp [hybridPsiRoot_def]
      · rw [heq]
    · push Not at h0
      exact h0
  · rintro ⟨h2, h1, h2', hne⟩ heq
    have himH := congrArg HybridNumber.imH heq
    have hdiff : 2 * ψ₁ * ψ₂ * (ψ₁ - ψ₂) = 0 := by
      simp only [HybridNumber.mul_imH, re_hybridPsiRoot, imI_hybridPsiRoot,
        imEps_hybridPsiRoot, imH_hybridPsiRoot] at himH
      linear_combination himH
    rcases mul_eq_zero.mp hdiff with hprod | hsub
    · rcases mul_eq_zero.mp hprod with h21 | h2'0
      · rcases mul_eq_zero.mp h21 with h20 | h10
        · exact h2 h20
        · exact h1 h10
      · exact h2' h2'0
    · exact hne (sub_eq_zero.mp hsub)

/-- Noncommutativity `Ψ₁ * Ψ₂ ≠ Ψ₂ * Ψ₁` over a field `K` when `2 ≠ 0`, `ψ₁ ≠ 0`, `ψ₂ ≠ 0`,
and `ψ₁ ≠ ψ₂`. -/
theorem hybridPsiRoot_mul_comm_ne {K : Type*} [Field K] {ψ₁ ψ₂ : K}
    (h2 : (2 : K) ≠ 0) (hψ₁ : ψ₁ ≠ 0) (hψ₂ : ψ₂ ≠ 0) (hne : ψ₁ ≠ ψ₂) :
    hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂ ≠ hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁ :=
  (hybridPsiRoot_mul_comm_ne_iff ψ₁ ψ₂).mpr ⟨h2, hψ₁, hψ₂, hne⟩

end HomogeneousHybrid

/-! ### 2. Vajda's identities (Theorem `pp`, Eq. (`t1`) and Eq. (`t2`)) -/

section Vajda

private lemma algebra_vajda_shift {K : Type*} [Field K] (r : K)
    (Ψ H₁ H₂ H₃ H₄ : HybridNumber K) :
    (r • Ψ + H₁) * (r • Ψ + H₂) - (r • Ψ + H₃) * (r • Ψ + H₄) =
      (H₁ * H₂ - H₃ * H₄) + r • (Ψ * (H₂ - H₄) - (H₃ - H₁) * Ψ) := by
  ext <;> simp <;> ring

private lemma scaled_vajda_diff {K : Type*} [Field K] (ρ r : K)
    (Ψ H₁ H₂ H₃ H₄ : HybridNumber K) :
    (ρ⁻¹ • (r • Ψ + H₁)) * (ρ⁻¹ • (r • Ψ + H₂)) -
        (ρ⁻¹ • (r • Ψ + H₃)) * (ρ⁻¹ • (r • Ψ + H₄)) =
      (ρ ^ 2)⁻¹ • ((H₁ * H₂ - H₃ * H₄) + r • (Ψ * (H₂ - H₄) - (H₃ - H₁) * Ψ)) := by
  have h := algebra_vajda_shift r Ψ H₁ H₂ H₃ H₄
  ext <;> simp [← h] <;> ring

/-- **Vajda's identity for `\mathcal{H}_n` (Eq. `t1`) over an arbitrary field `K`.** -/
theorem hHybrid_vajda_field {K : Type*} [Field K] (Φ₁ Φ₂ ψ₁ ψ₂ q : K)
    (Ψ₁ Ψ₂ : HybridNumber K) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂) (n u v : ℕ) :
    hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u) * hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + v) -
        hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n * hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u + v) =
      ((ψ₁ - ψ₂) ^ 2)⁻¹ •
        ((Φ₁ * Φ₂ * (-q) ^ n * (ψ₁ ^ u - ψ₂ ^ u)) •
          (ψ₁ ^ v • (Ψ₂ * Ψ₁) - ψ₂ ^ v • (Ψ₁ * Ψ₂))) := by
  have hΔ2 : (ψ₁ - ψ₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  apply smul_right_injective (HybridNumber K) hΔ2
  dsimp only
  have hL :
      (ψ₁ - ψ₂) ^ 2 •
          (hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u) *
              hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + v) -
            hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n *
              hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u + v)) =
        ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u)) *
            ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + v)) -
          ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ n) *
            ((ψ₁ - ψ₂) • hHybridSeq Φ₁ Φ₂ ψ₁ ψ₂ Ψ₁ Ψ₂ (n + u + v)) := by
    ext <;> simp <;> ring
  rw [hL, sub_smul_hHybridSeq _ _ _ _ _ _ hne (n + u),
    sub_smul_hHybridSeq _ _ _ _ _ _ hne (n + v),
    sub_smul_hHybridSeq _ _ _ _ _ _ hne n,
    sub_smul_hHybridSeq _ _ _ _ _ _ hne (n + u + v),
    smul_smul, mul_inv_cancel₀ hΔ2, one_smul, ← hmul, mul_pow]
  ext <;> simp [pow_add] <;> ring

/-- **Real Vajda identity for `\mathcal{H}_n`** with integer parameters `(p, q, r)` and positive
discriminant `p ^ 2 + 4 * q > 0`. -/
theorem hHybrid_vajda_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (n u v : ℕ) :
    hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u) *
        hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ) (n + v) -
      hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ) n *
        hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u + v) =
      ((psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ)) ^ 2)⁻¹ •
        ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
            phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
            (-(q : ℝ)) ^ n *
            (psiOne (p : ℝ) (q : ℝ) ^ u - psiTwo (p : ℝ) (q : ℝ) ^ u)) •
          (psiOne (p : ℝ) (q : ℝ) ^ v •
              (hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)) *
                hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) -
            psiTwo (p : ℝ) (q : ℝ) ^ v •
              (hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) *
                hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) :=
  hHybrid_vajda_field _ _ _ _ (q : ℝ) _ _ (psiOne_mul_psiTwo hΔ.le) (psiOne_ne_psiTwo hΔ)
    n u v

/-- **Complex Vajda identity for `\mathcal{H}_n`** with integer parameters `(p, q, r)` and
nonzero discriminant `p ^ 2 + 4 * q ≠ 0`. -/
theorem hHybrid_vajda_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (n u v : ℕ) :
    hHybridSeq (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
        (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
        ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) (n + u) *
      hHybridSeq (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
        (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
        ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) (n + v) -
      hHybridSeq (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
        (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
        ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) n *
      hHybridSeq (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
        (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
        ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂) (n + u + v) =
      ((ψ₁ - ψ₂) ^ 2)⁻¹ •
        ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ *
            phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ *
            (-(q : ℂ)) ^ n * (ψ₁ ^ u - ψ₂ ^ u)) •
          (ψ₁ ^ v • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
            ψ₂ ^ v • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) :=
  hHybrid_vajda_field _ _ _ _ (q : ℂ) _ _ hmul (ne_of_add_mul_disc hadd hmul hΔ) n u v

/-- **Repaired Vajda identity for `Laℋ_n^{(r)}` (Eq. `t2`) over an arbitrary field `K`**,
restoring both the `((ψ₁ - ψ₂) ^ 2)⁻¹` factor and the commutator order
`Ψ * \mathcal{K}_{n + v}(u) - \mathcal{K}_n(u) * Ψ`. -/
theorem laH_vajda_field {K : Type*} [Field K] (a b p q r ψ₁ ψ₂ : K)
    (hadd : ψ₁ + ψ₂ = p) (hmul : ψ₁ * ψ₂ = -q) (hne : ψ₁ ≠ ψ₂)
    (hρ : 1 - p - q ≠ 0) (n u v : ℕ) :
    laH a b p q r (n + u) * laH a b p q r (n + v) -
        laH a b p q r n * laH a b p q r (n + u + v) =
      ((1 - p - q) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal a b p q r ψ₁ * phiVal a b p q r ψ₂ * (-q) ^ n * (ψ₁ ^ u - ψ₂ ^ u)) •
            (ψ₁ ^ v • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₂ ^ v • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          r • ((hybridPsi : HybridNumber K) *
              hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n + v) u -
            hHybridDiff (hHybridSeq (phiVal a b p q r ψ₁) (phiVal a b p q r ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n u *
              (hybridPsi : HybridNumber K))) := by
  rw [laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ (n + u),
    laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ (n + v),
    laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ n,
    laH_eq_inv_smul_add_hHybridField a b p q r ψ₁ ψ₂ hadd hmul hne hρ (n + u + v),
    scaled_vajda_diff,
    hHybrid_vajda_field _ _ _ _ q _ _ hmul hne n u v,
    hHybridDiff_def, hHybridDiff_def, Nat.add_right_comm n v u]

/-- **Sharp repaired real Vajda identity for `Laℋ_n^{(r)}` (Eq. `t2`)** under `p ^ 2 + 4 * q > 0`
and `1 - p - q ≠ 0`. -/
theorem laH_vajda_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) (n u v : ℕ) :
    laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u) * laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + v) -
        laH a b (p : ℝ) (q : ℝ) (r : ℝ) n * laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u + v) =
      ((1 - (p : ℝ) - (q : ℝ)) ^ 2)⁻¹ •
        (((psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ)) ^ 2)⁻¹ •
          ((phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
              phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
              (-(q : ℝ)) ^ n *
              (psiOne (p : ℝ) (q : ℝ) ^ u - psiTwo (p : ℝ) (q : ℝ) ^ u)) •
            (psiOne (p : ℝ) (q : ℝ) ^ v •
                (hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiOne (p : ℝ) (q : ℝ))) -
              psiTwo (p : ℝ) (q : ℝ) ^ v •
                (hybridPsiRoot (psiOne (p : ℝ) (q : ℝ)) *
                  hybridPsiRoot (psiTwo (p : ℝ) (q : ℝ))))) +
          (r : ℝ) • ((hybridPsi : HybridNumber ℝ) *
              hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) (n + v) u -
            hHybridDiff (hHybridReal a b (p : ℝ) (q : ℝ) (r : ℝ)) n u *
              (hybridPsi : HybridNumber ℝ))) :=
  laH_vajda_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ n u v

/-- **Sharp repaired complex Vajda identity for `Laℋ_n^{(r)}` (Eq. `t2`)** under
`p ^ 2 + 4 * q ≠ 0` and `1 - p - q ≠ 0`. -/
theorem laH_vajda_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0)
    (n u v : ℕ) :
    HybridNumber.map Complex.ofRealHom
        (laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u) *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + v) -
          laH a b (p : ℝ) (q : ℝ) (r : ℝ) n *
            laH a b (p : ℝ) (q : ℝ) (r : ℝ) (n + u + v)) =
      ((1 - (p : ℂ) - (q : ℂ)) ^ 2)⁻¹ •
        (((ψ₁ - ψ₂) ^ 2)⁻¹ •
          ((phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ *
              phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ *
              (-(q : ℂ)) ^ n * (ψ₁ ^ u - ψ₂ ^ u)) •
            (ψ₁ ^ v • (hybridPsiRoot ψ₂ * hybridPsiRoot ψ₁) -
              ψ₂ ^ v • (hybridPsiRoot ψ₁ * hybridPsiRoot ψ₂))) +
          (r : ℂ) • ((hybridPsi : HybridNumber ℂ) *
              hHybridDiff (hHybridSeq
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
                (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
                ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) (n + v) u -
            hHybridDiff (hHybridSeq
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁)
              (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂)
              ψ₁ ψ₂ (hybridPsiRoot ψ₁) (hybridPsiRoot ψ₂)) n u *
              (hybridPsi : HybridNumber ℂ))) := by
  simp only [map_sub, map_mul, map_laH]
  exact laH_vajda_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul
    (ne_of_add_mul_disc hadd hmul hΔ) hρ n u v

end Vajda

end Papers.arxiv_2405_13074
