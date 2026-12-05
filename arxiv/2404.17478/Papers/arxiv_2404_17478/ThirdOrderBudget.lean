module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17478.ErrorBudget
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Third-Order Magnus Error Budget: Table I Rows 4–5 (`arXiv:2404.17478`, Sec. IV.A)

This module derives Rows 4 (`Z_3^{(m=1)}`, Eq. `eq:Z3 m1`, `main.tex:419–420, 524`) and 5
(`Z_3^{(m=2)}`, Eq. `eq:Z3 m2`, `main.tex:423–425, 529`) of Table I directly from the third-order
time-ordered Dyson/Magnus coefficient `magnusZ3Coeff`.

## Main definitions

* `rectIntSum3`: sum of third-order resonance integrals over `μ₁, μ₂, μ₃ ∈ {-1, 1}`.

## Main results

* `rectIntSum3_eval`: exact closed-form rational evaluation of `rectIntSum3` under
  `0 < K`, `L < K`, `4 (K - L) < K`.
* `magnusZ3_rect_m1_vanish_le_four` and `magnusZ3_rect_m1` (**Table I, Row 4**):
  `Z_3^{[r]}(|m| ≤ 1) = 0` for `r ≤ 4`, and
  `Z_3^{[5]}(|m| ≤ 1) = - (2 K^2 Ω^3 T^3 / (π^2 (K^2 - L^2)^2)) J_y ⊗ (a + a†)`.
* `magnusZ3_rect_m2_vanish_le_three` and `magnusZ3_rect_m2` (**Table I, Row 5**):
  `Z_3^{[r]}(|m| ≤ 2) = 0` for `r ≤ 3`, and
  `Z_3^{[4]}(|m| ≤ 2) = (K^2 Ω^3 T^3 / (π^2 (4 K^2 - L^2)(K^2 - L^2)))`
  `· [J_x, J_y^2] ⊗ (a^2 - (a†)^2)`
  `= - (K^2 Ω^3 T^3 / (π^2 (4 K^2 - L^2)(K^2 - L^2))) (J_x (1 - 2 J_y^2)) ⊗ (a^2 - (a†)^2)`,
  repairing the missing factor of `2` in `main.tex:424, 529`.
-/

public section

noncomputable section

open Complex
open scoped TensorProduct

namespace Papers.arxiv_2404_17478

/-- Sum of third-order resonance integrals over `μ₁, μ₂, μ₃ ∈ {-1, 1}`. -/
def rectIntSum3 (K L : ℤ) (T : ℝ) (m₁ m₂ m₃ : ℤ) : ℂ :=
  ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
    dysonIntegral T [beatNote K L m₁ μ₁, beatNote K L m₂ μ₂, beatNote K L m₃ μ₃]

/-- Exact closed form of `rectIntSum3` under `0 < K`, `L < K`, `4 (K - L) < K`. -/
theorem rectIntSum3_eval {K L : ℤ} {T : ℝ} (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) (m₁ m₂ m₃ : ℤ) :
    rectIntSum3 K L T m₁ m₂ m₃ =
      ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2) *
        ((if m₁ + m₂ = 0 then
            (m₂ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
              ((((m₂ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
                (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2))
          else 0) -
         (if m₂ + m₃ = 0 then
            (m₁ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
              ((((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
                (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2))
          else 0)) := by
  have hN : ∀ m : ℤ, ∀ μ ∈ muSet, beatNote K L m μ ≠ 0 := fun m _ hμ ↦
    beatNote_ne_zero_of_bound hK hLK h4 m hμ
  have h123 : ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet,
      beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ ≠ 0 := by
    intro μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃ h0
    simp only [mem_muSet] at hμ₁ hμ₂ hμ₃
    have h1 : (m₁ + m₂ + m₃) * K + (μ₁ + μ₂ + μ₃) * L = 0 := by
      rw [beatNote_eq, beatNote_eq, beatNote_eq] at h0; linarith
    have h2 := (linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;>
        rcases hμ₃ with rfl | rfl <;> norm_num)).mp h1
    rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> rcases hμ₃ with rfl | rfl <;> omega
  have hsum_inv : ∀ m : ℤ,
      (∑ μ ∈ muSet, (1 : ℂ) / ((beatNote K L m μ : ℤ) : ℂ)) =
        2 * (m : ℂ) * (K : ℂ) / (((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) := by
    intro m
    have hd1 : (m : ℂ) * (K : ℂ) + (L : ℂ) ≠ 0 := by
      have h0 : m * K + L ≠ 0 := by
        have := hN m 1 (by decide); rw [beatNote_eq] at this; intro h; apply this; linarith
      exact_mod_cast h0
    have hd2 : (m : ℂ) * (K : ℂ) - (L : ℂ) ≠ 0 := by
      have h0 : m * K - L ≠ 0 := by
        have := hN m (-1) (by decide); rw [beatNote_eq] at this; intro h; apply this; linarith
      exact_mod_cast h0
    rw [sum_muSet, beatNote_eq, beatNote_eq]
    push_cast
    have hm1 : (K : ℂ) * (m : ℂ) + (L : ℂ) * -1 = (m : ℂ) * (K : ℂ) - (L : ℂ) := by ring
    have hp1 : (K : ℂ) * (m : ℂ) + (L : ℂ) * 1 = (m : ℂ) * (K : ℂ) + (L : ℂ) := by ring
    rw [hm1, hp1, div_add_div _ _ hd2 hd1]
    rw [show ((m : ℂ) * (K : ℂ) - (L : ℂ)) * ((m : ℂ) * (K : ℂ) + (L : ℂ)) =
        ((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2 by ring]
    congr 1; ring
  have hpair : ∀ a b : ℤ, ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
      (beatNote K L a μ₁ + beatNote K L b μ₂ = 0 ↔ a + b = 0 ∧ μ₁ + μ₂ = 0) := by
    intro a b μ₁ hμ₁ μ₂ hμ₂
    simp only [mem_muSet] at hμ₁ hμ₂
    have : beatNote K L a μ₁ + beatNote K L b μ₂ = (a + b) * K + (μ₁ + μ₂) * L := by
      rw [beatNote_eq, beatNote_eq]; ring
    rw [this]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> norm_num)
  have hrew : ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet,
      dysonIntegral T [beatNote K L m₁ μ₁, beatNote K L m₂ μ₂, beatNote K L m₃ μ₃] =
        ((T : ℂ) ^ 3 / (4 * (Real.pi : ℂ) ^ 2)) *
          ((if m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 then
              (1 : ℂ) / ((beatNote K L m₂ μ₂ : ℤ) : ℂ) *
                ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
            else 0) -
           (if m₂ + m₃ = 0 ∧ μ₂ + μ₃ = 0 then
              (1 : ℂ) / ((beatNote K L m₁ μ₁ : ℤ) : ℂ) *
                ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
            else 0)) := by
    intro μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃
    rw [dysonIntegral_three hT (hN m₁ μ₁ hμ₁) (hN m₂ μ₂ hμ₂) (hN m₃ μ₃ hμ₃)]
    simp only [hpair m₁ m₂ μ₁ hμ₁ μ₂ hμ₂, hpair m₂ m₃ μ₂ hμ₂ μ₃ hμ₃,
      h123 μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃, ↓reduceIte, add_zero]
    split_ifs <;> ring
  unfold rectIntSum3
  rw [Finset.sum_congr rfl fun μ₁ hμ₁ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦
    Finset.sum_congr rfl fun μ₃ hμ₃ ↦ hrew μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hA :
      (∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
        if m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 then
          (1 : ℂ) / ((beatNote K L m₂ μ₂ : ℤ) : ℂ) * ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
        else 0) =
      if m₁ + m₂ = 0 then
        (2 * (m₂ : ℂ) * (K : ℂ) / (((m₂ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) *
          (2 * (m₃ : ℂ) * (K : ℂ) / (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2))
      else 0 := by
    by_cases h12 : m₁ + m₂ = 0
    · simp only [h12, true_and, ↓reduceIte]
      have hcoll :
          (∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            if μ₁ + μ₂ = 0 then
              (1 : ℂ) / ((beatNote K L m₂ μ₂ : ℤ) : ℂ) * ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
            else 0) =
          (∑ μ₂ ∈ muSet, (1 : ℂ) / ((beatNote K L m₂ μ₂ : ℤ) : ℂ)) *
            (∑ μ₃ ∈ muSet, (1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ)) := by
        simp only [sum_muSet, show (-1 : ℤ) + -1 ≠ 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
          show (1 : ℤ) + -1 = 0 by decide, show (1 : ℤ) + 1 ≠ 0 by decide, ↓reduceIte]
        ring
      rw [hcoll, hsum_inv m₂, hsum_inv m₃]
    · simp [h12]
  have hB :
      (∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
        if m₂ + m₃ = 0 ∧ μ₂ + μ₃ = 0 then
          (1 : ℂ) / ((beatNote K L m₁ μ₁ : ℤ) : ℂ) * ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
        else 0) =
      if m₂ + m₃ = 0 then
        (2 * (m₁ : ℂ) * (K : ℂ) / (((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) *
          (2 * (m₃ : ℂ) * (K : ℂ) / (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2))
      else 0 := by
    by_cases h23 : m₂ + m₃ = 0
    · simp only [h23, true_and, ↓reduceIte]
      have hcoll :
          (∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet,
            if μ₂ + μ₃ = 0 then
              (1 : ℂ) / ((beatNote K L m₁ μ₁ : ℤ) : ℂ) * ((1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ))
            else 0) =
          (∑ μ₁ ∈ muSet, (1 : ℂ) / ((beatNote K L m₁ μ₁ : ℤ) : ℂ)) *
            (∑ μ₃ ∈ muSet, (1 : ℂ) / ((beatNote K L m₃ μ₃ : ℤ) : ℂ)) := by
        simp only [sum_muSet, show (-1 : ℤ) + -1 ≠ 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
          show (1 : ℤ) + -1 = 0 by decide, show (1 : ℤ) + 1 ≠ 0 by decide, ↓reduceIte]
        ring
      rw [hcoll, hsum_inv m₁, hsum_inv m₃]
    · simp [h23]
  rw [hA, hB]
  by_cases h12 : m₁ + m₂ = 0 <;> by_cases h23 : m₂ + m₃ = 0
  · simp only [h12, h23, ↓reduceIte, div_mul_div_comm]; ring
  · simp only [h12, h23, ↓reduceIte, div_mul_div_comm]; ring
  · simp only [h12, h23, ↓reduceIte, div_mul_div_comm]; ring
  · simp only [h12, h23, ↓reduceIte]; ring

private lemma dysonP3Coeff_rect_factor (mset : Finset ℤ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP3Coeff rectMset mset rectCoeff K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
        ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset,
          ((-Complex.I * (Ω : ℂ)) ^ 3 * rectIntSum3 K L T m₁ m₂ m₃) •
            ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
              (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (r - r₁ - r₂))) := by
  rw [dysonP3Coeff_factor_int]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
    Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
      Finset.sum_congr rfl fun m₃ _ ↦ ?_
  simp only [sum_rectMset, rectCoeff_zero, beatNoteShaped_zero_harmonic, mul_one]
  rfl

private lemma magnusZ3_rect_m1_reduced {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) (r : ℕ) :
    magnusZ3Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T r =
      (-((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) ^ 2))) •
        ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
          ((-Complex.I • spinJy) ⊗ₜ[ℂ]
            ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (r - r₁ - r₂) -
              (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (r - r₁ -
                r₂)) +
              sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (r - r₁ - r₂)) +
             (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (r - r₁ - r₂) -
              (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
                sidebandCoeff (-1) (r - r₁ - r₂)) +
              sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff (-1) (r - r₁ - r₂)))) := by
  have hs1 : sidebandSet 1 = {-1, 0, 1} := by decide
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, _, _, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set C : ℂ := (K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
    ((Real.pi : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) ^ 2)
  have hJodd : ∀ m₁ m₂ m₃ : ℤ, (m₁ = 1 ∨ m₁ = -1) → (m₂ = 1 ∨ m₂ = -1) → (m₃ = 1 ∨ m₃ = -1) →
      spinJm m₁ * spinJm m₂ * spinJm m₃ = -Complex.I • spinJy := by
    intro m₁ m₂ m₃ h1 h2 h3
    have ho : ∀ m : ℤ, (m = 1 ∨ m = -1) → spinJm m = Complex.I • spinJy := fun m hm ↦ by
      rw [spinJm_eq_ite]; rcases hm with rfl | rfl <;> simp
    have hJy3 : spinJy * spinJy * spinJy = spinJy := by
      rw [← pow_two, ← pow_succ, spinJy_pow_three]
    rw [ho m₁ h1, ho m₂ h2, ho m₃ h3, smul_mul_smul_comm, smul_mul_smul_comm, hJy3]
    congr 1; ring_nf; simp
  have hsc :
      Complex.I * ((-(Complex.I * (Ω : ℂ))) ^ 3 *
        ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
          ((K : ℂ) ^ 2 / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))))) = -C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  have hsc_neg :
      Complex.I * ((-(Complex.I * (Ω : ℂ))) ^ 3 *
        ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
          (-(K : ℂ) ^ 2 / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))))) = C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  have hsc2 :
      Complex.I * ((-(Complex.I * (Ω : ℂ))) ^ 3 *
        ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
          (-(K : ℂ) ^ 2 / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)) -
            (K : ℂ) ^ 2 / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))))) =
      2 * C := by
    dsimp only [C]; field_simp [hpi, hK2L2]; ring_nf; simp
  rw [magnusZ3Coeff_eq_I_smul, dysonP3Coeff_rect_factor, hs1, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
    or_self, not_false_eq_true]
  simp only [rectIntSum3_eval hT hK hLK h4]
  norm_num [hJodd (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
    hJodd (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
    hJodd (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
    hJodd 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
    hJodd 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
    hJodd 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)]
  simp only [smul_smul, hsc, hsc_neg, hsc2]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
    smul_add, smul_sub, smul_smul, neg_smul]
  have h2 : C * (2 : ℂ) = 2 * C := by ring
  rw [h2]
  abel

/-- Exact vanishing of `Z_3^{[r]}(|m| ≤ 1) = 0` for all `r ≤ 4` (`r = 0, 1, 2, 3, 4`). -/
theorem magnusZ3_rect_m1_vanish_le_four {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) {r : ℕ} (hr : r ≤ 4) :
    magnusZ3Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T r = 0 := by
  rw [magnusZ3_rect_m1_reduced hT hK hLK h4 r]
  suffices h0 :
      (∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
        ((-Complex.I • spinJy) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (r - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (r - r₁ - r₂)) +
            sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (r - r₁ - r₂)) +
           (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (r - r₁ - r₂) -
            (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ *
              sidebandCoeff (-1) (r - r₁ - r₂)) +
            sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff (-1) (r - r₁ - r₂))))) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
  have hr1 : r₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  have hr2 : r₂ ≤ r - r₁ := Nat.lt_succ_iff.mp (by rw [Finset.mem_range] at hr₂; omega)
  by_cases hodd : r₁ = 1 ∧ r₂ = 1 ∧ r - r₁ - r₂ = 1
  · rcases hodd with ⟨rfl, rfl, h3⟩
    rw [h3, double_comm_create_order3_zero, double_comm_annih_order3_zero, add_zero,
      TensorProduct.tmul_zero]
  · have hzero : ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
        sidebandCoeff a r₁ * sidebandCoeff b r₂ * sidebandCoeff c (r - r₁ - r₂) = 0 := by
      intro a b c ha hb hc
      have hbad : (¬ Even ((r₁ : ℤ) - a) ∨ r₁ = 0) ∨ (¬ Even ((r₂ : ℤ) - b) ∨ r₂ = 0) ∨
          (¬ Even (((r - r₁ - r₂ : ℕ) : ℤ) - c) ∨ r - r₁ - r₂ = 0) := by
        by_contra hgood
        push Not at hgood
        rcases hgood with ⟨⟨⟨t1, ht1⟩, hne1⟩, ⟨⟨t2, ht2⟩, hne2⟩, ⟨⟨t3, ht3⟩, hne3⟩⟩
        have ho1 : r₁ = 1 ∨ r₁ = 3 := by rcases ha with rfl | rfl <;> omega
        have ho2 : r₂ = 1 ∨ r₂ = 3 := by rcases hb with rfl | rfl <;> omega
        have ho3 : r - r₁ - r₂ = 1 ∨ r - r₁ - r₂ = 3 := by rcases hc with rfl | rfl <;> omega
        omega
      rcases hbad with (he | h0) | (he | h0) | (he | h0)
      · rw [sidebandCoeff_eq_zero_of_odd_diff he, zero_mul, zero_mul]
      · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := a) (r := 0)
            (by rcases ha with rfl | rfl <;> decide),
          zero_mul, zero_mul]
      · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero, zero_mul]
      · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := b) (r := 0)
            (by rcases hb with rfl | rfl <;> decide),
          mul_zero, zero_mul]
      · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero]
      · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := c) (r := 0)
            (by rcases hc with rfl | rfl <;> decide),
          mul_zero]
    rw [hzero 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
      hzero 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
      hzero (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
      hzero (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
      hzero (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
      hzero 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
    simp

/-- **Table I, Row 4 (`Z_3^{(m=1)}`, `main.tex:419–420, 524`, Eq. `eq:Z3 m1`)**:
`Z_3^{[5]}(|m| ≤ 1) = - (2 K^2 Ω^3 T^3 / (π^2 (K^2 - L^2)^2)) J_y ⊗ (a + a†)`. -/
theorem magnusZ3_rect_m1 {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ3Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 5 =
      (-(2 * (K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) ^ 2))) •
        (spinJy ⊗ₜ[ℂ] (fockAnnih + fockCreate)) := by
  rw [magnusZ3_rect_m1_reduced hT hK hLK h4 5]
  have hkill : ∀ r₁ ∈ Finset.range 6, ∀ r₂ ∈ Finset.range (6 - r₁),
      (¬ ((r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 3 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 1))) →
      ∀ a b c : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      sidebandCoeff a r₁ * sidebandCoeff b r₂ * sidebandCoeff c (5 - r₁ - r₂) = 0 := by
    intro r₁ hr₁ r₂ hr₂ hnot a b c ha hb hc
    have h1 : r₁ ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    have h2 : r₂ ≤ 5 - r₁ := by rw [Finset.mem_range] at hr₂; omega
    have hbad : (¬ Even ((r₁ : ℤ) - a) ∨ r₁ = 0) ∨ (¬ Even ((r₂ : ℤ) - b) ∨ r₂ = 0) ∨
        (¬ Even (((5 - r₁ - r₂ : ℕ) : ℤ) - c) ∨ 5 - r₁ - r₂ = 0) := by
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨⟨⟨t1, ht1⟩, hne1⟩, ⟨⟨t2, ht2⟩, hne2⟩, ⟨⟨t3, ht3⟩, hne3⟩⟩
      have ho1 : r₁ = 1 ∨ r₁ = 3 ∨ r₁ = 5 := by rcases ha with rfl | rfl <;> omega
      have ho2 : r₂ = 1 ∨ r₂ = 3 ∨ r₂ = 5 := by rcases hb with rfl | rfl <;> omega
      have ho3 : 5 - r₁ - r₂ = 1 ∨ 5 - r₁ - r₂ = 3 ∨ 5 - r₁ - r₂ = 5 := by
        rcases hc with rfl | rfl <;> omega
      omega
    rcases hbad with (he | h0) | (he | h0) | (he | h0)
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, zero_mul, zero_mul]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := a) (r := 0)
          (by rcases ha with rfl | rfl <;> decide),
        zero_mul, zero_mul]
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero, zero_mul]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := b) (r := 0)
          (by rcases hb with rfl | rfl <;> decide),
        mul_zero, zero_mul]
    · rw [sidebandCoeff_eq_zero_of_odd_diff he, mul_zero]
    · rw [h0, sidebandCoeff_eq_zero_of_lt_natAbs (m := c) (r := 0)
          (by rcases hc with rfl | rfl <;> decide),
        mul_zero]
  let term : ℕ → ℕ → CompositeOp := fun r₁ r₂ ↦
    (-Complex.I • spinJy) ⊗ₜ[ℂ]
      ((sidebandCoeff 1 r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂) -
        (2 : ℂ) • (sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
        sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff 1 (5 - r₁ - r₂)) +
       (sidebandCoeff (-1) r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff 1 (5 - r₁ - r₂) -
        (2 : ℂ) • (sidebandCoeff (-1) r₁ * sidebandCoeff 1 r₂ * sidebandCoeff (-1) (5 - r₁ - r₂)) +
        sidebandCoeff 1 r₁ * sidebandCoeff (-1) r₂ * sidebandCoeff (-1) (5 - r₁ - r₂)))
  have hsum_eq :
      (∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁), term r₁ r₂) =
        term 1 3 + term 3 1 + term 1 1 := by
    have h0 : ∀ r₁ ∈ Finset.range 6, ∀ r₂ ∈ Finset.range (6 - r₁),
        (¬ ((r₁ = 1 ∧ r₂ = 3) ∨ (r₁ = 3 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 1))) → term r₁ r₂ = 0 := by
      intro r₁ hr₁ r₂ hr₂ hnot
      dsimp only [term]
      rw [hkill r₁ hr₁ r₂ hr₂ hnot 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl),
        hkill r₁ hr₁ r₂ hr₂ hnot 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)]
      simp
    have hsplit : ∀ r₁ ∈ Finset.range 6,
        (∑ r₂ ∈ Finset.range (6 - r₁), term r₁ r₂) =
        if r₁ = 1 then term 1 3 + term 1 1 else if r₁ = 3 then term 3 1 else 0 := by
      intro r₁ hr₁
      by_cases h11 : r₁ = 1
      · subst h11
        simp only [↓reduceIte, show (6 : ℕ) - 1 = 5 by decide,
          show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [h0 1 (by decide) 0 (by decide) (by omega), h0 1 (by decide) 2 (by decide) (by omega),
          h0 1 (by decide) 4 (by decide) (by omega)]
        simp only [zero_add, add_zero]; abel
      · by_cases h33 : r₁ = 3
        · subst h33
          simp only [h11, ↓reduceIte, show (6 : ℕ) - 3 = 3 by decide,
            show Finset.range 3 = {0, 1, 2} by decide]
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          rw [h0 3 (by decide) 0 (by decide) (by omega), h0 3 (by decide) 2 (by decide) (by omega)]
          simp
        · simp only [h11, h33, ↓reduceIte]
          exact Finset.sum_eq_zero fun r₂ hr₂ ↦ h0 r₁ hr₁ r₂ hr₂ (by omega)
    rw [Finset.sum_congr rfl hsplit, show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, zero_add, add_zero]
    abel
  change (-((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
      ((Real.pi : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2) ^ 2))) •
    (∑ r₁ ∈ Finset.range 6, ∑ r₂ ∈ Finset.range (6 - r₁), term r₁ r₂) = _
  rw [hsum_eq]
  have hcombine : term 1 3 + term 3 1 + term 1 1 =
      (2 : ℂ) • (spinJy ⊗ₜ[ℂ] (fockAnnih + fockCreate)) := by
    dsimp only [term]
    rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add]
    have hrearr :
        ((sidebandCoeff 1 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1 -
            (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1) +
            sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff 1 1) +
          (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3 * sidebandCoeff 1 1 -
            (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 3 * sidebandCoeff (-1) 1) +
            sidebandCoeff 1 1 * sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1)) +
        ((sidebandCoeff 1 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
            (2 : ℂ) • (sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1) +
            sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff 1 1) +
          (sidebandCoeff (-1) 3 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1 -
            (2 : ℂ) • (sidebandCoeff (-1) 3 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1) +
            sidebandCoeff 1 3 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1)) +
        ((sidebandCoeff 1 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3 -
            (2 : ℂ) • (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3) +
            sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff 1 3) +
          (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 3 -
            (2 : ℂ) • (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 3) +
            sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 3)) =
        ((2 : ℂ) * Complex.I) • (fockAnnih + fockCreate) := by
      have hc := double_comm_create_order5
      have ha := double_comm_annih_order5
      dsimp only at hc ha
      rw [smul_add, ← ha, ← hc]
      abel
    rw [show (5 : ℕ) - 1 - 1 = 3 by decide, hrearr, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul]
    congr 2
    ring_nf
    simp
  rw [hcombine, smul_smul]
  congr 1
  ring

/-- Exact vanishing of `Z_3^{[r]}(|m| ≤ 2) = 0` for all `r ≤ 3`. -/
theorem magnusZ3_rect_m2_vanish_le_three {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) {r : ℕ} (hr : r ≤ 3) :
    magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T r = 0 := by
  have h1 := magnusZ3_rect_m1_vanish_le_four (Ω := Ω) hT hK hLK h4 (r := r) (by omega)
  suffices hdiff :
      magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T r =
      magnusZ3Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T r by
    rw [hdiff, h1]
  rw [magnusZ3Coeff_eq_I_smul, magnusZ3Coeff_eq_I_smul,
    dysonP3Coeff_rect_factor, dysonP3Coeff_rect_factor]
  apply congr_arg (Complex.I • ·)
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
  have hr1 : r₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  have hr2 : r₂ ≤ r - r₁ := by rw [Finset.mem_range] at hr₂; omega
  have hsub : sidebandSet 1 ⊆ sidebandSet 2 := by decide
  have hzero_ext : ∀ m₁ ∈ sidebandSet 2, ∀ m₂ ∈ sidebandSet 2, ∀ m₃ ∈ sidebandSet 2,
      (m₁ ∉ sidebandSet 1 ∨ m₂ ∉ sidebandSet 1 ∨ m₃ ∉ sidebandSet 1) →
      ((-Complex.I * (Ω : ℂ)) ^ 3 * rectIntSum3 K L T m₁ m₂ m₃) •
        ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
          (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (r - r₁ - r₂))) = 0 := by
    intro m₁ hm₁ m₂ hm₂ m₃ hm₃ hout
    rw [rectIntSum3_eval hT hK hLK h4]
    by_cases hsum_zero : (m₁ + m₂ = 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0) ∨ (m₂ + m₃ = 0 ∧ m₁ ≠ 0 ∧ m₃ ≠ 0)
    · have hgt3 : 4 ≤ m₁.natAbs + m₂.natAbs + m₃.natAbs := by
        simp only [mem_sidebandSet] at hm₁ hm₂ hm₃ hout
        omega
      have hlt : r₁ < m₁.natAbs ∨ r₂ < m₂.natAbs ∨ r - r₁ - r₂ < m₃.natAbs := by omega
      rcases hlt with h | h | h
      · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, zero_mul, zero_mul, TensorProduct.tmul_zero,
          smul_zero]
      · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, TensorProduct.tmul_zero,
          smul_zero]
      · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, TensorProduct.tmul_zero, smul_zero]
    · push Not at hsum_zero
      rcases hsum_zero with ⟨ha, hb⟩
      have h1_zero : (if m₁ + m₂ = 0 then
          (m₂ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
            ((((m₂ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) = 0 := by
        split_ifs with h12
        · rcases (by omega : m₂ = 0 ∨ m₃ = 0) with rfl | rfl <;> simp
        · rfl
      have h2_zero : (if m₂ + m₃ = 0 then
          (m₁ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
            ((((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) = 0 := by
        split_ifs with h23
        · rcases (by omega : m₁ = 0 ∨ m₃ = 0) with rfl | rfl <;> simp
        · rfl
      rw [h1_zero, h2_zero, sub_self, mul_zero, mul_zero, zero_smul]
  symm
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
      rw [Finset.sum_subset hsub]
      intro m₃ hm₃ hnot3
      exact hzero_ext m₁ hm₁ m₂ hm₂ m₃ hm₃ (Or.inr (Or.inr hnot3))
    · intro m₂ hm₂ hnot2
      exact Finset.sum_eq_zero fun m₃ hm₃ ↦
        hzero_ext m₁ hm₁ m₂ hm₂ m₃ (hsub hm₃) (Or.inr (Or.inl hnot2))
  · intro m₁ hm₁ hnot1
    exact Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
      hzero_ext m₁ hm₁ m₂ (hsub hm₂) m₃ (hsub hm₃) (Or.inl hnot1)

private def z3Term4 (K L : ℤ) (Ω T : ℝ) (r₁ r₂ : ℕ) (m₁ m₂ m₃ : ℤ) : CompositeOp :=
  Complex.I • (((-Complex.I * (Ω : ℂ)) ^ 3 * rectIntSum3 K L T m₁ m₂ m₃) •
    ((spinJm m₁ * spinJm m₂ * spinJm m₃) ⊗ₜ[ℂ]
      (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ (4 - r₁ - r₂))))

private lemma z3Term4_vanish {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ Finset.range 5) (hr₂ : r₂ ∈ Finset.range (5 - r₁))
    {m₁ m₂ m₃ : ℤ} (hm₁ : m₁ ∈ sidebandSet 2) (hm₂ : m₂ ∈ sidebandSet 2)
    (hm₃ : m₃ ∈ sidebandSet 2)
    (hnot : ¬ ((r₁ = 2 ∧ r₂ = 1 ∧ (m₁ = 2 ∨ m₁ = -2) ∧
        ((m₂ = 1 ∧ m₃ = -1) ∨ (m₂ = -1 ∧ m₃ = 1))) ∨
      (r₁ = 1 ∧ r₂ = 1 ∧ ((m₁ = 1 ∧ m₂ = -1) ∨ (m₁ = -1 ∧ m₂ = 1)) ∧ (m₃ = 2 ∨ m₃ = -2)))) :
    z3Term4 K L Ω T r₁ r₂ m₁ m₂ m₃ = 0 := by
  unfold z3Term4
  have h1 : r₁ ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  have h2 : r₂ ≤ 4 - r₁ := by rw [Finset.mem_range] at hr₂; omega
  simp only [mem_sidebandSet] at hm₁ hm₂ hm₃
  rw [rectIntSum3_eval hT hK hLK h4]
  by_cases hsum_ok : (m₁ + m₂ = 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0) ∨ (m₂ + m₃ = 0 ∧ m₁ ≠ 0 ∧ m₃ ≠ 0)
  · have hbad : (r₁ < m₁.natAbs ∨ ¬ Even ((r₁ : ℤ) - m₁)) ∨
        (r₂ < m₂.natAbs ∨ ¬ Even ((r₂ : ℤ) - m₂)) ∨
        (4 - r₁ - r₂ < m₃.natAbs ∨ ¬ Even (((4 - r₁ - r₂ : ℕ) : ℤ) - m₃)) := by
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨⟨ha1, ⟨t1, ht1⟩⟩, ⟨hb1, ⟨t2, ht2⟩⟩, ⟨hc1, ⟨t3, ht3⟩⟩⟩
      omega
    rcases hbad with (h | h) | (h | h) | (h | h)
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, zero_mul, zero_mul, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, zero_mul, zero_mul, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, zero_mul, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, TensorProduct.tmul_zero,
        smul_zero, smul_zero]
  · push Not at hsum_ok
    rcases hsum_ok with ⟨ha, hb⟩
    have hA : (if m₁ + m₂ = 0 then
        (m₂ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
          ((((m₂ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
            (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) = 0 := by
      split_ifs with h12
      · rcases (by omega : m₂ = 0 ∨ m₃ = 0) with rfl | rfl <;> simp
      · rfl
    have hB : (if m₂ + m₃ = 0 then
        (m₁ : ℂ) * (m₃ : ℂ) * (K : ℂ) ^ 2 /
          ((((m₁ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
            (((m₃ : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) = 0 := by
      split_ifs with h23
      · rcases (by omega : m₁ = 0 ∨ m₃ = 0) with rfl | rfl <;> simp
      · rfl
    rw [hA, hB, sub_self, mul_zero, mul_zero, zero_smul, smul_zero]

private lemma magnusZ3_rect_m2_collapse {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T 4 =
      (z3Term4 K L Ω T 2 1 2 1 (-1) + z3Term4 K L Ω T 2 1 2 (-1) 1) +
      (z3Term4 K L Ω T 2 1 (-2) 1 (-1) + z3Term4 K L Ω T 2 1 (-2) (-1) 1) +
      ((z3Term4 K L Ω T 1 1 1 (-1) 2 + z3Term4 K L Ω T 1 1 (-1) 1 2) +
       (z3Term4 K L Ω T 1 1 1 (-1) (-2) + z3Term4 K L Ω T 1 1 (-1) 1 (-2))) := by
  have hv : ∀ {r₁ r₂ : ℕ} {m₁ m₂ m₃ : ℤ}, r₁ ∈ Finset.range 5 → r₂ ∈ Finset.range (5 - r₁) →
      m₁ ∈ sidebandSet 2 → m₂ ∈ sidebandSet 2 → m₃ ∈ sidebandSet 2 →
      ¬ ((r₁ = 2 ∧ r₂ = 1 ∧ (m₁ = 2 ∨ m₁ = -2) ∧
          ((m₂ = 1 ∧ m₃ = -1) ∨ (m₂ = -1 ∧ m₃ = 1))) ∨
        (r₁ = 1 ∧ r₂ = 1 ∧ ((m₁ = 1 ∧ m₂ = -1) ∨ (m₁ = -1 ∧ m₂ = 1)) ∧ (m₃ = 2 ∨ m₃ = -2))) →
      z3Term4 K L Ω T r₁ r₂ m₁ m₂ m₃ = 0 :=
    fun hr₁ hr₂ hm₁ hm₂ hm₃ hnot ↦ z3Term4_vanish (Ω := Ω) hT hK hLK h4 hr₁ hr₂ hm₁ hm₂ hm₃ hnot
  rw [magnusZ3Coeff_eq_I_smul, dysonP3Coeff_rect_factor, Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  change (∑ r₁ ∈ Finset.range 5, ∑ r₂ ∈ Finset.range (5 - r₁),
    ∑ m₁ ∈ sidebandSet 2, ∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2,
      z3Term4 K L Ω T r₁ r₂ m₁ m₂ m₃) = _
  have hr1_sub : ({1, 2} : Finset ℕ) ⊆ Finset.range 5 := by decide
  rw [← Finset.sum_subset hr1_sub]
  · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have h1 : (∑ r₂ ∈ Finset.range (5 - 1),
        ∑ m₁ ∈ sidebandSet 2, ∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2,
          z3Term4 K L Ω T 1 r₂ m₁ m₂ m₃) =
        (z3Term4 K L Ω T 1 1 1 (-1) 2 + z3Term4 K L Ω T 1 1 (-1) 1 2) +
        (z3Term4 K L Ω T 1 1 1 (-1) (-2) + z3Term4 K L Ω T 1 1 (-1) 1 (-2)) := by
      rw [Finset.sum_eq_single 1]
      · have hpm1 : ({-1, 1} : Finset ℤ) ⊆ sidebandSet 2 := by decide
        have hpm2 : ({-2, 2} : Finset ℤ) ⊆ sidebandSet 2 := by decide
        rw [← Finset.sum_subset hpm1]
        · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
          have hm1_neg : (∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2,
              z3Term4 K L Ω T 1 1 (-1) m₂ m₃) =
              z3Term4 K L Ω T 1 1 (-1) 1 (-2) + z3Term4 K L Ω T 1 1 (-1) 1 2 := by
            rw [Finset.sum_eq_single 1]
            · rw [← Finset.sum_subset hpm2, Finset.sum_pair (by decide : (-2 : ℤ) ≠ 2)]
              intro m₃ hm₃ hnot
              exact hv (by decide) (by decide) (by decide) (by decide) hm₃ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
            · intro m₂ hm₂ hne
              exact Finset.sum_eq_zero fun m₃ hm₃ ↦
                hv (by decide) (by decide) (by decide) hm₂ hm₃ (by omega)
            · intro h; exact absurd (by decide) h
          have hm1_pos : (∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2,
              z3Term4 K L Ω T 1 1 1 m₂ m₃) =
              z3Term4 K L Ω T 1 1 1 (-1) (-2) + z3Term4 K L Ω T 1 1 1 (-1) 2 := by
            rw [Finset.sum_eq_single (-1)]
            · rw [← Finset.sum_subset hpm2, Finset.sum_pair (by decide : (-2 : ℤ) ≠ 2)]
              intro m₃ hm₃ hnot
              exact hv (by decide) (by decide) (by decide) (by decide) hm₃ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
            · intro m₂ hm₂ hne
              exact Finset.sum_eq_zero fun m₃ hm₃ ↦
                hv (by decide) (by decide) (by decide) hm₂ hm₃ (by omega)
            · intro h; exact absurd (by decide) h
          rw [hm1_neg, hm1_pos]; abel
        · intro m₁ hm₁ hnot
          exact Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
            hv (by decide) (by decide) hm₁ hm₂ hm₃ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
      · intro r₂ hr₂ hne
        exact Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
          Finset.sum_eq_zero fun m₃ hm₃ ↦ hv (by decide) hr₂ hm₁ hm₂ hm₃ (by omega)
      · intro h; exact absurd (by decide) h
    have h2 : (∑ r₂ ∈ Finset.range (5 - 2),
        ∑ m₁ ∈ sidebandSet 2, ∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2,
          z3Term4 K L Ω T 2 r₂ m₁ m₂ m₃) =
        (z3Term4 K L Ω T 2 1 2 1 (-1) + z3Term4 K L Ω T 2 1 2 (-1) 1) +
        (z3Term4 K L Ω T 2 1 (-2) 1 (-1) + z3Term4 K L Ω T 2 1 (-2) (-1) 1) := by
      rw [Finset.sum_eq_single 1]
      · have hpm1 : ({-1, 1} : Finset ℤ) ⊆ sidebandSet 2 := by decide
        have hpm2 : ({-2, 2} : Finset ℤ) ⊆ sidebandSet 2 := by decide
        rw [← Finset.sum_subset hpm2]
        · rw [Finset.sum_pair (by decide : (-2 : ℤ) ≠ 2)]
          have hm1_eval : ∀ a : ℤ, (a = 2 ∨ a = -2) →
              (∑ m₂ ∈ sidebandSet 2, ∑ m₃ ∈ sidebandSet 2, z3Term4 K L Ω T 2 1 a m₂ m₃) =
                z3Term4 K L Ω T 2 1 a 1 (-1) + z3Term4 K L Ω T 2 1 a (-1) 1 := by
            intro a ha
            have ha_mem : a ∈ sidebandSet 2 := by rcases ha with rfl | rfl <;> decide
            rw [← Finset.sum_subset hpm1]
            · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
              rw [Finset.sum_eq_single 1 (fun m₃ hm₃ hne ↦
                    hv (by decide) (by decide) ha_mem (by decide) hm₃ (by omega))
                  (fun h ↦ absurd (by decide) h),
                Finset.sum_eq_single (-1) (fun m₃ hm₃ hne ↦
                    hv (by decide) (by decide) ha_mem (by decide) hm₃ (by omega))
                  (fun h ↦ absurd (by decide) h)]
              abel
            · intro m₂ hm₂ hnot
              exact Finset.sum_eq_zero fun m₃ hm₃ ↦ hv (by decide) (by decide) ha_mem hm₂ hm₃ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
          rw [hm1_eval (-2) (Or.inr rfl), hm1_eval 2 (Or.inl rfl)]; abel
        · intro m₁ hm₁ hnot
          exact Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
            hv (by decide) (by decide) hm₁ hm₂ hm₃ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
      · intro r₂ hr₂ hne
        exact Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
          Finset.sum_eq_zero fun m₃ hm₃ ↦ hv (by decide) hr₂ hm₁ hm₂ hm₃ (by omega)
      · intro h; exact absurd (by decide) h
    rw [h1, h2]; abel
  · intro r₁ hr₁ hnot
    exact Finset.sum_eq_zero fun r₂ hr₂ ↦ Finset.sum_eq_zero fun m₁ hm₁ ↦
      Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
        hv hr₁ hr₂ hm₁ hm₂ hm₃ (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)

private lemma spinJm_even_odd_neg {m a : ℤ} (hm : Even m) (ha : ¬ Even a) :
    spinJm m * spinJm a * spinJm (-a) = -(spinJx * spinJy ^ 2) := by
  rw [mul_assoc, spinJm_eq_ite m, spinJm_mul_neg a]
  simp only [hm, ha, ↓reduceIte, mul_neg]

private lemma spinJm_odd_neg_even {m a : ℤ} (hm : Even m) (ha : ¬ Even a) :
    spinJm a * spinJm (-a) * spinJm m = -(spinJy ^ 2 * spinJx) := by
  rw [spinJm_mul_neg a, spinJm_eq_ite m]
  simp only [hm, ha, ↓reduceIte, neg_mul]

private lemma z3Term4_pair_L {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K)
    {m : ℤ} (hm : m = 2 ∨ m = -2) :
    z3Term4 K L Ω T 2 1 m 1 (-1) + z3Term4 K L Ω T 2 1 m (-1) 1 =
      ((m : ℂ) * ((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) *
          ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) •
        ((spinJx * spinJy ^ 2) ⊗ₜ[ℂ] sidebandCoeff m 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, _, h4K2L2, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set D : ℂ := (K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
    ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  unfold z3Term4
  have hmev : Even m := by rcases hm with rfl | rfl <;> decide
  have hsp2 : spinJm m * spinJm (-1) * spinJm 1 = -(spinJx * spinJy ^ 2) := by
    simpa using spinJm_even_odd_neg (m := m) (a := -1) hmev (by decide)
  rw [rectIntSum3_eval hT hK hLK h4, rectIntSum3_eval hT hK hLK h4,
    spinJm_even_odd_neg (m := m) (a := 1) hmev (by decide), hsp2]
  have hscA : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 *
      ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
        ((if m + 1 = 0 then (1 : ℂ) * (-1 : ℂ) * (K : ℂ) ^ 2 /
            ((((1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((-1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) -
         (if (1 : ℤ) + -1 = 0 then (m : ℂ) * (-1 : ℂ) * (K : ℂ) ^ 2 /
            ((((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((-1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0)))) = -((m : ℂ) * D) := by
    rcases hm with rfl | rfl <;>
      (norm_num; dsimp only [D]; field_simp [hpi, h4K2L2, hK2L2]; ring_nf; simp)
  have hscB : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 *
      ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
        ((if m + -1 = 0 then (-1 : ℂ) * (1 : ℂ) * (K : ℂ) ^ 2 /
            ((((-1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) -
         (if (-1 : ℤ) + 1 = 0 then (m : ℂ) * (1 : ℂ) * (K : ℂ) ^ 2 /
            ((((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0)))) = (m : ℂ) * D := by
    rcases hm with rfl | rfl <;>
      (norm_num; dsimp only [D]; field_simp [hpi, h4K2L2, hK2L2]; ring_nf; simp)
  simp only [Int.cast_neg, Int.cast_one, smul_smul, show (4 : ℕ) - 2 - 1 = 1 by decide,
    hscA, hscB, TensorProduct.neg_tmul, smul_neg, neg_smul, neg_neg]
  calc
    ((m : ℂ) * D) • ((spinJx * spinJy ^ 2) ⊗ₜ[ℂ]
        (sidebandCoeff m 2 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1)) +
      -(((m : ℂ) * D) • ((spinJx * spinJy ^ 2) ⊗ₜ[ℂ]
        (sidebandCoeff m 2 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1)))
      = ((m : ℂ) * D) • ((spinJx * spinJy ^ 2) ⊗ₜ[ℂ]
          (sidebandCoeff m 2 *
            (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1))) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, TensorProduct.tmul_sub, smul_sub]; abel
    _ = ((m : ℂ) * D) • ((spinJx * spinJy ^ 2) ⊗ₜ[ℂ] sidebandCoeff m 2) := by
        rw [sideband_m1_order2_comm, mul_one]

private lemma z3Term4_pair_R {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K)
    {m : ℤ} (hm : m = 2 ∨ m = -2) :
    z3Term4 K L Ω T 1 1 1 (-1) m + z3Term4 K L Ω T 1 1 (-1) 1 m =
      (-((m : ℂ) * ((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) *
          ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))))) •
        ((spinJy ^ 2 * spinJx) ⊗ₜ[ℂ] sidebandCoeff m 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, _, h4K2L2, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  set D : ℂ := (K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
    ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  unfold z3Term4
  have hmev : Even m := by rcases hm with rfl | rfl <;> decide
  have hsp2 : spinJm (-1) * spinJm 1 * spinJm m = -(spinJy ^ 2 * spinJx) := by
    simpa using spinJm_odd_neg_even (m := m) (a := -1) hmev (by decide)
  rw [rectIntSum3_eval hT hK hLK h4, rectIntSum3_eval hT hK hLK h4,
    spinJm_odd_neg_even (m := m) (a := 1) hmev (by decide), hsp2]
  have hscA : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 *
      ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
        ((if (1 : ℤ) + -1 = 0 then (-1 : ℂ) * (m : ℂ) * (K : ℂ) ^ 2 /
            ((((-1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) -
         (if (-1 : ℤ) + m = 0 then (1 : ℂ) * (m : ℂ) * (K : ℂ) ^ 2 /
            ((((1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0)))) = (m : ℂ) * D := by
    rcases hm with rfl | rfl <;>
      (norm_num; dsimp only [D]; field_simp [hpi, h4K2L2, hK2L2]; ring_nf; simp)
  have hscB : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 3 *
      ((T : ℂ) ^ 3 / (Real.pi : ℂ) ^ 2 *
        ((if (-1 : ℤ) + 1 = 0 then (1 : ℂ) * (m : ℂ) * (K : ℂ) ^ 2 /
            ((((1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0) -
         (if (1 : ℤ) + m = 0 then (-1 : ℂ) * (m : ℂ) * (K : ℂ) ^ 2 /
            ((((-1 : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2) *
              (((m : ℂ) * (K : ℂ)) ^ 2 - (L : ℂ) ^ 2)) else 0)))) = -((m : ℂ) * D) := by
    rcases hm with rfl | rfl <;>
      (norm_num; dsimp only [D]; field_simp [hpi, h4K2L2, hK2L2]; ring_nf; simp)
  simp only [Int.cast_neg, Int.cast_one, smul_smul, show (4 : ℕ) - 1 - 1 = 2 by decide,
    hscA, hscB, TensorProduct.neg_tmul, smul_neg, neg_smul, neg_neg]
  calc
    -(((m : ℂ) * D) • ((spinJy ^ 2 * spinJx) ⊗ₜ[ℂ]
        (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff m 2))) +
      ((m : ℂ) * D) • ((spinJy ^ 2 * spinJx) ⊗ₜ[ℂ]
        (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff m 2))
      = (-((m : ℂ) * D)) • ((spinJy ^ 2 * spinJx) ⊗ₜ[ℂ]
          ((sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1) * sidebandCoeff m 2)) := by
        simp only [sub_mul, TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
    _ = -(((m : ℂ) * D) • ((spinJy ^ 2 * spinJx) ⊗ₜ[ℂ] sidebandCoeff m 2)) := by
        rw [sideband_m1_order2_comm, one_mul, neg_smul]

/-- **Table I, Row 5 (`Z_3^{(m=2)}`, repaired `main.tex:423–425, 529`, Eq. `eq:Z3 m2`)**:
`Z_3^{[4]}(|m| ≤ 2) = (K^2 Ω^3 T^3 / (π^2 (4 K^2 - L^2)(K^2 - L^2))) [J_x, J_y^2] ⊗ (a^2 - (a†)^2)`,
equivalently `- (K^2 Ω^3 T^3 / (π^2 (4 K^2 - L^2)(K^2 - L^2))) (J_x (1 - 2 J_y^2))`
`⊗ (a^2 - (a†)^2)`, which is Hermitian and repairs the missing factor of `2` in `main.tex:424,
  529`. -/
theorem magnusZ3_rect_m2 {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T 4 =
      ((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) *
          ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))) •
        ((spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx) ⊗ₜ[ℂ] (fockAnnih ^ 2 - fockCreate ^ 2)) ∧
    magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T 4 =
      (-((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
        ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) *
          ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)))) •
        ((spinJx * (1 - (2 : ℂ) • spinJy ^ 2)) ⊗ₜ[ℂ] (fockAnnih ^ 2 - fockCreate ^ 2)) := by
  have hmain :
      magnusZ3Coeff rectMset (sidebandSet 2) rectCoeff K L Ω T 4 =
        ((K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
          ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) *
            ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))) •
          ((spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx) ⊗ₜ[ℂ] (fockAnnih ^ 2 - fockCreate ^ 2)) := by
    rw [magnusZ3_rect_m2_collapse hT hK hLK h4,
      z3Term4_pair_L hT hK hLK h4 (Or.inl rfl), z3Term4_pair_L hT hK hLK h4 (Or.inr rfl),
      z3Term4_pair_R hT hK hLK h4 (Or.inl rfl), z3Term4_pair_R hT hK hLK h4 (Or.inr rfl),
      sidebandCoeff_two_two, sidebandCoeff_neg_two_two]
    set D : ℂ := (K : ℂ) ^ 2 * (Ω : ℂ) ^ 3 * (T : ℂ) ^ 3 /
      ((Real.pi : ℂ) ^ 2 * (4 * (K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
    simp only [Int.cast_ofNat, Int.cast_neg, TensorProduct.tmul_smul, smul_smul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub]
    have h1 : (2 : ℂ) * D * (-1 / 2 : ℂ) = -D := by ring
    have h2 : (-2 : ℂ) * D * (-1 / 2 : ℂ) = D := by ring
    have h3 : -((2 : ℂ) * D) * (-1 / 2 : ℂ) = D := by ring
    have h4' : -((-2 : ℂ) * D) * (-1 / 2 : ℂ) = -D := by ring
    rw [h1, h2, h3, h4']
    simp only [neg_smul]
    abel
  refine ⟨hmain, ?_⟩
  rw [hmain, commutator_spinJx_spinJy_sq, TensorProduct.neg_tmul, smul_neg, ← neg_smul]

end Papers.arxiv_2404_17478
