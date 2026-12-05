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
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Magnus Error Budget: Table I Rows 6–8 (`arXiv:2404.17478`, Sec. IV.A)

This module derives Rows 6 (`J_{xy}(a + a†)` at `η^3`), 7 (`J_z^2` at `η^2`), and 8 (`J_y^2` at
`η^2`) of Table I (`main.tex:428–445, 535–550`, Eq. `eq:Z4 m1`) directly from `magnusZ4Coeff`
(including the full Salzman subtraction `Z_4 = i (P_4 - (1/2) P_2^2)`).

## Main definitions

* `rectIntSum4`: sum of fourth-order resonance integrals over `μ₁, μ₂, μ₃, μ₄ ∈ {-1, 1}`.

## Main results

* `magnusZ4Coeff_rect_eq_I_smul_P4`: exact vanishing of the Salzman quadratic subtraction
  `∑_s P_2^{[s]} P_2^{[r - s]}` for `r ≤ 3` (since `P_2^{[0]} = P_2^{[1]} = 0`).
* `magnusZ4_rect_order_zero`, `magnusZ4_rect_order_one`: `Z_4^{[0]} = Z_4^{[1]} = 0`.
* `magnusZ4_rect_order_two` (**Table I, Rows 7 & 8**):
  `Z_4^{[2]}(|m| ≤ 1) = - (K Ω^4 T^4 / (4 π^3 L^2 (K^2 - 4 L^2))) J_z^2 ⊗ 1`
  `+ (K Ω^4 T^4 / (4 π^3 L^2 (K^2 - L^2))) J_y^2 ⊗ 1`.
* `magnusZ4_rect_order_three` (**Table I, Row 6**):
  `Z_4^{[3]}(|m| ≤ 1) = (K Ω^4 T^4 / (π^3 (K^2 - 4 L^2)(K^2 - L^2))) J_{xy} ⊗ (a + a†)`.
-/

public section

noncomputable section

open Complex
open scoped TensorProduct

namespace Papers.arxiv_2404_17478

/-! ### Rational Decomposition of `dysonIntegral_four` and `rectIntSum4` -/

/-- Sum of fourth-order resonance integrals over `μ₁, μ₂, μ₃, μ₄ ∈ {-1, 1}`. -/
def rectIntSum4 (K L : ℤ) (T : ℝ) (m₁ m₂ m₃ m₄ : ℤ) : ℂ :=
  ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
    dysonIntegral T
      [beatNote K L m₁ μ₁, beatNote K L m₂ μ₂, beatNote K L m₃ μ₃, beatNote K L m₄ μ₄]

private def kRat (A B : ℤ) : ℂ :=
  if B = 0 then (1 : ℂ) / (A : ℂ)
  else if A + B = 0 then (1 : ℂ) / (B : ℂ) else 0

private def j4QuadCoeff (N₁ N₂ N₃ N₄ : ℤ) : ℂ :=
  if N₃ + N₄ = 0 ∧ N₁ + N₂ = 0 then (1 : ℂ) / (2 * (N₂ : ℂ) * (N₄ : ℂ)) else 0

private def j4CubCoeff (N₁ N₂ N₃ N₄ : ℤ) : ℂ :=
  if N₃ + N₄ = 0 then
    (if N₁ + N₂ = 0 then 0 else (1 : ℂ) / (((N₁ + N₂ : ℤ) : ℂ) * (N₂ : ℂ) * (N₄ : ℂ))) -
    (if N₁ + N₂ = 0 then (1 : ℂ) / ((N₂ : ℂ) ^ 2 * (N₄ : ℂ)) else 0) -
    (kRat N₁ (N₂ + N₃) - kRat N₁ N₂) / ((N₃ : ℂ) * (N₄ : ℂ))
  else
    (kRat N₁ (N₂ + N₃ + N₄) - kRat N₁ N₂) / (((N₃ + N₄ : ℤ) : ℂ) * (N₄ : ℂ)) -
    (kRat N₁ (N₂ + N₃) - kRat N₁ N₂) / ((N₃ : ℂ) * (N₄ : ℂ))

private lemma kRat_neg (A B : ℤ) : kRat (-A) (-B) = -kRat A B := by
  unfold kRat
  have h1 : (-B = 0 ↔ B = 0) := by omega
  have h2 : (-A + -B = 0 ↔ A + B = 0) := by omega
  simp only [h1, h2, Int.cast_neg]
  split_ifs <;> ring

private lemma j4CubCoeff_neg (N₁ N₂ N₃ N₄ : ℤ) :
    j4CubCoeff (-N₁) (-N₂) (-N₃) (-N₄) = -j4CubCoeff N₁ N₂ N₃ N₄ := by
  unfold j4CubCoeff
  have ha : -N₂ + -N₃ = -(N₂ + N₃) := by omega
  have hb : -N₂ + -N₃ + -N₄ = -(N₂ + N₃ + N₄) := by omega
  have hc : -N₁ + -N₂ = -(N₁ + N₂) := by omega
  have hd : -N₃ + -N₄ = -(N₃ + N₄) := by omega
  rw [hb, ha, hc, hd]
  simp only [neg_eq_zero, kRat_neg, Int.cast_neg]
  by_cases h34 : N₃ + N₄ = 0
  · by_cases h12 : N₁ + N₂ = 0
    · simp only [h34, h12, ↓reduceIte]; ring
    · simp only [h34, h12, ↓reduceIte]; ring
  · simp only [h34, ↓reduceIte]; ring

private lemma dysonIntegral_four_split {T : ℝ} (hT : T ≠ 0) {N₁ N₂ N₃ N₄ : ℤ}
    (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) (h3 : N₃ ≠ 0) (h4 : N₄ ≠ 0) :
    dysonIntegral T [N₁, N₂, N₃, N₄] =
      j4QuadCoeff N₁ N₂ N₃ N₄ * ((T : ℂ) ^ 2 / gateFreq T ^ 2) +
      j4CubCoeff N₁ N₂ N₃ N₄ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hTω3 : (T : ℂ) / gateFreq T ^ 3 = Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3) := by
    rw [gateFreq_eq]
    field_simp [hpi, hTc]
    ring_nf
    simp
  rw [← hTω3, dysonIntegral_four hT h2 h3 h4]
  dsimp only
  simp only [h1, ↓reduceIte, sub_zero]
  have hKe_eq : ∀ B : ℤ,
      (if B = 0 then (T : ℂ) / (gateFreq T * (N₁ : ℂ))
       else (if N₁ + B = 0 then (T : ℂ) else 0) / (gateFreq T * (B : ℂ))) =
      kRat N₁ B * ((T : ℂ) / gateFreq T) := by
    intro B
    unfold kRat
    split_ifs <;> ring
  simp only [hKe_eq]
  unfold j4QuadCoeff j4CubCoeff
  by_cases h34 : N₃ + N₄ = 0
  · by_cases h12 : N₁ + N₂ = 0
    · simp only [h34, h12, and_self, ↓reduceIte]; ring
    · simp only [h34, h12, and_false, ↓reduceIte]; ring
  · simp only [h34, false_and, ↓reduceIte]; ring

private def rectQuadSum4 (K L m₁ m₂ m₃ m₄ : ℤ) : ℂ :=
  ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
    j4QuadCoeff (beatNote K L m₁ μ₁) (beatNote K L m₂ μ₂)
      (beatNote K L m₃ μ₃) (beatNote K L m₄ μ₄)

private def rectCubSum4 (K L m₁ m₂ m₃ m₄ : ℤ) : ℂ :=
  ∑ μ₁ ∈ muSet, ∑ μ₂ ∈ muSet, ∑ μ₃ ∈ muSet, ∑ μ₄ ∈ muSet,
    j4CubCoeff (beatNote K L m₁ μ₁) (beatNote K L m₂ μ₂)
      (beatNote K L m₃ μ₃) (beatNote K L m₄ μ₄)

private lemma rectIntSum4_eq_split {K L : ℤ} {T : ℝ} (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) (m₁ m₂ m₃ m₄ : ℤ) :
    rectIntSum4 K L T m₁ m₂ m₃ m₄ =
      rectQuadSum4 K L m₁ m₂ m₃ m₄ * ((T : ℂ) ^ 2 / gateFreq T ^ 2) +
      rectCubSum4 K L m₁ m₂ m₃ m₄ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)) := by
  have hN : ∀ m : ℤ, ∀ μ ∈ muSet, beatNote K L m μ ≠ 0 := fun m _ hμ ↦
    beatNote_ne_zero_of_bound hK hLK h4 m hμ
  unfold rectIntSum4 rectQuadSum4 rectCubSum4
  rw [Finset.sum_congr rfl fun μ₁ hμ₁ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦
    Finset.sum_congr rfl fun μ₃ hμ₃ ↦ Finset.sum_congr rfl fun μ₄ hμ₄ ↦
      dysonIntegral_four_split hT (hN m₁ μ₁ hμ₁) (hN m₂ μ₂ hμ₂) (hN m₃ μ₃ hμ₃) (hN m₄ μ₄ hμ₄)]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma rectQuadSum4_eq_zero_of_zero_or_ne {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) {m₁ m₂ m₃ m₄ : ℤ}
    (h : m₁ + m₂ ≠ 0 ∨ m₃ + m₄ ≠ 0 ∨ (m₁ = 0 ∧ m₂ = 0) ∨ (m₃ = 0 ∧ m₄ = 0)) :
    rectQuadSum4 K L m₁ m₂ m₃ m₄ = 0 := by
  have hpair : ∀ a b : ℤ, ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet,
      (beatNote K L a μ₁ + beatNote K L b μ₂ = 0 ↔ a + b = 0 ∧ μ₁ + μ₂ = 0) := by
    intro a b μ₁ hμ₁ μ₂ hμ₂
    simp only [mem_muSet] at hμ₁ hμ₂
    have : beatNote K L a μ₁ + beatNote K L b μ₂ = (a + b) * K + (μ₁ + μ₂) * L := by
      rw [beatNote_eq, beatNote_eq]; ring
    rw [this]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> norm_num)
  have hterm : ∀ μ₁ ∈ muSet, ∀ μ₂ ∈ muSet, ∀ μ₃ ∈ muSet, ∀ μ₄ ∈ muSet,
      j4QuadCoeff (beatNote K L m₁ μ₁) (beatNote K L m₂ μ₂)
        (beatNote K L m₃ μ₃) (beatNote K L m₄ μ₄) =
      if (m₃ + m₄ = 0 ∧ μ₃ + μ₄ = 0) ∧ (m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0) then
        (1 : ℂ) / (2 * ((beatNote K L m₂ μ₂ : ℤ) : ℂ) * ((beatNote K L m₄ μ₄ : ℤ) : ℂ))
      else 0 := by
    intro μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃ μ₄ hμ₄
    unfold j4QuadCoeff
    simp only [hpair m₃ m₄ μ₃ hμ₃ μ₄ hμ₄, hpair m₁ m₂ μ₁ hμ₁ μ₂ hμ₂]
  unfold rectQuadSum4
  rw [Finset.sum_congr rfl fun μ₁ hμ₁ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦
    Finset.sum_congr rfl fun μ₃ hμ₃ ↦ Finset.sum_congr rfl fun μ₄ hμ₄ ↦
      hterm μ₁ hμ₁ μ₂ hμ₂ μ₃ hμ₃ μ₄ hμ₄]
  rcases h with h12 | h34 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [h12]
  · simp [h34]
  · simp only [sum_muSet, beatNote_eq, zero_add, mul_zero,
      show (-1 : ℤ) + -1 ≠ 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      show (1 : ℤ) + -1 = 0 by decide, show (1 : ℤ) + 1 ≠ 0 by decide,
      and_false, false_and, and_true, true_and, ↓reduceIte]
    split_ifs
    · push_cast; simp only [neg_mul, mul_neg, div_neg]; ring
    · simp
  · simp only [sum_muSet, beatNote_eq, zero_add, mul_zero,
      show (-1 : ℤ) + -1 ≠ 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      show (1 : ℤ) + -1 = 0 by decide, show (1 : ℤ) + 1 ≠ 0 by decide,
      and_false, false_and, and_true, true_and, ↓reduceIte]
    split_ifs
    · push_cast; simp only [mul_neg, div_neg]; ring
    · simp

private lemma rectCubSum4_neg (K L m₁ m₂ m₃ m₄ : ℤ) :
    rectCubSum4 K L (-m₁) (-m₂) (-m₃) (-m₄) = -rectCubSum4 K L m₁ m₂ m₃ m₄ := by
  have hbn : ∀ m μ : ℤ, beatNote K L (-m) (-μ) = -beatNote K L m μ := beatNote_neg K L
  unfold rectCubSum4
  simp only [sum_muSet]
  have hneg : ∀ u₁ u₂ u₃ u₄ : ℤ,
      j4CubCoeff (beatNote K L (-m₁) u₁) (beatNote K L (-m₂) u₂)
        (beatNote K L (-m₃) u₃) (beatNote K L (-m₄) u₄) =
      -j4CubCoeff (beatNote K L m₁ (-u₁)) (beatNote K L m₂ (-u₂))
        (beatNote K L m₃ (-u₃)) (beatNote K L m₄ (-u₄)) := by
    intro u₁ u₂ u₃ u₄
    rw [← j4CubCoeff_neg, ← hbn, ← hbn, ← hbn, ← hbn, neg_neg, neg_neg, neg_neg, neg_neg]
  simp_rw [hneg]
  norm_num

private lemma j4CubCoeff_beatNote_simp {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) {m₁ m₂ m₃ m₄ μ₁ μ₂ μ₃ μ₄ : ℤ}
    (hμ₁ : μ₁ ∈ muSet) (hμ₂ : μ₂ ∈ muSet) (hμ₃ : μ₃ ∈ muSet) (hμ₄ : μ₄ ∈ muSet) :
    j4CubCoeff (beatNote K L m₁ μ₁) (beatNote K L m₂ μ₂)
      (beatNote K L m₃ μ₃) (beatNote K L m₄ μ₄) =
    let lin := fun (a b : ℤ) ↦ (a : ℂ) * (K : ℂ) + (b : ℂ) * (L : ℂ)
    let kR := fun (jm lm jB lB : ℤ) ↦
      if jB = 0 ∧ lB = 0 then (1 : ℂ) / lin jm lm
      else if jm + jB = 0 ∧ lm + lB = 0 then (1 : ℂ) / lin jB lB else 0
    if m₃ + m₄ = 0 ∧ μ₃ + μ₄ = 0 then
      (if m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 then 0
        else (1 : ℂ) / (lin (m₁ + m₂) (μ₁ + μ₂) * lin m₂ μ₂ * lin m₄ μ₄)) -
      (if m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 then (1 : ℂ) / (lin m₂ μ₂ ^ 2 * lin m₄ μ₄) else 0) -
      (kR m₁ μ₁ (m₂ + m₃) (μ₂ + μ₃) - kR m₁ μ₁ m₂ μ₂) / (lin m₃ μ₃ * lin m₄ μ₄)
    else
      (kR m₁ μ₁ (m₂ + m₃ + m₄) (μ₂ + μ₃ + μ₄) - kR m₁ μ₁ m₂ μ₂) /
        (lin (m₃ + m₄) (μ₃ + μ₄) * lin m₄ μ₄) -
      (kR m₁ μ₁ (m₂ + m₃) (μ₂ + μ₃) - kR m₁ μ₁ m₂ μ₂) / (lin m₃ μ₃ * lin m₄ μ₄) := by
  simp only [mem_muSet] at hμ₁ hμ₂ hμ₃ hμ₄
  have h12 : beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ = 0 ↔ m₁ + m₂ = 0 ∧ μ₁ + μ₂ = 0 := by
    rw [show beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ = (m₁ + m₂) * K + (μ₁ + μ₂) * L from by
      simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;> norm_num)
  have h34 : beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ = 0 ↔ m₃ + m₄ = 0 ∧ μ₃ + μ₄ = 0 := by
    rw [show beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ = (m₃ + m₄) * K + (μ₃ + μ₄) * L from by
      simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₃ with rfl | rfl <;> rcases hμ₄ with rfl | rfl <;> norm_num)
  have h23 : beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ = 0 ↔ m₂ + m₃ = 0 ∧ μ₂ + μ₃ = 0 := by
    rw [show beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ = (m₂ + m₃) * K + (μ₂ + μ₃) * L from by
      simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₂ with rfl | rfl <;> rcases hμ₃ with rfl | rfl <;> norm_num)
  have h2 : beatNote K L m₂ μ₂ = 0 ↔ m₂ = 0 ∧ μ₂ = 0 := by
    rw [show beatNote K L m₂ μ₂ = m₂ * K + μ₂ * L from by rw [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4 (by rcases hμ₂ with rfl | rfl <;> norm_num)
  have h234 : beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ = 0 ↔
      m₂ + m₃ + m₄ = 0 ∧ μ₂ + μ₃ + μ₄ = 0 := by
    rw [show beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ =
      (m₂ + m₃ + m₄) * K + (μ₂ + μ₃ + μ₄) * L from by simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₂ with rfl | rfl <;> rcases hμ₃ with rfl | rfl <;>
        rcases hμ₄ with rfl | rfl <;> norm_num)
  have h123 : beatNote K L m₁ μ₁ + (beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃) = 0 ↔
      m₁ + (m₂ + m₃) = 0 ∧ μ₁ + (μ₂ + μ₃) = 0 := by
    rw [show beatNote K L m₁ μ₁ + (beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃) =
      (m₁ + (m₂ + m₃)) * K + (μ₁ + (μ₂ + μ₃)) * L from by simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;>
        rcases hμ₃ with rfl | rfl <;> norm_num)
  have h1234 :
      beatNote K L m₁ μ₁ + (beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄) = 0 ↔
      m₁ + (m₂ + m₃ + m₄) = 0 ∧ μ₁ + (μ₂ + μ₃ + μ₄) = 0 := by
    rw [show beatNote K L m₁ μ₁ + (beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄) =
      (m₁ + (m₂ + m₃ + m₄)) * K + (μ₁ + (μ₂ + μ₃ + μ₄)) * L from by simp only [beatNote_eq]; ring]
    exact linComb_eq_zero_iff hK hLK h4
      (by rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl <;>
        rcases hμ₃ with rfl | rfl <;> rcases hμ₄ with rfl | rfl <;> norm_num)
  unfold j4CubCoeff kRat
  simp only [h34, h12, h23, h2, h234, h123, h1234]
  have hc1 : ((beatNote K L m₁ μ₁ : ℤ) : ℂ) = (m₁ : ℂ) * (K : ℂ) + (μ₁ : ℂ) * (L : ℂ) := by
    rw [beatNote_eq]; push_cast; ring
  have hc2 : ((beatNote K L m₂ μ₂ : ℤ) : ℂ) = (m₂ : ℂ) * (K : ℂ) + (μ₂ : ℂ) * (L : ℂ) := by
    rw [beatNote_eq]; push_cast; ring
  have hc3 : ((beatNote K L m₃ μ₃ : ℤ) : ℂ) = (m₃ : ℂ) * (K : ℂ) + (μ₃ : ℂ) * (L : ℂ) := by
    rw [beatNote_eq]; push_cast; ring
  have hc4 : ((beatNote K L m₄ μ₄ : ℤ) : ℂ) = (m₄ : ℂ) * (K : ℂ) + (μ₄ : ℂ) * (L : ℂ) := by
    rw [beatNote_eq]; push_cast; ring
  have hc12 : ((beatNote K L m₁ μ₁ + beatNote K L m₂ μ₂ : ℤ) : ℂ) =
      ((m₁ + m₂ : ℤ) : ℂ) * (K : ℂ) + ((μ₁ + μ₂ : ℤ) : ℂ) * (L : ℂ) := by
    simp only [beatNote_eq]; push_cast; ring
  have hc23 : ((beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ : ℤ) : ℂ) =
      ((m₂ + m₃ : ℤ) : ℂ) * (K : ℂ) + ((μ₂ + μ₃ : ℤ) : ℂ) * (L : ℂ) := by
    simp only [beatNote_eq]; push_cast; ring
  have hc34 : ((beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ : ℤ) : ℂ) =
      ((m₃ + m₄ : ℤ) : ℂ) * (K : ℂ) + ((μ₃ + μ₄ : ℤ) : ℂ) * (L : ℂ) := by
    simp only [beatNote_eq]; push_cast; ring
  have hc234 : ((beatNote K L m₂ μ₂ + beatNote K L m₃ μ₃ + beatNote K L m₄ μ₄ : ℤ) : ℂ) =
      ((m₂ + m₃ + m₄ : ℤ) : ℂ) * (K : ℂ) + ((μ₂ + μ₃ + μ₄ : ℤ) : ℂ) * (L : ℂ) := by
    simp only [beatNote_eq]; push_cast; ring
  simp only [hc12, hc23, hc34, hc234, hc1, hc2, hc3, hc4]

private lemma rectCubSum4_vanish_tuples {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) :
    rectCubSum4 K L 0 0 0 0 = 0 ∧
    rectCubSum4 K L 1 0 0 0 = 0 ∧ rectCubSum4 K L 0 1 0 0 = 0 ∧
    rectCubSum4 K L 0 0 1 0 = 0 ∧ rectCubSum4 K L 0 0 0 1 = 0 ∧
    rectCubSum4 K L 1 1 0 0 = 0 ∧ rectCubSum4 K L 0 0 1 1 = 0 ∧
    rectCubSum4 K L 0 1 1 0 = 0 ∧ rectCubSum4 K L 1 0 0 1 = 0 ∧
    rectCubSum4 K L 0 1 1 1 = 0 ∧ rectCubSum4 K L 0 (-1) 1 1 = 0 ∧
    rectCubSum4 K L 1 1 1 0 = 0 ∧ rectCubSum4 K L 1 1 (-1) 0 = 0 := by
  obtain ⟨hL, hKLp, hKLm, hK2Lp, hK2Lm, _, _, _, hK0, h2KLp, h2KLm,
    hK3Lp, hK3Lm⟩ := denom_ne_zero_of_bound hK hLK h4
  have h2K2Lp : 2 * (K : ℂ) + 2 * (L : ℂ) ≠ 0 := by
    rw [show 2 * (K : ℂ) + 2 * (L : ℂ) = 2 * ((K : ℂ) + (L : ℂ)) from by ring]
    exact mul_ne_zero two_ne_zero hKLp
  have h2K2Lm : 2 * (K : ℂ) - 2 * (L : ℂ) ≠ 0 := by
    rw [show 2 * (K : ℂ) - 2 * (L : ℂ) = 2 * ((K : ℂ) - (L : ℂ)) from by ring]
    exact mul_ne_zero two_ne_zero hKLm
  have h3KLp : 3 * (K : ℂ) + (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * K + L ≠ 0)
  have h3KLm : 3 * (K : ℂ) - (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * K - L ≠ 0)
  have h3K3Lp : 3 * (K : ℂ) + 3 * (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * K + 3 * L ≠ 0)
  have h3K3Lm : 3 * (K : ℂ) - 3 * (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : 3 * K - 3 * L ≠ 0)
  have h2L : 2 * (L : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hL
  have h_neg_2L : -(2 * (L : ℂ)) ≠ 0 := neg_ne_zero.mpr h2L
  have hK2Lm' : (K : ℂ) + -(2 * (L : ℂ)) ≠ 0 := by rw [← sub_eq_add_neg]; exact hK2Lm
  have hKLm' : (K : ℂ) + -(L : ℂ) ≠ 0 := by rw [← sub_eq_add_neg]; exact hKLm
  have h2KLm' : 2 * (K : ℂ) + -(L : ℂ) ≠ 0 := by rw [← sub_eq_add_neg]; exact h2KLm
  have h2K2Lm' : 2 * (K : ℂ) + -(2 * (L : ℂ)) ≠ 0 := by rw [← sub_eq_add_neg]; exact h2K2Lm
  have hK3Lm' : (K : ℂ) + -(3 * (L : ℂ)) ≠ 0 := by rw [← sub_eq_add_neg]; exact hK3Lm
  have h3KLm' : 3 * (K : ℂ) + -(L : ℂ) ≠ 0 := by rw [← sub_eq_add_neg]; exact h3KLm
  have h3K3Lm' : 3 * (K : ℂ) + -(3 * (L : ℂ)) ≠ 0 := by rw [← sub_eq_add_neg]; exact h3K3Lm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold rectCubSum4
     rw [Finset.sum_congr rfl fun μ₁ hμ₁ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦
       Finset.sum_congr rfl fun μ₃ hμ₃ ↦ Finset.sum_congr rfl fun μ₄ hμ₄ ↦
         j4CubCoeff_beatNote_simp hK hLK h4 hμ₁ hμ₂ hμ₃ hμ₄]
     simp only [sum_muSet]
     first
     | (norm_num; done)
     | (norm_num
        simp only [← sub_eq_add_neg]
        field_simp [hL, h2L, h_neg_2L, hK0, hKLp, hKLm, hKLm', hK2Lp, hK2Lm, hK2Lm',
          h2KLp, h2KLm, h2KLm', h2K2Lp, h2K2Lm, h2K2Lm', hK3Lp, hK3Lm, hK3Lm',
          h3KLp, h3KLm, h3KLm', h3K3Lp, h3K3Lm, h3K3Lm']
        ring))

private lemma rectCubSum4_nonzero_tuples {K L : ℤ} (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) :
    let c₁ : ℂ := (K : ℂ) / ((L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
    let c₂ : ℂ := (K : ℂ) / ((L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2))
    let c₃ : ℂ := (K : ℂ) / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2))
    rectCubSum4 K L 1 (-1) 0 0 = c₁ ∧
    rectCubSum4 K L 0 0 1 (-1) = c₁ ∧
    rectCubSum4 K L 0 1 (-1) 0 = -2 * c₂ ∧
    rectCubSum4 K L 1 0 0 (-1) = 2 * (c₁ - c₂) ∧
    rectCubSum4 K L 0 1 1 (-1) = -8 * c₃ ∧
    rectCubSum4 K L 0 1 (-1) 1 = 8 * c₃ ∧
    rectCubSum4 K L 1 (-1) 1 0 = -8 * c₃ ∧
    rectCubSum4 K L (-1) 1 1 0 = 8 * c₃ := by
  obtain ⟨hL, hKLp, hKLm, hK2Lp, hK2Lm, hK2L2, hK24L2, _, hK0, h2KLp, h2KLm,
    hK3Lp, hK3Lm⟩ := denom_ne_zero_of_bound hK hLK h4
  have h2L : 2 * (L : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hL
  have h2K2Lp : 2 * (K : ℂ) + 2 * (L : ℂ) ≠ 0 := by
    rw [show 2 * (K : ℂ) + 2 * (L : ℂ) = 2 * ((K : ℂ) + (L : ℂ)) from by ring]
    exact mul_ne_zero two_ne_zero hKLp
  have h2K2Lm : 2 * (K : ℂ) - 2 * (L : ℂ) ≠ 0 := by
    rw [show 2 * (K : ℂ) - 2 * (L : ℂ) = 2 * ((K : ℂ) - (L : ℂ)) from by ring]
    exact mul_ne_zero two_ne_zero hKLm
  have hKLp_neg : -(K : ℂ) - (L : ℂ) ≠ 0 := by
    rw [show -(K : ℂ) - (L : ℂ) = -((K : ℂ) + (L : ℂ)) by ring]; exact neg_ne_zero.mpr hKLp
  have hKLm_neg : -(K : ℂ) + (L : ℂ) ≠ 0 := by
    rw [show -(K : ℂ) + (L : ℂ) = -((K : ℂ) - (L : ℂ)) by ring]; exact neg_ne_zero.mpr hKLm
  have hK2Lp_neg : -(K : ℂ) - 2 * (L : ℂ) ≠ 0 := by
    rw [show -(K : ℂ) - 2 * (L : ℂ) = -((K : ℂ) + 2 * (L : ℂ)) by ring]; exact neg_ne_zero.mpr hK2Lp
  have hK2Lm_neg : -(K : ℂ) + 2 * (L : ℂ) ≠ 0 := by
    rw [show -(K : ℂ) + 2 * (L : ℂ) = -((K : ℂ) - 2 * (L : ℂ)) by ring]; exact neg_ne_zero.mpr hK2Lm
  have hK2Lp_nf : (K : ℂ) + (L : ℂ) * 2 ≠ 0 := by intro h; apply hK2Lp; linear_combination h
  have hK2Lm_nf : (K : ℂ) - (L : ℂ) * 2 ≠ 0 := by intro h; apply hK2Lm; linear_combination h
  have hK24L2_nf : (K : ℂ) ^ 2 - (L : ℂ) ^ 2 * 4 ≠ 0 := by
    intro h; apply hK24L2; linear_combination h
  have hK24L2_nf2 : -((L : ℂ) ^ 2 * 4) + (K : ℂ) ^ 2 ≠ 0 := by
    intro h; apply hK24L2; linear_combination h
  have hK2Lp_neg_nf : -(K : ℂ) - (L : ℂ) * 2 ≠ 0 := by
    intro h; apply hK2Lp; linear_combination -h
  have hK2Lm_neg_nf : -(K : ℂ) + (L : ℂ) * 2 ≠ 0 := by
    intro h; apply hK2Lm; linear_combination -h
  have h2LmK_nf : (L : ℂ) * 2 - (K : ℂ) ≠ 0 := by intro h; apply hK2Lm; linear_combination -h
  have hm2LmK_nf : -((L : ℂ) * 2) - (K : ℂ) ≠ 0 := by intro h; apply hK2Lp; linear_combination -h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold rectCubSum4
     rw [Finset.sum_congr rfl fun μ₁ hμ₁ ↦ Finset.sum_congr rfl fun μ₂ hμ₂ ↦
       Finset.sum_congr rfl fun μ₃ hμ₃ ↦ Finset.sum_congr rfl fun μ₄ hμ₄ ↦
         j4CubCoeff_beatNote_simp hK hLK h4 hμ₁ hμ₂ hμ₃ hμ₄]
     simp only [sum_muSet]
     norm_num
     simp only [← sub_eq_add_neg]
     field_simp [hL, h2L, hK0, hKLp, hKLm, hK2Lp, hK2Lm, hK2L2, hK24L2, h2KLp, h2KLm,
       h2K2Lp, h2K2Lm, hK3Lp, hK3Lm, hKLp_neg, hKLm_neg, hK2Lp_neg, hK2Lm_neg,
       hK2Lp_nf, hK2Lm_nf, hK24L2_nf, hK24L2_nf2, hK2Lp_neg_nf, hK2Lm_neg_nf,
       h2LmK_nf, hm2LmK_nf]
     ring)

private lemma dysonP4Coeff_rect_factor (mset : Finset ℤ) (K L : ℤ) (Ω T : ℝ) (r : ℕ) :
    dysonP4Coeff rectMset mset rectCoeff K L Ω T r =
      ∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
        ∑ r₃ ∈ Finset.range (r + 1 - r₁ - r₂),
          ∑ m₁ ∈ mset, ∑ m₂ ∈ mset, ∑ m₃ ∈ mset, ∑ m₄ ∈ mset,
            ((-Complex.I * (Ω : ℂ)) ^ 4 * rectIntSum4 K L T m₁ m₂ m₃ m₄) •
              ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
                (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
                  sidebandCoeff m₄ (r - r₁ - r₂ - r₃))) := by
  rw [dysonP4Coeff_factor_int]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
    Finset.sum_congr rfl fun r₃ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦
      Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₃ _ ↦
        Finset.sum_congr rfl fun m₄ _ ↦ ?_
  simp only [sum_rectMset, rectCoeff_zero, beatNoteShaped_zero_harmonic, mul_one]
  rfl

/-! ### Exact Salzman Reduction & Orders `η^0, η^1, η^2, η^3` (Table I Rows 6–8) -/

/-- Exact vanishing of the Salzman quadratic subtraction `∑_s P_2^{[s]} P_2^{[r-s]}` for `r ≤ 3`
(since `P_2^{[0]} = P_2^{[1]} = 0`, so `P_2^2` starts at `η^4`). -/
theorem magnusZ4Coeff_rect_eq_I_smul_P4 {mset : Finset ℤ} {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) {r : ℕ} (hr : r ≤ 3) :
    magnusZ4Coeff rectMset mset rectCoeff K L Ω T r =
      Complex.I • dysonP4Coeff rectMset mset rectCoeff K L Ω T r := by
  rw [magnusZ4Coeff_eq_sub]
  have hsum : (∑ s ∈ Finset.range (r + 1),
      dysonP2Coeff rectMset mset rectCoeff K L Ω T s *
        dysonP2Coeff rectMset mset rectCoeff K L Ω T (r - s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hcase : s = 0 ∨ s = 1 ∨ r - s = 0 ∨ r - s = 1 := by omega
    rcases hcase with rfl | rfl | h0 | h1
    · rw [dysonP2Coeff_rect_zero hT hK hLK h4, zero_mul]
    · rw [dysonP2Coeff_rect_one hT hK hLK h4, zero_mul]
    · rw [h0, dysonP2Coeff_rect_zero hT hK hLK h4, mul_zero]
    · rw [h1, dysonP2Coeff_rect_one hT hK hLK h4, mul_zero]
  rw [hsum, smul_zero, sub_zero]

/-- Exact vanishing `Z_4^{[0]}(|m| ≤ 1) = 0`. -/
theorem magnusZ4_rect_order_zero {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 0 = 0 := by
  rw [magnusZ4Coeff_rect_eq_I_smul_P4 hT hK hLK h4 (by omega), dysonP4Coeff_rect_factor]
  have h0000 := (rectCubSum4_vanish_tuples hK hLK h4).1
  suffices h0 : (∑ r₁ ∈ Finset.range 1, ∑ r₂ ∈ Finset.range (1 - r₁),
      ∑ r₃ ∈ Finset.range (1 - r₁ - r₂),
      ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
        ((-Complex.I * (Ω : ℂ)) ^ 4 * rectIntSum4 K L T m₁ m₂ m₃ m₄) •
          ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
              sidebandCoeff m₄ (0 - r₁ - r₂ - r₃)))) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦
    Finset.sum_eq_zero fun r₃ hr₃ ↦ Finset.sum_eq_zero fun m₁ _ ↦
      Finset.sum_eq_zero fun m₂ _ ↦ Finset.sum_eq_zero fun m₃ _ ↦
        Finset.sum_eq_zero fun m₄ _ ↦ ?_
  have h1 : r₁ = 0 := by simp at hr₁; omega
  have h2 : r₂ = 0 := by simp at hr₂; omega
  have h3 : r₃ = 0 := by simp at hr₃; omega
  subst h1; subst h2; subst h3
  by_cases hm : m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0
  · rcases hm with ⟨rfl, rfl, rfl, rfl⟩
    rw [rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      h0000]
    simp
  · have hnz : m₁ ≠ 0 ∨ m₂ ≠ 0 ∨ m₃ ≠ 0 ∨ m₄ ≠ 0 := by tauto
    rcases hnz with h | h | h | h
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr h), zero_mul, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr h), mul_zero, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr h), mul_zero, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs (Int.natAbs_pos.mpr h), mul_zero,
        TensorProduct.tmul_zero, smul_zero]

private lemma rectIntSum4_vanish_single {K L : ℤ} {T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K)
    {m₁ m₂ m₃ m₄ : ℤ}
    (h : (m₁.natAbs = 1 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0) ∨
         (m₁ = 0 ∧ m₂.natAbs = 1 ∧ m₃ = 0 ∧ m₄ = 0) ∨
         (m₁ = 0 ∧ m₂ = 0 ∧ m₃.natAbs = 1 ∧ m₄ = 0) ∨
         (m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄.natAbs = 1)) :
    rectIntSum4 K L T m₁ m₂ m₃ m₄ = 0 := by
  obtain ⟨_, h1000, h0100, h0010, h0001, _⟩ := rectCubSum4_vanish_tuples hK hLK h4
  rw [rectIntSum4_eq_split hT hK hLK h4]
  have hq : rectQuadSum4 K L m₁ m₂ m₃ m₄ = 0 := by
    apply rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4
    rcases h with ⟨h1, rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ |
      ⟨rfl, rfl, h3, rfl⟩ | ⟨rfl, rfl, rfl, h4'⟩
    · left; omega
    · left; omega
    · right; left; omega
    · right; left; omega
  have hc : rectCubSum4 K L m₁ m₂ m₃ m₄ = 0 := by
    rcases h with ⟨h1, rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ |
      ⟨rfl, rfl, h3, rfl⟩ | ⟨rfl, rfl, rfl, h4'⟩
    · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
      · exact h1000
      · have := rectCubSum4_neg K L 1 0 0 0; simpa [h1000] using this
    · rcases Int.natAbs_eq_iff.mp h2 with rfl | rfl
      · exact h0100
      · have := rectCubSum4_neg K L 0 1 0 0; simpa [h0100] using this
    · rcases Int.natAbs_eq_iff.mp h3 with rfl | rfl
      · exact h0010
      · have := rectCubSum4_neg K L 0 0 1 0; simpa [h0010] using this
    · rcases Int.natAbs_eq_iff.mp h4' with rfl | rfl
      · exact h0001
      · have := rectCubSum4_neg K L 0 0 0 1; simpa [h0001] using this
  rw [hq, hc, zero_mul, zero_mul, add_zero]

/-- Exact vanishing `Z_4^{[1]}(|m| ≤ 1) = 0`. -/
theorem magnusZ4_rect_order_one {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 1 = 0 := by
  rw [magnusZ4Coeff_rect_eq_I_smul_P4 hT hK hLK h4 (by omega), dysonP4Coeff_rect_factor]
  suffices h0 : (∑ r₁ ∈ Finset.range 2, ∑ r₂ ∈ Finset.range (2 - r₁),
      ∑ r₃ ∈ Finset.range (2 - r₁ - r₂),
      ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
        ((-Complex.I * (Ω : ℂ)) ^ 4 * rectIntSum4 K L T m₁ m₂ m₃ m₄) •
          ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
            (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
              sidebandCoeff m₄ (1 - r₁ - r₂ - r₃)))) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦
    Finset.sum_eq_zero fun r₃ hr₃ ↦ Finset.sum_eq_zero fun m₁ hm₁ ↦
      Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
        Finset.sum_eq_zero fun m₄ hm₄ ↦ ?_
  have h1 : r₁ ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  have h2 : r₂ ≤ 1 - r₁ := by rw [Finset.mem_range] at hr₂; omega
  have h3 : r₃ ≤ 1 - r₁ - r₂ := by rw [Finset.mem_range] at hr₃; omega
  simp only [mem_sidebandSet] at hm₁ hm₂ hm₃ hm₄
  by_cases hbad : (r₁ < m₁.natAbs ∨ ¬ Even ((r₁ : ℤ) - m₁)) ∨
      (r₂ < m₂.natAbs ∨ ¬ Even ((r₂ : ℤ) - m₂)) ∨
      (r₃ < m₃.natAbs ∨ ¬ Even ((r₃ : ℤ) - m₃)) ∨
      (1 - r₁ - r₂ - r₃ < m₄.natAbs ∨ ¬ Even (((1 - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))
  · rcases hbad with (h | h) | (h | h) | (h | h) | (h | h)
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, zero_mul, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, zero_mul, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, zero_mul, zero_mul,
        TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, TensorProduct.tmul_zero,
        smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, zero_mul, TensorProduct.tmul_zero,
        smul_zero]
    · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, TensorProduct.tmul_zero, smul_zero]
    · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, TensorProduct.tmul_zero, smul_zero]
  · push Not at hbad
    rcases hbad with ⟨⟨a1, ⟨t1, ht1⟩⟩, ⟨a2, ⟨t2, ht2⟩⟩, ⟨a3, ⟨t3, ht3⟩⟩, ⟨a4, ⟨t4, ht4⟩⟩⟩
    have hsing : (m₁.natAbs = 1 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0) ∨
        (m₁ = 0 ∧ m₂.natAbs = 1 ∧ m₃ = 0 ∧ m₄ = 0) ∨
        (m₁ = 0 ∧ m₂ = 0 ∧ m₃.natAbs = 1 ∧ m₄ = 0) ∨
        (m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄.natAbs = 1) := by
      have : r₁ + r₂ + r₃ + (1 - r₁ - r₂ - r₃) = 1 := by omega
      have : m₁.natAbs + m₂.natAbs + m₃.natAbs + m₄.natAbs ≤ 1 := by omega
      have h10 : r₁ = 0 ∨ r₁ = 1 := by omega
      have h20 : r₂ = 0 ∨ r₂ = 1 := by omega
      have h30 : r₃ = 0 ∨ r₃ = 1 := by omega
      rcases h10 with rfl | rfl <;> rcases h20 with rfl | rfl <;> rcases h30 with rfl | rfl <;>
        omega
    rw [rectIntSum4_vanish_single hT hK hLK h4 hsing, mul_zero, zero_smul]

private lemma sideband1_parity {r : ℕ} {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1)
    (he : Even ((r : ℤ) - m)) :
    (r % 2 = 0 ∧ m = 0) ∨ (r % 2 = 1 ∧ (m = 1 ∨ m = -1)) := by
  rcases he with ⟨t, ht⟩; omega

private lemma sideband1_even {r : ℕ} {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1)
    (he : Even ((r : ℤ) - m)) (hpar : r % 2 = 0) : m = 0 := by
  rcases sideband1_parity hm he with ⟨_, h⟩ | ⟨ho, _⟩
  · exact h
  · omega

private lemma sideband1_odd {r : ℕ} {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1)
    (he : Even ((r : ℤ) - m)) (hpar : r % 2 = 1) : m = 1 ∨ m = -1 := by
  rcases sideband1_parity hm he with ⟨ho, _⟩ | ⟨_, h⟩
  · omega
  · exact h

private lemma add_sub3_eq {n r₁ r₂ r₃ : ℕ} (h1 : r₁ ≤ n) (h2 : r₂ ≤ n - r₁)
    (h3 : r₃ ≤ n - r₁ - r₂) : r₁ + r₂ + r₃ + (n - r₁ - r₂ - r₃) = n := by omega

private lemma parity4_sum2 {r₁ r₂ r₃ r₄ : ℕ} (h : r₁ + r₂ + r₃ + r₄ = 2) :
    (r₁ % 2 = 0 ∧ r₂ % 2 = 0 ∧ r₃ % 2 = 0 ∧ r₄ % 2 = 0) ∨
    (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 0 ∧ r₄ = 0) ∨
    (r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 1 ∧ r₄ = 1) ∨
    (r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ r₄ = 0) ∨
    (r₁ = 1 ∧ r₂ = 0 ∧ r₃ = 0 ∧ r₄ = 1) ∨
    (r₁ = 1 ∧ r₂ = 0 ∧ r₃ = 1 ∧ r₄ = 0) ∨
    (r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 0 ∧ r₄ = 1) := by
  have h1 : r₁ ≤ 2 := by omega
  have h2 : r₂ ≤ 2 - r₁ := by omega
  have h3 : r₃ ≤ 2 - r₁ - r₂ := by omega
  have h4 : r₄ = 2 - r₁ - r₂ - r₃ := by omega
  subst h4
  interval_cases r₁ <;> interval_cases r₂ <;> interval_cases r₃ <;> decide

private lemma parity4_sum3 {r₁ r₂ r₃ r₄ : ℕ} (h : r₁ + r₂ + r₃ + r₄ = 3) :
    (r₁ % 2 = 1 ∧ r₂ % 2 = 0 ∧ r₃ % 2 = 0 ∧ r₄ % 2 = 0) ∨
    (r₁ % 2 = 0 ∧ r₂ % 2 = 1 ∧ r₃ % 2 = 0 ∧ r₄ % 2 = 0) ∨
    (r₁ % 2 = 0 ∧ r₂ % 2 = 0 ∧ r₃ % 2 = 1 ∧ r₄ % 2 = 0) ∨
    (r₁ % 2 = 0 ∧ r₂ % 2 = 0 ∧ r₃ % 2 = 0 ∧ r₄ % 2 = 1) ∨
    (r₁ = 1 ∧ r₂ = 0 ∧ r₃ = 1 ∧ r₄ = 1) ∨
    (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 0 ∧ r₄ = 1) ∨
    (r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ r₄ = 1) ∨
    (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 1 ∧ r₄ = 0) := by
  have h1 : r₁ ≤ 3 := by omega
  have h2 : r₂ ≤ 3 - r₁ := by omega
  have h3 : r₃ ≤ 3 - r₁ - r₂ := by omega
  have h4 : r₄ = 3 - r₁ - r₂ - r₃ := by omega
  subst h4
  interval_cases r₁ <;> interval_cases r₂ <;> interval_cases r₃ <;> decide

/-- Pure-arithmetic classification for `r = 2` surviving/vanishing sideband tuples. -/
private lemma order2_cases_of_parity {r₁ r₂ r₃ : ℕ} {m₁ m₂ m₃ m₄ : ℤ}
    (h1 : r₁ ≤ 2) (h2 : r₂ ≤ 2 - r₁) (h3 : r₃ ≤ 2 - r₁ - r₂)
    (hm1 : -1 ≤ m₁ ∧ m₁ ≤ 1) (hm2 : -1 ≤ m₂ ∧ m₂ ≤ 1)
    (hm3 : -1 ≤ m₃ ∧ m₃ ≤ 1) (hm4 : -1 ≤ m₄ ∧ m₄ ≤ 1)
    (e1 : Even ((r₁ : ℤ) - m₁)) (e2 : Even ((r₂ : ℤ) - m₂))
    (e3 : Even ((r₃ : ℤ) - m₃)) (e4 : Even (((2 - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))
    (hnot : ¬ ((r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 0 ∧ ((m₁ = 1 ∧ m₂ = -1) ∨ (m₁ = -1 ∧ m₂ = 1)) ∧
          m₃ = 0 ∧ m₄ = 0) ∨
        (r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 1 ∧ m₁ = 0 ∧ m₂ = 0 ∧ ((m₃ = 1 ∧ m₄ = -1) ∨ (m₃ = -1 ∧ m₄ = 1))) ∨
        (r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₁ = 0 ∧ ((m₂ = 1 ∧ m₃ = -1) ∨ (m₂ = -1 ∧ m₃ = 1)) ∧ m₄ = 0) ∨
        (r₁ = 1 ∧ r₂ = 0 ∧ r₃ = 0 ∧ ((m₁ = 1 ∧ m₄ = -1) ∨ (m₁ = -1 ∧ m₄ = 1)) ∧
          m₂ = 0 ∧ m₃ = 0))) :
    (m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0) ∨
    (m₁.natAbs = 1 ∧ m₂ = 0 ∧ m₃.natAbs = 1 ∧ m₄ = 0) ∨
    (m₁ = 0 ∧ m₂.natAbs = 1 ∧ m₃ = 0 ∧ m₄.natAbs = 1) ∨
    ((m₁ = 1 ∧ m₂ = 1 ∧ m₃ = 0 ∧ m₄ = 0) ∨ (m₁ = -1 ∧ m₂ = -1 ∧ m₃ = 0 ∧ m₄ = 0)) ∨
    ((m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 1 ∧ m₄ = 1) ∨ (m₁ = 0 ∧ m₂ = 0 ∧ m₃ = -1 ∧ m₄ = -1)) ∨
    ((m₁ = 0 ∧ m₂ = 1 ∧ m₃ = 1 ∧ m₄ = 0) ∨ (m₁ = 0 ∧ m₂ = -1 ∧ m₃ = -1 ∧ m₄ = 0)) ∨
    ((m₁ = 1 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 1) ∨ (m₁ = -1 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = -1)) := by
  have hsum : r₁ + r₂ + r₃ + (2 - r₁ - r₂ - r₃) = 2 := add_sub3_eq h1 h2 h3
  rcases parity4_sum2 hsum with ⟨o1, o2, o3, o4⟩ | ⟨rfl, rfl, rfl, h4⟩ |
      ⟨rfl, rfl, rfl, h4⟩ | ⟨rfl, rfl, rfl, h4⟩ | ⟨rfl, rfl, rfl, h4⟩ |
      ⟨rfl, rfl, rfl, h4⟩ | ⟨rfl, rfl, rfl, h4⟩
  · exact Or.inl ⟨sideband1_even hm1 e1 o1, sideband1_even hm2 e2 o2,
      sideband1_even hm3 e3 o3, sideband1_even hm4 e4 o4⟩
  · have h3m : m₃ = 0 := sideband1_even hm3 e3 rfl
    have h4m : m₄ = 0 := sideband1_even hm4 e4 (by rw [h4])
    subst h3m; subst h4m
    rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;>
      rcases sideband1_odd hm2 e2 rfl with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩) hnot
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
  · have h1m : m₁ = 0 := sideband1_even hm1 e1 rfl
    have h2m : m₂ = 0 := sideband1_even hm2 e2 rfl
    subst h1m; subst h2m
    rcases sideband1_odd hm3 e3 rfl with rfl | rfl <;>
      rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
    · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)) hnot
    · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩)) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))
  · have h1m : m₁ = 0 := sideband1_even hm1 e1 rfl
    have h4m : m₄ = 0 := sideband1_even hm4 e4 (by rw [h4])
    subst h1m; subst h4m
    rcases sideband1_odd hm2 e2 rfl with rfl | rfl <;>
      rcases sideband1_odd hm3 e3 rfl with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩))) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩))) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))
  · have h2m : m₂ = 0 := sideband1_even hm2 e2 rfl
    have h3m : m₃ = 0 := sideband1_even hm3 e3 rfl
    subst h2m; subst h3m
    rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;>
      rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩))) hnot
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩))) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))))
  · exact Or.inr (Or.inl
      ⟨by rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;> decide,
       sideband1_even hm2 e2 rfl,
       by rcases sideband1_odd hm3 e3 rfl with rfl | rfl <;> decide,
       sideband1_even hm4 e4 (by rw [h4])⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨sideband1_even hm1 e1 rfl,
       by rcases sideband1_odd hm2 e2 rfl with rfl | rfl <;> decide,
       sideband1_even hm3 e3 rfl,
       by rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl <;> decide⟩))

/-- Pure-arithmetic classification for `r = 3` surviving/vanishing sideband tuples. -/
private lemma order3_cases_of_parity {r₁ r₂ r₃ : ℕ} {m₁ m₂ m₃ m₄ : ℤ}
    (h1 : r₁ ≤ 3) (h2 : r₂ ≤ 3 - r₁) (h3 : r₃ ≤ 3 - r₁ - r₂)
    (hm1 : -1 ≤ m₁ ∧ m₁ ≤ 1) (hm2 : -1 ≤ m₂ ∧ m₂ ≤ 1)
    (hm3 : -1 ≤ m₃ ∧ m₃ ≤ 1) (hm4 : -1 ≤ m₄ ∧ m₄ ≤ 1)
    (e1 : Even ((r₁ : ℤ) - m₁)) (e2 : Even ((r₂ : ℤ) - m₂))
    (e3 : Even ((r₃ : ℤ) - m₃)) (e4 : Even (((3 - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))
    (hnot : ¬ ((r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₁ = 0 ∧
          ((m₂ = 1 ∧ m₃ = 1 ∧ m₄ = -1) ∨ (m₂ = 1 ∧ m₃ = -1 ∧ m₄ = 1) ∨
           (m₂ = -1 ∧ m₃ = -1 ∧ m₄ = 1) ∨ (m₂ = -1 ∧ m₃ = 1 ∧ m₄ = -1))) ∨
        (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₄ = 0 ∧
          ((m₁ = 1 ∧ m₂ = -1 ∧ m₃ = 1) ∨ (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = 1) ∨
           (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = -1) ∨ (m₁ = 1 ∧ m₂ = -1 ∧ m₃ = -1))))) :
    ((m₁.natAbs = 1 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄ = 0) ∨
     (m₁ = 0 ∧ m₂.natAbs = 1 ∧ m₃ = 0 ∧ m₄ = 0) ∨
     (m₁ = 0 ∧ m₂ = 0 ∧ m₃.natAbs = 1 ∧ m₄ = 0) ∨
     (m₁ = 0 ∧ m₂ = 0 ∧ m₃ = 0 ∧ m₄.natAbs = 1)) ∨
    (m₁.natAbs = 1 ∧ m₂ = 0 ∧ m₃.natAbs = 1 ∧ m₄.natAbs = 1) ∨
    (m₁.natAbs = 1 ∧ m₂.natAbs = 1 ∧ m₃ = 0 ∧ m₄.natAbs = 1) ∨
    (m₁ = 0 ∧ ((m₂ = 1 ∧ m₃ = 1 ∧ m₄ = 1) ∨ (m₂ = -1 ∧ m₃ = -1 ∧ m₄ = -1) ∨
               (m₂ = -1 ∧ m₃ = 1 ∧ m₄ = 1) ∨ (m₂ = 1 ∧ m₃ = -1 ∧ m₄ = -1))) ∨
    (m₄ = 0 ∧ ((m₁ = 1 ∧ m₂ = 1 ∧ m₃ = 1) ∨ (m₁ = -1 ∧ m₂ = -1 ∧ m₃ = -1) ∨
               (m₁ = 1 ∧ m₂ = 1 ∧ m₃ = -1) ∨ (m₁ = -1 ∧ m₂ = -1 ∧ m₃ = 1))) := by
  have hsum : r₁ + r₂ + r₃ + (3 - r₁ - r₂ - r₃) = 3 := add_sub3_eq h1 h2 h3
  rcases parity4_sum3 hsum with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩ |
      ⟨o1, o2, o3, o4⟩ | ⟨rfl, rfl, rfl, h4⟩ | ⟨rfl, rfl, rfl, h4⟩ |
      ⟨rfl, rfl, rfl, h4⟩ | ⟨rfl, rfl, rfl, h4⟩
  · exact Or.inl (Or.inl ⟨by rcases sideband1_odd hm1 e1 o1 with rfl | rfl <;> decide,
      sideband1_even hm2 e2 o2, sideband1_even hm3 e3 o3, sideband1_even hm4 e4 o4⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨sideband1_even hm1 e1 o1,
      by rcases sideband1_odd hm2 e2 o2 with rfl | rfl <;> decide,
      sideband1_even hm3 e3 o3, sideband1_even hm4 e4 o4⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨sideband1_even hm1 e1 o1, sideband1_even hm2 e2 o2,
      by rcases sideband1_odd hm3 e3 o3 with rfl | rfl <;> decide, sideband1_even hm4 e4 o4⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨sideband1_even hm1 e1 o1, sideband1_even hm2 e2 o2,
      sideband1_even hm3 e3 o3, by rcases sideband1_odd hm4 e4 o4 with rfl | rfl <;> decide⟩)))
  · exact Or.inr (Or.inl ⟨by rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;> decide,
      sideband1_even hm2 e2 rfl,
      by rcases sideband1_odd hm3 e3 rfl with rfl | rfl <;> decide,
      by rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl <;> decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;> decide,
      by rcases sideband1_odd hm2 e2 rfl with rfl | rfl <;> decide,
      sideband1_even hm3 e3 rfl,
      by rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl <;> decide⟩))
  · have h1m : m₁ = 0 := sideband1_even hm1 e1 rfl
    subst h1m
    rcases sideband1_odd hm2 e2 rfl with rfl | rfl <;>
      rcases sideband1_odd hm3 e3 rfl with rfl | rfl <;>
      rcases sideband1_odd hm4 e4 (by rw [h4]) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)))
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩) hnot
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩)))
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩) hnot
    · exact absurd (Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)))
  · have h4m : m₄ = 0 := sideband1_even hm4 e4 (by rw [h4])
    subst h4m
    rcases sideband1_odd hm1 e1 rfl with rfl | rfl <;>
      rcases sideband1_odd hm2 e2 rfl with rfl | rfl <;>
      rcases sideband1_odd hm3 e3 rfl with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩)))
    · exact absurd (Or.inr ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩) hnot
    · exact absurd (Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩) hnot
    · exact absurd (Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩) hnot
    · exact absurd (Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩) hnot
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩)))

/-- Flat non-dependent product domain for collapsing 7-fold rectangular `P_4` sums. -/
private def prodDomain4 (r : ℕ) : Finset (((ℕ × ℕ) × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) :=
  ((Finset.range (r + 1) ×ˢ Finset.range (r + 1)) ×ˢ Finset.range (r + 1)) ×ˢ
    ((sidebandSet 1 ×ˢ sidebandSet 1) ×ˢ (sidebandSet 1 ×ˢ sidebandSet 1))

private lemma sum_range3_m4 {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → M) :
    (∑ r₁ ∈ Finset.range (r + 1), ∑ r₂ ∈ Finset.range (r + 1 - r₁),
      ∑ r₃ ∈ Finset.range (r + 1 - r₁ - r₂),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
          f r₁ r₂ r₃ m₁ m₂ m₃ m₄) =
    ∑ x ∈ prodDomain4 r,
      if x.1.1.2 < r + 1 - x.1.1.1 ∧ x.1.2 < r + 1 - x.1.1.1 - x.1.1.2 then
        f x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
      else 0 := by
  have hpad : ∀ r₁ ∈ Finset.range (r + 1),
      (∑ r₂ ∈ Finset.range (r + 1 - r₁), ∑ r₃ ∈ Finset.range (r + 1 - r₁ - r₂),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
          f r₁ r₂ r₃ m₁ m₂ m₃ m₄) =
      ∑ r₂ ∈ Finset.range (r + 1), ∑ r₃ ∈ Finset.range (r + 1),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
          if r₂ < r + 1 - r₁ ∧ r₃ < r + 1 - r₁ - r₂ then f r₁ r₂ r₃ m₁ m₂ m₃ m₄ else 0 := by
    intro r₁ _
    rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le (r + 1) r₁))]
    · refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
      have h2 := Finset.mem_range.mp hr₂
      rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le (r + 1 - r₁) r₂ |>.trans
        (Nat.sub_le (r + 1) r₁)))]
      · refine Finset.sum_congr rfl fun r₃ hr₃ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        simp [h2, Finset.mem_range.mp hr₃]
      · intro r₃ _ hnot3
        refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        split_ifs with hlt
        · exact absurd (Finset.mem_range.mpr hlt.2) hnot3
        · rfl
    · intro r₂ _ hnot2
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with hlt
      · exact absurd (Finset.mem_range.mpr hlt.1) hnot2
      · rfl
  rw [Finset.sum_congr rfl hpad]
  simp only [prodDomain4, Finset.sum_product]

private def z4Term (K L : ℤ) (Ω T : ℝ) (r r₁ r₂ r₃ : ℕ) (m₁ m₂ m₃ m₄ : ℤ) : CompositeOp :=
  Complex.I • (((-Complex.I * (Ω : ℂ)) ^ 4 * rectIntSum4 K L T m₁ m₂ m₃ m₄) •
    ((spinJm m₁ * spinJm m₂ * spinJm m₃ * spinJm m₄) ⊗ₜ[ℂ]
      (sidebandCoeff m₁ r₁ * sidebandCoeff m₂ r₂ * sidebandCoeff m₃ r₃ *
        sidebandCoeff m₄ (r - r₁ - r₂ - r₃))))

private lemma rectIntSum4_eq_zero_of_cub {K L : ℤ} {T : ℝ} (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K)
    (h4 : 4 * (K - L) < K) {m₁ m₂ m₃ m₄ : ℤ}
    (hq : m₁ + m₂ ≠ 0 ∨ m₃ + m₄ ≠ 0 ∨ (m₁ = 0 ∧ m₂ = 0) ∨ (m₃ = 0 ∧ m₄ = 0))
    (hc : rectCubSum4 K L m₁ m₂ m₃ m₄ = 0) : rectIntSum4 K L T m₁ m₂ m₃ m₄ = 0 := by
  rw [rectIntSum4_eq_split hT hK hLK h4, rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 hq, hc]
  simp

private lemma rectIntSum4_eq_zero_of_cub_neg {K L : ℤ} {T : ℝ} (hT : T ≠ 0) (hK : 0 < K)
    (hLK : L < K) (h4 : 4 * (K - L) < K) {m₁ m₂ m₃ m₄ : ℤ}
    (hq : m₁ + m₂ ≠ 0 ∨ m₃ + m₄ ≠ 0 ∨ (m₁ = 0 ∧ m₂ = 0) ∨ (m₃ = 0 ∧ m₄ = 0))
    (hc : rectCubSum4 K L (-m₁) (-m₂) (-m₃) (-m₄) = 0) : rectIntSum4 K L T m₁ m₂ m₃ m₄ = 0 :=
  rectIntSum4_eq_zero_of_cub hT hK hLK h4 hq (by
    have hneg := rectCubSum4_neg K L (-m₁) (-m₂) (-m₃) (-m₄)
    simpa [hc] using hneg)

private lemma z4Term_eq_zero_of_bad {K L : ℤ} {Ω T : ℝ} {r r₁ r₂ r₃ : ℕ} {m₁ m₂ m₃ m₄ : ℤ}
    (hbad : (r₁ < m₁.natAbs ∨ ¬ Even ((r₁ : ℤ) - m₁)) ∨
      (r₂ < m₂.natAbs ∨ ¬ Even ((r₂ : ℤ) - m₂)) ∨
      (r₃ < m₃.natAbs ∨ ¬ Even ((r₃ : ℤ) - m₃)) ∨
      (r - r₁ - r₂ - r₃ < m₄.natAbs ∨ ¬ Even (((r - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))) :
    z4Term K L Ω T r r₁ r₂ r₃ m₁ m₂ m₃ m₄ = 0 := by
  unfold z4Term
  rcases hbad with (h | h) | (h | h) | (h | h) | (h | h)
  · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, zero_mul, zero_mul, zero_mul,
      TensorProduct.tmul_zero, smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_odd_diff h, zero_mul, zero_mul, zero_mul,
      TensorProduct.tmul_zero, smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, zero_mul,
      TensorProduct.tmul_zero, smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, zero_mul, zero_mul,
      TensorProduct.tmul_zero, smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, zero_mul, TensorProduct.tmul_zero,
      smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, zero_mul, TensorProduct.tmul_zero,
      smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_lt_natAbs h, mul_zero, TensorProduct.tmul_zero,
      smul_zero, smul_zero]
  · rw [sidebandCoeff_eq_zero_of_odd_diff h, mul_zero, TensorProduct.tmul_zero,
      smul_zero, smul_zero]

private lemma magnusZ4_order2_collapse {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 2 =
      (z4Term K L Ω T 2 1 1 0 1 (-1) 0 0 + z4Term K L Ω T 2 1 1 0 (-1) 1 0 0) +
      (z4Term K L Ω T 2 0 0 1 0 0 1 (-1) + z4Term K L Ω T 2 0 0 1 0 0 (-1) 1) +
      (z4Term K L Ω T 2 0 1 1 0 1 (-1) 0 + z4Term K L Ω T 2 0 1 1 0 (-1) 1 0) +
      (z4Term K L Ω T 2 1 0 0 1 0 0 (-1) + z4Term K L Ω T 2 1 0 0 (-1) 0 0 1) := by
  obtain ⟨h0000, _, _, _, _, h1100, h0011, h0110, h1001, _⟩ := rectCubSum4_vanish_tuples hK hLK h4
  have hvan : ∀ r₁ ∈ Finset.range 3, ∀ r₂ ∈ Finset.range (3 - r₁),
      ∀ r₃ ∈ Finset.range (3 - r₁ - r₂),
      ∀ m₁ ∈ sidebandSet 1, ∀ m₂ ∈ sidebandSet 1, ∀ m₃ ∈ sidebandSet 1, ∀ m₄ ∈ sidebandSet 1,
      ¬ ((r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 0 ∧ ((m₁ = 1 ∧ m₂ = -1) ∨ (m₁ = -1 ∧ m₂ = 1)) ∧ m₃ = 0 ∧ m₄ = 0) ∨
         (r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 1 ∧ m₁ = 0 ∧ m₂ = 0 ∧ ((m₃ = 1 ∧ m₄ = -1) ∨ (m₃ = -1 ∧ m₄ = 1))) ∨
         (r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₁ = 0 ∧ ((m₂ = 1 ∧ m₃ = -1) ∨ (m₂ = -1 ∧ m₃ = 1)) ∧ m₄ = 0) ∨
         (r₁ = 1 ∧ r₂ = 0 ∧ r₃ = 0 ∧ ((m₁ = 1 ∧ m₄ = -1) ∨ (m₁ = -1 ∧ m₄ = 1)) ∧ m₂ = 0 ∧ m₃ = 0)) →
      z4Term K L Ω T 2 r₁ r₂ r₃ m₁ m₂ m₃ m₄ = 0 := by
    intro r₁ hr₁ r₂ hr₂ r₃ hr₃ m₁ hm₁ m₂ hm₂ m₃ hm₃ m₄ hm₄ hnot
    have h1 : r₁ ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
    have h2 : r₂ ≤ 2 - r₁ := by have := Finset.mem_range.mp hr₂; omega
    have h3 : r₃ ≤ 2 - r₁ - r₂ := by have := Finset.mem_range.mp hr₃; omega
    simp only [mem_sidebandSet] at hm₁ hm₂ hm₃ hm₄
    by_cases hbad : (r₁ < m₁.natAbs ∨ ¬ Even ((r₁ : ℤ) - m₁)) ∨
        (r₂ < m₂.natAbs ∨ ¬ Even ((r₂ : ℤ) - m₂)) ∨
        (r₃ < m₃.natAbs ∨ ¬ Even ((r₃ : ℤ) - m₃)) ∨
        (2 - r₁ - r₂ - r₃ < m₄.natAbs ∨ ¬ Even (((2 - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))
    · exact z4Term_eq_zero_of_bad hbad
    · unfold z4Term
      push Not at hbad
      rcases hbad with ⟨⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩, ⟨_, e4⟩⟩
      have hcases := order2_cases_of_parity h1 h2 h3 hm₁ hm₂ hm₃ hm₄ e1 e2 e3 e4 hnot
      rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h1a, rfl, h3a, rfl⟩ | ⟨rfl, h2a, rfl, h4a⟩ |
          (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) |
          (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rw [rectIntSum4_eq_split hT hK hLK h4,
          rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          h0000]; simp
      · have hsp : spinJm m₁ * spinJm 0 * spinJm m₃ * spinJm 0 = 0 := by
          have ho : ∀ m : ℤ, m.natAbs = 1 → spinJm m = Complex.I • spinJy := fun m hm ↦ by
            rw [spinJm_eq_ite]; rcases Int.natAbs_eq_iff.mp hm with rfl | rfl <;> simp
          rw [ho m₁ h1a, ho m₃ h3a, spinJm_eq_ite 0]
          simp only [Even.zero, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
            spinJy_mul_spinJx_mul_spinJy, zero_mul, smul_zero]
        rw [hsp, TensorProduct.zero_tmul, smul_zero, smul_zero]
      · have hsp : spinJm 0 * spinJm m₂ * spinJm 0 * spinJm m₄ = 0 := by
          have ho : ∀ m : ℤ, m.natAbs = 1 → spinJm m = Complex.I • spinJy := fun m hm ↦ by
            rw [spinJm_eq_ite]; rcases Int.natAbs_eq_iff.mp hm with rfl | rfl <;> simp
          rw [ho m₂ h2a, ho m₄ h4a, spinJm_eq_ite 0]
          simp only [Even.zero, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
            spinJx_mul_spinJy_mul_spinJx, zero_mul, smul_zero]
        rw [hsp, TensorProduct.zero_tmul, smul_zero, smul_zero]
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h1100]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h1100)]; simp
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inr (Or.inl (by decide))) h0011]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inr (Or.inl (by decide)))
          (by simpa using h0011)]; simp
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h0110]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h0110)]; simp
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h1001]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h1001)]; simp
  let T8 : Finset (((ℕ × ℕ) × ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) :=
    {(((1, 1), 0), ((1, -1), (0, 0))), (((1, 1), 0), ((-1, 1), (0, 0))),
     (((0, 0), 1), ((0, 0), (1, -1))), (((0, 0), 1), ((0, 0), (-1, 1))),
     (((0, 1), 1), ((0, 1), (-1, 0))), (((0, 1), 1), ((0, -1), (1, 0))),
     (((1, 0), 0), ((1, 0), (0, -1))), (((1, 0), 0), ((-1, 0), (0, 1)))}
  rw [magnusZ4Coeff_rect_eq_I_smul_P4 hT hK hLK h4 (by omega), dysonP4Coeff_rect_factor,
    Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  change (∑ r₁ ∈ Finset.range 3, ∑ r₂ ∈ Finset.range (3 - r₁), ∑ r₃ ∈ Finset.range (3 - r₁ - r₂),
    ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
      z4Term K L Ω T 2 r₁ r₂ r₃ m₁ m₂ m₃ m₄) = _
  have hT8_sub : T8 ⊆ prodDomain4 2 := by
    intro x hx
    simp only [T8, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [prodDomain4, Finset.mem_product, Finset.mem_range, mem_sidebandSet]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [sum_range3_m4 2 (z4Term K L Ω T 2), ← Finset.sum_subset hT8_sub]
  · simp only [T8, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Prod.mk.injEq, Nat.reduceEqDiff, Int.reduceNeg,
      show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 0 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ -1 by decide,
      and_false, false_and, or_self, not_false_eq_true,
      show (1 : ℕ) < 2 + 1 - 1 ∧ (0 : ℕ) < 2 + 1 - 1 - 1 by decide,
      show (0 : ℕ) < 2 + 1 - 0 ∧ (1 : ℕ) < 2 + 1 - 0 - 0 by decide,
      show (0 : ℕ) < 2 + 1 - 1 ∧ (0 : ℕ) < 2 + 1 - 1 - 0 by decide]
    abel
  · intro x hx hnot
    simp only [prodDomain4, Finset.mem_product] at hx
    rcases hx with ⟨⟨⟨hr₁, _⟩, _⟩, ⟨hm₁, hm₂⟩, ⟨hm₃, hm₄⟩⟩
    split_ifs with hlt
    · refine hvan x.1.1.1 hr₁ x.1.1.2 (Finset.mem_range.mpr hlt.1) x.1.2
        (Finset.mem_range.mpr hlt.2) x.2.1.1 hm₁ x.2.1.2 hm₂ x.2.2.1 hm₃ x.2.2.2 hm₄ ?_
      intro hok
      apply hnot
      simp only [T8, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases hok with ⟨h1, h2, h3, ⟨h4', h5'⟩ | ⟨h4', h5'⟩, h6, h7⟩ |
        ⟨h1, h2, h3, h4', h5', ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ |
        ⟨h1, h2, h3, h4', ⟨h5', h6⟩ | ⟨h5', h6⟩, h7⟩ |
        ⟨h1, h2, h3, ⟨h4', h5'⟩ | ⟨h4', h5'⟩, h6, h7⟩ <;> simp [h1, h2, h3, h4', h5', h6, h7]
    · rfl

/-- **Table I, Rows 7 & 8 (`Z_4^{(m=1)}`, order `η^2`, `main.tex:435–442, 540`)**:
`Z_4^{[2]}(|m| ≤ 1) =
  - (K Ω^4 T^4 / (4 π^3 L^2 (K^2 - 4 L^2))) J_z^2 ⊗ 1 +
    (K Ω^4 T^4 / (4 π^3 L^2 (K^2 - L^2))) J_y^2 ⊗ 1`. -/
theorem magnusZ4_rect_order_two {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 2 =
      (-((K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
        (4 * (Real.pi : ℂ) ^ 3 * (L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2)))) •
        ((spinJz ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) +
      ((K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
        (4 * (Real.pi : ℂ) ^ 3 * (L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))) •
        ((spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨hL, _, _, _, _, hK2L2, hK24L2, _, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  obtain ⟨h1m100, h001m1, h01m10, h100m1, _⟩ := rectCubSum4_nonzero_tuples hK hLK h4
  set P : ℂ := (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)
  set c₁ : ℂ := (K : ℂ) / ((L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  set c₂ : ℂ := (K : ℂ) / ((L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2))
  have hPfac : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
      (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3))) = -P := by
    dsimp only [P]; field_simp [hpi]; ring_nf; simp
  have hJ0 : spinJm 0 = spinJx := by rw [spinJm_eq_ite]; simp
  have hJ1 : spinJm 1 = Complex.I • spinJy := by rw [spinJm_eq_ite]; simp
  have hJm1 : spinJm (-1) = Complex.I • spinJy := by rw [spinJm_eq_ite]; simp
  have hpair_eval : ∀ (S : TwoQubitOp) (c : ℂ),
      (-P * c) • ((-S) ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 1)) +
      (-P * (-c)) • ((-S) ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) =
      (P * c) • (S ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
    intro S c
    rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul, smul_neg, smul_neg, ← neg_smul, ← neg_smul]
    calc
      (-(-P * c)) • (S ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 1)) +
        (-(-P * (-c))) • (S ⊗ₜ[ℂ] (sidebandCoeff (-1) 1 * sidebandCoeff 1 1))
        = (P * c) • (S ⊗ₜ[ℂ] (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
            sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) := by
          rw [TensorProduct.tmul_sub, smul_sub]
          have ha : -(-P * c) = P * c := by ring
          have hb : -(-P * (-c)) = -(P * c) := by ring
          rw [ha, hb, neg_smul]; abel
      _ = (P * c) • (S ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by rw [sideband_m1_order2_comm]
  have hp1 : z4Term K L Ω T 2 1 1 0 1 (-1) 0 0 + z4Term K L Ω T 2 1 1 0 (-1) 1 0 0 =
      (P * c₁) • ((spinJy ^ 2 * spinJx ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
      h1m100, show rectCubSum4 K L (-1) 1 0 0 = -c₁ by
        have := rectCubSum4_neg K L 1 (-1) 0 0; simpa [h1m100] using this]
    simp only [show (2 : ℕ) - 1 - 1 - 0 = 0 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1,
      sidebandCoeff_zero_zero, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    rw [show -(spinJy * spinJy) * spinJx * spinJx = -(spinJy ^ 2 * spinJx ^ 2) by
      rw [sq, sq]; noncomm_ring]
    have hsc1 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (c₁ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -P * c₁ := by
      rw [← hPfac]; ring
    have hsc2 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (-c₁ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -P * (-c₁) := by
      rw [← hPfac]; ring
    rw [hsc1, hsc2]
    exact hpair_eval (spinJy ^ 2 * spinJx ^ 2) c₁
  have hp2 : z4Term K L Ω T 2 0 0 1 0 0 1 (-1) + z4Term K L Ω T 2 0 0 1 0 0 (-1) 1 =
      (P * c₁) • ((spinJx ^ 2 * spinJy ^ 2) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      h001m1, show rectCubSum4 K L 0 0 (-1) 1 = -c₁ by
        have := rectCubSum4_neg K L 0 0 1 (-1); simpa [h001m1] using this]
    simp only [show (2 : ℕ) - 0 - 0 - 1 = 1 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1,
      sidebandCoeff_zero_zero, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    rw [show -(spinJx * spinJx * spinJy * spinJy) = -(spinJx ^ 2 * spinJy ^ 2) by
      rw [sq, sq]; noncomm_ring]
    have hsc1 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (c₁ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -P * c₁ := by
      rw [← hPfac]; ring
    have hsc2 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (-c₁ * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -P * (-c₁) := by
      rw [← hPfac]; ring
    rw [hsc1, hsc2]
    exact hpair_eval (spinJx ^ 2 * spinJy ^ 2) c₁
  have hp3 : z4Term K L Ω T 2 0 1 1 0 1 (-1) 0 + z4Term K L Ω T 2 0 1 1 0 (-1) 1 0 =
      (P * (-2 * c₂)) • ((spinJx * spinJy ^ 2 * spinJx) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      h01m10, show rectCubSum4 K L 0 (-1) 1 0 = -(-2 * c₂) by
        have := rectCubSum4_neg K L 0 1 (-1) 0; simpa [h01m10] using this]
    simp only [show (2 : ℕ) - 0 - 1 - 1 = 0 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1,
      sidebandCoeff_zero_zero, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    rw [show -(spinJx * spinJy * spinJy) * spinJx = -(spinJx * spinJy ^ 2 * spinJx) by
      rw [sq]; noncomm_ring]
    have hsc1 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        ((-2 * c₂) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -P * (-2 * c₂) := by
      rw [← hPfac]; ring
    have hsc2 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (-(-2 * c₂) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) =
        -P * (-(-2 * c₂)) := by
      rw [← hPfac]; ring
    rw [hsc1, hsc2]
    exact hpair_eval (spinJx * spinJy ^ 2 * spinJx) (-2 * c₂)
  have hp4 : z4Term K L Ω T 2 1 0 0 1 0 0 (-1) + z4Term K L Ω T 2 1 0 0 (-1) 0 0 1 =
      (P * (2 * (c₁ - c₂))) • ((spinJy * spinJx ^ 2 * spinJy) ⊗ₜ[ℂ]
        (1 : Module.End ℂ FockSpace)) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      h100m1, show rectCubSum4 K L (-1) 0 0 1 = -(2 * (c₁ - c₂)) by
        have := rectCubSum4_neg K L 1 0 0 (-1); simpa [h100m1] using this]
    simp only [show (2 : ℕ) - 1 - 0 - 0 = 1 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1,
      sidebandCoeff_zero_zero, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    rw [show -(spinJy * spinJx * spinJx * spinJy) = -(spinJy * spinJx ^ 2 * spinJy) by
      rw [sq]; noncomm_ring]
    have hsc1 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        ((2 * (c₁ - c₂)) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) =
        -P * (2 * (c₁ - c₂)) := by
      rw [← hPfac]; ring
    have hsc2 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
        (-(2 * (c₁ - c₂)) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) =
        -P * (-(2 * (c₁ - c₂))) := by
      rw [← hPfac]; ring
    rw [hsc1, hsc2]
    exact hpair_eval (spinJy * spinJx ^ 2 * spinJy) (2 * (c₁ - c₂))
  rw [magnusZ4_order2_collapse hT hK hLK h4, hp1, hp2, hp3, hp4]
  have hpull : ∀ (a : ℂ) (X : TwoQubitOp),
      a • (X ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace)) = (a • X) ⊗ₜ[ℂ] (1 : Module.End ℂ FockSpace) :=
    fun a X ↦ (TensorProduct.smul_tmul' a X _).symm
  rw [hpull, hpull, hpull, hpull, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
    ← TensorProduct.add_tmul]
  have hspin_sum :
      (P * c₁) • (spinJy ^ 2 * spinJx ^ 2) + (P * c₁) • (spinJx ^ 2 * spinJy ^ 2) +
        (P * (-2 * c₂)) • (spinJx * spinJy ^ 2 * spinJx) +
        (P * (2 * (c₁ - c₂))) • (spinJy * spinJx ^ 2 * spinJy) =
      (-2 * P * c₂) • (spinJz ^ 2) + (2 * P * c₁) • (spinJy ^ 2) := by
    have hq1 := spin_quartic_Jy_sq
    have hq2 := spin_quartic_Jz_sq
    calc
      (P * c₁) • (spinJy ^ 2 * spinJx ^ 2) + (P * c₁) • (spinJx ^ 2 * spinJy ^ 2) +
          (P * (-2 * c₂)) • (spinJx * spinJy ^ 2 * spinJx) +
          (P * (2 * (c₁ - c₂))) • (spinJy * spinJx ^ 2 * spinJy)
        = (P * c₁) • (spinJx ^ 2 * spinJy ^ 2 + spinJy ^ 2 * spinJx ^ 2 +
            (2 : ℂ) • (spinJy * spinJx ^ 2 * spinJy)) +
          (-2 * P * c₂) • (spinJx * spinJy ^ 2 * spinJx + spinJy * spinJx ^ 2 * spinJy) := by
          simp only [smul_add, smul_smul]
          have ha : P * (2 * (c₁ - c₂)) = P * c₁ * 2 + (-2 * P * c₂) := by ring
          have hb : P * (-2 * c₂) = -2 * P * c₂ := by ring
          rw [ha, hb, add_smul]
          abel
      _ = (P * c₁) • ((2 : ℂ) • spinJy ^ 2) + (-2 * P * c₂) • (spinJz ^ 2) := by rw [hq1, hq2]
      _ = (-2 * P * c₂) • (spinJz ^ 2) + (2 * P * c₁) • (spinJy ^ 2) := by
          rw [smul_smul, add_comm]; congr 2; ring
  rw [hspin_sum, TensorProduct.add_tmul]
  have hK24L2_nf : (K : ℂ) ^ 2 - (L : ℂ) ^ 2 * 4 ≠ 0 := by
    intro h; apply hK24L2; linear_combination h
  have hsc_z : (-2 * P * c₂) =
      -((K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
        (4 * (Real.pi : ℂ) ^ 3 * (L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2))) := by
    dsimp only [P, c₂]
    field_simp [hpi, hL, hK24L2, hK24L2_nf]
    ring
  have hsc_y : (2 * P * c₁) =
      (K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
        (4 * (Real.pi : ℂ) ^ 3 * (L : ℂ) ^ 2 * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2)) := by
    dsimp only [P, c₁]
    field_simp [hpi, hL, hK2L2]
    ring
  rw [hsc_z, hsc_y, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']

private lemma z4Term3_vanish {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K)
    {r₁ r₂ r₃ : ℕ} (hr₁ : r₁ ∈ Finset.range 4) (hr₂ : r₂ ∈ Finset.range (4 - r₁))
    (hr₃ : r₃ ∈ Finset.range (4 - r₁ - r₂))
    {m₁ m₂ m₃ m₄ : ℤ} (hm₁ : m₁ ∈ sidebandSet 1) (hm₂ : m₂ ∈ sidebandSet 1)
    (hm₃ : m₃ ∈ sidebandSet 1) (hm₄ : m₄ ∈ sidebandSet 1)
    (hnot : ¬ ((r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₁ = 0 ∧
          ((m₂ = 1 ∧ m₃ = 1 ∧ m₄ = -1) ∨ (m₂ = 1 ∧ m₃ = -1 ∧ m₄ = 1) ∨
           (m₂ = -1 ∧ m₃ = -1 ∧ m₄ = 1) ∨ (m₂ = -1 ∧ m₃ = 1 ∧ m₄ = -1))) ∨
        (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₄ = 0 ∧
          ((m₁ = 1 ∧ m₂ = -1 ∧ m₃ = 1) ∨ (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = 1) ∨
           (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = -1) ∨ (m₁ = 1 ∧ m₂ = -1 ∧ m₃ = -1))))) :
    z4Term K L Ω T 3 r₁ r₂ r₃ m₁ m₂ m₃ m₄ = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h0111, h0m111, h1110, h11m10⟩ :=
    rectCubSum4_vanish_tuples hK hLK h4
  have h1 : r₁ ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  have h2 : r₂ ≤ 3 - r₁ := by have := Finset.mem_range.mp hr₂; omega
  have h3 : r₃ ≤ 3 - r₁ - r₂ := by have := Finset.mem_range.mp hr₃; omega
  simp only [mem_sidebandSet] at hm₁ hm₂ hm₃ hm₄
  by_cases hbad : (r₁ < m₁.natAbs ∨ ¬ Even ((r₁ : ℤ) - m₁)) ∨
      (r₂ < m₂.natAbs ∨ ¬ Even ((r₂ : ℤ) - m₂)) ∨
      (r₃ < m₃.natAbs ∨ ¬ Even ((r₃ : ℤ) - m₃)) ∨
      (3 - r₁ - r₂ - r₃ < m₄.natAbs ∨ ¬ Even (((3 - r₁ - r₂ - r₃ : ℕ) : ℤ) - m₄))
  · exact z4Term_eq_zero_of_bad hbad
  · unfold z4Term
    push Not at hbad
    rcases hbad with ⟨⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩, ⟨_, e4⟩⟩
    have hcases := order3_cases_of_parity h1 h2 h3 hm₁ hm₂ hm₃ hm₄ e1 e2 e3 e4 hnot
    rcases hcases with hsing | ⟨h1a, rfl, h3a, h4a⟩ | ⟨h1a, h2a, rfl, h4a⟩ |
        ⟨rfl, hleft⟩ | ⟨rfl, hright⟩
    · rw [rectIntSum4_vanish_single hT hK hLK h4 hsing, mul_zero, zero_smul, smul_zero]
    · have hsp : spinJm m₁ * spinJm 0 * spinJm m₃ * spinJm m₄ = 0 := by
        have ho : ∀ m : ℤ, m.natAbs = 1 → spinJm m = Complex.I • spinJy := fun m hm ↦ by
          rw [spinJm_eq_ite]; rcases Int.natAbs_eq_iff.mp hm with rfl | rfl <;> simp
        rw [ho m₁ h1a, ho m₃ h3a, ho m₄ h4a, spinJm_eq_ite 0]
        simp only [Even.zero, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
          spinJy_mul_spinJx_mul_spinJy, zero_mul, smul_zero]
      rw [hsp, TensorProduct.zero_tmul, smul_zero, smul_zero]
    · have hsp : spinJm m₁ * spinJm m₂ * spinJm 0 * spinJm m₄ = 0 := by
        have ho : ∀ m : ℤ, m.natAbs = 1 → spinJm m = Complex.I • spinJy := fun m hm ↦ by
          rw [spinJm_eq_ite]; rcases Int.natAbs_eq_iff.mp hm with rfl | rfl <;> simp
        rw [ho m₁ h1a, ho m₂ h2a, ho m₄ h4a, spinJm_eq_ite 0]
        simp only [Even.zero, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [show spinJy * spinJy * spinJx * spinJy = spinJy * (spinJy * spinJx * spinJy) by
          noncomm_ring, spinJy_mul_spinJx_mul_spinJy, mul_zero, smul_zero]
      rw [hsp, TensorProduct.zero_tmul, smul_zero, smul_zero]
    · rcases hleft with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h0111]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h0111)]; simp
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h0m111]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h0m111)]; simp
    · rcases hright with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h1110]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h1110)]; simp
      · rw [rectIntSum4_eq_zero_of_cub hT hK hLK h4 (Or.inl (by decide)) h11m10]; simp
      · rw [rectIntSum4_eq_zero_of_cub_neg hT hK hLK h4 (Or.inl (by decide))
          (by simpa using h11m10)]; simp

private lemma magnusZ4_order3_collapse {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 3 =
      ((z4Term K L Ω T 3 0 1 1 0 1 1 (-1) + z4Term K L Ω T 3 0 1 1 0 1 (-1) 1) +
       (z4Term K L Ω T 3 1 1 1 1 (-1) 1 0 + z4Term K L Ω T 3 1 1 1 (-1) 1 1 0)) +
      ((z4Term K L Ω T 3 0 1 1 0 (-1) (-1) 1 + z4Term K L Ω T 3 0 1 1 0 (-1) 1 (-1)) +
       (z4Term K L Ω T 3 1 1 1 (-1) 1 (-1) 0 + z4Term K L Ω T 3 1 1 1 1 (-1) (-1) 0)) := by
  have hv : ∀ {r₁ r₂ r₃ : ℕ} {m₁ m₂ m₃ m₄ : ℤ}, r₁ ∈ Finset.range 4 → r₂ ∈ Finset.range (4 - r₁) →
      r₃ ∈ Finset.range (4 - r₁ - r₂) →
      m₁ ∈ sidebandSet 1 → m₂ ∈ sidebandSet 1 →
      m₃ ∈ sidebandSet 1 → m₄ ∈ sidebandSet 1 →
      ¬ ((r₁ = 0 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₁ = 0 ∧
            ((m₂ = 1 ∧ m₃ = 1 ∧ m₄ = -1) ∨ (m₂ = 1 ∧ m₃ = -1 ∧ m₄ = 1) ∨
             (m₂ = -1 ∧ m₃ = -1 ∧ m₄ = 1) ∨ (m₂ = -1 ∧ m₃ = 1 ∧ m₄ = -1))) ∨
         (r₁ = 1 ∧ r₂ = 1 ∧ r₃ = 1 ∧ m₄ = 0 ∧
            ((m₁ = 1 ∧ m₂ = -1 ∧ m₃ = 1) ∨ (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = 1) ∨
             (m₁ = -1 ∧ m₂ = 1 ∧ m₃ = -1) ∨ (m₁ = 1 ∧ m₂ = -1 ∧ m₃ = -1)))) →
      z4Term K L Ω T 3 r₁ r₂ r₃ m₁ m₂ m₃ m₄ = 0 :=
    fun hr₁ hr₂ hr₃ hm₁ hm₂ hm₃ hm₄ hnot ↦
      z4Term3_vanish (Ω := Ω) hT hK hLK h4 hr₁ hr₂ hr₃ hm₁ hm₂ hm₃ hm₄ hnot
  rw [magnusZ4Coeff_rect_eq_I_smul_P4 hT hK hLK h4 (by omega), dysonP4Coeff_rect_factor,
    Finset.smul_sum]
  simp_rw [Finset.smul_sum]
  change (∑ r₁ ∈ Finset.range 4, ∑ r₂ ∈ Finset.range (4 - r₁), ∑ r₃ ∈ Finset.range (4 - r₁ - r₂),
    ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
      z4Term K L Ω T 3 r₁ r₂ r₃ m₁ m₂ m₃ m₄) = _
  have hr1_sub : ({0, 1} : Finset ℕ) ⊆ Finset.range 4 := by decide
  have hpm1 : ({-1, 1} : Finset ℤ) ⊆ sidebandSet 1 := by decide
  rw [← Finset.sum_subset hr1_sub]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have h0 : (∑ r₂ ∈ Finset.range (4 - 0), ∑ r₃ ∈ Finset.range (4 - 0 - r₂),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
          z4Term K L Ω T 3 0 r₂ r₃ m₁ m₂ m₃ m₄) =
        (z4Term K L Ω T 3 0 1 1 0 1 1 (-1) + z4Term K L Ω T 3 0 1 1 0 1 (-1) 1) +
        (z4Term K L Ω T 3 0 1 1 0 (-1) (-1) 1 + z4Term K L Ω T 3 0 1 1 0 (-1) 1 (-1)) := by
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 0]
          · rw [← Finset.sum_subset hpm1, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
            · have hev : ∀ b : ℤ, (b = 1 ∨ b = -1) →
                  (∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
                    z4Term K L Ω T 3 0 1 1 0 b m₃ m₄) =
                  z4Term K L Ω T 3 0 1 1 0 b b (-b) + z4Term K L Ω T 3 0 1 1 0 b (-b) b := by
                intro b hb
                have hb_mem : b ∈ sidebandSet 1 := by rcases hb with rfl | rfl <;> decide
                rw [← Finset.sum_subset hpm1, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
                · rcases hb with rfl | rfl
                  · rw [Finset.sum_eq_single 1 (fun m₄ hm₄ hne ↦
                          hv (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) hm₄ (by omega)) (fun h ↦ absurd (by decide) h),
                      Finset.sum_eq_single (-1) (fun m₄ hm₄ hne ↦
                          hv (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) hm₄ (by omega)) (fun h ↦ absurd (by decide) h)]
                    abel
                  · rw [Finset.sum_eq_single 1 (fun m₄ hm₄ hne ↦
                          hv (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) hm₄ (by omega)) (fun h ↦ absurd (by decide) h),
                      Finset.sum_eq_single (-1) (fun m₄ hm₄ hne ↦
                          hv (by decide) (by decide) (by decide) (by decide) (by decide)
                            (by decide) hm₄ (by omega)) (fun h ↦ absurd (by decide) h)]
                    abel
                · intro m₃ hm₃ hnot
                  exact Finset.sum_eq_zero fun m₄ hm₄ ↦
                    hv (by decide) (by decide) (by decide) (by decide) hb_mem hm₃ hm₄ (by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
              rw [hev (-1) (Or.inr rfl), hev 1 (Or.inl rfl)]
              simp only [neg_neg]; abel
            · intro m₂ hm₂ hnot
              exact Finset.sum_eq_zero fun m₃ hm₃ ↦ Finset.sum_eq_zero fun m₄ hm₄ ↦
                hv (by decide) (by decide) (by decide) (by decide) hm₂ hm₃ hm₄ (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
          · intro m₁ hm₁ hne
            exact Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
              Finset.sum_eq_zero fun m₄ hm₄ ↦
                hv (by decide) (by decide) (by decide) hm₁ hm₂ hm₃ hm₄ (by omega)
          · intro h; exact absurd (by decide) h
        · intro r₃ hr₃ hne
          exact Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
            Finset.sum_eq_zero fun m₃ hm₃ ↦ Finset.sum_eq_zero fun m₄ hm₄ ↦
              hv (by decide) (by decide) hr₃ hm₁ hm₂ hm₃ hm₄ (by omega)
        · intro h; exact absurd (by decide) h
      · intro r₂ hr₂ hne
        exact Finset.sum_eq_zero fun r₃ hr₃ ↦ Finset.sum_eq_zero fun m₁ hm₁ ↦
          Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
            Finset.sum_eq_zero fun m₄ hm₄ ↦ hv (by decide) hr₂ hr₃ hm₁ hm₂ hm₃ hm₄ (by omega)
      · intro h; exact absurd (by decide) h
    have h1 : (∑ r₂ ∈ Finset.range (4 - 1), ∑ r₃ ∈ Finset.range (4 - 1 - r₂),
        ∑ m₁ ∈ sidebandSet 1, ∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
          z4Term K L Ω T 3 1 r₂ r₃ m₁ m₂ m₃ m₄) =
        (z4Term K L Ω T 3 1 1 1 1 (-1) 1 0 + z4Term K L Ω T 3 1 1 1 (-1) 1 1 0) +
        (z4Term K L Ω T 3 1 1 1 (-1) 1 (-1) 0 + z4Term K L Ω T 3 1 1 1 1 (-1) (-1) 0) := by
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · rw [← Finset.sum_subset hpm1, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
          · have hev : ∀ a : ℤ, (a = 1 ∨ a = -1) →
                (∑ m₂ ∈ sidebandSet 1, ∑ m₃ ∈ sidebandSet 1, ∑ m₄ ∈ sidebandSet 1,
                  z4Term K L Ω T 3 1 1 1 a m₂ m₃ m₄) =
                z4Term K L Ω T 3 1 1 1 a (-a) 1 0 + z4Term K L Ω T 3 1 1 1 a (-a) (-1) 0 := by
              intro a ha
              have ha_mem : a ∈ sidebandSet 1 := by rcases ha with rfl | rfl <;> decide
              have hna_mem : -a ∈ sidebandSet 1 := by rcases ha with rfl | rfl <;> decide
              rw [Finset.sum_eq_single (-a)]
              · rw [← Finset.sum_subset hpm1, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
                · rw [Finset.sum_eq_single 0 (fun m₄ hm₄ hne ↦
                        hv (by decide) (by decide) (by decide) ha_mem hna_mem (by decide) hm₄
                          (by omega)) (fun h ↦ absurd (by decide) h),
                    Finset.sum_eq_single 0 (fun m₄ hm₄ hne ↦
                        hv (by decide) (by decide) (by decide) ha_mem hna_mem (by decide) hm₄
                          (by omega)) (fun h ↦ absurd (by decide) h)]
                  abel
                · intro m₃ hm₃ hnot
                  exact Finset.sum_eq_zero fun m₄ hm₄ ↦
                    hv (by decide) (by decide) (by decide) ha_mem hna_mem hm₃ hm₄ (by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
              · intro m₂ hm₂ hne
                exact Finset.sum_eq_zero fun m₃ hm₃ ↦ Finset.sum_eq_zero fun m₄ hm₄ ↦
                  hv (by decide) (by decide) (by decide) ha_mem hm₂ hm₃ hm₄ (by omega)
              · intro h; exact absurd hna_mem h
            rw [hev (-1) (Or.inr rfl), hev 1 (Or.inl rfl)]
            simp only [neg_neg]; abel
          · intro m₁ hm₁ hnot
            exact Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
              Finset.sum_eq_zero fun m₄ hm₄ ↦
                hv (by decide) (by decide) (by decide) hm₁ hm₂ hm₃ hm₄ (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)
        · intro r₃ hr₃ hne
          exact Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
            Finset.sum_eq_zero fun m₃ hm₃ ↦ Finset.sum_eq_zero fun m₄ hm₄ ↦
              hv (by decide) (by decide) hr₃ hm₁ hm₂ hm₃ hm₄ (by omega)
        · intro h; exact absurd (by decide) h
      · intro r₂ hr₂ hne
        exact Finset.sum_eq_zero fun r₃ hr₃ ↦ Finset.sum_eq_zero fun m₁ hm₁ ↦
          Finset.sum_eq_zero fun m₂ hm₂ ↦ Finset.sum_eq_zero fun m₃ hm₃ ↦
            Finset.sum_eq_zero fun m₄ hm₄ ↦ hv (by decide) hr₂ hr₃ hm₁ hm₂ hm₃ hm₄ (by omega)
      · intro h; exact absurd (by decide) h
    rw [h0, h1]; abel
  · intro r₁ hr₁ hnot
    exact Finset.sum_eq_zero fun r₂ hr₂ ↦ Finset.sum_eq_zero fun r₃ hr₃ ↦
      Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦
        Finset.sum_eq_zero fun m₃ hm₃ ↦ Finset.sum_eq_zero fun m₄ hm₄ ↦
          hv hr₁ hr₂ hr₃ hm₁ hm₂ hm₃ hm₄ (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; omega)

/-- **Table I, Row 6 (`Z_4^{(m=1)}`, order `η^3`, `main.tex:428–430, 539`)**:
`Z_4^{[3]}(|m| ≤ 1) = (K Ω^4 T^4 / (π^3 (K^2 - 4 L^2)(K^2 - L^2))) J_{xy} ⊗ (a + a†)`. -/
theorem magnusZ4_rect_order_three {K L : ℤ} {Ω T : ℝ}
    (hT : T ≠ 0) (hK : 0 < K) (hLK : L < K) (h4 : 4 * (K - L) < K) :
    magnusZ4Coeff rectMset (sidebandSet 1) rectCoeff K L Ω T 3 =
      ((K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
        ((Real.pi : ℂ) ^ 3 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2) *
          ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))) •
        (spinJxy ⊗ₜ[ℂ] (fockAnnih + fockCreate)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨_, _, _, _, _, hK2L2, hK24L2, _, _, _, _, _, _⟩ := denom_ne_zero_of_bound hK hLK h4
  obtain ⟨_, _, _, _, h011m1, h01m11, h1m110, hm1110⟩ := rectCubSum4_nonzero_tuples hK hLK h4
  set C : ℂ := (K : ℂ) * (Ω : ℂ) ^ 4 * (T : ℂ) ^ 4 /
    ((Real.pi : ℂ) ^ 3 * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - (L : ℂ) ^ 2))
  set c₃ : ℂ := (K : ℂ) / (((K : ℂ) ^ 2 - (L : ℂ) ^ 2) * ((K : ℂ) ^ 2 - 4 * (L : ℂ) ^ 2))
  have hsc_neg8 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
      ((-8 * c₃) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = C := by
    dsimp only [C, c₃]; field_simp [hpi, hK2L2, hK24L2]; ring_nf; simp
  have hsc_pos8 : Complex.I * ((-Complex.I * (Ω : ℂ)) ^ 4 *
      ((8 * c₃) * (Complex.I * (T : ℂ) ^ 4 / (8 * (Real.pi : ℂ) ^ 3)))) = -C := by
    dsimp only [C, c₃]; field_simp [hpi, hK2L2, hK24L2]; ring_nf; simp
  have hJ0 : spinJm 0 = spinJx := by rw [spinJm_eq_ite]; simp
  have hJ1 : spinJm 1 = Complex.I • spinJy := by rw [spinJm_eq_ite]; simp
  have hJm1 : spinJm (-1) = Complex.I • spinJy := by rw [spinJm_eq_ite]; simp
  have hspL : spinJx * (Complex.I • spinJy) * (Complex.I • spinJy) * (Complex.I • spinJy) =
      (-Complex.I) • (spinJx * spinJy) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [show spinJx * spinJy * spinJy * spinJy =
      spinJx * spinJy ^ 3 by rw [pow_succ, sq]; noncomm_ring,
      spinJy_pow_three]
    congr 1; ring_nf; simp
  have hspR : (Complex.I • spinJy) * (Complex.I • spinJy) * (Complex.I • spinJy) * spinJx =
      (-Complex.I) • (spinJy * spinJx) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [show spinJy * spinJy * spinJy * spinJx = spinJy ^ 3 * spinJx by rw [pow_succ, sq],
      spinJy_pow_three]
    congr 1; ring_nf; simp
  have hp1 : z4Term K L Ω T 3 0 1 1 0 1 1 (-1) + z4Term K L Ω T 3 0 1 1 0 1 (-1) 1 =
      C • ((spinJx * spinJy) ⊗ₜ[ℂ] fockCreate) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)), h011m1, h01m11]
    simp only [show (3 : ℕ) - 0 - 1 - 1 = 1 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1, hspL,
      sidebandCoeff_zero_zero, one_mul, smul_smul, hsc_neg8, hsc_pos8]
    calc
      C • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff 1 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1)) +
        (-C) • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1))
        = C • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff 1 1 * (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1))) := by
          simp only [mul_sub, ← mul_assoc, TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
      _ = C • ((spinJx * spinJy) ⊗ₜ[ℂ] fockCreate) := by
          rw [sideband_m1_order2_comm, mul_one, sidebandCoeff_one_one, TensorProduct.tmul_smul,
            smul_smul, TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul']
          congr 2; ring_nf; simp
  have hp2 : z4Term K L Ω T 3 1 1 1 1 (-1) 1 0 + z4Term K L Ω T 3 1 1 1 (-1) 1 1 0 =
      C • ((spinJy * spinJx) ⊗ₜ[ℂ] fockCreate) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inl (by decide))),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inl (by decide))), h1m110, hm1110]
    simp only [show (3 : ℕ) - 1 - 1 - 1 = 0 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1, hspR,
      sidebandCoeff_zero_zero, mul_one, smul_smul, hsc_neg8, hsc_pos8]
    calc
      C • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) +
        (-C) • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff 1 1))
        = C • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            ((sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1) * sidebandCoeff 1 1)) := by
          simp only [sub_mul, TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
      _ = C • ((spinJy * spinJx) ⊗ₜ[ℂ] fockCreate) := by
          rw [sideband_m1_order2_comm, one_mul, sidebandCoeff_one_one, TensorProduct.tmul_smul,
            smul_smul, TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul']
          congr 2; ring_nf; simp
  have hp3 : z4Term K L Ω T 3 0 1 1 0 (-1) (-1) 1 + z4Term K L Ω T 3 0 1 1 0 (-1) 1 (-1) =
      C • ((spinJx * spinJy) ⊗ₜ[ℂ] fockAnnih) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inl (by decide)),
      show rectCubSum4 K L 0 (-1) (-1) 1 = 8 * c₃ by
        have := rectCubSum4_neg K L 0 1 1 (-1); simpa [h011m1] using this,
      show rectCubSum4 K L 0 (-1) 1 (-1) = -8 * c₃ by
        have := rectCubSum4_neg K L 0 1 (-1) 1; simpa [h01m11] using this]
    simp only [show (3 : ℕ) - 0 - 1 - 1 = 1 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1, hspL,
      sidebandCoeff_zero_zero, one_mul, smul_smul, hsc_neg8, hsc_pos8]
    calc
      (-C) • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1 * sidebandCoeff 1 1)) +
        C • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1))
        = C • (((-Complex.I) • (spinJx * spinJy)) ⊗ₜ[ℂ]
            (sidebandCoeff (-1) 1 * (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1))) := by
          simp only [mul_sub, ← mul_assoc, TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
      _ = C • ((spinJx * spinJy) ⊗ₜ[ℂ] fockAnnih) := by
          rw [sideband_m1_order2_comm, mul_one, sidebandCoeff_neg_one_one, TensorProduct.tmul_smul,
            smul_smul, TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul']
          congr 2; ring_nf; simp
  have hp4 : z4Term K L Ω T 3 1 1 1 (-1) 1 (-1) 0 + z4Term K L Ω T 3 1 1 1 1 (-1) (-1) 0 =
      C • ((spinJy * spinJx) ⊗ₜ[ℂ] fockAnnih) := by
    unfold z4Term
    rw [rectIntSum4_eq_split hT hK hLK h4, rectIntSum4_eq_split hT hK hLK h4,
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inl (by decide))),
      rectQuadSum4_eq_zero_of_zero_or_ne hK hLK h4 (Or.inr (Or.inl (by decide))),
      show rectCubSum4 K L (-1) 1 (-1) 0 = 8 * c₃ by
        have := rectCubSum4_neg K L 1 (-1) 1 0; simpa [h1m110] using this,
      show rectCubSum4 K L 1 (-1) (-1) 0 = -8 * c₃ by
        have := rectCubSum4_neg K L (-1) 1 1 0; simpa [hm1110] using this]
    simp only [show (3 : ℕ) - 1 - 1 - 1 = 0 by decide, zero_mul, zero_add, hJ0, hJ1, hJm1, hspR,
      sidebandCoeff_zero_zero, mul_one, smul_smul, hsc_neg8, hsc_pos8]
    calc
      (-C) • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            (sidebandCoeff (-1) 1 * sidebandCoeff 1 1 * sidebandCoeff (-1) 1)) +
        C • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            (sidebandCoeff 1 1 * sidebandCoeff (-1) 1 * sidebandCoeff (-1) 1))
        = C • (((-Complex.I) • (spinJy * spinJx)) ⊗ₜ[ℂ]
            ((sidebandCoeff 1 1 * sidebandCoeff (-1) 1 -
              sidebandCoeff (-1) 1 * sidebandCoeff 1 1) * sidebandCoeff (-1) 1)) := by
          simp only [sub_mul, TensorProduct.tmul_sub, smul_sub, neg_smul]; abel
      _ = C • ((spinJy * spinJx) ⊗ₜ[ℂ] fockAnnih) := by
          rw [sideband_m1_order2_comm, one_mul, sidebandCoeff_neg_one_one, TensorProduct.tmul_smul,
            smul_smul, TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul']
          congr 2; ring_nf; simp
  rw [magnusZ4_order3_collapse hT hK hLK h4, hp1, hp2, hp3, hp4]
  simp only [← smul_add, ← TensorProduct.add_tmul, spinJx_mul_spinJy_add, ← TensorProduct.tmul_add,
    add_comm fockCreate fockAnnih]

end Papers.arxiv_2404_17478
