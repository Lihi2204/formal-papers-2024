module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2410_13555.ThetaIdentities

import Papers.arxiv_2410_13555.MainBijection

/-!
# Main Theorem on Products of Three Theta Functions

Formalization of Theorem 1.1 / Section 3 (`\label{MainThm3}`, `\eqref{3.3}`) expressing a product
of three Ramanujan theta functions $f(\epsilon_1 q^g, \epsilon_1 q^h) f(\epsilon_2 q^u,
\epsilon_2 q^v) f(\epsilon_3 q^i, \epsilon_3 q^j)$ as a linear combination of products of three
theta functions.

## Main declarations

* `Papers.arxiv_2410_13555.gcd_two_mul_eq_one_or_two_of_gcd_sub`: derives
  $\gcd(2k, r) \in \{1, 2\}$ from $r \le k$ and $\gcd(2k, k - r) = 1$.
* `Papers.arxiv_2410_13555.mainThm3`: Theorem 1.1 (`\label{MainThm3}`, `\eqref{3.3}`).

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Theorem
  `\ref{MainThm3}` (`\eqref{3.3}`, lines 134–179, proof lines 394–628).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

private lemma two_dvd_piece_params {k r : ℕ} (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    {S₁ S₃ D₁ D₂ D₃ : ℤ} (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃)
    (hSD3 : S₃ % 2 = D₃ % 2) (hD12 : (D₁ + D₂) % 2 = 0) :
    (2 : ℤ) ∣ (r : ℤ) * S₃ ∧ (2 : ℤ) ∣ (r : ℤ) * D₃ ∧ (2 : ℤ) ∣ D₁ + D₂ := by
  have hrS3 := two_dvd_r_mul_S3 hkr_odd h2S1
  have hrD3 : (2 : ℤ) ∣ (r : ℤ) * D₃ := by
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show (S₃ - D₃) % 2 = 0 by omega)
    rw [show (r : ℤ) * D₃ = (r : ℤ) * S₃ - (r : ℤ) * (2 * t) by rw [← ht]; ring]
    exact dvd_sub hrS3 ⟨(r : ℤ) * t, by ring⟩
  exact ⟨hrS3, hrD3, Int.dvd_of_emod_eq_zero hD12⟩

private lemma mainThm3_piece1 {k r : ℕ} (hr_pos : (0 : ℤ) < r) (hkr_pos : (0 : ℤ) < (k : ℤ) - r)
    (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    {S₁ S₂ S₃ D₁ D₂ D₃ δ₁ δ₂ δ₃ : ℤ} (hS3 : 0 < S₃) (hS1_eq : S₁ = S₂)
    (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃)
    (hSD3 : S₃ % 2 = D₃ % 2) (hD12 : (D₁ + D₂) % 2 = 0) (hD12' : (D₁ - D₂) % 2 = 0)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
      ∑' p : ℤ × ℤ × ℤ,
        (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2) +
            δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) *
          q ^ ((S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
              S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) ^ 2 +
              D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2) +
              D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) / 2)) =
      ramanujanFδ (δ₁ + δ₂)
          (q ^ (((r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2))
          (q ^ (((r : ℤ) * ((k : ℤ) - r) * S₃ - D₁ + D₂) / 2)) *
        (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
          (-1 : ℂ) ^ (α * δ₃) * q ^ (α * (α * S₃ + D₃) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D₁ - D₂) / 2))) := by
  obtain ⟨hrS3, hrD3, hd12⟩ := two_dvd_piece_params hkr_odd h2S1 hSD3 hD12
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  set sM := (r : ℤ) * ((k : ℤ) - r) * S₃
  set lM := D₁ - D₂
  set sL := (k : ℤ) * r * S₃
  set lL := 2 * r * α * S₃ + r * D₃ + D₁ + D₂
  set sN := (k : ℤ) * ((k : ℤ) - r) * S₃
  set lN := D₁ + D₂ - 2 * α * S₃ * ((k : ℤ) - r) - D₃ * ((k : ℤ) - r)
  have hM1 : (sM + lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hM2 : (sM - lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hL1 : (sL + lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL + lL = ((k : ℤ) + 2 * α) * ((r : ℤ) * S₃) + (r : ℤ) * D₃ + (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hL2 : (sL - lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL - lL = ((k : ℤ) - 2 * α) * ((r : ℤ) * S₃) - (r : ℤ) * D₃ - (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hS3a := two_dvd_s3_k_shift hkr_odd h2S1 hSD3 α
  have hN1 : (sN + lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN + lN = ((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hS3a.1 _) hd12
  have hN2 : (sN - lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN - lN = ((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hS3a.2 _) hd12
  have hsM : 0 < sM := mul_pos (mul_pos hr_pos hkr_pos) hS3
  have hsL : 0 < sL := mul_pos (mul_pos (by omega) hr_pos) hS3
  have hsN : 0 < sN := mul_pos (mul_pos (by omega) hkr_pos) hS3
  have hfac := quad_triple_factor hq0 hq1 ((-1 : ℂ) ^ (α * δ₃) * q ^ (α * (α * S₃ + D₃) / 2))
    (δ₁ + δ₂) (δ₁ + δ₂ + (r : ℤ) * δ₃) (δ₁ + δ₂ + δ₃)
    sM lM sL lL sN lN hsM hM1 hM2 hsL hL1 hL2 hsN hN1 hN2
  have hA_M : (sM + lM) / 2 = ((r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2 := by
    congr 1; dsimp [sM, lM]; ring
  have hB_M : (sM - lM) / 2 = ((r : ℤ) * ((k : ℤ) - r) * S₃ - D₁ + D₂) / 2 := by
    congr 1; dsimp [sM, lM]; ring
  have hA_L : (sL + lL) / 2 = ((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hB_L : (sL - lL) / 2 = ((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hA_N : (sN + lN) / 2 =
      (((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  have hB_N : (sN - lN) / 2 =
      (((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  rw [hA_M, hB_M, hA_L, hB_L, hA_N, hB_N] at hfac
  have hterm : (∑' p : ℤ × ℤ × ℤ,
      (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) *
        q ^ ((S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) / 2)) =
      ∑' p : ℤ × ℤ × ℤ, (-1 : ℂ) ^ (α * δ₃) * q ^ (α * (α * S₃ + D₃) / 2) *
        (((-1 : ℂ) ^ ((δ₁ + δ₂) * p.2.1) * q ^ ((sM * p.2.1 ^ 2 + lM * p.2.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1) * q ^ ((sL * p.1 ^ 2 + lL * p.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + δ₃) * p.2.2) * q ^ ((sN * p.2.2 ^ 2 + lN * p.2.2) / 2))) := by
    refine tsum_congr fun p ↦ ?_
    have hsgn : (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2) +
        δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) =
        (-1 : ℂ) ^ (α * δ₃ + (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
          (δ₁ + δ₂ + δ₃) * p.2.2) := by
      apply neg_one_zpow_congr
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show ((k : ℤ) - r + 1) % 2 = 0 by omega)
      have hdiff : δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) -
          (α * δ₃ + (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
            (δ₁ + δ₂ + δ₃) * p.2.2) =
          2 * (-δ₂ * p.2.1 - t * δ₃ * p.2.2) := by
        linear_combination -(δ₃ * p.2.2) * ht
      rw [hdiff]; omega
    have he0 : (α * (α * S₃ + D₃)) % 2 = 0 := by
      rw [show α * (α * S₃ + D₃) = S₃ * α ^ 2 + D₃ * α by ring]
      exact even_quad_of_parity hSD3
    have heM := even_quad_of_parity (x := p.2.1) (show sM % 2 = lM % 2 by omega)
    have heL := even_quad_of_parity (x := p.1) (show sL % 2 = lL % 2 by omega)
    have heN := even_quad_of_parity (x := p.2.2) (show sN % 2 = lN % 2 by omega)
    have hqexp : (α * (α * S₃ + D₃)) / 2 + (sM * p.2.1 ^ 2 + lM * p.2.1) / 2 +
        (sL * p.1 ^ 2 + lL * p.1) / 2 + (sN * p.2.2 ^ 2 + lN * p.2.2) / 2 =
        (S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
          S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) ^ 2 +
          D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2) +
          D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)) / 2 := by
      have halg : α * (α * S₃ + D₃) + (sM * p.2.1 ^ 2 + lM * p.2.1) +
          (sL * p.1 ^ 2 + lL * p.1) + (sN * p.2.2 ^ 2 + lN * p.2.2) =
          S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α) := by
        rw [← hS1_eq]; dsimp [sM, lM, sL, lL, sN, lN]
        linear_combination -(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 2 * p.1 * p.2.2) * h2S1
      omega
    rw [hsgn, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      ← hqexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
    ring
  rw [hterm, hfac]
  ring

private lemma mainThm3_piece2 {k r : ℕ} (hr_pos : (0 : ℤ) < r) (hkr_pos : (0 : ℤ) < (k : ℤ) - r)
    (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    {S₁ S₂ S₃ D₁ D₂ D₃ δ₁ δ₂ δ₃ : ℤ} (hS3 : 0 < S₃) (hS1_eq : S₁ = S₂)
    (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃)
    (hSD1 : S₁ % 2 = D₁ % 2) (hSD3 : S₃ % 2 = D₃ % 2)
    (hD12 : (D₁ + D₂) % 2 = 0) (hD12' : (D₁ - D₂) % 2 = 0)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let d₂ : ℤ := (-(k : ℤ) + r - 1) / 2
    (∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
      ∑' p : ℤ × ℤ × ℤ,
        (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2 + 1) + δ₂ * (p.1 - p.2.1 + p.2.2) +
            δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) *
          q ^ ((S₁ * (p.1 + p.2.1 + p.2.2 + 1) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
              S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α)) ^ 2 +
              D₁ * (p.1 + p.2.1 + p.2.2 + 1) + D₂ * (p.1 - p.2.1 + p.2.2) +
              D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) / 2)) =
      (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2) *
        ramanujanFδ (δ₁ + δ₂)
          (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2))
          (q ^ ((-D₁ + D₂) / 2)) *
        (∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
          (-1 : ℂ) ^ (α * δ₃ + δ₁) *
            q ^ ((S₁ + D₁ + S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
              D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * α - 1) + D₃) - D₁ - D₂) / 2))) := by
  intro d₂
  have hd₂ : 2 * d₂ = -(k : ℤ) + r - 1 := by dsimp [d₂]; omega
  obtain ⟨hrS3, hrD3, hd12⟩ := two_dvd_piece_params hkr_odd h2S1 hSD3 hD12
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  set sM := (r : ℤ) * ((k : ℤ) - r) * S₃
  set lM := (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂
  set sL := (k : ℤ) * r * S₃
  set lL := (r : ℤ) * S₃ * (2 * α - 1) + (r : ℤ) * D₃ + D₁ + D₂
  set sN := (k : ℤ) * ((k : ℤ) - r) * S₃
  set lN := ((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α + 1) - D₃) + D₁ + D₂
  have hM1 : (sM + lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hM2 : (sM - lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hL1 : (sL + lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL + lL = ((k : ℤ) + 2 * α - 1) * ((r : ℤ) * S₃) + (r : ℤ) * D₃ + (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hL2 : (sL - lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL - lL = ((k : ℤ) - 2 * α + 1) * ((r : ℤ) * S₃) - (r : ℤ) * D₃ - (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hN1 : (sN + lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN + lN = ((k : ℤ) - r) * (S₃ * (2 * ((k : ℤ) - α) + 1) - D₃) + (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_add (dvd_mul_of_dvd_right (two_dvd_s3_odd_shift hSD3 ((k : ℤ) - α)).2.1 _) hd12
  have hN2 : (sN - lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN - lN = ((k : ℤ) - r) * (S₃ * (2 * α - 1) + D₃) - (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right (two_dvd_s3_odd_shift hSD3 α).1 _) hd12
  have hsM : 0 < sM := mul_pos (mul_pos hr_pos hkr_pos) hS3
  have hsL : 0 < sL := mul_pos (mul_pos (by omega) hr_pos) hS3
  have hsN : 0 < sN := mul_pos (mul_pos (by omega) hkr_pos) hS3
  set c₀ := (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2 + (α * δ₃ + δ₁)) *
    q ^ ((S₁ + D₁ + S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
      D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2)
  have hfac := quad_triple_factor hq0 hq1 c₀ (δ₁ + δ₂) (δ₁ + δ₂ + (r : ℤ) * δ₃) (δ₁ + δ₂ + δ₃)
    sM lM sL lL sN lN hsM hM1 hM2 hsL hL1 hL2 hsN hN1 hN2
  have hA_M : (sM + lM) / 2 = (2 * (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2 := by
    congr 1; dsimp [sM, lM]; ring
  have hB_M : (sM - lM) / 2 = (-D₁ + D₂) / 2 := by congr 1; dsimp [sM, lM]; ring
  have hA_L : (sL + lL) / 2 =
      ((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) + D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hB_L : (sL - lL) / 2 =
      ((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) - D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hA_N : (sN + lN) / 2 =
      (((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) - D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  have hB_N : (sN - lN) / 2 =
      (((k : ℤ) - r) * (S₃ * (2 * α - 1) + D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  rw [hA_M, hB_M, hA_L, hB_L, hA_N, hB_N] at hfac
  have hd2a_sq : S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 = S₃ * (d₂ + α) ^ 2 := by
    have ha : -(k : ℤ) + r + 2 * α - 1 = 2 * (d₂ + α) := by linear_combination -hd₂
    have hsq : S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 = 4 * (S₃ * (d₂ + α) ^ 2) := by
      rw [ha]; ring
    rw [hsq]; omega
  have hd2a_lin : D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2 = D₃ * (d₂ + α) := by
    have ha : -(k : ℤ) + r + 2 * α - 1 = 2 * (d₂ + α) := by linear_combination -hd₂
    have hl : D₃ * (-(k : ℤ) + r + 2 * α - 1) = 2 * (D₃ * (d₂ + α)) := by
      rw [ha]; ring
    rw [hl]; omega
  have hterm : (∑' p : ℤ × ℤ × ℤ,
      (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2 + 1) + δ₂ * (p.1 - p.2.1 + p.2.2) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) *
        q ^ ((S₁ * (p.1 + p.2.1 + p.2.2 + 1) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α)) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2 + 1) + D₂ * (p.1 - p.2.1 + p.2.2) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) / 2)) =
      ∑' p : ℤ × ℤ × ℤ, c₀ *
        (((-1 : ℂ) ^ ((δ₁ + δ₂) * p.2.1) * q ^ ((sM * p.2.1 ^ 2 + lM * p.2.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1) * q ^ ((sL * p.1 ^ 2 + lL * p.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + δ₃) * p.2.2) * q ^ ((sN * p.2.2 ^ 2 + lN * p.2.2) / 2))) := by
    refine tsum_congr fun p ↦ ?_
    have hsgn : (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2 + 1) + δ₂ * (p.1 - p.2.1 + p.2.2) +
        δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) =
        (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2 + (α * δ₃ + δ₁) +
          (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
          (δ₁ + δ₂ + δ₃) * p.2.2) := by
      apply neg_one_zpow_congr
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show ((k : ℤ) - r + 1) % 2 = 0 by omega)
      have hd₂' : d₂ = -t := by omega
      have hdv : δ₃ * ((k : ℤ) - r + 1) / 2 = δ₃ * t := by
        have : δ₃ * ((k : ℤ) - r + 1) = 2 * (δ₃ * t) := by linear_combination δ₃ * ht
        omega
      rw [hdv, hd₂']
      have hdiff : δ₁ * (p.1 + p.2.1 + p.2.2 + 1) + δ₂ * (p.1 - p.2.1 + p.2.2) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (-t + α)) -
          (δ₃ * t + (α * δ₃ + δ₁) + (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
            (δ₁ + δ₂ + δ₃) * p.2.2) =
          2 * (-δ₃ * t - δ₂ * p.2.1 - t * δ₃ * p.2.2) := by
        linear_combination -(δ₃ * p.2.2) * ht
      rw [hdiff]; omega
    have he0 : (S₁ + D₁ + S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
        D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2) % 2 = 0 := by
      rw [hd2a_sq, hd2a_lin]
      have heS : (S₃ * (d₂ + α) ^ 2 + D₃ * (d₂ + α)) % 2 = 0 := even_quad_of_parity hSD3
      omega
    have heM := even_quad_of_parity (x := p.2.1) (show sM % 2 = lM % 2 by omega)
    have heL := even_quad_of_parity (x := p.1) (show sL % 2 = lL % 2 by omega)
    have heN := even_quad_of_parity (x := p.2.2) (show sN % 2 = lN % 2 by omega)
    have hqexp : (S₁ + D₁ + S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
          D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2 +
        (sM * p.2.1 ^ 2 + lM * p.2.1) / 2 + (sL * p.1 ^ 2 + lL * p.1) / 2 +
        (sN * p.2.2 ^ 2 + lN * p.2.2) / 2 =
        (S₁ * (p.1 + p.2.1 + p.2.2 + 1) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
          S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α)) ^ 2 +
          D₁ * (p.1 + p.2.1 + p.2.2 + 1) + D₂ * (p.1 - p.2.1 + p.2.2) +
          D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))) / 2 := by
      have halg : S₁ + D₁ + S₃ * (d₂ + α) ^ 2 + D₃ * (d₂ + α) +
          (sM * p.2.1 ^ 2 + lM * p.2.1) + (sL * p.1 ^ 2 + lL * p.1) +
          (sN * p.2.2 ^ 2 + lN * p.2.2) =
          S₁ * (p.1 + p.2.1 + p.2.2 + 1) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α)) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2 + 1) + D₂ * (p.1 - p.2.1 + p.2.2) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α)) := by
        rw [← hS1_eq]; dsimp [sM, lM, sL, lL, sN, lN]
        linear_combination -((p.1 + p.2.2) ^ 2 + p.2.1 ^ 2 + p.1 + p.2.1 + p.2.2) * h2S1 -
          ((r : ℤ) * S₃ * p.1 - ((k : ℤ) - r) * S₃ * p.2.2) * hd₂
      rw [hd2a_sq, hd2a_lin]; omega
    dsimp only [c₀]
    rw [hsgn, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      ← hqexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
    ring
  rw [hterm, hfac]
  dsimp only [c₀]
  rw [zpow_add₀ (by norm_num)]
  ring

private lemma mainThm3_piece3 {k r : ℕ} (hr_pos : (0 : ℤ) < r) (hkr_pos : (0 : ℤ) < (k : ℤ) - r)
    (hkr_odd : ((k : ℤ) - r) % 2 = 1)
    {S₁ S₂ S₃ D₁ D₂ D₃ δ₁ δ₂ δ₃ : ℤ} (hS3 : 0 < S₃) (hS1_eq : S₁ = S₂)
    (h2S1 : 2 * S₁ = (r : ℤ) * ((k : ℤ) - r) * S₃)
    (hSD2 : S₂ % 2 = D₂ % 2) (hSD3 : S₃ % 2 = D₃ % 2)
    (hD12 : (D₁ + D₂) % 2 = 0) (hD12' : (D₁ - D₂) % 2 = 0)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let d₂ : ℤ := (-(k : ℤ) + r - 1) / 2
    (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
      ∑' p : ℤ × ℤ × ℤ,
        (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2 - 1) +
            δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) *
          q ^ ((S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2 - 1) ^ 2 +
              S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α) ^ 2 +
              D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2 - 1) +
              D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) / 2)) =
      (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2) *
        ramanujanFδ (δ₁ + δ₂)
          (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2))
          (q ^ ((-D₁ + D₂) / 2)) *
        (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
          (-1 : ℂ) ^ (α * δ₃ + δ₂) *
            q ^ ((S₂ - D₂ + S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
              D₃ * ((k : ℤ) - r - 2 * α + 1) / 2) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * α - 1) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) + D₃) - D₁ - D₂) / 2))) := by
  intro d₂
  have hd₂ : 2 * d₂ = -(k : ℤ) + r - 1 := by dsimp [d₂]; omega
  obtain ⟨hrS3, hrD3, hd12⟩ := two_dvd_piece_params hkr_odd h2S1 hSD3 hD12
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  set sM := (r : ℤ) * ((k : ℤ) - r) * S₃
  set lM := (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂
  set sL := (k : ℤ) * r * S₃
  set lL := (r : ℤ) * S₃ * (-2 * α + 1) + (r : ℤ) * D₃ + D₁ + D₂
  set sN := (k : ℤ) * ((k : ℤ) - r) * S₃
  set lN := ((k : ℤ) - r) * (S₃ * (2 * α - 1 - (k : ℤ)) - D₃) + D₁ + D₂
  have hM1 : (sM + lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hM2 : (sM - lM) % 2 = 0 := by dsimp [sM, lM]; omega
  have hL1 : (sL + lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL + lL = ((k : ℤ) - 2 * α + 1) * ((r : ℤ) * S₃) + (r : ℤ) * D₃ + (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hL2 : (sL - lL) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sL - lL = ((k : ℤ) + 2 * α - 1) * ((r : ℤ) * S₃) - (r : ℤ) * D₃ - (D₁ + D₂) by
      dsimp [sL, lL]; ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hrS3 _) hrD3) hd12
  have hN1 : (sN + lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN + lN = ((k : ℤ) - r) * (S₃ * (2 * α - 1) - D₃) + (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_add (dvd_mul_of_dvd_right (two_dvd_s3_odd_shift hSD3 α).2.2.1 _) hd12
  have hN2 : (sN - lN) % 2 = 0 := by
    refine Int.emod_eq_zero_of_dvd ?_
    rw [show sN - lN = ((k : ℤ) - r) * (S₃ * (2 * ((k : ℤ) - α) + 1) + D₃) - (D₁ + D₂) by
      dsimp [sN, lN]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right (two_dvd_s3_odd_shift hSD3 ((k : ℤ) - α)).2.2.2 _) hd12
  have hsM : 0 < sM := mul_pos (mul_pos hr_pos hkr_pos) hS3
  have hsL : 0 < sL := mul_pos (mul_pos (by omega) hr_pos) hS3
  have hsN : 0 < sN := mul_pos (mul_pos (by omega) hkr_pos) hS3
  set c₀ := (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2 + (α * δ₃ + δ₂)) *
    q ^ ((S₂ - D₂ + S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
      D₃ * ((k : ℤ) - r - 2 * α + 1) / 2) / 2)
  have hfac := quad_triple_factor hq0 hq1 c₀ (δ₁ + δ₂) (δ₁ + δ₂ + (r : ℤ) * δ₃) (δ₁ + δ₂ + δ₃)
    sM lM sL lL sN lN hsM hM1 hM2 hsL hL1 hL2 hsN hN1 hN2
  have hA_M : (sM + lM) / 2 = (2 * (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2 := by
    congr 1; dsimp [sM, lM]; ring
  have hB_M : (sM - lM) / 2 = (-D₁ + D₂) / 2 := by congr 1; dsimp [sM, lM]; ring
  have hA_L : (sL + lL) / 2 =
      ((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) + D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hB_L : (sL - lL) / 2 =
      ((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) - D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sL, lL]; ring
  have hA_N : (sN + lN) / 2 =
      (((k : ℤ) - r) * (S₃ * (2 * α - 1) - D₃) + D₁ + D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  have hB_N : (sN - lN) / 2 =
      (((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) + D₃) - D₁ - D₂) / 2 := by
    congr 1; dsimp [sN, lN]; ring
  rw [hA_M, hB_M, hA_L, hB_L, hA_N, hB_N] at hfac
  have hd2a_sq : S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 = S₃ * (-d₂ - α) ^ 2 := by
    have ha : (k : ℤ) - r - 2 * α + 1 = 2 * (-d₂ - α) := by linear_combination hd₂
    have hsq : S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 = 4 * (S₃ * (-d₂ - α) ^ 2) := by
      rw [ha]; ring
    rw [hsq]; omega
  have hd2a_lin : D₃ * ((k : ℤ) - r - 2 * α + 1) / 2 = D₃ * (-d₂ - α) := by
    have ha : (k : ℤ) - r - 2 * α + 1 = 2 * (-d₂ - α) := by linear_combination hd₂
    have hl : D₃ * ((k : ℤ) - r - 2 * α + 1) = 2 * (D₃ * (-d₂ - α)) := by
      rw [ha]; ring
    rw [hl]; omega
  have hterm : (∑' p : ℤ × ℤ × ℤ,
      (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2 - 1) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) *
        q ^ ((S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2 - 1) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2 - 1) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) / 2)) =
      ∑' p : ℤ × ℤ × ℤ, c₀ *
        (((-1 : ℂ) ^ ((δ₁ + δ₂) * p.2.1) * q ^ ((sM * p.2.1 ^ 2 + lM * p.2.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1) * q ^ ((sL * p.1 ^ 2 + lL * p.1) / 2)) *
         ((-1 : ℂ) ^ ((δ₁ + δ₂ + δ₃) * p.2.2) * q ^ ((sN * p.2.2 ^ 2 + lN * p.2.2) / 2))) := by
    refine tsum_congr fun p ↦ ?_
    have hsgn : (-1 : ℂ) ^ (δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2 - 1) +
        δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) =
        (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2 + (α * δ₃ + δ₂) +
          (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
          (δ₁ + δ₂ + δ₃) * p.2.2) := by
      apply neg_one_zpow_congr
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero (show ((k : ℤ) - r + 1) % 2 = 0 by omega)
      have hd₂' : d₂ = -t := by omega
      have hdv : δ₃ * ((k : ℤ) - r + 1) / 2 = δ₃ * t := by
        have : δ₃ * ((k : ℤ) - r + 1) = 2 * (δ₃ * t) := by linear_combination δ₃ * ht
        omega
      rw [hdv, hd₂']
      have hdiff : δ₁ * (p.1 + p.2.1 + p.2.2) + δ₂ * (p.1 - p.2.1 + p.2.2 - 1) +
          δ₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - (-t) - α) -
          (δ₃ * t + (α * δ₃ + δ₂) + (δ₁ + δ₂) * p.2.1 + (δ₁ + δ₂ + (r : ℤ) * δ₃) * p.1 +
            (δ₁ + δ₂ + δ₃) * p.2.2) =
          2 * (-δ₂ - α * δ₃ - δ₂ * p.2.1 - t * δ₃ * p.2.2) := by
        linear_combination -(δ₃ * p.2.2) * ht
      rw [hdiff]; omega
    have he0 : (S₂ - D₂ + S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
        D₃ * ((k : ℤ) - r - 2 * α + 1) / 2) % 2 = 0 := by
      rw [hd2a_sq, hd2a_lin]
      have heS : (S₃ * (-d₂ - α) ^ 2 + D₃ * (-d₂ - α)) % 2 = 0 := even_quad_of_parity hSD3
      omega
    have heM := even_quad_of_parity (x := p.2.1) (show sM % 2 = lM % 2 by omega)
    have heL := even_quad_of_parity (x := p.1) (show sL % 2 = lL % 2 by omega)
    have heN := even_quad_of_parity (x := p.2.2) (show sN % 2 = lN % 2 by omega)
    have hqexp : (S₂ - D₂ + S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
          D₃ * ((k : ℤ) - r - 2 * α + 1) / 2) / 2 +
        (sM * p.2.1 ^ 2 + lM * p.2.1) / 2 + (sL * p.1 ^ 2 + lL * p.1) / 2 +
        (sN * p.2.2 ^ 2 + lN * p.2.2) / 2 =
        (S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2 - 1) ^ 2 +
          S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α) ^ 2 +
          D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2 - 1) +
          D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)) / 2 := by
      have halg : S₂ - D₂ + S₃ * (-d₂ - α) ^ 2 + D₃ * (-d₂ - α) +
          (sM * p.2.1 ^ 2 + lM * p.2.1) + (sL * p.1 ^ 2 + lL * p.1) +
          (sN * p.2.2 ^ 2 + lN * p.2.2) =
          S₁ * (p.1 + p.2.1 + p.2.2) ^ 2 + S₂ * (p.1 - p.2.1 + p.2.2 - 1) ^ 2 +
            S₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α) ^ 2 +
            D₁ * (p.1 + p.2.1 + p.2.2) + D₂ * (p.1 - p.2.1 + p.2.2 - 1) +
            D₃ * ((r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α) := by
        rw [← hS1_eq]; dsimp [sM, lM, sL, lL, sN, lN]
        linear_combination -((p.1 + p.2.2) ^ 2 + p.2.1 ^ 2 - p.1 + p.2.1 - p.2.2) * h2S1 +
          ((r : ℤ) * S₃ * p.1 - ((k : ℤ) - r) * S₃ * p.2.2) * hd₂
      rw [hd2a_sq, hd2a_lin]; omega
    dsimp only [c₀]
    rw [hsgn, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      ← hqexp, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
    ring
  rw [hterm, hfac]
  dsimp only [c₀]
  rw [zpow_add₀ (by norm_num)]
  ring

/-! ### Main Theorem (`MainThm3`) -/

/-- From `r ≤ k` and `gcd(2k, k - r) = 1`, it follows automatically that `gcd(2k, r)` is
`1` or `2`. -/
theorem gcd_two_mul_eq_one_or_two_of_gcd_sub {k r : ℕ} (hrk : r ≤ k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1) :
    Nat.gcd (2 * k) r = 1 ∨ Nat.gcd (2 * k) r = 2 := by
  have hdvd : Nat.gcd (2 * k) r ∣ 2 := by
    have h1 : Nat.gcd (2 * k) r ∣ 2 * k := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * k) r ∣ r := Nat.gcd_dvd_right _ _
    have hkr : Nat.gcd (2 * k) r ∣ 2 * (k - r) := by
      have hk2 : 2 * k = 2 * (k - r) + 2 * r := by omega
      have h2r : Nat.gcd (2 * k) r ∣ 2 * r := dvd_mul_of_dvd_right h2 2
      exact (Nat.dvd_add_left h2r).mp (hk2 ▸ h1)
    have hc : Nat.Coprime (Nat.gcd (2 * k) r) (k - r) := by
      refine Nat.Coprime.coprime_dvd_left h1 ?_
      simpa [Nat.Coprime] using hgcd2
    exact hc.dvd_of_dvd_mul_right hkr
  rcases Nat.dvd_prime Nat.prime_two |>.mp hdvd with h | h <;> simp [h]

/-- **Theorem 1.1 (`\label{MainThm3}`, `\eqref{3.3}`)**: Product of three Ramanujan theta
functions expressed as a linear combination of products of three theta functions. -/
theorem mainThm3 {k r : ℕ} (hr : 0 < r) (hrk : r < k)
    (hgcd2 : Nat.gcd (2 * k) (k - r) = 1)
    {g h u v i j : ℤ} (hS1 : 0 < g + h) (hS2 : 0 < u + v) (hS3 : 0 < i + j)
    (hS12 : g + h = u + v) (h2S1 : 2 * (g + h) = (r : ℤ) * ((k : ℤ) - r) * (i + j))
    {ε₁ ε₂ ε₃ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let S₁ : ℤ := g + h
    let D₁ : ℤ := g - h
    let S₂ : ℤ := u + v
    let D₂ : ℤ := u - v
    let S₃ : ℤ := i + j
    let D₃ : ℤ := i - j
    let δ₁ : ℤ := (1 - ε₁) / 2
    let δ₂ : ℤ := (1 - ε₂) / 2
    let δ₃ : ℤ := (1 - ε₃) / 2
    ramanujanF ((ε₁ : ℂ) * q ^ g) ((ε₁ : ℂ) * q ^ h) *
        ramanujanF ((ε₂ : ℂ) * q ^ u) ((ε₂ : ℂ) * q ^ v) *
        ramanujanF ((ε₃ : ℂ) * q ^ i) ((ε₃ : ℂ) * q ^ j) =
      ramanujanFδ (δ₁ + δ₂)
          (q ^ (((r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2))
          (q ^ (((r : ℤ) * ((k : ℤ) - r) * S₃ - D₁ + D₂) / 2)) *
        (∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2),
          (-1 : ℂ) ^ (α * δ₃) * q ^ (α * (α * S₃ + D₃) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) - 2 * α) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * ((k : ℤ) + 2 * α) + D₃) - D₁ - D₂) / 2))) +
      (-1 : ℂ) ^ (δ₃ * ((k : ℤ) - r + 1) / 2) *
        ramanujanFδ (δ₁ + δ₂)
          (q ^ ((2 * (r : ℤ) * ((k : ℤ) - r) * S₃ + D₁ - D₂) / 2))
          (q ^ ((-D₁ + D₂) / 2)) *
        ((∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2),
          (-1 : ℂ) ^ (α * δ₃ + δ₁) *
            q ^ ((S₁ + D₁ + S₃ * (-(k : ℤ) + r + 2 * α - 1) ^ 2 / 4 +
              D₃ * (-(k : ℤ) + r + 2 * α - 1) / 2) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * α - 1) + D₃) - D₁ - D₂) / 2))) +
         (∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2),
          (-1 : ℂ) ^ (α * δ₃ + δ₂) *
            q ^ ((S₂ - D₂ + S₃ * ((k : ℤ) - r - 2 * α + 1) ^ 2 / 4 +
              D₃ * ((k : ℤ) - r - 2 * α + 1) / 2) / 2) *
            ramanujanFδ (δ₁ + δ₂ + (r : ℤ) * δ₃)
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) - 2 * α + 1) + D₃) + D₁ + D₂) / 2))
              (q ^ (((r : ℤ) * (S₃ * ((k : ℤ) + 2 * α - 1) - D₃) - D₁ - D₂) / 2)) *
            ramanujanFδ (δ₁ + δ₂ + δ₃)
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * α - 1) - D₃) + D₁ + D₂) / 2))
              (q ^ ((((k : ℤ) - r) * (S₃ * (2 * (k : ℤ) - 2 * α + 1) + D₃) - D₁ - D₂) / 2)))) := by
  intro S₁ D₁ S₂ D₂ S₃ D₃ δ₁ δ₂ δ₃
  have hk_pos : 0 < k := lt_trans hr hrk
  have hkr_odd : ((k : ℤ) - r) % 2 = 1 := by
    have hnat := odd_sub_of_gcd_two_mul hgcd2; omega
  have hSD1 : S₁ % 2 = D₁ % 2 := by dsimp [S₁, D₁]; omega
  have hSD2 : S₂ % 2 = D₂ % 2 := by dsimp [S₂, D₂]; omega
  have hSD3 : S₃ % 2 = D₃ % 2 := by dsimp [S₃, D₃]; omega
  have hD12 : (D₁ + D₂) % 2 = 0 := by omega
  have hD12' : (D₁ - D₂) % 2 = 0 := by omega
  have hkr_pos : (0 : ℤ) < (k : ℤ) - r := by omega
  have hr_pos : (0 : ℤ) < (r : ℤ) := by omega
  have hS1_eq : S₁ = S₂ := hS12
  let F : ℤ × ℤ × ℤ → ℂ := fun p ↦
    (-1 : ℂ) ^ (δ₁ * p.1 + δ₂ * p.2.1 + δ₃ * p.2.2) *
      q ^ ((S₁ * p.1 ^ 2 + S₂ * p.2.1 ^ 2 + S₃ * p.2.2 ^ 2 +
        D₁ * p.1 + D₂ * p.2.1 + D₃ * p.2.2) / 2)
  have hF_eq :
      ramanujanF ((ε₁ : ℂ) * q ^ g) ((ε₁ : ℂ) * q ^ h) *
        ramanujanF ((ε₂ : ℂ) * q ^ u) ((ε₂ : ℂ) * q ^ v) *
        ramanujanF ((ε₃ : ℂ) * q ^ i) ((ε₃ : ℂ) * q ^ j) =
      ∑' p : ℤ × ℤ × ℤ, F p := by
    rw [ramanujanF_eps_eq_delta hε₁, ramanujanF_eps_eq_delta hε₂, ramanujanF_eps_eq_delta hε₃,
      ramanujanFδ_eq_tsum_quad hq0 hq1 hS1, ramanujanFδ_eq_tsum_quad hq0 hq1 hS2,
      ramanujanFδ_eq_tsum_quad hq0 hq1 hS3]
    have hs1 := summable_norm_delta_quad (δ := δ₁) hq0 hq1 hS1
    have hs2 := summable_norm_delta_quad (δ := δ₂) hq0 hq1 hS2
    have hs3 := summable_norm_delta_quad (δ := δ₃) hq0 hq1 hS3
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    have hs12 : Summable fun p : ℤ × ℤ ↦
        ‖((-1 : ℂ) ^ (δ₁ * p.1) * q ^ ((S₁ * p.1 ^ 2 + D₁ * p.1) / 2)) *
          ((-1 : ℂ) ^ (δ₂ * p.2) * q ^ ((S₂ * p.2 ^ 2 + D₂ * p.2) / 2))‖ :=
      hs1.mul_norm hs2
    rw [tsum_mul_tsum_of_summable_norm hs12 hs3,
      ← (Equiv.prodAssoc ℤ ℤ ℤ).symm.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    change ((-1 : ℂ) ^ (δ₁ * p.1) * q ^ ((S₁ * p.1 ^ 2 + D₁ * p.1) / 2)) *
        ((-1 : ℂ) ^ (δ₂ * p.2.1) * q ^ ((S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2)) *
        ((-1 : ℂ) ^ (δ₃ * p.2.2) * q ^ ((S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2)) = F p
    have he1 := even_quad_of_parity (x := p.1) hSD1
    have he2 := even_quad_of_parity (x := p.2.1) hSD2
    have he3 := even_quad_of_parity (x := p.2.2) hSD3
    have hdiv : (S₁ * p.1 ^ 2 + D₁ * p.1) / 2 + (S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2 +
        (S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2 =
        (S₁ * p.1 ^ 2 + S₂ * p.2.1 ^ 2 + S₃ * p.2.2 ^ 2 +
          D₁ * p.1 + D₂ * p.2.1 + D₃ * p.2.2) / 2 := by omega
    calc ((-1 : ℂ) ^ (δ₁ * p.1) * q ^ ((S₁ * p.1 ^ 2 + D₁ * p.1) / 2)) *
          ((-1 : ℂ) ^ (δ₂ * p.2.1) * q ^ ((S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2)) *
          ((-1 : ℂ) ^ (δ₃ * p.2.2) * q ^ ((S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2))
        = ((-1 : ℂ) ^ (δ₁ * p.1) * (-1 : ℂ) ^ (δ₂ * p.2.1) * (-1 : ℂ) ^ (δ₃ * p.2.2)) *
            (q ^ ((S₁ * p.1 ^ 2 + D₁ * p.1) / 2) *
              q ^ ((S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2) *
              q ^ ((S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2)) := by ring
      _ = (-1 : ℂ) ^ (δ₁ * p.1 + δ₂ * p.2.1 + δ₃ * p.2.2) *
            q ^ ((S₁ * p.1 ^ 2 + S₂ * p.2.1 ^ 2 + S₃ * p.2.2 ^ 2 +
              D₁ * p.1 + D₂ * p.2.1 + D₃ * p.2.2) / 2) := by
          rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ hq0,
            ← zpow_add₀ hq0, hdiv]
  have hs_F : Summable F := by
    have hs1 := summable_norm_delta_quad (δ := δ₁) hq0 hq1 hS1
    have hs2 := summable_norm_delta_quad (δ := δ₂) hq0 hq1 hS2
    have hs3 := summable_norm_delta_quad (δ := δ₃) hq0 hq1 hS3
    have hs123 : Summable fun r : (ℤ × ℤ) × ℤ ↦
        ‖((-1 : ℂ) ^ (δ₁ * r.1.1) * q ^ ((S₁ * r.1.1 ^ 2 + D₁ * r.1.1) / 2)) *
          ((-1 : ℂ) ^ (δ₂ * r.1.2) * q ^ ((S₂ * r.1.2 ^ 2 + D₂ * r.1.2) / 2)) *
          ((-1 : ℂ) ^ (δ₃ * r.2) * q ^ ((S₃ * r.2 ^ 2 + D₃ * r.2) / 2))‖ :=
      (hs1.mul_norm hs2).mul_norm hs3
    have hs_norm : Summable fun p : ℤ × ℤ × ℤ ↦ ‖F p‖ := by
      refine ((Equiv.prodAssoc ℤ ℤ ℤ).symm.summable_iff.mpr hs123).congr fun p ↦ ?_
      change ‖((-1 : ℂ) ^ (δ₁ * p.1) * q ^ ((S₁ * p.1 ^ 2 + D₁ * p.1) / 2)) *
          ((-1 : ℂ) ^ (δ₂ * p.2.1) * q ^ ((S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2)) *
          ((-1 : ℂ) ^ (δ₃ * p.2.2) * q ^ ((S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2))‖ = ‖F p‖
      have he1 := even_quad_of_parity (x := p.1) hSD1
      have he2 := even_quad_of_parity (x := p.2.1) hSD2
      have he3 := even_quad_of_parity (x := p.2.2) hSD3
      have hdiv : (S₁ * p.1 ^ 2 + D₁ * p.1) / 2 + (S₂ * p.2.1 ^ 2 + D₂ * p.2.1) / 2 +
          (S₃ * p.2.2 ^ 2 + D₃ * p.2.2) / 2 =
          (S₁ * p.1 ^ 2 + S₂ * p.2.1 ^ 2 + S₃ * p.2.2 ^ 2 +
            D₁ * p.1 + D₂ * p.2.1 + D₃ * p.2.2) / 2 := by omega
      simp only [F, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      rw [← zpow_add₀ (norm_ne_zero_iff.mpr hq0), ← zpow_add₀ (norm_ne_zero_iff.mpr hq0), hdiv]
    exact hs_norm.of_norm
  let me := mainEquiv k r hk_pos hkr_odd
  have hs_me : Summable (F ∘ me) := me.summable_iff.mpr hs_F
  have hts := sum_three_tsum_split hs_me
  dsimp only [Function.comp_apply] at hts
  rw [hF_eq, ← me.tsum_eq F, hts]
  set d₂ : ℤ := (-(k : ℤ) + r - 1) / 2
  have hs_p1 : Summable fun x : Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2) × ℤ × ℤ × ℤ ↦
      F (me (.inl (.inl x))) :=
    hs_me.comp_injective (Sum.inl_injective.comp Sum.inl_injective)
  have hs_p2 : Summable fun x : Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2) × ℤ × ℤ × ℤ ↦
      F (me (.inl (.inr x))) :=
    hs_me.comp_injective (Sum.inl_injective.comp Sum.inr_injective)
  have hs_p3 : Summable fun x : Finset.Icc (1 : ℤ) ((k : ℤ) / 2) × ℤ × ℤ × ℤ ↦
      F (me (.inr x)) :=
    hs_me.comp_injective Sum.inr_injective
  let g1 : ℤ → ℤ × ℤ × ℤ → ℂ := fun α p ↦
    F (p.1 + p.2.1 + p.2.2, p.1 - p.2.1 + p.2.2, (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + α)
  let g2 : ℤ → ℤ × ℤ × ℤ → ℂ := fun α p ↦
    F (p.1 + p.2.1 + p.2.2 + 1, p.1 - p.2.1 + p.2.2,
      (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 + (d₂ + α))
  let g3 : ℤ → ℤ × ℤ × ℤ → ℂ := fun α p ↦
    F (p.1 + p.2.1 + p.2.2, p.1 - p.2.1 + p.2.2 - 1,
      (r : ℤ) * p.1 - ((k : ℤ) - r) * p.2.2 - d₂ - α)
  have ht1 : (∑' x, F (me (.inl (.inl x)))) =
      ∑ α ∈ Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2), ∑' p : ℤ × ℤ × ℤ, g1 α p := by
    have hs1' : Summable fun x : Finset.Icc ((2 - (k : ℤ)) / 2) ((k : ℤ) / 2) × ℤ × ℤ × ℤ ↦
        g1 x.1.1 x.2 :=
      hs_p1.congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inl_inl hk_pos hkr_odd α p)
    rw [← tsum_icc_prod g1 hs1']
    exact tsum_congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inl_inl hk_pos hkr_odd α p)
  have ht2 : (∑' x, F (me (.inl (.inr x)))) =
      ∑ α ∈ Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2), ∑' p : ℤ × ℤ × ℤ, g2 α p := by
    have hs2' : Summable fun x : Finset.Icc (1 : ℤ) (((k : ℤ) + 1) / 2) × ℤ × ℤ × ℤ ↦
        g2 x.1.1 x.2 :=
      hs_p2.congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inl_inr hk_pos hkr_odd α p)
    rw [← tsum_icc_prod g2 hs2']
    exact tsum_congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inl_inr hk_pos hkr_odd α p)
  have ht3 : (∑' x, F (me (.inr x))) =
      ∑ α ∈ Finset.Icc (1 : ℤ) ((k : ℤ) / 2), ∑' p : ℤ × ℤ × ℤ, g3 α p := by
    have hs3' : Summable fun x : Finset.Icc (1 : ℤ) ((k : ℤ) / 2) × ℤ × ℤ × ℤ ↦
        g3 x.1.1 x.2 :=
      hs_p3.congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inr hk_pos hkr_odd α p)
    rw [← tsum_icc_prod g3 hs3']
    exact tsum_congr fun ⟨α, p⟩ ↦ congrArg F (mainEquiv_inr hk_pos hkr_odd α p)
  rw [ht1, ht2, ht3]
  dsimp only [g1, g2, g3, F]
  rw [mainThm3_piece1 hr_pos hkr_pos hkr_odd hS3 hS1_eq h2S1 hSD3 hD12 hD12' hq0 hq1,
    mainThm3_piece2 hr_pos hkr_pos hkr_odd hS3 hS1_eq h2S1 hSD1 hSD3 hD12 hD12' hq0 hq1,
    mainThm3_piece3 hr_pos hkr_pos hkr_odd hS3 hS1_eq h2S1 hSD2 hSD3 hD12 hD12' hq0 hq1]
  ring

end Papers.arxiv_2410_13555
