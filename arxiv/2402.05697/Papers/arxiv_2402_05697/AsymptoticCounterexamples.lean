module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.AsymptoticFormulas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Derivative-Sign Counterexample for `ψ'(x, ρ²)` on `[0, b]` (`main.tex:182, 187`)

This module proves `counterexample_literal_psiDerivLeft_sign_fails`, refuting the literal printed
`(± i ρ a₁)^ν` derivative sign in `ψ^{(ν)}(x, λ)` on `[0, b]`
(`main.tex:182, 187`) on `zeroPotentialJumpSL` at `ν = 1` and
`x = 0`, where the true asymptotic formula (`psi_asymptotics_left`) carries `(∓ i ρ a₁)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Disproof of the literal printed `(± i ρ a₁)^ν` derivative sign in `ψ^{(ν)}(x, λ)` on
`[0, b]` (`main.tex:182, 187`) on `zeroPotentialJumpSL` at `ν = 1`
and `x = 0`, where the true formula (`psi_asymptotics_left`) carries `(∓ i ρ a₁)`. -/
theorem counterexample_literal_psiDerivLeft_sign_fails :
    ¬ (∃ ρ₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (ρ : ℂ), ρ₀ ≤ ‖ρ‖ →
      ∀ x ∈ Icc 0 zeroPotentialJumpSL.b, ∃ δ₁₁ δ₁₂ δ₂₁ δ₂₂ : ℂ,
        ‖δ₁₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₁₂‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₁‖ ≤ C / ‖ρ‖ ∧ ‖δ₂₂‖ ≤ C / ‖ρ‖ ∧
        zeroPotentialJumpSL.psiDerivLeft (ρ ^ 2) x = (4 * zeroPotentialJumpSL.a₁)⁻¹ *
          ((zeroPotentialJumpSL.omegaPlusL *
              Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₂ *
                (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₁₁) -
            zeroPotentialJumpSL.omegaMinusL *
              Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₂ *
                (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₁₂)) *
              (Complex.I * ρ * zeroPotentialJumpSL.a₁) *
              Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₁ *
                ((zeroPotentialJumpSL.b - x : ℝ) : ℂ)) +
           (-zeroPotentialJumpSL.omegaMinusL *
              Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₂ *
                (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₂₁) +
            zeroPotentialJumpSL.omegaPlusL *
              Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₂ *
                (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₂₂)) *
              (-Complex.I * ρ * zeroPotentialJumpSL.a₁) *
              Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₁ *
                ((zeroPotentialJumpSL.b - x : ℝ) : ℂ)))) := by
  rintro ⟨ρ₀, hρ₀, C, hC, hlit⟩
  let k : ℕ := Nat.ceil (max ρ₀ (4 * C + 4)) + 1
  let t : ℝ := 2 * (k : ℝ) * Real.pi
  let ρ : ℂ := (t : ℂ)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmax : max ρ₀ (4 * C + 4) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have ht_ge_k : 6 * (k : ℝ) ≤ t := by
    dsimp only [t]; nlinarith only [hpi, hk1]
  have ht_ge_ρ₀ : ρ₀ ≤ t :=
    le_trans (le_max_left _ _) (hmax.trans (by linarith only [ht_ge_k, hk1]))
  have ht_ge_4C : 4 * C + 4 ≤ t :=
    le_trans (le_max_right _ _) (hmax.trans (by linarith only [ht_ge_k, hk1]))
  have ht_pos : 0 < t := by linarith only [hC, ht_ge_4C]
  have hρ_norm : ‖ρ‖ = t := by
    dsimp only [ρ]; rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  obtain ⟨δ₁₁, δ₁₂, δ₂₁, δ₂₂, h11, h12, h21, h22, heq⟩ :=
    hlit ρ (hρ_norm.symm ▸ ht_ge_ρ₀) 0 (left_mem_Icc.mpr zeroPotentialJumpSL.hb_pos.le)
  have hcos : Complex.cos ρ = 1 := by
    have ht_eq : ρ = (((k : ℕ) : ℝ) * (2 * Real.pi) : ℝ) := by dsimp only [ρ, t]; push_cast; ring
    rw [ht_eq, ← Complex.ofReal_cos, Real.cos_nat_mul_two_pi, Complex.ofReal_one]
  have hsin : Complex.sin ρ = 0 := by
    have ht_eq : ρ = (((2 * k : ℕ) : ℝ) * Real.pi : ℝ) := by dsimp only [ρ, t]; push_cast; ring
    rw [ht_eq, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have hexp_pi : Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₂ *
      (zeroPotentialJumpSL.l₂ : ℂ)) = 1 := by
    have h1 : Complex.I * ρ * zeroPotentialJumpSL.a₂ * (zeroPotentialJumpSL.l₂ : ℂ) =
        (((k : ℕ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      rw [zeroPotentialJumpSL_a₂, zeroPotentialJumpSL.l₂_apply, zeroPotentialJumpSL_T,
        zeroPotentialJumpSL_b]
      dsimp only [ρ, t]; push_cast; ring
    have h2 : (((k : ℕ) : ℝ) * (2 * Real.pi) : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_nat_mul_two_pi, h2, Real.sin_nat_mul_pi]
    simp
  have hexp_npi : Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₂ *
      (zeroPotentialJumpSL.l₂ : ℂ)) = 1 := by
    have h1 : -Complex.I * ρ * zeroPotentialJumpSL.a₂ * (zeroPotentialJumpSL.l₂ : ℂ) =
        -(Complex.I * ρ * zeroPotentialJumpSL.a₂ * (zeroPotentialJumpSL.l₂ : ℂ)) := by ring
    rw [h1, Complex.exp_neg, hexp_pi, inv_one]
  have hpsi_lhs : zeroPotentialJumpSL.psiDerivLeft (ρ ^ 2) 0 =
      -ρ * Complex.exp (2 * ρ) + ρ * Complex.exp (-2 * ρ) := by
    have h0 := (zeroPotentialJumpSL_psiLeft_eq ρ (left_mem_Icc.mpr zero_le_one)).2
    rw [h0, hcos, hsin, sub_zero, Complex.ofReal_one, mul_one, mul_one, mul_zero, zero_mul,
      add_zero, Complex.sinh]
    ring
  have hexp_2p : Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₁ *
      ((zeroPotentialJumpSL.b - 0 : ℝ) : ℂ)) = Complex.exp (-2 * ρ) := by
    rw [zeroPotentialJumpSL_a₁, zeroPotentialJumpSL_b, sub_zero, Complex.ofReal_one, mul_one]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hexp_2n : Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₁ *
      ((zeroPotentialJumpSL.b - 0 : ℝ) : ℂ)) = Complex.exp (2 * ρ) := by
    rw [zeroPotentialJumpSL_a₁, zeroPotentialJumpSL_b, sub_zero, Complex.ofReal_one, mul_one]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hωp : zeroPotentialJumpSL.omegaPlusL = 1 + 2 * Complex.I := by
    rw [JumpSturmLiouville.omegaPlusL_apply, zeroPotentialJumpSL_a₁,
      zeroPotentialJumpSL_a₂, zeroPotentialJumpSL_d₁]
    ring
  have hωm : zeroPotentialJumpSL.omegaMinusL = 1 - 2 * Complex.I := by
    rw [JumpSturmLiouville.omegaMinusL_apply, zeroPotentialJumpSL_a₁,
      zeroPotentialJumpSL_a₂, zeroPotentialJumpSL_d₁]
    ring
  let err : ℂ := (8 * Complex.I)⁻¹ *
    (((1 + 2 * Complex.I) * δ₁₁ - (1 - 2 * Complex.I) * δ₁₂) * (-2 * ρ) * Complex.exp (-2 * ρ) +
     (-(1 - 2 * Complex.I) * δ₂₁ + (1 + 2 * Complex.I) * δ₂₂) * (2 * ρ) * Complex.exp (2 * ρ))
  have hrhs_eq : (4 * zeroPotentialJumpSL.a₁)⁻¹ *
      ((zeroPotentialJumpSL.omegaPlusL *
          Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₂ *
            (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₁₁) -
        zeroPotentialJumpSL.omegaMinusL *
          Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₂ *
            (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₁₂)) *
          (Complex.I * ρ * zeroPotentialJumpSL.a₁) *
          Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₁ *
            ((zeroPotentialJumpSL.b - 0 : ℝ) : ℂ)) +
       (-zeroPotentialJumpSL.omegaMinusL *
          Complex.exp (Complex.I * ρ * zeroPotentialJumpSL.a₂ *
            (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₂₁) +
        zeroPotentialJumpSL.omegaPlusL *
          Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₂ *
            (zeroPotentialJumpSL.l₂ : ℂ)) * (1 + δ₂₂)) *
          (-Complex.I * ρ * zeroPotentialJumpSL.a₁) *
          Complex.exp (-Complex.I * ρ * zeroPotentialJumpSL.a₁ *
            ((zeroPotentialJumpSL.b - 0 : ℝ) : ℂ))) =
      ρ * Complex.exp (2 * ρ) - ρ * Complex.exp (-2 * ρ) + err := by
    rw [hexp_pi, hexp_npi, hexp_2p, hexp_2n, hωp, hωm, zeroPotentialJumpSL_a₁]
    dsimp only [err]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    have hexp_neg : Complex.exp (-(2 * ρ)) = Complex.exp (-2 * ρ) := by congr 1; ring
    have hi0 : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi0]
    simp only [hi, hexp_neg]
    ring
  rw [hpsi_lhs, hrhs_eq] at heq
  have hmain_eq : 2 * ρ * Complex.exp (2 * ρ) = 2 * ρ * Complex.exp (-2 * ρ) - err := by
    linear_combination heq.symm
  have hnorm_lhs : ‖2 * ρ * Complex.exp (2 * ρ)‖ = 2 * t * Real.exp (2 * t) := by
    rw [norm_mul, norm_mul, norm_ofNat, hρ_norm, show 2 * ρ = ((2 * t : ℝ) : ℂ) by
      dsimp only [ρ]; push_cast; ring, Complex.norm_exp_ofReal]
  have hnorm_neg : ‖2 * ρ * Complex.exp (-2 * ρ)‖ ≤ 2 * t := by
    rw [norm_mul, norm_mul, norm_ofNat, hρ_norm, show -2 * ρ = ((-2 * t : ℝ) : ℂ) by
      dsimp only [ρ]; push_cast; ring, Complex.norm_exp_ofReal]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  have hnorm_err : ‖err‖ ≤ 3 * C * Real.exp (2 * t) := by
    rw [hρ_norm] at h11 h12 h21 h22
    have h1p : ‖(1 : ℂ) + 2 * Complex.I‖ ≤ 3 := by
      calc ‖(1 : ℂ) + 2 * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖2 * Complex.I‖ := norm_add_le _ _
        _ = 3 := by rw [norm_one, norm_mul, norm_ofNat, Complex.norm_I]; norm_num
    have h1m : ‖(1 : ℂ) - 2 * Complex.I‖ ≤ 3 := by
      calc ‖(1 : ℂ) - 2 * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖2 * Complex.I‖ := norm_sub_le _ _
        _ = 3 := by rw [norm_one, norm_mul, norm_ofNat, Complex.norm_I]; norm_num
    have hexp_pos_re : ‖Complex.exp (2 * ρ)‖ = Real.exp (2 * t) := by
      rw [show 2 * ρ =
        ((2 * t : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring, Complex.norm_exp_ofReal]
    have hexp_neg_le : ‖Complex.exp (-2 * ρ)‖ ≤ Real.exp (2 * t) := by
      rw [show -2 * ρ = ((-2 * t : ℝ) : ℂ) by dsimp only [ρ]; push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (by linarith)
    have h8i : ‖(8 * Complex.I)⁻¹‖ = 1 / 8 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, one_div]
    have h2rho : ‖-2 * ρ‖ = 2 * t ∧ ‖2 * ρ‖ = 2 * t := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_neg, norm_ofNat, hρ_norm]
      · rw [norm_mul, norm_ofNat, hρ_norm]
    have hb1 : ‖(1 + 2 * Complex.I) * δ₁₁ - (1 - 2 * Complex.I) * δ₁₂‖ ≤ 6 * (C / t) := by
      calc ‖(1 + 2 * Complex.I) * δ₁₁ - (1 - 2 * Complex.I) * δ₁₂‖
          ≤ ‖1 + 2 * Complex.I‖ * ‖δ₁₁‖ + ‖1 - 2 * Complex.I‖ * ‖δ₁₂‖ := by
            simpa [norm_mul] using norm_sub_le ((1 + 2 * Complex.I) * δ₁₁)
              ((1 - 2 * Complex.I) * δ₁₂)
        _ ≤ 3 * (C / t) + 3 * (C / t) :=
            add_le_add (mul_le_mul h1p h11 (norm_nonneg _) (by positivity))
              (mul_le_mul h1m h12 (norm_nonneg _) (by positivity))
        _ = 6 * (C / t) := by ring
    have hb2 : ‖-(1 - 2 * Complex.I) * δ₂₁ + (1 + 2 * Complex.I) * δ₂₂‖ ≤ 6 * (C / t) := by
      calc ‖-(1 - 2 * Complex.I) * δ₂₁ + (1 + 2 * Complex.I) * δ₂₂‖
          ≤ ‖-(1 - 2 * Complex.I) * δ₂₁‖ + ‖(1 + 2 * Complex.I) * δ₂₂‖ := norm_add_le _ _
        _ = ‖1 - 2 * Complex.I‖ * ‖δ₂₁‖ + ‖1 + 2 * Complex.I‖ * ‖δ₂₂‖ := by
            rw [norm_mul, norm_neg, norm_mul]
        _ ≤ 3 * (C / t) + 3 * (C / t) :=
            add_le_add (mul_le_mul h1m h21 (norm_nonneg _) (by positivity))
              (mul_le_mul h1p h22 (norm_nonneg _) (by positivity))
        _ = 6 * (C / t) := by ring
    have ht1 : ‖((1 + 2 * Complex.I) * δ₁₁ - (1 - 2 * Complex.I) * δ₁₂) *
          (-2 * ρ) * Complex.exp (-2 * ρ)‖ ≤ 12 * C * Real.exp (2 * t) := by
      rw [norm_mul, norm_mul, h2rho.1]
      calc ‖(1 + 2 * Complex.I) * δ₁₁ - (1 - 2 * Complex.I) * δ₁₂‖ * (2 * t) *
            ‖Complex.exp (-2 * ρ)‖
          ≤ (6 * (C / t)) * (2 * t) * Real.exp (2 * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb1 (by positivity)) hexp_neg_le
              (norm_nonneg _) (by positivity)
        _ = 12 * C * Real.exp (2 * t) := by field_simp [ht_pos.ne']; ring
    have ht2 : ‖(-(1 - 2 * Complex.I) * δ₂₁ + (1 + 2 * Complex.I) * δ₂₂) *
          (2 * ρ) * Complex.exp (2 * ρ)‖ ≤ 12 * C * Real.exp (2 * t) := by
      rw [norm_mul, norm_mul, h2rho.2, hexp_pos_re]
      calc ‖-(1 - 2 * Complex.I) * δ₂₁ + (1 + 2 * Complex.I) * δ₂₂‖ * (2 * t) *
            Real.exp (2 * t)
          ≤ (6 * (C / t)) * (2 * t) * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 (by positivity))
              (Real.exp_pos _).le
        _ = 12 * C * Real.exp (2 * t) := by field_simp [ht_pos.ne']; ring
    dsimp only [err]
    rw [norm_mul, h8i]
    calc (1 / 8 : ℝ) * ‖_ + _‖ ≤ (1 / 8 : ℝ) * (12 * C * Real.exp (2 * t) +
          12 * C * Real.exp (2 * t)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (by norm_num)
      _ = 3 * C * Real.exp (2 * t) := by ring
  have hmain_le : 2 * t * Real.exp (2 * t) ≤ 2 * t + 3 * C * Real.exp (2 * t) := by
    calc 2 * t * Real.exp (2 * t) = ‖2 * ρ * Complex.exp (2 * ρ)‖ := hnorm_lhs.symm
      _ = ‖2 * ρ * Complex.exp (-2 * ρ) - err‖ := by rw [hmain_eq]
      _ ≤ ‖2 * ρ * Complex.exp (-2 * ρ)‖ + ‖err‖ := norm_sub_le _ _
      _ ≤ 2 * t + 3 * C * Real.exp (2 * t) := add_le_add hnorm_neg hnorm_err
  have hexp_ge8 : (8 : ℝ) ≤ Real.exp (2 * t) := by
    linarith only [Real.add_one_le_exp (2 * t), ht_ge_4C, hC]
  have h2t_le : 2 * t ≤ (1 / 4 : ℝ) * t * Real.exp (2 * t) := by nlinarith only [hexp_ge8, ht_pos]
  have h3C_le : 3 * C * Real.exp (2 * t) ≤ (3 / 4 : ℝ) * t * Real.exp (2 * t) := by
    have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos _
    nlinarith only [ht_ge_4C, hexp_pos]
  have hcontr : 2 * t * Real.exp (2 * t) ≤ t * Real.exp (2 * t) := by
    linarith only [hmain_le, h2t_le, h3C_le]
  have hpos_rhs : 0 < t * Real.exp (2 * t) := mul_pos ht_pos (Real.exp_pos _)
  linarith only [hcontr, hpos_rhs]

end Papers.arxiv_2402_05697
