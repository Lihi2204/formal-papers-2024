module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03917.GeneralHomogeneousUpper

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Optimal Recovery Theorems for General Homogeneous Weights ($2 < p \le \infty$)

Completion of Theorem 1 (`main.tex` lines 157–185) from Section 3 of
K. Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*
(`arXiv:2404.03917`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Optimal recovery error and sharp inequality constant**:
   `optimalErrorHomog`, `sharpConstHomog`, `optimalErrorHomog_eq_sharpConstHomog_mul_rpow`,
   `sharpConstHomog_pos`, and `optimalErrorHomog_pos`.
2. **Exact optimal recovery error and optimality of $\widehat{m}$**:
   `optimalRecoveryError_homogeneous` and `methodError_optimalMethodHomog_eq`.
3. **Sharp Carlson/Kolmogorov-type inequality (Theorem 1) and unified Theorem 1**:
   `norm_opLambda_homogeneous_le`, `sharpConstHomog_optimal`, and
   `theorem_1_optimalRecovery_homogeneous`.

## Main declarations

- `Papers.arxiv_2404_03917.optimalErrorHomog`,
  `Papers.arxiv_2404_03917.sharpConstHomog`,
  `Papers.arxiv_2404_03917.optimalErrorHomog_eq_sharpConstHomog_mul_rpow`,
  `Papers.arxiv_2404_03917.sharpConstHomog_pos`,
  `Papers.arxiv_2404_03917.optimalErrorHomog_pos`,
  `Papers.arxiv_2404_03917.optimalRecoveryError_homogeneous`,
  `Papers.arxiv_2404_03917.methodError_optimalMethodHomog_eq`,
  `Papers.arxiv_2404_03917.norm_opLambda_homogeneous_le`,
  `Papers.arxiv_2404_03917.sharpConstHomog_optimal`,
  `Papers.arxiv_2404_03917.theorem_1_optimalRecovery_homogeneous`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 3, Theorem 1, lines 157–185): `optimalErrorHomog`,
  `sharpConstHomog`,
  `optimalRecoveryError_homogeneous`, `methodError_optimalMethodHomog_eq`,
  `norm_opLambda_homogeneous_le`, `sharpConstHomog_optimal`,
  `theorem_1_optimalRecovery_homogeneous`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Optimal Error and Sharp Inequality Constant Definitions -/

section Definitions

/-- Exact optimal recovery error
$E_p(\Lambda, D) = (2\pi)^{-d\gamma/2} C_p(\nu, \eta) I^{1/q^*} \delta^\gamma$. -/
@[expose] noncomputable def optimalErrorHomog (d : ℕ) (p : ℝ≥0∞) (ν η δ Ival : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) * gammaHomog d p ν η / 2) * cpConst d p ν η *
    Ival ^ (1 / qStarHomog d p ν η) * δ ^ gammaHomog d p ν η

/-- Sharp constant
$K = C_p(\nu, \eta) I^{1/q^*} / (2\pi)^{d\gamma/2}$
in the Carlson/Kolmogorov-type inequality of Theorem 1 (`main.tex` lines 178–184) for homogeneous
weights. -/
@[expose] noncomputable def sharpConstHomog (d : ℕ) (p : ℝ≥0∞) (ν η Ival : ℝ) : ℝ :=
  cpConst d p ν η * Ival ^ (1 / qStarHomog d p ν η) /
    (2 * Real.pi) ^ ((d : ℝ) * gammaHomog d p ν η / 2)

/-- Factorization $E_p(\Lambda, D) = K \delta^\gamma$. -/
theorem optimalErrorHomog_eq_sharpConstHomog_mul_rpow (d : ℕ) (p : ℝ≥0∞) (ν η δ Ival : ℝ) :
    optimalErrorHomog d p ν η δ Ival =
      sharpConstHomog d p ν η Ival * δ ^ gammaHomog d p ν η := by
  unfold optimalErrorHomog sharpConstHomog
  have hneg : -(d : ℝ) * gammaHomog d p ν η / 2 = -((d : ℝ) * gammaHomog d p ν η / 2) := by ring
  rw [hneg, Real.rpow_neg (by positivity), div_eq_mul_inv]
  ring

/-- Positivity of `sharpConstHomog` under the hypotheses of Theorem 1. -/
theorem sharpConstHomog_pos {d : ℕ} {p : ℝ≥0∞} {ν η Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI : 0 < Ival) :
    0 < sharpConstHomog d p ν η Ival := by
  have hcp := cpConst_pos (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos hγ_lt_one
  unfold sharpConstHomog
  positivity

/-- Positivity of `optimalErrorHomog` under the hypotheses of Theorem 1. -/
theorem optimalErrorHomog_pos {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ) (hI : 0 < Ival) :
    0 < optimalErrorHomog d p ν η δ Ival := by
  rw [optimalErrorHomog_eq_sharpConstHomog_mul_rpow]
  exact mul_pos (sharpConstHomog_pos hp hγ_pos hγ_lt_one hI) (Real.rpow_pos_of_pos hδ _)

end Definitions

/-! ### Private Parameter, Radial-Spherical, and Extremal Helpers -/

section Helpers

private lemma optimalErrorHomog_eq_one_div (d : ℕ) (p : ℝ≥0∞) (ν η δ Ival : ℝ) :
    optimalErrorHomog d p ν η δ Ival =
      1 / (2 * Real.pi) ^ ((d : ℝ) * gammaHomog d p ν η / 2) *
        cpConst d p ν η * Ival ^ (1 / qStarHomog d p ν η) * δ ^ gammaHomog d p ν η := by
  unfold optimalErrorHomog
  have hneg : -(d : ℝ) * gammaHomog d p ν η / 2 = -((d : ℝ) * gammaHomog d p ν η / 2) := by ring
  rw [hneg, Real.rpow_neg Real.two_pi_pos.le]
  simp only [one_div]

private lemma qStar_mul_gamma_div_two_eq {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) :
    qStarHomog d p ν η * gammaHomog d p ν η / 2 =
      qStarHomog d p ν η * gammaHomog d p ν η * invP p + 1 := by
  have h1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  linarith [show qStarHomog d p ν η * gammaHomog d p ν η / 2 =
    qStarHomog d p ν η * gammaHomog d p ν η * invP p +
      qStarHomog d p ν η * gammaHomog d p ν η * (1 / 2 - invP p) by ring]

private lemma neg_two_mul_invP_eq {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) :
    -(2 * invP p) = 1 / (qStarHomog d p ν η * gammaHomog d p ν η * invP p + 1) - 1 := by
  have hqs : 0 < qStarHomog d p ν η := qStarHomog_pos hp hγ_pos
  have h1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  rw [← qStar_mul_gamma_div_two_eq hp hγ_pos]
  have h2 : 2 * (qStarHomog d p ν η * gammaHomog d p ν η * (1 / 2 - invP p)) /
      (qStarHomog d p ν η * gammaHomog d p ν η) - 1 = -(2 * invP p) := by
    field_simp [hqs.ne', hγ_pos.ne']
    ring
  rw [← h2, h1]
  field_simp [hqs.ne', hγ_pos.ne']

private lemma betaHomog_pos {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ) (hI : 0 < Ival) :
    0 < betaHomog d p ν η δ Ival := by
  have hcp := cpConst_pos (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos hγ_lt_one
  have h1γ : 0 < 1 - gammaHomog d p ν η := sub_pos.mpr hγ_lt_one
  rw [betaHomog_def]
  dsimp only
  positivity

private lemma betaHomog_eq_one_sub_gamma_mul_sq {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hδ : 0 < δ) (hI : 0 < Ival) :
    betaHomog d p ν η δ Ival =
      (1 - gammaHomog d p ν η) * (optimalErrorHomog d p ν η δ Ival) ^ 2 := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have h1 : qs * γ * (1 / 2 - invP p) = 1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  have hI_exp : (Ival ^ (1 / 2 - invP p)) ^ (2 * γ) = (Ival ^ (1 / qs)) ^ 2 := by
    rw [← Real.rpow_mul hI.le, ← Real.rpow_natCast (Ival ^ (1 / qs)) 2, ← Real.rpow_mul hI.le,
      Nat.cast_ofNat]
    congr 1
    calc
      (1 / 2 - invP p) * (2 * γ) = 2 * (qs * γ * (1 / 2 - invP p)) / qs := by
        field_simp [hqs.ne']
      _ = 1 / qs * 2 := by rw [h1]; ring
  have hδ_exp : δ ^ (2 * γ) = (δ ^ γ) ^ 2 := by
    rw [← Real.rpow_natCast (δ ^ γ) 2, ← Real.rpow_mul hδ.le, Nat.cast_ofNat, mul_comm]
  have hpi_exp : ((2 * Real.pi) ^ (-(d : ℝ) * γ / 2)) ^ 2 = ((2 * Real.pi) ^ ((d : ℝ) * γ))⁻¹ := by
    rw [← Real.rpow_natCast ((2 * Real.pi) ^ _) 2, ← Real.rpow_mul Real.two_pi_pos.le,
      Nat.cast_ofNat, show -(d : ℝ) * γ / 2 * 2 = -((d : ℝ) * γ) by ring,
      Real.rpow_neg Real.two_pi_pos.le]
  rw [betaHomog_def]
  unfold optimalErrorHomog
  dsimp only
  change (1 - γ) / (2 * Real.pi) ^ ((d : ℝ) * γ) * (cpConst d p ν η) ^ 2 *
      (δ * Ival ^ (1 / 2 - invP p)) ^ (2 * γ) =
    (1 - γ) * ((2 * Real.pi) ^ (-(d : ℝ) * γ / 2) * cpConst d p ν η *
      Ival ^ (1 / qs) * δ ^ γ) ^ 2
  rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hI.le _), hI_exp, hδ_exp,
    mul_pow, mul_pow, mul_pow, hpi_exp, div_eq_mul_inv]
  ring

private lemma holder_second_term_eq {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ) (hI : 0 < Ival) :
    let γ := gammaHomog d p ν η
    let u := qStarHomog d p ν η * γ * invP p + 1
    let v := qStarHomog d p ν η * (1 - γ) / 2
    let B0 := ProbabilityTheory.beta u v / (2 * |ν - η|)
    (2 * Real.pi) ^ (-(d : ℝ)) * (γ * B0 * Ival) ^ (1 / u) *
        (betaHomog d p ν η δ Ival) ^ (-v / u) * δ ^ (2 : ℝ) =
      γ * (optimalErrorHomog d p ν η δ Ival) ^ 2 := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set u := qs * γ * invP p + 1
  set v := qs * (1 - γ) / 2
  set B0 := ProbabilityTheory.beta u v / (2 * |ν - η|)
  obtain ⟨hu, hv, _, _, _, _⟩ := beta_shift_identity (d := d) (p := p) (ν := ν) (η := η)
    hp hγ_pos hγ_lt_one
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have h1 : qs * γ * (1 / 2 - invP p) = 1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  have hu_val : u = qs * γ / 2 := (qStar_mul_gamma_div_two_eq hp hγ_pos).symm
  have hν_η : 0 < 2 * |ν - η| := mul_pos two_pos (abs_pos.mpr (nu_sub_eta_ne_zero hγ_pos))
  have hB0 : 0 < B0 := div_pos (ProbabilityTheory.beta_pos hu hv) hν_η
  have hβ_pos : 0 < betaHomog d p ν η δ Ival := betaHomog_pos hp hγ_pos hγ_lt_one hδ hI
  have hβ_eq : betaHomog d p ν η δ Ival =
      (2 * Real.pi) ^ (-(d : ℝ) * γ) * γ ^ (-2 * γ * invP p) * (1 - γ) ^ γ *
        (B0 * Ival) ^ (2 / qs) * δ ^ (2 * γ) := by
    rw [betaHomog_eq_one_sub_gamma_mul_sq hp hγ_pos hδ hI]
    unfold optimalErrorHomog
    rw [cpConst_def]
    dsimp only
    change (1 - γ) * ((2 * Real.pi) ^ (-(d : ℝ) * γ / 2) *
        (γ ^ (-γ * invP p) * (1 - γ) ^ (-(1 - γ) / 2) * B0 ^ (1 / qs)) *
        Ival ^ (1 / qs) * δ ^ γ) ^ 2 = _
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast ((2 * Real.pi) ^ _) 2, ← Real.rpow_mul Real.two_pi_pos.le,
      ← Real.rpow_natCast (γ ^ _) 2, ← Real.rpow_mul hγ_pos.le,
      ← Real.rpow_natCast ((1 - γ) ^ _) 2, ← Real.rpow_mul h1γ.le,
      ← Real.rpow_natCast (B0 ^ _) 2, ← Real.rpow_mul hB0.le,
      ← Real.rpow_natCast (Ival ^ _) 2, ← Real.rpow_mul hI.le,
      ← Real.rpow_natCast (δ ^ _) 2, ← Real.rpow_mul hδ.le, Nat.cast_ofNat]
    have h1γ_comb : (1 - γ) * (1 - γ) ^ (-(1 - γ) / 2 * 2) = (1 - γ) ^ γ := by
      rw [← Real.rpow_one_add' h1γ.le (by linarith : 1 + -(1 - γ) / 2 * 2 ≠ 0)]
      congr 1; ring
    have hBI_comb : B0 ^ (1 / qs * 2) * Ival ^ (1 / qs * 2) = (B0 * Ival) ^ (2 / qs) := by
      rw [show (1 / qs * 2 : ℝ) = 2 / qs by ring, ← Real.mul_rpow hB0.le hI.le]
    have he1 : -(d : ℝ) * γ / 2 * 2 = -(d : ℝ) * γ := by ring
    have he2 : -γ * invP p * 2 = -2 * γ * invP p := by ring
    have he3 : γ * 2 = 2 * γ := by ring
    calc
      (1 - γ) * ((2 * Real.pi) ^ (-(d : ℝ) * γ / 2 * 2) *
          (γ ^ (-γ * invP p * 2) * (1 - γ) ^ (-(1 - γ) / 2 * 2) * B0 ^ (1 / qs * 2)) *
          Ival ^ (1 / qs * 2) * δ ^ (γ * 2))
          = (2 * Real.pi) ^ (-(d : ℝ) * γ) * γ ^ (-2 * γ * invP p) *
              ((1 - γ) * (1 - γ) ^ (-(1 - γ) / 2 * 2)) *
              (B0 ^ (1 / qs * 2) * Ival ^ (1 / qs * 2)) * δ ^ (2 * γ) := by
            rw [he1, he2, he3]; ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) * γ) * γ ^ (-2 * γ * invP p) * (1 - γ) ^ γ *
            (B0 * Ival) ^ (2 / qs) * δ ^ (2 * γ) := by rw [h1γ_comb, hBI_comb]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
  have hv_div_u : v / u = (1 - γ) / γ := by
    calc
      v / u = (qs * (1 - γ) / 2) / (qs * γ / 2) := by rw [hu_val]
      _ = (1 - γ) / γ := by field_simp [hqs.ne', hγ_pos.ne']
  have hinv_u : 1 / u = 1 - 2 * invP p := by
    calc
      1 / u = 1 / (qs * γ / 2) := by rw [hu_val]
      _ = 2 * (qs * γ * (1 / 2 - invP p)) / (qs * γ) := by rw [h1]; ring
      _ = 1 - 2 * invP p := by field_simp [hqs.ne', hγ_pos.ne']
  have hqs_u : 2 / qs * (-v / u) + 1 / u = 2 / qs := by
    have hvu : -v / u = -(v / u) := neg_div u v
    rw [hvu, hv_div_u, hinv_u]
    have hqs_id : 2 / qs = γ * (1 - 2 * invP p) := by
      calc
        2 / qs = 2 * (qs * γ * (1 / 2 - invP p)) / qs := by rw [h1]; ring
        _ = γ * (1 - 2 * invP p) := by field_simp [hqs.ne']
    rw [hqs_id]; field_simp [hγ_pos.ne']; ring
  have hβ_pow : (betaHomog d p ν η δ Ival) ^ (-v / u) =
      (2 * Real.pi) ^ ((d : ℝ) * (1 - γ)) * γ ^ (2 * (1 - γ) * invP p) *
        (1 - γ) ^ (-(1 - γ)) * (B0 * Ival) ^ (2 / qs * (-v / u)) * δ ^ (-2 * (1 - γ)) := by
    have hvu : -v / u = -(v / u) := neg_div u v
    rw [hβ_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg hB0.le hI.le) _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg h1γ.le _),
      Real.mul_rpow (Real.rpow_nonneg Real.two_pi_pos.le _) (Real.rpow_nonneg hγ_pos.le _),
      ← Real.rpow_mul Real.two_pi_pos.le, ← Real.rpow_mul hγ_pos.le,
      ← Real.rpow_mul h1γ.le, ← Real.rpow_mul (mul_nonneg hB0.le hI.le), ← Real.rpow_mul hδ.le]
    have e1 : -(d : ℝ) * γ * (-v / u) = (d : ℝ) * (1 - γ) := by
      rw [hvu, hv_div_u]; field_simp [hγ_pos.ne']
    have e2 : -2 * γ * invP p * (-v / u) = 2 * (1 - γ) * invP p := by
      rw [hvu, hv_div_u]; field_simp [hγ_pos.ne']
    have e3 : γ * (-v / u) = -(1 - γ) := by
      rw [hvu, hv_div_u]; field_simp [hγ_pos.ne']
    have e4 : 2 * γ * (-v / u) = -2 * (1 - γ) := by
      rw [hvu, hv_div_u]; field_simp [hγ_pos.ne']
    rw [e1, e2, e3, e4]
  dsimp only
  rw [mul_assoc γ B0 Ival, Real.mul_rpow hγ_pos.le (mul_nonneg hB0.le hI.le), hβ_pow]
  have hpi_comb : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) * (1 - γ)) =
      (2 * Real.pi) ^ (-(d : ℝ) * γ) := by
    rw [← Real.rpow_add Real.two_pi_pos]; congr 1; ring
  have hγ_comb : γ ^ (1 / u) * γ ^ (2 * (1 - γ) * invP p) = γ * γ ^ (-2 * γ * invP p) := by
    have hpow_ne : 1 + -2 * γ * invP p ≠ 0 := by nlinarith [invP_nonneg p, invP_lt_half hp]
    rw [← Real.rpow_add hγ_pos, ← Real.rpow_one_add' hγ_pos.le hpow_ne, hinv_u]
    congr 1; ring
  have hBI_comb : (B0 * Ival) ^ (1 / u) * (B0 * Ival) ^ (2 / qs * (-v / u)) =
      (B0 * Ival) ^ (2 / qs) := by
    rw [← Real.rpow_add (mul_pos hB0 hI), add_comm, hqs_u]
  have hδ_comb : δ ^ (-2 * (1 - γ)) * δ ^ (2 : ℝ) = δ ^ (2 * γ) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  have h1γ_pow : (1 - γ) ^ (-(1 - γ)) = (1 - γ) ^ γ / (1 - γ) := by
    rw [eq_div_iff h1γ.ne', ← Real.rpow_add_one h1γ.ne']; congr 1; ring
  calc
    (2 * Real.pi) ^ (-(d : ℝ)) * (γ ^ (1 / u) * (B0 * Ival) ^ (1 / u)) *
        ((2 * Real.pi) ^ ((d : ℝ) * (1 - γ)) * γ ^ (2 * (1 - γ) * invP p) *
          (1 - γ) ^ (-(1 - γ)) * (B0 * Ival) ^ (2 / qs * (-v / u)) * δ ^ (-2 * (1 - γ))) *
        δ ^ (2 : ℝ)
        = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) * (1 - γ))) *
            (γ ^ (1 / u) * γ ^ (2 * (1 - γ) * invP p)) *
            (1 - γ) ^ (-(1 - γ)) *
            ((B0 * Ival) ^ (1 / u) * (B0 * Ival) ^ (2 / qs * (-v / u))) *
            (δ ^ (-2 * (1 - γ)) * δ ^ (2 : ℝ)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) * γ) * (γ * γ ^ (-2 * γ * invP p)) *
          ((1 - γ) ^ γ / (1 - γ)) * (B0 * Ival) ^ (2 / qs) * δ ^ (2 * γ) := by
          rw [hpi_comb, hγ_comb, h1γ_pow, hBI_comb, hδ_comb]
    _ = γ * ((1 - γ) * (optimalErrorHomog d p ν η δ Ival) ^ 2) / (1 - γ) := by
          rw [← betaHomog_eq_one_sub_gamma_mul_sq hp hγ_pos hδ hI, hβ_eq]; ring
    _ = γ * (optimalErrorHomog d p ν η δ Ival) ^ 2 := by
          rw [mul_div_assoc, mul_div_cancel_left₀ _ h1γ.ne']

private lemma extremal_opD_norm_sq_eq {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ) (hI : 0 < Ival) :
    let γ := gammaHomog d p ν η
    let u := qStarHomog d p ν η * γ * invP p + 1
    let v := qStarHomog d p ν η * (1 - γ) / 2
    let B0 := ProbabilityTheory.beta u v / (2 * |ν - η|)
    let β := betaHomog d p ν η δ Ival
    (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) *
        (β ^ (-v) * γ * B0 * Ival) ^ (-(2 * invP p)) *
        (β ^ (-v - 1) * (1 - γ) * B0 * Ival) = 1 := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set u := qs * γ * invP p + 1
  set v := qs * (1 - γ) / 2
  set B0 := ProbabilityTheory.beta u v / (2 * |ν - η|)
  set β := betaHomog d p ν η δ Ival
  obtain ⟨hu, hv, _, _, _, _⟩ := beta_shift_identity (d := d) (p := p) (ν := ν) (η := η)
    hp hγ_pos hγ_lt_one
  have hν_η : 0 < 2 * |ν - η| := mul_pos two_pos (abs_pos.mpr (nu_sub_eta_ne_zero hγ_pos))
  have hB0 : 0 < B0 := div_pos (ProbabilityTheory.beta_pos hu hv) hν_η
  have hβ_pos : 0 < β := betaHomog_pos hp hγ_pos hγ_lt_one hδ hI
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
  have hE_pos : 0 < optimalErrorHomog d p ν η δ Ival :=
    optimalErrorHomog_pos hp hγ_pos hγ_lt_one hδ hI
  set Mp : ℝ := β ^ (-v) * γ * B0 * Ival
  have hMp : 0 < Mp := by positivity
  have hexp : -(2 * invP p) = 1 / u - 1 := neg_two_mul_invP_eq hp hγ_pos
  have hMp_pow : Mp ^ (-(2 * invP p)) = Mp ^ (1 / u) / Mp := by
    rw [hexp, Real.rpow_sub hMp, Real.rpow_one]
  have hβ_sub : β ^ (-v - 1) = β ^ (-v) / β := by
    rw [Real.rpow_sub hβ_pos, Real.rpow_one]
  have h2 := holder_second_term_eq (d := d) (p := p) (ν := ν) (η := η) (δ := δ) (Ival := Ival)
    hp hγ_pos hγ_lt_one hδ hI
  dsimp only at h2
  have hMp_split : Mp ^ (1 / u) = (γ * B0 * Ival) ^ (1 / u) * β ^ (-v / u) := by
    have heq : Mp = (γ * B0 * Ival) * β ^ (-v) := by dsimp [Mp]; ring
    rw [heq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ_pos.le _),
      ← Real.rpow_mul hβ_pos.le, show -v * (1 / u) = -v / u by ring]
  dsimp only
  change (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) * Mp ^ (-(2 * invP p)) *
      (β ^ (-v - 1) * (1 - γ) * B0 * Ival) = 1
  have hMp_div : (β ^ (-v) * γ * B0 * Ival) / Mp = 1 := div_self hMp.ne'
  have hβ_sq : β = (1 - γ) * (optimalErrorHomog d p ν η δ Ival) ^ 2 :=
    betaHomog_eq_one_sub_gamma_mul_sq hp hγ_pos hδ hI
  rw [hMp_pow, hβ_sub, hMp_split]
  calc
    (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) *
        (((γ * B0 * Ival) ^ (1 / u) * β ^ (-v / u)) / Mp) *
        (β ^ (-v) / β * (1 - γ) * B0 * Ival)
        = ((2 * Real.pi) ^ (-(d : ℝ)) * (γ * B0 * Ival) ^ (1 / u) * β ^ (-v / u) *
            δ ^ (2 : ℝ)) * ((1 - γ) / (β * γ)) * ((β ^ (-v) * γ * B0 * Ival) / Mp) := by
          field_simp [hMp.ne', hβ_pos.ne', hγ_pos.ne']
    _ = (γ * (optimalErrorHomog d p ν η δ Ival) ^ 2) *
          ((1 - γ) / (((1 - γ) * (optimalErrorHomog d p ν η δ Ival) ^ 2) * γ)) * 1 := by
          rw [h2, hMp_div, hβ_sq]
    _ = 1 := by field_simp [h1γ.ne', hE_pos.ne', hγ_pos.ne']

private lemma integrable_and_integral_of_radial_formula {d : ℕ} {p : ℝ≥0∞} {ν η β r s : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β) (hr : 0 ≤ r) (hs : -1 < s)
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hrad : ∀ ω : Fin (d - 1) → ℝ,
      ψ (MeasureTheory.sphericalDir d ω) ≠ 0 → φ (MeasureTheory.sphericalDir d ω) ≠ 0 →
      let wψ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
      let wφ := ‖φ (MeasureTheory.sphericalDir d ω)‖
      let c := β * wφ ^ 2 / wψ ^ 2
      let αrad := (d : ℝ) + qStarHomog d p ν η * gammaHomog d p ν η * η + 2 * (ν - η) * r
      (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
        ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
      ENNReal.ofReal ((wψ ^ (qStarHomog d p ν η * gammaHomog d p ν η) * c ^ r) *
        (c ^ (-αrad / (2 * (ν - η))) / (2 * |ν - η|) *
          ProbabilityTheory.beta (αrad / (2 * (ν - η))) (s + 1)))) :
    Integrable f volume ∧
    ∫ t, f t ∂volume =
      β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
        (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2 + r) (s + 1) /
          (2 * |ν - η|)) *
        sphericalWeightIntegral d p ν η φ ψ := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set v := qs * (1 - γ) / 2
  set C := β ^ (-v) * (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|))
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hv : 0 < v := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos
  have hνε_ne : ν - η ≠ 0 := nu_sub_eta_ne_zero hγ_pos
  have hC_nn : 0 ≤ C := by
    have hb := ProbabilityTheory.beta_pos (add_pos_of_pos_of_nonneg hv hr)
      (by linarith : 0 < s + 1)
    exact mul_nonneg (Real.rpow_nonneg hβ.le _)
      (div_nonneg hb.le (mul_nonneg zero_le_two (abs_nonneg _)))
  have hI_nn := ae_sphericalWeightIntegrand_nonneg (p := p) (ν := ν) (η := η) (φ := φ) (ψ := ψ) hd
  have hlint_eq : ∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f t) =
      ENNReal.ofReal (C * sphericalWeightIntegral d p ν η φ ψ) := by
    rw [MeasureTheory.lintegral_eq_spherical hd (fun t ↦ ENNReal.ofReal (f t))
      (ENNReal.measurable_ofReal.comp hf_meas)]
    have hae_ω : ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
        ENNReal.ofReal (MeasureTheory.sphericalJacobian d ω) *
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
          ENNReal.ofReal (C * sphericalWeightIntegrand d p ν η φ ψ ω) := by
      filter_upwards [ae_sphericalDir_ne_zero hd hψ_hom hψ_meas hψ_ne,
        ae_sphericalDir_ne_zero hd hφ_hom hφ_meas hφ_ne,
        ae_sphericalJacobian_pos hd] with ω hψω hφω hjac
      set wψ : ℝ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
      set wφ : ℝ := ‖φ (MeasureTheory.sphericalDir d ω)‖
      have hwψ : 0 < wψ := norm_pos_iff.mpr hψω
      have hwφ : 0 < wφ := norm_pos_iff.mpr hφω
      set c : ℝ := β * wφ ^ 2 / wψ ^ 2
      have hc : 0 < c := by positivity
      set αrad : ℝ := (d : ℝ) + qs * γ * η + 2 * (ν - η) * r
      have hαrad_div : αrad / (2 * (ν - η)) = v + r := by
        have hdim := dim_add_qStar_gamma_eta (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
        dsimp only [αrad, v, γ, qs]
        rw [hdim]; field_simp [hνε_ne]
      rw [hrad ω hψω hφω, ← ENNReal.ofReal_mul hjac.le]
      congr 1
      dsimp only [wψ, wφ, c, αrad, qs, γ]
      rw [hαrad_div, neg_div, hαrad_div]
      have hc_pow : c ^ r * c ^ (-(v + r)) = β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v) := by
        rw [← Real.rpow_add hc, show r + -(v + r) = -v by ring]
        dsimp only [c]
        rw [Real.div_rpow (mul_nonneg hβ.le (sq_nonneg _)) (sq_nonneg _),
          Real.mul_rpow hβ.le (sq_nonneg _), ← Real.rpow_natCast wφ 2, ← Real.rpow_natCast wψ 2,
          ← Real.rpow_mul hwφ.le, ← Real.rpow_mul hwψ.le, Nat.cast_ofNat,
          show 2 * -v = -(2 * v) by ring, Real.rpow_neg hwφ.le, Real.rpow_neg hwψ.le,
          div_inv_eq_mul]
        ring
      have hwψ_comb : wψ ^ (qs * γ) * wψ ^ (2 * v) = wψ ^ qs := by
        rw [← Real.rpow_add hwψ]; congr 1; dsimp [v]; ring
      have h2v : 2 * v = qs * (1 - γ) := by dsimp [v]; ring
      rw [sphericalWeightIntegrand_def]
      dsimp only [C, wψ, wφ, γ, qs]
      calc
        MeasureTheory.sphericalJacobian d ω *
            ((wψ ^ (qs * γ) * c ^ r) *
              (c ^ (-(v + r)) / (2 * |ν - η|) * ProbabilityTheory.beta (v + r) (s + 1)))
            = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) * (c ^ r * c ^ (-(v + r))) *
                (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) := by ring
        _ = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) *
              (β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v)) *
              (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) := by rw [hc_pow]
        _ = β ^ (-v) * (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) *
              (wψ ^ qs / wφ ^ (qs * (1 - γ)) * MeasureTheory.sphericalJacobian d ω) := by
              rw [← hwψ_comb, ← h2v]; ring
    rw [lintegral_congr_ae hae_ω,
      ← ofReal_integral_eq_lintegral_ofReal (hI_int.const_mul C)
        (hI_nn.mono fun ω hω ↦ mul_nonneg hC_nn hω),
      integral_const_mul, ← sphericalWeightIntegral_def]
  have hint_f : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
    hf_meas.aestronglyMeasurable, hlint_eq]
  exact ENNReal.toReal_ofReal (mul_nonneg hC_nn (integral_nonneg_of_ae hI_nn))

private lemma integral_rpow_mul_posPart_rpow_eq {d : ℕ} {p : ℝ≥0∞} {ν η β r s : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β) (hr : 0 ≤ r) (hs : 0 < s) :
    Integrable (fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r *
      (max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)) ^ s) volume ∧
    ∫ t, ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r *
      (max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)) ^ s ∂volume =
      β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
        (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2 + r) (s + 1) /
          (2 * |ν - η|)) *
        sphericalWeightIntegral d p ν η φ ψ := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hv : 0 < qs * (1 - γ) / 2 := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos
  have hνε_ne : ν - η ≠ 0 := nu_sub_eta_ne_zero hγ_pos
  have h2νε_ne : 2 * (ν - η) ≠ 0 := mul_ne_zero two_ne_zero hνε_ne
  refine integrable_and_integral_of_radial_formula hd hp hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne
    hγ_pos hγ_lt_one hI_int hβ hr (by linarith) ?_ (fun t ↦ mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (le_max_left _ _) _)) fun ω hψω hφω ↦ ?_
  · have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
    have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
    have hratio : Measurable (fun t ↦ β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) :=
      (measurable_const.mul (h2.pow_const 2)).div (h1.pow_const 2)
    exact ((h1.pow_const _).mul (hratio.pow_const _)).mul
      ((measurable_const.max (measurable_const.sub hratio)).pow_const _)
  · dsimp only
    set wψ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
    set wφ := ‖φ (MeasureTheory.sphericalDir d ω)‖
    have hwψ : 0 < wψ := norm_pos_iff.mpr hψω
    have hwφ : 0 < wφ := norm_pos_iff.mpr hφω
    set c := β * wφ ^ 2 / wψ ^ 2
    have hc : 0 < c := by positivity
    set αrad := (d : ℝ) + qs * γ * η + 2 * (ν - η) * r
    have hαrad_div : αrad / (2 * (ν - η)) = qs * (1 - γ) / 2 + r := by
      have hdim := dim_add_qStar_gamma_eta (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
      dsimp only [αrad, γ, qs]; rw [hdim]; field_simp [hνε_ne]
    have hmeas_rad : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal
        (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ ((s + 1) - 1))) := by
      refine ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul ?_)
      exact (measurable_const.max (measurable_const.sub
        (measurable_const.mul (measurable_id.pow_const _)))).pow_const _
    have hrad_congr :
        (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ (qs * γ) *
            (β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
              ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2) ^ r *
            (max 0 (1 - β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
              ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2)) ^ s)) =
        ENNReal.ofReal (wψ ^ (qs * γ) * c ^ r) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal
            (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ ((s + 1) - 1)) := by
      rw [← lintegral_const_mul _ hmeas_rad]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
      have hρ0 : 0 < ρ := hρ
      have hψ_sc : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ η * wψ := by
        rw [MeasureTheory.sphericalCoord_def, hψ_hom ρ hρ0]
      have hφ_sc : ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ ν * wφ := by
        rw [MeasureTheory.sphericalCoord_def, hφ_hom ρ hρ0]
      have hratio_sc : β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
          ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 = c * ρ ^ (2 * (ν - η)) := by
        rw [hφ_sc, hψ_sc, mul_pow, mul_pow]
        have hρ_div : (ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2 = ρ ^ (2 * (ν - η)) := by
          rw [← Real.rpow_natCast (ρ ^ ν) 2, ← Real.rpow_natCast (ρ ^ η) 2,
            ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
          congr 1; norm_cast; ring
        calc
          β * ((ρ ^ ν) ^ 2 * wφ ^ 2) / ((ρ ^ η) ^ 2 * wψ ^ 2)
              = (β * wφ ^ 2 / wψ ^ 2) * ((ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2) := by ring
          _ = c * ρ ^ (2 * (ν - η)) := by rw [hρ_div]
      rw [← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
      congr 1
      rw [hratio_sc, hψ_sc, Real.mul_rpow (Real.rpow_nonneg hρ0.le _) hwψ.le,
        ← Real.rpow_mul hρ0.le, Real.mul_rpow hc.le (Real.rpow_nonneg hρ0.le _),
        ← Real.rpow_mul hρ0.le, ← Real.rpow_natCast ρ (d - 1), Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one, add_sub_cancel_right]
      have hρ_comb : ρ ^ ((d : ℝ) - 1) * (ρ ^ (η * (qs * γ)) * ρ ^ (2 * (ν - η) * r)) =
          ρ ^ (αrad - 1) := by
        rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; dsimp [αrad]; ring
      calc
        ρ ^ ((d : ℝ) - 1) *
            ((ρ ^ (η * (qs * γ)) * wψ ^ (qs * γ)) * (c ^ r * ρ ^ (2 * (ν - η) * r)) *
              (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s)
            = (wψ ^ (qs * γ) * c ^ r) *
                ((ρ ^ ((d : ℝ) - 1) * (ρ ^ (η * (qs * γ)) * ρ ^ (2 * (ν - η) * r))) *
                  (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s) := by ring
        _ = (wψ ^ (qs * γ) * c ^ r) *
              (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s) := by rw [hρ_comb]
    rw [hrad_congr, lintegral_rpow_mul_one_sub_rpow_posPart_ne_zero
      (hαrad_div ▸ add_pos_of_pos_of_nonneg hv hr) (add_pos hs zero_lt_one)
      (by linarith) h2νε_ne hc,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
    congr 2; rw [abs_mul, abs_of_pos two_pos]

private lemma integral_indicator_lt_one_eq {d : ℕ} {p : ℝ≥0∞} {ν η β r : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β) (hr : 0 ≤ r) :
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {t | ψ t ≠ 0 ∧ φ t ≠ 0 ∧ β * ‖φ t‖ ^ 2 < ‖ψ t‖ ^ 2}
    Integrable (S.indicator fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r) volume ∧
    ∫ t, S.indicator (fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r) t ∂volume =
      β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
        (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2 + r) 1 /
          (2 * |ν - η|)) *
        sphericalWeightIntegral d p ν η φ ψ := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ψ t ≠ 0 ∧ φ t ≠ 0 ∧ β * ‖φ t‖ ^ 2 < ‖ψ t‖ ^ 2}
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hv : 0 < qs * (1 - γ) / 2 := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos
  have hνε_ne : ν - η ≠ 0 := nu_sub_eta_ne_zero hγ_pos
  have h2νε_ne : 2 * (ν - η) ≠ 0 := mul_ne_zero two_ne_zero hνε_ne
  have hS_meas : MeasurableSet S :=
    ((hψ_meas (measurableSet_singleton 0)).compl).inter
      (((hφ_meas (measurableSet_singleton 0)).compl).inter
        (measurableSet_lt
          (measurable_const.mul ((continuous_norm.measurable.comp hφ_meas).pow_const 2))
          ((continuous_norm.measurable.comp hψ_meas).pow_const 2)))
  have hres := integrable_and_integral_of_radial_formula (s := 0)
    (f := S.indicator fun t ↦ ‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r)
    hd hp hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ hr (by norm_num)
    (by
      have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
      have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
      exact ((h1.pow_const _).mul (((measurable_const.mul (h2.pow_const 2)).div
        (h1.pow_const 2)).pow_const _)).indicator hS_meas)
    (fun t ↦ Set.indicator_nonneg (fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)) t)
    fun ω hψω hφω ↦ ?_
  · simpa [zero_add] using hres
  · dsimp only
    set wψ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
    set wφ := ‖φ (MeasureTheory.sphericalDir d ω)‖
    have hwψ : 0 < wψ := norm_pos_iff.mpr hψω
    have hwφ : 0 < wφ := norm_pos_iff.mpr hφω
    set c := β * wφ ^ 2 / wψ ^ 2
    have hc : 0 < c := by positivity
    set αrad := (d : ℝ) + qs * γ * η + 2 * (ν - η) * r
    have hαrad_div : αrad / (2 * (ν - η)) = qs * (1 - γ) / 2 + r := by
      have hdim := dim_add_qStar_gamma_eta (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
      dsimp only [αrad, γ, qs]; rw [hdim]; field_simp [hνε_ne]
    have hmeas_rad : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal
        ({ρ : ℝ | c * ρ ^ (2 * (ν - η)) < 1}.indicator (fun ρ ↦ ρ ^ (αrad - 1)) ρ)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).indicator
        (measurableSet_lt (measurable_const.mul (measurable_id.pow_const _)) measurable_const))
    have hrad_congr :
        (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          ENNReal.ofReal (S.indicator (fun t ↦ ‖ψ t‖ ^ (qs * γ) *
            (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r) (MeasureTheory.sphericalCoord d ρ ω))) =
        ENNReal.ofReal (wψ ^ (qs * γ) * c ^ r) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal
            ({ρ : ℝ | c * ρ ^ (2 * (ν - η)) < 1}.indicator (fun ρ ↦ ρ ^ (αrad - 1)) ρ) := by
      rw [← lintegral_const_mul _ hmeas_rad]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
      have hρ0 : 0 < ρ := hρ
      have hψ_sc : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ η * wψ := by
        rw [MeasureTheory.sphericalCoord_def, hψ_hom ρ hρ0]
      have hφ_sc : ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ ν * wφ := by
        rw [MeasureTheory.sphericalCoord_def, hφ_hom ρ hρ0]
      have hψ_sc_ne : ψ (MeasureTheory.sphericalCoord d ρ ω) ≠ 0 :=
        norm_pos_iff.mp (by rw [hψ_sc]; positivity)
      have hφ_sc_ne : φ (MeasureTheory.sphericalCoord d ρ ω) ≠ 0 :=
        norm_pos_iff.mp (by rw [hφ_sc]; positivity)
      have hratio_sc : β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
          ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 = c * ρ ^ (2 * (ν - η)) := by
        rw [hφ_sc, hψ_sc, mul_pow, mul_pow]
        have hρ_div : (ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2 = ρ ^ (2 * (ν - η)) := by
          rw [← Real.rpow_natCast (ρ ^ ν) 2, ← Real.rpow_natCast (ρ ^ η) 2,
            ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
          congr 1; norm_cast; ring
        calc
          β * ((ρ ^ ν) ^ 2 * wφ ^ 2) / ((ρ ^ η) ^ 2 * wψ ^ 2)
              = (β * wφ ^ 2 / wψ ^ 2) * ((ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2) := by ring
          _ = c * ρ ^ (2 * (ν - η)) := by rw [hρ_div]
      have hmem_iff : MeasureTheory.sphericalCoord d ρ ω ∈ S ↔ c * ρ ^ (2 * (ν - η)) < 1 := by
        simp only [S, Set.mem_ofPred_eq]
        rw [← div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hψ_sc_ne)), hratio_sc]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hψ_sc_ne, hφ_sc_ne, h⟩⟩
      rw [← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
      congr 1
      by_cases hcond : c * ρ ^ (2 * (ν - η)) < 1
      · rw [Set.indicator_of_mem (hmem_iff.mpr hcond), Set.indicator_of_mem hcond, hratio_sc,
          hψ_sc, Real.mul_rpow (Real.rpow_nonneg hρ0.le _) hwψ.le, ← Real.rpow_mul hρ0.le,
          Real.mul_rpow hc.le (Real.rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le,
          ← Real.rpow_natCast ρ (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hρ_comb : ρ ^ ((d : ℝ) - 1) * (ρ ^ (η * (qs * γ)) * ρ ^ (2 * (ν - η) * r)) =
            ρ ^ (αrad - 1) := by
          rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; dsimp [αrad]; ring
        calc
          ρ ^ ((d : ℝ) - 1) *
              ((ρ ^ (η * (qs * γ)) * wψ ^ (qs * γ)) * (c ^ r * ρ ^ (2 * (ν - η) * r)))
              = (wψ ^ (qs * γ) * c ^ r) *
                  (ρ ^ ((d : ℝ) - 1) * (ρ ^ (η * (qs * γ)) * ρ ^ (2 * (ν - η) * r))) := by ring
          _ = (wψ ^ (qs * γ) * c ^ r) * ρ ^ (αrad - 1) := by rw [hρ_comb]
      · rw [Set.indicator_of_notMem (fun h ↦ hcond (hmem_iff.mp h)),
          Set.indicator_of_notMem hcond, mul_zero, mul_zero]
    rw [hrad_congr, zero_add, lintegral_rpow_mul_indicator_lt_one_ne_zero
      (hαrad_div ▸ add_pos_of_pos_of_nonneg hv hr) h2νε_ne hc,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
    congr 2; rw [abs_mul, abs_of_pos two_pos]

private lemma norm_rpow_eq_integral_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal r) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖f‖ ^ r = ∫ t, ‖f t‖ ^ r ∂volume := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem := Lp.memLp f
  have hint : Integrable (fun t ↦ ‖f t‖ ^ r) volume := by
    simpa [ENNReal.toReal_ofReal hr.le] using hmem.integrable_norm_rpow hp0 hptop
  have he : eLpNorm (fun t ↦ ‖f t‖ ^ r) 1 volume =
      eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal r) volume ^ r := by
    simpa using
      eLpNorm_norm_rpow (p := 1) (f : EuclideanSpace ℝ (Fin d) → ℂ) (Lp.aestronglyMeasurable f) hr
  have h1 : (eLpNorm (fun t ↦ ‖f t‖ ^ r) 1 volume).toReal = ∫ t, ‖f t‖ ^ r ∂volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg _) r)
        hint.aestronglyMeasurable]
    refine congrArg ENNReal.toReal (lintegral_congr fun t ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  rw [Lp.norm_def, ENNReal.toReal_rpow, ← he, h1]

private lemma norm_sq_Lp_two_eq_integral {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂volume := by
  have hof : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hmem : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal 2) volume :=
    hof ▸ Lp.memLp f
  have hnorm : ‖f‖ = ‖hmem.toLp (f : EuclideanSpace ℝ (Fin d) → ℂ)‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 2
  have hint : ∫ t, ‖f t‖ ^ 2 ∂volume =
      ∫ t, ‖(hmem.toLp (f : EuclideanSpace ℝ (Fin d) → ℂ)) t‖ ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with t ht
    rw [ht]
  rw [hnorm, hint]
  simpa using norm_rpow_eq_integral_of_pos zero_lt_two (hmem.toLp _)

private lemma rpow_two_mul_rpow_eq {x b c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hsum : 2 + b = c) :
    x ^ 2 * x ^ b = x ^ c := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [hc.ne']
  · rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx0, Nat.cast_ofNat, hsum]

private lemma hasFourierRepLp_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) (c : ℂ) : HasFourierRepLp p (c • x) (c • fx) := by
  change nonUnitaryFourierTD d (c • x) = Lp.toTemperedDistribution (c • fx)
  rw [map_smul, hfx]; ext ψ
  rw [smul_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c fx] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

private lemma ae_smul_mul {d : ℕ} {p : ℝ≥0∞} {w : EuclideanSpace ℝ (Fin d) → ℂ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ᵐ ξ, g ξ = w ξ * fx ξ) (c : ℂ) : ∀ᵐ ξ, (c • g) ξ = w ξ * (c • fx) ξ := by
  filter_upwards [Lp.coeFn_smul c g, Lp.coeFn_smul c fx, h] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring

private lemma admissiblePoint_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ p x) (c : ℂ) :
    AdmissiblePoint φ ψ p (c • x) := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  exact ⟨c • fx, c • φfx, c • ψfx, hasFourierRepLp_smul hfx c, ae_smul_mul hφ c, ae_smul_mul hψ c⟩

private lemma opD_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ p x) (c : ℂ) :
    opD φ ψ p (c • x) = c • opD φ ψ p x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opD_eq_of_hasFourierRepLp (hasFourierRepLp_smul hfx c) (ae_smul_mul hφ c) (ae_smul_mul hψ c),
    opD_eq_of_hasFourierRepLp hfx hφ hψ, map_smul]

private lemma opLambda_smul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ p x) (c : ℂ) :
    opLambda φ ψ p (c • x) = c • opLambda φ ψ p x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opLambda_eq_of_hasFourierRepLp (hasFourierRepLp_smul hfx c) (ae_smul_mul hφ c)
    (ae_smul_mul hψ c), opLambda_eq_of_hasFourierRepLp hfx hφ hψ, map_smul]

private lemma exists_extremal_homogeneous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η δ : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    ∃ (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      x ∈ recoveryClass φ ψ p ∧ HasFourierRepLp p x fx ∧ ‖fx‖ ≤ δ ∧
      ‖opLambda φ ψ p x‖ =
        optimalErrorHomog d p ν η δ (sphericalWeightIntegral d p ν η φ ψ) := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set I := sphericalWeightIntegral d p ν η φ ψ
  set β := betaHomog d p ν η δ I
  set u := qs * γ * invP p + 1
  set v := qs * (1 - γ) / 2
  set B0 := ProbabilityTheory.beta u v / (2 * |ν - η|)
  set E := optimalErrorHomog d p ν η δ I
  have hI_pos : 0 < I :=
    sphericalWeightIntegral_pos hd hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hI_int
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hβ_pos : 0 < β := betaHomog_pos hp hγ_pos hγ_lt_one hδ hI_pos
  have hE_pos : 0 < E := optimalErrorHomog_pos hp hγ_pos hγ_lt_one hδ hI_pos
  obtain ⟨hu, hv, _, hbeta1, hbeta2, hbeta3⟩ :=
    beta_shift_identity (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos hγ_lt_one
  have h1 : qs * γ * (1 / 2 - invP p) = 1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
  have hqsg : qs * γ / 2 = u := qStar_mul_gamma_div_two_eq hp hγ_pos
  have hν_η : 0 < 2 * |ν - η| := mul_pos two_pos (abs_pos.mpr (nu_sub_eta_ne_zero hγ_pos))
  have hB0 : 0 < B0 := div_pos (ProbabilityTheory.beta_pos hu hv) hν_η
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  have hholder := holder_second_term_eq (d := d) (p := p) (ν := ν) (η := η) (δ := δ) (Ival := I)
    hp hγ_pos hγ_lt_one hδ hI_pos
  have hopD_id := extremal_opD_norm_sq_eq (d := d) (p := p) (ν := ν) (η := η) (δ := δ) (Ival := I)
    hp hγ_pos hγ_lt_one hδ hI_pos
  dsimp only at hholder hopD_id
  suffices hdata : ∃ (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg_mem : MemLp g p volume),
      ‖hg_mem.toLp g‖ ≤ δ ∧
      Integrable (fun t ↦ ‖φ t * g t‖ ^ 2) volume ∧
      ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖φ t * g t‖ ^ 2 ∂volume = 1 ∧
      Integrable (fun t ↦ ‖ψ t * g t‖ ^ 2) volume ∧
      ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖ψ t * g t‖ ^ 2 ∂volume = E ^ 2 by
    obtain ⟨g, hg_mem, hfx_norm, hφ_int, hφ_val, hψ_int, hψ_val⟩ := hdata
    set fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_mem.toLp g
    set x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := mkOfFourierRep fx
    have hφ_meas_fn : AEStronglyMeasurable (fun t ↦ φ t * fx t) volume :=
      hφ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx)
    have hψ_meas_fn : AEStronglyMeasurable (fun t ↦ ψ t * fx t) volume :=
      hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx)
    have hφ_ae_sq : (fun t ↦ ‖φ t * fx t‖ ^ 2) =ᵐ[volume] fun t ↦ ‖φ t * g t‖ ^ 2 := by
      filter_upwards [hg_mem.coeFn_toLp] with t ht; rw [ht]
    have hψ_ae_sq : (fun t ↦ ‖ψ t * fx t‖ ^ 2) =ᵐ[volume] fun t ↦ ‖ψ t * g t‖ ^ 2 := by
      filter_upwards [hg_mem.coeFn_toLp] with t ht; rw [ht]
    have hφ_mem : MemLp (fun t ↦ φ t * fx t) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hφ_meas_fn).mpr (hφ_int.congr hφ_ae_sq.symm)
    have hψ_mem : MemLp (fun t ↦ ψ t * fx t) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hψ_meas_fn).mpr (hψ_int.congr hψ_ae_sq.symm)
    have hadm : AdmissiblePoint φ ψ p x :=
      admissiblePoint_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp
    have hD_norm : ‖opD φ ψ p x‖ ≤ 1 := by
      have hD_sq : ‖opD φ ψ p x‖ ^ 2 = 1 := by
        rw [opD_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp,
          norm_nonUnitaryFourierInvL2_sq, norm_sq_Lp_two_eq_integral]
        have hint_eq : ∫ t, ‖(hφ_mem.toLp _) t‖ ^ 2 ∂volume = ∫ t, ‖φ t * g t‖ ^ 2 ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp, hφ_ae_sq] with t ht1 ht2; rw [ht1, ht2]
        rw [hint_eq, hφ_val]
      have hsq := Real.sqrt_le_sqrt hD_sq.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq
    have hΛ_norm : ‖opLambda φ ψ p x‖ = E := by
      have hΛ_sq : ‖opLambda φ ψ p x‖ ^ 2 = E ^ 2 := by
        rw [opLambda_mkOfFourierRep hφ_mem.coeFn_toLp hψ_mem.coeFn_toLp,
          norm_nonUnitaryFourierInvL2_sq, norm_sq_Lp_two_eq_integral]
        have hint_eq : ∫ t, ‖(hψ_mem.toLp _) t‖ ^ 2 ∂volume = ∫ t, ‖ψ t * g t‖ ^ 2 ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_mem.coeFn_toLp, hψ_ae_sq] with t ht1 ht2; rw [ht1, ht2]
        rw [hint_eq, hψ_val]
      have hsq := congrArg Real.sqrt hΛ_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hE_pos.le] at hsq
    exact ⟨x, fx, ⟨hadm, hD_norm⟩, hasFourierRepLp_mkOfFourierRep fx, hfx_norm, hΛ_norm⟩
  by_cases hptop : p = ⊤
  · subst hptop
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {t | ψ t ≠ 0 ∧ φ t ≠ 0 ∧ β * ‖φ t‖ ^ 2 < ‖ψ t‖ ^ 2}
    have hS_meas : MeasurableSet S :=
      ((hψ_meas (measurableSet_singleton 0)).compl).inter
        (((hφ_meas (measurableSet_singleton 0)).compl).inter
          (measurableSet_lt
            (measurable_const.mul ((continuous_norm.measurable.comp hφ_meas).pow_const 2))
            ((continuous_norm.measurable.comp hψ_meas).pow_const 2)))
    let g : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator fun _ ↦ ((δ : ℝ) : ℂ)
    have hg_meas : Measurable g := measurable_const.indicator hS_meas
    have hg_bound : ∀ t, ‖g t‖ ≤ δ := by
      intro t; by_cases ht : t ∈ S <;> simp [g, ht, abs_of_pos hδ, hδ.le]
    have hg_mem : MemLp g ⊤ volume :=
      memLp_top_of_bound hg_meas.aestronglyMeasurable δ (Filter.Eventually.of_forall hg_bound)
    have hfx_norm : ‖hg_mem.toLp g‖ ≤ δ := by
      rw [Lp.norm_toLp g hg_mem]
      have hel : eLpNorm g ⊤ volume ≤ ENNReal.ofReal δ := by
        simpa using eLpNorm_le_of_ae_bound (p := ⊤) hg_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall hg_bound)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq (ENNReal.toReal_ofReal hδ.le)
    have hqsg2 : qs * γ = 2 := by
      rw [invP_top, sub_zero] at h1; linarith
    have hu1 : u = 1 := by
      dsimp only [u]; rw [invP_top]; ring
    have h1u : (1 : ℝ) = u := hu1.symm
    have hψ_eq : (fun t ↦ ‖ψ t * g t‖ ^ 2) =
        fun t ↦ δ ^ 2 * S.indicator (fun t ↦ ‖ψ t‖ ^ (qs * γ) *
          (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (0 : ℝ)) t := by
      ext t; by_cases ht : t ∈ S
      · simp only [g, ht, Set.indicator_of_mem, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ.le, mul_pow, hqsg2, Real.rpow_ofNat, Real.rpow_zero, mul_one]
        ring
      · simp [g, ht]
    have hφ_eq : (fun t ↦ ‖φ t * g t‖ ^ 2) =
        fun t ↦ (δ ^ 2 * β⁻¹) * S.indicator (fun t ↦ ‖ψ t‖ ^ (qs * γ) *
          (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (1 : ℝ)) t := by
      ext t; by_cases ht : t ∈ S
      · have hψ_ne_t : ‖ψ t‖ ≠ 0 := (norm_pos_iff.mpr ht.1).ne'
        simp only [g, ht, Set.indicator_of_mem, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ.le, mul_pow, hqsg2, Real.rpow_ofNat, Real.rpow_one]
        field_simp [hβ_pos.ne', hψ_ne_t]
      · simp [g, ht]
    have hint0 := integral_indicator_lt_one_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos le_rfl
    have hint1 := integral_indicator_lt_one_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos zero_le_one
    dsimp only at hint0 hint1
    refine ⟨g, hg_mem, hfx_norm, hφ_eq ▸ hint1.1.const_mul _, ?_, hψ_eq ▸ hint0.1.const_mul _, ?_⟩
    · rw [hφ_eq, integral_const_mul, hint1.2]
      have hb2 : ProbabilityTheory.beta (v + 1) 1 / (2 * |ν - η|) = (1 - γ) * B0 := by
        calc
          ProbabilityTheory.beta (v + 1) 1 / (2 * |ν - η|)
              = ProbabilityTheory.beta (v + 1) (qs * γ / 2) / (2 * |ν - η|) := by
                  rw [h1u, ← hqsg]
          _ = (1 - γ) * B0 := by rw [hbeta2]; dsimp only [B0]; ring
      have hβ_comb : β⁻¹ * β ^ (-v) = β ^ (-v - 1) := by
        rw [Real.rpow_sub hβ_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
      have hpi_pow : ((2 * Real.pi) ^ d)⁻¹ = (2 * Real.pi) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_neg Real.two_pi_pos.le]
      rw [hb2, hpi_pow]
      have hexp0 : -(2 * invP ⊤) = (0 : ℝ) := by simp
      rw [hexp0, Real.rpow_zero, mul_one] at hopD_id
      calc
        (2 * Real.pi) ^ (-(d : ℝ)) * (δ ^ 2 * β⁻¹ * (β ^ (-v) * ((1 - γ) * B0) * I))
            = (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) *
                ((β⁻¹ * β ^ (-v)) * (1 - γ) * B0 * I) := by norm_cast; ring
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) *
              (β ^ (-v - 1) * (1 - γ) * B0 * I) := by rw [hβ_comb]
        _ = 1 := hopD_id
    · rw [hψ_eq, integral_const_mul, hint0.2, add_zero]
      have hb3 : ProbabilityTheory.beta v 1 / (2 * |ν - η|) = B0 := by
        calc
          ProbabilityTheory.beta v 1 / (2 * |ν - η|)
              = ProbabilityTheory.beta v (qs * γ / 2) / (2 * |ν - η|) := by rw [h1u, ← hqsg]
          _ = B0 := by rw [hbeta3]
      have hpi_pow : ((2 * Real.pi) ^ d)⁻¹ = (2 * Real.pi) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_neg Real.two_pi_pos.le]
      have hB0_eq : B0 = ProbabilityTheory.beta 1 v / (2 * |ν - η|) := by
        dsimp [B0]; rw [hu1]
      rw [hb3, hpi_pow, hB0_eq]
      have hholder' : (2 * Real.pi) ^ (-(d : ℝ)) *
            (γ * (ProbabilityTheory.beta 1 v / (2 * |ν - η|)) * I) * β ^ (-v) * δ ^ 2 =
          γ * E ^ 2 := by
        simpa only [invP_top, mul_zero, zero_add, div_one, Real.rpow_one, Real.rpow_two]
          using hholder
      have hcalc : (2 * Real.pi) ^ (-(d : ℝ)) *
            (δ ^ 2 * (β ^ (-v) * (ProbabilityTheory.beta 1 v / (2 * |ν - η|)) * I)) =
          γ⁻¹ * ((2 * Real.pi) ^ (-(d : ℝ)) *
            (γ * (ProbabilityTheory.beta 1 v / (2 * |ν - η|)) * I) * β ^ (-v) * δ ^ 2) := by
        field_simp [hγ_pos.ne']
      rw [hcalc, hholder', inv_mul_cancel_left₀ hγ_pos.ne']
  · set p0 : ℝ := p.toReal
    have hp2 : (2 : ℝ) < p0 := by simpa [p0] using ENNReal.toReal_strict_mono hptop hp
    have hp0_pos : 0 < p0 := by linarith
    have hp_ofReal : ENNReal.ofReal p0 = p := ENNReal.ofReal_toReal hptop
    have hfact_p0 : Fact (1 ≤ ENNReal.ofReal p0) := ⟨hp_ofReal ▸ ‹Fact (1 ≤ p)›.out⟩
    have hinvP : invP p = 1 / p0 := by simp [invP_def, hptop, p0]
    set a : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)
    have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ le_max_left _ _
    set Mp : ℝ := β ^ (-v) * γ * B0 * I
    have hMp : 0 < Mp := by positivity
    set c0 : ℝ := δ * Mp ^ (-1 / p0)
    have hc0 : 0 < c0 := by positivity
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦
      ((c0 * ‖ψ t‖ ^ (qs * γ / p0) * (a t) ^ (qs * γ / (2 * p0)) : ℝ) : ℂ)
    have ha_meas : Measurable a := by
      have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
      have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
      exact measurable_const.max (measurable_const.sub
        ((measurable_const.mul (h2.pow_const 2)).div (h1.pow_const 2)))
    have hg_meas : Measurable g :=
      Complex.measurable_ofReal.comp
        ((measurable_const.mul ((continuous_norm.measurable.comp hψ_meas).pow_const _)).mul
          (ha_meas.pow_const _))
    have hg_norm : ∀ t, ‖g t‖ = c0 * ‖ψ t‖ ^ (qs * γ / p0) * (a t) ^ (qs * γ / (2 * p0)) := by
      intro t
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hqsg_p0 : 2 + 2 * (qs * γ / p0) = qs * γ := by
      rw [hinvP] at h1
      calc
        2 + 2 * (qs * γ / p0) = 2 * (qs * γ * (1 / 2 - 1 / p0)) + 2 * (qs * γ / p0) := by
          rw [h1]; ring
        _ = qs * γ := by field_simp [hp0_pos.ne']; ring
    have hg_p0_eq : (fun t ↦ ‖g t‖ ^ p0) =
        fun t ↦ c0 ^ p0 * (‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (0 : ℝ) *
          (a t) ^ (qs * γ / 2)) := by
      ext t
      rw [hg_norm, Real.mul_rpow (by positivity) (Real.rpow_nonneg (ha_nn t) _),
        Real.mul_rpow hc0.le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (ha_nn t), Real.rpow_zero, mul_one,
        div_mul_cancel₀ _ hp0_pos.ne',
        show qs * γ / (2 * p0) * p0 = qs * γ / 2 by field_simp [hp0_pos.ne']]
      ring
    have hψg_eq : (fun t ↦ ‖ψ t * g t‖ ^ 2) =
        fun t ↦ c0 ^ 2 * (‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (0 : ℝ) *
          (a t) ^ (qs * γ / p0)) := by
      ext t
      rw [norm_mul, mul_pow, hg_norm, mul_pow, mul_pow,
        ← Real.rpow_natCast (‖ψ t‖ ^ _) 2, ← Real.rpow_natCast ((a t) ^ _) 2,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (ha_nn t), Nat.cast_ofNat,
        Real.rpow_zero, mul_one,
        show qs * γ / (2 * p0) * 2 = qs * γ / p0 by field_simp [hp0_pos.ne'],
        mul_comm (qs * γ / p0) 2]
      calc
        ‖ψ t‖ ^ 2 * (c0 ^ 2 * ‖ψ t‖ ^ (2 * (qs * γ / p0)) * (a t) ^ (qs * γ / p0))
            = c0 ^ 2 * ((‖ψ t‖ ^ 2 * ‖ψ t‖ ^ (2 * (qs * γ / p0))) * (a t) ^ (qs * γ / p0)) := by
              ring
        _ = c0 ^ 2 * (‖ψ t‖ ^ (qs * γ) * (a t) ^ (qs * γ / p0)) := by
              rw [rpow_two_mul_rpow_eq (norm_nonneg _) (mul_pos hqs hγ_pos) hqsg_p0]
    have hφg_eq : (fun t ↦ ‖φ t * g t‖ ^ 2) =
        fun t ↦ (c0 ^ 2 * β⁻¹) * (‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (1 : ℝ) *
          (a t) ^ (qs * γ / p0)) := by
      ext t
      rw [norm_mul, mul_pow, hg_norm, mul_pow, mul_pow,
        ← Real.rpow_natCast (‖ψ t‖ ^ _) 2, ← Real.rpow_natCast ((a t) ^ _) 2,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (ha_nn t), Nat.cast_ofNat,
        Real.rpow_one, show qs * γ / (2 * p0) * 2 = qs * γ / p0 by field_simp [hp0_pos.ne'],
        mul_comm (qs * γ / p0) 2]
      by_cases hψt : ‖ψ t‖ = 0
      · simp [hψt, (mul_pos hqs hγ_pos).ne', (div_pos (mul_pos hqs hγ_pos) hp0_pos).ne']
      · have hψ2 : ‖ψ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hψt
        have hstep : ‖φ t‖ ^ 2 * (c0 ^ 2 * ‖ψ t‖ ^ (2 * (qs * γ / p0)) * (a t) ^ (qs * γ / p0)) =
            (c0 ^ 2 * β⁻¹) * ((‖ψ t‖ ^ 2 * ‖ψ t‖ ^ (2 * (qs * γ / p0))) *
              (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) * (a t) ^ (qs * γ / p0)) := by
          field_simp [hβ_pos.ne', hψ2]
        rw [hstep, rpow_two_mul_rpow_eq (norm_nonneg _) (mul_pos hqs hγ_pos) hqsg_p0]
    have hint_p0 := integral_rpow_mul_posPart_rpow_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos le_rfl (div_pos (mul_pos hqs hγ_pos) two_pos)
    have hint_s := integral_rpow_mul_posPart_rpow_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos le_rfl (div_pos (mul_pos hqs hγ_pos) hp0_pos)
    have hint_r := integral_rpow_mul_posPart_rpow_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos zero_le_one
      (div_pos (mul_pos hqs hγ_pos) hp0_pos)
    have hg_p0_int : Integrable (fun t ↦ ‖g t‖ ^ p0) volume := hg_p0_eq ▸ hint_p0.1.const_mul _
    have hg_mem' : MemLp g (ENNReal.ofReal p0) volume := by
      have hiff := memLp_norm_rpow_iff (p := ENNReal.ofReal p0) (q := ENNReal.ofReal p0)
        (μ := volume) hg_meas.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hp0_pos).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0_pos.le,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr hp0_pos).ne' ENNReal.ofReal_ne_top,
        memLp_one_iff_integrable] at hiff
      exact hiff.mp hg_p0_int
    have hg_mem : MemLp g p volume := hp_ofReal ▸ hg_mem'
    have hfx_norm : ‖hg_mem.toLp g‖ ≤ δ := by
      have hnorm_eq : ‖hg_mem.toLp g‖ = ‖hg_mem'.toLp g‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp, hp_ofReal]
      have hint_eq : ∫ t, ‖(hg_mem'.toLp g) t‖ ^ p0 ∂volume = ∫ t, ‖g t‖ ^ p0 ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem'.coeFn_toLp] with t ht; rw [ht]
      have hp0_val : ∫ t, ‖g t‖ ^ p0 ∂volume = δ ^ p0 := by
        rw [hg_p0_eq, integral_const_mul, hint_p0.2, add_zero]
        have hb1 : ProbabilityTheory.beta v (qs * γ / 2 + 1) / (2 * |ν - η|) = γ * B0 := by
          rw [hbeta1]; dsimp only [B0]; ring
        have hc0_p0 : c0 ^ p0 = δ ^ p0 * Mp⁻¹ := by
          dsimp only [c0]
          rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hMp.le _), ← Real.rpow_mul hMp.le,
            div_mul_cancel₀ _ hp0_pos.ne', Real.rpow_neg_one]
        rw [hb1, hc0_p0]
        calc
          δ ^ p0 * Mp⁻¹ * (β ^ (-v) * (γ * B0) * I)
              = δ ^ p0 * (Mp⁻¹ * Mp) := by dsimp only [Mp]; ring
          _ = δ ^ p0 := by rw [inv_mul_cancel₀ hMp.ne', mul_one]
      have hpow_eq : ‖hg_mem'.toLp g‖ ^ p0 = δ ^ p0 := by
        rw [norm_rpow_eq_integral_of_pos hp0_pos (hg_mem'.toLp g), hint_eq, hp0_val]
      have hle : ‖hg_mem'.toLp g‖ ≤ δ :=
        (Real.rpow_le_rpow_iff (norm_nonneg (hg_mem'.toLp g)) hδ.le hp0_pos).mp hpow_eq.le
      rwa [hnorm_eq]
    have hu_eq : qs * γ / p0 + 1 = u := by
      dsimp only [u]; rw [hinvP]; ring
    have hc0_sq : c0 ^ 2 = δ ^ 2 * Mp ^ (-(2 * invP p)) := by
      dsimp only [c0]
      rw [mul_pow, ← Real.rpow_natCast (Mp ^ _) 2, ← Real.rpow_mul hMp.le, Nat.cast_ofNat,
        hinvP]
      congr 2; ring
    have hpi_pow : ((2 * Real.pi) ^ d)⁻¹ = (2 * Real.pi) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_neg Real.two_pi_pos.le]
    refine ⟨g, hg_mem, hfx_norm, hφg_eq ▸ hint_r.1.const_mul _, ?_,
      hψg_eq ▸ hint_s.1.const_mul _, ?_⟩
    · rw [hφg_eq, integral_const_mul, hint_r.2, hu_eq]
      have hb2 : ProbabilityTheory.beta (v + 1) u / (2 * |ν - η|) = (1 - γ) * B0 := by
        rw [← hqsg, hbeta2]; dsimp only [B0]; ring
      have hβ_comb : β⁻¹ * β ^ (-v) = β ^ (-v - 1) := by
        rw [Real.rpow_sub hβ_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
      rw [hb2, hc0_sq, hpi_pow]
      calc
        (2 * Real.pi) ^ (-(d : ℝ)) *
            (δ ^ 2 * Mp ^ (-(2 * invP p)) * β⁻¹ * (β ^ (-v) * ((1 - γ) * B0) * I))
            = (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) * Mp ^ (-(2 * invP p)) *
                ((β⁻¹ * β ^ (-v)) * (1 - γ) * B0 * I) := by norm_cast; ring
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * δ ^ (2 : ℝ) * Mp ^ (-(2 * invP p)) *
              (β ^ (-v - 1) * (1 - γ) * B0 * I) := by rw [hβ_comb]
        _ = 1 := hopD_id
    · rw [hψg_eq, integral_const_mul, hint_s.2, add_zero, hu_eq]
      have hb3 : ProbabilityTheory.beta v u / (2 * |ν - η|) = B0 := by
        rw [← hqsg, hbeta3]
      have hexp : -(2 * invP p) = 1 / u - 1 := neg_two_mul_invP_eq hp hγ_pos
      have hMp_pow : Mp ^ (-(2 * invP p)) = Mp ^ (1 / u) / Mp := by
        rw [hexp, Real.rpow_sub hMp, Real.rpow_one]
      have hMp_split : Mp ^ (1 / u) = (γ * B0 * I) ^ (1 / u) * β ^ (-v / u) := by
        have heq : Mp = (γ * B0 * I) * β ^ (-v) := by dsimp [Mp]; ring
        rw [heq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ_pos.le _),
          ← Real.rpow_mul hβ_pos.le, show -v * (1 / u) = -v / u by ring]
      rw [hb3, hc0_sq, hpi_pow, hMp_pow, hMp_split]
      calc
        (2 * Real.pi) ^ (-(d : ℝ)) *
            (δ ^ 2 * (((γ * B0 * I) ^ (1 / u) * β ^ (-v / u)) / Mp) * (β ^ (-v) * B0 * I))
            = γ⁻¹ * ((2 * Real.pi) ^ (-(d : ℝ)) * (γ * B0 * I) ^ (1 / u) * β ^ (-v / u) *
                δ ^ (2 : ℝ)) * ((β ^ (-v) * γ * B0 * I) / Mp) := by
              norm_cast; field_simp [hMp.ne', hγ_pos.ne']
        _ = γ⁻¹ * (γ * E ^ 2) * 1 := by rw [hholder, div_self hMp.ne']
        _ = E ^ 2 := by field_simp [hγ_pos.ne']

end Helpers

/-! ### Theorem 1: Optimal Recovery and Sharp Carlson/Kolmogorov Inequality ($2 < p \le \infty$) -/

section Theorem1

/-- Exact optimal recovery error in $L^2(\mathbb{R}^d)$ for general
homogeneous operators $\Lambda$ and $D$ when $2 < p \le \infty$ and $\gamma \in (0, 1)$. -/
theorem optimalRecoveryError_homogeneous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η δ : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    optimalRecoveryError φ ψ p δ =
      ENNReal.ofReal (optimalErrorHomog d p ν η δ (sphericalWeightIntegral d p ν η φ ψ)) := by
  refine le_antisymm ?_ ?_
  · set I := sphericalWeightIntegral d p ν η φ ψ
    have hub := methodError_optimalMethodHomog_le hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int
    dsimp only at hub
    rw [← optimalErrorHomog_eq_one_div] at hub
    exact (iInf_le _ (optimalMethodHomog d p φ ψ (betaHomog d p ν η δ I))).trans hub
  · obtain ⟨x, fx, hx, hfx, hfx_norm, hΛ_eq⟩ := exists_extremal_homogeneous
      hd hp hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int
    rw [← hΛ_eq]
    exact norm_opLambda_le_optimalRecoveryError hx hfx hfx_norm

/-- Optimality of the truncated frequency-multiplier recovery method
`optimalMethodHomog` with threshold `betaHomog` for $2 < p \le \infty$. -/
theorem methodError_optimalMethodHomog_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η δ : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    let I := sphericalWeightIntegral d p ν η φ ψ
    methodError φ ψ p δ (optimalMethodHomog d p φ ψ (betaHomog d p ν η δ I)) =
      optimalRecoveryError φ ψ p δ := by
  dsimp only
  refine le_antisymm ?_ (iInf_le _ _)
  rw [optimalRecoveryError_homogeneous hd hp hψ_hom hφ_hom hφ_meas hψ_meas
    hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int]
  have hub := methodError_optimalMethodHomog_le hd hp hψ_hom hφ_hom hφ_meas hψ_meas
    hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int
  dsimp only at hub
  rwa [← optimalErrorHomog_eq_one_div] at hub

/-- Sharp Carlson/Kolmogorov-type inequality of Theorem 1 (`main.tex` lines 178–184) for general
homogeneous operators $\Lambda$ and $D$ when $2 < p \le \infty$ and $\gamma \in (0, 1)$. -/
theorem norm_opLambda_homogeneous_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hx : AdmissiblePoint φ ψ p x)
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) :
    ‖opLambda φ ψ p x‖ ≤
      sharpConstHomog d p ν η (sphericalWeightIntegral d p ν η φ ψ) *
        ‖fx‖ ^ gammaHomog d p ν η *
        ‖opD φ ψ p x‖ ^ (1 - gammaHomog d p ν η) := by
  set γ := gammaHomog d p ν η
  set I := sphericalWeightIntegral d p ν η φ ψ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
  by_cases hfx0 : ‖fx‖ = 0
  · obtain ⟨fx₀, φfx, ψfx, hfx₀, hφ, hψ⟩ := hx
    have hfx_eq : fx₀ = fx := hfx₀.unique hfx; subst fx₀
    have hψ_zero : ψfx = 0 := by
      apply Lp.ext
      filter_upwards [hψ, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with
        ξ h1 h2
      rw [h1, norm_eq_zero.mp hfx0, h2]; simp
    rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ, hψ_zero, map_zero, norm_zero, hfx0,
      Real.zero_rpow hγ_pos.ne']; simp
  · have hfx_pos : 0 < ‖fx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        ‖opLambda φ ψ p x‖ ≤
          sharpConstHomog d p ν η I * ‖fx‖ ^ γ * (‖opD φ ψ p x‖ + ε) ^ (1 - γ) := by
      intro ε hε
      set A : ℝ := ‖opD φ ψ p x‖ + ε
      have hA : 0 < A := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      set c : ℂ := ((A⁻¹ : ℝ) : ℂ)
      have hD_t : ‖opD φ ψ p (c • x)‖ ≤ 1 := by
        rw [opD_smul hx c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
        exact (inv_mul_le_iff₀ hA).mpr (by dsimp only [A]; linarith)
      set δx : ℝ := ‖c • fx‖
      have hδx_eq : δx = A⁻¹ * ‖fx‖ := by
        dsimp only [δx, c]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA.le)]
      have hδx : 0 < δx := by rw [hδx_eq]; exact mul_pos (inv_pos.mpr hA) hfx_pos
      have hI_pos : 0 < I :=
        sphericalWeightIntegral_pos hd hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hI_int
      have hle_opt := norm_opLambda_le_optimalRecoveryError
        (⟨admissiblePoint_smul hx c, hD_t⟩ : c • x ∈ recoveryClass φ ψ p)
        (hasFourierRepLp_smul hfx c) le_rfl
      rw [optimalRecoveryError_homogeneous hd hp hψ_hom hφ_hom hφ_meas hψ_meas
          hψ_ne hφ_ne hγ_pos hγ_lt_one hδx hI_int,
        ENNReal.ofReal_le_ofReal_iff (optimalErrorHomog_pos hp hγ_pos hγ_lt_one hδx hI_pos).le,
        opLambda_smul hx c, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hA.le), optimalErrorHomog_eq_sharpConstHomog_mul_rpow,
        hδx_eq, Real.mul_rpow (inv_nonneg.mpr hA.le) (norm_nonneg _), Real.inv_rpow hA.le]
        at hle_opt
      have hmulA := mul_le_mul_of_nonneg_left hle_opt hA.le
      have hA_cancel : A * (A⁻¹ * ‖opLambda φ ψ p x‖) = ‖opLambda φ ψ p x‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
      have hA_pow : A * (sharpConstHomog d p ν η I * ((A ^ γ)⁻¹ * ‖fx‖ ^ γ)) =
          sharpConstHomog d p ν η I * ‖fx‖ ^ γ * A ^ (1 - γ) := by
        have hsplit : A = A ^ γ * A ^ (1 - γ) := by
          rw [← Real.rpow_add hA, add_sub_cancel, Real.rpow_one]
        nth_rw 1 [hsplit]
        calc
          _ = (A ^ γ * (A ^ γ)⁻¹) * (sharpConstHomog d p ν η I * ‖fx‖ ^ γ * A ^ (1 - γ)) := by
                ring
          _ = sharpConstHomog d p ν η I * ‖fx‖ ^ γ * A ^ (1 - γ) := by
                rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hA _).ne', one_mul]
      rwa [hA_cancel, hA_pow] at hmulA
    have hcont : ContinuousAt (fun ε : ℝ ↦
        sharpConstHomog d p ν η I * ‖fx‖ ^ γ * (‖opD φ ψ p x‖ + ε) ^ (1 - γ)) 0 :=
      ContinuousAt.mul continuousAt_const
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr h1γ.le))
    have hne : Filter.NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
    have htend := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero] at htend
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε_bound)

/-- Sharpness of the constant `sharpConstHomog` in the Carlson/Kolmogorov-type inequality of
Theorem 1 (`main.tex` lines 178–184). -/
theorem sharpConstHomog_optimal {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    {C : ℝ} (hC : C < sharpConstHomog d p ν η (sphericalWeightIntegral d p ν η φ ψ)) :
    ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
        AdmissiblePoint φ ψ p x →
        ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
          HasFourierRepLp p x fx →
          ‖opLambda φ ψ p x‖ ≤
            C * ‖fx‖ ^ gammaHomog d p ν η *
              ‖opD φ ψ p x‖ ^ (1 - gammaHomog d p ν η)) := by
  intro hall
  set γ := gammaHomog d p ν η
  set I := sphericalWeightIntegral d p ν η φ ψ
  have hI_pos : 0 < I :=
    sphericalWeightIntegral_pos hd hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hI_int
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
  obtain ⟨x, fx, hx, hfx, hfx1, hΛ_eq⟩ := exists_extremal_homogeneous
    hd hp hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hγ_pos hγ_lt_one zero_lt_one hI_int
  have hle := hall x hx.1 fx hfx
  rw [hΛ_eq, optimalErrorHomog_eq_sharpConstHomog_mul_rpow, Real.one_rpow, mul_one] at hle
  set C' : ℝ := max C 0
  have hC' : C' < sharpConstHomog d p ν η I :=
    max_lt hC (sharpConstHomog_pos hp hγ_pos hγ_lt_one hI_pos)
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hbound : sharpConstHomog d p ν η I ≤ C' := by
    calc
      sharpConstHomog d p ν η I
          ≤ C * ‖fx‖ ^ γ * ‖opD φ ψ p x‖ ^ (1 - γ) := hle
      _ ≤ C' * ‖fx‖ ^ γ * ‖opD φ ψ p x‖ ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
              (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ C' * 1 * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.rpow_le_one (norm_nonneg _) hfx1 hγ_pos.le) hC'0)
            (Real.rpow_le_one (norm_nonneg _) hx.2 h1γ.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC'0 zero_le_one)
      _ = C' := by ring
  linarith

/-- **Theorem 1**: Exact optimal recovery error, optimality of the truncated
frequency-multiplier method $\widehat{m}$, and the sharp Carlson/Kolmogorov-type inequality
(`main.tex` lines 178–184) for general homogeneous operators $\Lambda$ and $D$ when
$2 < p \le \infty$. -/
theorem theorem_1_optimalRecovery_homogeneous {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η δ : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    let I := sphericalWeightIntegral d p ν η φ ψ
    optimalRecoveryError φ ψ p δ = ENNReal.ofReal (optimalErrorHomog d p ν η δ I) ∧
    methodError φ ψ p δ (optimalMethodHomog d p φ ψ (betaHomog d p ν η δ I)) =
      optimalRecoveryError φ ψ p δ ∧
    (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      AdmissiblePoint φ ψ p x →
      ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp p x fx →
        ‖opLambda φ ψ p x‖ ≤
          sharpConstHomog d p ν η I * ‖fx‖ ^ gammaHomog d p ν η *
            ‖opD φ ψ p x‖ ^ (1 - gammaHomog d p ν η)) ∧
    (∀ C < sharpConstHomog d p ν η I,
      ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          AdmissiblePoint φ ψ p x →
          ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp p x fx →
            ‖opLambda φ ψ p x‖ ≤
              C * ‖fx‖ ^ gammaHomog d p ν η *
                ‖opD φ ψ p x‖ ^ (1 - gammaHomog d p ν η))) :=
  ⟨optimalRecoveryError_homogeneous hd hp hψ_hom hφ_hom hφ_meas hψ_meas
     hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int,
   methodError_optimalMethodHomog_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
     hψ_ne hφ_ne hγ_pos hγ_lt_one hδ hI_int,
   fun _ hx _ hfx ↦ norm_opLambda_homogeneous_le hd hp hψ_hom hφ_hom hφ_meas hψ_meas
     hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hx hfx,
   fun _ hC ↦ sharpConstHomog_optimal hd hp hψ_hom hφ_hom hφ_meas hψ_meas
     hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hC⟩

end Theorem1

end Papers.arxiv_2404_03917
