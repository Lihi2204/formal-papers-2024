module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01671.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Papers.arxiv_2411_01671.ReheatingFormulas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quadratic Slow-Roll and Ema–Chung–Kolb Gravitational Reheating Bounds

Formalizes the quadratic-potential slow-roll relations and Ema–Chung–Kolb Eq. `(40)` reheating
bounds in Section III.A of `arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in
oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main declarations

* Shared prefactor and temperature specialization helpers:
  - `reheatingTempPrefactor_gRehSM_lt_541`, `reheatingTempPrefactor_gRehSM_gt_54`,
  - `reheatingTempMax_three_eq`, `reheatingTempMax_le_two_of_le`.
* Quadratic slow-roll (Section III.A):
  - `hasDerivAt_quadPotential`, `deriv_quadPotential`, `iteratedDeriv_two_quadPotential`,
  - `quadPotential_slowRollEpsilon`, `quadPotential_slowRollEta`, `quadPotential_spectralTilt_eq`,
  - `quadPotential_horizonPhiSq_eq`, `quadPotential_massSq_eq`, `quadPotential_massSq_numerical`.
* Ema–Chung–Kolb Eq. `(40)`:
  - `emaEnergyDensity`, `emaThetaOne`, `emaThetaOne_eq_ratio`,
  - `ema_reheatingTempMax_lt_infty`, `ema_reheatingTempMax_lt_numerical`, `ema_n3_bounds`,
  - `ema_le_two_lt_bound`, `ema_infty_bounds`.

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Section III.A
  (`main.tex:495-610`).

## Formalization notes

* Eq. `(44)` (`main.tex:516`) prints `3 π² × 10⁻¹² M_pl²` for `m_φ²` at `n_s = 0.96`, dropping the
  `1.6` factor from `0.04² = 1.6 × 10⁻³`; `quadPotential_massSq_numerical` proves
  `4.7e-11 < m_φ² / M_pl² < 4.8e-11`.
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Rational-Power Helpers and Shared Temperature Lemmas -/

private lemma rpow_div_lt_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ p < y ^ q) :
    x ^ ((p : ℝ) / q) < y := by
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast (x ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : (x ^ ((p : ℝ) / q)) ^ q < y ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q hy hlt

private lemma lt_rpow_div_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ q < y ^ p) :
    x < y ^ ((p : ℝ) / q) := by
  have hpow : (y ^ ((p : ℝ) / q)) ^ q = y ^ p := by
    rw [← Real.rpow_natCast (y ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hy,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : x ^ q < (y ^ ((p : ℝ) / q)) ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg hy _) hlt

/-- Sharp upper bound `reheatingTempPrefactor gRehSM < 0.541`. -/
lemma reheatingTempPrefactor_gRehSM_lt_541 :
    reheatingTempPrefactor gRehSM < (0.541 : ℝ) := by
  rw [reheatingTempPrefactor_apply, gRehSM_apply]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hbase_lt : (90 / (Real.pi ^ 2 * 106.75)) ^ 1 < (0.541 : ℝ) ^ 4 := by
    have hsq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    rw [pow_one, div_lt_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))]
    nlinarith
  simpa using rpow_div_lt_of_pow_lt (p := 1) (q := 4)
    (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by norm_num)))
    (by norm_num) (by norm_num) hbase_lt

/-- Sharp lower bound `0.54 < reheatingTempPrefactor gRehSM`. -/
lemma reheatingTempPrefactor_gRehSM_gt_54 :
    (0.54 : ℝ) < reheatingTempPrefactor gRehSM := by
  rw [reheatingTempPrefactor_apply, gRehSM_apply]
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hbase_lt : (0.54 : ℝ) ^ 4 < (90 / (Real.pi ^ 2 * 106.75)) ^ 1 := by
    have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    rw [pow_one, lt_div_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))]
    nlinarith
  simpa using lt_rpow_div_of_pow_lt (p := 1) (q := 4)
    (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by norm_num))) (by norm_num) hbase_lt

/-- Closed-form specialization
`T_reh^max(3) = reheatingTempPrefactor gReh * Θ₁^(3/4) * √(H_END M_pl)`. -/
theorem reheatingTempMax_three_eq (gReh Θ₁ H_END Mpl : ℝ) :
    reheatingTempMax gReh Θ₁ H_END Mpl 3 =
      reheatingTempPrefactor gReh * Θ₁ ^ ((3 : ℝ) / 4) * Real.sqrt (H_END * Mpl) := by
  rw [reheatingTempMax_apply]
  congr 2; norm_num

/-- For `1 < n ≤ 2` and `0 < Θ₁ < 1`, `T_reh^max(n) ≤ T_reh^max(2)`. -/
theorem reheatingTempMax_le_two_of_le {gReh Θ₁ H_END Mpl n : ℝ} (hg : 0 < gReh) (h₁0 : 0 < Θ₁)
    (h₁1 : Θ₁ < 1) (hHM : 0 < H_END * Mpl) (hn1 : 1 < n) (hn2 : n ≤ 2) :
    reheatingTempMax gReh Θ₁ H_END Mpl n ≤ reheatingTempMax gReh Θ₁ H_END Mpl 2 :=
  (strictMonoOn_reheatingTempMax hg h₁0 h₁1 hHM).monotoneOn hn1 (by norm_num) hn2

/-! ### Section III.A: Quadratic Slow-Roll Relations -/

/-- Derivative of the quadratic inflaton potential `quadPotential mφ`. -/
theorem hasDerivAt_quadPotential (mφ φ : ℝ) :
    HasDerivAt (quadPotential mφ) (mφ ^ 2 * φ) φ := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * mφ ^ 2 * x ^ 2)
      ((1 / 2 : ℝ) * mφ ^ 2 * (2 * φ ^ 1)) φ :=
    ((hasDerivAt_pow 2 φ).const_mul ((1 / 2 : ℝ) * mφ ^ 2)).congr_deriv (by ring)
  have hfun : (fun x : ℝ ↦ (1 / 2 : ℝ) * mφ ^ 2 * x ^ 2) = quadPotential mφ := by
    ext x; rw [quadPotential_apply]
  rw [hfun] at hd
  exact hd.congr_deriv (by ring)

/-- First derivative `deriv (quadPotential mφ) φ = mφ ^ 2 * φ`. -/
theorem deriv_quadPotential (mφ φ : ℝ) : deriv (quadPotential mφ) φ = mφ ^ 2 * φ :=
  (hasDerivAt_quadPotential mφ φ).deriv

/-- Second derivative `iteratedDeriv 2 (quadPotential mφ) φ = mφ ^ 2`. -/
theorem iteratedDeriv_two_quadPotential (mφ φ : ℝ) :
    iteratedDeriv 2 (quadPotential mφ) φ = mφ ^ 2 := by
  have hd1 : deriv (quadPotential mφ) = fun x ↦ mφ ^ 2 * x := by
    ext x; exact deriv_quadPotential mφ x
  have hd2 : HasDerivAt (fun x ↦ mφ ^ 2 * x) (mφ ^ 2) φ := by
    simpa using (hasDerivAt_id φ).const_mul (mφ ^ 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

/-- First slow-roll parameter `ε = 2 * M_pl ^ 2 / φ ^ 2` for `quadPotential mφ`. -/
theorem quadPotential_slowRollEpsilon {Mpl mφ φ : ℝ} (hm : mφ ≠ 0) (hφ : φ ≠ 0) :
    slowRollEpsilon Mpl (quadPotential mφ) (fun x ↦ mφ ^ 2 * x) φ = 2 * Mpl ^ 2 / φ ^ 2 := by
  rw [slowRollEpsilon_apply, quadPotential_apply]
  field_simp [hm, hφ]

/-- Second slow-roll parameter `η = 2 * M_pl ^ 2 / φ ^ 2` for `quadPotential mφ`. -/
theorem quadPotential_slowRollEta {Mpl mφ φ : ℝ} (hm : mφ ≠ 0) (hφ : φ ≠ 0) :
    slowRollEta Mpl (quadPotential mφ) (fun _ ↦ mφ ^ 2) φ = 2 * Mpl ^ 2 / φ ^ 2 := by
  rw [slowRollEta_apply, quadPotential_apply]
  field_simp [hm, hφ]

/-- Spectral-tilt relation `1 - n_s = 6 * ε_* - 2 * η_*` with `ε_* = η_*` gives
`ε_* = (1 - n_s) / 4`. -/
theorem quadPotential_spectralTilt_eq {ns ε η : ℝ} (htilt : 1 - ns = 6 * ε - 2 * η)
    (heq : ε = η) : ε = (1 - ns) / 4 := by linarith

/-- Horizon-crossing field value `φ_* ^ 2 = 8 * M_pl ^ 2 / (1 - n_s)` for the quadratic
potential. -/
theorem quadPotential_horizonPhiSq_eq {Mpl φ ns ε : ℝ} (hφ : φ ≠ 0) (hns : ns < 1)
    (hε : ε = 2 * Mpl ^ 2 / φ ^ 2) (htilt : ε = (1 - ns) / 4) :
    φ ^ 2 = 8 * Mpl ^ 2 / (1 - ns) := by
  have h1 : 2 * Mpl ^ 2 / φ ^ 2 = (1 - ns) / 4 := hε.symm.trans htilt
  have hns0 : 1 - ns ≠ 0 := sub_ne_zero.mpr hns.ne'
  field_simp [hφ, hns0] at h1 ⊢
  linarith

/-- Exact quadratic inflaton mass-squared relation
`m_φ ^ 2 = (3 / 2) * π ^ 2 * P_ζ * (1 - n_s) ^ 2 * M_pl ^ 2`. -/
theorem quadPotential_massSq_eq {Mpl H_star mφ φ_star Pζ ns ε_star : ℝ}
    (hM : Mpl ≠ 0) (hns : ns < 1)
    (hH : H_star ^ 2 = mφ ^ 2 * φ_star ^ 2 / (6 * Mpl ^ 2))
    (hP : Pζ = H_star ^ 2 / (8 * Real.pi ^ 2 * ε_star * Mpl ^ 2))
    (hε : ε_star = (1 - ns) / 4) (hφ : φ_star ^ 2 = 8 * Mpl ^ 2 / (1 - ns)) :
    mφ ^ 2 = (3 / 2 : ℝ) * Real.pi ^ 2 * Pζ * (1 - ns) ^ 2 * Mpl ^ 2 := by
  have hns0 : 1 - ns ≠ 0 := sub_ne_zero.mpr hns.ne'
  rw [hP, hH, hε, hφ]
  field_simp [hM, hns0, Real.pi_ne_zero]
  ring

private lemma quadPotential_massSq_at_Pzeta (Mpl ns : ℝ) :
    (3 / 2 : ℝ) * Real.pi ^ 2 * (2 * (10 : ℝ) ^ (-9 : ℝ)) * (1 - ns) ^ 2 * Mpl ^ 2 =
      3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - ns) ^ 2 * Mpl ^ 2 := by
  ring

/-- Exact numerical bracket at `n_s = 0.96` and `P_ζ = 2e-9`:
`4.7e-11 * M_pl ^ 2 < m_φ ^ 2 < 4.8e-11 * M_pl ^ 2` (note `main.tex:516` misprints `3 π² 10⁻¹²`
by dropping the `1.6` factor from `0.04 ^ 2`). -/
theorem quadPotential_massSq_numerical {Mpl mφ : ℝ} (hM : 0 < Mpl)
    (hm : mφ ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2 * Mpl ^ 2) :
    (4.7 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl ^ 2 < mφ ^ 2 ∧
      mφ ^ 2 < (4.8 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl ^ 2 := by
  rw [hm]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith [Real.pi_pos]
  have hM2 : 0 < Mpl ^ 2 := sq_pos_of_pos hM
  have hcoeff_lo : (4.7 * (10 : ℝ) ^ (-11 : ℝ)) <
      3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 := by norm_num; nlinarith
  have hcoeff_hi : 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 <
      (4.8 * (10 : ℝ) ^ (-11 : ℝ)) := by norm_num; nlinarith
  have h1 : (4.7 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl ^ 2 <
      (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) * Mpl ^ 2 :=
    mul_lt_mul_of_pos_right hcoeff_lo hM2
  have h2 : (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) * Mpl ^ 2 <
      (4.8 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl ^ 2 :=
    mul_lt_mul_of_pos_right hcoeff_hi hM2
  refine ⟨?_, ?_⟩
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2

/-! ### Ema–Chung–Kolb Energy Density and Bounds (Eq. 40) -/

/-- Ema–Chung–Kolb produced particle energy density
`⟨ρ(t)⟩ = C * H_* ^ 3 * m_χ * (m_χ / m_φ) ^ 4 * (a_END / a(t)) ^ 3` (Eq. 40). -/
@[expose] noncomputable def emaEnergyDensity (C H_star mχ mφ a_END a_t : ℝ) : ℝ :=
  C * H_star ^ 3 * mχ * (mχ / mφ) ^ 4 * (a_END / a_t) ^ 3

/-- Function-level unfolding of `emaEnergyDensity`. -/
lemma emaEnergyDensity_def :
    emaEnergyDensity = fun C H_star mχ mφ a_END a_t ↦
      C * H_star ^ 3 * mχ * (mχ / mφ) ^ 4 * (a_END / a_t) ^ 3 := rfl

/-- Pointwise evaluation of `emaEnergyDensity`. -/
@[simp, grind =]
lemma emaEnergyDensity_apply (C H_star mχ mφ a_END a_t : ℝ) :
    emaEnergyDensity C H_star mχ mφ a_END a_t =
      C * H_star ^ 3 * mχ * (mχ / mφ) ^ 4 * (a_END / a_t) ^ 3 := rfl

/-- Energy-density ratio `Θ₁ = ⟨ρ_END⟩ / (3 H_END² M_pl²)` in the Ema–Chung–Kolb model. -/
@[expose] noncomputable def emaThetaOne (C H_star H_END mχ mφ Mpl : ℝ) : ℝ :=
  C * H_star ^ 3 * mχ ^ 5 / (3 * H_END ^ 2 * mφ ^ 4 * Mpl ^ 2)

/-- Function-level unfolding of `emaThetaOne`. -/
lemma emaThetaOne_def :
    emaThetaOne = fun C H_star H_END mχ mφ Mpl ↦
      C * H_star ^ 3 * mχ ^ 5 / (3 * H_END ^ 2 * mφ ^ 4 * Mpl ^ 2) := rfl

/-- Pointwise evaluation of `emaThetaOne`. -/
@[simp, grind =]
lemma emaThetaOne_apply (C H_star H_END mχ mφ Mpl : ℝ) :
    emaThetaOne C H_star H_END mχ mφ Mpl =
      C * H_star ^ 3 * mχ ^ 5 / (3 * H_END ^ 2 * mφ ^ 4 * Mpl ^ 2) := rfl

/-- Exact identification `emaEnergyDensity ... a_END / (3 * H_END ^ 2 * M_pl ^ 2) = emaThetaOne`. -/
theorem emaThetaOne_eq_ratio {C H_star H_END mχ mφ a_END Mpl : ℝ}
    (ha : a_END ≠ 0) (hm : mφ ≠ 0) :
    emaEnergyDensity C H_star mχ mφ a_END a_END / (3 * H_END ^ 2 * Mpl ^ 2) =
      emaThetaOne C H_star H_END mχ mφ Mpl := by
  rw [emaEnergyDensity_apply, emaThetaOne_apply]
  field_simp [ha, hm]

/-- Monotonicity bound `T_reh^max(n) < T_reh^max(∞)` for `n > 1` and `0 < Θ₁ < 1`. -/
theorem ema_reheatingTempMax_lt_infty {gReh Θ₁ H_END Mpl n : ℝ} (hg : 0 < gReh)
    (h₁0 : 0 < Θ₁) (h₁1 : Θ₁ < 1) (hHM : 0 < H_END * Mpl) (hn : 1 < n) :
    reheatingTempMax gReh Θ₁ H_END Mpl n < reheatingTempMaxInfty gReh Θ₁ H_END Mpl :=
  reheatingTempMax_lt_reheatingTempMaxInfty hg h₁0 h₁1 hHM hn

private lemma emaThetaOne_eq_normalized {C H_star H_END mφ Mpl cHstar cHEND cMphi : ℝ}
    (mχ : ℝ) (hM : 0 < Mpl) (hHs : H_star = cHstar * Mpl) (hHE : H_END = cHEND * Mpl)
    (hmφ : mφ ^ 2 = cMphi * Mpl ^ 2) :
    emaThetaOne C H_star H_END mχ mφ Mpl =
      C * cHstar ^ 3 / (3 * cHEND ^ 2 * cMphi ^ 2) * (mχ / Mpl) ^ 5 := by
  rw [emaThetaOne_apply, hHs, hHE, show mφ ^ 4 = (mφ ^ 2) ^ 2 by ring, hmφ]
  field_simp [hM.ne']

private lemma quad_mass_coeff_bounds :
    (4.737 * (10 : ℝ) ^ (-11 : ℝ)) <
        3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 ∧
      3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 <
        (4.7375 * (10 : ℝ) ^ (-11 : ℝ)) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  constructor
  · calc (4.737 * (10 : ℝ) ^ (-11 : ℝ))
        < 3 * (3.1415 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 := by norm_num
      _ < 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 := by gcongr
  · calc 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2
        < 3 * (3.1416 : ℝ) ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 := by gcongr
      _ < (4.7375 * (10 : ℝ) ^ (-11 : ℝ)) := by norm_num

private lemma emaThetaOne_coeff_bounds {cHstar cHEND A B : ℝ}
    (hce : 0 < cHEND) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A * (3 * cHEND ^ 2 * (4.7375 * (10 : ℝ) ^ (-11 : ℝ)) ^ 2) <
      2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3)
    (hB : 2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3 <
      B * (3 * cHEND ^ 2 * (4.737 * (10 : ℝ) ^ (-11 : ℝ)) ^ 2)) :
    A < 2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3 /
        (3 * cHEND ^ 2 * (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) ^ 2) ∧
      2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3 /
        (3 * cHEND ^ 2 *
          (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) ^ 2) < B := by
  obtain ⟨hc_lo, hc_hi⟩ := quad_mass_coeff_bounds
  have hpos : 0 < 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2 := by positivity
  have hden_pos : 0 < 3 * cHEND ^ 2 *
      (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hden_pos]
    calc A * (3 * cHEND ^ 2 *
          (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) ^ 2)
        ≤ A * (3 * cHEND ^ 2 * (4.7375 * (10 : ℝ) ^ (-11 : ℝ)) ^ 2) := by gcongr
      _ < 2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3 := hA
  · rw [div_lt_iff₀ hden_pos]
    calc 2 * (10 : ℝ) ^ (-3 : ℝ) * cHstar ^ 3
        < B * (3 * cHEND ^ 2 * (4.737 * (10 : ℝ) ^ (-11 : ℝ)) ^ 2) := hB
      _ ≤ B * (3 * cHEND ^ 2 *
          (3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - (0.96 : ℝ)) ^ 2) ^ 2) := by gcongr

private lemma sqrt_nine_eNeg7_hi {Mpl : ℝ} (hM : 0 < Mpl) :
    Real.sqrt (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl * Mpl) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl := by
  have hsq : 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl * Mpl < ((9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) ^ 2 := by
    have hnum : 9 * (10 : ℝ) ^ (-7 : ℝ) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) ^ 2 := by norm_num
    nlinarith [sq_pos_of_pos hM]
  exact Real.sqrt_lt' (by positivity) |>.mpr hsq

/-- Ema–Chung–Kolb numerical upper bound for `n > 1`, `H_* = 1e-5 M_pl`, `H_END = 1e-6 M_pl`,
`C = 2e-3`, and `0 < m_χ < 1e-7 M_pl`: `T_reh^max(n) < 3e-14 M_pl`. -/
theorem ema_reheatingTempMax_lt_numerical {Mpl mχ mφ n : ℝ}
    (hM : 0 < Mpl) (hmχ_pos : 0 < mχ) (hmχ_lt : mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl) (hn : 1 < n)
    (hmφ : mφ ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2 * Mpl ^ 2) :
    reheatingTempMax gRehSM
        (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) ((10 : ℝ) ^ (-5 : ℝ) * Mpl)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) mχ mφ Mpl)
        ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl n <
      3 * (10 : ℝ) ^ (-14 : ℝ) * Mpl := by
  set H_END := (10 : ℝ) ^ (-6 : ℝ) * Mpl
  set H_star := (10 : ℝ) ^ (-5 : ℝ) * Mpl
  set C := 2 * (10 : ℝ) ^ (-3 : ℝ)
  set Θ₁ := emaThetaOne C H_star H_END mχ mφ Mpl
  have hΘ_eq := emaThetaOne_eq_normalized (C := C) (cHstar := (10 : ℝ) ^ (-5 : ℝ))
    (cHEND := (10 : ℝ) ^ (-6 : ℝ))
    (cMphi := 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2) mχ hM rfl rfl hmφ
  have hratio_pos : 0 < mχ / Mpl := div_pos hmχ_pos hM
  have hratio_lt : mχ / Mpl < (10 : ℝ) ^ (-7 : ℝ) := (div_lt_iff₀ hM).mpr hmχ_lt
  have hΘ_pos : 0 < Θ₁ := by
    dsimp only [Θ₁]; rw [emaThetaOne_apply, show mφ ^ 4 = (mφ ^ 2) ^ 2 by ring, hmφ]; positivity
  have hcoeff_lt := (emaThetaOne_coeff_bounds (cHstar := (10 : ℝ) ^ (-5 : ℝ))
    (cHEND := (10 : ℝ) ^ (-6 : ℝ)) (A := 0) (B := 2.971 * (10 : ℝ) ^ (14 : ℕ))
    (by positivity) (by norm_num) (by positivity) (by norm_num) (by norm_num)).2
  have hΘ_lt : Θ₁ < (2.971 * (10 : ℝ) ^ (-21 : ℝ)) := by
    dsimp only [Θ₁, C, H_star, H_END]; rw [hΘ_eq]
    have hpow5 : (mχ / Mpl) ^ 5 < ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hratio_lt hratio_pos.le (by norm_num)
    calc _ < (2.971 * (10 : ℝ) ^ (14 : ℕ)) * ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
            mul_lt_mul' hcoeff_lt.le hpow5 (pow_nonneg hratio_pos.le 5) (by positivity)
      _ = 2.971 * (10 : ℝ) ^ (-21 : ℝ) := by norm_num
  have hΘ_lt_one : Θ₁ < 1 := lt_trans hΘ_lt (by norm_num)
  have hHM_pos : 0 < H_END * Mpl := by dsimp only [H_END]; positivity
  refine (reheatingTempMax_lt_reheatingTempMaxInfty gRehSM_pos hΘ_pos hΘ_lt_one hHM_pos hn).trans
    ?_
  rw [reheatingTempMaxInfty_apply]
  have hpre : reheatingTempPrefactor gRehSM < (0.541 : ℝ) := reheatingTempPrefactor_gRehSM_lt_541
  have hrad : Θ₁ * H_END * Mpl < (2.971 * (10 : ℝ) ^ (-27 : ℝ)) * Mpl ^ 2 := by
    dsimp only [H_END]
    calc Θ₁ * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl
        < (2.971 * (10 : ℝ) ^ (-21 : ℝ)) * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by gcongr
      _ = (2.971 * (10 : ℝ) ^ (-27 : ℝ)) * Mpl ^ 2 := by norm_num; ring
  have hsqrt_rad : Real.sqrt (Θ₁ * H_END * Mpl) < (5.451 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl := by
    have hsq : (2.971 * (10 : ℝ) ^ (-27 : ℝ)) * Mpl ^ 2 <
        ((5.451 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl) ^ 2 := by
      have hnum : (2.971 * (10 : ℝ) ^ (-27 : ℝ)) < (5.451 * (10 : ℝ) ^ (-14 : ℝ)) ^ 2 := by
        norm_num
      nlinarith [sq_pos_of_pos hM]
    exact Real.sqrt_lt' (by positivity) |>.mpr (hrad.trans hsq)
  calc reheatingTempPrefactor gRehSM * Real.sqrt (Θ₁ * H_END * Mpl)
      < (0.541 : ℝ) * ((5.451 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl) :=
        mul_lt_mul'' hpre hsqrt_rad (reheatingTempPrefactor_pos gRehSM_pos).le (Real.sqrt_nonneg _)
    _ < 3 * (10 : ℝ) ^ (-14 : ℝ) * Mpl := by nlinarith

/-- `n = 3` bounds in the Ema–Chung–Kolb model (`H_* = 4e-6 M_pl`, `H_END = 9e-7 M_pl`):
upper bound `< 5e-20 M_pl` for `0 < m_χ < 1e-7 M_pl`, and BBN lower bound `> 5e-22 M_pl` for
`3.5e-8 M_pl < m_χ`. -/
theorem ema_n3_bounds {Mpl mφ : ℝ} (hM : 0 < Mpl)
    (hmφ : mφ ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2 * Mpl ^ 2) :
    (∀ mχ, 0 < mχ → mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl →
      reheatingTempMax gRehSM
        (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) (4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) mχ mφ Mpl)
        (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3 <
        5 * (10 : ℝ) ^ (-20 : ℝ) * Mpl) ∧
    (∀ mχ, (3.5 * (10 : ℝ) ^ (-8 : ℝ)) * Mpl < mχ →
      5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl <
        reheatingTempMax gRehSM
          (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) (4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl)
            (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) mχ mφ Mpl)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3) := by
  set C := 2 * (10 : ℝ) ^ (-3 : ℝ)
  set H_star := 4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl
  set H_END := 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl
  have hsqrtH_lo : (9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl < Real.sqrt (H_END * Mpl) := by
    have hsq : ((9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) ^ 2 < H_END * Mpl := by
      dsimp only [H_END]
      have hnum : (9.486 * (10 : ℝ) ^ (-4 : ℝ)) ^ 2 < 9 * (10 : ℝ) ^ (-7 : ℝ) := by norm_num
      nlinarith [sq_pos_of_pos hM]
    exact (Real.lt_sqrt (by positivity)).mpr hsq
  have hsqrtH_hi : Real.sqrt (H_END * Mpl) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl :=
    sqrt_nine_eNeg7_hi hM
  have hc_bounds := emaThetaOne_coeff_bounds (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := 9 * (10 : ℝ) ^ (-7 : ℝ)) (A := 2.346 * (10 : ℝ) ^ (13 : ℕ))
    (B := 2.348 * (10 : ℝ) ^ (13 : ℕ)) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num)
  have hΘ_eq := fun mχ ↦ emaThetaOne_eq_normalized (C := C) (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := 9 * (10 : ℝ) ^ (-7 : ℝ))
    (cMphi := 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2) mχ hM rfl rfl hmφ
  refine ⟨fun mχ hmχ_pos hmχ_lt ↦ ?_, fun mχ hmχ_gt ↦ ?_⟩
  · have hratio_lt : mχ / Mpl < (10 : ℝ) ^ (-7 : ℝ) := (div_lt_iff₀ hM).mpr hmχ_lt
    have hratio_pos : 0 < mχ / Mpl := div_pos hmχ_pos hM
    have hΘ_lt : emaThetaOne C H_star H_END mχ mφ Mpl < (2.348 * (10 : ℝ) ^ (-22 : ℝ)) := by
      rw [hΘ_eq mχ]
      have hpow5 : (mχ / Mpl) ^ 5 < ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hratio_lt hratio_pos.le (by norm_num)
      calc _ < (2.348 * (10 : ℝ) ^ (13 : ℕ)) * ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
              mul_lt_mul' hc_bounds.2.le hpow5 (pow_nonneg hratio_pos.le 5) (by positivity)
        _ = 2.348 * (10 : ℝ) ^ (-22 : ℝ) := by norm_num
    have hΘ_nn : 0 ≤ emaThetaOne C H_star H_END mχ mφ Mpl := by
      rw [emaThetaOne_apply, show mφ ^ 4 = (mφ ^ 2) ^ 2 by ring, hmφ]; positivity
    have hΘ_pow : (emaThetaOne C H_star H_END mχ mφ Mpl) ^ ((3 : ℝ) / 4) <
        (6.00 * (10 : ℝ) ^ (-17 : ℝ)) := by
      have hrpow := Real.rpow_lt_rpow hΘ_nn hΘ_lt (by norm_num : (0 : ℝ) < 3 / 4)
      have hnum : (2.348 * (10 : ℝ) ^ (-22 : ℝ)) ^ ((3 : ℝ) / 4) <
          (6.00 * (10 : ℝ) ^ (-17 : ℝ)) :=
        rpow_div_lt_of_pow_lt (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      exact hrpow.trans hnum
    rw [reheatingTempMax_three_eq]
    have hpre := reheatingTempPrefactor_gRehSM_lt_541
    have hpre_nn := (reheatingTempPrefactor_pos gRehSM_pos).le
    have hΘp_nn : 0 ≤ (emaThetaOne C H_star H_END mχ mφ Mpl) ^ ((3 : ℝ) / 4) :=
      Real.rpow_nonneg hΘ_nn _
    calc reheatingTempPrefactor gRehSM *
          (emaThetaOne C H_star H_END mχ mφ Mpl) ^ ((3 : ℝ) / 4) * Real.sqrt (H_END * Mpl)
        < (0.541 : ℝ) * (6.00 * (10 : ℝ) ^ (-17 : ℝ)) * ((9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) := by
          gcongr
      _ < 5 * (10 : ℝ) ^ (-20 : ℝ) * Mpl := by nlinarith
  · have hratio_gt : (3.5 * (10 : ℝ) ^ (-8 : ℝ)) < mχ / Mpl := (lt_div_iff₀ hM).mpr hmχ_gt
    have hΘ_gt : (1.23 * (10 : ℝ) ^ (-24 : ℝ)) < emaThetaOne C H_star H_END mχ mφ Mpl := by
      rw [hΘ_eq mχ]
      have hpow5 : ((3.5 * (10 : ℝ) ^ (-8 : ℝ))) ^ 5 < (mχ / Mpl) ^ 5 :=
        pow_lt_pow_left₀ hratio_gt (by norm_num) (by norm_num)
      calc (1.23 * (10 : ℝ) ^ (-24 : ℝ))
          < (2.346 * (10 : ℝ) ^ (13 : ℕ)) * (3.5 * (10 : ℝ) ^ (-8 : ℝ)) ^ 5 := by norm_num
        _ < _ := mul_lt_mul'' hc_bounds.1 hpow5 (by positivity) (by positivity)
    have hΘ_pow : (1.16 * (10 : ℝ) ^ (-18 : ℝ)) <
        (emaThetaOne C H_star H_END mχ mφ Mpl) ^ ((3 : ℝ) / 4) := by
      have hnum : (1.16 * (10 : ℝ) ^ (-18 : ℝ)) < (1.23 * (10 : ℝ) ^ (-24 : ℝ)) ^ ((3 : ℝ) / 4) :=
        lt_rpow_div_of_pow_lt (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
      exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hΘ_gt (by norm_num))
    rw [reheatingTempMax_three_eq]
    have hpre := reheatingTempPrefactor_gRehSM_gt_54
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < (0.54 : ℝ) * (1.16 * (10 : ℝ) ^ (-18 : ℝ)) *
          ((9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) := by nlinarith
      _ < reheatingTempPrefactor gRehSM *
          (emaThetaOne C H_star H_END mχ mφ Mpl) ^ ((3 : ℝ) / 4) * Real.sqrt (H_END * Mpl) := by
          gcongr

/-- For `1 < n ≤ 2` in the Ema–Chung–Kolb model (`H_* = 4e-6 M_pl`, `H_END = 9e-7 M_pl`,
`0 < m_χ < 1e-7 M_pl`), `T_reh^max(n) < 1e-23 M_pl < 4e-21 M_pl` (below `10 MeV`). -/
theorem ema_le_two_lt_bound {Mpl mχ mφ n : ℝ} (hM : 0 < Mpl) (hmχ_pos : 0 < mχ)
    (hmχ_lt : mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl) (hn1 : 1 < n) (hn2 : n ≤ 2)
    (hmφ : mφ ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2 * Mpl ^ 2) :
    reheatingTempMax gRehSM
        (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) (4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) mχ mφ Mpl)
        (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl n <
      (10 : ℝ) ^ (-23 : ℝ) * Mpl := by
  set C := 2 * (10 : ℝ) ^ (-3 : ℝ)
  set H_star := 4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl
  set H_END := 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl
  set Θ₁ := emaThetaOne C H_star H_END mχ mφ Mpl
  have hΘ_eq := emaThetaOne_eq_normalized (C := C) (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := 9 * (10 : ℝ) ^ (-7 : ℝ))
    (cMphi := 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2) mχ hM rfl rfl hmφ
  have hratio_pos : 0 < mχ / Mpl := div_pos hmχ_pos hM
  have hratio_lt : mχ / Mpl < (10 : ℝ) ^ (-7 : ℝ) := (div_lt_iff₀ hM).mpr hmχ_lt
  have hΘ_pos : 0 < Θ₁ := by
    dsimp only [Θ₁]; rw [emaThetaOne_apply, show mφ ^ 4 = (mφ ^ 2) ^ 2 by ring, hmφ]; positivity
  have hc := (emaThetaOne_coeff_bounds (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := 9 * (10 : ℝ) ^ (-7 : ℝ)) (A := 0) (B := 2.348 * (10 : ℝ) ^ (13 : ℕ))
    (by positivity) (by norm_num) (by positivity) (by norm_num) (by norm_num)).2
  have hΘ_lt : Θ₁ < (2.348 * (10 : ℝ) ^ (-22 : ℝ)) := by
    dsimp only [Θ₁, C, H_star, H_END]; rw [hΘ_eq]
    have hp5 : (mχ / Mpl) ^ 5 < ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
      pow_lt_pow_left₀ hratio_lt hratio_pos.le (by norm_num)
    calc _ < (2.348 * (10 : ℝ) ^ (13 : ℕ)) * ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
            mul_lt_mul' hc.le hp5 (pow_nonneg hratio_pos.le 5) (by positivity)
      _ = 2.348 * (10 : ℝ) ^ (-22 : ℝ) := by norm_num
  have hHM_pos : 0 < H_END * Mpl := by dsimp only [H_END]; positivity
  refine (reheatingTempMax_le_two_of_le gRehSM_pos hΘ_pos (lt_trans hΘ_lt (by norm_num))
    hHM_pos hn1 hn2).trans_lt ?_
  rw [reheatingTempMax_apply, show (2 : ℝ) / (2 * (2 - 1)) = 1 by norm_num, Real.rpow_one]
  have hsqrtH : Real.sqrt (H_END * Mpl) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl :=
    sqrt_nine_eNeg7_hi hM
  have hpre := reheatingTempPrefactor_gRehSM_lt_541
  have hpre_nn := (reheatingTempPrefactor_pos gRehSM_pos).le
  calc reheatingTempPrefactor gRehSM * Θ₁ * Real.sqrt (H_END * Mpl)
      < (0.541 : ℝ) * (2.348 * (10 : ℝ) ^ (-22 : ℝ)) * ((9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) := by
        gcongr
    _ < (10 : ℝ) ^ (-23 : ℝ) * Mpl := by nlinarith

/-- Stiff-matter limit `n → ∞` bounds in Ema–Chung–Kolb (`H_* = 4e-6 M_pl`, `H_END = 1e-6 M_pl`):
`< 1e-14 M_pl` for `0 < m_χ < 1e-7 M_pl`, and `> 5e-22 M_pl` for `1.4e-10 M_pl ≤ m_χ`. -/
theorem ema_infty_bounds {Mpl mφ : ℝ} (hM : 0 < Mpl)
    (hmφ : mφ ^ 2 = 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2 * Mpl ^ 2) :
    (∀ mχ, 0 < mχ → mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl →
      reheatingTempMaxInfty gRehSM
        (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) (4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) mχ mφ Mpl)
        ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl < (10 : ℝ) ^ (-14 : ℝ) * Mpl) ∧
    (∀ mχ, (1.4 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl ≤ mχ →
      5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl <
        reheatingTempMaxInfty gRehSM
          (emaThetaOne (2 * (10 : ℝ) ^ (-3 : ℝ)) (4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl)
            ((10 : ℝ) ^ (-6 : ℝ) * Mpl) mχ mφ Mpl)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl) := by
  set C := 2 * (10 : ℝ) ^ (-3 : ℝ)
  set H_star := 4 * (10 : ℝ) ^ (-6 : ℝ) * Mpl
  set H_END := (10 : ℝ) ^ (-6 : ℝ) * Mpl
  have hc_bounds := emaThetaOne_coeff_bounds (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := (10 : ℝ) ^ (-6 : ℝ)) (A := 1.901 * (10 : ℝ) ^ (13 : ℕ))
    (B := 1.902 * (10 : ℝ) ^ (13 : ℕ)) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num)
  have hΘ_eq := fun mχ ↦ emaThetaOne_eq_normalized (C := C) (cHstar := 4 * (10 : ℝ) ^ (-6 : ℝ))
    (cHEND := (10 : ℝ) ^ (-6 : ℝ))
    (cMphi := 3 * Real.pi ^ 2 * (10 : ℝ) ^ (-9 : ℝ) * (1 - 0.96) ^ 2) mχ hM rfl rfl hmφ
  refine ⟨fun mχ hmχ_pos hmχ_lt ↦ ?_, fun mχ hmχ_ge ↦ ?_⟩
  · have hratio_pos : 0 < mχ / Mpl := div_pos hmχ_pos hM
    have hratio_lt : mχ / Mpl < (10 : ℝ) ^ (-7 : ℝ) := (div_lt_iff₀ hM).mpr hmχ_lt
    have hΘ_lt : emaThetaOne C H_star H_END mχ mφ Mpl < (1.902 * (10 : ℝ) ^ (-22 : ℝ)) := by
      rw [hΘ_eq mχ]
      have hp5 : (mχ / Mpl) ^ 5 < ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hratio_lt hratio_pos.le (by norm_num)
      calc _ < (1.902 * (10 : ℝ) ^ (13 : ℕ)) * ((10 : ℝ) ^ (-7 : ℝ)) ^ 5 :=
              mul_lt_mul' hc_bounds.2.le hp5 (pow_nonneg hratio_pos.le 5) (by positivity)
        _ = 1.902 * (10 : ℝ) ^ (-22 : ℝ) := by norm_num
    have hrad : emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl <
        (1.902 * (10 : ℝ) ^ (-28 : ℝ)) * Mpl ^ 2 := by
      dsimp only [H_END]
      calc _ < (1.902 * (10 : ℝ) ^ (-22 : ℝ)) * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by gcongr
        _ = 1.902 * (10 : ℝ) ^ (-28 : ℝ) * Mpl ^ 2 := by norm_num; ring
    have hsqrt : Real.sqrt (emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl) <
        (1.38 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl := by
      have hsq : (1.902 * (10 : ℝ) ^ (-28 : ℝ)) * Mpl ^ 2 <
          ((1.38 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl) ^ 2 := by
        have hnum : (1.902 * (10 : ℝ) ^ (-28 : ℝ)) < (1.38 * (10 : ℝ) ^ (-14 : ℝ)) ^ 2 := by
          norm_num
        nlinarith [sq_pos_of_pos hM]
      exact Real.sqrt_lt' (by positivity) |>.mpr (hrad.trans hsq)
    rw [reheatingTempMaxInfty_apply]
    have hpre := reheatingTempPrefactor_gRehSM_lt_541
    calc reheatingTempPrefactor gRehSM *
          Real.sqrt (emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl)
        < (0.541 : ℝ) * ((1.38 * (10 : ℝ) ^ (-14 : ℝ)) * Mpl) :=
          mul_lt_mul'' hpre hsqrt (reheatingTempPrefactor_pos gRehSM_pos).le (Real.sqrt_nonneg _)
      _ < (10 : ℝ) ^ (-14 : ℝ) * Mpl := by nlinarith
  · have hratio_ge : (1.4 * (10 : ℝ) ^ (-10 : ℝ)) ≤ mχ / Mpl := (le_div_iff₀ hM).mpr hmχ_ge
    have hΘ_gt : (1.02 * (10 : ℝ) ^ (-36 : ℝ)) < emaThetaOne C H_star H_END mχ mφ Mpl := by
      rw [hΘ_eq mχ]
      have hp5 : ((1.4 * (10 : ℝ) ^ (-10 : ℝ))) ^ 5 ≤ (mχ / Mpl) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hratio_ge 5
      calc (1.02 * (10 : ℝ) ^ (-36 : ℝ))
          < (1.901 * (10 : ℝ) ^ (13 : ℕ)) * (1.4 * (10 : ℝ) ^ (-10 : ℝ)) ^ 5 := by norm_num
        _ < _ := mul_lt_mul hc_bounds.1 hp5 (by positivity) (by positivity)
    have hrad : (1.02 * (10 : ℝ) ^ (-42 : ℝ)) * Mpl ^ 2 <
        emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl := by
      dsimp only [H_END]
      calc (1.02 * (10 : ℝ) ^ (-42 : ℝ)) * Mpl ^ 2
          = (1.02 * (10 : ℝ) ^ (-36 : ℝ)) * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by
            norm_num; ring
        _ < emaThetaOne C H_star H_END mχ mφ Mpl * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by gcongr
    have hsqrt : (1.009 * (10 : ℝ) ^ (-21 : ℝ)) * Mpl <
        Real.sqrt (emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl) := by
      have hsq : ((1.009 * (10 : ℝ) ^ (-21 : ℝ)) * Mpl) ^ 2 <
          (1.02 * (10 : ℝ) ^ (-42 : ℝ)) * Mpl ^ 2 := by
        have hnum : (1.009 * (10 : ℝ) ^ (-21 : ℝ)) ^ 2 < (1.02 * (10 : ℝ) ^ (-42 : ℝ)) := by
          norm_num
        nlinarith [sq_pos_of_pos hM]
      exact (Real.lt_sqrt (by positivity)).mpr (hsq.trans hrad)
    rw [reheatingTempMaxInfty_apply]
    have hpre := reheatingTempPrefactor_gRehSM_gt_54
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < (0.54 : ℝ) * ((1.009 * (10 : ℝ) ^ (-21 : ℝ)) * Mpl) := by nlinarith
      _ < reheatingTempPrefactor gRehSM *
          Real.sqrt (emaThetaOne C H_star H_END mχ mφ Mpl * H_END * Mpl) := by gcongr

end Papers.arxiv_2411_01671
