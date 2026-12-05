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

import Papers.arxiv_2411_01671.QuadraticAndEmaBounds
import Papers.arxiv_2411_01671.ReheatingFormulas
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kolb–Long Gravitational Reheating Bounds and Section IV.A Initial Conditions

Formalizes the Kolb–Long Eq. `(48)` gravitational reheating bounds (Section III.A) and the
end-of-inflation initial-velocity and `n = 3` numerical estimates (Section IV.A) of
`arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds in oscillating backgrounds"
by J. de Haro, L. Aresté Saló, and S. Pan), under standard Lean axioms.

## Main declarations

* Kolb–Long Eq. `(48)` (Section III.A):
  - `kolbLongEnergyDensity`, `kolbLongThetaOne`, `kolbLongThetaOne_eq_ratio`,
  - `kolbLong_reheatingTempMax_eq`, `kolbLong_reheatingTempMax_lt_numerical`,
  - `kolbLong_n3_bounds`, `kolbLong_le_two_lt_bound`, `kolbLong_infty_bounds`.
* End-of-inflation initial conditions and `n = 3` estimate (Section IV.A):
  - `endOfInflation_velocity_and_hubble`, `numerical_n3_thetaOne_eq`,
  - `numerical_n3_reheatingTempMax_eq`, `numerical_n3_reheatingTempMax_bounds`.

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Section III.A
  (`main.tex:543-615`) and Section IV.A (`main.tex:932-1012`).
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Private Rational-Power Helpers -/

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

/-! ### Kolb–Long Energy Density and Bounds (Eq. 48) -/

/-- Kolb–Long produced particle energy density
`⟨ρ(t)⟩ = H_END ^ 2 * m_χ ^ 2 / (16 * π ^ 2) * (a_END / a(t)) ^ 3` (Eq. 48). -/
@[expose] noncomputable def kolbLongEnergyDensity (H_END mχ a_END a_t : ℝ) : ℝ :=
  H_END ^ 2 * mχ ^ 2 / (16 * Real.pi ^ 2) * (a_END / a_t) ^ 3

/-- Function-level unfolding of `kolbLongEnergyDensity`. -/
lemma kolbLongEnergyDensity_def :
    kolbLongEnergyDensity = fun H_END mχ a_END a_t ↦
      H_END ^ 2 * mχ ^ 2 / (16 * Real.pi ^ 2) * (a_END / a_t) ^ 3 := rfl

/-- Pointwise evaluation of `kolbLongEnergyDensity`. -/
@[simp, grind =]
lemma kolbLongEnergyDensity_apply (H_END mχ a_END a_t : ℝ) :
    kolbLongEnergyDensity H_END mχ a_END a_t =
      H_END ^ 2 * mχ ^ 2 / (16 * Real.pi ^ 2) * (a_END / a_t) ^ 3 := rfl

/-- Kolb–Long dimensionless fraction `Θ₁ = m_χ ^ 2 / (48 * π ^ 2 * M_pl ^ 2)`. -/
@[expose] noncomputable def kolbLongThetaOne (mχ Mpl : ℝ) : ℝ :=
  mχ ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2)

/-- Function-level unfolding of `kolbLongThetaOne`. -/
lemma kolbLongThetaOne_def :
    kolbLongThetaOne = fun mχ Mpl ↦ mχ ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2) := rfl

/-- Pointwise evaluation of `kolbLongThetaOne`. -/
@[simp, grind =]
lemma kolbLongThetaOne_apply (mχ Mpl : ℝ) :
    kolbLongThetaOne mχ Mpl = mχ ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2) := rfl

private lemma kolbLongThetaOne_lt_of_lt {Mpl mχ B : ℝ} (hM : 0 < Mpl) (hmχ_nn : 0 ≤ mχ)
    (hmχ : mχ < B * Mpl) :
    kolbLongThetaOne mχ Mpl < B ^ 2 / (48 * (3.1415 : ℝ) ^ 2) := by
  rw [kolbLongThetaOne_apply]
  have hm2 : mχ ^ 2 < (B * Mpl) ^ 2 := pow_lt_pow_left₀ hmχ hmχ_nn (by norm_num)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hden : 48 * (3.1415 : ℝ) ^ 2 * Mpl ^ 2 < 48 * Real.pi ^ 2 * Mpl ^ 2 := by
    have hsq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hM]
  calc mχ ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2)
      < (B * Mpl) ^ 2 / (48 * (3.1415 : ℝ) ^ 2 * Mpl ^ 2) :=
        div_lt_div₀ hm2 hden.le (by positivity) (by positivity)
    _ = B ^ 2 / (48 * (3.1415 : ℝ) ^ 2) := by field_simp [hM.ne']

private lemma kolbLongThetaOne_gt_of_le {Mpl mχ B : ℝ} (hM : 0 < Mpl) (hB : 0 < B)
    (hmχ : B * Mpl ≤ mχ) :
    B ^ 2 / (48 * (3.1416 : ℝ) ^ 2) < kolbLongThetaOne mχ Mpl := by
  rw [kolbLongThetaOne_apply]
  have hm2 : (B * Mpl) ^ 2 ≤ mχ ^ 2 := pow_le_pow_left₀ (by positivity) hmχ 2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hden : 48 * Real.pi ^ 2 * Mpl ^ 2 < 48 * (3.1416 : ℝ) ^ 2 * Mpl ^ 2 := by
    have hsq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith [sq_pos_of_pos hM]
  calc B ^ 2 / (48 * (3.1416 : ℝ) ^ 2)
      = (B * Mpl) ^ 2 / (48 * (3.1416 : ℝ) ^ 2 * Mpl ^ 2) := by field_simp [hM.ne']
    _ < (B * Mpl) ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hden
    _ ≤ mχ ^ 2 / (48 * Real.pi ^ 2 * Mpl ^ 2) :=
        div_le_div_of_nonneg_right hm2 (by positivity)

/-- Exact identification `kolbLongEnergyDensity ... a_END / (3 * H_END ^ 2 * M_pl ^ 2) =
kolbLongThetaOne mχ M_pl`. -/
theorem kolbLongThetaOne_eq_ratio {H_END mχ a_END Mpl : ℝ}
    (ha : a_END ≠ 0) (hHE : H_END ≠ 0) :
    kolbLongEnergyDensity H_END mχ a_END a_END / (3 * H_END ^ 2 * Mpl ^ 2) =
      kolbLongThetaOne mχ Mpl := by
  rw [kolbLongEnergyDensity_apply, kolbLongThetaOne_apply]
  field_simp [ha, hHE]
  ring

/-- Exact Kolb–Long maximum reheating temperature formula:
`T_reh^max(n) = (90 / (π² g_reh))^(1/4) * (m_χ / (4 √3 π M_pl))^(n / (n - 1)) * √(H_END M_pl)`.
-/
theorem kolbLong_reheatingTempMax_eq {gReh mχ H_END Mpl n : ℝ}
    (hm : 0 ≤ mχ) (hM : 0 < Mpl) :
    reheatingTempMax gReh (kolbLongThetaOne mχ Mpl) H_END Mpl n =
      reheatingTempPrefactor gReh *
        (mχ / (4 * Real.sqrt 3 * Real.pi * Mpl)) ^ (n / (n - 1)) *
        Real.sqrt (H_END * Mpl) := by
  have hbase_nn : 0 ≤ mχ / (4 * Real.sqrt 3 * Real.pi * Mpl) := by positivity
  have hsq : kolbLongThetaOne mχ Mpl = (mχ / (4 * Real.sqrt 3 * Real.pi * Mpl)) ^ 2 := by
    rw [kolbLongThetaOne_apply, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [reheatingTempMax_apply, hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]
  have hexp : ((2 : ℕ) : ℝ) * (n / (2 * (n - 1))) = n / (n - 1) := by
    push_cast
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  rw [hexp]

/-- Stiff-matter limit `n → ∞` bounds in Kolb–Long (`H_END = 1e-6 M_pl`): `< 2.5e-12 M_pl` for
`0 < m_χ < 1e-7 M_pl`, and `> 5e-22 M_pl` for `2.2e-17 M_pl ≤ m_χ`. -/
theorem kolbLong_infty_bounds {Mpl : ℝ} (hM : 0 < Mpl) :
    (∀ mχ, 0 < mχ → mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl →
      reheatingTempMaxInfty gRehSM (kolbLongThetaOne mχ Mpl) ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl <
        (2.5 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl) ∧
    (∀ mχ, (2.2 * (10 : ℝ) ^ (-17 : ℝ)) * Mpl ≤ mχ →
      5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl <
        reheatingTempMaxInfty gRehSM (kolbLongThetaOne mχ Mpl)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl) := by
  set H_END := (10 : ℝ) ^ (-6 : ℝ) * Mpl
  refine ⟨fun mχ hmχ_pos hmχ_lt ↦ ?_, fun mχ hmχ_ge ↦ ?_⟩
  · have hΘ_lt : kolbLongThetaOne mχ Mpl < (2.112 * (10 : ℝ) ^ (-17 : ℝ)) :=
      (kolbLongThetaOne_lt_of_lt hM hmχ_pos.le hmχ_lt).trans (by norm_num)
    have hrad : kolbLongThetaOne mχ Mpl * H_END * Mpl <
        (2.112 * (10 : ℝ) ^ (-23 : ℝ)) * Mpl ^ 2 := by
      dsimp only [H_END]
      calc _ < (2.112 * (10 : ℝ) ^ (-17 : ℝ)) * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by gcongr
        _ = 2.112 * (10 : ℝ) ^ (-23 : ℝ) * Mpl ^ 2 := by norm_num; ring
    have hsqrt : Real.sqrt (kolbLongThetaOne mχ Mpl * H_END * Mpl) <
        (4.596 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl := by
      have hsq : (2.112 * (10 : ℝ) ^ (-23 : ℝ)) * Mpl ^ 2 <
          ((4.596 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl) ^ 2 := by
        have hnum : (2.112 * (10 : ℝ) ^ (-23 : ℝ)) < (4.596 * (10 : ℝ) ^ (-12 : ℝ)) ^ 2 := by
          norm_num
        nlinarith [sq_pos_of_pos hM]
      exact Real.sqrt_lt' (by positivity) |>.mpr (hrad.trans hsq)
    rw [reheatingTempMaxInfty_apply]
    have hpre := reheatingTempPrefactor_gRehSM_lt_541
    calc reheatingTempPrefactor gRehSM * Real.sqrt (kolbLongThetaOne mχ Mpl * H_END * Mpl)
        < (0.541 : ℝ) * ((4.596 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl) :=
          mul_lt_mul'' hpre hsqrt (reheatingTempPrefactor_pos gRehSM_pos).le (Real.sqrt_nonneg _)
      _ < (2.5 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl := by nlinarith
  · have hΘ_gt : (1.02 * (10 : ℝ) ^ (-36 : ℝ)) < kolbLongThetaOne mχ Mpl :=
      lt_trans (by norm_num) (kolbLongThetaOne_gt_of_le hM (by positivity) hmχ_ge)
    have hrad : (1.02 * (10 : ℝ) ^ (-42 : ℝ)) * Mpl ^ 2 <
        kolbLongThetaOne mχ Mpl * H_END * Mpl := by
      dsimp only [H_END]
      calc (1.02 * (10 : ℝ) ^ (-42 : ℝ)) * Mpl ^ 2
          = (1.02 * (10 : ℝ) ^ (-36 : ℝ)) * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by
            norm_num; ring
        _ < kolbLongThetaOne mχ Mpl * ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by gcongr
    have hsqrt : (1.009 * (10 : ℝ) ^ (-21 : ℝ)) * Mpl <
        Real.sqrt (kolbLongThetaOne mχ Mpl * H_END * Mpl) := by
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
          Real.sqrt (kolbLongThetaOne mχ Mpl * H_END * Mpl) := by gcongr

/-- Kolb–Long numerical upper bound for `n > 1`, `H_END = 1e-6 M_pl`, `0 < m_χ < 1e-7 M_pl`:
`T_reh^max(n) < 2.5e-12 M_pl < 5e-10 M_pl` (exact `≈ 2.484e-12 M_pl`, avoiding the gravitino
problem). -/
theorem kolbLong_reheatingTempMax_lt_numerical {Mpl mχ n : ℝ}
    (hM : 0 < Mpl) (hmχ_pos : 0 < mχ) (hmχ_lt : mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl) (hn : 1 < n) :
    reheatingTempMax gRehSM (kolbLongThetaOne mχ Mpl) ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl n <
      (2.5 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl := by
  have hΘ_pos : 0 < kolbLongThetaOne mχ Mpl := by rw [kolbLongThetaOne_apply]; positivity
  have hΘ_lt : kolbLongThetaOne mχ Mpl < (2.112 * (10 : ℝ) ^ (-17 : ℝ)) :=
    (kolbLongThetaOne_lt_of_lt hM hmχ_pos.le hmχ_lt).trans (by norm_num)
  have hΘ_lt_one : kolbLongThetaOne mχ Mpl < 1 := lt_trans hΘ_lt (by norm_num)
  have hHM_pos : 0 < ((10 : ℝ) ^ (-6 : ℝ) * Mpl) * Mpl := by positivity
  exact (reheatingTempMax_lt_reheatingTempMaxInfty gRehSM_pos hΘ_pos hΘ_lt_one hHM_pos hn).trans
    ((kolbLong_infty_bounds hM).1 mχ hmχ_pos hmχ_lt)

/-- `n = 3` bounds in the Kolb–Long model (`H_END = 9e-7 M_pl`): upper bound `< 2e-16 M_pl` for
`0 < m_χ < 1e-7 M_pl`, and BBN lower bound `> 5e-22 M_pl` for `3e-11 M_pl < m_χ`. -/
theorem kolbLong_n3_bounds {Mpl : ℝ} (hM : 0 < Mpl) :
    (∀ mχ, 0 < mχ → mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl →
      reheatingTempMax gRehSM (kolbLongThetaOne mχ Mpl) (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3 <
        2 * (10 : ℝ) ^ (-16 : ℝ) * Mpl) ∧
    (∀ mχ, (3 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl < mχ →
      5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl <
        reheatingTempMax gRehSM (kolbLongThetaOne mχ Mpl)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3) := by
  set H_END := 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl
  have hsqrtH_lo : (9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl < Real.sqrt (H_END * Mpl) := by
    have hsq : ((9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) ^ 2 < H_END * Mpl := by
      dsimp only [H_END]
      have hnum : (9.486 * (10 : ℝ) ^ (-4 : ℝ)) ^ 2 < 9 * (10 : ℝ) ^ (-7 : ℝ) := by norm_num
      nlinarith [sq_pos_of_pos hM]
    exact (Real.lt_sqrt (by positivity)).mpr hsq
  have hsqrtH_hi : Real.sqrt (H_END * Mpl) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl := by
    have hsq : H_END * Mpl < ((9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) ^ 2 := by
      dsimp only [H_END]
      have hnum : 9 * (10 : ℝ) ^ (-7 : ℝ) < (9.487 * (10 : ℝ) ^ (-4 : ℝ)) ^ 2 := by norm_num
      nlinarith [sq_pos_of_pos hM]
    exact Real.sqrt_lt' (by positivity) |>.mpr hsq
  refine ⟨fun mχ hmχ_pos hmχ_lt ↦ ?_, fun mχ hmχ_gt ↦ ?_⟩
  · have hΘ_lt : kolbLongThetaOne mχ Mpl < (2.112 * (10 : ℝ) ^ (-17 : ℝ)) :=
      (kolbLongThetaOne_lt_of_lt hM hmχ_pos.le hmχ_lt).trans (by norm_num)
    have hΘ_pow : (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) <
        (3.12 * (10 : ℝ) ^ (-13 : ℝ)) := by
      have hrpow : (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) <
          (2.112 * (10 : ℝ) ^ (-17 : ℝ)) ^ ((3 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by rw [kolbLongThetaOne_apply]; positivity) hΘ_lt (by norm_num)
      have hnum : (2.112 * (10 : ℝ) ^ (-17 : ℝ)) ^ ((3 : ℝ) / 4) <
          (3.12 * (10 : ℝ) ^ (-13 : ℝ)) :=
        rpow_div_lt_of_pow_lt (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      exact hrpow.trans hnum
    rw [reheatingTempMax_three_eq]
    have hpre := reheatingTempPrefactor_gRehSM_lt_541
    have hpre_nn := (reheatingTempPrefactor_pos gRehSM_pos).le
    have hΘp_nn : 0 ≤ (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) :=
      Real.rpow_nonneg (by rw [kolbLongThetaOne_apply]; positivity) _
    calc reheatingTempPrefactor gRehSM * (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) *
          Real.sqrt (H_END * Mpl)
        < (0.541 : ℝ) * (3.12 * (10 : ℝ) ^ (-13 : ℝ)) *
          ((9.487 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) := by gcongr
      _ < 2 * (10 : ℝ) ^ (-16 : ℝ) * Mpl := by nlinarith
  · have hΘ_gt : (1.89 * (10 : ℝ) ^ (-24 : ℝ)) < kolbLongThetaOne mχ Mpl :=
      lt_trans (by norm_num) (kolbLongThetaOne_gt_of_le hM (by positivity) hmχ_gt.le)
    have hΘ_pow : (1.61 * (10 : ℝ) ^ (-18 : ℝ)) < (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) := by
      have hnum : (1.61 * (10 : ℝ) ^ (-18 : ℝ)) < (1.89 * (10 : ℝ) ^ (-24 : ℝ)) ^ ((3 : ℝ) / 4) :=
        lt_rpow_div_of_pow_lt (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
      exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hΘ_gt (by norm_num))
    rw [reheatingTempMax_three_eq]
    have hpre := reheatingTempPrefactor_gRehSM_gt_54
    calc 5 * (10 : ℝ) ^ (-22 : ℝ) * Mpl
        < (0.54 : ℝ) * (1.61 * (10 : ℝ) ^ (-18 : ℝ)) * ((9.486 * (10 : ℝ) ^ (-4 : ℝ)) * Mpl) := by
          nlinarith
      _ < reheatingTempPrefactor gRehSM * (kolbLongThetaOne mχ Mpl) ^ ((3 : ℝ) / 4) *
          Real.sqrt (H_END * Mpl) := by gcongr

/-- For `1 < n ≤ 2` in the Kolb–Long model (`H_END = 1e-6 M_pl`):
`T_reh^max(n) < 1.2e-20 M_pl` for `0 < m_χ < 1e-7 M_pl`, and `< 4e-21 M_pl` (`~ 10 MeV`) for
`0 < m_χ < 5e-8 M_pl`. -/
theorem kolbLong_le_two_lt_bound {Mpl mχ n : ℝ} (hM : 0 < Mpl) (hmχ_pos : 0 < mχ)
    (hmχ_lt : mχ < (10 : ℝ) ^ (-7 : ℝ) * Mpl) (hn1 : 1 < n) (hn2 : n ≤ 2) :
    reheatingTempMax gRehSM (kolbLongThetaOne mχ Mpl) ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl n <
        (1.2 * (10 : ℝ) ^ (-20 : ℝ)) * Mpl ∧
      (mχ < (5 * (10 : ℝ) ^ (-8 : ℝ)) * Mpl →
        reheatingTempMax gRehSM (kolbLongThetaOne mχ Mpl) ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl n <
          4 * (10 : ℝ) ^ (-21 : ℝ) * Mpl) := by
  set H_END := (10 : ℝ) ^ (-6 : ℝ) * Mpl
  set Θ₁ := kolbLongThetaOne mχ Mpl
  have hΘ_pos : 0 < Θ₁ := by dsimp only [Θ₁]; rw [kolbLongThetaOne_apply]; positivity
  have hΘ_lt1 : Θ₁ < (2.112 * (10 : ℝ) ^ (-17 : ℝ)) :=
    (kolbLongThetaOne_lt_of_lt hM hmχ_pos.le hmχ_lt).trans (by norm_num)
  have hHM_pos : 0 < H_END * Mpl := by dsimp only [H_END]; positivity
  have hle2 := reheatingTempMax_le_two_of_le gRehSM_pos hΘ_pos (lt_trans hΘ_lt1 (by norm_num))
    hHM_pos hn1 hn2
  have h2_eq : reheatingTempMax gRehSM Θ₁ H_END Mpl 2 =
      reheatingTempPrefactor gRehSM * Θ₁ * ((10 : ℝ) ^ (-3 : ℝ) * Mpl) := by
    rw [reheatingTempMax_apply, show (2 : ℝ) / (2 * (2 - 1)) = 1 by norm_num, Real.rpow_one]
    have hsqrt : Real.sqrt (H_END * Mpl) = (10 : ℝ) ^ (-3 : ℝ) * Mpl := by
      dsimp only [H_END]
      rw [show (10 : ℝ) ^ (-6 : ℝ) * Mpl * Mpl = ((10 : ℝ) ^ (-3 : ℝ) * Mpl) ^ 2 by norm_num; ring,
        Real.sqrt_sq (by positivity)]
    rw [hsqrt]
  have hpre := reheatingTempPrefactor_gRehSM_lt_541
  have hpre_nn := (reheatingTempPrefactor_pos gRehSM_pos).le
  refine ⟨?_, fun hm5 ↦ ?_⟩
  · refine hle2.trans_lt ?_
    rw [h2_eq]
    calc reheatingTempPrefactor gRehSM * Θ₁ * ((10 : ℝ) ^ (-3 : ℝ) * Mpl)
        < (0.541 : ℝ) * (2.112 * (10 : ℝ) ^ (-17 : ℝ)) * ((10 : ℝ) ^ (-3 : ℝ) * Mpl) := by gcongr
      _ < (1.2 * (10 : ℝ) ^ (-20 : ℝ)) * Mpl := by nlinarith
  · have hΘ_lt5 : Θ₁ < (5.28 * (10 : ℝ) ^ (-18 : ℝ)) :=
      (kolbLongThetaOne_lt_of_lt hM hmχ_pos.le hm5).trans (by norm_num)
    refine hle2.trans_lt ?_
    rw [h2_eq]
    calc reheatingTempPrefactor gRehSM * Θ₁ * ((10 : ℝ) ^ (-3 : ℝ) * Mpl)
        < (0.541 : ℝ) * (5.28 * (10 : ℝ) ^ (-18 : ℝ)) * ((10 : ℝ) ^ (-3 : ℝ) * Mpl) := by gcongr
      _ < 4 * (10 : ℝ) ^ (-21 : ℝ) * Mpl := by nlinarith

/-! ### Section IV.A: End-of-Inflation Initial Velocity and `n = 3` Estimate -/

/-- End-of-inflation kinetic/potential equipartition (`ε = 1` gives `ρ_END = (3/2) V_END`):
`φ̇² = V_END`, `H_END = √(V_END / (2 M_pl²))`, and `|φ̇| = √2 H_END M_pl`. -/
theorem endOfInflation_velocity_and_hubble {ρ_END φdot V_END H_END Mpl : ℝ}
    (hH_nn : 0 ≤ H_END) (hM : 0 < Mpl)
    (hρ : ρ_END = φdot ^ 2 / 2 + V_END) (hEOS : ρ_END = (3 / 2 : ℝ) * V_END)
    (hH : H_END ^ 2 = ρ_END / (3 * Mpl ^ 2)) :
    φdot ^ 2 = V_END ∧ H_END = Real.sqrt (V_END / (2 * Mpl ^ 2)) ∧
      |φdot| = Real.sqrt 2 * H_END * Mpl := by
  have hφ : φdot ^ 2 = V_END := by linarith
  have hH_sq : H_END ^ 2 = V_END / (2 * Mpl ^ 2) := by
    rw [hH, hEOS]; ring
  have hH_eq : H_END = Real.sqrt (V_END / (2 * Mpl ^ 2)) := by
    rw [← hH_sq, Real.sqrt_sq hH_nn]
  have habs : |φdot| = Real.sqrt 2 * H_END * Mpl := by
    have hsq : |φdot| ^ 2 = (Real.sqrt 2 * H_END * Mpl) ^ 2 := by
      rw [sq_abs, hφ, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hH_sq]
      field_simp [hM.ne']
    rw [← Real.sqrt_sq (abs_nonneg φdot), hsq, Real.sqrt_sq (by positivity)]
  exact ⟨hφ, hH_eq, habs⟩

/-- Numerical `n = 3` ratio `Θ₁ = 10⁻³ (m_χ / M_pl)² = 10⁻⁷ (H_END / M_pl)²` when
`⟨ρ_END⟩ = 3 × 10⁻³ H_END² m_χ²` and `m_χ = 10⁻² H_END`. -/
theorem numerical_n3_thetaOne_eq {ρ_prod ρ_B H_END mχ Mpl : ℝ}
    (hH : H_END ≠ 0) (hM : Mpl ≠ 0)
    (hprod : ρ_prod = 3 * (10 : ℝ) ^ (-3 : ℝ) * H_END ^ 2 * mχ ^ 2)
    (hB : ρ_B = 3 * H_END ^ 2 * Mpl ^ 2) (hmχ : mχ = (10 : ℝ) ^ (-2 : ℝ) * H_END) :
    ρ_prod / ρ_B = (10 : ℝ) ^ (-3 : ℝ) * (mχ / Mpl) ^ 2 ∧
      ρ_prod / ρ_B = (10 : ℝ) ^ (-7 : ℝ) * (H_END / Mpl) ^ 2 := by
  have h1 : ρ_prod / ρ_B = (10 : ℝ) ^ (-3 : ℝ) * (mχ / Mpl) ^ 2 := by
    rw [hprod, hB]; field_simp [hH, hM]
  have h2 : ρ_prod / ρ_B = (10 : ℝ) ^ (-7 : ℝ) * (H_END / Mpl) ^ 2 := by
    rw [h1, hmχ]; norm_num; ring
  exact ⟨h1, h2⟩

/-- Closed-form `n = 3` temperature
`reheatingTempMax gReh (10⁻⁷ (H_END / M_pl)²) H_END M_pl 3 =
reheatingTempPrefactor gReh * 10^(-21/4) * (H_END / M_pl)^2 * M_pl`. -/
theorem numerical_n3_reheatingTempMax_eq {gReh H_END Mpl : ℝ} (hH : 0 ≤ H_END) (hM : 0 < Mpl) :
    reheatingTempMax gReh ((10 : ℝ) ^ (-7 : ℝ) * (H_END / Mpl) ^ 2) H_END Mpl 3 =
      reheatingTempPrefactor gReh * (10 : ℝ) ^ (-(21 : ℝ) / 4) * (H_END / Mpl) ^ 2 * Mpl := by
  have hratio_nn : 0 ≤ H_END / Mpl := div_nonneg hH hM.le
  rw [reheatingTempMax_three_eq]
  conv_lhs =>
    rw [Real.mul_rpow (by positivity) (sq_nonneg _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
      show (-7 : ℝ) * ((3 : ℝ) / 4) = -(21 : ℝ) / 4 by norm_num,
      ← Real.rpow_natCast (H_END / Mpl) 2, ← Real.rpow_mul hratio_nn,
      show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 4) = 3 / 2 by norm_num,
      show H_END * Mpl = (H_END / Mpl) * Mpl ^ 2 by field_simp [hM.ne'],
      Real.sqrt_mul hratio_nn, Real.sqrt_sq hM.le, Real.sqrt_eq_rpow]
  calc reheatingTempPrefactor gReh *
        ((10 : ℝ) ^ (-(21 : ℝ) / 4) * (H_END / Mpl) ^ ((3 : ℝ) / 2)) *
        ((H_END / Mpl) ^ ((1 : ℝ) / 2) * Mpl)
      = reheatingTempPrefactor gReh * (10 : ℝ) ^ (-(21 : ℝ) / 4) *
          ((H_END / Mpl) ^ ((3 : ℝ) / 2) * (H_END / Mpl) ^ ((1 : ℝ) / 2)) * Mpl := by ring
    _ = reheatingTempPrefactor gReh * (10 : ℝ) ^ (-(21 : ℝ) / 4) * (H_END / Mpl) ^ 2 * Mpl := by
        rcases eq_or_lt_of_le hratio_nn with hr0 | hr_pos
        · rw [← hr0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
            zero_pow (by norm_num), mul_zero]
        · rw [← Real.rpow_add hr_pos, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]

/-- Numerical bracket at `H_END = 9e-7 M_pl`:
`2e-18 M_pl < T_reh^max(3) < 3e-18 M_pl` (exact `≈ 2.46e-18 M_pl`, matching `main.tex:1011`). -/
theorem numerical_n3_reheatingTempMax_bounds {Mpl : ℝ} (hM : 0 < Mpl) :
    (2 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl <
        reheatingTempMax gRehSM ((10 : ℝ) ^ (-7 : ℝ) * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3 ∧
      reheatingTempMax gRehSM ((10 : ℝ) ^ (-7 : ℝ) * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
          (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3 <
        (3 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl := by
  have heq : reheatingTempMax gRehSM ((10 : ℝ) ^ (-7 : ℝ) * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
      (9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 3 =
      reheatingTempPrefactor gRehSM * (10 : ℝ) ^ (-(21 : ℝ) / 4) *
        (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2 * Mpl := by
    have h := numerical_n3_reheatingTempMax_eq (gReh := gRehSM)
      (H_END := 9 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) (by positivity) hM
    simpa [mul_div_cancel_right₀ _ hM.ne'] using h
  have hpow_lo : (5.623 * (10 : ℝ) ^ (-6 : ℝ)) < (10 : ℝ) ^ (-(21 : ℝ) / 4) := by
    rw [show (-(21 : ℝ) / 4) = -((21 : ℝ) / 4) by norm_num,
      Real.rpow_neg (by norm_num) ((21 : ℝ) / 4),
      lt_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)]
    exact rpow_div_lt_of_pow_lt (p := 21) (q := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hpow_hi : (10 : ℝ) ^ (-(21 : ℝ) / 4) < (5.624 * (10 : ℝ) ^ (-6 : ℝ)) := by
    rw [show (-(21 : ℝ) / 4) = -((21 : ℝ) / 4) by norm_num,
      Real.rpow_neg (by norm_num) ((21 : ℝ) / 4),
      inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)]
    exact lt_rpow_div_of_pow_lt (p := 21) (q := 4) (by norm_num) (by norm_num) (by norm_num)
  have hpre_lo := reheatingTempPrefactor_gRehSM_gt_54
  have hpre_hi := reheatingTempPrefactor_gRehSM_lt_541
  rw [heq]
  refine ⟨?_, ?_⟩
  · calc (2 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl
        < (0.54 : ℝ) * (5.623 * (10 : ℝ) ^ (-6 : ℝ)) * (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2 * Mpl := by
          nlinarith
      _ < _ := by gcongr
  · calc _ < (0.541 : ℝ) * (5.624 * (10 : ℝ) ^ (-6 : ℝ)) *
          (9 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2 * Mpl := by gcongr
      _ < (3 * (10 : ℝ) ^ (-18 : ℝ)) * Mpl := by nlinarith

end Papers.arxiv_2411_01671
