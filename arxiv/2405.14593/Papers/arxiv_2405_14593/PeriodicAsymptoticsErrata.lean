module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.PeriodicAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata for First-Order Periodic Angle Expansion

Formal counterexample showing that the literal printed numerator polynomials
`5 - 12\sigma - 12\sigma^2` and `1 - 12\sigma - 12\sigma^2` in `\eqref{defhata1c1d1}`
(`Averaged.tex` L988–992, caused by the sign flip before `\delta a_1` at L2987) violate the
`O(\delta^2)` error bound of Proposition `\ref{prop:firstaproximation_periodic}` for the fast-angle
coordinate `h(t)` at `\Gamma_0 = 0`, `s = \pi / (2 |\hat{a}_0(0; \delta)|)`.

## Main declarations

* `hatD1Paper`, `hatD2Paper`: literal printed coefficients from `\eqref{defhata1c1d1}`
  (`Averaged.tex` L988–992).
* `erratum_prop_firstaproximation_hatD_paper`: genuine-carrier counterexample showing an
  `O(\delta)` discrepancy between `orbitH` and the printed formula at `\Gamma_0 = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Set

/-- Literal printed first-harmonic angle coefficient `\hat{d}_1(\sigma; \delta)` in
`\eqref{defhata1c1d1}` (`Averaged.tex` L988–992). -/
noncomputable def hatD1Paper (s d : ℝ) : ℝ :=
  U2_10 * (5 - 12 * s - 12 * s ^ 2) /
    (3 * hatA0 s d * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)))

/-- Literal printed second-harmonic angle coefficient `\hat{d}_2(\sigma; \delta)` in
`\eqref{defhata1c1d1}` (`Averaged.tex` L988–992). -/
noncomputable def hatD2Paper (s d : ℝ) : ℝ :=
  U2_20 * (1 - 12 * s - 12 * s ^ 2) / (24 * hatA0 s d * (1 + 2 * s))

/-- Genuine-carrier counterexample showing that replacing `hatD1`/`hatD2` by the literal
coefficients `hatD1Paper`/`hatD2Paper` from `\eqref{defhata1c1d1}` breaks the `O(\delta^2)`
angle estimate of Proposition `\ref{prop:firstaproximation_periodic}` at `\Gamma_0 = 0`,
`L = LOfDelta \delta`, and `s = \pi / (2 |\hat{a}_0(0; \delta)|)`: the error is `\Theta(\delta)`
for arbitrarily small `\delta \in (0, \delta_{\max}]`. -/
theorem erratum_prop_firstaproximation_hatD_paper :
    ∀ Cstar : ℝ, ∃ L ∈ Set.Ioc 0 LMax,
      calHCP L 0 0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
      ∃ t ∈ Set.Icc 0 (orbitPeriod L (calHCP L 0 0 0 0)),
        let E := calHCP L 0 0 0 0
        let s := (3 * rho0 / (4 * L ^ 7)) * t
        let d := delta L
        let h1Paper := hatA0Deriv d * hatC0 0 d * s +
          hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
          hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)
        Cstar * d ^ 2 < |orbitH L E t - (hatH0Approx 0 s d + d * h1Paper)| := by
  intro Cstar
  have hU1 := U2_10_pos; have hU0 := U2_00_pos
  have hgap : (1 / 4 : ℝ) < |hatD1Paper 0 0 - hatD1 0 0| := by
    rw [hatD1Paper, hatD1_def, hatA0_def]
    have hsq3 : Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) = Real.sqrt 3 := by norm_num
    rw [hsq3]
    have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3 : Real.sqrt 3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hdiv : U2_10 * (5 - 12 * (0 : ℝ) - 12 * 0 ^ 2) /
        (3 * (-(1 + 2 * 0) * (1 + 0 * U2_00 / 2)) * Real.sqrt 3) -
        U2_10 * (1 + 2 * 0) ^ 2 /
        (3 * (-(1 + 2 * 0) * (1 + 0 * U2_00 / 2)) * Real.sqrt 3) =
        -(4 * U2_10) / (3 * Real.sqrt 3) := by
      field_simp [hsq.ne']; ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
      lt_div_iff₀ (by positivity), U2_10_def]
    linarith
  let d : ℝ := min (deltaMax / 2) (1 / (8 * (|Cstar| + 64000 + 4)))
  have hd_pos : 0 < d :=
    lt_min (half_pos deltaMax_pos) (by positivity)
  have hd_le : d ≤ deltaMax := (min_le_left _ _).trans (half_le_self deltaMax_pos.le)
  have hL_mem : LOfDelta d ∈ Set.Ioc 0 LMax := LOfDelta_mem hd_pos hd_le
  set L := LOfDelta d
  have hL_pos : 0 < L := hL_mem.1
  have hd_eq : delta L = d := delta_LOfDelta hd_pos.le
  have hEhat : hatHCPCirc 0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) :=
    ⟨(hatEMin_lt_hatEMax ⟨hd_pos.le, hd_le⟩).le, (hatEMax_def d).ge⟩
  have hE_eq : calHCP L 0 0 0 0 = (rho0 / (16 * L ^ 6)) * hatHCPCirc 0 0 d := by
    have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := 0) (h := 0) hL_pos
    simpa [zero_div, mul_zero, hd_eq] using h1
  have hk : 0 ≤ rho0 / (16 * L ^ 6) := by positivity [rho0_pos]
  have hE : calHCP L 0 0 0 0 ∈ Set.Icc (EMin L) (EMax L) := by
    rw [hE_eq, EMin_eq hL_pos, EMax_eq hL_pos, hd_eq]
    exact ⟨mul_le_mul_of_nonneg_left hEhat.1 hk, mul_le_mul_of_nonneg_left hEhat.2 hk⟩
  have ha0_neg : hatA0 0 d ≤ -1 := by
    simpa using hatA0_neg le_rfl hd_pos.le
  have ha0_bounds : -(1.1 : ℝ) ≤ hatA0 0 d ∧ hatA0 0 d ≤ -1 := by
    have hd_lt : d < 0.12 := lt_of_le_of_lt hd_le (deltaMax_bounds.2.trans (by norm_num))
    rw [hatA0_def, U2_00_def]; constructor <;> nlinarith
  let s : ℝ := Real.pi / (2 * |hatA0 0 d|)
  let t : ℝ := (4 * L ^ 7 / (3 * rho0)) * s
  have ha0_abs_ge : 1 ≤ |hatA0 0 d| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hs_pos : 0 < s := by
    dsimp [s]; positivity [Real.pi_pos]
  have hs_le : s ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hs_le_T : s ≤ hatPeriodOfEnergy d (hatHCPCirc 0 0 d) := by
    have hT_lo := (hatPeriodOfEnergy_bounds ⟨hd_pos.le, hd_le⟩ hEhat).1
    have hpi_le : Real.pi / 2 ≤ 2 * Real.pi / 2.7 := by
      calc Real.pi / 2 = (1 / 2 : ℝ) * Real.pi := by ring
        _ ≤ (2 / 2.7 : ℝ) * Real.pi := mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le
        _ = 2 * Real.pi / 2.7 := by ring
    exact hs_le.trans (hpi_le.trans hT_lo)
  have ht_mem : t ∈ Set.Icc 0 (orbitPeriod L (calHCP L 0 0 0 0)) := by
    have hpref : 0 < 4 * L ^ 7 / (3 * rho0) := by positivity [rho0_pos]
    refine ⟨mul_nonneg hpref.le hs_pos.le, ?_⟩
    rw [orbitPeriod_def, hd_eq, show (16 * L ^ 6 / rho0) * calHCP L 0 0 0 0 =
      hatHCPCirc 0 0 d by rw [hE_eq]; field_simp [rho0_pos.ne', hL_pos.ne']]
    exact mul_le_mul_of_nonneg_left hs_le_T hpref.le
  refine ⟨L, hL_mem, hE, t, ht_mem, ?_⟩
  dsimp only
  have hs_eq : (3 * rho0 / (4 * L ^ 7)) * t = s := by
    dsimp [t]; field_simp [rho0_pos.ne', hL_pos.ne']
  rw [orbitH_def, hd_eq, hs_eq, show (16 * L ^ 6 / rho0) * calHCP L 0 0 0 0 =
    hatHCPCirc 0 0 d by rw [hE_eq]; field_simp [rho0_pos.ne', hL_pos.ne']]
  have hord := hatHOfEnergy_first_order ⟨hd_pos.le, hd_le⟩ ⟨le_rfl, by norm_num⟩ hEhat
    ⟨hs_pos.le, hs_le.trans (by linarith [Real.pi_lt_four])⟩
  have harg : hatA0 0 d * s = -(Real.pi / 2) := by
    dsimp [s]; rw [abs_of_neg (by linarith)]
    have ha0_ne : hatA0 0 d ≠ 0 := by linarith
    field_simp [ha0_ne]
  have harg2 : 2 * hatA0 0 d * s = -Real.pi := by linarith [harg]
  have hsin1 : Real.sin (hatA0 0 d * s) = -1 := by rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hsin2 : Real.sin (2 * hatA0 0 d * s) = 0 := by
    rw [harg2, Real.sin_neg, Real.sin_pi, neg_zero]
  have hdiff_h1 : (hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
      hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)) - hatH1Approx 0 s d =
      -(hatD1Paper 0 d - hatD1 0 0) - (hatD1 0 0 - hatD1 0 d) := by
    rw [hatH1Approx_def, hsin1, hsin2]
    simp only [mul_neg, mul_one, mul_zero, add_zero]
    ring
  have hD1_diff : |hatD1 0 0 - hatD1 0 d| ≤ d := by
    rw [hatD1_def, hatD1_def, hatA0_def, hatA0_def]
    have hfac : U2_10 * (1 + 2 * (0 : ℝ)) ^ 2 / (3 * (-(1 + 2 * 0) * (1 + 0 * U2_00 / 2)) *
        Real.sqrt ((1 - 2 * 0) * (3 + 2 * 0))) - U2_10 * (1 + 2 * 0) ^ 2 /
        (3 * (-(1 + 2 * 0) * (1 + d * U2_00 / 2)) * Real.sqrt ((1 - 2 * 0) * (3 + 2 * 0))) =
        -(U2_10 * U2_00 * d) / (6 * Real.sqrt 3 * (1 + d * U2_00 / 2)) := by
      have hsq3 : Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) = Real.sqrt 3 := by norm_num
      have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hd_ne : 1 + d * U2_00 / 2 ≠ 0 := by nlinarith [hd_pos]
      rw [hsq3]; field_simp [hsq_ne, hd_ne]; ring
    rw [hfac, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos U2_10_pos, abs_of_pos U2_00_pos,
      abs_of_pos hd_pos, abs_of_pos (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
        hd_pos] : 0 < 6 * Real.sqrt 3 * (1 + d * U2_00 / 2)), div_le_iff₀
        (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hd_pos])]
    have hsq1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [U2_10_def, U2_00_def]; nlinarith [hd_pos]
  have hD1_gap : (1 / 4 : ℝ) * d - 2 * d ^ 2 ≤
      |d * ((hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
        hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)) - hatH1Approx 0 s d)| := by
    rw [hdiff_h1, abs_mul, abs_of_pos hd_pos]
    have h1 : |-(hatD1Paper 0 d - hatD1 0 0) - (hatD1 0 0 - hatD1 0 d)| ≥
        |hatD1Paper 0 d - hatD1 0 0| - |hatD1 0 0 - hatD1 0 d| := by
      have := abs_sub_abs_le_abs_sub (-(hatD1Paper 0 d - hatD1 0 0)) (hatD1 0 0 - hatD1 0 d)
      rw [abs_neg] at this
      linarith only [this]
    have hP_diff : |hatD1Paper 0 d - hatD1Paper 0 0| ≤ d := by
      rw [hatD1Paper, hatD1Paper, hatA0_def, hatA0_def]
      have hfac : U2_10 * (5 - 12 * (0 : ℝ) - 12 * 0 ^ 2) /
          (3 * (-(1 + 2 * 0) * (1 + d * U2_00 / 2)) * Real.sqrt ((1 - 2 * 0) * (3 + 2 * 0))) -
          U2_10 * (5 - 12 * 0 - 12 * 0 ^ 2) /
          (3 * (-(1 + 2 * 0) * (1 + 0 * U2_00 / 2)) * Real.sqrt ((1 - 2 * 0) * (3 + 2 * 0))) =
          (5 * U2_10 * U2_00 * d) / (6 * Real.sqrt 3 * (1 + d * U2_00 / 2)) := by
        have hsq3 : Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) = Real.sqrt 3 := by norm_num
        have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hd_ne : 1 + d * U2_00 / 2 ≠ 0 := by nlinarith [hd_pos]
        rw [hsq3]; field_simp [hsq_ne, hd_ne]; ring
      rw [hfac, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos U2_10_pos, abs_of_pos U2_00_pos, abs_of_pos hd_pos,
        abs_of_pos (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hd_pos]),
        div_le_iff₀ (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hd_pos])]
      have hsq1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      rw [U2_10_def, U2_00_def]; nlinarith [hd_pos]
    have hP0 : (1 / 4 : ℝ) ≤ |hatD1Paper 0 d - hatD1 0 0| + d := by
      have htri0 := abs_add_le (hatD1Paper 0 0 - hatD1Paper 0 d) (hatD1Paper 0 d - hatD1 0 0)
      have hsum : hatD1Paper 0 0 - hatD1Paper 0 d + (hatD1Paper 0 d - hatD1 0 0) =
          hatD1Paper 0 0 - hatD1 0 0 := by ring
      rw [hsum, abs_sub_comm (hatD1Paper 0 0) (hatD1Paper 0 d)] at htri0
      linarith only [hgap, hP_diff, htri0]
    have hP_ge : (1 / 4 : ℝ) - 2 * d ≤
        |-(hatD1Paper 0 d - hatD1 0 0) - (hatD1 0 0 - hatD1 0 d)| := by
      linarith only [h1, hD1_diff, hP0]
    calc (1 / 4 : ℝ) * d - 2 * d ^ 2
        = d * ((1 / 4 : ℝ) - 2 * d) := by ring
      _ ≤ d * |-(hatD1Paper 0 d - hatD1 0 0) - (hatD1 0 0 - hatD1 0 d)| :=
          mul_le_mul_of_nonneg_left hP_ge hd_pos.le
  have htri : |d * ((hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
      hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)) - hatH1Approx 0 s d)| ≤
      |hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d * hatH1Approx 0 s d)| +
      |hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d *
        (hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
          hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)))| := by
    have := abs_sub
      (hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d * hatH1Approx 0 s d))
      (hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d *
        (hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
          hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s))))
    rwa [show hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d * hatH1Approx 0 s d) -
        (hatHOfEnergy d (hatHCPCirc 0 0 d) s - (hatH0Approx 0 s d + d *
          (hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
            hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)))) =
        d * ((hatA0Deriv d * hatC0 0 d * s + hatD1Paper 0 d * Real.sin (hatA0 0 d * s) +
          hatD2Paper 0 d * Real.sin (2 * hatA0 0 d * s)) - hatH1Approx 0 s d) by ring] at this
  have hd_small : (|Cstar| + 64002) * d < 1 / 4 := by
    have h1 : d ≤ 1 / (8 * (|Cstar| + 64000 + 4)) := min_le_right _ _
    have hpos : 0 < |Cstar| + 64004 := by positivity
    calc (|Cstar| + 64002) * d
        ≤ (|Cstar| + 64002) * (1 / (8 * (|Cstar| + 64000 + 4))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (|Cstar| + 64002) / (8 * (|Cstar| + 64004)) := by ring
      _ ≤ (|Cstar| + 64004) / (8 * (|Cstar| + 64004)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 8 := by field_simp [hpos.ne']
      _ < 1 / 4 := by norm_num
  have hCstar_le : Cstar * d ^ 2 ≤ |Cstar| * d ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self Cstar) (sq_nonneg d)
  have hprod_lt : (|Cstar| + 64002) * d ^ 2 < (1 / 4 : ℝ) * d := by
    calc (|Cstar| + 64002) * d ^ 2
        = ((|Cstar| + 64002) * d) * d := by ring
      _ < (1 / 4 : ℝ) * d := mul_lt_mul_of_pos_right hd_small hd_pos
  linarith only [hD1_gap, hord, htri, hprod_lt, hCstar_le]

end Papers.arxiv_2405_14593

end
