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

public import Papers.arxiv_2405_14593.PeriodicOrbits

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Expansion of Periodic Orbits

Energy-level matching (`\ref{cor:gammaCPAV}`), derivative identities (Remark L925–930), and
first-order `\delta`-asymptotics (`\ref{prop:firstaproximation_periodic}`,
Remark `\ref{rem:period}`) for circular coplanar periodic orbits of `arXiv:2405.14593v1`
(compiled `Averaged.tex`, Sections 3.2, 5.1.1, and 5.2.1).

## Main declarations

* `hatA0`, `hatA0Deriv`, `hatC0`, `hatC1`, `hatC2`, `hatD1`, `hatD2`: dimensionless frequency
  `\hat{a}_0(\sigma;\delta)`, derivative `\partial_\sigma \hat{a}_0`, and Fourier coefficients
  `\hat{c}_{0,1,2}`, `\hat{d}_{1,2}` from `\eqref{defhata0c0}` and `\eqref{defhata1c1d1}`.
* `hasDerivAt_calHAV_circ`, `hatA0_eq_deriv_calHAV`, `hatC0_eq_div`: exact Remark L925–930
  identities relating `\hat{a}_0` and `\hat{c}_0` to `\mathcal{H}_{\AV}` and
  `\mathcal{H}_{\CP,1} - \mathcal{H}_{\AV,1}` (with the corrected `1 / (\rho L^5)` prefactor).
* `hatGammaAVOfEnergy`, `gamma2Remainder`, `cor_gammaCPAV`: energy-level matching Corollary
  `\ref{cor:gammaCPAV}` on `[0, 0.49 L]` with sharp uniform quadratic error bound.
* `hatGamma1Approx`, `hatH0Approx`, `hatH1Approx`, `hatPeriod2Remainder`,
  `prop_firstaproximation_periodic`, `hatPeriodOfEnergy_first_order`: first-order orbit and
  period asymptotics (Proposition `\ref{prop:firstaproximation_periodic}` and Remark
  `\ref{rem:period}`).
* `nonvacuity_galileo_periodic_orbit`: concrete Galileo-orbit witness exhibiting simultaneous
  existence, positivity, and first-order asymptotic closeness.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set

/-! ### Section 1: Frequency and Perturbative Coefficients (`\eqref{defhata0c0}`) -/

/-- Dimensionless circular frequency `\hat{a}_0(\sigma; \delta)`. -/
noncomputable def hatA0 (s d : ℝ) : ℝ := -(1 + 2 * s) * (1 + d * U2_00 / 2)

/-- Partial derivative `\partial_\sigma \hat{a}_0(\sigma; \delta) = -2(1 + \delta U_2^{0,0}/2)`. -/
noncomputable def hatA0Deriv (d : ℝ) : ℝ := -2 * (1 + d * U2_00 / 2)

/-- Dimensionless secular frequency shift `\hat{c}_0(\sigma; \delta)` in `\eqref{defhata0c0}`. -/
noncomputable def hatC0 (s d : ℝ) : ℝ :=
  -(4 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) +
      U2_20 * (1 - 2 * s) * (3 + 2 * s)) / (24 * hatA0 s d)

/-- First-harmonic action coefficient `\hat{c}_1(\sigma; \delta)` in `\eqref{defhata1c1d1}`. -/
noncomputable def hatC1 (s d : ℝ) : ℝ :=
  U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) / (6 * hatA0 s d)

/-- Second-harmonic action coefficient `\hat{c}_2(\sigma; \delta)` in `\eqref{defhata1c1d1}`. -/
noncomputable def hatC2 (s d : ℝ) : ℝ :=
  U2_20 * (1 - 2 * s) * (3 + 2 * s) / (24 * hatA0 s d)

/-- Corrected first-harmonic angle coefficient `\hat{d}_1(\sigma; \delta)` (`Averaged.tex` L2987
carries a flipped sign before `\delta/6`, giving `5-12\sigma-12\sigma^2` in `\eqref{defhata1c1d1}`
instead of `(1+2\sigma)^2`). -/
noncomputable def hatD1 (s d : ℝ) : ℝ :=
  U2_10 * (1 + 2 * s) ^ 2 /
    (3 * hatA0 s d * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)))

/-- Corrected second-harmonic angle coefficient `\hat{d}_2(\sigma; \delta)` (`5+4\sigma+4\sigma^2`
instead of `1-12\sigma-12\sigma^2` in `\eqref{defhata1c1d1}`). -/
noncomputable def hatD2 (s d : ℝ) : ℝ :=
  U2_20 * (5 + 4 * s + 4 * s ^ 2) / (24 * hatA0 s d * (1 + 2 * s))

lemma hatA0_def (s d : ℝ) : hatA0 s d = -(1 + 2 * s) * (1 + d * U2_00 / 2) := rfl
lemma hatA0Deriv_def (d : ℝ) : hatA0Deriv d = -2 * (1 + d * U2_00 / 2) := rfl
lemma hatC0_def (s d : ℝ) :
    hatC0 s d = -(4 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) +
      U2_20 * (1 - 2 * s) * (3 + 2 * s)) / (24 * hatA0 s d) := rfl
lemma hatC1_def (s d : ℝ) :
    hatC1 s d = U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) / (6 * hatA0 s d) :=
  rfl
lemma hatC2_def (s d : ℝ) :
    hatC2 s d = U2_20 * (1 - 2 * s) * (3 + 2 * s) / (24 * hatA0 s d) := rfl
lemma hatD1_def (s d : ℝ) :
    hatD1 s d = U2_10 * (1 + 2 * s) ^ 2 /
      (3 * hatA0 s d * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) := rfl
lemma hatD2_def (s d : ℝ) :
    hatD2 s d = U2_20 * (5 + 4 * s + 4 * s ^ 2) / (24 * hatA0 s d * (1 + 2 * s)) := rfl

lemma hatA0_eq_neg_periodicA (s d : ℝ) : hatA0 s d = -periodicA s d := by
  rw [hatA0_def, periodicA_def]; ring

lemma hatA0_neg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) : hatA0 s d ≤ -(1 + 2 * s) := by
  have hU := U2_00_pos
  rw [hatA0_def]
  have hmul : 0 ≤ (1 + 2 * s) * (d * U2_00 / 2) := by positivity
  linarith

lemma hatA0_bounds {s d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) (hd : d ∈ Set.Icc 0 deltaMax) :
    -(2.1 : ℝ) ≤ hatA0 s d ∧ hatA0 s d ≤ -1 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  rw [hatA0_def, U2_00_def]
  constructor <;> nlinarith [hs.1, hs.2, hd.1]

lemma hatA0_ne_zero {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) : hatA0 s d ≠ 0 := by
  linarith [hatA0_neg hs hd]

lemma hasDerivAt_hatA0 (s d : ℝ) : HasDerivAt (fun t ↦ hatA0 t d) (hatA0Deriv d) s := by
  simp_rw [hatA0_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 s := by
    simpa using ((hasDerivAt_id' s).const_mul 2).const_add 1
  exact ((h1.neg).mul_const _).congr_deriv (by rw [hatA0Deriv_def])

lemma hatA0_sub_eq (s₁ s₂ d : ℝ) : hatA0 s₁ d - hatA0 s₂ d = hatA0Deriv d * (s₁ - s₂) := by
  rw [hatA0_def, hatA0_def, hatA0Deriv_def]; ring

lemma hatC0_add_hatC1_add_hatC2 {s d : ℝ} (ha : hatA0 s d ≠ 0) :
    hatC0 s d + hatC1 s d + hatC2 s d = 0 := by
  rw [hatC0_def, hatC1_def, hatC2_def]
  field_simp [ha]; ring

lemma hatC0_eq_hatHCP1Star_div {s d : ℝ} (ha : hatA0 s d ≠ 0) :
    hatC0 s d = hatHCP1Star s 0 / (12 * hatA0 s d) := by
  rw [hatC0_def, hatHCP1Star_def, Real.cos_zero, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
  field_simp [ha]; ring

lemma hasDerivAt_calHAV_circ {L Γ : ℝ} (hL : L ≠ 0) :
    HasDerivAt (fun x ↦ calHAV L 0 x 0)
      ((3 * rho0 / (4 * L ^ 7)) * hatA0 (Γ / L) (delta L)) Γ := by
  have heq : (fun x ↦ calHAV L 0 x 0) =
      fun x ↦ (rho0 / (16 * L ^ 6)) * hatHAVCirc (x / L) (delta L) := funext fun x ↦ by
    have h1 := calHAV_eq_hatHAVCirc (L := L) (s := x / L) hL
    rwa [mul_div_cancel₀ _ hL] at h1
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ hatHAVCirc (x / L) (delta L))
      (((-12 - 24 * (Γ / L)) * (1 + delta L * U2_00 / 2)) * L⁻¹) Γ := by
    have hl : HasDerivAt (fun x : ℝ ↦ x / L) L⁻¹ Γ := by
      simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' Γ).mul_const L⁻¹
    have hp : HasDerivAt (fun s : ℝ ↦ hatHAVCirc s (delta L))
        ((-12 - 24 * (Γ / L)) * (1 + delta L * U2_00 / 2)) (Γ / L) := by
      simp_rw [hatHAVCirc_def]
      have hq := ((hasDerivAt_const (Γ / L) (1 : ℝ)).fun_sub
        ((hasDerivAt_id' (Γ / L)).const_mul 12)).fun_sub ((hasDerivAt_pow 2 (Γ / L)).const_mul 12)
      exact (hq.mul_const _).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    exact hp.comp Γ hl
  refine (h1.const_mul (rho0 / (16 * L ^ 6))).congr_deriv ?_
  rw [hatA0_def]; field_simp [hL]; ring

/-- First identity in Remark L928: `(4L^7 / (3\rho_0)) \partial_\Gamma \mathcal{H}_{\AV}(0,\Gamma,0)
= \hat{a}_0(\Gamma/L; \delta)`. -/
theorem hatA0_eq_deriv_calHAV {L Γ : ℝ} (hL : 0 < L) :
    (4 * L ^ 7 / (3 * rho0)) * deriv (fun x ↦ calHAV L 0 x 0) Γ = hatA0 (Γ / L) (delta L) := by
  rw [(hasDerivAt_calHAV_circ hL.ne').deriv]
  field_simp [rho0_pos.ne', hL.ne']

/-- Corrected second identity in Remark L929 (with `1 / (\rho L^5)` prefactor):
`(1 / (\rho L^5)) (\mathcal{H}_{\CP,1} - \mathcal{H}_{\AV,1}) / \partial_\Gamma \mathcal{H}_{\AV}
= \hat{c}_0`. -/
theorem hatC0_eq_div {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) :
    (1 / (rho * L ^ 5)) *
      ((calHCP1 L 0 (L * s) 0 0 - calHAV1 L 0 (L * s) 0) /
        deriv (fun x ↦ calHAV L 0 x 0) (L * s)) = hatC0 s (delta L) := by
  have hd_pos := delta_pos hL
  have ha_ne := hatA0_ne_zero hs hd_pos.le
  rw [calHCP1_sub_calHAV1_eq hL, (hasDerivAt_calHAV_circ hL.ne').deriv,
    mul_div_cancel_left₀ _ hL.ne', hatC0_eq_hatHCP1Star_div ha_ne, rho1Model_def]
  field_simp [rho_pos.ne', rho0_pos.ne', hL.ne', ha_ne]; ring

/-! ### Section 2: Energy-Level Matching (`\ref{cor:gammaCPAV}`) -/

private lemma hatHAVCirc_sub_eq (s₁ s₂ d : ℝ) :
    hatHAVCirc s₁ d - hatHAVCirc s₂ d =
      12 * hatA0 s₂ d * (s₁ - s₂) - 12 * (1 + d * U2_00 / 2) * (s₁ - s₂) ^ 2 := by
  rw [hatHAVCirc_def, hatHAVCirc_def, hatA0_def]; ring

private lemma hatHAVCirc_sub_factored (s₁ s₂ d : ℝ) :
    hatHAVCirc s₁ d - hatHAVCirc s₂ d =
      -12 * (1 + d * U2_00 / 2) * (1 + s₁ + s₂) * (s₁ - s₂) := by
  rw [hatHAVCirc_def, hatHAVCirc_def]; ring

private lemma hatHCP1Star_abs_le {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) :
    |hatHCP1Star s h| ≤ 5 := by
  have hrad : (1 - 2 * s) * (3 + 2 * s) ≤ 3 := by nlinarith [hs.1, hs.2]
  have hsq : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ 2 :=
    ((Real.sqrt_le_sqrt hrad).trans ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le)
  have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s) * (3 + 2 * s))
  have h2s : 2 * s + 1 ≤ 2 := by linarith [hs.2]
  have h2s_nn : 0 ≤ 2 * s + 1 := by linarith [hs.1]
  have hrad_nn : 0 ≤ (1 - 2 * s) * (3 + 2 * s) :=
    mul_nonneg (by linarith [hs.2]) (by linarith [hs.1])
  rw [hatHCP1Star_def, U2_10_def, U2_20_def]
  have h1 : |2 * (0.547442 : ℝ) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) *
      Real.cos h| ≤ 4.4 := by
    have hnn : 0 ≤ 2 * (0.547442 : ℝ) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) := by
      positivity
    have hmul : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) ≤ 4 :=
      (mul_le_mul hsq h2s h2s_nn (by norm_num)).trans (by norm_num)
    rw [abs_mul]
    calc |2 * 0.547442 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1)| * |Real.cos h|
        ≤ (2 * 0.547442 * 4) * 1 := by
          refine mul_le_mul ?_ (Real.abs_cos_le_one h) (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg hnn]
          nlinarith [hmul]
      _ ≤ 4.4 := by norm_num
  have h2 : |(0.237353 / 2 : ℝ) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)| ≤ 0.4 := by
    rw [abs_mul]
    calc |(0.237353 / 2 : ℝ) * (1 - 2 * s) * (3 + 2 * s)| * |Real.cos (2 * h)|
        ≤ ((0.237353 / 2) * 3) * 1 := by
          refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg (by nlinarith [hrad_nn])]
          nlinarith [hrad]
      _ ≤ 0.4 := by norm_num
  calc |-2 * 0.547442 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h -
        0.237353 / 2 * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)|
      ≤ |-2 * 0.547442 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h| +
          |0.237353 / 2 * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)| := abs_sub _ _
    _ = |2 * (0.547442 : ℝ) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h| +
          |(0.237353 / 2 : ℝ) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)| := by
        rw [show (-2 : ℝ) * 0.547442 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) *
            Real.cos h = -(2 * 0.547442 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) *
            Real.cos h) by ring, abs_neg]
    _ ≤ 4.4 + 0.4 := add_le_add h1 h2
    _ ≤ 5 := by norm_num

private lemma hatEMax_lt_hatHAVCirc0 {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    hatEMax d ≤ hatHAVCirc 0 d := by
  rw [hatEMax_def, hatHCPCirc_eq_add, hatHCP1Star_def, Real.cos_zero,
    show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
  simp only [sub_zero, add_zero, zero_add, mul_one]
  have h1 := U2_10_pos; have h2 := U2_20_pos
  have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hstar : -2 * U2_10 * Real.sqrt 3 - U2_20 / 2 * 3 ≤ 0 := by nlinarith
  have hprod : d * (-2 * U2_10 * Real.sqrt 3 - U2_20 / 2 * 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd.1 hstar
  linarith

private lemma hatHAVCirc49_lt_hatEMin {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    hatHAVCirc 0.49 d ≤ hatEMin d := by
  rw [hatEMin_def, hatHCPCirc_eq_add, hatHCP1Star_def, Real.cos_pi, Real.cos_two_pi]
  have hrad : (1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49) = 0.0796 := by norm_num
  have hsq_pos : 0.28 < Real.sqrt 0.0796 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [hrad, U2_10_def, U2_20_def]
  have hstar : 0 ≤ -2 * 0.547442 * Real.sqrt 0.0796 * (2 * 0.49 + 1) * (-1) -
      0.237353 / 2 * 0.0796 * 1 := by nlinarith
  have hprod := mul_nonneg hd.1 hstar
  linarith

/-- Dimensionless averaged action `\hat{\Gamma}_{\AV}^{\mathbf{E}}` solving
`\widehat{\mathcal{H}}_{\AV}(0, s, 0) = \hat{E}` on `[0, 0.49]`. -/
noncomputable def hatGammaAVOfEnergy (d Ehat : ℝ) : ℝ :=
  Classical.epsilon fun s : ℝ ↦ s ∈ Set.Icc (0 : ℝ) 0.49 ∧ hatHAVCirc s d = Ehat

/-- Dimensional averaged action `\Gamma_{\AV}^{\mathbf{E}}` on energy level `E`. -/
noncomputable def GammaAVOfEnergy (L E : ℝ) : ℝ :=
  L * hatGammaAVOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E)

/-- Smooth quadratic remainder function `\gamma_2(\hat{\Gamma}_{\CP}^{\mathbf{E}}; \delta)`
from Corollary `\ref{cor:gammaCPAV}` satisfying
`\Gamma_{\AV}^{\mathbf{E}} = \Gamma_{\CP}^{\mathbf{E}} + L \delta \hat{c}_0 + L \delta^2 \gamma_2`.
-/
noncomputable def gamma2Remainder (s0 d : ℝ) : ℝ :=
  let sAV := hatGammaAVOfEnergy d (hatHCPCirc s0 0 d);
  -(hatHCP1Star s0 0 / (12 * (1 + d * U2_00 / 2) * (1 + sAV + s0))) ^ 2 / (1 + 2 * s0)

lemma hatGammaAVOfEnergy_def (d Ehat : ℝ) :
    hatGammaAVOfEnergy d Ehat =
      Classical.epsilon fun s : ℝ ↦ s ∈ Set.Icc (0 : ℝ) 0.49 ∧ hatHAVCirc s d = Ehat := rfl
lemma GammaAVOfEnergy_def (L E : ℝ) :
    GammaAVOfEnergy L E = L * hatGammaAVOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) := rfl
lemma gamma2Remainder_def (s0 d : ℝ) :
    gamma2Remainder s0 d =
      let sAV := hatGammaAVOfEnergy d (hatHCPCirc s0 0 d);
      -(hatHCP1Star s0 0 / (12 * (1 + d * U2_00 / 2) * (1 + sAV + s0))) ^ 2 / (1 + 2 * s0) := rfl

private lemma hatHAVCirc_strictAntiOn (d : ℝ) (hd : 0 ≤ d) :
    StrictAntiOn (fun s ↦ hatHAVCirc s d) (Set.Icc (0 : ℝ) 0.49) := by
  intro x hx y hy hxy
  dsimp only
  have h1 : 0 < 1 + d * U2_00 / 2 := by nlinarith [U2_00_pos]
  have h2 : 0 < 1 + y + x := by linarith [hx.1, hy.1]
  have hsub := hatHAVCirc_sub_factored y x d
  nlinarith [mul_pos (mul_pos h1 h2) (sub_pos.mpr hxy)]

lemma hatGammaAVOfEnergy_spec {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    hatGammaAVOfEnergy d Ehat ∈ Set.Icc (0 : ℝ) 0.49 ∧
      hatHAVCirc (hatGammaAVOfEnergy d Ehat) d = Ehat := by
  have hlo : hatHAVCirc 0.49 d ≤ Ehat := (hatHAVCirc49_lt_hatEMin hd).trans hE.1
  have hhi : Ehat ≤ hatHAVCirc 0 d := hE.2.trans (hatEMax_lt_hatHAVCirc0 hd)
  have hcont : ContinuousOn (fun s ↦ hatHAVCirc s d) (Set.Icc 0 0.49) := by
    simp_rw [hatHAVCirc_def]; fun_prop
  obtain ⟨s0, hs0, hs0_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 0.49) hcont ⟨hlo, hhi⟩
  exact Classical.epsilon_spec (p := fun s : ℝ ↦ s ∈ Set.Icc (0 : ℝ) 0.49 ∧ hatHAVCirc s d = Ehat)
    ⟨s0, hs0, hs0_eq⟩

lemma hatGammaAVOfEnergy_unique {d Ehat s : ℝ} (hd : 0 ≤ d) (hs : s ∈ Set.Icc (0 : ℝ) 0.49)
    (hs0 : hatGammaAVOfEnergy d Ehat ∈ Set.Icc (0 : ℝ) 0.49)
    (h1 : hatHAVCirc s d = Ehat) (h2 : hatHAVCirc (hatGammaAVOfEnergy d Ehat) d = Ehat) :
    s = hatGammaAVOfEnergy d Ehat :=
  (hatHAVCirc_strictAntiOn d hd).injOn hs hs0 (h1.trans h2.symm)

lemma GammaAVOfEnergy_spec {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    GammaAVOfEnergy L E ∈ Set.Icc 0 (0.49 * L) ∧ calHAV L 0 (GammaAVOfEnergy L E) 0 = E := by
  have hd := delta_pos_and_le_deltaMax hL
  have hr := rho0_pos; have hl := hL.1
  have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hE.1 hk
  have hhi := mul_le_mul_of_nonneg_left hE.2 hk
  rw [EMin_eq hL.1] at hlo; rw [EMax_eq hL.1] at hhi
  have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
      hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
  have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
      hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
  have hEhat : (16 * L ^ 6 / rho0) * E ∈ Set.Icc (hatEMin (delta L)) (hatEMax (delta L)) :=
    ⟨h1 ▸ hlo, h2 ▸ hhi⟩
  obtain ⟨hs, heq⟩ := hatGammaAVOfEnergy_spec ⟨hd.1.le, hd.2⟩ hEhat
  rw [GammaAVOfEnergy_def]
  refine ⟨⟨mul_nonneg hL.1.le hs.1, by nlinarith [hs.2, hL.1]⟩, ?_⟩
  rw [calHAV_eq_hatHAVCirc hL.1.ne', heq]
  field_simp [hr.ne', hl.ne']

/-- Initial condition `(0, \Gamma_0, 0, 0)` satisfying `\eqref{initial_condition_property}`
with `\Gamma_0 \in [0, L/2]` automatically satisfies `\Gamma_0 / L \in [0, 0.49]`. -/
lemma hatGamma0_mem_Icc_49_of_hatE_mem {d s0 : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    s0 ∈ Set.Icc (0 : ℝ) 0.49 ∧ hatGammaOfEnergy d (hatHCPCirc s0 0 d) 0 = s0 := by
  have hs_49 : s0 ≤ 0.49 := by
    by_contra hlt
    push Not at hlt
    have hU0 := U2_00_pos; have hU1 := U2_10_pos; have hU2 := U2_20_pos
    have hfac : 0 < 1 + d * U2_00 / 2 := by nlinarith [hd.1]
    have hhav : hatHAVCirc s0 d < hatHAVCirc 0.49 d := by
      rw [hatHAVCirc_def, hatHAVCirc_def]
      exact mul_lt_mul_of_pos_right (by nlinarith [hlt, hs0.2]) hfac
    have hstar : hatHCP1Star s0 0 ≤ 0 := by
      rw [hatHCP1Star_def, Real.cos_zero, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one,
        mul_one]
      have hsq := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
      have h2s : 0 ≤ 2 * s0 + 1 := by linarith [hs0.1]
      have hrad : 0 ≤ (1 - 2 * s0) * (3 + 2 * s0) :=
        mul_nonneg (by linarith [hs0.2]) (by linarith [hs0.1])
      have ht1 : 0 ≤ 2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) := by
        positivity
      have ht2 : 0 ≤ (U2_20 / 2) * (1 - 2 * s0) * (3 + 2 * s0) := by
        rw [mul_assoc]; exact mul_nonneg (by positivity) hrad
      linarith
    have hcp : hatHCPCirc s0 0 d ≤ hatHAVCirc s0 d := by
      rw [hatHCPCirc_eq_add]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.1 hstar]
    have hmin := hatHAVCirc49_lt_hatEMin hd
    linarith [hE.1]
  have hs_mem : s0 ∈ Set.Icc (0 : ℝ) 0.49 := ⟨hs0.1, hs_49⟩
  refine ⟨hs_mem, ?_⟩
  rw [hatGammaOfEnergy_zero hd hE]
  exact (hatGammaLevel_unique hd hE ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩ rfl).symm

/-- Corollary `\ref{cor:gammaCPAV}`: Energy-matched comparison `\Gamma_{\AV}^{\mathbf{E}} =
\Gamma_{\CP}^{\mathbf{E}} + L \delta \hat{c}_0 + L \delta^2 \gamma_2` with uniform bound
`|\gamma_2(\hat{\Gamma}_{\CP}^{\mathbf{E}}; \delta)| \le 1` across `[0, L / 2]`. -/
theorem cor_gammaCPAV :
    ∃ Cstar : ℝ, 0 < Cstar ∧
      ∀ (L E sAV sCP : ℝ), L ∈ Set.Ioc 0 LMax → E ∈ Set.Icc (EMin L) (EMax L) →
        sAV ∈ Set.Icc 0 (L / 2) → sCP ∈ Set.Icc 0 (L / 2) →
        calHAV L 0 sAV 0 = E → calHCP L 0 sCP 0 0 = E →
        let sHatCP := sCP / L
        let d := delta L
        sAV = sCP + L * d * hatC0 sHatCP d + L * d ^ 2 * gamma2Remainder sHatCP d ∧
          |gamma2Remainder sHatCP d| ≤ Cstar := by
  refine ⟨1, zero_lt_one, fun L E sAV sCP hL hE hsAV hsCP hEAV hECP ↦ ?_⟩
  have hd := delta_pos_and_le_deltaMax hL
  have hr := rho0_pos; have hl := hL.1
  let d := delta L
  let sHatAV := sAV / L
  let sHatCP := sCP / L
  have hsHatAV_half : sHatAV ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg hsAV.1 hl.le, (div_le_iff₀ hl).mpr (by linarith [hsAV.2])⟩
  have hsHatCP_half : sHatCP ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg hsCP.1 hl.le, (div_le_iff₀ hl).mpr (by linarith [hsCP.2])⟩
  have hHAV_eq : hatHAVCirc sHatAV d = (16 * L ^ 6 / rho0) * E := by
    have h1 := calHAV_eq_hatHAVCirc (L := L) (s := sHatAV) hl.ne'
    rw [show L * sHatAV = sAV by dsimp [sHatAV]; field_simp [hl.ne'], hEAV] at h1
    dsimp [d]; rw [h1]; field_simp [hr.ne', hl.ne']
  have hHCP_eq : hatHCPCirc sHatCP 0 d = (16 * L ^ 6 / rho0) * E := by
    have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := sHatCP) (h := 0) hl
    rw [show L * sHatCP = sCP by dsimp [sHatCP]; field_simp [hl.ne'], hECP] at h1
    dsimp [d]; rw [h1]; field_simp [hr.ne', hl.ne']
  have hEhat_mem : (16 * L ^ 6 / rho0) * E ∈ Set.Icc (hatEMin d) (hatEMax d) := by
    have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
    have hlo := mul_le_mul_of_nonneg_left hE.1 hk
    have hhi := mul_le_mul_of_nonneg_left hE.2 hk
    rw [EMin_eq hl] at hlo; rw [EMax_eq hl] at hhi
    have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
        hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
    have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
        hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
    exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩
  have hsHatCP : sHatCP ∈ Set.Icc (0 : ℝ) 0.49 :=
    (hatGamma0_mem_Icc_49_of_hatE_mem ⟨hd.1.le, hd.2⟩ hsHatCP_half (hHCP_eq ▸ hEhat_mem)).1
  have hsHatAV : sHatAV ∈ Set.Icc (0 : ℝ) 0.49 := by
    refine ⟨hsHatAV_half.1, ?_⟩
    by_contra hlt; push Not at hlt
    have h49 : hatHAVCirc 0.49 d ≤ hatEMin d := hatHAVCirc49_lt_hatEMin ⟨hd.1.le, hd.2⟩
    have hE_lo : hatEMin d ≤ hatHAVCirc sHatAV d := (hHAV_eq ▸ hEhat_mem).1
    have h1 : 0 < 1 + d * U2_00 / 2 := by nlinarith [hd.1, U2_00_pos]
    have h2 : 0 < 1 + sHatAV + 0.49 := by linarith [hsHatAV_half.1]
    have hsub := hatHAVCirc_sub_factored sHatAV 0.49 d
    nlinarith [mul_pos (mul_pos h1 h2) (sub_pos.mpr hlt)]
  have hEhat_cp : hatHCPCirc sHatCP 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) := by
    rwa [hHCP_eq]
  have hAV_sp := hatGammaAVOfEnergy_spec ⟨hd.1.le, hd.2⟩ hEhat_cp
  have hsAV_eq : sHatAV = hatGammaAVOfEnergy d (hatHCPCirc sHatCP 0 d) :=
    hatGammaAVOfEnergy_unique hd.1.le hsHatAV hAV_sp.1 (hHAV_eq.trans hHCP_eq.symm) hAV_sp.2
  have hdiff_E : hatHAVCirc sHatAV d - hatHAVCirc sHatCP d = d * hatHCP1Star sHatCP 0 := by
    rw [hHAV_eq, ← hHCP_eq, hatHCPCirc_eq_add]; ring
  have hquad := hatHAVCirc_sub_eq sHatAV sHatCP d
  have hfac := hatHAVCirc_sub_factored sHatAV sHatCP d
  have hU0 := U2_00_pos
  have h1d_pos : 1 ≤ 1 + d * U2_00 / 2 := by nlinarith [hd.1]
  have hsum_pos : 1 ≤ 1 + sHatAV + sHatCP := by linarith [hsHatAV.1, hsHatCP.1]
  have h2s_pos : 1 ≤ 1 + 2 * sHatCP := by linarith [hsHatCP.1]
  have hden_ne : 12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP) ≠ 0 := by nlinarith
  have hDelta : sHatAV - sHatCP =
      -d * (hatHCP1Star sHatCP 0 / (12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP))) := by
    rw [hdiff_E] at hfac
    rw [show -d * (hatHCP1Star sHatCP 0 / (12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP))) =
        (-d * hatHCP1Star sHatCP 0) / (12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP)) by ring,
      eq_div_iff hden_ne]
    linarith [hfac]
  have ha0_ne : hatA0 sHatCP d ≠ 0 := hatA0_ne_zero hsHatCP.1 hd.1.le
  have hshift : sHatAV - sHatCP - d * hatC0 sHatCP d = d ^ 2 * gamma2Remainder sHatCP d := by
    rw [gamma2Remainder_def, ← hsAV_eq]
    dsimp only
    have hrem : 12 * hatA0 sHatCP d * (sHatAV - sHatCP) -
        12 * (1 + d * U2_00 / 2) * (sHatAV - sHatCP) ^ 2 =
        12 * d * hatA0 sHatCP d * hatC0 sHatCP d := by
      rw [← hquad, hdiff_E, hatC0_eq_hatHCP1Star_div ha0_ne]
      field_simp [ha0_ne]
    have hsub : sHatAV - sHatCP - d * hatC0 sHatCP d =
        -(sHatAV - sHatCP) ^ 2 / (1 + 2 * sHatCP) := by
      have h2s_ne : 1 + 2 * sHatCP ≠ 0 := by linarith
      have hid : (1 + d * U2_00 / 2) * -(1 + 2 * sHatCP) = hatA0 sHatCP d := by
        rw [hatA0_def]; ring
      have hrem2 : 12 * hatA0 sHatCP d * (sHatAV - sHatCP) * -(1 + 2 * sHatCP) -
          12 * hatA0 sHatCP d * (sHatAV - sHatCP) ^ 2 =
          12 * d * hatA0 sHatCP d * hatC0 sHatCP d * -(1 + 2 * sHatCP) := by
        have htmp := congrArg (· * -(1 + 2 * sHatCP)) hrem
        rw [sub_mul] at htmp
        rw [show 12 * (1 + d * U2_00 / 2) * (sHatAV - sHatCP) ^ 2 * -(1 + 2 * sHatCP) =
            12 * ((1 + d * U2_00 / 2) * -(1 + 2 * sHatCP)) * (sHatAV - sHatCP) ^ 2 by ring,
          hid] at htmp
        exact htmp
      have hmul : 12 * hatA0 sHatCP d * (sHatAV - sHatCP - d * hatC0 sHatCP d) *
          -(1 + 2 * sHatCP) =
          12 * hatA0 sHatCP d * (-(sHatAV - sHatCP) ^ 2 / (1 + 2 * sHatCP)) *
          -(1 + 2 * sHatCP) := by
        have hdiv : -(sHatAV - sHatCP) ^ 2 / (1 + 2 * sHatCP) * -(1 + 2 * sHatCP) =
            (sHatAV - sHatCP) ^ 2 := by rw [neg_div, neg_mul_neg, div_mul_cancel₀ _ h2s_ne]
        calc 12 * hatA0 sHatCP d * (sHatAV - sHatCP - d * hatC0 sHatCP d) * -(1 + 2 * sHatCP)
            = 12 * hatA0 sHatCP d * (sHatAV - sHatCP) * -(1 + 2 * sHatCP) -
                12 * d * hatA0 sHatCP d * hatC0 sHatCP d * -(1 + 2 * sHatCP) := by ring
          _ = 12 * hatA0 sHatCP d * (sHatAV - sHatCP) ^ 2 := by linarith [hrem2]
          _ = 12 * hatA0 sHatCP d * (-(sHatAV - sHatCP) ^ 2 / (1 + 2 * sHatCP)) *
                -(1 + 2 * sHatCP) := by
              rw [mul_assoc (12 * hatA0 sHatCP d), hdiv]
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0_ne)
        (mul_right_cancel₀ (neg_ne_zero.mpr h2s_ne) hmul)
    rw [hsub, hDelta]
    ring
  have hrem_bd : |gamma2Remainder sHatCP d| ≤ 1 := by
    rw [gamma2Remainder_def, ← hsAV_eq]
    dsimp only
    rw [abs_div, abs_neg, abs_sq, abs_of_pos (by linarith : 0 < 1 + 2 * sHatCP)]
    have hstar := hatHCP1Star_abs_le hsHatCP (h := 0)
    have hden_ge : 12 ≤ 12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP) := by nlinarith
    have hden_pos : 0 < 12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP) := by linarith
    have hq_le : |hatHCP1Star sHatCP 0 / (12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP))| ≤
        (5 / 12 : ℝ) := by
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      nlinarith [hstar, hden_ge]
    have hsq_le : (hatHCP1Star sHatCP 0 / (12 * (1 + d * U2_00 / 2) * (1 + sHatAV + sHatCP))) ^ 2 ≤
        (5 / 12 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hq_le 2
    exact (div_le_one (by linarith : 0 < 1 + 2 * sHatCP)).mpr (by nlinarith)
  refine ⟨?_, hrem_bd⟩
  have hmul := congrArg (L * ·) hshift
  rw [show L * (sHatAV - sHatCP - d * hatC0 sHatCP d) =
      sAV - sCP - L * d * hatC0 sHatCP d by
        dsimp [sHatAV, sHatCP]; field_simp [hl.ne']] at hmul
  linarith [mul_assoc L (d ^ 2) (gamma2Remainder sHatCP d)]

/-! ### Section 3: First-Order Orbit Asymptotics (`\ref{prop:firstaproximation_periodic}`) -/

/-- First-order dimensionless action perturbation `\hat{\Gamma}_1(s; \hat{\Gamma}_0, \delta)`. -/
noncomputable def hatGamma1Approx (s0 s d : ℝ) : ℝ :=
  hatC0 s0 d + hatC1 s0 d * Real.cos (hatA0 s0 d * s) +
    hatC2 s0 d * Real.cos (2 * hatA0 s0 d * s)

/-- Zeroth-order dimensionless angle `\hat{h}_0(s; \hat{\Gamma}_0, \delta) = \hat{a}_0 s`. -/
noncomputable def hatH0Approx (s0 s d : ℝ) : ℝ := hatA0 s0 d * s

/-- First-order dimensionless angle perturbation `\hat{h}_1(s; \hat{\Gamma}_0, \delta)`. -/
noncomputable def hatH1Approx (s0 s d : ℝ) : ℝ :=
  hatA0Deriv d * hatC0 s0 d * s + hatD1 s0 d * Real.sin (hatA0 s0 d * s) +
    hatD2 s0 d * Real.sin (2 * hatA0 s0 d * s)

/-- Period remainder `\widehat{\mathcal{T}}_2(\hat{\Gamma}_0; \delta)`
in `\eqref{formula_period_theorem}`. -/
noncomputable def hatPeriod2Remainder (s0 d : ℝ) : ℝ :=
  if d = 0 then 0 else
    let Ehat := hatHCPCirc s0 0 d
    (hatPeriodOfEnergy d Ehat * |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| - 2 * Real.pi) / d ^ 2

lemma hatGamma1Approx_def (s0 s d : ℝ) :
    hatGamma1Approx s0 s d = hatC0 s0 d + hatC1 s0 d * Real.cos (hatA0 s0 d * s) +
      hatC2 s0 d * Real.cos (2 * hatA0 s0 d * s) := rfl
lemma hatH0Approx_def (s0 s d : ℝ) : hatH0Approx s0 s d = hatA0 s0 d * s := rfl
lemma hatH1Approx_def (s0 s d : ℝ) :
    hatH1Approx s0 s d = hatA0Deriv d * hatC0 s0 d * s +
      hatD1 s0 d * Real.sin (hatA0 s0 d * s) +
      hatD2 s0 d * Real.sin (2 * hatA0 s0 d * s) := rfl

lemma hatGamma1Approx_zero {s0 d : ℝ} (ha : hatA0 s0 d ≠ 0) :
    hatGamma1Approx s0 0 d = 0 := by
  rw [hatGamma1Approx_def, mul_zero, mul_zero, Real.cos_zero, mul_one, mul_one]
  exact hatC0_add_hatC1_add_hatC2 ha

lemma hatH0Approx_zero (s0 d : ℝ) : hatH0Approx s0 0 d = 0 := by
  rw [hatH0Approx_def, mul_zero]

lemma hatH1Approx_zero (s0 d : ℝ) : hatH1Approx s0 0 d = 0 := by
  rw [hatH1Approx_def, mul_zero, mul_zero, mul_zero, Real.sin_zero, mul_zero, mul_zero,
    add_zero, add_zero]

private lemma hasDerivAt_hatGamma1Approx {s0 s d : ℝ} (ha : hatA0 s0 d ≠ 0) :
    HasDerivAt (fun t ↦ hatGamma1Approx s0 t d)
      (-(1 / 12 : ℝ) * (2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) *
          Real.sin (hatA0 s0 d * s) +
        U2_20 * (1 - 2 * s0) * (3 + 2 * s0) * Real.sin (2 * hatA0 s0 d * s))) s := by
  have hlin1 : HasDerivAt (fun t : ℝ ↦ hatA0 s0 d * t) (hatA0 s0 d) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (hatA0 s0 d)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ 2 * hatA0 s0 d * t) (2 * hatA0 s0 d) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * hatA0 s0 d)
  have hc1 := ((Real.hasDerivAt_cos (hatA0 s0 d * s)).comp s hlin1).const_mul (hatC1 s0 d)
  have hc2 := ((Real.hasDerivAt_cos (2 * hatA0 s0 d * s)).comp s hlin2).const_mul (hatC2 s0 d)
  simp_rw [hatGamma1Approx_def]
  refine (((hasDerivAt_const s (hatC0 s0 d)).fun_add hc1).fun_add hc2).congr_deriv ?_
  rw [hatC1_def, hatC2_def]
  field_simp [ha]; ring

private lemma hasDerivAt_hatH1Approx {s0 s d : ℝ} (hs0 : 0 ≤ s0) (hs1 : s0 ≤ 0.49)
    (hd : 0 ≤ d) :
    HasDerivAt (fun t ↦ hatH1Approx s0 t d)
      (hatA0Deriv d * hatGamma1Approx s0 s d -
        (2 / 3 : ℝ) * U2_10 * (1 - 4 * s0 - 4 * s0 ^ 2) /
            Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * Real.cos (hatA0 s0 d * s) -
          (-(1 / 6 : ℝ) * U2_20 * (1 + 2 * s0) * Real.cos (2 * hatA0 s0 d * s))) s := by
  have ha_ne := hatA0_ne_zero hs0 hd
  have hrad_pos : 0 < (1 - 2 * s0) * (3 + 2 * s0) := by nlinarith
  have hr_ne : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hr_sq := Real.sq_sqrt hrad_pos.le
  have hlin0 :
      HasDerivAt (fun t : ℝ ↦ hatA0Deriv d * hatC0 s0 d * t) (hatA0Deriv d * hatC0 s0 d) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (hatA0Deriv d * hatC0 s0 d)
  have hlin1 : HasDerivAt (fun t : ℝ ↦ hatA0 s0 d * t) (hatA0 s0 d) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (hatA0 s0 d)
  have hlin2 : HasDerivAt (fun t : ℝ ↦ 2 * hatA0 s0 d * t) (2 * hatA0 s0 d) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * hatA0 s0 d)
  have hs1d := ((Real.hasDerivAt_sin (hatA0 s0 d * s)).comp s hlin1).const_mul (hatD1 s0 d)
  have hs2d := ((Real.hasDerivAt_sin (2 * hatA0 s0 d * s)).comp s hlin2).const_mul (hatD2 s0 d)
  simp_rw [hatH1Approx_def]
  refine ((hlin0.fun_add hs1d).fun_add hs2d).congr_deriv ?_
  set r := Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0))
  set c1 := Real.cos (hatA0 s0 d * s)
  set c2 := Real.cos (2 * hatA0 s0 d * s)
  have hr_sq' : r ^ 2 = (1 - 2 * s0) * (3 + 2 * s0) := hr_sq
  have hr_ne' : r ≠ 0 := hr_ne
  have h12_ne : (1 + 2 * s0 : ℝ) ≠ 0 := by linarith
  have h2d_ne : (2 + d * U2_00 : ℝ) ≠ 0 := by nlinarith [U2_00_pos]
  have h1 : hatD1 s0 d * (c1 * hatA0 s0 d) =
      hatA0Deriv d * (hatC1 s0 d * c1) -
        (2 / 3 : ℝ) * U2_10 * (1 - 4 * s0 - 4 * s0 ^ 2) / r * c1 := by
    rw [hatD1_def, hatC1_def, hatA0_def, hatA0Deriv_def]
    have hr_eq : Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) = r := rfl
    rw [hr_eq]
    field_simp [h12_ne, h2d_ne, hr_ne']
    rw [hr_sq']; ring
  have h2 : hatD2 s0 d * (c2 * (2 * hatA0 s0 d)) =
      hatA0Deriv d * (hatC2 s0 d * c2) - (-(1 / 6 : ℝ) * U2_20 * (1 + 2 * s0) * c2) := by
    rw [hatD2_def, hatC2_def, hatA0_def, hatA0Deriv_def]
    field_simp [h12_ne, h2d_ne]
    ring
  rw [hatGamma1Approx_def]
  change hatA0Deriv d * hatC0 s0 d + hatD1 s0 d * (c1 * hatA0 s0 d) +
      hatD2 s0 d * (c2 * (2 * hatA0 s0 d)) =
    hatA0Deriv d * (hatC0 s0 d + hatC1 s0 d * c1 + hatC2 s0 d * c2) -
      (2 / 3 : ℝ) * U2_10 * (1 - 4 * s0 - 4 * s0 ^ 2) / r * c1 -
      (-(1 / 6 : ℝ) * U2_20 * (1 + 2 * s0) * c2)
  rw [h1, h2]; ring

private lemma hatGammaOfEnergy_sub_s0_le {d s0 : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) (s : ℝ) :
    |hatGammaOfEnergy d (hatHCPCirc s0 0 d) s - s0| ≤ d := by
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE).1
  set g := hatGammaOfEnergy d (hatHCPCirc s0 0 d) s
  have hg_mem : g ∈ Set.Icc (0 : ℝ) 0.49 := by
    dsimp [g]; rw [hatGammaOfEnergy_def]; exact (hatGammaLevel_spec hd hE _).1
  have heq : hatHCPCirc g (hatHOfEnergy d (hatHCPCirc s0 0 d) s) d = hatHCPCirc s0 0 d := by
    dsimp [g]; rw [hatGammaOfEnergy_def]; exact (hatGammaLevel_spec hd hE _).2
  have hdiff : hatHAVCirc g d - hatHAVCirc s0 d =
      d * (hatHCP1Star s0 0 - hatHCP1Star g (hatHOfEnergy d (hatHCPCirc s0 0 d) s)) := by
    have hcp : hatHAVCirc g d + d * hatHCP1Star g (hatHOfEnergy d (hatHCPCirc s0 0 d) s) =
        hatHAVCirc s0 d + d * hatHCP1Star s0 0 := by
      rw [← hatHCPCirc_eq_add, ← hatHCPCirc_eq_add]; exact heq
    linarith
  rw [hatHAVCirc_sub_factored g s0 d] at hdiff
  have h1d : 1 ≤ 1 + d * U2_00 / 2 := by have := U2_00_pos; nlinarith [hd.1]
  have h1gs : 1 ≤ 1 + g + s0 := by linarith [hg_mem.1, hs0_49.1]
  have hden_ge : 12 ≤ 12 * (1 + d * U2_00 / 2) * (1 + g + s0) := by nlinarith
  have hnum_le : |d * (hatHCP1Star s0 0 - hatHCP1Star g (hatHOfEnergy d (hatHCPCirc s0 0 d) s))| ≤
      10 * d := by
    rw [abs_mul, abs_of_nonneg hd.1]
    have hst : |hatHCP1Star s0 0 - hatHCP1Star g (hatHOfEnergy d (hatHCPCirc s0 0 d) s)| ≤ 10 := by
      have hs1 := hatHCP1Star_abs_le hs0_49 (h := 0)
      have hs2 := hatHCP1Star_abs_le hg_mem (h := hatHOfEnergy d (hatHCPCirc s0 0 d) s)
      exact (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hst hd.1).trans (by linarith)
  have habs : 12 * |g - s0| ≤
      12 * (1 + d * U2_00 / 2) * (1 + g + s0) * |g - s0| :=
    mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
  have hfac_eq : 12 * (1 + d * U2_00 / 2) * (1 + g + s0) * |g - s0| =
      |d * (hatHCP1Star s0 0 - hatHCP1Star g (hatHOfEnergy d (hatHCPCirc s0 0 d) s))| := by
    have h1 := congrArg abs hdiff
    rw [show -12 * (1 + d * U2_00 / 2) * (1 + g + s0) * (g - s0) =
        -(12 * (1 + d * U2_00 / 2) * (1 + g + s0) * (g - s0)) by ring, abs_neg,
      abs_mul, abs_of_pos (by linarith)] at h1
    exact h1
  linarith [hd.1, habs, hfac_eq, hnum_le]

private lemma abs_le_of_deriv_bound {f err : ℝ → ℝ} {s C : ℝ} (hs : 0 ≤ s) (hf0 : f 0 = 0)
    (hf : ∀ t, HasDerivAt f (err t) t) (hbd : ∀ t ∈ Set.Icc (0 : ℝ) s, ‖err t‖ ≤ C) :
    |f s| ≤ C * s := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf t).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) s)
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hmvt
  exact hmvt

private lemma hatHOfEnergy_sub_hatH0_le {d s0 s : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d))
    (hs_range : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) :
    |hatHOfEnergy d (hatHCPCirc s0 0 d) s - hatA0 s0 d * s| ≤ 128 * d := by
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE).1
  let f : ℝ → ℝ := fun t ↦ hatHOfEnergy d (hatHCPCirc s0 0 d) t - hatA0 s0 d * t
  let err : ℝ → ℝ := fun t ↦
    -periodicF (hatGammaOfEnergy d (hatHCPCirc s0 0 d) t)
      (hatHOfEnergy d (hatHCPCirc s0 0 d) t) d - hatA0 s0 d
  have hf0 : f 0 = 0 := by dsimp [f]; rw [hatHOfEnergy_zero hd hE, mul_zero, sub_zero]
  have hf_deriv : ∀ t, HasDerivAt f (err t) t := fun t ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ hatA0 s0 d * u) (hatA0 s0 d) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (hatA0 s0 d)
    exact (hasDerivAt_hatHOfEnergy hd hE t).fun_sub hl
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) s, ‖err t‖ ≤ 8 * d := fun t _ ↦ by
    set g := hatGammaOfEnergy d (hatHCPCirc s0 0 d) t
    set h := hatHOfEnergy d (hatHCPCirc s0 0 d) t
    have hg_mem : g ∈ Set.Icc (0 : ℝ) 0.49 := by
      dsimp [g]; rw [hatGammaOfEnergy_def]; exact (hatGammaLevel_spec hd hE _).1
    have hg_diff := hatGammaOfEnergy_sub_s0_le hd hs0 hE t
    have hsq : 0.24 < Real.sqrt ((1 - 2 * g) * (3 + 2 * g)) := by
      exact Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith [hg_mem.1, hg_mem.2])
    have hB : |periodicB g d| ≤ 4 * d := by
      rw [periodicB_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_nonneg hd.1, abs_of_pos U2_10_pos, abs_of_pos (by linarith : 0 < Real.sqrt _),
        div_le_iff₀ (by linarith), U2_10_def]
      have hpoly : |1 - 4 * g - 4 * g ^ 2| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith [hg_mem.1, hg_mem.2]
      nlinarith [hd.1, hpoly]
    have hC : |periodicC g d| ≤ d := by
      rw [periodicC_def, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
        abs_of_nonneg hd.1, abs_of_pos U2_20_pos,
        abs_of_pos (by linarith [hg_mem.1] : 0 < 1 + 2 * g), U2_20_def]
      nlinarith [hd.1, hg_mem.2]
    have hA_diff : |hatA0 g d - hatA0 s0 d| ≤ 3 * d := by
      rw [hatA0_sub_eq, abs_mul]
      have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
      have ha_bd : |hatA0Deriv d| ≤ 3 := by
        rw [hatA0Deriv_def, abs_le, U2_00_def]; constructor <;> nlinarith [hd.1]
      exact (mul_le_mul ha_bd hg_diff (abs_nonneg _) (by norm_num)).trans (by linarith)
    have ha_g : periodicA g d = -hatA0 g d := by rw [hatA0_eq_neg_periodicA, neg_neg]
    rw [Real.norm_eq_abs]
    dsimp [err, g, h]
    rw [periodicF_def, ha_g]
    have hrew : -(-hatA0 g d + periodicB g d * Real.cos h + periodicC g d * Real.cos (2 * h)) -
        hatA0 s0 d = (hatA0 g d - hatA0 s0 d) - periodicB g d * Real.cos h -
        periodicC g d * Real.cos (2 * h) := by ring
    rw [hrew]
    have hd_nn : 0 ≤ d := hd.1
    have hBc : |periodicB g d * Real.cos h| ≤ 4 * d := by
      rw [abs_mul]
      exact (mul_le_mul hB (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans
        (by linarith)
    have hCc : |periodicC g d * Real.cos (2 * h)| ≤ d := by
      rw [abs_mul]
      exact (mul_le_mul hC (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans
        (by linarith)
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA_diff hBc))
      hCc)).trans (by linarith)
  have hmvt := abs_le_of_deriv_bound hs_range.1 hf0 hf_deriv hbd
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [hd.1, hs_range.2]

private lemma gFlux_lipschitz {s₁ s₀ h₁ h₀ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49)
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 0.49) :
    |(2 * U2_10 * Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁)) * (2 * s₁ + 1) * Real.sin h₁ +
        U2_20 * (1 - 2 * s₁) * (3 + 2 * s₁) * Real.sin (2 * h₁)) -
      (2 * U2_10 * Real.sqrt ((1 - 2 * s₀) * (3 + 2 * s₀)) * (2 * s₀ + 1) * Real.sin h₀ +
        U2_20 * (1 - 2 * s₀) * (3 + 2 * s₀) * Real.sin (2 * h₀))| ≤
      45 * |s₁ - s₀| + 6 * |h₁ - h₀| := by
  let g1 : ℝ → ℝ := fun s ↦ 2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1)
  let g2 : ℝ → ℝ := fun s ↦ U2_20 * (1 - 2 * s) * (3 + 2 * s)
  have hg1_bd : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, |g1 s| ≤ 4.4 := fun s hs ↦ by
    have hrad : (1 - 2 * s) * (3 + 2 * s) ≤ 3 := by nlinarith [hs.1, hs.2]
    have hsq : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ 2 :=
      (Real.sqrt_le_sqrt hrad).trans ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
    have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s) * (3 + 2 * s))
    have hU1 := U2_10_pos
    have h2s_nn : 0 ≤ 2 * s + 1 := by linarith [hs.1]
    have h12 : 2 * s + 1 ≤ 2 := by linarith [hs.2]
    have hmul : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) ≤ 4 :=
      (mul_le_mul hsq h12 h2s_nn (by norm_num)).trans (by norm_num)
    dsimp [g1]
    rw [abs_of_nonneg (by positivity), U2_10_def]
    linarith
  have hg2_bd : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, |g2 s| ≤ 0.75 := fun s hs ↦ by
    have hrad : 0 ≤ (1 - 2 * s) * (3 + 2 * s) := by nlinarith [hs.1, hs.2]
    dsimp [g2]; rw [abs_of_nonneg (by nlinarith [U2_20_pos]), U2_20_def]; nlinarith [hs.1, hs.2]
  have hrad_pos : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, 0 < (1 - 2 * s) * (3 + 2 * s) := fun s hs ↦ by
    nlinarith [hs.1, hs.2]
  have hg1_lip : |g1 s₁ - g1 s₀| ≤ 42 * |s₁ - s₀| := by
    let g1' : ℝ → ℝ := fun s ↦ 2 * U2_10 *
      ((((-4 - 8 * s) / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)))) * (2 * s + 1)) +
        Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * 2)
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, HasDerivAt g1 (g1' s) s := fun s hs ↦ by
      have hR : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) * (3 + 2 * t)) (-4 - 8 * s) s :=
        (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)).fun_mul
          ((hasDerivAt_const s (3 : ℝ)).fun_add ((hasDerivAt_id' s).const_mul 2))).congr_deriv
          (by ring)
      have hsq := hR.sqrt (hrad_pos s hs).ne'
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 s := by
        simpa using ((hasDerivAt_id' s).const_mul 2).add_const 1
      exact ((hsq.const_mul (2 * U2_10)).fun_mul hlin).congr_deriv (by dsimp [g1']; ring)
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, ‖g1' s‖ ≤ 42 := fun s hs ↦ by
      have hsq_lo : 0.24 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) :=
        Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith [hs.1, hs.2])
      have hsq_hi : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ 2 :=
        (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2] : (1 - 2 * s) * (3 + 2 * s) ≤ 3)).trans
          ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
      have hterm1 : |(-4 - 8 * s) / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) * (2 * s + 1)| ≤
          34 := by
        have h2s_nn : 0 ≤ 2 * s + 1 := by linarith [hs.1]
        have h2s_le : 2 * s + 1 ≤ 2 := by linarith [hs.2]
        have hsq2_pos : 0 < 2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := by linarith
        have hn1 : |-4 - 8 * s| ≤ 8 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have hq : |-4 - 8 * s| / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) ≤ 8 / 0.48 := by
          have hq1 : |-4 - 8 * s| / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) ≤
              8 / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) :=
            div_le_div_of_nonneg_right hn1 hsq2_pos.le
          have hq2 : (8 : ℝ) / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) ≤ 8 / 0.48 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          exact hq1.trans hq2
        rw [abs_mul, abs_div, abs_of_pos hsq2_pos, abs_of_nonneg h2s_nn]
        have hq_nn : 0 ≤ |-4 - 8 * s| / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) := by positivity
        nlinarith [mul_le_mul hq h2s_le h2s_nn (by norm_num)]
      have hterm2 : |Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * 2| ≤ 4 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s))),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hU1 := U2_10_pos
      rw [Real.norm_eq_abs]
      dsimp [g1']
      rw [abs_mul, abs_of_pos (by positivity), U2_10_def]
      have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      nlinarith
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) 0.49) hs₀ hs₁
    simpa only [Real.norm_eq_abs] using hm
  have hg2_lip : |g2 s₁ - g2 s₀| ≤ 2 * |s₁ - s₀| := by
    have heq : g2 s₁ - g2 s₀ = U2_20 * (-4 - 4 * (s₁ + s₀)) * (s₁ - s₀) := by dsimp [g2]; ring
    rw [heq, abs_mul, abs_mul, abs_of_pos U2_20_pos, U2_20_def]
    have hb : |-4 - 4 * (s₁ + s₀)| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hs₀.1, hs₀.2]
    nlinarith [abs_nonneg (s₁ - s₀)]
  have hs1_lip := Real.abs_sin_sub_sin_le h₁ h₀
  have hs2_lip : |Real.sin (2 * h₁) - Real.sin (2 * h₀)| ≤ 2 * |h₁ - h₀| := by
    simpa only [show 2 * h₁ - 2 * h₀ = 2 * (h₁ - h₀) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using Real.abs_sin_sub_sin_le (2 * h₁) (2 * h₀)
  have ht1 : |g1 s₁ * Real.sin h₁ - g1 s₀ * Real.sin h₀| ≤
      42 * |s₁ - s₀| + 4.4 * |h₁ - h₀| := by
    rw [show g1 s₁ * Real.sin h₁ - g1 s₀ * Real.sin h₀ =
        (g1 s₁ - g1 s₀) * Real.sin h₁ + g1 s₀ * (Real.sin h₁ - Real.sin h₀) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul hg1_lip (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans
        (by linarith)
    · rw [abs_mul]; exact mul_le_mul (hg1_bd s₀ hs₀) hs1_lip (abs_nonneg _) (by norm_num)
  have ht2 : |g2 s₁ * Real.sin (2 * h₁) - g2 s₀ * Real.sin (2 * h₀)| ≤
      2 * |s₁ - s₀| + 1.5 * |h₁ - h₀| := by
    rw [show g2 s₁ * Real.sin (2 * h₁) - g2 s₀ * Real.sin (2 * h₀) =
        (g2 s₁ - g2 s₀) * Real.sin (2 * h₁) + g2 s₀ * (Real.sin (2 * h₁) - Real.sin (2 * h₀))
        by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul hg2_lip (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans
        (by linarith)
    · rw [abs_mul]
      exact (mul_le_mul (hg2_bd s₀ hs₀) hs2_lip (abs_nonneg _) (by norm_num)).trans (by linarith)
  change |(g1 s₁ * Real.sin h₁ + g2 s₁ * Real.sin (2 * h₁)) -
      (g1 s₀ * Real.sin h₀ + g2 s₀ * Real.sin (2 * h₀))| ≤ _
  rw [show (g1 s₁ * Real.sin h₁ + g2 s₁ * Real.sin (2 * h₁)) -
      (g1 s₀ * Real.sin h₀ + g2 s₀ * Real.sin (2 * h₀)) =
      (g1 s₁ * Real.sin h₁ - g1 s₀ * Real.sin h₀) +
        (g2 s₁ * Real.sin (2 * h₁) - g2 s₀ * Real.sin (2 * h₀)) by ring]
  exact (abs_add_le _ _).trans (by linarith [ht1, ht2, abs_nonneg (s₁ - s₀), abs_nonneg (h₁ - h₀)])

private lemma periodicB_cos_lipschitz {s₁ s₀ h₁ h₀ d : ℝ} (hd : 0 ≤ d)
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 0.49) :
    |periodicB s₁ d * Real.cos h₁ - periodicB s₀ d * Real.cos h₀| ≤
      d * (1000 * |s₁ - s₀| + 4 * |h₁ - h₀|) := by
  let b1 : ℝ → ℝ := fun s ↦
    (2 / 3 : ℝ) * U2_10 * (1 - 4 * s - 4 * s ^ 2) / Real.sqrt ((1 - 2 * s) * (3 + 2 * s))
  have hb_eq : ∀ s, periodicB s d = d * b1 s := fun s ↦ by rw [periodicB_def]; dsimp [b1]; ring
  have hrad_pos : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, 0 < (1 - 2 * s) * (3 + 2 * s) := fun s hs ↦ by
    nlinarith [hs.1, hs.2]
  have hb1_bd : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, |b1 s| ≤ 4 := fun s hs ↦ by
    have hsq : 0.24 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith [hs.1, hs.2])
    have hpoly : |1 - 4 * s - 4 * s ^ 2| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
    dsimp [b1]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos U2_10_pos,
      abs_of_pos (by linarith : 0 < Real.sqrt _), div_le_iff₀ (by linarith), U2_10_def]
    nlinarith
  have hb1_lip : |b1 s₁ - b1 s₀| ≤ 1000 * |s₁ - s₀| := by
    let b1' : ℝ → ℝ := fun s ↦
      ((2 / 3 : ℝ) * U2_10 * (-4 - 8 * s) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) -
        ((2 / 3 : ℝ) * U2_10 * (1 - 4 * s - 4 * s ^ 2)) *
          ((-4 - 8 * s) / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))))) /
        Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ^ 2
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, HasDerivAt b1 (b1' s) s := fun s hs ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ 1 - 4 * t - 4 * t ^ 2) (-4 - 8 * s) s :=
        (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 4)).fun_sub
          ((hasDerivAt_pow 2 s).const_mul 4)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hR : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) * (3 + 2 * t)) (-4 - 8 * s) s :=
        (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)).fun_mul
          ((hasDerivAt_const s (3 : ℝ)).fun_add ((hasDerivAt_id' s).const_mul 2))).congr_deriv
          (by ring)
      have hsq := hR.sqrt (hrad_pos s hs).ne'
      have hs_ne : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hrad_pos s hs)).ne'
      exact ((hp.const_mul ((2 / 3 : ℝ) * U2_10)).fun_div hsq hs_ne).congr_deriv
        (by dsimp [b1'])
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 0.49, ‖b1' s‖ ≤ 1000 := fun s hs ↦ by
      have hrad := hrad_pos s hs
      set r := Real.sqrt ((1 - 2 * s) * (3 + 2 * s))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad
      have hs_sq : r ^ 2 = (1 - 2 * s) * (3 + 2 * s) := Real.sq_sqrt hrad.le
      have hr_lo : 0.06 ≤ (1 - 2 * s) * (3 + 2 * s) := by nlinarith [hs.1, hs.2]
      have hsq_lo : 0.24 < r := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
      have heq : b1' s = (2 / 3 : ℝ) * U2_10 *
          ((-4 - 8 * s) * (1 - 2 * s) * (3 + 2 * s) + (2 + 4 * s) * (1 - 4 * s - 4 * s ^ 2)) /
          (((1 - 2 * s) * (3 + 2 * s)) * r) := by
        dsimp [b1']
        rw [show Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) = r from rfl,
          show ((1 - 2 * s) * (3 + 2 * s)) * r = r ^ 2 * r by rw [hs_sq]]
        field_simp [hr_pos.ne']
        rw [hs_sq]; ring
      rw [Real.norm_eq_abs, heq, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num),
        abs_of_pos U2_10_pos, abs_of_pos (mul_pos hrad hr_pos),
        div_le_iff₀ (mul_pos hrad hr_pos)]
      have hnum : |(-4 - 8 * s) * (1 - 2 * s) * (3 + 2 * s) +
          (2 + 4 * s) * (1 - 4 * s - 4 * s ^ 2)| ≤ 32 := by
        rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
      have hden : (0.014 : ℝ) < (1 - 2 * s) * (3 + 2 * s) * r := by
        nlinarith [hr_lo, hsq_lo]
      rw [U2_10_def]
      nlinarith [hnum, hden]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd (convex_Icc (0 : ℝ) 0.49) hs₀ hs₁
    simpa only [Real.norm_eq_abs] using hm
  rw [hb_eq s₁, hb_eq s₀, show d * b1 s₁ * Real.cos h₁ - d * b1 s₀ * Real.cos h₀ =
      d * ((b1 s₁ - b1 s₀) * Real.cos h₁ + b1 s₀ * (Real.cos h₁ - Real.cos h₀)) by ring,
    abs_mul, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hd
  · rw [abs_mul]
    exact (mul_le_mul hb1_lip (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans
      (by linarith)
  · rw [abs_mul]
    exact mul_le_mul (hb1_bd s₀ hs₀) (Real.abs_cos_sub_cos_le h₁ h₀) (abs_nonneg _) (by norm_num)

lemma hatGammaOfEnergy_first_order {d s0 s : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d))
    (hs_range : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) :
    |hatGammaOfEnergy d (hatHCPCirc s0 0 d) s - (s0 + d * hatGamma1Approx s0 s d)| ≤
      1100 * d ^ 2 := by
  have hs0_sp := hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE
  have hs0_49 := hs0_sp.1
  let f : ℝ → ℝ :=
    fun t ↦ hatGammaOfEnergy d (hatHCPCirc s0 0 d) t - (s0 + d * hatGamma1Approx s0 t d)
  let err : ℝ → ℝ := fun t ↦
    -(d / 12) * ((2 * U2_10 * Real.sqrt ((1 - 2 * hatGammaOfEnergy d (hatHCPCirc s0 0 d) t) *
          (3 + 2 * hatGammaOfEnergy d (hatHCPCirc s0 0 d) t)) *
        (2 * hatGammaOfEnergy d (hatHCPCirc s0 0 d) t + 1) *
        Real.sin (hatHOfEnergy d (hatHCPCirc s0 0 d) t) +
        U2_20 * (1 - 2 * hatGammaOfEnergy d (hatHCPCirc s0 0 d) t) *
        (3 + 2 * hatGammaOfEnergy d (hatHCPCirc s0 0 d) t) *
        Real.sin (2 * hatHOfEnergy d (hatHCPCirc s0 0 d) t)) -
      (2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) *
        Real.sin (hatA0 s0 d * t) +
        U2_20 * (1 - 2 * s0) * (3 + 2 * s0) * Real.sin (2 * hatA0 s0 d * t)))
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [hs0_sp.2, hatGamma1Approx_zero (hatA0_ne_zero hs0_49.1 hd.1)]; ring
  have hf_deriv : ∀ t, HasDerivAt f (err t) t := fun t ↦ by
    have hd1 := hasDerivAt_hatGammaOfEnergy hd hE t
    have hd2 := ((hasDerivAt_hatGamma1Approx (s0 := s0) (s := t) (d := d)
      (hatA0_ne_zero hs0_49.1 hd.1)).const_mul d).const_add s0
    exact (hd1.fun_sub hd2).congr_deriv (by dsimp [err]; ring)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) s, ‖err t‖ ≤ 68 * d ^ 2 := fun t ht ↦ by
    have hg_mem : hatGammaOfEnergy d (hatHCPCirc s0 0 d) t ∈ Set.Icc (0 : ℝ) 0.49 := by
      rw [hatGammaOfEnergy_def]; exact (hatGammaLevel_spec hd hE _).1
    have hlip := gFlux_lipschitz hg_mem hs0_49 (h₁ := hatHOfEnergy d (hatHCPCirc s0 0 d) t)
      (h₀ := hatA0 s0 d * t)
    rw [show 2 * (hatA0 s0 d * t) = 2 * hatA0 s0 d * t by ring] at hlip
    have hg_diff := hatGammaOfEnergy_sub_s0_le hd hs0 hE t
    have hh_diff := hatHOfEnergy_sub_hatH0_le hd hs0 hE ⟨ht.1, ht.2.trans hs_range.2⟩
    have hd_nn : 0 ≤ d := hd.1
    rw [Real.norm_eq_abs]
    dsimp [err]
    rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hd_nn, abs_of_pos (by norm_num)]
    calc (d / 12) * |_ - _| ≤ (d / 12) * (45 * d + 6 * (128 * d)) :=
          mul_le_mul_of_nonneg_left (hlip.trans (by linarith)) (by positivity)
      _ ≤ 68 * d ^ 2 := by nlinarith
  have hmvt := abs_le_of_deriv_bound hs_range.1 hf0 hf_deriv hbd
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [sq_nonneg d, hs_range.2]

lemma hatHOfEnergy_first_order {d s0 s : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d))
    (hs_range : s ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) :
    |hatHOfEnergy d (hatHCPCirc s0 0 d) s -
      (hatH0Approx s0 s d + d * hatH1Approx s0 s d)| ≤ 64000 * d ^ 2 := by
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE).1
  let f : ℝ → ℝ := fun t ↦
    hatHOfEnergy d (hatHCPCirc s0 0 d) t - (hatH0Approx s0 t d + d * hatH1Approx s0 t d)
  let err : ℝ → ℝ := fun t ↦
    (-periodicF (hatGammaOfEnergy d (hatHCPCirc s0 0 d) t)
        (hatHOfEnergy d (hatHCPCirc s0 0 d) t) d) -
      (hatA0 s0 d + d * (hatA0Deriv d * hatGamma1Approx s0 t d -
        (2 / 3 : ℝ) * U2_10 * (1 - 4 * s0 - 4 * s0 ^ 2) /
            Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * Real.cos (hatA0 s0 d * t) -
          (-(1 / 6 : ℝ) * U2_20 * (1 + 2 * s0) * Real.cos (2 * hatA0 s0 d * t))))
  have hf0 : f 0 = 0 := by
    dsimp [f]; rw [hatHOfEnergy_zero hd hE, hatH0Approx_zero, hatH1Approx_zero]; ring
  have hf_deriv : ∀ t, HasDerivAt f (err t) t := fun t ↦ by
    have hd1 := hasDerivAt_hatHOfEnergy hd hE t
    have hd0 : HasDerivAt (fun u ↦ hatH0Approx s0 u d) (hatA0 s0 d) t := by
      simp_rw [hatH0Approx_def]
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (hatA0 s0 d)
    have hd2 := (hasDerivAt_hatH1Approx (s := t) hs0_49.1 hs0_49.2 hd.1).const_mul d
    exact hd1.fun_sub (hd0.fun_add hd2)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) s, ‖err t‖ ≤ 4000 * d ^ 2 := fun t ht ↦ by
    set g := hatGammaOfEnergy d (hatHCPCirc s0 0 d) t
    set h := hatHOfEnergy d (hatHCPCirc s0 0 d) t
    have hg_mem : g ∈ Set.Icc (0 : ℝ) 0.49 := by
      dsimp [g]; rw [hatGammaOfEnergy_def]; exact (hatGammaLevel_spec hd hE _).1
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := ⟨ht.1, ht.2.trans hs_range.2⟩
    have hg1 := hatGammaOfEnergy_first_order hd hs0 hE ht_mem
    have hg0 := hatGammaOfEnergy_sub_s0_le hd hs0 hE t
    have hh0 := hatHOfEnergy_sub_hatH0_le hd hs0 hE ht_mem
    have hsplit : err t =
        hatA0Deriv d * (g - (s0 + d * hatGamma1Approx s0 t d)) -
          (periodicB g d * Real.cos h - periodicB s0 d * Real.cos (hatA0 s0 d * t)) -
          (periodicC g d * Real.cos (2 * h) - periodicC s0 d * Real.cos (2 * hatA0 s0 d * t)) := by
      dsimp only [err]
      have ha_diff : -periodicA g d - hatA0 s0 d = hatA0Deriv d * (g - s0) := by
        rw [periodicA_def, hatA0_def, hatA0Deriv_def]; ring
      rw [periodicF_def, periodicB_def s0 d, periodicC_def s0 d]
      linear_combination ha_diff
    have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
    have ha_bd : |hatA0Deriv d| ≤ 2.1 := by
      rw [hatA0Deriv_def, abs_le, U2_00_def]; constructor <;> nlinarith [hd.1]
    have hterm1 : |hatA0Deriv d * (g - (s0 + d * hatGamma1Approx s0 t d))| ≤ 2310 * d ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul ha_bd hg1 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hterm2 : |periodicB g d * Real.cos h - periodicB s0 d * Real.cos (hatA0 s0 d * t)| ≤
        1520 * d ^ 2 := by
      have hlip := periodicB_cos_lipschitz hd.1 hg_mem hs0_49 (h₁ := h) (h₀ := hatA0 s0 d * t)
      exact hlip.trans (by nlinarith [hd.1, hg0, hh0])
    have hterm3 :
        |periodicC g d * Real.cos (2 * h) - periodicC s0 d * Real.cos (2 * hatA0 s0 d * t)| ≤
          60 * d ^ 2 := by
      have hd_nn : 0 ≤ d := hd.1
      have hp : 0 ≤ (1 / 6 : ℝ) * d := by positivity
      have hab_pre : |-(1 / 6 : ℝ) * d| = (1 / 6 : ℝ) * d := by
        rw [neg_mul, abs_neg, abs_of_nonneg hp]
      rw [periodicC_def, periodicC_def,
        show -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * g) * Real.cos (2 * h) -
            -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * s0) * Real.cos (2 * hatA0 s0 d * t) =
            -(1 / 6 : ℝ) * d * U2_20 * ((2 * (g - s0)) * Real.cos (2 * h) +
              (1 + 2 * s0) * (Real.cos (2 * h) - Real.cos (2 * hatA0 s0 d * t))) by ring,
        abs_mul, abs_mul, hab_pre, abs_of_pos U2_20_pos]
      have hcos2 :
          |Real.cos (2 * h) - Real.cos (2 * hatA0 s0 d * t)| ≤ 2 * |h - hatA0 s0 d * t| := by
        have hcs := Real.abs_cos_sub_cos_le (2 * h) (2 * hatA0 s0 d * t)
        rw [show 2 * h - 2 * hatA0 s0 d * t = 2 * (h - hatA0 s0 d * t) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcs
        exact hcs
      have hinner : |2 * (g - s0) * Real.cos (2 * h) +
            (1 + 2 * s0) * (Real.cos (2 * h) - Real.cos (2 * hatA0 s0 d * t))| ≤
          2 * d + 2 * (2 * (128 * d)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h2g : 2 * |g - s0| ≤ 2 * d := by linarith [hg0]
          exact (mul_le_mul h2g (Real.abs_cos_le_one _)
            (abs_nonneg _) (by positivity)).trans (by linarith [hd.1])
        · rw [abs_mul, abs_of_pos (by linarith [hs0_49.1] : 0 < 1 + 2 * s0)]
          have h12s : 1 + 2 * s0 ≤ 2 := by linarith [hs0_49.2]
          exact (mul_le_mul h12s hcos2 (abs_nonneg _)
            (by norm_num)).trans (by linarith [hh0])
      rw [U2_20_def]; nlinarith [hd.1]
    rw [Real.norm_eq_abs, hsplit]
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hterm1 hterm2))
      hterm3)).trans (by linarith [sq_nonneg d])
  have hmvt := abs_le_of_deriv_bound hs_range.1 hf0 hf_deriv hbd
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [sq_nonneg d, hs_range.2]

private lemma hatPeriod_asymptotic_aux {d s0 : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hE : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) * |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| -
        2 * Real.pi| ≤ 66000 * d ^ 2 := by
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE).1
  set Ehat := hatHCPCirc s0 0 d
  set T := hatPeriodOfEnergy d Ehat
  have hT_pos := hatPeriodOfEnergy_pos hd hE
  have hT_le := (hatPeriodOfEnergy_bounds hd hE).2
  have hHT : hatHOfEnergy d Ehat T = -2 * Real.pi := by
    have := hatHOfEnergy_add_period hd hE 0
    rwa [zero_add, hatHOfEnergy_zero hd hE, zero_sub, ← neg_mul] at this
  have h1 := hatHOfEnergy_sub_hatH0_le hd hs0 hE ⟨hT_pos.le, hT_le⟩
  have h2 := hatHOfEnergy_first_order hd hs0 hE ⟨hT_pos.le, hT_le⟩
  rw [hHT] at h1 h2
  have hsin1 : |Real.sin (hatA0 s0 d * T)| ≤ 128 * d := by
    have hsub := Real.abs_sin_sub_sin_le (hatA0 s0 d * T) (-2 * Real.pi)
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero,
      sub_zero] at hsub
    refine hsub.trans ?_
    rw [show hatA0 s0 d * T - -(2 * Real.pi) = -(-2 * Real.pi - hatA0 s0 d * T) by ring, abs_neg]
    exact h1
  have hsin2 : |Real.sin (2 * hatA0 s0 d * T)| ≤ 256 * d := by
    have hsub := Real.abs_sin_sub_sin_le (2 * hatA0 s0 d * T) (-2 * (2 * Real.pi))
    have hs4 : Real.sin (-2 * (2 * Real.pi)) = 0 := by
      rw [show (-2 : ℝ) * (2 * Real.pi) = -(2 * (2 * Real.pi)) by ring, Real.sin_neg,
        show 2 * (2 * Real.pi) = 0 + (2 : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero, neg_zero]
    rw [hs4, sub_zero] at hsub
    refine hsub.trans ?_
    rw [show 2 * hatA0 s0 d * T - -2 * (2 * Real.pi) =
        (-2) * (-2 * Real.pi - hatA0 s0 d * T) by ring, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq : 0.24 < Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; nlinarith [hs0_49.1, hs0_49.2])
  have ha0_ge : 1 ≤ |hatA0 s0 d| := by
    have ha_neg := hatA0_neg hs0_49.1 hd.1
    rw [abs_of_neg (by linarith [hs0_49.1])]
    linarith [hs0_49.1]
  have hD1 : |hatD1 s0 d| ≤ 10 := by
    have hsq_pos : 0 < Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) := by linarith
    have hden_pos : 0 < 3 * |hatA0 s0 d| * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) := by
      positivity
    rw [hatD1_def]
    simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos U2_10_pos,
      abs_of_pos hsq_pos]
    rw [div_le_iff₀ hden_pos]
    have hpoly : |(1 + 2 * s0) ^ 2| ≤ 5 := by
      rw [abs_le]; constructor <;> nlinarith [hs0_49.1, hs0_49.2]
    rw [U2_10_def]; nlinarith [ha0_ge]
  have hD2 : |hatD2 s0 d| ≤ 0.2 := by
    have h12_pos : 0 < 1 + 2 * s0 := by linarith [hs0_49.1]
    have hden_pos : 0 < 24 * |hatA0 s0 d| * (1 + 2 * s0) := by positivity
    rw [hatD2_def]
    simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos U2_20_pos,
      abs_of_pos h12_pos]
    rw [div_le_iff₀ hden_pos]
    have hpoly : |5 + 4 * s0 + 4 * s0 ^ 2| ≤ 8 := by
      rw [abs_le]; constructor <;> nlinarith [hs0_49.1, hs0_49.2]
    rw [U2_20_def]; nlinarith [ha0_ge, hs0_49.1]
  have hosc : |d * (hatD1 s0 d * Real.sin (hatA0 s0 d * T) +
        hatD2 s0 d * Real.sin (2 * hatA0 s0 d * T))| ≤ 1400 * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg hd.1]
    have h1' : |hatD1 s0 d * Real.sin (hatA0 s0 d * T)| ≤ 1280 * d := by
      rw [abs_mul]
      exact (mul_le_mul hD1 hsin1 (abs_nonneg _) (by norm_num)).trans (by linarith [hd.1])
    have h2' : |hatD2 s0 d * Real.sin (2 * hatA0 s0 d * T)| ≤ 52 * d := by
      rw [abs_mul]
      exact (mul_le_mul hD2 hsin2 (abs_nonneg _) (by norm_num)).trans (by linarith [hd.1])
    have hin := (abs_add_le _ _).trans (add_le_add h1' h2')
    nlinarith [hd.1]
  have hfreq_neg : hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d < 0 := by
    have ha := hatA0_neg hs0_49.1 hd.1
    have hC0_nn : 0 ≤ hatC0 s0 d := by
      rw [hatC0_eq_hatHCP1Star_div (hatA0_ne_zero hs0_49.1 hd.1), hatHCP1Star_def, Real.cos_zero,
        show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
      have hU1 := U2_10_pos; have hU2 := U2_20_pos
      have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
      have h2s_nn : 0 ≤ 2 * s0 + 1 := by linarith [hs0_49.1]
      have hrad : 0 ≤ (1 - 2 * s0) * (3 + 2 * s0) :=
        mul_nonneg (by linarith [hs0_49.2]) (by linarith [hs0_49.1])
      have ht1 : 0 ≤ 2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) := by
        positivity
      have ht2 : 0 ≤ (U2_20 / 2) * (1 - 2 * s0) * (3 + 2 * s0) := by
        rw [mul_assoc]; exact mul_nonneg (by positivity) hrad
      have hnum : -2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) -
          U2_20 / 2 * (1 - 2 * s0) * (3 + 2 * s0) ≤ 0 := by linarith
      exact div_nonneg_of_nonpos hnum (by linarith)
    have hDa_neg : hatA0Deriv d ≤ -2 := by rw [hatA0Deriv_def]; nlinarith [hd.1, U2_00_pos]
    have hterm_le : d * hatA0Deriv d * hatC0 s0 d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hd.1 (hDa_neg.trans (by norm_num))) hC0_nn
    linarith [hs0_49.1]
  have heq_abs : T * |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| - 2 * Real.pi =
      (-2 * Real.pi - (hatH0Approx s0 T d + d * hatH1Approx s0 T d)) +
        d * (hatD1 s0 d * Real.sin (hatA0 s0 d * T) +
          hatD2 s0 d * Real.sin (2 * hatA0 s0 d * T)) := by
    rw [abs_of_neg hfreq_neg, hatH0Approx_def, hatH1Approx_def]; ring
  rw [heq_abs]
  exact (abs_add_le _ _).trans (by linarith [h2, hosc, sq_nonneg d])

/-- Proposition `\ref{prop:firstaproximation_periodic}` and `\eqref{formula_period_theorem}`:
first-order `\delta`-approximation of `(0, \Gamma(t; L), 0, h(t; L))` and its period
`\mathcal{T}(\Gamma_0; L)` uniformly for `L \in (0, L_{\max}]` and `\Gamma_0 \in [0, L/2)`
satisfying `\eqref{initial_condition_property}`. -/
theorem prop_firstaproximation_periodic :
    ∃ Cstar Mstar : ℝ, 0 < Cstar ∧ 0 < Mstar ∧
      ∀ (L Γ0 : ℝ), L ∈ Set.Ioc 0 LMax → Γ0 ∈ Set.Ico 0 (L / 2) →
        calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) →
        let E := calHCP L 0 Γ0 0 0
        let hatGamma0 := Γ0 / L
        let d := delta L
        Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
          (∀ t ∈ Set.Icc 0 (orbitPeriod L E),
            |orbitGamma L E t - (Γ0 + L * d *
                hatGamma1Approx hatGamma0 ((3 * rho0 / (4 * L ^ 7)) * t) d)| ≤
              L * Cstar * d ^ 2 ∧
            |orbitH L E t - (hatH0Approx hatGamma0 ((3 * rho0 / (4 * L ^ 7)) * t) d +
                d * hatH1Approx hatGamma0 ((3 * rho0 / (4 * L ^ 7)) * t) d)| ≤
              Cstar * d ^ 2) ∧
          orbitPeriod L E = (4 * L ^ 7 / (3 * rho0)) *
            ((2 * Real.pi + d ^ 2 * hatPeriod2Remainder hatGamma0 d) /
              |hatA0 hatGamma0 d + d * hatA0Deriv d * hatC0 hatGamma0 d|) ∧
          |hatPeriod2Remainder hatGamma0 d| ≤ Mstar := by
  refine ⟨64000, 66000, by norm_num, by norm_num, fun L Γ0 hL hΓ0 hE_mem ↦ ?_⟩
  have hd := delta_pos_and_le_deltaMax hL
  have hl := hL.1; have hr := rho0_pos
  let s0 := Γ0 / L
  let d := delta L
  have hd_pos : 0 < d := hd.1
  have hs0 : s0 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg hΓ0.1 hl.le, (div_le_iff₀ hl).mpr (by linarith [hΓ0.2])⟩
  have hE_eq : calHCP L 0 Γ0 0 0 = (rho0 / (16 * L ^ 6)) * hatHCPCirc s0 0 d := by
    simpa [s0, mul_div_cancel₀ _ hl.ne'] using
      calHCPCirc_eq_hatHCPCirc (L := L) (s := s0) (h := 0) hl
  have hE_scaled : (16 * L ^ 6 / rho0) * calHCP L 0 Γ0 0 0 = hatHCPCirc s0 0 d := by
    rw [hE_eq]; field_simp [hr.ne', hl.ne']
  have hEhat : hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) := by
    rw [← hE_scaled]
    have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
    have hlo := mul_le_mul_of_nonneg_left hE_mem.1 hk
    have hhi := mul_le_mul_of_nonneg_left hE_mem.2 hk
    rw [EMin_eq hl] at hlo; rw [EMax_eq hl] at hhi
    have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
        hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
    have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
        hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
    exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem ⟨hd_pos.le, hd.2⟩ hs0 hEhat).1
  have hΓ0_49 : Γ0 ∈ Set.Icc 0 (0.49 * L) :=
    ⟨hΓ0.1, (div_le_iff₀ hl).mp hs0_49.2⟩
  refine ⟨hΓ0_49, fun t ht ↦ ?_, ?_, ?_⟩
  · have hs_le : (3 * rho0 / (4 * L ^ 7)) * t ≤ 4 * Real.pi := by
      have hT_le := (orbitPeriod_bounds hL hE_mem).2
      have h1 : (3 * rho0 / (4 * L ^ 7)) * t ≤
          (3 * rho0 / (4 * L ^ 7)) * ((4 * L ^ 7 / (3 * rho0)) * (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (ht.2.trans hT_le) (by positivity)
      rwa [show (3 * rho0 / (4 * L ^ 7)) * ((4 * L ^ 7 / (3 * rho0)) * (4 * Real.pi)) =
          4 * Real.pi by field_simp [hr.ne', hl.ne']] at h1
    have hs_mem : (3 * rho0 / (4 * L ^ 7)) * t ∈ Set.Icc (0 : ℝ) (4 * Real.pi) :=
      ⟨mul_nonneg (by positivity) ht.1, hs_le⟩
    have hG := hatGammaOfEnergy_first_order ⟨hd_pos.le, hd.2⟩ hs0 hEhat hs_mem
    have hH := hatHOfEnergy_first_order ⟨hd_pos.le, hd.2⟩ hs0 hEhat hs_mem
    rw [orbitGamma_def, orbitH_def, hE_scaled]
    refine ⟨?_, ?_⟩
    · have heq : L * hatGammaOfEnergy d (hatHCPCirc s0 0 d) ((3 * rho0 / (4 * L ^ 7)) * t) -
          (Γ0 + L * d * hatGamma1Approx s0 ((3 * rho0 / (4 * L ^ 7)) * t) d) =
          L * (hatGammaOfEnergy d (hatHCPCirc s0 0 d) ((3 * rho0 / (4 * L ^ 7)) * t) -
            (s0 + d * hatGamma1Approx s0 ((3 * rho0 / (4 * L ^ 7)) * t) d)) := by
        dsimp [s0]; field_simp [hl.ne']
      rw [heq, abs_mul, abs_of_pos hl]
      have hle : L * |hatGammaOfEnergy d (hatHCPCirc s0 0 d) ((3 * rho0 / (4 * L ^ 7)) * t) -
            (s0 + d * hatGamma1Approx s0 ((3 * rho0 / (4 * L ^ 7)) * t) d)| ≤
          L * (1100 * d ^ 2) := mul_le_mul_of_nonneg_left hG hl.le
      have hsqd : 0 ≤ d ^ 2 := sq_nonneg d
      have hbd : L * (1100 * d ^ 2) ≤ L * 64000 * d ^ 2 := by nlinarith
      linarith
    · exact hH
  · have hfreq_ne : |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d| ≠ 0 := by
      have haux := hatA0_neg hs0_49.1 hd_pos.le
      have hDa_neg : hatA0Deriv d < 0 := by rw [hatA0Deriv_def]; nlinarith [hd_pos.le, U2_00_pos]
      have hC0_nn : 0 ≤ hatC0 s0 d := by
        rw [hatC0_eq_hatHCP1Star_div (hatA0_ne_zero hs0_49.1 hd_pos.le), hatHCP1Star_def,
          Real.cos_zero, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero, mul_one, mul_one]
        have hU1 := U2_10_pos; have hU2 := U2_20_pos
        have hsq_nn := Real.sqrt_nonneg ((1 - 2 * s0) * (3 + 2 * s0))
        have h2s_nn : 0 ≤ 2 * s0 + 1 := by linarith [hs0_49.1]
        have hrad : 0 ≤ (1 - 2 * s0) * (3 + 2 * s0) :=
          mul_nonneg (by linarith [hs0_49.2]) (by linarith [hs0_49.1])
        have ht1 : 0 ≤ 2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) := by
          positivity
        have ht2 : 0 ≤ (U2_20 / 2) * (1 - 2 * s0) * (3 + 2 * s0) := by
          rw [mul_assoc]; exact mul_nonneg (by positivity) hrad
        have hnum : -2 * U2_10 * Real.sqrt ((1 - 2 * s0) * (3 + 2 * s0)) * (2 * s0 + 1) -
            U2_20 / 2 * (1 - 2 * s0) * (3 + 2 * s0) ≤ 0 := by linarith
        exact div_nonneg_of_nonpos hnum (by linarith)
      have hterm_le : d * hatA0Deriv d * hatC0 s0 d ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd_pos.le hDa_neg.le)
          hC0_nn
      exact (abs_pos.mpr (by linarith [hs0_49.1])).ne'
    change orbitPeriod L (calHCP L 0 Γ0 0 0) = (4 * L ^ 7 / (3 * rho0)) *
      ((2 * Real.pi + d ^ 2 * hatPeriod2Remainder s0 d) /
        |hatA0 s0 d + d * hatA0Deriv d * hatC0 s0 d|)
    rw [orbitPeriod_def, hE_scaled, hatPeriod2Remainder]
    split_ifs with hd0
    · exfalso; exact hd_pos.ne' hd0
    · congr 1; field_simp [hfreq_ne, hd0]; ring
  · change |hatPeriod2Remainder s0 d| ≤ 66000
    rw [hatPeriod2Remainder]; split_ifs with hd0
    · norm_num
    · have hbd := hatPeriod_asymptotic_aux ⟨hd_pos.le, hd.2⟩ hs0 hEhat
      rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos hd_pos)]
      exact hbd

/-- First-order period expansion (Remark `\ref{rem:period}`):
`\widehat{\mathcal{T}}(\hat{\Gamma}_0; \delta) =`
`\frac{2\pi}{1 + 2\hat{\Gamma}_0} + \mathcal{O}(\delta)`. -/
theorem hatPeriodOfEnergy_first_order :
    ∃ M : ℝ, 0 < M ∧
      ∀ (d s0 : ℝ), d ∈ Set.Icc 0 deltaMax → s0 ∈ Set.Icc (0 : ℝ) (1 / 2) →
        hatHCPCirc s0 0 d ∈ Set.Icc (hatEMin d) (hatEMax d) →
        |hatPeriodOfEnergy d (hatHCPCirc s0 0 d) - 2 * Real.pi / (1 + 2 * s0)| ≤ M * d := by
  refine ⟨10000, by norm_num, fun d s0 hd hs0 hE ↦ ?_⟩
  have hs0_49 := (hatGamma0_mem_Icc_49_of_hatE_mem hd hs0 hE).1
  set T := hatPeriodOfEnergy d (hatHCPCirc s0 0 d)
  have hT_le := (hatPeriodOfEnergy_bounds hd hE).2
  have hT_pos := hatPeriodOfEnergy_pos hd hE
  have h1 := hatHOfEnergy_sub_hatH0_le hd hs0 hE ⟨hT_pos.le, hT_le⟩
  have hHT : hatHOfEnergy d (hatHCPCirc s0 0 d) T = -2 * Real.pi := by
    have := hatHOfEnergy_add_period hd hE 0
    rwa [zero_add, hatHOfEnergy_zero hd hE, zero_sub, ← neg_mul] at this
  rw [hHT] at h1
  have h12 : 1 ≤ 1 + 2 * s0 := by linarith [hs0_49.1]
  have h12_le : 1 + 2 * s0 ≤ 2 := by linarith [hs0_49.2]
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hdiff_a0 : hatA0 s0 d + (1 + 2 * s0) = -d * (1 + 2 * s0) * U2_00 / 2 := by
    rw [hatA0_def]; ring
  have hnum : |T * (1 + 2 * s0) - 2 * Real.pi| ≤ 144 * d := by
    have heq : T * (1 + 2 * s0) - 2 * Real.pi =
        (-2 * Real.pi - hatA0 s0 d * T) + T * (hatA0 s0 d + (1 + 2 * s0)) := by ring
    rw [heq]
    have hT_pi : T ≤ 16 := hT_le.trans (by linarith [Real.pi_lt_four])
    have hta : |T * (hatA0 s0 d + (1 + 2 * s0))| ≤ 16 * d := by
      have hnn : 0 ≤ d * (1 + 2 * s0) * U2_00 / 2 := by
        have := U2_00_pos; have := hd.1; positivity
      have hab : |-d * (1 + 2 * s0) * U2_00 / 2| = d * (1 + 2 * s0) * U2_00 / 2 := by
        rw [show -d * (1 + 2 * s0) * U2_00 / 2 = -(d * (1 + 2 * s0) * U2_00 / 2) by ring,
          abs_neg, abs_of_nonneg hnn]
      rw [hdiff_a0, abs_mul, abs_of_pos hT_pos, hab, U2_00_def]
      have hprod : d * (1 + 2 * s0) * 0.762646 / 2 ≤ d := by nlinarith [hd.1, h12_le]
      nlinarith [hT_pi, hd.1]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show T - 2 * Real.pi / (1 + 2 * s0) = (T * (1 + 2 * s0) - 2 * Real.pi) / (1 + 2 * s0) by
      field_simp [(by linarith : 1 + 2 * s0 ≠ 0)],
    abs_div, abs_of_pos (by linarith : 0 < 1 + 2 * s0)]
  have hdiv : 144 * d / (1 + 2 * s0) ≤ 144 * d := div_le_self (by linarith [hd.1]) h12
  exact (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 + 2 * s0)).trans
    (by linarith [hd.1, hdiv])

/-! ### Section 4: Joint Non-Vacuity on Galileo Satellite Orbits -/

/-- Non-vacuity witness: Galileo circular orbit at `L = LGalileo` and `\hat{\Gamma}_0 = 0.058788`
(`a = 29600 km`) admits simultaneous existence of a coplanar periodic orbit, energy-matched
averaged action, and uniform first-order asymptotic approximation. -/
theorem nonvacuity_galileo_periodic_orbit :
    ∃ (L Γ0 : ℝ), L ∈ Set.Ioc 0 LMax ∧ Γ0 ∈ Set.Icc 0 (0.49 * L) ∧
      calHCP L 0 Γ0 0 0 ∈ Set.Icc (EMin L) (EMax L) ∧
      0 < orbitPeriod L (calHCP L 0 Γ0 0 0) ∧
      Γ0 < GammaAVOfEnergy L (calHCP L 0 Γ0 0 0) := by
  let LG := LGalileo
  have hL_mem : LG ∈ Set.Ioc 0 LMax := ⟨LGalileo_pos, LGalileo_mem.2⟩
  have hL_pos : 0 < LG := LGalileo_pos
  have hd := delta_pos_and_le_deltaMax hL_mem
  let dGal := delta LG
  have hd_lt : dGal < 0.12 :=
    lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hE_hat : hatHCPCirc 0.058788 0 dGal ∈
      Set.Icc (hatEMin dGal) (hatEMax dGal) := by
    have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hmax : 0.6 < hatEMax dGal := by
      rw [hatEMax_def, hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_zero,
        show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
      have hsq0 : 0 ≤ Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) := Real.sqrt_nonneg _
      have hsq0' : Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) < 2 := by simpa using hsq3
      nlinarith [hd.1, hd_lt]
    have hmin : hatEMin dGal < -7 := by
      rw [hatEMin_def, hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_pi,
        Real.cos_two_pi]
      have hsq49_nn := Real.sqrt_nonneg ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49))
      have hsq49_lt : Real.sqrt ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49)) < 1 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith [hd.1, hd_lt]
    have hsq_nn : 0 ≤ Real.sqrt ((1 - 2 * (0.058788 : ℝ)) * (3 + 2 * 0.058788)) :=
      Real.sqrt_nonneg _
    have hsq_lt : Real.sqrt ((1 - 2 * (0.058788 : ℝ)) * (3 + 2 * 0.058788)) < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_zero,
      show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
    constructor <;> nlinarith [hd.1, hd_lt]
  have hE : calHCP LG 0 (LG * 0.058788) 0 0 ∈
      Set.Icc (EMin LG) (EMax LG) := by
    have hk : 0 ≤ rho0 / (16 * LG ^ 6) := by positivity [rho0_pos]
    have h1 := calHCPCirc_eq_hatHCPCirc (L := LG) (s := 0.058788) (h := 0) hL_pos
    change calHCP LG 0 (LG * 0.058788) 0 0 = _ at h1
    rw [h1, EMin_eq hL_pos, EMax_eq hL_pos]
    exact ⟨mul_le_mul_of_nonneg_left hE_hat.1 hk, mul_le_mul_of_nonneg_left hE_hat.2 hk⟩
  refine ⟨LG, LG * 0.058788, hL_mem,
    ⟨by positivity, by nlinarith⟩, hE, orbitPeriod_pos hL_mem hE, ?_⟩
  set E := calHCP LG 0 (LG * 0.058788) 0 0
  have hAV := GammaAVOfEnergy_spec hL_mem hE
  let sAV := GammaAVOfEnergy LG E / LG
  have hsAV : sAV ∈ Set.Icc (0 : ℝ) 0.49 :=
    ⟨div_nonneg hAV.1.1 hL_pos.le, (div_le_iff₀ hL_pos).mpr (by linarith [hAV.1.2])⟩
  have hs0 : (0.058788 : ℝ) ∈ Set.Icc (0 : ℝ) 0.49 := by norm_num
  have hHAV_eq : hatHAVCirc sAV dGal = (16 * LG ^ 6 / rho0) * E := by
    have h1 := calHAV_eq_hatHAVCirc (L := LG) (s := sAV) hL_pos.ne'
    rw [show LG * sAV = GammaAVOfEnergy LG E by dsimp [sAV]; field_simp [hL_pos.ne'],
      hAV.2] at h1
    rw [h1]; dsimp [dGal]; field_simp [rho0_pos.ne', hL_pos.ne']
  have hHCP_eq : hatHCPCirc 0.058788 0 dGal = (16 * LG ^ 6 / rho0) * E := by
    have h1 := calHCPCirc_eq_hatHCPCirc (L := LG) (s := 0.058788) (h := 0) hL_pos
    change calHCP LG 0 (LG * 0.058788) 0 0 = _ at h1
    rw [show calHCP LG 0 (LG * 0.058788) 0 0 = E from rfl] at h1
    rw [h1]; dsimp [dGal]; field_simp [rho0_pos.ne', hL_pos.ne']
  have hstar_neg : hatHCP1Star 0.058788 0 < 0 := by
    rw [hatHCP1Star_def, Real.cos_zero, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
    have hU1 := U2_10_pos; have hU2 := U2_20_pos
    have hsq := Real.sqrt_nonneg ((1 - 2 * (0.058788 : ℝ)) * (3 + 2 * 0.058788))
    nlinarith
  have hlt_E : hatHAVCirc sAV dGal < hatHAVCirc 0.058788 dGal := by
    have hd_pos : 0 < dGal := hd.1
    rw [hHAV_eq, ← hHCP_eq, hatHCPCirc_eq_add]
    nlinarith [mul_neg_of_pos_of_neg hd_pos hstar_neg]
  have hs_lt : (0.058788 : ℝ) < sAV := by
    by_contra hle
    push Not at hle
    have := (hatHAVCirc_strictAntiOn dGal hd.1.le).antitoneOn hsAV hs0 hle
    linarith
  have hmul : LG * 0.058788 < LG * sAV := mul_lt_mul_of_pos_left hs_lt hL_pos
  rwa [show LG * sAV = GammaAVOfEnergy LG E by
    dsimp [sAV]; field_simp [hL_pos.ne']] at hmul

end Papers.arxiv_2405_14593

end
