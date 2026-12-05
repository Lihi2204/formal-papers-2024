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
public import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gravitational Reheating Formulas and Bounds in Oscillating Backgrounds

Formalization of Section II of `arXiv:2411.01671v1` ("Gravitational reheating formulas and bounds
in oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), deriving exact and
asymptotic gravitational reheating temperatures and bounds under standard Lean axioms.

## Source correspondence

* `main.tex` (arXiv:2411.01671v1), Section II (`main.tex:133-163`,
  `244-477`): effective EoS and `n > 2` viability; Section II.A Eqs. `(15)`–`(30)` (pre-domination
  formulas Eqs. `(19)`–`(30)`); Section II.B Eqs. `(31)`–`(39)` and remarks.

## Formalization notes

* Eqs. `(38)`–`(39)` (`main.tex:466-472`) write `4 Θ₂²` inside the square root in `G_∞` and
  `T_reh(∞)`, whereas `y² + y = Θ₂ Θ₁⁻²` yields `4 Θ₂ Θ₁²`; `scaleRatioAfterInfty` and
  `reheatingTempAfterInfty` use the corrected term and match the `n → ∞` limit of
  `reheatingTempAfter`.
* `main.tex:475` writes `G₃(Θ₁ Θ₂⁻³)` instead of `G₃(Θ₂ Θ₁⁻³)` (`2n/(n-1) = 3` at `n = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2411_01671

/-! ### Effective Equation of State and Viability -/

section Viability

/-- Background scaling exponent exceeds `4` iff the effective equation of state exceeds
`1 / 3`. -/
theorem bgScalingExponent_gt_four_iff (n : ℝ) :
    4 < bgScalingExponent n ↔ 1 / 3 < effectiveEoS n := by
  rw [bgScalingExponent_apply]; constructor <;> intro h <;> linarith

/-- Effective equation-of-state parameter exceeds `1 / 3` iff `2 < n`, for `-1 < n`. -/
theorem effectiveEoS_gt_one_third_iff {n : ℝ} (hn : -1 < n) :
    1 / 3 < effectiveEoS n ↔ 2 < n := by
  rw [effectiveEoS_apply, lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- Under `-1 < n`, the background scaling exponent exceeds `4` iff `2 < n`. -/
theorem bgScalingExponent_gt_four_iff_two_lt {n : ℝ} (hn : -1 < n) :
    4 < bgScalingExponent n ↔ 2 < n :=
  (bgScalingExponent_gt_four_iff n).trans (effectiveEoS_gt_one_third_iff hn)

/-- For `2 < n` and `0 < aEND < a`, background energy density dilutes faster than radiation. -/
theorem bgScaling_lt_radiation_of_two_lt {n aEND a : ℝ} (hn : 2 < n) (haEND : 0 < aEND)
    (ha : aEND < a) :
    (aEND / a) ^ bgScalingExponent n < (aEND / a) ^ (4 : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_gt (div_pos haEND (lt_trans haEND ha))
    ((div_lt_one (lt_trans haEND ha)).mpr ha)
    ((bgScalingExponent_gt_four_iff_two_lt (by linarith)).mpr hn)

/-- At `n = 1`, the effective equation-of-state parameter vanishes (matter-like scaling). -/
theorem effectiveEoS_one : effectiveEoS 1 = 0 := by rw [effectiveEoS_apply]; norm_num

/-- At `n = 1`, the background scaling exponent equals `3`. -/
theorem bgScalingExponent_one : bgScalingExponent 1 = 3 := by
  rw [bgScalingExponent_apply, effectiveEoS_one]; norm_num

/-- At the quartic boundary `n = 2`, the effective equation-of-state parameter equals `1 / 3`. -/
theorem effectiveEoS_two : effectiveEoS 2 = 1 / 3 := by rw [effectiveEoS_apply]; norm_num

/-- At the quartic boundary `n = 2`, the background scaling exponent equals `4`. -/
theorem bgScalingExponent_two : bgScalingExponent 2 = 4 := by
  rw [bgScalingExponent_apply, effectiveEoS_two]; norm_num

/-- Background scaling evolution identity in rational exponent form `6 * n / (n + 1)`. -/
theorem bgEnergyEvolution_eq (ρBEND aEND a : ℝ) {n : ℝ} (hn : n + 1 ≠ 0) :
    ρBEND * (aEND / a) ^ bgScalingExponent n = ρBEND * (aEND / a) ^ (6 * n / (n + 1)) := by
  rw [bgScalingExponent_eq hn]

end Viability

/-! ### Decay Before the End of Background Domination -/

section DecayBefore

/-- Reheating temperature from background and produced-particle energy densities at decay end. -/
noncomputable def reheatingTempFromDensities (gReh ρDec ρBDec n : ℝ) : ℝ :=
  stefanBoltzmannPrefactor gReh * ρDec ^ ((1 : ℝ) / 4) *
    (ρDec / ρBDec) ^ ((n + 1) / (2 * (n - 2)))

/-- Function-level unfolding of `reheatingTempFromDensities`. -/
lemma reheatingTempFromDensities_def :
    reheatingTempFromDensities = fun gReh ρDec ρBDec n ↦
      stefanBoltzmannPrefactor gReh * ρDec ^ ((1 : ℝ) / 4) *
        (ρDec / ρBDec) ^ ((n + 1) / (2 * (n - 2))) := rfl

/-- Pointwise evaluation of `reheatingTempFromDensities`. -/
@[simp, grind =]
lemma reheatingTempFromDensities_apply (gReh ρDec ρBDec n : ℝ) :
    reheatingTempFromDensities gReh ρDec ρBDec n =
      stefanBoltzmannPrefactor gReh * ρDec ^ ((1 : ℝ) / 4) *
        (ρDec / ρBDec) ^ ((n + 1) / (2 * (n - 2))) := rfl

/-- Scale-factor ratio `a_dec / a_end` at equality of background and radiation energy
densities. -/
theorem decay_to_dominationEnd_ratio {r ρDec ρBDec n : ℝ} (hr : 0 < r) (hρ : 0 < ρDec)
    (hB : 0 < ρBDec) (hn1 : n + 1 ≠ 0) (hn2 : n - 2 ≠ 0) :
    ρBDec * r ^ (6 * n / (n + 1)) = ρDec * r ^ (4 : ℝ) ↔
      r = (ρDec / ρBDec) ^ ((n + 1) / (2 * (n - 2))) := by
  have hsub : 6 * n / (n + 1) - 4 = 2 * (n - 2) / (n + 1) := by field_simp [hn1]; ring
  have hpq : (2 * (n - 2) / (n + 1)) * ((n + 1) / (2 * (n - 2))) = 1 := by
    field_simp [hn1, hn2]
  have hr4 : r ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr 4).ne'
  have heq : ρBDec * r ^ (6 * n / (n + 1)) = ρDec * r ^ (4 : ℝ) ↔
      r ^ (6 * n / (n + 1)) / r ^ (4 : ℝ) = ρDec / ρBDec := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        r ^ (6 * n / (n + 1)) / r ^ (4 : ℝ)
            = (ρBDec * r ^ (6 * n / (n + 1))) / (ρBDec * r ^ (4 : ℝ)) := by field_simp [hB.ne']
        _ = (ρDec * r ^ (4 : ℝ)) / (ρBDec * r ^ (4 : ℝ)) := by rw [h]
        _ = ρDec / ρBDec := by field_simp [hr4]
    · calc
        ρBDec * r ^ (6 * n / (n + 1))
            = ρBDec * (r ^ (6 * n / (n + 1)) / r ^ (4 : ℝ)) * r ^ (4 : ℝ) := by field_simp [hr4]
        _ = ρBDec * (ρDec / ρBDec) * r ^ (4 : ℝ) := by rw [h]
        _ = ρDec * r ^ (4 : ℝ) := by field_simp [hB.ne']
  rw [← Real.rpow_sub hr, hsub] at heq
  refine heq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← Real.rpow_mul hr.le, hpq, Real.rpow_one]
  · rw [h, ← Real.rpow_mul (div_pos hρ hB).le, mul_comm _ (2 * (n - 2) / (n + 1)), hpq,
      Real.rpow_one]

/-- Energy density at domination equality in terms of `ρ_dec` and `ρ_{B,dec}`. -/
theorem energyDensityAtEnd_eq {r ρDec ρBDec n : ℝ} (hr : 0 < r) (hρ : 0 < ρDec) (hB : 0 < ρBDec)
    (hn1 : n + 1 ≠ 0) (hn2 : n - 2 ≠ 0)
    (heq : ρBDec * r ^ (6 * n / (n + 1)) = ρDec * r ^ (4 : ℝ)) :
    ρDec * r ^ (4 : ℝ) = ρDec ^ (3 * n / (n - 2)) * ρBDec ^ (-(2 * (n + 1) / (n - 2))) := by
  have hr_eq := (decay_to_dominationEnd_ratio hr hρ hB hn1 hn2).mp heq
  have hexp4 : ((n + 1) / (2 * (n - 2))) * 4 = 2 * (n + 1) / (n - 2) := by
    field_simp [hn2]; ring
  have hexp1 : 1 + 2 * (n + 1) / (n - 2) = 3 * n / (n - 2) := by field_simp [hn2]; ring
  rw [hr_eq, ← Real.rpow_mul (div_pos hρ hB).le, hexp4, Real.div_rpow hρ.le hB.le, div_eq_mul_inv,
    ← Real.rpow_neg hB.le, ← mul_assoc]
  nth_rw 1 [← Real.rpow_one ρDec]
  rw [← Real.rpow_add hρ, hexp1]

/-- Stefan–Boltzmann temperature at `ρ_end` equals `reheatingTempFromDensities`. -/
theorem reheatingTempFromDensities_eq_stefanBoltzmann {gReh r ρDec ρBDec ρEnd n : ℝ}
    (hr : 0 < r) (hρ : 0 < ρDec) (hB : 0 < ρBDec) (hn1 : n + 1 ≠ 0) (hn2 : n - 2 ≠ 0)
    (hEnd : ρEnd = ρDec * r ^ (4 : ℝ))
    (heq : ρBDec * r ^ (6 * n / (n + 1)) = ρDec * r ^ (4 : ℝ)) :
    stefanBoltzmannPrefactor gReh * ρEnd ^ ((1 : ℝ) / 4) =
      reheatingTempFromDensities gReh ρDec ρBDec n := by
  rw [hEnd, energyDensityAtEnd_eq hr hρ hB hn1 hn2 heq]
  have h1 : (3 * n / (n - 2)) * ((1 : ℝ) / 4) = 1 / 4 + (n + 1) / (2 * (n - 2)) := by
    field_simp [hn2]; ring
  have h2 : (-(2 * (n + 1) / (n - 2))) * ((1 : ℝ) / 4) = -((n + 1) / (2 * (n - 2))) := by
    field_simp [hn2]; ring
  rw [Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hρ.le, ← Real.rpow_mul hB.le, h1, h2, Real.rpow_add hρ, Real.rpow_neg hB.le,
    reheatingTempFromDensities_apply, Real.div_rpow hρ.le hB.le, div_eq_mul_inv]
  ring

/-- Semi-classical Friedmann equation `x ^ (2 * n / (n + 1)) + Θ₁ * x - Θ₂` for pre-domination
decay. -/
noncomputable def friedmannBeforePoly (n Θ₁ Θ₂ x : ℝ) : ℝ :=
  x ^ (2 * n / (n + 1)) + Θ₁ * x - Θ₂

/-- Function-level unfolding of `friedmannBeforePoly`. -/
lemma friedmannBeforePoly_def :
    friedmannBeforePoly = fun n Θ₁ Θ₂ x ↦ x ^ (2 * n / (n + 1)) + Θ₁ * x - Θ₂ := rfl

/-- Pointwise evaluation of `friedmannBeforePoly`. -/
@[simp, grind =]
lemma friedmannBeforePoly_apply (n Θ₁ Θ₂ x : ℝ) :
    friedmannBeforePoly n Θ₁ Θ₂ x = x ^ (2 * n / (n + 1)) + Θ₁ * x - Θ₂ := rfl

private lemma exponent_before_pos {n : ℝ} (hn : 0 < n) : 0 < 2 * n / (n + 1) :=
  div_pos (by linarith) (by linarith)

/-- For `0 < n` and `0 ≤ Θ₁`, `x ↦ friedmannBeforePoly n Θ₁ Θ₂ x` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_friedmannBeforePoly {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) :
    StrictMonoOn (friedmannBeforePoly n Θ₁ Θ₂) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [friedmannBeforePoly_apply, friedmannBeforePoly_apply]
  linarith [Real.strictMonoOn_rpow_Ici_of_exponent_pos (exponent_before_pos hn) ha hb hab,
    mul_le_mul_of_nonneg_left hab.le h₁]

/-- Whenever `0 < n`, `0 ≤ Θ₁`, and `0 < Θ₂`, `friedmannBeforePoly n Θ₁ Θ₂ x = 0` has a unique
positive root. -/
theorem existsUnique_pos_friedmannBeforePoly {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁)
    (h₂ : 0 < Θ₂) :
    ∃! x : ℝ, 0 < x ∧ friedmannBeforePoly n Θ₁ Θ₂ x = 0 := by
  have hp := exponent_before_pos hn
  set b := max (1 : ℝ) (Θ₂ + 1)
  have hb_pos : 0 < b := by positivity
  set R := b ^ ((n + 1) / (2 * n))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hb_pos _
  have hp_inv : ((n + 1) / (2 * n)) * (2 * n / (n + 1)) = 1 := by
    field_simp [hn.ne', (show n + 1 ≠ 0 by linarith)]
  have hRp : R ^ (2 * n / (n + 1)) = b := by
    dsimp [R]; rw [← Real.rpow_mul hb_pos.le, hp_inv, Real.rpow_one]
  have hf0 : friedmannBeforePoly n Θ₁ Θ₂ 0 = -Θ₂ := by
    rw [friedmannBeforePoly_apply, Real.zero_rpow hp.ne']; ring
  have hfR : 0 < friedmannBeforePoly n Θ₁ Θ₂ R := by
    rw [friedmannBeforePoly_apply, hRp]
    linarith [mul_nonneg h₁ hR_pos.le, le_max_right (1 : ℝ) (Θ₂ + 1)]
  have hcont : Continuous (friedmannBeforePoly n Θ₁ Θ₂) := by
    rw [friedmannBeforePoly_def]
    exact ((continuous_id.rpow_const (fun _ ↦ Or.inr hp.le)).add
      (continuous_const.mul continuous_id)).sub continuous_const
  obtain ⟨x, hx_icc, hx_eq⟩ :=
    intermediate_value_Icc hR_pos.le hcont.continuousOn ⟨by linarith, hfR.le⟩
  have hx_pos : 0 < x :=
    hx_icc.1.eq_or_lt.elim (fun h ↦ by exfalso; linarith [h ▸ hf0, hx_eq]) id
  refine ⟨x, ⟨hx_pos, hx_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_friedmannBeforePoly hn h₁).injOn hy_pos.le hx_pos.le
    (hy_eq.trans hx_eq.symm)

/-- Unique positive root `F_n(Θ₁, Θ₂)` of `x ^ (2 * n / (n + 1)) + Θ₁ * x - Θ₂ = 0` for `0 < n`,
`0 ≤ Θ₁`, `0 < Θ₂` (and `0` outside that domain). -/
noncomputable def scaleRatioBeforeRoot (n Θ₁ Θ₂ : ℝ) : ℝ :=
  if h : 0 < n ∧ 0 ≤ Θ₁ ∧ 0 < Θ₂ then
    (existsUnique_pos_friedmannBeforePoly h.1 h.2.1 h.2.2).exists.choose
  else 0

/-- Outside the positive parameter domain, `scaleRatioBeforeRoot` evaluates to `0`. -/
lemma scaleRatioBeforeRoot_of_not {n Θ₁ Θ₂ : ℝ} (h : ¬ (0 < n ∧ 0 ≤ Θ₁ ∧ 0 < Θ₂)) :
    scaleRatioBeforeRoot n Θ₁ Θ₂ = 0 :=
  dite_eq_right_iff.mpr fun hc ↦ (h hc).elim

/-- Positivity of `scaleRatioBeforeRoot n Θ₁ Θ₂` on the positive parameter domain. -/
lemma scaleRatioBeforeRoot_pos {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂) :
    0 < scaleRatioBeforeRoot n Θ₁ Θ₂ := by
  rw [scaleRatioBeforeRoot]; split_ifs with hcond
  · exact (existsUnique_pos_friedmannBeforePoly hn h₁ h₂).exists.choose_spec.1
  · exact (hcond ⟨hn, h₁, h₂⟩).elim

/-- `scaleRatioBeforeRoot n Θ₁ Θ₂` solves `friedmannBeforePoly n Θ₁ Θ₂`. -/
theorem scaleRatioBeforeRoot_spec {n Θ₁ Θ₂ : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂) :
    friedmannBeforePoly n Θ₁ Θ₂ (scaleRatioBeforeRoot n Θ₁ Θ₂) = 0 := by
  rw [scaleRatioBeforeRoot]; split_ifs with hcond
  · exact (existsUnique_pos_friedmannBeforePoly hn h₁ h₂).exists.choose_spec.2
  · exact (hcond ⟨hn, h₁, h₂⟩).elim

/-- Any positive root of `friedmannBeforePoly n Θ₁ Θ₂` equals `scaleRatioBeforeRoot n Θ₁ Θ₂`. -/
theorem scaleRatioBeforeRoot_unique {n Θ₁ Θ₂ x : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂)
    (hx : 0 < x) (hzero : friedmannBeforePoly n Θ₁ Θ₂ x = 0) :
    x = scaleRatioBeforeRoot n Θ₁ Θ₂ :=
  (strictMonoOn_friedmannBeforePoly (Θ₂ := Θ₂) hn h₁).injOn hx.le
    (scaleRatioBeforeRoot_pos hn h₁ h₂).le
    (hzero.trans (scaleRatioBeforeRoot_spec hn h₁ h₂).symm)

/-- Equivalence characterizing positive roots of `friedmannBeforePoly`. -/
theorem eq_scaleRatioBeforeRoot_iff {n Θ₁ Θ₂ x : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂)
    (hx : 0 < x) :
    x = scaleRatioBeforeRoot n Θ₁ Θ₂ ↔ friedmannBeforePoly n Θ₁ Θ₂ x = 0 :=
  ⟨fun h ↦ h ▸ scaleRatioBeforeRoot_spec hn h₁ h₂,
    fun h ↦ scaleRatioBeforeRoot_unique hn h₁ h₂ hx h⟩

/-- Order characterization: for `0 ≤ x`, `scaleRatioBeforeRoot n Θ₁ Θ₂ ≤ x` iff
`0 ≤ friedmannBeforePoly n Θ₁ Θ₂ x`. -/
theorem scaleRatioBeforeRoot_le_iff {n Θ₁ Θ₂ x : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂)
    (hx : 0 ≤ x) :
    scaleRatioBeforeRoot n Θ₁ Θ₂ ≤ x ↔ 0 ≤ friedmannBeforePoly n Θ₁ Θ₂ x := by
  have hm := strictMonoOn_friedmannBeforePoly (Θ₂ := Θ₂) hn h₁
  have hr := scaleRatioBeforeRoot_pos hn h₁ h₂
  have hspec := scaleRatioBeforeRoot_spec hn h₁ h₂
  refine ⟨fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [← e, hspec])
    (fun hlt ↦ by linarith [(hm hr.le hx hlt).le]), fun hnn ↦ ?_⟩
  by_contra hlt; push Not at hlt
  linarith [hm hx hr.le hlt]

/-- Order characterization: for `0 ≤ x`, `x ≤ scaleRatioBeforeRoot n Θ₁ Θ₂` iff
`friedmannBeforePoly n Θ₁ Θ₂ x ≤ 0`. -/
theorem le_scaleRatioBeforeRoot_iff {n Θ₁ Θ₂ x : ℝ} (hn : 0 < n) (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂)
    (hx : 0 ≤ x) :
    x ≤ scaleRatioBeforeRoot n Θ₁ Θ₂ ↔ friedmannBeforePoly n Θ₁ Θ₂ x ≤ 0 := by
  have hm := strictMonoOn_friedmannBeforePoly (Θ₂ := Θ₂) hn h₁
  have hr := scaleRatioBeforeRoot_pos hn h₁ h₂
  have hspec := scaleRatioBeforeRoot_spec hn h₁ h₂
  refine ⟨fun h ↦ h.eq_or_lt.elim (fun e ↦ by rw [e, hspec])
    (fun hlt ↦ by linarith [(hm hx hr.le hlt).le]), fun hnp ↦ ?_⟩
  by_contra hlt; push Not at hlt
  linarith [hm hr.le hx hlt]

/-- Dimensionless reduction of the semi-classical Friedmann equation before domination ends. -/
theorem friedmannBeforePoly_of_pre_domination {Γ Mpl ρBEND ρEND Θ₁ Θ₂ n x : ℝ}
    (hρ : ρBEND ≠ 0) (h₁ : Θ₁ = ρEND / ρBEND) (h₂ : Θ₂ = 3 * Γ ^ 2 * Mpl ^ 2 / ρBEND)
    (hEq : 3 * Γ ^ 2 * Mpl ^ 2 = ρBEND * x ^ (2 * n / (n + 1)) + ρEND * x) :
    friedmannBeforePoly n Θ₁ Θ₂ x = 0 := by
  rw [friedmannBeforePoly_apply, h₁, h₂, hEq]; field_simp [hρ]; ring

/-- Stiff-matter closed form `F_∞(Θ₁, Θ₂) = (√(Θ₁ ^ 2 + 4 * Θ₂) - Θ₁) / 2`. -/
noncomputable def scaleRatioBeforeInfty (Θ₁ Θ₂ : ℝ) : ℝ :=
  (Real.sqrt (Θ₁ ^ 2 + 4 * Θ₂) - Θ₁) / 2

/-- Function-level unfolding of `scaleRatioBeforeInfty`. -/
lemma scaleRatioBeforeInfty_def :
    scaleRatioBeforeInfty = fun Θ₁ Θ₂ ↦ (Real.sqrt (Θ₁ ^ 2 + 4 * Θ₂) - Θ₁) / 2 := rfl

/-- Pointwise evaluation of `scaleRatioBeforeInfty`. -/
@[simp, grind =]
lemma scaleRatioBeforeInfty_apply (Θ₁ Θ₂ : ℝ) :
    scaleRatioBeforeInfty Θ₁ Θ₂ = (Real.sqrt (Θ₁ ^ 2 + 4 * Θ₂) - Θ₁) / 2 := rfl

/-- Positivity of `scaleRatioBeforeInfty Θ₁ Θ₂` for `0 ≤ Θ₁` and `0 < Θ₂`. -/
lemma scaleRatioBeforeInfty_pos {Θ₁ Θ₂ : ℝ} (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂) :
    0 < scaleRatioBeforeInfty Θ₁ Θ₂ := by
  rw [scaleRatioBeforeInfty_apply]
  have hlt : Θ₁ < Real.sqrt (Θ₁ ^ 2 + 4 * Θ₂) := by
    nth_rw 1 [← Real.sqrt_sq h₁]
    exact Real.sqrt_lt_sqrt (sq_nonneg Θ₁) (by linarith)
  linarith

/-- Quadratic root identity satisfied by `scaleRatioBeforeInfty`. -/
theorem scaleRatioBeforeInfty_sq_add (Θ₁ : ℝ) {Θ₂ : ℝ} (h₂ : 0 ≤ Θ₂) :
    scaleRatioBeforeInfty Θ₁ Θ₂ ^ 2 + Θ₁ * scaleRatioBeforeInfty Θ₁ Θ₂ - Θ₂ = 0 := by
  rw [scaleRatioBeforeInfty_apply]
  have hsq : Real.sqrt (Θ₁ ^ 2 + 4 * Θ₂) ^ 2 = Θ₁ ^ 2 + 4 * Θ₂ :=
    Real.sq_sqrt (by nlinarith [sq_nonneg Θ₁])
  nlinarith

/-- Uniqueness of the positive root `scaleRatioBeforeInfty Θ₁ Θ₂` of `x ^ 2 + Θ₁ * x - Θ₂ = 0`. -/
theorem eq_scaleRatioBeforeInfty_iff {Θ₁ Θ₂ x : ℝ} (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂) (hx : 0 < x) :
    x ^ 2 + Θ₁ * x - Θ₂ = 0 ↔ x = scaleRatioBeforeInfty Θ₁ Θ₂ := by
  have hr_pos := scaleRatioBeforeInfty_pos h₁ h₂
  have hr_eq := scaleRatioBeforeInfty_sq_add Θ₁ h₂.le
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hr_eq⟩
  have hdiff : (x - scaleRatioBeforeInfty Θ₁ Θ₂) *
      (x + scaleRatioBeforeInfty Θ₁ Θ₂ + Θ₁) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))

private lemma tendsto_two_mul_div_add_one :
    Filter.Tendsto (fun n : ℝ ↦ 2 * n / (n + 1)) Filter.atTop (nhds 2) := by
  have hinv := tendsto_inv_atTop_zero.comp
    (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hlim : Filter.Tendsto (fun n : ℝ ↦ 2 - 2 * (n + 1)⁻¹) Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with n hn
  have hne : n + 1 ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma tendsto_root_sandwich {Θ₁ r : ℝ} {Θ₂ : ℝ → ℝ} {L : ℝ} (h₁ : 0 ≤ Θ₁)
    (hr_pos : 0 < r) (hr_eq : r ^ 2 + Θ₁ * r - L = 0)
    (hlim : ∀ y : ℝ, 0 < y →
      Filter.Tendsto (fun n : ℝ ↦ friedmannBeforePoly n Θ₁ (Θ₂ n) y) Filter.atTop
        (nhds (y ^ 2 + Θ₁ * y - L)))
    (hΘ₂_pos : ∀ᶠ n : ℝ in Filter.atTop, 0 < Θ₂ n) :
    Filter.Tendsto (fun n : ℝ ↦ scaleRatioBeforeRoot n Θ₁ (Θ₂ n)) Filter.atTop (nhds r) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set a := max (r / 2) (r - ε / 2)
  set b := r + ε / 2
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha_lt : a < r := max_lt (by linarith) (by linarith)
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hfa : a ^ 2 + Θ₁ * a - L < 0 := by
    rw [show a ^ 2 + Θ₁ * a - L = (a - r) * (a + r + Θ₁) by nlinarith]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hfb : 0 < b ^ 2 + Θ₁ * b - L := by
    rw [show b ^ 2 + Θ₁ * b - L = (b - r) * (b + r + Θ₁) by nlinarith]
    exact mul_pos (by dsimp [b]; linarith) (by dsimp [b]; linarith)
  obtain ⟨N, hN⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and (hΘ₂_pos.and
    (((hlim a ha_pos).eventually (Iio_mem_nhds hfa)).and
      ((hlim b hb_pos).eventually (Ioi_mem_nhds hfb))))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn_pos, h2_pos, hfa_n, hfb_n⟩
  have hle_b := (scaleRatioBeforeRoot_le_iff hn_pos h₁ h2_pos hb_pos.le).mpr hfb_n.le
  have ha_le := (le_scaleRatioBeforeRoot_iff hn_pos h₁ h2_pos ha_pos.le).mpr hfa_n.le
  have hr_sub : r - ε / 2 ≤ a := le_max_right _ _
  have hb_eq : b = r + ε / 2 := rfl
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- As `n → ∞`, `scaleRatioBeforeRoot n Θ₁ Θ₂` converges to `scaleRatioBeforeInfty Θ₁ Θ₂`. -/
theorem tendsto_scaleRatioBeforeRoot_atTop {Θ₁ Θ₂ : ℝ} (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂) :
    Filter.Tendsto (fun n : ℝ ↦ scaleRatioBeforeRoot n Θ₁ Θ₂) Filter.atTop
      (nhds (scaleRatioBeforeInfty Θ₁ Θ₂)) := by
  refine tendsto_root_sandwich h₁ (scaleRatioBeforeInfty_pos h₁ h₂)
    (scaleRatioBeforeInfty_sq_add Θ₁ h₂.le) (fun y hy ↦ ?_)
    (Filter.Eventually.of_forall (fun _ ↦ h₂))
  have hrpow : Filter.Tendsto (fun n : ℝ ↦ y ^ (2 * n / (n + 1))) Filter.atTop
      (nhds (y ^ (2 : ℝ))) :=
    (Real.continuousAt_const_rpow hy.ne').tendsto.comp tendsto_two_mul_div_add_one
  rw [Real.rpow_two] at hrpow
  exact (hrpow.add tendsto_const_nhds).sub tendsto_const_nhds

/-- Under `Θ₁ ^ 2 ≤ x` at `n = 3`, `Θ₂ - (4 / 27) * Θ₁ ^ 3` exceeds `Θ₁ * x * (1 - 4 / 27)` and is
strictly positive. -/
theorem discriminant_pos_of_before_domination {Θ₁ Θ₂ x : ℝ} (h₁ : 0 < Θ₁) (hx : 0 < x)
    (hroot : x ^ ((3 : ℝ) / 2) + Θ₁ * x - Θ₂ = 0) (hdom : Θ₁ ^ 2 ≤ x) :
    Θ₁ * x * (1 - 4 / 27) < Θ₂ - 4 / 27 * Θ₁ ^ 3 ∧ 0 < Θ₂ - 4 / 27 * Θ₁ ^ 3 := by
  have hx32 : 0 < x ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have h1 : Θ₁ * x * (1 - 4 / 27) < Θ₂ - 4 / 27 * Θ₁ ^ 3 := by
    nlinarith [show Θ₁ ^ 3 ≤ Θ₁ * x by nlinarith]
  exact ⟨h1, lt_trans (by positivity) h1⟩

/-- Cardano closed-form expression for `F_3(Θ₁, Θ₂)` at `n = 3`. -/
noncomputable def scaleRatioBeforeThreeCardano (Θ₁ Θ₂ : ℝ) : ℝ :=
  (Real.signedCbrt
      ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 + Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) +
    Real.signedCbrt
      ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 - Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) -
    Θ₁ / 3) ^ 2

/-- Function-level unfolding of `scaleRatioBeforeThreeCardano`. -/
lemma scaleRatioBeforeThreeCardano_def :
    scaleRatioBeforeThreeCardano = fun Θ₁ Θ₂ ↦
      (Real.signedCbrt
          ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 + Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) +
        Real.signedCbrt
          ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 - Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) -
        Θ₁ / 3) ^ 2 := rfl

/-- Pointwise evaluation of `scaleRatioBeforeThreeCardano`. -/
@[simp, grind =]
lemma scaleRatioBeforeThreeCardano_apply (Θ₁ Θ₂ : ℝ) :
    scaleRatioBeforeThreeCardano Θ₁ Θ₂ =
      (Real.signedCbrt
          ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 + Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) +
        Real.signedCbrt
          ((1 / 2 : ℝ) * (Θ₂ - 2 * Θ₁ ^ 3 / 27 - Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)))) -
        Θ₁ / 3) ^ 2 := rfl

/-- Exact equality between `scaleRatioBeforeThreeCardano` and `Real.cardanoRoot`. -/
theorem scaleRatioBeforeThreeCardano_eq_cardanoRoot (Θ₁ Θ₂ : ℝ) :
    scaleRatioBeforeThreeCardano Θ₁ Θ₂ =
      (Real.cardanoRoot (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂) - Θ₁ / 3) ^ 2 := by
  rw [scaleRatioBeforeThreeCardano_apply, Real.cardanoRoot_def]
  have hsqrt : Real.sqrt (Real.depressedCubicRadicand (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂)) =
      (1 / 2 : ℝ) * Real.sqrt (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)) := by
    rw [Real.depressedCubicRadicand_def,
      show (2 * Θ₁ ^ 3 / 27 - Θ₂) ^ 2 / 4 + (-(Θ₁ ^ 2 / 3)) ^ 3 / 27 =
        (1 / 4 : ℝ) * (Θ₂ * (Θ₂ - 4 * Θ₁ ^ 3 / 27)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show Real.sqrt ((1 : ℝ) / 4) = 1 / 2 by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsqrt]; ring_nf

private lemma cardano_shifted_root_pos {Θ₁ Θ₂ : ℝ} (h₁ : 0 ≤ Θ₁) (h₂ : 0 < Θ₂)
    (hdisc : 4 / 27 * Θ₁ ^ 3 ≤ Θ₂) :
    0 < Real.cardanoRoot (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂) - Θ₁ / 3 ∧
      (Real.cardanoRoot (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂) - Θ₁ / 3) ^ 3 +
        Θ₁ * (Real.cardanoRoot (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂) - Θ₁ / 3) ^ 2 -
          Θ₂ = 0 := by
  set p := -(Θ₁ ^ 2 / 3); set q := 2 * Θ₁ ^ 3 / 27 - Θ₂; set z := Real.cardanoRoot p q - Θ₁ / 3
  have hΔ : Real.depressedCubicDiscriminant p q ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]
    have hfac : 4 * (-(Θ₁ ^ 2 / 3)) ^ 3 + 27 * (2 * Θ₁ ^ 3 / 27 - Θ₂) ^ 2 =
        27 * Θ₂ * (Θ₂ - 4 / 27 * Θ₁ ^ 3) := by ring
    dsimp [p, q]
    nlinarith [hfac, mul_nonneg (show 0 ≤ 27 * Θ₂ by positivity) (sub_nonneg.mpr hdisc)]
  have hcubic := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def,
    show Real.cardanoRoot p q = z + Θ₁ / 3 by dsimp [z]; ring] at hcubic
  have hz_eq : z ^ 3 + Θ₁ * z ^ 2 - Θ₂ = 0 := by dsimp [p, q] at hcubic; linarith
  refine ⟨?_, hz_eq⟩
  rcases hdisc.eq_or_lt with heq | hlt
  · have hΘ₁_pos : 0 < Θ₁ := by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) h₁] at heq; linarith
    have hrad : Real.depressedCubicRadicand p q = 0 := by
      rw [Real.depressedCubicRadicand_def]; dsimp [p, q]; rw [← heq]; ring
    have hq : -q / 2 = (Θ₁ / 3) ^ 3 := by dsimp [q]; rw [← heq]; ring
    have hz_val : z = Θ₁ / 3 := by
      dsimp [z]; rw [Real.cardanoRoot_def, hrad, Real.sqrt_zero, add_zero, sub_zero, hq,
        Real.signedCbrt_cube]; ring
    linarith
  · by_contra hle; push Not at hle
    have hfac : z ^ 3 + Θ₁ * z ^ 2 - 4 / 27 * Θ₁ ^ 3 = (z - Θ₁ / 3) * (z + 2 * Θ₁ / 3) ^ 2 := by
      ring
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show z - Θ₁ / 3 ≤ 0 by linarith)
      (sq_nonneg (z + 2 * Θ₁ / 3))]

/-- Whenever `0 ≤ Θ₁`, `0 < Θ₂`, and `4 / 27 * Θ₁ ^ 3 ≤ Θ₂`, `scaleRatioBeforeThreeCardano`
solves `friedmannBeforePoly 3 Θ₁ Θ₂ x = 0`. -/
theorem friedmannBeforePoly_three_scaleRatioBeforeThreeCardano {Θ₁ Θ₂ : ℝ} (h₁ : 0 ≤ Θ₁)
    (h₂ : 0 < Θ₂) (hdisc : 4 / 27 * Θ₁ ^ 3 ≤ Θ₂) :
    friedmannBeforePoly 3 Θ₁ Θ₂ (scaleRatioBeforeThreeCardano Θ₁ Θ₂) = 0 := by
  obtain ⟨hz_pos, hz_eq⟩ := cardano_shifted_root_pos h₁ h₂ hdisc
  rw [scaleRatioBeforeThreeCardano_eq_cardanoRoot, friedmannBeforePoly_apply]
  set z := Real.cardanoRoot (-(Θ₁ ^ 2 / 3)) (2 * Θ₁ ^ 3 / 27 - Θ₂) - Θ₁ / 3
  have hpow : (z ^ 2) ^ ((3 : ℝ) / 2) = z ^ 3 := by
    rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz_pos.le]; norm_num
  rw [show (2 * (3 : ℝ) / (3 + 1)) = 3 / 2 by norm_num, hpow]
  exact hz_eq

/-- Equality `scaleRatioBeforeThreeCardano Θ₁ Θ₂ = scaleRatioBeforeRoot 3 Θ₁ Θ₂` for
`0 ≤ Θ₁`, `0 < Θ₂`, and `4 / 27 * Θ₁ ^ 3 ≤ Θ₂`. -/
theorem scaleRatioBeforeThreeCardano_eq_scaleRatioBeforeRoot {Θ₁ Θ₂ : ℝ} (h₁ : 0 ≤ Θ₁)
    (h₂ : 0 < Θ₂) (hdisc : 4 / 27 * Θ₁ ^ 3 ≤ Θ₂) :
    scaleRatioBeforeThreeCardano Θ₁ Θ₂ = scaleRatioBeforeRoot 3 Θ₁ Θ₂ := by
  obtain ⟨hz_pos, _⟩ := cardano_shifted_root_pos h₁ h₂ hdisc
  rw [scaleRatioBeforeThreeCardano_eq_cardanoRoot]
  exact scaleRatioBeforeRoot_unique (by norm_num) h₁ h₂ (sq_pos_of_pos hz_pos)
    (by rw [← scaleRatioBeforeThreeCardano_eq_cardanoRoot]
        exact friedmannBeforePoly_three_scaleRatioBeforeThreeCardano h₁ h₂ hdisc)

/-- In the pre-domination regime `Θ₁ ^ 2 ≤ scaleRatioBeforeRoot 3 Θ₁ Θ₂`, the Cardano formula
agrees unconditionally with `scaleRatioBeforeRoot 3 Θ₁ Θ₂`. -/
theorem scaleRatioBeforeThreeCardano_eq_of_domination {Θ₁ Θ₂ : ℝ} (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂)
    (hdom : Θ₁ ^ 2 ≤ scaleRatioBeforeRoot 3 Θ₁ Θ₂) :
    scaleRatioBeforeThreeCardano Θ₁ Θ₂ = scaleRatioBeforeRoot 3 Θ₁ Θ₂ := by
  have hx_pos := scaleRatioBeforeRoot_pos (by norm_num : (0 : ℝ) < 3) h₁.le h₂
  have hspec := scaleRatioBeforeRoot_spec (by norm_num : (0 : ℝ) < 3) h₁.le h₂
  rw [friedmannBeforePoly_apply, show (2 * (3 : ℝ) / (3 + 1)) = 3 / 2 by norm_num] at hspec
  exact scaleRatioBeforeThreeCardano_eq_scaleRatioBeforeRoot h₁.le h₂
    (by linarith [(discriminant_pos_of_before_domination h₁ hx_pos hspec hdom).2])

/-- Pre-domination gravitational reheating temperature `T_reh(n)` in terms of `Θ₁`, `Θ₂`, `H_END`,
and `M_pl`. -/
noncomputable def reheatingTempBefore (gReh Θ₁ Θ₂ H_END Mpl n : ℝ) : ℝ :=
  reheatingTempPrefactor gReh *
    (Θ₁ ^ 3 / scaleRatioBeforeRoot n Θ₁ Θ₂) ^ (n / (4 * (n - 2))) *
    Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `reheatingTempBefore`. -/
lemma reheatingTempBefore_def :
    reheatingTempBefore = fun gReh Θ₁ Θ₂ H_END Mpl n ↦
      reheatingTempPrefactor gReh *
        (Θ₁ ^ 3 / scaleRatioBeforeRoot n Θ₁ Θ₂) ^ (n / (4 * (n - 2))) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `reheatingTempBefore`. -/
@[simp, grind =]
lemma reheatingTempBefore_apply (gReh Θ₁ Θ₂ H_END Mpl n : ℝ) :
    reheatingTempBefore gReh Θ₁ Θ₂ H_END Mpl n =
      reheatingTempPrefactor gReh *
        (Θ₁ ^ 3 / scaleRatioBeforeRoot n Θ₁ Θ₂) ^ (n / (4 * (n - 2))) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Equivalence between `reheatingTempFromDensities` and `reheatingTempBefore`. -/
theorem reheatingTempBefore_eq_fromDensities {gReh Θ₁ Θ₂ H_END Mpl n ρBEND ρBDec ρDec : ℝ}
    (hg : 0 ≤ gReh) (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) (hH : 0 < H_END) (hM : 0 < Mpl) (hn : 2 < n)
    (hρBEND : ρBEND = 3 * H_END ^ 2 * Mpl ^ 2)
    (hρBDec : ρBDec = ρBEND * scaleRatioBeforeRoot n Θ₁ Θ₂ ^ (2 * n / (n + 1)))
    (hρDec : ρDec = ρBEND * Θ₁ * scaleRatioBeforeRoot n Θ₁ Θ₂) :
    reheatingTempFromDensities gReh ρDec ρBDec n =
      reheatingTempBefore gReh Θ₁ Θ₂ H_END Mpl n := by
  set x := scaleRatioBeforeRoot n Θ₁ Θ₂
  have hx : 0 < x := scaleRatioBeforeRoot_pos (by linarith) h₁.le h₂
  have hρBEND_pos : 0 < ρBEND := by rw [hρBEND]; positivity
  have hxp : 0 < x ^ (2 * n / (n + 1)) := Real.rpow_pos_of_pos hx _
  have hratio : ρDec / ρBDec = Θ₁ * x ^ (1 - 2 * n / (n + 1)) := by
    rw [hρDec, hρBDec, Real.rpow_sub hx, Real.rpow_one]; field_simp [hρBEND_pos.ne', hxp.ne']
  have hρDec_rpow : ρDec ^ ((1 : ℝ) / 4) = (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (H_END * Mpl) *
      Θ₁ ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [hρDec, hρBEND,
      show 3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ * x = 3 * (H_END * Mpl) ^ 2 * Θ₁ * x by ring,
      Real.mul_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) h₁.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
      ← Real.rpow_natCast (H_END * Mpl) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  have hexp_Θ₁ : 1 / 4 + (n + 1) / (2 * (n - 2)) = (3 : ℝ) * (n / (4 * (n - 2))) := by
    field_simp [hn2]; ring
  have hexp_x : 1 / 4 + (1 - 2 * n / (n + 1)) * ((n + 1) / (2 * (n - 2))) =
      -(n / (4 * (n - 2))) := by field_simp [hn1, hn2]; ring
  have hcomb : Θ₁ ^ ((1 : ℝ) / 4) * Θ₁ ^ ((n + 1) / (2 * (n - 2))) *
      (x ^ ((1 : ℝ) / 4) * x ^ ((1 - 2 * n / (n + 1)) * ((n + 1) / (2 * (n - 2))))) =
      (Θ₁ ^ 3 / x) ^ (n / (4 * (n - 2))) := by
    rw [← Real.rpow_add h₁, ← Real.rpow_add hx, hexp_Θ₁, hexp_x,
      Real.div_rpow (pow_nonneg h₁.le 3) hx.le, ← Real.rpow_natCast Θ₁ 3, Nat.cast_ofNat,
      ← Real.rpow_mul h₁.le, Real.rpow_neg hx.le, ← div_eq_mul_inv]
  rw [reheatingTempFromDensities_apply, hρDec_rpow, hratio,
    Real.mul_rpow h₁.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    reheatingTempBefore_apply]
  change stefanBoltzmannPrefactor gReh * ((3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (H_END * Mpl) *
      Θ₁ ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) * (Θ₁ ^ ((n + 1) / (2 * (n - 2))) *
      x ^ ((1 - 2 * n / (n + 1)) * ((n + 1) / (2 * (n - 2))))) =
    reheatingTempPrefactor gReh * (Θ₁ ^ 3 / x) ^ (n / (4 * (n - 2))) * Real.sqrt (H_END * Mpl)
  rw [reheatingTempPrefactor_eq_stefanBoltzmann_mul hg, ← hcomb]; ring

/-- Domination constraint `Θ₁ * x ≤ x ^ (2 * n / (n + 1))` iff `Θ₁ ^ ((n + 1) / (n - 1)) ≤ x`. -/
theorem domination_constraint_iff {n Θ₁ x : ℝ} (hn : 1 < n) (h₁ : 0 < Θ₁) (hx : 0 < x) :
    Θ₁ * x ≤ x ^ (2 * n / (n + 1)) ↔ Θ₁ ^ ((n + 1) / (n - 1)) ≤ x := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have hnm1 : 0 < n - 1 := by linarith
  have hsub : 2 * n / (n + 1) - 1 = (n - 1) / (n + 1) := by field_simp [hn1]; ring
  have hprod : ((n - 1) / (n + 1)) * ((n + 1) / (n - 1)) = 1 := by field_simp [hn1, hnm1.ne']
  calc
    Θ₁ * x ≤ x ^ (2 * n / (n + 1))
        ↔ Θ₁ ≤ x ^ (2 * n / (n + 1)) / x := (le_div_iff₀ hx).symm
    _ ↔ Θ₁ ≤ x ^ ((n - 1) / (n + 1)) := by
        nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_sub hx, hsub]
    _ ↔ Θ₁ ^ ((n + 1) / (n - 1)) ≤ (x ^ ((n - 1) / (n + 1))) ^ ((n + 1) / (n - 1)) :=
        (Real.rpow_le_rpow_iff h₁.le (Real.rpow_nonneg hx.le _) (div_pos (by linarith) hnm1)).symm
    _ ↔ Θ₁ ^ ((n + 1) / (n - 1)) ≤ x := by rw [← Real.rpow_mul hx.le, hprod, Real.rpow_one]

/-- Boundary equality `Θ₁ * x = x ^ (2 * n / (n + 1))` iff `x = Θ₁ ^ ((n + 1) / (n - 1))`. -/
theorem domination_boundary_iff {n Θ₁ x : ℝ} (hn : 1 < n) (h₁ : 0 < Θ₁) (hx : 0 < x) :
    Θ₁ * x = x ^ (2 * n / (n + 1)) ↔ x = Θ₁ ^ ((n + 1) / (n - 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have hnm1 : n - 1 ≠ 0 := by linarith
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsub : 2 * n / (n + 1) - 1 = (n - 1) / (n + 1) := by field_simp [hn1]; ring
    have hprod : ((n - 1) / (n + 1)) * ((n + 1) / (n - 1)) = 1 := by field_simp [hn1, hnm1]
    have hdiv : Θ₁ = x ^ ((n - 1) / (n + 1)) := by
      rw [← hsub, Real.rpow_sub hx, Real.rpow_one]; exact (eq_div_iff hx.ne').mpr heq
    rw [hdiv, ← Real.rpow_mul hx.le, hprod, Real.rpow_one]
  · rintro rfl
    have hexp : ((n + 1) / (n - 1)) * (2 * n / (n + 1)) = 1 + (n + 1) / (n - 1) := by
      field_simp [hn1, hnm1]; ring
    rw [← Real.rpow_mul h₁.le, hexp, Real.rpow_add h₁, Real.rpow_one]

/-- Pre-domination condition `Θ₁ ^ ((n + 1) / (n - 1)) ≤ scaleRatioBeforeRoot n Θ₁ Θ₂` iff
`2 * Θ₁ ^ (2 * n / (n - 1)) ≤ Θ₂`. -/
theorem scaleRatioBeforeRoot_ge_domination_iff {n Θ₁ Θ₂ : ℝ} (hn : 1 < n) (h₁ : 0 < Θ₁)
    (h₂ : 0 < Θ₂) :
    Θ₁ ^ ((n + 1) / (n - 1)) ≤ scaleRatioBeforeRoot n Θ₁ Θ₂ ↔
      2 * Θ₁ ^ (2 * n / (n - 1)) ≤ Θ₂ := by
  rw [le_scaleRatioBeforeRoot_iff (by linarith) h₁.le h₂ (Real.rpow_nonneg h₁.le _),
    friedmannBeforePoly_apply]
  have hn1 : n + 1 ≠ 0 := by linarith
  have hnm1 : n - 1 ≠ 0 := by linarith
  have h1 : ((n + 1) / (n - 1)) * (2 * n / (n + 1)) = 2 * n / (n - 1) := by field_simp [hn1, hnm1]
  have h2 : 1 + (n + 1) / (n - 1) = 2 * n / (n - 1) := by field_simp [hnm1]; ring
  rw [← Real.rpow_mul h₁.le, h1]
  nth_rw 2 [← Real.rpow_one Θ₁]
  rw [← Real.rpow_add h₁, h2]
  constructor <;> intro h <;> linarith

private lemma tempMax_ratio_at_boundary {n Θ₁ : ℝ} (hn : 2 < n) (h₁ : 0 < Θ₁) :
    (Θ₁ ^ 3 / Θ₁ ^ ((n + 1) / (n - 1))) ^ (n / (4 * (n - 2))) = Θ₁ ^ (n / (2 * (n - 1))) := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have hsub : (3 : ℝ) - (n + 1) / (n - 1) = 2 * (n - 2) / (n - 1) := by field_simp [hn1]; ring
  have hmul : (2 * (n - 2) / (n - 1)) * (n / (4 * (n - 2))) = n / (2 * (n - 1)) := by
    field_simp [hn1, hn2]; ring
  rw [← Real.rpow_natCast Θ₁ 3, Nat.cast_ofNat, ← Real.rpow_sub h₁, hsub,
    ← Real.rpow_mul h₁.le, hmul]

/-- Pre-domination reheating temperature is bounded above by `reheatingTempMax`. -/
theorem reheatingTempBefore_le_reheatingTempMax {gReh Θ₁ Θ₂ H_END Mpl n : ℝ}
    (hg : 0 ≤ gReh) (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) (hn : 2 < n)
    (hdom : Θ₁ ^ ((n + 1) / (n - 1)) ≤ scaleRatioBeforeRoot n Θ₁ Θ₂) :
    reheatingTempBefore gReh Θ₁ Θ₂ H_END Mpl n ≤ reheatingTempMax gReh Θ₁ H_END Mpl n := by
  rw [reheatingTempBefore_apply, reheatingTempMax_apply]
  have hx := scaleRatioBeforeRoot_pos (n := n) (by linarith) h₁.le h₂
  have hdiv := div_le_div_of_nonneg_left (pow_nonneg h₁.le 3) (Real.rpow_pos_of_pos h₁ _) hdom
  have hexp : 0 ≤ n / (4 * (n - 2)) := div_nonneg (by linarith) (by linarith)
  have hrpow := Real.rpow_le_rpow (div_nonneg (pow_nonneg h₁.le 3) hx.le) hdiv hexp
  rw [tempMax_ratio_at_boundary hn h₁] at hrpow
  have hpre : 0 ≤ reheatingTempPrefactor gReh := by
    rcases hg.eq_or_lt with rfl | hgt
    · rw [reheatingTempPrefactor_apply, mul_zero, div_zero, Real.zero_rpow (by norm_num)]
    · exact (reheatingTempPrefactor_pos hgt).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hpre) (Real.sqrt_nonneg _)

/-- At the boundary `scaleRatioBeforeRoot n Θ₁ Θ₂ = Θ₁ ^ ((n + 1) / (n - 1))`,
`reheatingTempBefore` equals `reheatingTempMax`. -/
theorem reheatingTempBefore_eq_reheatingTempMax {gReh Θ₁ Θ₂ H_END Mpl n : ℝ}
    (h₁ : 0 < Θ₁) (hn : 2 < n)
    (heq : scaleRatioBeforeRoot n Θ₁ Θ₂ = Θ₁ ^ ((n + 1) / (n - 1))) :
    reheatingTempBefore gReh Θ₁ Θ₂ H_END Mpl n = reheatingTempMax gReh Θ₁ H_END Mpl n := by
  rw [reheatingTempBefore_apply, reheatingTempMax_apply, heq, tempMax_ratio_at_boundary hn h₁]

/-- For `0 < Θ₁ < 1` and positive prefactors, `n ↦ reheatingTempMax gReh Θ₁ H_END Mpl n` is
strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_reheatingTempMax {gReh Θ₁ H_END Mpl : ℝ} (hg : 0 < gReh) (h₁0 : 0 < Θ₁)
    (h₁1 : Θ₁ < 1) (hHM : 0 < H_END * Mpl) :
    StrictMonoOn (reheatingTempMax gReh Θ₁ H_END Mpl) (Set.Ioi 1) := by
  intro n hn m hm hnm
  rw [reheatingTempMax_apply, reheatingTempMax_apply]
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hexp : m / (2 * (m - 1)) < n / (2 * (n - 1)) := by
    rw [← sub_pos, show n / (2 * (n - 1)) - m / (2 * (m - 1)) =
      (m - n) / (2 * (n - 1) * (m - 1)) by field_simp [hn1.ne', hm1.ne']; ring]
    exact div_pos (sub_pos.mpr hnm) (by positivity)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt h₁0 h₁1 hexp) (reheatingTempPrefactor_pos hg))
    (Real.sqrt_pos.mpr hHM)

/-- Restriction of `strictMonoOn_reheatingTempMax` to `(2, ∞)`. -/
theorem strictMonoOn_reheatingTempMax_Ioi_two {gReh Θ₁ H_END Mpl : ℝ} (hg : 0 < gReh)
    (h₁0 : 0 < Θ₁) (h₁1 : Θ₁ < 1) (hHM : 0 < H_END * Mpl) :
    StrictMonoOn (reheatingTempMax gReh Θ₁ H_END Mpl) (Set.Ioi 2) :=
  (strictMonoOn_reheatingTempMax hg h₁0 h₁1 hHM).mono (fun _ hx ↦ lt_trans one_lt_two hx)

/-- For `1 < n` and `0 < Θ₁ < 1`, `reheatingTempMax` is strictly less than
`reheatingTempMaxInfty`. -/
theorem reheatingTempMax_lt_reheatingTempMaxInfty {gReh Θ₁ H_END Mpl n : ℝ} (hg : 0 < gReh)
    (h₁0 : 0 < Θ₁) (h₁1 : Θ₁ < 1) (hHM : 0 < H_END * Mpl) (hn : 1 < n) :
    reheatingTempMax gReh Θ₁ H_END Mpl n < reheatingTempMaxInfty gReh Θ₁ H_END Mpl := by
  rw [reheatingTempMax_apply, reheatingTempMaxInfty_apply]
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hexp : (1 : ℝ) / 2 < n / (2 * (n - 1)) := by
    have hdiff : n / (2 * (n - 1)) - 1 / 2 = 1 / (2 * (n - 1)) := by field_simp [hn1.ne']; ring
    linarith [show 0 < 1 / (2 * (n - 1)) by positivity]
  have hrpow : Θ₁ ^ (n / (2 * (n - 1))) < Real.sqrt Θ₁ := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_rpow_of_exponent_gt h₁0 h₁1 hexp
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hrpow (reheatingTempPrefactor_pos hg)) (Real.sqrt_pos.mpr hHM)
  calc
    reheatingTempPrefactor gReh * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)
        < reheatingTempPrefactor gReh * Real.sqrt Θ₁ * Real.sqrt (H_END * Mpl) := hmul
    _ = reheatingTempPrefactor gReh * Real.sqrt (Θ₁ * H_END * Mpl) := by
        rw [mul_assoc, ← Real.sqrt_mul h₁0.le, ← mul_assoc]

private lemma tendsto_div_two_mul_sub_one :
    Filter.Tendsto (fun n : ℝ ↦ n / (2 * (n - 1))) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
  have hsub : Filter.Tendsto (fun n : ℝ ↦ n - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hlim : Filter.Tendsto (fun n : ℝ ↦ (1 : ℝ) / 2 + (1 / 2) * (n - 1)⁻¹) Filter.atTop
      (nhds ((1 : ℝ) / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
  have hne : n - 1 ≠ 0 := sub_ne_zero.mpr hn.ne'
  field_simp [hne]; ring

/-- As `n → ∞`, `reheatingTempMax gReh Θ₁ H_END Mpl n` converges to `reheatingTempMaxInfty`. -/
theorem tendsto_reheatingTempMax_atTop {gReh Θ₁ H_END Mpl : ℝ} (h₁ : 0 ≤ Θ₁) :
    Filter.Tendsto (reheatingTempMax gReh Θ₁ H_END Mpl) Filter.atTop
      (nhds (reheatingTempMaxInfty gReh Θ₁ H_END Mpl)) := by
  rw [reheatingTempMax_def, reheatingTempMaxInfty_apply]
  have hrpow : Filter.Tendsto (fun n : ℝ ↦ Θ₁ ^ (n / (2 * (n - 1)))) Filter.atTop
      (nhds (Real.sqrt Θ₁)) := by
    rcases h₁.eq_or_lt with rfl | hpos
    · refine (tendsto_const_nhds (x := Real.sqrt 0)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
      rw [Real.sqrt_zero, Real.zero_rpow (div_ne_zero (by linarith) (by linarith))]
    · rw [Real.sqrt_eq_rpow]
      exact (Real.continuousAt_const_rpow hpos.ne').tendsto.comp tendsto_div_two_mul_sub_one
  have hlim := ((tendsto_const_nhds (x := reheatingTempPrefactor gReh)).mul hrpow).mul
    (tendsto_const_nhds (x := Real.sqrt (H_END * Mpl)))
  simpa [mul_assoc, Real.sqrt_mul h₁] using hlim

end DecayBefore

/-! ### Decay After the End of Background Domination -/

section DecayAfter

/-- Squared Hubble rate at the end of inflaton domination,
`H_end ^ 2 = 2 * H_END ^ 2 * Θ₁ ^ (2 * n / (n - 1))`. -/
theorem hubble_end_sq_eq {H_end H_END Mpl ρBEND ρBEnd ρEnd r Θ₁ n : ℝ} (hM : Mpl ≠ 0)
    (hρBEND : ρBEND = 3 * H_END ^ 2 * Mpl ^ 2)
    (hρBEnd : ρBEnd = ρBEND * r ^ (6 * n / (n + 1)))
    (hρEnd : ρEnd = ρBEND * Θ₁ * r ^ (3 : ℝ)) (hEq : ρEnd = ρBEnd) (hr : 0 < r)
    (hn1 : n - 1 ≠ 0) (hn2 : n + 1 ≠ 0) (hH : H_end ^ 2 = 2 * ρBEnd / (3 * Mpl ^ 2)) :
    H_end ^ 2 = 2 * H_END ^ 2 * Θ₁ ^ (2 * n / (n - 1)) := by
  by_cases hH0 : H_END = 0
  · have hρ0 : ρBEND = 0 := by rw [hρBEND, hH0]; ring
    rw [hH, hρBEnd, hρ0, zero_mul, mul_zero, zero_div, hH0]; ring
  · have hρBEND_pos : 0 < ρBEND := by
      rw [hρBEND]
      exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hH0)) (sq_pos_of_ne_zero hM)
    have hsub : 6 * n / (n + 1) - 3 = 3 * (n - 1) / (n + 1) := by field_simp [hn2]; ring
    have hΘ₁_eq : Θ₁ = r ^ (3 * (n - 1) / (n + 1)) := by
      have hr3 : r ^ (3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr 3).ne'
      have hdiv : ρBEND * Θ₁ * r ^ (3 : ℝ) = ρBEND * r ^ (6 * n / (n + 1)) :=
        hρEnd.symm.trans (hEq.trans hρBEnd)
      have hdiv' : Θ₁ = r ^ (6 * n / (n + 1)) / r ^ (3 : ℝ) := by
        calc
          Θ₁ = (ρBEND * Θ₁ * r ^ (3 : ℝ)) / (ρBEND * r ^ (3 : ℝ)) := by
              field_simp [hρBEND_pos.ne', hr3]
          _ = r ^ (6 * n / (n + 1)) / r ^ (3 : ℝ) := by rw [hdiv]; field_simp [hρBEND_pos.ne']
      rwa [← Real.rpow_sub hr, hsub] at hdiv'
    have hexp : (3 * (n - 1) / (n + 1)) * (2 * n / (n - 1)) = 6 * n / (n + 1) := by
      field_simp [hn1, hn2]; ring
    have hpow : Θ₁ ^ (2 * n / (n - 1)) = r ^ (6 * n / (n + 1)) := by
      rw [hΘ₁_eq, ← Real.rpow_mul hr.le, hexp]
    rw [hH, hρBEnd, hρBEND, hpow]; field_simp [hM]

/-- Post-domination decay condition `Γ ≤ H_end` iff `Γ ≤ √2 * Θ₁ ^ (n / (n - 1)) * H_END`. -/
theorem decayRate_le_hubble_end_iff {Γ H_end Θ₁ H_END n : ℝ} (hEnd : 0 ≤ H_end) (h₁ : 0 ≤ Θ₁)
    (hH : 0 ≤ H_END) (hsq : H_end ^ 2 = 2 * H_END ^ 2 * Θ₁ ^ (2 * n / (n - 1))) :
    Γ ≤ H_end ↔ Γ ≤ Real.sqrt 2 * Θ₁ ^ (n / (n - 1)) * H_END := by
  have h2 : (Real.sqrt 2 * Θ₁ ^ (n / (n - 1)) * H_END) ^ 2 = H_end ^ 2 := by
    rw [hsq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (Θ₁ ^ _),
      ← Real.rpow_mul h₁, show n / (n - 1) * ((2 : ℕ) : ℝ) = 2 * n / (n - 1) by ring]
    ring
  rw [← Real.sqrt_sq hEnd, ← h2, Real.sqrt_sq (by positivity)]

/-- Post-domination semi-classical Friedmann equation `y ^ (2 * n / (n + 1)) + y - z`. -/
noncomputable def friedmannAfterPoly (n z y : ℝ) : ℝ :=
  y ^ (2 * n / (n + 1)) + y - z

/-- Function-level unfolding of `friedmannAfterPoly`. -/
lemma friedmannAfterPoly_def :
    friedmannAfterPoly = fun n z y ↦ y ^ (2 * n / (n + 1)) + y - z := rfl

/-- Pointwise evaluation of `friedmannAfterPoly`. -/
@[simp, grind =]
lemma friedmannAfterPoly_apply (n z y : ℝ) :
    friedmannAfterPoly n z y = y ^ (2 * n / (n + 1)) + y - z := rfl

/-- Specialization `friedmannAfterPoly n z y = friedmannBeforePoly n 1 z y`. -/
lemma friedmannAfterPoly_eq_friedmannBeforePoly (n z y : ℝ) :
    friedmannAfterPoly n z y = friedmannBeforePoly n 1 z y := by
  rw [friedmannAfterPoly_apply, friedmannBeforePoly_apply, one_mul]

/-- Existence and uniqueness of a positive root of `friedmannAfterPoly n z` for `0 < n`,
`0 < z`. -/
theorem existsUnique_pos_friedmannAfterPoly {n z : ℝ} (hn : 0 < n) (hz : 0 < z) :
    ∃! y : ℝ, 0 < y ∧ friedmannAfterPoly n z y = 0 := by
  simp only [friedmannAfterPoly_eq_friedmannBeforePoly]
  exact existsUnique_pos_friedmannBeforePoly hn zero_le_one hz

/-- Unique positive root `G_n(z)` of `y ^ (2 * n / (n + 1)) + y - z = 0`. -/
noncomputable def scaleRatioAfterRoot (n z : ℝ) : ℝ :=
  scaleRatioBeforeRoot n 1 z

/-- Function-level unfolding of `scaleRatioAfterRoot`. -/
lemma scaleRatioAfterRoot_def :
    scaleRatioAfterRoot = fun n z ↦ scaleRatioBeforeRoot n 1 z := rfl

/-- Pointwise evaluation of `scaleRatioAfterRoot`. -/
@[simp, grind =]
lemma scaleRatioAfterRoot_apply (n z : ℝ) :
    scaleRatioAfterRoot n z = scaleRatioBeforeRoot n 1 z := rfl

/-- Positivity of `scaleRatioAfterRoot n z` for `0 < n` and `0 < z`. -/
lemma scaleRatioAfterRoot_pos {n z : ℝ} (hn : 0 < n) (hz : 0 < z) :
    0 < scaleRatioAfterRoot n z :=
  scaleRatioBeforeRoot_pos hn zero_le_one hz

/-- `scaleRatioAfterRoot n z` solves `friedmannAfterPoly n z`. -/
theorem scaleRatioAfterRoot_spec {n z : ℝ} (hn : 0 < n) (hz : 0 < z) :
    friedmannAfterPoly n z (scaleRatioAfterRoot n z) = 0 := by
  rw [friedmannAfterPoly_eq_friedmannBeforePoly, scaleRatioAfterRoot_apply]
  exact scaleRatioBeforeRoot_spec hn zero_le_one hz

/-- Uniqueness of the positive root `scaleRatioAfterRoot n z`. -/
theorem scaleRatioAfterRoot_unique {n z y : ℝ} (hn : 0 < n) (hz : 0 < z) (hy : 0 < y)
    (hzero : friedmannAfterPoly n z y = 0) :
    y = scaleRatioAfterRoot n z := by
  rw [friedmannAfterPoly_eq_friedmannBeforePoly] at hzero
  exact scaleRatioBeforeRoot_unique hn zero_le_one hz hy hzero

/-- Root equivalence for `scaleRatioAfterRoot`. -/
theorem eq_scaleRatioAfterRoot_iff {n z y : ℝ} (hn : 0 < n) (hz : 0 < z) (hy : 0 < y) :
    y = scaleRatioAfterRoot n z ↔ friedmannAfterPoly n z y = 0 := by
  rw [scaleRatioAfterRoot_apply, friedmannAfterPoly_eq_friedmannBeforePoly]
  exact eq_scaleRatioBeforeRoot_iff hn zero_le_one hz hy

/-- Order characterization `scaleRatioAfterRoot n z ≤ y ↔ 0 ≤ friedmannAfterPoly n z y`. -/
theorem scaleRatioAfterRoot_le_iff {n z y : ℝ} (hn : 0 < n) (hz : 0 < z) (hy : 0 ≤ y) :
    scaleRatioAfterRoot n z ≤ y ↔ 0 ≤ friedmannAfterPoly n z y := by
  rw [scaleRatioAfterRoot_apply, friedmannAfterPoly_eq_friedmannBeforePoly]
  exact scaleRatioBeforeRoot_le_iff hn zero_le_one hz hy

/-- Order characterization `y ≤ scaleRatioAfterRoot n z ↔ friedmannAfterPoly n z y ≤ 0`. -/
theorem le_scaleRatioAfterRoot_iff {n z y : ℝ} (hn : 0 < n) (hz : 0 < z) (hy : 0 ≤ y) :
    y ≤ scaleRatioAfterRoot n z ↔ friedmannAfterPoly n z y ≤ 0 := by
  rw [scaleRatioAfterRoot_apply, friedmannAfterPoly_eq_friedmannBeforePoly]
  exact le_scaleRatioBeforeRoot_iff hn zero_le_one hz hy

/-- Derivation of `friedmannAfterPoly` from `3 Γ² M_pl² = ρ_{B,end}(y + y^{2n/(n+1)})`. -/
theorem friedmannAfterPoly_of_post_domination {Γ Mpl ρBEND ρBEnd Θ₁ Θ₂ n y : ℝ}
    (hρBEND : 0 < ρBEND) (hρBEnd : ρBEnd = ρBEND * Θ₁ ^ (2 * n / (n - 1))) (h₁ : 0 < Θ₁)
    (h₂ : Θ₂ = 3 * Γ ^ 2 * Mpl ^ 2 / ρBEND)
    (hEq : 3 * Γ ^ 2 * Mpl ^ 2 = ρBEnd * (y + y ^ (2 * n / (n + 1)))) :
    friedmannAfterPoly n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) y = 0 := by
  have hp : 0 < Θ₁ ^ (2 * n / (n - 1)) := Real.rpow_pos_of_pos h₁ _
  have hρBEnd_pos : 0 < ρBEnd := by rw [hρBEnd]; exact mul_pos hρBEND hp
  have hlhs : Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))) = 3 * Γ ^ 2 * Mpl ^ 2 / ρBEnd := by
    rw [h₂, hρBEnd, Real.rpow_neg h₁.le]; field_simp [hρBEND.ne', hp.ne']
  rw [friedmannAfterPoly_apply, hlhs, hEq]; field_simp [hρBEnd_pos.ne']; ring

/-- Post-domination gravitational reheating temperature `T_reh(n)`. -/
noncomputable def reheatingTempAfter (gReh Θ₁ Θ₂ H_END Mpl n : ℝ) : ℝ :=
  (90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) / (Real.pi ^ 2 * gReh)) ^
      ((1 : ℝ) / 4) *
    Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `reheatingTempAfter`. -/
lemma reheatingTempAfter_def :
    reheatingTempAfter = fun gReh Θ₁ Θ₂ H_END Mpl n ↦
      (90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) / (Real.pi ^ 2 * gReh)) ^
          ((1 : ℝ) / 4) *
        Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `reheatingTempAfter`. -/
@[simp, grind =]
lemma reheatingTempAfter_apply (gReh Θ₁ Θ₂ H_END Mpl n : ℝ) :
    reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl n =
      (90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) / (Real.pi ^ 2 * gReh)) ^
          ((1 : ℝ) / 4) *
        Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl) := rfl

/-- Factored form of `reheatingTempAfter` separating `reheatingTempPrefactor gReh`. -/
theorem reheatingTempAfter_eq_prefactor_mul {gReh Θ₁ Θ₂ H_END Mpl n : ℝ} (hg : 0 ≤ gReh)
    (hn : 0 < n) (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) :
    reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl n =
      reheatingTempPrefactor gReh *
        (scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))))) ^ ((1 : ℝ) / 4) *
        Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl) := by
  have hz : 0 < Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))) := mul_pos h₂ (Real.rpow_pos_of_pos h₁ _)
  have hy := (scaleRatioAfterRoot_pos hn hz).le
  have hfrac : 0 ≤ 90 / (Real.pi ^ 2 * gReh) :=
    div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hg)
  rw [reheatingTempAfter_apply, reheatingTempPrefactor_apply,
    show 90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) / (Real.pi ^ 2 * gReh) =
      (90 / (Real.pi ^ 2 * gReh)) * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))))
      by ring,
    Real.mul_rpow hfrac hy]

/-- Derivation of `reheatingTempAfter` from the Stefan–Boltzmann law at `ρ_dec`. -/
theorem reheatingTempAfter_eq_stefanBoltzmann {gReh Θ₁ Θ₂ H_END Mpl n ρBEND ρEnd ρDec : ℝ}
    (hg : 0 ≤ gReh) (hn : 0 < n) (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) (hH : 0 ≤ H_END) (hM : 0 ≤ Mpl)
    (hρBEND : ρBEND = 3 * H_END ^ 2 * Mpl ^ 2)
    (hρEnd : ρEnd = ρBEND * Θ₁ ^ (2 * n / (n - 1)))
    (hρDec : ρDec = ρEnd * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))))) :
    stefanBoltzmannPrefactor gReh * ρDec ^ ((1 : ℝ) / 4) =
      reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl n := by
  have hz : 0 < Θ₂ * Θ₁ ^ (-(2 * n / (n - 1))) := mul_pos h₂ (Real.rpow_pos_of_pos h₁ _)
  have hy := (scaleRatioAfterRoot_pos hn hz).le
  have hHM : 0 ≤ H_END * Mpl := mul_nonneg hH hM
  have hexp : (2 * n / (n - 1)) * ((1 : ℝ) / 4) = n / (2 * (n - 1)) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hρDec, hρEnd, hρBEND,
    show 3 * H_END ^ 2 * Mpl ^ 2 * Θ₁ ^ (2 * n / (n - 1)) *
        scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) =
      3 * (H_END * Mpl) ^ 2 * Θ₁ ^ (2 * n / (n - 1)) *
        scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) by ring,
    Real.mul_rpow (by positivity) hy, Real.mul_rpow (by positivity) (Real.rpow_nonneg h₁.le _),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _),
    ← Real.rpow_natCast (H_END * Mpl) 2, ← Real.rpow_mul hHM,
    show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.rpow_mul h₁.le, hexp, reheatingTempAfter_eq_prefactor_mul hg hn h₁ h₂,
    reheatingTempPrefactor_eq_stefanBoltzmann_mul hg]
  ring

/-- Strictly positive root `G_n(z)` satisfies `G_n(z) < z`. -/
theorem scaleRatioAfterRoot_lt_self {n z : ℝ} (hn : 0 < n) (hz : 0 < z) :
    scaleRatioAfterRoot n z < z := by
  have hspec := scaleRatioAfterRoot_spec hn hz
  rw [friedmannAfterPoly_apply] at hspec
  linarith [Real.rpow_pos_of_pos (scaleRatioAfterRoot_pos hn hz) (2 * n / (n + 1))]

/-- Small-`z` limit `G_n(z) / z → 1` as `z → 0⁺` for `1 < n`. -/
theorem tendsto_scaleRatioAfterRoot_div_self_nhdsGT_zero {n : ℝ} (hn : 1 < n) :
    Filter.Tendsto (fun z : ℝ ↦ scaleRatioAfterRoot n z / z) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
  have hn0 : 0 < n := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  have hexp : 0 < (n - 1) / (n + 1) := div_pos (by linarith) (by linarith)
  have hy_zero : Filter.Tendsto (fun z : ℝ ↦ scaleRatioAfterRoot n z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuous_id.continuousWithinAt
      (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (scaleRatioAfterRoot_pos hn0 hz).le)
      (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (scaleRatioAfterRoot_lt_self hn0 hz).le)
  have hy_pow : Filter.Tendsto (fun z : ℝ ↦ scaleRatioAfterRoot n z ^ ((n - 1) / (n + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun y : ℝ ↦ y ^ ((n - 1) / (n + 1))) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr hexp.le)
    have hcomp : Filter.Tendsto (fun z : ℝ ↦ scaleRatioAfterRoot n z ^ ((n - 1) / (n + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ ((n - 1) / (n + 1)))) :=
      hcont.continuousAt.tendsto.comp hy_zero
    rwa [Real.zero_rpow hexp.ne'] at hcomp
  have hinv_lim : Filter.Tendsto
      (fun z : ℝ ↦ (1 + scaleRatioAfterRoot n z ^ ((n - 1) / (n + 1)))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hsum : Filter.Tendsto (fun z : ℝ ↦ 1 + scaleRatioAfterRoot n z ^ ((n - 1) / (n + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)) := tendsto_const_nhds.add hy_pow
    simpa using hsum.inv₀ (by norm_num)
  refine hinv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hy_pos := scaleRatioAfterRoot_pos hn0 hz
  have hspec := scaleRatioAfterRoot_spec hn0 hz
  rw [friedmannAfterPoly_apply] at hspec
  have hsub : 2 * n / (n + 1) - 1 = (n - 1) / (n + 1) := by field_simp [hn1]; ring
  have hz_div : z / scaleRatioAfterRoot n z =
      1 + scaleRatioAfterRoot n z ^ ((n - 1) / (n + 1)) := by
    rw [← hsub, Real.rpow_sub hy_pos, Real.rpow_one]
    have hsum : scaleRatioAfterRoot n z ^ (2 * n / (n + 1)) + scaleRatioAfterRoot n z = z := by
      linarith
    nth_rw 1 [← hsum]; field_simp [hy_pos.ne']; ring
  rw [← hz_div, inv_div]

/-- Exact `Θ₂` upper bound `T_reh(n) < (90 Θ₂ / (π² g_reh))^(1/4) √(H_END M_pl)`. -/
theorem reheatingTempAfter_lt_theta2_bound {gReh Θ₁ Θ₂ H_END Mpl n : ℝ} (hg : 0 < gReh)
    (hn : 1 < n) (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) (hHM : 0 < H_END * Mpl) :
    reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl n <
      (90 * Θ₂ / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) * Real.sqrt (H_END * Mpl) := by
  set z := Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))
  have hz : 0 < z := by dsimp [z]; positivity
  have hy_pos : 0 < scaleRatioAfterRoot n z := scaleRatioAfterRoot_pos (n := n) (by linarith) hz
  have hden : 0 < Real.pi ^ 2 * gReh := mul_pos (sq_pos_of_pos Real.pi_pos) hg
  have hrpow_lt := Real.rpow_lt_rpow (div_nonneg (mul_nonneg (by norm_num) hy_pos.le) hden.le)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (scaleRatioAfterRoot_lt_self (n := n) (by linarith) hz) (by norm_num : (0 : ℝ) < 90)) hden)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hΘ₁_eq : (90 * z / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) * Θ₁ ^ (n / (2 * (n - 1))) =
      (90 * Θ₂ / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := by
    rw [show 90 * z / (Real.pi ^ 2 * gReh) =
        (90 * Θ₂ / (Real.pi ^ 2 * gReh)) * Θ₁ ^ (-(2 * n / (n - 1))) by dsimp [z]; ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg h₁.le _), ← Real.rpow_mul h₁.le,
      show -(2 * n / (n - 1)) * ((1 : ℝ) / 4) = -(n / (2 * (n - 1))) by
        simp only [div_eq_mul_inv, mul_inv]; ring,
      mul_assoc, ← Real.rpow_add h₁, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [reheatingTempAfter_apply]
  have h1 := mul_lt_mul_of_pos_right hrpow_lt (Real.rpow_pos_of_pos h₁ (n / (2 * (n - 1))))
  change (90 * scaleRatioAfterRoot n z / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) *
      Θ₁ ^ (n / (2 * (n - 1))) < _ at h1
  rw [hΘ₁_eq] at h1
  exact mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hHM)

/-- Post-domination decay-rate identity `(90 (Γ/H_END)² / (π² g_reh))^(1/4) √(H_END M_pl) =
reheatingTempPrefactor gReh * √(Γ M_pl)`. -/
theorem theta2_decayRate_temp_eq {gReh Γ H_END Mpl : ℝ} (hg : 0 ≤ gReh) (hΓ : 0 ≤ Γ)
    (hH : 0 < H_END) :
    (90 * (Γ / H_END) ^ 2 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) * Real.sqrt (H_END * Mpl) =
      reheatingTempPrefactor gReh * Real.sqrt (Γ * Mpl) := by
  have hfrac : 0 ≤ 90 / (Real.pi ^ 2 * gReh) :=
    div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hg)
  rw [show 90 * (Γ / H_END) ^ 2 / (Real.pi ^ 2 * gReh) =
      (90 / (Real.pi ^ 2 * gReh)) * (Γ / H_END) ^ 2 by ring,
    Real.mul_rpow hfrac (sq_nonneg _), ← Real.rpow_natCast (Γ / H_END) 2,
    ← Real.rpow_mul (div_nonneg hΓ hH.le),
    show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← reheatingTempPrefactor_apply, mul_assoc, ← Real.sqrt_mul (div_nonneg hΓ hH.le),
    show (Γ / H_END) * (H_END * Mpl) = Γ * Mpl by field_simp [hH.ne']]

/-- Strict upper bound on `reheatingTempAfter` when `Γ ≤ √2 Θ₁^{n/(n-1)} H_END`. -/
theorem reheatingTempAfter_lt_decayRate_bound {gReh Θ₁ Γ H_END Mpl n : ℝ} (hg : 0 < gReh)
    (hn : 1 < n) (h₁ : 0 < Θ₁) (hΓ : 0 < Γ) (hH : 0 < H_END) (hM : 0 < Mpl)
    (hpost : Γ ≤ Real.sqrt 2 * Θ₁ ^ (n / (n - 1)) * H_END) :
    reheatingTempAfter gReh Θ₁ ((Γ / H_END) ^ 2) H_END Mpl n <
      (180 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) * Θ₁ ^ (n / (2 * (n - 1))) *
        Real.sqrt (H_END * Mpl) := by
  have h1 := reheatingTempAfter_lt_theta2_bound (Mpl := Mpl) hg hn h₁
    (sq_pos_of_pos (div_pos hΓ hH)) (mul_pos hH hM)
  refine lt_of_lt_of_le h1 ?_
  rw [theta2_decayRate_temp_eq hg.le hΓ.le hH]
  have hrhs : (Real.sqrt 2 * Θ₁ ^ (n / (n - 1)) * H_END) * Mpl =
      ((2 : ℝ) ^ ((1 : ℝ) / 4) * Θ₁ ^ (n / (2 * (n - 1)))) ^ 2 * (H_END * Mpl) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (Θ₁ ^ _), ← Real.rpow_mul h₁.le, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      show ((1 : ℝ) / 4) * 2 = 1 / 2 by norm_num,
      show (n / (2 * (n - 1))) * 2 = n / (n - 1) by simp only [div_eq_mul_inv, mul_inv]; ring]
    ring
  have hsqrt_le := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hpost hM.le).trans_eq hrhs)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt_le
  have hpre_eq : reheatingTempPrefactor gReh * ((2 : ℝ) ^ ((1 : ℝ) / 4)) =
      (180 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) := by
    rw [reheatingTempPrefactor_apply,
      ← Real.mul_rpow (div_nonneg (by norm_num) (by positivity)) (by norm_num)]
    congr 1; ring
  calc
    reheatingTempPrefactor gReh * Real.sqrt (Γ * Mpl)
        ≤ reheatingTempPrefactor gReh *
            ((2 : ℝ) ^ ((1 : ℝ) / 4) * Θ₁ ^ (n / (2 * (n - 1))) * Real.sqrt (H_END * Mpl)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (reheatingTempPrefactor_pos hg).le
    _ = (180 / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) * Θ₁ ^ (n / (2 * (n - 1))) *
          Real.sqrt (H_END * Mpl) := by rw [← hpre_eq]; ring

/-- Repaired stiff-matter limit `G_∞(Θ₂ Θ₁⁻²) = (√(Θ₁⁴ + 4 Θ₂ Θ₁²) - Θ₁²) / (2 Θ₁²)`. -/
noncomputable def scaleRatioAfterInfty (Θ₁ Θ₂ : ℝ) : ℝ :=
  (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2)

/-- Function-level unfolding of `scaleRatioAfterInfty`. -/
lemma scaleRatioAfterInfty_def :
    scaleRatioAfterInfty =
      fun Θ₁ Θ₂ ↦ (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) := rfl

/-- Pointwise evaluation of `scaleRatioAfterInfty`. -/
@[simp, grind =]
lemma scaleRatioAfterInfty_apply (Θ₁ Θ₂ : ℝ) :
    scaleRatioAfterInfty Θ₁ Θ₂ =
      (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) := rfl

/-- Positivity of `scaleRatioAfterInfty Θ₁ Θ₂` for `Θ₁ ≠ 0` and `0 < Θ₂`. -/
lemma scaleRatioAfterInfty_pos {Θ₁ Θ₂ : ℝ} (h₁ : Θ₁ ≠ 0) (h₂ : 0 < Θ₂) :
    0 < scaleRatioAfterInfty Θ₁ Θ₂ := by
  rw [scaleRatioAfterInfty_apply]
  have hΘ₁2 : 0 < Θ₁ ^ 2 := sq_pos_of_ne_zero h₁
  have hlt : Θ₁ ^ 2 < Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hΘ₁2.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos h₂ hΘ₁2])
  exact div_pos (sub_pos.mpr hlt) (by positivity)

/-- Quadratic root identity `G_∞² + G_∞ - Θ₂ Θ₁⁻² = 0`. -/
theorem scaleRatioAfterInfty_sq_add {Θ₁ Θ₂ : ℝ} (h₁ : 0 < Θ₁) (h₂ : 0 ≤ Θ₂) :
    scaleRatioAfterInfty Θ₁ Θ₂ ^ 2 + scaleRatioAfterInfty Θ₁ Θ₂ - Θ₂ * Θ₁ ^ (-2 : ℝ) = 0 := by
  rw [scaleRatioAfterInfty_apply, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg h₁.le,
    Real.rpow_two]
  set s := Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2)
  have hs2 : s ^ 2 = Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hΘ₁2 : Θ₁ ^ 2 ≠ 0 := (sq_pos_of_pos h₁).ne'
  calc
    ((s - Θ₁ ^ 2) / (2 * Θ₁ ^ 2)) ^ 2 + (s - Θ₁ ^ 2) / (2 * Θ₁ ^ 2) - Θ₂ * (Θ₁ ^ 2)⁻¹
        = (s ^ 2 - (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2)) / (4 * Θ₁ ^ 4) := by field_simp [hΘ₁2]; ring
    _ = 0 := by rw [hs2, sub_self, zero_div]

/-- Uniqueness of the positive root `scaleRatioAfterInfty Θ₁ Θ₂` of `y² + y - Θ₂ Θ₁⁻² = 0`. -/
theorem eq_scaleRatioAfterInfty_iff {Θ₁ Θ₂ y : ℝ} (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) (hy : 0 < y) :
    y ^ 2 + y - Θ₂ * Θ₁ ^ (-2 : ℝ) = 0 ↔ y = scaleRatioAfterInfty Θ₁ Θ₂ := by
  have hr_pos := scaleRatioAfterInfty_pos h₁.ne' h₂
  have hr_eq := scaleRatioAfterInfty_sq_add h₁ h₂.le
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hr_eq⟩
  have hdiff : (y - scaleRatioAfterInfty Θ₁ Θ₂) * (y + scaleRatioAfterInfty Θ₁ Θ₂ + 1) = 0 := by
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))

private lemma tendsto_neg_two_mul_div_sub_one :
    Filter.Tendsto (fun n : ℝ ↦ -(2 * n / (n - 1))) Filter.atTop (nhds (-2)) := by
  have hsub : Filter.Tendsto (fun n : ℝ ↦ n - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hlim : Filter.Tendsto (fun n : ℝ ↦ -(2 + 2 * (n - 1)⁻¹)) Filter.atTop (nhds (-2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp hsub))).neg
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with n hn
  have hne : n - 1 ≠ 0 := sub_ne_zero.mpr hn.ne'
  field_simp [hne]; ring

/-- As `n → ∞`, `G_n(Θ₂ Θ₁^{-2n/(n-1)})` converges to `scaleRatioAfterInfty Θ₁ Θ₂`. -/
theorem tendsto_scaleRatioAfterRoot_atTop {Θ₁ Θ₂ : ℝ} (h₁ : 0 < Θ₁) (h₂ : 0 < Θ₂) :
    Filter.Tendsto (fun n : ℝ ↦ scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))))
      Filter.atTop (nhds (scaleRatioAfterInfty Θ₁ Θ₂)) := by
  simp only [scaleRatioAfterRoot_apply]
  refine tendsto_root_sandwich zero_le_one (scaleRatioAfterInfty_pos h₁.ne' h₂)
    (by simpa [one_mul] using scaleRatioAfterInfty_sq_add h₁ h₂.le) (fun y hy ↦ ?_)
    (Filter.Eventually.of_forall (fun _ ↦ mul_pos h₂ (Real.rpow_pos_of_pos h₁ _)))
  have h1 : Filter.Tendsto (fun n : ℝ ↦ y ^ (2 * n / (n + 1))) Filter.atTop
      (nhds (y ^ (2 : ℝ))) :=
    (Real.continuousAt_const_rpow hy.ne').tendsto.comp tendsto_two_mul_div_add_one
  rw [Real.rpow_two] at h1
  have h2 : Filter.Tendsto (fun n : ℝ ↦ Θ₁ ^ (-(2 * n / (n - 1)))) Filter.atTop
      (nhds (Θ₁ ^ (-2 : ℝ))) :=
    (Real.continuousAt_const_rpow h₁.ne').tendsto.comp tendsto_neg_two_mul_div_sub_one
  simpa [friedmannBeforePoly_apply, one_mul] using
    (h1.add tendsto_const_nhds).sub (tendsto_const_nhds.mul h2)

/-- Repaired stiff-matter limit `T_reh(∞)` in the post-domination regime. -/
noncomputable def reheatingTempAfterInfty (gReh Θ₁ Θ₂ H_END Mpl : ℝ) : ℝ :=
  (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^
      ((1 : ℝ) / 4) *
    Real.sqrt (H_END * Mpl)

/-- Function-level unfolding of `reheatingTempAfterInfty`. -/
lemma reheatingTempAfterInfty_def :
    reheatingTempAfterInfty = fun gReh Θ₁ Θ₂ H_END Mpl ↦
      (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^
          ((1 : ℝ) / 4) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Pointwise evaluation of `reheatingTempAfterInfty`. -/
@[simp, grind =]
lemma reheatingTempAfterInfty_apply (gReh Θ₁ Θ₂ H_END Mpl : ℝ) :
    reheatingTempAfterInfty gReh Θ₁ Θ₂ H_END Mpl =
      (45 * (Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) - Θ₁ ^ 2) / (Real.pi ^ 2 * gReh)) ^
          ((1 : ℝ) / 4) *
        Real.sqrt (H_END * Mpl) := rfl

/-- Algebraic equivalence expressing `reheatingTempAfterInfty` via `scaleRatioAfterInfty`. -/
theorem reheatingTempAfterInfty_eq_of_scaleRatioAfterInfty {gReh Θ₁ Θ₂ H_END Mpl : ℝ}
    (hg : 0 ≤ gReh) (h₁ : 0 < Θ₁) (h₂ : 0 ≤ Θ₂) :
    reheatingTempAfterInfty gReh Θ₁ Θ₂ H_END Mpl =
      (90 * scaleRatioAfterInfty Θ₁ Θ₂ / (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4) *
        Θ₁ ^ ((1 : ℝ) / 2) * Real.sqrt (H_END * Mpl) := by
  have hG : 0 ≤ scaleRatioAfterInfty Θ₁ Θ₂ := by
    rw [scaleRatioAfterInfty_apply]
    have hle : Θ₁ ^ 2 ≤ Real.sqrt (Θ₁ ^ 4 + 4 * Θ₂ * Θ₁ ^ 2) := by
      nth_rw 1 [← Real.sqrt_sq (sq_nonneg Θ₁)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h₂ (sq_nonneg Θ₁)])
    exact div_nonneg (sub_nonneg.mpr hle) (by positivity)
  have hΘ₁_eq : Θ₁ ^ ((1 : ℝ) / 2) = (Θ₁ ^ 2) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast Θ₁ 2, ← Real.rpow_mul h₁.le]; norm_num
  have hfrac : 0 ≤ 90 * scaleRatioAfterInfty Θ₁ Θ₂ / (Real.pi ^ 2 * gReh) :=
    div_nonneg (mul_nonneg (by norm_num) hG) (mul_nonneg (sq_nonneg _) hg)
  rw [reheatingTempAfterInfty_apply, hΘ₁_eq, ← Real.mul_rpow hfrac (sq_nonneg _),
    scaleRatioAfterInfty_apply]
  congr 2; field_simp [h₁.ne']; ring

/-- As `n → ∞`, `reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl n` converges to the repaired
`reheatingTempAfterInfty`. -/
theorem tendsto_reheatingTempAfter_atTop {gReh Θ₁ Θ₂ H_END Mpl : ℝ} (hg : 0 ≤ gReh) (h₁ : 0 < Θ₁)
    (h₂ : 0 < Θ₂) :
    Filter.Tendsto (reheatingTempAfter gReh Θ₁ Θ₂ H_END Mpl) Filter.atTop
      (nhds (reheatingTempAfterInfty gReh Θ₁ Θ₂ H_END Mpl)) := by
  rw [reheatingTempAfter_def, reheatingTempAfterInfty_eq_of_scaleRatioAfterInfty hg h₁ h₂.le]
  have hinner : Filter.Tendsto
      (fun n : ℝ ↦ 90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) /
        (Real.pi ^ 2 * gReh))
      Filter.atTop (nhds (90 * scaleRatioAfterInfty Θ₁ Θ₂ / (Real.pi ^ 2 * gReh))) :=
    (tendsto_const_nhds.mul (tendsto_scaleRatioAfterRoot_atTop h₁ h₂)).div_const _
  have hpow1 : Filter.Tendsto
      (fun n : ℝ ↦ (90 * scaleRatioAfterRoot n (Θ₂ * Θ₁ ^ (-(2 * n / (n - 1)))) /
        (Real.pi ^ 2 * gReh)) ^ ((1 : ℝ) / 4))
      Filter.atTop (nhds ((90 * scaleRatioAfterInfty Θ₁ Θ₂ / (Real.pi ^ 2 * gReh)) ^
        ((1 : ℝ) / 4))) :=
    ((continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto).comp hinner
  have hpow2 : Filter.Tendsto (fun n : ℝ ↦ Θ₁ ^ (n / (2 * (n - 1)))) Filter.atTop
      (nhds (Θ₁ ^ ((1 : ℝ) / 2))) :=
    (Real.continuousAt_const_rpow h₁.ne').tendsto.comp tendsto_div_two_mul_sub_one
  exact (hpow1.mul hpow2).mul tendsto_const_nhds

/-- Cardano closed-form formula for `G_3(z)` solving `y ^ (3 / 2) + y - z = 0` when
`4 / 27 ≤ z`. -/
noncomputable def scaleRatioAfterThree (z : ℝ) : ℝ :=
  scaleRatioBeforeThreeCardano 1 z

/-- Function-level unfolding of `scaleRatioAfterThree`. -/
lemma scaleRatioAfterThree_def :
    scaleRatioAfterThree = fun z ↦ scaleRatioBeforeThreeCardano 1 z := rfl

/-- Pointwise evaluation of `scaleRatioAfterThree`. -/
@[simp, grind =]
lemma scaleRatioAfterThree_apply (z : ℝ) :
    scaleRatioAfterThree z = scaleRatioBeforeThreeCardano 1 z := rfl

/-- Exact Cardano expression for `scaleRatioAfterThree z` via `Real.cardanoRoot`. -/
theorem scaleRatioAfterThree_eq_cardanoRoot (z : ℝ) :
    scaleRatioAfterThree z = (Real.cardanoRoot (-(1 / 3)) (2 / 27 - z) - 1 / 3) ^ 2 := by
  rw [scaleRatioAfterThree_apply, scaleRatioBeforeThreeCardano_eq_cardanoRoot]; norm_num

/-- Whenever `4 / 27 ≤ z`, `scaleRatioAfterThree z` solves `y ^ (3 / 2) + y - z = 0`. -/
theorem scaleRatioAfterThree_spec {z : ℝ} (hz : (4 : ℝ) / 27 ≤ z) :
    friedmannAfterPoly 3 z (scaleRatioAfterThree z) = 0 := by
  rw [friedmannAfterPoly_eq_friedmannBeforePoly, scaleRatioAfterThree_apply]
  exact friedmannBeforePoly_three_scaleRatioBeforeThreeCardano zero_le_one (by linarith)
    (by linarith)

/-- Whenever `4 / 27 ≤ z`, `scaleRatioAfterThree z = scaleRatioAfterRoot 3 z`. -/
theorem scaleRatioAfterThree_eq_scaleRatioAfterRoot {z : ℝ} (hz : (4 : ℝ) / 27 ≤ z) :
    scaleRatioAfterThree z = scaleRatioAfterRoot 3 z := by
  rw [scaleRatioAfterThree_apply, scaleRatioAfterRoot_apply]
  exact scaleRatioBeforeThreeCardano_eq_scaleRatioBeforeRoot zero_le_one (by linarith)
    (by linarith)

/-- Specialization of the Cardano formula to `z = Θ₂ * Θ₁ ^ (-3)` at `n = 3`. -/
theorem scaleRatioAfterThree_eq_of_theta {Θ₁ Θ₂ : ℝ} (h₁ : 0 < Θ₁)
    (hdisc : (4 : ℝ) / 27 * Θ₁ ^ 3 ≤ Θ₂) :
    scaleRatioAfterThree (Θ₂ * Θ₁ ^ (-3 : ℝ)) =
      scaleRatioAfterRoot 3 (Θ₂ * Θ₁ ^ (-(2 * (3 : ℝ) / (3 - 1)))) := by
  have hz : (4 : ℝ) / 27 ≤ Θ₂ * Θ₁ ^ (-3 : ℝ) := by
    have hΘ₁3 : 0 < Θ₁ ^ 3 := pow_pos h₁ 3
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg h₁.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (4 : ℝ) / 27 = ((4 : ℝ) / 27 * Θ₁ ^ 3) * (Θ₁ ^ 3)⁻¹ := by field_simp [hΘ₁3.ne']
      _ ≤ Θ₂ * (Θ₁ ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hdisc (inv_nonneg.mpr hΘ₁3.le)
  rw [show -(2 * (3 : ℝ) / (3 - 1)) = -3 by norm_num]
  exact scaleRatioAfterThree_eq_scaleRatioAfterRoot hz

end DecayAfter

end Papers.arxiv_2411_01671
