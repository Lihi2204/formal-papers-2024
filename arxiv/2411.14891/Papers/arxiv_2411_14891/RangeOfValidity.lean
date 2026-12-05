module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.DimensionalAnalysis
import Mathlib.Tactic

/-!
# Range of Validity, Critical Exponents, and Erratum 4

Formalization of Section 3.1 (Eqs. `(31)`–`(39)`), Table I material models, and the Erratum 4
refutation and sharp threshold for `manuscript.tex`
(`arXiv:2411.14891v1`) under standard Lean axioms.

## Main declarations

- Critical exponents & `(\beta)`-forms `(31)`–`(36)`: `betaC_lt_four`, `betaCPrime_lt_four`,
  `betaC_eq_betaCPrime_of_equal_opacities`, `tauDenom_eq_of_betaC`, `omegaDenom_eq_of_betaCPrime`,
  `tau_eq_betaForm`, `omega_eq_betaForm`, `delta_eq_betaForm`.
- Classification (`\mu < 1` & `\mu = 1`): `MaterialModel.IsValidSimilarity`,
  `tau_neg_iff_lt_betaC`, `tau_pos_iff_betaC_lt`, `omega_neg_iff_between`, `omega_pos_iff`,
  `omega_lt_inv_one_add_lamBar`, `delta_neg_of_strictly_between`,
  `not_isValidSimilarity_between_crit`, `isValidSimilarity_of_max_crit_lt`,
  `isValidSimilarity_below_min_crit_iff`, `isValidSimilarity_for_all_beta_of_neg_crit`,
  `valid_of_betaC_lt_equal_opacities`, `tau_eq_zero_of_mu_one`, `omega_eq_of_mu_one`,
  `delta_eq_of_mu_one`, `isValidSimilarity_of_mu_one_pos_lamBar`.
- Table I & Erratum 4: `auTable1`..`idealGasTable1`, `table1_models_invalid`,
  `equal_opacities_omega_lt_one_iff`, `erratum4_omega_lt_one_idealGas`,
  `erratum4_omega_lt_one_sio2`, `erratum4_not_forall_omega_gt_one`.
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Critical Exponents and `(\beta)`-Forms `(31)`–`(36)` -/

private lemma one_add_lam'_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < 1 + m.lam' := by
  linarith [hm.lam'_nonneg]

private lemma one_add_lamBar_pos {m : MaterialModel} (hm : m.IsPhysical) : 0 < 1 + m.lamBar := by
  rw [MaterialModel.lamBar_def]; linarith [hm.lam_nonneg, hm.lam'_nonneg]

/-- Upper bound `\beta_c \le 4` for any physical `MaterialModel` (Eq. `(34)`). -/
theorem betaC_le_four {m : MaterialModel} (hm : m.IsPhysical) : m.betaC ≤ 4 := by
  rw [MaterialModel.betaC_def]
  linarith [div_nonneg (mul_nonneg hm.alpha'_nonneg (sub_nonneg.mpr hm.mu_le_one))
    (one_add_lam'_pos hm).le]

/-- Upper bound `\beta_c' \le 4` for any physical `MaterialModel` (Eq. `(35)`). -/
theorem betaCPrime_le_four {m : MaterialModel} (hm : m.IsPhysical) : m.betaCPrime ≤ 4 := by
  rw [MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def]
  linarith [div_nonneg (mul_nonneg (div_nonneg (add_nonneg hm.alpha_nonneg hm.alpha'_nonneg)
    zero_le_two) (sub_nonneg.mpr hm.mu_le_one)) (one_add_lamBar_pos hm).le]

/-- Strict inequality `\beta_c < 4` when `0 < \alpha'` and `\mu < 1` (`manuscript.tex:560`). -/
theorem betaC_lt_four {m : MaterialModel} (hm : m.IsPhysical) (hα' : 0 < m.alpha')
    (hmu : m.mu < 1) : m.betaC < 4 := by
  rw [MaterialModel.betaC_def]
  linarith [div_pos (mul_pos hα' (sub_pos.mpr hmu)) (one_add_lam'_pos hm)]

/-- Strict inequality `\beta_c' < 4` when `0 < \alpha + \alpha'` and `\mu < 1`
(`manuscript.tex:561`). -/
theorem betaCPrime_lt_four {m : MaterialModel} (hm : m.IsPhysical) (hsum : 0 < m.alpha + m.alpha')
    (hmu : m.mu < 1) : m.betaCPrime < 4 := by
  rw [MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def]
  linarith [div_pos (mul_pos (div_pos hsum two_pos) (sub_pos.mpr hmu)) (one_add_lamBar_pos hm)]

/-- Equal opacities (`\alpha = \alpha'`, `\lambda = \lambda'`) yield `\beta_c = \beta_c'`
(`manuscript.tex:583`). -/
theorem betaC_eq_betaCPrime_of_equal_opacities {m : MaterialModel} (hα : m.alpha = m.alpha')
    (hlam : m.lam = m.lam') : m.betaC = m.betaCPrime := by
  rw [MaterialModel.betaC_def, MaterialModel.betaCPrime_def, MaterialModel.alphaBar_def,
    MaterialModel.lamBar_def, hα, hlam]; ring_nf

/-- Factorization `tauDenom = (1 + \lambda')(\beta - \beta_c)` whenever `1 + \lambda' \ne 0`. -/
theorem tauDenom_eq_of_betaC {m : MaterialModel} (hlam' : 1 + m.lam' ≠ 0) :
    m.tauDenom = (1 + m.lam') * (m.beta - m.betaC) := by
  rw [MaterialModel.tauDenom_def, MaterialModel.betaC_def]; field_simp [hlam']; ring

/-- Non-vanishing equivalence `tauDenom \ne 0 \iff \beta \ne \beta_c` when `1 + \lambda' \ne 0`. -/
theorem tauDenom_ne_zero_iff_beta_ne_betaC {m : MaterialModel} (hlam' : 1 + m.lam' ≠ 0) :
    m.tauDenom ≠ 0 ↔ m.beta ≠ m.betaC := by
  rw [tauDenom_eq_of_betaC hlam', mul_ne_zero_iff, and_iff_right hlam', sub_ne_zero]

/-- Factorization `omegaDenom = 2(1 + \overline{\lambda})(\beta - \beta_c')` whenever
`1 + \overline{\lambda} \ne 0`. -/
theorem omegaDenom_eq_of_betaCPrime {m : MaterialModel} (hlamBar : 1 + m.lamBar ≠ 0) :
    m.omegaDenom = 2 * (1 + m.lamBar) * (m.beta - m.betaCPrime) := by
  have h1 : (1 + m.lamBar) * (m.beta - m.betaCPrime) =
      (1 + m.lamBar) * (m.beta - 4) + m.alphaBar * (1 - m.mu) := by
    rw [MaterialModel.betaCPrime_def]
    linear_combination mul_div_cancel₀ (m.alphaBar * (1 - m.mu)) hlamBar
  rw [mul_assoc 2, h1, MaterialModel.omegaDenom_def, MaterialModel.alphaBar_def,
    MaterialModel.lamBar_def]; ring

/-- Non-vanishing equivalence `omegaDenom \ne 0 \iff \beta \ne \beta_c'` when
`1 + \overline{\lambda} \ne 0`. -/
theorem omegaDenom_ne_zero_iff_beta_ne_betaCPrime {m : MaterialModel}
    (hlamBar : 1 + m.lamBar ≠ 0) : m.omegaDenom ≠ 0 ↔ m.beta ≠ m.betaCPrime := by
  rw [omegaDenom_eq_of_betaCPrime hlamBar, mul_ne_zero_iff,
    and_iff_right (mul_ne_zero two_ne_zero hlamBar), sub_ne_zero]

/-- Eq. `(31)`: `\tau(\beta) = ((1 - \mu)/(1 + \lambda')) /
(\beta - \beta_c)`. -/
theorem tau_eq_betaForm {m : MaterialModel} (hlam' : 1 + m.lam' ≠ 0) :
    m.tau = ((1 - m.mu) / (1 + m.lam')) / (m.beta - m.betaC) := by
  rw [MaterialModel.tau_def, tauDenom_eq_of_betaC hlam', div_div, mul_comm]

/-- Eq. `(32)`: `\omega(\beta) = (1 / (1 + \overline{\lambda})) *
(\beta - 4) / (\beta - \beta_c')`. -/
theorem omega_eq_betaForm {m : MaterialModel} (hlamBar : 1 + m.lamBar ≠ 0) :
    m.omega = (1 / (1 + m.lamBar)) * (m.beta - 4) / (m.beta - m.betaCPrime) := by
  rw [MaterialModel.omega_def, omegaDenom_eq_of_betaCPrime hlamBar, mul_assoc 2,
    mul_div_mul_left _ _ two_ne_zero, ← div_div, div_eq_mul_inv (m.beta - 4),
    mul_comm (m.beta - 4), ← one_div]

/-- Eq. `(33)`: `\delta(\beta) = ((1 + \overline{\lambda}) /
(1 + \lambda')) * ((\beta - \beta_c') / (\beta - \beta_c))` under non-vanishing denominators. -/
theorem delta_eq_betaForm {m : MaterialModel} (hlam' : 1 + m.lam' ≠ 0)
    (hlamBar : 1 + m.lamBar ≠ 0) (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) :
    m.delta = ((1 + m.lamBar) / (1 + m.lam')) * ((m.beta - m.betaCPrime) / (m.beta - m.betaC)) := by
  have hβc := sub_ne_zero.mpr ((tauDenom_ne_zero_iff_beta_ne_betaC hlam').mp hτ)
  rw [delta_eq_deltaAlt hτ hω hnd, MaterialModel.deltaAlt_def, show m.alpha' * (1 - m.mu) +
      (m.beta - 4) * (1 + m.lam') = m.tauDenom by rw [MaterialModel.tauDenom_def, add_comm],
    show (1 / 2 : ℝ) * (1 + (m.alpha * (1 - m.mu) + (m.beta - 4) * (1 + m.lam)) / m.tauDenom) =
      m.omegaDenom / (2 * m.tauDenom) by
      field_simp [hτ]; rw [MaterialModel.tauDenom_def, MaterialModel.omegaDenom_def]; ring,
    omegaDenom_eq_of_betaCPrime hlamBar, tauDenom_eq_of_betaC hlam']
  field_simp [hlamBar, hlam', hβc]

/-! ### 2. `IsValidSimilarity` and Sign Classification for `\mu < 1` -/

namespace MaterialModel

/-- Validity predicate for the self-similar Marshak wave solution (`manuscript.tex:533-535`,
`573-578`): non-vanishing denominators, `2 - \omega(1 + \lambda) \ne 0`, `\omega < 1`, and
`0 < \delta`. -/
def IsValidSimilarity (m : MaterialModel) : Prop :=
  m.tauDenom ≠ 0 ∧ m.omegaDenom ≠ 0 ∧ 2 - m.omega * (1 + m.lam) ≠ 0 ∧ m.omega < 1 ∧ 0 < m.delta

/-- Definitional formula for `MaterialModel.IsValidSimilarity`. -/
theorem isValidSimilarity_def (m : MaterialModel) : m.IsValidSimilarity = (m.tauDenom ≠ 0 ∧
    m.omegaDenom ≠ 0 ∧ 2 - m.omega * (1 + m.lam) ≠ 0 ∧ m.omega < 1 ∧ 0 < m.delta) := by rfl

/-- Definitional equivalence for `MaterialModel.IsValidSimilarity`. -/
@[simp] lemma isValidSimilarity_iff (m : MaterialModel) : m.IsValidSimilarity ↔ m.tauDenom ≠ 0 ∧
    m.omegaDenom ≠ 0 ∧ 2 - m.omega * (1 + m.lam) ≠ 0 ∧ m.omega < 1 ∧ 0 < m.delta := by rfl

end MaterialModel

/-- When `\mu < 1`, `\tau < 0 \iff \beta < \beta_c` (`manuscript.tex:561-562`). -/
theorem tau_neg_iff_lt_betaC {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu < 1) :
    m.tau < 0 ↔ m.beta < m.betaC := by
  have hlam' := one_add_lam'_pos hm; have hc := div_pos (sub_pos.mpr hmu) hlam'
  rw [tau_eq_betaForm hlam'.ne', div_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ sub_neg.mp h1.2) (fun h1 ↦ absurd h1.1 (not_lt.mpr hc.le)),
    fun h ↦ Or.inl ⟨hc, sub_neg.mpr h⟩⟩

/-- When `\mu < 1`, `0 < \tau \iff \beta_c < \beta` (`manuscript.tex:562`). -/
theorem tau_pos_iff_betaC_lt {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu < 1) :
    0 < m.tau ↔ m.betaC < m.beta := by
  have hlam' := one_add_lam'_pos hm; have hc := div_pos (sub_pos.mpr hmu) hlam'
  rw [tau_eq_betaForm hlam'.ne', div_pos_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ sub_pos.mp h1.2) (fun h1 ↦ absurd h1.1 (not_lt.mpr hc.le)),
    fun h ↦ Or.inl ⟨hc, sub_pos.mpr h⟩⟩

/-- When `\mu < 1` and `tauDenom \ne 0`, `\tau \ne 0` (`manuscript.tex:562-563`). -/
theorem tau_ne_zero_of_mu_lt_one {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu < 1)
    (hτ : m.tauDenom ≠ 0) : m.tau ≠ 0 := by
  rcases lt_or_gt_of_ne ((tauDenom_ne_zero_iff_beta_ne_betaC (one_add_lam'_pos hm).ne').mp hτ) with
    h | h
  exacts [((tau_neg_iff_lt_betaC hm hmu).mpr h).ne, ((tau_pos_iff_betaC_lt hm hmu).mpr h).ne']

/-- Characterization of negative `\omega`: `\omega < 0 \iff \beta_c' < \beta < 4`
(`manuscript.tex:565`). -/
theorem omega_neg_iff_between {m : MaterialModel} (hm : m.IsPhysical) :
    m.omega < 0 ↔ m.betaCPrime < m.beta ∧ m.beta < 4 := by
  have hlamBar := one_add_lamBar_pos hm; have hc := one_div_pos.mpr hlamBar
  have hle := betaCPrime_le_four hm; rw [omega_eq_betaForm hlamBar.ne', div_neg_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ?_) (fun ⟨h1, h2⟩ ↦ ⟨sub_pos.mp h2, by nlinarith⟩),
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨mul_neg_of_pos_of_neg hc (sub_neg.mpr h2), sub_pos.mpr h1⟩⟩
  have := (mul_pos_iff_of_pos_left hc).mp h1; linarith [sub_neg.mp h2]

/-- Characterization of `\omega = 0` under `omegaDenom \ne 0`: `\omega = 0 \iff \beta = 4`
(`manuscript.tex:566`). -/
theorem omega_eq_zero_iff_beta_eq_four {m : MaterialModel} (hω : m.omegaDenom ≠ 0) :
    m.omega = 0 ↔ m.beta = 4 := by
  rw [MaterialModel.omega_def, div_eq_zero_iff, or_iff_left hω]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩

/-- For `\beta < \beta_c'`, `\omega > 0` (`manuscript.tex:566`). -/
theorem omega_pos_of_lt_betaCPrime {m : MaterialModel} (hm : m.IsPhysical)
    (hβ : m.beta < m.betaCPrime) : 0 < m.omega := by
  have hlamBar := one_add_lamBar_pos hm
  exact (omega_eq_betaForm hlamBar.ne').symm ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (one_div_pos.mpr hlamBar) (sub_neg.mpr (lt_of_lt_of_le hβ (betaCPrime_le_four hm))))
    (sub_neg.mpr hβ)

/-- For `4 < \beta`, `\omega > 0` (`manuscript.tex:566`). -/
theorem omega_pos_of_four_lt {m : MaterialModel} (hm : m.IsPhysical) (hβ : 4 < m.beta) :
    0 < m.omega := by
  have hlamBar := one_add_lamBar_pos hm
  exact (omega_eq_betaForm hlamBar.ne').symm ▸ div_pos (mul_pos (one_div_pos.mpr hlamBar)
    (sub_pos.mpr hβ)) (sub_pos.mpr (lt_of_le_of_lt (betaCPrime_le_four hm) hβ))

/-- Characterization of positive `\omega`: `0 < \omega \iff \beta < \beta_c' \lor 4 < \beta`. -/
theorem omega_pos_iff {m : MaterialModel} (hm : m.IsPhysical) :
    0 < m.omega ↔ m.beta < m.betaCPrime ∨ 4 < m.beta := by
  refine ⟨fun hpos ↦ ?_, fun h ↦ h.elim (omega_pos_of_lt_betaCPrime hm) (omega_pos_of_four_lt hm)⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle.1 with heq | hgt
  · rw [MaterialModel.omega_def, omegaDenom_eq_of_betaCPrime (one_add_lamBar_pos hm).ne',
      ← heq, sub_self, mul_zero, div_zero] at hpos; exact lt_irrefl 0 hpos
  · rcases eq_or_lt_of_le hle.2 with heq4 | hlt4
    · linarith [show m.omega = 0 by rw [MaterialModel.omega_def, heq4]; norm_num]
    · linarith [(omega_neg_iff_between hm).mpr ⟨hgt, hlt4⟩]

/-- For `\beta > \beta_c'` (with `\beta_c' < 4`), `\omega < 1 / (1 + \overline{\lambda})`
(`manuscript.tex:568-569`). -/
theorem omega_lt_inv_one_add_lamBar {m : MaterialModel} (hm : m.IsPhysical)
    (hsum : 0 < m.alpha + m.alpha') (hmu : m.mu < 1) (hβ : m.betaCPrime < m.beta) :
    m.omega < 1 / (1 + m.lamBar) := by
  have hlamBar := one_add_lamBar_pos hm; rw [omega_eq_betaForm hlamBar.ne', mul_div_assoc]
  have hf : (m.beta - 4) / (m.beta - m.betaCPrime) < 1 :=
    (div_lt_one (sub_pos.mpr hβ)).mpr (by linarith [betaCPrime_lt_four hm hsum hmu])
  simpa only [mul_one] using mul_lt_mul_of_pos_left hf (one_div_pos.mpr hlamBar)

/-- When `0 < \lambda + \lambda'`, `1 / (1 + \overline{\lambda}) < 1` (`manuscript.tex:569`). -/
theorem inv_one_add_lamBar_lt_one {m : MaterialModel} (hm : m.IsPhysical)
    (hlam : 0 < m.lam + m.lam') : 1 / (1 + m.lamBar) < 1 := by
  rw [div_lt_one (one_add_lamBar_pos hm), MaterialModel.lamBar_def]; linarith

/-- For `\beta > \beta_c'` under `\beta_c' < 4 \lor 0 < \lambda + \lambda'`, `\omega < 1`
(`manuscript.tex:568-569`). -/
theorem omega_lt_one_of_betaCPrime_lt {m : MaterialModel} (hm : m.IsPhysical)
    (hndg : m.betaCPrime < 4 ∨ 0 < m.lam + m.lam') (hβ : m.betaCPrime < m.beta) :
    m.omega < 1 := by
  have hlamBar := one_add_lamBar_pos hm
  rw [omega_eq_betaForm hlamBar.ne', one_div_mul_eq_div, div_div,
    div_lt_one (mul_pos hlamBar (sub_pos.mpr hβ)), MaterialModel.lamBar_def]
  rcases hndg with hbc | hlam
  · nlinarith [hm.lam_nonneg, hm.lam'_nonneg, sub_pos.mpr hβ]
  · nlinarith [betaCPrime_le_four hm, sub_pos.mpr hβ]

/-- Strictly between the critical exponents (`\min(\beta_c, \beta_c') < \beta < \max(\beta_c,
\beta_c')`), `\delta < 0` whenever `2 - \omega(1 + \lambda) \ne 0` (`manuscript.tex:570`). -/
theorem delta_neg_of_strictly_between {m : MaterialModel} (hm : m.IsPhysical)
    (hmin : min m.betaC m.betaCPrime < m.beta) (hmax : m.beta < max m.betaC m.betaCPrime)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) : m.delta < 0 := by
  have hlam' := one_add_lam'_pos hm; have hlamBar := one_add_lamBar_pos hm
  have hpref : 0 < (1 + m.lamBar) / (1 + m.lam') := div_pos hlamBar hlam'
  rcases lt_trichotomy m.betaC m.betaCPrime with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at hmin; rw [max_eq_right hlt.le] at hmax
    rw [delta_eq_betaForm hlam'.ne' hlamBar.ne' ((tauDenom_ne_zero_iff_beta_ne_betaC hlam'.ne').mpr
      hmin.ne') ((omegaDenom_ne_zero_iff_beta_ne_betaCPrime hlamBar.ne').mpr hmax.ne) hnd]
    exact mul_neg_of_pos_of_neg hpref (div_neg_of_neg_of_pos (sub_neg.mpr hmax) (sub_pos.mpr hmin))
  · simp only [heq, min_self, max_self] at hmin hmax; linarith
  · rw [min_eq_right hgt.le] at hmin; rw [max_eq_left hgt.le] at hmax
    rw [delta_eq_betaForm hlam'.ne' hlamBar.ne' ((tauDenom_ne_zero_iff_beta_ne_betaC hlam'.ne').mpr
      hmax.ne) ((omegaDenom_ne_zero_iff_beta_ne_betaCPrime hlamBar.ne').mpr hmin.ne') hnd]
    exact mul_neg_of_pos_of_neg hpref (div_neg_of_pos_of_neg (sub_pos.mpr hmin) (sub_neg.mpr hmax))

/-- The similarity solution is always invalid on the closed critical interval
`[\min(\beta_c, \beta_c'), \max(\beta_c, \beta_c')]` (`manuscript.tex:575-577`). -/
theorem not_isValidSimilarity_between_crit {m : MaterialModel} (hm : m.IsPhysical)
    (hmin : min m.betaC m.betaCPrime ≤ m.beta) (hmax : m.beta ≤ max m.betaC m.betaCPrime) :
    ¬ m.IsValidSimilarity := by
  rintro ⟨hτ, hω, hnd, _, hδ⟩
  have hne_c := (tauDenom_ne_zero_iff_beta_ne_betaC (one_add_lam'_pos hm).ne').mp hτ
  have hne_cp := (omegaDenom_ne_zero_iff_beta_ne_betaCPrime (one_add_lamBar_pos hm).ne').mp hω
  linarith [delta_neg_of_strictly_between hm (min_lt_iff.mpr ((min_le_iff.mp hmin).imp
    (lt_of_le_of_ne · hne_c.symm) (lt_of_le_of_ne · hne_cp.symm))) (lt_max_iff.mpr
    ((le_max_iff.mp hmax).imp (lt_of_le_of_ne · hne_c) (lt_of_le_of_ne · hne_cp))) hnd]

private lemma two_sub_omega_mul_one_add_lam {m : MaterialModel} (hω : m.omegaDenom ≠ 0) :
    2 - m.omega * (1 + m.lam) = 2 * (m.tauDenom + m.alpha * (1 - m.mu)) / m.omegaDenom := by
  rw [MaterialModel.omega_def]; field_simp [hω]
  rw [MaterialModel.omegaDenom_def, MaterialModel.tauDenom_def]; ring

/-- Above both critical exponents (`\max(\beta_c, \beta_c') < \beta`) with `\mu < 1` and
`0 < \alpha + \alpha' \lor 0 < \lambda + \lambda'`, the similarity solution is valid with
`\tau > 0`, `\delta > 0`, and `\omega < 1` (`manuscript.tex:569-573, 601-602`). -/
theorem isValidSimilarity_of_max_crit_lt {m : MaterialModel} (hm : m.IsPhysical)
    (hmu : m.mu < 1) (hnondeg : 0 < m.alpha + m.alpha' ∨ 0 < m.lam + m.lam')
    (hmax : max m.betaC m.betaCPrime < m.beta) :
    m.IsValidSimilarity ∧ 0 < m.tau ∧ 0 < m.delta ∧ m.omega < 1 := by
  have hbc := lt_of_le_of_lt (le_max_left _ _) hmax
  have hbcp := lt_of_le_of_lt (le_max_right _ _) hmax
  have hlam' := one_add_lam'_pos hm; have hlamBar := one_add_lamBar_pos hm
  have hτ_pos : 0 < m.tauDenom := tauDenom_eq_of_betaC hlam'.ne' ▸ mul_pos hlam' (sub_pos.mpr hbc)
  have hω_pos : 0 < m.omegaDenom :=
    omegaDenom_eq_of_betaCPrime hlamBar.ne' ▸ mul_pos (mul_pos two_pos hlamBar) (sub_pos.mpr hbcp)
  have hnd : 2 - m.omega * (1 + m.lam) ≠ 0 := by
    rw [two_sub_omega_mul_one_add_lam hω_pos.ne']
    exact (div_pos (by linarith [mul_nonneg hm.alpha_nonneg (sub_pos.mpr hmu).le]) hω_pos).ne'
  have hω_lt := omega_lt_one_of_betaCPrime_lt hm (hnondeg.imp (betaCPrime_lt_four hm · hmu) id) hbcp
  have hδ_pos : 0 < m.delta := delta_eq_betaForm hlam'.ne' hlamBar.ne' hτ_pos.ne' hω_pos.ne' hnd ▸
    mul_pos (div_pos hlamBar hlam') (div_pos (sub_pos.mpr hbcp) (sub_pos.mpr hbc))
  exact ⟨⟨hτ_pos.ne', hω_pos.ne', hnd, hω_lt, hδ_pos⟩,
    (tau_pos_iff_betaC_lt hm hmu).mpr hbc, hδ_pos, hω_lt⟩

/-- Below both critical exponents (`\beta < \min(\beta_c, \beta_c')`), `\delta > 0` whenever
`2 - \omega(1 + \lambda) \ne 0` (`manuscript.tex:573-575`). -/
theorem delta_pos_of_lt_min_crit {m : MaterialModel} (hm : m.IsPhysical)
    (hmin : m.beta < min m.betaC m.betaCPrime) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) :
    0 < m.delta := by
  have hbc := lt_of_lt_of_le hmin (min_le_left _ _)
  have hbcp := lt_of_lt_of_le hmin (min_le_right _ _)
  have hlam' := one_add_lam'_pos hm; have hlamBar := one_add_lamBar_pos hm
  rw [delta_eq_betaForm hlam'.ne' hlamBar.ne' ((tauDenom_ne_zero_iff_beta_ne_betaC hlam'.ne').mpr
    hbc.ne) ((omegaDenom_ne_zero_iff_beta_ne_betaCPrime hlamBar.ne').mpr hbcp.ne) hnd]
  exact mul_pos (div_pos hlamBar hlam') (div_pos_of_neg_of_neg (sub_neg.mpr hbcp) (sub_neg.mpr hbc))

/-- Below both critical exponents (`\beta < \min(\beta_c, \beta_c')`), validity reduces to
`\omega < 1 \land 2 - \omega(1 + \lambda) \ne 0` (`manuscript.tex:573-575`). -/
theorem isValidSimilarity_below_min_crit_iff_and {m : MaterialModel} (hm : m.IsPhysical)
    (hmin : m.beta < min m.betaC m.betaCPrime) :
    m.IsValidSimilarity ↔ m.omega < 1 ∧ 2 - m.omega * (1 + m.lam) ≠ 0 := by
  have hτ := (tauDenom_ne_zero_iff_beta_ne_betaC (one_add_lam'_pos hm).ne').mpr
    (lt_of_lt_of_le hmin (min_le_left _ _)).ne
  have hω := (omegaDenom_ne_zero_iff_beta_ne_betaCPrime (one_add_lamBar_pos hm).ne').mpr
    (lt_of_lt_of_le hmin (min_le_right _ _)).ne
  exact ⟨fun ⟨_, _, hnd, hω1, _⟩ ↦ ⟨hω1, hnd⟩,
    fun ⟨hω1, hnd⟩ ↦ ⟨hτ, hω, hnd, hω1, delta_pos_of_lt_min_crit hm hmin hnd⟩⟩

/-- Below both critical exponents (`\beta < \min(\beta_c, \beta_c')`) with
`2 - \omega(1 + \lambda) \ne 0`, validity is equivalent to `\omega < 1`
(`manuscript.tex:573-575`). -/
theorem isValidSimilarity_below_min_crit_iff {m : MaterialModel} (hm : m.IsPhysical)
    (hmin : m.beta < min m.betaC m.betaCPrime) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) :
    m.IsValidSimilarity ↔ m.omega < 1 := by
  rw [isValidSimilarity_below_min_crit_iff_and hm hmin, and_iff_left hnd]

/-- Valid similarity solutions with `\tau < 0` only occur when `\omega > 0`
(`manuscript.tex:571-572`). -/
theorem omega_pos_of_valid_tau_neg {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu < 1)
    (hval : m.IsValidSimilarity) (hτ : m.tau < 0) : 0 < m.omega := by
  by_contra! hle
  have hbcp : m.betaCPrime ≤ m.beta := by
    by_contra! hlt; exact absurd (omega_pos_of_lt_betaCPrime hm hlt) (not_lt.mpr hle)
  exact not_isValidSimilarity_between_crit hm (min_le_of_right_le hbcp)
    (le_max_of_le_left ((tau_neg_iff_lt_betaC hm hmu).mp hτ).le) hval

/-- When `\beta_c < 0` and `\beta_c' < 0` (with `\mu < 1`), every physical model (`\beta \ge 0`)
has a valid similarity solution with `\tau > 0` (`manuscript.tex:604-606`). -/
theorem isValidSimilarity_for_all_beta_of_neg_crit {m : MaterialModel} (hm : m.IsPhysical)
    (hmu : m.mu < 1) (hbc : m.betaC < 0) (hbcp : m.betaCPrime < 0) :
    m.IsValidSimilarity ∧ 0 < m.tau := by
  rw [MaterialModel.betaC_def] at hbc
  have hα' : m.alpha' ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_div, sub_zero] at hbc; linarith
  have hsum : 0 < m.alpha + m.alpha' := by
    linarith [hm.alpha_nonneg, lt_of_le_of_ne hm.alpha'_nonneg hα'.symm]
  have hres := isValidSimilarity_of_max_crit_lt hm hmu (Or.inl hsum)
    (lt_of_lt_of_le (max_lt (by rwa [MaterialModel.betaC_def]) hbcp) hm.beta_nonneg)
  exact ⟨hres.1, hres.2.1⟩

/-- Equal-opacity case (`\alpha = \alpha'`, `\lambda = \lambda'`): for `\beta > \beta_c` (with
`\mu < 1` and `0 < \alpha + \alpha' \lor 0 < \lambda + \lambda'`), the similarity solution is
valid with `\tau > 0` and `\delta = 1` (`manuscript.tex:589-591, 595-597`). -/
theorem valid_of_betaC_lt_equal_opacities {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hmu : m.mu < 1)
    (hnondeg : 0 < m.alpha + m.alpha' ∨ 0 < m.lam + m.lam') (hβ : m.betaC < m.beta) :
    m.IsValidSimilarity ∧ 0 < m.tau ∧ m.delta = 1 := by
  have hmax : max m.betaC m.betaCPrime < m.beta := by
    rwa [← betaC_eq_betaCPrime_of_equal_opacities hα hlam, max_self]
  obtain ⟨hval, hτpos, _, _⟩ := isValidSimilarity_of_max_crit_lt hm hmu hnondeg hmax
  exact ⟨hval, hτpos, delta_eq_one_of_equal_opacities hα hlam hval.1 hval.2.2.1⟩

/-! ### 3. Case `\mu = 1`, `\beta \ne 4` (Eqs. `(37)`–`(39)`) -/

private lemma two_sub_inv_one_add_lamBar_mul {m : MaterialModel} (hlamBar : 1 + m.lamBar ≠ 0) :
    2 - (1 / (1 + m.lamBar)) * (1 + m.lam) = (1 + m.lam') / (1 + m.lamBar) := by
  field_simp [hlamBar]; rw [MaterialModel.lamBar_def]; ring

/-- Eq. `(37)`: when `\mu = 1`, `\tau = 0`. -/
theorem tau_eq_zero_of_mu_one {m : MaterialModel} (hmu : m.mu = 1) : m.tau = 0 := by
  rw [MaterialModel.tau_def, hmu, sub_self, zero_div]

/-- Eq. `(38)`: when `\mu = 1` and `\beta \ne 4`,
`\omega = 1 / (1 + \overline{\lambda})`. -/
theorem omega_eq_of_mu_one {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu = 1)
    (hβ : m.beta ≠ 4) : m.omega = 1 / (1 + m.lamBar) := by
  have hlamBar := one_add_lamBar_pos hm
  rw [omega_eq_betaForm hlamBar.ne',
    show m.betaCPrime = 4 by rw [MaterialModel.betaCPrime_def, hmu]; simp]
  field_simp [hlamBar.ne', sub_ne_zero.mpr hβ]

private lemma mu_one_denoms_ne {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu = 1)
    (hβ : m.beta ≠ 4) : m.tauDenom ≠ 0 ∧ m.omegaDenom ≠ 0 ∧ 2 - m.omega * (1 + m.lam) ≠ 0 := by
  have hlam' := one_add_lam'_pos hm; have hlamBar := one_add_lamBar_pos hm
  have hsub := sub_ne_zero.mpr hβ
  refine ⟨by rw [MaterialModel.tauDenom_def, hmu]; simp [hsub, hlam'.ne'], ?_, ?_⟩
  · rw [MaterialModel.omegaDenom_def, hmu, sub_self, mul_zero, add_zero,
      show 2 + m.lam + m.lam' = 2 * (1 + m.lamBar) by rw [MaterialModel.lamBar_def]; ring]
    exact mul_ne_zero hsub (mul_ne_zero two_ne_zero hlamBar.ne')
  · rw [omega_eq_of_mu_one hm hmu hβ, two_sub_inv_one_add_lamBar_mul hlamBar.ne']
    exact (div_pos hlam' hlamBar).ne'

/-- Eq. `(39)`: when `\mu = 1` and `\beta \ne 4`,
`\delta = (1 + \overline{\lambda}) / (1 + \lambda')`. -/
theorem delta_eq_of_mu_one {m : MaterialModel} (hm : m.IsPhysical) (hmu : m.mu = 1)
    (hβ : m.beta ≠ 4) : m.delta = (1 + m.lamBar) / (1 + m.lam') := by
  obtain ⟨hτ, hω, hnd⟩ := mu_one_denoms_ne hm hmu hβ
  rw [delta_eq_betaForm (one_add_lam'_pos hm).ne' (one_add_lamBar_pos hm).ne' hτ hω hnd,
    show m.betaC = 4 by rw [MaterialModel.betaC_def, hmu]; simp,
    show m.betaCPrime = 4 by rw [MaterialModel.betaCPrime_def, hmu]; simp,
    div_self (sub_ne_zero.mpr hβ), mul_one]

/-- Exact validity characterization when `\mu = 1`: `m.IsValidSimilarity \iff \beta \ne 4 \land
0 < \lambda + \lambda'` (`manuscript.tex:610-622`). -/
theorem isValidSimilarity_iff_of_mu_one {m : MaterialModel} (hm : m.IsPhysical)
    (hmu : m.mu = 1) : m.IsValidSimilarity ↔ m.beta ≠ 4 ∧ 0 < m.lam + m.lam' := by
  have hlam' := one_add_lam'_pos hm; have hlamBar := one_add_lamBar_pos hm
  refine ⟨fun ⟨hτ, _, _, hω1, _⟩ ↦ ?_, fun ⟨hβ, hlam⟩ ↦ ?_⟩
  · have hβ : m.beta ≠ 4 := fun h4 ↦ hτ (by rw [MaterialModel.tauDenom_def, hmu, h4]; ring)
    rw [omega_eq_of_mu_one hm hmu hβ, div_lt_one hlamBar, MaterialModel.lamBar_def] at hω1
    exact ⟨hβ, by linarith⟩
  · obtain ⟨hτ, hω, hnd⟩ := mu_one_denoms_ne hm hmu hβ
    have hω1 : m.omega < 1 := omega_eq_of_mu_one hm hmu hβ ▸ inv_one_add_lamBar_lt_one hm hlam
    exact ⟨hτ, hω, hnd, hω1, delta_eq_of_mu_one hm hmu hβ ▸ div_pos hlamBar hlam'⟩

/-- Sufficient validity condition when `\mu = 1`: `\beta \ne 4` and `0 < \lambda + \lambda'`
imply `m.IsValidSimilarity` (`manuscript.tex:610-622`). -/
theorem isValidSimilarity_of_mu_one_pos_lamBar {m : MaterialModel} (hm : m.IsPhysical)
    (hmu : m.mu = 1) (hβ : m.beta ≠ 4) (hlam : 0 < m.lam + m.lam') : m.IsValidSimilarity :=
  (isValidSimilarity_iff_of_mu_one hm hmu).mpr ⟨hβ, hlam⟩

/-! ### 4. Table I Materials and Erratum 4 (`manuscript.tex:587-589, 631-673`) -/

/-- Table I model for gold (`Au`, `manuscript.tex:639`). -/
noncomputable def auTable1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 15 / 10,
  alpha' := 15 / 10, lam := 2 / 10, lam' := 2 / 10, beta := 16 / 10, mu := 14 / 100 }

/-- Definitional formula for `auTable1`. -/
theorem auTable1_def : auTable1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 15 / 10,
  alpha' := 15 / 10, lam := 2 / 10, lam' := 2 / 10, beta := 16 / 10, mu := 14 / 100 } := by rfl

/-- Table I model for aluminum (`Al`, `manuscript.tex:640`). -/
noncomputable def alTable1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 31 / 10,
  alpha' := 31 / 10, lam := 368 / 1000, lam' := 368 / 1000, beta := 12 / 10, mu := 0 }

/-- Definitional formula for `alTable1`. -/
theorem alTable1_def : alTable1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 31 / 10,
  alpha' := 31 / 10, lam := 368 / 1000, lam' := 368 / 1000, beta := 12 / 10, mu := 0 } := by rfl

/-- Table I model for silica (`SiO_2`, `manuscript.tex:641`). -/
noncomputable def sio2Table1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 2, alpha' := 2,
  lam := 61 / 100, lam' := 61 / 100, beta := 123 / 100, mu := 1 / 10 }

/-- Definitional formula for `sio2Table1`. -/
theorem sio2Table1_def : sio2Table1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 2, alpha' := 2,
  lam := 61 / 100, lam' := 61 / 100, beta := 123 / 100, mu := 1 / 10 } := by rfl

/-- Table I model for tantalum pentoxide (`Ta_2O_5`, `manuscript.tex:642`). -/
noncomputable def ta2o5Table1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 178 / 100,
  alpha' := 178 / 100, lam := 24 / 100, lam' := 24 / 100, beta := 137 / 100, mu := 12 / 100 }

/-- Definitional formula for `ta2o5Table1`. -/
theorem ta2o5Table1_def : ta2o5Table1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 178 / 100,
  alpha' := 178 / 100, lam := 24 / 100, lam' := 24 / 100, beta := 137 / 100,
  mu := 12 / 100 } := by rfl

/-- Table I model for plastic foam (`C_{15}H_{20}O_6`, `manuscript.tex:643`). -/
noncomputable def foamTable1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 529 / 100,
  alpha' := 529 / 100, lam := 95 / 100, lam' := 95 / 100, beta := 94 / 100, mu := 38 / 1000 }

/-- Definitional formula for `foamTable1`. -/
theorem foamTable1_def : foamTable1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 529 / 100,
  alpha' := 529 / 100, lam := 95 / 100, lam' := 95 / 100, beta := 94 / 100,
  mu := 38 / 1000 } := by rfl

/-- Table I model for an ideal gas with free-free opacity (`manuscript.tex:644`). -/
noncomputable def idealGasTable1 : MaterialModel := {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 35 / 10,
  alpha' := 35 / 10, lam := 1, lam' := 1, beta := 1, mu := 0 }

/-- Definitional formula for `idealGasTable1`. -/
theorem idealGasTable1_def : idealGasTable1 = {
  c := 30, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1, alpha := 35 / 10,
  alpha' := 35 / 10, lam := 1, lam' := 1, beta := 1, mu := 0 } := by rfl

private lemma table1_check {m : MaterialModel} (hm : m.IsPhysical) (hbc : m.beta < m.betaC)
    (hω : 1 < m.omega) : m.IsPhysical ∧ m.beta < m.betaC ∧ 1 < m.omega ∧ ¬ m.IsValidSimilarity :=
  ⟨hm, hbc, hω, fun h ↦ absurd h.2.2.2.1 (not_lt.mpr hω.le)⟩

/-- All six Table I materials (`Au`, `Al`, `SiO_2`, `Ta_2O_5`, `C_{15}H_{20}O_6`, `Ideal Gas`) are
physical and satisfy `\beta_m < \beta_c` and `1 < \omega`, so none admit a valid self-similar
solution at `\beta_m` (`manuscript.tex:591-595, 639-644`). -/
theorem table1_models_invalid :
    (auTable1.IsPhysical ∧ auTable1.beta < auTable1.betaC ∧ 1 < auTable1.omega ∧
      ¬ auTable1.IsValidSimilarity) ∧
    (alTable1.IsPhysical ∧ alTable1.beta < alTable1.betaC ∧ 1 < alTable1.omega ∧
      ¬ alTable1.IsValidSimilarity) ∧
    (sio2Table1.IsPhysical ∧ sio2Table1.beta < sio2Table1.betaC ∧ 1 < sio2Table1.omega ∧
      ¬ sio2Table1.IsValidSimilarity) ∧
    (ta2o5Table1.IsPhysical ∧ ta2o5Table1.beta < ta2o5Table1.betaC ∧ 1 < ta2o5Table1.omega ∧
      ¬ ta2o5Table1.IsValidSimilarity) ∧
    (foamTable1.IsPhysical ∧ foamTable1.beta < foamTable1.betaC ∧ 1 < foamTable1.omega ∧
      ¬ foamTable1.IsValidSimilarity) ∧
    (idealGasTable1.IsPhysical ∧ idealGasTable1.beta < idealGasTable1.betaC ∧
      1 < idealGasTable1.omega ∧ ¬ idealGasTable1.IsValidSimilarity) := by
  refine ⟨table1_check ?_ ?_ ?_, table1_check ?_ ?_ ?_, table1_check ?_ ?_ ?_,
    table1_check ?_ ?_ ?_, table1_check ?_ ?_ ?_, table1_check ?_ ?_ ?_⟩ <;>
    (try rw [MaterialModel.betaC_def]) <;>
    (try rw [MaterialModel.omega_def, MaterialModel.omegaDenom_def]) <;>
    (first | rw [auTable1_def] | rw [alTable1_def] | rw [sio2Table1_def] |
      rw [ta2o5Table1_def] | rw [foamTable1_def] | rw [idealGasTable1_def]) <;>
    first | (constructor <;> norm_num) | norm_num

private lemma omegaDenom_neg_of_equal_opacities {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hβ : m.beta < m.betaC) :
    m.omegaDenom < 0 := by
  have hlamBar := one_add_lamBar_pos hm
  rw [omegaDenom_eq_of_betaCPrime hlamBar.ne', ← betaC_eq_betaCPrime_of_equal_opacities hα hlam]
  exact mul_neg_of_pos_of_neg (mul_pos two_pos hlamBar) (sub_neg.mpr hβ)

/-- Sharp Erratum 4 threshold for equal opacities (`\alpha = \alpha'`, `\lambda = \lambda'`) with
`0 < \lambda` and `\beta < \beta_c`: `\omega < 1 \iff \beta < 4 - \alpha(1 - \mu)/\lambda`. -/
theorem equal_opacities_omega_lt_one_iff {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hlam_pos : 0 < m.lam)
    (hβ : m.beta < m.betaC) : m.omega < 1 ↔ m.beta < 4 - m.alpha * (1 - m.mu) / m.lam := by
  have hω_neg := omegaDenom_neg_of_equal_opacities hm hα hlam hβ
  rw [MaterialModel.omega_def, div_lt_one_of_neg hω_neg, MaterialModel.omegaDenom_def, hα, hlam,
    show (m.beta - 4) * (2 + m.lam' + m.lam') + (m.alpha' + m.alpha') * (1 - m.mu) <
      2 * (m.beta - 4) ↔ m.alpha' * (1 - m.mu) < m.lam' * (4 - m.beta) by
        constructor <;> intro h <;> linarith,
    ← hlam, ← hα, ← div_lt_iff₀' hlam_pos]
  constructor <;> intro h <;> linarith

/-- Boundary case `\lambda = \lambda' = 0` of Erratum 4: `\alpha = \alpha' > 0`,
`\lambda = \lambda' = 0`, `\mu < 1`, and `\beta < \beta_c` always yield `1 < \omega`. -/
theorem equal_opacities_one_lt_omega_of_lam_zero {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hlam0 : m.lam = 0) (hmu : m.mu < 1)
    (hα_pos : 0 < m.alpha) (hβ : m.beta < m.betaC) : 1 < m.omega := by
  have hω_neg := omegaDenom_neg_of_equal_opacities hm hα hlam hβ
  rw [MaterialModel.omega_def, one_lt_div_of_neg hω_neg, MaterialModel.omegaDenom_def,
    ← hlam, hlam0, ← hα]
  linarith [mul_pos (show 0 < m.alpha + m.alpha by linarith) (sub_pos.mpr hmu)]

private lemma equal_opacities_withBeta_valid {m : MaterialModel} (hm : m.IsPhysical)
    (hα : m.alpha = m.alpha') (hlam : m.lam = m.lam') (hlam_pos : 0 < m.lam)
    (hlam_le : m.lam ≤ 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβc : β < m.betaC)
    (hth : β < 4 - m.alpha * (1 - m.mu) / m.lam) :
    let mb : MaterialModel := { m with beta := β }
    mb.IsPhysical ∧ mb.beta < mb.betaC ∧ mb.omega < 1 ∧ mb.IsValidSimilarity := by
  intro mb
  have hmb : mb.IsPhysical := { hm with beta_nonneg := hβ0 }
  have hbc : mb.beta < mb.betaC := by
    dsimp only [mb]; rw [MaterialModel.betaC_def] at hβc ⊢; exact hβc
  have hbcp : mb.beta < mb.betaCPrime :=
    betaC_eq_betaCPrime_of_equal_opacities (m := mb) hα hlam ▸ hbc
  have hω1 := (equal_opacities_omega_lt_one_iff hmb hα hlam hlam_pos hbc).mpr hth
  have hnd : 2 - mb.omega * (1 + mb.lam) ≠ 0 := by
    nlinarith [omega_pos_of_lt_betaCPrime hmb hbcp, show mb.lam ≤ 1 from hlam_le]
  exact ⟨hmb, hbc, hω1, (isValidSimilarity_below_min_crit_iff hmb (lt_min hbc hbcp) hnd).mpr hω1⟩

/-- **Erratum 4 counterexample (`Ideal Gas`)**: refuting `manuscript.tex:587-589, 671-673`
(`\omega > 1` and invalidity for all `\beta < \beta_c`). For `Ideal Gas` at `\beta = 0` (and for
every `0 \le \beta < 1/2`), `0 \le \beta < \beta_c` holds yet `\omega < 1` (`\omega(0) = 8/9`) and
the similarity solution is valid. -/
theorem erratum4_omega_lt_one_idealGas :
    let m0 := { idealGasTable1 with beta := 0 }
    (m0.IsPhysical ∧ m0.alpha = m0.alpha' ∧ m0.lam = m0.lam' ∧ m0.mu < 1 ∧
      m0.beta < m0.betaC ∧ m0.omega = 8 / 9 ∧ m0.omega < 1 ∧ m0.IsValidSimilarity) ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 / 2 →
      let m := { idealGasTable1 with beta := β }
      m.IsPhysical ∧ m.beta < m.betaC ∧ m.omega < 1 ∧ m.IsValidSimilarity) := by
  have hgen : ∀ β : ℝ, 0 ≤ β → β < 1 / 2 →
      let m := { idealGasTable1 with beta := β }
      m.IsPhysical ∧ m.beta < m.betaC ∧ m.omega < 1 ∧ m.IsValidSimilarity := fun β h0 htop ↦
    equal_opacities_withBeta_valid table1_models_invalid.2.2.2.2.2.1 (by rw [idealGasTable1_def])
      (by rw [idealGasTable1_def]) (by rw [idealGasTable1_def]; norm_num)
      (by rw [idealGasTable1_def]) h0
      (by rw [MaterialModel.betaC_def, idealGasTable1_def]; linarith)
      (by rw [idealGasTable1_def]; dsimp; linarith)
  obtain ⟨hm0, hbc0, hω1, hval0⟩ := hgen 0 le_rfl (by norm_num)
  refine ⟨⟨hm0, by rw [idealGasTable1_def], by rw [idealGasTable1_def],
    by rw [idealGasTable1_def]; norm_num, hbc0,
    by rw [MaterialModel.omega_def, MaterialModel.omegaDenom_def, idealGasTable1_def]; norm_num,
    hω1, hval0⟩, hgen⟩

/-- **Erratum 4 counterexample (`SiO_2`)**: for the Table I `SiO_2` parameters at `\beta = 1`
(and every `0 \le \beta < 64/61`), `0 \le \beta < \beta_c` holds yet `\omega < 1`
(`\omega(1) = 100/101`) and the similarity solution is valid, refuting `manuscript.tex:587-589,
671-673`. -/
theorem erratum4_omega_lt_one_sio2 :
    let m1 := { sio2Table1 with beta := 1 }
    (m1.IsPhysical ∧ m1.alpha = m1.alpha' ∧ m1.lam = m1.lam' ∧ m1.mu < 1 ∧
      m1.beta < m1.betaC ∧ m1.omega = 100 / 101 ∧ m1.omega < 1 ∧ m1.IsValidSimilarity) ∧
    (∀ β : ℝ, 0 ≤ β → β < 64 / 61 →
      let m := { sio2Table1 with beta := β }
      m.IsPhysical ∧ m.beta < m.betaC ∧ m.omega < 1 ∧ m.IsValidSimilarity) := by
  have hgen : ∀ β : ℝ, 0 ≤ β → β < 64 / 61 →
      let m := { sio2Table1 with beta := β }
      m.IsPhysical ∧ m.beta < m.betaC ∧ m.omega < 1 ∧ m.IsValidSimilarity := fun β h0 htop ↦
    equal_opacities_withBeta_valid table1_models_invalid.2.2.1.1 (by rw [sio2Table1_def])
      (by rw [sio2Table1_def]) (by rw [sio2Table1_def]; norm_num)
      (by rw [sio2Table1_def]; norm_num) h0
      (by rw [MaterialModel.betaC_def, sio2Table1_def]; linarith)
      (by rw [sio2Table1_def]; dsimp; linarith)
  obtain ⟨hm1, hbc1, hω1, hval1⟩ := hgen 1 zero_le_one (by norm_num)
  refine ⟨⟨hm1, by rw [sio2Table1_def], by rw [sio2Table1_def],
    by rw [sio2Table1_def]; norm_num, hbc1,
    by rw [MaterialModel.omega_def, MaterialModel.omegaDenom_def, sio2Table1_def]; norm_num,
    hω1, hval1⟩, hgen⟩

/-- Explicit refutation of the universal claim (`manuscript.tex:587-589, 671-673`) that equal
opacities force `1 < \omega` and invalidity whenever `\beta < \beta_c`. -/
theorem erratum4_not_forall_omega_gt_one :
    ¬ ∀ m : MaterialModel, m.IsPhysical → m.alpha = m.alpha' → m.lam = m.lam' →
        m.mu < 1 → m.beta < m.betaC → 1 < m.omega ∧ ¬ m.IsValidSimilarity := by
  intro h
  obtain ⟨⟨hm, hα, hlam, hmu, hbc, _, _, _⟩, _⟩ := erratum4_omega_lt_one_idealGas
  linarith [(h { idealGasTable1 with beta := 0 } hm hα hlam hmu hbc).1]

end

end Papers.arxiv_2411_14891
