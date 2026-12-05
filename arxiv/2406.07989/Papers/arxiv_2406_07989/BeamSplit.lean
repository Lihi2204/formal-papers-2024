module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07989.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity

/-!
# Distance-Dependent Beam Split and Multi-Pilot Wideband Beam Training

This module formalizes Section III-A (linearization and monotonicity), Section III-B, Appendices A
and B, and Algorithm 1 of `rainbow.tex` (`arXiv:2406.07989v1`),
proving angular and distance-ring 3 dB beamwidth coverage guarantees under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07989.tdpsFocusAngle_linear_err`,
  `Papers.arxiv_2406_07989.tdpsFocusRing_linear_err`,
  `Papers.arxiv_2406_07989.tdpsFocusAngle_strictAntiOn_of_pos`,
  `Papers.arxiv_2406_07989.tdpsFocusRing_strictAntiOn_of_pos`:
  exact first-order Taylor remainders (`\eqref{eq_appro}`, `\eqref{eq_alpha_appro}`) and
  strict monotonicity of the angle and distance-ring focusing trajectories.
* `Papers.arxiv_2406_07989.alphaDesignMin`, `Papers.arxiv_2406_07989.alphaDesignMax`,
  `Papers.arxiv_2406_07989.alphaDesignInterval_nonempty_iff`,
  `Papers.arxiv_2406_07989.tdpsFocusRing_covers_of_mem_Icc`,
  `Papers.arxiv_2406_07989.designAlphaInt`, `Papers.arxiv_2406_07989.designAlphaPS`:
  distance-domain parameter design and ring coverage (`\eqref{eq_alphaL}`, `\eqref{eq_alphaH}`,
  `\eqref{eq_alpha2}`–`\eqref{eq_alpha4}`).
* `Papers.arxiv_2406_07989.sin_ge_poly7`,
  `Papers.arxiv_2406_07989.sinc_antitoneOn_Icc_zero_pi_div_two`,
  `Papers.arxiv_2406_07989.inv_sqrt_two_lt_sinc_044_pi`,
  `Papers.arxiv_2406_07989.angleThreeDBWidth`,
  `Papers.arxiv_2406_07989.arrayGain_farField_threeDB_of_abs_le`:
  exact 3 dB Dirichlet angular beamwidth bound (`rainbow.tex:1068–1074`) holding unconditionally
  for all `N` via `|\sin x| ≤ |x|`.
* `Papers.arxiv_2406_07989.lemma1_adjacent_spacing_iff`,
  `Papers.arxiv_2406_07989.lemma1_uniform_bound`,
  `Papers.arxiv_2406_07989.designAngleInt`, `Papers.arxiv_2406_07989.designAnglePS`,
  `Papers.arxiv_2406_07989.designAngleTD`, `Papers.arxiv_2406_07989.designStartInt`,
  `Papers.arxiv_2406_07989.abs_tdpsFocusAngle_designStartInt_le`,
  `Papers.arxiv_2406_07989.tdpsFocusAngle_designStartInt_mem_Icc_of_le`,
  `Papers.arxiv_2406_07989.strip_threeDB_coverage`:
  angular strip spacing characterization (`\label{lem1_angle}`, `\eqref{eq_t2}`–`\eqref{eq:p1}`),
  rounded starting-angle bounds, and complete 3 dB angular coverage within every strip.
* `Papers.arxiv_2406_07989.stripDistanceGap`,
  `Papers.arxiv_2406_07989.distanceThreeDBWidth`,
  `Papers.arxiv_2406_07989.minPilotBound`,
  `Papers.arxiv_2406_07989.pilotEndingAngle`, `Papers.arxiv_2406_07989.pilotAngleTD`,
  `Papers.arxiv_2406_07989.algPilotCount`, `Papers.arxiv_2406_07989.algDesign`,
  `Papers.arxiv_2406_07989.algDesign_sound`:
  interleaved strip distance-gap reduction, minimum pilot count (`\eqref{eq_num}`,
  `\eqref{eq_theta10}`), and soundness of Algorithm 1.

## Source correspondence

* `rainbow.tex` (`arXiv:2406.07989v1`):
  - Section III-A (`rainbow.tex:415–436`): `\eqref{eq_appro}`, `\eqref{eq_alpha_appro}`,
    monotonicity of `\eqref{eq_change}` and `\eqref{eq_alpha}`, and `\eqref{eq_alphaL}`–
    `\eqref{eq_alphaH}`.
  - Section III-B (`rainbow.tex:460–596`):
    `\eqref{eq_t2}`–`\eqref{eq:p1}`, `\eqref{eq_alpha2}`–`\eqref{eq_alpha4}`, `\eqref{eq_num}`,
    `\eqref{eq_theta10}`, and Algorithm 1.
  - Appendices A and B (`rainbow.tex:1059–1118`): `\eqref{gain_theta}` (where `|\sin x| ≤ |x|`
    makes the `|\mathrm{sinc}(N_t \pi u / 2)|` expression in `rainbow.tex:1068` an exact lower
    bound for all `N_t = 2 N + 1`, so `arrayGain_farField_threeDB_of_abs_le` holds for every `N`),
    `\eqref{eq_sumreq}`, and distance-domain 3 dB beamwidth `\eta_\alpha^f`.

## Formalization Notes

* In `\eqref{eq_t2}` (`rainbow.tex:545`), `\eqref{eq_t3}` (`rainbow.tex:560`), and
  `\eqref{eq_alpha2}` (`rainbow.tex:593`), the set comprehensions include universal quantifiers
  `\forall p_m \in \mathbb{Z}`, `\forall p_M \in \mathbb{Z}`, and `\forall q \in \mathbb{Z}`,
  which would make those sets empty; as used in `\eqref{eq_t4}` and `\eqref{eq_alpha3}`, `p_m`,
  `p_M`, and `q` are the fixed active wrap integers for the strip/band.
* In `rainbow.tex:366–367` and `\eqref{eq:p1}` (`rainbow.tex:583–586`), `designStartInt`
  guarantees `|θ_1| ≤ f_c / f_L` (so `θ_1 ∈ [-1, 1]` automatically when `f ≥ f_c`, while for
  `f_L < f_c` the step `2 f_c / f_L > 2` exceeds the width of `[-1, 1]`).
* In Appendix B (`rainbow.tex:1111`), `\beta` is written with an extra `/ 2` inside the square
  root compared to `rainbow.tex:1117` (`|\alpha - \bar{\alpha}| = \beta^2 \lambda / (N_t^2 d^2) =
  4 \beta^2 f_c^2 / (N_t^2 c f)`).
-/

public section

noncomputable section

open Complex Real Finset

namespace Papers.arxiv_2406_07989

/-! ### Linearized Frequency Taylor Identities and Monotonicity -/

/-- Exact remainder between the TD-PS focused angle and its first-order Taylor linearization
around the center frequency `f_c`. -/
theorem tdpsFocusAngle_linear_err {fc f θt θp : ℝ} (p : ℤ) (hfc : fc ≠ 0) (hf : f ≠ 0) :
    tdpsFocusAngle fc f θt θp p -
      (θt + 2 * (θp + 2 * (p : ℝ)) - (θp + 2 * (p : ℝ)) / fc * f) =
      (θp + 2 * (p : ℝ)) * (f - fc) ^ 2 / (f * fc) := by
  rw [tdpsFocusAngle_def]
  field_simp [hfc, hf]
  ring

/-- Exact remainder between the TD-PS focused distance-ring parameter and its first-order
Taylor linearization around the center frequency `f_c`. -/
theorem tdpsFocusRing_linear_err {fc f d αt αp : ℝ} (q : ℤ) (hfc : fc ≠ 0) (hf : f ≠ 0) :
    tdpsFocusRing fc f d αt αp q -
      (αt + 2 * (αp + 2 * (q : ℝ) / d) - (αp + 2 * (q : ℝ) / d) / fc * f) =
      (αp + 2 * (q : ℝ) / d) * (f - fc) ^ 2 / (f * fc) := by
  rw [tdpsFocusRing_def]
  field_simp [hfc, hf]
  ring

/-- The focused angle `tdpsFocusAngle fc · θt θp p` is strictly decreasing on `(0, ∞)` when
`0 < fc` and `0 < θp + 2 * p`. -/
theorem tdpsFocusAngle_strictAntiOn_of_pos {fc θt θp : ℝ} {p : ℤ}
    (hfc : 0 < fc) (hp : 0 < θp + 2 * (p : ℝ)) :
    StrictAntiOn (fun f ↦ tdpsFocusAngle fc f θt θp p) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rw [tdpsFocusAngle_def, tdpsFocusAngle_def]
  have hdiv : fc / f₂ < fc / f₁ := div_lt_div_of_pos_left hfc hf₁ hlt
  linarith [mul_lt_mul_of_pos_right hdiv hp]

/-- The focused angle `tdpsFocusAngle fc · θt θp p` is strictly increasing on `(0, ∞)` when
`0 < fc` and `θp + 2 * p < 0`. -/
theorem tdpsFocusAngle_strictMonoOn_of_neg {fc θt θp : ℝ} {p : ℤ}
    (hfc : 0 < fc) (hp : θp + 2 * (p : ℝ) < 0) :
    StrictMonoOn (fun f ↦ tdpsFocusAngle fc f θt θp p) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rw [tdpsFocusAngle_def, tdpsFocusAngle_def]
  have hdiv : fc / f₂ < fc / f₁ := div_lt_div_of_pos_left hfc hf₁ hlt
  have hneg : 0 < -(θp + 2 * (p : ℝ)) := neg_pos.mpr hp
  linarith [mul_lt_mul_of_pos_right hdiv hneg]

/-- The focused distance-ring parameter `tdpsFocusRing fc · d αt αp q` is strictly decreasing
on `(0, ∞)` when `0 < fc` and `0 < αp + 2 * q / d`. -/
theorem tdpsFocusRing_strictAntiOn_of_pos {fc d αt αp : ℝ} {q : ℤ}
    (hfc : 0 < fc) (hq : 0 < αp + 2 * (q : ℝ) / d) :
    StrictAntiOn (fun f ↦ tdpsFocusRing fc f d αt αp q) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rw [tdpsFocusRing_def, tdpsFocusRing_def]
  have hdiv : fc / f₂ < fc / f₁ := div_lt_div_of_pos_left hfc hf₁ hlt
  linarith [mul_lt_mul_of_pos_right hdiv hq]

/-- The focused distance-ring parameter `tdpsFocusRing fc · d αt αp q` is strictly increasing
on `(0, ∞)` when `0 < fc` and `αp + 2 * q / d < 0`. -/
theorem tdpsFocusRing_strictMonoOn_of_neg {fc d αt αp : ℝ} {q : ℤ}
    (hfc : 0 < fc) (hq : αp + 2 * (q : ℝ) / d < 0) :
    StrictMonoOn (fun f ↦ tdpsFocusRing fc f d αt αp q) (Set.Ioi 0) := by
  intro f₁ hf₁ f₂ hf₂ hlt
  dsimp only
  rw [tdpsFocusRing_def, tdpsFocusRing_def]
  have hdiv : fc / f₂ < fc / f₁ := div_lt_div_of_pos_left hfc hf₁ hlt
  have hneg : 0 < -(αp + 2 * (q : ℝ) / d) := neg_pos.mpr hq
  linarith [mul_lt_mul_of_pos_right hdiv hneg]

/-! ### Distance-Domain Coverage Design -/

/-- Lower endpoint of the feasible time-delay distance parameter interval for `[αmin, αmax]`. -/
def alphaDesignMin (fc fL αmax αp d : ℝ) (q : ℤ) : ℝ :=
  αmax - (fc / fL) * (αp + 2 * (q : ℝ) / d)

/-- Definitional equality for `alphaDesignMin`. -/
theorem alphaDesignMin_def (fc fL αmax αp d : ℝ) (q : ℤ) :
    alphaDesignMin fc fL αmax αp d q = αmax - (fc / fL) * (αp + 2 * (q : ℝ) / d) := by rfl

/-- Upper endpoint of the feasible time-delay distance parameter interval for `[αmin, αmax]`. -/
def alphaDesignMax (fc fH αmin αp d : ℝ) (q : ℤ) : ℝ :=
  αmin - (fc / fH) * (αp + 2 * (q : ℝ) / d)

/-- Definitional equality for `alphaDesignMax`. -/
theorem alphaDesignMax_def (fc fH αmin αp d : ℝ) (q : ℤ) :
    alphaDesignMax fc fH αmin αp d q = αmin - (fc / fH) * (αp + 2 * (q : ℝ) / d) := by rfl

/-- The feasible TD distance-parameter interval `[alphaDesignMin, alphaDesignMax]` is nonempty
if and only if `αp + 2 * q / d` satisfies the band-span lower bound. -/
theorem alphaDesignInterval_nonempty_iff {fc fL fH αmin αmax αp d : ℝ} {q : ℤ}
    (hfc : 0 < fc) (hfL : 0 < fL) (hfH : fL < fH) :
    alphaDesignMin fc fL αmax αp d q ≤ alphaDesignMax fc fH αmin αp d q ↔
      (αmax - αmin) / (fc / fL - fc / fH) ≤ αp + 2 * (q : ℝ) / d := by
  rw [alphaDesignMin_def, alphaDesignMax_def]
  have hspan : 0 < fc / fL - fc / fH := sub_pos.mpr (div_lt_div_of_pos_left hfc hfL hfH)
  rw [div_le_iff₀ hspan]
  constructor <;> intro h <;> linarith

/-- Any `αt` in `[alphaDesignMin, alphaDesignMax]` spans `[αmin, αmax]` across `[fL, fH]`, and
every `α ∈ [αmin, αmax]` is realized by `tdpsFocusRing` at an explicit frequency in `[fL, fH]`. -/
theorem tdpsFocusRing_covers_of_mem_Icc {fc fL fH d αmin αmax αt αp : ℝ} {q : ℤ}
    (hαt : αt ∈ Set.Icc (alphaDesignMin fc fL αmax αp d q) (alphaDesignMax fc fH αmin αp d q))
    (hfc : 0 < fc) (hfL : 0 < fL) (hfH : fL ≤ fH) (hq : 0 ≤ αp + 2 * (q : ℝ) / d) :
    tdpsFocusRing fc fH d αt αp q ≤ αmin ∧
      αmax ≤ tdpsFocusRing fc fL d αt αp q ∧
      (∀ f ∈ Set.Icc fL fH,
        tdpsFocusRing fc f d αt αp q ∈
          Set.Icc (tdpsFocusRing fc fH d αt αp q) (tdpsFocusRing fc fL d αt αp q)) ∧
      (∀ α ∈ Set.Icc αmin αmax,
        α ∈ Set.Icc (tdpsFocusRing fc fH d αt αp q) (tdpsFocusRing fc fL d αt αp q) ∧
          ∃ f ∈ Set.Icc fL fH, tdpsFocusRing fc f d αt αp q = α) := by
  rw [Set.mem_Icc, alphaDesignMin_def, alphaDesignMax_def] at hαt
  have hH_le : tdpsFocusRing fc fH d αt αp q ≤ αmin := by
    rw [tdpsFocusRing_def]; linarith [hαt.2]
  have hL_ge : αmax ≤ tdpsFocusRing fc fL d αt αp q := by
    rw [tdpsFocusRing_def]; linarith [hαt.1]
  have hfreq : ∀ f ∈ Set.Icc fL fH,
      tdpsFocusRing fc f d αt αp q ∈
        Set.Icc (tdpsFocusRing fc fH d αt αp q) (tdpsFocusRing fc fL d αt αp q) := by
    intro f hf
    have hf_pos : 0 < f := lt_of_lt_of_le hfL hf.1
    rw [Set.mem_Icc, tdpsFocusRing_def, tdpsFocusRing_def, tdpsFocusRing_def]
    have h1 : fc / fH ≤ fc / f := div_le_div_of_nonneg_left hfc.le hf_pos hf.2
    have h2 : fc / f ≤ fc / fL := div_le_div_of_nonneg_left hfc.le hfL hf.1
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h1 hq],
      by linarith [mul_le_mul_of_nonneg_right h2 hq]⟩
  refine ⟨hH_le, hL_ge, hfreq, fun α hα ↦ ⟨⟨hH_le.trans hα.1, hα.2.trans hL_ge⟩, ?_⟩⟩
  set c : ℝ := αp + 2 * (q : ℝ) / d
  rcases eq_or_lt_of_le hq with hc0 | hc_pos
  · refine ⟨fL, ⟨le_rfl, hfH⟩, ?_⟩
    rw [tdpsFocusRing_def, show αp + 2 * (q : ℝ) / d = 0 from hc0.symm, mul_zero, add_zero]
    have hαt' : αmax ≤ αt ∧ αt ≤ αmin := by simpa [c, ← hc0] using hαt
    linarith [hα.1, hα.2, hαt'.1, hαt'.2]
  · have hα_lo : αt + (fc / fH) * c ≤ α :=
      (by rw [← tdpsFocusRing_def]; exact hH_le.trans hα.1)
    have hα_hi : α ≤ αt + (fc / fL) * c :=
      (by rw [← tdpsFocusRing_def]; exact hα.2.trans hL_ge)
    have hfH_pos : 0 < fH := lt_of_lt_of_le hfL hfH
    have hdiff_pos : 0 < α - αt := by
      have : 0 < (fc / fH) * c := mul_pos (div_pos hfc hfH_pos) hc_pos
      linarith
    refine ⟨fc * c / (α - αt), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hdiff_pos]
      calc fL * (α - αt) ≤ fL * (fc / fL * c) :=
            mul_le_mul_of_nonneg_left (by linarith) hfL.le
        _ = fc * c := by field_simp [hfL.ne']
    · rw [div_le_iff₀ hdiff_pos]
      calc fc * c = fH * (fc / fH * c) := by field_simp [hfH_pos.ne']
        _ ≤ fH * (α - αt) := mul_le_mul_of_nonneg_left (by linarith) hfH_pos.le
    · rw [tdpsFocusRing_def]
      change αt + fc / (fc * c / (α - αt)) * c = α
      field_simp [hfc.ne', hc_pos.ne', hdiff_pos.ne']
      ring

/-- Integer distance-wrap index `q = ⌊((αmax - αmin) / (f_c / f_L - f_c / f_H)) * (d / 2)⌋`. -/
def designAlphaInt (fc fL fH αmin αmax d : ℝ) : ℤ :=
  ⌊((αmax - αmin) / (fc / fL - fc / fH)) * (d / 2)⌋

/-- Definitional equality for `designAlphaInt`. -/
theorem designAlphaInt_def (fc fL fH αmin αmax d : ℝ) :
    designAlphaInt fc fL fH αmin αmax d =
      ⌊((αmax - αmin) / (fc / fL - fc / fH)) * (d / 2)⌋ := by rfl

/-- Phase-shifter distance parameter `αp' = (αmax - αmin) / (f_c / f_L - f_c / f_H) - 2 q / d`.
-/
def designAlphaPS (fc fL fH αmin αmax d : ℝ) : ℝ :=
  (αmax - αmin) / (fc / fL - fc / fH) - 2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d

/-- Definitional equality for `designAlphaPS`. -/
theorem designAlphaPS_def (fc fL fH αmin αmax d : ℝ) :
    designAlphaPS fc fL fH αmin αmax d =
      (αmax - αmin) / (fc / fL - fc / fH) -
        2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d := by rfl

/-- For `0 < d`, `designAlphaPS` lies in `[0, 2 / d)`. -/
theorem designAlphaPS_mem_Ico (fc fL fH αmin αmax : ℝ) {d : ℝ} (hd : 0 < d) :
    designAlphaPS fc fL fH αmin αmax d ∈ Set.Ico 0 (2 / d) := by
  rw [Set.mem_Ico, designAlphaPS_def]
  set x : ℝ := (αmax - αmin) / (fc / fL - fc / fH)
  have hlo : (designAlphaInt fc fL fH αmin αmax d : ℝ) ≤ x * (d / 2) := Int.floor_le _
  have hhi : x * (d / 2) < (designAlphaInt fc fL fH αmin αmax d : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hd2 : 0 < 2 / d := div_pos two_pos hd
  have h1 : 2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d ≤ x := by
    calc 2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d
        = (2 / d) * (designAlphaInt fc fL fH αmin αmax d : ℝ) := by ring
      _ ≤ (2 / d) * (x * (d / 2)) := mul_le_mul_of_nonneg_left hlo hd2.le
      _ = x := by field_simp [hd.ne']
  have h2 : x < 2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d + 2 / d := by
    calc x = (2 / d) * (x * (d / 2)) := by field_simp [hd.ne']
      _ < (2 / d) * ((designAlphaInt fc fL fH αmin αmax d : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hhi hd2
      _ = 2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d + 2 / d := by ring
  exact ⟨sub_nonneg.mpr h1, sub_lt_iff_lt_add'.mpr h2⟩

/-- Exact sum identity `designAlphaPS + 2 q / d = (αmax - αmin) / (f_c / f_L - f_c / f_H)`. -/
theorem designAlphaPS_add_eq (fc fL fH αmin αmax d : ℝ) :
    designAlphaPS fc fL fH αmin αmax d +
      2 * (designAlphaInt fc fL fH αmin αmax d : ℝ) / d =
      (αmax - αmin) / (fc / fL - fc / fH) := by
  rw [designAlphaPS_def]
  ring

/-! ### Exact 3 dB Dirichlet Angular Beamwidth -/

private lemma nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hdiff : Differentiable ℝ f := fun t ↦ (hderiv t).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    exact hf' t ht.le
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [hf0] at h0x

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (by norm_num)
    (fun t ↦ ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube ht)) hx
  linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num)
    (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_poly4 ht)) hx
  linarith

private lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_poly5 ht)) hx
  linarith

/-- Seventh-order Taylor lower bound `x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x`
for all `0 ≤ x`. -/
theorem sin_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg_on_Ici
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num)
    (fun t ↦ ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_ge_poly6 ht)) hx
  linarith

/-- `Real.sinc` is antitone on `[0, π / 2]`. -/
theorem sinc_antitoneOn_Icc_zero_pi_div_two :
    AntitoneOn Real.sinc (Set.Icc 0 (Real.pi / 2)) := by
  have hderiv : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt Real.sinc ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
        ((Real.cos x * x - Real.sin x) / x ^ 2) x :=
      ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx_ne).congr_deriv
        (by dsimp only [id_eq]; ring)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with y hy
    exact Real.sinc_of_ne_zero hy
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
    Real.continuous_sinc.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hderiv x hx).deriv]
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have htan : x < Real.tan x := Real.lt_tan hx.1 hx.2
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

/-- Quantitative lower bound `1 / √2 < Real.sinc (0.44 * π)`. -/
theorem inv_sqrt_two_lt_sinc_044_pi : 1 / Real.sqrt 2 < Real.sinc (0.44 * Real.pi) := by
  have hpi_hi : 0.44 * Real.pi ≤ 1.382304 := by linarith [Real.pi_lt_d4]
  have hpi_lo : (1.382304 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hsinc_le : Real.sinc 1.382304 ≤ Real.sinc (0.44 * Real.pi) :=
    sinc_antitoneOn_Icc_zero_pi_div_two
      ⟨by positivity, hpi_hi.trans hpi_lo⟩ ⟨by norm_num, hpi_lo⟩ hpi_hi
  have hsin := sin_ge_poly7 (x := (1.382304 : ℝ)) (by norm_num)
  have hsinc_eq : Real.sinc 1.382304 = Real.sin 1.382304 / 1.382304 :=
    Real.sinc_of_ne_zero (by norm_num)
  set p : ℝ :=
    (1.382304 - 1.382304 ^ 3 / 6 + 1.382304 ^ 5 / 120 - 1.382304 ^ 7 / 5040) / 1.382304
  have hp_le : p ≤ Real.sinc 1.382304 := by
    rw [hsinc_eq]
    exact div_le_div_of_nonneg_right hsin (by norm_num)
  have hp_pos : 0 < p := by dsimp [p]; norm_num
  have hp_sq : (1 / 2 : ℝ) < p ^ 2 := by dsimp [p]; norm_num
  have hsqrt : 1 / Real.sqrt 2 < p := by
    rw [one_div, ← Real.sqrt_inv, Real.sqrt_lt' hp_pos]
    linarith
  exact lt_of_lt_of_le (lt_of_lt_of_le hsqrt hp_le) hsinc_le

/-- Angle-domain 3 dB beamwidth `η_θ^f = 0.88 * f_c / (N_t * f)`. -/
def angleThreeDBWidth (N : ℕ) (fc f : ℝ) : ℝ :=
  0.88 * fc / ((antennaCount N : ℝ) * f)

/-- Definitional equality for `angleThreeDBWidth`. -/
theorem angleThreeDBWidth_def (N : ℕ) (fc f : ℝ) :
    angleThreeDBWidth N fc f = 0.88 * fc / ((antennaCount N : ℝ) * f) := by rfl

/-- Exact far-field 3 dB beamwidth guarantee: for ANY `N : ℕ`, if `|θ - θbar| ≤ η_θ^f`, then
the far-field array gain is at least `1 / √2`. -/
theorem arrayGain_farField_threeDB_of_abs_le (N : ℕ) {c fc f θ θbar : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hf : 0 < f) (hθ : |θ - θbar| ≤ angleThreeDBWidth N fc f) :
    1 / Real.sqrt 2 ≤
      arrayGain N (antennaSpacing c fc) (wavenumber c f * (θ - θbar)) 0 := by
  rw [arrayGain_zero_right_eq_abs_dirichletKernelSinc, ← mul_assoc,
    antennaSpacing_mul_wavenumber hc.ne' hfc.ne']
  set u : ℝ := (f / fc) * (θ - θbar)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu_eq : Real.pi * (f / fc) * (θ - θbar) / Real.pi = u := by
    dsimp [u]; field_simp [hpi]
  rw [hu_eq]
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have h1_le_sqrt2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr two_pos)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  by_cases hu0 : u = 0
  · rw [hu0, dirichletKernelSinc_zero, abs_one]
    exact h1_le_sqrt2
  · have hu_bd : |u| ≤ 0.88 / (antennaCount N : ℝ) := by
      dsimp [u]
      rw [abs_mul, abs_of_pos (div_pos hf hfc)]
      rw [angleThreeDBWidth_def] at hθ
      calc (f / fc) * |θ - θbar|
          ≤ (f / fc) * (0.88 * fc / ((antennaCount N : ℝ) * f)) :=
            mul_le_mul_of_nonneg_left hθ (div_pos hf hfc).le
        _ = 0.88 / (antennaCount N : ℝ) := by field_simp [hfc.ne', hf.ne']
    have hNt_ge1 : (1 : ℝ) ≤ (antennaCount N : ℝ) := by
      rw [antennaCount_def]
      norm_cast
      omega
    set x : ℝ := Real.pi * u / 2
    have hx_ne : x ≠ 0 := by
      dsimp [x]
      exact div_ne_zero (mul_ne_zero hpi hu0) two_ne_zero
    have hx_abs_bd : |x| ≤ 0.44 * Real.pi := by
      dsimp [x]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hu_le : |u| ≤ 0.88 := le_trans hu_bd (div_le_self (by norm_num) hNt_ge1)
      nlinarith [Real.pi_pos]
    have hx_lt_pi : |x| < Real.pi := lt_of_le_of_lt hx_abs_bd (by linarith [Real.pi_pos])
    have hsin_abs_pos : 0 < |Real.sin x| := by
      have hpos : 0 < Real.sin |x| := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr hx_ne) hx_lt_pi
      rcases le_or_gt 0 x with hx_nn | hx_neg
      · rw [abs_of_nonneg hx_nn] at hpos
        rw [abs_of_nonneg hpos.le]
        exact hpos
      · rw [abs_of_neg hx_neg, Real.sin_neg] at hpos
        rw [abs_of_neg (by linarith)]
        linarith
    have hsin_ne : Real.sin x ≠ 0 := abs_pos.mp hsin_abs_pos
    have hdir := dirichletKernelSinc_eq_sin_div N (u := u) (by simpa [x] using hsin_ne)
    have hdir_eq : dirichletKernelSinc N u =
        Real.sinc ((antennaCount N : ℝ) * x) * (x / Real.sin x) := by
      rw [hdir]
      have hNtx_ne : (antennaCount N : ℝ) * x ≠ 0 := mul_ne_zero hNt.ne' hx_ne
      rw [Real.sinc_of_ne_zero hNtx_ne]
      dsimp [x]
      field_simp [hNt.ne', hx_ne, hsin_ne]
    rw [hdir_eq, abs_mul, abs_div]
    have hNtx_abs : |(antennaCount N : ℝ) * x| ≤ 0.44 * Real.pi := by
      rw [abs_mul, abs_of_pos hNt]
      dsimp [x]
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (antennaCount N : ℝ) * (Real.pi * |u| / 2)
          ≤ (antennaCount N : ℝ) * (Real.pi * (0.88 / (antennaCount N : ℝ)) / 2) := by
            gcongr
        _ = 0.44 * Real.pi := by field_simp [hNt.ne']; ring
    have hsinc_eq_abs : Real.sinc ((antennaCount N : ℝ) * x) =
        Real.sinc |(antennaCount N : ℝ) * x| := by
      rcases le_or_gt 0 ((antennaCount N : ℝ) * x) with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg, Real.sinc_neg]
    have h044_le : Real.sinc (0.44 * Real.pi) ≤ Real.sinc ((antennaCount N : ℝ) * x) := by
      rw [hsinc_eq_abs]
      exact sinc_antitoneOn_Icc_zero_pi_div_two
        ⟨abs_nonneg _, hNtx_abs.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hNtx_abs
    have hsinc_gt : 1 / Real.sqrt 2 < Real.sinc ((antennaCount N : ℝ) * x) :=
      lt_of_lt_of_le inv_sqrt_two_lt_sinc_044_pi h044_le
    have hsinc_pos : 0 < Real.sinc ((antennaCount N : ℝ) * x) :=
      lt_trans (by positivity) hsinc_gt
    rw [abs_of_pos hsinc_pos]
    have hratio : 1 ≤ |x| / |Real.sin x| :=
      (one_le_div hsin_abs_pos).mpr Real.abs_sin_le_abs
    calc 1 / Real.sqrt 2
        = (1 / Real.sqrt 2) * 1 := (mul_one _).symm
      _ ≤ Real.sinc ((antennaCount N : ℝ) * x) * (|x| / |Real.sin x|) :=
          mul_le_mul hsinc_gt.le hratio zero_le_one hsinc_pos.le

/-! ### Strip Angular Spacing and 3 dB Coverage -/

/-- Exact equivalence for the adjacent-subcarrier angular spacing condition. -/
theorem lemma1_adjacent_spacing_iff {N M m : ℕ} {fc B θt θp : ℝ} {p : ℤ}
    (hfc : 0 < fc) (hB : 0 < B) (hM : 0 < M) (hfm : 0 < subcarrierFreq fc B M m)
    (hθ : 0 < θp + 2 * (p : ℝ)) :
    |tdpsFocusAngle fc (subcarrierFreq fc B M (m + 1)) θt θp p -
        tdpsFocusAngle fc (subcarrierFreq fc B M m) θt θp p| ≤
      angleThreeDBWidth N fc (subcarrierFreq fc B M m) +
        angleThreeDBWidth N fc (subcarrierFreq fc B M (m + 1)) ↔
      θp + 2 * (p : ℝ) ≤
        (0.88 / (antennaCount N : ℝ)) *
          (subcarrierFreq fc B M m + subcarrierFreq fc B M (m + 1)) * ((M : ℝ) / B) := by
  set f0 : ℝ := subcarrierFreq fc B M m
  set f1 : ℝ := subcarrierFreq fc B M (m + 1)
  have hf1 : 0 < f1 := lt_trans hfm (subcarrierFreq_strictMono hB hM (Nat.lt_succ_self m))
  have hsub : f1 - f0 = B / (M : ℝ) := subcarrierFreq_succ_sub fc B M m
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hdiff : tdpsFocusAngle fc f1 θt θp p - tdpsFocusAngle fc f0 θt θp p =
      -(fc * (θp + 2 * (p : ℝ)) * (B / (M : ℝ)) / (f0 * f1)) := by
    rw [tdpsFocusAngle_def, tdpsFocusAngle_def]
    have hsub' : f0 - f1 = -(B / (M : ℝ)) := by linarith
    calc θt + fc / f1 * (θp + 2 * (p : ℝ)) - (θt + fc / f0 * (θp + 2 * (p : ℝ)))
        = fc * (θp + 2 * (p : ℝ)) * ((f0 - f1) / (f0 * f1)) := by
          field_simp [hfm.ne', hf1.ne']; ring
      _ = -(fc * (θp + 2 * (p : ℝ)) * (B / (M : ℝ)) / (f0 * f1)) := by
          rw [hsub']; ring
  have hpos_num : 0 < fc * (θp + 2 * (p : ℝ)) * (B / (M : ℝ)) / (f0 * f1) := by positivity
  rw [hdiff, abs_neg, abs_of_pos hpos_num, angleThreeDBWidth_def, angleThreeDBWidth_def]
  have hrhs : 0.88 * fc / ((antennaCount N : ℝ) * f0) +
      0.88 * fc / ((antennaCount N : ℝ) * f1) =
      (0.88 * fc / (antennaCount N : ℝ)) * (f0 + f1) / (f0 * f1) := by
    field_simp [hNt.ne', hfm.ne', hf1.ne']
    ring
  rw [hrhs]
  have hfac : 0 < fc * (B / (M : ℝ)) / (f0 * f1) := by positivity
  constructor <;> intro h
  · have hmul : (θp + 2 * (p : ℝ)) * (fc * (B / (M : ℝ)) / (f0 * f1)) ≤
        ((0.88 / (antennaCount N : ℝ)) * (f0 + f1) * ((M : ℝ) / B)) *
          (fc * (B / (M : ℝ)) / (f0 * f1)) := by
      calc (θp + 2 * (p : ℝ)) * (fc * (B / (M : ℝ)) / (f0 * f1))
          = fc * (θp + 2 * (p : ℝ)) * (B / (M : ℝ)) / (f0 * f1) := by ring
        _ ≤ (0.88 * fc / (antennaCount N : ℝ)) * (f0 + f1) / (f0 * f1) := h
        _ = ((0.88 / (antennaCount N : ℝ)) * (f0 + f1) * ((M : ℝ) / B)) *
              (fc * (B / (M : ℝ)) / (f0 * f1)) := by
            field_simp [hNt.ne', hfm.ne', hf1.ne', hB.ne', hMr.ne']
    exact le_of_mul_le_mul_right hmul hfac
  · have hmul := mul_le_mul_of_nonneg_right h hfac.le
    calc fc * (θp + 2 * (p : ℝ)) * (B / (M : ℝ)) / (f0 * f1)
        = (θp + 2 * (p : ℝ)) * (fc * (B / (M : ℝ)) / (f0 * f1)) := by ring
      _ ≤ ((0.88 / (antennaCount N : ℝ)) * (f0 + f1) * ((M : ℝ) / B)) *
            (fc * (B / (M : ℝ)) / (f0 * f1)) := hmul
      _ = (0.88 * fc / (antennaCount N : ℝ)) * (f0 + f1) / (f0 * f1) := by
          field_simp [hNt.ne', hfm.ne', hf1.ne', hB.ne', hMr.ne']

/-- Uniform angular spacing bound: if `θp + 2 * pM ≤ 1.76 * f_L * M / (N_t * B)` and `p ≤ pM`,
then every adjacent pair `(m, m + 1)` with `m + 1 < M` satisfies both the spacing inequality and
the 3 dB beamwidth sum bound. -/
theorem lemma1_uniform_bound {N M m : ℕ} {fc B θt θp : ℝ} {p pM : ℤ}
    (hfL : 0 < lowerFreq fc B) (hB : 0 < B) (hm : m + 1 < M)
    (hpM : p ≤ pM) (hθ : 0 < θp + 2 * (p : ℝ))
    (hunif : θp + 2 * (pM : ℝ) ≤ 1.76 * lowerFreq fc B * (M : ℝ) / ((antennaCount N : ℝ) * B)) :
    θp + 2 * (p : ℝ) ≤
        (0.88 / (antennaCount N : ℝ)) *
          (subcarrierFreq fc B M m + subcarrierFreq fc B M (m + 1)) * ((M : ℝ) / B) ∧
      |tdpsFocusAngle fc (subcarrierFreq fc B M (m + 1)) θt θp p -
          tdpsFocusAngle fc (subcarrierFreq fc B M m) θt θp p| ≤
        angleThreeDBWidth N fc (subcarrierFreq fc B M m) +
          angleThreeDBWidth N fc (subcarrierFreq fc B M (m + 1)) := by
  have hfc : 0 < fc := by rw [lowerFreq_def] at hfL; linarith
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le (m + 1)) hm
  have hfm : 0 < subcarrierFreq fc B M m := subcarrierFreq_pos hfL hB (Nat.lt_of_succ_lt hm)
  have hL0 : lowerFreq fc B < subcarrierFreq fc B M m :=
    (subcarrierFreq_mem_Ioo hB (Nat.lt_of_succ_lt hm)).1
  have hL1 : lowerFreq fc B < subcarrierFreq fc B M (m + 1) :=
    (subcarrierFreq_mem_Ioo hB hm).1
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hcoef : 0 ≤ (0.88 / (antennaCount N : ℝ)) * ((M : ℝ) / B) := by positivity
  have hp_le : θp + 2 * (p : ℝ) ≤ θp + 2 * (pM : ℝ) := by
    have : (p : ℝ) ≤ (pM : ℝ) := Int.cast_le.mpr hpM
    linarith
  have hsum_le : 2 * lowerFreq fc B ≤
      subcarrierFreq fc B M m + subcarrierFreq fc B M (m + 1) := by linarith
  have hbound : θp + 2 * (p : ℝ) ≤
      (0.88 / (antennaCount N : ℝ)) *
        (subcarrierFreq fc B M m + subcarrierFreq fc B M (m + 1)) * ((M : ℝ) / B) := by
    calc θp + 2 * (p : ℝ)
        ≤ θp + 2 * (pM : ℝ) := hp_le
      _ ≤ 1.76 * lowerFreq fc B * (M : ℝ) / ((antennaCount N : ℝ) * B) := hunif
      _ = (0.88 / (antennaCount N : ℝ)) * (2 * lowerFreq fc B) * ((M : ℝ) / B) := by ring
      _ ≤ (0.88 / (antennaCount N : ℝ)) *
            (subcarrierFreq fc B M m + subcarrierFreq fc B M (m + 1)) * ((M : ℝ) / B) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le
            (div_pos (by norm_num : (0 : ℝ) < 0.88) hNt).le
          have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (Nat.cast_nonneg M) hB.le)
          simpa [mul_assoc] using h2
  exact ⟨hbound, (lemma1_adjacent_spacing_iff hfc hB hM hfm hθ).mpr hbound⟩

/-- Integer angular-wrap index `p_M = ⌊0.88 * γ * f_L * M / (N_t * B)⌋` at the last subcarrier.
-/
def designAngleInt (N M : ℕ) (γ fL B : ℝ) : ℤ :=
  ⌊0.88 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)⌋

/-- Definitional equality for `designAngleInt`. -/
theorem designAngleInt_def (N M : ℕ) (γ fL B : ℝ) :
    designAngleInt N M γ fL B =
      ⌊0.88 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)⌋ := by rfl

/-- Phase-shifter angular parameter `θp' = 1.76 * γ * f_L * M / (N_t * B) - 2 * p_M`. -/
def designAnglePS (N M : ℕ) (γ fL B : ℝ) : ℝ :=
  1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) - 2 * (designAngleInt N M γ fL B : ℝ)

/-- Definitional equality for `designAnglePS`. -/
theorem designAnglePS_def (N M : ℕ) (γ fL B : ℝ) :
    designAnglePS N M γ fL B =
      1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) -
        2 * (designAngleInt N M γ fL B : ℝ) := by rfl

/-- Designed time-delay angular parameter `θ_t' = 1 - (f_c / f_M) * (θp' + 2 * p_M)`. -/
def designAngleTD (fc fM θp : ℝ) (pM : ℤ) : ℝ :=
  1 - (fc / fM) * (θp + 2 * (pM : ℝ))

/-- Definitional equality for `designAngleTD`. -/
theorem designAngleTD_def (fc fM θp : ℝ) (pM : ℤ) :
    designAngleTD fc fM θp pM = 1 - (fc / fM) * (θp + 2 * (pM : ℝ)) := by rfl

/-- Starting angular wrap index `p_1 = round ((-θ_t' * (f_L / f_c) - θp') / 2)` for the lowest
subcarrier. -/
def designStartInt (fc fL θt θp : ℝ) : ℤ :=
  round ((-θt * (fL / fc) - θp) / 2)

/-- Definitional equality for `designStartInt`. -/
theorem designStartInt_def (fc fL θt θp : ℝ) :
    designStartInt fc fL θt θp = round ((-θt * (fL / fc) - θp) / 2) := by rfl

/-- The designed phase-shifter angle parameter `designAnglePS` always lies in `[0, 2)`. -/
theorem designAnglePS_mem_Ico (N M : ℕ) (γ fL B : ℝ) :
    designAnglePS N M γ fL B ∈ Set.Ico 0 2 := by
  rw [Set.mem_Ico, designAnglePS_def]
  set x : ℝ := 0.88 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)
  have h2x : 1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) = 2 * x := by
    dsimp [x]; ring
  rw [h2x]
  have hlo : (designAngleInt N M γ fL B : ℝ) ≤ x := Int.floor_le _
  have hhi : x < (designAngleInt N M γ fL B : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨by linarith, by linarith⟩

/-- For `γ ∈ [0, 1]`, `0 ≤ f_L`, and `0 ≤ B`, `designAnglePS + 2 * p_M` lies in
`[0, 1.76 * f_L * M / (N_t * B)]`. -/
theorem designAnglePS_uniform_bound {N M : ℕ} {γ fL B : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hfL : 0 ≤ fL) (hB : 0 ≤ B) :
    0 ≤ designAnglePS N M γ fL B + 2 * (designAngleInt N M γ fL B : ℝ) ∧
      designAnglePS N M γ fL B + 2 * (designAngleInt N M γ fL B : ℝ) ≤
        1.76 * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) := by
  rw [designAnglePS_def]
  have hsum : 1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) -
      2 * (designAngleInt N M γ fL B : ℝ) + 2 * (designAngleInt N M γ fL B : ℝ) =
      1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) := by ring
  rw [hsum]
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hfac : 0 ≤ 1.76 * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) := by positivity
  refine ⟨by positivity, ?_⟩
  calc 1.76 * γ * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)
      = γ * (1.76 * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)) := by ring
    _ ≤ 1 * (1.76 * fL * (M : ℝ) / ((antennaCount N : ℝ) * B)) :=
        mul_le_mul_of_nonneg_right hγ1 hfac
    _ = 1.76 * fL * (M : ℝ) / ((antennaCount N : ℝ) * B) := one_mul _

/-- With `designAngleTD`, the focused angle at frequency `f_M` equals `1`. -/
theorem tdpsFocusAngle_designAngleTD_eq_one (fc fM θp : ℝ) (pM : ℤ) :
    tdpsFocusAngle fc fM (designAngleTD fc fM θp pM) θp pM = 1 := by
  rw [tdpsFocusAngle_def, designAngleTD_def]
  ring

/-- Rounding optimality: `designStartInt` minimizes `|tdpsFocusAngle fc fL θt θp p|` over all
`p : ℤ`. -/
theorem designStartInt_minimizes {fc fL θt θp : ℝ} (hfc : fc ≠ 0) (hfL : fL ≠ 0) (p : ℤ) :
    |tdpsFocusAngle fc fL θt θp (designStartInt fc fL θt θp)| ≤
      |tdpsFocusAngle fc fL θt θp p| := by
  set x : ℝ := (-θt * (fL / fc) - θp) / 2
  have hexpr : ∀ q : ℤ, tdpsFocusAngle fc fL θt θp q = (2 * fc / fL) * ((q : ℝ) - x) := by
    intro q
    rw [tdpsFocusAngle_def]
    dsimp [x]
    field_simp [hfc, hfL]
    ring
  rw [hexpr, hexpr, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [designStartInt_def]
  change |(round x : ℝ) - x| ≤ |(p : ℝ) - x|
  rw [abs_sub_comm (round x : ℝ) x, abs_sub_comm (p : ℝ) x]
  by_contra hlt
  push Not at hlt
  have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |((round x - p : ℤ) : ℝ)| < 1 := by
    have h1 : ((round x - p : ℤ) : ℝ) = (x - (p : ℝ)) - (x - (round x : ℝ)) := by
      push_cast; ring
    rw [h1]
    calc |(x - (p : ℝ)) - (x - (round x : ℝ))|
        ≤ |x - (p : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ < |x - (round x : ℝ)| + |x - (round x : ℝ)| := by linarith
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hhalf hhalf
      _ = 1 := by norm_num
  have hp_eq : p = round x := by
    rw [← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt, abs_lt] at hdiff
    omega
  rw [hp_eq] at hlt
  exact lt_irrefl _ hlt

/-- Bound `|θ_1| ≤ f_c / f_L` on the focused spatial direction at frequency `f_L` under the
rounded starting wrap index `designStartInt`. -/
theorem abs_tdpsFocusAngle_designStartInt_le {fc fL : ℝ} (hfc : 0 < fc) (hfL : 0 < fL)
    (θt θp : ℝ) :
    |tdpsFocusAngle fc fL θt θp (designStartInt fc fL θt θp)| ≤ fc / fL := by
  set x : ℝ := (-θt * (fL / fc) - θp) / 2
  have hexpr : tdpsFocusAngle fc fL θt θp (designStartInt fc fL θt θp) =
      (2 * fc / fL) * ((round x : ℝ) - x) := by
    rw [tdpsFocusAngle_def, designStartInt_def]
    dsimp only [x]
    field_simp [hfc.ne', hfL.ne']
    ring
  have hfac : 0 < 2 * fc / fL := div_pos (mul_pos two_pos hfc) hfL
  rw [hexpr, abs_mul, abs_of_pos hfac, abs_sub_comm]
  calc (2 * fc / fL) * |x - (round x : ℝ)|
      ≤ (2 * fc / fL) * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round x) hfac.le
    _ = fc / fL := by ring

/-- When `0 < f_c ≤ f`, the focused spatial direction at frequency `f` under `designStartInt`
lies in `[-1, 1]`. -/
theorem tdpsFocusAngle_designStartInt_mem_Icc_of_le {fc f : ℝ} (hfc : 0 < fc) (hf : fc ≤ f)
    (θt θp : ℝ) :
    tdpsFocusAngle fc f θt θp (designStartInt fc f θt θp) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hf_pos : 0 < f := lt_of_lt_of_le hfc hf
  have habs : |tdpsFocusAngle fc f θt θp (designStartInt fc f θt θp)| ≤ 1 :=
    (abs_tdpsFocusAngle_designStartInt_le hfc hf_pos θt θp).trans ((div_le_one hf_pos).mpr hf)
  exact Set.mem_Icc.mpr (abs_le.mp habs)

/-- Complete 3 dB angular coverage within a strip: for every `θbar` between the focused angles at
subcarriers `mb` and `ma` (`ma ≤ mb < M`), some subcarrier `m ∈ [ma, mb]` covers `θbar` within
its 3 dB angular beamwidth and achieves array gain at least `1 / √2`. -/
theorem strip_threeDB_coverage {N M ma mb : ℕ} {c fc B θt θp : ℝ} {p : ℤ}
    (hmab : ma ≤ mb) (hmb : mb < M) (hc : 0 < c) (hfc : 0 < fc) (hB : 0 < B)
    (hfL : 0 < lowerFreq fc B) (hθ : 0 < θp + 2 * (p : ℝ))
    (hunif : θp + 2 * (p : ℝ) ≤ 1.76 * lowerFreq fc B * (M : ℝ) / ((antennaCount N : ℝ) * B))
    {θbar : ℝ}
    (hmem : θbar ∈ Set.Icc (tdpsFocusAngle fc (subcarrierFreq fc B M mb) θt θp p)
      (tdpsFocusAngle fc (subcarrierFreq fc B M ma) θt θp p)) :
    ∃ m ∈ Finset.Icc ma mb,
      |tdpsFocusAngle fc (subcarrierFreq fc B M m) θt θp p - θbar| ≤
          angleThreeDBWidth N fc (subcarrierFreq fc B M m) ∧
        1 / Real.sqrt 2 ≤ arrayGain N (antennaSpacing c fc)
          (wavenumber c (subcarrierFreq fc B M m) *
            (tdpsFocusAngle fc (subcarrierFreq fc B M m) θt θp p - θbar)) 0 := by
  set θ : ℕ → ℝ := fun m ↦ tdpsFocusAngle fc (subcarrierFreq fc B M m) θt θp p
  set η : ℕ → ℝ := fun m ↦ angleThreeDBWidth N fc (subcarrierFreq fc B M m)
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le mb) hmb
  have hcov : ∀ k, ma ≤ k → k < M → ∀ t ∈ Set.Icc (θ k) (θ ma),
      ∃ m ∈ Finset.Icc ma k, |θ m - t| ≤ η m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro hma t ht
      have hfm : 0 < subcarrierFreq fc B M ma := subcarrierFreq_pos hfL hB hma
      have hη : 0 ≤ η ma := by
        dsimp [η]; rw [angleThreeDBWidth_def]
        exact div_nonneg (mul_nonneg (by norm_num) hfc.le)
          (mul_nonneg (antennaCount_cast_pos N).le hfm.le)
      have hteq : t = θ ma := le_antisymm ht.2 ht.1
      refine ⟨ma, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
      rw [hteq, sub_self, abs_zero]
      exact hη
    | succ k hk ih =>
      intro hk1 t ht
      have hkM : k < M := Nat.lt_of_succ_lt hk1
      rcases le_or_gt (θ k) t with htk | htk
      · obtain ⟨m, hm_mem, hm_bd⟩ := ih hkM t ⟨htk, ht.2⟩
        exact ⟨m, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_mem).1,
          (Finset.mem_Icc.mp hm_mem).2.trans (Nat.le_succ k)⟩, hm_bd⟩
      · have hfk : 0 < subcarrierFreq fc B M k := subcarrierFreq_pos hfL hB hkM
        have hfk1 : 0 < subcarrierFreq fc B M (k + 1) := subcarrierFreq_pos hfL hB hk1
        have hstep_le : θ (k + 1) ≤ θ k := by
          dsimp [θ]
          exact (tdpsFocusAngle_strictAntiOn_of_pos hfc hθ hfk hfk1
            (subcarrierFreq_strictMono hB hM (Nat.lt_succ_self k))).le
        have hgap : θ k - θ (k + 1) ≤ η k + η (k + 1) := by
          have hbd := (lemma1_uniform_bound (θt := θt) hfL hB hk1 le_rfl hθ hunif).2
          have hneg : θ (k + 1) - θ k ≤ 0 := sub_nonpos.mpr hstep_le
          rwa [abs_of_nonpos hneg, neg_sub] at hbd
        rcases le_or_gt (θ k - η k) t with hleft | hright
        · refine ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_succ k⟩, ?_⟩
          rw [abs_of_pos (sub_pos.mpr htk)]
          linarith
        · refine ⟨k + 1, Finset.mem_Icc.mpr ⟨hk.trans (Nat.le_succ k), le_rfl⟩, ?_⟩
          have hnn : 0 ≤ t - θ (k + 1) := sub_nonneg.mpr ht.1
          rw [abs_sub_comm, abs_of_nonneg hnn]
          linarith
  obtain ⟨m, hm_mem, hm_bd⟩ := hcov mb hmab hmb θbar hmem
  have hm_lt : m < M := lt_of_le_of_lt (Finset.mem_Icc.mp hm_mem).2 hmb
  have hfm : 0 < subcarrierFreq fc B M m := subcarrierFreq_pos hfL hB hm_lt
  exact ⟨m, hm_mem, hm_bd, arrayGain_farField_threeDB_of_abs_le N hc hfc hfm hm_bd⟩

/-! ### Distance-Domain Interleaved Pilot Design and Algorithm 1 -/

/-- Distance-domain gap `Δα = 2 * (αp + 2 q / d) / (θp + 2 p)` between adjacent strips at a
fixed spatial direction. -/
def stripDistanceGap (αp d θp : ℝ) (q p : ℤ) : ℝ :=
  2 * (αp + 2 * (q : ℝ) / d) / (θp + 2 * (p : ℝ))

/-- Definitional equality for `stripDistanceGap`. -/
theorem stripDistanceGap_def (αp d θp : ℝ) (q p : ℤ) :
    stripDistanceGap αp d θp q p = 2 * (αp + 2 * (q : ℝ) / d) / (θp + 2 * (p : ℝ)) := by rfl

/-- Distance-domain 3 dB beamwidth `η_α^f = 4 * β² * f_c² / (N_t² * c * f)`. -/
def distanceThreeDBWidth (N : ℕ) (β fc c f : ℝ) : ℝ :=
  4 * β ^ 2 * fc ^ 2 / ((antennaCount N : ℝ) ^ 2 * c * f)

/-- Definitional equality for `distanceThreeDBWidth`. -/
theorem distanceThreeDBWidth_def (N : ℕ) (β fc c f : ℝ) :
    distanceThreeDBWidth N β fc c f =
      4 * β ^ 2 * fc ^ 2 / ((antennaCount N : ℝ) ^ 2 * c * f) := by rfl

/-- Minimum required pilot count lower bound
`(αp + 2 q / d) * N_t² * c * f_H / (4 * (θp + 2 p_1) * β² * f_c²)`. -/
def minPilotBound (N : ℕ) (β fc fH c d αp θp : ℝ) (q p1 : ℤ) : ℝ :=
  (αp + 2 * (q : ℝ) / d) * (antennaCount N : ℝ) ^ 2 * c * fH /
    (4 * (θp + 2 * (p1 : ℝ)) * β ^ 2 * fc ^ 2)

/-- Definitional equality for `minPilotBound`. -/
theorem minPilotBound_def (N : ℕ) (β fc fH c d αp θp : ℝ) (q p1 : ℤ) :
    minPilotBound N β fc fH c d αp θp q p1 =
      (αp + 2 * (q : ℝ) / d) * (antennaCount N : ℝ) ^ 2 * c * fH /
        (4 * (θp + 2 * (p1 : ℝ)) * β ^ 2 * fc ^ 2) := by rfl

/-- Exact algebraic identity `Δα^{upper} / (2 * η_α^{f_H}) = minPilotBound`. -/
theorem stripDistanceGap_div_two_eta_eq_minPilotBound {N : ℕ} {β fc fH c d αp θp : ℝ}
    {q p1 : ℤ} (hβ : β ≠ 0) (hfc : fc ≠ 0) (hfH : fH ≠ 0) (hc : c ≠ 0)
    (hθ : θp + 2 * (p1 : ℝ) ≠ 0) :
    stripDistanceGap αp d θp q p1 / (2 * distanceThreeDBWidth N β fc c fH) =
      minPilotBound N β fc fH c d αp θp q p1 := by
  have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
  rw [stripDistanceGap_def, distanceThreeDBWidth_def, minPilotBound_def]
  field_simp [hβ, hfc, hfH, hc, hθ, hNt]

/-- Monotonicity of `stripDistanceGap` in the integer wrap index `p`. -/
theorem stripDistanceGap_le_of_le {αp d θp : ℝ} {q p1 pm : ℤ}
    (hp : p1 ≤ pm) (hθ : 0 < θp + 2 * (p1 : ℝ)) (hα : 0 ≤ αp + 2 * (q : ℝ) / d) :
    stripDistanceGap αp d θp q pm ≤ stripDistanceGap αp d θp q p1 := by
  rw [stripDistanceGap_def, stripDistanceGap_def]
  have hp' : (p1 : ℝ) ≤ (pm : ℝ) := Int.cast_le.mpr hp
  exact div_le_div_of_nonneg_left (mul_nonneg two_pos.le hα) hθ (by linarith)

/-- Target ending direction `θ_M^k = 1 - (2 / K) * k` for the `k`-th interleaved pilot
(0-indexed `k = 0, ..., K - 1`). -/
def pilotEndingAngle (K k : ℕ) : ℝ :=
  1 - 2 / (K : ℝ) * (k : ℝ)

/-- Definitional equality for `pilotEndingAngle`. -/
theorem pilotEndingAngle_def (K k : ℕ) :
    pilotEndingAngle K k = 1 - 2 / (K : ℝ) * (k : ℝ) := by rfl

/-- Time-delay angular parameter `θ_t'^k = θ_M^k - (f_c / f_M) * (θp' + 2 p_M)` for the `k`-th
interleaved pilot. -/
def pilotAngleTD (K k : ℕ) (fc fM θp : ℝ) (pM : ℤ) : ℝ :=
  pilotEndingAngle K k - (fc / fM) * (θp + 2 * (pM : ℝ))

/-- Definitional equality for `pilotAngleTD`. -/
theorem pilotAngleTD_def (K k : ℕ) (fc fM θp : ℝ) (pM : ℤ) :
    pilotAngleTD K k fc fM θp pM = pilotEndingAngle K k - (fc / fM) * (θp + 2 * (pM : ℝ)) := by
  rfl

/-- At `k = 0`, `pilotAngleTD` recovers `designAngleTD`. -/
theorem pilotAngleTD_zero (K : ℕ) (fc fM θp : ℝ) (pM : ℤ) :
    pilotAngleTD K 0 fc fM θp pM = designAngleTD fc fM θp pM := by
  rw [pilotAngleTD_def, pilotEndingAngle_def, designAngleTD_def, Nat.cast_zero, mul_zero,
    sub_zero]

/-- For `k < K`, `pilotEndingAngle K k` lies inside the physical spatial direction interval
`[-1, 1]`. -/
theorem pilotEndingAngle_mem_Icc {K k : ℕ} (hk : k < K) :
    pilotEndingAngle K k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, pilotEndingAngle_def]
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hk)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk.le
  have hdiv : 0 ≤ 2 / (K : ℝ) := div_nonneg two_pos.le hK.le
  have hprod_le : 2 / (K : ℝ) * (k : ℝ) ≤ 2 := by
    calc 2 / (K : ℝ) * (k : ℝ)
        ≤ 2 / (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hk_le hdiv
      _ = 2 := div_mul_cancel₀ 2 hK.ne'
  exact ⟨by linarith, by linarith [mul_nonneg hdiv hk_nn]⟩

/-- Uniform spacing `pilotEndingAngle K k - pilotEndingAngle K (k + 1) = 2 / K` between
consecutive interleaved pilots. -/
theorem pilotEndingAngle_step (K k : ℕ) :
    pilotEndingAngle K k - pilotEndingAngle K (k + 1) = 2 / (K : ℝ) := by
  rw [pilotEndingAngle_def, pilotEndingAngle_def, Nat.cast_add, Nat.cast_one]
  ring

/-- When `minPilotBound ≤ K`, the interleaved distance-domain spacing `Δα^{upper} / K` is at
most `2 * η_α^{f_H}`, guaranteeing full 3 dB distance coverage. -/
theorem interleavedGap_le_two_eta {N K : ℕ} {β fc fH c d αp θp : ℝ} {q p1 : ℤ}
    (hK : 0 < K) (hβ : β ≠ 0) (hfc : fc ≠ 0) (hc : 0 < c) (hfH : 0 < fH)
    (hθ : θp + 2 * (p1 : ℝ) ≠ 0)
    (hbound : minPilotBound N β fc fH c d αp θp q p1 ≤ (K : ℝ)) :
    stripDistanceGap αp d θp q p1 / (K : ℝ) ≤ 2 * distanceThreeDBWidth N β fc c fH := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη : 0 < 2 * distanceThreeDBWidth N β fc c fH := by
    rw [distanceThreeDBWidth_def]
    have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hfc2 : 0 < fc ^ 2 := sq_pos_of_ne_zero hfc
    positivity
  have hdiv : stripDistanceGap αp d θp q p1 / (2 * distanceThreeDBWidth N β fc c fH) ≤ (K : ℝ) := by
    rwa [stripDistanceGap_div_two_eta_eq_minPilotBound hβ hfc hfH.ne' hc.ne' hθ]
  have hmul : stripDistanceGap αp d θp q p1 ≤ (K : ℝ) * (2 * distanceThreeDBWidth N β fc c fH) :=
    (div_le_iff₀ hη).mp hdiv
  exact (div_le_iff₀' hKr).mpr hmul

/-- Pilot count `K` computed by Algorithm 1 (`max 1 ⌈minPilotBound ...⌉₊`). -/
def algPilotCount (N M : ℕ) (γ fc B c β αmin αmax : ℝ) : ℕ :=
  let fL := lowerFreq fc B
  let fH := upperFreq fc B
  let fM := subcarrierFreq fc B M (M - 1)
  let d := antennaSpacing c fc
  let pM := designAngleInt N M γ fL B
  let θp := designAnglePS N M γ fL B
  let θt0 := designAngleTD fc fM θp pM
  let p1 := designStartInt fc fL θt0 θp
  let q := designAlphaInt fc fL fH αmin αmax d
  let αp := designAlphaPS fc fL fH αmin αmax d
  max 1 (Nat.ceil (minPilotBound N β fc fH c d αp θp q p1))

/-- Definitional equality for `algPilotCount`. -/
theorem algPilotCount_def (N M : ℕ) (γ fc B c β αmin αmax : ℝ) :
    algPilotCount N M γ fc B c β αmin αmax =
      max 1 (Nat.ceil (minPilotBound N β fc (upperFreq fc B) c (antennaSpacing c fc)
        (designAlphaPS fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc))
        (designAnglePS N M γ (lowerFreq fc B) B)
        (designAlphaInt fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc))
        (designStartInt fc (lowerFreq fc B)
          (designAngleTD fc (subcarrierFreq fc B M (M - 1))
            (designAnglePS N M γ (lowerFreq fc B) B) (designAngleInt N M γ (lowerFreq fc B) B))
          (designAnglePS N M γ (lowerFreq fc B) B)))) := by rfl

/-- TD-PS parameter design output `(θ_t'^·, θ_p', α_t', α_p')` of Algorithm 1. -/
def algDesign (N M : ℕ) (γ fc B c β αmin αmax : ℝ) : (ℕ → ℝ) × ℝ × ℝ × ℝ :=
  let fL := lowerFreq fc B
  let fH := upperFreq fc B
  let fM := subcarrierFreq fc B M (M - 1)
  let d := antennaSpacing c fc
  let pM := designAngleInt N M γ fL B
  let θp := designAnglePS N M γ fL B
  let q := designAlphaInt fc fL fH αmin αmax d
  let αp := designAlphaPS fc fL fH αmin αmax d
  let αt := alphaDesignMin fc fL αmax αp d q
  let K := algPilotCount N M γ fc B c β αmin αmax
  (fun k ↦ pilotAngleTD K k fc fM θp pM, θp, αt, αp)

/-- Definitional equality for `algDesign`. -/
theorem algDesign_def (N M : ℕ) (γ fc B c β αmin αmax : ℝ) :
    algDesign N M γ fc B c β αmin αmax =
      (fun k ↦ pilotAngleTD (algPilotCount N M γ fc B c β αmin αmax) k fc
        (subcarrierFreq fc B M (M - 1)) (designAnglePS N M γ (lowerFreq fc B) B)
        (designAngleInt N M γ (lowerFreq fc B) B),
        designAnglePS N M γ (lowerFreq fc B) B,
        alphaDesignMin fc (lowerFreq fc B) αmax
          (designAlphaPS fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc))
          (antennaSpacing c fc)
          (designAlphaInt fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc)),
        designAlphaPS fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc)) := by
  rfl

/-- Soundness of Algorithm 1: the designed parameters `(θ_t'^·, θ_p', α_t', α_p')` and pilot
count `K = algPilotCount ...` satisfy the uniform angular spacing condition, the ending-angle
alignment equations, distance-ring coverage over `[αmin, αmax]`, and the pilot lower bound. -/
theorem algDesign_sound {N M : ℕ} {γ fc B c β αmin αmax : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hfL : 0 < lowerFreq fc B) (hB : 0 < B) (hc : 0 < c)
    (hα : αmin ≤ αmax) :
    let (θtSeq, θp, αt, αp) := algDesign N M γ fc B c β αmin αmax
    let K := algPilotCount N M γ fc B c β αmin αmax
    let pM := designAngleInt N M γ (lowerFreq fc B) B
    let p1 := designStartInt fc (lowerFreq fc B) (θtSeq 0) θp
    let q := designAlphaInt fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc)
    (0 ≤ θp + 2 * (pM : ℝ) ∧
      θp + 2 * (pM : ℝ) ≤ 1.76 * lowerFreq fc B * (M : ℝ) / ((antennaCount N : ℝ) * B)) ∧
      (θtSeq 0 = designAngleTD fc (subcarrierFreq fc B M (M - 1)) θp pM ∧
        tdpsFocusAngle fc (subcarrierFreq fc B M (M - 1)) (θtSeq 0) θp pM = 1 ∧
        ∀ k < K,
          tdpsFocusAngle fc (subcarrierFreq fc B M (M - 1)) (θtSeq k) θp pM =
            pilotEndingAngle K k ∧ pilotEndingAngle K k ∈ Set.Icc (-1 : ℝ) 1) ∧
      (αmax ≤ tdpsFocusRing fc (lowerFreq fc B) (antennaSpacing c fc) αt αp q ∧
        tdpsFocusRing fc (upperFreq fc B) (antennaSpacing c fc) αt αp q ≤ αmin ∧
        0 ≤ αp + 2 * (q : ℝ) / antennaSpacing c fc ∧
        αp ∈ Set.Ico 0 (2 / antennaSpacing c fc) ∧
        (∀ f ∈ Set.Icc (lowerFreq fc B) (upperFreq fc B),
          tdpsFocusRing fc f (antennaSpacing c fc) αt αp q ∈
            Set.Icc (tdpsFocusRing fc (upperFreq fc B) (antennaSpacing c fc) αt αp q)
              (tdpsFocusRing fc (lowerFreq fc B) (antennaSpacing c fc) αt αp q)) ∧
        (∀ α ∈ Set.Icc αmin αmax,
          α ∈ Set.Icc (tdpsFocusRing fc (upperFreq fc B) (antennaSpacing c fc) αt αp q)
            (tdpsFocusRing fc (lowerFreq fc B) (antennaSpacing c fc) αt αp q) ∧
            ∃ f ∈ Set.Icc (lowerFreq fc B) (upperFreq fc B),
              tdpsFocusRing fc f (antennaSpacing c fc) αt αp q = α)) ∧
      (1 ≤ K ∧
        minPilotBound N β fc (upperFreq fc B) c (antennaSpacing c fc) αp θp q p1 ≤ (K : ℝ)) := by
  dsimp only [algDesign, algPilotCount]
  set fL := lowerFreq fc B
  set fH := upperFreq fc B
  set fM := subcarrierFreq fc B M (M - 1)
  set d := antennaSpacing c fc
  set pM := designAngleInt N M γ fL B
  set θp := designAnglePS N M γ fL B
  set θt0 := designAngleTD fc fM θp pM
  set p1 := designStartInt fc fL θt0 θp
  set q := designAlphaInt fc fL fH αmin αmax d
  set αp := designAlphaPS fc fL fH αmin αmax d
  set αt := alphaDesignMin fc fL αmax αp d q
  set K := max 1 (Nat.ceil (minPilotBound N β fc fH c d αp θp q p1))
  have hfc : 0 < fc := by
    have h := hfL; dsimp only [fL] at h; rw [lowerFreq_def] at h; linarith
  have hfH : fL < fH := by
    dsimp only [fL, fH]; rw [lowerFreq_def, upperFreq_def]; linarith
  have hsum_α : αp + 2 * (q : ℝ) / d = (αmax - αmin) / (fc / fL - fc / fH) :=
    designAlphaPS_add_eq fc fL fH αmin αmax d
  have hspan : 0 < fc / fL - fc / fH := sub_pos.mpr (div_lt_div_of_pos_left hfc hfL hfH)
  have hα_nonneg : 0 ≤ αp + 2 * (q : ℝ) / d := by
    rw [hsum_α]
    exact div_nonneg (sub_nonneg.mpr hα) hspan.le
  have hd_pos : 0 < d := antennaSpacing_pos hc hfc
  have hαp_mem : αp ∈ Set.Ico 0 (2 / d) := designAlphaPS_mem_Ico fc fL fH αmin αmax hd_pos
  have hαt_mem : αt ∈ Set.Icc (alphaDesignMin fc fL αmax αp d q)
      (alphaDesignMax fc fH αmin αp d q) := by
    refine ⟨le_rfl, ?_⟩
    exact (alphaDesignInterval_nonempty_iff hfc hfL hfH).mpr (le_of_eq hsum_α.symm)
  have hcov := tdpsFocusRing_covers_of_mem_Icc hαt_mem hfc hfL hfH.le hα_nonneg
  have hθ0_eq : pilotAngleTD K 0 fc fM θp pM = θt0 := pilotAngleTD_zero K fc fM θp pM
  have hp1_eq : designStartInt fc fL (pilotAngleTD K 0 fc fM θp pM) θp = p1 := by
    rw [hθ0_eq]
  rw [hp1_eq]
  refine ⟨designAnglePS_uniform_bound hγ0 hγ1 hfL.le hB.le, ⟨hθ0_eq, ?_, ?_⟩,
    ⟨hcov.2.1, hcov.1, hα_nonneg, hαp_mem, hcov.2.2.1, hcov.2.2.2⟩, ⟨le_max_left _ _, ?_⟩⟩
  · rw [hθ0_eq]
    exact tdpsFocusAngle_designAngleTD_eq_one fc fM θp pM
  · intro k hk
    refine ⟨?_, pilotEndingAngle_mem_Icc hk⟩
    rw [tdpsFocusAngle_def, pilotAngleTD_def]
    ring
  · exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))

/-- Distance-domain 3 dB gap corollary for Algorithm 1 when `β ≠ 0` and `θp + 2 * p_1 ≠ 0`. -/
theorem algDesign_interleavedGap_le {N M : ℕ} {γ fc B c β αmin αmax : ℝ}
    (hfL : 0 < lowerFreq fc B) (hB : 0 < B) (hc : 0 < c) (hβ : β ≠ 0)
    (hθ1 : (algDesign N M γ fc B c β αmin αmax).2.1 + 2 * ((designStartInt fc (lowerFreq fc B)
      ((algDesign N M γ fc B c β αmin αmax).1 0)
      (algDesign N M γ fc B c β αmin αmax).2.1 : ℤ) : ℝ) ≠ 0) :
    let (_, θp, _, αp) := algDesign N M γ fc B c β αmin αmax
    let K := algPilotCount N M γ fc B c β αmin αmax
    let p1 := designStartInt fc (lowerFreq fc B)
      ((algDesign N M γ fc B c β αmin αmax).1 0) θp
    let q := designAlphaInt fc (lowerFreq fc B) (upperFreq fc B) αmin αmax (antennaSpacing c fc)
    stripDistanceGap αp (antennaSpacing c fc) θp q p1 / (K : ℝ) ≤
      2 * distanceThreeDBWidth N β fc c (upperFreq fc B) := by
  have hfc : 0 < fc := by
    have := hfL; rw [lowerFreq_def] at this; linarith
  have hfH : 0 < upperFreq fc B := by
    have := hfL; rw [lowerFreq_def] at this; rw [upperFreq_def]; linarith
  dsimp only [algDesign, algPilotCount] at hθ1 ⊢
  set fL := lowerFreq fc B
  set fH := upperFreq fc B
  set fM := subcarrierFreq fc B M (M - 1)
  set d := antennaSpacing c fc
  set pM := designAngleInt N M γ fL B
  set θp := designAnglePS N M γ fL B
  set θt0 := designAngleTD fc fM θp pM
  set K := max 1 (Nat.ceil (minPilotBound N β fc fH c d
    (designAlphaPS fc fL fH αmin αmax d) θp
    (designAlphaInt fc fL fH αmin αmax d)
    (designStartInt fc fL θt0 θp)))
  have hθ0 : pilotAngleTD K 0 fc fM θp pM = θt0 := pilotAngleTD_zero K fc fM θp pM
  rw [hθ0] at hθ1 ⊢
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hceil : minPilotBound N β fc fH c d (designAlphaPS fc fL fH αmin αmax d) θp
      (designAlphaInt fc fL fH αmin αmax d) (designStartInt fc fL θt0 θp) ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
  exact interleavedGap_le_two_eta hK_pos hβ hfc.ne' hc hfH hθ1 hceil

end Papers.arxiv_2406_07989
