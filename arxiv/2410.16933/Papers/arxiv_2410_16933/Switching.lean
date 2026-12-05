module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.Attractivity
public import Papers.arxiv_2410_16933.EquatorialApprox

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Precessional Switching Dynamics in Inertial Magnetization

This module formalizes Section 6 (, lines 776–940) of
Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`), covering the switching hypothesis, switching
parameters, transverse specializations, first-order physical-coordinate approximations, and the
two-case switching theorem ( Part 2). Section 6 source-erratum counterexample
witnesses are formalized in `Papers.arxiv_2410_16933.SwitchingErrata`.

## Main declarations

* `IsHypThird`, `IsHypTransverse`, `tildeMuZero`, `xiParam`, `kfRepaired`, `kfPrinted`,
  `tSwitching`, `deltaSwitching`, `deltaSwitchingStar`: Section 6 hypotheses and switching
  parameters (–).
* `rotSigma_eq_rotOmega_of_fst_eq_zero`, `rotC_row_zero_of_fst_eq_zero`,
  `eMatrix_zero_one_of_fst_eq_zero`, `eMatrix_zero_two_of_fst_eq_zero`,
  `xPlusCoord_of_fst_eq_zero`, `rotC_mulVec_sphericalMap_eqPlus_of_fst_eq_zero`, `rotC_eq_of_e2`,
  `eMatrix_eq_diagonal_of_e2`, `eHatMatrix_offDiag_eq_zero_of_e2`: transverse and canonical
  `(0, h₂, 0)` specializations.
* `mApproxOne`, `mApproxOneDeriv`, `mApproxOne_eq_of_e2`, `mApproxOneDeriv_eq_of_e2`,
  `repairedSixDApprox_fst_eq_of_e2`, `repairedSixDApprox_sub_mApproxOne_le`: repaired first-order
  switching approximations.
* `thm_main_switching_case_i`, `thm_main_switching_case_ii`, `thm_main_switching`:
  main switching theorem ( Part 2, Cases (i) and (ii)).

## Source correspondence

* `main.tex`, Section 6 (, lines 776–940):
   (`IsHypThird`, repaired to `IsHypTransverse`),
  (`tildeMuZero`, `xiParam`),  (`tSwitching`, `deltaSwitching`),
   (`kfRepaired`, printed `kfPrinted`),
  (`deltaSwitchingStar`), –
  (`eHatMatrix_offDiag_eq_zero_of_e2`, `rotC_eq_of_e2`, `eMatrix_eq_diagonal_of_e2`),
  – (`repairedSixDApprox_fst_eq_of_e2`, `mApproxOne`,
  `mApproxOneDeriv`), and  Part 2 (`thm_main_switching_case_i`,
  `thm_main_switching_case_ii`, `thm_main_switching`).

## Formalization Notes

*  (`main.tex:777–783`): `h₁ h₃ = 0` admits `h₁ ≠ 0` when `h₃ = 0`, which
  can trap trajectories in `attractivityPlus` even when `Ξ ≥ 1` (witnessed in
  `SwitchingErrata.erratum_hyp_third_nonzero_h1_witness`); switching uses `IsHypTransverse`
  (`hHat 0 = 0`).
*  (`main.tex:817`): prints inverted `D_{3,1} / (4 D_{2,1})` (`kfPrinted`),
  giving a switching window where `freeEnergy > D_{2,1} / 2` (witnessed in
  `SwitchingErrata.erratum_kf_printed_witness`); repaired to
  `kfRepaired D := dDiff D 1 0 / (4 * dDiff D 2 0)`.
* – (`main.tex:836–849`): `(0, 0, 1)` and `(0, 1, 1)`
  satisfy Hypotheses 3.1 and 6.1 yet violate , , and
  `e_{1,2} = 0` (witnessed in `SwitchingErrata.erratum_thm_main_e_printed_witness`).
*  (`main.tex:888, 894`) omits `ωHat` (witnessed in
  `SwitchingErrata.erratum_apporiginalone_omega_witness`),
  / carry the `(ê_{2,2} - ê_{1,1})` sign from
  , and  (`main.tex:936–938`) has `1 - cos τ ≤ 2`
  so `Ξ ≥ 1` gives total energy
  `≤ (3 / 8) D_{2,1} + O(μ) < (7 / 16) D_{2,1} < D_{2,1} / 2`, which still converges to
  `eqMinus 0` via `basinMinus` even when potentially exceeding `D_{2,1} / 3`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Dynamics.InertialLLG

/-! ### 1. Switching Hypotheses and Repaired Parameters -/

section HypothesesAndParameters

/-- Third switching hypothesis (, `main.tex:780`): `ha 0 * ha 2 = 0`. -/
def IsHypThird (ha : EuclideanSpace ℝ (Fin 3)) : Prop := ha 0 * ha 2 = 0

theorem isHypThird_def (ha : EuclideanSpace ℝ (Fin 3)) : IsHypThird ha = (ha 0 * ha 2 = 0) := rfl

@[simp, grind =]
theorem isHypThird_iff (ha : EuclideanSpace ℝ (Fin 3)) : IsHypThird ha ↔ ha 0 * ha 2 = 0 := Iff.rfl

/-- Transverse field hypothesis repairing  for switching:
`hHat 0 = 0` together with non-degeneracy `IsHypOneNonDegenerate hHat`. -/
def IsHypTransverse (hHat : EuclideanSpace ℝ (Fin 3)) : Prop :=
  hHat 0 = 0 ∧ IsHypOneNonDegenerate hHat

theorem isHypTransverse_def (hHat : EuclideanSpace ℝ (Fin 3)) :
    IsHypTransverse hHat = (hHat 0 = 0 ∧ IsHypOneNonDegenerate hHat) := rfl

@[simp, grind =]
theorem isHypTransverse_iff (hHat : EuclideanSpace ℝ (Fin 3)) :
    IsHypTransverse hHat ↔ hHat 0 = 0 ∧ IsHypOneNonDegenerate hHat := Iff.rfl

/-- `IsHypTransverse` implies `IsHypThird`. -/
theorem IsHypTransverse.isHypThird {hHat : EuclideanSpace ℝ (Fin 3)}
    (hh : IsHypTransverse hHat) : IsHypThird hHat := by rw [isHypThird_iff, hh.1, zero_mul]

/-- `IsHypTransverse` implies `IsHypOneNonDegenerate`. -/
theorem IsHypTransverse.isHypOneNonDegenerate {hHat : EuclideanSpace ℝ (Fin 3)}
    (hh : IsHypTransverse hHat) : IsHypOneNonDegenerate hHat := hh.2

/-- Transverse smallness threshold `\tilde{μ}_0` (, `main.tex:791`). -/
noncomputable def tildeMuZero (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  2 * Real.pi * (4 * ωHat ^ 2 + |EHat 0 0| + |EHat 1 1|)⁻¹ * ωHat

lemma tildeMuZero_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    tildeMuZero ωHat EHat =
      2 * Real.pi * (4 * ωHat ^ 2 + |EHat 0 0| + |EHat 1 1|)⁻¹ * ωHat := rfl

/-- Positivity of `tildeMuZero` when `0 < ωHat`. -/
theorem tildeMuZero_pos {ωHat : ℝ} (hω : 0 < ωHat) (EHat : Matrix (Fin 3) (Fin 3) ℝ) :
    0 < tildeMuZero ωHat EHat := by
  rw [tildeMuZero_def]; have : 0 < 4 * ωHat ^ 2 + |EHat 0 0| + |EHat 1 1| := by positivity
  have hpi := Real.pi_pos; positivity

/-- Switching regime parameter `Ξ := (8 α̂ ω̂²)⁻¹ D_{2,1} η̂`. -/
noncomputable def xiParam (D : Fin 3 → ℝ) (αHat ηHat ωHat : ℝ) : ℝ :=
  (8 * αHat * ωHat ^ 2)⁻¹ * dDiff D 1 0 * ηHat

lemma xiParam_def (D : Fin 3 → ℝ) (αHat ηHat ωHat : ℝ) :
    xiParam D αHat ηHat ωHat = (8 * αHat * ωHat ^ 2)⁻¹ * dDiff D 1 0 * ηHat := rfl

/-- Positivity of `xiParam` under `IsEasyAxis D`, `0 < αHat`, `0 < ηHat`, `0 < ωHat`. -/
theorem xiParam_pos {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {αHat ηHat ωHat : ℝ}
    (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) : 0 < xiParam D αHat ηHat ωHat := by
  rw [xiParam_def]; have hd := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1); positivity

/-- Repaired anisotropy ratio `K_f := D_{2,1} / (4 D_{3,1})` fixing . -/
noncomputable def kfRepaired (D : Fin 3 → ℝ) : ℝ := dDiff D 1 0 / (4 * dDiff D 2 0)

lemma kfRepaired_def (D : Fin 3 → ℝ) : kfRepaired D = dDiff D 1 0 / (4 * dDiff D 2 0) := rfl

/-- Positivity of `kfRepaired D` under `IsEasyAxis D`. -/
theorem kfRepaired_pos {D : Fin 3 → ℝ} (hD : IsEasyAxis D) : 0 < kfRepaired D := by
  rw [kfRepaired_def]; have hd1 := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1)
  have hd2 := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 2); positivity

/-- Upper bound `kfRepaired D < 1 / 4` under `IsEasyAxis D`. -/
theorem kfRepaired_lt_quarter {D : Fin 3 → ℝ} (hD : IsEasyAxis D) : kfRepaired D < 1 / 4 := by
  rw [kfRepaired_def]; have hd2 := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 2)
  have hlt : dDiff D 1 0 < dDiff D 2 0 := by rw [dDiff_def, dDiff_def]; linarith [hD.2]
  exact (div_lt_div_of_pos_right hlt (by positivity)).trans_eq (by field_simp [hd2.ne'])

/-- Literal printed ratio `D_{3,1} / (4 D_{2,1})` (, `main.tex:817`). -/
noncomputable def kfPrinted (D : Fin 3 → ℝ) : ℝ := dDiff D 2 0 / (4 * dDiff D 1 0)

lemma kfPrinted_def (D : Fin 3 → ℝ) : kfPrinted D = dDiff D 2 0 / (4 * dDiff D 1 0) := rfl

/-- Nominal switching instant `T_{sw} := μ (η̂ / (ω̂ α̂)) π`. -/
noncomputable def tSwitching (μ αHat ηHat ωHat : ℝ) : ℝ := μ * (ηHat / (ωHat * αHat)) * Real.pi

lemma tSwitching_def (μ αHat ηHat ωHat : ℝ) :
    tSwitching μ αHat ηHat ωHat = μ * (ηHat / (ωHat * αHat)) * Real.pi := rfl

/-- Positivity of `tSwitching`. -/
theorem tSwitching_pos {μ αHat ηHat ωHat : ℝ} (hμ : 0 < μ) (hα : 0 < αHat)
    (hη : 0 < ηHat) (hω : 0 < ωHat) : 0 < tSwitching μ αHat ηHat ωHat := by
  rw [tSwitching_def]; have hpi := Real.pi_pos; positivity

/-- Safe switching half-width `δ_{sw}` ( with repaired `kfRepaired D`). -/
noncomputable def deltaSwitching (D : Fin 3 → ℝ) (μ αHat ηHat ωHat : ℝ) : ℝ :=
  μ * (ηHat / (ωHat * αHat)) *
    Real.arcsin (min 1 (Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat))

lemma deltaSwitching_def (D : Fin 3 → ℝ) (μ αHat ηHat ωHat : ℝ) :
    deltaSwitching D μ αHat ηHat ωHat =
      μ * (ηHat / (ωHat * αHat)) *
        Real.arcsin (min 1 (Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat)) := rfl

private lemma sqrt_mu_omega_kf_mem {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {μ ωHat : ℝ}
    (hμ : 0 < μ) (hω : 0 < ωHat) :
    Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat ∈ Ioo 0 (1 / 2) ∧
      min 1 (Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat) =
        Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat ∧
      Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat < Real.sqrt (kfRepaired D) := by
  have hkf := kfRepaired_pos hD
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hskf := h4 ▸ Real.sqrt_lt_sqrt hkf.le (kfRepaired_lt_quarter hD)
  have hpos : 0 < Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat := by
    linarith [Real.lt_sqrt_of_sq_lt (show (μ * ωHat) ^ 2 < μ ^ 2 * ωHat ^ 2 + kfRepaired D by
      nlinarith)]
  have hsq : μ ^ 2 * ωHat ^ 2 + kfRepaired D < (μ * ωHat + Real.sqrt (kfRepaired D)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hkf.le]; nlinarith [mul_pos (mul_pos hμ hω) (Real.sqrt_pos.mpr hkf)]
  have hlt : Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat < Real.sqrt (kfRepaired D) := by
    linarith [(Real.sqrt_lt' (by positivity)).mpr hsq]
  exact ⟨⟨hpos, hlt.trans hskf⟩, min_eq_right (by linarith), hlt⟩

/-- Positivity of `deltaSwitching`. -/
theorem deltaSwitching_pos {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {μ αHat ηHat ωHat : ℝ}
    (hμ : 0 < μ) (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) :
    0 < deltaSwitching D μ αHat ηHat ωHat := by
  obtain ⟨⟨hpos, _⟩, hmin, _⟩ := sqrt_mu_omega_kf_mem hD hμ hω
  rw [deltaSwitching_def, hmin]; have harc := Real.arcsin_pos.mpr hpos; positivity

/-- Upper bound `deltaSwitching < tSwitching / 6`. -/
theorem deltaSwitching_lt_tSwitching_div_six {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {μ αHat ηHat ωHat : ℝ} (hμ : 0 < μ) (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) :
    deltaSwitching D μ αHat ηHat ωHat < tSwitching μ αHat ηHat ωHat / 6 := by
  obtain ⟨⟨_, hlt⟩, hmin, _⟩ := sqrt_mu_omega_kf_mem hD hμ hω
  rw [deltaSwitching_def, tSwitching_def, hmin]
  have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact (mul_lt_mul_of_pos_left (hhalf ▸ Real.arcsin_lt_arcsin (by linarith) hlt (by norm_num))
    (by positivity)).trans_eq (by ring)

/-- Upper bound `deltaSwitching < tSwitching / 2`. -/
theorem deltaSwitching_lt_tSwitching_div_two {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {μ αHat ηHat ωHat : ℝ} (hμ : 0 < μ) (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) :
    deltaSwitching D μ αHat ηHat ωHat < tSwitching μ αHat ηHat ωHat / 2 := by
  linarith [deltaSwitching_lt_tSwitching_div_six hD hμ hα hη hω, tSwitching_pos hμ hα hη hω]

/-- Positivity of the left endpoint `tSwitching - deltaSwitching`. -/
theorem tSwitching_sub_deltaSwitching_pos {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {μ αHat ηHat ωHat : ℝ} (hμ : 0 < μ) (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) :
    0 < tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat := by
  linarith [deltaSwitching_lt_tSwitching_div_two hD hμ hα hη hω, tSwitching_pos hμ hα hη hω]

/-- Restricted safe switching half-width `δ_{sw}^*`. -/
noncomputable def deltaSwitchingStar (D : Fin 3 → ℝ) (μ αHat ηHat ωHat : ℝ) : ℝ :=
  min (deltaSwitching D μ αHat ηHat ωHat)
    (μ ^ 2 * (ηHat / αHat) * Real.arccos (1 - xiParam D αHat ηHat ωHat))

lemma deltaSwitchingStar_def (D : Fin 3 → ℝ) (μ αHat ηHat ωHat : ℝ) :
    deltaSwitchingStar D μ αHat ηHat ωHat =
      min (deltaSwitching D μ αHat ηHat ωHat)
        (μ ^ 2 * (ηHat / αHat) * Real.arccos (1 - xiParam D αHat ηHat ωHat)) := rfl

/-- Positivity of `deltaSwitchingStar`. -/
theorem deltaSwitchingStar_pos {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {μ αHat ηHat ωHat : ℝ}
    (hμ : 0 < μ) (hα : 0 < αHat) (hη : 0 < ηHat) (hω : 0 < ωHat) :
    0 < deltaSwitchingStar D μ αHat ηHat ωHat := by
  rw [deltaSwitchingStar_def]; have h1 := deltaSwitching_pos hD hμ hα hη hω
  have hξ := xiParam_pos hD hα hη hω
  have harc := Real.arccos_pos.mpr (show 1 - xiParam D αHat ηHat ωHat < 1 by linarith)
  exact lt_min h1 (by positivity)

end HypothesesAndParameters

/-! ### 2. Transverse Specializations and First-Order Approximations -/

section TransverseSpecializations

/-- When `hHat 0 = 0`, transverse field magnitude `rotSigma` equals `rotOmega`. -/
theorem rotSigma_eq_rotOmega_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) : rotSigma hHat = rotOmega hHat := by
  have hsq : rotSigma hHat ^ 2 = rotOmega hHat ^ 2 := by
    have h := rotSigma_sq_add_sq hHat; rw [h0, zero_pow two_ne_zero, add_zero] at h; exact h
  nlinarith [rotSigma_nonneg hHat, rotOmega_nonneg hHat]

/-- When `hHat 0 = 0` and `rotSigma hHat ≠ 0`, row `0` of `rotC hHat` is `![1, 0, 0]`. -/
theorem rotC_row_zero_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0) : rotC hHat 0 = ![1, 0, 0] := by
  have hσω := rotSigma_eq_rotOmega_of_fst_eq_zero h0
  ext j; fin_cases j <;> simp [rotC_def, h0, hσω, inv_mul_cancel₀ (hσω ▸ hσ)]

private lemma rotOmega_eq_zero_of_fst_and_sigma_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (hσ : rotSigma hHat = 0) : rotOmega hHat = 0 := by
  have hσ2 : hHat 1 ^ 2 + hHat 2 ^ 2 = 0 := by rw [← rotSigma_sq, hσ, zero_pow two_ne_zero]
  have h1 : hHat 1 = 0 := by nlinarith [sq_nonneg (hHat 1), sq_nonneg (hHat 2)]
  have h2 : hHat 2 = 0 := by nlinarith [sq_nonneg (hHat 1), sq_nonneg (hHat 2)]
  exact sq_eq_zero_iff.mp (by rw [rotOmega_sq, h0, h1, h2]; norm_num)

/-- When `hHat 0 = 0`, `(eMatrix hHat D) 0 1 = 0`. -/
theorem eMatrix_zero_one_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (D : Fin 3 → ℝ) : eMatrix hHat D 0 1 = 0 := by
  by_cases hσ : rotSigma hHat = 0
  · simp [eMatrix_def, rotC_def, rotOmega_eq_zero_of_fst_and_sigma_zero h0 hσ]
  · rw [eMatrix_eq_explicit hσ]; simp [h0]

/-- When `hHat 0 = 0`, `(eMatrix hHat D) 0 2 = 0`. -/
theorem eMatrix_zero_two_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (D : Fin 3 → ℝ) : eMatrix hHat D 0 2 = 0 := by
  by_cases hσ : rotSigma hHat = 0
  · simp [eMatrix_def, rotC_def, rotOmega_eq_zero_of_fst_and_sigma_zero h0 hσ]
  · rw [eMatrix_eq_explicit hσ]; simp [h0]

/-- When `hHat 0 = 0`, `(eHatMatrix αHat ηHat hHat D) 0 1 = 0`. -/
theorem eHatMatrix_zero_one_of_fst_eq_zero (αHat ηHat : ℝ)
    {hHat : EuclideanSpace ℝ (Fin 3)} (h0 : hHat 0 = 0) (D : Fin 3 → ℝ) :
    eHatMatrix αHat ηHat hHat D 0 1 = 0 := by
  rw [eHatMatrix_def, Matrix.smul_apply, smul_eq_mul, eMatrix_zero_one_of_fst_eq_zero h0, mul_zero]

/-- When `hHat 0 = 0`, `(eHatMatrix αHat ηHat hHat D) 0 2 = 0`. -/
theorem eHatMatrix_zero_two_of_fst_eq_zero (αHat ηHat : ℝ)
    {hHat : EuclideanSpace ℝ (Fin 3)} (h0 : hHat 0 = 0) (D : Fin 3 → ℝ) :
    eHatMatrix αHat ηHat hHat D 0 2 = 0 := by
  rw [eHatMatrix_def, Matrix.smul_apply, smul_eq_mul, eMatrix_zero_two_of_fst_eq_zero h0, mul_zero]

/-- When `hHat 0 = 0` and `rotSigma hHat ≠ 0`, `xPlusCoord hHat = WithLp.toLp 2 ![1, 0, 0]`. -/
theorem xPlusCoord_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0) :
    xPlusCoord hHat = WithLp.toLp 2 ![1, 0, 0] := by
  have hσω := rotSigma_eq_rotOmega_of_fst_eq_zero h0
  rw [xPlusCoord_eq, h0, hσω]; ext i; fin_cases i <;> simp [inv_mul_cancel₀ (hσω ▸ hσ)]

/-- When `hHat 0 = 0` and `rotSigma hHat ≠ 0`, `rotC hHat *ᵥ sphericalMap 1 (π / 2) 0` equals
`(eqPlus 0).1`. -/
theorem rotC_mulVec_sphericalMap_eqPlus_of_fst_eq_zero {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0) :
    WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)) = (eqPlus 0).1 := by
  have hσω := rotSigma_eq_rotOmega_of_fst_eq_zero h0
  ext i; fin_cases i <;>
    simp [rotC_def, sphericalMap_def, eqPlus_fst, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, hσω,
      inv_mul_cancel₀ (hσω ▸ hσ)]

/-- Canonical `C` matrix when `hHat = ![0, h₂, 0]` with `0 < h₂`. -/
theorem rotC_eq_of_e2 {h₂ : ℝ} (hh₂ : 0 < h₂) :
    rotC (WithLp.toLp 2 ![0, h₂, 0]) = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := by
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, h₂, 0]
  have hσ : rotSigma hHat = h₂ := by rw [rotSigma_def]; simp [hHat, Real.sqrt_sq hh₂.le]
  have hω : rotOmega hHat = h₂ := by
    rw [← rotSigma_eq_rotOmega_of_fst_eq_zero (by simp [hHat]), hσ]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotC_def, hσ, hω, hHat, inv_mul_cancel₀ hh₂.ne']

/-- Canonical `E` matrix when `hHat = ![0, h₂, 0]` with `0 < h₂`. -/
theorem eMatrix_eq_diagonal_of_e2 {h₂ : ℝ} (hh₂ : 0 < h₂) (D : Fin 3 → ℝ) :
    eMatrix (WithLp.toLp 2 ![0, h₂, 0]) D = Matrix.diagonal ![D 0, D 2, D 1] := by
  rw [eMatrix_def, rotC_eq_of_e2 hh₂]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Vanishing off-diagonal entries of `Ê` when `hHat = ![0, h₂, 0]` with `0 < h₂`. -/
theorem eHatMatrix_offDiag_eq_zero_of_e2 (αHat ηHat : ℝ) {h₂ : ℝ} (hh₂ : 0 < h₂)
    (D : Fin 3 → ℝ) :
    eHatMatrix αHat ηHat (WithLp.toLp 2 ![0, h₂, 0]) D 0 1 = 0 ∧
      eHatMatrix αHat ηHat (WithLp.toLp 2 ![0, h₂, 0]) D 0 2 = 0 ∧
      eHatMatrix αHat ηHat (WithLp.toLp 2 ![0, h₂, 0]) D 1 2 = 0 := by
  rw [eHatMatrix_def, eMatrix_eq_diagonal_of_e2 hh₂]; simp

/-- Repaired first-order physical-coordinate approximation `m^{[≤1]}(t)`
( with `ωHat` restored and general `rotC hHat` alignment). -/
noncomputable def mApproxOne (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
  let μ := muParam αHat ε; let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
  let ξ₁ := ωHat⁻¹ * EHat 1 2 * (Real.cos ψ - 1) - ωHat * Real.sin τ
  let χ₁ := (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ)
  WithLp.toLp 2 (rotC hHat *ᵥ
    ![Real.cos ψ - μ * Real.sin ψ * ξ₁, Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)])

lemma mApproxOne_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ) (αHat ηHat ε t : ℝ) :
    mApproxOne hHat D αHat ηHat ε t =
      let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
      let μ := muParam αHat ε; let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
      let ξ₁ := ωHat⁻¹ * EHat 1 2 * (Real.cos ψ - 1) - ωHat * Real.sin τ
      let χ₁ := (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ)
      WithLp.toLp 2 (rotC hHat *ᵥ
        ![Real.cos ψ - μ * Real.sin ψ * ξ₁, Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]) :=
  rfl

/-- First-order `τ`-derivative approximation `dm^{[≤1]}/dτ`. -/
noncomputable def mApproxOneDeriv (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let ωHat := omegaHat αHat ηHat hHat; let μ := muParam αHat ε
  let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
  WithLp.toLp 2 (rotC hHat *ᵥ
    ![μ * ωHat * Real.sin ψ * (Real.cos τ - 1),
      -(μ * ωHat * Real.cos ψ * (Real.cos τ - 1)), μ * ωHat * Real.sin τ])

lemma mApproxOneDeriv_def (hHat : EuclideanSpace ℝ (Fin 3)) (αHat ηHat ε t : ℝ) :
    mApproxOneDeriv hHat αHat ηHat ε t =
      let ωHat := omegaHat αHat ηHat hHat; let μ := muParam αHat ε
      let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
      WithLp.toLp 2 (rotC hHat *ᵥ
        ![μ * ωHat * Real.sin ψ * (Real.cos τ - 1),
          -(μ * ωHat * Real.cos ψ * (Real.cos τ - 1)), μ * ωHat * Real.sin τ]) := rfl

/-- Specialization of `mApproxOne` at `hHat = ![0, h₂, 0]` (`0 < h₂`), matching repaired
. -/
theorem mApproxOne_eq_of_e2 {h₂ : ℝ} (hh₂ : 0 < h₂) (D : Fin 3 → ℝ) (αHat ηHat ε t : ℝ) :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, h₂, 0]
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    let μ := muParam αHat ε; let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
    mApproxOne hHat D αHat ηHat ε t = WithLp.toLp 2
      ![Real.cos ψ + μ * ωHat * Real.sin ψ * Real.sin τ,
        -(μ * ((2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ))),
        -Real.sin ψ + μ * ωHat * Real.cos ψ * Real.sin τ] := by
  intro hHat ωHat EHat μ τ ψ
  have he12 : eHatMatrix αHat ηHat hHat D 1 2 = 0 :=
    (eHatMatrix_offDiag_eq_zero_of_e2 αHat ηHat hh₂ D).2.2
  rw [mApproxOne_def]; change WithLp.toLp 2 (rotC hHat *ᵥ _) = _
  rw [rotC_eq_of_e2 hh₂, he12]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ωHat, EHat, μ, τ, ψ] <;> ring

/-- Specialization of `mApproxOneDeriv` at `hHat = ![0, h₂, 0]` (`0 < h₂`), matching
. -/
theorem mApproxOneDeriv_eq_of_e2 {h₂ : ℝ} (hh₂ : 0 < h₂) (αHat ηHat ε t : ℝ) :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, h₂, 0]
    let ωHat := omegaHat αHat ηHat hHat; let μ := muParam αHat ε
    let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
    mApproxOneDeriv hHat αHat ηHat ε t = (μ * ωHat) • WithLp.toLp 2
      ![Real.sin ψ * (Real.cos τ - 1), Real.sin τ, Real.cos ψ * (Real.cos τ - 1)] := by
  intro hHat ωHat μ τ ψ
  rw [mApproxOneDeriv_def]; change WithLp.toLp 2 (rotC hHat *ᵥ _) = _
  rw [rotC_eq_of_e2 hh₂]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ωHat, μ, τ, ψ] <;> ring

/-- Specialization of `(repairedSixDApprox ...).1` at `hHat = ![0, h₂, 0]` (`0 < h₂`), matching
repaired . -/
theorem repairedSixDApprox_fst_eq_of_e2 {h₂ : ℝ} (hh₂ : 0 < h₂) (D : Fin 3 → ℝ)
    (αHat ηHat ε t : ℝ) :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, h₂, 0]
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    let μ := muParam αHat ε; let τ := (ηHat * ε ^ 2)⁻¹ * t
    let χ := (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin (μ * ωHat * τ) ^ 2 -
      ωHat * (1 - Real.cos τ)
    let φ := μ * ωHat * (τ - Real.sin τ)
    (repairedSixDApprox hHat D αHat ηHat ε 0 t).1 = WithLp.toLp 2
      ![Real.cos (μ * χ) * Real.cos φ, -Real.sin (μ * χ), -(Real.cos (μ * χ) * Real.sin φ)] := by
  intro hHat ωHat EHat μ τ χ φ
  obtain ⟨he01, he02, he12⟩ := eHatMatrix_offDiag_eq_zero_of_e2 αHat ηHat hh₂ D
  change EHat 0 1 = 0 at he01; change EHat 0 2 = 0 at he02; change EHat 1 2 = 0 at he12
  have hf1 : slowForcing₁ EHat 0 = 0 := by rw [slowForcing₁_def, he01]; simp
  have hf2 : slowForcing₂ EHat 0 = 0 := by rw [slowForcing₂_def, he02]; simp
  have hsxi : repairedSlowXi ωHat EHat 0 μ τ = 0 := by rw [repairedSlowXi_def, he12, he02]; simp
  have hschi : repairedSlowChi ωHat EHat 0 μ τ =
      (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin (μ * ωHat * τ) ^ 2 := by
    rw [repairedSlowChi_def, he01]; simp only [zero_add, Real.sin_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_mul, mul_zero,
      mul_inv_rev, mul_assoc]
  have hφ : repairedPhiApprox ωHat EHat 0 μ τ = φ := by
    rw [repairedPhiApprox_def, repairedXi_def, hsxi, hf1, hf2]
    simp only [zero_mul, add_zero, zero_sub]; dsimp only [φ]; ring
  have hθ : repairedThetaApprox ωHat EHat 0 μ τ = Real.pi / 2 + μ * χ := by
    rw [repairedThetaApprox_def, repairedChi_def, hschi, hf1, hf2]
    simp only [zero_mul, sub_zero]; dsimp only [χ]; ring
  rw [repairedSixDApprox_def]
  change WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 _ _)) = _
  rw [rotC_eq_of_e2 hh₂]
  change WithLp.toLp 2 (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] *ᵥ
    WithLp.ofLp (sphericalMap 1 (repairedThetaApprox ωHat EHat 0 μ τ)
      (repairedPhiApprox ωHat EHat 0 μ τ))) = _
  rw [hφ, hθ]; ext i; fin_cases i <;>
    simp [sphericalMap_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Real.sin_add, Real.cos_add]

private lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 2 := by
  have hseg : ∀ u v : ℝ, u ≤ v → |u| ≤ |x| → |v| ≤ |x| →
      |Real.sin v - v - (Real.sin u - u)| ≤ (x ^ 2 / 2) * (v - u) := fun u v huv hu hv ↦ by
    have hdiff : ∀ t ∈ Icc u v, HasDerivWithinAt (fun s ↦ Real.sin s - s) (Real.cos t - 1)
        (Icc u v) t := fun t _ ↦ ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).hasDerivWithinAt
    have hbd : ∀ t ∈ Ico u v, ‖Real.cos t - 1‖ ≤ x ^ 2 / 2 := fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hta : |t| ≤ |x| :=
        abs_le.mpr ⟨(abs_le.mp hu).1.trans ht.1, ht.2.le.trans (abs_le.mp hv).2⟩
      exact (abs_one_sub_cos_le t).trans (by
        have hle : t ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs t, ← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hta 2
        linarith only [hle])
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbd v ⟨huv, le_rfl⟩
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx, pow_succ] using (hseg 0 x hx (by simp) le_rfl).trans_eq (by ring)
  · have h := hseg x 0 hx le_rfl (by simp)
    rw [Real.sin_zero, sub_zero, zero_sub, abs_neg, zero_sub] at h
    simpa [abs_of_nonpos hx, pow_succ] using h.trans_eq (by ring)

private lemma abs_slowForcing_le_trans {EHat : Matrix (Fin 3) (Fin 3) ℝ} (ψ : ℝ) :
    |slowForcing₁ EHat ψ| ≤ 3 * eBound EHat ∧ |slowForcing₂ EHat ψ| ≤ 2 * eBound EHat := by
  have hE := eBound_nonneg EHat
  have hb : |EHat 0 0| ≤ eBound EHat ∧ |EHat 0 1| ≤ eBound EHat ∧ |EHat 0 2| ≤ eBound EHat ∧
      |EHat 1 1| ≤ eBound EHat ∧ |EHat 1 2| ≤ eBound EHat := by
    simp only [eBound_def, le_max_iff, le_refl, true_or, or_true, and_self]
  refine ⟨?_, ?_⟩
  · rw [slowForcing₁_def]
    have ht1 : |(EHat 0 0 - EHat 1 1) * Real.cos ψ * Real.sin ψ| ≤ 2 * eBound EHat := by
      rw [abs_mul, abs_mul]
      calc _ ≤ (|EHat 0 0| + |EHat 1 1|) * 1 * 1 := mul_le_mul (mul_le_mul (abs_sub _ _)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)) (Real.abs_sin_le_one _)
            (abs_nonneg _) (by positivity)
        _ ≤ 2 * eBound EHat := by linarith only [hb.1, hb.2.2.2.1]
    have ht2 : |EHat 0 1 * Real.cos (2 * ψ)| ≤ eBound EHat := by
      rw [abs_mul]
      exact (mul_le_mul hb.2.1 (Real.abs_cos_le_one _) (abs_nonneg _) hE).trans_eq (mul_one _)
    exact (abs_sub _ _).trans (by linarith only [ht1, ht2])
  · rw [slowForcing₂_def]
    have ht1 : |EHat 1 2 * Real.sin ψ| ≤ eBound EHat := by
      rw [abs_mul]
      exact (mul_le_mul hb.2.2.2.2 (Real.abs_sin_le_one _) (abs_nonneg _) hE).trans_eq (mul_one _)
    have ht2 : |EHat 0 2 * Real.cos ψ| ≤ eBound EHat := by
      rw [abs_mul]
      exact (mul_le_mul hb.2.2.1 (Real.abs_cos_le_one _) (abs_nonneg _) hE).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])

private lemma sphericalMapDeriv_apply_eq (θ θ' φ φ' : ℝ) :
    sphericalMapDeriv θ θ' φ φ' 0 =
      Real.cos θ * Real.cos φ * θ' - Real.sin θ * Real.sin φ * φ' ∧
    sphericalMapDeriv θ θ' φ φ' 1 =
      Real.cos θ * Real.sin φ * θ' + Real.sin θ * Real.cos φ * φ' ∧
    sphericalMapDeriv θ θ' φ φ' 2 = -(Real.sin θ * θ') := ⟨rfl, rfl, rfl⟩

private lemma transverse_approx_params {ωHat : ℝ} (hω_pos : 0 < ωHat)
    (EHat : Matrix (Fin 3) (Fin 3) ℝ) (h01 : EHat 0 1 = 0) (h02 : EHat 0 2 = 0)
    {μ : ℝ} (hμ1 : |μ| ≤ 1) (τ : ℝ) :
    let B := repairedQApproxBound ωHat EHat; let ψ := μ * ωHat * τ
    let ξ₁ := ωHat⁻¹ * EHat 1 2 * (Real.cos ψ - 1) - ωHat * Real.sin τ
    let χ₁ := (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ)
    slowForcing₁ EHat 0 = 0 ∧ slowForcing₂ EHat 0 = 0 ∧
      repairedXi ωHat EHat 0 μ τ = ξ₁ ∧ repairedChi ωHat EHat 0 μ τ = χ₁ ∧
      |ξ₁| ≤ B ∧ |χ₁| ≤ B ∧
      repairedThetaDerivApprox ωHat EHat 0 μ τ =
        μ * (-(ωHat * Real.sin τ) + μ * slowForcing₁ EHat ψ) ∧
      repairedPhiDerivApprox ωHat EHat 0 μ τ =
        μ * (ωHat * (1 - Real.cos τ) + μ * (-slowForcing₂ EHat ψ)) := by
  have hf10 : slowForcing₁ EHat 0 = 0 := by rw [slowForcing₁_def, h01]; simp
  have hf20 : slowForcing₂ EHat 0 = 0 := by rw [slowForcing₂_def, h02]; simp
  have hxi : repairedXi ωHat EHat 0 μ τ =
      ωHat⁻¹ * EHat 1 2 * (Real.cos (μ * ωHat * τ) - 1) - ωHat * Real.sin τ := by
    rw [repairedXi_def, repairedSlowXi_def, hf10, hf20, h02]
    simp only [zero_add, Real.cos_zero, Real.sin_zero, sub_zero, mul_zero, zero_mul, add_zero]; ring
  have hchi : repairedChi ωHat EHat 0 μ τ =
      (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin (μ * ωHat * τ) ^ 2 -
        ωHat * (1 - Real.cos τ) := by
    rw [repairedChi_def, repairedSlowChi_def, hf10, hf20, h01]
    simp only [zero_add, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_zero, zero_mul, add_zero, mul_inv_rev, mul_assoc]
  have hq := norm_repairedQApprox_le hω_pos EHat 0 hμ1 τ
  have hξ : |repairedXi ωHat EHat 0 μ τ| ≤ repairedQApproxBound ωHat EHat := by
    have h := (norm_le_pi_norm (repairedQApprox ωHat EHat 0 μ τ) 0).trans hq
    rw [repairedQApprox_def, Real.norm_eq_abs] at h; exact h
  have hχ : |repairedChi ωHat EHat 0 μ τ| ≤ repairedQApproxBound ωHat EHat := by
    have h := (norm_le_pi_norm (repairedQApprox ωHat EHat 0 μ τ) 2).trans hq
    rw [repairedQApprox_def, Real.norm_eq_abs] at h; exact h
  refine ⟨hf10, hf20, hxi, hchi, hxi ▸ hξ, hchi ▸ hχ, ?_, ?_⟩
  · rw [repairedThetaDerivApprox_def, repairedChiDeriv_def, hf10, hf20]
    simp only [zero_add, zero_mul, mul_zero, sub_zero, add_zero]; ring
  · rw [repairedPhiDerivApprox_def, repairedXiDeriv_def, hf10, hf20]
    simp only [zero_add, zero_mul, zero_sub]; ring

private lemma norm_sphericalMap_linear_sub_le (ψ : ℝ) {μ ξ₁ χ₁ B : ℝ} (hB : 0 ≤ B)
    (hμ1 : |μ| ≤ 1) (hξ : |ξ₁| ≤ B) (hχ : |χ₁| ≤ B) :
    ‖sphericalMap 1 (Real.pi / 2 + μ * χ₁) (ψ + μ * ξ₁) -
        WithLp.toLp 2 ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
          Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]‖ ≤
      2 * (B ^ 2 + B ^ 3 / 2) * μ ^ 2 := by
  have abs_cos_sub : ∀ x, |x| ≤ B → |Real.cos (μ * x) - 1| ≤ B ^ 2 / 2 * μ ^ 2 := fun x hx ↦ by
    rw [abs_sub_comm]
    have h2 : (μ * x) ^ 2 ≤ μ ^ 2 * B ^ 2 := by
      rw [mul_pow, ← sq_abs x]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
    linarith only [abs_one_sub_cos_le (μ * x), h2]
  have abs_sin_sub : ∀ x, |x| ≤ B → |Real.sin (μ * x) - μ * x| ≤ B ^ 3 / 2 * μ ^ 2 :=
    fun x hx ↦ by
      have h2 : |μ * x| ^ 3 ≤ B ^ 3 * μ ^ 2 := by
        rw [abs_mul, mul_pow, show |μ| ^ 3 * |x| ^ 3 = |μ| * (|μ| ^ 2 * |x| ^ 3) by ring]
        calc _ ≤ 1 * (|μ| ^ 2 * B ^ 3) := by gcongr
          _ = B ^ 3 * μ ^ 2 := by rw [one_mul, sq_abs, mul_comm]
      linarith only [abs_sin_sub_self_le (μ * x), h2]
  have hcχ := abs_cos_sub χ₁ hχ; have hcξ := abs_cos_sub ξ₁ hξ
  have hsξ := abs_sin_sub ξ₁ hξ; have hsχ := abs_sin_sub χ₁ hχ
  have herr (a b s : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hs : |s| ≤ 1) :
      |(Real.cos (μ * χ₁) - 1) * a + b * (Real.cos (μ * ξ₁) - 1)| ≤ B ^ 2 * μ ^ 2 ∧
        |s * (Real.sin (μ * ξ₁) - μ * ξ₁)| ≤ B ^ 3 / 2 * μ ^ 2 := by
    have h1 := (mul_le_mul hcχ ha (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h2 := (mul_le_mul hb hcξ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 := (mul_le_mul hs hsξ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← abs_mul] at h1 h2 h3; exact ⟨(abs_add_le _ _).trans (by linarith only [h1, h2]), h3⟩
  refine (norm_fin3_le_of_abs_le (C := (B ^ 2 + B ^ 3 / 2) * μ ^ 2)
    (by positivity) ?_ ?_ ?_).trans_eq (by ring)
  · have hid : (sphericalMap 1 (Real.pi / 2 + μ * χ₁) (ψ + μ * ξ₁) -
        WithLp.toLp 2 ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
          Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]) 0 =
        (Real.cos (μ * χ₁) - 1) * Real.cos (ψ + μ * ξ₁) +
        Real.cos ψ * (Real.cos (μ * ξ₁) - 1) - Real.sin ψ * (Real.sin (μ * ξ₁) - μ * ξ₁) := by
      simp [sphericalMap_zero_apply, Real.sin_add, Real.cos_add]; ring
    have he := herr (Real.cos (ψ + μ * ξ₁)) (Real.cos ψ) (Real.sin ψ)
      (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    rw [hid]; exact (abs_sub _ _).trans (by linarith only [he])
  · have hid : (sphericalMap 1 (Real.pi / 2 + μ * χ₁) (ψ + μ * ξ₁) -
        WithLp.toLp 2 ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
          Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]) 1 =
        (Real.cos (μ * χ₁) - 1) * Real.sin (ψ + μ * ξ₁) +
        Real.sin ψ * (Real.cos (μ * ξ₁) - 1) + Real.cos ψ * (Real.sin (μ * ξ₁) - μ * ξ₁) := by
      simp [sphericalMap_one_apply, Real.sin_add]; ring
    have he := herr (Real.sin (ψ + μ * ξ₁)) (Real.sin ψ) (Real.cos ψ)
      (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    rw [hid]; exact (abs_add_le _ _).trans (by linarith only [he])
  · have hid : (sphericalMap 1 (Real.pi / 2 + μ * χ₁) (ψ + μ * ξ₁) -
        WithLp.toLp 2 ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
          Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]) 2 = -(Real.sin (μ * χ₁) - μ * χ₁) := by
      simp [sphericalMap_two_apply, Real.cos_add]; ring
    rw [hid, abs_neg]; linarith only [hsχ, mul_nonneg (sq_nonneg B) (sq_nonneg μ)]

private lemma abs_mu_mul_add_le {μ a b A B : ℝ} (hμ : |μ| ≤ 1) (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |μ * (a + μ * b)| ≤ |μ| * (A + B) := by
  have hB := (abs_nonneg b).trans hb
  have h1 : |a + μ * b| ≤ A + B := by
    calc |a + μ * b| ≤ |a| + |μ| * |b| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ A + 1 * B := by gcongr
      _ = A + B := by rw [one_mul]
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

private lemma abs_mu_mul_add_sub_le {μ a b B : ℝ} (hb : |b| ≤ B) :
    |μ * (a + μ * b) - μ * a| ≤ B * μ ^ 2 := by
  rw [show μ * (a + μ * b) - μ * a = μ ^ 2 * b by ring, abs_mul, abs_sq, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg μ)

/-- Uniform `O(μ²)` (and `O(μ)`) accuracy of `mApproxOne` and `mApproxOneDeriv` relative to
`repairedSixDApprox` whenever `hHat 0 = 0` and `rotSigma hHat ≠ 0`. -/
theorem repairedSixDApprox_sub_mApproxOne_le {hHat : EuclideanSpace ℝ (Fin 3)}
    (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0) (D : Fin 3 → ℝ)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) :
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    let B := repairedQApproxBound ωHat EHat; let E := eBound EHat
    let C := max (2 * (B ^ 2 + B ^ 3 / 2)) (2 * (5 * E + (3 * ωHat + 5 * E) * (2 * B)))
    0 ≤ C ∧
      ∀ ε : ℝ, ε ≠ 0 → |muParam αHat ε| ≤ 1 →
        let μ := muParam αHat ε; let scale := ηHat * ε ^ 2
        ∀ t : ℝ,
          ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t‖ ≤
            C * μ ^ 2 ∧
          ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t‖ ≤
            C * |μ| ∧
          ‖scale • (repairedSixDApprox hHat D αHat ηHat ε 0 t).2 -
              mApproxOneDeriv hHat αHat ηHat ε t‖ ≤ C * μ ^ 2 := by
  intro ωHat EHat B E C
  have hnorm_rot (v : EuclideanSpace ℝ (Fin 3)) :
      ‖WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp v)‖ = ‖v‖ := by
    simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
      (Matrix.UnitaryGroup.toLinearIsometryEquiv
        (⟨rotC hHat, rotC_mem_orthogonalGroup hσ⟩ : Matrix.unitaryGroup (Fin 3) ℝ)).norm_map v
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro := rotOmega_pos_of_rotSigma_ne_zero hσ; have hsa := Real.sqrt_pos.mpr hαHat; positivity
  have hB := repairedQApproxBound_nonneg hω_pos.le EHat; have hE := eBound_nonneg EHat
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have he01 := eHatMatrix_zero_one_of_fst_eq_zero αHat ηHat h0 D
  have he02 := eHatMatrix_zero_two_of_fst_eq_zero αHat ηHat h0 D
  refine ⟨hC0, fun ε hε hμ1 ↦ ?_⟩; dsimp only; intro t
  let μ := muParam αHat ε; let scale := ηHat * ε ^ 2; let τ := scale⁻¹ * t; let ψ := μ * ωHat * τ
  let ξ₁ := ωHat⁻¹ * EHat 1 2 * (Real.cos ψ - 1) - ωHat * Real.sin τ
  let χ₁ := (2 * ωHat)⁻¹ * (EHat 0 0 - EHat 1 1) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ)
  obtain ⟨-, -, hxi_eq, hchi_eq, hξ_bnd, hχ_bnd, hθ'_eq, hφ'_eq⟩ :=
    transverse_approx_params hω_pos EHat he01 he02 hμ1 τ
  have hC_m2 : ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t‖ ≤
      C * μ ^ 2 := by
    have hφa : repairedPhiApprox ωHat EHat 0 μ τ = ψ + μ * ξ₁ := by
      rw [repairedPhiApprox_def, hxi_eq]; dsimp only [ψ]; ring
    have hθa : repairedThetaApprox ωHat EHat 0 μ τ = Real.pi / 2 + μ * χ₁ := by
      rw [repairedThetaApprox_def, hchi_eq]
    have hm_diff : (repairedSixDApprox hHat D αHat ηHat ε 0 t).1 -
        mApproxOne hHat D αHat ηHat ε t =
        WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
          (sphericalMap 1 (Real.pi / 2 + μ * χ₁) (ψ + μ * ξ₁) -
            WithLp.toLp 2 ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
              Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)])) := by
      rw [repairedSixDApprox_def, mApproxOne_def]
      change WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1
          (repairedThetaApprox ωHat EHat 0 μ τ) (repairedPhiApprox ωHat EHat 0 μ τ))) -
          WithLp.toLp 2 (rotC hHat *ᵥ ![Real.cos ψ - μ * Real.sin ψ * ξ₁,
            Real.sin ψ + μ * Real.cos ψ * ξ₁, -(μ * χ₁)]) = _
      rw [hφa, hθa]; ext i
      simp only [PiLp.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hm_diff, hnorm_rot]
    have hm_err := norm_sphericalMap_linear_sub_le ψ hB hμ1 hξ_bnd hχ_bnd
    change _ ≤ C * μ ^ 2
    exact hm_err.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg μ))
  have hC_m1 : ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t‖ ≤
      C * |μ| := hC_m2.trans (mul_le_mul_of_nonneg_left
    (by rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) hμ1) hC0)
  have hv_err : ‖scale • (repairedSixDApprox hHat D αHat ηHat ε 0 t).2 -
      mApproxOneDeriv hHat αHat ηHat ε t‖ ≤ C * μ ^ 2 := by
    have hscale_ne : scale ≠ 0 := mul_ne_zero hηHat.ne' (pow_ne_zero 2 hε)
    let θ_ap := repairedThetaApprox ωHat EHat 0 μ τ
    let φ_ap := repairedPhiApprox ωHat EHat 0 μ τ
    let θ'_ap := repairedThetaDerivApprox ωHat EHat 0 μ τ
    let φ'_ap := repairedPhiDerivApprox ωHat EHat 0 μ τ
    have hmdot_eq : WithLp.toLp 2 ![μ * ωHat * Real.sin ψ * (Real.cos τ - 1),
          -(μ * ωHat * Real.cos ψ * (Real.cos τ - 1)), μ * ωHat * Real.sin τ] =
        sphericalMapDeriv (Real.pi / 2) (-(μ * ωHat * Real.sin τ)) ψ
          (μ * ωHat * (1 - Real.cos τ)) := by
      have hsp := sphericalMapDeriv_apply_eq (Real.pi / 2) (-(μ * ωHat * Real.sin τ)) ψ
        (μ * ωHat * (1 - Real.cos τ))
      ext i; fin_cases i
      · change μ * ωHat * Real.sin ψ * (Real.cos τ - 1) = sphericalMapDeriv _ _ _ _ 0
        rw [hsp.1]; simp; ring
      · change -(μ * ωHat * Real.cos ψ * (Real.cos τ - 1)) = sphericalMapDeriv _ _ _ _ 1
        rw [hsp.2.1]; simp; ring
      · change μ * ωHat * Real.sin τ = sphericalMapDeriv _ _ _ _ 2; rw [hsp.2.2]; simp
    have hv_diff : scale • (repairedSixDApprox hHat D αHat ηHat ε 0 t).2 -
        mApproxOneDeriv hHat αHat ηHat ε t =
        WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap -
          sphericalMapDeriv (Real.pi / 2) (-(μ * ωHat * Real.sin τ)) ψ
            (μ * ωHat * (1 - Real.cos τ)))) := by
      rw [repairedSixDApprox_def, mApproxOneDeriv_def, smul_inv_smul₀ hscale_ne]
      change WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap)) -
        WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (WithLp.toLp 2
          ![μ * ωHat * Real.sin ψ * (Real.cos τ - 1),
            -(μ * ωHat * Real.cos ψ * (Real.cos τ - 1)), μ * ωHat * Real.sin τ])) = _
      rw [hmdot_eq]; ext i
      simp only [PiLp.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    obtain ⟨hsf1, hsf2⟩ := abs_slowForcing_le_trans (EHat := EHat) ψ
    have ha1 : |-(ωHat * Real.sin τ)| ≤ ωHat := by
      rw [abs_neg, abs_mul, abs_of_pos hω_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω_pos.le).trans_eq (mul_one _)
    have ha2 : |ωHat * (1 - Real.cos τ)| ≤ 2 * ωHat := by
      rw [abs_mul, abs_of_pos hω_pos]
      have hc : |1 - Real.cos τ| ≤ 2 := by
        have h := abs_sub (1 : ℝ) (Real.cos τ); norm_num at h
        linarith only [h, Real.abs_cos_le_one τ]
      exact (mul_le_mul_of_nonneg_left hc hω_pos.le).trans_eq (by ring)
    have hdθ' : |θ'_ap - (-(μ * ωHat * Real.sin τ))| ≤ 3 * E * μ ^ 2 := by
      dsimp only [θ'_ap]
      rw [hθ'_eq, show -(μ * ωHat * Real.sin τ) = μ * (-(ωHat * Real.sin τ)) by ring]
      exact abs_mu_mul_add_sub_le hsf1
    have hdφ' : |φ'_ap - μ * ωHat * (1 - Real.cos τ)| ≤ 2 * E * μ ^ 2 := by
      dsimp only [φ'_ap]
      rw [hφ'_eq, show μ * ωHat * (1 - Real.cos τ) = μ * (ωHat * (1 - Real.cos τ)) by ring]
      exact abs_mu_mul_add_sub_le (show |-slowForcing₂ EHat ψ| ≤ 2 * E by rwa [abs_neg])
    have hθ'_abs : |θ'_ap| ≤ |μ| * (ωHat + 3 * E) := by
      dsimp only [θ'_ap]; rw [hθ'_eq]; exact abs_mu_mul_add_le hμ1 ha1 hsf1
    have hφ'_abs : |φ'_ap| ≤ |μ| * (2 * ωHat + 2 * E) := by
      dsimp only [φ'_ap]; rw [hφ'_eq]
      exact abs_mu_mul_add_le hμ1 ha2 (show |-slowForcing₂ EHat ψ| ≤ 2 * E by rwa [abs_neg])
    have hθ_diff : |θ_ap - Real.pi / 2| ≤ B * |μ| := by
      dsimp only [θ_ap]; rw [repairedThetaApprox_def, hchi_eq, add_sub_cancel_left, abs_mul]
      exact (mul_le_mul_of_nonneg_left hχ_bnd (abs_nonneg μ)).trans_eq (mul_comm _ _)
    have hφ_diff : |φ_ap - ψ| ≤ B * |μ| := by
      dsimp only [φ_ap]; rw [repairedPhiApprox_def, hxi_eq]
      rw [show (0 : ℝ) + μ * ωHat * τ + μ * ξ₁ - ψ = μ * ξ₁ by dsimp only [ψ]; ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left hξ_bnd (abs_nonneg μ)).trans_eq (mul_comm _ _)
    rw [hv_diff, hnorm_rot]
    have hmain := norm_sphericalMapDeriv_sub_le θ_ap θ'_ap φ_ap φ'_ap
      (Real.pi / 2) (-(μ * ωHat * Real.sin τ)) ψ (μ * ωHat * (1 - Real.cos τ))
    have hprod : (|θ'_ap| + |φ'_ap|) * (|θ_ap - Real.pi / 2| + |φ_ap - ψ|) ≤
        (3 * ωHat + 5 * E) * (2 * B) * μ ^ 2 := by
      calc _ ≤ (|μ| * (3 * ωHat + 5 * E)) * (|μ| * (2 * B)) :=
            mul_le_mul (by linarith only [hθ'_abs, hφ'_abs])
              (by linarith only [hθ_diff, hφ_diff]) (by positivity) (by positivity)
        _ = (3 * ωHat + 5 * E) * (2 * B) * μ ^ 2 := by rw [← sq_abs μ]; ring
    have hv1 : ‖sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap -
        sphericalMapDeriv (Real.pi / 2) (-(μ * ωHat * Real.sin τ)) ψ
          (μ * ωHat * (1 - Real.cos τ))‖ ≤
        2 * (5 * E + (3 * ωHat + 5 * E) * (2 * B)) * μ ^ 2 := by
      linarith only [hmain, hdθ', hdφ', hprod]
    change _ ≤ C * μ ^ 2
    exact hv1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg μ))
  exact ⟨hC_m2, hC_m1, hv_err⟩

end TransverseSpecializations

/-! ### 3. Main Switching Theorem ( Part 2) -/

section MainSwitchingTheorem

private lemma norm_sq_sphericalMapDeriv (θ θ' φ φ' : ℝ) :
    ‖sphericalMapDeriv θ θ' φ φ'‖ ^ 2 = θ' ^ 2 + Real.sin θ ^ 2 * φ' ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := sphericalMapDeriv_apply_eq θ θ' φ φ'
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
  linear_combination (θ' ^ 2 * Real.cos θ ^ 2 + φ' ^ 2 * Real.sin θ ^ 2) *
    Real.sin_sq_add_cos_sq φ + θ' ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma sq_add_mu_mul_le {a b A B μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ B) : (a + μ * b) ^ 2 ≤ a ^ 2 + (2 * A * B + B ^ 2) * μ := by
  have hA := (abs_nonneg a).trans ha; have hB := (abs_nonneg b).trans hb
  have hab : 2 * a * b ≤ 2 * A * B := by
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (abs_nonneg _) (by positivity)
  have hb2 : b ^ 2 ≤ B ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hμ2 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right hμ0 hμ1
  have h1 := mul_le_mul_of_nonneg_right hab hμ0
  have h2 := mul_le_mul hb2 hμ2 (sq_nonneg _) (by positivity)
  linarith only [h1, h2, show (a + μ * b) ^ 2 = a ^ 2 + (2 * a * b) * μ + b ^ 2 * μ ^ 2 by ring]

private lemma sq_mu_mul_add_le {μ a b A B : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ B) :
    (μ * (a + μ * b)) ^ 2 ≤ μ ^ 2 * (a ^ 2 + (2 * A * B + B ^ 2) * μ) := by
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_add_mu_mul_le hμ0 hμ1 ha hb) (sq_nonneg _)

private lemma mul_lt_div_mul_add_one (x : ℝ) {k y μ : ℝ} (hx : 0 ≤ x) (hk : 0 < k)
    (hy : 0 < y) (hμ : μ ≤ y / (k * (x + 1))) : x * μ < y / k := by
  calc x * μ ≤ x * (y / (k * (x + 1))) := mul_le_mul_of_nonneg_left hμ hx
    _ < (x + 1) * (y / (k * (x + 1))) := by gcongr; linarith
    _ = y / k := by field_simp [hk.ne', show x + 1 ≠ 0 by linarith]

private lemma mul_lt_div_add_one (x : ℝ) {y μ : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hμ : μ ≤ y / (x + 1)) : x * μ < y := by
  simpa only [one_mul, div_one] using
    mul_lt_div_mul_add_one x hx one_pos hy (by simpa only [one_mul])

private lemma sin_switching_sq_le {D : Fin 3 → ℝ} (hD : IsEasyAxis D) {μ ωHat αHat ηHat ε tStar : ℝ}
    (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hε : 0 < ε) (hω_pos : 0 < ωHat)
    (hμ_eq : μ = muParam αHat ε)
    (htStar : tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat)
      (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat)) :
    let scale := ηHat * ε ^ 2; let s := scale⁻¹ * tStar - Real.pi / (μ * ωHat)
    let b := Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfRepaired D) - μ * ωHat
    |μ * ωHat * s| ≤ Real.arcsin b ∧ Real.arcsin b ≤ Real.pi / 6 ∧
      Real.sin (μ * ωHat * s) ^ 2 ≤ kfRepaired D := by
  intro scale s b
  have hμ_pos : 0 < μ := hμ_eq ▸ muParam_pos hαHat hε
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos hε)
  have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
    dsimp only [scale]; rw [hμ_eq, muParam_sq hαHat.le]; field_simp [hαHat.ne']
  obtain ⟨⟨hb_pos, hb_lt⟩, hb_min, hb_lt_sqrt⟩ := sqrt_mu_omega_kf_mem hD hμ_pos hω_pos
  have hs_abs : |μ * ωHat * s| ≤ Real.arcsin b := by
    have hts_eq : tSwitching μ αHat ηHat ωHat = scale * (Real.pi / (μ * ωHat)) := by
      rw [tSwitching_def, hscale_eq]; field_simp [hμ_pos.ne', hαHat.ne', hω_pos.ne']
    have hds_eq : deltaSwitching D μ αHat ηHat ωHat = scale * ((μ * ωHat)⁻¹ * Real.arcsin b) := by
      rw [deltaSwitching_def, hb_min, hscale_eq]
      change μ * (ηHat / (ωHat * αHat)) * Real.arcsin b = _
      field_simp [hμ_pos.ne', hαHat.ne', hω_pos.ne']
    have hdiff_t : |tStar - tSwitching μ αHat ηHat ωHat| ≤ deltaSwitching D μ αHat ηHat ωHat :=
      abs_sub_le_iff.mpr ⟨by linarith only [htStar.2], by linarith only [htStar.1]⟩
    have hid : μ * ωHat * s = (μ * ωHat * scale⁻¹) * (tStar - tSwitching μ αHat ηHat ωHat) := by
      dsimp only [s]; rw [hts_eq]; field_simp [hscale_pos.ne']
    rw [hid, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ μ * ωHat * scale⁻¹ * deltaSwitching D μ αHat ηHat ωHat :=
          mul_le_mul_of_nonneg_left hdiff_t (by positivity)
      _ = Real.arcsin b := by rw [hds_eq]; field_simp [hscale_pos.ne', hμ_pos.ne', hω_pos.ne']
  have harc_le : Real.arcsin b ≤ Real.pi / 6 := by
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    exact hhalf ▸ Real.arcsin_le_arcsin hb_lt.le
  have hsin_sq : Real.sin (μ * ωHat * s) ^ 2 ≤ kfRepaired D := by
    have hle_pi2 : |μ * ωHat * s| ≤ Real.pi / 2 :=
      hs_abs.trans (harc_le.trans (by linarith only [Real.pi_pos]))
    have hsin_abs : |Real.sin (μ * ωHat * s)| = Real.sin |μ * ωHat * s| := by
      rcases le_total 0 (μ * ωHat * s) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith only [Real.pi_pos, hle_pi2, le_abs_self (μ * ωHat * s)]))]
      · rw [abs_of_nonpos h, ← abs_neg (Real.sin _), ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
            (by linarith only [Real.pi_pos, hle_pi2, neg_le_abs (μ * ωHat * s)]))]
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos, abs_nonneg (μ * ωHat * s)])
      (Real.arcsin_le_pi_div_two b) hs_abs
    rw [Real.sin_arcsin (by linarith only [hb_pos]) (by linarith only [hb_lt])] at hmono
    calc Real.sin (μ * ωHat * s) ^ 2 = |Real.sin (μ * ωHat * s)| ^ 2 := (sq_abs _).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hsin_abs.trans_le hmono) 2
      _ ≤ Real.sqrt (kfRepaired D) ^ 2 := pow_le_pow_left₀ hb_pos.le hb_lt_sqrt.le 2
      _ = kfRepaired D := Real.sq_sqrt (kfRepaired_pos hD).le
  exact ⟨hs_abs, harc_le, hsin_sq⟩

private lemma switching_approx_energy_and_sign {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat ε tStar : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hε : 0 < ε)
    (hμ_mu0 : muParam αHat ε ≤
      repairedMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D))
    (htStar : tStar ∈
      Icc (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) -
            deltaSwitching D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))
          (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) +
            deltaSwitching D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))) :
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    let B := repairedQApproxBound ωHat EHat; let E := eBound EHat
    let μ := muParam αHat ε; let scale := ηHat * ε ^ 2; let τStar := scale⁻¹ * tStar
    let z_ap := repairedSixDApprox hHat D αHat ηHat ε 0 tStar
    potentialEnergy 0 D z_ap.1 ≤ dDiff D 1 0 / 8 + dDiff D 2 0 * (B + B ^ 2) * μ ∧
      (μ * B ≤ Real.pi / 6 → z_ap.1 0 ≤ -(1 / 4)) ∧
      (scale / 2) * ‖z_ap.2‖ ^ 2 ≤
        dDiff D 1 0 / (8 * xiParam D αHat ηHat ωHat) * (1 - Real.cos τStar) +
          (αHat / (2 * ηHat)) * (14 * ωHat * E + 13 * E ^ 2) * μ := by
  intro ωHat EHat B E μ scale τStar z_ap
  have hσ := rotSigma_ne_zero htrans.isHypOneNonDegenerate
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro := rotOmega_pos htrans.isHypOneNonDegenerate; have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  have hμ_pos := muParam_pos hαHat hε; have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hμ1 : μ ≤ 1 := by
    dsimp only [μ, ωHat, EHat] at hμ_mu0 ⊢; rw [repairedMuZero_def] at hμ_mu0
    exact hμ_mu0.trans (min_le_left _ _)
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos hε)
  have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
    dsimp only [scale, μ]; rw [muParam_sq hαHat.le]; field_simp [hαHat.ne']
  have hB := repairedQApproxBound_nonneg hω_pos.le EHat; have hE := eBound_nonneg EHat
  have he01 := eHatMatrix_zero_one_of_fst_eq_zero αHat ηHat htrans.1 D
  have he02 := eHatMatrix_zero_two_of_fst_eq_zero αHat ηHat htrans.1 D
  let θ_ap := repairedThetaApprox ωHat EHat 0 μ τStar
  let φ_ap := repairedPhiApprox ωHat EHat 0 μ τStar
  let θ'_ap := repairedThetaDerivApprox ωHat EHat 0 μ τStar
  let φ'_ap := repairedPhiDerivApprox ωHat EHat 0 μ τStar
  let ξ_ap := repairedXi ωHat EHat 0 μ τStar; let χ_ap := repairedChi ωHat EHat 0 μ τStar
  obtain ⟨-, -, hxi_eq, hchi_eq, hξ_bnd', hχ_bnd', hθ'_eq, hφ'_eq⟩ :=
    transverse_approx_params hω_pos EHat he01 he02 (by rwa [abs_of_pos hμ_pos]) τStar
  have hξ_bnd : |ξ_ap| ≤ B := by dsimp only [ξ_ap]; rwa [hxi_eq]
  have hχ_bnd : |χ_ap| ≤ B := by dsimp only [χ_ap]; rwa [hchi_eq]
  have hzap_fst_zero : z_ap.1 0 = Real.sin θ_ap * Real.cos φ_ap := by
    dsimp only [z_ap]; rw [repairedSixDApprox_def]
    change (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap)) 0 = _
    have hr0 := rotC_row_zero_of_fst_eq_zero htrans.1 hσ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, congrFun hr0 0, congrFun hr0 1,
      congrFun hr0 2]; simp [sphericalMap_zero_apply]
  have hzap_unit : ‖z_ap.1‖ = 1 := by
    dsimp only [z_ap]; rw [repairedSixDApprox_def]
    change ‖WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ_ap φ_ap))‖ = 1
    rw [norm_rotC_mulVec htrans.isHypOneNonDegenerate, norm_sphericalMap_unit]
  obtain ⟨hs_abs, harc_le, hsin_s_sq⟩ := sin_switching_sq_le hD hαHat hηHat hε hω_pos rfl htStar
  let s := τStar - Real.pi / (μ * ωHat)
  have hφ_eq : φ_ap = Real.pi + (μ * ωHat * s + μ * ξ_ap) := by
    dsimp only [φ_ap]; rw [repairedPhiApprox_def]; dsimp only [s, ξ_ap]
    field_simp [hμ_ne, hω_pos.ne']; ring
  have hpot : potentialEnergy 0 D z_ap.1 ≤ dDiff D 1 0 / 8 + dDiff D 2 0 * (B + B ^ 2) * μ := by
    have hnorm_sq : z_ap.1 0 ^ 2 + z_ap.1 1 ^ 2 + z_ap.1 2 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq z_ap.1
      rw [hzap_unit, one_pow, Fin.sum_univ_three] at h; linarith only [h]
    have hpot_le : potentialEnergy 0 D z_ap.1 ≤ (dDiff D 2 0 / 2) * (1 - z_ap.1 0 ^ 2) := by
      rw [zeroField_potentialEnergy_eq hzap_unit, dDiff_def]
      have h12 : (D 1 - D 0) * z_ap.1 1 ^ 2 ≤ (D 2 - D 0) * z_ap.1 1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hD.2]) (sq_nonneg _)
      have hsum : z_ap.1 1 ^ 2 + z_ap.1 2 ^ 2 = 1 - z_ap.1 0 ^ 2 := by linarith only [hnorm_sq]
      calc _ ≤ 1 / 2 * ((D 2 - D 0) * z_ap.1 1 ^ 2 + (D 2 - D 0) * z_ap.1 2 ^ 2) := by
            linarith only [h12]
        _ = (D 2 - D 0) / 2 * (1 - z_ap.1 0 ^ 2) := by rw [← mul_add (D 2 - D 0), hsum]; ring
    have hcos_θ_sq : Real.cos θ_ap ^ 2 ≤ B ^ 2 * μ := by
      have hcos_θ : |Real.cos θ_ap| ≤ μ * B := by
        dsimp only [θ_ap]; rw [repairedThetaApprox_def]
        rw [show Real.cos (Real.pi / 2 + μ * χ_ap) = -Real.sin (μ * χ_ap) by
          rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring, abs_neg]
        exact Real.abs_sin_le_abs.trans (by
          rw [abs_mul, abs_of_pos hμ_pos]; exact mul_le_mul_of_nonneg_left hχ_bnd hμ_pos.le)
      have h1 : Real.cos θ_ap ^ 2 ≤ μ ^ 2 * B ^ 2 := by
        rw [← sq_abs (Real.cos θ_ap), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcos_θ 2
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right hμ_pos.le hμ1) (sq_nonneg B)).trans_eq
        (mul_comm _ _))
    have hsin_φ_sq : Real.sin φ_ap ^ 2 ≤ kfRepaired D + (2 * B + B ^ 2) * μ := by
      have hsin_φ : |Real.sin φ_ap| ≤ |Real.sin (μ * ωHat * s)| + μ * B := by
        rw [hφ_eq, Real.sin_add, Real.sin_pi, Real.cos_pi, zero_mul, zero_add, neg_one_mul, abs_neg]
        have hsub := Real.abs_sin_sub_sin_le (μ * ωHat * s + μ * ξ_ap) (μ * ωHat * s)
        rw [show μ * ωHat * s + μ * ξ_ap - μ * ωHat * s = μ * ξ_ap by ring] at hsub
        have htri := abs_sub_abs_le_abs_sub (Real.sin (μ * ωHat * s + μ * ξ_ap))
          (Real.sin (μ * ωHat * s))
        have hμξ : |μ * ξ_ap| ≤ μ * B := by
          rw [abs_mul, abs_of_pos hμ_pos]; exact mul_le_mul_of_nonneg_left hξ_bnd hμ_pos.le
        linarith only [hsub, htri, hμξ]
      have h1 : Real.sin φ_ap ^ 2 ≤ (|Real.sin (μ * ωHat * s)| + μ * B) ^ 2 := by
        rw [← sq_abs (Real.sin φ_ap)]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_φ 2
      have hsq := sq_add_mu_mul_le hμ_pos.le hμ1
        (show |(|Real.sin (μ * ωHat * s)|)| ≤ 1 by rw [abs_abs]; exact Real.abs_sin_le_one _)
        (show |B| ≤ B by rw [abs_of_nonneg hB])
      rw [sq_abs] at hsq; linarith only [h1, hsq, hsin_s_sq]
    have h1m0 : 1 - z_ap.1 0 ^ 2 ≤ kfRepaired D + 2 * (B + B ^ 2) * μ := by
      rw [hzap_fst_zero]
      have htrig : 1 - (Real.sin θ_ap * Real.cos φ_ap) ^ 2 =
          Real.cos θ_ap ^ 2 + Real.sin θ_ap ^ 2 * Real.sin φ_ap ^ 2 := by
        linear_combination -(Real.sin_sq_add_cos_sq θ_ap) -
          Real.sin θ_ap ^ 2 * Real.sin_sq_add_cos_sq φ_ap
      have hs2 := mul_le_of_le_one_left (sq_nonneg (Real.sin φ_ap)) (show Real.sin θ_ap ^ 2 ≤ 1 by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
      linarith only [htrig, hs2, hcos_θ_sq, hsin_φ_sq]
    have hd2_pos := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 2)
    have hkf_eq : (dDiff D 2 0 / 2) * kfRepaired D = dDiff D 1 0 / 8 := by
      rw [kfRepaired_def]; field_simp [hd2_pos.ne']; ring
    calc _ ≤ (dDiff D 2 0 / 2) * (1 - z_ap.1 0 ^ 2) := hpot_le
      _ ≤ (dDiff D 2 0 / 2) * (kfRepaired D + 2 * (B + B ^ 2) * μ) :=
          mul_le_mul_of_nonneg_left h1m0 (by positivity)
      _ = dDiff D 1 0 / 8 + dDiff D 2 0 * (B + B ^ 2) * μ := by rw [mul_add, hkf_eq]; ring
  have hsign : μ * B ≤ Real.pi / 6 → z_ap.1 0 ≤ -(1 / 4) := fun hμB ↦ by
    have hsin_θ : 1 / 2 ≤ Real.sin θ_ap := by
      dsimp only [θ_ap]; rw [repairedThetaApprox_def]
      rw [show Real.sin (Real.pi / 2 + μ * χ_ap) = Real.cos (μ * χ_ap) by
        rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring]
      exact half_le_cos_of_abs_le_one (by
        rw [abs_mul, abs_of_pos hμ_pos]
        linarith only [mul_le_mul_of_nonneg_left hχ_bnd hμ_pos.le, hμB, Real.pi_lt_four])
    have harg : |μ * ωHat * s + μ * ξ_ap| ≤ Real.pi / 3 := by
      have hμξ : |μ * ξ_ap| ≤ μ * B := by
        rw [abs_mul, abs_of_pos hμ_pos]; exact mul_le_mul_of_nonneg_left hξ_bnd hμ_pos.le
      linarith only [abs_add_le (μ * ωHat * s) (μ * ξ_ap), hs_abs, harc_le, hμξ, hμB]
    have hcos_pos : 1 / 2 ≤ Real.cos (μ * ωHat * s + μ * ξ_ap) := by
      rw [← Real.cos_abs (μ * ωHat * s + μ * ξ_ap), ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) harg
    have hcos_φ : Real.cos φ_ap ≤ -(1 / 2) := by
      rw [hφ_eq, Real.cos_add, Real.cos_pi, Real.sin_pi]; linarith only [hcos_pos]
    rw [hzap_fst_zero]; nlinarith
  have hkin : (scale / 2) * ‖z_ap.2‖ ^ 2 ≤
      dDiff D 1 0 / (8 * xiParam D αHat ηHat ωHat) * (1 - Real.cos τStar) +
        (αHat / (2 * ηHat)) * (14 * ωHat * E + 13 * E ^ 2) * μ := by
    have hnorm_v : ‖z_ap.2‖ = scale⁻¹ * ‖sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap‖ := by
      dsimp only [z_ap]; rw [repairedSixDApprox_def]
      change ‖scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
        WithLp.ofLp (sphericalMapDeriv θ_ap θ'_ap φ_ap φ'_ap))‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos),
        norm_rotC_mulVec htrans.isHypOneNonDegenerate]
    have hnorm_sq_v : ‖z_ap.2‖ ^ 2 ≤ scale⁻¹ ^ 2 * (θ'_ap ^ 2 + φ'_ap ^ 2) := by
      rw [hnorm_v, mul_pow, norm_sq_sphericalMapDeriv]
      have hs2 := mul_le_of_le_one_left (sq_nonneg φ'_ap) (show Real.sin θ_ap ^ 2 ≤ 1 by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
      exact mul_le_mul_of_nonneg_left (by linarith only [hs2]) (sq_nonneg _)
    let ψStar := μ * ωHat * τStar
    obtain ⟨hsf1, hsf2⟩ := abs_slowForcing_le_trans (EHat := EHat) ψStar
    have ha1 : |-(ωHat * Real.sin τStar)| ≤ ωHat := by
      rw [abs_neg, abs_mul, abs_of_pos hω_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω_pos.le).trans_eq (mul_one _)
    have ha2 : |ωHat * (1 - Real.cos τStar)| ≤ 2 * ωHat := by
      rw [abs_mul, abs_of_pos hω_pos]
      have hc : |1 - Real.cos τStar| ≤ 2 := by
        have h := abs_sub (1 : ℝ) (Real.cos τStar); norm_num at h
        linarith only [h, Real.abs_cos_le_one τStar]
      exact (mul_le_mul_of_nonneg_left hc hω_pos.le).trans_eq (by ring)
    have hθ'_sq : θ'_ap ^ 2 ≤
        μ ^ 2 * (ωHat ^ 2 * Real.sin τStar ^ 2 + (6 * ωHat * E + 9 * E ^ 2) * μ) := by
      dsimp only [θ'_ap]; rw [hθ'_eq]
      exact (sq_mu_mul_add_le hμ_pos.le hμ1 ha1 hsf1).trans_eq (by ring)
    have hφ'_sq : φ'_ap ^ 2 ≤
        μ ^ 2 * (ωHat ^ 2 * (1 - Real.cos τStar) ^ 2 + (8 * ωHat * E + 4 * E ^ 2) * μ) := by
      dsimp only [φ'_ap]; rw [hφ'_eq]
      exact (sq_mu_mul_add_le hμ_pos.le hμ1 ha2
        (show |-slowForcing₂ EHat ψStar| ≤ 2 * E by rwa [abs_neg])).trans_eq (by ring)
    have htrig_sum : Real.sin τStar ^ 2 + (1 - Real.cos τStar) ^ 2 = 2 * (1 - Real.cos τStar) := by
      linear_combination Real.sin_sq_add_cos_sq τStar
    have hsum_sq : θ'_ap ^ 2 + φ'_ap ^ 2 ≤
        μ ^ 2 * (2 * ωHat ^ 2 * (1 - Real.cos τStar) + (14 * ωHat * E + 13 * E ^ 2) * μ) := by
      calc _ ≤ μ ^ 2 * (ωHat ^ 2 * (Real.sin τStar ^ 2 + (1 - Real.cos τStar) ^ 2) +
            (14 * ωHat * E + 13 * E ^ 2) * μ) := by linarith only [add_le_add hθ'_sq hφ'_sq]
        _ = _ := by rw [htrig_sum]; ring
    have hxi_id : αHat * ωHat ^ 2 / ηHat = dDiff D 1 0 / (8 * xiParam D αHat ηHat ωHat) := by
      have hd := (dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1)).ne'
      rw [xiParam_def]; field_simp [hαHat.ne', hηHat.ne', hω_pos.ne', hd]
    have hcoef_id : (scale / 2) * (scale⁻¹ ^ 2 * μ ^ 2) = αHat / (2 * ηHat) := by
      rw [hscale_eq]; field_simp [hαHat.ne', hηHat.ne', hμ_ne]
    calc _ ≤ (scale / 2) * (scale⁻¹ ^ 2 * (θ'_ap ^ 2 + φ'_ap ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_sq_v (by positivity)
      _ ≤ (scale / 2) * (scale⁻¹ ^ 2 * (μ ^ 2 * (2 * ωHat ^ 2 * (1 - Real.cos τStar) +
            (14 * ωHat * E + 13 * E ^ 2) * μ))) := by gcongr
      _ = ((scale / 2) * (scale⁻¹ ^ 2 * μ ^ 2)) * (2 * ωHat ^ 2 * (1 - Real.cos τStar) +
            (14 * ωHat * E + 13 * E ^ 2) * μ) := by ring
      _ = _ := by rw [hcoef_id, ← hxi_id]; ring
  exact ⟨hpot, hsign, hkin⟩

private lemma exists_illgSixD_eqPlus_sol (ha : EuclideanSpace ℝ (Fin 3))
    {hHat : EuclideanSpace ℝ (Fin 3)} (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0)
    (D : Fin 3 → ℝ) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η) :
    ∃ zBefore : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      zBefore 0 = eqPlus 0 ∧
      zBefore 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)), 0) ∧
      IsILLGSixDSol (fun _ ↦ ha) D α η zBefore ∧
      ∀ t ∈ Ici (0 : ℝ), zBefore t ∈ tangentSphere ∧
        freeEnergy ha D η (zBefore t) ≤ freeEnergy ha D η (eqPlus 0) ∧
        HasDerivAt zBefore (illgSixDRHS ha D α η (zBefore t)) t := by
  obtain ⟨zB, hzB0, hzB_prop, -⟩ :=
    existsUnique_globalForward_illgSixD ha D hα hη (eqPlus_mem_tangentSphere 0)
  have hzB_sol : IsILLGSixDSol (fun _ ↦ ha) D α η zB :=
    ⟨fun r hr ↦ (hzB_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzB_prop r hr).2.2.hasDerivWithinAt⟩
  have hzB0_sph : zB 0 =
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)), 0) := by
    rw [hzB0, rotC_mulVec_sphericalMap_eqPlus_of_fst_eq_zero h0 hσ, eqPlus_def, eqPoint_def]
  exact ⟨zB, hzB0, hzB0_sph, hzB_sol, hzB_prop⟩

private lemma exists_switchOff_eqPlus_before (ha : EuclideanSpace ℝ (Fin 3))
    {hHat : EuclideanSpace ℝ (Fin 3)} (h0 : hHat 0 = 0) (hσ : rotSigma hHat ≠ 0)
    (D : Fin 3 → ℝ) {α η tStar : ℝ} (hα : 0 ≤ α) (hη : 0 < η) (htStar : 0 ≤ tStar) :
    ∃ z zBefore : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      IsILLGSixDSol (switchOffField ha tStar) D α η z ∧ z 0 = eqPlus 0 ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ tangentSphere) ∧
      (∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 → EqOn δ z (Ici 0)) ∧
      zBefore 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)), 0) ∧
      IsILLGSixDSol (fun _ ↦ ha) D α η zBefore ∧ z tStar = zBefore tStar := by
  obtain ⟨z, hz_sol, hz0, hz_ts, hz_uniq⟩ :=
    existsUnique_switchOff_solution ha D hα hη htStar (eqPlus_mem_tangentSphere 0)
  obtain ⟨zB, hzB0, hzB0_sph, hzB_sol, -⟩ := exists_illgSixD_eqPlus_sol ha h0 hσ D hα hη
  exact ⟨z, zB, hz_sol, hz0, hz_ts, hz_uniq, hzB0_sph, hzB_sol,
    switchOff_solution_eq_const_before hz_sol hzB_sol (hz0.trans hzB0.symm) tStar ⟨htStar, le_rfl⟩⟩

private lemma thm_main_switching_core {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat cTarget eKinBound : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    (heKin : eKinBound + dDiff D 1 0 / 8 < cTarget) (hc_lt : cTarget < dDiff D 1 0 / 2) :
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D))
        (tildeMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D))),
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
        let μ := muParam αHat ε; let ωHat := omegaHat αHat ηHat hHat
        ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat)
            (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat),
          dDiff D 1 0 / (8 * xiParam D αHat ηHat ωHat) *
              (1 - Real.cos ((ηHat * ε ^ 2)⁻¹ * tStar)) ≤ eKinBound →
          ∃ z, z tStar ∈ basinMinus D η cTarget ∧
            IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0) := by
  let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
  have hσ := rotSigma_ne_zero htrans.isHypOneNonDegenerate
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro := rotOmega_pos htrans.isHypOneNonDegenerate; have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  let T : ℝ := 2 * Real.pi / ωHat
  obtain ⟨μStar₀, ⟨hμStar₀_pos, hμStar₀_le⟩, C₀, hC₀, hlong⟩ :=
    approximation_equat_illgSixD_long htrans.isHypOneNonDegenerate (D := D) (T := T) hαHat hηHat
      (div_pos (by linarith [Real.pi_pos]) hω_pos).le 0
  let B := repairedQApproxBound ωHat EHat; let E := eBound EHat
  have hB := repairedQApproxBound_nonneg hω_pos.le EHat; have hE := eBound_nonneg EHat
  have hd2 := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 2)
  let K_err : ℝ := C₀ + dDiff D 2 0 * (B + B ^ 2) +
    (αHat / (2 * ηHat)) * (14 * ωHat * E + 13 * E ^ 2)
  have hK_err : 0 ≤ K_err := by dsimp only [K_err]; positivity
  let gap : ℝ := cTarget - (eKinBound + dDiff D 1 0 / 8); have hgap : 0 < gap := sub_pos.mpr heKin
  let μStar : ℝ := min (min μStar₀ (tildeMuZero ωHat EHat))
    (min (Real.pi / (6 * (B + 1))) (min (1 / (8 * (C₀ + 1))) (gap / (K_err + 1))))
  have hμStar_pos : 0 < μStar := by
    have ht0 := tildeMuZero_pos hω_pos EHat; have hpi := Real.pi_pos
    exact lt_min (lt_min hμStar₀_pos ht0)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨μStar, ⟨hμStar_pos, le_min ((min_le_left _ _).trans ((min_le_left _ _).trans
    hμStar₀_le)) ((min_le_left _ _).trans (min_le_right _ _))⟩,
    fun ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ ↦ ?_⟩
  dsimp only; intro tStar htStar hkin_bd
  let μ := muParam αHat ε; have hε_pos := h1.1
  have hα_pos : 0 < α := by rw [h2.1]; positivity
  have hη_pos : 0 < η := by rw [h2.2]; positivity
  have hμ_star0 := hμ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_mu0 := hμ_star0.trans hμStar₀_le
  have hμ_B : μ * B ≤ Real.pi / 6 := by
    have h := (mul_lt_div_mul_add_one B hB (by norm_num) Real.pi_pos
      (hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    rwa [mul_comm] at h
  have hC₀μ_lt : C₀ * μ < 1 / 8 := mul_lt_div_mul_add_one C₀ hC₀ (by norm_num) one_pos
    (hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hKμ_lt : K_err * μ < gap := mul_lt_div_add_one K_err hK_err hgap
    (hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have htStar_pos : 0 < tStar :=
    lt_of_lt_of_le (tSwitching_sub_deltaSwitching_pos hD hμ_pos hαHat hηHat hω_pos) htStar.1
  let scale : ℝ := ηHat * ε ^ 2
  have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
    dsimp only [scale, μ]; rw [muParam_sq hαHat.le]; field_simp [hαHat.ne']
  have htStar_mem : tStar ∈ Icc 0 (scale * (T / μ)) := by
    refine ⟨htStar_pos.le, htStar.2.trans ?_⟩
    have hdl := deltaSwitching_lt_tSwitching_div_two hD hμ_pos hαHat hηHat hω_pos
    have hts_pos := tSwitching_pos hμ_pos hαHat hηHat hω_pos
    have h2T : 2 * tSwitching μ αHat ηHat ωHat = scale * (T / μ) := by
      rw [tSwitching_def, hscale_eq]; dsimp only [T]; field_simp [hμ_pos.ne', hαHat.ne', hω_pos.ne']
    linarith only [hdl, hts_pos, h2T]
  obtain ⟨z, zBefore, hz_sol, hz0, hz_ts, hz_uniq, hzB0_sph, hzB_sol, hz_eq_B⟩ :=
    exists_switchOff_eqPlus_before ha htrans.1 hσ D hα_pos.le hη_pos htStar_pos.le
  obtain ⟨hm_err, -, -, hfe_err⟩ :=
    hlong ha α η ε h1 h2 ⟨hμ_pos, hμ_star0⟩ zBefore hzB_sol hzB0_sph tStar htStar_mem
  let z_ap := repairedSixDApprox hHat D αHat ηHat ε 0 tStar
  obtain ⟨hpot_ap, hsign_ap, hkin_ap⟩ :=
    switching_approx_energy_and_sign hD htrans hαHat hηHat hε_pos hμ_mu0 htStar
  have hη_scale : η = scale := by rw [h2.2]; dsimp only [scale]; ring
  have hfe_z : freeEnergy 0 D η (z tStar) ≤ cTarget := by
    have hfe_ap : freeEnergy 0 D η z_ap =
        (scale / 2) * ‖z_ap.2‖ ^ 2 + potentialEnergy 0 D z_ap.1 := by rw [freeEnergy_def, hη_scale]
    have hfe_zB : freeEnergy 0 D η (zBefore tStar) ≤ freeEnergy 0 D η z_ap + C₀ * μ := by
      linarith only [(abs_sub_le_iff.mp hfe_err).1]
    have hkin_ap' : (scale / 2) * ‖z_ap.2‖ ^ 2 ≤
        eKinBound + (αHat / (2 * ηHat)) * (14 * ωHat * E + 13 * E ^ 2) * μ := by
      change (scale / 2) * ‖z_ap.2‖ ^ 2 ≤
        dDiff D 1 0 / (8 * xiParam D αHat ηHat ωHat) * (1 - Real.cos (scale⁻¹ * tStar)) +
          (αHat / (2 * ηHat)) * (14 * ωHat * E + 13 * E ^ 2) * μ at hkin_ap
      linarith only [hkin_ap, hkin_bd]
    have hpot_ap' : potentialEnergy 0 D z_ap.1 ≤
        dDiff D 1 0 / 8 + dDiff D 2 0 * (B + B ^ 2) * μ := hpot_ap
    calc freeEnergy 0 D η (z tStar) = freeEnergy 0 D η (zBefore tStar) := by rw [hz_eq_B]
      _ ≤ (eKinBound + dDiff D 1 0 / 8) + K_err * μ := by
          dsimp only [K_err]; linarith only [hfe_zB, hfe_ap, hkin_ap', hpot_ap']
      _ ≤ (eKinBound + dDiff D 1 0 / 8) + gap := by linarith only [hKμ_lt]
      _ = cTarget := by dsimp only [gap]; ring
  have hfst_neg : (z tStar).1 0 < 0 := by
    have hcomp : |(zBefore tStar).1 0 - z_ap.1 0| ≤ C₀ * μ ^ 2 := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        (PiLp.norm_apply_le ((zBefore tStar).1 - z_ap.1) 0).trans hm_err
    have hμ1 : μ ≤ 1 := hμ_mu0.trans (by rw [repairedMuZero_def]; exact min_le_left _ _)
    have hC₀μ2 : C₀ * μ ^ 2 ≤ C₀ * μ :=
      mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hμ_pos.le hμ1) hC₀
    have hzb_neg : (zBefore tStar).1 0 < 0 := by
      linarith only [hsign_ap hμ_B, (abs_le.mp hcomp).2, hC₀μ2, hC₀μ_lt]
    rwa [hz_eq_B]
  have hz_basin : z tStar ∈ basinMinus D η cTarget :=
    ⟨⟨hz_ts tStar (mem_Ici.mpr htStar_pos.le), hfe_z⟩, hfst_neg⟩
  obtain ⟨zAfter, hzA0, hzA_prop, -⟩ := existsUnique_globalForward_illgSixD 0 D
    hα_pos.le hη_pos (hz_ts tStar (mem_Ici.mpr htStar_pos.le))
  have hzA_sol : IsILLGSixDSol (fun _ ↦ 0) D α η zAfter :=
    ⟨fun r hr ↦ (hzA_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzA_prop r hr).2.2.hasDerivWithinAt⟩
  exact ⟨z, hz_basin, isSwitchingProcess_of_switchOff_tendsto htStar_pos.le hz_sol hz0 hzA_sol hzA0
    (tendsto_eqMinus_of_mem_basinMinus hD hα_pos hη_pos hc_lt hzA_sol (hzA0.symm ▸ hz_basin)),
    hz_uniq⟩

/-- **Main Switching Theorem, Case (i) (`Ξ ≥ 1`)** ( Part 2 (i)):
for sufficiently small `μ ∈ (0, min μ₀ tildeMuZero]`, any switch-off time
`tStar ∈ [T_sw - δ_sw, T_sw + δ_sw]` yields a unique switching process starting at `eqPlus 0`
and converging to `eqMinus 0`. -/
theorem thm_main_switching_case_i {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    (hxi : 1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat)) :
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
        let μ := muParam αHat ε
        ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat)
            (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat),
          ∃ z, IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0) := by
  have hd := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1)
  obtain ⟨μStar, hμStar, hcore⟩ := thm_main_switching_core hD htrans hαHat hηHat
    (cTarget := 7 / 16 * dDiff D 1 0) (eKinBound := dDiff D 1 0 / 4) (by linarith) (by linarith)
  refine ⟨μStar, hμStar, fun ha α η ε h1 h2 hμ ↦ ?_⟩; dsimp only; intro tStar htStar
  have hkin_bd : dDiff D 1 0 / (8 * xiParam D αHat ηHat (omegaHat αHat ηHat hHat)) *
      (1 - Real.cos ((ηHat * ε ^ 2)⁻¹ * tStar)) ≤ dDiff D 1 0 / 4 := by
    have hcos_le : 1 - Real.cos ((ηHat * ε ^ 2)⁻¹ * tStar) ≤ 2 := by
      linarith [Real.neg_one_le_cos ((ηHat * ε ^ 2)⁻¹ * tStar)]
    have hcos_nn : 0 ≤ 1 - Real.cos ((ηHat * ε ^ 2)⁻¹ * tStar) := by
      linarith [Real.cos_le_one ((ηHat * ε ^ 2)⁻¹ * tStar)]
    have h8 : 8 ≤ 8 * xiParam D αHat ηHat (omegaHat αHat ηHat hHat) := by linarith only [hxi]
    exact (mul_le_mul (div_le_div_of_nonneg_left hd.le (by positivity : (0 : ℝ) < 8) h8)
      hcos_le hcos_nn (by positivity)).trans_eq (by ring)
  obtain ⟨z, -, hsw, huniq⟩ := hcore ha α η ε h1 h2 hμ tStar htStar hkin_bd; exact ⟨z, hsw, huniq⟩

/-- **Main Switching Theorem, Case (ii) (`Ξ < 1`)** ( Part 2 (ii)):
for sufficiently small `μ ∈ (0, min μ₀ tildeMuZero]`, whenever `ω̂ = 1 / (2 μ n)` with `n > 0`
and `tStar ∈ [T_sw - δ_sw^*, T_sw + δ_sw^*]`, the unique switched trajectory enters
`attractivityMinus D η` at `tStar` and undergoes a switching process. -/
theorem thm_main_switching_case_ii {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    (hxi : xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1) :
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
        let μ := muParam αHat ε
        ∀ n : ℕ, 0 < n → ωHat = 1 / (2 * μ * n) →
          ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitchingStar D μ αHat ηHat ωHat)
              (tSwitching μ αHat ηHat ωHat + deltaSwitchingStar D μ αHat ηHat ωHat),
            ∃ z, z tStar ∈ attractivityMinus D η ∧
              IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0) := by
  have hd := dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1)
  have hω_pos : 0 < omegaHat αHat ηHat hHat := by
    rw [omegaHat_def]; have hro := rotOmega_pos htrans.isHypOneNonDegenerate
    have hsa := Real.sqrt_pos.mpr hαHat; positivity
  have hξ_pos := xiParam_pos hD hαHat hηHat hω_pos
  obtain ⟨μStar, hμStar, hcore⟩ := thm_main_switching_core hD htrans hαHat hηHat
    (cTarget := dDiff D 1 0 / 3) (eKinBound := dDiff D 1 0 / 8) (by linarith) (by linarith)
  refine ⟨μStar, hμStar, fun ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ ↦ ?_⟩
  dsimp only; intro n hn hωn tStar htStar; let μ := muParam αHat ε
  have hδ_le : deltaSwitchingStar D μ αHat ηHat (omegaHat αHat ηHat hHat) ≤
      deltaSwitching D μ αHat ηHat (omegaHat αHat ηHat hHat) := by
    rw [deltaSwitchingStar_def]; exact min_le_left _ _
  have htStar_wide : tStar ∈
      Icc (tSwitching μ αHat ηHat (omegaHat αHat ηHat hHat) -
            deltaSwitching D μ αHat ηHat (omegaHat αHat ηHat hHat))
          (tSwitching μ αHat ηHat (omegaHat αHat ηHat hHat) +
            deltaSwitching D μ αHat ηHat (omegaHat αHat ηHat hHat)) :=
    ⟨by linarith only [htStar.1, hδ_le], by linarith only [htStar.2, hδ_le]⟩
  let scale : ℝ := ηHat * ε ^ 2
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos h1.1)
  have hscale_eq : scale = (ηHat / αHat) * μ ^ 2 := by
    dsimp only [scale, μ]; rw [muParam_sq hαHat.le]; field_simp [hαHat.ne']
  let ξ := xiParam D αHat ηHat (omegaHat αHat ηHat hHat)
  let s := scale⁻¹ * tStar - 2 * (n : ℝ) * Real.pi
  have hts_eq : tSwitching μ αHat ηHat (omegaHat αHat ηHat hHat) =
      scale * (2 * (n : ℝ) * Real.pi) := by
    rw [tSwitching_def, hscale_eq, hωn]; dsimp only [μ]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hμ_pos.ne', hαHat.ne', hn_ne]
  have hs_abs : |s| ≤ Real.arccos (1 - ξ) := by
    have hdiff : |tStar - tSwitching μ αHat ηHat (omegaHat αHat ηHat hHat)| ≤
        deltaSwitchingStar D μ αHat ηHat (omegaHat αHat ηHat hHat) :=
      abs_sub_le_iff.mpr ⟨by linarith only [htStar.2], by linarith only [htStar.1]⟩
    have hδ_arc : deltaSwitchingStar D μ αHat ηHat (omegaHat αHat ηHat hHat) ≤
        scale * Real.arccos (1 - ξ) := by
      rw [deltaSwitchingStar_def, hscale_eq]; exact (min_le_right _ _).trans_eq (by ring)
    have hs_eq : s = scale⁻¹ * (tStar - tSwitching μ αHat ηHat (omegaHat αHat ηHat hHat)) := by
      dsimp only [s]; rw [hts_eq]; field_simp [hscale_pos.ne']
    rw [hs_eq, abs_mul, abs_of_pos (inv_pos.mpr hscale_pos)]
    calc _ ≤ scale⁻¹ * (scale * Real.arccos (1 - ξ)) :=
          mul_le_mul_of_nonneg_left (hdiff.trans hδ_arc) (inv_pos.mpr hscale_pos).le
      _ = Real.arccos (1 - ξ) := by field_simp [hscale_pos.ne']
  have hcos_ge : 1 - ξ ≤ Real.cos (scale⁻¹ * tStar) := by
    rw [show scale⁻¹ * tStar = s + (n : ℝ) * (2 * Real.pi) by dsimp only [s]; ring,
      Real.cos_add_nat_mul_two_pi, ← Real.cos_abs s]
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (Real.arccos_le_pi _) hs_abs
    rwa [Real.cos_arccos (by linarith) (by linarith)] at hle
  have hkin_bd : dDiff D 1 0 / (8 * ξ) * (1 - Real.cos ((ηHat * ε ^ 2)⁻¹ * tStar)) ≤
      dDiff D 1 0 / 8 := by
    have h1mc_le : 1 - Real.cos (scale⁻¹ * tStar) ≤ ξ := by linarith only [hcos_ge]
    have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
    exact (mul_le_mul_of_nonneg_left h1mc_le (by positivity)).trans_eq (by field_simp [hξ_ne])
  obtain ⟨z, hz_basin, hsw, huniq⟩ := hcore ha α η ε h1 h2 ⟨hμ_pos, hμ_le⟩ tStar htStar_wide hkin_bd
  have hε := h1.1; have hη_pos : 0 < η := by rw [h2.2]; positivity
  rw [← attractivityMinus_eq_basinMinus hD hη_pos.le] at hz_basin; exact ⟨z, hz_basin, hsw, huniq⟩

/-- **Main Switching Theorem ( Part 2, combined)**:
under `IsEasyAxis D`, `IsHypTransverse hHat`, `0 < αHat`, `0 < ηHat`, for sufficiently small
`μ ∈ (0, min μ₀ tildeMuZero]`, both Case (i) (`Ξ ≥ 1`) and Case (ii) (`Ξ < 1`,
`ω̂ = 1 / (2 μ n)`) yield a unique switching process starting at `eqPlus 0`. -/
theorem thm_main_switching {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) :
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    let Ξ := xiParam D αHat ηHat ωHat
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
      (1 ≤ Ξ → ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
        let μ := muParam αHat ε
        ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat)
            (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat),
          ∃ z, IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0)) ∧
      (Ξ < 1 → ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
        let μ := muParam αHat ε
        ∀ n : ℕ, 0 < n → ωHat = 1 / (2 * μ * n) →
          ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitchingStar D μ αHat ηHat ωHat)
              (tSwitching μ αHat ηHat ωHat + deltaSwitchingStar D μ αHat ηHat ωHat),
            ∃ z, z tStar ∈ attractivityMinus D η ∧
              IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0)) := by
  intro ωHat EHat Ξ
  by_cases hxi : 1 ≤ Ξ
  · obtain ⟨μStar, hμStar, hcase⟩ := thm_main_switching_case_i hD htrans hαHat hηHat hxi
    exact ⟨μStar, hμStar, fun _ ↦ hcase, fun hlt ↦ (not_lt_of_ge hxi hlt).elim⟩
  · obtain ⟨μStar, hμStar, hcase⟩ :=
      thm_main_switching_case_ii hD htrans hαHat hηHat (lt_of_not_ge hxi)
    exact ⟨μStar, hμStar, fun hge ↦ (hxi hge).elim, fun _ ↦ hcase⟩

end MainSwitchingTheorem

end Dynamics.InertialLLG

