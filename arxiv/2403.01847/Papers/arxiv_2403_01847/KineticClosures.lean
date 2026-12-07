module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_01847.PhaseTransition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cipolla Kinetic Onsager Closure and Nagayama Condensation Coefficient (`arxiv-2403.01847`)

Lean 4 formalization of the Cipolla kinetic-theory Onsager coefficients and the Nagayama
free-volume condensation coefficient from Section 2.2 of Pascal Mossier, Steven Jöns, Simone
Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical Simulation of Phase Transition with
the Hyperbolic Godunov-Peshkov-Romenski Model* (`arXiv:2403.01847v1`).

## Main declarations

- **Cipolla kinetic closure**:
  `cipollaK1`, `cipollaK2`, `cipollaK3`, `cipollaDet`, `cipollaK1_pos_of_half_le`,
  `cipollaDet_pos_of_half_le`, printed formulas `printedCipollaLmm`, `printedCipollaLme`,
  `printedCipollaLee` with Second-Law counterexamples `printedCipollaLmm_neg`,
  `printedCipollaLee_neg`, `printedCipolla_entropy_neg_counterexample`, and repaired coefficients
  `cipollaLmm`, `cipollaLme`, `cipollaLee` with determinant positivity `cipollaOnsager_det_pos`
  and strict Second-Law positivity `cipollaOnsager_entropy_pos`.
- **Nagayama condensation coefficient**:
  `freeVolume`, `freeVolume_pos_and_lt`, `printedNagayamaSigmaC`, `nagayamaSigmaC`,
  `half_exp_one_le_printedNagayamaSigmaC`, `one_lt_printedNagayamaSigmaC`, and
  `nagayamaSigmaC_mem_Ioo`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 2.2 (lines 328–356): Cipolla kinetic closure and Nagayama
condensation coefficient.

## Formalization Notes

1. **Cipolla Onsager coefficients (Eqs. (21)–(23), lines 331–334)**: The printed formulas
   carry negative numerators `-k_2, -k_3, -k_1` (yielding `L_{mm} < 0`, `L_{ee} < 0`, and strictly
   negative entropy production `\chi^\Gamma < 0` on temperature jumps) and omit the ideal gas
   constant `R` inside `\sqrt{2 T_l}` in `L_{me}` and `L_{ee}`. Flipping to `+k_2, +k_3, +k_1` and
   `\sqrt{2 R T_l}` restores dimensional consistency and strict Second-Law positivity whenever
   `\rho_v R T_l \le p_s`.
2. **Nagayama condensation coefficient (Eq. (27), line 345)**: The printed exponent
   uses `\sqrt[3]{\nu_l/\nu_v} - 1 < 0` for `0 < \nu_l < \nu_v`, making the exponential argument
   positive and forcing `\sigma_c \ge e/2 > 1` for every subcritical liquid–vapor state. Replacing
   `\nu_l/\nu_v` in the exponent denominator by `\nu_v/\nu_l` yields `\sigma_c \in (0, 1)`.
-/

public section

namespace Papers.arxiv_2403_01847

/-! ### Section 2.2: Cipolla Kinetic Closure & Discrepancy Counterexample -/

/-- Cipolla kinetic-theory coefficient $k_1(\sigma_c) = \frac{9}{8}\sqrt{\pi}
\left(\frac{1}{2} + \frac{16}{9\pi}\right) - \sqrt{\pi} \frac{1 - \sigma_c}{\sigma_c}$. -/
@[expose]
noncomputable def cipollaK1 (σc : ℝ) : ℝ :=
  (9 / 8) * Real.sqrt Real.pi * (1 / 2 + 16 / (9 * Real.pi)) -
    Real.sqrt Real.pi * ((1 - σc) / σc)

/-- Definitional equality for `cipollaK1`. -/
theorem cipollaK1_def (σc : ℝ) :
    cipollaK1 σc = (9 / 8) * Real.sqrt Real.pi * (1 / 2 + 16 / (9 * Real.pi)) -
      Real.sqrt Real.pi * ((1 - σc) / σc) := rfl

/-- Cipolla kinetic-theory coefficient $k_2 = \frac{1}{2}\sqrt{\pi}
\left(\frac{1}{2} + \frac{52}{25\pi}\right)$. -/
@[expose]
noncomputable def cipollaK2 : ℝ :=
  (1 / 2) * Real.sqrt Real.pi * (1 / 2 + 52 / (25 * Real.pi))

/-- Definitional equality for `cipollaK2`. -/
theorem cipollaK2_def :
    cipollaK2 = (1 / 2) * Real.sqrt Real.pi * (1 / 2 + 52 / (25 * Real.pi)) := rfl

/-- Cipolla kinetic-theory coefficient $k_3 = \frac{1}{4}\sqrt{\pi}
\left(\frac{1}{2} + \frac{8}{5\pi}\right)$. -/
@[expose]
noncomputable def cipollaK3 : ℝ :=
  (1 / 4) * Real.sqrt Real.pi * (1 / 2 + 8 / (5 * Real.pi))

/-- Definitional equality for `cipollaK3`. -/
theorem cipollaK3_def :
    cipollaK3 = (1 / 4) * Real.sqrt Real.pi * (1 / 2 + 8 / (5 * Real.pi)) := rfl

/-- Determinant $k_1(\sigma_c) k_2 - k_3^2$ of the Cipolla kinetic matrix. -/
@[expose]
noncomputable def cipollaDet (σc : ℝ) : ℝ := cipollaK1 σc * cipollaK2 - cipollaK3 ^ 2

/-- Definitional equality for `cipollaDet`. -/
theorem cipollaDet_def (σc : ℝ) : cipollaDet σc = cipollaK1 σc * cipollaK2 - cipollaK3 ^ 2 := rfl

/-- Positivity of `cipollaK2`. -/
theorem cipollaK2_pos : 0 < cipollaK2 := by
  rw [cipollaK2_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Positivity of `cipollaK3`. -/
theorem cipollaK3_pos : 0 < cipollaK3 := by
  rw [cipollaK3_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private theorem cipollaK1_half_le (σc : ℝ) (hσc : 1 / 2 ≤ σc) :
    cipollaK1 (1 / 2) ≤ cipollaK1 σc := by
  rw [cipollaK1_def, cipollaK1_def]
  have hσc_pos : 0 < σc := by linarith
  have hratio : (1 - σc) / σc ≤ (1 - 1 / 2) / (1 / 2) := by
    have h1 : (1 - 1 / 2) / (1 / 2) = (1 : ℝ) := by norm_num
    have h2 : (1 - σc) / σc = 1 / σc - 1 := by field_simp
    have h3 : 1 / σc ≤ 2 := by
      rw [div_le_iff₀ hσc_pos]
      linarith
    linarith
  have hsqrt : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  nlinarith

/-- Positivity of `cipollaK1` for all condensation coefficients $\sigma_c \ge \frac{1}{2}$. -/
theorem cipollaK1_pos_of_half_le {σc : ℝ} (hσc : 1 / 2 ≤ σc) : 0 < cipollaK1 σc := by
  refine lt_of_lt_of_le ?_ (cipollaK1_half_le σc hσc)
  rw [cipollaK1_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hfactor : 0 < (9 / 8) * (1 / 2 + 16 / (9 * Real.pi)) - (1 - 1 / 2) / (1 / 2) := by
    have hinv : 2 / 3.15 < 2 / Real.pi := by
      exact div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
    have hid : (9 / 8) * (1 / 2 + 16 / (9 * Real.pi)) - (1 - 1 / 2) / (1 / 2) =
        2 / Real.pi - 7 / 16 := by
      field_simp; ring
    rw [hid]
    linarith
  calc
    0 < Real.sqrt Real.pi *
          ((9 / 8) * (1 / 2 + 16 / (9 * Real.pi)) - (1 - 1 / 2) / (1 / 2)) :=
        mul_pos hsqrt_pos hfactor
    _ = (9 / 8) * Real.sqrt Real.pi * (1 / 2 + 16 / (9 * Real.pi)) -
          Real.sqrt Real.pi * ((1 - 1 / 2) / (1 / 2)) := by ring

/-- Positivity of `cipollaDet` for all condensation coefficients $\sigma_c \ge \frac{1}{2}$. -/
theorem cipollaDet_pos_of_half_le {σc : ℝ} (hσc : 1 / 2 ≤ σc) : 0 < cipollaDet σc := by
  have hk1_le : cipollaK1 (1 / 2) ≤ cipollaK1 σc := cipollaK1_half_le σc hσc
  have hk2_pos : 0 < cipollaK2 := cipollaK2_pos
  have hdet_le : cipollaDet (1 / 2) ≤ cipollaDet σc := by
    simp only [cipollaDet_def]
    nlinarith
  refine lt_of_lt_of_le ?_ hdet_le
  rw [cipollaDet_def, cipollaK1_def, cipollaK2_def, cipollaK3_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
  have hfactor :
      0 < (2 / Real.pi - 7 / 16) * (1 / 4 + 26 / (25 * Real.pi)) -
        (1 / 8 + 2 / (5 * Real.pi)) ^ 2 := by
    have hpoly :
        (2 / Real.pi - 7 / 16) * (1 / 4 + 26 / (25 * Real.pi)) -
            (1 / 8 + 2 / (5 * Real.pi)) ^ 2 =
          (384 * (1 / Real.pi) ^ 2 - 11 * (1 / Real.pi) - 25) / 200 := by
      field_simp; ring
    rw [hpoly]
    have hu : (2 : ℝ) / 7 < 1 / Real.pi := by
      rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
      linarith
    have hquad : 0 < 384 * (1 / Real.pi) ^ 2 - 11 * (1 / Real.pi) - 25 := by nlinarith
    linarith
  have hid :
      ((9 / 8) * Real.sqrt Real.pi * (1 / 2 + 16 / (9 * Real.pi)) -
          Real.sqrt Real.pi * ((1 - 1 / 2) / (1 / 2))) *
          ((1 / 2) * Real.sqrt Real.pi * (1 / 2 + 52 / (25 * Real.pi))) -
        ((1 / 4) * Real.sqrt Real.pi * (1 / 2 + 8 / (5 * Real.pi))) ^ 2 =
      Real.pi * ((2 / Real.pi - 7 / 16) * (1 / 4 + 26 / (25 * Real.pi)) -
        (1 / 8 + 2 / (5 * Real.pi)) ^ 2) := by
    calc
      ((9 / 8) * Real.sqrt Real.pi * (1 / 2 + 16 / (9 * Real.pi)) -
          Real.sqrt Real.pi * ((1 - 1 / 2) / (1 / 2))) *
          ((1 / 2) * Real.sqrt Real.pi * (1 / 2 + 52 / (25 * Real.pi))) -
        ((1 / 4) * Real.sqrt Real.pi * (1 / 2 + 8 / (5 * Real.pi))) ^ 2
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
              ((2 / Real.pi - 7 / 16) * (1 / 4 + 26 / (25 * Real.pi)) -
                (1 / 8 + 2 / (5 * Real.pi)) ^ 2) := by
            field_simp; ring
      _ = Real.pi * ((2 / Real.pi - 7 / 16) * (1 / 4 + 26 / (25 * Real.pi)) -
            (1 / 8 + 2 / (5 * Real.pi)) ^ 2) := by rw [hsq]
  rw [hid]
  exact mul_pos hpi_pos hfactor

/-- Literal printed formula for Cipolla Onsager coefficient $L_{mm}$ carrying the
erroneous negative numerator $-k_2$. -/
@[expose]
noncomputable def printedCipollaLmm (σc ρV TL R : ℝ) : ℝ :=
  (-cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R)

/-- Definitional equality for `printedCipollaLmm`. -/
theorem printedCipollaLmm_def (σc ρV TL R : ℝ) :
    printedCipollaLmm σc ρV TL R = (-cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R) :=
  rfl

/-- Literal printed formula for Cipolla Onsager cross-coefficient $L_{me} = L_{em}$ carrying the
erroneous negative numerator $-k_3$ and omitting $R$ inside $\sqrt{2 T_l}$. -/
@[expose]
noncomputable def printedCipollaLme (σc ρV TL : ℝ) : ℝ :=
  (-cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * TL)

/-- Definitional equality for `printedCipollaLme`. -/
theorem printedCipollaLme_def (σc ρV TL : ℝ) :
    printedCipollaLme σc ρV TL = (-cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * TL) :=
  rfl

/-- Literal printed formula for Cipolla Onsager coefficient $L_{ee}$ carrying the
erroneous negative numerator $-k_1$ and omitting $R$ inside $\sqrt{2 T_l}$. -/
@[expose]
noncomputable def printedCipollaLee (σc ps TL : ℝ) : ℝ :=
  (-cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * TL)

/-- Definitional equality for `printedCipollaLee`. -/
theorem printedCipollaLee_def (σc ps TL : ℝ) :
    printedCipollaLee σc ps TL = (-cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * TL) :=
  rfl

/-- The literal printed `printedCipollaLmm` is strictly negative throughout the physical regime
$\sigma_c \ge \frac{1}{2}$, $\rho_v > 0$, $T_l > 0$, $R > 0$. -/
theorem printedCipollaLmm_neg {σc ρV TL R : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hR : 0 < R) :
    printedCipollaLmm σc ρV TL R < 0 := by
  rw [printedCipollaLmm_def]
  have hk2 : 0 < cipollaK2 := cipollaK2_pos
  have hdet : 0 < cipollaDet σc := cipollaDet_pos_of_half_le hσc
  have hsqrt : 0 < Real.sqrt (2 * TL / R) := Real.sqrt_pos.mpr (by positivity)
  have hcoeff : -cipollaK2 / cipollaDet σc < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hk2) hdet
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff hρV) hsqrt

/-- The literal printed `printedCipollaLee` is strictly negative throughout the physical regime
$\sigma_c \ge \frac{1}{2}$, $p_s > 0$, $T_l > 0$. -/
theorem printedCipollaLee_neg {σc ps TL : ℝ}
    (hσc : 1 / 2 ≤ σc) (hps : 0 < ps) (hTL : 0 < TL) :
    printedCipollaLee σc ps TL < 0 := by
  rw [printedCipollaLee_def]
  have hk1 : 0 < cipollaK1 σc := cipollaK1_pos_of_half_le hσc
  have hdet : 0 < cipollaDet σc := cipollaDet_pos_of_half_le hσc
  have hsqrt : 0 < Real.sqrt (2 * TL) := Real.sqrt_pos.mpr (by positivity)
  have hcoeff : -cipollaK1 σc / cipollaDet σc < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hk1) hdet
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff hps) hTL) hsqrt

/-- Counterexample demonstrating that the literal printed Cipolla Onsager coefficients produce
strictly negative interfacial entropy $\chi^\Gamma < 0$ for genuine physical states with
$T_l > T_v > 0$ and zero mass-transfer force $X_m = 0$, violating the Second Law
$\chi^\Gamma \ge 0$. -/
theorem printedCipolla_entropy_neg_counterexample
    {σc ρV ps TL TV R hL hV χL qL : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hTV : 0 < TV) (hTVL : TV < TL)
    (hps : 0 < ps) (hR : 0 < R)
    (hqL : qL = onsagerHeatFlux (printedCipollaLme σc ρV TL) (printedCipollaLee σc ps TL)
      0 (heatThermoForce TL TV) +
      onsagerMassFlux (printedCipollaLmm σc ρV TL R) (printedCipollaLme σc ρV TL)
        0 (heatThermoForce TL TV) * (hV - hL)) :
    let Xm : ℝ := 0
    let Xe := heatThermoForce TL TV
    let Lmm := printedCipollaLmm σc ρV TL R
    let Lme := printedCipollaLme σc ρV TL
    let Lee := printedCipollaLee σc ps TL
    let mDot := onsagerMassFlux Lmm Lme Xm Xe
    let qV := onsagerHeatFlux Lme Lee Xm Xe
    let χV := χL + (hV - hL) / TL
    let gL := hL - TL * χL
    let gV := hV - TV * χV
    Lmm < 0 ∧
      massThermoForce gL gV hV TL TV = 0 ∧
      rewrittenEntropyProd mDot qV gL gV hV TL TV < 0 ∧
      interfaceEntropyProd mDot χL χV qL qV TL TV < 0 := by
  dsimp only
  have hLmm_neg : printedCipollaLmm σc ρV TL R < 0 := printedCipollaLmm_neg hσc hρV hTL hR
  have hforce : massThermoForce (hL - TL * χL) (hV - TV * (χL + (hV - hL) / TL)) hV TL TV = 0 := by
    rw [massThermoForce_def]
    field_simp [hTL.ne', hTV.ne']
    ring
  have hXe_pos : 0 < heatThermoForce TL TV := by
    rw [heatThermoForce_def, sub_pos]
    exact one_div_lt_one_div_of_lt hTV hTVL
  have hLee_neg : printedCipollaLee σc ps TL < 0 := printedCipollaLee_neg hσc hps hTL
  have hrew :
      rewrittenEntropyProd
        (onsagerMassFlux (printedCipollaLmm σc ρV TL R) (printedCipollaLme σc ρV TL)
          0 (heatThermoForce TL TV))
        (onsagerHeatFlux (printedCipollaLme σc ρV TL) (printedCipollaLee σc ps TL)
          0 (heatThermoForce TL TV))
        (hL - TL * χL) (hV - TV * (χL + (hV - hL) / TL)) hV TL TV < 0 := by
    rw [rewrittenEntropyProd_def, hforce, mul_zero, zero_add, onsagerHeatFlux_def, mul_zero,
      zero_add]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hLee_neg hXe_pos) hXe_pos
  have hint :
      interfaceEntropyProd
        (onsagerMassFlux (printedCipollaLmm σc ρV TL R) (printedCipollaLme σc ρV TL)
          0 (heatThermoForce TL TV))
        χL (χL + (hV - hL) / TL) qL
        (onsagerHeatFlux (printedCipollaLme σc ρV TL) (printedCipollaLee σc ps TL)
          0 (heatThermoForce TL TV))
        TL TV =
      rewrittenEntropyProd
        (onsagerMassFlux (printedCipollaLmm σc ρV TL R) (printedCipollaLme σc ρV TL)
          0 (heatThermoForce TL TV))
        (onsagerHeatFlux (printedCipollaLme σc ρV TL) (printedCipollaLee σc ps TL)
          0 (heatThermoForce TL TV))
        (hL - TL * χL) (hV - TV * (χL + (hV - hL) / TL)) hV TL TV := by
    refine interfaceEntropyProd_eq_rewrittenEntropyProd_of_enthalpyBalance
      rfl rfl hTL.ne' hTV.ne' ?_
    linarith [hqL]
  exact ⟨hLmm_neg, hforce, hrew, hint.symm ▸ hrew⟩

/-- Repaired Cipolla Onsager coefficient $L_{mm} = \frac{k_2}{k_1 k_2 - k_3^2} \rho_v
\sqrt{\frac{2 T_l}{R}}$. -/
@[expose]
noncomputable def cipollaLmm (σc ρV TL R : ℝ) : ℝ :=
  (cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R)

/-- Definitional equality for `cipollaLmm`. -/
theorem cipollaLmm_def (σc ρV TL R : ℝ) :
    cipollaLmm σc ρV TL R = (cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R) := rfl

/-- Repaired Cipolla Onsager cross-coefficient $L_{me} = L_{em} = \frac{k_3}{k_1 k_2 - k_3^2}
\rho_v T_l \sqrt{2 R T_l}$. -/
@[expose]
noncomputable def cipollaLme (σc ρV TL R : ℝ) : ℝ :=
  (cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * R * TL)

/-- Definitional equality for `cipollaLme`. -/
theorem cipollaLme_def (σc ρV TL R : ℝ) :
    cipollaLme σc ρV TL R = (cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * R * TL) := rfl

/-- Repaired Cipolla Onsager coefficient $L_{ee} = \frac{k_1}{k_1 k_2 - k_3^2} p_s(T_l) T_l
\sqrt{2 R T_l}$. -/
@[expose]
noncomputable def cipollaLee (σc ps TL R : ℝ) : ℝ :=
  (cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * R * TL)

/-- Definitional equality for `cipollaLee`. -/
theorem cipollaLee_def (σc ps TL R : ℝ) :
    cipollaLee σc ps TL R = (cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * R * TL) := rfl

/-- Positivity of the repaired Cipolla coefficient `cipollaLmm`. -/
theorem cipollaLmm_pos {σc ρV TL R : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hR : 0 < R) :
    0 < cipollaLmm σc ρV TL R := by
  rw [cipollaLmm_def]
  have hk2 : 0 < cipollaK2 := cipollaK2_pos
  have hdet : 0 < cipollaDet σc := cipollaDet_pos_of_half_le hσc
  have hsqrt : 0 < Real.sqrt (2 * TL / R) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Positivity of the repaired Cipolla coefficient `cipollaLee`. -/
theorem cipollaLee_pos {σc ps TL R : ℝ}
    (hσc : 1 / 2 ≤ σc) (hps : 0 < ps) (hTL : 0 < TL) (hR : 0 < R) :
    0 < cipollaLee σc ps TL R := by
  rw [cipollaLee_def]
  have hk1 : 0 < cipollaK1 σc := cipollaK1_pos_of_half_le hσc
  have hdet : 0 < cipollaDet σc := cipollaDet_pos_of_half_le hσc
  have hsqrt : 0 < Real.sqrt (2 * R * TL) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Strict positivity of the repaired Cipolla Onsager determinant $L_{me}^2 < L_{mm} L_{ee}$
whenever $\sigma_c \ge \frac{1}{2}$, $\rho_v, T_l, R > 0$, and $\rho_v R T_l \le p_s$. -/
theorem cipollaOnsager_det_pos {σc ρV ps TL R : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hR : 0 < R)
    (hsat : ρV * R * TL ≤ ps) :
    cipollaLme σc ρV TL R ^ 2 < cipollaLmm σc ρV TL R * cipollaLee σc ps TL R := by
  rw [cipollaLmm_def, cipollaLme_def, cipollaLee_def]
  have hdet_pos : 0 < cipollaDet σc := cipollaDet_pos_of_half_le hσc
  have hk3_pos : 0 < cipollaK3 := cipollaK3_pos
  have hsqrt_prod : Real.sqrt (2 * TL / R) * Real.sqrt (2 * R * TL) = 2 * TL := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (2 * TL / R) * (2 * R * TL) = (2 * TL) ^ 2 := by field_simp
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hsqrt_sq : Real.sqrt (2 * R * TL) ^ 2 = 2 * R * TL := Real.sq_sqrt (by positivity)
  have hlhs : ((cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * R * TL)) ^ 2 =
      (2 * ρV * TL ^ 2 / cipollaDet σc ^ 2) * (cipollaK3 ^ 2 * (ρV * R * TL)) := by
    calc
      ((cipollaK3 / cipollaDet σc) * ρV * TL * Real.sqrt (2 * R * TL)) ^ 2
          = ((cipollaK3 / cipollaDet σc) * ρV * TL) ^ 2 * Real.sqrt (2 * R * TL) ^ 2 := by ring
      _ = ((cipollaK3 / cipollaDet σc) * ρV * TL) ^ 2 * (2 * R * TL) := by rw [hsqrt_sq]
      _ = (2 * ρV * TL ^ 2 / cipollaDet σc ^ 2) * (cipollaK3 ^ 2 * (ρV * R * TL)) := by ring
  have hrhs :
      ((cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R)) *
          ((cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * R * TL)) =
        (2 * ρV * TL ^ 2 / cipollaDet σc ^ 2) * (cipollaK1 σc * cipollaK2 * ps) := by
    calc
      ((cipollaK2 / cipollaDet σc) * ρV * Real.sqrt (2 * TL / R)) *
          ((cipollaK1 σc / cipollaDet σc) * ps * TL * Real.sqrt (2 * R * TL))
          = ((cipollaK2 / cipollaDet σc) * ρV * ((cipollaK1 σc / cipollaDet σc) * ps * TL)) *
              (Real.sqrt (2 * TL / R) * Real.sqrt (2 * R * TL)) := by ring
      _ = ((cipollaK2 / cipollaDet σc) * ρV * ((cipollaK1 σc / cipollaDet σc) * ps * TL)) *
            (2 * TL) := by rw [hsqrt_prod]
      _ = (2 * ρV * TL ^ 2 / cipollaDet σc ^ 2) * (cipollaK1 σc * cipollaK2 * ps) := by ring
  rw [hlhs, hrhs]
  have hpre : 0 < 2 * ρV * TL ^ 2 / cipollaDet σc ^ 2 := by positivity
  have hcore : cipollaK3 ^ 2 * (ρV * R * TL) < cipollaK1 σc * cipollaK2 * ps := by
    have hk_le : cipollaK3 ^ 2 * (ρV * R * TL) ≤ cipollaK3 ^ 2 * ps :=
      mul_le_mul_of_nonneg_left hsat (sq_nonneg _)
    have hps_pos : 0 < ps := lt_of_lt_of_le (by positivity) hsat
    have hk_lt : cipollaK3 ^ 2 * ps < cipollaK1 σc * cipollaK2 * ps := by
      have hk3_lt : cipollaK3 ^ 2 < cipollaK1 σc * cipollaK2 := by
        have := hdet_pos
        rw [cipollaDet_def] at this
        linarith
      exact mul_lt_mul_of_pos_right hk3_lt hps_pos
    exact lt_of_le_of_lt hk_le hk_lt
  exact mul_lt_mul_of_pos_left hcore hpre

/-- Strict Second-Law positivity $0 < \chi^\Gamma$ for the repaired Cipolla Onsager coefficients
on every nonzero thermodynamic force $(X_m, X_e) \ne (0, 0)$ whenever $\sigma_c \ge \frac{1}{2}$,
$\rho_v, T_l, R > 0$, and $\rho_v R T_l \le p_s$. -/
theorem cipollaOnsager_entropy_pos {σc ρV ps TL R Xm Xe : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hR : 0 < R)
    (hsat : ρV * R * TL ≤ ps) (hX : (Xm, Xe) ≠ (0, 0)) :
    0 < onsagerMassFlux (cipollaLmm σc ρV TL R) (cipollaLme σc ρV TL R) Xm Xe * Xm +
      onsagerHeatFlux (cipollaLme σc ρV TL R) (cipollaLee σc ps TL R) Xm Xe * Xe :=
  onsagerEntropy_pos_of_posDef
    (cipollaLmm_pos hσc hρV hTL hR)
    (cipollaOnsager_det_pos hσc hρV hTL hR hsat)
    hX

/-- Specialization of `cipollaOnsager_entropy_pos` to ideal-gas saturation $p_s = \rho_v R T_l$. -/
theorem cipollaOnsager_entropy_pos_of_idealSaturation {σc ρV TL R Xm Xe : ℝ}
    (hσc : 1 / 2 ≤ σc) (hρV : 0 < ρV) (hTL : 0 < TL) (hR : 0 < R)
    (hX : (Xm, Xe) ≠ (0, 0)) :
    0 < onsagerMassFlux (cipollaLmm σc ρV TL R) (cipollaLme σc ρV TL R) Xm Xe * Xm +
      onsagerHeatFlux (cipollaLme σc ρV TL R)
        (cipollaLee σc (ρV * R * TL) TL R) Xm Xe * Xe :=
  cipollaOnsager_entropy_pos hσc hρV hTL hR le_rfl hX

/-! ### Section 2.2: Nagayama Condensation Coefficient & Discrepancy Counterexample -/

/-- Nagayama free specific volume $\nu = \frac{1}{\rho} - \frac{1}{3 \rho_c}$. -/
@[expose]
noncomputable def freeVolume (ρ ρc : ℝ) : ℝ := 1 / ρ - 1 / (3 * ρc)

/-- Definitional equality for `freeVolume`. -/
theorem freeVolume_def (ρ ρc : ℝ) : freeVolume ρ ρc = 1 / ρ - 1 / (3 * ρc) := rfl

/-- For subcritical liquid and vapor densities $0 < \rho_v < \rho_l < 3 \rho_c$, the free volumes
satisfy $0 < \nu_l < \nu_v$. -/
theorem freeVolume_pos_and_lt {ρL ρV ρc : ℝ}
    (hρV : 0 < ρV) (hVL : ρV < ρL) (hLc : ρL < 3 * ρc) :
    0 < freeVolume ρL ρc ∧ freeVolume ρL ρc < freeVolume ρV ρc := by
  have hρL : 0 < ρL := lt_trans hρV hVL
  have h3ρc : 0 < 3 * ρc := lt_trans hρL hLc
  rw [freeVolume_def, freeVolume_def]
  constructor
  · rw [sub_pos]
    exact one_div_lt_one_div_of_lt hρL hLc
  · linarith [one_div_lt_one_div_of_lt hρV hVL]

/-- Literal printed Nagayama condensation coefficient containing $\sqrt[3]{\nu_l/\nu_v} - 1 < 0$
in the exponential denominator. -/
@[expose]
noncomputable def printedNagayamaSigmaC (νL νV : ℝ) : ℝ :=
  (1 - (νL / νV) ^ ((1 : ℝ) / 3)) *
    Real.exp (-(1 / 2) * (1 / ((νL / νV) ^ ((1 : ℝ) / 3) - 1)))

/-- Definitional equality for `printedNagayamaSigmaC`. -/
theorem printedNagayamaSigmaC_def (νL νV : ℝ) :
    printedNagayamaSigmaC νL νV = (1 - (νL / νV) ^ ((1 : ℝ) / 3)) *
      Real.exp (-(1 / 2) * (1 / ((νL / νV) ^ ((1 : ℝ) / 3) - 1))) := rfl

/-- Repaired Nagayama condensation coefficient using the vapor-to-liquid free-volume ratio
$\sqrt[3]{\nu_v/\nu_l} - 1 > 0$ in the exponential denominator. -/
@[expose]
noncomputable def nagayamaSigmaC (νL νV : ℝ) : ℝ :=
  (1 - (νL / νV) ^ ((1 : ℝ) / 3)) *
    Real.exp (-(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1)))

/-- Definitional equality for `nagayamaSigmaC`. -/
theorem nagayamaSigmaC_def (νL νV : ℝ) :
    nagayamaSigmaC νL νV = (1 - (νL / νV) ^ ((1 : ℝ) / 3)) *
      Real.exp (-(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1))) := rfl

/-- Lower bound $\frac{e}{2} \le \sigma_c^{\mathrm{print}}$ for every subcritical free-volume pair
$0 < \nu_l < \nu_v$. -/
theorem half_exp_one_le_printedNagayamaSigmaC {νL νV : ℝ} (hνL : 0 < νL) (hLV : νL < νV) :
    Real.exp 1 / 2 ≤ printedNagayamaSigmaC νL νV := by
  rw [printedNagayamaSigmaC_def]
  have hνV : 0 < νV := lt_trans hνL hLV
  have hq_pos : 0 < νL / νV := div_pos hνL hνV
  have hq_lt : νL / νV < 1 := (div_lt_one hνV).mpr hLV
  have hr_lt : (νL / νV) ^ ((1 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one hq_pos.le hq_lt (by positivity)
  set x : ℝ := 1 - (νL / νV) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := sub_pos.mpr hr_lt
  have hexp_arg : -(1 / 2) * (1 / ((νL / νV) ^ ((1 : ℝ) / 3) - 1)) = 1 / (2 * x) := by
    have hneg : (νL / νV) ^ ((1 : ℝ) / 3) - 1 = -x := by simp only [x]; ring
    rw [hneg]
    field_simp
  rw [hexp_arg]
  have h_ineq : 1 / (2 * x) ≤ Real.exp (1 / (2 * x) - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (1 / (2 * x) - 1)
  have h_split : Real.exp (1 / (2 * x) - 1) = Real.exp (1 / (2 * x)) / Real.exp 1 := by
    rw [Real.exp_sub]
  rw [h_split, le_div_iff₀ (Real.exp_pos 1)] at h_ineq
  have hmul : Real.exp 1 / 2 ≤ x * Real.exp (1 / (2 * x)) := by
    have hstep : Real.exp 1 ≤ 2 * x * Real.exp (1 / (2 * x)) := by
      calc
        Real.exp 1 = (2 * x) * (1 / (2 * x) * Real.exp 1) := by field_simp
        _ ≤ (2 * x) * Real.exp (1 / (2 * x)) := mul_le_mul_of_nonneg_left h_ineq (by linarith)
        _ = 2 * x * Real.exp (1 / (2 * x)) := by ring
    linarith
  exact hmul

/-- The literal printed Nagayama condensation coefficient strictly exceeds $1$ for every
subcritical free-volume pair $0 < \nu_l < \nu_v$. -/
theorem one_lt_printedNagayamaSigmaC {νL νV : ℝ} (hνL : 0 < νL) (hLV : νL < νV) :
    1 < printedNagayamaSigmaC νL νV := by
  have h1 : (1 : ℝ) < Real.exp 1 / 2 := by
    have he := Real.exp_one_gt_d9
    linarith
  exact lt_of_lt_of_le h1 (half_exp_one_le_printedNagayamaSigmaC hνL hLV)

/-- The repaired Nagayama condensation coefficient lies strictly in $(0, 1)$ for every
subcritical free-volume pair $0 < \nu_l < \nu_v$. -/
theorem nagayamaSigmaC_mem_Ioo {νL νV : ℝ} (hνL : 0 < νL) (hLV : νL < νV) :
    nagayamaSigmaC νL νV ∈ Set.Ioo 0 1 := by
  rw [nagayamaSigmaC_def]
  have hνV : 0 < νV := lt_trans hνL hLV
  have hq_pos : 0 < νL / νV := div_pos hνL hνV
  have hq_lt : νL / νV < 1 := (div_lt_one hνV).mpr hLV
  have hr_pos : 0 < (νL / νV) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq_pos _
  have hr_lt : (νL / νV) ^ ((1 : ℝ) / 3) < 1 := Real.rpow_lt_one hq_pos.le hq_lt (by positivity)
  have hpref_pos : 0 < 1 - (νL / νV) ^ ((1 : ℝ) / 3) := sub_pos.mpr hr_lt
  have hpref_lt : 1 - (νL / νV) ^ ((1 : ℝ) / 3) < 1 := sub_lt_self 1 hr_pos
  have hinv_gt : 1 < νV / νL := (one_lt_div hνL).mpr hLV
  have hden_gt : 1 < (νV / νL) ^ ((1 : ℝ) / 3) := Real.one_lt_rpow hinv_gt (by positivity)
  have hexp_arg_neg : -(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1)) < 0 := by
    have hden_pos : 0 < (νV / νL) ^ ((1 : ℝ) / 3) - 1 := sub_pos.mpr hden_gt
    exact mul_neg_of_neg_of_pos (by norm_num) (one_div_pos.mpr hden_pos)
  have hexp_pos : 0 < Real.exp (-(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1))) :=
    Real.exp_pos _
  have hexp_lt : Real.exp (-(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1))) < 1 :=
    Real.exp_lt_one_iff.mpr hexp_arg_neg
  refine ⟨mul_pos hpref_pos hexp_pos, ?_⟩
  calc
    (1 - (νL / νV) ^ ((1 : ℝ) / 3)) *
        Real.exp (-(1 / 2) * (1 / ((νV / νL) ^ ((1 : ℝ) / 3) - 1)))
        < 1 * 1 := mul_lt_mul hpref_lt hexp_lt.le hexp_pos zero_le_one
    _ = 1 := one_mul 1

end Papers.arxiv_2403_01847
