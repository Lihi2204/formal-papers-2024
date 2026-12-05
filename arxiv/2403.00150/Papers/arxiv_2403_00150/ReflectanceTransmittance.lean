module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Concepción Torres-Guzmán, Alfredo
   Díaz-de-Anda, Jesús Arriaga, "Exact closed forms for the transmittance of electromagnetic
   waves in one-dimensional anisotropic periodic media", arXiv:2403.00150 (v1),
   https://arxiv.org/abs/2403.00150v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00150.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflectance and Transmittance Matrices from the Transfer-Matrix Boundary Problem

This module proves the Section 6 reflectance and transmittance derivations from
`arXiv:2403.00150v1` under standard Lean axioms, using the definitions from
`Papers.arxiv_2403_00150.Defs`:

* Boundary elimination of the transmitted amplitudes `E_{tp}, E_{ts}` to obtain the linear
  relations among `E_{ip}, E_{is}, E_{rp}, E_{rs}`.
* Derivation and converse characterization of the `2 × 2` amplitude reflection matrix
  `reflectionMatrix`.
* Derivation of the repaired `2 × 2` amplitude transmission matrix `transmissionMatrix`
  (both for a general reflection relation `E_r = r *ᵥ E_i` and for `reflectionMatrix`).
* Nonnegativity of `reflectance` and `transmittance`, exact normal-incidence single-interface
  evaluation, and exact energy conservation `R_μ + T_μ = 1`.
* Concrete counterexamples documenting the two Section 6 source discrepancies
  (`paperTransmittedFieldLiteral` and `paperTransmissionMatrixLiteral`).

## Main declarations

* `Papers.arxiv_2403_00150.elim_etp_eq`, `Papers.arxiv_2403_00150.elim_ets_eq`:
  elimination of the transmitted field amplitudes from the `4 × 4` boundary relation.
* `Papers.arxiv_2403_00150.eq_reflectionMatrix_mulVec`,
  `Papers.arxiv_2403_00150.transmittedField_eq_mulVec_of_reflectionMatrix`:
  forward derivation and converse construction for the `2 × 2` reflection matrix.
* `Papers.arxiv_2403_00150.eq_transmissionMatrix_of_eq`,
  `Papers.arxiv_2403_00150.eq_transmissionMatrix_mulVec`:
  repaired `2 × 2` amplitude transmission matrix formulas.
* `Papers.arxiv_2403_00150.boundary_eq_iff_reflection_transmission`:
  full equivalence between the `4 × 4` boundary relation and the `2 × 2` matrix equations.
* `Papers.arxiv_2403_00150.reflectance_nonneg`,
  `Papers.arxiv_2403_00150.transmittance_nonneg`,
  `Papers.arxiv_2403_00150.reflectance_add_transmittance_one_normal_p`,
  `Papers.arxiv_2403_00150.reflectance_add_transmittance_one_normal_s`:
  bounds, single-interface normal-incidence specialization, and energy conservation.
* `Papers.arxiv_2403_00150.erratum_eq39_transmittedField_counterexample`,
  `Papers.arxiv_2403_00150.erratum_eq47_paperTransmissionMatrix_counterexample`:
  concrete non-vacuous counterexamples for the two Section 6 source discrepancies.

## Source correspondence

* Eqs. (38)-(43): `elim_etp_eq`, `elim_ets_eq`, `eq_reflectionMatrix_mulVec`,
  `transmittedField_eq_mulVec_of_reflectionMatrix`
* Eqs. (44)-(48): `reflectance_nonneg`,
  `eq_transmissionMatrix_of_eq`, `eq_transmissionMatrix_mulVec`, `transmittance_nonneg`

## Formalization Notes

* Eq. (39): the source writes `(E_{ts}/Z_2)\cos\theta_0` in the fourth entry
  of `\Psi_t`; `erratum_eq39_transmittedField_counterexample` exhibits a concrete oblique
  configuration satisfying the boundary system for `transmittedField` (with `\cos\theta_2`)
  while violating it for `paperTransmittedFieldLiteral`.
* Eq. (47): the source formula for `t_{pp}` uses `(1 - r_{pp})` on
  both `T_{21}\cos\theta_0` and `T_{22}/Z_0`;
  `erratum_eq47_paperTransmissionMatrix_counterexample` exhibits a normal-incidence interface
  where `paperTransmissionMatrixLiteral` disagrees with the true transmitted amplitude and
  violates energy conservation `R_p + T_p ≤ 1`.
-/

public section

namespace Papers.arxiv_2403_00150

open Matrix

/-! ### Boundary Elimination and Reflection Matrix -/

private lemma boundary_elim_p (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) (hZ₀ : Z₀ ≠ 0) :
    (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 0 -
        (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 1 *
          Z₂ * cosθ₂ =
      auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eip +
        auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Erp +
        auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eis +
        auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Ers := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
    incidentField_zero, incidentField_one, incidentField_two, incidentField_three,
    reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
    auxPp_def, auxPs_def]
  field_simp [hZ₀]
  ring

private lemma boundary_elim_s (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Z₀ Z₂ cosθ₀ cosθ₂ : ℂ) (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0) :
    (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 2 *
          (cosθ₂ / Z₂) -
        (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 3 =
      auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eip +
        auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Erp +
        auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eis +
        auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Ers := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
    incidentField_zero, incidentField_one, incidentField_two, incidentField_three,
    reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
    auxQp_def, auxQs_def]
  field_simp [hZ₀, hZ₂]
  ring

/-- Eliminating the transmitted `p`-polarized amplitude from the `4 × 4` transfer-matrix
boundary relation yields the first homogeneous linear equation in the incident and reflected
amplitudes. -/
theorem elim_etp_eq (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hfilm : transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) :
    auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eip +
      auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Erp +
      auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eis +
      auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Ers = 0 := by
  have h0 : Etp * cosθ₂ =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 0 := by
    simpa [transmittedField_zero] using congr_fun hfilm 0
  have h1 : Etp / Z₂ =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 1 := by
    simpa [transmittedField_one] using congr_fun hfilm 1
  rw [← boundary_elim_p T Eip Eis Erp Ers Z₀ Z₂ cosθ₀ cosθ₂ hZ₀, ← h0, ← h1]
  field_simp [hZ₂]
  ring

/-- Eliminating the transmitted `s`-polarized amplitude from the `4 × 4` transfer-matrix
boundary relation yields the second homogeneous linear equation in the incident and reflected
amplitudes. -/
theorem elim_ets_eq (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hfilm : transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) :
    auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eip +
      auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Erp +
      auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1 * Eis +
      auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1) * Ers = 0 := by
  have h2 : Ets =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 2 := by
    simpa [transmittedField_two] using congr_fun hfilm 2
  have h3 : Ets / Z₂ * cosθ₂ =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 3 := by
    simpa [transmittedField_three] using congr_fun hfilm 3
  rw [← boundary_elim_s T Eip Eis Erp Ers Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂, ← h2, ← h3]
  ring

/-- Under nonvanishing ambient/substrate impedances and reflection determinant, the
transfer-matrix boundary equation determines the reflected amplitudes via `reflectionMatrix`. -/
theorem eq_reflectionMatrix_mulVec (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hdet : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0)
    (hfilm : transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) :
    ![Erp, Ers] = reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ *ᵥ ![Eip, Eis] := by
  have hp := elim_etp_eq T Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂ hfilm
  have hq := elim_ets_eq T Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂ hfilm
  set Pip := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Prp := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Pis := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Prs := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Qip := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Qrp := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Qis := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Qrs := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set den := reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂
  have hden : den = Prs * Qrp - Prp * Qrs := reflectionDenom_def T Z₀ Z₂ cosθ₀ cosθ₂
  have hdet' : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0 := hdet
  have hp' : Pip * Eip + Prp * Erp + Pis * Eis + Prs * Ers = 0 := hp
  have hq' : Qip * Eip + Qrp * Erp + Qis * Eis + Qrs * Ers = 0 := hq
  ext i
  fin_cases i
  · change Erp = (reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ *ᵥ ![Eip, Eis]) 0
    apply mul_left_cancel₀ hdet
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, reflectionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hcomb :
        den * Erp - ((Pip * Qrs - Prs * Qip) * Eip + (Pis * Qrs - Prs * Qis) * Eis) =
          Prs * (Qip * Eip + Qrp * Erp + Qis * Eis + Qrs * Ers) -
            Qrs * (Pip * Eip + Prp * Erp + Pis * Eis + Prs * Ers) := by
      rw [hden]
      ring
    simp only [hq', hp', mul_zero, sub_zero] at hcomb
    have hErp : den * Erp =
        (Pip * Qrs - Prs * Qip) * Eip + (Pis * Qrs - Prs * Qis) * Eis :=
      sub_eq_zero.mp hcomb
    change reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ * Erp = _
    rw [← show den = reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ from rfl, hErp]
    dsimp only [Pip, Prp, Pis, Prs, Qip, Qrp, Qis, Qrs, den]
    field_simp [hdet']
  · change Ers = (reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ *ᵥ ![Eip, Eis]) 1
    apply mul_left_cancel₀ hdet
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, reflectionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hcomb :
        den * Ers - ((Prp * Qip - Pip * Qrp) * Eip + (Prp * Qis - Pis * Qrp) * Eis) =
          Qrp * (Pip * Eip + Prp * Erp + Pis * Eis + Prs * Ers) -
            Prp * (Qip * Eip + Qrp * Erp + Qis * Eis + Qrs * Ers) := by
      rw [hden]
      ring
    simp only [hp', hq', mul_zero, sub_zero] at hcomb
    have hErs : den * Ers =
        (Prp * Qip - Pip * Qrp) * Eip + (Prp * Qis - Pis * Qrp) * Eis :=
      sub_eq_zero.mp hcomb
    change reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ * Ers = _
    rw [← show den = reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ from rfl, hErs]
    dsimp only [Pip, Prp, Pis, Prs, Qip, Qrp, Qis, Qrs, den]
    field_simp [hdet']

/-- Converse construction for `reflectionMatrix`: for any incident amplitudes `(Eip, Eis)`,
defining `Er := reflectionMatrix ... *ᵥ ![Eip, Eis]` and setting `Etp, Ets` from rows `1`
and `2` of `T *ᵥ (Ψ_i + Ψ_r)` produces an exact solution to the `4 × 4` boundary relation. -/
theorem transmittedField_eq_mulVec_of_reflectionMatrix (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hdet : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0) :
    let Er := reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ *ᵥ ![Eip, Eis]
    let Etp := Z₂ * (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
      reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 1
    let Ets := (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
      reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 2
    transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀) := by
  intro Er Etp Ets
  set Pip := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Prp := auxPp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Pis := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Prs := auxPs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Qip := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Qrp := auxQp T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set Qis := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ 1
  set Qrs := auxQs T Z₀ Z₂ cosθ₀ cosθ₂ (-1)
  set den := reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂
  have hdet' : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0 := hdet
  have hden : den = Prs * Qrp - Prp * Qrs := reflectionDenom_def T Z₀ Z₂ cosθ₀ cosθ₂
  have hEr0 : den * Er 0 =
      (Pip * Qrs - Prs * Qip) * Eip + (Pis * Qrs - Prs * Qis) * Eis := by
    simp only [Er, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, reflectionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    dsimp only [Pip, Prp, Pis, Prs, Qip, Qrp, Qis, Qrs, den]
    field_simp [hdet']
  have hEr1 : den * Er 1 =
      (Prp * Qip - Pip * Qrp) * Eip + (Prp * Qis - Pis * Qrp) * Eis := by
    simp only [Er, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, reflectionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    dsimp only [Pip, Prp, Pis, Prs, Qip, Qrp, Qis, Qrs, den]
    field_simp [hdet']
  have hp : Pip * Eip + Prp * Er 0 + Pis * Eis + Prs * Er 1 = 0 := by
    apply mul_left_cancel₀ hdet
    calc
      den * (Pip * Eip + Prp * Er 0 + Pis * Eis + Prs * Er 1)
          = den * Pip * Eip + Prp * (den * Er 0) + den * Pis * Eis + Prs * (den * Er 1) := by
            ring
      _ = 0 := by
            rw [hEr0, hEr1, hden]
            ring
      _ = den * 0 := by ring
  have hq : Qip * Eip + Qrp * Er 0 + Qis * Eis + Qrs * Er 1 = 0 := by
    apply mul_left_cancel₀ hdet
    calc
      den * (Qip * Eip + Qrp * Er 0 + Qis * Eis + Qrs * Er 1)
          = den * Qip * Eip + Qrp * (den * Er 0) + den * Qis * Eis + Qrs * (den * Er 1) := by
            ring
      _ = 0 := by
            rw [hEr0, hEr1, hden]
            ring
      _ = den * 0 := by ring
  have helim0 :
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 0 -
        (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 1 *
          Z₂ * cosθ₂ = 0 := by
    rw [boundary_elim_p T Eip Eis (Er 0) (Er 1) Z₀ Z₂ cosθ₀ cosθ₂ hZ₀]
    exact hp
  have helim3 :
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 2 *
          (cosθ₂ / Z₂) -
        (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
          reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 3 = 0 := by
    rw [boundary_elim_s T Eip Eis (Er 0) (Er 1) Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂]
    exact hq
  ext i
  fin_cases i
  · change transmittedField Etp Ets Z₂ cosθ₂ 0 =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 0
    rw [transmittedField_zero]
    have h0 := sub_eq_zero.mp helim0
    calc
      Etp * cosθ₂
          = (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
              reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 1 * Z₂ * cosθ₂ := by
            dsimp [Etp]; ring
      _ = (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
              reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 0 := h0.symm
  · change transmittedField Etp Ets Z₂ cosθ₂ 1 =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 1
    rw [transmittedField_one]
    dsimp [Etp]
    field_simp [hZ₂]
  · change transmittedField Etp Ets Z₂ cosθ₂ 2 =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 2
    rw [transmittedField_two]
  · change transmittedField Etp Ets Z₂ cosθ₂ 3 =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 3
    rw [transmittedField_three]
    have h3 := sub_eq_zero.mp helim3
    calc
      Ets / Z₂ * cosθ₂
          = (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
              reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 2 * (cosθ₂ / Z₂) := by
            dsimp [Ets]; ring
      _ = (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
              reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 3 := h3

/-! ### Repaired Amplitude Transmission Matrix -/

/-- General amplitude transmission relation: for any `2 × 2` matrix `r` satisfying
`![Erp, Ers] = r *ᵥ ![Eip, Eis]`, the transfer-matrix boundary relation gives
`![Etp, Ets] = transmissionMatrix T r Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis]`. -/
theorem eq_transmissionMatrix_of_eq (T : Matrix (Fin 4) (Fin 4) ℂ)
    (r : Matrix (Fin 2) (Fin 2) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hr : ![Erp, Ers] = r *ᵥ ![Eip, Eis])
    (hfilm : transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) :
    ![Etp, Ets] = transmissionMatrix T r Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis] := by
  have hErp : Erp = r 0 0 * Eip + r 0 1 * Eis := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hr 0
  have hErs : Ers = r 1 0 * Eip + r 1 1 * Eis := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hr 1
  have h1 : Etp / Z₂ =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 1 := by
    simpa [transmittedField_one] using congr_fun hfilm 1
  have h2 : Ets =
      (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) 2 := by
    simpa [transmittedField_two] using congr_fun hfilm 2
  ext i
  fin_cases i
  · change Etp = (transmissionMatrix T r Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis]) 0
    have hEtp : Etp = Z₂ * (Etp / Z₂) := by
      field_simp [hZ₂]
    rw [hEtp, h1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Pi.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      incidentField_zero, incidentField_one, incidentField_two, incidentField_three,
      reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
      transmissionMatrix_def, Matrix.of_apply, hErp, hErs]
    field_simp [hZ₀]
    ring
  · change Ets = (transmissionMatrix T r Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis]) 1
    rw [h2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Pi.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      incidentField_zero, incidentField_one, incidentField_two, incidentField_three,
      reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
      transmissionMatrix_def, Matrix.of_apply, hErp, hErs]
    field_simp [hZ₀]
    ring

/-- Under nonvanishing impedances and reflection denominator, the transfer-matrix boundary
relation determines the transmitted amplitudes via `transmissionMatrix` evaluated at
`reflectionMatrix`. -/
theorem eq_transmissionMatrix_mulVec (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hdet : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0)
    (hfilm : transmittedField Etp Ets Z₂ cosθ₂ =
      T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀)) :
    ![Etp, Ets] =
      transmissionMatrix T (reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂) Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis] :=
  eq_transmissionMatrix_of_eq T (reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂)
    Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂
    (eq_reflectionMatrix_mulVec T Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂ hdet hfilm)
    hfilm

/-- Complete characterization of the `4 × 4` transfer-matrix boundary system: under
nonvanishing impedances and reflection denominator, a quadruple `(Erp, Ers, Etp, Ets)`
solves the boundary equation if and only if it is given by `reflectionMatrix` and
`transmissionMatrix`. -/
theorem boundary_eq_iff_reflection_transmission (T : Matrix (Fin 4) (Fin 4) ℂ)
    (Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂ : ℂ)
    (hZ₀ : Z₀ ≠ 0) (hZ₂ : Z₂ ≠ 0)
    (hdet : reflectionDenom T Z₀ Z₂ cosθ₀ cosθ₂ ≠ 0) :
    transmittedField Etp Ets Z₂ cosθ₂ =
        T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField Erp Ers Z₀ cosθ₀) ↔
      ![Erp, Ers] = reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂ *ᵥ ![Eip, Eis] ∧
      ![Etp, Ets] =
        transmissionMatrix T (reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂) Z₀ Z₂ cosθ₀ *ᵥ
          ![Eip, Eis] := by
  constructor
  · intro hfilm
    exact ⟨eq_reflectionMatrix_mulVec T Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂
        hZ₀ hZ₂ hdet hfilm,
      eq_transmissionMatrix_mulVec T Eip Eis Erp Ers Etp Ets Z₀ Z₂ cosθ₀ cosθ₂
        hZ₀ hZ₂ hdet hfilm⟩
  · rintro ⟨hr, ht⟩
    set r := reflectionMatrix T Z₀ Z₂ cosθ₀ cosθ₂
    set Er := r *ᵥ ![Eip, Eis]
    set Etp' := Z₂ * (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
      reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 1
    set Ets' := (T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ +
      reflectedField (Er 0) (Er 1) Z₀ cosθ₀)) 2
    have hfilm' : transmittedField Etp' Ets' Z₂ cosθ₂ =
        T *ᵥ (incidentField Eip Eis Z₀ cosθ₀ + reflectedField (Er 0) (Er 1) Z₀ cosθ₀) :=
      transmittedField_eq_mulVec_of_reflectionMatrix T Eip Eis Z₀ Z₂ cosθ₀ cosθ₂ hZ₀ hZ₂ hdet
    have ht' : ![Etp', Ets'] = transmissionMatrix T r Z₀ Z₂ cosθ₀ *ᵥ ![Eip, Eis] :=
      eq_transmissionMatrix_of_eq T r Eip Eis (Er 0) (Er 1) Etp' Ets' Z₀ Z₂ cosθ₀ cosθ₂
        hZ₀ hZ₂ (by ext i; fin_cases i <;> rfl) hfilm'
    have hErp : Erp = Er 0 := by simpa using congr_fun hr 0
    have hErs : Ers = Er 1 := by simpa using congr_fun hr 1
    have htEq : ![Etp, Ets] = ![Etp', Ets'] := ht.trans ht'.symm
    have hEtp : Etp = Etp' := by simpa using congr_fun htEq 0
    have hEts : Ets = Ets' := by simpa using congr_fun htEq 1
    rw [hErp, hErs, hEtp, hEts]
    exact hfilm'

/-! ### Reflectance, Transmittance, and Single-Interface Energy Conservation -/

/-- Reflectance `R_μ = |r_{pμ}|^2 + |r_{sμ}|^2` is always nonnegative. -/
theorem reflectance_nonneg (r : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2) :
    0 ≤ reflectance r μ := by
  rw [reflectance_def]
  positivity

/-- Transmittance `T_μ` is nonnegative whenever `(Z₀ * cosθ₂) / (Z₂ * cosθ₀) ≥ 0`. -/
theorem transmittance_nonneg (t : Matrix (Fin 2) (Fin 2) ℂ) (Z₀ Z₂ cosθ₀ cosθ₂ : ℝ)
    (μ : Fin 2) (hfac : 0 ≤ (Z₀ * cosθ₂) / (Z₂ * cosθ₀)) :
    0 ≤ transmittance t Z₀ Z₂ cosθ₀ cosθ₂ μ := by
  rw [transmittance_def]
  positivity

private lemma complex_cast_pos_ne_zero {x : ℝ} (hx : 0 < x) : (x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hx.ne'

private lemma complex_cast_sum_pos_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x : ℂ) + (y : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (add_pos hx hy).ne'

/-- Closed form of `reflectionDenom` for a single interface (`T = 1`) at normal incidence
with positive real impedances `Z₀, Z₂`. -/
theorem reflectionDenom_one_normal (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    reflectionDenom 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1 =
      ((Z₀ : ℂ) + Z₂) ^ 2 / ((Z₀ : ℂ) ^ 2 * Z₂) := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₀
  have hZ₂c : (Z₂ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₂
  simp only [reflectionDenom_def, auxPp_def, auxPs_def, auxQp_def, auxQs_def,
    Matrix.one_apply]
  norm_num
  field_simp [hZ₀c, hZ₂c]
  ring

/-- Nonvanishing of `reflectionDenom` for a single interface (`T = 1`) at normal incidence
with positive real impedances `Z₀, Z₂`. -/
theorem reflectionDenom_one_normal_ne_zero (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    reflectionDenom 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1 ≠ 0 := by
  rw [reflectionDenom_one_normal Z₀ Z₂ hZ₀ hZ₂]
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₀
  have hZ₂c : (Z₂ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₂
  have hsum : (Z₀ : ℂ) + Z₂ ≠ 0 := complex_cast_sum_pos_ne_zero hZ₀ hZ₂
  positivity

/-- Closed-form `2 × 2` reflection matrix for a single interface (`T = 1`) at normal
incidence with positive real impedances `Z₀, Z₂`. -/
theorem reflectionMatrix_one_normal (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1 =
      Matrix.of ![![((Z₀ : ℂ) - Z₂) / (Z₀ + Z₂), 0], ![0, ((Z₂ : ℂ) - Z₀) / (Z₀ + Z₂)]] := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₀
  have hZ₂c : (Z₂ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₂
  have hsum : (Z₀ : ℂ) + Z₂ ≠ 0 := complex_cast_sum_pos_ne_zero hZ₀ hZ₂
  have hden := reflectionDenom_one_normal Z₀ Z₂ hZ₀ hZ₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [reflectionMatrix_def, hden, auxPp_def, auxPs_def, auxQp_def, auxQs_def,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply] <;>
    norm_num <;>
    field_simp [hZ₀c, hZ₂c, hsum] <;>
    ring

/-- Closed-form `2 × 2` transmission matrix for a single interface (`T = 1`) at normal
incidence with positive real impedances `Z₀, Z₂`. -/
theorem transmissionMatrix_one_normal (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    transmissionMatrix 1 (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) (Z₀ : ℂ) (Z₂ : ℂ) 1 =
      Matrix.of ![![2 * (Z₂ : ℂ) / (Z₀ + Z₂), 0], ![0, 2 * (Z₂ : ℂ) / (Z₀ + Z₂)]] := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := complex_cast_pos_ne_zero hZ₀
  have hsum : (Z₀ : ℂ) + Z₂ ≠ 0 := complex_cast_sum_pos_ne_zero hZ₀ hZ₂
  have hr := reflectionMatrix_one_normal Z₀ Z₂ hZ₀ hZ₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transmissionMatrix_def, hr, Matrix.of_apply, Matrix.one_apply] <;>
    norm_num <;>
    field_simp [hZ₀c, hsum] <;>
    ring

/-- Normal-incidence single-interface reflectance for either polarization `μ ∈ {0, 1}`. -/
theorem reflectance_one_normal (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) (μ : Fin 2) :
    reflectance (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) μ =
      ((Z₀ - Z₂) / (Z₀ + Z₂)) ^ 2 := by
  rw [reflectance_def, reflectionMatrix_one_normal Z₀ Z₂ hZ₀ hZ₂]
  fin_cases μ
  · change ‖(Matrix.of ![![((Z₀ : ℂ) - Z₂) / (Z₀ + Z₂), 0],
        ![0, ((Z₂ : ℂ) - Z₀) / (Z₀ + Z₂)]]) 0 0‖ ^ 2 +
      ‖(Matrix.of ![![((Z₀ : ℂ) - Z₂) / (Z₀ + Z₂), 0],
        ![0, ((Z₂ : ℂ) - Z₀) / (Z₀ + Z₂)]]) 1 0‖ ^ 2 = ((Z₀ - Z₂) / (Z₀ + Z₂)) ^ 2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · change ‖(Matrix.of ![![((Z₀ : ℂ) - Z₂) / (Z₀ + Z₂), 0],
        ![0, ((Z₂ : ℂ) - Z₀) / (Z₀ + Z₂)]]) 0 1‖ ^ 2 +
      ‖(Matrix.of ![![((Z₀ : ℂ) - Z₂) / (Z₀ + Z₂), 0],
        ![0, ((Z₂ : ℂ) - Z₀) / (Z₀ + Z₂)]]) 1 1‖ ^ 2 = ((Z₀ - Z₂) / (Z₀ + Z₂)) ^ 2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring

/-- Normal-incidence single-interface transmittance for either polarization `μ ∈ {0, 1}`. -/
theorem transmittance_one_normal (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) (μ : Fin 2) :
    transmittance
        (transmissionMatrix 1 (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) (Z₀ : ℂ) (Z₂ : ℂ) 1)
        Z₀ Z₂ 1 1 μ =
      4 * Z₀ * Z₂ / (Z₀ + Z₂) ^ 2 := by
  have hZ₂ne : Z₂ ≠ 0 := hZ₂.ne'
  have hsum : Z₀ + Z₂ ≠ 0 := (add_pos hZ₀ hZ₂).ne'
  have hcast :
      (2 * (Z₂ : ℂ) / ((Z₀ : ℂ) + Z₂)) = ((2 * Z₂ / (Z₀ + Z₂) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [transmittance_def, transmissionMatrix_one_normal Z₀ Z₂ hZ₀ hZ₂]
  fin_cases μ
  · change Z₀ * 1 / (Z₂ * 1) *
        (‖(Matrix.of ![![2 * (Z₂ : ℂ) / (Z₀ + Z₂), 0],
          ![0, 2 * (Z₂ : ℂ) / (Z₀ + Z₂)]]) 0 0‖ ^ 2 +
        ‖(Matrix.of ![![2 * (Z₂ : ℂ) / (Z₀ + Z₂), 0],
          ![0, 2 * (Z₂ : ℂ) / (Z₀ + Z₂)]]) 1 0‖ ^ 2) = 4 * Z₀ * Z₂ / (Z₀ + Z₂) ^ 2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [hZ₂ne, hsum]
    ring
  · change Z₀ * 1 / (Z₂ * 1) *
        (‖(Matrix.of ![![2 * (Z₂ : ℂ) / (Z₀ + Z₂), 0],
          ![0, 2 * (Z₂ : ℂ) / (Z₀ + Z₂)]]) 0 1‖ ^ 2 +
        ‖(Matrix.of ![![2 * (Z₂ : ℂ) / (Z₀ + Z₂), 0],
          ![0, 2 * (Z₂ : ℂ) / (Z₀ + Z₂)]]) 1 1‖ ^ 2) = 4 * Z₀ * Z₂ / (Z₀ + Z₂) ^ 2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [hZ₂ne, hsum]
    ring

/-- Exact energy conservation `R_p + T_p = 1` for normal incidence on a single interface
between positive real impedances `Z₀` and `Z₂`. -/
theorem reflectance_add_transmittance_one_normal_p (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    reflectance (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) 0 +
      transmittance
        (transmissionMatrix 1 (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) (Z₀ : ℂ) (Z₂ : ℂ) 1)
        Z₀ Z₂ 1 1 0 = 1 := by
  have hsum : Z₀ + Z₂ ≠ 0 := (add_pos hZ₀ hZ₂).ne'
  rw [reflectance_one_normal Z₀ Z₂ hZ₀ hZ₂ 0, transmittance_one_normal Z₀ Z₂ hZ₀ hZ₂ 0]
  field_simp [hsum]
  ring

/-- Exact energy conservation `R_s + T_s = 1` for normal incidence on a single interface
between positive real impedances `Z₀` and `Z₂`. -/
theorem reflectance_add_transmittance_one_normal_s (Z₀ Z₂ : ℝ) (hZ₀ : 0 < Z₀) (hZ₂ : 0 < Z₂) :
    reflectance (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) 1 +
      transmittance
        (transmissionMatrix 1 (reflectionMatrix 1 (Z₀ : ℂ) (Z₂ : ℂ) 1 1) (Z₀ : ℂ) (Z₂ : ℂ) 1)
        Z₀ Z₂ 1 1 1 = 1 := by
  have hsum : Z₀ + Z₂ ≠ 0 := (add_pos hZ₀ hZ₂).ne'
  rw [reflectance_one_normal Z₀ Z₂ hZ₀ hZ₂ 1, transmittance_one_normal Z₀ Z₂ hZ₀ hZ₂ 1]
  field_simp [hsum]
  ring

/-! ### Section 6 Source Discrepancy Counterexamples -/

/-- Counterexample to the literal fourth entry of `Ψ_t` in Eq. (39) of the
source paper: for `T = 1`, `Z₀ = Z₂ = 1`, `cosθ₀ = 1`, `cosθ₂ = 1 / 2`, and `s`-polarized unit
incidence (`Eip = 0`, `Eis = 1`), the repaired `transmittedField` (using `cosθ₂`) satisfies the
boundary equation whereas `paperTransmittedFieldLiteral` (using `cosθ₀`) fails it. -/
theorem erratum_eq39_transmittedField_counterexample :
    let T : Matrix (Fin 4) (Fin 4) ℂ := 1
    let Er : Fin 2 → ℂ := reflectionMatrix T 1 1 1 (1 / 2) *ᵥ ![0, 1]
    let Etp : ℂ :=
      1 * (T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1)) 1
    let Ets : ℂ :=
      (T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1)) 2
    reflectionDenom T 1 1 1 (1 / 2) ≠ 0 ∧
      Er = ![0, 1 / 3] ∧
      Etp = 0 ∧
      Ets = 4 / 3 ∧
      transmittedField Etp Ets 1 (1 / 2) =
        T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1) ∧
      paperTransmittedFieldLiteral Etp Ets 1 (1 / 2) 1 ≠
        T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1) := by
  intro T Er Etp Ets
  have hden_val : reflectionDenom T 1 1 1 (1 / 2) = 9 / 4 := by
    simp only [T, reflectionDenom_def, auxPp_def, auxPs_def, auxQp_def, auxQs_def,
      Matrix.one_apply]
    norm_num
  have hdet : reflectionDenom T 1 1 1 (1 / 2) ≠ 0 := by
    rw [hden_val]
    norm_num
  have hEr : Er = ![0, 1 / 3] := by
    ext i
    fin_cases i <;>
      simp only [Er, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        reflectionMatrix_def, hden_val, auxPp_def, auxPs_def, auxQp_def, auxQs_def,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hEtp : Etp = 0 := by
    simp only [Etp, T, hEr, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, incidentField_zero, incidentField_one, incidentField_two,
      incidentField_three, reflectedField_zero, reflectedField_one, reflectedField_two,
      reflectedField_three, Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hEts : Ets = 4 / 3 := by
    simp only [Ets, T, hEr, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, incidentField_zero, incidentField_one, incidentField_two,
      incidentField_three, reflectedField_zero, reflectedField_one, reflectedField_two,
      reflectedField_three, Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hfilm : transmittedField Etp Ets 1 (1 / 2) =
      T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1) :=
    transmittedField_eq_mulVec_of_reflectionMatrix T 0 1 1 1 1 (1 / 2)
      one_ne_zero one_ne_zero hdet
  have hlit : paperTransmittedFieldLiteral Etp Ets 1 (1 / 2) 1 ≠
      T *ᵥ (incidentField 0 1 1 1 + reflectedField (Er 0) (Er 1) 1 1) := by
    intro hbad
    have h3 := congr_fun hbad 3
    simp only [paperTransmittedFieldLiteral_def, quadrivector_three, hEts, hEr, T,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_apply,
      incidentField_zero, incidentField_one, incidentField_two, incidentField_three,
      reflectedField_zero, reflectedField_one, reflectedField_two, reflectedField_three,
      Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    norm_num at h3
  exact ⟨hdet, hEr, hEtp, hEts, hfilm, hlit⟩

/-- Counterexample to the literal `(0, 0)` transmission matrix entry `t_{pp}` in Eq. (47) of the
source paper: for a normal-incidence single interface (`T = 1`,
`cosθ₀ = 1`, `cosθ₂ = 1`) with impedances `Z₀ = 1`, `Z₂ = 2` and `p`-polarized unit incidence
(`Eip = 1`, `Eis = 0`), `transmissionMatrix` recovers the true transmitted amplitude `Etp = 4 / 3`
and satisfies `R_p + T_p = 1`, whereas `paperTransmissionMatrixLiteral` produces `8 / 3` and
violates energy conservation `R_p + T_p ≤ 1`. -/
theorem erratum_eq47_paperTransmissionMatrix_counterexample :
    let T : Matrix (Fin 4) (Fin 4) ℂ := 1
    let r : Matrix (Fin 2) (Fin 2) ℂ := reflectionMatrix T 1 2 1 1
    let Er : Fin 2 → ℂ := r *ᵥ ![1, 0]
    let Etp : ℂ :=
      2 * (T *ᵥ (incidentField 1 0 1 1 + reflectedField (Er 0) (Er 1) 1 1)) 1
    let Ets : ℂ :=
      (T *ᵥ (incidentField 1 0 1 1 + reflectedField (Er 0) (Er 1) 1 1)) 2
    let tRepaired : Matrix (Fin 2) (Fin 2) ℂ := transmissionMatrix T r 1 2 1
    let tLiteral : Matrix (Fin 2) (Fin 2) ℂ := paperTransmissionMatrixLiteral T r 1 2 1
    reflectionDenom T 1 2 1 1 ≠ 0 ∧
      r 0 0 = -1 / 3 ∧
      Etp = 4 / 3 ∧
      transmittedField Etp Ets 2 1 =
        T *ᵥ (incidentField 1 0 1 1 + reflectedField (Er 0) (Er 1) 1 1) ∧
      (tRepaired *ᵥ ![1, 0]) 0 = Etp ∧
      reflectance r 0 + transmittance tRepaired 1 2 1 1 0 = 1 ∧
      (tLiteral *ᵥ ![1, 0]) 0 = 8 / 3 ∧
      (tLiteral *ᵥ ![1, 0]) 0 ≠ Etp ∧
      1 < reflectance r 0 + transmittance tLiteral 1 2 1 1 0 := by
  intro T r Er Etp Ets tRepaired tLiteral
  have hdet : reflectionDenom T 1 2 1 1 ≠ 0 := by
    simpa [T] using reflectionDenom_one_normal_ne_zero 1 2 zero_lt_one (by norm_num)
  have hr : r = Matrix.of ![![(-1 : ℂ) / 3, 0], ![0, 1 / 3]] := by
    have hr1 := reflectionMatrix_one_normal 1 2 zero_lt_one (by norm_num)
    simpa [r, T] using hr1.trans (by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)
  have hr00 : r 0 0 = -1 / 3 := by
    rw [hr]
    norm_num
  have hEr : Er = ![-1 / 3, 0] := by
    ext i
    fin_cases i <;>
      simp only [Er, hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hEtp : Etp = 4 / 3 := by
    simp only [Etp, T, hEr, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, incidentField_zero, incidentField_one, incidentField_two,
      incidentField_three, reflectedField_zero, reflectedField_one, reflectedField_two,
      reflectedField_three, Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hfilm : transmittedField Etp Ets 2 1 =
      T *ᵥ (incidentField 1 0 1 1 + reflectedField (Er 0) (Er 1) 1 1) :=
    transmittedField_eq_mulVec_of_reflectionMatrix T 1 0 1 2 1 1
      one_ne_zero (by norm_num) hdet
  have hrep_mul : (tRepaired *ᵥ ![1, 0]) 0 = Etp := by
    have htm := eq_transmissionMatrix_of_eq T r 1 0 (Er 0) (Er 1) Etp Ets 1 2 1 1
      one_ne_zero (by norm_num) (by ext i; fin_cases i <;> rfl) hfilm
    exact (congr_fun htm 0).symm
  have hcons : reflectance r 0 + transmittance tRepaired 1 2 1 1 0 = 1 := by
    simpa [r, tRepaired, T] using
      reflectance_add_transmittance_one_normal_p 1 2 zero_lt_one (by norm_num)
  have hlit_entries : tLiteral 0 0 = 8 / 3 ∧ tLiteral 1 0 = 0 := by
    constructor <;>
      simp only [tLiteral, paperTransmissionMatrixLiteral_def, T, hr, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hlit_mul : (tLiteral *ᵥ ![1, 0]) 0 = 8 / 3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hlit_entries.1]
    norm_num
  have hlit_ne : (tLiteral *ᵥ ![1, 0]) 0 ≠ Etp := by
    rw [hlit_mul, hEtp]
    norm_num
  have hR : reflectance r 0 = 1 / 9 := by
    have hR1 := reflectance_one_normal 1 2 zero_lt_one (by norm_num) 0
    simpa [r, T] using hR1.trans (by norm_num)
  have hTlit : transmittance tLiteral 1 2 1 1 0 = 32 / 9 := by
    rw [transmittance_def, hlit_entries.1, hlit_entries.2]
    have h83 : (8 / 3 : ℂ) = ((8 / 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [h83, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have hviol : 1 < reflectance r 0 + transmittance tLiteral 1 2 1 1 0 := by
    rw [hR, hTlit]
    norm_num
  exact ⟨hdet, hr00, hEtp, hfilm, hrep_mul, hcons, hlit_mul, hlit_ne, hviol⟩

end Papers.arxiv_2403_00150
