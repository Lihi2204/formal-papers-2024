module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bravetti, Miguel Ángel García
   Ariza, Pablo Padilla, "Asymmetric Relaxations Through the Lens of Information Geometry",
   arXiv:2402.14267 (v2), https://arxiv.org/abs/2402.14267v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14267.DualGeometry
public import Papers.arxiv_2402_14267.IdealGasIsobaric
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Papers.arxiv_2402_14267.GeneralAsymmetry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 2D Hessian Geometry of a Closed Ideal Gas

Formalizes the 2D `(T, -P)` Hessian geometry and Section 5 Eq. `(19)` confirmation
(`drafta.tex:534–539`, Appendix C `drafta.tex:880–959`) of `arXiv:2402.14267v2` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Dual Massieu potential**: `idealGasPsi`, `idealGasPsiCoord`, `idealGasPsi_eq_legendre`,
  `hasFDerivAt_idealGasPsiCoord`, `bregmanDivergence_idealGasPsiCoord_eq_avail`, and
  `contDiffOn_idealGasPsiCoord` on the open equilibrium domain `isOpen_idealGasDomain`.
- **Metric and availability gradient**: `idealGasMetric`, `idealGasMetric_eq_hessMetric`,
  `idealGasMetric_pos`, `idealGasGradNormSq`, `hasFDerivAt_idealGasAvailCoord`, and
  `grad_idealGasAvail_eq`.
- **Corrected Amari–Chentsov cubic form & Eq. `(19)`**: `idealGasAC`,
  `idealGasAC_eq_amariChentsovDual`, `idealGasAC_isobaric`, and
  `idealGas_isobaric_via_general_thm2`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2402_14267

section IdealGasHessian2D

/-- Massieu potential `ψ(T, -P) = T S - P V - U` of a closed ideal gas in `(T, P)` variables
(`arXiv:2402.14267v2`, Sec. 2 & App. C). -/
noncomputable def idealGasPsi (c N₀ kB Tq Pq T P : ℝ) : ℝ :=
  N₀ * kB * T * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq) - (c + 1))

/-- Definitional unfolding of `idealGasPsi`. -/
theorem idealGasPsi_def (c N₀ kB Tq Pq T P : ℝ) :
    idealGasPsi c N₀ kB Tq Pq T P =
      N₀ * kB * T * ((c + 1) * Real.log (T / Tq) - Real.log (P / Pq) - (c + 1)) := by
  rw [idealGasPsi]

/-- Dual-coordinate Massieu potential `ψ̃(η) = ψ(η.1, -η.2)` on `η = (T, -P) ∈ (0, ∞) × (-∞, 0)`
(`arXiv:2402.14267v2`, App. C). -/
noncomputable def idealGasPsiCoord (c N₀ kB Tq Pq : ℝ) (η : ℝ × ℝ) : ℝ :=
  idealGasPsi c N₀ kB Tq Pq η.1 (-η.2)

/-- Definitional unfolding of `idealGasPsiCoord`. -/
theorem idealGasPsiCoord_def (c N₀ kB Tq Pq : ℝ) (η : ℝ × ℝ) :
    idealGasPsiCoord c N₀ kB Tq Pq η = idealGasPsi c N₀ kB Tq Pq η.1 (-η.2) := by
  rw [idealGasPsiCoord]

/-- Legendre transform identity `ψ(T, -P) = T S - P V - U` (`arXiv:2402.14267v2`, App. C). -/
theorem idealGasPsi_eq_legendre (c N₀ kB Tq Pq : ℝ) {T P : ℝ} (hP : 0 < P) :
    idealGasPsi c N₀ kB Tq Pq T P =
      T * idealGasS c N₀ kB Tq Pq T P - P * idealGasV N₀ kB T P - idealGasU c N₀ kB T := by
  rw [idealGasPsi_def, idealGasS_def, idealGasV_def, idealGasU_def]
  field_simp [hP.ne']
  ring

private noncomputable def fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private noncomputable def sndL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def form11 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fstL.smulRight fstL
private noncomputable def form12 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := fstL.smulRight sndL
private noncomputable def form21 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := sndL.smulRight fstL
private noncomputable def form22 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := sndL.smulRight sndL

/-- The equilibrium parameter domain `{(T, -P) | 0 < T ∧ -P < 0}` is open in `ℝ × ℝ`. -/
theorem isOpen_idealGasDomain : IsOpen {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)

/-- First derivative `Dψ̃((T, -P)) = S dT + V d(-P)` (`arXiv:2402.14267v2`, Sec. 2 & App. C). -/
theorem hasFDerivAt_idealGasPsiCoord (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    HasFDerivAt (idealGasPsiCoord c N₀ kB Tq Pq)
      (idealGasS c N₀ kB Tq Pq T P • ContinuousLinearMap.fst ℝ ℝ ℝ +
        idealGasV N₀ kB T P • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, -P) := by
  let p : ℝ × ℝ := (T, -P)
  have h1 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.1) fstL p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.2) sndL p := hasFDerivAt_snd
  have hlogT : HasFDerivAt (fun η : ℝ × ℝ ↦ Real.log (η.1 / Tq)) (T⁻¹ • fstL) p := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (x / Tq)) T⁻¹ T := by
      have h := ((hasDerivAt_id T).div_const Tq).log (div_pos hT hTq).ne'
      exact h.congr_deriv (by simp only [id_eq]; field_simp [hTq.ne', hT.ne'])
    exact hd.comp_hasFDerivAt p h1
  have hlogP : HasFDerivAt (fun η : ℝ × ℝ ↦ Real.log (-η.2 / Pq)) ((-P⁻¹) • sndL) p := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (-y / Pq)) (-P⁻¹) (-P) := by
      have h := ((hasDerivAt_id (-P)).neg.div_const Pq).log (by simp [(div_pos hP hPq).ne'])
      exact h.congr_deriv (by dsimp; field_simp [hPq.ne', hP.ne'])
    exact hd.comp_hasFDerivAt p h2
  have hlin : HasFDerivAt (fun η : ℝ × ℝ ↦ N₀ * kB * η.1) ((N₀ * kB) • fstL) p :=
    (h1.const_mul (N₀ * kB)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [fstL, mul_assoc])
  have hfac : HasFDerivAt
      (fun η : ℝ × ℝ ↦ (c + 1) * Real.log (η.1 / Tq) - Real.log (-η.2 / Pq) - (c + 1))
      (((c + 1) * T⁻¹) • fstL - (-P⁻¹) • sndL) p := by
    refine (((hlogT.const_mul (c + 1)).sub hlogP).sub_const (c + 1)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [fstL, sndL, smul_eq_mul]
    ring
  refine ((hlin.mul hfac).congr_of_eventuallyEq
    (Eventually.of_forall fun η ↦ ?_)).congr_fderiv ?_
  · simp [idealGasPsiCoord_def, idealGasPsi_def, mul_assoc]
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [p, fstL, sndL, smul_eq_mul, idealGasS_def, idealGasV_def, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    field_simp [hT.ne', hP.ne']
    ring

/-- **Dual Bregman divergence equals ideal gas availability**
(`bregmanDivergence ψ̃ (Tq, -Pq) (T, -P) = idealGasAvail c N₀ kB Tq Pq T P`). -/
theorem bregmanDivergence_idealGasPsiCoord_eq_avail (c N₀ kB : ℝ) {Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    bregmanDivergence (idealGasPsiCoord c N₀ kB Tq Pq) (Tq, -Pq) (T, -P) =
      idealGasAvail c N₀ kB Tq Pq T P := by
  rw [bregmanDivergence_def, (hasFDerivAt_idealGasPsiCoord c N₀ kB Tq Pq hTq hPq hT hP).fderiv,
    idealGasPsiCoord_def, idealGasPsiCoord_def, neg_neg, neg_neg,
    idealGasPsi_def, idealGasPsi_eq_legendre c N₀ kB Tq Pq hP]
  simp only [Prod.mk_sub_mk, sub_neg_eq_add, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, div_self hTq.ne', div_self hPq.ne',
    Real.log_one, mul_zero, sub_zero, zero_sub]
  rw [idealGasAvail_eq_energy_form]
  ring

/-- `idealGasPsiCoord` is `C³` on the open equilibrium domain `{η | 0 < η.1 ∧ η.2 < 0}`. -/
theorem contDiffOn_idealGasPsiCoord (c N₀ kB : ℝ) {Tq Pq : ℝ} (hTq : 0 < Tq) (hPq : 0 < Pq) :
    ContDiffOn ℝ 3 (idealGasPsiCoord c N₀ kB Tq Pq) {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := by
  have h1 : ContDiffOn ℝ 3 (fun η : ℝ × ℝ ↦ N₀ * kB * η.1) {η | 0 < η.1 ∧ η.2 < 0} :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  have hlogT : ContDiffOn ℝ 3 (fun η : ℝ × ℝ ↦ Real.log (η.1 / Tq)) {η | 0 < η.1 ∧ η.2 < 0} :=
    ((contDiff_fst.div_const Tq).contDiffOn).log fun η hη ↦ (div_pos hη.1 hTq).ne'
  have hlogP :
      ContDiffOn ℝ 3 (fun η : ℝ × ℝ ↦ Real.log (-η.2 / Pq)) {η | 0 < η.1 ∧ η.2 < 0} :=
    ((contDiff_snd.neg.div_const Pq).contDiffOn).log fun η hη ↦
      (div_pos (neg_pos.mpr hη.2) hPq).ne'
  have hfac : ContDiffOn ℝ 3
      (fun η : ℝ × ℝ ↦ (c + 1) * Real.log (η.1 / Tq) - Real.log (-η.2 / Pq) - (c + 1))
      {η | 0 < η.1 ∧ η.2 < 0} :=
    (((contDiffOn_const.mul hlogT).sub hlogP).sub contDiffOn_const)
  refine (h1.mul hfac).congr fun η _ ↦ ?_
  simp [idealGasPsiCoord_def, idealGasPsi_def]

/-- Ideal gas thermodynamic metric in `(T, P)` variables (`arXiv:2402.14267v2`, App. C). -/
noncomputable def idealGasMetric (c N₀ kB T P uT uP vT vP : ℝ) : ℝ :=
  N₀ * kB * (((c + 1) / T) * uT * vT - (uT * vP + uP * vT) / P + (T / P ^ 2) * uP * vP)

/-- Definitional unfolding of `idealGasMetric`. -/
theorem idealGasMetric_def (c N₀ kB T P uT uP vT vP : ℝ) :
    idealGasMetric c N₀ kB T P uT uP vT vP =
      N₀ * kB * (((c + 1) / T) * uT * vT - (uT * vP + uP * vT) / P +
        (T / P ^ 2) * uP * vP) := by
  rw [idealGasMetric]

private lemma fderiv_idealGasPsiCoord_eventuallyEq (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    fderiv ℝ (idealGasPsiCoord c N₀ kB Tq Pq) =ᶠ[𝓝 (T, -P)]
      fun η : ℝ × ℝ ↦
        (N₀ * kB * ((c + 1) * Real.log (η.1 / Tq) - Real.log (-η.2 / Pq))) • fstL +
          (-(N₀ * kB * η.1) / η.2) • sndL := by
  filter_upwards [isOpen_idealGasDomain.mem_nhds ⟨hT, neg_lt_zero.mpr hP⟩] with η hη
  have hPη : 0 < -η.2 := neg_pos.mpr hη.2
  have hfd := (hasFDerivAt_idealGasPsiCoord c N₀ kB Tq Pq hTq hPq hη.1 hPη).fderiv
  rw [show (η.1, - -η.2) = η by ext <;> simp] at hfd
  rw [hfd]
  congr 1
  · simp [idealGasS_def, fstL]
  · simp only [idealGasV_def, sndL]
    congr 1
    field_simp [hη.2.ne]

private lemma hasFDerivAt_fderiv_idealGasPsiCoord (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    HasFDerivAt (fderiv ℝ (idealGasPsiCoord c N₀ kB Tq Pq))
      (((c + 1) * N₀ * kB / T) • form11 + (N₀ * kB / P) • (form12 + form21) +
        (N₀ * kB * T / P ^ 2) • form22) (T, -P) := by
  let p : ℝ × ℝ := (T, -P)
  have h1 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.1) fstL p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.2) sndL p := hasFDerivAt_snd
  have hlogT : HasFDerivAt (fun η : ℝ × ℝ ↦ Real.log (η.1 / Tq)) (T⁻¹ • fstL) p := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (x / Tq)) T⁻¹ T := by
      have h := ((hasDerivAt_id T).div_const Tq).log (div_pos hT hTq).ne'
      exact h.congr_deriv (by simp only [id_eq]; field_simp [hTq.ne', hT.ne'])
    exact hd.comp_hasFDerivAt p h1
  have hlogP : HasFDerivAt (fun η : ℝ × ℝ ↦ Real.log (-η.2 / Pq)) ((-P⁻¹) • sndL) p := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.log (-y / Pq)) (-P⁻¹) (-P) := by
      have h := ((hasDerivAt_id (-P)).neg.div_const Pq).log (by simp [(div_pos hP hPq).ne'])
      exact h.congr_deriv (by dsimp; field_simp [hPq.ne', hP.ne'])
    exact hd.comp_hasFDerivAt p h2
  have hG1 : HasFDerivAt
      (fun η : ℝ × ℝ ↦ N₀ * kB * ((c + 1) * Real.log (η.1 / Tq) - Real.log (-η.2 / Pq)))
      (((c + 1) * N₀ * kB / T) • fstL + (N₀ * kB / P) • sndL) p := by
    refine (((hlogT.const_mul (c + 1)).sub hlogP).const_mul (N₀ * kB)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [fstL, sndL, smul_eq_mul]
    field_simp [hT.ne', hP.ne']
  have hG2 : HasFDerivAt (fun η : ℝ × ℝ ↦ -(N₀ * kB * η.1) / η.2)
      ((N₀ * kB / P) • fstL + (N₀ * kB * T / P ^ 2) • sndL) p := by
    have hinv2 : HasFDerivAt (fun η : ℝ × ℝ ↦ (η.2)⁻¹) ((-(P ^ 2)⁻¹) • sndL) p := by
      have hd : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(P ^ 2)⁻¹) (-P) :=
        ((hasDerivAt_id (-P)).inv (by simp [hP.ne'])).congr_deriv (by simp [div_eq_mul_inv])
      exact hd.comp_hasFDerivAt p h2
    refine (((h1.const_mul (-(N₀ * kB))).mul hinv2).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ by simp [div_eq_mul_inv, mul_assoc])).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [p, add_apply, smul_apply, fstL, sndL, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hP.ne']
    ring
  refine ((hG1.smul_const fstL).add (hG2.smul_const sndL)).congr_of_eventuallyEq
    (fderiv_idealGasPsiCoord_eventuallyEq c N₀ kB Tq Pq hTq hPq hT hP) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, form11, form12,
    form21, form22, fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- The Hessian metric of `idealGasPsiCoord` at `(T, -P)` equals `idealGasMetric`
(`arXiv:2402.14267v2`, App. C). -/
theorem idealGasMetric_eq_hessMetric (c N₀ kB : ℝ) {Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) (uT uP vT vP : ℝ) :
    hessMetric (idealGasPsiCoord c N₀ kB Tq Pq) (T, -P) (uT, -uP) (vT, -vP) =
      idealGasMetric c N₀ kB T P uT uP vT vP := by
  rw [hessMetric_def, (hasFDerivAt_fderiv_idealGasPsiCoord c N₀ kB Tq Pq hTq hPq hT hP).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, form11, form12,
    form21, form22, fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, idealGasMetric_def]
  field_simp [hT.ne', hP.ne']
  ring

/-- Positive definiteness of the ideal gas thermodynamic metric `g` (`arXiv:2402.14267v2`,
Sec. 2 & App. C). -/
theorem idealGasMetric_pos {c N₀ kB T P uT uP : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hT : 0 < T) (hP : 0 < P)
    (hu : (uT, uP) ≠ (0, 0)) :
    0 < idealGasMetric c N₀ kB T P uT uP uT uP := by
  have hid : idealGasMetric c N₀ kB T P uT uP uT uP =
      N₀ * kB * ((c / T) * uT ^ 2 + (1 / T) * (uT - (T / P) * uP) ^ 2) := by
    rw [idealGasMetric_def]
    field_simp [hT.ne', hP.ne']
    ring
  rw [hid]
  refine mul_pos (mul_pos hN₀ hkB) ?_
  have h1 : 0 ≤ (c / T) * uT ^ 2 := by positivity
  have h2 : 0 ≤ (1 / T) * (uT - (T / P) * uP) ^ 2 := by positivity
  by_cases huT : uT = 0
  · have huP : uP ≠ 0 := fun h ↦ hu (Prod.ext huT h)
    have hp : 0 < (1 / T) * (uT - (T / P) * uP) ^ 2 := by
      rw [huT, zero_sub, neg_sq]
      exact mul_pos (one_div_pos.mpr hT) (sq_pos_of_ne_zero (mul_ne_zero (div_pos hT hP).ne' huP))
    linarith
  · have hp : 0 < (c / T) * uT ^ 2 := mul_pos (div_pos hc hT) (sq_pos_of_ne_zero huT)
    linarith

/-- Squared norm `‖grad D*_q‖²` in `(T, P)` variables (`arXiv:2402.14267v2`, App. C). -/
noncomputable def idealGasGradNormSq (c N₀ kB Tq Pq T P : ℝ) : ℝ :=
  idealGasMetric c N₀ kB T P (T - Tq) (P - Pq) (T - Tq) (P - Pq)

/-- Definitional unfolding of `idealGasGradNormSq`. -/
theorem idealGasGradNormSq_def (c N₀ kB Tq Pq T P : ℝ) :
    idealGasGradNormSq c N₀ kB Tq Pq T P =
      idealGasMetric c N₀ kB T P (T - Tq) (P - Pq) (T - Tq) (P - Pq) := by
  rw [idealGasGradNormSq]

/-- Fréchet derivative of `η ↦ idealGasAvail c N₀ kB Tq Pq η.1 (-η.2)` at `(T, -P)` equals
`D²ψ̃(T, -P)(T - Tq, -(P - Pq))`, verifying `grad D*_q = (T - Tq) ∂_T + (P - Pq) ∂_P`
(`arXiv:2402.14267v2`, App. C). -/
theorem hasFDerivAt_idealGasAvailCoord (c N₀ kB : ℝ) {Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    HasFDerivAt (fun η : ℝ × ℝ ↦ idealGasAvail c N₀ kB Tq Pq η.1 (-η.2))
      (fderiv ℝ (fderiv ℝ (idealGasPsiCoord c N₀ kB Tq Pq)) (T, -P) (T - Tq, -(P - Pq)))
      (T, -P) := by
  let ψ := idealGasPsiCoord c N₀ kB Tq Pq
  let ηq : ℝ × ℝ := (Tq, -Pq)
  let p : ℝ × ℝ := (T, -P)
  have hp_mem : p ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := ⟨hT, neg_lt_zero.mpr hP⟩
  have hψ3 : ContDiffAt ℝ 3 ψ p :=
    (contDiffOn_idealGasPsiCoord c N₀ kB hTq hPq).contDiffAt (isOpen_idealGasDomain.mem_nhds hp_mem)
  have hψ1 : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
    (hψ3.differentiableAt (by norm_num)).hasFDerivAt
  have hψ2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) p) p :=
    ((hψ3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsub : HasFDerivAt (fun η : ℝ × ℝ ↦ ηq - η) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_const ηq p).sub (hasFDerivAt_id p) |>.congr_fderiv (by simp)
  have hpair := hψ2.clm_apply hsub
  have htot := ((hasFDerivAt_const (ψ ηq) p).sub hψ1).sub hpair
  have hev : (fun η : ℝ × ℝ ↦ ψ ηq - ψ η - fderiv ℝ ψ η (ηq - η)) =ᶠ[𝓝 p]
      fun η : ℝ × ℝ ↦ idealGasAvail c N₀ kB Tq Pq η.1 (-η.2) := by
    filter_upwards [isOpen_idealGasDomain.mem_nhds hp_mem] with η hη
    have h1 := bregmanDivergence_idealGasPsiCoord_eq_avail c N₀ kB hTq hPq hη.1 (neg_pos.mpr hη.2)
    rw [bregmanDivergence_def] at h1
    simpa [ψ, ηq, neg_neg] using h1
  refine (htot.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hsym := (hψ3.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num)
  rw [show ηq - p = -(p - ηq) by abel, map_neg]
  simp only [sub_apply, add_apply, neg_apply, zero_sub, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, map_neg]
  rw [hsym.eq v (p - ηq)]
  have hp_sub : p - ηq = (T - Tq, -(P - Pq)) := by ext <;> simp [p, ηq]; ring
  rw [hp_sub]
  ring

/-- Directional derivative of ideal gas availability agrees with the Hessian metric pairing against
`(T - Tq) ∂_T + (P - Pq) ∂_P` (`arXiv:2402.14267v2`, App. C). -/
theorem grad_idealGasAvail_eq (c N₀ kB : ℝ) {Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) (vT vP : ℝ) :
    hessMetric (idealGasPsiCoord c N₀ kB Tq Pq) (T, -P) (T - Tq, -(P - Pq)) (vT, -vP) =
      fderiv ℝ (fun η : ℝ × ℝ ↦ idealGasAvail c N₀ kB Tq Pq η.1 (-η.2)) (T, -P) (vT, -vP) := by
  rw [(hasFDerivAt_idealGasAvailCoord c N₀ kB hTq hPq hT hP).fderiv, hessMetric_def]

/-- Corrected Amari–Chentsov cubic form of a closed ideal gas (`arXiv:2402.14267v2`, Eq. `(23)`
with the missing factor `3` on `dT dP²` restored). -/
noncomputable def idealGasAC (c N₀ kB T P uT uP : ℝ) : ℝ :=
  N₀ * kB *
    (((c + 1) / T ^ 2) * uT ^ 3 - 3 * (1 / P ^ 2) * uT * uP ^ 2 + (2 * T / P ^ 3) * uP ^ 3)

/-- Definitional unfolding of `idealGasAC`. -/
theorem idealGasAC_def (c N₀ kB T P uT uP : ℝ) :
    idealGasAC c N₀ kB T P uT uP =
      N₀ * kB * (((c + 1) / T ^ 2) * uT ^ 3 - 3 * (1 / P ^ 2) * uT * uP ^ 2 +
        (2 * T / P ^ 3) * uP ^ 3) := by
  rw [idealGasAC]

private lemma secondFDeriv_idealGasPsiCoord_eventuallyEq (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    fderiv ℝ (fderiv ℝ (idealGasPsiCoord c N₀ kB Tq Pq)) =ᶠ[𝓝 (T, -P)]
      fun η : ℝ × ℝ ↦
        ((c + 1) * N₀ * kB / η.1) • form11 + (-(N₀ * kB) / η.2) • (form12 + form21) +
          (N₀ * kB * η.1 / η.2 ^ 2) • form22 := by
  filter_upwards [isOpen_idealGasDomain.mem_nhds ⟨hT, neg_lt_zero.mpr hP⟩] with η hη
  have hPη : 0 < -η.2 := neg_pos.mpr hη.2
  have hfd := (hasFDerivAt_fderiv_idealGasPsiCoord c N₀ kB Tq Pq hTq hPq hη.1 hPη).fderiv
  rw [show (η.1, - -η.2) = η by ext <;> simp] at hfd
  rw [hfd]
  congr 1
  · congr 1
    congr 1
    field_simp [hη.2.ne]
  · congr 1
    field_simp [hη.2.ne]

private lemma hasFDerivAt_secondFDeriv_idealGasPsiCoord (c N₀ kB Tq Pq : ℝ) {T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ (idealGasPsiCoord c N₀ kB Tq Pq)))
      (((-((c + 1) * N₀ * kB / T ^ 2)) • fstL).smulRight form11 +
        (((N₀ * kB / P ^ 2) • sndL).smulRight (form12 + form21)) +
        (((N₀ * kB / P ^ 2) • fstL + (2 * N₀ * kB * T / P ^ 3) • sndL).smulRight form22))
      (T, -P) := by
  let p : ℝ × ℝ := (T, -P)
  have h1 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.1) fstL p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun η : ℝ × ℝ ↦ η.2) sndL p := hasFDerivAt_snd
  have hH11 : HasFDerivAt (fun η : ℝ × ℝ ↦ (c + 1) * N₀ * kB / η.1)
      ((-((c + 1) * N₀ * kB / T ^ 2)) • fstL) p := by
    have hd : HasDerivAt (fun x : ℝ ↦ (c + 1) * N₀ * kB / x)
        (-((c + 1) * N₀ * kB / T ^ 2)) T := by
      have h := ((hasDerivAt_id T).inv hT.ne').const_mul ((c + 1) * N₀ * kB)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv])).congr_deriv (by simp; ring)
    exact (hd.comp_hasFDerivAt p h1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [fstL, smul_eq_mul])
  have hH12 : HasFDerivAt (fun η : ℝ × ℝ ↦ -(N₀ * kB) / η.2)
      ((N₀ * kB / P ^ 2) • sndL) p := by
    have hd : HasDerivAt (fun y : ℝ ↦ -(N₀ * kB) / y) (N₀ * kB / P ^ 2) (-P) := by
      have h := ((hasDerivAt_id (-P)).inv (by simp [hP.ne'])).const_mul (-(N₀ * kB))
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [div_eq_mul_inv])).congr_deriv (by simp; ring)
    exact (hd.comp_hasFDerivAt p h2).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [sndL, smul_eq_mul])
  have hH22 : HasFDerivAt (fun η : ℝ × ℝ ↦ N₀ * kB * η.1 / η.2 ^ 2)
      ((N₀ * kB / P ^ 2) • fstL + (2 * N₀ * kB * T / P ^ 3) • sndL) p := by
    have hsq : HasFDerivAt (fun η : ℝ × ℝ ↦ η.2 ^ 2) ((-2 * P) • sndL) p := by
      refine (h2.pow 2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [p, sndL, smul_eq_mul]
    have hp2_sq : p.2 ^ 2 ≠ 0 := by
      dsimp [p]
      rw [neg_sq]
      exact pow_ne_zero 2 hP.ne'
    have hinvSq : HasFDerivAt (fun η : ℝ × ℝ ↦ (η.2 ^ 2)⁻¹) ((2 / P ^ 3) • sndL) p := by
      refine ((hasDerivAt_inv hp2_sq).comp_hasFDerivAt p hsq).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [p, smul_apply, sndL, ContinuousLinearMap.coe_snd', smul_eq_mul, neg_sq]
      field_simp [hP.ne']
    refine (((h1.const_mul (N₀ * kB)).mul hinvSq).congr_of_eventuallyEq
      (Eventually.of_forall fun η ↦ by simp [div_eq_mul_inv, mul_assoc])).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [p, add_apply, smul_apply, fstL, sndL, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, neg_sq]
    field_simp [hP.ne']
    ring
  exact (((hH11.smul_const form11).add (hH12.smul_const (form12 + form21))).add
    (hH22.smul_const form22)).congr_of_eventuallyEq
      (secondFDeriv_idealGasPsiCoord_eventuallyEq c N₀ kB Tq Pq hTq hPq hT hP)

/-- The corrected 2D ideal gas Amari–Chentsov form matches `amariChentsovDual` of
`idealGasPsiCoord` (`arXiv:2402.14267v2`, Eq. `(23)`). -/
theorem idealGasAC_eq_amariChentsovDual (c N₀ kB : ℝ) {Tq Pq T P : ℝ}
    (hTq : 0 < Tq) (hPq : 0 < Pq) (hT : 0 < T) (hP : 0 < P) (uT uP : ℝ) :
    idealGasAC c N₀ kB T P uT uP =
      amariChentsovDual (idealGasPsiCoord c N₀ kB Tq Pq) (T, -P)
        (uT, -uP) (uT, -uP) (uT, -uP) := by
  rw [amariChentsovDual_def, thirdFDeriv_def,
    (hasFDerivAt_secondFDeriv_idealGasPsiCoord c N₀ kB Tq Pq hTq hPq hT hP).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, form11, form12,
    form21, form22, fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, idealGasAC_def]
  field_simp [hT.ne', hP.ne']
  ring

/-- Isobaric specialization `uP = 0` recovers `((c + 1) N₀ k_B / T²) uT³` (`Eq. (19)`). -/
theorem idealGasAC_isobaric (c N₀ kB T P uT : ℝ) :
    idealGasAC c N₀ kB T P uT 0 = ((c + 1) * N₀ * kB / T ^ 2) * uT ^ 3 := by
  rw [idealGasAC_def]
  ring

/-- **Section 5 Eq. `(19)` confirmation via Theorem 2**: specializing `asymmetric_relaxation_dual`
to constant pressure `P = P_q` re-proves Proposition 1 (`arXiv:2402.14267v2`, Sec. 5,
`drafta.tex:534–539`). -/
theorem idealGas_isobaric_via_general_thm2 {c N₀ kB Tq Pq lam T₀minus T₀plus : ℝ}
    (hc : 0 < c) (hN₀ : 0 < N₀) (hkB : 0 < kB) (hTq : 0 < Tq) (hPq : 0 < Pq) (hlam : 0 < lam)
    (hT₀minus_pos : 0 < T₀minus) (hT₀minus_lt : T₀minus < Tq) (hT₀plus_gt : Tq < T₀plus)
    (h_init : idealGasAvail c N₀ kB Tq Pq T₀plus Pq =
      idealGasAvail c N₀ kB Tq Pq T₀minus Pq) :
    ∀ t : ℝ, 0 < t →
      idealGasAvail c N₀ kB Tq Pq (isobaricTemp Tq T₀minus lam t) Pq <
        idealGasAvail c N₀ kB Tq Pq (isobaricTemp Tq T₀plus lam t) Pq := by
  let ψ := idealGasPsiCoord c N₀ kB Tq Pq
  let ηq : ℝ × ℝ := (Tq, -Pq)
  let Tm := isobaricTemp Tq T₀minus lam
  let Tp := isobaricTemp Tq T₀plus lam
  let η₁ : ℝ → ℝ × ℝ := fun t ↦ (Tm t, -Pq)
  let η₂ : ℝ → ℝ × ℝ := fun t ↦ (Tp t, -Pq)
  have hTm_lt : ∀ t : ℝ, Tm t < Tq := fun t ↦ by
    dsimp [Tm]; rw [isobaricTemp_def]
    linarith [mul_pos (sub_pos.mpr hT₀minus_lt) (Real.exp_pos (-lam * t))]
  have hTp_gt : ∀ t : ℝ, Tq < Tp t := fun t ↦ by
    dsimp [Tp]; rw [isobaricTemp_def]
    linarith [mul_pos (sub_pos.mpr hT₀plus_gt) (Real.exp_pos (-lam * t))]
  have hTm_pos : ∀ t ≥ 0, 0 < Tm t := fun t ht ↦ by
    have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [Tm]; rw [isobaricTemp_def, show Tq + (T₀minus - Tq) * Real.exp (-lam * t) =
      Tq * (1 - Real.exp (-lam * t)) + T₀minus * Real.exp (-lam * t) by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hTq.le (sub_nonneg.mpr hexp_le))
      (mul_pos hT₀minus_pos (Real.exp_pos _))
  have hTp_pos : ∀ t : ℝ, 0 < Tp t := fun t ↦ hTq.trans (hTp_gt t)
  have hψcd := contDiffOn_idealGasPsiCoord c N₀ kB hTq hPq
  have hmem₁ : ∀ t ≥ 0, η₁ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := fun t ht ↦
    ⟨hTm_pos t ht, neg_lt_zero.mpr hPq⟩
  have hmem₂ : ∀ t : ℝ, η₂ t ∈ {η : ℝ × ℝ | 0 < η.1 ∧ η.2 < 0} := fun t ↦
    ⟨hTp_pos t, neg_lt_zero.mpr hPq⟩
  have hcont_iso : ∀ T₀, Continuous (isobaricTemp Tq T₀ lam) := fun T₀ ↦ by
    rw [show isobaricTemp Tq T₀ lam = fun t ↦ Tq + (T₀ - Tq) * Real.exp (-lam * t) from
      funext fun t ↦ isobaricTemp_def Tq T₀ lam t]
    exact continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hη₁_ode : ∀ t > 0, HasDerivAt η₁ (-lam • (η₁ t - ηq)) t := fun t _ ↦ by
    refine (((hasDerivAt_isobaricTemp Tq T₀minus lam t).hasFDerivAt.prodMk
      (hasDerivAt_const t (-Pq)).hasFDerivAt).hasDerivAt).congr_deriv ?_
    ext <;> simp [η₁, ηq, Tm, smul_eq_mul]
  have hη₂_ode : ∀ t > 0, HasDerivAt η₂ (-lam • (η₂ t - ηq)) t := fun t _ ↦ by
    refine (((hasDerivAt_isobaricTemp Tq T₀plus lam t).hasFDerivAt.prodMk
      (hasDerivAt_const t (-Pq)).hasFDerivAt).hasDerivAt).congr_deriv ?_
    ext <;> simp [η₂, ηq, Tp, smul_eq_mul]
  have htend_iso : ∀ T₀, Tendsto (isobaricTemp Tq T₀ lam) atTop (𝓝 Tq) := fun T₀ ↦ by
    have hexp : Tendsto (fun t ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := Tq)).add (hexp.const_mul (T₀ - Tq))).congr fun t ↦
        (isobaricTemp_def Tq T₀ lam t).symm
  have hψq : ContDiffAt ℝ 1 ψ ηq :=
    (hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds ⟨hTq, neg_lt_zero.mpr hPq⟩)).of_le
      (by norm_num)
  have htend₁ := tendsto_bregmanDivergence_right_of_tendsto hψq
    (((htend_iso T₀minus).prodMk (tendsto_const_nhds (x := -Pq))).mono_right nhds_prod_eq.ge)
  have htend₂ := tendsto_bregmanDivergence_right_of_tendsto hψq
    (((htend_iso T₀plus).prodMk (tendsto_const_nhds (x := -Pq))).mono_right nhds_prod_eq.ge)
  have h_dual := asymmetric_relaxation_dual hlam
    ((hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₁ 0 le_rfl))).of_le (by norm_num))
    ((hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₂ 0))).of_le (by norm_num))
    (fun t ht ↦ hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₁ t ht.le)))
    (fun t _ ↦ hψcd.contDiffAt (isOpen_idealGasDomain.mem_nhds (hmem₂ t)))
    ((hcont_iso T₀minus).prodMk continuous_const).continuousOn
    ((hcont_iso T₀plus).prodMk continuous_const).continuousOn
    hη₁_ode hη₂_ode
    (by
      dsimp [η₁, η₂, ηq, Tm, Tp]
      rw [isobaricTemp_zero, isobaricTemp_zero,
        bregmanDivergence_idealGasPsiCoord_eq_avail c N₀ kB hTq hPq hT₀minus_pos hPq,
        bregmanDivergence_idealGasPsiCoord_eq_avail c N₀ kB hTq hPq
          (hTq.trans hT₀plus_gt) hPq, h_init])
    (by simpa using htend₂.sub htend₁)
    (fun t ht heq ↦ by
      have hd₁ : deriv η₁ t = (-lam * (Tm t - Tq), -0) := by
        rw [(hη₁_ode t ht).deriv]; ext <;> simp [η₁, ηq, Tm, smul_eq_mul]
      have hd₂ : deriv η₂ t = (-lam * (Tp t - Tq), -0) := by
        rw [(hη₂_ode t ht).deriv]; ext <;> simp [η₂, ηq, Tp, smul_eq_mul]
      rw [hd₁, hd₂] at heq ⊢
      rw [idealGasMetric_eq_hessMetric c N₀ kB hTq hPq (hTp_pos t) hPq,
        idealGasMetric_eq_hessMetric c N₀ kB hTq hPq (hTm_pos t ht.le) hPq] at heq
      have heq' : (Tp t - Tq) ^ 2 / Tp t = (Tm t - Tq) ^ 2 / Tm t := by
        simp only [idealGasMetric_def, mul_zero, zero_mul, add_zero] at heq
        have hpos_pref : 0 < N₀ * kB * (c + 1) * lam ^ 2 := by positivity
        have h1 : N₀ * kB * (c + 1) * lam ^ 2 * ((Tp t - Tq) ^ 2 / Tp t) =
            N₀ * kB * (c + 1) * lam ^ 2 * ((Tm t - Tq) ^ 2 / Tm t) := by
          linear_combination heq
        exact mul_left_cancel₀ hpos_pref.ne' h1
      have hprod : Tp t * Tm t = Tq ^ 2 := by
        have hdiff_ne : Tp t - Tm t ≠ 0 := sub_ne_zero.mpr (by linarith [hTm_lt t, hTp_gt t])
        have hmul := (div_eq_div_iff (hTp_pos t).ne' (hTm_pos t ht.le).ne').mp heq'
        have hfac : (Tp t - Tm t) * (Tp t * Tm t - Tq ^ 2) = 0 := by linear_combination hmul
        linarith [(mul_eq_zero.mp hfac).resolve_left hdiff_ne]
      rw [← idealGasAC_eq_amariChentsovDual c N₀ kB hTq hPq (hTp_pos t) hPq,
        ← idealGasAC_eq_amariChentsovDual c N₀ kB hTq hPq (hTm_pos t ht.le) hPq,
        idealGasAC_isobaric, idealGasAC_isobaric]
      have hcrit := (idealGas_amariChentsov_critical_neg hc hN₀ hkB hTq hlam
        hT₀minus_lt hT₀plus_gt hprod).2
      linarith [show ((c + 1) * N₀ * kB / Tp t ^ 2) * (-lam * (Tp t - Tq)) ^ 3 -
          ((c + 1) * N₀ * kB / Tm t ^ 2) * (-lam * (Tm t - Tq)) ^ 3 =
          (c + 1) * N₀ * kB * ((-lam * (Tp t - Tq)) ^ 3 / Tp t ^ 2 -
            (-lam * (Tm t - Tq)) ^ 3 / Tm t ^ 2) by ring])
  intro t ht
  have h_res := h_dual t ht
  dsimp [η₁, η₂, ηq, Tm, Tp] at h_res
  rwa [bregmanDivergence_idealGasPsiCoord_eq_avail c N₀ kB hTq hPq (hTm_pos t ht.le) hPq,
    bregmanDivergence_idealGasPsiCoord_eq_avail c N₀ kB hTq hPq (hTp_pos t) hPq] at h_res

end IdealGasHessian2D

end Papers.arxiv_2402_14267
