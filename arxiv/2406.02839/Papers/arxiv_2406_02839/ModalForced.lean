

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Beom Kwon, Arun Prakash, "Scalar
   auxiliary variable (SAV) stabilization of implicit-explicit (IMEX) time integration schemes
   for nonlinear structural dynamics", arXiv:2406.02839, https://arxiv.org/abs/2406.02839, DOI:
   https://doi.org/10.1002/nme.7660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2406_02839.Scheme

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Modal Forced SDOF Analytical Solution and Local Truncation Error Leading Coefficients

Exact analytical theory of the sinusoidally forced damped single-degree-of-freedom (SDOF) modal
oscillator and exact initial-value higher-derivative / local truncation error (LTE) leading
coefficients for orders $1 \le k \le 5$ in Kwon and Prakash (2024), *Scalar auxiliary variable
(SAV) stabilization of implicit-explicit (IMEX) time integration schemes for nonlinear structural
dynamics* (`ch-4thObjective-2SAV.tex`, Section 2.3 lines 447--470,
and `ap-4thObjective-Appendix_LTE_forced.tex`, Appendix A).

## Main declarations

* **Modal SDOF structural matrices and sinusoidal forcing**:
  `Papers.arxiv_2406_02839.modalMass`, `Papers.arxiv_2406_02839.modalMass_posDef`,
  `Papers.arxiv_2406_02839.modalDamping`, `Papers.arxiv_2406_02839.modalDamping_posSemidef`,
  `Papers.arxiv_2406_02839.modalStiffness`, `Papers.arxiv_2406_02839.modalStiffness_posSemidef`,
  `Papers.arxiv_2406_02839.modalStiffness_posDef`, `Papers.arxiv_2406_02839.modalSinForce`,
  `Papers.arxiv_2406_02839.contDiff_modalSinForce`,
  `Papers.arxiv_2406_02839.satisfiesStructuralODEAt_modal_iff`.
* **Exact closed-form underdamped forced SDOF solution**:
  `Papers.arxiv_2406_02839.modalDampedFreq`, `Papers.arxiv_2406_02839.modalDampedFreq_pos`,
  `Papers.arxiv_2406_02839.modalDampedFreq_sq`, `Papers.arxiv_2406_02839.modalResonanceDenom`,
  `Papers.arxiv_2406_02839.modalResonanceDenom_nonneg`,
  `Papers.arxiv_2406_02839.modalResonanceDenom_pos`,
  `Papers.arxiv_2406_02839.modalResonanceDenom_pos_of_zeta_ne_zero`,
  `Papers.arxiv_2406_02839.modalForcedCoeffA`, `Papers.arxiv_2406_02839.modalForcedCoeffB`,
  `Papers.arxiv_2406_02839.modalForcedDisp`, `Papers.arxiv_2406_02839.modalForcedVel`,
  `Papers.arxiv_2406_02839.modalForcedAcc`, `Papers.arxiv_2406_02839.modalForcedDispVec`,
  `Papers.arxiv_2406_02839.modalForcedVelVec`, `Papers.arxiv_2406_02839.modalForcedAccVec`,
  `Papers.arxiv_2406_02839.contDiff_modalForcedDisp`,
  `Papers.arxiv_2406_02839.contDiff_modalForcedDispVec`,
  `Papers.arxiv_2406_02839.modalForcedDisp_zero`, `Papers.arxiv_2406_02839.modalForcedVel_zero`,
  `Papers.arxiv_2406_02839.hasDerivAt_modalForcedDisp`,
  `Papers.arxiv_2406_02839.hasDerivAt_modalForcedVel`,
  `Papers.arxiv_2406_02839.modalForced_ode_eq`,
  `Papers.arxiv_2406_02839.isStructuralSolution_modalForced`.
* **ODE derivative recurrence and Appendix A LTE leading coefficients ($1 \le k \le 5$)**:
  `Papers.arxiv_2406_02839.iteratedDeriv_sin_mul_zero`,
  `Papers.arxiv_2406_02839.iteratedDeriv_add_two_of_modal_ode`,
  `Papers.arxiv_2406_02839.modalVelRatio`, `Papers.arxiv_2406_02839.modalDispLeadOne`,
  `Papers.arxiv_2406_02839.modalVelLeadOne`, `Papers.arxiv_2406_02839.modalDispLeadTwo`,
  `Papers.arxiv_2406_02839.modalVelLeadTwo`, `Papers.arxiv_2406_02839.modalDispLeadThree`,
  `Papers.arxiv_2406_02839.modalVelLeadThree`, `Papers.arxiv_2406_02839.modalDispLeadFour`,
  `Papers.arxiv_2406_02839.modalVelLeadFour`, `Papers.arxiv_2406_02839.modalDispLeadFive`,
  `Papers.arxiv_2406_02839.modalDispLeadFivePaper`, `Papers.arxiv_2406_02839.modalVelLeadFive`,
  `Papers.arxiv_2406_02839.modalDispLeadOne_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalVelLeadOne_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalDispLeadTwo_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalVelLeadTwo_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalDispLeadThree_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalVelLeadThree_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalDispLeadFour_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalVelLeadFour_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalDispLeadFive_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalDispLeadFivePaper_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalVelLeadFive_eq_velRatio`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_one`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_velLead_one`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_two`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_velLead_two`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_three`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_velLead_three`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_four`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_velLead_four`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_dispLead_five`,
  `Papers.arxiv_2406_02839.modalForcedDispVec_velLead_five`,
  `Papers.arxiv_2406_02839.modalDispLeadFivePaper_ne_modalDispLeadFive`,
  `Papers.arxiv_2406_02839.modalDispLeadFivePaper_ne_example`.

## Source correspondence

* `ch-4thObjective-2SAV.tex`:
  - `\label{eqn:4thSDOFEqn}` (lines 447--454): `modalMass`, `modalMass_def`, `modalMass_apply_zero`,
    `modalMass_isSymm`, `modalMass_posDef`, `modalDamping`, `modalDamping_def`,
    `modalDamping_apply_zero`, `modalDamping_isSymm`, `modalDamping_posSemidef`, `modalStiffness`,
    `modalStiffness_def`, `modalStiffness_apply_zero`, `modalStiffness_isSymm`,
    `modalStiffness_posSemidef`, `modalStiffness_posDef`, `modalSinForce`, `modalSinForce_def`,
    `modalSinForce_apply_zero`, `contDiff_modalSinForce`, `satisfiesStructuralODEAt_modal_iff`.
  - Lines 455--466 (closed-form forced SDOF response): `modalDampedFreq`, `modalDampedFreq_def`,
    `modalDampedFreq_pos`, `modalDampedFreq_sq`, `modalResonanceDenom`, `modalResonanceDenom_def`,
    `modalResonanceDenom_nonneg`, `modalResonanceDenom_pos`,
    `modalResonanceDenom_pos_of_zeta_ne_zero`, `modalForcedCoeffA`, `modalForcedCoeffA_def`,
    `modalForcedCoeffB`, `modalForcedCoeffB_def`, `modalForcedDisp`, `modalForcedDisp_def`,
    `modalForcedVel`, `modalForcedVel_def`, `modalForcedAcc`, `modalForcedAcc_def`,
    `modalForcedDispVec`, `modalForcedDispVec_def`, `modalForcedDispVec_apply_zero`,
    `modalForcedVelVec`, `modalForcedVelVec_def`, `modalForcedVelVec_apply_zero`,
    `modalForcedAccVec`, `modalForcedAccVec_def`, `modalForcedAccVec_apply_zero`,
    `contDiff_modalForcedDisp`, `contDiff_modalForcedDispVec`, `modalForcedDisp_zero`,
    `modalForcedDispVec_zero`, `hasDerivAt_modalForcedDisp`, `deriv_modalForcedDisp`,
    `hasDerivAt_modalForcedVel`, `deriv_modalForcedVel`, `modalForcedVel_zero`,
    `modalForcedVelVec_zero`, `modalForced_ode_eq`, `isStructuralSolution_modalForced`,
    `hasDerivAt_modalForcedDispVec`, `iteratedDeriv_modalForcedVelVec_eq`.
* `ap-4thObjective-Appendix_LTE_forced.tex`
  (`\label{ap:4thLTEforced}`, lines 1--98):
  - Recurrence and initial forcing derivatives: `iteratedDeriv_sin_mul_zero`,
    `iteratedDeriv_add_two_of_modal_ode`.
  - Velocity-to-displacement ratio $\kappa = v_0 / (\omega_0 u_0)$ (line 98): `modalVelRatio`,
    `modalVelRatio_def`, `mul_modalVelRatio`, `modalVelRatio_ne_zero`, `div_modalVelRatio_self`.
  - Leading LTE coefficients for $k = 1, 2, 3, 4, 5$ (lines 4--97):
    `modalDispLeadOne`..`modalDispLeadFive`, `modalDispLeadFivePaper`,
    `modalVelLeadOne`..`modalVelLeadFive`, their `_def` lemmas, scalar ODE evaluations
    `modalDispLead_one_of_ode`..`modalDispLead_five_of_ode` and
    `modalVelLead_one_of_ode`..`modalVelLead_five_of_ode`, Appendix A $\kappa$-identities
    `modalDispLeadOne_eq_velRatio`..`modalDispLeadFive_eq_velRatio`,
    `modalDispLeadFivePaper_eq_velRatio`,
    `modalVelLeadOne_eq_velRatio`..`modalVelLeadFive_eq_velRatio`, and specialized Euclidean
    evaluations `modalForcedDispVec_dispLead_one`..`modalForcedDispVec_dispLead_five`,
    `modalForcedDispVec_velLead_one`..`modalForcedDispVec_velLead_five`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02839

/-! ### 1. Modal Forced SDOF Structural System -/

private lemma isSymm_matrix_fin_one (c : ℝ) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private lemma posSemidef_matrix_fin_one {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_matrix_fin_one c)) fun x ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Fin.sum_univ_one,
    Matrix.cons_val_zero]
  have hsq : x 0 * (c * x 0) = c * (x 0) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg hc (sq_nonneg (x 0))

private lemma posDef_matrix_fin_one {c : ℝ} (hc : 0 < c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_matrix_fin_one c)) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Fin.sum_univ_one,
    Matrix.cons_val_zero]
  have hsq : x 0 * (c * x 0) = c * (x 0) ^ 2 := by ring
  rw [hsq]
  exact mul_pos hc (sq_pos_of_ne_zero hx0)

private lemma toEuclideanLin_fin_one_single (c x : ℝ) :
    Matrix.toEuclideanLin (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ)
      (EuclideanSpace.single 0 x) = EuclideanSpace.single 0 (c * x) := by
  ext i
  rw [Subsingleton.elim i 0]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, PiLp.single_apply, ↓reduceIte]

private lemma euclideanSpace_single_zero_eq_smul (x : ℝ) :
    EuclideanSpace.single (0 : Fin 1) x = x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

private lemma hasDerivAt_euclideanSpace_single_zero_iff {u : ℝ → ℝ} {u' t : ℝ} :
    HasDerivAt (fun s ↦ EuclideanSpace.single (0 : Fin 1) (u s))
      (EuclideanSpace.single (0 : Fin 1) u') t ↔ HasDerivAt u u' t := by
  constructor
  · intro h
    have h0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2
      (EuclideanSpace.single (0 : Fin 1) (u t)) 0).comp_hasDerivAt t h
    have hfun : ((fun f : EuclideanSpace ℝ (Fin 1) ↦ f.ofLp 0) ∘
        fun s ↦ EuclideanSpace.single (0 : Fin 1) (u s)) = u := by
      ext s
      simp
    rwa [hfun] at h0
  · intro h
    have hfun : (fun s ↦ EuclideanSpace.single (0 : Fin 1) (u s)) =
        fun s ↦ u s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext s i
      rw [euclideanSpace_single_zero_eq_smul]
    rw [hfun, euclideanSpace_single_zero_eq_smul u']
    exact h.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Unit `1 × 1` modal mass matrix `[[1]]` of the normalized SDOF structural oscillator. -/
noncomputable def modalMass : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![1]]

/-- Definitional unfolding of `modalMass`. -/
lemma modalMass_def : modalMass = Matrix.of ![![1]] := rfl

@[simp, grind =]
lemma modalMass_apply_zero : modalMass 0 0 = 1 := rfl

/-- Symmetry of `modalMass`. -/
lemma modalMass_isSymm : modalMass.IsSymm :=
  isSymm_matrix_fin_one 1

/-- Positive definiteness of `modalMass`. -/
theorem modalMass_posDef : modalMass.PosDef :=
  posDef_matrix_fin_one zero_lt_one

/-- Modal `1 × 1` viscous damping matrix `[[2 * ζ * ω0]]` for damping ratio `ζ` and natural
frequency `ω0`. -/
noncomputable def modalDamping (ζ ω0 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![2 * ζ * ω0]]

/-- Definitional unfolding of `modalDamping`. -/
lemma modalDamping_def (ζ ω0 : ℝ) : modalDamping ζ ω0 = Matrix.of ![![2 * ζ * ω0]] := rfl

@[simp, grind =]
lemma modalDamping_apply_zero (ζ ω0 : ℝ) : modalDamping ζ ω0 0 0 = 2 * ζ * ω0 := rfl

/-- Symmetry of `modalDamping`. -/
lemma modalDamping_isSymm (ζ ω0 : ℝ) : (modalDamping ζ ω0).IsSymm :=
  isSymm_matrix_fin_one (2 * ζ * ω0)

/-- Positive semi-definiteness of `modalDamping ζ ω0` for `0 ≤ ζ` and `0 ≤ ω0`. -/
theorem modalDamping_posSemidef {ζ ω0 : ℝ} (hζ : 0 ≤ ζ) (hω0 : 0 ≤ ω0) :
    (modalDamping ζ ω0).PosSemidef :=
  posSemidef_matrix_fin_one (by positivity)

/-- Modal `1 × 1` linear stiffness matrix `[[ω0 ^ 2]]` for natural frequency `ω0`. -/
noncomputable def modalStiffness (ω0 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![ω0 ^ 2]]

/-- Definitional unfolding of `modalStiffness`. -/
lemma modalStiffness_def (ω0 : ℝ) : modalStiffness ω0 = Matrix.of ![![ω0 ^ 2]] := rfl

@[simp, grind =]
lemma modalStiffness_apply_zero (ω0 : ℝ) : modalStiffness ω0 0 0 = ω0 ^ 2 := rfl

/-- Symmetry of `modalStiffness`. -/
lemma modalStiffness_isSymm (ω0 : ℝ) : (modalStiffness ω0).IsSymm :=
  isSymm_matrix_fin_one (ω0 ^ 2)

/-- Positive semi-definiteness of `modalStiffness ω0` for all `ω0 : ℝ`. -/
theorem modalStiffness_posSemidef (ω0 : ℝ) : (modalStiffness ω0).PosSemidef :=
  posSemidef_matrix_fin_one (sq_nonneg ω0)

/-- Strict positive definiteness of `modalStiffness ω0` when `ω0 ≠ 0`. -/
theorem modalStiffness_posDef {ω0 : ℝ} (hω0 : ω0 ≠ 0) : (modalStiffness ω0).PosDef :=
  posDef_matrix_fin_one (sq_pos_of_ne_zero hω0)

/-- Sinusoidal modal external forcing `f^{ext}(t) = p0 * sin(ωf * t)` in `EuclideanSpace ℝ (Fin 1)`
with amplitude `p0` and excitation frequency `ωf`. -/
noncomputable def modalSinForce (p0 ωf : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (p0 * Real.sin (ωf * t))

/-- Definitional unfolding of `modalSinForce`. -/
lemma modalSinForce_def (p0 ωf t : ℝ) :
    modalSinForce p0 ωf t = EuclideanSpace.single 0 (p0 * Real.sin (ωf * t)) := rfl

@[simp, grind =]
lemma modalSinForce_apply_zero (p0 ωf t : ℝ) :
    modalSinForce p0 ωf t 0 = p0 * Real.sin (ωf * t) := by
  simp [modalSinForce_def]

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of `modalSinForce p0 ωf`. -/
theorem contDiff_modalSinForce (p0 ωf : ℝ) : ContDiff ℝ ⊤ (modalSinForce p0 ωf) := by
  have hscal : ContDiff ℝ ⊤ (fun t : ℝ ↦ p0 * Real.sin (ωf * t)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hfun : modalSinForce p0 ωf =
      fun t ↦ (p0 * Real.sin (ωf * t)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext t i
    rw [modalSinForce_def, euclideanSpace_single_zero_eq_smul]
  rw [hfun]
  exact hscal.smul (contDiff_const (c := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

/-- Equivalence between `SatisfiesStructuralODEAt` for the `1 × 1` modal system and the scalar
forced damped SDOF differential equation `u' = v`, `v' = a`, and
`a(t) + 2 ζ ω0 v(t) + ω0^2 u(t) = p0 sin(ωf t)`. -/
theorem satisfiesStructuralODEAt_modal_iff (ζ ω0 p0 ωf : ℝ) (u v a : ℝ → ℝ) (t : ℝ) :
    SatisfiesStructuralODEAt modalMass (modalDamping ζ ω0) (modalStiffness ω0) 0
      (modalSinForce p0 ωf)
      (fun s ↦ EuclideanSpace.single 0 (u s))
      (fun s ↦ EuclideanSpace.single 0 (v s))
      (fun s ↦ EuclideanSpace.single 0 (a s)) t ↔
    HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t ∧
      a t + 2 * ζ * ω0 * v t + ω0 ^ 2 * u t = p0 * Real.sin (ωf * t) := by
  rw [satisfiesStructuralODEAt_iff, hasDerivAt_euclideanSpace_single_zero_iff,
    hasDerivAt_euclideanSpace_single_zero_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [modalMass_def, modalDamping_def, modalStiffness_def, modalSinForce_def,
    toEuclideanLin_fin_one_single, toEuclideanLin_fin_one_single, toEuclideanLin_fin_one_single]
  constructor
  · intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
    simpa using h0
  · intro h
    ext i
    fin_cases i
    simpa using h

/-! ### 2. Exact Closed-Form Underdamped Forced Solution -/

/-- Damped natural circular frequency `ω_d = ω0 * sqrt(1 - ζ^2)` of an underdamped SDOF mode. -/
noncomputable def modalDampedFreq (ζ ω0 : ℝ) : ℝ :=
  ω0 * Real.sqrt (1 - ζ ^ 2)

/-- Definitional unfolding of `modalDampedFreq`. -/
lemma modalDampedFreq_def (ζ ω0 : ℝ) : modalDampedFreq ζ ω0 = ω0 * Real.sqrt (1 - ζ ^ 2) := rfl

/-- Strict positivity `0 < modalDampedFreq ζ ω0` in the underdamped regime `0 < ω0` and `|ζ| < 1`.
-/
theorem modalDampedFreq_pos {ζ ω0 : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1) :
    0 < modalDampedFreq ζ ω0 := by
  rw [modalDampedFreq_def]
  have hsq : ζ ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hζ (abs_nonneg ζ) two_ne_zero
  exact mul_pos hω0 (Real.sqrt_pos.mpr (sub_pos.mpr hsq))

/-- Exact square identity `(modalDampedFreq ζ ω0)^2 = ω0^2 * (1 - ζ^2)` for `|ζ| ≤ 1`. -/
theorem modalDampedFreq_sq {ζ ω0 : ℝ} (hζ : |ζ| ≤ 1) :
    (modalDampedFreq ζ ω0) ^ 2 = ω0 ^ 2 * (1 - ζ ^ 2) := by
  rw [modalDampedFreq_def, mul_pow]
  have hle : ζ ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ζ) hζ 2
  rw [Real.sq_sqrt (sub_nonneg.mpr hle)]

/-- Steady-state resonance denominator `η = (ω0^2 - ωf^2)^2 + (2 ζ ω0 ωf)^2` of the sinusoidally
forced SDOF response. -/
noncomputable def modalResonanceDenom (ζ ω0 ωf : ℝ) : ℝ :=
  (ω0 ^ 2 - ωf ^ 2) ^ 2 + (2 * ζ * ω0 * ωf) ^ 2

/-- Definitional unfolding of `modalResonanceDenom`. -/
lemma modalResonanceDenom_def (ζ ω0 ωf : ℝ) :
    modalResonanceDenom ζ ω0 ωf = (ω0 ^ 2 - ωf ^ 2) ^ 2 + (2 * ζ * ω0 * ωf) ^ 2 := rfl

/-- Nonnegativity of `modalResonanceDenom ζ ω0 ωf` for all parameters. -/
lemma modalResonanceDenom_nonneg (ζ ω0 ωf : ℝ) : 0 ≤ modalResonanceDenom ζ ω0 ωf := by
  rw [modalResonanceDenom_def]
  positivity

/-- Strict positivity `0 < modalResonanceDenom ζ ω0 ωf` whenever `0 < ω0` and either damping is
nonzero (`ζ ≠ 0`) or the excitation frequency avoids exact undamped resonance (`ωf^2 ≠ ω0^2`). -/
theorem modalResonanceDenom_pos {ζ ω0 ωf : ℝ} (hω0 : 0 < ω0)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) :
    0 < modalResonanceDenom ζ ω0 ωf := by
  rw [modalResonanceDenom_def]
  by_cases hfreq : ωf ^ 2 = ω0 ^ 2
  · rcases hres with hζ | hne
    · have hωf2 : 0 < ωf ^ 2 := hfreq.symm ▸ sq_pos_of_pos hω0
      have hωf : ωf ≠ 0 := fun h0 ↦ by simp [h0] at hωf2
      have hprod : 2 * ζ * ω0 * ωf ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hζ) hω0.ne') hωf
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hprod)
    · exact absurd hfreq hne
  · have hsub : ω0 ^ 2 - ωf ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hfreq)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hsub) (sq_nonneg _)

/-- Strict positivity `0 < modalResonanceDenom ζ ω0 ωf` for any damped mode (`0 < ω0`, `ζ ≠ 0`). -/
lemma modalResonanceDenom_pos_of_zeta_ne_zero {ζ ω0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : ζ ≠ 0) :
    0 < modalResonanceDenom ζ ω0 ωf :=
  modalResonanceDenom_pos hω0 (Or.inl hζ)

/-- Transient cosine amplitude `A_f = u0 + 2 (p0 / η) ζ ω0 ωf` of the forced SDOF response. -/
noncomputable def modalForcedCoeffA (ζ ω0 p0 ωf u0 : ℝ) : ℝ :=
  u0 + 2 * (p0 / modalResonanceDenom ζ ω0 ωf) * ζ * ω0 * ωf

/-- Definitional unfolding of `modalForcedCoeffA`. -/
lemma modalForcedCoeffA_def (ζ ω0 p0 ωf u0 : ℝ) :
    modalForcedCoeffA ζ ω0 p0 ωf u0 =
      u0 + 2 * (p0 / modalResonanceDenom ζ ω0 ωf) * ζ * ω0 * ωf := rfl

/-- Transient sine amplitude
`B_f = (v0 + ζ ω0 u0) / ω_d + (p0 / η) (ωf / ω_d) (ωf^2 - ω0^2 + 2 ζ^2 ω0^2)` of the forced SDOF
response. -/
noncomputable def modalForcedCoeffB (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  (v0 + ζ * ω0 * u0) / modalDampedFreq ζ ω0 +
    (p0 / modalResonanceDenom ζ ω0 ωf) * (ωf / modalDampedFreq ζ ω0) *
      (ωf ^ 2 - ω0 ^ 2 + 2 * ζ ^ 2 * ω0 ^ 2)

/-- Definitional unfolding of `modalForcedCoeffB`. -/
lemma modalForcedCoeffB_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalForcedCoeffB ζ ω0 p0 ωf u0 v0 =
      (v0 + ζ * ω0 * u0) / modalDampedFreq ζ ω0 +
        (p0 / modalResonanceDenom ζ ω0 ωf) * (ωf / modalDampedFreq ζ ω0) *
          (ωf ^ 2 - ω0 ^ 2 + 2 * ζ ^ 2 * ω0 ^ 2) := rfl

/-- Exact closed-form underdamped forced SDOF displacement trajectory `u(t)`. -/
noncomputable def modalForcedDisp (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ζ * ω0 * t) *
      (modalForcedCoeffA ζ ω0 p0 ωf u0 * Real.cos (modalDampedFreq ζ ω0 * t) +
        modalForcedCoeffB ζ ω0 p0 ωf u0 v0 * Real.sin (modalDampedFreq ζ ω0 * t)) +
    (p0 / modalResonanceDenom ζ ω0 ωf) *
      ((ω0 ^ 2 - ωf ^ 2) * Real.sin (ωf * t) - 2 * ω0 * ωf * ζ * Real.cos (ωf * t))

/-- Definitional unfolding of `modalForcedDisp`. -/
lemma modalForcedDisp_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedDisp ζ ω0 p0 ωf u0 v0 t =
      Real.exp (-ζ * ω0 * t) *
          (modalForcedCoeffA ζ ω0 p0 ωf u0 * Real.cos (modalDampedFreq ζ ω0 * t) +
            modalForcedCoeffB ζ ω0 p0 ωf u0 v0 * Real.sin (modalDampedFreq ζ ω0 * t)) +
        (p0 / modalResonanceDenom ζ ω0 ωf) *
          ((ω0 ^ 2 - ωf ^ 2) * Real.sin (ωf * t) - 2 * ω0 * ωf * ζ * Real.cos (ωf * t)) := rfl

/-- Analytical velocity `v(t) = u'(t)` of the closed-form forced SDOF response. -/
noncomputable def modalForcedVel (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ζ * ω0 * t) *
      ((-ζ * ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0 +
          modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0) *
          Real.cos (modalDampedFreq ζ ω0 * t) +
        (-ζ * ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 -
          modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) *
          Real.sin (modalDampedFreq ζ ω0 * t)) +
    (p0 / modalResonanceDenom ζ ω0 ωf) *
      ((ω0 ^ 2 - ωf ^ 2) * ωf * Real.cos (ωf * t) +
        2 * ω0 * ωf ^ 2 * ζ * Real.sin (ωf * t))

/-- Definitional unfolding of `modalForcedVel`. -/
lemma modalForcedVel_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedVel ζ ω0 p0 ωf u0 v0 t =
      Real.exp (-ζ * ω0 * t) *
          ((-ζ * ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0 +
              modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0) *
              Real.cos (modalDampedFreq ζ ω0 * t) +
            (-ζ * ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 -
              modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) *
              Real.sin (modalDampedFreq ζ ω0 * t)) +
        (p0 / modalResonanceDenom ζ ω0 ωf) *
          ((ω0 ^ 2 - ωf ^ 2) * ωf * Real.cos (ωf * t) +
            2 * ω0 * ωf ^ 2 * ζ * Real.sin (ωf * t)) := rfl

/-- Analytical acceleration `a(t) = u''(t)` of the closed-form forced SDOF response. -/
noncomputable def modalForcedAcc (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ζ * ω0 * t) *
      (((ζ ^ 2 * ω0 ^ 2 - modalDampedFreq ζ ω0 ^ 2) * modalForcedCoeffA ζ ω0 p0 ωf u0 -
          2 * ζ * ω0 * modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0) *
          Real.cos (modalDampedFreq ζ ω0 * t) +
        ((ζ ^ 2 * ω0 ^ 2 - modalDampedFreq ζ ω0 ^ 2) * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 +
          2 * ζ * ω0 * modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) *
          Real.sin (modalDampedFreq ζ ω0 * t)) +
    (p0 / modalResonanceDenom ζ ω0 ωf) *
      (-(ω0 ^ 2 - ωf ^ 2) * ωf ^ 2 * Real.sin (ωf * t) +
        2 * ω0 * ωf ^ 3 * ζ * Real.cos (ωf * t))

/-- Definitional unfolding of `modalForcedAcc`. -/
lemma modalForcedAcc_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedAcc ζ ω0 p0 ωf u0 v0 t =
      Real.exp (-ζ * ω0 * t) *
          (((ζ ^ 2 * ω0 ^ 2 - modalDampedFreq ζ ω0 ^ 2) * modalForcedCoeffA ζ ω0 p0 ωf u0 -
              2 * ζ * ω0 * modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0) *
              Real.cos (modalDampedFreq ζ ω0 * t) +
            ((ζ ^ 2 * ω0 ^ 2 - modalDampedFreq ζ ω0 ^ 2) * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 +
              2 * ζ * ω0 * modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) *
              Real.sin (modalDampedFreq ζ ω0 * t)) +
        (p0 / modalResonanceDenom ζ ω0 ωf) *
          (-(ω0 ^ 2 - ωf ^ 2) * ωf ^ 2 * Real.sin (ωf * t) +
            2 * ω0 * ωf ^ 3 * ζ * Real.cos (ωf * t)) := rfl

/-- `EuclideanSpace ℝ (Fin 1)` lift of `modalForcedDisp`. -/
noncomputable def modalForcedDispVec (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (modalForcedDisp ζ ω0 p0 ωf u0 v0 t)

/-- Definitional unfolding of `modalForcedDispVec`. -/
lemma modalForcedDispVec_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedDispVec ζ ω0 p0 ωf u0 v0 t =
      EuclideanSpace.single 0 (modalForcedDisp ζ ω0 p0 ωf u0 v0 t) := rfl

@[simp, grind =]
lemma modalForcedDispVec_apply_zero (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedDispVec ζ ω0 p0 ωf u0 v0 t 0 = modalForcedDisp ζ ω0 p0 ωf u0 v0 t := by
  simp [modalForcedDispVec_def]

/-- `EuclideanSpace ℝ (Fin 1)` lift of `modalForcedVel`. -/
noncomputable def modalForcedVelVec (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (modalForcedVel ζ ω0 p0 ωf u0 v0 t)

/-- Definitional unfolding of `modalForcedVelVec`. -/
lemma modalForcedVelVec_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedVelVec ζ ω0 p0 ωf u0 v0 t =
      EuclideanSpace.single 0 (modalForcedVel ζ ω0 p0 ωf u0 v0 t) := rfl

@[simp, grind =]
lemma modalForcedVelVec_apply_zero (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedVelVec ζ ω0 p0 ωf u0 v0 t 0 = modalForcedVel ζ ω0 p0 ωf u0 v0 t := by
  simp [modalForcedVelVec_def]

/-- `EuclideanSpace ℝ (Fin 1)` lift of `modalForcedAcc`. -/
noncomputable def modalForcedAccVec (ζ ω0 p0 ωf u0 v0 : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (modalForcedAcc ζ ω0 p0 ωf u0 v0 t)

/-- Definitional unfolding of `modalForcedAccVec`. -/
lemma modalForcedAccVec_def (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedAccVec ζ ω0 p0 ωf u0 v0 t =
      EuclideanSpace.single 0 (modalForcedAcc ζ ω0 p0 ωf u0 v0 t) := rfl

@[simp, grind =]
lemma modalForcedAccVec_apply_zero (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    modalForcedAccVec ζ ω0 p0 ωf u0 v0 t 0 = modalForcedAcc ζ ω0 p0 ωf u0 v0 t := by
  simp [modalForcedAccVec_def]

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of the scalar closed-form forced displacement
`modalForcedDisp`. -/
theorem contDiff_modalForcedDisp (ζ ω0 p0 ωf u0 v0 : ℝ) :
    ContDiff ℝ ⊤ (modalForcedDisp ζ ω0 p0 ωf u0 v0) := by
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-ζ * ω0 * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hcosd : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (modalDampedFreq ζ ω0 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsind : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sin (modalDampedFreq ζ ω0 * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsinf : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sin (ωf * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcosf : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (ωf * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact (hexp.mul ((contDiff_const.mul hcosd).add (contDiff_const.mul hsind))).add
    (contDiff_const.mul ((contDiff_const.mul hsinf).sub (contDiff_const.mul hcosf)))

/-- Real-analytic smoothness (`ContDiff ℝ ⊤`) of the Euclidean closed-form forced displacement
`modalForcedDispVec`. -/
theorem contDiff_modalForcedDispVec (ζ ω0 p0 ωf u0 v0 : ℝ) :
    ContDiff ℝ ⊤ (modalForcedDispVec ζ ω0 p0 ωf u0 v0) := by
  have hfun : modalForcedDispVec ζ ω0 p0 ωf u0 v0 =
      fun t ↦ modalForcedDisp ζ ω0 p0 ωf u0 v0 t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext t i
    rw [modalForcedDispVec_def, euclideanSpace_single_zero_eq_smul]
  rw [hfun]
  exact (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0).smul
    (contDiff_const (c := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

/-- Initial displacement `modalForcedDisp ζ ω0 p0 ωf u0 v0 0 = u0`. -/
@[simp, grind =]
theorem modalForcedDisp_zero (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalForcedDisp ζ ω0 p0 ωf u0 v0 0 = u0 := by
  simp only [modalForcedDisp_def, modalForcedCoeffA_def, mul_zero, Real.exp_zero, Real.cos_zero,
    Real.sin_zero]
  ring

@[simp, grind =]
lemma modalForcedDispVec_zero (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalForcedDispVec ζ ω0 p0 ωf u0 v0 0 = EuclideanSpace.single 0 u0 := by
  rw [modalForcedDispVec_def, modalForcedDisp_zero]

private lemma hasDerivAt_exp_cos_sin (α ω A B t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * (A * Real.cos (ω * s) + B * Real.sin (ω * s)))
      (Real.exp (α * t) *
        ((α * A + ω * B) * Real.cos (ω * t) + (α * B - ω * A) * Real.sin (ω * t))) t := by
  have hexp := ((hasDerivAt_id' t).const_mul α).exp
  have hcos := ((hasDerivAt_id' t).const_mul ω).cos
  have hsin := ((hasDerivAt_id' t).const_mul ω).sin
  convert hexp.mul ((hcos.const_mul A).fun_add (hsin.const_mul B)) using 1
  ring

private lemma hasDerivAt_sin_cos_lin (ω C₁ C₂ t : ℝ) :
    HasDerivAt (fun s ↦ C₁ * Real.sin (ω * s) + C₂ * Real.cos (ω * s))
      (C₁ * ω * Real.cos (ω * t) - C₂ * ω * Real.sin (ω * t)) t := by
  have hsin := ((hasDerivAt_id' t).const_mul ω).sin
  have hcos := ((hasDerivAt_id' t).const_mul ω).cos
  convert (hsin.const_mul C₁).fun_add (hcos.const_mul C₂) using 1
  ring

/-- Time derivative of `modalForcedDisp` equals `modalForcedVel`. -/
theorem hasDerivAt_modalForcedDisp (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    HasDerivAt (modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedVel ζ ω0 p0 ωf u0 v0 t) t := by
  have hhom := hasDerivAt_exp_cos_sin (-ζ * ω0) (modalDampedFreq ζ ω0)
    (modalForcedCoeffA ζ ω0 p0 ωf u0) (modalForcedCoeffB ζ ω0 p0 ωf u0 v0) t
  have hpart := (hasDerivAt_sin_cos_lin ωf (ω0 ^ 2 - ωf ^ 2) (-2 * ω0 * ωf * ζ) t).const_mul
    (p0 / modalResonanceDenom ζ ω0 ωf)
  have hsum := hhom.fun_add hpart
  have hfun : (fun s ↦
      Real.exp (-ζ * ω0 * s) *
          (modalForcedCoeffA ζ ω0 p0 ωf u0 * Real.cos (modalDampedFreq ζ ω0 * s) +
            modalForcedCoeffB ζ ω0 p0 ωf u0 v0 * Real.sin (modalDampedFreq ζ ω0 * s)) +
        (p0 / modalResonanceDenom ζ ω0 ωf) *
          ((ω0 ^ 2 - ωf ^ 2) * Real.sin (ωf * s) + -2 * ω0 * ωf * ζ * Real.cos (ωf * s))) =
      modalForcedDisp ζ ω0 p0 ωf u0 v0 := by
    ext s; rw [modalForcedDisp_def]; ring
  rw [hfun] at hsum
  convert hsum using 1
  rw [modalForcedVel_def]; ring

/-- `deriv` of `modalForcedDisp` equals `modalForcedVel`. -/
lemma deriv_modalForcedDisp (ζ ω0 p0 ωf u0 v0 : ℝ) :
    deriv (modalForcedDisp ζ ω0 p0 ωf u0 v0) = modalForcedVel ζ ω0 p0 ωf u0 v0 := by
  ext t; exact (hasDerivAt_modalForcedDisp ζ ω0 p0 ωf u0 v0 t).deriv

/-- Time derivative of `modalForcedVel` equals `modalForcedAcc`. -/
theorem hasDerivAt_modalForcedVel (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    HasDerivAt (modalForcedVel ζ ω0 p0 ωf u0 v0) (modalForcedAcc ζ ω0 p0 ωf u0 v0 t) t := by
  have hhom := hasDerivAt_exp_cos_sin (-ζ * ω0) (modalDampedFreq ζ ω0)
    (-ζ * ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0 +
      modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0)
    (-ζ * ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 -
      modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) t
  have hpart := (hasDerivAt_sin_cos_lin ωf (2 * ω0 * ωf ^ 2 * ζ)
    ((ω0 ^ 2 - ωf ^ 2) * ωf) t).const_mul (p0 / modalResonanceDenom ζ ω0 ωf)
  have hsum := hhom.fun_add hpart
  have hfun : (fun s ↦
      Real.exp (-ζ * ω0 * s) *
          ((-ζ * ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0 +
              modalDampedFreq ζ ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0) *
              Real.cos (modalDampedFreq ζ ω0 * s) +
            (-ζ * ω0 * modalForcedCoeffB ζ ω0 p0 ωf u0 v0 -
              modalDampedFreq ζ ω0 * modalForcedCoeffA ζ ω0 p0 ωf u0) *
              Real.sin (modalDampedFreq ζ ω0 * s)) +
        (p0 / modalResonanceDenom ζ ω0 ωf) *
          (2 * ω0 * ωf ^ 2 * ζ * Real.sin (ωf * s) +
            (ω0 ^ 2 - ωf ^ 2) * ωf * Real.cos (ωf * s))) =
      modalForcedVel ζ ω0 p0 ωf u0 v0 := by
    ext s; rw [modalForcedVel_def]; ring
  rw [hfun] at hsum
  convert hsum using 1
  rw [modalForcedAcc_def]; ring

/-- `deriv` of `modalForcedVel` equals `modalForcedAcc`. -/
lemma deriv_modalForcedVel (ζ ω0 p0 ωf u0 v0 : ℝ) :
    deriv (modalForcedVel ζ ω0 p0 ωf u0 v0) = modalForcedAcc ζ ω0 p0 ωf u0 v0 := by
  ext t; exact (hasDerivAt_modalForcedVel ζ ω0 p0 ωf u0 v0 t).deriv

/-- Initial velocity `modalForcedVel ζ ω0 p0 ωf u0 v0 0 = v0` in the underdamped regime `0 < ω0`
and `|ζ| < 1`. -/
theorem modalForcedVel_zero {ζ ω0 : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1) (p0 ωf u0 v0 : ℝ) :
    modalForcedVel ζ ω0 p0 ωf u0 v0 0 = v0 := by
  have hωd : modalDampedFreq ζ ω0 ≠ 0 := (modalDampedFreq_pos hω0 hζ).ne'
  simp only [modalForcedVel_def, modalForcedCoeffA_def, modalForcedCoeffB_def, mul_zero,
    Real.exp_zero, Real.cos_zero, Real.sin_zero]
  field_simp [hωd]
  ring

lemma modalForcedVelVec_zero {ζ ω0 : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1) (p0 ωf u0 v0 : ℝ) :
    modalForcedVelVec ζ ω0 p0 ωf u0 v0 0 = EuclideanSpace.single 0 v0 := by
  rw [modalForcedVelVec_def, modalForcedVel_zero hω0 hζ]

/-- Pointwise satisfaction of the scalar forced SDOF differential equation
`a(t) + 2 ζ ω0 v(t) + ω0^2 u(t) = p0 sin(ωf t)` by `(modalForcedDisp, modalForcedVel,
modalForcedAcc)` under `0 < ω0`, `|ζ| < 1`, and `ζ ≠ 0 ∨ ωf^2 ≠ ω0^2`. -/
theorem modalForced_ode_eq {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 t : ℝ) :
    modalForcedAcc ζ ω0 p0 ωf u0 v0 t + 2 * ζ * ω0 * modalForcedVel ζ ω0 p0 ωf u0 v0 t +
      ω0 ^ 2 * modalForcedDisp ζ ω0 p0 ωf u0 v0 t = p0 * Real.sin (ωf * t) := by
  have hsq := modalDampedFreq_sq (ω0 := ω0) hζ.le
  have hη : modalResonanceDenom ζ ω0 ωf ≠ 0 := (modalResonanceDenom_pos hω0 hres).ne'
  calc
    modalForcedAcc ζ ω0 p0 ωf u0 v0 t + 2 * ζ * ω0 * modalForcedVel ζ ω0 p0 ωf u0 v0 t +
        ω0 ^ 2 * modalForcedDisp ζ ω0 p0 ωf u0 v0 t
      = (p0 / modalResonanceDenom ζ ω0 ωf) *
          ((ω0 ^ 2 - ωf ^ 2) ^ 2 + (2 * ζ * ω0 * ωf) ^ 2) * Real.sin (ωf * t) := by
          rw [modalForcedAcc_def, modalForcedVel_def, modalForcedDisp_def, hsq]
          ring
    _ = p0 * Real.sin (ωf * t) := by
          rw [← modalResonanceDenom_def, div_mul_cancel₀ p0 hη]

/-- Global structural dynamics solution witness `IsStructuralSolution` for the exact underdamped
forced SDOF trajectory `(modalForcedDispVec, modalForcedVelVec, modalForcedAccVec)`. -/
theorem isStructuralSolution_modalForced {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    IsStructuralSolution modalMass (modalDamping ζ ω0) (modalStiffness ω0) 0
      (modalSinForce p0 ωf)
      (modalForcedDispVec ζ ω0 p0 ωf u0 v0)
      (modalForcedVelVec ζ ω0 p0 ωf u0 v0)
      (modalForcedAccVec ζ ω0 p0 ωf u0 v0) := by
  rw [isStructuralSolution_iff]
  intro t
  change SatisfiesStructuralODEAt modalMass (modalDamping ζ ω0) (modalStiffness ω0) 0
    (modalSinForce p0 ωf)
    (fun s ↦ EuclideanSpace.single 0 (modalForcedDisp ζ ω0 p0 ωf u0 v0 s))
    (fun s ↦ EuclideanSpace.single 0 (modalForcedVel ζ ω0 p0 ωf u0 v0 s))
    (fun s ↦ EuclideanSpace.single 0 (modalForcedAcc ζ ω0 p0 ωf u0 v0 s)) t
  rw [satisfiesStructuralODEAt_modal_iff]
  exact ⟨hasDerivAt_modalForcedDisp ζ ω0 p0 ωf u0 v0 t,
    hasDerivAt_modalForcedVel ζ ω0 p0 ωf u0 v0 t,
    modalForced_ode_eq hω0 hζ hres u0 v0 t⟩

/-- Time derivative of `modalForcedDispVec` equals `modalForcedVelVec`. -/
lemma hasDerivAt_modalForcedDispVec (ζ ω0 p0 ωf u0 v0 t : ℝ) :
    HasDerivAt (modalForcedDispVec ζ ω0 p0 ωf u0 v0) (modalForcedVelVec ζ ω0 p0 ωf u0 v0 t) t := by
  change HasDerivAt (fun s ↦ EuclideanSpace.single 0 (modalForcedDisp ζ ω0 p0 ωf u0 v0 s))
    (EuclideanSpace.single 0 (modalForcedVel ζ ω0 p0 ωf u0 v0 t)) t
  exact hasDerivAt_euclideanSpace_single_zero_iff.mpr
    (hasDerivAt_modalForcedDisp ζ ω0 p0 ωf u0 v0 t)

/-- Iterated derivative shift `iteratedDeriv m vVec = iteratedDeriv (m + 1) uVec` for the forced
modal trajectory. -/
lemma iteratedDeriv_modalForcedVelVec_eq (ζ ω0 p0 ωf u0 v0 : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (modalForcedVelVec ζ ω0 p0 ωf u0 v0) t =
      iteratedDeriv (m + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) t := by
  have hderiv : deriv (modalForcedDispVec ζ ω0 p0 ωf u0 v0) =
      modalForcedVelVec ζ ω0 p0 ωf u0 v0 := by
    ext s i
    exact congr_arg (fun w ↦ w i) (hasDerivAt_modalForcedDispVec ζ ω0 p0 ωf u0 v0 s).deriv
  rw [iteratedDeriv_succ', hderiv]

/-! ### 3. Initial Derivatives and Appendix A LTE Leading-Coefficient Identities -/

private lemma iteratedDeriv_sin_add_two (m : ℕ) :
    iteratedDeriv (m + 2) Real.sin = -iteratedDeriv m Real.sin := by
  ext x
  have hdd : deriv (deriv Real.sin) = -Real.sin := by
    rw [Real.deriv_sin]
    ext y
    simp
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hdd, iteratedDeriv_neg, Pi.neg_apply]

/-- Exact initial derivatives `iteratedDeriv m (fun t ↦ Real.sin (ωf * t)) 0` for `m = 0..5`,
taking values `0, ωf, 0, -ωf^3, 0, ωf^5`. -/
theorem iteratedDeriv_sin_mul_zero (ωf : ℝ) :
    iteratedDeriv 0 (fun t ↦ Real.sin (ωf * t)) 0 = 0 ∧
      iteratedDeriv 1 (fun t ↦ Real.sin (ωf * t)) 0 = ωf ∧
      iteratedDeriv 2 (fun t ↦ Real.sin (ωf * t)) 0 = 0 ∧
      iteratedDeriv 3 (fun t ↦ Real.sin (ωf * t)) 0 = -ωf ^ 3 ∧
      iteratedDeriv 4 (fun t ↦ Real.sin (ωf * t)) 0 = 0 ∧
      iteratedDeriv 5 (fun t ↦ Real.sin (ωf * t)) 0 = ωf ^ 5 := by
  have hcomp : ∀ m : ℕ,
      iteratedDeriv m (fun t ↦ Real.sin (ωf * t)) 0 = ωf ^ m * iteratedDeriv m Real.sin 0 :=
    fun m ↦ by
      simpa only [mul_zero] using
        congr_fun (iteratedDeriv_comp_const_mul (Real.contDiff_sin.of_le le_top) ωf) 0
  have hs0 : iteratedDeriv 0 Real.sin 0 = 0 := by simp
  have hs1 : iteratedDeriv 1 Real.sin 0 = 1 := by simp
  have hs2 : iteratedDeriv 2 Real.sin 0 = 0 := by
    rw [iteratedDeriv_sin_add_two 0, Pi.neg_apply, hs0, neg_zero]
  have hs3 : iteratedDeriv 3 Real.sin 0 = -1 := by
    rw [iteratedDeriv_sin_add_two 1, Pi.neg_apply, hs1]
  have hs4 : iteratedDeriv 4 Real.sin 0 = 0 := by
    rw [iteratedDeriv_sin_add_two 2, Pi.neg_apply, hs2, neg_zero]
  have hs5 : iteratedDeriv 5 Real.sin 0 = 1 := by
    rw [iteratedDeriv_sin_add_two 3, Pi.neg_apply, hs3, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp 0, hs0, mul_zero]
  · rw [hcomp 1, hs1, pow_one, mul_one]
  · rw [hcomp 2, hs2, mul_zero]
  · rw [hcomp 3, hs3]; ring
  · rw [hcomp 4, hs4, mul_zero]
  · rw [hcomp 5, hs5, mul_one]

/-- Higher-derivative recurrence for any smooth scalar solution `u : ℝ → ℝ` of the forced damped
modal ODE `u''(t) + 2 ζ ω0 u'(t) + ω0^2 u(t) = p0 sin(ωf t)`. -/
theorem iteratedDeriv_add_two_of_modal_ode {ζ ω0 p0 ωf : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t))
    (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 2) u t =
      -2 * ζ * ω0 * iteratedDeriv (m + 1) u t - ω0 ^ 2 * iteratedDeriv m u t +
        p0 * iteratedDeriv m (fun s ↦ Real.sin (ωf * s)) t := by
  have hdd : deriv (deriv u) = fun s ↦
      (-2 * ζ * ω0 * deriv u s - ω0 ^ 2 * u s) + p0 * Real.sin (ωf * s) := by
    ext s
    linarith [hode s]
  have hdu : ContDiff ℝ m (deriv u) := (hu.of_le le_top : ContDiff ℝ (m + 1 : ℕ) u).deriv'
  have hterm1 : ContDiffAt ℝ m (fun s ↦ -2 * ζ * ω0 * deriv u s) t :=
    (contDiff_const.mul hdu).contDiffAt
  have hterm2 : ContDiffAt ℝ m (fun s ↦ ω0 ^ 2 * u s) t :=
    (contDiff_const.mul hu).contDiffAt.of_le le_top
  have hterm3 : ContDiffAt ℝ m (fun s ↦ p0 * Real.sin (ωf * s)) t :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le
      le_top
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hdd,
    iteratedDeriv_fun_add (hterm1.sub hterm2) hterm3,
    iteratedDeriv_fun_sub hterm1 hterm2,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    ← iteratedDeriv_succ']

/-- Dimensionless initial velocity-to-displacement ratio `κ = v0 / (ω0 * u0)`. -/
noncomputable def modalVelRatio (ω0 u0 v0 : ℝ) : ℝ :=
  v0 / (ω0 * u0)

/-- Definitional unfolding of `modalVelRatio`. -/
lemma modalVelRatio_def (ω0 u0 v0 : ℝ) : modalVelRatio ω0 u0 v0 = v0 / (ω0 * u0) := rfl

/-- Recovery identity `ω0 * u0 * modalVelRatio ω0 u0 v0 = v0` when `ω0 ≠ 0` and `u0 ≠ 0`. -/
lemma mul_modalVelRatio {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0) (v0 : ℝ) :
    ω0 * u0 * modalVelRatio ω0 u0 v0 = v0 := by
  rw [modalVelRatio_def]
  exact mul_div_cancel₀ v0 (mul_ne_zero hω0 hu0)

/-- Nonvanishing of `modalVelRatio ω0 u0 v0` when `ω0 ≠ 0`, `u0 ≠ 0`, and `v0 ≠ 0`. -/
lemma modalVelRatio_ne_zero {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) :
    modalVelRatio ω0 u0 v0 ≠ 0 := by
  rw [modalVelRatio_def]
  exact div_ne_zero hv0 (mul_ne_zero hω0 hu0)

/-- Reciprocal scaling identity `v0 / modalVelRatio ω0 u0 v0 = ω0 * u0` under `ω0 ≠ 0`, `u0 ≠ 0`,
and `v0 ≠ 0`. -/
lemma div_modalVelRatio_self {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) :
    v0 / modalVelRatio ω0 u0 v0 = ω0 * u0 :=
  (div_eq_iff (modalVelRatio_ne_zero hω0 hu0 hv0)).mpr (mul_modalVelRatio hω0 hu0 v0).symm

private lemma mul_div_modalVelRatio {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (x : ℝ) :
    v0 * (x / modalVelRatio ω0 u0 v0) = x * (ω0 * u0) := by
  rw [← mul_div_left_comm, div_modalVelRatio_self hω0 hu0 hv0, mul_comm]

/-- Division-free leading displacement LTE coefficient for `k = 1`. -/
noncomputable def modalDispLeadOne (ζ ω0 u0 v0 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (ω0 ^ 2 * u0 + 2 * ζ * ω0 * v0)

/-- Definitional unfolding of `modalDispLeadOne`. -/
lemma modalDispLeadOne_def (ζ ω0 u0 v0 : ℝ) :
    modalDispLeadOne ζ ω0 u0 v0 = -(1 / 2 : ℝ) * (ω0 ^ 2 * u0 + 2 * ζ * ω0 * v0) := rfl

/-- Division-free leading velocity LTE coefficient for `k = 1`. -/
noncomputable def modalVelLeadOne (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0 - 2 * ζ * ω0 ^ 3 * u0) + p0 * ωf / 2

/-- Definitional unfolding of `modalVelLeadOne`. -/
lemma modalVelLeadOne_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalVelLeadOne ζ ω0 p0 ωf u0 v0 =
      -(1 / 2 : ℝ) * ((1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0 - 2 * ζ * ω0 ^ 3 * u0) + p0 * ωf / 2 := rfl

/-- Division-free leading displacement LTE coefficient for `k = 2`. -/
noncomputable def modalDispLeadTwo (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (-2 * ζ * ω0 ^ 3 * u0 + (1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0) + 2 * p0 * ωf / 9

/-- Definitional unfolding of `modalDispLeadTwo`. -/
lemma modalDispLeadTwo_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadTwo ζ ω0 p0 ωf u0 v0 =
      -(2 / 9 : ℝ) * (-2 * ζ * ω0 ^ 3 * u0 + (1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0) +
        2 * p0 * ωf / 9 := rfl

/-- Division-free leading velocity LTE coefficient for `k = 2`. -/
noncomputable def modalVelLeadTwo (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(2 / 9 : ℝ) * (-4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0 - (1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0) +
    (2 * p0 * ωf / 9) * (-2 * ω0 * ζ)

/-- Definitional unfolding of `modalVelLeadTwo`. -/
lemma modalVelLeadTwo_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalVelLeadTwo ζ ω0 p0 ωf u0 v0 =
      -(2 / 9 : ℝ) * (-4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0 - (1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0) +
        (2 * p0 * ωf / 9) * (-2 * ω0 * ζ) := rfl

/-- Division-free leading displacement LTE coefficient for `k = 3`. -/
noncomputable def modalDispLeadThree (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  (3 / 22 : ℝ) * ((1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0 + 4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0) -
    (3 * p0 * ωf / 22) * (2 * ω0 * ζ)

/-- Definitional unfolding of `modalDispLeadThree`. -/
lemma modalDispLeadThree_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadThree ζ ω0 p0 ωf u0 v0 =
      (3 / 22 : ℝ) * ((1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0 + 4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0) -
        (3 * p0 * ωf / 22) * (2 * ω0 * ζ) := rfl

/-- Division-free leading velocity LTE coefficient for `k = 3`. -/
noncomputable def modalVelLeadThree (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  (3 / 22 : ℝ) *
      ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0 - 4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0) -
    (3 * p0 * ωf / 22) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2)

/-- Definitional unfolding of `modalVelLeadThree`. -/
lemma modalVelLeadThree_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalVelLeadThree ζ ω0 p0 ωf u0 v0 =
      (3 / 22 : ℝ) *
          ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0 -
            4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0) -
        (3 * p0 * ωf / 22) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) := rfl

/-- Division-free leading displacement LTE coefficient for `k = 4`. -/
noncomputable def modalDispLeadFour (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  (12 / 125 : ℝ) *
      (-4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0 + (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0) -
    (12 * p0 * ωf / 125) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2)

/-- Definitional unfolding of `modalDispLeadFour`. -/
lemma modalDispLeadFour_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadFour ζ ω0 p0 ωf u0 v0 =
      (12 / 125 : ℝ) *
          (-4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0 +
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0) -
        (12 * p0 * ωf / 125) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) := rfl

/-- Division-free leading velocity LTE coefficient for `k = 4`. -/
noncomputable def modalVelLeadFour (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  (12 / 125 : ℝ) *
      (-2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0 -
        (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0) -
    (12 * p0 * ωf / 125) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))

/-- Definitional unfolding of `modalVelLeadFour`. -/
lemma modalVelLeadFour_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalVelLeadFour ζ ω0 p0 ωf u0 v0 =
      (12 / 125 : ℝ) *
          (-2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0 -
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0) -
        (12 * p0 * ωf / 125) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := rfl

/-- Division-free leading displacement LTE coefficient for `k = 5`. -/
noncomputable def modalDispLeadFive (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(10 / 137 : ℝ) *
      ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 +
        2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0) +
    (10 * p0 * ωf / 137) * (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))

/-- Definitional unfolding of `modalDispLeadFive`. -/
lemma modalDispLeadFive_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadFive ζ ω0 p0 ωf u0 v0 =
      -(10 / 137 : ℝ) *
          ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 +
            2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0) +
        (10 * p0 * ωf / 137) * (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := rfl

/-- Candidate `k = 5` division-free displacement LTE expression with negated forcing bracket
`-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)`. -/
noncomputable def modalDispLeadFivePaper (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(10 / 137 : ℝ) *
      ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 +
        2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0) +
    (10 * p0 * ωf / 137) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2))

/-- Definitional unfolding of `modalDispLeadFivePaper`. -/
lemma modalDispLeadFivePaper_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 =
      -(10 / 137 : ℝ) *
          ((1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 +
            2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0) +
        (10 * p0 * ωf / 137) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := rfl

/-- Division-free leading velocity LTE coefficient for `k = 5`. -/
noncomputable def modalVelLeadFive (ζ ω0 p0 ωf u0 v0 : ℝ) : ℝ :=
  -(10 / 137 : ℝ) *
      ((1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6) * ω0 ^ 6 * v0 -
        2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 7 * u0) +
    (10 * p0 * ωf / 137) *
      (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) + ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4)

/-- Definitional unfolding of `modalVelLeadFive`. -/
lemma modalVelLeadFive_def (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalVelLeadFive ζ ω0 p0 ωf u0 v0 =
      -(10 / 137 : ℝ) *
          ((1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6) * ω0 ^ 6 * v0 -
            2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 7 * u0) +
        (10 * p0 * ωf / 137) *
          (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) +
            ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4) := rfl

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadOne`. -/
theorem modalDispLeadOne_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (v0 : ℝ) :
    modalDispLeadOne ζ ω0 u0 v0 =
      -(ω0 ^ 2 / 2) * (u0 * (1 + 2 * ζ * modalVelRatio ω0 u0 v0)) := by
  rw [modalDispLeadOne_def]
  linear_combination ζ * ω0 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalVelLeadOne`. -/
theorem modalVelLeadOne_eq_velRatio (ζ : ℝ) {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (hv0 : v0 ≠ 0) (p0 ωf : ℝ) :
    modalVelLeadOne ζ ω0 p0 ωf u0 v0 =
      -(ω0 ^ 2 / 2) * (v0 * (1 - 4 * ζ ^ 2 - 2 * ζ / modalVelRatio ω0 u0 v0)) + p0 * ωf / 2 := by
  rw [modalVelLeadOne_def]
  linear_combination -(ω0 ^ 2 / 2) * mul_div_modalVelRatio hω0 hu0 hv0 (2 * ζ)

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadTwo`. -/
theorem modalDispLeadTwo_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (p0 ωf v0 : ℝ) :
    modalDispLeadTwo ζ ω0 p0 ωf u0 v0 =
      -(2 * ω0 ^ 3 / 9) * (u0 * (-2 * ζ + (1 - 4 * ζ ^ 2) * modalVelRatio ω0 u0 v0)) +
        2 * p0 * ωf / 9 := by
  rw [modalDispLeadTwo_def]
  linear_combination (2 / 9 : ℝ) * (1 - 4 * ζ ^ 2) * ω0 ^ 2 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalVelLeadTwo`. -/
theorem modalVelLeadTwo_eq_velRatio (ζ : ℝ) {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (hv0 : v0 ≠ 0) (p0 ωf : ℝ) :
    modalVelLeadTwo ζ ω0 p0 ωf u0 v0 =
      -(2 * ω0 ^ 3 / 9) *
          (v0 * (-4 * ζ * (1 - 2 * ζ ^ 2) - (1 - 4 * ζ ^ 2) / modalVelRatio ω0 u0 v0)) +
        (2 * p0 * ωf / 9) * (-2 * ω0 * ζ) := by
  rw [modalVelLeadTwo_def]
  linear_combination -(2 * ω0 ^ 3 / 9) * mul_div_modalVelRatio hω0 hu0 hv0 (1 - 4 * ζ ^ 2)

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadThree`. -/
theorem modalDispLeadThree_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (p0 ωf v0 : ℝ) :
    modalDispLeadThree ζ ω0 p0 ωf u0 v0 =
      (3 * ω0 ^ 4 / 22) *
          (u0 * (1 - 4 * ζ ^ 2 + 4 * ζ * (1 - 2 * ζ ^ 2) * modalVelRatio ω0 u0 v0)) -
        (3 * p0 * ωf / 22) * (2 * ω0 * ζ) := by
  rw [modalDispLeadThree_def]
  linear_combination -(6 / 11 : ℝ) * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalVelLeadThree`. -/
theorem modalVelLeadThree_eq_velRatio (ζ : ℝ) {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (hv0 : v0 ≠ 0) (p0 ωf : ℝ) :
    modalVelLeadThree ζ ω0 p0 ωf u0 v0 =
      (3 * ω0 ^ 4 / 22) *
          (v0 *
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 -
              4 * ζ * (1 - 2 * ζ ^ 2) / modalVelRatio ω0 u0 v0)) -
        (3 * p0 * ωf / 22) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) := by
  rw [modalVelLeadThree_def]
  linear_combination
    (3 * ω0 ^ 4 / 22) * mul_div_modalVelRatio hω0 hu0 hv0 (4 * ζ * (1 - 2 * ζ ^ 2))

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadFour`. -/
theorem modalDispLeadFour_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (p0 ωf v0 : ℝ) :
    modalDispLeadFour ζ ω0 p0 ωf u0 v0 =
      (12 * ω0 ^ 5 / 125) *
          (u0 * (-4 * ζ * (1 - 2 * ζ ^ 2) +
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) -
        (12 * p0 * ωf / 125) * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) := by
  rw [modalDispLeadFour_def]
  linear_combination
    -(12 / 125 : ℝ) * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalVelLeadFour`. -/
theorem modalVelLeadFour_eq_velRatio (ζ : ℝ) {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (hv0 : v0 ≠ 0) (p0 ωf : ℝ) :
    modalVelLeadFour ζ ω0 p0 ωf u0 v0 =
      (12 * ω0 ^ 5 / 125) *
          (v0 *
            (-2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) -
              (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) / modalVelRatio ω0 u0 v0)) -
        (12 * p0 * ωf / 125) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := by
  rw [modalVelLeadFour_def]
  linear_combination
    (12 * ω0 ^ 5 / 125) * mul_div_modalVelRatio hω0 hu0 hv0 (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4)

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadFive`. -/
theorem modalDispLeadFive_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (p0 ωf v0 : ℝ) :
    modalDispLeadFive ζ ω0 p0 ωf u0 v0 =
      -(10 * ω0 ^ 6 / 137) *
          (u0 *
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 +
              2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) +
        (10 * p0 * ωf / 137) * (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := by
  rw [modalDispLeadFive_def]
  linear_combination
    (20 / 137 : ℝ) * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalDispLeadFivePaper`. -/
theorem modalDispLeadFivePaper_eq_velRatio (ζ : ℝ) {ω0 u0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (p0 ωf v0 : ℝ) :
    modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 =
      -(10 * ω0 ^ 6 / 137) *
          (u0 *
            (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4 +
              2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * modalVelRatio ω0 u0 v0)) +
        (10 * p0 * ωf / 137) * (-2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := by
  rw [modalDispLeadFivePaper_def]
  linear_combination
    (20 / 137 : ℝ) * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * mul_modalVelRatio hω0 hu0 v0

/-- Velocity-ratio (`κ = v0 / (ω0 u0)`) representation of `modalVelLeadFive`. -/
theorem modalVelLeadFive_eq_velRatio (ζ : ℝ) {ω0 u0 v0 : ℝ} (hω0 : ω0 ≠ 0) (hu0 : u0 ≠ 0)
    (hv0 : v0 ≠ 0) (p0 ωf : ℝ) :
    modalVelLeadFive ζ ω0 p0 ωf u0 v0 =
      -(10 * ω0 ^ 6 / 137) *
          (v0 *
            (1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6 -
              2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) / modalVelRatio ω0 u0 v0)) +
        (10 * p0 * ωf / 137) *
          (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) +
            ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4) := by
  rw [modalVelLeadFive_def]
  linear_combination
    -(10 * ω0 ^ 6 / 137) * mul_div_modalVelRatio hω0 hu0 hv0 (2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4))

private lemma bdfLeadFactor_values :
    (1 / (((1 + 1 : ℕ) : ℝ) * (harmonic 1 : ℝ))) = (1 / 2 : ℝ) ∧
      (1 / (((2 + 1 : ℕ) : ℝ) * (harmonic 2 : ℝ))) = (2 / 9 : ℝ) ∧
      (1 / (((3 + 1 : ℕ) : ℝ) * (harmonic 3 : ℝ))) = (3 / 22 : ℝ) ∧
      (1 / (((4 + 1 : ℕ) : ℝ) * (harmonic 4 : ℝ))) = (12 / 125 : ℝ) ∧
      (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) = (10 / 137 : ℝ) := by
  simp only [harmonic_succ, harmonic_zero, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  norm_num

private lemma iteratedDeriv_two_to_seven_of_modal_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    iteratedDeriv 2 u 0 = -ω0 ^ 2 * u0 - 2 * ζ * ω0 * v0 ∧
      iteratedDeriv 3 u 0 =
        2 * ζ * ω0 ^ 3 * u0 - (1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0 + p0 * ωf ∧
      iteratedDeriv 4 u 0 =
        (1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0 + 4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0 -
          2 * ζ * ω0 * p0 * ωf ∧
      iteratedDeriv 5 u 0 =
        -4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0 +
          (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0 -
          p0 * ωf * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) ∧
      iteratedDeriv 6 u 0 =
        -(1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 -
          2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0 +
          p0 * ωf * (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) ∧
      iteratedDeriv 7 u 0 =
        2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 7 * u0 -
          (1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6) * ω0 ^ 6 * v0 +
          p0 * ωf *
            (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) +
              ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4) := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := iteratedDeriv_sin_mul_zero ωf
  have hrec := fun m ↦ iteratedDeriv_add_two_of_modal_ode hu hode m 0
  have hd0 : iteratedDeriv 0 u 0 = u0 := by simpa using hu0
  have hd1 : iteratedDeriv 1 u 0 = v0 := by simpa using hv0
  have hd2 : iteratedDeriv 2 u 0 = -ω0 ^ 2 * u0 - 2 * ζ * ω0 * v0 := by
    rw [hrec 0, hd1, hd0, hs0]; ring
  have hd3 : iteratedDeriv 3 u 0 =
      2 * ζ * ω0 ^ 3 * u0 - (1 - 4 * ζ ^ 2) * ω0 ^ 2 * v0 + p0 * ωf := by
    rw [hrec 1, hd2, hd1, hs1]; ring
  have hd4 : iteratedDeriv 4 u 0 =
      (1 - 4 * ζ ^ 2) * ω0 ^ 4 * u0 + 4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 3 * v0 -
        2 * ζ * ω0 * p0 * ωf := by
    rw [hrec 2, hd3, hd2, hs2]; ring
  have hd5 : iteratedDeriv 5 u 0 =
      -4 * ζ * (1 - 2 * ζ ^ 2) * ω0 ^ 5 * u0 +
        (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 4 * v0 -
        p0 * ωf * (ω0 ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 2) := by
    rw [hrec 3, hd4, hd3, hs3]; ring
  have hd6 : iteratedDeriv 6 u 0 =
      -(1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 6 * u0 -
        2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 5 * v0 +
        p0 * ωf * (2 * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2)) := by
    rw [hrec 4, hd5, hd4, hs4]; ring
  have hd7 : iteratedDeriv 7 u 0 =
      2 * ζ * (3 - 16 * ζ ^ 2 + 16 * ζ ^ 4) * ω0 ^ 7 * u0 -
        (1 - 24 * ζ ^ 2 + 80 * ζ ^ 4 - 64 * ζ ^ 6) * ω0 ^ 6 * v0 +
        p0 * ωf *
          (ω0 ^ 4 * (1 - 12 * ζ ^ 2 + 16 * ζ ^ 4) +
            ω0 ^ 2 * ωf ^ 2 * (1 - 4 * ζ ^ 2) + ωf ^ 4) := by
    rw [hrec 5, hd6, hd5, hs5]; ring
  exact ⟨hd2, hd3, hd4, hd5, hd6, hd7⟩

/-- General `k = 1` displacement LTE leading-coefficient evaluation for any smooth scalar solution
of the forced modal ODE. -/
theorem modalDispLead_one_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((1 + 1 : ℕ) : ℝ) * (harmonic 1 : ℝ))) * iteratedDeriv (1 + 1) u 0 =
      modalDispLeadOne ζ ω0 u0 v0 := by
  rw [bdfLeadFactor_values.1, (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).1,
    modalDispLeadOne_def]
  ring

/-- General `k = 1` velocity LTE leading-coefficient evaluation for any smooth scalar solution of
the forced modal ODE. -/
theorem modalVelLead_one_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((1 + 1 : ℕ) : ℝ) * (harmonic 1 : ℝ))) * iteratedDeriv (1 + 2) u 0 =
      modalVelLeadOne ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.1, (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.1,
    modalVelLeadOne_def]
  ring

/-- General `k = 2` displacement LTE leading-coefficient evaluation for any smooth scalar solution
of the forced modal ODE. -/
theorem modalDispLead_two_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((2 + 1 : ℕ) : ℝ) * (harmonic 2 : ℝ))) * iteratedDeriv (2 + 1) u 0 =
      modalDispLeadTwo ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.1, (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.1,
    modalDispLeadTwo_def]
  ring

/-- General `k = 2` velocity LTE leading-coefficient evaluation for any smooth scalar solution of
the forced modal ODE. -/
theorem modalVelLead_two_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((2 + 1 : ℕ) : ℝ) * (harmonic 2 : ℝ))) * iteratedDeriv (2 + 2) u 0 =
      modalVelLeadTwo ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.1, (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.1,
    modalVelLeadTwo_def]
  ring

/-- General `k = 3` displacement LTE leading-coefficient evaluation for any smooth scalar solution
of the forced modal ODE. -/
theorem modalDispLead_three_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((3 + 1 : ℕ) : ℝ) * (harmonic 3 : ℝ))) * iteratedDeriv (3 + 1) u 0 =
      modalDispLeadThree ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.1, (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.1,
    modalDispLeadThree_def]
  ring

/-- General `k = 3` velocity LTE leading-coefficient evaluation for any smooth scalar solution of
the forced modal ODE. -/
theorem modalVelLead_three_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((3 + 1 : ℕ) : ℝ) * (harmonic 3 : ℝ))) * iteratedDeriv (3 + 2) u 0 =
      modalVelLeadThree ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.1,
    (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.2.1, modalVelLeadThree_def]
  ring

/-- General `k = 4` displacement LTE leading-coefficient evaluation for any smooth scalar solution
of the forced modal ODE. -/
theorem modalDispLead_four_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((4 + 1 : ℕ) : ℝ) * (harmonic 4 : ℝ))) * iteratedDeriv (4 + 1) u 0 =
      modalDispLeadFour ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.2.1,
    (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.2.1, modalDispLeadFour_def]
  ring

/-- General `k = 4` velocity LTE leading-coefficient evaluation for any smooth scalar solution of
the forced modal ODE. -/
theorem modalVelLead_four_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((4 + 1 : ℕ) : ℝ) * (harmonic 4 : ℝ))) * iteratedDeriv (4 + 2) u 0 =
      modalVelLeadFour ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.2.1,
    (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.2.2.1, modalVelLeadFour_def]
  ring

/-- General `k = 5` displacement LTE leading-coefficient evaluation for any smooth scalar solution
of the forced modal ODE. -/
theorem modalDispLead_five_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) * iteratedDeriv (5 + 1) u 0 =
      modalDispLeadFive ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.2.2,
    (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.2.2.1, modalDispLeadFive_def]
  ring

/-- General `k = 5` velocity LTE leading-coefficient evaluation for any smooth scalar solution of
the forced modal ODE. -/
theorem modalVelLead_five_of_ode {ζ ω0 p0 ωf u0 v0 : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = u0) (hv0 : deriv u 0 = v0)
    (hode : ∀ t, deriv (deriv u) t + 2 * ζ * ω0 * deriv u t + ω0 ^ 2 * u t =
      p0 * Real.sin (ωf * t)) :
    (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) * iteratedDeriv (5 + 2) u 0 =
      modalVelLeadFive ζ ω0 p0 ωf u0 v0 := by
  rw [bdfLeadFactor_values.2.2.2.2,
    (iteratedDeriv_two_to_seven_of_modal_ode hu hu0 hv0 hode).2.2.2.2.2, modalVelLeadFive_def]
  ring

private lemma smul_iteratedDeriv_modalForcedDispVec (ζ ω0 p0 ωf u0 v0 : ℝ) (c : ℝ) (m : ℕ) :
    c • iteratedDeriv m (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (c * iteratedDeriv m (modalForcedDisp ζ ω0 p0 ωf u0 v0) 0) := by
  have hfun : modalForcedDispVec ζ ω0 p0 ωf u0 v0 =
      fun t ↦ modalForcedDisp ζ ω0 p0 ωf u0 v0 t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext t i
    rw [modalForcedDispVec_def, euclideanSpace_single_zero_eq_smul]
  have hcd : ContDiffAt ℝ m (modalForcedDisp ζ ω0 p0 ωf u0 v0) 0 :=
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0).contDiffAt.of_le le_top
  rw [hfun, iteratedDeriv_smul_const hcd, smul_smul, ← euclideanSpace_single_zero_eq_smul]

private lemma modalForcedDisp_ode_deriv {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 t : ℝ) :
    deriv (deriv (modalForcedDisp ζ ω0 p0 ωf u0 v0)) t +
      2 * ζ * ω0 * deriv (modalForcedDisp ζ ω0 p0 ωf u0 v0) t +
      ω0 ^ 2 * modalForcedDisp ζ ω0 p0 ωf u0 v0 t = p0 * Real.sin (ωf * t) := by
  rw [deriv_modalForcedDisp, deriv_modalForcedVel]
  exact modalForced_ode_eq hω0 hζ hres u0 v0 t

private lemma deriv_modalForcedDisp_zero {ζ ω0 : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (p0 ωf u0 v0 : ℝ) :
    deriv (modalForcedDisp ζ ω0 p0 ωf u0 v0) 0 = v0 := by
  rw [deriv_modalForcedDisp, modalForcedVel_zero hω0 hζ]

/-- Exact `k = 1` displacement LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_dispLead_one {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((1 + 1 : ℕ) : ℝ) * (harmonic 1 : ℝ))) •
        iteratedDeriv (1 + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalDispLeadOne ζ ω0 u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalDispLead_one_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 1` velocity LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_velLead_one {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((1 + 1 : ℕ) : ℝ) * (harmonic 1 : ℝ))) •
        iteratedDeriv (1 + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalVelLeadOne ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalVelLead_one_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 2` displacement LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_dispLead_two {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((2 + 1 : ℕ) : ℝ) * (harmonic 2 : ℝ))) •
        iteratedDeriv (2 + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalDispLeadTwo ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalDispLead_two_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 2` velocity LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_velLead_two {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((2 + 1 : ℕ) : ℝ) * (harmonic 2 : ℝ))) •
        iteratedDeriv (2 + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalVelLeadTwo ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalVelLead_two_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 3` displacement LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_dispLead_three {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((3 + 1 : ℕ) : ℝ) * (harmonic 3 : ℝ))) •
        iteratedDeriv (3 + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalDispLeadThree ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalDispLead_three_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 3` velocity LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_velLead_three {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((3 + 1 : ℕ) : ℝ) * (harmonic 3 : ℝ))) •
        iteratedDeriv (3 + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalVelLeadThree ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalVelLead_three_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 4` displacement LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_dispLead_four {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((4 + 1 : ℕ) : ℝ) * (harmonic 4 : ℝ))) •
        iteratedDeriv (4 + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalDispLeadFour ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalDispLead_four_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 4` velocity LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_velLead_four {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((4 + 1 : ℕ) : ℝ) * (harmonic 4 : ℝ))) •
        iteratedDeriv (4 + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalVelLeadFour ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalVelLead_four_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 5` displacement LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_dispLead_five {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) •
        iteratedDeriv (5 + 1) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalDispLeadFive ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalDispLead_five_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact `k = 5` velocity LTE leading vector for `modalForcedDispVec` at `t = 0`. -/
theorem modalForcedDispVec_velLead_five {ζ ω0 p0 ωf : ℝ} (hω0 : 0 < ω0) (hζ : |ζ| < 1)
    (hres : ζ ≠ 0 ∨ ωf ^ 2 ≠ ω0 ^ 2) (u0 v0 : ℝ) :
    (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) •
        iteratedDeriv (5 + 2) (modalForcedDispVec ζ ω0 p0 ωf u0 v0) 0 =
      EuclideanSpace.single 0 (modalVelLeadFive ζ ω0 p0 ωf u0 v0) := by
  rw [smul_iteratedDeriv_modalForcedDispVec, modalVelLead_five_of_ode
    (contDiff_modalForcedDisp ζ ω0 p0 ωf u0 v0) (modalForcedDisp_zero ζ ω0 p0 ωf u0 v0)
    (deriv_modalForcedDisp_zero hω0 hζ p0 ωf u0 v0) (modalForcedDisp_ode_deriv hω0 hζ hres u0 v0)]

/-- Exact algebraic difference `modalDispLeadFivePaper - modalDispLeadFive`. -/
lemma modalDispLeadFivePaper_sub_modalDispLeadFive (ζ ω0 p0 ωf u0 v0 : ℝ) :
    modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 - modalDispLeadFive ζ ω0 p0 ωf u0 v0 =
      -(40 / 137 : ℝ) * p0 * ωf * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2) := by
  rw [modalDispLeadFivePaper_def, modalDispLeadFive_def]
  ring

/-- Non-equality `modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 ≠ modalDispLeadFive ζ ω0 p0 ωf u0 v0`
whenever `p0 ≠ 0`, `ωf ≠ 0`, `0 < ω0`, `ζ ≠ 0`, and `2 * ω0^2 * (1 - 2 * ζ^2) + ωf^2 ≠ 0`. -/
theorem modalDispLeadFivePaper_ne_modalDispLeadFive {ζ ω0 p0 ωf : ℝ} (hp0 : p0 ≠ 0)
    (hωf : ωf ≠ 0) (hω0 : 0 < ω0) (hζ : ζ ≠ 0)
    (hsum : 2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2 ≠ 0) (u0 v0 : ℝ) :
    modalDispLeadFivePaper ζ ω0 p0 ωf u0 v0 ≠ modalDispLeadFive ζ ω0 p0 ωf u0 v0 := by
  intro heq
  have hdiff := modalDispLeadFivePaper_sub_modalDispLeadFive ζ ω0 p0 ωf u0 v0
  rw [heq, sub_self] at hdiff
  have hc : (-(40 / 137 : ℝ)) ≠ 0 := by norm_num
  have hnz : -(40 / 137 : ℝ) * p0 * ωf * ω0 * ζ * (2 * ω0 ^ 2 * (1 - 2 * ζ ^ 2) + ωf ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hp0) hωf) hω0.ne') hζ) hsum
  exact hnz hdiff.symm

/-- Concrete non-vacuous benchmark witness at `(ζ, ω0, p0, ωf, u0) = (1/2, 1, 1, 1, 1)` proving
that `(1 / (6 * H^{(5)})) • u^{(6)}(0)` strictly disagrees with `modalDispLeadFivePaper`. -/
theorem modalDispLeadFivePaper_ne_example (v0 : ℝ) :
    modalDispLeadFivePaper (1 / 2) 1 1 1 1 v0 ≠ modalDispLeadFive (1 / 2) 1 1 1 1 v0 ∧
      (1 / (((5 + 1 : ℕ) : ℝ) * (harmonic 5 : ℝ))) •
          iteratedDeriv (5 + 1) (modalForcedDispVec (1 / 2) 1 1 1 1 v0) 0 ≠
        EuclideanSpace.single 0 (modalDispLeadFivePaper (1 / 2) 1 1 1 1 v0) := by
  have hne : modalDispLeadFivePaper (1 / 2) 1 1 1 1 v0 ≠ modalDispLeadFive (1 / 2) 1 1 1 1 v0 :=
    modalDispLeadFivePaper_ne_modalDispLeadFive one_ne_zero one_ne_zero zero_lt_one
      (by norm_num) (by norm_num) 1 v0
  refine ⟨hne, ?_⟩
  have hω0 : (0 : ℝ) < 1 := zero_lt_one
  have hζ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hres : (1 / 2 : ℝ) ≠ 0 ∨ (1 : ℝ) ^ 2 ≠ (1 : ℝ) ^ 2 := Or.inl (by norm_num)
  rw [modalForcedDispVec_dispLead_five hω0 hζ hres 1 v0]
  intro heq
  apply hne
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq
  simpa using h0.symm

end Papers.arxiv_2406_02839
