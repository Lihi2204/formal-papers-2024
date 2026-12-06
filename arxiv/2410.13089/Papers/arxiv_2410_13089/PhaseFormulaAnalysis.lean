module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13089.CascadedChannel
public import Papers.arxiv_2410_13089.Defs

import Papers.arxiv_2410_13089.LoSOptimization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Printed Phase Formula Evaluation and Lossless Multiport Counterexample

This module evaluates the literally printed RIS phase-shift formula (`paperPrintedPhysicsPhase`) in
Section IV-A of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx, *"Physics-Compliant Modeling
and Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`, establishes general strict
suboptimality whenever `cos(2 * arg(w * u)) ≠ -1`, constructs a concrete `L = 2`, `N_I = 2`,
`Z₀ = 50` lossless reactive multiport LoS network counterexample, and proves the sharpness of both
corrections in `optimalPhysicsPhase`, under standard Lean axioms.

## Main declarations

* `norm_sq_physicsHopFactor_paperPrinted`, `norm_sq_physicsHopFactor_paperPrinted_lt_optimal`:
  exact squared-modulus identity and general strict-suboptimality criterion for
  `paperPrintedPhysicsPhase`.
* `errataOutPhase`, `errataInPhase`, `errataLoSNetwork`, `errataPrintedZI`, `errataOptimalZI`,
  `errataLoSNetwork_multiport_assumptions`, `errataPrintedZI_realization`,
  `errataOptimalZI_realization`: concrete `L = 2`, `N_I = 2`, `Z₀ = 50` lossless reactive
  multiport LoS network satisfying all six multiport assumptions.
* `errata_channelOfImpedance_printed_norm_sq`, `errata_channelOfImpedance_optimal_norm_sq`,
  `errata_channelOfImpedance_printed_lt_optimal`, `errata_halfFix_suboptimal`: exact evaluation
  (`36` vs. `68 + 48 * √2`), strict end-to-end suboptimality, and sharpness of both the `π` shift
  and the `+arg(w * u)` sign in `optimalPhysicsPhase`.

## Source correspondence

* `main.tex`, Section IV-A, lines 348–369 (Eqs. (21)–(24)):
  `norm_sq_physicsHopFactor_paperPrinted`, `norm_sq_physicsHopFactor_paperPrinted_lt_optimal`,
  `errata_channelOfImpedance_printed_lt_optimal`, `errata_halfFix_suboptimal`.

## Formalization Notes

* `main.tex`, Section IV-A, lines 349–363 (Eqs. (21)–(23)): the printed phase-shift equations omit
  the `π` offset induced by `-I` in `Θ_ℓ - I` and invert the sign on `arg(w * u)`. See
  `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

/-! ### Printed Phase Formula Evaluation and Lossless Multiport Counterexample -/

section PrintedPhaseAnalysis

/-- Exact norm-squared formula achieved by `paperPrintedPhysicsPhase` for any LoS vectors `φ, ψ`:
`N_I ^ 2 + ‖s‖ ^ 2 - 2 * N_I * ‖s‖ * cos(2 * arg s)`, where
`s = (unitRowVec φ * unitColVec ψ) () ()`. -/
theorem norm_sq_physicsHopFactor_paperPrinted {N_I : ℕ} (φ ψ : Fin N_I → ℝ) :
    ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix (paperPrintedPhysicsPhase (unitRowVec φ) (unitColVec ψ)))‖ ^ 2 =
      (N_I : ℝ) ^ 2 + ‖(unitRowVec φ * unitColVec ψ) () ()‖ ^ 2 -
        2 * (N_I : ℝ) * ‖(unitRowVec φ * unitColVec ψ) () ()‖ *
          Real.cos (2 * Complex.arg ((unitRowVec φ * unitColVec ψ) () ())) := by
  set s : ℂ := (unitRowVec φ * unitColVec ψ) () ()
  have hfn : paperPrintedPhysicsPhase (unitRowVec φ) (unitColVec ψ) =
      fun n ↦ (-Complex.arg s) - Complex.arg (unitRowVec φ () n) -
        Complex.arg (unitColVec ψ n ()) := by
    funext n; exact paperPrintedPhysicsPhase_def _ _ n
  rw [hfn, norm_sq_physicsHopFactor_phase_offset,
    show Complex.arg s - -Complex.arg s = 2 * Complex.arg s by ring]

/-- Whenever `0 < N_I`, `s ≠ 0`, and `cos (2 * arg s) ≠ -1`, `paperPrintedPhysicsPhase` is strictly
suboptimal compared with `(‖s‖ + N_I) ^ 2`. -/
theorem norm_sq_physicsHopFactor_paperPrinted_lt_optimal {N_I : ℕ} (φ ψ : Fin N_I → ℝ)
    (hN : 0 < N_I) (hs : (unitRowVec φ * unitColVec ψ) () () ≠ 0)
    (hcos : Real.cos (2 * Complex.arg ((unitRowVec φ * unitColVec ψ) () ())) ≠ -1) :
    ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix (paperPrintedPhysicsPhase (unitRowVec φ) (unitColVec ψ)))‖ ^ 2 <
      (‖(unitRowVec φ * unitColVec ψ) () ()‖ + (N_I : ℝ)) ^ 2 := by
  set s : ℂ := (unitRowVec φ * unitColVec ψ) () ()
  rw [norm_sq_physicsHopFactor_paperPrinted]
  have hN_pos : (0 : ℝ) < (N_I : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have h1cos : 0 < 1 + Real.cos (2 * Complex.arg s) := by
    linarith [lt_of_le_of_ne (Real.neg_one_le_cos _) hcos.symm]
  have hprod_pos : 0 < 2 * (N_I : ℝ) * ‖s‖ * (1 + Real.cos (2 * Complex.arg s)) := by
    positivity
  linarith [sq_nonneg (‖s‖ - (N_I : ℝ)), hprod_pos]

/-- Outgoing two-element LoS phase vector `![π / 2, 0]`, giving
`unitRowVec errataOutPhase = [i, 1]`. -/
noncomputable def errataOutPhase : Fin 2 → ℝ :=
  ![Real.pi / 2, 0]

/-- Incoming two-element LoS phase vector `![0, 0]`, giving `unitColVec errataInPhase = [1, 1]ᵀ`. -/
def errataInPhase : Fin 2 → ℝ :=
  ![0, 0]

theorem errataOutPhase_def : errataOutPhase = ![Real.pi / 2, 0] := by
  rfl

theorem errataInPhase_def : errataInPhase = ![0, 0] := by
  rfl

/-- Concrete `L = 2`, `N_I = 2` LoS multiport impedance network matched to `Z₀ = 50` with unit path
gains (`Λ = 1`) and non-constant LoS phase profiles `errataOutPhase` and `errataInPhase`. -/
noncomputable def errataLoSNetwork : MultiportNetwork 2 2 where
  zTT := 50
  zTI := 0
  zTR := 0
  zIT := Matrix.of fun p _ ↦
    if p.1 = 0 then 100 * unitColVec errataInPhase p.2 () else 0
  ZII := Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.2 = q.2 then 50 else 0)
    else if p.1 = 1 ∧ q.1 = 0 then
      100 * (unitColVec errataInPhase * unitRowVec errataOutPhase) p.2 q.2
    else 0
  zIR := 0
  zRT := 0
  zRI := Matrix.of fun _ q ↦
    if q.1 = 1 then 100 * unitRowVec errataOutPhase () q.2 else 0
  zRR := 50

/-- Lossless reactive diagonal RIS impedance realization of `paperPrintedPhysicsPhase` at `Z₀ = 50`
on the `L = 2`, `N_I = 2` LoS witness. -/
noncomputable def errataPrintedZI (_ℓ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalImpedanceOfUnitScattering
    (fun n ↦ Complex.exp
      ((paperPrintedPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase) n : ℂ) *
        Complex.I))
    50

/-- Lossless reactive diagonal RIS impedance realization of `optimalPhysicsPhase` at `Z₀ = 50`
on the `L = 2`, `N_I = 2` LoS witness. -/
noncomputable def errataOptimalZI (_ℓ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalImpedanceOfUnitScattering
    (fun n ↦ Complex.exp
      ((optimalPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase) n : ℂ) *
        Complex.I))
    50

theorem errataLoSNetwork_def :
    errataLoSNetwork =
      { zTT := 50
        zTI := 0
        zTR := 0
        zIT := Matrix.of fun p _ ↦
          if p.1 = 0 then 100 * unitColVec errataInPhase p.2 () else 0
        ZII := Matrix.of fun p q ↦
          if p.1 = q.1 then (if p.2 = q.2 then 50 else 0)
          else if p.1 = 1 ∧ q.1 = 0 then
            100 * (unitColVec errataInPhase * unitRowVec errataOutPhase) p.2 q.2
          else 0
        zIR := 0
        zRT := 0
        zRI := Matrix.of fun _ q ↦
          if q.1 = 1 then 100 * unitRowVec errataOutPhase () q.2 else 0
        zRR := 50 } := by rfl

theorem errataPrintedZI_def (ℓ : Fin 2) :
    errataPrintedZI ℓ =
      diagonalImpedanceOfUnitScattering
        (fun n ↦ Complex.exp
          ((paperPrintedPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase) n :
            ℂ) * Complex.I))
        50 := by rfl

theorem errataOptimalZI_def (ℓ : Fin 2) :
    errataOptimalZI ℓ =
      diagonalImpedanceOfUnitScattering
        (fun n ↦ Complex.exp
          ((optimalPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase) n : ℂ) *
            Complex.I))
        50 := by rfl

private lemma unitRowVec_errataOutPhase_zero :
    unitRowVec errataOutPhase () 0 = Complex.I := by
  simp only [unitRowVec_apply, errataOutPhase_def, Matrix.cons_val_zero]
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

private lemma unitRowVec_errataOutPhase_one :
    unitRowVec errataOutPhase () 1 = 1 := by
  simp [unitRowVec_apply, errataOutPhase_def]

private lemma unitColVec_errataInPhase_apply (n : Fin 2) :
    unitColVec errataInPhase n () = 1 := by
  fin_cases n <;> simp [unitColVec_apply, errataInPhase_def]

private lemma errata_inner_eq :
    (unitRowVec errataOutPhase * unitColVec errataInPhase) () () = 1 + Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, unitRowVec_errataOutPhase_zero,
    unitRowVec_errataOutPhase_one, unitColVec_errataInPhase_apply, unitColVec_errataInPhase_apply]
  ring

private lemma norm_one_add_I_sq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
  rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num

private lemma norm_one_add_I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + Complex.I)), norm_one_add_I_sq]

private lemma arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have hre : 0 < (1 + Complex.I).re := by simp
  rw [Complex.arg_of_re_nonneg hre.le, norm_one_add_I]
  have him : (1 + Complex.I).im / Real.sqrt 2 = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
    field_simp; norm_num
  rw [him, Real.arcsin_sin] <;> linarith [Real.pi_pos]

private lemma diagonalImpedance_phase_realization {θ : Fin 2 → ℝ}
    (hsin : ∀ n, Real.sin (θ n) ≠ 0) :
    let Z := diagonalImpedanceOfUnitScattering
      (fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)) 50
    Zᴴ = -Z ∧ IsUnit (Z + (50 : ℂ) • 1) ∧ scatteringMatrix Z 50 = diagPhaseMatrix θ := by
  dsimp only
  have hZ₀ : (50 : ℂ) ≠ 0 := by norm_num
  have hZ₀_real : star (50 : ℂ) = (50 : ℂ) := by norm_num
  have hunit : ∀ n,
      star (Complex.exp ((θ n : ℂ) * Complex.I)) * Complex.exp ((θ n : ℂ) * Complex.I) = 1 := by
    intro n
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hne : ∀ n, Complex.exp ((θ n : ℂ) * Complex.I) ≠ 1 := by
    intro n h1
    have him : Real.sin (θ n) = 0 := by
      simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h1
    exact hsin n him
  refine ⟨conjTranspose_diagonalImpedanceOfUnitScattering _ 50 hZ₀_real hunit hne,
    isUnit_diagonalImpedanceOfUnitScattering_add_ref _ 50 hZ₀ hne, ?_⟩
  rw [scatteringMatrix_diagonalImpedanceOfUnitScattering _ 50 hZ₀ hne, diagPhaseMatrix_def]

/-- `errataLoSNetwork` satisfies all six multiport structural assumptions at `Z₀ = 50`, and its
normalized blocks equal the exact LoS channels with unit path gains. -/
theorem errataLoSNetwork_multiport_assumptions :
    IsUnilateralTxRx errataLoSNetwork ∧
    IsMatchedTxRx errataLoSNetwork 50 ∧
    IsSingleHopBlocked errataLoSNetwork ∧
    IsUnilateralRIS errataLoSNetwork ∧
    IsNearestNeighborRIS errataLoSNetwork ∧
    IsMatchedUncoupledRIS errataLoSNetwork 50 ∧
    normalizedRisToRx errataLoSNetwork 50 = losRisToRx 1 errataOutPhase ∧
    normalizedTxToRis errataLoSNetwork 50 = losTxToRis 1 errataInPhase ∧
    normalizedInterRis errataLoSNetwork 50 =
      losInterRis (fun _ ↦ 1) (fun _ ↦ errataInPhase) (fun _ ↦ errataOutPhase) := by
  simp only [isUnilateralTxRx_iff, isMatchedTxRx_iff, isSingleHopBlocked_iff,
    isUnilateralRIS_iff, isNearestNeighborRIS_iff, isMatchedUncoupledRIS_iff]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl⟩
    · intro ℓ hℓ; fin_cases ℓ
      · exact False.elim (hℓ rfl)
      · ext n u; simp [errataLoSNetwork]
    · intro ℓ hℓ; fin_cases ℓ
      · ext u n; simp [errataLoSNetwork]
      · exact False.elim (hℓ rfl)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    · omega
    · ext a b; simp [errataLoSNetwork]
    · omega
    · omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> omega
  · intro ℓ
    fin_cases ℓ <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [errataLoSNetwork]
  · ext ⟨⟩ n
    have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [normalizedRisToRx_def, hlast1, losRisToRx_def]
    simp only [errataLoSNetwork, Matrix.smul_apply, MultiportNetwork.risToRxBlock_apply,
      Matrix.of_apply, ↓reduceIte, Complex.ofReal_one, smul_eq_mul]
    ring
  · ext n ⟨⟩
    simp only [normalizedTxToRis_def, losTxToRis_def, errataLoSNetwork,
      Matrix.smul_apply, MultiportNetwork.txToRisBlock_apply, Matrix.of_apply, ↓reduceIte,
      Complex.ofReal_one, smul_eq_mul]
    ring
  · funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rw [normalizedInterRis_def, losInterRis_def,
      show (⟨1 - (0 : Fin 1).1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨1 - (0 : Fin 1).1 - 1, by omega⟩ : Fin 2) = 0 from rfl]
    ext a b
    simp only [errataLoSNetwork, Matrix.smul_apply, MultiportNetwork.risSubBlock_apply,
      Matrix.of_apply, one_ne_zero, ↓reduceIte, and_self, Complex.ofReal_one, smul_eq_mul]
    ring

/-- `errataPrintedZI` is skew-Hermitian (lossless reactive), has invertible shifted impedance
`Z_I + 50 • 1`, and realizes `diagPhaseMatrix (paperPrintedPhysicsPhase ...)` at `Z₀ = 50`. -/
theorem errataPrintedZI_realization (ℓ : Fin 2) :
    (errataPrintedZI ℓ)ᴴ = -errataPrintedZI ℓ ∧
    IsUnit (errataPrintedZI ℓ + (50 : ℂ) • 1) ∧
    scatteringMatrix (errataPrintedZI ℓ) 50 =
      diagPhaseMatrix
        (paperPrintedPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase)) := by
  apply diagonalImpedance_phase_realization
  intro n
  rw [paperPrintedPhysicsPhase_def, errata_inner_eq, arg_one_add_I,
    unitColVec_errataInPhase_apply, Complex.arg_one]
  fin_cases n <;> dsimp
  · rw [unitRowVec_errataOutPhase_zero, Complex.arg_I,
      show -(Real.pi / 4) - Real.pi / 2 - 0 = -(3 * Real.pi / 4) by ring,
      Real.sin_neg, neg_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
  · rw [unitRowVec_errataOutPhase_one, Complex.arg_one,
      show -(Real.pi / 4) - 0 - 0 = -(Real.pi / 4) by ring, Real.sin_neg, neg_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'

/-- `errataOptimalZI` is skew-Hermitian (lossless reactive), has invertible shifted impedance
`Z_I + 50 • 1`, and realizes `diagPhaseMatrix (optimalPhysicsPhase ...)` at `Z₀ = 50`. -/
theorem errataOptimalZI_realization (ℓ : Fin 2) :
    (errataOptimalZI ℓ)ᴴ = -errataOptimalZI ℓ ∧
    IsUnit (errataOptimalZI ℓ + (50 : ℂ) • 1) ∧
    scatteringMatrix (errataOptimalZI ℓ) 50 =
      diagPhaseMatrix
        (optimalPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase)) := by
  apply diagonalImpedance_phase_realization
  intro n
  rw [optimalPhysicsPhase_def, errata_inner_eq, arg_one_add_I,
    unitColVec_errataInPhase_apply, Complex.arg_one]
  fin_cases n <;> dsimp
  · rw [unitRowVec_errataOutPhase_zero, Complex.arg_I,
      show Real.pi + Real.pi / 4 - Real.pi / 2 - 0 = 3 * Real.pi / 4 by ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
  · rw [unitRowVec_errataOutPhase_one, Complex.arg_one,
      show Real.pi + Real.pi / 4 - 0 - 0 = Real.pi / 4 + Real.pi by ring,
      Real.sin_add_pi, neg_eq_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'

private lemma errata_losOutPhase_eq (ℓ : Fin 2) :
    losOutPhase errataOutPhase (fun _ : Fin 1 ↦ errataOutPhase) ℓ = errataOutPhase := by
  fin_cases ℓ <;> simp [losOutPhase_def]

private lemma errata_losInPhase_eq (ℓ : Fin 2) :
    losInPhase errataInPhase (fun _ : Fin 1 ↦ errataInPhase) ℓ = errataInPhase := by
  fin_cases ℓ <;> simp [losInPhase_def]

/-- Under `channelOfImpedance` on `errataLoSNetwork`, the lossless reactive RIS realization of
`paperPrintedPhysicsPhase` achieves channel gain `‖h‖ ^ 2 = 36`. -/
theorem errata_channelOfImpedance_printed_norm_sq :
    ‖channelOfImpedance errataLoSNetwork errataPrintedZI 50‖ ^ 2 = 36 := by
  rcases errataLoSNetwork_multiport_assumptions with
    ⟨_, _, hBlock, hUniR, hNN, hMatchR, hRL, hIT, hInter⟩
  have hZ₀ : (50 : ℂ) ≠ 0 := by norm_num
  rw [channelOfImpedance_eq_physicsCompliantChannel errataLoSNetwork errataPrintedZI 50
    hBlock hUniR hNN hMatchR hZ₀ (fun ℓ ↦ (errataPrintedZI_realization ℓ).2.1),
    hRL, hIT, hInter]
  have hΘ : (fun ℓ : Fin 2 ↦ scatteringMatrix (errataPrintedZI ℓ) 50) =
      fun _ℓ : Fin 2 ↦ diagPhaseMatrix
        (paperPrintedPhysicsPhase (unitRowVec errataOutPhase) (unitColVec errataInPhase)) :=
    funext fun ℓ ↦ (errataPrintedZI_realization ℓ).2.2
  rw [hΘ, physicsCompliantChannel_los_eq_prod, totalPathGain_def, norm_mul, mul_pow,
    norm_prod, ← Finset.prod_pow, Fin.prod_univ_two]
  simp only [Fin.prod_univ_one, mul_one, Complex.ofReal_one, norm_one, one_pow, one_mul,
    errata_losOutPhase_eq, errata_losInPhase_eq]
  rw [norm_sq_physicsHopFactor_paperPrinted, errata_inner_eq, norm_one_add_I_sq, arg_one_add_I,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

/-- Under `channelOfImpedance` on `errataLoSNetwork`, the lossless reactive RIS realization of
`optimalPhysicsPhase` achieves channel gain `(2 + √2) ^ 4 = 68 + 48 * √2`. -/
theorem errata_channelOfImpedance_optimal_norm_sq :
    ‖channelOfImpedance errataLoSNetwork errataOptimalZI 50‖ ^ 2 = (2 + Real.sqrt 2) ^ 4 ∧
    (2 + Real.sqrt 2) ^ 4 = 68 + 48 * Real.sqrt 2 := by
  refine ⟨?_, ?_⟩
  · rcases errataLoSNetwork_multiport_assumptions with
      ⟨_, _, hBlock, hUniR, hNN, hMatchR, hRL, hIT, hInter⟩
    have hZ₀ : (50 : ℂ) ≠ 0 := by norm_num
    rw [channelOfImpedance_eq_physicsCompliantChannel errataLoSNetwork errataOptimalZI 50
      hBlock hUniR hNN hMatchR hZ₀ (fun ℓ ↦ (errataOptimalZI_realization ℓ).2.1),
      hRL, hIT, hInter]
    have hΘ : (fun ℓ : Fin 2 ↦ scatteringMatrix (errataOptimalZI ℓ) 50) =
        fun ℓ : Fin 2 ↦ diagPhaseMatrix (optimalPhysicsPhase
          (unitRowVec (losOutPhase errataOutPhase (fun _ ↦ errataOutPhase) ℓ))
          (unitColVec (losInPhase errataInPhase (fun _ ↦ errataInPhase) ℓ))) := by
      funext ℓ
      rw [(errataOptimalZI_realization ℓ).2.2, errata_losOutPhase_eq, errata_losInPhase_eq]
    rw [hΘ, norm_sq_physicsCompliantChannel_los_optimal, totalPathGain_def, Fin.prod_univ_two]
    simp only [Fin.prod_univ_one, mul_one, one_pow, one_mul, errata_losOutPhase_eq,
      errata_losInPhase_eq, errata_inner_eq, norm_one_add_I]
    ring
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (26 + 8 * Real.sqrt 2 + Real.sqrt 2 ^ 2) * hsq

/-- Strict suboptimality of `paperPrintedPhysicsPhase` on the `L = 2`, `N_I = 2`, `Z₀ = 50`
lossless reactive multiport LoS network: `‖h_printed‖ ^ 2 = 36 < 68 + 48 * √2 = ‖h_optimal‖ ^ 2`. -/
theorem errata_channelOfImpedance_printed_lt_optimal :
    ‖channelOfImpedance errataLoSNetwork errataPrintedZI 50‖ ^ 2 <
      ‖channelOfImpedance errataLoSNetwork errataOptimalZI 50‖ ^ 2 := by
  rw [errata_channelOfImpedance_printed_norm_sq, errata_channelOfImpedance_optimal_norm_sq.1,
    errata_channelOfImpedance_optimal_norm_sq.2]
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  linarith

/-- Sharpness of both corrections in `optimalPhysicsPhase`: modifying only the `π` shift
(`π - arg(w * u) - ...`, giving `6`) or modifying only the sign on `arg(w * u)`
(`+arg(w * u) - ...`, giving `(2 - √2) ^ 2`) each strictly underperforms `(2 + √2) ^ 2`. -/
theorem errata_halfFix_suboptimal :
    let w := unitRowVec errataOutPhase
    let u := unitColVec errataInPhase
    let θPiOnly : Fin 2 → ℝ := fun n ↦
      Real.pi - Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ())
    let θSignOnly : Fin 2 → ℝ := fun n ↦
      Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ())
    ‖physicsHopFactor w u (diagPhaseMatrix θPiOnly)‖ ^ 2 = 6 ∧
    ‖physicsHopFactor w u (diagPhaseMatrix θSignOnly)‖ ^ 2 = (2 - Real.sqrt 2) ^ 2 ∧
    ‖physicsHopFactor w u (diagPhaseMatrix θPiOnly)‖ ^ 2 <
      ‖physicsHopFactor w u (diagPhaseMatrix (optimalPhysicsPhase w u))‖ ^ 2 ∧
    ‖physicsHopFactor w u (diagPhaseMatrix θSignOnly)‖ ^ 2 <
      ‖physicsHopFactor w u (diagPhaseMatrix (optimalPhysicsPhase w u))‖ ^ 2 := by
  dsimp only
  set w := unitRowVec errataOutPhase
  set u := unitColVec errataInPhase
  set s : ℂ := (w * u) () ()
  have hs_eq : s = 1 + Complex.I := errata_inner_eq
  have hs_norm_sq : ‖s‖ ^ 2 = 2 := by rw [hs_eq, norm_one_add_I_sq]
  have hs_norm : ‖s‖ = Real.sqrt 2 := by rw [hs_eq, norm_one_add_I]
  have hs_arg : Complex.arg s = Real.pi / 4 := by rw [hs_eq, arg_one_add_I]
  have hopt : ‖physicsHopFactor w u (diagPhaseMatrix (optimalPhysicsPhase w u))‖ ^ 2 =
      (2 + Real.sqrt 2) ^ 2 := by
    rw [norm_physicsHopFactor_optimalPhysicsPhase, hs_norm]; ring
  have hpi :
      ‖physicsHopFactor w u (diagPhaseMatrix fun n ↦
        (Real.pi - Complex.arg s) - Complex.arg (w () n) - Complex.arg (u n ()))‖ ^ 2 = 6 := by
    rw [norm_sq_physicsHopFactor_phase_offset, hs_norm_sq, hs_arg,
      show Real.pi / 4 - (Real.pi - Real.pi / 4) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  have hsign :
      ‖physicsHopFactor w u (diagPhaseMatrix fun n ↦
        Complex.arg s - Complex.arg (w () n) - Complex.arg (u n ()))‖ ^ 2 =
      (2 - Real.sqrt 2) ^ 2 := by
    rw [norm_sq_physicsHopFactor_phase_offset, hs_norm_sq, hs_norm, sub_self, Real.cos_zero]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -hsq
  refine ⟨hpi, hsign, ?_, ?_⟩
  · rw [hpi, hopt]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt : 0 < Real.sqrt 2 := by positivity
    nlinarith
  · rw [hsign, hopt]
    have hsqrt : 0 < Real.sqrt 2 := by positivity
    nlinarith

end PrintedPhaseAnalysis

end Papers.arxiv_2410_13089
