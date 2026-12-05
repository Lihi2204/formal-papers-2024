module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.ForwardRiccatiApriori1
public import Papers.arxiv_2412_20650.ForwardRiccatiApriori2

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Global Solvability of the Forward Mean-Field LQ Riccati Equations (`Corollary 3.2`)

Establishes global existence, uniqueness, closed-loop optimal synthesis, value-function quadratic
representation (`Corollary 3.2`, `lines 509–535`), and uniform positive
definiteness of the control weights `R_{22} \gg 0`, `\widetilde{R}_{22} \gg 0` under Assumption `A3`
(`Remark 3.1`, `lines 536–542`; `line 371`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Closed-loop completion & value function**:
  `Papers.arxiv_2412_20650.forwardCostFunctional_eq_value_add_squares`,
  `Papers.arxiv_2412_20650.exists_closedLoop_isForwardOptimalControl_of_isForwardRiccatiSol`,
  `Papers.arxiv_2412_20650.forwardValueFunction_eq_of_isForwardRiccatiSol`.
- **Corollary 3.2**:
  `Papers.arxiv_2412_20650.corollary_forwardRiccati_solvability`.
- **Remark 3.1 (`lines 536–542`, `line 371`)**:
  `Papers.arxiv_2412_20650.isUniformlyPosDefOn_R22_of_isAssumptionA3`,
  `Papers.arxiv_2412_20650.isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`\label{coro: 2}`, `lines 509–535`) and `Remark 3.1` (`lines 536–542`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section ForwardRiccatiSolvability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integral_matVecMul_fluct_zero [IsProbabilityMeasure P] {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {f : Ω → EuclideanSpace ℝ (Fin l)} (hf : MemLp f 2 P) :
    ∫ ω, matVecMul M (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  have hi := hf.integrable one_le_two
  have his : Integrable (fun ω ↦ f ω - ∫ ω', f ω' ∂P) P := hi.sub (integrable_const _)
  have h0 : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  simpa only [matVecCLM_apply, h0, map_zero] using (matVecCLM M).integral_comp_comm his

private lemma setIntegral_Ioc_zero_prod [SFinite P] {T : ℝ≥0} {F : ℝ≥0 × Ω → ℝ}
    (hF : Integrable F ((timeMeasure T).prod P)) :
    ∫ p in Ioc (0 : ℝ≥0) T ×ˢ univ, F p ∂((timeMeasure T).prod P) =
      ∫ p, F p ∂((timeMeasure T).prod P) := by
  have hs := integral_prod_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ T) hF
  rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, Measure.zero_prod, integral_zero_measure,
    zero_add] at hs
  exact hs.symm

private lemma setIntegral_Ioc_zero_time {T : ℝ≥0} {g : ℝ≥0 → ℝ}
    (hg : Integrable g (timeMeasure T)) :
    ∫ t in Ioc (0 : ℝ≥0) T, g t ∂(timeMeasure T) = ∫ t, g t ∂(timeMeasure T) := by
  have hs := integral_timeMeasure_eq_add_Ioc (bot_le : (0 : ℝ≥0) ≤ T) hg
  rw [show (⊥ : ℝ≥0) = 0 from rfl, timeMeasure_zero, integral_zero_measure, zero_add] at hs
  exact hs.symm

private lemma memProgressiveL2_stackVec {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hv : MemProgressiveL2 ℱ P T v) (hu : MemProgressiveL2 ℱ P T u) :
    MemProgressiveL2 ℱ P T (fun t ω ↦ stackVec (v t ω) (u t ω)) := by
  rw [show (fun t ω ↦ stackVec (v t ω) (u t ω)) =
      (fun t ω ↦ matVecMul (blockInl n m) (v t ω)) +
      fun t ω ↦ matVecMul (blockInr n m) (u t ω) from
    funext fun t ↦ funext fun ω ↦ stackVec_def _ _]
  exact (hv.matVecMul (memDetLinfty_const T (blockInl n m))).add
    (hu.matVecMul (memDetLinfty_const T (blockInr n m)))

/-- Exact completion-of-squares decomposition of `2 * forwardCostFunctional` on `[0, T]` along any
global Riccati solution pair `(PiMat, PiTilde)`. -/
theorem forwardCostFunctional_eq_value_add_squares (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) {lam : ℝ} {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    (hPT : IsForwardRiccati2Sol T c w lam PiMat PiTilde)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    let X := forwardStateX hSW T c ξ u v
    2 * forwardCostFunctional hSW T c w lam ξ u v =
      ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
          ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P +
        ∫ p, ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
            (stackVec (v p.1 p.2 - expectedProcess P v p.1)
                (u p.1 p.2 - expectedProcess P u p.1) +
              matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
                forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
                (X p.1 p.2 - expectedProcess P X p.1)),
            stackVec (v p.1 p.2 - expectedProcess P v p.1)
                (u p.1 p.2 - expectedProcess P u p.1) +
              matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
                forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
                (X p.1 p.2 - expectedProcess P X p.1)⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ t, ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
            (stackVec (expectedProcess P v t) (expectedProcess P u t) +
              matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
                forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ))) (expectedProcess P X t)),
            stackVec (expectedProcess P v t) (expectedProcess P u t) +
              matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
                forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ)))
                (expectedProcess P X t)⟫_ℝ ∂(timeMeasure T) := by
  have := hSW.isProbabilityMeasure
  intro X
  have hX_sol := isForwardStateSol_forwardStateX hSW hc hξ hu hv
  have hX_prog := hX_sol.1.memProgressiveL2
  have hsplit := forwardCostOfTriple_eq_fluct_add_mean hw lam
    (hX_sol.1.memAtTimeL2 bot_le) (hX_sol.1.memAtTimeL2 le_rfl) hX_prog hv hu
  rw [← forwardCostFunctional_def] at hsplit
  have hPi_on : IsForwardRiccati1SolOn 0 T c w lam PiMat :=
    (isForwardRiccati1SolOn_zero_iff T c w lam PiMat).mpr hPi
  have hPT_on : IsForwardRiccati2SolOn 0 T c w lam PiMat PiTilde :=
    (isForwardRiccati2SolOn_zero_iff T c w lam PiMat PiTilde).mpr hPT
  have hsq1 := fluct_square_completion_Ioc hSW.ae_continuous (bot_le : (0 : ℝ≥0) ≤ T) hc hw
    hPi_on hu hv hX_sol
  have hsq2 := mean_square_completion_Ioc hSW.ae_continuous (bot_le : (0 : ℝ≥0) ≤ T) hc hw
    hPi.memDetLinfty hPi.2.1 hPT_on hu hv hX_sol
  dsimp only at hsq1 hsq2
  rw [show (⊥ : ℝ≥0) = 0 from rfl, NNReal.coe_zero] at hsq1 hsq2
  have hfl_int : Integrable (fun p : ℝ≥0 × Ω ↦
      runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (X p.1 p.2 - expectedProcess P X p.1) (v p.1 p.2 - expectedProcess P v p.1)
        (u p.1 p.2 - expectedProcess P u p.1)) ((timeMeasure T).prod P) := by
    have hXf := hX_prog.sub hX_prog.expectedProcess
    have hvf := hv.sub hv.expectedProcess; have huf := hu.sub hu.expectedProcess
    have iQ := (hXf.matVecMul hw.memDetLinfty_Q).2.integrable_inner (𝕜 := ℝ) hXf.2
    have iS1 := ((hvf.matVecMul hw.memDetLinfty_S1).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
    have iS2 := ((huf.matVecMul hw.memDetLinfty_S2).2.integrable_inner (𝕜 := ℝ) hXf.2).const_mul 2
    have iR11 := (hvf.matVecMul hw.memDetLinfty_R11).2.integrable_inner (𝕜 := ℝ) hvf.2
    have iR12 := ((huf.matVecMul hw.memDetLinfty_R12).2.integrable_inner (𝕜 := ℝ) hvf.2).const_mul 2
    have iR22 := (huf.matVecMul hw.memDetLinfty_R22).2.integrable_inner (𝕜 := ℝ) huf.2
    exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
  have hm_int : Integrable (fun t : ℝ≥0 ↦ runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ))
      (w.S2Tilde (t : ℝ)) (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
      (expectedProcess P X t) (expectedProcess P v t) (expectedProcess P u t)) (timeMeasure T) := by
    have iQ := (hX_prog.expectedProcess.matVecMul hw.memDetLinfty_QTilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2
    have iS1 := ((hv.expectedProcess.matVecMul hw.memDetLinfty_S1Tilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2).const_mul 2
    have iS2 := ((hu.expectedProcess.matVecMul hw.memDetLinfty_S2Tilde).2.integrable_inner
      (𝕜 := ℝ) hX_prog.expectedProcess.2).const_mul 2
    have iR11 := (hv.expectedProcess.matVecMul hw.memDetLinfty_R11Tilde).2.integrable_inner
      (𝕜 := ℝ) hv.expectedProcess.2
    have iR12 := ((hu.expectedProcess.matVecMul hw.memDetLinfty_R12Tilde).2.integrable_inner
      (𝕜 := ℝ) hv.expectedProcess.2).const_mul 2
    have iR22 := (hu.expectedProcess.matVecMul hw.memDetLinfty_R22Tilde).2.integrable_inner
      (𝕜 := ℝ) hu.expectedProcess.2
    have hp := ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
      (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)
    simpa only [Function.uncurry, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      hp.integral_prod_left
  have hr1_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
          (stackVec (v p.1 p.2 - expectedProcess P v p.1)
              (u p.1 p.2 - expectedProcess P u p.1) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
              (X p.1 p.2 - expectedProcess P X p.1)),
        stackVec (v p.1 p.2 - expectedProcess P v p.1)
            (u p.1 p.2 - expectedProcess P u p.1) +
          matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
            forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
            (X p.1 p.2 - expectedProcess P X p.1)⟫_ℝ) ((timeMeasure T).prod P) := by
    have hR1_mem := memDetLinfty_forwardRiccatiBlockR1 hw hPi.memDetLinfty
    have hK1 := (hPi.2.2.2.1.memDetLinfty_inv hR1_mem).mul
      (memDetLinfty_forwardRiccatiColL1 hc hw hPi.memDetLinfty)
    have hstk := (memProgressiveL2_stackVec (hv.sub hv.expectedProcess)
      (hu.sub hu.expectedProcess)).add ((hX_prog.sub hX_prog.expectedProcess).matVecMul hK1)
    exact (hstk.matVecMul hR1_mem).2.integrable_inner (𝕜 := ℝ) hstk.2
  have hr2_int : Integrable (fun t : ℝ≥0 ↦
      ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
          (stackVec (expectedProcess P v t) (expectedProcess P u t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ))) (expectedProcess P X t)),
        stackVec (expectedProcess P v t) (expectedProcess P u t) +
          matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
            forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ))) (expectedProcess P X t)⟫_ℝ)
      (timeMeasure T) := by
    have hR2_mem := memDetLinfty_forwardRiccatiBlockR2 hw hPi.memDetLinfty
    have hK2 := (hPT.2.2.2.1.memDetLinfty_inv hR2_mem).mul
      (memDetLinfty_forwardRiccatiColL2 hc hw hPT.memDetLinfty)
    have hstk := (memProgressiveL2_stackVec hv.expectedProcess hu.expectedProcess).add
      (hX_prog.expectedProcess.matVecMul hK2)
    have hp := (hstk.matVecMul hR2_mem).2.integrable_inner (𝕜 := ℝ) hstk.2
    exact hp.integral_prod_left.congr (.of_forall fun _ ↦ by
      simp [Function.uncurry, Pi.add_apply, probReal_univ, X])
  have hX0 : X 0 =ᵐ[P] ξ := hX_sol.2.zero_ae_eq hSW.ae_continuous
  have hEX0 : expectedProcess P X 0 = ∫ ω', ξ ω' ∂P := by
    rw [expectedProcess_apply]; exact integral_congr_ae hX0
  have hbd1 : ∫ ω, ⟪matVecMul (PiMat 0) (X 0 ω - expectedProcess P X 0),
        X 0 ω - expectedProcess P X 0⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ ∂P :=
    integral_congr_ae (hX0.mono fun ω hω ↦ by dsimp only; rw [hω, hEX0])
  have hbd2 : ⟪matVecMul (PiTilde 0) (expectedProcess P X 0), expectedProcess P X 0⟫_ℝ =
      ∫ _ : Ω, ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ ∂P := by
    rw [hEX0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have i1_ξ : Integrable (fun ω ↦
      ⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ) P := by
    have hξf : MemLp (fun ω ↦ ξ ω - ∫ ω', ξ ω' ∂P) 2 P := hξ.2.sub (memLp_const _)
    have hm : MemLp (fun ω ↦ matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P)) 2 P :=
      hξf.of_le_mul (c := ‖PiMat 0‖)
        (by simpa only [matVecCLM_apply] using
          (matVecCLM (PiMat 0)).continuous.comp_aestronglyMeasurable hξf.aestronglyMeasurable)
        (.of_forall fun _ ↦ norm_matVecMul_le _ _)
    exact hm.integrable_inner (𝕜 := ℝ) hξf
  have hbd_add : ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
        ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P =
      ∫ ω, ⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P), ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ ∂P +
        ∫ _ : Ω, ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ ∂P :=
    integral_add i1_ξ (integrable_const _)
  rw [setIntegral_Ioc_zero_prod hfl_int, setIntegral_Ioc_zero_prod hr1_int] at hsq1
  rw [setIntegral_Ioc_zero_time hm_int, setIntegral_Ioc_zero_time hr2_int] at hsq2
  rw [hbd1] at hsq1
  rw [hbd2] at hsq2
  linarith

/-- Closed-loop optimal control synthesis and value function representation on `[0, T]` from any
global solution pair `(PiMat, PiTilde)` of the forward Riccati equations. -/
theorem exists_closedLoop_isForwardOptimalControl_of_isForwardRiccatiSol
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    {lam : ℝ} {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    (hPT : IsForwardRiccati2Sol T c w lam PiMat PiTilde)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ) :
    (∃ uStar vStar, IsForwardOptimalControl hSW T c w lam ξ uStar vStar) ∧
      forwardValueFunction hSW T c w lam ξ =
        (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P),
            ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
          ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P := by
  have := hSW.isProbabilityMeasure
  have hPi_on : IsForwardRiccati1SolOn 0 T c w lam PiMat :=
    (isForwardRiccati1SolOn_zero_iff T c w lam PiMat).mpr hPi
  have hPT_on : IsForwardRiccati2SolOn 0 T c w lam PiMat PiTilde :=
    (isForwardRiccati2SolOn_zero_iff T c w lam PiMat PiTilde).mpr hPT
  obtain ⟨hKv, hKu⟩ := memDetLinfty_riccati1Gain le_rfl T.coe_nonneg hc hw hPi_on
  obtain ⟨hK₂v, hK₂u⟩ := memDetLinfty_riccati2Gain le_rfl T.coe_nonneg hc hw
    hPi.memDetLinfty hPT_on
  let K₁u := riccati1GainU 0 c w PiMat; let K₁v := riccati1GainV 0 c w PiMat
  let K₂u := riccati2GainU 0 c w PiMat PiTilde; let K₂v := riccati2GainV 0 c w PiMat PiTilde
  obtain ⟨u_cl, v_cl, X_cl, hu_cl, hv_cl, hXcl_sol, _, hcl_right⟩ :=
    exists_closedLoop_forwardStateSolOn hSW (bot_le : (0 : ℝ≥0) ≤ T) hc hξ
      (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T) hKu hK₂u hKv hK₂v
  have hXcl_eq : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X_cl t ω = forwardStateX hSW T c ξ u_cl v_cl t ω :=
    hXcl_sol.ae_eq_on_Icc hSW.ae_continuous hc
      (isForwardStateSol_forwardStateX hSW hc hξ hu_cl hv_cl)
  have hEu_cl : ∀ t, (0 : ℝ≥0) < t → t ≤ T →
      expectedProcess P u_cl t = matVecMul (K₂u (t : ℝ)) (expectedProcess P X_cl t) := by
    intro t ht0 htT
    have hXt := (hXcl_sol.1.memAtTimeL2 htT).2
    have his : Integrable (fun ω ↦ X_cl t ω - ∫ ω', X_cl t ω' ∂P) P :=
      (hXt.integrable one_le_two).sub (integrable_const _)
    have i1 : Integrable (fun ω ↦
        matVecMul (K₁u (t : ℝ)) (X_cl t ω - ∫ ω', X_cl t ω' ∂P)) P := by
      simpa only [matVecCLM_apply] using (matVecCLM (K₁u (t : ℝ))).integrable_comp his
    rw [expectedProcess_apply, integral_congr_ae (.of_forall fun ω ↦ (hcl_right t ht0 ω).1)]
    simp only [expectedProcess_apply]
    rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_matVecMul_fluct_zero (K₁u (t : ℝ)) hXt, zero_add]
  have hEv_cl : ∀ t, (0 : ℝ≥0) < t → t ≤ T →
      expectedProcess P v_cl t = matVecMul (K₂v (t : ℝ)) (expectedProcess P X_cl t) := by
    intro t ht0 htT
    have hXt := (hXcl_sol.1.memAtTimeL2 htT).2
    have his : Integrable (fun ω ↦ X_cl t ω - ∫ ω', X_cl t ω' ∂P) P :=
      (hXt.integrable one_le_two).sub (integrable_const _)
    have i1 : Integrable (fun ω ↦
        matVecMul (K₁v (t : ℝ)) (X_cl t ω - ∫ ω', X_cl t ω' ∂P)) P := by
      simpa only [matVecCLM_apply] using (matVecCLM (K₁v (t : ℝ))).integrable_comp his
    rw [expectedProcess_apply, integral_congr_ae (.of_forall fun ω ↦ (hcl_right t ht0 ω).2)]
    simp only [expectedProcess_apply]
    rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_matVecMul_fluct_zero (K₁v (t : ℝ)) hXt, zero_add]
  let V_quad : ℝ := ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P),
      ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
    ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P
  have hge : ∀ u v, MemProgressiveL2 ℱ P T u → MemProgressiveL2 ℱ P T v →
      V_quad ≤ 2 * forwardCostFunctional hSW T c w lam ξ u v := by
    intro u v hu hv
    have heq := forwardCostFunctional_eq_value_add_squares hSW hc hw hPi hPT hξ hu hv
    dsimp only at heq
    have h1_nn : 0 ≤ ∫ p, ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
          (stackVec (v p.1 p.2 - expectedProcess P v p.1)
              (u p.1 p.2 - expectedProcess P u p.1) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
              (forwardStateX hSW T c ξ u v p.1 p.2 -
                expectedProcess P (forwardStateX hSW T c ξ u v) p.1)),
          stackVec (v p.1 p.2 - expectedProcess P v p.1)
              (u p.1 p.2 - expectedProcess P u p.1) +
            matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
              forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
              (forwardStateX hSW T c ξ u v p.1 p.2 -
                expectedProcess P (forwardStateX hSW T c ξ u v) p.1)⟫_ℝ
        ∂((timeMeasure T).prod P) := by
      refine integral_nonneg_of_ae ?_
      obtain ⟨_, α₁, hα₁, hq₁⟩ := hPi.2.2.2.1
      have hpd := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
        (ae_timeMeasure_of_ae_Icc hq₁)
      exact hpd.mono fun p hpd_p ↦ le_trans (mul_nonneg hα₁.le (sq_nonneg _)) (hpd_p _)
    have h2_nn : 0 ≤ ∫ t, ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
          (stackVec (expectedProcess P v t) (expectedProcess P u t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ)))
              (expectedProcess P (forwardStateX hSW T c ξ u v) t)),
          stackVec (expectedProcess P v t) (expectedProcess P u t) +
            matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
              forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ)))
              (expectedProcess P (forwardStateX hSW T c ξ u v) t)⟫_ℝ ∂(timeMeasure T) := by
      refine integral_nonneg_of_ae ?_
      obtain ⟨_, α₂, hα₂, hq₂⟩ := hPT.2.2.2.1
      exact (ae_timeMeasure_of_ae_Icc hq₂).mono
        fun t hpd_t ↦ le_trans (mul_nonneg hα₂.le (sq_nonneg _)) (hpd_t _)
    dsimp only [V_quad]; linarith
  have heq_cl := forwardCostFunctional_eq_value_add_squares hSW hc hw hPi hPT hξ hu_cl hv_cl
  dsimp only at heq_cl
  have hEX_congr : ∀ t ∈ Icc 0 T,
      expectedProcess P (forwardStateX hSW T c ξ u_cl v_cl) t = expectedProcess P X_cl t := by
    intro t ht; rw [expectedProcess_apply, expectedProcess_apply]
    exact integral_congr_ae (hXcl_eq.mono fun ω hω ↦ (hω t ht).symm)
  have hr1_0 : ∫ p, ⟪matVecMul (forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
        (stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
            (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
          matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
            forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
            (forwardStateX hSW T c ξ u_cl v_cl p.1 p.2 -
              expectedProcess P (forwardStateX hSW T c ξ u_cl v_cl) p.1)),
        stackVec (v_cl p.1 p.2 - expectedProcess P v_cl p.1)
            (u_cl p.1 p.2 - expectedProcess P u_cl p.1) +
          matVecMul ((forwardRiccatiBlockR1 w (p.1 : ℝ) (PiMat (p.1 : ℝ)))⁻¹ *
            forwardRiccatiColL1 c w (p.1 : ℝ) (PiMat (p.1 : ℝ)))
            (forwardStateX hSW T c ξ u_cl v_cl p.1 p.2 -
              expectedProcess P (forwardStateX hSW T c ξ u_cl v_cl) p.1)⟫_ℝ
      ∂((timeMeasure T).prod P) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hX_ae := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).ae hXcl_eq
    have ht_ae := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
      (ae_timeMeasure_mem_Ioc T)
    filter_upwards [ht_ae, hX_ae] with p hp hXp
    have h0lt : (0 : ℝ) < (p.1 : ℝ) := NNReal.coe_pos.mpr hp.1
    have hp_icc : p.1 ∈ Icc 0 T := ⟨bot_le, hp.2⟩
    have hv_sub : v_cl p.1 p.2 - expectedProcess P v_cl p.1 =
        matVecMul (K₁v (p.1 : ℝ)) (X_cl p.1 p.2 - expectedProcess P X_cl p.1) := by
      rw [(hcl_right p.1 hp.1 p.2).2, hEv_cl p.1 hp.1 hp.2]
      dsimp only [K₁v, K₂v]
      simp only [matVecMul_sub, expectedProcess_apply]; abel
    have hu_sub : u_cl p.1 p.2 - expectedProcess P u_cl p.1 =
        matVecMul (K₁u (p.1 : ℝ)) (X_cl p.1 p.2 - expectedProcess P X_cl p.1) := by
      rw [(hcl_right p.1 hp.1 p.2).1, hEu_cl p.1 hp.1 hp.2]
      dsimp only [K₁u, K₂u]
      simp only [matVecMul_sub, expectedProcess_apply]; abel
    rw [← hXp p.1 hp_icc, hEX_congr p.1 hp_icc, hv_sub, hu_sub]
    dsimp only [K₁v, K₁u]
    rw [stackVec_riccati1Gain_add_eq_zero h0lt c w PiMat
      (X_cl p.1 p.2 - expectedProcess P X_cl p.1), matVecMul_zero, inner_zero_left, Pi.zero_apply]
  have hr2_0 : ∫ t, ⟪matVecMul (forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))
        (stackVec (expectedProcess P v_cl t) (expectedProcess P u_cl t) +
          matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
            forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ)))
            (expectedProcess P (forwardStateX hSW T c ξ u_cl v_cl) t)),
        stackVec (expectedProcess P v_cl t) (expectedProcess P u_cl t) +
          matVecMul ((forwardRiccatiBlockR2 w (t : ℝ) (PiMat (t : ℝ)))⁻¹ *
            forwardRiccatiColL2 c w (t : ℝ) (PiTilde (t : ℝ)))
            (expectedProcess P (forwardStateX hSW T c ξ u_cl v_cl) t)⟫_ℝ ∂(timeMeasure T) =
      0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_timeMeasure_mem_Ioc T] with t ht
    have h0lt : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht.1
    rw [hEX_congr t ⟨bot_le, ht.2⟩, hEv_cl t ht.1 ht.2, hEu_cl t ht.1 ht.2]
    dsimp only [K₂v, K₂u]
    rw [stackVec_riccati2Gain_add_eq_zero h0lt c w PiMat PiTilde (expectedProcess P X_cl t),
      matVecMul_zero, inner_zero_left, Pi.zero_apply]
  rw [hr1_0, hr2_0, add_zero, add_zero] at heq_cl
  have hopt : IsForwardOptimalControl hSW T c w lam ξ u_cl v_cl :=
    ⟨hu_cl, hv_cl, fun u v hu hv ↦ by
      have h1 := hge u v hu hv
      dsimp only [V_quad] at h1 heq_cl
      linarith⟩
  refine ⟨⟨u_cl, v_cl, hopt⟩, ?_⟩
  rw [forwardValueFunction_eq_of_isForwardOptimalControl hopt]
  linarith

/-- Value-function quadratic representation from any global solution `(PiMat, PiTilde)` of the
forward Riccati equations (`Corollary 3.2`, `lines 532–534`). -/
theorem forwardValueFunction_eq_of_isForwardRiccatiSol (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) {lam : ℝ} {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPi : IsForwardRiccati1Sol T c w lam PiMat)
    (hPT : IsForwardRiccati2Sol T c w lam PiMat PiTilde)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : MemAtTimeL2 ℱ P 0 ξ) :
    forwardValueFunction hSW T c w lam ξ =
      (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P),
          ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
        ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P :=
  (exists_closedLoop_isForwardOptimalControl_of_isForwardRiccatiSol hSW hc hw hPi hPT hξ).2

/-- **Corollary 3.2 (`\label{coro: 2}`, `lines 509–535` of `main.tex`)**: Under Assumptions
`A1`–`A3`, there exists `lam₀ > 0` such that for every `lam ≥ lam₀`:
1. The forward Riccati equations `\eqref{eq: Pi riccati1}` and `\eqref{eq: Pi riccati2}` admit
   unique global solutions `PiMat` and `PiTilde` on `[0, T]`.
2. Both `forwardRiccatiBlockR1` and `forwardRiccatiBlockR2` are uniformly positive definite on
   `[0, T]` (`\eqref{eq. weight1}`).
3. Problem `(FLQ_\lambda)` admits an optimal control `(u*, v*)` for every `ξ ∈ L²_{ℱ₀}` and its
   value function is given by the quadratic form of `(PiMat 0, PiTilde 0)`. -/
theorem corollary_forwardRiccati_solvability (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (ha3 : IsAssumptionA3 hSW T c w) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      ∃ PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
        IsForwardRiccati1Sol T c w lam PiMat ∧
        IsForwardRiccati2Sol T c w lam PiMat PiTilde ∧
        (∀ PiMat', IsForwardRiccati1Sol T c w lam PiMat' → EqOn PiMat' PiMat (Icc (0 : ℝ) T)) ∧
        (∀ PiTilde', IsForwardRiccati2Sol T c w lam PiMat PiTilde' →
          EqOn PiTilde' PiTilde (Icc (0 : ℝ) T)) ∧
        IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ∧
        IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ∧
        ∀ ξ, MemAtTimeL2 ℱ P 0 ξ →
          (∃ uStar vStar, IsForwardOptimalControl hSW T c w lam ξ uStar vStar) ∧
          forwardValueFunction hSW T c w lam ξ =
            (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (PiMat 0) (ξ ω - ∫ ω', ξ ω' ∂P),
                ξ ω - ∫ ω', ξ ω' ∂P⟫_ℝ +
              ⟪matVecMul (PiTilde 0) (∫ ω', ξ ω' ∂P), ∫ ω', ξ ω' ∂P⟫_ℝ) ∂P := by
  obtain ⟨ρ, hρ, lam_c, hlam_c, h_uc⟩ :=
    exists_forward_uniformConvex_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨lam₁, hlam₁, hap1⟩ := apriori_forwardRiccati1_of_isAssumptionA3 hSW hc hw ha3
  obtain ⟨lam₂, hlam₂, hap2⟩ := apriori_forwardRiccati2_of_isAssumptionA3 hSW hc hw ha3
  let lam₀ : ℝ := max (max lam_c lam₁) lam₂
  refine ⟨lam₀, lt_of_lt_of_le hlam_c ((le_max_left _ _).trans (le_max_left _ _)),
    fun lam hlam ↦ ?_⟩
  have hlam_c_le : lam_c ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hlam₁_le : lam₁ ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hlam₂_le : lam₂ ≤ lam := (le_max_right _ _).trans hlam
  obtain ⟨α₀, hα₀, M₀, hM₀, δ₀, hδ₀, hb1⟩ := hap1 lam hlam₁_le
  obtain ⟨MTilde₀, hMTilde₀, hb2⟩ := hap2 lam hlam₂_le
  have hR2_of_sol1 : ∀ PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsForwardRiccati1Sol T c w lam PiMat →
        IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) :=
    fun PiMat hPi ↦ isUniformlyPosDefOn_forwardRiccatiBlockR2_of_isForwardRiccati1Sol
      hSW hc hw hρ (h_uc lam hlam_c_le).1 hPi
  obtain ⟨PiMat, PiTilde, hPi, hPT⟩ := exists_isForwardRiccatiSol_of_apriori hc hw hα₀ hM₀ hδ₀
    hMTilde₀ hb1 hR2_of_sol1 hb2
  exact ⟨PiMat, PiTilde, hPi, hPT,
    fun _ hPi' ↦ hPi'.eqOn hc hw hPi,
    fun _ hPT' ↦ hPT'.eqOn hc hw hPi.memDetLinfty hPT,
    hPi.2.2.2.1, hPT.2.2.2.1,
    fun ξ hξ ↦ exists_closedLoop_isForwardOptimalControl_of_isForwardRiccatiSol
      hSW hc hw hPi hPT hξ⟩

/-- **Remark 3.1 (`lines 536–542`, `line 371` of `main.tex`)**: Under Assumptions `A1`–`A3`, the
fluctuation control weighting matrix `w.R22` is uniformly positive definite on `[0, T]`. -/
theorem isUniformlyPosDefOn_R22_of_isAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (ha3 : IsAssumptionA3 hSW T c w) :
    IsUniformlyPosDefOn T w.R22 := by
  obtain ⟨lam₀, _, hsol⟩ := corollary_forwardRiccati_solvability hSW hc hw ha3
  obtain ⟨PiMat, _, _, _, _, _, hR1, _⟩ := hsol lam₀ le_rfl
  exact hR1.r22_of_forwardRiccatiBlockR1

/-- **Remark 3.1 (`lines 536–542`, `line 371` of `main.tex`)**: Under Assumptions `A1`–`A3`, the
mean control weighting matrix `w.R22Tilde` is uniformly positive definite on `[0, T]`. -/
theorem isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3 (hSW : IsStandardWienerFiltration ℱ W P)
    {T : ℝ≥0} {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (ha3 : IsAssumptionA3 hSW T c w) :
    IsUniformlyPosDefOn T w.R22Tilde := by
  obtain ⟨lam₀, _, hsol⟩ := corollary_forwardRiccati_solvability hSW hc hw ha3
  obtain ⟨_, _, _, _, _, _, _, hR2, _⟩ := hsol lam₀ le_rfl
  exact hR2.r22Tilde_of_forwardRiccatiBlockR2

end ForwardRiccatiSolvability

end Papers.arxiv_2412_20650

end
