/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis,
   Miroslav Krstic, James B. Rawlings, "Moving-Horizon Estimators for Hyperbolic and Parabolic
   PDEs in 1-D", arXiv:2401.02516 (v1), https://arxiv.org/abs/2401.02516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Triangular
public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox
public import PaperLib.Analysis.PDE.DirichletHeat.NonhomogSeries
public import PaperLib.Analysis.PDE.DirichletHeat.SpectralH2
public import PaperLib.Analysis.PDE.DirichletHeat.StrongSolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2401_02516.Defs
public import Papers.arxiv_2401_02516.ParabolicBackstepping
public import Papers.arxiv_2401_02516.ParabolicBacksteppingPDE
public import Papers.arxiv_2401_02516.ParabolicKernel

import PaperLib.Analysis.IntegralEquation.Volterra.Regularity
import PaperLib.Analysis.PDE.DirichletHeat.HeatSemigroup
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

/-!
# Parabolic Plant/Observer Well-Posedness, Exponential Stability, and Explicit MHE

Strong $H^2((0, 1))$ global well-posedness (`iasson1`, `iasson2`) for the 1D parabolic plant and
nonlocal boundary observer PDEs, exponential $L^2$ stability and horizon contraction (**Theorem 5**,
`eq-overshootM`, `eq:parabolicContract`), repaired explicit Dirichlet sine-series moving-horizon
estimator (**Theorem 6**, `eq:parabolicUhatBckstep`, `eq:whatsolution`, `eq:whatinit`), and the
Section 4 Chebyshev numerical-experiment parameter witness (`sec:simParabolic`) for
`arXiv:2401.02516v1`.

## Main declarations

* `Papers.arxiv_2401_02516.existsUnique_isParabolicPlantSol`,
  `Papers.arxiv_2401_02516.existsUnique_isParabolicObsSol`.
* `Papers.arxiv_2401_02516.parabolic_err_exp_decay`,
  `Papers.arxiv_2401_02516.parabolic_err_contract`,
  `Papers.arxiv_2401_02516.parabolic_err_contract_lt_one` (**Theorem 5**).
* `Papers.arxiv_2401_02516.parabolicMHECoeff`,
  `Papers.arxiv_2401_02516.parabolicMHECoeff_def`,
  `Papers.arxiv_2401_02516.parabolic_explicit_mhe_l2`,
  `Papers.arxiv_2401_02516.parabolic_explicit_mhe_pointwise`,
  `Papers.arxiv_2401_02516.parabolic_mhe_not_tendsto_at_one` (**Theorem 6**).
* `Papers.arxiv_2401_02516.parabolicSection4Lam`,
  `Papers.arxiv_2401_02516.parabolicSection4Control`,
  `Papers.arxiv_2401_02516.isParabolicAssmp_parabolicSection4Lam`,
  `Papers.arxiv_2401_02516.exists_parabolicSection4_witness`.

## Source correspondence

* `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v1`, Sections III--IV):
  * Parabolic plant & observer well-posedness (`\label{eq:parabolicSys1}`--
    `\label{eq:parabolicObs3}`, `\label{iasson1}`--`\label{iasson7}`, L329-355):
    `existsUnique_isParabolicPlantSol`, `existsUnique_isParabolicObsSol`.
  * Theorem 5 (`\label{eq-overshootM}`, L409-435):
    `parabolic_err_exp_decay`, `parabolic_err_contract`, `parabolic_err_contract_lt_one`.
  * Theorem 6 (`\label{eq:parabolicUhatBckstep}`, L437-503): `parabolicMHECoeff`,
    `parabolic_explicit_mhe_l2`,
    `parabolic_explicit_mhe_pointwise`, `parabolic_mhe_not_tendsto_at_one`.
  * Section IV (`\label{sec:simParabolic}`, L511-518):
    `parabolicSection4Lam`, `parabolicSection4Control`, `exists_parabolicSection4_witness`.

## Formalization Notes

* Equations `\eqref{eq:whatsolution}` (L446-447) and `\eqref{eq:parabolicTarget1}` (L492) write
  $l(1, y)[u_x(1, \tau) - k(1, 1) U(\tau)]$ instead of $l(1, y)\,u_x(1, \tau) - l_X(1, y)\,U(\tau)$
  (and Section III L371/L400 transposes the kernel arguments $(x, y) \leftrightarrow (y, x)$).
  `parabolicMHECoeff`, `parabolic_explicit_mhe_l2`, and `parabolic_explicit_mhe_pointwise` state
  and prove the repaired modal expansion converging in $L^2((0, 1))$ and pointwise on $[0, 1)$,
  while `parabolic_mhe_not_tendsto_at_one` records that the sine series vanishes identically at
  $x = 1$ and therefore does not converge pointwise at $x = 1$ whenever $U(t) \ne 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_02516

open Filter MeasureTheory Set Topology intervalIntegral DirichletHeat TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Interval Real

/-! ### 1. Global Strong $H^2$ Well-Posedness (`iasson1`, `iasson2`) -/

section WellPosedness

/-- **Global Strong $H^2$ Well-Posedness of the Parabolic Plant PDE** (`eq:parabolicSys1`--
`eq:parabolicSys3`, `iasson1`, `iasson3`, `iasson4`, L329-335): given $\lambda \in C^1([0, 1])$,
$U \in C^2([0, \infty))$, and compatible $u_0 \in H^2((0, 1))$, there exists a unique strong
solution on $[0, \infty)$. -/
theorem existsUnique_isParabolicPlantSol {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ici 0)) {u₀ : H2₀}
    (hu₀ : IsParabolicCompat U u₀) :
    ∃ u : ℝ → H2₀, IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u ∧
      ∀ v : ℝ → H2₀, IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ v →
        ∀ t ≥ (0 : ℝ), v t = u t := by
  obtain ⟨u, hu_sol, hu0, _⟩ := exists_isStrongDirichletHeatSol hlam.lam_c1.continuousOn hU
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : L2₀)) (Ici 0))
    hu₀.bc_left hu₀.bc_right
  exact ⟨u, ⟨hu_sol, hu0⟩, fun v hv t ht ↦ hv.sol.unique hu_sol (hv.ic.trans hu0.symm) t ht⟩

/-- **Global Strong $H^2$ Well-Posedness of the Nonlocal Parabolic Observer PDE**
(`eq:parabolicObs1`--`eq:parabolicObs3`, `iasson2`, `iasson6`, `iasson7`, L342-355): given
$\lambda \in C^1([0, 1])$, compatible initial data $u_0, \hat{u}_0 \in H^2((0, 1))$, and a plant
solution `u` for boundary input `U`, there exists a unique strong $H^2$ observer solution on
$[0, \infty)$ with gain $p_1 = k(1, \cdot)$. -/
theorem existsUnique_isParabolicObsSol {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀}
    (hu₀ : IsParabolicCompat U u₀) (huHat₀ : IsParabolicCompat U uHat₀)
    {u : ℝ → H2₀} (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u) :
    ∃ uHat : ℝ → H2₀,
      IsParabolicObsSol lam hlam.lam_c1.continuousOn
        (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat ∧
      ∀ vHat : ℝ → H2₀,
        IsParabolicObsSol lam hlam.lam_c1.continuousOn
          (parabolicObsGain (parabolicKernel lam)) U uHat₀ u vHat →
        ∀ t ≥ (0 : ℝ), vHat t = uHat t := by
  let p₁ : ℝ → ℝ := parabolicObsGain (parabolicKernel lam)
  let e₀ : H2₀ := u₀ - uHat₀
  have he₀_bc : HasDirichletZeroBC e₀ := by
    rw [hasDirichletZeroBC_iff]
    dsimp only [e₀]
    rw [h2Rep_sub, ContinuousMap.sub_apply, ContinuousMap.sub_apply,
      hu₀.bc_left, huHat₀.bc_left, hu₀.bc_right, huHat₀.bc_right, sub_self, sub_self]
    exact ⟨rfl, rfl⟩
  let wTilde₀ : H2₀ := backsteppingForwardH2 lam hlam.lam_c1 e₀
  have hwTilde₀_bc : HasDirichletZeroBC wTilde₀ := by
    rw [hasDirichletZeroBC_iff]
    dsimp only [wTilde₀]
    rw [h2Rep_backsteppingForwardH2_zero, h2Rep_backsteppingForwardH2_one]
    exact (hasDirichletZeroBC_iff _).1 he₀_bc
  obtain ⟨wTilde, hw_cont, hw0, hw_props, _⟩ :=
    exists_h2_unitIntervalHeatSemigroup_sol hwTilde₀_bc
  have hwTilde_sol :
      IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const (fun _ ↦ 0) (fun _ ↦ 0) 0 wTilde :=
    { continuousOn_h2 := hw_cont
      bc_left := fun t ht ↦ ((hasDirichletZeroBC_iff _).1 (hw_props t ht).2.1).1
      bc_right := fun t ht ↦ ((hasDirichletZeroBC_iff _).1 (hw_props t ht).2.1).2
      pde := fun t ht ↦ (hw_props t ht).2.2.congr_deriv (by
        rw [lamMulLp_zero_eq_zero, add_zero, add_zero]) }
  let uTilde : ℝ → H2₀ := fun t ↦ backsteppingInverseH2 lam hlam.lam_c1 (wTilde t)
  have huTilde_sol :=
    isStrongDirichletHeatSol_backsteppingInverseH2_of_error hlam.lam_c1 hwTilde_sol
  have huTilde0 : uTilde 0 = e₀ := by
    dsimp only [uTilde]; rw [hw0]; exact backsteppingInverseH2_forward hlam.lam_c1 e₀
  let uHat : ℝ → H2₀ := fun t ↦ u t - uTilde t
  have huHat_sol :
      IsParabolicObsSol lam hlam.lam_c1.continuousOn p₁ U uHat₀ u uHat := by
    refine
      { sol :=
          { continuousOn_h2 := hu.sol.continuousOn_h2.sub huTilde_sol.continuousOn_h2
            bc_left := fun t ht ↦ by
              dsimp only [uHat]
              rw [h2Rep_sub, ContinuousMap.sub_apply, hu.sol.bc_left t ht,
                huTilde_sol.bc_left t ht, sub_zero]
            bc_right := fun t ht ↦ by
              dsimp only [uHat]
              rw [h2Rep_sub, ContinuousMap.sub_apply, hu.sol.bc_right t ht,
                huTilde_sol.bc_right t ht, sub_zero]
            pde := fun t ht ↦ ?_ }
        ic := by dsimp only [uHat]; rw [hu.ic, huTilde0]; dsimp only [e₀]; abel }
    have hd := (hu.sol.pde t ht).sub (huTilde_sol.pde t ht)
    have hval_sub : ∀ s : ℝ, Wkp.value 2 (u s) - Wkp.value 2 (uTilde s) =
        Wkp.value 2 (uHat s) := fun s ↦ by
      dsimp only [uHat]
      rw [← Wkp.valueL_apply 2 (u s - uTilde s), map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    refine (hd.congr (fun s _ ↦ (hval_sub s).symm) (hval_sub t).symm).congr_deriv ?_
    dsimp only [uHat, p₁]
    rw [h2SecondDerivLp_sub, ← hval_sub t, lamMulLp_sub, h2DerivRep_sub,
      ContinuousMap.sub_apply, show h2DerivRep (u t) ⟨1, by norm_num⟩ -
        (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uTilde t) ⟨1, by norm_num⟩) =
        h2DerivRep (uTilde t) ⟨1, by norm_num⟩ by ring,
      neg_smul]
    abel
  refine ⟨uHat, huHat_sol, fun vHat hvHat t ht ↦ ?_⟩
  let e : ℝ → H2₀ := fun s ↦ vHat s - uHat s
  have he_sol : IsStrongDirichletHeatSol lam hlam.lam_c1.continuousOn (fun _ ↦ 0)
      (fun s ↦ -(h2DerivRep (e s) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) 0 e :=
    { continuousOn_h2 := hvHat.sol.continuousOn_h2.sub huHat_sol.sol.continuousOn_h2
      bc_left := fun s hs ↦ by
        dsimp only [e]
        rw [h2Rep_sub, ContinuousMap.sub_apply, hvHat.sol.bc_left s hs,
          huHat_sol.sol.bc_left s hs, sub_self]
      bc_right := fun s hs ↦ by
        dsimp only [e]
        rw [h2Rep_sub, ContinuousMap.sub_apply, hvHat.sol.bc_right s hs,
          huHat_sol.sol.bc_right s hs, sub_self]
      pde := fun s hs ↦ by
        have hd := (hvHat.sol.pde s hs).sub (huHat_sol.sol.pde s hs)
        have hval_sub : ∀ r : ℝ, Wkp.value 2 (vHat r) - Wkp.value 2 (uHat r) =
            Wkp.value 2 (e r) := fun r ↦ by
          dsimp only [e]
          rw [← Wkp.valueL_apply 2 (vHat r - uHat r), map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        refine (hd.congr (fun r _ ↦ (hval_sub r).symm) (hval_sub s).symm).congr_deriv ?_
        dsimp only [e, p₁]
        rw [h2SecondDerivLp_sub (vHat s) (uHat s), ← hval_sub s, lamMulLp_sub,
          h2DerivRep_sub (vHat s) (uHat s), ContinuousMap.sub_apply]
        have hsm :
            (h2DerivRep (u s) ⟨1, by norm_num⟩ - h2DerivRep (vHat s) ⟨1, by norm_num⟩) •
                spatialSliceLp (parabolicObsGain (parabolicKernel lam)) -
              (h2DerivRep (u s) ⟨1, by norm_num⟩ - h2DerivRep (uHat s) ⟨1, by norm_num⟩) •
                spatialSliceLp (parabolicObsGain (parabolicKernel lam)) =
            -(h2DerivRep (vHat s) ⟨1, by norm_num⟩ - h2DerivRep (uHat s) ⟨1, by norm_num⟩) •
              spatialSliceLp (parabolicObsGain (parabolicKernel lam)) := by
          rw [← sub_smul]; congr 1; ring
        rw [← hsm]
        abel }
  have hwe_sol := isStrongDirichletHeatSol_backsteppingForwardH2_of_error hlam.lam_c1 he_sol
  have h0_sol : IsStrongDirichletHeatSol (fun _ ↦ 0) continuousOn_const
      (fun _ ↦ 0) (fun _ ↦ 0) 0 (fun _ ↦ (0 : H2₀)) :=
    { continuousOn_h2 := continuousOn_const
      bc_left := fun _ _ ↦ by rw [h2Rep_zero]; rfl
      bc_right := fun _ _ ↦ by rw [h2Rep_zero]; rfl
      pde := fun _ _ ↦ by
        have h0val : (fun _ : ℝ ↦ Wkp.value 2 (0 : H2₀)) = fun _ ↦ (0 : L2₀) := funext fun _ ↦ by
          rw [← Wkp.valueL_apply 2, map_zero]
        rw [h0val, h2SecondDerivLp_zero, lamMulLp_zero_eq_zero, add_zero, add_zero]
        exact hasDerivWithinAt_const _ _ _ }
  have hwe0 : backsteppingForwardH2 lam hlam.lam_c1 (e 0) = 0 := by
    have he0 : e 0 = 0 := by dsimp only [e]; rw [hvHat.ic, huHat_sol.ic, sub_self]
    rw [he0, map_zero]
  have hwet : backsteppingForwardH2 lam hlam.lam_c1 (e t) = 0 :=
    hwe_sol.unique h0_sol hwe0 t ht
  have het : e t = 0 := by
    calc e t = backsteppingInverseH2 lam hlam.lam_c1
          (backsteppingForwardH2 lam hlam.lam_c1 (e t)) :=
          (backsteppingInverseH2_forward hlam.lam_c1 (e t)).symm
      _ = 0 := by rw [hwet, map_zero]
  exact sub_eq_zero.1 het

end WellPosedness

/-! ### 2. Exponential Error Convergence & Horizon Contraction (Theorem 5) -/

section Theorem5

private lemma parabolic_err_exp_decay_from {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {t₀ : ℝ} {u uHat : ℝ → H2₀}
    (hu : IsStrongDirichletHeatSol lam hlam.lam_c1.continuousOn U (fun _ ↦ 0) t₀ u)
    (huHat : IsStrongDirichletHeatSol lam hlam.lam_c1.continuousOn U
      (fun t ↦ (h2DerivRep (u t) ⟨1, by norm_num⟩ - h2DerivRep (uHat t) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀ uHat)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖Wkp.value 2 (u t - uHat t)‖ ≤
      parabolicM (lamBar lam) * Real.exp (-Real.pi ^ 2 * (t - t₀)) *
        ‖Wkp.value 2 (u t₀ - uHat t₀)‖ := by
  let uTilde : ℝ → H2₀ := fun s ↦ u s - uHat s
  have huTilde_sol : IsStrongDirichletHeatSol lam hlam.lam_c1.continuousOn (fun _ ↦ 0)
      (fun s ↦ -(h2DerivRep (uTilde s) ⟨1, by norm_num⟩) •
        spatialSliceLp (parabolicObsGain (parabolicKernel lam))) t₀ uTilde :=
    { continuousOn_h2 := hu.continuousOn_h2.sub huHat.continuousOn_h2
      bc_left := fun s hs ↦ by
        dsimp only [uTilde]
        rw [h2Rep_sub, ContinuousMap.sub_apply, hu.bc_left s hs, huHat.bc_left s hs, sub_self]
      bc_right := fun s hs ↦ by
        dsimp only [uTilde]
        rw [h2Rep_sub, ContinuousMap.sub_apply, hu.bc_right s hs, huHat.bc_right s hs, sub_self]
      pde := fun s hs ↦ by
        have hd := (hu.pde s hs).sub (huHat.pde s hs)
        have hval_sub : ∀ r : ℝ, Wkp.value 2 (u r) - Wkp.value 2 (uHat r) =
            Wkp.value 2 (uTilde r) := fun r ↦ by
          dsimp only [uTilde]
          rw [← Wkp.valueL_apply 2 (u r - uHat r), map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
        refine (hd.congr (fun r _ ↦ (hval_sub r).symm) (hval_sub s).symm).congr_deriv ?_
        dsimp only [uTilde]
        rw [h2SecondDerivLp_sub, ← hval_sub s, lamMulLp_sub, h2DerivRep_sub,
          ContinuousMap.sub_apply, neg_smul]
        abel }
  let wTilde : ℝ → H2₀ := fun s ↦ backsteppingForwardH2 lam hlam.lam_c1 (uTilde s)
  have hw_sol := isStrongDirichletHeatSol_backsteppingForwardH2_of_error hlam.lam_c1 huTilde_sol
  have hw_decay : ‖Wkp.value 2 (wTilde t)‖ ≤
      Real.exp (-Real.pi ^ 2 * (t - t₀)) * ‖Wkp.value 2 (wTilde t₀)‖ := by
    simpa using hw_sol.exp_decay_homogeneous (M := 0) le_rfl (fun _ _ ↦ by simp) ht
  let K : ℝ := lamBar lam * Real.exp (2 * lamBar lam)
  have hK : 0 ≤ K := mul_nonneg (lamBar_nonneg hlam.lam_c1.continuousOn) (Real.exp_pos _).le
  have hinv_bnd : ‖Wkp.value 2 (uTilde t)‖ ≤ (1 + K) * ‖Wkp.value 2 (wTilde t)‖ := by
    have heq : uTilde t = backsteppingInverseH2 lam hlam.lam_c1 (wTilde t) :=
      (backsteppingInverseH2_forward hlam.lam_c1 (uTilde t)).symm
    rw [heq, value_backsteppingInverseH2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_backsteppingInverseL2_le hlam.lam_c1) (norm_nonneg _))
  have hfwd_bnd : ‖Wkp.value 2 (wTilde t₀)‖ ≤
      (1 + K) * Real.exp K * ‖Wkp.value 2 (uTilde t₀)‖ := by
    dsimp only [wTilde]
    rw [value_backsteppingForwardH2]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_backsteppingForwardL2_le hlam.lam_c1) (norm_nonneg _))
  have h1 : (1 + K) * ‖Wkp.value 2 (wTilde t)‖ ≤
      (1 + K) * (Real.exp (-Real.pi ^ 2 * (t - t₀)) * ‖Wkp.value 2 (wTilde t₀)‖) :=
    mul_le_mul_of_nonneg_left hw_decay (by linarith)
  have h2 : (1 + K) * (Real.exp (-Real.pi ^ 2 * (t - t₀)) * ‖Wkp.value 2 (wTilde t₀)‖) ≤
      (1 + K) * (Real.exp (-Real.pi ^ 2 * (t - t₀)) *
        ((1 + K) * Real.exp K * ‖Wkp.value 2 (uTilde t₀)‖)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfwd_bnd (Real.exp_pos _).le) (by linarith)
  refine hinv_bnd.trans (h1.trans (h2.trans_eq ?_))
  rw [parabolicM_def]
  dsimp only [K, uTilde]
  ring

/-- **Theorem 5 (Exponential $L^2$ Error Convergence)** (`eq-overshootM`, L409-417): for every
$t \ge 0$, the parabolic plant-observer error satisfies
$\Vert u(t) - \hat{u}(t) \Vert_{L^2} \le M e^{-\pi^2 t} \Vert u_0 - \hat{u}_0 \Vert_{L^2}$ with
$M = (1 + \bar{\lambda} e^{2\bar{\lambda}})^2 e^{\bar{\lambda} e^{2\bar{\lambda}}}$. -/
theorem parabolic_err_exp_decay {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    (huHat : IsParabolicObsSol lam hlam.lam_c1.continuousOn
      (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Wkp.value 2 (u t - uHat t)‖ ≤
      parabolicM (lamBar lam) * Real.exp (-Real.pi ^ 2 * t) *
        ‖Wkp.value 2 (u₀ - uHat₀)‖ := by
  have h := parabolic_err_exp_decay_from hlam hu.sol huHat.sol ht
  rwa [sub_zero, hu.ic, huHat.ic] at h

/-- **Theorem 5 (Moving-Horizon Error Contraction Bound)** (`eq:parabolicContract`, L418-426):
for any horizon $T \ge 0$ and all $t \ge T$, $\Vert u(t) - \hat{u}(t) \Vert_{L^2} \le
M e^{-\pi^2 T} \Vert u(t - T) - \hat{u}(t - T) \Vert_{L^2}$. -/
theorem parabolic_err_contract {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    (huHat : IsParabolicObsSol lam hlam.lam_c1.continuousOn
      (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) :
    ‖Wkp.value 2 (u t - uHat t)‖ ≤
      parabolicM (lamBar lam) * Real.exp (-Real.pi ^ 2 * T) *
        ‖Wkp.value 2 (u (t - T) - uHat (t - T))‖ := by
  have ht0 : 0 ≤ t - T := by linarith
  have h := parabolic_err_exp_decay_from hlam (hu.sol.mono_Ici ht0) (huHat.sol.mono_Ici ht0)
    (by linarith : t - T ≤ t)
  rwa [sub_sub_cancel] at h

/-- Contraction factor $M e^{-\pi^2 T} < 1$ whenever $T > \frac{\ln(M)}{\pi^2}$ (L430-435). -/
theorem parabolic_err_contract_lt_one {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {T : ℝ} (hT : Real.log (parabolicM (lamBar lam)) / Real.pi ^ 2 < T) :
    parabolicM (lamBar lam) * Real.exp (-Real.pi ^ 2 * T) < 1 := by
  have hM : 0 < parabolicM (lamBar lam) :=
    parabolicM_pos (lamBar_nonneg hlam.lam_c1.continuousOn)
  have hpi2 : 0 < Real.pi ^ 2 := by positivity
  have hlog : Real.log (parabolicM (lamBar lam)) < Real.pi ^ 2 * T :=
    mul_comm T (Real.pi ^ 2) ▸ (div_lt_iff₀ hpi2).1 hT
  have hexp : parabolicM (lamBar lam) < Real.exp (Real.pi ^ 2 * T) := by
    calc parabolicM (lamBar lam) = Real.exp (Real.log (parabolicM (lamBar lam))) :=
          (Real.exp_log hM).symm
      _ < Real.exp (Real.pi ^ 2 * T) := Real.exp_lt_exp.2 hlog
  calc parabolicM (lamBar lam) * Real.exp (-Real.pi ^ 2 * T)
      < Real.exp (Real.pi ^ 2 * T) * Real.exp (-Real.pi ^ 2 * T) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, show Real.pi ^ 2 * T + -Real.pi ^ 2 * T = 0 by ring,
        Real.exp_zero]

end Theorem5

/-! ### 3. Repaired Explicit Parabolic Moving-Horizon Estimator (Theorem 6) -/

section Theorem6

/-- Explicit $k$-th Dirichlet Fourier sine coefficient (mode $n = k + 1$) of the parabolic MHE
target state $\hat{w}(\cdot, t)$ over the horizon $[t - T, t]$ (`eq:whatsolution`, `eq:whatinit`),
with the exact boundary derivative term $-l_X(1, y)\,U(\tau)$ repairing the $-k(1, 1)\,l(1, y)\,
U(\tau)$ typo in `\eqref{eq:whatsolution}` and `\eqref{eq:parabolicTarget1}`. -/
def parabolicMHECoeff (lam U : ℝ → ℝ) (u uHat : ℝ → H2₀) (t T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-dirichletHeatEigenval k * T) *
      (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
        (h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one y) +
          volterraUpperIntegral (parabolicInvKernel lam) 1
            (fun η ↦ h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one η)) y) *
          dirichletSineMode k y) +
    (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
        parabolicInvKernel lam 1 y * dirichletSineMode k y) *
      (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
        h2DerivRep (u τ) ⟨1, by norm_num⟩) -
    (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
        fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
          dirichletSineMode k y) *
      (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ) -
    Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) *
      ∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ

/-- Definitional expansion of `parabolicMHECoeff`. -/
theorem parabolicMHECoeff_def (lam U : ℝ → ℝ) (u uHat : ℝ → H2₀) (t T : ℝ) (k : ℕ) :
    parabolicMHECoeff lam U u uHat t T k =
      Real.exp (-dirichletHeatEigenval k * T) *
          (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
            (h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one y) +
              volterraUpperIntegral (parabolicInvKernel lam) 1
                (fun η ↦ h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one η)) y) *
              dirichletSineMode k y) +
        (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
            parabolicInvKernel lam 1 y * dirichletSineMode k y) *
          (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
            h2DerivRep (u τ) ⟨1, by norm_num⟩) -
        (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
            fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
              dirichletSineMode k y) *
          (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ) -
        Real.sqrt 2 * ((k : ℝ) + 1) * Real.pi * (-1 : ℝ) ^ (k + 1) *
          ∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ := by
  rfl

private lemma continuousOn_h2DerivRep_one_of_sol {lam : ℝ → ℝ}
    {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)} {U : ℝ → ℝ} {u₀ : H2₀} {u : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam U u₀ u) :
    ContinuousOn (fun τ ↦ h2DerivRep (u τ) ⟨1, by norm_num⟩) (Ici 0) := by
  have hev : Continuous fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, by norm_num⟩ :=
    continuous_eval_const (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)
  have hd : Continuous fun v : H2₀ ↦ h2DerivRep v ⟨1, by norm_num⟩ := by
    let DRepL : H2₀ →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) := Wkp.derivIntervalRepresentativeL zero_lt_one
    exact (hev.comp DRepL.continuous).congr fun v ↦ by rw [Function.comp_apply, h2DerivRep_apply]
  exact hd.comp_continuousOn hu.sol.continuousOn_h2

private lemma continuousOn_U_of_plantSol {lam : ℝ → ℝ}
    {hlam : ContinuousOn lam (Icc (0 : ℝ) 1)} {U : ℝ → ℝ} {u₀ : H2₀} {u : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam U u₀ u) :
    ContinuousOn U (Ici 0) := by
  have hev : Continuous fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f ⟨1, by norm_num⟩ :=
    continuous_eval_const (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1)
  have hr : Continuous fun v : H2₀ ↦ h2Rep v ⟨1, by norm_num⟩ :=
    (hev.comp h2RepL.continuous).congr fun v ↦ by rw [Function.comp_apply, h2RepL_apply]
  exact (hr.comp_continuousOn hu.sol.continuousOn_h2).congr fun τ hτ ↦ (hu.sol.bc_right τ hτ).symm

private lemma continuousOn_parabolicObsTargetForcing {lam : ℝ → ℝ}
    (hlam : ContDiffOn ℝ 1 lam (Icc (0 : ℝ) 1)) {U : ℝ → ℝ} {u₀ : H2₀} {u : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.continuousOn U u₀ u) :
    ContinuousOn (parabolicObsTargetForcing lam U u) (Ici 0) := by
  have h1 : ContinuousOn (fun τ ↦
      h2DerivRep (u τ) ⟨1, by norm_num⟩ • spatialSliceLp (parabolicInvKernel lam 1)) (Ici 0) :=
    (continuousOn_h2DerivRep_one_of_sol hu).smul continuousOn_const
  have h2 : ContinuousOn (fun τ ↦
      U τ • spatialSliceLp (fun x ↦
        fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, x) (1, 0)))
      (Ici 0) :=
    (continuousOn_U_of_plantSol hu).smul continuousOn_const
  exact (h1.sub h2).congr fun τ _ ↦ by rw [parabolicObsTargetForcing_def, Pi.sub_apply]

private lemma parabolicMHECoeff_eq_duhamel {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    {t T : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) (k : ℕ) :
    parabolicMHECoeff lam U u uHat t T k =
      duhamelCoeff U (parabolicObsTargetForcing lam U u)
        (Wkp.value 2 (backsteppingForwardH2 lam hlam.lam_c1 (uHat (t - T)))) (t - T) t k := by
  have hl_c2 := contDiffOn_two_parabolicInvKernel hlam.lam_c1
  let l := parabolicInvKernel lam
  let lx1 : ℝ → ℝ := fun x ↦ fderivWithin ℝ l.uncurry (triangleIcc 0 1) (1, x) (1, 0)
  have hl1_c : ContinuousOn (l 1) (Icc (0 : ℝ) 1) :=
    hl_c2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hlx1_c : ContinuousOn lx1 (Icc (0 : ℝ) 1) :=
    (((hl_c2.of_le one_le_two).continuousOn_fderivWithin
      (uniqueDiffOn_triangleIcc zero_lt_one) le_rfl).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ mem_triangleIcc.2 ⟨hx.1, hx.2, le_rfl⟩
  have hw0_repr : unitIntervalSineHilbertBasis.repr
      (Wkp.value 2 (backsteppingForwardH2 lam hlam.lam_c1 (uHat (t - T)))) k =
      Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
        (h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one y) +
          volterraUpperIntegral (parabolicInvKernel lam) 1
            (fun η ↦ h2Rep (uHat (t - T)) (projIcc 0 1 zero_le_one η)) y) *
          dirichletSineMode k y := by
    rw [unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [h2Rep_ae_eq_value (backsteppingForwardH2 lam hlam.lam_c1 (uHat (t - T))),
      ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [← hy, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hyI),
      h2Rep_backsteppingForwardH2 hlam.lam_c1]
    dsimp only
    ring
  let B := unitIntervalSineHilbertBasis
  have hF_repr : ∀ τ : ℝ, B.repr (parabolicObsTargetForcing lam U u τ) k =
      (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
          parabolicInvKernel lam 1 y * dirichletSineMode k y) *
        h2DerivRep (u τ) ⟨1, by norm_num⟩ -
      (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
            dirichletSineMode k y) * U τ := fun τ ↦ by
    rw [parabolicObsTargetForcing_def, map_sub, lp.coeFn_sub, Pi.sub_apply,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      repr_spatialSliceLp hl1_c k, repr_spatialSliceLp hlx1_c k]
    dsimp only [l, lx1]
    ring
  have ht0 : 0 ≤ t - T := by linarith
  have hIcc_Ici : Icc (t - T) t ⊆ Ici (0 : ℝ) := fun _ h ↦ ht0.trans h.1
  have hExp_c : Continuous fun τ : ℝ ↦ Real.exp (-dirichletHeatEigenval k * (t - τ)) := by fun_prop
  have hi1 : IntervalIntegrable (fun τ ↦ Real.exp (-dirichletHeatEigenval k * (t - τ)) *
      ((Real.sqrt 2 * ∫ y in (0 : ℝ)..1, parabolicInvKernel lam 1 y * dirichletSineMode k y) *
        h2DerivRep (u τ) ⟨1, by norm_num⟩)) volume (t - T) t :=
    ((hExp_c.continuousOn).mul (continuousOn_const.mul
      ((continuousOn_h2DerivRep_one_of_sol hu).mono hIcc_Ici))).intervalIntegrable_of_Icc
      (by linarith)
  have hi2 : IntervalIntegrable (fun τ ↦ Real.exp (-dirichletHeatEigenval k * (t - τ)) *
      ((Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
            dirichletSineMode k y) * U τ)) volume (t - T) t :=
    ((hExp_c.continuousOn).mul (continuousOn_const.mul
      ((continuousOn_U_of_plantSol hu).mono hIcc_Ici))).intervalIntegrable_of_Icc (by linarith)
  have hInt_F : (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
        B.repr (parabolicObsTargetForcing lam U u τ) k) =
      (Real.sqrt 2 * ∫ y in (0 : ℝ)..1, parabolicInvKernel lam 1 y * dirichletSineMode k y) *
        (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) *
          h2DerivRep (u τ) ⟨1, by norm_num⟩) -
      (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
          fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
            dirichletSineMode k y) *
        (∫ τ in (t - T)..t, Real.exp (-dirichletHeatEigenval k * (t - τ)) * U τ) := by
    rw [show (fun τ ↦ Real.exp (-dirichletHeatEigenval k * (t - τ)) *
          B.repr (parabolicObsTargetForcing lam U u τ) k) =
        fun τ ↦ Real.exp (-dirichletHeatEigenval k * (t - τ)) *
          ((Real.sqrt 2 * ∫ y in (0 : ℝ)..1, parabolicInvKernel lam 1 y * dirichletSineMode k y) *
            h2DerivRep (u τ) ⟨1, by norm_num⟩) -
          Real.exp (-dirichletHeatEigenval k * (t - τ)) *
          ((Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
              fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
                dirichletSineMode k y) * U τ) from
      funext fun τ ↦ by rw [hF_repr τ]; ring]
    rw [intervalIntegral.integral_sub hi1 hi2]
    congr 1
    · rw [← intervalIntegral.integral_const_mul
          (Real.sqrt 2 * ∫ y in (0 : ℝ)..1, parabolicInvKernel lam 1 y * dirichletSineMode k y)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    · rw [← intervalIntegral.integral_const_mul
          (Real.sqrt 2 * ∫ y in (0 : ℝ)..1,
            fderivWithin ℝ (parabolicInvKernel lam).uncurry (triangleIcc 0 1) (1, y) (1, 0) *
              dirichletSineMode k y)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [duhamelCoeff_def, sub_sub_cancel, hw0_repr, hInt_F, parabolicMHECoeff_def]
  ring

/-- **Theorem 6 ($L^2((0, 1))$ Explicit Parabolic Moving-Horizon Estimator)**
(`eq:parabolicUhatBckstep`, `eq:whatsolution`, `eq:whatinit`, L437-503): for every horizon
$T \ge 0$ and all $t \ge T$, the observer state equals the inverse backstepping transform
$\hat{u}(t) = (I - V_k^*) \hat{w}(t)$ where $\hat{w}(t) = (I + V_l^*) \hat{u}(t)$ has the exact
Duhamel Dirichlet sine-series expansion with coefficients `parabolicMHECoeff lam U u uHat t T k`
converging unconditionally in $L^2((0, 1))$. -/
theorem parabolic_explicit_mhe_l2 {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    (huHat : IsParabolicObsSol lam hlam.lam_c1.continuousOn
      (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) :
    let wHat : ℝ → H2₀ := fun τ ↦ backsteppingForwardH2 lam hlam.lam_c1 (uHat τ)
    uHat t = backsteppingInverseH2 lam hlam.lam_c1 (wHat t) ∧
      (∀ x : Icc (0 : ℝ) 1, h2Rep (uHat t) x = h2Rep (wHat t) x -
        ∫ y in x.1..1, parabolicKernel lam y x.1 * h2Rep (wHat t) (projIcc 0 1 zero_le_one y)) ∧
      HasSum (fun k : ℕ ↦ parabolicMHECoeff lam U u uHat t T k •
        unitIntervalSineHilbertBasis k) (Wkp.value 2 (wHat t)) := by
  intro wHat
  have ht0 : 0 ≤ t - T := by linarith
  have hwHat_sol := isStrongDirichletHeatSol_backsteppingForwardH2_of_obs hlam.lam_c1
    (huHat.sol.mono_Ici ht0)
  have hU_c : ContinuousOn U (Ici (t - T)) :=
    (continuousOn_U_of_plantSol hu).mono (Ici_subset_Ici.2 ht0)
  have hF_c : ContinuousOn (parabolicObsTargetForcing lam U u) (Ici (t - T)) :=
    (continuousOn_parabolicObsTargetForcing hlam.lam_c1 hu).mono (Ici_subset_Ici.2 ht0)
  have hsum := hasSum_duhamel_spatialSliceLp hwHat_sol hU_c hF_c (by linarith : t - T ≤ t)
  refine ⟨(backsteppingInverseH2_forward hlam.lam_c1 (uHat t)).symm, fun x ↦ ?_,
    hsum.congr_fun fun k ↦ ?_⟩
  · have hu_eq : uHat t = backsteppingInverseH2 lam hlam.lam_c1 (wHat t) :=
      (backsteppingInverseH2_forward hlam.lam_c1 (uHat t)).symm
    conv_lhs => rw [hu_eq]
    rw [h2Rep_backsteppingInverseH2, volterraUpperIntegral_apply]
  · rw [parabolicMHECoeff_eq_duhamel hlam hu hT ht k]

/-- **Theorem 6 (Pointwise Convergence on $[0, 1)$)** (`eq:whatsolution`, L444-455): for every
$T \ge 0$, $t \ge T$, and $x \in [0, 1)$, the Dirichlet sine partial sums with coefficients
`parabolicMHECoeff lam U u uHat t T k` converge pointwise to the continuous representative
`h2Rep (backsteppingForwardH2 lam hlam.lam_c1 (uHat t)) ⟨x, ...⟩`, and $\hat{u}(t) =
(I - V_k^*) \hat{w}(t)$. -/
theorem parabolic_explicit_mhe_pointwise {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    (huHat : IsParabolicObsSol lam hlam.lam_c1.continuousOn
      (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    let wHat : ℝ → H2₀ := fun τ ↦ backsteppingForwardH2 lam hlam.lam_c1 (uHat τ)
    uHat t = backsteppingInverseH2 lam hlam.lam_c1 (wHat t) ∧
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          parabolicMHECoeff lam U u uHat t T k * (Real.sqrt 2 * dirichletSineMode k x))
        atTop (𝓝 (h2Rep (wHat t) ⟨x, Ico_subset_Icc_self hx⟩)) := by
  intro wHat
  have ht0 : 0 ≤ t - T := by linarith
  have hwHat_sol := isStrongDirichletHeatSol_backsteppingForwardH2_of_obs hlam.lam_c1
    (huHat.sol.mono_Ici ht0)
  have hU_c : ContinuousOn U (Ici (t - T)) :=
    (continuousOn_U_of_plantSol hu).mono (Ici_subset_Ici.2 ht0)
  have hF_c : ContinuousOn (parabolicObsTargetForcing lam U u) (Ici (t - T)) :=
    (continuousOn_parabolicObsTargetForcing hlam.lam_c1 hu).mono (Ici_subset_Ici.2 ht0)
  have htend := tendsto_duhamel_partialSum_of_mem_Ico hwHat_sol hU_c hF_c
    (by linarith : t - T ≤ t) hx
  refine ⟨(backsteppingInverseH2_forward hlam.lam_c1 (uHat t)).symm, htend.congr fun N ↦ ?_⟩
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [parabolicMHECoeff_eq_duhamel hlam hu hT ht k]

/-- Failure of pointwise series convergence at the right boundary $x = 1$ whenever $U(t) \ne 0$:
every Dirichlet sine mode vanishes at $x = 1$, so the series partial sums are identically $0$ at
$x = 1$ while $\hat{w}(1, t) = U(t) \ne 0$. -/
theorem parabolic_mhe_not_tendsto_at_one {lam : ℝ → ℝ} (hlam : IsParabolicAssmp lam)
    {U : ℝ → ℝ} {u₀ uHat₀ : H2₀} {u uHat : ℝ → H2₀}
    (hu : IsParabolicPlantSol lam hlam.lam_c1.continuousOn U u₀ u)
    (huHat : IsParabolicObsSol lam hlam.lam_c1.continuousOn
      (parabolicObsGain (parabolicKernel lam)) U uHat₀ u uHat)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) (hUt : U t ≠ 0) :
    let wHat : ℝ → H2₀ := fun τ ↦ backsteppingForwardH2 lam hlam.lam_c1 (uHat τ)
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          parabolicMHECoeff lam U u uHat t T k * (Real.sqrt 2 * dirichletSineMode k 1))
        atTop (𝓝 (h2Rep (wHat t) ⟨1, by norm_num⟩)) := by
  intro wHat
  have ht0 : 0 ≤ t - T := by linarith
  have hwHat_sol := isStrongDirichletHeatSol_backsteppingForwardH2_of_obs hlam.lam_c1
    (huHat.sol.mono_Ici ht0)
  have hnot := not_tendsto_duhamel_partialSum_at_one hwHat_sol (by linarith : t - T ≤ t) hUt
  refine fun hlim ↦ hnot (hlim.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [parabolicMHECoeff_eq_duhamel hlam hu hT ht k]

end Theorem6

/-! ### 4. Section IV Parameter Witness (`sec:simParabolic`) -/

section Section4Witness

/-- Section IV Chebyshev reaction potential $\lambda(x) = 21\cos(5 \arccos x)$ (`sec:simParabolic`,
L512). -/
def parabolicSection4Lam (x : ℝ) : ℝ := 21 * Real.cos (5 * Real.arccos x)

/-- Definitional formula for `parabolicSection4Lam`. -/
theorem parabolicSection4Lam_def :
    parabolicSection4Lam = fun x : ℝ ↦ 21 * Real.cos (5 * Real.arccos x) := by rfl

/-- Pointwise evaluation formula for `parabolicSection4Lam`. -/
@[simp, grind =]
theorem parabolicSection4Lam_apply (x : ℝ) :
    parabolicSection4Lam x = 21 * Real.cos (5 * Real.arccos x) := by rfl

/-- Section IV control input $U(t) = 10\cos(2\pi t) + 7\sin(16 t)$ (`sec:simParabolic`, L512). -/
def parabolicSection4Control (t : ℝ) : ℝ := 10 * Real.cos (2 * Real.pi * t) + 7 * Real.sin (16 * t)

/-- Definitional formula for `parabolicSection4Control`. -/
theorem parabolicSection4Control_def :
    parabolicSection4Control = fun t : ℝ ↦
      10 * Real.cos (2 * Real.pi * t) + 7 * Real.sin (16 * t) := by rfl

/-- Pointwise evaluation formula for `parabolicSection4Control`. -/
@[simp, grind =]
theorem parabolicSection4Control_apply (t : ℝ) :
    parabolicSection4Control t = 10 * Real.cos (2 * Real.pi * t) + 7 * Real.sin (16 * t) := by rfl

private lemma cos_five_mul (θ : ℝ) :
    Real.cos (5 * θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
  have h2c : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
    rw [Real.cos_two_mul]
  have h2s : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h4c : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have h4s : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
  rw [show 5 * θ = 4 * θ + θ by ring, Real.cos_add, h4c, h4s, h2c, h2s]
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  calc (2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) * Real.cos θ -
        2 * (2 * Real.sin θ * Real.cos θ) * (2 * Real.cos θ ^ 2 - 1) * Real.sin θ
      = (2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) * Real.cos θ -
          4 * Real.sin θ ^ 2 * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) := by ring
    _ = (2 * (2 * Real.cos θ ^ 2 - 1) ^ 2 - 1) * Real.cos θ -
          4 * (1 - Real.cos θ ^ 2) * Real.cos θ * (2 * Real.cos θ ^ 2 - 1) := by rw [hsin2]
    _ = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by ring

private lemma parabolicSection4Lam_eqOn :
    EqOn parabolicSection4Lam (fun x : ℝ ↦ 21 * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x))
      (Icc (0 : ℝ) 1) := fun x hx ↦ by
  rw [parabolicSection4Lam_apply, cos_five_mul, Real.cos_arccos (by linarith [hx.1]) hx.2]

private lemma isFiniteMeasure_Ioo_zero_one'' :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma memLp_two_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one''
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound ((hf.aestronglyMeasurable).mono_measure Measure.restrict_le_self) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hM x (Ioo_subset_Icc_self hx))

private lemma exists_quadratic_h2 (a b : ℝ) :
    ∃ u : H2₀, ∀ x : Icc (0 : ℝ) 1, h2Rep u x = a * x.1 + b * x.1 ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ a * x + b * x ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞ω) f := by dsimp only [f]; fun_prop
  have hd : deriv f = fun x ↦ a + 2 * b * x := funext fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ b * t ^ 2) (2 * b * x) x :=
      ((hasDerivAt_pow 2 x).const_mul b).congr_deriv (by ring)
    exact (h1.add h2).deriv
  have hdd : iteratedDeriv 2 f = fun _ ↦ 2 * b := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    have h1 : HasDerivAt (fun t : ℝ ↦ a + 2 * b * t) (2 * b) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * b)).const_add a
    exact h1.deriv
  obtain ⟨u, hu0, _, _⟩ := Wkp.exists_two_of_contDiffOn
    (hf_cd.contDiffOn.of_le le_top)
    (memLp_two_Ioo_of_continuous hf_cd.continuous)
    (hd ▸ memLp_two_Ioo_of_continuous (by fun_prop))
    (hdd ▸ memLp_two_Ioo_of_continuous continuous_const)
  exact ⟨u, fun x ↦ h2Rep_eq_of_continuousOn u hf_cd.continuous.continuousOn hu0 x⟩

/-- Assumption 2 holds for `parabolicSection4Lam`
($\lambda(x) = 21\cos(5 \arccos x) \in C^1([0, 1])$). -/
theorem isParabolicAssmp_parabolicSection4Lam : IsParabolicAssmp parabolicSection4Lam := by
  refine ⟨?_⟩
  have hp : ContDiffOn ℝ 1 (fun x : ℝ ↦ 21 * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x)) (Icc (0 : ℝ) 1) :=
    (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ 21 * (16 * x ^ 5 - 20 * x ^ 3 + 5 * x)).contDiffOn
  exact hp.congr parabolicSection4Lam_eqOn

/-- **Joint Non-Vacuity Witness for Theorems 4, 5, and 6** (`sec:simParabolic`, L511-518):
with the Chebyshev reaction potential `parabolicSection4Lam` and boundary input
`parabolicSection4Control` (`U(0) = 10`), there exist compatible distinct $H^2((0, 1))$ initial
states $u_0 \ne \hat{u}_0$, global strong plant and observer solutions `u`, `uHat` jointly
satisfying Theorems 4--6, and an explicit horizon $T > \ln(M) / \pi^2$ achieving strict error
contraction `< 1`. -/
theorem exists_parabolicSection4_witness :
    ∃ (u₀ uHat₀ : H2₀) (u uHat : ℝ → H2₀) (T : ℝ),
      IsParabolicAssmp parabolicSection4Lam ∧
      ContDiffOn ℝ 2 parabolicSection4Control (Ici 0) ∧
      IsParabolicCompat parabolicSection4Control u₀ ∧
      IsParabolicCompat parabolicSection4Control uHat₀ ∧
      u₀ ≠ uHat₀ ∧
      0 < T ∧
      IsParabolicPlantSol parabolicSection4Lam
        isParabolicAssmp_parabolicSection4Lam.lam_c1.continuousOn
        parabolicSection4Control u₀ u ∧
      IsParabolicObsSol parabolicSection4Lam
        isParabolicAssmp_parabolicSection4Lam.lam_c1.continuousOn
        (parabolicObsGain (parabolicKernel parabolicSection4Lam))
        parabolicSection4Control uHat₀ u uHat ∧
      parabolicM (lamBar parabolicSection4Lam) * Real.exp (-Real.pi ^ 2 * T) < 1 ∧
      (∀ t ≥ T,
        ‖Wkp.value 2 (u t - uHat t)‖ ≤
          parabolicM (lamBar parabolicSection4Lam) * Real.exp (-Real.pi ^ 2 * T) *
            ‖Wkp.value 2 (u (t - T) - uHat (t - T))‖ ∧
        HasSum (fun k : ℕ ↦
            parabolicMHECoeff parabolicSection4Lam parabolicSection4Control u uHat t T k •
              unitIntervalSineHilbertBasis k)
          (Wkp.value 2 (backsteppingForwardH2 parabolicSection4Lam
            isParabolicAssmp_parabolicSection4Lam.lam_c1 (uHat t))) ∧
        ∀ (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1),
          Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
              parabolicMHECoeff parabolicSection4Lam parabolicSection4Control u uHat t T k *
                (Real.sqrt 2 * dirichletSineMode k x))
            atTop
            (𝓝 (h2Rep (backsteppingForwardH2 parabolicSection4Lam
                isParabolicAssmp_parabolicSection4Lam.lam_c1 (uHat t))
              ⟨x, Ico_subset_Icc_self hx⟩)))
      := by
  have hlam := isParabolicAssmp_parabolicSection4Lam
  have hU : ContDiffOn ℝ 2 parabolicSection4Control (Ici 0) := by
    have hU0 : ContDiff ℝ 2 parabolicSection4Control := by
      rw [parabolicSection4Control_def]; fun_prop
    exact hU0.contDiffOn
  have hU0_val : parabolicSection4Control 0 = 10 := by
    rw [parabolicSection4Control_apply]; simp
  obtain ⟨u₀, hu₀_rep⟩ := exists_quadratic_h2 10 0
  obtain ⟨uHat₀, huHat₀_rep⟩ := exists_quadratic_h2 20 (-10)
  have hu₀_c : IsParabolicCompat parabolicSection4Control u₀ :=
    { bc_left := by rw [hu₀_rep]; ring
      bc_right := by rw [hu₀_rep, hU0_val]; ring }
  have huHat₀_c : IsParabolicCompat parabolicSection4Control uHat₀ :=
    { bc_left := by rw [huHat₀_rep]; ring
      bc_right := by rw [huHat₀_rep, hU0_val]; ring }
  have hne : u₀ ≠ uHat₀ := fun heq ↦ by
    have hmid : h2Rep u₀ ⟨1 / 2, by norm_num⟩ = h2Rep uHat₀ ⟨1 / 2, by norm_num⟩ := by
      rw [heq]
    rw [hu₀_rep, huHat₀_rep] at hmid
    norm_num at hmid
  obtain ⟨u, hu, _⟩ := existsUnique_isParabolicPlantSol hlam hU hu₀_c
  obtain ⟨uHat, huHat, _⟩ := existsUnique_isParabolicObsSol hlam hu₀_c huHat₀_c hu
  let T : ℝ := max 1 (Real.log (parabolicM (lamBar parabolicSection4Lam)) / Real.pi ^ 2 + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_log : Real.log (parabolicM (lamBar parabolicSection4Lam)) / Real.pi ^ 2 < T :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨u₀, uHat₀, u, uHat, T, hlam, hU, hu₀_c, huHat₀_c, hne, hT_pos, hu, huHat,
    parabolic_err_contract_lt_one hlam hT_log, fun t ht ↦ ?_⟩
  exact ⟨parabolic_err_contract hlam hu huHat hT_pos.le ht,
    (parabolic_explicit_mhe_l2 hlam hu huHat hT_pos.le ht).2.2,
    fun x hx ↦ (parabolic_explicit_mhe_pointwise hlam hu huHat hT_pos.le ht hx).2⟩

end Section4Witness

end Papers.arxiv_2401_02516

end
