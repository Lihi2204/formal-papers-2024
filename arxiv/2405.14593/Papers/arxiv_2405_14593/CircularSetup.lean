module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_14593.HamiltonianFields
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular Linearization and Bifurcation Curves (`\ref{lem:previsigmapm}`)

Linearization of the Poincaré $h$-averaged system `(calHAVField)` at the circular equilibrium
`(0, 0)` and the implicit bifurcation ratio curves `\tilde{\sigma}_\pm(\delta)` and
`\sigma_\pm(L)` from `arXiv:2405.14593v1` (Sections 4.2 of compiled `Averaged.tex`).

## Main declarations

* **Linearization (`\eqref{origin_critical_variational}`, `\eqref{Xxietasigma}`)**:
  `gCirc`, `betaCirc`, `tildeBetaCirc`, `aCirc`, `bCirc`, `cCircPlus`, `cCircMinus`, `Xxi`,
  `Xeta`, `calXPlus`, `calXMinus`, `aDeltaPlus`, `aDeltaMinus`, `originJac`,
  `calXPlus_eq_aDeltaPlus`, `calXMinus_eq_aDeltaMinus`, `aDeltaPlus_eq_cCircPlus`,
  `aDeltaMinus_eq_cCircMinus`, `originJac_trace`, `originJac_det`, `originJac_sq_of_det_zero`,
  `Xxi_scaling`, `Xeta_scaling`, `calHAVField_zero`, `hasFDerivAt_calHAV_zero`,
  `hasFDerivAt_calHAVField_zero`.
* **Bifurcation curves (`\ref{lem:previsigmapm}`)**:
  `aCirc_mResonance_half`, `aCirc_strictAntiOn`, `bCirc_sq_eq`, `bCirc_strictAntiOn`,
  `aDeltaPlus_strictAntiOn`, `calXPlus_strictAntiOn`, `aDeltaMinus_strictAntiOn`,
  `calXMinus_strictAntiOn`, `aDeltaMinus_neg_of_Ioc`, `calXMinus_neg_of_Ioc`,
  `exists_unique_aDeltaPlus`, `exists_unique_aDeltaMinus`, `tildeSigmaPlus`, `tildeSigmaMinus`,
  `sigmaPlus`, `sigmaMinus`, `aDeltaPlus_eq_zero_iff`, `aDeltaMinus_eq_zero_iff`,
  `calXPlus_eq_zero_iff`, `calXMinus_eq_zero_iff`, `tildeSigmaPlus_zero`, `tildeSigmaMinus_zero`,
  `sigmaPlus_zero`, `sigmaMinus_zero`, `tildeSigmaPlus_mem_Icc`, `tildeSigmaMinus_mem_Icc`,
  `tildeSigmaPlus_mem_Ioo`, `tildeSigmaMinus_mem_Ioo`, `sigmaPlus_mem_Ioo`, `sigmaMinus_mem_Ioo`,
  `tildeSigmaMinus_lt_tildeSigmaPlus`, `sigmaMinus_lt_sigmaPlus`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped Topology

/-! ### Section 1: Linearization of `calHAVField` at `(0, 0)` and Scaling Formulas -/

/-- Circular frequency prefactor `g(L) = \rho_0 / (8 L^{10})`. -/
noncomputable def gCirc (L : ℝ) : ℝ := rho0 / (8 * L ^ 10)
/-- Perturbed oblateness factor `\beta(L) = 1 + d_0 \alpha(L)^3 L^4 / 4`. -/
noncomputable def betaCirc (L : ℝ) : ℝ := 1 + d0 * (alpha L) ^ 3 * L ^ 4 / 4
/-- Resonant coupling factor `\widetilde{\beta}(L) = d_1 \alpha(L)^3 L^4 / 12`. -/
noncomputable def tildeBetaCirc (L : ℝ) : ℝ := d1 * (alpha L) ^ 3 * L ^ 4 / 12
/-- Circular secular quadratic `\mathbf{a}(\sigma) = 1 - 16 \sigma - 20 \sigma^2`. -/
def aCirc (s : ℝ) : ℝ := 1 - 16 * s - 20 * s ^ 2
/-- Circular resonant factor `\mathbf{b}(\sigma) = (2\sigma + 3)\sqrt{3 - 4\sigma - 4\sigma^2}`. -/
noncomputable def bCirc (s : ℝ) : ℝ := (2 * s + 3) * Real.sqrt (3 - 4 * s - 4 * s ^ 2)
/-- Combined secular-resonant coefficient `\mathbf{c}_+(\sigma)`. -/
noncomputable def cCircPlus (s : ℝ) : ℝ := (U2_00 / 2) * aCirc s + (5 * U2_10 / 3) * bCirc s
/-- Combined secular-resonant coefficient `\mathbf{c}_-(\sigma)`. -/
noncomputable def cCircMinus (s : ℝ) : ℝ := (U2_00 / 2) * aCirc s - (5 * U2_10 / 3) * bCirc s
/-- Variational coefficient `X^{\xi}(\Gamma; L)` in the circular linearization. -/
noncomputable def Xxi (Γ L : ℝ) : ℝ :=
  B0 L (L / 2) Γ + (alpha L) ^ 3 * B1 L (L / 2) Γ +
    4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) Γ) * Qt1 L (L / 2) Γ
/-- Variational coefficient `X^{\eta}(\Gamma; L)` in the circular linearization. -/
noncomputable def Xeta (Γ L : ℝ) : ℝ :=
  B0 L (L / 2) Γ + (alpha L) ^ 3 * B1 L (L / 2) Γ -
    4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) Γ) * Qt1 L (L / 2) Γ
/-- Scaled circular coefficient `\mathcal{X}_+(\sigma; L)`. -/
noncomputable def calXPlus (s L : ℝ) : ℝ :=
  betaCirc L * aCirc s + (1 / 12 : ℝ) * d1 * (alpha L) ^ 3 * L ^ 4 * bCirc s
/-- Scaled circular coefficient `\mathcal{X}_-(\sigma; L)`. -/
noncomputable def calXMinus (s L : ℝ) : ℝ :=
  betaCirc L * aCirc s - (1 / 12 : ℝ) * d1 * (alpha L) ^ 3 * L ^ 4 * bCirc s
/-- Parametric delta-form `\mathbf{A}_+(\sigma; \delta)`. -/
noncomputable def aDeltaPlus (s d : ℝ) : ℝ :=
  aCirc s * (1 + (U2_00 / 2) * d) + (5 * U2_10 / 3) * d * bCirc s
/-- Parametric delta-form `\mathbf{A}_-(\sigma; \delta)`. -/
noncomputable def aDeltaMinus (s d : ℝ) : ℝ :=
  aCirc s * (1 + (U2_00 / 2) * d) - (5 * U2_10 / 3) * d * bCirc s
/-- Unified signed parametric delta-form `\mathbf{A}_{\mathrm{sgn}}(\sigma; \delta)`. -/
noncomputable def aDelta (sgn s d : ℝ) : ℝ :=
  aCirc s * (1 + (U2_00 / 2) * d) + sgn * (5 * U2_10 / 3) * d * bCirc s
/-- Jacobian matrix `M(\Gamma; L)` of `calHAVField L \Gamma` at `(0, 0)`. -/
noncomputable def originJac (L Γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -gCirc L * Xeta Γ L)
    else (if j = 0 then gCirc L * Xxi Γ L else 0)

lemma gCirc_def (L : ℝ) : gCirc L = rho0 / (8 * L ^ 10) := rfl
lemma betaCirc_def (L : ℝ) : betaCirc L = 1 + d0 * (alpha L) ^ 3 * L ^ 4 / 4 := rfl
lemma tildeBetaCirc_def (L : ℝ) : tildeBetaCirc L = d1 * (alpha L) ^ 3 * L ^ 4 / 12 := rfl
lemma aCirc_def (s : ℝ) : aCirc s = 1 - 16 * s - 20 * s ^ 2 := rfl
lemma bCirc_def (s : ℝ) : bCirc s = (2 * s + 3) * Real.sqrt (3 - 4 * s - 4 * s ^ 2) := rfl
lemma cCircPlus_def (s : ℝ) : cCircPlus s = (U2_00 / 2) * aCirc s + (5 * U2_10 / 3) * bCirc s := rfl
lemma cCircMinus_def (s : ℝ) :
    cCircMinus s = (U2_00 / 2) * aCirc s - (5 * U2_10 / 3) * bCirc s := rfl
lemma Xxi_def (Γ L : ℝ) :
    Xxi Γ L = B0 L (L / 2) Γ + (alpha L) ^ 3 * B1 L (L / 2) Γ +
      4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) Γ) * Qt1 L (L / 2) Γ := rfl
lemma Xeta_def (Γ L : ℝ) :
    Xeta Γ L = B0 L (L / 2) Γ + (alpha L) ^ 3 * B1 L (L / 2) Γ -
      4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) Γ) * Qt1 L (L / 2) Γ := rfl
lemma calXPlus_def (s L : ℝ) :
    calXPlus s L = betaCirc L * aCirc s + (1 / 12 : ℝ) * d1 * (alpha L) ^ 3 * L ^ 4 * bCirc s :=
  rfl
lemma calXMinus_def (s L : ℝ) :
    calXMinus s L = betaCirc L * aCirc s - (1 / 12 : ℝ) * d1 * (alpha L) ^ 3 * L ^ 4 * bCirc s :=
  rfl
lemma aDeltaPlus_def (s d : ℝ) :
    aDeltaPlus s d = aCirc s * (1 + (U2_00 / 2) * d) + (5 * U2_10 / 3) * d * bCirc s := rfl
lemma aDeltaMinus_def (s d : ℝ) :
    aDeltaMinus s d = aCirc s * (1 + (U2_00 / 2) * d) - (5 * U2_10 / 3) * d * bCirc s := rfl
lemma aDelta_def (sgn s d : ℝ) :
    aDelta sgn s d = aCirc s * (1 + (U2_00 / 2) * d) + sgn * (5 * U2_10 / 3) * d * bCirc s := rfl
lemma originJac_def (L Γ : ℝ) :
    originJac L Γ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -gCirc L * Xeta Γ L)
      else (if j = 0 then gCirc L * Xxi Γ L else 0) := rfl

/-- Equivalence between `calXPlus` and `aDeltaPlus`. -/
theorem calXPlus_eq_aDeltaPlus (s L : ℝ) : calXPlus s L = aDeltaPlus s (delta L) := by
  rw [calXPlus_def, aDeltaPlus_def, betaCirc_def, d0_def, d1_def, delta_def]; ring
/-- Equivalence between `calXMinus` and `aDeltaMinus`. -/
theorem calXMinus_eq_aDeltaMinus (s L : ℝ) : calXMinus s L = aDeltaMinus s (delta L) := by
  rw [calXMinus_def, aDeltaMinus_def, betaCirc_def, d0_def, d1_def, delta_def]; ring
/-- Rewriting `aCirc s + \delta(L) c_+(s)` as `aDeltaPlus s (\delta(L))`. -/
theorem aDeltaPlus_eq_cCircPlus (s L : ℝ) :
    aCirc s + delta L * cCircPlus s = aDeltaPlus s (delta L) := by
  rw [aDeltaPlus_def, cCircPlus_def]; ring
/-- Rewriting `aCirc s + \delta(L) c_-(s)` as `aDeltaMinus s (\delta(L))`. -/
theorem aDeltaMinus_eq_cCircMinus (s L : ℝ) :
    aCirc s + delta L * cCircMinus s = aDeltaMinus s (delta L) := by
  rw [aDeltaMinus_def, cCircMinus_def]; ring
/-- The linearization `originJac L \Gamma` is traceless. -/
theorem originJac_trace (L Γ : ℝ) : (originJac L Γ).trace = 0 := by
  rw [Matrix.trace_fin_two, originJac_def]; simp
/-- Determinant of `originJac L \Gamma`. -/
theorem originJac_det (L Γ : ℝ) : (originJac L Γ).det = (gCirc L) ^ 2 * Xxi Γ L * Xeta Γ L := by
  rw [Matrix.det_fin_two, originJac_def]; simp; ring

/-- Whenever `(originJac L \Gamma).\mathrm{det} = 0`, its square vanishes. -/
theorem originJac_sq_of_det_zero {L Γ : ℝ} (hdet : (originJac L Γ).det = 0) :
    originJac L Γ ^ 2 = 0 := by
  rw [originJac_det] at hdet; rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_two, originJac_def] <;>
    linear_combination hdet

private lemma B_circ_scaling (s L : ℝ) :
    B0 L (L / 2) (L * s) + (alpha L) ^ 3 * B1 L (L / 2) (L * s) =
      (3 / 2 : ℝ) * L ^ 3 * betaCirc L * aCirc s := by
  rw [B0_def, B1_def, P0_def, P0'_def, Q0_def, Q0'_def, betaCirc_def, aCirc_def]; ring

private lemma resonant_circ_scaling {s L : ℝ} (hL : 0 ≤ L) :
    4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) (L * s)) * Qt1 L (L / 2) (L * s) =
      (3 / 2 : ℝ) * L ^ 3 * ((1 / 12 : ℝ) * d1 * (alpha L) ^ 3 * L ^ 4 * bCirc s) := by
  have hP1 : P1 (L / 2) (L * s) = (L / 2) ^ 2 * (3 - 4 * s - 4 * s ^ 2) := by rw [P1_def]; ring
  have hsqrt : Real.sqrt (P1 (L / 2) (L * s)) = (L / 2) * Real.sqrt (3 - 4 * s - 4 * s ^ 2) := by
    rw [hP1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [hsqrt, Qt1_def, bCirc_def]; ring

/-- Scaling identity for `X^{\xi}(L \sigma; L)` in terms of `\mathcal{X}_+(\sigma; L)`. -/
theorem Xxi_scaling {s L : ℝ} (hL : 0 ≤ L) :
    Xxi (L * s) L = (3 / 2 : ℝ) * L ^ 3 * calXPlus s L := by
  rw [Xxi_def, calXPlus_def, B_circ_scaling, resonant_circ_scaling hL]; ring

/-- Scaling identity for `X^{\eta}(L \sigma; L)` in terms of `\mathcal{X}_-(\sigma; L)`. -/
theorem Xeta_scaling {s L : ℝ} (hL : 0 ≤ L) :
    Xeta (L * s) L = (3 / 2 : ℝ) * L ^ 3 * calXMinus s L := by
  rw [Xeta_def, calXMinus_def, B_circ_scaling, resonant_circ_scaling hL]; ring

/-- The origin `(0, 0)` is an equilibrium of `calHAVField L \Gamma`. -/
theorem calHAVField_zero (L Γ : ℝ) : calHAVField L Γ (0, 0) = (0, 0) := by
  rw [calHAVField_def, calHAVFieldXi_def, calHAVFieldEta_def]; simp

private lemma P1_half_pos {L Γ : ℝ} (hL : 0 < L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    0 < P1 (L / 2) Γ := by rw [P1_def]; exact mul_pos (by linarith) (by linarith)

private noncomputable def calHAVAux (L Γ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let y := (2 * L - q.1) / 4
  rho0 / (128 * L ^ 4 * y ^ 5) *
    (calA0Alpha L y Γ + (alpha L) ^ 3 * d1 * Real.sqrt (P1 y Γ) * Qt1 L y Γ * q.2)

/-- The origin `(0, 0)` is a critical point of `\mathcal{H}_{\AV}`. -/
theorem hasFDerivAt_calHAV_zero {L Γ : ℝ} (hL : 0 < L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ calHAV L p.2 Γ p.1) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
  have hp1 := P1_half_pos hL hΓ0 hΓ
  have hy0 : yPoincare L 0 0 = L / 2 := by rw [yPoincare_def]; ring
  have hy_cont : Continuous (fun p : ℝ × ℝ ↦ yPoincare L p.2 p.1) := by
    simp_rw [yPoincare_def]; fun_prop
  have heq : (fun p : ℝ × ℝ ↦ calHAV L p.2 Γ p.1) =ᶠ[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ calHAVAux L Γ (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 - p.2 ^ 2) := by
    filter_upwards [hy_cont.continuousAt.eventually_ne
        (by rw [hy0]; positivity : yPoincare L 0 0 ≠ 0),
      continuousAt_const.eventually_lt (hy_cont.continuousAt.sub continuousAt_const)
        (by change 0 < yPoincare L 0 0 - Γ; rw [hy0]; linarith)] with p hp1' hp2'
    rw [calHAV_eq_poly hL.ne' hp1' hp2'.le]; dsimp [calHAVAux]; rw [yPoincare_def]; ring_nf
  have haux : DifferentiableAt ℝ (calHAVAux L Γ) (0, 0) := by
    have hsq : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.sqrt (P1 ((2 * L - q.1) / 4) Γ))
        (0, 0) :=
      (by simp_rw [P1_def]; fun_prop :
        DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ P1 ((2 * L - q.1) / 4) Γ) (0, 0)).sqrt
        (by change P1 ((2 * L - 0) / 4) Γ ≠ 0
            rw [sub_zero, show 2 * L / 4 = L / 2 by ring]; exact hp1.ne')
    have hden0 : 128 * L ^ 4 * ((2 * L - (0 : ℝ)) / 4) ^ 5 ≠ 0 := by
      rw [sub_zero, show 2 * L / 4 = L / 2 by ring]; positivity
    have hden : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 128 * L ^ 4 * ((2 * L - q.1) / 4) ^ 5)
        (0, 0) := by fun_prop
    have hrat : DifferentiableAt ℝ
        (fun q : ℝ × ℝ ↦ rho0 / (128 * L ^ 4 * ((2 * L - q.1) / 4) ^ 5)) (0, 0) := by
      fun_prop (disch := simpa using hden0)
    have hnum : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ calA0Alpha L ((2 * L - q.1) / 4) Γ +
        (alpha L) ^ 3 * d1 * Real.sqrt (P1 ((2 * L - q.1) / 4) Γ) *
          Qt1 L ((2 * L - q.1) / 4) Γ * q.2) (0, 0) :=
      (by simp_rw [calA0Alpha_def, P0_def, Q0_def]; fun_prop :
          DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ calA0Alpha L ((2 * L - q.1) / 4) Γ) (0, 0)).add
        (((hsq.const_mul _).mul (by simp_rw [Qt1_def]; fun_prop :
          DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Qt1 L ((2 * L - q.1) / 4) Γ) (0, 0))).mul
          differentiableAt_snd)
    exact hrat.mul hnum
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2
  have haux0 : HasFDerivAt (calHAVAux L Γ) (fderiv ℝ (calHAVAux L Γ) (0, 0))
      ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2, (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) := by
    simpa using haux.hasFDerivAt
  have hmap : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 - p.2 ^ 2))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (0, 0) :=
    ((hf1.fun_add hf2).prodMk (hf1.fun_sub hf2)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp)
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ ↦ calHAVAux L Γ (p.1 ^ 2 + p.2 ^ 2, p.1 ^ 2 - p.2 ^ 2))
      ((fderiv ℝ (calHAVAux L Γ) (0, 0)).comp (0 : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) (0, 0) := by
    simpa only [Function.comp_def] using haux0.comp (0, 0) hmap
  exact (hcomp.congr_fderiv (ContinuousLinearMap.comp_zero _)).congr_of_eventuallyEq heq

private noncomputable def fieldCoeff (sgn L Γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let y := yPoincare L p.2 p.1
  sgn * (rho0 / (512 * L ^ 4 * y ^ 6 * Real.sqrt (P1 y Γ))) *
    (Real.sqrt (P1 y Γ) * calB0Alpha L y Γ +
      sgn * (8 * y * (alpha L) ^ 3 * d1 * P1 y Γ * Qt1 L y Γ) +
      (alpha L) ^ 3 * calBt1 L y Γ * (p.1 ^ 2 - p.2 ^ 2))

private lemma contDiffAt_fieldCoeff (sgn : ℝ) {L Γ : ℝ}
    (hL : 0 < L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) : ContDiffAt ℝ 1 (fieldCoeff sgn L Γ) (0, 0) := by
  have hp1 := P1_half_pos hL hΓ0 hΓ
  have hy0 : yPoincare L 0 0 = L / 2 := by rw [yPoincare_def]; ring
  have hsq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sqrt (P1 (yPoincare L p.2 p.1) Γ)) (0, 0) :=
    (by simp_rw [P1_def, yPoincare_def]; fun_prop :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ P1 (yPoincare L p.2 p.1) Γ) (0, 0)).sqrt
      (by rw [hy0]; exact hp1.ne')
  have hden0 : 512 * L ^ 4 * (yPoincare L 0 0) ^ 6 * Real.sqrt (P1 (yPoincare L 0 0) Γ) ≠ 0 := by
    rw [hy0]; have := Real.sqrt_pos.mpr hp1; positivity
  have hden : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ 512 * L ^ 4 * (yPoincare L p.2 p.1) ^ 6 *
      Real.sqrt (P1 (yPoincare L p.2 p.1) Γ)) (0, 0) :=
    (by simp_rw [yPoincare_def]; fun_prop :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ 512 * L ^ 4 * (yPoincare L p.2 p.1) ^ 6) (0, 0)).mul hsq
  have hB0a : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ calB0Alpha L (yPoincare L p.2 p.1) Γ) (0, 0) := by
    simp_rw [calB0Alpha_def, B0_def, B1_def, P0_def, P0'_def, Q0_def, Q0'_def, yPoincare_def]
    fun_prop
  have hm1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ sgn * (8 * yPoincare L p.2 p.1 * (alpha L) ^ 3 * d1 *
      P1 (yPoincare L p.2 p.1) Γ * Qt1 L (yPoincare L p.2 p.1) Γ)) (0, 0) := by
    simp_rw [P1_def, Qt1_def, yPoincare_def]; fun_prop
  have hm2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      (alpha L) ^ 3 * calBt1 L (yPoincare L p.2 p.1) Γ * (p.1 ^ 2 - p.2 ^ 2)) (0, 0) := by
    simp_rw [calBt1_def, P1_def, P1'_def, Qt1_def, Qt1'_def, yPoincare_def]; fun_prop
  exact (contDiffAt_const.mul (contDiffAt_const.div hden hden0)).mul
    (((hsq.mul hB0a).add hm1).add hm2)

private lemma fieldCoeff_zero_eq {sgn L Γ : ℝ} (hL : 0 < L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    fieldCoeff sgn L Γ (0, 0) = sgn * gCirc L *
      (B0 L (L / 2) Γ + (alpha L) ^ 3 * B1 L (L / 2) Γ +
        sgn * 4 * (alpha L) ^ 3 * d1 * L * Real.sqrt (P1 (L / 2) Γ) * Qt1 L (L / 2) Γ) := by
  have hp1 := P1_half_pos hL hΓ0 hΓ
  have hs_ne : Real.sqrt (P1 (L / 2) Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hy0 : yPoincare L 0 0 = L / 2 := by rw [yPoincare_def]; ring
  simp only [fieldCoeff, hy0, calB0Alpha_def, gCirc_def, zero_pow two_ne_zero, sub_self,
    mul_zero, add_zero]
  set r := Real.sqrt (P1 (L / 2) Γ)
  have hr : P1 (L / 2) Γ = r * r := (Real.sq_sqrt hp1.le).symm.trans (sq r)
  rw [hr]; field_simp [hL.ne', hs_ne]; ring

/-- Linearization and `C^1` regularity of `calHAVField L \Gamma` at the origin `(0, 0)`. -/
theorem hasFDerivAt_calHAVField_zero {L Γ : ℝ} (hL : 0 < L) (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    HasFDerivAt (calHAVField L Γ) (ODE.prodMatrixCLM (originJac L Γ)) (0, 0) ∧
      ContDiffAt ℝ 1 (calHAVField L Γ) (0, 0) := by
  have hc1 := contDiffAt_fieldCoeff (-1) hL hΓ0 hΓ
  have hc2 := contDiffAt_fieldCoeff 1 hL hΓ0 hΓ
  have heq : calHAVField L Γ =
      fun p : ℝ × ℝ ↦ (p.2 * fieldCoeff (-1) L Γ p, p.1 * fieldCoeff 1 L Γ p) := by
    funext p; rw [calHAVField_def, calHAVFieldXi_def, calHAVFieldEta_def]
    simp only [fieldCoeff]; ext <;> ring
  rw [heq]
  have hd1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul
    (hc1.differentiableAt one_ne_zero).hasFDerivAt
  have hd2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
    (hc2.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨(hd1.prodMk hd2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_),
    (contDiffAt_snd.mul hc1).prodMk (contDiffAt_fst.mul hc2)⟩
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, ODE.prodMatrixCLM_apply, originJac_def, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, fieldCoeff_zero_eq hL hΓ0 hΓ, Xxi_def, Xeta_def]
  ext <;> ring

/-! ### Section 2: Bifurcation Curves `\tilde{\sigma}_\pm` and `\sigma_\pm` -/

/-- Exact root `aCirc (m / 2) = 0`. -/
theorem aCirc_mResonance_half : aCirc (mResonance / 2) = 0 := by
  rw [aCirc_def]; linear_combination -mResonance_sq_eq

/-- Strict monotonicity (decreasing) of `aCirc` on `[0, \infty)`. -/
theorem aCirc_strictAntiOn : StrictAntiOn aCirc (Set.Ici 0) := by
  intro x hx y hy hxy; rw [aCirc_def, aCirc_def]
  have : 0 < 16 + 20 * (x + y) := by linarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  nlinarith

/-- Polynomial identity for `bCirc s ^ 2` on `[-3/2, 1/2]`. -/
lemma bCirc_sq_eq (s : ℝ) (hs0 : -(3 / 2 : ℝ) ≤ s) (hs1 : s ≤ 1 / 2) :
    bCirc s ^ 2 = 27 - 72 * s ^ 2 - 64 * s ^ 3 - 16 * s ^ 4 := by
  have hrad : 0 ≤ 3 - 4 * s - 4 * s ^ 2 := by
    rw [show 3 - 4 * s - 4 * s ^ 2 = (1 - 2 * s) * (3 + 2 * s) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  rw [bCirc_def, mul_pow, Real.sq_sqrt hrad]; ring

lemma bCirc_nonneg (s : ℝ) (hs0 : -(3 / 2 : ℝ) ≤ s) : 0 ≤ bCirc s := by
  rw [bCirc_def]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

lemma bCirc_pos (s : ℝ) (hs0 : -(3 / 2 : ℝ) < s) (hs1 : s < 1 / 2) : 0 < bCirc s := by
  have hrad : 0 < 3 - 4 * s - 4 * s ^ 2 := by
    rw [show 3 - 4 * s - 4 * s ^ 2 = (1 - 2 * s) * (3 + 2 * s) by ring]
    exact mul_pos (by linarith) (by linarith)
  rw [bCirc_def]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr hrad)

/-- Strict monotonicity (decreasing) of `bCirc` on `[0, 1/2]`. -/
theorem bCirc_strictAntiOn : StrictAntiOn bCirc (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h2 : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1, hxy]
  have h3 := pow_lt_pow_left₀ hxy hx.1 (by norm_num : 3 ≠ 0)
  have h4 := pow_lt_pow_left₀ hxy hx.1 (by norm_num : 4 ≠ 0)
  have hb_sq : bCirc y ^ 2 < bCirc x ^ 2 := by
    rw [bCirc_sq_eq x (by linarith [hx.1]) hx.2, bCirc_sq_eq y (by linarith [hy.1]) hy.2]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (bCirc_nonneg x (by linarith [hx.1])) hb_sq

lemma aDelta_one (s d : ℝ) : aDelta 1 s d = aDeltaPlus s d := by
  rw [aDeltaPlus_def, aDelta_def]; ring

lemma aDelta_neg_one (s d : ℝ) : aDelta (-1) s d = aDeltaMinus s d := by
  rw [aDeltaMinus_def, aDelta_def]; ring

/-- Strict monotonicity (decreasing) of `aDeltaPlus · d` on `[0, 1/2]` for `d \ge 0`. -/
theorem aDeltaPlus_strictAntiOn {d : ℝ} (hd : 0 ≤ d) :
    StrictAntiOn (fun s ↦ aDeltaPlus s d) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h1 : 0 < (aCirc x - aCirc y) * (1 + (U2_00 / 2) * d) :=
    mul_pos (sub_pos.mpr (aCirc_strictAntiOn hx.1 hy.1 hxy)) (by positivity [U2_00_pos])
  have h2 : 0 ≤ (5 * U2_10 / 3) * d * (bCirc x - bCirc y) :=
    mul_nonneg (by positivity [U2_10_pos]) (sub_pos.mpr (bCirc_strictAntiOn hx hy hxy)).le
  dsimp only; rw [aDeltaPlus_def, aDeltaPlus_def]; linarith

/-- Strict monotonicity (decreasing) of `calXPlus · L` on `[0, 1/2]`. -/
theorem calXPlus_strictAntiOn (L : ℝ) :
    StrictAntiOn (fun s ↦ calXPlus s L) (Set.Icc 0 (1 / 2)) := fun x hx y hy hxy ↦ by
  dsimp only; rw [calXPlus_eq_aDeltaPlus, calXPlus_eq_aDeltaPlus]
  exact aDeltaPlus_strictAntiOn (delta_nonneg L) hx hy hxy

lemma bCirc_sub_le_on_quarter {x y : ℝ} (hx : x ∈ Set.Icc 0 (1 / 4))
    (hy : y ∈ Set.Icc 0 (1 / 4)) (hxy : x < y) : bCirc x - bCirc y ≤ 10 * (y - x) := by
  have hq : 7 / 2 < bCirc (1 / 4) := by
    rw [bCirc_def]
    have : (1 : ℝ) < Real.sqrt (3 - 4 * (1 / 4) - 4 * (1 / 4) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hbx : 7 / 2 < bCirc x := lt_of_lt_of_le hq
    (bCirc_strictAntiOn.antitoneOn ⟨hx.1, by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2)
  have hby : 7 / 2 < bCirc y := lt_of_lt_of_le hq
    (bCirc_strictAntiOn.antitoneOn ⟨hy.1, by linarith [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2)
  have hsq : bCirc x ^ 2 - bCirc y ^ 2 = (y - x) *
      (72 * (x + y) + 64 * (x ^ 2 + x * y + y ^ 2) + 16 * (x + y) * (x ^ 2 + y ^ 2)) := by
    rw [bCirc_sq_eq x (by linarith [hx.1]) (by linarith [hx.2]),
      bCirc_sq_eq y (by linarith [hy.1]) (by linarith [hy.2])]; ring
  have hpoly : 72 * (x + y) + 64 * (x ^ 2 + x * y + y ^ 2) +
      16 * (x + y) * (x ^ 2 + y ^ 2) ≤ 70 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hdiff : bCirc x ^ 2 - bCirc y ^ 2 ≤ 70 * (y - x) :=
    hsq ▸ (mul_le_mul_of_nonneg_left hpoly (sub_nonneg.mpr hxy.le)).trans_eq (by ring)
  nlinarith [show (bCirc x - bCirc y) * (bCirc x + bCirc y) = bCirc x ^ 2 - bCirc y ^ 2 by ring]

/-- Strict monotonicity (decreasing) of `aDeltaMinus · d` on `[0, m / 2]` for
`d \in [0, \delta_{\max}]`. -/
theorem aDeltaMinus_strictAntiOn {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ deltaMax) :
    StrictAntiOn (fun s ↦ aDeltaMinus s d) (Set.Icc 0 (mResonance / 2)) := by
  intro x hx y hy hxy
  have hm2 : mResonance / 2 ≤ 1 / 4 := by linarith [mResonance_bounds.2]
  have hbx := bCirc_sub_le_on_quarter ⟨hx.1, hx.2.trans hm2⟩ ⟨hy.1, hy.2.trans hm2⟩ hxy
  have ha : 16 * (y - x) ≤ aCirc x - aCirc y := by
    rw [aCirc_def, aCirc_def]; nlinarith [hx.1, hy.1, hxy]
  have hd_le : d < 0.12 := by linarith [hd1, deltaMax_bounds.2]
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hU1_le : U2_10 < 0.55 := by rw [U2_10_def]; norm_num
  have h1a : 0 ≤ (aCirc x - aCirc y) * ((U2_00 / 2) * d) := mul_nonneg (by linarith) (by positivity)
  have hb0 : 0 ≤ bCirc x - bCirc y := by
    linarith [bCirc_strictAntiOn ⟨hx.1, hx.2.trans (by linarith)⟩
      ⟨hy.1, hy.2.trans (by linarith)⟩ hxy]
  have hcoeff : (5 * U2_10 / 3) * d < 0.2 := by nlinarith
  have h2 : (5 * U2_10 / 3) * d * (bCirc x - bCirc y) ≤ 0.2 * (10 * (y - x)) := by nlinarith
  dsimp only; rw [aDeltaMinus_def, aDeltaMinus_def]; linarith

/-- Strict monotonicity (decreasing) of `calXMinus · L` on `[0, m / 2]` for
`L \in [0, L_{\max}]`. -/
theorem calXMinus_strictAntiOn {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ LMax) :
    StrictAntiOn (fun s ↦ calXMinus s L) (Set.Icc 0 (mResonance / 2)) := fun x hx y hy hxy ↦ by
  dsimp only; rw [calXMinus_eq_aDeltaMinus, calXMinus_eq_aDeltaMinus]
  exact aDeltaMinus_strictAntiOn (delta_nonneg L) (delta_le_deltaMax hL0 hL) hx hy hxy

/-- Strict negativity of `aDeltaMinus · d` on `(m / 2, 1 / 2]` for `d \ge 0`. -/
theorem aDeltaMinus_neg_of_Ioc {s d : ℝ} (hd0 : 0 ≤ d)
    (hs : s ∈ Set.Ioc (mResonance / 2) (1 / 2)) : aDeltaMinus s d < 0 := by
  have hm0 : (0 : ℝ) ≤ mResonance / 2 := by linarith [mResonance_pos]
  have ha_neg : aCirc s < 0 :=
    aCirc_mResonance_half ▸ aCirc_strictAntiOn hm0 (hm0.trans hs.1.le) hs.1
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hb := bCirc_nonneg s (by linarith [hm0, hs.1])
  have h1 : aCirc s * (1 + (U2_00 / 2) * d) < 0 := mul_neg_of_neg_of_pos ha_neg (by positivity)
  have h2 : 0 ≤ (5 * U2_10 / 3) * d * bCirc s := by positivity
  rw [aDeltaMinus_def]; linarith

/-- Strict negativity of `calXMinus · L` on `(m / 2, 1 / 2]`. -/
theorem calXMinus_neg_of_Ioc {s L : ℝ} (hs : s ∈ Set.Ioc (mResonance / 2) (1 / 2)) :
    calXMinus s L < 0 := by
  rw [calXMinus_eq_aDeltaMinus]; exact aDeltaMinus_neg_of_Ioc (delta_nonneg L) hs

private lemma aDeltaPlus_mResonance_half_nonneg {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ aDeltaPlus (mResonance / 2) d ∧ (0 < d → 0 < aDeltaPlus (mResonance / 2) d) := by
  have hb_pos := bCirc_pos (mResonance / 2) (by linarith [mResonance_pos])
    (by linarith [mResonance_bounds.2])
  have hU1 := U2_10_pos; rw [aDeltaPlus_def, aCirc_mResonance_half, zero_mul, zero_add]
  exact ⟨by positivity, fun hd0 ↦ by positivity⟩

private lemma aDeltaPlus_quarter_neg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ deltaMax) :
    aDeltaPlus (1 / 4) d < 0 := by
  have hsq7 : Real.sqrt (3 - 4 * (1 / 4) - 4 * (1 / 4) ^ 2) < 2 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb_lt : bCirc (1 / 4) < 7 := by rw [bCirc_def]; linarith
  have ha : aCirc (1 / 4) = -17 / 4 := by rw [aCirc_def]; norm_num
  have hd_lt : d < 0.12 := by linarith [hd1, deltaMax_bounds.2]
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hU1_le : U2_10 < 0.55 := by rw [U2_10_def]; norm_num
  have hcoeff : (5 * U2_10 / 3) * d < 0.12 := by nlinarith
  have h2 : (5 * U2_10 / 3) * d * bCirc (1 / 4) < 1 := by
    have := bCirc_nonneg (1 / 4) (by norm_num); nlinarith
  rw [aDeltaPlus_def, ha]; nlinarith

private lemma aDeltaMinus_zero_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ deltaMax) :
    0 < aDeltaMinus 0 d := by
  have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb0 : bCirc 0 = 3 * Real.sqrt 3 := by rw [bCirc_def]; norm_num
  have ha0 : aCirc 0 = 1 := by rw [aCirc_def]; norm_num
  have hd_lt : d < 0.12 := by linarith [hd1, deltaMax_bounds.2]
  have hU0 := U2_00_pos; have hU1 := U2_10_pos
  have hU1_le : U2_10 < 0.55 := by rw [U2_10_def]; norm_num
  have hcoeff : (5 * U2_10 / 3) * d < 0.115 := by nlinarith
  have h2 : (5 * U2_10 / 3) * d * (3 * Real.sqrt 3) < 0.7 := by
    have : 0 ≤ (5 * U2_10 / 3) * d := by positivity
    nlinarith
  rw [aDeltaMinus_def, ha0, hb0]; nlinarith

private lemma aDeltaMinus_mResonance_half_nonpos {d : ℝ} (hd : 0 ≤ d) :
    aDeltaMinus (mResonance / 2) d ≤ 0 ∧ (0 < d → aDeltaMinus (mResonance / 2) d < 0) := by
  have hb_pos := bCirc_pos (mResonance / 2) (by linarith [mResonance_pos])
    (by linarith [mResonance_bounds.2])
  have hU1 := U2_10_pos; rw [aDeltaMinus_def, aCirc_mResonance_half, zero_mul, zero_sub]
  exact ⟨neg_nonpos.mpr (by positivity), fun hd0 ↦ neg_neg_of_pos (by positivity)⟩

private lemma continuous_aDelta (sgn d : ℝ) : Continuous (fun s ↦ aDelta sgn s d) := by
  simp_rw [aDelta_def, aCirc_def, bCirc_def]; fun_prop

/-- Existence and uniqueness of the zero of `aDeltaPlus · d` on `[0, 1/2]`. -/
lemma exists_unique_aDeltaPlus {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    ∃! s, s ∈ Set.Icc 0 (1 / 2) ∧ aDeltaPlus s d = 0 := by
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (by linarith [mResonance_bounds.2])
    (by simpa only [aDelta_one] using (continuous_aDelta 1 d).continuousOn :
      ContinuousOn (fun s ↦ aDeltaPlus s d) (Set.Icc (mResonance / 2) (1 / 4)))
    ⟨(aDeltaPlus_quarter_neg hd.1 hd.2).le, (aDeltaPlus_mResonance_half_nonneg hd.1).1⟩
  have hs_half : s ∈ Set.Icc 0 (1 / 2) := ⟨by linarith [hs.1, mResonance_pos], by linarith [hs.2]⟩
  exact ⟨s, ⟨hs_half, hfs⟩, fun t ⟨ht, hft⟩ ↦
    (aDeltaPlus_strictAntiOn hd.1).injOn ht hs_half (hft.trans hfs.symm)⟩

/-- Existence and uniqueness of the zero of `aDeltaMinus · d` on `[0, 1/2]`. -/
lemma exists_unique_aDeltaMinus {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    ∃! s, s ∈ Set.Icc 0 (1 / 2) ∧ aDeltaMinus s d = 0 := by
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (by linarith [mResonance_pos])
    (by simpa only [aDelta_neg_one] using (continuous_aDelta (-1) d).continuousOn :
      ContinuousOn (fun s ↦ aDeltaMinus s d) (Set.Icc 0 (mResonance / 2)))
    ⟨(aDeltaMinus_mResonance_half_nonpos hd.1).1, (aDeltaMinus_zero_pos hd.1 hd.2).le⟩
  refine ⟨s, ⟨⟨hs.1, by linarith [hs.2, mResonance_bounds.2]⟩, hfs⟩, fun t ⟨ht, hft⟩ ↦ ?_⟩
  have htm : t ≤ mResonance / 2 := by
    by_contra hgt; push Not at hgt; exact (aDeltaMinus_neg_of_Ioc hd.1 ⟨hgt, ht.2⟩).ne hft
  exact (aDeltaMinus_strictAntiOn hd.1 hd.2).injOn ⟨ht.1, htm⟩ hs (hft.trans hfs.symm)

/-- Scaled upper bifurcation curve `\tilde{\sigma}_+(\delta)` for
`\delta \in [0, \delta_{\max}]`. -/
noncomputable def tildeSigmaPlus (d : ℝ) : ℝ :=
  @dite ℝ (d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
    (fun hd ↦ Classical.choose (exists_unique_aDeltaPlus hd).exists) (fun _ ↦ mResonance / 2)

/-- Scaled lower bifurcation curve `\tilde{\sigma}_-(\delta)` for
`\delta \in [0, \delta_{\max}]`. -/
noncomputable def tildeSigmaMinus (d : ℝ) : ℝ :=
  @dite ℝ (d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
    (fun hd ↦ Classical.choose (exists_unique_aDeltaMinus hd).exists) (fun _ ↦ mResonance / 2)

/-- Upper bifurcation ratio `\sigma_+(L) = \tilde{\sigma}_+(\delta(L))`. -/
noncomputable def sigmaPlus (L : ℝ) : ℝ := tildeSigmaPlus (delta L)
/-- Lower bifurcation ratio `\sigma_-(L) = \tilde{\sigma}_-(\delta(L))`. -/
noncomputable def sigmaMinus (L : ℝ) : ℝ := tildeSigmaMinus (delta L)

lemma tildeSigmaPlus_def (d : ℝ) :
    tildeSigmaPlus d = @dite ℝ (d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
      (fun hd ↦ Classical.choose (exists_unique_aDeltaPlus hd).exists)
      (fun _ ↦ mResonance / 2) := rfl
lemma tildeSigmaMinus_def (d : ℝ) :
    tildeSigmaMinus d = @dite ℝ (d ∈ Set.Icc 0 deltaMax) (Classical.propDecidable _)
      (fun hd ↦ Classical.choose (exists_unique_aDeltaMinus hd).exists)
      (fun _ ↦ mResonance / 2) := rfl
lemma sigmaPlus_def (L : ℝ) : sigmaPlus L = tildeSigmaPlus (delta L) := rfl
lemma sigmaMinus_def (L : ℝ) : sigmaMinus L = tildeSigmaMinus (delta L) := rfl

lemma tildeSigmaPlus_spec {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    tildeSigmaPlus d ∈ Set.Icc 0 (1 / 2) ∧ aDeltaPlus (tildeSigmaPlus d) d = 0 := by
  rw [tildeSigmaPlus_def]; split_ifs
  exact Classical.choose_spec (exists_unique_aDeltaPlus hd).exists

lemma tildeSigmaMinus_spec {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    tildeSigmaMinus d ∈ Set.Icc 0 (1 / 2) ∧ aDeltaMinus (tildeSigmaMinus d) d = 0 := by
  rw [tildeSigmaMinus_def]; split_ifs
  exact Classical.choose_spec (exists_unique_aDeltaMinus hd).exists

/-- Uniqueness equivalence `aDeltaPlus s d = 0 \iff s = tildeSigmaPlus d`. -/
theorem aDeltaPlus_eq_zero_iff {s d : ℝ} (hs : s ∈ Set.Icc 0 (1 / 2))
    (hd : d ∈ Set.Icc 0 deltaMax) : aDeltaPlus s d = 0 ↔ s = tildeSigmaPlus d :=
  let hsp := tildeSigmaPlus_spec hd
  ⟨fun h ↦ (exists_unique_aDeltaPlus hd).unique ⟨hs, h⟩ hsp, fun h ↦ h ▸ hsp.2⟩

/-- Uniqueness equivalence `aDeltaMinus s d = 0 \iff s = tildeSigmaMinus d`. -/
theorem aDeltaMinus_eq_zero_iff {s d : ℝ} (hs : s ∈ Set.Icc 0 (1 / 2))
    (hd : d ∈ Set.Icc 0 deltaMax) : aDeltaMinus s d = 0 ↔ s = tildeSigmaMinus d :=
  let hsp := tildeSigmaMinus_spec hd
  ⟨fun h ↦ (exists_unique_aDeltaMinus hd).unique ⟨hs, h⟩ hsp, fun h ↦ h ▸ hsp.2⟩

/-- Uniqueness equivalence `calXPlus s L = 0 \iff s = sigmaPlus L`. -/
theorem calXPlus_eq_zero_iff {s L : ℝ} (hs : s ∈ Set.Icc 0 (1 / 2))
    (hL : L ∈ Set.Icc 0 LMax) : calXPlus s L = 0 ↔ s = sigmaPlus L := by
  rw [calXPlus_eq_aDeltaPlus, sigmaPlus_def]
  exact aDeltaPlus_eq_zero_iff hs ⟨delta_nonneg L, delta_le_deltaMax hL.1 hL.2⟩

/-- Uniqueness equivalence `calXMinus s L = 0 \iff s = sigmaMinus L`. -/
theorem calXMinus_eq_zero_iff {s L : ℝ} (hs : s ∈ Set.Icc 0 (1 / 2))
    (hL : L ∈ Set.Icc 0 LMax) : calXMinus s L = 0 ↔ s = sigmaMinus L := by
  rw [calXMinus_eq_aDeltaMinus, sigmaMinus_def]
  exact aDeltaMinus_eq_zero_iff hs ⟨delta_nonneg L, delta_le_deltaMax hL.1 hL.2⟩

/-- Value `\tilde{\sigma}_+(0) = m / 2`. -/
theorem tildeSigmaPlus_zero : tildeSigmaPlus 0 = mResonance / 2 :=
  ((aDeltaPlus_eq_zero_iff ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨le_rfl, deltaMax_pos.le⟩).mp (by rw [aDeltaPlus_def, aCirc_mResonance_half]; ring)).symm

/-- Value `\tilde{\sigma}_-(0) = m / 2`. -/
theorem tildeSigmaMinus_zero : tildeSigmaMinus 0 = mResonance / 2 :=
  ((aDeltaMinus_eq_zero_iff ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
    ⟨le_rfl, deltaMax_pos.le⟩).mp (by rw [aDeltaMinus_def, aCirc_mResonance_half]; ring)).symm

/-- Value `\sigma_+(0) = m / 2`. -/
theorem sigmaPlus_zero : sigmaPlus 0 = mResonance / 2 := by
  rw [sigmaPlus_def, show delta 0 = 0 by rw [delta_def]; ring, tildeSigmaPlus_zero]

/-- Value `\sigma_-(0) = m / 2`. -/
theorem sigmaMinus_zero : sigmaMinus 0 = mResonance / 2 := by
  rw [sigmaMinus_def, show delta 0 = 0 by rw [delta_def]; ring, tildeSigmaMinus_zero]

lemma tildeSigmaPlus_mem_Icc {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    tildeSigmaPlus d ∈ Set.Icc (mResonance / 2) (1 / 4) := by
  have ⟨hs, hzero⟩ := tildeSigmaPlus_spec hd
  have hm : mResonance / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    linarith [hzero, aDeltaPlus_strictAntiOn hd.1 hs hm hlt,
      (aDeltaPlus_mResonance_half_nonneg hd.1).1]
  · by_contra hgt; push Not at hgt
    linarith [hzero, aDeltaPlus_strictAntiOn hd.1 ⟨by norm_num, by norm_num⟩ hs hgt,
      aDeltaPlus_quarter_neg hd.1 hd.2]

lemma tildeSigmaMinus_mem_Icc {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    tildeSigmaMinus d ∈ Set.Icc 0 (mResonance / 2) := by
  have ⟨hs, hzero⟩ := tildeSigmaMinus_spec hd
  refine ⟨hs.1, ?_⟩; by_contra hgt; push Not at hgt
  linarith [hzero, aDeltaMinus_neg_of_Ioc hd.1 ⟨hgt, hs.2⟩]

/-- Strict enclosure `\tilde{\sigma}_+(\delta) \in (m/2, 1/4)` for
`\delta \in (0, \delta_{\max}]`. -/
theorem tildeSigmaPlus_mem_Ioo {d : ℝ} (hd : d ∈ Set.Ioc 0 deltaMax) :
    tildeSigmaPlus d ∈ Set.Ioo (mResonance / 2) (1 / 4) := by
  have hcc := tildeSigmaPlus_mem_Icc ⟨hd.1.le, hd.2⟩
  have hs := (tildeSigmaPlus_spec ⟨hd.1.le, hd.2⟩).2
  refine ⟨lt_of_le_of_ne hcc.1 ?_, lt_of_le_of_ne hcc.2 ?_⟩
  · intro heq; linarith [(aDeltaPlus_mResonance_half_nonneg hd.1.le).2 hd.1, heq.symm ▸ hs]
  · intro heq; linarith [aDeltaPlus_quarter_neg hd.1.le hd.2, heq.symm ▸ hs]

/-- Strict enclosure `\tilde{\sigma}_-(\delta) \in (0, m/2)` for
`\delta \in (0, \delta_{\max}]`. -/
theorem tildeSigmaMinus_mem_Ioo {d : ℝ} (hd : d ∈ Set.Ioc 0 deltaMax) :
    tildeSigmaMinus d ∈ Set.Ioo 0 (mResonance / 2) := by
  have hcc := tildeSigmaMinus_mem_Icc ⟨hd.1.le, hd.2⟩
  have hs := (tildeSigmaMinus_spec ⟨hd.1.le, hd.2⟩).2
  refine ⟨lt_of_le_of_ne hcc.1 ?_, lt_of_le_of_ne hcc.2 ?_⟩
  · intro heq; linarith [aDeltaMinus_zero_pos hd.1.le hd.2, heq.symm ▸ hs]
  · intro heq; linarith [(aDeltaMinus_mResonance_half_nonpos hd.1.le).2 hd.1, heq.symm ▸ hs]

lemma sigmaPlus_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    sigmaPlus L ∈ Set.Ioo (mResonance / 2) (1 / 4) := by
  rw [sigmaPlus_def]; exact tildeSigmaPlus_mem_Ioo (delta_pos_and_le_deltaMax hL)

lemma sigmaMinus_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    sigmaMinus L ∈ Set.Ioo 0 (mResonance / 2) := by
  rw [sigmaMinus_def]; exact tildeSigmaMinus_mem_Ioo (delta_pos_and_le_deltaMax hL)

/-- Strict separation `\tilde{\sigma}_-(\delta) < \tilde{\sigma}_+(\delta)` for
`\delta \in (0, \delta_{\max}]`. -/
theorem tildeSigmaMinus_lt_tildeSigmaPlus {d : ℝ} (hd : d ∈ Set.Ioc 0 deltaMax) :
    tildeSigmaMinus d < tildeSigmaPlus d :=
  (tildeSigmaMinus_mem_Ioo hd).2.trans (tildeSigmaPlus_mem_Ioo hd).1

/-- Strict separation `\sigma_-(L) < \sigma_+(L)` for `L \in (0, L_{\max}]`. -/
theorem sigmaMinus_lt_sigmaPlus {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    sigmaMinus L < sigmaPlus L := by
  rw [sigmaMinus_def, sigmaPlus_def]
  exact tildeSigmaMinus_lt_tildeSigmaPlus (delta_pos_and_le_deltaMax hL)

/-- Bundled statement of Lemma `\ref{lem:previsigmapm}` on `[0, L_{\max}]`: strict monotonicity of
`\mathcal{X}_\pm(\cdot; L)`, unique zeros `\sigma_\pm(L) \in (0, 1/2)`, values at `L = 0`, and
sharp bounds for `L \in (0, L_{\max}]`. -/
theorem lem_previsigmapm :
    (∀ L ∈ Set.Icc 0 LMax,
      StrictAntiOn (fun s ↦ calXPlus s L) (Set.Icc 0 (1 / 2)) ∧
      StrictAntiOn (fun s ↦ calXMinus s L) (Set.Icc 0 (mResonance / 2)) ∧
      sigmaPlus L ∈ Set.Ioo 0 (1 / 2) ∧
      sigmaMinus L ∈ Set.Ioo 0 (1 / 2) ∧
      (∀ s ∈ Set.Icc 0 (1 / 2), calXPlus s L = 0 ↔ s = sigmaPlus L) ∧
      (∀ s ∈ Set.Icc 0 (1 / 2), calXMinus s L = 0 ↔ s = sigmaMinus L)) ∧
    (sigmaPlus 0 = mResonance / 2 ∧ sigmaMinus 0 = mResonance / 2) ∧
    (∀ L ∈ Set.Ioc 0 LMax,
      sigmaMinus L ∈ Set.Ioo 0 (mResonance / 2) ∧
      sigmaPlus L ∈ Set.Ioo (mResonance / 2) (1 / 4)) := by
  refine ⟨fun L hL ↦ ?_, ⟨sigmaPlus_zero, sigmaMinus_zero⟩,
    fun L hL ↦ ⟨sigmaMinus_mem_Ioo hL, sigmaPlus_mem_Ioo hL⟩⟩
  have hm_mem : mResonance / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
  have hsp : sigmaPlus L ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rcases eq_or_lt_of_le hL.1 with rfl | hL0
    · rwa [sigmaPlus_zero]
    · have h := sigmaPlus_mem_Ioo ⟨hL0, hL.2⟩
      exact ⟨by linarith [h.1, mResonance_pos], by linarith [h.2]⟩
  have hsm : sigmaMinus L ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    rcases eq_or_lt_of_le hL.1 with rfl | hL0
    · rwa [sigmaMinus_zero]
    · have h := sigmaMinus_mem_Ioo ⟨hL0, hL.2⟩
      exact ⟨h.1, by linarith [h.2, mResonance_bounds.2]⟩
  exact ⟨calXPlus_strictAntiOn L, calXMinus_strictAntiOn hL.1 hL.2, hsp, hsm,
    fun s hs ↦ calXPlus_eq_zero_iff hs hL, fun s hs ↦ calXMinus_eq_zero_iff hs hL⟩

end Papers.arxiv_2405_14593

end
