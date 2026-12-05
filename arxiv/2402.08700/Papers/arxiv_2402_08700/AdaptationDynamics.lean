module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon F. Martina-Perez, Isaac B. Breinyn,
   Daniel J. Cohen, Ruth E. Baker, "Optimal control of collective electrotaxis in epithelial
   monolayers", arXiv:2402.08700 (v1), https://arxiv.org/abs/2402.08700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2402_08700.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step Response, Peak Timescale, and Linear Stability Analysis

Analytical properties of the Erban-Othmer adaptation-excitation electrotaxis ODE system:
exact closed-form response to a unit Heaviside step stimulus, non-negativity and asymptotic
decay of the effective signal, unique global peak timescale $\tau_{\max}$, characteristic
polynomial and invertibility of the $3 \times 3$ state matrix, unique steady state, and
post-stimulation exponential velocity decay.

## Main declarations

* `Papers.arxiv_2402_08700.step_solves_adaptation_excitation`: Exact step response
  `(stepEffectiveSignal p, stepInhibitor p)` solves the adaptation-excitation ODEs for $s \equiv 1$.
* `Papers.arxiv_2402_08700.stepEffectiveSignal_nonneg`: Non-negativity of $s_{\mathrm{eff}}(t)$
  for all $t \ge 0$ when $\tau_e < \tau_a$.
* `Papers.arxiv_2402_08700.tendsto_stepEffectiveSignal_zero`: Complete adaptation
  $s_{\mathrm{eff}}(t) \to 0$ as $t \to \infty$.
* `Papers.arxiv_2402_08700.tendsto_stepInhibitor_one`: Inhibitor saturation
  $I(t) \to 1$ as $t \to \infty$.
* `Papers.arxiv_2402_08700.hasDerivAt_stepEffectiveSignal_peakTime`: Stationarity
  $\dot{s}_{\mathrm{eff}}(\tau_{\max}) = 0$ at $\tau_{\max}$.
* `Papers.arxiv_2402_08700.stepEffectiveSignal_le_peakTime`: Global maximality of
  $s_{\mathrm{eff}}(\tau_{\max})$ for all $t \ge 0$ when $\tau_e < \tau_a$.
* `Papers.arxiv_2402_08700.systemMatrix_charpoly`: Characteristic polynomial
  $(X + \gamma)(X + \tau_e^{-1})(X + \tau_a^{-1})$ of `systemMatrix p`.
* `Papers.arxiv_2402_08700.systemMatrixInv`: Exact inverse matrix $A^{-1}$ of `systemMatrix p`.
* `Papers.arxiv_2402_08700.steadyState_iff`: Uniqueness of the steady state $(0, 0, s)^T$.
* `Papers.arxiv_2402_08700.isVelocitySol_of_linear_system_sol`,
  `Papers.arxiv_2402_08700.isVelocitySol_exp_decay`: Producer witnesses for `IsVelocitySol`.
* `Papers.arxiv_2402_08700.velocity_decay_of_nonpos_signal`: Exponential decay
  $v(t) = v(t_{\mathrm{end}}) e^{-\gamma (t - t_{\mathrm{end}})}$ when $s_{\mathrm{eff}} \le 0$.

## Source correspondence

* `main.tex` (`arXiv:2402.08700v1`), Section 3.1
  (`chapter3_eq:asymptoticSeff`), Section 3.2 (`chapter3_eq:linearSystem`), Section 3.3
  (post-stimulation velocity decay), and Section 3.7 (peak time $\tau_{\max}$).
  Entry $(1,3)$ of $A^{-1}$ in `main.tex` has a sign error (`-\alpha \tau_a / \gamma` instead of
  `+\alpha \tau_a / \gamma`); `systemMatrixInv` implements the true inverse, and a counterexample
  to the published matrix is proved in `Papers/arxiv_2402_08700/ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08700

open Filter Matrix Polynomial Topology

private lemma hasDerivAt_exp_neg_div (c : ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-u / c)) (-c⁻¹ * Real.exp (-t / c)) t := by
  have h1 : HasDerivAt (fun u ↦ -u / c) (-c⁻¹) t := by
    simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_id t).neg.mul_const c⁻¹)
  simpa [mul_comm] using h1.exp

/-- Under unit Heaviside stimulation $s(t) \equiv 1$ and $\tau_e \ne \tau_a$, the closed-form pair
`(stepEffectiveSignal p, stepInhibitor p)` satisfies `IsAdaptationExcitationSol` everywhere on
$\mathbb{R}$. -/
theorem step_solves_adaptation_excitation (p : ModelParams) (hne : p.tauE ≠ p.tauA) :
    IsAdaptationExcitationSol p (fun _ ↦ 1) (stepEffectiveSignal p) (stepInhibitor p) := by
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  have hdiff : p.tauA - p.tauE ≠ 0 := sub_ne_zero.mpr hne.symm
  intro t
  refine ⟨?_, ?_⟩
  · have hdA := hasDerivAt_exp_neg_div p.tauA t
    have hdE := hasDerivAt_exp_neg_div p.tauE t
    have hsub : HasDerivAt (fun u ↦ Real.exp (-u / p.tauA) - Real.exp (-u / p.tauE))
        (-p.tauA⁻¹ * Real.exp (-t / p.tauA) - -p.tauE⁻¹ * Real.exp (-t / p.tauE)) t :=
      hdA.sub hdE
    have hcomb := hsub.const_mul (p.tauA / (p.tauA - p.tauE))
    refine hcomb.congr_deriv ?_
    simp only [stepEffectiveSignal_def, stepInhibitor_def]
    field_simp
    ring
  · have hdA := hasDerivAt_exp_neg_div p.tauA t
    have hsub : HasDerivAt (fun u ↦ 1 - Real.exp (-u / p.tauA))
        (0 - -p.tauA⁻¹ * Real.exp (-t / p.tauA)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hdA
    refine hsub.congr_deriv ?_
    simp only [stepInhibitor_def]
    field_simp
    ring

/-- When $\tau_e < \tau_a$, the unit-step effective signal $s_{\mathrm{eff}}(t)$ is non-negative
for all $t \ge 0$, confirming that positive stimulation never yields a negative response. -/
theorem stepEffectiveSignal_nonneg (p : ModelParams) (hlt : p.tauE < p.tauA) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ stepEffectiveSignal p t := by
  have hdiff : 0 < p.tauA - p.tauE := sub_pos.mpr hlt
  have hpref : 0 ≤ p.tauA / (p.tauA - p.tauE) := div_nonneg (le_of_lt p.htauA) (le_of_lt hdiff)
  have hexp : -t / p.tauE ≤ -t / p.tauA := by
    have hinv : p.tauA⁻¹ ≤ p.tauE⁻¹ := inv_anti₀ p.htauE (le_of_lt hlt)
    calc
      -t / p.tauE = -(t * p.tauE⁻¹) := by ring
      _ ≤ -(t * p.tauA⁻¹) := neg_le_neg (mul_le_mul_of_nonneg_left hinv ht)
      _ = -t / p.tauA := by ring
  have hsub : 0 ≤ Real.exp (-t / p.tauA) - Real.exp (-t / p.tauE) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr hexp)
  rw [stepEffectiveSignal_def]
  exact mul_nonneg hpref hsub

/-- Complete cellular adaptation: as $t \to \infty$, $s_{\mathrm{eff}}(t) \to 0$. -/
theorem tendsto_stepEffectiveSignal_zero (p : ModelParams) :
    Tendsto (stepEffectiveSignal p) atTop (𝓝 0) := by
  have hA : Tendsto (fun t ↦ Real.exp (-t / p.tauA)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ t / p.tauA) atTop atTop :=
      Tendsto.atTop_div_const p.htauA tendsto_id
    simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hE : Tendsto (fun t ↦ Real.exp (-t / p.tauE)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ t / p.tauE) atTop atTop :=
      Tendsto.atTop_div_const p.htauE tendsto_id
    simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hsub : Tendsto (fun t ↦ Real.exp (-t / p.tauA) - Real.exp (-t / p.tauE)) atTop (𝓝 0) := by
    simpa using hA.sub hE
  have hmul := hsub.const_mul (p.tauA / (p.tauA - p.tauE))
  rw [mul_zero] at hmul
  exact hmul

/-- Asymptotic inhibitor saturation: as $t \to \infty$, $I(t) = 1 - e^{-t/\tau_a} \to 1$. -/
theorem tendsto_stepInhibitor_one (p : ModelParams) :
    Tendsto (stepInhibitor p) atTop (𝓝 1) := by
  have hA : Tendsto (fun t ↦ Real.exp (-t / p.tauA)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ t / p.tauA) atTop atTop :=
      Tendsto.atTop_div_const p.htauA tendsto_id
    simpa [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hsub : Tendsto (fun t ↦ 1 - Real.exp (-t / p.tauA)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hA
  rw [sub_zero] at hsub
  exact hsub

/-- When $\tau_e < \tau_a$, the critical peak timescale $\tau_{\max}$ is strictly positive. -/
theorem peakTime_pos (p : ModelParams) (hlt : p.tauE < p.tauA) : 0 < peakTime p := by
  have hnum : 0 < Real.log p.tauA - Real.log p.tauE :=
    sub_pos.mpr (Real.log_lt_log p.htauE hlt)
  have hden : 0 < p.tauE⁻¹ - p.tauA⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ p.htauE hlt)
  rw [peakTime_def]
  exact div_pos hnum hden

private lemma exp_peakTime_ratio (p : ModelParams) (hlt : p.tauE < p.tauA) :
    Real.exp (-peakTime p / p.tauE) = (p.tauE / p.tauA) * Real.exp (-peakTime p / p.tauA) := by
  have hden : p.tauE⁻¹ - p.tauA⁻¹ ≠ 0 := ne_of_gt (sub_pos.mpr (inv_strictAnti₀ p.htauE hlt))
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  have hdiff : -peakTime p / p.tauE - (-peakTime p / p.tauA) =
      Real.log p.tauE - Real.log p.tauA := by
    rw [peakTime_def]
    calc
      -((Real.log p.tauA - Real.log p.tauE) / (p.tauE⁻¹ - p.tauA⁻¹)) / p.tauE -
          -((Real.log p.tauA - Real.log p.tauE) / (p.tauE⁻¹ - p.tauA⁻¹)) / p.tauA
        = -((Real.log p.tauA - Real.log p.tauE) *
            ((p.tauE⁻¹ - p.tauA⁻¹) / (p.tauE⁻¹ - p.tauA⁻¹))) := by ring
      _ = -(Real.log p.tauA - Real.log p.tauE) := by rw [div_self hden, mul_one]
      _ = Real.log p.tauE - Real.log p.tauA := by ring
  calc
    Real.exp (-peakTime p / p.tauE)
      = Real.exp ((-peakTime p / p.tauE - (-peakTime p / p.tauA)) + (-peakTime p / p.tauA)) := by
          ring_nf
    _ = Real.exp (Real.log p.tauE - Real.log p.tauA) * Real.exp (-peakTime p / p.tauA) := by
          rw [hdiff, Real.exp_add]
    _ = (p.tauE / p.tauA) * Real.exp (-peakTime p / p.tauA) := by
          rw [Real.exp_sub, Real.exp_log p.htauE, Real.exp_log p.htauA]

/-- First-order stationarity at $\tau_{\max}$: $\dot{s}_{\mathrm{eff}}(\tau_{\max}) = 0$. -/
theorem hasDerivAt_stepEffectiveSignal_peakTime (p : ModelParams) (hlt : p.tauE < p.tauA) :
    HasDerivAt (stepEffectiveSignal p) 0 (peakTime p) := by
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  have hdA := hasDerivAt_exp_neg_div p.tauA (peakTime p)
  have hdE := hasDerivAt_exp_neg_div p.tauE (peakTime p)
  have hsub : HasDerivAt (fun u ↦ Real.exp (-u / p.tauA) - Real.exp (-u / p.tauE))
      (-p.tauA⁻¹ * Real.exp (-peakTime p / p.tauA) -
        -p.tauE⁻¹ * Real.exp (-peakTime p / p.tauE)) (peakTime p) :=
    hdA.sub hdE
  have hcomb := hsub.const_mul (p.tauA / (p.tauA - p.tauE))
  refine hcomb.congr_deriv ?_
  rw [exp_peakTime_ratio p hlt]
  field_simp
  ring

/-- Global optimality of $\tau_{\max}$: for $\tau_e < \tau_a$, $s_{\mathrm{eff}}(t)$ attains its
unique global maximum on $[0, \infty)$ at $t = \tau_{\max}$. -/
theorem stepEffectiveSignal_le_peakTime (p : ModelParams) (hlt : p.tauE < p.tauA) (t : ℝ) :
    stepEffectiveSignal p t ≤ stepEffectiveSignal p (peakTime p) := by
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  have hdiff : 0 < p.tauA - p.tauE := sub_pos.mpr hlt
  have hpref : 0 < p.tauA / (p.tauA - p.tauE) := div_pos p.htauA hdiff
  set c := p.tauE / p.tauA
  have hc : 0 < c := div_pos p.htauE p.htauA
  have hc1 : 0 < 1 - c := by
    simp only [c]
    rw [sub_pos, div_lt_one p.htauA]
    exact hlt
  set u := (-t / p.tauA) - (-peakTime p / p.tauA)
  have hexpA : Real.exp (-t / p.tauA) = Real.exp u * Real.exp (-peakTime p / p.tauA) := by
    rw [← Real.exp_add]
    congr 1
    simp only [u]
    ring
  have hstepU : -t / p.tauE = (-peakTime p / p.tauE) + (p.tauA / p.tauE) * u := by
    simp only [u]
    field_simp
    ring
  have hexpE : Real.exp (-t / p.tauE) =
      c * Real.exp ((p.tauA / p.tauE) * u) * Real.exp (-peakTime p / p.tauA) := by
    rw [hstepU, Real.exp_add, exp_peakTime_ratio p hlt]
    ring
  have hyoung : Real.exp u - c * Real.exp ((p.tauA / p.tauE) * u) ≤ 1 - c := by
    have hsplit : (p.tauA / p.tauE) * u = u + (p.tauA / p.tauE - 1) * u := by ring
    have hexp_split :
        Real.exp ((p.tauA / p.tauE) * u) = Real.exp u * Real.exp ((p.tauA / p.tauE - 1) * u) := by
      rw [hsplit, Real.exp_add]
    have hlin1 : 1 + (p.tauA / p.tauE - 1) * u ≤ Real.exp ((p.tauA / p.tauE - 1) * u) := by
      linarith [Real.add_one_le_exp ((p.tauA / p.tauE - 1) * u)]
    have hlin2 : 1 - u ≤ Real.exp (-u) := by
      linarith [Real.add_one_le_exp (-u)]
    have hcancel : c * (p.tauA / p.tauE - 1) = 1 - c := by
      simp only [c]
      field_simp
    have hbound1 : 1 - c * Real.exp ((p.tauA / p.tauE - 1) * u) ≤ (1 - c) * (1 - u) := by
      have hmul := mul_le_mul_of_nonneg_left hlin1 (le_of_lt hc)
      linarith [show c * (1 + (p.tauA / p.tauE - 1) * u) = c + (1 - c) * u by
        linear_combination hcancel * u]
    have hbound2 : (1 - c) * (1 - u) ≤ (1 - c) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hlin2 (le_of_lt hc1)
    have hcomb : 1 - c * Real.exp ((p.tauA / p.tauE - 1) * u) ≤ (1 - c) * Real.exp (-u) :=
      le_trans hbound1 hbound2
    have hmul_exp := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos u))
    have hexp_cancel : Real.exp u * ((1 - c) * Real.exp (-u)) = 1 - c := by
      calc
        Real.exp u * ((1 - c) * Real.exp (-u)) = (1 - c) * (Real.exp u * Real.exp (-u)) := by ring
        _ = (1 - c) * Real.exp (u + -u) := by rw [← Real.exp_add]
        _ = 1 - c := by simp
    calc
      Real.exp u - c * Real.exp ((p.tauA / p.tauE) * u)
        = Real.exp u * (1 - c * Real.exp ((p.tauA / p.tauE - 1) * u)) := by
            rw [hexp_split]
            ring
      _ ≤ Real.exp u * ((1 - c) * Real.exp (-u)) := hmul_exp
      _ = 1 - c := hexp_cancel
  simp only [stepEffectiveSignal_def]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpref)
  rw [hexpA, hexpE, exp_peakTime_ratio p hlt]
  have hfactor :
      Real.exp u * Real.exp (-peakTime p / p.tauA) -
        c * Real.exp ((p.tauA / p.tauE) * u) * Real.exp (-peakTime p / p.tauA) =
      (Real.exp u - c * Real.exp ((p.tauA / p.tauE) * u)) * Real.exp (-peakTime p / p.tauA) := by
    ring
  have hfactorR :
      Real.exp (-peakTime p / p.tauA) - c * Real.exp (-peakTime p / p.tauA) =
      (1 - c) * Real.exp (-peakTime p / p.tauA) := by
    ring
  rw [hfactor, hfactorR]
  exact mul_le_mul_of_nonneg_right hyoung (le_of_lt (Real.exp_pos _))

/-- Equivalence between the 3-state vector ODE $\dot{x} = A x + b(s)$ and the coupled component
ODEs $\dot{v} = -\gamma v + \alpha s_{\mathrm{eff}}$,
$\dot{s}_{\mathrm{eff}} = (s - (s_{\mathrm{eff}} + I)) / \tau_e$, and
$\dot{I} = (s - I) / \tau_a$. -/
theorem linear_system_sol_iff (p : ModelParams) (s v sEff inh : ℝ → ℝ) :
    IsLinearSystemSol p s (fun t i ↦ match i with | 0 => v t | 1 => sEff t | 2 => inh t) ↔
      (∀ t : ℝ, HasDerivAt v (-p.gamma * v t + p.alpha * sEff t) t) ∧
        IsAdaptationExcitationSol p s sEff inh := by
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
    · have ht := hasDerivAt_pi.mp (h t) 0
      refine ht.congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have ht := hasDerivAt_pi.mp (h t) 1
      refine ht.congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, systemMatrix_apply,
        inputVec_apply, zero_mul, zero_add]
      ring
    · have ht := hasDerivAt_pi.mp (h t) 2
      refine ht.congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, systemMatrix_apply,
        inputVec_apply, zero_mul, zero_add]
      ring
  · rintro ⟨hv, hAE⟩ t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine (hv t).congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine (hAE t).1.congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, systemMatrix_apply,
        inputVec_apply, zero_mul, zero_add]
      ring
    · refine (hAE t).2.congr_deriv ?_
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, systemMatrix_apply,
        inputVec_apply, zero_mul, zero_add]
      ring

/-- The $3 \times 3$ state matrix `systemMatrix p` is upper triangular. -/
theorem systemMatrix_isUpperTriangular (p : ModelParams) :
    (systemMatrix p).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Characteristic polynomial of `systemMatrix p`:
$\det(X I - A) = (X + \gamma)(X + \tau_e^{-1})(X + \tau_a^{-1})$, showing its eigenvalues are
$-\gamma, -\tau_e^{-1}, -\tau_a^{-1}$. -/
theorem systemMatrix_charpoly (p : ModelParams) :
    (systemMatrix p).charpoly =
      (X - C (-p.gamma)) * (X - C (-p.tauE⁻¹)) * (X - C (-p.tauA⁻¹)) := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (systemMatrix_isUpperTriangular p)]
  simp [Fin.prod_univ_three, mul_assoc]

/-- Exact inverse matrix $A^{-1} \in \mathbb{R}^{3 \times 3}$ of `systemMatrix p`:
$$A^{-1} = \begin{pmatrix} -\gamma^{-1} & -\frac{\alpha \tau_e}{\gamma} &
\frac{\alpha \tau_a}{\gamma} \\ 0 & -\tau_e & \tau_a \\ 0 & 0 & -\tau_a \end{pmatrix}.$$ -/
def systemMatrixInv (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.gamma⁻¹
    | 0, 1 => -(p.alpha * p.tauE / p.gamma)
    | 0, 2 => p.alpha * p.tauA / p.gamma
    | 1, 0 => 0
    | 1, 1 => -p.tauE
    | 1, 2 => p.tauA
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => -p.tauA

@[simp]
lemma systemMatrixInv_apply (p : ModelParams) (i j : Fin 3) :
    systemMatrixInv p i j =
      match i, j with
      | 0, 0 => -p.gamma⁻¹
      | 0, 1 => -(p.alpha * p.tauE / p.gamma)
      | 0, 2 => p.alpha * p.tauA / p.gamma
      | 1, 0 => 0
      | 1, 1 => -p.tauE
      | 1, 2 => p.tauA
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => -p.tauA := rfl

/-- Right inverse identity $A A^{-1} = I_3$. -/
theorem systemMatrix_mul_inv (p : ModelParams) :
    systemMatrix p * systemMatrixInv p = 1 := by
  have hgamma : p.gamma ≠ 0 := ne_of_gt p.hgamma
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Left inverse identity $A^{-1} A = I_3$. -/
theorem systemMatrix_inv_mul (p : ModelParams) :
    systemMatrixInv p * systemMatrix p = 1 := by
  have hgamma : p.gamma ≠ 0 := ne_of_gt p.hgamma
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-- Uniqueness of the steady state: for any constant stimulus $s$,
$A x^\star + b(s) = 0$ holds if and only if $x^\star = (0, 0, s)^T$. -/
theorem steadyState_iff (p : ModelParams) (s : ℝ) (xStar : Fin 3 → ℝ) :
    systemMatrix p *ᵥ xStar + inputVec p s = 0 ↔ xStar = steadyState s := by
  have hgamma : p.gamma ≠ 0 := ne_of_gt p.hgamma
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      systemMatrix_apply, inputVec_apply] at h0 h1 h2
    have hx2 : xStar 2 = s := by
      have : p.tauA⁻¹ * (s - xStar 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with hinv | hsub
      · exact absurd hinv (inv_ne_zero htauA)
      · linarith
    have hx1 : xStar 1 = 0 := by
      rw [hx2] at h1
      have : p.tauE⁻¹ * xStar 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with hinv | hzero
      · exact absurd hinv (inv_ne_zero htauE)
      · exact hzero
    have hx0 : xStar 0 = 0 := by
      rw [hx1] at h0
      have : p.gamma * xStar 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with hg | hzero
      · exact absurd hg hgamma
      · exact hzero
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro rfl
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Any solution of the 3D linear state-space ODE with non-negative effective signal
$s_{\mathrm{eff}}(t) \ge 0$ satisfies the rectified velocity ODE `IsVelocitySol`. -/
theorem isVelocitySol_of_linear_system_sol (p : ModelParams) {s v sEff inh : ℝ → ℝ}
    (hlin : IsLinearSystemSol p s (fun t i ↦ match i with | 0 => v t | 1 => sEff t | 2 => inh t))
    (hnonneg : ∀ t : ℝ, 0 ≤ sEff t) :
    IsVelocitySol p sEff v := by
  have hv := ((linear_system_sol_iff p s v sEff inh).mp hlin).1
  intro t
  refine (hv t).congr_deriv ?_
  rw [activeForce_def, posEffectiveSignal_of_nonneg (hnonneg t)]

/-- Explicit post-stimulation exponential decay witness for `IsVelocitySol`: whenever
$s_{\mathrm{eff}}(t) \le 0$ for all $t \in \mathbb{R}$ (for example $s_{\mathrm{eff}} \equiv 0$),
$v(t) = v_0 e^{-\gamma t}$ satisfies `IsVelocitySol p sEff v`. -/
theorem isVelocitySol_exp_decay (p : ModelParams) (v0 : ℝ) {sEff : ℝ → ℝ}
    (hs : ∀ t : ℝ, sEff t ≤ 0) :
    IsVelocitySol p sEff (fun t ↦ v0 * Real.exp (-p.gamma * t)) := by
  intro t
  have hlin : HasDerivAt (fun u ↦ -p.gamma * u) (-p.gamma) t := by
    simpa using (hasDerivAt_id t).const_mul (-p.gamma)
  have hexp : HasDerivAt (fun u ↦ v0 * Real.exp (-p.gamma * u))
      (v0 * (Real.exp (-p.gamma * t) * -p.gamma)) t :=
    hlin.exp.const_mul v0
  refine hexp.congr_deriv ?_
  rw [activeForce_of_nonpos p (hs t)]
  ring

/-- Post-stimulation exponential decay: once $s_{\mathrm{eff}}(t) \le 0$ for all
$t \ge t_{\mathrm{end}}$, the bulk velocity decays exponentially as
$v(t) = v(t_{\mathrm{end}}) e^{-\gamma(t - t_{\mathrm{end}})}$. -/
theorem velocity_decay_of_nonpos_signal (p : ModelParams) {sEff v : ℝ → ℝ}
    (hv : IsVelocitySol p sEff v) {tEnd : ℝ} (hs : ∀ t ≥ tEnd, sEff t ≤ 0)
    {t : ℝ} (ht : tEnd ≤ t) :
    v t = v tEnd * Real.exp (-p.gamma * (t - tEnd)) := by
  let g : ℝ → ℝ := fun u ↦ v u * Real.exp (p.gamma * (u - tEnd))
  have hg : ∀ u ∈ Set.Icc tEnd t, HasDerivAt g 0 u := by
    intro u hu
    have hvu := hv u
    have hexp : HasDerivAt (fun x ↦ Real.exp (p.gamma * (x - tEnd)))
        (Real.exp (p.gamma * (u - tEnd)) * p.gamma) u := by
      have hlin : HasDerivAt (fun x ↦ p.gamma * (x - tEnd)) p.gamma u := by
        simpa using ((hasDerivAt_id u).sub_const tEnd).const_mul p.gamma
      exact hlin.exp
    have hprod := hvu.mul hexp
    convert hprod using 1
    rw [activeForce_of_nonpos p (hs u hu.1)]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hg u (Set.uIcc_of_le ht ▸ hu)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hconst : g t = g tEnd := sub_eq_zero.mp hftc.symm
  have hte : g tEnd = v tEnd := by simp [g]
  have hgt : g t = v t * Real.exp (p.gamma * (t - tEnd)) := rfl
  rw [hgt, hte] at hconst
  calc
    v t = (v t * Real.exp (p.gamma * (t - tEnd))) * Real.exp (-p.gamma * (t - tEnd)) := by
          rw [mul_assoc, ← Real.exp_add]
          have : p.gamma * (t - tEnd) + -p.gamma * (t - tEnd) = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
    _ = v tEnd * Real.exp (-p.gamma * (t - tEnd)) := by rw [hconst]

end Papers.arxiv_2402_08700
