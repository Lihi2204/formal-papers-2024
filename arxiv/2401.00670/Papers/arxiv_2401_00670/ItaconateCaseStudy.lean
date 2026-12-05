module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Espinel-Ríos, José L. Avalos,
   "Hybrid physics-informed metabolic cybergenetics: process rates augmented with
   machine-learning surrogates informed by flux balance analysis", arXiv:2401.00670 (v1),
   https://arxiv.org/abs/2401.00670v1, DOI: https://doi.org/10.1021/acs.iecr.4c00001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00670.ControlEstimation
public import Papers.arxiv_2401_00670.FBASurrogate
public import Papers.arxiv_2401_00670.HybridDynamics
public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.AtTopBot.Archimedean

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Optogenetic *Escherichia coli* vOpt Itaconate Biosynthesis Case Study

Formalization of the mathematical models and analytical theorems for the optogenetically
controlled *Escherichia coli* vOpt itaconate biosynthesis case study from Section 4.1–4.5 of
Espinel-Ríos and Avalos (`arXiv:2401.00670v1`; external Python COBRApy, PyTorch, and HILO-MPC
computations are represented via their mathematical specifications):

1. **Hill activation & first-order enzyme degradation kinetics** (Section 4.2, Eqs. (28)–(29)):
   `hillActivation_zero`, `hillActivation_nonneg`, `hillActivation_lt_add`,
   `hillActivation_halfMax`, `strictMonoOn_hillActivation`, `hillActivation_strictMono_theta2`,
   `ecoliVOptVariant_hillActivation_strictAnti`, and `tendsto_hillActivation_atTop`.
2. **Monod–acetate inhibition kinetics** (Section 4.2, Eq. (30)):
   `monodAcetateFactor_nonneg`, `monodAcetateFactor_lt_one`, `monodAcetateFactor_pos_iff`,
   `monodAcetateFactor_halfSaturation`, `monodAcetateFactor_strictMono_glc`,
   `strictMonoOn_monodAcetateFactor_glc`, `monodAcetateFactor_strictAnti_ace`, and
   `strictAntiOn_monodAcetateFactor_ace`.
3. **Pseudo-steady-state enzyme concentration & zero-growth relaxation** (Section 4.4, Eq. (31)):
   `pseudoSteadyStateEnzyme_is_equilibrium`, `zeroGrowth_enzyme_closed_form`,
   `tendsto_zeroGrowth_enzyme_atTop`, `strictMonoOn_zeroGrowth_enzyme`,
   `pseudoSteadyStateEnzyme_strictMono_theta2`, and
   `ecoliVOptNominal_fullInduction_exceeds_maxEnzyme`.
4. **ReLU surrogate exactness, zero MSE, Pareto yield trade-off & Table 1 FBA** (Section 4.3,
   Table 1, Figs. 5–6): `ecoliVOptFBABio_nonneg`, `ecoliVOptFBAAce_nonneg`,
   `ecoliVOptFBAIta_nonneg`, boundary values at `0`, `ecoliVOptKinkEnzyme`, and
   `ecoliVOptMaxEnzyme`, `ecoliVOptReLU_exact_on_nonneg`, `ecoliVOptSurrogate_zero_mse`,
   `ecoliVOpt_yield_tradeoff_regime1`, `ecoliVOpt_yield_tradeoff_regime2`, and
   `ecoliVOpt_table1_fba_feasible`.
5. **Global ODE well-posedness, positivity & two-stage fermentation** (Section 4.4–4.5):
   `ecoliVOptDynamics_isHybridExchangeRate`, `ecoliVOpt_existsUnique_clamped_sol_on_Icc`,
   `ecoliVOpt_stage1_uninduced_growth`, `ecoliVOpt_stage2_induced_production`,
   `ecoliVOpt_modifiedModel_mismatch`, `ecoliVOpt_fie_exact_reconstruction`, and
   `ecoliVOpt_joint_nonvacuity`.

## Main declarations

- `hillActivation_zero`, `hillActivation_nonneg`, `hillActivation_lt_add`,
  `hillActivation_halfMax`, `strictMonoOn_hillActivation`, `hillActivation_strictMono_theta2`,
  `tendsto_hillActivation_atTop`.
- `monodAcetateFactor_nonneg`, `monodAcetateFactor_lt_one`, `monodAcetateFactor_pos_iff`,
  `monodAcetateFactor_halfSaturation`, `monodAcetateFactor_strictMono_glc`,
  `monodAcetateFactor_strictAnti_ace`.
- `pseudoSteadyStateEnzyme_is_equilibrium`, `zeroGrowth_enzyme_closed_form`,
  `tendsto_zeroGrowth_enzyme_atTop`, `strictMonoOn_zeroGrowth_enzyme`,
  `pseudoSteadyStateEnzyme_strictMono_theta2`, `ecoliVOptNominal_fullInduction_exceeds_maxEnzyme`.
- `ecoliVOptFBABio_nonneg`, `ecoliVOptFBAAce_nonneg`, `ecoliVOptFBAIta_nonneg`,
  `ecoliVOptReLU_exact_on_nonneg`, `ecoliVOptSurrogate_zero_mse`,
  `ecoliVOpt_yield_tradeoff_regime1`, `ecoliVOpt_yield_tradeoff_regime2`,
  `ecoliVOpt_table1_fba_feasible`.
- `ecoliVOptVectorField`, `ecoliVOptDynamics_isHybridExchangeRate`,
  `ecoliVOpt_existsUnique_clamped_sol_on_Icc`, `ecoliVOpt_clamped_sol_isProkaryoticTrajectory`,
  `ecoliVOpt_stage1_uninduced_growth`, `ecoliVOpt_stage2_induced_production`,
  `ecoliVOpt_modifiedModel_mismatch`, `ecoliVOptEstimatorSpec`,
  `ecoliVOpt_fie_exact_reconstruction`, `ecoliVOpt_joint_nonvacuity`.

## Source correspondence

- Compiled source `ms.tex` (`arXiv:2401.00670v1`, up to
  `\end{document}`):
  - Section 4.1–4.2, Eqs. (`\ref{eq:hill_activation}`)–(`\ref{eq:h_cs}`): Hill light activation,
    first-order degradation, and glucose-Monod / acetate-inhibition kinetics.
  - Section 4.3, Table `\ref{tbl:FBA_validation}`,
    Figs. `\ref{fig:fluxes}`–`\ref{fig:parity_plots}`:
    FBA feasibility of Table 1 operating points, piecewise-linear exchange fluxes and Pareto
    yield trade-offs, exactness of the `1 → 3 → 3 → 3` ReLU surrogate, and zero training MSE.
  - Section 4.4, Eq. (`\ref{eq:e_ss}`), Figs. `\ref{fig:par_design}`–`\ref{fig:olo_dyn_scenarios}`:
    design parameter ordering (`OLO_1`–`OLO_6`), zero-growth enzyme pseudo-steady-state
    equilibrium and exponential convergence, full-induction exceedance of `e_{max}` for `OLO_1`,
    global ODE well-posedness and orthant invariance, and two-stage growth/production dynamics.
  - Section 4.5, Fig. `\ref{fig:mpc_dyn_scenarios}`: 4% parametric plant-model mismatch in
    `ecoliVOptModifiedH`, disturbance-free FIE state reconstruction, and joint non-vacuity.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2401_00670

/-! ### 1. Hill Activation and First-Order Degradation Kinetics -/

section HillActivationKinetics

/-- At zero light intensity `u = 0` (`θ_3 > 0`, `θ_4 > 0`), the Hill activation rate reduces to
the basal constitutive rate `θ_1`. -/
theorem hillActivation_zero (spec : OptogeneticStrainSpec)
    (hθ3 : 0 < spec.theta3) (hθ4 : 0 < spec.theta4) :
    hillActivation spec 0 = spec.theta1 := by
  rw [hillActivation_apply]
  have hθ4Pos : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  rw [Real.zero_rpow hθ3.ne', add_zero, zero_div, mul_zero, add_zero]

/-- For nonnegative parameters `0 ≤ θ_1`, `0 ≤ θ_2`, positive threshold `0 < θ_4`, and
nonnegative light intensity `0 ≤ u`, the Hill activation rate is nonnegative. -/
theorem hillActivation_nonneg (spec : OptogeneticStrainSpec)
    (hθ1 : 0 ≤ spec.theta1) (hθ2 : 0 ≤ spec.theta2) (hθ4 : 0 < spec.theta4)
    {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ hillActivation spec u := by
  rw [hillActivation_apply]
  have huPow : 0 ≤ u ^ spec.theta3 := Real.rpow_nonneg hu spec.theta3
  have hθ4Pow : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  positivity

/-- For `0 < θ_2`, `0 < θ_4`, and `0 ≤ u`, the Hill activation rate is strictly bounded above by
its saturation asymptote `θ_1 + θ_2`. -/
theorem hillActivation_lt_add (spec : OptogeneticStrainSpec)
    (hθ2 : 0 < spec.theta2) (hθ4 : 0 < spec.theta4) {u : ℝ} (hu : 0 ≤ u) :
    hillActivation spec u < spec.theta1 + spec.theta2 := by
  rw [hillActivation_apply]
  have huPow : 0 ≤ u ^ spec.theta3 := Real.rpow_nonneg hu spec.theta3
  have hθ4Pow : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  have hfrac : u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  linarith [mul_lt_of_lt_one_right hθ2 hfrac]

/-- At the half-maximal activation threshold `u = θ_4 > 0`, the Hill activation rate equals
`θ_1 + θ_2 / 2`. -/
theorem hillActivation_halfMax (spec : OptogeneticStrainSpec) (hθ4 : 0 < spec.theta4) :
    hillActivation spec spec.theta4 = spec.theta1 + spec.theta2 / 2 := by
  rw [hillActivation_apply]
  have hθ4Pow : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  rw [show spec.theta4 ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + spec.theta4 ^ spec.theta3) =
      1 / 2 from by field_simp [hθ4Pow.ne']; ring]
  ring

/-- For `0 < θ_2`, `0 < θ_3`, and `0 < θ_4`, the Hill activation rate is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_hillActivation (spec : OptogeneticStrainSpec)
    (hθ2 : 0 < spec.theta2) (hθ3 : 0 < spec.theta3) (hθ4 : 0 < spec.theta4) :
    StrictMonoOn (hillActivation spec) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [hillActivation_apply, hillActivation_apply]
  have hu₁Pow : 0 ≤ u₁ ^ spec.theta3 := Real.rpow_nonneg hu₁ spec.theta3
  have hθ4Pow : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  have hpowLt : u₁ ^ spec.theta3 < u₂ ^ spec.theta3 := Real.rpow_lt_rpow hu₁ hlt hθ3
  have hfracLt : u₁ ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u₁ ^ spec.theta3) <
      u₂ ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u₂ ^ spec.theta3) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  linarith [mul_lt_mul_of_pos_left hfracLt hθ2]

/-- Strict monotonicity of the Hill activation rate with respect to the maximal induction design
parameter `θ_2` at any strictly positive light intensity `u > 0`. -/
theorem hillActivation_strictMono_theta2 (spec₁ spec₂ : OptogeneticStrainSpec)
    {u : ℝ} (hu : 0 < u) (hθ4 : 0 < spec₁.theta4)
    (h1 : spec₁.theta1 = spec₂.theta1) (h3 : spec₁.theta3 = spec₂.theta3)
    (h4 : spec₁.theta4 = spec₂.theta4) (h2 : spec₁.theta2 < spec₂.theta2) :
    hillActivation spec₁ u < hillActivation spec₂ u := by
  rw [hillActivation_apply, hillActivation_apply, h1, h3, h4]
  have huPow : 0 < u ^ spec₂.theta3 := Real.rpow_pos_of_pos hu spec₂.theta3
  have hθ4Pow : 0 < spec₂.theta4 ^ spec₂.theta3 := Real.rpow_pos_of_pos (h4 ▸ hθ4) spec₂.theta3
  linarith [mul_lt_mul_of_pos_right h2 (by positivity :
    0 < u ^ spec₂.theta3 / (spec₂.theta4 ^ spec₂.theta3 + u ^ spec₂.theta3))]

/-- Ordering of the six optogenetic design scenarios (`OLO_1 > OLO_2 > ... > OLO_6`) at any
positive light intensity `u > 0`. -/
theorem ecoliVOptVariant_hillActivation_strictAnti {u : ℝ} (hu : 0 < u) :
    StrictAnti (fun j : Fin 6 ↦ hillActivation (ecoliVOptVariant j) u) := by
  intro i j hij
  refine hillActivation_strictMono_theta2 (ecoliVOptVariant j) (ecoliVOptVariant i) hu
    (by rw [ecoliVOptVariant_theta4]; norm_num)
    (by rw [ecoliVOptVariant_theta1, ecoliVOptVariant_theta1])
    (by rw [ecoliVOptVariant_theta3, ecoliVOptVariant_theta3])
    (by rw [ecoliVOptVariant_theta4, ecoliVOptVariant_theta4]) ?_
  rw [ecoliVOptVariant_theta2, ecoliVOptVariant_theta2,
    ecoliVOptDesignTheta2_apply, ecoliVOptDesignTheta2_apply]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- High-intensity saturation limit: as `u → ∞` (`θ_3 > 0`, `θ_4 > 0`), `hillActivation spec u`
converges to `θ_1 + θ_2`. -/
theorem tendsto_hillActivation_atTop (spec : OptogeneticStrainSpec)
    (hθ3 : 0 < spec.theta3) (hθ4 : 0 < spec.theta4) :
    Tendsto (hillActivation spec) atTop (nhds (spec.theta1 + spec.theta2)) := by
  rw [show hillActivation spec = fun u ↦
      spec.theta1 +
        spec.theta2 * (u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3))
    from funext (hillActivation_apply spec)]
  have hθ4Pos : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  have hDen : Tendsto (fun u : ℝ ↦ spec.theta4 ^ spec.theta3 + u ^ spec.theta3) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_rpow_atTop hθ3)
  have hRem : Tendsto
      (fun u : ℝ ↦ spec.theta4 ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hDen
  have hSub : Tendsto
      (fun u : ℝ ↦ 1 - spec.theta4 ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3))
      atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hRem
  rw [sub_zero] at hSub
  have hFrac : Tendsto
      (fun u : ℝ ↦ u ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u ^ spec.theta3))
      atTop (nhds 1) := by
    refine hSub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have huPos : 0 < u ^ spec.theta3 := Real.rpow_pos_of_pos hu spec.theta3
    field_simp [(by linarith : spec.theta4 ^ spec.theta3 + u ^ spec.theta3 ≠ 0)]
    ring
  simpa only [mul_one] using tendsto_const_nhds.add (tendsto_const_nhds.mul hFrac)

end HillActivationKinetics

/-! ### 2. Monod–Acetate Inhibition Kinetics -/

section MonodAcetateKinetics

/-- Nonnegativity of the Monod–acetate modulation factor for `θ_6 > 0`, `θ_7 > 0`,
`z_{glc} ≥ 0`, and `z_{ace} ≥ 0`. -/
theorem monodAcetateFactor_nonneg (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {zglc zace : ℝ} (hzglc : 0 ≤ zglc) (hzace : 0 ≤ zace) :
    0 ≤ monodAcetateFactor spec zglc zace := by
  rw [monodAcetateFactor_apply]; positivity

/-- Strict unit upper bound `monodAcetateFactor spec zglc zace < 1` for `θ_6 > 0`, `θ_7 > 0`,
`z_{glc} ≥ 0`, and `z_{ace} ≥ 0`. -/
theorem monodAcetateFactor_lt_one (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {zglc zace : ℝ} (hzglc : 0 ≤ zglc) (hzace : 0 ≤ zace) :
    monodAcetateFactor spec zglc zace < 1 := by
  rw [monodAcetateFactor_apply]
  exact (mul_lt_of_lt_one_left (by positivity)
    ((div_lt_one (by linarith)).mpr (by linarith))).trans_le
    ((div_le_one (by linarith)).mpr (by linarith))

/-- Strict positivity characterization: for `θ_6 > 0`, `θ_7 > 0`, `z_{glc} ≥ 0`, and
`z_{ace} ≥ 0`, `monodAcetateFactor spec zglc zace > 0` if and only if `z_{glc} > 0`. -/
theorem monodAcetateFactor_pos_iff (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {zglc zace : ℝ} (hzglc : 0 ≤ zglc) (hzace : 0 ≤ zace) :
    0 < monodAcetateFactor spec zglc zace ↔ 0 < zglc := by
  rw [monodAcetateFactor_apply,
    mul_pos_iff_of_pos_right (by positivity : 0 < spec.theta7 / (spec.theta7 + zace)),
    div_pos_iff_of_pos_right (by linarith)]

/-- Half-saturation property: in the absence of acetate inhibition (`z_{ace} = 0`) and at
`z_{glc} = θ_6 > 0`, `monodAcetateFactor spec spec.theta6 0 = 1 / 2`. -/
theorem monodAcetateFactor_halfSaturation (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : spec.theta7 ≠ 0) :
    monodAcetateFactor spec spec.theta6 0 = 1 / 2 := by
  rw [monodAcetateFactor_apply, add_zero, div_self hθ7, mul_one]
  field_simp [hθ6.ne']; ring

/-- Strict monotonicity of `monodAcetateFactor` with respect to glucose concentration `z_{glc} ≥ 0`
at fixed nonnegative acetate `z_{ace} ≥ 0`. -/
theorem monodAcetateFactor_strictMono_glc (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {zace : ℝ} (hzace : 0 ≤ zace)
    {zglc₁ zglc₂ : ℝ} (hz₁ : 0 ≤ zglc₁) (hlt : zglc₁ < zglc₂) :
    monodAcetateFactor spec zglc₁ zace < monodAcetateFactor spec zglc₂ zace := by
  rw [monodAcetateFactor_apply, monodAcetateFactor_apply]
  have hglcLt : zglc₁ / (spec.theta6 + zglc₁) < zglc₂ / (spec.theta6 + zglc₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact mul_lt_mul_of_pos_right hglcLt (by positivity)

/-- `monodAcetateFactor` is strictly monotone on `[0, ∞)` in glucose `z_{glc}`. -/
theorem strictMonoOn_monodAcetateFactor_glc (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {zace : ℝ} (hzace : 0 ≤ zace) :
    StrictMonoOn (fun zglc ↦ monodAcetateFactor spec zglc zace) (Set.Ici 0) :=
  fun _ hz₁ _ _ hlt ↦ monodAcetateFactor_strictMono_glc spec hθ6 hθ7 hzace hz₁ hlt

/-- Strict antitonicity of `monodAcetateFactor` with respect to inhibitory acetate `z_{ace} ≥ 0`
for any strictly positive glucose concentration `z_{glc} > 0`. -/
theorem monodAcetateFactor_strictAnti_ace (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {zglc : ℝ} (hzglc : 0 < zglc)
    {zace₁ zace₂ : ℝ} (hz₁ : 0 ≤ zace₁) (hlt : zace₁ < zace₂) :
    monodAcetateFactor spec zglc zace₂ < monodAcetateFactor spec zglc zace₁ := by
  rw [monodAcetateFactor_apply, monodAcetateFactor_apply]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hθ7 (by linarith) (by linarith))
    (by positivity)

/-- `monodAcetateFactor` is strictly antitone on `[0, ∞)` in acetate `z_{ace}` when
`z_{glc} > 0`. -/
theorem strictAntiOn_monodAcetateFactor_ace (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {zglc : ℝ} (hzglc : 0 < zglc) :
    StrictAntiOn (fun zace ↦ monodAcetateFactor spec zglc zace) (Set.Ici 0) :=
  fun _ hz₁ _ _ hlt ↦ monodAcetateFactor_strictAnti_ace spec hθ6 hθ7 hzglc hz₁ hlt

end MonodAcetateKinetics

/-! ### 3. Pseudo-Steady-State Enzyme Concentration and Zero-Growth Relaxation -/

section PseudoSteadyStateEnzyme

/-- Under constant light induction `u(t) = u_c` and zero cellular growth (`μ = 0`), the
pseudo-steady-state concentration `e_{cadA,ss} = q_{e_{cadA}}(u_c) / θ_5` is an equilibrium of
the intracellular enzyme ODE. -/
theorem pseudoSteadyStateEnzyme_is_equilibrium (spec : OptogeneticStrainSpec)
    (hθ5 : spec.theta5 ≠ 0) (u : ℝ → ℝ) (uc : ℝ) (hu : ∀ s, u s = uc) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ pseudoSteadyStateEnzyme spec uc)
      (hillActivation spec (u t) -
        firstOrderDegradation spec * pseudoSteadyStateEnzyme spec uc) t := by
  rw [hu t, pseudoSteadyStateEnzyme_apply, firstOrderDegradation_apply,
    mul_div_cancel₀ _ hθ5, sub_self]
  exact hasDerivAt_const t _

/-- Exact closed-form solution of the zero-growth (`μ = 0`) enzyme ODE under constant induction
`u_c` on `[t_0, ∞)` when `θ_5 ≠ 0`:
`e(t) = e_{cadA,ss}(u_c) + (e(t_0) - e_{cadA,ss}(u_c)) * exp(-θ_5 (t - t_0))`. -/
theorem zeroGrowth_enzyme_closed_form (spec : OptogeneticStrainSpec)
    (hθ5 : spec.theta5 ≠ 0) (uc t0 : ℝ) {e : ℝ → ℝ}
    (heDeriv : ∀ t ∈ Set.Ici t0,
      HasDerivWithinAt e
        (hillActivation spec uc - firstOrderDegradation spec * e t) (Set.Ici t0) t)
    {t : ℝ} (ht : t ∈ Set.Ici t0) :
    e t = pseudoSteadyStateEnzyme spec uc +
      (e t0 - pseudoSteadyStateEnzyme spec uc) * Real.exp (-spec.theta5 * (t - t0)) := by
  let ess : ℝ := pseudoSteadyStateEnzyme spec uc
  have hP : ∀ τ ∈ Set.Ici t0,
      HasDerivWithinAt (fun s ↦ e s - ess) ((-spec.theta5) • (e τ - ess)) (Set.Ici t0) τ := by
    intro τ hτ
    refine ((heDeriv τ hτ).sub_const ess).congr_deriv ?_
    have hess : spec.theta5 * ess = hillActivation spec uc := by
      dsimp only [ess]
      rw [pseudoSteadyStateEnzyme_apply, firstOrderDegradation_apply]
      exact mul_div_cancel₀ _ hθ5
    rw [firstOrderDegradation_apply, smul_eq_mul]
    linarith
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Ici (continuousOn_const (c := -spec.theta5)) hP Set.self_mem_Ici ht
  rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hexp
  have hmul : (t - t0) * -spec.theta5 = -spec.theta5 * (t - t0) := by ring
  rw [hmul] at hexp
  linarith

/-- Exponential convergence to `pseudoSteadyStateEnzyme spec uc` as `t → ∞` under positive
degradation `θ_5 > 0`. -/
theorem tendsto_zeroGrowth_enzyme_atTop (spec : OptogeneticStrainSpec)
    (hθ5 : 0 < spec.theta5) (uc t0 : ℝ) {e : ℝ → ℝ}
    (heDeriv : ∀ t ∈ Set.Ici t0,
      HasDerivWithinAt e
        (hillActivation spec uc - firstOrderDegradation spec * e t) (Set.Ici t0) t) :
    Tendsto e atTop (nhds (pseudoSteadyStateEnzyme spec uc)) := by
  let ess : ℝ := pseudoSteadyStateEnzyme spec uc
  have hlin : Tendsto (fun t : ℝ ↦ -spec.theta5 * (t - t0)) atTop atBot := by
    have hsub : Tendsto (fun t : ℝ ↦ t + -t0) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t0) tendsto_id
    simpa only [sub_eq_add_neg] using hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ5)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-spec.theta5 * (t - t0))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hlim : Tendsto
      (fun t : ℝ ↦ ess + (e t0 - ess) * Real.exp (-spec.theta5 * (t - t0)))
      atTop (nhds ess) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t0] with t ht
  exact (zeroGrowth_enzyme_closed_form spec hθ5.ne' uc t0 heDeriv ht).symm

/-- Strict monotone accumulation on `[t_0, ∞)` toward `pseudoSteadyStateEnzyme spec uc` whenever
`θ_5 > 0` and `e(t_0) < e_{cadA,ss}(u_c)`. -/
theorem strictMonoOn_zeroGrowth_enzyme (spec : OptogeneticStrainSpec)
    (hθ5 : 0 < spec.theta5) (uc t0 : ℝ) {e : ℝ → ℝ}
    (heDeriv : ∀ t ∈ Set.Ici t0,
      HasDerivWithinAt e
        (hillActivation spec uc - firstOrderDegradation spec * e t) (Set.Ici t0) t)
    (hlt0 : e t0 < pseudoSteadyStateEnzyme spec uc) :
    StrictMonoOn e (Set.Ici t0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [zeroGrowth_enzyme_closed_form spec hθ5.ne' uc t0 heDeriv ht₁,
    zeroGrowth_enzyme_closed_form spec hθ5.ne' uc t0 heDeriv ht₂]
  have hexpLt : Real.exp (-spec.theta5 * (t₂ - t0)) < Real.exp (-spec.theta5 * (t₁ - t0)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hcoeff : e t0 - pseudoSteadyStateEnzyme spec uc < 0 := sub_neg.mpr hlt0
  linarith [mul_lt_mul_of_neg_left hexpLt hcoeff]

/-- Strict monotonicity of the pseudo-steady-state enzyme concentration in the design parameter
`θ_2` at any strictly positive induction input `u > 0`. -/
theorem pseudoSteadyStateEnzyme_strictMono_theta2 (spec₁ spec₂ : OptogeneticStrainSpec)
    {u : ℝ} (hu : 0 < u) (hθ4 : 0 < spec₁.theta4) (hθ5 : 0 < spec₁.theta5)
    (h1 : spec₁.theta1 = spec₂.theta1) (h3 : spec₁.theta3 = spec₂.theta3)
    (h4 : spec₁.theta4 = spec₂.theta4) (h5 : spec₁.theta5 = spec₂.theta5)
    (h2 : spec₁.theta2 < spec₂.theta2) :
    pseudoSteadyStateEnzyme spec₁ u < pseudoSteadyStateEnzyme spec₂ u := by
  rw [pseudoSteadyStateEnzyme_apply, pseudoSteadyStateEnzyme_apply,
    firstOrderDegradation_apply, firstOrderDegradation_apply, h5]
  exact div_lt_div_of_pos_right (hillActivation_strictMono_theta2 spec₁ spec₂ hu hθ4 h1 h3 h4 h2)
    (h5 ▸ hθ5)

/-- Full induction (`u = 5`) in the nominal `OLO_1` design yields a pseudo-steady-state enzyme
concentration strictly exceeding `ecoliVOptMaxEnzyme` (`5.24758e-5 < 5.272e-5`), driving
biomass growth flux `v_{bio}` to zero along the upper plateau. -/
theorem ecoliVOptNominal_fullInduction_exceeds_maxEnzyme :
    ecoliVOptMaxEnzyme < pseudoSteadyStateEnzyme ecoliVOptNominal 5 := by
  rw [ecoliVOptMaxEnzyme_eq, pseudoSteadyStateEnzyme_apply, hillActivation_apply,
    firstOrderDegradation_apply, ecoliVOptNominal_theta1, ecoliVOptNominal_theta2,
    ecoliVOptNominal_theta3, ecoliVOptNominal_theta4, ecoliVOptNominal_theta5]
  have h1 : (0.3799 : ℝ) ^ (2.0780 : ℝ) ≤ (0.4 : ℝ) ^ (2.0780 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : (0.4 : ℝ) ^ (2.0780 : ℝ) ≤ (0.4 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h2sq : (0.4 : ℝ) ^ (2 : ℝ) = 0.16 := by norm_num
  have h3 : (5 : ℝ) ^ (2 : ℝ) ≤ (5 : ℝ) ^ (2.0780 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3sq : (5 : ℝ) ^ (2 : ℝ) = 25 := by norm_num
  have hθ4Ub : (0.3799 : ℝ) ^ (2.0780 : ℝ) ≤ 0.16 := (h1.trans h2).trans_eq h2sq
  have huLb : (25 : ℝ) ≤ (5 : ℝ) ^ (2.0780 : ℝ) := h3sq.symm.trans_le h3
  have hfracLb : (25 : ℝ) / (0.16 + 25) ≤
      (5 : ℝ) ^ (2.0780 : ℝ) / ((0.3799 : ℝ) ^ (2.0780 : ℝ) + (5 : ℝ) ^ (2.0780 : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hnum : (3.476 : ℝ) / 66240 < (0 + 3.674e-5 * ((25 : ℝ) / (0.16 + 25))) / 0.6931 := by
    norm_num
  have hmono : (0 + 3.674e-5 * ((25 : ℝ) / (0.16 + 25))) / 0.6931 ≤
      (0 + 3.674e-5 *
        ((5 : ℝ) ^ (2.0780 : ℝ) / ((0.3799 : ℝ) ^ (2.0780 : ℝ) + (5 : ℝ) ^ (2.0780 : ℝ)))) /
        0.6931 := by gcongr
  exact hnum.trans_le hmono

end PseudoSteadyStateEnzyme

/-! ### 4. ReLU Surrogate Exactness, Zero MSE, Pareto Yield Trade-Off, and Table 1 FBA -/

section SurrogateAndFBA

/-- Positivity of the regime-transition breakpoint enzyme concentration `e_{kink}`. -/
theorem ecoliVOptKinkEnzyme_pos : 0 < ecoliVOptKinkEnzyme := by
  rw [ecoliVOptKinkEnzyme_eq]; norm_num

/-- Positivity of the maximum feasible enzyme concentration `e_{max}`. -/
theorem ecoliVOptMaxEnzyme_pos : 0 < ecoliVOptMaxEnzyme := by
  rw [ecoliVOptMaxEnzyme_eq]; norm_num

/-- Strict ordering `e_{kink} < e_{max}` between the FBA regime breakpoint and maximum enzyme
concentration. -/
theorem ecoliVOptKinkEnzyme_lt_maxEnzyme : ecoliVOptKinkEnzyme < ecoliVOptMaxEnzyme := by
  rw [ecoliVOptKinkEnzyme_eq, ecoliVOptMaxEnzyme_eq]; norm_num

/-- At `e = 0`, FBA-predicted biomass growth flux equals `0.277`. -/
theorem ecoliVOptFBABio_zero : ecoliVOptFBABio 0 = 0.277 := by
  rw [ecoliVOptFBABio_apply]
  split_ifs with h
  · ring
  · exact False.elim (h ecoliVOptKinkEnzyme_pos.le)

/-- At `e = e_{kink}`, FBA-predicted biomass growth flux equals `0.0898`. -/
theorem ecoliVOptFBABio_kink : ecoliVOptFBABio ecoliVOptKinkEnzyme = 0.0898 := by
  rw [ecoliVOptFBABio_apply]
  split_ifs with h
  · rw [div_mul_cancel₀ _ ecoliVOptKinkEnzyme_pos.ne']
    ring
  · exact False.elim (h le_rfl)

/-- At `e = e_{max}`, FBA-predicted biomass growth flux vanishes (`v_{bio}(e_{max}) = 0`). -/
theorem ecoliVOptFBABio_max : ecoliVOptFBABio ecoliVOptMaxEnzyme = 0 := by
  rw [ecoliVOptFBABio_apply]
  split_ifs with h
  · exact False.elim (not_le_of_gt ecoliVOptKinkEnzyme_lt_maxEnzyme h)
  · rw [div_mul_cancel₀ _ (sub_pos.mpr ecoliVOptKinkEnzyme_lt_maxEnzyme).ne', sub_self]

private lemma piecewiseLinear_nonneg {a b k maxE e : ℝ}
    (hb : 0 ≤ b) (hab : 0 ≤ a - b) (hk : 0 < k) (hkmax : 0 < maxE - k) (he : e ≤ maxE) :
    0 ≤ if e ≤ k then a - ((a - b) / k) * e else b - (b / (maxE - k)) * (e - k) := by
  split_ifs with h
  · have hmul : ((a - b) / k) * e ≤ a - b := by
      calc ((a - b) / k) * e = (a - b) * (e / k) := by ring
        _ ≤ (a - b) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hk).mpr h) hab
        _ = a - b := mul_one _
    linarith
  · have hmul : (b / (maxE - k)) * (e - k) ≤ b := by
      calc (b / (maxE - k)) * (e - k) = b * ((e - k) / (maxE - k)) := by ring
        _ ≤ b * 1 := mul_le_mul_of_nonneg_left ((div_le_one hkmax).mpr (sub_le_sub_right he k)) hb
        _ = b := mul_one _
    linarith

/-- Nonnegativity of FBA-predicted biomass growth flux `v_{bio}(e)` across `[0, e_{max}]`. -/
theorem ecoliVOptFBABio_nonneg {e : ℝ} (he : e ∈ Set.Icc 0 ecoliVOptMaxEnzyme) :
    0 ≤ ecoliVOptFBABio e := by
  rw [ecoliVOptFBABio_apply]
  exact piecewiseLinear_nonneg (by norm_num) (by norm_num)
    ecoliVOptKinkEnzyme_pos (sub_pos.mpr ecoliVOptKinkEnzyme_lt_maxEnzyme) he.2

/-- At `e = 0`, FBA-predicted acetate exchange flux equals `0.166`. -/
theorem ecoliVOptFBAAce_zero : ecoliVOptFBAAce 0 = 0.166 := by
  rw [ecoliVOptFBAAce_apply]
  split_ifs with h
  · ring
  · exact False.elim (h ecoliVOptKinkEnzyme_pos.le)

/-- At `e = e_{kink}`, FBA-predicted acetate exchange flux equals `0.054`. -/
theorem ecoliVOptFBAAce_kink : ecoliVOptFBAAce ecoliVOptKinkEnzyme = 0.054 := by
  rw [ecoliVOptFBAAce_apply]
  split_ifs with h
  · rw [div_mul_cancel₀ _ ecoliVOptKinkEnzyme_pos.ne']
    ring
  · exact False.elim (h le_rfl)

/-- At `e = e_{max}`, FBA-predicted acetate exchange flux vanishes (`v_{ace}(e_{max}) = 0`). -/
theorem ecoliVOptFBAAce_max : ecoliVOptFBAAce ecoliVOptMaxEnzyme = 0 := by
  rw [ecoliVOptFBAAce_apply]
  split_ifs with h
  · exact False.elim (not_le_of_gt ecoliVOptKinkEnzyme_lt_maxEnzyme h)
  · rw [div_mul_cancel₀ _ (sub_pos.mpr ecoliVOptKinkEnzyme_lt_maxEnzyme).ne', sub_self]

/-- Nonnegativity of FBA-predicted acetate exchange flux `v_{ace}(e)` across `[0, e_{max}]`. -/
theorem ecoliVOptFBAAce_nonneg {e : ℝ} (he : e ∈ Set.Icc 0 ecoliVOptMaxEnzyme) :
    0 ≤ ecoliVOptFBAAce e := by
  rw [ecoliVOptFBAAce_apply]
  exact piecewiseLinear_nonneg (by norm_num) (by norm_num)
    ecoliVOptKinkEnzyme_pos (sub_pos.mpr ecoliVOptKinkEnzyme_lt_maxEnzyme) he.2

/-- At `e = 0`, FBA-predicted itaconate exchange flux vanishes (`v_{ita}(0) = 0`). -/
theorem ecoliVOptFBAIta_zero : ecoliVOptFBAIta 0 = 0 := by
  rw [ecoliVOptFBAIta_apply, mul_zero]

/-- At `e = e_{kink}`, FBA-predicted itaconate exchange flux equals `2.7666`. -/
theorem ecoliVOptFBAIta_kink : ecoliVOptFBAIta ecoliVOptKinkEnzyme = 2.7666 := by
  rw [ecoliVOptFBAIta_apply, ecoliVOptKinkEnzyme_eq]
  norm_num

/-- At `e = e_{max}`, FBA-predicted itaconate exchange flux equals `3.476`. -/
theorem ecoliVOptFBAIta_max : ecoliVOptFBAIta ecoliVOptMaxEnzyme = 3.476 := by
  rw [ecoliVOptFBAIta_apply, ecoliVOptMaxEnzyme_eq]
  norm_num

/-- Nonnegativity of FBA-predicted itaconate exchange flux `v_{ita}(e)` across `[0, e_{max}]`. -/
theorem ecoliVOptFBAIta_nonneg {e : ℝ} (he : e ∈ Set.Icc 0 ecoliVOptMaxEnzyme) :
    0 ≤ ecoliVOptFBAIta e := by
  rw [ecoliVOptFBAIta_apply]
  exact mul_nonneg (by norm_num) he.1

private lemma ecoliVOptReLUSpec_evalPrefix_one {e : ℝ} (he : 0 ≤ e) :
    (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) 1 : Fin 3 → ℝ) =
      ![e, max (e - ecoliVOptKinkEnzyme) 0, 0] := by
  funext (i : Fin 3)
  change ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) (0 : Fin 3).succ i = _
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
  dsimp only
  have hact : ecoliVOptReLUSpec.layerActivation (0 : Fin 3) = reluAct := by
    change ecoliVOptReLUSpec.layerActivation (0 : Fin 2).castSucc = reluAct
    rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc, ecoliVOptReLUSpec_activation]
  have hmul : ((ecoliVOptReLUParams 0).1 *ᵥ
      ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) (0 : Fin 3).castSucc) i =
      (ecoliVOptReLUParams 0).1 i (0 : Fin 1) * e := by
    change (∑ j : Fin 1, (ecoliVOptReLUParams 0).1 i j *
      (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
        (0 : Fin 3).castSucc : Fin 1 → ℝ) j) = _
    have hz : (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
        (0 : Fin 3).castSucc : Fin 1 → ℝ) (0 : Fin 1) = e :=
      congrFun (TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero ecoliVOptReLUSpec
        ecoliVOptReLUParams (fun _ ↦ e)) (0 : Fin 1)
    rw [Fin.sum_univ_one, hz]
  rw [hact, reluAct_apply, hmul,
    ecoliVOptReLUParams_zero_fst, ecoliVOptReLUParams_zero_snd]
  fin_cases i
  · simp [he]
  · simp [sub_eq_add_neg]
  · simp

private lemma ecoliVOptReLUSpec_evalPrefix_two {e : ℝ} (he : 0 ≤ e) :
    (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) 2 : Fin 3 → ℝ) =
      ![e, max (e - ecoliVOptKinkEnzyme) 0, 0] := by
  funext (i : Fin 3)
  change ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) (1 : Fin 3).succ i = _
  rw [TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ]
  dsimp only
  have hact : ecoliVOptReLUSpec.layerActivation (1 : Fin 3) = reluAct := by
    change ecoliVOptReLUSpec.layerActivation (1 : Fin 2).castSucc = reluAct
    rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc, ecoliVOptReLUSpec_activation]
  have hp1 : (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
      (1 : Fin 3).castSucc : Fin 3 → ℝ) = ![e, max (e - ecoliVOptKinkEnzyme) 0, 0] :=
    ecoliVOptReLUSpec_evalPrefix_one he
  have hmul : ((ecoliVOptReLUParams 1).1 *ᵥ
      ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e) (1 : Fin 3).castSucc) i =
      (ecoliVOptReLUParams 1).1 i (0 : Fin 3) * e +
      (ecoliVOptReLUParams 1).1 i (1 : Fin 3) * max (e - ecoliVOptKinkEnzyme) 0 +
      (ecoliVOptReLUParams 1).1 i (2 : Fin 3) * 0 := by
    change (∑ j : Fin 3, (ecoliVOptReLUParams 1).1 i j *
      (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
        (1 : Fin 3).castSucc : Fin 3 → ℝ) j) = _
    rw [Fin.sum_univ_three, hp1]
    rfl
  rw [hact, reluAct_apply, hmul, ecoliVOptReLUParams_one_fst, ecoliVOptReLUParams_one_snd]
  fin_cases i <;> simp [he]

private lemma relu_kink_piecewise (a b k m e : ℝ) (hk : k ≠ 0) :
    (-((a - b) / k)) * e + (-(b / (m - k)) - -((a - b) / k)) * max (e - k) 0 + 0 * 0 + a =
      if e ≤ k then a - ((a - b) / k) * e else b - (b / (m - k)) * (e - k) := by
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]; field_simp [hk]; ring

/-- Exact representation of the piecewise-linear FBA exchange fluxes `(v_{bio}, v_{ace}, v_{ita})`
by the `1 → 3 → 3 → 3` ReLU neural-network surrogate for all nonnegative enzyme concentrations
`e ≥ 0`. -/
theorem ecoliVOptReLU_exact_on_nonneg {e : ℝ} (he : 0 ≤ e) :
    (ecoliVOptReLUSpec.realize ecoliVOptReLUParams (fun _ ↦ e)) (0 : Fin 3) =
      ecoliVOptFBABio e ∧
    (ecoliVOptReLUSpec.realize ecoliVOptReLUParams (fun _ ↦ e)) (1 : Fin 3) =
      ecoliVOptFBAAce e ∧
    (ecoliVOptReLUSpec.realize ecoliVOptReLUParams (fun _ ↦ e)) (2 : Fin 3) =
      ecoliVOptFBAIta e := by
  have hp2 : (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
      (Fin.last 2).castSucc : Fin 3 → ℝ) = ![e, max (e - ecoliVOptKinkEnzyme) 0, 0] :=
    ecoliVOptReLUSpec_evalPrefix_two he
  have hcoord : ∀ idx : Fin 3,
      (ecoliVOptReLUSpec.realize ecoliVOptReLUParams (fun _ ↦ e)) idx =
        ((ecoliVOptReLUParams 2).1 idx (0 : Fin 3) * e +
         (ecoliVOptReLUParams 2).1 idx (1 : Fin 3) * max (e - ecoliVOptKinkEnzyme) 0 +
         (ecoliVOptReLUParams 2).1 idx (2 : Fin 3) * 0) +
        (ecoliVOptReLUParams 2).2 idx := by
    intro idx
    rw [TauCeti.Neuromanifold.MLPSpec.realize_succ]
    change (∑ j : Fin 3, (ecoliVOptReLUParams 2).1 idx j *
      (ecoliVOptReLUSpec.evalPrefix ecoliVOptReLUParams (fun _ ↦ e)
        (Fin.last 2).castSucc : Fin 3 → ℝ) j) +
      (ecoliVOptReLUParams 2).2 idx = _
    rw [Fin.sum_univ_three, hp2]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoord 0, ecoliVOptFBABio_apply]
    simp_rw [ecoliVOptReLUParams_two_fst, ecoliVOptReLUParams_two_snd]
    exact relu_kink_piecewise _ _ _ _ _ ecoliVOptKinkEnzyme_pos.ne'
  · rw [hcoord 1, ecoliVOptFBAAce_apply]
    simp_rw [ecoliVOptReLUParams_two_fst, ecoliVOptReLUParams_two_snd]
    exact relu_kink_piecewise _ _ _ _ _ ecoliVOptKinkEnzyme_pos.ne'
  · rw [hcoord 2, ecoliVOptFBAIta_apply]
    simp_rw [ecoliVOptReLUParams_two_fst, ecoliVOptReLUParams_two_snd]
    change 66240 * e + 0 * max (e - ecoliVOptKinkEnzyme) 0 + 0 * 0 + 0 = _
    ring

/-- Exactness of `ecoliVOptSurrogate.eval` against `(v_{bio}, v_{ace}, v_{ita})` for all
nonnegative enzyme concentrations `e ≥ 0`. -/
theorem ecoliVOptSurrogate_exact_on_nonneg {e : ℝ} (he : 0 ≤ e) :
    ecoliVOptSurrogate.eval (fun _ ↦ e) (0 : Fin 3) = ecoliVOptFBABio e ∧
    ecoliVOptSurrogate.eval (fun _ ↦ e) (1 : Fin 3) = ecoliVOptFBAAce e ∧
    ecoliVOptSurrogate.eval (fun _ ↦ e) (2 : Fin 3) = ecoliVOptFBAIta e := by
  have heq : ∀ idx : Fin 3, ecoliVOptSurrogate.eval (fun _ ↦ e) idx =
      (ecoliVOptReLUSpec.realize ecoliVOptReLUParams (fun _ ↦ e)) idx := fun idx ↦
    congrFun (feedforwardSurrogate_ofMLPSpec_eval ecoliVOptReLUSpec ecoliVOptReLUParams
      (fun _ ↦ e)) idx
  rw [heq 0, heq 1, heq 2]
  exact ecoliVOptReLU_exact_on_nonneg he

/-- Zero training mean squared error (`MSE = 0`) of `ecoliVOptSurrogate` across any finite
nonnegative FBA exploration grid `g : Fin ng → ℝ`. -/
theorem ecoliVOptSurrogate_zero_mse {ng : ℕ} (g : Fin ng → ℝ) (hg : ∀ j, 0 ≤ g j) :
    surrogateMSE
      (fun j ↦ ![ecoliVOptFBABio (g j), ecoliVOptFBAAce (g j), ecoliVOptFBAIta (g j)])
      (fun j (i : Fin 3) ↦ ecoliVOptSurrogate.eval (fun _ ↦ g j) i) = 0 := by
  refine surrogateMSE_eq_zero_of_exact_fit fun j i ↦ ?_
  obtain ⟨h0, h1, h2⟩ := ecoliVOptSurrogate_exact_on_nonneg (hg j)
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- Pareto yield trade-off equation in Regime 1 (`0 ≤ e ≤ e_{kink}`, growth-coupled regime)
relating itaconate yield `v_{ita} / v_{glc}` and biomass yield `v_{bio} / v_{glc}`. -/
theorem ecoliVOpt_yield_tradeoff_regime1 {e : ℝ} (he : e ≤ ecoliVOptKinkEnzyme) :
    ecoliVOptFBAIta e / ecoliVOptGlcFlux =
      (2.7666 / (0.277 - 0.0898)) *
        (0.277 / ecoliVOptGlcFlux - ecoliVOptFBABio e / ecoliVOptGlcFlux) := by
  rw [ecoliVOptFBAIta_apply, ecoliVOptFBABio_apply]
  split_ifs
  rw [ecoliVOptKinkEnzyme_eq, ecoliVOptGlcFlux_eq]
  field_simp; ring

/-- Pareto yield trade-off equation in Regime 2 (`e_{kink} ≤ e`, production-steep regime)
relating itaconate yield `v_{ita} / v_{glc}` and biomass yield `v_{bio} / v_{glc}`. -/
theorem ecoliVOpt_yield_tradeoff_regime2 {e : ℝ} (he : ecoliVOptKinkEnzyme ≤ e) :
    ecoliVOptFBAIta e / ecoliVOptGlcFlux =
      3.476 / ecoliVOptGlcFlux -
        ((3.476 - 2.7666) / 0.0898) * (ecoliVOptFBABio e / ecoliVOptGlcFlux) := by
  rw [ecoliVOptFBAIta_apply, ecoliVOptFBABio_apply]
  split_ifs with hlt
  · rw [le_antisymm hlt he, ecoliVOptKinkEnzyme_eq, ecoliVOptGlcFlux_eq]
    field_simp; ring
  · rw [ecoliVOptKinkEnzyme_eq, ecoliVOptMaxEnzyme_eq, ecoliVOptGlcFlux_eq]
    field_simp; ring

/-- Concrete 5-flux, 2-metabolite stoichiometric network (`[v_{glc}, v_{ita}, v_{bio}, v_{tca},
v_{atp}]`) encoding steady-state carbon and ATP maintenance (`≥ 8.4 mmol/g_b/h`) balances for the
Table 1 FBA validation check. -/
def ecoliVOptTable1Network : FBANetwork 2 5 1 3 where
  S := Matrix.of ![![1, -1, -8, -1, 0], ![2, 0, -10, 20, -1]]
  vMin := ![0, 0, 0, 0, 8.4]
  vMax := ![3.48, 3.48, 1, 10, 30]
  manIdx := ![1]
  extIdx := ![0, 1, 2]
  kCat := ![66240]
  obj := fun v _ ↦ v 2

/-- Both experimental Table 1 operating points — growth phase (`v_{glc} = 3.48, v_{ita} = 0.17,
v_{bio} = 0.27`) and production phase (`v_{glc} = 0.85, v_{ita} = 0.43, v_{bio} = 0.01`) — are
FBA-feasible (`IsFBAFeasible`) on `ecoliVOptTable1Network`. -/
theorem ecoliVOpt_table1_fba_feasible :
    (∃ vGrowth eGrowth,
      ecoliVOptTable1Network.IsFBAFeasible ![0.17] vGrowth eGrowth ∧
      ecoliVOptTable1Network.vExt vGrowth = ![3.48, 0.17, 0.27]) ∧
    (∃ vProd eProd,
      ecoliVOptTable1Network.IsFBAFeasible ![0.43] vProd eProd ∧
      ecoliVOptTable1Network.vExt vProd = ![0.85, 0.43, 0.01]) := by
  refine ⟨⟨![3.48, 0.17, 0.27, 1.15, 27.26],
      enzymeCapacity ![0.17] ecoliVOptTable1Network.kCat, ?_, ?_⟩,
    ⟨![0.85, 0.43, 0.01, 0.34, 8.4],
      enzymeCapacity ![0.43] ecoliVOptTable1Network.kCat, ?_, ?_⟩⟩
  · rw [FBANetwork.isFBAFeasible_iff]
    refine ⟨?_, ?_, ?_, rfl⟩
    · ext i; fin_cases i <;>
        simp [ecoliVOptTable1Network, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    · intro r; fin_cases r <;> simp [ecoliVOptTable1Network] <;> norm_num
    · ext k; fin_cases k; simp [ecoliVOptTable1Network, FBANetwork.vMan_apply]
  · ext i; fin_cases i <;> simp [ecoliVOptTable1Network, FBANetwork.vExt_apply]
  · rw [FBANetwork.isFBAFeasible_iff]
    refine ⟨?_, ?_, ?_, rfl⟩
    · ext i; fin_cases i <;>
        simp [ecoliVOptTable1Network, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
    · intro r; fin_cases r <;> simp [ecoliVOptTable1Network] <;> norm_num
    · ext k; fin_cases k; simp [ecoliVOptTable1Network, FBANetwork.vMan_apply]
  · ext i; fin_cases i <;> simp [ecoliVOptTable1Network, FBANetwork.vExt_apply]

end SurrogateAndFBA

/-! ### 5. Global ODE Well-Posedness, Positivity, Two-Stage Fermentation, and FIE -/

section DynamicsAndControl

/-- Five-dimensional continuous-time vector field `(z_{glc}, z_{ita}, z_{ace}, b, e_{cadA})`
for the prokaryotic *E. coli* vOpt hybrid model under external light intensity `u : ℝ`. -/
@[expose] noncomputable def ecoliVOptVectorField (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (u : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let h : ℝ := hScale * monodAcetateFactor spec (x 0) (x 2)
  WithLp.toLp 2
    ![x 3 * (-ecoliVOptGlcFlux * h),
      x 3 * (ecoliVOptFBAIta (x 4) * h),
      x 3 * (ecoliVOptFBAAce (x 4) * h),
      x 3 * (ecoliVOptFBABio (x 4) * h),
      hillActivation spec u - (ecoliVOptFBABio (x 4) * h + firstOrderDegradation spec) * x 4]

/-- Coordinatewise evaluation formula for `ecoliVOptVectorField`. -/
@[simp]
theorem ecoliVOptVectorField_apply (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (u : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    ecoliVOptVectorField spec hScale u x i =
      let h : ℝ := hScale * monodAcetateFactor spec (x 0) (x 2)
      (![x 3 * (-ecoliVOptGlcFlux * h),
        x 3 * (ecoliVOptFBAIta (x 4) * h),
        x 3 * (ecoliVOptFBAAce (x 4) * h),
        x 3 * (ecoliVOptFBABio (x 4) * h),
        hillActivation spec u -
          (ecoliVOptFBABio (x 4) * h + firstOrderDegradation spec) * x 4] : Fin 5 → ℝ) i := rfl

/-- `ecoliVOptDynamics spec hScale` satisfies the multiplicative hybrid exchange rate ansatz
`q_{z,i}(z, e, θ, Θ) = v_{ext,i}(e) · h(z, θ)`. -/
theorem ecoliVOptDynamics_isHybridExchangeRate (spec : OptogeneticStrainSpec) (hScale : ℝ) :
    IsHybridExchangeRate (ecoliVOptDynamics spec hScale).qz
      (fun e _ ↦ ecoliVOptExchangeFlux (e 0))
      (fun z theta ↦
        hScale * monodAcetateFactor { spec with theta6 := theta 5, theta7 := theta 6 }
          (z 0) (z 2)) := by
  rw [isHybridExchangeRate_iff]
  intro z e theta _ i
  rw [ecoliVOptDynamics_qz, monodAcetateFactor_apply]

/-- Evaluation of `(ecoliVOptDynamics spec hScale).qz` at its own parameter vector `theta`
factors into `ecoliVOptExchangeFlux (e 0) i * (hScale * monodAcetateFactor spec (z 0) (z 2))`. -/
theorem ecoliVOptDynamics_qz_eq_exchange_mul_monodAcetate
    (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (z : Fin 4 → ℝ) (e : Fin 1 → ℝ) (bigTheta : Fin 1 → ℝ) (i : Fin 4) :
    (ecoliVOptDynamics spec hScale).qz z e (ecoliVOptDynamics spec hScale).theta bigTheta i =
      ecoliVOptExchangeFlux (e 0) i * (hScale * monodAcetateFactor spec (z 0) (z 2)) := by
  rw [ecoliVOptDynamics_qz, ecoliVOptDynamics_theta, ecoliVOptDynamics_theta,
    monodAcetateFactor_apply]
  rfl

private lemma lipschitzOnWith_mul_of_bounds {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {S : Set α} {Bf Bg : ℝ} {Lf Lg : ℝ≥0}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfB : ∀ x ∈ S, |f x| ≤ Bf) (hfL : LipschitzOnWith Lf f S)
    (hgB : ∀ x ∈ S, |g x| ≤ Bg) (hgL : LipschitzOnWith Lg g S) :
    LipschitzOnWith (⟨Bf, hBf⟩ * Lg + Lf * ⟨Bg, hBg⟩) (fun x ↦ f x * g x) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hfx := hfL.dist_le_mul x hx y hy
  have hgx := hgL.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hfx hgx ⊢
  calc |f x * g x - f y * g y|
      = |f x * (g x - g y) + (f x - f y) * g y| := by ring_nf
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ Bf * ((Lg : ℝ) * dist x y) + ((Lf : ℝ) * dist x y) * Bg := by
          gcongr
          · exact hfB x hx
          · exact hgB y hy
    _ = ((⟨Bf, hBf⟩ * Lg + Lf * ⟨Bg, hBg⟩ : ℝ≥0) : ℝ) * dist x y := by
          change Bf * ((Lg : ℝ) * dist x y) + ((Lf : ℝ) * dist x y) * Bg =
            (Bf * (Lg : ℝ) + (Lf : ℝ) * Bg) * dist x y
          ring

private lemma lipschitzWith_const_mul {α : Type*} [PseudoMetricSpace α]
    (c : ℝ) {L : ℝ≥0} {f : α → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith (‖c‖₊ * L) (fun x ↦ c * f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hxy := hf.dist_le_mul x y
  rw [Real.dist_eq] at hxy ⊢
  rw [← mul_sub, abs_mul]
  calc |c| * |f x - f y| ≤ |c| * ((L : ℝ) * dist x y) := by gcongr
    _ = ((‖c‖₊ * L : ℝ≥0) : ℝ) * dist x y := by
          rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]

private lemma lipschitzOnWith_const_mul {α : Type*} [PseudoMetricSpace α]
    (c : ℝ) {L : ℝ≥0} {f : α → ℝ} {S : Set α} (hf : LipschitzOnWith L f S) :
    LipschitzOnWith (‖c‖₊ * L) (fun x ↦ c * f x) S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxy := hf.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hxy ⊢
  rw [← mul_sub, abs_mul]
  calc |c| * |f x - f y| ≤ |c| * ((L : ℝ) * dist x y) := by gcongr
    _ = ((‖c‖₊ * L : ℝ≥0) : ℝ) * dist x y := by
          rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]

private lemma lipschitzWith_piecewiseLinear (a b k maxE : ℝ) (hk : k ≠ 0) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun e : ℝ ↦ if e ≤ k then a - ((a - b) / k) * e else b - (b / (maxE - k)) * (e - k)) := by
  let s1 : ℝ := (a - b) / k
  let s2 : ℝ := b / (maxE - k)
  have heq : (fun e : ℝ ↦
      if e ≤ k then a - ((a - b) / k) * e else b - (b / (maxE - k)) * (e - k)) =
      fun e : ℝ ↦ a - s1 * min e k - s2 * max (e - k) 0 := by
    ext e
    split_ifs with h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · have hle : k ≤ e := le_of_not_ge h
      rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]
      dsimp only [s1, s2]
      field_simp [hk]
      ring
  rw [heq]
  have hmin : LipschitzWith 1 (fun e : ℝ ↦ min e k) := by
    change LipschitzWith 1 (fun e : ℝ ↦ min (id e) k)
    simpa only [max_eq_left zero_le_one] using LipschitzWith.id.min (LipschitzWith.const k)
  have hsub : LipschitzWith 1 (fun e : ℝ ↦ e - k) := by
    change LipschitzWith 1 (fun e : ℝ ↦ id e - k)
    simpa only [add_zero] using LipschitzWith.id.sub (LipschitzWith.const k)
  have hmax : LipschitzWith 1 (fun e : ℝ ↦ max (e - k) 0) := by
    simpa only [max_eq_left zero_le_one] using hsub.max (LipschitzWith.const 0)
  exact ⟨_, ((LipschitzWith.const a).sub (lipschitzWith_const_mul s1 hmin)).sub
    (lipschitzWith_const_mul s2 hmax)⟩

private lemma lipschitzWith_ecoliVOptFBABio : ∃ L : ℝ≥0, LipschitzWith L ecoliVOptFBABio := by
  rw [show ecoliVOptFBABio = fun e : ℝ ↦
      if e ≤ ecoliVOptKinkEnzyme then
        0.277 - ((0.277 - 0.0898) / ecoliVOptKinkEnzyme) * e
      else
        0.0898 - (0.0898 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) *
          (e - ecoliVOptKinkEnzyme) from funext ecoliVOptFBABio_apply]
  exact lipschitzWith_piecewiseLinear 0.277 0.0898 ecoliVOptKinkEnzyme ecoliVOptMaxEnzyme
    ecoliVOptKinkEnzyme_pos.ne'

private lemma lipschitzWith_ecoliVOptFBAAce : ∃ L : ℝ≥0, LipschitzWith L ecoliVOptFBAAce := by
  rw [show ecoliVOptFBAAce = fun e : ℝ ↦
      if e ≤ ecoliVOptKinkEnzyme then
        0.166 - ((0.166 - 0.054) / ecoliVOptKinkEnzyme) * e
      else
        0.054 - (0.054 / (ecoliVOptMaxEnzyme - ecoliVOptKinkEnzyme)) *
          (e - ecoliVOptKinkEnzyme) from funext ecoliVOptFBAAce_apply]
  exact lipschitzWith_piecewiseLinear 0.166 0.054 ecoliVOptKinkEnzyme ecoliVOptMaxEnzyme
    ecoliVOptKinkEnzyme_pos.ne'

private lemma lipschitzWith_ecoliVOptFBAIta :
    LipschitzWith (‖(66240 : ℝ)‖₊ * 1) ecoliVOptFBAIta := by
  rw [show ecoliVOptFBAIta = fun e : ℝ ↦ (66240 : ℝ) * e from funext ecoliVOptFBAIta_apply]
  exact lipschitzWith_const_mul 66240 LipschitzWith.id

private lemma continuous_ecoliVOptFBABio : Continuous ecoliVOptFBABio :=
  lipschitzWith_ecoliVOptFBABio.choose_spec.continuous

private lemma lipschitzOnWith_monodRatio (θ M : ℝ) (hθ : 0 < θ) (j : Fin 5) :
    LipschitzOnWith ⟨1 / θ, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j / (θ + x j)) (ODE.boxCube (Fin 5) 0 M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hdenx : 0 < θ + x j := by linarith [(hx j).1]
  have hdeny : 0 < θ + y j := by linarith [(hy j).1]
  have hdiff : x j / (θ + x j) - y j / (θ + y j) =
      θ * (x j - y j) / ((θ + x j) * (θ + y j)) := by field_simp [hdenx.ne', hdeny.ne']; ring
  change |x j / (θ + x j) - y j / (θ + y j)| ≤ (1 / θ) * dist x y
  rw [hdiff, abs_div, abs_mul, abs_of_pos hθ, abs_of_pos (mul_pos hdenx hdeny)]
  have hdenLb : θ ^ 2 ≤ (θ + x j) * (θ + y j) := by nlinarith [(hx j).1, (hy j).1]
  have hcoord : |x j - y j| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
  calc θ * |x j - y j| / ((θ + x j) * (θ + y j))
      ≤ θ * |x j - y j| / (θ ^ 2) := by gcongr
    _ = (1 / θ) * |x j - y j| := by field_simp [hθ.ne']
    _ ≤ (1 / θ) * dist x y := by gcongr

private lemma lipschitzOnWith_aceInhib (θ7 M : ℝ) (hθ7 : 0 < θ7) :
    LipschitzOnWith ⟨1 / θ7, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ θ7 / (θ7 + x 2)) (ODE.boxCube (Fin 5) 0 M) := by
  refine (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
  have h := (lipschitzOnWith_monodRatio θ7 M hθ7 2).dist_le_mul x hx y hy
  have hdenx : θ7 + x 2 ≠ 0 := by linarith [(hx 2).1]
  have hdeny : θ7 + y 2 ≠ 0 := by linarith [(hy 2).1]
  rw [Real.dist_eq] at h ⊢
  rw [show θ7 / (θ7 + x 2) - θ7 / (θ7 + y 2) =
      -(x 2 / (θ7 + x 2) - y 2 / (θ7 + y 2)) from by field_simp; ring, abs_neg]
  exact h

private lemma norm_euclideanSpace_fin5_le_sum (v : EuclideanSpace ℝ (Fin 5)) :
    ‖v‖ ≤ ∑ i : Fin 5, |v i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin 5, |v i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg (v i))
  exact (sq_le_sq₀ (norm_nonneg v) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))).mp hsq

private lemma lipschitzOnWith_biomassFlux {S : Set (EuclideanSpace ℝ (Fin 5))}
    {M Bh : ℝ} (hM : 0 ≤ M) (hBh : 0 ≤ Bh)
    {x3 x4 h : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hx3B : ∀ x ∈ S, |x3 x| ≤ M) (hx3L : LipschitzOnWith 1 x3 S)
    (hx4B : ∀ x ∈ S, |x4 x| ≤ M) (hx4L : LipschitzOnWith 1 x4 S)
    (hhB : ∀ x ∈ S, |h x| ≤ Bh) {Lh : ℝ≥0} (hhL : LipschitzOnWith Lh h S)
    {f : ℝ → ℝ} {Lf : ℝ≥0} (hfW : LipschitzWith Lf f) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ x3 x * (f (x4 x) * h x)) S := by
  have hfL : LipschitzOnWith (Lf * 1) (fun x ↦ f (x4 x)) S :=
    hfW.lipschitzOnWith.comp hx4L (Set.mapsTo_univ _ _)
  have hfB : ∀ x ∈ S, |f (x4 x)| ≤ |f 0| + (Lf : ℝ) * M := fun x hx ↦ by
    have hd := hfW.dist_le_mul (x4 x) 0
    rw [Real.dist_eq, Real.dist_eq] at hd
    simp only [sub_zero] at hd
    calc |f (x4 x)| = |f (x4 x) - f 0 + f 0| := by ring_nf
      _ ≤ |f (x4 x) - f 0| + |f 0| := abs_add_le _ _
      _ ≤ (Lf : ℝ) * |x4 x| + |f 0| := by gcongr
      _ ≤ (Lf : ℝ) * M + |f 0| := by gcongr; exact hx4B x hx
      _ = |f 0| + (Lf : ℝ) * M := add_comm _ _
  have hfhL := lipschitzOnWith_mul_of_bounds (by positivity) hBh hfB hfL hhB hhL
  have hfhB : ∀ x ∈ S, |f (x4 x) * h x| ≤ (|f 0| + (Lf : ℝ) * M) * Bh := fun x hx ↦ by
    rw [abs_mul]; exact mul_le_mul (hfB x hx) (hhB x hx) (abs_nonneg _) (by positivity)
  exact ⟨_, lipschitzOnWith_mul_of_bounds hM (by positivity) hx3B hx3L hfhB hfhL⟩

private lemma sum_univ_five_vecCons_abs_sub (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ) :
    ∑ i : Fin 5, |(![a0, a1, a2, a3, a4] - ![b0, b1, b2, b3, b4] : Fin 5 → ℝ) i| =
      |a0 - b0| + |a1 - b1| + |a2 - b2| + |a3 - b3| + |a4 - b4| := by
  rw [Fin.sum_univ_five]
  rfl

private lemma lipschitzOnWith_ecoliVOptVectorField (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ≥0, ∀ u : ℝ,
      LipschitzOnWith L (ecoliVOptVectorField spec hScale u) (ODE.boxCube (Fin 5) 0 M) := by
  let S : Set (EuclideanSpace ℝ (Fin 5)) := ODE.boxCube (Fin 5) 0 M
  have hCoordLip : ∀ j : Fin 5, LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) S :=
    fun j ↦ (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      simpa only [NNReal.coe_one, one_mul, Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (x - y) j).lipschitzOnWith
  have hCoordBnd : ∀ (j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)), x ∈ S → |x j| ≤ M :=
    fun j x hx ↦ (abs_of_nonneg (hx j).1).trans_le (hx j).2
  have hGlcB : ∀ x ∈ S, |x 0 / (spec.theta6 + x 0)| ≤ 1 := fun x hx ↦ by
    have hx0 : 0 ≤ x 0 := (hx 0).1
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hAceB : ∀ x ∈ S, |spec.theta7 / (spec.theta7 + x 2)| ≤ 1 := fun x hx ↦ by
    have hx2 : 0 ≤ x 2 := (hx 2).1
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hMonodL := lipschitzOnWith_mul_of_bounds zero_le_one zero_le_one
    hGlcB (lipschitzOnWith_monodRatio spec.theta6 M hθ6 0)
    hAceB (lipschitzOnWith_aceInhib spec.theta7 M hθ7)
  have hMonodB : ∀ x ∈ S, |monodAcetateFactor spec (x 0) (x 2)| ≤ 1 := fun x hx ↦ by
    rw [monodAcetateFactor_apply, abs_mul]
    exact (mul_le_mul (hGlcB x hx) (hAceB x hx) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hHL := lipschitzOnWith_const_mul hScale hMonodL
  have hHB : ∀ x ∈ S, |hScale * monodAcetateFactor spec (x 0) (x 2)| ≤ |hScale| := fun x hx ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hMonodB x hx)
  obtain ⟨LBio, hBioW⟩ := lipschitzWith_ecoliVOptFBABio
  obtain ⟨LAce, hAceW⟩ := lipschitzWith_ecoliVOptFBAAce
  have hBio3 : ∀ {f : ℝ → ℝ} {Lf : ℝ≥0}, LipschitzWith Lf f →
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fun x : EuclideanSpace ℝ (Fin 5) ↦
          x 3 * (f (x 4) * (hScale * monodAcetateFactor spec (x 0) (x 2)))) S :=
    fun hfW ↦ lipschitzOnWith_biomassFlux hM (abs_nonneg hScale)
      (hCoordBnd 3) (hCoordLip 3) (hCoordBnd 4) (hCoordLip 4) hHB hHL hfW
  rcases hBio3 (LipschitzWith.const (-ecoliVOptGlcFlux)) with ⟨L0, h0L⟩
  rcases hBio3 lipschitzWith_ecoliVOptFBAIta with ⟨L1, h1L⟩
  rcases hBio3 hAceW with ⟨L2, h2L⟩
  rcases hBio3 hBioW with ⟨L3, h3L⟩
  rcases lipschitzOnWith_biomassFlux hM (abs_nonneg hScale)
    (hCoordBnd 4) (hCoordLip 4) (hCoordBnd 4) (hCoordLip 4) hHB hHL hBioW with ⟨L4, h4L⟩
  have hDegL := lipschitzOnWith_const_mul (firstOrderDegradation spec) (hCoordLip 4)
  refine ⟨L0 + L1 + L2 + L3 + (L4 + ‖firstOrderDegradation spec‖₊ * 1),
    fun u ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_euclideanSpace_fin5_le_sum _).trans ?_
  change ∑ i : Fin 5, |(![_, _, _, _, _] - ![_, _, _, _, _] : Fin 5 → ℝ) i| ≤ _
  rw [sum_univ_five_vecCons_abs_sub]
  have d0 := h0L.dist_le_mul x hx y hy
  have d1 := h1L.dist_le_mul x hx y hy
  have d2 := h2L.dist_le_mul x hx y hy
  have d3 := h3L.dist_le_mul x hx y hy
  have d4 := (h4L.add hDegL).dist_le_mul x hx y hy
  rw [Real.dist_eq] at d0 d1 d2 d3 d4
  rw [show |x 4 * (ecoliVOptFBABio (x 4) * (hScale * monodAcetateFactor spec (x 0) (x 2))) +
        firstOrderDegradation spec * x 4 -
      (y 4 * (ecoliVOptFBABio (y 4) * (hScale * monodAcetateFactor spec (y 0) (y 2))) +
        firstOrderDegradation spec * y 4)| =
      |(hillActivation spec u -
        (ecoliVOptFBABio (x 4) * (hScale * monodAcetateFactor spec (x 0) (x 2)) +
          firstOrderDegradation spec) * x 4) -
      (hillActivation spec u -
        (ecoliVOptFBABio (y 4) * (hScale * monodAcetateFactor spec (y 0) (y 2)) +
          firstOrderDegradation spec) * y 4)|
    from by rw [← abs_neg]; congr 1; ring] at d4
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs] at d4 ⊢
  linarith

private lemma continuousOn_hillActivation_comp (spec : OptogeneticStrainSpec)
    (hθ3 : 0 < spec.theta3) (hθ4 : 0 < spec.theta4)
    {s : Set ℝ} {u : ℝ → ℝ} (huCont : ContinuousOn u s) (huNonneg : ∀ t ∈ s, 0 ≤ u t) :
    ContinuousOn (fun t ↦ hillActivation spec (u t)) s := by
  rw [show (fun t ↦ hillActivation spec (u t)) = fun t ↦
      spec.theta1 +
        spec.theta2 * (u t ^ spec.theta3 / (spec.theta4 ^ spec.theta3 + u t ^ spec.theta3))
    from funext fun t ↦ hillActivation_apply spec (u t)]
  have hpow : ContinuousOn (fun t ↦ u t ^ spec.theta3) s :=
    huCont.rpow_const fun _ _ ↦ Or.inr hθ3.le
  have hθ4Pos : 0 < spec.theta4 ^ spec.theta3 := Real.rpow_pos_of_pos hθ4 spec.theta3
  have hden : ∀ t ∈ s, spec.theta4 ^ spec.theta3 + u t ^ spec.theta3 ≠ 0 := fun t ht ↦ by
    have huPow : 0 ≤ u t ^ spec.theta3 := Real.rpow_nonneg (huNonneg t ht) spec.theta3
    linarith
  exact continuousOn_const.add
    (continuousOn_const.mul (hpow.div (continuousOn_const.add hpow) hden))

private lemma ecoliVOptVectorField_inward (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hθ1 : 0 ≤ spec.theta1) (hθ2 : 0 ≤ spec.theta2) (hθ4 : 0 < spec.theta4)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) (hhScale : 0 ≤ hScale)
    {u : ℝ} (hu : 0 ≤ u) {M : ℝ} (hM : 0 ≤ M) (hMmax : M ≤ ecoliVOptMaxEnzyme)
    {y : EuclideanSpace ℝ (Fin 5)} {i : Fin 5} (hyi : y i = 0) :
    0 ≤ ecoliVOptVectorField spec hScale u (ODE.clampCube hM y) i := by
  set y' : EuclideanSpace ℝ (Fin 5) := ODE.clampCube hM y
  have hy'Mem : y' ∈ ODE.boxCube (Fin 5) 0 M := ODE.clampCube_mem_boxCube hM y
  have hy'i : y' i = 0 := ODE.clampCube_apply_eq_left_of_le hM (hyi ▸ le_rfl)
  have hhNonneg : 0 ≤ hScale * monodAcetateFactor spec (y' 0) (y' 2) :=
    mul_nonneg hhScale (monodAcetateFactor_nonneg spec hθ6 hθ7 (hy'Mem 0).1 (hy'Mem 2).1)
  have hy'4Icc : y' 4 ∈ Set.Icc 0 ecoliVOptMaxEnzyme :=
    ⟨(hy'Mem 4).1, (hy'Mem 4).2.trans hMmax⟩
  rw [ecoliVOptVectorField_apply]
  fin_cases i
  · have hy'0 : y' 0 = 0 := hy'i
    change 0 ≤ y' 3 * (-ecoliVOptGlcFlux * (hScale * monodAcetateFactor spec (y' 0) (y' 2)))
    rw [hy'0, monodAcetateFactor_apply, zero_div, zero_mul, mul_zero, mul_zero, mul_zero]
  · exact mul_nonneg (hy'Mem 3).1 (mul_nonneg (ecoliVOptFBAIta_nonneg hy'4Icc) hhNonneg)
  · exact mul_nonneg (hy'Mem 3).1 (mul_nonneg (ecoliVOptFBAAce_nonneg hy'4Icc) hhNonneg)
  · have hy'3 : y' 3 = 0 := hy'i
    change 0 ≤ y' 3 * (ecoliVOptFBABio (y' 4) * (hScale * monodAcetateFactor spec (y' 0) (y' 2)))
    rw [hy'3, zero_mul]
  · have hy'4 : y' 4 = 0 := hy'i
    change 0 ≤ hillActivation spec u -
      (ecoliVOptFBABio (y' 4) * (hScale * monodAcetateFactor spec (y' 0) (y' 2)) +
        firstOrderDegradation spec) * y' 4
    rw [hy'4, mul_zero, sub_zero]
    exact hillActivation_nonneg spec hθ1 hθ2 hθ4 hu

/-- Global existence, uniqueness, and forward invariance of the nonnegative orthant on `[t_0, t_f]`
for the cube-clamped 5-state *E. coli* vOpt hybrid ODE under any continuous nonnegative light
profile `u : ℝ → ℝ` and box bound `M > 0`. -/
theorem ecoliVOpt_existsUnique_clamped_sol_on_Icc (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hθ1 : 0 ≤ spec.theta1) (hθ2 : 0 ≤ spec.theta2) (hθ3 : 0 < spec.theta3)
    (hθ4 : 0 < spec.theta4) (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    (hhScale : 0 ≤ hScale) {t0 tf : ℝ} (htf : t0 ≤ tf)
    {u : ℝ → ℝ} (huCont : ContinuousOn u (Set.Icc t0 tf))
    (huNonneg : ∀ t ∈ Set.Icc t0 tf, 0 ≤ u t)
    {M : ℝ} (hM : 0 < M) (x₀ : EuclideanSpace ℝ (Fin 5)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ContinuousOn x (Set.Icc t0 tf) ∧
      x t0 = x₀ ∧
      (∀ t ∈ Set.Icc t0 tf,
        HasDerivWithinAt x
          (ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM.le (x t)))
          (Set.Icc t0 tf) t) ∧
      (∀ t ∈ Set.Ioo t0 tf,
        HasDerivAt x
          (ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM.le (x t))) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ContinuousOn y (Set.Icc t0 tf) → y t0 = x₀ →
        (∀ t ∈ Set.Ioo t0 tf,
          HasDerivAt y
            (ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM.le (y t))) t) →
        Set.EqOn y x (Set.Icc t0 tf)) ∧
      (x₀ ∈ ODE.boxCube (Fin 5) 0 M → M ≤ ecoliVOptMaxEnzyme →
        ∀ t ∈ Set.Icc t0 tf, x t ∈ ODE.nonnegOrthant (Fin 5)) := by
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun t x ↦ ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM.le x)
  obtain ⟨L, hLipOn⟩ := lipschitzOnWith_ecoliVOptVectorField spec hScale hθ6 hθ7 hM.le
  have hvLip : ∀ t ∈ Set.Icc t0 tf, LipschitzWith (L * 1) (vClamp t) := fun t _ ↦
    lipschitzOnWith_univ.mp
      ((hLipOn (u t)).comp (ODE.lipschitzWith_one_clampCube hM.le).lipschitzOnWith
        fun x _ ↦ ODE.clampCube_mem_boxCube hM.le x)
  have hvCont : ∀ x, ContinuousOn (fun t ↦ vClamp t x) (Set.Icc t0 tf) := by
    intro x
    let y : EuclideanSpace ℝ (Fin 5) := ODE.clampCube hM.le x
    let h : ℝ := hScale * monodAcetateFactor spec (y 0) (y 2)
    have hHill := continuousOn_hillActivation_comp spec hθ3 hθ4 huCont huNonneg
    have hpi : ContinuousOn
        (fun t ↦ (![y 3 * (-ecoliVOptGlcFlux * h),
          y 3 * (ecoliVOptFBAIta (y 4) * h),
          y 3 * (ecoliVOptFBAAce (y 4) * h),
          y 3 * (ecoliVOptFBABio (y 4) * h),
          hillActivation spec (u t) -
            (ecoliVOptFBABio (y 4) * h + firstOrderDegradation spec) * y 4] : Fin 5 → ℝ))
        (Set.Icc t0 tf) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i <;> dsimp only <;>
        first | exact continuousOn_const | exact hHill.sub continuousOn_const
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn
      hpi
  obtain ⟨x, hxCont, hx0, hxDerivIcc, hxDerivIoo, _, hxUniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz htf hvCont hvLip x₀
  refine ⟨x, hxCont, hx0, hxDerivIcc, hxDerivIoo, hxUniq, fun hx0Box hMmax ↦ ?_⟩
  refine ODE.mem_nonnegOrthant_of_inward (L := (L * 1 : ℝ≥0)) hxCont hxDerivIoo
    (fun i ↦ hx0 ▸ (hx0Box i).1)
    (fun t ht y z ↦ (hvLip t (Set.Ioo_subset_Icc_self ht)).norm_sub_le y z)
    (fun t ht y _ i hyi ↦ ?_)
  exact ecoliVOptVectorField_inward spec hScale hθ1 hθ2 hθ4 hθ6 hθ7 hhScale
    (huNonneg t (Set.Ioo_subset_Icc_self ht)) hM.le hMmax hyi

/-- Whenever a cube-clamped 5-state trajectory `x` remains in `ODE.boxCube (Fin 5) 0 M` on
`[t_0, t_f]`, its extracellular coordinates `z = (x_0, x_1, x_2, x_3)` and intracellular enzyme
coordinate `e = (x_4)` form a valid `IsProkaryoticTrajectory` of `ecoliVOptDynamics spec hScale`.
-/
theorem ecoliVOpt_clamped_sol_isProkaryoticTrajectory (spec : OptogeneticStrainSpec) (hScale : ℝ)
    {t0 tf M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hxCont : ContinuousOn x (Set.Icc t0 tf))
    (hxDeriv : ∀ t ∈ Set.Icc t0 tf,
      HasDerivWithinAt x
        (ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM (x t)))
        (Set.Icc t0 tf) t)
    (hxBox : ∀ t ∈ Set.Icc t0 tf, x t ∈ ODE.boxCube (Fin 5) 0 M) :
    let z : ℝ → Fin 4 → ℝ := fun t ↦ ![x t 0, x t 1, x t 2, x t 3]
    let e : ℝ → Fin 1 → ℝ := fun t ↦ ![x t 4]
    IsProkaryoticTrajectory (ecoliVOptDynamics spec hScale) (fun t _ ↦ u t)
      t0 tf (z t0) (e t0) z e := by
  intro z e
  rw [isProkaryoticTrajectory_iff]
  let eEquiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)
  have hxPiCont : ContinuousOn (fun s ↦ (x s : Fin 5 → ℝ)) (Set.Icc t0 tf) :=
    eEquiv.continuous.comp_continuousOn hxCont
  have hxPiDeriv : ∀ t ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ (x s : Fin 5 → ℝ))
        (ecoliVOptVectorField spec hScale (u t) (ODE.clampCube hM (x t)) : Fin 5 → ℝ)
        (Set.Icc t0 tf) t :=
    fun t ht ↦ eEquiv.hasFDerivAt.comp_hasDerivWithinAt t (hxDeriv t ht)
  refine ⟨continuousOn_pi.mpr fun i ↦ by fin_cases i <;> exact (continuousOn_pi.mp hxPiCont) _,
    continuousOn_pi.mpr fun i ↦ by fin_cases i; exact (continuousOn_pi.mp hxPiCont) 4,
    rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hasDerivWithinAt_pi]
    intro i
    have hvec : ∀ j : Fin 4, (ecoliVOptDynamics spec hScale).zRhs (z t) (e t) j =
        (ecoliVOptVectorField spec hScale (u t) (x t)) j.castSucc := fun j ↦ by
      fin_cases j <;> dsimp only <;>
        simp [ProkaryoticDynamics.zRhs_apply, ecoliVOptDynamics_biomassIdx,
          ecoliVOptExchangeFlux_apply, z, e]
    rw [hvec i]
    have hcoord := (hasDerivWithinAt_pi.mp (hxPiDeriv t ht)) i.castSucc
    rw [ODE.clampCube_eq_self hM (hxBox t ht)] at hcoord
    fin_cases i <;> exact hcoord
  · rw [hasDerivWithinAt_pi]
    intro i
    have hevec : (ecoliVOptDynamics spec hScale).eRhs (z t) (e t) (fun _ ↦ u t) i =
        (ecoliVOptVectorField spec hScale (u t) (x t)) 4 := by
      fin_cases i
      change hillActivation spec (u t) -
          (ecoliVOptExchangeFlux (x t 4) 3 *
            (hScale * monodAcetateFactor spec (x t 0) (x t 2)) +
            firstOrderDegradation spec) * x t 4 =
        hillActivation spec (u t) -
          (ecoliVOptFBABio (x t 4) * (hScale * monodAcetateFactor spec (x t 0) (x t 2)) +
            firstOrderDegradation spec) * x t 4
      simp [ecoliVOptExchangeFlux_apply]
    rw [hevec]
    have hcoord := (hasDerivWithinAt_pi.mp (hxPiDeriv t ht)) 4
    rw [ODE.clampCube_eq_self hM (hxBox t ht)] at hcoord
    fin_cases i
    exact hcoord

private lemma continuousOn_monodAcetateFactor (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {a b : ℝ} {z : ℝ → Fin 4 → ℝ}
    (hzCont : ContinuousOn z (Set.Icc a b))
    (hzNonneg : ∀ t ∈ Set.Icc a b, 0 ≤ z t 0 ∧ 0 ≤ z t 2) :
    ContinuousOn (fun t ↦ monodAcetateFactor spec (z t 0) (z t 2)) (Set.Icc a b) := by
  have hz0 := (continuousOn_pi.mp hzCont) 0
  have hz2 := (continuousOn_pi.mp hzCont) 2
  rw [show (fun t ↦ monodAcetateFactor spec (z t 0) (z t 2)) =
      fun t ↦ (z t 0 / (spec.theta6 + z t 0)) * (spec.theta7 / (spec.theta7 + z t 2))
    from funext fun t ↦ monodAcetateFactor_apply spec (z t 0) (z t 2)]
  exact (hz0.div (continuousOn_const.add hz0)
      fun t ht ↦ by change spec.theta6 + z t 0 ≠ 0; linarith [(hzNonneg t ht).1]).mul
    (continuousOn_const.div (continuousOn_const.add hz2)
      fun t ht ↦ by change spec.theta7 + z t 2 ≠ 0; linarith [(hzNonneg t ht).2])

private lemma continuousOn_ecoliVOpt_growthRate (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7) {a b : ℝ}
    {z : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 1 → ℝ}
    (hzCont : ContinuousOn z (Set.Icc a b)) (heCont : ContinuousOn e (Set.Icc a b))
    (hzNonneg : ∀ t ∈ Set.Icc a b, 0 ≤ z t 0 ∧ 0 ≤ z t 2) :
    ContinuousOn (fun t ↦ (ecoliVOptDynamics spec hScale).growthRate (z t) (e t))
      (Set.Icc a b) := by
  have hbio := continuous_ecoliVOptFBABio.comp_continuousOn ((continuousOn_pi.mp heCont) 0)
  have hmonod := continuousOn_monodAcetateFactor spec hθ6 hθ7 hzCont hzNonneg
  rw [show (fun t ↦ (ecoliVOptDynamics spec hScale).growthRate (z t) (e t)) =
      fun t ↦ ecoliVOptFBABio (e t 0) * (hScale * monodAcetateFactor spec (z t 0) (z t 2))
    from funext fun t ↦ by
      rw [ProkaryoticDynamics.growthRate_apply, ecoliVOptDynamics_biomassIdx,
        ecoliVOptDynamics_qz_eq_exchange_mul_monodAcetate, ecoliVOptExchangeFlux_apply]; rfl]
  exact hbio.mul (continuousOn_const.mul hmonod)

private lemma continuousOn_ecoliVOpt_de (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (a b : ℝ) (e : ℝ → Fin 1 → ℝ) :
    ContinuousOn
      (fun t ↦ (ecoliVOptDynamics spec hScale).de (e t) (ecoliVOptDynamics spec hScale).theta 0)
      (Set.Icc a b) := by
  rw [show (fun t ↦ (ecoliVOptDynamics spec hScale).de (e t)
      (ecoliVOptDynamics spec hScale).theta 0) = fun _ ↦ spec.theta5
    from funext fun _ ↦ by rw [ecoliVOptDynamics_de, ecoliVOptDynamics_theta]; rfl]
  exact continuousOn_const

/-- **Stage 1 (uninduced growth phase) in two-stage batch fermentation**: when light input is off
(`u(t) = 0`) on `[t_0, t_1]` (`t_0 ≤ t_1`) and `e(t_0) = 0`, intracellular enzyme stays
identically zero and itaconate synthesis vanishes both at the switching time `t_1` and across
`[t_0, t_1]`, biomass follows `b(t) = b(t_0) · exp(∫_{t_0}^t 0.277 · h(z_{glc}(τ), z_{ace}(τ)) dτ)`,
and biomass increases strictly exponentially whenever `b(t_0) > 0` and `z_{glc} > 0`. -/
theorem ecoliVOpt_stage1_uninduced_growth (spec : OptogeneticStrainSpec)
    (hθ1 : spec.theta1 = 0) (hθ3 : 0 < spec.theta3) (hθ4 : 0 < spec.theta4)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {t0 t1 : ℝ} (ht01 : t0 ≤ t1)
    {u : ℝ → Fin 1 → ℝ} {z0 : Fin 4 → ℝ} {e0 : Fin 1 → ℝ}
    {z : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 1 → ℝ}
    (htraj : IsProkaryoticTrajectory (ecoliVOptDynamics spec 1) u t0 t1 z0 e0 z e)
    (hu0 : ∀ t ∈ Set.Icc t0 t1, u t 0 = 0)
    (he0 : e t0 0 = 0)
    (hzNonneg : ∀ t ∈ Set.Icc t0 t1, 0 ≤ z t 0 ∧ 0 ≤ z t 2) :
    (e t1 0 = 0 ∧ ecoliVOptFBAIta (e t1 0) = 0) ∧
    (∀ t ∈ Set.Icc t0 t1, e t 0 = 0) ∧
    (∀ t ∈ Set.Icc t0 t1, ecoliVOptFBAIta (e t 0) = 0) ∧
    (∀ t ∈ Set.Icc t0 t1,
      z t 3 = z t0 3 *
        Real.exp (∫ τ in t0..t, 0.277 * monodAcetateFactor spec (z τ 0) (z τ 2))) ∧
    (0 < z t0 3 → (∀ τ ∈ Set.Icc t0 t1, 0 < z τ 0) →
      StrictMonoOn (fun t ↦ z t 3) (Set.Icc t0 t1)) := by
  rcases (isProkaryoticTrajectory_iff _ _ _ _ _ _ _ _).mp htraj with
    ⟨hzCont, heCont, hz0Eq, he0Eq, _, _⟩
  have hμ := continuousOn_ecoliVOpt_growthRate spec 1 hθ6 hθ7 hzCont heCont hzNonneg
  have hde := continuousOn_ecoliVOpt_de spec 1 t0 t1 e
  have hqepZero : ∀ t ∈ Set.Icc t0 t1,
      (ecoliVOptDynamics spec 1).qep (u t) (ecoliVOptDynamics spec 1).theta 0 = 0 := fun t ht ↦ by
    have hq : (ecoliVOptDynamics spec 1).qep (u t) (ecoliVOptDynamics spec 1).theta 0 =
        hillActivation spec (u t 0) := by
      rw [ecoliVOptDynamics_qep, ecoliVOptDynamics_theta, ecoliVOptDynamics_theta,
        ecoliVOptDynamics_theta, ecoliVOptDynamics_theta, hillActivation_apply]; rfl
    rw [hq, hu0 t ht, hillActivation_zero spec hθ3 hθ4, hθ1]
  have hqep : ContinuousOn
      (fun t ↦ (ecoliVOptDynamics spec 1).qep (u t) (ecoliVOptDynamics spec 1).theta 0)
      (Set.Icc t0 t1) := continuousOn_const.congr fun t ht ↦ hqepZero t ht
  have heZero : ∀ t ∈ Set.Icc t0 t1, e t 0 = 0 := fun t ht ↦ by
    have hvoc := prokaryotic_enzyme_variation_of_constants (ecoliVOptDynamics spec 1)
      u t0 t1 z0 e0 z e htraj 0 hμ hde hqep ht
    have he0Val : e0 0 = 0 := by have h0 := congrFun he0Eq 0; linarith
    have hint : (∫ s in t0..t,
        Real.exp (∫ τ in t0..s,
          (ecoliVOptDynamics spec 1).growthRate (z τ) (e τ) +
            (ecoliVOptDynamics spec 1).de (e τ) (ecoliVOptDynamics spec 1).theta 0) *
          (ecoliVOptDynamics spec 1).qep (u s) (ecoliVOptDynamics spec 1).theta 0) = 0 := by
      rw [show (∫ s in t0..t,
          Real.exp (∫ τ in t0..s,
            (ecoliVOptDynamics spec 1).growthRate (z τ) (e τ) +
              (ecoliVOptDynamics spec 1).de (e τ) (ecoliVOptDynamics spec 1).theta 0) *
            (ecoliVOptDynamics spec 1).qep (u s) (ecoliVOptDynamics spec 1).theta 0) =
          ∫ _ in t0..t, (0 : ℝ) from intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le ht.1] at hs
            rw [hqepZero s ⟨hs.1, hs.2.trans ht.2⟩, mul_zero],
        intervalIntegral.integral_zero]
    rw [he0Val, hint, add_zero, mul_eq_zero] at hvoc
    exact hvoc.resolve_left (Real.exp_ne_zero _)
  have hbExp : ∀ t ∈ Set.Icc t0 t1,
      z t 3 = z t0 3 *
        Real.exp (∫ τ in t0..t, 0.277 * monodAcetateFactor spec (z τ 0) (z τ 2)) := fun t ht ↦ by
    have hbio := prokaryotic_biomass_eq_exp (ecoliVOptDynamics spec 1)
      u t0 t1 z0 e0 z e htraj hμ ht
    have hint : (∫ τ in t0..t, (ecoliVOptDynamics spec 1).growthRate (z τ) (e τ)) =
        ∫ τ in t0..t, 0.277 * monodAcetateFactor spec (z τ 0) (z τ 2) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht.1] at hτ
        rw [ProkaryoticDynamics.growthRate_apply, ecoliVOptDynamics_biomassIdx,
          ecoliVOptDynamics_qz_eq_exchange_mul_monodAcetate, ecoliVOptExchangeFlux_apply]
        change ecoliVOptFBABio (e τ 0) * (1 * monodAcetateFactor spec (z τ 0) (z τ 2)) = _
        rw [heZero τ ⟨hτ.1, hτ.2.trans ht.2⟩, ecoliVOptFBABio_zero, one_mul]
    rw [ecoliVOptDynamics_biomassIdx, (congrFun hz0Eq 3).symm, hint, mul_comm] at hbio
    exact hbio
  have ht1Mem : t1 ∈ Set.Icc t0 t1 := Set.right_mem_Icc.mpr ht01
  refine ⟨⟨heZero t1 ht1Mem, by rw [heZero t1 ht1Mem, ecoliVOptFBAIta_zero]⟩,
    heZero, fun t ht ↦ by rw [heZero t ht, ecoliVOptFBAIta_zero], hbExp,
    fun hb0 hzPos ta hta tb htb hlt ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ 0.277 * monodAcetateFactor spec (z τ 0) (z τ 2)
  have hgCont : ContinuousOn g (Set.Icc t0 t1) :=
    continuousOn_const.mul (continuousOn_monodAcetateFactor spec hθ6 hθ7 hzCont hzNonneg)
  have hi1 : IntervalIntegrable g volume t0 ta :=
    (hgCont.mono (Set.Icc_subset_Icc_right hta.2)).intervalIntegrable_of_Icc hta.1
  have hi2 : IntervalIntegrable g volume ta tb :=
    (hgCont.mono (Set.Icc_subset_Icc hta.1 htb.2)).intervalIntegrable_of_Icc hlt.le
  have hadd := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hposInt : 0 < ∫ τ in ta..tb, g τ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi2 (fun τ hτ ↦ ?_) hlt
    have hτMem : τ ∈ Set.Icc t0 t1 := ⟨hta.1.trans hτ.1.le, hτ.2.le.trans htb.2⟩
    exact mul_pos (by norm_num)
      ((monodAcetateFactor_pos_iff spec hθ6 hθ7 (hzNonneg τ hτMem).1 (hzNonneg τ hτMem).2).mpr
        (hzPos τ hτMem))
  have hltInt : (∫ τ in t0..ta, g τ) < ∫ τ in t0..tb, g τ := by linarith
  dsimp only
  rw [hbExp ta hta, hbExp tb htb]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hltInt) hb0

/-- **Stage 2 (induced production phase) in two-stage batch fermentation**: when light input is
strictly positive (`u(t) > 0`) on `[t_1, t_f]` (`t_1 < t_f`), `e(t_1) ≥ 0`, and `θ_2 > 0`, both
intracellular enzyme `e(t)` and itaconate exchange flux `v_{ita}(e(t))` are strictly positive at the
harvest time `t_f` and throughout `(t_1, t_f]`. -/
theorem ecoliVOpt_stage2_induced_production (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hθ1 : 0 ≤ spec.theta1) (hθ2 : 0 < spec.theta2) (hθ3 : 0 < spec.theta3)
    (hθ4 : 0 < spec.theta4) (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {t1 tf : ℝ} (ht1f : t1 < tf)
    {u : ℝ → Fin 1 → ℝ} {z1 : Fin 4 → ℝ} {e1 : Fin 1 → ℝ}
    {z : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 1 → ℝ}
    (htraj : IsProkaryoticTrajectory (ecoliVOptDynamics spec hScale) u t1 tf z1 e1 z e)
    (huCont : ContinuousOn (fun t ↦ u t 0) (Set.Icc t1 tf))
    (huPos : ∀ t ∈ Set.Icc t1 tf, 0 < u t 0)
    (he1 : 0 ≤ e t1 0)
    (hzNonneg : ∀ t ∈ Set.Icc t1 tf, 0 ≤ z t 0 ∧ 0 ≤ z t 2) :
    (0 < e tf 0 ∧ 0 < ecoliVOptFBAIta (e tf 0)) ∧
    ∀ t ∈ Set.Ioc t1 tf, 0 < e t 0 ∧ 0 < ecoliVOptFBAIta (e t 0) := by
  rcases (isProkaryoticTrajectory_iff _ _ _ _ _ _ _ _).mp htraj with
    ⟨hzCont, heCont, _, he1Eq, _, _⟩
  have hμ := continuousOn_ecoliVOpt_growthRate spec hScale hθ6 hθ7 hzCont heCont hzNonneg
  have hde := continuousOn_ecoliVOpt_de spec hScale t1 tf e
  have hqepEq : ∀ t, (ecoliVOptDynamics spec hScale).qep (u t)
      (ecoliVOptDynamics spec hScale).theta 0 = hillActivation spec (u t 0) := fun t ↦ by
    rw [ecoliVOptDynamics_qep, ecoliVOptDynamics_theta, ecoliVOptDynamics_theta,
      ecoliVOptDynamics_theta, ecoliVOptDynamics_theta, hillActivation_apply]; rfl
  have hqep : ContinuousOn
      (fun t ↦ (ecoliVOptDynamics spec hScale).qep (u t)
        (ecoliVOptDynamics spec hScale).theta 0) (Set.Icc t1 tf) := by
    simp_rw [hqepEq]
    exact continuousOn_hillActivation_comp spec hθ3 hθ4 huCont fun t ht ↦ (huPos t ht).le
  have he1Val : 0 ≤ e1 0 := by have h0 := congrFun he1Eq 0; linarith
  have hIoc : ∀ t ∈ Set.Ioc t1 tf, 0 < e t 0 ∧ 0 < ecoliVOptFBAIta (e t 0) := by
    intro t ht
    have htIcc : t ∈ Set.Icc t1 tf := ⟨ht.1.le, ht.2⟩
    have hePos : 0 < e t 0 := by
      refine prokaryotic_enzyme_pos_of_pos_prod (ecoliVOptDynamics spec hScale)
        u t1 tf z1 e1 z e htraj 0 hμ hde hqep he1Val htIcc ht.1 ?_ ?_
      · intro s hs; rw [hqepEq]
        exact hillActivation_nonneg spec hθ1 hθ2.le hθ4 (huPos s ⟨hs.1, hs.2.trans ht.2⟩).le
      · refine ⟨t, ⟨ht.1.le, le_rfl⟩, ?_⟩
        rw [hqepEq, hillActivation_apply]
        have huPow := Real.rpow_pos_of_pos (huPos t htIcc) spec.theta3
        have hθ4Pow := Real.rpow_pos_of_pos hθ4 spec.theta3
        positivity
    exact ⟨hePos, by rw [ecoliVOptFBAIta_apply]; exact mul_pos (by norm_num) hePos⟩
  exact ⟨hIoc tf (Set.right_mem_Ioc.mpr ht1f), hIoc⟩

/-- Four percent parametric plant–model mismatch (`ecoliVOptModifiedH = 1.04 · h`):
for `θ_6 > 0`, `θ_7 > 0`, `z_{glc} > 0`, and `z_{ace} ≥ 0`, the modified modulation factor
strictly exceeds the nominal factor (`h < 1.04 · h`) with exact relative excess `0.04 · h`,
and scales the hybrid process exchange rates `(ecoliVOptDynamics spec 1.04).qz` by `1.04`. -/
theorem ecoliVOpt_modifiedModel_mismatch (spec : OptogeneticStrainSpec)
    (hθ6 : 0 < spec.theta6) (hθ7 : 0 < spec.theta7)
    {zglc zace : ℝ} (hzglc : 0 < zglc) (hzace : 0 ≤ zace) :
    monodAcetateFactor spec zglc zace < ecoliVOptModifiedH spec zglc zace ∧
    ecoliVOptModifiedH spec zglc zace - monodAcetateFactor spec zglc zace =
      0.04 * monodAcetateFactor spec zglc zace ∧
    ∀ (z : Fin 4 → ℝ) (e : Fin 1 → ℝ) (bigTheta : Fin 1 → ℝ) (i : Fin 4),
      (ecoliVOptDynamics spec 1.04).qz z e (ecoliVOptDynamics spec 1.04).theta bigTheta i =
        1.04 * (ecoliVOptDynamics spec 1).qz z e (ecoliVOptDynamics spec 1).theta bigTheta i := by
  have hpos := (monodAcetateFactor_pos_iff spec hθ6 hθ7 hzglc.le hzace).mpr hzglc
  refine ⟨by rw [ecoliVOptModifiedH_apply]; linarith,
    by rw [ecoliVOptModifiedH_apply]; ring, fun z e bigTheta i ↦ ?_⟩
  rw [ecoliVOptDynamics_qz_eq_exchange_mul_monodAcetate,
    ecoliVOptDynamics_qz_eq_exchange_mul_monodAcetate]
  ring

/-- Full Information Estimator (FIE) specification for *E. coli* vOpt with 5 state variables
`[z_{glc}, z_{ita}, z_{ace}, b, e_{cadA}]`, 1 light input `u_{cadA}`, 4 measured extracellular
concentrations `[z_{glc}, z_{ita}, z_{ace}, b]`, arrival-cost weight `P = 10 I_5`, measurement
weight `R = 1000 I_4`, and zero process-disturbance weight `Q = 0`. -/
noncomputable def ecoliVOptEstimatorSpec (spec : OptogeneticStrainSpec) (hScale : ℝ) :
    EstimatorSpec 5 1 4 0 where
  rhs x u := ecoliVOptVectorField spec hScale (u 0) (WithLp.toLp 2 x)
  meas x _ := ![x 0, x 1, x 2, x 3]
  gp _ _ := Fin.elim0
  P := ecoliVOptFIE_P
  R := ecoliVOptFIE_R
  Q := 0

/-- Exact disturbance-free Full Information Estimation (FIE) state reconstruction for *E. coli*
vOpt: since `P = 10 I_5` and `R = 1000 I_4` are positive definite, any two disturbance-free FIE
solutions with zero objective and matching interval shooting integrals recover the exact initial
state `x̄_0`, exact extracellular measurements `ŷ_i`, and identical full 5-state trajectories
(including the unmeasured intracellular enzyme `e_{cadA}`) across `{0, ..., k + 1}`. -/
theorem ecoliVOpt_fie_exact_reconstruction (spec : OptogeneticStrainSpec) (hScale : ℝ)
    (hs : ℝ) (k : ℕ) (xBar0 : Fin 5 → ℝ) (uHat : ℕ → Fin 1 → ℝ) (yHat : ℕ → Fin 4 → ℝ)
    (xCont₁ xCont₂ : ℕ → ℝ → Fin 5 → ℝ) (xSeq₁ xSeq₂ : ℕ → Fin 5 → ℝ)
    (ySeq₁ ySeq₂ : ℕ → Fin 4 → ℝ)
    (hFeas₁ :
      IsFIEFeasible (ecoliVOptEstimatorSpec spec hScale) hs k uHat xCont₁ xSeq₁ 0 ySeq₁)
    (hFeas₂ :
      IsFIEFeasible (ecoliVOptEstimatorSpec spec hScale) hs k uHat xCont₂ xSeq₂ 0 ySeq₂)
    (hObj₁ :
      fieObjective (ecoliVOptEstimatorSpec spec hScale) k xBar0 yHat xSeq₁ 0 ySeq₁ = 0)
    (hObj₂ :
      fieObjective (ecoliVOptEstimatorSpec spec hScale) k xBar0 yHat xSeq₂ 0 ySeq₂ = 0)
    (hShoot : ∀ i ≤ k, xSeq₁ i = xSeq₂ i → ∀ coord,
      (∫ t in samplingTime hs i..samplingTime hs i + hs,
        (ecoliVOptEstimatorSpec spec hScale).rhs (xCont₁ i t) (uHat i) coord) =
      ∫ t in samplingTime hs i..samplingTime hs i + hs,
        (ecoliVOptEstimatorSpec spec hScale).rhs (xCont₂ i t) (uHat i) coord) :
    xSeq₁ 0 = xBar0 ∧ xSeq₂ 0 = xBar0 ∧
    (∀ i ≤ k, ySeq₁ i = yHat i ∧ ySeq₂ i = yHat i) ∧
    ∀ i ≤ k + 1, xSeq₁ i = xSeq₂ i :=
  fie_disturbanceFree_exact_reconstruction (ecoliVOptEstimatorSpec spec hScale)
    ecoliVOptFIE_P_posDef ecoliVOptFIE_R_posDef hs k xBar0 uHat yHat
    xCont₁ xCont₂ xSeq₁ xSeq₂ ySeq₁ ySeq₂ hFeas₁ hFeas₂ hObj₁ hObj₂ hShoot

/-- Joint intended-domain non-vacuity witness for *E. coli* vOpt: simultaneously inhabits
`OptogeneticStrainSpec`, `ProkaryoticDynamics 4 1 8 1`, `FeedforwardSurrogate 3`,
`FBANetwork 2 5 1 3`, `HorizonControlSpec 5 1 2`, and `EstimatorSpec 5 1 4 0` on
`ecoliVOptNominal`, verifying non-degeneracy of every model component. -/
theorem ecoliVOpt_joint_nonvacuity :
    ∃ (spec : OptogeneticStrainSpec)
      (dyn : ProkaryoticDynamics 4 1 8 1)
      (surr : FeedforwardSurrogate 3)
      (net : FBANetwork 2 5 1 3)
      (ctrl : HorizonControlSpec 5 1 2)
      (est : EstimatorSpec 5 1 4 0),
      spec.theta2 = 3.674e-5 ∧
      dyn.biomassIdx = 3 ∧
      surr = ecoliVOptSurrogate ∧
      ecoliVOptSurrogate.eval (fun _ ↦ 0) (2 : Fin 3) = 0 ∧
      (∃ v e, net.IsFBAFeasible ![0.17] v e) ∧
      (∀ x : ℝ → Fin 5 → ℝ, ∀ u : ℝ → Fin 1 → ℝ, ctrl.obj x u = x 24 1) ∧
      est.P.PosDef ∧ est.R.PosDef := by
  let ctrl : HorizonControlSpec 5 1 2 :=
    { obj := fun x _ ↦ x 24 1
      gp := fun _ u ↦ ![u 0, 5 - u 0] }
  refine ⟨ecoliVOptNominal, ecoliVOptDynamics ecoliVOptNominal 1, ecoliVOptSurrogate,
    ecoliVOptTable1Network, ctrl, ecoliVOptEstimatorSpec ecoliVOptNominal 1.04,
    ecoliVOptNominal_theta2, ecoliVOptDynamics_biomassIdx ecoliVOptNominal 1, rfl,
    (ecoliVOptSurrogate_exact_on_nonneg le_rfl).2.2.trans ecoliVOptFBAIta_zero,
    ⟨_, _, ecoliVOpt_table1_fba_feasible.1.choose_spec.choose_spec.1⟩,
    fun _ _ ↦ rfl, ecoliVOptFIE_P_posDef, ecoliVOptFIE_R_posDef⟩

end DynamicsAndControl

end Papers.arxiv_2401_00670
