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

public import Papers.arxiv_2401_00670.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Hybrid Physics-Informed Prokaryotic and Eukaryotic ODE Dynamics

Analytical properties, integrating-factor representations, orthant invariance, input-output
causality decoupling, and neural-network surrogate equivalence for the hybrid physics-informed
metabolic cybergenetic ODE models of Espinel-Ríos and Avalos (`arXiv:2401.00670v1`,
Section 2.1–2.4):

1. **Biomass exponential representation and positivity** (Eqs. (1), (3), (4)):
   `prokaryotic_biomass_eq_exp`, `prokaryotic_biomass_pos_of_pos`,
   `prokaryotic_biomass_nonneg_of_nonneg`, `prokaryotic_biomass_eq_const_of_growthRate_zero`,
   `prokaryotic_biomass_mono_of_growthRate_nonneg`, and the eukaryotic counterparts
   `eukaryotic_biomass_eq_exp`, `eukaryotic_biomass_pos_of_pos`,
   `eukaryotic_biomass_nonneg_of_nonneg`, `eukaryotic_biomass_eq_const_of_growthRate_zero`,
   `eukaryotic_biomass_mono_of_growthRate_nonneg`.
2. **Integrating-factor variation of constants and orthant invariance** (Eqs. (2), (5), (6)):
   general scalar linear inhomogeneous ODE results (`scalar_linear_variation_of_constants`,
   `scalar_linear_nonneg_of_nonneg`, `scalar_linear_pos_of_pos_init`,
   `scalar_linear_pos_of_pos_source`), specialized to prokaryotic enzyme expression
   (`prokaryotic_enzyme_variation_of_constants`, `prokaryotic_enzyme_nonneg`,
   `prokaryotic_enzyme_pos_of_pos_init`, `prokaryotic_enzyme_pos_of_pos_prod`) and the
   two-stage eukaryotic transcription–translation cascade (`eukaryotic_mrna_variation_of_constants`,
   `eukaryotic_mrna_nonneg`, `eukaryotic_mrna_pos_of_pos_init`, `eukaryotic_mrna_pos_of_pos_prod`,
   `eukaryotic_enzyme_variation_of_constants`, `eukaryotic_enzyme_nonneg_of_qee_nonneg`,
   `eukaryotic_enzyme_nonneg`, `eukaryotic_enzyme_pos_of_pos_init`,
   `eukaryotic_enzyme_pos_of_pos_translation`).
3. **Input-output relative-degree decoupling and quasi-steady-state reduction**
   (Section 2.1–2.2): `prokaryotic_zRhs_indep_of_input`, `eukaryotic_zRhs_indep_of_input`,
   `eukaryotic_eRhs_indep_of_input`, `eukaryotic_qss_mrna_reduction`.
4. **Macro-scale hybrid exchange rate bounds and MLP surrogate bridge** (Eqs. (8)–(10)):
   `hybridExchangeRate_abs_le`, `hybridExchangeRate_nonneg_iff`,
   `hybridExchangeRate_le_of_nonneg`, `reluAct_nonneg`, `reluAct_eq_self_of_nonneg`,
   `reluAct_eq_zero_of_nonpos`, `reluVec_nonneg`, `feedforwardSurrogate_ofMLPSpec_evalLayer`,
   and `feedforwardSurrogate_ofMLPSpec_eval`.

## Source correspondence

- Compiled source `ms.tex` (`arXiv:2401.00670v1`, up to
  `\end{document}`):
  - Section 2.1, Eqs. (`\ref{eq:z_dyn}`)–(`\ref{eq:x0}`): prokaryotic biomass exponential
    solution, enzyme variation of constants, nonnegativity/positivity, and `u → e → z`
    causality decoupling.
  - Section 2.2, Eqs. (`\ref{eq:z_dyn_e}`)–(`\ref{eq:x0_e}`): eukaryotic biomass exponential
    solution, two-stage mRNA (`p`) and enzyme (`e`) variation of constants and orthant
    invariance, `u → p → e → z` causality separation, and quasi-steady-state mRNA reduction.
  - Section 2.3, Eqs. (`\ref{eq:qi_def}`)–(`\ref{eq:fnn_form}`): macro-scale hybrid exchange
    rate bounds (`|q_{z,i}| ≤ |v_{ext,i}|` for `0 ≤ h ≤ 1`, sign preservation for `h > 0`) and
    equivalence between `FeedforwardSurrogate.ofMLPSpec` and `TauCeti.Neuromanifold.MLPSpec`.
  - Section 2.4 & Section 4.3.2: ReLU activation properties (`reluAct`, `reluVec`).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2401_00670

/-! ### 1. Biomass Exponential Representation and Positivity -/

section BiomassExponential

/-- Exponential representation `b(t) = exp(∫_{t_0}^t μ(z(τ), e(τ)) dτ) · b_0` for the biomass
coordinate `b = z biomassIdx` along a prokaryotic batch trajectory. -/
theorem prokaryotic_biomass_eq_exp {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z t dyn.biomassIdx =
      Real.exp (∫ τ in t0..t, dyn.growthRate (z τ) (e τ)) * z0 dyn.biomassIdx := by
  rcases (isProkaryoticTrajectory_iff dyn u t0 tf z0 e0 z e).mp htraj with
    ⟨_, _, hz0, _, hzDeriv, _⟩
  have hbDeriv : ∀ τ ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ z s dyn.biomassIdx)
        (dyn.growthRate (z τ) (e τ) • z τ dyn.biomassIdx) (Set.Icc t0 tf) τ := by
    intro τ hτ
    have hcoord := (hasDerivWithinAt_pi.mp (hzDeriv τ hτ)) dyn.biomassIdx
    rw [ProkaryoticDynamics.zRhs_apply] at hcoord
    rw [ProkaryoticDynamics.growthRate_apply, smul_eq_mul, mul_comm]
    exact hcoord
  have ht0Mem : t0 ∈ Set.Icc t0 tf := Set.left_mem_Icc.mpr (ht.1.trans ht.2)
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc hμ hbDeriv ht0Mem ht
  rw [smul_eq_mul, hz0] at hexp
  exact hexp

/-- Strict positivity of biomass along a prokaryotic batch trajectory starting from `b_0 > 0`. -/
theorem prokaryotic_biomass_pos_of_pos {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hb0 : 0 < z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    0 < z t dyn.biomassIdx := by
  rw [prokaryotic_biomass_eq_exp dyn u t0 tf z0 e0 z e htraj hμ ht]
  exact mul_pos (Real.exp_pos _) hb0

/-- Nonnegativity invariance of biomass along a prokaryotic batch trajectory starting from
`b_0 ≥ 0`. -/
theorem prokaryotic_biomass_nonneg_of_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hb0 : 0 ≤ z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    0 ≤ z t dyn.biomassIdx := by
  rw [prokaryotic_biomass_eq_exp dyn u t0 tf z0 e0 z e htraj hμ ht]
  exact mul_nonneg (Real.exp_nonneg _) hb0

/-- Zero-growth biomass stagnation: when specific growth rate `μ(z(τ), e(τ)) = 0` throughout
`[t_0, t_f]`, prokaryotic biomass remains constant at `b_0`. -/
theorem prokaryotic_biomass_eq_const_of_growthRate_zero {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hzero : ∀ τ ∈ Set.Icc t0 tf, dyn.growthRate (z τ) (e τ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z t dyn.biomassIdx = z0 dyn.biomassIdx := by
  have hμ : ContinuousOn (fun τ ↦ dyn.growthRate (z τ) (e τ)) (Set.Icc t0 tf) :=
    continuousOn_const.congr fun τ hτ ↦ hzero τ hτ
  rw [prokaryotic_biomass_eq_exp dyn u t0 tf z0 e0 z e htraj hμ ht]
  have hint : (∫ τ in t0..t, dyn.growthRate (z τ) (e τ)) = ∫ _ in t0..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact hzero τ ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hint, intervalIntegral.integral_zero, Real.exp_zero, one_mul]

/-- Monotone biomass accumulation: when specific growth rate is nonnegative and `b_0 ≥ 0`,
prokaryotic biomass satisfies `b_0 ≤ b(t)` on `[t_0, t_f]`. -/
theorem prokaryotic_biomass_mono_of_growthRate_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hμNonneg : ∀ τ ∈ Set.Icc t0 tf, 0 ≤ dyn.growthRate (z τ) (e τ))
    (hb0 : 0 ≤ z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z0 dyn.biomassIdx ≤ z t dyn.biomassIdx := by
  rw [prokaryotic_biomass_eq_exp dyn u t0 tf z0 e0 z e htraj hμ ht]
  have hint : 0 ≤ ∫ τ in t0..t, dyn.growthRate (z τ) (e τ) :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
      hμNonneg τ ⟨hτ.1, hτ.2.trans ht.2⟩
  exact le_mul_of_one_le_left hb0 (Real.one_le_exp hint)

/-- Exponential representation `b(t) = exp(∫_{t_0}^t μ(z(τ), e(τ)) dτ) · b_0` for the biomass
coordinate `b = z biomassIdx` along a eukaryotic batch trajectory. -/
theorem eukaryotic_biomass_eq_exp {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z t dyn.biomassIdx =
      Real.exp (∫ τ in t0..t, dyn.growthRate (z τ) (e τ)) * z0 dyn.biomassIdx := by
  rcases (isEukaryoticTrajectory_iff dyn u t0 tf z0 e0 p0 z e p).mp htraj with
    ⟨_, _, _, hz0, _, _, hzDeriv, _, _⟩
  have hbDeriv : ∀ τ ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ z s dyn.biomassIdx)
        (dyn.growthRate (z τ) (e τ) • z τ dyn.biomassIdx) (Set.Icc t0 tf) τ := by
    intro τ hτ
    have hcoord := (hasDerivWithinAt_pi.mp (hzDeriv τ hτ)) dyn.biomassIdx
    rw [EukaryoticDynamics.zRhs_apply] at hcoord
    rw [EukaryoticDynamics.growthRate_apply, smul_eq_mul, mul_comm]
    exact hcoord
  have ht0Mem : t0 ∈ Set.Icc t0 tf := Set.left_mem_Icc.mpr (ht.1.trans ht.2)
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc hμ hbDeriv ht0Mem ht
  rw [smul_eq_mul, hz0] at hexp
  exact hexp

/-- Strict positivity of biomass along a eukaryotic batch trajectory starting from `b_0 > 0`. -/
theorem eukaryotic_biomass_pos_of_pos {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hb0 : 0 < z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    0 < z t dyn.biomassIdx := by
  rw [eukaryotic_biomass_eq_exp dyn u t0 tf z0 e0 p0 z e p htraj hμ ht]
  exact mul_pos (Real.exp_pos _) hb0

/-- Nonnegativity invariance of biomass along a eukaryotic batch trajectory starting from
`b_0 ≥ 0`. -/
theorem eukaryotic_biomass_nonneg_of_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hb0 : 0 ≤ z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    0 ≤ z t dyn.biomassIdx := by
  rw [eukaryotic_biomass_eq_exp dyn u t0 tf z0 e0 p0 z e p htraj hμ ht]
  exact mul_nonneg (Real.exp_nonneg _) hb0

/-- Zero-growth biomass stagnation along a eukaryotic batch trajectory. -/
theorem eukaryotic_biomass_eq_const_of_growthRate_zero {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hzero : ∀ τ ∈ Set.Icc t0 tf, dyn.growthRate (z τ) (e τ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z t dyn.biomassIdx = z0 dyn.biomassIdx := by
  have hμ : ContinuousOn (fun τ ↦ dyn.growthRate (z τ) (e τ)) (Set.Icc t0 tf) :=
    continuousOn_const.congr fun τ hτ ↦ hzero τ hτ
  rw [eukaryotic_biomass_eq_exp dyn u t0 tf z0 e0 p0 z e p htraj hμ ht]
  have hint : (∫ τ in t0..t, dyn.growthRate (z τ) (e τ)) = ∫ _ in t0..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact hzero τ ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [hint, intervalIntegral.integral_zero, Real.exp_zero, one_mul]

/-- Monotone biomass accumulation along a eukaryotic batch trajectory with nonnegative growth. -/
theorem eukaryotic_biomass_mono_of_growthRate_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hμNonneg : ∀ τ ∈ Set.Icc t0 tf, 0 ≤ dyn.growthRate (z τ) (e τ))
    (hb0 : 0 ≤ z0 dyn.biomassIdx) {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    z0 dyn.biomassIdx ≤ z t dyn.biomassIdx := by
  rw [eukaryotic_biomass_eq_exp dyn u t0 tf z0 e0 p0 z e p htraj hμ ht]
  have hint : 0 ≤ ∫ τ in t0..t, dyn.growthRate (z τ) (e τ) :=
    intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
      hμNonneg τ ⟨hτ.1, hτ.2.trans ht.2⟩
  exact le_mul_of_one_le_left hb0 (Real.one_le_exp hint)

end BiomassExponential

/-! ### 2. Integrating-Factor Variation of Constants and Orthant Invariance -/

section IntegratingFactorAndOrthantInvariance

private theorem continuousOn_exp_integral {t0 tf : ℝ} {a : ℝ → ℝ}
    (haCont : ContinuousOn a (Set.Icc t0 tf)) (ht0tf : t0 ≤ tf) :
    ContinuousOn (fun s ↦ Real.exp (∫ τ in t0..s, a τ)) (Set.Icc t0 tf) := by
  let a' : ℝ → ℝ := fun τ ↦ a (Set.projIcc t0 tf ht0tf τ)
  have ha' : Continuous a' :=
    haCont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have hA : Continuous (fun s ↦ ∫ τ in t0..s, a' τ) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (ha'.integral_hasStrictDerivAt t0 s).hasDerivAt.continuousAt
  refine (Real.continuous_exp.comp hA).continuousOn.congr fun s hs ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hmem : τ ∈ Set.Icc t0 tf :=
    Set.ordConnected_Icc.uIcc_subset (Set.left_mem_Icc.mpr ht0tf) hs hτ
  simp only [a', Set.projIcc_of_mem ht0tf hmem]

/-- Integrating-factor variation-of-constants formula for a scalar linear inhomogeneous ODE
`y'(t) = q(t) - a(t) y(t)` on `[t_0, t_f]`:
`exp(∫_{t_0}^t a(τ) dτ) · y(t) = y(t_0) + ∫_{t_0}^t exp(∫_{t_0}^s a(τ) dτ) · q(s) ds`. -/
theorem scalar_linear_variation_of_constants {t0 tf : ℝ} {y a q : ℝ → ℝ}
    (hyCont : ContinuousOn y (Set.Icc t0 tf))
    (haCont : ContinuousOn a (Set.Icc t0 tf))
    (hqCont : ContinuousOn q (Set.Icc t0 tf))
    (hyDeriv : ∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt y (q t - a t * y t) (Set.Icc t0 tf) t)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    Real.exp (∫ τ in t0..t, a τ) * y t =
      y t0 + ∫ s in t0..t, Real.exp (∫ τ in t0..s, a τ) * q s := by
  have ht0t : t0 ≤ t := ht.1
  have httf : t ≤ tf := ht.2
  have ht0tf : t0 ≤ tf := ht0t.trans httf
  let a' : ℝ → ℝ := fun τ ↦ a (Set.projIcc t0 tf ht0tf τ)
  have ha' : Continuous a' :=
    haCont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have ha'Eq : ∀ τ ∈ Set.Icc t0 tf, a' τ = a τ := fun τ hτ ↦ by
    simp only [a', Set.projIcc_of_mem ht0tf hτ]
  let A : ℝ → ℝ := fun s ↦ ∫ τ in t0..s, a' τ
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp (A s)
  have hA_deriv : ∀ s, HasDerivAt A (a' s) s := fun s ↦
    (ha'.integral_hasStrictDerivAt t0 s).hasDerivAt
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  have hΦ'_cont : Continuous Φ' := Real.continuous_exp.comp hA_cont
  have hΦ'_eq : ∀ s ∈ Set.Icc t0 tf, Φ' s = Real.exp (∫ τ in t0..s, a τ) := fun s hs ↦
    congrArg Real.exp <| intervalIntegral.integral_congr fun τ hτ ↦
      ha'Eq τ (Set.ordConnected_Icc.uIcc_subset (Set.left_mem_Icc.mpr ht0tf) hs hτ)
  let F : ℝ → ℝ := fun s ↦ Φ' s * y s
  have hF_cont : ContinuousOn F (Set.Icc t0 t) :=
    hΦ'_cont.continuousOn.mul (hyCont.mono (Set.Icc_subset_Icc_right httf))
  have hF_deriv : ∀ s ∈ Set.Ioo t0 t, HasDerivAt F (Φ' s * q s) s := by
    intro s hs
    have hsIcc : s ∈ Set.Icc t0 tf := ⟨hs.1.le, hs.2.le.trans httf⟩
    have hΦ'_s : HasDerivAt Φ' (Φ' s * a s) s := by
      simpa only [Φ', ha'Eq s hsIcc] using (hA_deriv s).exp
    have hy_s : HasDerivAt y (q s - a s * y s) s :=
      (hyDeriv s hsIcc).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le httf))
    exact (hΦ'_s.mul hy_s).congr_deriv (by ring)
  have h_int : IntervalIntegrable (fun s ↦ Φ' s * q s) volume t0 t :=
    (hΦ'_cont.continuousOn.mul
      (hqCont.mono (Set.Icc_subset_Icc_right httf))).intervalIntegrable_of_Icc ht0t
  have hFTC : ∫ s in t0..t, Φ' s * q s = F t - F t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0t hF_cont hF_deriv h_int
  have hFt0 : F t0 = y t0 := by
    simp only [F, Φ', A, intervalIntegral.integral_same, Real.exp_zero, one_mul]
  have hIntEq :
      (∫ s in t0..t, Φ' s * q s) = ∫ s in t0..t, Real.exp (∫ τ in t0..s, a τ) * q s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht0t] at hs
    rw [hΦ'_eq s ⟨hs.1, hs.2.trans httf⟩]
  rw [hFt0, hIntEq] at hFTC
  change ∫ s in t0..t, Real.exp (∫ τ in t0..s, a τ) * q s = Φ' t * y t - y t0 at hFTC
  rw [hΦ'_eq t ht] at hFTC
  linarith

/-- Nonnegativity invariance for `y'(t) = q(t) - a(t) y(t)`: if `0 ≤ y(t_0)` and `0 ≤ q(s)` on
`[t_0, t]`, then `0 ≤ y(t)`. -/
theorem scalar_linear_nonneg_of_nonneg {t0 tf : ℝ} {y a q : ℝ → ℝ}
    (hyCont : ContinuousOn y (Set.Icc t0 tf))
    (haCont : ContinuousOn a (Set.Icc t0 tf))
    (hqCont : ContinuousOn q (Set.Icc t0 tf))
    (hyDeriv : ∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt y (q t - a t * y t) (Set.Icc t0 tf) t)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf)
    (hy0 : 0 ≤ y t0) (hqNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ q s) :
    0 ≤ y t := by
  have hvoc := scalar_linear_variation_of_constants hyCont haCont hqCont hyDeriv ht
  have hint : 0 ≤ ∫ s in t0..t, Real.exp (∫ τ in t0..s, a τ) * q s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hqNonneg s hs)
  have hprod : 0 ≤ Real.exp (∫ τ in t0..t, a τ) * y t := by linarith
  exact nonneg_of_mul_nonneg_right hprod (Real.exp_pos _)

/-- Strict positivity from positive initial state for `y'(t) = q(t) - a(t) y(t)`: if
`0 < y(t_0)` and `0 ≤ q(s)` on `[t_0, t]`, then `0 < y(t)`. -/
theorem scalar_linear_pos_of_pos_init {t0 tf : ℝ} {y a q : ℝ → ℝ}
    (hyCont : ContinuousOn y (Set.Icc t0 tf))
    (haCont : ContinuousOn a (Set.Icc t0 tf))
    (hqCont : ContinuousOn q (Set.Icc t0 tf))
    (hyDeriv : ∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt y (q t - a t * y t) (Set.Icc t0 tf) t)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf)
    (hy0 : 0 < y t0) (hqNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ q s) :
    0 < y t := by
  have hvoc := scalar_linear_variation_of_constants hyCont haCont hqCont hyDeriv ht
  have hint : 0 ≤ ∫ s in t0..t, Real.exp (∫ τ in t0..s, a τ) * q s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hqNonneg s hs)
  have hprod : 0 < Real.exp (∫ τ in t0..t, a τ) * y t := by linarith
  exact pos_of_mul_pos_right hprod (Real.exp_pos _).le

/-- Strict positivity from positive production rate for `y'(t) = q(t) - a(t) y(t)`: if
`t_0 < t`, `0 ≤ y(t_0)`, `0 ≤ q(s)` on `[t_0, t]`, and `q(s_0) > 0` at some `s_0 ∈ [t_0, t]`,
then `0 < y(t)`. -/
theorem scalar_linear_pos_of_pos_source {t0 tf : ℝ} {y a q : ℝ → ℝ}
    (hyCont : ContinuousOn y (Set.Icc t0 tf))
    (haCont : ContinuousOn a (Set.Icc t0 tf))
    (hqCont : ContinuousOn q (Set.Icc t0 tf))
    (hyDeriv : ∀ t ∈ Set.Icc t0 tf, HasDerivWithinAt y (q t - a t * y t) (Set.Icc t0 tf) t)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) (ht0t : t0 < t)
    (hy0 : 0 ≤ y t0) (hqNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ q s)
    (hqPos : ∃ s ∈ Set.Icc t0 t, 0 < q s) :
    0 < y t := by
  rcases hqPos with ⟨s0, hs0, hqs0⟩
  have hqWithin : ContinuousWithinAt q (Set.Icc t0 t) s0 :=
    (hqCont.mono (Set.Icc_subset_Icc_right ht.2)) s0 hs0
  have hmemNhds : {s | 0 < q s} ∈ 𝓝[Set.Icc t0 t] s0 :=
    hqWithin.preimage_mem_nhdsWithin (Ioi_mem_nhds hqs0)
  rcases Metric.mem_nhdsWithin_iff.mp hmemNhds with ⟨δ, hδ, hBallSub⟩
  let a1 : ℝ := max t0 (s0 - δ)
  let b1 : ℝ := min t (s0 + δ)
  have ht0a1 : t0 ≤ a1 := le_max_left _ _
  have hb1t : b1 ≤ t := min_le_left _ _
  have ha1b1 : a1 < b1 := by
    refine max_lt (lt_min ht0t ?_) (lt_min ?_ ?_)
    · linarith [hs0.1]
    · linarith [hs0.2]
    · linarith
  have hqIoo : ∀ s ∈ Set.Ioo a1 b1, 0 < q s := by
    intro s hs
    have hsIcc : s ∈ Set.Icc t0 t := ⟨ht0a1.trans hs.1.le, hs.2.le.trans hb1t⟩
    have hsBall : s ∈ Metric.ball s0 δ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    exact hBallSub ⟨hsBall, hsIcc⟩
  let f : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in t0..s, a τ) * q s
  have hfCont : ContinuousOn f (Set.Icc t0 t) :=
    ((continuousOn_exp_integral haCont (ht0t.le.trans ht.2)).mono
      (Set.Icc_subset_Icc_right ht.2)).mul (hqCont.mono (Set.Icc_subset_Icc_right ht.2))
  have hint1 : IntervalIntegrable f volume t0 a1 :=
    (hfCont.mono (Set.Icc_subset_Icc_right (ha1b1.le.trans hb1t))).intervalIntegrable_of_Icc ht0a1
  have hint2 : IntervalIntegrable f volume a1 b1 :=
    (hfCont.mono (Set.Icc_subset_Icc ht0a1 hb1t)).intervalIntegrable_of_Icc ha1b1.le
  have hint3 : IntervalIntegrable f volume b1 t :=
    (hfCont.mono (Set.Icc_subset_Icc_left (ht0a1.trans ha1b1.le))).intervalIntegrable_of_Icc hb1t
  have hint12 : IntervalIntegrable f volume t0 b1 :=
    (hfCont.mono (Set.Icc_subset_Icc_right hb1t)).intervalIntegrable_of_Icc
      (ht0a1.trans ha1b1.le)
  have hsplit : (∫ s in t0..t, f s) =
      (∫ s in t0..a1, f s) + (∫ s in a1..b1, f s) + (∫ s in b1..t, f s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : 0 ≤ ∫ s in t0..a1, f s :=
    intervalIntegral.integral_nonneg ht0a1 fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hqNonneg s ⟨hs.1, hs.2.trans (ha1b1.le.trans hb1t)⟩)
  have hI2 : 0 < ∫ s in a1..b1, f s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint2
      (fun s hs ↦ mul_pos (Real.exp_pos _) (hqIoo s hs)) ha1b1
  have hI3 : 0 ≤ ∫ s in b1..t, f s :=
    intervalIntegral.integral_nonneg hb1t fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hqNonneg s ⟨(ht0a1.trans ha1b1.le).trans hs.1, hs.2⟩)
  have hvoc := scalar_linear_variation_of_constants hyCont haCont hqCont hyDeriv ht
  have hprod : 0 < Real.exp (∫ τ in t0..t, a τ) * y t := by
    change Real.exp (∫ τ in t0..t, a τ) * y t = y t0 + ∫ s in t0..t, f s at hvoc
    linarith
  exact pos_of_mul_pos_right hprod (Real.exp_pos _).le

private theorem prokaryotic_enzyme_coord_hasDerivWithinAt {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e) (i : Fin ne) :
    ContinuousOn (fun τ ↦ e τ i) (Set.Icc t0 tf) ∧
    e t0 i = e0 i ∧
    ∀ τ ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ e s i)
        (dyn.qep (u τ) dyn.theta i -
          (dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) * e τ i)
        (Set.Icc t0 tf) τ := by
  rcases (isProkaryoticTrajectory_iff dyn u t0 tf z0 e0 z e).mp htraj with
    ⟨_, heCont, _, he0, _, heDeriv⟩
  refine ⟨(continuousOn_pi.mp heCont) i, congr_fun he0 i, fun τ hτ ↦ ?_⟩
  have hcoord := (hasDerivWithinAt_pi.mp (heDeriv τ hτ)) i
  rw [ProkaryoticDynamics.eRhs_apply] at hcoord
  exact hcoord

private theorem eukaryotic_mrna_coord_hasDerivWithinAt {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p) (i : Fin ne) :
    ContinuousOn (fun τ ↦ p τ i) (Set.Icc t0 tf) ∧
    p t0 i = p0 i ∧
    ∀ τ ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ p s i)
        (dyn.qp (u τ) dyn.theta i -
          (dyn.growthRate (z τ) (e τ) + dyn.dp (p τ) dyn.theta i) * p τ i)
        (Set.Icc t0 tf) τ := by
  rcases (isEukaryoticTrajectory_iff dyn u t0 tf z0 e0 p0 z e p).mp htraj with
    ⟨_, _, hpCont, _, _, hp0, _, _, hpDeriv⟩
  refine ⟨(continuousOn_pi.mp hpCont) i, congr_fun hp0 i, fun τ hτ ↦ ?_⟩
  have hcoord := (hasDerivWithinAt_pi.mp (hpDeriv τ hτ)) i
  rw [EukaryoticDynamics.pRhs_apply] at hcoord
  exact hcoord

private theorem eukaryotic_enzyme_coord_hasDerivWithinAt {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p) (i : Fin ne) :
    ContinuousOn (fun τ ↦ e τ i) (Set.Icc t0 tf) ∧
    e t0 i = e0 i ∧
    ∀ τ ∈ Set.Icc t0 tf,
      HasDerivWithinAt (fun s ↦ e s i)
        (dyn.qee (p τ) dyn.theta i -
          (dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) * e τ i)
        (Set.Icc t0 tf) τ := by
  rcases (isEukaryoticTrajectory_iff dyn u t0 tf z0 e0 p0 z e p).mp htraj with
    ⟨_, heCont, _, _, he0, _, _, heDeriv, _⟩
  refine ⟨(continuousOn_pi.mp heCont) i, congr_fun he0 i, fun τ hτ ↦ ?_⟩
  have hcoord := (hasDerivWithinAt_pi.mp (heDeriv τ hτ)) i
  rw [EukaryoticDynamics.eRhs_apply] at hcoord
  exact hcoord

/-- Variation-of-constants integral representation for each manipulatable intracellular enzyme
coordinate `e_i` along a prokaryotic batch trajectory. -/
theorem prokaryotic_enzyme_variation_of_constants {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqep : ContinuousOn (fun t ↦ dyn.qep (u t) dyn.theta i) (Set.Icc t0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    Real.exp (∫ τ in t0..t, dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) * e t i =
      e0 i +
        ∫ s in t0..t,
          Real.exp (∫ τ in t0..s, dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) *
            dyn.qep (u s) dyn.theta i := by
  rcases prokaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 z e htraj i with
    ⟨heCoordCont, he0, heCoordDeriv⟩
  have hvoc := scalar_linear_variation_of_constants heCoordCont (hμ.add hde) hqep heCoordDeriv ht
  rw [he0] at hvoc
  exact hvoc

/-- Nonnegativity invariance of intracellular enzymes along a prokaryotic batch trajectory when
`e_0 ≥ 0` and `q_{e_p}(u(t), θ) ≥ 0`. -/
theorem prokaryotic_enzyme_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ∀ i, ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqep : ∀ i, ContinuousOn (fun t ↦ dyn.qep (u t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : ∀ i, 0 ≤ e0 i)
    (hqepNonneg : ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ dyn.qep (u t) dyn.theta i) :
    ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ e t i := by
  intro t ht i
  rcases prokaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 z e htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  refine scalar_linear_nonneg_of_nonneg heCoordCont (hμ.add (hde i)) (hqep i) heCoordDeriv ht
    (he0Eq ▸ he0 i) fun s hs ↦ hqepNonneg s (Set.Icc_subset_Icc_right ht.2 hs) i

/-- Strict positivity of a prokaryotic intracellular enzyme coordinate from a strictly positive
initial concentration `e_{0,i} > 0` and nonnegative production rate. -/
theorem prokaryotic_enzyme_pos_of_pos_init {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqep : ContinuousOn (fun t ↦ dyn.qep (u t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : 0 < e0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf)
    (hqepNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qep (u s) dyn.theta i) :
    0 < e t i := by
  rcases prokaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 z e htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  exact scalar_linear_pos_of_pos_init heCoordCont (hμ.add hde) hqep heCoordDeriv ht
    (he0Eq ▸ he0) hqepNonneg

/-- Strict positivity of a prokaryotic intracellular enzyme coordinate at `t > t_0` from
nonnegative initial concentration `e_{0,i} ≥ 0` and strictly positive enzyme production at some
instant in `[t_0, t]`. -/
theorem prokaryotic_enzyme_pos_of_pos_prod {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u t0 tf z0 e0 z e)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqep : ContinuousOn (fun t ↦ dyn.qep (u t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : 0 ≤ e0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) (ht0t : t0 < t)
    (hqepNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qep (u s) dyn.theta i)
    (hqepPos : ∃ s ∈ Set.Icc t0 t, 0 < dyn.qep (u s) dyn.theta i) :
    0 < e t i := by
  rcases prokaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 z e htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  exact scalar_linear_pos_of_pos_source heCoordCont (hμ.add hde) hqep heCoordDeriv ht ht0t
    (he0Eq ▸ he0) hqepNonneg hqepPos

/-- Variation-of-constants integral representation for each nuclear mRNA transcript coordinate
`p_i` along a eukaryotic batch trajectory. -/
theorem eukaryotic_mrna_variation_of_constants {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hdp : ContinuousOn (fun t ↦ dyn.dp (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqp : ContinuousOn (fun t ↦ dyn.qp (u t) dyn.theta i) (Set.Icc t0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    Real.exp (∫ τ in t0..t, dyn.growthRate (z τ) (e τ) + dyn.dp (p τ) dyn.theta i) * p t i =
      p0 i +
        ∫ s in t0..t,
          Real.exp (∫ τ in t0..s, dyn.growthRate (z τ) (e τ) + dyn.dp (p τ) dyn.theta i) *
            dyn.qp (u s) dyn.theta i := by
  rcases eukaryotic_mrna_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨hpCoordCont, hp0, hpCoordDeriv⟩
  have hvoc := scalar_linear_variation_of_constants hpCoordCont (hμ.add hdp) hqp hpCoordDeriv ht
  rw [hp0] at hvoc
  exact hvoc

/-- Nonnegativity invariance of nuclear mRNA transcripts `p` along a eukaryotic batch trajectory
when `p_0 ≥ 0` and `q_p(u(t), θ) ≥ 0`. -/
theorem eukaryotic_mrna_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hdp : ∀ i, ContinuousOn (fun t ↦ dyn.dp (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqp : ∀ i, ContinuousOn (fun t ↦ dyn.qp (u t) dyn.theta i) (Set.Icc t0 tf))
    (hp0 : ∀ i, 0 ≤ p0 i)
    (hqpNonneg : ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ dyn.qp (u t) dyn.theta i) :
    ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ p t i := by
  intro t ht i
  rcases eukaryotic_mrna_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨hpCoordCont, hp0Eq, hpCoordDeriv⟩
  refine scalar_linear_nonneg_of_nonneg hpCoordCont (hμ.add (hdp i)) (hqp i) hpCoordDeriv ht
    (hp0Eq ▸ hp0 i) fun s hs ↦ hqpNonneg s (Set.Icc_subset_Icc_right ht.2 hs) i

/-- Strict positivity of eukaryotic mRNA `p_i` from positive initial mRNA `p_{0,i} > 0`. -/
theorem eukaryotic_mrna_pos_of_pos_init {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hdp : ContinuousOn (fun t ↦ dyn.dp (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqp : ContinuousOn (fun t ↦ dyn.qp (u t) dyn.theta i) (Set.Icc t0 tf))
    (hp0 : 0 < p0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf)
    (hqpNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qp (u s) dyn.theta i) :
    0 < p t i := by
  rcases eukaryotic_mrna_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨hpCoordCont, hp0Eq, hpCoordDeriv⟩
  exact scalar_linear_pos_of_pos_init hpCoordCont (hμ.add hdp) hqp hpCoordDeriv ht
    (hp0Eq ▸ hp0) hqpNonneg

/-- Strict positivity of eukaryotic mRNA `p_i` at `t > t_0` from `p_{0,i} ≥ 0` and positive
transcription at some instant in `[t_0, t]`. -/
theorem eukaryotic_mrna_pos_of_pos_prod {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hdp : ContinuousOn (fun t ↦ dyn.dp (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqp : ContinuousOn (fun t ↦ dyn.qp (u t) dyn.theta i) (Set.Icc t0 tf))
    (hp0 : 0 ≤ p0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) (ht0t : t0 < t)
    (hqpNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qp (u s) dyn.theta i)
    (hqpPos : ∃ s ∈ Set.Icc t0 t, 0 < dyn.qp (u s) dyn.theta i) :
    0 < p t i := by
  rcases eukaryotic_mrna_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨hpCoordCont, hp0Eq, hpCoordDeriv⟩
  exact scalar_linear_pos_of_pos_source hpCoordCont (hμ.add hdp) hqp hpCoordDeriv ht ht0t
    (hp0Eq ▸ hp0) hqpNonneg hqpPos

/-- Variation-of-constants integral representation for each cytoplasmic enzyme coordinate `e_i`
along a eukaryotic batch trajectory. -/
theorem eukaryotic_enzyme_variation_of_constants {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqee : ContinuousOn (fun t ↦ dyn.qee (p t) dyn.theta i) (Set.Icc t0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) :
    Real.exp (∫ τ in t0..t, dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) * e t i =
      e0 i +
        ∫ s in t0..t,
          Real.exp (∫ τ in t0..s, dyn.growthRate (z τ) (e τ) + dyn.de (e τ) dyn.theta i) *
            dyn.qee (p s) dyn.theta i := by
  rcases eukaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨heCoordCont, he0, heCoordDeriv⟩
  have hvoc := scalar_linear_variation_of_constants heCoordCont (hμ.add hde) hqee heCoordDeriv ht
  rw [he0] at hvoc
  exact hvoc

/-- Nonnegativity invariance of cytoplasmic enzymes `e` along a eukaryotic batch trajectory when
`e_0 ≥ 0` and translation rates `q_{e_e}(p(t), θ) ≥ 0` along the trajectory. -/
theorem eukaryotic_enzyme_nonneg_of_qee_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ∀ i, ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqee : ∀ i, ContinuousOn (fun t ↦ dyn.qee (p t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : ∀ i, 0 ≤ e0 i)
    (hqeeNonneg : ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ dyn.qee (p t) dyn.theta i) :
    ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ e t i := by
  intro t ht i
  rcases eukaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  refine scalar_linear_nonneg_of_nonneg heCoordCont (hμ.add (hde i)) (hqee i) heCoordDeriv ht
    (he0Eq ▸ he0 i) fun s hs ↦ hqeeNonneg s (Set.Icc_subset_Icc_right ht.2 hs) i

/-- Two-stage cascade nonnegativity of cytoplasmic enzymes `e` along a eukaryotic batch
trajectory: from `p_0 ≥ 0` and `q_p ≥ 0`, nuclear mRNA remains nonnegative (`p(t) ≥ 0`), which
together with `e_0 ≥ 0` and positivity preservation of translation `q_{e_e}` ensures `e(t) ≥ 0`. -/
theorem eukaryotic_enzyme_nonneg {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ∀ i, ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hdp : ∀ i, ContinuousOn (fun t ↦ dyn.dp (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqee : ∀ i, ContinuousOn (fun t ↦ dyn.qee (p t) dyn.theta i) (Set.Icc t0 tf))
    (hqp : ∀ i, ContinuousOn (fun t ↦ dyn.qp (u t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : ∀ i, 0 ≤ e0 i)
    (hp0 : ∀ i, 0 ≤ p0 i)
    (hqeeNonneg : ∀ pVec, (∀ j, 0 ≤ pVec j) → ∀ i, 0 ≤ dyn.qee pVec dyn.theta i)
    (hqpNonneg : ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ dyn.qp (u t) dyn.theta i) :
    ∀ t ∈ Set.Icc t0 tf, ∀ i, 0 ≤ e t i := by
  have hpNonneg :=
    eukaryotic_mrna_nonneg dyn u t0 tf z0 e0 p0 z e p htraj hμ hdp hqp hp0 hqpNonneg
  refine eukaryotic_enzyme_nonneg_of_qee_nonneg dyn u t0 tf z0 e0 p0 z e p htraj hμ hde hqee he0
    fun t ht i ↦ hqeeNonneg (p t) (hpNonneg t ht) i

/-- Strict positivity of eukaryotic enzyme `e_i` from positive initial enzyme `e_{0,i} > 0`. -/
theorem eukaryotic_enzyme_pos_of_pos_init {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqee : ContinuousOn (fun t ↦ dyn.qee (p t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : 0 < e0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf)
    (hqeeNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qee (p s) dyn.theta i) :
    0 < e t i := by
  rcases eukaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  exact scalar_linear_pos_of_pos_init heCoordCont (hμ.add hde) hqee heCoordDeriv ht
    (he0Eq ▸ he0) hqeeNonneg

/-- Strict positivity of eukaryotic enzyme `e_i` at `t > t_0` from `e_{0,i} ≥ 0` and positive
translation rate at some instant in `[t_0, t]`. -/
theorem eukaryotic_enzyme_pos_of_pos_translation {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (htraj : IsEukaryoticTrajectory dyn u t0 tf z0 e0 p0 z e p)
    (i : Fin ne)
    (hμ : ContinuousOn (fun t ↦ dyn.growthRate (z t) (e t)) (Set.Icc t0 tf))
    (hde : ContinuousOn (fun t ↦ dyn.de (e t) dyn.theta i) (Set.Icc t0 tf))
    (hqee : ContinuousOn (fun t ↦ dyn.qee (p t) dyn.theta i) (Set.Icc t0 tf))
    (he0 : 0 ≤ e0 i)
    {t : ℝ} (ht : t ∈ Set.Icc t0 tf) (ht0t : t0 < t)
    (hqeeNonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ dyn.qee (p s) dyn.theta i)
    (hqeePos : ∃ s ∈ Set.Icc t0 t, 0 < dyn.qee (p s) dyn.theta i) :
    0 < e t i := by
  rcases eukaryotic_enzyme_coord_hasDerivWithinAt dyn u t0 tf z0 e0 p0 z e p htraj i with
    ⟨heCoordCont, he0Eq, heCoordDeriv⟩
  exact scalar_linear_pos_of_pos_source heCoordCont (hμ.add hde) hqee heCoordDeriv ht ht0t
    (he0Eq ▸ he0) hqeeNonneg hqeePos

end IntegratingFactorAndOrthantInvariance

/-! ### 3. Input-Output Relative-Degree Decoupling and Quasi-Steady-State Reduction -/

section InputOutputDecoupling

/-- Input-output relative-degree decoupling for prokaryotic dynamics: the extracellular vector
field `zRhs` depends only on `(z, e)` and has zero instantaneous dependence on external inputs `u`,
so trajectories with matching state profiles on `[t_0, t_f]` under arbitrary inputs `u_1, u_2`
share identical extracellular derivatives. -/
theorem prokaryotic_zRhs_indep_of_input {nz ne nθ nΘ : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (u1 u2 : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (z1 z2 : ℝ → Fin nz → ℝ) (e1 e2 : ℝ → Fin ne → ℝ)
    (htraj1 : IsProkaryoticTrajectory dyn u1 t0 tf z0 e0 z1 e1)
    (htraj2 : IsProkaryoticTrajectory dyn u2 t0 tf z0 e0 z2 e2)
    (hz : Set.EqOn z1 z2 (Set.Icc t0 tf))
    (he : Set.EqOn e1 e2 (Set.Icc t0 tf)) :
    ∀ t ∈ Set.Icc t0 tf,
      dyn.zRhs (z1 t) (e1 t) = dyn.zRhs (z2 t) (e2 t) ∧
      HasDerivWithinAt z1 (dyn.zRhs (z2 t) (e2 t)) (Set.Icc t0 tf) t ∧
      HasDerivWithinAt z2 (dyn.zRhs (z1 t) (e1 t)) (Set.Icc t0 tf) t := by
  rcases (isProkaryoticTrajectory_iff dyn u1 t0 tf z0 e0 z1 e1).mp htraj1 with
    ⟨_, _, _, _, hzDeriv1, _⟩
  rcases (isProkaryoticTrajectory_iff dyn u2 t0 tf z0 e0 z2 e2).mp htraj2 with
    ⟨_, _, _, _, hzDeriv2, _⟩
  intro t ht
  have hrhs : dyn.zRhs (z1 t) (e1 t) = dyn.zRhs (z2 t) (e2 t) := by
    rw [hz ht, he ht]
  refine ⟨hrhs, ?_, ?_⟩
  · rw [← hrhs]
    exact hzDeriv1 t ht
  · rw [hrhs]
    exact hzDeriv2 t ht

/-- Input-output causality decoupling for eukaryotic extracellular dynamics: `zRhs` depends only
on `(z, e)` and has zero instantaneous dependence on `p` or `u`. -/
theorem eukaryotic_zRhs_indep_of_input {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u1 u2 : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z1 z2 : ℝ → Fin nz → ℝ) (e1 e2 p1 p2 : ℝ → Fin ne → ℝ)
    (htraj1 : IsEukaryoticTrajectory dyn u1 t0 tf z0 e0 p0 z1 e1 p1)
    (htraj2 : IsEukaryoticTrajectory dyn u2 t0 tf z0 e0 p0 z2 e2 p2)
    (hz : Set.EqOn z1 z2 (Set.Icc t0 tf))
    (he : Set.EqOn e1 e2 (Set.Icc t0 tf)) :
    ∀ t ∈ Set.Icc t0 tf,
      dyn.zRhs (z1 t) (e1 t) = dyn.zRhs (z2 t) (e2 t) ∧
      HasDerivWithinAt z1 (dyn.zRhs (z2 t) (e2 t)) (Set.Icc t0 tf) t ∧
      HasDerivWithinAt z2 (dyn.zRhs (z1 t) (e1 t)) (Set.Icc t0 tf) t := by
  rcases (isEukaryoticTrajectory_iff dyn u1 t0 tf z0 e0 p0 z1 e1 p1).mp htraj1 with
    ⟨_, _, _, _, _, _, hzDeriv1, _, _⟩
  rcases (isEukaryoticTrajectory_iff dyn u2 t0 tf z0 e0 p0 z2 e2 p2).mp htraj2 with
    ⟨_, _, _, _, _, _, hzDeriv2, _, _⟩
  intro t ht
  have hrhs : dyn.zRhs (z1 t) (e1 t) = dyn.zRhs (z2 t) (e2 t) := by
    rw [hz ht, he ht]
  refine ⟨hrhs, ?_, ?_⟩
  · rw [← hrhs]
    exact hzDeriv1 t ht
  · rw [hrhs]
    exact hzDeriv2 t ht

/-- Separation of transcription and translation in eukaryotic cells: the cytoplasmic enzyme vector
field `eRhs` depends only on `(z, e, p)` (via `q_{e_e}(p, θ)`) and has zero instantaneous
dependence on external transcriptional inputs `u`. -/
theorem eukaryotic_eRhs_indep_of_input {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (u1 u2 : ℝ → Fin ne → ℝ) (t0 tf : ℝ) (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (z1 z2 : ℝ → Fin nz → ℝ) (e1 e2 p1 p2 : ℝ → Fin ne → ℝ)
    (htraj1 : IsEukaryoticTrajectory dyn u1 t0 tf z0 e0 p0 z1 e1 p1)
    (htraj2 : IsEukaryoticTrajectory dyn u2 t0 tf z0 e0 p0 z2 e2 p2)
    (hz : Set.EqOn z1 z2 (Set.Icc t0 tf))
    (he : Set.EqOn e1 e2 (Set.Icc t0 tf))
    (hp : Set.EqOn p1 p2 (Set.Icc t0 tf)) :
    ∀ t ∈ Set.Icc t0 tf,
      dyn.eRhs (z1 t) (e1 t) (p1 t) = dyn.eRhs (z2 t) (e2 t) (p2 t) ∧
      HasDerivWithinAt e1 (dyn.eRhs (z2 t) (e2 t) (p2 t)) (Set.Icc t0 tf) t ∧
      HasDerivWithinAt e2 (dyn.eRhs (z1 t) (e1 t) (p1 t)) (Set.Icc t0 tf) t := by
  rcases (isEukaryoticTrajectory_iff dyn u1 t0 tf z0 e0 p0 z1 e1 p1).mp htraj1 with
    ⟨_, _, _, _, _, _, _, heDeriv1, _⟩
  rcases (isEukaryoticTrajectory_iff dyn u2 t0 tf z0 e0 p0 z2 e2 p2).mp htraj2 with
    ⟨_, _, _, _, _, _, _, heDeriv2, _⟩
  intro t ht
  have hrhs : dyn.eRhs (z1 t) (e1 t) (p1 t) = dyn.eRhs (z2 t) (e2 t) (p2 t) := by
    rw [hz ht, he ht, hp ht]
  refine ⟨hrhs, ?_, ?_⟩
  · rw [← hrhs]
    exact heDeriv1 t ht
  · rw [hrhs]
    exact heDeriv2 t ht

/-- Quasi-steady-state mRNA reduction in eukaryotic cells: when mRNA dynamics vanish
(`pRhs z e p u = 0`) and dilution-plus-degradation `μ(z, e) + d_{p,i}(p, θ) > 0`, the mRNA
concentration equals `q_{p,i}(u, θ) / (μ(z, e) + d_{p,i}(p, θ))`. -/
theorem eukaryotic_qss_mrna_reduction {nz ne nθ nΘ : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (z : Fin nz → ℝ) (e p u : Fin ne → ℝ)
    (hqss : dyn.pRhs z e p u = 0) (i : Fin ne)
    (hpos : 0 < dyn.growthRate z e + dyn.dp p dyn.theta i) :
    p i = dyn.qp u dyn.theta i / (dyn.growthRate z e + dyn.dp p dyn.theta i) := by
  have hcoord := congr_fun hqss i
  rw [EukaryoticDynamics.pRhs_apply, Pi.zero_apply, sub_eq_zero] at hcoord
  rw [eq_div_iff (ne_of_gt hpos)]
  linarith

end InputOutputDecoupling

/-! ### 4. Macro-Scale Hybrid Exchange Rate Bounds and Neural Surrogate Bridge -/

section MacroRatesAndSurrogateBridge

/-- Under the multiplicative hybrid exchange rate decomposition `q_{z,i} = v_{ext,i} · h`, when
`0 ≤ h(z, θ) ≤ 1`, the FBA-predicted metabolic exchange flux `|v_{ext,i}(e, Θ)|` upper-bounds
`|q_{z,i}(z, e, θ, Θ)|`. -/
theorem hybridExchangeRate_abs_le {nz ne nθ nΘ : ℕ}
    {qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ}
    (hqz : IsHybridExchangeRate qz vExt h)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (theta : Fin nθ → ℝ) (bigTheta : Fin nΘ → ℝ)
    (hh0 : 0 ≤ h z theta) (hh1 : h z theta ≤ 1) (i : Fin nz) :
    |qz z e theta bigTheta i| ≤ |vExt e bigTheta i| := by
  rw [(isHybridExchangeRate_iff qz vExt h).mp hqz z e theta bigTheta i, abs_mul, abs_of_nonneg hh0]
  exact mul_le_of_le_one_right (abs_nonneg _) hh1

/-- Sign preservation of the multiplicative hybrid exchange rate ansatz: when `h(z, θ) > 0`,
process exchange rate `q_{z,i}` is nonnegative if and only if FBA flux `v_{ext,i}` is
nonnegative. -/
theorem hybridExchangeRate_nonneg_iff {nz ne nθ nΘ : ℕ}
    {qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ}
    (hqz : IsHybridExchangeRate qz vExt h)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (theta : Fin nθ → ℝ) (bigTheta : Fin nΘ → ℝ)
    (hh : 0 < h z theta) (i : Fin nz) :
    0 ≤ qz z e theta bigTheta i ↔ 0 ≤ vExt e bigTheta i := by
  rw [(isHybridExchangeRate_iff qz vExt h).mp hqz z e theta bigTheta i]
  exact mul_nonneg_iff_of_pos_right hh

/-- Pointwise upper bound `q_{z,i} ≤ v_{ext,i}` for nonnegative FBA fluxes under `0 ≤ h ≤ 1`. -/
theorem hybridExchangeRate_le_of_nonneg {nz ne nθ nΘ : ℕ}
    {qz : (Fin nz → ℝ) → (Fin ne → ℝ) → (Fin nθ → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {vExt : (Fin ne → ℝ) → (Fin nΘ → ℝ) → (Fin nz → ℝ)}
    {h : (Fin nz → ℝ) → (Fin nθ → ℝ) → ℝ}
    (hqz : IsHybridExchangeRate qz vExt h)
    (z : Fin nz → ℝ) (e : Fin ne → ℝ) (theta : Fin nθ → ℝ) (bigTheta : Fin nΘ → ℝ)
    (i : Fin nz) (hv : 0 ≤ vExt e bigTheta i) (hh1 : h z theta ≤ 1) :
    qz z e theta bigTheta i ≤ vExt e bigTheta i := by
  rw [(isHybridExchangeRate_iff qz vExt h).mp hqz z e theta bigTheta i]
  exact mul_le_of_le_one_right hv hh1

/-- Nonnegativity of scalar ReLU activation `reluAct x ≥ 0`. -/
theorem reluAct_nonneg (x : ℝ) : 0 ≤ reluAct x := by
  rw [reluAct_apply]
  exact le_max_right x 0

/-- Identity of scalar ReLU on nonnegative inputs: `x ≥ 0 → reluAct x = x`. -/
theorem reluAct_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluAct x = x := by
  rw [reluAct_apply]
  exact max_eq_left hx

/-- Vanishing of scalar ReLU on nonpositive inputs: `x ≤ 0 → reluAct x = 0`. -/
theorem reluAct_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluAct x = 0 := by
  rw [reluAct_apply]
  exact max_eq_right hx

/-- Coordinatewise nonnegativity of vector ReLU activation `reluVec`. -/
theorem reluVec_nonneg (n : ℕ) (v : Fin n → ℝ) (i : Fin n) : 0 ≤ reluVec n v i := by
  rw [reluVec_apply]
  exact reluAct_nonneg (v i)

/-- Prefix layer-by-layer agreement between `FeedforwardSurrogate.ofMLPSpec A θ` and
`TauCeti.Neuromanifold.MLPSpec.evalPrefix A θ` across all layers `l : Fin (L + 1)`. -/
theorem feedforwardSurrogate_ofMLPSpec_evalLayer {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) (l : Fin (L + 1)) :
    (FeedforwardSurrogate.ofMLPSpec A θ).evalLayer x l = A.evalPrefix θ x l := by
  induction l using Fin.induction with
  | zero =>
    exact (FeedforwardSurrogate.evalLayer_zero (FeedforwardSurrogate.ofMLPSpec A θ) x).trans
      (A.evalPrefix_zero θ x).symm
  | succ l ih =>
    have hsucc := FeedforwardSurrogate.evalLayer_succ (FeedforwardSurrogate.ofMLPSpec A θ) x l
    have hpref := A.evalPrefix_succ θ x l
    refine hsucc.trans (hpref.symm ▸ ?_)
    ext j
    have hact := FeedforwardSurrogate.ofMLPSpec_activation A θ l
      ((FeedforwardSurrogate.ofMLPSpec A θ).weights l *ᵥ
        (FeedforwardSurrogate.ofMLPSpec A θ).evalLayer x l.castSucc +
        (FeedforwardSurrogate.ofMLPSpec A θ).biases l) j
    refine hact.trans ?_
    congr 1
    rw [Pi.add_apply, FeedforwardSurrogate.ofMLPSpec_weights,
      FeedforwardSurrogate.ofMLPSpec_biases, ih]
    rfl

/-- Equivalence between `FeedforwardSurrogate.eval` for `FeedforwardSurrogate.ofMLPSpec A θ` and
`TauCeti.Neuromanifold.MLPSpec.realize A θ`. -/
theorem feedforwardSurrogate_ofMLPSpec_eval {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    (x : Fin (A.width 0) → ℝ) :
    (FeedforwardSurrogate.ofMLPSpec A θ).eval x = A.realize θ x := by
  have heval := FeedforwardSurrogate.eval_def (FeedforwardSurrogate.ofMLPSpec A θ) x
  have hreal := A.realize_def θ x
  exact heval.trans ((feedforwardSurrogate_ofMLPSpec_evalLayer A θ x (Fin.last L)).trans hreal.symm)

end MacroRatesAndSurrogateBridge

end Papers.arxiv_2401_00670

end
