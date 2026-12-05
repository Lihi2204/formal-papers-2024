module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Oblapenko, Manuel Torrilhon,
   "Entropy-conservative high-order methods for high-enthalpy gas flows", arXiv:2403.16882 (v1),
   https://arxiv.org/abs/2403.16882v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2403_16882.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Internal Energy Closures, Entropy Calculus, State Jacobians, and Tadmor Potentials

Thermodynamic internal energy models, specific heats, smoothness and monotonicity properties,
Leibniz differentiation of the specific-entropy integral, explicit primitive-conservative Jacobian
matrices, chain-rule derivation of the entropy variables, Tadmor flux-potential identities, and
Harten–Lax–Levermore–Morokoff entropy Hessian positivity for two-dimensional high-enthalpy
compressible gas flows (`arXiv:2403.16882v1`), proved under standard Lean axioms.

## Main declarations

- **Calorically perfect and rigid-rotor diatomic closures**: `caloricallyPerfectEnergy`,
  `heatCapacityRatio`, `one_lt_heatCapacityRatio`, `cv_eq_div_heatCapacityRatio_sub_one`,
  `heatCapacityRatio_diatomic`, `translationalEnergy`, `rotationalEnergy`,
  `rotationalSpecificHeat`, `diatomicInternalEnergy`, `diatomicSpecificHeat`,
  `hasDerivAt_diatomicInternalEnergy`.
- **Infinite harmonic oscillator**: `infiniteHarmonicEnergy`, `infiniteHarmonicSpecificHeat`,
  `hasDerivAt_infiniteHarmonicEnergy`, `infiniteHarmonicSpecificHeat_pos`,
  `contDiffOn_infiniteHarmonicEnergy`, `contDiffOn_infiniteHarmonicSpecificHeat`,
  `hasDerivAt_diatomicInfiniteHarmonic`, `diatomicSpecificHeat_infiniteHarmonic_gt`,
  `strictMonoOn_diatomicInfiniteHarmonic`.
- **Cut-off harmonic and anharmonic oscillators**: `vibrationalPartition`,
  `cutoffOscillatorEnergy`, `cutoffOscillatorSpecificHeat`, `cutoffOscillatorSpecificHeatPrinted`,
  `cutoffHarmonicLevel`, `cutoffAnharmonicLevel`, `IsDissociationCutoff`,
  `oxygen_anharmonic_cutoff_35`, `nitrogen_anharmonic_cutoff_46`,
  `hasDerivAt_cutoffOscillatorEnergy`, `cutoffOscillatorSpecificHeat_nonneg`,
  `contDiffOn_cutoffOscillatorEnergy`, `contDiffOn_cutoffOscillatorSpecificHeat`,
  `cutoffOscillatorSpecificHeatPrinted_lt_zero`, `cutoffOscillatorSpecificHeatPrinted_ne_deriv`.
- **Entropy integral, state Jacobians, chain rule, Tadmor potentials, and Hessian positivity**:
  `hasDerivAt_entropyIntegral`, `primToConsJacobian`, `primToConsJacobianInv`,
  `primToConsJacobian_mul_inv`, `primToConsJacobianInv_mul`, `hasFDerivAt_primToCons`,
  `dotProductCLM`, `mathEntropyPrimGrad`, `shiftedMathEntropyPrimGrad`,
  `hasFDerivAt_mathEntropy_prim`, `hasFDerivAt_shiftedMathEntropyPrim`,
  `vecMul_mathEntropyPrimGrad_primToConsJacobianInv`,
  `vecMul_shiftedMathEntropyPrimGrad_primToConsJacobianInv`, `hasFDerivAt_shiftedMathEntropyCons`,
  `fderiv_shiftedMathEntropyCons_apply`, `dotProduct_entropyVarsPrim_eulerFluxXPrim`,
  `dotProduct_entropyVarsPrim_eulerFluxYPrim`, `tadmor_fluxPotential_eulerFluxXCons`,
  `tadmor_fluxPotential_eulerFluxYCons`, `entropyVarsPrimJacobian`,
  `hasFDerivAt_entropyVarsPrim`, `transpose_primToConsJacobian_mul_entropyVarsPrimJacobian`,
  `dotProduct_primToConsJacobian_entropyVarsPrimJacobian`,
  `dotProduct_primToConsJacobian_entropyVarsPrimJacobian_pos`, `posDef_entropyHessianCons`.

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2403.16882v1`):
- Section 2.1 (`\label{eq:iho}`, cut-off harmonic/anharmonic oscillator models, and O₂/N₂
  dissociation cut-offs): internal energy closures, specific heats, and regularity on
  $(0, \infty)$.
- Section 3.1:
  Leibniz rule for $\eta(T)$, explicit $4 \times 4$ Jacobians $\partial \mathbf{u} / \partial
  \mathbf{z}$ and $(\partial \mathbf{u} / \partial \mathbf{z})^{-1}$, entropy-variable chain rule
  (with `shiftedMathEntropy` accounting for the constant $k / m$ omitted on line 228), and
  Harten–Lax–Levermore–Morokoff convexity of the mathematical volume entropy.
- Section 3.2: Tadmor flux-potential identities
  $\psi_j = (k / m)\rho v_j$.

## Formalization Notes

In Section 2.1 (`sn-article.tex`, displayed equation on line 132), the printed cut-off oscillator
vibrational specific heat omits the normalization factor $1 / Z_{\mathrm{vibr}}$ before
$(\sum_i \varepsilon_{v,i} \exp(-\varepsilon_{v,i} / (k T)))^2$. Without this factor, the printed
formula (`cutoffOscillatorSpecificHeatPrinted`) takes strictly negative values at valid physical
parameters satisfying the dissociation-cutoff criterion
(`cutoffOscillatorSpecificHeatPrinted_lt_zero`) and disagrees with
$\mathrm{d}\varepsilon_{\mathrm{vibr}} / \mathrm{d}T$
(`cutoffOscillatorSpecificHeatPrinted_ne_deriv`). Restoring $1 / Z_{\mathrm{vibr}}$ yields the
exact Boltzmann energy-variance formula `cutoffOscillatorSpecificHeat`.
-/

public section

open Finset MeasureTheory Set
open scoped Interval Matrix Topology

namespace Papers.arxiv_2403_16882

noncomputable section

/-! ### 1. Calorically Perfect and Rigid-Rotor Diatomic Internal Energy Closures -/

/-- Calorically perfect specific internal energy $\varepsilon_{\mathrm{int}}(T) = c_v T$ for
constant specific heat $c_v$ at constant volume. -/
def caloricallyPerfectEnergy (cv T : ℝ) : ℝ := cv * T

theorem caloricallyPerfectEnergy_def (cv : ℝ) :
    caloricallyPerfectEnergy cv = fun T ↦ cv * T := by rfl

@[simp, grind =] theorem caloricallyPerfectEnergy_apply (cv T : ℝ) :
    caloricallyPerfectEnergy cv T = cv * T := by rfl

/-- Temperature derivative $\mathrm{d}(c_v T) / \mathrm{d}T = c_v$ of
`caloricallyPerfectEnergy`. -/
theorem hasDerivAt_caloricallyPerfectEnergy (cv T : ℝ) :
    HasDerivAt (caloricallyPerfectEnergy cv) cv T := by
  rw [caloricallyPerfectEnergy_def]
  simpa using (hasDerivAt_id T).const_mul cv

/-- Ratio of specific heats $\gamma = (c_v + k / m) / c_v$. -/
def heatCapacityRatio (k m cv : ℝ) : ℝ := (cv + k / m) / cv

theorem heatCapacityRatio_def :
    heatCapacityRatio = fun k m cv ↦ (cv + k / m) / cv := by rfl

@[simp, grind =] theorem heatCapacityRatio_apply (k m cv : ℝ) :
    heatCapacityRatio k m cv = (cv + k / m) / cv := by rfl

/-- For positive $k, m, c_v$, the adiabatic index satisfies $1 < \gamma$. -/
theorem one_lt_heatCapacityRatio {k m cv : ℝ} (hk : 0 < k) (hm : 0 < m) (hcv : 0 < cv) :
    1 < heatCapacityRatio k m cv := by
  rw [heatCapacityRatio_apply, add_div, div_self hcv.ne']
  linarith [div_pos (div_pos hk hm) hcv]

/-- Mayer relation recovering $c_v = (k / m) / (\gamma - 1)$ for positive $k, m, c_v$. -/
theorem cv_eq_div_heatCapacityRatio_sub_one {k m cv : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hcv : 0 < cv) :
    cv = (k / m) / (heatCapacityRatio k m cv - 1) := by
  rw [heatCapacityRatio_apply]
  have hkm : k / m ≠ 0 := (div_pos hk hm).ne'
  field_simp [hcv.ne', hm.ne', hk.ne', hkm]
  ring

/-- For room-temperature diatomic specific heat $c_v = (5 / 2)(k / m)$, the heat capacity ratio
equals $7 / 5 = 1.4$. -/
theorem heatCapacityRatio_diatomic {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    heatCapacityRatio k m ((5 / 2) * (k / m)) = 7 / 5 := by
  rw [heatCapacityRatio_apply]
  field_simp [hk.ne', hm.ne']
  norm_num

/-- Specific translational internal energy
$\varepsilon_{\mathrm{tr}}(T) = \frac{3}{2} k T / m$. -/
def translationalEnergy (k m T : ℝ) : ℝ := (3 / 2) * k * T / m

theorem translationalEnergy_def (k m : ℝ) :
    translationalEnergy k m = fun T ↦ (3 / 2) * k * T / m := by rfl

@[simp, grind =] theorem translationalEnergy_apply (k m T : ℝ) :
    translationalEnergy k m T = (3 / 2) * k * T / m := by rfl

/-- Temperature derivative of `translationalEnergy`. -/
theorem hasDerivAt_translationalEnergy (k m T : ℝ) :
    HasDerivAt (translationalEnergy k m) ((3 / 2) * (k / m)) T := by
  have hEq : translationalEnergy k m = fun τ ↦ ((3 / 2) * (k / m)) * τ := by
    ext τ; rw [translationalEnergy_apply]; ring
  rw [hEq]
  simpa using (hasDerivAt_id T).const_mul ((3 / 2) * (k / m))

/-- Specific rotational internal energy $\varepsilon_{\mathrm{rot}}(T) = k T / m$ of a fully
excited linear rigid rotor. -/
def rotationalEnergy (k m T : ℝ) : ℝ := k * T / m

theorem rotationalEnergy_def (k m : ℝ) :
    rotationalEnergy k m = fun T ↦ k * T / m := by rfl

@[simp, grind =] theorem rotationalEnergy_apply (k m T : ℝ) :
    rotationalEnergy k m T = k * T / m := by rfl

/-- Constant rotational specific heat $c_{v,\mathrm{rot}} = k / m$ of a fully excited rigid
rotor. -/
def rotationalSpecificHeat (k m : ℝ) : ℝ := k / m

theorem rotationalSpecificHeat_def : rotationalSpecificHeat = fun k m ↦ k / m := by rfl

@[simp, grind =] theorem rotationalSpecificHeat_apply (k m : ℝ) :
    rotationalSpecificHeat k m = k / m := by rfl

/-- Temperature derivative of `rotationalEnergy` equals `rotationalSpecificHeat`. -/
theorem hasDerivAt_rotationalEnergy (k m T : ℝ) :
    HasDerivAt (rotationalEnergy k m) (rotationalSpecificHeat k m) T := by
  have hEq : rotationalEnergy k m = fun τ ↦ rotationalSpecificHeat k m * τ := by
    ext τ; simp [rotationalEnergy_apply, rotationalSpecificHeat_apply]; ring
  rw [hEq]
  simpa using (hasDerivAt_id T).const_mul (rotationalSpecificHeat k m)

/-- Rigid-rotor diatomic specific internal energy
$\varepsilon_{\mathrm{int}}(T) = \varepsilon_{\mathrm{tr}}(T) + \varepsilon_{\mathrm{rot}}(T) +
\varepsilon_{\mathrm{vibr}}(T)$. -/
def diatomicInternalEnergy (k m : ℝ) (εVibr : ℝ → ℝ) (T : ℝ) : ℝ :=
  translationalEnergy k m T + rotationalEnergy k m T + εVibr T

theorem diatomicInternalEnergy_def (k m : ℝ) (εVibr : ℝ → ℝ) :
    diatomicInternalEnergy k m εVibr =
      fun T ↦ translationalEnergy k m T + rotationalEnergy k m T + εVibr T := by rfl

@[simp, grind =] theorem diatomicInternalEnergy_apply (k m : ℝ) (εVibr : ℝ → ℝ) (T : ℝ) :
    diatomicInternalEnergy k m εVibr T =
      translationalEnergy k m T + rotationalEnergy k m T + εVibr T := by rfl

/-- Combined translational-rotational simplification
$\varepsilon_{\mathrm{int}}(T) = \frac{5}{2}(k / m)T + \varepsilon_{\mathrm{vibr}}(T)$. -/
theorem diatomicInternalEnergy_eq (k m : ℝ) (εVibr : ℝ → ℝ) (T : ℝ) :
    diatomicInternalEnergy k m εVibr T = (5 / 2) * (k / m) * T + εVibr T := by
  simp only [diatomicInternalEnergy_apply, translationalEnergy_apply, rotationalEnergy_apply]
  ring

/-- Total specific heat at constant volume
$c_v(T) = \frac{5}{2}(k / m) + c_{v,\mathrm{vibr}}(T)$ for a rigid-rotor diatomic gas. -/
def diatomicSpecificHeat (k m : ℝ) (cvVibr : ℝ → ℝ) (T : ℝ) : ℝ :=
  (5 / 2) * (k / m) + cvVibr T

theorem diatomicSpecificHeat_def (k m : ℝ) (cvVibr : ℝ → ℝ) :
    diatomicSpecificHeat k m cvVibr = fun T ↦ (5 / 2) * (k / m) + cvVibr T := by rfl

@[simp, grind =] theorem diatomicSpecificHeat_apply (k m : ℝ) (cvVibr : ℝ → ℝ) (T : ℝ) :
    diatomicSpecificHeat k m cvVibr T = (5 / 2) * (k / m) + cvVibr T := by rfl

/-- Temperature derivative of `diatomicInternalEnergy` equals `diatomicSpecificHeat`. -/
theorem hasDerivAt_diatomicInternalEnergy (k m : ℝ) {εVibr cvVibr : ℝ → ℝ} {T : ℝ}
    (hVibr : HasDerivAt εVibr (cvVibr T) T) :
    HasDerivAt (diatomicInternalEnergy k m εVibr) (diatomicSpecificHeat k m cvVibr T) T := by
  have htr := (hasDerivAt_translationalEnergy k m T).add (hasDerivAt_rotationalEnergy k m T)
  have hsum := htr.add hVibr
  have hval : (3 / 2) * (k / m) + rotationalSpecificHeat k m + cvVibr T =
      diatomicSpecificHeat k m cvVibr T := by
    simp only [rotationalSpecificHeat_apply, diatomicSpecificHeat_apply]; ring
  rw [diatomicInternalEnergy_def, ← hval]
  exact hsum

/-! ### 2. Infinite Harmonic Oscillator Vibrational Model -/

/-- Infinite harmonic oscillator vibrational energy
$\varepsilon_{\mathrm{vibr}}(T) = (k / m) \theta_v / (\exp(\theta_v / T) - 1)$. -/
def infiniteHarmonicEnergy (k m θv T : ℝ) : ℝ :=
  (k / m) * (θv / (Real.exp (θv / T) - 1))

theorem infiniteHarmonicEnergy_def (k m θv : ℝ) :
    infiniteHarmonicEnergy k m θv =
      fun T ↦ (k / m) * (θv / (Real.exp (θv / T) - 1)) := by rfl

@[simp, grind =] theorem infiniteHarmonicEnergy_apply (k m θv T : ℝ) :
    infiniteHarmonicEnergy k m θv T = (k / m) * (θv / (Real.exp (θv / T) - 1)) := by rfl

/-- Infinite harmonic oscillator vibrational specific heat
$c_{v,\mathrm{vibr}}(T) = (k / m) \theta_v^2 \exp(\theta_v / T) /
(T^2 (\exp(\theta_v / T) - 1)^2)$. -/
def infiniteHarmonicSpecificHeat (k m θv T : ℝ) : ℝ :=
  (k / m) * (θv ^ 2 * Real.exp (θv / T) / (T ^ 2 * (Real.exp (θv / T) - 1) ^ 2))

theorem infiniteHarmonicSpecificHeat_def (k m θv : ℝ) :
    infiniteHarmonicSpecificHeat k m θv =
      fun T ↦ (k / m) *
        (θv ^ 2 * Real.exp (θv / T) / (T ^ 2 * (Real.exp (θv / T) - 1) ^ 2)) := by rfl

@[simp, grind =] theorem infiniteHarmonicSpecificHeat_apply (k m θv T : ℝ) :
    infiniteHarmonicSpecificHeat k m θv T =
      (k / m) * (θv ^ 2 * Real.exp (θv / T) / (T ^ 2 * (Real.exp (θv / T) - 1) ^ 2)) := by rfl

private lemma exp_div_sub_one_pos {θv T : ℝ} (hθ : 0 < θv) (hT : 0 < T) :
    0 < Real.exp (θv / T) - 1 := by
  have hquot : 0 < θv / T := div_pos hθ hT
  linarith [Real.one_lt_exp_iff.mpr hquot]

/-- Exact temperature derivative $\mathrm{d}\varepsilon_{\mathrm{vibr}} / \mathrm{d}T =
c_{v,\mathrm{vibr}}$ for the infinite harmonic oscillator on $T > 0$ with $\theta_v > 0$. -/
theorem hasDerivAt_infiniteHarmonicEnergy (k m : ℝ) {θv T : ℝ} (hθ : 0 < θv) (hT : 0 < T) :
    HasDerivAt (infiniteHarmonicEnergy k m θv) (infiniteHarmonicSpecificHeat k m θv T) T := by
  have hden_pos : 0 < Real.exp (θv / T) - 1 := exp_div_sub_one_pos hθ hT
  have h1 : HasDerivAt (fun τ : ℝ ↦ θv / τ) (-θv / T ^ 2) T := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hT.ne').const_mul θv
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (θv / τ) - 1)
      (Real.exp (θv / T) * (-θv / T ^ 2)) T := by
    simpa using (Real.hasDerivAt_exp (θv / T)).comp T h1 |>.sub_const 1
  have h3 : HasDerivAt (fun τ : ℝ ↦ θv / (Real.exp (θv / τ) - 1))
      ((0 * (Real.exp (θv / T) - 1) - θv * (Real.exp (θv / T) * (-θv / T ^ 2))) /
        (Real.exp (θv / T) - 1) ^ 2) T :=
    (hasDerivAt_const T θv).div h2 hden_pos.ne'
  have h4 := h3.const_mul (k / m)
  rw [infiniteHarmonicEnergy_def]
  refine h4.congr_deriv ?_
  rw [infiniteHarmonicSpecificHeat_apply]
  field_simp [hT.ne', hden_pos.ne']
  ring

/-- Positivity $0 < c_{v,\mathrm{vibr}}(T)$ of the infinite harmonic oscillator specific heat for
$k, m, \theta_v, T > 0$. -/
theorem infiniteHarmonicSpecificHeat_pos {k m θv T : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hθ : 0 < θv) (hT : 0 < T) :
    0 < infiniteHarmonicSpecificHeat k m θv T := by
  rw [infiniteHarmonicSpecificHeat_apply]
  exact mul_pos (div_pos hk hm)
    (div_pos (mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _))
      (mul_pos (sq_pos_of_pos hT) (sq_pos_of_pos (exp_div_sub_one_pos hθ hT))))

/-- $C^2$ smoothness of `infiniteHarmonicEnergy` on $(0, \infty)$ for $\theta_v > 0$. -/
theorem contDiffOn_infiniteHarmonicEnergy (k m : ℝ) {θv : ℝ} (hθ : 0 < θv) :
    ContDiffOn ℝ 2 (infiniteHarmonicEnergy k m θv) (Ioi 0) := by
  rw [infiniteHarmonicEnergy_def]
  have hquot : ContDiffOn ℝ 2 (fun T : ℝ ↦ θv / T) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun T hT ↦ (mem_Ioi.mp hT).ne')
  have hden : ContDiffOn ℝ 2 (fun T : ℝ ↦ Real.exp (θv / T) - 1) (Ioi 0) :=
    hquot.exp.sub contDiffOn_const
  exact contDiffOn_const.mul (contDiffOn_const.div hden
    (fun T hT ↦ (exp_div_sub_one_pos hθ (mem_Ioi.mp hT)).ne'))

/-- $C^2$ smoothness of `infiniteHarmonicSpecificHeat` on $(0, \infty)$ for $\theta_v > 0$. -/
theorem contDiffOn_infiniteHarmonicSpecificHeat (k m : ℝ) {θv : ℝ} (hθ : 0 < θv) :
    ContDiffOn ℝ 2 (infiniteHarmonicSpecificHeat k m θv) (Ioi 0) := by
  rw [infiniteHarmonicSpecificHeat_def]
  have hquot : ContDiffOn ℝ 2 (fun T : ℝ ↦ θv / T) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun T hT ↦ (mem_Ioi.mp hT).ne')
  have hnum : ContDiffOn ℝ 2 (fun T : ℝ ↦ θv ^ 2 * Real.exp (θv / T)) (Ioi 0) :=
    contDiffOn_const.mul hquot.exp
  have hden : ContDiffOn ℝ 2 (fun T : ℝ ↦ T ^ 2 * (Real.exp (θv / T) - 1) ^ 2) (Ioi 0) :=
    (contDiffOn_id.pow 2).mul ((hquot.exp.sub contDiffOn_const).pow 2)
  refine contDiffOn_const.mul (hnum.div hden (fun T hT ↦ ?_))
  have hTpos : 0 < T := mem_Ioi.mp hT
  exact (mul_pos (sq_pos_of_pos hTpos) (sq_pos_of_pos (exp_div_sub_one_pos hθ hTpos))).ne'

/-- Derivative of the diatomic internal energy closed by the infinite harmonic oscillator. -/
theorem hasDerivAt_diatomicInfiniteHarmonic (k m : ℝ) {θv T : ℝ} (hθ : 0 < θv) (hT : 0 < T) :
    HasDerivAt (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv))
      (diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv) T) T :=
  hasDerivAt_diatomicInternalEnergy k m (hasDerivAt_infiniteHarmonicEnergy k m hθ hT)

/-- Lower bound $\frac{5}{2}(k / m) < c_v(T)$ for a rigid-rotor diatomic gas with infinite
harmonic oscillator vibrational excitation. -/
theorem diatomicSpecificHeat_infiniteHarmonic_gt {k m θv T : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hθ : 0 < θv) (hT : 0 < T) :
    (5 / 2) * (k / m) < diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv) T := by
  rw [diatomicSpecificHeat_apply]
  linarith [infiniteHarmonicSpecificHeat_pos hk hm hθ hT]

/-- Strict monotonicity of the diatomic internal energy with infinite harmonic oscillator
vibrations on $(0, \infty)$, ensuring unique invertibility $T(\varepsilon_{\mathrm{int}})$. -/
theorem strictMonoOn_diatomicInfiniteHarmonic {k m θv : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hθ : 0 < θv) :
    StrictMonoOn (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv)) (Ioi 0) := by
  have hdiff : ∀ T ∈ Ioi (0 : ℝ),
      HasDerivAt (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv))
        (diatomicSpecificHeat k m (infiniteHarmonicSpecificHeat k m θv) T) T :=
    fun T hT ↦ hasDerivAt_diatomicInfiniteHarmonic k m hθ (mem_Ioi.mp hT)
  have hcont : ContinuousOn (diatomicInternalEnergy k m (infiniteHarmonicEnergy k m θv))
      (Ioi 0) := fun T hT ↦ (hdiff T hT).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont (fun T hT ↦ ?_)
  rw [interior_Ioi] at hT
  rw [(hdiff T hT).deriv]
  exact lt_trans (mul_pos (by norm_num) (div_pos hk hm))
    (diatomicSpecificHeat_infiniteHarmonic_gt hk hm hθ (mem_Ioi.mp hT))

/-! ### 3. Cut-Off Harmonic and Anharmonic Oscillator Models -/

/-- Vibrational partition function $Z_{\mathrm{vibr}}(T) = \sum_{i = 0}^{i_{\max}}
\exp(-\varepsilon_{v,i} / (k T))$. -/
def vibrationalPartition (k : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∑ i ∈ range (iMax + 1), Real.exp (-εv i / (k * T))

theorem vibrationalPartition_def (k : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) :
    vibrationalPartition k iMax εv =
      fun T ↦ ∑ i ∈ range (iMax + 1), Real.exp (-εv i / (k * T)) := by rfl

@[simp, grind =] theorem vibrationalPartition_apply (k : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) :
    vibrationalPartition k iMax εv T =
      ∑ i ∈ range (iMax + 1), Real.exp (-εv i / (k * T)) := by rfl

/-- Strict positivity $0 < Z_{\mathrm{vibr}}(T)$ of the vibrational partition function. -/
theorem vibrationalPartition_pos (k : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) :
    0 < vibrationalPartition k iMax εv T := by
  rw [vibrationalPartition_apply]
  exact sum_pos (fun i _ ↦ Real.exp_pos _) ⟨0, mem_range.mpr (Nat.succ_pos iMax)⟩

/-- Cut-off oscillator specific vibrational energy
$\varepsilon_{\mathrm{vibr}}(T) = (1 / (m Z_{\mathrm{vibr}}(T)))
\sum_{i = 0}^{i_{\max}} \varepsilon_{v,i} \exp(-\varepsilon_{v,i} / (k T))$. -/
def cutoffOscillatorEnergy (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) : ℝ :=
  (1 / (m * vibrationalPartition k iMax εv T)) *
    ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))

theorem cutoffOscillatorEnergy_def (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) :
    cutoffOscillatorEnergy k m iMax εv = fun T ↦
      (1 / (m * vibrationalPartition k iMax εv T)) *
        ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T)) := by rfl

@[simp, grind =] theorem cutoffOscillatorEnergy_apply (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ)
    (T : ℝ) :
    cutoffOscillatorEnergy k m iMax εv T =
      (1 / (m * vibrationalPartition k iMax εv T)) *
        ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T)) := by rfl

/-- Exact Boltzmann-variance vibrational specific heat of the cut-off oscillator, including the
normalization factor $1 / Z_{\mathrm{vibr}}$ before the squared first moment. -/
def cutoffOscillatorSpecificHeat (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) : ℝ :=
  let Z := vibrationalPartition k iMax εv T
  (1 / (m * Z)) * (1 / (k * T ^ 2)) *
    ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
      (1 / Z) * (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2)

theorem cutoffOscillatorSpecificHeat_def (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) :
    cutoffOscillatorSpecificHeat k m iMax εv = fun T ↦
      let Z := vibrationalPartition k iMax εv T
      (1 / (m * Z)) * (1 / (k * T ^ 2)) *
        ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
          (1 / Z) * (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2) := by rfl

@[simp, grind =] theorem cutoffOscillatorSpecificHeat_apply (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ)
    (T : ℝ) :
    cutoffOscillatorSpecificHeat k m iMax εv T =
      let Z := vibrationalPartition k iMax εv T
      (1 / (m * Z)) * (1 / (k * T ^ 2)) *
        ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
          (1 / Z) * (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2) := by rfl

/-- Unnormalized expression for the cut-off oscillator vibrational specific heat omitting the
factor $1 / Z_{\mathrm{vibr}}$ before the squared first moment. -/
def cutoffOscillatorSpecificHeatPrinted (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) (T : ℝ) : ℝ :=
  let Z := vibrationalPartition k iMax εv T
  (1 / (m * Z)) * (1 / (k * T ^ 2)) *
    ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
      (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2)

theorem cutoffOscillatorSpecificHeatPrinted_def (k m : ℝ) (iMax : ℕ) (εv : ℕ → ℝ) :
    cutoffOscillatorSpecificHeatPrinted k m iMax εv = fun T ↦
      let Z := vibrationalPartition k iMax εv T
      (1 / (m * Z)) * (1 / (k * T ^ 2)) *
        ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
          (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2) := by rfl

@[simp, grind =] theorem cutoffOscillatorSpecificHeatPrinted_apply (k m : ℝ) (iMax : ℕ)
    (εv : ℕ → ℝ) (T : ℝ) :
    cutoffOscillatorSpecificHeatPrinted k m iMax εv T =
      let Z := vibrationalPartition k iMax εv T
      (1 / (m * Z)) * (1 / (k * T ^ 2)) *
        ((∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) -
          (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) ^ 2) := by rfl

/-- Harmonic vibrational energy level $\varepsilon_{v,i} = (i + 1 / 2) k \theta_v$. -/
def cutoffHarmonicLevel (k θv : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * k * θv

theorem cutoffHarmonicLevel_def (k θv : ℝ) :
    cutoffHarmonicLevel k θv = fun i : ℕ ↦ ((i : ℝ) + 1 / 2) * k * θv := by rfl

@[simp, grind =] theorem cutoffHarmonicLevel_apply (k θv : ℝ) (i : ℕ) :
    cutoffHarmonicLevel k θv i = ((i : ℝ) + 1 / 2) * k * θv := by rfl

/-- Second-order anharmonic vibrational energy level
$\varepsilon_{v,i} = (i + 1 / 2) k \theta_v - (i + 1 / 2)^2 k \theta_{v,\mathrm{anh}}$. -/
def cutoffAnharmonicLevel (k θv θvAnh : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1 / 2) * k * θv - ((i : ℝ) + 1 / 2) ^ 2 * k * θvAnh

theorem cutoffAnharmonicLevel_def (k θv θvAnh : ℝ) :
    cutoffAnharmonicLevel k θv θvAnh = fun i : ℕ ↦
      ((i : ℝ) + 1 / 2) * k * θv - ((i : ℝ) + 1 / 2) ^ 2 * k * θvAnh := by rfl

@[simp, grind =] theorem cutoffAnharmonicLevel_apply (k θv θvAnh : ℝ) (i : ℕ) :
    cutoffAnharmonicLevel k θv θvAnh i =
      ((i : ℝ) + 1 / 2) * k * θv - ((i : ℝ) + 1 / 2) ^ 2 * k * θvAnh := by rfl

/-- Dissociation-energy cut-off condition $\varepsilon_{v, i_{\max}} < D <
\varepsilon_{v, i_{\max} + 1}$ determining the maximum bound vibrational level $i_{\max}$. -/
def IsDissociationCutoff (D : ℝ) (εv : ℕ → ℝ) (iMax : ℕ) : Prop :=
  εv iMax < D ∧ D < εv (iMax + 1)

theorem isDissociationCutoff_def (D : ℝ) (εv : ℕ → ℝ) (iMax : ℕ) :
    IsDissociationCutoff D εv iMax = (εv iMax < D ∧ D < εv (iMax + 1)) := by rfl

@[simp, grind =] theorem isDissociationCutoff_iff (D : ℝ) (εv : ℕ → ℝ) (iMax : ℕ) :
    IsDissociationCutoff D εv iMax ↔ εv iMax < D ∧ D < εv (iMax + 1) := Iff.rfl

/-- Molecular oxygen anharmonic vibrational spectrum ($\theta_v = 2273.5\,\mathrm{K}$,
$\theta_{v,\mathrm{anh}} = 17.366\,\mathrm{K}$, $D = 59364\,\mathrm{K}$) has dissociation cut-off
at $i_{\max} = 35$ (36 vibrational levels `0..35`). -/
theorem oxygen_anharmonic_cutoff_35 :
    IsDissociationCutoff 59364 (cutoffAnharmonicLevel 1 2273.5 17.366) 35 := by
  rw [isDissociationCutoff_iff, cutoffAnharmonicLevel_apply, cutoffAnharmonicLevel_apply]
  norm_num

/-- Molecular nitrogen anharmonic vibrational spectrum ($\theta_v = 3393.48\,\mathrm{K}$,
$\theta_{v,\mathrm{anh}} = 20.603\,\mathrm{K}$, $D = 113252\,\mathrm{K}$) has dissociation cut-off
at $i_{\max} = 46$ (47 vibrational levels `0..46`). -/
theorem nitrogen_anharmonic_cutoff_46 :
    IsDissociationCutoff 113252 (cutoffAnharmonicLevel 1 3393.48 20.603) 46 := by
  rw [isDissociationCutoff_iff, cutoffAnharmonicLevel_apply, cutoffAnharmonicLevel_apply]
  norm_num

private lemma hasDerivAt_boltzmannWeight {k T : ℝ} (hk : 0 < k) (hT : 0 < T) (e : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-e / (k * τ)))
      (Real.exp (-e / (k * T)) * (e / (k * T ^ 2))) T := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ (-e / k) * τ⁻¹) ((-e / k) * (-(T ^ 2)⁻¹)) T :=
    (hasDerivAt_inv hT.ne').const_mul (-e / k)
  have hEq : (fun τ : ℝ ↦ -e / (k * τ)) = fun τ : ℝ ↦ (-e / k) * τ⁻¹ := by ext τ; ring
  have h2 : HasDerivAt (fun τ : ℝ ↦ -e / (k * τ)) (e / (k * T ^ 2)) T := by
    rw [hEq]
    exact h1.congr_deriv (by field_simp [hk.ne', hT.ne'])
  exact (Real.hasDerivAt_exp (-e / (k * T))).comp T h2

/-- Exact temperature derivative $\mathrm{d}\varepsilon_{\mathrm{vibr}} / \mathrm{d}T =
c_{v,\mathrm{vibr}}$ for the cut-off oscillator with repaired Boltzmann-variance specific heat
`cutoffOscillatorSpecificHeat`. -/
theorem hasDerivAt_cutoffOscillatorEnergy {k m T : ℝ} (hk : 0 < k) (hm : 0 < m) (hT : 0 < T)
    (iMax : ℕ) (εv : ℕ → ℝ) :
    HasDerivAt (cutoffOscillatorEnergy k m iMax εv)
      (cutoffOscillatorSpecificHeat k m iMax εv T) T := by
  have hZpos : 0 < vibrationalPartition k iMax εv T := vibrationalPartition_pos k iMax εv T
  have hZ : HasDerivAt (vibrationalPartition k iMax εv)
      (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T)) / (k * T ^ 2)) T := by
    rw [vibrationalPartition_def]
    refine (HasDerivAt.fun_sum (u := range (iMax + 1))
      (fun i _ ↦ hasDerivAt_boltzmannWeight hk hT (εv i))).congr_deriv ?_
    exact sum_congr rfl (fun i _ ↦ by ring)
  have hNum : HasDerivAt
      (fun τ : ℝ ↦ ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * τ)))
      (∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T)) / (k * T ^ 2)) T := by
    refine (HasDerivAt.fun_sum (u := range (iMax + 1))
      (fun i _ ↦ (hasDerivAt_boltzmannWeight hk hT (εv i)).const_mul (εv i))).congr_deriv ?_
    exact sum_congr rfl (fun i _ ↦ by ring)
  have hmZ : HasDerivAt (fun τ : ℝ ↦ m * vibrationalPartition k iMax εv τ)
      (m * (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T)) / (k * T ^ 2))) T :=
    hZ.const_mul m
  have hEq : cutoffOscillatorEnergy k m iMax εv =
      fun τ ↦ (∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * τ))) /
        (m * vibrationalPartition k iMax εv τ) := by
    ext τ; rw [cutoffOscillatorEnergy_apply, one_div_mul_eq_div]
  rw [hEq]
  refine (hNum.div hmZ (mul_ne_zero hm.ne' hZpos.ne')).congr_deriv ?_
  rw [cutoffOscillatorSpecificHeat_apply]
  simp only [← sum_div]
  field_simp [hk.ne', hm.ne', hT.ne', hZpos.ne']

/-- Nonnegativity $0 \le c_{v,\mathrm{vibr}}(T)$ of the repaired cut-off oscillator specific heat
for $k, m, T > 0$, proved via Cauchy–Schwarz on the Boltzmann weights. -/
theorem cutoffOscillatorSpecificHeat_nonneg {k m T : ℝ} (hk : 0 < k) (hm : 0 < m) (hT : 0 < T)
    (iMax : ℕ) (εv : ℕ → ℝ) :
    0 ≤ cutoffOscillatorSpecificHeat k m iMax εv T := by
  rw [cutoffOscillatorSpecificHeat_apply]
  set s := range (iMax + 1)
  set w : ℕ → ℝ := fun i ↦ Real.exp (-εv i / (k * T))
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ (Real.exp_pos _).le
  have hZpos : 0 < vibrationalPartition k iMax εv T := vibrationalPartition_pos k iMax εv T
  have hpre : 0 ≤ (1 / (m * vibrationalPartition k iMax εv T)) * (1 / (k * T ^ 2)) :=
    mul_nonneg (one_div_nonneg.mpr (mul_pos hm hZpos).le)
      (one_div_nonneg.mpr (mul_pos hk (sq_pos_of_pos hT)).le)
  refine mul_nonneg hpre ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ εv i * Real.sqrt (w i))
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (εv i * Real.sqrt (w i))) = ∑ i ∈ s, εv i * w i := by
    refine sum_congr rfl (fun i _ ↦ ?_)
    calc Real.sqrt (w i) * (εv i * Real.sqrt (w i))
        = εv i * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = εv i * w i := by rw [Real.mul_self_sqrt (hw_nonneg i)]
  have h2 : (∑ i ∈ s, Real.sqrt (w i) ^ 2) = vibrationalPartition k iMax εv T := by
    rw [vibrationalPartition_apply]
    exact sum_congr rfl (fun i _ ↦ Real.sq_sqrt (hw_nonneg i))
  have h3 : (∑ i ∈ s, (εv i * Real.sqrt (w i)) ^ 2) = ∑ i ∈ s, εv i ^ 2 * w i := by
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [mul_pow, Real.sq_sqrt (hw_nonneg i)]
  rw [h1, h2, h3] at hcs
  rw [sub_nonneg, one_div_mul_eq_div, div_le_iff₀' hZpos]
  exact hcs

private lemma contDiffOn_boltzmannWeight {k : ℝ} (hk : 0 < k) (e : ℝ) :
    ContDiffOn ℝ 2 (fun T : ℝ ↦ Real.exp (-e / (k * T))) (Ioi 0) :=
  (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
    (fun _ hT ↦ mul_ne_zero hk.ne' (mem_Ioi.mp hT).ne')).exp

/-- $C^2$ smoothness of `cutoffOscillatorEnergy` on $(0, \infty)$ for $k, m > 0$. -/
theorem contDiffOn_cutoffOscillatorEnergy {k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    (iMax : ℕ) (εv : ℕ → ℝ) :
    ContDiffOn ℝ 2 (cutoffOscillatorEnergy k m iMax εv) (Ioi 0) := by
  rw [cutoffOscillatorEnergy_def]
  have hZ : ContDiffOn ℝ 2 (vibrationalPartition k iMax εv) (Ioi 0) := by
    rw [vibrationalPartition_def]
    exact ContDiffOn.sum (fun i _ ↦ contDiffOn_boltzmannWeight hk (εv i))
  have hNum : ContDiffOn ℝ 2
      (fun T : ℝ ↦ ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) (Ioi 0) :=
    ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (contDiffOn_boltzmannWeight hk (εv i)))
  exact (contDiffOn_const.div (contDiffOn_const.mul hZ)
    (fun T _ ↦ mul_ne_zero hm.ne' (vibrationalPartition_pos k iMax εv T).ne')).mul hNum

/-- $C^2$ smoothness of `cutoffOscillatorSpecificHeat` on $(0, \infty)$ for $k, m > 0$. -/
theorem contDiffOn_cutoffOscillatorSpecificHeat {k m : ℝ} (hk : 0 < k) (hm : 0 < m)
    (iMax : ℕ) (εv : ℕ → ℝ) :
    ContDiffOn ℝ 2 (cutoffOscillatorSpecificHeat k m iMax εv) (Ioi 0) := by
  rw [cutoffOscillatorSpecificHeat_def]
  have hZ : ContDiffOn ℝ 2 (vibrationalPartition k iMax εv) (Ioi 0) := by
    rw [vibrationalPartition_def]
    exact ContDiffOn.sum (fun i _ ↦ contDiffOn_boltzmannWeight hk (εv i))
  have hZne : ∀ T ∈ Ioi (0 : ℝ), vibrationalPartition k iMax εv T ≠ 0 :=
    fun T _ ↦ (vibrationalPartition_pos k iMax εv T).ne'
  have hpre1 : ContDiffOn ℝ 2 (fun T : ℝ ↦ 1 / (m * vibrationalPartition k iMax εv T))
      (Ioi 0) :=
    contDiffOn_const.div (contDiffOn_const.mul hZ) (fun T hT ↦ mul_ne_zero hm.ne' (hZne T hT))
  have hpre2 : ContDiffOn ℝ 2 (fun T : ℝ ↦ 1 / (k * T ^ 2)) (Ioi 0) :=
    contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
      (fun _ hT ↦ mul_ne_zero hk.ne' (sq_pos_of_pos (mem_Ioi.mp hT)).ne')
  have hS2 : ContDiffOn ℝ 2
      (fun T : ℝ ↦ ∑ i ∈ range (iMax + 1), εv i ^ 2 * Real.exp (-εv i / (k * T))) (Ioi 0) :=
    ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (contDiffOn_boltzmannWeight hk (εv i)))
  have hS1 : ContDiffOn ℝ 2
      (fun T : ℝ ↦ ∑ i ∈ range (iMax + 1), εv i * Real.exp (-εv i / (k * T))) (Ioi 0) :=
    ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (contDiffOn_boltzmannWeight hk (εv i)))
  exact (hpre1.mul hpre2).mul (hS2.sub ((contDiffOn_const.div hZ hZne).mul (hS1.pow 2)))

/-- For a two-level cut-off harmonic oscillator (`iMax = 1`, `k = 1`, `m = 1`, `θv = 1`) at
physical temperature `T = 10 > 0`, `cutoffOscillatorSpecificHeatPrinted` is strictly negative. -/
theorem cutoffOscillatorSpecificHeatPrinted_lt_zero :
    cutoffOscillatorSpecificHeatPrinted 1 1 1 (cutoffHarmonicLevel 1 1) 10 < 0 := by
  rw [cutoffOscillatorSpecificHeatPrinted_apply]
  have hZpos : 0 < vibrationalPartition 1 1 (cutoffHarmonicLevel 1 1) 10 :=
    vibrationalPartition_pos 1 1 (cutoffHarmonicLevel 1 1) 10
  have hpre : 0 < (1 / (1 * vibrationalPartition 1 1 (cutoffHarmonicLevel 1 1) 10)) *
      (1 / (1 * (10 : ℝ) ^ 2)) :=
    mul_pos (one_div_pos.mpr (by linarith)) (by norm_num)
  refine mul_neg_of_pos_of_neg hpre ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    cutoffHarmonicLevel_apply]
  norm_num
  have he0_lt : Real.exp (-1 / 20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he1_lt : Real.exp (-3 / 20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he0_ge : 19 / 20 ≤ Real.exp (-1 / 20) := by
    linarith [Real.add_one_le_exp (-1 / 20)]
  have he1_ge : 17 / 20 ≤ Real.exp (-3 / 20) := by
    linarith [Real.add_one_le_exp (-3 / 20)]
  have hsum_ge : (7 / 4 : ℝ) ≤ (1 / 2) * Real.exp (-1 / 20) + (3 / 2) * Real.exp (-3 / 20) := by
    linarith
  have hsq_ge : (7 / 4 : ℝ) ^ 2 ≤
      ((1 / 2) * Real.exp (-1 / 20) + (3 / 2) * Real.exp (-3 / 20)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hsum_ge 2
  nlinarith

/-- At the physical parameters `k = 1, m = 1, θv = 1, iMax = 1, T = 10`,
`cutoffOscillatorSpecificHeatPrinted` disagrees with the exact temperature derivative
$\mathrm{d}\varepsilon_{\mathrm{vibr}} / \mathrm{d}T$. -/
theorem cutoffOscillatorSpecificHeatPrinted_ne_deriv :
    cutoffOscillatorSpecificHeatPrinted 1 1 1 (cutoffHarmonicLevel 1 1) 10 ≠
      deriv (cutoffOscillatorEnergy 1 1 1 (cutoffHarmonicLevel 1 1)) 10 := by
  rw [(hasDerivAt_cutoffOscillatorEnergy (by norm_num) (by norm_num) (by norm_num)
    1 (cutoffHarmonicLevel 1 1)).deriv]
  have hlt := cutoffOscillatorSpecificHeatPrinted_lt_zero
  have hge := cutoffOscillatorSpecificHeat_nonneg (k := 1) (m := 1) (T := 10)
    (by norm_num) (by norm_num) (by norm_num) 1 (cutoffHarmonicLevel 1 1)
  linarith

/-! ### 4. Leibniz Rule for `entropyIntegral`, $4 \times 4$ State Jacobians, and Chain Rule -/

/-- Leibniz differentiation $\eta'(T) = c_v(T) / T$ of `entropyIntegral` on $(0, \infty)$ for
continuous $c_v$. -/
theorem hasDerivAt_entropyIntegral {cv : ℝ → ℝ} {Tref T : ℝ}
    (hcv : ContinuousOn cv (Ioi 0)) (hTref : 0 < Tref) (hT : 0 < T) :
    HasDerivAt (entropyIntegral cv Tref) (cv T / T) T := by
  rw [entropyIntegral_def]
  have hsub : uIcc Tref T ⊆ Ioi 0 :=
    fun τ hτ ↦ lt_of_lt_of_le (lt_min hTref hT) hτ.1
  have hcont_Ioi : ContinuousOn (fun τ : ℝ ↦ cv τ / τ) (Ioi 0) :=
    hcv.div continuousOn_id (fun _ hτ ↦ (mem_Ioi.mp hτ).ne')
  have hint : IntervalIntegrable (fun τ : ℝ ↦ cv τ / τ) volume Tref T :=
    (hcont_Ioi.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (fun τ : ℝ ↦ cv τ / τ) T :=
    hcont_Ioi.continuousAt (Ioi_mem_nhds hT)
  have hmeas : StronglyMeasurableAtFilter (fun τ : ℝ ↦ cv τ / τ) (𝓝 T) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont_Ioi T hT
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- Explicit $4 \times 4$ Jacobian matrix $\partial \mathbf{u} / \partial \mathbf{z}$ of the
primitive-to-conservative state transformation. -/
def primToConsJacobian (εInt cv : ℝ → ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![z 1, z 0, 0, 0],
    ![z 2, 0, z 0, 0],
    ![εInt (z 3) + (z 1 ^ 2 + z 2 ^ 2) / 2, z 0 * z 1, z 0 * z 2, z 0 * cv (z 3)] ]

theorem primToConsJacobian_def (εInt cv : ℝ → ℝ) :
    primToConsJacobian εInt cv = fun z ↦
      Matrix.of ![![1, 0, 0, 0],
        ![z 1, z 0, 0, 0],
        ![z 2, 0, z 0, 0],
        ![εInt (z 3) + (z 1 ^ 2 + z 2 ^ 2) / 2, z 0 * z 1, z 0 * z 2, z 0 * cv (z 3)] ] := by rfl

@[simp, grind =] theorem primToConsJacobian_apply (εInt cv : ℝ → ℝ) (z : Fin 4 → ℝ)
    (i j : Fin 4) :
    primToConsJacobian εInt cv z i j =
      ![![1, 0, 0, 0],
        ![z 1, z 0, 0, 0],
        ![z 2, 0, z 0, 0],
        ![εInt (z 3) + (z 1 ^ 2 + z 2 ^ 2) / 2, z 0 * z 1, z 0 * z 2, z 0 * cv (z 3)] ] i j := by
  rfl

/-- Explicit $4 \times 4$ inverse Jacobian matrix
$(\partial \mathbf{u} / \partial \mathbf{z})^{-1}$ of the primitive-to-conservative state
transformation. -/
def primToConsJacobianInv (εInt cv : ℝ → ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![-z 1 / z 0, 1 / z 0, 0, 0],
    ![-z 2 / z 0, 0, 1 / z 0, 0],
    ![((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / (z 0 * cv (z 3)),
      -z 1 / (z 0 * cv (z 3)), -z 2 / (z 0 * cv (z 3)), 1 / (z 0 * cv (z 3))] ]

theorem primToConsJacobianInv_def (εInt cv : ℝ → ℝ) :
    primToConsJacobianInv εInt cv = fun z ↦
      Matrix.of ![![1, 0, 0, 0],
        ![-z 1 / z 0, 1 / z 0, 0, 0],
        ![-z 2 / z 0, 0, 1 / z 0, 0],
        ![((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / (z 0 * cv (z 3)),
          -z 1 / (z 0 * cv (z 3)), -z 2 / (z 0 * cv (z 3)), 1 / (z 0 * cv (z 3))] ] := by rfl

@[simp, grind =] theorem primToConsJacobianInv_apply (εInt cv : ℝ → ℝ) (z : Fin 4 → ℝ)
    (i j : Fin 4) :
    primToConsJacobianInv εInt cv z i j =
      ![![1, 0, 0, 0],
        ![-z 1 / z 0, 1 / z 0, 0, 0],
        ![-z 2 / z 0, 0, 1 / z 0, 0],
        ![((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / (z 0 * cv (z 3)),
          -z 1 / (z 0 * cv (z 3)), -z 2 / (z 0 * cv (z 3)), 1 / (z 0 * cv (z 3))] ] i j := by rfl

/-- Right-inverse identity $(\partial \mathbf{u} / \partial \mathbf{z})
(\partial \mathbf{u} / \partial \mathbf{z})^{-1} = I_4$ for $\rho \ne 0$ and $c_v(T) \ne 0$. -/
theorem primToConsJacobian_mul_inv (εInt cv : ℝ → ℝ) {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hcv : cv (z 3) ≠ 0) :
    primToConsJacobian εInt cv z * primToConsJacobianInv εInt cv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ, hcv] <;> ring

/-- Left-inverse identity $(\partial \mathbf{u} / \partial \mathbf{z})^{-1}
(\partial \mathbf{u} / \partial \mathbf{z}) = I_4$ for $\rho \ne 0$ and $c_v(T) \ne 0$. -/
theorem primToConsJacobianInv_mul (εInt cv : ℝ → ℝ) {z : Fin 4 → ℝ}
    (hρ : z 0 ≠ 0) (hcv : cv (z 3) ≠ 0) :
    primToConsJacobianInv εInt cv z * primToConsJacobian εInt cv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hρ, hcv] <;> ring

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  rintro ⟨_ | _ | _ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- Fréchet derivative of `primToCons εInt` at `z` equals the continuous linear map induced by
`primToConsJacobian εInt cv z` whenever $\varepsilon_{\mathrm{int}}'(z_3) = c_v(z_3)$. -/
theorem hasFDerivAt_primToCons {εInt cv : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hε : HasDerivAt εInt (cv (z 3)) (z 3)) :
    HasFDerivAt (primToCons εInt)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (primToConsJacobian εInt cv z))) z := by
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) z
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) z
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) z
  refine hasFDerivAt_pi'' (forall_fin4 ?_ ?_ ?_ ?_)
  · simp only [primToCons_zero]
    exact hp0.congr_fderiv (by ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  · simp only [primToCons_one]
    exact (hp0.mul hp1).congr_fderiv
      (by ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
  · simp only [primToCons_two]
    exact (hp0.mul hp2).congr_fderiv
      (by ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
  · simp only [primToCons_three, totalEnergyOfPrim_apply]
    have hεF := hε.comp_hasFDerivAt z hp3
    have hsq1 := (hasDerivAt_pow 2 (z 1)).comp_hasFDerivAt z hp1
    have hsq2 := (hasDerivAt_pow 2 (z 2)).comp_hasFDerivAt z hp2
    have hEq : (fun x : Fin 4 → ℝ ↦ x 0 * εInt (x 3) + x 0 * (x 1 ^ 2 + x 2 ^ 2) / 2) =
        fun x ↦ x 0 * (εInt ∘ fun y : Fin 4 → ℝ ↦ y 3) x +
          (1 / 2) * (x 0 * (((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 1) x +
            ((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 2) x)) := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hEq]
    refine ((hp0.mul hεF).add ((hp0.mul (hsq1.add hsq2)).const_mul (1 / 2))).congr_fderiv ?_
    ext dz
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- Continuous linear functional $\mathbf{v} \mapsto \mathbf{w} \cdot \mathbf{v}$ on
`Fin 4 → ℝ` representing a row gradient vector $\mathbf{w}$. -/
def dotProductCLM (w : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, w i • ContinuousLinearMap.proj (R := ℝ) i

theorem dotProductCLM_def (w : Fin 4 → ℝ) :
    dotProductCLM w = ∑ i : Fin 4, w i • ContinuousLinearMap.proj (R := ℝ) i := by rfl

@[simp, grind =] theorem dotProductCLM_apply (w v : Fin 4 → ℝ) :
    dotProductCLM w v = w ⬝ᵥ v := by
  simp [dotProductCLM_def, dotProduct]

/-- Gradient $\partial \mathfrak{s} / \partial \mathbf{z} = (-s + k / m, 0, 0, -\rho c_v / T)$
of the mathematical volume entropy with respect to primitive variables. -/
def mathEntropyPrimGrad (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-specificEntropy k m η (z 0) (z 3) + k / m, 0, 0, -z 0 * cv (z 3) / z 3]

theorem mathEntropyPrimGrad_def (k m : ℝ) (η cv : ℝ → ℝ) :
    mathEntropyPrimGrad k m η cv = fun z ↦
      ![-specificEntropy k m η (z 0) (z 3) + k / m, 0, 0, -z 0 * cv (z 3) / z 3] := by rfl

@[simp, grind =] theorem mathEntropyPrimGrad_zero (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) :
    mathEntropyPrimGrad k m η cv z 0 = -specificEntropy k m η (z 0) (z 3) + k / m := by rfl
@[simp, grind =] theorem mathEntropyPrimGrad_one (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) :
    mathEntropyPrimGrad k m η cv z 1 = 0 := by rfl
@[simp, grind =] theorem mathEntropyPrimGrad_two (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) :
    mathEntropyPrimGrad k m η cv z 2 = 0 := by rfl
@[simp, grind =] theorem mathEntropyPrimGrad_three (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) :
    mathEntropyPrimGrad k m η cv z 3 = -z 0 * cv (z 3) / z 3 := by rfl

/-- Gradient $\partial \tilde{\mathfrak{s}} / \partial \mathbf{z} = (-s, 0, 0, -\rho c_v / T)$
of the shifted mathematical volume entropy with respect to primitive variables. -/
def shiftedMathEntropyPrimGrad (k m : ℝ) (η cv : ℝ → ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-specificEntropy k m η (z 0) (z 3), 0, 0, -z 0 * cv (z 3) / z 3]

theorem shiftedMathEntropyPrimGrad_def (k m : ℝ) (η cv : ℝ → ℝ) :
    shiftedMathEntropyPrimGrad k m η cv = fun z ↦
      ![-specificEntropy k m η (z 0) (z 3), 0, 0, -z 0 * cv (z 3) / z 3] := by rfl

@[simp, grind =] theorem shiftedMathEntropyPrimGrad_zero (k m : ℝ) (η cv : ℝ → ℝ)
    (z : Fin 4 → ℝ) :
    shiftedMathEntropyPrimGrad k m η cv z 0 = -specificEntropy k m η (z 0) (z 3) := by rfl
@[simp, grind =] theorem shiftedMathEntropyPrimGrad_one (k m : ℝ) (η cv : ℝ → ℝ)
    (z : Fin 4 → ℝ) :
    shiftedMathEntropyPrimGrad k m η cv z 1 = 0 := by rfl
@[simp, grind =] theorem shiftedMathEntropyPrimGrad_two (k m : ℝ) (η cv : ℝ → ℝ)
    (z : Fin 4 → ℝ) :
    shiftedMathEntropyPrimGrad k m η cv z 2 = 0 := by rfl
@[simp, grind =] theorem shiftedMathEntropyPrimGrad_three (k m : ℝ) (η cv : ℝ → ℝ)
    (z : Fin 4 → ℝ) :
    shiftedMathEntropyPrimGrad k m η cv z 3 = -z 0 * cv (z 3) / z 3 := by rfl

/-- Fréchet derivative of `z ↦ mathEntropy k m η (z 0) (z 3)` on `admissiblePrimSet` equals
`dotProductCLM (mathEntropyPrimGrad k m η cv z)`. -/
theorem hasFDerivAt_mathEntropy_prim (k m : ℝ) {η cv : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hz : z ∈ admissiblePrimSet) (hη : HasDerivAt η (cv (z 3) / z 3) (z 3)) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ mathEntropy k m η (x 0) (x 3))
      (dotProductCLM (mathEntropyPrimGrad k m η cv z)) z := by
  rcases mem_admissiblePrimSet z |>.mp hz with ⟨hρ, hT⟩
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) z
  have hlog := (Real.hasDerivAt_log hρ.ne').comp_hasFDerivAt z hp0
  have hηF := hη.comp_hasFDerivAt z hp3
  have hs := hηF.sub (hlog.const_mul (k / m))
  have hEqM : (fun x : Fin 4 → ℝ ↦ mathEntropy k m η (x 0) (x 3)) =
      fun x ↦ -x 0 * ((η ∘ fun y : Fin 4 → ℝ ↦ y 3) -
        fun y : Fin 4 → ℝ ↦ (k / m) * (Real.log ∘ fun w : Fin 4 → ℝ ↦ w 0) y) x := by
    ext x; simp only [mathEntropy_apply, specificEntropy_apply, Pi.sub_apply, Function.comp_apply]
  rw [hEqM]
  refine (hp0.neg.mul hs).congr_fderiv ?_
  ext dz
  simp [dotProduct, Fin.sum_univ_four]
  field_simp [hρ.ne', hT.ne']
  ring

/-- Fréchet derivative of `shiftedMathEntropyPrim` on `admissiblePrimSet` equals
`dotProductCLM (shiftedMathEntropyPrimGrad k m η cv z)`. -/
theorem hasFDerivAt_shiftedMathEntropyPrim (k m : ℝ) {η cv : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hz : z ∈ admissiblePrimSet) (hη : HasDerivAt η (cv (z 3) / z 3) (z 3)) :
    HasFDerivAt (shiftedMathEntropyPrim k m η)
      (dotProductCLM (shiftedMathEntropyPrimGrad k m η cv z)) z := by
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z
  have hM := hasFDerivAt_mathEntropy_prim k m hz hη
  have hEq : shiftedMathEntropyPrim k m η =
      fun x ↦ mathEntropy k m η (x 0) (x 3) - (k / m) * x 0 := by
    ext x; rw [shiftedMathEntropyPrim_apply, shiftedMathEntropy_apply]
  rw [hEq]
  refine (hM.sub (hp0.const_mul (k / m))).congr_fderiv ?_
  ext dz
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-- Algebraic chain-rule identity $(\partial \mathfrak{s} / \partial \mathbf{z})
(\partial \mathbf{u} / \partial \mathbf{z})^{-1} = \bm{\omega} + (k / m, 0, 0, 0)^{\mathrm{T}}$,
exhibiting the additive shift $(k / m, 0, 0, 0)^{\mathrm{T}}$ on the unshifted volume entropy. -/
theorem vecMul_mathEntropyPrimGrad_primToConsJacobianInv (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0) (hT : z 3 ≠ 0) (hcv : cv (z 3) ≠ 0) :
    Matrix.vecMul (mathEntropyPrimGrad k m η cv z) (primToConsJacobianInv εInt cv z) =
      entropyVarsPrim k m εInt η z + ![k / m, 0, 0, 0] := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]

/-- Exact algebraic chain-rule identity $(\partial \tilde{\mathfrak{s}} / \partial \mathbf{z})
(\partial \mathbf{u} / \partial \mathbf{z})^{-1} = \bm{\omega}$ for the shifted mathematical
entropy, with zero additive constant. -/
theorem vecMul_shiftedMathEntropyPrimGrad_primToConsJacobianInv (k m : ℝ) (εInt η cv : ℝ → ℝ)
    {z : Fin 4 → ℝ} (hρ : z 0 ≠ 0) (hT : z 3 ≠ 0) (hcv : cv (z 3) ≠ 0) :
    Matrix.vecMul (shiftedMathEntropyPrimGrad k m η cv z) (primToConsJacobianInv εInt cv z) =
      entropyVarsPrim k m εInt η z := by
  refine fin4_ext ?_ ?_ ?_ ?_
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]; field_simp [hρ, hT, hcv]

private lemma hasFDerivAt_consSpecificInternalEnergy {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0) :
    HasFDerivAt consSpecificInternalEnergy
      (dotProductCLM ![(-consSpecificInternalEnergy u +
          (consVelX u ^ 2 + consVelY u ^ 2) / 2) / u 0,
        -consVelX u / u 0, -consVelY u / u 0, 1 / u 0]) u := by
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) u
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) u
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) u
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) u
  have hinv0 := (hasDerivAt_inv hρ).comp_hasFDerivAt u hp0
  have hvx := hp1.mul hinv0
  have hvy := hp2.mul hinv0
  have hvx2 := (hasDerivAt_pow 2 (u 1 * (u 0)⁻¹)).comp_hasFDerivAt u hvx
  have hvy2 := (hasDerivAt_pow 2 (u 2 * (u 0)⁻¹)).comp_hasFDerivAt u hvy
  have he3 := hp3.mul hinv0
  have hEq : consSpecificInternalEnergy = fun x : Fin 4 → ℝ ↦
      x 3 * ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 4 → ℝ ↦ y 0) x -
        (1 / 2) * (((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 1 * (y 0)⁻¹) x +
          ((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 2 * (y 0)⁻¹) x) := by
    ext x
    simp only [consSpecificInternalEnergy_apply, consVelX_apply, consVelY_apply,
      Function.comp_apply]
    ring
  rw [hEq]
  refine (he3.sub ((hvx2.add hvy2).const_mul (1 / 2))).congr_fderiv ?_
  ext du
  simp [dotProduct, Fin.sum_univ_four]
  field_simp [hρ]
  ring

/-- Conservative-variable Fréchet derivative
$\partial \tilde{\mathfrak{s}} / \partial \mathbf{u} = \bm{\omega}(\mathbf{u})$ of
`shiftedMathEntropyCons`, pairing with any tangent vector $\mathrm{d}\mathbf{u}$ via
`entropyVarsCons k m η tempOfEnergy u ⬝ᵥ du`. -/
theorem hasFDerivAt_shiftedMathEntropyCons (k m : ℝ) {η cv tempOfEnergy : ℝ → ℝ}
    {u : Fin 4 → ℝ} (hρ : 0 < u 0)
    (hT : 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hcv : cv (tempOfEnergy (consSpecificInternalEnergy u)) ≠ 0)
    (hTemp : HasDerivAt tempOfEnergy (1 / cv (tempOfEnergy (consSpecificInternalEnergy u)))
      (consSpecificInternalEnergy u))
    (hη : HasDerivAt η
      (cv (tempOfEnergy (consSpecificInternalEnergy u)) /
        tempOfEnergy (consSpecificInternalEnergy u))
      (tempOfEnergy (consSpecificInternalEnergy u))) :
    HasFDerivAt (shiftedMathEntropyCons k m η tempOfEnergy)
      (dotProductCLM (entropyVarsCons k m η tempOfEnergy u)) u := by
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) u
  have he := hasFDerivAt_consSpecificInternalEnergy hρ.ne'
  have hηT : HasDerivAt (η ∘ tempOfEnergy) (1 / tempOfEnergy (consSpecificInternalEnergy u))
      (consSpecificInternalEnergy u) :=
    (hη.comp (consSpecificInternalEnergy u) hTemp).congr_deriv (by field_simp [hT.ne', hcv])
  have hηF := hηT.comp_hasFDerivAt u he
  have hlog0 := (Real.hasDerivAt_log hρ.ne').comp_hasFDerivAt u hp0
  have hs := hηF.sub (hlog0.const_mul (k / m))
  have hEq : shiftedMathEntropyCons k m η tempOfEnergy = fun x : Fin 4 → ℝ ↦
      -x 0 * (((η ∘ tempOfEnergy) ∘ consSpecificInternalEnergy -
        fun y : Fin 4 → ℝ ↦ (k / m) * (Real.log ∘ fun w : Fin 4 → ℝ ↦ w 0) y) x) -
        (k / m) * x 0 := by
    ext x
    simp only [shiftedMathEntropyCons_apply, shiftedMathEntropy_apply, mathEntropy_apply,
      specificEntropy_apply, Pi.sub_apply, Function.comp_apply]
  rw [hEq]
  refine ((hp0.neg.mul hs).sub (hp0.const_mul (k / m))).congr_fderiv ?_
  ext du
  simp [dotProduct, Fin.sum_univ_four, -consSpecificInternalEnergy_apply,
    -consVelX_apply, -consVelY_apply]
  field_simp [hρ.ne', hT.ne']
  ring

/-- Evaluation formula `fderiv ℝ (shiftedMathEntropyCons ...) u du = entropyVarsCons ... u ⬝ᵥ du`
for the conservative-variable entropy gradient. -/
theorem fderiv_shiftedMathEntropyCons_apply (k m : ℝ) {η cv tempOfEnergy : ℝ → ℝ}
    {u : Fin 4 → ℝ} (hρ : 0 < u 0)
    (hT : 0 < tempOfEnergy (consSpecificInternalEnergy u))
    (hcv : cv (tempOfEnergy (consSpecificInternalEnergy u)) ≠ 0)
    (hTemp : HasDerivAt tempOfEnergy (1 / cv (tempOfEnergy (consSpecificInternalEnergy u)))
      (consSpecificInternalEnergy u))
    (hη : HasDerivAt η
      (cv (tempOfEnergy (consSpecificInternalEnergy u)) /
        tempOfEnergy (consSpecificInternalEnergy u))
      (tempOfEnergy (consSpecificInternalEnergy u)))
    (du : Fin 4 → ℝ) :
    fderiv ℝ (shiftedMathEntropyCons k m η tempOfEnergy) u du =
      entropyVarsCons k m η tempOfEnergy u ⬝ᵥ du := by
  rw [(hasFDerivAt_shiftedMathEntropyCons k m hρ hT hcv hTemp hη).fderiv, dotProductCLM_apply]

/-! ### 5. Tadmor Flux Potential Identities -/

/-- Pairing $\bm{\omega} \cdot \mathbf{f}_x = \mathfrak{s} v_x$ in primitive variables for
$T \ne 0$. -/
theorem dotProduct_entropyVarsPrim_eulerFluxXPrim (k m : ℝ) (εInt η : ℝ → ℝ)
    {z : Fin 4 → ℝ} (hT : z 3 ≠ 0) :
    entropyVarsPrim k m εInt η z ⬝ᵥ eulerFluxXPrim k m εInt z =
      mathEntropy k m η (z 0) (z 3) * z 1 := by
  simp only [dotProduct, Fin.sum_univ_four, entropyVarsPrim_zero, entropyVarsPrim_one,
    entropyVarsPrim_two, entropyVarsPrim_three, eulerFluxXPrim_zero, eulerFluxXPrim_one,
    eulerFluxXPrim_two, eulerFluxXPrim_three, totalEnergyOfPrim_apply, idealGasPressure_apply,
    mathEntropy_apply]
  field_simp [hT]
  ring

/-- Pairing $\bm{\omega} \cdot \mathbf{f}_y = \mathfrak{s} v_y$ in primitive variables for
$T \ne 0$. -/
theorem dotProduct_entropyVarsPrim_eulerFluxYPrim (k m : ℝ) (εInt η : ℝ → ℝ)
    {z : Fin 4 → ℝ} (hT : z 3 ≠ 0) :
    entropyVarsPrim k m εInt η z ⬝ᵥ eulerFluxYPrim k m εInt z =
      mathEntropy k m η (z 0) (z 3) * z 2 := by
  simp only [dotProduct, Fin.sum_univ_four, entropyVarsPrim_zero, entropyVarsPrim_one,
    entropyVarsPrim_two, entropyVarsPrim_three, eulerFluxYPrim_zero, eulerFluxYPrim_one,
    eulerFluxYPrim_two, eulerFluxYPrim_three, totalEnergyOfPrim_apply, idealGasPressure_apply,
    mathEntropy_apply]
  field_simp [hT]
  ring

/-- Tadmor flux-potential identity $\bm{\omega}(\mathbf{u}) \cdot \mathbf{f}_x(\mathbf{u}) -
\tilde{F}_x(\mathbf{u}) = \psi_x(\mathbf{u}) = (k / m) m_x$ in conservative variables. -/
theorem tadmor_fluxPotential_eulerFluxXCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0)
    (hT : tempOfEnergy (consSpecificInternalEnergy u) ≠ 0) :
    NumericalAnalysis.SummationByParts.fluxPotential
      (eulerFluxXCons k m tempOfEnergy)
      (shiftedEntropyFluxXCons k m η tempOfEnergy)
      (entropyVarsCons k m η tempOfEnergy) u =
      fluxPotentialXCons k m u := by
  let εInt : ℝ → ℝ := fun _ ↦ consSpecificInternalEnergy u
  let z := consToPrim tempOfEnergy u
  have hz0 : z 0 ≠ 0 := by simpa [z] using hρ
  have hz3 : z 3 ≠ 0 := by simpa [z] using hT
  have hw : entropyVarsCons k m η tempOfEnergy u = entropyVarsPrim k m εInt η z :=
    (entropyVarsPrim_consToPrim k m εInt η tempOfEnergy rfl).symm
  have hf : eulerFluxXCons k m tempOfEnergy u = eulerFluxXPrim k m εInt z := by
    calc eulerFluxXCons k m tempOfEnergy u
        = eulerFluxXCons k m tempOfEnergy (primToCons εInt z) := by
            rw [primToCons_consToPrim hρ rfl]
      _ = eulerFluxXPrim k m εInt z :=
            eulerFluxXCons_primToCons k m hz0 (consToPrim_three tempOfEnergy u).symm
  rw [NumericalAnalysis.SummationByParts.fluxPotential_apply, hw, hf,
    dotProduct_entropyVarsPrim_eulerFluxXPrim k m εInt η hz3]
  simp only [z, consToPrim_zero, consToPrim_one, consToPrim_three,
    shiftedEntropyFluxXCons_apply, shiftedMathEntropy_apply, fluxPotentialXCons_apply,
    consVelX_apply]
  field_simp [hρ]
  ring

/-- Tadmor flux-potential identity $\bm{\omega}(\mathbf{u}) \cdot \mathbf{f}_y(\mathbf{u}) -
\tilde{F}_y(\mathbf{u}) = \psi_y(\mathbf{u}) = (k / m) m_y$ in conservative variables. -/
theorem tadmor_fluxPotential_eulerFluxYCons (k m : ℝ) (η tempOfEnergy : ℝ → ℝ)
    {u : Fin 4 → ℝ} (hρ : u 0 ≠ 0)
    (hT : tempOfEnergy (consSpecificInternalEnergy u) ≠ 0) :
    NumericalAnalysis.SummationByParts.fluxPotential
      (eulerFluxYCons k m tempOfEnergy)
      (shiftedEntropyFluxYCons k m η tempOfEnergy)
      (entropyVarsCons k m η tempOfEnergy) u =
      fluxPotentialYCons k m u := by
  let εInt : ℝ → ℝ := fun _ ↦ consSpecificInternalEnergy u
  let z := consToPrim tempOfEnergy u
  have hz0 : z 0 ≠ 0 := by simpa [z] using hρ
  have hz3 : z 3 ≠ 0 := by simpa [z] using hT
  have hw : entropyVarsCons k m η tempOfEnergy u = entropyVarsPrim k m εInt η z :=
    (entropyVarsPrim_consToPrim k m εInt η tempOfEnergy rfl).symm
  have hf : eulerFluxYCons k m tempOfEnergy u = eulerFluxYPrim k m εInt z := by
    calc eulerFluxYCons k m tempOfEnergy u
        = eulerFluxYCons k m tempOfEnergy (primToCons εInt z) := by
            rw [primToCons_consToPrim hρ rfl]
      _ = eulerFluxYPrim k m εInt z :=
            eulerFluxYCons_primToCons k m hz0 (consToPrim_three tempOfEnergy u).symm
  rw [NumericalAnalysis.SummationByParts.fluxPotential_apply, hw, hf,
    dotProduct_entropyVarsPrim_eulerFluxYPrim k m εInt η hz3]
  simp only [z, consToPrim_zero, consToPrim_two, consToPrim_three,
    shiftedEntropyFluxYCons_apply, shiftedMathEntropy_apply, fluxPotentialYCons_apply,
    consVelY_apply]
  field_simp [hρ]
  ring

/-! ### 6. Harten–Lax–Levermore–Morokoff Entropy Hessian Positivity -/

/-- Jacobian matrix $\partial \bm{\omega} / \partial \mathbf{z}$ of `entropyVarsPrim` with respect
to primitive variables $\mathbf{z}$ when $\eta'(T) = c_v(T) / T$ and
$\varepsilon_{\mathrm{int}}'(T) = c_v(T)$. -/
def entropyVarsPrimJacobian (k m : ℝ) (εInt : ℝ → ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![k / (m * z 0), -z 1 / z 3, -z 2 / z 3,
      ((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / z 3 ^ 2],
    ![0, 1 / z 3, 0, -z 1 / z 3 ^ 2],
    ![0, 0, 1 / z 3, -z 2 / z 3 ^ 2],
    ![0, 0, 0, 1 / z 3 ^ 2] ]

theorem entropyVarsPrimJacobian_def (k m : ℝ) (εInt : ℝ → ℝ) :
    entropyVarsPrimJacobian k m εInt = fun z ↦
      Matrix.of ![![k / (m * z 0), -z 1 / z 3, -z 2 / z 3,
          ((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / z 3 ^ 2],
        ![0, 1 / z 3, 0, -z 1 / z 3 ^ 2],
        ![0, 0, 1 / z 3, -z 2 / z 3 ^ 2],
        ![0, 0, 0, 1 / z 3 ^ 2] ] := by rfl

@[simp, grind =] theorem entropyVarsPrimJacobian_apply (k m : ℝ) (εInt : ℝ → ℝ)
    (z : Fin 4 → ℝ) (i j : Fin 4) :
    entropyVarsPrimJacobian k m εInt z i j =
      ![![k / (m * z 0), -z 1 / z 3, -z 2 / z 3,
          ((z 1 ^ 2 + z 2 ^ 2) / 2 - εInt (z 3)) / z 3 ^ 2],
        ![0, 1 / z 3, 0, -z 1 / z 3 ^ 2],
        ![0, 0, 1 / z 3, -z 2 / z 3 ^ 2],
        ![0, 0, 0, 1 / z 3 ^ 2] ] i j := by rfl

/-- Fréchet derivative of `entropyVarsPrim k m εInt η` on `admissiblePrimSet` equals the
continuous linear map induced by `entropyVarsPrimJacobian k m εInt z`. -/
theorem hasFDerivAt_entropyVarsPrim (k m : ℝ) {εInt η cv : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hz : z ∈ admissiblePrimSet) (hε : HasDerivAt εInt (cv (z 3)) (z 3))
    (hη : HasDerivAt η (cv (z 3) / z 3) (z 3)) :
    HasFDerivAt (entropyVarsPrim k m εInt η)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (entropyVarsPrimJacobian k m εInt z)))
      z := by
  rcases mem_admissiblePrimSet z |>.mp hz with ⟨hρ, hT⟩
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) z
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) z
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) z
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) z
  have hinv3 := (hasDerivAt_inv hT.ne').comp_hasFDerivAt z hp3
  refine hasFDerivAt_pi'' (forall_fin4 ?_ ?_ ?_ ?_)
  · simp only [entropyVarsPrim_zero]
    have hlog := (Real.hasDerivAt_log hρ.ne').comp_hasFDerivAt z hp0
    have hηF := hη.comp_hasFDerivAt z hp3
    have hεF := hε.comp_hasFDerivAt z hp3
    have hsq1 := (hasDerivAt_pow 2 (z 1)).comp_hasFDerivAt z hp1
    have hsq2 := (hasDerivAt_pow 2 (z 2)).comp_hasFDerivAt z hp2
    have hs := hηF.sub (hlog.const_mul (k / m))
    have hEq0 : (fun x : Fin 4 → ℝ ↦ -specificEntropy k m η (x 0) (x 3) +
        (εInt (x 3) - (x 1 ^ 2 + x 2 ^ 2) / 2) / x 3) =
        fun x ↦ -((η ∘ fun y : Fin 4 → ℝ ↦ y 3) -
          fun y : Fin 4 → ℝ ↦ (k / m) * (Real.log ∘ fun w : Fin 4 → ℝ ↦ w 0) y) x +
          ((εInt ∘ fun y : Fin 4 → ℝ ↦ y 3) x -
            (1 / 2) * (((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 1) x +
              ((fun t : ℝ ↦ t ^ 2) ∘ fun y : Fin 4 → ℝ ↦ y 2) x)) *
            ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 4 → ℝ ↦ y 3) x := by
      ext x; simp only [specificEntropy_apply, Pi.sub_apply, Function.comp_apply]; ring
    rw [hEq0]
    refine (hs.neg.add ((hεF.sub ((hsq1.add hsq2).const_mul (1 / 2))).mul hinv3)).congr_fderiv ?_
    ext dz
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hρ.ne', hT.ne']
    ring
  · simp only [entropyVarsPrim_one]
    have hEq1 : (fun x : Fin 4 → ℝ ↦ x 1 / x 3) =
        fun x ↦ x 1 * ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 4 → ℝ ↦ y 3) x := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hEq1]
    refine (hp1.mul hinv3).congr_fderiv ?_
    ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; field_simp [hT.ne']; ring
  · simp only [entropyVarsPrim_two]
    have hEq2 : (fun x : Fin 4 → ℝ ↦ x 2 / x 3) =
        fun x ↦ x 2 * ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 4 → ℝ ↦ y 3) x := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hEq2]
    refine (hp2.mul hinv3).congr_fderiv ?_
    ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; field_simp [hT.ne']; ring
  · simp only [entropyVarsPrim_three]
    have hEq3 : (fun x : Fin 4 → ℝ ↦ -1 / x 3) =
        fun x ↦ -((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 4 → ℝ ↦ y 3) x := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hEq3]
    refine hinv3.neg.congr_fderiv ?_
    ext dz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact congruence diagonalization $(\partial \mathbf{u} / \partial \mathbf{z})^{\mathrm{T}}
(\partial \bm{\omega} / \partial \mathbf{z}) = \mathrm{diag}(k / (m \rho), \rho / T, \rho / T,
\rho c_v / T^2)$. -/
theorem transpose_primToConsJacobian_mul_entropyVarsPrimJacobian (k m : ℝ) (εInt cv : ℝ → ℝ)
    (z : Fin 4 → ℝ) :
    (primToConsJacobian εInt cv z)ᵀ * entropyVarsPrimJacobian k m εInt z =
      Matrix.diagonal ![k / (m * z 0), z 0 / z 3, z 0 / z 3, z 0 * cv (z 3) / z 3 ^ 2] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring

/-- Diagonalized entropy-Hessian quadratic form
$((\partial \mathbf{u} / \partial \mathbf{z}) \mathrm{d}\mathbf{z}) \cdot
((\partial \bm{\omega} / \partial \mathbf{z}) \mathrm{d}\mathbf{z}) =
(k / (m \rho)) \mathrm{d}\rho^2 + (\rho / T)(\mathrm{d}v_x^2 + \mathrm{d}v_y^2) +
(\rho c_v / T^2) \mathrm{d}T^2$. -/
theorem dotProduct_primToConsJacobian_entropyVarsPrimJacobian (k m : ℝ) (εInt cv : ℝ → ℝ)
    (z dz : Fin 4 → ℝ) :
    (primToConsJacobian εInt cv z *ᵥ dz) ⬝ᵥ (entropyVarsPrimJacobian k m εInt z *ᵥ dz) =
      (k / (m * z 0)) * dz 0 ^ 2 + (z 0 / z 3) * (dz 1 ^ 2 + dz 2 ^ 2) +
        (z 0 * cv (z 3) / z 3 ^ 2) * dz 3 ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Strict positivity of the Harten–Lax–Levermore–Morokoff entropy-Hessian quadratic form on
`admissiblePrimSet` whenever $k, m, c_v(T) > 0$ and $\mathrm{d}\mathbf{z} \ne 0$. -/
theorem dotProduct_primToConsJacobian_entropyVarsPrimJacobian_pos {k m : ℝ} {εInt cv : ℝ → ℝ}
    {z dz : Fin 4 → ℝ} (hk : 0 < k) (hm : 0 < m) (hz : z ∈ admissiblePrimSet)
    (hcv : 0 < cv (z 3)) (hdz : dz ≠ 0) :
    0 < (primToConsJacobian εInt cv z *ᵥ dz) ⬝ᵥ
      (entropyVarsPrimJacobian k m εInt z *ᵥ dz) := by
  rcases mem_admissiblePrimSet z |>.mp hz with ⟨hρ, hT⟩
  rw [dotProduct_primToConsJacobian_entropyVarsPrimJacobian]
  have hc0 : 0 < k / (m * z 0) := div_pos hk (mul_pos hm hρ)
  have hc12 : 0 < z 0 / z 3 := div_pos hρ hT
  have hc3 : 0 < z 0 * cv (z 3) / z 3 ^ 2 := div_pos (mul_pos hρ hcv) (sq_pos_of_pos hT)
  have ht0 : 0 ≤ (k / (m * z 0)) * dz 0 ^ 2 := mul_nonneg hc0.le (sq_nonneg _)
  have ht12 : 0 ≤ (z 0 / z 3) * (dz 1 ^ 2 + dz 2 ^ 2) :=
    mul_nonneg hc12.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht3 : 0 ≤ (z 0 * cv (z 3) / z 3 ^ 2) * dz 3 ^ 2 := mul_nonneg hc3.le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have h0 : dz 0 = 0 := by
    have hsq : (k / (m * z 0)) * dz 0 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hsq).resolve_left hc0.ne')
  have h12 : dz 1 ^ 2 + dz 2 ^ 2 = 0 := by
    have hsq : (z 0 / z 3) * (dz 1 ^ 2 + dz 2 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hsq).resolve_left hc12.ne'
  have h1 : dz 1 = 0 := by
    have : dz 1 ^ 2 = 0 := by nlinarith [sq_nonneg (dz 1), sq_nonneg (dz 2)]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have h2 : dz 2 = 0 := by
    have : dz 2 ^ 2 = 0 := by nlinarith [sq_nonneg (dz 1), sq_nonneg (dz 2)]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have h3 : dz 3 = 0 := by
    have hsq : (z 0 * cv (z 3) / z 3 ^ 2) * dz 3 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hsq).resolve_left hc3.ne')
  exact hdz (fin4_ext h0 h1 h2 h3)

/-- Positive definiteness of the conservative-variable mathematical entropy Hessian
$\partial \bm{\omega} / \partial \mathbf{u} = (\partial \bm{\omega} / \partial \mathbf{z})
(\partial \mathbf{u} / \partial \mathbf{z})^{-1}$ on `admissiblePrimSet` whenever
$k, m, c_v(T) > 0$. -/
theorem posDef_entropyHessianCons {k m : ℝ} {εInt cv : ℝ → ℝ} {z : Fin 4 → ℝ}
    (hk : 0 < k) (hm : 0 < m) (hz : z ∈ admissiblePrimSet) (hcv : 0 < cv (z 3)) :
    (entropyVarsPrimJacobian k m εInt z * primToConsJacobianInv εInt cv z).PosDef := by
  rcases mem_admissiblePrimSet z |>.mp hz with ⟨hρ, hT⟩
  have hD : (Matrix.diagonal
      ![k / (m * z 0), z 0 / z 3, z 0 / z 3, z 0 * cv (z 3) / z 3 ^ 2]).PosDef := by
    refine Matrix.PosDef.diagonal (forall_fin4 ?_ ?_ ?_ ?_)
    · exact div_pos hk (mul_pos hm hρ)
    · exact div_pos hρ hT
    · exact div_pos hρ hT
    · exact div_pos (mul_pos hρ hcv) (sq_pos_of_pos hT)
  have hInv : primToConsJacobian εInt cv z * primToConsJacobianInv εInt cv z = 1 :=
    primToConsJacobian_mul_inv εInt cv hρ.ne' hcv.ne'
  have hInj : Function.Injective (primToConsJacobianInv εInt cv z).mulVec := by
    intro x y hxy
    calc x = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (primToConsJacobian εInt cv z * primToConsJacobianInv εInt cv z) *ᵥ x := by rw [hInv]
      _ = primToConsJacobian εInt cv z *ᵥ (primToConsJacobianInv εInt cv z *ᵥ x) :=
          (Matrix.mulVec_mulVec x _ _).symm
      _ = primToConsJacobian εInt cv z *ᵥ (primToConsJacobianInv εInt cv z *ᵥ y) := by rw [hxy]
      _ = (primToConsJacobian εInt cv z * primToConsJacobianInv εInt cv z) *ᵥ y :=
          Matrix.mulVec_mulVec y _ _
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ y := by rw [hInv]
      _ = y := Matrix.one_mulVec y
  have hEq : entropyVarsPrimJacobian k m εInt z * primToConsJacobianInv εInt cv z =
      (primToConsJacobianInv εInt cv z)ᴴ *
        Matrix.diagonal ![k / (m * z 0), z 0 / z 3, z 0 / z 3, z 0 * cv (z 3) / z 3 ^ 2] *
        primToConsJacobianInv εInt cv z := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← transpose_primToConsJacobian_mul_entropyVarsPrimJacobian k m εInt cv z,
      ← Matrix.mul_assoc, ← Matrix.transpose_mul, hInv, Matrix.transpose_one, Matrix.one_mul]
  rw [hEq]
  exact hD.conjTranspose_mul_mul_same hInj

end

end Papers.arxiv_2403_16882

end
