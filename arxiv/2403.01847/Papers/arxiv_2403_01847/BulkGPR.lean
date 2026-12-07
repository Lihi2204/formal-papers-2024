module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2403_01847.PhaseTransition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Bulk GPR Constitutive Laws and Closures (`arxiv-2403.01847`)

Lean 4 formalization of Section 2.1 (Eqs. (4)–(12)) and the bulk
relaxation source terms of Pascal
Mossier, Steven Jöns, Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical
Simulation of Phase Transition with the Hyperbolic Godunov-Peshkov-Romenski Model*
(`arXiv:2403.01847v1`). The 3D SHTC PDE energy–entropy compatibility and energy conservation
theorems live in `Papers/arxiv_2403_01847/BulkSHTC.lean`.

## Main declarations

- **Constitutive laws and energy potential**:
  `gprHeatFlux`, `thermoAcousticSpeed`, `gprTotalEnergy`, `printedTotalEnergy`,
  `printedTotalEnergy_ne_gprTotalEnergy`, `hasFDerivAt_gprTotalEnergy_j`,
  `fderiv_gprTotalEnergy_j_apply`, `gprTheta`, `gprConductivity`, `gprThermalSource`,
  `gprEntropySource`, `gprEntropySource_nonneg`, `gprEntropySource_eq_neg_inner_thermalSource`,
  `printedEntropySource`, `printedEq3EntropySource`, `printedEntropySource_neg`, and
  `printedEq3Source_ne_printedSourceEntropy`.
- **Stiff Fourier limit and relaxation-time closures**:
  `fourierHeatFlux`, `printedFourierFlux`, `printedFourierFlux_ne_fourierHeatFlux`,
  `gprHeatFlux_stiff_fourier`, `jordanRelaxationTime`, `thermomassRelaxationTime`, and
  `thermoAcousticSpeed_jordan_eq`.
- **1D interface-normal reduction bridge**:
  `bulkStateToNormal` and `bulkStateToNormal_heatFlux_eq`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`):

- **Section 2.1 (lines 192–258)**: heat flux, thermo-acoustic speed, total energy potential,
  relaxation function, Fourier limit, thermal conductivity, Jordan kinetic relaxation time, and
  thermomass
  relaxation time.
- **Section 2.2 (lines 285–295)**: bulk thermal and entropy relaxation source terms.

## Formalization Notes

1. **Entropy source term signs and `\alpha` exponents (Eq. (1c), line 173;
   Eq. (16), line 292)**: The printed RHSs carry negative signs
   `-\frac{\rho}{\theta T} \alpha^2 \mathbf{j}\cdot\mathbf{j}` and
   `-\frac{\rho}{\Theta T} \alpha^4 \mathbf{j}\mathbf{j}` despite claiming equality with
   `-S_{\rho j}\frac{\alpha^2 \mathbf{j}}{T} =`
   `+\frac{\rho}{\Theta T}\alpha^4 \|\mathbf{j}\|^2 \ge 0`;
   negative entropy production violates the Second Law and breaks energy conservation, and line 173
   also prints `\alpha^2` instead of `\alpha^4`.
2. **Non-equilibrium thermal energy exponent (Eq. (6), line 208; prose lines
   206, 759, 804)**: The displayed formula prints `\frac{1}{2}\alpha \mathbf{j}\cdot\mathbf{j}`
   instead of `\frac{1}{2}\alpha^2 \mathbf{j}\cdot\mathbf{j}` (and the prose on line 205 also
   refers to internal energy as `u` instead of `\epsilon`).
3. **Fourier stiff-limit sign (Eq. (9), line 230)**: The middle expression
   omits the minus sign before `\tau \alpha^2 \frac{T_0}{\rho_0} \nabla T`.
-/

public section

namespace Papers.arxiv_2403_01847

open scoped RealInnerProductSpace

/-! ### Section 2.1: Constitutive Relations, Energy Potential & Discrepancy Witnesses -/

/-- Heat flux vector $\mathbf{q} = \alpha^2 T \mathbf{j}$ in $\mathbb{R}^3$. -/
@[expose]
noncomputable def gprHeatFlux (α T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (α ^ 2 * T) • j

/-- Definitional equality for `gprHeatFlux`. -/
theorem gprHeatFlux_def (α T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    gprHeatFlux α T j = (α ^ 2 * T) • j := rfl

/-- Thermo-acoustic wave speed $c_h = \frac{\alpha}{\rho} \sqrt{\frac{T}{c_v}}$. -/
@[expose]
noncomputable def thermoAcousticSpeed (α ρ T cv : ℝ) : ℝ :=
  (α / ρ) * Real.sqrt (T / cv)

/-- Definitional equality for `thermoAcousticSpeed`. -/
theorem thermoAcousticSpeed_def (α ρ T cv : ℝ) :
    thermoAcousticSpeed α ρ T cv = (α / ρ) * Real.sqrt (T / cv) := rfl

/-- Repaired specific total energy potential
$e = \varepsilon + \frac{1}{2}\alpha^2 \mathbf{j}\cdot\mathbf{j} +
\frac{1}{2}\mathbf{u}\cdot\mathbf{u}$ in $\mathbb{R}^3$. -/
@[expose]
noncomputable def gprTotalEnergy (ε α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε + (1 / 2 : ℝ) * α ^ 2 * ‖j‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional equality for `gprTotalEnergy`. -/
theorem gprTotalEnergy_def (ε α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) :
    gprTotalEnergy ε α u j = ε + (1 / 2 : ℝ) * α ^ 2 * ‖j‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Literal printed specific total energy formula
$e_{\mathrm{print}} = \varepsilon + \frac{1}{2}\alpha \mathbf{j}\cdot\mathbf{j} +
\frac{1}{2}\mathbf{u}\cdot\mathbf{u}$ with exponent $1$ on $\alpha$. -/
@[expose]
noncomputable def printedTotalEnergy (ε α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε + (1 / 2 : ℝ) * α * ‖j‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2

/-- Definitional equality for `printedTotalEnergy`. -/
theorem printedTotalEnergy_def (ε α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) :
    printedTotalEnergy ε α u j = ε + (1 / 2 : ℝ) * α * ‖j‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl

/-- Counterexample showing that the literal printed total energy formula disagrees with the
thermodynamically consistent SHTC potential whenever $\mathbf{j} \ne 0$, $\alpha \ne 0$, and
$\alpha \ne 1$. -/
theorem printedTotalEnergy_ne_gprTotalEnergy {ε α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {u j : EuclideanSpace ℝ (Fin 3)} (hj : j ≠ 0) :
    printedTotalEnergy ε α u j ≠ gprTotalEnergy ε α u j := by
  rw [printedTotalEnergy_def, gprTotalEnergy_def]
  intro heq
  have hj2 : ‖j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hdiff : (1 / 2 : ℝ) * α * (1 - α) * ‖j‖ ^ 2 = 0 := by linarith
  have h1 : 1 - α = 0 := by
    rcases mul_eq_zero.mp hdiff with hleft | hnorm
    · rcases mul_eq_zero.mp hleft with hhalf | hsub
      · exact absurd ((mul_eq_zero.mp hhalf).resolve_left (by norm_num)) hα0
      · exact hsub
    · exact absurd hnorm hj2
  exact hα1 (sub_eq_zero.mp h1).symm

/-- Exact Fréchet derivative of the specific total energy potential `gprTotalEnergy` with respect
to the thermal impulse $\mathbf{j} \in \mathbb{R}^3$: $\partial_{\mathbf{j}} e = \alpha^2
\mathbf{j}$. -/
theorem hasFDerivAt_gprTotalEnergy_j (ε α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ gprTotalEnergy ε α u w)
      (((1 / 2 : ℝ) * α ^ 2 * 2) • innerSL ℝ j) j := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2)
      (2 • innerSL ℝ j) j := (hasStrictFDerivAt_norm_sq j).hasFDerivAt
  have hscaled := hsq.const_mul ((1 / 2 : ℝ) * α ^ 2)
  have hadd := (hasFDerivAt_const ε j).fun_add hscaled
  have hfinal := hadd.add_const ((1 / 2 : ℝ) * ‖u‖ ^ 2)
  have hderiv : 0 + ((1 / 2 : ℝ) * α ^ 2) • (2 • innerSL ℝ j) =
      ((1 / 2 : ℝ) * α ^ 2 * 2) • innerSL ℝ j := by
    ext v
    simp only [zero_add, smul_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  rw [hderiv] at hfinal
  exact hfinal

/-- Evaluation of the Fréchet derivative of `gprTotalEnergy` with respect to $\mathbf{j}$ along
an increment $\delta \mathbf{j}$: $D_{\mathbf{j}} e(\delta \mathbf{j}) = \langle \alpha^2
\mathbf{j}, \delta \mathbf{j} \rangle$. -/
theorem fderiv_gprTotalEnergy_j_apply (ε α : ℝ) (u j δj : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ gprTotalEnergy ε α u w) j δj =
      inner ℝ (α ^ 2 • j) δj := by
  rw [(hasFDerivAt_gprTotalEnergy_j ε α u j).fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Thermal relaxation function $\theta(\tau) = \tau \alpha^2 \frac{\rho}{\rho_0} \frac{T_0}{T}$. -/
@[expose]
noncomputable def gprTheta (τ α ρ ρ₀ T₀ T : ℝ) : ℝ :=
  τ * α ^ 2 * (ρ / ρ₀) * (T₀ / T)

/-- Definitional equality for `gprTheta`. -/
theorem gprTheta_def (τ α ρ ρ₀ T₀ T : ℝ) :
    gprTheta τ α ρ ρ₀ T₀ T = τ * α ^ 2 * (ρ / ρ₀) * (T₀ / T) := rfl

/-- Thermal conductivity $\lambda = \alpha^2 \tau \frac{T_0}{\rho_0}$ in the stiff limit. -/
@[expose]
noncomputable def gprConductivity (α τ T₀ ρ₀ : ℝ) : ℝ :=
  α ^ 2 * τ * (T₀ / ρ₀)

/-- Definitional equality for `gprConductivity`. -/
theorem gprConductivity_def (α τ T₀ ρ₀ : ℝ) :
    gprConductivity α τ T₀ ρ₀ = α ^ 2 * τ * (T₀ / ρ₀) := rfl

/-- Thermal relaxation source term $\mathbf{S}_{\rho j} = -\frac{\alpha^2 \rho}{\theta}
\mathbf{j}$ in $\mathbb{R}^3$. -/
@[expose]
noncomputable def gprThermalSource (α ρ θ : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(α ^ 2 * ρ / θ) • j

/-- Definitional equality for `gprThermalSource`. -/
theorem gprThermalSource_def (α ρ θ : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    gprThermalSource α ρ θ j = -(α ^ 2 * ρ / θ) • j := rfl

/-- Repaired non-negative entropy production source term
$S_{\rho\chi} = -\mathbf{S}_{\rho j} \cdot \frac{\alpha^2 \mathbf{j}}{T} =
\frac{\rho}{\theta T} \alpha^4 \|\mathbf{j}\|^2 \ge 0$. -/
@[expose]
noncomputable def gprEntropySource (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / (θ * T)) * α ^ 4 * ‖j‖ ^ 2

/-- Definitional equality for `gprEntropySource`. -/
theorem gprEntropySource_def (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    gprEntropySource α ρ θ T j = (ρ / (θ * T)) * α ^ 4 * ‖j‖ ^ 2 := rfl

/-- Non-negativity of the repaired entropy production source `gprEntropySource` for $\rho, \theta,
T > 0$. -/
theorem gprEntropySource_nonneg {α ρ θ T : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hT : 0 < T)
    (j : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gprEntropySource α ρ θ T j := by
  rw [gprEntropySource_def]
  positivity

/-- Exact SHTC coupling identity $S_{\rho\chi} = -\langle \mathbf{S}_{\rho j}, \frac{\alpha^2}{T}
\mathbf{j} \rangle$ between `gprEntropySource` and `gprThermalSource`. -/
theorem gprEntropySource_eq_neg_inner_thermalSource {α ρ θ T : ℝ} (hθ : θ ≠ 0) (hT : T ≠ 0)
    (j : EuclideanSpace ℝ (Fin 3)) :
    gprEntropySource α ρ θ T j =
      -inner ℝ (gprThermalSource α ρ θ j) ((α ^ 2 / T) • j) := by
  rw [gprEntropySource_def, gprThermalSource_def, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]
  field_simp

/-- Literal printed entropy source term $S_{\rho\chi,\mathrm{print}} = -\frac{\rho}{\theta T}
\alpha^4 \|\mathbf{j}\|^2$ carrying the erroneous minus sign. -/
@[expose]
noncomputable def printedEntropySource (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(ρ / (θ * T)) * α ^ 4 * ‖j‖ ^ 2

/-- Definitional equality for `printedEntropySource`. -/
theorem printedEntropySource_def (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    printedEntropySource α ρ θ T j = -(ρ / (θ * T)) * α ^ 4 * ‖j‖ ^ 2 := rfl

/-- Literal printed entropy PDE source term $-\frac{\rho}{\theta T} \alpha^2 \|\mathbf{j}\|^2$
with $\alpha^2$ instead of $\alpha^4$. -/
@[expose]
noncomputable def printedEq3EntropySource (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(ρ / (θ * T)) * α ^ 2 * ‖j‖ ^ 2

/-- Definitional equality for `printedEq3EntropySource`. -/
theorem printedEq3EntropySource_def (α ρ θ T : ℝ) (j : EuclideanSpace ℝ (Fin 3)) :
    printedEq3EntropySource α ρ θ T j = -(ρ / (θ * T)) * α ^ 2 * ‖j‖ ^ 2 := rfl

/-- Counterexample showing that `printedEntropySource` is strictly negative (violating the Second
Law) and opposes $-S_{\rho j} \cdot \frac{\alpha^2 \mathbf{j}}{T}$ whenever $\rho, \theta, T > 0$,
$\alpha \ne 0$, and $\mathbf{j} \ne 0$. -/
theorem printedEntropySource_neg {α ρ θ T : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hT : 0 < T) {j : EuclideanSpace ℝ (Fin 3)} (hj : j ≠ 0) :
    printedEntropySource α ρ θ T j < 0 ∧
      printedEntropySource α ρ θ T j ≠
        -inner ℝ (gprThermalSource α ρ θ j) ((α ^ 2 / T) • j) := by
  have hj2 : 0 < ‖j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj)
  have hα4 : 0 < α ^ 4 := pow_pos (sq_pos_of_ne_zero hα) 2 |> fun h ↦ by linarith
  have hneg : printedEntropySource α ρ θ T j < 0 := by
    rw [printedEntropySource_def]
    have hpos : 0 < (ρ / (θ * T)) * α ^ 4 * ‖j‖ ^ 2 := by positivity
    linarith
  have hpos_rhs : 0 < -inner ℝ (gprThermalSource α ρ θ j) ((α ^ 2 / T) • j) := by
    rw [← gprEntropySource_eq_neg_inner_thermalSource hθ.ne' hT.ne' j, gprEntropySource_def]
    positivity
  exact ⟨hneg, ne_of_lt (lt_trans hneg hpos_rhs)⟩

/-- Counterexample showing that `printedEq3EntropySource` (`\alpha^2`) disagrees with
`printedEntropySource` (`\alpha^4`) whenever $\rho, \theta, T > 0$, $\alpha \ne 0$,
$\alpha^2 \ne 1$, and $\mathbf{j} \ne 0$. -/
theorem printedEq3Source_ne_printedSourceEntropy {α ρ θ T : ℝ} (hα : α ≠ 0)
    (hαsq : α ^ 2 ≠ 1) (hρ : 0 < ρ) (hθ : 0 < θ) (hT : 0 < T)
    {j : EuclideanSpace ℝ (Fin 3)} (hj : j ≠ 0) :
    printedEq3EntropySource α ρ θ T j ≠ printedEntropySource α ρ θ T j := by
  rw [printedEq3EntropySource_def, printedEntropySource_def]
  intro heq
  have hj2 : ‖j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  have hcoeff : (ρ / (θ * T)) * α ^ 2 ≠ 0 := by positivity
  have hdiff : (ρ / (θ * T)) * α ^ 2 * (α ^ 2 - 1) * ‖j‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hleft | hnorm
  · rcases mul_eq_zero.mp hleft with hc | hsub
    · exact hcoeff hc
    · exact hαsq (sub_eq_zero.mp hsub)
  · exact hj2 hnorm

/-! ### Stiff Fourier Limit & Relaxation-Time Closures -/

/-- Fourier heat flux $-\lambda \nabla T$ in $\mathbb{R}^3$. -/
@[expose]
noncomputable def fourierHeatFlux (lam : ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -lam • gradT

/-- Definitional equality for `fourierHeatFlux`. -/
theorem fourierHeatFlux_def (lam : ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    fourierHeatFlux lam gradT = -lam • gradT := rfl

/-- Literal printed stiff-limit expression $\tau \alpha^2 \frac{T_0}{\rho_0} \nabla T$
omitting the leading minus sign. -/
@[expose]
noncomputable def printedFourierFlux (τ α T₀ ρ₀ : ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (τ * α ^ 2 * (T₀ / ρ₀)) • gradT

/-- Definitional equality for `printedFourierFlux`. -/
theorem printedFourierFlux_def (τ α T₀ ρ₀ : ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    printedFourierFlux τ α T₀ ρ₀ gradT = (τ * α ^ 2 * (T₀ / ρ₀)) • gradT := rfl

/-- Counterexample showing that `printedFourierFlux` disagrees with `fourierHeatFlux` whenever
$\lambda = \alpha^2 \tau T_0 / \rho_0 > 0$ and $\nabla T \ne 0$. -/
theorem printedFourierFlux_ne_fourierHeatFlux {τ α T₀ ρ₀ : ℝ}
    (hlam : 0 < gprConductivity α τ T₀ ρ₀) {gradT : EuclideanSpace ℝ (Fin 3)}
    (hgrad : gradT ≠ 0) :
    printedFourierFlux τ α T₀ ρ₀ gradT ≠
      fourierHeatFlux (gprConductivity α τ T₀ ρ₀) gradT := by
  rw [printedFourierFlux_def, fourierHeatFlux_def, gprConductivity_def]
  intro heq
  have h2 : (2 * (α ^ 2 * τ * (T₀ / ρ₀))) • gradT = 0 := by
    have hsub : (τ * α ^ 2 * (T₀ / ρ₀)) • gradT - (-(α ^ 2 * τ * (T₀ / ρ₀))) • gradT = 0 :=
      sub_eq_zero.mpr heq
    have hid : (τ * α ^ 2 * (T₀ / ρ₀)) • gradT - (-(α ^ 2 * τ * (T₀ / ρ₀))) • gradT =
        (2 * (α ^ 2 * τ * (T₀ / ρ₀))) • gradT := by module
    rwa [hid] at hsub
  rcases smul_eq_zero.mp h2 with hs | hv
  · rw [gprConductivity_def] at hlam; linarith
  · exact hgrad hv

/-- Exact Chapman–Enskog leading-order stiff balance: when $\mathbf{S}_{\rho j} = \nabla T$
(i.e. $\mathbf{j} = -(\tau \frac{T_0}{\rho_0} / T) \nabla T$), `gprHeatFlux` recovers
Fourier's law $-\lambda \nabla T$ with
$\lambda = \mathrm{gprConductivity}\;\alpha\;\tau\;T_0\;\rho_0$. -/
theorem gprHeatFlux_stiff_fourier {τ α ρ ρ₀ T₀ T : ℝ}
    (hτ : τ ≠ 0) (hα : α ≠ 0) (hρ : ρ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hT₀ : T₀ ≠ 0) (hT : T ≠ 0)
    (gradT : EuclideanSpace ℝ (Fin 3)) :
    let jStiff := -((τ * (T₀ / ρ₀)) / T) • gradT
    gprThermalSource α ρ (gprTheta τ α ρ ρ₀ T₀ T) jStiff = gradT ∧
      gprHeatFlux α T jStiff = fourierHeatFlux (gprConductivity α τ T₀ ρ₀) gradT := by
  dsimp only
  constructor
  · rw [gprThermalSource_def, gprTheta_def, smul_smul]
    have hcoeff : -((α ^ 2 * ρ) / (τ * α ^ 2 * (ρ / ρ₀) * (T₀ / T))) *
        -((τ * (T₀ / ρ₀)) / T) = 1 := by
      field_simp
    rw [hcoeff, one_smul]
  · rw [gprHeatFlux_def, fourierHeatFlux_def, gprConductivity_def, smul_smul]
    congr 1
    field_simp

/-- Jordan kinetic-theory thermal relaxation time
$\tau_{\mathrm{kin}} = \frac{3}{c_s^2} \frac{\lambda}{\rho c_v} \frac{T}{T_0} \frac{\rho_0}{\rho}$.
-/
@[expose]
noncomputable def jordanRelaxationTime (cs lam ρ cv T T₀ ρ₀ : ℝ) : ℝ :=
  (3 / cs ^ 2) * (lam / (ρ * cv)) * (T / T₀) * (ρ₀ / ρ)

/-- Definitional equality for `jordanRelaxationTime`. -/
theorem jordanRelaxationTime_def (cs lam ρ cv T T₀ ρ₀ : ℝ) :
    jordanRelaxationTime cs lam ρ cv T T₀ ρ₀ =
      (3 / cs ^ 2) * (lam / (ρ * cv)) * (T / T₀) * (ρ₀ / ρ) := rfl

/-- Thermomass-theory thermal relaxation time
$\tau_{\mathrm{thermo}} = \frac{\lambda}{\rho c_v} \frac{1}{2 c_p T}$. -/
@[expose]
noncomputable def thermomassRelaxationTime (lam ρ cv cp T : ℝ) : ℝ :=
  (lam / (ρ * cv)) * (1 / (2 * cp * T))

/-- Definitional equality for `thermomassRelaxationTime`. -/
theorem thermomassRelaxationTime_def (lam ρ cv cp T : ℝ) :
    thermomassRelaxationTime lam ρ cv cp T = (lam / (ρ * cv)) * (1 / (2 * cp * T)) := rfl

/-- Under Jordan's relaxation time `jordanRelaxationTime` and $\lambda = \alpha^2 \tau T_0/\rho_0$,
the thermo-acoustic wave speed satisfies $c_h = c_s / \sqrt{3}$ for $c_s > 0$, $\rho > 0$,
$\alpha > 0$. -/
theorem thermoAcousticSpeed_jordan_eq {α cs lam ρ cv T T₀ ρ₀ : ℝ}
    (hα : 0 < α) (hcs : 0 < cs) (hlam : 0 < lam) (hρ : 0 < ρ) (hcv : 0 < cv)
    (hT : 0 < T) (hT₀ : 0 < T₀) (hρ₀ : 0 < ρ₀)
    (hcal : lam = gprConductivity α (jordanRelaxationTime cs lam ρ cv T T₀ ρ₀) T₀ ρ₀) :
    thermoAcousticSpeed α ρ T cv = cs / Real.sqrt 3 := by
  rw [gprConductivity_def, jordanRelaxationTime_def] at hcal
  have hα2 : α ^ 2 = (cs ^ 2 * ρ ^ 2 * cv) / (3 * T) := by
    have hmul : α ^ 2 * (3 * T) = cs ^ 2 * ρ ^ 2 * cv := by
      have h1 : lam = lam * (α ^ 2 * (3 * T) / (cs ^ 2 * ρ ^ 2 * cv)) := by
        calc lam
            = α ^ 2 * ((3 / cs ^ 2) * (lam / (ρ * cv)) * (T / T₀) * (ρ₀ / ρ)) * (T₀ / ρ₀) :=
                hcal
          _ = lam * (α ^ 2 * (3 * T) / (cs ^ 2 * ρ ^ 2 * cv)) := by
                field_simp
      have hratio : α ^ 2 * (3 * T) / (cs ^ 2 * ρ ^ 2 * cv) = 1 := by
        have h2 : lam * 1 = lam * (α ^ 2 * (3 * T) / (cs ^ 2 * ρ ^ 2 * cv)) := by
          simpa only [mul_one] using h1
        exact (mul_left_cancel₀ hlam.ne' h2).symm
      exact (div_eq_one_iff_eq (by positivity)).mp hratio
    field_simp
    linarith
  have hch_sq : (thermoAcousticSpeed α ρ T cv) ^ 2 = (cs / Real.sqrt 3) ^ 2 := by
    rw [thermoAcousticSpeed_def, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hα2]
    field_simp
  have hch_pos : 0 < thermoAcousticSpeed α ρ T cv := by
    rw [thermoAcousticSpeed_def]
    exact mul_pos (div_pos hα hρ) (Real.sqrt_pos.mpr (div_pos hT hcv))
  have hrhs_pos : 0 < cs / Real.sqrt 3 := div_pos hcs (Real.sqrt_pos.mpr (by norm_num))
  nlinarith

/-! ### 1D Normal Reduction Bridge to `NormalFluidState` -/

/-- Directional projection of a 3D bulk GPR state onto a unit interface normal
$\mathbf{n} \in \mathbb{R}^3$, constructing a `NormalFluidState` for interfacial Riemann
problems. -/
@[expose]
noncomputable def bulkStateToNormal (n : EuclideanSpace ℝ (Fin 3))
    (ρ p ε T α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) : NormalFluidState where
  ρ := ρ
  u := inner ℝ n u
  p := p
  e := gprTotalEnergy ε α u j
  j := inner ℝ n j
  T := T
  q := inner ℝ n (gprHeatFlux α T j)

/-- Definitional equality for `bulkStateToNormal`. -/
theorem bulkStateToNormal_def (n : EuclideanSpace ℝ (Fin 3))
    (ρ p ε T α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) :
    bulkStateToNormal n ρ p ε T α u j =
      { ρ := ρ
        u := inner ℝ n u
        p := p
        e := gprTotalEnergy ε α u j
        j := inner ℝ n j
        T := T
        q := inner ℝ n (gprHeatFlux α T j) } := rfl

/-- The projected normal heat flux of `bulkStateToNormal` satisfies the 1D constitutive relation
$q_n = \alpha^2 T j_n$ identically for every unit normal $\mathbf{n}$. -/
theorem bulkStateToNormal_heatFlux_eq (n : EuclideanSpace ℝ (Fin 3))
    (ρ p ε T α : ℝ) (u j : EuclideanSpace ℝ (Fin 3)) :
    (bulkStateToNormal n ρ p ε T α u j).q =
      α ^ 2 * (bulkStateToNormal n ρ p ε T α u j).T *
        (bulkStateToNormal n ρ p ε T α u j).j := by
  simp only [bulkStateToNormal_def, gprHeatFlux_def, real_inner_smul_right, mul_assoc]

end Papers.arxiv_2403_01847
