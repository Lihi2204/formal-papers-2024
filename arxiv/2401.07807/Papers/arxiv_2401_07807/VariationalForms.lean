module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabian Heimann,
"A Higher Order Unfitted Space-Time Finite Element Method for Coupled Surface-Bulk problems",
arXiv:2401.07807 (v1), https://arxiv.org/abs/2401.07807 (DOI: 10.1007/978-3-031-86173-4_43).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2401_07807/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2401_07807.SpaceTimeCutFEM
public import Papers.arxiv_2401_07807.SurfaceCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Discrete Space-Time Variational Forms, Ghost-Penalty Stabilization, and Galerkin Newton Method

This module formalizes the unfitted space-time variational formulations, stabilization forms, and
Newton linearization from Subsections 3.3 and 3.4 of Fabian Heimann, *"A Higher Order Unfitted
Space-Time Finite Element Method for Coupled Surface-Bulk problems"* (`arXiv:2401.07807v1`):

1. **One-sided time-slice traces**: right and left temporal limits $u_+^n$ (`rightTimeTrace`) and
   $u_-^n$ (`leftTimeTrace`), evaluation on time-continuous fields over slabs $[t_0, t_1]$
   (`t₀ < t₁`), and compatibility with `atTime`.
2. **Linear Henry space-time variational forms**: bulk and surface convection-diffusion forms
   $B_b^n$ (`bulkSlabForm`) and $B_s^n$ (`surfaceSlabForm`), temporal upwind bilinear and linear
   forms $B_{\mathrm{upw}}^n$ (`upwindBilinearForm`) and $f_{\mathrm{upw}}^n$ (`upwindLinearForm`),
   and Henry coupling form $B_{\mathrm{coup}}$ (`couplingBilinearForm`).
3. **Direct Ghost penalty and normal-gradient stabilization**: scaling factor `ghostPenaltyWeight`,
   isoparametric facet-patch jump (`isoPatchJump`, `isoPatchJumpLM`), global uniqueness of
   simplicial polynomial extensions (`polyFunSubmodule_eq_of_eqOn_simplex`), and stabilization forms
   (`directGhostPenaltyForm`, `normalGradStabilizationForm`, `stabilizationForm`).
4. **Total linear coupled form, upwind energy identity, and discrete unique solvability**:
   `linearCoupledBilinearForm`, `IsDiscreteLinearStepSolution`, stationary Reynolds/FTC upwind
   energy identities (`bulkSlabForm_add_upwind_eq_energy`, `surfaceSlabForm_add_upwind_eq_energy`,
   `linearCoupledBilinearForm_self_nonneg`), and finite-dimensional coercive Galerkin solvability
   (`existsUnique_discrete_galerkin_of_pos_diag`).
5. **Nonlinear Langmuir residual, statement discrepancies in printed $DF$, repaired Fréchet
   linearization, and Galerkin Newton iteration**: `langmuirNonlinearTerm`, `nonlinearResidual`,
   `printedDF`, `repairedDF`, counterexamples (`erratum2a_printedDF_not_linear_and_not_deriv`,
   `erratum2b_printedDF_surface_coeff_mismatch`), exact `HasDerivAt` linearization
   (`hasDerivAt_langmuirNonlinearTerm`, `hasDerivAt_nonlinearResidual_repairedDF`), and Galerkin
   Newton step and stopping criterion (`galerkinMatrix`, `galerkinVector`, `newtonIncrementCoords`,
   `newtonStepCoords`, `IsNewtonBelowTol`).

## Main declarations

* `rightTimeTrace`, `leftTimeTrace`, `rightTimeTrace_eq_atTime_of_continuousOn_Icc`,
  `leftTimeTrace_eq_atTime_of_continuousOn_Icc`.
* `bulkSlabForm`, `surfaceSlabForm`, `upwindBilinearForm`, `upwindLinearForm`,
  `couplingBilinearForm`.
* `ghostPenaltyWeight`, `isoPatchJump`, `polyFunSubmodule_eq_of_eqOn_simplex`,
  `directGhostPenaltyForm`, `normalGradStabilizationForm`, `stabilizationForm`.
* `linearCoupledBilinearForm`, `IsDiscreteLinearStepSolution`,
  `bulkSlabForm_add_upwind_eq_energy`, `linearCoupledBilinearForm_self_nonneg`,
  `existsUnique_discrete_galerkin_of_pos_diag`.
* `langmuirNonlinearTerm`, `nonlinearResidual`, `printedDF`, `repairedDF`,
  `erratum2a_printedDF_not_linear_and_not_deriv`, `erratum2b_printedDF_surface_coeff_mismatch`,
  `hasDerivAt_nonlinearResidual_repairedDF`, `galerkinMatrix`, `galerkinVector`,
  `newtonIncrementCoords`, `newtonStepCoords`, `IsNewtonBelowTol`,
  `existsUnique_galerkin_increment_eq_inv_mulVec`,
  `newtonIncrementCoords_eq_zero_iff_forall_zero`, `newtonStepCoords_solves_linear_in_one_step`.

## Source correspondence

* `paper.tex` (`arXiv:2401.07807v1`):
  * Subsection 3.3 (lines 247–272): `rightTimeTrace`, `leftTimeTrace`, `bulkSlabForm`,
    `surfaceSlabForm`, `upwindBilinearForm`, `upwindLinearForm`, `couplingBilinearForm`,
    `ghostPenaltyWeight`, `isoPatchJump`, `polyFunSubmodule_eq_of_eqOn_simplex`,
    `directGhostPenaltyForm`, `normalGradStabilizationForm`, `stabilizationForm`,
    `linearCoupledBilinearForm`, `IsDiscreteLinearStepSolution`,
    `bulkSlabForm_add_upwind_eq_energy`, `existsUnique_discrete_galerkin_of_pos_diag`.
  * Subsection 3.4 (lines 273–284): `langmuirNonlinearTerm`, `nonlinearResidual`, `printedDF`,
    `repairedDF`, `hasDerivAt_nonlinearResidual_repairedDF`, `galerkinMatrix`, `galerkinVector`,
    `newtonIncrementCoords`, `newtonStepCoords`, `IsNewtonBelowTol`,
    `existsUnique_galerkin_increment_eq_inv_mulVec`,
    `newtonIncrementCoords_eq_zero_iff_forall_zero`,
    `newtonStepCoords_solves_linear_in_one_step`.

## Formalization Notes

* Subsection 3.4, displayed definition of $DF(w, v)$ (lines 281–282 of `arXiv:2401.07807v1`):
  the printed formula writes $+ b_B B_s^n(w_S, v_S)$ in place of $+ b_S B_s^n(w_S, v_S)$ and writes
  $+ B_{\mathrm{coup}}(u, v)$ in place of $+ B_{\mathrm{coup}}(w, v)$. Consequently, `printedDF` is
  neither linear in $w$ nor equal to the directional derivative of $F(u + \varepsilon w, v)$ at
  $\varepsilon = 0$ in general; see `erratum2a_printedDF_not_linear_and_not_deriv`,
  `erratum2b_printedDF_surface_coeff_mismatch`, and `hasDerivAt_nonlinearResidual_repairedDF`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07807

open Filter InnerProductSpace Matrix MeasureTheory

/-! ### 1. One-Sided Time-Slice Traces $u_+^n$ and $u_-^n$ -/

section TimeTraces

/-- Right-sided temporal trace $u_+(t)(x) = \lim_{s \searrow t} u(x, s)$. -/
noncomputable def rightTimeTrace {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (t : ℝ)
    (x : EuclidSpace d) : ℝ :=
  limUnder (nhdsWithin t (Set.Ioi t)) (fun s ↦ u (x, s))

theorem rightTimeTrace_def {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (t : ℝ) (x : EuclidSpace d) :
    rightTimeTrace u t x = limUnder (nhdsWithin t (Set.Ioi t)) (fun s ↦ u (x, s)) := rfl

/-- Left-sided temporal trace $u_-(t)(x) = \lim_{s \nearrow t} u(x, s)$. -/
noncomputable def leftTimeTrace {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (t : ℝ)
    (x : EuclidSpace d) : ℝ :=
  limUnder (nhdsWithin t (Set.Iio t)) (fun s ↦ u (x, s))

theorem leftTimeTrace_def {d : ℕ} (u : EuclidSpace d × ℝ → ℝ) (t : ℝ) (x : EuclidSpace d) :
    leftTimeTrace u t x = limUnder (nhdsWithin t (Set.Iio t)) (fun s ↦ u (x, s)) := rfl

@[simp]
theorem rightTimeTrace_const {d : ℕ} (c : ℝ) (t : ℝ) (x : EuclidSpace d) :
    rightTimeTrace (fun _ ↦ c) t x = c := tendsto_const_nhds.limUnder_eq

@[simp]
theorem rightTimeTrace_zero {d : ℕ} (t : ℝ) (x : EuclidSpace d) :
    rightTimeTrace (0 : EuclidSpace d × ℝ → ℝ) t x = 0 := tendsto_const_nhds.limUnder_eq

@[simp]
theorem leftTimeTrace_const {d : ℕ} (c : ℝ) (t : ℝ) (x : EuclidSpace d) :
    leftTimeTrace (fun _ ↦ c) t x = c := tendsto_const_nhds.limUnder_eq

@[simp]
theorem leftTimeTrace_zero {d : ℕ} (t : ℝ) (x : EuclidSpace d) :
    leftTimeTrace (0 : EuclidSpace d × ℝ → ℝ) t x = 0 := tendsto_const_nhds.limUnder_eq

/-- Evaluation of `rightTimeTrace` from a right-hand limit `Tendsto`. -/
theorem rightTimeTrace_eq_of_tendsto {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t L : ℝ}
    {x : EuclidSpace d}
    (h : Filter.Tendsto (fun s ↦ u (x, s)) (nhdsWithin t (Set.Ioi t)) (nhds L)) :
    rightTimeTrace u t x = L := h.limUnder_eq

/-- Evaluation of `leftTimeTrace` from a left-hand limit `Tendsto`. -/
theorem leftTimeTrace_eq_of_tendsto {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t L : ℝ}
    {x : EuclidSpace d}
    (h : Filter.Tendsto (fun s ↦ u (x, s)) (nhdsWithin t (Set.Iio t)) (nhds L)) :
    leftTimeTrace u t x = L := h.limUnder_eq

/-- If $s \mapsto u(x, s)$ is right-continuous at $t$ (`ContinuousWithinAt` on $[t, \infty)`), then
`rightTimeTrace u t x = u (x, t)`. -/
theorem rightTimeTrace_eq_of_continuousWithinAt_Ici {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t : ℝ}
    {x : EuclidSpace d} (h : ContinuousWithinAt (fun s ↦ u (x, s)) (Set.Ici t) t) :
    rightTimeTrace u t x = u (x, t) :=
  (h.mono Set.Ioi_subset_Ici_self).limUnder_eq

/-- If $s \mapsto u(x, s)$ is left-continuous at $t$ (`ContinuousWithinAt` on `(-\infty, t]`), then
`leftTimeTrace u t x = u (x, t)`. -/
theorem leftTimeTrace_eq_of_continuousWithinAt_Iic {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t : ℝ}
    {x : EuclidSpace d} (h : ContinuousWithinAt (fun s ↦ u (x, s)) (Set.Iic t) t) :
    leftTimeTrace u t x = u (x, t) :=
  (h.mono Set.Iio_subset_Iic_self).limUnder_eq

/-- On a nondegenerate slab $[t_0, t_1]$ (`t₀ < t₁`), temporal continuity on $[t_0, t_1]$ yields
`rightTimeTrace u t₀ x = u (x, t₀)`. -/
theorem rightTimeTrace_eq_of_continuousOn_Icc {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {x : EuclidSpace d}
    (hcont : ContinuousOn (fun s ↦ u (x, s)) (Set.Icc t₀ t₁)) :
    rightTimeTrace u t₀ x = u (x, t₀) := by
  have hmem : Set.Icc t₀ t₁ ∈ nhdsWithin t₀ (Set.Ioi t₀) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio t₁, Iio_mem_nhds ht, fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2.le, hs1.le⟩⟩
  exact ((hcont t₀ (Set.left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin hmem).limUnder_eq

/-- On a nondegenerate slab $[t_0, t_1]$ (`t₀ < t₁`), temporal continuity on $[t_0, t_1]$ yields
`leftTimeTrace u t₁ x = u (x, t₁)`. -/
theorem leftTimeTrace_eq_of_continuousOn_Icc {d : ℕ} {u : EuclidSpace d × ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {x : EuclidSpace d}
    (hcont : ContinuousOn (fun s ↦ u (x, s)) (Set.Icc t₀ t₁)) :
    leftTimeTrace u t₁ x = u (x, t₁) := by
  have hmem : Set.Icc t₀ t₁ ∈ nhdsWithin t₁ (Set.Iio t₁) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Ioi t₀, Ioi_mem_nhds ht, fun _ ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.le⟩⟩
  exact ((hcont t₁ (Set.right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin hmem).limUnder_eq

/-- When $s \mapsto u(x, s)$ is continuous on $[t_0, t_1]$ (`t₀ < t₁`) for every $x$,
`rightTimeTrace u t₀ = atTime u t₀`. -/
theorem rightTimeTrace_eq_atTime_of_continuousOn_Icc {d : ℕ} {u : EuclidSpace d × ℝ → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hcont : ∀ x, ContinuousOn (fun s ↦ u (x, s)) (Set.Icc t₀ t₁)) :
    rightTimeTrace u t₀ = atTime u t₀ :=
  funext fun x ↦ rightTimeTrace_eq_of_continuousOn_Icc ht (hcont x)

/-- When $s \mapsto u(x, s)$ is continuous on $[t_0, t_1]$ (`t₀ < t₁`) for every $x$,
`leftTimeTrace u t₁ = atTime u t₁`. -/
theorem leftTimeTrace_eq_atTime_of_continuousOn_Icc {d : ℕ} {u : EuclidSpace d × ℝ → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hcont : ∀ x, ContinuousOn (fun s ↦ u (x, s)) (Set.Icc t₀ t₁)) :
    leftTimeTrace u t₁ = atTime u t₁ :=
  funext fun x ↦ leftTimeTrace_eq_of_continuousOn_Icc ht (hcont x)

end TimeTraces

/-! ### 2. Discrete Bilinear and Linear Forms for the Linear Henry Case -/

section LinearForms

/-- Bulk space-time convection-diffusion bilinear form
$B_b^n(u_B, v_B) = (\partial_t u_B + \vec{w} \cdot \nabla u_B, v_B)_{Q^{h,n}}
  + k_B (\nabla u_B, \nabla v_B)_{Q^{h,n}}$. -/
noncomputable def bulkSlabForm {d : ℕ} (μ_Q : Measure (EuclidSpace d × ℝ))
    (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ) (u_B v_B : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∫ p, ((timePartial u_B p + ⟪w p, spatialGrad (atTime u_B p.2) p.1⟫_ℝ) * v_B p +
    k_B * ⟪spatialGrad (atTime u_B p.2) p.1, spatialGrad (atTime v_B p.2) p.1⟫_ℝ) ∂μ_Q

theorem bulkSlabForm_def {d : ℕ} (μ_Q : Measure (EuclidSpace d × ℝ))
    (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ) (u_B v_B : EuclidSpace d × ℝ → ℝ) :
    bulkSlabForm μ_Q w k_B u_B v_B =
      ∫ p, ((timePartial u_B p + ⟪w p, spatialGrad (atTime u_B p.2) p.1⟫_ℝ) * v_B p +
        k_B * ⟪spatialGrad (atTime u_B p.2) p.1, spatialGrad (atTime v_B p.2) p.1⟫_ℝ) ∂μ_Q := rfl

@[simp]
theorem bulkSlabForm_const_left {d : ℕ} (μ_Q : Measure (EuclidSpace d × ℝ))
    (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B c : ℝ) (v_B : EuclidSpace d × ℝ → ℝ) :
    bulkSlabForm μ_Q w k_B (fun _ ↦ c) v_B = 0 := by
  have hat : ∀ t : ℝ, atTime (fun _ : EuclidSpace d × ℝ ↦ c) t = fun _ ↦ c := fun _ ↦ rfl
  simp [bulkSlabForm_def, hat]

@[simp]
theorem bulkSlabForm_zero_left {d : ℕ} (μ_Q : Measure (EuclidSpace d × ℝ))
    (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ) (v_B : EuclidSpace d × ℝ → ℝ) :
    bulkSlabForm μ_Q w k_B 0 v_B = 0 := bulkSlabForm_const_left μ_Q w k_B 0 v_B

@[simp]
theorem bulkSlabForm_zero_right {d : ℕ} (μ_Q : Measure (EuclidSpace d × ℝ))
    (w : EuclidSpace d × ℝ → EuclidSpace d) (k_B : ℝ) (u_B : EuclidSpace d × ℝ → ℝ) :
    bulkSlabForm μ_Q w k_B u_B 0 = 0 := by
  have hat : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [bulkSlabForm_def, hat]

/-- Surface space-time convection-diffusion bilinear form
$B_s^n(u_S, v_S) = (\partial_t u_S + \vec{w} \cdot \nabla u_S + u_S \mathrm{div}_\Gamma \vec{w},
  v_S)_{\Gamma^{h,n}} + k_S (\nabla_\Gamma u_S, \nabla_\Gamma v_S)_{\Gamma^{h,n}}$. -/
noncomputable def surfaceSlabForm {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ) (u_S v_S : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∫ p, ((timePartial u_S p + ⟪w p, spatialGrad (atTime u_S p.2) p.1⟫_ℝ +
      u_S p * surfaceDiv (atTime n p.2) (atTime w p.2) p.1) * v_S p +
    k_S * ⟪surfaceGrad (atTime n p.2) (atTime u_S p.2) p.1,
      surfaceGrad (atTime n p.2) (atTime v_S p.2) p.1⟫_ℝ) ∂μ_Γ

theorem surfaceSlabForm_def {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ) (u_S v_S : EuclidSpace d × ℝ → ℝ) :
    surfaceSlabForm μ_Γ n w k_S u_S v_S =
      ∫ p, ((timePartial u_S p + ⟪w p, spatialGrad (atTime u_S p.2) p.1⟫_ℝ +
          u_S p * surfaceDiv (atTime n p.2) (atTime w p.2) p.1) * v_S p +
        k_S * ⟪surfaceGrad (atTime n p.2) (atTime u_S p.2) p.1,
          surfaceGrad (atTime n p.2) (atTime v_S p.2) p.1⟫_ℝ) ∂μ_Γ := rfl

@[simp]
theorem surfaceSlabForm_zero_left {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ) (v_S : EuclidSpace d × ℝ → ℝ) :
    surfaceSlabForm μ_Γ n w k_S 0 v_S = 0 := by
  have hat : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [surfaceSlabForm_def, hat]

@[simp]
theorem surfaceSlabForm_zero_right {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ) (u_S : EuclidSpace d × ℝ → ℝ) :
    surfaceSlabForm μ_Γ n w k_S u_S 0 = 0 := by
  have hat : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [surfaceSlabForm_def, hat]

/-- Sign invariance of `surfaceSlabForm` under reversing $\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem surfaceSlabForm_neg_normal {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ) (u_S v_S : EuclidSpace d × ℝ → ℝ) :
    surfaceSlabForm μ_Γ (fun q ↦ -n q) w k_S u_S v_S = surfaceSlabForm μ_Γ n w k_S u_S v_S := by
  have hneg : ∀ t : ℝ, atTime (fun q ↦ -n q) t = fun x ↦ -atTime n t x := fun _ ↦ rfl
  rw [surfaceSlabForm_def, surfaceSlabForm_def]
  congr 1; ext p
  simp only [hneg, surfaceDiv_neg_normal, surfaceGrad_neg_normal]

/-- Temporal upwind bilinear form
$B_{\mathrm{upw}}^n(u, v) = b_B (u_{B,+}^{n-1}, v_{B,+}^{n-1})_{\Omega^h(t_{n-1})}
  + b_S (u_{S,+}^{n-1}, v_{S,+}^{n-1})_{\Gamma^h(t_{n-1})}$. -/
noncomputable def upwindBilinearForm {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_B * (∫ x, rightTimeTrace u.1 t_prev x * rightTimeTrace v.1 t_prev x ∂μ_Ω0) +
    b_S * (∫ x, rightTimeTrace u.2 t_prev x * rightTimeTrace v.2 t_prev x ∂μ_Γ0)

theorem upwindBilinearForm_def {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u v =
      b_B * (∫ x, rightTimeTrace u.1 t_prev x * rightTimeTrace v.1 t_prev x ∂μ_Ω0) +
        b_S * (∫ x, rightTimeTrace u.2 t_prev x * rightTimeTrace v.2 t_prev x ∂μ_Γ0) := rfl

@[simp]
theorem upwindBilinearForm_zero_left {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S (0, 0) v = 0 := by simp [upwindBilinearForm_def]

@[simp]
theorem upwindBilinearForm_zero_right {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u (0, 0) = 0 := by simp [upwindBilinearForm_def]

/-- Symmetry $B_{\mathrm{upw}}^n(u, v) = B_{\mathrm{upw}}^n(v, u)$ of `upwindBilinearForm`. -/
theorem upwindBilinearForm_comm {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u v =
      upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S v u := by
  simp only [upwindBilinearForm_def, mul_comm (rightTimeTrace u.1 _ _),
    mul_comm (rightTimeTrace u.2 _ _)]

/-- Nonnegativity $0 \le B_{\mathrm{upw}}^n(v, v)$ for nonnegative weights $0 \le b_B, b_S$. -/
theorem upwindBilinearForm_self_nonneg {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev : ℝ) {b_B b_S : ℝ} (hbB : 0 ≤ b_B) (hbS : 0 ≤ b_S)
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    0 ≤ upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S v v :=
  add_nonneg
    (mul_nonneg hbB (integral_nonneg fun _ ↦ mul_self_nonneg _))
    (mul_nonneg hbS (integral_nonneg fun _ ↦ mul_self_nonneg _))

/-- Temporal upwind right-hand-side linear form
$f_{\mathrm{upw}}^n(v) = b_B (\Pi_u u_{B,-}^{n-1}, v_{B,+}^{n-1})_{\Omega^h(t_{n-1})}
  + b_S (\Pi_u u_{S,-}^{n-1}, v_{S,+}^{n-1})_{\Gamma^h(t_{n-1})}$. -/
noncomputable def upwindLinearForm {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_B * (∫ x, projOp (leftTimeTrace u_prev.1 t_prev) x * rightTimeTrace v.1 t_prev x ∂μ_Ω0) +
    b_S * (∫ x, projOp (leftTimeTrace u_prev.2 t_prev) x * rightTimeTrace v.2 t_prev x ∂μ_Γ0)

theorem upwindLinearForm_def {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v =
      b_B * (∫ x, projOp (leftTimeTrace u_prev.1 t_prev) x * rightTimeTrace v.1 t_prev x ∂μ_Ω0) +
        b_S * (∫ x, projOp (leftTimeTrace u_prev.2 t_prev) x *
          rightTimeTrace v.2 t_prev x ∂μ_Γ0) := rfl

@[simp]
theorem upwindLinearForm_zero_right {d : ℕ} (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (t_prev b_B b_S : ℝ) (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev (0, 0) = 0 := by
  simp [upwindLinearForm_def]

/-- **Upwind temporal continuity consistency**: when $u$ has matching right and left traces across
$t_{\mathrm{prev}}$ and $\Pi_u = \mathrm{id}$, $B_{\mathrm{upw}}^n(u, v) = f_{\mathrm{upw}}^n(v)$.
-/
theorem upwindBilinearForm_eq_upwindLinearForm_of_trace_eq {d : ℕ}
    (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d)) (t_prev b_B b_S : ℝ)
    {u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ))
    (h₁ : rightTimeTrace u.1 t_prev = leftTimeTrace u.1 t_prev)
    (h₂ : rightTimeTrace u.2 t_prev = leftTimeTrace u.2 t_prev) :
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u v =
      upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S id u v := by
  simp [upwindBilinearForm_def, upwindLinearForm_def, h₁, h₂]

/-- Linear Henry interface coupling bilinear form
$B_{\mathrm{coup}}(u, v) = (b_B u_B - b_S u_S, b_B v_B - b_S v_S)_{\Gamma^{h,n}}$. -/
noncomputable def couplingBilinearForm {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  ∫ p, henryCoupling b_B b_S (u.1 p) (u.2 p) * henryCoupling b_B b_S (v.1 p) (v.2 p) ∂μ_Γ

theorem couplingBilinearForm_def {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    couplingBilinearForm μ_Γ b_B b_S u v =
      ∫ p, henryCoupling b_B b_S (u.1 p) (u.2 p) *
        henryCoupling b_B b_S (v.1 p) (v.2 p) ∂μ_Γ := rfl

@[simp]
theorem couplingBilinearForm_zero_left {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    couplingBilinearForm μ_Γ b_B b_S (0, 0) v = 0 := by simp [couplingBilinearForm_def]

@[simp]
theorem couplingBilinearForm_zero_right {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    couplingBilinearForm μ_Γ b_B b_S u (0, 0) = 0 := by simp [couplingBilinearForm_def]

/-- Symmetry $B_{\mathrm{coup}}(u, v) = B_{\mathrm{coup}}(v, u)$ of `couplingBilinearForm`. -/
theorem couplingBilinearForm_comm {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    couplingBilinearForm μ_Γ b_B b_S u v = couplingBilinearForm μ_Γ b_B b_S v u := by
  simp only [couplingBilinearForm_def, mul_comm (henryCoupling b_B b_S (u.1 _) _)]

/-- Nonnegativity $0 \le B_{\mathrm{coup}}(v, v)$ for all real coupling constants $b_B, b_S$. -/
theorem couplingBilinearForm_self_nonneg {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    0 ≤ couplingBilinearForm μ_Γ b_B b_S v v :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

end LinearForms

/-! ### 3. Direct Ghost Penalty and Normal-Gradient Stabilization $J^n(u, v)$ -/

section Stabilization

/-- Scaling weight $\frac{\gamma_B}{h^2}(1 + \frac{\Delta t}{h})$ of the space-time direct Ghost
penalty stabilization. -/
noncomputable def ghostPenaltyWeight (γ_B h dt : ℝ) : ℝ := (γ_B / h ^ 2) * (1 + dt / h)

theorem ghostPenaltyWeight_def (γ_B h dt : ℝ) :
    ghostPenaltyWeight γ_B h dt = (γ_B / h ^ 2) * (1 + dt / h) := rfl

/-- Strict positivity of `ghostPenaltyWeight γ_B h dt` when `0 < γ_B`, `0 < h`, and `0 ≤ dt`. -/
theorem ghostPenaltyWeight_pos {γ_B h dt : ℝ} (hγ : 0 < γ_B) (hh : 0 < h) (hdt : 0 ≤ dt) :
    0 < ghostPenaltyWeight γ_B h dt :=
  mul_pos (div_pos hγ (sq_pos_of_pos hh)) (by positivity)

/-- Nonnegativity of `ghostPenaltyWeight γ_B h dt` when `0 ≤ γ_B`, `0 ≤ h`, and `0 ≤ dt`. -/
theorem ghostPenaltyWeight_nonneg {γ_B h dt : ℝ} (hγ : 0 ≤ γ_B) (hh : 0 ≤ h) (hdt : 0 ≤ dt) :
    0 ≤ ghostPenaltyWeight γ_B h dt :=
  mul_nonneg (div_nonneg hγ (sq_nonneg h)) (add_nonneg zero_le_one (div_nonneg hdt hh))

/-- Isoparametric facet-patch jump $(p_1 - p_2) \circ (\Theta_h^{\mathrm{st}})^{-1}$ between two
reference-domain polynomial extensions mapped by `spaceTimeIsoMap θ`. -/
def isoPatchJump {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (p₁ p₂ : EuclidSpace d × ℝ → ℝ) (q : EuclidSpace d × ℝ) : ℝ :=
  p₁ ((spaceTimeIsoMap θ).symm q) - p₂ ((spaceTimeIsoMap θ).symm q)

theorem isoPatchJump_def {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (p₁ p₂ : EuclidSpace d × ℝ → ℝ) (q : EuclidSpace d × ℝ) :
    isoPatchJump θ p₁ p₂ q =
      p₁ ((spaceTimeIsoMap θ).symm q) - p₂ ((spaceTimeIsoMap θ).symm q) := rfl

/-- Global polynomial jump consistency: when both elements of a facet patch share the same global
reference function $p$, the isoparametric patch jump vanishes identically. -/
@[simp, grind =]
theorem isoPatchJump_self {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (p : EuclidSpace d × ℝ → ℝ) (q : EuclidSpace d × ℝ) : isoPatchJump θ p p q = 0 :=
  sub_self _

/-- Reversing the element ordering on a facet patch negates `isoPatchJump`. -/
theorem isoPatchJump_swap {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (p₁ p₂ : EuclidSpace d × ℝ → ℝ) (q : EuclidSpace d × ℝ) :
    isoPatchJump θ p₁ p₂ q = -isoPatchJump θ p₂ p₁ q := (neg_sub _ _).symm

/-- Linear jump operator induced by two linear reference-extension maps `E₁, E₂` and
`spaceTimeIsoMap θ`. -/
def isoPatchJumpLM {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (E₁ E₂ : (EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)) :
    (EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ) where
  toFun u q := isoPatchJump θ (E₁ u) (E₂ u) q
  map_add' _ _ := by ext q; simp [isoPatchJump_def]; ring
  map_smul' _ _ := by ext q; simp [isoPatchJump_def]; ring

@[simp, grind =]
theorem isoPatchJumpLM_apply {d : ℕ} (θ : ℝ → (EuclidSpace d ≃ EuclidSpace d))
    (E₁ E₂ : (EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ))
    (u : EuclidSpace d × ℝ → ℝ) (q : EuclidSpace d × ℝ) :
    isoPatchJumpLM θ E₁ E₂ u q = isoPatchJump θ (E₁ u) (E₂ u) q := rfl

/-- **Uniqueness of simplicial polynomial extension**: any two spatial polynomials
`p₁, p₂ ∈ Module.polyFunSubmodule (EuclidSpace d) ks` that agree on the closed interior of a
nondegenerate $d$-simplex `K` are equal everywhere on `EuclidSpace d`. -/
theorem polyFunSubmodule_eq_of_eqOn_simplex {d ks : ℕ}
    (K : Affine.Simplex ℝ (EuclidSpace d) d) {p₁ p₂ : EuclidSpace d → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule (EuclidSpace d) ks)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule (EuclidSpace d) ks)
    (heq : Set.EqOn p₁ p₂ K.closedInterior) : p₁ = p₂ :=
  sub_eq_zero.mp <| K.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
    (Submodule.sub_mem _ hp₁ hp₂) fun α ↦
      sub_eq_zero.mpr (heq (K.principalNode_mem_closedInterior α))

/-- Space-time direct Ghost penalty bilinear form
$\sum_{F \in \mathcal{F}_n} \int_{I_n} \int_{\omega_F(t)}
  \frac{\gamma_B}{h^2}(1 + \frac{\Delta t}{h}) [u_B]_{\omega_F} [v_B]_{\omega_F}$. -/
noncomputable def directGhostPenaltyForm {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (u_B v_B : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∑ F ∈ facetSet, ∫ t in In, ∫ x in patchSlice F t,
    ghostPenaltyWeight γ_B h dt * jumpOp F u_B (x, t) * jumpOp F v_B (x, t)

theorem directGhostPenaltyForm_def {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (u_B v_B : EuclidSpace d × ℝ → ℝ) :
    directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp u_B v_B =
      ∑ F ∈ facetSet, ∫ t in In, ∫ x in patchSlice F t,
        ghostPenaltyWeight γ_B h dt * jumpOp F u_B (x, t) * jumpOp F v_B (x, t) := rfl

@[simp]
theorem directGhostPenaltyForm_zero_left {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (v_B : EuclidSpace d × ℝ → ℝ) :
    directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp 0 v_B = 0 := by
  simp [directGhostPenaltyForm_def]

@[simp]
theorem directGhostPenaltyForm_zero_right {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (u_B : EuclidSpace d × ℝ → ℝ) :
    directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp u_B 0 = 0 := by
  simp [directGhostPenaltyForm_def]

/-- Whenever `u_B` has zero jump across every active facet $F \in \mathcal{F}_n$ (in particular, for
globally smooth polynomials under consistent element extensions), `directGhostPenaltyForm` vanishes.
-/
theorem directGhostPenaltyForm_eq_zero_of_jump_eq_zero {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    {u_B : EuclidSpace d × ℝ → ℝ} (v_B : EuclidSpace d × ℝ → ℝ)
    (hjump : ∀ F ∈ facetSet, jumpOp F u_B = 0) :
    directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp u_B v_B = 0 := by
  rw [directGhostPenaltyForm_def]; exact Finset.sum_eq_zero fun F hF ↦ by simp [hjump F hF]

/-- Surface normal-gradient stabilization bilinear form
$\int_{\Theta_h^{\mathrm{st}}(\mathcal{E}(\Gamma^{\mathrm{lin},n}))}
  \gamma_S (\vec{n}_h \cdot \nabla u_S)(\vec{n}_h \cdot \nabla v_S)$. -/
noncomputable def normalGradStabilizationForm {d : ℕ}
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (u_S v_S : EuclidSpace d × ℝ → ℝ) : ℝ :=
  ∫ q in isoActiveSurfReg,
    γ_S * ⟪n_h q, spatialGrad (atTime u_S q.2) q.1⟫_ℝ *
      ⟪n_h q, spatialGrad (atTime v_S q.2) q.1⟫_ℝ

theorem normalGradStabilizationForm_def {d : ℕ}
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (u_S v_S : EuclidSpace d × ℝ → ℝ) :
    normalGradStabilizationForm isoActiveSurfReg γ_S n_h u_S v_S =
      ∫ q in isoActiveSurfReg,
        γ_S * ⟪n_h q, spatialGrad (atTime u_S q.2) q.1⟫_ℝ *
          ⟪n_h q, spatialGrad (atTime v_S q.2) q.1⟫_ℝ := rfl

/-- `normalGradStabilizationForm` vanishes on spatially constant functions $u_S(x, t) = g(t)$. -/
@[simp]
theorem normalGradStabilizationForm_spatially_const_left {d : ℕ}
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (g : ℝ → ℝ) (v_S : EuclidSpace d × ℝ → ℝ) :
    normalGradStabilizationForm isoActiveSurfReg γ_S n_h (fun q ↦ g q.2) v_S = 0 := by
  have hat : ∀ t : ℝ, atTime (fun q : EuclidSpace d × ℝ ↦ g q.2) t = fun _ ↦ g t := fun _ ↦ rfl
  simp [normalGradStabilizationForm_def, hat]

@[simp]
theorem normalGradStabilizationForm_zero_left {d : ℕ}
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (v_S : EuclidSpace d × ℝ → ℝ) :
    normalGradStabilizationForm isoActiveSurfReg γ_S n_h 0 v_S = 0 :=
  normalGradStabilizationForm_spatially_const_left isoActiveSurfReg γ_S n_h (fun _ ↦ 0) v_S

@[simp]
theorem normalGradStabilizationForm_zero_right {d : ℕ}
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (u_S : EuclidSpace d × ℝ → ℝ) :
    normalGradStabilizationForm isoActiveSurfReg γ_S n_h u_S 0 = 0 := by
  have hat : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [normalGradStabilizationForm_def, hat]

@[simp]
theorem normalGradStabilizationForm_empty {d : ℕ} (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d) (u_S v_S : EuclidSpace d × ℝ → ℝ) :
    normalGradStabilizationForm ∅ γ_S n_h u_S v_S = 0 := by
  simp [normalGradStabilizationForm_def]

/-- Combined CutFEM stabilization bilinear form $J^n(u, v)$ summing the bulk direct Ghost penalty
and the surface normal-gradient stabilization. -/
noncomputable def stabilizationForm {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp u.1 v.1 +
    normalGradStabilizationForm isoActiveSurfReg γ_S n_h u.2 v.2

theorem stabilizationForm_def {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v =
      directGhostPenaltyForm facetSet In patchSlice γ_B h dt jumpOp u.1 v.1 +
        normalGradStabilizationForm isoActiveSurfReg γ_S n_h u.2 v.2 := rfl

@[simp]
theorem stabilizationForm_zero_left {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h
      (0, 0) v = 0 := by simp [stabilizationForm_def]

@[simp]
theorem stabilizationForm_zero_right {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h
      u (0, 0) = 0 := by simp [stabilizationForm_def]

/-- Symmetry $J^n(u, v) = J^n(v, u)$ of `stabilizationForm`. -/
theorem stabilizationForm_comm {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v =
      stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h v u := by
  simp only [stabilizationForm_def, directGhostPenaltyForm_def, normalGradStabilizationForm_def]
  congr 1
  · refine Finset.sum_congr rfl fun F _ ↦ ?_; congr 1; ext t; congr 1; ext x; ring
  · congr 1; ext q; ring

/-- Nonnegativity $0 \le J^n(v, v)$ when `0 ≤ γ_B`, `0 ≤ γ_S`, `0 ≤ h`, and `0 ≤ dt`. -/
theorem stabilizationForm_self_nonneg {d : ℕ} {ι : Type*}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) {γ_B h dt : ℝ}
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) {γ_S : ℝ}
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ))
    (hγB : 0 ≤ γ_B) (hh : 0 ≤ h) (hdt : 0 ≤ dt) (hγS : 0 ≤ γ_S) :
    0 ≤ stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h v v := by
  rw [stabilizationForm_def, directGhostPenaltyForm_def, normalGradStabilizationForm_def]
  have hw := ghostPenaltyWeight_nonneg hγB hh hdt
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ ?_)
    (integral_nonneg fun _ ↦ ?_)
  · rw [mul_assoc]; exact mul_nonneg hw (mul_self_nonneg _)
  · rw [mul_assoc]; exact mul_nonneg hγS (mul_self_nonneg _)

end Stabilization

/-! ### 4. Total Linear Coupled Form, Upwind Energy Identity, and Galerkin Solvability -/

section LinearCoupledSystem

/-- Total discrete bilinear form on time slab $I_n$ for the linear Henry model:
$A^n(u, v) = b_B B_b^n(u_B, v_B) + b_S B_s^n(u_S, v_S) + B_{\mathrm{upw}}^n(u, v)
  + J^n(u, v) + B_{\mathrm{coup}}(u, v)$. -/
noncomputable def linearCoupledBilinearForm {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_B * bulkSlabForm μ_Q w k_B u.1 v.1 + b_S * surfaceSlabForm μ_Γ n w k_S u.2 v.2 +
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u v +
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v +
    couplingBilinearForm μ_Γ b_B b_S u v

theorem linearCoupledBilinearForm_def {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w t_prev b_B b_S k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v =
      b_B * bulkSlabForm μ_Q w k_B u.1 v.1 + b_S * surfaceSlabForm μ_Γ n w k_S u.2 v.2 +
        upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S u v +
        stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v +
        couplingBilinearForm μ_Γ b_B b_S u v := rfl

@[simp]
theorem linearCoupledBilinearForm_zero_left {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w t_prev b_B b_S k_B k_S
      facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h (0, 0) v = 0 := by
  simp [linearCoupledBilinearForm_def]

/-- Discrete variational problem on a single time slab $I_n$ in the linear Henry case: find
$u \in W_h^n$ such that $A^n(u, v) = f_{\mathrm{upw}}^n(v)$ for all $v \in W_h^n$. -/
def IsDiscreteLinearStepSolution {d : ℕ} {ι : Type*}
    (W_h : Submodule ℝ ((EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)))
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : Prop :=
  u ∈ W_h ∧ ∀ v ∈ W_h,
    linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w t_prev b_B b_S k_B k_S
      facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v =
    upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v

private lemma setIntegral_Icc_timePartial_mul_self {d : ℕ} {v : EuclidSpace d × ℝ → ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (x : EuclidSpace d)
    (hdiff : ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ (fun s ↦ v (x, s)) t)
    (hcont_dt : ContinuousOn (fun t ↦ timePartial v (x, t)) (Set.Icc t₀ t₁)) :
    ∫ t in Set.Icc t₀ t₁, timePartial v (x, t) * v (x, t) =
      (1 / 2) * v (x, t₁) ^ 2 - (1 / 2) * v (x, t₀) ^ 2 := by
  have hcont_v : ContinuousOn (fun s ↦ v (x, s)) (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ (hdiff t ht_mem).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * v (x, s) ^ 2) (timePartial v (x, t) * v (x, t)) t := by
    rw [Set.uIcc_of_le ht.le]; intro t ht_mem
    have hd := ((hdiff t ht_mem).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    have htp : deriv (fun s ↦ v (x, s)) t = timePartial v (x, t) := rfl
    rw [htp] at hd; convert hd using 1; ring
  have hint : IntervalIntegrable (fun t ↦ timePartial v (x, t) * v (x, t)) volume t₀ t₁ :=
    (hcont_dt.mul hcont_v).intervalIntegrable_of_Icc ht.le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- **Stationary space-time bulk upwind energy identity**: on a product slab
$\mu_\Omega \times \mathrm{Leb}|_{[t_0, t_1]}$ (`t₀ < t₁`) with zero convection $\vec{w} = 0$,
$B_b^n(v_B, v_B) + \|v_{B,+}(t_0)\|_{L^2(\mu_\Omega)}^2 =
  \frac{1}{2}\|v_B(\cdot, t_1)\|_{L^2(\mu_\Omega)}^2
  + \frac{1}{2}\|v_B(\cdot, t_0)\|_{L^2(\mu_\Omega)}^2
  + k_B \|\nabla v_B\|_{L^2(\mu_Q)}^2$. -/
theorem bulkSlabForm_add_upwind_eq_energy {d : ℕ} (μ_Ω : Measure (EuclidSpace d)) [SFinite μ_Ω]
    {t₀ t₁ : ℝ} (k_B : ℝ) {v_B : EuclidSpace d × ℝ → ℝ} (ht : t₀ < t₁)
    (hdiff : ∀ x, ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ (fun s ↦ v_B (x, s)) t)
    (hcont_dt : ∀ x, ContinuousOn (fun t ↦ timePartial v_B (x, t)) (Set.Icc t₀ t₁))
    (hint_time : Integrable (fun p : EuclidSpace d × ℝ ↦ timePartial v_B p * v_B p)
      (μ_Ω.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hint_grad : Integrable (fun p : EuclidSpace d × ℝ ↦ ‖spatialGrad (atTime v_B p.2) p.1‖ ^ 2)
      (μ_Ω.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hint_t0 : Integrable (fun x ↦ v_B (x, t₀) ^ 2) μ_Ω)
    (hint_t1 : Integrable (fun x ↦ v_B (x, t₁) ^ 2) μ_Ω) :
    bulkSlabForm (μ_Ω.prod (volume.restrict (Set.Icc t₀ t₁))) 0 k_B v_B v_B +
        ∫ x, rightTimeTrace v_B t₀ x ^ 2 ∂μ_Ω =
      (1 / 2) * (∫ x, v_B (x, t₁) ^ 2 ∂μ_Ω) + (1 / 2) * (∫ x, v_B (x, t₀) ^ 2 ∂μ_Ω) +
        k_B * ∫ p, ‖spatialGrad (atTime v_B p.2) p.1‖ ^ 2
          ∂(μ_Ω.prod (volume.restrict (Set.Icc t₀ t₁))) := by
  let ν := volume.restrict (Set.Icc t₀ t₁)
  have hbulk : bulkSlabForm (μ_Ω.prod ν) 0 k_B v_B v_B =
      (∫ p, timePartial v_B p * v_B p ∂(μ_Ω.prod ν)) +
        k_B * ∫ p, ‖spatialGrad (atTime v_B p.2) p.1‖ ^ 2 ∂(μ_Ω.prod ν) := by
    rw [bulkSlabForm_def, ← integral_const_mul, ← integral_add hint_time (hint_grad.const_mul k_B)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
  have hfub : ∫ p, timePartial v_B p * v_B p ∂(μ_Ω.prod ν) =
      (1 / 2) * (∫ x, v_B (x, t₁) ^ 2 ∂μ_Ω) - (1 / 2) * (∫ x, v_B (x, t₀) ^ 2 ∂μ_Ω) := by
    rw [integral_prod _ hint_time]
    have hftc : (fun x ↦ ∫ t, timePartial v_B (x, t) * v_B (x, t) ∂ν) =
        fun x ↦ (1 / 2) * v_B (x, t₁) ^ 2 - (1 / 2) * v_B (x, t₀) ^ 2 :=
      funext fun x ↦ setIntegral_Icc_timePartial_mul_self ht x (hdiff x) (hcont_dt x)
    rw [hftc, integral_sub (hint_t1.const_mul _) (hint_t0.const_mul _),
      integral_const_mul, integral_const_mul]
  have htrace : ∫ x, rightTimeTrace v_B t₀ x ^ 2 ∂μ_Ω = ∫ x, v_B (x, t₀) ^ 2 ∂μ_Ω :=
    integral_congr_ae <| Eventually.of_forall fun x ↦ by
      dsimp only
      rw [rightTimeTrace_eq_of_continuousOn_Icc ht
        (fun t ht_mem ↦ (hdiff x t ht_mem).continuousAt.continuousWithinAt)]
  rw [hbulk, hfub, htrace]; ring

/-- **Stationary space-time surface upwind energy identity** on a product slab
$\mu_\Gamma \times \mathrm{Leb}|_{[t_0, t_1]}$ (`t₀ < t₁`) with $\vec{w} = 0$. -/
theorem surfaceSlabForm_add_upwind_eq_energy {d : ℕ} (μ_Γ0 : Measure (EuclidSpace d))
    [SFinite μ_Γ0] {t₀ t₁ : ℝ} (n : EuclidSpace d × ℝ → EuclidSpace d) (k_S : ℝ)
    {v_S : EuclidSpace d × ℝ → ℝ} (ht : t₀ < t₁)
    (hdiff : ∀ x, ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ (fun s ↦ v_S (x, s)) t)
    (hcont_dt : ∀ x, ContinuousOn (fun t ↦ timePartial v_S (x, t)) (Set.Icc t₀ t₁))
    (hint_time : Integrable (fun p : EuclidSpace d × ℝ ↦ timePartial v_S p * v_S p)
      (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hint_grad : Integrable
      (fun p : EuclidSpace d × ℝ ↦ ‖surfaceGrad (atTime n p.2) (atTime v_S p.2) p.1‖ ^ 2)
      (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hint_t0 : Integrable (fun x ↦ v_S (x, t₀) ^ 2) μ_Γ0)
    (hint_t1 : Integrable (fun x ↦ v_S (x, t₁) ^ 2) μ_Γ0) :
    surfaceSlabForm (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))) n 0 k_S v_S v_S +
        ∫ x, rightTimeTrace v_S t₀ x ^ 2 ∂μ_Γ0 =
      (1 / 2) * (∫ x, v_S (x, t₁) ^ 2 ∂μ_Γ0) + (1 / 2) * (∫ x, v_S (x, t₀) ^ 2 ∂μ_Γ0) +
        k_S * ∫ p, ‖surfaceGrad (atTime n p.2) (atTime v_S p.2) p.1‖ ^ 2
          ∂(μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))) := by
  let ν := volume.restrict (Set.Icc t₀ t₁)
  have hsurf : surfaceSlabForm (μ_Γ0.prod ν) n 0 k_S v_S v_S =
      (∫ p, timePartial v_S p * v_S p ∂(μ_Γ0.prod ν)) +
        k_S * ∫ p, ‖surfaceGrad (atTime n p.2) (atTime v_S p.2) p.1‖ ^ 2 ∂(μ_Γ0.prod ν) := by
    have hat0 : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → EuclidSpace d) t = 0 := fun _ ↦ rfl
    rw [surfaceSlabForm_def, ← integral_const_mul,
      ← integral_add hint_time (hint_grad.const_mul k_S)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [hat0])
  have hfub : ∫ p, timePartial v_S p * v_S p ∂(μ_Γ0.prod ν) =
      (1 / 2) * (∫ x, v_S (x, t₁) ^ 2 ∂μ_Γ0) - (1 / 2) * (∫ x, v_S (x, t₀) ^ 2 ∂μ_Γ0) := by
    rw [integral_prod _ hint_time]
    have hftc : (fun x ↦ ∫ t, timePartial v_S (x, t) * v_S (x, t) ∂ν) =
        fun x ↦ (1 / 2) * v_S (x, t₁) ^ 2 - (1 / 2) * v_S (x, t₀) ^ 2 :=
      funext fun x ↦ setIntegral_Icc_timePartial_mul_self ht x (hdiff x) (hcont_dt x)
    rw [hftc, integral_sub (hint_t1.const_mul _) (hint_t0.const_mul _),
      integral_const_mul, integral_const_mul]
  have htrace : ∫ x, rightTimeTrace v_S t₀ x ^ 2 ∂μ_Γ0 = ∫ x, v_S (x, t₀) ^ 2 ∂μ_Γ0 :=
    integral_congr_ae <| Eventually.of_forall fun x ↦ by
      dsimp only
      rw [rightTimeTrace_eq_of_continuousOn_Icc ht
        (fun t ht_mem ↦ (hdiff x t ht_mem).continuousAt.continuousWithinAt)]
  rw [hsurf, hfub, htrace]; ring

/-- **Coercive diagonal nonnegativity of `linearCoupledBilinearForm`** on stationary product slabs
for nonnegative physical and stabilization parameters. -/
theorem linearCoupledBilinearForm_self_nonneg {d : ℕ} {ι : Type*}
    (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d)) [SFinite μ_Ω0] [SFinite μ_Γ0]
    {t₀ t₁ : ℝ} (n : EuclidSpace d × ℝ → EuclidSpace d) {b_B b_S k_B k_S : ℝ}
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) {γ_B h dt : ℝ}
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) {γ_S : ℝ}
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    {v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (ht : t₀ < t₁) (hbB : 0 ≤ b_B) (hbS : 0 ≤ b_S) (hkB : 0 ≤ k_B) (hkS : 0 ≤ k_S)
    (hγB : 0 ≤ γ_B) (hh : 0 ≤ h) (hdt : 0 ≤ dt) (hγS : 0 ≤ γ_S)
    (hdiffB : ∀ x, ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ (fun s ↦ v.1 (x, s)) t)
    (hcontB : ∀ x, ContinuousOn (fun t ↦ timePartial v.1 (x, t)) (Set.Icc t₀ t₁))
    (hintB_time : Integrable (fun p : EuclidSpace d × ℝ ↦ timePartial v.1 p * v.1 p)
      (μ_Ω0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hintB_grad : Integrable (fun p : EuclidSpace d × ℝ ↦ ‖spatialGrad (atTime v.1 p.2) p.1‖ ^ 2)
      (μ_Ω0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hintB_t0 : Integrable (fun x ↦ v.1 (x, t₀) ^ 2) μ_Ω0)
    (hintB_t1 : Integrable (fun x ↦ v.1 (x, t₁) ^ 2) μ_Ω0)
    (hdiffS : ∀ x, ∀ t ∈ Set.Icc t₀ t₁, DifferentiableAt ℝ (fun s ↦ v.2 (x, s)) t)
    (hcontS : ∀ x, ContinuousOn (fun t ↦ timePartial v.2 (x, t)) (Set.Icc t₀ t₁))
    (hintS_time : Integrable (fun p : EuclidSpace d × ℝ ↦ timePartial v.2 p * v.2 p)
      (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hintS_grad : Integrable
      (fun p : EuclidSpace d × ℝ ↦ ‖surfaceGrad (atTime n p.2) (atTime v.2 p.2) p.1‖ ^ 2)
      (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁))))
    (hintS_t0 : Integrable (fun x ↦ v.2 (x, t₀) ^ 2) μ_Γ0)
    (hintS_t1 : Integrable (fun x ↦ v.2 (x, t₁) ^ 2) μ_Γ0) :
    0 ≤ linearCoupledBilinearForm
      (μ_Ω0.prod (volume.restrict (Set.Icc t₀ t₁)))
      (μ_Γ0.prod (volume.restrict (Set.Icc t₀ t₁)))
      μ_Ω0 μ_Γ0 n 0 t₀ b_B b_S k_B k_S
      facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h v v := by
  let ν := volume.restrict (Set.Icc t₀ t₁)
  have hrearr :
      b_B * bulkSlabForm (μ_Ω0.prod ν) 0 k_B v.1 v.1 +
        b_S * surfaceSlabForm (μ_Γ0.prod ν) n 0 k_S v.2 v.2 +
        upwindBilinearForm μ_Ω0 μ_Γ0 t₀ b_B b_S v v =
      b_B * (bulkSlabForm (μ_Ω0.prod ν) 0 k_B v.1 v.1 +
        ∫ x, rightTimeTrace v.1 t₀ x ^ 2 ∂μ_Ω0) +
      b_S * (surfaceSlabForm (μ_Γ0.prod ν) n 0 k_S v.2 v.2 +
        ∫ x, rightTimeTrace v.2 t₀ x ^ 2 ∂μ_Γ0) := by
    simp only [upwindBilinearForm_def, sq]; ring
  rw [linearCoupledBilinearForm_def, hrearr,
    bulkSlabForm_add_upwind_eq_energy μ_Ω0 k_B ht hdiffB hcontB hintB_time hintB_grad hintB_t0
      hintB_t1,
    surfaceSlabForm_add_upwind_eq_energy μ_Γ0 n k_S ht hdiffS hcontS hintS_time hintS_grad hintS_t0
      hintS_t1]
  have hIB : 0 ≤ (1 / 2) * (∫ x, v.1 (x, t₁) ^ 2 ∂μ_Ω0) +
      (1 / 2) * (∫ x, v.1 (x, t₀) ^ 2 ∂μ_Ω0) +
      k_B * ∫ p, ‖spatialGrad (atTime v.1 p.2) p.1‖ ^ 2 ∂(μ_Ω0.prod ν) :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg hkB (integral_nonneg fun _ ↦ sq_nonneg _))
  have hIS : 0 ≤ (1 / 2) * (∫ x, v.2 (x, t₁) ^ 2 ∂μ_Γ0) +
      (1 / 2) * (∫ x, v.2 (x, t₀) ^ 2 ∂μ_Γ0) +
      k_S * ∫ p, ‖surfaceGrad (atTime n p.2) (atTime v.2 p.2) p.1‖ ^ 2 ∂(μ_Γ0.prod ν) :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (mul_nonneg hkS (integral_nonneg fun _ ↦ sq_nonneg _))
  exact add_nonneg
    (add_nonneg (add_nonneg (mul_nonneg hbB hIB) (mul_nonneg hbS hIS))
      (stabilizationForm_self_nonneg facetSet In patchSlice jumpOp isoActiveSurfReg n_h v
        hγB hh hdt hγS))
    (couplingBilinearForm_self_nonneg (μ_Γ0.prod ν) b_B b_S v)

/-- **Finite-dimensional coercive Galerkin unique solvability**: on any finite-dimensional real
vector space `W`, a bilinear form `B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ` with strictly positive diagonal on
nonzero vectors (`∀ v ≠ 0, 0 < B v v`) induces a unique discrete Galerkin solution for every
linear functional `ℓ : Module.Dual ℝ W`. -/
theorem existsUnique_discrete_galerkin_of_pos_diag {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hpos : ∀ v : W, v ≠ 0 → 0 < B v v)
    (ℓ : Module.Dual ℝ W) :
    ∃! u : W, ∀ v : W, B u v = ℓ v := by
  have hinj : Function.Injective B := injective_iff_map_eq_zero B |>.mpr fun u hu ↦ by
    by_contra hunz
    have hlt := hpos u hunz
    rw [hu, LinearMap.zero_apply] at hlt
    exact lt_irrefl 0 hlt
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    (Module.finBasis ℝ W).toDualEquiv.finrank_eq
  have hbij : Function.Bijective B :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique ℓ
  exact ⟨u, fun v ↦ congrArg (fun f : Module.Dual ℝ W ↦ f v) hu,
    fun u' hu' ↦ huniq u' (LinearMap.ext hu')⟩

end LinearCoupledSystem

/-! ### 5. Nonlinear Langmuir Residual, Erratum 2 Disproofs, Repaired $DF$, and Galerkin Newton -/

section NonlinearAndNewton

/-- Quadratic Langmuir interface coupling integral
$b_{BS} (u_B u_S, b_S v_S - b_B v_B)_{\Gamma^{h,n}}$. -/
noncomputable def langmuirNonlinearTerm {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S b_BS : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_BS * ∫ p, (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ

theorem langmuirNonlinearTerm_def {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S b_BS : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    langmuirNonlinearTerm μ_Γ b_B b_S b_BS u v =
      b_BS * ∫ p, (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ := rfl

@[simp, grind =]
theorem langmuirNonlinearTerm_zero_bBS {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S : ℝ) (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    langmuirNonlinearTerm μ_Γ b_B b_S 0 u v = 0 := by simp [langmuirNonlinearTerm_def]

/-- Combining `couplingBilinearForm` and `langmuirNonlinearTerm` recovers the $L^2(\mu_\Gamma)$
pairing of `langmuirCoupling b_B b_S b_BS u_B u_S` against `henryCoupling b_B b_S v_B v_S`. -/
theorem coupling_add_langmuirNonlinearTerm_eq {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S b_BS : ℝ) {u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (hint₁ : Integrable
      (fun p ↦ henryCoupling b_B b_S (u.1 p) (u.2 p) * henryCoupling b_B b_S (v.1 p) (v.2 p)) μ_Γ)
    (hint₂ : Integrable (fun p ↦ (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ) :
    couplingBilinearForm μ_Γ b_B b_S u v + langmuirNonlinearTerm μ_Γ b_B b_S b_BS u v =
      ∫ p, langmuirCoupling b_B b_S b_BS (u.1 p) (u.2 p) *
        henryCoupling b_B b_S (v.1 p) (v.2 p) ∂μ_Γ := by
  rw [couplingBilinearForm_def, langmuirNonlinearTerm_def, ← integral_const_mul,
    ← integral_add hint₁ (hint₂.const_mul b_BS)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [henryCoupling_def, henryCoupling_def, langmuirCoupling_def]
  ring

/-- Semilinear discrete residual $F(u, v) = A^n(u, v) - f_{\mathrm{upw}}^n(v)
  + b_{BS} (u_B u_S, b_S v_S - b_B v_B)_{\Gamma^{h,n}}$ for the Langmuir model. -/
noncomputable def nonlinearResidual {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
      facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v -
    upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v +
    langmuirNonlinearTerm μ_Γ b_B b_S b_BS u v

theorem nonlinearResidual_def {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S b_BS k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h projOp u_prev u v =
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
          facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v -
        upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v +
        langmuirNonlinearTerm μ_Γ b_B b_S b_BS u v := rfl

@[simp]
theorem nonlinearResidual_zero_bBS {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S 0 k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h projOp u_prev u v =
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
          facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v -
        upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v := by
  simp [nonlinearResidual_def]

/-- Literal displayed formula for $DF(w, v)$ in Subsection 3.4 (with $+ b_B B_s^n(w_S, v_S)$ and
$+ B_{\mathrm{coup}}(u, v)$). -/
noncomputable def printedDF {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_B * bulkSlabForm μ_Q w_vel k_B w.1 v.1 + b_B * surfaceSlabForm μ_Γ n w_vel k_S w.2 v.2 +
    upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S w v +
    stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v +
    couplingBilinearForm μ_Γ b_B b_S u v +
    b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ

theorem printedDF_def {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S b_BS k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u w v =
      b_B * bulkSlabForm μ_Q w_vel k_B w.1 v.1 + b_B * surfaceSlabForm μ_Γ n w_vel k_S w.2 v.2 +
        upwindBilinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S w v +
        stabilizationForm facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v +
        couplingBilinearForm μ_Γ b_B b_S u v +
        b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ := rfl

/-- Repaired bilinear Fréchet linearization $DF_{\mathrm{rep}}(u; w, v)$ of `nonlinearResidual`
with $+ b_S B_s^n(w_S, v_S)$ and $+ B_{\mathrm{coup}}(w, v)$. -/
noncomputable def repairedDF {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
      facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v +
    b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ

theorem repairedDF_def {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    repairedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S b_BS k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u w v =
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
          facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v +
        b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ := rfl

/-- **Erratum 2a Counterexample (`B_coup(u, v)` in printed $DF$)**: in dimension $d = 2$ with
Section 4 coupling constants $b_B = b_S = b_{BS} = 1$, $k_B = 0.01$, $k_S = 1$,
$\gamma_B = \gamma_S = 0.05$, $h = 0.2$, $\Delta t = 0.25$ on nontrivial positive-mass bulk and
surface measures:
(1) `printedDF` at $u = (1, 0)$, $w = (0, 0)$, $v = (1, 0)$ is nonzero, so $w \mapsto DF(w, v)$ is
not linear in $w$;
(2) `printedDF` fails `HasDerivAt` of $\varepsilon \mapsto F(u + \varepsilon \cdot 0, v)$ at
$\varepsilon = 0$; and
(3) for the nonzero increment $w = (1, 0)$ at $u = (2, 0)$, `printedDF` differs from the
directional derivative of $\varepsilon \mapsto F(u + \varepsilon w, v)$ at $\varepsilon = 0$. -/
theorem erratum2a_printedDF_not_linear_and_not_deriv :
    ∃ (μ_Q μ_Γ : Measure (EuclidSpace 2 × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace 2)),
      0 < μ_Q.real Set.univ ∧ 0 < μ_Γ.real Set.univ ∧
      0 < μ_Ω0.real Set.univ ∧ 0 < μ_Γ0.real Set.univ ∧
      let n : EuclidSpace 2 × ℝ → EuclidSpace 2 := fun _ ↦ euclidVec2 0 1
      let w_vel : EuclidSpace 2 × ℝ → EuclidSpace 2 := fun _ ↦ 0
      let u₁ : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
      let u₂ : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (fun _ ↦ 2, fun _ ↦ 0)
      let w₁ : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
      let v : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (fun _ ↦ 1, fun _ ↦ 0)
      printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 1 1 1 0.01 1
          (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 n
          u₁ (0, 0) v ≠ 0 ∧
      ¬ HasDerivAt
          (fun ε : ℝ ↦ nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 1 1 1 0.01 1
            (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 n
            id (0, 0) (u₁ + ε • (0, 0)) v)
          (printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 1 1 1 0.01 1
            (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 n
            u₁ (0, 0) v) 0 ∧
      printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 1 1 1 0.01 1
          (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 n
          u₂ w₁ v ≠
        deriv (fun ε : ℝ ↦ nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 1 1 1 0.01 1
          (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 n
          id (0, 0) (u₂ + ε • w₁) v) 0 := by
  let xB := euclidVec2 0.5 0.8; let xS := euclidVec2 0.5 0.78
  let μ_Q := Measure.dirac (xB, (0 : ℝ)); let μ_Γ := Measure.dirac (xS, (0 : ℝ))
  let μ_Ω0 := Measure.dirac xB; let μ_Γ0 := Measure.dirac xS
  refine ⟨μ_Q, μ_Γ, μ_Ω0, μ_Γ0, by simp [μ_Q, measureReal_def], by simp [μ_Γ, measureReal_def],
    by simp [μ_Ω0, measureReal_def], by simp [μ_Γ0, measureReal_def], ?_⟩
  dsimp only
  have hp1 : printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 (fun _ ↦ euclidVec2 0 1) (fun _ ↦ 0) 0 1 1 1 0.01 1
      (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05
      (fun _ ↦ euclidVec2 0 1) (fun _ ↦ 1, fun _ ↦ 0) (0, 0) (fun _ ↦ 1, fun _ ↦ 0) = 1 := by
    simp [printedDF_def, couplingBilinearForm_def, henryCoupling_def, μ_Γ]
  refine ⟨by rw [hp1]; exact one_ne_zero, fun hd ↦ ?_, ?_⟩
  · rw [hp1] at hd
    have hconst : ∀ ε : ℝ,
        ((fun _ : EuclidSpace 2 × ℝ ↦ (1 : ℝ), fun _ : EuclidSpace 2 × ℝ ↦ (0 : ℝ)) +
          ε • ((0 : EuclidSpace 2 × ℝ → ℝ), (0 : EuclidSpace 2 × ℝ → ℝ))) =
        (fun _ ↦ 1, fun _ ↦ 0) := fun _ ↦ by ext p <;> simp
    simp_rw [hconst] at hd
    exact one_ne_zero (hd.unique (hasDerivAt_const 0 _))
  · have hp2 : printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 (fun _ ↦ euclidVec2 0 1) (fun _ ↦ 0) 0 1 1 1 0.01 1
        (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅) 0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05
        (fun _ ↦ euclidVec2 0 1) (fun _ ↦ 2, fun _ ↦ 0) (fun _ ↦ 1, fun _ ↦ 0)
        (fun _ ↦ 1, fun _ ↦ 0) = 3 := by
      have hsurf0 : surfaceSlabForm μ_Γ (fun _ ↦ euclidVec2 0 1) (fun _ ↦ 0) 1
          (fun _ ↦ 0) (fun _ ↦ 0) = 0 := surfaceSlabForm_zero_left _ _ _ _ _
      simp only [printedDF_def, bulkSlabForm_const_left, hsurf0, upwindBilinearForm_def,
        rightTimeTrace_const, stabilizationForm_def, directGhostPenaltyForm_def,
        Finset.sum_empty, normalGradStabilizationForm_empty,
        couplingBilinearForm_def, henryCoupling_def, μ_Γ, μ_Ω0, μ_Γ0, integral_dirac]
      norm_num
    have hres : (fun ε : ℝ ↦ nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 (fun _ ↦ euclidVec2 0 1)
        (fun _ ↦ 0) 0 1 1 1 0.01 1 (∅ : Finset Unit) (Set.Icc 0 0.25) (fun _ _ ↦ ∅)
        0.05 0.2 0.25 (fun _ ↦ 0) ∅ 0.05 (fun _ ↦ euclidVec2 0 1) id (0, 0)
        ((fun _ ↦ 2, fun _ ↦ 0) + ε • (fun _ ↦ 1, fun _ ↦ 0)) (fun _ ↦ 1, fun _ ↦ 0)) =
        fun ε : ℝ ↦ 4 + 2 * ε := by
      ext ε
      have hfst : ((fun _ : EuclidSpace 2 × ℝ ↦ (2 : ℝ)) + ε • fun _ ↦ (1 : ℝ)) =
          fun _ ↦ 2 + ε := by ext p; simp
      have hsnd : ((fun _ : EuclidSpace 2 × ℝ ↦ (0 : ℝ)) + ε • fun _ ↦ (0 : ℝ)) = 0 := by
        ext p; simp
      simp only [Prod.smul_mk, Prod.mk_add_mk, hfst, hsnd, nonlinearResidual_def,
        linearCoupledBilinearForm_def, bulkSlabForm_const_left, surfaceSlabForm_zero_left,
        upwindBilinearForm_def, rightTimeTrace_const, rightTimeTrace_zero,
        stabilizationForm_def, directGhostPenaltyForm_def, Finset.sum_empty,
        normalGradStabilizationForm_zero_left, couplingBilinearForm_def, henryCoupling_def,
        upwindLinearForm_def, leftTimeTrace_zero, id_eq, langmuirNonlinearTerm_def,
        Pi.zero_apply, μ_Γ, μ_Ω0, μ_Γ0, integral_dirac]
      ring
    have hder : deriv (fun ε : ℝ ↦ (4 : ℝ) + 2 * ε) 0 = 2 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 4).deriv.trans (by ring)
    rw [hp2, hres, hder]; norm_num

/-- **Erratum 2b Counterexample (`b_B B_s^n` coefficient mismatch in printed $DF$)**: for
$b_B = 2 \neq 1 = b_S$ on $[0, 1]$ in $d = 2$, even at $u = (0, 0)$ (where $B_{\mathrm{coup}}(u, v)
= 0$), `printedDF` equals $2$ whereas $\left.\frac{d}{d\varepsilon} F(\varepsilon w, v)
\right|_{\varepsilon=0} = 1$. -/
theorem erratum2b_printedDF_surface_coeff_mismatch :
    ∃ (μ_Q μ_Γ : Measure (EuclidSpace 2 × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace 2))
      (w v : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ)),
      0 < μ_Γ.real Set.univ ∧
      let n : EuclidSpace 2 × ℝ → EuclidSpace 2 := fun _ ↦ euclidVec2 1 0
      let w_vel : EuclidSpace 2 × ℝ → EuclidSpace 2 := fun _ ↦ 0
      couplingBilinearForm μ_Γ 2 1 (0, 0) v = 0 ∧
      printedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 2 1 1 0.01 1
          (∅ : Finset Unit) (Set.Icc 0 1) (fun _ _ ↦ ∅) 0.05 0.2 1 (fun _ ↦ 0) ∅ 0.05 n
          (0, 0) w v ≠
        deriv (fun ε : ℝ ↦ nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel 0 2 1 1 0.01 1
          (∅ : Finset Unit) (Set.Icc 0 1) (fun _ _ ↦ ∅) 0.05 0.2 1 (fun _ ↦ 0) ∅ 0.05 n
          id (0, 0) ((0, 0) + ε • w) v) 0 := by
  let x₀ := euclidVec2 1 0; let ν := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ_Γ := (Measure.dirac x₀).prod ν
  let w : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (0, fun p ↦ p.2)
  let v : (EuclidSpace 2 × ℝ → ℝ) × (EuclidSpace 2 × ℝ → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 1)
  have hIcc1 : ∫ _ : ℝ in Set.Icc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const]; norm_num
  have hmass : ∫ _ : EuclidSpace 2 × ℝ, (1 : ℝ) ∂μ_Γ = 1 := by
    rw [integral_prod _ (integrable_const 1)]; simp [ν, hIcc1]
  have hsurf : ∀ c : ℝ, surfaceSlabForm μ_Γ (fun _ ↦ euclidVec2 1 0) (fun _ ↦ 0) 1
      (fun p ↦ c * p.2) (fun _ ↦ 1) = c := fun c ↦ by
    have hat_w : ∀ t : ℝ, atTime (fun p : EuclidSpace 2 × ℝ ↦ c * p.2) t = fun _ ↦ c * t :=
      fun _ ↦ rfl
    have hat_v : ∀ t : ℝ, atTime (fun _ : EuclidSpace 2 × ℝ ↦ (1 : ℝ)) t = fun _ ↦ 1 :=
      fun _ ↦ rfl
    have hat_0 : ∀ t : ℝ,
        atTime (fun _ : EuclidSpace 2 × ℝ ↦ (0 : EuclidSpace 2)) t = 0 := fun _ ↦ rfl
    have htp : ∀ p : EuclidSpace 2 × ℝ, timePartial (fun q ↦ c * q.2) p = c := fun p ↦
      HasDerivAt.timePartial_eq (((hasDerivAt_id p.2).const_mul c).congr_deriv (mul_one c))
    have hcongr : surfaceSlabForm μ_Γ (fun _ ↦ euclidVec2 1 0) (fun _ ↦ 0) 1
        (fun p ↦ c * p.2) (fun _ ↦ 1) = ∫ _ : EuclidSpace 2 × ℝ, c * (1 : ℝ) ∂μ_Γ := by
      rw [surfaceSlabForm_def]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [htp p, hat_w, hat_v, hat_0])
    rw [hcongr, integral_const_mul, hmass, mul_one]
  refine ⟨μ_Γ, μ_Γ, Measure.dirac x₀, Measure.dirac x₀, w, v, ?_, ?_⟩
  · have hi := integral_const (μ := μ_Γ) (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at hi; rw [← hi, hmass]; exact zero_lt_one
  · dsimp only
    refine ⟨couplingBilinearForm_zero_left μ_Γ 2 1 v, ?_⟩
    have htr0 : ∀ c : ℝ, rightTimeTrace (fun p : EuclidSpace 2 × ℝ ↦ c * p.2) 0 = 0 := fun c ↦ by
      ext x
      simpa using rightTimeTrace_eq_of_continuousOn_Icc zero_lt_one (x := x)
        (u := fun p ↦ c * p.2) (continuous_const.mul continuous_id).continuousOn
    have hsurf1 : surfaceSlabForm μ_Γ (fun _ ↦ euclidVec2 1 0) (fun _ ↦ 0) 1
        (fun p ↦ p.2) (fun _ ↦ 1) = 1 := by simpa using hsurf 1
    have hp : printedDF μ_Γ μ_Γ (Measure.dirac x₀) (Measure.dirac x₀)
        (fun _ ↦ euclidVec2 1 0) (fun _ ↦ 0) 0 2 1 1 0.01 1
        (∅ : Finset Unit) (Set.Icc 0 1) (fun _ _ ↦ ∅) 0.05 0.2 1 (fun _ ↦ 0) ∅ 0.05
        (fun _ ↦ euclidVec2 1 0) (0, 0) w v = 2 := by
      have htrw : rightTimeTrace w.2 0 = 0 := by simpa [w] using htr0 1
      simp only [printedDF_def, w, v, bulkSlabForm_zero_left, hsurf1,
        upwindBilinearForm_def, rightTimeTrace_zero, htrw, Pi.zero_apply, zero_mul, integral_zero,
        stabilizationForm_def, directGhostPenaltyForm_def, Finset.sum_empty,
        normalGradStabilizationForm_empty, couplingBilinearForm_zero_left]
      norm_num
    have hres : (fun ε : ℝ ↦ nonlinearResidual μ_Γ μ_Γ (Measure.dirac x₀) (Measure.dirac x₀)
        (fun _ ↦ euclidVec2 1 0) (fun _ ↦ 0) 0 2 1 1 0.01 1
        (∅ : Finset Unit) (Set.Icc 0 1) (fun _ _ ↦ ∅) 0.05 0.2 1 (fun _ ↦ 0) ∅ 0.05
        (fun _ ↦ euclidVec2 1 0) id (0, 0) ((0, 0) + ε • w) v) = fun ε : ℝ ↦ ε := by
      ext ε
      have h0w : ((0 : EuclidSpace 2 × ℝ → ℝ), (0 : EuclidSpace 2 × ℝ → ℝ)) + ε • w =
          (0, fun p ↦ ε * p.2) := by ext p <;> simp [w]
      have htrε : rightTimeTrace (fun p : EuclidSpace 2 × ℝ ↦ ε * p.2) 0 = 0 := htr0 ε
      have hhc : henryCoupling 2 1 (1 / 2) 1 = 0 := by norm_num [henryCoupling_def]
      have hdiff0 : (1 : ℝ) * 1 - 2 * (1 / 2) = 0 := by norm_num
      simp only [h0w, v, nonlinearResidual_def, linearCoupledBilinearForm_def,
        bulkSlabForm_zero_left, hsurf ε, upwindBilinearForm_def, rightTimeTrace_zero, htrε,
        Pi.zero_apply, zero_mul, integral_zero, stabilizationForm_def, directGhostPenaltyForm_def,
        Finset.sum_empty, normalGradStabilizationForm_empty, couplingBilinearForm_def, hhc,
        mul_zero, upwindLinearForm_def, leftTimeTrace_zero, id_eq, langmuirNonlinearTerm_def,
        hdiff0]
      ring
    rw [hp, hres, deriv_id'']; norm_num

/-- **Exact directional derivative of `langmuirNonlinearTerm`**: under integrability of the three
degree-$0, 1, 2$ pointwise Langmuir products, $\varepsilon \mapsto
\mathrm{langmuirNonlinearTerm}\;(u + \varepsilon w, v)$ has derivative at $\varepsilon = 0$ equal
to $b_{BS} \int (w_B u_S + u_B w_S)(b_S v_S - b_B v_B)\,d\mu_\Gamma$. -/
theorem hasDerivAt_langmuirNonlinearTerm {d : ℕ} (μ_Γ : Measure (EuclidSpace d × ℝ))
    (b_B b_S b_BS : ℝ) {u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (hint₀ : Integrable (fun p ↦ (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₁ : Integrable
      (fun p ↦ (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₂ : Integrable (fun p ↦ (w.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ) :
    HasDerivAt (fun ε : ℝ ↦ langmuirNonlinearTerm μ_Γ b_B b_S b_BS (u + ε • w) v)
      (b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ) 0 := by
  let f₀ : EuclidSpace d × ℝ → ℝ := fun p ↦ (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p)
  let f₁ : EuclidSpace d × ℝ → ℝ :=
    fun p ↦ (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)
  let f₂ : EuclidSpace d × ℝ → ℝ := fun p ↦ (w.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)
  let I₀ := ∫ p, f₀ p ∂μ_Γ
  let I₁ := ∫ p, f₁ p ∂μ_Γ
  let I₂ := ∫ p, f₂ p ∂μ_Γ
  have hpoly : (fun ε : ℝ ↦ langmuirNonlinearTerm μ_Γ b_B b_S b_BS (u + ε • w) v) =
      fun ε : ℝ ↦ b_BS * (I₀ + ε * I₁ + ε ^ 2 * I₂) := by
    ext ε
    rw [langmuirNonlinearTerm_def]
    congr 1
    have hpt : (fun p ↦ ((u + ε • w).1 p * (u + ε • w).2 p) * (b_S * v.2 p - b_B * v.1 p)) =
        fun p ↦ (f₀ p + ε * f₁ p) + ε ^ 2 * f₂ p := by
      ext p; simp only [f₀, f₁, f₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hi01 : Integrable (fun p ↦ f₀ p + ε * f₁ p) μ_Γ := hint₀.add (hint₁.const_mul ε)
    rw [hpt, integral_add hi01 (hint₂.const_mul (ε ^ 2)),
      integral_add hint₀ (hint₁.const_mul ε), integral_const_mul, integral_const_mul]
  rw [hpoly]
  have hd₁ : HasDerivAt (fun ε : ℝ ↦ I₀ + ε * I₁) I₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add I₀
  have hd₂ : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * I₂) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const I₂
  simpa using (hd₁.add hd₂).const_mul b_BS

/-- **Sharp repaired Fréchet directional derivative theorem (bilinear-operator form)**: for any
bilinear linear-part form `A_lin`, upwind functional `f_upw`, and integrable Langmuir products, the
repaired linearization `(w, v) ↦ A_lin w v + b_BS * ∫ (w_B u_S + u_B w_S)(b_S v_S - b_B v_B)` is
linear in both `w` and `v` and equals the exact directional derivative at `ε = 0` of
`ε ↦ A_lin (u + ε • w) v - f_upw v + langmuirNonlinearTerm μ_Γ b_B b_S b_BS (u + ε • w) v`. -/
theorem hasDerivAt_bilinear_add_langmuirNonlinearTerm {d : ℕ}
    (A_lin : ((EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) →ₗ[ℝ]
      ((EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) →ₗ[ℝ] ℝ)
    (f_upw : ((EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) →ₗ[ℝ] ℝ)
    (μ_Γ : Measure (EuclidSpace d × ℝ)) (b_B b_S b_BS : ℝ)
    {u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (hint₀ : Integrable (fun p ↦ (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₁ : Integrable
      (fun p ↦ (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₂ : Integrable (fun p ↦ (w.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ) :
    HasDerivAt
      (fun ε : ℝ ↦ A_lin (u + ε • w) v - f_upw v +
        langmuirNonlinearTerm μ_Γ b_B b_S b_BS (u + ε • w) v)
      (A_lin w v +
        b_BS * ∫ p, (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p) ∂μ_Γ) 0 := by
  have hlin : (fun ε : ℝ ↦ A_lin (u + ε • w) v - f_upw v) =
      fun ε : ℝ ↦ (A_lin u v - f_upw v) + ε * A_lin w v := by
    ext ε; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hd_lin : HasDerivAt (fun ε : ℝ ↦ A_lin (u + ε • w) v - f_upw v) (A_lin w v) 0 := by
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A_lin w v)).const_add (A_lin u v - f_upw v)
  exact hd_lin.add (hasDerivAt_langmuirNonlinearTerm μ_Γ b_B b_S b_BS hint₀ hint₁ hint₂)

/-- **Sharp repaired Fréchet directional derivative theorem for `nonlinearResidual` and
`repairedDF`**: when `linearCoupledBilinearForm` is affine along `ε ↦ u + ε • w` and the Langmuir
products are integrable on `μ_Γ`, `repairedDF` is the exact directional derivative of
`nonlinearResidual` at `ε = 0`. -/
theorem hasDerivAt_nonlinearResidual_repairedDF {d : ℕ} {ι : Type*}
    (μ_Q μ_Γ : Measure (EuclidSpace d × ℝ)) (μ_Ω0 μ_Γ0 : Measure (EuclidSpace d))
    (n w_vel : EuclidSpace d × ℝ → EuclidSpace d) (t_prev b_B b_S b_BS k_B k_S : ℝ)
    (facetSet : Finset ι) (In : Set ℝ) (patchSlice : ι → ℝ → Set (EuclidSpace d)) (γ_B h dt : ℝ)
    (jumpOp : ι → ((EuclidSpace d × ℝ → ℝ) →ₗ[ℝ] (EuclidSpace d × ℝ → ℝ)))
    (isoActiveSurfReg : Set (EuclidSpace d × ℝ)) (γ_S : ℝ)
    (n_h : EuclidSpace d × ℝ → EuclidSpace d)
    (projOp : (EuclidSpace d → ℝ) → (EuclidSpace d → ℝ))
    (u_prev : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ))
    {u w v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)}
    (haff : ∀ ε : ℝ,
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
          facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h (u + ε • w) v =
        linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
            facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v +
          ε * linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
            facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v)
    (hint₀ : Integrable (fun p ↦ (u.1 p * u.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₁ : Integrable
      (fun p ↦ (w.1 p * u.2 p + u.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ)
    (hint₂ : Integrable (fun p ↦ (w.1 p * w.2 p) * (b_S * v.2 p - b_B * v.1 p)) μ_Γ) :
    HasDerivAt
      (fun ε : ℝ ↦ nonlinearResidual μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S b_BS k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h projOp u_prev (u + ε • w) v)
      (repairedDF μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S b_BS k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u w v) 0 := by
  let A_u := linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
    facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h u v
  let A_w := linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
    facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h w v
  let f_v := upwindLinearForm μ_Ω0 μ_Γ0 t_prev b_B b_S projOp u_prev v
  have hlin : (fun ε : ℝ ↦
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h (u + ε • w) v - f_v) =
      fun ε : ℝ ↦ (A_u - f_v) + ε * A_w := by ext ε; rw [haff ε]; ring
  have hd_lin : HasDerivAt (fun ε : ℝ ↦
      linearCoupledBilinearForm μ_Q μ_Γ μ_Ω0 μ_Γ0 n w_vel t_prev b_B b_S k_B k_S
        facetSet In patchSlice γ_B h dt jumpOp isoActiveSurfReg γ_S n_h (u + ε • w) v - f_v)
      A_w 0 := by
    rw [hlin]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A_w).const_add (A_u - f_v)
  rw [repairedDF_def]
  exact hd_lin.add (hasDerivAt_langmuirNonlinearTerm μ_Γ b_B b_S b_BS hint₀ hint₁ hint₂)

/-- Galerkin Jacobian matrix $(\mathcal{D}F)_{ij} = \mathrm{DF}(\varphi_j, \varphi_i)$ associated
with a finite basis `basis : Module.Basis (Fin m) ℝ W_h` of a discrete subspace `W_h`. -/
noncomputable def galerkinMatrix {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (DF : E → E → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ DF (basis j : E) (basis i : E)

theorem galerkinMatrix_def {E : Type*} [AddCommGroup E] [Module ℝ E] {W_h : Submodule ℝ E} {m : ℕ}
    (basis : Module.Basis (Fin m) ℝ W_h) (DF : E → E → ℝ) :
    galerkinMatrix basis DF = Matrix.of fun i j ↦ DF (basis j : E) (basis i : E) := rfl

@[simp, grind =]
theorem galerkinMatrix_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {W_h : Submodule ℝ E}
    {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (DF : E → E → ℝ) (i j : Fin m) :
    galerkinMatrix basis DF i j = DF (basis j : E) (basis i : E) := rfl

/-- Galerkin residual vector $\mathcal{F}_i = F(u, \varphi_i)$ associated with `basis`. -/
noncomputable def galerkinVector {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (F_u : E → ℝ) :
    Fin m → ℝ :=
  fun i ↦ F_u (basis i : E)

theorem galerkinVector_def {E : Type*} [AddCommGroup E] [Module ℝ E] {W_h : Submodule ℝ E} {m : ℕ}
    (basis : Module.Basis (Fin m) ℝ W_h) (F_u : E → ℝ) :
    galerkinVector basis F_u = fun i ↦ F_u (basis i : E) := rfl

@[simp, grind =]
theorem galerkinVector_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {W_h : Submodule ℝ E}
    {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (F_u : E → ℝ) (i : Fin m) :
    galerkinVector basis F_u i = F_u (basis i : E) := rfl

/-- Coordinate vector $w = (\mathcal{D}F)^{-1} \mathcal{F}$ of the Newton increment. -/
noncomputable def newtonIncrementCoords {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ)
    (F_vec : Fin m → ℝ) : Fin m → ℝ :=
  J⁻¹ *ᵥ F_vec

theorem newtonIncrementCoords_def {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (F_vec : Fin m → ℝ) :
    newtonIncrementCoords J F_vec = J⁻¹ *ᵥ F_vec := rfl

/-- Coordinate vector $u_{\mathrm{new}} = u - (\mathcal{D}F)^{-1} \mathcal{F}$ of one Newton update
step. -/
noncomputable def newtonStepCoords {m : ℕ} (u_vec : Fin m → ℝ) (J : Matrix (Fin m) (Fin m) ℝ)
    (F_vec : Fin m → ℝ) : Fin m → ℝ :=
  u_vec - newtonIncrementCoords J F_vec

theorem newtonStepCoords_def {m : ℕ} (u_vec : Fin m → ℝ) (J : Matrix (Fin m) (Fin m) ℝ)
    (F_vec : Fin m → ℝ) :
    newtonStepCoords u_vec J F_vec = u_vec - newtonIncrementCoords J F_vec := rfl

/-- Stopping criterion $\|w\|_{\ell^2} < 10^{-9}$ for the discrete Newton increment vector
`w : Fin m → ℝ`. -/
noncomputable def IsNewtonBelowTol {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ‖WithLp.toLp 2 w‖ < (10 : ℝ) ^ (-9 : ℤ)

theorem isNewtonBelowTol_def {m : ℕ} (w : Fin m → ℝ) :
    IsNewtonBelowTol w = (‖WithLp.toLp 2 w‖ < (10 : ℝ) ^ (-9 : ℤ)) := rfl

@[simp, grind =]
theorem isNewtonBelowTol_iff {m : ℕ} {w : Fin m → ℝ} :
    IsNewtonBelowTol w ↔ ‖WithLp.toLp 2 w‖ < (10 : ℝ) ^ (-9 : ℤ) := Iff.rfl

theorem isNewtonBelowTol_zero (m : ℕ) : IsNewtonBelowTol (0 : Fin m → ℝ) := by
  rw [isNewtonBelowTol_iff, WithLp.toLp_zero, norm_zero]; positivity

theorem not_isNewtonBelowTol_const_one (m : ℕ) :
    ¬ IsNewtonBelowTol (fun _ : Fin (m + 1) ↦ (1 : ℝ)) := by
  have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ (1 : ℝ))) 0
  rw [isNewtonBelowTol_iff]; simp at h1; linarith [show (10 : ℝ) ^ (-9 : ℤ) < 1 by norm_num]

private lemma coe_eq_sum_equivFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (w : W_h) :
    w.1 = ∑ j : Fin m, basis.equivFun w j • (basis j : E) := by
  have h := congrArg Subtype.val (basis.sum_equivFun w).symm
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using h

private lemma galerkinMatrix_mulVec_equivFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h)
    (DF : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w : W_h) (i : Fin m) :
    (galerkinMatrix basis (fun x y ↦ DF x y) *ᵥ basis.equivFun w) i = DF w.1 (basis i : E) := by
  conv_rhs => rw [coe_eq_sum_equivFun basis w, map_sum]
  simp only [Matrix.mulVec, dotProduct, galerkinMatrix_apply, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

private lemma forall_mem_eq_iff_forall_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h) (ℓ₁ ℓ₂ : E →ₗ[ℝ] ℝ) :
    (∀ v ∈ W_h, ℓ₁ v = ℓ₂ v) ↔ ∀ i : Fin m, ℓ₁ (basis i : E) = ℓ₂ (basis i : E) := by
  refine ⟨fun h i ↦ h (basis i : E) (basis i).2, fun h v hv ↦ ?_⟩
  rw [show v = (⟨v, hv⟩ : W_h).1 from rfl, coe_eq_sum_equivFun basis ⟨v, hv⟩, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [h i]

/-- **Galerkin matrix-to-variational equivalence**: when
$J = \mathrm{galerkinMatrix}\;\mathrm{basis}\;\mathrm{DF}$ is nonsingular (`IsUnit J.det`),
`basis.equivFun.symm (newtonIncrementCoords J F_vec)` is the unique discrete increment $w \in W_h$
satisfying $\mathrm{DF}(w, v) = F(u, v)$ for all $v \in W_h$. -/
theorem existsUnique_galerkin_increment_eq_inv_mulVec {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h)
    (DF : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (F_u : E →ₗ[ℝ] ℝ)
    (hJ : IsUnit (galerkinMatrix basis (fun x y ↦ DF x y)).det) :
    let J := galerkinMatrix basis (fun x y ↦ DF x y)
    let F_vec := galerkinVector basis F_u
    let w_sol : W_h := basis.equivFun.symm (newtonIncrementCoords J F_vec)
    (∀ v ∈ W_h, DF w_sol.1 v = F_u v) ∧
      ∀ w : W_h, (∀ v ∈ W_h, DF w.1 v = F_u v) → w = w_sol := by
  intro J F_vec w_sol
  have hchar : ∀ w : W_h, (∀ v ∈ W_h, DF w.1 v = F_u v) ↔ J *ᵥ basis.equivFun w = F_vec := by
    intro w; rw [forall_mem_eq_iff_forall_basis basis (DF w.1) F_u, funext_iff]
    exact forall_congr' fun i ↦ by rw [← galerkinMatrix_mulVec_equivFun basis DF w i]; rfl
  have hw0 : basis.equivFun w_sol = _ := basis.equivFun.apply_symm_apply _
  refine ⟨(hchar w_sol).mpr ?_, fun w hw ↦ basis.equivFun.injective ?_⟩
  · rw [hw0, newtonIncrementCoords_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ,
      Matrix.one_mulVec]
  · rw [hw0, newtonIncrementCoords_def, ← (hchar w).mp hw, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec]

/-- **Newton root characterization**: when the Galerkin Jacobian `J` is nonsingular
(`IsUnit J.det`), the Newton increment `newtonIncrementCoords J (galerkinVector basis F_u)`
vanishes if and only if `F_u` vanishes on all of `W_h`. -/
theorem newtonIncrementCoords_eq_zero_iff_forall_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h)
    {J : Matrix (Fin m) (Fin m) ℝ} (F_u : E →ₗ[ℝ] ℝ) (hJ : IsUnit J.det) :
    newtonIncrementCoords J (galerkinVector basis F_u) = 0 ↔ ∀ v ∈ W_h, F_u v = 0 := by
  have hvec : newtonIncrementCoords J (galerkinVector basis F_u) = 0 ↔
      galerkinVector basis F_u = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [newtonIncrementCoords_def, h]⟩
    simpa [newtonIncrementCoords_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ] using
      congrArg (J *ᵥ ·) h
  rw [hvec, funext_iff]; simpa using (forall_mem_eq_iff_forall_basis basis F_u 0).symm

theorem isNewtonBelowTol_newtonIncrementCoords_of_forall_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h)
    {J : Matrix (Fin m) (Fin m) ℝ} (F_u : E →ₗ[ℝ] ℝ) (hJ : IsUnit J.det)
    (hF : ∀ v ∈ W_h, F_u v = 0) :
    IsNewtonBelowTol (newtonIncrementCoords J (galerkinVector basis F_u)) := by
  rw [(newtonIncrementCoords_eq_zero_iff_forall_zero basis F_u hJ).mpr hF]
  exact isNewtonBelowTol_zero m

/-- **Exact 1-step convergence of the Galerkin Newton method in the linear Henry case
($b_{BS} = 0$)**: when $F(u, v) = \mathrm{DF}(u, v) - f_{\mathrm{upw}}(v)$ and
$J = \mathrm{galerkinMatrix}\;\mathrm{basis}\;\mathrm{DF}$ is nonsingular, a single Newton step
from any initial guess $u_0 \in W_h$ produces the exact discrete solution $u_1 \in W_h$ satisfying
$\mathrm{DF}(u_1, v) = f_{\mathrm{upw}}(v)$ for all $v \in W_h$ (independent of $u_0$). -/
theorem newtonStepCoords_solves_linear_in_one_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W_h : Submodule ℝ E} {m : ℕ} (basis : Module.Basis (Fin m) ℝ W_h)
    (DF : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f_upw : E →ₗ[ℝ] ℝ) (u₀ : W_h)
    (hJ : IsUnit (galerkinMatrix basis (fun x y ↦ DF x y)).det) :
    let J := galerkinMatrix basis (fun x y ↦ DF x y)
    let F_vec := galerkinVector basis (DF u₀.1 - f_upw)
    let u₁_vec := newtonStepCoords (basis.equivFun u₀) J F_vec
    let u₁ : W_h := basis.equivFun.symm u₁_vec
    u₁_vec = J⁻¹ *ᵥ galerkinVector basis f_upw ∧ ∀ v ∈ W_h, DF u₁.1 v = f_upw v := by
  intro J F_vec u₁_vec u₁
  have hF : F_vec = J *ᵥ basis.equivFun u₀ - galerkinVector basis f_upw := by
    ext i; simp [F_vec, J, ← galerkinMatrix_mulVec_equivFun basis DF u₀ i]
  have hu₁ : u₁_vec = J⁻¹ *ᵥ galerkinVector basis f_upw := by
    simp only [u₁_vec, newtonStepCoords_def, newtonIncrementCoords_def, hF, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec, sub_sub_cancel]
  refine ⟨hu₁, (forall_mem_eq_iff_forall_basis basis (DF u₁.1) f_upw).mpr fun i ↦ ?_⟩
  rw [← galerkinMatrix_mulVec_equivFun basis DF u₁ i, ← galerkinVector_apply basis f_upw i]
  refine congrFun ?_ i
  rw [show basis.equivFun u₁ = u₁_vec from basis.equivFun.apply_symm_apply _, hu₁,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
end NonlinearAndNewton
end Papers.arxiv_2401_07807
end
