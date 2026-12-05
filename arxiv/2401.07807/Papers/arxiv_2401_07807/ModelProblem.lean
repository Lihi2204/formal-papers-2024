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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2401_07807.SurfaceCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Strong-Form Coupled Surface-Bulk Model Problem and Continuous Slab Variational Consistency

Strong-form coupled surface-bulk convection-diffusion equations with Henry and Langmuir
adsorption-desorption coupling, manufactured-source strong problems, equilibrium solutions,
continuous space-time slab variational residuals, counterexamples to strong-to-weak consistency
under the interior-outward normal convention, and unconditional strong-to-weak consistency and
mass conservation under the bulk-outward interface normal.

## Main declarations

- **Strong-form and manufactured coupled problems**:
  `Papers.arxiv_2401_07807.IsStrongCoupledSolution`,
  `Papers.arxiv_2401_07807.IsManufacturedCoupledSolution`,
  `Papers.arxiv_2401_07807.isManufacturedCoupledSolution_zero_iff`,
  `Papers.arxiv_2401_07807.isStrongCoupledSolution_const`,
  `Papers.arxiv_2401_07807.isStrongCoupledSolution_const_of_rigidRotation`.
- **Continuous space-time slab variational residual**:
  `Papers.arxiv_2401_07807.continuousSlabResidual`,
  `Papers.arxiv_2401_07807.continuousSlabResidual_zero_right`,
  `Papers.arxiv_2401_07807.continuousSlabResidual_zero_left`,
  `Papers.arxiv_2401_07807.continuousSlabResidual_neg_normal`.
- **Interface normal orientation counterexamples**:
  `Papers.arxiv_2401_07807.erratum1_planar_annulus_counterexample` (smooth 2D annular bulk
  with strictly interior circular interface) and
  `Papers.arxiv_2401_07807.erratum1_interval_polygonal_counterexample` (1D connected
  polygonal interval with interior hole).
- **Repaired strong-to-weak consistency and total mass conservation**:
  `Papers.arxiv_2401_07807.continuousSlabResidual_eq_zero_of_bulkOutward`,
  `Papers.arxiv_2401_07807.deriv_totalMass_eq_zero_of_bulkOutward`, and
  `Papers.arxiv_2401_07807.deriv_totalMass_eq_two_mul_coupling_of_interiorOutward`.

## Source correspondence

References to Fabian Heimann, *A Higher Order Unfitted Space-Time Finite Element Method for Coupled
Surface-Bulk problems*, arXiv:2401.07807v1:
- Section 2 (`\label{sec:model_prob}`, lines 145–155):
  `IsStrongCoupledSolution`, `IsManufacturedCoupledSolution`, `isStrongCoupledSolution_const`,
  `isStrongCoupledSolution_const_of_rigidRotation`.
- Sections 3.3–3.4 (lines 248–264, 276–279):
  `continuousSlabResidual`, `continuousSlabResidual_eq_zero_of_bulkOutward`,
  `deriv_totalMass_eq_zero_of_bulkOutward`.

## Formalization Notes

- **Interface normal orientation discrepancy (Section 2, line 140 & `\label{strongformproblem}`,
  line 149 vs. Sections 3.3–3.4, lines 248, 263, 279, arXiv:2401.07807v1)**:
  Section 2 (line 140) defines $\vec{n}$ on $\Gamma(t) = \partial \Omega_2(t)$ as the
  outward-pointing unit normal to the interior domain $\Omega_2(t)$, while the surrounding bulk
  domain is $\Omega(t) = \Omega_1(t)$ ($Q = \{\phi < 0\}$ in Equation (6)). Relative to
  $\Omega(t)$, the outward unit normal along $\Gamma(t)$ is $-\vec{n}_{\Omega_2}$, reversing the
  boundary sign in spatial integration by parts of $-k_B \Delta u_B$. Under the $\Omega_2$-outward
  convention, non-equilibrium smooth solutions of `\label{strongformproblem}` fail weak residual
  vanishing $F(u, v) = 0$ (Section 3.4, line 279) and total mass conservation
  (`erratum1_planar_annulus_counterexample`, `erratum1_interval_polygonal_counterexample`,
  `deriv_totalMass_eq_two_mul_coupling_of_interiorOutward`). Orienting the interface normal in
  `\label{strongformproblem}` outward from the bulk domain $\Omega(t)$ (equivalently replacing
  $-k_B \nabla u_B \cdot \vec{n}_{\Omega_2}$ by $k_B \nabla u_B \cdot \vec{n}_{\Omega_2}$) restores
  both strong-to-weak consistency (`continuousSlabResidual_eq_zero_of_bulkOutward`) and exact total
  mass conservation (`deriv_totalMass_eq_zero_of_bulkOutward`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07807

open InnerProductSpace Matrix MeasureTheory

/-! ### Strong-Form and Manufactured Coupled Surface-Bulk Problems -/

/-- Strong-form coupled surface-bulk convection-diffusion problem on a moving bulk domain
$\Omega(t)$ and moving interface $\Gamma(t) = \partial \Omega_2(t)$ inside a fixed background
domain $\tilde{\Omega}$ over $[0, T]$. -/
def IsStrongCoupledSolution {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ) (u_B u_S : EuclidSpace d × ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = 0) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde, normalFlux k_B n_outer u_B (x, t) = 0) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
    normalFlux k_B n_iface u_B (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
    surfaceConvDiffOp n_iface w k_S u_S (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
  (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
  (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x)

/-- Definitional unfolding of `IsStrongCoupledSolution`. -/
theorem isStrongCoupledSolution_def {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ) (u_B u_S : EuclidSpace d × ℝ → ℝ) :
    IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S =
    ((∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde, normalFlux k_B n_outer u_B (x, t) = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        normalFlux k_B n_iface u_B (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        surfaceConvDiffOp n_iface w k_S u_S (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
      (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x)) := rfl

@[simp, grind =]
theorem isStrongCoupledSolution_iff {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ) (u_B u_S : EuclidSpace d × ℝ → ℝ) :
    IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S ↔
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde, normalFlux k_B n_outer u_B (x, t) = 0) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        normalFlux k_B n_iface u_B (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        surfaceConvDiffOp n_iface w k_S u_S (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
      (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x) := Iff.rfl

/-- Bulk convection-diffusion PDE satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.bulk_pde {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {x : EuclidSpace d} (hx : x ∈ Ω t) :
    bulkConvDiffOp w k_B u_B (x, t) = 0 := h.1 t ht x hx

/-- Homogeneous outer Neumann boundary condition satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.outer_neumann {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {x : EuclidSpace d}
    (hx : x ∈ frontier Ωtilde) : normalFlux k_B n_outer u_B (x, t) = 0 := h.2.1 t ht x hx

/-- Interface normal-flux coupling boundary condition satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.iface_flux {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {x : EuclidSpace d}
    (hx : x ∈ surfaceSlice Ω₂ t) :
    normalFlux k_B n_iface u_B (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) := h.2.2.1 t ht x hx

/-- Surface convection-diffusion PDE satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.surface_pde {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {x : EuclidSpace d}
    (hx : x ∈ surfaceSlice Ω₂ t) :
    surfaceConvDiffOp n_iface w k_S u_S (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) := h.2.2.2.1 t ht x hx

/-- Initial bulk condition satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.bulk_init {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {x : EuclidSpace d} (hx : x ∈ Ω 0) :
    u_B (x, 0) = u_B0 x := h.2.2.2.2.1 x hx

/-- Initial surface condition satisfied by a strong coupled solution. -/
theorem IsStrongCoupledSolution.surface_init {d : ℕ} {Ωtilde : Set (EuclidSpace d)}
    {Ω Ω₂ : ℝ → Set (EuclidSpace d)} {T k_B k_S b_B b_S b_BS : ℝ}
    {w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d} {u_B0 u_S0 : EuclidSpace d → ℝ}
    {u_B u_S : EuclidSpace d × ℝ → ℝ}
    (h : IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S) {x : EuclidSpace d} (hx : x ∈ surfaceSlice Ω₂ 0) :
    u_S (x, 0) = u_S0 x := h.2.2.2.2.2 x hx

/-- Strong-form coupled surface-bulk problem with inhomogeneous manufactured bulk, outer-boundary,
and surface source terms $(f_B, g_{\mathrm{outer}}, f_S)$. -/
def IsManufacturedCoupledSolution {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ)
    (u_B u_S f_B g_outer f_S : EuclidSpace d × ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = f_B (x, t)) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde,
    normalFlux k_B n_outer u_B (x, t) = g_outer (x, t)) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
    normalFlux k_B n_iface u_B (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
  (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
    surfaceConvDiffOp n_iface w k_S u_S (x, t) =
      langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) + f_S (x, t)) ∧
  (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
  (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x)

/-- Definitional unfolding of `IsManufacturedCoupledSolution`. -/
theorem isManufacturedCoupledSolution_def {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ)
    (u_B u_S f_B g_outer f_S : EuclidSpace d × ℝ → ℝ) :
    IsManufacturedCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S f_B g_outer f_S =
    ((∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = f_B (x, t)) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde,
        normalFlux k_B n_outer u_B (x, t) = g_outer (x, t)) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        normalFlux k_B n_iface u_B (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        surfaceConvDiffOp n_iface w k_S u_S (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) + f_S (x, t)) ∧
      (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
      (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x)) := rfl

@[simp, grind =]
theorem isManufacturedCoupledSolution_iff {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ)
    (u_B u_S f_B g_outer f_S : EuclidSpace d × ℝ → ℝ) :
    IsManufacturedCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S f_B g_outer f_S ↔
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Ω t, bulkConvDiffOp w k_B u_B (x, t) = f_B (x, t)) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ frontier Ωtilde,
        normalFlux k_B n_outer u_B (x, t) = g_outer (x, t)) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        normalFlux k_B n_iface u_B (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t))) ∧
      (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
        surfaceConvDiffOp n_iface w k_S u_S (x, t) =
          langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) + f_S (x, t)) ∧
      (∀ x ∈ Ω 0, u_B (x, 0) = u_B0 x) ∧
      (∀ x ∈ surfaceSlice Ω₂ 0, u_S (x, 0) = u_S0 x) := Iff.rfl

/-- With vanishing manufactured sources $(f_B, g_{\mathrm{outer}}, f_S) = (0, 0, 0)$, the
manufactured coupled problem coincides with `IsStrongCoupledSolution`. -/
@[grind =]
theorem isManufacturedCoupledSolution_zero_iff {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    (u_B0 u_S0 : EuclidSpace d → ℝ) (u_B u_S : EuclidSpace d × ℝ → ℝ) :
    IsManufacturedCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S 0 0 0 ↔
    IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      u_B0 u_S0 u_B u_S := by
  simp [isManufacturedCoupledSolution_iff, isStrongCoupledSolution_iff]

/-- Any spatially and temporally constant concentration pair $(c_B, c_S)$ in adsorption-desorption
equilibrium ($b_B c_B - b_S c_S - b_{BS} c_B c_S = 0$) with vanishing surface-stretching source
$(\mathrm{div}_\Gamma \vec{w}) c_S = 0$ solves the strong-form coupled problem. -/
theorem isStrongCoupledSolution_const {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (w n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d) {c_B c_S : ℝ}
    (hcoupl : langmuirCoupling b_B b_S b_BS c_B c_S = 0)
    (hdiv : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ surfaceSlice Ω₂ t,
      surfaceDiv (atTime n_iface t) (atTime w t) x * c_S = 0) :
    IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS w n_outer n_iface
      (fun _ ↦ c_B) (fun _ ↦ c_S) (fun _ ↦ c_B) (fun _ ↦ c_S) := by
  rw [isStrongCoupledSolution_iff]
  refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp [hcoupl],
    fun t ht x hx ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rw [surfaceConvDiffOp_const, hdiv t ht x hx, hcoupl]

/-- Under any time-dependent skew-symmetric rigid-rotation velocity field
$\vec{w}(x, t) = A(t)(x - c(t))$ ($A(t)^{\mathsf{T}} = -A(t)$), every constant pair $(c_B, c_S)$
satisfying $b_B c_B - b_S c_S - b_{BS} c_B c_S = 0$ solves the strong-form coupled problem. -/
theorem isStrongCoupledSolution_const_of_rigidRotation {d : ℕ} (Ωtilde : Set (EuclidSpace d))
    (Ω Ω₂ : ℝ → Set (EuclidSpace d)) (T k_B k_S b_B b_S b_BS : ℝ)
    (n_outer n_iface : EuclidSpace d × ℝ → EuclidSpace d)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ t, (A t).transpose = -A t)
    (c : ℝ → EuclidSpace d) {c_B c_S : ℝ}
    (hcoupl : langmuirCoupling b_B b_S b_BS c_B c_S = 0) :
    IsStrongCoupledSolution Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS
      (fun p ↦ WithLp.toLp 2 (A p.2 *ᵥ (p.1 - c p.2).ofLp)) n_outer n_iface
      (fun _ ↦ c_B) (fun _ ↦ c_S) (fun _ ↦ c_B) (fun _ ↦ c_S) := by
  refine isStrongCoupledSolution_const Ωtilde Ω Ω₂ T k_B k_S b_B b_S b_BS _ n_outer n_iface
    hcoupl fun t _ x _ ↦ ?_
  have hw : atTime (fun p : EuclidSpace d × ℝ ↦
      WithLp.toLp 2 (A p.2 *ᵥ (p.1 - c p.2).ofLp)) t =
      fun y ↦ WithLp.toLp 2 (A t *ᵥ (y - c t).ofLp) := rfl
  rw [hw, surfaceDiv_rigidRotation_eq_zero (hA t) (c t) (atTime n_iface t) x, zero_mul]

/-! ### Continuous Space-Time Slab Variational Residual -/

/-- Continuous space-time slab variational residual functional $F(u, v)$ over a time slab
$I_n \subseteq \mathbb{R}$ with time-indexed bulk and surface spatial measures
$\mu_{\mathrm{bulk}}(t)$ and $\mu_{\mathrm{surf}}(t)$. -/
noncomputable def continuousSlabResidual {d : ℕ}
    (In : Set ℝ) (μ_bulk μ_surf : ℝ → MeasureTheory.Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_B k_S b_B b_S b_BS : ℝ)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) : ℝ :=
  b_B * (∫ t in In, ∫ x,
    ((timePartial u.1 (x, t) + ⟪w (x, t), spatialGrad (atTime u.1 t) x⟫_ℝ) * v.1 (x, t) +
      k_B * ⟪spatialGrad (atTime u.1 t) x, spatialGrad (atTime v.1 t) x⟫_ℝ) ∂(μ_bulk t)) +
  b_S * (∫ t in In, ∫ x,
    ((timePartial u.2 (x, t) + ⟪w (x, t), spatialGrad (atTime u.2 t) x⟫_ℝ +
        surfaceDiv (atTime n t) (atTime w t) x * u.2 (x, t)) * v.2 (x, t) +
      k_S * ⟪surfaceGrad (atTime n t) (atTime u.2 t) x,
        surfaceGrad (atTime n t) (atTime v.2 t) x⟫_ℝ) ∂(μ_surf t)) +
  (∫ t in In, ∫ x,
    langmuirCoupling b_B b_S b_BS (u.1 (x, t)) (u.2 (x, t)) *
      (b_B * v.1 (x, t) - b_S * v.2 (x, t)) ∂(μ_surf t))

/-- Definitional unfolding of `continuousSlabResidual`. -/
theorem continuousSlabResidual_def {d : ℕ}
    (In : Set ℝ) (μ_bulk μ_surf : ℝ → MeasureTheory.Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_B k_S b_B b_S b_BS : ℝ)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    continuousSlabResidual In μ_bulk μ_surf n w k_B k_S b_B b_S b_BS u v =
      b_B * (∫ t in In, ∫ x,
        ((timePartial u.1 (x, t) + ⟪w (x, t), spatialGrad (atTime u.1 t) x⟫_ℝ) * v.1 (x, t) +
          k_B * ⟪spatialGrad (atTime u.1 t) x, spatialGrad (atTime v.1 t) x⟫_ℝ) ∂(μ_bulk t)) +
      b_S * (∫ t in In, ∫ x,
        ((timePartial u.2 (x, t) + ⟪w (x, t), spatialGrad (atTime u.2 t) x⟫_ℝ +
            surfaceDiv (atTime n t) (atTime w t) x * u.2 (x, t)) * v.2 (x, t) +
          k_S * ⟪surfaceGrad (atTime n t) (atTime u.2 t) x,
            surfaceGrad (atTime n t) (atTime v.2 t) x⟫_ℝ) ∂(μ_surf t)) +
      (∫ t in In, ∫ x,
        langmuirCoupling b_B b_S b_BS (u.1 (x, t)) (u.2 (x, t)) *
          (b_B * v.1 (x, t) - b_S * v.2 (x, t)) ∂(μ_surf t)) := rfl

/-- Evaluating `continuousSlabResidual` against the zero test pair yields $0$. -/
@[simp, grind =]
theorem continuousSlabResidual_zero_right {d : ℕ}
    (In : Set ℝ) (μ_bulk μ_surf : ℝ → MeasureTheory.Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_B k_S b_B b_S b_BS : ℝ)
    (u : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    continuousSlabResidual In μ_bulk μ_surf n w k_B k_S b_B b_S b_BS u 0 = 0 := by
  have hz : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [continuousSlabResidual_def, Prod.fst_zero, Prod.snd_zero, hz]

/-- Evaluating `continuousSlabResidual` at the zero trial state yields $0$. -/
@[simp, grind =]
theorem continuousSlabResidual_zero_left {d : ℕ}
    (In : Set ℝ) (μ_bulk μ_surf : ℝ → MeasureTheory.Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_B k_S b_B b_S b_BS : ℝ)
    (v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    continuousSlabResidual In μ_bulk μ_surf n w k_B k_S b_B b_S b_BS 0 v = 0 := by
  have hz : ∀ t : ℝ, atTime (0 : EuclidSpace d × ℝ → ℝ) t = 0 := fun _ ↦ rfl
  simp [continuousSlabResidual_def, Prod.fst_zero, Prod.snd_zero, hz]

/-- Orientation invariance of `continuousSlabResidual` under $\vec{n} \mapsto -\vec{n}$. -/
@[simp]
theorem continuousSlabResidual_neg_normal {d : ℕ}
    (In : Set ℝ) (μ_bulk μ_surf : ℝ → MeasureTheory.Measure (EuclidSpace d))
    (n w : EuclidSpace d × ℝ → EuclidSpace d) (k_B k_S b_B b_S b_BS : ℝ)
    (u v : (EuclidSpace d × ℝ → ℝ) × (EuclidSpace d × ℝ → ℝ)) :
    continuousSlabResidual In μ_bulk μ_surf (fun q ↦ -n q) w k_B k_S b_B b_S b_BS u v =
      continuousSlabResidual In μ_bulk μ_surf n w k_B k_S b_B b_S b_BS u v := by
  have hneg : ∀ t : ℝ, atTime (fun q ↦ -n q) t = fun x ↦ -atTime n t x := fun _ ↦ rfl
  simp_rw [continuousSlabResidual_def, hneg, surfaceDiv_neg_normal, surfaceGrad_neg_normal]

/-! ### Local Congruence and One-Dimensional Euclidean Bridge Helpers -/

private lemma coordPartial_congr_nhds {d : ℕ} (i : Fin d) {φ₁ φ₂ : EuclidSpace d → ℝ}
    {x : EuclidSpace d} (h : φ₁ =ᶠ[nhds x] φ₂) :
    coordPartial i φ₁ x = coordPartial i φ₂ x := by
  rw [coordPartial_def, coordPartial_def]
  have hcont : Continuous (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
  have htend : Filter.Tendsto (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (nhds 0) (nhds x) := by
    have h1 := hcont.tendsto 0
    rwa [zero_smul, add_zero] at h1
  exact (h.comp_tendsto htend).deriv_eq

/-- One-dimensional Euclidean vector $(x) \in \mathbb{R}^1$. -/
def euclidVec1 (x : ℝ) : EuclidSpace 1 := WithLp.toLp 2 ![x]

/-- Definitional unfolding of `euclidVec1`. -/
theorem euclidVec1_def (x : ℝ) : euclidVec1 x = WithLp.toLp 2 ![x] := rfl

@[simp, grind =] theorem euclidVec1_apply_zero (x : ℝ) : euclidVec1 x 0 = x := rfl
@[simp, grind =] theorem ofLp_euclidVec1_zero (x : ℝ) : (euclidVec1 x).ofLp 0 = x := rfl

/-- Every vector in `EuclidSpace 1` equals `euclidVec1` of its sole coordinate. -/
theorem eq_euclidVec1 (p : EuclidSpace 1) : p = euclidVec1 (p 0) := by ext i; fin_cases i; rfl

@[simp, grind =] theorem euclidVec1_eq_iff (x y : ℝ) : euclidVec1 x = euclidVec1 y ↔ x = y :=
  ⟨fun h ↦ congrArg (fun v : EuclidSpace 1 ↦ v 0) h, fun h ↦ by subst h; rfl⟩

@[simp, grind =] theorem euclidVec1_add (x y : ℝ) :
    euclidVec1 x + euclidVec1 y = euclidVec1 (x + y) := by ext i; fin_cases i; rfl

@[simp, grind =] theorem euclidVec1_neg (x : ℝ) : -euclidVec1 x = euclidVec1 (-x) := by
  ext i; fin_cases i; rfl
@[simp, grind =] theorem euclidVec1_smul (c x : ℝ) : c • euclidVec1 x = euclidVec1 (c * x) := by
  ext i; fin_cases i; rfl
@[simp, grind =] theorem inner_euclidVec1 (x y : ℝ) :
    ⟪euclidVec1 x, euclidVec1 y⟫_ℝ = x * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
@[simp, grind =] theorem norm_euclidVec1 (x : ℝ) : ‖euclidVec1 x‖ = |x| := by
  have hsq : ‖euclidVec1 x‖ ^ 2 = x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclidVec1]; ring
  nlinarith [norm_nonneg (euclidVec1 x), abs_nonneg x, sq_abs x]
@[simp, grind =] theorem single_zero_euclidSpace1 :
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = euclidVec1 1 := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

/-- Coordinate derivative in `EuclidSpace 1` as a scalar derivative at $0$. -/
theorem coordPartial_zero_euclidVec1 (φ : EuclidSpace 1 → ℝ) (x : ℝ) :
    coordPartial 0 φ (euclidVec1 x) = deriv (fun s : ℝ ↦ φ (euclidVec1 (x + s))) 0 := by
  rw [coordPartial_def, single_zero_euclidSpace1]; congr 1; ext s; simp

/-- Linear isometric equivalence $\mathbb{R} \simeq_{\ell^2} \mathrm{EuclidSpace}\,1$. -/
noncomputable def euclidSpace1Equiv : ℝ ≃ₗᵢ[ℝ] EuclidSpace 1 where
  toFun := euclidVec1
  map_add' x y := (euclidVec1_add x y).symm
  map_smul' c x := by simp
  invFun p := p 0
  left_inv _ := rfl
  right_inv p := (eq_euclidVec1 p).symm
  norm_map' x := by change ‖euclidVec1 x‖ = ‖x‖; rw [norm_euclidVec1, Real.norm_eq_abs]

@[simp, grind =] theorem euclidSpace1Equiv_apply (x : ℝ) :
    euclidSpace1Equiv x = euclidVec1 x := rfl

@[simp, grind =] theorem euclidSpace1Equiv_symm_apply (p : EuclidSpace 1) :
    euclidSpace1Equiv.symm p = p 0 := rfl

private lemma continuous_coord0_fin1 : Continuous (fun p : EuclidSpace 1 ↦ p 0) :=
  euclidSpace1Equiv.symm.continuous

private lemma image_euclidSpace1Equiv (s : Set ℝ) :
    euclidSpace1Equiv '' s = {p : EuclidSpace 1 | p 0 ∈ s} := by
  ext p
  exact ⟨fun ⟨_, hx, hp⟩ ↦ hp ▸ hx, fun hp ↦ ⟨p 0, hp, (eq_euclidVec1 p).symm⟩⟩

private lemma setIntegral_euclidSpace1 (s : Set ℝ) (g : EuclidSpace 1 → ℝ) :
    ∫ p in {x : EuclidSpace 1 | x 0 ∈ s}, g p = ∫ y in s, g (euclidVec1 y) := by
  rw [← image_euclidSpace1Equiv]
  exact euclidSpace1Equiv.measurePreserving.setIntegral_image_emb
    euclidSpace1Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding g s

/-- In dimension $d = 1$, any unit normal vector $\vec{n}$ spans the whole space, so its tangential
projector $\vec{P}_\Gamma$ vanishes identically. -/
theorem IsUnitNormalVec.surfaceProj_eq_zero_fin1 {n : EuclidSpace 1} (hn : IsUnitNormalVec n)
    (v : EuclidSpace 1) : surfaceProj n v = 0 := by
  have hn1 : n 0 * n 0 = 1 := by
    have h := hn.inner_self; rwa [eq_euclidVec1 n, inner_euclidVec1] at h
  rw [eq_euclidVec1 n, eq_euclidVec1 v, surfaceProj_apply, inner_euclidVec1, euclidVec1_smul]
  have h0 : euclidVec1 (n 0 * v 0 * n 0) = euclidVec1 (v 0) := by
    congr 1; linear_combination (v 0) * hn1
  rw [h0, sub_self]

/-! ### Counterexample 1A: Smooth Planar Annular Domain with Interior Circular Interface -/

/-- Closed planar disk $\overline{B}(0, \sqrt{3}) \subseteq \mathbb{R}^2$ serving as the outer
background domain in the smooth 2D normal-orientation counterexample. -/
noncomputable def erratum1Outer2D : Set (EuclidSpace 2) := Metric.closedBall 0 (Real.sqrt 3)

/-- Open unit disk $B(0, 1) \subseteq \mathbb{R}^2$ serving as the interior inclusion $\Omega_2$ in
the smooth 2D normal-orientation counterexample. -/
noncomputable def erratum1Disk2D : Set (EuclidSpace 2) := Metric.ball 0 1

/-- Surrounding annular bulk $\overline{B}(0, \sqrt{3}) \setminus \overline{B}(0, 1)$ in the smooth
2D normal-orientation counterexample. -/
noncomputable def erratum1Bulk2D : Set (EuclidSpace 2) := erratum1Outer2D \ Metric.closedBall 0 1

/-- Outward radial unit normal field $(x, t) \mapsto \|x\|^{-1} x$ on $\mathbb{R}^2 \setminus \{0\}$
pointing outward from $\Omega_2 = B(0, 1)$ along $S^1$ and outward from $\tilde{\Omega}$ along
$\partial B(0, \sqrt{3})$. -/
noncomputable def erratum1RadialNormal (p : EuclidSpace 2 × ℝ) : EuclidSpace 2 :=
  (‖p.1‖)⁻¹ • p.1

/-- Smooth radial bulk concentration
$u_B(x, t) = \frac{1}{4}\|x\|^2 - \frac{3}{4}\log(\|x\|^2) + t$ on
$\mathbb{R}^2 \setminus \{0\}$. -/
noncomputable def erratum1BulkSol2D (p : EuclidSpace 2 × ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖p.1‖ ^ 2 - (3 / 4 : ℝ) * Real.log (‖p.1‖ ^ 2) + p.2

/-- Spatially uniform surface concentration $u_S(x, t) = t - \frac{3}{4}$ on $S^1$. -/
noncomputable def erratum1SurfSol2D (p : EuclidSpace 2 × ℝ) : ℝ := p.2 - 3 / 4

/-- Standard arc-length parameterization $\theta \mapsto (\cos\theta, \sin\theta)$ of $S^1$. -/
noncomputable def erratum1CircleParam (θ : ℝ) : EuclidSpace 2 :=
  euclidVec2 (Real.cos θ) (Real.sin θ)

/-- Arc-length surface measure on $S^1 \subseteq \mathbb{R}^2$ pushed forward from $[0, 2\pi]$. -/
noncomputable def erratum1CircleMeasure : Measure (EuclidSpace 2) :=
  (volume.restrict (Set.Icc 0 (2 * Real.pi))).map erratum1CircleParam

private lemma closedBall_one_subset_erratum1Outer2D :
    Metric.closedBall (0 : EuclidSpace 2) 1 ⊆ erratum1Outer2D :=
  Metric.closedBall_subset_closedBall (by simp)

private lemma hasDerivAt_erratum1Slice (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
      (1 / 4 : ℝ) * ((a + s) ^ 2 + b ^ 2) - (3 / 4 : ℝ) * Real.log ((a + s) ^ 2 + b ^ 2) + t)
      ((1 / 2 - 3 / (2 * (a ^ 2 + b ^ 2))) * a) 0 := by
  have hquad : HasDerivAt (fun s : ℝ ↦ (a + s) ^ 2 + b ^ 2) (2 * a) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add a
    simpa [mul_one] using (h1.pow 2).add_const (b ^ 2)
  have h0 : (a + 0) ^ 2 + b ^ 2 ≠ 0 := by simpa using hab
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((a + s) ^ 2 + b ^ 2))
      (2 * a / (a ^ 2 + b ^ 2)) 0 := by simpa using hquad.log h0
  have hcomb := ((hquad.const_mul (1 / 4 : ℝ)).sub (hlog.const_mul (3 / 4 : ℝ))).add_const t
  convert hcomb using 1; field_simp [hab]; ring

private lemma spatialGrad_erratum1BulkSol2D {x : EuclidSpace 2} (hx : x ≠ 0) (t : ℝ) :
    spatialGrad (atTime erratum1BulkSol2D t) x = (1 / 2 - 3 / (2 * ‖x‖ ^ 2)) • x := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq_add_sq_fin2]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hc0 : coordPartial 0 (atTime erratum1BulkSol2D t) x =
      (1 / 2 - 3 / (2 * (x 0 ^ 2 + x 1 ^ 2))) * x 0 := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_zero_euclidVec2]
    have hfun : (fun s : ℝ ↦ atTime erratum1BulkSol2D t (euclidVec2 (x 0 + s) (x 1))) =
        fun s : ℝ ↦ (1 / 4 : ℝ) * ((x 0 + s) ^ 2 + x 1 ^ 2) -
          (3 / 4 : ℝ) * Real.log ((x 0 + s) ^ 2 + x 1 ^ 2) + t := by
      ext s; simp only [atTime_apply, erratum1BulkSol2D, norm_euclidVec2_sq]
    rw [hfun]; exact (hasDerivAt_erratum1Slice (x 0) (x 1) hnorm t).deriv
  have hc1 : coordPartial 1 (atTime erratum1BulkSol2D t) x =
      (1 / 2 - 3 / (2 * (x 0 ^ 2 + x 1 ^ 2))) * x 1 := by
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_one_euclidVec2]
    have hfun : (fun s : ℝ ↦ atTime erratum1BulkSol2D t (euclidVec2 (x 0) (x 1 + s))) =
        fun s : ℝ ↦ (1 / 4 : ℝ) * ((x 1 + s) ^ 2 + x 0 ^ 2) -
          (3 / 4 : ℝ) * Real.log ((x 1 + s) ^ 2 + x 0 ^ 2) + t := by
      ext s; simp only [atTime_apply, erratum1BulkSol2D, norm_euclidVec2_sq, add_comm]
    rw [hfun]
    have hnorm' : x 1 ^ 2 + x 0 ^ 2 ≠ 0 := by rwa [add_comm]
    simpa [add_comm] using (hasDerivAt_erratum1Slice (x 1) (x 0) hnorm' t).deriv
  rw [spatialGrad_eq_euclidVec2, hc0, hc1, ← norm_sq_eq_add_sq_fin2]
  conv_rhs => arg 2; rw [eq_euclidVec2 x]
  rw [euclidVec2_smul]

private lemma hasDerivAt_secondSlice (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 - 3 / (2 * ((a + s) ^ 2 + b ^ 2))) * (a + s))
      (1 / 2 - 3 * (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2) ^ 2)) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hquad : HasDerivAt (fun s : ℝ ↦ 2 * ((a + s) ^ 2 + b ^ 2)) (4 * a) 0 := by
    have hq := ((hlin.pow 2).add_const (b ^ 2)).const_mul 2
    convert hq using 1; ring
  have hden0 : 2 * ((a + 0) ^ 2 + b ^ 2) ≠ 0 := by
    rw [add_zero]; exact mul_ne_zero two_ne_zero hab
  have hinv := (hquad.inv hden0).const_mul 3
  have hfac := (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub hinv
  have hprod := hfac.mul hlin
  have hfn : (fun s : ℝ ↦ (1 / 2 - 3 / (2 * ((a + s) ^ 2 + b ^ 2))) * (a + s)) =
      (((fun _ : ℝ ↦ (1 / 2 : ℝ)) - fun y ↦ 3 * (fun s ↦ 2 * ((a + s) ^ 2 + b ^ 2))⁻¹ y) *
        fun s ↦ a + s) := by
    ext s; simp [div_eq_mul_inv]
  rw [hfn]
  refine hprod.congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.inv_apply]
  rw [add_zero]
  field_simp [hab]; ring

private lemma spatialLaplacian_erratum1BulkSol2D {x : EuclidSpace 2} (hx : x ≠ 0) (t : ℝ) :
    spatialLaplacian (atTime erratum1BulkSol2D t) x = 1 := by
  have hopen : IsOpen {y : EuclidSpace 2 | y ≠ 0} := isOpen_ne
  have hnhds : {y : EuclidSpace 2 | y ≠ 0} ∈ nhds x := hopen.mem_nhds hx
  have hnorm : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    rw [← norm_sq_eq_add_sq_fin2]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have heq0 : coordPartial 0 (atTime erratum1BulkSol2D t) =ᶠ[nhds x]
      fun y : EuclidSpace 2 ↦ (1 / 2 - 3 / (2 * ‖y‖ ^ 2)) * y 0 := by
    filter_upwards [hnhds] with y hy
    have hg := congrArg (fun v : EuclidSpace 2 ↦ v 0) (spatialGrad_erratum1BulkSol2D hy t)
    simpa using hg
  have heq1 : coordPartial 1 (atTime erratum1BulkSol2D t) =ᶠ[nhds x]
      fun y : EuclidSpace 2 ↦ (1 / 2 - 3 / (2 * ‖y‖ ^ 2)) * y 1 := by
    filter_upwards [hnhds] with y hy
    have hg := congrArg (fun v : EuclidSpace 2 ↦ v 1) (spatialGrad_erratum1BulkSol2D hy t)
    simpa using hg
  have hd0 : coordPartial 0 (coordPartial 0 (atTime erratum1BulkSol2D t)) x =
      1 / 2 - 3 * (x 1 ^ 2 - x 0 ^ 2) / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2) := by
    rw [coordPartial_congr_nhds 0 heq0]
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_zero_euclidVec2]
    have hfun : (fun s : ℝ ↦ (1 / 2 - 3 / (2 * ‖euclidVec2 (x 0 + s) (x 1)‖ ^ 2)) *
        euclidVec2 (x 0 + s) (x 1) 0) =
        fun s : ℝ ↦ (1 / 2 - 3 / (2 * ((x 0 + s) ^ 2 + x 1 ^ 2))) * (x 0 + s) := by
      ext s; simp
    rw [hfun]
    exact (hasDerivAt_secondSlice (x 0) (x 1) hnorm).deriv
  have hd1 : coordPartial 1 (coordPartial 1 (atTime erratum1BulkSol2D t)) x =
      1 / 2 - 3 * (x 0 ^ 2 - x 1 ^ 2) / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2) := by
    rw [coordPartial_congr_nhds 1 heq1]
    conv_lhs => rw [eq_euclidVec2 x]
    rw [coordPartial_one_euclidVec2]
    have hfun : (fun s : ℝ ↦ (1 / 2 - 3 / (2 * ‖euclidVec2 (x 0) (x 1 + s)‖ ^ 2)) *
        euclidVec2 (x 0) (x 1 + s) 1) =
        fun s : ℝ ↦ (1 / 2 - 3 / (2 * ((x 1 + s) ^ 2 + x 0 ^ 2))) * (x 1 + s) := by
      ext s; simp [add_comm]
    rw [hfun]
    have hnorm' : x 1 ^ 2 + x 0 ^ 2 ≠ 0 := by rwa [add_comm]
    simpa [add_comm] using (hasDerivAt_secondSlice (x 1) (x 0) hnorm').deriv
  rw [spatialLaplacian_eq_sum_coordPartial, Fin.sum_univ_two, hd0, hd1]
  ring

private lemma volume_real_erratum1Bulk2D_pos : 0 < volume.real erratum1Bulk2D := by
  have hsub : Metric.ball (euclidVec2 (6 / 5) 0) (1 / 10) ⊆ erratum1Bulk2D := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hc : ‖euclidVec2 (6 / 5) 0‖ = 6 / 5 := by
      have hsq : ‖euclidVec2 (6 / 5) 0‖ ^ 2 = (6 / 5 : ℝ) ^ 2 := by
        rw [norm_euclidVec2_sq]; ring
      nlinarith [norm_nonneg (euclidVec2 (6 / 5) 0)]
    have hlow : 1 < ‖x‖ := by
      have htri := norm_sub_norm_le (euclidVec2 (6 / 5) 0) x
      rw [norm_sub_rev] at htri
      linarith
    have hhigh : ‖x‖ ≤ Real.sqrt 3 := by
      have htri : ‖x‖ ≤ ‖x - euclidVec2 (6 / 5) 0‖ + ‖euclidVec2 (6 / 5) 0‖ := by
        calc
          ‖x‖ = ‖x - euclidVec2 (6 / 5) 0 + euclidVec2 (6 / 5) 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - euclidVec2 (6 / 5) 0‖ + ‖euclidVec2 (6 / 5) 0‖ := norm_add_le _ _
      have h13 : (13 / 10 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    refine ⟨?_, ?_⟩
    · rw [erratum1Outer2D, Metric.mem_closedBall, dist_zero_right]
      exact hhigh
    · rw [Metric.mem_closedBall, dist_zero_right, not_le]
      exact hlow
  have hpos_ball : 0 < volume (Metric.ball (euclidVec2 (6 / 5) 0) (1 / 10)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  have hpos : 0 < volume erratum1Bulk2D := hpos_ball.trans_le (measure_mono hsub)
  have hlt : volume erratum1Bulk2D < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (isCompact_closedBall 0 (Real.sqrt 3)).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- **Smooth 2D planar annulus counterexample to strong-to-weak consistency under the
interior-outward normal**: on $\tilde{\Omega} = \overline{B}(0, \sqrt{3}) \subseteq \mathbb{R}^2$
with strictly interior smooth circular inclusion $\Omega_2 = B(0, 1)$, surrounding bulk
$\Omega_1 = \tilde{\Omega} \setminus \overline{B}(0, 1)$, and outward radial normal
$\vec{n}_{\Omega_2}$ to $\Omega_2$, `(erratum1BulkSol2D, erratum1SurfSol2D)` solves
`IsStrongCoupledSolution`, yet its continuous slab residual on $[0, 1]$ against the constant test
pair $(1, 0)$ is strictly positive ($\mathrm{vol}(\Omega_1) + 2\pi > 0$). -/
theorem erratum1_planar_annulus_counterexample :
    IsMovingDomainPartition erratum1Outer2D (fun _ ↦ erratum1Bulk2D)
      (fun _ ↦ erratum1Disk2D) 1 ∧
    IsStrongCoupledSolution erratum1Outer2D (fun _ ↦ erratum1Bulk2D) (fun _ ↦ erratum1Disk2D)
      1 1 1 1 1 0 0 erratum1RadialNormal erratum1RadialNormal
      (atTime erratum1BulkSol2D 0) (atTime erratum1SurfSol2D 0)
      erratum1BulkSol2D erratum1SurfSol2D ∧
    0 < continuousSlabResidual (Set.Icc 0 1) (fun _ ↦ volume.restrict erratum1Bulk2D)
      (fun _ ↦ erratum1CircleMeasure) erratum1RadialNormal 0 1 1 1 1 0
      (erratum1BulkSol2D, erratum1SurfSol2D) (fun _ ↦ 1, fun _ ↦ 0) := by
  have hr3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hconn : IsConnected erratum1Outer2D :=
    (convex_closedBall (0 : EuclidSpace 2) (Real.sqrt 3)).isConnected
      (Metric.nonempty_closedBall.mpr hr3.le)
  have hcl : closure erratum1Disk2D = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hpart : IsMovingDomainPartition erratum1Outer2D (fun _ ↦ erratum1Bulk2D)
      (fun _ ↦ erratum1Disk2D) 1 := by
    refine ⟨by norm_num, hconn, fun _ _ ↦ ⟨?_, ?_, hcl ▸ closedBall_one_subset_erratum1Outer2D⟩⟩
    · rw [Set.disjoint_left]; exact fun _ hx hxd ↦ hx.2 (Metric.ball_subset_closedBall hxd)
    · rw [hcl, erratum1Bulk2D]
      exact Set.sdiff_union_of_subset closedBall_one_subset_erratum1Outer2D
  have htp_bulk : ∀ p : EuclidSpace 2 × ℝ, timePartial erratum1BulkSol2D p = 1 := fun p ↦ by
    refine HasDerivAt.timePartial_eq ?_
    exact (hasDerivAt_id p.2).const_add
      ((1 / 4 : ℝ) * ‖p.1‖ ^ 2 - (3 / 4 : ℝ) * Real.log (‖p.1‖ ^ 2))
  have htp_surf : ∀ p : EuclidSpace 2 × ℝ, timePartial erratum1SurfSol2D p = 1 := fun p ↦ by
    exact HasDerivAt.timePartial_eq ((hasDerivAt_id p.2).sub_const (3 / 4 : ℝ))
  have hsol : IsStrongCoupledSolution erratum1Outer2D (fun _ ↦ erratum1Bulk2D)
      (fun _ ↦ erratum1Disk2D) 1 1 1 1 1 0 0 erratum1RadialNormal erratum1RadialNormal
      (atTime erratum1BulkSol2D 0) (atTime erratum1SurfSol2D 0)
      erratum1BulkSol2D erratum1SurfSol2D := by
    rw [isStrongCoupledSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · intro t _ x hx
      have hx0 : x ≠ 0 := by
        intro h0; subst h0
        exact hx.2 (Metric.mem_closedBall_self zero_le_one)
      rw [bulkConvDiffOp_def, htp_bulk, spatialLaplacian_erratum1BulkSol2D hx0 t]
      simp
    · intro t _ x hx
      rw [erratum1Outer2D, frontier_closedBall 0 hr3.ne', Metric.mem_sphere, dist_zero_right] at hx
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx; linarith
      have hsq : ‖x‖ ^ 2 = 3 := by rw [hx, Real.sq_sqrt (by norm_num)]
      rw [normalFlux_def, spatialGrad_erratum1BulkSol2D hx0 t, hsq]
      norm_num
    · intro t _ x hx
      rw [surfaceSlice_def, erratum1Disk2D, frontier_ball 0 one_ne_zero, Metric.mem_sphere,
        dist_zero_right] at hx
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hx; norm_num at hx
      rw [normalFlux_def, spatialGrad_erratum1BulkSol2D hx0 t, erratum1RadialNormal, hx]
      simp only [one_pow, mul_one, inv_one, one_smul]
      have hsc : (1 / 2 - 3 / 2 : ℝ) = -1 := by norm_num
      rw [hsc, neg_one_smul, inner_neg_left, real_inner_self_eq_norm_sq, hx]
      simp only [langmuirCoupling_def, erratum1BulkSol2D, erratum1SurfSol2D, hx, one_pow,
        Real.log_one]
      ring
    · intro t _ x hx
      rw [surfaceSlice_def, erratum1Disk2D, frontier_ball 0 one_ne_zero, Metric.mem_sphere,
        dist_zero_right] at hx
      have hat : atTime erratum1SurfSol2D t = fun _ ↦ t - 3 / 4 := rfl
      have hw0 : atTime (0 : EuclidSpace 2 × ℝ → EuclidSpace 2) t = 0 := rfl
      rw [surfaceConvDiffOp_def, htp_surf, hat, hw0]
      simp only [spatialGrad_const, inner_zero_right, add_zero, surfaceDiv_zero, zero_mul,
        laplaceBeltrami_const, mul_zero, sub_zero, langmuirCoupling_def, erratum1BulkSol2D,
        erratum1SurfSol2D, hx, one_pow, Real.log_one]
      ring
  have hres : 0 < continuousSlabResidual (Set.Icc 0 1) (fun _ ↦ volume.restrict erratum1Bulk2D)
      (fun _ ↦ erratum1CircleMeasure) erratum1RadialNormal 0 1 1 1 1 0
      (erratum1BulkSol2D, erratum1SurfSol2D) (fun _ ↦ 1, fun _ ↦ 0) := by
    rw [continuousSlabResidual_def]
    have hv1 : ∀ t : ℝ, atTime (fun _ : EuclidSpace 2 × ℝ ↦ (1 : ℝ)) t = fun _ ↦ 1 := fun _ ↦ rfl
    have hv2 : ∀ t : ℝ, atTime (fun _ : EuclidSpace 2 × ℝ ↦ (0 : ℝ)) t = fun _ ↦ 0 := fun _ ↦ rfl
    simp only [hv1, hv2, spatialGrad_const, surfaceGrad_const, Pi.zero_apply, inner_zero_left,
      inner_zero_right, mul_one, mul_zero, add_zero, integral_zero, one_mul]
    have hbulk_int : (∫ t : ℝ in Set.Icc 0 1,
        ∫ x, timePartial erratum1BulkSol2D (x, t) ∂(volume.restrict erratum1Bulk2D)) =
        volume.real erratum1Bulk2D := by
      simp_rw [htp_bulk, integral_const, smul_eq_mul, mul_one, Measure.real_def]
      simp
    have hcont_param : Continuous erratum1CircleParam := by
      have heq : erratum1CircleParam =
          fun θ : ℝ ↦ Real.cos θ • euclidVec2 1 0 + Real.sin θ • euclidVec2 0 1 := by
        ext θ i; fin_cases i <;> simp [erratum1CircleParam]
      rw [heq]; fun_prop
    have hcoupl_each : ∀ t : ℝ,
        (∫ x, langmuirCoupling 1 1 0 (erratum1BulkSol2D (x, t)) (erratum1SurfSol2D (x, t)) *
          (1 - 0) ∂erratum1CircleMeasure) = 2 * Real.pi := by
      intro t
      let g : EuclidSpace 2 → ℝ := fun x ↦
        langmuirCoupling 1 1 0 (erratum1BulkSol2D (x, t)) (erratum1SurfSol2D (x, t)) * (1 - 0)
      have hg_meas : Measurable g := by
        unfold g erratum1BulkSol2D erratum1SurfSol2D
        simp only [langmuirCoupling_def, one_mul, zero_mul, sub_zero, mul_one]
        refine (((measurable_const.mul (continuous_norm.measurable.pow_const 2)).sub
          (measurable_const.mul (Real.measurable_log.comp
            (continuous_norm.measurable.pow_const 2)))).add measurable_const).sub measurable_const
      change ∫ x, g x ∂erratum1CircleMeasure = 2 * Real.pi
      rw [erratum1CircleMeasure, integral_map hcont_param.measurable.aemeasurable
        hg_meas.aestronglyMeasurable]
      have hcircle : ∀ θ : ℝ, g (erratum1CircleParam θ) = 1 := fun θ ↦ by
        have hcs : ‖erratum1CircleParam θ‖ ^ 2 = 1 := by
          rw [erratum1CircleParam, norm_euclidVec2_sq, Real.cos_sq_add_sin_sq]
        simp only [g, langmuirCoupling_def, erratum1BulkSol2D, erratum1SurfSol2D, hcs,
          Real.log_one]
        ring
      simp_rw [hcircle, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi), sub_zero]
    simp only [sub_zero] at hcoupl_each ⊢
    simp_rw [hcoupl_each]
    have hcoupl_int : (∫ _ : ℝ in Set.Icc 0 1, 2 * Real.pi) = 2 * Real.pi := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring
    rw [hbulk_int, hcoupl_int]
    linarith [volume_real_erratum1Bulk2D_pos, Real.pi_pos]
  exact ⟨hpart, hsol, hres⟩

/-! ### Counterexample 1B: 1D Connected Polygonal Domain with Interior Hole -/

/-- Connected 1D background interval $[0, 4] \subseteq \mathbb{R}^1$. -/
def erratum1Outer1D : Set (EuclidSpace 1) := {x | x 0 ∈ Set.Icc 0 4}

/-- Interior 1D open interval $(1, 3) \subseteq \mathbb{R}^1$. -/
def erratum1Hole1D : Set (EuclidSpace 1) := {x | x 0 ∈ Set.Ioo 1 3}

/-- Surrounding 1D bulk $[0, 4] \setminus [1, 3] = [0, 1) \cup (3, 4] \subseteq \mathbb{R}^1$. -/
def erratum1Bulk1D : Set (EuclidSpace 1) := erratum1Outer1D \ {x | x 0 ∈ Set.Icc 1 3}

/-- Normal field on $\mathbb{R}^1$ equal to $-e_0$ on $(-\infty, 2]$ and $+e_0$ on $(2, \infty)$,
pointing outward from $(1, 3)$ at $\{1, 3\}$ and outward from $[0, 4]$ at $\{0, 4\}$. -/
noncomputable def erratum1Normal1D (p : EuclidSpace 1 × ℝ) : EuclidSpace 1 :=
  if p.1 0 ≤ 2 then euclidVec1 (-1) else euclidVec1 1

/-- Piecewise quadratic bulk concentration on $[0, 4] \setminus [1, 3]$ smooth on a neighborhood
of each connected component $[0, 1]$ and $[3, 4]$. -/
noncomputable def erratum1BulkSol1D (p : EuclidSpace 1 × ℝ) : ℝ :=
  if p.1 0 ≤ 2 then (1 / 2 : ℝ) * p.1 0 ^ 2 + p.2 else (1 / 2 : ℝ) * (4 - p.1 0) ^ 2 + p.2

/-- Surface concentration $u_S(x, t) = t - \frac{1}{2}$ at the two interface endpoints
$\{1, 3\}$. -/
noncomputable def erratum1SurfSol1D (p : EuclidSpace 1 × ℝ) : ℝ := p.2 - 1 / 2

private lemma frontier_interval1D_Icc {a b : ℝ} (hab : a < b) :
    frontier {x : EuclidSpace 1 | x 0 ∈ Set.Icc a b} = {euclidVec1 a, euclidVec1 b} := by
  rw [← image_euclidSpace1Equiv]
  change frontier (euclidSpace1Equiv.toHomeomorph '' Set.Icc a b) = {euclidVec1 a, euclidVec1 b}
  rw [← euclidSpace1Equiv.toHomeomorph.image_frontier, frontier_Icc hab.le]
  ext p; simp

private lemma frontier_interval1D_Ioo {a b : ℝ} (hab : a < b) :
    frontier {x : EuclidSpace 1 | x 0 ∈ Set.Ioo a b} = {euclidVec1 a, euclidVec1 b} := by
  rw [← image_euclidSpace1Equiv]
  change frontier (euclidSpace1Equiv.toHomeomorph '' Set.Ioo a b) = {euclidVec1 a, euclidVec1 b}
  rw [← euclidSpace1Equiv.toHomeomorph.image_frontier, frontier_Ioo hab]
  ext p; simp

private lemma closure_interval1D_Ioo {a b : ℝ} (hab : a < b) :
    closure {x : EuclidSpace 1 | x 0 ∈ Set.Ioo a b} = {x : EuclidSpace 1 | x 0 ∈ Set.Icc a b} := by
  rw [← image_euclidSpace1Equiv]
  change closure (euclidSpace1Equiv.toHomeomorph '' Set.Ioo a b) =
    {x : EuclidSpace 1 | x 0 ∈ Set.Icc a b}
  rw [← euclidSpace1Equiv.toHomeomorph.image_closure, closure_Ioo hab.ne]
  exact image_euclidSpace1Equiv (Set.Icc a b)

/-- **1D connected polygonal interval counterexample to strong-to-weak consistency under the
interior-outward normal**: on $\tilde{\Omega} = [0, 4] \subseteq \mathbb{R}^1$ with interior hole
$\Omega_2 = (1, 3)$, bulk $\Omega_1 = [0, 1) \cup (3, 4]$, counting interface measure
$\delta_1 + \delta_3$, and $\Omega_2$-outward normal `erratum1Normal1D`, `(erratum1BulkSol1D,
erratum1SurfSol1D)` solves `IsStrongCoupledSolution`, while its continuous slab residual on
$[0, 1]$ against $(1, 0)$ equals $4 \neq 0$. -/
theorem erratum1_interval_polygonal_counterexample :
    IsMovingDomainPartition erratum1Outer1D (fun _ ↦ erratum1Bulk1D)
      (fun _ ↦ erratum1Hole1D) 1 ∧
    IsStrongCoupledSolution erratum1Outer1D (fun _ ↦ erratum1Bulk1D) (fun _ ↦ erratum1Hole1D)
      1 1 1 1 1 0 0 erratum1Normal1D erratum1Normal1D
      (atTime erratum1BulkSol1D 0) (atTime erratum1SurfSol1D 0)
      erratum1BulkSol1D erratum1SurfSol1D ∧
    continuousSlabResidual (Set.Icc 0 1) (fun _ ↦ volume.restrict erratum1Bulk1D)
      (fun _ ↦ Measure.dirac (euclidVec1 1) + Measure.dirac (euclidVec1 3))
      erratum1Normal1D 0 1 1 1 1 0
      (erratum1BulkSol1D, erratum1SurfSol1D) (fun _ ↦ 1, fun _ ↦ 0) = 4 := by
  have hcl : closure erratum1Hole1D = {x : EuclidSpace 1 | x 0 ∈ Set.Icc 1 3} :=
    closure_interval1D_Ioo (by norm_num)
  have hsub : {x : EuclidSpace 1 | x 0 ∈ Set.Icc 1 3} ⊆ erratum1Outer1D := fun x hx ↦ by
    simp only [erratum1Outer1D, Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
    exact ⟨by linarith, by linarith⟩
  have hconn : IsConnected erratum1Outer1D := by
    have hconv : Convex ℝ erratum1Outer1D := fun x hx y hy a b ha hb hab ↦ by
      simp only [erratum1Outer1D, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy ⊢
      have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
      rw [h0]
      exact ⟨by nlinarith, by nlinarith⟩
    exact hconv.isConnected ⟨euclidVec1 2, by simp [erratum1Outer1D]; norm_num⟩
  have hpart : IsMovingDomainPartition erratum1Outer1D (fun _ ↦ erratum1Bulk1D)
      (fun _ ↦ erratum1Hole1D) 1 := by
    refine ⟨by norm_num, hconn, fun _ _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro x hx hxh
      exact hx.2 ⟨hxh.1.le, hxh.2.le⟩
    · rw [hcl, erratum1Bulk1D]
      exact Set.sdiff_union_of_subset hsub
    · rw [hcl]; exact hsub
  have htp_bulk : ∀ p : EuclidSpace 1 × ℝ, timePartial erratum1BulkSol1D p = 1 := fun p ↦ by
    refine HasDerivAt.timePartial_eq ?_
    by_cases hp : p.1 0 ≤ 2
    · have hf : (fun s : ℝ ↦ erratum1BulkSol1D (p.1, s)) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * p.1 0 ^ 2 + s := by
        ext s; simp [erratum1BulkSol1D, hp]
      rw [hf]; simpa using (hasDerivAt_id p.2).const_add ((1 / 2 : ℝ) * p.1 0 ^ 2)
    · have hf : (fun s : ℝ ↦ erratum1BulkSol1D (p.1, s)) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * (4 - p.1 0) ^ 2 + s := by
        ext s; simp [erratum1BulkSol1D, hp]
      rw [hf]; simpa using (hasDerivAt_id p.2).const_add ((1 / 2 : ℝ) * (4 - p.1 0) ^ 2)
  have htp_surf : ∀ p : EuclidSpace 1 × ℝ, timePartial erratum1SurfSol1D p = 1 := fun p ↦ by
    refine HasDerivAt.timePartial_eq ?_
    change HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ)) 1 p.2
    simpa using (hasDerivAt_id p.2).sub_const (1 / 2 : ℝ)
  have hcp_lt2 : ∀ (t : ℝ) {x : EuclidSpace 1}, x 0 < 2 →
      coordPartial 0 (atTime erratum1BulkSol1D t) x = x 0 := fun t x hx ↦ by
    have hopen : IsOpen {y : EuclidSpace 1 | y 0 < 2} :=
      isOpen_lt continuous_coord0_fin1 continuous_const
    have heq : atTime erratum1BulkSol1D t =ᶠ[nhds x]
        fun y : EuclidSpace 1 ↦ (1 / 2 : ℝ) * y 0 ^ 2 + t := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [erratum1BulkSol1D, hy.le]
    rw [coordPartial_congr_nhds 0 heq]
    conv_lhs => rw [eq_euclidVec1 x]
    rw [coordPartial_zero_euclidVec1]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (x 0 + s) ^ 2 + t) (x 0) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have h2 := ((h1.pow 2).const_mul (1 / 2 : ℝ)).add_const t
      convert h2 using 1; ring
    exact hd.deriv
  have hcp_gt2 : ∀ (t : ℝ) {x : EuclidSpace 1}, 2 < x 0 →
      coordPartial 0 (atTime erratum1BulkSol1D t) x = x 0 - 4 := fun t x hx ↦ by
    have hopen : IsOpen {y : EuclidSpace 1 | 2 < y 0} :=
      isOpen_lt continuous_const continuous_coord0_fin1
    have heq : atTime erratum1BulkSol1D t =ᶠ[nhds x]
        fun y : EuclidSpace 1 ↦ (1 / 2 : ℝ) * (4 - y 0) ^ 2 + t := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [erratum1BulkSol1D, not_le.mpr hy]
    rw [coordPartial_congr_nhds 0 heq]
    conv_lhs => rw [eq_euclidVec1 x]
    rw [coordPartial_zero_euclidVec1]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (4 - (x 0 + s)) ^ 2 + t) (x 0 - 4) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 4 - (x 0 + s)) (-1) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hsub' := (hasDerivAt_const (0 : ℝ) (4 : ℝ)).sub hlin
        convert hsub' using 1; ring
      have h2 := ((h1.pow 2).const_mul (1 / 2 : ℝ)).add_const t
      convert h2 using 1; ring
    exact hd.deriv
  have hsol : IsStrongCoupledSolution erratum1Outer1D (fun _ ↦ erratum1Bulk1D)
      (fun _ ↦ erratum1Hole1D) 1 1 1 1 1 0 0 erratum1Normal1D erratum1Normal1D
      (atTime erratum1BulkSol1D 0) (atTime erratum1SurfSol1D 0)
      erratum1BulkSol1D erratum1SurfSol1D := by
    rw [isStrongCoupledSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · intro t _ x hx
      have hsplit : x 0 < 1 ∨ 3 < x 0 := by
        simp only [erratum1Bulk1D, erratum1Outer1D, Set.mem_sdiff, Set.mem_ofPred_eq,
          Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx.2 with h1 | h3
        · exact Or.inl h1
        · exact Or.inr h3
      rw [bulkConvDiffOp_def, htp_bulk, spatialLaplacian_eq_sum_coordPartial, Fin.sum_univ_one]
      rcases hsplit with h1 | h3
      · have hopen : IsOpen {y : EuclidSpace 1 | y 0 < 2} :=
          isOpen_lt continuous_coord0_fin1 continuous_const
        have heq : coordPartial 0 (atTime erratum1BulkSol1D t) =ᶠ[nhds x] fun y ↦ y 0 := by
          filter_upwards [hopen.mem_nhds (by linarith : x 0 < 2)] with y hy
          exact hcp_lt2 t hy
        rw [coordPartial_congr_nhds 0 heq]
        conv_lhs => arg 2; arg 2; rw [eq_euclidVec1 x]
        rw [coordPartial_zero_euclidVec1]
        have hd : deriv (fun s : ℝ ↦ x 0 + s) 0 = 1 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
          exact h1.deriv
        simp [hd]
      · have hopen : IsOpen {y : EuclidSpace 1 | 2 < y 0} :=
          isOpen_lt continuous_const continuous_coord0_fin1
        have heq : coordPartial 0 (atTime erratum1BulkSol1D t) =ᶠ[nhds x] fun y ↦ y 0 - 4 := by
          filter_upwards [hopen.mem_nhds (by linarith : 2 < x 0)] with y hy
          exact hcp_gt2 t hy
        rw [coordPartial_congr_nhds 0 heq]
        conv_lhs => arg 2; arg 2; rw [eq_euclidVec1 x]
        rw [coordPartial_zero_euclidVec1]
        have hd : deriv (fun s : ℝ ↦ x 0 + s - 4) 0 = 1 := by
          have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + s - 4) 1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).sub_const 4
          exact h1.deriv
        simp [hd]
    · intro t _ x hx
      rw [erratum1Outer1D, frontier_interval1D_Icc (by norm_num)] at hx
      rcases hx with rfl | rfl
      · rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one]
        simp [hcp_lt2 t (by norm_num : (euclidVec1 0) 0 < 2)]
      · rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one]
        simp [hcp_gt2 t (by norm_num : 2 < (euclidVec1 4) 0)]
    · intro t _ x hx
      rw [surfaceSlice_def, erratum1Hole1D, frontier_interval1D_Ioo (by norm_num)] at hx
      rcases hx with rfl | rfl
      · rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one]
        have hc := hcp_lt2 t (by norm_num : (euclidVec1 1) 0 < 2)
        simp only [ofLp_spatialGrad, hc, euclidVec1_apply_zero, erratum1Normal1D,
          (by norm_num : (1 : ℝ) ≤ 2), ↓reduceIte, RCLike.inner_apply,
          conj_trivial, langmuirCoupling_def, erratum1BulkSol1D, erratum1SurfSol1D]
        ring
      · rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one]
        have hc := hcp_gt2 t (by norm_num : 2 < (euclidVec1 3) 0)
        simp only [ofLp_spatialGrad, hc, euclidVec1_apply_zero, erratum1Normal1D,
          (by norm_num : ¬(3 : ℝ) ≤ 2), ↓reduceIte, RCLike.inner_apply,
          conj_trivial, langmuirCoupling_def, erratum1BulkSol1D, erratum1SurfSol1D]
        ring
    · intro t _ x hx
      rw [surfaceSlice_def, erratum1Hole1D, frontier_interval1D_Ioo (by norm_num)] at hx
      have hat : atTime erratum1SurfSol1D t = fun _ ↦ t - 1 / 2 := rfl
      have hw0 : atTime (0 : EuclidSpace 1 × ℝ → EuclidSpace 1) t = 0 := rfl
      rw [surfaceConvDiffOp_def, htp_surf, hat, hw0]
      rcases hx with rfl | rfl
      · simp only [spatialGrad_const, inner_zero_right, add_zero, surfaceDiv_zero, zero_mul,
          laplaceBeltrami_const, mul_zero, sub_zero, langmuirCoupling_def, erratum1BulkSol1D,
          erratum1SurfSol1D, euclidVec1_apply_zero, (by norm_num : (1 : ℝ) ≤ 2), ↓reduceIte]
        ring
      · simp only [spatialGrad_const, inner_zero_right, add_zero, surfaceDiv_zero, zero_mul,
          laplaceBeltrami_const, mul_zero, sub_zero, langmuirCoupling_def, erratum1BulkSol1D,
          erratum1SurfSol1D, euclidVec1_apply_zero, (by norm_num : ¬(3 : ℝ) ≤ 2), ↓reduceIte]
        ring
  have hres : continuousSlabResidual (Set.Icc 0 1) (fun _ ↦ volume.restrict erratum1Bulk1D)
      (fun _ ↦ Measure.dirac (euclidVec1 1) + Measure.dirac (euclidVec1 3))
      erratum1Normal1D 0 1 1 1 1 0
      (erratum1BulkSol1D, erratum1SurfSol1D) (fun _ ↦ 1, fun _ ↦ 0) = 4 := by
    rw [continuousSlabResidual_def]
    have hv1 : ∀ t : ℝ, atTime (fun _ : EuclidSpace 1 × ℝ ↦ (1 : ℝ)) t = fun _ ↦ 1 := fun _ ↦ rfl
    have hv2 : ∀ t : ℝ, atTime (fun _ : EuclidSpace 1 × ℝ ↦ (0 : ℝ)) t = fun _ ↦ 0 := fun _ ↦ rfl
    simp only [hv1, hv2, spatialGrad_const, surfaceGrad_const, Pi.zero_apply, inner_zero_left,
      inner_zero_right, mul_one, mul_zero, add_zero, integral_zero, one_mul, sub_zero]
    have hbulk_eq : erratum1Bulk1D =
        {x : EuclidSpace 1 | x 0 ∈ Set.Ico (0 : ℝ) 1 ∪ Set.Ioc 3 4} := by
      ext x
      simp only [erratum1Bulk1D, erratum1Outer1D, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, h4⟩, hn⟩
        by_cases h1 : x 0 < 1
        · exact Or.inl ⟨h0, h1⟩
        · exact Or.inr ⟨by push Not at hn; exact hn (le_of_not_gt h1), h4⟩
      · rintro (⟨h0, h1⟩ | ⟨h3, h4⟩)
        · exact ⟨⟨h0, by linarith⟩, fun h ↦ by linarith⟩
        · exact ⟨⟨by linarith, h4⟩, fun h ↦ by linarith⟩
    have hvol_bulk : volume.real erratum1Bulk1D = 2 := by
      have h1 := setIntegral_euclidSpace1 (Set.Ico (0 : ℝ) 1 ∪ Set.Ioc 3 4) (fun _ ↦ (1 : ℝ))
      rw [← hbulk_eq, setIntegral_const, smul_eq_mul, mul_one, setIntegral_const, smul_eq_mul,
        mul_one] at h1
      rw [h1, Measure.real_def]
      have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ioc 3 4) := by
        rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1]
      rw [measure_union hdisj measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc]
      norm_num
    have hbulk_int : (∫ t : ℝ in Set.Icc 0 1,
        ∫ x, timePartial erratum1BulkSol1D (x, t) ∂(volume.restrict erratum1Bulk1D)) = 2 := by
      simp_rw [htp_bulk, integral_const, smul_eq_mul, mul_one, Measure.real_def]
      simp only [Measure.restrict_apply_univ]
      rw [← Measure.real_def volume erratum1Bulk1D, hvol_bulk, Real.volume_Icc]
      norm_num
    have hcoupl_each : ∀ t : ℝ,
        (∫ x, langmuirCoupling 1 1 0 (erratum1BulkSol1D (x, t)) (erratum1SurfSol1D (x, t))
          ∂(Measure.dirac (euclidVec1 1) + Measure.dirac (euclidVec1 3))) = 2 := by
      intro t
      let g : EuclidSpace 1 → ℝ := fun x ↦
        langmuirCoupling 1 1 0 (erratum1BulkSol1D (x, t)) (erratum1SurfSol1D (x, t))
      have hg_meas : Measurable g := by
        unfold g erratum1BulkSol1D erratum1SurfSol1D
        simp only [langmuirCoupling_def, one_mul, zero_mul, sub_zero]
        have hm0 : Measurable (fun x : EuclidSpace 1 ↦ x 0) := continuous_coord0_fin1.measurable
        refine (Measurable.ite (measurableSet_le hm0 measurable_const)
          ((measurable_const.mul (hm0.pow_const 2)).add measurable_const)
          ((measurable_const.mul ((measurable_const.sub hm0).pow_const 2)).add
            measurable_const)).sub measurable_const
      have hint1 : Integrable g (Measure.dirac (euclidVec1 1)) :=
        integrable_dirac (by simp)
      have hint3 : Integrable g (Measure.dirac (euclidVec1 3)) :=
        integrable_dirac (by simp)
      change ∫ x, g x ∂(Measure.dirac (euclidVec1 1) + Measure.dirac (euclidVec1 3)) = 2
      rw [integral_add_measure hint1 hint3, integral_dirac' g _ hg_meas.stronglyMeasurable,
        integral_dirac' g _ hg_meas.stronglyMeasurable]
      simp only [g, langmuirCoupling_def, erratum1BulkSol1D, erratum1SurfSol1D,
        euclidVec1_apply_zero, (by norm_num : (1 : ℝ) ≤ 2), (by norm_num : ¬(3 : ℝ) ≤ 2),
        ↓reduceIte]
      ring
    simp_rw [hcoupl_each]
    have hcoupl_int : (∫ _ : ℝ in Set.Icc 0 1, (2 : ℝ)) = 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring
    rw [hbulk_int, hcoupl_int]
    norm_num
  exact ⟨hpart, hsol, hres⟩

/-! ### Sharp Repaired Strong-to-Weak Consistency and Total Mass Conservation -/

/-- Outward normal field of a 1D background interval $[a, c]$, equal to $-e_0$ on the left half and
$+e_0$ on the right half. -/
noncomputable def intervalOuterNormal (a c : ℝ) (p : EuclidSpace 1 × ℝ) : EuclidSpace 1 :=
  if p.1 0 ≤ (a + c) / 2 then euclidVec1 (-1) else euclidVec1 1

/-- Bulk-outward unit normal field $-e_0$ at an interface point $\gamma$ separating
$\Omega_2 = [a, \gamma)$ from the surrounding bulk $\Omega_1 = (\gamma, c]$. -/
def intervalBulkOutwardNormal (_ : EuclidSpace 1 × ℝ) : EuclidSpace 1 := euclidVec1 (-1)

private lemma coordPartial_eq_deriv_comp_euclidVec1 {φ : EuclidSpace 1 → ℝ} :
    (fun y : ℝ ↦ coordPartial 0 φ (euclidVec1 y)) = deriv (fun y : ℝ ↦ φ (euclidVec1 y)) := by
  ext y
  rw [coordPartial_zero_euclidVec1]
  have hsh := deriv_comp_const_add (fun z : ℝ ↦ φ (euclidVec1 z)) y 0
  simpa using hsh

private lemma spatialLaplacian_eq_iterated_deriv_euclidVec1 {φ : EuclidSpace 1 → ℝ} (y : ℝ) :
    spatialLaplacian φ (euclidVec1 y) = deriv (deriv (fun z : ℝ ↦ φ (euclidVec1 z))) y := by
  rw [spatialLaplacian_eq_sum_coordPartial, Fin.sum_univ_one, coordPartial_zero_euclidVec1]
  have hfn : (fun s : ℝ ↦ coordPartial 0 φ (euclidVec1 (y + s))) =
      fun s : ℝ ↦ deriv (fun z : ℝ ↦ φ (euclidVec1 z)) (y + s) := by
    ext s
    exact congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := φ)) (y + s)
  rw [hfn]
  have hsh := deriv_comp_const_add (deriv (fun z : ℝ ↦ φ (euclidVec1 z))) y 0
  simpa using hsh

private lemma mem_surfaceSlice_Ico_right {a γ : ℝ} (haγ : a < γ) (t : ℝ) :
    euclidVec1 γ ∈ surfaceSlice (fun _ ↦ {x : EuclidSpace 1 | x 0 ∈ Set.Ico a γ}) t := by
  rw [surfaceSlice_def, ← image_euclidSpace1Equiv]
  change euclidVec1 γ ∈ frontier (euclidSpace1Equiv.toHomeomorph '' Set.Ico a γ)
  rw [← euclidSpace1Equiv.toHomeomorph.image_frontier, frontier_Ico haγ]
  exact ⟨γ, Or.inr rfl, rfl⟩

/-- **Sharp repaired strong-to-weak consistency**: on $[a, c] \subseteq \mathbb{R}^1$ split at
$\gamma \in (a, c)$ into $\Omega_2 = [a, \gamma)$ and bulk $\Omega_1 = (\gamma, c]$, with the
**bulk-outward** unit normal `intervalBulkOutwardNormal` ($-e_0$) at $\gamma$ and stationary
velocity $\vec{w} = 0$, every $C^2$-in-space, $C^1$ strong solution `(u_B, u_S)` of
`IsStrongCoupledSolution` satisfies `continuousSlabResidual = 0` against every $C^1$-in-space
continuous test pair `v` on any slab $[t_0, t_1] \subseteq (0, T]$. -/
theorem continuousSlabResidual_eq_zero_of_bulkOutward {a γ c T t₀ t₁ k_B k_S b_B b_S b_BS : ℝ}
    {u_B0 u_S0 : EuclidSpace 1 → ℝ} {u_B u_S : EuclidSpace 1 × ℝ → ℝ}
    {v : (EuclidSpace 1 × ℝ → ℝ) × (EuclidSpace 1 × ℝ → ℝ)}
    (hγ : γ ∈ Set.Ioo a c) (ht₀ : 0 < t₀) (ht₁ : t₁ ≤ T)
    (hsol : IsStrongCoupledSolution {x | x 0 ∈ Set.Icc a c}
      (fun _ ↦ {x | x 0 ∈ Set.Ioc γ c}) (fun _ ↦ {x | x 0 ∈ Set.Ico a γ})
      T k_B k_S b_B b_S b_BS 0 (intervalOuterNormal a c) intervalBulkOutwardNormal
      u_B0 u_S0 u_B u_S)
    (hu_B_t : ContDiff ℝ 1 u_B)
    (hu_B_x : ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ 2 (atTime u_B t))
    (hu_S : ContDiff ℝ 1 u_S)
    (hv₁_x : ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ 1 (atTime v.1 t))
    (hv₁_cont : Continuous v.1) (hv₂_cont : Continuous v.2) :
    continuousSlabResidual (Set.Icc t₀ t₁)
      (fun _ ↦ volume.restrict {x : EuclidSpace 1 | x 0 ∈ Set.Ioc γ c})
      (fun _ ↦ Measure.dirac (euclidVec1 γ))
      intervalBulkOutwardNormal 0 k_B k_S b_B b_S b_BS (u_B, u_S) v = 0 := by
  have hac : a < c := hγ.1.trans hγ.2
  let fc : ℝ → ℝ := fun t ↦
    langmuirCoupling b_B b_S b_BS (u_B (euclidVec1 γ, t)) (u_S (euclidVec1 γ, t))
  have hfc_cont : Continuous fc := by
    have hfc_eq : fc = fun t ↦ b_B * u_B (euclidVec1 γ, t) - b_S * u_S (euclidVec1 γ, t) -
        b_BS * u_B (euclidVec1 γ, t) * u_S (euclidVec1 γ, t) := by
      ext t; exact langmuirCoupling_def _ _ _ _ _
    rw [hfc_eq]
    have h1 : Continuous (fun t : ℝ ↦ u_B (euclidVec1 γ, t)) :=
      hu_B_t.continuous.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun t : ℝ ↦ u_S (euclidVec1 γ, t)) :=
      hu_S.continuous.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hv1_γ : Continuous (fun t : ℝ ↦ v.1 (euclidVec1 γ, t)) :=
    hv₁_cont.comp (continuous_const.prodMk continuous_id)
  have hv2_γ : Continuous (fun t : ℝ ↦ v.2 (euclidVec1 γ, t)) :=
    hv₂_cont.comp (continuous_const.prodMk continuous_id)
  have hbulk_slice : ∀ t ∈ Set.Icc t₀ t₁,
      (∫ x in {x : EuclidSpace 1 | x 0 ∈ Set.Ioc γ c},
        ((timePartial u_B (x, t) + ⟪(0 : EuclidSpace 1), spatialGrad (atTime u_B t) x⟫_ℝ) *
          v.1 (x, t) +
          k_B * ⟪spatialGrad (atTime u_B t) x, spatialGrad (atTime v.1 t) x⟫_ℝ)) =
        -(fc t * v.1 (euclidVec1 γ, t)) := by
    intro t ht
    have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨lt_of_lt_of_le ht₀ ht.1, ht.2.trans ht₁⟩
    rw [setIntegral_euclidSpace1, ← intervalIntegral.integral_of_le hγ.2.le]
    let U : ℝ → ℝ := fun y ↦ atTime u_B t (euclidVec1 y)
    let V : ℝ → ℝ := fun y ↦ atTime v.1 t (euclidVec1 y)
    have hU : ContDiff ℝ 2 U := (hu_B_x t ht).comp euclidSpace1Equiv.contDiff
    have hV : ContDiff ℝ 1 V := (hv₁_x t ht).comp euclidSpace1Equiv.contDiff
    have hU' : ContDiff ℝ 1 (deriv U) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) U from hU)).2.2
    have hint_eq : Set.EqOn (fun y : ℝ ↦
        (timePartial u_B (euclidVec1 y, t) +
          ⟪(0 : EuclidSpace 1), spatialGrad (atTime u_B t) (euclidVec1 y)⟫_ℝ) *
          v.1 (euclidVec1 y, t) +
        k_B * ⟪spatialGrad (atTime u_B t) (euclidVec1 y),
          spatialGrad (atTime v.1 t) (euclidVec1 y)⟫_ℝ)
        (fun y : ℝ ↦ k_B * deriv (deriv U) y * V y + k_B * deriv U y * deriv V y)
        (Set.uIoc γ c) := by
      rw [Set.uIoc_of_le hγ.2.le]
      intro y hy
      have hpde := hsol.bulk_pde ht_Ioc (x := euclidVec1 y) hy
      rw [bulkConvDiffOp_def] at hpde
      simp only [Pi.zero_apply, inner_zero_left, add_zero] at hpde ⊢
      have htp : timePartial u_B (euclidVec1 y, t) = k_B * deriv (deriv U) y := by
        rw [spatialLaplacian_eq_iterated_deriv_euclidVec1] at hpde
        linarith
      have hgrad : ⟪spatialGrad (atTime u_B t) (euclidVec1 y),
          spatialGrad (atTime v.1 t) (euclidVec1 y)⟫_ℝ = deriv U y * deriv V y := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [ofLp_spatialGrad, RCLike.inner_apply, conj_trivial]
        have hu1 := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime u_B t)) y
        have hv1 := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime v.1 t)) y
        rw [hu1, hv1, mul_comm]
      rw [htp, hgrad]; dsimp only [V, atTime_apply]; ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ hint_eq hy)]
    have hprim : ∀ y ∈ Set.uIcc γ c, HasDerivAt (fun z ↦ k_B * deriv U z * V z)
        (k_B * deriv (deriv U) y * V y + k_B * deriv U y * deriv V y) y := by
      intro y _
      have hd1 : HasDerivAt (fun z ↦ k_B * deriv U z) (k_B * deriv (deriv U) y) y :=
        (hU'.differentiable (by norm_num) y).hasDerivAt.const_mul k_B
      have hd2 : HasDerivAt V (deriv V y) y := (hV.differentiable (by norm_num) y).hasDerivAt
      exact hd1.mul hd2
    have hint_cont : Continuous (fun y ↦ k_B * deriv (deriv U) y * V y +
        k_B * deriv U y * deriv V y) := by
      have hU'' : Continuous (deriv (deriv U)) := hU'.continuous_deriv_one
      have hU'c : Continuous (deriv U) := hU'.continuous
      have hVc : Continuous V := hV.continuous
      have hV'c : Continuous (deriv V) := hV.continuous_deriv_one
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hint_cont.intervalIntegrable γ c)]
    have hneum : k_B * deriv U c = 0 := by
      have hc_mem : euclidVec1 c ∈ frontier {x : EuclidSpace 1 | x 0 ∈ Set.Icc a c} := by
        rw [frontier_interval1D_Icc hac]; exact Or.inr rfl
      have hbc := hsol.outer_neumann ht_Ioc hc_mem
      rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one] at hbc
      have hu_c := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime u_B t)) c
      have hout_c : ¬c ≤ (a + c) / 2 := by linarith
      simp only [ofLp_spatialGrad, hu_c, intervalOuterNormal, euclidVec1_apply_zero, hout_c,
        ↓reduceIte, RCLike.inner_apply, conj_trivial] at hbc
      linarith
    have hflux : k_B * deriv U γ = fc t := by
      have hbc := hsol.iface_flux ht_Ioc (mem_surfaceSlice_Ico_right hγ.1 t)
      rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one] at hbc
      have hu_γ := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime u_B t)) γ
      simp only [ofLp_spatialGrad, hu_γ, intervalBulkOutwardNormal, ofLp_euclidVec1_zero,
        RCLike.inner_apply, conj_trivial] at hbc
      linarith
    rw [hneum, hflux]
    simp [V]
  have hsurf_slice : ∀ t ∈ Set.Icc t₀ t₁,
      (∫ x, ((timePartial u_S (x, t) +
          ⟪(0 : EuclidSpace 1), spatialGrad (atTime u_S t) x⟫_ℝ +
          surfaceDiv (atTime intervalBulkOutwardNormal t)
            (atTime (0 : EuclidSpace 1 × ℝ → EuclidSpace 1) t) x * u_S (x, t)) * v.2 (x, t) +
        k_S * ⟪surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime u_S t) x,
          surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime v.2 t) x⟫_ℝ)
        ∂(Measure.dirac (euclidVec1 γ))) =
        fc t * v.2 (euclidVec1 γ, t) := by
    intro t ht
    have ht_Ioc : t ∈ Set.Ioc 0 T := ⟨lt_of_lt_of_le ht₀ ht.1, ht.2.trans ht₁⟩
    have hw0 : atTime (0 : EuclidSpace 1 × ℝ → EuclidSpace 1) t = 0 := rfl
    have hsg0 : ∀ x : EuclidSpace 1,
        surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime u_S t) x = 0 := fun x ↦ by
      rw [surfaceGrad_def]
      exact IsUnitNormalVec.surfaceProj_eq_zero_fin1
        (by simp [isUnitNormalVec_iff, intervalBulkOutwardNormal]) _
    simp only [inner_zero_left, add_zero, hw0, surfaceDiv_zero, zero_mul, hsg0, mul_zero]
    have hmeas : Measurable (fun x : EuclidSpace 1 ↦ timePartial u_S (x, t) * v.2 (x, t)) := by
      have htp_eq : ∀ x : EuclidSpace 1, timePartial u_S (x, t) = fderiv ℝ u_S (x, t) (0, 1) := by
        intro x
        have hd : HasDerivAt (fun s : ℝ ↦ u_S (x, s)) (fderiv ℝ u_S (x, t) (0, 1)) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclidSpace 1), (1 : ℝ)) t :=
            (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
          exact (hu_S.differentiable (by norm_num) (x, t)).hasFDerivAt.comp_hasDerivAt t hp
        exact HasDerivAt.timePartial_eq hd
      simp_rw [htp_eq]
      have hcont_f : Continuous (fun x : EuclidSpace 1 ↦ fderiv ℝ u_S (x, t) (0, 1)) := by
        have hc := hu_S.continuous_fderiv (by norm_num)
        exact (hc.comp (continuous_id.prodMk (continuous_const (y := t)))).clm_apply
          continuous_const
      exact hcont_f.measurable.mul
        (hv₂_cont.comp (continuous_id.prodMk (continuous_const (y := t)))).measurable
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    have hpde := hsol.surface_pde ht_Ioc (mem_surfaceSlice_Ico_right hγ.1 t)
    have hlb0 : laplaceBeltrami (atTime intervalBulkOutwardNormal t) (atTime u_S t)
        (euclidVec1 γ) = 0 := by
      rw [laplaceBeltrami_def]
      have hfg : surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime u_S t) = 0 :=
        funext hsg0
      rw [hfg, surfaceDiv_zero]
    rw [surfaceConvDiffOp_def] at hpde
    simp only [Pi.zero_apply, inner_zero_left, add_zero, hw0, surfaceDiv_zero, zero_mul, hlb0,
      mul_zero, sub_zero] at hpde
    rw [hpde]
  have hcoupl_slice : ∀ t : ℝ,
      (∫ x, langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) *
        (b_B * v.1 (x, t) - b_S * v.2 (x, t)) ∂(Measure.dirac (euclidVec1 γ))) =
        fc t * (b_B * v.1 (euclidVec1 γ, t) - b_S * v.2 (euclidVec1 γ, t)) := by
    intro t
    have hcont_g : Continuous (fun x : EuclidSpace 1 ↦
        langmuirCoupling b_B b_S b_BS (u_B (x, t)) (u_S (x, t)) *
          (b_B * v.1 (x, t) - b_S * v.2 (x, t))) := by
      simp_rw [langmuirCoupling_def]
      have h_in : Continuous (fun x : EuclidSpace 1 ↦ (x, t)) :=
        continuous_id.prodMk continuous_const
      have c1 : Continuous (fun x : EuclidSpace 1 ↦ u_B (x, t)) := hu_B_t.continuous.comp h_in
      have c2 : Continuous (fun x : EuclidSpace 1 ↦ u_S (x, t)) := hu_S.continuous.comp h_in
      have c3 : Continuous (fun x : EuclidSpace 1 ↦ v.1 (x, t)) := hv₁_cont.comp h_in
      have c4 : Continuous (fun x : EuclidSpace 1 ↦ v.2 (x, t)) := hv₂_cont.comp h_in
      fun_prop
    exact integral_dirac' _ _ hcont_g.measurable.stronglyMeasurable
  rw [continuousSlabResidual_def]
  have hb_eq : (∫ t in Set.Icc t₀ t₁, ∫ x in {x : EuclidSpace 1 | x 0 ∈ Set.Ioc γ c},
      ((timePartial u_B (x, t) + ⟪(0 : EuclidSpace 1), spatialGrad (atTime u_B t) x⟫_ℝ) *
        v.1 (x, t) +
        k_B * ⟪spatialGrad (atTime u_B t) x, spatialGrad (atTime v.1 t) x⟫_ℝ)) =
      ∫ t in Set.Icc t₀ t₁, -(fc t * v.1 (euclidVec1 γ, t)) :=
    setIntegral_congr_fun measurableSet_Icc hbulk_slice
  have hs_eq : (∫ t in Set.Icc t₀ t₁, ∫ x,
      ((timePartial u_S (x, t) + ⟪(0 : EuclidSpace 1), spatialGrad (atTime u_S t) x⟫_ℝ +
          surfaceDiv (atTime intervalBulkOutwardNormal t)
            (atTime (0 : EuclidSpace 1 × ℝ → EuclidSpace 1) t) x * u_S (x, t)) * v.2 (x, t) +
        k_S * ⟪surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime u_S t) x,
          surfaceGrad (atTime intervalBulkOutwardNormal t) (atTime v.2 t) x⟫_ℝ)
      ∂(Measure.dirac (euclidVec1 γ))) =
      ∫ t in Set.Icc t₀ t₁, fc t * v.2 (euclidVec1 γ, t) :=
    setIntegral_congr_fun measurableSet_Icc hsurf_slice
  simp only [Pi.zero_apply] at hb_eq hs_eq ⊢
  rw [hb_eq, hs_eq]
  simp_rw [hcoupl_slice]
  rw [← integral_const_mul, ← integral_const_mul]
  let f1 : ℝ → ℝ := fun t ↦ b_B * -(fc t * v.1 (euclidVec1 γ, t))
  let f2 : ℝ → ℝ := fun t ↦ b_S * (fc t * v.2 (euclidVec1 γ, t))
  let f3 : ℝ → ℝ := fun t ↦ fc t * (b_B * v.1 (euclidVec1 γ, t) - b_S * v.2 (euclidVec1 γ, t))
  have hi1 : IntegrableOn f1 (Set.Icc t₀ t₁) :=
    (continuous_const.mul (hfc_cont.mul hv1_γ).neg).integrableOn_Icc
  have hi2 : IntegrableOn f2 (Set.Icc t₀ t₁) :=
    (continuous_const.mul (hfc_cont.mul hv2_γ)).integrableOn_Icc
  have hi3 : IntegrableOn f3 (Set.Icc t₀ t₁) :=
    (hfc_cont.mul ((continuous_const.mul hv1_γ).sub (continuous_const.mul hv2_γ))).integrableOn_Icc
  change (∫ t in Set.Icc t₀ t₁, f1 t) + (∫ t in Set.Icc t₀ t₁, f2 t) +
    (∫ t in Set.Icc t₀ t₁, f3 t) = 0
  have h12 : (∫ t in Set.Icc t₀ t₁, f1 t) + (∫ t in Set.Icc t₀ t₁, f2 t) =
      ∫ t in Set.Icc t₀ t₁, (f1 + f2) t := (integral_add hi1 hi2).symm
  have h123 : (∫ t in Set.Icc t₀ t₁, (f1 + f2) t) + (∫ t in Set.Icc t₀ t₁, f3 t) =
      ∫ t in Set.Icc t₀ t₁, (f1 + f2 + f3) t := (integral_add (hi1.add hi2) hi3).symm
  rw [h12, h123]
  have hzero : f1 + f2 + f3 = 0 := by
    ext t; simp [f1, f2, f3]; ring
  rw [hzero, Pi.zero_def, integral_zero]

private lemma deriv_totalMass_aux {a γ c T k_B k_S b_B b_S b_BS σ : ℝ}
    {u_B0 u_S0 : EuclidSpace 1 → ℝ} {u_B u_S : EuclidSpace 1 × ℝ → ℝ}
    {n_iface : EuclidSpace 1 × ℝ → EuclidSpace 1}
    (hγ : γ ∈ Set.Ioo a c) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hn_val : n_iface (euclidVec1 γ, t) = euclidVec1 σ)
    (hσ : σ ^ 2 = 1)
    (hsol : IsStrongCoupledSolution {x | x 0 ∈ Set.Icc a c}
      (fun _ ↦ {x | x 0 ∈ Set.Ioc γ c}) (fun _ ↦ {x | x 0 ∈ Set.Ico a γ})
      T k_B k_S b_B b_S b_BS 0 (intervalOuterNormal a c) n_iface u_B0 u_S0 u_B u_S)
    (hu_B_t : ContDiff ℝ 1 u_B) (hu_B_x : ContDiff ℝ 2 (atTime u_B t))
    (hu_S : ContDiff ℝ 1 u_S) :
    deriv (fun s : ℝ ↦ (∫ x in Set.Icc γ c, u_B (WithLp.toLp 2 ![x], s)) +
      u_S (WithLp.toLp 2 ![γ], s)) t =
      (1 + σ) * langmuirCoupling b_B b_S b_BS
        (u_B (WithLp.toLp 2 ![γ], t)) (u_S (WithLp.toLp 2 ![γ], t)) := by
  have hac : a < c := hγ.1.trans hγ.2
  let F : ℝ → ℝ → ℝ := fun s x ↦ u_B (euclidVec1 x, s)
  have hF_smooth : ContDiff ℝ 1 F.uncurry := by
    have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (euclidVec1 p.2, p.1)) :=
      (euclidSpace1Equiv.contDiff.comp contDiff_snd).prodMk contDiff_fst
    exact hu_B_t.comp hmap
  have hF_fderiv := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := t)
    (u := Set.univ) Filter.univ_mem isCompact_Icc (s := Set.Icc γ c)
    isCompact_Icc.measure_lt_top.ne Set.Subset.rfl hF_smooth.contDiffOn
  have hF_deriv : HasDerivAt (fun s ↦ ∫ x in Set.Icc γ c, u_B (euclidVec1 x, s))
      (∫ x in Set.Icc γ c, timePartial u_B (euclidVec1 x, t)) t := by
    have hd := hF_fderiv.hasDerivAt
    rw [ContinuousLinearMap.integral_apply] at hd
    · convert hd using 1
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      have hx_f : HasDerivAt (fun s ↦ u_B ((euclidVec1 x, t).1, s))
          (fderiv ℝ (fun s ↦ F s x) t 1) t := by
        have hdiff_s : DifferentiableAt ℝ (fun s ↦ F s x) t := by
          change DifferentiableAt ℝ (u_B ∘ fun s : ℝ ↦ (euclidVec1 x, s)) t
          exact (hu_B_t.differentiable (by norm_num) _).comp t
            ((differentiableAt_const _).prodMk differentiableAt_id)
        exact hdiff_s.hasFDerivAt.hasDerivAt
      exact (HasDerivAt.timePartial_eq hx_f).symm
    · have hcont_fd : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s ↦ F s x) t) := by
        let ι_t : ℝ →L[ℝ] EuclidSpace 1 × ℝ :=
          (0 : ℝ →L[ℝ] EuclidSpace 1).prod (ContinuousLinearMap.id ℝ ℝ)
        have hlin : ∀ x : ℝ, fderiv ℝ (fun s ↦ F s x) t =
            (fderiv ℝ u_B (euclidVec1 x, t)).comp ι_t := fun x ↦ by
          have hslice : HasFDerivAt (fun s : ℝ ↦ (euclidVec1 x, s)) ι_t t :=
            (hasFDerivAt_const (euclidVec1 x) t).prodMk (hasFDerivAt_id t)
          exact ((hu_B_t.differentiable (by norm_num) (euclidVec1 x, t)).hasFDerivAt.comp t
            hslice).fderiv
        simp_rw [hlin]
        have hc := hu_B_t.continuous_fderiv (by norm_num)
        exact (hc.comp (euclidSpace1Equiv.continuous.prodMk continuous_const)).clm_comp
          continuous_const
      exact hcont_fd.integrableOn_Icc
  have hS_deriv : HasDerivAt (fun s ↦ u_S (euclidVec1 γ, s))
      (timePartial u_S (euclidVec1 γ, t)) t := by
    have hd : DifferentiableAt ℝ (fun s ↦ u_S ((euclidVec1 γ, t).1, s)) t := by
      change DifferentiableAt ℝ (u_S ∘ fun s : ℝ ↦ (euclidVec1 γ, s)) t
      exact (hu_S.differentiable (by norm_num) (euclidVec1 γ, t)).comp t
        ((differentiableAt_const _).prodMk differentiableAt_id)
    exact hd.hasDerivAt.congr_deriv (HasDerivAt.timePartial_eq hd.hasDerivAt).symm
  have hsum_hd : HasDerivAt (fun s : ℝ ↦
      (∫ x in Set.Icc γ c, u_B (euclidVec1 x, s)) + u_S (euclidVec1 γ, s))
      ((∫ x in Set.Icc γ c, timePartial u_B (euclidVec1 x, t)) +
        timePartial u_S (euclidVec1 γ, t)) t := by
    convert hF_deriv.add hS_deriv using 1
  simp only [← euclidVec1_def]
  rw [hsum_hd.deriv, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hγ.2.le]
  let U : ℝ → ℝ := fun y ↦ atTime u_B t (euclidVec1 y)
  have hU : ContDiff ℝ 2 U := hu_B_x.comp euclidSpace1Equiv.contDiff
  have hU' : ContDiff ℝ 1 (deriv U) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) U from hU)).2.2
  have hint_eq : Set.EqOn (fun y : ℝ ↦ timePartial u_B (euclidVec1 y, t))
      (fun y : ℝ ↦ k_B * deriv (deriv U) y) (Set.uIoc γ c) := by
    rw [Set.uIoc_of_le hγ.2.le]
    intro y hy
    have hpde := hsol.bulk_pde ht (x := euclidVec1 y) hy
    rw [bulkConvDiffOp_def, spatialLaplacian_eq_iterated_deriv_euclidVec1] at hpde
    simp only [Pi.zero_apply, inner_zero_left, add_zero] at hpde
    linarith
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ hint_eq hy)]
  have hprim : ∀ y ∈ Set.uIcc γ c, HasDerivAt (fun z ↦ k_B * deriv U z)
      (k_B * deriv (deriv U) y) y := fun y _ ↦
    (hU'.differentiable (by norm_num) y).hasDerivAt.const_mul k_B
  have hcont_U'' : Continuous (fun y ↦ k_B * deriv (deriv U) y) :=
    continuous_const.mul hU'.continuous_deriv_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont_U''.intervalIntegrable γ c)]
  have hneum : k_B * deriv U c = 0 := by
    have hc_mem : euclidVec1 c ∈ frontier {x : EuclidSpace 1 | x 0 ∈ Set.Icc a c} := by
      rw [frontier_interval1D_Icc hac]; exact Or.inr rfl
    have hbc := hsol.outer_neumann ht hc_mem
    rw [normalFlux_def, PiLp.inner_apply, Fin.sum_univ_one] at hbc
    have hu_c := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime u_B t)) c
    have hout_c : ¬c ≤ (a + c) / 2 := by linarith
    simp only [ofLp_spatialGrad, hu_c, intervalOuterNormal, euclidVec1_apply_zero, hout_c,
      ↓reduceIte, RCLike.inner_apply, conj_trivial] at hbc
    linarith
  have hflux : -k_B * (deriv U γ * σ) =
      langmuirCoupling b_B b_S b_BS (u_B (euclidVec1 γ, t)) (u_S (euclidVec1 γ, t)) := by
    have hbc := hsol.iface_flux ht (mem_surfaceSlice_Ico_right hγ.1 t)
    rw [normalFlux_def, hn_val, PiLp.inner_apply, Fin.sum_univ_one] at hbc
    have hu_γ := congr_fun (coordPartial_eq_deriv_comp_euclidVec1 (φ := atTime u_B t)) γ
    simp only [ofLp_spatialGrad, hu_γ, ofLp_euclidVec1_zero, RCLike.inner_apply,
      conj_trivial] at hbc
    linarith
  have hsurf : timePartial u_S (euclidVec1 γ, t) =
      langmuirCoupling b_B b_S b_BS (u_B (euclidVec1 γ, t)) (u_S (euclidVec1 γ, t)) := by
    have hpde := hsol.surface_pde ht (mem_surfaceSlice_Ico_right hγ.1 t)
    have hw0 : atTime (0 : EuclidSpace 1 × ℝ → EuclidSpace 1) t = 0 := rfl
    have hlb0 : laplaceBeltrami (atTime n_iface t) (atTime u_S t) (euclidVec1 γ) = 0 := by
      rw [laplaceBeltrami_def, surfaceDiv_eq_trace]
      have hP0 : surfaceProjMatrix (atTime n_iface t (euclidVec1 γ)) = 0 := by
        ext i j; fin_cases i; fin_cases j
        change surfaceProjMatrix (atTime n_iface t (euclidVec1 γ)) 0 0 = 0
        rw [atTime_apply, hn_val, surfaceProjMatrix_apply]
        simp only [↓reduceIte, euclidVec1_apply_zero]
        linear_combination -hσ
      rw [hP0, mul_zero, Matrix.trace_zero]
    rw [surfaceConvDiffOp_def] at hpde
    simp only [Pi.zero_apply, inner_zero_left, add_zero, hw0, surfaceDiv_zero, zero_mul, hlb0,
      mul_zero, sub_zero] at hpde
    exact hpde
  have hderivUγ : k_B * deriv U γ =
      -σ * langmuirCoupling b_B b_S b_BS (u_B (euclidVec1 γ, t)) (u_S (euclidVec1 γ, t)) := by
    linear_combination -σ * hflux - (k_B * deriv U γ) * hσ
  rw [hneum, hderivUγ, hsurf]; ring

/-- **Exact total mass conservation under the bulk-outward normal**: on $[a, c] \subseteq
\mathbb{R}^1$ split at $\gamma \in (a, c)$ into $\Omega_2 = [a, \gamma)$ and bulk
$\Omega_1 = (\gamma, c]$ with $\vec{w} = 0$ and **bulk-outward** unit normal
`intervalBulkOutwardNormal` ($-e_0$), the total species mass
$\int_\gamma^c u_B(x, s)\, dx + u_S(\gamma, s)$ has zero time derivative at every $t \in (0, T]$. -/
theorem deriv_totalMass_eq_zero_of_bulkOutward {a γ c T k_B k_S b_B b_S b_BS : ℝ}
    {u_B0 u_S0 : EuclidSpace 1 → ℝ} {u_B u_S : EuclidSpace 1 × ℝ → ℝ}
    (hγ : γ ∈ Set.Ioo a c) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hsol : IsStrongCoupledSolution {x | x 0 ∈ Set.Icc a c}
      (fun _ ↦ {x | x 0 ∈ Set.Ioc γ c}) (fun _ ↦ {x | x 0 ∈ Set.Ico a γ})
      T k_B k_S b_B b_S b_BS 0 (intervalOuterNormal a c) intervalBulkOutwardNormal
      u_B0 u_S0 u_B u_S)
    (hu_B_t : ContDiff ℝ 1 u_B) (hu_B_x : ContDiff ℝ 2 (atTime u_B t))
    (hu_S : ContDiff ℝ 1 u_S) :
    deriv (fun s : ℝ ↦ (∫ x in Set.Icc γ c, u_B (WithLp.toLp 2 ![x], s)) +
      u_S (WithLp.toLp 2 ![γ], s)) t = 0 := by
  have h := deriv_totalMass_aux hγ ht (σ := -1) rfl (by norm_num) hsol hu_B_t hu_B_x hu_S
  simpa using h

/-- **Spurious mass creation under the $\Omega_2$-outward normal**: under
`-intervalBulkOutwardNormal` ($+e_0$, pointing outward from $\Omega_2 = [a, \gamma)$), the time
derivative of total species mass equals $2 f_{\mathrm{coupl}}(\gamma, t)$ instead of $0$. -/
theorem deriv_totalMass_eq_two_mul_coupling_of_interiorOutward {a γ c T k_B k_S b_B b_S b_BS : ℝ}
    {u_B0 u_S0 : EuclidSpace 1 → ℝ} {u_B u_S : EuclidSpace 1 × ℝ → ℝ}
    (hγ : γ ∈ Set.Ioo a c) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hsol : IsStrongCoupledSolution {x | x 0 ∈ Set.Icc a c}
      (fun _ ↦ {x | x 0 ∈ Set.Ioc γ c}) (fun _ ↦ {x | x 0 ∈ Set.Ico a γ})
      T k_B k_S b_B b_S b_BS 0 (intervalOuterNormal a c)
      (fun p ↦ -intervalBulkOutwardNormal p) u_B0 u_S0 u_B u_S)
    (hu_B_t : ContDiff ℝ 1 u_B) (hu_B_x : ContDiff ℝ 2 (atTime u_B t))
    (hu_S : ContDiff ℝ 1 u_S) :
    deriv (fun s : ℝ ↦ (∫ x in Set.Icc γ c, u_B (WithLp.toLp 2 ![x], s)) +
      u_S (WithLp.toLp 2 ![γ], s)) t =
      2 * langmuirCoupling b_B b_S b_BS
        (u_B (WithLp.toLp 2 ![γ], t)) (u_S (WithLp.toLp 2 ![γ], t)) := by
  have hn : (-intervalBulkOutwardNormal (euclidVec1 γ, t)) = euclidVec1 1 := by
    simp [intervalBulkOutwardNormal]
  have h := deriv_totalMass_aux hγ ht (σ := 1) hn (by norm_num) hsol hu_B_t hu_B_x hu_S
  norm_num at h; exact h
end Papers.arxiv_2401_07807
