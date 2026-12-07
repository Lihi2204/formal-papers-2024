module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v3), https://arxiv.org/abs/2405.20006v3. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Tracer Transport Equations and Analytical Test Suite

This module formalizes under standard Lean axioms the continuous tracer transport equations and
the two- and three-dimensional analytical benchmark test suite used to evaluate the SWIFT
(Splitting With Improved FFSL for Tracers) transport scheme on Euclidean space
`EuclideanSpace ℝ (Fin d)`.

First, using the canonical spatial divergence operator `TauCeti.PDE.spatialDiv`, we define the
directional advection operator `directionalAdvect` and the space-time conservative and advective
transport operators `conservativeTransportOp` and `advectiveTransportOp`. Using
`TauCeti.PDE.spatialDiv_smul`, we prove the exact space-time Leibniz decomposition linking the
conservative transport of a tracer mass density $\rho m$ to the conservative transport of the
reference dry density $\rho$ and the advective transport of the mixing ratio $m$. From this
identity we deduce both the forward equivalence (conservative $\rho$ and advective $m$ imply
conservative $\rho m$) and its converse wherever $\rho \ne 0$, together with continuous
divergence-linearity (preservation of spatially constant densities under divergence-free flow) and
constant-mixing-ratio consistency.

Second, we formalize the complete two-dimensional and three-dimensional analytical test suite:
- Benchmark domain length ($1000\text{ m}$), final simulation time ($100\text{ s}$), and background
  wind speed ($10\text{ m s}^{-1}$), together with the moving frame coordinate `movingCoord`.
- Smooth doubly-periodic sinusoidal initial density (`test2DVaryingDensity`, `swiftTest2DDensity`)
  and tracer (`test2DSineTracer`, `swiftTest2DSineTracer`), proving periodicity, smoothness, tight
  extrema bounds ($[3/5, 1]$ and $[0, 1]$), and explicit attainment of all extrema on
  $[-500, 500]^2$.
- Zalesak-type slotted cylinder initial tracer (`test2DSlottedCylinders`,
  `swiftTest2DSlottedCylinders`), proving exact bounds $[0, 1]$ and explicit attainment inside the
  unslotted cylinder, inside the carved slot, and in the exterior background.
- Constant background velocity (`test2DConstWind`, `swiftTest2DConstWind`), proving exact spatial
  incompressibility, the exact travelling-wave solution $q(t, x) = q_0(x - t \mathbf{u})$ of both
  conservative and advective transport, and exact return to $q_0$ after one period $T = L / u_0$.
- Skamarock–Kent non-divergent deformational velocity (`test2DNonDivDeformWind`,
  `swiftTest2DNonDivDeformWind`), proving its general divergence formula, exact pointwise
  incompressibility $\nabla \cdot \mathbf{u} = 0$ on square domains $L_x = L_y$, consequent
  preservation of arbitrary constant densities, and zero net deformational time integral
  $\int_0^T \cos(\pi t / T)\,dt = 0$.
- Divergent deformational velocity (`test2DDivDeformWind`, `swiftTest2DDivDeformWind`), deriving
  its closed-form spatial divergence and proving strict compressibility ($\nabla \cdot \mathbf{u} =
  \pi / 100 \ne 0$ at $t = 0$, $x = (-250, -250)$).
- Three-dimensional linear density (`test3DLinearDensity`, `swiftTest3DDensity`), step-function
  tracer (`test3DStepTracer`, `swiftTest3DStepTracer`), and Skamarock three-dimensional
  deformational wind (`test3DSkamarockWind`, `swiftTest3DSkamarockWind`), proving tight bounds,
  extremum attainment, and exact vanishing vertical velocity (zero normal mass flux) at the rigid
  model bottom $z = 0$ and top $z = L_z$.

## Main declarations

- `Papers.arxiv_2405_20006.directionalAdvect`: directional advection $(\mathbf{u} \cdot \nabla) m$
  on `EuclideanSpace ℝ (Fin d)`, paired with `TauCeti.PDE.spatialDiv`.
- `Papers.arxiv_2405_20006.conservativeTransportOp`,
  `Papers.arxiv_2405_20006.advectiveTransportOp`,
  `Papers.arxiv_2405_20006.IsConservativeTransportSol`,
  `Papers.arxiv_2405_20006.IsAdvectiveTransportSol`:
  continuous conservative and advective transport operators and PDE solution predicates.
- `Papers.arxiv_2405_20006.conservativeTransportOp_mul`,
  `Papers.arxiv_2405_20006.isConservativeTransportSol_mul`,
  `Papers.arxiv_2405_20006.isAdvectiveTransportSol_of_conservative_mul`:
  space-time Leibniz identity and equivalence between advective mixing-ratio transport and
  conservative tracer-density transport.
- `Papers.arxiv_2405_20006.conservativeTransportOp_spatiallyConst`,
  `Papers.arxiv_2405_20006.isConservativeTransportSol_const_iff`,
  `Papers.arxiv_2405_20006.isConservativeTransportSol_mul_const_iff`:
  continuous divergence-linearity and constant-mixing-ratio consistency.
- `Papers.arxiv_2405_20006.swiftTest2DDensity`,
  `Papers.arxiv_2405_20006.swiftTest2DSineTracer`,
  `Papers.arxiv_2405_20006.swiftTest2DSlottedCylinders`:
  two-dimensional benchmark initial fields and sharp extremum bounds.
- `Papers.arxiv_2405_20006.test2DConstWind`,
  `Papers.arxiv_2405_20006.isConservativeTransportSol_test2DConstWind`,
  `Papers.arxiv_2405_20006.test2DConstWind_sol_return`:
  constant-velocity analytical transport solution and full-period return.
- `Papers.arxiv_2405_20006.test2DNonDivDeformWind`,
  `Papers.arxiv_2405_20006.spatialDiv_test2DNonDivDeformWind_eq_zero`,
  `Papers.arxiv_2405_20006.integral_cos_deformTimeFactor`:
  exact spatial incompressibility and time-reversal integral of the non-divergent deformational
  wind.
- `Papers.arxiv_2405_20006.test2DDivDeformWind`,
  `Papers.arxiv_2405_20006.spatialDiv_test2DDivDeformWind_eq_len`,
  `Papers.arxiv_2405_20006.spatialDiv_swiftTest2DDivDeformWind_ne_zero`:
  closed-form divergence and concrete nonzero compressibility witness for the divergent
  deformational wind.
- `Papers.arxiv_2405_20006.swiftTest3DDensity`,
  `Papers.arxiv_2405_20006.swiftTest3DStepTracer`,
  `Papers.arxiv_2405_20006.test3DSkamarockWind_vertical_boundary`:
  three-dimensional initial fields and rigid-lid boundary condition $u^z = 0$ at $z \in \{0, L_z\}$.

## Source correspondence

- Section 1.1:
  `directionalAdvect`, `conservativeTransportOp`, `advectiveTransportOp`,
  `IsConservativeTransportSol`, `IsAdvectiveTransportSol`, `conservativeTransportOp_mul`,
  `isConservativeTransportSol_mul`, `isAdvectiveTransportSol_of_conservative_mul`,
  `conservativeTransportOp_spatiallyConst`, `isConservativeTransportSol_const_iff`,
  `isConservativeTransportSol_const_of_div_zero`, `isConservativeTransportSol_mul_const`,
  `isConservativeTransportSol_mul_const_iff` (stated on `TauCeti.PDE.spatialDiv`).
- Section 4 & Appendix B.1:
  `testDomainLength`, `testFinalTime`, `testBaseWind`, `test2DVaryingDensity`,
  `swiftTest2DDensity`, `test2DSineTracer`, `swiftTest2DSineTracer`, `test2DSlottedCylinders`,
  `swiftTest2DSlottedCylinders`, `movingCoord`, `test2DConstWind`, `swiftTest2DConstWind`,
  `test2DNonDivDeformWind`, `swiftTest2DNonDivDeformWind`, `test2DDivDeformWind`,
  `swiftTest2DDivDeformWind`, and their associated periodicity, bound, divergence, and analytical
  solution theorems.
- Section 5.3 & Appendix B.2:
  `test3DLinearDensity`, `swiftTest3DDensity`, `test3DStepTracer`, `swiftTest3DStepTracer`,
  `test3DSkamarockWind`, `swiftTest3DSkamarockWind`, and their bound and boundary-flux theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open scoped BigOperators
open PaperLib.Analysis.PDE (spatialDiv spatialGrad partialDeriv)

/-! ### Internal Calculus Helpers on `EuclideanSpace ℝ (Fin d)` -/

private theorem fderiv_real_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hg : DifferentiableAt ℝ g x
    · exact fderiv_const_mul hg c
    · have hcg : ¬ DifferentiableAt ℝ (fun y ↦ c * g y) x := by
        intro h
        apply hg
        have h' := h.const_mul c⁻¹
        simpa [inv_mul_cancel_left₀ hc] using h'
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hcg,
        smul_zero]

private theorem sum_smul_single_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  simp [Pi.single_apply]

private theorem fderiv_apply_single_of_hasDerivAt {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) (i : Fin d) {r : ℝ}
    (hr : HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i (1 : ℝ))) r 0) :
    fderiv ℝ g x (EuclideanSpace.single i 1) = r := by
  have hc : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hg0 : HasFDerivAt g (fderiv ℝ g x)
      (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt 0 hc).unique hr

private theorem differentiable_coord {d : ℕ} (i : Fin d) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  fun x ↦ (PiLp.hasFDerivAt_apply 2 x i).differentiableAt

private theorem spatialDiv_const_zero {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  simp [PaperLib.Analysis.PDE.spatialDiv_apply, PaperLib.Analysis.PDE.partialDeriv_apply]

private theorem spatialDiv_const_smul {d : ℕ} (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  simp only [PaperLib.Analysis.PDE.spatialDiv_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    PiLp.smul_apply, smul_eq_mul, fderiv_real_const_mul, FunLike.coe_smul, Pi.smul_apply,
    Finset.mul_sum]

/-! ### Continuous Conservative and Advective Transport Operators -/

/-- Directional advection operator $(\mathbf{u}(x) \cdot \nabla) m(x) =
\sum_{i=0}^{d-1} u_i(x) \partial_{x_i} m(x)$ applied to a scalar field on $d$-dimensional
Euclidean space. -/
noncomputable def directionalAdvect {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, u x i * fderiv ℝ m x (EuclideanSpace.single i 1)

theorem directionalAdvect_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect u m x =
      ∑ i : Fin d, u x i * fderiv ℝ m x (EuclideanSpace.single i 1) :=
  rfl

@[simp]
theorem directionalAdvect_const {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect u (fun _ ↦ c) x = 0 := by
  simp [directionalAdvect]

@[simp, grind =]
theorem directionalAdvect_zero_left {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) m x = 0 := by
  simp [directionalAdvect]

@[simp]
theorem directionalAdvect_const_mul {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect u (fun y ↦ c * m y) x = c * directionalAdvect u m x := by
  simp only [directionalAdvect, fderiv_real_const_mul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem directionalAdvect_mul_const {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect u (fun y ↦ m y * c) x = directionalAdvect u m x * c := by
  simpa only [mul_comm] using directionalAdvect_const_mul u c m x

/-- Directional advection evaluated at a point coincides with applying the Fréchet derivative of
the scalar field to the local velocity vector. -/
theorem directionalAdvect_eq_fderiv_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    directionalAdvect u m x = fderiv ℝ m x (u x) := by
  have hsum : fderiv ℝ m x (u x) =
      ∑ i : Fin d, u x i * fderiv ℝ m x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← sum_smul_single_eq (u x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  exact hsum.symm

/-- Leibniz rule for directional advection of a product of two differentiable scalar fields. -/
theorem directionalAdvect_mul {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {q m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q x) (hm : DifferentiableAt ℝ m x) :
    directionalAdvect u (fun y ↦ q y * m y) x =
      m x * directionalAdvect u q x + q x * directionalAdvect u m x := by
  simp only [directionalAdvect_eq_fderiv_apply]
  rw [fderiv_fun_mul hq hm]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem inner_spatialGrad_eq_directionalAdvect {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (spatialGrad q x) (u x) = directionalAdvect u q x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PaperLib.Analysis.PDE.spatialGrad_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, directionalAdvect]

private theorem spatialDiv_smul_eq_advect {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq : DifferentiableAt ℝ q x) (hu : DifferentiableAt ℝ u x) :
    spatialDiv (fun y ↦ q y • u y) x = directionalAdvect u q x + q x * spatialDiv u x := by
  rw [PaperLib.Analysis.PDE.spatialDiv_smul hq hu, inner_spatialGrad_eq_directionalAdvect]

/-- Continuous conservative transport differential operator
$\partial_t \rho(t, x) + \nabla \cdot (\rho(t, \cdot) \mathbf{u}(t, \cdot))(x)$. -/
noncomputable def conservativeTransportOp {d : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x

theorem conservativeTransportOp_def {d : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    conservativeTransportOp ρ u t x =
      deriv (fun s ↦ ρ s x) t + spatialDiv (fun y ↦ ρ t y • u t y) x :=
  rfl

/-- Continuous advective transport differential operator
$\partial_t m(t, x) + (\mathbf{u}(t, x) \cdot \nabla) m(t, \cdot)(x)$. -/
noncomputable def advectiveTransportOp {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ m s x) t + directionalAdvect (u t) (m t) x

theorem advectiveTransportOp_def {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectiveTransportOp m u t x =
      deriv (fun s ↦ m s x) t + directionalAdvect (u t) (m t) x :=
  rfl

/-- Predicate stating that a space-time density field $\rho$ satisfies the conservative transport
equation $\partial_t \rho + \nabla \cdot (\rho \mathbf{u}) = 0$ everywhere. -/
def IsConservativeTransportSol {d : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t x, conservativeTransportOp ρ u t x = 0

@[simp, grind =]
theorem isConservativeTransportSol_iff {d : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsConservativeTransportSol ρ u ↔ ∀ t x, conservativeTransportOp ρ u t x = 0 :=
  Iff.rfl

/-- Predicate stating that a space-time mixing-ratio field $m$ satisfies the advective transport
equation $\partial_t m + (\mathbf{u} \cdot \nabla) m = 0$ everywhere. -/
def IsAdvectiveTransportSol {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t x, advectiveTransportOp m u t x = 0

@[simp, grind =]
theorem isAdvectiveTransportSol_iff {d : ℕ}
    (m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAdvectiveTransportSol m u ↔ ∀ t x, advectiveTransportOp m u t x = 0 :=
  Iff.rfl

/-- Space-time Leibniz identity decomposing the conservative transport operator of a product
$\rho m$ into conservative transport of $\rho$ and advective transport of $m$:
$\partial_t (\rho m) + \nabla \cdot (\rho m \mathbf{u}) =
m (\partial_t \rho + \nabla \cdot (\rho \mathbf{u})) +
\rho (\partial_t m + (\mathbf{u} \cdot \nabla) m)$. -/
theorem conservativeTransportOp_mul {d : ℕ}
    {ρ m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hm_t : DifferentiableAt ℝ (fun s ↦ m s x) t)
    (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hm_x : DifferentiableAt ℝ (m t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) :
    conservativeTransportOp (fun s y ↦ ρ s y * m s y) u t x =
      m t x * conservativeTransportOp ρ u t x + ρ t x * advectiveTransportOp m u t x := by
  simp only [conservativeTransportOp, advectiveTransportOp]
  rw [deriv_fun_mul hρ_t hm_t, spatialDiv_smul_eq_advect (hρ_x.fun_mul hm_x) hu_x,
    spatialDiv_smul_eq_advect hρ_x hu_x, directionalAdvect_mul (u t) hρ_x hm_x]
  ring

/-- If a reference density $\rho$ satisfies conservative transport and a tracer mixing ratio $m$
satisfies advective transport, then the tracer mass density $\rho m$ satisfies conservative
transport. -/
theorem isConservativeTransportSol_mul {d : ℕ}
    {ρ m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : IsConservativeTransportSol ρ u)
    (hm : IsAdvectiveTransportSol m u)
    (hρ_t : ∀ x, Differentiable ℝ (fun s ↦ ρ s x))
    (hm_t : ∀ x, Differentiable ℝ (fun s ↦ m s x))
    (hρ_x : ∀ t, Differentiable ℝ (ρ t))
    (hm_x : ∀ t, Differentiable ℝ (m t))
    (hu_x : ∀ t, Differentiable ℝ (u t)) :
    IsConservativeTransportSol (fun t x ↦ ρ t x * m t x) u := by
  intro t x
  rw [conservativeTransportOp_mul (hρ_t x t) (hm_t x t) (hρ_x t x) (hm_x t x) (hu_x t x),
    hρ t x, hm t x]
  ring

/-- Converse tracer-density consistency: if both the reference density $\rho$ and the tracer mass
density $\rho m$ satisfy conservative transport and $\rho$ is everywhere nonzero, then the mixing
ratio $m$ satisfies advective transport. -/
theorem isAdvectiveTransportSol_of_conservative_mul {d : ℕ}
    {ρ m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : IsConservativeTransportSol ρ u)
    (hρm : IsConservativeTransportSol (fun t x ↦ ρ t x * m t x) u)
    (hρ_t : ∀ x, Differentiable ℝ (fun s ↦ ρ s x))
    (hm_t : ∀ x, Differentiable ℝ (fun s ↦ m s x))
    (hρ_x : ∀ t, Differentiable ℝ (ρ t))
    (hm_x : ∀ t, Differentiable ℝ (m t))
    (hu_x : ∀ t, Differentiable ℝ (u t))
    (hρ_ne : ∀ t x, ρ t x ≠ 0) :
    IsAdvectiveTransportSol m u := by
  intro t x
  have hprod := conservativeTransportOp_mul
    (hρ_t x t) (hm_t x t) (hρ_x t x) (hm_x t x) (hu_x t x)
  rw [hρm t x, hρ t x, mul_zero, zero_add] at hprod
  exact (mul_eq_zero.mp hprod.symm).resolve_left (hρ_ne t x)

/-- Continuous divergence-linearity: when $\rho(t, \cdot) \equiv K$ is spatially constant at time
$t$, the conservative transport operator reduces to $\partial_t \rho + K (\nabla \cdot \mathbf{u})$,
whose spatial increment is linear in $\nabla \cdot \mathbf{u}$. -/
theorem conservativeTransportOp_spatiallyConst {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (x : EuclideanSpace ℝ (Fin d)) {K : ℝ}
    (hρ : ρ t = fun _ ↦ K) :
    conservativeTransportOp ρ u t x = deriv (fun s ↦ ρ s x) t + K * spatialDiv (u t) x := by
  simp only [conservativeTransportOp, hρ, spatialDiv_const_smul]

@[simp]
theorem conservativeTransportOp_const {d : ℕ}
    (K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    conservativeTransportOp (fun _ _ ↦ K) u t x = K * spatialDiv (u t) x := by
  simp only [conservativeTransportOp, deriv_const, zero_add, spatialDiv_const_smul]

/-- A space-time constant density $K$ satisfies conservative transport if and only if
$K (\nabla \cdot \mathbf{u}) = 0$ everywhere. -/
theorem isConservativeTransportSol_const_iff {d : ℕ}
    (K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsConservativeTransportSol (fun _ _ ↦ K) u ↔ ∀ t x, K * spatialDiv (u t) x = 0 := by
  simp [IsConservativeTransportSol]

/-- Constancy under incompressible flow: when $\nabla \cdot \mathbf{u} = 0$ everywhere, every
space-time constant density field satisfies conservative transport. -/
theorem isConservativeTransportSol_const_of_div_zero {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiv : ∀ t x, spatialDiv (u t) x = 0) (K : ℝ) :
    IsConservativeTransportSol (fun _ _ ↦ K) u := by
  rw [isConservativeTransportSol_const_iff]
  intro t x
  rw [hdiv t x, mul_zero]

@[simp]
theorem advectiveTransportOp_const {d : ℕ}
    (K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectiveTransportOp (fun _ _ ↦ K) u t x = 0 := by
  simp [advectiveTransportOp]

/-- Every constant mixing ratio $m \equiv K$ satisfies the advective transport equation
independently of the velocity field $\mathbf{u}$. -/
theorem isAdvectiveTransportSol_const {d : ℕ}
    (K : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAdvectiveTransportSol (fun _ _ ↦ K) u := by
  intro t x
  simp

@[simp]
theorem conservativeTransportOp_mul_const {d : ℕ}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    conservativeTransportOp (fun s y ↦ ρ s y * K) u t x =
      conservativeTransportOp ρ u t x * K := by
  have hsmul : (fun y ↦ (ρ t y * K) • u t y) = fun y ↦ K • (ρ t y • u t y) := by
    ext y i
    simp [mul_comm, mul_assoc]
  simp only [conservativeTransportOp, deriv_mul_const_field, hsmul, spatialDiv_const_smul]
  ring

@[simp]
theorem conservativeTransportOp_const_mul {d : ℕ}
    (K : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    conservativeTransportOp (fun s y ↦ K * ρ s y) u t x =
      K * conservativeTransportOp ρ u t x := by
  simpa only [mul_comm] using conservativeTransportOp_mul_const ρ K u t x

/-- Continuous consistency of tracer transport: if $\rho$ satisfies conservative transport, then
for any constant mixing ratio $m \equiv K$ the tracer density $\rho K$ satisfies conservative
transport independently of the flow. -/
theorem isConservativeTransportSol_mul_const {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : IsConservativeTransportSol ρ u) (K : ℝ) :
    IsConservativeTransportSol (fun t x ↦ ρ t x * K) u := by
  intro t x
  simp [hρ t x]

/-- For a nonzero constant mixing ratio $K \ne 0$, conservative transport of $\rho K$ is equivalent
to conservative transport of $\rho$. -/
theorem isConservativeTransportSol_mul_const_iff {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : ℝ} (hK : K ≠ 0) :
    IsConservativeTransportSol (fun t x ↦ ρ t x * K) u ↔ IsConservativeTransportSol ρ u := by
  simp [IsConservativeTransportSol, hK]

/-! ### Two-Dimensional Analytical Benchmark Suite -/

/-- Benchmark domain length $L = 1000\text{ m}$ used across the two- and three-dimensional SWIFT
test suite. -/
def testDomainLength : ℝ := 1000

theorem testDomainLength_def : testDomainLength = 1000 := rfl

/-- Benchmark final simulation time $T = 100\text{ s}$. -/
def testFinalTime : ℝ := 100

theorem testFinalTime_def : testFinalTime = 100 := rfl

/-- Benchmark background wind velocity magnitude $u_0 = 10\text{ m s}^{-1}$. -/
def testBaseWind : ℝ := 10

theorem testBaseWind_def : testBaseWind = 10 := rfl

/-- Smooth doubly-periodic two-dimensional varying initial density
$\rho(x, y) = \rho_{\mathrm{ref}} + \rho_{\mathrm{mag}} \sin(2\pi x / L_x) \sin(2\pi y / L_y)$. -/
noncomputable def test2DVaryingDensity (ρRef ρMag Lx Ly : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρRef + ρMag * Real.sin (2 * Real.pi * x 0 / Lx) * Real.sin (2 * Real.pi * x 1 / Ly)

theorem test2DVaryingDensity_def (ρRef ρMag Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    test2DVaryingDensity ρRef ρMag Lx Ly x =
      ρRef + ρMag * Real.sin (2 * Real.pi * x 0 / Lx) * Real.sin (2 * Real.pi * x 1 / Ly) :=
  rfl

/-- Concrete two-dimensional SWIFT varying initial density with $\rho_{\mathrm{ref}} = 4/5$,
$\rho_{\mathrm{mag}} = 1/5$, and $L_x = L_y = 1000\text{ m}$. -/
noncomputable def swiftTest2DDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  test2DVaryingDensity (4 / 5) (1 / 5) testDomainLength testDomainLength x

theorem swiftTest2DDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    swiftTest2DDensity x =
      test2DVaryingDensity (4 / 5) (1 / 5) testDomainLength testDomainLength x :=
  rfl

/-- Periodicity of `test2DVaryingDensity` under horizontal translation by $L_x$ in the first
coordinate. -/
theorem test2DVaryingDensity_periodic_x (ρRef ρMag : ℝ) {Lx : ℝ} (Ly : ℝ) (hLx : Lx ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    test2DVaryingDensity ρRef ρMag Lx Ly (x + Lx • EuclideanSpace.single 0 1) =
      test2DVaryingDensity ρRef ρMag Lx Ly x := by
  let y : EuclideanSpace ℝ (Fin 2) := x + Lx • EuclideanSpace.single 0 1
  change test2DVaryingDensity ρRef ρMag Lx Ly y = test2DVaryingDensity ρRef ρMag Lx Ly x
  have hy0 : y 0 = x 0 + Lx := by simp [y]
  have hy1 : y 1 = x 1 := by simp [y]
  have harg : 2 * Real.pi * (x 0 + Lx) / Lx = 2 * Real.pi * x 0 / Lx + 2 * Real.pi := by
    field_simp [hLx]
  rw [test2DVaryingDensity_def, test2DVaryingDensity_def, hy0, hy1, harg, Real.sin_add_two_pi]

/-- Periodicity of `test2DVaryingDensity` under horizontal translation by $L_y$ in the second
coordinate. -/
theorem test2DVaryingDensity_periodic_y (ρRef ρMag Lx : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    test2DVaryingDensity ρRef ρMag Lx Ly (x + Ly • EuclideanSpace.single 1 1) =
      test2DVaryingDensity ρRef ρMag Lx Ly x := by
  let y : EuclideanSpace ℝ (Fin 2) := x + Ly • EuclideanSpace.single 1 1
  change test2DVaryingDensity ρRef ρMag Lx Ly y = test2DVaryingDensity ρRef ρMag Lx Ly x
  have hy0 : y 0 = x 0 := by simp [y]
  have hy1 : y 1 = x 1 + Ly := by simp [y]
  have harg : 2 * Real.pi * (x 1 + Ly) / Ly = 2 * Real.pi * x 1 / Ly + 2 * Real.pi := by
    field_simp [hLy]
  rw [test2DVaryingDensity_def, test2DVaryingDensity_def, hy0, hy1, harg, Real.sin_add_two_pi]

/-- Differentiability of the two-dimensional sinusoidal initial density field. -/
theorem differentiable_test2DVaryingDensity (ρRef ρMag Lx Ly : ℝ) :
    Differentiable ℝ (test2DVaryingDensity ρRef ρMag Lx Ly) := by
  unfold test2DVaryingDensity
  have h0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * x 0 / Lx)) := by
    have hlin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 0 / Lx) := by
      simpa only [div_eq_mul_inv] using
        ((differentiable_coord 0).const_mul (2 * Real.pi)).mul_const Lx⁻¹
    exact hlin.sin
  have h1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * x 1 / Ly)) := by
    have hlin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * x 1 / Ly) := by
      simpa only [div_eq_mul_inv] using
        ((differentiable_coord 1).const_mul (2 * Real.pi)).mul_const Ly⁻¹
    exact hlin.sin
  exact ((h0.const_mul ρMag).fun_mul h1).const_add ρRef

theorem differentiable_swiftTest2DDensity : Differentiable ℝ swiftTest2DDensity :=
  differentiable_test2DVaryingDensity _ _ _ _

private theorem abs_sin_mul_sin_le_one (a b : ℝ) :
    |Real.sin a * Real.sin b| ≤ 1 := by
  rw [abs_mul]
  calc |Real.sin a| * |Real.sin b|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one a) (Real.abs_sin_le_one b) (abs_nonneg _)
          zero_le_one
    _ = 1 := one_mul 1

/-- Sharp upper and lower bounds for `test2DVaryingDensity` when $\rho_{\mathrm{mag}} \ge 0$. -/
theorem test2DVaryingDensity_bounds (ρRef : ℝ) {ρMag : ℝ} (hMag : 0 ≤ ρMag) (Lx Ly : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ρRef - ρMag ≤ test2DVaryingDensity ρRef ρMag Lx Ly x ∧
      test2DVaryingDensity ρRef ρMag Lx Ly x ≤ ρRef + ρMag := by
  set s := Real.sin (2 * Real.pi * x 0 / Lx) * Real.sin (2 * Real.pi * x 1 / Ly)
  have habs : -1 ≤ s ∧ s ≤ 1 :=
    abs_le.mp (abs_sin_mul_sin_le_one (2 * Real.pi * x 0 / Lx) (2 * Real.pi * x 1 / Ly))
  have heq : test2DVaryingDensity ρRef ρMag Lx Ly x = ρRef + ρMag * s := by
    rw [test2DVaryingDensity_def]
    ring
  rw [heq]
  constructor <;> nlinarith [habs.1, habs.2]

/-- Exact range $[3/5, 1]$ (`[0.6, 1.0]`) of the SWIFT two-dimensional initial density field. -/
theorem swiftTest2DDensity_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    3 / 5 ≤ swiftTest2DDensity x ∧ swiftTest2DDensity x ≤ 1 := by
  have hb := test2DVaryingDensity_bounds (4 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
    testDomainLength testDomainLength x
  unfold swiftTest2DDensity
  constructor <;> linarith

/-- Explicit attainment of the global maximum $1$ of `swiftTest2DDensity` at $(250, 250) \in
[-500, 500]^2$. -/
theorem swiftTest2DDensity_at_max : swiftTest2DDensity !₂[250, 250] = 1 := by
  have harg : 2 * Real.pi * (250 : ℝ) / testDomainLength = Real.pi / 2 := by
    rw [testDomainLength_def]
    ring
  simp [swiftTest2DDensity, test2DVaryingDensity, harg, Real.sin_pi_div_two]
  norm_num

/-- Explicit attainment of the global minimum $3/5$ of `swiftTest2DDensity` at $(250, -250) \in
[-500, 500]^2$. -/
theorem swiftTest2DDensity_at_min : swiftTest2DDensity !₂[250, -250] = 3 / 5 := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[250, -250]
  change swiftTest2DDensity p = 3 / 5
  have hp0 : p 0 = 250 := rfl
  have hp1 : p 1 = -250 := rfl
  have harg1 : 2 * Real.pi * (250 : ℝ) / testDomainLength = Real.pi / 2 := by
    rw [testDomainLength_def]
    ring
  have harg2 : 2 * Real.pi * (-250 : ℝ) / testDomainLength = -(Real.pi / 2) := by
    rw [testDomainLength_def]
    ring
  rw [swiftTest2DDensity_def, test2DVaryingDensity_def, hp0, hp1, harg1, harg2, Real.sin_neg,
    Real.sin_pi_div_two]
  norm_num

/-- Existential witness that both extrema $3/5$ and $1$ of `swiftTest2DDensity` are attained inside
the benchmark domain $[-500, 500]^2$. -/
theorem swiftTest2DDensity_attains_extrema_in_domain :
    (∃ x : EuclideanSpace ℝ (Fin 2),
      (-500 ≤ x 0 ∧ x 0 ≤ 500) ∧ (-500 ≤ x 1 ∧ x 1 ≤ 500) ∧ swiftTest2DDensity x = 3 / 5) ∧
    (∃ x : EuclideanSpace ℝ (Fin 2),
      (-500 ≤ x 0 ∧ x 0 ≤ 500) ∧ (-500 ≤ x 1 ∧ x 1 ≤ 500) ∧ swiftTest2DDensity x = 1) :=
  ⟨⟨!₂[250, -250], by simp; norm_num, by simp; norm_num, swiftTest2DDensity_at_min⟩,
   ⟨!₂[250, 250], by simp; norm_num, by simp; norm_num, swiftTest2DDensity_at_max⟩⟩

/-- Smooth doubly-periodic two-dimensional sinusoidal tracer mixing ratio
$m(x, y) = m_{\mathrm{ref}} + m_{\mathrm{mag}} \sin(2\pi x / L_x) \sin(2\pi y / L_y)$. -/
noncomputable def test2DSineTracer (mRef mMag Lx Ly : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mRef + mMag * Real.sin (2 * Real.pi * x 0 / Lx) * Real.sin (2 * Real.pi * x 1 / Ly)

theorem test2DSineTracer_def (mRef mMag Lx Ly : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    test2DSineTracer mRef mMag Lx Ly x =
      mRef + mMag * Real.sin (2 * Real.pi * x 0 / Lx) * Real.sin (2 * Real.pi * x 1 / Ly) :=
  rfl

/-- Concrete two-dimensional SWIFT sinusoidal tracer used in the convergence tests
($m_{\mathrm{ref}} = m_{\mathrm{mag}} = 1/2$, $L_x = L_y = 1000\text{ m}$). -/
noncomputable def swiftTest2DSineTracer (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  test2DSineTracer (1 / 2) (1 / 2) testDomainLength testDomainLength x

theorem swiftTest2DSineTracer_def (x : EuclideanSpace ℝ (Fin 2)) :
    swiftTest2DSineTracer x =
      test2DSineTracer (1 / 2) (1 / 2) testDomainLength testDomainLength x :=
  rfl

theorem test2DSineTracer_periodic_x (mRef mMag : ℝ) {Lx : ℝ} (Ly : ℝ) (hLx : Lx ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    test2DSineTracer mRef mMag Lx Ly (x + Lx • EuclideanSpace.single 0 1) =
      test2DSineTracer mRef mMag Lx Ly x :=
  test2DVaryingDensity_periodic_x mRef mMag Ly hLx x

theorem test2DSineTracer_periodic_y (mRef mMag Lx : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    test2DSineTracer mRef mMag Lx Ly (x + Ly • EuclideanSpace.single 1 1) =
      test2DSineTracer mRef mMag Lx Ly x :=
  test2DVaryingDensity_periodic_y mRef mMag Lx hLy x

theorem differentiable_test2DSineTracer (mRef mMag Lx Ly : ℝ) :
    Differentiable ℝ (test2DSineTracer mRef mMag Lx Ly) :=
  differentiable_test2DVaryingDensity mRef mMag Lx Ly

theorem differentiable_swiftTest2DSineTracer : Differentiable ℝ swiftTest2DSineTracer :=
  differentiable_test2DSineTracer _ _ _ _

/-- Exact range $[0, 1]$ of `swiftTest2DSineTracer`. -/
theorem swiftTest2DSineTracer_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ swiftTest2DSineTracer x ∧ swiftTest2DSineTracer x ≤ 1 := by
  have hb := test2DVaryingDensity_bounds (1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    testDomainLength testDomainLength x
  unfold swiftTest2DSineTracer test2DSineTracer
  unfold test2DVaryingDensity at hb
  constructor <;> linarith

/-- Explicit attainment of the global maximum $1$ of `swiftTest2DSineTracer` at $(250, 250)$. -/
theorem swiftTest2DSineTracer_at_max : swiftTest2DSineTracer !₂[250, 250] = 1 := by
  have harg : 2 * Real.pi * (250 : ℝ) / testDomainLength = Real.pi / 2 := by
    rw [testDomainLength_def]
    ring
  simp [swiftTest2DSineTracer, test2DSineTracer, harg, Real.sin_pi_div_two]
  norm_num

/-- Explicit attainment of the global minimum $0$ of `swiftTest2DSineTracer` at $(250, -250)$. -/
theorem swiftTest2DSineTracer_at_min : swiftTest2DSineTracer !₂[250, -250] = 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[250, -250]
  change swiftTest2DSineTracer p = 0
  have hp0 : p 0 = 250 := rfl
  have hp1 : p 1 = -250 := rfl
  have harg1 : 2 * Real.pi * (250 : ℝ) / testDomainLength = Real.pi / 2 := by
    rw [testDomainLength_def]
    ring
  have harg2 : 2 * Real.pi * (-250 : ℝ) / testDomainLength = -(Real.pi / 2) := by
    rw [testDomainLength_def]
    ring
  rw [swiftTest2DSineTracer_def, test2DSineTracer_def, hp0, hp1, harg1, harg2, Real.sin_neg,
    Real.sin_pi_div_two]
  norm_num

/-- Radial distance $r = \sqrt{(x - x_c)^2 + (y - y_c)^2}$ from a cylinder centre $(x_c, y_c)$. -/
noncomputable def slottedCylinderRadius (xc yc : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((x 0 - xc) ^ 2 + (x 1 - yc) ^ 2)

theorem slottedCylinderRadius_def (xc yc : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slottedCylinderRadius xc yc x = Real.sqrt ((x 0 - xc) ^ 2 + (x 1 - yc) ^ 2) :=
  rfl

/-- `slottedCylinderRadius` coincides with the Euclidean metric distance `dist x !₂[xc, yc]`. -/
theorem slottedCylinderRadius_eq_dist (xc yc : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    slottedCylinderRadius xc yc x = dist x !₂[xc, yc] := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [slottedCylinderRadius, Real.dist_eq]

/-- Membership predicate for a single Zalesak slotted disc of centre $(x_c, y_c)$, radius $r_c$,
and upper vertical slot half-width $l_c$: inside the open disc $r < r_c$ outside the carved slot
$\{y > y_c \wedge |x - x_c| < l_c\}$. -/
def IsInSlottedDisc (xc yc rc lc : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  slottedCylinderRadius xc yc x < rc ∧ ¬ (yc < x 1 ∧ |x 0 - xc| < lc)

/-- Two-dimensional double slotted-cylinder initial tracer field with centres $(x_{c1}, y_c)$ and
$(x_{c2}, y_c)$, height $m_c$, cylinder radius $r_c$, and slot half-width $l_c$. -/
noncomputable def test2DSlottedCylinders (xc1 xc2 yc mc rc lc : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by
    classical
    exact if IsInSlottedDisc xc1 yc rc lc x ∨ IsInSlottedDisc xc2 yc rc lc x then mc else 0

/-- Concrete SWIFT two-dimensional slotted-cylinder initial tracer with centres $(-250, 0)$ and
$(250, 0)$, amplitude $m_c = 1$, radius $r_c = 160\text{ m}$, and slot half-width
$l_c = 25\text{ m}$. -/
noncomputable def swiftTest2DSlottedCylinders (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  test2DSlottedCylinders (-250) 250 0 1 160 25 x

theorem swiftTest2DSlottedCylinders_def (x : EuclideanSpace ℝ (Fin 2)) :
    swiftTest2DSlottedCylinders x = test2DSlottedCylinders (-250) 250 0 1 160 25 x :=
  rfl

/-- Nonnegativity and upper bound $m_c$ for `test2DSlottedCylinders` when $m_c \ge 0$. -/
theorem test2DSlottedCylinders_bounds (xc1 xc2 yc : ℝ) {mc : ℝ} (hmc : 0 ≤ mc) (rc lc : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ test2DSlottedCylinders xc1 xc2 yc mc rc lc x ∧
      test2DSlottedCylinders xc1 xc2 yc mc rc lc x ≤ mc := by
  classical
  unfold test2DSlottedCylinders
  split_ifs
  · exact ⟨hmc, le_rfl⟩
  · exact ⟨le_rfl, hmc⟩

/-- Exact range $[0, 1]$ of `swiftTest2DSlottedCylinders`. -/
theorem swiftTest2DSlottedCylinders_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ swiftTest2DSlottedCylinders x ∧ swiftTest2DSlottedCylinders x ≤ 1 :=
  test2DSlottedCylinders_bounds (-250) 250 0 zero_le_one 160 25 x

/-- Explicit attainment of $1$ inside the unslotted lower half of the first cylinder
$(-250, -50) \in [-500, 500]^2$. -/
theorem swiftTest2DSlottedCylinders_at_interior :
    swiftTest2DSlottedCylinders !₂[-250, -50] = 1 := by
  classical
  unfold swiftTest2DSlottedCylinders test2DSlottedCylinders
  rw [ite_eq_left_iff]
  intro hnot
  exfalso
  apply hnot
  left
  refine ⟨?_, ?_⟩
  · have hrad : slottedCylinderRadius (-250) 0 !₂[-250, -50] = 50 := by
      unfold slottedCylinderRadius
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      simp
    linarith
  · rintro ⟨hy, -⟩
    simp at hy
    linarith

/-- Explicit attainment of $0$ inside the carved slot $(-250, 50)$ of the first cylinder. -/
theorem swiftTest2DSlottedCylinders_at_slot :
    swiftTest2DSlottedCylinders !₂[-250, 50] = 0 := by
  classical
  unfold swiftTest2DSlottedCylinders test2DSlottedCylinders
  rw [ite_eq_right_iff]
  rintro (h1 | h2)
  · exfalso
    apply h1.2
    refine ⟨by simp, ?_⟩
    simp
  · exfalso
    have hrad : (160 : ℝ) ≤ slottedCylinderRadius 250 0 !₂[-250, 50] := by
      unfold slottedCylinderRadius
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      simp
      norm_num
    linarith [h2.1]

/-- Explicit attainment of $0$ at the domain origin $(0, 0)$ outside both cylinders. -/
theorem swiftTest2DSlottedCylinders_at_origin :
    swiftTest2DSlottedCylinders !₂[0, 0] = 0 := by
  classical
  unfold swiftTest2DSlottedCylinders test2DSlottedCylinders
  rw [ite_eq_right_iff]
  rintro (h1 | h2)
  · exfalso
    have hrad : slottedCylinderRadius (-250) 0 !₂[0, 0] = 250 := by
      unfold slottedCylinderRadius
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      simp
    linarith [h1.1]
  · exfalso
    have hrad : slottedCylinderRadius 250 0 !₂[0, 0] = 250 := by
      unfold slottedCylinderRadius
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      simp
    linarith [h2.1]

/-! ### Moving Coordinate and Test 1: Constant Velocity Transport -/

/-- Advected moving-frame coordinate $z' = (z + L / 2) - u_0 t$ used in the deformational wind
fields. -/
noncomputable def movingCoord (u0 L : ℝ) (t z : ℝ) : ℝ :=
  (z + L / 2) - u0 * t

theorem movingCoord_def (u0 L t z : ℝ) :
    movingCoord u0 L t z = (z + L / 2) - u0 * t :=
  rfl

theorem hasDerivAt_movingCoord_space (u0 L t z : ℝ) :
    HasDerivAt (fun w ↦ movingCoord u0 L t w) 1 z := by
  unfold movingCoord
  exact ((hasDerivAt_id z).add_const (L / 2)).sub_const (u0 * t)

theorem hasDerivAt_movingCoord_time (u0 L t z : ℝ) :
    HasDerivAt (fun s ↦ movingCoord u0 L s z) (-u0) t := by
  unfold movingCoord
  have hmul : HasDerivAt (fun s : ℝ ↦ u0 * s) u0 t := by
    simpa using (hasDerivAt_id t).const_mul u0
  exact hmul.const_sub (z + L / 2)

/-- Two-dimensional constant background wind velocity $\mathbf{u}(t, x) = (u^x, u^y)$. -/
noncomputable def test2DConstWind (ux uy : ℝ)
    (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[ux, uy]

theorem test2DConstWind_def (ux uy t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    test2DConstWind ux uy t x = !₂[ux, uy] :=
  rfl

/-- Concrete SWIFT two-dimensional constant wind $\mathbf{u} = (10, 10)\text{ m s}^{-1}$. -/
noncomputable def swiftTest2DConstWind :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  test2DConstWind testBaseWind testBaseWind

theorem swiftTest2DConstWind_def :
    swiftTest2DConstWind = test2DConstWind testBaseWind testBaseWind :=
  rfl

/-- Exact spatial incompressibility $\nabla \cdot \mathbf{u} = 0$ of the constant wind field. -/
theorem spatialDiv_test2DConstWind (ux uy t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (test2DConstWind ux uy t) x = 0 :=
  spatialDiv_const_zero !₂[ux, uy] x

/-- Exact analytical travelling-wave solution $q(t, x) = q_0(x - t \mathbf{v})$ of the
$d$-dimensional advective transport equation under any constant velocity $\mathbf{v}$. -/
theorem isAdvectiveTransportSol_constWind {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₀ : Differentiable ℝ q₀) :
    IsAdvectiveTransportSol (fun t x ↦ q₀ (x - t • v)) (fun _ _ ↦ v) := by
  intro t x
  have htime_inner : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact hsmul.const_sub x
  have htime : HasDerivAt (fun s : ℝ ↦ q₀ (x - s • v))
      (fderiv ℝ q₀ (x - t • v) (-v)) t :=
    (hq₀ (x - t • v)).hasFDerivAt.comp_hasDerivAt t htime_inner
  have hspace_inner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - t • v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const (t • v)
  have hspace_comp := (hq₀ (x - t • v)).hasFDerivAt.comp x hspace_inner
  have hspace_fderiv : fderiv ℝ (fun y ↦ q₀ (y - t • v)) x = fderiv ℝ q₀ (x - t • v) := by
    simpa [Function.comp_def] using hspace_comp.fderiv
  simp only [advectiveTransportOp, htime.deriv, directionalAdvect_eq_fderiv_apply,
    hspace_fderiv, map_neg, neg_add_cancel]

/-- Exact analytical travelling-wave solution $q(t, x) = q_0(x - t \mathbf{v})$ of the
$d$-dimensional conservative transport equation under any constant velocity $\mathbf{v}$. -/
theorem isConservativeTransportSol_constWind {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₀ : Differentiable ℝ q₀) :
    IsConservativeTransportSol (fun t x ↦ q₀ (x - t • v)) (fun _ _ ↦ v) := by
  intro t x
  have hadv := isAdvectiveTransportSol_constWind v hq₀ t x
  have hq_diff : DifferentiableAt ℝ (fun y ↦ q₀ (y - t • v)) x :=
    hq₀.fun_comp (differentiable_id.sub_const (t • v)) x
  simp only [conservativeTransportOp]
  rw [spatialDiv_smul_eq_advect hq_diff (differentiableAt_const v), spatialDiv_const_zero,
    mul_zero, add_zero]
  exact hadv

/-- Specialised two-dimensional advective travelling-wave solution for `test2DConstWind`. -/
theorem isAdvectiveTransportSol_test2DConstWind (ux uy : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq₀ : Differentiable ℝ q₀) :
    IsAdvectiveTransportSol (fun t x ↦ q₀ (x - t • !₂[ux, uy])) (test2DConstWind ux uy) :=
  isAdvectiveTransportSol_constWind !₂[ux, uy] hq₀

/-- Specialised two-dimensional conservative travelling-wave solution for `test2DConstWind`. -/
theorem isConservativeTransportSol_test2DConstWind (ux uy : ℝ)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hq₀ : Differentiable ℝ q₀) :
    IsConservativeTransportSol (fun t x ↦ q₀ (x - t • !₂[ux, uy])) (test2DConstWind ux uy) :=
  isConservativeTransportSol_constWind !₂[ux, uy] hq₀

/-- Exact full-period return: when $q_0$ is $(L, L)$-periodic on $\mathbb{R}^2$ and $u_0 \ne 0$,
the constant-wind analytical solution returns identically to $q_0$ at $T = L / u_0$. -/
theorem test2DConstWind_sol_return {L u0 : ℝ} (hu0 : u0 ≠ 0)
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper_x : ∀ x, q₀ (x + L • EuclideanSpace.single 0 1) = q₀ x)
    (hper_y : ∀ x, q₀ (x + L • EuclideanSpace.single 1 1) = q₀ x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    q₀ (x - (L / u0) • !₂[u0, u0]) = q₀ x := by
  have hshift : x - (L / u0) • !₂[u0, u0] + L • EuclideanSpace.single 0 1 +
      L • EuclideanSpace.single 1 1 = x := by
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ L hu0]
  calc q₀ (x - (L / u0) • !₂[u0, u0])
      = q₀ (x - (L / u0) • !₂[u0, u0] + L • EuclideanSpace.single 0 1) :=
        (hper_x _).symm
    _ = q₀ (x - (L / u0) • !₂[u0, u0] + L • EuclideanSpace.single 0 1 +
          L • EuclideanSpace.single 1 1) :=
        (hper_y _).symm
    _ = q₀ x := by rw [hshift]

/-- Concrete benchmark return: at $t = T = 100\text{ s}$, the analytical constant-wind solution
with initial profile `swiftTest2DDensity` equals `swiftTest2DDensity` everywhere. -/
theorem swiftTest2DDensity_constWind_return (x : EuclideanSpace ℝ (Fin 2)) :
    swiftTest2DDensity (x - testFinalTime • !₂[testBaseWind, testBaseWind]) =
      swiftTest2DDensity x := by
  have hT : testFinalTime = testDomainLength / testBaseWind := by
    rw [testFinalTime_def, testDomainLength_def, testBaseWind_def]
    norm_num
  rw [hT]
  exact test2DConstWind_sol_return (by rw [testBaseWind_def]; norm_num)
    (test2DVaryingDensity_periodic_x _ _ _ (by rw [testDomainLength_def]; norm_num))
    (test2DVaryingDensity_periodic_y _ _ _ (by rw [testDomainLength_def]; norm_num)) x

/-! ### Test 2: Skamarock–Kent Non-Divergent Deformational Wind -/

/-- Two-dimensional Skamarock–Kent non-divergent deformational wind with background translation:
$u^x = u_0 \sin^2(\pi x' / L_x) \sin(2\pi y' / L_y) \cos(\pi t / T) + u_0$,
$u^y = -u_0 \sin^2(\pi y' / L_y) \sin(2\pi x' / L_x) \cos(\pi t / T) + u_0$. -/
noncomputable def test2DNonDivDeformWind (u0 Lx Ly T : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let x' := movingCoord u0 Lx t (x 0)
  let y' := movingCoord u0 Ly t (x 1)
  !₂[u0 * Real.sin (Real.pi * x' / Lx) ^ 2 * Real.sin (2 * Real.pi * y' / Ly) *
        Real.cos (Real.pi * t / T) + u0,
     -u0 * Real.sin (Real.pi * y' / Ly) ^ 2 * Real.sin (2 * Real.pi * x' / Lx) *
        Real.cos (Real.pi * t / T) + u0]

theorem test2DNonDivDeformWind_def (u0 Lx Ly T t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    test2DNonDivDeformWind u0 Lx Ly T t x =
      !₂[u0 * Real.sin (Real.pi * movingCoord u0 Lx t (x 0) / Lx) ^ 2 *
            Real.sin (2 * Real.pi * movingCoord u0 Ly t (x 1) / Ly) *
            Real.cos (Real.pi * t / T) + u0,
         -u0 * Real.sin (Real.pi * movingCoord u0 Ly t (x 1) / Ly) ^ 2 *
            Real.sin (2 * Real.pi * movingCoord u0 Lx t (x 0) / Lx) *
            Real.cos (Real.pi * t / T) + u0] :=
  rfl

/-- Concrete SWIFT two-dimensional non-divergent deformational wind ($u_0 = 10\text{ m s}^{-1}$,
$L_x = L_y = 1000\text{ m}$, $T = 100\text{ s}$). -/
noncomputable def swiftTest2DNonDivDeformWind :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  test2DNonDivDeformWind testBaseWind testDomainLength testDomainLength testFinalTime

private theorem hasDerivAt_sin_sq_movingCoord (u0 L t z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * movingCoord u0 L t (z + s) / L) ^ 2)
      ((Real.pi / L) * Real.sin (2 * Real.pi * movingCoord u0 L t z / L)) 0 := by
  have hmv : HasDerivAt (fun s : ℝ ↦ movingCoord u0 L t (z + s)) 1 0 := by
    unfold movingCoord
    have hid : HasDerivAt (fun s : ℝ ↦ z + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z
    exact (hid.add_const (L / 2)).sub_const (u0 * t)
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * movingCoord u0 L t (z + s) / L)
      (Real.pi / L) 0 := by
    simpa [mul_one] using (hmv.const_mul Real.pi).div_const L
  have hsq := hlin.sin.fun_pow 2
  refine hsq.congr_deriv ?_
  have htwo : 2 * Real.pi * movingCoord u0 L t z / L =
      2 * (Real.pi * movingCoord u0 L t z / L) := by ring
  rw [htwo, Real.sin_two_mul]
  simp only [add_zero, Nat.cast_ofNat]
  ring

private theorem differentiable_deformComponent (A u0 L1 L2 c t : ℝ) (i j : Fin 2) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      A * Real.sin (Real.pi * movingCoord u0 L1 t (x i) / L1) ^ 2 *
        Real.sin (2 * Real.pi * movingCoord u0 L2 t (x j) / L2) * c + u0) := by
  have hmv1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ movingCoord u0 L1 t (x i)) :=
    ((differentiable_coord i).add_const (L1 / 2)).sub_const (u0 * t)
  have hmv2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ movingCoord u0 L2 t (x j)) :=
    ((differentiable_coord j).add_const (L2 / 2)).sub_const (u0 * t)
  have harg1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.pi * movingCoord u0 L1 t (x i) / L1) := by
    simpa only [div_eq_mul_inv] using (hmv1.const_mul Real.pi).mul_const L1⁻¹
  have harg2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      2 * Real.pi * movingCoord u0 L2 t (x j) / L2) := by
    simpa only [div_eq_mul_inv] using (hmv2.const_mul (2 * Real.pi)).mul_const L2⁻¹
  have hsin1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.pi * movingCoord u0 L1 t (x i) / L1) ^ 2) :=
    harg1.sin.fun_pow 2
  have hsin2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * Real.pi * movingCoord u0 L2 t (x j) / L2)) :=
    harg2.sin
  exact (((hsin1.const_mul A).fun_mul hsin2).mul_const c).add_const u0

/-- Spatial differentiability of `test2DNonDivDeformWind` at every time $t$. -/
theorem differentiable_test2DNonDivDeformWind (u0 Lx Ly T t : ℝ) :
    Differentiable ℝ (test2DNonDivDeformWind u0 Lx Ly T t) := by
  rw [differentiable_piLp]
  intro i
  fin_cases i
  · simpa [test2DNonDivDeformWind] using
      differentiable_deformComponent u0 u0 Lx Ly (Real.cos (Real.pi * t / T)) t 0 1
  · simpa [test2DNonDivDeformWind] using
      differentiable_deformComponent (-u0) u0 Ly Lx (Real.cos (Real.pi * t / T)) t 1 0

private theorem partial_deformComponent_fin2 (A u0 L1 L2 c t : ℝ) (i j : Fin 2) (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      A * Real.sin (Real.pi * movingCoord u0 L1 t (y i) / L1) ^ 2 *
        Real.sin (2 * Real.pi * movingCoord u0 L2 t (y j) / L2) * c + u0) x
        (EuclideanSpace.single i 1) =
      A * (Real.pi / L1) * Real.sin (2 * Real.pi * movingCoord u0 L1 t (x i) / L1) *
        Real.sin (2 * Real.pi * movingCoord u0 L2 t (x j) / L2) * c := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    A * Real.sin (Real.pi * movingCoord u0 L1 t (y i) / L1) ^ 2 *
      Real.sin (2 * Real.pi * movingCoord u0 L2 t (y j) / L2) * c + u0
  have hdiff : DifferentiableAt ℝ g x := differentiable_deformComponent A u0 L1 L2 c t i j x
  refine fderiv_apply_single_of_hasDerivAt hdiff i ?_
  have hcurve : (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i (1 : ℝ))) =
      (fun s : ℝ ↦
        (A * Real.sin (2 * Real.pi * movingCoord u0 L2 t (x j) / L2) * c) *
          Real.sin (Real.pi * movingCoord u0 L1 t (x i + s) / L1) ^ 2 + u0) := by
    ext s
    let ys : EuclideanSpace ℝ (Fin 2) := x + s • EuclideanSpace.single i (1 : ℝ)
    change g ys = _
    have hi : ys i = x i + s := by simp [ys]
    have hj : ys j = x j := by simp [ys, hij.symm]
    dsimp only [g]
    rw [hi, hj]
    ring
  rw [hcurve]
  have hd := ((hasDerivAt_sin_sq_movingCoord u0 L1 t (x i)).const_mul
    (A * Real.sin (2 * Real.pi * movingCoord u0 L2 t (x j) / L2) * c)).add_const u0
  exact hd.congr_deriv (by ring)

/-- General spatial divergence formula for `test2DNonDivDeformWind` on arbitrary rectangular
domains $(L_x, L_y)$. -/
theorem spatialDiv_test2DNonDivDeformWind (u0 Lx Ly T t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (test2DNonDivDeformWind u0 Lx Ly T t) x =
      u0 * (Real.pi / Lx - Real.pi / Ly) *
        Real.sin (2 * Real.pi * movingCoord u0 Lx t (x 0) / Lx) *
        Real.sin (2 * Real.pi * movingCoord u0 Ly t (x 1) / Ly) *
        Real.cos (Real.pi * t / T) := by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_two]
  simp only [PaperLib.Analysis.PDE.partialDeriv_apply, test2DNonDivDeformWind, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [partial_deformComponent_fin2 _ _ _ _ _ _ 0 1 (by decide),
    partial_deformComponent_fin2 _ _ _ _ _ _ 1 0 (by decide)]
  ring

/-- Exact spatial incompressibility $\nabla \cdot \mathbf{u} = 0$ of the Skamarock–Kent
non-divergent deformational wind on any square domain $L_x = L_y = L$. -/
theorem spatialDiv_test2DNonDivDeformWind_eq_zero (u0 L T t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (test2DNonDivDeformWind u0 L L T t) x = 0 := by
  rw [spatialDiv_test2DNonDivDeformWind]
  ring

theorem spatialDiv_swiftTest2DNonDivDeformWind (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (swiftTest2DNonDivDeformWind t) x = 0 :=
  spatialDiv_test2DNonDivDeformWind_eq_zero _ _ _ t x

/-- Under the Skamarock–Kent non-divergent deformational wind on a square domain $L_x = L_y = L$,
every constant density $\rho \equiv K$ is an exact solution of the conservative transport PDE. -/
theorem isConservativeTransportSol_const_test2DNonDivDeformWind (u0 L T K : ℝ) :
    IsConservativeTransportSol (fun _ _ ↦ K) (test2DNonDivDeformWind u0 L L T) :=
  isConservativeTransportSol_const_of_div_zero
    (spatialDiv_test2DNonDivDeformWind_eq_zero u0 L T) K

/-- Pointwise anti-symmetry $\cos(\pi (T - t) / T) = -\cos(\pi t / T)$ of the deformational time
modulation about the halfway time $t = T / 2$. -/
theorem cos_deformTimeFactor_symm {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    Real.cos (Real.pi * (T - t) / T) = -Real.cos (Real.pi * t / T) := by
  have harg : Real.pi * (T - t) / T = Real.pi - Real.pi * t / T := by
    field_simp [hT]
  rw [harg, Real.cos_pi_sub]

/-- Zero net deformational time integral $\int_0^T \cos(\pi t / T)\,dt = 0$ over $[0, T]$ for
$T \ne 0$, driving the exact time-reversal of the deformational flow component. -/
theorem integral_cos_deformTimeFactor {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (Real.pi * t / T) = 0 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (T / Real.pi) * Real.sin (Real.pi * s / T))
        (Real.cos (Real.pi * t / T)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s / T) (Real.pi / T) t := by
      simpa [mul_one] using ((hasDerivAt_id t).const_mul Real.pi).div_const T
    have hscaled := hlin.sin.const_mul (T / Real.pi)
    refine hscaled.congr_deriv ?_
    field_simp [hT, hπ]
  have hint : IntervalIntegrable (fun t ↦ Real.cos (Real.pi * t / T))
      MeasureTheory.volume 0 T :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)).intervalIntegrable
      0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hT_arg : Real.pi * T / T = Real.pi := mul_div_cancel_right₀ Real.pi hT
  simp [hT_arg, Real.sin_pi]

/-! ### Test 3: Divergent Deformational Wind -/

/-- Two-dimensional divergent deformational wind with background translation:
$u^x = \tfrac{1}{2} u_0 \sin^2(\pi x' / L_x) \sin(2\pi y' / L_y) \cos(\pi t / T) + u_0$,
$u^y = \tfrac{1}{2} u_0 \sin^2(\pi y' / L_y) \sin(2\pi x' / L_x) \cos(\pi t / T) + u_0$. -/
noncomputable def test2DDivDeformWind (u0 Lx Ly T : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let x' := movingCoord u0 Lx t (x 0)
  let y' := movingCoord u0 Ly t (x 1)
  !₂[(1 / 2) * u0 * Real.sin (Real.pi * x' / Lx) ^ 2 * Real.sin (2 * Real.pi * y' / Ly) *
        Real.cos (Real.pi * t / T) + u0,
     (1 / 2) * u0 * Real.sin (Real.pi * y' / Ly) ^ 2 * Real.sin (2 * Real.pi * x' / Lx) *
        Real.cos (Real.pi * t / T) + u0]

theorem test2DDivDeformWind_def (u0 Lx Ly T t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    test2DDivDeformWind u0 Lx Ly T t x =
      !₂[(1 / 2) * u0 * Real.sin (Real.pi * movingCoord u0 Lx t (x 0) / Lx) ^ 2 *
            Real.sin (2 * Real.pi * movingCoord u0 Ly t (x 1) / Ly) *
            Real.cos (Real.pi * t / T) + u0,
         (1 / 2) * u0 * Real.sin (Real.pi * movingCoord u0 Ly t (x 1) / Ly) ^ 2 *
            Real.sin (2 * Real.pi * movingCoord u0 Lx t (x 0) / Lx) *
            Real.cos (Real.pi * t / T) + u0] :=
  rfl

/-- Concrete SWIFT two-dimensional divergent deformational wind ($u_0 = 10\text{ m s}^{-1}$,
$L_x = L_y = 1000\text{ m}$, $T = 100\text{ s}$). -/
noncomputable def swiftTest2DDivDeformWind :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  test2DDivDeformWind testBaseWind testDomainLength testDomainLength testFinalTime

/-- Spatial differentiability of `test2DDivDeformWind` at every time $t$. -/
theorem differentiable_test2DDivDeformWind (u0 Lx Ly T t : ℝ) :
    Differentiable ℝ (test2DDivDeformWind u0 Lx Ly T t) := by
  rw [differentiable_piLp]
  intro i
  fin_cases i
  · simpa [test2DDivDeformWind] using
      differentiable_deformComponent ((1 / 2) * u0) u0 Lx Ly (Real.cos (Real.pi * t / T)) t 0 1
  · simpa [test2DDivDeformWind] using
      differentiable_deformComponent ((1 / 2) * u0) u0 Ly Lx (Real.cos (Real.pi * t / T)) t 1 0

/-- Closed-form spatial divergence of `test2DDivDeformWind` on arbitrary rectangular domains
$(L_x, L_y)$. -/
theorem spatialDiv_test2DDivDeformWind (u0 Lx Ly T t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (test2DDivDeformWind u0 Lx Ly T t) x =
      (1 / 2) * u0 * (Real.pi / Lx + Real.pi / Ly) *
        Real.sin (2 * Real.pi * movingCoord u0 Lx t (x 0) / Lx) *
        Real.sin (2 * Real.pi * movingCoord u0 Ly t (x 1) / Ly) *
        Real.cos (Real.pi * t / T) := by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_two]
  simp only [PaperLib.Analysis.PDE.partialDeriv_apply, test2DDivDeformWind, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [partial_deformComponent_fin2 _ _ _ _ _ _ 0 1 (by decide),
    partial_deformComponent_fin2 _ _ _ _ _ _ 1 0 (by decide)]
  ring

/-- Closed-form spatial divergence $\nabla \cdot \mathbf{u} =
(u_0 \pi / L) \sin(2\pi x' / L) \sin(2\pi y' / L) \cos(\pi t / T)$ of `test2DDivDeformWind` on
square domains $L_x = L_y = L$. -/
theorem spatialDiv_test2DDivDeformWind_eq_len (u0 L T t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (test2DDivDeformWind u0 L L T t) x =
      (u0 * Real.pi / L) *
        Real.sin (2 * Real.pi * movingCoord u0 L t (x 0) / L) *
        Real.sin (2 * Real.pi * movingCoord u0 L t (x 1) / L) *
        Real.cos (Real.pi * t / T) := by
  rw [spatialDiv_test2DDivDeformWind]
  ring

/-- Concrete evaluation $\nabla \cdot \mathbf{u}(0, (-250, -250)) = \pi / 100$ for the SWIFT
divergent deformational wind. -/
theorem spatialDiv_swiftTest2DDivDeformWind_at_point :
    spatialDiv (swiftTest2DDivDeformWind 0) !₂[-250, -250] = Real.pi / 100 := by
  let p : EuclideanSpace ℝ (Fin 2) := !₂[-250, -250]
  change spatialDiv (swiftTest2DDivDeformWind 0) p = Real.pi / 100
  have hp0 : p 0 = -250 := rfl
  have hp1 : p 1 = -250 := rfl
  unfold swiftTest2DDivDeformWind
  rw [spatialDiv_test2DDivDeformWind_eq_len, hp0, hp1]
  have harg : 2 * Real.pi * movingCoord testBaseWind testDomainLength 0 (-250 : ℝ) /
      testDomainLength = Real.pi / 2 := by
    rw [movingCoord_def, testBaseWind_def, testDomainLength_def]
    ring
  rw [harg, Real.sin_pi_div_two]
  simp [testBaseWind_def, testDomainLength_def]
  ring

/-- Strict compressibility witness: `swiftTest2DDivDeformWind` has strictly nonzero divergence at
$t = 0$ and $x = (-250, -250) \in [-500, 500]^2$. -/
theorem spatialDiv_swiftTest2DDivDeformWind_ne_zero :
    spatialDiv (swiftTest2DDivDeformWind 0) !₂[-250, -250] ≠ 0 := by
  rw [spatialDiv_swiftTest2DDivDeformWind_at_point]
  exact div_ne_zero Real.pi_ne_zero (by norm_num)

/-! ### Three-Dimensional Analytical Benchmark Suite -/

/-- Three-dimensional linear height-dependent initial density
$\rho(x, y, z) = \rho_{\mathrm{ref}} + \rho_{\mathrm{mag}} (1 - z / L_z)$. -/
noncomputable def test3DLinearDensity (ρRef ρMag Lz : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρRef + ρMag * (1 - x 2 / Lz)

theorem test3DLinearDensity_def (ρRef ρMag Lz : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    test3DLinearDensity ρRef ρMag Lz x = ρRef + ρMag * (1 - x 2 / Lz) :=
  rfl

/-- Concrete three-dimensional SWIFT initial density ($\rho_{\mathrm{ref}} = \rho_{\mathrm{mag}} =
1/2$, $L_z = 1000\text{ m}$). -/
noncomputable def swiftTest3DDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  test3DLinearDensity (1 / 2) (1 / 2) testDomainLength x

theorem swiftTest3DDensity_def (x : EuclideanSpace ℝ (Fin 3)) :
    swiftTest3DDensity x = test3DLinearDensity (1 / 2) (1 / 2) testDomainLength x :=
  rfl

theorem differentiable_test3DLinearDensity (ρRef ρMag Lz : ℝ) :
    Differentiable ℝ (test3DLinearDensity ρRef ρMag Lz) := by
  unfold test3DLinearDensity
  have hz : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 / Lz) := by
    simpa only [div_eq_mul_inv] using (differentiable_coord 2).mul_const Lz⁻¹
  exact ((hz.const_sub 1).const_mul ρMag).const_add ρRef

/-- Exact bounds $[1/2, 1]$ of `swiftTest3DDensity` across the vertical domain
$0 \le z \le L_z = 1000\text{ m}$. -/
theorem swiftTest3DDensity_bounds {x : EuclideanSpace ℝ (Fin 3)}
    (hz0 : 0 ≤ x 2) (hz1 : x 2 ≤ testDomainLength) :
    1 / 2 ≤ swiftTest3DDensity x ∧ swiftTest3DDensity x ≤ 1 := by
  unfold swiftTest3DDensity test3DLinearDensity
  rw [testDomainLength_def] at hz1 ⊢
  constructor <;> linarith

/-- Explicit attainment of the maximum density $1$ of `swiftTest3DDensity` at the model bottom
$z = 0$. -/
theorem swiftTest3DDensity_at_bottom {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = 0) :
    swiftTest3DDensity x = 1 := by
  simp [swiftTest3DDensity, test3DLinearDensity, hz]
  norm_num

/-- Explicit attainment of the minimum density $1/2$ of `swiftTest3DDensity` at the model top
$z = L_z = 1000\text{ m}$. -/
theorem swiftTest3DDensity_at_top {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = testDomainLength) :
    swiftTest3DDensity x = 1 / 2 := by
  simp [swiftTest3DDensity, test3DLinearDensity, hz, testDomainLength_def]

/-- Three-dimensional step-function initial tracer mixing ratio equal to $m_c$ inside the cuboid
$\{|x| < L_x / 4 \wedge |z - L_z / 2| < 3 L_z / 10\}$ and $0$ elsewhere. -/
noncomputable def test3DStepTracer (mc Lx Lz : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if |x 0| < Lx / 4 ∧ |x 2 - Lz / 2| < 3 * Lz / 10 then mc else 0

theorem test3DStepTracer_def (mc Lx Lz : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    test3DStepTracer mc Lx Lz x =
      if |x 0| < Lx / 4 ∧ |x 2 - Lz / 2| < 3 * Lz / 10 then mc else 0 :=
  rfl

/-- Concrete three-dimensional SWIFT step tracer ($m_c = 1$, $L_x = L_z = 1000\text{ m}$). -/
noncomputable def swiftTest3DStepTracer (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  test3DStepTracer 1 testDomainLength testDomainLength x

theorem swiftTest3DStepTracer_def (x : EuclideanSpace ℝ (Fin 3)) :
    swiftTest3DStepTracer x = test3DStepTracer 1 testDomainLength testDomainLength x :=
  rfl

/-- Bounds $[0, m_c]$ for `test3DStepTracer` whenever $m_c \ge 0$. -/
theorem test3DStepTracer_bounds {mc : ℝ} (hmc : 0 ≤ mc) (Lx Lz : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ test3DStepTracer mc Lx Lz x ∧ test3DStepTracer mc Lx Lz x ≤ mc := by
  unfold test3DStepTracer
  split_ifs
  · exact ⟨hmc, le_rfl⟩
  · exact ⟨le_rfl, hmc⟩

/-- Exact bounds $[0, 1]$ of `swiftTest3DStepTracer`. -/
theorem swiftTest3DStepTracer_bounds (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ swiftTest3DStepTracer x ∧ swiftTest3DStepTracer x ≤ 1 :=
  test3DStepTracer_bounds zero_le_one testDomainLength testDomainLength x

/-- Explicit attainment of $1$ by `swiftTest3DStepTracer` at the domain midpoint $(0, 0, 500)$. -/
theorem swiftTest3DStepTracer_at_center :
    swiftTest3DStepTracer !₂[0, 0, 500] = 1 := by
  simp [swiftTest3DStepTracer, test3DStepTracer, testDomainLength_def]
  norm_num

/-- Explicit attainment of $0$ by `swiftTest3DStepTracer` at the lower boundary $(0, 0, 0)$. -/
theorem swiftTest3DStepTracer_at_bottom :
    swiftTest3DStepTracer !₂[0, 0, 0] = 0 := by
  simp [swiftTest3DStepTracer, test3DStepTracer, testDomainLength_def]
  norm_num

/-- Three-dimensional Skamarock deformational wind with horizontal background flow:
$u^x = 2 u_0 \sin^2(\pi x' / L_x) \sin(2\pi y' / L_y) \sin(2\pi z / L_z) \cos(\pi t / T) + u_0$,
$u^y = -u_0 \sin^2(\pi y' / L_y) \sin(2\pi x / L_x) \sin(2\pi z / L_z) \cos(\pi t / T) + u_0$,
$u^z = -u_0 \sin^2(\pi z / L_z) \sin(2\pi x / L_x) \sin(2\pi y / L_y) \cos(\pi t / T)$. -/
noncomputable def test3DSkamarockWind (u0 Lx Ly Lz T : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let x' := movingCoord u0 Lx t (x 0)
  let y' := movingCoord u0 Ly t (x 1)
  !₂[2 * u0 * Real.sin (Real.pi * x' / Lx) ^ 2 * Real.sin (2 * Real.pi * y' / Ly) *
        Real.sin (2 * Real.pi * x 2 / Lz) * Real.cos (Real.pi * t / T) + u0,
     -u0 * Real.sin (Real.pi * y' / Ly) ^ 2 * Real.sin (2 * Real.pi * x 0 / Lx) *
        Real.sin (2 * Real.pi * x 2 / Lz) * Real.cos (Real.pi * t / T) + u0,
     -u0 * Real.sin (Real.pi * x 2 / Lz) ^ 2 * Real.sin (2 * Real.pi * x 0 / Lx) *
        Real.sin (2 * Real.pi * x 1 / Ly) * Real.cos (Real.pi * t / T)]

theorem test3DSkamarockWind_def (u0 Lx Ly Lz T t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    test3DSkamarockWind u0 Lx Ly Lz T t x =
      !₂[2 * u0 * Real.sin (Real.pi * movingCoord u0 Lx t (x 0) / Lx) ^ 2 *
            Real.sin (2 * Real.pi * movingCoord u0 Ly t (x 1) / Ly) *
            Real.sin (2 * Real.pi * x 2 / Lz) * Real.cos (Real.pi * t / T) + u0,
         -u0 * Real.sin (Real.pi * movingCoord u0 Ly t (x 1) / Ly) ^ 2 *
            Real.sin (2 * Real.pi * x 0 / Lx) *
            Real.sin (2 * Real.pi * x 2 / Lz) * Real.cos (Real.pi * t / T) + u0,
         -u0 * Real.sin (Real.pi * x 2 / Lz) ^ 2 * Real.sin (2 * Real.pi * x 0 / Lx) *
            Real.sin (2 * Real.pi * x 1 / Ly) * Real.cos (Real.pi * t / T)] :=
  rfl

/-- Concrete SWIFT three-dimensional Skamarock wind ($u_0 = 10\text{ m s}^{-1}$,
$L_x = L_y = L_z = 1000\text{ m}$, $T = 100\text{ s}$). -/
noncomputable def swiftTest3DSkamarockWind :
    ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  test3DSkamarockWind testBaseWind testDomainLength testDomainLength testDomainLength testFinalTime

/-- Exact vanishing vertical velocity $u^z = 0$ at the model bottom $z = 0$. -/
theorem test3DSkamarockWind_vertical_bottom (u0 Lx Ly Lz T t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = 0) :
    test3DSkamarockWind u0 Lx Ly Lz T t x 2 = 0 := by
  simp [test3DSkamarockWind, hz]

/-- Exact vanishing vertical velocity $u^z = 0$ at the model top $z = L_z$ (for $L_z \ne 0$). -/
theorem test3DSkamarockWind_vertical_top (u0 Lx Ly : ℝ) {Lz : ℝ} (hLz : Lz ≠ 0) (T t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = Lz) :
    test3DSkamarockWind u0 Lx Ly Lz T t x 2 = 0 := by
  have harg : Real.pi * Lz / Lz = Real.pi := mul_div_cancel_right₀ Real.pi hLz
  simp [test3DSkamarockWind, hz, harg, Real.sin_pi]

/-- Combined rigid-lid boundary theorem: the vertical velocity component of `test3DSkamarockWind`
vanishes identically on both the bottom ($z = 0$) and top ($z = L_z$) boundaries, guaranteeing zero
vertical mass and tracer flux across the top and bottom domain faces. -/
theorem test3DSkamarockWind_vertical_boundary (u0 Lx Ly : ℝ) {Lz : ℝ} (hLz : Lz ≠ 0) (T t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = 0 ∨ x 2 = Lz) :
    test3DSkamarockWind u0 Lx Ly Lz T t x 2 = 0 := by
  rcases hz with h0 | htop
  · exact test3DSkamarockWind_vertical_bottom u0 Lx Ly Lz T t h0
  · exact test3DSkamarockWind_vertical_top u0 Lx Ly hLz T t htop

/-- Zero vertical normal mass flux $\rho u^z = 0$ at the bottom ($z = 0$) and top ($z = L_z$)
boundaries for any density field $\rho$ under `swiftTest3DSkamarockWind`. -/
theorem swiftTest3DSkamarockWind_zero_vertical_flux
    (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hz : x 2 = 0 ∨ x 2 = testDomainLength) :
    ρ t x * swiftTest3DSkamarockWind t x 2 = 0 := by
  have hne : testDomainLength ≠ 0 := by
    rw [testDomainLength_def]
    norm_num
  rw [swiftTest3DSkamarockWind,
    test3DSkamarockWind_vertical_boundary _ _ _ hne _ t hz, mul_zero]

end Papers.arxiv_2405_20006
