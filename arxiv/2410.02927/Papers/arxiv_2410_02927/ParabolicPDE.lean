module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor González-Tabernero, José Germán
   López-Salas, Manuel Jesús Castro-Díaz, José Antonio García-Rodríguez, "Boundary Treatment for
   High-Order IMEX Runge–Kutta Local Discontinuous Galerkin Schemes for Multidimensional
   Nonlinear Parabolic PDEs", arXiv:2410.02927, https://arxiv.org/abs/2410.02927, DOI:
   https://doi.org/10.1137/23m1612184. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multidimensional Parabolic Initial-Boundary Value Problems and Analytical PDE Models

Formalizes the continuous multidimensional, 2D, and 1D nonlinear convection-diffusion-reaction
initial-boundary value problems (IBVPs) with time-dependent Dirichlet boundary conditions, their
equivalent first-order gradient systems for local discontinuous Galerkin (LDG) discretizations,
and the exact analytical test PDEs and solutions from the numerical experiments.

## Main declarations

- **Spatial operators**: `coordinateGrad`,
  `coordinateDiv`, linearity, and constant vanishing.
- **IBVPs & first-order systems**: `IsParabolicIBVP`,
  `IsFirstOrderPDESystem`,
  `isFirstOrderPDESystem_iff_isParabolicIBVP`,
  `IsParabolicIBVP2D`,
  `IsFirstOrderPDESystem2D`,
  `isFirstOrderPDESystem2D_iff_isParabolicIBVP2D`,
  `IsParabolicIBVP1D`,
  `IsFirstOrderPDESystem1D`,
  `isFirstOrderPDESystem1D_iff_isParabolicIBVP1D`.
- **Analytical PDE models**: `convHeat1DSol`,
  `diffBurgers1DP`,
  `diffBurgers1DSol`, `convHeat2DSol`,
  smoothness, derivatives, PDE identities, and IBVP / first-order system instantiations.

## Source correspondence

- `main.tex`: Section 1 (`\label{eq:generalPDE}`–
  `\label{eq:boundCond}`), Section 2.1 (`\label{eq:system1}`, `\label{eq:system2}`,
  `\label{subsec:LDG}`), Section 3 (`\label{sec:bt_gt}`,
  `\label{eq:general-parabolic-1d-conservative}`), Section 5.1 & 5.4 & Appendix A
  (`\label{subsec:1dheat}`, `\label{sec:expO4}`, `\label{app:A}`), Section 5.2 & Appendix B
  (`\label{subsec:1dburgers}`, `\label{app:B}`), and Section 5.3 & Appendix C (`\label{sec:exp2d}`,
  `\label{app:C}`).

-/

@[expose] public section

namespace Papers.arxiv_2410_02927

section CoordinateOperators

variable {d : ℕ}

/-- Spatial coordinate gradient $\nabla u(x) = (\partial_1 u(x), \dots, \partial_d u(x))$. -/
noncomputable def coordinateGrad (u : TauCeti.CoordinateSpace d → ℝ)
    (x : TauCeti.CoordinateSpace d) : Fin d → ℝ := fun j ↦ TauCeti.coordinateDeriv [j] u x
lemma coordinateGrad_def (u : TauCeti.CoordinateSpace d → ℝ) :
    coordinateGrad u = fun x j ↦ TauCeti.coordinateDeriv [j] u x := rfl
@[simp, grind =] lemma coordinateGrad_apply (u : TauCeti.CoordinateSpace d → ℝ)
    (x : TauCeti.CoordinateSpace d) (j : Fin d) :
    coordinateGrad u x j = TauCeti.coordinateDeriv [j] u x := rfl

/-- The spatial coordinate gradient of any constant function vanishes. -/
theorem coordinateGrad_const (c : ℝ) (x : TauCeti.CoordinateSpace d) :
    coordinateGrad (fun _ ↦ c) x = 0 := by
  ext j; simpa using congrFun (TauCeti.coordinateDeriv_const (n := d) c (α := [j]) (by simp)) x

/-- Additivity of `coordinateGrad` at a point where both functions are differentiable. -/
theorem coordinateGrad_add {u v : TauCeti.CoordinateSpace d → ℝ} {x : TauCeti.CoordinateSpace d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordinateGrad (u + v) x = coordinateGrad u x + coordinateGrad v x := by
  ext j; simp only [coordinateGrad_apply, Pi.add_apply, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil]; rw [fderiv_add hu hv, add_apply]

/-- Scalar homogeneity of `coordinateGrad`. -/
theorem coordinateGrad_smul (c : ℝ) (u : TauCeti.CoordinateSpace d → ℝ)
    (x : TauCeti.CoordinateSpace d) : coordinateGrad (c • u) x = c • coordinateGrad u x := by
  ext j; have h := congrFun (TauCeti.coordinateDeriv_const_smul [j] u c) x; simp [h, smul_eq_mul]

/-- Negation commutes with `coordinateGrad`. -/
theorem coordinateGrad_neg (u : TauCeti.CoordinateSpace d → ℝ) (x : TauCeti.CoordinateSpace d) :
    coordinateGrad (-u) x = -coordinateGrad u x := by
  ext j; exact congrFun (TauCeti.coordinateDeriv_neg [j] u) x

/-- Locality of `coordinateGrad` under neighborhood equality. -/
theorem coordinateGrad_eq_of_eventuallyEq {u v : TauCeti.CoordinateSpace d → ℝ}
    {x : TauCeti.CoordinateSpace d} (h : u =ᶠ[nhds x] v) :
    coordinateGrad u x = coordinateGrad v x := by
  ext j; exact (h.coordinateDeriv [j]).eq_of_nhds

/-- Spatial coordinate divergence $\mathrm{div}\,F(x) = \sum_{j=1}^d \partial_j F_j(x)$. -/
noncomputable def coordinateDiv (F : TauCeti.CoordinateSpace d → Fin d → ℝ)
    (x : TauCeti.CoordinateSpace d) : ℝ :=
  ∑ j : Fin d, TauCeti.coordinateDeriv [j] (fun y ↦ F y j) x
lemma coordinateDiv_def (F : TauCeti.CoordinateSpace d → Fin d → ℝ) :
    coordinateDiv F = fun x ↦ ∑ j : Fin d, TauCeti.coordinateDeriv [j] (fun y ↦ F y j) x := rfl
@[simp, grind =] lemma coordinateDiv_apply (F : TauCeti.CoordinateSpace d → Fin d → ℝ)
    (x : TauCeti.CoordinateSpace d) :
    coordinateDiv F x = ∑ j : Fin d, TauCeti.coordinateDeriv [j] (fun y ↦ F y j) x := rfl

/-- The spatial coordinate divergence of any constant vector field vanishes. -/
theorem coordinateDiv_const (c : Fin d → ℝ) (x : TauCeti.CoordinateSpace d) :
    coordinateDiv (fun _ ↦ c) x = 0 := by
  rw [coordinateDiv_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  simpa using congrFun (TauCeti.coordinateDeriv_const (n := d) (c j) (α := [j]) (by simp)) x

/-- Additivity of `coordinateDiv` when each component is differentiable at `x`. -/
theorem coordinateDiv_add {F G : TauCeti.CoordinateSpace d → Fin d → ℝ}
    {x : TauCeti.CoordinateSpace d} (hF : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x)
    (hG : ∀ j, DifferentiableAt ℝ (fun y ↦ G y j) x) :
    coordinateDiv (F + G) x = coordinateDiv F x + coordinateDiv G x := by
  simp only [coordinateDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [show (fun y ↦ (F + G) y j) = (fun y ↦ F y j) + (fun y ↦ G y j) from rfl,
    fderiv_add (hF j) (hG j), add_apply]

/-- Scalar homogeneity of `coordinateDiv`. -/
theorem coordinateDiv_smul (c : ℝ) (F : TauCeti.CoordinateSpace d → Fin d → ℝ)
    (x : TauCeti.CoordinateSpace d) : coordinateDiv (c • F) x = c * coordinateDiv F x := by
  simp only [coordinateDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrFun (TauCeti.coordinateDeriv_const_smul [j] (fun y ↦ F y j) c) x
  change TauCeti.coordinateDeriv [j] (c • fun y ↦ F y j) x = _; simp [h, smul_eq_mul]

/-- Locality of `coordinateDiv` under neighborhood equality. -/
theorem coordinateDiv_eq_of_eventuallyEq {F G : TauCeti.CoordinateSpace d → Fin d → ℝ}
    {x : TauCeti.CoordinateSpace d} (h : F =ᶠ[nhds x] G) :
    coordinateDiv F x = coordinateDiv G x := by
  simp only [coordinateDiv_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ((by filter_upwards [h] with y hy; exact congrFun hy j :
    (fun y ↦ F y j) =ᶠ[nhds x] _).coordinateDeriv [j]).eq_of_nhds

end CoordinateOperators

section MultidimensionalIBVP

variable {d : ℕ}

/-- Classical solution predicate for the multidimensional parabolic IBVP
$u_t + \mathrm{div}\,\mathbf{F}(u) = \mathrm{div}(\mathbf{G}(\nabla u)) + h(u, \mathbf{x}, t)$
on `FiniteElement.openBox a b` over $(0, T]$. -/
def IsParabolicIBVP (F : ℝ → Fin d → ℝ) (G : (Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ) (u₀ : TauCeti.CoordinateSpace d → ℝ)
    (ω : TauCeti.CoordinateSpace d → ℝ → ℝ) (a b : Fin d → ℝ) (T : ℝ)
    (u : TauCeti.CoordinateSpace d → ℝ → ℝ) : Prop :=
  (∀ i, a i < b i) ∧ 0 < T ∧
    (∀ x ∈ (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)), ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ (∀ j, DifferentiableAt ℝ (fun y ↦ F (u y t) j) x) ∧
      (∀ j, DifferentiableAt ℝ (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y) j) x) ∧
      HasDerivAt (fun t' ↦ u x t') (-(coordinateDiv (fun y ↦ F (u y t)) x) +
        coordinateDiv (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y)) x + h (u x t) x t) t) ∧
    (∀ x ∈ (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)), u x 0 = u₀ x) ∧
    (∀ x ∈ frontier (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)),
      ∀ t ∈ Set.Ioc 0 T, u x t = ω x t)
@[simp, grind =] lemma isParabolicIBVP_iff {F : ℝ → Fin d → ℝ} {G : (Fin d → ℝ) → Fin d → ℝ}
    {h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ} {u₀ : TauCeti.CoordinateSpace d → ℝ}
    {ω : TauCeti.CoordinateSpace d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
    {u : TauCeti.CoordinateSpace d → ℝ → ℝ} : IsParabolicIBVP F G h u₀ ω a b T u ↔
      (∀ i, a i < b i) ∧ 0 < T ∧ (∀ x ∈ (FiniteElement.openBox a b : Set _), ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧ (∀ j, DifferentiableAt ℝ (fun y ↦ F (u y t) j) x) ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y) j) x) ∧
        HasDerivAt (fun t' ↦ u x t') (-(coordinateDiv (fun y ↦ F (u y t)) x) +
          coordinateDiv (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y)) x + h (u x t) x t) t) ∧
      (∀ x ∈ (FiniteElement.openBox a b : Set _), u x 0 = u₀ x) ∧
      (∀ x ∈ frontier (FiniteElement.openBox a b : Set _), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t) :=
  Iff.rfl

/-- Equivalent first-order gradient PDE system for `(u, q)` on `openBox a b × (0, T]`. -/
def IsFirstOrderPDESystem (F : ℝ → Fin d → ℝ) (G : (Fin d → ℝ) → Fin d → ℝ)
    (h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ) (u₀ : TauCeti.CoordinateSpace d → ℝ)
    (ω : TauCeti.CoordinateSpace d → ℝ → ℝ) (a b : Fin d → ℝ) (T : ℝ)
    (u : TauCeti.CoordinateSpace d → ℝ → ℝ) (q : TauCeti.CoordinateSpace d → ℝ → Fin d → ℝ) :
    Prop :=
  (∀ i, a i < b i) ∧ 0 < T ∧
    (∀ x ∈ (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)), ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ (∀ j, DifferentiableAt ℝ (fun y ↦ F (u y t) j) x) ∧
      (∀ j, DifferentiableAt ℝ (fun y ↦ G (q y t) j) x) ∧ q x t = coordinateGrad (fun y ↦ u y t) x ∧
      HasDerivAt (fun t' ↦ u x t') (-(coordinateDiv (fun y ↦ F (u y t)) x) +
        coordinateDiv (fun y ↦ G (q y t)) x + h (u x t) x t) t) ∧
    (∀ x ∈ (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)), u x 0 = u₀ x) ∧
    (∀ x ∈ frontier (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)),
      ∀ t ∈ Set.Ioc 0 T, u x t = ω x t)
@[simp, grind =] lemma isFirstOrderPDESystem_iff {F : ℝ → Fin d → ℝ} {G : (Fin d → ℝ) → Fin d → ℝ}
    {h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ} {u₀ : TauCeti.CoordinateSpace d → ℝ}
    {ω : TauCeti.CoordinateSpace d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
    {u : TauCeti.CoordinateSpace d → ℝ → ℝ} {q : TauCeti.CoordinateSpace d → ℝ → Fin d → ℝ} :
    IsFirstOrderPDESystem F G h u₀ ω a b T u q ↔
      (∀ i, a i < b i) ∧ 0 < T ∧ (∀ x ∈ (FiniteElement.openBox a b : Set _), ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧ (∀ j, DifferentiableAt ℝ (fun y ↦ F (u y t) j) x) ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ G (q y t) j) x) ∧
        q x t = coordinateGrad (fun y ↦ u y t) x ∧ HasDerivAt (fun t' ↦ u x t')
          (-(coordinateDiv (fun y ↦ F (u y t)) x) + coordinateDiv (fun y ↦ G (q y t)) x +
            h (u x t) x t) t) ∧
      (∀ x ∈ (FiniteElement.openBox a b : Set _), u x 0 = u₀ x) ∧
      (∀ x ∈ frontier (FiniteElement.openBox a b : Set _), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t) :=
  Iff.rfl

/-- When `q` agrees with `coordinateGrad u` on `openBox a b × (0, T]`, `(u, q)` solves the
first-order PDE system if and only if `u` solves the parabolic IBVP. -/
theorem isFirstOrderPDESystem_iff_isParabolicIBVP
    {F : ℝ → Fin d → ℝ} {G : (Fin d → ℝ) → Fin d → ℝ}
    {h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ} {u₀ : TauCeti.CoordinateSpace d → ℝ}
    {ω : TauCeti.CoordinateSpace d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
    {u : TauCeti.CoordinateSpace d → ℝ → ℝ} {q : TauCeti.CoordinateSpace d → ℝ → Fin d → ℝ}
    (hq : ∀ x ∈ (FiniteElement.openBox a b : Set (TauCeti.CoordinateSpace d)),
      ∀ t ∈ Set.Ioc 0 T, q x t = coordinateGrad (fun y ↦ u y t) x) :
    IsFirstOrderPDESystem F G h u₀ ω a b T u q ↔ IsParabolicIBVP F G h u₀ ω a b T u := by
  simp only [isFirstOrderPDESystem_iff, isParabolicIBVP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hev : (fun y ↦ G (q y t)) =ᶠ[nhds x] (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y)) := by
    filter_upwards [(FiniteElement.openBox a b).isOpen.mem_nhds hx] with y hy; rw [hq y hy t ht]
  rw [coordinateDiv_eq_of_eventuallyEq hev, show (∀ j, DifferentiableAt ℝ (fun y ↦ G (q y t) j) x) ↔
    (∀ j, DifferentiableAt ℝ (fun y ↦ G (coordinateGrad (fun z ↦ u z t) y) j) x) from
      forall_congr' fun j ↦ (by filter_upwards [hev] with y hy; exact congrFun hy j :
        (fun y ↦ G (q y t) j) =ᶠ[nhds x] _).differentiableAt_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hpde⟩ ↦ hpde, fun hpde ↦ ⟨hq x hx t ht, hpde⟩⟩

/-- Existence of a flux-gradient auxiliary field `q` solving `IsFirstOrderPDESystem` is equivalent
to solving `IsParabolicIBVP`. -/
theorem exists_isFirstOrderPDESystem_iff_isParabolicIBVP
    {F : ℝ → Fin d → ℝ} {G : (Fin d → ℝ) → Fin d → ℝ}
    {h : ℝ → TauCeti.CoordinateSpace d → ℝ → ℝ} {u₀ : TauCeti.CoordinateSpace d → ℝ}
    {ω : TauCeti.CoordinateSpace d → ℝ → ℝ} {a b : Fin d → ℝ} {T : ℝ}
    {u : TauCeti.CoordinateSpace d → ℝ → ℝ} :
    (∃ q, IsFirstOrderPDESystem F G h u₀ ω a b T u q) ↔ IsParabolicIBVP F G h u₀ ω a b T u :=
  ⟨fun ⟨_, hq⟩ ↦ (isFirstOrderPDESystem_iff_isParabolicIBVP
      (fun x hx t ht ↦ (hq.2.2.1 x hx t ht).2.2.2.1)).mp hq,
    fun hu ↦ ⟨fun x t ↦ coordinateGrad (fun y ↦ u y t) x,
      (isFirstOrderPDESystem_iff_isParabolicIBVP (fun _ _ _ _ ↦ rfl)).mpr hu⟩⟩

/-- Non-vacuity witness for `IsParabolicIBVP` in arbitrary dimension `d`: the quadratic profile
$u(x, t) = t + \frac{1}{2}\sum_{i=1}^d x_i^2$ solves $u_t = \Delta u + (1 - d)$ on any
nonempty `FiniteElement.openBox a b` over $(0, T]$. -/
theorem isParabolicIBVP_quadratic_witness {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {T : ℝ} (hT : 0 < T) :
    let u : TauCeti.CoordinateSpace d → ℝ → ℝ := fun x t ↦ t + (∑ i : Fin d, (x i) ^ 2) / 2
    IsParabolicIBVP (fun _ _ ↦ 0) id (fun _ _ _ ↦ 1 - (d : ℝ)) (fun x ↦ u x 0) u a b T u := by
  intro u; let π : Fin d → TauCeti.CoordinateSpace d →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hu_fderiv : ∀ (t : ℝ) (y : TauCeti.CoordinateSpace d),
      HasFDerivAt (fun z ↦ u z t) (∑ i : Fin d, (y i) • π i) y := fun t y ↦ by
    have hsq : ∀ i : Fin d, HasFDerivAt (fun z : TauCeti.CoordinateSpace d ↦ (z i) ^ 2)
        ((2 * y i) • π i) y := fun i ↦ by
      convert (π i).hasFDerivAt.fun_mul (π i).hasFDerivAt using 1
      · ext z; simp [sq, π]
      · ext v; simp [π]; ring
    have hdiv2 : HasFDerivAt (fun z : TauCeti.CoordinateSpace d ↦ (∑ i : Fin d, (z i) ^ 2) / 2)
        ((2 : ℝ)⁻¹ • ∑ i : Fin d, (2 * y i) • π i) y := by
      simp_rw [div_eq_inv_mul]; exact (HasFDerivAt.fun_sum fun i _ ↦ hsq i).const_mul (2 : ℝ)⁻¹
    refine ((hasFDerivAt_const t y).add hdiv2).congr_fderiv ?_
    ext v; simp [Finset.smul_sum, smul_smul]
  have hgrad : ∀ (t : ℝ) (y : TauCeti.CoordinateSpace d),
      coordinateGrad (fun z ↦ u z t) y = fun j ↦ y j := fun t y ↦ by
    ext j; simp [coordinateGrad_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (hu_fderiv t y).fderiv, smul_apply, π]
  rw [isParabolicIBVP_iff]; refine ⟨hab, hT, fun x _ t _ ↦ ?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hdiv : coordinateDiv (fun y ↦ coordinateGrad (fun z ↦ u z t) y) x = (d : ℝ) := by
    simp only [coordinateDiv_apply, hgrad, TauCeti.coordinateDeriv_cons,
      TauCeti.coordinateDeriv_nil]
    have hproj : ∀ j : Fin d, fderiv ℝ (fun y : TauCeti.CoordinateSpace d ↦ y j) x = π j :=
      fun j ↦ (π j).hasFDerivAt.fderiv
    simp [hproj, π]
  refine ⟨(hu_fderiv t x).differentiableAt, fun _ ↦ differentiableAt_const _,
    fun j ↦ (π j).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [hgrad, π]), ?_⟩
  simp only [id_eq, coordinateDiv_const, hdiv]
  exact ((hasDerivAt_id' t).add_const ((∑ i : Fin d, (x i) ^ 2) / 2)).congr_deriv (by ring)

end MultidimensionalIBVP

section PlanarAndOneDimIBVP

/-- Classical solution predicate for the 2D parabolic IBVP
$u_t + \partial_x f_1(u) + \partial_y f_2(u) = \partial_x g_1(u_x, u_y) + \partial_y g_2(u_x, u_y)
+ h(u, x, y, t)$ on `(ax, bx) × (cy, dy) × (0, T]`. -/
def IsParabolicIBVP2D (f₁ f₂ : ℝ → ℝ) (g₁ g₂ : ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u₀ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ → ℝ) (ax bx cy dy T : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ax < bx ∧ cy < dy ∧ 0 < T ∧
    (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun x' ↦ u x' p.2 t) p.1 ∧ DifferentiableAt ℝ (fun y' ↦ u p.1 y' t) p.2 ∧
      DifferentiableAt ℝ (fun x' ↦ f₁ (u x' p.2 t)) p.1 ∧
      DifferentiableAt ℝ (fun y' ↦ f₂ (u p.1 y' t)) p.2 ∧
      DifferentiableAt ℝ (fun x' ↦ g₁ (curriedPartialX (fun a b ↦ u a b t) x' p.2)
        (curriedPartialY (fun a b ↦ u a b t) x' p.2)) p.1 ∧
      DifferentiableAt ℝ (fun y' ↦ g₂ (curriedPartialX (fun a b ↦ u a b t) p.1 y')
        (curriedPartialY (fun a b ↦ u a b t) p.1 y')) p.2 ∧
      HasDerivAt (fun t' ↦ u p.1 p.2 t') (-(curriedDiv2D (fun a b ↦ f₁ (u a b t))
        (fun a b ↦ f₂ (u a b t)) p.1 p.2) + curriedDiv2D (fun a b ↦ g₁
          (curriedPartialX (fun c d ↦ u c d t) a b) (curriedPartialY (fun c d ↦ u c d t) a b))
          (fun a b ↦ g₂ (curriedPartialX (fun c d ↦ u c d t) a b)
            (curriedPartialY (fun c d ↦ u c d t) a b)) p.1 p.2 + h (u p.1 p.2 t) p.1 p.2 t) t) ∧
    (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, u p.1 p.2 0 = u₀ p.1 p.2) ∧
    (∀ p ∈ frontier (Set.Ioo ax bx ×ˢ Set.Ioo cy dy), ∀ t ∈ Set.Ioc 0 T, u p.1 p.2 t = ω p.1 p.2 t)
@[simp, grind =] lemma isParabolicIBVP2D_iff {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ → ℝ} {ω : ℝ → ℝ → ℝ → ℝ} {ax bx cy dy T : ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} : IsParabolicIBVP2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u ↔
      ax < bx ∧ cy < dy ∧ 0 < T ∧ (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun x' ↦ u x' p.2 t) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ u p.1 y' t) p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ f₁ (u x' p.2 t)) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ f₂ (u p.1 y' t)) p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ g₁ (curriedPartialX (fun a b ↦ u a b t) x' p.2)
          (curriedPartialY (fun a b ↦ u a b t) x' p.2)) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ g₂ (curriedPartialX (fun a b ↦ u a b t) p.1 y')
          (curriedPartialY (fun a b ↦ u a b t) p.1 y')) p.2 ∧
        HasDerivAt (fun t' ↦ u p.1 p.2 t') (-(curriedDiv2D (fun a b ↦ f₁ (u a b t))
          (fun a b ↦ f₂ (u a b t)) p.1 p.2) + curriedDiv2D (fun a b ↦ g₁
            (curriedPartialX (fun c d ↦ u c d t) a b) (curriedPartialY (fun c d ↦ u c d t) a b))
            (fun a b ↦ g₂ (curriedPartialX (fun c d ↦ u c d t) a b)
              (curriedPartialY (fun c d ↦ u c d t) a b)) p.1 p.2 + h (u p.1 p.2 t) p.1 p.2 t) t) ∧
      (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, u p.1 p.2 0 = u₀ p.1 p.2) ∧
      (∀ p ∈ frontier (Set.Ioo ax bx ×ˢ Set.Ioo cy dy), ∀ t ∈ Set.Ioc 0 T,
        u p.1 p.2 t = ω p.1 p.2 t) := Iff.rfl

/-- Two-dimensional first-order LDG PDE system for `(u, q₁, q₂)` on `(ax, bx) × (cy, dy) × (0, T]`.
-/
def IsFirstOrderPDESystem2D (f₁ f₂ : ℝ → ℝ) (g₁ g₂ : ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u₀ : ℝ → ℝ → ℝ) (ω : ℝ → ℝ → ℝ → ℝ) (ax bx cy dy T : ℝ)
    (u q₁ q₂ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ax < bx ∧ cy < dy ∧ 0 < T ∧
    (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
      DifferentiableAt ℝ (fun x' ↦ u x' p.2 t) p.1 ∧ DifferentiableAt ℝ (fun y' ↦ u p.1 y' t) p.2 ∧
      DifferentiableAt ℝ (fun x' ↦ f₁ (u x' p.2 t)) p.1 ∧
      DifferentiableAt ℝ (fun y' ↦ f₂ (u p.1 y' t)) p.2 ∧
      DifferentiableAt ℝ (fun x' ↦ g₁ (q₁ x' p.2 t) (q₂ x' p.2 t)) p.1 ∧
      DifferentiableAt ℝ (fun y' ↦ g₂ (q₁ p.1 y' t) (q₂ p.1 y' t)) p.2 ∧
      q₁ p.1 p.2 t = curriedPartialX (fun a b ↦ u a b t) p.1 p.2 ∧
      q₂ p.1 p.2 t = curriedPartialY (fun a b ↦ u a b t) p.1 p.2 ∧
      HasDerivAt (fun t' ↦ u p.1 p.2 t') (-(curriedDiv2D (fun a b ↦ f₁ (u a b t))
        (fun a b ↦ f₂ (u a b t)) p.1 p.2) + curriedDiv2D (fun a b ↦ g₁ (q₁ a b t) (q₂ a b t))
          (fun a b ↦ g₂ (q₁ a b t) (q₂ a b t)) p.1 p.2 + h (u p.1 p.2 t) p.1 p.2 t) t) ∧
    (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, u p.1 p.2 0 = u₀ p.1 p.2) ∧
    (∀ p ∈ frontier (Set.Ioo ax bx ×ˢ Set.Ioo cy dy), ∀ t ∈ Set.Ioc 0 T, u p.1 p.2 t = ω p.1 p.2 t)
@[simp, grind =] lemma isFirstOrderPDESystem2D_iff {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ → ℝ} {ω : ℝ → ℝ → ℝ → ℝ} {ax bx cy dy T : ℝ}
    {u q₁ q₂ : ℝ → ℝ → ℝ → ℝ} : IsFirstOrderPDESystem2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u q₁ q₂ ↔
      ax < bx ∧ cy < dy ∧ 0 < T ∧ (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun x' ↦ u x' p.2 t) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ u p.1 y' t) p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ f₁ (u x' p.2 t)) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ f₂ (u p.1 y' t)) p.2 ∧
        DifferentiableAt ℝ (fun x' ↦ g₁ (q₁ x' p.2 t) (q₂ x' p.2 t)) p.1 ∧
        DifferentiableAt ℝ (fun y' ↦ g₂ (q₁ p.1 y' t) (q₂ p.1 y' t)) p.2 ∧
        q₁ p.1 p.2 t = curriedPartialX (fun a b ↦ u a b t) p.1 p.2 ∧
        q₂ p.1 p.2 t = curriedPartialY (fun a b ↦ u a b t) p.1 p.2 ∧
        HasDerivAt (fun t' ↦ u p.1 p.2 t') (-(curriedDiv2D (fun a b ↦ f₁ (u a b t))
          (fun a b ↦ f₂ (u a b t)) p.1 p.2) + curriedDiv2D (fun a b ↦ g₁ (q₁ a b t) (q₂ a b t))
            (fun a b ↦ g₂ (q₁ a b t) (q₂ a b t)) p.1 p.2 + h (u p.1 p.2 t) p.1 p.2 t) t) ∧
      (∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, u p.1 p.2 0 = u₀ p.1 p.2) ∧
      (∀ p ∈ frontier (Set.Ioo ax bx ×ˢ Set.Ioo cy dy), ∀ t ∈ Set.Ioc 0 T,
        u p.1 p.2 t = ω p.1 p.2 t) := Iff.rfl

/-- Equivalence between the 2D first-order system and the 2D parabolic IBVP when
`(q₁, q₂) = (u_x, u_y)` on `(ax, bx) × (cy, dy) × (0, T]`. -/
theorem isFirstOrderPDESystem2D_iff_isParabolicIBVP2D
    {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ → ℝ} {ω : ℝ → ℝ → ℝ → ℝ} {ax bx cy dy T : ℝ} {u q₁ q₂ : ℝ → ℝ → ℝ → ℝ}
    (hq₁ : ∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
      q₁ p.1 p.2 t = curriedPartialX (fun a b ↦ u a b t) p.1 p.2)
    (hq₂ : ∀ p ∈ Set.Ioo ax bx ×ˢ Set.Ioo cy dy, ∀ t ∈ Set.Ioc 0 T,
      q₂ p.1 p.2 t = curriedPartialY (fun a b ↦ u a b t) p.1 p.2) :
    IsFirstOrderPDESystem2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u q₁ q₂ ↔
      IsParabolicIBVP2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u := by
  simp only [isFirstOrderPDESystem2D_iff, isParabolicIBVP2D_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ forall₂_congr fun p hp ↦ forall₂_congr fun t ht ↦ ?_
  have hevx : (fun x' ↦ g₁ (q₁ x' p.2 t) (q₂ x' p.2 t)) =ᶠ[nhds p.1]
      (fun x' ↦ g₁ (curriedPartialX (fun a b ↦ u a b t) x' p.2)
        (curriedPartialY (fun a b ↦ u a b t) x' p.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x' hx'
    rw [hq₁ (x', p.2) ⟨hx', hp.2⟩ t ht, hq₂ (x', p.2) ⟨hx', hp.2⟩ t ht]
  have hevy : (fun y' ↦ g₂ (q₁ p.1 y' t) (q₂ p.1 y' t)) =ᶠ[nhds p.2]
      (fun y' ↦ g₂ (curriedPartialX (fun a b ↦ u a b t) p.1 y')
        (curriedPartialY (fun a b ↦ u a b t) p.1 y')) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with y' hy'
    rw [hq₁ (p.1, y') ⟨hp.1, hy'⟩ t ht, hq₂ (p.1, y') ⟨hp.1, hy'⟩ t ht]
  rw [show curriedDiv2D (fun a b ↦ g₁ (q₁ a b t) (q₂ a b t)) (fun a b ↦ g₂ (q₁ a b t) (q₂ a b t))
      p.1 p.2 = curriedDiv2D (fun a b ↦ g₁ (curriedPartialX (fun c d ↦ u c d t) a b)
      (curriedPartialY (fun c d ↦ u c d t) a b)) (fun a b ↦ g₂
        (curriedPartialX (fun c d ↦ u c d t) a b) (curriedPartialY (fun c d ↦ u c d t) a b))
        p.1 p.2 by
    rw [curriedDiv2D_apply, curriedPartialX_apply, curriedPartialY_apply, hevx.deriv_eq,
      hevy.deriv_eq, curriedDiv2D_apply, curriedPartialX_apply, curriedPartialY_apply],
    hevx.differentiableAt_iff, hevy.differentiableAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, _, hpde⟩ ↦ hpde, fun hpde ↦ ⟨hq₁ p hp t ht, hq₂ p hp t ht, hpde⟩⟩

/-- Existence of auxiliary fluxes `(q₁, q₂)` solving `IsFirstOrderPDESystem2D` is equivalent to
solving `IsParabolicIBVP2D`. -/
theorem exists_isFirstOrderPDESystem2D_iff_isParabolicIBVP2D
    {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ → ℝ} {ω : ℝ → ℝ → ℝ → ℝ} {ax bx cy dy T : ℝ} {u : ℝ → ℝ → ℝ → ℝ} :
    (∃ q₁ q₂, IsFirstOrderPDESystem2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u q₁ q₂) ↔
      IsParabolicIBVP2D f₁ f₂ g₁ g₂ h u₀ ω ax bx cy dy T u :=
  ⟨fun ⟨_, _, hq⟩ ↦ (isFirstOrderPDESystem2D_iff_isParabolicIBVP2D
      (fun p hp t ht ↦ (hq.2.2.2.1 p hp t ht).2.2.2.2.2.2.1)
      (fun p hp t ht ↦ (hq.2.2.2.1 p hp t ht).2.2.2.2.2.2.2.1)).mp hq,
    fun hu ↦ ⟨fun a b t ↦ curriedPartialX (fun c d ↦ u c d t) a b,
      fun a b t ↦ curriedPartialY (fun c d ↦ u c d t) a b,
      (isFirstOrderPDESystem2D_iff_isParabolicIBVP2D (fun _ _ _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl)).mpr hu⟩⟩

/-- Classical solution predicate for the 1D parabolic IBVP
$u_t + \partial_x f(u) = \partial_x g(u_x) + h(u, x, t)$ on `(ax, bx) × (0, T]`. -/
def IsParabolicIBVP1D (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (ax bx T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ax < bx ∧ 0 < T ∧ (∀ x ∈ Set.Ioo ax bx, ∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (fun y ↦ f (u y t)) x ∧
    DifferentiableAt ℝ (fun y ↦ g (deriv (fun z ↦ u z t) y)) x ∧
    HasDerivAt (fun t' ↦ u x t') (-(deriv (fun y ↦ f (u y t)) x) +
      deriv (fun y ↦ g (deriv (fun z ↦ u z t) y)) x + h (u x t) x t) t) ∧
    (∀ x ∈ Set.Ioo ax bx, u x 0 = u₀ x) ∧
    (∀ x ∈ frontier (Set.Ioo ax bx), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t)
@[simp, grind =] lemma isParabolicIBVP1D_iff {f g : ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {ω : ℝ → ℝ → ℝ} {ax bx T : ℝ} {u : ℝ → ℝ → ℝ} : IsParabolicIBVP1D f g h u₀ ω ax bx T u ↔
      ax < bx ∧ 0 < T ∧ (∀ x ∈ Set.Ioo ax bx, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (fun y ↦ f (u y t)) x ∧
        DifferentiableAt ℝ (fun y ↦ g (deriv (fun z ↦ u z t) y)) x ∧
        HasDerivAt (fun t' ↦ u x t') (-(deriv (fun y ↦ f (u y t)) x) +
          deriv (fun y ↦ g (deriv (fun z ↦ u z t) y)) x + h (u x t) x t) t) ∧
      (∀ x ∈ Set.Ioo ax bx, u x 0 = u₀ x) ∧
      (∀ x ∈ frontier (Set.Ioo ax bx), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t) := Iff.rfl

/-- One-dimensional first-order LDG PDE system for `(u, q)` on `(ax, bx) × (0, T]`. -/
def IsFirstOrderPDESystem1D (f g : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (ω : ℝ → ℝ → ℝ)
    (ax bx T : ℝ) (u q : ℝ → ℝ → ℝ) : Prop :=
  ax < bx ∧ 0 < T ∧ (∀ x ∈ Set.Ioo ax bx, ∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (fun y ↦ f (u y t)) x ∧
    DifferentiableAt ℝ (fun y ↦ g (q y t)) x ∧ q x t = deriv (fun y ↦ u y t) x ∧
    HasDerivAt (fun t' ↦ u x t')
      (-(deriv (fun y ↦ f (u y t)) x) + deriv (fun y ↦ g (q y t)) x + h (u x t) x t) t) ∧
    (∀ x ∈ Set.Ioo ax bx, u x 0 = u₀ x) ∧
    (∀ x ∈ frontier (Set.Ioo ax bx), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t)
@[simp, grind =] lemma isFirstOrderPDESystem1D_iff {f g : ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ} {ax bx T : ℝ} {u q : ℝ → ℝ → ℝ} :
    IsFirstOrderPDESystem1D f g h u₀ ω ax bx T u q ↔
      ax < bx ∧ 0 < T ∧ (∀ x ∈ Set.Ioo ax bx, ∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (fun y ↦ f (u y t)) x ∧
        DifferentiableAt ℝ (fun y ↦ g (q y t)) x ∧ q x t = deriv (fun y ↦ u y t) x ∧
        HasDerivAt (fun t' ↦ u x t')
          (-(deriv (fun y ↦ f (u y t)) x) + deriv (fun y ↦ g (q y t)) x + h (u x t) x t) t) ∧
      (∀ x ∈ Set.Ioo ax bx, u x 0 = u₀ x) ∧
      (∀ x ∈ frontier (Set.Ioo ax bx), ∀ t ∈ Set.Ioc 0 T, u x t = ω x t) := Iff.rfl

/-- Equivalence between the 1D first-order system and the 1D parabolic IBVP when `q = u_x` on
`(ax, bx) × (0, T]`. -/
theorem isFirstOrderPDESystem1D_iff_isParabolicIBVP1D
    {f g : ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ}
    {ax bx T : ℝ} {u q : ℝ → ℝ → ℝ}
    (hq : ∀ x ∈ Set.Ioo ax bx, ∀ t ∈ Set.Ioc 0 T, q x t = deriv (fun y ↦ u y t) x) :
    IsFirstOrderPDESystem1D f g h u₀ ω ax bx T u q ↔ IsParabolicIBVP1D f g h u₀ ω ax bx T u := by
  simp only [isFirstOrderPDESystem1D_iff, isParabolicIBVP1D_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun t ht ↦ ?_
  have hev : (fun y ↦ g (q y t)) =ᶠ[nhds x] (fun y ↦ g (deriv (fun z ↦ u z t) y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; rw [hq y hy t ht]
  rw [hev.deriv_eq, hev.differentiableAt_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hpde⟩ ↦ hpde, fun hpde ↦ ⟨hq x hx t ht, hpde⟩⟩

/-- Existence of an auxiliary flux `q` solving `IsFirstOrderPDESystem1D` is equivalent to solving
`IsParabolicIBVP1D`. -/
theorem exists_isFirstOrderPDESystem1D_iff_isParabolicIBVP1D
    {f g : ℝ → ℝ} {h : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ}
    {ax bx T : ℝ} {u : ℝ → ℝ → ℝ} :
    (∃ q, IsFirstOrderPDESystem1D f g h u₀ ω ax bx T u q) ↔
      IsParabolicIBVP1D f g h u₀ ω ax bx T u :=
  ⟨fun ⟨_, hq⟩ ↦ (isFirstOrderPDESystem1D_iff_isParabolicIBVP1D
      (fun x hx t ht ↦ (hq.2.2.1 x hx t ht).2.2.2.1)).mp hq,
    fun hu ↦ ⟨fun x t ↦ deriv (fun y ↦ u y t) x,
      (isFirstOrderPDESystem1D_iff_isParabolicIBVP1D (fun _ _ _ _ ↦ rfl)).mpr hu⟩⟩

/-- Non-differentiability guard check: the profile $u(x, t) = |x|$ is rejected by
`IsParabolicIBVP1D` on `(-1, 1) × (0, 1]`. -/
theorem not_isParabolicIBVP1D_abs :
    ¬ IsParabolicIBVP1D (fun _ ↦ 0) (fun q ↦ q) (fun _ _ _ ↦ 0) abs (fun x _ ↦ |x|)
      (-1) 1 1 (fun x _ ↦ |x|) := by
  intro h; have hdiff := (h.2.2.1 0 (by norm_num) 1 (by norm_num)).1
  have h1 : deriv abs (0 : ℝ) = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hx ↦ abs_of_nonneg hx) Set.self_mem_Ici
  have h2 : deriv abs (0 : ℝ) = -1 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ hx ↦ abs_of_nonpos hx) Set.self_mem_Iic
  linarith

end PlanarAndOneDimIBVP

section PrivateHelpers

private lemma iteratedDeriv_even_const_mul_sin_add (a b x : ℝ) (k : ℕ) :
    iteratedDeriv (2 * k) (fun z ↦ a * Real.sin (z + b)) x = (-1) ^ k * (a * Real.sin (x + b)) := by
  rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_add_const (2 * k) Real.sin b) x,
    Real.iteratedDeriv_even_sin]; simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  ring

private lemma iteratedDeriv_odd_const_mul_sin_add (a b x : ℝ) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (fun z ↦ a * Real.sin (z + b)) x =
      (-1) ^ k * (a * Real.cos (x + b)) := by
  rw [iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_add_const (2 * k + 1) Real.sin b) x, Real.iteratedDeriv_odd_sin]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]; ring

end PrivateHelpers

section ConvectiveHeat1D

/-- Exact solution $u(x, t) = e^{-t} \sin(x + C t)$ of the 1D convective heat PDE. -/
noncomputable def convHeat1DSol (C x t : ℝ) : ℝ := Real.exp (-t) * Real.sin (x + C * t)
lemma convHeat1DSol_def (C : ℝ) :
    convHeat1DSol C = fun x t ↦ Real.exp (-t) * Real.sin (x + C * t) := rfl
@[simp, grind =] lemma convHeat1DSol_apply (C x t : ℝ) :
    convHeat1DSol C x t = Real.exp (-t) * Real.sin (x + C * t) := rfl

/-- Smoothness of `convHeat1DSol` jointly in `(x, t) ∈ ℝ × ℝ`. -/
theorem contDiff_convHeat1DSol (C : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ convHeat1DSol C p.1 p.2) := by
  simp only [convHeat1DSol_apply]; fun_prop

/-- Exact temporal derivative of `convHeat1DSol`. -/
theorem hasDerivAt_t_convHeat1DSol (C x t : ℝ) : HasDerivAt (fun t' ↦ convHeat1DSol C x t')
    (Real.exp (-t) * (C * Real.cos (x + C * t) - Real.sin (x + C * t))) t :=
  (((hasDerivAt_neg t).exp).fun_mul
    (((hasDerivAt_id' t).const_mul C).const_add x).sin).congr_deriv (by ring)

/-- Exact spatial first derivative of `convHeat1DSol`. -/
theorem hasDerivAt_x_convHeat1DSol (C x t : ℝ) :
    HasDerivAt (fun x' ↦ convHeat1DSol C x' t) (Real.exp (-t) * Real.cos (x + C * t)) x :=
  (((hasDerivAt_id' x).add_const (C * t)).sin.const_mul (Real.exp (-t))).congr_deriv (by ring)

/-- Spatial derivative `deriv` of `convHeat1DSol`. -/
theorem deriv_x_convHeat1DSol (C x t : ℝ) :
    deriv (fun x' ↦ convHeat1DSol C x' t) x = Real.exp (-t) * Real.cos (x + C * t) :=
  (hasDerivAt_x_convHeat1DSol C x t).deriv

/-- Exact spatial second derivative via `HasDerivAt` of `deriv` for `convHeat1DSol`. -/
theorem hasDerivAt_deriv_x_convHeat1DSol (C x t : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun y ↦ convHeat1DSol C y t) x') (-convHeat1DSol C x t) x := by
  rw [show (fun x' ↦ deriv (fun y ↦ convHeat1DSol C y t) x') =
      fun x' ↦ Real.exp (-t) * Real.cos (x' + C * t) from
    funext fun x' ↦ deriv_x_convHeat1DSol C x' t]
  exact (((hasDerivAt_id' x).add_const (C * t)).cos.const_mul (Real.exp (-t))).congr_deriv
    (by simp [convHeat1DSol_apply])

/-- Iterated even-order spatial derivative of `convHeat1DSol`. -/
theorem iteratedDeriv_even_x_convHeat1DSol (C : ℝ) (k : ℕ) (x t : ℝ) :
    iteratedDeriv (2 * k) (fun x' ↦ convHeat1DSol C x' t) x = (-1) ^ k * convHeat1DSol C x t :=
  iteratedDeriv_even_const_mul_sin_add (Real.exp (-t)) (C * t) x k

/-- Iterated odd-order spatial derivative of `convHeat1DSol`. -/
theorem iteratedDeriv_odd_x_convHeat1DSol (C : ℝ) (k : ℕ) (x t : ℝ) :
    iteratedDeriv (2 * k + 1) (fun x' ↦ convHeat1DSol C x' t) x =
      (-1) ^ k * (Real.exp (-t) * Real.cos (x + C * t)) :=
  iteratedDeriv_odd_const_mul_sin_add (Real.exp (-t)) (C * t) x k

/-- Second-order spatial derivative `iteratedDeriv 2` of `convHeat1DSol`. -/
theorem iteratedDeriv_two_x_convHeat1DSol (C x t : ℝ) :
    iteratedDeriv 2 (fun x' ↦ convHeat1DSol C x' t) x = -convHeat1DSol C x t := by
  simpa using iteratedDeriv_even_x_convHeat1DSol C 1 x t

/-- Pointwise PDE identity for `convHeat1DSol`: $\partial_t u + \partial_x(-C u) =
\partial_x(D u_x) + (D - 1) u$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem convHeat1DSol_solves_pde (C D x t : ℝ) :
    HasDerivAt (fun t' ↦ convHeat1DSol C x t') (-(deriv (fun y ↦ -C * convHeat1DSol C y t) x) +
      deriv (fun y ↦ D * deriv (fun z ↦ convHeat1DSol C z t) y) x +
      (D - 1) * convHeat1DSol C x t) t := by
  rw [((hasDerivAt_x_convHeat1DSol C x t).const_mul (-C)).deriv,
    ((hasDerivAt_deriv_x_convHeat1DSol C x t).const_mul D).deriv]
  exact (hasDerivAt_t_convHeat1DSol C x t).congr_deriv (by simp [convHeat1DSol_apply]; ring)

/-- `convHeat1DSol` satisfies `IsParabolicIBVP1D` on `(-1, 1) × (0, 5]` for all `C, D : ℝ`. -/
theorem convHeat1DSol_isParabolicIBVP1D (C D : ℝ) :
    IsParabolicIBVP1D (fun u ↦ -C * u) (fun q ↦ D * q) (fun u _ _ ↦ (D - 1) * u)
      (fun x ↦ convHeat1DSol C x 0) (convHeat1DSol C) (-1) 1 5 (convHeat1DSol C) :=
  ⟨by norm_num, by norm_num, fun x _ t _ ↦ ⟨(hasDerivAt_x_convHeat1DSol C x t).differentiableAt,
    ((hasDerivAt_x_convHeat1DSol C x t).const_mul (-C)).differentiableAt,
    ((hasDerivAt_deriv_x_convHeat1DSol C x t).const_mul D).differentiableAt,
    convHeat1DSol_solves_pde C D x t⟩, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Zero-source specialization (`D = 1`) of `convHeat1DSol_isParabolicIBVP1D`. -/
theorem convHeat1DSol_isParabolicIBVP1D_unitDiff (C : ℝ) :
    IsParabolicIBVP1D (fun u ↦ -C * u) (fun q ↦ q) (fun _ _ _ ↦ 0)
      (fun x ↦ convHeat1DSol C x 0) (convHeat1DSol C) (-1) 1 5 (convHeat1DSol C) := by
  simpa using convHeat1DSol_isParabolicIBVP1D C 1

/-- First-order LDG system instantiation for `convHeat1DSol` on `(-1, 1) × (0, 5]`. -/
theorem convHeat1DSol_isFirstOrderPDESystem1D (C D : ℝ) :
    IsFirstOrderPDESystem1D (fun u ↦ -C * u) (fun q ↦ D * q) (fun u _ _ ↦ (D - 1) * u)
      (fun x ↦ convHeat1DSol C x 0) (convHeat1DSol C) (-1) 1 5 (convHeat1DSol C)
      (fun x t ↦ Real.exp (-t) * Real.cos (x + C * t)) :=
  (isFirstOrderPDESystem1D_iff_isParabolicIBVP1D
    (fun x _ t _ ↦ (deriv_x_convHeat1DSol C x t).symm)).mpr (convHeat1DSol_isParabolicIBVP1D C D)

end ConvectiveHeat1D

section DiffusiveBurgers1D

/-- Source coefficient $p(x, t) = D - 1 + e^{-t} \cos x$ for the 1D diffusive Burgers PDE. -/
noncomputable def diffBurgers1DP (D x t : ℝ) : ℝ := D - 1 + Real.exp (-t) * Real.cos x
lemma diffBurgers1DP_def (D : ℝ) :
    diffBurgers1DP D = fun x t ↦ D - 1 + Real.exp (-t) * Real.cos x := rfl
@[simp, grind =] lemma diffBurgers1DP_apply (D x t : ℝ) :
    diffBurgers1DP D x t = D - 1 + Real.exp (-t) * Real.cos x := rfl

/-- Smoothness of `diffBurgers1DP` jointly in `(x, t) ∈ ℝ × ℝ`. -/
theorem contDiff_diffBurgers1DP (D : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ diffBurgers1DP D p.1 p.2) := by
  simp only [diffBurgers1DP_apply]; fun_prop

/-- Exact solution $u(x, t) = e^{-t} \sin x$ of the 1D diffusive Burgers equation. -/
noncomputable def diffBurgers1DSol (x t : ℝ) : ℝ := Real.exp (-t) * Real.sin x
lemma diffBurgers1DSol_def : diffBurgers1DSol = fun x t ↦ Real.exp (-t) * Real.sin x := rfl
@[simp, grind =] lemma diffBurgers1DSol_apply (x t : ℝ) :
    diffBurgers1DSol x t = Real.exp (-t) * Real.sin x := rfl

/-- Smoothness of `diffBurgers1DSol` jointly in `(x, t) ∈ ℝ × ℝ`. -/
theorem contDiff_diffBurgers1DSol :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ diffBurgers1DSol p.1 p.2) := by
  simp only [diffBurgers1DSol_apply]; fun_prop

/-- Exact temporal derivative of `diffBurgers1DSol`. -/
theorem hasDerivAt_t_diffBurgers1DSol (x t : ℝ) :
    HasDerivAt (fun t' ↦ diffBurgers1DSol x t') (-diffBurgers1DSol x t) t := by
  simpa [diffBurgers1DSol_apply, convHeat1DSol_apply] using hasDerivAt_t_convHeat1DSol 0 x t

/-- Exact spatial first derivative of `diffBurgers1DSol`. -/
theorem hasDerivAt_x_diffBurgers1DSol (x t : ℝ) :
    HasDerivAt (fun x' ↦ diffBurgers1DSol x' t) (Real.exp (-t) * Real.cos x) x := by
  simpa [diffBurgers1DSol_apply, convHeat1DSol_apply] using hasDerivAt_x_convHeat1DSol 0 x t

/-- Spatial derivative `deriv` of `diffBurgers1DSol`. -/
theorem deriv_x_diffBurgers1DSol (x t : ℝ) :
    deriv (fun x' ↦ diffBurgers1DSol x' t) x = Real.exp (-t) * Real.cos x :=
  (hasDerivAt_x_diffBurgers1DSol x t).deriv

/-- Exact spatial second derivative via `HasDerivAt` of `deriv` for `diffBurgers1DSol`. -/
theorem hasDerivAt_deriv_x_diffBurgers1DSol (x t : ℝ) :
    HasDerivAt (fun x' ↦ deriv (fun y ↦ diffBurgers1DSol y t) x') (-diffBurgers1DSol x t) x := by
  simpa [diffBurgers1DSol_apply, convHeat1DSol_apply] using hasDerivAt_deriv_x_convHeat1DSol 0 x t

/-- Second-order spatial derivative `iteratedDeriv 2` of `diffBurgers1DSol`. -/
theorem iteratedDeriv_two_x_diffBurgers1DSol (x t : ℝ) :
    iteratedDeriv 2 (fun x' ↦ diffBurgers1DSol x' t) x = -diffBurgers1DSol x t := by
  have h := iteratedDeriv_two_x_convHeat1DSol 0 x t
  simp only [convHeat1DSol_apply, zero_mul, add_zero] at h; exact h

/-- Pointwise PDE identity for `diffBurgers1DSol`: $u_t + \partial_x(u^2 / 2) =
\partial_x(D u_x) + p(x, t) u$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem diffBurgers1DSol_solves_pde (D x t : ℝ) :
    HasDerivAt (fun t' ↦ diffBurgers1DSol x t')
      (-(deriv (fun y ↦ (diffBurgers1DSol y t) ^ 2 / 2) x) +
        deriv (fun y ↦ D * deriv (fun z ↦ diffBurgers1DSol z t) y) x +
        diffBurgers1DP D x t * diffBurgers1DSol x t) t := by
  have hsq : HasDerivAt (fun y ↦ (diffBurgers1DSol y t) ^ 2 / 2)
      (diffBurgers1DSol x t * (Real.exp (-t) * Real.cos x)) x :=
    (((hasDerivAt_x_diffBurgers1DSol x t).pow 2).div_const 2).congr_deriv (by ring)
  rw [hsq.deriv, ((hasDerivAt_deriv_x_diffBurgers1DSol x t).const_mul D).deriv]
  exact (hasDerivAt_t_diffBurgers1DSol x t).congr_deriv
    (by simp only [diffBurgers1DSol_apply, diffBurgers1DP_apply]; ring)

/-- `diffBurgers1DSol` satisfies `IsParabolicIBVP1D` on `(-1, 1) × (0, 5]` for all `D : ℝ`. -/
theorem diffBurgers1DSol_isParabolicIBVP1D (D : ℝ) :
    IsParabolicIBVP1D (fun u ↦ u ^ 2 / 2) (fun q ↦ D * q)
      (fun u x t ↦ diffBurgers1DP D x t * u) (fun x ↦ diffBurgers1DSol x 0)
      diffBurgers1DSol (-1) 1 5 diffBurgers1DSol :=
  ⟨by norm_num, by norm_num, fun x _ t _ ↦
    ⟨(hasDerivAt_x_diffBurgers1DSol x t).differentiableAt,
      (((hasDerivAt_x_diffBurgers1DSol x t).pow 2).div_const 2).differentiableAt,
      ((hasDerivAt_deriv_x_diffBurgers1DSol x t).const_mul D).differentiableAt,
      diffBurgers1DSol_solves_pde D x t⟩, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- First-order LDG system instantiation for `diffBurgers1DSol` on `(-1, 1) × (0, 5]`. -/
theorem diffBurgers1DSol_isFirstOrderPDESystem1D (D : ℝ) :
    IsFirstOrderPDESystem1D (fun u ↦ u ^ 2 / 2) (fun q ↦ D * q)
      (fun u x t ↦ diffBurgers1DP D x t * u) (fun x ↦ diffBurgers1DSol x 0)
      diffBurgers1DSol (-1) 1 5 diffBurgers1DSol (fun x t ↦ Real.exp (-t) * Real.cos x) :=
  (isFirstOrderPDESystem1D_iff_isParabolicIBVP1D
    (fun x _ t _ ↦ (deriv_x_diffBurgers1DSol x t).symm)).mpr (diffBurgers1DSol_isParabolicIBVP1D D)

end DiffusiveBurgers1D

section ConvectiveHeat2D

/-- Exact solution $u(x, y, t) = A e^{-t} \sin(x + C t) \cos(y + C t)$ of the 2D convective heat
equation with source term. -/
noncomputable def convHeat2DSol (A C x y t : ℝ) : ℝ :=
  A * Real.exp (-t) * Real.sin (x + C * t) * Real.cos (y + C * t)
lemma convHeat2DSol_def (A C : ℝ) : convHeat2DSol A C =
    fun x y t ↦ A * Real.exp (-t) * Real.sin (x + C * t) * Real.cos (y + C * t) := rfl
@[simp, grind =] lemma convHeat2DSol_apply (A C x y t : ℝ) :
    convHeat2DSol A C x y t = A * Real.exp (-t) * Real.sin (x + C * t) * Real.cos (y + C * t) := rfl

/-- Smoothness of `convHeat2DSol` jointly in `(x, y, t) ∈ ℝ × ℝ × ℝ`. -/
theorem contDiff_convHeat2DSol (A C : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ × ℝ ↦ convHeat2DSol A C p.1 p.2.1 p.2.2) := by
  simp only [convHeat2DSol_apply]; fun_prop

/-- Exact temporal derivative of `convHeat2DSol`. -/
theorem hasDerivAt_t_convHeat2DSol (A C x y t : ℝ) :
    HasDerivAt (fun t' ↦ convHeat2DSol A C x y t')
      (A * Real.exp (-t) * (C * Real.cos (x + C * t) * Real.cos (y + C * t) -
         C * Real.sin (x + C * t) * Real.sin (y + C * t) -
         Real.sin (x + C * t) * Real.cos (y + C * t))) t :=
  ((((((hasDerivAt_neg t).exp).const_mul A).fun_mul
    (((hasDerivAt_id' t).const_mul C).const_add x).sin).fun_mul
      (((hasDerivAt_id' t).const_mul C).const_add y).cos)).congr_deriv (by ring)

/-- Exact horizontal spatial derivative of `convHeat2DSol`. -/
theorem hasDerivAt_x_convHeat2DSol (A C x y t : ℝ) :
    HasDerivAt (fun x' ↦ convHeat2DSol A C x' y t)
      (A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t)) x :=
  ((((hasDerivAt_id' x).add_const (C * t)).sin.const_mul (A * Real.exp (-t))).mul_const
    (Real.cos (y + C * t))).congr_deriv (by ring)

/-- Exact vertical spatial derivative of `convHeat2DSol`. -/
theorem hasDerivAt_y_convHeat2DSol (A C x y t : ℝ) :
    HasDerivAt (fun y' ↦ convHeat2DSol A C x y' t)
      (-(A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t))) y :=
  (((hasDerivAt_id' y).add_const (C * t)).cos.const_mul
    (A * Real.exp (-t) * Real.sin (x + C * t))).congr_deriv (by ring)

/-- Horizontal partial derivative `curriedPartialX` of `convHeat2DSol`. -/
theorem curriedPartialX_convHeat2DSol (A C x y t : ℝ) :
    curriedPartialX (fun a b ↦ convHeat2DSol A C a b t) x y =
      A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t) :=
  curriedPartialX_eq_of_hasDerivAt (hasDerivAt_x_convHeat2DSol A C x y t)

/-- Vertical partial derivative `curriedPartialY` of `convHeat2DSol`. -/
theorem curriedPartialY_convHeat2DSol (A C x y t : ℝ) :
    curriedPartialY (fun a b ↦ convHeat2DSol A C a b t) x y =
      -(A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t)) :=
  curriedPartialY_eq_of_hasDerivAt (hasDerivAt_y_convHeat2DSol A C x y t)

/-- Exact second horizontal spatial derivative via `HasDerivAt` of `curriedPartialX`. -/
theorem hasDerivAt_curriedPartialX_convHeat2DSol (A C x y t : ℝ) :
    HasDerivAt (fun x' ↦ curriedPartialX (fun a b ↦ convHeat2DSol A C a b t) x' y)
      (-convHeat2DSol A C x y t) x := by
  rw [show (fun x' ↦ curriedPartialX (fun a b ↦ convHeat2DSol A C a b t) x' y) =
      fun x' ↦ A * Real.exp (-t) * Real.cos (y + C * t) * Real.cos (x' + C * t) from
    funext fun x' ↦ (curriedPartialX_convHeat2DSol A C x' y t).trans (by ring)]
  exact (((hasDerivAt_id' x).add_const (C * t)).cos.const_mul
    (A * Real.exp (-t) * Real.cos (y + C * t))).congr_deriv (by simp [convHeat2DSol_apply]; ring)

/-- Exact second vertical spatial derivative via `HasDerivAt` of `curriedPartialY`. -/
theorem hasDerivAt_curriedPartialY_convHeat2DSol (A C x y t : ℝ) :
    HasDerivAt (fun y' ↦ curriedPartialY (fun a b ↦ convHeat2DSol A C a b t) x y')
      (-convHeat2DSol A C x y t) y := by
  rw [show (fun y' ↦ curriedPartialY (fun a b ↦ convHeat2DSol A C a b t) x y') =
      fun y' ↦ -(A * Real.exp (-t) * Real.sin (x + C * t)) * Real.sin (y' + C * t) from
    funext fun y' ↦ (curriedPartialY_convHeat2DSol A C x y' t).trans (by ring)]
  exact (((hasDerivAt_id' y).add_const (C * t)).sin.const_mul
    (-(A * Real.exp (-t) * Real.sin (x + C * t)))).congr_deriv (by simp [convHeat2DSol_apply])

/-- Second-order horizontal partial derivative `curriedPartialXX` of `convHeat2DSol`. -/
theorem curriedPartialXX_convHeat2DSol (A C x y t : ℝ) :
    curriedPartialXX (fun a b ↦ convHeat2DSol A C a b t) x y = -convHeat2DSol A C x y t :=
  (curriedPartialXX_apply _ x y).trans (hasDerivAt_curriedPartialX_convHeat2DSol A C x y t).deriv

/-- Second-order vertical partial derivative `curriedPartialYY` of `convHeat2DSol`. -/
theorem curriedPartialYY_convHeat2DSol (A C x y t : ℝ) :
    curriedPartialYY (fun a b ↦ convHeat2DSol A C a b t) x y = -convHeat2DSol A C x y t :=
  (curriedPartialYY_apply _ x y).trans (hasDerivAt_curriedPartialY_convHeat2DSol A C x y t).deriv

/-- Second-order horizontal derivative `iteratedDeriv 2` of `convHeat2DSol`. -/
theorem iteratedDeriv_two_x_convHeat2DSol (A C x y t : ℝ) :
    iteratedDeriv 2 (fun x' ↦ convHeat2DSol A C x' y t) x = -convHeat2DSol A C x y t := by
  rw [show (fun x' ↦ convHeat2DSol A C x' y t) =
      fun x' ↦ (A * Real.exp (-t) * Real.cos (y + C * t)) * Real.sin (x' + C * t) from
    funext fun x' ↦ by simp only [convHeat2DSol_apply]; ring,
    show (2 : ℕ) = 2 * 1 from rfl, iteratedDeriv_even_const_mul_sin_add]
  simp only [pow_one, convHeat2DSol_apply]; ring

/-- Second-order vertical derivative `iteratedDeriv 2` of `convHeat2DSol`. -/
theorem iteratedDeriv_two_y_convHeat2DSol (A C x y t : ℝ) :
    iteratedDeriv 2 (fun y' ↦ convHeat2DSol A C x y' t) y = -convHeat2DSol A C x y t := by
  rw [show (fun y' ↦ convHeat2DSol A C x y' t) =
      fun y' ↦ (A * Real.exp (-t) * Real.sin (x + C * t)) * Real.cos (y' + C * t) from rfl,
    show (2 : ℕ) = 2 * 1 from rfl, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_add_const 2 Real.cos (C * t)) y,
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_cos]
  simp [convHeat2DSol_apply]

/-- Pointwise PDE identity for `convHeat2DSol`:
$u_t + \partial_x(-C u) + \partial_y(-C u) = \partial_x(D u_x) + \partial_y(D u_y) + (2D - 1) u$
everywhere on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem convHeat2DSol_solves_pde (A C D x y t : ℝ) :
    HasDerivAt (fun t' ↦ convHeat2DSol A C x y t')
      (-(curriedDiv2D (fun a b ↦ -C * convHeat2DSol A C a b t)
          (fun a b ↦ -C * convHeat2DSol A C a b t) x y) +
        curriedDiv2D (fun a b ↦ D * curriedPartialX (fun c d ↦ convHeat2DSol A C c d t) a b)
          (fun a b ↦ D * curriedPartialY (fun c d ↦ convHeat2DSol A C c d t) a b) x y +
        (2 * D - 1) * convHeat2DSol A C x y t) t := by
  rw [curriedDiv2D_apply, curriedDiv2D_apply, curriedPartialX_const_mul, curriedPartialY_const_mul,
    curriedPartialX_convHeat2DSol, curriedPartialY_convHeat2DSol, curriedPartialX_const_mul,
    curriedPartialY_const_mul, curriedPartialX_curriedPartialX, curriedPartialY_curriedPartialY,
    curriedPartialXX_convHeat2DSol, curriedPartialYY_convHeat2DSol]
  exact (hasDerivAt_t_convHeat2DSol A C x y t).congr_deriv (by simp [convHeat2DSol_apply]; ring)

/-- `convHeat2DSol` satisfies `IsParabolicIBVP2D` on `(-1, 1) × (-1, 1) × (0, 5]` for all
`A, C, D : ℝ`. -/
theorem convHeat2DSol_isParabolicIBVP2D (A C D : ℝ) :
    IsParabolicIBVP2D (fun u ↦ -C * u) (fun u ↦ -C * u) (fun q₁ _ ↦ D * q₁) (fun _ q₂ ↦ D * q₂)
      (fun u _ _ _ ↦ (2 * D - 1) * u) (fun x y ↦ convHeat2DSol A C x y 0) (convHeat2DSol A C)
      (-1) 1 (-1) 1 5 (convHeat2DSol A C) :=
  ⟨by norm_num, by norm_num, by norm_num, fun p _ t _ ↦
    ⟨(hasDerivAt_x_convHeat2DSol A C p.1 p.2 t).differentiableAt,
      (hasDerivAt_y_convHeat2DSol A C p.1 p.2 t).differentiableAt,
      ((hasDerivAt_x_convHeat2DSol A C p.1 p.2 t).const_mul (-C)).differentiableAt,
      ((hasDerivAt_y_convHeat2DSol A C p.1 p.2 t).const_mul (-C)).differentiableAt,
      ((hasDerivAt_curriedPartialX_convHeat2DSol A C p.1 p.2 t).const_mul D).differentiableAt,
      ((hasDerivAt_curriedPartialY_convHeat2DSol A C p.1 p.2 t).const_mul D).differentiableAt,
      convHeat2DSol_solves_pde A C D p.1 p.2 t⟩, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Unit-amplitude specialization (`A = 1`) of `convHeat2DSol_isParabolicIBVP2D`. -/
theorem convHeat2DSol_one_isParabolicIBVP2D (C D : ℝ) :
    IsParabolicIBVP2D (fun u ↦ -C * u) (fun u ↦ -C * u) (fun q₁ _ ↦ D * q₁) (fun _ q₂ ↦ D * q₂)
      (fun u _ _ _ ↦ (2 * D - 1) * u) (fun x y ↦ convHeat2DSol 1 C x y 0) (convHeat2DSol 1 C)
      (-1) 1 (-1) 1 5 (convHeat2DSol 1 C) := convHeat2DSol_isParabolicIBVP2D 1 C D

/-- Diffusion-scaled amplitude specialization (`A = D`) of `convHeat2DSol_isParabolicIBVP2D`. -/
theorem convHeat2DSol_diff_isParabolicIBVP2D (C D : ℝ) :
    IsParabolicIBVP2D (fun u ↦ -C * u) (fun u ↦ -C * u) (fun q₁ _ ↦ D * q₁) (fun _ q₂ ↦ D * q₂)
      (fun u _ _ _ ↦ (2 * D - 1) * u) (fun x y ↦ convHeat2DSol D C x y 0) (convHeat2DSol D C)
      (-1) 1 (-1) 1 5 (convHeat2DSol D C) := convHeat2DSol_isParabolicIBVP2D D C D

/-- First-order LDG system instantiation for `convHeat2DSol` on `(-1, 1) × (-1, 1) × (0, 5]`. -/
theorem convHeat2DSol_isFirstOrderPDESystem2D (A C D : ℝ) :
    IsFirstOrderPDESystem2D (fun u ↦ -C * u) (fun u ↦ -C * u) (fun q₁ _ ↦ D * q₁)
      (fun _ q₂ ↦ D * q₂) (fun u _ _ _ ↦ (2 * D - 1) * u) (fun x y ↦ convHeat2DSol A C x y 0)
      (convHeat2DSol A C) (-1) 1 (-1) 1 5 (convHeat2DSol A C)
      (fun x y t ↦ A * Real.exp (-t) * Real.cos (x + C * t) * Real.cos (y + C * t))
      (fun x y t ↦ -(A * Real.exp (-t) * Real.sin (x + C * t) * Real.sin (y + C * t))) :=
  (isFirstOrderPDESystem2D_iff_isParabolicIBVP2D
    (fun p _ t _ ↦ (curriedPartialX_convHeat2DSol A C p.1 p.2 t).symm)
    (fun p _ t _ ↦ (curriedPartialY_convHeat2DSol A C p.1 p.2 t).symm)).mpr
      (convHeat2DSol_isParabolicIBVP2D A C D)

end ConvectiveHeat2D
end Papers.arxiv_2410_02927
