module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Papapantoleon, Jasper Rou, "A
   time-stepping deep gradient flow method for option pricing in (rough) diffusion models",
   arXiv:2403.00746 (v2), https://arxiv.org/abs/2403.00746. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00746.DivergenceOperator
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Time-Stepping Variational Formulation and Deep Gradient Flow Algorithm

This module formalizes Section 3 (`sec:TDGF`) of Papapantoleon and Rou (`arXiv:2403.00746v2`),
introducing the backward-Euler time discretization with explicit convection, proving the
equivalence between the time-step PDE and an elliptic energy minimization problem (Lemma 3.2),
and formalizing the Monte Carlo empirical cost functional and Time Deep Gradient Flow (TDGF)
training algorithm (Algorithm 1).

## Main declarations

- `Papers.«arxiv-2403.00746».timeStepSize`, `Papers.«arxiv-2403.00746».timeGridPoint`: uniform
  time discretization step `h = T / N` and grid points `t_k = k h`.
- `Papers.«arxiv-2403.00746».explicitConvection`: explicit convection term `F(u) = b · ∇u`.
- `Papers.«arxiv-2403.00746».SolvesTimeStepPDE`, `Papers.«arxiv-2403.00746».TimeSteppingScheme`:
  semi-implicit backward-Euler time-step PDE and multi-step scheme with initial condition `U^0 = Ψ`.
- `Papers.«arxiv-2403.00746».energyFunctional`: variational energy functional `I^k(u)`.
- `Papers.«arxiv-2403.00746».integration_by_parts_symmetric`: symmetric divergence-form
  integration-by-parts identity for compactly supported smooth test functions in `Ω`.
- `Papers.«arxiv-2403.00746».energyFunctional_perturbation_eq`: exact quadratic expansion of
  `i^k(τ) = I^k(U^k + τ v)`.
- `Papers.«arxiv-2403.00746».lemma_variational_formulation`: Lemma 3.2 (`lem_var-form`), proving
  equivalence of `SolvesTimeStepPDE` and energy minimization over smooth perturbations supported
  in `Ω`, together with strict minimizer uniqueness (`lemma_variational_uniqueness`).
- `Papers.«arxiv-2403.00746».dirichletEnergyDensity`, `Papers.«arxiv-2403.00746».continuousCost`,
  `Papers.«arxiv-2403.00746».empiricalEnergyTerm`, `Papers.«arxiv-2403.00746».empiricalCost`:
  Dirichlet energy density `ℰ[u]`, continuous training loss `L^k(u)`, and Monte Carlo
  approximations `N^k(θ; x)` and `L^k(θ; x)`.
- `Papers.«arxiv-2403.00746».tdgfInnerStep`, `Papers.«arxiv-2403.00746».tdgfTimeStep`,
  `Papers.«arxiv-2403.00746».tdgfAlgorithm`: Time Deep Gradient Flow method (Algorithm 1).

## Source correspondence

- `sec:time`, `eq:discretization`, `eq:discretization2`: `timeStepSize`, `timeGridPoint`,
  `explicitConvection`, `SolvesTimeStepPDE`, `solvesTimeStepPDE_iff_divided`,
  `TimeSteppingScheme`.
- `sec:variational`, `lem_var-form`: `energyFunctional`, `firstVariation`,
  `integration_by_parts_symmetric`, `firstVariation_eq_pde_pairing`,
  `energyFunctional_perturbation_eq`, `hasDerivAt_energyFunctional_perturbation`,
  `lemma_variational_formulation`, `lemma_variational_uniqueness`.
- `sec:neural`, `alg:time_DNM`: `dirichletEnergyDensity`, `continuousCost`,
  `continuousCost_eq_energyFunctional`, `empiricalEnergyTerm`, `empiricalCost`,
  `tdgfInnerStep`, `tdgfTimeStep`, `tdgfAlgorithm`.
-/

namespace Papers.arxiv_2403_00746

open MeasureTheory Filter Set
open scoped Matrix Topology ContDiff

public section

/-! ### Subsection 3.1: Time discretization -/

/-- Uniform time step size `h = T / N` for dividing `(0, T]` into `N` equal subintervals. -/
@[expose]
noncomputable def timeStepSize (T : ℝ) (N : ℕ) : ℝ :=
  T / (N : ℝ)

theorem timeStepSize_def (T : ℝ) (N : ℕ) :
    timeStepSize T N = T / (N : ℝ) :=
  rfl

/-- Uniform time grid point `t_k = k * (T / N)`. -/
@[expose]
noncomputable def timeGridPoint (T : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * timeStepSize T N

theorem timeGridPoint_def (T : ℝ) (N k : ℕ) :
    timeGridPoint T N k = (k : ℝ) * timeStepSize T N :=
  rfl

@[simp]
theorem timeGridPoint_zero (T : ℝ) (N : ℕ) :
    timeGridPoint T N 0 = 0 := by
  simp [timeGridPoint_def]

theorem timeGridPoint_succ_sub (T : ℝ) (N k : ℕ) :
    timeGridPoint T N (k + 1) - timeGridPoint T N k = timeStepSize T N := by
  simp only [timeGridPoint_def, Nat.cast_add, Nat.cast_one]
  ring

theorem timeGridPoint_last {N : ℕ} (hN : N ≠ 0) (T : ℝ) :
    timeGridPoint T N N = T := by
  simp only [timeGridPoint_def, timeStepSize_def]
  exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)

/-- Explicit convection operator `F(u)(x) = b(x) · ∇u(x)` evaluated at the previous time step. -/
@[expose]
noncomputable def explicitConvection {n : ℕ}
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  dotProduct (b x) (grad u x)

theorem explicitConvection_def {n : ℕ}
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) :
    explicitConvection b u = fun x ↦ dotProduct (b x) (grad u x) :=
  rfl

@[simp]
theorem explicitConvection_apply {n : ℕ}
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    explicitConvection b u x = ∑ i : Fin (n + 1), b x i * partialDeriv i u x :=
  rfl

/-- Time-step PDE residual at step `k`:
`(U^k - U^{k-1}) + h (-∇ · (A ∇U^k) + r U^k + F(U^{k-1}))`. -/
@[expose]
noncomputable def timeStepResidual {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (U_curr x - U_prev x) +
    h * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x + r * U_curr x +
      explicitConvection b U_prev x)

theorem timeStepResidual_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ) :
    timeStepResidual A b r h U_prev U_curr = fun x ↦
      (U_curr x - U_prev x) +
        h * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x + r * U_curr x +
          explicitConvection b U_prev x) :=
  rfl

@[simp]
theorem timeStepResidual_apply {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    timeStepResidual A b r h U_prev U_curr x =
      (U_curr x - U_prev x) +
        h * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x + r * U_curr x +
          explicitConvection b U_prev x) :=
  rfl

/-- Semi-implicit backward-Euler time-step PDE on `Ω`:
`(U^k - U^{k-1}) + h (-∇ · (A ∇U^k) + r U^k + F(U^{k-1})) = 0` on `Ω`. -/
@[expose]
def SolvesTimeStepPDE {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∀ x ∈ Ω, timeStepResidual A b r h U_prev U_curr x = 0

theorem solvesTimeStepPDE_iff {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) :
    SolvesTimeStepPDE A b r h U_prev U_curr Ω ↔
      ∀ x ∈ Ω, timeStepResidual A b r h U_prev U_curr x = 0 :=
  Iff.rfl

/-- Equivalence between the multiplied time-step PDE and the divided backward-Euler form
`(U^k - U^{k-1}) / h - ∇ · (A ∇U^k) + F(U^{k-1}) + r U^k = 0` for `h ≠ 0`. -/
theorem solvesTimeStepPDE_iff_divided {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    {r h : ℝ} (hh : h ≠ 0) (U_prev U_curr : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) :
    SolvesTimeStepPDE A b r h U_prev U_curr Ω ↔
      ∀ x ∈ Ω,
        (U_curr x - U_prev x) / h - divergence (fun y ↦ A y *ᵥ grad U_curr y) x +
          explicitConvection b U_prev x + r * U_curr x = 0 := by
  refine forall₂_congr fun x _ ↦ ?_
  simp only [timeStepResidual_apply]
  constructor
  · intro h0
    calc
      (U_curr x - U_prev x) / h - divergence (fun y ↦ A y *ᵥ grad U_curr y) x +
          explicitConvection b U_prev x + r * U_curr x
        = ((U_curr x - U_prev x) +
            h * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x + r * U_curr x +
              explicitConvection b U_prev x)) / h := by
          field_simp [hh]
          ring
      _ = 0 := by rw [h0, zero_div]
  · intro h0
    calc
      (U_curr x - U_prev x) +
          h * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x + r * U_curr x +
            explicitConvection b U_prev x)
        = h * ((U_curr x - U_prev x) / h - divergence (fun y ↦ A y *ᵥ grad U_curr y) x +
            explicitConvection b U_prev x + r * U_curr x) := by
          field_simp [hh]
          ring
      _ = 0 := by rw [h0, mul_zero]

/-- Full `N`-step backward-Euler discretization scheme with initial condition `U^0 = Ψ` on `Ω`. -/
@[expose]
def TimeSteppingScheme {n : ℕ}
    (A : ℕ → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : ℕ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (N : ℕ) (Ω : Set (Fin (n + 1) → ℝ))
    (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (U : ℕ → (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  (∀ x ∈ Ω, U 0 x = Ψ x) ∧
    ∀ k : ℕ, k < N → SolvesTimeStepPDE (A (k + 1)) (b (k + 1)) r h (U k) (U (k + 1)) Ω

/-! ### Subsection 3.2: Variational formulation and Lemma 3.2 -/

/-- Variational energy functional
`I^k(u) = (1/2) ‖u - U^{k-1}‖_{L^2(Ω)}^2 + h ∫_Ω ((1/2)((∇u)^T A ∇u + r u^2) + F(U^{k-1}) u) dx`. -/
@[expose]
noncomputable def energyFunctional {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω, (u x - U_prev x) ^ 2) +
    h * (∫ x in Ω,
      ((1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2) +
        explicitConvection b U_prev x * u x))

theorem energyFunctional_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ) :
    energyFunctional A b r h U_prev Ω u =
      (1 / 2 : ℝ) * (∫ x in Ω, (u x - U_prev x) ^ 2) +
        h * (∫ x in Ω,
          ((1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2) +
            explicitConvection b U_prev x * u x)) :=
  rfl

/-- Integrability of the baseline energy densities of `u` over `Ω`. -/
@[expose]
def HasFiniteEnergy {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  IntegrableOn (fun x ↦ (u x - U_prev x) ^ 2) Ω ∧
    IntegrableOn (fun x ↦
      (1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2) +
        explicitConvection b U_prev x * u x) Ω

/-- First variation `δI^k(u)[v]` of `energyFunctional` at `u` in direction `v`. -/
@[expose]
noncomputable def firstVariation {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev u : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (v : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  ∫ x in Ω,
    ((u x - U_prev x) * v x +
      h * (dotProduct (A x *ᵥ grad u x) (grad v x) +
        (r * u x + explicitConvection b U_prev x) * v x))

theorem firstVariation_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev u : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (v : (Fin (n + 1) → ℝ) → ℝ) :
    firstVariation A b r h U_prev u Ω v =
      ∫ x in Ω,
        ((u x - U_prev x) * v x +
          h * (dotProduct (A x *ᵥ grad u x) (grad v x) +
            (r * u x + explicitConvection b U_prev x) * v x)) :=
  rfl

private theorem contDiff_one_of_infty {n : ℕ} {v : (Fin (n + 1) → ℝ) → ℝ}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ 1 v :=
  hv.of_le (by simp)

private theorem contDiff_partialDeriv_one {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ 2 u) (j : Fin (n + 1)) :
    ContDiff ℝ 1 (partialDeriv j u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem contDiff_mulVec_grad {n : ℕ}
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin (n + 1)) :
    ContDiff ℝ 1 (fun y ↦ (A y *ᵥ grad u y) i) := by
  simp only [Matrix.mulVec, dotProduct, grad_apply]
  exact ContDiff.sum fun j _ ↦ (hA i j).mul (contDiff_partialDeriv_one hu j)

private theorem continuous_divergence_mulVec_grad {n : ℕ}
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (divergence (fun y ↦ A y *ᵥ grad u y)) :=
  continuous_finsetSum _ fun i _ ↦
    ((contDiff_mulVec_grad hA hu i).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuousOn_explicitConvection {n : ℕ}
    {b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {Ω : Set (Fin (n + 1) → ℝ)}
    (hb : ContinuousOn b Ω) {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    ContinuousOn (explicitConvection b u) Ω := by
  change ContinuousOn (fun x ↦ ∑ i : Fin (n + 1), b x i * partialDeriv i u x) Ω
  refine continuousOn_finsetSum _ fun i _ ↦ ((continuous_apply i).comp_continuousOn hb).mul ?_
  exact ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn

private theorem grad_eq_zero_of_notMem_tsupport {n : ℕ}
    {v : (Fin (n + 1) → ℝ) → ℝ} {x : Fin (n + 1) → ℝ} (hx : x ∉ tsupport v) :
    grad v x = 0 := by
  ext i
  simp [grad_apply, partialDeriv_apply, fderiv_of_notMem_tsupport ℝ hx]

private theorem integrableOn_of_tsupport_subset {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContinuousOn f Ω)
    (hzero : ∀ x ∉ tsupport v, f x = 0) :
    IntegrableOn f Ω :=
  ((hf.mono hv_Ω).integrableOn_compact hv_supp).of_forall_sdiff_eq_zero hΩ.measurableSet
    fun x hx ↦ hzero x hx.2

private theorem setIntegral_add_three {n : ℕ} {Ω : Set (Fin (n + 1) → ℝ)}
    {f g k : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) (hk : IntegrableOn k Ω) :
    (∫ x in Ω, (f x + (g x + k x))) =
      (∫ x in Ω, f x) + ((∫ x in Ω, g x) + (∫ x in Ω, k x)) := by
  calc
    (∫ x in Ω, (f x + (g x + k x))) = ∫ x in Ω, (f + (g + k)) x := rfl
    _ = (∫ x in Ω, f x) + (∫ x in Ω, (g + k) x) := integral_add hf (hg.add hk)
    _ = (∫ x in Ω, f x) + (∫ x in Ω, (g x + k x)) := rfl
    _ = (∫ x in Ω, f x) + ((∫ x in Ω, g x) + (∫ x in Ω, k x)) := by
        rw [integral_add hg hk]

private theorem setIntegral_quad_nonneg {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef)
    {r h : ℝ} (hh : 0 < h) (hrh : 0 < 1 + r * h)
    (v : (Fin (n + 1) → ℝ) → ℝ) :
    0 ≤ (1 + r * h) * (∫ x in Ω, (v x) ^ 2) +
      h * (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) := by
  have hq1 : 0 ≤ ∫ x in Ω, (v x) ^ 2 :=
    setIntegral_nonneg hΩ.measurableSet fun x _ ↦ sq_nonneg (v x)
  have hq2 : 0 ≤ ∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x) := by
    refine setIntegral_nonneg hΩ.measurableSet fun x hx ↦ ?_
    simpa using (hA_psd x hx).dotProduct_mulVec_nonneg (grad v x)
  exact add_nonneg (mul_nonneg hrh.le hq1) (mul_nonneg hh.le hq2)

/-- Divergence-form integration by parts on `Ω` for a `C^1` matrix `A`, `C^2` function `u`,
and smooth compactly supported test function `v` with `tsupport v ⊆ Ω`:
`∫_Ω (A ∇u) · ∇v dx = - ∫_Ω v (∇ · (A ∇u)) dx`. -/
theorem integration_by_parts_symmetric {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω) :
    (∫ x in Ω, dotProduct (A x *ᵥ grad u x) (grad v x)) =
      -∫ x in Ω, v x * divergence (fun y ↦ A y *ᵥ grad u y) x := by
  have hv1 : ContDiff ℝ 1 v := contDiff_one_of_infty hv
  have hAu1 := contDiff_mulVec_grad hA_diff hu
  let F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y ↦ v y • (A y *ᵥ grad u y)
  have hF1 : ContDiff ℝ 1 F := contDiff_pi.mpr fun i ↦ hv1.mul (hAu1 i)
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hv_supp fun x hx ↦ ?_
    by_contra hnt
    exact hx (by simp [F, image_eq_zero_of_notMem_tsupport hnt])
  have hdiv0 := (MeasureTheory.integral_divergence_eq_zero hF1 hF_supp).2
  have hpt : ∀ x, (∑ i : Fin (n + 1), fderiv ℝ F x (Pi.single i 1) i) =
      dotProduct (grad v x) (A x *ᵥ grad u x) +
        v x * divergence (fun y ↦ A y *ᵥ grad u y) x := by
    intro x
    have hcomp : ∀ i : Fin (n + 1),
        fderiv ℝ F x (Pi.single i 1) i =
          partialDeriv i (fun y ↦ v y * (A y *ᵥ grad u y) i) x := by
      intro i
      have hc := ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp x
        (hF1.differentiable one_ne_zero x).hasFDerivAt
      exact (congrFun (congrArg DFunLike.coe hc.fderiv) (Pi.single i 1)).symm
    simp_rw [hcomp]
    have hprod : ∀ i : Fin (n + 1),
        partialDeriv i (fun y ↦ v y * (A y *ᵥ grad u y) i) x =
          partialDeriv i v x * (A x *ᵥ grad u x) i +
            v x * partialDeriv i (fun y ↦ (A y *ᵥ grad u y) i) x := by
      intro i
      have hdv := hv1.differentiable one_ne_zero x
      have hdA := (hAu1 i).differentiable one_ne_zero x
      change fderiv ℝ (v * fun y ↦ (A y *ᵥ grad u y) i) x (Pi.single i 1) = _
      simp only [partialDeriv_apply, fderiv_mul hdv hdA, add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hprod, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, grad_apply,
      divergence_apply]
  have hint1 : Integrable (fun x ↦ dotProduct (grad v x) (A x *ᵥ grad u x)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · simp only [dotProduct, grad_apply]
      exact continuous_finsetSum _ fun i _ ↦
        (contDiff_partialDeriv_one (hv.of_le (by simp)) i).continuous.mul (hAu1 i).continuous
    · refine HasCompactSupport.of_support_subset_isCompact hv_supp fun x hx ↦ ?_
      by_contra hnt
      exact hx (by simp [grad_eq_zero_of_notMem_tsupport hnt])
  have hint2 : Integrable (fun x ↦ v x * divergence (fun y ↦ A y *ᵥ grad u y) x) := by
    refine (hv1.continuous.mul
      (continuous_divergence_mulVec_grad hA_diff hu)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hv_supp fun x hx ↦ ?_
    by_contra hnt
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hnt])
  simp_rw [hpt] at hdiv0
  rw [integral_add hint1 hint2] at hdiv0
  have hfull : (∫ x, dotProduct (grad v x) (A x *ᵥ grad u x)) =
      -∫ x, v x * divergence (fun y ↦ A y *ᵥ grad u y) x :=
    eq_neg_of_add_eq_zero_left hdiv0
  have hrestr1 : (∫ x in Ω, dotProduct (A x *ᵥ grad u x) (grad v x)) =
      ∫ x, dotProduct (grad v x) (A x *ᵥ grad u x) := by
    rw [setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ dotProduct_comm _ _]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [grad_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hv_Ω hmem)]
  have hrestr2 : (∫ x in Ω, v x * divergence (fun y ↦ A y *ᵥ grad u y) x) =
      ∫ x, v x * divergence (fun y ↦ A y *ᵥ grad u y) x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hv_Ω hmem)]
  rw [hrestr1, hrestr2, hfull]

/-- First variation equals the `L^2(Ω)` pairing of `v` with the time-step PDE residual. -/
theorem firstVariation_eq_pde_pairing {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hb_cont : ContinuousOn b Ω)
    (r h : ℝ)
    {U_prev : (Fin (n + 1) → ℝ) → ℝ} (hU_prev : ContDiff ℝ 1 U_prev)
    {U_curr : (Fin (n + 1) → ℝ) → ℝ} (hU_curr : ContDiff ℝ 2 U_curr)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω) :
    firstVariation A b r h U_prev U_curr Ω v =
      ∫ x in Ω, v x * timeStepResidual A b r h U_prev U_curr x := by
  have hv1 : ContDiff ℝ 1 v := contDiff_one_of_infty hv
  have hAu1 := contDiff_mulVec_grad hA_diff hU_curr
  have hdiv_cont := continuous_divergence_mulVec_grad hA_diff hU_curr
  have hconv_cont := continuousOn_explicitConvection hb_cont hU_prev
  have hi1 : IntegrableOn (fun x ↦ (U_curr x - U_prev x) * v x) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω
      ((hU_curr.continuous.sub hU_prev.continuous).mul hv1.continuous).continuousOn
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hi2 : IntegrableOn (fun x ↦ h * dotProduct (A x *ᵥ grad U_curr x) (grad v x)) Ω := by
    refine integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω ?_
      fun x hx ↦ by simp [grad_eq_zero_of_notMem_tsupport hx]
    refine continuousOn_const.mul ?_
    simp only [dotProduct, grad_apply]
    exact continuousOn_finsetSum _ fun i _ ↦
      ((hAu1 i).continuous.mul
        (contDiff_partialDeriv_one (hv.of_le (by simp)) i).continuous).continuousOn
  have hi3 : IntegrableOn (fun x ↦ h * ((r * U_curr x + explicitConvection b U_prev x) * v x)) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω
      (continuousOn_const.mul
        (((continuousOn_const.mul hU_curr.continuous.continuousOn).add hconv_cont).mul
          hv1.continuous.continuousOn))
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hi4 : IntegrableOn (fun x ↦ h * (v x * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x))) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω
      (continuousOn_const.mul (hv1.continuous.mul hdiv_cont.neg).continuousOn)
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hlhs : firstVariation A b r h U_prev U_curr Ω v =
      (∫ x in Ω, (U_curr x - U_prev x) * v x) +
        (h * (∫ x in Ω, dotProduct (A x *ᵥ grad U_curr x) (grad v x)) +
          ∫ x in Ω, h * ((r * U_curr x + explicitConvection b U_prev x) * v x)) := by
    simp only [firstVariation_def, mul_add]
    rw [setIntegral_add_three hi1 hi2 hi3, integral_const_mul]
  have hrhs : (∫ x in Ω, v x * timeStepResidual A b r h U_prev U_curr x) =
      (∫ x in Ω, (U_curr x - U_prev x) * v x) +
        (-h * (∫ x in Ω, v x * divergence (fun y ↦ A y *ᵥ grad U_curr y) x) +
          ∫ x in Ω, h * ((r * U_curr x + explicitConvection b U_prev x) * v x)) := by
    have hrew : (fun x ↦ v x * timeStepResidual A b r h U_prev U_curr x) =
        fun x ↦ (U_curr x - U_prev x) * v x +
          (h * (v x * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x)) +
            h * ((r * U_curr x + explicitConvection b U_prev x) * v x)) := by
      ext x
      simp only [timeStepResidual_apply]
      ring
    have h4eq : (∫ x in Ω, h * (v x * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x))) =
        -h * ∫ x in Ω, v x * divergence (fun y ↦ A y *ᵥ grad U_curr y) x := by
      have hfn : (fun x ↦ h * (v x * (-divergence (fun y ↦ A y *ᵥ grad U_curr y) x))) =
          fun x ↦ (-h) * (v x * divergence (fun y ↦ A y *ᵥ grad U_curr y) x) := by
        ext x; ring
      rw [hfn, integral_const_mul]
    rw [hrew, setIntegral_add_three hi1 hi4 hi3, h4eq]
  rw [hlhs, hrhs, integration_by_parts_symmetric hΩ hA_diff hU_curr hv hv_supp hv_Ω]
  ring

private theorem grad_add_smul {n : ℕ}
    {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (τ : ℝ) (x : Fin (n + 1) → ℝ) :
    grad (fun y ↦ u y + τ * v y) x = grad u x + τ • grad v x := by
  ext i
  have hdu := hu.differentiable one_ne_zero x
  have hdv := hv.differentiable one_ne_zero x
  change fderiv ℝ (u + fun y ↦ τ * v y) x (Pi.single i 1) = _
  rw [fderiv_add hdu (hdv.const_mul τ), fderiv_const_mul hdv]
  simp [grad_apply, partialDeriv_apply]

/-- Exact quadratic expansion of `i^k(τ) = I^k(U^k + τ v)` around `τ = 0`. -/
theorem energyFunctional_perturbation_eq {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm)
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hb_cont : ContinuousOn b Ω)
    (r h : ℝ)
    {U_prev : (Fin (n + 1) → ℝ) → ℝ} (hU_prev : ContDiff ℝ 1 U_prev)
    {U_curr : (Fin (n + 1) → ℝ) → ℝ} (hU_curr : ContDiff ℝ 2 U_curr)
    (henergy : HasFiniteEnergy A b r U_prev Ω U_curr)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω)
    (τ : ℝ) :
    energyFunctional A b r h U_prev Ω (fun x ↦ U_curr x + τ * v x) =
      energyFunctional A b r h U_prev Ω U_curr +
        τ * firstVariation A b r h U_prev U_curr Ω v +
        (τ ^ 2 / 2) *
          ((1 + r * h) * (∫ x in Ω, (v x) ^ 2) +
            h * (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x))) := by
  have hv1 : ContDiff ℝ 1 v := contDiff_one_of_infty hv
  have hAu1 := contDiff_mulVec_grad hA_diff hU_curr
  have hAv1 := contDiff_mulVec_grad hA_diff (hv.of_le (by simp))
  have hconv_cont := continuousOn_explicitConvection hb_cont hU_prev
  have hi_uv : IntegrableOn (fun x ↦ (U_curr x - U_prev x) * v x) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω
      ((hU_curr.continuous.sub hU_prev.continuous).mul hv1.continuous).continuousOn
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_v2 : IntegrableOn (fun x ↦ (v x) ^ 2) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω (hv1.continuous.pow 2).continuousOn
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_en_lin_base : IntegrableOn (fun x ↦
      dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
        (r * U_curr x + explicitConvection b U_prev x) * v x) Ω := by
    refine integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω ?_ fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx, grad_eq_zero_of_notMem_tsupport hx]
    refine ContinuousOn.add ?_ ?_
    · simp only [dotProduct, grad_apply]
      exact continuousOn_finsetSum _ fun i _ ↦
        ((hAu1 i).continuous.mul
          (contDiff_partialDeriv_one (hv.of_le (by simp)) i).continuous).continuousOn
    · exact ((continuousOn_const.mul hU_curr.continuous.continuousOn).add hconv_cont).mul
        hv1.continuous.continuousOn
  have hint_gvAgv : IntegrableOn (fun x ↦ dotProduct (grad v x) (A x *ᵥ grad v x)) Ω := by
    refine integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω ?_
      fun x hx ↦ by simp [grad_eq_zero_of_notMem_tsupport hx]
    simp only [dotProduct, grad_apply]
    exact continuousOn_finsetSum _ fun i _ ↦
      ((contDiff_partialDeriv_one (hv.of_le (by simp)) i).continuous.mul
        (hAv1 i).continuous).continuousOn
  have h1 : (∫ x in Ω, ((U_curr x + τ * v x) - U_prev x) ^ 2) =
      (∫ x in Ω, (U_curr x - U_prev x) ^ 2) +
        2 * τ * (∫ x in Ω, (U_curr x - U_prev x) * v x) +
        τ ^ 2 * (∫ x in Ω, (v x) ^ 2) := by
    have hpt1 : (fun x ↦ ((U_curr x + τ * v x) - U_prev x) ^ 2) =
        fun x ↦ (U_curr x - U_prev x) ^ 2 +
          (2 * τ * ((U_curr x - U_prev x) * v x) + τ ^ 2 * (v x) ^ 2) := by
      ext x; ring
    rw [hpt1, setIntegral_add_three henergy.1 (hi_uv.const_mul (2 * τ))
      (hint_v2.const_mul (τ ^ 2)), integral_const_mul, integral_const_mul]
    ring
  have h2 : (∫ x in Ω,
        ((1 / 2 : ℝ) * (dotProduct (grad (fun y ↦ U_curr y + τ * v y) x)
            (A x *ᵥ grad (fun y ↦ U_curr y + τ * v y) x) +
          r * (U_curr x + τ * v x) ^ 2) +
        explicitConvection b U_prev x * (U_curr x + τ * v x))) =
      (∫ x in Ω,
        ((1 / 2 : ℝ) * (dotProduct (grad U_curr x) (A x *ᵥ grad U_curr x) + r * (U_curr x) ^ 2) +
          explicitConvection b U_prev x * U_curr x)) +
        τ * (∫ x in Ω, (dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
          (r * U_curr x + explicitConvection b U_prev x) * v x)) +
        (τ ^ 2 / 2) * ((∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) +
          r * (∫ x in Ω, (v x) ^ 2)) := by
    have hpt2 : EqOn
        (fun x ↦ (1 / 2 : ℝ) * (dotProduct (grad (fun y ↦ U_curr y + τ * v y) x)
            (A x *ᵥ grad (fun y ↦ U_curr y + τ * v y) x) +
          r * (U_curr x + τ * v x) ^ 2) +
          explicitConvection b U_prev x * (U_curr x + τ * v x))
        (fun x ↦
          ((1 / 2 : ℝ) * (dotProduct (grad U_curr x) (A x *ᵥ grad U_curr x) + r * (U_curr x) ^ 2) +
            explicitConvection b U_prev x * U_curr x) +
          (τ * (dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
            (r * U_curr x + explicitConvection b U_prev x) * v x) +
          (τ ^ 2 / 2) * (dotProduct (grad v x) (A x *ᵥ grad v x) + r * (v x) ^ 2))) Ω := by
      intro x hx
      dsimp only
      rw [grad_add_smul (hU_curr.of_le (by simp)) hv1 τ x, Matrix.mulVec_add,
        Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul]
      have hcross : dotProduct (grad U_curr x) (A x *ᵥ grad v x) =
          dotProduct (A x *ᵥ grad U_curr x) (grad v x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hA_symm x hx).eq]
      rw [hcross, dotProduct_comm (grad v x) (A x *ᵥ grad U_curr x)]
      ring
    have hq : IntegrableOn
        (fun x ↦ (τ ^ 2 / 2) * (dotProduct (grad v x) (A x *ᵥ grad v x) + r * (v x) ^ 2)) Ω :=
      (hint_gvAgv.add (hint_v2.const_mul r)).const_mul (τ ^ 2 / 2)
    have hgv_r : (∫ x in Ω, (dotProduct (grad v x) (A x *ᵥ grad v x) + r * (v x) ^ 2)) =
        (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) + r * (∫ x in Ω, (v x) ^ 2) := by
      calc
        (∫ x in Ω, (dotProduct (grad v x) (A x *ᵥ grad v x) + r * (v x) ^ 2))
          = ∫ x in Ω, ((fun y ↦ dotProduct (grad v y) (A y *ᵥ grad v y)) +
              (fun y ↦ r * (v y) ^ 2)) x := rfl
        _ = (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) +
              ∫ x in Ω, r * (v x) ^ 2 := integral_add hint_gvAgv (hint_v2.const_mul r)
        _ = (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) +
              r * (∫ x in Ω, (v x) ^ 2) := by rw [integral_const_mul]
    rw [setIntegral_congr_fun hΩ.measurableSet hpt2,
      setIntegral_add_three henergy.2 (hint_en_lin_base.const_mul τ) hq,
      integral_const_mul, integral_const_mul, hgv_r]
    ring
  have hfv : firstVariation A b r h U_prev U_curr Ω v =
      (∫ x in Ω, (U_curr x - U_prev x) * v x) +
        h * (∫ x in Ω, (dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
          (r * U_curr x + explicitConvection b U_prev x) * v x)) := by
    calc
      firstVariation A b r h U_prev U_curr Ω v
        = ∫ x in Ω, ((fun y ↦ (U_curr y - U_prev y) * v y) +
            (fun y ↦ h * (dotProduct (A y *ᵥ grad U_curr y) (grad v y) +
              (r * U_curr y + explicitConvection b U_prev y) * v y))) x := rfl
      _ = (∫ x in Ω, (U_curr x - U_prev x) * v x) +
            ∫ x in Ω, h * (dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
              (r * U_curr x + explicitConvection b U_prev x) * v x) :=
          integral_add hi_uv (hint_en_lin_base.const_mul h)
      _ = (∫ x in Ω, (U_curr x - U_prev x) * v x) +
            h * (∫ x in Ω, (dotProduct (A x *ᵥ grad U_curr x) (grad v x) +
              (r * U_curr x + explicitConvection b U_prev x) * v x)) := by
          rw [integral_const_mul]
  simp only [energyFunctional_def]
  rw [h1, h2, hfv]
  ring

/-- Derivative of `τ ↦ I^k(U^k + τ v)` at `τ = 0` equals
`firstVariation A b r h U_prev U_curr Ω v`. -/
theorem hasDerivAt_energyFunctional_perturbation {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm)
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hb_cont : ContinuousOn b Ω)
    (r h : ℝ)
    {U_prev : (Fin (n + 1) → ℝ) → ℝ} (hU_prev : ContDiff ℝ 1 U_prev)
    {U_curr : (Fin (n + 1) → ℝ) → ℝ} (hU_curr : ContDiff ℝ 2 U_curr)
    (henergy : HasFiniteEnergy A b r U_prev Ω U_curr)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω) :
    HasDerivAt
      (fun τ : ℝ ↦ energyFunctional A b r h U_prev Ω (fun x ↦ U_curr x + τ * v x))
      (firstVariation A b r h U_prev U_curr Ω v) 0 := by
  let c := energyFunctional A b r h U_prev Ω U_curr
  let d₁ := firstVariation A b r h U_prev U_curr Ω v
  let d₂ := (1 + r * h) * (∫ x in Ω, (v x) ^ 2) +
    h * (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x))
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ * d₁) d₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const d₁
  have hd2 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) * d₂) 0 0 := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 (0 : ℝ)
    simp only [pow_one, mul_zero] at hsq
    simpa using (hsq.div_const 2).mul_const d₂
  have hsum : HasDerivAt (fun τ : ℝ ↦ c + τ * d₁ + (τ ^ 2 / 2) * d₂) (d₁ + 0) 0 :=
    (hd1.const_add c).add hd2
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
  exact energyFunctional_perturbation_eq hΩ hA_symm hA_diff b hb_cont r h hU_prev hU_curr
    henergy hv hv_supp hv_Ω τ

private theorem linear_coeff_eq_zero_of_quad_nonneg {d₁ d₂ : ℝ} (hd₂ : 0 ≤ d₂)
    (hquad : ∀ τ : ℝ, 0 ≤ τ * d₁ + (τ ^ 2 / 2) * d₂) :
    d₁ = 0 := by
  by_contra hne
  have hpos : 0 < d₂ + 1 := by linarith
  have hle := hquad (-d₁ / (d₂ + 1))
  have hcalc : (-d₁ / (d₂ + 1)) * d₁ + ((-d₁ / (d₂ + 1)) ^ 2 / 2) * d₂ =
      -(d₁ ^ 2 * (d₂ + 2)) / (2 * (d₂ + 1) ^ 2) := by
    field_simp [hpos.ne']
    ring
  rw [hcalc] at hle
  have hnum : 0 < d₁ ^ 2 * (d₂ + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
  have hden : 0 < 2 * (d₂ + 1) ^ 2 := by positivity
  have hneg : -(d₁ ^ 2 * (d₂ + 2)) / (2 * (d₂ + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  linarith

/-- **Lemma 3.2 (`lem_var-form`)**: Assuming `A` is symmetric and positive semi-definite on the
open domain `Ω` with `0 < h` and `0 < 1 + r * h`, a `C^2` function `U^k` solves the backward-Euler
time-step PDE on `Ω` if and only if `U^k` minimizes `I^k` over all smooth perturbations `v`
compactly supported in `Ω`. -/
theorem lemma_variational_formulation {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm)
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef)
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hb_cont : ContinuousOn b Ω)
    {r h : ℝ} (hh : 0 < h) (hrh : 0 < 1 + r * h)
    {U_prev : (Fin (n + 1) → ℝ) → ℝ} (hU_prev : ContDiff ℝ 1 U_prev)
    {U_curr : (Fin (n + 1) → ℝ) → ℝ} (hU_curr : ContDiff ℝ 2 U_curr)
    (henergy : HasFiniteEnergy A b r U_prev Ω U_curr) :
    SolvesTimeStepPDE A b r h U_prev U_curr Ω ↔
      ∀ v : (Fin (n + 1) → ℝ) → ℝ,
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
        energyFunctional A b r h U_prev Ω U_curr ≤
          energyFunctional A b r h U_prev Ω (fun x ↦ U_curr x + v x) := by
  constructor
  · intro hpde v hv hv_supp hv_Ω
    have hexp := energyFunctional_perturbation_eq hΩ hA_symm hA_diff b hb_cont r h hU_prev hU_curr
      henergy hv hv_supp hv_Ω 1
    have hfv0 : firstVariation A b r h U_prev U_curr Ω v = 0 := by
      rw [firstVariation_eq_pde_pairing hΩ hA_diff b hb_cont r h hU_prev hU_curr hv hv_supp hv_Ω]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, mul_zero]
    have hsec := setIntegral_quad_nonneg hΩ hA_psd hh hrh v
    have h1 : (fun x ↦ U_curr x + 1 * v x) = fun x ↦ U_curr x + v x := by
      ext x; ring
    rw [h1] at hexp
    linarith
  · intro hmin
    have hfv_zero : ∀ v : (Fin (n + 1) → ℝ) → ℝ,
        ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
        firstVariation A b r h U_prev U_curr Ω v = 0 := by
      intro v hv hv_supp hv_Ω
      refine linear_coeff_eq_zero_of_quad_nonneg (setIntegral_quad_nonneg hΩ hA_psd hh hrh v)
        fun τ ↦ ?_
      have hτ_supp : HasCompactSupport (fun x ↦ τ * v x) := by
        refine HasCompactSupport.of_support_subset_isCompact hv_supp fun x hx ↦ ?_
        by_contra hnt
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnt])
      have hτ_Ω : tsupport (fun x ↦ τ * v x) ⊆ Ω :=
        (closure_mono
          (show Function.support (fun x ↦ τ * v x) ⊆ Function.support v from
            fun _ hx ↦ right_ne_zero_of_mul hx)).trans hv_Ω
      have hle := hmin (fun x ↦ τ * v x) (contDiff_const.mul hv) hτ_supp hτ_Ω
      have hexp := energyFunctional_perturbation_eq hΩ hA_symm hA_diff b hb_cont r h hU_prev hU_curr
        henergy hv hv_supp hv_Ω τ
      linarith
    have hres_cont : ContinuousOn (timeStepResidual A b r h U_prev U_curr) Ω := by
      simp only [timeStepResidual_def]
      exact (hU_curr.continuous.sub hU_prev.continuous).continuousOn.add
        (continuousOn_const.mul
          (((continuous_divergence_mulVec_grad hA_diff hU_curr).neg.continuousOn.add
            (continuousOn_const.mul hU_curr.continuous.continuousOn)).add
            (continuousOn_explicitConvection hb_cont hU_prev)))
    have hae : ∀ᵐ x ∂volume, x ∈ Ω → timeStepResidual A b r h U_prev U_curr x = 0 := by
      refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hres_cont.locallyIntegrableOn hΩ.measurableSet) fun v hv hv_supp hv_Ω ↦ ?_
      have h0 := hfv_zero v hv hv_supp hv_Ω
      rw [firstVariation_eq_pde_pairing hΩ hA_diff b hb_cont r h hU_prev hU_curr
        hv hv_supp hv_Ω] at h0
      have hfull : (∫ x, v x • timeStepResidual A b r h U_prev U_curr x) =
          ∫ x in Ω, v x * timeStepResidual A b r h U_prev U_curr x := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hv_Ω hmem)]
      rw [hfull, h0]
    have hae_res : timeStepResidual A b r h U_prev U_curr =ᶠ[ae (volume.restrict Ω)] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
      exact hae
    exact fun x hx ↦ MeasureTheory.Measure.eqOn_open_of_ae_eq hae_res hΩ
      hres_cont continuousOn_const hx

/-- Strict uniqueness of the minimizer in Lemma 3.2: if `U^k` solves the time-step PDE and `v`
is a smooth perturbation compactly supported in `Ω` that is not identically zero on `Ω`, then
`I^k(U^k) < I^k(U^k + v)`. -/
theorem lemma_variational_uniqueness {n : ℕ}
    {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    {A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA_symm : ∀ x ∈ Ω, (A x).IsSymm)
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef)
    (hA_diff : ∀ i j, ContDiff ℝ 1 (fun y ↦ A y i j))
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hb_cont : ContinuousOn b Ω)
    {r h : ℝ} (hh : 0 < h) (hrh : 0 < 1 + r * h)
    {U_prev : (Fin (n + 1) → ℝ) → ℝ} (hU_prev : ContDiff ℝ 1 U_prev)
    {U_curr : (Fin (n + 1) → ℝ) → ℝ} (hU_curr : ContDiff ℝ 2 U_curr)
    (henergy : HasFiniteEnergy A b r U_prev Ω U_curr)
    (hpde : SolvesTimeStepPDE A b r h U_prev U_curr Ω)
    {v : (Fin (n + 1) → ℝ) → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv_supp : HasCompactSupport v) (hv_Ω : tsupport v ⊆ Ω)
    (hv_ne : ∃ x ∈ Ω, v x ≠ 0) :
    energyFunctional A b r h U_prev Ω U_curr <
      energyFunctional A b r h U_prev Ω (fun x ↦ U_curr x + v x) := by
  have hv1 : ContDiff ℝ 1 v := contDiff_one_of_infty hv
  have hexp := energyFunctional_perturbation_eq hΩ hA_symm hA_diff b hb_cont r h hU_prev hU_curr
    henergy hv hv_supp hv_Ω 1
  have h1 : (fun x ↦ U_curr x + 1 * v x) = fun x ↦ U_curr x + v x := by
    ext x; ring
  rw [h1] at hexp
  have hfv0 : firstVariation A b r h U_prev U_curr Ω v = 0 := by
    rw [firstVariation_eq_pde_pairing hΩ hA_diff b hb_cont r h hU_prev hU_curr hv hv_supp hv_Ω]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, mul_zero]
  have hint_v2 : IntegrableOn (fun x ↦ (v x) ^ 2) Ω :=
    integrableOn_of_tsupport_subset hΩ hv_supp hv_Ω (hv1.continuous.pow 2).continuousOn
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hq1_pos : 0 < ∫ x in Ω, (v x) ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_v2]
    obtain ⟨x₀, hx₀Ω, hx₀v⟩ := hv_ne
    have hopen : IsOpen (Function.support (fun x ↦ (v x) ^ 2) ∩ Ω) :=
      (isOpen_ne_fun (hv1.continuous.pow 2) continuous_const).inter hΩ
    exact hopen.measure_pos volume ⟨x₀, ⟨by simp [hx₀v], hx₀Ω⟩⟩
  have hq2 : 0 ≤ ∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x) := by
    refine setIntegral_nonneg hΩ.measurableSet fun x hx ↦ ?_
    simpa using (hA_psd x hx).dotProduct_mulVec_nonneg (grad v x)
  have hterm1 : 0 < (1 + r * h) * (∫ x in Ω, (v x) ^ 2) := mul_pos hrh hq1_pos
  have hterm2 : 0 ≤ h * (∫ x in Ω, dotProduct (grad v x) (A x *ᵥ grad v x)) :=
    mul_nonneg hh.le hq2
  linarith

/-! ### Subsection 3.3: Neural network cost functional and TDGF algorithm (Algorithm 1) -/

/-- Dirichlet energy density `ℰ[u](x) = (1/2) ((∇u(x))^T A(x) ∇u(x) + r u(x)^2)`. -/
@[expose]
noncomputable def dirichletEnergyDensity {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2)

theorem dirichletEnergyDensity_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) :
    dirichletEnergyDensity A r u = fun x ↦
      (1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2) :=
  rfl

@[simp]
theorem dirichletEnergyDensity_apply {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : ℝ) (u : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) :
    dirichletEnergyDensity A r u x =
      (1 / 2 : ℝ) * (dotProduct (grad u x) (A x *ᵥ grad u x) + r * (u x) ^ 2) :=
  rfl

/-- Continuous training cost functional
`L^k(u) = (1/2) ‖u - U^{k-1}‖_{L^2(Ω)}^2 + h ∫_Ω ℰ[u] dx + h ∫_Ω F(U^{k-1}) u dx`. -/
@[expose]
noncomputable def continuousCost {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω, (u x - U_prev x) ^ 2) +
    h * (∫ x in Ω, dirichletEnergyDensity A r u x) +
    h * (∫ x in Ω, explicitConvection b U_prev x * u x)

theorem continuousCost_def {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ) :
    continuousCost A b r h U_prev Ω u =
      (1 / 2 : ℝ) * (∫ x in Ω, (u x - U_prev x) ^ 2) +
        h * (∫ x in Ω, dirichletEnergyDensity A r u x) +
        h * (∫ x in Ω, explicitConvection b U_prev x * u x) :=
  rfl

/-- Equivalence between the continuous training loss `L^k(u)` and the variational energy
functional `I^k(u)` when the Dirichlet and convection terms are integrable on `Ω`. -/
theorem continuousCost_eq_energyFunctional {n : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h : ℝ) (U_prev : (Fin (n + 1) → ℝ) → ℝ)
    (Ω : Set (Fin (n + 1) → ℝ)) (u : (Fin (n + 1) → ℝ) → ℝ)
    (hdir : IntegrableOn (dirichletEnergyDensity A r u) Ω)
    (hconv : IntegrableOn (fun x ↦ explicitConvection b U_prev x * u x) Ω) :
    continuousCost A b r h U_prev Ω u = energyFunctional A b r h U_prev Ω u := by
  simp only [continuousCost_def, energyFunctional_def]
  rw [add_assoc, ← mul_add, ← integral_add hdir hconv]
  rfl

/-- Monte Carlo empirical energy and convection term
`N^k(θ; x) = (|Ω| / M) ∑_{i=1}^M (ℰ[f^k(·; θ)](x_i) + (b(x_i) · ∇f^{k-1}(x_i)) f^k(x_i; θ))`. -/
@[expose]
noncomputable def empiricalEnergyTerm {n M : ℕ} {Θ : Type*}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : Θ → (Fin (n + 1) → ℝ) → ℝ)
    (θ : Θ) (samples : Fin M → (Fin (n + 1) → ℝ)) : ℝ :=
  (volΩ / (M : ℝ)) * ∑ i : Fin M,
    (dirichletEnergyDensity A r (f_curr θ) (samples i) +
      explicitConvection b f_prev (samples i) * f_curr θ (samples i))

theorem empiricalEnergyTerm_def {n M : ℕ} {Θ : Type*}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : Θ → (Fin (n + 1) → ℝ) → ℝ)
    (θ : Θ) (samples : Fin M → (Fin (n + 1) → ℝ)) :
    empiricalEnergyTerm A b r volΩ f_prev f_curr θ samples =
      (volΩ / (M : ℝ)) * ∑ i : Fin M,
        (dirichletEnergyDensity A r (f_curr θ) (samples i) +
          explicitConvection b f_prev (samples i) * f_curr θ (samples i)) :=
  rfl

/-- Monte Carlo empirical training cost functional
`L^k(θ; x) = (|Ω| / (2 M)) ∑_{i=1}^M (f^k(x_i; θ) - f^{k-1}(x_i))^2 + h N^k(θ; x)`. -/
@[expose]
noncomputable def empiricalCost {n M : ℕ} {Θ : Type*}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : Θ → (Fin (n + 1) → ℝ) → ℝ)
    (θ : Θ) (samples : Fin M → (Fin (n + 1) → ℝ)) : ℝ :=
  (volΩ / (2 * (M : ℝ))) * ∑ i : Fin M, (f_curr θ (samples i) - f_prev (samples i)) ^ 2 +
    h * empiricalEnergyTerm A b r volΩ f_prev f_curr θ samples

theorem empiricalCost_def {n M : ℕ} {Θ : Type*}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : Θ → (Fin (n + 1) → ℝ) → ℝ)
    (θ : Θ) (samples : Fin M → (Fin (n + 1) → ℝ)) :
    empiricalCost A b r h volΩ f_prev f_curr θ samples =
      (volΩ / (2 * (M : ℝ))) * ∑ i : Fin M, (f_curr θ (samples i) - f_prev (samples i)) ^ 2 +
        h * empiricalEnergyTerm A b r volΩ f_prev f_curr θ samples :=
  rfl

/-- Combined single-sum representation of the Monte Carlo empirical cost functional `L^k(θ; x)`. -/
theorem empiricalCost_eq_single_sum {n M : ℕ} {Θ : Type*}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : Θ → (Fin (n + 1) → ℝ) → ℝ)
    (θ : Θ) (samples : Fin M → (Fin (n + 1) → ℝ)) :
    empiricalCost A b r h volΩ f_prev f_curr θ samples =
      (volΩ / (M : ℝ)) * ∑ i : Fin M,
        ((1 / 2 : ℝ) * (f_curr θ (samples i) - f_prev (samples i)) ^ 2 +
          h * (dirichletEnergyDensity A r (f_curr θ) (samples i) +
            explicitConvection b f_prev (samples i) * f_curr θ (samples i))) := by
  simp only [empiricalCost_def, empiricalEnergyTerm_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Single stochastic gradient descent update step
`θ_{n+1}^k = θ_n^k - α_n ∇_θ L^k(θ_n^k; x)` in Algorithm 1. -/
@[expose]
noncomputable def tdgfInnerStep {n M p : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ α : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (samples : Fin M → (Fin (n + 1) → ℝ))
    (θ : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  θ - α • grad (fun η ↦ empiricalCost A b r h volΩ f_prev f_curr η samples) θ

theorem tdgfInnerStep_def {n M p : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ α : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (samples : Fin M → (Fin (n + 1) → ℝ))
    (θ : Fin (p + 1) → ℝ) :
    tdgfInnerStep A b r h volΩ α f_prev f_curr samples θ =
      θ - α • grad (fun η ↦ empiricalCost A b r h volΩ f_prev f_curr η samples) θ :=
  rfl

/-- Inner sampling-stage loop at a single time step `k`, starting from warm-start parameters
`θ_0^k = θ^{k-1}` and executing `S` stochastic gradient steps. -/
@[expose]
noncomputable def tdgfTimeStep {n M p S : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (α : Fin S → ℝ)
    (samples : Fin S → Fin M → (Fin (n + 1) → ℝ))
    (θ_init : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  Fin.foldl S (fun θ s ↦ tdgfInnerStep A b r h volΩ (α s) f_prev f_curr (samples s) θ) θ_init

theorem tdgfTimeStep_def {n M p S : ℕ}
    (A : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (f_prev : (Fin (n + 1) → ℝ) → ℝ)
    (f_curr : (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (α : Fin S → ℝ)
    (samples : Fin S → Fin M → (Fin (n + 1) → ℝ))
    (θ_init : Fin (p + 1) → ℝ) :
    tdgfTimeStep A b r h volΩ f_prev f_curr α samples θ_init =
      Fin.foldl S
        (fun θ s ↦ tdgfInnerStep A b r h volΩ (α s) f_prev f_curr (samples s) θ)
        θ_init :=
  rfl

/-- **Algorithm 1 (`alg:time_DNM`)**: Time Deep Gradient Flow (TDGF) method returning `(θ^k, f^k)`
at time step `k` (`0 ≤ k ≤ N`), initialized with `(θ_0^0, Ψ)` at `k = 0` and propagating
`θ_0^{k+1} = θ^k` across consecutive time steps. -/
@[expose]
noncomputable def tdgfAlgorithm {n M p S N : ℕ}
    (A : Fin N → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin N → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (net : Fin N → (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (α : Fin N → Fin S → ℝ)
    (samples : Fin N → Fin S → Fin M → (Fin (n + 1) → ℝ))
    (θ₀ : Fin (p + 1) → ℝ) :
    (k : ℕ) → k ≤ N → (Fin (p + 1) → ℝ) × ((Fin (n + 1) → ℝ) → ℝ)
  | 0, _ => (θ₀, Ψ)
  | k + 1, hk =>
    let prev := tdgfAlgorithm A b r h volΩ Ψ net α samples θ₀ k (Nat.le_of_succ_le hk)
    let idx : Fin N := ⟨k, hk⟩
    let θ_next := tdgfTimeStep (A idx) (b idx) r h volΩ prev.2 (net idx)
      (α idx) (samples idx) prev.1
    (θ_next, net idx θ_next)

@[simp]
theorem tdgfAlgorithm_zero {n M p S N : ℕ}
    (A : Fin N → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin N → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (net : Fin N → (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (α : Fin N → Fin S → ℝ)
    (samples : Fin N → Fin S → Fin M → (Fin (n + 1) → ℝ))
    (θ₀ : Fin (p + 1) → ℝ) :
    tdgfAlgorithm A b r h volΩ Ψ net α samples θ₀ 0 (Nat.zero_le N) = (θ₀, Ψ) :=
  rfl

@[simp]
theorem tdgfAlgorithm_succ {n M p S N : ℕ}
    (A : Fin N → (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin N → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (r h volΩ : ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → ℝ)
    (net : Fin N → (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (α : Fin N → Fin S → ℝ)
    (samples : Fin N → Fin S → Fin M → (Fin (n + 1) → ℝ))
    (θ₀ : Fin (p + 1) → ℝ) (k : ℕ) (hk : k + 1 ≤ N) :
    tdgfAlgorithm A b r h volΩ Ψ net α samples θ₀ (k + 1) hk =
      let prev := tdgfAlgorithm A b r h volΩ Ψ net α samples θ₀ k (Nat.le_of_succ_le hk)
      let θ_next := tdgfTimeStep (A ⟨k, hk⟩) (b ⟨k, hk⟩) r h volΩ prev.2 (net ⟨k, hk⟩)
        (α ⟨k, hk⟩) (samples ⟨k, hk⟩) prev.1
      (θ_next, net ⟨k, hk⟩ θ_next) :=
  rfl

end

end Papers.arxiv_2403_00746
