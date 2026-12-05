module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13903.Errata
public import Papers.arxiv_2408_13903.ForwardPDE
public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Data-Misfit Objective, Repaired 1D Adjoint Predicate, and Shared Calculus API

Formalizes the multi-dimensional `L²` data-misfit objective `dataMisfitObj`, oxygen-threshold
sensitivity definitions, repaired 1D adjoint PDE predicate `IsAdjointSolution1D`
(`eq:adjoint_equations_1D`), and shared spacetime continuity, parametric differentiation, and
integration-by-parts helpers for `Papers.«arxiv-2408.13903»`.

## Main declarations

* `dataMisfitObj`, `dataMisfitObj3D`, `dataMisfitObj1D`, `lagrangian1D_eq_objective1D`.
* `reacOxygenFactorDerivOinv`, `reacOxygenFactorDerivOhyp`, `reacOpDerivOinv1D`,
  `reacOpDerivOhyp1D`.
* `IsAdjointSolution1D`, `ForwardAdmissible1D`, `AdjointAdmissible1D`.
* Shared parametric integral, spacetime IBP, and `obsAxisDeriv` slot lemmas.

## Source correspondence

* `methods.tex` (Eq. (14) `eq:inv_problem`, Eq. (21) `eq:adjoint_equations_1D`).

## Formalization notes

See `Papers/arxiv-2408.13903/Errata.lean` for formal counterexamples to the printed `a_w` PDE and
`\rho`, `o_i`, `o_h` gradients; `IsAdjointSolution1D` formalizes the repaired 1D adjoint system.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter InnerProductSpace MeasureTheory Set PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

/-! ### Multi-Dimensional Data-Misfit Objective (`eq:inv_problem`) -/

/-- Terminal `L²(Ω)` data-misfit objective `(1/2)(‖P - p_d‖² + ‖N - n_d‖² + ‖L - l_d‖²)` at
`t = 1` in dimension `d`. -/
def dataMisfitObj {d : ℕ} (iₑ : ℝ) (p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d :
    EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in omegaBox d,
    ((obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - p_d x) ^ 2 +
     (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - n_d x) ^ 2 +
     (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) iₑ - l_d x) ^ 2)

theorem dataMisfitObj_def {d : ℕ} (iₑ : ℝ)
    (p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d : EuclideanSpace ℝ (Fin d) → ℝ) :
    dataMisfitObj iₑ p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d =
      (1 / 2 : ℝ) * ∫ x in omegaBox d,
        ((obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - p_d x) ^ 2 +
         (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - n_d x) ^ 2 +
         (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) iₑ - l_d x) ^ 2) := rfl

theorem dataMisfitObj_nonneg {d : ℕ} (iₑ : ℝ)
    (p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ dataMisfitObj iₑ p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d :=
  mul_nonneg (by norm_num) (setIntegral_nonneg (measurableSet_omegaBox d) fun _ _ ↦ by positivity)

theorem dataMisfitObj_eq_sum {d : ℕ} (iₑ : ℝ)
    {p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IntegrableOn (fun x ↦
      (obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - p_d x) ^ 2) (omegaBox d) volume)
    (hn : IntegrableOn (fun x ↦
      (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - n_d x) ^ 2) (omegaBox d) volume)
    (hl : IntegrableOn (fun x ↦
      (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) iₑ - l_d x) ^ 2) (omegaBox d) volume) :
    dataMisfitObj iₑ p₁ i₁ n₁ w₁ g₁ f₁ p_d n_d l_d =
      (1 / 2 : ℝ) * (∫ x in omegaBox d,
        (obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - p_d x) ^ 2) +
      (1 / 2 : ℝ) * (∫ x in omegaBox d,
        (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - n_d x) ^ 2) +
      (1 / 2 : ℝ) * (∫ x in omegaBox d,
        (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) iₑ - l_d x) ^ 2) := by
  have h12 : IntegrableOn (fun x ↦
      (obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - p_d x) ^ 2 +
      (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) (g₁ x) (f₁ x) - n_d x) ^ 2) (omegaBox d) volume :=
    hp.add hn
  rw [dataMisfitObj_def, MeasureTheory.integral_add h12 hl, MeasureTheory.integral_add hp hn]; ring

/-- 3D specialization of `dataMisfitObj` evaluated at terminal time `t = 1`. -/
def dataMisfitObj3D (q : ModelParams) (s : ForwardState3D)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  dataMisfitObj q.iₑ (s.p 1) (s.i 1) (s.n 1) (s.w 1) (s.g 1) (s.f 1) p_d n_d l_d

theorem dataMisfitObj3D_def (q : ModelParams) (s : ForwardState3D)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 3) → ℝ) :
    dataMisfitObj3D q s p_d n_d l_d =
      dataMisfitObj q.iₑ (s.p 1) (s.i 1) (s.n 1) (s.w 1) (s.g 1) (s.f 1) p_d n_d l_d := rfl

/-- 1D white-matter specialization of `dataMisfitObj` (`g = 0, f = 0`) at `t = 1`. -/
def dataMisfitObj1D (q : ModelParams) (s : ForwardState1D)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ :=
  dataMisfitObj q.iₑ (s.p 1) (s.i 1) (s.n 1) (s.w 1) (fun _ ↦ 0) (fun _ ↦ 0) p_d n_d l_d

theorem dataMisfitObj1D_def (q : ModelParams) (s : ForwardState1D)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ) :
    dataMisfitObj1D q s p_d n_d l_d = dataMisfitObj q.iₑ (s.p 1) (s.i 1) (s.n 1) (s.w 1)
      (fun _ ↦ 0) (fun _ ↦ 0) p_d n_d l_d := rfl

theorem dataMisfitObj1D_eq_objective1D (q : ModelParams) (s : ForwardState1D)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ) :
    dataMisfitObj1D q s p_d n_d l_d = objective1D q s p_d n_d l_d := by
  rw [dataMisfitObj1D_def, dataMisfitObj_def, objective1D_def]

/-- On any classical 1D forward solution `s`, `lagrangian1D` reduces to `objective1D`. -/
theorem lagrangian1D_eq_objective1D {q : ModelParams}
    {p₀ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hsol : IsForwardSolution1D q p₀ s pt it nt ot wt) (a : AdjointState1D) :
    lagrangian1D q p₀ p_d n_d l_d s pt it nt ot wt a = objective1D q s p_d n_d l_d := by
  have hb : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
      lagrangian1DBulkIntegrand q s pt it nt ot wt a t x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hti : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [lagrangian1DBulkIntegrand_def, hsol.pde_p t hti x hx, hsol.pde_i t hti x hx,
      hsol.pde_n t hti x hx, hsol.pde_o t hti x hx, hsol.pde_w t hti x hx]; ring
  have hi : ∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [lagrangian1DInitIntegrand_def, hsol.init_p x hx, hsol.init_i x hx, hsol.init_n x hx,
        hsol.init_o x hx, hsol.init_w x hx]; ring
  rw [lagrangian1D_def, hb, hi, add_zero, add_zero]

/-! ### Oxygen-Threshold Derivatives and Repaired 1D Adjoint System (`eq:adjoint_equations_1D`) -/

/-- Partial derivative of `reacOxygenFactor` with respect to `oinv` away from `o_m, o_i`. -/
def reacOxygenFactorDerivOinv (q : ModelParams) (o : ℝ) : ℝ :=
  if q.om < o ∧ o < q.oinv then -(2 * (o - q.ohyp)) / (q.oinv - q.ohyp) ^ 2 else 0

theorem reacOxygenFactorDerivOinv_def (q : ModelParams) (o : ℝ) :
    reacOxygenFactorDerivOinv q o =
      if q.om < o ∧ o < q.oinv then -(2 * (o - q.ohyp)) / (q.oinv - q.ohyp) ^ 2 else 0 := rfl

/-- Partial derivative of `reacOxygenFactor` with respect to `ohyp` away from `o_m, o_i`. -/
def reacOxygenFactorDerivOhyp (q : ModelParams) (o : ℝ) : ℝ :=
  if q.om < o ∧ o < q.oinv then -(2 * (q.oinv - o)) / (q.oinv - q.ohyp) ^ 2 else 0

theorem reacOxygenFactorDerivOhyp_def (q : ModelParams) (o : ℝ) :
    reacOxygenFactorDerivOhyp q o =
      if q.om < o ∧ o < q.oinv then -(2 * (q.oinv - o)) / (q.oinv - q.ohyp) ^ 2 else 0 := rfl

/-- Partial derivative of 1D `reacOp q w 0 c o s` with respect to `oinv`. -/
def reacOpDerivOinv1D (q : ModelParams) (w c o s : ℝ) : ℝ :=
  reacOxygenFactorDerivOinv q o * (q.ρ * w) * s * (1 - c)

theorem reacOpDerivOinv1D_def (q : ModelParams) (w c o s : ℝ) :
    reacOpDerivOinv1D q w c o s =
      reacOxygenFactorDerivOinv q o * (q.ρ * w) * s * (1 - c) := rfl

/-- Partial derivative of 1D `reacOp q w 0 c o s` with respect to `ohyp`. -/
def reacOpDerivOhyp1D (q : ModelParams) (w c o s : ℝ) : ℝ :=
  reacOxygenFactorDerivOhyp q o * (q.ρ * w) * s * (1 - c)

theorem reacOpDerivOhyp1D_def (q : ModelParams) (w c o s : ℝ) :
    reacOpDerivOhyp1D q w c o s =
      reacOxygenFactorDerivOhyp q o * (q.ρ * w) * s * (1 - c) := rfl

/-- Repaired classical solution predicate for the 1D adjoint system (`eq:adjoint_equations_1D`)
on `[0, 1] × [0, 2π]`, using `-δ_s (1 - o) a_o` and the true variational adjoint diffusion term
`-κ ⟪∇(a_w - a_i), ∇i⟫` in the `a_w` equation, and holding away from oxygen breakpoints
`o_m, o_i` in `a_o`. -/
structure IsAdjointSolution1D (q : ModelParams)
    (p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ)
    (s : ForwardState1D) (a : AdjointState1D)
    (apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) : Prop where
  hasDeriv_ap : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ap τ x) (apt t x) t
  hasDeriv_ai : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ai τ x) (ait t x) t
  hasDeriv_an : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.an τ x) (ant t x) t
  hasDeriv_ao : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ao τ x) (aot t x) t
  hasDeriv_aw : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.aw τ x) (awt t x) t
  contDiff_ai : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (a.ai t)
  contDiff_aw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (a.aw t)
  periodic_ai : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (a.ai t)
  periodic_aw : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (a.aw t)
  pde_ap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    -apt t x -
      reacOpDerivSelf q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) +
      alphaFn q (s.o t x) * (1 - s.i t x) * (a.ap t x - a.ai t x) +
      betaFn q (s.o t x) * s.i t x * (a.ap t x - a.ai t x) +
      gammaFn q (s.o t x) * (1 - s.n t x) * (a.ap t x - a.an t x) -
      reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) +
      q.δc * s.o t x * a.ao t x = 0
  pde_ai : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    -ait t x -
      diffOp (fun y ↦ q.κ * s.w t y) (a.ai t) x +
      diffOp (fun y ↦ q.κ * s.w t y) (a.aw t) x +
      alphaFn q (s.o t x) * s.p t x * (a.ai t x - a.ap t x) +
      betaFn q (s.o t x) * (1 - s.p t x) * (a.ai t x - a.ap t x) +
      gammaFn q (s.o t x) * (1 - s.n t x) * (a.ai t x - a.an t x) -
      reacOpDerivSelf q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) -
      reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) = 0
  pde_an : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    -ant t x +
      gammaFn q (s.o t x) *
        ((s.i t x + s.p t x) * a.an t x - s.i t x * a.ai t x - s.p t x * a.ap t x) -
      reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
      reacOpDerivOther q (s.w t x) 0 (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) = 0
  pde_ao : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    -aot t x +
      (-q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - s.o t x)) * (1 - s.n t x) *
        (s.i t x * a.ai t x + s.p t x * a.ap t x - (s.i t x + s.p t x) * a.an t x) +
      (-q.α₀ * smoothHeavisideDeriv omegaStandard (q.oinv - s.o t x)) * s.p t x *
        (1 - s.i t x) * (a.ap t x - a.ai t x) -
      (q.β₀ * smoothHeavisideDeriv omegaStandard (s.o t x - q.oinv)) * s.i t x *
        (1 - s.p t x) * (a.ap t x - a.ai t x) +
      q.δc * s.p t x * a.ao t x + q.δs * s.w t x * a.ao t x -
      reacOpDerivO q (s.w t x) 0 (s.c t x) (s.o t x) (s.p t x) * (a.ap t x - a.aw t x) -
      reacOpDerivO q (s.w t x) 0 (s.c t x) (s.o t x) (s.i t x) * (a.ai t x - a.aw t x) = 0
  pde_aw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
    -awt t x -
      q.κ * ⟪spatialGrad (a.aw t) x - spatialGrad (a.ai t) x, spatialGrad (s.i t) x⟫_ℝ -
      q.δs * (1 - s.o t x) * a.ao t x +
      reacOpDerivW q (s.c t x) (s.o t x) (s.p t x) * (a.aw t x - a.ap t x) +
      reacOpDerivW q (s.c t x) (s.o t x) (s.i t x) * (a.aw t x - a.ai t x) = 0
  term_ap : ∀ x ∈ omegaBox 1,
    a.ap 1 x +
      (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
        obsPDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
        obsNDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
        obsLDerivP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ = 0
  term_ai : ∀ x ∈ omegaBox 1,
    a.ai 1 x +
      (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
        obsPDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
        obsNDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
        obsLDerivI (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ = 0
  term_an : ∀ x ∈ omegaBox 1,
    a.an 1 x +
      (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
        obsPDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
        obsNDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
        obsLDerivN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ = 0
  term_ao : ∀ x ∈ omegaBox 1, a.ao 1 x = 0
  term_aw : ∀ x ∈ omegaBox 1,
    a.aw 1 x +
      (obsP (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - p_d x) *
        obsPDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsN (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 - n_d x) *
        obsNDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 +
      (obsL (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ - l_d x) *
        obsLDerivW (s.p 1 x) (s.i 1 x) (s.n 1 x) (s.w 1 x) 0 0 q.iₑ = 0

/-- Classical spacetime regularity and periodicity on `[0, 1] × [0, 2π]` for a 1D forward
state `(s, pt, it, nt, ot, wt)`. -/
structure ForwardAdmissible1D (s : ForwardState1D)
    (pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) : Prop where
  hasDeriv_p : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.p τ x) (pt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_i : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.i τ x) (it t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_n : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.n τ x) (nt t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_o : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.o τ x) (ot t x) (Set.Icc (0 : ℝ) 1) t
  hasDeriv_w : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun τ ↦ s.w τ x) (wt t x) (Set.Icc (0 : ℝ) 1) t
  contDiff_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (s.i t)
  contDiff_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 1 (s.w t)
  periodic_i : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.i t)
  periodic_w : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (s.w t)
  cont_p : ContinuousOn (Function.uncurry s.p) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_i : ContinuousOn (Function.uncurry s.i) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_n : ContinuousOn (Function.uncurry s.n) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_o : ContinuousOn (Function.uncurry s.o) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_w : ContinuousOn (Function.uncurry s.w) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_pt : ContinuousOn (Function.uncurry pt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_it : ContinuousOn (Function.uncurry it) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_nt : ContinuousOn (Function.uncurry nt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_ot : ContinuousOn (Function.uncurry ot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_wt : ContinuousOn (Function.uncurry wt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_diff : ContinuousOn (Function.uncurry fun t x ↦ diffOp (s.w t) (s.i t) x)
    (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)

/-- Classical spacetime regularity and periodicity on `[0, 1] × [0, 2π]` for a 1D adjoint
state `(a, apt, ait, ant, aot, awt)`. -/
structure AdjointAdmissible1D (a : AdjointState1D)
    (apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) : Prop where
  hasDeriv_ap : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ap τ x) (apt t x) t
  hasDeriv_ai : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ai τ x) (ait t x) t
  hasDeriv_an : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.an τ x) (ant t x) t
  hasDeriv_ao : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.ao τ x) (aot t x) t
  hasDeriv_aw : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a.aw τ x) (awt t x) t
  contDiff_ai : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (a.ai t)
  contDiff_aw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (a.aw t)
  periodic_ai : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (a.ai t)
  periodic_aw : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsPeriodicBox 1 (a.aw t)
  cont_ap : ContinuousOn (Function.uncurry a.ap) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_ai : ContinuousOn (Function.uncurry a.ai) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_an : ContinuousOn (Function.uncurry a.an) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_ao : ContinuousOn (Function.uncurry a.ao) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_aw : ContinuousOn (Function.uncurry a.aw) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_apt : ContinuousOn (Function.uncurry apt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_ait : ContinuousOn (Function.uncurry ait) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_ant : ContinuousOn (Function.uncurry ant) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_aot : ContinuousOn (Function.uncurry aot) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)
  cont_awt : ContinuousOn (Function.uncurry awt) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)

section

lemma continuousOn_at {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    ContinuousOn (f t) (omegaBox 1) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩

lemma spatialGrad_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y - g y) x = spatialGrad f x - spatialGrad g x := by
  ext i; simp only [spatialGrad_apply, PiLp.sub_apply, partialDeriv_sub i hf hg]

lemma diffOp_linear_left {d : ℕ} (c : ℝ) {k₁ k₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₁ : ContDiff ℝ 1 k₁) (hk₂ : ContDiff ℝ 1 k₂) (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffOp (fun y ↦ k₁ y + c * k₂ y) u x = diffOp k₁ u x + c * diffOp k₂ u x := by
  rw [diffOp_def, diffOp_def, diffOp_def, spatialDiv_apply, spatialDiv_apply, spatialDiv_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgu := (contDiff_spatialGrad hu (m := 1) (by norm_num)).differentiable one_ne_zero x
  have mk : ∀ {k : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 k →
      DifferentiableAt ℝ (fun y ↦ (k y • spatialGrad u y) i) x := fun hk ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
      (((hk.differentiable one_ne_zero) x).smul hgu)
  rw [show (fun y ↦ ((k₁ y + c * k₂ y) • spatialGrad u y) i) =
      fun y ↦ (k₁ y • spatialGrad u y) i + c * (k₂ y • spatialGrad u y) i by
    ext y; simp only [PiLp.smul_apply, smul_eq_mul]; ring,
    partialDeriv_add i (mk hk₁) ((mk hk₂).const_mul c),
    show partialDeriv i (fun y ↦ c * (k₂ y • spatialGrad u y) i) x =
      c * partialDeriv i (fun y ↦ (k₂ y • spatialGrad u y) i) x from
    partialDeriv_const_smul i c (mk hk₂)]

lemma diffOp_linear_right {d : ℕ} (c : ℝ) {k u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ 1 k) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffOp k (fun y ↦ u y + c * v y) x = diffOp k u x + c * diffOp k v x := by
  rw [diffOp_def, diffOp_def, diffOp_def, spatialDiv_apply, spatialDiv_apply, spatialDiv_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have mk : ∀ {w : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 w →
      DifferentiableAt ℝ (fun y ↦ (k y • spatialGrad w y) i) x := fun hw ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (((hk.differentiable one_ne_zero)
      x).smul ((contDiff_spatialGrad hw (m := 1) (by norm_num)).differentiable one_ne_zero x))
  have heq : (fun y ↦ (k y • spatialGrad (fun z ↦ u z + c * v z) y) i) =
      fun y ↦ (k y • spatialGrad u y) i + c * (k y • spatialGrad v y) i := by
    ext y; simp only [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply]
    have hdu := (hu.differentiable (by norm_num)) y; have hdv := (hv.differentiable (by norm_num)) y
    rw [partialDeriv_add i hdu (hdv.const_mul c),
      show partialDeriv i (fun z ↦ c * v z) y = c * partialDeriv i v y from
        partialDeriv_const_smul i c hdv]; ring
  rw [heq, partialDeriv_add i (mk hu) ((mk hv).const_mul c),
    show partialDeriv i (fun y ↦ c * (k y • spatialGrad v y) i) x =
      c * partialDeriv i (fun y ↦ (k y • spatialGrad v y) i) x from
    partialDeriv_const_smul i c (mk hv)]

lemma diffOp_const_mul_left {d : ℕ} (c : ℝ) {k u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ 1 k) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) :
    diffOp (fun y ↦ c * k y) u x = c * diffOp k u x := by
  simpa [show diffOp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) u x = 0 by
    simp [diffOp_def, spatialDiv_apply]] using
    diffOp_linear_left c (contDiff_const (c := (0 : ℝ))) hk hu x

lemma hasDerivAt_reacOp_o {q : ModelParams} (hq : q.ohyp < q.oinv)
    (w g c : ℝ) {o : ℝ} (h1 : o ≠ q.om) (h2 : o ≠ q.oinv) (s : ℝ) :
    HasDerivAt (fun o' ↦ reacOp q w g c o' s) (reacOpDerivO q w g c o s) o :=
  (((hasDerivAt_reacOxygenFactor_of_ne hq h1 h2).mul_const (reacRate q w g)).mul_const
    s).mul_const (1 - c)

lemma hasDerivAt_reacOxygenFactor_oinv {q : ModelParams} (hq : q.ohyp < q.oinv)
    {o : ℝ} (h1 : o ≠ q.om) (h2 : o ≠ q.oinv) :
    HasDerivAt (fun oi' ↦ reacOxygenFactor { q with oinv := oi' } o)
      (reacOxygenFactorDerivOinv q o) q.oinv := by
  rcases lt_or_gt_of_ne h2 with hoi | hio
  · rcases lt_or_gt_of_ne h1 with hom | hmo
    · rw [show reacOxygenFactorDerivOinv q o = 0 by
        rw [reacOxygenFactorDerivOinv_def]; split_ifs <;> [linarith; rfl]]
      refine (hasDerivAt_const q.oinv 0).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q.oinv
        (half_pos (lt_min (show 0 < 2 * (q.om - o) by linarith) (sub_pos.mpr hq)))] with oi' hoi'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hoi'
      have := min_le_left (2 * (q.om - o)) (q.oinv - q.ohyp)
      have := min_le_right (2 * (q.om - o)) (q.oinv - q.ohyp)
      exact reacOxygenFactor_of_lt (by linarith)
        (by rw [ModelParams.om_def]; have := ModelParams.om_def q; linarith)
    · rw [show reacOxygenFactorDerivOinv q o = -(2 * (o - q.ohyp)) / (q.oinv - q.ohyp) ^ 2 by
        rw [reacOxygenFactorDerivOinv_def]; split_ifs with h <;> [rfl; exact absurd ⟨hmo, hoi⟩ h]]
      refine ((((((hasDerivAt_id q.oinv).sub_const q.ohyp).inv (sub_ne_zero.mpr hq.ne')).const_mul
        (2 * (o - q.ohyp))).sub_const 1).congr_deriv (by simp [id]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q.oinv
        (lt_min (show 0 < 2 * (o - q.om) by linarith) (sub_pos.mpr hoi))] with oi' hoi'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hoi'
      have := min_le_left (2 * (o - q.om)) (q.oinv - o)
      have := min_le_right (2 * (o - q.om)) (q.oinv - o)
      have hne' : oi' - q.ohyp ≠ 0 := by linarith [q.ohyp_lt_om hq]
      have hne2 : oi' - (oi' + q.ohyp) / 2 ≠ 0 := by linarith [q.ohyp_lt_om hq]
      have hbm : ({ q with oinv := oi' } : ModelParams).om < o := by
        rw [ModelParams.om_def]; have := ModelParams.om_def q; dsimp only; linarith
      rw [reacOxygenFactor_of_between hbm.le (by linarith), ModelParams.om_def]; dsimp only
      rw [show o - (oi' + q.ohyp) / 2 = (2 * (o - q.ohyp) * (oi' - q.ohyp)⁻¹ - 1) *
        (oi' - (oi' + q.ohyp) / 2) by field_simp [hne']; ring, mul_div_cancel_right₀ _ hne2]; rfl
  · rw [show reacOxygenFactorDerivOinv q o = 0 by
      rw [reacOxygenFactorDerivOinv_def]; split_ifs <;> [linarith; rfl]]
    exact (hasDerivAt_const q.oinv 1).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hio] with _ h; exact reacOxygenFactor_of_gt h)

lemma hasDerivAt_reacOxygenFactor_ohyp {q : ModelParams} (hq : q.ohyp < q.oinv)
    {o : ℝ} (h1 : o ≠ q.om) (h2 : o ≠ q.oinv) :
    HasDerivAt (fun oh' ↦ reacOxygenFactor { q with ohyp := oh' } o)
      (reacOxygenFactorDerivOhyp q o) q.ohyp := by
  rcases lt_or_gt_of_ne h2 with hoi | hio
  · rcases lt_or_gt_of_ne h1 with hom | hmo
    · rw [show reacOxygenFactorDerivOhyp q o = 0 by
        rw [reacOxygenFactorDerivOhyp_def]; split_ifs <;> [linarith; rfl]]
      refine (hasDerivAt_const q.ohyp 0).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q.ohyp
        (lt_min (show 0 < 2 * (q.om - o) by linarith) (sub_pos.mpr hq))] with oh' hoh'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hoh'
      have := min_le_left (2 * (q.om - o)) (q.oinv - q.ohyp)
      have := min_le_right (2 * (q.om - o)) (q.oinv - q.ohyp)
      exact reacOxygenFactor_of_lt (by linarith)
        (by rw [ModelParams.om_def]; have := ModelParams.om_def q; linarith)
    · rw [show reacOxygenFactorDerivOhyp q o = -(2 * (q.oinv - o)) / (q.oinv - q.ohyp) ^ 2 by
        rw [reacOxygenFactorDerivOhyp_def]; split_ifs with h <;> [rfl; exact absurd ⟨hmo, hoi⟩ h]]
      refine ((((((hasDerivAt_id q.ohyp).const_sub q.oinv).inv (sub_ne_zero.mpr hq.ne')).const_mul
        (2 * (q.oinv - o))).const_sub 1).congr_deriv (by simp [id]; ring)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds q.ohyp
        (lt_min (show 0 < 2 * (o - q.om) by linarith) (sub_pos.mpr hq))] with oh' hoh'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hoh'
      have := min_le_left (2 * (o - q.om)) (q.oinv - q.ohyp)
      have := min_le_right (2 * (o - q.om)) (q.oinv - q.ohyp)
      have hne' : q.oinv - oh' ≠ 0 := by linarith
      have hne2 : q.oinv - (q.oinv + oh') / 2 ≠ 0 := by linarith
      have hbm : ({ q with ohyp := oh' } : ModelParams).om < o := by
        rw [ModelParams.om_def]; have := ModelParams.om_def q; dsimp only; linarith
      rw [reacOxygenFactor_of_between hbm.le hoi.le, ModelParams.om_def]; dsimp only
      rw [show o - (q.oinv + oh') / 2 = (1 - 2 * (q.oinv - o) * (q.oinv - oh')⁻¹) *
        (q.oinv - (q.oinv + oh') / 2) by field_simp [hne']; ring, mul_div_cancel_right₀ _ hne2]; rfl
  · rw [show reacOxygenFactorDerivOhyp q o = 0 by
      rw [reacOxygenFactorDerivOhyp_def]; split_ifs <;> [linarith; rfl]]
    exact (hasDerivAt_const q.ohyp 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ reacOxygenFactor_of_gt hio)

lemma hasDerivAt_betaFn_oinv (q : ModelParams) (o : ℝ) :
    HasDerivAt (fun oi' ↦ betaFn { q with oinv := oi' } o)
      (-q.β₀ * smoothHeavisideDeriv omegaStandard (o - q.oinv)) q.oinv := by
  simpa [betaFn_def, smoothHeavisideDeriv_def, mul_assoc, neg_mul, mul_neg] using
    ((hasDerivAt_smoothHeaviside omegaStandard (o - q.oinv)).comp q.oinv
      ((hasDerivAt_id q.oinv).const_sub o)).const_mul q.β₀

lemma hasDerivAt_gammaFn_ohyp (q : ModelParams) (o : ℝ) :
    HasDerivAt (fun oh' ↦ gammaFn { q with ohyp := oh' } o)
      (q.γ₀ * smoothHeavisideDeriv omegaStandard (q.ohyp - o)) q.ohyp := by
  simpa [gammaFn_def, smoothHeavisideDeriv_def, mul_assoc] using
    ((hasDerivAt_smoothHeaviside omegaStandard (q.ohyp - o)).comp q.ohyp
      ((hasDerivAt_id q.ohyp).sub_const o)).const_mul q.γ₀

private lemma intervalIntegral_mul_derivWithin_unit {a a' u u' : ℝ → ℝ}
    (ha : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt a (a' t) t)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Set.Icc (0 : ℝ) 1) t)
    (ha' : IntervalIntegrable a' volume 0 1) (hu' : IntervalIntegrable u' volume 0 1) :
    ∫ t in (0 : ℝ)..1, a t * u' t = a 1 * u 1 - a 0 * u 0 - ∫ t in (0 : ℝ)..1, a' t * u t := by
  linarith [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun t ht ↦ (ha t ht).hasDerivWithinAt) (by rw [Set.uIcc_of_le zero_le_one]; exact hu) ha' hu']

lemma hasDerivAt_spatialIntegral_of_continuousOn
    {F F' : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} {ε₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Metric.closedBall ε₀ δ ×ˢ omegaBox 1))
    (hF' : ContinuousOn (Function.uncurry F') (Metric.closedBall ε₀ δ ×ˢ omegaBox 1))
    (hd : ∀ ε ∈ Metric.ball ε₀ δ, ∀ x ∈ omegaBox 1, HasDerivAt (fun θ ↦ F θ x) (F' ε x) ε) :
    HasDerivAt (fun ε ↦ ∫ x in omegaBox 1, F ε x) (∫ x in omegaBox 1, F' ε₀ x) ε₀ := by
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall ε₀ δ).prod (isCompact_omegaBox 1)).bddAbove_image hF'.norm
  have hs := Metric.ball_mem_nhds ε₀ hδ
  have mk : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ},
      ContinuousOn (Function.uncurry g) (Metric.closedBall ε₀ δ ×ˢ omegaBox 1) →
      ∀ {ε}, ε ∈ Metric.closedBall ε₀ δ → ContinuousOn (g ε) (omegaBox 1) := fun hg ε hε ↦
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hε, hx⟩
  exact (_root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (by filter_upwards [hs] with ε hε
        exact (mk hF (Metric.ball_subset_closedBall hε)).aestronglyMeasurable
          (measurableSet_omegaBox 1))
    ((mk hF (Metric.mem_closedBall_self hδ.le)).integrableOn_compact (isCompact_omegaBox 1))
    ((mk hF' (Metric.mem_closedBall_self hδ.le)).aestronglyMeasurable (measurableSet_omegaBox 1))
    (ae_restrict_of_forall_mem (measurableSet_omegaBox 1) fun x hx ε hε ↦
      hB ⟨(ε, x), ⟨Metric.ball_subset_closedBall hε, hx⟩, rfl⟩)
    (integrableOn_const (volume_omegaBox_ne_top 1))
    (ae_restrict_of_forall_mem (measurableSet_omegaBox 1) fun x hx ε hε ↦ hd ε hε x hx)).2

lemma continuousOn_spatialIntegral_of_continuousOn
    {G : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    ContinuousOn (fun t ↦ ∫ x in omegaBox 1, G t x) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_omegaBox 1)).bddAbove_image hG.norm
  intro t₀ ht₀
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ B)
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact ((continuousOn_at ht hG).aestronglyMeasurable (measurableSet_omegaBox 1)))
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact ae_restrict_of_forall_mem (measurableSet_omegaBox 1) fun x hx ↦
          hB ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
    (integrableOn_const (volume_omegaBox_ne_top 1))
    (ae_restrict_of_forall_mem (measurableSet_omegaBox 1) fun x hx ↦
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hx⟩) t₀ ht₀)

lemma hasDerivAt_spacetimeIntegral_of_continuousOn
    {G G' : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} {ε₀ δ : ℝ} (hδ : 0 < δ)
    (hG : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ G p.1 p.2.1 p.2.2)
      (Metric.closedBall ε₀ δ ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)))
    (hG' : ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ G' p.1 p.2.1 p.2.2)
      (Metric.closedBall ε₀ δ ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)))
    (hd : ∀ ε ∈ Metric.ball ε₀ δ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
      HasDerivAt (fun θ ↦ G θ t x) (G' ε t x) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, G ε t x)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, G' ε₀ t x) ε₀ := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall ε₀ δ).prod
    (isCompact_Icc.prod (isCompact_omegaBox 1))).bddAbove_image hG'.norm
  have hF_c : ∀ ε ∈ Metric.closedBall ε₀ δ,
      ContinuousOn (fun t ↦ ∫ x in omegaBox 1, G ε t x) (Set.Icc 0 1) := fun ε hε ↦
    continuousOn_spatialIntegral_of_continuousOn (G := fun t x ↦ G ε t x)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦ ⟨hε, hp⟩)
  have hF'_c := continuousOn_spatialIntegral_of_continuousOn (G := fun t x ↦ G' ε₀ t x)
    (hG'.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp ↦
      ⟨Metric.mem_closedBall_self hδ.le, hp⟩)
  have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
  have hs := Metric.ball_mem_nhds ε₀ hδ
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ B * volume.real (omegaBox 1)) hs
    (by filter_upwards [hs] with ε hε
        exact ((hF_c ε (Metric.ball_subset_closedBall hε)).mono hsub).aestronglyMeasurable
          measurableSet_uIoc)
    ((hF_c ε₀ (Metric.mem_closedBall_self hδ.le)).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_c.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht ε hε ↦ norm_setIntegral_le_of_norm_le_const
      ((isCompact_omegaBox 1).measure_lt_top) fun x hx ↦
        hB ⟨(ε, t, x), ⟨Metric.ball_subset_closedBall hε, hsub ht, hx⟩, rfl⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht ε hε ↦ ?_)).2
  let δ' := (δ - dist ε ε₀) / 2
  have hδ' : 0 < δ' := half_pos (sub_pos.mpr (Metric.mem_ball.mp hε))
  have hsub_ball : Metric.closedBall ε δ' ⊆ Metric.closedBall ε₀ δ :=
    Metric.closedBall_subset_closedBall' (by dsimp only [δ']; linarith [Metric.mem_ball.mp hε])
  refine hasDerivAt_spatialIntegral_of_continuousOn hδ' (F := fun θ x ↦ G θ t x)
    (F' := fun θ x ↦ G' θ t x)
    (hG.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun p hp ↦ ⟨hsub_ball (Set.mem_prod.mp hp).1, hsub ht, (Set.mem_prod.mp hp).2⟩)
    (hG'.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun p hp ↦ ⟨hsub_ball (Set.mem_prod.mp hp).1, hsub ht, (Set.mem_prod.mp hp).2⟩)
    fun θ hθ x hx ↦ hd θ (Metric.mem_ball.mpr (by
      have hd' : dist θ ε < δ' := Metric.mem_ball.mp hθ
      dsimp only [δ'] at hd'; linarith [dist_triangle θ ε ε₀, Metric.mem_ball.mp hε]))
      t (hsub ht) x hx

lemma exists_uniform_margin_avoid_thresholds {q : ModelParams}
    {o : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ho_cont : ContinuousOn (Function.uncurry o) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (ho_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, o t x ≠ q.om ∧ o t x ≠ q.oinv) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1,
      δ ≤ |o t x - q.om| ∧ δ ≤ |o t x - q.oinv| := by
  let d : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ min |o p.1 p.2 - q.om| |o p.1 p.2 - q.oinv|
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod (isCompact_omegaBox 1)).exists_isMinOn
    ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, fun _ ↦ ⟨le_rfl, mul_nonneg two_pos.le
      Real.pi_pos.le⟩⟩⟩ ((continuous_fst.min continuous_snd).comp_continuousOn
      ((ho_cont.sub continuousOn_const).abs.prodMk (ho_cont.sub continuousOn_const).abs))
  obtain ⟨hm, hi⟩ := ho_ne p₀.1 hp₀.1 p₀.2 hp₀.2
  refine ⟨d p₀, lt_min (abs_pos.mpr (sub_ne_zero.mpr hm)) (abs_pos.mpr (sub_ne_zero.mpr hi)),
    fun t ht x hx ↦ ?_⟩
  have hle : d p₀ ≤ d (t, x) := hmin ⟨ht, hx⟩
  exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩

lemma continuous_smoothHeaviside (w0 : ℝ) : Continuous (smoothHeaviside w0) :=
  (contDiff_smoothHeaviside w0).continuous

lemma continuous_smoothHeavisideDeriv (w0 : ℝ) : Continuous (smoothHeavisideDeriv w0) := by
  rw [show smoothHeavisideDeriv w0 =
    fun x ↦ w0 * smoothHeaviside w0 x * (1 - smoothHeaviside w0 x) by
    ext x; exact smoothHeavisideDeriv_def w0 x]
  exact (continuous_const.mul (continuous_smoothHeaviside w0)).mul
    (continuous_const.sub (continuous_smoothHeaviside w0))

lemma continuousOn_reacOp_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {q : ModelParams} (hq : q.ohyp < q.oinv) {w c o u : α → ℝ}
    (hw : ContinuousOn w s) (hc : ContinuousOn c s) (ho : ContinuousOn o s)
    (hu : ContinuousOn u s) : ContinuousOn (fun z ↦ reacOp q (w z) 0 (c z) (o z) (u z)) s := by
  rw [show (fun z ↦ reacOp q (w z) 0 (c z) (o z) (u z)) =
    fun z ↦ reacOxygenFactor q (o z) * (q.ρ * w z) * u z * (1 - c z) by
    ext z; rw [reacOp_def, reacRate_zero_gray]]
  exact ((((continuous_reacOxygenFactor hq).comp_continuousOn ho).mul
    (continuousOn_const.mul hw)).mul hu).mul (continuousOn_const.sub hc)

lemma spatialIntegral_add {f₁ f₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf₁ : ContinuousOn f₁ (omegaBox 1)) (hf₂ : ContinuousOn f₂ (omegaBox 1)) :
    (∫ x in omegaBox 1, f₁ x) + (∫ x in omegaBox 1, f₂ x) = ∫ x in omegaBox 1, (f₁ x + f₂ x) :=
  (MeasureTheory.integral_add (hf₁.integrableOn_compact (isCompact_omegaBox 1))
    (hf₂.integrableOn_compact (isCompact_omegaBox 1))).symm

lemma spacetimeIntegral_add {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hf₂ : ContinuousOn (Function.uncurry f₂) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, f₁ t x) +
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, f₂ t x) =
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (f₁ t x + f₂ t x) := by
  have hi : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ},
      ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IntegrableOn (f t) (omegaBox 1) volume := fun hf t ht ↦
    (continuousOn_at ht hf).integrableOn_compact (isCompact_omegaBox 1)
  rw [← intervalIntegral.integral_add
    ((continuousOn_spatialIntegral_of_continuousOn hf₁).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_spatialIntegral_of_continuousOn hf₂).intervalIntegrable_of_Icc zero_le_one)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (MeasureTheory.integral_add (hi hf₁ t ht) (hi hf₂ t ht)).symm

lemma spacetimeIntegral_const_mul (c : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} :
    ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, c * f t x =
      c * ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, f t x := by
  simp_rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul]

lemma spacetime_timeDeriv_ibp {a a' u ut : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a τ x) (a' t x) t)
    (hu_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Set.Icc (0 : ℝ) 1) t)
    (ha_c : ContinuousOn (Function.uncurry a) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (ha'_c : ContinuousOn (Function.uncurry a') (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hu_c : ContinuousOn (Function.uncurry u) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hut_c : ContinuousOn (Function.uncurry ut) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a t x * ut t x) + (∫ x in omegaBox 1, a 0 x * u 0 x) =
      (∫ x in omegaBox 1, a 1 x * u 1 x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (-a' t x) * u t x := by
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ a' p.1 p.2 * u p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := ha'_c.mul hu_c
  rw [integral_interval_set_swap (ha_c.mul hut_c)]
  have h_eq : ∫ x in omegaBox 1, ∫ t in (0 : ℝ)..1, a t x * ut t x =
      ∫ x in omegaBox 1, (a 1 x * u 1 x - a 0 x * u 0 x - ∫ t in (0 : ℝ)..1, a' t x * u t x) :=
    setIntegral_congr_fun (measurableSet_omegaBox 1) fun x hx ↦
      intervalIntegral_mul_derivWithin_unit
        (fun t ht ↦ by rw [Set.uIcc_of_le zero_le_one] at ht; exact ha_d x hx t ht) (hu_d x hx)
        ((ha'_c.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc zero_le_one)
        ((hut_c.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc zero_le_one)
  have hc_end : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      IntegrableOn (fun x ↦ a τ x * u τ x) (omegaBox 1) volume := fun τ hτ ↦
    ((continuousOn_at hτ ha_c).mul (continuousOn_at hτ hu_c)).integrableOn_compact
      (isCompact_omegaBox 1)
  have hc_int : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..1, a' t x * u t x) (omegaBox 1) volume := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_omegaBox 1)).bddAbove_image h2.norm
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    refine ContinuousOn.integrableOn_compact (isCompact_omegaBox 1) fun x₀ hx₀ ↦
      intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B)
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact ((h2.comp (continuous_id.prodMk continuous_const).continuousOn
              fun t ht ↦ ⟨ht, hx⟩).mono hsub).aestronglyMeasurable measurableSet_uIoc)
        (by filter_upwards [self_mem_nhdsWithin] with x hx
            exact ae_of_all _ fun t ht ↦ hB ⟨(t, x), ⟨hsub ht, hx⟩, rfl⟩)
        intervalIntegrable_const (ae_of_all _ fun t ht ↦
          (h2.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hsub ht, hx⟩) x₀ hx₀)
  rw [h_eq, MeasureTheory.integral_sub (f := fun x ↦ a 1 x * u 1 x - a 0 x * u 0 x)
      (g := fun x ↦ ∫ t in (0 : ℝ)..1, a' t x * u t x)
      ((hc_end 1 (right_mem_Icc.mpr zero_le_one)).sub
        (hc_end 0 (left_mem_Icc.mpr zero_le_one))) hc_int,
    MeasureTheory.integral_sub (f := fun x ↦ a 1 x * u 1 x) (g := fun x ↦ a 0 x * u 0 x)
      (hc_end 1 (right_mem_Icc.mpr zero_le_one))
      (hc_end 0 (left_mem_Icc.mpr zero_le_one)),
    show ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (-a' t x) * u t x =
      -(∫ x in omegaBox 1, ∫ t in (0 : ℝ)..1, a' t x * u t x) by
      rw [integral_interval_set_swap (show ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          (-a' p.1 p.2) * u p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) by
        simpa [neg_mul] using h2.neg), ← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ by
        simp_rw [neg_mul, intervalIntegral.integral_neg]]; ring

lemma hasDerivAt_const_add_mul {C D θ₀ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ θ, f θ = C + θ * D) : HasDerivAt f D θ₀ := by
  rw [show f = fun θ ↦ C + θ * D from funext hf]
  exact ((hasDerivAt_const θ₀ C).add ((hasDerivAt_id θ₀).mul_const D)).congr_deriv (by ring)

lemma reacOpDerivW_eq (q : ModelParams) (c o s : ℝ) :
    reacOpDerivW q c o s = reacOxygenFactor q o * q.ρ * s * (1 - c) := by
  refine (hasDerivAt_reacOp_w1D q c o s 0).unique ?_
  simpa [reacOp_def, reacRate_zero_gray] using (((((hasDerivAt_id (0 : ℝ)).const_mul
    q.ρ).const_mul (reacOxygenFactor q o)).mul_const s).mul_const (1 - c)).congr_deriv (by ring)

lemma reacOpDerivRho1D_eq (q : ModelParams) (w c o s : ℝ) :
    reacOpDerivRho1D q w c o s = reacOxygenFactor q o * w * s * (1 - c) := by
  refine (hasDerivAt_reacOp_rho1D q w c o s).unique ?_
  rw [show (fun ρ' ↦ reacOp { q with ρ := ρ' } w 0 c o s) =
    fun ρ' ↦ reacOxygenFactor q o * (ρ' * w) * s * (1 - c) by
    ext ρ'
    have hof : reacOxygenFactor { q with ρ := ρ' } o = reacOxygenFactor q o := by
      simp only [reacOxygenFactor_def, ModelParams.om_def]; rfl
    rw [reacOp_def, reacRate_zero_gray, hof]]
  exact (((((hasDerivAt_id q.ρ).mul_const w).const_mul (reacOxygenFactor q o)).mul_const
    s).mul_const (1 - c)).congr_deriv (by ring)

lemma reacOpDerivOther_eq (q : ModelParams) (w o s : ℝ) :
    reacOpDerivOther q w 0 o s = -(reacOxygenFactor q o * (q.ρ * w) * s) := by
  refine (hasDerivAt_reacOp_other q w 0 0 o s 0).unique ?_
  simpa [reacOp_def, reacRate_zero_gray] using ((((hasDerivAt_id (0 : ℝ)).add_const 0).const_sub
    1).const_mul (reacOxygenFactor q o * (q.ρ * w) * s)).congr_deriv (by ring)

lemma reacOpDerivSelf_eq (q : ModelParams) (w c o u : ℝ) :
    reacOpDerivSelf q w 0 c o u = reacOxygenFactor q o * (q.ρ * w) * (1 - c - u) := by
  have h1 := hasDerivAt_reacOp_self q w 0 (c - u) 0 o u
  rw [show u + (c - u) + 0 = c by ring] at h1
  refine h1.unique ?_
  rw [show (fun u' ↦ reacOp q w 0 (u' + (c - u) + 0) o u') =
    fun u' ↦ reacOxygenFactor q o * (q.ρ * w) * u' * (1 - (u' + (c - u) + 0)) by
    ext; rw [reacOp_def, reacRate_zero_gray]]
  exact (((hasDerivAt_id u).const_mul (reacOxygenFactor q o * (q.ρ * w))).mul
    ((((hasDerivAt_id u).add_const (c - u)).add_const 0).const_sub 1)).congr_deriv
      (by simp [id]; ring)

lemma reacOpDerivO_eq {q : ModelParams} (hq : q.ohyp < q.oinv)
    (w c : ℝ) {o : ℝ} (h1 : o ≠ q.om) (h2 : o ≠ q.oinv) (s : ℝ) :
    reacOpDerivO q w 0 c o s = reacOxygenFactorDeriv q o * (q.ρ * w) * s * (1 - c) := by
  refine (hasDerivAt_reacOp_o hq w 0 c h1 h2 s).unique ?_
  simpa [reacOp_def, reacRate_zero_gray] using
    (((hasDerivAt_reacOxygenFactor_of_ne hq h1 h2).mul_const (q.ρ * w)).mul_const s).mul_const
      (1 - c)

lemma continuousOn_obs_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {p i n w : α → ℝ} (hp : ContinuousOn p s) (hi : ContinuousOn i s)
    (hn : ContinuousOn n s) (hw : ContinuousOn w s) (iₑ : ℝ) :
    ContinuousOn (fun z ↦ obsP (p z) (i z) (n z) (w z) 0 0) s ∧
    ContinuousOn (fun z ↦ obsN (p z) (i z) (n z) (w z) 0 0) s ∧
    ContinuousOn (fun z ↦ obsL (p z) (i z) (n z) (w z) 0 0 iₑ) s := by
  have hH : ∀ {g : α → ℝ}, ContinuousOn g s → ∀ w0,
      ContinuousOn (fun z ↦ smoothHeaviside w0 (g z)) s :=
    fun hg w0 ↦ (continuous_smoothHeaviside w0).comp_continuousOn hg
  have h0 := ((hp.add hi).add hn).sub (continuousOn_const (c := (0 : ℝ)))
  have hc : ContinuousOn (fun z ↦ obsC (p z + i z + n z) (w z) 0 0) s := by
    simp_rw [obsC_def]
    exact ((hH (((hp.add hi).add hn).sub hw) omegaStandard).mul (hH h0 omegaStandard)).mul
      (hH h0 omegaStandard)
  have hP : ContinuousOn (fun z ↦ obsP (p z) (i z) (n z) (w z) 0 0) s := by
    simp_rw [obsP_def]
    exact ((hH (hp.sub hn) omegaStandard).mul (hH (hp.sub hi) omegaStandard)).mul hc
  have hN : ContinuousOn (fun z ↦ obsN (p z) (i z) (n z) (w z) 0 0) s := by
    simp_rw [obsN_def]
    exact ((hH (hn.sub hp) omegaStandard).mul (hH (hn.sub hi) omegaStandard)).mul hc
  have hL : ContinuousOn (fun z ↦ obsL (p z) (i z) (n z) (w z) 0 0 iₑ) s := by
    simp_rw [obsL_def]
    exact ((continuousOn_const.sub hP).sub hN).mul
      (hH (hi.sub (continuousOn_const (c := iₑ))) omegaEdema)
  exact ⟨hP, hN, hL⟩

private lemma continuousOn_obsDerivs_comp {α : Type*} [TopologicalSpace α] {s : Set α}
    {p i n w : α → ℝ} (hp : ContinuousOn p s) (hi : ContinuousOn i s)
    (hn : ContinuousOn n s) (hw : ContinuousOn w s) (iₑ : ℝ) :
    (ContinuousOn (fun z ↦ obsPDerivP (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsPDerivI (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsPDerivN (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsPDerivW (p z) (i z) (n z) (w z) 0 0) s) ∧
    (ContinuousOn (fun z ↦ obsNDerivP (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsNDerivI (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsNDerivN (p z) (i z) (n z) (w z) 0 0) s ∧
     ContinuousOn (fun z ↦ obsNDerivW (p z) (i z) (n z) (w z) 0 0) s) ∧
    (ContinuousOn (fun z ↦ obsLDerivP (p z) (i z) (n z) (w z) 0 0 iₑ) s ∧
     ContinuousOn (fun z ↦ obsLDerivI (p z) (i z) (n z) (w z) 0 0 iₑ) s ∧
     ContinuousOn (fun z ↦ obsLDerivN (p z) (i z) (n z) (w z) 0 0 iₑ) s ∧
     ContinuousOn (fun z ↦ obsLDerivW (p z) (i z) (n z) (w z) 0 0 iₑ) s ∧
     ContinuousOn (fun z ↦ obsLDerivIe (p z) (i z) (n z) (w z) 0 0 iₑ) s) := by
  have hS := fun a b (ha_ : ContinuousOn a s) (hb_ : ContinuousOn b s) ↦
    (continuous_smoothHeaviside omegaStandard).comp_continuousOn (ha_.sub hb_)
  have hSD := fun a b (ha_ : ContinuousOn a s) (hb_ : ContinuousOn b s) ↦
    (continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn (ha_.sub hb_)
  have h0 : ContinuousOn (fun z ↦ p z + i z + n z - 0) s :=
    ((hp.add hi).add hn).sub (continuousOn_const (c := (0 : ℝ)))
  have hsw : ContinuousOn (fun z ↦ p z + i z + n z - w z) s := ((hp.add hi).add hn).sub hw
  have hH0 := (continuous_smoothHeaviside omegaStandard).comp_continuousOn h0
  have hD0 := (continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn h0
  have hHsw := (continuous_smoothHeaviside omegaStandard).comp_continuousOn hsw
  have hDsw := (continuous_smoothHeavisideDeriv omegaStandard).comp_continuousOn hsw
  have hc : ContinuousOn (fun z ↦ obsC (p z + i z + n z) (w z) 0 0) s := by
    simp_rw [obsC_def]; exact (hHsw.mul hH0).mul hH0
  have hcC : ContinuousOn (fun z ↦ obsCDerivC (p z + i z + n z) (w z) 0 0) s :=
    ((hDsw.mul hH0).mul hH0).add ((hHsw.mul hD0).mul hH0) |>.add ((hHsw.mul hH0).mul hD0)
  have hcW : ContinuousOn (fun z ↦ obsCDerivW (p z + i z + n z) (w z) 0 0) s :=
    ((hDsw.mul hH0).mul hH0).neg
  obtain ⟨hcP, hcN, _⟩ := continuousOn_obs_comp hp hi hn hw iₑ
  have hPp := (((hSD p n hp hn).mul (hS p i hp hi)).mul hc).add
    (((hS p n hp hn).mul (hSD p i hp hi)).mul hc) |>.add
    (((hS p n hp hn).mul (hS p i hp hi)).mul hcC)
  have hPi := (((hS p n hp hn).mul (hSD p i hp hi)).mul hc).neg.add
    (((hS p n hp hn).mul (hS p i hp hi)).mul hcC)
  have hPn := (((hSD p n hp hn).mul (hS p i hp hi)).mul hc).neg.add
    (((hS p n hp hn).mul (hS p i hp hi)).mul hcC)
  have hPw := ((hS p n hp hn).mul (hS p i hp hi)).mul hcW
  have hNp := (((hSD n p hn hp).mul (hS n i hn hi)).mul hc).neg.add
    (((hS n p hn hp).mul (hS n i hn hi)).mul hcC)
  have hNi := (((hS n p hn hp).mul (hSD n i hn hi)).mul hc).neg.add
    (((hS n p hn hp).mul (hS n i hn hi)).mul hcC)
  have hNn := (((hSD n p hn hp).mul (hS n i hn hi)).mul hc).add
    (((hS n p hn hp).mul (hSD n i hn hi)).mul hc) |>.add
    (((hS n p hn hp).mul (hS n i hn hi)).mul hcC)
  have hNw := ((hS n p hn hp).mul (hS n i hn hi)).mul hcW
  have hHe := (continuous_smoothHeaviside omegaEdema).comp_continuousOn
    (hi.sub (continuousOn_const (c := iₑ)))
  have hDe := (continuous_smoothHeavisideDeriv omegaEdema).comp_continuousOn
    (hi.sub (continuousOn_const (c := iₑ)))
  have hcL1 := ((continuousOn_const (c := (1 : ℝ))).sub hcP).sub hcN
  exact ⟨⟨hPp, hPi, hPn, hPw⟩, ⟨hNp, hNi, hNn, hNw⟩,
    ⟨((hPp.add hNp).neg).mul hHe, (((hPi.add hNi).neg).mul hHe).add (hcL1.mul hDe),
     ((hPn.add hNn).neg).mul hHe, ((hPw.add hNw).neg).mul hHe, (hcL1.mul hDe).neg⟩⟩

private lemma hasDerivAt_dataMisfit_single {ε₀ : ℝ}
    {fP fN fL fP' fN' fL' : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hP_c : ContinuousOn (Function.uncurry fP) (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hN_c : ContinuousOn (Function.uncurry fN) (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hL_c : ContinuousOn (Function.uncurry fL) (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hP'_c : ContinuousOn (Function.uncurry fP') (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hN'_c : ContinuousOn (Function.uncurry fN') (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hL'_c : ContinuousOn (Function.uncurry fL') (Metric.closedBall ε₀ 1 ×ˢ omegaBox 1))
    (hpd : ContinuousOn p_d (omegaBox 1)) (hnd : ContinuousOn n_d (omegaBox 1))
    (hld : ContinuousOn l_d (omegaBox 1))
    (hP_d : ∀ ε ∈ Metric.ball ε₀ 1, ∀ x ∈ omegaBox 1, HasDerivAt (fun θ ↦ fP θ x) (fP' ε x) ε)
    (hN_d : ∀ ε ∈ Metric.ball ε₀ 1, ∀ x ∈ omegaBox 1, HasDerivAt (fun θ ↦ fN θ x) (fN' ε x) ε)
    (hL_d : ∀ ε ∈ Metric.ball ε₀ 1, ∀ x ∈ omegaBox 1, HasDerivAt (fun θ ↦ fL θ x) (fL' ε x) ε) :
    HasDerivAt
      (fun ε ↦ (1 / 2 : ℝ) * ∫ x in omegaBox 1,
        ((fP ε x - p_d x) ^ 2 + (fN ε x - n_d x) ^ 2 + (fL ε x - l_d x) ^ 2))
      (∫ x in omegaBox 1, ((fP ε₀ x - p_d x) * fP' ε₀ x + (fN ε₀ x - n_d x) * fN' ε₀ x +
        (fL ε₀ x - l_d x) * fL' ε₀ x)) ε₀ := by
  let S := Metric.closedBall ε₀ 1 ×ˢ omegaBox 1
  have mkd : ∀ {g : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn g (omegaBox 1) →
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2) S :=
    fun hg ↦ hg.comp continuousOn_snd fun _ hz ↦ hz.2
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦
    (fP ε x - p_d x) ^ 2 + (fN ε x - n_d x) ^ 2 + (fL ε x - l_d x) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦
    2 * ((fP ε x - p_d x) * fP' ε x + (fN ε x - n_d x) * fN' ε x + (fL ε x - l_d x) * fL' ε x)
  have hI := (hasDerivAt_spatialIntegral_of_continuousOn zero_lt_one (F := F) (F' := F')
    ((((hP_c.sub (mkd hpd)).pow 2).add ((hN_c.sub (mkd hnd)).pow 2)).add
      ((hL_c.sub (mkd hld)).pow 2))
    (continuousOn_const.mul ((((hP_c.sub (mkd hpd)).mul hP'_c).add
      ((hN_c.sub (mkd hnd)).mul hN'_c)).add ((hL_c.sub (mkd hld)).mul hL'_c)))
    fun ε hε x hx ↦ ((((hP_d ε hε x hx).sub_const (p_d x)).pow 2).add
      (((hN_d ε hε x hx).sub_const (n_d x)).pow 2) |>.add
      (((hL_d ε hε x hx).sub_const (l_d x)).pow 2)).congr_deriv (by dsimp [F']; ring)).const_mul
    (1 / 2 : ℝ)
  have hEq : (1 / 2 : ℝ) * ∫ x in omegaBox 1, F' ε₀ x =
      ∫ x in omegaBox 1, ((fP ε₀ x - p_d x) * fP' ε₀ x + (fN ε₀ x - n_d x) * fN' ε₀ x +
        (fL ε₀ x - l_d x) * fL' ε₀ x) := by dsimp [F']; rw [MeasureTheory.integral_const_mul]; ring
  rwa [hEq] at hI

lemma continuousOn_if_lt_between {α : Type*} [TopologicalSpace α] {S : Set α}
    {f g₁ g₂ : α → ℝ} (hf : ContinuousOn f S) (hg₁ : ContinuousOn g₁ S)
    (hg₂ : ContinuousOn g₂ S) (h₁ : ∀ z ∈ S, f z ≠ g₁ z) (h₂ : ∀ z ∈ S, f z ≠ g₂ z) :
    ContinuousOn (fun z ↦ if g₁ z < f z ∧ f z < g₂ z then (1 : ℝ) else 0) S := by
  intro z₀ hz₀
  by_cases h : g₁ z₀ < f z₀ ∧ f z₀ < g₂ z₀
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (by simp [h])
    filter_upwards [(hf z₀ hz₀).sub (hg₁ z₀ hz₀) (Ioi_mem_nhds (sub_pos.mpr h.1)),
      (hg₂ z₀ hz₀).sub (hf z₀ hz₀) (Ioi_mem_nhds (sub_pos.mpr h.2))] with z hz1 hz2
    split_ifs with hc <;> [rfl; exact absurd ⟨sub_pos.mp hz1, sub_pos.mp hz2⟩ hc]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [h])
    rcases not_and_or.mp h with hle1 | hle2
    · filter_upwards [(hg₁ z₀ hz₀).sub (hf z₀ hz₀)
        (Ioi_mem_nhds (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hle1) (h₁ z₀ hz₀))))] with z hz
      split_ifs with hc <;> [linarith [show 0 < g₁ z - f z from hz, hc.1]; rfl]
    · filter_upwards [(hf z₀ hz₀).sub (hg₂ z₀ hz₀)
        (Ioi_mem_nhds (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hle2) (h₂ z₀ hz₀).symm)))] with z hz
      split_ifs with hc <;> [linarith [show 0 < f z - g₂ z from hz, hc.2]; rfl]

lemma continuousOn_state1D_ops {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt) :
    ContinuousOn (Function.uncurry s.c) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) ∧
    ContinuousOn (Function.uncurry fun t x ↦ reacOxygenFactor q (s.o t x))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) ∧
    ContinuousOn (Function.uncurry fun t x ↦ alphaFn q (s.o t x))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) ∧
    ContinuousOn (Function.uncurry fun t x ↦ betaFn q (s.o t x))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) ∧
    ContinuousOn (Function.uncurry fun t x ↦ gammaFn q (s.o t x))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) ∧
    ContinuousOn (Function.uncurry fun t x ↦ diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
  have hc : ContinuousOn (Function.uncurry s.c) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) :=
    (hs.cont_p.add hs.cont_i).add hs.cont_n
  have hdiff : ContinuousOn (Function.uncurry fun t x ↦
      diffOp (fun y ↦ q.κ * s.w t y) (s.i t) x) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
    refine ((continuousOn_const (c := q.κ)).mul hs.cont_diff).congr fun p hp ↦ ?_
    exact diffOp_const_mul_left q.κ (hs.contDiff_w p.1 hp.1) (hs.contDiff_i p.1 hp.1) p.2
  exact ⟨hc, (continuous_reacOxygenFactor hq).comp_continuousOn hs.cont_o,
    (contDiff_alphaFn q).continuous.comp_continuousOn hs.cont_o,
    (contDiff_betaFn q).continuous.comp_continuousOn hs.cont_o,
    (contDiff_gammaFn q).continuous.comp_continuousOn hs.cont_o, hdiff⟩

lemma continuousOn_bulkIntegrand {q : ModelParams} (hq : q.ohyp < q.oinv)
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt)
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    ContinuousOn (Function.uncurry (lagrangian1DBulkIntegrand q s pt it nt ot wt a))
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := by
  obtain ⟨hc, _, hα, hβ, hγ, hD⟩ := continuousOn_state1D_ops hq hs
  have hrp := continuousOn_reacOp_comp hq hs.cont_w hc hs.cont_o hs.cont_p
  have hri := continuousOn_reacOp_comp hq hs.cont_w hc hs.cont_o hs.cont_i
  let sST := Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1
  have c1 : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) sST := continuousOn_const
  have cδc : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.δc) sST := continuousOn_const
  have cδs : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.δs) sST := continuousOn_const
  have h1 := ha.cont_ap.mul ((((hs.cont_pt.sub hrp).add ((hα.mul hs.cont_p).mul
    (c1.sub hs.cont_i))).sub ((hβ.mul hs.cont_i).mul (c1.sub hs.cont_p))).add
    ((hγ.mul hs.cont_p).mul (c1.sub hs.cont_n)))
  have h2 := ha.cont_ai.mul (((((hs.cont_it.sub hD).sub hri).sub ((hα.mul hs.cont_p).mul
    (c1.sub hs.cont_i))).add ((hβ.mul hs.cont_i).mul (c1.sub hs.cont_p))).add
    ((hγ.mul hs.cont_i).mul (c1.sub hs.cont_n)))
  have h3 := ha.cont_an.mul (hs.cont_nt.sub ((hγ.mul (hs.cont_i.add hs.cont_p)).mul
    (c1.sub hs.cont_n)))
  have h4 := ha.cont_ao.mul ((hs.cont_ot.add ((cδc.mul hs.cont_o).mul hs.cont_p)).sub
    ((cδs.mul (c1.sub hs.cont_o)).mul hs.cont_w))
  have h5 := ha.cont_aw.mul (((hs.cont_wt.add hD).add hrp).add hri)
  exact (((h1.add h2).add h3).add h4).add h5

private lemma hasDerivAt_spacetime_quad {C₀ C₁ C₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (h0 : ContinuousOn (Function.uncurry C₀) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (h1 : ContinuousOn (Function.uncurry C₁) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (h2 : ContinuousOn (Function.uncurry C₂) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1)) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₀ t x + ε * C₁ t x + ε ^ 2 * C₂ t x)
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₁ t x) 0 := by
  let I0 := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₀ t x
  let I1 := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₁ t x
  let I2 := ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₂ t x
  have heq : (fun ε ↦ ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₀ t x + ε * C₁ t x + ε ^ 2 * C₂ t x) =
      fun ε ↦ I0 + ε * I1 + ε ^ 2 * I2 := by
    ext ε
    have h01 : ContinuousOn (Function.uncurry fun t x ↦ C₀ t x + ε * C₁ t x)
        (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := h0.add (continuousOn_const.mul h1)
    rw [← spacetimeIntegral_add h01 (show ContinuousOn (Function.uncurry fun t x ↦
          ε ^ 2 * C₂ t x) _ from continuousOn_const.mul h2),
      ← spacetimeIntegral_add h0 (show ContinuousOn (Function.uncurry fun t x ↦ ε * C₁ t x) _ from
        continuousOn_const.mul h1),
      spacetimeIntegral_const_mul ε, spacetimeIntegral_const_mul (ε ^ 2)]
  rw [heq]
  exact (((hasDerivAt_const (0 : ℝ) I0).add ((hasDerivAt_id (0 : ℝ)).mul_const I1)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const I2)).congr_deriv (by simp [I1])

lemma hasDerivAt_const_add_spacetime_linear {K c₀ θ₀ : ℝ}
    {C₀ F₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (h0 : ContinuousOn (Function.uncurry C₀) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (h1 : ContinuousOn (Function.uncurry F₁) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {L : ℝ → ℝ}
    (hL : ∀ θ, L θ =
      K + ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (C₀ t x - c₀ * F₁ t x) + θ * F₁ t x) :
    HasDerivAt L (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, F₁ t x) θ₀ := by
  have hF0 : ContinuousOn (Function.uncurry fun t x ↦ C₀ t x - c₀ * F₁ t x)
      (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1) := h0.sub (continuousOn_const.mul h1)
  refine hasDerivAt_const_add_mul
    (C := K + ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C₀ t x - c₀ * F₁ t x) fun θ ↦ ?_
  rw [hL θ, ← spacetimeIntegral_add hF0 (show ContinuousOn (Function.uncurry fun t x ↦
    θ * F₁ t x) _ from continuousOn_const.mul h1), spacetimeIntegral_const_mul]; ring

lemma lagrangian1D_stationarity_vanish
    {δu : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    {termExpr : EuclideanSpace ℝ (Fin 1) → ℝ} {pdeST : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hterm : ∀ x ∈ omegaBox 1, termExpr x = 0)
    (hpde : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ omegaBox 1, pdeST t x = 0) :
    (∫ x in omegaBox 1, δu 1 x * termExpr x) +
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δu t x * pdeST t x = 0 := by
  have h1 : ∫ x in omegaBox 1, δu 1 x * termExpr x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hterm x hx, mul_zero]
  have h2 : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, δu t x * pdeST t x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde t ⟨ht.1.le, ht.2⟩ x hx, mul_zero]
  rw [h1, h2, add_zero]

/-- Triple of partial derivatives `(∂O_p/∂u_k, ∂O_n/∂u_k, ∂O_l/∂u_k)` of the 1D white-matter
observables (`g = 0, f = 0`) with respect to state axis `k : Fin 4` (`p`, `i`, `n`, `w`). -/
def obsAxisDeriv (k : Fin 4) (p i n w iₑ : ℝ) : ℝ × ℝ × ℝ :=
  match k with
  | 0 => (obsPDerivP p i n w 0 0, obsNDerivP p i n w 0 0, obsLDerivP p i n w 0 0 iₑ)
  | 1 => (obsPDerivI p i n w 0 0, obsNDerivI p i n w 0 0, obsLDerivI p i n w 0 0 iₑ)
  | 2 => (obsPDerivN p i n w 0 0, obsNDerivN p i n w 0 0, obsLDerivN p i n w 0 0 iₑ)
  | 3 => (obsPDerivW p i n w 0 0, obsNDerivW p i n w 0 0, obsLDerivW p i n w 0 0 iₑ)

/-- Evaluation of `obsAxisDeriv` along the proliferative (`p`) axis `k = 0`. -/
theorem obsAxisDeriv_zero (p i n w iₑ : ℝ) :
    obsAxisDeriv 0 p i n w iₑ =
      (obsPDerivP p i n w 0 0, obsNDerivP p i n w 0 0, obsLDerivP p i n w 0 0 iₑ) := rfl

/-- Evaluation of `obsAxisDeriv` along the invasive (`i`) axis `k = 1`. -/
theorem obsAxisDeriv_one (p i n w iₑ : ℝ) :
    obsAxisDeriv 1 p i n w iₑ =
      (obsPDerivI p i n w 0 0, obsNDerivI p i n w 0 0, obsLDerivI p i n w 0 0 iₑ) := rfl

/-- Evaluation of `obsAxisDeriv` along the necrotic (`n`) axis `k = 2`. -/
theorem obsAxisDeriv_two (p i n w iₑ : ℝ) :
    obsAxisDeriv 2 p i n w iₑ =
      (obsPDerivN p i n w 0 0, obsNDerivN p i n w 0 0, obsLDerivN p i n w 0 0 iₑ) := rfl

/-- Evaluation of `obsAxisDeriv` along the oxygen (`w`) axis `k = 3`. -/
theorem obsAxisDeriv_three (p i n w iₑ : ℝ) :
    obsAxisDeriv 3 p i n w iₑ =
      (obsPDerivW p i n w 0 0, obsNDerivW p i n w 0 0, obsLDerivW p i n w 0 0 iₑ) := rfl

private lemma hasDerivAt_dataMisfit1D_axis {iₑ : ℝ}
    {p₁ i₁ n₁ w₁ δu p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp : ContinuousOn p₁ (omegaBox 1)) (hi : ContinuousOn i₁ (omegaBox 1))
    (hn : ContinuousOn n₁ (omegaBox 1)) (hw : ContinuousOn w₁ (omegaBox 1))
    (hδ : ContinuousOn δu (omegaBox 1)) (hpd : ContinuousOn p_d (omegaBox 1))
    (hnd : ContinuousOn n_d (omegaBox 1)) (hld : ContinuousOn l_d (omegaBox 1)) (k : Fin 4) :
    HasDerivAt
      (fun ε ↦ dataMisfitObj iₑ
        (fun x ↦ if k = 0 then p₁ x + ε * δu x else p₁ x)
        (fun x ↦ if k = 1 then i₁ x + ε * δu x else i₁ x)
        (fun x ↦ if k = 2 then n₁ x + ε * δu x else n₁ x)
        (fun x ↦ if k = 3 then w₁ x + ε * δu x else w₁ x)
        (fun _ ↦ 0) (fun _ ↦ 0) p_d n_d l_d)
      (∫ x in omegaBox 1, δu x *
        ((obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - p_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).1 +
         (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - n_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.1 +
         (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 iₑ - l_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.2)) 0 := by
  let S₁ := Metric.closedBall (0 : ℝ) 1 ×ˢ omegaBox 1
  have cS : ∀ {g : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn g (omegaBox 1) →
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ g z.2) S₁ := fun hg ↦
    hg.comp continuousOn_snd fun _ hz ↦ hz.2
  have mkSlot : ∀ k' : Fin 4, ∀ {u : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn u (omegaBox 1) →
      ContinuousOn (Function.uncurry fun ε x ↦ if k = k' then u x + ε * δu x else u x) S₁ :=
    fun k' u hu ↦ by by_cases h : k = k' <;> simp only [h, ↓reduceIte]
                     · exact (cS hu).add (continuousOn_fst.mul (cS hδ))
                     · exact cS hu
  let P : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦ if k = 0 then p₁ x + ε * δu x else p₁ x
  let I : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦ if k = 1 then i₁ x + ε * δu x else i₁ x
  let N : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦ if k = 2 then n₁ x + ε * δu x else n₁ x
  let W : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ε x ↦ if k = 3 then w₁ x + ε * δu x else w₁ x
  have hP₁ := mkSlot 0 hp; have hI₁ := mkSlot 1 hi
  have hN₁ := mkSlot 2 hn; have hW₁ := mkSlot 3 hw
  obtain ⟨hcP, hcN, hcL⟩ := continuousOn_obs_comp hP₁ hI₁ hN₁ hW₁ iₑ
  obtain ⟨⟨hPp, hPi, hPn, hPw⟩, ⟨hNp, hNi, hNn, hNw⟩, ⟨hLp, hLi, hLn, hLw, _⟩⟩ :=
    continuousOn_obsDerivs_comp hP₁ hI₁ hN₁ hW₁ iₑ
  let dP := fun ε x ↦ δu x * (obsAxisDeriv k (P ε x) (I ε x) (N ε x) (W ε x) iₑ).1
  let dN := fun ε x ↦ δu x * (obsAxisDeriv k (P ε x) (I ε x) (N ε x) (W ε x) iₑ).2.1
  let dL := fun ε x ↦ δu x * (obsAxisDeriv k (P ε x) (I ε x) (N ε x) (W ε x) iₑ).2.2
  have hdP_c : ContinuousOn (Function.uncurry dP) S₁ := by
    fin_cases k <;>
      [exact (cS hδ).mul hPp; exact (cS hδ).mul hPi; exact (cS hδ).mul hPn; exact (cS hδ).mul hPw]
  have hdN_c : ContinuousOn (Function.uncurry dN) S₁ := by
    fin_cases k <;>
      [exact (cS hδ).mul hNp; exact (cS hδ).mul hNi; exact (cS hδ).mul hNn; exact (cS hδ).mul hNw]
  have hdL_c : ContinuousOn (Function.uncurry dL) S₁ := by
    fin_cases k <;>
      [exact (cS hδ).mul hLp; exact (cS hδ).mul hLi; exact (cS hδ).mul hLn; exact (cS hδ).mul hLw]
  have mk : ∀ (f f' : ℝ → ℝ) (u₀ δ ε : ℝ) (hf : ∀ u, HasDerivAt f (f' u) u),
      HasDerivAt (fun θ ↦ f (u₀ + θ * δ)) (δ * f' (u₀ + ε * δ)) ε := fun _ _ u₀ δ ε hf ↦
    ((hf (u₀ + ε * δ)).comp ε (((hasDerivAt_id ε).mul_const δ).const_add u₀)).congr_deriv
      (by simp [mul_comm])
  have hd := hasDerivAt_dataMisfit_single (ε₀ := (0 : ℝ))
    (fP := fun ε x ↦ obsP (P ε x) (I ε x) (N ε x) (W ε x) 0 0)
    (fN := fun ε x ↦ obsN (P ε x) (I ε x) (N ε x) (W ε x) 0 0)
    (fL := fun ε x ↦ obsL (P ε x) (I ε x) (N ε x) (W ε x) 0 0 iₑ)
    (fP' := dP) (fN' := dN) (fL' := dL) hcP hcN hcL hdP_c hdN_c hdL_c hpd hnd hld
    (fun ε _ x _ ↦ by
      fin_cases k <;> dsimp [dP, obsAxisDeriv, P, I, N, W] <;>
        [exact mk _ _ (p₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsP_p u (i₁ x) (n₁ x) (w₁ x) 0 0);
         exact mk _ _ (i₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsP_i (p₁ x) u (n₁ x) (w₁ x) 0 0);
         exact mk _ _ (n₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsP_n (p₁ x) (i₁ x) u (w₁ x) 0 0);
         exact mk _ _ (w₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsP_w (p₁ x) (i₁ x) (n₁ x) u 0 0)])
    (fun ε _ x _ ↦ by
      fin_cases k <;> dsimp [dN, obsAxisDeriv, P, I, N, W] <;>
        [exact mk _ _ (p₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsN_p u (i₁ x) (n₁ x) (w₁ x) 0 0);
         exact mk _ _ (i₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsN_i (p₁ x) u (n₁ x) (w₁ x) 0 0);
         exact mk _ _ (n₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsN_n (p₁ x) (i₁ x) u (w₁ x) 0 0);
         exact mk _ _ (w₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsN_w (p₁ x) (i₁ x) (n₁ x) u 0 0)])
    (fun ε _ x _ ↦ by
      fin_cases k <;> dsimp [dL, obsAxisDeriv, P, I, N, W] <;>
        [exact mk _ _ (p₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsL_p u (i₁ x) (n₁ x) (w₁ x) 0 0 iₑ);
         exact mk _ _ (i₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsL_i (p₁ x) u (n₁ x) (w₁ x) 0 0 iₑ);
         exact mk _ _ (n₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsL_n (p₁ x) (i₁ x) u (w₁ x) 0 0 iₑ);
         exact mk _ _ (w₁ x) (δu x) ε (fun u ↦ hasDerivAt_obsL_w (p₁ x) (i₁ x) (n₁ x) u 0 0 iₑ)])
  refine hd.congr_deriv (setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_)
  fin_cases k <;> simp [dP, dN, dL, obsAxisDeriv, P, I, N, W] <;> ring

lemma hasDerivAt_lagrangian1D_quad_slot {iₑ : ℝ}
    {p₁ i₁ n₁ w₁ p_d n_d l_d : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp₁ : ContinuousOn p₁ (omegaBox 1)) (hi₁ : ContinuousOn i₁ (omegaBox 1))
    (hn₁ : ContinuousOn n₁ (omegaBox 1)) (hw₁ : ContinuousOn w₁ (omegaBox 1))
    (hpd : ContinuousOn p_d (omegaBox 1)) (hnd : ContinuousOn n_d (omegaBox 1))
    (hld : ContinuousOn l_d (omegaBox 1)) (k : Fin 4)
    {a_u a_ut δu δut : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ ↦ a_u τ x) (a_ut t x) t)
    (hδ_d : ∀ x ∈ omegaBox 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ δu τ x) (δut t x) (Set.Icc (0 : ℝ) 1) t)
    (ha_c : ContinuousOn (Function.uncurry a_u) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hat_c : ContinuousOn (Function.uncurry a_ut) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδ_c : ContinuousOn (Function.uncurry δu) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδt_c : ContinuousOn (Function.uncurry δut) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {C₀ C_lin C₂ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hC₀ : ContinuousOn (Function.uncurry C₀) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hClin : ContinuousOn (Function.uncurry C_lin) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hC₂ : ContinuousOn (Function.uncurry C₂) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {I₀ : ℝ} {L : ℝ → ℝ}
    (hL : ∀ ε : ℝ, L ε =
      dataMisfitObj iₑ
        (fun x ↦ if k = 0 then p₁ x + ε * δu 1 x else p₁ x)
        (fun x ↦ if k = 1 then i₁ x + ε * δu 1 x else i₁ x)
        (fun x ↦ if k = 2 then n₁ x + ε * δu 1 x else n₁ x)
        (fun x ↦ if k = 3 then w₁ x + ε * δu 1 x else w₁ x)
        (fun _ ↦ 0) (fun _ ↦ 0) p_d n_d l_d +
      (I₀ + ε * ∫ x in omegaBox 1, a_u 0 x * δu 0 x) +
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1,
        C₀ t x + ε * (a_u t x * δut t x + C_lin t x) + ε ^ 2 * C₂ t x) :
    HasDerivAt L
      ((∫ x in omegaBox 1, δu 1 x *
        (a_u 1 x +
         (obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - p_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).1 +
         (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - n_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.1 +
         (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 iₑ - l_d x) *
          (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.2)) +
       ((∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (-a_ut t x) * δu t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C_lin t x)) 0 := by
  have h1 := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hdm := hasDerivAt_dataMisfit1D_axis (iₑ := iₑ) hp₁ hi₁ hn₁ hw₁
    (continuousOn_at h1 hδ_c) hpd hnd hld k
  have hic := hasDerivAt_const_add_mul (θ₀ := (0 : ℝ)) (C := I₀)
    (D := ∫ x in omegaBox 1, a_u 0 x * δu 0 x) fun _ ↦ rfl
  have hqd := hasDerivAt_spacetime_quad (C₁ := fun t x ↦ a_u t x * δut t x + C_lin t x)
    hC₀ ((ha_c.mul hδt_c).add hClin) hC₂
  have htot : HasDerivAt L _ 0 := ((hdm.add hic).add hqd).congr_of_eventuallyEq
    (Eventually.of_forall hL)
  refine htot.congr_deriv ?_
  have hibp := spacetime_timeDeriv_ibp ha_d hδ_d ha_c hat_c hδ_c hδt_c
  have hst : ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a_u t x * δut t x + C_lin t x =
      (∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a_u t x * δut t x) +
      ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C_lin t x :=
    (spacetimeIntegral_add (f₁ := fun t x ↦ a_u t x * δut t x) (ha_c.mul hδt_c) hClin).symm
  obtain ⟨hcP, hcN, hcL⟩ := continuousOn_obs_comp hp₁ hi₁ hn₁ hw₁ iₑ
  obtain ⟨⟨hPp, hPi, hPn, hPw⟩, ⟨hNp, hNi, hNn, hNw⟩, ⟨hLp, hLi, hLn, hLw, _⟩⟩ :=
    continuousOn_obsDerivs_comp hp₁ hi₁ hn₁ hw₁ iₑ
  let m : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (obsP (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - p_d x) *
      (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).1 +
    (obsN (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 - n_d x) *
      (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.1 +
    (obsL (p₁ x) (i₁ x) (n₁ x) (w₁ x) 0 0 iₑ - l_d x) *
      (obsAxisDeriv k (p₁ x) (i₁ x) (n₁ x) (w₁ x) iₑ).2.2
  have hm_c : ContinuousOn m (omegaBox 1) := by
    fin_cases k <;> simp only [m, obsAxisDeriv] <;>
      [exact (((hcP.sub hpd).mul hPp).add ((hcN.sub hnd).mul hNp)).add ((hcL.sub hld).mul hLp);
       exact (((hcP.sub hpd).mul hPi).add ((hcN.sub hnd).mul hNi)).add ((hcL.sub hld).mul hLi);
       exact (((hcP.sub hpd).mul hPn).add ((hcN.sub hnd).mul hNn)).add ((hcL.sub hld).mul hLn);
       exact (((hcP.sub hpd).mul hPw).add ((hcN.sub hnd).mul hNw)).add ((hcL.sub hld).mul hLw)]
  have hsp : (∫ x in omegaBox 1, δu 1 x * m x) + (∫ x in omegaBox 1, a_u 1 x * δu 1 x) =
      ∫ x in omegaBox 1, δu 1 x * (a_u 1 x + m x) := by
    rw [spatialIntegral_add (f₁ := fun x ↦ δu 1 x * m x) (f₂ := fun x ↦ a_u 1 x * δu 1 x)
      ((continuousOn_at h1 hδ_c).mul hm_c)
      ((continuousOn_at h1 ha_c).mul (continuousOn_at h1 hδ_c))]
    exact setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ by ring
  rw [hst, show ((∫ x in omegaBox 1, δu 1 x * m x) + ∫ x in omegaBox 1, a_u 0 x * δu 0 x) +
      ((∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, a_u t x * δut t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C_lin t x) =
      ((∫ x in omegaBox 1, δu 1 x * m x) + ∫ x in omegaBox 1, a_u 1 x * δu 1 x) +
      ((∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, (-a_ut t x) * δu t x) +
        ∫ t in (0 : ℝ)..1, ∫ x in omegaBox 1, C_lin t x) by dsimp [m] at *; linarith [hibp], hsp]
  congr 1; refine setIntegral_congr_fun (measurableSet_omegaBox 1) fun x _ ↦ ?_; dsimp [m]; ring

private lemma continuousOn_initIntegrand {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp₀ : ContinuousOn p₀ (omegaBox 1))
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt)
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha : AdjointAdmissible1D a apt ait ant aot awt) :
    ContinuousOn (lagrangian1DInitIntegrand p₀ s a) (omegaBox 1) := by
  have h0 := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  exact (((((continuousOn_at h0 ha.cont_ap).mul ((continuousOn_at h0 hs.cont_p).sub hp₀)).add
    ((continuousOn_at h0 ha.cont_ai).mul (continuousOn_at h0 hs.cont_i))).add
    ((continuousOn_at h0 ha.cont_an).mul (continuousOn_at h0 hs.cont_n))).add
    ((continuousOn_at h0 ha.cont_ao).mul
      ((continuousOn_at h0 hs.cont_o).sub continuousOn_const))).add
    ((continuousOn_at h0 ha.cont_aw).mul
      (((continuousOn_at h0 hs.cont_w).sub continuousOn_const).add hp₀))

lemma initIntegrand_add_slot {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hp₀ : ContinuousOn p₀ (omegaBox 1))
    {s : ForwardState1D} {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hs : ForwardAdmissible1D s pt it nt ot wt)
    {a : AdjointState1D} {apt ait ant aot awt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha : AdjointAdmissible1D a apt ait ant aot awt)
    {a_u δu : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (ha_c : ContinuousOn (Function.uncurry a_u) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    (hδ_c : ContinuousOn (Function.uncurry δu) (Set.Icc (0 : ℝ) 1 ×ˢ omegaBox 1))
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (ε : ℝ)
    (hf : ∀ x ∈ omegaBox 1, f x = lagrangian1DInitIntegrand p₀ s a x + ε * (a_u 0 x * δu 0 x)) :
    ∫ x in omegaBox 1, f x =
      (∫ x in omegaBox 1, lagrangian1DInitIntegrand p₀ s a x) +
        ε * ∫ x in omegaBox 1, a_u 0 x * δu 0 x := by
  have h0 := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h2 : ContinuousOn (fun x ↦ ε * (a_u 0 x * δu 0 x)) (omegaBox 1) :=
    continuousOn_const.mul ((continuousOn_at h0 ha_c).mul (continuousOn_at h0 hδ_c))
  rw [setIntegral_congr_fun (measurableSet_omegaBox 1) hf, ← spatialIntegral_add
      (continuousOn_initIntegrand hp₀ hs ha) h2, MeasureTheory.integral_const_mul]

end


end

end Papers.arxiv_2408_13903
