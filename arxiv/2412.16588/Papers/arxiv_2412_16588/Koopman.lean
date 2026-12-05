module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import PaperLib.Dynamics.KoopmanOperator.Galerkin
public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2412_16588.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Koopman Operator, Eigenfunctions, and Linear-Nonlinear Decomposition

Formalizes Section 2 of `main_122024.tex` (`arXiv:2412.16588`)
under standard Lean axioms, reusing `Dynamics.Semigroup.koopmanOp`,
`Dynamics.Semigroup.koopmanLinearMap`, `Dynamics.IsFlowOf`, `Dynamics.koopmanLieDeriv`, and
`Dynamics.Flow.IsKoopmanEigenfunction`:

* §2.1: Continuity and two-sided flow semigroup identities for `Dynamics.Semigroup.koopmanOp`
  and `Dynamics.Semigroup.koopmanLinearMap`, orbital and spatial-derivative Koopman PDE
  (`\eqref{koopman_operator}`, `\eqref{Koopmanpde}`), and infinitesimal generator limit
  (`\eqref{K_generator}`).
* §2.1: Eigenfunction characterizations (`\label{definition_koopmanspectrum}`,
  `\eqref{eig_koopman}`, `\eqref{eig_koopmang}`) and open eigenfunction characterizations
  (`Definition \ref{definition_openeigenfunction}`).
* §2.2: Equivalence between the Koopman eigenfunction PDE and the linear-nonlinear PDE
  decomposition (`\eqref{sys_decompose}`, `\eqref{eigen_decompose}`,
  `\eqref{linear_nonlinear_eig}`), extraction of the decomposition from a `C^1` eigenfunction
  near an equilibrium, and a nontrivial 2D nonlinear ODE non-vacuity witness.

## Main declarations

* `Papers.arxiv_2412_16588.koopmanOp_continuous`,
  `Papers.arxiv_2412_16588.koopmanOp_zero`,
  `Papers.arxiv_2412_16588.koopmanOp_add_time`,
  `Papers.arxiv_2412_16588.koopmanLinearMap_add_time`
* `Papers.arxiv_2412_16588.hasDerivAt_koopmanOp_along`,
  `Papers.arxiv_2412_16588.hasDerivAt_koopmanOp_pde`,
  `Papers.arxiv_2412_16588.koopmanLieDeriv_koopmanOp`,
  `Papers.arxiv_2412_16588.tendsto_koopmanLieDeriv_quotient`
* `Papers.arxiv_2412_16588.isKoopmanEigenfunction_iff_pde`,
  `Papers.arxiv_2412_16588.isKoopmanEigenfunctionReal_iff_pde`
* `Papers.arxiv_2412_16588.isOpenKoopmanEigenfunction_implies_pde`,
  `Papers.arxiv_2412_16588.isOpenKoopmanEigenfunction_of_pde`
* `Papers.arxiv_2412_16588.eigenDecomp_pde_iff`,
  `Papers.arxiv_2412_16588.linearSystem_eigenfunction`,
  `Papers.arxiv_2412_16588.exists_eigenDecomp_of_pde`
* `Papers.arxiv_2412_16588.koopman_nonvacuous_example`

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §2.1 Definition (Koopman Operator, `\eqref{koopman_operator}`, `\eqref{Koopmanpde}`,
    `\eqref{K_generator}`), `L216-229`
  * §2.1 Definition (`\label{definition_koopmanspectrum}`, `\eqref{eig_koopman}`,
    `\eqref{eig_koopmang}`), `L230-238`
  * §2.1 Definition (Open Eigenfunction), `L263-270`
  * §2.2 Eigenfunction decomposition (`\eqref{sys_decompose}`, `\eqref{eigen_decompose}`,
    `\eqref{linear_nonlinear_eig}`), `L320-340`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open Asymptotics Filter InnerProductSpace TopologicalSpace
open scoped RealInnerProductSpace Topology

section KoopmanOperatorProperties

variable {E V : Type*}

/-- Preservation of continuity by `Dynamics.Semigroup.koopmanOp s t` for a continuous flow `s`.
-/
theorem koopmanOp_continuous [TopologicalSpace E] [TopologicalSpace V] (s : _root_.Flow ℝ E)
    (t : ℝ) {ψ : E → V} (hψ : Continuous ψ) :
    Continuous (Dynamics.Semigroup.koopmanOp s t ψ) :=
  hψ.comp (s.continuous_toFun t)

/-- Identity law `U_0 ψ = ψ` for a `_root_.Flow ℝ E`, via `Flow.isSemiflow`. -/
theorem koopmanOp_zero [TopologicalSpace E] (s : _root_.Flow ℝ E) (ψ : E → V) :
    Dynamics.Semigroup.koopmanOp s 0 ψ = ψ :=
  s.isSemiflow.koopmanOp_zero ψ

/-- Two-sided semigroup law `U_{t₁ + t₂} ψ = U_{t₁} (U_{t₂} ψ)` for a `_root_.Flow ℝ E`. -/
theorem koopmanOp_add_time [TopologicalSpace E] (s : _root_.Flow ℝ E) (t₁ t₂ : ℝ) (ψ : E → V) :
    Dynamics.Semigroup.koopmanOp s (t₁ + t₂) ψ =
      Dynamics.Semigroup.koopmanOp s t₁ (Dynamics.Semigroup.koopmanOp s t₂ ψ) := by
  funext x
  simp only [Dynamics.Semigroup.koopmanOp_apply]
  rw [add_comm t₁ t₂, s.map_add]

/-- Two-sided semigroup law for `Dynamics.Semigroup.koopmanLinearMap` along `_root_.Flow ℝ E`. -/
theorem koopmanLinearMap_add_time (R : Type*) {E V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [TopologicalSpace E] (s : _root_.Flow ℝ E) (t₁ t₂ : ℝ) :
    Dynamics.Semigroup.koopmanLinearMap R (F := V) s (t₁ + t₂) =
      (Dynamics.Semigroup.koopmanLinearMap R (F := V) s t₁).comp
        (Dynamics.Semigroup.koopmanLinearMap R (F := V) s t₂) := by
  ext ψ x
  exact congrFun (koopmanOp_add_time s t₁ t₂ ψ) x

/-- Time derivative along an orbit of `U_τ ψ (x)` equals `(K_f ψ)(s_t(x))` when `ψ` is
differentiable at `s_t(x)` (`\eqref{Koopmanpde}`). -/
theorem hasDerivAt_koopmanOp_along [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → E} {s : ℝ → E → E} {ψ : E → V}
    {t : ℝ} {x : E} (hs : HasDerivAt (fun τ ↦ s τ x) (f (s t x)) t)
    (hψ : DifferentiableAt ℝ ψ (s t x)) :
    HasDerivAt (fun τ ↦ Dynamics.Semigroup.koopmanOp s τ ψ x)
      (Dynamics.koopmanLieDeriv f ψ (s t x)) t := by
  simp only [Dynamics.Semigroup.koopmanOp_apply, Dynamics.koopmanLieDeriv_apply]
  exact hψ.hasFDerivAt.comp_hasDerivAt t hs

/-- Spatial-derivative form of the Koopman PDE `\eqref{Koopmanpde}`: for a `_root_.Flow ℝ E`
solving `x' = f(x)`, `∂_t (U_t ψ)(x) = D(U_t ψ)(x)(f(x))` via `s (t + ε) x = s t (s ε x)`. -/
theorem hasDerivAt_koopmanOp_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → E} {s : _root_.Flow ℝ E}
    (hs : Dynamics.IsFlowOf s f) {ψ : E → V} {t : ℝ} {x : E}
    (hst : DifferentiableAt ℝ (s t) x) (hψ : DifferentiableAt ℝ ψ (s t x)) :
    HasDerivAt (fun τ ↦ Dynamics.Semigroup.koopmanOp s τ ψ x)
      (Dynamics.koopmanLieDeriv f (Dynamics.Semigroup.koopmanOp s t ψ) x) t := by
  have hcomp : DifferentiableAt ℝ (Dynamics.Semigroup.koopmanOp s t ψ) x :=
    hψ.comp x hst
  have hcomp0 : DifferentiableAt ℝ (Dynamics.Semigroup.koopmanOp s t ψ) (s 0 x) := by
    rwa [s.map_zero_apply]
  have hs0 : HasDerivAt (fun ε ↦ s ε x) (f x) 0 := by
    simpa only [s.map_zero_apply] using hs x 0
  have hcomp0_deriv := hcomp0.hasFDerivAt.comp_hasDerivAt 0 hs0
  dsimp only [Function.comp_def] at hcomp0_deriv
  have h0 : HasDerivAt (fun ε ↦ Dynamics.Semigroup.koopmanOp s (t + ε) ψ x)
      (Dynamics.koopmanLieDeriv f (Dynamics.Semigroup.koopmanOp s t ψ) x) 0 := by
    simpa only [Dynamics.Semigroup.koopmanOp_apply, Dynamics.koopmanLieDeriv_apply,
      s.map_zero_apply, s.map_add] using hcomp0_deriv
  have hshift : HasDerivAt (fun τ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp_t := HasDerivAt.scomp (g₁ := fun ε ↦ Dynamics.Semigroup.koopmanOp s (t + ε) ψ x)
    (h := fun τ ↦ τ - t) t (by simpa only [sub_self] using h0) hshift
  simpa only [Function.comp_def, one_smul, add_sub_cancel] using hcomp_t

/-- Commutativity of the generator and Koopman flow on differentiable observables:
`K_f (U_t ψ)(x) = (K_f ψ)(s_t(x))` (`\eqref{Koopmanpde}`). -/
theorem koopmanLieDeriv_koopmanOp [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → E} {s : _root_.Flow ℝ E}
    (hs : Dynamics.IsFlowOf s f) {ψ : E → V} {t : ℝ} {x : E}
    (hst : DifferentiableAt ℝ (s t) x) (hψ : DifferentiableAt ℝ ψ (s t x)) :
    Dynamics.koopmanLieDeriv f (Dynamics.Semigroup.koopmanOp s t ψ) x =
      Dynamics.koopmanLieDeriv f ψ (s t x) :=
  (hasDerivAt_koopmanOp_pde hs hst hψ).unique (hasDerivAt_koopmanOp_along (hs x t) hψ)

/-- Time derivative of `U_τ ψ (x)` at `τ = 0` equals `(K_f ψ)(x)`. -/
theorem hasDerivAt_koopmanOp_along_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → E} {s : ℝ → E → E} {ψ : E → V}
    {x : E} (hs0 : s 0 x = x) (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0)
    (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun τ ↦ Dynamics.Semigroup.koopmanOp s τ ψ x)
      (Dynamics.koopmanLieDeriv f ψ x) 0 := by
  have hψ0 : DifferentiableAt ℝ ψ (s 0 x) := by rwa [hs0]
  simpa only [hs0] using hasDerivAt_koopmanOp_along hs hψ0

/-- Infinitesimal generator limit `lim_{t → 0} t⁻¹ • (U_t ψ(x) - ψ(x)) = (K_f ψ)(x)`
(`\eqref{K_generator}`). -/
theorem tendsto_koopmanLieDeriv_quotient [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → E} {s : ℝ → E → E} {ψ : E → V}
    {x : E} (hs0 : s 0 x = x) (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0)
    (hψ : DifferentiableAt ℝ ψ x) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Dynamics.Semigroup.koopmanOp s t ψ x - ψ x)) (𝓝[≠] 0)
      (𝓝 (Dynamics.koopmanLieDeriv f ψ x)) := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_koopmanOp_along_zero hs0 hs hψ))
  simpa only [zero_add, Dynamics.Semigroup.koopmanOp_apply, hs0] using h

/-- Real scalar version of the infinitesimal generator limit `\eqref{K_generator}`. -/
theorem tendsto_koopmanLieDeriv_quotient_real [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {ψ : E → ℝ} {x : E} (hs0 : s 0 x = x)
    (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0) (hψ : DifferentiableAt ℝ ψ x) :
    Tendsto (fun t : ℝ ↦ (Dynamics.Semigroup.koopmanOp s t ψ x - ψ x) / t) (𝓝[≠] 0)
      (𝓝 (Dynamics.koopmanLieDeriv f ψ x)) := by
  have h := tendsto_koopmanLieDeriv_quotient hs0 hs hψ
  simpa only [smul_eq_mul, inv_mul_eq_div] using h

/-- Complex scalar version of the infinitesimal generator limit `\eqref{K_generator}`. -/
theorem tendsto_koopmanLieDeriv_quotient_complex [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {ψ : E → ℂ} {x : E} (hs0 : s 0 x = x)
    (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0) (hψ : DifferentiableAt ℝ ψ x) :
    Tendsto (fun t : ℝ ↦ (Dynamics.Semigroup.koopmanOp s t ψ x - ψ x) / (t : ℂ)) (𝓝[≠] 0)
      (𝓝 (Dynamics.koopmanLieDeriv f ψ x)) := by
  have h := tendsto_koopmanLieDeriv_quotient hs0 hs hψ
  refine h.congr fun t ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_inv, mul_comm, div_eq_mul_inv]

end KoopmanOperatorProperties

section Eigenfunctions

variable {E : Type*}

private theorem hasDerivAt_cexp_const_mul (lam c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * c)
      (lam * (Complex.exp (lam * (t : ℂ)) * c)) t := by
  have h_ofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have h_mul : HasDerivAt (fun τ : ℝ ↦ lam * (τ : ℂ)) lam t := by
    simpa only [mul_one] using h_ofReal.const_mul lam
  have h_exp := h_mul.cexp.mul_const c
  convert h_exp using 1
  ring

private theorem hasDerivAt_rexp_const_mul (lam c : ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (lam * τ) * c)
      (lam * (Real.exp (lam * t) * c)) t := by
  have h_mul : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam t :=
    ((hasDerivAt_const t lam).mul (hasDerivAt_id t)).congr_deriv (by ring)
  have h_exp := h_mul.exp.mul_const c
  convert h_exp using 1
  ring

/-- Equivalence between complex Koopman eigenfunctions `\eqref{eig_koopman}` and the generator
eigenvalue PDE `\eqref{eig_koopmang}` for a global flow `s : _root_.Flow ℝ E`. -/
theorem isKoopmanEigenfunction_iff_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : _root_.Flow ℝ E} (hs : Dynamics.IsFlowOf s f) {ψ : E → ℂ}
    (hψ : Differentiable ℝ ψ) (lam : ℂ) :
    IsKoopmanEigenfunction s ψ lam ↔ ∀ x, Dynamics.koopmanLieDeriv f ψ x = lam * ψ x := by
  rw [isKoopmanEigenfunction_iff]
  constructor
  · intro heig x
    have h1 : HasDerivAt (fun τ ↦ ψ (s τ x)) (Dynamics.koopmanLieDeriv f ψ x) 0 := by
      simpa only [Dynamics.koopmanLieDeriv_apply, s.map_zero_apply] using
        hs.hasDerivAt_comp (hψ (s 0 x)).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * ψ x) (lam * ψ x) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
        hasDerivAt_cexp_const_mul lam (ψ x) 0
    have h1' : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * ψ x)
        (Dynamics.koopmanLieDeriv f ψ x) 0 :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ (heig τ x).symm)
    exact h1'.unique h2
  · intro hpde t x
    let g : ℝ → ℂ := fun τ ↦ Complex.exp (-lam * (τ : ℂ)) * ψ (s τ x)
    have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := by
      intro τ
      have h_exp := hasDerivAt_cexp_const_mul (-lam) (1 : ℂ) τ
      have h_exp' : HasDerivAt (fun σ : ℝ ↦ Complex.exp (-lam * (σ : ℂ)))
          (-lam * Complex.exp (-lam * (τ : ℂ))) τ := by
        simpa only [mul_one] using h_exp
      have h_flow : HasDerivAt (fun σ ↦ ψ (s σ x)) (lam * ψ (s τ x)) τ := by
        have hp := hpde (s τ x)
        rw [Dynamics.koopmanLieDeriv_apply] at hp
        simpa only [hp] using hs.hasDerivAt_comp (hψ (s τ x)).hasFDerivAt
      have h_prod := h_exp'.mul h_flow
      convert h_prod using 1
      ring
    have hg_diff : Differentiable ℝ g := fun τ ↦ (hg_deriv τ).differentiableAt
    have hg_zero : ∀ τ, deriv g τ = 0 := fun τ ↦ (hg_deriv τ).deriv
    have hconst : g t = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
    dsimp only [g] at hconst
    rw [s.map_zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
    calc
      ψ (s t x) = (Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (t : ℂ))) * ψ (s t x) := by
        rw [← Complex.exp_add]
        simp only [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (lam * (t : ℂ)) * (Complex.exp (-lam * (t : ℂ)) * ψ (s t x)) := by
        ring
      _ = Complex.exp (lam * (t : ℂ)) * ψ x := by rw [hconst]

/-- Equivalence between real Koopman eigenfunctions (`Dynamics.Flow.IsKoopmanEigenfunction`) and
the generator eigenvalue PDE `K_f ψ = λ ψ`, derived from
`Dynamics.Flow.isKoopmanEigenfunction_iff_hasDerivAt_zero` and `Dynamics.IsFlowOf.hasDerivAt_comp`.
-/
theorem isKoopmanEigenfunctionReal_iff_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : _root_.Flow ℝ E} (hs : Dynamics.IsFlowOf s f) {ψ : E → ℝ}
    (hψ : Differentiable ℝ ψ) (lam : ℝ) :
    Dynamics.Flow.IsKoopmanEigenfunction s lam ψ ↔
      ∀ x, Dynamics.koopmanLieDeriv f ψ x = lam * ψ x := by
  rw [Dynamics.Flow.isKoopmanEigenfunction_iff_hasDerivAt_zero]
  refine forall_congr' fun x ↦ ?_
  have h_along : HasDerivAt (fun τ ↦ ψ (s τ x)) (Dynamics.koopmanLieDeriv f ψ x) 0 := by
    simpa only [Dynamics.koopmanLieDeriv_apply, s.map_zero_apply] using
      hs.hasDerivAt_comp (hψ (s 0 x)).hasFDerivAt
  exact ⟨fun h0 ↦ h_along.unique h0, fun hpde ↦ hpde ▸ h_along⟩

/-- An open Koopman eigenfunction on `B` (`Definition \ref{definition_openeigenfunction}`)
satisfies the generator eigenvalue PDE at every differentiable point `x ∈ B`. -/
theorem isOpenKoopmanEigenfunction_implies_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {B : Set E} {ψ : E → ℂ} {lam : ℂ}
    (heig : IsOpenKoopmanEigenfunction s B ψ lam) {x : E} (hx : x ∈ B) (hs0 : s 0 x = x)
    (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0) (hψ : DifferentiableAt ℝ ψ x) :
    Dynamics.koopmanLieDeriv f ψ x = lam * ψ x := by
  rw [isOpenKoopmanEigenfunction_iff] at heig
  rcases heig x hx with ⟨a, b, ha, hb, _, hτ⟩
  have hev : (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * ψ x) =ᶠ[𝓝 (0 : ℝ)]
      fun τ ↦ ψ (s τ x) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ha hb) fun τ hmem ↦ (hτ τ hmem).symm
  have h1 : HasDerivAt (fun τ ↦ ψ (s τ x)) (Dynamics.koopmanLieDeriv f ψ x) 0 := by
    simpa only [Dynamics.Semigroup.koopmanOp_apply] using
      hasDerivAt_koopmanOp_along_zero hs0 hs hψ
  have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * (τ : ℂ)) * ψ x) (lam * ψ x) 0 := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using
      hasDerivAt_cexp_const_mul lam (ψ x) 0
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- Real version of `isOpenKoopmanEigenfunction_implies_pde`. -/
theorem isOpenKoopmanEigenfunctionReal_implies_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {B : Set E} {ψ : E → ℝ} {lam : ℝ}
    (heig : IsOpenKoopmanEigenfunctionReal s B ψ lam) {x : E} (hx : x ∈ B) (hs0 : s 0 x = x)
    (hs : HasDerivAt (fun τ ↦ s τ x) (f (s 0 x)) 0) (hψ : DifferentiableAt ℝ ψ x) :
    Dynamics.koopmanLieDeriv f ψ x = lam * ψ x := by
  rw [isOpenKoopmanEigenfunctionReal_iff] at heig
  rcases heig x hx with ⟨a, b, ha, hb, _, hτ⟩
  have hev : (fun τ ↦ Real.exp (lam * τ) * ψ x) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ ψ (s τ x) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ha hb) fun τ hmem ↦ (hτ τ hmem).symm
  have h1 : HasDerivAt (fun τ ↦ ψ (s τ x)) (Dynamics.koopmanLieDeriv f ψ x) 0 := by
    simpa only [Dynamics.Semigroup.koopmanOp_apply] using
      hasDerivAt_koopmanOp_along_zero hs0 hs hψ
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (lam * τ) * ψ x) (lam * ψ x) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using
      hasDerivAt_rexp_const_mul lam (ψ x) 0
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- Conversely, a `C^1` solution of the generator eigenvalue PDE on an open set `B` is an open
Koopman eigenfunction on `B` (`Definition \ref{definition_openeigenfunction}`). -/
theorem isOpenKoopmanEigenfunction_of_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {B : Set E} {ψ : E → ℂ} {lam : ℂ}
    (hs0 : ∀ x ∈ B, s 0 x = x) (hs_cont : ∀ x ∈ B, ContinuousAt (fun τ ↦ s τ x) 0)
    (hs : ∀ x ∈ B, ∀ τ, s τ x ∈ B → HasDerivAt (fun σ ↦ s σ x) (f (s τ x)) τ)
    (hB : IsOpen B) (hψ : DifferentiableOn ℝ ψ B)
    (hpde : ∀ y ∈ B, Dynamics.koopmanLieDeriv f ψ y = lam * ψ y) :
    IsOpenKoopmanEigenfunction s B ψ lam := by
  rw [isOpenKoopmanEigenfunction_iff]
  intro x hx
  have hpre : (fun τ ↦ s τ x) ⁻¹' B ∈ 𝓝 (0 : ℝ) :=
    (hs_cont x hx).preimage_mem_nhds (by simpa only [hs0 x hx] using hB.mem_nhds hx)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨r, hr_pos, hr_sub⟩
  refine ⟨-r, r, neg_lt_zero.mpr hr_pos, hr_pos, ?_, ?_⟩
  · intro τ hτ
    refine hr_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hτ
  · intro τ hτ
    have h_inB : ∀ σ ∈ Set.Ioo (-r) r, s σ x ∈ B := by
      intro σ hσ
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hσ
    let g : ℝ → ℂ := fun σ ↦ Complex.exp (-lam * (σ : ℂ)) * ψ (s σ x)
    have hg_deriv : ∀ σ ∈ Set.Ioo (-r) r, HasDerivAt g 0 σ := by
      intro σ hσ
      have h_exp := hasDerivAt_cexp_const_mul (-lam) (1 : ℂ) σ
      have h_exp' : HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
          (-lam * Complex.exp (-lam * (σ : ℂ))) σ := by
        simpa only [mul_one] using h_exp
      have hψ_at : DifferentiableAt ℝ ψ (s σ x) :=
        hψ.differentiableAt (hB.mem_nhds (h_inB σ hσ))
      have h_flow : HasDerivAt (fun u ↦ ψ (s u x)) (lam * ψ (s σ x)) σ := by
        have h_along := hasDerivAt_koopmanOp_along (hs x hx σ (h_inB σ hσ)) hψ_at
        simpa only [Dynamics.Semigroup.koopmanOp_apply, hpde (s σ x) (h_inB σ hσ)] using h_along
      have h_prod := h_exp'.mul h_flow
      convert h_prod using 1
      ring
    have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-r) r) := fun σ hσ ↦
      (hg_deriv σ hσ).differentiableAt.differentiableWithinAt
    have hg_zero : Set.EqOn (deriv g) 0 (Set.Ioo (-r) r) := fun σ hσ ↦
      (hg_deriv σ hσ).deriv
    have hconst : g τ = g 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_zero hτ h0_Ioo
    dsimp only [g] at hconst
    rw [hs0 x hx, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
    calc
      ψ (s τ x) = (Complex.exp (lam * (τ : ℂ)) * Complex.exp (-lam * (τ : ℂ))) * ψ (s τ x) := by
        rw [← Complex.exp_add]
        simp only [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (lam * (τ : ℂ)) * (Complex.exp (-lam * (τ : ℂ)) * ψ (s τ x)) := by
        ring
      _ = Complex.exp (lam * (τ : ℂ)) * ψ x := by rw [hconst]

/-- Real version of `isOpenKoopmanEigenfunction_of_pde`. -/
theorem isOpenKoopmanEigenfunctionReal_of_pde [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {s : ℝ → E → E} {B : Set E} {ψ : E → ℝ} {lam : ℝ}
    (hs0 : ∀ x ∈ B, s 0 x = x) (hs_cont : ∀ x ∈ B, ContinuousAt (fun τ ↦ s τ x) 0)
    (hs : ∀ x ∈ B, ∀ τ, s τ x ∈ B → HasDerivAt (fun σ ↦ s σ x) (f (s τ x)) τ)
    (hB : IsOpen B) (hψ : DifferentiableOn ℝ ψ B)
    (hpde : ∀ y ∈ B, Dynamics.koopmanLieDeriv f ψ y = lam * ψ y) :
    IsOpenKoopmanEigenfunctionReal s B ψ lam := by
  rw [isOpenKoopmanEigenfunctionReal_iff]
  intro x hx
  have hpre : (fun τ ↦ s τ x) ⁻¹' B ∈ 𝓝 (0 : ℝ) :=
    (hs_cont x hx).preimage_mem_nhds (by simpa only [hs0 x hx] using hB.mem_nhds hx)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨r, hr_pos, hr_sub⟩
  refine ⟨-r, r, neg_lt_zero.mpr hr_pos, hr_pos, ?_, ?_⟩
  · intro τ hτ
    refine hr_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hτ
  · intro τ hτ
    have h_inB : ∀ σ ∈ Set.Ioo (-r) r, s σ x ∈ B := by
      intro σ hσ
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hσ
    let g : ℝ → ℝ := fun σ ↦ Real.exp (-lam * σ) * ψ (s σ x)
    have hg_deriv : ∀ σ ∈ Set.Ioo (-r) r, HasDerivAt g 0 σ := by
      intro σ hσ
      have h_exp := hasDerivAt_rexp_const_mul (-lam) 1 σ
      have h_exp' : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
          (-lam * Real.exp (-lam * σ)) σ := by
        simpa only [mul_one] using h_exp
      have hψ_at : DifferentiableAt ℝ ψ (s σ x) :=
        hψ.differentiableAt (hB.mem_nhds (h_inB σ hσ))
      have h_flow : HasDerivAt (fun u ↦ ψ (s u x)) (lam * ψ (s σ x)) σ := by
        have h_along := hasDerivAt_koopmanOp_along (hs x hx σ (h_inB σ hσ)) hψ_at
        simpa only [Dynamics.Semigroup.koopmanOp_apply, hpde (s σ x) (h_inB σ hσ)] using h_along
      have h_prod := h_exp'.mul h_flow
      convert h_prod using 1
      ring
    have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-r) r) := fun σ hσ ↦
      (hg_deriv σ hσ).differentiableAt.differentiableWithinAt
    have hg_zero : Set.EqOn (deriv g) 0 (Set.Ioo (-r) r) := fun σ hσ ↦
      (hg_deriv σ hσ).deriv
    have hconst : g τ = g 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_zero hτ h0_Ioo
    dsimp only [g] at hconst
    rw [hs0 x hx, mul_zero, Real.exp_zero, one_mul] at hconst
    calc
      ψ (s τ x) = (Real.exp (lam * τ) * Real.exp (-lam * τ)) * ψ (s τ x) := by
        rw [← Real.exp_add]
        simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (lam * τ) * (Real.exp (-lam * τ) * ψ (s τ x)) := by ring
      _ = Real.exp (lam * τ) * ψ x := by rw [hconst]

end Eigenfunctions

section LinearNonlinearDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasFDerivAt_inner_sub_const (w xₑ x : H) :
    HasFDerivAt (fun y ↦ ⟪w, y - xₑ⟫_ℝ) (innerSL ℝ w) x := by
  have h := (innerSL ℝ w).hasFDerivAt (x := x) |>.sub_const ⟪w, xₑ⟫_ℝ
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [innerSL_apply_apply, inner_sub_right]

/-- Generalized linear-nonlinear PDE equivalence without assuming `w ≠ 0`
(`\eqref{linear_nonlinear_eig}`). -/
theorem eigenDecomp_pde_iff_of_leftEigenEq {f : H → H} {xₑ w : H} {lam : ℝ}
    (hw : ∀ v : H, ⟪w, linearPart f xₑ v⟫_ℝ = lam * ⟪w, v⟫_ℝ)
    {h : H → ℝ} {x : H} (hh : DifferentiableAt ℝ h x) :
    Dynamics.koopmanLieDeriv f (fun y ↦ ⟪w, y - xₑ⟫_ℝ + h y) x = lam * (⟪w, x - xₑ⟫_ℝ + h x) ↔
      koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ := by
  have hφ_deriv : HasFDerivAt (fun y ↦ ⟪w, y - xₑ⟫_ℝ + h y)
      (innerSL ℝ w + fderiv ℝ h x) x :=
    (hasFDerivAt_inner_sub_const w xₑ x).add hh.hasFDerivAt
  have hgen : Dynamics.koopmanLieDeriv f (fun y ↦ ⟪w, y - xₑ⟫_ℝ + h y) x =
      lam * ⟪w, x - xₑ⟫_ℝ + ⟪w, nonlinearPart f xₑ x⟫_ℝ + fderiv ℝ h x (f x) := by
    rw [Dynamics.koopmanLieDeriv_apply, hφ_deriv.fderiv]
    simp only [add_apply, innerSL_apply_apply]
    have hf_split := eq_linearPart_add_nonlinearPart f xₑ x
    conv_lhs =>
      lhs
      rw [hf_split, inner_add_right, hw (x - xₑ)]
  rw [hgen, koopmanDiffOp_apply]
  constructor <;> intro h_eq <;> linarith

/-- Equivalence between the Koopman eigenfunction PDE `K_f φ = λ φ` for
`φ(x) = ⟪w, x - xₑ⟫ + h(x)` and the linear PDE `D h(x) = -⟪w, G(x)⟫` when `w` is a left
eigenvector of `linearPart f xₑ` with eigenvalue `lam` (`\eqref{eigen_decompose}`,
`\eqref{linear_nonlinear_eig}`). -/
theorem eigenDecomp_pde_iff {f : H → H} {xₑ w : H} {lam : ℝ}
    (hw : IsLeftEigenvector (linearPart f xₑ) w lam)
    {h : H → ℝ} {x : H} (hh : DifferentiableAt ℝ h x) :
    Dynamics.koopmanLieDeriv f (fun y ↦ ⟪w, y - xₑ⟫_ℝ + h y) x = lam * (⟪w, x - xₑ⟫_ℝ + h x) ↔
      koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ :=
  eigenDecomp_pde_iff_of_leftEigenEq ((isLeftEigenvector_iff _ _ _).mp hw).2 hh

/-- Specialization of `eigenDecomp_pde_iff` to an equilibrium at the origin `xₑ = 0`
(`\eqref{eigen_decompose}`, `\eqref{linear_nonlinear_eig}`). -/
theorem eigenDecomp_pde_iff_zero {f : H → H} {w : H} {lam : ℝ}
    (hw : IsLeftEigenvector (linearPart f 0) w lam)
    {h : H → ℝ} {x : H} (hh : DifferentiableAt ℝ h x) :
    Dynamics.koopmanLieDeriv f (fun y ↦ ⟪w, y⟫_ℝ + h y) x = lam * (⟪w, x⟫_ℝ + h x) ↔
      koopmanDiffOp f lam h x = -⟪w, nonlinearPart f 0 x⟫_ℝ := by
  simpa only [sub_zero] using eigenDecomp_pde_iff hw hh

/-- For a linear system `f x = linearPart f 0 x` with global flow `s`, any left eigenvector `w` of
`linearPart f 0` with eigenvalue `lam` yields the real Koopman eigenfunction `x ↦ ⟪w, x⟫_ℝ`
(`\eqref{sys_decompose}`, `\eqref{eigen_decompose}`). -/
theorem linearSystem_eigenfunction {f : H → H} {s : _root_.Flow ℝ H} (hs : Dynamics.IsFlowOf s f)
    (hlin : ∀ x, f x = linearPart f 0 x) {w : H} {lam : ℝ}
    (hw : IsLeftEigenvector (linearPart f 0) w lam) :
    Dynamics.Flow.IsKoopmanEigenfunction s lam (fun x ↦ ⟪w, x⟫_ℝ) := by
  have hdiff : Differentiable ℝ (fun x : H ↦ ⟪w, x⟫_ℝ) := fun x ↦
    ((innerSL ℝ w).hasFDerivAt (x := x)).differentiableAt
  refine (isKoopmanEigenfunctionReal_iff_pde hs hdiff lam).mpr fun x ↦ ?_
  have hgen : Dynamics.koopmanLieDeriv f (fun y ↦ ⟪w, y⟫_ℝ) x = ⟪w, f x⟫_ℝ := by
    have h_inner_eq : (fun y : H ↦ ⟪w, y⟫_ℝ) = (innerSL ℝ w) := by
      ext y
      simp only [innerSL_apply_apply]
    rw [Dynamics.koopmanLieDeriv_apply, h_inner_eq, ((innerSL ℝ w).hasFDerivAt (x := x)).fderiv,
      innerSL_apply_apply]
  rw [hgen, hlin x]
  exact ((isLeftEigenvector_iff _ _ _).mp hw).2 x

private theorem hasFDerivAt_fderiv_apply_at_zero {f : H → H} {φ : H → ℝ}
    {xₑ : H} (hf0 : f xₑ = 0) (hf_diff : DifferentiableAt ℝ f xₑ)
    (hφ_c1 : ContDiffAt ℝ 1 φ xₑ) :
    HasFDerivAt (fun x ↦ fderiv ℝ φ x (f x))
      ((fderiv ℝ φ xₑ).comp (fderiv ℝ f xₑ)) xₑ := by
  let L : H → (H →L[ℝ] ℝ) := fderiv ℝ φ
  have hL_cont : ContinuousAt L xₑ := hφ_c1.continuousAt_fderiv one_ne_zero
  have hL_tend : Tendsto (fun x ↦ L x - L xₑ) (𝓝 xₑ) (𝓝 0) := by
    simpa only [sub_self] using hL_cont.sub_const (L xₑ)
  have hL_o : (fun x ↦ ‖L x - L xₑ‖) =o[𝓝 xₑ] (fun _ ↦ (1 : ℝ)) :=
    ((isLittleO_one_iff ℝ).mpr hL_tend).norm_left
  have hf_O : f =O[𝓝 xₑ] (fun x ↦ x - xₑ) := by
    simpa only [hf0, sub_zero] using hf_diff.hasFDerivAt.isBigO_sub
  have h_rem_o : (fun x ↦ (L x - L xₑ) (f x)) =o[𝓝 xₑ] (fun x ↦ x - xₑ) := by
    have hprod : (fun x ↦ ‖L x - L xₑ‖ * ‖f x‖) =o[𝓝 xₑ] (fun x ↦ (1 : ℝ) * ‖x - xₑ‖) :=
      hL_o.mul_isBigO hf_O.norm_norm
    have hprod' : (fun x ↦ ‖L x - L xₑ‖ * ‖f x‖) =o[𝓝 xₑ] (fun x ↦ x - xₑ) := by
      refine isLittleO_norm_right.mp ?_
      simpa only [one_mul] using hprod
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod'
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnorm : ‖‖L x - L xₑ‖ * ‖f x‖‖ = ‖L x - L xₑ‖ * ‖f x‖ :=
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [one_mul, hnorm]
    exact ContinuousLinearMap.le_opNorm (L x - L xₑ) (f x)
  have h_rem : HasFDerivAt (fun x ↦ (L x - L xₑ) (f x)) (0 : H →L[ℝ] ℝ) xₑ := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [hf0, map_zero, zero_apply, sub_zero] using h_rem_o
  have h_lin : HasFDerivAt (fun x ↦ L xₑ (f x)) ((L xₑ).comp (fderiv ℝ f xₑ)) xₑ :=
    (L xₑ).hasFDerivAt.comp xₑ hf_diff.hasFDerivAt
  have h_sum := h_rem.add h_lin
  have h_res : HasFDerivAt (fun x ↦ fderiv ℝ φ x (f x))
      (0 + (L xₑ).comp (fderiv ℝ f xₑ)) xₑ := by
    refine h_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [L]
    simp only [Pi.add_apply, sub_apply, sub_add_cancel]
  simpa only [zero_add] using h_res

/-- Extraction of the left eigenvector equation for `w := gradient φ xₑ` from a `C^1` solution
of `⟪∇φ(x), f(x)⟫ = λ φ(x)` near an equilibrium `f(xₑ) = 0`. -/
theorem eigenDecomp_leftEigenEq_of_pde [CompleteSpace H] {f : H → H} {xₑ : H} {Ω : Set H}
    {φ : H → ℝ} {lam : ℝ} (hΩ : IsOpen Ω) (hxₑ : xₑ ∈ Ω) (hf0 : f xₑ = 0)
    (hf_diff : DifferentiableAt ℝ f xₑ) (hφ_c1 : ContDiffAt ℝ 1 φ xₑ)
    (hpde : ∀ x ∈ Ω, ⟪gradient φ x, f x⟫_ℝ = lam * φ x) (v : H) :
    ⟪gradient φ xₑ, linearPart f xₑ v⟫_ℝ = lam * ⟪gradient φ xₑ, v⟫_ℝ := by
  have h_lhs := hasFDerivAt_fderiv_apply_at_zero hf0 hf_diff hφ_c1
  have hev : (fun x ↦ lam * φ x) =ᶠ[𝓝 xₑ] fun x ↦ fderiv ℝ φ x (f x) := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds hxₑ) fun x hx ↦ ?_
    dsimp only
    rw [← Dynamics.orbitalDeriv_def f φ x, Dynamics.orbitalDeriv_eq_inner_gradient, hpde x hx]
  have h_lhs' := h_lhs.congr_of_eventuallyEq hev
  have h_rhs : HasFDerivAt (fun x ↦ lam * φ x) (lam • fderiv ℝ φ xₑ) xₑ :=
    (hφ_c1.differentiableAt one_ne_zero).hasFDerivAt.const_smul lam
  have h_eq : (fderiv ℝ φ xₑ).comp (fderiv ℝ f xₑ) = lam • fderiv ℝ φ xₑ :=
    h_lhs'.unique h_rhs
  have h_eval := DFunLike.congr_fun h_eq v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at h_eval
  rw [← linearPart_apply f xₑ v,
    ← Dynamics.orbitalDeriv_def (fun _ ↦ linearPart f xₑ v) φ xₑ,
    Dynamics.orbitalDeriv_eq_inner_gradient, ← Dynamics.orbitalDeriv_def (fun _ ↦ v) φ xₑ,
    Dynamics.orbitalDeriv_eq_inner_gradient] at h_eval
  exact h_eval

/-- Converse / extraction of the linear-nonlinear decomposition (`\eqref{eigen_decompose}`,
`\eqref{linear_nonlinear_eig}`, `\eqref{boundary_conditions}`): given a `C^1` solution `φ` of
`⟪∇φ(x), f(x)⟫ = λ φ(x)` on an open neighborhood `Ω ∋ xₑ` with `f(xₑ) = 0` and `φ(xₑ) = 0`,
setting `w := ∇φ(xₑ)` and `h(x) := φ(x) - ⟪w, x - xₑ⟫` yields the left-eigenvector identity,
the boundary conditions `h(xₑ) = 0` and `∇h(xₑ) = 0`, and the inhomogeneous PDE
`D h(x) = -⟪w, G(x)⟫` on `Ω`. -/
theorem exists_eigenDecomp_of_pde [CompleteSpace H] {f : H → H} {xₑ : H} {Ω : Set H}
    {φ : H → ℝ} {lam : ℝ} (hΩ : IsOpen Ω) (hxₑ : xₑ ∈ Ω) (hf0 : f xₑ = 0)
    (hf_diff : DifferentiableAt ℝ f xₑ) (hφ0 : φ xₑ = 0) (hφ_diff : DifferentiableOn ℝ φ Ω)
    (hφ_c1 : ContDiffAt ℝ 1 φ xₑ) (hpde : ∀ x ∈ Ω, ⟪gradient φ x, f x⟫_ℝ = lam * φ x) :
    ∃ (w : H) (h : H → ℝ), w = gradient φ xₑ ∧ (∀ x, h x = φ x - ⟪w, x - xₑ⟫_ℝ) ∧
      (∀ v : H, ⟪w, linearPart f xₑ v⟫_ℝ = lam * ⟪w, v⟫_ℝ) ∧
      h xₑ = 0 ∧ gradient h xₑ = 0 ∧
      (∀ x ∈ Ω, koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) := by
  let w : H := gradient φ xₑ
  let h : H → ℝ := fun x ↦ φ x - ⟪w, x - xₑ⟫_ℝ
  have hw_eq : ∀ v : H, ⟪w, linearPart f xₑ v⟫_ℝ = lam * ⟪w, v⟫_ℝ :=
    eigenDecomp_leftEigenEq_of_pde hΩ hxₑ hf0 hf_diff hφ_c1 hpde
  have hh0 : h xₑ = 0 := by
    simp only [h, hφ0, sub_self, inner_zero_right]
  have hgrad0 : gradient h xₑ = 0 := by
    have hφ_at : DifferentiableAt ℝ φ xₑ := hφ_c1.differentiableAt one_ne_zero
    have hh_deriv : HasFDerivAt h (fderiv ℝ φ xₑ - innerSL ℝ w) xₑ :=
      hφ_at.hasFDerivAt.sub (hasFDerivAt_inner_sub_const w xₑ xₑ)
    have hfderiv_eq : fderiv ℝ φ xₑ = innerSL ℝ w := by
      ext v
      simp only [innerSL_apply_apply]
      rw [← Dynamics.orbitalDeriv_def (fun _ ↦ v) φ xₑ, Dynamics.orbitalDeriv_eq_inner_gradient]
    have hh_fderiv0 : fderiv ℝ h xₑ = 0 := by
      rw [hh_deriv.fderiv, hfderiv_eq, sub_self]
    rw [gradient, hh_fderiv0, map_zero]
  have hh_pde : ∀ x ∈ Ω, koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ := by
    intro x hx
    have hφ_at : DifferentiableAt ℝ φ x := hφ_diff.differentiableAt (hΩ.mem_nhds hx)
    have hh_at : DifferentiableAt ℝ h x :=
      hφ_at.sub (hasFDerivAt_inner_sub_const w xₑ x).differentiableAt
    have h_iff := eigenDecomp_pde_iff_of_leftEigenEq hw_eq hh_at
    have h_eq : (fun y ↦ ⟪w, y - xₑ⟫_ℝ + h y) = φ := by
      funext y
      simp only [h, add_sub_cancel]
    rw [h_eq] at h_iff
    refine h_iff.mp ?_
    rw [Dynamics.koopmanLieDeriv_apply, ← Dynamics.orbitalDeriv_def f φ x,
      Dynamics.orbitalDeriv_eq_inner_gradient, hpde x hx]
    simp only [h, add_sub_cancel]
  exact ⟨w, h, rfl, fun _ ↦ rfl, hw_eq, hh0, hgrad0, hh_pde⟩

end LinearNonlinearDecomposition

section NonVacuityWitness

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def witnessVecField (x : Plane) : Plane :=
  WithLp.toLp 2 ![-x 0, 3 * x 1 - 3 * x 0 ^ 2]

private def witnessFlowFun (t : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2
    ![Real.exp (-t) * x 0,
      Real.exp (3 * t) * x 1 + (3 / 5 : ℝ) * (Real.exp (-2 * t) - Real.exp (3 * t)) * x 0 ^ 2]

private lemma witnessFlowFun_coord0 (t : ℝ) (x : Plane) :
    witnessFlowFun t x 0 = Real.exp (-t) * x 0 := by
  simp [witnessFlowFun]

private lemma witnessFlowFun_coord1 (t : ℝ) (x : Plane) :
    witnessFlowFun t x 1 = Real.exp (3 * t) * x 1 +
      (3 / 5 : ℝ) * (Real.exp (-2 * t) - Real.exp (3 * t)) * x 0 ^ 2 := by
  simp [witnessFlowFun]

private def witnessFlow : _root_.Flow ℝ Plane where
  toFun := witnessFlowFun
  cont' := by
    unfold witnessFlowFun
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    have hc0 : Continuous fun p : ℝ × Plane ↦ p.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp continuous_snd
    have hc1 : Continuous fun p : ℝ × Plane ↦ p.2 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp continuous_snd
    fin_cases i
    · change Continuous fun p : ℝ × Plane ↦ Real.exp (-p.1) * p.2 0
      exact (continuous_fst.neg.rexp).mul hc0
    · change Continuous fun p : ℝ × Plane ↦
        Real.exp (3 * p.1) * p.2 1 +
          (3 / 5 : ℝ) * (Real.exp (-2 * p.1) - Real.exp (3 * p.1)) * p.2 0 ^ 2
      exact (((continuous_const.mul continuous_fst).rexp).mul hc1).add
        ((continuous_const.mul (((continuous_const.mul continuous_fst).rexp).sub
          ((continuous_const.mul continuous_fst).rexp))).mul (hc0.pow 2))
  map_add' t₁ t₂ x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change witnessFlowFun (t₁ + t₂) x 0 = witnessFlowFun t₁ (witnessFlowFun t₂ x) 0
      rw [witnessFlowFun_coord0, witnessFlowFun_coord0, witnessFlowFun_coord0, neg_add,
        Real.exp_add]
      ring
    · change witnessFlowFun (t₁ + t₂) x 1 = witnessFlowFun t₁ (witnessFlowFun t₂ x) 1
      rw [witnessFlowFun_coord1, witnessFlowFun_coord1, witnessFlowFun_coord0,
        witnessFlowFun_coord1]
      have h1 : Real.exp (3 * (t₁ + t₂)) = Real.exp (3 * t₁) * Real.exp (3 * t₂) := by
        rw [mul_add, Real.exp_add]
      have h2 : Real.exp (-2 * (t₁ + t₂)) = Real.exp (-2 * t₁) * Real.exp (-2 * t₂) := by
        rw [mul_add, Real.exp_add]
      have h3 : Real.exp (-2 * t₁) = Real.exp (-t₁) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have h4 : Real.exp (-2 * t₂) = Real.exp (-t₂) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [h1, h2, h3, h4]
      ring
  map_zero' x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change witnessFlowFun 0 x 0 = x 0
      simp [witnessFlowFun_coord0]
    · change witnessFlowFun 0 x 1 = x 1
      simp [witnessFlowFun_coord1]

private lemma witnessFlow_isFlowOf : Dynamics.IsFlowOf witnessFlow witnessVecField := by
  rw [Dynamics.isFlowOf_iff]
  intro y t
  change HasDerivAt (fun τ ↦ witnessFlowFun τ y) (witnessVecField (witnessFlowFun t y)) t
  have hc0 : HasDerivAt (fun τ ↦ Real.exp (-τ) * y 0)
      (-(Real.exp (-t) * y 0)) t :=
    (((hasDerivAt_id' t).neg.exp).mul_const (y 0)).congr_deriv (by rw [Pi.neg_apply]; ring)
  have hc1 : HasDerivAt (fun τ ↦ Real.exp (3 * τ) * y 1 +
      (3 / 5 : ℝ) * (Real.exp (-2 * τ) - Real.exp (3 * τ)) * y 0 ^ 2)
      (3 * (Real.exp (3 * t) * y 1 +
        (3 / 5 : ℝ) * (Real.exp (-2 * t) - Real.exp (3 * t)) * y 0 ^ 2) -
        3 * (Real.exp (-t) * y 0) ^ 2) t := by
    have ha_arg : HasDerivAt (fun τ ↦ (3 : ℝ) * τ) 3 t :=
      ((hasDerivAt_const t (3 : ℝ)).mul (hasDerivAt_id t)).congr_deriv (by ring)
    have ha : HasDerivAt (fun τ ↦ Real.exp (3 * τ) * y 1)
        ((Real.exp (3 * t) * 3) * y 1) t :=
      (ha_arg.exp).mul_const (y 1)
    have hb_arg1 : HasDerivAt (fun τ ↦ (-2 : ℝ) * τ) (-2) t :=
      ((hasDerivAt_const t (-2 : ℝ)).mul (hasDerivAt_id t)).congr_deriv (by ring)
    have hb : HasDerivAt (fun τ ↦ (3 / 5 : ℝ) * (Real.exp (-2 * τ) - Real.exp (3 * τ)) * y 0 ^ 2)
        ((3 / 5 : ℝ) * (Real.exp (-2 * t) * (-2) - Real.exp (3 * t) * 3) * y 0 ^ 2) t := by
      have h1 := hb_arg1.exp
      have h2 := ha_arg.exp
      have hsub := h1.sub h2
      have hmul : HasDerivAt (fun τ ↦ (3 / 5 : ℝ) * (Real.exp (-2 * τ) - Real.exp (3 * τ)))
          ((3 / 5 : ℝ) * (Real.exp (-2 * t) * (-2) - Real.exp (3 * t) * 3)) t :=
        ((hasDerivAt_const t (3 / 5 : ℝ)).mul hsub).congr_deriv (by ring)
      exact hmul.mul_const (y 0 ^ 2)
    have hsum := ha.add hb
    have hexp : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    refine hsum.congr_deriv ?_
    rw [hexp]
    ring
  have hpi : HasFDerivAt (fun τ ↦ ![Real.exp (-τ) * y 0, Real.exp (3 * τ) * y 1 +
      (3 / 5 : ℝ) * (Real.exp (-2 * τ) - Real.exp (3 * τ)) * y 0 ^ 2])
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => ContinuousLinearMap.toSpanSingleton ℝ (-(Real.exp (-t) * y 0))
        | 1 => ContinuousLinearMap.toSpanSingleton ℝ
            (3 * (Real.exp (3 * t) * y 1 +
              (3 / 5 : ℝ) * (Real.exp (-2 * t) - Real.exp (3 * t)) * y 0 ^ 2) -
              3 * (Real.exp (-t) * y 0) ^ 2)) t := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hc0.hasFDerivAt
    · exact hc1.hasFDerivAt
  have hcomp := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp t hpi).hasDerivAt
  change HasDerivAt (fun τ ↦ witnessFlowFun τ y) _ t at hcomp
  refine hcomp.congr_deriv ?_
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [witnessVecField, witnessFlowFun_coord0]
  · simp [witnessVecField, witnessFlowFun_coord0, witnessFlowFun_coord1]

/-- Non-vacuity witness on the 2D nonlinear ODE `f(x₁, x₂) = (-x₁, 3 x₂ - 3 x₁²)` in
`EuclideanSpace ℝ (Fin 2)`: exhibits a genuine flow `s`, left eigenvector `w ≠ 0`, nonlinear
remainder `h` with `h(0) = 0`, `∇h(0) = 0`, and real Koopman eigenfunction `φ(x) = ⟪w, x⟫ + h(x)`
satisfying `Dynamics.Flow.IsKoopmanEigenfunction`, `eigenDecomp_pde_iff_zero`, and the PDE
`koopmanDiffOp f 3 h x = -⟪w, nonlinearPart f 0 x⟫` with nonzero nonlinear terms. -/
theorem koopman_nonvacuous_example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : _root_.Flow ℝ (EuclideanSpace ℝ (Fin 2)))
      (w : EuclideanSpace ℝ (Fin 2)) (h φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      Dynamics.IsFlowOf s f ∧ f 0 = 0 ∧ Differentiable ℝ f ∧
      IsLeftEigenvector (linearPart f 0) w 3 ∧
      nonlinearPart f 0 (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 ∧
      h 0 = 0 ∧ gradient h 0 = 0 ∧
      (∀ x, φ x = ⟪w, x⟫_ℝ + h x) ∧
      Dynamics.Flow.IsKoopmanEigenfunction s 3 φ ∧
      (∀ x, Dynamics.koopmanLieDeriv f φ x = 3 * φ x ∧
        koopmanDiffOp f 3 h x = -⟪w, nonlinearPart f 0 x⟫_ℝ) := by
  let w : Plane := EuclideanSpace.single 1 (1 : ℝ)
  let h : Plane → ℝ := fun x ↦ -(3 / 5 : ℝ) * x 0 ^ 2
  let φ : Plane → ℝ := fun x ↦ ⟪w, x⟫_ℝ + h x
  have hf0 : witnessVecField 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [witnessVecField]
  have hf_fderiv : ∀ x : Plane, HasFDerivAt witnessVecField
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => -(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)
          | 1 => (3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
              (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ))) x := by
    intro x
    have h0 : HasFDerivAt (fun y : Plane ↦ -y 0)
        (-(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.neg
    have h1 : HasFDerivAt (fun y : Plane ↦ 3 * y 1 - 3 * y 0 ^ 2)
        ((3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
          (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
      have ha : HasFDerivAt (fun y : Plane ↦ 3 * y 1)
          ((3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul (3 : ℝ)
      have hsq : HasFDerivAt (fun y : Plane ↦ y 0 ^ 2)
          ((2 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
        have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)).pow 2
        refine hp.congr_fderiv ?_
        ext v
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          EuclideanSpace.coe_proj]
        ring
      have hb : HasFDerivAt (fun y : Plane ↦ 3 * y 0 ^ 2)
          ((6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
        refine (hsq.const_mul (3 : ℝ)).congr_fderiv ?_
        ext v
        simp only [smul_apply, smul_eq_mul]
        ring
      exact ha.sub hb
    have hpi : HasFDerivAt (fun y : Plane ↦ ![-y 0, 3 * y 1 - 3 * y 0 ^ 2])
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => -(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)
          | 1 => (3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
              (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact h0
      · exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi
  have hf_diff : Differentiable ℝ witnessVecField := fun x ↦ (hf_fderiv x).differentiableAt
  have hw_ne : w ≠ 0 := by
    intro hzero
    have h1 : w 1 = 0 := by rw [hzero]; rfl
    simp [w] at h1
  have hlin0 : ∀ v : Plane, linearPart witnessVecField 0 v =
      WithLp.toLp 2 ![-v 0, 3 * v 1] := by
    intro v
    rw [linearPart_apply, (hf_fderiv 0).fderiv]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  have hw_eig : IsLeftEigenvector (linearPart witnessVecField 0) w 3 := by
    rw [isLeftEigenvector_iff]
    refine ⟨hw_ne, fun v ↦ ?_⟩
    rw [hlin0 v]
    simp only [w, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    simp
  have hG_ne : nonlinearPart witnessVecField 0 (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
    intro hzero
    have h1 : nonlinearPart witnessVecField 0 (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0 := by
      rw [hzero]; rfl
    rw [nonlinearPart_apply, ← linearPart_apply, sub_zero, hlin0] at h1
    simp [witnessVecField] at h1
  have hh_deriv : ∀ x : Plane, HasFDerivAt h
      ((-(6 / 5 : ℝ) * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
    intro x
    have hsq : HasFDerivAt (fun y : Plane ↦ y 0 ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)).pow 2
      refine hp.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        EuclideanSpace.coe_proj]
      ring
    refine (hsq.const_mul (-(3 / 5 : ℝ))).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    have hf0_deriv : fderiv ℝ h 0 = 0 := by
      rw [(hh_deriv 0).fderiv]
      simp
    rw [gradient, hf0_deriv, map_zero]
  have hφ_pde : ∀ x : Plane, Dynamics.koopmanLieDeriv witnessVecField φ x = 3 * φ x ∧
      koopmanDiffOp witnessVecField 3 h x = -⟪w, nonlinearPart witnessVecField 0 x⟫_ℝ := by
    intro x
    have h_iff := eigenDecomp_pde_iff_zero hw_eig (hh_diff x)
    have h_diffop : koopmanDiffOp witnessVecField 3 h x =
        -⟪w, nonlinearPart witnessVecField 0 x⟫_ℝ := by
      rw [koopmanDiffOp_apply, (hh_deriv x).fderiv, nonlinearPart_apply, ← linearPart_apply,
        sub_zero, hlin0 x]
      simp only [h, w, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
        smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, witnessVecField, PiLp.sub_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    exact ⟨h_iff.mpr h_diffop, h_diffop⟩
  have hφ_diff : Differentiable ℝ φ := by
    intro x
    exact ((innerSL ℝ w).hasFDerivAt.differentiableAt).add (hh_diff x)
  have hφ_eig : Dynamics.Flow.IsKoopmanEigenfunction witnessFlow 3 φ :=
    (isKoopmanEigenfunctionReal_iff_pde witnessFlow_isFlowOf hφ_diff 3).mpr fun x ↦
      (hφ_pde x).1
  exact ⟨witnessVecField, witnessFlow, w, h, φ, witnessFlow_isFlowOf, hf0, hf_diff, hw_eig,
    hG_ne, hh0, hgrad0, fun _ ↦ rfl, hφ_eig, hφ_pde⟩

end NonVacuityWitness

end Papers.arxiv_2412_16588
